/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import PNP.Cook85NC1ReducibilityCore
import PNP.BerkowitzNC2DeterminantCore

/-!
# Cook's `DET` Complexity Class and Linear-Algebra `NC¹`-Equivalence Web

Formalizes the complexity class `DET` and the core linear-algebra `≤_{NC¹}`-equivalence web of
Stephen A. Cook, *A taxonomy of problems with fast parallel algorithms*, Information and Control
64(1–3):2–22, 1985 (`doi:10.1016/s0019-9958(85)80041-3`):

1. **Canonical Problems and `DET`:**
   Defines the integer determinant problem `INT_DET` (`intDetProblem`), Cook's complexity class
   `InDET f := NC1Reduces f intDetProblem`, iterated matrix product (`itMatProdProblem`), matrix
   powering (`matPowProblem`), matrix adjugate (`adjugateProblem`), rational matrix inversion
   (`matInvProblem`), characteristic polynomial (`charpolyProblem`), directed `s–t` connectivity
   (`stconnProblem`), and concrete nondeterministic logspace configuration graphs (`InNL`).

2. **Exact Algebraic Matrix-Determinant Identities over Commutative Rings:**
   - Cook's bidiagonal block shift-matrix identity (`cook85_block_det_eq_itmatprod` and
     `cook85_block_det_eq_matpow`): the `(i, j)`-th entry of `A_0 · … · A_{m-1}` (and `A^m`) equals
     a single determinant / cofactor of the unit upper-bidiagonal block matrix `cookBlockMat As`.
   - Cramer's adjugate cofactor identity (`cramer_adjugate_eq_det_updateRow`) and bordered
     determinant recovery (`det_eq_bordered_adjugate`).
   - Characteristic polynomial evaluation (`charpoly_eval_eq_det_sub`), Vandermonde uniqueness over
     fields (`charpoly_vandermonde_unique`), and exact integer Kronecker radix-`2^M` recovery
     (`charpoly_kronecker_recovery`).
   - Exact graph-reachability matrix-power characterization (`stconn_iff_matpow_nonzero`).

3. **Explicit `O(log n)`-Depth `NC¹`-Reduction Circuits:**
   Constructs concrete `NCOracleCircuit` reductions proving:
   - `stconn_nc1Reduces_matpow`, `nl_subset_stconn_nc1`, `nl_subset_det`,
   - `matpow_nc1Reduces_intDet`,
   - `itMatProd_nc1Equiv_intDet` (`ITMATPROD ≡_{NC¹} INT_DET`),
   - `adjugate_nc1Equiv_intDet` (`ADJUGATE ≡_{NC¹} INT_DET`),
   - `matInv_nc1Equiv_intDet` (`MATINV ≡_{NC¹} INT_DET`),
   - `charpoly_nc1Equiv_intDet` (`CHARPOLY ≡_{NC¹} INT_DET`).
-/

namespace PNP.Cook85DETEquivalenceWeb

open scoped BigOperators Polynomial
open Matrix Polynomial
open PNP.Cook85NC1Reducibility
open PNP.BerkowitzNC2Determinant

/-! ## Section 1: Canonical Problems, Exact Bit-Length Bounds, and `DET` -/

/-- Output bit-width for `INT_DET`, `ADJUGATE`, `MATPOW`, and `ITMATPROD` on `n × n` matrices with
`n`-bit signed two's-complement entries: `2 * n^2 + 2` signed bits suffice without overflow. -/
def detOutBits (n : Nat) : Nat := 2 * n * n + 2

/-- Output bit-width per coefficient for `CHARPOLY` on `n × n` matrices with `n`-bit signed entries:
`2 * n^2 + n + 4` signed bits accommodate all binomial-weighted principal minor sums. -/
def charpolyOutBits (n : Nat) : Nat := 2 * n * n + n + 4

/-- Decode a flat bit-vector of length `n * n * W` into an `n × n` matrix of `W`-bit signed
two's-complement integers. -/
def decodeIntMat (n W : Nat) (x : Fin (n * n * W) → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    bitsToInt fun t : Fin W => x ⟨(i.val * n + j.val) * W + t.val, by
      have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
      have h1 : i.val * n + j.val < n * n := by nlinarith
      nlinarith⟩

/-- Encode an `n × n` integer matrix into a flat bit-vector of length `n * n * W` (each entry
encoded in `W`-bit two's complement). -/
def encodeIntMat (n W : Nat) (M : Matrix (Fin n) (Fin n) ℤ) : Fin (n * n * W) → Bool :=
  fun idx =>
    if hW : W = 0 then false
    else if hn : n = 0 then false
    else
      let cell := idx.val / W
      have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt
      have hi : cell / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell
      intToBits W (M ⟨cell / n, hi⟩ ⟨cell % n, Nat.mod_lt _ (by omega)⟩)
        ⟨idx.val % W, Nat.mod_lt _ (by omega)⟩

/-- Helper: truncating a `W'`-bit two's-complement encoding of any `z : ℤ` to its low `W ≤ W'`
bits yields `intToBits W z`. -/
theorem intToBits_truncate {W W' : Nat} (hW : W ≤ W') (z : ℤ) (i : Fin W) :
    intToBits W' z ⟨i.val, lt_of_lt_of_le i.isLt hW⟩ = intToBits W z i := by
  have : NeZero (2 ^ W) := ⟨Nat.ne_of_gt (Nat.two_pow_pos W)⟩
  have : NeZero (2 ^ W') := ⟨Nat.ne_of_gt (Nat.two_pow_pos W')⟩
  dsimp only [intToBits, zmodToBits, natToBits]
  have hdvd : (2 ^ W : Nat) ∣ 2 ^ W' := Nat.pow_dvd_pow 2 hW
  have hmod : (z : ZMod (2 ^ W')).val % (2 ^ W) = (z : ZMod (2 ^ W)).val := by
    have h1 : (((z : ZMod (2 ^ W')).val : Nat) : ZMod (2 ^ W)) = (z : ZMod (2 ^ W)) := by
      have hdvd' : ((2 ^ W' : Nat) : ℤ) ∣ ((z : ZMod (2 ^ W')).val : ℤ) - z := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      have hdvdZ : ((2 ^ W : Nat) : ℤ) ∣ ((z : ZMod (2 ^ W')).val : ℤ) - z :=
        dvd_trans (by exact_mod_cast hdvd) hdvd'
      have h0 : ((((z : ZMod (2 ^ W')).val : ℤ) - z : ℤ) : ZMod (2 ^ W)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdZ
      rw [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at h0
      exact h0
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast] at h2; exact h2
  have hbit : ((z : ZMod (2 ^ W')).val % 2 ^ W).testBit i.val =
      (z : ZMod (2 ^ W')).val.testBit i.val := by
    rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
  rw [← hbit, hmod]

/-- Signed two's-complement range bound for any `bitsToInt` value. -/
theorem bitsToInt_bounds {W : Nat} (bs : Fin W → Bool) :
    -(2 ^ W : ℤ) ≤ bitsToInt bs ∧ bitsToInt bs < (2 ^ W : ℤ) := by
  dsimp only [bitsToInt]
  have hlt : (bitsToNat bs : ℤ) < (2 ^ W : ℤ) := by exact_mod_cast bitsToNat_lt bs
  have hnn : (0 : ℤ) ≤ (bitsToNat bs : ℤ) := Int.natCast_nonneg _
  have hpos : (0 : ℤ) < (2 ^ W : ℤ) := by positivity
  split_ifs <;> constructor <;> linarith

/-- Every entry of `decodeIntMat n W x` satisfies `|entry| ≤ 2 ^ W`. -/
theorem decodeIntMat_abs_le {n W : Nat} (x : Fin (n * n * W) → Bool) (i j : Fin n) :
    |decodeIntMat n W x i j| ≤ (2 ^ W : ℤ) := by
  have hb := bitsToInt_bounds (fun t : Fin W => x ⟨(i.val * n + j.val) * W + t.val, by
    have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
    have h1 : i.val * n + j.val < n * n := by nlinarith
    nlinarith⟩)
  dsimp only [decodeIntMat, Matrix.of_apply]
  rw [abs_le]; omega

/-- Elementary factorial bound `n! ≤ 2 ^ (n * n)`. -/
theorem factorial_le_two_pow_sq (n : Nat) : n.factorial ≤ 2 ^ (n * n) := by
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
  calc n.factorial ≤ n ^ n := h1
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left h2 n
    _ = 2 ^ (n * n) := (Nat.pow_mul 2 n n).symm

/-- Exact Leibniz determinant bound: if every entry of `A : Matrix (Fin n) (Fin n) ℤ` has
`|A i j| ≤ B` with `0 ≤ B`, then `|A.det| ≤ n! * B ^ n`. -/
theorem abs_det_le_factorial_mul_pow {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) (B : ℤ)
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (n.factorial : ℤ) * B ^ n := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : |Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i| = |∏ i : Fin n, A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, Finset.abs_prod]
        have hple : ∀ s : Finset (Fin n), ∏ i ∈ s, |A (σ i) i| ≤ ∏ _i ∈ s, B := fun s =>
          Finset.induction_on s (by simp) fun a s ha ih => by
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB
        calc ∏ i : Fin n, |A (σ i) i| ≤ ∏ _i : Fin n, B := hple Finset.univ
          _ = B ^ n := by simp
    _ = (n.factorial : ℤ) * B ^ n := by
        simp [Fintype.card_perm]

/-- Exact determinant bit-width bound: for `n`-bit signed matrices, `|A.det| < 2 ^ (detOutBits n - 1)`. -/
theorem int_det_fits_detOutBits {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 ^ n : ℤ)) :
    -(2 ^ (detOutBits n - 1) : ℤ) ≤ A.det ∧ A.det < (2 ^ (detOutBits n - 1) : ℤ) := by
  have hdet := abs_det_le_factorial_mul_pow A (2 ^ n : ℤ) (by positivity) hA
  have hfac : (n.factorial : ℤ) ≤ (2 ^ (n * n) : ℤ) := by exact_mod_cast factorial_le_two_pow_sq n
  have hpow : ((2 ^ n : ℤ) ^ n) = (2 ^ (n * n) : ℤ) := (pow_mul 2 n n).symm
  have h2 : (2 ^ (n * n) : ℤ) * (2 ^ (n * n) : ℤ) = (2 ^ (2 * n * n) : ℤ) := by
    rw [← pow_add, show n * n + n * n = 2 * n * n by ring]
  have hlt : (2 ^ (2 * n * n) : ℤ) < (2 ^ (detOutBits n - 1) : ℤ) := by
    dsimp only [detOutBits]
    have hsucc : 2 * n * n + 2 - 1 = 2 * n * n + 1 := by omega
    rw [hsucc, pow_succ]
    have hpos : (0 : ℤ) < (2 ^ (2 * n * n) : ℤ) := by positivity
    linarith
  have hbound : |A.det| < (2 ^ (detOutBits n - 1) : ℤ) := by
    have hmul : (n.factorial : ℤ) * (2 ^ (n * n) : ℤ) ≤ (2 ^ (n * n) : ℤ) * (2 ^ (n * n) : ℤ) :=
      mul_le_mul_of_nonneg_right hfac (by positivity)
    rw [hpow] at hdet; linarith
  have hle := abs_lt.mp hbound
  exact ⟨le_of_lt hle.1, hle.2⟩

/-- Exact iterated product entry bound: for `m` matrices of size `n × n` with `|A_t i j| ≤ B`,
every entry of their product satisfies `|entry| ≤ n ^ m * B ^ m`. -/
theorem abs_list_prod_entry_le {n : Nat} (B : ℤ) (hB : 0 ≤ B) :
    ∀ (As : List (Matrix (Fin n) (Fin n) ℤ)),
      (∀ A ∈ As, ∀ i j, |A i j| ≤ B) →
      ∀ i j, |As.prod i j| ≤ (max 1 n : ℤ) ^ As.length * B ^ As.length
  | [], _, i, j => by
      simp only [List.prod_nil, List.length_nil, pow_zero, mul_one, Matrix.one_apply]
      split_ifs <;> simp
  | A :: tl, hAs, i, j => by
      have ih := abs_list_prod_entry_le B hB tl (fun M hM => hAs M (List.mem_cons_of_mem _ hM))
      rw [List.prod_cons, Matrix.mul_apply, List.length_cons, pow_succ, pow_succ]
      calc |∑ k : Fin n, A i k * tl.prod k j|
          ≤ ∑ k : Fin n, |A i k * tl.prod k j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, B * ((max 1 n : ℤ) ^ tl.length * B ^ tl.length) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hAs A List.mem_cons_self i k) (ih k j) (abs_nonneg _) hB
        _ = (n : ℤ) * (B * ((max 1 n : ℤ) ^ tl.length * B ^ tl.length)) := by simp
        _ ≤ (max 1 n : ℤ) * (B * ((max 1 n : ℤ) ^ tl.length * B ^ tl.length)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_max_right 1 (n : ℤ)
        _ = ((max 1 n : ℤ) ^ tl.length * (max 1 n : ℤ)) * (B ^ tl.length * B) := by ring

/-- Exact entry bound for a product of `n` integer `n × n` matrices with `n`-bit entries: every
entry fits strictly within `detOutBits n = 2 * n^2 + 2` signed two's-complement bits. -/
theorem itMatProd_fits_detOutBits {n : Nat} (As : List (Matrix (Fin n) (Fin n) ℤ))
    (hlen : As.length = n) (hAs : ∀ A ∈ As, ∀ i j, |A i j| ≤ (2 ^ n : ℤ)) (i j : Fin n) :
    -(2 ^ (detOutBits n - 1) : ℤ) ≤ As.prod i j ∧ As.prod i j < (2 ^ (detOutBits n - 1) : ℤ) := by
  have hb := abs_list_prod_entry_le (2 ^ n : ℤ) (by positivity) As hAs i j
  rw [hlen] at hb
  have hmax : (max 1 n : ℤ) ≤ (2 ^ n : ℤ) := by
    have h1 : (1 : ℤ) ≤ (2 ^ n : ℤ) := by exact_mod_cast Nat.one_le_pow n 2 (by decide)
    have h2 : (n : ℤ) ≤ (2 ^ n : ℤ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact max_le h1 h2
  have hpow1 : (max 1 n : ℤ) ^ n ≤ (2 ^ n : ℤ) ^ n :=
    pow_le_pow_left₀ (by positivity) hmax n
  have hpow2 : (2 ^ n : ℤ) ^ n = (2 ^ (n * n) : ℤ) := (pow_mul 2 n n).symm
  have h2 : (2 ^ (n * n) : ℤ) * (2 ^ (n * n) : ℤ) = (2 ^ (2 * n * n) : ℤ) := by
    rw [← pow_add, show n * n + n * n = 2 * n * n by ring]
  have hlt : (2 ^ (2 * n * n) : ℤ) < (2 ^ (detOutBits n - 1) : ℤ) := by
    dsimp only [detOutBits]
    rw [show 2 * n * n + 2 - 1 = 2 * n * n + 1 by omega, pow_succ]
    have : (0 : ℤ) < (2 ^ (2 * n * n) : ℤ) := by positivity
    linarith
  have hmul : (max 1 n : ℤ) ^ n * (2 ^ n : ℤ) ^ n ≤ (2 ^ (n * n) : ℤ) * (2 ^ (n * n) : ℤ) := by
    rw [← hpow2]; exact mul_le_mul_of_nonneg_right hpow1 (by positivity)
  have habs : |As.prod i j| < (2 ^ (detOutBits n - 1) : ℤ) := by linarith
  exact ⟨le_of_lt (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩

/-- **Integer Determinant Problem (`INT_DET`):**
Maps an `n × n` matrix of `n`-bit signed integers to the `(2 * n^2 + 2)`-bit signed two's-complement
encoding of its exact integer determinant `A.det`. -/
def intDetProblem : BoolProblem where
  inLen := fun n => n * n * n
  outLen := detOutBits
  eval := fun n x => intToBits (detOutBits n) (decodeIntMat n n x).det

/-- **Cook's Complexity Class `DET` (Cook 1985, Section 4):**
The class of all problems `NC¹`-reducible to the integer determinant `INT_DET`. -/
def InDET (f : BoolProblem) : Prop := NC1Reduces f intDetProblem

/-- `DET` is closed downward under `≤_{NC¹}`. -/
theorem inDET_downward_closed {f g : BoolProblem} (hfg : NC1Reduces f g) (hg : InDET g) :
    InDET f :=
  nc1Reduces_trans hfg hg

/-- `INT_DET ∈ DET`. -/
theorem intDetProblem_inDET : InDET intDetProblem := nc1Reduces_refl intDetProblem

/-- `NC¹ ⊆ DET`. -/
theorem inNC1_subset_inDET {f : BoolProblem} (hf : InNC1 f) : InDET f :=
  inNC1_nc1Reduces_any hf intDetProblem

/-- **Iterated Integer Matrix Product (`ITMATPROD`):**
Given `n` matrices `A_0, …, A_{n-1} ∈ M_n(ℤ)` with `n`-bit signed entries, outputs the exact
`(2 * n^2 + 2)`-bit signed encoding of `A_0 * … * A_{n-1}`. -/
def itMatProdProblem : BoolProblem where
  inLen := fun n => n * (n * n * n)
  outLen := fun n => n * n * detOutBits n
  eval := fun n x =>
    let As : List (Matrix (Fin n) (Fin n) ℤ) := (List.finRange n).map fun t =>
      decodeIntMat n n fun idx => x ⟨t.val * (n * n * n) + idx.val, by
        have ht := t.isLt; have hi := idx.isLt; nlinarith⟩
    encodeIntMat n (detOutBits n) As.prod

/-- **Integer Matrix Powering (`MATPOW`):**
Given `A ∈ M_n(ℤ)` with `n`-bit signed entries, outputs the exact `(2 * n^2 + 2)`-bit signed
encoding of `A ^ n`. -/
def matPowProblem : BoolProblem where
  inLen := fun n => n * n * n
  outLen := fun n => n * n * detOutBits n
  eval := fun n x => encodeIntMat n (detOutBits n) ((decodeIntMat n n x) ^ n)

/-- **Integer Matrix Adjugate (`ADJUGATE`):**
Given `A ∈ M_n(ℤ)` with `n`-bit signed entries, outputs the exact `(2 * n^2 + 2)`-bit signed
encoding of `A.adjugate`. -/
def adjugateProblem : BoolProblem where
  inLen := fun n => n * n * n
  outLen := fun n => n * n * detOutBits n
  eval := fun n x => encodeIntMat n (detOutBits n) (decodeIntMat n n x).adjugate

/-- **Exact Rational Matrix Inversion (`MATINV`):**
Given `A ∈ M_n(ℤ)` with `n`-bit signed entries, outputs the exact pair `(A.adjugate, A.det)` in
`(n^2 + 1) * (2 * n^2 + 2)` bits, representing `A⁻¹ = (A.det)⁻¹ • A.adjugate` whenever `A.det ≠ 0`. -/
def matInvProblem : BoolProblem where
  inLen := fun n => n * n * n
  outLen := fun n => n * n * detOutBits n + detOutBits n
  eval := fun n x idx =>
    let A := decodeIntMat n n x
    if h : idx.val < n * n * detOutBits n then
      encodeIntMat n (detOutBits n) A.adjugate ⟨idx.val, h⟩
    else
      intToBits (detOutBits n) A.det ⟨idx.val - n * n * detOutBits n, by omega⟩

/-- **Integer Characteristic Polynomial (`CHARPOLY`):**
Given `A ∈ M_n(ℤ)` with `n`-bit signed entries, outputs all `n + 1` coefficients
`A.charpoly.coeff 0, …, A.charpoly.coeff n`, each in `charpolyOutBits n` signed bits. -/
noncomputable def charpolyProblem : BoolProblem where
  inLen := fun n => n * n * n
  outLen := fun n => (n + 1) * charpolyOutBits n
  eval := fun n x idx =>
    let A := decodeIntMat n n x
    let M := charpolyOutBits n
    have hM : 0 < M := by dsimp only [M, charpolyOutBits]; omega
    let k := idx.val / M
    intToBits M (A.charpoly.coeff k) ⟨idx.val % M, Nat.mod_lt _ hM⟩

/-- Bounded-length directed reachability predicate in an `n`-vertex digraph `E`. -/
def ReachIn (n : Nat) (E : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachIn n E k u v ∨ ∃ w : Fin n, E u w = true ∧ ReachIn n E k w v

/-- Decidability of `ReachIn` via explicit Boolean recursion. -/
def reachInBool (n : Nat) (E : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
      reachInBool n E k u v || (List.finRange n).any fun w => E u w && reachInBool n E k w v

/-- Equivalence between `reachInBool` and `ReachIn`. -/
theorem reachInBool_eq_true_iff (n : Nat) (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin n), reachInBool n E k u v = true ↔ ReachIn n E k u v
  | 0, u, v => by simp [reachInBool, ReachIn]
  | k + 1, u, v => by
      simp only [reachInBool, ReachIn, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
        true_and, Bool.and_eq_true]
      exact or_congr (reachInBool_eq_true_iff n E k u v)
        (exists_congr fun w => and_congr_right fun _ => reachInBool_eq_true_iff n E k w v)

/-- **Directed `s–t` Connectivity (`STCONN`):**
Given the `n × n` Boolean adjacency matrix of an `n`-vertex digraph, decides whether vertex `0`
reaches vertex `n - 1` within `n` steps (trivially `true` when `n = 0`). -/
def stconnProblem : BoolProblem where
  inLen := fun n => n * n
  outLen := fun _ => 1
  eval := fun n x _ =>
    if hn : n = 0 then true
    else
      let E : Fin n → Fin n → Bool := fun u v => x ⟨u.val * n + v.val, by
        have := u.isLt; have := v.isLt; nlinarith⟩
      reachInBool n E n ⟨0, by omega⟩ ⟨n - 1, by omega⟩

/-- Local edge condition for a configuration graph (used for both `L` and `NL`): each transition
`(u, v)` is either constant `false`/`true`, or tests a single input bit `x[i]` or `¬x[i]`. -/
inductive EdgeCond (inN : Nat) : Type where
  | constFalse
  | constTrue
  | posBit (i : Fin inN)
  | negBit (i : Fin inN)

/-- Evaluate a local edge condition on input `x`. -/
def EdgeCond.eval {inN : Nat} (x : Fin inN → Bool) : EdgeCond inN → Bool
  | .constFalse => false
  | .constTrue => true
  | .posBit i => x i
  | .negBit i => !(x i)

/-- A nondeterministic logspace configuration graph family (`NLGraph`) of `numStates` states with
start state `0` and accept state `numStates - 1`. -/
structure NLGraph (inN : Nat) where
  -- Number of vertices in the configuration graph (positive).
  numStates : Nat
  -- Proof that `numStates ≥ 1`.
  hPos : 1 ≤ numStates
  -- Local edge condition between each pair of configurations.
  edge : Fin numStates → Fin numStates → EdgeCond inN

/-- Evaluate an `NLGraph` by testing directed reachability from state `0` to `numStates - 1`. -/
def NLGraph.eval {inN : Nat} (G : NLGraph inN) (x : Fin inN → Bool) : Bool :=
  reachInBool G.numStates (fun u v => (G.edge u v).eval x) G.numStates
    ⟨0, by have := G.hPos; omega⟩ ⟨G.numStates - 1, by have := G.hPos; omega⟩

/-- **Concrete Nondeterministic Logspace (`InNL`):**
A decision problem (`outLen n = 1`) belongs to `NL` if it is decided by a polynomial-size family
of local-edge configuration graphs `NLGraph`. -/
def InNL (f : BoolProblem) : Prop :=
  (∀ n, f.outLen n = 1) ∧
  ∃ (G : (n : Nat) → NLGraph (f.inLen n)) (c d : Nat),
    (∀ n, (G n).numStates ≤ c * (f.inLen n + 2) ^ d) ∧
    ∀ n x j, f.eval n x j = (G n).eval x

/-! ## Section 2: Exact Algebraic Matrix-Determinant Identities over Commutative Rings -/

/-- Segment product `A_r * A_{r+1} * … * A_{s-1}` of a `Fin m`-indexed matrix sequence. -/
def segProd {R : Type} [CommRing R] {m d : Nat} (As : Fin m → Matrix (Fin d) (Fin d) R)
    (r s : Nat) : Matrix (Fin d) (Fin d) R :=
  (((List.finRange m).drop r).take (s - r)).map As |>.prod

/-- `segProd As r r = 1`. -/
theorem segProd_self {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) (r : Nat) :
    segProd As r r = 1 := by
  simp [segProd]

/-- `segProd As 0 m` equals the full list product `((List.finRange m).map As).prod`. -/
theorem segProd_full {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) :
    segProd As 0 m = ((List.finRange m).map As).prod := by
  dsimp only [segProd]
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simp)]

/-- Peeling one factor from the left of `segProd`: for `r < s ≤ m`,
`segProd As r s = As ⟨r, _⟩ * segProd As (r + 1) s`. -/
theorem segProd_cons {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) {r s : Nat} (hrs : r < s) (hsm : s ≤ m) :
    segProd As r s = As ⟨r, by omega⟩ * segProd As (r + 1) s := by
  dsimp only [segProd]
  have hr : r < (List.finRange m).length := by simp; omega
  have hdrop : (List.finRange m).drop r =
      (⟨r, by omega⟩ : Fin m) :: (List.finRange m).drop (r + 1) := by
    rw [List.drop_eq_getElem_cons hr]
    simp
  rw [hdrop, show s - r = (s - (r + 1)) + 1 by omega, List.take_succ_cons, List.map_cons,
    List.prod_cons]

/-- For a constant sequence `fun _ => A`, `segProd (fun _ => A) 0 m = A ^ m`. -/
theorem segProd_const {R : Type} [CommRing R] {m d : Nat}
    (A : Matrix (Fin d) (Fin d) R) :
    segProd (fun _ : Fin m => A) 0 m = A ^ m := by
  rw [segProd_full]
  have h : (List.finRange m).map (fun _ : Fin m => A) = List.replicate m A := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [h, List.prod_replicate]

/-- **Cook's Unit Upper-Bidiagonal Block Shift Matrix (`cookBlockMat`):**
For `m` matrices `A_0, …, A_{m-1} ∈ M_d(R)`, the `((m + 1) * d) × ((m + 1) * d)` block matrix with
`I_d` on the diagonal blocks `(r, r)`, `-A_r` on the superdiagonal blocks `(r, r + 1)`, and `0`
elsewhere. -/
def cookBlockMat {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (m + 1) × Fin d) (Fin (m + 1) × Fin d) R :=
  Matrix.of fun ⟨r, i⟩ ⟨s, j⟩ =>
    if r.val = s.val then (1 : Matrix (Fin d) (Fin d) R) i j
    else if h : s.val = r.val + 1 then -(As ⟨r.val, by have := s.isLt; omega⟩ i j)
    else 0

/-- Exact upper-triangular inverse of `cookBlockMat`: block `(r, s)` equals `segProd As r s` for
`r ≤ s` and `0` for `s < r`. -/
def cookBlockInv {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (m + 1) × Fin d) (Fin (m + 1) × Fin d) R :=
  Matrix.of fun ⟨r, i⟩ ⟨s, j⟩ =>
    if r.val ≤ s.val then segProd As r.val s.val i j else 0

/-- Exact block-matrix inverse identity `cookBlockMat As * cookBlockInv As = 1`. -/
theorem cookBlockMat_mul_cookBlockInv {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) :
    cookBlockMat As * cookBlockInv As = 1 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  dsimp only [cookBlockMat, cookBlockInv, Matrix.of_apply]
  have hrow : ∀ (t : Fin (m + 1)),
      (∑ k : Fin d,
        (if r.val = t.val then (1 : Matrix (Fin d) (Fin d) R) i k
          else if h : t.val = r.val + 1 then -(As ⟨r.val, by have := t.isLt; omega⟩ i k) else 0) *
        (if t.val ≤ s.val then segProd As t.val s.val k j else 0)) =
      if t = r then (if r.val ≤ s.val then segProd As r.val s.val i j else 0)
      else if h : t.val = r.val + 1 then
        if r.val + 1 ≤ s.val then -(As ⟨r.val, by have := t.isLt; omega⟩ * segProd As (r.val + 1) s.val) i j
        else 0
      else 0 := by
    intro t
    by_cases htr : t = r
    · subst htr
      simp only [↓reduceIte]
      by_cases hrs : t.val ≤ s.val
      · simp only [hrs, ↓reduceIte]
        rw [← Matrix.mul_apply, Matrix.one_mul]
      · simp [hrs]
    · have hne : r.val ≠ t.val := fun h => htr (Fin.ext h.symm)
      simp only [htr, hne, ↓reduceIte]
      by_cases hsucc : t.val = r.val + 1
      · simp only [hsucc, ↓reduceDIte]
        by_cases hrs : r.val + 1 ≤ s.val
        · simp only [hrs, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply]
        · simp [hrs]
      · simp [hsucc]
  simp_rw [hrow]
  by_cases hrm : r.val = m
  · have hno : ∀ t : Fin (m + 1), ¬ t.val = r.val + 1 := fun t => by have := t.isLt; omega
    have hsum : (∑ t : Fin (m + 1),
        if t = r then (if r.val ≤ s.val then segProd As r.val s.val i j else 0)
        else if h : t.val = r.val + 1 then
          if r.val + 1 ≤ s.val then -(As ⟨r.val, by have := t.isLt; omega⟩ * segProd As (r.val + 1) s.val) i j
          else 0
        else 0) = if r.val ≤ s.val then segProd As r.val s.val i j else 0 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro t _ htr; simp [htr, hno t]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hsum, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp [segProd_self, Matrix.one_apply]
    · have hlt : ¬ r.val ≤ s.val := by
        intro hle; exact hrs (Fin.ext (by have := s.isLt; omega))
      simp [hlt, hrs]
  · let rNext : Fin (m + 1) := ⟨r.val + 1, by have := r.isLt; omega⟩
    have hneNext : rNext ≠ r := fun h => by have := congrArg Fin.val h; dsimp [rNext] at this; omega
    have hsum : (∑ t : Fin (m + 1),
        if t = r then (if r.val ≤ s.val then segProd As r.val s.val i j else 0)
        else if h : t.val = r.val + 1 then
          if r.val + 1 ≤ s.val then -(As ⟨r.val, by have := t.isLt; omega⟩ * segProd As (r.val + 1) s.val) i j
          else 0
        else 0) =
        (if r.val ≤ s.val then segProd As r.val s.val i j else 0) +
        (if r.val + 1 ≤ s.val then -(As ⟨r.val, by omega⟩ * segProd As (r.val + 1) s.val) i j else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single rNext]
      · simp [hneNext, rNext]
      · intro t ht htn
        have htr : t ≠ r := (Finset.mem_erase.mp ht).1
        have hnot : ¬ t.val = r.val + 1 := fun h => htn (Fin.ext h)
        simp [htr, hnot]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hneNext, Finset.mem_univ rNext⟩) h
    rw [hsum, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      have hno : ¬ r.val + 1 ≤ r.val := by omega
      simp [hno, segProd_self, Matrix.one_apply]
    · by_cases hle : r.val ≤ s.val
      · have hlt : r.val < s.val := lt_of_le_of_ne hle (fun h => hrs (Fin.ext h))
        have hle1 : r.val + 1 ≤ s.val := by omega
        have hpeel := segProd_cons As hlt (by have := s.isLt; omega)
        simp only [hle, hle1, ↓reduceIte, hpeel, add_neg_cancel]
        have hpair : (r, i) ≠ (s, j) := fun h => hrs (congrArg Prod.fst h)
        simp [hpair]
      · have hno1 : ¬ r.val + 1 ≤ s.val := by omega
        have hpair : (r, i) ≠ (s, j) := fun h => hrs (congrArg Prod.fst h)
        simp [hle, hno1, hpair]

/-- Lexicographic embedding of `Fin (m + 1) × Fin d` into `Fin ((m + 1) * d)`. -/
def blockIdxEquiv (m d : Nat) : Fin (m + 1) × Fin d ≃ Fin ((m + 1) * d) :=
  finProdFinEquiv

/-- `cookBlockMat As` has determinant `1` over every commutative ring `[CommRing R]`. -/
theorem cookBlockMat_det {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) :
    (cookBlockMat As).det = 1 := by
  let e := blockIdxEquiv m d
  have hdet : (cookBlockMat As).det = ((cookBlockMat As).submatrix e.symm e.symm).det := by
    rw [← Matrix.det_reindex_self e (cookBlockMat As)]; rfl
  rw [hdet]
  have htri : ((cookBlockMat As).submatrix e.symm e.symm).BlockTriangular id := by
    intro a b hab
    change cookBlockMat As (e.symm a) (e.symm b) = 0
    have hlt : b.val < a.val := hab
    dsimp only [e, blockIdxEquiv, cookBlockMat, Matrix.of_apply]
    have ha := finProdFinEquiv.apply_symm_apply a
    have hb := finProdFinEquiv.apply_symm_apply b
    have haval : (finProdFinEquiv.symm a).1.val * d + (finProdFinEquiv.symm a).2.val = a.val := by
      change (a.val / d) * d + a.val % d = a.val; rw [Nat.mul_comm]; exact Nat.div_add_mod a.val d
    have hbval : (finProdFinEquiv.symm b).1.val * d + (finProdFinEquiv.symm b).2.val = b.val := by
      change (b.val / d) * d + b.val % d = b.val; rw [Nat.mul_comm]; exact Nat.div_add_mod b.val d
    have h2a := (finProdFinEquiv.symm a).2.isLt
    have h2b := (finProdFinEquiv.symm b).2.isLt
    by_cases heq : (finProdFinEquiv.symm a).1.val = (finProdFinEquiv.symm b).1.val
    · have hne2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := by
        intro h; rw [heq, h] at haval; omega
      change a.val / d = b.val / d at heq
      change a.modNat ≠ b.modNat at hne2
      simp [heq, hne2]
    · have hgt : (finProdFinEquiv.symm b).1.val < (finProdFinEquiv.symm a).1.val := by
        by_contra hge
        have h1 : (finProdFinEquiv.symm a).1.val + 1 ≤ (finProdFinEquiv.symm b).1.val := by omega
        nlinarith
      have hns : ¬ (finProdFinEquiv.symm b).1.val = (finProdFinEquiv.symm a).1.val + 1 := by omega
      simp only [heq, hns, ↓reduceIte, ↓reduceDIte]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun a _ => ?_
  change cookBlockMat As (e.symm a) (e.symm a) = 1
  simp [cookBlockMat, Matrix.one_apply]

/-- Exact adjugate identity: `(cookBlockMat As).adjugate = cookBlockInv As`. -/
theorem cookBlockMat_adjugate {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) :
    (cookBlockMat As).adjugate = cookBlockInv As := by
  calc (cookBlockMat As).adjugate
      = (cookBlockMat As).adjugate * 1 := (Matrix.mul_one _).symm
    _ = (cookBlockMat As).adjugate * (cookBlockMat As * cookBlockInv As) := by
          rw [cookBlockMat_mul_cookBlockInv]
    _ = ((cookBlockMat As).adjugate * cookBlockMat As) * cookBlockInv As :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (cookBlockMat As).det • cookBlockInv As := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = cookBlockInv As := by rw [cookBlockMat_det, one_smul]

/-- **Cramer's Adjugate Cofactor Identity (`cramer_adjugate_eq_det_updateRow`):**
Entry `(r, c)` of `M.adjugate` equals the determinant of `M` with row `c` replaced by the standard
basis vector `Pi.single r 1`. -/
theorem cramer_adjugate_eq_det_updateRow {R : Type} [CommRing R] {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (r c : ι) :
    M.adjugate r c = (M.updateRow c (Pi.single r 1)).det :=
  Matrix.adjugate_apply M r c

/-- **Cook's Iterated Matrix Product Determinant Identity (`cook85_block_det_eq_itmatprod`):**
Over every commutative ring `[CommRing R]`, entry `(i, j)` of `A_0 * … * A_{m-1}` equals the
determinant of `cookBlockMat As` with row `(Fin.last m, j)` replaced by `Pi.single (0, i) 1`. -/
theorem cook85_block_det_eq_itmatprod {R : Type} [CommRing R] {m d : Nat}
    (As : Fin m → Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    ((cookBlockMat As).updateRow (Fin.last m, j) (Pi.single (0, i) 1)).det =
      ((List.finRange m).map As).prod i j := by
  rw [← cramer_adjugate_eq_det_updateRow, cookBlockMat_adjugate]
  simp [cookBlockInv, segProd_full]

/-- **Cook's Matrix Power Determinant Identity (`cook85_block_det_eq_matpow`):**
Specializing `cook85_block_det_eq_itmatprod` to `As := fun _ => A` yields
`(A ^ m) i j = ((cookBlockMat (fun _ => A)).updateRow (Fin.last m, j) (Pi.single (0, i) 1)).det`. -/
theorem cook85_block_det_eq_matpow {R : Type} [CommRing R] {m d : Nat}
    (A : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    ((cookBlockMat (fun _ : Fin m => A)).updateRow (Fin.last m, j) (Pi.single (0, i) 1)).det =
      (A ^ m) i j := by
  rw [cook85_block_det_eq_itmatprod, ← segProd_full, segProd_const]

/-- **Bordered Adjugate Recovery of the Determinant (`det_eq_bordered_adjugate`):**
Embedding `A` inside the `(1 + n) × (1 + n)` block-diagonal matrix `fromBlocks 1 0 0 A`, entry
`(inl 0, inl 0)` of the adjugate equals `A.det` over every `[CommRing R]`. -/
theorem det_eq_bordered_adjugate {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 A).adjugate (Sum.inl 0) (Sum.inl 0) =
      A.det := by
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 A
  rw [cramer_adjugate_eq_det_updateRow]
  have hrow : B.updateRow (Sum.inl 0) (Pi.single (Sum.inl 0) 1) = B := by
    ext r c
    by_cases hr : r = Sum.inl 0
    · subst hr
      simp only [Matrix.updateRow_self]
      cases c with
      | inl c0 =>
          have hc0 : c0 = 0 := Subsingleton.elim c0 0; subst hc0
          simp [B, Matrix.fromBlocks]
      | inr c1 => simp [B, Matrix.fromBlocks]
    · simp [Matrix.updateRow_ne hr]
  rw [hrow]
  dsimp only [B]
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- **Characteristic Polynomial Evaluation Identity (`charpoly_eval_eq_det_sub`):**
Evaluating `A.charpoly` at any scalar `α : R` yields `(α • 1 - A).det`. -/
theorem charpoly_eval_eq_det_sub {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (α : R) :
    A.charpoly.eval α = (α • (1 : Matrix (Fin n) (Fin n) R) - A).det := by
  dsimp only [Matrix.charpoly]
  change (Polynomial.evalRingHom α) A.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1; ext i j
  change (A.charmatrix i j).eval α = (α • (1 : Matrix (Fin n) (Fin n) R) - A) i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.eval_neg, Polynomial.eval_C]
    simp [hij]

/-- **Vandermonde Interpolation Uniqueness for `CHARPOLY` over Fields:**
Over any field `K`, given `n + 1` pairwise distinct evaluation points `α : Fin (n + 1) → K`, the
vector of determinant values `det(α_i • I - A)` uniquely determines all `n + 1` coefficients of
`A.charpoly` via the invertible Vandermonde matrix `Matrix.vandermonde α`. -/
theorem charpoly_vandermonde_unique {K : Type} [Field K] {n : Nat}
    (A : Matrix (Fin n) (Fin n) K) (α : Fin (n + 1) → K) (hinj : Function.Injective α)
    (c : Fin (n + 1) → K)
    (heq : ∀ i : Fin (n + 1),
      (Matrix.vandermonde α).mulVec c i = (α i • (1 : Matrix (Fin n) (Fin n) K) - A).det) :
    ∀ k : Fin (n + 1), c k = A.charpoly.coeff k.val := by
  let trueC : Fin (n + 1) → K := fun k => A.charpoly.coeff k.val
  have htrue : ∀ i : Fin (n + 1),
      (Matrix.vandermonde α).mulVec trueC i = (α i • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
    intro i
    have hdeg : A.charpoly.natDegree ≤ n := by
      have := Matrix.charpoly_natDegree_eq_dim A
      simp only [Fintype.card_fin] at this; exact le_of_eq this
    rw [← charpoly_eval_eq_det_sub, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    rw [Matrix.mulVec, dotProduct]
    have hvd : (∑ k : Fin (n + 1), (Matrix.vandermonde α) i k * trueC k) =
        ∑ k : Fin (n + 1), (α i) ^ k.val * A.charpoly.coeff k.val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.vandermonde_apply, trueC]
    rw [hvd, Fin.sum_univ_eq_sum_range (fun k => (α i) ^ k * A.charpoly.coeff k) (n + 1)]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hvec : (Matrix.vandermonde α).mulVec c = (Matrix.vandermonde α).mulVec trueC := by
    funext i; rw [heq i, htrue i]
  have hdet : (Matrix.vandermonde α).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]; exact hinj
  have hunit : IsUnit (Matrix.vandermonde α).det := isUnit_iff_ne_zero.mpr hdet
  have hmul := congrArg (fun v => (Matrix.vandermonde α)⁻¹.mulVec v) hvec
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
    Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  intro k; exact congrFun hmul k

/-- Exact characteristic polynomial coefficient bound: for an `n × n` integer matrix with
`|A i j| ≤ 2 ^ n`, every coefficient of `A.charpoly` satisfies
`|A.charpoly.coeff k| < 2 ^ (charpolyOutBits n - 1)`. -/
theorem charpoly_coeff_fits_outBits {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 ^ n : ℤ)) (k : Nat) :
    -(2 ^ (charpolyOutBits n - 1) : ℤ) ≤ A.charpoly.coeff k ∧
    A.charpoly.coeff k < (2 ^ (charpolyOutBits n - 1) : ℤ) := by
  have hprod : ∀ (σ : Equiv.Perm (Fin n)) (l : List (Fin n)) (m : Nat),
      |(l.map fun i => A.charmatrix (σ i) i).prod.coeff m| ≤ (1 + (2 ^ n : ℤ)) ^ l.length := by
    intro σ l
    induction l with
    | nil =>
        intro m; simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
        by_cases hm : m = 0 <;> simp [hm, Polynomial.coeff_one]
    | cons i tl ih =>
        intro m
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have hlen : 0 ≤ (1 + (2 ^ n : ℤ)) ^ tl.length := by positivity
        by_cases hsi : σ i = i
        · rw [hsi, Matrix.charmatrix_apply_eq, sub_mul, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul]
          have h1 : |(X * (tl.map fun j => A.charmatrix (σ j) j).prod).coeff m| ≤
              (1 + (2 ^ n : ℤ)) ^ tl.length := by
            cases m with
            | zero => simp [hlen]
            | succ m' => rw [Polynomial.coeff_X_mul]; exact ih m'
          have h2 : |A i i * ((tl.map fun j => A.charmatrix (σ j) j).prod).coeff m| ≤
              (2 ^ n : ℤ) * (1 + (2 ^ n : ℤ)) ^ tl.length := by
            rw [abs_mul]
            exact mul_le_mul (hA i i) (ih m) (abs_nonneg _) (by positivity)
          have hsub := abs_sub ((X * (tl.map fun j => A.charmatrix (σ j) j).prod).coeff m)
            (A i i * ((tl.map fun j => A.charmatrix (σ j) j).prod).coeff m)
          linarith
        · rw [Matrix.charmatrix_apply_ne _ _ _ hsi, neg_mul, Polynomial.coeff_neg, abs_neg,
            Polynomial.coeff_C_mul, abs_mul]
          have h2 : |A (σ i) i| * |((tl.map fun j => A.charmatrix (σ j) j).prod).coeff m| ≤
              (2 ^ n : ℤ) * (1 + (2 ^ n : ℤ)) ^ tl.length :=
            mul_le_mul (hA (σ i) i) (ih m) (abs_nonneg _) (by positivity)
          nlinarith
  have hmain : |A.charpoly.coeff k| ≤ (n.factorial : ℤ) * (1 + (2 ^ n : ℤ)) ^ n := by
    dsimp only [Matrix.charpoly]
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, A.charmatrix (σ i) i).coeff k|
        ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ • ∏ i : Fin n, A.charmatrix (σ i) i).coeff k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 + (2 ^ n : ℤ)) ^ n := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : |(Equiv.Perm.sign σ • ∏ i : Fin n, A.charmatrix (σ i) i).coeff k| =
              |(∏ i : Fin n, A.charmatrix (σ i) i).coeff k| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, Fin.prod_univ_def]
          simpa using hprod σ (List.finRange n) k
      _ = (n.factorial : ℤ) * (1 + (2 ^ n : ℤ)) ^ n := by simp [Fintype.card_perm]
  have hbase : (1 + (2 ^ n : ℤ)) ≤ (2 ^ (n + 1) : ℤ) := by
    have : (1 : ℤ) ≤ (2 ^ n : ℤ) := by exact_mod_cast Nat.one_le_pow n 2 (by decide)
    rw [pow_succ]; linarith
  have hpow : (1 + (2 ^ n : ℤ)) ^ n ≤ (2 ^ (n * n + n) : ℤ) := by
    calc (1 + (2 ^ n : ℤ)) ^ n ≤ (2 ^ (n + 1) : ℤ) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = (2 ^ ((n + 1) * n) : ℤ) := (pow_mul 2 (n + 1) n).symm
      _ = (2 ^ (n * n + n) : ℤ) := by rw [show (n + 1) * n = n * n + n by ring]
  have hfac : (n.factorial : ℤ) ≤ (2 ^ (n * n) : ℤ) := by exact_mod_cast factorial_le_two_pow_sq n
  have hprodB : (n.factorial : ℤ) * (1 + (2 ^ n : ℤ)) ^ n ≤ (2 ^ (2 * n * n + n) : ℤ) := by
    calc (n.factorial : ℤ) * (1 + (2 ^ n : ℤ)) ^ n
        ≤ (2 ^ (n * n) : ℤ) * (2 ^ (n * n + n) : ℤ) :=
          mul_le_mul hfac hpow (by positivity) (by positivity)
      _ = (2 ^ (2 * n * n + n) : ℤ) := by rw [← pow_add, show n * n + (n * n + n) = 2 * n * n + n by ring]
  have hlt : (2 ^ (2 * n * n + n) : ℤ) < (2 ^ (charpolyOutBits n - 1) : ℤ) := by
    dsimp only [charpolyOutBits]
    have h1 : 2 * n * n + n + 4 - 1 = (2 * n * n + n) + 3 := by omega
    conv_rhs => rw [h1, pow_add, show (2 ^ 3 : ℤ) = 8 by norm_num]
    have : (0 : ℤ) < (2 ^ (2 * n * n + n) : ℤ) := by positivity
    linarith
  have habs : |A.charpoly.coeff k| < (2 ^ (charpolyOutBits n - 1) : ℤ) := by linarith
  exact ⟨le_of_lt (abs_lt.mp habs).1, (abs_lt.mp habs).2⟩

/-- **Sign-Extension of Two's-Complement Bit Vectors (`signExtBool`):**
Extends a `W₁`-bit vector (`1 ≤ W₁ ≤ W₂`) to `W₂` bits by repeating the sign bit `bs ⟨W₁ - 1, _⟩`. -/
def signExtBool {W₁ : Nat} (W₂ : Nat) (bs : Fin W₁ → Bool) : Fin W₂ → Bool :=
  if h0 : W₁ = 0 then fun _ => false
  else fun i => if hi : i.val < W₁ then bs ⟨i.val, hi⟩ else bs ⟨W₁ - 1, by omega⟩

/-- Sign-extension preserves the signed two's-complement integer value `bitsToInt` whenever
`1 ≤ W₁ ≤ W₂`. -/
theorem bitsToInt_signExtBool {W₁ W₂ : Nat} (h1 : 1 ≤ W₁) (h12 : W₁ ≤ W₂) (bs : Fin W₁ → Bool) :
    bitsToInt (signExtBool W₂ bs) = bitsToInt bs := by
  have hne1 : W₁ ≠ 0 := by omega
  have hne2 : W₂ ≠ 0 := by omega
  have hnat : ∀ (k : Nat),
      bitsToNat (signExtBool (W₁ + k) bs) =
        bitsToNat bs + (if bs ⟨W₁ - 1, by omega⟩ then 2 ^ (W₁ + k) - 2 ^ W₁ else 0) := by
    intro k; induction k with
    | zero =>
        simp only [Nat.add_zero, Nat.sub_self, ite_self, Nat.add_zero]
        congr 1; funext i; simp [signExtBool, hne1, i.isLt]
    | succ k ih =>
        rw [show W₁ + (k + 1) = (W₁ + k) + 1 by omega, bitsToNat_snoc]
        have hlow : (fun i : Fin (W₁ + k) => signExtBool ((W₁ + k) + 1) bs i.castSucc) =
            signExtBool (W₁ + k) bs := by
          funext i; dsimp only [signExtBool]; simp only [hne1, ↓reduceDIte, Fin.val_castSucc]
        have htop : signExtBool ((W₁ + k) + 1) bs (Fin.last (W₁ + k)) = bs ⟨W₁ - 1, by omega⟩ := by
          dsimp only [signExtBool]; simp [hne1, show ¬ (W₁ + k < W₁) by omega]
        rw [hlow, htop, ih]
        have hpow1 : 2 ^ W₁ ≤ 2 ^ (W₁ + k) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : 2 ^ ((W₁ + k) + 1) = 2 ^ (W₁ + k) + 2 ^ (W₁ + k) := by
          rw [Nat.pow_succ]; ring
        by_cases hs : bs ⟨W₁ - 1, by omega⟩ = true
        · simp only [hs, ↓reduceIte]
          rw [hpow2, Nat.add_assoc, Nat.sub_add_comm hpow1]
        · simp [hs]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h12
  have hmsb : signExtBool (W₁ + k) bs ⟨W₁ + k - 1, by omega⟩ = bs ⟨W₁ - 1, by omega⟩ := by
    dsimp only [signExtBool]; simp only [hne1, ↓reduceDIte]
    by_cases hlt : W₁ + k - 1 < W₁
    · have hk0 : k = 0 := by omega
      subst hk0; simp
    · simp [hlt]
  dsimp only [bitsToInt]
  simp only [hne1, hne2, ↓reduceDIte, hmsb, hnat k]
  have hpow1 : (2 ^ W₁ : ℤ) ≤ (2 ^ (W₁ + k) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : W₁ ≤ W₁ + k)
  cases bs ⟨W₁ - 1, by omega⟩
  · simp
  · simp only [↓reduceIte, Nat.cast_add]
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by omega))]
    push_cast; ring

/-- Padding an `m × m` matrix `A` with `1`s on the diagonal to dimension `N × N` (`padDiagOne`). -/
def padDiagOne {R : Type} [Zero R] [One R] {m : Nat} (N : Nat) (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

/-- Padding with diagonal `1`s preserves the determinant whenever `m ≤ N`. -/
theorem padDiagOne_det {R : Type} [CommRing R] {m N : Nat} (hm : m ≤ N)
    (A : Matrix (Fin m) (Fin m) R) :
    (padDiagOne N A).det = A.det := by
  let e : Fin m ⊕ Fin (N - m) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega : m + (N - m) = N))
  have hre : (padDiagOne N A).det = ((padDiagOne N A).submatrix e e).det := by
    rw [← Matrix.det_reindex_self e.symm (padDiagOne N A)]; rfl
  rw [hre]
  have hblk : (padDiagOne N A).submatrix e e = Matrix.fromBlocks A 0 0 1 := by
    ext r c; cases r with
    | inl r0 =>
        cases c with
        | inl c0 => simp [e, padDiagOne, Matrix.fromBlocks, r0.isLt, c0.isLt]
        | inr c1 =>
            have hge : ¬ (m + c1.val < m) := by omega
            simp [e, padDiagOne, Matrix.fromBlocks, r0.isLt, hge]
    | inr r1 =>
        cases c with
        | inl c0 =>
            have hge : ¬ (m + r1.val < m) := by omega
            have hne : m + r1.val ≠ c0.val := by have := c0.isLt; omega
            simp [e, padDiagOne, Matrix.fromBlocks, hge, Fin.ext_iff, hne]
        | inr c1 =>
            have hge : ¬ (m + r1.val < m) := by omega
            simp [e, padDiagOne, Matrix.fromBlocks, hge, Matrix.one_apply, Fin.ext_iff]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private theorem testBit_add_mul_two_pow_lt (x y k i : Nat) (hi : i < k) :
    (x + y * 2 ^ k).testBit i = x.testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    conv_lhs => rw [show k = i + (1 + (k - i - 1)) by omega]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [hpow, ← Nat.mul_assoc, Nat.mul_comm y (2 ^ i), Nat.mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have hmod : (x / 2 ^ i + y * (2 * 2 ^ (k - i - 1))) % 2 = (x / 2 ^ i) % 2 := by
    rw [show y * (2 * 2 ^ (k - i - 1)) = 2 * (y * 2 ^ (k - i - 1)) by ring,
      Nat.add_mul_mod_self_left]
  rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]

private theorem testBit_add_mul_two_pow_ge (x y k b : Nat) (hx : x < 2 ^ k) :
    (x + y * 2 ^ k).testBit (k + b) = y.testBit b := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hx, Nat.zero_add]

/-- **Kronecker / Radix-`2^M` Recovery of Integer Characteristic Polynomial Coefficients:**
For `A : Matrix (Fin n) (Fin n) ℤ` with `|A i j| ≤ 2 ^ n`, let `M := charpolyOutBits n` and
`S := ∑ k < n + 1, 2 ^ (M - 1) * 2 ^ (k * M)`. Adding `S` to `P := (2 ^ M • 1 - A).det` packs all
`n + 1` shifted coefficients `c_k + 2 ^ (M - 1)` into disjoint `M`-bit slices of the nonnegative
integer `P + S < 2 ^ ((n + 1) * M)`. Flipping the top bit of each slice recovers `intToBits M c_k`. -/
theorem charpoly_kronecker_recovery {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 ^ n : ℤ)) :
    let M := charpolyOutBits n
    let L := (n + 1) * M
    let P : ℤ := ((2 ^ M : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - A).det
    let S : Nat := ∑ k ∈ Finset.range (n + 1), 2 ^ (M - 1) * 2 ^ (k * M)
    (0 ≤ P + (S : ℤ) ∧ P + (S : ℤ) < (2 ^ L : ℤ)) ∧
    ∀ idx : Fin L,
      let hM : 0 < M := by dsimp only [M, charpolyOutBits]; omega
      let b := idx.val % M
      intToBits M (A.charpoly.coeff (idx.val / M)) ⟨b, Nat.mod_lt _ hM⟩ =
        if b = M - 1 then !((P + (S : ℤ)).toNat.testBit idx.val)
        else (P + (S : ℤ)).toNat.testBit idx.val := by
  dsimp only
  set M := charpolyOutBits n
  have hMpos : 1 ≤ M := by dsimp only [M, charpolyOutBits]; omega
  set L := (n + 1) * M
  set P : ℤ := ((2 ^ M : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - A).det
  set S : Nat := ∑ k ∈ Finset.range (n + 1), 2 ^ (M - 1) * 2 ^ (k * M)
  have hdeg : A.charpoly.natDegree ≤ n := by
    have := Matrix.charpoly_natDegree_eq_dim A
    simp only [Fintype.card_fin] at this; exact le_of_eq this
  have hPsum : P = ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k * ((2 ^ M : ℤ) ^ k) := by
    dsimp only [P]
    rw [← charpoly_eval_eq_det_sub, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  let d : Nat → Nat := fun k => (A.charpoly.coeff k + (2 ^ (M - 1) : ℤ)).toNat
  have hd_cast : ∀ k, (d k : ℤ) = A.charpoly.coeff k + (2 ^ (M - 1) : ℤ) := fun k => by
    have hb := (charpoly_coeff_fits_outBits A hA k).1
    dsimp only [d, M] at *; omega
  have hd_lt : ∀ k, d k < 2 ^ M := fun k => by
    have hb := charpoly_coeff_fits_outBits A hA k
    have hpow : (2 ^ M : ℤ) = 2 * (2 ^ (M - 1) : ℤ) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      ring
    have hltZ : (d k : ℤ) < (2 ^ M : ℤ) := by rw [hd_cast k]; dsimp only [M] at *; linarith
    exact_mod_cast hltZ
  have hPS : P + (S : ℤ) = ((∑ k ∈ Finset.range (n + 1), d k * 2 ^ (k * M) : Nat) : ℤ) := by
    rw [hPsum]
    push_cast [S]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd_cast k, show ((2 ^ M : ℤ) ^ k) = (2 ^ (k * M) : ℤ) by rw [← pow_mul, Nat.mul_comm]]
    ring
  have hsumLt : ∀ m, (∑ k ∈ Finset.range m, d k * 2 ^ (k * M)) < 2 ^ (m * M) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, show (m + 1) * M = m * M + M by ring, Nat.pow_add]
        have hdm : d m + 1 ≤ 2 ^ M := hd_lt m
        have : (d m + 1) * 2 ^ (m * M) ≤ 2 ^ M * 2 ^ (m * M) := Nat.mul_le_mul_right _ hdm
        have : 2 ^ (m * M) * 2 ^ M = 2 ^ M * 2 ^ (m * M) := Nat.mul_comm _ _
        linarith
  have hbounds : 0 ≤ P + (S : ℤ) ∧ P + (S : ℤ) < (2 ^ L : ℤ) := by
    rw [hPS]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast hsumLt (n + 1)⟩
  have hbitSum : ∀ (m q b : Nat), q < m → b < M →
      (∑ k ∈ Finset.range m, d k * 2 ^ (k * M)).testBit (q * M + b) = (d q).testBit b := by
    intro m; induction m with
    | zero => intro _ _ hq _; omega
    | succ m ih =>
        intro q b hq hb
        rw [Finset.sum_range_succ]
        have hlow := hsumLt m
        by_cases hqm : q < m
        · have hidx : q * M + b < m * M := by nlinarith
          rw [testBit_add_mul_two_pow_lt _ _ _ _ hidx, ih q b hqm hb]
        · have hqeq : q = m := by omega
          subst hqeq
          rw [testBit_add_mul_two_pow_ge _ _ _ _ hlow]
  refine ⟨hbounds, fun idx => ?_⟩
  have htoNat : (P + (S : ℤ)).toNat = ∑ k ∈ Finset.range (n + 1), d k * 2 ^ (k * M) := by
    rw [hPS]; exact Int.toNat_natCast _
  set q := idx.val / M
  set b := idx.val % M
  have hq : q < n + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt
  have hb : b < M := Nat.mod_lt _ (by omega)
  have hidxEq : idx.val = q * M + b := by
    have := Nat.div_add_mod idx.val M; dsimp only [q, b]; rw [Nat.mul_comm]; exact this.symm
  have hbitR : (P + (S : ℤ)).toNat.testBit idx.val = (d q).testBit b := by
    rw [htoNat, hidxEq, hbitSum (n + 1) q b hq hb]
  rw [hbitR]
  have : NeZero (2 ^ M) := ⟨Nat.ne_of_gt (Nat.two_pow_pos M)⟩
  have hval : ((A.charpoly.coeff q : ZMod (2 ^ M)).val) =
      (d q + 2 ^ (M - 1)) % 2 ^ M := by
    have hpow2 : (2 ^ M : Nat) = 2 ^ (M - 1) + 2 ^ (M - 1) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega, Nat.pow_succ]
      ring
    have hz : ((d q + 2 ^ (M - 1) : Nat) : ZMod (2 ^ M)) = (A.charpoly.coeff q : ZMod (2 ^ M)) := by
      have hZ : ((d q : ℤ) + (2 ^ (M - 1) : ℤ)) = A.charpoly.coeff q + (2 ^ M : ℤ) := by
        rw [hd_cast q]; have : (2 ^ M : ℤ) = (2 ^ (M - 1) : ℤ) + (2 ^ (M - 1) : ℤ) := by
          exact_mod_cast hpow2
        linarith
      have hcast := congrArg (fun z : ℤ => (z : ZMod (2 ^ M))) hZ
      push_cast at hcast
      have h0 : ((2 : ZMod (2 ^ M)) ^ M) = 0 := by
        have h := ZMod.natCast_self (2 ^ M); push_cast at h; exact h
      rw [h0, add_zero] at hcast
      simpa using hcast
    rw [← hz, ZMod.val_natCast]
  dsimp only [intToBits, zmodToBits, natToBits]
  change (A.charpoly.coeff q : ZMod (2 ^ M)).val.testBit b =
    if b = M - 1 then !(d q).testBit b else (d q).testBit b
  rw [hval, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
  by_cases htop : b = M - 1
  · rw [htop]; simp only [↓reduceIte]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.add_div_right _ (Nat.two_pow_pos _)]
    have hdivLt : d q / 2 ^ (M - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have : 2 * 2 ^ (M - 1) = 2 ^ M := by
        conv_rhs => rw [show M = (M - 1) + 1 by omega, Nat.pow_succ]
        ring
      have := hd_lt q; omega
    match hq2 : d q / 2 ^ (M - 1) with
    | 0 => decide
    | 1 => decide
    | _ + 2 => omega
  · simp only [htop, ↓reduceIte]
    have hltb : b < M - 1 := by omega
    have hmul : d q + 2 ^ (M - 1) = d q + 1 * 2 ^ (M - 1) := by ring
    rw [hmul, testBit_add_mul_two_pow_lt _ _ _ _ hltb]

/-- Integer adjacency matrix with self-loops on `0..n-1` padded with zeros to dimension `N × N`. -/
def stconnAdjMat (n N : Nat) (E : Fin n → Fin n → Bool) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then
        if i.val = j.val ∨ E ⟨i.val, hi⟩ ⟨j.val, hj⟩ = true then 1 else 0
      else 0
    else 0

/-- Every entry of `stconnAdjMat n N E` is `0` or `1`, hence nonnegative and `≤ 1`. -/
theorem stconnAdjMat_nonneg_le_one (n N : Nat) (E : Fin n → Fin n → Bool) (i j : Fin N) :
    0 ≤ stconnAdjMat n N E i j ∧ stconnAdjMat n N E i j ≤ 1 := by
  dsimp only [stconnAdjMat, Matrix.of_apply]; split_ifs <;> omega

/-- Powers of `stconnAdjMat n N E` have nonnegative entries and vanish outside `[0, n) × [0, n)`. -/
theorem stconnAdjMat_pow_nonneg (n N : Nat) (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (i j : Fin N), 0 ≤ ((stconnAdjMat n N E) ^ k) i j
  | 0, i, j => by simp [Matrix.one_apply]; split_ifs <;> omega
  | k + 1, i, j => by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ =>
        mul_nonneg (stconnAdjMat_nonneg_le_one n N E i w).1 (stconnAdjMat_pow_nonneg n N E k w j)

/-- Exact correspondence between positive entries of `(stconnAdjMat n N E) ^ k` and `ReachIn n E k`. -/
theorem stconnAdjMat_pow_pos_iff (n N : Nat) (hn : n ≤ N) (E : Fin n → Fin n → Bool) :
    ∀ (k : Nat) (u v : Fin n),
      0 < ((stconnAdjMat n N E) ^ k) ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔ ReachIn n E k u v
  | 0, u, v => by
      simp only [pow_zero, Matrix.one_apply, ReachIn, Fin.ext_iff]
      split_ifs with h <;> simp [h]
  | k + 1, u, v => by
      rw [pow_succ', Matrix.mul_apply]
      have hterm : ∀ w : Fin N, 0 ≤ stconnAdjMat n N E ⟨u.val, by omega⟩ w *
          ((stconnAdjMat n N E) ^ k) w ⟨v.val, by omega⟩ := fun w =>
        mul_nonneg (stconnAdjMat_nonneg_le_one n N E _ w).1 (stconnAdjMat_pow_nonneg n N E k w _)
      rw [Finset.sum_pos_iff_of_nonneg (fun w _ => hterm w)]
      constructor
      · rintro ⟨w, _, hwpos⟩
        have h1 : 0 < stconnAdjMat n N E ⟨u.val, by omega⟩ w := by
          by_contra hle; have h0 : stconnAdjMat n N E ⟨u.val, by omega⟩ w = 0 := by
            have := (stconnAdjMat_nonneg_le_one n N E ⟨u.val, by omega⟩ w).1; omega
          rw [h0, zero_mul] at hwpos; omega
        have h2 : 0 < ((stconnAdjMat n N E) ^ k) w ⟨v.val, by omega⟩ := by
          by_contra hle; have h0 : ((stconnAdjMat n N E) ^ k) w ⟨v.val, by omega⟩ = 0 := by
            have := stconnAdjMat_pow_nonneg n N E k w ⟨v.val, by omega⟩; omega
          rw [h0, mul_zero] at hwpos; omega
        have hwlt : w.val < n := by
          by_contra hge; dsimp only [stconnAdjMat, Matrix.of_apply] at h1
          simp [u.isLt, hge] at h1
        have hstep : u.val = w.val ∨ E u ⟨w.val, hwlt⟩ = true := by
          dsimp only [stconnAdjMat, Matrix.of_apply] at h1
          simp only [u.isLt, hwlt, ↓reduceDIte] at h1
          by_contra hnot; simp [hnot] at h1
        have hreach : ReachIn n E k ⟨w.val, hwlt⟩ v :=
          (stconnAdjMat_pow_pos_iff n N hn E k ⟨w.val, hwlt⟩ v).mp h2
        rcases hstep with heq | hedge
        · left; have : (⟨w.val, hwlt⟩ : Fin n) = u := Fin.ext heq.symm
          rwa [← this]
        · right; exact ⟨⟨w.val, hwlt⟩, hedge, hreach⟩
      · intro hr
        rcases hr with hrk | ⟨w, hwE, hrw⟩
        · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, mul_pos ?_ ?_⟩
          · dsimp only [stconnAdjMat, Matrix.of_apply]; simp [u.isLt]
          · exact (stconnAdjMat_pow_pos_iff n N hn E k u v).mpr hrk
        · refine ⟨⟨w.val, by omega⟩, Finset.mem_univ _, mul_pos ?_ ?_⟩
          · dsimp only [stconnAdjMat, Matrix.of_apply]; simp [u.isLt, w.isLt, hwE]
          · exact (stconnAdjMat_pow_pos_iff n N hn E k w v).mpr hrw

/-- Monotonicity of `ReachIn` in the step bound. -/
theorem reachIn_mono {n : Nat} {E : Fin n → Fin n → Bool} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {u v : Fin n} (h : ReachIn n E k₁ u v) : ReachIn n E k₂ u v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact h
  | succ d ih => exact Or.inl ih

/-- Pigeonhole path-shortening: any directed walk in an `n`-vertex digraph can be shortened to
length at most `n` (in fact `< n`). -/
theorem reachIn_shorten {n : Nat} {E : Fin n → Fin n → Bool} :
    ∀ (k : Nat) (u v : Fin n), ReachIn n E k u v → ReachIn n E n u v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro u v h
      by_cases hkn : k ≤ n
      · exact reachIn_mono hkn h
      · -- Extract a concrete walk `f : Fin (k + 1) → Fin n` of length `≤ k` with `f 0 = u, f k = v`.
        have hwalk : ∀ (m : Nat) (a b : Fin n), ReachIn n E m a b →
            ∃ (len : Nat) (f : Fin (len + 1) → Fin n), len ≤ m ∧ f 0 = a ∧ f (Fin.last len) = b ∧
              ∀ i : Fin len, E (f i.castSucc) (f i.succ) = true := by
          intro m; induction m with
          | zero =>
              intro a b hab; subst hab
              exact ⟨0, fun _ => a, le_refl 0, rfl, rfl, fun i => Fin.elim0 i⟩
          | succ m ihm =>
              intro a b hab; rcases hab with h0 | ⟨w, hwE, hwb⟩
              · obtain ⟨len, f, hle, h0, hl, hed⟩ := ihm a b h0
                exact ⟨len, f, by omega, h0, hl, hed⟩
              · obtain ⟨len, f, hle, h0, hl, hed⟩ := ihm w b hwb
                refine ⟨len + 1, Fin.cons a f, by omega, rfl, by simpa using hl, fun i => ?_⟩
                refine Fin.cases ?_ ?_ i
                · simpa [h0] using hwE
                · intro j; exact hed j
        obtain ⟨len, f, hle, h0, hl, hed⟩ := hwalk k u v h
        by_cases hlen : len ≤ n
        · -- Reconstruct `ReachIn n E len u v` from walk `f`.
          have hrec : ∀ (r : Nat) (g : Fin (r + 1) → Fin n),
              (∀ i : Fin r, E (g i.castSucc) (g i.succ) = true) →
              ReachIn n E r (g 0) (g (Fin.last r)) := by
            intro r; induction r with
            | zero => intro g _; rfl
            | succ r ihr =>
                intro g hg; right
                refine ⟨g (Fin.succ 0), hg 0, ?_⟩
                exact ihr (fun j => g j.succ) (fun j => hg j.succ)
          rw [← h0, ← hl]
          exact reachIn_mono hlen (hrec len f hed)
        · -- Pigeonhole: `n < len < len + 1`, so `f` repeats a vertex `i < j`.
          have hcard : Fintype.card (Fin n) < Fintype.card (Fin (len + 1)) := by simp; omega
          obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
          have hord : ∃ (a b : Fin (len + 1)), a.val < b.val ∧ f a = f b := by
            rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact ⟨i, j, hlt, hfeq⟩
            · exact ⟨j, i, hgt, hfeq.symm⟩
          obtain ⟨a, b, hab, hfab⟩ := hord
          -- Splice out `(a, b]` to get a strictly shorter walk of length `len' = a + (len - b) < len ≤ k`.
          let len' := a.val + (len - b.val)
          have hlt' : len' < k := by have := b.isLt; omega
          let g : Fin (len' + 1) → Fin n := fun t =>
            if ht : t.val ≤ a.val then f ⟨t.val, by omega⟩
            else f ⟨b.val + (t.val - a.val), by have := t.isLt; omega⟩
          have hg0 : g 0 = u := by dsimp only [g]; simp [h0]
          have hgl : g (Fin.last len') = v := by
            dsimp only [g, Fin.last]
            by_cases hle' : len' ≤ a.val
            · have hbL : b.val = len := by have := b.isLt; omega
              have hlenEq : len' = a.val := by omega
              simp only [hle', ↓reduceDIte]
              have : (⟨len', by omega⟩ : Fin (len + 1)) = a := Fin.ext hlenEq
              rw [this, hfab]
              have : b = Fin.last len := Fin.ext hbL
              rw [this, hl]
            · simp only [hle', ↓reduceDIte]
              have : (⟨b.val + (len' - a.val), by omega⟩ : Fin (len + 1)) = Fin.last len :=
                Fin.ext (by dsimp [len']; omega)
              rw [this, hl]
          have hged : ∀ t : Fin len', E (g t.castSucc) (g t.succ) = true := by
            intro t; dsimp only [g]
            by_cases ht1 : t.val < a.val
            · have ht2 : t.val ≤ a.val := by omega
              have ht3 : t.val + 1 ≤ a.val := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, ht2, ht3, ↓reduceDIte]
              exact hed ⟨t.val, by omega⟩
            · by_cases ht2 : t.val = a.val
              · have ht3 : ¬ (a.val + 1 ≤ a.val) := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, ht2, le_refl, ht3, ↓reduceDIte]
                have haeq : (⟨a.val, by omega⟩ : Fin (len + 1)) = a := Fin.ext rfl
                rw [haeq, hfab]
                have hblt : b.val < len := by have := t.isLt; dsimp [len'] at this; omega
                have h1 : f b = f (⟨b.val, hblt⟩ : Fin len).castSucc := congrArg f (Fin.ext rfl)
                have h2 : f ⟨b.val + (a.val + 1 - a.val), by omega⟩ =
                    f (⟨b.val, hblt⟩ : Fin len).succ := congrArg f (Fin.ext (by simp))
                rw [h1, h2]; exact hed ⟨b.val, hblt⟩
              · have htA : ¬ (t.val ≤ a.val) := by omega
                have htB : ¬ (t.val + 1 ≤ a.val) := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, htA, htB, ↓reduceDIte]
                have hlt : b.val + (t.val - a.val) < len := by
                  have := t.isLt; dsimp [len'] at this; omega
                have h1 : (⟨b.val + (t.val - a.val), by omega⟩ : Fin (len + 1)) =
                    (⟨b.val + (t.val - a.val), hlt⟩ : Fin len).castSucc := Fin.ext rfl
                have h2 : (⟨b.val + (t.val + 1 - a.val), by omega⟩ : Fin (len + 1)) =
                    (⟨b.val + (t.val - a.val), hlt⟩ : Fin len).succ := Fin.ext (by simp; omega)
                rw [h1, h2]; exact hed ⟨b.val + (t.val - a.val), hlt⟩
          have hrec : ∀ (r : Nat) (g' : Fin (r + 1) → Fin n),
              (∀ i : Fin r, E (g' i.castSucc) (g' i.succ) = true) →
              ReachIn n E r (g' 0) (g' (Fin.last r)) := by
            intro r; induction r with
            | zero => intro g' _; rfl
            | succ r ihr =>
                intro g' hg'; right
                refine ⟨g' (Fin.succ 0), hg' 0, ?_⟩
                exact ihr (fun j => g' j.succ) (fun j => hg' j.succ)
          have hshorter : ReachIn n E len' u v := by rw [← hg0, ← hgl]; exact hrec len' g hged
          exact ih len' hlt' u v hshorter

/-- **Exact `STCONN` Matrix-Power Characterization (`stconn_iff_matpow_nonzero`):**
For any `n ≥ 1`, `N ≥ n`, and `n`-vertex digraph `E`, `ReachIn n E n 0 (n - 1)` holds if and only
if entry `(0, n - 1)` of `(stconnAdjMat n N E) ^ N` is nonzero. -/
theorem stconn_iff_matpow_nonzero {n N : Nat} (hpos : 1 ≤ n) (hn : n ≤ N)
    (E : Fin n → Fin n → Bool) :
    ((stconnAdjMat n N E) ^ N) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 ↔
      ReachIn n E n ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hnn := stconnAdjMat_pow_nonneg n N E N ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  have hne_iff : ((stconnAdjMat n N E) ^ N) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 ↔
      0 < ((stconnAdjMat n N E) ^ N) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by omega
  rw [hne_iff, stconnAdjMat_pow_pos_iff n N hn E N ⟨0, by omega⟩ ⟨n - 1, by omega⟩]
  exact ⟨reachIn_shorten N _ _, reachIn_mono hn⟩

/-! ## Section 3: Oracle-Circuit Combinators and `STCONN`, `NL`, `MATPOW`, `ITMATPROD` Reductions -/

/-- Builder extension invariant for oracle-augmented circuits (size and depth bounds without
requiring oracle-freeness). -/
structure OracleBounds {g : BoolProblem} {inN : Nat}
    (b b' : NCBuilder g inN) (S D : Nat) : Prop where
  -- `b` is a prefix of `b'`.
  pref : b.IsPrefix b'
  -- Size growth bound.
  size_le : b'.size ≤ b.size + S
  -- Depth bound.
  depth_le : b'.depth ≤ max b.depth D

/-- Forget oracle-freeness from `BuildBounds` to obtain `OracleBounds`. -/
theorem toOracleBounds {g : BoolProblem} {inN S D : Nat} {b₁ b₂ : NCBuilder g inN}
    (h : BuildBounds b₁ b₂ S D) : OracleBounds b₁ b₂ S D :=
  ⟨h.pref, h.size_le, h.depth_le⟩

/-- Reflexivity of `OracleBounds`. -/
theorem OracleBounds.refl {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) (S D : Nat) :
    OracleBounds b b S D :=
  ⟨NCBuilder.IsPrefix.refl b, Nat.le_add_right _ _, Nat.le_max_left _ _⟩

/-- Transitivity of `OracleBounds`. -/
theorem OracleBounds.trans {g : BoolProblem} {inN S₁ S₂ D₁ D₂ : Nat}
    {b₁ b₂ b₃ : NCBuilder g inN}
    (h₁ : OracleBounds b₁ b₂ S₁ D₁) (h₂ : OracleBounds b₂ b₃ S₂ D₂) :
    OracleBounds b₁ b₃ (S₁ + S₂) (max D₁ D₂) :=
  ⟨h₁.pref.trans h₂.pref,
   by have := h₁.size_le; have := h₂.size_le; omega,
   by have := h₁.depth_le; have := h₂.depth_le; omega⟩

/-- Monotonicity of `OracleBounds`. -/
theorem OracleBounds.mono {g : BoolProblem} {inN S₁ S₂ D₁ D₂ : Nat}
    {b₁ b₂ : NCBuilder g inN}
    (h : OracleBounds b₁ b₂ S₁ D₁) (hS : S₁ ≤ S₂) (hD : D₁ ≤ D₂) :
    OracleBounds b₁ b₂ S₂ D₂ :=
  ⟨h.pref, by have := h.size_le; omega, by have := h.depth_le; omega⟩

/-- `OracleBounds` wrapper for `NCBuilder.emitOracle`. -/
theorem emitOracle_bounds {g : BoolProblem} {inN D : Nat} (b : NCBuilder g inN)
    (q : Nat) (args : Fin (g.inLen q) → WireRef inN) (hargs : ∀ i, b.WireOk D (args i)) :
    let res := b.emitOracle q args
    let dOut := D + oracleGateDepth (g.inLen q)
    OracleBounds b res.1 (g.inLen q + 1) dOut ∧
    (∀ j, res.1.WireOk dOut (res.2 j)) ∧
    ∀ x j, res.1.evalWire x (res.2 j) = g.eval q (fun i => b.evalWire x (args i)) j := by
  have hs := b.emitOracle_spec q args hargs
  exact ⟨⟨hs.1, by omega, hs.2.2.1⟩, hs.2.2.2.1, hs.2.2.2.2⟩

/-- Oracle-builder specification for `emitFinMap`. -/
theorem emitFinMap_oracle_spec {g : BoolProblem} {inN : Nat} {α : Type} {m : Nat}
    (b : NCBuilder g inN) (f : Fin m → NCBuilder g inN → NCBuilder g inN × α)
    (P : NCBuilder g inN → Fin m → α → Prop)
    (hPmono : ∀ {b₁ b₂ : NCBuilder g inN}, b₁.IsPrefix b₂ → ∀ i a, P b₁ i a → P b₂ i a)
    (S_step D_max : Nat)
    (hStep : ∀ (i : Fin m) (b' : NCBuilder g inN), b.IsPrefix b' →
      let res := f i b'
      OracleBounds b' res.1 S_step D_max ∧ P res.1 i res.2) :
    let res := emitFinMap b f
    OracleBounds b res.1 (m * S_step) D_max ∧ ∀ i : Fin m, P res.1 i (res.2 i) := by
  induction m with
  | zero => exact ⟨by simpa [emitFinMap] using OracleBounds.refl b 0 D_max, fun i => Fin.elim0 i⟩
  | succ m ih =>
      dsimp only [emitFinMap]
      have h1 := ih (fun i => f i.castSucc) (fun b' i a => P b' i.castSucc a)
        (fun hp i a h => hPmono hp i.castSucc a h) (fun i b' hp => hStep i.castSucc b' hp)
      have h2 := hStep (Fin.last m) (emitFinMap b (fun i => f i.castSucc)).1 h1.1.pref
      have hmul : (m + 1) * S_step = m * S_step + S_step := by ring
      refine ⟨(h1.1.trans h2.1).mono (by omega) (by omega), fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simpa [Fin.snoc] using h2.2
      · intro j; simp only [Fin.snoc_castSucc]; exact hPmono h2.1.pref j.castSucc _ (h1.2 j)

/-- One pairwise OR reduction layer for balanced OR-trees. -/
def emitOrLayer {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN) :
    List (WireRef inN) → NCBuilder g inN × List (WireRef inN)
  | [] => (b, [])
  | [u] => (b, [u])
  | u :: v :: rest =>
      let (b1, uv) := b.emitOr u v
      let (b2, tl) := emitOrLayer b1 rest
      (b2, uv :: tl)

private theorem emitOrLayer_spec {g : BoolProblem} {inN D : Nat} (b : NCBuilder g inN)
    (xs : List (WireRef inN)) (hxs : ∀ w ∈ xs, b.WireOk D w) :
    let res := emitOrLayer b xs
    BuildBounds b res.1 xs.length (D + 1) ∧
    res.2.length ≤ xs.length ∧ 2 * res.2.length ≤ xs.length + 1 ∧
    (∀ w ∈ res.2, res.1.WireOk (D + 1) w) ∧
    ∀ x, res.2.any (res.1.evalWire x) = xs.any (b.evalWire x) := by
  match xs with
  | [] =>
      dsimp only [emitOrLayer]
      exact ⟨(BuildBounds.refl b 0 D).mono (Nat.zero_le _) (by omega), le_refl 0, by simp,
        (fun _ h => nomatch h), fun _ => rfl⟩
  | [u] =>
      dsimp only [emitOrLayer]
      refine ⟨(BuildBounds.refl b 0 D).mono (Nat.zero_le _) (by omega), le_refl 1, by simp,
        fun w hw => ?_, fun _ => rfl⟩
      rcases List.mem_singleton.mp hw with rfl
      exact (hxs w List.mem_cons_self).mono (NCBuilder.IsPrefix.refl b) (by omega)
  | u :: v :: rest =>
      dsimp only [emitOrLayer]
      have h1 := b.emitOr_spec (hxs u List.mem_cons_self)
        (hxs v (List.mem_cons_of_mem _ List.mem_cons_self))
      have h2 := emitOrLayer_spec (b.emitOr u v).1 rest (fun w hw =>
        (hxs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))).mono h1.1.pref (le_refl D))
      refine ⟨(h1.1.trans h2.1).mono (by simp; omega) (by omega),
        by simp; have := h2.2.1; omega, by simp; have := h2.2.2.1; omega, ?_, fun x => ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | htl
        · exact h1.2.1.mono h2.1.pref (le_refl _)
        · exact h2.2.2.2.1 w htl
      · simp only [List.any_cons]
        rw [NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1, h1.2.2 x, h2.2.2.2.2 x]
        have hrest : rest.any ((b.emitOr u v).1.evalWire x) = rest.any (b.evalWire x) := by
          have : ∀ l : List (WireRef inN), (∀ w ∈ l, w.ValidIn b.gates.length) →
              l.any ((b.emitOr u v).1.evalWire x) = l.any (b.evalWire x) := fun l hl => by
            induction l with
            | nil => rfl
            | cons a tl ihtl =>
                simp only [List.any_cons]
                rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x (hl a List.mem_cons_self),
                  ihtl fun w hw => hl w (List.mem_cons_of_mem _ hw)]
          exact this rest fun w hw =>
            (hxs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))).1
        rw [hrest, Bool.or_assoc]
termination_by xs.length

/-- Repeated pairwise OR-tree loop. -/
def emitOrLoop {g : BoolProblem} {inN : Nat} :
    Nat → NCBuilder g inN → List (WireRef inN) → NCBuilder g inN × List (WireRef inN)
  | 0, b, xs => (b, xs)
  | k + 1, b, xs =>
      let (b1, ys) := emitOrLayer b xs
      emitOrLoop k b1 ys

private theorem emitOrLoop_spec {g : BoolProblem} {inN D : Nat} (steps : Nat)
    (b : NCBuilder g inN) (xs : List (WireRef inN)) (hxs : ∀ w ∈ xs, b.WireOk D w) :
    let res := emitOrLoop steps b xs
    BuildBounds b res.1 (steps * xs.length) (D + steps) ∧
    res.2.length ≤ xs.length ∧ 2 ^ steps * (res.2.length - 1) ≤ xs.length - 1 ∧
    (∀ w ∈ res.2, res.1.WireOk (D + steps) w) ∧
    ∀ x, res.2.any (res.1.evalWire x) = xs.any (b.evalWire x) := by
  induction steps generalizing D b xs with
  | zero =>
      exact ⟨by simpa [emitOrLoop] using BuildBounds.refl b 0 D, le_refl _,
        by simp [emitOrLoop], by simpa [emitOrLoop] using hxs, fun _ => rfl⟩
  | succ k ih =>
      dsimp only [emitOrLoop]
      have h1 := emitOrLayer_spec b xs hxs
      have h2 := ih (D := D + 1) _ _ h1.2.2.2.1
      refine ⟨(h1.1.trans h2.1).mono (by
          have hmul : k * (emitOrLayer b xs).2.length ≤ k * xs.length :=
            Nat.mul_le_mul_left k h1.2.1
          have hr : (k + 1) * xs.length = xs.length + k * xs.length := by ring
          omega) (by omega), le_trans h2.2.1 h1.2.1, ?_, ?_, fun x => ?_⟩
      · have hhalf : 2 * ((emitOrLayer b xs).2.length - 1) ≤ xs.length - 1 := by
          have := h1.2.2.1; omega
        rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ]; ring, Nat.mul_assoc]
        exact le_trans (Nat.mul_le_mul_left 2 h2.2.2.1) hhalf
      · rw [show D + (k + 1) = D + 1 + k by omega]; exact h2.2.2.2.1
      · rw [h2.2.2.2.2 x, h1.2.2.2.2 x]

/-- **Balanced Binary OR-Tree (`emitOrTree`):**
Computes `xs.any (b.evalWire x)` in depth `+ Nat.log2 xs.length + 1` and size
`+ (Nat.log2 xs.length + 1) * xs.length + 1`. -/
def emitOrTree {g : BoolProblem} {inN : Nat} (b : NCBuilder g inN)
    (xs : List (WireRef inN)) : NCBuilder g inN × WireRef inN :=
  let (b1, red) := emitOrLoop (Nat.log2 xs.length + 1) b xs
  match red with
  | [] => b1.emitConst false
  | w :: _ => (b1, w)

/-- Specification of `emitOrTree`. -/
theorem emitOrTree_spec {g : BoolProblem} {inN D : Nat} (b : NCBuilder g inN)
    (xs : List (WireRef inN)) (hxs : ∀ w ∈ xs, b.WireOk D w) :
    let res := emitOrTree b xs
    let steps := Nat.log2 xs.length + 1
    BuildBounds b res.1 (steps * xs.length + 1) (D + steps) ∧
    res.1.WireOk (D + steps) res.2 ∧
    ∀ x, res.1.evalWire x res.2 = xs.any (b.evalWire x) := by
  dsimp only [emitOrTree]
  set steps := Nat.log2 xs.length + 1
  have h1 := emitOrLoop_spec steps b xs hxs
  set b1 := (emitOrLoop steps b xs).1; set red := (emitOrLoop steps b xs).2
  have hle1 : red.length ≤ 1 := by
    have hpow : xs.length < 2 ^ steps := lt_two_pow_log2_succ xs.length
    have hmul : 2 ^ steps * (red.length - 1) ≤ xs.length - 1 := h1.2.2.1
    by_contra hgt
    have : 2 ^ steps ≤ 2 ^ steps * (red.length - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  cases hred : red with
  | nil =>
      have hc := b1.emitConst_spec false (D + steps)
      refine ⟨(h1.1.trans hc.1).mono (le_refl _) (by omega), hc.2.1, fun x => ?_⟩
      have hsum : red.any (b1.evalWire x) = xs.any (b.evalWire x) := h1.2.2.2.2 x
      rw [hc.2.2 x, ← hsum, hred]; rfl
  | cons w tl =>
      have htl : tl = [] := by
        rw [hred] at hle1; cases tl with | nil => rfl | cons _ _ => simp at hle1
      subst htl
      refine ⟨h1.1.mono (by omega) (le_refl _),
        h1.2.2.2.1 w (by change w ∈ red; rw [hred]; exact List.mem_cons_self), fun x => ?_⟩
      have hsum : red.any (b1.evalWire x) = xs.any (b.evalWire x) := h1.2.2.2.2 x
      rw [← hsum, hred]; simp

/-- Helper: `intToBits W z` is all-false on `Fin W` iff `(z : ZMod (2 ^ W)) = 0`. -/
theorem intToBits_any_eq_true_iff {W : Nat} (z : ℤ) :
    ((List.finRange W).any (intToBits W z) = true) ↔ (z : ZMod (2 ^ W)) ≠ 0 := by
  have : NeZero (2 ^ W) := ⟨Nat.ne_of_gt (Nat.two_pow_pos W)⟩
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hi⟩ h0
    have hbits : intToBits W z = fun _ => false := by
      dsimp only [intToBits]; rw [h0]
      funext j; simp [zmodToBits, natToBits]
    rw [hbits] at hi; exact Bool.false_ne_true hi
  · intro hne
    by_contra hall
    push Not at hall
    have hfalse : intToBits W z = fun _ => false := by
      funext i
      have hi := hall i (List.mem_finRange i)
      cases h : intToBits W z i
      · rfl
      · exact absurd h hi
    have hz := bitsToZMod_intToBits W z
    rw [hfalse] at hz
    dsimp only [bitsToZMod] at hz
    rw [bitsToNat_false, Nat.cast_zero] at hz
    exact hne hz.symm

private theorem flat3_lt {N : Nat} (row col bit : Fin N) :
    (row.val * N + col.val) * N + bit.val < N * N * N := by
  have hr := row.isLt; have hc := col.isLt; have hb := bit.isLt
  have h1 : row.val * N + col.val < N * N := by
    have : (row.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N hr; nlinarith
  have h2 : (row.val * N + col.val + 1) * N ≤ N * N * N := Nat.mul_le_mul_right N h1
  nlinarith

private theorem flat3_div_mod {N : Nat} (row col bit : Fin N) :
    ((row.val * N + col.val) * N + bit.val) / N = row.val * N + col.val ∧
    ((row.val * N + col.val) * N + bit.val) % N = bit.val ∧
    (row.val * N + col.val) / N = row.val ∧ (row.val * N + col.val) % N = col.val := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) row.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
  · rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
  · rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  · rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]

private theorem stconn_entry_idx_lt {n : Nat} (hn : 2 ≤ n) (t : Fin (detOutBits n)) :
    (0 * n + (n - 1)) * detOutBits n + t.val < n * n * detOutBits n := by
  have ht := t.isLt; have h1 : n - 1 + 1 ≤ n * n := by have := Nat.le_mul_self n; omega
  have h2 : (n - 1) * detOutBits n + detOutBits n ≤ n * n * detOutBits n := by
    rw [show (n - 1) * detOutBits n + detOutBits n = (n - 1 + 1) * detOutBits n by ring]
    exact Nat.mul_le_mul_right _ h1
  simp only [Nat.zero_mul, Nat.zero_add]; omega

/-- **Cook's `STCONN ≤_{NC¹} MATPOW` Reduction (`stconn_nc1Reduces_matpow`):**
Directed `s–t` connectivity reduces in `NC¹` to a single `MATPOW` oracle query followed by a
balanced `O(log n)`-depth OR-tree nonzero test. -/
theorem stconn_nc1Reduces_matpow : NC1Reduces stconnProblem matPowProblem := by
  let mkCirc : (n : Nat) → NCOracleCircuit matPowProblem (n * n) 1 := fun n =>
    if hn : n ≤ 1 then
      let (b0, wT) := (NCBuilder.empty matPowProblem (n * n)).emitConst true
      b0.toCircuit fun _ => wT
    else
      let (b0, wF) := (NCBuilder.empty matPowProblem (n * n)).emitConst false
      let (b1, wT) := b0.emitConst true
      let matArgs : Fin (n * n * n) → WireRef (n * n) := fun idx =>
        let cell := idx.val / n
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt
        if idx.val % n = 0 then (if cell / n = cell % n then wT else .inp ⟨cell, hcell⟩) else wF
      let (b2, outPow) := b1.emitOracle n matArgs
      let entryBits := (List.finRange (detOutBits n)).map fun t =>
        outPow ⟨(0 * n + (n - 1)) * detOutBits n + t.val, stconn_entry_idx_lt (by omega) t⟩
      let (b3, orOut) := emitOrTree b2 entryBits
      b3.toCircuit fun _ => orOut
  obtain ⟨B1, _, hB1⟩ := oracleGateDepth_poly_le 1 2
  have hspec : ∀ n, (mkCirc n).size ≤ 40 * (n * n + 2) ^ 2 ∧
      (mkCirc n).depth ≤ (B1 + 5) * oracleGateDepth (n * n) ∧
      ∀ x, (mkCirc n).eval x = stconnProblem.eval n x := by
    intro n
    by_cases hn : n ≤ 1
    · have h0 := (NCBuilder.empty matPowProblem (n * n)).emitConst_spec true 0
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hs : (mkCirc n).size ≤ 1 := by
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          simpa [NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size, NCBuilder.empty,
            gatesSize] using h0.1.size_le
        have : 1 ≤ (n * n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega); nlinarith
      · have hd : (mkCirc n).depth ≤ 0 := by
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          simpa [NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth, NCBuilder.empty,
            gateDepths, listMax] using h0.1.depth_le
        omega
      · funext j
        dsimp only [mkCirc, stconnProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hn, ↓reduceDIte]
        change ((NCBuilder.empty matPowProblem (n * n)).emitConst true).1.evalWire x
          ((NCBuilder.empty matPowProblem (n * n)).emitConst true).2 = _
        rw [h0.2.2 x]
        by_cases h0n : n = 0
        · simp [h0n]
        · have hn1 : n = 1 := by omega
          subst hn1; simp [reachInBool]
    · have hge2 : 2 ≤ n := by omega
      have h0 := (NCBuilder.empty matPowProblem (n * n)).emitConst_spec false 0
      set b0 := ((NCBuilder.empty matPowProblem (n * n)).emitConst false).1
      set wF := ((NCBuilder.empty matPowProblem (n * n)).emitConst false).2
      have h1 := b0.emitConst_spec true 0
      set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
      let matArgs : Fin (n * n * n) → WireRef (n * n) := fun idx =>
        let cell := idx.val / n
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt
        if idx.val % n = 0 then (if cell / n = cell % n then wT else .inp ⟨cell, hcell⟩) else wF
      have hor := emitOracle_bounds b1 n (D := 0) matArgs (fun idx => by
        dsimp only [matArgs]; split_ifs
        · exact h1.2.1
        · exact ⟨trivial, Nat.zero_le 0⟩
        · exact h0.2.1.mono h1.1.pref (le_refl 0))
      set b2 := (b1.emitOracle n matArgs).1; set outPow := (b1.emitOracle n matArgs).2
      set W := detOutBits n
      let entryBits : List (WireRef (n * n)) := (List.finRange W).map fun t =>
        outPow ⟨(0 * n + (n - 1)) * W + t.val, stconn_entry_idx_lt hge2 t⟩
      have horT := emitOrTree_spec b2 entryBits (fun w hw => by
        rcases List.mem_map.mp hw with ⟨t, _, rfl⟩; exact hor.2.1 _)
      have hlenE : entryBits.length = W := by simp [entryBits]
      have htot := ((toOracleBounds h0.1 |>.trans (toOracleBounds h1.1)).trans hor.1).trans
        (toOracleBounds horT.1)
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hsz : (mkCirc n).size ≤ 1 + 1 + (n * n * n + 1) + ((Nat.log2 W + 1) * W + 1) := by
          have hs := htot.size_le; dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          change (emitOrTree b2 entryBits).1.size ≤ _; rw [hlenE] at hs
          simpa [matPowProblem, NCBuilder.empty, NCBuilder.size, gatesSize] using hs
        have hWeq : W = 2 * (n * n) + 2 := by dsimp only [W, detOutBits]; ring
        have hlogW : Nat.log2 W + 1 ≤ W + 1 := by have := Nat.log2_le_self W; omega
        have hWle : W + 1 ≤ 3 * (n * n + 2) := by omega
        have h1' : (Nat.log2 W + 1) * W ≤ (W + 1) * (W + 1) := Nat.mul_le_mul hlogW (Nat.le_succ W)
        have h2' : (W + 1) * (W + 1) ≤ 9 * (n * n + 2) ^ 2 := by nlinarith
        have h3' : n * n * n ≤ (n * n + 2) ^ 2 := by nlinarith
        nlinarith
      · have hdp : (mkCirc n).depth ≤ oracleGateDepth (n * n * n) + (Nat.log2 W + 1) := by
          have hd := htot.depth_le; dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          change (emitOrTree b2 entryBits).1.depth ≤ _; rw [hlenE] at hd
          have h0d : (NCBuilder.empty matPowProblem (n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd
          have hsimp : max (max (max 0 0) (0 + oracleGateDepth (n * n * n)))
              (0 + oracleGateDepth (n * n * n) + (Nat.log2 W + 1)) =
              oracleGateDepth (n * n * n) + (Nat.log2 W + 1) := by omega
          simpa [matPowProblem, hsimp] using hd
        have hlog1 := le_trans (oracleGateDepth_mono (by nlinarith : n * n * n ≤ 1 * (n * n + 2) ^ 2)) (hB1 (n * n))
        have hlog2 : Nat.log2 W + 1 ≤ 3 * oracleGateDepth (n * n) := by
          have hWle : W ≤ 2 * (n * n + 1) := by dsimp only [W, detOutBits]; nlinarith
          have hm := le_trans (nat_log2_mono hWle) (nat_log2_mul_le 2 (n * n + 1))
          have : Nat.log2 2 = 1 := by decide
          dsimp only [oracleGateDepth]; omega
        have hpos := oracleGateDepth_pos (n * n)
        have hr : (B1 + 5) * oracleGateDepth (n * n) =
            B1 * oracleGateDepth (n * n) + 5 * oracleGateDepth (n * n) := by ring
        omega
      · funext j
        dsimp only [mkCirc, stconnProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hn, show n ≠ 0 by omega, ↓reduceDIte]
        change (emitOrTree b2 entryBits).1.evalWire x (emitOrTree b2 entryBits).2 = _
        rw [horT.2.2 x]
        let E : Fin n → Fin n → Bool := fun u v => x ⟨u.val * n + v.val, by have := u.isLt; have := v.isLt; nlinarith⟩
        have hmat : decodeIntMat n n (fun idx => b1.evalWire x (matArgs idx)) = stconnAdjMat n n E := by
          ext i j; dsimp only [decodeIntMat, stconnAdjMat, Matrix.of_apply]
          simp only [i.isLt, j.isLt, ↓reduceDIte]
          have hbits : (fun t : Fin n => b1.evalWire x (matArgs ⟨(i.val * n + j.val) * n + t.val,
              flat3_lt i j t⟩)) =
              (fun t : Fin n => if t.val = 0 then (decide (i.val = j.val) || E i j) else false) := by
            funext t; dsimp only [matArgs]; obtain ⟨hd1, hm1, hd2, hm2⟩ := flat3_div_mod i j t
            simp only [hm1, hd1, hd2, hm2]
            split_ifs with ht0 hij
            · rw [h1.2.2 x]; simp [hij]
            · simp [NCBuilder.evalWire, evalWire, hij, E]
            · rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1, h0.2.2 x]
          rw [hbits]
          have htop : (if n - 1 = 0 then (decide (i.val = j.val) || E i j) else false) = false := by
            simp [show n - 1 ≠ 0 by omega]
          have hnat : bitsToNat (fun t : Fin n =>
              if t.val = 0 then (decide (i.val = j.val) || E i j) else false) =
              if i.val = j.val ∨ E i j = true then 1 else 0 := by
            cases n with
            | zero => omega
            | succ n' =>
                dsimp only [bitsToNat]
                have htail : (fun t : Fin n' =>
                    if t.succ.val = 0 then (decide (i.val = j.val) || E i j) else false) = fun _ => false := by
                  funext t; simp
                rw [htail, bitsToNat_false, Nat.mul_zero, Nat.add_zero]
                by_cases hcond : i.val = j.val ∨ E i j = true
                · rcases hcond with h | h <;> simp [h]
                · push Not at hcond; simp [hcond.1, Bool.eq_false_iff.mpr hcond.2]
          dsimp only [bitsToInt]; simp only [show n ≠ 0 by omega, ↓reduceDIte, htop, hnat]
          by_cases hcond : i.val = j.val ∨ E i j = true <;> simp [hcond]
        have hlist : entryBits.any (b2.evalWire x) =
            (List.finRange W).any (intToBits W (((stconnAdjMat n n E) ^ n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩)) := by
          dsimp only [entryBits]; rw [List.any_map]; congr 1; funext t; dsimp only [Function.comp]; rw [hor.2.2 x]
          have hpowEval : matPowProblem.eval n (fun i => b1.evalWire x (matArgs i))
              ⟨(0 * n + (n - 1)) * W + t.val, stconn_entry_idx_lt hge2 t⟩ =
              encodeIntMat n W ((decodeIntMat n n fun idx => b1.evalWire x (matArgs idx)) ^ n)
                ⟨(0 * n + (n - 1)) * W + t.val, stconn_entry_idx_lt hge2 t⟩ := rfl
          rw [hpowEval, hmat]; dsimp only [encodeIntMat]
          simp only [show W ≠ 0 by dsimp only [W, detOutBits]; omega, show n ≠ 0 by omega, ↓reduceDIte]
          have hdiv1 : ((0 * n + (n - 1)) * W + t.val) / W = n - 1 := by
            rw [Nat.mul_comm _ W, Nat.mul_add_div (by dsimp only [W, detOutBits]; omega),
              Nat.div_eq_of_lt t.isLt]; simp
          have hmod1 : ((0 * n + (n - 1)) * W + t.val) % W = t.val := by
            rw [Nat.mul_comm _ W, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          simp only [hdiv1, hmod1, Nat.div_eq_of_lt (by omega : n - 1 < n),
            Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          rfl
        rw [hlist]; apply Bool.eq_iff_iff.mpr
        rw [intToBits_any_eq_true_iff, reachInBool_eq_true_iff, ← stconn_iff_matpow_nonzero (by omega) (le_refl n) E]
        have hnn := stconnAdjMat_pow_nonneg n n E n ⟨0, by omega⟩ ⟨n - 1, by omega⟩
        have hfit : ((stconnAdjMat n n E) ^ n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ < (2 ^ (W - 1) : ℤ) := by
          have hb := (itMatProd_fits_detOutBits (List.replicate n (stconnAdjMat n n E)) (by simp) (fun M hM r c => by
            rcases List.eq_of_mem_replicate hM with rfl
            have h01 := stconnAdjMat_nonneg_le_one n n E r c
            have hpow : (1 : ℤ) ≤ (2 ^ n : ℤ) := by exact_mod_cast Nat.one_le_pow n 2 (by decide)
            rw [abs_le]; omega) ⟨0, by omega⟩ ⟨n - 1, by omega⟩).2
          rwa [List.prod_replicate] at hb
        have hltW : ((stconnAdjMat n n E) ^ n) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ < (2 ^ W : ℤ) := by
          have hle : (2 ^ (W - 1) : ℤ) ≤ (2 ^ W : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : W - 1 ≤ W)
          linarith
        constructor
        · intro hne h0; rw [h0, Int.cast_zero] at hne; exact hne rfl
        · intro hne h0
          obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
          have h2W : ((2 ^ W : Nat) : ℤ) = (2 ^ W : ℤ) := by norm_cast
          rw [h2W] at hk; have hpos : (0 : ℤ) < (2 ^ W : ℤ) := by positivity
          have hk0 : k = 0 := by by_contra hk'; rcases Int.lt_or_gt_of_ne hk' with _ | _ <;> nlinarith
          rw [hk0, mul_zero] at hk; exact hne hk
  exact ⟨mkCirc, 40, 2, B1 + 5, fun n => (hspec n).1, fun n => (hspec n).2.1, fun n x => (hspec n).2.2 x⟩

/-- **Cook's `NL ⊆ STCONN (≤_{NC¹})` Reduction (`nl_subset_stconn_nc1`):**
Every problem in `NL` reduces in `NC¹` to `STCONN` via a single depth-1 edge-projection layer
feeding one `stconnProblem` oracle gate. -/
theorem nl_subset_stconn_nc1 {f : BoolProblem} (hf : InNL f) :
    NC1Reduces f stconnProblem := by
  obtain ⟨hout, G, c, d, hGsz, hGev⟩ := hf
  let mkArgs : (n : Nat) → WireRef (f.inLen n) → WireRef (f.inLen n) →
      (Fin (f.inLen n) → WireRef (f.inLen n)) → Fin ((G n).numStates * (G n).numStates) →
      WireRef (f.inLen n) := fun n wF wT notInp idx =>
    have hV : 0 < (G n).numStates := (G n).hPos
    match (G n).edge ⟨idx.val / (G n).numStates, (Nat.div_lt_iff_lt_mul hV).mpr idx.isLt⟩
      ⟨idx.val % (G n).numStates, Nat.mod_lt _ hV⟩ with
    | .constFalse => wF
    | .constTrue => wT
    | .posBit i => .inp i
    | .negBit i => notInp i
  let mkCirc : (n : Nat) → NCOracleCircuit stconnProblem (f.inLen n) (f.outLen n) := fun n =>
    let (b0, wF) := (NCBuilder.empty stconnProblem (f.inLen n)).emitConst false
    let (b1, wT) := b0.emitConst true
    let (b2, notInp) := emitFinMap b1 fun i b' => b'.emitNot (.inp i)
    let (b3, out) := b2.emitOracle (G n).numStates (mkArgs n wF wT notInp)
    b3.toCircuit fun _ => out ⟨0, Nat.zero_lt_one⟩
  obtain ⟨B, _, hBlog⟩ := oracleGateDepth_poly_le (c * c) (2 * d)
  have hspec : ∀ n, (mkCirc n).size ≤ (4 + c * c) * (f.inLen n + 2) ^ (2 * d + 1) ∧
      (mkCirc n).depth ≤ (B + 2) * oracleGateDepth (f.inLen n) ∧
      ∀ x, (mkCirc n).eval x = f.eval n x := by
    intro n
    have h0 := (NCBuilder.empty stconnProblem (f.inLen n)).emitConst_spec false 0
    set b0 := ((NCBuilder.empty stconnProblem (f.inLen n)).emitConst false).1
    set wF := ((NCBuilder.empty stconnProblem (f.inLen n)).emitConst false).2
    have h1 := b0.emitConst_spec true 0; set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
    have h2 := emitFinMap_spec b1 (fun i b' => b'.emitNot (.inp i))
      (fun b' i w => b'.WireOk 1 w ∧ ∀ x, b'.evalWire x w = !(x i))
      (fun hp i w h => ⟨h.1.mono hp (le_refl _), fun x => by
        rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1]; exact h.2 x⟩)
      1 1 (fun i b' _ => by have hn := b'.emitNot_spec (b'.wireOk_inp 0 i); exact ⟨hn.1, hn.2.1, hn.2.2⟩)
    set b2 := (emitFinMap b1 fun i b' => b'.emitNot (.inp i)).1
    set notInp := (emitFinMap b1 fun i b' => b'.emitNot (.inp i)).2
    have hor := emitOracle_bounds (D := 1) b2 (G n).numStates (mkArgs n wF wT notInp) (fun idx => by
      dsimp only [mkArgs]; cases (G n).edge _ _
      · exact h0.2.1.mono (h1.1.pref.trans h2.1.pref) (by omega)
      · exact h1.2.1.mono h2.1.pref (by omega)
      · exact b2.wireOk_inp 1 _
      · exact (h2.2 _).1)
    have htot := (((toOracleBounds h0.1).trans (toOracleBounds h1.1)).trans (toOracleBounds h2.1)).trans hor.1
    have hVsq : (G n).numStates * (G n).numStates ≤ c * c * (f.inLen n + 2) ^ (2 * d) := by
      have h1' := Nat.mul_le_mul (hGsz n) (hGsz n)
      have hr : c * (f.inLen n + 2) ^ d * (c * (f.inLen n + 2) ^ d) = c * c * (f.inLen n + 2) ^ (2 * d) := by
        rw [show 2 * d = d + d by omega, Nat.pow_add]; ring
      linarith
    refine ⟨?_, ?_, fun x => ?_⟩
    · have hsz : (mkCirc n).size ≤ 1 + 1 + f.inLen n * 1 + ((G n).numStates * (G n).numStates + 1) := by
        have hs := htot.size_le
        change (b2.emitOracle (G n).numStates (mkArgs n wF wT notInp)).1.size ≤ _
        simpa [stconnProblem, NCBuilder.empty, NCBuilder.size, gatesSize] using hs
      have hpow1 := Nat.pow_le_pow_right (by omega : 1 ≤ f.inLen n + 2) (by omega : 2 * d ≤ 2 * d + 1)
      have hpow2 : f.inLen n + 2 ≤ (f.inLen n + 2) ^ (2 * d + 1) := by
        conv_lhs => rw [← Nat.pow_one (f.inLen n + 2)]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hmul := Nat.mul_le_mul_left (c * c) hpow1; nlinarith
    · have hdp : (mkCirc n).depth ≤ 1 + oracleGateDepth ((G n).numStates * (G n).numStates) := by
        have hd := htot.depth_le
        have h0d : (NCBuilder.empty stconnProblem (f.inLen n)).depth = 0 := by
          simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
        rw [h0d] at hd; change (b2.emitOracle (G n).numStates (mkArgs n wF wT notInp)).1.depth ≤ _
        exact le_trans hd (by dsimp only [stconnProblem]; omega)
      have hlog := le_trans (oracleGateDepth_mono hVsq) (hBlog (f.inLen n))
      have hpos := oracleGateDepth_pos (f.inLen n)
      have hr : (B + 2) * oracleGateDepth (f.inLen n) =
          B * oracleGateDepth (f.inLen n) + 2 * oracleGateDepth (f.inLen n) := by ring
      omega
    · funext j; rw [hGev n x j]
      dsimp only [mkCirc, NCOracleCircuit.eval, NCBuilder.toCircuit]
      change (b2.emitOracle (G n).numStates (mkArgs n wF wT notInp)).1.evalWire x
        ((b2.emitOracle (G n).numStates (mkArgs n wF wT notInp)).2 ⟨0, Nat.zero_lt_one⟩) = _
      rw [hor.2.2 x ⟨0, Nat.zero_lt_one⟩]
      have hVne : (G n).numStates ≠ 0 := by have := (G n).hPos; omega
      have hstEval : stconnProblem.eval (G n).numStates
            (fun i => b2.evalWire x (mkArgs n wF wT notInp i)) ⟨0, Nat.zero_lt_one⟩ =
          reachInBool (G n).numStates
            (fun u v => b2.evalWire x (mkArgs n wF wT notInp
              ⟨u.val * (G n).numStates + v.val, by have := u.isLt; have := v.isLt; nlinarith⟩))
            (G n).numStates ⟨0, (G n).hPos⟩ ⟨(G n).numStates - 1, by have := (G n).hPos; omega⟩ := by
        show (if hn : (G n).numStates = 0 then true else _) = _; simp only [hVne, ↓reduceDIte]
      rw [hstEval]; dsimp only [NLGraph.eval]; congr 1; funext u v
      have hV : 0 < (G n).numStates := (G n).hPos
      have hdiv : (u.val * (G n).numStates + v.val) / (G n).numStates = u.val := by
        rw [Nat.mul_comm _ (G n).numStates, Nat.mul_add_div hV, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
      have hmod : (u.val * (G n).numStates + v.val) % (G n).numStates = v.val := by
        rw [Nat.mul_comm _ (G n).numStates, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      have hu : (⟨(u.val * (G n).numStates + v.val) / (G n).numStates,
          (Nat.div_lt_iff_lt_mul hV).mpr (by have := u.isLt; have := v.isLt; nlinarith)⟩ :
          Fin (G n).numStates) = u := Fin.ext hdiv
      have hv : (⟨(u.val * (G n).numStates + v.val) % (G n).numStates, Nat.mod_lt _ hV⟩ :
          Fin (G n).numStates) = v := Fin.ext hmod
      dsimp only [mkArgs]; simp only [hu, hv]
      cases (G n).edge u v with
      | constFalse => exact (NCBuilder.evalWire_of_isPrefix (h1.1.pref.trans h2.1.pref) x h0.2.1.1).trans (h0.2.2 x)
      | constTrue => exact (NCBuilder.evalWire_of_isPrefix h2.1.pref x h1.2.1.1).trans (h1.2.2 x)
      | posBit i => rfl
      | negBit i => exact (h2.2 i).2 x
  exact ⟨mkCirc, 4 + c * c, 2 * d + 1, B + 2, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-! ## Section 4: Cook's Linear-Algebra `NC¹`-Equivalence Web -/

/-- Exact signed decoding from a `ZMod (2 ^ W)` identity whenever `z` lies in `[-2^(W-1), 2^(W-1))`. -/
theorem bitsToInt_of_zmod {W : Nat} (hW : 1 ≤ W) {bs : Fin W → Bool} {z : ℤ}
    (hlo : -(2 ^ (W - 1) : ℤ) ≤ z) (hhi : z < (2 ^ (W - 1) : ℤ))
    (hz : bitsToZMod bs = (z : ZMod (2 ^ W))) : bitsToInt bs = z := by
  have hbs : bs = intToBits W z := by
    rw [← zmodToBits_bitsToZMod bs, hz]; rfl
  rw [hbs]; exact bitsToInt_intToBits hW hlo hhi

/-- All-false `W`-bit vector decodes to `0 : ℤ`. -/
theorem bitsToInt_zero (W : Nat) : bitsToInt (fun _ : Fin W => false) = 0 := by
  dsimp only [bitsToInt]; simp [bitsToNat_false]

/-- Unit-LSB `W`-bit vector (`2 ≤ W`) decodes to `1 : ℤ`. -/
theorem bitsToInt_one {W : Nat} (hW : 2 ≤ W) :
    bitsToInt (fun t : Fin W => decide (t.val = 0)) = 1 := by
  have h1 : (1 : ℤ) < (2 ^ (W - 1) : ℤ) := by
    have : 2 ≤ 2 ^ (W - 1) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ W - 1 by omega)
      simpa using this
    exact_mod_cast (show 1 < 2 ^ (W - 1) by omega)
  have hlo : -(2 ^ (W - 1) : ℤ) ≤ 1 := by omega
  apply bitsToInt_of_zmod (by omega) hlo h1
  cases W with
  | zero => omega
  | succ W' =>
      dsimp only [bitsToZMod, bitsToNat]
      have htail : (fun i : Fin W' => decide (i.succ.val = 0)) = fun _ => false := by
        funext i; simp
      rw [htail, bitsToNat_false]; simp

/-- Helper: reindexing a matrix preserves `det`, and `updateRow` commutes with reindexing. -/
private theorem det_updateRow_reindex {R : Type} [CommRing R] {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι R) (r c : ι) :
    ((M.submatrix e.symm e.symm).updateRow (e c) (Pi.single (e r) 1)).det =
      (M.updateRow c (Pi.single r 1)).det := by
  have heq : (M.submatrix e.symm e.symm).updateRow (e c) (Pi.single (e r) 1) =
      (M.updateRow c (Pi.single r 1)).submatrix e.symm e.symm := by
    ext a b
    by_cases ha : a = e c
    · subst ha
      simp only [Matrix.updateRow_self, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      by_cases hb : b = e r
      · subst hb; simp [Equiv.symm_apply_apply]
      · have hne : e.symm b ≠ r := fun h => hb (by rw [← h, Equiv.apply_symm_apply])
        simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hne]
    · have hne : e.symm a ≠ c := fun h => ha (by rw [← h, Equiv.apply_symm_apply])
      simp [Matrix.updateRow_ne ha, Matrix.updateRow_ne hne]
  rw [heq]
  have hdet := Matrix.det_reindex_self e (M.updateRow c (Pi.single r 1))
  exact hdet

/-- Tight signed range bound for `bitsToInt` when `1 ≤ W`: `-(2^(W-1)) ≤ bitsToInt bs < 2^(W-1)`. -/
theorem bitsToInt_tight_bounds {W : Nat} (hW : 1 ≤ W) (bs : Fin W → Bool) :
    -(2 ^ (W - 1) : ℤ) ≤ bitsToInt bs ∧ bitsToInt bs < (2 ^ (W - 1) : ℤ) := by
  have hlt := bitsToNat_lt bs; have hne : W ≠ 0 := by omega
  dsimp only [bitsToInt]; simp only [hne, ↓reduceDIte]
  have hhalf : (bitsToNat bs).testBit (W - 1) = decide (2 ^ (W - 1) ≤ bitsToNat bs) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : bitsToNat bs / 2 ^ (W - 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have : 2 * 2 ^ (W - 1) = 2 ^ W := by
        conv_rhs => rw [show W = (W - 1) + 1 by omega, Nat.pow_succ]
        ring
      omega
    by_cases hge : 2 ^ (W - 1) ≤ bitsToNat bs
    · have hge1 : 1 ≤ bitsToNat bs / 2 ^ (W - 1) :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
      simp [hge, show bitsToNat bs / 2 ^ (W - 1) = 1 by omega]
    · simp [hge, Nat.div_eq_of_lt (Nat.lt_of_not_ge hge)]
  rw [testBit_bitsToNat bs ⟨W - 1, by omega⟩] at hhalf
  have hpow : (2 ^ W : ℤ) = 2 * (2 ^ (W - 1) : ℤ) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ]
    ring
  split_ifs with hs
  · have hgeZ : (2 ^ (W - 1) : ℤ) ≤ (bitsToNat bs : ℤ) := by
      exact_mod_cast of_decide_eq_true (by rw [← hhalf, hs])
    have hltZ : (bitsToNat bs : ℤ) < (2 ^ W : ℤ) := by exact_mod_cast hlt
    omega
  · have hltZ : (bitsToNat bs : ℤ) < (2 ^ (W - 1) : ℤ) := by
      exact_mod_cast Nat.lt_of_not_ge (of_decide_eq_false (by
        rw [← hhalf]; cases h : bs ⟨W - 1, by omega⟩ <;> simp_all))
    have : (0 : ℤ) ≤ (2 ^ (W - 1) : ℤ) := by positivity
    omega

private theorem flatMatIdx_lt {n : Nat} (t r c : Fin n) {b : Nat} (hb : b < n) :
    t.val * (n * n * n) + (r.val * n + c.val) * n + b < n * (n * n * n) := by
  have ht := t.isLt; have hr := r.isLt; have hc := c.isLt
  have h1 : r.val * n + c.val < n * n := by
    have : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
    nlinarith
  have h2 : (r.val * n + c.val) * n + b < n * n * n := by
    have : (r.val * n + c.val + 1) * n ≤ n * n * n := Nat.mul_le_mul_right n h1
    nlinarith
  have h3 : (t.val + 1) * (n * n * n) ≤ n * (n * n * n) := Nat.mul_le_mul_right _ ht
  have : (t.val + 1) * (n * n * n) = t.val * (n * n * n) + n * n * n := by ring
  omega

/-- **Cook's `ITMATPROD ≤_{NC¹} INT_DET` Reduction (`itMatProd_nc1Reduces_intDet`):**
Computes the exact `(2 * n^2 + 2)`-bit encoding of `A_0 * … * A_{n-1}` using `n²` parallel calls
to `intDetProblem ((n + 1) * n)` on Cook's unit upper-bidiagonal block matrix `cookBlockMat As`. -/
theorem itMatProd_nc1Reduces_intDet : NC1Reduces itMatProdProblem intDetProblem := by
  let signExtEntry : (n : Nat) → (hn : n ≠ 0) →
      Fin n → Fin n → Fin n → Fin ((n + 1) * n) → WireRef (n * (n * n * n)) :=
    fun n hn t r c k =>
      let base := t.val * (n * n * n) + (r.val * n + c.val) * n
      if hk : k.val < n then
        .inp ⟨base + k.val, flatMatIdx_lt t r c hk⟩
      else
        .inp ⟨base + (n - 1), flatMatIdx_lt t r c (by omega)⟩
  let mkCirc : (n : Nat) →
      NCOracleCircuit intDetProblem (n * (n * n * n)) (n * n * detOutBits n) := fun n =>
    if hn : n = 0 then
      (NCBuilder.empty intDetProblem (n * (n * n * n))).toCircuit fun i =>
        Fin.elim0 (by subst hn; simpa using i)
    else
      let N := (n + 1) * n
      let (b0, wF) := (NCBuilder.empty intDetProblem (n * (n * n * n))).emitConst false
      let (b1, wT) := b0.emitConst true
      let (b2, negEntries) := emitFinMap b1 fun t bt =>
        emitFinMap bt fun r br => emitFinMap br fun c bc => emitNegMod bc (signExtEntry n hn t r c)
      let e := blockIdxEquiv n n
      let (b3, detOuts) := emitFinMap b2 fun i bi => emitFinMap bi fun j bj =>
        let args : Fin (N * N * N) → WireRef (n * (n * n * n)) := fun idx =>
          have hN : 0 < N := by
            have h1 : 1 ≤ n := by omega
            dsimp only [N]; nlinarith
          let cell := idx.val / N
          have hcell : cell < N * N := (Nat.div_lt_iff_lt_mul hN).mpr idx.isLt
          let row : Fin N := ⟨cell / N, (Nat.div_lt_iff_lt_mul hN).mpr hcell⟩
          let col : Fin N := ⟨cell % N, Nat.mod_lt _ hN⟩
          let bit : Fin N := ⟨idx.val % N, Nat.mod_lt _ hN⟩
          if row = e (Fin.last n, j) then
            if col = e (⟨0, Nat.zero_lt_succ n⟩, i) then (if bit.val = 0 then wT else wF) else wF
          else
            let pr := e.symm row; let pc := e.symm col
            if pr.1.val = pc.1.val then
              if pr.2 = pc.2 then (if bit.val = 0 then wT else wF) else wF
            else if h : pc.1.val = pr.1.val + 1 then
              negEntries ⟨pr.1.val, by have := pc.1.isLt; omega⟩ pr.2 pc.2 bit
            else wF
        bj.emitOracle N args
      b3.toCircuit fun outIdx =>
        let W := detOutBits n
        have hW : 0 < W := by dsimp only [W, detOutBits]; omega
        let cell := outIdx.val / W
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul hW).mpr outIdx.isLt
        have hi : cell / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell
        have hleW : W ≤ detOutBits N := by
          dsimp only [W, detOutBits, N]
          have h1 : n ≤ (n + 1) * n := by
            have : 1 ≤ n + 1 := by omega
            nlinarith
          have h2 : n * n ≤ (n + 1) * n * ((n + 1) * n) := Nat.mul_le_mul h1 h1
          nlinarith
        detOuts ⟨cell / n, hi⟩ ⟨cell % n, Nat.mod_lt _ (by omega)⟩
          ⟨outIdx.val % W, lt_of_lt_of_le (Nat.mod_lt _ hW) hleW⟩
  obtain ⟨B1, _, hB1⟩ := oracleGateDepth_poly_le 8 2
  have hspec : ∀ n, (mkCirc n).size ≤ 200 * (n * (n * n * n) + 2) ^ 4 ∧
      (mkCirc n).depth ≤ (40 * B1 + 60) * oracleGateDepth (n * (n * n * n)) ∧
      ∀ x, (mkCirc n).eval x = itMatProdProblem.eval n x := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨by simp [mkCirc, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.empty, gatesSize],
        by simp [mkCirc, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.empty, gateDepths, listMax],
        fun x => funext fun i => Fin.elim0 (by simpa using i)⟩
    · set N := (n + 1) * n
      have hNge2 : 2 ≤ N := by
        have : 1 ≤ n := by omega
        dsimp only [N]; nlinarith
      have hNpos : 0 < N := by omega
      have h0 := (NCBuilder.empty intDetProblem (n * (n * n * n))).emitConst_spec false 0
      set b0 := ((NCBuilder.empty intDetProblem (n * (n * n * n))).emitConst false).1
      set wF := ((NCBuilder.empty intDetProblem (n * (n * n * n))).emitConst false).2
      have h1 := b0.emitConst_spec true 0
      set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
      set D2 := 0 + 2 * Nat.log2 N + 10
      set S_neg := 3 + N * (13 + 3 * (Nat.log2 N + 1))
      let As : (Fin (n * (n * n * n)) → Bool) → Fin n → Matrix (Fin n) (Fin n) ℤ := fun x t =>
        decodeIntMat n n fun idx => x ⟨t.val * (n * n * n) + idx.val, by
          have ht := t.isLt; have hi := idx.isLt
          have h1 : (t.val + 1) * (n * n * n) ≤ n * (n * n * n) := Nat.mul_le_mul_right _ ht
          have : (t.val + 1) * (n * n * n) = t.val * (n * n * n) + n * n * n := by ring
          omega⟩
      let step2 : Fin n → NCBuilder intDetProblem (n * (n * n * n)) →
          NCBuilder intDetProblem (n * (n * n * n)) × (Fin n → Fin n → Fin N → WireRef (n * (n * n * n))) :=
        fun t bt => emitFinMap bt fun r br => emitFinMap br fun c bc =>
          emitNegMod bc (signExtEntry n hn t r c)
      have h2 := emitFinMap_spec b1 step2
        (fun b' t rows => ∀ r c, (∀ k, b'.WireOk D2 (rows r c k)) ∧
          ∀ x, bitsToInt (fun k => b'.evalWire x (rows r c k)) = -(As x t r c))
        (fun hp t rows h r c => ⟨fun k => ((h r c).1 k).mono hp (le_refl _), fun x => by
          rw [show (fun k => _) = (fun k => _) from
            funext fun k => NCBuilder.evalWire_of_isPrefix hp x ((h r c).1 k).1]
          exact (h r c).2 x⟩)
        (n * (n * S_neg)) D2 (fun t bt _ => by
          have hr := emitFinMap_spec bt
            (fun r br => emitFinMap br fun c bc => emitNegMod bc (signExtEntry n hn t r c))
            (fun b' r row => ∀ c, (∀ k, b'.WireOk D2 (row c k)) ∧
              ∀ x, bitsToInt (fun k => b'.evalWire x (row c k)) = -(As x t r c))
            (fun hp r row h c => ⟨fun k => ((h c).1 k).mono hp (le_refl _), fun x => by
              rw [show (fun k => _) = (fun k => _) from
                funext fun k => NCBuilder.evalWire_of_isPrefix hp x ((h c).1 k).1]
              exact (h c).2 x⟩)
            (n * S_neg) D2 (fun r br _ => by
              have hc := emitFinMap_spec br (fun c bc => emitNegMod bc (signExtEntry n hn t r c))
                (fun b' c w => (∀ k, b'.WireOk D2 (w k)) ∧
                  ∀ x, bitsToInt (fun k => b'.evalWire x (w k)) = -(As x t r c))
                (fun hp c w h => ⟨fun k => (h.1 k).mono hp (le_refl _), fun x => by
                  rw [show (fun k => _) = (fun k => _) from
                    funext fun k => NCBuilder.evalWire_of_isPrefix hp x (h.1 k).1]
                  exact h.2 x⟩)
                S_neg D2 (fun c bc _ => by
                  have hne := emitNegMod_spec bc (signExtEntry n hn t r c) (fun k => by
                    dsimp only [signExtEntry]; split_ifs <;> exact bc.wireOk_inp 0 _)
                  refine ⟨hne.1, hne.2.1, fun x => ?_⟩
                  have hse : (fun k : Fin N => bc.evalWire x (signExtEntry n hn t r c k)) =
                      signExtBool N (fun k : Fin n => x ⟨t.val * (n * n * n) +
                        (r.val * n + c.val) * n + k.val, flatMatIdx_lt t r c k.isLt⟩) := by
                    funext k; dsimp only [signExtEntry, signExtBool]
                    simp only [hn, ↓reduceDIte]; split_ifs <;> rfl
                  have hval : bitsToInt (fun k => bc.evalWire x (signExtEntry n hn t r c k)) =
                      As x t r c := by
                    rw [hse, bitsToInt_signExtBool (by omega) (by nlinarith)]
                    dsimp only [As, decodeIntMat, Matrix.of_apply]
                    congr 1; funext k; congr 1; apply Fin.ext; simp only [Nat.add_assoc]
                  have hz : bitsToZMod (fun k => (emitNegMod bc (signExtEntry n hn t r c)).1.evalWire x
                      ((emitNegMod bc (signExtEntry n hn t r c)).2 k)) =
                      ((-As x t r c : ℤ) : ZMod (2 ^ N)) := by
                    rw [hne.2.2 x, ← intCast_bitsToInt, hval, Int.cast_neg]
                  have htb := bitsToInt_tight_bounds (by omega : 1 ≤ n)
                    (fun k : Fin n => x ⟨t.val * (n * n * n) + (r.val * n + c.val) * n + k.val,
                      flatMatIdx_lt t r c k.isLt⟩)
                  have hAeq : As x t r c = bitsToInt (fun k : Fin n =>
                      x ⟨t.val * (n * n * n) + (r.val * n + c.val) * n + k.val,
                        flatMatIdx_lt t r c k.isLt⟩) := by
                    dsimp only [As, decodeIntMat, Matrix.of_apply]
                    congr 1; funext k; congr 1; apply Fin.ext; simp only [Nat.add_assoc]
                  have hpowLt : (2 ^ (n - 1) : ℤ) < (2 ^ (N - 1) : ℤ) := by
                    have hltN : n - 1 < N - 1 := by
                      dsimp only [N]
                      have : n ≤ n * n := Nat.le_mul_self n
                      have : (n + 1) * n = n * n + n := by ring
                      omega
                    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hltN
                  exact bitsToInt_of_zmod (by omega) (by linarith) (by linarith) hz)
              exact ⟨hc.1, hc.2⟩)
          exact ⟨hr.1, hr.2⟩)
      set b2 := (emitFinMap b1 step2).1; set negEntries := (emitFinMap b1 step2).2
      let e := blockIdxEquiv n n
      let mkArgs : Fin n → Fin n → Fin (N * N * N) → WireRef (n * (n * n * n)) := fun i j idx =>
        let cell := idx.val / N
        have hcell : cell < N * N := (Nat.div_lt_iff_lt_mul hNpos).mpr idx.isLt
        let row : Fin N := ⟨cell / N, (Nat.div_lt_iff_lt_mul hNpos).mpr hcell⟩
        let col : Fin N := ⟨cell % N, Nat.mod_lt _ hNpos⟩
        let bit : Fin N := ⟨idx.val % N, Nat.mod_lt _ hNpos⟩
        if row = e (Fin.last n, j) then
          if col = e (⟨0, Nat.zero_lt_succ n⟩, i) then (if bit.val = 0 then wT else wF) else wF
        else
          let pr := e.symm row; let pc := e.symm col
          if pr.1.val = pc.1.val then
            if pr.2 = pc.2 then (if bit.val = 0 then wT else wF) else wF
          else if h : pc.1.val = pr.1.val + 1 then
            negEntries ⟨pr.1.val, by have := pc.1.isLt; omega⟩ pr.2 pc.2 bit
          else wF
      set D3 := D2 + oracleGateDepth (N * N * N)
      have h3 := emitFinMap_oracle_spec b2
        (fun i bi => emitFinMap bi fun j bj => bj.emitOracle N (mkArgs i j))
        (fun b' i row => ∀ j, (∀ k, b'.WireOk D3 (row j k)) ∧
          ∀ x k, b'.evalWire x (row j k) = intToBits (detOutBits N) (((List.finRange n).map (As x)).prod i j) k)
        (fun hp i row h j => ⟨fun k => ((h j).1 k).mono hp (le_refl _), fun x k => by
          rw [NCBuilder.evalWire_of_isPrefix hp x ((h j).1 k).1]; exact (h j).2 x k⟩)
        (n * (N * N * N + 1)) D3 (fun i bi hp1 => by
          have hj := emitFinMap_oracle_spec bi (fun j bj => bj.emitOracle N (mkArgs i j))
            (fun b' j out => (∀ k, b'.WireOk D3 (out k)) ∧
              ∀ x k, b'.evalWire x (out k) = intToBits (detOutBits N) (((List.finRange n).map (As x)).prod i j) k)
            (fun hp j out h => ⟨fun k => (h.1 k).mono hp (le_refl _), fun x k => by
              rw [NCBuilder.evalWire_of_isPrefix hp x (h.1 k).1]; exact h.2 x k⟩)
            (N * N * N + 1) D3 (fun j bj hp2 => by
              have hor := emitOracle_bounds bj N (D := D2) (mkArgs i j) (fun idx => by
                dsimp only [mkArgs]; split_ifs
                · exact h1.2.1.mono ((h2.1.pref.trans hp1).trans hp2) (by omega)
                · exact h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (by omega)
                · exact h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (by omega)
                · exact h1.2.1.mono ((h2.1.pref.trans hp1).trans hp2) (by omega)
                · exact h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (by omega)
                · exact h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (by omega)
                · exact ((h2.2 _ _ _).1 _).mono (hp1.trans hp2) (le_refl _)
                · exact h0.2.1.mono (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2) (by omega))
              refine ⟨hor.1, hor.2.1, fun x k => ?_⟩
              rw [hor.2.2 x k]
              have hdetEval : intDetProblem.eval N (fun idx => bj.evalWire x (mkArgs i j idx)) k =
                  intToBits (detOutBits N) (decodeIntMat N N (fun idx => bj.evalWire x (mkArgs i j idx))).det k := rfl
              rw [hdetEval]
              congr 1
              have hmat : decodeIntMat N N (fun idx => bj.evalWire x (mkArgs i j idx)) =
                  (((cookBlockMat (As x)).submatrix e.symm e.symm).updateRow
                    (e (Fin.last n, j)) (Pi.single (e (⟨0, Nat.zero_lt_succ n⟩, i)) 1)) := by
                ext row col
                dsimp only [decodeIntMat, Matrix.of_apply]
                have hbits : ∀ bit : Fin N, bj.evalWire x (mkArgs i j ⟨(row.val * N + col.val) * N + bit.val,
                    flat3_lt row col bit⟩) =
                  if row = e (Fin.last n, j) then
                    if col = e (⟨0, Nat.zero_lt_succ n⟩, i) then decide (bit.val = 0) else false
                  else
                    let pr := e.symm row; let pc := e.symm col
                    if pr.1.val = pc.1.val then
                      if pr.2 = pc.2 then decide (bit.val = 0) else false
                    else if h : pc.1.val = pr.1.val + 1 then
                      b2.evalWire x (negEntries ⟨pr.1.val, by have := pc.1.isLt; omega⟩ pr.2 pc.2 bit)
                    else false := by
                  intro bit; dsimp only [mkArgs]
                  obtain ⟨hdiv1, hmod1, hdiv2, hmod2⟩ := flat3_div_mod row col bit
                  have hrow : (⟨((row.val * N + col.val) * N + bit.val) / N / N,
                      (Nat.div_lt_iff_lt_mul hNpos).mpr ((Nat.div_lt_iff_lt_mul hNpos).mpr
                        (flat3_lt row col bit))⟩ : Fin N) = row := Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
                  have hcol : (⟨((row.val * N + col.val) * N + bit.val) / N % N,
                      Nat.mod_lt _ hNpos⟩ : Fin N) = col := Fin.ext (by dsimp only; rw [hdiv1, hmod2])
                  simp only [hrow, hcol, hmod1]
                  have heT := NCBuilder.evalWire_of_isPrefix ((h2.1.pref.trans hp1).trans hp2) x h1.2.1.1
                  have heF := NCBuilder.evalWire_of_isPrefix (((h1.1.pref.trans h2.1.pref).trans hp1).trans hp2)
                    x h0.2.1.1
                  rw [h1.2.2 x] at heT; rw [h0.2.2 x] at heF
                  by_cases h1' : row = e (Fin.last n, j)
                  · simp only [h1', ↓reduceIte]
                    by_cases h2' : col = e (⟨0, Nat.zero_lt_succ n⟩, i)
                    · simp only [h2', ↓reduceIte]
                      by_cases h3' : bit.val = 0
                      · simp only [h3', ↓reduceIte, decide_true]; exact heT
                      · simp only [h3', ↓reduceIte, decide_false]; exact heF
                    · simp only [h2', ↓reduceIte]; exact heF
                  · simp only [h1', ↓reduceIte]
                    by_cases h4' : (e.symm row).1.val = (e.symm col).1.val
                    · simp only [h4', ↓reduceIte]
                      by_cases h5' : (e.symm row).2 = (e.symm col).2
                      · simp only [h5', ↓reduceIte]
                        by_cases h6' : bit.val = 0
                        · simp only [h6', ↓reduceIte, decide_true]; exact heT
                        · simp only [h6', ↓reduceIte, decide_false]; exact heF
                      · simp only [h5', ↓reduceIte]; exact heF
                    · simp only [h4', ↓reduceIte]
                      by_cases h7' : (e.symm col).1.val = (e.symm row).1.val + 1
                      · simp only [h7', ↓reduceDIte]
                        exact NCBuilder.evalWire_of_isPrefix (hp1.trans hp2) x ((h2.2 _ _ _).1 bit).1
                      · simp only [h7', ↓reduceDIte]; exact heF
                rw [show (fun t : Fin N => bj.evalWire x (mkArgs i j ⟨(row.val * N + col.val) * N + t.val,
                    flat3_lt row col t⟩)) = _ from funext hbits]
                by_cases hrj : row = e (Fin.last n, j)
                · subst hrj; simp only [↓reduceIte, Matrix.updateRow_self]
                  by_cases hci : col = e (⟨0, Nat.zero_lt_succ n⟩, i)
                  · subst hci; simp [bitsToInt_one hNge2]
                  · simp only [hci, ↓reduceIte, Pi.single_eq_of_ne hci, bitsToInt_zero]
                · simp only [hrj, ↓reduceIte, Matrix.updateRow_ne hrj, Matrix.submatrix_apply,
                    cookBlockMat, Matrix.of_apply]
                  by_cases heq1 : (e.symm row).1.val = (e.symm col).1.val
                  · simp only [heq1, ↓reduceIte, Matrix.one_apply]
                    by_cases heq2 : (e.symm row).2 = (e.symm col).2
                    · simp [heq2, bitsToInt_one hNge2]
                    · simp [heq2, bitsToInt_zero]
                  · simp only [heq1, ↓reduceIte]
                    by_cases hsc : (e.symm col).1.val = (e.symm row).1.val + 1
                    · simp only [hsc, ↓reduceDIte]
                      exact (h2.2 ⟨(e.symm row).1.val, by have := (e.symm col).1.isLt; omega⟩
                        (e.symm row).2 (e.symm col).2).2 x
                    · simp [hsc, bitsToInt_zero]
              rw [hmat, det_updateRow_reindex e (cookBlockMat (As x)) (⟨0, Nat.zero_lt_succ n⟩, i) (Fin.last n, j)]
              exact cook85_block_det_eq_itmatprod (As x) i j)
          exact ⟨hj.1, hj.2⟩)
      have htot := (((toOracleBounds h0.1).trans (toOracleBounds h1.1)).trans
        (toOracleBounds h2.1)).trans h3.1
      have hn1 : 1 ≤ n := by omega
      have hNle : N ≤ 2 * (n * n) := by have := Nat.le_mul_self n; dsimp only [N]; nlinarith
      have hNsq : N * N ≤ 4 * (n * n) ^ 2 := by
        calc N * N ≤ (2 * (n * n)) * (2 * (n * n)) := Nat.mul_le_mul hNle hNle
          _ = 4 * (n * n) ^ 2 := by ring
      have hNcube : N * N * N ≤ 8 * (n * n) ^ 3 := by
        calc N * N * N ≤ (4 * (n * n) ^ 2) * (2 * (n * n)) := Nat.mul_le_mul hNsq hNle
          _ = 8 * (n * n) ^ 3 := by ring
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hsz : (mkCirc n).size ≤ 1 + 1 + n * (n * (n * S_neg)) + n * (n * (N * N * N + 1)) := by
          have hs := htot.size_le
          have h0s : (NCBuilder.empty intDetProblem (n * (n * n * n))).size = 0 := by
            simp [NCBuilder.empty, NCBuilder.size, gatesSize]
          rw [h0s, Nat.zero_add] at hs; dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]; exact hs
        have hlogN : Nat.log2 N ≤ N := Nat.log2_le_self N
        have hSneg : S_neg ≤ 20 * N * N := by
          dsimp only [S_neg]
          have := Nat.mul_le_mul_left N (show 13 + 3 * (Nat.log2 N + 1) ≤ 13 + 3 * (N + 1) by omega); nlinarith
        have hbase : (n * n) ^ 2 ≤ n * (n * n * n) + 2 := by
          have : n * (n * n * n) = (n * n) ^ 2 := by ring
          omega
        have hpow4 : (n * n) ^ 8 ≤ (n * (n * n * n) + 2) ^ 4 := by
          calc (n * n) ^ 8 = ((n * n) ^ 2) ^ 4 := by ring
            _ ≤ (n * (n * n * n) + 2) ^ 4 := Nat.pow_le_pow_left hbase 4
        have h1' : 1 ≤ n * n := by nlinarith
        have h2' : (n * n) ^ 4 ≤ (n * n) ^ 8 := Nat.pow_le_pow_right h1' (by decide)
        have h3' : n * (n * (n * S_neg)) ≤ 80 * (n * n) ^ 4 := by
          have hA : S_neg ≤ 80 * (n * n) ^ 2 := by linarith
          have hB : n * (n * (n * S_neg)) ≤ n * (n * (n * (80 * (n * n) ^ 2))) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hA))
          have hr1 : n * (n * (n * (80 * (n * n) ^ 2))) = 80 * n * (n * n) ^ 3 := by ring
          have hr2 : 80 * (n * n) ^ 4 = 80 * (n * n) * (n * n) ^ 3 := by ring
          have := Nat.mul_le_mul_right ((n * n) ^ 3) (Nat.mul_le_mul_left 80 (Nat.le_mul_self n))
          linarith
        have h4' : n * (n * (N * N * N + 1)) ≤ 9 * (n * n) ^ 4 := by
          have hA : N * N * N + 1 ≤ 9 * (n * n) ^ 3 := by have := Nat.one_le_pow 3 _ h1'; omega
          have hB := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hA)
          have hr : n * (n * (9 * (n * n) ^ 3)) = 9 * (n * n) ^ 4 := by ring
          omega
        have hpos : 1 ≤ (n * (n * n * n) + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        nlinarith
      · have hdp : (mkCirc n).depth ≤ D2 + oracleGateDepth (N * N * N) := by
          have hd := htot.depth_le
          have h0d : (NCBuilder.empty intDetProblem (n * (n * n * n))).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd
          rw [show max (max (max 0 0) D2) D3 = D2 + oracleGateDepth (N * N * N) by dsimp only [D3]; omega] at hd
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]; exact hd
        have hNcube' : N * N * N ≤ 8 * (n * (n * n * n) + 2) ^ 2 := by
          have : (n * n) ^ 3 ≤ (n * n) ^ 4 := Nat.pow_le_pow_right (by nlinarith) (by decide)
          have hr : (n * (n * n * n) + 2) ^ 2 = (n * n) ^ 4 + 4 * (n * n) ^ 2 + 4 := by ring
          omega
        have hlog3 := le_trans (oracleGateDepth_mono hNcube') (hB1 (n * (n * n * n)))
        have hlogN : Nat.log2 N ≤ oracleGateDepth (N * N * N) :=
          le_trans (nat_log2_mono (by nlinarith : N ≤ N * N * N + 1)) (Nat.le_succ _)
        have hposD := oracleGateDepth_pos (n * (n * n * n))
        dsimp only [D2] at hdp; nlinarith
      · funext outIdx
        have hitEv : itMatProdProblem.eval n x outIdx =
            intToBits (detOutBits n) (((List.finRange n).map (As x)).prod
              ⟨outIdx.val / detOutBits n / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr
                ((Nat.div_lt_iff_lt_mul (by dsimp only [detOutBits]; omega)).mpr outIdx.isLt)⟩
              ⟨outIdx.val / detOutBits n % n, Nat.mod_lt _ (by omega)⟩)
              ⟨outIdx.val % detOutBits n, Nat.mod_lt _ (by dsimp only [detOutBits]; omega)⟩ := by
          show encodeIntMat n (detOutBits n) (((List.finRange n).map (As x)).prod) outIdx = _
          dsimp only [encodeIntMat]
          simp only [show detOutBits n ≠ 0 by dsimp only [detOutBits]; omega, hn, ↓reduceDIte]
        rw [hitEv]
        dsimp only [mkCirc, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hn, ↓reduceDIte]
        have hW : 0 < detOutBits n := by dsimp only [detOutBits]; omega
        have hcell : outIdx.val / detOutBits n < n * n := (Nat.div_lt_iff_lt_mul hW).mpr outIdx.isLt
        have hi : outIdx.val / detOutBits n / n < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell
        have hleW : detOutBits n ≤ detOutBits N := by
          dsimp only [detOutBits, N]
          have h1 : n ≤ (n + 1) * n := by
            have : 1 ≤ n + 1 := by omega
            nlinarith
          have h2 : n * n ≤ (n + 1) * n * ((n + 1) * n) := Nat.mul_le_mul h1 h1
          nlinarith
        have h3ev := (h3.2 ⟨outIdx.val / detOutBits n / n, hi⟩
          ⟨outIdx.val / detOutBits n % n, Nat.mod_lt _ (by omega)⟩).2 x
          ⟨outIdx.val % detOutBits n, lt_of_lt_of_le (Nat.mod_lt _ hW) hleW⟩
        exact Eq.trans h3ev (intToBits_truncate hleW _ ⟨outIdx.val % detOutBits n, Nat.mod_lt _ hW⟩)
  exact ⟨mkCirc, 200, 4, 40 * B1 + 60, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **`MATPOW ≤_{NC¹} ITMATPROD` (`matpow_nc1Reduces_itMatProd`):**
Feeds `n` wire-copied instances of `A` into a single `ITMATPROD` oracle gate (zero extra gates). -/
theorem matpow_nc1Reduces_itMatProd : NC1Reduces matPowProblem itMatProdProblem := by
  let mkArgs : (n : Nat) → Fin (itMatProdProblem.inLen n) → WireRef (n * n * n) := fun n idx =>
    if h : n * n * n = 0 then
      Fin.elim0 (by
        have h0 : itMatProdProblem.inLen n = 0 := by dsimp [itMatProdProblem]; rw [h, Nat.mul_zero]
        exact h0 ▸ idx)
    else .inp ⟨idx.val % (n * n * n), Nat.mod_lt _ (by omega)⟩
  let mkCirc : (n : Nat) →
      NCOracleCircuit itMatProdProblem (n * n * n) (n * n * detOutBits n) := fun n =>
    let (b1, out) := (NCBuilder.empty itMatProdProblem (n * n * n)).emitOracle n (mkArgs n)
    b1.toCircuit out
  obtain ⟨B, _, hB⟩ := oracleGateDepth_poly_le 1 2
  have hspec : ∀ n, (mkCirc n).size ≤ 2 * (n * n * n + 2) ^ 2 ∧
      (mkCirc n).depth ≤ (B + 1) * oracleGateDepth (n * n * n) ∧
      ∀ x, (mkCirc n).eval x = matPowProblem.eval n x := by
    intro n
    have hor := emitOracle_bounds (NCBuilder.empty itMatProdProblem (n * n * n)) n (D := 0)
      (mkArgs n) (fun idx => by
        dsimp only [mkArgs]; split_ifs with h
        · have h0 : itMatProdProblem.inLen n = 0 := by dsimp [itMatProdProblem]; rw [h, Nat.mul_zero]
          exact Fin.elim0 (h0 ▸ idx)
        · exact ⟨trivial, Nat.zero_le 0⟩)
    have h1 : n ≤ n * n * n + 2 := by
      have := Nat.le_mul_self n; rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp
      · nlinarith
    have hsq : (n * n * n + 2) ^ 2 = (n * n * n) * (n * n * n) + 4 * (n * n * n) + 4 := by ring
    have h2 : n * (n * n * n) ≤ (n * n * n + 2) * (n * n * n) := Nat.mul_le_mul_right _ h1
    refine ⟨?_, ?_, fun x => ?_⟩
    · have hsz : (mkCirc n).size ≤ n * (n * n * n) + 1 := by
        simpa [mkCirc, itMatProdProblem, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
          NCBuilder.empty, gatesSize] using hor.1.size_le
      nlinarith
    · have hdp : (mkCirc n).depth ≤ oracleGateDepth (n * (n * n * n)) := by
        have hd := hor.1.depth_le
        have h0d : (NCBuilder.empty itMatProdProblem (n * n * n)).depth = 0 := by
          simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
        rw [h0d] at hd
        change ((NCBuilder.empty itMatProdProblem (n * n * n)).emitOracle n (mkArgs n)).1.depth ≤ _
        exact le_trans hd (by dsimp only [itMatProdProblem]; omega)
      have hlog := le_trans (oracleGateDepth_mono (by nlinarith : n * (n * n * n) ≤ 1 * (n * n * n + 2) ^ 2))
        (hB (n * n * n))
      have hpos := oracleGateDepth_pos (n * n * n); nlinarith
    · funext j
      dsimp only [mkCirc, NCOracleCircuit.eval, NCBuilder.toCircuit]
      change ((NCBuilder.empty itMatProdProblem (n * n * n)).emitOracle n (mkArgs n)).1.evalWire x
        (((NCBuilder.empty itMatProdProblem (n * n * n)).emitOracle n (mkArgs n)).2 j) = _
      rw [hor.2.2 x j]
      have heval : itMatProdProblem.eval n
            (fun i => (NCBuilder.empty itMatProdProblem (n * n * n)).evalWire x (mkArgs n i)) j =
          encodeIntMat n (detOutBits n) (((List.finRange n).map fun t : Fin n =>
            decodeIntMat n n fun idx =>
              (NCBuilder.empty itMatProdProblem (n * n * n)).evalWire x (mkArgs n
                ⟨t.val * (n * n * n) + idx.val, by
                  have ht := t.isLt; have hi := idx.isLt
                  have h1 : (t.val + 1) * (n * n * n) ≤ n * (n * n * n) := Nat.mul_le_mul_right _ ht
                  have h2 : (t.val + 1) * (n * n * n) = t.val * (n * n * n) + n * n * n := by ring
                  change t.val * (n * n * n) + idx.val < n * (n * n * n); omega⟩)).prod) j := rfl
      rw [heval]
      dsimp only [matPowProblem]
      congr 2
      by_cases h0 : n = 0
      · subst h0; simp
      · have hne : n * n * n ≠ 0 := by
          have : 1 ≤ n := by omega
          nlinarith
        have hmap : ((List.finRange n).map fun t : Fin n =>
            decodeIntMat n n fun idx =>
              (NCBuilder.empty itMatProdProblem (n * n * n)).evalWire x
                (mkArgs n ⟨t.val * (n * n * n) + idx.val, by
                  have ht := t.isLt; have hi := idx.isLt
                  have h1 : (t.val + 1) * (n * n * n) ≤ n * (n * n * n) := Nat.mul_le_mul_right _ ht
                  have h2 : (t.val + 1) * (n * n * n) = t.val * (n * n * n) + n * n * n := by ring
                  change t.val * (n * n * n) + idx.val < n * (n * n * n); omega⟩)) =
            (List.finRange n).map fun _ : Fin n => decodeIntMat n n x := by
          refine List.map_congr_left fun t _ => ?_
          congr 1; funext idx
          dsimp only [mkArgs]; simp only [hne, ↓reduceDIte]
          dsimp only [NCBuilder.evalWire, evalWire]
          congr 1; apply Fin.ext; dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.isLt]
        rw [hmap, ← segProd_full, segProd_const]
  exact ⟨mkCirc, 2, 2, B + 1, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **Cook's `MATPOW ≤_{NC¹} INT_DET` Reduction (`matpow_nc1Reduces_intDet`):**
Integer matrix powering belongs to `DET`. -/
theorem matpow_nc1Reduces_intDet : NC1Reduces matPowProblem intDetProblem :=
  nc1Reduces_trans matpow_nc1Reduces_itMatProd itMatProd_nc1Reduces_intDet

/-- **`STCONN ∈ DET` (`stconn_inDET`):**
Directed `s–t` reachability reduces in `NC¹` to `INT_DET`. -/
theorem stconn_inDET : InDET stconnProblem :=
  nc1Reduces_trans stconn_nc1Reduces_matpow matpow_nc1Reduces_intDet

/-- **Cook's `NL ⊆ DET` Inclusion (`nl_subset_det`):**
Every nondeterministic logspace problem belongs to `DET`. -/
theorem nl_subset_det {f : BoolProblem} (hf : InNL f) : InDET f :=
  nc1Reduces_trans (nl_subset_stconn_nc1 hf) stconn_inDET

/-- **`ADJUGATE ≤_{NC¹} INT_DET` (`adjugate_nc1Reduces_intDet`):**
Computes `A.adjugate` using `n²` parallel `INT_DET` calls via Cramer's row-replacement identity
`cramer_adjugate_eq_det_updateRow`. -/
theorem adjugate_nc1Reduces_intDet : NC1Reduces adjugateProblem intDetProblem := by
  let mkCirc : (n : Nat) →
      NCOracleCircuit intDetProblem (n * n * n) (n * n * detOutBits n) := fun n =>
    if hn : n ≤ 1 then
      let (b0, wF) := (NCBuilder.empty intDetProblem (n * n * n)).emitConst false
      let (b1, wT) := b0.emitConst true
      b1.toCircuit fun outIdx => if outIdx.val = 0 then wT else wF
    else
      let (b0, wF) := (NCBuilder.empty intDetProblem (n * n * n)).emitConst false
      let (b1, wT) := b0.emitConst true
      let (b2, detOuts) := emitFinMap b1 fun r br => emitFinMap br fun c bc =>
        let args : Fin (n * n * n) → WireRef (n * n * n) := fun idx =>
          let cell := idx.val / n
          have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt
          let row : Fin n := ⟨cell / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell⟩
          let col : Fin n := ⟨cell % n, Nat.mod_lt _ (by omega)⟩
          let bit : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩
          if row = c then
            if col = r then (if bit.val = 0 then wT else wF) else wF
          else .inp idx
        bc.emitOracle n args
      b2.toCircuit fun outIdx =>
        let W := detOutBits n
        have hW : 0 < W := by dsimp only [W, detOutBits]; omega
        let cell := outIdx.val / W
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul hW).mpr outIdx.isLt
        detOuts ⟨cell / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell⟩
          ⟨cell % n, Nat.mod_lt _ (by omega)⟩ ⟨outIdx.val % W, Nat.mod_lt _ hW⟩
  have hspec : ∀ n, (mkCirc n).size ≤ 10 * (n * n * n + 2) ^ 2 ∧
      (mkCirc n).depth ≤ 2 * oracleGateDepth (n * n * n) ∧
      ∀ x, (mkCirc n).eval x = adjugateProblem.eval n x := by
    intro n
    by_cases hn : n ≤ 1
    · have h0 := (NCBuilder.empty intDetProblem (n * n * n)).emitConst_spec false 0
      set b0 := ((NCBuilder.empty intDetProblem (n * n * n)).emitConst false).1
      have h1 := b0.emitConst_spec true 0
      have htot := h0.1.trans h1.1
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hs : (mkCirc n).size ≤ 2 := by
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          simpa [b0, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size, NCBuilder.empty,
            gatesSize] using htot.size_le
        have : 1 ≤ (n * n * n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        nlinarith
      · have hd : (mkCirc n).depth ≤ 0 := by
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          simpa [b0, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth, NCBuilder.empty,
            gateDepths, listMax] using htot.depth_le
        omega
      · funext outIdx
        by_cases h0n : n = 0
        · subst h0n; exact Fin.elim0 (by simpa using outIdx)
        · have hn1 : n = 1 := by omega
          subst hn1
          dsimp only [mkCirc, adjugateProblem, encodeIntMat, NCOracleCircuit.eval, NCBuilder.toCircuit]
          simp only [le_refl, show detOutBits 1 ≠ 0 by decide, show (1 : Nat) ≠ 0 by decide,
            ↓reduceDIte]
          have h1adj : (decodeIntMat 1 1 x).adjugate 0 0 = 1 := by
            rw [cramer_adjugate_eq_det_updateRow, Matrix.det_fin_one]; simp
          have hmod : outIdx.val % detOutBits 1 = outIdx.val := Nat.mod_eq_of_lt (by simpa using outIdx.isLt)
          have hdiv : outIdx.val / detOutBits 1 = 0 := Nat.div_eq_of_lt (by simpa using outIdx.isLt)
          have hz : (⟨outIdx.val / detOutBits 1 / 1, by rw [hdiv]; decide⟩ : Fin 1) = 0 :=
            Fin.ext (by dsimp only; rw [hdiv]; rfl)
          have hz2 : (⟨outIdx.val / detOutBits 1 % 1, Nat.mod_lt _ (by decide)⟩ : Fin 1) = 0 :=
            Fin.ext (by dsimp only; rw [Nat.mod_one]; rfl)
          simp only [hz, hz2, h1adj]
          change (b0.emitConst true).1.evalWire x (if outIdx.val = 0 then (b0.emitConst true).2
            else ((NCBuilder.empty intDetProblem (1 * 1 * 1)).emitConst false).2) =
            intToBits (detOutBits 1) 1 ⟨outIdx.val % detOutBits 1, _⟩
          have hbit1 : ∀ k : Fin 4, intToBits 4 1 k = decide (k.val = 0) := by decide
          split_ifs with ho0
          · rw [h1.2.2 x]; simp [detOutBits, ho0, hbit1]
          · rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1, h0.2.2 x]
            have hne : outIdx.val % 4 ≠ 0 := by
              have : outIdx.val < 4 := by simpa [detOutBits] using outIdx.isLt
              rw [Nat.mod_eq_of_lt this]; exact ho0
            simp [detOutBits, hne, hbit1]
    · have hge2 : 2 ≤ n := by omega
      have h0 := (NCBuilder.empty intDetProblem (n * n * n)).emitConst_spec false 0
      set b0 := ((NCBuilder.empty intDetProblem (n * n * n)).emitConst false).1
      set wF := ((NCBuilder.empty intDetProblem (n * n * n)).emitConst false).2
      have h1 := b0.emitConst_spec true 0
      set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
      let mkArgs : Fin n → Fin n → Fin (n * n * n) → WireRef (n * n * n) := fun r c idx =>
        let cell := idx.val / n
        have hcell : cell < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.isLt
        let row : Fin n := ⟨cell / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr hcell⟩
        let col : Fin n := ⟨cell % n, Nat.mod_lt _ (by omega)⟩
        let bit : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by omega)⟩
        if row = c then (if col = r then (if bit.val = 0 then wT else wF) else wF) else .inp idx
      set D2 := 0 + oracleGateDepth (n * n * n)
      let stepAdj : Fin n → NCBuilder intDetProblem (n * n * n) →
          NCBuilder intDetProblem (n * n * n) ×
            (Fin n → Fin (intDetProblem.outLen n) → WireRef (n * n * n)) :=
        fun r br => emitFinMap br fun c bc => bc.emitOracle n (mkArgs r c)
      have h2 := emitFinMap_oracle_spec b1 stepAdj
        (fun b' r row => ∀ c, (∀ k, b'.WireOk D2 (row c k)) ∧
          ∀ x k, b'.evalWire x (row c k) = intToBits (detOutBits n) ((decodeIntMat n n x).adjugate r c) k)
        (fun hp r row h c => ⟨fun k => ((h c).1 k).mono hp (le_refl _), fun x k => by
          rw [NCBuilder.evalWire_of_isPrefix hp x ((h c).1 k).1]; exact (h c).2 x k⟩)
        (n * (n * n * n + 1)) D2 (fun r br hp1 => by
          have hc := emitFinMap_oracle_spec br (fun c bc => bc.emitOracle n (mkArgs r c))
            (fun b' c out => (∀ k, b'.WireOk D2 (out k)) ∧
              ∀ x k, b'.evalWire x (out k) = intToBits (detOutBits n) ((decodeIntMat n n x).adjugate r c) k)
            (fun hp c out h => ⟨fun k => (h.1 k).mono hp (le_refl _), fun x k => by
              rw [NCBuilder.evalWire_of_isPrefix hp x (h.1 k).1]; exact h.2 x k⟩)
            (n * n * n + 1) D2 (fun c bc hp2 => by
              have hor := emitOracle_bounds bc n (D := 0) (mkArgs r c) (fun idx => by
                dsimp only [mkArgs]; split_ifs
                · exact h1.2.1.mono (hp1.trans hp2) (le_refl 0)
                · exact h0.2.1.mono ((h1.1.pref.trans hp1).trans hp2) (le_refl 0)
                · exact h0.2.1.mono ((h1.1.pref.trans hp1).trans hp2) (le_refl 0)
                · exact bc.wireOk_inp 0 idx)
              refine ⟨hor.1, hor.2.1, fun x k => ?_⟩
              rw [hor.2.2 x k]
              have hdetEval : intDetProblem.eval n (fun i => bc.evalWire x (mkArgs r c i)) k =
                  intToBits (detOutBits n) (decodeIntMat n n (fun i => bc.evalWire x (mkArgs r c i))).det k := rfl
              rw [hdetEval, cramer_adjugate_eq_det_updateRow]; congr 2
              ext row col
              dsimp only [decodeIntMat, Matrix.of_apply]
              have hbits : ∀ bit : Fin n, bc.evalWire x (mkArgs r c ⟨(row.val * n + col.val) * n + bit.val,
                  flat3_lt row col bit⟩) =
                if row = c then (if col = r then decide (bit.val = 0) else false)
                else x ⟨(row.val * n + col.val) * n + bit.val, flat3_lt row col bit⟩ := by
                intro bit; dsimp only [mkArgs]
                obtain ⟨hdiv1, hmod1, hdiv2, hmod2⟩ := flat3_div_mod row col bit
                have hrow : (⟨((row.val * n + col.val) * n + bit.val) / n / n,
                    (Nat.div_lt_iff_lt_mul (by omega)).mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr
                      (flat3_lt row col bit))⟩ : Fin n) = row := Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
                have hcol : (⟨((row.val * n + col.val) * n + bit.val) / n % n,
                    Nat.mod_lt _ (by omega)⟩ : Fin n) = col := Fin.ext (by dsimp only; rw [hdiv1, hmod2])
                simp only [hrow, hcol, hmod1]
                have heT := (NCBuilder.evalWire_of_isPrefix (hp1.trans hp2) x h1.2.1.1).trans (h1.2.2 x)
                have heF := (NCBuilder.evalWire_of_isPrefix ((h1.1.pref.trans hp1).trans hp2)
                  x h0.2.1.1).trans (h0.2.2 x)
                by_cases hrc : row = c
                · simp only [hrc, ↓reduceIte]
                  by_cases hcr : col = r
                  · simp only [hcr, ↓reduceIte]
                    by_cases hb0 : bit.val = 0
                    · simp only [hb0, ↓reduceIte, decide_true]; exact heT
                    · simp only [hb0, ↓reduceIte, decide_false]; exact heF
                  · simp only [hcr, ↓reduceIte]; exact heF
                · simp only [hrc, ↓reduceIte]; rfl
              rw [show (fun t : Fin n => bc.evalWire x (mkArgs r c ⟨(row.val * n + col.val) * n + t.val,
                  flat3_lt row col t⟩)) = _ from funext hbits]
              by_cases hrc : row = c
              · subst hrc; simp only [↓reduceIte, Matrix.updateRow_self]
                by_cases hcr : col = r
                · subst hcr; simp [bitsToInt_one hge2]
                · simp [hcr, bitsToInt_zero]
              · simp [hrc])
          exact ⟨hc.1, hc.2⟩)
      have htot := ((toOracleBounds h0.1).trans (toOracleBounds h1.1)).trans h2.1
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hsz : (mkCirc n).size ≤ 1 + 1 + n * (n * (n * n * n + 1)) := by
          have hs := htot.size_le
          have h0s : (NCBuilder.empty intDetProblem (n * n * n)).size = 0 := by
            simp [NCBuilder.empty, NCBuilder.size, gatesSize]
          rw [h0s, Nat.zero_add] at hs
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          exact hs
        have h1' : n * n ≤ n * n * n + 2 := by nlinarith
        have h2' : n * (n * (n * n * n + 1)) ≤ (n * n * n + 2) ^ 2 := by nlinarith
        have hpos : 1 ≤ (n * n * n + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        nlinarith
      · have hdp : (mkCirc n).depth ≤ oracleGateDepth (n * n * n) := by
          have hd := htot.depth_le
          have h0d : (NCBuilder.empty intDetProblem (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd
          have hsimp : max (max 0 0) D2 = oracleGateDepth (n * n * n) := by dsimp only [D2]; omega
          rw [hsimp] at hd
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          exact hd
        omega
      · funext outIdx
        have hadjEv : adjugateProblem.eval n x outIdx =
            intToBits (detOutBits n) ((decodeIntMat n n x).adjugate
              ⟨outIdx.val / detOutBits n / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr
                ((Nat.div_lt_iff_lt_mul (by dsimp only [detOutBits]; omega)).mpr outIdx.isLt)⟩
              ⟨outIdx.val / detOutBits n % n, Nat.mod_lt _ (by omega)⟩)
              ⟨outIdx.val % detOutBits n, Nat.mod_lt _ (by dsimp only [detOutBits]; omega)⟩ := by
          show encodeIntMat n (detOutBits n) (decodeIntMat n n x).adjugate outIdx = _
          dsimp only [encodeIntMat]
          simp only [show detOutBits n ≠ 0 by dsimp only [detOutBits]; omega,
            show n ≠ 0 by omega, ↓reduceDIte]
        rw [hadjEv]
        dsimp only [mkCirc, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hn, ↓reduceDIte]
        exact (h2.2 ⟨outIdx.val / detOutBits n / n, _⟩
          ⟨outIdx.val / detOutBits n % n, Nat.mod_lt _ (by omega)⟩).2 x
          ⟨outIdx.val % detOutBits n, Nat.mod_lt _ (by dsimp only [detOutBits]; omega)⟩
  exact ⟨mkCirc, 10, 2, 2, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **`INT_DET ≤_{NC¹} ADJUGATE` (`intDet_nc1Reduces_adjugate`):**
Embeds `A` in the bordered `(n + 1) × (n + 1)` matrix `fromBlocks 1 0 0 A`, makes one `ADJUGATE`
oracle call, and extracts entry `(0, 0)` via `det_eq_bordered_adjugate`. -/
theorem intDet_nc1Reduces_adjugate : NC1Reduces intDetProblem adjugateProblem := by
  let mkCirc : (n : Nat) → NCOracleCircuit adjugateProblem (n * n * n) (detOutBits n) := fun n =>
    if hn : n = 0 then
      let (b0, wF) := (NCBuilder.empty adjugateProblem (n * n * n)).emitConst false
      let (b1, wT) := b0.emitConst true
      b1.toCircuit fun i => if i.val = 0 then wT else wF
    else
      let N := n + 1
      let (b0, wF) := (NCBuilder.empty adjugateProblem (n * n * n)).emitConst false
      let (b1, wT) := b0.emitConst true
      let args : Fin (N * N * N) → WireRef (n * n * n) := fun idx =>
        have hN : 0 < N := by dsimp only [N]; omega
        let cell := idx.val / N
        have hcell : cell < N * N := (Nat.div_lt_iff_lt_mul hN).mpr idx.isLt
        let row : Fin N := ⟨cell / N, (Nat.div_lt_iff_lt_mul hN).mpr hcell⟩
        let col : Fin N := ⟨cell % N, Nat.mod_lt _ hN⟩
        let bit : Fin N := ⟨idx.val % N, Nat.mod_lt _ hN⟩
        if hr0 : row.val = 0 then
          if col.val = 0 then (if bit.val = 0 then wT else wF) else wF
        else if hc0 : col.val = 0 then wF
        else
          let r := row.val - 1; let c := col.val - 1
          let bIdx := if bit.val < n then bit.val else n - 1
          .inp ⟨(r * n + c) * n + bIdx, by
            have := row.isLt; have := col.isLt; have := bit.isLt
            have h1 : r < n := by omega
            have h2 : c < n := by omega
            have h3 : r * n + c < n * n := by nlinarith
            have h4 : bIdx < n := by dsimp only [bIdx]; split_ifs <;> omega
            nlinarith⟩
      let (b2, out) := b1.emitOracle N args
      b2.toCircuit fun j => out ⟨j.val, by
        have := j.isLt; dsimp only [adjugateProblem, detOutBits, N] at *; nlinarith⟩
  obtain ⟨B, _, hB⟩ := oracleGateDepth_poly_le 8 1
  have hspec : ∀ n, (mkCirc n).size ≤ 20 * (n * n * n + 2) ^ 1 ∧
      (mkCirc n).depth ≤ (B + 2) * oracleGateDepth (n * n * n) ∧
      ∀ x, (mkCirc n).eval x = intDetProblem.eval n x := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 := (NCBuilder.empty adjugateProblem 0).emitConst_spec false 0
      set b0 := ((NCBuilder.empty adjugateProblem 0).emitConst false).1
      have h1 := b0.emitConst_spec true 0
      have htot := h0.1.trans h1.1
      refine ⟨by
          have hs : (mkCirc 0).size ≤ 2 := by
            dsimp only [mkCirc]; simp only [↓reduceDIte]
            simpa [b0, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size, NCBuilder.empty,
              gatesSize] using htot.size_le
          omega,
        by
          have hd : (mkCirc 0).depth ≤ 0 := by
            dsimp only [mkCirc]; simp only [↓reduceDIte]
            simpa [b0, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth, NCBuilder.empty,
              gateDepths, listMax] using htot.depth_le
          omega,
        fun x => funext fun j => by
          dsimp only [mkCirc, intDetProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
          simp only [↓reduceDIte, Matrix.det_fin_zero]
          change (b0.emitConst true).1.evalWire x (if j.val = 0 then (b0.emitConst true).2
            else ((NCBuilder.empty adjugateProblem 0).emitConst false).2) = intToBits 2 1 j
          have h2b : ∀ k : Fin 2, intToBits 2 1 k = decide (k.val = 0) := by decide
          split_ifs with hj0
          · rw [h1.2.2 x, h2b j]; simp [hj0]
          · rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1, h0.2.2 x, h2b j]; simp [hj0]⟩
    · set N := n + 1
      have hNge2 : 2 ≤ N := by dsimp only [N]; omega
      have h0 := (NCBuilder.empty adjugateProblem (n * n * n)).emitConst_spec false 0
      set b0 := ((NCBuilder.empty adjugateProblem (n * n * n)).emitConst false).1
      set wF := ((NCBuilder.empty adjugateProblem (n * n * n)).emitConst false).2
      have h1 := b0.emitConst_spec true 0
      set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
      let args : Fin (N * N * N) → WireRef (n * n * n) := fun idx =>
        have hN : 0 < N := by omega
        let cell := idx.val / N
        have hcell : cell < N * N := (Nat.div_lt_iff_lt_mul hN).mpr idx.isLt
        let row : Fin N := ⟨cell / N, (Nat.div_lt_iff_lt_mul hN).mpr hcell⟩
        let col : Fin N := ⟨cell % N, Nat.mod_lt _ hN⟩
        let bit : Fin N := ⟨idx.val % N, Nat.mod_lt _ hN⟩
        if hr0 : row.val = 0 then
          if col.val = 0 then (if bit.val = 0 then wT else wF) else wF
        else if hc0 : col.val = 0 then wF
        else
          let r := row.val - 1; let c := col.val - 1
          let bIdx := if bit.val < n then bit.val else n - 1
          .inp ⟨(r * n + c) * n + bIdx, by
            have := row.isLt; have := col.isLt; have := bit.isLt
            have h1' : r < n := by omega
            have h2' : c < n := by omega
            have h3' : r * n + c < n * n := by nlinarith
            have h4' : bIdx < n := by dsimp only [bIdx]; split_ifs <;> omega
            nlinarith⟩
      have hor := emitOracle_bounds b1 N (D := 0) args (fun idx => by
        dsimp only [args]; split_ifs
        · exact h1.2.1
        · exact h0.2.1.mono h1.1.pref (le_refl 0)
        · exact h0.2.1.mono h1.1.pref (le_refl 0)
        · exact h0.2.1.mono h1.1.pref (le_refl 0)
        · exact b1.wireOk_inp 0 _
        · exact b1.wireOk_inp 0 _)
      have htot := ((toOracleBounds h0.1).trans (toOracleBounds h1.1)).trans hor.1
      have hNcube : N * N * N ≤ 8 * (n * n * n) := by
        have hle : N ≤ 2 * n := by dsimp only [N]; omega
        have hsq : N * N ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hle hle
        calc N * N * N ≤ (2 * n) * (2 * n) * (2 * n) := Nat.mul_le_mul hsq hle
          _ = 8 * (n * n * n) := by ring
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hsz : (mkCirc n).size ≤ 1 + 1 + (N * N * N + 1) := by
          have hs := htot.size_le
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          change (b1.emitOracle N args).1.size ≤ _
          simpa [adjugateProblem, NCBuilder.empty, NCBuilder.size, gatesSize] using hs
        rw [Nat.pow_one]; omega
      · have hdp : (mkCirc n).depth ≤ oracleGateDepth (N * N * N) := by
          have hd := htot.depth_le
          dsimp only [mkCirc]; simp only [hn, ↓reduceDIte]
          change (b1.emitOracle N args).1.depth ≤ _
          have h0d : (NCBuilder.empty adjugateProblem (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd
          have hsimp : max (max 0 0) (0 + oracleGateDepth (N * N * N)) =
              oracleGateDepth (N * N * N) := by omega
          simpa [adjugateProblem, hsimp] using hd
        have hlog := le_trans (oracleGateDepth_mono
          (by rw [Nat.pow_one]; omega : N * N * N ≤ 8 * (n * n * n + 2) ^ 1))
          (hB (n * n * n))
        have hpos := oracleGateDepth_pos (n * n * n)
        nlinarith
      · funext j
        dsimp only [mkCirc, intDetProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hn, ↓reduceDIte]
        change (b1.emitOracle N args).1.evalWire x ((b1.emitOracle N args).2 ⟨j.val, _⟩) = _
        rw [hor.2.2 x ⟨j.val, _⟩]
        have hltW : j.val < detOutBits N := by
          have := j.isLt; dsimp only [detOutBits, N] at *; nlinarith
        have hW0 : detOutBits N ≠ 0 := by dsimp only [detOutBits]; omega
        have hN0 : N ≠ 0 := by omega
        have hdiv : j.val / detOutBits N = 0 := Nat.div_eq_of_lt hltW
        have hmod : j.val % detOutBits N = j.val := Nat.mod_eq_of_lt hltW
        have hadjEval : adjugateProblem.eval N (fun i => b1.evalWire x (args i))
              ⟨j.val, by have := j.isLt; dsimp only [adjugateProblem, detOutBits, N] at *; nlinarith⟩ =
            intToBits (detOutBits N)
              ((decodeIntMat N N (fun idx => b1.evalWire x (args idx))).adjugate 0 0)
              ⟨j.val % detOutBits N, Nat.mod_lt _ (by omega)⟩ := by
          show encodeIntMat N (detOutBits N)
            (decodeIntMat N N (fun idx => b1.evalWire x (args idx))).adjugate _ = _
          dsimp only [encodeIntMat]
          simp only [hW0, hN0, ↓reduceDIte]
          have h00 : (⟨j.val / detOutBits N / N, (Nat.div_lt_iff_lt_mul (by omega)).mpr
              ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
                have := j.isLt; dsimp only [detOutBits, N] at *; nlinarith))⟩ : Fin N) = 0 :=
            Fin.ext (by dsimp only; rw [hdiv, Nat.zero_div]; rfl)
          have h01 : (⟨j.val / detOutBits N % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = 0 :=
            Fin.ext (by dsimp only; rw [hdiv, Nat.zero_mod]; rfl)
          rw [h00, h01]
        rw [hadjEval]
        let e1 : Fin 1 ⊕ Fin n ≃ Fin N :=
          finSumFinEquiv.trans (finCongr (show 1 + n = N by dsimp only [N]; omega))
        have hmat : decodeIntMat N N (fun idx => b1.evalWire x (args idx)) =
            (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 (decodeIntMat n n x)).submatrix
              e1.symm e1.symm := by
          ext row col
          dsimp only [decodeIntMat, Matrix.of_apply]
          have hbits : ∀ bit : Fin N, b1.evalWire x (args ⟨(row.val * N + col.val) * N + bit.val,
              flat3_lt row col bit⟩) =
            if hr0 : row.val = 0 then
              if col.val = 0 then decide (bit.val = 0) else false
            else if hc0 : col.val = 0 then false
            else signExtBool N (fun k : Fin n => x ⟨((row.val - 1) * n + (col.val - 1)) * n + k.val,
              flat3_lt ⟨row.val - 1, by have := row.isLt; dsimp only [N] at *; omega⟩
                ⟨col.val - 1, by have := col.isLt; dsimp only [N] at *; omega⟩ k⟩) bit := by
            intro bit; dsimp only [args]
            obtain ⟨hdiv1, hmod1, hdiv2, hmod2⟩ := flat3_div_mod row col bit
            simp only [hdiv1, hdiv2, hmod2, hmod1]
            have heF := (NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1).trans (h0.2.2 x)
            by_cases hr0 : row.val = 0
            · simp only [hr0, ↓reduceDIte]
              by_cases hc0 : col.val = 0
              · simp only [hc0, ↓reduceIte]
                by_cases hb0 : bit.val = 0
                · simp only [hb0, ↓reduceIte, decide_true]; exact h1.2.2 x
                · simp only [hb0, ↓reduceIte, decide_false]; exact heF
              · simp only [hc0, ↓reduceIte]; exact heF
            · simp only [hr0, ↓reduceDIte]
              by_cases hc0 : col.val = 0
              · simp only [hc0, ↓reduceDIte]; exact heF
              · simp only [hc0, ↓reduceDIte, signExtBool, hn]; split_ifs <;> rfl
          rw [show (fun bit : Fin N => b1.evalWire x (args _)) = _ from funext hbits]
          dsimp only [Matrix.submatrix_apply]
          have he1_0 : ∀ u : Fin N, u.val = 0 → e1.symm u = Sum.inl 0 := fun u hu => by
            apply e1.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [e1, hu])
          have he1_s : ∀ (u : Fin N) (hu : u.val ≠ 0),
              e1.symm u = Sum.inr ⟨u.val - 1, by have := u.isLt; dsimp only [N] at *; omega⟩ := fun u hu => by
            apply e1.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext (by simp [e1]; omega)
          by_cases hr0 : row.val = 0
          · rw [he1_0 row hr0]; simp only [hr0, ↓reduceDIte]
            by_cases hc0 : col.val = 0
            · rw [he1_0 col hc0]; simp only [hc0, ↓reduceIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq]
              exact bitsToInt_one hNge2
            · rw [he1_s col hc0]; simp [hc0, bitsToInt_zero]
          · rw [he1_s row hr0]; simp only [hr0, ↓reduceDIte]
            by_cases hc0 : col.val = 0
            · rw [he1_0 col hc0]; simp [hc0, bitsToInt_zero]
            · rw [he1_s col hc0]; simp only [hc0, ↓reduceDIte, Matrix.fromBlocks_apply₂₂]
              rw [bitsToInt_signExtBool (by omega) (by dsimp only [N]; omega)]; rfl
        have hadj : (decodeIntMat N N (fun idx => b1.evalWire x (args idx))).adjugate 0 0 =
            (decodeIntMat n n x).det := by
          rw [hmat, cramer_adjugate_eq_det_updateRow]
          have h0e : (0 : Fin N) = e1 (Sum.inl 0) := Fin.ext (by simp [e1])
          rw [h0e, det_updateRow_reindex e1 _ (Sum.inl 0) (Sum.inl 0),
            ← cramer_adjugate_eq_det_updateRow]
          exact det_eq_bordered_adjugate (decodeIntMat n n x)
        rw [hadj]
        have hleW : detOutBits n ≤ detOutBits N := by dsimp only [detOutBits, N]; nlinarith
        have hidx : (⟨j.val % detOutBits N, Nat.mod_lt _ (by omega)⟩ : Fin (detOutBits N)) =
            ⟨j.val, lt_of_lt_of_le j.isLt hleW⟩ := Fin.ext hmod
        rw [hidx]; exact intToBits_truncate hleW _ j
  exact ⟨mkCirc, 20, 1, B + 2, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **Cook's `ADJUGATE ≡_{NC¹} INT_DET` Equivalence (`adjugate_nc1Equiv_intDet`):** -/
theorem adjugate_nc1Equiv_intDet : NC1Equiv adjugateProblem intDetProblem :=
  ⟨adjugate_nc1Reduces_intDet, intDet_nc1Reduces_adjugate⟩

/-- **`MATINV ≤_{NC¹} INT_DET` (`matInv_nc1Reduces_intDet`):**
Computes the exact rational inverse pair `(A.adjugate, A.det)` via `ADJUGATE` and `INT_DET`. -/
theorem matInv_nc1Reduces_intDet : NC1Reduces matInvProblem intDetProblem := by
  obtain ⟨Cadj, csA, dsA, cdA, hszA, hdpA, hevA⟩ := adjugate_nc1Reduces_intDet
  let mkCirc : (n : Nat) →
      NCOracleCircuit intDetProblem (n * n * n) (n * n * detOutBits n + detOutBits n) := fun n =>
    let b0 : NCBuilder intDetProblem (n * n * n) := ⟨(Cadj n).gates⟩
    let (b1, wF) := b0.emitConst false
    let (b2, detOut) := b1.emitOracle n (fun i => .inp i)
    b2.toCircuit fun idx =>
      if h : idx.val < n * n * detOutBits n then
        match (Cadj n).outputs ⟨idx.val, h⟩ with
        | .inp i => .inp i
        | .gate k b => if k < (Cadj n).gates.length then .gate k b else wF
      else detOut ⟨idx.val - n * n * detOutBits n, by
        have := idx.isLt; dsimp only [intDetProblem] at *; omega⟩
  have hspec : ∀ n, (mkCirc n).size ≤ (csA + 3) * (n * n * n + 2) ^ (max dsA 1) ∧
      (mkCirc n).depth ≤ (cdA + 2) * oracleGateDepth (n * n * n) ∧
      ∀ x, (mkCirc n).eval x = matInvProblem.eval n x := by
    intro n
    let b0 : NCBuilder intDetProblem (n * n * n) := ⟨(Cadj n).gates⟩
    have hc := b0.emitConst_spec false 0
    have hor := emitOracle_bounds (b0.emitConst false).1 n (D := 0)
      (fun i => .inp i) (fun i => ⟨trivial, Nat.zero_le 0⟩)
    have htot := (toOracleBounds hc.1).trans hor.1
    refine ⟨?_, ?_, fun x => funext fun idx => ?_⟩
    · have hsz : (mkCirc n).size ≤ (Cadj n).size + (1 + (n * n * n + 1)) := by
        simpa [mkCirc, b0, intDetProblem, adjugateProblem, NCOracleCircuit.size,
          NCBuilder.toCircuit, NCBuilder.size] using htot.size_le
      have hpow1 := Nat.pow_le_pow_right (by omega : 1 ≤ n * n * n + 2) (le_max_left dsA 1)
      have hpow2 : n * n * n + 2 ≤ (n * n * n + 2) ^ (max dsA 1) := by
        conv_lhs => rw [← Nat.pow_one (n * n * n + 2)]
        exact Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hmul := Nat.mul_le_mul_left csA hpow1
      have hA : (Cadj n).size ≤ csA * (n * n * n + 2) ^ dsA := hszA n
      nlinarith
    · have hdp : (mkCirc n).depth ≤ max (Cadj n).depth (oracleGateDepth (n * n * n)) := by
        have hd := htot.depth_le
        have hsimp : max 0 (0 + oracleGateDepth (n * n * n)) = oracleGateDepth (n * n * n) := by omega
        simpa [mkCirc, b0, intDetProblem, adjugateProblem, NCOracleCircuit.depth,
          NCBuilder.toCircuit, NCBuilder.depth, hsimp] using hd
      have hA : (Cadj n).depth ≤ cdA * oracleGateDepth (n * n * n) := hdpA n
      have hpos := oracleGateDepth_pos (n * n * n)
      have hr : (cdA + 2) * oracleGateDepth (n * n * n) =
          cdA * oracleGateDepth (n * n * n) + 2 * oracleGateDepth (n * n * n) := by ring
      omega
    · let x' : Fin (n * n * n) → Bool := x
      dsimp only [mkCirc, matInvProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
      by_cases hlt : idx.val < n * n * detOutBits n
      · simp only [hlt, ↓reduceDIte]
        have hgate : evalWire x' (evalGates x' [] ((b0.emitConst false).1.emitOracle n
            (fun i => .inp i)).1.gates)
            (match (Cadj n).outputs ⟨idx.val, hlt⟩ with
             | .inp i => .inp i
             | .gate k b => if k < (Cadj n).gates.length then .gate k b else (b0.emitConst false).2) =
            (Cadj n).eval x' ⟨idx.val, hlt⟩ := by
          dsimp only [NCOracleCircuit.eval]
          cases hco : (Cadj n).outputs ⟨idx.val, hlt⟩ with
          | inp _ => rfl
          | gate k b =>
              by_cases hk : k < (Cadj n).gates.length
              · simp only [hk, ↓reduceIte]
                exact NCBuilder.evalWire_of_isPrefix (hc.1.pref.trans hor.1.pref) x'
                  (show (WireRef.gate k b).ValidIn b0.gates.length from hk)
              · simp only [hk, ↓reduceIte]
                change ((b0.emitConst false).1.emitOracle n (fun i => .inp i)).1.evalWire x' (b0.emitConst false).2 = _
                rw [NCBuilder.evalWire_of_isPrefix hor.1.pref x' hc.2.1.1, hc.2.2 x']
                have hge : (evalGates (inN := adjugateProblem.inLen n) x' [] (Cadj n).gates).length ≤ k := by
                  have hlen := evalGates_length (g := intDetProblem) (inN := adjugateProblem.inLen n)
                    x' [] (Cadj n).gates
                  simp only [List.length_nil, Nat.zero_add] at hlen; omega
                dsimp only [evalWire]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
        change evalWire x' _ _ = _; rw [hgate, hevA n x']; rfl
      · simp only [hlt, ↓reduceDIte]
        change ((b0.emitConst false).1.emitOracle n _).1.evalWire x' (((b0.emitConst false).1.emitOracle n _).2 _) = _
        rw [hor.2.2 x' _]; rfl
  exact ⟨mkCirc, csA + 3, max dsA 1, cdA + 2, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **`INT_DET ≤_{NC¹} MATINV` (`intDet_nc1Reduces_matInv`):**
Extracts the determinant component from a single `MATINV` oracle call (zero extra gates). -/
theorem intDet_nc1Reduces_matInv : NC1Reduces intDetProblem matInvProblem := by
  let mkCirc : (n : Nat) → NCOracleCircuit matInvProblem (n * n * n) (detOutBits n) := fun n =>
    let (b1, out) := (NCBuilder.empty matInvProblem (n * n * n)).emitOracle n (fun i => .inp i)
    b1.toCircuit fun j => out ⟨n * n * detOutBits n + j.val, by have := j.isLt; dsimp [matInvProblem]; omega⟩
  refine ⟨mkCirc, 2, 1, 1, fun n => ?_, fun n => ?_, fun n x => ?_⟩
  · have hor := emitOracle_bounds (NCBuilder.empty matInvProblem (n * n * n)) n (D := 0)
      (fun i => .inp i) (fun i => ⟨trivial, Nat.zero_le 0⟩)
    have hsz : (mkCirc n).size ≤ n * n * n + 1 := by
      simpa [mkCirc, matInvProblem, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
        NCBuilder.empty, gatesSize] using hor.1.size_le
    change (mkCirc n).size ≤ 2 * (n * n * n + 2) ^ 1; rw [Nat.pow_one]; omega
  · have hor := emitOracle_bounds (NCBuilder.empty matInvProblem (n * n * n)) n (D := 0)
      (fun i => .inp i) (fun i => ⟨trivial, Nat.zero_le 0⟩)
    have hdp : (mkCirc n).depth ≤ oracleGateDepth (n * n * n) := by
      have hd := hor.1.depth_le
      have h0d : (NCBuilder.empty matInvProblem (n * n * n)).depth = 0 := by
        simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
      rw [h0d] at hd
      simpa [mkCirc, matInvProblem, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth] using hd
    change (mkCirc n).depth ≤ 1 * oracleGateDepth (n * n * n); omega
  · have hor := emitOracle_bounds (NCBuilder.empty matInvProblem (n * n * n)) n (D := 0)
      (fun i => .inp i) (fun i => ⟨trivial, Nat.zero_le 0⟩)
    funext j; dsimp only [mkCirc, NCOracleCircuit.eval, NCBuilder.toCircuit]
    change ((NCBuilder.empty matInvProblem (n * n * n)).emitOracle n _).1.evalWire x
      (((NCBuilder.empty matInvProblem (n * n * n)).emitOracle n _).2 _) = _
    rw [hor.2.2 x _]; dsimp only [matInvProblem, intDetProblem]
    simp only [show ¬ (n * n * detOutBits n + j.val < n * n * detOutBits n) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]; rfl

/-- **Cook's `MATINV ≡_{NC¹} INT_DET` Equivalence (`matInv_nc1Equiv_intDet`):** -/
theorem matInv_nc1Equiv_intDet : NC1Equiv matInvProblem intDetProblem :=
  ⟨matInv_nc1Reduces_intDet, intDet_nc1Reduces_matInv⟩

/-- **`INT_DET ≤_{NC¹} CHARPOLY` (`intDet_nc1Reduces_charpoly`):**
Extracts the constant coefficient `χ_A(0) = (-1)^n * A.det` from a single `CHARPOLY` oracle call
and negates it in `O(log n)` depth when `n` is odd. -/
theorem intDet_nc1Reduces_charpoly : NC1Reduces intDetProblem charpolyProblem := by
  let mkCirc : (n : Nat) → NCOracleCircuit charpolyProblem (n * n * n) (detOutBits n) := fun n =>
    let (b1, out) := (NCBuilder.empty charpolyProblem (n * n * n)).emitOracle n (fun i => .inp i)
    let lowBits : Fin (detOutBits n) → WireRef (n * n * n) := fun j =>
      out ⟨j.val, by
        have := j.isLt; dsimp only [charpolyProblem, charpolyOutBits, detOutBits] at *
        have h1 : 2 * n * n + 2 ≤ 2 * n * n + n + 4 := by omega
        have h2 : 1 * (2 * n * n + n + 4) ≤ (n + 1) * (2 * n * n + n + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        omega⟩
    if n % 2 = 0 then
      b1.toCircuit lowBits
    else
      let (b2, negOut) := emitNegMod b1 lowBits
      b2.toCircuit negOut
  have hspec : ∀ n, (mkCirc n).size ≤ 100 * (n * n * n + 2) ^ 2 ∧
      (mkCirc n).depth ≤ 25 * oracleGateDepth (n * n * n) ∧
      ∀ x, (mkCirc n).eval x = intDetProblem.eval n x := by
    intro n
    have hWle : detOutBits n ≤ charpolyOutBits n := by dsimp only [detOutBits, charpolyOutBits]; omega
    have hWleO : detOutBits n ≤ (n + 1) * charpolyOutBits n := by
      have : 1 * charpolyOutBits n ≤ (n + 1) * charpolyOutBits n := Nat.mul_le_mul_right _ (by omega)
      omega
    have hor := emitOracle_bounds (NCBuilder.empty charpolyProblem (n * n * n)) n (D := 0)
      (fun i => .inp i) (fun i => ⟨trivial, Nat.zero_le 0⟩)
    set b1 := ((NCBuilder.empty charpolyProblem (n * n * n)).emitOracle n (fun i => .inp i)).1
    set out := ((NCBuilder.empty charpolyProblem (n * n * n)).emitOracle n (fun i => .inp i)).2
    set W := detOutBits n
    let lowBits : Fin W → WireRef (n * n * n) := fun j =>
      out ⟨j.val, lt_of_lt_of_le j.isLt hWleO⟩
    have hlowOk : ∀ j, b1.WireOk (0 + oracleGateDepth (n * n * n)) (lowBits j) :=
      fun j => hor.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hWleO⟩
    have hlowEval : ∀ (x : Fin (n * n * n) → Bool) (j : Fin W),
        b1.evalWire x (lowBits j) = intToBits W ((decodeIntMat n n x).charpoly.coeff 0) j := by
      intro x j
      dsimp only [lowBits]; rw [hor.2.2 x]
      have hcpEv : charpolyProblem.eval n (fun i => (NCBuilder.empty charpolyProblem (n * n * n)).evalWire x (.inp i))
            ⟨j.val, lt_of_lt_of_le j.isLt hWleO⟩ =
          intToBits (charpolyOutBits n) ((decodeIntMat n n x).charpoly.coeff (j.val / charpolyOutBits n))
            ⟨j.val % charpolyOutBits n, Nat.mod_lt _ (by dsimp only [charpolyOutBits]; omega)⟩ := rfl
      rw [hcpEv]
      have hltM : j.val < charpolyOutBits n := lt_of_lt_of_le j.isLt hWle
      have hdiv : j.val / charpolyOutBits n = 0 := Nat.div_eq_of_lt hltM
      have hmod : j.val % charpolyOutBits n = j.val := Nat.mod_eq_of_lt hltM
      have hidx : (⟨j.val % charpolyOutBits n, Nat.mod_lt _ (by dsimp only [charpolyOutBits]; omega)⟩ :
          Fin (charpolyOutBits n)) = ⟨j.val, hltM⟩ := Fin.ext hmod
      rw [hdiv, hidx]; exact intToBits_truncate hWle _ j
    have hc0 : ∀ x, (decodeIntMat n n x).charpoly.coeff 0 = (-1 : ℤ) ^ n * (decodeIntMat n n x).det := by
      intro x
      have h0 := charpoly_eval_eq_det_sub (decodeIntMat n n x) 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at h0
      exact h0
    have hWleSz : W ≤ 2 * (n * n * n + 2) := by
      dsimp only [W, detOutBits]
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · omega
      · have h1 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hp
        have h2 : 2 * n * n = 2 * (n * n) := by ring
        omega
    by_cases hev : n % 2 = 0
    · refine ⟨?_, ?_, fun x => ?_⟩
      · have hs : (mkCirc n).size ≤ n * n * n + 1 := by
          dsimp only [mkCirc]; simp only [hev, ↓reduceIte]
          simpa [b1, charpolyProblem, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size,
            NCBuilder.empty, gatesSize] using hor.1.size_le
        have : n * n * n + 2 ≤ (n * n * n + 2) ^ 2 := by nlinarith
        nlinarith
      · have hd : (mkCirc n).depth ≤ oracleGateDepth (n * n * n) := by
          have hd0 := hor.1.depth_le
          have h0d : (NCBuilder.empty charpolyProblem (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd0; dsimp only [mkCirc]; simp only [hev, ↓reduceIte]
          simpa [b1, charpolyProblem, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth] using hd0
        omega
      · funext j; dsimp only [mkCirc, intDetProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hev, ↓reduceIte]; change b1.evalWire x (lowBits j) = _
        rw [hlowEval x j, hc0 x, Even.neg_one_pow (Nat.even_iff.mpr hev), one_mul]
    · have hne := emitNegMod_spec b1 lowBits hlowOk; have htot := hor.1.trans (toOracleBounds hne.1)
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hs : (mkCirc n).size ≤ (n * n * n + 1) + (3 + W * (13 + 3 * (Nat.log2 W + 1))) := by
          have hs0 := htot.size_le
          have h0s : (NCBuilder.empty charpolyProblem (n * n * n)).size = 0 := by
            simp [NCBuilder.empty, NCBuilder.size, gatesSize]
          rw [h0s, Nat.zero_add] at hs0; dsimp only [mkCirc]; simp only [hev, ↓reduceIte]; exact hs0
        have hlogW := Nat.log2_le_self W
        have h1 := Nat.mul_le_mul_left W (show 13 + 3 * (Nat.log2 W + 1) ≤ 16 + 3 * W by omega)
        have h2 : W * (16 + 3 * W) ≤ 19 * W * W := by
          have : 1 ≤ W := by dsimp only [W, detOutBits]; omega
          nlinarith
        have h3 : W * W ≤ 4 * (n * n * n + 2) ^ 2 := by nlinarith
        have h4 : n * n * n + 2 ≤ (n * n * n + 2) ^ 2 := by nlinarith
        nlinarith
      · have hd : (mkCirc n).depth ≤ oracleGateDepth (n * n * n) + 2 * Nat.log2 W + 10 := by
          have hd0 := htot.depth_le
          have h0d : (NCBuilder.empty charpolyProblem (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd0
          have hsimp : max (0 + oracleGateDepth (n * n * n))
              (0 + oracleGateDepth (n * n * n) + 2 * Nat.log2 W + 10) =
              oracleGateDepth (n * n * n) + 2 * Nat.log2 W + 10 := by omega
          dsimp only [mkCirc]; simp only [hev, ↓reduceIte]
          change (emitNegMod b1 lowBits).1.depth ≤ _
          exact le_trans hd0 (by dsimp only [charpolyProblem] at *; omega)
        have hlogW : Nat.log2 W ≤ 3 * oracleGateDepth (n * n * n) := by
          have hW2 : W ≤ 4 * (n * n * n + 1) := by omega
          have hm := le_trans (nat_log2_mono hW2) (nat_log2_mul_le 4 (n * n * n + 1))
          have : Nat.log2 4 = 2 := by decide
          dsimp only [oracleGateDepth]; omega
        have hpos := oracleGateDepth_pos (n * n * n)
        omega
      · funext j
        dsimp only [mkCirc, intDetProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
        simp only [hev, ↓reduceIte]
        change (emitNegMod b1 lowBits).1.evalWire x ((emitNegMod b1 lowBits).2 j) = _
        have hz := hne.2.2 x
        have hlowZ : bitsToZMod (fun k => b1.evalWire x (lowBits k)) =
            (((decodeIntMat n n x).charpoly.coeff 0 : ℤ) : ZMod (2 ^ W)) := by
          rw [show (fun k => b1.evalWire x (lowBits k)) = _ from funext (hlowEval x)]
          exact bitsToZMod_zmodToBits _
        rw [hlowZ, hc0 x] at hz
        have hsign : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [hsign, neg_one_mul, Int.cast_neg, neg_neg] at hz
        have hbits : (fun k => (emitNegMod b1 lowBits).1.evalWire x ((emitNegMod b1 lowBits).2 k)) =
            intToBits W (decodeIntMat n n x).det := by
          rw [← zmodToBits_bitsToZMod (fun k => (emitNegMod b1 lowBits).1.evalWire x
            ((emitNegMod b1 lowBits).2 k)), hz]; rfl
        exact congrFun hbits j
  exact ⟨mkCirc, 100, 2, 25, fun n => (hspec n).1, fun n => (hspec n).2.1, fun n x => (hspec n).2.2 x⟩

private theorem charpoly_L_le_detOutBits (n : Nat) :
    (n + 1) * charpolyOutBits n ≤ detOutBits (charpolyOutBits n + n + 3) := by
  dsimp only [detOutBits, charpolyOutBits]
  have h1 : n + 1 ≤ 2 * n * n + n + 4 + n + 3 := by omega
  have h2 : 2 * n * n + n + 4 ≤ 2 * n * n + n + 4 + n + 3 := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : 2 * (2 * n * n + n + 4 + n + 3) * (2 * n * n + n + 4 + n + 3) =
      2 * ((2 * n * n + n + 4 + n + 3) * (2 * n * n + n + 4 + n + 3)) := by ring
  omega

private theorem charpoly_S_lt {M : Nat} (hM : 4 ≤ M) :
    ∀ m, (∑ k ∈ Finset.range m, 2 ^ (M - 1) * 2 ^ (k * M)) < 2 ^ (m * M)
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, show (m + 1) * M = m * M + M by ring, Nat.pow_add]
      have ih := charpoly_S_lt hM m
      have h2 : 2 ^ (M - 1) + 1 ≤ 2 ^ M := Nat.pow_lt_pow_right (by decide) (by omega)
      have : (2 ^ (M - 1) + 1) * 2 ^ (m * M) ≤ 2 ^ M * 2 ^ (m * M) := Nat.mul_le_mul_right _ h2
      have : 2 ^ (m * M) * 2 ^ M = 2 ^ M * 2 ^ (m * M) := Nat.mul_comm _ _
      linarith

private theorem charpoly_S_testBit {M : Nat} (hM : 4 ≤ M) :
    ∀ (m q b : Nat), q < m → b < M →
      (∑ k ∈ Finset.range m, 2 ^ (M - 1) * 2 ^ (k * M)).testBit (q * M + b) = decide (b = M - 1)
  | 0, _, _, hq, _ => by omega
  | m + 1, q, b, hq, hb => by
      rw [Finset.sum_range_succ]
      by_cases hqm : q < m
      · rw [testBit_add_mul_two_pow_lt _ _ _ _ (by nlinarith), charpoly_S_testBit hM m q b hqm hb]
      · have hqeq : q = m := by omega
        rw [hqeq, testBit_add_mul_two_pow_ge _ _ _ _ (charpoly_S_lt hM m), Nat.testBit_two_pow]
        by_cases hbm : b = M - 1 <;> simp [hbm, Ne.symm]

private def charpolySignExt (n : Nat) (r c : Fin n)
    (k : Fin (charpolyOutBits n + n + 3)) : WireRef (n * n * n) :=
  let base := (r.val * n + c.val) * n
  have h1 : r.val * n + c.val < n * n := by have := r.isLt; have := c.isLt; nlinarith
  have h2 : (r.val * n + c.val + 1) * n ≤ n * n * n := Nat.mul_le_mul_right n h1
  if hk : k.val < n then .inp ⟨base + k.val, by dsimp only [base]; nlinarith⟩
  else .inp ⟨base + (n - 1), by have hr := r.isLt; have : n - 1 < n := by omega
                                dsimp only [base]; nlinarith⟩

private def charpolyRedArgs (n : Nat) (wF wT : WireRef (n * n * n))
    (negA : Fin n → Fin n → Fin (charpolyOutBits n + n + 3) → WireRef (n * n * n))
    (diagA : Fin n → Fin (charpolyOutBits n + n + 3) → WireRef (n * n * n))
    (idx : Fin ((charpolyOutBits n + n + 3) * (charpolyOutBits n + n + 3) * (charpolyOutBits n + n + 3))) :
    WireRef (n * n * n) :=
  let N := charpolyOutBits n + n + 3
  have hN : 0 < N := by dsimp only [N, charpolyOutBits]; omega
  let cell := idx.val / N; let row := cell / N; let col := cell % N
  let bit : Fin N := ⟨idx.val % N, Nat.mod_lt _ hN⟩
  if hr : row < n then
    if hc : col < n then
      if row = col then diagA ⟨row, hr⟩ bit else negA ⟨row, hr⟩ ⟨col, hc⟩ bit
    else wF
  else if row = col then (if bit.val = 0 then wT else wF) else wF

private def charpolyStage3 (n : Nat) :
    NCBuilder intDetProblem (n * n * n) × WireRef (n * n * n) × WireRef (n * n * n) ×
    (Fin n → Fin n → Fin (charpolyOutBits n + n + 3) → WireRef (n * n * n)) ×
    (Fin n → Fin (charpolyOutBits n + n + 3) → WireRef (n * n * n)) :=
  let r0 := (NCBuilder.empty intDetProblem (n * n * n)).emitConst false
  let r1 := r0.1.emitConst true
  let r2 := emitFinMap r1.1 fun r br => emitFinMap br fun c bc => emitNegMod bc (charpolySignExt n r c)
  let shiftW : Fin (charpolyOutBits n + n + 3) → WireRef (n * n * n) :=
    fun k => if k.val = charpolyOutBits n then r1.2 else r0.2
  let r3 := emitFinMap r2.1 fun r br => let p := emitAddMod br (r2.2 r r) shiftW; (p.1, p.2.1)
  (r3.1, r0.2, r1.2, r2.2, r3.2)

private theorem charpolyStage3_spec {n : Nat} (hn : n ≠ 0) :
    let M := charpolyOutBits n; let N := M + n + 3
    let st := charpolyStage3 n; let b3 := st.1; let wF := st.2.1; let wT := st.2.2.1
    let negA := st.2.2.2.1; let diagA := st.2.2.2.2
    let D3 := 4 * Nat.log2 N + 19
    let S3 := 2 + n * (n * (3 + N * (13 + 3 * (Nat.log2 N + 1)))) + n * (1 + N * (12 + 3 * (Nat.log2 N + 1)))
    BuildBounds (NCBuilder.empty intDetProblem (n * n * n)) b3 S3 D3 ∧
    b3.WireOk D3 wF ∧ b3.WireOk D3 wT ∧ (∀ x, b3.evalWire x wF = false) ∧ (∀ x, b3.evalWire x wT = true) ∧
    (∀ idx, b3.WireOk D3 (charpolyRedArgs n wF wT negA diagA idx)) ∧
    ∀ x, decodeIntMat N N (fun i => b3.evalWire x (charpolyRedArgs n wF wT negA diagA i)) =
      padDiagOne N ((2 ^ M : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - decodeIntMat n n x) := by
  dsimp only [charpolyStage3]
  set M := charpolyOutBits n; set N := M + n + 3
  have hMpos : 4 ≤ M := by dsimp only [M, charpolyOutBits]; omega
  have hNge4 : 4 ≤ N := by dsimp only [N]; omega
  have h0 := (NCBuilder.empty intDetProblem (n * n * n)).emitConst_spec false 0
  set b0 := ((NCBuilder.empty intDetProblem (n * n * n)).emitConst false).1
  set wF := ((NCBuilder.empty intDetProblem (n * n * n)).emitConst false).2
  have h1 := b0.emitConst_spec true 0
  set b1 := (b0.emitConst true).1; set wT := (b0.emitConst true).2
  set D2 := 0 + 2 * Nat.log2 N + 10; set S_neg := 3 + N * (13 + 3 * (Nat.log2 N + 1))
  have h2 := emitFinMap_spec b1 (fun r br => emitFinMap br fun c bc => emitNegMod bc (charpolySignExt n r c))
    (fun b' r row => ∀ c, (∀ k, b'.WireOk D2 (row c k)) ∧
      ∀ x, bitsToInt (fun k => b'.evalWire x (row c k)) = -(decodeIntMat n n x r c))
    (fun hp r row h c => ⟨fun k => ((h c).1 k).mono hp (le_refl _), fun x => by
      rw [show (fun k => _) = (fun k => _) from funext fun k => NCBuilder.evalWire_of_isPrefix hp x ((h c).1 k).1]
      exact (h c).2 x⟩)
    (n * S_neg) D2 (fun r br _ => by
      have hc := emitFinMap_spec br (fun c bc => emitNegMod bc (charpolySignExt n r c))
        (fun b' c w => (∀ k, b'.WireOk D2 (w k)) ∧
          ∀ x, bitsToInt (fun k => b'.evalWire x (w k)) = -(decodeIntMat n n x r c))
        (fun hp c w h => ⟨fun k => (h.1 k).mono hp (le_refl _), fun x => by
          rw [show (fun k => _) = (fun k => _) from funext fun k => NCBuilder.evalWire_of_isPrefix hp x (h.1 k).1]
          exact h.2 x⟩)
        S_neg D2 (fun c bc _ => by
          have hne := emitNegMod_spec bc (charpolySignExt n r c) (fun k => by
            dsimp only [charpolySignExt]; split_ifs <;> exact bc.wireOk_inp 0 _)
          refine ⟨hne.1, hne.2.1, fun x => ?_⟩
          have hse : (fun k : Fin N => bc.evalWire x (charpolySignExt n r c k)) =
              signExtBool N (fun k : Fin n => x ⟨(r.val * n + c.val) * n + k.val, flat3_lt r c k⟩) := by
            funext k; dsimp only [charpolySignExt, signExtBool]; simp only [hn, ↓reduceDIte]; split_ifs <;> rfl
          have hval : bitsToInt (fun k => bc.evalWire x (charpolySignExt n r c k)) = decodeIntMat n n x r c := by
            rw [hse, bitsToInt_signExtBool (by omega) (by dsimp only [N, M, charpolyOutBits]; omega)]; rfl
          have hz : bitsToZMod (fun k => (emitNegMod bc (charpolySignExt n r c)).1.evalWire x
              ((emitNegMod bc (charpolySignExt n r c)).2 k)) =
              ((-(decodeIntMat n n x r c) : ℤ) : ZMod (2 ^ N)) := by
            rw [hne.2.2 x, ← intCast_bitsToInt, hval, Int.cast_neg]
          have htb : -(2 ^ (n - 1) : ℤ) ≤ decodeIntMat n n x r c ∧ decodeIntMat n n x r c < (2 ^ (n - 1) : ℤ) :=
            bitsToInt_tight_bounds (by omega : 1 ≤ n)
              (fun k : Fin n => x ⟨(r.val * n + c.val) * n + k.val, flat3_lt r c k⟩)
          have hpowLt : (2 ^ (n - 1) : ℤ) < (2 ^ (N - 1) : ℤ) := by
            exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : n - 1 < N - 1)
          exact bitsToInt_of_zmod (by omega) (by linarith) (by linarith) hz)
      exact ⟨hc.1, hc.2⟩)
  set b2 := (emitFinMap b1 fun r br => emitFinMap br fun c bc => emitNegMod bc (charpolySignExt n r c)).1
  set negA := (emitFinMap b1 fun r br => emitFinMap br fun c bc => emitNegMod bc (charpolySignExt n r c)).2
  let shiftW : Fin N → WireRef (n * n * n) := fun k => if k.val = M then wT else wF
  set D3 := D2 + 2 * Nat.log2 N + 9; set S_addN := 1 + N * (12 + 3 * (Nat.log2 N + 1))
  have hshiftBits : ∀ (b' : NCBuilder intDetProblem (n * n * n)) (hp : b2.IsPrefix b') (x : Fin (n * n * n) → Bool),
      bitsToZMod (fun k : Fin N => b'.evalWire x (shiftW k)) = ((2 ^ M : ℤ) : ZMod (2 ^ N)) := by
    intro b' hp x
    have heq : (fun k : Fin N => b'.evalWire x (shiftW k)) = natToBits N (2 ^ M) := by
      funext k; dsimp only [shiftW, natToBits]; rw [Nat.testBit_two_pow]
      by_cases hk : k.val = M
      · simp only [hk, ↓reduceIte, decide_true]
        rw [NCBuilder.evalWire_of_isPrefix (h2.1.pref.trans hp) x h1.2.1.1, h1.2.2 x]
      · simp only [hk, ↓reduceIte, decide_eq_false (Ne.symm hk)]
        rw [NCBuilder.evalWire_of_isPrefix ((h1.1.pref.trans h2.1.pref).trans hp) x h0.2.1.1, h0.2.2 x]
    rw [heq]; dsimp only [bitsToZMod]
    rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : M < N))]
    push_cast; rfl
  have h3 := emitFinMap_spec b2 (fun r br => let p := emitAddMod br (negA r r) shiftW; (p.1, p.2.1))
    (fun b' r w => (∀ k, b'.WireOk D3 (w k)) ∧
      ∀ x, bitsToInt (fun k => b'.evalWire x (w k)) = (2 ^ M : ℤ) - decodeIntMat n n x r r)
    (fun hp r w h => ⟨fun k => (h.1 k).mono hp (le_refl _), fun x => by
      rw [show (fun k => _) = (fun k => _) from funext fun k => NCBuilder.evalWire_of_isPrefix hp x (h.1 k).1]
      exact h.2 x⟩)
    S_addN D3 (fun r br hp => by
      have ha := emitAddMod_spec br (negA r r) shiftW (fun k => ((h2.2 r r).1 k).mono hp (le_refl _))
        (fun k => by dsimp only [shiftW]; split_ifs
                     · exact h1.2.1.mono (h2.1.pref.trans hp) (by omega)
                     · exact h0.2.1.mono ((h1.1.pref.trans h2.1.pref).trans hp) (by omega))
      refine ⟨ha.1, ha.2.1, fun x => ?_⟩
      have hz := ha.2.2.2.2 x
      have hnegZ : bitsToZMod (fun k => br.evalWire x (negA r r k)) =
          ((-(decodeIntMat n n x r r) : ℤ) : ZMod (2 ^ N)) := by
        rw [show (fun k => br.evalWire x (negA r r k)) = fun k => b2.evalWire x (negA r r k) from
            funext fun k => NCBuilder.evalWire_of_isPrefix hp x ((h2.2 r r).1 k).1,
          ← intCast_bitsToInt, (h2.2 r r).2 x]
      rw [hnegZ, hshiftBits br hp x] at hz
      have hz' : bitsToZMod (fun k => (emitAddMod br (negA r r) shiftW).1.evalWire x
          ((emitAddMod br (negA r r) shiftW).2.1 k)) =
          (((2 ^ M : ℤ) - decodeIntMat n n x r r : ℤ) : ZMod (2 ^ N)) := by rw [hz]; push_cast; ring
      have hA := decodeIntMat_abs_le (W := n) x r r; rw [abs_le] at hA
      have hpow1 : (2 ^ n : ℤ) < (2 ^ M : ℤ) := by
        exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp only [M, charpolyOutBits]; omega)
      have h2M : (2 * (2 ^ M : ℤ)) ≤ (2 ^ (N - 1) : ℤ) := by
        have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : M + 1 ≤ N - 1)
        rw [Nat.pow_succ] at hle; exact_mod_cast (by linarith : 2 * 2 ^ M ≤ 2 ^ (N - 1))
      exact bitsToInt_of_zmod (by omega) (by linarith) (by linarith) hz')
  set b3 := (emitFinMap b2 fun r br => let p := emitAddMod br (negA r r) shiftW; (p.1, p.2.1)).1
  set diagA := (emitFinMap b2 fun r br => let p := emitAddMod br (negA r r) shiftW; (p.1, p.2.1)).2
  have hD3eq : D3 = 4 * Nat.log2 N + 19 := by dsimp only [D3, D2]; omega
  have htot := ((h0.1.trans h1.1).trans h2.1).trans h3.1
  have hwF : b3.WireOk (4 * Nat.log2 N + 19) wF :=
    h0.2.1.mono ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) (by omega)
  have hwT : b3.WireOk (4 * Nat.log2 N + 19) wT :=
    h1.2.1.mono (h2.1.pref.trans h3.1.pref) (by omega)
  have heF : ∀ x, b3.evalWire x wF = false := fun x => by
    rw [NCBuilder.evalWire_of_isPrefix ((h1.1.pref.trans h2.1.pref).trans h3.1.pref) x h0.2.1.1, h0.2.2 x]
  have heT : ∀ x, b3.evalWire x wT = true := fun x => by
    rw [NCBuilder.evalWire_of_isPrefix (h2.1.pref.trans h3.1.pref) x h1.2.1.1, h1.2.2 x]
  refine ⟨htot.mono (by dsimp only [S_neg, S_addN, N, M]; omega) (by dsimp only [D3, D2, N, M]; omega),
    hwF, hwT, heF, heT, fun idx => ?_, fun x => ?_⟩
  · dsimp only [charpolyRedArgs]; split_ifs
    · exact ((h3.2 _).1 _).mono (NCBuilder.IsPrefix.refl _) (by dsimp only [D3, D2, N, M]; omega)
    · exact ((h2.2 _ _).1 _).mono h3.1.pref (by dsimp only [D2, N, M]; omega)
    · exact hwF
    · exact hwT
    · exact hwF
    · exact hwF
  · ext row col; dsimp only [decodeIntMat, padDiagOne, Matrix.of_apply]
    have hbits : ∀ bit : Fin N, b3.evalWire x (charpolyRedArgs n wF wT negA diagA
        ⟨(row.val * N + col.val) * N + bit.val, flat3_lt row col bit⟩) =
      if hr : row.val < n then
        if hc : col.val < n then
          if row.val = col.val then b3.evalWire x (diagA ⟨row.val, hr⟩ bit)
          else b2.evalWire x (negA ⟨row.val, hr⟩ ⟨col.val, hc⟩ bit)
        else false
      else if row.val = col.val then decide (bit.val = 0) else false := by
      intro bit; dsimp only [charpolyRedArgs]
      obtain ⟨hd1, hm1, hd2, hm2⟩ := flat3_div_mod row col bit
      have hdivR : ((row.val * N + col.val) * N + bit.val) / N / N = row.val := by rw [hd1, hd2]
      have hdivC : ((row.val * N + col.val) * N + bit.val) / N % N = col.val := by rw [hd1, hm2]
      have hbitF : (⟨((row.val * N + col.val) * N + bit.val) % N,
          Nat.mod_lt _ (by dsimp only [N, M, charpolyOutBits]; omega)⟩ : Fin N) = bit := Fin.ext hm1
      change b3.evalWire x (if hr : ((row.val * N + col.val) * N + bit.val) / N / N < n then
        if hc : ((row.val * N + col.val) * N + bit.val) / N % N < n then
          if ((row.val * N + col.val) * N + bit.val) / N / N = ((row.val * N + col.val) * N + bit.val) / N % N then
            diagA ⟨_, hr⟩ ⟨((row.val * N + col.val) * N + bit.val) % N, _⟩
          else negA ⟨_, hr⟩ ⟨_, hc⟩ ⟨((row.val * N + col.val) * N + bit.val) % N, _⟩
        else wF
      else if ((row.val * N + col.val) * N + bit.val) / N / N = ((row.val * N + col.val) * N + bit.val) / N % N then
        (if ((row.val * N + col.val) * N + bit.val) % N = 0 then wT else wF)
      else wF) = _
      simp only [hdivR, hdivC, hbitF]
      by_cases hr : row.val < n
      · simp only [hr, ↓reduceDIte]
        by_cases hc : col.val < n
        · simp only [hc, ↓reduceDIte]
          by_cases hrc : row.val = col.val
          · simp only [hrc, ↓reduceIte]
          · simp only [hrc, ↓reduceIte]
            exact NCBuilder.evalWire_of_isPrefix h3.1.pref x ((h2.2 _ _).1 bit).1
        · simp only [hc, ↓reduceDIte, heF x]
      · simp only [hr, ↓reduceDIte]
        rw [hm1]
        by_cases hrc : row.val = col.val
        · simp only [hrc, ↓reduceIte]
          by_cases hb0 : bit.val = 0
          · simp only [hb0, ↓reduceIte, decide_true]; exact heT x
          · simp only [hb0, ↓reduceIte, decide_false]; exact heF x
        · simp only [hrc, ↓reduceIte]; exact heF x
    rw [show (fun t : Fin N => b3.evalWire x (charpolyRedArgs n wF wT negA diagA
        ⟨(row.val * N + col.val) * N + t.val, flat3_lt row col t⟩)) = _ from funext hbits]
    by_cases hr : row.val < n
    · simp only [hr, ↓reduceDIte]
      by_cases hc : col.val < n
      · simp only [hc, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hrc : row.val = col.val
        · simp only [hrc, ↓reduceIte, mul_one]; exact (h3.2 ⟨col.val, hc⟩).2 x
        · have hfne : (⟨row.val, hr⟩ : Fin n) ≠ ⟨col.val, hc⟩ := fun h => hrc (Fin.mk.inj h)
          simp only [hrc, ↓reduceIte, hfne, mul_zero, zero_sub]; exact (h2.2 ⟨row.val, hr⟩ ⟨col.val, hc⟩).2 x
      · simp only [hc, ↓reduceDIte]; exact bitsToInt_zero N
    · simp only [hr, ↓reduceDIte]
      by_cases hrc : row.val = col.val
      · have hfeq : row = col := Fin.ext hrc
        simp only [hfeq, ↓reduceIte]; exact bitsToInt_one (by omega : 2 ≤ N)
      · have hfne : row ≠ col := fun h => hrc (congrArg Fin.val h)
        simp only [hrc, hfne, ↓reduceIte]; exact bitsToInt_zero N

private def charpolyRedCirc (n : Nat) :
    NCOracleCircuit intDetProblem (n * n * n) ((n + 1) * charpolyOutBits n) :=
  if n = 0 then
    let r0 := (NCBuilder.empty intDetProblem (n * n * n)).emitConst false
    let r1 := r0.1.emitConst true
    r1.1.toCircuit fun idx => if idx.val = 0 then r1.2 else r0.2
  else
    let M := charpolyOutBits n; let L := (n + 1) * M; let N := M + n + 3
    let st := charpolyStage3 n
    let r4 := st.1.emitOracle N (charpolyRedArgs n st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
    let detLow : Fin L → WireRef (n * n * n) :=
      fun idx => r4.2 ⟨idx.val, lt_of_lt_of_le idx.isLt (charpoly_L_le_detOutBits n)⟩
    let Sbits : Fin L → WireRef (n * n * n) := fun idx => if idx.val % M = M - 1 then st.2.2.1 else st.2.1
    let r5 := emitAddMod r4.1 detLow Sbits
    let r6 := emitFinMap r5.1 fun idx bi =>
      if idx.val % M = M - 1 then bi.emitNot (r5.2.1 idx) else (bi, r5.2.1 idx)
    r6.1.toCircuit r6.2

/-- **`CHARPOLY ≤_{NC¹} INT_DET` (`charpoly_nc1Reduces_intDet`):**
Evaluates `det(2^M • I - A)` at `M = charpolyOutBits n` via ONE `INT_DET` oracle call of size
`N = M + n + 3` (`padDiagOne N (2^M • I - A)`), adds the fixed offset `S = ∑_{k=0}^n 2^(M-1+k*M)`
via ONE `emitAddMod` of width `L = (n + 1) * M`, and flips each slice's sign bit to recover all
`n + 1` characteristic polynomial coefficients by `charpoly_kronecker_recovery`. -/
theorem charpoly_nc1Reduces_intDet : NC1Reduces charpolyProblem intDetProblem := by
  obtain ⟨B, _, hB⟩ := oracleGateDepth_poly_le 100 3
  have hspec : ∀ n, (charpolyRedCirc n).size ≤ 4000 * (n * n * n + 2) ^ 4 ∧
      (charpolyRedCirc n).depth ≤ (30 * B + 120) * oracleGateDepth (n * n * n) ∧
      ∀ x, (charpolyRedCirc n).eval x = charpolyProblem.eval n x := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have h0 := (NCBuilder.empty intDetProblem 0).emitConst_spec false 0
      set b0 := ((NCBuilder.empty intDetProblem 0).emitConst false).1
      have h1 := b0.emitConst_spec true 0; have htot := h0.1.trans h1.1
      refine ⟨by
          have hs : (charpolyRedCirc 0).size ≤ 2 := by
            dsimp only [charpolyRedCirc]; simp only [↓reduceIte]
            simpa [b0, NCOracleCircuit.size, NCBuilder.toCircuit, NCBuilder.size, NCBuilder.empty,
              gatesSize] using htot.size_le
          omega,
        by
          have hd : (charpolyRedCirc 0).depth ≤ 0 := by
            dsimp only [charpolyRedCirc]; simp only [↓reduceIte]
            simpa [b0, NCOracleCircuit.depth, NCBuilder.toCircuit, NCBuilder.depth, NCBuilder.empty,
              gateDepths, listMax] using htot.depth_le
          omega,
        fun x => funext fun idx => by
          dsimp only [charpolyRedCirc, charpolyProblem, NCOracleCircuit.eval, NCBuilder.toCircuit]
          simp only [↓reduceIte]
          change (b0.emitConst true).1.evalWire x (if idx.val = 0 then (b0.emitConst true).2
            else ((NCBuilder.empty intDetProblem 0).emitConst false).2) = _
          have hcp0 : (decodeIntMat 0 0 x).charpoly = 1 := by rw [Matrix.charpoly, Matrix.det_fin_zero]
          have hlt4 : idx.val < 4 := by simpa [charpolyOutBits] using idx.isLt
          have hdiv : idx.val / charpolyOutBits 0 = 0 := Nat.div_eq_of_lt (by simpa [charpolyOutBits] using hlt4)
          have hmod : idx.val % charpolyOutBits 0 = idx.val := Nat.mod_eq_of_lt (by simpa [charpolyOutBits] using hlt4)
          rw [hdiv, hcp0, Polynomial.coeff_one_zero]
          have h4b : ∀ k : Fin 4, intToBits 4 1 k = decide (k.val = 0) := by decide
          have hfin : (⟨idx.val % charpolyOutBits 0, Nat.mod_lt _ (by decide)⟩ : Fin (charpolyOutBits 0)) =
              ⟨idx.val, hlt4⟩ := Fin.ext hmod
          rw [hfin]
          split_ifs with h0i
          · rw [h1.2.2 x]; simp [charpolyOutBits, h4b, h0i]
          · rw [NCBuilder.evalWire_of_isPrefix h1.1.pref x h0.2.1.1, h0.2.2 x]; simp [charpolyOutBits, h4b, h0i]⟩
    · set M := charpolyOutBits n; set L := (n + 1) * M; set N := M + n + 3
      have hMpos : 4 ≤ M := by dsimp only [M, charpolyOutBits]; omega
      have hNge4 : 4 ≤ N := by dsimp only [N]; omega
      have hLle := charpoly_L_le_detOutBits n
      have hst := charpolyStage3_spec hn
      set st := charpolyStage3 n; set b3 := st.1; set wF := st.2.1; set wT := st.2.2.1
      set negA := st.2.2.2.1; set diagA := st.2.2.2.2
      set D3 := 4 * Nat.log2 N + 19
      set S_neg := 3 + N * (13 + 3 * (Nat.log2 N + 1)); set S_addN := 1 + N * (12 + 3 * (Nat.log2 N + 1))
      let args := charpolyRedArgs n wF wT negA diagA
      have hor := emitOracle_bounds b3 N (D := D3) args hst.2.2.2.2.2.1
      set b4 := (b3.emitOracle N args).1; set detOut := (b3.emitOracle N args).2
      set D4 := D3 + oracleGateDepth (N * N * N)
      let detLow : Fin L → WireRef (n * n * n) := fun idx => detOut ⟨idx.val, lt_of_lt_of_le idx.isLt hLle⟩
      let Sbits : Fin L → WireRef (n * n * n) := fun idx => if idx.val % M = M - 1 then wT else wF
      have h5 := emitAddMod_spec b4 detLow Sbits (D := D4) (fun idx => hor.2.1 ⟨idx.val, lt_of_lt_of_le idx.isLt hLle⟩)
        (fun idx => by dsimp only [Sbits]; split_ifs
                       · exact hst.2.2.1.mono hor.1.pref (by dsimp only [D4, D3, N, M]; omega)
                       · exact hst.2.1.mono hor.1.pref (by dsimp only [D4, D3, N, M]; omega))
      set b5 := (emitAddMod b4 detLow Sbits).1; set sumOut := (emitAddMod b4 detLow Sbits).2.1
      set D5 := D4 + 2 * Nat.log2 L + 9; set S_addL := 1 + L * (12 + 3 * (Nat.log2 L + 1))
      have h6 := emitFinMap_spec b5
        (fun idx bi => if idx.val % M = M - 1 then bi.emitNot (sumOut idx) else (bi, sumOut idx))
        (fun b' idx w => b'.WireOk (D5 + 1) w ∧
          ∀ x, b'.evalWire x w =
            if idx.val % M = M - 1 then !(b5.evalWire x (sumOut idx)) else b5.evalWire x (sumOut idx))
        (fun hp idx w h => ⟨h.1.mono hp (le_refl _), fun x => by
          rw [NCBuilder.evalWire_of_isPrefix hp x h.1.1]; exact h.2 x⟩)
        1 (D5 + 1) (fun idx bi hp => by
          by_cases htop : idx.val % M = M - 1
          · simp only [htop, ↓reduceIte]
            have hn' := bi.emitNot_spec ((h5.2.1 idx).mono hp (le_refl _))
            refine ⟨hn'.1, hn'.2.1, fun x => ?_⟩
            rw [hn'.2.2 x, NCBuilder.evalWire_of_isPrefix hp x (h5.2.1 idx).1]
          · simp only [htop, ↓reduceIte]
            exact ⟨BuildBounds.refl bi 1 (D5 + 1), (h5.2.1 idx).mono hp (by omega),
              fun x => NCBuilder.evalWire_of_isPrefix hp x (h5.2.1 idx).1⟩)
      have htot := ((toOracleBounds hst.1).trans hor.1).trans ((toOracleBounds h5.1).trans (toOracleBounds h6.1))
      have hcircEq : charpolyRedCirc n =
          (emitFinMap b5 fun idx bi =>
            if idx.val % M = M - 1 then bi.emitNot (sumOut idx) else (bi, sumOut idx)).1.toCircuit
            (emitFinMap b5 fun idx bi =>
              if idx.val % M = M - 1 then bi.emitNot (sumOut idx) else (bi, sumOut idx)).2 := by
        dsimp only [charpolyRedCirc]; simp only [hn, ↓reduceIte]; rfl
      set B_in := n * n * n + 2
      have hNle4 : N ≤ 4 * B_in := by
        dsimp only [N, M, charpolyOutBits, B_in]
        have h1 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : n ≤ n * n := Nat.le_mul_self n
        rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hge2
        · omega
        · have : 2 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hge2
          have : 2 * n * n = 2 * (n * n) := by ring
          have : n * (n * n) = n * n * n := by ring
          omega
      have hMle4 : M ≤ 4 * B_in := by dsimp only [N] at hNle4; omega
      have hLleB : L ≤ 8 * B_in ^ 2 := by
        have h1' : n + 1 ≤ 2 * B_in := by
          have : n ≤ n * n := Nat.le_mul_self n
          have : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
          dsimp only [B_in]; omega
        calc L = (n + 1) * M := rfl
          _ ≤ (2 * B_in) * (4 * B_in) := Nat.mul_le_mul h1' hMle4
          _ = 8 * B_in ^ 2 := by ring
      have hNsq : N * N ≤ 16 * B_in ^ 2 := by
        calc N * N ≤ (4 * B_in) * (4 * B_in) := Nat.mul_le_mul hNle4 hNle4
          _ = 16 * B_in ^ 2 := by ring
      have hNcube : N * N * N ≤ 64 * B_in ^ 3 := by
        calc N * N * N ≤ (16 * B_in ^ 2) * (4 * B_in) := Nat.mul_le_mul hNsq hNle4
          _ = 64 * B_in ^ 3 := by ring
      refine ⟨?_, ?_, fun x => ?_⟩
      · have hs : (charpolyRedCirc n).size ≤ (2 + n * (n * S_neg) + n * S_addN) + (N * N * N + 1) +
            (S_addL + L * 1) := by
          rw [hcircEq]; have hs0 := htot.size_le
          have h0s : (NCBuilder.empty intDetProblem (n * n * n)).size = 0 := by
            simp [NCBuilder.empty, NCBuilder.size, gatesSize]
          rw [h0s, Nat.zero_add] at hs0; exact hs0
        have hlogN : Nat.log2 N ≤ N := Nat.log2_le_self N; have hlogL : Nat.log2 L ≤ L := Nat.log2_le_self L
        have hSneg : S_neg ≤ 20 * N * N := by
          dsimp only [S_neg]
          have := Nat.mul_le_mul_left N (show 13 + 3 * (Nat.log2 N + 1) ≤ 13 + 3 * (N + 1) by omega); nlinarith
        have hSaddN : S_addN ≤ 20 * N * N := by
          dsimp only [S_addN]
          have := Nat.mul_le_mul_left N (show 12 + 3 * (Nat.log2 N + 1) ≤ 12 + 3 * (N + 1) by omega); nlinarith
        have hSaddL : S_addL ≤ 20 * (L * L) := by
          dsimp only [S_addL]; have hL1 : 1 ≤ L := by dsimp only [L]; nlinarith
          have := Nat.mul_le_mul_left L (show 12 + 3 * (Nat.log2 L + 1) ≤ 12 + 3 * (L + 1) by omega); nlinarith
        have hLsq : L * L ≤ 64 * B_in ^ 4 := by
          calc L * L ≤ (8 * B_in ^ 2) * (8 * B_in ^ 2) := Nat.mul_le_mul hLleB hLleB
            _ = 64 * B_in ^ 4 := by ring
        have hSaddL' : S_addL ≤ 1280 * B_in ^ 4 := by linarith
        have hnX : n ≤ B_in := by
          have : n ≤ n * n := Nat.le_mul_self n; have : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
          dsimp only [B_in]; omega
        have hnn : n * n ≤ B_in ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnX hnX
        have h1' : n * (n * S_neg) ≤ 320 * B_in ^ 4 := by
          have hA : S_neg ≤ 320 * B_in ^ 2 := by linarith
          calc n * (n * S_neg) = (n * n) * S_neg := by ring
            _ ≤ B_in ^ 2 * (320 * B_in ^ 2) := Nat.mul_le_mul hnn hA
            _ = 320 * B_in ^ 4 := by ring
        have h2' : n * S_addN ≤ 320 * B_in ^ 3 := by
          have hA : S_addN ≤ 320 * B_in ^ 2 := by linarith
          calc n * S_addN ≤ B_in * (320 * B_in ^ 2) := Nat.mul_le_mul hnX hA
            _ = 320 * B_in ^ 3 := by ring
        have hX1 : 1 ≤ B_in ^ 4 := Nat.one_le_pow 4 B_in (by dsimp only [B_in]; omega)
        have hX2 : B_in ^ 2 ≤ B_in ^ 4 := Nat.pow_le_pow_right (by dsimp only [B_in]; omega) (by decide)
        have hX3 : B_in ^ 3 ≤ B_in ^ 4 := Nat.pow_le_pow_right (by dsimp only [B_in]; omega) (by decide)
        omega
      · have hd : (charpolyRedCirc n).depth ≤ D5 + 1 := by
          rw [hcircEq]; have hd0 := htot.depth_le
          have h0d : (NCBuilder.empty intDetProblem (n * n * n)).depth = 0 := by
            simp [NCBuilder.empty, NCBuilder.depth, gateDepths, listMax]
          rw [h0d] at hd0; change (emitFinMap b5 _).1.depth ≤ D5 + 1
          dsimp only [intDetProblem, D5, D4, D3, N, M] at hd0 ⊢; omega
        have hNcube100 : N * N * N ≤ 100 * B_in ^ 3 := le_trans hNcube (Nat.mul_le_mul_right _ (by decide))
        have hlogN3 := le_trans (oracleGateDepth_mono hNcube100) (hB (n * n * n))
        have hNleCube : N ≤ N * N * N + 1 := by
          have := Nat.le_mul_self N; have := Nat.le_mul_of_pos_right (N * N) (by omega : 0 < N); omega
        have hlogN : Nat.log2 N ≤ oracleGateDepth (N * N * N) :=
          le_trans (nat_log2_mono hNleCube) (Nat.le_succ _)
        have hLleCube : L ≤ N * N * N + 1 := by
          have h1a : n + 1 ≤ N := by dsimp only [N]; omega
          have h1b : M ≤ N := by dsimp only [N]; omega
          have h1 : L ≤ N * N := Nat.mul_le_mul h1a h1b
          have := Nat.le_mul_of_pos_right (N * N) (by omega : 0 < N); omega
        have hlogL : Nat.log2 L ≤ oracleGateDepth (N * N * N) :=
          le_trans (nat_log2_mono hLleCube) (Nat.le_succ _)
        have hposD := oracleGateDepth_pos (n * n * n)
        dsimp only [D5, D4, D3] at hd
        have h1 : 4 * Nat.log2 N + 19 + oracleGateDepth (N * N * N) + 2 * Nat.log2 L + 9 + 1 ≤
            7 * oracleGateDepth (N * N * N) + 29 := by omega
        have h2 : 7 * oracleGateDepth (N * N * N) ≤ 7 * (B * oracleGateDepth (n * n * n)) :=
          Nat.mul_le_mul_left 7 hlogN3
        have h3 : (30 * B + 120) * oracleGateDepth (n * n * n) =
            30 * (B * oracleGateDepth (n * n * n)) + 120 * oracleGateDepth (n * n * n) := by ring
        omega
      · funext idx
        have hdetEq : (decodeIntMat N N (fun i => b3.evalWire x (args i))).det =
            ((2 ^ M : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - decodeIntMat n n x).det := by
          rw [hst.2.2.2.2.2.2 x, padDiagOne_det (by omega)]
        set P : ℤ := ((2 ^ M : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - decodeIntMat n n x).det
        set S : Nat := ∑ k ∈ Finset.range (n + 1), 2 ^ (M - 1) * 2 ^ (k * M)
        have hkr := charpoly_kronecker_recovery (decodeIntMat n n x) (decodeIntMat_abs_le (W := n) x)
        have hdetLowZ : bitsToZMod (fun k : Fin L => b4.evalWire x (detLow k)) = (P : ZMod (2 ^ L)) := by
          have heq : (fun k : Fin L => b4.evalWire x (detLow k)) = intToBits L P := by
            funext k; dsimp only [detLow]; rw [hor.2.2 x]
            have hdev : intDetProblem.eval N (fun i => b3.evalWire x (args i))
                  ⟨k.val, lt_of_lt_of_le k.isLt hLle⟩ =
                intToBits (detOutBits N) (decodeIntMat N N (fun i => b3.evalWire x (args i))).det
                  ⟨k.val, lt_of_lt_of_le k.isLt hLle⟩ := rfl
            rw [hdev, hdetEq]; exact intToBits_truncate hLle P k
          rw [heq]; exact bitsToZMod_zmodToBits _
        have hSbitsZ : bitsToZMod (fun k : Fin L => b4.evalWire x (Sbits k)) = (S : ZMod (2 ^ L)) := by
          have heq : (fun k : Fin L => b4.evalWire x (Sbits k)) = natToBits L S := by
            funext k; dsimp only [Sbits, natToBits]
            have hq : k.val / M < n + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr k.isLt
            have hb : k.val % M < M := Nat.mod_lt _ (by omega)
            have hkEq : k.val = (k.val / M) * M + k.val % M := by
              have := Nat.div_add_mod k.val M; rw [Nat.mul_comm] at this; exact this.symm
            conv_rhs => rw [hkEq, charpoly_S_testBit hMpos (n + 1) (k.val / M) (k.val % M) hq hb]
            by_cases htop : k.val % M = M - 1
            · simp only [htop, ↓reduceIte, decide_true]
              exact (NCBuilder.evalWire_of_isPrefix hor.1.pref x hst.2.2.1.1).trans (hst.2.2.2.2.1 x)
            · simp only [htop, ↓reduceIte, decide_false]
              exact (NCBuilder.evalWire_of_isPrefix hor.1.pref x hst.2.1.1).trans (hst.2.2.2.1 x)
          rw [heq]; dsimp only [bitsToZMod]; rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (charpoly_S_lt hMpos (n + 1))]
        have hsumBit : ∀ k : Fin L, b5.evalWire x (sumOut k) = (P + (S : ℤ)).toNat.testBit k.val := by
          have hz := h5.2.2.2.2 x; rw [hdetLowZ, hSbitsZ] at hz
          have hPS : ((P + (S : ℤ)).toNat : ℤ) = P + (S : ℤ) := Int.toNat_of_nonneg hkr.1.1
          have hPSlt : (P + (S : ℤ)).toNat < 2 ^ L := by
            have hlt : (P + (S : ℤ)) < (2 ^ L : ℤ) := hkr.1.2
            exact_mod_cast (hPS.symm ▸ hlt)
          have hz2 : bitsToZMod (fun k : Fin L => b5.evalWire x (sumOut k)) =
              (((P + (S : ℤ)).toNat : Nat) : ZMod (2 ^ L)) := by
            rw [hz]; have hc := congrArg (fun z : ℤ => (z : ZMod (2 ^ L))) hPS; push_cast at hc; exact hc.symm
          have hbits : (fun k : Fin L => b5.evalWire x (sumOut k)) = natToBits L (P + (S : ℤ)).toNat := by
            rw [← zmodToBits_bitsToZMod (fun k : Fin L => b5.evalWire x (sumOut k)), hz2]
            funext k; dsimp only [zmodToBits, natToBits]
            have : NeZero (2 ^ L) := ⟨Nat.ne_of_gt (Nat.two_pow_pos L)⟩
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hPSlt]
          intro k; exact congrFun hbits k
        have hcpEv : charpolyProblem.eval n x idx =
            intToBits M ((decodeIntMat n n x).charpoly.coeff (idx.val / M))
              ⟨idx.val % M, Nat.mod_lt _ (by omega)⟩ := rfl
        rw [hcpEv, hcircEq]
        have h6ev := (h6.2 idx).2 x
        change (emitFinMap b5 fun idx bi =>
            if idx.val % M = M - 1 then bi.emitNot (sumOut idx) else (bi, sumOut idx)).1.evalWire x
            ((emitFinMap b5 fun idx bi =>
              if idx.val % M = M - 1 then bi.emitNot (sumOut idx) else (bi, sumOut idx)).2 idx) = _
        rw [h6ev, hsumBit idx, (hkr.2 idx).symm]
  exact ⟨charpolyRedCirc, 4000, 4, 30 * B + 120, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n x => (hspec n).2.2 x⟩

/-- **Cook's `CHARPOLY ≡_{NC¹} INT_DET` Equivalence (`charpoly_nc1Equiv_intDet`):** -/
theorem charpoly_nc1Equiv_intDet : NC1Equiv charpolyProblem intDetProblem :=
  ⟨charpoly_nc1Reduces_intDet, intDet_nc1Reduces_charpoly⟩

end PNP.Cook85DETEquivalenceWeb
