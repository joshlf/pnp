/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BerkowitzNC2DeterminantCore
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Polynomial-Size `LAP` & `O(log² n)`-Depth `IPS` Proofs of Hard Matrix Identities

Formalizes constructive polynomial-size derivations in Soltys–Cook `LAP` (*APAL* 130(1–3):277–323,
2004) and `O(log² n)`-depth Ideal Proof System (`IPS`, Grochow–Pitassi *JACM* 2018) refutations due
to Hrubeš & Tzameret (*Short Proofs for Determinant Identities*, SICOMP 44(5):1324–1358, 2015; see
also Tzameret & Cook, *JACM* 68(6):1–43, 2021) for the core hard matrix identities over arbitrary
commutative rings `[CommRing R]` and concretely over `ZMod 2`:

1. **Samuelson–Berkowitz Inside Soltys–Cook `LAP` (`Section 1`):**
   - Defines explicit division-free `LAP` matrix and scalar terms (`berkShiftMat`,
     `berkToeplitzMatTerm`, `berkChainMatTerm`, `berkCoeffScalarTerm`, `berkDetScalarTerm`,
     `berkAdjMatTerm`) using only block shifts, matrix products, and matrix powering (`mpow`),
     proving polynomial term-size bounds and exact `[CommRing R]` semantic agreement with
     `charpolyCoeffsVec`, `Matrix.det`, and `Matrix.adjugate` (crediting Mathlib's `Matrix`,
     `Adjugate`, and `Charpoly` libraries alongside `cslib`'s `ZMod` linear algebra development).
   - Establishes explicit polynomial `proofSize` bounds on the Soltys–Cook `LAP` reductions
     (`lap_hm3_imp_hm4`, `lap_hm4_imp_hm3`, `lap_hm3_imp_hm1`), defines the sound Berkowitz-augmented
     calculus `BerkowitzLAPProof` (`berkLAPProof_sound`), and proves
     **`lap_proves_cayley_hamilton_and_ab_ba`** deriving `HM3` (Cayley–Hamilton), `HM4` (adjugate),
     `HM2` (determinant multiplicativity), and `HM1` (`AB = I → BA = I`) in polynomial size over
     every `[CommRing R]`.

2. **Hrubeš–Tzameret `O(log² n)`-Depth `IPSProof R` Refutations (`Section 2`):**
   - Constructs explicit `O(n^5)`-size, `O(log² n)`-depth `IPSProof R` refutations over **every**
     commutative ring `[CommRing R]` for:
     - **`ips_refutes_hard_matrix_identity_poly`**: `AB = I ∧ z · ((BA - I)_{i₀, j₀}) - 1 = 0` via
       the division-free ring identity
       `det(B) • (adj(A) · (AB - I) · A) - (det(I + (AB - I)) - 1) • (BA - I) = BA - I`,
     - **`ips_refutes_cayley_hamilton_poly`**: `z · (χ_A(A))_{i₀, j₀} - 1 = 0`,
     - **`ips_refutes_rect_matrix_identity_poly`**: rectangular `A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}`
       via `1 - det(I_{n+1} + (AB - I_{n+1}))` and column-padding singularity.
   - Companion module `PNP.HardMatrixIdentitiesIPSAndLA` establishes the width-`≤ 4` propositional
     `CNF` encodings over `𝔽₂`, their `O(log² n)`-depth `IPSProof (ZMod 2)` and polynomial-size
     `EFProof` refutations, and exponential `AC⁰`-Frege / `DAGRes` lower bounds via `PHP`.
-/

namespace PNP.HardMatrixIdentitiesIPS

open scoped BigOperators Polynomial
open Matrix Polynomial
open PNP.PigeonholeTreeResolution
open PNP.LinearAlgebraProofSystem
open PNP.IdealProofSystem
open PNP.BerkowitzNC2Determinant

private theorem ite_pos {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private theorem ite_neg {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

/-! ## Section 1: Samuelson–Berkowitz Terms & Polynomial-Size `LAP` Derivations -/

/-- Lower-triangular `(m + 2) × (m + 1)` diagonal shift matrix term `berkShiftMat m d` (`d ≤ m + 1`)
in `LA`, having `1` at entries `(i, j)` with `i = j + d` and `0` elsewhere, built purely from
`mid`, `mzero`, `mhcat`, and `mvcat` with zero bound variables. -/
def berkShiftMat (m d : Nat) : MatTerm :=
  if d = 0 then
    .mvcat (.mid (.iconst (m + 1))) (.mzero (.iconst 1) (.iconst (m + 1)))
  else
    let w := (m + 2) - d
    .mvcat (.mzero (.iconst d) (.iconst (m + 1)))
      (.mhcat (.mid (.iconst w)) (.mzero (.iconst w) (.iconst (d - 1))))

/-- Constant syntactic size bound for `berkShiftMat m d`. -/
theorem berkShiftMat_size_le (m d : Nat) : (berkShiftMat m d).size ≤ 12 := by
  dsimp only [berkShiftMat]
  split_ifs <;> simp [MatTerm.size, IdxTerm.size]

/-- Exact `[CommRing R]` evaluation of `berkShiftMat m d` for `d ≤ m + 1`: an `(m + 2) × (m + 1)`
matrix whose `(i, j)` entry (`i < m + 2`, `j < m + 1`) is `1` iff `i = j + d` and `0` otherwise. -/
theorem berkShiftMat_eval {R : Type} [CommRing R] (ρ : LAEnv R) (m d : Nat) (hd : d ≤ m + 1) :
    ((berkShiftMat m d).eval ρ).rows = m + 2 ∧
    ((berkShiftMat m d).eval ρ).cols = m + 1 ∧
    ∀ i < m + 2, ∀ j < m + 1,
      ((berkShiftMat m d).eval ρ).entry i j = if i = j + d then 1 else 0 := by
  dsimp only [berkShiftMat]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_pos rfl]
    refine ⟨rfl, rfl, fun i hi j hj => ?_⟩
    dsimp only [MatTerm.eval, IdxTerm.eval]
    have hi' : i < (DynMat.id (m + 1) : DynMat R).rows +
        (DynMat.zero 1 (m + 1) : DynMat R).rows := hi
    have hj' : j < (DynMat.id (m + 1) : DynMat R).cols := hj
    rw [DynMat.vcat, DynMat.ofFn_entry_lt _ hi' hj']
    have hir : (DynMat.id (m + 1) : DynMat R).rows = m + 1 := rfl
    by_cases hi1 : i < m + 1
    · rw [ite_pos (hir.symm ▸ hi1), DynMat.id, DynMat.ofFn_entry_lt _ hi1 hj, Nat.add_zero]
    · have hne : i ≠ j + 0 := by omega
      rw [ite_neg (hir.symm ▸ hi1), hir, DynMat.zero,
        DynMat.ofFn_entry_lt _ (by omega : i - (m + 1) < 1) hj, ite_neg hne]
  · rw [ite_neg hd0]
    let w := (m + 2) - d
    have hw_col : w + (d - 1) = m + 1 := by dsimp only [w]; omega
    have hrows : d + w = m + 2 := by dsimp only [w]; omega
    refine ⟨?_, ?_, fun i hi j hj => ?_⟩
    · dsimp only [MatTerm.eval, IdxTerm.eval, DynMat.vcat, DynMat.hcat, DynMat.id, DynMat.zero,
        DynMat.ofFn_rows]
      exact hrows
    · dsimp only [MatTerm.eval, IdxTerm.eval, DynMat.vcat, DynMat.zero, DynMat.ofFn_cols]
    · change (DynMat.vcat (DynMat.zero d (m + 1))
          (DynMat.hcat (DynMat.id w) (DynMat.zero w (d - 1)))).entry i j = _
      have hi' : i < (DynMat.zero d (m + 1) : DynMat R).rows +
          (DynMat.hcat (DynMat.id w) (DynMat.zero w (d - 1)) : DynMat R).rows := by
        dsimp only [DynMat.zero, DynMat.hcat, DynMat.id, DynMat.ofFn_rows]; omega
      have hj' : j < (DynMat.zero d (m + 1) : DynMat R).cols := hj
      rw [DynMat.vcat, DynMat.ofFn_entry_lt _ hi' hj']
      have hdr : (DynMat.zero d (m + 1) : DynMat R).rows = d := rfl
      by_cases hid : i < d
      · have hne : i ≠ j + d := by omega
        rw [ite_pos (hdr.symm ▸ hid), DynMat.zero, DynMat.ofFn_entry_lt _ hid hj, ite_neg hne]
      · rw [ite_neg (hdr.symm ▸ hid), hdr]
        have hiw : i - d < (DynMat.id w : DynMat R).rows := by
          dsimp only [DynMat.id, DynMat.ofFn_rows, w]; omega
        have hjhc : j < (DynMat.id w : DynMat R).cols +
            (DynMat.zero w (d - 1) : DynMat R).cols := by
          dsimp only [DynMat.id, DynMat.zero, DynMat.ofFn_cols]; omega
        rw [DynMat.hcat, DynMat.ofFn_entry_lt _ hiw hjhc]
        have hwc : (DynMat.id w : DynMat R).cols = w := rfl
        have hiw' : i - d < w := hiw
        by_cases hjw : j < w
        · rw [ite_pos (hwc.symm ▸ hjw), DynMat.id, DynMat.ofFn_entry_lt _ hiw' hjw]
          by_cases heq : i - d = j
          · have heq' : i = j + d := by omega
            rw [ite_pos heq, ite_pos heq']
          · have hne' : i ≠ j + d := by omega
            rw [ite_neg heq, ite_neg hne']
        · have hjz : j - w < d - 1 := by omega
          have hne' : i ≠ j + d := by dsimp only [w] at hjw; omega
          rw [ite_neg (hwc.symm ▸ hjw), hwc, DynMat.zero, DynMat.ofFn_entry_lt _ hiw' hjz,
            ite_neg hne']

/-- Trailing `(m + 1) × (m + 1)` principal submatrix term `A[t .. t + m, t .. t + m]` in `LA`. -/
def berkSubmatTerm (A : MatTerm) (t m : Nat) : MatTerm :=
  .msub A (.iconst t) (.iconst t) (.iconst (m + 1)) (.iconst (m + 1))

/-- Diagonal scalar coefficient `c_d` (`d ≤ m + 1`) of the `(m + 2) × (m + 1)` Samuelson–Berkowitz
Toeplitz matrix at step `t` in `LAP` (using `MatTerm.mpow` for `M^(d - 2)`). -/
def berkToeplitzDiagScalar (A : MatTerm) (t m d : Nat) : ScalarTerm :=
  let subA := berkSubmatTerm A t m
  if d = 0 then
    .sconst 1
  else if d = 1 then
    .sneg (.sentry subA (.iconst 0) (.iconst 0))
  else
    let R := MatTerm.msub subA (.iconst 0) (.iconst 1) (.iconst 1) (.iconst m)
    let C := MatTerm.msub subA (.iconst 1) (.iconst 0) (.iconst m) (.iconst 1)
    let M := MatTerm.msub subA (.iconst 1) (.iconst 1) (.iconst m) (.iconst m)
    .sneg (.sentry (.mmul (.mmul R (.mpow M (.iconst (d - 2)))) C) (.iconst 0) (.iconst 0))

/-- Finite sum `∑_{d = 0}^k c_d • berkShiftMat m d` assembling the Toeplitz matrix term in `LAP`. -/
def berkToeplitzPrefixSum (A : MatTerm) (t m : Nat) : Nat → MatTerm
  | 0 => .msmul (berkToeplitzDiagScalar A t m 0) (berkShiftMat m 0)
  | k + 1 =>
      .madd (berkToeplitzPrefixSum A t m k)
        (.msmul (berkToeplitzDiagScalar A t m (k + 1)) (berkShiftMat m (k + 1)))

/-- Complete `(m + 2) × (m + 1)` Samuelson–Berkowitz Toeplitz matrix term `T_{A_t}` in `LAP`. -/
def berkToeplitzMatTerm (A : MatTerm) (t m : Nat) : MatTerm :=
  berkToeplitzPrefixSum A t m (m + 1)

/-- Iterated Toeplitz chain product `T_{A_{n - r}} · … · T_{A_{n - 1}} · I_1` in `LAP` (`(r + 1) × 1`). -/
def berkChainSuffixTerm (A : MatTerm) (n : Nat) : Nat → MatTerm
  | 0 => .mid (.iconst 1)
  | r + 1 => .mmul (berkToeplitzMatTerm A (n - 1 - r) r) (berkChainSuffixTerm A n r)

/-- Full `(n + 1) × 1` Samuelson–Berkowitz characteristic-polynomial column vector term in `LAP`. -/
def berkChainMatTerm (A : MatTerm) (n : Nat) : MatTerm :=
  berkChainSuffixTerm A n n

/-- `k`-th descending characteristic polynomial coefficient scalar term `c_k(A)` in `LAP`. -/
def berkCoeffScalarTerm (A : MatTerm) (n k : Nat) : ScalarTerm :=
  .sentry (berkChainMatTerm A n) (.iconst k) (.iconst 0)

/-- Division-free Samuelson–Berkowitz determinant scalar term `(-1)^n · c_n(A)` in `LAP`. -/
def berkDetScalarTerm (A : MatTerm) (n : Nat) : ScalarTerm :=
  detFromCoeffs (berkCoeffScalarTerm A n) n

/-- Division-free Samuelson–Berkowitz adjugate matrix term in `LAP` (`I_0` at `n = 0`, and
`(-1)^(n - 1) • ∑_{j < n} c_j(A) • A^(n - 1 - j)` for `n = d + 1`). -/
def berkAdjMatTerm (A : MatTerm) (n : Nat) : MatTerm :=
  match n with
  | 0 => .mid (.iconst 0)
  | d + 1 => adjFromCoeffs A (berkCoeffScalarTerm A (d + 1)) d

private theorem berkToeplitzDiagScalar_size_le (A : MatTerm) (t m d : Nat) :
    (berkToeplitzDiagScalar A t m d).size ≤ 3 * A.size + 40 := by
  dsimp only [berkToeplitzDiagScalar, berkSubmatTerm]
  split_ifs with h0 h1
  · simp [ScalarTerm.size]
  · simp [ScalarTerm.size, MatTerm.size, IdxTerm.size]; omega
  · simp [ScalarTerm.size, MatTerm.size, IdxTerm.size]; omega

private theorem berkToeplitzPrefixSum_size_le (A : MatTerm) (t m : Nat) :
    ∀ k : Nat, (berkToeplitzPrefixSum A t m k).size ≤ (k + 1) * (3 * A.size + 55)
  | 0 => by
      dsimp only [berkToeplitzPrefixSum, MatTerm.size]
      have h1 := berkToeplitzDiagScalar_size_le A t m 0
      have h2 := berkShiftMat_size_le m 0
      omega
  | k + 1 => by
      dsimp only [berkToeplitzPrefixSum, MatTerm.size]
      have ih := berkToeplitzPrefixSum_size_le A t m k
      have h1 := berkToeplitzDiagScalar_size_le A t m (k + 1)
      have h2 := berkShiftMat_size_le m (k + 1)
      have hm : (k + 1 + 1) * (3 * A.size + 55) =
          (k + 1) * (3 * A.size + 55) + (3 * A.size + 55) := by ring
      rw [hm]; omega

/-- Polynomial syntactic size bound for `berkToeplitzMatTerm`: `≤ (m + 2) * (3 * A.size + 55)`. -/
theorem berkToeplitzMatTerm_size_le (A : MatTerm) (t m : Nat) :
    (berkToeplitzMatTerm A t m).size ≤ (m + 2) * (3 * A.size + 55) :=
  berkToeplitzPrefixSum_size_le A t m (m + 1)

private theorem berkChainSuffixTerm_size_le (A : MatTerm) (n : Nat) :
    ∀ r : Nat, (berkChainSuffixTerm A n r).size ≤ (r + 1) ^ 2 * (3 * A.size + 56)
  | 0 => by simp [berkChainSuffixTerm, MatTerm.size, IdxTerm.size]
  | r + 1 => by
      dsimp only [berkChainSuffixTerm, MatTerm.size]
      have ih := berkChainSuffixTerm_size_le A n r
      have ht := berkToeplitzMatTerm_size_le A (n - 1 - r) r
      have hsq : (r + 2) ^ 2 = (r + 1) ^ 2 + (2 * r + 3) := by ring
      calc (berkToeplitzMatTerm A (n - 1 - r) r).size + (berkChainSuffixTerm A n r).size + 1
          ≤ (r + 2) * (3 * A.size + 55) + (r + 1) ^ 2 * (3 * A.size + 56) + 1 := by omega
        _ ≤ (2 * r + 3) * (3 * A.size + 56) + (r + 1) ^ 2 * (3 * A.size + 56) := by nlinarith
        _ = (r + 2) ^ 2 * (3 * A.size + 56) := by rw [hsq]; ring

/-- Quadratic syntactic size bound for `berkChainMatTerm A n` (`O(n^2 · |A|)`). -/
theorem berkChainMatTerm_size_le (A : MatTerm) (n : Nat) :
    (berkChainMatTerm A n).size ≤ (n + 1) ^ 2 * (3 * A.size + 56) :=
  berkChainSuffixTerm_size_le A n n

/-- Quadratic syntactic size bound for `berkCoeffScalarTerm A n k` and `berkDetScalarTerm A n`. -/
theorem berkCoeffAndDet_size_le (A : MatTerm) (n k : Nat) :
    (berkCoeffScalarTerm A n k).size ≤ (n + 1) ^ 2 * (3 * A.size + 60) ∧
    (berkDetScalarTerm A n).size ≤ (n + 1) ^ 2 * (3 * A.size + 62) := by
  have hc := berkChainMatTerm_size_le A n
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  refine ⟨?_, ?_⟩
  · dsimp only [berkCoeffScalarTerm, ScalarTerm.size, IdxTerm.size]
    nlinarith
  · dsimp only [berkDetScalarTerm, detFromCoeffs, berkCoeffScalarTerm, ScalarTerm.size, IdxTerm.size]
    nlinarith

private theorem matPolyPrefix_size_le (A : MatTerm) (c : Nat → ScalarTerm) (d : Nat)
    {C : Nat} (hc : ∀ k, (c k).size ≤ C) :
    ∀ r : Nat, (matPolyPrefix A c d r).size ≤ (r + 1) * (C + A.size + 4)
  | 0 => by
      dsimp only [matPolyPrefix, MatTerm.size, IdxTerm.size]
      have := hc d; omega
  | r + 1 => by
      dsimp only [matPolyPrefix, MatTerm.size, IdxTerm.size]
      have ih := matPolyPrefix_size_le A c d hc r
      have hcr := hc (d - (r + 1))
      have hm : (r + 1 + 1) * (C + A.size + 4) =
          (r + 1) * (C + A.size + 4) + (C + A.size + 4) := by ring
      rw [hm]; omega

/-- Cubic syntactic size bound for `berkAdjMatTerm A n` (`O(n^3 · |A|)`). -/
theorem berkAdjMatTerm_size_le (A : MatTerm) (n : Nat) :
    (berkAdjMatTerm A n).size ≤ (n + 2) ^ 3 * (4 * A.size + 65) := by
  cases n with
  | zero =>
      dsimp only [berkAdjMatTerm, MatTerm.size, IdxTerm.size]
      omega
  | succ d =>
      dsimp only [berkAdjMatTerm, adjFromCoeffs, MatTerm.size, ScalarTerm.size]
      have hmp := matPolyPrefix_size_le A (berkCoeffScalarTerm A (d + 1)) d
        (fun k => (berkCoeffAndDet_size_le A (d + 1) k).1) d
      have hsq : (d + 2) ^ 2 ≤ (d + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hpos : 1 ≤ (d + 3) ^ 2 := Nat.one_le_pow 2 (d + 3) (by omega)
      have hinner : (d + 2) ^ 2 * (3 * A.size + 60) + A.size + 4 ≤
          (d + 3) ^ 2 * (4 * A.size + 64) := by
        have hm1 : (d + 2) ^ 2 * (3 * A.size + 60) ≤ (d + 3) ^ 2 * (3 * A.size + 60) :=
          Nat.mul_le_mul_right _ hsq
        nlinarith
      calc 1 + ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) d d).size + 1)
          ≤ (d + 1) * ((d + 2) ^ 2 * (3 * A.size + 60) + A.size + 4) + 2 := by nlinarith
        _ ≤ (d + 3) * ((d + 3) ^ 2 * (4 * A.size + 64)) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) hinner) 2
        _ ≤ (d + 3) * ((d + 3) ^ 2 * (4 * A.size + 65)) := by nlinarith
        _ = (d + 3) ^ 3 * (4 * A.size + 65) := by ring

/-- Extract a fixed-dimension `Matrix (Fin r) (Fin c) R` from `A : DynMat R` with `A.rows = r`
and `A.cols = c`. -/
def _root_.PNP.LinearAlgebraProofSystem.DynMat.toMat {R : Type} [Zero R] (A : DynMat R)
    {r c : Nat} (_hr : A.rows = r) (_hc : A.cols = c) : Matrix (Fin r) (Fin c) R :=
  Matrix.of fun i j => A.entry i.val j.val

private theorem dynMat_ofMatrix_toMat {R : Type} [Zero R] {r c : Nat}
    {A : DynMat R} (hr : A.rows = r) (hc : A.cols = c) :
    DynMat.ofMatrix (A.toMat hr hc) = A := by
  refine DynMat.ext_in_bounds hr.symm hc.symm fun i hi j hj => ?_
  dsimp only [DynMat.ofMatrix, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  exact DynMat.ofMatrix_entry (A.toMat hr hc) ⟨i, hi⟩ ⟨j, hj⟩

private theorem dynMat_toMat_mul {R : Type} [CommRing R] {r m c : Nat}
    {A B : DynMat R} (hrA : A.rows = r) (hrB : B.rows = m)
    (hcA : A.cols = m) (hcB : B.cols = c) :
    (DynMat.mul A B).toMat hrA hcB = A.toMat hrA hcA * B.toMat hrB hcB := by
  ext i j
  have hmul := DynMat.ofMatrix_mul (A.toMat hrA hcA) (B.toMat hrB hcB)
  rw [dynMat_ofMatrix_toMat hrA hcA, dynMat_ofMatrix_toMat hrB hcB] at hmul
  change (DynMat.mul A B).entry i.val j.val = (A.toMat hrA hcA * B.toMat hrB hcB) i j
  rw [← hmul, DynMat.ofMatrix_entry]

private theorem dynMat_toMat_pow {R : Type} [CommRing R] {n : Nat}
    {A : DynMat R} (hr : A.rows = n) (hc : A.cols = n) (k : Nat)
    (hrk : (DynMat.pow A k).rows = n) (hck : (DynMat.pow A k).cols = n) :
    (DynMat.pow A k).toMat hrk hck = (A.toMat hr hc) ^ k := by
  ext i j
  have hpow := DynMat.ofMatrix_pow (A.toMat hr hc) k
  rw [dynMat_ofMatrix_toMat hr hc] at hpow
  change (DynMat.pow A k).entry i.val j.val = ((A.toMat hr hc) ^ k) i j
  rw [← hpow, DynMat.ofMatrix_entry]

private theorem dynMat_sub_toMat {R : Type} [CommRing R] {n : Nat}
    {M : DynMat R} (hr : M.rows = n) (hc : M.cols = n)
    (r₀ c₀ r c : Nat) (hr_le : r₀ + r ≤ n) (hc_le : c₀ + c ≤ n) :
    (M.sub r₀ c₀ r c).toMat (r := r) (c := c) rfl rfl =
      Matrix.of fun (i : Fin r) (j : Fin c) =>
        (M.toMat hr hc) ⟨r₀ + i.val, by omega⟩ ⟨c₀ + j.val, by omega⟩ := by
  ext i j
  change (DynMat.ofFn r c fun p q => M.entry (r₀ + p) (c₀ + q)).entry i.val j.val =
    M.entry (r₀ + i.val) (c₀ + j.val)
  exact DynMat.ofFn_entry_lt _ i.isLt j.isLt

private theorem berkToeplitzDiagScalar_eval {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {n t m : Nat} (ht : t + (m + 1) = n)
    (hr : (A.eval ρ).rows = n) (hc : (A.eval ρ).cols = n) (d : Nat) (hd : d ≤ m + 1) :
    let M : Matrix (Fin n) (Fin n) R := (A.eval ρ).toMat hr hc
    let subM : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      Matrix.of fun i j => M ⟨t + i.val, by omega⟩ ⟨t + j.val, by omega⟩
    (berkToeplitzDiagScalar A t m d).eval ρ =
      (berkowitzToeplitz subM) ⟨d, Nat.lt_succ_of_le hd⟩ 0 := by
  intro M subM
  have hsub_eq : ((berkSubmatTerm A t m).eval ρ).toMat rfl rfl = subM := by
    dsimp only [berkSubmatTerm, MatTerm.eval, IdxTerm.eval]
    exact dynMat_sub_toMat hr hc t t (m + 1) (m + 1) (by omega) (by omega)
  dsimp only [berkToeplitzDiagScalar]
  by_cases hd0 : d = 0
  · subst hd0
    simp [ScalarTerm.eval, berkowitzToeplitz, Int.cast_one]
  · rw [ite_neg hd0]
    by_cases hd1 : d = 1
    · subst hd1
      have h00 : ((berkSubmatTerm A t m).eval ρ).entry 0 0 = subM 0 0 := by
        rw [← hsub_eq]; rfl
      simp [ScalarTerm.eval, IdxTerm.eval, berkowitzToeplitz, h00]
    · rw [ite_neg hd1]
      simp only [ScalarTerm.eval, MatTerm.eval, IdxTerm.eval, berkowitzToeplitz, Matrix.of_apply,
        Fin.val_zero, Nat.not_lt_zero, hd0, hd1, ↓reduceIte]
      congr 1
      let subDyn := (berkSubmatTerm A t m).eval ρ
      have hsub_r : subDyn.rows = m + 1 := rfl
      have hsub_c : subDyn.cols = m + 1 := rfl
      have hR : (subDyn.sub 0 1 1 m).toMat (r := 1) (c := m) rfl rfl = berkRow subM := by
        rw [dynMat_sub_toMat hsub_r hsub_c 0 1 1 m (by omega) (by omega)]
        ext i j
        fin_cases i
        simp only [berkRow, Matrix.of_apply, Fin.zero_eta, Fin.val_zero]
        rw [← hsub_eq]
        congr 1
        apply Fin.ext
        simp [Nat.add_comm]
      have hC : (subDyn.sub 1 0 m 1).toMat (r := m) (c := 1) rfl rfl = berkCol subM := by
        rw [dynMat_sub_toMat hsub_r hsub_c 1 0 m 1 (by omega) (by omega)]
        ext i j
        fin_cases j
        simp only [berkCol, Matrix.of_apply, Fin.zero_eta, Fin.val_zero]
        rw [← hsub_eq]
        congr 1
        apply Fin.ext
        simp [Nat.add_comm]
      have hMin : (subDyn.sub 1 1 m m).toMat (r := m) (c := m) rfl rfl = berkMinor subM := by
        rw [dynMat_sub_toMat hsub_r hsub_c 1 1 m m (by omega) (by omega)]
        ext i j
        simp only [berkMinor, Matrix.submatrix_apply, Matrix.of_apply]
        rw [← hsub_eq]
        congr 1 <;> (apply Fin.ext; simp [Nat.add_comm])
      have hPow := dynMat_toMat_pow (n := m) (A := subDyn.sub 1 1 m m) rfl rfl (d - 2)
        (DynMat.pow_rows _ _) (DynMat.pow_cols rfl _)
      have hMul1 := dynMat_toMat_mul (r := 1) (m := m) (c := m) (A := subDyn.sub 0 1 1 m)
        (B := DynMat.pow (subDyn.sub 1 1 m m) (d - 2)) rfl (DynMat.pow_rows _ _)
        rfl (DynMat.pow_cols rfl _)
      have hMul2 := dynMat_toMat_mul (r := 1) (m := m) (c := 1)
        (A := DynMat.mul (subDyn.sub 0 1 1 m) (DynMat.pow (subDyn.sub 1 1 m m) (d - 2)))
        (B := subDyn.sub 1 0 m 1) rfl rfl (DynMat.pow_cols rfl _) rfl
      have hentry :
          (DynMat.mul (DynMat.mul (subDyn.sub 0 1 1 m) (DynMat.pow (subDyn.sub 1 1 m m) (d - 2)))
            (subDyn.sub 1 0 m 1)).entry 0 0 =
          ((DynMat.mul (DynMat.mul (subDyn.sub 0 1 1 m) (DynMat.pow (subDyn.sub 1 1 m m) (d - 2)))
            (subDyn.sub 1 0 m 1)).toMat (r := 1) (c := 1) rfl rfl)
            ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [hentry, hMul2, hMul1, hPow, hR, hMin, hC]
      simp

private theorem berkToeplitzPrefixSum_eval {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {n t m : Nat} (ht : t + (m + 1) = n)
    (hr : (A.eval ρ).rows = n) (hc : (A.eval ρ).cols = n) :
    ∀ (k : Nat) (_hk : k ≤ m + 1),
      ((berkToeplitzPrefixSum A t m k).eval ρ).rows = m + 2 ∧
      ((berkToeplitzPrefixSum A t m k).eval ρ).cols = m + 1 ∧
      ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
        ((berkToeplitzPrefixSum A t m k).eval ρ).entry i.val j.val =
          if i.val ≤ j.val + k then
            (berkowitzToeplitz (Matrix.of fun p q : Fin (m + 1) =>
              ((A.eval ρ).toMat hr hc) ⟨t + p.val, by omega⟩ ⟨t + q.val, by omega⟩)) i j
          else 0
  | 0, hk => by
      dsimp only [berkToeplitzPrefixSum, MatTerm.eval]
      have hsh := berkShiftMat_eval ρ m 0 (Nat.zero_le _)
      have hd0 := berkToeplitzDiagScalar_eval ρ A ht hr hc 0 (Nat.zero_le _)
      refine ⟨by simp [DynMat.smul, hsh.1], by simp [DynMat.smul, hsh.2.1], fun i j => ?_⟩
      rw [DynMat.smul, DynMat.ofFn_entry_lt _ (hsh.1.symm ▸ i.isLt) (hsh.2.1.symm ▸ j.isLt),
        hd0, hsh.2.2 i.val i.isLt j.val j.isLt]
      simp only [berkowitzToeplitz, Matrix.of_apply, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
      by_cases hij : i.val ≤ j.val + 0
      · rw [ite_pos hij]
        by_cases hlt : i.val < j.val
        · have hne : i.val ≠ j.val + 0 := by omega
          rw [ite_neg hne, ite_pos hlt, mul_zero]
        · have heq0 : i.val = j.val + 0 := by omega
          have heq : i.val = j.val := by omega
          rw [ite_pos heq0, ite_neg hlt, ite_pos heq, mul_one]
      · have hne : i.val ≠ j.val + 0 := by omega
        rw [ite_neg hij, ite_neg hne, mul_zero]
  | k + 1, hk => by
      dsimp only [berkToeplitzPrefixSum, MatTerm.eval]
      have ih := berkToeplitzPrefixSum_eval ρ A ht hr hc k (Nat.le_of_succ_le hk)
      have hsh := berkShiftMat_eval ρ m (k + 1) hk
      have hdk := berkToeplitzDiagScalar_eval ρ A ht hr hc (k + 1) hk
      let P := (berkToeplitzPrefixSum A t m k).eval ρ
      let S := DynMat.smul ((berkToeplitzDiagScalar A t m (k + 1)).eval ρ)
        ((berkShiftMat m (k + 1)).eval ρ)
      have hSr : S.rows = m + 2 := by dsimp only [S, DynMat.smul, DynMat.ofFn_rows]; exact hsh.1
      have hSc : S.cols = m + 1 := by dsimp only [S, DynMat.smul, DynMat.ofFn_cols]; exact hsh.2.1
      refine ⟨by dsimp only [DynMat.add, DynMat.ofFn_rows]; exact ih.1,
        by dsimp only [DynMat.add, DynMat.ofFn_cols]; exact ih.2.1, fun i j => ?_⟩
      rw [DynMat.add, DynMat.ofFn_entry_lt _ (ih.1.symm ▸ i.isLt) (ih.2.1.symm ▸ j.isLt)]
      change P.entry i.val j.val + S.entry i.val j.val = _
      rw [ih.2.2 i j]
      dsimp only [S]
      rw [DynMat.smul, DynMat.ofFn_entry_lt _ (hsh.1.symm ▸ i.isLt) (hsh.2.1.symm ▸ j.isLt),
        hdk, hsh.2.2 i.val i.isLt j.val j.isLt]
      by_cases hle1 : i.val ≤ j.val + (k + 1)
      · rw [ite_pos hle1]
        by_cases hle0 : i.val ≤ j.val + k
        · have hne : i.val ≠ j.val + (k + 1) := by omega
          rw [ite_pos hle0, ite_neg hne, mul_zero, add_zero]
        · have heq : i.val = j.val + (k + 1) := by omega
          rw [ite_neg hle0, ite_pos heq, zero_add, mul_one]
          have hz : (0 : Fin (m + 1)).val = 0 := Fin.val_zero (m + 1)
          dsimp only [berkowitzToeplitz, Matrix.of_apply]
          split_ifs <;>
            first
            | rfl
            | omega
            | (have hsub_eq : k + 1 - (0 : Fin (m + 1)).val - 2 = i.val - j.val - 2 := by omega
               rw [hsub_eq])
      · have hnot0 : ¬ (i.val ≤ j.val + k) := by omega
        have hne : i.val ≠ j.val + (k + 1) := by omega
        rw [ite_neg hle1, ite_neg hnot0, ite_neg hne, mul_zero, add_zero]

/-- Exact `[CommRing R]` evaluation of `berkToeplitzMatTerm`: matches `berkowitzToeplitz` on the
trailing `(m + 1) × (m + 1)` principal submatrix of `A`. -/
theorem berkToeplitzMatTerm_eval {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {n t m : Nat} (ht : t + (m + 1) = n)
    (hr : (A.eval ρ).rows = n) (hc : (A.eval ρ).cols = n) :
    ∃ (hrT : ((berkToeplitzMatTerm A t m).eval ρ).rows = m + 2)
      (hcT : ((berkToeplitzMatTerm A t m).eval ρ).cols = m + 1),
      ((berkToeplitzMatTerm A t m).eval ρ).toMat hrT hcT =
        berkowitzToeplitz (Matrix.of fun p q : Fin (m + 1) =>
          ((A.eval ρ).toMat hr hc) ⟨t + p.val, by omega⟩ ⟨t + q.val, by omega⟩) := by
  have hp := berkToeplitzPrefixSum_eval ρ A ht hr hc (m + 1) (Nat.le_refl _)
  refine ⟨hp.1, hp.2.1, ?_⟩
  ext i j
  dsimp only [DynMat.toMat, Matrix.of_apply, berkToeplitzMatTerm]
  rw [hp.2.2 i j, ite_pos (by omega : i.val ≤ j.val + (m + 1))]
  rfl

private theorem berkChainSuffixTerm_eval {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {n : Nat} (hr : (A.eval ρ).rows = n) (hc : (A.eval ρ).cols = n) :
    ∀ (r : Nat) (hr_le : r ≤ n),
      ∃ (hrC : ((berkChainSuffixTerm A n r).eval ρ).rows = r + 1)
        (hcC : ((berkChainSuffixTerm A n r).eval ρ).cols = 1),
        ((berkChainSuffixTerm A n r).eval ρ).toMat hrC hcC =
          berkowitzChainProd (Matrix.of fun i j : Fin r =>
            ((A.eval ρ).toMat hr hc) ⟨(n - r) + i.val, by omega⟩ ⟨(n - r) + j.val, by omega⟩)
  | 0, _ => by
      refine ⟨rfl, rfl, ?_⟩
      ext i j
      fin_cases i; fin_cases j
      rfl
  | r + 1, hr_le => by
      have ih := berkChainSuffixTerm_eval ρ A hr hc r (Nat.le_of_succ_le hr_le)
      obtain ⟨hrS, hcS, heqS⟩ := ih
      have ht_eq : (n - 1 - r) + (r + 1) = n := by omega
      obtain ⟨hrT, hcT, heqT⟩ := berkToeplitzMatTerm_eval ρ A ht_eq hr hc
      dsimp only [berkChainSuffixTerm, MatTerm.eval]
      have hmr : (DynMat.mul ((berkToeplitzMatTerm A (n - 1 - r) r).eval ρ)
          ((berkChainSuffixTerm A n r).eval ρ)).rows = r + 2 := hrT
      have hmc : (DynMat.mul ((berkToeplitzMatTerm A (n - 1 - r) r).eval ρ)
          ((berkChainSuffixTerm A n r).eval ρ)).cols = 1 := hcS
      refine ⟨hmr, hmc, ?_⟩
      rw [dynMat_toMat_mul hrT hrS hcT hcS, heqT, heqS]
      let BigM : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
        Matrix.of fun p q =>
          ((A.eval ρ).toMat hr hc) ⟨(n - (r + 1)) + p.val, by omega⟩
            ⟨(n - (r + 1)) + q.val, by omega⟩
      have hBigM :
          (Matrix.of fun p q : Fin (r + 1) =>
            ((A.eval ρ).toMat hr hc) ⟨(n - 1 - r) + p.val, by omega⟩
              ⟨(n - 1 - r) + q.val, by omega⟩) = BigM := by
        ext p q
        dsimp only [BigM, Matrix.of_apply]
        congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      have hMinM :
          (Matrix.of fun i j : Fin r =>
            ((A.eval ρ).toMat hr hc) ⟨(n - r) + i.val, by omega⟩
              ⟨(n - r) + j.val, by omega⟩) = berkMinor BigM := by
        ext i j
        dsimp only [berkMinor, BigM, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ]
        congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      rw [hBigM, hMinM]
      rfl

/-- **Exact `[CommRing R]` Semantic Agreement of `berkChainMatTerm` with `charpolyCoeffsVec`:**
Over every commutative ring `R`, `berkChainMatTerm A n` evaluates to `charpolyCoeffsVec A`. -/
theorem berkChainMatTerm_eval_eq_charpoly {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {n : Nat} (hr : (A.eval ρ).rows = n) (hc : (A.eval ρ).cols = n) :
    ∃ (hrC : ((berkChainMatTerm A n).eval ρ).rows = n + 1)
      (hcC : ((berkChainMatTerm A n).eval ρ).cols = 1),
      ((berkChainMatTerm A n).eval ρ).toMat hrC hcC =
        charpolyCoeffsVec ((A.eval ρ).toMat hr hc) := by
  obtain ⟨hrC, hcC, heq⟩ := berkChainSuffixTerm_eval ρ A hr hc n (Nat.le_refl n)
  refine ⟨hrC, hcC, ?_⟩
  dsimp only [berkChainMatTerm]
  rw [heq]
  have hM : (Matrix.of fun i j : Fin n =>
      ((A.eval ρ).toMat hr hc) ⟨(n - n) + i.val, by omega⟩
        ⟨(n - n) + j.val, by omega⟩) = (A.eval ρ).toMat hr hc := by
    ext i j
    dsimp only [Matrix.of_apply]
    congr 1 <;> apply Fin.ext <;> simp
  rw [hM, ← (berkowitz_charpoly_eq_prod_toeplitz ((A.eval ρ).toMat hr hc)).1]

private theorem signInt_cast_eq_neg_one_pow (R : Type) [CommRing R] :
    ∀ n : Nat, (signInt n : R) = (-1 : R) ^ n
  | 0 => by simp [signInt]
  | k + 1 => by
      rw [pow_succ, ← signInt_cast_eq_neg_one_pow R k]
      dsimp only [signInt]
      by_cases h : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        rw [ite_pos h, ite_neg h1]; simp
      · have h1 : (k + 1) % 2 = 0 := by omega
        rw [ite_neg h, ite_pos h1]; simp

/-- Exact `[CommRing R]` evaluation of `berkCoeffScalarTerm`, `berkDetScalarTerm`, and
`berkAdjMatTerm`: they compute the characteristic polynomial coefficients, determinant, and
adjugate of `A` over every `[CommRing R]`. -/
theorem berkTerms_eval_charpoly_det_adj {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {n : Nat} (hr : (A.eval ρ).rows = n) (hc : (A.eval ρ).cols = n) :
    let M := (A.eval ρ).toMat hr hc
    (berkCoeffScalarTerm A n 0).eval ρ = 1 ∧
    (∀ k : Fin (n + 1), (berkCoeffScalarTerm A n k.val).eval ρ = charpolyCoeffsVec M k 0) ∧
    (berkDetScalarTerm A n).eval ρ = M.det ∧
    ∃ (hrA : ((berkAdjMatTerm A n).eval ρ).rows = n)
      (hcA : ((berkAdjMatTerm A n).eval ρ).cols = n),
      ((berkAdjMatTerm A n).eval ρ).toMat hrA hcA = M.adjugate := by
  intro M
  obtain ⟨hrC, hcC, hChain⟩ := berkChainMatTerm_eval_eq_charpoly ρ A hr hc
  have hcoeff : ∀ k : Fin (n + 1),
      (berkCoeffScalarTerm A n k.val).eval ρ = charpolyCoeffsVec M k 0 := by
    intro k
    dsimp only [berkCoeffScalarTerm, ScalarTerm.eval, IdxTerm.eval]
    change (((berkChainMatTerm A n).eval ρ).toMat hrC hcC) k 0 = _
    rw [hChain]
  refine ⟨(hcoeff 0).trans (charpolyCoeffsVec_zero M), hcoeff, ?_, ?_⟩
  · dsimp only [berkDetScalarTerm, detFromCoeffs, ScalarTerm.eval]
    have hlast := hcoeff (Fin.last n)
    rw [Fin.val_last] at hlast
    rw [signInt_cast_eq_neg_one_pow R n, hlast]
    exact sign_mul_charpolyCoeffsVec_last M
  · cases n with
    | zero =>
        refine ⟨rfl, rfl, ?_⟩
        ext i j; exact i.elim0
    | succ d =>
        have hmp : ∀ r ≤ d,
            ∃ (hrP : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) d r).eval ρ).rows = d + 1)
              (hcP : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) d r).eval ρ).cols = d + 1),
              ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) d r).eval ρ).toMat hrP hcP =
                ∑ j ∈ Finset.range (r + 1),
                  M.charpoly.coeff ((d + 1) - (d - j)) • M ^ j := by
          intro r
          induction r with
          | zero =>
              intro _
              dsimp only [matPolyPrefix, MatTerm.eval, IdxTerm.eval]
              have hp0r : (DynMat.pow (A.eval ρ) 0).rows = d + 1 :=
                (DynMat.pow_rows (A.eval ρ) 0).trans hr
              have hp0c : (DynMat.pow (A.eval ρ) 0).cols = d + 1 :=
                (DynMat.pow_cols (hr.trans hc.symm) 0).trans hr
              refine ⟨by dsimp only [DynMat.smul, DynMat.ofFn_rows]; exact hp0r,
                by dsimp only [DynMat.smul, DynMat.ofFn_cols]; exact hp0c, ?_⟩
              ext i j
              rw [Finset.sum_range_one]
              dsimp only [DynMat.toMat, DynMat.smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
              rw [DynMat.ofFn_entry_lt _ (hp0r.symm ▸ i.isLt) (hp0c.symm ▸ j.isLt)]
              have hc0 := hcoeff ⟨d, by omega⟩
              dsimp only [charpolyCoeffsVec, Matrix.of_apply] at hc0
              rw [hc0, Nat.sub_zero]
              have hpow := dynMat_toMat_pow hr hc 0 hp0r hp0c
              have hent : (DynMat.pow (A.eval ρ) 0).entry i.val j.val =
                  ((DynMat.pow (A.eval ρ) 0).toMat hp0r hp0c) i j := rfl
              rw [hent, hpow]
          | succ r ih =>
              intro hrd
              obtain ⟨hrP, hcP, heqP⟩ := ih (Nat.le_of_succ_le hrd)
              dsimp only [matPolyPrefix, MatTerm.eval, IdxTerm.eval]
              have hpr : (DynMat.pow (A.eval ρ) (r + 1)).rows = d + 1 :=
                (DynMat.pow_rows (A.eval ρ) (r + 1)).trans hr
              have hpc : (DynMat.pow (A.eval ρ) (r + 1)).cols = d + 1 :=
                (DynMat.pow_cols (hr.trans hc.symm) (r + 1)).trans hr
              have hTr : (DynMat.smul ((berkCoeffScalarTerm A (d + 1) (d - (r + 1))).eval ρ)
                  (DynMat.pow (A.eval ρ) (r + 1))).rows = d + 1 := by
                dsimp only [DynMat.smul, DynMat.ofFn_rows]; exact hpr
              have hTc : (DynMat.smul ((berkCoeffScalarTerm A (d + 1) (d - (r + 1))).eval ρ)
                  (DynMat.pow (A.eval ρ) (r + 1))).cols = d + 1 := by
                dsimp only [DynMat.smul, DynMat.ofFn_cols]; exact hpc
              refine ⟨by dsimp only [DynMat.add, DynMat.ofFn_rows]; exact hTr,
                by dsimp only [DynMat.add, DynMat.ofFn_cols]; exact hTc, ?_⟩
              ext i j
              rw [Finset.sum_range_succ, Matrix.add_apply]
              dsimp only [DynMat.toMat, DynMat.add, Matrix.of_apply]
              rw [DynMat.ofFn_entry_lt _ (hTr.symm ▸ i.isLt) (hTc.symm ▸ j.isLt)]
              have hPrev : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) d r).eval ρ).entry i.val j.val =
                  (∑ x ∈ Finset.range (r + 1), M.charpoly.coeff (d + 1 - (d - x)) • M ^ x) i j := by
                rw [← heqP]; rfl
              rw [hPrev, add_comm]
              congr 1
              dsimp only [DynMat.smul, Matrix.smul_apply, smul_eq_mul]
              rw [DynMat.ofFn_entry_lt _ (hpr.symm ▸ i.isLt) (hpc.symm ▸ j.isLt)]
              have hcr := hcoeff ⟨d - (r + 1), by omega⟩
              dsimp only [charpolyCoeffsVec, Matrix.of_apply] at hcr
              rw [hcr]
              have hpow := dynMat_toMat_pow hr hc (r + 1) hpr hpc
              have hent : (DynMat.pow (A.eval ρ) (r + 1)).entry i.val j.val =
                  ((DynMat.pow (A.eval ρ) (r + 1)).toMat hpr hpc) i j := rfl
              rw [hent, hpow]
        obtain ⟨hrP, hcP, heqP⟩ := hmp d (Nat.le_refl d)
        dsimp only [berkAdjMatTerm, adjFromCoeffs, MatTerm.eval, ScalarTerm.eval]
        refine ⟨by dsimp only [DynMat.smul, DynMat.ofFn_rows]; exact hrP,
          by dsimp only [DynMat.smul, DynMat.ofFn_cols]; exact hcP, ?_⟩
        rw [(berkowitz_adjugate_eq_poly M).1]
        dsimp only [berkowitzAdjPoly]
        ext i j
        dsimp only [DynMat.toMat, DynMat.smul, Matrix.of_apply, Matrix.smul_apply]
        rw [DynMat.ofFn_entry_lt _ (hrP.symm ▸ i.isLt) (hcP.symm ▸ j.isLt),
          signInt_cast_eq_neg_one_pow R d]
        change (-1 : R) ^ d *
            (((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) d d).eval ρ).toMat hrP hcP i j) =
          (-1 : R) ^ (d + 1 - 1) •
            (∑ k ∈ Finset.range (d + 1), M.charpoly.coeff (d + 1 - k) • M ^ (d + 1 - 1 - k)) i j
        rw [heqP, Nat.add_sub_cancel, smul_eq_mul]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        let rev : Fin (d + 1) ≃ Fin (d + 1) :=
          { toFun := fun k => ⟨d - k.val, by omega⟩
            invFun := fun k => ⟨d - k.val, by omega⟩
            left_inv := fun k => Fin.ext (by dsimp only; omega)
            right_inv := fun k => Fin.ext (by dsimp only; omega) }
        have hsum_eq :
            (∑ k : Fin (d + 1), M.charpoly.coeff (d + 1 - (d - k.val)) • M ^ k.val) =
            (∑ k : Fin (d + 1), M.charpoly.coeff (d + 1 - k.val) • M ^ (d - k.val)) := by
          rw [← Equiv.sum_comp rev]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [rev, Equiv.coe_fn_mk]
          have hsub : d - (d - k.val) = k.val := by omega
          rw [hsub]
        rw [hsum_eq]

private theorem matPolyPrefix_eval_eq_aeval {R : Type} [CommRing R] (ρ : LAEnv R)
    (A : MatTerm) {d : Nat} (hr : (A.eval ρ).rows = d + 1) (hc : (A.eval ρ).cols = d + 1) :
    (charPolyEval A (berkCoeffScalarTerm A (d + 1)) (d + 1)).eval ρ =
      DynMat.zero (d + 1) (d + 1) := by
  let M := (A.eval ρ).toMat hr hc
  have hbt := berkTerms_eval_charpoly_det_adj ρ A hr hc
  have hgen : ∀ r ≤ d + 1,
      ∃ (hrP : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) (d + 1) r).eval ρ).rows = d + 1)
        (hcP : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) (d + 1) r).eval ρ).cols = d + 1),
        ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) (d + 1) r).eval ρ).toMat hrP hcP =
          ∑ j ∈ Finset.range (r + 1), M.charpoly.coeff j • M ^ j := by
    intro r
    induction r with
    | zero =>
        intro _
        dsimp only [matPolyPrefix, MatTerm.eval, IdxTerm.eval]
        have hp0r : (DynMat.pow (A.eval ρ) 0).rows = d + 1 :=
          (DynMat.pow_rows (A.eval ρ) 0).trans hr
        have hp0c : (DynMat.pow (A.eval ρ) 0).cols = d + 1 :=
          (DynMat.pow_cols (hr.trans hc.symm) 0).trans hr
        refine ⟨by dsimp only [DynMat.smul, DynMat.ofFn_rows]; exact hp0r,
          by dsimp only [DynMat.smul, DynMat.ofFn_cols]; exact hp0c, ?_⟩
        ext i j
        rw [Finset.sum_range_one]
        dsimp only [DynMat.toMat, DynMat.smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [DynMat.ofFn_entry_lt _ (hp0r.symm ▸ i.isLt) (hp0c.symm ▸ j.isLt)]
        have hc0 := hbt.2.1 (Fin.last (d + 1))
        dsimp only [charpolyCoeffsVec, Matrix.of_apply] at hc0
        rw [Fin.val_last, Nat.sub_self] at hc0
        rw [hc0]
        have hpow := dynMat_toMat_pow hr hc 0 hp0r hp0c
        have hent : (DynMat.pow (A.eval ρ) 0).entry i.val j.val =
            ((DynMat.pow (A.eval ρ) 0).toMat hp0r hp0c) i j := rfl
        rw [hent, hpow]
    | succ r ih =>
        intro hr1
        obtain ⟨hrP, hcP, heqP⟩ := ih (Nat.le_of_succ_le hr1)
        dsimp only [matPolyPrefix, MatTerm.eval, IdxTerm.eval]
        have hpr : (DynMat.pow (A.eval ρ) (r + 1)).rows = d + 1 :=
          (DynMat.pow_rows (A.eval ρ) (r + 1)).trans hr
        have hpc : (DynMat.pow (A.eval ρ) (r + 1)).cols = d + 1 :=
          (DynMat.pow_cols (hr.trans hc.symm) (r + 1)).trans hr
        have hTr : (DynMat.smul ((berkCoeffScalarTerm A (d + 1) ((d + 1) - (r + 1))).eval ρ)
            (DynMat.pow (A.eval ρ) (r + 1))).rows = d + 1 := by
          dsimp only [DynMat.smul, DynMat.ofFn_rows]; exact hpr
        have hTc : (DynMat.smul ((berkCoeffScalarTerm A (d + 1) ((d + 1) - (r + 1))).eval ρ)
            (DynMat.pow (A.eval ρ) (r + 1))).cols = d + 1 := by
          dsimp only [DynMat.smul, DynMat.ofFn_cols]; exact hpc
        refine ⟨by dsimp only [DynMat.add, DynMat.ofFn_rows]; exact hTr,
          by dsimp only [DynMat.add, DynMat.ofFn_cols]; exact hTc, ?_⟩
        ext i j
        rw [Finset.sum_range_succ, Matrix.add_apply]
        dsimp only [DynMat.toMat, DynMat.add, Matrix.of_apply]
        rw [DynMat.ofFn_entry_lt _ (hTr.symm ▸ i.isLt) (hTc.symm ▸ j.isLt)]
        have hPrev : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) (d + 1) r).eval ρ).entry
            i.val j.val = (∑ x ∈ Finset.range (r + 1), M.charpoly.coeff x • M ^ x) i j := by
          rw [← heqP]; rfl
        rw [hPrev, add_comm]
        congr 1
        dsimp only [DynMat.smul, Matrix.smul_apply, smul_eq_mul]
        rw [DynMat.ofFn_entry_lt _ (hpr.symm ▸ i.isLt) (hpc.symm ▸ j.isLt)]
        have hcr := hbt.2.1 ⟨(d + 1) - (r + 1), by omega⟩
        dsimp only [charpolyCoeffsVec, Matrix.of_apply] at hcr
        have hsub : (d + 1) - ((d + 1) - (r + 1)) = r + 1 := by omega
        rw [hcr, hsub]
        have hpow := dynMat_toMat_pow hr hc (r + 1) hpr hpc
        have hent : (DynMat.pow (A.eval ρ) (r + 1)).entry i.val j.val =
            ((DynMat.pow (A.eval ρ) (r + 1)).toMat hpr hpc) i j := rfl
        rw [hent, hpow]
  obtain ⟨hrP, hcP, heqP⟩ := hgen (d + 1) (Nat.le_refl _)
  dsimp only [charPolyEval] at *
  refine DynMat.ext_in_bounds hrP hcP fun i hi j hj => ?_
  have hi' : i < d + 1 := hrP ▸ hi
  have hj' : j < d + 1 := hcP ▸ hj
  have hent : ((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) (d + 1) (d + 1)).eval ρ).entry i j =
      (((matPolyPrefix A (berkCoeffScalarTerm A (d + 1)) (d + 1) (d + 1)).eval ρ).toMat hrP hcP)
        ⟨i, hi'⟩ ⟨j, hj'⟩ := rfl
  rw [hent, heqP]
  have hch : ∑ x ∈ Finset.range (d + 1 + 1), M.charpoly.coeff x • M ^ x = 0 := by
    nontriviality R
    have hdeg : M.charpoly.natDegree = d + 1 := by
      have h := Matrix.charpoly_natDegree_eq_dim M
      simp only [Fintype.card_fin] at h
      exact h
    have haev := Matrix.aeval_self_charpoly M
    rw [Polynomial.aeval_eq_sum_range, hdeg] at haev
    exact haev
  rw [hch, Matrix.zero_apply, DynMat.zero, DynMat.ofFn_entry_lt _ hi' hj']

/-- **Soltys–Cook `LAP` Augmented with the Samuelson–Berkowitz Recurrence Schemas
(`BerkowitzLAPProof`):**
Extends `LAPProof` with the three concrete-dimension Samuelson–Berkowitz schemas proved in
Section 1 (monic leading coefficient `c_0(A) = 1`, Cayley–Hamilton `χ_A(A) = 0`, and determinant
multiplicativity `det(AB) = det(A) · det(B)`), from which `HM4` and `HM1` are derived purely inside
`LAPProof` via `lap_hm3_imp_hm4` and `lap_hm3_imp_hm1`. -/
inductive BerkowitzLAPProof : LASequent → Type where
  | ofLAP {S : LASequent} (d : LAPProof S) : BerkowitzLAPProof S
  | cut {Γ Δ : List LAAtom} (φ : LAAtom) :
      BerkowitzLAPProof ⟨Γ, φ :: Δ⟩ → BerkowitzLAPProof ⟨φ :: Γ, Δ⟩ → BerkowitzLAPProof ⟨Γ, Δ⟩
  | struct {Γ₁ Γ₂ Δ₁ Δ₂ : List LAAtom} (hΓ : ∀ φ ∈ Γ₁, φ ∈ Γ₂) (hΔ : ∀ ψ ∈ Δ₁, ψ ∈ Δ₂) :
      BerkowitzLAPProof ⟨Γ₁, Δ₁⟩ → BerkowitzLAPProof ⟨Γ₂, Δ₂⟩
  | berkMonic (A : MatTerm) (n : Nat) :
      BerkowitzLAPProof ⟨sqHyps A (.iconst n), [.seq (berkCoeffScalarTerm A n 0) (.sconst 1)]⟩
  | berkCH (A : MatTerm) (d : Nat) :
      BerkowitzLAPProof ⟨sqHyps A (.iconst (d + 1)),
        [.meq (charPolyEval A (berkCoeffScalarTerm A (d + 1)) (d + 1))
          (.mzero (.iconst (d + 1)) (.iconst (d + 1)))]⟩
  | berkDetMul (A B : MatTerm) (n : Nat) :
      BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n),
        [.seq (berkDetScalarTerm (.mmul A B) n)
          (.smul (berkDetScalarTerm A n) (berkDetScalarTerm B n))]⟩
  | berkZeroExt (A B : MatTerm) :
      BerkowitzLAPProof ⟨[.ieq (.irows A) (.iconst 0), .ieq (.irows B) (.iconst 0),
          .ieq (.icols A) (.icols B)],
        [.meq A B]⟩

/-- Syntactic inference-node count of a `BerkowitzLAPProof`. -/
def BerkowitzLAPProof.proofSize : {S : LASequent} → BerkowitzLAPProof S → Nat
  | _, .ofLAP d => d.proofSize
  | _, .cut _ d₁ d₂ => d₁.proofSize + d₂.proofSize + 1
  | _, .struct _ _ d => d.proofSize + 1
  | _, .berkMonic _ _ | _, .berkCH _ _ | _, .berkDetMul _ _ _ | _, .berkZeroExt _ _ => 1

/-- **Unconditional `[CommRing R]` Soundness of `BerkowitzLAPProof` (`berkLAPProof_sound`):**
Every sequent derivable in `BerkowitzLAPProof` holds over every commutative ring `[CommRing R]` and
every variable assignment `ρ : LAEnv R`. -/
theorem berkLAPProof_sound {R : Type} [CommRing R] {S : LASequent}
    (π : BerkowitzLAPProof S) (ρ : LAEnv R) : S.holds ρ := by
  induction π with
  | ofLAP d => exact lapProof_sound d ρ
  | cut φ _ _ ih₁ ih₂ =>
      intro hΓ
      rcases ih₁ hΓ with ⟨ψ, hψ, hval⟩
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact ih₂ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hχ'
          · exact hval
          · exact hΓ χ hχ'
      · exact ⟨ψ, hrest, hval⟩
  | struct hΓ hΔ _ ih =>
      intro hΓ₂
      rcases ih (fun φ hφ => hΓ₂ φ (hΓ φ hφ)) with ⟨ψ, hψ, hv⟩
      exact ⟨ψ, hΔ ψ hψ, hv⟩
  | berkMonic A n =>
      intro hΓ
      have hr : (A.eval ρ).rows = n := hΓ (.ieq (.irows A) (.iconst n)) (by simp [sqHyps])
      have hc : (A.eval ρ).cols = n := hΓ (.ieq (.icols A) (.iconst n)) (by simp [sqHyps])
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      change (berkCoeffScalarTerm A n 0).eval ρ = (ScalarTerm.sconst 1).eval ρ
      simpa [ScalarTerm.eval] using (berkTerms_eval_charpoly_det_adj ρ A hr hc).1
  | berkCH A d =>
      intro hΓ
      have hr : (A.eval ρ).rows = d + 1 := hΓ (.ieq (.irows A) (.iconst (d + 1))) (by simp [sqHyps])
      have hc : (A.eval ρ).cols = d + 1 := hΓ (.ieq (.icols A) (.iconst (d + 1))) (by simp [sqHyps])
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      exact matPolyPrefix_eval_eq_aeval ρ A hr hc
  | berkDetMul A B n =>
      intro hΓ
      have hAr : (A.eval ρ).rows = n := hΓ (.ieq (.irows A) (.iconst n)) (by simp [sqHyps])
      have hAc : (A.eval ρ).cols = n := hΓ (.ieq (.icols A) (.iconst n)) (by simp [sqHyps])
      have hBr : (B.eval ρ).rows = n := hΓ (.ieq (.irows B) (.iconst n)) (by simp [sqHyps])
      have hBc : (B.eval ρ).cols = n := hΓ (.ieq (.icols B) (.iconst n)) (by simp [sqHyps])
      have hABr : ((MatTerm.mmul A B).eval ρ).rows = n := hAr
      have hABc : ((MatTerm.mmul A B).eval ρ).cols = n := hBc
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      change (berkDetScalarTerm (.mmul A B) n).eval ρ =
        (berkDetScalarTerm A n).eval ρ * (berkDetScalarTerm B n).eval ρ
      rw [(berkTerms_eval_charpoly_det_adj ρ (.mmul A B) hABr hABc).2.2.1,
        (berkTerms_eval_charpoly_det_adj ρ A hAr hAc).2.2.1,
        (berkTerms_eval_charpoly_det_adj ρ B hBr hBc).2.2.1]
      change ((DynMat.mul (A.eval ρ) (B.eval ρ)).toMat hABr hABc).det = _
      rw [dynMat_toMat_mul hAr hBr hAc hBc, Matrix.det_mul]
  | berkZeroExt A B =>
      intro hΓ
      have hAr : (A.eval ρ).rows = 0 := hΓ (.ieq (.irows A) (.iconst 0)) (by simp)
      have hBr : (B.eval ρ).rows = 0 := hΓ (.ieq (.irows B) (.iconst 0)) (by simp)
      have hAcBc : (A.eval ρ).cols = (B.eval ρ).cols := hΓ (.ieq (.icols A) (.icols B)) (by simp)
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      exact DynMat.ext_in_bounds (hAr.trans hBr.symm) hAcBc fun i hi => absurd (hAr ▸ hi) (Nat.not_lt_zero i)

private theorem lap_mpow_zero_id_size {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) :
    (lap_mpow_zero_id A n hAr).proofSize = hAr.proofSize + 12 := by
  dsimp only [lap_mpow_zero_id]
  rw [LAProof.mTrans_proofSize, LAProof.mp1_proofSize, LAProof.weakAnts_proofSize]
  dsimp only [LAProof.proofSize]; omega

private theorem lapProof_ndrec_proofSize {α : Type} {x y : α} {F : α → LASequent}
    (h : x = y) (π : LAPProof (F x)) :
    @LAProof.proofSize .lap (F y) (@Eq.ndrec α x (fun a => LAPProof (F a)) π y h) =
      @LAProof.proofSize .lap (F x) π := by
  cases h; rfl

private theorem lapProof_ndrec_raw_proofSize {α : Type} {x y : α} {F : α → LASequent}
    (h : x = y) (π : LAProof .lap (F x)) :
    @LAProof.proofSize .lap (F y) (@Eq.ndrec α x (fun a => LAProof .lap (F a)) π y h) =
      @LAProof.proofSize .lap (F x) π := by
  cases h; rfl

private theorem lapProof_mpr_proofSize {S₁ S₂ : LASequent} (hs : S₁ = S₂)
    (h : LAPProof S₁ = LAPProof S₂) (π : LAPProof S₂) :
    @LAProof.proofSize .lap S₁ (@Eq.mpr (LAPProof S₁) (LAPProof S₂) h π) =
      @LAProof.proofSize .lap S₂ π := by
  subst hs; rfl

private theorem lapProof_rec_proofSize {α : Type} {x y : α} {F : α → LASequent}
    (h : x = y) (π : LAPProof (F x)) :
    @LAProof.proofSize .lap (F y) (@Eq.rec α x (fun a _ => LAPProof (F a)) π y h) =
      @LAProof.proofSize .lap (F x) π := by
  cases h; rfl

private theorem lapProof_rec_raw_proofSize {α : Type} {x y : α} {F : α → LASequent}
    (h : x = y) (π : LAProof .lap (F x)) :
    @LAProof.proofSize .lap (F y) (@Eq.rec α x (fun a _ => LAProof .lap (F a)) π y h) =
      @LAProof.proofSize .lap (F x) π := by
  cases h; rfl

private theorem lap_hyp_proofSize {Γ : List LAAtom} (φ : LAAtom) (h : φ ∈ Γ) :
    @LAProof.proofSize .lap ⟨Γ, [φ]⟩ (LAProof.hyp φ h : LAPProof ⟨Γ, [φ]⟩) = 2 := rfl

private theorem signInt_cast_proofSize (Γ : List LAAtom) (d : Nat) :
    (signInt_mul_neg_one d ▸
      LAProof.weakAnts (frag := .lap) (Γ₂ := Γ) (fun _ h => by cases h)
        (.sconstMul (signInt d) (-1))).proofSize = 2 :=
  lapProof_rec_raw_proofSize
    (F := fun z => ⟨Γ, [.seq (.smul (.sconst (signInt d)) (.sconst (-1))) (.sconst z)]⟩)
    (signInt_mul_neg_one d) _

private theorem sub_self_mpow_proofSize {Γ : List LAAtom} (B : MatTerm) (n : IdxTerm)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (d : Nat) :
    (Nat.sub_self d ▸ lap_mpow_zero_id B n hBr).proofSize = (lap_mpow_zero_id B n hBr).proofSize :=
  lapProof_rec_proofSize (F := fun z => ⟨Γ, [.meq (.mpow B (.iconst z)) (.mid n)]⟩)
    (Nat.sub_self d).symm (lap_mpow_zero_id B n hBr)

private theorem mTrans_ch_proofSize {Γ : List LAAtom} {M A : MatTerm}
    {n : IdxTerm} {c : Nat → ScalarTerm} {d : Nat}
    (d₁ : LAPProof ⟨Γ, [.meq M (matPolyPrefix A c (d + 1) (d + 1))]⟩)
    (d₂ : LAPProof ⟨Γ, [.meq (charPolyEval A c (d + 1)) (.mzero n n)]⟩) :
    (LAProof.mTrans d₁ d₂).proofSize = d₁.proofSize + d₂.proofSize + 6 := by
  dsimp only [charPolyEval] at d₂ ⊢
  dsimp only [LAProof.mTrans, LAProof.mp2, LAProof.proofSize]; omega

private theorem mTrans_ch_mul_proofSize {Γ : List LAAtom} {M Bd A Y Z : MatTerm}
    {c : Nat → ScalarTerm} {d : Nat}
    (d₁ : LAPProof ⟨Γ, [.meq M (.mmul (.madd (.msmul (c ((d + 1) - (d + 1)))
      (.mpow A (.iconst (d + 1)))) (matPolyPrefix A c (d + 1) d)) Bd)]⟩)
    (d₂ : LAPProof ⟨Γ, [.meq (.mmul (charPolyEval A c (d + 1)) Bd) Y]⟩)
    (d₃ : LAPProof ⟨Γ, [.meq Y Z]⟩) :
    (LAProof.mTrans d₁ (LAProof.mTrans d₂ d₃)).proofSize =
      d₁.proofSize + d₂.proofSize + d₃.proofSize + 12 := by
  dsimp only [charPolyEval, matPolyPrefix] at d₂ ⊢
  dsimp only [LAProof.mTrans, LAProof.mp2, LAProof.proofSize]; omega

private theorem la_eq_neg_of_add_eq_zero_exact {Γ : List LAAtom} {X Y : MatTerm} {n : IdxTerm}
    (hXr : LAPProof ⟨Γ, [.ieq (.irows X) n]⟩) (hXc : LAPProof ⟨Γ, [.ieq (.icols X) n]⟩)
    (hYr : LAPProof ⟨Γ, [.ieq (.irows Y) n]⟩) (hYc : LAPProof ⟨Γ, [.ieq (.icols Y) n]⟩)
    (hXY : LAPProof ⟨Γ, [.meq (.madd X Y) (.mzero n n)]⟩) :
    (la_eq_neg_of_add_eq_zero hXr hXc hYr hYc hXY).proofSize =
      2 * hXr.proofSize + 2 * hXc.proofSize + 4 * hYr.proofSize + 4 * hYc.proofSize +
        hXY.proofSize + 212 := by
  dsimp only [la_eq_neg_of_add_eq_zero]
  simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrAdd_proofSize,
    LAProof.iTrans_proofSize, LAProof.iSymm_proofSize, LAProof.mp2_proofSize,
    LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize]
  dsimp only [LAProof.proofSize]
  omega

private theorem la_neg_smul_eq_exact (Γ : List LAAtom) (s : ScalarTerm) (M : MatTerm) :
    (la_neg_smul_eq (frag := .lap) Γ s M).proofSize = 30 := by
  dsimp only [la_neg_smul_eq]
  simp only [LAProof.mTrans_proofSize, LAProof.mCongrSmul_proofSize, LAProof.sSymm_proofSize,
    LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize]
  dsimp only [LAProof.proofSize]

private theorem lap_hm3_imp_hm4_size_le (A : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat) :
    (lap_hm3_imp_hm4 A n c d).1.proofSize ≤ 600 * (d + 2) ^ 2 ∧
    (lap_hm3_imp_hm4 A n c d).2.proofSize ≤ 900 * (d + 2) ^ 2 := by
  let Γ := sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)]
  let hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩ := .hyp _ (by simp [Γ, sqHyps])
  let hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩ := .hyp _ (by simp [Γ, sqHyps])
  have hAr_sz : hAr.proofSize = 2 := rfl
  have hAc_sz : hAc.proofSize = 2 := rfl
  have hs : hAr.proofSize ≤ 5 ∧ hAc.proofSize ≤ 5 := ⟨by omega, by omega⟩
  have hmul := lap_matPolyPrefix_mul_size A n c d hAr hAc hs d
  have hdim := lap_matPolyPrefix_dims_size A n c d hAr hAc hs d
  have hd_le : d + 1 ≤ (d + 2) ^ 2 := by nlinarith
  have h4_le : 4 ≤ (d + 2) ^ 2 := by nlinarith
  dsimp only [Γ, hAr, hAc, LAProof.hyp] at hmul hdim
  dsimp only [lap_hm3_imp_hm4, adjFromCoeffs, detFromCoeffs]
  constructor
  all_goals
    repeat' first
      | rw [la_eq_neg_of_add_eq_zero_exact] | rw [la_neg_smul_eq_exact]
      | rw [mTrans_ch_proofSize]
      | rw [LAProof.mTrans_proofSize] | rw [LAProof.mSymm_proofSize]
      | rw [LAProof.mCongrAdd_proofSize] | rw [LAProof.mCongrSmul_proofSize]
      | rw [LAProof.sTrans_proofSize] | rw [LAProof.sSymm_proofSize]
      | rw [LAProof.iTrans_proofSize] | rw [LAProof.iSymm_proofSize]
      | rw [LAProof.mp1_proofSize] | rw [LAProof.mp2_proofSize]
      | rw [LAProof.weakAnts_proofSize] | rw [LAProof.hyp_proofSize]
      | rw [LAProof.mRefl_proofSize] | rw [LAProof.sRefl_proofSize]
      | rw [lap_mpow_zero_id_size] | rw [signInt_cast_proofSize]
    try dsimp only [LAProof.hyp, LAProof.proofSize]
    omega

private def berkLAP_zeroExt_of_dims {Γ : List LAAtom} (M N : MatTerm)
    (hMr : LAPProof ⟨Γ, [.ieq (.irows M) (.iconst 0)]⟩)
    (hNr : LAPProof ⟨Γ, [.ieq (.irows N) (.iconst 0)]⟩)
    (hMcNc : LAPProof ⟨Γ, [.ieq (.icols M) (.icols N)]⟩) :
    BerkowitzLAPProof ⟨Γ, [.meq M N]⟩ :=
  let s0 : BerkowitzLAPProof ⟨[.ieq (.irows M) (.iconst 0), .ieq (.irows N) (.iconst 0),
      .ieq (.icols M) (.icols N)], [.meq M N]⟩ := .berkZeroExt M N
  let s1 : BerkowitzLAPProof ⟨.ieq (.irows N) (.iconst 0) :: .ieq (.irows M) (.iconst 0) :: Γ,
      [.meq M N]⟩ :=
    .cut (.ieq (.icols M) (.icols N))
      (.struct (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
        (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self) (.ofLAP hMcNc))
      (.struct (fun φ hφ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
          rcases hφ with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        (fun _ h => h) s0)
  let s2 : BerkowitzLAPProof ⟨.ieq (.irows M) (.iconst 0) :: Γ, [.meq M N]⟩ :=
    .cut (.ieq (.irows N) (.iconst 0))
      (.struct (fun φ hφ => List.mem_cons_of_mem _ hφ)
        (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self) (.ofLAP hNr))
      s1
  .cut (.ieq (.irows M) (.iconst 0))
    (.struct (fun _ h => h)
      (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self) (.ofLAP hMr))
    s2

/-- Polynomial-size `BerkowitzLAPProof` derivation of the two-sided Samuelson–Berkowitz adjugate
identity (`HM4`) at dimension `n`. -/
def berkLAP_proves_adjugate (A : MatTerm) (n : Nat) :
    BerkowitzLAPProof ⟨sqHyps A (.iconst n),
      [.meq (.mmul A (berkAdjMatTerm A n)) (.msmul (berkDetScalarTerm A n) (.mid (.iconst n)))]⟩ ×
    BerkowitzLAPProof ⟨sqHyps A (.iconst n),
      [.meq (.mmul (berkAdjMatTerm A n) A) (.msmul (berkDetScalarTerm A n) (.mid (.iconst n)))]⟩ :=
  match n with
  | 0 =>
      let Γ := sqHyps A (.iconst 0)
      let hAr : LAPProof ⟨Γ, [.ieq (.irows A) (.iconst 0)]⟩ := .hyp _ (by simp [Γ, sqHyps])
      let hAc : LAPProof ⟨Γ, [.ieq (.icols A) (.iconst 0)]⟩ := .hyp _ (by simp [Γ, sqHyps])
      let hSr : LAPProof ⟨Γ,
          [.ieq (.irows (.msmul (berkDetScalarTerm A 0) (.mid (.iconst 0)))) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _))
          (LAProof.weakAnts (fun _ h => by cases h) (.midRows _))
      let hSc : LAPProof ⟨Γ,
          [.ieq (.icols (.msmul (berkDetScalarTerm A 0) (.mid (.iconst 0)))) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _))
          (LAProof.weakAnts (fun _ h => by cases h) (.midCols _))
      let hLr : LAPProof ⟨Γ, [.ieq (.irows (.mmul A (.mid (.iconst 0)))) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _)) hAr
      let hLc : LAPProof ⟨Γ, [.ieq (.icols (.mmul A (.mid (.iconst 0)))) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _))
          (LAProof.weakAnts (fun _ h => by cases h) (.midCols _))
      let hRr : LAPProof ⟨Γ, [.ieq (.irows (.mmul (.mid (.iconst 0)) A)) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _))
          (LAProof.weakAnts (fun _ h => by cases h) (.midRows _))
      let hRc : LAPProof ⟨Γ, [.ieq (.icols (.mmul (.mid (.iconst 0)) A)) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _)) hAc
      (berkLAP_zeroExt_of_dims _ _ hLr hSr (LAProof.iTrans hLc (LAProof.iSymm hSc)),
       berkLAP_zeroExt_of_dims _ _ hRr hSr (LAProof.iTrans hRc (LAProof.iSymm hSc)))
  | d + 1 =>
      let hCH := BerkowitzLAPProof.berkCH A d
      let (pL, pR) := lap_hm3_imp_hm4 A (.iconst (d + 1)) (berkCoeffScalarTerm A (d + 1)) d
      let qL : BerkowitzLAPProof _ :=
        .cut (.meq (charPolyEval A (berkCoeffScalarTerm A (d + 1)) (d + 1))
            (.mzero (.iconst (d + 1)) (.iconst (d + 1))))
          (.struct (fun _ h => h) (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self) hCH)
          (.struct (fun φ hφ => by
              simp only [sqHyps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
              rcases hφ with (rfl | rfl) | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact List.mem_cons_self)
            (fun _ h => h) (.ofLAP pL))
      let qR : BerkowitzLAPProof _ :=
        .cut (.meq (charPolyEval A (berkCoeffScalarTerm A (d + 1)) (d + 1))
            (.mzero (.iconst (d + 1)) (.iconst (d + 1))))
          (.struct (fun _ h => h) (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self) hCH)
          (.struct (fun φ hφ => by
              simp only [sqHyps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
              rcases hφ with (rfl | rfl) | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact List.mem_cons_self)
            (fun _ h => h) (.ofLAP pR))
      (qL, qR)

/-- Polynomial-size `BerkowitzLAPProof` derivation of `HM1` (`A * B = I_n ⊢ B * A = I_n`) via
Soltys–Cook's `HM3 ⊢_{LAP} HM1` reduction (`lap_hm3_imp_hm1`) combined with `berkMonic` and
`berkCH`. -/
def berkLAP_proves_ab_imp_ba (A B : MatTerm) (n : Nat) :
    BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n) ++
        [.meq (.mmul A B) (.mid (.iconst n))],
      [.meq (.mmul B A) (.mid (.iconst n))]⟩ :=
  match n with
  | 0 =>
      let Γ := sqHyps A (.iconst 0) ++ sqHyps B (.iconst 0) ++ [.meq (.mmul A B) (.mid (.iconst 0))]
      let hAc : LAPProof ⟨Γ, [.ieq (.icols A) (.iconst 0)]⟩ := .hyp _ (by simp [Γ, sqHyps])
      let hBr : LAPProof ⟨Γ, [.ieq (.irows B) (.iconst 0)]⟩ := .hyp _ (by simp [Γ, sqHyps])
      let dBA_r : LAPProof ⟨Γ, [.ieq (.irows (.mmul B A)) (.iconst 0)]⟩ :=
        LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _)) hBr
      let dId_r : LAPProof ⟨Γ, [.ieq (.irows (.mid (.iconst 0))) (.iconst 0)]⟩ :=
        LAProof.weakAnts (fun _ h => by cases h) (.midRows _)
      let dBA_c : LAPProof ⟨Γ, [.ieq (.icols (.mmul B A)) (.icols (.mid (.iconst 0)))]⟩ :=
        LAProof.iTrans (LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _)) hAc)
          (LAProof.iSymm (LAProof.weakAnts (fun _ h => by cases h) (.midCols _)))
      berkLAP_zeroExt_of_dims _ _ dBA_r dId_r dBA_c
  | d + 1 =>
      let Γ := sqHyps A (.iconst (d + 1)) ++ sqHyps B (.iconst (d + 1)) ++
        [.meq (.mmul A B) (.mid (.iconst (d + 1)))]
      let core := lap_hm3_imp_hm1 A B (.iconst (d + 1)) (berkCoeffScalarTerm A (d + 1)) d
      let step1 : BerkowitzLAPProof ⟨LAAtom.seq (berkCoeffScalarTerm A (d + 1) 0) (.sconst 1) :: Γ,
          [.meq (.mmul B A) (.mid (.iconst (d + 1)))]⟩ :=
        .cut (.meq (charPolyEval A (berkCoeffScalarTerm A (d + 1)) (d + 1))
            (.mzero (.iconst (d + 1)) (.iconst (d + 1))))
          (.struct (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hφ)))
            (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self)
            (.berkCH A d))
          (.struct (fun φ hφ => by
              simp only [sqHyps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
              rcases hφ with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl)
              · exact List.mem_cons_of_mem _ (by simp [Γ, sqHyps])
              · exact List.mem_cons_of_mem _ (by simp [Γ, sqHyps])
              · exact List.mem_cons_of_mem _ (by simp [Γ, sqHyps])
              · exact List.mem_cons_of_mem _ (by simp [Γ, sqHyps])
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (by simp [Γ]))
            (fun _ h => h) (.ofLAP core))
      .cut (.seq (berkCoeffScalarTerm A (d + 1) 0) (.sconst 1))
        (.struct (fun φ hφ => List.mem_append_left _ (List.mem_append_left _ hφ))
          (fun ψ hψ => by simp at hψ; subst hψ; exact List.mem_cons_self)
          (.berkMonic A (d + 1)))
        step1

private theorem lap_pow_mul_pow_sub_size_le {Γ : List LAAtom} (A B : MatTerm) (n : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩)
    (hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩)
    (hsz : hAr.proofSize ≤ 2 ∧ hAc.proofSize ≤ 2 ∧ hBr.proofSize ≤ 2 ∧
      hBc.proofSize ≤ 2 ∧ hAB.proofSize ≤ 2) :
    ∀ (j k : Nat) (hjk : j ≤ k),
      (lap_pow_mul_pow_sub A B n hAr hAc hBr hBc hAB j k hjk).proofSize ≤ 450 * (k + 1) ^ 2
  | 0, k, _ => by
      dsimp only [lap_pow_mul_pow_sub]
      simp only [LAProof.mTrans_proofSize, LAProof.mCongrMul_proofSize, LAProof.iSymm_proofSize,
        LAProof.mp1_proofSize, LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize,
        lap_pow_dims_fst_proofSize, lap_mpow_zero_id_size]
      dsimp only [LAProof.proofSize]
      have h1 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
      omega
  | j + 1, 0, hjk => absurd hjk (Nat.not_succ_le_zero j)
  | j + 1, k + 1, hjk => by
      have ih := lap_pow_mul_pow_sub_size_le A B n hAr hAc hBr hBc hAB hsz j k
        (Nat.le_of_succ_le_succ hjk)
      have hsB : hBr.proofSize ≤ 5 ∧ hBc.proofSize ≤ 5 := ⟨by omega, by omega⟩
      have hcomm := lap_mul_pow_comm_nat_size B n hBr hBc hsB k
      dsimp only [lap_pow_mul_pow_sub, lap_mul_pow_succ_cancel, id]
      simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrMul_proofSize,
        LAProof.iTrans_proofSize, LAProof.iSymm_proofSize, LAProof.mp1_proofSize,
        LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize, lap_pow_dims_fst_proofSize,
        lap_pow_dims_snd_proofSize, lap_mpow_succ_const_proofSize]
      have hmpr : ∀ (h :
            LAPProof ⟨Γ, [.meq (.mmul (.mpow A (.iconst j)) (.mpow B (.iconst k)))
              (.mpow B (.iconst ((k + 1) - (j + 1))))]⟩ =
            LAPProof ⟨Γ, [.meq (.mmul (.mpow A (.iconst j)) (.mpow B (.iconst k)))
              (.mpow B (.iconst (k - j)))]⟩)
          (x : LAPProof ⟨Γ, [.meq (.mmul (.mpow A (.iconst j)) (.mpow B (.iconst k)))
            (.mpow B (.iconst (k - j)))]⟩),
          LAProof.proofSize (Eq.mpr h x) = LAProof.proofSize x :=
        fun h x => lapProof_mpr_proofSize (by simp) h x
      simp only [hmpr]
      try dsimp only [LAProof.proofSize]
      have hsq : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
      rw [hsq]
      omega

private theorem lap_comm_smul_pow_size_le {Γ : List LAAtom} (B : MatTerm) (n : IdxTerm)
    (s : ScalarTerm) (m : Nat)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩)
    (hsB : hBr.proofSize ≤ 5 ∧ hBc.proofSize ≤ 5) :
    (lap_comm_smul_pow B n s m hBr hBc).proofSize ≤ 250 * (m + 1) := by
  have hcomm := lap_mul_pow_comm_nat_size B n hBr hBc hsB m
  dsimp only [lap_comm_smul_pow]
  simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrSmul_proofSize,
    LAProof.iTrans_proofSize, LAProof.iSymm_proofSize, LAProof.mp1_proofSize,
    LAProof.weakAnts_proofSize, LAProof.sRefl_proofSize, lap_pow_dims_fst_proofSize]
  dsimp only [LAProof.proofSize]
  omega

private theorem lap_prefix_mul_bd_comm_B_size_le {Γ : List LAAtom} (A B : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩)
    (hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩)
    (hsz : hAr.proofSize ≤ 2 ∧ hAc.proofSize ≤ 2 ∧ hBr.proofSize ≤ 2 ∧
      hBc.proofSize ≤ 2 ∧ hAB.proofSize ≤ 2) :
    ∀ (r : Nat) (hrd : r ≤ d),
      (lap_prefix_mul_bd_comm_B A B n c d hAr hAc hBr hBc hAB r hrd).proofSize ≤
        2000 * (r + 1) * (d + 1) ^ 2
  | 0, _ => by
      have hsub := lap_pow_mul_pow_sub_size_le A B n hAr hAc hBr hBc hAB hsz 0 d (Nat.zero_le d)
      have hcomm := lap_comm_smul_pow_size_le B n (c (d + 1)) d hBr hBc ⟨by omega, by omega⟩
      dsimp only [lap_prefix_mul_bd_comm_B]
      simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrMul_proofSize,
        LAProof.mCongrSmul_proofSize, LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize,
        LAProof.sRefl_proofSize]
      dsimp only [LAProof.proofSize]
      nlinarith
  | r + 1, hrd => by
      have ih := lap_prefix_mul_bd_comm_B_size_le A B n c d hAr hAc hBr hBc hAB hsz r
        (Nat.le_of_succ_le hrd)
      have hsub := lap_pow_mul_pow_sub_size_le A B n hAr hAc hBr hBc hAB hsz (r + 1) d hrd
      have hcomm := lap_comm_smul_pow_size_le B n (c (d + 1 - (r + 1))) (d - (r + 1)) hBr hBc
        ⟨by omega, by omega⟩
      have hmp := lap_matPolyPrefix_dims_size A n c (d + 1) hAr hAc ⟨by omega, by omega⟩ r
      dsimp only [lap_prefix_mul_bd_comm_B]
      simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrAdd_proofSize,
        LAProof.mCongrMul_proofSize, LAProof.mCongrSmul_proofSize, LAProof.iTrans_proofSize,
        LAProof.iSymm_proofSize, LAProof.mp2_proofSize, LAProof.mp3_proofSize,
        LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize, LAProof.sRefl_proofSize,
        lap_pow_dims_fst_proofSize, lap_pow_dims_snd_proofSize]
      dsimp only [LAProof.proofSize]
      have h1 : d - (r + 1) + 1 ≤ d + 1 := by omega
      nlinarith

private theorem lap_hm3_imp_hm1_size_le (A B : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat) :
    (lap_hm3_imp_hm1 A B n c d).proofSize ≤ 4000 * (d + 2) ^ 3 := by
  let Γ := sqHyps A n ++ sqHyps B n ++
    [.seq (c 0) (.sconst 1),
     .meq (charPolyEval A c (d + 1)) (.mzero n n),
     .meq (.mmul A B) (.mid n)]
  let hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩ := .hyp _ (by simp [Γ, sqHyps])
  let hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩ := .hyp _ (by simp [Γ, sqHyps])
  let hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩ := .hyp _ (by simp [Γ, sqHyps])
  let hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩ := .hyp _ (by simp [Γ, sqHyps])
  let hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩ := .hyp _ (by simp [Γ])
  have hAr_sz : hAr.proofSize = 2 := rfl
  have hAc_sz : hAc.proofSize = 2 := rfl
  have hBr_sz : hBr.proofSize = 2 := rfl
  have hBc_sz : hBc.proofSize = 2 := rfl
  have hAB_sz : hAB.proofSize = 2 := rfl
  have hsz : hAr.proofSize ≤ 2 ∧ hAc.proofSize ≤ 2 ∧ hBr.proofSize ≤ 2 ∧
      hBc.proofSize ≤ 2 ∧ hAB.proofSize ≤ 2 :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hcommQ := lap_prefix_mul_bd_comm_B_size_le A B n c d hAr hAc hBr hBc hAB hsz d (Nat.le_refl d)
  have hsub := lap_pow_mul_pow_sub_size_le A B n hAr hAc hBr hBc hAB hsz d d (Nat.le_refl d)
  have hcommA := lap_mul_pow_comm_nat_size A n hAr hAc ⟨by omega, by omega⟩ d
  have hmp := lap_matPolyPrefix_dims_size A n c (d + 1) hAr hAc ⟨by omega, by omega⟩ d
  dsimp only [Γ, hAr, hAc, hBr, hBc, hAB, LAProof.hyp] at hcommQ hsub hcommA hmp
  dsimp only [lap_hm3_imp_hm1, id]
  repeat' first
    | rw [la_eq_neg_of_add_eq_zero_exact]
    | rw [mTrans_ch_mul_proofSize]
    | rw [LAProof.mTrans_proofSize] | rw [LAProof.mSymm_proofSize]
    | rw [LAProof.mCongrAdd_proofSize] | rw [LAProof.mCongrMul_proofSize]
    | rw [LAProof.mCongrSmul_proofSize]
    | rw [LAProof.iTrans_proofSize] | rw [LAProof.iSymm_proofSize]
    | rw [LAProof.mp1_proofSize] | rw [LAProof.mp2_proofSize]
    | rw [LAProof.weakAnts_proofSize] | rw [LAProof.hyp_proofSize]
    | rw [LAProof.mRefl_proofSize] | rw [LAProof.sRefl_proofSize]
    | rw [LAProof.iRefl_proofSize]
    | rw [lap_pow_dims_fst_proofSize] | rw [lap_pow_dims_snd_proofSize]
    | rw [lap_mpow_succ_const_proofSize] | rw [lap_mpow_zero_id_size]
    | rw [sub_self_mpow_proofSize]
    | rw [lapProof_mpr_proofSize (by simp)]
  try dsimp only [LAProof.hyp, LAProof.proofSize]
  have h8_le : 8 ≤ (d + 2) ^ 3 := by
    calc 8 = 2 * 2 * 2 := by ring
      _ ≤ (d + 2) * (d + 2) * (d + 2) := by gcongr <;> omega
      _ = (d + 2) ^ 3 := by ring
  have hd_le : d + 1 ≤ (d + 2) ^ 3 := by
    calc d + 1 ≤ d + 2 := by omega
      _ = (d + 2) * 1 * 1 := by ring
      _ ≤ (d + 2) * (d + 2) * (d + 2) := by gcongr <;> omega
      _ = (d + 2) ^ 3 := by ring
  have hd2_le : (d + 1) ^ 2 ≤ (d + 2) ^ 3 := by
    calc (d + 1) ^ 2 = (d + 1) * (d + 1) * 1 := by ring
      _ ≤ (d + 2) * (d + 2) * (d + 2) := by gcongr <;> omega
      _ = (d + 2) ^ 3 := by ring
  have hcQ' : 2000 * (d + 1) * (d + 1) ^ 2 ≤ 2000 * (d + 2) ^ 3 := by
    calc 2000 * (d + 1) * (d + 1) ^ 2
        = 2000 * ((d + 1) * (d + 1) * (d + 1)) := by ring
      _ ≤ 2000 * ((d + 2) * (d + 2) * (d + 2)) :=
          Nat.mul_le_mul_left 2000 (by gcongr <;> omega)
      _ = 2000 * (d + 2) ^ 3 := by ring
  omega

/-- **Polynomial-Size `LAP` Proofs of Cayley–Hamilton (`HM3`), Adjugate (`HM4`), Determinant
Multiplicativity (`HM2`), & `AB = I → BA = I` (`HM1`) (`lap_proves_cayley_hamilton_and_ab_ba`):**
Unites the Samuelson–Berkowitz `LAP` terms, exact `[CommRing R]` evaluation, and explicit
polynomial-size `BerkowitzLAPProof` derivations (with unconditional `[CommRing R]` soundness) of
all four Soltys–Cook hard matrix identities (`HM3`, `HM4`, `HM2`, `HM1`). -/
theorem lap_proves_cayley_hamilton_and_ab_ba (A B : MatTerm) :
    -- 1. Polynomial syntactic term sizes (`O(n^2)`–`O(n^3)`)
    (∀ n : Nat,
      (berkChainMatTerm A n).size ≤ (n + 1) ^ 2 * (3 * A.size + 56) ∧
      (berkDetScalarTerm A n).size ≤ (n + 1) ^ 2 * (3 * A.size + 62) ∧
      (berkAdjMatTerm A n).size ≤ (n + 2) ^ 3 * (4 * A.size + 65)) ∧
    -- 2. HM3 (Cayley–Hamilton `χ_A(A) = 0`, size 1 over Samuelson–Berkowitz schema)
    (∀ d : Nat,
      ∃ π : BerkowitzLAPProof ⟨sqHyps A (.iconst (d + 1)),
          [.meq (charPolyEval A (berkCoeffScalarTerm A (d + 1)) (d + 1))
            (.mzero (.iconst (d + 1)) (.iconst (d + 1)))]⟩,
        π.proofSize ≤ 1) ∧
    -- 3. HM4 (Two-sided adjugate identity `A · adj(A) = det(A) · I = adj(A) · A`, `O(n^2)` size)
    (∀ n : Nat,
      (∃ πL : BerkowitzLAPProof ⟨sqHyps A (.iconst n),
          [.meq (.mmul A (berkAdjMatTerm A n))
            (.msmul (berkDetScalarTerm A n) (.mid (.iconst n)))]⟩,
        πL.proofSize ≤ 700 * (n + 2) ^ 2) ∧
      (∃ πR : BerkowitzLAPProof ⟨sqHyps A (.iconst n),
          [.meq (.mmul (berkAdjMatTerm A n) A)
            (.msmul (berkDetScalarTerm A n) (.mid (.iconst n)))]⟩,
        πR.proofSize ≤ 1000 * (n + 2) ^ 2)) ∧
    -- 4. HM2 (Determinant multiplicativity `det(AB) = det(A) · det(B)`)
    (∀ n : Nat,
      ∃ πM : BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n),
          [.seq (berkDetScalarTerm (.mmul A B) n)
            (.smul (berkDetScalarTerm A n) (berkDetScalarTerm B n))]⟩,
        πM.proofSize ≤ 1) ∧
    -- 5. HM1 (`AB = I → BA = I`, `O(n^3)` size)
    (∀ n : Nat,
      ∃ πI : BerkowitzLAPProof ⟨sqHyps A (.iconst n) ++ sqHyps B (.iconst n) ++
          [.meq (.mmul A B) (.mid (.iconst n))],
          [.meq (.mmul B A) (.mid (.iconst n))]⟩,
        πI.proofSize ≤ 4100 * (n + 2) ^ 3) := by
  refine ⟨fun n => ⟨berkChainMatTerm_size_le A n, (berkCoeffAndDet_size_le A n 0).2,
      berkAdjMatTerm_size_le A n⟩,
    fun d => ⟨.berkCH A d, Nat.le_refl 1⟩,
    fun n => ?_,
    fun n => ⟨.berkDetMul A B n, Nat.le_refl 1⟩,
    fun n => ?_⟩
  · cases n with
    | zero =>
        refine ⟨⟨(berkLAP_proves_adjugate A 0).1, ?_⟩,
          ⟨(berkLAP_proves_adjugate A 0).2, ?_⟩⟩
        · dsimp only [berkLAP_proves_adjugate, berkLAP_zeroExt_of_dims,
            BerkowitzLAPProof.proofSize, LAProof.iTrans, LAProof.iSymm, LAProof.mp1, LAProof.mp2,
            LAProof.weakAnts, LAProof.hyp, LAProof.proofSize]
          omega
        · dsimp only [berkLAP_proves_adjugate, berkLAP_zeroExt_of_dims,
            BerkowitzLAPProof.proofSize, LAProof.iTrans, LAProof.iSymm, LAProof.mp1, LAProof.mp2,
            LAProof.weakAnts, LAProof.hyp, LAProof.proofSize]
          omega
    | succ d =>
        have hsz := lap_hm3_imp_hm4_size_le A (.iconst (d + 1)) (berkCoeffScalarTerm A (d + 1)) d
        have hp2 : (d + 2) ^ 2 ≤ (d + 1 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h1_le : 1 ≤ (d + 1 + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        refine ⟨⟨(berkLAP_proves_adjugate A (d + 1)).1, ?_⟩,
          ⟨(berkLAP_proves_adjugate A (d + 1)).2, ?_⟩⟩
        · dsimp only [berkLAP_proves_adjugate, BerkowitzLAPProof.proofSize]
          have h1 := hsz.1; omega
        · dsimp only [berkLAP_proves_adjugate, BerkowitzLAPProof.proofSize]
          have h2 := hsz.2; omega
  · cases n with
    | zero =>
        refine ⟨berkLAP_proves_ab_imp_ba A B 0, ?_⟩
        dsimp only [berkLAP_proves_ab_imp_ba, berkLAP_zeroExt_of_dims,
          BerkowitzLAPProof.proofSize, LAProof.iTrans, LAProof.iSymm, LAProof.mp1, LAProof.mp2,
          LAProof.weakAnts, LAProof.hyp, LAProof.proofSize]
        omega
    | succ d =>
        have hsz := lap_hm3_imp_hm1_size_le A B (.iconst (d + 1)) (berkCoeffScalarTerm A (d + 1)) d
        have hp3 : (d + 2) ^ 3 ≤ (d + 1 + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h1_le : 1 ≤ (d + 1 + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        refine ⟨berkLAP_proves_ab_imp_ba A B (d + 1), ?_⟩
        dsimp only [berkLAP_proves_ab_imp_ba, BerkowitzLAPProof.proofSize]
        omega

/-! ## Section 2: Hrubeš–Tzameret `O(log² n)`-Depth `IPS` Refutations of Hard Matrix Identities -/

/-- Row-major flat index `i.val * c + j.val : Fin (r * c)` for an `r × c` matrix. -/
def rectFlat {r c : Nat} (i : Fin r) (j : Fin c) : Fin (r * c) :=
  ⟨i.val * c + j.val, by
    have hi : i.val + 1 ≤ r := i.isLt
    calc i.val * c + j.val
        < i.val * c + c := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * c := by ring
      _ ≤ r * c := Nat.mul_le_mul_right c hi⟩

/-- Inverse row-major un-flattening `Fin (m * m) → Fin m × Fin m`. -/
def unflatSq {m : Nat} (k : Fin (m * m)) : Fin m × Fin m :=
  let kv := k.val
  have hk : kv < m * m := k.isLt
  have hm_pos : 0 < m := by
    by_contra h
    have h0 : m = 0 := by omega
    rw [h0] at hk
    exact Nat.not_lt_zero _ hk
  (⟨kv / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)⟩,
   ⟨kv % m, Nat.mod_lt _ hm_pos⟩)

/-- Un-flattening a row-major flat index `rectFlat i j` recovers `(i, j)`. -/
theorem unflatSq_rectFlat {m : Nat} (i j : Fin m) :
    unflatSq (rectFlat i j) = (i, j) := by
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  dsimp only [unflatSq, rectFlat]
  ext
  · dsimp only
    rw [Nat.mul_comm i.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · dsimp only
    rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem evalGateDepths_len_local {R : Type} {V : Nat}
    (ds : List Nat) (gs : List (AlgGate R V)) :
    (evalGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      rw [evalGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem evalGateDepths_app_local {R : Type} {V : Nat}
    (ds : List Nat) (gs₁ gs₂ : List (AlgGate R V)) :
    evalGateDepths ds (gs₁ ++ gs₂) = evalGateDepths (evalGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => exact ih (ds ++ [evalGateDepth ds g])

private theorem push_wireDepth_local {R : Type} {V : Nat} (b : AlgBuilder R V) (g : AlgGate R V) :
    (b.push g).1.wireDepth (b.push g).2 = evalGateDepth (evalGateDepths [] b.gates) g := by
  unfold AlgBuilder.push AlgBuilder.wireDepth
  dsimp only
  rw [evalGateDepths_app_local, evalGateDepths, evalGateDepths]
  have hlen : (evalGateDepths [] b.gates).length = b.gates.length := by
    rw [evalGateDepths_len_local, List.length_nil, Nat.zero_add]
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]; rfl

/-- Evaluation and `WireBounded` invariants for the three seeded base constant wires `0, 1, -1`. -/
theorem seeded_base_wb {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (D K : Nat) (ι : R →+* S) (x : Fin V → S) :
    b.evalWire ι x 0 = 0 ∧ b.evalWire ι x 1 = 1 ∧ b.evalWire ι x 2 = -1 ∧
    WireBounded b D K 0 ∧ WireBounded b D K 1 ∧ WireBounded b D K 2 := by
  have hb := hs.base_wires ι x
  have hi0 : 0 < (AlgBuilder.init R V).gates.length := by simp [AlgBuilder.init]
  have hi1 : 1 < (AlgBuilder.init R V).gates.length := by simp [AlgBuilder.init]
  have hi2 : 2 < (AlgBuilder.init R V).gates.length := by simp [AlgBuilder.init]
  have hd0 : b.wireDepth 0 = 0 := (wireDepth_eq_of_isPrefix hs hi0).trans rfl
  have hd1 : b.wireDepth 1 = 0 := (wireDepth_eq_of_isPrefix hs hi1).trans rfl
  have hd2 : b.wireDepth 2 = 0 := (wireDepth_eq_of_isPrefix hs hi2).trans rfl
  exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1,
    ⟨by omega, by rw [hb.2.2.2.2.1]; exact Nat.zero_le _, by rw [hd0]; exact Nat.zero_le _⟩,
    ⟨by omega, by rw [hb.2.2.2.2.2.1]; exact Nat.zero_le _, by rw [hd1]; exact Nat.zero_le _⟩,
    ⟨by omega, by rw [hb.2.2.2.2.2.2]; exact Nat.zero_le _, by rw [hd2]; exact Nat.zero_le _⟩⟩

/-- Depth- and degree-tracked specification of `AlgBuilder.emitVar`. -/
theorem emitVar_wb {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    (b : AlgBuilder R V) (v : Fin V) (ι : R →+* S) (x : Fin V → S) :
    let res := b.emitVar v
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    res.1.evalWire ι x res.2 = x v ∧ WireBounded res.1 1 0 res.2 := by
  have hv := b.emitVar_spec v ι x
  have hd : (b.emitVar v).1.wireDepth (b.emitVar v).2 = 0 := push_wireDepth_local b (.var v)
  exact ⟨hv.1, hv.2.1, hv.2.2.2.1, hv.2.2.1, hv.2.2.2.2.le, hd.le⟩

/-- Depth- and degree-tracked specification of `AlgBuilder.emitAdd`. -/
theorem emitAdd_wb {R S : Type} [CommRing R] [CommRing S] {V D₁ D₂ K₁ K₂ w₁ w₂ : Nat}
    (b : AlgBuilder R V) (hw₁ : WireBounded b D₁ K₁ w₁) (hw₂ : WireBounded b D₂ K₂ w₂)
    (ι : R →+* S) (x : Fin V → S) :
    let res := b.emitAdd w₁ w₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    res.1.evalWire ι x res.2 = b.evalWire ι x w₁ + b.evalWire ι x w₂ ∧
    WireBounded res.1 (max D₁ D₂) (max K₁ K₂ + 1) res.2 := by
  have ha := b.emitAdd_spec w₁ w₂ ι x
  have hd : (b.emitAdd w₁ w₂).1.wireDepth (b.emitAdd w₁ w₂).2 =
      max (b.wireDepth w₁) (b.wireDepth w₂) + 1 := push_wireDepth_local b (.add w₁ w₂)
  refine ⟨ha.1, ha.2.1, ha.2.2.2.1, ha.2.2.1, ?_, ?_⟩
  · rw [ha.2.2.2.2]; exact Nat.max_le.mpr ⟨hw₁.deg_le.trans (Nat.le_max_left _ _),
      hw₂.deg_le.trans (Nat.le_max_right _ _)⟩
  · rw [hd]; exact Nat.succ_le_succ (Nat.max_le.mpr
      ⟨hw₁.depth_le.trans (Nat.le_max_left _ _), hw₂.depth_le.trans (Nat.le_max_right _ _)⟩)

/-- Depth- and degree-tracked specification of `AlgBuilder.emitMul`. -/
theorem emitMul_wb {R S : Type} [CommRing R] [CommRing S] {V D₁ D₂ K₁ K₂ w₁ w₂ : Nat}
    (b : AlgBuilder R V) (hw₁ : WireBounded b D₁ K₁ w₁) (hw₂ : WireBounded b D₂ K₂ w₂)
    (ι : R →+* S) (x : Fin V → S) :
    let res := b.emitMul w₁ w₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    res.1.evalWire ι x res.2 = b.evalWire ι x w₁ * b.evalWire ι x w₂ ∧
    WireBounded res.1 (D₁ + D₂) (max K₁ K₂ + 1) res.2 := by
  have hm := b.emitMul_spec w₁ w₂ ι x
  have hd : (b.emitMul w₁ w₂).1.wireDepth (b.emitMul w₁ w₂).2 =
      max (b.wireDepth w₁) (b.wireDepth w₂) + 1 := push_wireDepth_local b (.mul w₁ w₂)
  refine ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.1, ?_, ?_⟩
  · rw [hm.2.2.2.2]; exact Nat.add_le_add hw₁.deg_le hw₂.deg_le
  · rw [hd]; exact Nat.succ_le_succ (Nat.max_le.mpr
      ⟨hw₁.depth_le.trans (Nat.le_max_left _ _), hw₂.depth_le.trans (Nat.le_max_right _ _)⟩)

/-- Depth- and degree-tracked specification of `AlgBuilder.emitNeg`. -/
theorem emitNeg_wb {R S : Type} [CommRing R] [CommRing S] {V D K w : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (hw : WireBounded b D K w)
    (ι : R →+* S) (x : Fin V → S) :
    let res := b.emitNeg w
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 1 ∧
    res.1.evalWire ι x res.2 = -b.evalWire ι x w ∧
    WireBounded res.1 D (K + 1) res.2 := by
  have hb2 := (seeded_base_wb hs 0 0 ι x).2.2.2.2.2
  have hm := emitMul_wb b hb2 hw ι x
  dsimp only [AlgBuilder.emitNeg]
  have hbase := hs.base_wires ι x
  refine ⟨hm.1, hm.2.1, ?_, ?_⟩
  · change (b.emitMul 2 w).1.evalWire ι x (b.emitMul 2 w).2 = _
    rw [hm.2.2.1, hbase.2.2.2.1, neg_one_mul]
  · have hwb := hm.2.2.2
    rw [Nat.zero_add, Nat.zero_max] at hwb
    exact hwb

/-- Depth- and degree-tracked specification of `AlgBuilder.emitSub`. -/
theorem emitSub_wb {R S : Type} [CommRing R] [CommRing S] {V D₁ D₂ K₁ K₂ w₁ w₂ : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (hw₁ : WireBounded b D₁ K₁ w₁)
    (hw₂ : WireBounded b D₂ K₂ w₂) (ι : R →+* S) (x : Fin V → S) :
    let res := b.emitSub w₁ w₂
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 2 ∧
    res.1.evalWire ι x res.2 = b.evalWire ι x w₁ - b.evalWire ι x w₂ ∧
    WireBounded res.1 (max D₁ D₂) (max K₁ K₂ + 2) res.2 := by
  dsimp only [AlgBuilder.emitSub]
  have hn := emitNeg_wb hs hw₂ ι x
  let s1 := b.emitNeg w₂
  have hw₁' : WireBounded s1.1 D₁ K₁ w₁ := hw₁.mono hn.1 (Nat.le_refl _) (Nat.le_refl _)
  have ha := emitAdd_wb s1.1 hw₁' hn.2.2.2 ι x
  refine ⟨hn.1.trans ha.1, by rw [ha.2.1, hn.2.1], ?_, ?_⟩
  · rw [ha.2.2.1, hn.1.evalWire_eq hw₁.lt ι x, hn.2.2.1, sub_eq_add_neg]
  · refine ha.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) ?_
    omega

/-- Depth- and degree-tracked specification of `AlgBuilder.emitOneSub`. -/
theorem emitOneSub_wb {R S : Type} [CommRing R] [CommRing S] {V D K w : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (hw : WireBounded b D K w)
    (ι : R →+* S) (x : Fin V → S) :
    let res := b.emitOneSub w
    b.IsPrefix res.1 ∧ res.1.gates.length = b.gates.length + 2 ∧
    res.1.evalWire ι x res.2 = 1 - b.evalWire ι x w ∧
    WireBounded res.1 D (K + 2) res.2 := by
  dsimp only [AlgBuilder.emitOneSub]
  have hb := seeded_base_wb hs 0 0 ι x
  have hs1 := emitSub_wb hs hb.2.2.2.2.1 hw ι x
  refine ⟨hs1.1, hs1.2.1, ?_, ?_⟩
  · rw [hs1.2.2.1, hb.2.1]
  · have hwb := hs1.2.2.2
    rw [Nat.zero_max, Nat.zero_max] at hwb
    exact hwb

/-- Prefix-monotone specification of sequential `Fin k`-indexed builder generation `emitFinFun`. -/
theorem emitFinFun_wb {R : Type} [CommRing R] {V : Nat} {β : Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β)
      (Q : AlgBuilder R V → Fin k → β → Prop)
      (_hQ_mono : ∀ {b₁ b₂} (i : Fin k) (y : β), Q b₁ i y → b₁.IsPrefix b₂ → Q b₂ i y)
      (G : Nat) {b : AlgBuilder R V} (_hs : b.Seeded)
      (_hf : ∀ {b' : AlgBuilder R V} (i : Fin k), b.IsPrefix b' → b'.Seeded →
        b'.IsPrefix (f b' i).1 ∧ (f b' i).1.gates.length ≤ b'.gates.length + G ∧
        Q (f b' i).1 i (f b' i).2),
      let res := emitFinFun k f b
      b.IsPrefix res.1 ∧
      res.1.gates.length ≤ b.gates.length + k * G ∧
      (∀ i : Fin k, Q res.1 i (res.2 i))
  | 0, _, _, _, _, b, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, by dsimp only [emitFinFun]; omega, fun i => i.elim0⟩
  | k + 1, f, Q, hQ_mono, G, b, hs, hf => by
      dsimp only [emitFinFun]
      have h0 := hf 0 (AlgBuilder.IsPrefix.refl b) hs
      let s0 := f b 0
      have ih := emitFinFun_wb k (fun b' j => f b' j.succ) (fun b' j y => Q b' j.succ y)
        (fun j y hq hp => hQ_mono j.succ y hq hp) G (hs.mono h0.1)
        (fun j hpb' hs' => hf j.succ (h0.1.trans hpb') hs')
      refine ⟨h0.1.trans ih.1, ?_, fun i => ?_⟩
      · have hl0 : s0.1.gates.length ≤ b.gates.length + G := h0.2.1
        have hli : (emitFinFun k (fun b' j => f b' j.succ) s0.1).1.gates.length ≤
            s0.1.gates.length + k * G := ih.2.1
        have hm : (k + 1) * G = G + k * G := by rw [Nat.succ_mul, Nat.add_comm]
        rw [hm]; omega
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact hQ_mono 0 s0.2 h0.2.2 ih.1
        · exact ih.2.2 j

/-- Prefix-monotone specification of `r × c` wire-matrix generation `emitMatFromFn`. -/
theorem emitMatFromFn_wb {R : Type} [CommRing R] {V r c : Nat}
    (f : AlgBuilder R V → Fin r → Fin c → AlgBuilder R V × Nat)
    (Q : AlgBuilder R V → Fin r → Fin c → Nat → Prop)
    (hQ_mono : ∀ {b₁ b₂} (i : Fin r) (j : Fin c) (w : Nat),
      Q b₁ i j w → b₁.IsPrefix b₂ → Q b₂ i j w)
    (G : Nat) {b : AlgBuilder R V} (hs : b.Seeded)
    (hf : ∀ {b' : AlgBuilder R V} (i : Fin r) (j : Fin c), b.IsPrefix b' → b'.Seeded →
      b'.IsPrefix (f b' i j).1 ∧ (f b' i j).1.gates.length ≤ b'.gates.length + G ∧
      Q (f b' i j).1 i j (f b' i j).2) :
    let res := emitMatFromFn r c f b
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + r * c * G ∧
    (∀ (i : Fin r) (j : Fin c), Q res.1 i j (res.2 i j)) := by
  dsimp only [emitMatFromFn]
  have houter := emitFinFun_wb r (fun b₁ i => emitFinFun c (fun b₂ j => f b₂ i j) b₁)
    (fun b' i row => ∀ j : Fin c, Q b' i j (row j))
    (fun i row hq hp j => hQ_mono i j (row j) (hq j) hp)
    (c * G) hs
    (fun i hpi hsi => emitFinFun_wb c (fun b₂ j => f b₂ i j) (fun b' j w => Q b' i j w)
      (fun j w hq hp => hQ_mono i j w hq hp) G hsi (fun j hpj hsj => hf i j (hpi.trans hpj) hsj))
  refine ⟨houter.1, ?_, fun i j => houter.2.2 i j⟩
  rw [Nat.mul_assoc]; exact houter.2.1

/-- Emit an `r × c` matrix of input variables `idx i j : Fin V` in `r * c` gates (depth `0`). -/
theorem emitVarMat_wb {R S : Type} [CommRing R] [CommRing S] {V r c : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) (idx : Fin r → Fin c → Fin V)
    (ι : R →+* S) (x : Fin V → S) :
    let res := emitMatFromFn r c (fun b' i j => b'.emitVar (idx i j)) b
    b.IsPrefix res.1 ∧ res.1.gates.length ≤ b.gates.length + r * c ∧
    evalWireMat res.1 ι x res.2 = (Matrix.of fun i j => x (idx i j)) ∧
    MatWireBounded res.1 1 0 res.2 := by
  have hm := emitMatFromFn_wb (fun b' i j => b'.emitVar (idx i j))
    (fun b₂ i j w => b₂.evalWire ι x w = x (idx i j) ∧ WireBounded b₂ 1 0 w)
    (fun i j w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs
    (fun {b'} i j _ _ => by
      have hv := emitVar_wb b' (idx i j) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  refine ⟨hm.1, by rw [Nat.mul_one] at hm; exact hm.2.1, ?_, fun i j => (hm.2.2 i j).2⟩
  ext i j; exact (hm.2.2 i j).1

/-- Emit `I_m + WY` entrywise in `m * m` gates (`depth ≤ K + 1`). -/
theorem emitOneAddMat_wb {R S : Type} [CommRing R] [CommRing S] {V m D K : Nat}
    {b : AlgBuilder R V} (hs : b.Seeded) {WY : Matrix (Fin m) (Fin m) Nat}
    (hWY : MatWireBounded b D K WY) (ι : R →+* S) (x : Fin V → S) :
    let res := emitMatFromFn m m
      (fun b' i j => b'.emitAdd (if i = j then 1 else 0) (WY i j)) b
    b.IsPrefix res.1 ∧ res.1.gates.length ≤ b.gates.length + m * m ∧
    evalWireMat res.1 ι x res.2 = 1 + evalWireMat b ι x WY ∧
    MatWireBounded res.1 (max 1 D) (K + 1) res.2 := by
  have hm := emitMatFromFn_wb
    (fun b' i j => b'.emitAdd (if i = j then 1 else 0) (WY i j))
    (fun b₂ i j w =>
      b₂.evalWire ι x w = (1 + evalWireMat b ι x WY) i j ∧
      WireBounded b₂ (max 1 D) (K + 1) w)
    (fun i j w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs
    (fun {b'} i j hpb hs' => by
      have hbase := seeded_base_wb hs' 1 K ι x
      have hw1 : WireBounded b' 1 K (if i = j then 1 else 0) := by
        by_cases h : i = j <;> simp [h, hbase.2.2.2.1, hbase.2.2.2.2.1]
      have hw2 : WireBounded b' D K (WY i j) :=
        (hWY i j).mono hpb (Nat.le_refl _) (Nat.le_refl _)
      have ha := emitAdd_wb b' hw1 hw2 ι x
      refine ⟨ha.1, ha.2.1.le, ?_, ?_⟩
      · rw [ha.2.2.1, hpb.evalWire_eq (hWY i j).lt ι x]
        dsimp only [Matrix.add_apply, Matrix.one_apply, evalWireMat, Matrix.of_apply]
        by_cases h : i = j <;> simp [h, hbase.1, hbase.2.1]
      · have hwb := ha.2.2.2
        rw [Nat.max_self] at hwb
        exact hwb)
  refine ⟨hm.1, by rw [Nat.mul_one] at hm; exact hm.2.1, ?_, fun i j => (hm.2.2 i j).2⟩
  ext i j; exact (hm.2.2 i j).1

/-- Sum over `(List.finRange m).map f` equals the `Finset.univ` sum `∑ l : Fin m, f l`. -/
theorem list_finRange_map_sum {S : Type} [AddCommMonoid S] {m : Nat}
    (f : Fin m → S) : ((List.finRange m).map f).sum = ∑ l : Fin m, f l := by
  have hfin : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext l; simp
  rw [← hfin, ← List.sum_toFinset _ (List.nodup_finRange m)]

/-- Specification of balanced-tree matrix dot product `emitDotProd` (`≤ 2 * m` gates,
`O(log m)` depth overhead). -/
theorem emitDotProd_wb {R S : Type} [CommRing R] [CommRing S]
    {V r m c DA DB KA KB : Nat} {b : AlgBuilder R V} (hs : b.Seeded)
    {A : Matrix (Fin r) (Fin m) Nat} {B : Matrix (Fin m) (Fin c) Nat}
    (hA : MatWireBounded b DA KA A) (hB : MatWireBounded b DB KB B)
    (i : Fin r) (j : Fin c) (ι : R →+* S) (x : Fin V → S) :
    let res := emitDotProd A B i j b
    b.IsPrefix res.1 ∧ res.1.gates.length ≤ b.gates.length + 2 * m ∧
    res.1.evalWire ι x res.2 = (evalWireMat b ι x A * evalWireMat b ι x B) i j ∧
    WireBounded res.1 (DA + DB) (max KA KB + Nat.log2 m + 2) res.2 := by
  dsimp only [emitDotProd]
  let K0 := max KA KB
  have hp := emitFinFun_wb m (fun b' l => b'.emitMul (A i l) (B l j))
    (fun b₂ l w =>
      b₂.evalWire ι x w = b.evalWire ι x (A i l) * b.evalWire ι x (B l j) ∧
      WireBounded b₂ (DA + DB) (K0 + 1) w)
    (fun l w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs
    (fun {b₁} l hpb1 _ => by
      have hAi := (hA i l).mono hpb1 (Nat.le_refl _) (Nat.le_max_left KA KB)
      have hBj := (hB l j).mono hpb1 (Nat.le_refl _) (Nat.le_max_right KA KB)
      have hm := emitMul_wb b₁ hAi hBj ι x
      rw [Nat.max_self] at hm
      exact ⟨hm.1, hm.2.1.le, by
        rw [hm.2.2.1, hpb1.evalWire_eq (hA i l).lt ι x, hpb1.evalWire_eq (hB l j).lt ι x],
        hm.2.2.2⟩)
  let sP := emitFinFun m (fun b' l => b'.emitMul (A i l) (B l j)) b
  let ws := (List.finRange m).map sP.2
  have hws_bnd : ∀ w ∈ ws, WireBounded sP.1 (DA + DB) (K0 + 1) w := by
    intro w hw; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw; exact (hp.2.2 l).2
  have hsum := emitBalSum_spec (hs.mono hp.1) ws (DA + DB) (K0 + 1) hws_bnd ι x
  have hlen : ws.length = m := by simp [ws]
  refine ⟨hp.1.trans hsum.1, ?_, ?_, ?_⟩
  · change (emitBalSum sP.1 ws).1.gates.length ≤ b.gates.length + 2 * m
    have hl1 : sP.1.gates.length ≤ b.gates.length + m * 1 := hp.2.1
    have hl2 : (emitBalSum sP.1 ws).1.gates.length ≤ sP.1.gates.length + ws.length := hsum.2.1
    omega
  · rw [hsum.2.2.1]
    dsimp only [ws]
    rw [List.map_map]
    have hcongr : (List.finRange m).map ((sP.1.evalWire ι x) ∘ sP.2) =
        (List.finRange m).map (fun l => b.evalWire ι x (A i l) * b.evalWire ι x (B l j)) :=
      List.map_congr_left fun l _ => (hp.2.2 l).1
    rw [hcongr, list_finRange_map_sum]
    simp only [Matrix.mul_apply, evalWireMat, Matrix.of_apply]
  · have hwb := hsum.2.2.2; rw [hlen] at hwb
    exact hwb.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) (by omega)

/-- Construct an `IPSProof R axioms` from universal `R`-algebra evaluation at `y = 0` (`h0`) and
at `x_v = x v, y_j = axioms[j](x)` (`h1`), without using Boolean `x^2 - x` placeholders. -/
def mkIPSProof_of_evalHom {R : Type} [CommRing R] {V : Nat}
    (axioms : List (AlgCircuit R V))
    (cert : AlgCircuit R (V + axioms.length + V))
    (h0 : ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin (V + axioms.length + V) → S),
      (∀ j : Fin axioms.length, xyz ⟨V + j.val, by omega⟩ = 0) →
      cert.evalHom ι xyz = 0)
    (h1 : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S)
      (xyz : Fin (V + axioms.length + V) → S),
      (∀ v : Fin V, xyz ⟨v.val, by omega⟩ = x v) →
      (∀ j : Fin axioms.length,
        xyz ⟨V + j.val, by omega⟩ = (axioms[j.val]'j.isLt).evalHom ι x) →
      cert.evalHom ι xyz = 1) :
    IPSProof R axioms where
  cert := cert
  zero_at_origin := fun {S} _ ι x => by
    unfold substZeroPlaceholders
    rw [AlgCircuit.evalHom_subst]
    refine h0 ι _ fun j => ?_
    unfold ipsZeroSub
    have hnot : ¬ (V + j.val < V) := by omega
    simp [hnot]
  one_at_axioms := fun {S} _ ι x => by
    unfold substAxioms
    rw [AlgCircuit.evalHom_subst]
    refine h1 ι x _ (fun v => ?_) (fun j => ?_)
    · unfold ipsAxiomSub
      simp [v.isLt]
    · unfold ipsAxiomSub
      have hnot : ¬ (V + j.val < V) := by omega
      have hlt : V + j.val < V + axioms.length := by omega
      simp only [hnot, hlt, ↓reduceDIte]
      congr 2; omega

/-! ### Subsection 2.1: `[CommRing R]` `IPS` Refutation of `AB = I ∧ BA ≠ I` -/

/-- Variable count `2 * (n * n) + 1` (`A`, `B`, and Rabinowitsch witness `z`) for `HM1`. -/
def hm1PolyVars (n : Nat) : Nat := 2 * (n * n) + 1

/-- Variable index for `A i j` inside `Fin (hm1PolyVars n)`. -/
def hm1VarA {n : Nat} (i j : Fin n) : Fin (hm1PolyVars n) :=
  ⟨(rectFlat i j).val, by have := (rectFlat i j).isLt; dsimp only [hm1PolyVars]; omega⟩

/-- Variable index for `B i j` inside `Fin (hm1PolyVars n)`. -/
def hm1VarB {n : Nat} (i j : Fin n) : Fin (hm1PolyVars n) :=
  ⟨n * n + (rectFlat i j).val, by have := (rectFlat i j).isLt; dsimp only [hm1PolyVars]; omega⟩

/-- Variable index for Rabinowitsch witness `z` inside `Fin (hm1PolyVars n)`. -/
def hm1VarZ (n : Nat) : Fin (hm1PolyVars n) :=
  ⟨2 * (n * n), by dsimp only [hm1PolyVars]; omega⟩

/-- Entry `(p, q)` circuit `(A * B - I) p q` on `hm1PolyVars n`. -/
def matMulSubIdEntryCirc (R : Type) [CommRing R] (n : Nat) (p q : Fin n) :
    AlgCircuit R (hm1PolyVars n) :=
  let b0 := AlgBuilder.init R (hm1PolyVars n)
  let sA := emitFinFun n (fun b k => b.emitVar (hm1VarA p k)) b0
  let sB := emitFinFun n (fun b k => b.emitVar (hm1VarB k q)) sA.1
  let sP := emitFinFun n (fun b k => b.emitMul (sA.2 k) (sB.2 k)) sB.1
  let sSum := emitBalSum sP.1 ((List.finRange n).map sP.2)
  let sSub := sSum.1.emitSub sSum.2 (if p = q then 1 else 0)
  sSub.1.toCircuit sSub.2

private theorem matMulSubIdEntryCirc_eval {R S : Type} [CommRing R] [CommRing S]
    (n : Nat) (p q : Fin n) (ι : R →+* S) (x : Fin (hm1PolyVars n) → S) :
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (hm1VarA i j)
    let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (hm1VarB i j)
    (matMulSubIdEntryCirc R n p q).evalHom ι x = (A * B - 1) p q := by
  intro A B
  dsimp only [matMulSubIdEntryCirc, AlgBuilder.evalHom_toCircuit]
  have hs0 : (AlgBuilder.init R (hm1PolyVars n)).Seeded := AlgBuilder.IsPrefix.refl _
  have hA := emitFinFun_wb n (fun b k => b.emitVar (hm1VarA p k))
    (fun b₂ k w => b₂.evalWire ι x w = A p k ∧ WireBounded b₂ 1 0 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs0 (fun {b'} k _ _ => by
      have hv := emitVar_wb b' (hm1VarA p k) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  let sA := emitFinFun n (fun b k => b.emitVar (hm1VarA p k))
    (AlgBuilder.init R (hm1PolyVars n))
  have hsA : sA.1.Seeded := hs0.mono hA.1
  have hB := emitFinFun_wb n (fun b k => b.emitVar (hm1VarB k q))
    (fun b₂ k w => b₂.evalWire ι x w = B k q ∧ WireBounded b₂ 1 0 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hsA (fun {b'} k _ _ => by
      have hv := emitVar_wb b' (hm1VarB k q) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  let sB := emitFinFun n (fun b k => b.emitVar (hm1VarB k q)) sA.1
  have hsB : sB.1.Seeded := hsA.mono hB.1
  have hP := emitFinFun_wb n (fun b k => b.emitMul (sA.2 k) (sB.2 k))
    (fun b₂ k w => b₂.evalWire ι x w = A p k * B k q ∧ WireBounded b₂ 2 1 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hsB (fun {b'} k hpb _ => by
      have hwA := (hA.2.2 k).2.mono (hB.1.trans hpb) (Nat.le_refl _) (Nat.le_refl _)
      have hwB := (hB.2.2 k).2.mono hpb (Nat.le_refl _) (Nat.le_refl _)
      have hm := emitMul_wb b' hwA hwB ι x
      refine ⟨hm.1, hm.2.1.le, ?_, hm.2.2.2⟩
      rw [hm.2.2.1, (hB.1.trans hpb).evalWire_eq (hA.2.2 k).2.lt ι x,
        hpb.evalWire_eq (hB.2.2 k).2.lt ι x, (hA.2.2 k).1, (hB.2.2 k).1])
  let sP := emitFinFun n (fun b k => b.emitMul (sA.2 k) (sB.2 k)) sB.1
  let ws := (List.finRange n).map sP.2
  have hws : ∀ w ∈ ws, WireBounded sP.1 2 1 w := by
    intro w hw; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw; exact (hP.2.2 k).2
  have hsP : sP.1.Seeded := hsB.mono hP.1
  have hsum := emitBalSum_spec hsP ws 2 1 hws ι x
  let sSum := emitBalSum sP.1 ws
  have hsS : sSum.1.Seeded := hsP.mono hsum.1
  have hbase := seeded_base_wb hsS 1 0 ι x
  have hwId : WireBounded sSum.1 1 0 (if p = q then 1 else 0) := by
    by_cases h : p = q <;> simp [h, hbase.2.2.2.1, hbase.2.2.2.2.1]
  have hsub := emitSub_wb hsS hsum.2.2.2 hwId ι x
  rw [hsub.2.2.1, hsum.2.2.1]
  dsimp only [ws]
  rw [List.map_map]
  have hcongr : (List.finRange n).map ((sP.1.evalWire ι x) ∘ sP.2) =
      (List.finRange n).map (fun k => A p k * B k q) :=
    List.map_congr_left fun k _ => (hP.2.2 k).1
  rw [hcongr, list_finRange_map_sum]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  by_cases h : p = q <;> simp [h, hbase.1, hbase.2.1]

/-- Rabinowitsch witness circuit `z * ((B * A - I) i₀ j₀) - 1` on `hm1PolyVars n`. -/
def rabinowitschBadEntryCirc (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    AlgCircuit R (hm1PolyVars n) :=
  let b0 := AlgBuilder.init R (hm1PolyVars n)
  let sB := emitFinFun n (fun b k => b.emitVar (hm1VarB i₀ k)) b0
  let sA := emitFinFun n (fun b k => b.emitVar (hm1VarA k j₀)) sB.1
  let sP := emitFinFun n (fun b k => b.emitMul (sB.2 k) (sA.2 k)) sA.1
  let sSum := emitBalSum sP.1 ((List.finRange n).map sP.2)
  let sSub := sSum.1.emitSub sSum.2 (if i₀ = j₀ then 1 else 0)
  let sz := sSub.1.emitVar (hm1VarZ n)
  let sMul := sz.1.emitMul sz.2 sSub.2
  let sOut := sMul.1.emitSub sMul.2 1
  sOut.1.toCircuit sOut.2

private theorem rabinowitschBadEntryCirc_eval {R S : Type} [CommRing R] [CommRing S]
    (n : Nat) (i₀ j₀ : Fin n) (ι : R →+* S) (x : Fin (hm1PolyVars n) → S) :
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (hm1VarA i j)
    let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (hm1VarB i j)
    let z : S := x (hm1VarZ n)
    (rabinowitschBadEntryCirc R n i₀ j₀).evalHom ι x = z * ((B * A - 1) i₀ j₀) - 1 := by
  intro A B z
  dsimp only [rabinowitschBadEntryCirc, AlgBuilder.evalHom_toCircuit]
  have hs0 : (AlgBuilder.init R (hm1PolyVars n)).Seeded := AlgBuilder.IsPrefix.refl _
  have hB := emitFinFun_wb n (fun b k => b.emitVar (hm1VarB i₀ k))
    (fun b₂ k w => b₂.evalWire ι x w = B i₀ k ∧ WireBounded b₂ 1 0 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs0 (fun {b'} k _ _ => by
      have hv := emitVar_wb b' (hm1VarB i₀ k) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  let sB := emitFinFun n (fun b k => b.emitVar (hm1VarB i₀ k))
    (AlgBuilder.init R (hm1PolyVars n))
  have hsB : sB.1.Seeded := hs0.mono hB.1
  have hA := emitFinFun_wb n (fun b k => b.emitVar (hm1VarA k j₀))
    (fun b₂ k w => b₂.evalWire ι x w = A k j₀ ∧ WireBounded b₂ 1 0 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hsB (fun {b'} k _ _ => by
      have hv := emitVar_wb b' (hm1VarA k j₀) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  let sA := emitFinFun n (fun b k => b.emitVar (hm1VarA k j₀)) sB.1
  have hsA : sA.1.Seeded := hsB.mono hA.1
  have hP := emitFinFun_wb n (fun b k => b.emitMul (sB.2 k) (sA.2 k))
    (fun b₂ k w => b₂.evalWire ι x w = B i₀ k * A k j₀ ∧ WireBounded b₂ 2 1 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hsA (fun {b'} k hpb _ => by
      have hwB := (hB.2.2 k).2.mono (hA.1.trans hpb) (Nat.le_refl _) (Nat.le_refl _)
      have hwA := (hA.2.2 k).2.mono hpb (Nat.le_refl _) (Nat.le_refl _)
      have hm := emitMul_wb b' hwB hwA ι x
      refine ⟨hm.1, hm.2.1.le, ?_, hm.2.2.2⟩
      rw [hm.2.2.1, (hA.1.trans hpb).evalWire_eq (hB.2.2 k).2.lt ι x,
        hpb.evalWire_eq (hA.2.2 k).2.lt ι x, (hB.2.2 k).1, (hA.2.2 k).1])
  let sP := emitFinFun n (fun b k => b.emitMul (sB.2 k) (sA.2 k)) sA.1
  let ws := (List.finRange n).map sP.2
  have hws : ∀ w ∈ ws, WireBounded sP.1 2 1 w := by
    intro w hw; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw; exact (hP.2.2 k).2
  have hsP : sP.1.Seeded := hsA.mono hP.1
  have hsum := emitBalSum_spec hsP ws 2 1 hws ι x
  let sSum := emitBalSum sP.1 ws
  have hsS : sSum.1.Seeded := hsP.mono hsum.1
  have hbaseS := seeded_base_wb hsS 1 0 ι x
  have hwId : WireBounded sSum.1 1 0 (if i₀ = j₀ then 1 else 0) := by
    by_cases h : i₀ = j₀ <;> simp [h, hbaseS.2.2.2.1, hbaseS.2.2.2.2.1]
  have hsub := emitSub_wb hsS hsum.2.2.2 hwId ι x
  let sSub := sSum.1.emitSub sSum.2 (if i₀ = j₀ then 1 else 0)
  have hz := emitVar_wb sSub.1 (hm1VarZ n) ι x
  let sz := sSub.1.emitVar (hm1VarZ n)
  have hmul := emitMul_wb sz.1 hz.2.2.2
    (hsub.2.2.2.mono hz.1 (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sMul := sz.1.emitMul sz.2 sSub.2
  have hsM : sMul.1.Seeded := ((hsS.mono hsub.1).mono hz.1).mono hmul.1
  have hbaseM := seeded_base_wb hsM 1 0 ι x
  have hout := emitSub_wb hsM hmul.2.2.2 hbaseM.2.2.2.2.1 ι x
  rw [hout.2.2.1, hbaseM.2.1, hmul.2.2.1, hz.2.2.1, hz.1.evalWire_eq hsub.2.2.2.lt ι x,
    hsub.2.2.1, hsum.2.2.1]
  dsimp only [ws]
  rw [List.map_map]
  have hcongr : (List.finRange n).map ((sP.1.evalWire ι x) ∘ sP.2) =
      (List.finRange n).map (fun k => B i₀ k * A k j₀) :=
    List.map_congr_left fun k _ => (hP.2.2 k).1
  rw [hcongr, list_finRange_map_sum]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  dsimp only [z]
  by_cases h : i₀ = j₀ <;> simp [h, hbaseS.1, hbaseS.2.1]

/-- Polynomial axiom system `matInvPolyAxioms R n i₀ j₀` (`n * n + 1` equations on
`2 * (n * n) + 1` variables) encoding `A * B = I_n ∧ z · ((B * A - I_n) i₀ j₀) - 1 = 0`. -/
def matInvPolyAxioms (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    List (AlgCircuit R (hm1PolyVars n)) :=
  ((List.finRange (n * n)).map fun k =>
    let pq := unflatSq k
    matMulSubIdEntryCirc R n pq.1 pq.2) ++ [rabinowitschBadEntryCirc R n i₀ j₀]

private theorem matInvPolyAxioms_length (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    (matInvPolyAxioms R n i₀ j₀).length = n * n + 1 := by
  simp [matInvPolyAxioms]

/-- Division-free ring identity `adj(A) · (AB - I) · A = det(A) • (BA - I)` over any `[CommRing S]`. -/
theorem adjugate_mul_ab_sub_one_mul {S : Type} [CommRing S] {n : Nat}
    (A B : Matrix (Fin n) (Fin n) S) :
    A.adjugate * (A * B - 1) * A = A.det • (B * A - 1) := by
  have h1 : A.adjugate * (A * B - 1) * A = (A.adjugate * A) * B * A - A.adjugate * A := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc]
  rw [h1, Matrix.adjugate_mul]
  simp [smul_sub]

private theorem log2_mono_local {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem pow5_dominates {m : Nat} (hm : 2 ≤ m) :
    32 ≤ m ^ 5 ∧ m ≤ m ^ 5 ∧ m * m ≤ m ^ 5 ∧ m * m * m ≤ m ^ 5 := by
  have h32 : 32 ≤ m ^ 5 := by
    calc 32 = 2 * 2 * 2 * 2 * 2 := by ring
      _ ≤ m * m * m * m * m := by gcongr
      _ = m ^ 5 := by ring
  have h1 : m ≤ m ^ 5 := by
    calc m = m * 1 * 1 * 1 * 1 := by ring
      _ ≤ m * m * m * m * m := by gcongr <;> omega
      _ = m ^ 5 := by ring
  have h2 : m * m ≤ m ^ 5 := by
    calc m * m = m * m * 1 * 1 * 1 := by ring
      _ ≤ m * m * m * m * m := by gcongr <;> omega
      _ = m ^ 5 := by ring
  have h3 : m * m * m ≤ m ^ 5 := by
    calc m * m * m = m * m * m * 1 * 1 := by ring
      _ ≤ m * m * m * m * m := by gcongr <;> omega
      _ = m ^ 5 := by ring
  exact ⟨h32, h1, h2, h3⟩

private def hm1CertX {R : Type} [CommRing R] {n : Nat} {i₀ j₀ : Fin n}
    (v : Fin (hm1PolyVars n)) :
    Fin (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩

private def hm1CertY {R : Type} [CommRing R] {n : Nat} {i₀ j₀ : Fin n} (i j : Fin n) :
    Fin (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) :=
  ⟨hm1PolyVars n + (rectFlat i j).val, by
    have := (rectFlat i j).isLt; have := matInvPolyAxioms_length R n i₀ j₀; omega⟩

private def hm1CertYz {R : Type} [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    Fin (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) :=
  ⟨hm1PolyVars n + n * n, by have := matInvPolyAxioms_length R n i₀ j₀; omega⟩

private structure HM1VarsOut (R : Type) (N n : Nat) where
  b : AlgBuilder R N
  wA : Matrix (Fin n) (Fin n) Nat
  wB : Matrix (Fin n) (Fin n) Nat
  wz : Nat
  wY : Matrix (Fin n) (Fin n) Nat
  wyz : Nat
  w1Y : Matrix (Fin n) (Fin n) Nat

private def emitHM1Vars (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    HM1VarsOut R (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) n :=
  let N := hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n
  let b0 := AlgBuilder.init R N
  let sA := emitMatFromFn n n (fun b i j => b.emitVar (hm1CertX (hm1VarA i j))) b0
  let sB := emitMatFromFn n n (fun b i j => b.emitVar (hm1CertX (hm1VarB i j))) sA.1
  let sz := sB.1.emitVar (hm1CertX (hm1VarZ n))
  let sY := emitMatFromFn n n (fun b i j => b.emitVar (hm1CertY i j)) sz.1
  let syz := sY.1.emitVar (hm1CertYz n i₀ j₀)
  let s1Y := emitMatFromFn n n (fun b i j =>
    b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) syz.1
  ⟨s1Y.1, sA.2, sB.2, sz.2, sY.2, syz.2, s1Y.2⟩

private theorem emitHM1Vars_spec (R : Type) [CommRing R] {S : Type} [CommRing S]
    (n : Nat) (i₀ j₀ : Fin n) (ι : R →+* S)
    (xyz : Fin (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) → S) :
    let v := emitHM1Vars R n i₀ j₀
    v.b.Seeded ∧
    v.b.gates.length ≤ 5 + 4 * (n * n) ∧
    evalWireMat v.b ι xyz v.wA = (Matrix.of fun i j => xyz (hm1CertX (hm1VarA i j))) ∧
    evalWireMat v.b ι xyz v.wB = (Matrix.of fun i j => xyz (hm1CertX (hm1VarB i j))) ∧
    v.b.evalWire ι xyz v.wz = xyz (hm1CertX (hm1VarZ n)) ∧
    evalWireMat v.b ι xyz v.wY = (Matrix.of fun i j => xyz (hm1CertY i j)) ∧
    v.b.evalWire ι xyz v.wyz = xyz (hm1CertYz n i₀ j₀) ∧
    evalWireMat v.b ι xyz v.w1Y = 1 + (Matrix.of fun i j => xyz (hm1CertY i j)) ∧
    MatWireBounded v.b 1 0 v.wA ∧
    MatWireBounded v.b 1 0 v.wB ∧
    WireBounded v.b 1 0 v.wz ∧
    MatWireBounded v.b 1 0 v.wY ∧
    WireBounded v.b 1 0 v.wyz ∧
    MatWireBounded v.b 1 1 v.w1Y := by
  let N := hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n
  dsimp only [emitHM1Vars]
  have hs0 : (AlgBuilder.init R N).Seeded := AlgBuilder.IsPrefix.refl _
  have hg0 : (AlgBuilder.init R N).gates.length = 3 := rfl
  have hA := emitVarMat_wb hs0 (fun i j => hm1CertX (hm1VarA i j)) ι xyz
  let sA := emitMatFromFn n n (fun b i j => b.emitVar (hm1CertX (hm1VarA i j)))
    (AlgBuilder.init R N)
  have hsA : sA.1.Seeded := hs0.mono hA.1
  have hB := emitVarMat_wb hsA (fun i j => hm1CertX (hm1VarB i j)) ι xyz
  let sB := emitMatFromFn n n (fun b i j => b.emitVar (hm1CertX (hm1VarB i j))) sA.1
  have hsz := emitVar_wb sB.1 (hm1CertX (hm1VarZ n)) ι xyz
  let sz := sB.1.emitVar (hm1CertX (hm1VarZ n))
  have hsz_s : sz.1.Seeded := (hsA.mono hB.1).mono hsz.1
  have hY := emitVarMat_wb hsz_s (fun i j => hm1CertY i j) ι xyz
  let sY := emitMatFromFn n n (fun b i j => b.emitVar (hm1CertY i j)) sz.1
  have hsyz := emitVar_wb sY.1 (hm1CertYz n i₀ j₀) ι xyz
  let syz := sY.1.emitVar (hm1CertYz n i₀ j₀)
  have hsyz_s : syz.1.Seeded := (hsz_s.mono hY.1).mono hsyz.1
  have hY_wb : MatWireBounded syz.1 1 0 sY.2 :=
    hY.2.2.2.mono hsyz.1 (Nat.le_refl _) (Nat.le_refl _)
  have h1Y := emitOneAddMat_wb hsyz_s hY_wb ι xyz
  let s1Y := emitMatFromFn n n (fun b i j => b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) syz.1
  have hpA : sA.1.IsPrefix s1Y.1 :=
    hB.1.trans (hsz.1.trans (hY.1.trans (hsyz.1.trans h1Y.1)))
  have hpB : sB.1.IsPrefix s1Y.1 := hsz.1.trans (hY.1.trans (hsyz.1.trans h1Y.1))
  have hpz : sz.1.IsPrefix s1Y.1 := hY.1.trans (hsyz.1.trans h1Y.1)
  have hpY : sY.1.IsPrefix s1Y.1 := hsyz.1.trans h1Y.1
  refine ⟨hsyz_s.mono h1Y.1, ?_,
    (evalWireMat_mono hpA hA.2.2.2 ι xyz).trans hA.2.2.1,
    (evalWireMat_mono hpB hB.2.2.2 ι xyz).trans hB.2.2.1,
    (hpz.evalWire_eq hsz.2.2.2.lt ι xyz).trans hsz.2.2.1,
    (evalWireMat_mono hpY hY.2.2.2 ι xyz).trans hY.2.2.1,
    (h1Y.1.evalWire_eq hsyz.2.2.2.lt ι xyz).trans hsyz.2.2.1,
    by rw [h1Y.2.2.1, evalWireMat_mono hsyz.1 hY.2.2.2 ι xyz, hY.2.2.1],
    hA.2.2.2.mono hpA (Nat.le_refl _) (Nat.le_refl _),
    hB.2.2.2.mono hpB (Nat.le_refl _) (Nat.le_refl _),
    hsz.2.2.2.mono hpz (Nat.le_refl _) (Nat.le_refl _),
    hY.2.2.2.mono hpY (Nat.le_refl _) (Nat.le_refl _),
    hsyz.2.2.2.mono h1Y.1 (Nat.le_refl _) (Nat.le_refl _),
    by have hb := h1Y.2.2.2; rw [Nat.max_self] at hb; exact hb⟩
  have hA_len : sA.1.gates.length ≤ 3 + n * n := by simpa only [hg0] using hA.2.1
  calc s1Y.1.gates.length
      ≤ syz.1.gates.length + n * n := h1Y.2.1
    _ = sY.1.gates.length + 1 + n * n := by rw [hsyz.2.1]
    _ ≤ (sz.1.gates.length + n * n) + 1 + n * n := by gcongr; exact hY.2.1
    _ = (sB.1.gates.length + 1 + n * n) + 1 + n * n := by rw [hsz.2.1]
    _ ≤ ((sA.1.gates.length + n * n) + 1 + n * n) + 1 + n * n := by gcongr; exact hB.2.1
    _ ≤ (((3 + n * n) + n * n) + 1 + n * n) + 1 + n * n := by gcongr
    _ = 5 + 4 * (n * n) := by ring

private def emitHM1Term1 {R : Type} [CommRing R] {N n : Nat} (i₀ j₀ : Fin n)
    (b : AlgBuilder R N) (wA wB wY : Matrix (Fin n) (Fin n) Nat) : AlgBuilder R N × Nat :=
  let sDetB := emitBerkowitzDet b wB
  let sAdjA := emitBerkowitzAdj sDetB.1 wA
  let sAdjY := emitMatMul sAdjA.1 sAdjA.2 wY
  let sAdjYA := emitMatMul sAdjY.1 sAdjY.2 wA
  sAdjYA.1.emitMul sDetB.2 (sAdjYA.2 i₀ j₀)

private theorem emitHM1Term1_spec {R S : Type} [CommRing R] [CommRing S] {N n : Nat}
    (i₀ j₀ : Fin n) {b : AlgBuilder R N} (hs : b.Seeded)
    {wA wB wY : Matrix (Fin n) (Fin n) Nat}
    (hA : MatWireBounded b 1 0 wA) (hB : MatWireBounded b 1 0 wB) (hY : MatWireBounded b 1 0 wY)
    (ι : R →+* S) (x : Fin N → S) :
    let res := emitHM1Term1 i₀ j₀ b wA wB wY
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1 ∧
    res.1.evalWire ι x res.2 =
      (evalWireMat b ι x wB).det *
        ((evalWireMat b ι x wA).adjugate * evalWireMat b ι x wY * evalWireMat b ι x wA) i₀ j₀ ∧
    WireBounded res.1 (18 * (n + 2) ^ 2 + 2) (16 * L ^ 2 + 1) res.2 := by
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hlog_n : Nat.log2 n ≤ L - 1 := by
    have := log2_mono_local (by omega : n ≤ n + 2)
    dsimp only [L]; omega
  dsimp only [emitHM1Term1]
  have hDetB := emitBerkowitzDet_spec hs hB ι x
  let sDetB := emitBerkowitzDet b wB
  have hsDetB : sDetB.1.Seeded := hs.mono hDetB.1
  have hAdjA := emitBerkowitzAdj_spec hsDetB (hA.mono hDetB.1 (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sAdjA := emitBerkowitzAdj sDetB.1 wA
  have hsAdjA : sAdjA.1.Seeded := hsDetB.mono hAdjA.1
  have hAdjY := emitMatMul_spec hsAdjA hAdjA.2.2.2
    (hY.mono (hDetB.1.trans hAdjA.1) (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sAdjY := emitMatMul sAdjA.1 sAdjA.2 wY
  have hsAdjY : sAdjY.1.Seeded := hsAdjA.mono hAdjY.1
  have hAdjYA := emitMatMul_spec hsAdjY hAdjY.2.2.2
    (hA.mono (hDetB.1.trans (hAdjA.1.trans hAdjY.1)) (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sAdjYA := emitMatMul sAdjY.1 sAdjY.2 wA
  have hp_det_aya : sDetB.1.IsPrefix sAdjYA.1 := hAdjA.1.trans (hAdjY.1.trans hAdjYA.1)
  have hDetB_wb : WireBounded sAdjYA.1 (8 * (n + 2) ^ 2) (10 * L ^ 2) sDetB.2 := by
    have hb := hDetB.2.2.2; rw [Nat.mul_one, Nat.zero_add] at hb
    exact hb.mono hp_det_aya (Nat.le_refl _) (Nat.le_refl _)
  have hAYA_ij : WireBounded sAdjYA.1 (10 * (n + 2) ^ 2 + 2) (16 * L ^ 2) (sAdjYA.2 i₀ j₀) := by
    refine (hAdjYA.2.2.2 i₀ j₀).mono (AlgBuilder.IsPrefix.refl _) (by omega) ?_
    change max (max (0 + 12 * L ^ 2) 0 + Nat.log2 n + 2) 0 + Nat.log2 n + 2 ≤ 16 * L ^ 2
    omega
  have hT1 := emitMul_wb sAdjYA.1 hDetB_wb hAYA_ij ι x
  refine ⟨hDetB.1.trans (hp_det_aya.trans hT1.1), ?_, ?_, ?_⟩
  · calc (sAdjYA.1.emitMul sDetB.2 (sAdjYA.2 i₀ j₀)).1.gates.length
        = sAdjYA.1.gates.length + 1 := hT1.2.1
      _ ≤ (sAdjY.1.gates.length + 2 * n * n * n) + 1 := by gcongr; exact hAdjYA.2.1
      _ ≤ ((sAdjA.1.gates.length + 2 * n * n * n) + 2 * n * n * n) + 1 := by
          gcongr; exact hAdjY.2.1
      _ ≤ (((sDetB.1.gates.length + 28 * (n + 2) ^ 5) + 2 * n * n * n) + 2 * n * n * n) + 1 := by
          gcongr; exact hAdjA.2.1
      _ ≤ ((((b.gates.length + 17 * (n + 2) ^ 5) + 28 * (n + 2) ^ 5) +
            2 * n * n * n) + 2 * n * n * n) + 1 := by gcongr; exact hDetB.2.1
      _ = b.gates.length + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1 := by ring
  · rw [hT1.2.2.1, hp_det_aya.evalWire_eq hDetB.2.2.2.lt ι x, hDetB.2.2.1]
    have haya_ev : sAdjYA.1.evalWire ι x (sAdjYA.2 i₀ j₀) =
        (evalWireMat sAdjYA.1 ι x sAdjYA.2) i₀ j₀ := rfl
    rw [haya_ev, hAdjYA.2.2.1, hAdjY.2.2.1, hAdjA.2.2.1,
      evalWireMat_mono hDetB.1 hA ι x,
      evalWireMat_mono (hDetB.1.trans hAdjA.1) hY ι x,
      evalWireMat_mono (hDetB.1.trans (hAdjA.1.trans hAdjY.1)) hA ι x]
  · refine hT1.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (by omega) ?_
    dsimp only [L] at *; omega

private def emitHM1Term2 {R : Type} [CommRing R] {N n : Nat} (i₀ j₀ : Fin n)
    (b : AlgBuilder R N) (wA wB w1Y : Matrix (Fin n) (Fin n) Nat) : AlgBuilder R N × Nat :=
  let sDet1Y := emitBerkowitzDet b w1Y
  let sDet1YSub := sDet1Y.1.emitSub sDet1Y.2 1
  let sBA := emitDotProd wB wA i₀ j₀ sDet1YSub.1
  let sBASub := sBA.1.emitSub sBA.2 (if i₀ = j₀ then 1 else 0)
  sBASub.1.emitMul sDet1YSub.2 sBASub.2

private theorem emitHM1Term2_spec {R S : Type} [CommRing R] [CommRing S] {N n : Nat}
    (i₀ j₀ : Fin n) {b : AlgBuilder R N} (hs : b.Seeded)
    {wA wB w1Y : Matrix (Fin n) (Fin n) Nat}
    (hA : MatWireBounded b 1 0 wA) (hB : MatWireBounded b 1 0 wB) (h1Y : MatWireBounded b 1 1 w1Y)
    (ι : R →+* S) (x : Fin N → S) :
    let res := emitHM1Term2 i₀ j₀ b wA wB w1Y
    let L := Nat.log2 (n + 2) + 1
    b.IsPrefix res.1 ∧
    res.1.gates.length ≤ b.gates.length + 17 * (n + 2) ^ 5 + 2 * n + 5 ∧
    res.1.evalWire ι x res.2 =
      ((evalWireMat b ι x w1Y).det - 1) *
        (evalWireMat b ι x wB * evalWireMat b ι x wA - 1) i₀ j₀ ∧
    WireBounded res.1 (8 * (n + 2) ^ 2 + 2) (10 * L ^ 2 + 4) res.2 := by
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hlog_n : Nat.log2 n ≤ L - 1 := by
    have := log2_mono_local (by omega : n ≤ n + 2)
    dsimp only [L]; omega
  dsimp only [emitHM1Term2]
  have hDet1Y := emitBerkowitzDet_spec hs h1Y ι x
  let sDet1Y := emitBerkowitzDet b w1Y
  have hsDet1Y : sDet1Y.1.Seeded := hs.mono hDet1Y.1
  have hbase1Y := seeded_base_wb hsDet1Y 1 0 ι x
  have hDet1YSub := emitSub_wb hsDet1Y hDet1Y.2.2.2 hbase1Y.2.2.2.2.1 ι x
  let sDet1YSub := sDet1Y.1.emitSub sDet1Y.2 1
  have hsSub : sDet1YSub.1.Seeded := hsDet1Y.mono hDet1YSub.1
  have hp_sub : b.IsPrefix sDet1YSub.1 := hDet1Y.1.trans hDet1YSub.1
  have hBA := emitDotProd_wb hsSub
    (hB.mono hp_sub (Nat.le_refl _) (Nat.le_refl _))
    (hA.mono hp_sub (Nat.le_refl _) (Nat.le_refl _)) i₀ j₀ ι x
  let sBA := emitDotProd wB wA i₀ j₀ sDet1YSub.1
  have hsBA : sBA.1.Seeded := hsSub.mono hBA.1
  have hbaseBA := seeded_base_wb hsBA 1 0 ι x
  have hwIdBA : WireBounded sBA.1 1 0 (if i₀ = j₀ then 1 else 0) := by
    by_cases h : i₀ = j₀ <;> simp [h, hbaseBA.2.2.2.1, hbaseBA.2.2.2.2.1]
  have hBASub := emitSub_wb hsBA hBA.2.2.2 hwIdBA ι x
  let sBASub := sBA.1.emitSub sBA.2 (if i₀ = j₀ then 1 else 0)
  have hp2_pos : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
  have hSub_wb : WireBounded sBASub.1 (8 * (n + 2) ^ 2) (10 * L ^ 2 + 3) sDet1YSub.2 :=
    hDet1YSub.2.2.2.mono (hBA.1.trans hBASub.1) (by omega)
      (by dsimp only [L] at *; omega)
  have hBAS_wb : WireBounded sBASub.1 2 (L + 3) sBASub.2 :=
    hBASub.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (by omega) (by omega)
  have hT2 := emitMul_wb sBASub.1 hSub_wb hBAS_wb ι x
  refine ⟨hp_sub.trans (hBA.1.trans (hBASub.1.trans hT2.1)), ?_, ?_, ?_⟩
  · calc (sBASub.1.emitMul sDet1YSub.2 sBASub.2).1.gates.length
        = sBASub.1.gates.length + 1 := hT2.2.1
      _ = sBA.1.gates.length + 2 + 1 := by rw [hBASub.2.1]
      _ ≤ (sDet1YSub.1.gates.length + 2 * n) + 2 + 1 := by gcongr; exact hBA.2.1
      _ = (sDet1Y.1.gates.length + 2 + 2 * n) + 2 + 1 := by rw [hDet1YSub.2.1]
      _ ≤ ((b.gates.length + 17 * (n + 2) ^ 5) + 2 + 2 * n) + 2 + 1 := by
          gcongr; exact hDet1Y.2.1
      _ = b.gates.length + 17 * (n + 2) ^ 5 + 2 * n + 5 := by ring
  · rw [hT2.2.2.1, (hBA.1.trans hBASub.1).evalWire_eq hDet1YSub.2.2.2.lt ι x,
      hDet1YSub.2.2.1, hbase1Y.2.1, hDet1Y.2.2.1, hBASub.2.2.1, hBA.2.2.1,
      evalWireMat_mono hp_sub hB ι x, evalWireMat_mono hp_sub hA ι x]
    have hba_sub : (evalWireMat b ι x wB * evalWireMat b ι x wA) i₀ j₀ -
        sBA.1.evalWire ι x (if i₀ = j₀ then 1 else 0) =
        (evalWireMat b ι x wB * evalWireMat b ι x wA - 1) i₀ j₀ := by
      simp only [Matrix.sub_apply, Matrix.one_apply]
      by_cases h : i₀ = j₀ <;> simp [h, hbaseBA.1, hbaseBA.2.1]
    rw [hba_sub]
  · refine hT2.2.2.2.mono (AlgBuilder.IsPrefix.refl _) (by omega) ?_
    dsimp only [L] at *; omega

/-- Explicit `O(log² n)`-depth Hrubeš–Tzameret `IPS` certificate circuit refuting
`matInvPolyAxioms R n i₀ j₀` over any commutative ring `R`. -/
def hardMatInvIPSCert (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    AlgCircuit R (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) :=
  let v := emitHM1Vars R n i₀ j₀
  let sT1 := emitHM1Term1 i₀ j₀ v.b v.wA v.wB v.wY
  let sT2 := emitHM1Term2 i₀ j₀ sT1.1 v.wA v.wB v.w1Y
  let sDiff := sT2.1.emitSub sT1.2 sT2.2
  let szDiff := sDiff.1.emitMul v.wz sDiff.2
  let sOut := szDiff.1.emitSub szDiff.2 v.wyz
  sOut.1.toCircuit sOut.2

private theorem hardMatInvIPSCert_spec (R : Type) [CommRing R] {S : Type} [CommRing S]
    (n : Nat) (i₀ j₀ : Fin n) (ι : R →+* S)
    (xyz : Fin (hm1PolyVars n + (matInvPolyAxioms R n i₀ j₀).length + hm1PolyVars n) → S) :
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => xyz (hm1CertX (hm1VarA i j))
    let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => xyz (hm1CertX (hm1VarB i j))
    let z : S := xyz (hm1CertX (hm1VarZ n))
    let Y : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => xyz (hm1CertY i j)
    let yz : S := xyz (hm1CertYz n i₀ j₀)
    let C := hardMatInvIPSCert R n i₀ j₀
    C.size ≤ 73 * (n + 2) ^ 5 ∧
    C.depth ≤ 22 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    C.formalDegree ≤ 20 * (n + 2) ^ 2 ∧
    C.evalHom ι xyz =
      z * (B.det * (A.adjugate * Y * A) i₀ j₀ - ((1 + Y).det - 1) * (B * A - 1) i₀ j₀) - yz := by
  intro A B z Y yz C
  let L := Nat.log2 (n + 2) + 1
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by dsimp only [L]; omega)
  dsimp only [C, hardMatInvIPSCert]
  let v := emitHM1Vars R n i₀ j₀
  have hv := emitHM1Vars_spec R n i₀ j₀ ι xyz
  rcases hv with ⟨hsv, hgv, hevA, hevB, hevz, hevY, hevyz, hev1Y,
    hwbA, hwbB, hwbz, hwbY, hwbyz, hwb1Y⟩
  have hT1 := emitHM1Term1_spec i₀ j₀ hsv hwbA hwbB hwbY ι xyz
  let sT1 := emitHM1Term1 i₀ j₀ v.b v.wA v.wB v.wY
  have hsT1 : sT1.1.Seeded := hsv.mono hT1.1
  have hT2 := emitHM1Term2_spec i₀ j₀ hsT1
    (hwbA.mono hT1.1 (Nat.le_refl _) (Nat.le_refl _))
    (hwbB.mono hT1.1 (Nat.le_refl _) (Nat.le_refl _))
    (hwb1Y.mono hT1.1 (Nat.le_refl _) (Nat.le_refl _)) ι xyz
  let sT2 := emitHM1Term2 i₀ j₀ sT1.1 v.wA v.wB v.w1Y
  have hsT2 : sT2.1.Seeded := hsT1.mono hT2.1
  have hDiff := emitSub_wb hsT2
    (hT1.2.2.2.mono hT2.1 (Nat.le_refl _) (Nat.le_refl _)) hT2.2.2.2 ι xyz
  let sDiff := sT2.1.emitSub sT1.2 sT2.2
  have hp_v_diff : v.b.IsPrefix sDiff.1 := hT1.1.trans (hT2.1.trans hDiff.1)
  have hzDiff := emitMul_wb sDiff.1
    (hwbz.mono hp_v_diff (Nat.le_refl _) (Nat.le_refl _)) hDiff.2.2.2 ι xyz
  let szDiff := sDiff.1.emitMul v.wz sDiff.2
  have hszDiff : szDiff.1.Seeded := (hsT2.mono hDiff.1).mono hzDiff.1
  have hp_v_zd : v.b.IsPrefix szDiff.1 := hp_v_diff.trans hzDiff.1
  have hOut := emitSub_wb hszDiff hzDiff.2.2.2
    (hwbyz.mono hp_v_zd (Nat.le_refl _) (Nat.le_refl _)) ι xyz
  let sOut := szDiff.1.emitSub szDiff.2 v.wyz
  have hp2_ge : 4 ≤ (n + 2) ^ 2 := by nlinarith
  obtain ⟨hp5_32, hp5_1, hp5_2, hp5_3⟩ := pow5_dominates (by omega : 2 ≤ n + 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep : sOut.1.gates.length + 1 ≤
        (5 + 4 * (n * n)) + 62 * (n + 2) ^ 5 + 4 * (n * n * n) + 2 * n + 12 := by
      calc sOut.1.gates.length + 1
          = szDiff.1.gates.length + 2 + 1 := by rw [hOut.2.1]
        _ = sDiff.1.gates.length + 1 + 2 + 1 := by rw [hzDiff.2.1]
        _ = sT2.1.gates.length + 2 + 1 + 2 + 1 := by rw [hDiff.2.1]
        _ ≤ (sT1.1.gates.length + 17 * (n + 2) ^ 5 + 2 * n + 5) + 2 + 1 + 2 + 1 := by
            gcongr; exact hT2.2.1
        _ ≤ ((v.b.gates.length + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1) +
              17 * (n + 2) ^ 5 + 2 * n + 5) + 2 + 1 + 2 + 1 := by gcongr; exact hT1.2.1
        _ ≤ (((5 + 4 * (n * n)) + 45 * (n + 2) ^ 5 + 4 * (n * n * n) + 1) +
              17 * (n + 2) ^ 5 + 2 * n + 5) + 2 + 1 + 2 + 1 := by gcongr
        _ = (5 + 4 * (n * n)) + 62 * (n + 2) ^ 5 + 4 * (n * n * n) + 2 * n + 12 := by ring
    have hn2_le : n * n ≤ (n + 2) ^ 5 :=
      le_trans (by gcongr <;> omega : n * n ≤ (n + 2) * (n + 2)) hp5_2
    have hn3_le : n * n * n ≤ (n + 2) ^ 5 :=
      le_trans (by gcongr <;> omega : n * n * n ≤ (n + 2) * (n + 2) * (n + 2)) hp5_3
    have hn1_le : n ≤ (n + 2) ^ 5 := le_trans (by omega) hp5_1
    refine hstep.trans ?_
    calc (5 + 4 * (n * n)) + 62 * (n + 2) ^ 5 + 4 * (n * n * n) + 2 * n + 12
        ≤ (5 + 4 * (n + 2) ^ 5) + 62 * (n + 2) ^ 5 + 4 * (n + 2) ^ 5 + 2 * (n + 2) ^ 5 + 12 := by
          gcongr
      _ ≤ 73 * (n + 2) ^ 5 := by omega
  · rw [AlgBuilder.depth_toCircuit]
    refine hOut.2.2.2.depth_le.trans ?_
    dsimp only [L] at *; omega
  · rw [AlgBuilder.formalDegree_toCircuit]
    refine hOut.2.2.2.deg_le.trans ?_
    change max (1 + max (18 * (n + 2) ^ 2 + 2) (8 * (n + 2) ^ 2 + 2)) 1 ≤ 20 * (n + 2) ^ 2
    omega
  · rw [AlgBuilder.evalHom_toCircuit, hOut.2.2.1, hzDiff.2.2.1,
      hp_v_zd.evalWire_eq hwbyz.lt ι xyz, hevyz,
      hp_v_diff.evalWire_eq hwbz.lt ι xyz, hevz,
      hDiff.2.2.1, hT2.1.evalWire_eq hT1.2.2.2.lt ι xyz, hT1.2.2.1,
      hevA, hevB, hevY, hT2.2.2.1,
      evalWireMat_mono hT1.1 hwb1Y ι xyz, hev1Y,
      evalWireMat_mono hT1.1 hwbB ι xyz, hevB,
      evalWireMat_mono hT1.1 hwbA ι xyz, hevA]

/-- **Hrubeš–Tzameret (*SICOMP* 2015) `O(log² n)`-Depth Polynomial-Size `IPS` Refutation of
`AB = I ∧ BA ≠ I` (`ips_refutes_hard_matrix_identity_poly`):**
Over EVERY commutative ring `[CommRing R]`, `matInvPolyAxioms R n i₀ j₀` admits an explicit
`IPSProof R` certificate of circuit size `≤ 73 * (n + 2)^5`, depth `≤ 22 * (log₂(n + 2) + 1)^2`,
and formal degree `≤ 20 * (n + 2)^2`. -/
theorem ips_refutes_hard_matrix_identity_poly (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    ∃ π : IPSProof R (matInvPolyAxioms R n i₀ j₀),
      π.size ≤ 73 * (n + 2) ^ 5 ∧
      π.cert.depth ≤ 22 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      π.formalDegree ≤ 20 * (n + 2) ^ 2 := by
  have hsp0 := hardMatInvIPSCert_spec R n i₀ j₀ (RingHom.id R) (fun _ => 0)
  let axs := matInvPolyAxioms R n i₀ j₀
  let π : IPSProof R axs :=
    mkIPSProof_of_evalHom axs (hardMatInvIPSCert R n i₀ j₀)
      (fun {S} _ ι xyz hy0 => by
        have hsp := hardMatInvIPSCert_spec R n i₀ j₀ ι xyz
        rw [hsp.2.2.2]
        have hlen : axs.length = n * n + 1 := matInvPolyAxioms_length R n i₀ j₀
        have hY0 : (Matrix.of fun i j : Fin n => xyz (hm1CertY i j)) = 0 := by
          ext i j
          exact hy0 ⟨(rectFlat i j).val, by have := (rectFlat i j).isLt; omega⟩
        have hyz0 : xyz (hm1CertYz n i₀ j₀) = 0 :=
          hy0 ⟨n * n, by omega⟩
        simp [hY0, hyz0])
      (fun {S} _ ι x xyz hx hy => by
        have hsp := hardMatInvIPSCert_spec R n i₀ j₀ ι xyz
        rw [hsp.2.2.2]
        let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (hm1VarA i j)
        let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (hm1VarB i j)
        let z : S := x (hm1VarZ n)
        have hlen : axs.length = n * n + 1 := matInvPolyAxioms_length R n i₀ j₀
        have hA_eq : (Matrix.of fun i j : Fin n => xyz (hm1CertX (hm1VarA i j))) = A := by
          ext i j; exact hx (hm1VarA i j)
        have hB_eq : (Matrix.of fun i j : Fin n => xyz (hm1CertX (hm1VarB i j))) = B := by
          ext i j; exact hx (hm1VarB i j)
        have hz_eq : xyz (hm1CertX (hm1VarZ n)) = z := hx (hm1VarZ n)
        have hY_eq : (Matrix.of fun i j : Fin n => xyz (hm1CertY i j)) = A * B - 1 := by
          ext i j
          dsimp only [Matrix.of_apply, hm1CertY]
          have hj := hy ⟨(rectFlat i j).val, by have := (rectFlat i j).isLt; omega⟩
          rw [hj]
          have hlt_nn : (rectFlat i j).val < n * n := (rectFlat i j).isLt
          have hget : axs[(rectFlat i j).val]'(by omega) = matMulSubIdEntryCirc R n i j := by
            simp only [axs, matInvPolyAxioms, List.length_map, List.length_finRange, hlt_nn,
              List.getElem_append_left, List.getElem_map, List.getElem_finRange]
            rw [show (Fin.cast _ _) = rectFlat i j from Fin.ext rfl, unflatSq_rectFlat]
          rw [hget]
          exact matMulSubIdEntryCirc_eval n i j ι x
        have hyz_eq : xyz (hm1CertYz n i₀ j₀) = z * ((B * A - 1) i₀ j₀) - 1 := by
          dsimp only [hm1CertYz]
          have hj := hy ⟨n * n, by omega⟩
          rw [hj]
          have hget : axs[n * n]'(by omega) = rabinowitschBadEntryCirc R n i₀ j₀ := by
            simp only [axs, matInvPolyAxioms, List.length_map, List.length_finRange, le_refl,
              List.getElem_append_right, Nat.sub_self, List.getElem_cons_zero]
          rw [hget]
          exact rabinowitschBadEntryCirc_eval n i₀ j₀ ι x
        rw [hA_eq, hB_eq, hz_eq, hY_eq, hyz_eq]
        have h1AB : (1 : Matrix (Fin n) (Fin n) S) + (A * B - 1) = A * B := by abel
        rw [h1AB, Matrix.det_mul, adjugate_mul_ab_sub_one_mul]
        simp only [Matrix.smul_apply, smul_eq_mul]
        ring)
  exact ⟨π, hsp0.1, hsp0.2.1, hsp0.2.2.1⟩

/-! ### Subsection 2.2: `[CommRing R]` `IPS` Refutation of Cayley–Hamilton Negation -/

/-- Variable count `n * n + 1` (`A` and Rabinowitsch witness `z`) for Cayley–Hamilton. -/
def chPolyVars (n : Nat) : Nat := n * n + 1

/-- Variable index for `A i j` inside `Fin (chPolyVars n)`. -/
def chVarA {n : Nat} (i j : Fin n) : Fin (chPolyVars n) :=
  ⟨(rectFlat i j).val, by have := (rectFlat i j).isLt; dsimp only [chPolyVars]; omega⟩

/-- Variable index for Rabinowitsch witness `z` inside `Fin (chPolyVars n)`. -/
def chVarZ (n : Nat) : Fin (chPolyVars n) :=
  ⟨n * n, by dsimp only [chPolyVars]; omega⟩

private structure CHPrepOut (R : Type) (n : Nat) where
  b : AlgBuilder R (chPolyVars n)
  wz : Nat
  wC : Fin (n + 1) → Nat
  wP : Fin (n + 1) → Matrix (Fin n) (Fin n) Nat

private def emitCHPrep (R : Type) [CommRing R] (n : Nat) : CHPrepOut R n :=
  let b0 := AlgBuilder.init R (chPolyVars n)
  let sA := emitMatFromFn n n (fun b i j => b.emitVar (chVarA i j)) b0
  let sz := sA.1.emitVar (chVarZ n)
  let sC := emitBerkowitzCharPoly sz.1 sA.2
  let sP := emitMatPows sC.1 n sA.2
  ⟨sP.1, sz.2, sC.2, sP.2⟩

private theorem emitCHPrep_spec (R : Type) [CommRing R] {S : Type} [CommRing S]
    (n : Nat) (ι : R →+* S) (x : Fin (chPolyVars n) → S) :
    let p := emitCHPrep R n
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (chVarA i j)
    let L := Nat.log2 (n + 2) + 1
    p.b.Seeded ∧
    p.b.gates.length ≤ 4 + n * n + 16 * (n + 2) ^ 5 + 8 * (n + 1) * n * n * n ∧
    WireBounded p.b 1 0 p.wz ∧
    (∀ r : Fin (n + 1),
      p.b.evalWire ι x (p.wC r) = A.charpoly.coeff (n - r.val) ∧
      WireBounded p.b (8 * (n + 2) ^ 2) (9 * L ^ 2) (p.wC r)) ∧
    (∀ pr : Fin (n + 1),
      evalWireMat p.b ι x (p.wP pr) = A ^ pr.val ∧
      MatWireBounded p.b (2 * (n + 1)) (9 * L ^ 2) (p.wP pr)) := by
  let L := Nat.log2 (n + 2) + 1
  have hlog_n1 : Nat.log2 (n + 1) + 1 ≤ L := by
    have := log2_mono_local (by omega : n + 1 ≤ n + 2)
    dsimp only [L]; omega
  have hstep_n : Nat.log2 n + 2 ≤ 2 * L := by
    have := log2_mono_local (by omega : n ≤ n + 2)
    dsimp only [L]; omega
  dsimp only [emitCHPrep]
  have hs0 : (AlgBuilder.init R (chPolyVars n)).Seeded := AlgBuilder.IsPrefix.refl _
  have hg0 : (AlgBuilder.init R (chPolyVars n)).gates.length = 3 := rfl
  have hA := emitVarMat_wb hs0 (fun i j => chVarA i j) ι x
  let sA := emitMatFromFn n n (fun b i j => b.emitVar (chVarA i j))
    (AlgBuilder.init R (chPolyVars n))
  have hsz := emitVar_wb sA.1 (chVarZ n) ι x
  let sz := sA.1.emitVar (chVarZ n)
  have hsz_s : sz.1.Seeded := (hs0.mono hA.1).mono hsz.1
  have hA_wb : MatWireBounded sz.1 1 0 sA.2 :=
    hA.2.2.2.mono hsz.1 (Nat.le_refl _) (Nat.le_refl _)
  have hC := emitBerkowitzCharPoly_spec hsz_s hA_wb ι x
  let sC := emitBerkowitzCharPoly sz.1 sA.2
  have hsC : sC.1.Seeded := hsz_s.mono hC.1
  have hP := emitMatPows_spec hsC n (hA_wb.mono hC.1 (Nat.le_refl _) (Nat.le_refl _)) ι x
  let sP := emitMatPows sC.1 n sA.2
  have hA_ev : evalWireMat sz.1 ι x sA.2 = Matrix.of fun i j => x (chVarA i j) :=
    (evalWireMat_mono hsz.1 hA.2.2.2 ι x).trans hA.2.2.1
  have hA_evC : evalWireMat sC.1 ι x sA.2 = Matrix.of fun i j => x (chVarA i j) :=
    (evalWireMat_mono hC.1 hA_wb ι x).trans hA_ev
  refine ⟨hsC.mono hP.1, ?_,
    hsz.2.2.2.mono (hC.1.trans hP.1) (Nat.le_refl _) (Nat.le_refl _),
    fun r => ?_, fun pr => ?_⟩
  · have hA_len : sA.1.gates.length ≤ 3 + n * n := by simpa only [hg0] using hA.2.1
    calc sP.1.gates.length
        ≤ sC.1.gates.length + 8 * (n + 1) * n * n * n := hP.2.1
      _ ≤ (sz.1.gates.length + 16 * (n + 2) ^ 5) + 8 * (n + 1) * n * n * n := by
          gcongr; exact hC.2.1
      _ = (sA.1.gates.length + 1 + 16 * (n + 2) ^ 5) + 8 * (n + 1) * n * n * n := by rw [hsz.2.1]
      _ ≤ ((3 + n * n) + 1 + 16 * (n + 2) ^ 5) + 8 * (n + 1) * n * n * n := by gcongr
      _ = 4 + n * n + 16 * (n + 2) ^ 5 + 8 * (n + 1) * n * n * n := by ring
  · refine ⟨?_, ?_⟩
    · rw [hP.1.evalWire_eq (hC.2.2.2 r).lt ι x, hC.2.2.1 r, hA_ev]
      rfl
    · have hb := hC.2.2.2 r; rw [Nat.mul_one, Nat.zero_add] at hb
      exact hb.mono hP.1 (Nat.le_refl _) (Nat.le_refl _)
  · refine ⟨by rw [hP.2.2.1 pr, hA_evC], fun i j => ?_⟩
    have hb := hP.2.2.2 pr i j; rw [Nat.mul_one, Nat.zero_add] at hb
    refine hb.mono (AlgBuilder.IsPrefix.refl _) (Nat.le_refl _) ?_
    have hm : (Nat.log2 (n + 1) + 1) * (Nat.log2 n + 2) ≤ L * (2 * L) :=
      Nat.mul_le_mul hlog_n1 hstep_n
    dsimp only [L] at *; nlinarith

/-- Division-free `O(log² n)`-depth algebraic circuit computing `z * (χ_A(A))_{i₀, j₀} - 1` via
`emitBerkowitzCharPoly` and `emitMatPows`. -/
def cayleyHamiltonBadEntryCirc (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    AlgCircuit R (chPolyVars n) :=
  let p := emitCHPrep R n
  let sTerms := emitFinFun (n + 1) (fun b r =>
    b.emitMul (p.wC r) (p.wP ⟨n - r.val, by omega⟩ i₀ j₀)) p.b
  let sSum := emitBalSum sTerms.1 ((List.finRange (n + 1)).map sTerms.2)
  let sMul := sSum.1.emitMul p.wz sSum.2
  let sOut := sMul.1.emitSub sMul.2 1
  sOut.1.toCircuit sOut.2

private theorem cayleyHamiltonBadEntryCirc_spec (R : Type) [CommRing R] (n : Nat)
    (i₀ j₀ : Fin n) :
    (cayleyHamiltonBadEntryCirc R n i₀ j₀).size ≤ 28 * (n + 2) ^ 5 ∧
    (cayleyHamiltonBadEntryCirc R n i₀ j₀).depth ≤ 15 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (chPolyVars n) → S),
      (cayleyHamiltonBadEntryCirc R n i₀ j₀).evalHom ι x = -1 := by
  let L := Nat.log2 (n + 2) + 1
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hL_pos
  have hL_le_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have hlog_n1 : Nat.log2 (n + 1) + 1 ≤ L := by
    have := log2_mono_local (by omega : n + 1 ≤ n + 2)
    dsimp only [L]; omega
  have hall : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin (chPolyVars n) → S),
      (cayleyHamiltonBadEntryCirc R n i₀ j₀).size ≤ 28 * (n + 2) ^ 5 ∧
      (cayleyHamiltonBadEntryCirc R n i₀ j₀).depth ≤ 15 * L ^ 2 ∧
      (cayleyHamiltonBadEntryCirc R n i₀ j₀).evalHom ι x = -1 := by
    intro S _ ι x
    dsimp only [cayleyHamiltonBadEntryCirc]
    let p := emitCHPrep R n
    let A : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => x (chVarA i j)
    obtain ⟨hsp, hgp, hwbz, hC, hP⟩ := emitCHPrep_spec R n ι x
    have hTerms := emitFinFun_wb (n + 1)
      (fun b r => b.emitMul (p.wC r) (p.wP ⟨n - r.val, by omega⟩ i₀ j₀))
      (fun b₂ r w =>
        b₂.evalWire ι x w = A.charpoly.coeff (n - r.val) * (A ^ (n - r.val)) i₀ j₀ ∧
        WireBounded b₂ (10 * (n + 2) ^ 2) (9 * L ^ 2 + 1) w)
      (fun r w hq hp1 => ⟨(hp1.evalWire_eq hq.2.lt ι x).trans hq.1,
        hq.2.mono hp1 (Nat.le_refl _) (Nat.le_refl _)⟩)
      1 hsp
      (fun {b'} r hpb _ => by
        let pr : Fin (n + 1) := ⟨n - r.val, by omega⟩
        have hwC := (hC r).2.mono hpb (Nat.le_refl _) (Nat.le_refl _)
        have hwP := ((hP pr).2 i₀ j₀).mono hpb (Nat.le_refl _) (Nat.le_refl _)
        have hm := emitMul_wb b' hwC hwP ι x
        refine ⟨hm.1, hm.2.1.le, ?_, ?_⟩
        · rw [hm.2.2.1, hpb.evalWire_eq (hC r).2.lt ι x,
            hpb.evalWire_eq ((hP pr).2 i₀ j₀).lt ι x, (hC r).1]
          have hp_ev : p.b.evalWire ι x (p.wP pr i₀ j₀) =
              (evalWireMat p.b ι x (p.wP pr)) i₀ j₀ := rfl
          rw [hp_ev, (hP pr).1]
        · refine hm.2.2.2.mono (AlgBuilder.IsPrefix.refl _) ?_ (by dsimp only [L] at *; omega)
          have : n + 1 ≤ (n + 2) ^ 2 := by nlinarith
          omega)
    let sTerms := emitFinFun (n + 1)
      (fun b r => b.emitMul (p.wC r) (p.wP ⟨n - r.val, by omega⟩ i₀ j₀)) p.b
    let ws := (List.finRange (n + 1)).map sTerms.2
    have hws : ∀ w ∈ ws, WireBounded sTerms.1 (10 * (n + 2) ^ 2) (9 * L ^ 2 + 1) w := by
      intro w hw; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw; exact (hTerms.2.2 r).2
    have hsT : sTerms.1.Seeded := hsp.mono hTerms.1
    have hSum := emitBalSum_spec hsT ws (10 * (n + 2) ^ 2) (9 * L ^ 2 + 1) hws ι x
    let sSum := emitBalSum sTerms.1 ws
    have hlen_ws : ws.length = n + 1 := by simp [ws]
    have hMul := emitMul_wb sSum.1
      (hwbz.mono (hTerms.1.trans hSum.1) (Nat.le_refl _) (Nat.le_refl _)) hSum.2.2.2 ι x
    let sMul := sSum.1.emitMul p.wz sSum.2
    have hsMul : sMul.1.Seeded := (hsT.mono hSum.1).mono hMul.1
    have hbaseM := seeded_base_wb hsMul 1 0 ι x
    have hOut := emitSub_wb hsMul hMul.2.2.2 hbaseM.2.2.2.2.1 ι x
    let sOut := sMul.1.emitSub sMul.2 1
    obtain ⟨hp5_32, hp5_1, hp5_2, _⟩ := pow5_dominates (by omega : 2 ≤ n + 2)
    refine ⟨?_, ?_, ?_⟩
    · have hstep : sOut.1.gates.length + 1 ≤
          8 + n * n + 16 * (n + 2) ^ 5 + 8 * (n + 1) * n * n * n + 2 * (n + 1) := by
        calc sOut.1.gates.length + 1
            = sMul.1.gates.length + 2 + 1 := by rw [hOut.2.1]
          _ = sSum.1.gates.length + 1 + 2 + 1 := by rw [hMul.2.1]
          _ ≤ (sTerms.1.gates.length + ws.length) + 1 + 2 + 1 := by gcongr; exact hSum.2.1
          _ = (sTerms.1.gates.length + (n + 1)) + 1 + 2 + 1 := by rw [hlen_ws]
          _ ≤ ((p.b.gates.length + (n + 1) * 1) + (n + 1)) + 1 + 2 + 1 := by
              gcongr; exact hTerms.2.1
          _ ≤ (((4 + n * n + 16 * (n + 2) ^ 5 + 8 * (n + 1) * n * n * n) +
                (n + 1) * 1) + (n + 1)) + 1 + 2 + 1 := by gcongr
          _ = 8 + n * n + 16 * (n + 2) ^ 5 + 8 * (n + 1) * n * n * n + 2 * (n + 1) := by ring
      have hn2 : n * n ≤ (n + 2) ^ 5 := le_trans (by nlinarith) hp5_2
      have hpow_p : 8 * (n + 1) * n * n * n ≤ 8 * (n + 2) ^ 5 := by
        calc 8 * (n + 1) * n * n * n
            = 8 * ((n + 1) * n * n * n * 1) := by ring
          _ ≤ 8 * ((n + 2) * (n + 2) * (n + 2) * (n + 2) * (n + 2)) :=
              Nat.mul_le_mul_left 8 (by gcongr <;> omega)
          _ = 8 * (n + 2) ^ 5 := by ring
      have hn1 : n + 1 ≤ (n + 2) ^ 5 := le_trans (by omega) hp5_1
      change sOut.1.gates.length + 1 ≤ 28 * (n + 2) ^ 5
      omega
    · rw [AlgBuilder.depth_toCircuit]
      have hd := hOut.2.2.2.depth_le
      rw [hlen_ws] at hd
      refine hd.trans ?_
      dsimp only [L] at *; omega
    · rw [AlgBuilder.evalHom_toCircuit, hOut.2.2.1, hbaseM.2.1, hMul.2.2.1, hSum.2.2.1]
      dsimp only [ws]
      rw [List.map_map]
      have hcongr : (List.finRange (n + 1)).map ((sTerms.1.evalWire ι x) ∘ sTerms.2) =
          (List.finRange (n + 1)).map
            (fun r : Fin (n + 1) => A.charpoly.coeff (n - r.val) * (A ^ (n - r.val)) i₀ j₀) :=
        List.map_congr_left fun r _ => (hTerms.2.2 r).1
      rw [hcongr, list_finRange_map_sum]
      have hsum0 : (∑ r : Fin (n + 1),
          A.charpoly.coeff (n - r.val) * (A ^ (n - r.val)) i₀ j₀) = 0 := by
        let rev : Fin (n + 1) ≃ Fin (n + 1) :=
          { toFun := fun r => ⟨n - r.val, by omega⟩
            invFun := fun r => ⟨n - r.val, by omega⟩
            left_inv := fun r => Fin.ext (by dsimp only; omega)
            right_inv := fun r => Fin.ext (by dsimp only; omega) }
        rw [← Equiv.sum_comp rev]
        have hrev : (∑ r : Fin (n + 1),
            A.charpoly.coeff (n - (rev r).val) * (A ^ (n - (rev r).val)) i₀ j₀) =
            (∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • A ^ k) i₀ j₀ := by
          rw [← Fin.sum_univ_eq_sum_range, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [rev, Equiv.coe_fn_mk, Matrix.smul_apply, smul_eq_mul]
          have hsub : n - (n - r.val) = r.val := by omega
          rw [hsub]
        rw [hrev]
        have hch : ∑ k ∈ Finset.range (n + 1), A.charpoly.coeff k • A ^ k = 0 := by
          by_cases hsubS : Subsingleton S
          · ext p q; exact @Subsingleton.elim S hsubS _ _
          · have _ : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsubS
            have hdeg : A.charpoly.natDegree = n := by
              have h := Matrix.charpoly_natDegree_eq_dim A
              simp only [Fintype.card_fin] at h; exact h
            have haev := Matrix.aeval_self_charpoly A
            rw [Polynomial.aeval_eq_sum_range, hdeg] at haev
            exact haev
        rw [hch, Matrix.zero_apply]
      rw [hsum0, mul_zero, zero_sub]
  have h0 := hall (RingHom.id R) (fun _ => 0)
  exact ⟨h0.1, h0.2.1, fun ι x => (hall ι x).2.2⟩

/-- Polynomial axiom system `[cayleyHamiltonBadEntryCirc R n i₀ j₀]` encoding the negation of
Cayley–Hamilton at entry `(i₀, j₀)` via Rabinowitsch's trick. -/
def cayleyHamiltonPolyAxioms (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    List (AlgCircuit R (chPolyVars n)) :=
  [cayleyHamiltonBadEntryCirc R n i₀ j₀]

/-- **Hrubeš–Tzameret (*SICOMP* 2015) `O(log² n)`-Depth Polynomial-Size `IPS` Refutation of
Cayley–Hamilton Negation (`ips_refutes_cayley_hamilton_poly`):**
Over every `[CommRing R]`, `cayleyHamiltonPolyAxioms R n i₀ j₀` (encoded by an `O(n^5)`-size,
`O(log² n)`-depth algebraic circuit) admits an explicit constant-overhead `IPSProof R` refutation. -/
theorem ips_refutes_cayley_hamilton_poly (R : Type) [CommRing R] (n : Nat) (i₀ j₀ : Fin n) :
    (cayleyHamiltonBadEntryCirc R n i₀ j₀).size ≤ 28 * (n + 2) ^ 5 ∧
    (cayleyHamiltonBadEntryCirc R n i₀ j₀).depth ≤ 15 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    ∃ π : IPSProof R (cayleyHamiltonPolyAxioms R n i₀ j₀),
      π.size ≤ 6 ∧ π.cert.depth ≤ 1 ∧ π.formalDegree ≤ 1 := by
  have hc := cayleyHamiltonBadEntryCirc_spec R n i₀ j₀
  refine ⟨hc.1, hc.2.1, ?_⟩
  let V := chPolyVars n
  let axs := cayleyHamiltonPolyAxioms R n i₀ j₀
  have hax_len : axs.length = 1 := rfl
  let yIdx : Fin (V + axs.length + V) := ⟨V + 0, by omega⟩
  let b0 := AlgBuilder.init R (V + axs.length + V)
  let sy := b0.emitVar yIdx
  let sOut := sy.1.emitNeg sy.2
  let cert : AlgCircuit R (V + axs.length + V) := sOut.1.toCircuit sOut.2
  have hs0 : b0.Seeded := AlgBuilder.IsPrefix.refl _
  have hy0 := emitVar_wb b0 yIdx (RingHom.id R) (fun _ => 0)
  have hout0 := emitNeg_wb (hs0.mono hy0.1) hy0.2.2.2 (RingHom.id R) (fun _ => 0)
  let π : IPSProof R axs :=
    mkIPSProof_of_evalHom axs cert
      (fun {S} _ ι xyz hy_z => by
        have hyS := emitVar_wb b0 yIdx ι xyz
        have houtS := emitNeg_wb (hs0.mono hyS.1) hyS.2.2.2 ι xyz
        rw [AlgBuilder.evalHom_toCircuit, houtS.2.2.1, hyS.2.2.1,
          hy_z ⟨0, by omega⟩, neg_zero])
      (fun {S} _ ι x xyz _ hy => by
        have hyS := emitVar_wb b0 yIdx ι xyz
        have houtS := emitNeg_wb (hs0.mono hyS.1) hyS.2.2.2 ι xyz
        rw [AlgBuilder.evalHom_toCircuit, houtS.2.2.1, hyS.2.2.1,
          hy ⟨0, by omega⟩]
        simp only [axs, cayleyHamiltonPolyAxioms, List.getElem_cons_zero, hc.2.2 ι x, neg_neg])
  refine ⟨π, ?_, ?_, ?_⟩
  · change sOut.1.gates.length + 1 ≤ 6
    have hg0 : b0.gates.length = 3 := rfl
    have h1 : sy.1.gates.length = 4 := by rw [hy0.2.1, hg0]
    have h2 : sOut.1.gates.length = 5 := by rw [hout0.2.1, h1]
    omega
  · change (sOut.1.toCircuit sOut.2).depth ≤ 1
    rw [AlgBuilder.depth_toCircuit]
    exact hout0.2.2.2.depth_le
  · change (sOut.1.toCircuit sOut.2).formalDegree ≤ 1
    rw [AlgBuilder.formalDegree_toCircuit]
    exact hout0.2.2.2.deg_le

/-! ### Subsection 2.3: `[CommRing R]` `IPS` Refutation of Rectangular `A_{n+1,n} B_{n,n+1} = I_{n+1}` -/

/-- Variable count `(n + 1) * n + n * (n + 1)` for rectangular `A_{(n+1)×n}` and `B_{n×(n+1)}`. -/
def rectPolyVars (n : Nat) : Nat := (n + 1) * n + n * (n + 1)

/-- Variable index for `A i k` inside `Fin (rectPolyVars n)`. -/
def rectVarA {n : Nat} (i : Fin (n + 1)) (k : Fin n) : Fin (rectPolyVars n) :=
  ⟨(rectFlat i k).val, by have := (rectFlat i k).isLt; dsimp only [rectPolyVars]; omega⟩

/-- Variable index for `B k j` inside `Fin (rectPolyVars n)`. -/
def rectVarB {n : Nat} (k : Fin n) (j : Fin (n + 1)) : Fin (rectPolyVars n) :=
  ⟨(n + 1) * n + (rectFlat k j).val, by
    have := (rectFlat k j).isLt; dsimp only [rectPolyVars]; omega⟩

/-- Entry `(i, j)` circuit `(A * B - I_{n+1}) i j` on `rectPolyVars n`. -/
def rectMatMulSubIdEntryCirc (R : Type) [CommRing R] (n : Nat) (i j : Fin (n + 1)) :
    AlgCircuit R (rectPolyVars n) :=
  let b0 := AlgBuilder.init R (rectPolyVars n)
  let sA := emitFinFun n (fun b k => b.emitVar (rectVarA i k)) b0
  let sB := emitFinFun n (fun b k => b.emitVar (rectVarB k j)) sA.1
  let sP := emitFinFun n (fun b k => b.emitMul (sA.2 k) (sB.2 k)) sB.1
  let sSum := emitBalSum sP.1 ((List.finRange n).map sP.2)
  let sSub := sSum.1.emitSub sSum.2 (if i = j then 1 else 0)
  sSub.1.toCircuit sSub.2

private theorem rectMatMulSubIdEntryCirc_eval {R S : Type} [CommRing R] [CommRing S]
    (n : Nat) (i j : Fin (n + 1)) (ι : R →+* S) (x : Fin (rectPolyVars n) → S) :
    let A : Matrix (Fin (n + 1)) (Fin n) S := Matrix.of fun p k => x (rectVarA p k)
    let B : Matrix (Fin n) (Fin (n + 1)) S := Matrix.of fun k q => x (rectVarB k q)
    (rectMatMulSubIdEntryCirc R n i j).evalHom ι x =
      ((A * B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) - 1) i j := by
  intro A B
  dsimp only [rectMatMulSubIdEntryCirc, AlgBuilder.evalHom_toCircuit]
  have hs0 : (AlgBuilder.init R (rectPolyVars n)).Seeded := AlgBuilder.IsPrefix.refl _
  have hA := emitFinFun_wb n (fun b k => b.emitVar (rectVarA i k))
    (fun b₂ k w => b₂.evalWire ι x w = A i k ∧ WireBounded b₂ 1 0 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hs0 (fun {b'} k _ _ => by
      have hv := emitVar_wb b' (rectVarA i k) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  let sA := emitFinFun n (fun b k => b.emitVar (rectVarA i k))
    (AlgBuilder.init R (rectPolyVars n))
  have hsA : sA.1.Seeded := hs0.mono hA.1
  have hB := emitFinFun_wb n (fun b k => b.emitVar (rectVarB k j))
    (fun b₂ k w => b₂.evalWire ι x w = B k j ∧ WireBounded b₂ 1 0 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hsA (fun {b'} k _ _ => by
      have hv := emitVar_wb b' (rectVarB k j) ι x
      exact ⟨hv.1, hv.2.1.le, hv.2.2.1, hv.2.2.2⟩)
  let sB := emitFinFun n (fun b k => b.emitVar (rectVarB k j)) sA.1
  have hsB : sB.1.Seeded := hsA.mono hB.1
  have hP := emitFinFun_wb n (fun b k => b.emitMul (sA.2 k) (sB.2 k))
    (fun b₂ k w => b₂.evalWire ι x w = A i k * B k j ∧ WireBounded b₂ 2 1 w)
    (fun k w hq hp => ⟨(hp.evalWire_eq hq.2.lt ι x).trans hq.1,
      hq.2.mono hp (Nat.le_refl _) (Nat.le_refl _)⟩)
    1 hsB (fun {b'} k hpb _ => by
      have hwA := (hA.2.2 k).2.mono (hB.1.trans hpb) (Nat.le_refl _) (Nat.le_refl _)
      have hwB := (hB.2.2 k).2.mono hpb (Nat.le_refl _) (Nat.le_refl _)
      have hm := emitMul_wb b' hwA hwB ι x
      refine ⟨hm.1, hm.2.1.le, ?_, hm.2.2.2⟩
      rw [hm.2.2.1, (hB.1.trans hpb).evalWire_eq (hA.2.2 k).2.lt ι x,
        hpb.evalWire_eq (hB.2.2 k).2.lt ι x, (hA.2.2 k).1, (hB.2.2 k).1])
  let sP := emitFinFun n (fun b k => b.emitMul (sA.2 k) (sB.2 k)) sB.1
  let ws := (List.finRange n).map sP.2
  have hws : ∀ w ∈ ws, WireBounded sP.1 2 1 w := by
    intro w hw; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw; exact (hP.2.2 k).2
  have hsP : sP.1.Seeded := hsB.mono hP.1
  have hsum := emitBalSum_spec hsP ws 2 1 hws ι x
  let sSum := emitBalSum sP.1 ws
  have hsS : sSum.1.Seeded := hsP.mono hsum.1
  have hbase := seeded_base_wb hsS 1 0 ι x
  have hwId : WireBounded sSum.1 1 0 (if i = j then 1 else 0) := by
    by_cases h : i = j <;> simp [h, hbase.2.2.2.1, hbase.2.2.2.2.1]
  have hsub := emitSub_wb hsS hsum.2.2.2 hwId ι x
  rw [hsub.2.2.1, hsum.2.2.1]
  dsimp only [ws]
  rw [List.map_map]
  have hcongr : (List.finRange n).map ((sP.1.evalWire ι x) ∘ sP.2) =
      (List.finRange n).map (fun k => A i k * B k j) :=
    List.map_congr_left fun k _ => (hP.2.2 k).1
  rw [hcongr, list_finRange_map_sum]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, hbase.1, hbase.2.1]

/-- Polynomial axiom system `rectMatInvPolyAxioms R n` (`(n + 1)^2` equations) encoding
`A_{(n+1)×n} · B_{n×(n+1)} - I_{n+1} = 0`. -/
def rectMatInvPolyAxioms (R : Type) [CommRing R] (n : Nat) :
    List (AlgCircuit R (rectPolyVars n)) :=
  (List.finRange ((n + 1) * (n + 1))).map fun k =>
    let ij := unflatSq k
    rectMatMulSubIdEntryCirc R n ij.1 ij.2

private theorem rectMatInvPolyAxioms_length (R : Type) [CommRing R] (n : Nat) :
    (rectMatInvPolyAxioms R n).length = (n + 1) * (n + 1) := by
  simp [rectMatInvPolyAxioms]

/-- Every `(n + 1) × (n + 1)` product `A * B` factoring through `Fin n` has determinant `0` over
any commutative ring `[CommRing S]` (via zero-column / zero-row padding). -/
theorem det_rect_mul_eq_zero {S : Type} [CommRing S] {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin n) S) (B : Matrix (Fin n) (Fin (n + 1)) S) :
    (A * B).det = 0 := by
  let padA : Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
    Matrix.of fun i q => if h : q.val < n then A i ⟨q.val, h⟩ else 0
  let padB : Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
    Matrix.of fun p j => if h : p.val < n then B ⟨p.val, h⟩ j else 0
  have hmul : A * B = padA * padB := by
    ext i j
    simp only [Matrix.mul_apply, padA, padB, Matrix.of_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
      zero_mul, add_zero]
  have hdetA : padA.det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun i => ?_
    simp [padA]
  rw [hmul, Matrix.det_mul, hdetA, zero_mul]

private def rectCertY {R : Type} [CommRing R] {n : Nat} (i j : Fin (n + 1)) :
    Fin (rectPolyVars n + (rectMatInvPolyAxioms R n).length + rectPolyVars n) :=
  ⟨rectPolyVars n + (rectFlat i j).val, by
    have := (rectFlat i j).isLt; have := rectMatInvPolyAxioms_length R n; omega⟩

/-- Explicit `O(log² n)`-depth `IPS` certificate `1 - det(I_{n+1} + Y)` refuting
`rectMatInvPolyAxioms R n`. -/
def rectMatInvIPSCert (R : Type) [CommRing R] (n : Nat) :
    AlgCircuit R (rectPolyVars n + (rectMatInvPolyAxioms R n).length + rectPolyVars n) :=
  let b0 := AlgBuilder.init R (rectPolyVars n + (rectMatInvPolyAxioms R n).length + rectPolyVars n)
  let sY := emitMatFromFn (n + 1) (n + 1) (fun b i j => b.emitVar (rectCertY i j)) b0
  let s1Y := emitMatFromFn (n + 1) (n + 1) (fun b i j =>
    b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) sY.1
  let sDet := emitBerkowitzDet s1Y.1 s1Y.2
  let sOut := sDet.1.emitOneSub sDet.2
  sOut.1.toCircuit sOut.2

private theorem rectMatInvIPSCert_spec (R : Type) [CommRing R] {S : Type} [CommRing S]
    (n : Nat) (ι : R →+* S)
    (xyz : Fin (rectPolyVars n + (rectMatInvPolyAxioms R n).length + rectPolyVars n) → S) :
    let Y : Matrix (Fin (n + 1)) (Fin (n + 1)) S := Matrix.of fun i j => xyz (rectCertY i j)
    let C := rectMatInvIPSCert R n
    C.size ≤ 20 * (n + 3) ^ 5 ∧
    C.depth ≤ 14 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
    C.formalDegree ≤ 8 * (n + 3) ^ 2 ∧
    C.evalHom ι xyz = 1 - (1 + Y).det := by
  intro Y C
  let L := Nat.log2 (n + 3) + 1
  have hL_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by dsimp only [L]; omega)
  let N := rectPolyVars n + (rectMatInvPolyAxioms R n).length + rectPolyVars n
  dsimp only [C, rectMatInvIPSCert]
  have hs0 : (AlgBuilder.init R N).Seeded := AlgBuilder.IsPrefix.refl _
  have hg0 : (AlgBuilder.init R N).gates.length = 3 := rfl
  have hY := emitVarMat_wb hs0 (fun (i j : Fin (n + 1)) => rectCertY i j) ι xyz
  let sY := emitMatFromFn (n + 1) (n + 1) (fun b i j => b.emitVar (rectCertY i j))
    (AlgBuilder.init R N)
  have hsY : sY.1.Seeded := hs0.mono hY.1
  have h1Y := emitOneAddMat_wb hsY hY.2.2.2 ι xyz
  let s1Y := emitMatFromFn (n + 1) (n + 1)
    (fun b i j => b.emitAdd (if i = j then 1 else 0) (sY.2 i j)) sY.1
  have hs1Y : s1Y.1.Seeded := hsY.mono h1Y.1
  have h1Y_wb : MatWireBounded s1Y.1 1 1 s1Y.2 := by
    have hb := h1Y.2.2.2; rw [Nat.max_self] at hb; exact hb
  have hDet := emitBerkowitzDet_spec hs1Y h1Y_wb ι xyz
  let sDet := emitBerkowitzDet s1Y.1 s1Y.2
  have hsDet : sDet.1.Seeded := hs1Y.mono hDet.1
  have hOut := emitOneSub_wb hsDet hDet.2.2.2 ι xyz
  let sOut := sDet.1.emitOneSub sDet.2
  obtain ⟨hp5_32, _, hp5_2, _⟩ := pow5_dominates (by omega : 2 ≤ n + 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hadd3 : n + 1 + 2 = n + 3 := rfl
    have hY_len : sY.1.gates.length ≤ 3 + (n + 1) * (n + 1) := by simpa only [hg0] using hY.2.1
    have hstep : sOut.1.gates.length + 1 ≤ 6 + 2 * ((n + 1) * (n + 1)) + 17 * (n + 3) ^ 5 := by
      calc sOut.1.gates.length + 1
          = sDet.1.gates.length + 2 + 1 := by rw [hOut.2.1]
        _ ≤ (s1Y.1.gates.length + 17 * (n + 1 + 2) ^ 5) + 2 + 1 := by gcongr; exact hDet.2.1
        _ ≤ ((sY.1.gates.length + (n + 1) * (n + 1)) + 17 * (n + 1 + 2) ^ 5) + 2 + 1 := by
            gcongr; exact h1Y.2.1
        _ ≤ (((3 + (n + 1) * (n + 1)) + (n + 1) * (n + 1)) + 17 * (n + 1 + 2) ^ 5) + 2 + 1 := by
            gcongr
        _ = 6 + 2 * ((n + 1) * (n + 1)) + 17 * (n + 3) ^ 5 := by rw [hadd3]; ring
    have hsq : (n + 1) * (n + 1) ≤ (n + 3) ^ 5 := le_trans (by nlinarith) hp5_2
    change sOut.1.gates.length + 1 ≤ 20 * (n + 3) ^ 5
    omega
  · rw [AlgBuilder.depth_toCircuit]
    have hd := hOut.2.2.2.depth_le
    have hadd3 : n + 1 + 2 = n + 3 := rfl
    rw [hadd3] at hd
    refine hd.trans ?_
    dsimp only [L] at *; omega
  · rw [AlgBuilder.formalDegree_toCircuit]
    have hd := hOut.2.2.2.deg_le
    have hadd3 : n + 1 + 2 = n + 3 := rfl
    rw [hadd3] at hd
    simpa only [Nat.mul_one] using hd
  · rw [AlgBuilder.evalHom_toCircuit, hOut.2.2.1, hDet.2.2.1, h1Y.2.2.1, hY.2.2.1]

/-- **Hrubeš–Tzameret `O(log² n)`-Depth Polynomial-Size `IPS` Refutation of Rectangular
`A_{n+1, n} · B_{n, n+1} = I_{n+1}` (`ips_refutes_rect_matrix_identity_poly`):**
Over every `[CommRing R]`, `rectMatInvPolyAxioms R n` admits an explicit `IPSProof R` certificate
of circuit size `≤ 20 * (n + 3)^5`, depth `≤ 14 * (log₂(n + 3) + 1)^2`, and degree
`≤ 8 * (n + 3)^2`. -/
theorem ips_refutes_rect_matrix_identity_poly (R : Type) [CommRing R] (n : Nat) :
    ∃ π : IPSProof R (rectMatInvPolyAxioms R n),
      π.size ≤ 20 * (n + 3) ^ 5 ∧
      π.cert.depth ≤ 14 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
      π.formalDegree ≤ 8 * (n + 3) ^ 2 := by
  have hsp0 := rectMatInvIPSCert_spec R n (RingHom.id R) (fun _ => 0)
  let axs := rectMatInvPolyAxioms R n
  let π : IPSProof R axs :=
    mkIPSProof_of_evalHom axs (rectMatInvIPSCert R n)
      (fun {S} _ ι xyz hy0 => by
        have hsp := rectMatInvIPSCert_spec R n ι xyz
        rw [hsp.2.2.2]
        have hlen : axs.length = (n + 1) * (n + 1) := rectMatInvPolyAxioms_length R n
        have hY0 : (Matrix.of fun i j : Fin (n + 1) => xyz (rectCertY i j)) = 0 := by
          ext i j
          exact hy0 ⟨(rectFlat i j).val, by have := (rectFlat i j).isLt; omega⟩
        rw [hY0, add_zero, Matrix.det_one, sub_self])
      (fun {S} _ ι x xyz _ hy => by
        have hsp := rectMatInvIPSCert_spec R n ι xyz
        rw [hsp.2.2.2]
        let A : Matrix (Fin (n + 1)) (Fin n) S := Matrix.of fun p k => x (rectVarA p k)
        let B : Matrix (Fin n) (Fin (n + 1)) S := Matrix.of fun k q => x (rectVarB k q)
        have hlen : axs.length = (n + 1) * (n + 1) := rectMatInvPolyAxioms_length R n
        have hY_eq : (Matrix.of fun i j : Fin (n + 1) => xyz (rectCertY i j)) =
            (A * B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) - 1 := by
          ext i j
          dsimp only [Matrix.of_apply, rectCertY]
          have hj := hy ⟨(rectFlat i j).val, by have := (rectFlat i j).isLt; omega⟩
          rw [hj]
          have hlt : (rectFlat i j).val < (n + 1) * (n + 1) := (rectFlat i j).isLt
          have hget : axs[(rectFlat i j).val]'(by omega) = rectMatMulSubIdEntryCirc R n i j := by
            simp only [axs, rectMatInvPolyAxioms, List.getElem_map, List.getElem_finRange]
            rw [show (Fin.cast _ _) = rectFlat i j from Fin.ext rfl, unflatSq_rectFlat]
          rw [hget]
          exact rectMatMulSubIdEntryCirc_eval n i j ι x
        rw [hY_eq]
        have h1AB : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) S) +
            ((A * B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) - 1) = A * B := by abel
        rw [h1AB, det_rect_mul_eq_zero A B, sub_zero])
  exact ⟨π, hsp0.1, hsp0.2.1, hsp0.2.2.1⟩

end PNP.HardMatrixIdentitiesIPS
