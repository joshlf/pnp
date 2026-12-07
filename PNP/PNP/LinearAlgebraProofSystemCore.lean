/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Soltys–Cook Linear Algebra Proof Systems (`LA` / `LAP`) & Hard Matrix Identity Reductions

Formalizes the three-sorted quantifier-free linear algebra proof systems **`LA`** and **`LAP`**
of Soltys & Cook (*The proof complexity of linear algebra*, Annals of Pure and Applied Logic
130(1–3):277–323, 2004) over arbitrary commutative rings `[CommRing R]`, together with
unconditional semantic soundness and explicit polynomial-size mutual reductions among the core
hard matrix identities (`HM1`–`HM4`):

1. **Dynamic Dimension-Tracked Matrices (`DynMat R`, Section 1):**
   - Defines dimension-tracked matrices `DynMat R` over any `[CommRing R]` with computable
     `List.range`-based matrix multiplication, addition, negation, scalar multiplication, transpose,
     block concatenation (`hcat`, `vcat`), submatrix extraction (`sub`), matrix powering (`pow`),
     and iterated matrix product (`iterProd`), plus exact bridges to Mathlib's `Matrix` API
     (`DynMat.ofMatrix`, `DynMat.toMatrix`, crediting Mathlib's `Matrix` / `Adjugate` / `Charpoly`
     libraries).
   - Proves all ring, transpose, block-decomposition, and powering identities choice-free over
     every `[CommRing R]`.

2. **Three-Sorted Language of `LA` and `LAP` (Section 2):**
   - Defines mutually recursive index terms (`IdxTerm`), ring scalar terms (`ScalarTerm`, including
     entry access `sentry` and finite summation `ssum`), and matrix terms (`MatTerm`, including
     zero/identity matrices, ring operations, transpose, horizontal/vertical block concatenation,
     submatrices, entrywise comprehension `mlambda`, and the `LAP` extensions `mpow` and
     `miterProd`), together with `isLA` fragment classification, capture-safe index substitution,
     and universal `[CommRing R]` semantics.

3. **Quantifier-Free Sequent Calculus `LAProof` / `LAPProof` & Soundness (Section 3):**
   - Formalizes the quantifier-free sequent calculus `LAProof frag S` (`LAFragment.la` and
     `LAFragment.lap`) with structural, equality/congruence, index arithmetic + induction,
     commutative-ring scalar, `Σ`-summation, matrix dimension/entry/ring/block/extensionality, and
     `LAP` powering / iterated-product rules, equipped with explicit syntactic `proofSize`.
   - Proves **unconditional soundness (`laProof_sound`, `lapProof_sound`)** over every commutative
     ring `[CommRing R]`, choice-free.

4. **Soltys–Cook Core Hard Matrix Identities (`HMatrixId`) & Mutual Reductions (Section 4):**
   - Formalizes `HM1` (`AB = I → BA = I`, over arbitrary `[CommRing R]` and concretely over
     `ZMod 2`), `HM2` (`det(AB) = det(A) · det(B)`), `HM3` (Cayley–Hamilton `χ_A(A) = 0`), and
     `HM4` (adjugate identity `A · adj(A) = det(A) · I = adj(A) · A`); see also Tzameret & Cook
     (*Uniform circuits for division: consequences and barriers*, JACM 68(6):1–43, 2021) for
     uniform `NC²` and hard matrix identity proof complexity, and `cslib`'s Turing-machine `ZMod`
     linear algebra library alongside Mathlib's `Matrix.aeval_self_charpoly`.
   - Proves the **Soltys–Cook Mutual Reduction Theorem inside `LA` / `LAP`
     (`la_hm_identities_mutual_reductions`)** with explicit polynomial `proofSize` bounds and zero
     division:
     - `la_hm2_hm4_imp_hm1`: inside pure `LA`, `HM2` + `HM4` derive `HM1` (`AB = I → BA = I`) in
       constant proof size via `adj(A) = det(A) · B` and `BA = det(B) · adj(A) · A = I`;
     - `lap_hm3_imp_hm4` / `lap_hm4_imp_hm3`: inside `LAP`, monic Cayley–Hamilton (`HM3`) is
       equivalent to the polynomial adjugate identity (`HM4`) in quadratic proof size;
     - `lap_hm3_imp_hm1`: inside `LAP`, monic Cayley–Hamilton (`HM3`) alone derives `HM1`
       (`AB = I → BA = I`) in polynomial proof size via `A^j B^k = B^{k-j}` and `A = -∑ c_k B^{k-1}`.
-/

namespace PNP.LinearAlgebraProofSystem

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

/-! ## Section 1: Dynamic Dimension-Tracked Matrices (`DynMat R`) -/

/-- Finite sum of `f 0 + ... + f (n - 1)` in any additive monoid, computable via `List.range`. -/
def rangeSum {R : Type} [Zero R] [Add R] (n : Nat) (f : Nat → R) : R :=
  ((List.range n).map f).sum

/-- `rangeSum 0 f = 0`. -/
@[simp] theorem rangeSum_zero {R : Type} [AddCommMonoid R] (f : Nat → R) :
    rangeSum 0 f = 0 := rfl

/-- Step recurrence `rangeSum (n + 1) f = rangeSum n f + f n`. -/
theorem rangeSum_succ {R : Type} [AddCommMonoid R] (n : Nat) (f : Nat → R) :
    rangeSum (n + 1) f = rangeSum n f + f n := by
  simp only [rangeSum, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]

/-- Extensionality for `rangeSum` on indices `< n`. -/
theorem rangeSum_congr {R : Type} [AddCommMonoid R] {n : Nat} {f g : Nat → R}
    (h : ∀ k < n, f k = g k) : rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h n (Nat.lt_succ_self n)]

/-- `rangeSum` of the constant `0` function is `0`. -/
theorem rangeSum_zero_fn {R : Type} [AddCommMonoid R] (n : Nat) :
    rangeSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rangeSum_succ, ih, add_zero]

/-- Pointwise addition distributes over `rangeSum`. -/
theorem rangeSum_add {R : Type} [AddCommMonoid R] (n : Nat) (f g : Nat → R) :
    rangeSum n (fun k => f k + g k) = rangeSum n f + rangeSum n g := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ, rangeSum_succ, ih]
      ac_rfl

/-- Negation distributes over `rangeSum`. -/
theorem rangeSum_neg {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    rangeSum n (fun k => -f k) = -rangeSum n f := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ, ih]; ring

/-- Left scalar multiplication distributes over `rangeSum`. -/
theorem rangeSum_mul_left {R : Type} [CommRing R] (n : Nat) (c : R) (f : Nat → R) :
    rangeSum n (fun k => c * f k) = c * rangeSum n f := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ, ih]; ring

/-- Right scalar multiplication distributes over `rangeSum`. -/
theorem rangeSum_mul_right {R : Type} [CommRing R] (n : Nat) (f : Nat → R) (c : R) :
    rangeSum n (fun k => f k * c) = rangeSum n f * c := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, rangeSum_succ, ih]; ring

/-- Fubini swap for nested `rangeSum`. -/
theorem rangeSum_swap {R : Type} [AddCommMonoid R] (m n : Nat) (f : Nat → Nat → R) :
    rangeSum m (fun i => rangeSum n (fun j => f i j)) =
      rangeSum n (fun j => rangeSum m (fun i => f i j)) := by
  induction m with
  | zero =>
      rw [rangeSum_zero]
      exact (rangeSum_zero_fn n).symm
  | succ m ih =>
      rw [rangeSum_succ, ih, ← rangeSum_add]
      exact rangeSum_congr (fun j _ => (rangeSum_succ m (fun i => f i j)).symm)

/-- Kronecker-delta extraction from `rangeSum`. -/
theorem rangeSum_ite_eq {R : Type} [CommRing R] (n i : Nat) (f : Nat → R) :
    rangeSum n (fun k => if k = i then f k else 0) = if i < n then f i else 0 := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, ih]
      by_cases hni : n = i
      · subst hni
        simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_succ_self, zero_add]
      · have hne : (n = i) ↔ False := iff_false_intro hni
        simp only [hne, ↓reduceIte, add_zero]
        by_cases hlt : i < n
        · have hlt' : i < n + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt', ↓reduceIte]
        · have hlt' : ¬ (i < n + 1) := by omega
          simp only [hlt, hlt', ↓reduceIte]

/-- Kronecker-delta extraction with reversed equality `i = k`. -/
theorem rangeSum_ite_eq' {R : Type} [CommRing R] (n i : Nat) (f : Nat → R) :
    rangeSum n (fun k => if i = k then f k else 0) = if i < n then f i else 0 := by
  rw [← rangeSum_ite_eq n i f]
  exact rangeSum_congr fun k _ => by
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := Ne.symm h
      simp [h, h']

/-- Splitting `rangeSum (a + b) f = rangeSum a f + rangeSum b (fun k => f (a + k))`. -/
theorem rangeSum_add_split {R : Type} [AddCommMonoid R] (a b : Nat) (f : Nat → R) :
    rangeSum (a + b) f = rangeSum a f + rangeSum b (fun k => f (a + k)) := by
  induction b with
  | zero => simp [rangeSum]
  | succ b ih =>
      rw [← Nat.add_assoc, rangeSum_succ, ih, rangeSum_succ, add_assoc]

/-- Bridge between computable `rangeSum n` and Mathlib's `Finset.sum` over `Fin n`. -/
theorem rangeSum_eq_finset_sum {R : Type} [AddCommMonoid R] (n : Nat) (f : Fin n → R) :
    rangeSum n (fun k => if h : k < n then f ⟨k, h⟩ else 0) = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
      rw [rangeSum_succ, Fin.sum_univ_castSucc]
      have hlast : (if h : n < n + 1 then f ⟨n, h⟩ else 0) = f (Fin.last n) := by
        simp [Fin.last]
      rw [hlast]
      congr 1
      rw [← ih (fun k => f k.castSucc)]
      exact rangeSum_congr fun k hk => by
        have hk' : k < n + 1 := Nat.lt_succ_of_lt hk
        simp [hk, hk', Fin.castSucc]

/-- Dynamic dimension-tracked matrix over `R`: stores explicit `rows`, `cols`, and an entry
function canonicalized to `0` outside `[0, rows) × [0, cols)`. -/
@[ext]
structure DynMat (R : Type) [Zero R] where
  rows : Nat
  cols : Nat
  entry : Nat → Nat → R
  out_of_bounds : ∀ i j, rows ≤ i ∨ cols ≤ j → entry i j = 0

/-- Construct a `DynMat R` from dimensions `(r, c)` and an arbitrary entry function. -/
def DynMat.ofFn {R : Type} [Zero R] (r c : Nat) (f : Nat → Nat → R) : DynMat R where
  rows := r
  cols := c
  entry i j := if i < r ∧ j < c then f i j else 0
  out_of_bounds i j h := by
    have hn : ¬ (i < r ∧ j < c) := by omega
    simp only [hn, ↓reduceIte]

/-- Entry evaluation of `DynMat.ofFn` in bounds. -/
@[simp] theorem DynMat.ofFn_entry_lt {R : Type} [Zero R] {r c i j : Nat}
    (f : Nat → Nat → R) (hi : i < r) (hj : j < c) :
    (DynMat.ofFn r c f).entry i j = f i j := by
  simp only [DynMat.ofFn, hi, hj, and_self, ↓reduceIte]

/-- Row count of `DynMat.ofFn r c f` is `r`. -/
@[simp] theorem DynMat.ofFn_rows {R : Type} [Zero R] (r c : Nat) (f : Nat → Nat → R) :
    (DynMat.ofFn r c f).rows = r := rfl

/-- Column count of `DynMat.ofFn r c f` is `c`. -/
@[simp] theorem DynMat.ofFn_cols {R : Type} [Zero R] (r c : Nat) (f : Nat → Nat → R) :
    (DynMat.ofFn r c f).cols = c := rfl

/-- Extensionality for `DynMat R` on in-bounds coordinates. -/
theorem DynMat.ext_in_bounds {R : Type} [Zero R] {A B : DynMat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (he : ∀ i < A.rows, ∀ j < A.cols, A.entry i j = B.entry i j) : A = B := by
  apply DynMat.ext hr hc
  funext i j
  by_cases h : i < A.rows ∧ j < A.cols
  · exact he i h.1 j h.2
  · have hA : A.rows ≤ i ∨ A.cols ≤ j := by omega
    have hB : B.rows ≤ i ∨ B.cols ≤ j := by omega
    rw [A.out_of_bounds i j hA, B.out_of_bounds i j hB]

/-- Embed a Mathlib `Matrix (Fin r) (Fin c) R` into `DynMat R`. -/
def DynMat.ofMatrix {R : Type} [Zero R] {r c : Nat} (M : Matrix (Fin r) (Fin c) R) : DynMat R :=
  DynMat.ofFn r c fun i j => if h : i < r ∧ j < c then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Project a `DynMat R` to a Mathlib `Matrix (Fin A.rows) (Fin A.cols) R`. -/
def DynMat.toMatrix {R : Type} [Zero R] (A : DynMat R) : Matrix (Fin A.rows) (Fin A.cols) R :=
  Matrix.of fun i j => A.entry i.val j.val

/-- Round-trip: `(DynMat.ofMatrix M).entry i.val j.val = M i j`. -/
@[simp] theorem DynMat.ofMatrix_entry {R : Type} [Zero R] {r c : Nat}
    (M : Matrix (Fin r) (Fin c) R) (i : Fin r) (j : Fin c) :
    (DynMat.ofMatrix M).entry i.val j.val = M i j := by
  simp only [DynMat.ofMatrix, DynMat.ofFn_entry_lt _ i.isLt j.isLt, i.isLt, j.isLt,
    and_self, ↓reduceDIte, Fin.eta]

/-- Round-trip: `DynMat.ofMatrix A.toMatrix = A`. -/
@[simp] theorem DynMat.ofMatrix_toMatrix {R : Type} [Zero R] (A : DynMat R) :
    DynMat.ofMatrix A.toMatrix = A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  exact DynMat.ofMatrix_entry A.toMatrix ⟨i, hi⟩ ⟨j, hj⟩

/-- Zero matrix `0_{r, c}`. -/
def DynMat.zero {R : Type} [Zero R] (r c : Nat) : DynMat R :=
  DynMat.ofFn r c fun _ _ => 0

/-- Identity matrix `I_n`. -/
def DynMat.id {R : Type} [Zero R] [One R] (n : Nat) : DynMat R :=
  DynMat.ofFn n n fun i j => if i = j then 1 else 0

/-- Entrywise matrix addition `A + B` (preserving `A`'s dimensions). -/
def DynMat.add {R : Type} [Zero R] [Add R] (A B : DynMat R) : DynMat R :=
  DynMat.ofFn A.rows A.cols fun i j => A.entry i j + B.entry i j

/-- Entrywise matrix negation `-A`. -/
def DynMat.neg {R : Type} [Zero R] [Neg R] (A : DynMat R) : DynMat R :=
  DynMat.ofFn A.rows A.cols fun i j => -A.entry i j

/-- Scalar multiplication `s • A`. -/
def DynMat.smul {R : Type} [Zero R] [Mul R] (s : R) (A : DynMat R) : DynMat R :=
  DynMat.ofFn A.rows A.cols fun i j => s * A.entry i j

/-- Computable matrix product `A * B` of shape `(A.rows × B.cols)` summing over `k < A.cols`. -/
def DynMat.mul {R : Type} [Zero R] [Add R] [Mul R] (A B : DynMat R) : DynMat R :=
  DynMat.ofFn A.rows B.cols fun i j => rangeSum A.cols fun k => A.entry i k * B.entry k j

/-- Matrix transpose `Aᵀ`. -/
def DynMat.trans {R : Type} [Zero R] (A : DynMat R) : DynMat R :=
  DynMat.ofFn A.cols A.rows fun i j => A.entry j i

/-- Horizontal block concatenation `[A | B]` of shape `(A.rows × (A.cols + B.cols))`. -/
def DynMat.hcat {R : Type} [Zero R] (A B : DynMat R) : DynMat R :=
  DynMat.ofFn A.rows (A.cols + B.cols) fun i j =>
    if j < A.cols then A.entry i j else B.entry i (j - A.cols)

/-- Vertical block concatenation `[A ; B]` of shape `((A.rows + B.rows) × A.cols)`. -/
def DynMat.vcat {R : Type} [Zero R] (A B : DynMat R) : DynMat R :=
  DynMat.ofFn (A.rows + B.rows) A.cols fun i j =>
    if i < A.rows then A.entry i j else B.entry (i - A.rows) j

/-- Contiguous submatrix `sub(A, r₀, c₀, r, c)` of shape `(r × c)` starting at `(r₀, c₀)`. -/
def DynMat.sub {R : Type} [Zero R] (A : DynMat R) (r₀ c₀ r c : Nat) : DynMat R :=
  DynMat.ofFn r c fun i j => A.entry (r₀ + i) (c₀ + j)

/-- Square matrix power `A ^ k` initialized at `I_{A.rows}`. -/
def DynMat.pow {R : Type} [Zero R] [One R] [Add R] [Mul R] (A : DynMat R) : Nat → DynMat R
  | 0 => DynMat.id A.rows
  | k + 1 => DynMat.mul (DynMat.pow A k) A

/-- Iterated left-to-right matrix product `∏_{k=0}^{b-1} M(k)` initialized at `I_dim`. -/
def DynMat.iterProd {R : Type} [Zero R] [One R] [Add R] [Mul R]
    (dim : Nat) (M : Nat → DynMat R) : Nat → DynMat R
  | 0 => DynMat.id dim
  | b + 1 => DynMat.mul (DynMat.iterProd dim M b) (M b)

/-- `DynMat.ofMatrix` preserves identity matrices. -/
theorem DynMat.ofMatrix_one {R : Type} [CommRing R] (n : Nat) :
    DynMat.ofMatrix (1 : Matrix (Fin n) (Fin n) R) = DynMat.id n := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.ofMatrix, DynMat.ofFn] at hi hj
  exact (DynMat.ofMatrix_entry (1 : Matrix (Fin n) (Fin n) R) ⟨i, hi⟩ ⟨j, hj⟩).trans
    (by simp only [DynMat.id, DynMat.ofFn_entry_lt _ hi hj, Matrix.one_apply, Fin.mk.injEq])

/-- `DynMat.ofMatrix` preserves matrix multiplication. -/
theorem DynMat.ofMatrix_mul {R : Type} [CommRing R] {r m c : Nat}
    (A : Matrix (Fin r) (Fin m) R) (B : Matrix (Fin m) (Fin c) R) :
    DynMat.ofMatrix (A * B) = DynMat.mul (DynMat.ofMatrix A) (DynMat.ofMatrix B) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.ofMatrix, DynMat.ofFn] at hi hj
  refine (DynMat.ofMatrix_entry (A * B) ⟨i, hi⟩ ⟨j, hj⟩).trans ?_
  rw [Matrix.mul_apply, ← rangeSum_eq_finset_sum m (fun k => A ⟨i, hi⟩ k * B k ⟨j, hj⟩)]
  have hR : (DynMat.mul (DynMat.ofMatrix A) (DynMat.ofMatrix B)).entry i j =
      rangeSum m (fun k => (DynMat.ofMatrix A).entry i k * (DynMat.ofMatrix B).entry k j) :=
    DynMat.ofFn_entry_lt _ hi hj
  rw [hR]
  refine rangeSum_congr fun k _ => ?_
  by_cases hk : k < m
  · simp only [hk, ↓reduceDIte]
    rw [show (DynMat.ofMatrix A).entry i k = A ⟨i, hi⟩ ⟨k, hk⟩ from
          DynMat.ofMatrix_entry A ⟨i, hi⟩ ⟨k, hk⟩,
        show (DynMat.ofMatrix B).entry k j = B ⟨k, hk⟩ ⟨j, hj⟩ from
          DynMat.ofMatrix_entry B ⟨k, hk⟩ ⟨j, hj⟩]
  · simp only [hk, ↓reduceDIte]
    have ho : (DynMat.ofMatrix A).cols ≤ k := by
      dsimp only [DynMat.ofMatrix, DynMat.ofFn]; omega
    rw [(DynMat.ofMatrix A).out_of_bounds i k (Or.inr ho), zero_mul]

/-- `DynMat.ofMatrix` preserves matrix powers. -/
theorem DynMat.ofMatrix_pow {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (k : Nat) :
    DynMat.ofMatrix (A ^ k) = DynMat.pow (DynMat.ofMatrix A) k := by
  induction k with
  | zero => exact DynMat.ofMatrix_one n
  | succ k ih => rw [pow_succ, DynMat.ofMatrix_mul, ih]; rfl

/-- `DynMat.add` is commutative on matching dimensions. -/
theorem DynMat.add_comm {R : Type} [CommRing R] {A B : DynMat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) : DynMat.add A B = DynMat.add B A := by
  refine DynMat.ext_in_bounds hr hc fun i hi j hj => ?_
  dsimp only [DynMat.add, DynMat.ofFn] at hi hj
  have hiB : i < B.rows := hr ▸ hi
  have hjB : j < B.cols := hc ▸ hj
  rw [DynMat.add, DynMat.ofFn_entry_lt _ hi hj, DynMat.add, DynMat.ofFn_entry_lt _ hiB hjB,
    _root_.add_comm]

/-- `DynMat.add` is associative on matching dimensions. -/
theorem DynMat.add_assoc {R : Type} [CommRing R] {A B C : DynMat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) :
    DynMat.add (DynMat.add A B) C = DynMat.add A (DynMat.add B C) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.add, DynMat.ofFn] at hi hj
  have hiB : i < B.rows := hr ▸ hi
  have hjB : j < B.cols := hc ▸ hj
  have hiAB : i < (DynMat.add A B).rows := hi
  have hjAB : j < (DynMat.add A B).cols := hj
  rw [DynMat.add, DynMat.ofFn_entry_lt _ hiAB hjAB, DynMat.add, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.add, DynMat.ofFn_entry_lt _ hi hj, DynMat.add, DynMat.ofFn_entry_lt _ hiB hjB,
    _root_.add_assoc]

/-- Right zero identity `A + 0 = A`. -/
theorem DynMat.add_zero {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.add A (DynMat.zero A.rows A.cols) = A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.add, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.add, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj, _root_.add_zero]

/-- Right additive inverse `A + (-A) = 0`. -/
theorem DynMat.add_neg {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.add A (DynMat.neg A) = DynMat.zero A.rows A.cols := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.add, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.add, DynMat.neg, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj,
    add_neg_cancel]

/-- Matrix negation equals scaling by `-1`. -/
theorem DynMat.neg_eq_smul {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.neg A = DynMat.smul (-1 : R) A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.neg, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.neg, DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj, neg_mul, one_mul]

/-- Scalar identity `1 • A = A`. -/
theorem DynMat.smul_one {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.smul (1 : R) A = A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, one_mul]

/-- Scalar zero `0 • A = 0`. -/
theorem DynMat.smul_zero {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.smul (0 : R) A = DynMat.zero A.rows A.cols := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.smul, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj, zero_mul]

/-- Scalar multiplication associativity `s • (t • A) = (s * t) • A`. -/
theorem DynMat.smul_mul {R : Type} [CommRing R] (s t : R) (A : DynMat R) :
    DynMat.smul s (DynMat.smul t A) = DynMat.smul (s * t) A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.smul, DynMat.ofFn] at hi hj
  have hiS : i < (DynMat.smul t A).rows := hi
  have hjS : j < (DynMat.smul t A).cols := hj
  rw [DynMat.smul, DynMat.ofFn_entry_lt _ hiS hjS, DynMat.smul, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.smul, DynMat.ofFn_entry_lt _ hi hj, mul_assoc]

/-- Scalar distributivity `(s + t) • A = s • A + t • A`. -/
theorem DynMat.add_smul {R : Type} [CommRing R] (s t : R) (A : DynMat R) :
    DynMat.smul (s + t) A = DynMat.add (DynMat.smul s A) (DynMat.smul t A) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.smul, DynMat.ofFn] at hi hj
  have hi1 : i < (DynMat.smul s A).rows := hi
  have hj1 : j < (DynMat.smul s A).cols := hj
  rw [DynMat.smul, DynMat.ofFn_entry_lt _ hi hj, DynMat.add, DynMat.ofFn_entry_lt _ hi1 hj1,
    DynMat.smul, DynMat.ofFn_entry_lt _ hi hj, DynMat.smul, DynMat.ofFn_entry_lt _ hi hj, add_mul]

/-- Scalar distributivity over matrix addition `s • (A + B) = s • A + s • B`. -/
theorem DynMat.smul_add {R : Type} [CommRing R] (s : R) (A B : DynMat R) :
    DynMat.smul s (DynMat.add A B) = DynMat.add (DynMat.smul s A) (DynMat.smul s B) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.smul, DynMat.add, DynMat.ofFn] at hi hj
  have hiAB : i < (DynMat.add A B).rows := hi
  have hjAB : j < (DynMat.add A B).cols := hj
  have hiSA : i < (DynMat.smul s A).rows := hi
  have hjSA : j < (DynMat.smul s A).cols := hj
  rw [DynMat.smul, DynMat.ofFn_entry_lt _ hiAB hjAB, DynMat.add, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.add, DynMat.ofFn_entry_lt _ hiSA hjSA, DynMat.smul, DynMat.ofFn_entry_lt _ hi hj]
  by_cases hB : i < B.rows ∧ j < B.cols
  · rw [DynMat.smul, DynMat.ofFn_entry_lt _ hB.1 hB.2]; ring
  · have hBo : B.rows ≤ i ∨ B.cols ≤ j := by omega
    have hBs : (DynMat.smul s B).entry i j = 0 := (DynMat.smul s B).out_of_bounds i j hBo
    rw [B.out_of_bounds i j hBo, hBs]; ring

/-- Matrix multiplication associativity `(A * B) * C = A * (B * C)` when `A.cols = B.rows`. -/
theorem DynMat.mul_assoc {R : Type} [CommRing R] {A B C : DynMat R}
    (hAB : A.cols = B.rows) :
    DynMat.mul (DynMat.mul A B) C = DynMat.mul A (DynMat.mul B C) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj]
  have hL : rangeSum B.cols (fun l => (DynMat.ofFn A.rows B.cols fun i j =>
      rangeSum A.cols fun k => A.entry i k * B.entry k j).entry i l * C.entry l j) =
      rangeSum B.cols (fun l => rangeSum A.cols fun k => A.entry i k * B.entry k l * C.entry l j) :=
    rangeSum_congr fun l hl => by
      rw [DynMat.ofFn_entry_lt _ hi hl, ← rangeSum_mul_right]
  have hR : rangeSum A.cols (fun k => A.entry i k * (DynMat.ofFn B.rows C.cols fun k j =>
      rangeSum B.cols fun l => B.entry k l * C.entry l j).entry k j) =
      rangeSum A.cols (fun k => rangeSum B.cols fun l => A.entry i k * (B.entry k l * C.entry l j)) :=
    rangeSum_congr fun k hk => by
      have hkB : k < B.rows := hAB ▸ hk
      rw [DynMat.ofFn_entry_lt _ hkB hj, ← rangeSum_mul_left]
  rw [hL, hR, rangeSum_swap]
  exact rangeSum_congr fun k _ => rangeSum_congr fun l _ => _root_.mul_assoc _ _ _

/-- Left identity `I_{A.rows} * A = A`. -/
theorem DynMat.id_mul {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.mul (DynMat.id A.rows) A = A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.id, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.id, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj]
  have h1 : rangeSum A.rows (fun k =>
      (DynMat.ofFn A.rows A.rows fun i j => if i = j then (1 : R) else 0).entry i k * A.entry k j) =
      rangeSum A.rows (fun k => if i = k then A.entry k j else 0) :=
    rangeSum_congr fun k hk => by
      rw [DynMat.ofFn_entry_lt _ hi hk]
      by_cases h : i = k <;> simp [h]
  rw [h1, rangeSum_ite_eq', ite_pos hi]

/-- Right identity `A * I_{A.cols} = A`. -/
theorem DynMat.mul_id {R : Type} [CommRing R] (A : DynMat R) :
    DynMat.mul A (DynMat.id A.cols) = A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.id, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.id, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj]
  have h1 : rangeSum A.cols (fun k =>
      A.entry i k * (DynMat.ofFn A.cols A.cols fun i j => if i = j then (1 : R) else 0).entry k j) =
      rangeSum A.cols (fun k => if k = j then A.entry i k else 0) :=
    rangeSum_congr fun k hk => by
      rw [DynMat.ofFn_entry_lt _ hk hj]
      by_cases h : k = j <;> simp [h]
  rw [h1, rangeSum_ite_eq, ite_pos hj]

/-- Left zero absorption `0_{r, m} * A = 0_{r, A.cols}`. -/
theorem DynMat.zero_mul {R : Type} [CommRing R] (r m : Nat) (A : DynMat R) :
    DynMat.mul (DynMat.zero r m) A = DynMat.zero r A.cols := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj]
  have h : rangeSum m (fun k =>
      (DynMat.ofFn r m fun _ _ => (0 : R)).entry i k * A.entry k j) =
      rangeSum m (fun _ => (0 : R)) :=
    rangeSum_congr fun k hk => by rw [DynMat.ofFn_entry_lt _ hi hk, MulZeroClass.zero_mul]
  rw [h, rangeSum_zero_fn]

/-- Right zero absorption `A * 0_{m, c} = 0_{A.rows, c}`. -/
theorem DynMat.mul_zero {R : Type} [CommRing R] (A : DynMat R) (m c : Nat) :
    DynMat.mul A (DynMat.zero m c) = DynMat.zero A.rows c := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.zero, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj]
  have h : rangeSum A.cols (fun k =>
      A.entry i k * (DynMat.ofFn m c fun _ _ => (0 : R)).entry k j) =
      rangeSum A.cols (fun _ => (0 : R)) :=
    rangeSum_congr fun k _ => by
      by_cases hk : k < m
      · rw [DynMat.ofFn_entry_lt _ hk hj, MulZeroClass.mul_zero]
      · rw [(DynMat.ofFn m c fun _ _ => (0 : R)).out_of_bounds k j (Or.inl (Nat.not_lt.mp hk)),
          MulZeroClass.mul_zero]
  rw [h, rangeSum_zero_fn]

/-- Left distributivity `A * (B + C) = A * B + A * C` when `A.cols = B.rows` and `B, C` match. -/
theorem DynMat.mul_add {R : Type} [CommRing R] {A B C : DynMat R}
    (hAB : A.cols = B.rows) (_hBCr : B.rows = C.rows) (hBCc : B.cols = C.cols) :
    DynMat.mul A (DynMat.add B C) = DynMat.add (DynMat.mul A B) (DynMat.mul A C) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.add, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have hjC : j < C.cols := hBCc ▸ hj
  dsimp only [DynMat.mul, DynMat.add, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hjC, ← rangeSum_add]
  exact rangeSum_congr fun k hk => by
    have hkB : k < B.rows := hAB ▸ hk
    rw [DynMat.ofFn_entry_lt _ hkB hj]; ring

/-- Right distributivity `(A + B) * C = A * C + B * C` when `A, B` have matching dimensions. -/
theorem DynMat.add_mul {R : Type} [CommRing R] {A B C : DynMat R}
    (hr : A.rows = B.rows) (hc : A.cols = B.cols) :
    DynMat.mul (DynMat.add A B) C = DynMat.add (DynMat.mul A C) (DynMat.mul B C) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.add, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have hiB : i < B.rows := hr ▸ hi
  dsimp only [DynMat.mul, DynMat.add, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hiB hj, ← hc, ← rangeSum_add]
  exact rangeSum_congr fun k hk => by
    rw [DynMat.ofFn_entry_lt _ hi hk]; ring

/-- Left scalar pullout `(s • A) * B = s • (A * B)`. -/
theorem DynMat.smul_mul_left {R : Type} [CommRing R] (s : R) (A B : DynMat R) :
    DynMat.mul (DynMat.smul s A) B = DynMat.smul s (DynMat.mul A B) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.ofFn_entry_lt _ hi hj, ← rangeSum_mul_left]
  exact rangeSum_congr fun k hk => by rw [DynMat.ofFn_entry_lt _ hi hk, _root_.mul_assoc]

/-- Right scalar pullout `A * (s • B) = s • (A * B)` when `A.cols = B.rows`. -/
theorem DynMat.smul_mul_right {R : Type} [CommRing R] (s : R) {A B : DynMat R}
    (hAB : A.cols = B.rows) :
    DynMat.mul A (DynMat.smul s B) = DynMat.smul s (DynMat.mul A B) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.mul, DynMat.smul, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.ofFn_entry_lt _ hi hj, ← rangeSum_mul_left]
  exact rangeSum_congr fun k hk => by
    have hkB : k < B.rows := hAB ▸ hk
    rw [DynMat.ofFn_entry_lt _ hkB hj]; ring

/-- Transpose involution `(Aᵀ)ᵀ = A`. -/
theorem DynMat.trans_trans {R : Type} [Zero R] (A : DynMat R) :
    DynMat.trans (DynMat.trans A) = A := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.trans, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.trans, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hj hi]

/-- Transpose of product `(A * B)ᵀ = Bᵀ * Aᵀ` when `A.cols = B.rows`. -/
theorem DynMat.trans_mul {R : Type} [CommRing R] {A B : DynMat R} (hAB : A.cols = B.rows) :
    DynMat.trans (DynMat.mul A B) = DynMat.mul (DynMat.trans B) (DynMat.trans A) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.trans, DynMat.mul, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  dsimp only [DynMat.trans, DynMat.mul, DynMat.ofFn_rows, DynMat.ofFn_cols]
  rw [DynMat.ofFn_entry_lt _ hi hj, DynMat.ofFn_entry_lt _ hj hi,
    DynMat.ofFn_entry_lt _ hi hj, ← hAB]
  exact rangeSum_congr fun k hk => by
    rw [DynMat.ofFn_entry_lt _ hi hk, DynMat.ofFn_entry_lt _ hk hj, _root_.mul_comm]

/-- Horizontal block decomposition `A = [sub(A, 0, 0, r, k) | sub(A, 0, k, r, c - k)]` for `k ≤ c`. -/
theorem DynMat.hcat_sub {R : Type} [Zero R] (A : DynMat R) (k : Nat) (hk : k ≤ A.cols) :
    DynMat.hcat (DynMat.sub A 0 0 A.rows k) (DynMat.sub A 0 k A.rows (A.cols - k)) = A := by
  refine DynMat.ext_in_bounds rfl (by dsimp only [DynMat.hcat, DynMat.sub, DynMat.ofFn_cols]; omega)
    fun i hi j hj => ?_
  dsimp only [DynMat.hcat, DynMat.sub, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have h1 : (DynMat.hcat (DynMat.sub A 0 0 A.rows k) (DynMat.sub A 0 k A.rows (A.cols - k))).entry i j =
      if j < (DynMat.sub A 0 0 A.rows k).cols then (DynMat.sub A 0 0 A.rows k).entry i j
      else (DynMat.sub A 0 k A.rows (A.cols - k)).entry i (j - (DynMat.sub A 0 0 A.rows k).cols) :=
    DynMat.ofFn_entry_lt _ hi hj
  rw [h1]
  have hcol : (DynMat.sub A 0 0 A.rows k).cols = k := rfl
  by_cases hjlt : j < k
  · rw [ite_pos (hcol.symm ▸ hjlt), DynMat.sub, DynMat.ofFn_entry_lt _ hi hjlt,
      Nat.zero_add, Nat.zero_add]
  · have hsub : j - k < A.cols - k := by omega
    rw [ite_neg (hcol.symm ▸ hjlt), hcol, DynMat.sub, DynMat.ofFn_entry_lt _ hi hsub, Nat.zero_add]
    have hadd : k + (j - k) = j := by omega
    rw [hadd]

/-- Vertical block decomposition `A = [sub(A, 0, 0, k, c) ; sub(A, k, 0, r - k, c)]` for `k ≤ r`. -/
theorem DynMat.vcat_sub {R : Type} [Zero R] (A : DynMat R) (k : Nat) (hk : k ≤ A.rows) :
    DynMat.vcat (DynMat.sub A 0 0 k A.cols) (DynMat.sub A k 0 (A.rows - k) A.cols) = A := by
  refine DynMat.ext_in_bounds (by dsimp only [DynMat.vcat, DynMat.sub, DynMat.ofFn_rows]; omega) rfl
    fun i hi j hj => ?_
  dsimp only [DynMat.vcat, DynMat.sub, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have h1 : (DynMat.vcat (DynMat.sub A 0 0 k A.cols) (DynMat.sub A k 0 (A.rows - k) A.cols)).entry i j =
      if i < (DynMat.sub A 0 0 k A.cols).rows then (DynMat.sub A 0 0 k A.cols).entry i j
      else (DynMat.sub A k 0 (A.rows - k) A.cols).entry (i - (DynMat.sub A 0 0 k A.cols).rows) j :=
    DynMat.ofFn_entry_lt _ hi hj
  rw [h1]
  have hrow : (DynMat.sub A 0 0 k A.cols).rows = k := rfl
  by_cases hilt : i < k
  · rw [ite_pos (hrow.symm ▸ hilt), DynMat.sub, DynMat.ofFn_entry_lt _ hilt hj,
      Nat.zero_add, Nat.zero_add]
  · have hsub : i - k < A.rows - k := by omega
    rw [ite_neg (hrow.symm ▸ hilt), hrow, DynMat.sub, DynMat.ofFn_entry_lt _ hsub hj, Nat.zero_add]
    have hadd : k + (i - k) = i := by omega
    rw [hadd]

/-- Block matrix product `A * [B | C] = [A * B | A * C]` when `A.cols = B.rows = C.rows`. -/
theorem DynMat.mul_hcat {R : Type} [CommRing R] {A B C : DynMat R}
    (hAB : A.cols = B.rows) (_hBC : B.rows = C.rows) :
    DynMat.mul A (DynMat.hcat B C) = DynMat.hcat (DynMat.mul A B) (DynMat.mul A C) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.hcat, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have hL : (DynMat.mul A (DynMat.hcat B C)).entry i j =
      rangeSum A.cols (fun k => A.entry i k * (DynMat.hcat B C).entry k j) :=
    DynMat.ofFn_entry_lt _ hi hj
  have hR : (DynMat.hcat (DynMat.mul A B) (DynMat.mul A C)).entry i j =
      if j < (DynMat.mul A B).cols then (DynMat.mul A B).entry i j
      else (DynMat.mul A C).entry i (j - (DynMat.mul A B).cols) :=
    DynMat.ofFn_entry_lt _ hi hj
  rw [hL, hR]
  have hcol : (DynMat.mul A B).cols = B.cols := rfl
  by_cases hjB : j < B.cols
  · rw [ite_pos (hcol.symm ▸ hjB), DynMat.mul, DynMat.ofFn_entry_lt _ hi hjB]
    exact rangeSum_congr fun k hk => by
      have hkB : k < B.rows := hAB ▸ hk
      rw [DynMat.hcat, DynMat.ofFn_entry_lt _ hkB hj, ite_pos hjB]
  · have hjC : j - B.cols < C.cols := by omega
    rw [ite_neg (hcol.symm ▸ hjB), hcol, DynMat.mul, DynMat.ofFn_entry_lt _ hi hjC]
    exact rangeSum_congr fun k hk => by
      have hkB : k < B.rows := hAB ▸ hk
      rw [DynMat.hcat, DynMat.ofFn_entry_lt _ hkB hj, ite_neg hjB]

/-- Block matrix product `[A ; B] * C = [A * C ; B * C]` when `A.cols = B.cols`. -/
theorem DynMat.vcat_mul {R : Type} [CommRing R] {A B C : DynMat R} (hAB : A.cols = B.cols) :
    DynMat.mul (DynMat.vcat A B) C = DynMat.vcat (DynMat.mul A C) (DynMat.mul B C) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.vcat, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have hL : (DynMat.mul (DynMat.vcat A B) C).entry i j =
      rangeSum A.cols (fun k => (DynMat.vcat A B).entry i k * C.entry k j) :=
    DynMat.ofFn_entry_lt _ hi hj
  have hR : (DynMat.vcat (DynMat.mul A C) (DynMat.mul B C)).entry i j =
      if i < (DynMat.mul A C).rows then (DynMat.mul A C).entry i j
      else (DynMat.mul B C).entry (i - (DynMat.mul A C).rows) j :=
    DynMat.ofFn_entry_lt _ hi hj
  rw [hL, hR]
  have hrow : (DynMat.mul A C).rows = A.rows := rfl
  by_cases hiA : i < A.rows
  · rw [ite_pos (hrow.symm ▸ hiA), DynMat.mul, DynMat.ofFn_entry_lt _ hiA hj]
    exact rangeSum_congr fun k hk => by rw [DynMat.vcat, DynMat.ofFn_entry_lt _ hi hk, ite_pos hiA]
  · have hiB : i - A.rows < B.rows := by omega
    rw [ite_neg (hrow.symm ▸ hiA), hrow, DynMat.mul, DynMat.ofFn_entry_lt _ hiB hj, ← hAB]
    exact rangeSum_congr fun k hk => by
      rw [DynMat.vcat, DynMat.ofFn_entry_lt _ hi hk, ite_neg hiA]

/-- Block inner product `[A | B] * [C ; D] = A * C + B * D` when dimensions match. -/
theorem DynMat.hcat_mul_vcat {R : Type} [CommRing R] {A B C D : DynMat R}
    (hABr : A.rows = B.rows) (hAC : A.cols = C.rows) (hBD : B.cols = D.rows) (hCDc : C.cols = D.cols) :
    DynMat.mul (DynMat.hcat A B) (DynMat.vcat C D) =
      DynMat.add (DynMat.mul A C) (DynMat.mul B D) := by
  refine DynMat.ext_in_bounds rfl rfl fun i hi j hj => ?_
  dsimp only [DynMat.mul, DynMat.hcat, DynMat.vcat, DynMat.ofFn_rows, DynMat.ofFn_cols] at hi hj
  have hiB : i < B.rows := hABr ▸ hi
  have hjD : j < D.cols := hCDc ▸ hj
  have hL : (DynMat.mul (DynMat.hcat A B) (DynMat.vcat C D)).entry i j =
      rangeSum (A.cols + B.cols)
        (fun k => (DynMat.hcat A B).entry i k * (DynMat.vcat C D).entry k j) :=
    DynMat.ofFn_entry_lt _ hi hj
  have hR : (DynMat.add (DynMat.mul A C) (DynMat.mul B D)).entry i j =
      (DynMat.mul A C).entry i j + (DynMat.mul B D).entry i j :=
    DynMat.ofFn_entry_lt _ hi hj
  rw [hL, hR, DynMat.mul, DynMat.ofFn_entry_lt _ hi hj,
    DynMat.mul, DynMat.ofFn_entry_lt _ hiB hjD, rangeSum_add_split A.cols B.cols]
  congr 1
  · exact rangeSum_congr fun k hk => by
      have hk1 : k < A.cols + B.cols := Nat.lt_add_right B.cols hk
      have hkC : k < C.rows := hAC ▸ hk
      have hkCD : k < C.rows + D.rows := Nat.lt_add_right D.rows hkC
      rw [DynMat.hcat, DynMat.ofFn_entry_lt _ hi hk1, ite_pos hk,
        DynMat.vcat, DynMat.ofFn_entry_lt _ hkCD hj, ite_pos hkC]
  · exact rangeSum_congr fun k hk => by
      have hk1 : A.cols + k < A.cols + B.cols := Nat.add_lt_add_left hk A.cols
      have hge1 : ¬ (A.cols + k < A.cols) := by omega
      have hge2 : ¬ (A.cols + k < C.rows) := by omega
      have hkCD : A.cols + k < C.rows + D.rows := by omega
      rw [DynMat.hcat, DynMat.ofFn_entry_lt _ hi hk1, ite_neg hge1, Nat.add_sub_cancel_left,
        DynMat.vcat, DynMat.ofFn_entry_lt _ hkCD hj, ite_neg hge2, ← hAC, Nat.add_sub_cancel_left]

/-- Rows of `DynMat.pow A k` equal `A.rows`. -/
@[simp] theorem DynMat.pow_rows {R : Type} [CommRing R] (A : DynMat R) (k : Nat) :
    (DynMat.pow A k).rows = A.rows := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

/-- Columns of `DynMat.pow A k` equal `A.rows` when `A` is square (`A.rows = A.cols`). -/
theorem DynMat.pow_cols {R : Type} [CommRing R] {A : DynMat R} (hsq : A.rows = A.cols) (k : Nat) :
    (DynMat.pow A k).cols = A.rows := by
  cases k with
  | zero => rfl
  | succ k => simp [DynMat.pow, DynMat.mul, DynMat.ofFn, hsq]

/-- Rows of `DynMat.iterProd dim M b` equal `dim`. -/
@[simp] theorem DynMat.iterProd_rows {R : Type} [CommRing R]
    (dim : Nat) (M : Nat → DynMat R) (b : Nat) :
    (DynMat.iterProd dim M b).rows = dim := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih

/-- Columns of `DynMat.iterProd dim M b` equal `dim` when each factor has `dim` columns. -/
theorem DynMat.iterProd_cols {R : Type} [CommRing R] (dim : Nat) (M : Nat → DynMat R) (b : Nat)
    (hcols : ∀ k < b, (M k).cols = dim) :
    (DynMat.iterProd dim M b).cols = dim := by
  cases b with
  | zero => rfl
  | succ b => exact hcols b (Nat.lt_succ_self b)

/-! ## Section 2: Three-Sorted Syntax & Semantics of Soltys–Cook `LA` and `LAP` -/

mutual
  /-- Index sort of Soltys–Cook `LA` / `LAP`: natural-number indices and matrix dimensions. -/
  inductive IdxTerm where
    | ivar (k : Nat)
    | iconst (c : Nat)
    | iadd (a b : IdxTerm)
    | imul (a b : IdxTerm)
    | isub (a b : IdxTerm)
    | irows (A : MatTerm)
    | icols (A : MatTerm)
    deriving DecidableEq, Repr

  /-- Ring scalar sort of Soltys–Cook `LA` / `LAP`, with matrix entry access and `Σ`-summation. -/
  inductive ScalarTerm where
    | svar (k : Nat)
    | sconst (c : Int)
    | sadd (a b : ScalarTerm)
    | sneg (a : ScalarTerm)
    | smul (a b : ScalarTerm)
    | sentry (A : MatTerm) (i j : IdxTerm)
    | ssum (kVar : Nat) (bound : IdxTerm) (body : ScalarTerm)
    deriving DecidableEq, Repr

  /-- Matrix sort of Soltys–Cook `LA` / `LAP` (`mpow` and `miterProd` are `LAP`-specific). -/
  inductive MatTerm where
    | mvar (k : Nat)
    | mzero (r c : IdxTerm)
    | mid (n : IdxTerm)
    | madd (A B : MatTerm)
    | mneg (A : MatTerm)
    | msmul (s : ScalarTerm) (A : MatTerm)
    | mmul (A B : MatTerm)
    | mtrans (A : MatTerm)
    | mhcat (A B : MatTerm)
    | mvcat (A B : MatTerm)
    | msub (A : MatTerm) (r₀ c₀ r c : IdxTerm)
    | mlambda (r c : IdxTerm) (iVar jVar : Nat) (body : ScalarTerm)
    | mpow (A : MatTerm) (k : IdxTerm)
    | miterProd (kVar : Nat) (bound dim : IdxTerm) (body : MatTerm)
    deriving DecidableEq, Repr
end

mutual
  /-- Syntactic size of an `IdxTerm`. -/
  def IdxTerm.size : IdxTerm → Nat
    | .ivar _ | .iconst _ => 1
    | .iadd a b | .imul a b | .isub a b => a.size + b.size + 1
    | .irows A | .icols A => A.size + 1

  /-- Syntactic size of a `ScalarTerm`. -/
  def ScalarTerm.size : ScalarTerm → Nat
    | .svar _ | .sconst _ => 1
    | .sadd a b | .smul a b => a.size + b.size + 1
    | .sneg a => a.size + 1
    | .sentry A i j => A.size + i.size + j.size + 1
    | .ssum _ b body => b.size + body.size + 1

  /-- Syntactic size of a `MatTerm`. -/
  def MatTerm.size : MatTerm → Nat
    | .mvar _ => 1
    | .mzero r c => r.size + c.size + 1
    | .mid n => n.size + 1
    | .madd A B | .mmul A B | .mhcat A B | .mvcat A B => A.size + B.size + 1
    | .mneg A | .mtrans A => A.size + 1
    | .msmul s A => s.size + A.size + 1
    | .msub A r₀ c₀ r c => A.size + r₀.size + c₀.size + r.size + c.size + 1
    | .mlambda r c _ _ body => r.size + c.size + body.size + 1
    | .mpow A k => A.size + k.size + 1
    | .miterProd _ b d body => b.size + d.size + body.size + 1
end

mutual
  /-- Predicate certifying that an `IdxTerm` lies strictly in the base `LA` fragment (no `mpow` or
  `miterProd`). -/
  def IdxTerm.isLA : IdxTerm → Bool
    | .ivar _ | .iconst _ => true
    | .iadd a b | .imul a b | .isub a b => a.isLA && b.isLA
    | .irows A | .icols A => A.isLA

  /-- Predicate certifying that a `ScalarTerm` lies strictly in the base `LA` fragment. -/
  def ScalarTerm.isLA : ScalarTerm → Bool
    | .svar _ | .sconst _ => true
    | .sadd a b | .smul a b => a.isLA && b.isLA
    | .sneg a => a.isLA
    | .sentry A i j => A.isLA && i.isLA && j.isLA
    | .ssum _ b body => b.isLA && body.isLA

  /-- Predicate certifying that a `MatTerm` lies strictly in the base `LA` fragment. -/
  def MatTerm.isLA : MatTerm → Bool
    | .mvar _ => true
    | .mzero r c => r.isLA && c.isLA
    | .mid n => n.isLA
    | .madd A B | .mmul A B | .mhcat A B | .mvcat A B => A.isLA && B.isLA
    | .mneg A | .mtrans A => A.isLA
    | .msmul s A => s.isLA && A.isLA
    | .msub A r₀ c₀ r c => A.isLA && r₀.isLA && c₀.isLA && r.isLA && c.isLA
    | .mlambda r c _ _ body => r.isLA && c.isLA && body.isLA
    | .mpow _ _ | .miterProd _ _ _ _ => false
end

mutual
  /-- List of free index variable identifiers occurring in an `IdxTerm`. -/
  def IdxTerm.freeIdx : IdxTerm → List Nat
    | .ivar k => [k]
    | .iconst _ => []
    | .iadd a b | .imul a b | .isub a b => a.freeIdx ++ b.freeIdx
    | .irows A | .icols A => A.freeIdx

  /-- List of free index variable identifiers occurring in a `ScalarTerm`. -/
  def ScalarTerm.freeIdx : ScalarTerm → List Nat
    | .svar _ | .sconst _ => []
    | .sadd a b | .smul a b => a.freeIdx ++ b.freeIdx
    | .sneg a => a.freeIdx
    | .sentry A i j => A.freeIdx ++ i.freeIdx ++ j.freeIdx
    | .ssum kVar b body => b.freeIdx ++ body.freeIdx.filter (fun v => v != kVar)

  /-- List of free index variable identifiers occurring in a `MatTerm`. -/
  def MatTerm.freeIdx : MatTerm → List Nat
    | .mvar _ => []
    | .mzero r c => r.freeIdx ++ c.freeIdx
    | .mid n => n.freeIdx
    | .madd A B | .mmul A B | .mhcat A B | .mvcat A B => A.freeIdx ++ B.freeIdx
    | .mneg A | .mtrans A => A.freeIdx
    | .msmul s A => s.freeIdx ++ A.freeIdx
    | .msub A r₀ c₀ r c => A.freeIdx ++ r₀.freeIdx ++ c₀.freeIdx ++ r.freeIdx ++ c.freeIdx
    | .mlambda r c iV jV body =>
        r.freeIdx ++ c.freeIdx ++ body.freeIdx.filter (fun v => v != iV && v != jV)
    | .mpow A k => A.freeIdx ++ k.freeIdx
    | .miterProd kVar b d body =>
        b.freeIdx ++ d.freeIdx ++ body.freeIdx.filter (fun v => v != kVar)
end

mutual
  /-- List of index variables bound by `ssum`, `mlambda`, or `miterProd` inside an `IdxTerm`. -/
  def IdxTerm.boundIdx : IdxTerm → List Nat
    | .ivar _ | .iconst _ => []
    | .iadd a b | .imul a b | .isub a b => a.boundIdx ++ b.boundIdx
    | .irows A | .icols A => A.boundIdx

  /-- List of index variables bound inside a `ScalarTerm`. -/
  def ScalarTerm.boundIdx : ScalarTerm → List Nat
    | .svar _ | .sconst _ => []
    | .sadd a b | .smul a b => a.boundIdx ++ b.boundIdx
    | .sneg a => a.boundIdx
    | .sentry A i j => A.boundIdx ++ i.boundIdx ++ j.boundIdx
    | .ssum kVar b body => kVar :: (b.boundIdx ++ body.boundIdx)

  /-- List of index variables bound inside a `MatTerm`. -/
  def MatTerm.boundIdx : MatTerm → List Nat
    | .mvar _ => []
    | .mzero r c => r.boundIdx ++ c.boundIdx
    | .mid n => n.boundIdx
    | .madd A B | .mmul A B | .mhcat A B | .mvcat A B => A.boundIdx ++ B.boundIdx
    | .mneg A | .mtrans A => A.boundIdx
    | .msmul s A => s.boundIdx ++ A.boundIdx
    | .msub A r₀ c₀ r c => A.boundIdx ++ r₀.boundIdx ++ c₀.boundIdx ++ r.boundIdx ++ c.boundIdx
    | .mlambda r c iV jV body => iV :: jV :: (r.boundIdx ++ c.boundIdx ++ body.boundIdx)
    | .mpow A k => A.boundIdx ++ k.boundIdx
    | .miterProd kVar b d body => kVar :: (b.boundIdx ++ d.boundIdx ++ body.boundIdx)
end

mutual
  /-- Substitute index variable `k` by `t` in an `IdxTerm` (respecting bound shadowing). -/
  def IdxTerm.substIdx : IdxTerm → Nat → IdxTerm → IdxTerm
    | .ivar v, k, t => if v == k then t else .ivar v
    | .iconst c, _, _ => .iconst c
    | .iadd a b, k, t => .iadd (a.substIdx k t) (b.substIdx k t)
    | .imul a b, k, t => .imul (a.substIdx k t) (b.substIdx k t)
    | .isub a b, k, t => .isub (a.substIdx k t) (b.substIdx k t)
    | .irows A, k, t => .irows (A.substIdx k t)
    | .icols A, k, t => .icols (A.substIdx k t)

  /-- Substitute index variable `k` by `t` in a `ScalarTerm` (respecting bound shadowing). -/
  def ScalarTerm.substIdx : ScalarTerm → Nat → IdxTerm → ScalarTerm
    | .svar v, _, _ => .svar v
    | .sconst c, _, _ => .sconst c
    | .sadd a b, k, t => .sadd (a.substIdx k t) (b.substIdx k t)
    | .sneg a, k, t => .sneg (a.substIdx k t)
    | .smul a b, k, t => .smul (a.substIdx k t) (b.substIdx k t)
    | .sentry A i j, k, t => .sentry (A.substIdx k t) (i.substIdx k t) (j.substIdx k t)
    | .ssum kVar b body, k, t =>
        .ssum kVar (b.substIdx k t) (if kVar == k then body else body.substIdx k t)

  /-- Substitute index variable `k` by `t` in a `MatTerm` (respecting bound shadowing). -/
  def MatTerm.substIdx : MatTerm → Nat → IdxTerm → MatTerm
    | .mvar v, _, _ => .mvar v
    | .mzero r c, k, t => .mzero (r.substIdx k t) (c.substIdx k t)
    | .mid n, k, t => .mid (n.substIdx k t)
    | .madd A B, k, t => .madd (A.substIdx k t) (B.substIdx k t)
    | .mneg A, k, t => .mneg (A.substIdx k t)
    | .msmul s A, k, t => .msmul (s.substIdx k t) (A.substIdx k t)
    | .mmul A B, k, t => .mmul (A.substIdx k t) (B.substIdx k t)
    | .mtrans A, k, t => .mtrans (A.substIdx k t)
    | .mhcat A B, k, t => .mhcat (A.substIdx k t) (B.substIdx k t)
    | .mvcat A B, k, t => .mvcat (A.substIdx k t) (B.substIdx k t)
    | .msub A r₀ c₀ r c, k, t =>
        .msub (A.substIdx k t) (r₀.substIdx k t) (c₀.substIdx k t)
          (r.substIdx k t) (c.substIdx k t)
    | .mlambda r c iV jV body, k, t =>
        .mlambda (r.substIdx k t) (c.substIdx k t) iV jV
          (if iV == k || jV == k then body else body.substIdx k t)
    | .mpow A e, k, t => .mpow (A.substIdx k t) (e.substIdx k t)
    | .miterProd kVar b d body, k, t =>
        .miterProd kVar (b.substIdx k t) (d.substIdx k t)
          (if kVar == k then body else body.substIdx k t)
end

/-- Three-sorted variable assignment over a commutative ring `R`. -/
structure LAEnv (R : Type) [Zero R] where
  idx : Nat → Nat
  sca : Nat → R
  mat : Nat → DynMat R

/-- Update index variable `k` to value `v` in an `LAEnv R`. -/
def LAEnv.updateIdx {R : Type} [Zero R] (ρ : LAEnv R) (k v : Nat) : LAEnv R :=
  { ρ with idx := fun x => if x = k then v else ρ.idx x }

/-- Updating the same index variable twice keeps the outer value. -/
theorem LAEnv.updateIdx_self {R : Type} [Zero R] (ρ : LAEnv R) (k v₁ v₂ : Nat) :
    (ρ.updateIdx k v₁).updateIdx k v₂ = ρ.updateIdx k v₂ := by
  cases ρ; simp only [LAEnv.updateIdx]; congr 1; funext x; by_cases h : x = k <;> simp [h]

/-- Updating distinct index variables commutes. -/
theorem LAEnv.updateIdx_comm {R : Type} [Zero R] (ρ : LAEnv R) {k₁ k₂ : Nat}
    (hne : k₁ ≠ k₂) (v₁ v₂ : Nat) :
    (ρ.updateIdx k₁ v₁).updateIdx k₂ v₂ = (ρ.updateIdx k₂ v₂).updateIdx k₁ v₁ := by
  cases ρ; simp only [LAEnv.updateIdx]; congr 1; funext x
  by_cases h1 : x = k₁
  · subst h1; simp only [ite_true, ite_neg hne]
  · by_cases h2 : x = k₂
    · subst h2; simp only [ite_true, ite_neg (Ne.symm hne)]
    · rw [ite_neg h1, ite_neg h2, ite_neg h1]

mutual
  /-- Evaluate an `IdxTerm` in `LAEnv R`. -/
  def IdxTerm.eval {R : Type} [CommRing R] (ρ : LAEnv R) : IdxTerm → Nat
    | .ivar k => ρ.idx k
    | .iconst c => c
    | .iadd a b => a.eval ρ + b.eval ρ
    | .imul a b => a.eval ρ * b.eval ρ
    | .isub a b => a.eval ρ - b.eval ρ
    | .irows A => (A.eval ρ).rows
    | .icols A => (A.eval ρ).cols

  /-- Evaluate a `ScalarTerm` in `LAEnv R`. -/
  def ScalarTerm.eval {R : Type} [CommRing R] (ρ : LAEnv R) : ScalarTerm → R
    | .svar k => ρ.sca k
    | .sconst c => (c : R)
    | .sadd a b => a.eval ρ + b.eval ρ
    | .sneg a => -a.eval ρ
    | .smul a b => a.eval ρ * b.eval ρ
    | .sentry A i j => (A.eval ρ).entry (i.eval ρ) (j.eval ρ)
    | .ssum kVar b body => rangeSum (b.eval ρ) fun v => body.eval (ρ.updateIdx kVar v)

  /-- Evaluate a `MatTerm` in `LAEnv R`. -/
  def MatTerm.eval {R : Type} [CommRing R] (ρ : LAEnv R) : MatTerm → DynMat R
    | .mvar k => ρ.mat k
    | .mzero r c => DynMat.zero (r.eval ρ) (c.eval ρ)
    | .mid n => DynMat.id (n.eval ρ)
    | .madd A B => DynMat.add (A.eval ρ) (B.eval ρ)
    | .mneg A => DynMat.neg (A.eval ρ)
    | .msmul s A => DynMat.smul (s.eval ρ) (A.eval ρ)
    | .mmul A B => DynMat.mul (A.eval ρ) (B.eval ρ)
    | .mtrans A => DynMat.trans (A.eval ρ)
    | .mhcat A B => DynMat.hcat (A.eval ρ) (B.eval ρ)
    | .mvcat A B => DynMat.vcat (A.eval ρ) (B.eval ρ)
    | .msub A r₀ c₀ r c =>
        DynMat.sub (A.eval ρ) (r₀.eval ρ) (c₀.eval ρ) (r.eval ρ) (c.eval ρ)
    | .mlambda r c iV jV body =>
        DynMat.ofFn (r.eval ρ) (c.eval ρ) fun i j =>
          body.eval ((ρ.updateIdx iV i).updateIdx jV j)
    | .mpow A k => DynMat.pow (A.eval ρ) (k.eval ρ)
    | .miterProd kVar b d body =>
        DynMat.iterProd (d.eval ρ) (fun v => body.eval (ρ.updateIdx kVar v)) (b.eval ρ)
end

mutual
  private theorem eval_congr_idx_i {R : Type} [CommRing R] :
      (t : IdxTerm) → ∀ (ρ₁ ρ₂ : LAEnv R),
        ρ₁.sca = ρ₂.sca → ρ₁.mat = ρ₂.mat →
        (∀ v ∈ t.freeIdx, ρ₁.idx v = ρ₂.idx v) → t.eval ρ₁ = t.eval ρ₂
    | .ivar k, ρ₁, ρ₂, _, _, h => h k List.mem_cons_self
    | .iconst _, _, _, _, _, _ => rfl
    | .iadd a b, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [IdxTerm.eval]
        rw [eval_congr_idx_i a ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_i b ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .imul a b, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [IdxTerm.eval]
        rw [eval_congr_idx_i a ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_i b ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .isub a b, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [IdxTerm.eval]
        rw [eval_congr_idx_i a ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_i b ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .irows A, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [IdxTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm h]
    | .icols A, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [IdxTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm h]

  private theorem eval_congr_idx_s {R : Type} [CommRing R] :
      (s : ScalarTerm) → ∀ (ρ₁ ρ₂ : LAEnv R),
        ρ₁.sca = ρ₂.sca → ρ₁.mat = ρ₂.mat →
        (∀ v ∈ s.freeIdx, ρ₁.idx v = ρ₂.idx v) → s.eval ρ₁ = s.eval ρ₂
    | .svar k, ρ₁, ρ₂, hs, _, _ => by dsimp only [ScalarTerm.eval]; rw [hs]
    | .sconst _, _, _, _, _, _ => rfl
    | .sadd a b, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [ScalarTerm.eval]
        rw [eval_congr_idx_s a ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_s b ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .sneg a, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [ScalarTerm.eval]; rw [eval_congr_idx_s a ρ₁ ρ₂ hs hm h]
    | .smul a b, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [ScalarTerm.eval]
        rw [eval_congr_idx_s a ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_s b ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .sentry A i j, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [ScalarTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_left _ hv))),
            eval_congr_idx_i i ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_right _ hv))),
            eval_congr_idx_i j ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_right _ hv))]
    | .ssum kVar b body, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [ScalarTerm.eval]
        rw [eval_congr_idx_i b ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv))]
        refine rangeSum_congr fun val _ => eval_congr_idx_s body
          (ρ₁.updateIdx kVar val) (ρ₂.updateIdx kVar val) hs hm fun v hv => ?_
        dsimp only [LAEnv.updateIdx]
        by_cases hvk : v = kVar
        · simp [hvk]
        · rw [ite_neg hvk, ite_neg hvk]
          exact h v (List.mem_append_right _ (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvk⟩))

  private theorem eval_congr_idx_m {R : Type} [CommRing R] :
      (A : MatTerm) → ∀ (ρ₁ ρ₂ : LAEnv R),
        ρ₁.sca = ρ₂.sca → ρ₁.mat = ρ₂.mat →
        (∀ v ∈ A.freeIdx, ρ₁.idx v = ρ₂.idx v) → A.eval ρ₁ = A.eval ρ₂
    | .mvar k, ρ₁, ρ₂, _, hm, _ => by dsimp only [MatTerm.eval]; rw [hm]
    | .mzero r c, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_i r ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_i c ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .mid n, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]; rw [eval_congr_idx_i n ρ₁ ρ₂ hs hm h]
    | .madd A B, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_m B ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .mmul A B, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_m B ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .mhcat A B, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_m B ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .mvcat A B, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_m B ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .mneg A, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]; rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm h]
    | .mtrans A, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]; rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm h]
    | .msmul s A, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_s s ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .msub A r₀ c₀ r c, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv))))),
            eval_congr_idx_i r₀ ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))))),
            eval_congr_idx_i c₀ ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv)))),
            eval_congr_idx_i r ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_right _ hv))),
            eval_congr_idx_i c ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .mlambda r c iV jV body, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_i r ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_left _ hv))),
            eval_congr_idx_i c ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_right _ hv)))]
        congr 1; funext i j
        refine eval_congr_idx_s body _ _ hs hm fun v hv => ?_
        dsimp only [LAEnv.updateIdx]
        by_cases hj : v = jV
        · rw [ite_pos hj, ite_pos hj]
        · by_cases hi : v = iV
          · rw [ite_neg hj, ite_neg hj, ite_pos hi, ite_pos hi]
          · rw [ite_neg hj, ite_neg hj, ite_neg hi, ite_neg hi]
            exact h v (List.mem_append_right _ (List.mem_filter.mpr
              ⟨hv, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hi, bne_iff_ne.mpr hj⟩⟩))
    | .mpow A k, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_m A ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_left _ hv)),
            eval_congr_idx_i k ρ₁ ρ₂ hs hm (fun v hv => h v (List.mem_append_right _ hv))]
    | .miterProd kVar b d body, ρ₁, ρ₂, hs, hm, h => by
        dsimp only [MatTerm.eval]
        rw [eval_congr_idx_i b ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_left _ hv))),
            eval_congr_idx_i d ρ₁ ρ₂ hs hm
              (fun v hv => h v (List.mem_append_left _ (List.mem_append_right _ hv)))]
        congr 1; funext val
        refine eval_congr_idx_m body (ρ₁.updateIdx kVar val) (ρ₂.updateIdx kVar val) hs hm fun v hv => ?_
        dsimp only [LAEnv.updateIdx]
        by_cases hvk : v = kVar
        · rw [ite_pos hvk, ite_pos hvk]
        · rw [ite_neg hvk, ite_neg hvk]
          exact h v (List.mem_append_right _ (List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr hvk⟩))
end

private theorem eval_congr_idx_aux {R : Type} [CommRing R] :
    (∀ (t : IdxTerm) (ρ₁ ρ₂ : LAEnv R),
      ρ₁.sca = ρ₂.sca → ρ₁.mat = ρ₂.mat →
      (∀ v ∈ t.freeIdx, ρ₁.idx v = ρ₂.idx v) → t.eval ρ₁ = t.eval ρ₂) ∧
    (∀ (s : ScalarTerm) (ρ₁ ρ₂ : LAEnv R),
      ρ₁.sca = ρ₂.sca → ρ₁.mat = ρ₂.mat →
      (∀ v ∈ s.freeIdx, ρ₁.idx v = ρ₂.idx v) → s.eval ρ₁ = s.eval ρ₂) ∧
    (∀ (A : MatTerm) (ρ₁ ρ₂ : LAEnv R),
      ρ₁.sca = ρ₂.sca → ρ₁.mat = ρ₂.mat →
      (∀ v ∈ A.freeIdx, ρ₁.idx v = ρ₂.idx v) → A.eval ρ₁ = A.eval ρ₂) :=
  ⟨eval_congr_idx_i, eval_congr_idx_s, eval_congr_idx_m⟩

/-- Updating an index variable not free in `t` leaves `t.eval` unchanged. -/
theorem IdxTerm.eval_updateIdx_of_not_mem {R : Type} [CommRing R] (t : IdxTerm)
    (ρ : LAEnv R) {k : Nat} (hk : k ∉ t.freeIdx) (v : Nat) :
    t.eval (ρ.updateIdx k v) = t.eval ρ :=
  (eval_congr_idx_aux (R := R)).1 t (ρ.updateIdx k v) ρ rfl rfl fun x hx => by
    dsimp only [LAEnv.updateIdx]
    have hne : x ≠ k := fun h => hk (h ▸ hx)
    simp [hne]

/-- Updating an index variable not free in `s` leaves `s.eval` unchanged. -/
theorem ScalarTerm.eval_updateIdx_of_not_mem {R : Type} [CommRing R] (s : ScalarTerm)
    (ρ : LAEnv R) {k : Nat} (hk : k ∉ s.freeIdx) (v : Nat) :
    s.eval (ρ.updateIdx k v) = s.eval ρ :=
  (eval_congr_idx_aux (R := R)).2.1 s (ρ.updateIdx k v) ρ rfl rfl fun x hx => by
    dsimp only [LAEnv.updateIdx]
    have hne : x ≠ k := fun h => hk (h ▸ hx)
    simp [hne]

/-- Updating an index variable not free in `A` leaves `A.eval` unchanged. -/
theorem MatTerm.eval_updateIdx_of_not_mem {R : Type} [CommRing R] (A : MatTerm)
    (ρ : LAEnv R) {k : Nat} (hk : k ∉ A.freeIdx) (v : Nat) :
    A.eval (ρ.updateIdx k v) = A.eval ρ :=
  (eval_congr_idx_aux (R := R)).2.2 A (ρ.updateIdx k v) ρ rfl rfl fun x hx => by
    dsimp only [LAEnv.updateIdx]
    have hne : x ≠ k := fun h => hk (h ▸ hx)
    simp [hne]

/-- Check that no bound variable of `bvs` appears free in `t` (capture-avoidance condition). -/
def substCaptureFree (t : IdxTerm) (bvs : List Nat) : Bool :=
  bvs.all fun v => decide (v ∉ t.freeIdx)

private theorem not_mem_freeIdx_of_captureFree {t : IdxTerm} {bvs : List Nat}
    (h : substCaptureFree t bvs = true) {v : Nat} (hv : v ∈ bvs) : v ∉ t.freeIdx :=
  of_decide_eq_true (List.all_eq_true.mp h v hv)

private theorem captureFree_sub {t : IdxTerm} {xs ys : List Nat}
    (h : substCaptureFree t ys = true) (hsub : ∀ v ∈ xs, v ∈ ys) :
    substCaptureFree t xs = true :=
  List.all_eq_true.mpr fun v hv => List.all_eq_true.mp h v (hsub v hv)

mutual
  private theorem eval_substIdx_i {R : Type} [CommRing R] (k : Nat) (t : IdxTerm) :
      (e : IdxTerm) → ∀ (ρ : LAEnv R), substCaptureFree t e.boundIdx = true →
        (e.substIdx k t).eval ρ = e.eval (ρ.updateIdx k (t.eval ρ))
    | .ivar v, ρ, _ => by
        dsimp only [IdxTerm.substIdx, IdxTerm.eval, LAEnv.updateIdx]
        by_cases h : v = k
        · subst h; simp
        · have hne : (v == k) = false := beq_false_of_ne h
          rw [hne, ite_neg Bool.false_ne_true, IdxTerm.eval, ite_neg h]
    | .iconst _, _, _ => rfl
    | .iadd a b, ρ, h => by
        dsimp only [IdxTerm.substIdx, IdxTerm.eval]
        rw [eval_substIdx_i k t a ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_i k t b ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .imul a b, ρ, h => by
        dsimp only [IdxTerm.substIdx, IdxTerm.eval]
        rw [eval_substIdx_i k t a ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_i k t b ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .isub a b, ρ, h => by
        dsimp only [IdxTerm.substIdx, IdxTerm.eval]
        rw [eval_substIdx_i k t a ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_i k t b ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .irows A, ρ, h => by
        dsimp only [IdxTerm.substIdx, IdxTerm.eval]; rw [eval_substIdx_m k t A ρ h]
    | .icols A, ρ, h => by
        dsimp only [IdxTerm.substIdx, IdxTerm.eval]; rw [eval_substIdx_m k t A ρ h]

  private theorem eval_substIdx_s {R : Type} [CommRing R] (k : Nat) (t : IdxTerm) :
      (s : ScalarTerm) → ∀ (ρ : LAEnv R), substCaptureFree t s.boundIdx = true →
        (s.substIdx k t).eval ρ = s.eval (ρ.updateIdx k (t.eval ρ))
    | .svar _, _, _ | .sconst _, _, _ => rfl
    | .sadd a b, ρ, h => by
        dsimp only [ScalarTerm.substIdx, ScalarTerm.eval]
        rw [eval_substIdx_s k t a ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_s k t b ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .sneg a, ρ, h => by
        dsimp only [ScalarTerm.substIdx, ScalarTerm.eval]; rw [eval_substIdx_s k t a ρ h]
    | .smul a b, ρ, h => by
        dsimp only [ScalarTerm.substIdx, ScalarTerm.eval]
        rw [eval_substIdx_s k t a ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_s k t b ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .sentry A i j, ρ, h => by
        dsimp only [ScalarTerm.substIdx, ScalarTerm.eval]
        rw [eval_substIdx_m k t A ρ
              (captureFree_sub h (fun _ hv => List.mem_append_left _ (List.mem_append_left _ hv))),
            eval_substIdx_i k t i ρ
              (captureFree_sub h (fun _ hv => List.mem_append_left _ (List.mem_append_right _ hv))),
            eval_substIdx_i k t j ρ
              (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .ssum kVar b body, ρ, h => by
        dsimp only [ScalarTerm.substIdx, ScalarTerm.eval]
        have hb := eval_substIdx_i k t b ρ
          (captureFree_sub h (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_left _ hv)))
        by_cases hkk : kVar = k
        · subst hkk
          rw [beq_self_eq_true, ite_pos rfl, hb]
          exact rangeSum_congr fun val _ => by rw [LAEnv.updateIdx_self]
        · have hne : (kVar == k) = false := beq_false_of_ne hkk
          rw [hne, ite_neg Bool.false_ne_true, hb]
          refine rangeSum_congr fun val _ => ?_
          have hbody := eval_substIdx_s k t body (ρ.updateIdx kVar val)
            (captureFree_sub h (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
          have hknot : kVar ∉ t.freeIdx :=
            not_mem_freeIdx_of_captureFree h List.mem_cons_self
          rw [hbody, t.eval_updateIdx_of_not_mem ρ hknot val, LAEnv.updateIdx_comm ρ hkk]

  private theorem eval_substIdx_m {R : Type} [CommRing R] (k : Nat) (t : IdxTerm) :
      (A : MatTerm) → ∀ (ρ : LAEnv R), substCaptureFree t A.boundIdx = true →
        (A.substIdx k t).eval ρ = A.eval (ρ.updateIdx k (t.eval ρ))
    | .mvar _, _, _ => rfl
    | .mzero r c, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_i k t r ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_i k t c ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .mid n, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]; rw [eval_substIdx_i k t n ρ h]
    | .madd A B, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_m k t B ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .mmul A B, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_m k t B ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .mhcat A B, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_m k t B ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .mvcat A B, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_m k t B ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .mneg A, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]; rw [eval_substIdx_m k t A ρ h]
    | .mtrans A, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]; rw [eval_substIdx_m k t A ρ h]
    | .msmul s A, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_s k t s ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .msub A r₀ c₀ r c, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv))))),
            eval_substIdx_i k t r₀ ρ (captureFree_sub h (fun _ hv => List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))))),
            eval_substIdx_i k t c₀ ρ (captureFree_sub h
              (fun _ hv => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv)))),
            eval_substIdx_i k t r ρ
              (captureFree_sub h (fun _ hv => List.mem_append_left _ (List.mem_append_right _ hv))),
            eval_substIdx_i k t c ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .mlambda r c iV jV body, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        have hr := eval_substIdx_i k t r ρ (captureFree_sub h (fun _ hv =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hv)))))
        have hc := eval_substIdx_i k t c ρ (captureFree_sub h (fun _ hv =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hv)))))
        by_cases hij : (iV == k || jV == k) = true
        · rw [hij, ite_pos rfl, hr, hc]
          congr 1; funext i j
          rcases Bool.or_eq_true _ _ |>.mp hij with hi | hj
          · have heq : iV = k := eq_of_beq hi
            subst heq
            by_cases hji : jV = iV
            · subst hji; simp only [LAEnv.updateIdx_self]
            · rw [LAEnv.updateIdx_comm _ (Ne.symm hji), LAEnv.updateIdx_self,
                LAEnv.updateIdx_comm _ hji]
          · have heq : jV = k := eq_of_beq hj
            subst heq
            by_cases hij' : iV = jV
            · subst hij'; simp only [LAEnv.updateIdx_self]
            · rw [LAEnv.updateIdx_comm ρ (Ne.symm hij'), LAEnv.updateIdx_self]
        · rw [ite_neg hij, hr, hc]
          congr 1; funext i j
          have hiNe : iV ≠ k := fun hc' => hij (by rw [hc', beq_self_eq_true, Bool.true_or])
          have hjNe : jV ≠ k := fun hc' => hij (by rw [hc', beq_self_eq_true, Bool.or_true])
          have hbody := eval_substIdx_s k t body ((ρ.updateIdx iV i).updateIdx jV j) (captureFree_sub h
            (fun _ hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
          have hiNot : iV ∉ t.freeIdx := not_mem_freeIdx_of_captureFree h List.mem_cons_self
          have hjNot : jV ∉ t.freeIdx :=
            not_mem_freeIdx_of_captureFree h (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hbody, t.eval_updateIdx_of_not_mem _ hjNot j, t.eval_updateIdx_of_not_mem _ hiNot i,
            LAEnv.updateIdx_comm _ hjNe, LAEnv.updateIdx_comm _ hiNe]
    | .mpow A e, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        rw [eval_substIdx_m k t A ρ (captureFree_sub h (fun _ hv => List.mem_append_left _ hv)),
            eval_substIdx_i k t e ρ (captureFree_sub h (fun _ hv => List.mem_append_right _ hv))]
    | .miterProd kVar b d body, ρ, h => by
        dsimp only [MatTerm.substIdx, MatTerm.eval]
        have hb := eval_substIdx_i k t b ρ (captureFree_sub h
          (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hv))))
        have hd := eval_substIdx_i k t d ρ (captureFree_sub h
          (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hv))))
        by_cases hkk : kVar = k
        · subst hkk
          rw [beq_self_eq_true, ite_pos rfl, hb, hd]
          congr 1; funext val; rw [LAEnv.updateIdx_self]
        · have hne : (kVar == k) = false := beq_false_of_ne hkk
          rw [hne, ite_neg Bool.false_ne_true, hb, hd]
          congr 1; funext val
          have hbody := eval_substIdx_m k t body (ρ.updateIdx kVar val) (captureFree_sub h
            (fun _ hv => List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
          have hknot : kVar ∉ t.freeIdx :=
            not_mem_freeIdx_of_captureFree h List.mem_cons_self
          rw [hbody, t.eval_updateIdx_of_not_mem ρ hknot val, LAEnv.updateIdx_comm ρ hkk]
end

private theorem eval_substIdx_aux {R : Type} [CommRing R] (k : Nat) (t : IdxTerm) :
    (∀ (e : IdxTerm) (ρ : LAEnv R), substCaptureFree t e.boundIdx = true →
      (e.substIdx k t).eval ρ = e.eval (ρ.updateIdx k (t.eval ρ))) ∧
    (∀ (s : ScalarTerm) (ρ : LAEnv R), substCaptureFree t s.boundIdx = true →
      (s.substIdx k t).eval ρ = s.eval (ρ.updateIdx k (t.eval ρ))) ∧
    (∀ (A : MatTerm) (ρ : LAEnv R), substCaptureFree t A.boundIdx = true →
      (A.substIdx k t).eval ρ = A.eval (ρ.updateIdx k (t.eval ρ))) :=
  ⟨eval_substIdx_i k t, eval_substIdx_s k t, eval_substIdx_m k t⟩

/-! ## Section 3: Sequent Calculus `LAProof` / `LAPProof` & Unconditional Soundness -/

/-- Atomic formula in the three-sorted language of Soltys–Cook `LA` / `LAP`. -/
inductive LAAtom where
  | ieq (a b : IdxTerm)
  | ile (a b : IdxTerm)
  | seq (s₁ s₂ : ScalarTerm)
  | meq (A B : MatTerm)
  deriving DecidableEq, Repr

/-- Syntactic size of an `LAAtom`. -/
def LAAtom.size : LAAtom → Nat
  | .ieq a b | .ile a b => a.size + b.size + 1
  | .seq s₁ s₂ => s₁.size + s₂.size + 1
  | .meq A B => A.size + B.size + 1

/-- Check that an `LAAtom` lies strictly in the base `LA` fragment. -/
def LAAtom.isLA : LAAtom → Bool
  | .ieq a b | .ile a b => a.isLA && b.isLA
  | .seq s₁ s₂ => s₁.isLA && s₂.isLA
  | .meq A B => A.isLA && B.isLA

/-- Free index variables of an `LAAtom`. -/
def LAAtom.freeIdx : LAAtom → List Nat
  | .ieq a b | .ile a b => a.freeIdx ++ b.freeIdx
  | .seq s₁ s₂ => s₁.freeIdx ++ s₂.freeIdx
  | .meq A B => A.freeIdx ++ B.freeIdx

/-- Bound index variables of an `LAAtom`. -/
def LAAtom.boundIdx : LAAtom → List Nat
  | .ieq a b | .ile a b => a.boundIdx ++ b.boundIdx
  | .seq s₁ s₂ => s₁.boundIdx ++ s₂.boundIdx
  | .meq A B => A.boundIdx ++ B.boundIdx

/-- Substitute index variable `k` by `t` in an `LAAtom`. -/
def LAAtom.substIdx : LAAtom → Nat → IdxTerm → LAAtom
  | .ieq a b, k, t => .ieq (a.substIdx k t) (b.substIdx k t)
  | .ile a b, k, t => .ile (a.substIdx k t) (b.substIdx k t)
  | .seq s₁ s₂, k, t => .seq (s₁.substIdx k t) (s₂.substIdx k t)
  | .meq A B, k, t => .meq (A.substIdx k t) (B.substIdx k t)

/-- Universal `[CommRing R]` truth semantics of an `LAAtom` under environment `ρ`. -/
def LAAtom.holds {R : Type} [CommRing R] (ρ : LAEnv R) : LAAtom → Prop
  | .ieq a b => a.eval ρ = b.eval ρ
  | .ile a b => a.eval ρ ≤ b.eval ρ
  | .seq s₁ s₂ => s₁.eval ρ = s₂.eval ρ
  | .meq A B => A.eval ρ = B.eval ρ

/-- Updating a non-free index variable preserves `LAAtom.holds`. -/
theorem LAAtom.holds_updateIdx_of_not_mem {R : Type} [CommRing R] (φ : LAAtom)
    (ρ : LAEnv R) {k : Nat} (hk : k ∉ φ.freeIdx) (v : Nat) :
    φ.holds (ρ.updateIdx k v) ↔ φ.holds ρ := by
  cases φ with
  | ieq a b | ile a b =>
      dsimp only [LAAtom.holds]
      rw [a.eval_updateIdx_of_not_mem ρ (fun h => hk (List.mem_append_left _ h)) v,
          b.eval_updateIdx_of_not_mem ρ (fun h => hk (List.mem_append_right _ h)) v]
  | seq s₁ s₂ =>
      dsimp only [LAAtom.holds]
      rw [s₁.eval_updateIdx_of_not_mem ρ (fun h => hk (List.mem_append_left _ h)) v,
          s₂.eval_updateIdx_of_not_mem ρ (fun h => hk (List.mem_append_right _ h)) v]
  | meq A B =>
      dsimp only [LAAtom.holds]
      rw [A.eval_updateIdx_of_not_mem ρ (fun h => hk (List.mem_append_left _ h)) v,
          B.eval_updateIdx_of_not_mem ρ (fun h => hk (List.mem_append_right _ h)) v]

/-- Capture-safe substitution lemma for `LAAtom.holds`. -/
theorem LAAtom.holds_substIdx {R : Type} [CommRing R] (φ : LAAtom) (k : Nat) (t : IdxTerm)
    (ρ : LAEnv R) (hcf : substCaptureFree t φ.boundIdx = true) :
    (φ.substIdx k t).holds ρ ↔ φ.holds (ρ.updateIdx k (t.eval ρ)) := by
  cases φ with
  | ieq a b | ile a b =>
      dsimp only [LAAtom.substIdx, LAAtom.holds]
      rw [(eval_substIdx_aux (R := R) k t).1 a ρ
            (captureFree_sub hcf (fun _ hv => List.mem_append_left _ hv)),
          (eval_substIdx_aux (R := R) k t).1 b ρ
            (captureFree_sub hcf (fun _ hv => List.mem_append_right _ hv))]
  | seq s₁ s₂ =>
      dsimp only [LAAtom.substIdx, LAAtom.holds]
      rw [(eval_substIdx_aux (R := R) k t).2.1 s₁ ρ
            (captureFree_sub hcf (fun _ hv => List.mem_append_left _ hv)),
          (eval_substIdx_aux (R := R) k t).2.1 s₂ ρ
            (captureFree_sub hcf (fun _ hv => List.mem_append_right _ hv))]
  | meq A B =>
      dsimp only [LAAtom.substIdx, LAAtom.holds]
      rw [(eval_substIdx_aux (R := R) k t).2.2 A ρ
            (captureFree_sub hcf (fun _ hv => List.mem_append_left _ hv)),
          (eval_substIdx_aux (R := R) k t).2.2 B ρ
            (captureFree_sub hcf (fun _ hv => List.mem_append_right _ hv))]

/-- Quantifier-free sequent `ants ⊢ succs` representing `⋀ ants → ⋁ succs`. -/
structure LASequent where
  ants : List LAAtom
  succs : List LAAtom
  deriving DecidableEq, Repr

/-- Syntactic size of an `LASequent`. -/
def LASequent.size (S : LASequent) : Nat :=
  (S.ants.map LAAtom.size).sum + (S.succs.map LAAtom.size).sum + 1

/-- Check that every atom in an `LASequent` lies in the base `LA` fragment. -/
def LASequent.isLA (S : LASequent) : Bool :=
  S.ants.all LAAtom.isLA && S.succs.all LAAtom.isLA

/-- Universal `[CommRing R]` validity of a sequent `S` under environment `ρ`. -/
def LASequent.holds {R : Type} [CommRing R] (ρ : LAEnv R) (S : LASequent) : Prop :=
  (∀ φ ∈ S.ants, φ.holds ρ) → ∃ ψ ∈ S.succs, ψ.holds ρ

/-- Fragment selector separating Soltys–Cook `LA` from `LAP` (with matrix powering & iterated
matrix products). -/
inductive LAFragment where
  | la
  | lap
  deriving DecidableEq, Repr

/-- Shorthand index term `a + 1`. -/
def IdxTerm.succ (a : IdxTerm) : IdxTerm := .iadd a (.iconst 1)

/-- Shorthand strict inequality `a < b`, encoded as `a + 1 ≤ b`. -/
def LAAtom.ilt (a b : IdxTerm) : LAAtom := .ile a.succ b

/-- **Soltys–Cook (*APAL* 2004) Quantifier-Free Linear Algebra Sequent Proof System
(`LAProof frag S`):**
A concrete syntactic derivation of sequent `S` in fragment `frag` (`.la` = pure `LA`; `.lap` =
`LAP` adding matrix powering `mpow` and iterated matrix product `miterProd`). Every rule is
universally sound over every commutative ring `[CommRing R]`. -/
inductive LAProof (frag : LAFragment) : LASequent → Type where
  -- Propositional / structural sequent rules
  | ax (φ : LAAtom) : LAProof frag ⟨[φ], [φ]⟩
  | struct {Γ Γ' Δ Δ' : List LAAtom}
      (hΓ : ∀ φ ∈ Γ, φ ∈ Γ') (hΔ : ∀ ψ ∈ Δ, ψ ∈ Δ') :
      LAProof frag ⟨Γ, Δ⟩ → LAProof frag ⟨Γ', Δ'⟩
  | cut {Γ Δ : List LAAtom} (φ : LAAtom) :
      LAProof frag ⟨Γ, φ :: Δ⟩ → LAProof frag ⟨φ :: Γ, Δ⟩ → LAProof frag ⟨Γ, Δ⟩
  -- Equality & congruence rules
  | ieqRefl (a : IdxTerm) : LAProof frag ⟨[], [.ieq a a]⟩
  | ieqSymm (a b : IdxTerm) : LAProof frag ⟨[.ieq a b], [.ieq b a]⟩
  | ieqTrans (a b c : IdxTerm) : LAProof frag ⟨[.ieq a b, .ieq b c], [.ieq a c]⟩
  | seqRefl (s : ScalarTerm) : LAProof frag ⟨[], [.seq s s]⟩
  | seqSymm (s₁ s₂ : ScalarTerm) : LAProof frag ⟨[.seq s₁ s₂], [.seq s₂ s₁]⟩
  | seqTrans (s₁ s₂ s₃ : ScalarTerm) : LAProof frag ⟨[.seq s₁ s₂, .seq s₂ s₃], [.seq s₁ s₃]⟩
  | meqRefl (A : MatTerm) : LAProof frag ⟨[], [.meq A A]⟩
  | meqSymm (A B : MatTerm) : LAProof frag ⟨[.meq A B], [.meq B A]⟩
  | meqTrans (A B C : MatTerm) : LAProof frag ⟨[.meq A B, .meq B C], [.meq A C]⟩
  | ieqCongrRows (A B : MatTerm) : LAProof frag ⟨[.meq A B], [.ieq (.irows A) (.irows B)]⟩
  | ieqCongrCols (A B : MatTerm) : LAProof frag ⟨[.meq A B], [.ieq (.icols A) (.icols B)]⟩
  | ieqCongrAdd (a₁ a₂ b₁ b₂ : IdxTerm) :
      LAProof frag ⟨[.ieq a₁ a₂, .ieq b₁ b₂], [.ieq (.iadd a₁ b₁) (.iadd a₂ b₂)]⟩
  | ieqCongrSub (a₁ a₂ b₁ b₂ : IdxTerm) :
      LAProof frag ⟨[.ieq a₁ a₂, .ieq b₁ b₂], [.ieq (.isub a₁ b₁) (.isub a₂ b₂)]⟩
  | seqCongrAdd (a₁ a₂ b₁ b₂ : ScalarTerm) :
      LAProof frag ⟨[.seq a₁ a₂, .seq b₁ b₂], [.seq (.sadd a₁ b₁) (.sadd a₂ b₂)]⟩
  | seqCongrNeg (a b : ScalarTerm) :
      LAProof frag ⟨[.seq a b], [.seq (.sneg a) (.sneg b)]⟩
  | seqCongrMul (a₁ a₂ b₁ b₂ : ScalarTerm) :
      LAProof frag ⟨[.seq a₁ a₂, .seq b₁ b₂], [.seq (.smul a₁ b₁) (.smul a₂ b₂)]⟩
  | seqCongrEntry (A B : MatTerm) (i₁ i₂ j₁ j₂ : IdxTerm) :
      LAProof frag ⟨[.meq A B, .ieq i₁ i₂, .ieq j₁ j₂],
        [.seq (.sentry A i₁ j₁) (.sentry B i₂ j₂)]⟩
  | meqCongrAdd (A₁ A₂ B₁ B₂ : MatTerm) :
      LAProof frag ⟨[.meq A₁ A₂, .meq B₁ B₂], [.meq (.madd A₁ B₁) (.madd A₂ B₂)]⟩
  | meqCongrNeg (A B : MatTerm) :
      LAProof frag ⟨[.meq A B], [.meq (.mneg A) (.mneg B)]⟩
  | meqCongrSmul (s₁ s₂ : ScalarTerm) (A₁ A₂ : MatTerm) :
      LAProof frag ⟨[.seq s₁ s₂, .meq A₁ A₂], [.meq (.msmul s₁ A₁) (.msmul s₂ A₂)]⟩
  | meqCongrMul (A₁ A₂ B₁ B₂ : MatTerm) :
      LAProof frag ⟨[.meq A₁ A₂, .meq B₁ B₂], [.meq (.mmul A₁ B₁) (.mmul A₂ B₂)]⟩
  | meqCongrTrans (A B : MatTerm) :
      LAProof frag ⟨[.meq A B], [.meq (.mtrans A) (.mtrans B)]⟩
  | meqCongrHcat (A₁ A₂ B₁ B₂ : MatTerm) :
      LAProof frag ⟨[.meq A₁ A₂, .meq B₁ B₂], [.meq (.mhcat A₁ B₁) (.mhcat A₂ B₂)]⟩
  | meqCongrVcat (A₁ A₂ B₁ B₂ : MatTerm) :
      LAProof frag ⟨[.meq A₁ A₂, .meq B₁ B₂], [.meq (.mvcat A₁ B₁) (.mvcat A₂ B₂)]⟩
  | meqCongrId (m n : IdxTerm) :
      LAProof frag ⟨[.ieq m n], [.meq (.mid m) (.mid n)]⟩
  | meqCongrZero (r₁ r₂ c₁ c₂ : IdxTerm) :
      LAProof frag ⟨[.ieq r₁ r₂, .ieq c₁ c₂], [.meq (.mzero r₁ c₁) (.mzero r₂ c₂)]⟩
  -- Index arithmetic & induction
  | iconstAdd (c₁ c₂ : Nat) :
      LAProof frag ⟨[], [.ieq (.iadd (.iconst c₁) (.iconst c₂)) (.iconst (c₁ + c₂))]⟩
  | iaddZero (a : IdxTerm) : LAProof frag ⟨[], [.ieq (.iadd a (.iconst 0)) a]⟩
  | iaddComm (a b : IdxTerm) : LAProof frag ⟨[], [.ieq (.iadd a b) (.iadd b a)]⟩
  | iaddAssoc (a b c : IdxTerm) :
      LAProof frag ⟨[], [.ieq (.iadd (.iadd a b) c) (.iadd a (.iadd b c))]⟩
  | isubZero (a : IdxTerm) : LAProof frag ⟨[], [.ieq (.isub a (.iconst 0)) a]⟩
  | iaddSubCancel (a b : IdxTerm) : LAProof frag ⟨[], [.ieq (.isub (.iadd a b) b) a]⟩
  | ileRefl (a : IdxTerm) : LAProof frag ⟨[], [.ile a a]⟩
  | ileTrans (a b c : IdxTerm) : LAProof frag ⟨[.ile a b, .ile b c], [.ile a c]⟩
  | idxInd {Γ : List LAAtom} (k : Nat) (φ : LAAtom) (t : IdxTerm)
      (hFreshΓ : ∀ ψ ∈ Γ, k ∉ ψ.freeIdx)
      (hcf0 : substCaptureFree (.iconst 0) φ.boundIdx = true)
      (hcfS : substCaptureFree (.iadd (.ivar k) (.iconst 1)) φ.boundIdx = true)
      (hcfT : substCaptureFree t φ.boundIdx = true) :
      LAProof frag ⟨Γ, [φ.substIdx k (.iconst 0)]⟩ →
      LAProof frag ⟨φ :: Γ, [φ.substIdx k (.iadd (.ivar k) (.iconst 1))]⟩ →
      LAProof frag ⟨Γ, [φ.substIdx k t]⟩
  -- Commutative-ring axioms for scalars
  | saddComm (a b : ScalarTerm) : LAProof frag ⟨[], [.seq (.sadd a b) (.sadd b a)]⟩
  | saddAssoc (a b c : ScalarTerm) :
      LAProof frag ⟨[], [.seq (.sadd (.sadd a b) c) (.sadd a (.sadd b c))]⟩
  | saddZero (a : ScalarTerm) : LAProof frag ⟨[], [.seq (.sadd a (.sconst 0)) a]⟩
  | saddNeg (a : ScalarTerm) : LAProof frag ⟨[], [.seq (.sadd a (.sneg a)) (.sconst 0)]⟩
  | smulComm (a b : ScalarTerm) : LAProof frag ⟨[], [.seq (.smul a b) (.smul b a)]⟩
  | smulAssoc (a b c : ScalarTerm) :
      LAProof frag ⟨[], [.seq (.smul (.smul a b) c) (.smul a (.smul b c))]⟩
  | smulOne (a : ScalarTerm) : LAProof frag ⟨[], [.seq (.smul a (.sconst 1)) a]⟩
  | sleftDistrib (a b c : ScalarTerm) :
      LAProof frag ⟨[], [.seq (.smul a (.sadd b c)) (.sadd (.smul a b) (.smul a c))]⟩
  | sconstAdd (c₁ c₂ : Int) :
      LAProof frag ⟨[], [.seq (.sadd (.sconst c₁) (.sconst c₂)) (.sconst (c₁ + c₂))]⟩
  | sconstMul (c₁ c₂ : Int) :
      LAProof frag ⟨[], [.seq (.smul (.sconst c₁) (.sconst c₂)) (.sconst (c₁ * c₂))]⟩
  | sconstNeg (c : Int) : LAProof frag ⟨[], [.seq (.sneg (.sconst c)) (.sconst (-c))]⟩
  | snegNeg (a : ScalarTerm) : LAProof frag ⟨[], [.seq (.sneg (.sneg a)) a]⟩
  | snegEqMul (a : ScalarTerm) :
      LAProof frag ⟨[], [.seq (.sneg a) (.smul (.sconst (-1)) a)]⟩
  -- Finite summation (`Σ`) axioms
  | ssumZero (kVar : Nat) (body : ScalarTerm) :
      LAProof frag ⟨[], [.seq (.ssum kVar (.iconst 0) body) (.sconst 0)]⟩
  | ssumSucc (kVar : Nat) (b : IdxTerm) (body : ScalarTerm)
      (hcf : substCaptureFree b body.boundIdx = true) :
      LAProof frag ⟨[],
        [.seq (.ssum kVar (.iadd b (.iconst 1)) body)
          (.sadd (.ssum kVar b body) (body.substIdx kVar b))]⟩
  | ssumAdd (kVar : Nat) (b : IdxTerm) (f g : ScalarTerm) :
      LAProof frag ⟨[],
        [.seq (.ssum kVar b (.sadd f g)) (.sadd (.ssum kVar b f) (.ssum kVar b g))]⟩
  | ssumSmul (kVar : Nat) (b : IdxTerm) (c f : ScalarTerm) (hFresh : kVar ∉ c.freeIdx) :
      LAProof frag ⟨[],
        [.seq (.ssum kVar b (.smul c f)) (.smul c (.ssum kVar b f))]⟩
  | ssumCongr {Γ : List LAAtom} (kVar : Nat) (b : IdxTerm) (f g : ScalarTerm)
      (hFreshΓ : ∀ ψ ∈ Γ, kVar ∉ ψ.freeIdx) (hFreshB : kVar ∉ b.freeIdx) :
      LAProof frag ⟨LAAtom.ilt (.ivar kVar) b :: Γ, [.seq f g]⟩ →
      LAProof frag ⟨Γ, [.seq (.ssum kVar b f) (.ssum kVar b g)]⟩
  -- Matrix dimension & entry axioms (`LA`)
  | mzeroRows (r c : IdxTerm) : LAProof frag ⟨[], [.ieq (.irows (.mzero r c)) r]⟩
  | mzeroCols (r c : IdxTerm) : LAProof frag ⟨[], [.ieq (.icols (.mzero r c)) c]⟩
  | midRows (n : IdxTerm) : LAProof frag ⟨[], [.ieq (.irows (.mid n)) n]⟩
  | midCols (n : IdxTerm) : LAProof frag ⟨[], [.ieq (.icols (.mid n)) n]⟩
  | maddRows (A B : MatTerm) : LAProof frag ⟨[], [.ieq (.irows (.madd A B)) (.irows A)]⟩
  | maddCols (A B : MatTerm) : LAProof frag ⟨[], [.ieq (.icols (.madd A B)) (.icols A)]⟩
  | mnegRows (A : MatTerm) : LAProof frag ⟨[], [.ieq (.irows (.mneg A)) (.irows A)]⟩
  | mnegCols (A : MatTerm) : LAProof frag ⟨[], [.ieq (.icols (.mneg A)) (.icols A)]⟩
  | msmulRows (s : ScalarTerm) (A : MatTerm) :
      LAProof frag ⟨[], [.ieq (.irows (.msmul s A)) (.irows A)]⟩
  | msmulCols (s : ScalarTerm) (A : MatTerm) :
      LAProof frag ⟨[], [.ieq (.icols (.msmul s A)) (.icols A)]⟩
  | mmulRows (A B : MatTerm) : LAProof frag ⟨[], [.ieq (.irows (.mmul A B)) (.irows A)]⟩
  | mmulCols (A B : MatTerm) : LAProof frag ⟨[], [.ieq (.icols (.mmul A B)) (.icols B)]⟩
  | mtransRows (A : MatTerm) : LAProof frag ⟨[], [.ieq (.irows (.mtrans A)) (.icols A)]⟩
  | mtransCols (A : MatTerm) : LAProof frag ⟨[], [.ieq (.icols (.mtrans A)) (.irows A)]⟩
  | mhcatRows (A B : MatTerm) : LAProof frag ⟨[], [.ieq (.irows (.mhcat A B)) (.irows A)]⟩
  | mhcatCols (A B : MatTerm) :
      LAProof frag ⟨[], [.ieq (.icols (.mhcat A B)) (.iadd (.icols A) (.icols B))]⟩
  | mvcatRows (A B : MatTerm) :
      LAProof frag ⟨[], [.ieq (.irows (.mvcat A B)) (.iadd (.irows A) (.irows B))]⟩
  | mvcatCols (A B : MatTerm) : LAProof frag ⟨[], [.ieq (.icols (.mvcat A B)) (.icols A)]⟩
  | msubRows (A : MatTerm) (r₀ c₀ r c : IdxTerm) :
      LAProof frag ⟨[], [.ieq (.irows (.msub A r₀ c₀ r c)) r]⟩
  | msubCols (A : MatTerm) (r₀ c₀ r c : IdxTerm) :
      LAProof frag ⟨[], [.ieq (.icols (.msub A r₀ c₀ r c)) c]⟩
  | mlambdaRows (r c : IdxTerm) (iV jV : Nat) (body : ScalarTerm) :
      LAProof frag ⟨[], [.ieq (.irows (.mlambda r c iV jV body)) r]⟩
  | mlambdaCols (r c : IdxTerm) (iV jV : Nat) (body : ScalarTerm) :
      LAProof frag ⟨[], [.ieq (.icols (.mlambda r c iV jV body)) c]⟩
  | mmulEntry (A B : MatTerm) (i j : IdxTerm) (kVar : Nat)
      (hkA : kVar ∉ A.freeIdx) (hkB : kVar ∉ B.freeIdx)
      (hki : kVar ∉ i.freeIdx) (hkj : kVar ∉ j.freeIdx) :
      LAProof frag ⟨[LAAtom.ilt i (.irows A), LAAtom.ilt j (.icols B)],
        [.seq (.sentry (.mmul A B) i j)
          (.ssum kVar (.icols A) (.smul (.sentry A i (.ivar kVar)) (.sentry B (.ivar kVar) j)))]⟩
  | mext {Γ : List LAAtom} (A B : MatTerm) (iVar jVar : Nat)
      (hij : iVar ≠ jVar)
      (hFreshΓi : ∀ ψ ∈ Γ, iVar ∉ ψ.freeIdx) (hFreshΓj : ∀ ψ ∈ Γ, jVar ∉ ψ.freeIdx)
      (hFreshAi : iVar ∉ A.freeIdx) (hFreshAj : jVar ∉ A.freeIdx)
      (hFreshBi : iVar ∉ B.freeIdx) (hFreshBj : jVar ∉ B.freeIdx) :
      LAProof frag ⟨Γ, [.ieq (.irows A) (.irows B)]⟩ →
      LAProof frag ⟨Γ, [.ieq (.icols A) (.icols B)]⟩ →
      LAProof frag ⟨LAAtom.ilt (.ivar iVar) (.irows A) :: LAAtom.ilt (.ivar jVar) (.icols A) :: Γ,
        [.seq (.sentry A (.ivar iVar) (.ivar jVar)) (.sentry B (.ivar iVar) (.ivar jVar))]⟩ →
      LAProof frag ⟨Γ, [.meq A B]⟩
  -- Matrix-algebra & block-decomposition axioms of Soltys–Cook `LA`
  | maddComm (A B : MatTerm) :
      LAProof frag ⟨[.ieq (.irows A) (.irows B), .ieq (.icols A) (.icols B)],
        [.meq (.madd A B) (.madd B A)]⟩
  | maddAssoc (A B C : MatTerm) :
      LAProof frag ⟨[.ieq (.irows A) (.irows B), .ieq (.icols A) (.icols B)],
        [.meq (.madd (.madd A B) C) (.madd A (.madd B C))]⟩
  | maddZero (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.madd A (.mzero (.irows A) (.icols A))) A]⟩
  | maddNeg (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.madd A (.mneg A)) (.mzero (.irows A) (.icols A))]⟩
  | mnegEqSmul (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.mneg A) (.msmul (.sconst (-1)) A)]⟩
  | msmulOne (A : MatTerm) : LAProof frag ⟨[], [.meq (.msmul (.sconst 1) A) A]⟩
  | msmulZero (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.msmul (.sconst 0) A) (.mzero (.irows A) (.icols A))]⟩
  | msmulMul (s t : ScalarTerm) (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.msmul s (.msmul t A)) (.msmul (.smul s t) A)]⟩
  | maddSmul (s t : ScalarTerm) (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.msmul (.sadd s t) A) (.madd (.msmul s A) (.msmul t A))]⟩
  | msmulAdd (s : ScalarTerm) (A B : MatTerm) :
      LAProof frag ⟨[], [.meq (.msmul s (.madd A B)) (.madd (.msmul s A) (.msmul s B))]⟩
  | mmulAssoc (A B C : MatTerm) :
      LAProof frag ⟨[.ieq (.icols A) (.irows B)],
        [.meq (.mmul (.mmul A B) C) (.mmul A (.mmul B C))]⟩
  | mmulIdL (A : MatTerm) : LAProof frag ⟨[], [.meq (.mmul (.mid (.irows A)) A) A]⟩
  | mmulIdR (A : MatTerm) : LAProof frag ⟨[], [.meq (.mmul A (.mid (.icols A))) A]⟩
  | mmulZeroL (r m : IdxTerm) (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.mmul (.mzero r m) A) (.mzero r (.icols A))]⟩
  | mmulZeroR (A : MatTerm) (m c : IdxTerm) :
      LAProof frag ⟨[], [.meq (.mmul A (.mzero m c)) (.mzero (.irows A) c)]⟩
  | mmulAddL (A B C : MatTerm) :
      LAProof frag ⟨[.ieq (.icols A) (.irows B), .ieq (.irows B) (.irows C),
          .ieq (.icols B) (.icols C)],
        [.meq (.mmul A (.madd B C)) (.madd (.mmul A B) (.mmul A C))]⟩
  | mmulAddR (A B C : MatTerm) :
      LAProof frag ⟨[.ieq (.irows A) (.irows B), .ieq (.icols A) (.icols B)],
        [.meq (.mmul (.madd A B) C) (.madd (.mmul A C) (.mmul B C))]⟩
  | mmulSmulL (s : ScalarTerm) (A B : MatTerm) :
      LAProof frag ⟨[], [.meq (.mmul (.msmul s A) B) (.msmul s (.mmul A B))]⟩
  | mmulSmulR (s : ScalarTerm) (A B : MatTerm) :
      LAProof frag ⟨[.ieq (.icols A) (.irows B)],
        [.meq (.mmul A (.msmul s B)) (.msmul s (.mmul A B))]⟩
  | mtransTrans (A : MatTerm) : LAProof frag ⟨[], [.meq (.mtrans (.mtrans A)) A]⟩
  | mtransMul (A B : MatTerm) :
      LAProof frag ⟨[.ieq (.icols A) (.irows B)],
        [.meq (.mtrans (.mmul A B)) (.mmul (.mtrans B) (.mtrans A))]⟩
  | mhcatSub (A : MatTerm) (k : IdxTerm) :
      LAProof frag ⟨[.ile k (.icols A)],
        [.meq (.mhcat (.msub A (.iconst 0) (.iconst 0) (.irows A) k)
          (.msub A (.iconst 0) k (.irows A) (.isub (.icols A) k))) A]⟩
  | mvcatSub (A : MatTerm) (k : IdxTerm) :
      LAProof frag ⟨[.ile k (.irows A)],
        [.meq (.mvcat (.msub A (.iconst 0) (.iconst 0) k (.icols A))
          (.msub A k (.iconst 0) (.isub (.irows A) k) (.icols A))) A]⟩
  | mmulHcat (A B C : MatTerm) :
      LAProof frag ⟨[.ieq (.icols A) (.irows B), .ieq (.irows B) (.irows C)],
        [.meq (.mmul A (.mhcat B C)) (.mhcat (.mmul A B) (.mmul A C))]⟩
  | mvcatMul (A B C : MatTerm) :
      LAProof frag ⟨[.ieq (.icols A) (.icols B)],
        [.meq (.mmul (.mvcat A B) C) (.mvcat (.mmul A C) (.mmul B C))]⟩
  | mhcatMulVcat (A B C D : MatTerm) :
      LAProof frag ⟨[.ieq (.irows A) (.irows B), .ieq (.icols A) (.irows C),
          .ieq (.icols B) (.irows D), .ieq (.icols C) (.icols D)],
        [.meq (.mmul (.mhcat A B) (.mvcat C D)) (.madd (.mmul A C) (.mmul B D))]⟩
  -- `LAP`-only powering & iterated matrix product axioms (gated by `frag = .lap`)
  | mpowCongr (h : frag = .lap) (A₁ A₂ : MatTerm) (k₁ k₂ : IdxTerm) :
      LAProof frag ⟨[.meq A₁ A₂, .ieq k₁ k₂], [.meq (.mpow A₁ k₁) (.mpow A₂ k₂)]⟩
  | mpowRows (h : frag = .lap) (A : MatTerm) (k : IdxTerm) :
      LAProof frag ⟨[], [.ieq (.irows (.mpow A k)) (.irows A)]⟩
  | mpowCols (h : frag = .lap) (A : MatTerm) (k : IdxTerm) :
      LAProof frag ⟨[.ieq (.irows A) (.icols A)], [.ieq (.icols (.mpow A k)) (.irows A)]⟩
  | mpowZero (h : frag = .lap) (A : MatTerm) :
      LAProof frag ⟨[], [.meq (.mpow A (.iconst 0)) (.mid (.irows A))]⟩
  | mpowSucc (h : frag = .lap) (A : MatTerm) (k : IdxTerm) :
      LAProof frag ⟨[], [.meq (.mpow A (.iadd k (.iconst 1))) (.mmul (.mpow A k) A)]⟩
  | miterProdRows (h : frag = .lap) (kVar : Nat) (b d : IdxTerm) (body : MatTerm) :
      LAProof frag ⟨[], [.ieq (.irows (.miterProd kVar b d body)) d]⟩
  | miterProdZero (h : frag = .lap) (kVar : Nat) (d : IdxTerm) (body : MatTerm) :
      LAProof frag ⟨[], [.meq (.miterProd kVar (.iconst 0) d body) (.mid d)]⟩
  | miterProdSucc (h : frag = .lap) (kVar : Nat) (b d : IdxTerm) (body : MatTerm)
      (hcf : substCaptureFree b body.boundIdx = true) :
      LAProof frag ⟨[],
        [.meq (.miterProd kVar (.iadd b (.iconst 1)) d body)
          (.mmul (.miterProd kVar b d body) (body.substIdx kVar b))]⟩

/-- Concrete type of `LA` proofs (pure quantifier-free linear algebra without powering). -/
abbrev LAOnlyProof (S : LASequent) := LAProof .la S

/-- Concrete type of `LAP` proofs (`LA` augmented with matrix powering & iterated products). -/
abbrev LAPProof (S : LASequent) := LAProof .lap S

/-- Explicit syntactic proof size (node count) of an `LAProof`. -/
def LAProof.proofSize {frag : LAFragment} : {S : LASequent} → LAProof frag S → Nat
  | _, .struct _ _ d => d.proofSize + 1
  | _, .cut _ d₁ d₂ => d₁.proofSize + d₂.proofSize + 1
  | _, .idxInd _ _ _ _ _ _ _ d0 dS => d0.proofSize + dS.proofSize + 1
  | _, .ssumCongr _ _ _ _ _ _ d => d.proofSize + 1
  | _, .mext _ _ _ _ _ _ _ _ _ _ _ dr dc de => dr.proofSize + dc.proofSize + de.proofSize + 1
  | _, _ => 1

/-- Every `LAProof` has strictly positive `proofSize` (`≥ 1`). -/
theorem LAProof.proofSize_pos {frag : LAFragment} {S : LASequent} (π : LAProof frag S) :
    1 ≤ π.proofSize := by
  cases π <;> exact Nat.le_add_left 1 _

/-- Lift any pure `LA` proof (`LAOnlyProof S`) into `LAP` (`LAPProof S`) with identical size. -/
def LAProof.toLAP : {S : LASequent} → LAOnlyProof S → LAPProof S
  | _, .ax φ => .ax φ
  | _, .struct hΓ hΔ d => .struct hΓ hΔ d.toLAP
  | _, .cut φ d₁ d₂ => .cut φ d₁.toLAP d₂.toLAP
  | _, .ieqRefl a => .ieqRefl a
  | _, .ieqSymm a b => .ieqSymm a b
  | _, .ieqTrans a b c => .ieqTrans a b c
  | _, .seqRefl s => .seqRefl s
  | _, .seqSymm s₁ s₂ => .seqSymm s₁ s₂
  | _, .seqTrans s₁ s₂ s₃ => .seqTrans s₁ s₂ s₃
  | _, .meqRefl A => .meqRefl A
  | _, .meqSymm A B => .meqSymm A B
  | _, .meqTrans A B C => .meqTrans A B C
  | _, .ieqCongrRows A B => .ieqCongrRows A B
  | _, .ieqCongrCols A B => .ieqCongrCols A B
  | _, .ieqCongrAdd a₁ a₂ b₁ b₂ => .ieqCongrAdd a₁ a₂ b₁ b₂
  | _, .ieqCongrSub a₁ a₂ b₁ b₂ => .ieqCongrSub a₁ a₂ b₁ b₂
  | _, .seqCongrAdd a₁ a₂ b₁ b₂ => .seqCongrAdd a₁ a₂ b₁ b₂
  | _, .seqCongrNeg a b => .seqCongrNeg a b
  | _, .seqCongrMul a₁ a₂ b₁ b₂ => .seqCongrMul a₁ a₂ b₁ b₂
  | _, .seqCongrEntry A B i₁ i₂ j₁ j₂ => .seqCongrEntry A B i₁ i₂ j₁ j₂
  | _, .meqCongrAdd A₁ A₂ B₁ B₂ => .meqCongrAdd A₁ A₂ B₁ B₂
  | _, .meqCongrNeg A B => .meqCongrNeg A B
  | _, .meqCongrSmul s₁ s₂ A₁ A₂ => .meqCongrSmul s₁ s₂ A₁ A₂
  | _, .meqCongrMul A₁ A₂ B₁ B₂ => .meqCongrMul A₁ A₂ B₁ B₂
  | _, .meqCongrTrans A B => .meqCongrTrans A B
  | _, .meqCongrHcat A₁ A₂ B₁ B₂ => .meqCongrHcat A₁ A₂ B₁ B₂
  | _, .meqCongrVcat A₁ A₂ B₁ B₂ => .meqCongrVcat A₁ A₂ B₁ B₂
  | _, .meqCongrId m n => .meqCongrId m n
  | _, .meqCongrZero r₁ r₂ c₁ c₂ => .meqCongrZero r₁ r₂ c₁ c₂
  | _, .iconstAdd c₁ c₂ => .iconstAdd c₁ c₂
  | _, .iaddZero a => .iaddZero a
  | _, .iaddComm a b => .iaddComm a b
  | _, .iaddAssoc a b c => .iaddAssoc a b c
  | _, .isubZero a => .isubZero a
  | _, .iaddSubCancel a b => .iaddSubCancel a b
  | _, .ileRefl a => .ileRefl a
  | _, .ileTrans a b c => .ileTrans a b c
  | _, .idxInd k φ t hF h0 hS hT d0 dS => .idxInd k φ t hF h0 hS hT d0.toLAP dS.toLAP
  | _, .saddComm a b => .saddComm a b
  | _, .saddAssoc a b c => .saddAssoc a b c
  | _, .saddZero a => .saddZero a
  | _, .saddNeg a => .saddNeg a
  | _, .smulComm a b => .smulComm a b
  | _, .smulAssoc a b c => .smulAssoc a b c
  | _, .smulOne a => .smulOne a
  | _, .sleftDistrib a b c => .sleftDistrib a b c
  | _, .sconstAdd c₁ c₂ => .sconstAdd c₁ c₂
  | _, .sconstMul c₁ c₂ => .sconstMul c₁ c₂
  | _, .sconstNeg c => .sconstNeg c
  | _, .snegNeg a => .snegNeg a
  | _, .snegEqMul a => .snegEqMul a
  | _, .ssumZero k b => .ssumZero k b
  | _, .ssumSucc k b body hcf => .ssumSucc k b body hcf
  | _, .ssumAdd k b f g => .ssumAdd k b f g
  | _, .ssumSmul k b c f hF => .ssumSmul k b c f hF
  | _, .ssumCongr k b f g hFΓ hFb d => .ssumCongr k b f g hFΓ hFb d.toLAP
  | _, .mzeroRows r c => .mzeroRows r c
  | _, .mzeroCols r c => .mzeroCols r c
  | _, .midRows n => .midRows n
  | _, .midCols n => .midCols n
  | _, .maddRows A B => .maddRows A B
  | _, .maddCols A B => .maddCols A B
  | _, .mnegRows A => .mnegRows A
  | _, .mnegCols A => .mnegCols A
  | _, .msmulRows s A => .msmulRows s A
  | _, .msmulCols s A => .msmulCols s A
  | _, .mmulRows A B => .mmulRows A B
  | _, .mmulCols A B => .mmulCols A B
  | _, .mtransRows A => .mtransRows A
  | _, .mtransCols A => .mtransCols A
  | _, .mhcatRows A B => .mhcatRows A B
  | _, .mhcatCols A B => .mhcatCols A B
  | _, .mvcatRows A B => .mvcatRows A B
  | _, .mvcatCols A B => .mvcatCols A B
  | _, .msubRows A r₀ c₀ r c => .msubRows A r₀ c₀ r c
  | _, .msubCols A r₀ c₀ r c => .msubCols A r₀ c₀ r c
  | _, .mlambdaRows r c iV jV b => .mlambdaRows r c iV jV b
  | _, .mlambdaCols r c iV jV b => .mlambdaCols r c iV jV b
  | _, .mmulEntry A B i j k hkA hkB hki hkj => .mmulEntry A B i j k hkA hkB hki hkj
  | _, .mext A B iV jV hij h1 h2 h3 h4 h5 h6 dr dc de =>
      .mext A B iV jV hij h1 h2 h3 h4 h5 h6 dr.toLAP dc.toLAP de.toLAP
  | _, .maddComm A B => .maddComm A B
  | _, .maddAssoc A B C => .maddAssoc A B C
  | _, .maddZero A => .maddZero A
  | _, .maddNeg A => .maddNeg A
  | _, .mnegEqSmul A => .mnegEqSmul A
  | _, .msmulOne A => .msmulOne A
  | _, .msmulZero A => .msmulZero A
  | _, .msmulMul s t A => .msmulMul s t A
  | _, .maddSmul s t A => .maddSmul s t A
  | _, .msmulAdd s A B => .msmulAdd s A B
  | _, .mmulAssoc A B C => .mmulAssoc A B C
  | _, .mmulIdL A => .mmulIdL A
  | _, .mmulIdR A => .mmulIdR A
  | _, .mmulZeroL r m A => .mmulZeroL r m A
  | _, .mmulZeroR A m c => .mmulZeroR A m c
  | _, .mmulAddL A B C => .mmulAddL A B C
  | _, .mmulAddR A B C => .mmulAddR A B C
  | _, .mmulSmulL s A B => .mmulSmulL s A B
  | _, .mmulSmulR s A B => .mmulSmulR s A B
  | _, .mtransTrans A => .mtransTrans A
  | _, .mtransMul A B => .mtransMul A B
  | _, .mhcatSub A k => .mhcatSub A k
  | _, .mvcatSub A k => .mvcatSub A k
  | _, .mmulHcat A B C => .mmulHcat A B C
  | _, .mvcatMul A B C => .mvcatMul A B C
  | _, .mhcatMulVcat A B C D => .mhcatMulVcat A B C D
  | _, .mpowCongr h .. => nomatch h
  | _, .mpowRows h .. => nomatch h
  | _, .mpowCols h .. => nomatch h
  | _, .mpowZero h .. => nomatch h
  | _, .mpowSucc h .. => nomatch h
  | _, .miterProdRows h .. => nomatch h
  | _, .miterProdZero h .. => nomatch h
  | _, .miterProdSucc h .. => nomatch h

/-- `LAProof.toLAP` preserves `proofSize` identically. -/
theorem LAProof.toLAP_proofSize {S : LASequent} (π : LAOnlyProof S) :
    π.toLAP.proofSize = π.proofSize := by
  induction π with
  | struct _ _ _ ih => exact congrArg (· + 1) ih
  | cut _ _ _ ih₁ ih₂ => exact congrArg (· + 1) (congrArg₂ (· + ·) ih₁ ih₂)
  | idxInd _ _ _ _ _ _ _ _ _ ih0 ihS => exact congrArg (· + 1) (congrArg₂ (· + ·) ih0 ihS)
  | ssumCongr _ _ _ _ _ _ _ ih => exact congrArg (· + 1) ih
  | mext _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihr ihc ihe =>
      exact congrArg (· + 1) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ihr ihc) ihe)
  | mpowCongr h _ _ _ _ => nomatch h
  | mpowRows h _ _ => nomatch h
  | mpowCols h _ _ => nomatch h
  | mpowZero h _ => nomatch h
  | mpowSucc h _ _ => nomatch h
  | miterProdRows h _ _ _ _ => nomatch h
  | miterProdZero h _ _ _ => nomatch h
  | miterProdSucc h _ _ _ _ _ => nomatch h
  | _ => rfl

/-- **Unconditional Soundness of `LAProof` over Every Commutative Ring (`laProof_sound_general`,
choice-free):**
Every derivable sequent in `LA` or `LAP` holds under every three-sorted assignment `ρ : LAEnv R`
over every `[CommRing R]`. -/
theorem laProof_sound_general {frag : LAFragment} {R : Type} [CommRing R]
    {S : LASequent} (π : LAProof frag S) : ∀ (ρ : LAEnv R), S.holds ρ := by
  induction π with
  | ax φ => intro ρ h; exact ⟨φ, List.mem_cons_self, h φ List.mem_cons_self⟩
  | struct hΓ hΔ _ ih =>
      intro ρ h
      obtain ⟨ψ, hψ, hhold⟩ := ih ρ fun φ hφ => h φ (hΓ φ hφ)
      exact ⟨ψ, hΔ ψ hψ, hhold⟩
  | cut φ _ _ ih₁ ih₂ =>
      intro ρ h
      obtain ⟨ψ, hψ, hhold⟩ := ih₁ ρ h
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact ih₂ ρ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hΓ
          · exact hhold
          · exact h χ hΓ
      · exact ⟨ψ, hrest, hhold⟩
  | ieqRefl a => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | ieqSymm a b =>
      intro ρ h
      exact ⟨_, List.mem_cons_self, (h _ List.mem_cons_self).symm⟩
  | ieqTrans a b c =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        (h _ List.mem_cons_self).trans (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | seqRefl s => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | seqSymm s₁ s₂ =>
      intro ρ h
      exact ⟨_, List.mem_cons_self, (h _ List.mem_cons_self).symm⟩
  | seqTrans s₁ s₂ s₃ =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        (h _ List.mem_cons_self).trans (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | meqRefl A => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | meqSymm A B =>
      intro ρ h
      exact ⟨_, List.mem_cons_self, (h _ List.mem_cons_self).symm⟩
  | meqTrans A B C =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        (h _ List.mem_cons_self).trans (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | ieqCongrRows _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, congrArg DynMat.rows (h _ List.mem_cons_self)⟩
  | ieqCongrCols _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, congrArg DynMat.cols (h _ List.mem_cons_self)⟩
  | ieqCongrAdd _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ (· + ·) (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | ieqCongrSub _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ (· - ·) (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | seqCongrAdd _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ (· + ·) (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | seqCongrNeg _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, congrArg (- ·) (h _ List.mem_cons_self)⟩
  | seqCongrMul _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ (· * ·) (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | seqCongrEntry _ _ _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, by
      dsimp only [LAAtom.holds, ScalarTerm.eval]
      rw [h _ List.mem_cons_self, h _ (List.mem_cons_of_mem _ List.mem_cons_self),
        h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]⟩
  | meqCongrAdd _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ DynMat.add (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | meqCongrNeg _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, congrArg DynMat.neg (h _ List.mem_cons_self)⟩
  | meqCongrSmul _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ DynMat.smul (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | meqCongrMul _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ DynMat.mul (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | meqCongrTrans _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, congrArg DynMat.trans (h _ List.mem_cons_self)⟩
  | meqCongrHcat _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ DynMat.hcat (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | meqCongrVcat _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ DynMat.vcat (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | meqCongrId _ _ => exact fun ρ h => ⟨_, List.mem_cons_self, congrArg DynMat.id (h _ List.mem_cons_self)⟩
  | meqCongrZero _ _ _ _ => exact fun ρ h => ⟨_, List.mem_cons_self,
      congrArg₂ DynMat.zero (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | iconstAdd c₁ c₂ => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | iaddZero a => intro ρ _; exact ⟨_, List.mem_cons_self, Nat.add_zero _⟩
  | iaddComm a b => intro ρ _; exact ⟨_, List.mem_cons_self, Nat.add_comm _ _⟩
  | iaddAssoc a b c => intro ρ _; exact ⟨_, List.mem_cons_self, Nat.add_assoc _ _ _⟩
  | isubZero a => intro ρ _; exact ⟨_, List.mem_cons_self, Nat.sub_zero _⟩
  | iaddSubCancel a b => intro ρ _; exact ⟨_, List.mem_cons_self, Nat.add_sub_cancel _ _⟩
  | ileRefl a => intro ρ _; exact ⟨_, List.mem_cons_self, Nat.le_refl _⟩
  | ileTrans a b c =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        Nat.le_trans (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | idxInd k φ t hFreshΓ hcf0 hcfS hcfT _ _ ih0 ihS =>
      intro ρ hΓ
      have hstep : ∀ n : Nat, φ.holds (ρ.updateIdx k n) := by
        intro n
        induction n with
        | zero =>
            obtain ⟨ψ, hψ, hhold⟩ := ih0 ρ hΓ
            rcases List.mem_singleton.mp hψ with rfl
            exact (φ.holds_substIdx k (.iconst 0) ρ hcf0).mp hhold
        | succ n ihn =>
            have hΓ' : ∀ χ ∈ φ :: _, χ.holds (ρ.updateIdx k n) := fun χ hχ => by
              rcases List.mem_cons.mp hχ with rfl | hrest
              · exact ihn
              · exact (χ.holds_updateIdx_of_not_mem ρ (hFreshΓ χ hrest) n).mpr (hΓ χ hrest)
            obtain ⟨ψ, hψ, hhold⟩ := ihS (ρ.updateIdx k n) hΓ'
            rcases List.mem_singleton.mp hψ with rfl
            have h1 := (φ.holds_substIdx k (.iadd (.ivar k) (.iconst 1))
              (ρ.updateIdx k n) hcfS).mp hhold
            have heval : (IdxTerm.iadd (.ivar k) (.iconst 1)).eval (ρ.updateIdx k n) = n + 1 := by
              simp [IdxTerm.eval, LAEnv.updateIdx]
            rwa [heval, LAEnv.updateIdx_self] at h1
      exact ⟨_, List.mem_cons_self, (φ.holds_substIdx k t ρ hcfT).mpr (hstep (t.eval ρ))⟩
  | saddComm a b => intro ρ _; exact ⟨_, List.mem_cons_self, add_comm _ _⟩
  | saddAssoc a b c => intro ρ _; exact ⟨_, List.mem_cons_self, add_assoc _ _ _⟩
  | saddZero _ => exact fun _ _ => ⟨_, List.mem_cons_self,
      by simp only [LAAtom.holds, ScalarTerm.eval, Int.cast_zero, add_zero]⟩
  | saddNeg _ => exact fun _ _ => ⟨_, List.mem_cons_self,
      by simp only [LAAtom.holds, ScalarTerm.eval, Int.cast_zero, add_neg_cancel]⟩
  | smulComm _ _ => exact fun _ _ => ⟨_, List.mem_cons_self, mul_comm _ _⟩
  | smulAssoc _ _ _ => exact fun _ _ => ⟨_, List.mem_cons_self, mul_assoc _ _ _⟩
  | smulOne _ => exact fun _ _ => ⟨_, List.mem_cons_self,
      by simp only [LAAtom.holds, ScalarTerm.eval, Int.cast_one, mul_one]⟩
  | sleftDistrib _ _ _ => exact fun _ _ => ⟨_, List.mem_cons_self, left_distrib _ _ _⟩
  | sconstAdd _ _ => exact fun _ _ => ⟨_, List.mem_cons_self,
      by simp only [LAAtom.holds, ScalarTerm.eval, Int.cast_add]⟩
  | sconstMul _ _ => exact fun _ _ => ⟨_, List.mem_cons_self,
      by simp only [LAAtom.holds, ScalarTerm.eval, Int.cast_mul]⟩
  | sconstNeg _ => exact fun _ _ => ⟨_, List.mem_cons_self,
      by simp only [LAAtom.holds, ScalarTerm.eval, Int.cast_neg]⟩
  | snegNeg _ => exact fun _ _ => ⟨_, List.mem_cons_self, neg_neg _⟩
  | snegEqMul _ => exact fun _ _ => ⟨_, List.mem_cons_self, by dsimp [LAAtom.holds, ScalarTerm.eval]; ring⟩
  | ssumZero kVar body =>
      intro ρ _
      exact ⟨_, List.mem_cons_self, by
        dsimp only [LAAtom.holds, ScalarTerm.eval, IdxTerm.eval, rangeSum]
        exact Int.cast_zero.symm⟩
  | ssumSucc kVar b body hcf =>
      intro ρ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [LAAtom.holds, ScalarTerm.eval, IdxTerm.eval]
      rw [rangeSum_succ, (eval_substIdx_aux (R := R) kVar b).2.1 body ρ hcf]
  | ssumAdd kVar b f g =>
      intro ρ _; exact ⟨_, List.mem_cons_self, rangeSum_add _ _ _⟩
  | ssumSmul kVar b c f hFresh =>
      intro ρ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [LAAtom.holds, ScalarTerm.eval]
      rw [← rangeSum_mul_left]
      exact rangeSum_congr fun val _ => by rw [c.eval_updateIdx_of_not_mem ρ hFresh val]
  | ssumCongr kVar b f g hFreshΓ hFreshB _ ih =>
      intro ρ hΓ
      refine ⟨_, List.mem_cons_self, rangeSum_congr fun val hval => ?_⟩
      obtain ⟨ψ, hψ, hhold⟩ := ih (ρ.updateIdx kVar val) fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hrest
        · dsimp only [LAAtom.ilt, LAAtom.holds, IdxTerm.succ, IdxTerm.eval]
          rw [b.eval_updateIdx_of_not_mem ρ hFreshB val]
          simp only [LAEnv.updateIdx, ↓reduceIte]
          exact hval
        · exact (χ.holds_updateIdx_of_not_mem ρ (hFreshΓ χ hrest) val).mpr (hΓ χ hrest)
      rcases List.mem_singleton.mp hψ with rfl
      exact hhold
  | mzeroRows _ _ | mzeroCols _ _ | midRows _ | midCols _ | maddRows _ _ | maddCols _ _
  | mnegRows _ | mnegCols _ | msmulRows _ _ | msmulCols _ _ | mmulRows _ _ | mmulCols _ _
  | mtransRows _ | mtransCols _ | mhcatRows _ _ | mhcatCols _ _ | mvcatRows _ _ | mvcatCols _ _
  | msubRows _ _ _ _ _ | msubCols _ _ _ _ _ | mlambdaRows _ _ _ _ _ | mlambdaCols _ _ _ _ _ =>
      intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | mmulEntry A B i j kVar hkA hkB hki hkj =>
      intro ρ h
      have hi : i.eval ρ < (A.eval ρ).rows := h _ List.mem_cons_self
      have hj : j.eval ρ < (B.eval ρ).cols := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [LAAtom.holds, ScalarTerm.eval, MatTerm.eval, DynMat.mul, IdxTerm.eval]
      rw [DynMat.ofFn_entry_lt _ hi hj]
      exact rangeSum_congr fun val _ => by
        rw [A.eval_updateIdx_of_not_mem ρ hkA val, B.eval_updateIdx_of_not_mem ρ hkB val,
          i.eval_updateIdx_of_not_mem ρ hki val, j.eval_updateIdx_of_not_mem ρ hkj val]
        simp [LAEnv.updateIdx]
  | mext A B iVar jVar hij hFΓi hFΓj hFAi hFAj hFBi hFBj _ _ _ ihr ihc ihe =>
      intro ρ hΓ
      obtain ⟨ψr, hψr, hr⟩ := ihr ρ hΓ; rcases List.mem_singleton.mp hψr with rfl
      obtain ⟨ψc, hψc, hc⟩ := ihc ρ hΓ; rcases List.mem_singleton.mp hψc with rfl
      refine ⟨_, List.mem_cons_self, DynMat.ext_in_bounds hr hc fun i hi j hj => ?_⟩
      let ρ' := (ρ.updateIdx iVar i).updateIdx jVar j
      obtain ⟨ψe, hψe, he⟩ := ihe ρ' fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hrest1
        · dsimp only [LAAtom.ilt, LAAtom.holds, IdxTerm.succ, IdxTerm.eval, ρ']
          rw [A.eval_updateIdx_of_not_mem _ hFAj j, A.eval_updateIdx_of_not_mem _ hFAi i]
          simp only [LAEnv.updateIdx, hij, ↓reduceIte]; exact hi
        · rcases List.mem_cons.mp hrest1 with rfl | hrest2
          · dsimp only [LAAtom.ilt, LAAtom.holds, IdxTerm.succ, IdxTerm.eval, ρ']
            rw [A.eval_updateIdx_of_not_mem _ hFAj j, A.eval_updateIdx_of_not_mem _ hFAi i]
            simp only [LAEnv.updateIdx, ↓reduceIte]; exact hj
          · exact ((χ.holds_updateIdx_of_not_mem _ (hFΓj χ hrest2) j).mpr
              ((χ.holds_updateIdx_of_not_mem ρ (hFΓi χ hrest2) i).mpr (hΓ χ hrest2)))
      rcases List.mem_singleton.mp hψe with rfl
      dsimp only [LAAtom.holds, ScalarTerm.eval, IdxTerm.eval, ρ'] at he
      rw [A.eval_updateIdx_of_not_mem _ hFAj j, A.eval_updateIdx_of_not_mem _ hFAi i,
        B.eval_updateIdx_of_not_mem _ hFBj j, B.eval_updateIdx_of_not_mem _ hFBi i] at he
      simp only [LAEnv.updateIdx, hij, ↓reduceIte] at he
      exact he
  | maddComm A B =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        DynMat.add_comm (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | maddAssoc A B C =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        DynMat.add_assoc (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | maddZero A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.add_zero _⟩
  | maddNeg A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.add_neg _⟩
  | mnegEqSmul A =>
      intro ρ _
      exact ⟨_, List.mem_cons_self, by
        dsimp only [LAAtom.holds, MatTerm.eval, ScalarTerm.eval]
        rw [Int.cast_neg, Int.cast_one]
        exact DynMat.neg_eq_smul _⟩
  | msmulOne A =>
      intro ρ _
      exact ⟨_, List.mem_cons_self, by
        dsimp only [LAAtom.holds, MatTerm.eval, ScalarTerm.eval]
        rw [Int.cast_one]
        exact DynMat.smul_one _⟩
  | msmulZero A =>
      intro ρ _
      exact ⟨_, List.mem_cons_self, by
        dsimp only [LAAtom.holds, MatTerm.eval, ScalarTerm.eval]
        rw [Int.cast_zero]
        exact DynMat.smul_zero _⟩
  | msmulMul s t A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.smul_mul _ _ _⟩
  | maddSmul s t A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.add_smul _ _ _⟩
  | msmulAdd s A B => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.smul_add _ _ _⟩
  | mmulAssoc A B C =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.mul_assoc (h _ List.mem_cons_self)⟩
  | mmulIdL A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.id_mul _⟩
  | mmulIdR A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.mul_id _⟩
  | mmulZeroL r m A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.zero_mul _ _ _⟩
  | mmulZeroR A m c => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.mul_zero _ _ _⟩
  | mmulAddL A B C =>
      intro ρ h
      exact ⟨_, List.mem_cons_self, DynMat.mul_add (h _ List.mem_cons_self)
        (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | mmulAddR A B C =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        DynMat.add_mul (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | mmulSmulL s A B => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.smul_mul_left _ _ _⟩
  | mmulSmulR s A B =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.smul_mul_right _ (h _ List.mem_cons_self)⟩
  | mtransTrans A => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.trans_trans _⟩
  | mtransMul A B =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.trans_mul (h _ List.mem_cons_self)⟩
  | mhcatSub A k =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.hcat_sub _ _ (h _ List.mem_cons_self)⟩
  | mvcatSub A k =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.vcat_sub _ _ (h _ List.mem_cons_self)⟩
  | mmulHcat A B C =>
      intro ρ h
      exact ⟨_, List.mem_cons_self,
        DynMat.mul_hcat (h _ List.mem_cons_self) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  | mvcatMul A B C =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.vcat_mul (h _ List.mem_cons_self)⟩
  | mhcatMulVcat A B C D =>
      intro ρ h
      exact ⟨_, List.mem_cons_self, DynMat.hcat_mul_vcat (h _ List.mem_cons_self)
        (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  | mpowCongr _ A₁ A₂ k₁ k₂ =>
      intro ρ h
      have h1 : A₁.eval ρ = A₂.eval ρ := h _ List.mem_cons_self
      have h2 : k₁.eval ρ = k₂.eval ρ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨_, List.mem_cons_self, by simp only [LAAtom.holds, MatTerm.eval, h1, h2]⟩
  | mpowRows _ A k => intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.pow_rows _ _⟩
  | mpowCols _ A k =>
      intro ρ h; exact ⟨_, List.mem_cons_self, DynMat.pow_cols (h _ List.mem_cons_self) _⟩
  | mpowZero _ A => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | mpowSucc _ A k => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | miterProdRows _ kVar b d body =>
      intro ρ _; exact ⟨_, List.mem_cons_self, DynMat.iterProd_rows _ _ _⟩
  | miterProdZero _ kVar d body => intro ρ _; exact ⟨_, List.mem_cons_self, rfl⟩
  | miterProdSucc _ kVar b d body hcf =>
      intro ρ _
      refine ⟨_, List.mem_cons_self, ?_⟩
      dsimp only [LAAtom.holds, MatTerm.eval, IdxTerm.eval, DynMat.iterProd]
      rw [(eval_substIdx_aux (R := R) kVar b).2.2 body ρ hcf]

/-- **Unconditional Soundness of Soltys–Cook `LA` (`laProof_sound`, choice-free):**
Every `LAOnlyProof S` is valid over every commutative ring `[CommRing R]`. -/
theorem laProof_sound {R : Type} [CommRing R] {S : LASequent} (π : LAOnlyProof S)
    (ρ : LAEnv R) : S.holds ρ :=
  laProof_sound_general π ρ

/-- **Unconditional Soundness of Soltys–Cook `LAP` (`lapProof_sound`, choice-free):**
Every `LAPProof S` is valid over every commutative ring `[CommRing R]`. -/
theorem lapProof_sound {R : Type} [CommRing R] {S : LASequent} (π : LAPProof S)
    (ρ : LAEnv R) : S.holds ρ :=
  laProof_sound_general π ρ

/-! ## Section 4: Soltys–Cook Core Hard Matrix Identities (`HMatrixId`) & Mutual Reductions -/

/-- Convenience combinator: weaken a single-succedent proof into larger antecedents `Γ`. -/
def LAProof.weakAnts {frag : LAFragment} {Γ₁ Γ₂ : List LAAtom} {φ : LAAtom}
    (h : ∀ x ∈ Γ₁, x ∈ Γ₂) (d : LAProof frag ⟨Γ₁, [φ]⟩) : LAProof frag ⟨Γ₂, [φ]⟩ :=
  .struct h (fun _ hx => hx) d

/-- Convenience combinator: derive an assumption `φ ∈ Γ`. -/
def LAProof.hyp {frag : LAFragment} {Γ : List LAAtom} (φ : LAAtom) (h : φ ∈ Γ) :
    LAProof frag ⟨Γ, [φ]⟩ :=
  .struct (fun _ hx => by rcases List.mem_singleton.mp hx with rfl; exact h)
    (fun _ hx => hx) (.ax φ)

/-- Convenience combinator: apply a 1-premise rule `⟨[φ], [ψ]⟩` to a derivation of `φ`. -/
def LAProof.mp1 {frag : LAFragment} {Γ : List LAAtom} {φ ψ : LAAtom}
    (dRule : LAProof frag ⟨[φ], [ψ]⟩) (dφ : LAProof frag ⟨Γ, [φ]⟩) :
    LAProof frag ⟨Γ, [ψ]⟩ :=
  .cut φ (.struct (fun _ h => h) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) dφ)
    (.struct (fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
      (fun _ h => h) dRule)

/-- Convenience combinator: apply a 2-premise rule `⟨[φ₁, φ₂], [ψ]⟩` to derivations of `φ₁`, `φ₂`. -/
def LAProof.mp2 {frag : LAFragment} {Γ : List LAAtom} {φ₁ φ₂ ψ : LAAtom}
    (dRule : LAProof frag ⟨[φ₁, φ₂], [ψ]⟩)
    (d₁ : LAProof frag ⟨Γ, [φ₁]⟩) (d₂ : LAProof frag ⟨Γ, [φ₂]⟩) :
    LAProof frag ⟨Γ, [ψ]⟩ :=
  let d1' : LAProof frag ⟨φ₁ :: Γ, [ψ]⟩ :=
    .cut φ₂
      (.struct (fun _ h => List.mem_cons_of_mem _ h)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) d₂)
      (.struct (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_singleton.mp h2 with rfl; exact List.mem_cons_self)
        (fun _ h => h) dRule)
  .cut φ₁
    (.struct (fun _ h => h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) d₁) d1'

/-- Size bound for `LAProof.mp1`: `proofSize ≤ dRule + dφ + 3`. -/
theorem LAProof.mp1_proofSize {frag : LAFragment} {Γ : List LAAtom} {φ ψ : LAAtom}
    (dRule : LAProof frag ⟨[φ], [ψ]⟩) (dφ : LAProof frag ⟨Γ, [φ]⟩) :
    (LAProof.mp1 dRule dφ).proofSize = dφ.proofSize + dRule.proofSize + 3 := by
  dsimp only [LAProof.mp1, LAProof.proofSize]; omega

/-- Size bound for `LAProof.mp2`: `proofSize = d₁ + d₂ + dRule + 5`. -/
theorem LAProof.mp2_proofSize {frag : LAFragment} {Γ : List LAAtom} {φ₁ φ₂ ψ : LAAtom}
    (dRule : LAProof frag ⟨[φ₁, φ₂], [ψ]⟩)
    (d₁ : LAProof frag ⟨Γ, [φ₁]⟩) (d₂ : LAProof frag ⟨Γ, [φ₂]⟩) :
    (LAProof.mp2 dRule d₁ d₂).proofSize = d₁.proofSize + d₂.proofSize + dRule.proofSize + 5 := by
  dsimp only [LAProof.mp2, LAProof.proofSize]; omega

/-- Chained matrix transitivity in context `Γ`. -/
def LAProof.mTrans {frag : LAFragment} {Γ : List LAAtom} {A B C : MatTerm}
    (d₁ : LAProof frag ⟨Γ, [.meq A B]⟩) (d₂ : LAProof frag ⟨Γ, [.meq B C]⟩) :
    LAProof frag ⟨Γ, [.meq A C]⟩ :=
  LAProof.mp2 (.meqTrans A B C) d₁ d₂

/-- Matrix symmetry in context `Γ`. -/
def LAProof.mSymm {frag : LAFragment} {Γ : List LAAtom} {A B : MatTerm}
    (d : LAProof frag ⟨Γ, [.meq A B]⟩) : LAProof frag ⟨Γ, [.meq B A]⟩ :=
  LAProof.mp1 (.meqSymm A B) d

/-- Index transitivity in context `Γ`. -/
def LAProof.iTrans {frag : LAFragment} {Γ : List LAAtom} {a b c : IdxTerm}
    (d₁ : LAProof frag ⟨Γ, [.ieq a b]⟩) (d₂ : LAProof frag ⟨Γ, [.ieq b c]⟩) :
    LAProof frag ⟨Γ, [.ieq a c]⟩ :=
  LAProof.mp2 (.ieqTrans a b c) d₁ d₂

/-- Index symmetry in context `Γ`. -/
def LAProof.iSymm {frag : LAFragment} {Γ : List LAAtom} {a b : IdxTerm}
    (d : LAProof frag ⟨Γ, [.ieq a b]⟩) : LAProof frag ⟨Γ, [.ieq b a]⟩ :=
  LAProof.mp1 (.ieqSymm a b) d

/-- Scalar transitivity in context `Γ`. -/
def LAProof.sTrans {frag : LAFragment} {Γ : List LAAtom} {a b c : ScalarTerm}
    (d₁ : LAProof frag ⟨Γ, [.seq a b]⟩) (d₂ : LAProof frag ⟨Γ, [.seq b c]⟩) :
    LAProof frag ⟨Γ, [.seq a c]⟩ :=
  LAProof.mp2 (.seqTrans a b c) d₁ d₂

/-- Scalar symmetry in context `Γ`. -/
def LAProof.sSymm {frag : LAFragment} {Γ : List LAAtom} {a b : ScalarTerm}
    (d : LAProof frag ⟨Γ, [.seq a b]⟩) : LAProof frag ⟨Γ, [.seq b a]⟩ :=
  LAProof.mp1 (.seqSymm a b) d

/-- Derive `Γ ⊢ A = A` cleanly via weakening. -/
def LAProof.mRefl {frag : LAFragment} (Γ : List LAAtom) (A : MatTerm) :
    LAProof frag ⟨Γ, [.meq A A]⟩ :=
  LAProof.weakAnts (fun _ h => by cases h) (.meqRefl A)

/-- Derive `Γ ⊢ s = s` cleanly via weakening. -/
def LAProof.sRefl {frag : LAFragment} (Γ : List LAAtom) (s : ScalarTerm) :
    LAProof frag ⟨Γ, [.seq s s]⟩ :=
  LAProof.weakAnts (fun _ h => by cases h) (.seqRefl s)

/-- Derive `Γ ⊢ a = a` cleanly via weakening. -/
def LAProof.iRefl {frag : LAFragment} (Γ : List LAAtom) (a : IdxTerm) :
    LAProof frag ⟨Γ, [.ieq a a]⟩ :=
  LAProof.weakAnts (fun _ h => by cases h) (.ieqRefl a)

/-- Derive `Γ ⊢ m * A = n * A` or `A * B = C * D` via congruence. -/
def LAProof.mCongrMul {frag : LAFragment} {Γ : List LAAtom} {A₁ A₂ B₁ B₂ : MatTerm}
    (dA : LAProof frag ⟨Γ, [.meq A₁ A₂]⟩) (dB : LAProof frag ⟨Γ, [.meq B₁ B₂]⟩) :
    LAProof frag ⟨Γ, [.meq (.mmul A₁ B₁) (.mmul A₂ B₂)]⟩ :=
  LAProof.mp2 (.meqCongrMul A₁ A₂ B₁ B₂) dA dB

/-- Derive `Γ ⊢ s₁ • A₁ = s₂ • A₂` via congruence. -/
def LAProof.mCongrSmul {frag : LAFragment} {Γ : List LAAtom} {s₁ s₂ : ScalarTerm}
    {A₁ A₂ : MatTerm}
    (ds : LAProof frag ⟨Γ, [.seq s₁ s₂]⟩) (dA : LAProof frag ⟨Γ, [.meq A₁ A₂]⟩) :
    LAProof frag ⟨Γ, [.meq (.msmul s₁ A₁) (.msmul s₂ A₂)]⟩ :=
  LAProof.mp2 (.meqCongrSmul s₁ s₂ A₁ A₂) ds dA

/-- Derive `Γ ⊢ A₁ + B₁ = A₂ + B₂` via congruence. -/
def LAProof.mCongrAdd {frag : LAFragment} {Γ : List LAAtom} {A₁ A₂ B₁ B₂ : MatTerm}
    (dA : LAProof frag ⟨Γ, [.meq A₁ A₂]⟩) (dB : LAProof frag ⟨Γ, [.meq B₁ B₂]⟩) :
    LAProof frag ⟨Γ, [.meq (.madd A₁ B₁) (.madd A₂ B₂)]⟩ :=
  LAProof.mp2 (.meqCongrAdd A₁ A₂ B₁ B₂) dA dB

/-- Enumeration of Soltys–Cook's four core hard matrix identities (`HM1`–`HM4`). -/
inductive HMatrixId where
  | hm1_ab_ba           -- `AB = I → BA = I`
  | hm2_det_mul         -- `det(AB) = det(A) · det(B)`
  | hm3_cayley_hamilton -- `χ_A(A) = 0`
  | hm4_adjugate        -- `A · adj(A) = det(A) · I = adj(A) · A`
  deriving DecidableEq, Repr

/-- Standard dimension hypotheses asserting that `A` is an `n × n` square matrix. -/
def sqHyps (A : MatTerm) (n : IdxTerm) : List LAAtom :=
  [.ieq (.irows A) n, .ieq (.icols A) n]

/-- **Soltys–Cook `HM1` Sequent (`AB = I → BA = I`):**
`rows A = n, cols A = n, rows B = n, cols B = n, A * B = I_n ⊢ B * A = I_n`. -/
def hm1Sequent (A B : MatTerm) (n : IdxTerm) : LASequent :=
  ⟨sqHyps A n ++ sqHyps B n ++ [.meq (.mmul A B) (.mid n)],
   [.meq (.mmul B A) (.mid n)]⟩

/-- **Soltys–Cook `HM2` Sequent (`det(AB) = det(A) · det(B)`):**
Parameterized by any candidate determinant scalar operator `detOp : MatTerm → ScalarTerm`. -/
def hm2Sequent (detOp : MatTerm → ScalarTerm) (A B : MatTerm) (n : IdxTerm) : LASequent :=
  ⟨sqHyps A n ++ sqHyps B n,
   [.seq (detOp (.mmul A B)) (.smul (detOp A) (detOp B))]⟩

/-- Finite matrix sum `∑_{i < k} f i` built syntactically by right-nested `madd` (with `mzero n n`
at `0`). -/
def matListSum (n : IdxTerm) : List MatTerm → MatTerm
  | [] => .mzero n n
  | M :: Ms => .madd M (matListSum n Ms)

/-- Sign constant `(-1)^k` as an `Int` (`1` if even, `-1` if odd). -/
def signInt (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Square of `signInt k` is `1`. -/
theorem signInt_mul_self (k : Nat) : signInt k * signInt k = 1 := by
  dsimp only [signInt]
  by_cases h : k % 2 = 0 <;> simp [h]

/-- Stepping `signInt` multiplies by `-1`. -/
theorem signInt_mul_neg_one (k : Nat) : signInt k * (-1) = signInt (k + 1) := by
  dsimp only [signInt]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

/-- Product of consecutive `signInt` values is `-1`. -/
theorem signInt_mul_succ (k : Nat) : signInt k * signInt (k + 1) = -1 := by
  rw [← signInt_mul_neg_one, ← Int.mul_assoc, signInt_mul_self, Int.one_mul]

/-- Prefix matrix polynomial `∑_{j=0}^{r} c (d - j) • A^j` (with `j = r` down to `0`). -/
abbrev matPolyPrefix (A : MatTerm) (c : Nat → ScalarTerm) (d : Nat) : Nat → MatTerm
  | 0 => .msmul (c d) (.mpow A (.iconst 0))
  | r + 1 => .madd (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 1))))
      (matPolyPrefix A c d r)

/-- Degree-`n` characteristic matrix polynomial evaluation `∑_{j=0}^{n} c (n - j) • A^j` in `LAP`. -/
def charPolyEval (A : MatTerm) (c : Nat → ScalarTerm) (n : Nat) : MatTerm :=
  matPolyPrefix A c n n

/-- Determinant scalar expression `(-1)^n · c_n` extracted from characteristic polynomial
coefficients `c`. -/
def detFromCoeffs (c : Nat → ScalarTerm) (n : Nat) : ScalarTerm :=
  .smul (.sconst (signInt n)) (c n)

/-- Polynomial adjugate expression `(-1)^d • ∑_{j=0}^{d} c (d - j) • A^j` for dimension
`n = d + 1` (`(-1)^{n-1} · (χ_A(x) - χ_A(0)) / x` evaluated at `A`). -/
def adjFromCoeffs (A : MatTerm) (c : Nat → ScalarTerm) (d : Nat) : MatTerm :=
  .msmul (.sconst (signInt d)) (matPolyPrefix A c d d)

/-- **Soltys–Cook `HM3` Sequent (Cayley–Hamilton `χ_A(A) = 0` for degree `d`):** -/
def hm3Sequent (A : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat) : LASequent :=
  ⟨sqHyps A n, [.meq (charPolyEval A c d) (.mzero n n)]⟩

/-- **Soltys–Cook `HM4` Sequent (Left Adjugate Identity `A · adj(A) = det(A) · I_n`):** -/
def hm4LeftSequent (A adjA : MatTerm) (dA : ScalarTerm) (n : IdxTerm) : LASequent :=
  ⟨sqHyps A n, [.meq (.mmul A adjA) (.msmul dA (.mid n))]⟩

/-- Right adjugate identity sequent `adj(A) · A = det(A) · I_n`. -/
def hm4RightSequent (A adjA : MatTerm) (dA : ScalarTerm) (n : IdxTerm) : LASequent :=
  ⟨sqHyps A n, [.meq (.mmul adjA A) (.msmul dA (.mid n))]⟩

/-- Convenience combinator: apply a 3-premise rule `⟨[φ₁, φ₂, φ₃], [ψ]⟩`. -/
def LAProof.mp3 {frag : LAFragment} {Γ : List LAAtom} {φ₁ φ₂ φ₃ ψ : LAAtom}
    (dRule : LAProof frag ⟨[φ₁, φ₂, φ₃], [ψ]⟩)
    (d₁ : LAProof frag ⟨Γ, [φ₁]⟩) (d₂ : LAProof frag ⟨Γ, [φ₂]⟩)
    (d₃ : LAProof frag ⟨Γ, [φ₃]⟩) : LAProof frag ⟨Γ, [ψ]⟩ :=
  let s3 : LAProof frag ⟨φ₂ :: φ₁ :: Γ, [ψ]⟩ :=
    .cut φ₃
      (.struct (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) d₃)
      (.struct (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_singleton.mp h3 with rfl; exact List.mem_cons_self)
        (fun _ h => h) dRule)
  let s2 : LAProof frag ⟨φ₁ :: Γ, [ψ]⟩ :=
    .cut φ₂
      (.struct (fun _ h => List.mem_cons_of_mem _ h)
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) d₂) s3
  .cut φ₁
    (.struct (fun _ h => h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) d₁) s2

/-- Exact `proofSize` formula for `LAProof.mp3`. -/
theorem LAProof.mp3_proofSize {frag : LAFragment} {Γ : List LAAtom} {φ₁ φ₂ φ₃ ψ : LAAtom}
    (dRule : LAProof frag ⟨[φ₁, φ₂, φ₃], [ψ]⟩)
    (d₁ : LAProof frag ⟨Γ, [φ₁]⟩) (d₂ : LAProof frag ⟨Γ, [φ₂]⟩)
    (d₃ : LAProof frag ⟨Γ, [φ₃]⟩) :
    (LAProof.mp3 dRule d₁ d₂ d₃).proofSize =
      d₁.proofSize + d₂.proofSize + d₃.proofSize + dRule.proofSize + 7 := by
  dsimp only [LAProof.mp3, LAProof.proofSize]; omega

/-- Transport an `LAProof` along a propositional equality of sequents. -/
def LAProof.castSeq {frag : LAFragment} {S₁ S₂ : LASequent}
    (h : S₁ = S₂) (d : LAProof frag S₁) : LAProof frag S₂ :=
  h ▸ d

/-- `LAProof.castSeq` preserves `proofSize` identically. -/
theorem LAProof.castSeq_proofSize {frag : LAFragment} {S₁ S₂ : LASequent}
    (h : S₁ = S₂) (d : LAProof frag S₁) :
    (LAProof.castSeq h d).proofSize = d.proofSize := by
  cases h; rfl

/-- Exact `proofSize` of `LAProof.weakAnts`. -/
theorem LAProof.weakAnts_proofSize {frag : LAFragment} {Γ₁ Γ₂ : List LAAtom} {φ : LAAtom}
    (h : ∀ x ∈ Γ₁, x ∈ Γ₂) (d : LAProof frag ⟨Γ₁, [φ]⟩) :
    (LAProof.weakAnts h d).proofSize = d.proofSize + 1 := rfl

/-- Exact `proofSize` of `LAProof.hyp`. -/
theorem LAProof.hyp_proofSize {frag : LAFragment} {Γ : List LAAtom} (φ : LAAtom) (h : φ ∈ Γ) :
    (LAProof.hyp (frag := frag) φ h).proofSize = 2 := rfl

/-- Exact `proofSize` of `LAProof.mTrans`. -/
theorem LAProof.mTrans_proofSize {frag : LAFragment} {Γ : List LAAtom} {A B C : MatTerm}
    (d₁ : LAProof frag ⟨Γ, [.meq A B]⟩) (d₂ : LAProof frag ⟨Γ, [.meq B C]⟩) :
    (LAProof.mTrans d₁ d₂).proofSize = d₁.proofSize + d₂.proofSize + 6 := by
  rw [LAProof.mTrans, LAProof.mp2_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.mSymm`. -/
theorem LAProof.mSymm_proofSize {frag : LAFragment} {Γ : List LAAtom} {A B : MatTerm}
    (d : LAProof frag ⟨Γ, [.meq A B]⟩) :
    (LAProof.mSymm d).proofSize = d.proofSize + 4 := by
  rw [LAProof.mSymm, LAProof.mp1_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.iTrans`. -/
theorem LAProof.iTrans_proofSize {frag : LAFragment} {Γ : List LAAtom} {a b c : IdxTerm}
    (d₁ : LAProof frag ⟨Γ, [.ieq a b]⟩) (d₂ : LAProof frag ⟨Γ, [.ieq b c]⟩) :
    (LAProof.iTrans d₁ d₂).proofSize = d₁.proofSize + d₂.proofSize + 6 := by
  rw [LAProof.iTrans, LAProof.mp2_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.iSymm`. -/
theorem LAProof.iSymm_proofSize {frag : LAFragment} {Γ : List LAAtom} {a b : IdxTerm}
    (d : LAProof frag ⟨Γ, [.ieq a b]⟩) :
    (LAProof.iSymm d).proofSize = d.proofSize + 4 := by
  rw [LAProof.iSymm, LAProof.mp1_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.sTrans`. -/
theorem LAProof.sTrans_proofSize {frag : LAFragment} {Γ : List LAAtom} {a b c : ScalarTerm}
    (d₁ : LAProof frag ⟨Γ, [.seq a b]⟩) (d₂ : LAProof frag ⟨Γ, [.seq b c]⟩) :
    (LAProof.sTrans d₁ d₂).proofSize = d₁.proofSize + d₂.proofSize + 6 := by
  rw [LAProof.sTrans, LAProof.mp2_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.sSymm`. -/
theorem LAProof.sSymm_proofSize {frag : LAFragment} {Γ : List LAAtom} {a b : ScalarTerm}
    (d : LAProof frag ⟨Γ, [.seq a b]⟩) :
    (LAProof.sSymm d).proofSize = d.proofSize + 4 := by
  rw [LAProof.sSymm, LAProof.mp1_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.mRefl`. -/
theorem LAProof.mRefl_proofSize {frag : LAFragment} (Γ : List LAAtom) (A : MatTerm) :
    (LAProof.mRefl (frag := frag) Γ A).proofSize = 2 := rfl

/-- Exact `proofSize` of `LAProof.sRefl`. -/
theorem LAProof.sRefl_proofSize {frag : LAFragment} (Γ : List LAAtom) (s : ScalarTerm) :
    (LAProof.sRefl (frag := frag) Γ s).proofSize = 2 := rfl

/-- Exact `proofSize` of `LAProof.iRefl`. -/
theorem LAProof.iRefl_proofSize {frag : LAFragment} (Γ : List LAAtom) (a : IdxTerm) :
    (LAProof.iRefl (frag := frag) Γ a).proofSize = 2 := rfl

/-- Exact `proofSize` of `LAProof.mCongrMul`. -/
theorem LAProof.mCongrMul_proofSize {frag : LAFragment} {Γ : List LAAtom} {A₁ A₂ B₁ B₂ : MatTerm}
    (dA : LAProof frag ⟨Γ, [.meq A₁ A₂]⟩) (dB : LAProof frag ⟨Γ, [.meq B₁ B₂]⟩) :
    (LAProof.mCongrMul dA dB).proofSize = dA.proofSize + dB.proofSize + 6 := by
  rw [LAProof.mCongrMul, LAProof.mp2_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.mCongrSmul`. -/
theorem LAProof.mCongrSmul_proofSize {frag : LAFragment} {Γ : List LAAtom} {s₁ s₂ : ScalarTerm}
    {A₁ A₂ : MatTerm}
    (ds : LAProof frag ⟨Γ, [.seq s₁ s₂]⟩) (dA : LAProof frag ⟨Γ, [.meq A₁ A₂]⟩) :
    (LAProof.mCongrSmul ds dA).proofSize = ds.proofSize + dA.proofSize + 6 := by
  rw [LAProof.mCongrSmul, LAProof.mp2_proofSize]; rfl

/-- Exact `proofSize` of `LAProof.mCongrAdd`. -/
theorem LAProof.mCongrAdd_proofSize {frag : LAFragment} {Γ : List LAAtom} {A₁ A₂ B₁ B₂ : MatTerm}
    (dA : LAProof frag ⟨Γ, [.meq A₁ A₂]⟩) (dB : LAProof frag ⟨Γ, [.meq B₁ B₂]⟩) :
    (LAProof.mCongrAdd dA dB).proofSize = dA.proofSize + dB.proofSize + 6 := by
  rw [LAProof.mCongrAdd, LAProof.mp2_proofSize]; rfl

/-- Congruence combinator for matrix negation. -/
def LAProof.mCongrNeg {frag : LAFragment} {Γ : List LAAtom} {A B : MatTerm}
    (d : LAProof frag ⟨Γ, [.meq A B]⟩) : LAProof frag ⟨Γ, [.meq (.mneg A) (.mneg B)]⟩ :=
  LAProof.mp1 (.meqCongrNeg A B) d

/-- Semantic `HM1` holds over every commutative ring `[CommRing R]` (via Mathlib `Matrix.det` and
`Matrix.adjugate`). -/
theorem hm1_semantic_commRing {R : Type} [CommRing R] {n : Nat}
    (A B : Matrix (Fin n) (Fin n) R) (h : A * B = 1) : B * A = 1 :=
  mul_eq_one_comm.mp h

/-- Semantic `HM1` concretely over `ZMod 2`. -/
theorem hm1_semantic_zmod2 {n : Nat}
    (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (h : A * B = 1) : B * A = 1 :=
  hm1_semantic_commRing A B h

/-- **Soltys–Cook Division-Free Reduction `HM2 + HM4 ⊢_{LA} HM1` inside Pure `LA` (`O(1)` size!):**
Over EVERY commutative ring `[CommRing R]` with zero division, pure `LA` (`LAOnlyProof`) derives
`B * A = I_n` from:
- squareness of `A, B, adjA` (`n × n`),
- `A * B = I_n`,
- `dA * dB = 1` (from `HM2`: `det(A) · det(B) = det(A · B) = det(I_n) = 1`), and
- `adjA * A = dA • I_n` (`HM4`). -/
def la_hm2_hm4_imp_hm1 (A B adjA : MatTerm) (dA dB : ScalarTerm) (n : IdxTerm) :
    LAOnlyProof ⟨sqHyps A n ++ sqHyps B n ++ sqHyps adjA n ++
      [.meq (.mmul A B) (.mid n),
       .seq (.smul dA dB) (.sconst 1),
       .meq (.mmul adjA A) (.msmul dA (.mid n))],
      [.meq (.mmul B A) (.mid n)]⟩ :=
  let Γ := sqHyps A n ++ sqHyps B n ++ sqHyps adjA n ++
      [.meq (.mmul A B) (.mid n),
       .seq (.smul dA dB) (.sconst 1),
       .meq (.mmul adjA A) (.msmul dA (.mid n))]
  let hAr : LAOnlyProof ⟨Γ, [.ieq (.irows A) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
  let hBr : LAOnlyProof ⟨Γ, [.ieq (.irows B) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  let hadjC : LAOnlyProof ⟨Γ, [.ieq (.icols adjA) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hAB : LAOnlyProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩ :=
    .hyp _ (List.mem_append_right _ List.mem_cons_self)
  let hdAdB : LAOnlyProof ⟨Γ, [.seq (.smul dA dB) (.sconst 1)]⟩ :=
    .hyp _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hadjA : LAOnlyProof ⟨Γ, [.meq (.mmul adjA A) (.msmul dA (.mid n))]⟩ :=
    .hyp _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let h_adjC_Ar : LAOnlyProof ⟨Γ, [.ieq (.icols adjA) (.irows A)]⟩ :=
    LAProof.iTrans hadjC (LAProof.iSymm hAr)
  let h_dBdA : LAOnlyProof ⟨Γ, [.seq (.smul dB dA) (.sconst 1)]⟩ :=
    LAProof.sTrans (LAProof.weakAnts (fun _ h => by cases h) (.smulComm dB dA)) hdAdB
  let s1 : LAOnlyProof _ := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdR adjA))
  let s2 : LAOnlyProof _ := LAProof.mCongrMul (LAProof.mRefl Γ adjA) (LAProof.mp1 (.meqCongrId _ _) hadjC)
  let s3 : LAOnlyProof _ := LAProof.mCongrMul (LAProof.mRefl Γ adjA) (LAProof.mSymm hAB)
  let s4 : LAOnlyProof _ := LAProof.mSymm (LAProof.mp1 (.mmulAssoc adjA A B) h_adjC_Ar)
  let s5 : LAOnlyProof _ := LAProof.mCongrMul hadjA (LAProof.mRefl Γ B)
  let s6 : LAOnlyProof _ := LAProof.weakAnts (fun _ h => by cases h) (.mmulSmulL dA (.mid n) B)
  let s7 : LAOnlyProof _ := LAProof.mCongrSmul (LAProof.sRefl Γ dA)
    (LAProof.mTrans
      (LAProof.mCongrMul (LAProof.mp1 (.meqCongrId _ _) (LAProof.iSymm hBr)) (LAProof.mRefl Γ B))
      (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdL B)))
  let h_adj_eq_dAB : LAOnlyProof ⟨Γ, [.meq adjA (.msmul dA B)]⟩ :=
    LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3
      (LAProof.mTrans s4 (LAProof.mTrans s5 (LAProof.mTrans s6 s7)))))
  let h_dAB_eq_adj : LAOnlyProof ⟨Γ, [.meq (.msmul dA B) adjA]⟩ := LAProof.mSymm h_adj_eq_dAB
  let t1 : LAOnlyProof _ := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.msmulOne (.mmul B A)))
  let t2 : LAOnlyProof _ := LAProof.mCongrSmul (LAProof.sSymm h_dBdA) (LAProof.mRefl Γ (.mmul B A))
  let t3 : LAOnlyProof _ := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.msmulMul dB dA (.mmul B A)))
  let t4 : LAOnlyProof _ := LAProof.mCongrSmul (LAProof.sRefl Γ dB)
    (LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.mmulSmulL dA B A)))
  let t5 : LAOnlyProof _ := LAProof.mCongrSmul (LAProof.sRefl Γ dB)
    (LAProof.mCongrMul h_dAB_eq_adj (LAProof.mRefl Γ A))
  let t6 : LAOnlyProof _ := LAProof.mCongrSmul (LAProof.sRefl Γ dB) hadjA
  let t7 : LAOnlyProof _ := LAProof.weakAnts (fun _ h => by cases h) (.msmulMul dB dA (.mid n))
  let t8 : LAOnlyProof _ := LAProof.mCongrSmul h_dBdA (LAProof.mRefl Γ (.mid n))
  let t9 : LAOnlyProof _ := LAProof.weakAnts (fun _ h => by cases h) (.msmulOne (.mid n))
  LAProof.mTrans t1 (LAProof.mTrans t2 (LAProof.mTrans t3 (LAProof.mTrans t4
    (LAProof.mTrans t5 (LAProof.mTrans t6 (LAProof.mTrans t7 (LAProof.mTrans t8 t9)))))))

/-- Constant-size bound (`≤ 350` proof nodes) for `la_hm2_hm4_imp_hm1` inside pure `LA`. -/
theorem la_hm2_hm4_imp_hm1_size (A B adjA : MatTerm) (dA dB : ScalarTerm) (n : IdxTerm) :
    (la_hm2_hm4_imp_hm1 A B adjA dA dB n).proofSize ≤ 350 := by
  dsimp only [la_hm2_hm4_imp_hm1]
  simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.iTrans_proofSize,
    LAProof.iSymm_proofSize, LAProof.sTrans_proofSize, LAProof.sSymm_proofSize,
    LAProof.mCongrMul_proofSize, LAProof.mCongrSmul_proofSize, LAProof.mp1_proofSize,
    LAProof.weakAnts_proofSize, LAProof.hyp_proofSize, LAProof.mRefl_proofSize,
    LAProof.sRefl_proofSize]
  dsimp only [LAProof.proofSize]
  omega

/-- Helper: for square `A` (`rows A = n`, `cols A = n`), `A^k` has dimensions `n × n`. -/
def lap_pow_dims {Γ : List LAAtom} (A : MatTerm) (n k : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    LAPProof ⟨Γ, [.ieq (.irows (.mpow A k)) n]⟩ × LAPProof ⟨Γ, [.ieq (.icols (.mpow A k)) n]⟩ :=
  let hsq := LAProof.iTrans hAr (LAProof.iSymm hAc)
  let hr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mpowRows rfl A k)) hAr
  let hc := LAProof.iTrans (LAProof.mp1 (.mpowCols rfl A k) hsq) hAr
  (hr, hc)

/-- Exact `proofSize` of `(lap_pow_dims A n k hAr hAc).1`. -/
theorem lap_pow_dims_fst_proofSize {Γ : List LAAtom} (A : MatTerm) (n k : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    (lap_pow_dims A n k hAr hAc).1.proofSize = hAr.proofSize + 8 := by
  dsimp only [lap_pow_dims]
  rw [LAProof.iTrans_proofSize, LAProof.weakAnts_proofSize]
  dsimp only [LAProof.proofSize]; omega

/-- Exact `proofSize` of `(lap_pow_dims A n k hAr hAc).2`. -/
theorem lap_pow_dims_snd_proofSize {Γ : List LAAtom} (A : MatTerm) (n k : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    (lap_pow_dims A n k hAr hAc).2.proofSize = 2 * hAr.proofSize + hAc.proofSize + 20 := by
  dsimp only [lap_pow_dims]
  rw [LAProof.iTrans_proofSize, LAProof.mp1_proofSize, LAProof.iTrans_proofSize,
    LAProof.iSymm_proofSize]
  dsimp only [LAProof.proofSize]; omega

/-- Helper: derive `A ^ (.iconst (k + 1)) = A ^ (.iconst k) * A` in `LAP`. -/
def lap_mpow_succ_const (Γ : List LAAtom) (A : MatTerm) (k : Nat) :
    LAPProof ⟨Γ, [.meq (.mpow A (.iconst (k + 1))) (.mmul (.mpow A (.iconst k)) A)]⟩ :=
  let dIdx := LAProof.iSymm (LAProof.weakAnts (fun _ h => by cases h) (.iconstAdd k 1))
  let dCongr := LAProof.mp2 (.mpowCongr rfl A A (.iconst (k + 1)) (.iadd (.iconst k) (.iconst 1)))
    (LAProof.mRefl Γ A) dIdx
  LAProof.mTrans dCongr (LAProof.weakAnts (fun _ h => by cases h) (.mpowSucc rfl A (.iconst k)))

/-- Exact `proofSize` of `lap_mpow_succ_const`. -/
theorem lap_mpow_succ_const_proofSize (Γ : List LAAtom) (A : MatTerm) (k : Nat) :
    (lap_mpow_succ_const Γ A k).proofSize = 22 := by
  dsimp only [lap_mpow_succ_const]
  rw [LAProof.mTrans_proofSize, LAProof.mp2_proofSize, LAProof.iSymm_proofSize,
    LAProof.weakAnts_proofSize, LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize]
  dsimp only [LAProof.proofSize]

/-- Helper: derive `A ^ (.iconst 0) = I_n` when `rows A = n`. -/
def lap_mpow_zero_id {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) :
    LAPProof ⟨Γ, [.meq (.mpow A (.iconst 0)) (.mid n)]⟩ :=
  LAProof.mTrans (LAProof.weakAnts (fun _ h => by cases h) (.mpowZero rfl A))
    (LAProof.mp1 (.meqCongrId _ _) hAr)

/-- Helper: derive `X = -Y` from `X + Y = 0_{n, n}` when `X, Y` have dimensions `n × n`. -/
def la_eq_neg_of_add_eq_zero {frag : LAFragment} {Γ : List LAAtom} {X Y : MatTerm} {n : IdxTerm}
    (hXr : LAProof frag ⟨Γ, [.ieq (.irows X) n]⟩) (hXc : LAProof frag ⟨Γ, [.ieq (.icols X) n]⟩)
    (hYr : LAProof frag ⟨Γ, [.ieq (.irows Y) n]⟩) (hYc : LAProof frag ⟨Γ, [.ieq (.icols Y) n]⟩)
    (hXY : LAProof frag ⟨Γ, [.meq (.madd X Y) (.mzero n n)]⟩) :
    LAProof frag ⟨Γ, [.meq X (.mneg Y)]⟩ :=
  let hXYr := LAProof.iTrans hXr (LAProof.iSymm hYr)
  let hXYc := LAProof.iTrans hXc (LAProof.iSymm hYc)
  let hnYr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mnegRows Y)) hYr
  let hnYc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mnegCols Y)) hYc
  let hzr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mzeroRows n n))
    (LAProof.iSymm hnYr)
  let hzc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mzeroCols n n))
    (LAProof.iSymm hnYc)
  let s1 := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.maddZero X))
  let s2 := LAProof.mCongrAdd (LAProof.mRefl Γ X)
    (LAProof.mTrans (LAProof.mp2 (.meqCongrZero _ _ _ _) hXYr hXYc)
      (LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.maddNeg Y))))
  let s3 := LAProof.mSymm (LAProof.mp2 (.maddAssoc X Y (.mneg Y)) hXYr hXYc)
  let s4 := LAProof.mCongrAdd hXY (LAProof.mRefl Γ (.mneg Y))
  let s5 := LAProof.mp2 (.maddComm (.mzero n n) (.mneg Y)) hzr hzc
  let s6 := LAProof.mTrans
    (LAProof.mCongrAdd (LAProof.mRefl Γ (.mneg Y))
      (LAProof.mp2 (.meqCongrZero _ _ _ _) (LAProof.iSymm hnYr) (LAProof.iSymm hnYc)))
    (LAProof.weakAnts (fun _ h => by cases h) (.maddZero (.mneg Y)))
  LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 (LAProof.mTrans s4 (LAProof.mTrans s5 s6))))

/-- Helper: derive `X + Y = 0_{n, n}` from `X = -Y` when `Y` has dimensions `n × n`. -/
def la_add_eq_zero_of_eq_neg {frag : LAFragment} {Γ : List LAAtom} {X Y : MatTerm} {n : IdxTerm}
    (hYr : LAProof frag ⟨Γ, [.ieq (.irows Y) n]⟩) (hYc : LAProof frag ⟨Γ, [.ieq (.icols Y) n]⟩)
    (hX : LAProof frag ⟨Γ, [.meq X (.mneg Y)]⟩) :
    LAProof frag ⟨Γ, [.meq (.madd X Y) (.mzero n n)]⟩ :=
  let hnYr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mnegRows Y))
    (LAProof.iRefl Γ (.irows Y))
  let hnYc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mnegCols Y))
    (LAProof.iRefl Γ (.icols Y))
  let s1 := LAProof.mCongrAdd hX (LAProof.mRefl Γ Y)
  let s2 := LAProof.mp2 (.maddComm (.mneg Y) Y) hnYr hnYc
  let s3 := LAProof.weakAnts (fun _ h => by cases h) (.maddNeg Y)
  let s4 := LAProof.mp2 (.meqCongrZero _ _ _ _) hYr hYc
  LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 s4))

/-- Helper: derive `-(s • M) = (-s) • M` in `LA`. -/
def la_neg_smul_eq {frag : LAFragment} (Γ : List LAAtom) (s : ScalarTerm) (M : MatTerm) :
    LAProof frag ⟨Γ, [.meq (.mneg (.msmul s M)) (.msmul (.sneg s) M)]⟩ :=
  let s1 := LAProof.weakAnts (fun _ h => by cases h) (.mnegEqSmul (.msmul s M))
  let s2 := LAProof.weakAnts (fun _ h => by cases h) (.msmulMul (.sconst (-1)) s M)
  let s3 := LAProof.mCongrSmul
    (LAProof.sSymm (LAProof.weakAnts (fun _ h => by cases h) (.snegEqMul s)))
    (LAProof.mRefl Γ M)
  LAProof.mTrans s1 (LAProof.mTrans s2 s3)

/-- Helper in `LAP`: `A * A^k = A^k * A` for every `k : Nat`, with linear proof size. -/
def lap_mul_pow_comm_nat {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    (k : Nat) → LAPProof ⟨Γ, [.meq (.mmul A (.mpow A (.iconst k))) (.mmul (.mpow A (.iconst k)) A)]⟩
  | 0 =>
      let d0 := lap_mpow_zero_id A n hAr
      let s1 := LAProof.mCongrMul (LAProof.mRefl Γ A) d0
      let s2 := LAProof.mTrans
        (LAProof.mCongrMul (LAProof.mRefl Γ A) (LAProof.mp1 (.meqCongrId _ _) (LAProof.iSymm hAc)))
        (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdR A))
      let s3 := LAProof.mSymm (LAProof.mTrans
        (LAProof.mCongrMul d0 (LAProof.mRefl Γ A))
        (LAProof.mTrans
          (LAProof.mCongrMul (LAProof.mp1 (.meqCongrId _ _) (LAProof.iSymm hAr)) (LAProof.mRefl Γ A))
          (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdL A))))
      LAProof.mTrans s1 (LAProof.mTrans s2 s3)
  | k + 1 =>
      let ih := lap_mul_pow_comm_nat A n hAr hAc k
      let (hkr, _) := lap_pow_dims A n (.iconst k) hAr hAc
      let hAc_kr := LAProof.iTrans hAc (LAProof.iSymm hkr)
      let dSucc := lap_mpow_succ_const Γ A k
      let s1 := LAProof.mCongrMul (LAProof.mRefl Γ A) dSucc
      let s2 := LAProof.mSymm (LAProof.mp1 (.mmulAssoc A (.mpow A (.iconst k)) A) hAc_kr)
      let s3 := LAProof.mCongrMul ih (LAProof.mRefl Γ A)
      let s4 := LAProof.mCongrMul (LAProof.mSymm dSucc) (LAProof.mRefl Γ A)
      LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 s4))

/-- Linear `proofSize` bound for `lap_mul_pow_comm_nat`. -/
theorem lap_mul_pow_comm_nat_size {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hs : hAr.proofSize ≤ 5 ∧ hAc.proofSize ≤ 5) :
    ∀ k : Nat, (lap_mul_pow_comm_nat A n hAr hAc k).proofSize ≤ 180 * (k + 1)
  | 0 => by
      dsimp only [lap_mul_pow_comm_nat, lap_mpow_zero_id]
      simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrMul_proofSize,
        LAProof.iSymm_proofSize, LAProof.mp1_proofSize, LAProof.weakAnts_proofSize,
        LAProof.mRefl_proofSize]
      dsimp only [LAProof.proofSize]
      omega
  | k + 1 => by
      have ih := lap_mul_pow_comm_nat_size A n hAr hAc hs k
      dsimp only [lap_mul_pow_comm_nat, lap_pow_dims, lap_mpow_succ_const]
      simp only [LAProof.mTrans_proofSize, LAProof.mSymm_proofSize, LAProof.mCongrMul_proofSize,
        LAProof.iTrans_proofSize, LAProof.iSymm_proofSize, LAProof.mp1_proofSize,
        LAProof.mp2_proofSize, LAProof.weakAnts_proofSize, LAProof.mRefl_proofSize]
      dsimp only [LAProof.proofSize]
      omega

/-- Helper: dimensions of `matPolyPrefix A c d r` equal `n × n` when `A` is `n × n`. -/
def lap_matPolyPrefix_dims {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    (r : Nat) →
      LAPProof ⟨Γ, [.ieq (.irows (matPolyPrefix A c d r)) n]⟩ ×
      LAPProof ⟨Γ, [.ieq (.icols (matPolyPrefix A c d r)) n]⟩
  | 0 =>
      let hr0 := (lap_pow_dims A n (.iconst 0) hAr hAc).1
      let hc0 := (lap_pow_dims A n (.iconst 0) hAr hAc).2
      (LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _)) hr0,
       LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _)) hc0)
  | r + 1 =>
      let hrr := (lap_pow_dims A n (.iconst (r + 1)) hAr hAc).1
      let hcr := (lap_pow_dims A n (.iconst (r + 1)) hAr hAc).2
      let hrS := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _)) hrr
      let hcS := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _)) hcr
      (LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.maddRows _ _)) hrS,
       LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.maddCols _ _)) hcS)

/-- Constant `proofSize` bound (`≤ 60`) for `lap_matPolyPrefix_dims`. -/
theorem lap_matPolyPrefix_dims_size {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hs : hAr.proofSize ≤ 5 ∧ hAc.proofSize ≤ 5) (r : Nat) :
    (lap_matPolyPrefix_dims A n c d hAr hAc r).1.proofSize ≤ 60 ∧
    (lap_matPolyPrefix_dims A n c d hAr hAc r).2.proofSize ≤ 60 := by
  cases r <;> {
    refine ⟨le_trans (le_of_eq (LAProof.iTrans_proofSize _ _)) ?_,
      le_trans (le_of_eq (LAProof.iTrans_proofSize _ _)) ?_⟩
    all_goals
      simp only [LAProof.iTrans_proofSize, LAProof.weakAnts_proofSize,
        lap_pow_dims_fst_proofSize, lap_pow_dims_snd_proofSize]
      dsimp only [LAProof.proofSize]
      omega
  }

/-- Helper: right-factorization `matPolyPrefix A c (d + 1) (r + 1) = (matPolyPrefix A c d r * A) +
(c (d + 1) • A^0)` inside `LAP`. -/
def lap_matPolyPrefix_mul_right {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    (r : Nat) →
      LAPProof ⟨Γ, [.meq (matPolyPrefix A c (d + 1) (r + 1))
        (.madd (.mmul (matPolyPrefix A c d r) A) (.msmul (c (d + 1)) (.mpow A (.iconst 0))))]⟩
  | 0 =>
      let dTerm : LAPProof ⟨Γ, [.meq (.msmul (c ((d + 1) - 1)) (.mpow A (.iconst 1)))
          (.mmul (.msmul (c d) (.mpow A (.iconst 0))) A)]⟩ :=
        LAProof.castSeq (by rw [Nat.add_sub_cancel])
          (LAProof.mTrans
            (LAProof.mCongrSmul (LAProof.sRefl Γ (c d)) (lap_mpow_succ_const Γ A 0))
            (LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h)
              (.mmulSmulL (c d) (.mpow A (.iconst 0)) A))))
      LAProof.mCongrAdd dTerm (LAProof.mRefl Γ _)
  | r + 1 =>
      let ih := lap_matPolyPrefix_mul_right A n c d hAr hAc r
      let dLead0 : LAPProof ⟨Γ, [.meq (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 2))))
          (.mmul (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 1)))) A)]⟩ :=
        LAProof.mTrans
          (LAProof.mCongrSmul (LAProof.sRefl Γ _) (lap_mpow_succ_const Γ A (r + 1)))
          (LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h)
            (.mmulSmulL _ (.mpow A (.iconst (r + 1))) A)))
      let dLead : LAPProof ⟨Γ, [.meq (.msmul (c ((d + 1) - (r + 2))) (.mpow A (.iconst (r + 2))))
          (.mmul (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 1)))) A)]⟩ :=
        LAProof.castSeq (by rw [Nat.succ_sub_succ_eq_sub]) dLead0
      let hPr := (lap_matPolyPrefix_dims A n c d hAr hAc r).1
      let hPc := (lap_matPolyPrefix_dims A n c d hAr hAc r).2
      let hp1r := (lap_pow_dims A n (.iconst (r + 1)) hAr hAc).1
      let hp1c := (lap_pow_dims A n (.iconst (r + 1)) hAr hAc).2
      let hSr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _)) hp1r
      let hSc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _)) hp1c
      let hMr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _)) hPr
      let hMc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _)) hAc
      let hSlr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _)) hSr
      let hSlc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _)) hAc
      let s1 := LAProof.mCongrAdd dLead ih
      let s2 := LAProof.mSymm (LAProof.mp2 (.maddAssoc _ _ _)
        (LAProof.iTrans hSlr (LAProof.iSymm hMr))
        (LAProof.iTrans hSlc (LAProof.iSymm hMc)))
      let s3 := LAProof.mCongrAdd
        (LAProof.mSymm (LAProof.mp2 (.mmulAddR _ _ A)
          (LAProof.iTrans hSr (LAProof.iSymm hPr))
          (LAProof.iTrans hSc (LAProof.iSymm hPc))))
        (LAProof.mRefl Γ _)
      LAProof.mTrans s1 (LAProof.mTrans s2 s3)

/-- Helper: left-factorization `matPolyPrefix A c (d + 1) (r + 1) = (A * matPolyPrefix A c d r) +
(c (d + 1) • A^0)` inside `LAP`. -/
def lap_matPolyPrefix_mul_left {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩) :
    (r : Nat) →
      LAPProof ⟨Γ, [.meq (matPolyPrefix A c (d + 1) (r + 1))
        (.madd (.mmul A (matPolyPrefix A c d r)) (.msmul (c (d + 1)) (.mpow A (.iconst 0))))]⟩
  | 0 =>
      let h0r := (lap_pow_dims A n (.iconst 0) hAr hAc).1
      let dPow1 : LAPProof ⟨Γ, [.meq (.mpow A (.iconst 1)) (.mmul A (.mpow A (.iconst 0)))]⟩ :=
        LAProof.mTrans (lap_mpow_succ_const Γ A 0)
          (LAProof.mSymm (lap_mul_pow_comm_nat A n hAr hAc 0))
      let dTerm : LAPProof ⟨Γ, [.meq (.msmul (c ((d + 1) - 1)) (.mpow A (.iconst 1)))
          (.mmul A (.msmul (c d) (.mpow A (.iconst 0))))]⟩ :=
        LAProof.castSeq (by rw [Nat.add_sub_cancel])
          (LAProof.mTrans (LAProof.mCongrSmul (LAProof.sRefl Γ (c d)) dPow1)
            (LAProof.mSymm (LAProof.mp1 (.mmulSmulR (c d) A (.mpow A (.iconst 0)))
              (LAProof.iTrans hAc (LAProof.iSymm h0r)))))
      LAProof.mCongrAdd dTerm (LAProof.mRefl Γ _)
  | r + 1 =>
      let ih := lap_matPolyPrefix_mul_left A n c d hAr hAc r
      let hp1r := (lap_pow_dims A n (.iconst (r + 1)) hAr hAc).1
      let hp1c := (lap_pow_dims A n (.iconst (r + 1)) hAr hAc).2
      let dPowS : LAPProof ⟨Γ,
          [.meq (.mpow A (.iconst (r + 2))) (.mmul A (.mpow A (.iconst (r + 1))))]⟩ :=
        LAProof.mTrans (lap_mpow_succ_const Γ A (r + 1))
          (LAProof.mSymm (lap_mul_pow_comm_nat A n hAr hAc (r + 1)))
      let dLead0 : LAPProof ⟨Γ, [.meq (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 2))))
          (.mmul A (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 1)))))]⟩ :=
        LAProof.mTrans (LAProof.mCongrSmul (LAProof.sRefl Γ _) dPowS)
          (LAProof.mSymm (LAProof.mp1 (.mmulSmulR _ A (.mpow A (.iconst (r + 1))))
            (LAProof.iTrans hAc (LAProof.iSymm hp1r))))
      let dLead : LAPProof ⟨Γ, [.meq (.msmul (c ((d + 1) - (r + 2))) (.mpow A (.iconst (r + 2))))
          (.mmul A (.msmul (c (d - (r + 1))) (.mpow A (.iconst (r + 1)))))]⟩ :=
        LAProof.castSeq (by rw [Nat.succ_sub_succ_eq_sub]) dLead0
      let hPr := (lap_matPolyPrefix_dims A n c d hAr hAc r).1
      let hPc := (lap_matPolyPrefix_dims A n c d hAr hAc r).2
      let hSr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _)) hp1r
      let hSc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _)) hp1c
      let hMr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _)) hAr
      let hMc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _)) hPc
      let hSlr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows _ _)) hAr
      let hSlc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols _ _)) hSc
      let s1 := LAProof.mCongrAdd dLead ih
      let s2 := LAProof.mSymm (LAProof.mp2 (.maddAssoc _ _ _)
        (LAProof.iTrans hSlr (LAProof.iSymm hMr))
        (LAProof.iTrans hSlc (LAProof.iSymm hMc)))
      let s3 := LAProof.mCongrAdd
        (LAProof.mSymm (LAProof.mp3 (.mmulAddL A _ _)
          (LAProof.iTrans hAc (LAProof.iSymm hSr))
          (LAProof.iTrans hSr (LAProof.iSymm hPr))
          (LAProof.iTrans hSc (LAProof.iSymm hPc))))
        (LAProof.mRefl Γ _)
      LAProof.mTrans s1 (LAProof.mTrans s2 s3)

/-- Quadratic `proofSize` bound for `lap_matPolyPrefix_mul_right` and `lap_matPolyPrefix_mul_left`. -/
theorem lap_matPolyPrefix_mul_size {Γ : List LAAtom} (A : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hs : hAr.proofSize ≤ 5 ∧ hAc.proofSize ≤ 5) :
    ∀ r : Nat,
      (lap_matPolyPrefix_mul_right A n c d hAr hAc r).proofSize ≤ 500 * (r + 1) ∧
      (lap_matPolyPrefix_mul_left A n c d hAr hAc r).proofSize ≤ 300 * (r + 2) ^ 2
  | 0 => by
      have hc0 := lap_mul_pow_comm_nat_size A n hAr hAc hs 0
      constructor
      · refine le_trans (le_of_eq (LAProof.mCongrAdd_proofSize _ _)) ?_
        simp only [LAProof.castSeq_proofSize, LAProof.mTrans_proofSize, LAProof.mSymm_proofSize,
          LAProof.mCongrSmul_proofSize, LAProof.weakAnts_proofSize, LAProof.sRefl_proofSize,
          LAProof.mRefl_proofSize, lap_mpow_succ_const_proofSize]
        dsimp only [LAProof.proofSize]; omega
      · refine le_trans (le_of_eq (LAProof.mCongrAdd_proofSize _ _)) ?_
        simp only [LAProof.castSeq_proofSize, LAProof.mTrans_proofSize, LAProof.mSymm_proofSize,
          LAProof.mCongrSmul_proofSize, LAProof.iTrans_proofSize, LAProof.iSymm_proofSize,
          LAProof.mp1_proofSize, LAProof.sRefl_proofSize, LAProof.mRefl_proofSize,
          lap_mpow_succ_const_proofSize, lap_pow_dims_fst_proofSize]
        dsimp only [LAProof.proofSize]; omega
  | r + 1 => by
      obtain ⟨ihR, ihL⟩ := lap_matPolyPrefix_mul_size A n c d hAr hAc hs r
      have hcS := lap_mul_pow_comm_nat_size A n hAr hAc hs (r + 1)
      have hdim := lap_matPolyPrefix_dims_size A n c d hAr hAc hs r
      constructor
      · refine le_trans (le_of_eq (LAProof.mTrans_proofSize _ _)) ?_
        simp only [LAProof.castSeq_proofSize, LAProof.mTrans_proofSize, LAProof.mSymm_proofSize,
          LAProof.mCongrAdd_proofSize, LAProof.mCongrSmul_proofSize, LAProof.iTrans_proofSize,
          LAProof.iSymm_proofSize, LAProof.mp2_proofSize, LAProof.weakAnts_proofSize,
          LAProof.sRefl_proofSize, LAProof.mRefl_proofSize, lap_mpow_succ_const_proofSize,
          lap_pow_dims_fst_proofSize, lap_pow_dims_snd_proofSize]
        dsimp only [LAProof.proofSize]; omega
      · refine le_trans (le_of_eq (LAProof.mTrans_proofSize _ _)) ?_
        simp only [LAProof.castSeq_proofSize, LAProof.mTrans_proofSize, LAProof.mSymm_proofSize,
          LAProof.mCongrAdd_proofSize, LAProof.mCongrSmul_proofSize, LAProof.iTrans_proofSize,
          LAProof.iSymm_proofSize, LAProof.mp1_proofSize, LAProof.mp2_proofSize,
          LAProof.mp3_proofSize, LAProof.weakAnts_proofSize, LAProof.sRefl_proofSize,
          LAProof.mRefl_proofSize, lap_mpow_succ_const_proofSize,
          lap_pow_dims_fst_proofSize, lap_pow_dims_snd_proofSize]
        dsimp only [LAProof.proofSize]
        have hsq : (r + 1 + 2) ^ 2 = (r + 2) ^ 2 + 2 * r + 5 := by ring
        rw [hsq]; omega

/-- **Soltys–Cook Reduction `HM3 ⊢_{LAP} HM4` (Cayley–Hamilton Implies Left & Right Adjugate
Identities in `LAP`, Polynomial Size):**
From `charPolyEval A c (d + 1) = 0_{n, n}`, `LAP` derives BOTH
`A * adjFromCoeffs A c d = detFromCoeffs c (d + 1) • I_n` AND
`adjFromCoeffs A c d * A = detFromCoeffs c (d + 1) • I_n` with `O(d²)` proof size. -/
def lap_hm3_imp_hm4 (A : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat) :
    LAPProof ⟨sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)],
      [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩ ×
    LAPProof ⟨sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)],
      [.meq (.mmul (adjFromCoeffs A c d) A) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩ :=
  let Γ := sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)]
  let hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩ := .hyp _ (List.mem_append_left _ List.mem_cons_self)
  let hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hCH : LAPProof ⟨Γ, [.meq (charPolyEval A c (d + 1)) (.mzero n n)]⟩ :=
    .hyp _ (List.mem_append_right _ List.mem_cons_self)
  let P := matPolyPrefix A c d d
  let C₀ := MatTerm.msmul (c (d + 1)) (.mid n)
  let (hPr, hPc) := lap_matPolyPrefix_dims A n c d hAr hAc d
  let hC0r : LAPProof ⟨Γ, [.ieq (.irows C₀) n]⟩ :=
    LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _))
      (LAProof.weakAnts (fun _ h => by cases h) (.midRows n))
  let hC0c : LAPProof ⟨Γ, [.ieq (.icols C₀) n]⟩ :=
    LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _))
      (LAProof.weakAnts (fun _ h => by cases h) (.midCols n))
  let dC0 : LAPProof ⟨Γ, [.meq (.msmul (c (d + 1)) (.mpow A (.iconst 0))) C₀]⟩ :=
    LAProof.mCongrSmul (LAProof.sRefl Γ _) (lap_mpow_zero_id A n hAr)
  -- Sign scalar rewrite: `signInt d * (- c_{d+1}) = detFromCoeffs c (d + 1)`
  let σ := ScalarTerm.sconst (signInt d)
  let dSign : LAPProof ⟨Γ, [.seq (.smul σ (.sneg (c (d + 1)))) (detFromCoeffs c (d + 1))]⟩ :=
    let s1 := LAProof.mp2 (.seqCongrMul σ σ (.sneg (c (d + 1))) (.smul (.sconst (-1)) (c (d + 1))))
      (LAProof.sRefl Γ σ) (LAProof.weakAnts (fun _ h => by cases h) (.snegEqMul (c (d + 1))))
    LAProof.sTrans s1
      (LAProof.sTrans
        (LAProof.sSymm (LAProof.weakAnts (fun _ h => by cases h)
          (.smulAssoc σ (.sconst (-1)) (c (d + 1)))))
        (LAProof.mp2 (.seqCongrMul (.smul σ (.sconst (-1))) (.sconst (signInt (d + 1)))
          (c (d + 1)) (c (d + 1)))
          (signInt_mul_neg_one d ▸ LAProof.weakAnts (fun _ h => by cases h)
            (.sconstMul (signInt d) (-1)))
          (LAProof.sRefl Γ (c (d + 1)))))
  -- Left adjugate: `A * (σ • P) = σ • (A * P) = ... = det • I_n`
  let dSplitL := LAProof.mTrans
    (LAProof.mSymm (LAProof.mTrans (lap_matPolyPrefix_mul_left A n c d hAr hAc d)
      (LAProof.mCongrAdd (LAProof.mRefl Γ (.mmul A P)) dC0))) hCH
  let hAPr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows A P)) hAr
  let hAPc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols A P)) hPc
  let dAP := LAProof.mTrans (la_eq_neg_of_add_eq_zero hAPr hAPc hC0r hC0c dSplitL)
    (la_neg_smul_eq Γ (c (d + 1)) (.mid n))
  let dLeft := LAProof.mTrans
    (LAProof.mp1 (.mmulSmulR σ A P) (LAProof.iTrans hAc (LAProof.iSymm hPr)))
    (LAProof.mTrans (LAProof.mCongrSmul (LAProof.sRefl Γ σ) dAP)
      (LAProof.mTrans (LAProof.weakAnts (fun _ h => by cases h)
          (.msmulMul σ (.sneg (c (d + 1))) (.mid n)))
        (LAProof.mCongrSmul dSign (LAProof.mRefl Γ (.mid n)))))
  -- Right adjugate: `(σ • P) * A = σ • (P * A) = ... = det • I_n`
  let dSplitR := LAProof.mTrans
    (LAProof.mSymm (LAProof.mTrans (lap_matPolyPrefix_mul_right A n c d hAr hAc d)
      (LAProof.mCongrAdd (LAProof.mRefl Γ (.mmul P A)) dC0))) hCH
  let hPAr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows P A)) hPr
  let hPAc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols P A)) hAc
  let dPA := LAProof.mTrans (la_eq_neg_of_add_eq_zero hPAr hPAc hC0r hC0c dSplitR)
    (la_neg_smul_eq Γ (c (d + 1)) (.mid n))
  let dRight := LAProof.mTrans
    (LAProof.weakAnts (fun _ h => by cases h) (.mmulSmulL σ P A))
    (LAProof.mTrans (LAProof.mCongrSmul (LAProof.sRefl Γ σ) dPA)
      (LAProof.mTrans (LAProof.weakAnts (fun _ h => by cases h)
          (.msmulMul σ (.sneg (c (d + 1))) (.mid n)))
        (LAProof.mCongrSmul dSign (LAProof.mRefl Γ (.mid n)))))
  (dLeft, dRight)

/-- **Soltys–Cook Converse Reduction `HM4 ⊢_{LAP} HM3` (Adjugate Identity Implies Cayley–Hamilton
in `LAP`, Polynomial Size):**
From `A * adjFromCoeffs A c d = detFromCoeffs c (d + 1) • I_n`, `LAP` derives
`charPolyEval A c (d + 1) = 0_{n, n}`. -/
def lap_hm4_imp_hm3 (A : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat) :
    LAPProof ⟨sqHyps A n ++
      [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))],
      [.meq (charPolyEval A c (d + 1)) (.mzero n n)]⟩ :=
  let Γ := sqHyps A n ++
    [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]
  let hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩ := .hyp _ (List.mem_append_left _ List.mem_cons_self)
  let hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hAdj : LAPProof ⟨Γ,
      [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩ :=
    .hyp _ (List.mem_append_right _ List.mem_cons_self)
  let P := matPolyPrefix A c d d
  let (hPr, _) := lap_matPolyPrefix_dims A n c d hAr hAc d
  let σ := ScalarTerm.sconst (signInt d)
  -- `A * P = 1 • (A * P) = (σ * σ) • (A * P) = σ • (σ • (A * P)) = σ • (A * (σ • P))`
  let s1 := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.msmulOne (.mmul A P)))
  let s2 := LAProof.mCongrSmul
    (LAProof.sSymm (signInt_mul_self d ▸ LAProof.weakAnts (fun _ h => by cases h)
      (.sconstMul (signInt d) (signInt d))))
    (LAProof.mRefl Γ (.mmul A P))
  let s3 := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.msmulMul σ σ (.mmul A P)))
  let s4 := LAProof.mCongrSmul (LAProof.sRefl Γ σ)
    (LAProof.mSymm (LAProof.mp1 (.mmulSmulR σ A P) (LAProof.iTrans hAc (LAProof.iSymm hPr))))
  let s5 := LAProof.mCongrSmul (LAProof.sRefl Γ σ) hAdj
  let s6 := LAProof.weakAnts (fun _ h => by cases h)
    (.msmulMul σ (detFromCoeffs c (d + 1)) (.mid n))
  -- `σ * (signInt (d + 1) * c_{d+1}) = (σ * signInt (d + 1)) * c_{d+1} = (-1) * c_{d+1} = -c_{d+1}`
  let dSc := LAProof.sTrans
    (LAProof.sSymm (LAProof.weakAnts (fun _ h => by cases h)
      (.smulAssoc σ (.sconst (signInt (d + 1))) (c (d + 1)))))
    (LAProof.sTrans
      (LAProof.mp2 (.seqCongrMul (.smul σ (.sconst (signInt (d + 1)))) (.sconst (-1))
        (c (d + 1)) (c (d + 1)))
        (signInt_mul_succ d ▸ LAProof.weakAnts (fun _ h => by cases h)
          (.sconstMul (signInt d) (signInt (d + 1))))
        (LAProof.sRefl Γ (c (d + 1))))
      (LAProof.sSymm (LAProof.weakAnts (fun _ h => by cases h) (.snegEqMul (c (d + 1))))))
  let dAP_neg : LAPProof ⟨Γ, [.meq (.mmul A P) (.mneg (.msmul (c (d + 1)) (.mid n)))]⟩ :=
    LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 (LAProof.mTrans s4
      (LAProof.mTrans s5 (LAProof.mTrans s6
        (LAProof.mTrans (LAProof.mCongrSmul dSc (LAProof.mRefl Γ (.mid n)))
          (LAProof.mSymm (la_neg_smul_eq Γ (c (d + 1)) (.mid n)))))))))
  let hC0r : LAPProof ⟨Γ, [.ieq (.irows (.msmul (c (d + 1)) (.mid n))) n]⟩ :=
    LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _))
      (LAProof.weakAnts (fun _ h => by cases h) (.midRows n))
  let hC0c : LAPProof ⟨Γ, [.ieq (.icols (.msmul (c (d + 1)) (.mid n))) n]⟩ :=
    LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _))
      (LAProof.weakAnts (fun _ h => by cases h) (.midCols n))
  let dSumZero := la_add_eq_zero_of_eq_neg hC0r hC0c dAP_neg
  let dC0 : LAPProof ⟨Γ, [.meq (.msmul (c (d + 1)) (.mpow A (.iconst 0)))
      (.msmul (c (d + 1)) (.mid n))]⟩ :=
    LAProof.mCongrSmul (LAProof.sRefl Γ _) (lap_mpow_zero_id A n hAr)
  LAProof.mTrans (lap_matPolyPrefix_mul_left A n c d hAr hAc d)
    (LAProof.mTrans (LAProof.mCongrAdd (LAProof.mRefl Γ (.mmul A P)) dC0) dSumZero)

/-- Helper in `LAP`: from `A * B = I_n`, derive `A * B^{r + 1} = B^r`. -/
def lap_mul_pow_succ_cancel {Γ : List LAAtom} (A B : MatTerm) (n : IdxTerm)
    (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩)
    (hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩) (r : Nat) :
    LAPProof ⟨Γ, [.meq (.mmul A (.mpow B (.iconst (r + 1)))) (.mpow B (.iconst r))]⟩ :=
  let (hBrr, _) := lap_pow_dims B n (.iconst r) hBr hBc
  let dBr1 := LAProof.mTrans (lap_mpow_succ_const Γ B r)
    (LAProof.mSymm (lap_mul_pow_comm_nat B n hBr hBc r))
  let s1 := LAProof.mCongrMul (LAProof.mRefl Γ A) dBr1
  let s2 := LAProof.mSymm (LAProof.mp1 (.mmulAssoc A B (.mpow B (.iconst r)))
    (LAProof.iTrans hAc (LAProof.iSymm hBr)))
  let s3 := LAProof.mCongrMul hAB (LAProof.mRefl Γ (.mpow B (.iconst r)))
  let s4 := LAProof.mTrans
    (LAProof.mCongrMul (LAProof.mp1 (.meqCongrId _ _) (LAProof.iSymm hBrr))
      (LAProof.mRefl Γ (.mpow B (.iconst r))))
    (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdL (.mpow B (.iconst r))))
  LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 s4))

/-- Helper in `LAP`: from `A * B = I_n`, for every `j ≤ k`, `A^j * B^k = B^{k - j}`. -/
def lap_pow_mul_pow_sub {Γ : List LAAtom} (A B : MatTerm) (n : IdxTerm)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩)
    (hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩) :
    (j k : Nat) → j ≤ k →
      LAPProof ⟨Γ, [.meq (.mmul (.mpow A (.iconst j)) (.mpow B (.iconst k)))
        (.mpow B (.iconst (k - j)))]⟩
  | 0, k, _ =>
      let (hBkr, _) := lap_pow_dims B n (.iconst k) hBr hBc
      let s1 := LAProof.mCongrMul (lap_mpow_zero_id A n hAr) (LAProof.mRefl Γ _)
      let s2 := LAProof.mTrans
        (LAProof.mCongrMul (LAProof.mp1 (.meqCongrId _ _) (LAProof.iSymm hBkr))
          (LAProof.mRefl Γ _))
        (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdL (.mpow B (.iconst k))))
      LAProof.mTrans s1 s2
  | j + 1, 0, hjk => absurd hjk (Nat.not_succ_le_zero j)
  | j + 1, k + 1, hjk =>
      let ih := lap_pow_mul_pow_sub A B n hAr hAc hBr hBc hAB j k (Nat.le_of_succ_le_succ hjk)
      let (_, hAjc) := lap_pow_dims A n (.iconst j) hAr hAc
      let s1 := LAProof.mCongrMul (lap_mpow_succ_const Γ A j) (LAProof.mRefl Γ _)
      let s2 := LAProof.mp1 (.mmulAssoc (.mpow A (.iconst j)) A (.mpow B (.iconst (k + 1))))
        (LAProof.iTrans hAjc (LAProof.iSymm hAr))
      let s3 := LAProof.mCongrMul (LAProof.mRefl Γ _)
        (lap_mul_pow_succ_cancel A B n hAc hBr hBc hAB k)
      let ih' : LAPProof ⟨Γ, [.meq (.mmul (.mpow A (.iconst j)) (.mpow B (.iconst k)))
          (.mpow B (.iconst ((k + 1) - (j + 1))))]⟩ := by
        rw [Nat.succ_sub_succ_eq_sub]; exact ih
      LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 ih'))

/-- Helper in `LAP`: `B` commutes with `s • B^m` (`B * (s • B^m) = (s • B^m) * B`). -/
def lap_comm_smul_pow {Γ : List LAAtom} (B : MatTerm) (n : IdxTerm) (s : ScalarTerm) (m : Nat)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩) :
    LAPProof ⟨Γ, [.meq (.mmul B (.msmul s (.mpow B (.iconst m))))
      (.mmul (.msmul s (.mpow B (.iconst m))) B)]⟩ :=
  let (hBmr, _) := lap_pow_dims B n (.iconst m) hBr hBc
  let s1 := LAProof.mp1 (.mmulSmulR s B (.mpow B (.iconst m)))
    (LAProof.iTrans hBc (LAProof.iSymm hBmr))
  let s2 := LAProof.mCongrSmul (LAProof.sRefl Γ s) (lap_mul_pow_comm_nat B n hBr hBc m)
  let s3 := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h)
    (.mmulSmulL s (.mpow B (.iconst m)) B))
  LAProof.mTrans s1 (LAProof.mTrans s2 s3)

/-- Helper in `LAP`: for every `r ≤ d`, `Q_r := matPolyPrefix A c (d + 1) r * B^d` commutes with `B`
(`B * Q_r = Q_r * B`) whenever `A * B = I_n`. -/
def lap_prefix_mul_bd_comm_B {Γ : List LAAtom} (A B : MatTerm) (n : IdxTerm)
    (c : Nat → ScalarTerm) (d : Nat)
    (hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩) (hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩)
    (hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩) (hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩)
    (hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩) :
    (r : Nat) → r ≤ d →
      LAPProof ⟨Γ, [.meq (.mmul B (.mmul (matPolyPrefix A c (d + 1) r) (.mpow B (.iconst d))))
        (.mmul (.mmul (matPolyPrefix A c (d + 1) r) (.mpow B (.iconst d))) B)]⟩
  | 0, _ =>
      -- `Q_0 = (c (d + 1) • A^0) * B^d = c (d + 1) • (A^0 * B^d) = c (d + 1) • B^d`
      let dQ0 : LAPProof ⟨Γ, [.meq (.mmul (matPolyPrefix A c (d + 1) 0) (.mpow B (.iconst d)))
          (.msmul (c (d + 1)) (.mpow B (.iconst d)))]⟩ :=
        LAProof.mTrans
          (LAProof.weakAnts (fun _ h => by cases h)
            (.mmulSmulL (c (d + 1)) (.mpow A (.iconst 0)) (.mpow B (.iconst d))))
          (LAProof.mCongrSmul (LAProof.sRefl Γ _)
            (lap_pow_mul_pow_sub A B n hAr hAc hBr hBc hAB 0 d (Nat.zero_le d)))
      LAProof.mTrans (LAProof.mCongrMul (LAProof.mRefl Γ B) dQ0)
        (LAProof.mTrans (lap_comm_smul_pow B n (c (d + 1)) d hBr hBc)
          (LAProof.mCongrMul (LAProof.mSymm dQ0) (LAProof.mRefl Γ B)))
  | r + 1, hrd =>
      let ih := lap_prefix_mul_bd_comm_B A B n c d hAr hAc hBr hBc hAB r (Nat.le_of_succ_le hrd)
      let sc := c (d + 1 - (r + 1))
      let T := MatTerm.msmul sc (.mpow A (.iconst (r + 1)))
      let P := matPolyPrefix A c (d + 1) r
      let Bd := MatTerm.mpow B (.iconst d)
      let (_, hBdc) := lap_pow_dims B n (.iconst d) hBr hBc
      let (hAr1r, hAr1c) := lap_pow_dims A n (.iconst (r + 1)) hAr hAc
      let hTr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _)) hAr1r
      let hTc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _)) hAr1c
      let (hPr, hPc) := lap_matPolyPrefix_dims A n c (d + 1) hAr hAc r
      let hTBd_r := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows T Bd)) hTr
      let hTBd_c := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols T Bd)) hBdc
      let hPBd_r := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows P Bd)) hPr
      let hPBd_c := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols P Bd)) hBdc
      let dSplit : LAPProof ⟨Γ, [.meq (.mmul (matPolyPrefix A c (d + 1) (r + 1)) Bd)
          (.madd (.mmul T Bd) (.mmul P Bd))]⟩ :=
        LAProof.mp2 (.mmulAddR T P Bd)
          (LAProof.iTrans hTr (LAProof.iSymm hPr)) (LAProof.iTrans hTc (LAProof.iSymm hPc))
      let dTBd_eq : LAPProof ⟨Γ, [.meq (.mmul T Bd)
          (.msmul sc (.mpow B (.iconst (d - (r + 1)))))]⟩ :=
        LAProof.mTrans
          (LAProof.weakAnts (fun _ h => by cases h) (.mmulSmulL sc (.mpow A (.iconst (r + 1))) Bd))
          (LAProof.mCongrSmul (LAProof.sRefl Γ sc)
            (lap_pow_mul_pow_sub A B n hAr hAc hBr hBc hAB (r + 1) d hrd))
      let dCommT : LAPProof ⟨Γ, [.meq (.mmul B (.mmul T Bd)) (.mmul (.mmul T Bd) B)]⟩ :=
        LAProof.mTrans (LAProof.mCongrMul (LAProof.mRefl Γ B) dTBd_eq)
          (LAProof.mTrans (lap_comm_smul_pow B n sc (d - (r + 1)) hBr hBc)
            (LAProof.mCongrMul (LAProof.mSymm dTBd_eq) (LAProof.mRefl Γ B)))
      let s1 := LAProof.mCongrMul (LAProof.mRefl Γ B) dSplit
      let s2 := LAProof.mp3 (.mmulAddL B (.mmul T Bd) (.mmul P Bd))
        (LAProof.iTrans hBc (LAProof.iSymm hTBd_r))
        (LAProof.iTrans hTBd_r (LAProof.iSymm hPBd_r))
        (LAProof.iTrans hTBd_c (LAProof.iSymm hPBd_c))
      let s3 := LAProof.mCongrAdd dCommT ih
      let s4 := LAProof.mSymm (LAProof.mp2 (.mmulAddR (.mmul T Bd) (.mmul P Bd) B)
        (LAProof.iTrans hTBd_r (LAProof.iSymm hPBd_r))
        (LAProof.iTrans hTBd_c (LAProof.iSymm hPBd_c)))
      let s5 := LAProof.mCongrMul (LAProof.mSymm dSplit) (LAProof.mRefl Γ B)
      LAProof.mTrans s1 (LAProof.mTrans s2 (LAProof.mTrans s3 (LAProof.mTrans s4 s5)))

/-- **Soltys–Cook Direct Reduction `HM3 ⊢_{LAP} HM1` (Monic Cayley–Hamilton Alone Implies
`AB = I → BA = I` inside `LAP`, Without `HM2`!):**
From `charPolyEval A c (d + 1) = 0_{n, n}` with monic leading coefficient `c 0 = 1` and
`A * B = I_n`, `LAP` derives `B * A = I_n` over EVERY commutative ring `[CommRing R]`.
Proof: right-multiplying `χ_A(A) = 0` by `B^d` yields `A + Q = 0` where `Q = ∑_{j=0}^d c_{d+1-j} B^{d-j}`
commutes with `B`; hence `A = -Q` commutes with `B`, so `B * A = A * B = I_n`. -/
def lap_hm3_imp_hm1 (A B : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat) :
    LAPProof ⟨sqHyps A n ++ sqHyps B n ++
      [.seq (c 0) (.sconst 1),
       .meq (charPolyEval A c (d + 1)) (.mzero n n),
       .meq (.mmul A B) (.mid n)],
      [.meq (.mmul B A) (.mid n)]⟩ :=
  let Γ := sqHyps A n ++ sqHyps B n ++
    [.seq (c 0) (.sconst 1),
     .meq (charPolyEval A c (d + 1)) (.mzero n n),
     .meq (.mmul A B) (.mid n)]
  let hAr : LAPProof ⟨Γ, [.ieq (.irows A) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  let hAc : LAPProof ⟨Γ, [.ieq (.icols A) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hBr : LAPProof ⟨Γ, [.ieq (.irows B) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  let hBc : LAPProof ⟨Γ, [.ieq (.icols B) n]⟩ :=
    .hyp _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let hc0 : LAPProof ⟨Γ, [.seq (c 0) (.sconst 1)]⟩ :=
    .hyp _ (List.mem_append_right _ List.mem_cons_self)
  let hCH : LAPProof ⟨Γ, [.meq (charPolyEval A c (d + 1)) (.mzero n n)]⟩ :=
    .hyp _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let hAB : LAPProof ⟨Γ, [.meq (.mmul A B) (.mid n)]⟩ :=
    .hyp _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let Bd := MatTerm.mpow B (.iconst d)
  let P := matPolyPrefix A c (d + 1) d
  let Q := MatTerm.mmul P Bd
  let (hBdr, hBdc) := lap_pow_dims B n (.iconst d) hBr hBc
  let (hAd1r, hAd1c) := lap_pow_dims A n (.iconst (d + 1)) hAr hAc
  let (hAdr, _) := lap_pow_dims A n (.iconst d) hAr hAc
  let (hPr, hPc) := lap_matPolyPrefix_dims A n c (d + 1) hAr hAc d
  let hQr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulRows P Bd)) hPr
  let hQc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.mmulCols P Bd)) hBdc
  -- Top term: `(c ((d+1)-(d+1)) • A^{d+1}) * B^d = (c 0 • A^{d+1}) * B^d = A^{d+1} * B^d = A`
  let Lead := MatTerm.msmul (c ((d + 1) - (d + 1))) (.mpow A (.iconst (d + 1)))
  let hLeadr := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulRows _ _)) hAd1r
  let hLeadc := LAProof.iTrans (LAProof.weakAnts (fun _ h => by cases h) (.msmulCols _ _)) hAd1c
  let dLead_eq_Ad1 : LAPProof ⟨Γ, [.meq Lead (.mpow A (.iconst (d + 1)))]⟩ := by
    dsimp only [Lead]
    rw [Nat.sub_self]
    exact LAProof.mTrans
      (LAProof.mCongrSmul hc0 (LAProof.mRefl Γ _))
      (LAProof.weakAnts (fun _ h => by cases h) (.msmulOne _))
  let dAd1_Bd_eq_A : LAPProof ⟨Γ, [.meq (.mmul (.mpow A (.iconst (d + 1))) Bd) A]⟩ :=
    let u1 := LAProof.mCongrMul
      (LAProof.mTrans (lap_mpow_succ_const Γ A d)
        (LAProof.mSymm (lap_mul_pow_comm_nat A n hAr hAc d)))
      (LAProof.mRefl Γ Bd)
    let u2 := LAProof.mp1 (.mmulAssoc A (.mpow A (.iconst d)) Bd)
      (LAProof.iTrans hAc (LAProof.iSymm hAdr))
    let u3 := LAProof.mCongrMul (LAProof.mRefl Γ A)
      (LAProof.mTrans (lap_pow_mul_pow_sub A B n hAr hAc hBr hBc hAB d d (Nat.le_refl d))
        (Nat.sub_self d ▸ lap_mpow_zero_id B n hBr))
    let u4 := LAProof.mTrans
      (LAProof.mCongrMul (LAProof.mRefl Γ A) (LAProof.mp1 (.meqCongrId _ _) (LAProof.iSymm hAc)))
      (LAProof.weakAnts (fun _ h => by cases h) (.mmulIdR A))
    LAProof.mTrans u1 (LAProof.mTrans u2 (LAProof.mTrans u3 u4))
  let dLeadBd_eq_A : LAPProof ⟨Γ, [.meq (.mmul Lead Bd) A]⟩ :=
    LAProof.mTrans (LAProof.mCongrMul dLead_eq_Ad1 (LAProof.mRefl Γ Bd)) dAd1_Bd_eq_A
  -- `A + Q = (Lead * B^d) + (P * B^d) = charPolyEval A c (d + 1) * B^d = 0 * B^d = 0_{n, n}`
  let dAQ_zero : LAPProof ⟨Γ, [.meq (.madd A Q) (.mzero n n)]⟩ :=
    let v1 := LAProof.mCongrAdd (LAProof.mSymm dLeadBd_eq_A) (LAProof.mRefl Γ Q)
    let v2 := LAProof.mSymm (LAProof.mp2 (.mmulAddR Lead P Bd)
      (LAProof.iTrans hLeadr (LAProof.iSymm hPr)) (LAProof.iTrans hLeadc (LAProof.iSymm hPc)))
    let v3 := LAProof.mCongrMul hCH (LAProof.mRefl Γ Bd)
    let v4 := LAProof.mTrans
      (LAProof.weakAnts (fun _ h => by cases h) (.mmulZeroL n n Bd))
      (LAProof.mp2 (.meqCongrZero _ _ _ _) (LAProof.iRefl Γ n) hBdc)
    LAProof.mTrans v1 (LAProof.mTrans v2 (LAProof.mTrans v3 v4))
  let dA_negQ : LAPProof ⟨Γ, [.meq A (.mneg Q)]⟩ :=
    la_eq_neg_of_add_eq_zero hAr hAc hQr hQc dAQ_zero
  -- `B * Q = Q * B` implies `B * (-Q) = (-Q) * B`
  let dCommQ := lap_prefix_mul_bd_comm_B A B n c d hAr hAc hBr hBc hAB d (Nat.le_refl d)
  let dBA_eq_AB : LAPProof ⟨Γ, [.meq (.mmul B A) (.mmul A B)]⟩ :=
    let w1 := LAProof.mCongrMul (LAProof.mRefl Γ B)
      (LAProof.mTrans dA_negQ (LAProof.weakAnts (fun _ h => by cases h) (.mnegEqSmul Q)))
    let w2 := LAProof.mp1 (.mmulSmulR (.sconst (-1)) B Q)
      (LAProof.iTrans hBc (LAProof.iSymm hQr))
    let w3 := LAProof.mCongrSmul (LAProof.sRefl Γ (.sconst (-1))) dCommQ
    let w4 := LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h)
      (.mmulSmulL (.sconst (-1)) Q B))
    let w5 := LAProof.mCongrMul
      (LAProof.mTrans (LAProof.mSymm (LAProof.weakAnts (fun _ h => by cases h) (.mnegEqSmul Q)))
        (LAProof.mSymm dA_negQ))
      (LAProof.mRefl Γ B)
    LAProof.mTrans w1 (LAProof.mTrans w2 (LAProof.mTrans w3 (LAProof.mTrans w4 w5)))
  LAProof.mTrans dBA_eq_AB hAB

/-- **Soltys–Cook (*APAL* 2004) Mutual Reduction Theorem inside `LA` / `LAP`
(`la_hm_identities_mutual_reductions`):**
Packages the complete division-free proof-theoretic reduction web over every `[CommRing R]`:
1. Pure `LA` (`LAOnlyProof`) derives `HM1` (`AB = I → BA = I`) in constant size (`≤ 350`) from
   `HM2` (`det(A) · det(B) = 1`) + `HM4` (`adj(A) · A = det(A) · I`).
2. `LAP` (`LAPProof`) derives the equivalence `HM3 ↔ HM4` (`χ_A(A) = 0 ↔ A · adj(A) = det(A) · I
   = adj(A) · A`).
3. `LAP` (`LAPProof`) derives `HM1` (`AB = I → BA = I`) directly from monic Cayley–Hamilton (`HM3`).
4. Every derived sequent is unconditionally sound over every `[CommRing R]` (`laProof_sound`,
   `lapProof_sound`). -/
theorem la_hm_identities_mutual_reductions :
    (∀ (A B adjA : MatTerm) (dA dB : ScalarTerm) (n : IdxTerm),
      ∃ π : LAOnlyProof ⟨sqHyps A n ++ sqHyps B n ++ sqHyps adjA n ++
          [.meq (.mmul A B) (.mid n), .seq (.smul dA dB) (.sconst 1),
           .meq (.mmul adjA A) (.msmul dA (.mid n))],
          [.meq (.mmul B A) (.mid n)]⟩,
        π.proofSize ≤ 350) ∧
    (∀ (A : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat),
      Nonempty (LAPProof ⟨sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)],
        [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩) ∧
      Nonempty (LAPProof ⟨sqHyps A n ++ [.meq (charPolyEval A c (d + 1)) (.mzero n n)],
        [.meq (.mmul (adjFromCoeffs A c d) A) (.msmul (detFromCoeffs c (d + 1)) (.mid n))]⟩) ∧
      Nonempty (LAPProof ⟨sqHyps A n ++
        [.meq (.mmul A (adjFromCoeffs A c d)) (.msmul (detFromCoeffs c (d + 1)) (.mid n))],
        [.meq (charPolyEval A c (d + 1)) (.mzero n n)]⟩)) ∧
    (∀ (A B : MatTerm) (n : IdxTerm) (c : Nat → ScalarTerm) (d : Nat),
      Nonempty (LAPProof ⟨sqHyps A n ++ sqHyps B n ++
        [.seq (c 0) (.sconst 1), .meq (charPolyEval A c (d + 1)) (.mzero n n),
         .meq (.mmul A B) (.mid n)],
        [.meq (.mmul B A) (.mid n)]⟩)) :=
  ⟨fun A B adjA dA dB n => ⟨la_hm2_hm4_imp_hm1 A B adjA dA dB n,
      la_hm2_hm4_imp_hm1_size A B adjA dA dB n⟩,
   fun A n c d =>
      let p := lap_hm3_imp_hm4 A n c d
      ⟨⟨p.1⟩, ⟨p.2⟩, ⟨lap_hm4_imp_hm3 A n c d⟩⟩,
   fun A B n c d => ⟨lap_hm3_imp_hm1 A B n c d⟩⟩

end PNP.LinearAlgebraProofSystem
