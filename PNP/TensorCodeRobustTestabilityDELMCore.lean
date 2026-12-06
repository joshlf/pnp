/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import PNP.LeftRightCayleySquareComplexCore
import PNP.ABNNLTSAndCCNNTGateLowerBoundCore

/-!
# Tensor Codes, Robust Testability, and Locally Testable CSS Families

This module formalizes the coding-theoretic layer underneath the good locally testable codes of
Dinur–Evra–Livne–Lubotzky–Mozes and Panteleev–Kalachev: tensor product codes `C_A ⊗ C_B`, their
row/column tester, robustness, the sharpness of naive robustness, and the interface from local
testers to the locally testable CSS codes used by Anshu–Breuckmann–Nirkhe.

1. **`𝔽₂` Toolkit (`Section 1`):** exhaustive enumeration (`mem_allF2Vecs'`,
   `forall_of_allF2Vecs`), weights and distances as `Finset` cardinalities (`f2Weight_eq_card`,
   `hammingDist_eq_card`), and linearity of parity-check kernels (`inKer_add`).
2. **Tensor Product Codes and the Product Distance Bound (`Section 2`):**
   - `tensorMem HA HB M` holds when every row of `M` lies in `C_B = ker HB` and every column lies
     in `C_A = ker HA`; the tensor code is linear (`tensorMem_add`) and contains every outer
     product `x ⊗ y` of codewords (`outer_tensorMem`).
   - `tensor_distance_ge_mul`: every nonzero tensor codeword has weight `≥ d_A · d_B`.
3. **Row/Column Testing, Robustness, and a Non-Robustness Witness (`Section 3`):**
   - Completeness of the row/column tester: for every tensor codeword `T`, both the summed row
     distance and the summed column distance of `M` are at most `dist(M, T)`
     (`rowDist_le_matDist`, `colDist_le_matDist`, `row_col_tester_completeness`).
   - `IsRobustTensor HA HB κ` asks the converse: `κ · dist(M, C_A ⊗ C_B) ≤ rowDist + colDist`.
   - In the spirit of Paul Valiant's observation that tensor products need not be robust, the
     repetition code `[4, 1, 4]` gives an explicit matrix with row distance `3`, column distance
     `3`, and distance `7` from `C ⊗ C` (`valiant_row_col_dist`, `valiant_tensor_dist_eq`), so
     `C ⊗ C` is not `κ`-robust for any `κ > 6/7` (`valiant_not_robust`); the ratio `6/7 < 1` is
     certified by `decide`.
4. **Local Tensor Codes on Square Complexes and Locally Testable CSS Codes (`Section 4`):**
   - `LocalTensorCode` places bits on squares and requires every vertex view to lie in
     `C_A ⊗ C_B`, the code shape used by Dinur et al. and Panteleev–Kalachev; the vertex test reads
     only its `|A| · |B|` view (`localTest_depends_only_on_view`) and accepts every codeword
     (`rejections_eq_zero_of_mem`).
   - `locallyTestableCSS_of_vertex_soundness` turns any vertex-level soundness inequality (the
     conclusion of the robustness-plus-expansion theorems of those papers) into an instance of
     `PNP.ABNNLTSAndCCNNTGateLowerBoundCore.LocallyTestableCSS`.
5. **A Concrete Locally Testable CSS Family (`Section 5`):**
   - `repPairCSS n` is the classical (`mX = 0`) CSS code whose `Z`-checks are all pairwise parities
     `x_i + x_j`; its kernel is the repetition code (`repPair_inKer_iff`), and the exact count of
     violated checks `2 · w · (n - w)` (`repPair_syndrome_eq`) yields soundness `κ = 1` for every
     `n ≥ 1` (`repPairCSS_locallyTestable`), feeding the low-energy clustering lemma
     (`repPair_low_energy_clusters`).
   - This family has constant query complexity and soundness but rate `1/n`; obtaining constant
     rate, distance, and locality simultaneously is exactly the content of the cited constructions,
     which are represented here by the vertex-soundness interface rather than reproved.

## Literature

- Eli Ben-Sasson and Madhu Sudan, *Robust Locally Testable Codes and Products of Codes*, *Random
  Structures & Algorithms* (2006), `doi:10.1002/rsa.20120`.
- Paul Valiant, *The Tensor Product of Two Codes Is Not Necessarily Robustly Testable*,
  *APPROX-RANDOM '05*, `doi:10.1007/11538462_40`.
- Irit Dinur, Shai Evra, Ron Livne, Alexander Lubotzky, and Shahar Mozes, *Locally Testable Codes
  with Constant Rate, Distance, and Locality*, *STOC '22*, `doi:10.1145/3519935.3520024`.
- Pavel Panteleev and Gleb Kalachev, *Asymptotically Good Quantum and Locally Testable Classical
  LDPC Codes*, *STOC '22*, `doi:10.1145/3519935.3520017`.
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`Expander/TannerCode.lean`) and https://github.com/facebookresearch/atlas-lean
  (`CSLibExt/Coding/LowDensityParityCheck.lean`, `ExpanderCodeDistance.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.TensorCodeRobustTestabilityDELMCore

open PNP.ResXorLinearAlgebraCore
open PNP.ABNNLTSAndCCNNTGateLowerBoundCore
open PNP.ParhamRobustInfectiousnessMH1Core

/-! ## Section 1: `𝔽₂` Toolkit -/

/-- Every vector of `𝔽₂^n` occurs in the exhaustive enumeration `allF2Vecs n`. -/
theorem mem_allF2Vecs' {n : Nat} (a : F2Vec n) : a ∈ allF2Vecs n := by
  dsimp only [allF2Vecs]
  have haux : ∀ (k : Nat) (f : Fin k → Bool),
      f ∈ PNP.TreeCPDensityCore.allFinFuns k [false, true] := by
    intro k
    induction k with
    | zero =>
        intro f
        have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
    | succ k ih =>
        intro f
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
          List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
        funext i; cases i using Fin.cases <;> rfl
  exact haux n a

/-- A Boolean property checked on the exhaustive list `allF2Vecs n` holds for every vector. -/
theorem forall_of_allF2Vecs {n : Nat} {p : F2Vec n → Bool} (h : (allF2Vecs n).all p = true)
    (x : F2Vec n) : p x = true :=
  List.all_eq_true.mp h x (mem_allF2Vecs' x)

/-- The length of a filtered `List.finRange n` is the cardinality of the matching `Finset`. -/
theorem length_filter_finRange {n : Nat} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter fun i => p i = true).card := by
  have hnd : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

/-- Hamming weight as a `Finset` cardinality. -/
theorem f2Weight_eq_card {n : Nat} (x : F2Vec n) :
    f2Weight x = (Finset.univ.filter fun i => x i = true).card :=
  length_filter_finRange x

/-- Hamming weight as a sum of indicators. -/
theorem f2Weight_eq_sum {n : Nat} (x : F2Vec n) :
    f2Weight x = Finset.univ.sum fun i => if x i = true then 1 else 0 := by
  rw [f2Weight_eq_card, Finset.card_filter]

/-- Hamming weight is at most the length. -/
theorem f2Weight_le {n : Nat} (x : F2Vec n) : f2Weight x ≤ n := by
  rw [f2Weight_eq_card]
  calc (Finset.univ.filter fun i => x i = true).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- Hamming distance as the number of disagreeing coordinates. -/
theorem hammingDist_eq_card {n : Nat} (x y : F2Vec n) :
    hammingDist x y = (Finset.univ.filter fun i => x i ≠ y i).card := by
  rw [hammingDist, f2Weight_eq_card]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  simp only [f2Add]
  cases x i <;> cases y i <;> decide

/-- Hamming distance is at most the length. -/
theorem hammingDist_le {n : Nat} (x y : F2Vec n) : hammingDist x y ≤ n :=
  f2Weight_le _

/-- Kernel membership unfolds to orthogonality against every check. -/
theorem inKer_iff {n m : Nat} (H : Fin m → F2Vec n) (x : F2Vec n) :
    inKer H x = true ↔ ∀ j, f2Dot (H j) x = false := by
  unfold inKer
  rw [List.all_eq_true]
  simp

/-- The zero vector lies in every parity-check kernel. -/
theorem inKer_zero {n m : Nat} (H : Fin m → F2Vec n) : inKer H (f2Zero n) = true :=
  (inKer_iff H _).mpr fun j => f2Dot_zero_right (H j)

/-- Parity-check kernels are closed under addition (linearity over `𝔽₂`). -/
theorem inKer_add {n m : Nat} (H : Fin m → F2Vec n) {x y : F2Vec n} (hx : inKer H x = true)
    (hy : inKer H y = true) : inKer H (f2Add x y) = true := by
  rw [inKer_iff] at hx hy ⊢
  intro j
  rw [f2Dot_add_right, hx j, hy j]
  rfl

/-! ## Section 2: Tensor Product Codes and the Product Distance Bound -/

/-- `m × k` matrices over `𝔽₂`, stored as `m` rows in `𝔽₂^k`. -/
abbrev F2Mat (m k : Nat) := Fin m → F2Vec k

/-- The `j`-th column of a matrix. -/
def colOf {m k : Nat} (M : F2Mat m k) (j : Fin k) : F2Vec m := fun i => M i j

/-- Entrywise sum of two matrices over `𝔽₂`. -/
def matAdd {m k : Nat} (M N : F2Mat m k) : F2Mat m k := fun i => f2Add (M i) (N i)

/-- Membership in the tensor code `C_A ⊗ C_B`: every row lies in `ker HB` and every column lies in
`ker HA`. -/
def tensorMem {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA) (HB : Fin rB → F2Vec mB)
    (M : F2Mat mA mB) : Bool :=
  (List.finRange mA).all (fun i => inKer HB (M i)) &&
    (List.finRange mB).all (fun j => inKer HA (colOf M j))

/-- Unfolding of `tensorMem`. -/
theorem tensorMem_iff {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA) (HB : Fin rB → F2Vec mB)
    (M : F2Mat mA mB) :
    tensorMem HA HB M = true ↔
      (∀ i, inKer HB (M i) = true) ∧ ∀ j, inKer HA (colOf M j) = true := by
  simp [tensorMem, List.all_eq_true]

/-- The tensor code is linear: it is closed under entrywise addition. -/
theorem tensorMem_add {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA) (HB : Fin rB → F2Vec mB)
    {M N : F2Mat mA mB} (hM : tensorMem HA HB M = true) (hN : tensorMem HA HB N = true) :
    tensorMem HA HB (matAdd M N) = true := by
  rw [tensorMem_iff] at hM hN ⊢
  exact ⟨fun i => inKer_add HB (hM.1 i) (hN.1 i),
    fun j => inKer_add HA (hM.2 j) (hN.2 j)⟩

/-- The outer product `x ⊗ y` with entries `x_i y_j`. -/
def outer {mA mB : Nat} (x : F2Vec mA) (y : F2Vec mB) : F2Mat mA mB := fun i j => x i && y j

/-- Outer products of codewords lie in the tensor code. -/
theorem outer_tensorMem {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA) (HB : Fin rB → F2Vec mB)
    {x : F2Vec mA} {y : F2Vec mB} (hx : inKer HA x = true) (hy : inKer HB y = true) :
    tensorMem HA HB (outer x y) = true := by
  rw [tensorMem_iff]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases hxi : x i
    · have h : outer x y i = f2Zero mB := by funext j; simp [outer, hxi, f2Zero]
      rw [h]; exact inKer_zero HB
    · have h : outer x y i = y := by funext j; simp [outer, hxi]
      rw [h]; exact hy
  · cases hyj : y j
    · have h : colOf (outer x y) j = f2Zero mA := by funext i; simp [colOf, outer, hyj, f2Zero]
      rw [h]; exact inKer_zero HA
    · have h : colOf (outer x y) j = x := by funext i; simp [colOf, outer, hyj]
      rw [h]; exact hx

/-- Total Hamming weight of a matrix. -/
def matWeight {mA mB : Nat} (M : F2Mat mA mB) : Nat :=
  Finset.univ.sum fun i => f2Weight (M i)

/-- Double counting: the weight of a matrix is also the sum of its column weights. -/
theorem matWeight_eq_sum_cols {mA mB : Nat} (M : F2Mat mA mB) :
    matWeight M = Finset.univ.sum fun j => f2Weight (colOf M j) := by
  unfold matWeight
  simp only [f2Weight_eq_sum]
  rw [Finset.sum_comm]
  rfl

/-- **Product Distance Bound (`tensor_distance_ge_mul`):** if every nonzero codeword of
`C_A = ker HA` has weight `≥ d_A` and every nonzero codeword of `C_B = ker HB` has weight `≥ d_B`,
then every nonzero tensor codeword has weight `≥ d_A · d_B`. -/
theorem tensor_distance_ge_mul {rA rB mA mB dA dB : Nat} (HA : Fin rA → F2Vec mA)
    (HB : Fin rB → F2Vec mB)
    (hA : ∀ x : F2Vec mA, inKer HA x = true → x ≠ f2Zero mA → dA ≤ f2Weight x)
    (hB : ∀ y : F2Vec mB, inKer HB y = true → y ≠ f2Zero mB → dB ≤ f2Weight y)
    (M : F2Mat mA mB) (hM : tensorMem HA HB M = true) (hne : M ≠ fun _ => f2Zero mB) :
    dA * dB ≤ matWeight M := by
  obtain ⟨hrow, hcol⟩ := (tensorMem_iff HA HB M).mp hM
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, M i₀ ≠ f2Zero mB := by
    by_contra h
    exact hne (funext fun i => by
      by_contra hi
      exact h ⟨i, hi⟩)
  let S : Finset (Fin mB) := Finset.univ.filter fun j => M i₀ j = true
  have hS : dB ≤ S.card := by
    have := hB (M i₀) (hrow i₀) hi₀
    rwa [f2Weight_eq_card] at this
  have hcolS : ∀ j ∈ S, dA ≤ f2Weight (colOf M j) := by
    intro j hj
    have hj' : M i₀ j = true := (Finset.mem_filter.mp hj).2
    refine hA _ (hcol j) ?_
    intro h0
    have := congrFun h0 i₀
    simp [colOf, f2Zero, hj'] at this
  calc dA * dB ≤ dA * S.card := Nat.mul_le_mul_left dA hS
    _ = S.card • dA := by rw [smul_eq_mul, Nat.mul_comm]
    _ ≤ S.sum fun j => f2Weight (colOf M j) := Finset.card_nsmul_le_sum S _ dA hcolS
    _ ≤ Finset.univ.sum fun j => f2Weight (colOf M j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => Nat.zero_le _
    _ = matWeight M := (matWeight_eq_sum_cols M).symm

/-! ## Section 3: Row/Column Testing, Robustness, and a Non-Robustness Witness -/

/-- Hamming distance between two matrices. -/
def matDist {mA mB : Nat} (M T : F2Mat mA mB) : Nat :=
  Finset.univ.sum fun i => hammingDist (M i) (T i)

/-- Matrix distance is the weight of the entrywise sum. -/
theorem matDist_eq_matWeight {mA mB : Nat} (M T : F2Mat mA mB) :
    matDist M T = matWeight (matAdd M T) :=
  rfl

/-- Matrix distance is also the sum of column distances. -/
theorem matDist_eq_sum_cols {mA mB : Nat} (M T : F2Mat mA mB) :
    matDist M T = Finset.univ.sum fun j => hammingDist (colOf M j) (colOf T j) := by
  rw [matDist_eq_matWeight, matWeight_eq_sum_cols]
  rfl

/-- A `foldr`-minimum is at most each listed value. -/
theorem foldr_min_le {α : Type} (f : α → Nat) (init : Nat) :
    ∀ (l : List α) (c : α), c ∈ l → l.foldr (fun c acc => min (f c) acc) init ≤ f c := by
  intro l
  induction l with
  | nil => intro c hc; cases hc
  | cons a rest ih =>
      intro c hc
      rcases List.mem_cons.mp hc with h | h
      · subst h; exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih c h)

/-- Exact Hamming distance from `x` to the code `ker H` (computed by exhaustive search). -/
def distToCode {r n : Nat} (H : Fin r → F2Vec n) (x : F2Vec n) : Nat :=
  ((allF2Vecs n).filter (inKer H)).foldr (fun c acc => min (hammingDist x c) acc) n

/-- The distance to the code is at most the distance to any codeword. -/
theorem distToCode_le {r n : Nat} (H : Fin r → F2Vec n) (x : F2Vec n) {c : F2Vec n}
    (hc : inKer H c = true) : distToCode H x ≤ hammingDist x c :=
  foldr_min_le _ _ _ c (List.mem_filter.mpr ⟨mem_allF2Vecs' c, hc⟩)

/-- Summed distance of the rows of `M` to `C_B`. -/
def rowDist {rB mA mB : Nat} (HB : Fin rB → F2Vec mB) (M : F2Mat mA mB) : Nat :=
  Finset.univ.sum fun i => distToCode HB (M i)

/-- Summed distance of the columns of `M` to `C_A`. -/
def colDist {rA mA mB : Nat} (HA : Fin rA → F2Vec mA) (M : F2Mat mA mB) : Nat :=
  Finset.univ.sum fun j => distToCode HA (colOf M j)

/-- The row test never over-rejects: `rowDist ≤ dist(M, T)` for every tensor codeword `T`. -/
theorem rowDist_le_matDist {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA)
    (HB : Fin rB → F2Vec mB) (M T : F2Mat mA mB) (hT : tensorMem HA HB T = true) :
    rowDist HB M ≤ matDist M T :=
  Finset.sum_le_sum fun i _ => distToCode_le HB (M i) (((tensorMem_iff HA HB T).mp hT).1 i)

/-- The column test never over-rejects: `colDist ≤ dist(M, T)` for every tensor codeword `T`. -/
theorem colDist_le_matDist {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA)
    (HB : Fin rB → F2Vec mB) (M T : F2Mat mA mB) (hT : tensorMem HA HB T = true) :
    colDist HA M ≤ matDist M T := by
  rw [matDist_eq_sum_cols]
  exact Finset.sum_le_sum fun j _ =>
    distToCode_le HA (colOf M j) (((tensorMem_iff HA HB T).mp hT).2 j)

/-- **Completeness of the Row/Column Tester (`row_col_tester_completeness`):** for every tensor
codeword `T`, `rowDist M + colDist M ≤ 2 · dist(M, T)`. -/
theorem row_col_tester_completeness {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA)
    (HB : Fin rB → F2Vec mB) (M T : F2Mat mA mB) (hT : tensorMem HA HB T = true) :
    rowDist HB M + colDist HA M ≤ 2 * matDist M T := by
  have h1 := rowDist_le_matDist HA HB M T hT
  have h2 := colDist_le_matDist HA HB M T hT
  omega

/-- `κ`-robustness of the tensor code: every matrix is within `(rowDist + colDist) / κ` of some
tensor codeword. -/
def IsRobustTensor {rA rB mA mB : Nat} (HA : Fin rA → F2Vec mA) (HB : Fin rB → F2Vec mB)
    (κ : Rat) : Prop :=
  ∀ M : F2Mat mA mB, ∃ T : F2Mat mA mB, tensorMem HA HB T = true ∧
    κ * (matDist M T : Rat) ≤ (rowDist HB M : Rat) + (colDist HA M : Rat)

/-- Parity checks `x_j + x_{j+1}` of the `[4, 1, 4]` repetition code. -/
def rep4Check : Fin 3 → F2Vec 4 := fun j i => decide (i.val = j.val) || decide (i.val = j.val + 1)

/-- Codewords of the repetition code are constant. -/
theorem rep4_ker_const (x : F2Vec 4) (hx : inKer rep4Check x = true) (i : Fin 4) : x i = x 0 := by
  have h : (allF2Vecs 4).all (fun x =>
      !inKer rep4Check x || (List.finRange 4).all fun i => x i == x 0) = true := by
    decide
  have hx' := forall_of_allF2Vecs h x
  rw [hx, Bool.not_true, Bool.false_or, List.all_eq_true] at hx'
  exact beq_iff_eq.mp (hx' i (List.mem_finRange i))

/-- The repetition code `[4, 1, 4]` has minimum distance `4`. -/
theorem rep4_distance (x : F2Vec 4) (hx : inKer rep4Check x = true) (hne : x ≠ f2Zero 4) :
    4 ≤ f2Weight x := by
  have h : (allF2Vecs 4).all (fun x =>
      !inKer rep4Check x || decide (x = f2Zero 4) || decide (4 ≤ f2Weight x)) = true := by
    decide
  have hx' := forall_of_allF2Vecs h x
  simp only [hx, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hx'
  rcases hx' with h0 | h4
  · exact absurd h0 hne
  · exact h4

/-- The tensor square of the repetition code has minimum distance `16 = 4 · 4`. -/
theorem rep4_tensor_distance (M : F2Mat 4 4) (hM : tensorMem rep4Check rep4Check M = true)
    (hne : M ≠ fun _ => f2Zero 4) : 16 ≤ matWeight M :=
  tensor_distance_ge_mul rep4Check rep4Check rep4_distance rep4_distance M hM hne

/-- Explicit non-robustness witness: rows `0000, 1110, 1110, 1110`. -/
def valiantMat : F2Mat 4 4 := fun i j => decide (0 < i.val ∧ j.val < 3)

/-- Row distance `3` and column distance `3` for `valiantMat`, certified by `decide`. -/
theorem valiant_row_col_dist :
    rowDist rep4Check valiantMat = 3 ∧ colDist rep4Check valiantMat = 3 := by
  decide

/-- Every tensor codeword of the repetition code is the constant matrix `0` or `J`. -/
theorem rep4_tensor_const (T : F2Mat 4 4) (hT : tensorMem rep4Check rep4Check T = true) :
    T = fun _ _ => T 0 0 := by
  obtain ⟨hrow, hcol⟩ := (tensorMem_iff rep4Check rep4Check T).mp hT
  funext i j
  rw [rep4_ker_const _ (hrow i) j]
  exact rep4_ker_const _ (hcol 0) i

/-- `valiantMat` has distance exactly `7` from the tensor code `C ⊗ C` (attained by `J`). -/
theorem valiant_tensor_dist_eq :
    (∀ T : F2Mat 4 4, tensorMem rep4Check rep4Check T = true → 7 ≤ matDist valiantMat T) ∧
    tensorMem rep4Check rep4Check (fun _ _ => true) = true ∧
    matDist valiantMat (fun _ _ => true) = 7 := by
  refine ⟨fun T hT => ?_, by decide, by decide⟩
  rw [rep4_tensor_const T hT]
  generalize T 0 0 = c
  cases c <;> decide

/-- **Sharpness of Naive Robustness (`valiant_not_robust`):** the tensor square of the `[4, 1, 4]`
repetition code is not `κ`-robust for any `κ > 6/7`: `valiantMat` has `rowDist + colDist = 6`
but distance `7` from `C ⊗ C`. -/
theorem valiant_not_robust (κ : Rat) (hκ : 6 / 7 < κ) :
    ¬ IsRobustTensor rep4Check rep4Check κ := by
  intro h
  obtain ⟨T, hT, hle⟩ := h valiantMat
  have h7 : (7 : Rat) ≤ (matDist valiantMat T : Rat) := by
    exact_mod_cast valiant_tensor_dist_eq.1 T hT
  rw [valiant_row_col_dist.1, valiant_row_col_dist.2] at hle
  push_cast at hle
  nlinarith

/-! ## Section 4: Local Tensor Codes on Square Complexes and Locally Testable CSS Codes -/

/-- A local tensor code on a square complex: bits live on `n` squares, and each of the `V` vertices
sees an `mA × mB` local view `view v a b` that must lie in `C_A ⊗ C_B`. -/
structure LocalTensorCode (n V rA rB mA mB : Nat) where
  -- Square indexed by the local coordinates `(a, b)` at vertex `v`.
  view : Fin V → Fin mA → Fin mB → Fin n
  -- Parity checks of the left base code `C_A`.
  checkA : Fin rA → F2Vec mA
  -- Parity checks of the right base code `C_B`.
  checkB : Fin rB → F2Vec mB

/-- The local view of `x` at vertex `v`. -/
def LocalTensorCode.localView {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (x : F2Vec n) (v : Fin V) : F2Mat mA mB :=
  fun a b => x (L.view v a b)

/-- The vertex test at `v` accepts when the local view lies in `C_A ⊗ C_B`. -/
def LocalTensorCode.localTest {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (x : F2Vec n) (v : Fin V) : Bool :=
  tensorMem L.checkA L.checkB (L.localView x v)

/-- Global code membership: every vertex test accepts. -/
def LocalTensorCode.mem {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (x : F2Vec n) : Bool :=
  (List.finRange V).all fun v => L.localTest x v

/-- Number of rejecting vertices. -/
def LocalTensorCode.rejections {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (x : F2Vec n) : Nat :=
  ((List.finRange V).filter fun v => !L.localTest x v).length

/-- **Locality (`localTest_depends_only_on_view`):** the test at `v` reads only the `mA · mB`
coordinates of its view. -/
theorem localTest_depends_only_on_view {n V rA rB mA mB : Nat}
    (L : LocalTensorCode n V rA rB mA mB) (x y : F2Vec n) (v : Fin V)
    (h : ∀ a b, x (L.view v a b) = y (L.view v a b)) : L.localTest x v = L.localTest y v := by
  have hv : L.localView x v = L.localView y v := by
    funext a b
    exact h a b
  simp only [LocalTensorCode.localTest, hv]

/-- **Perfect Completeness (`rejections_eq_zero_of_mem`):** codewords are rejected by no vertex. -/
theorem rejections_eq_zero_of_mem {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (x : F2Vec n) (hx : L.mem x = true) : L.rejections x = 0 := by
  unfold LocalTensorCode.rejections
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro v hv
  have := List.all_eq_true.mp hx v hv
  simp [this]

/-- A codeword is exactly a word rejected by no vertex. -/
theorem mem_iff_rejections_eq_zero {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (x : F2Vec n) : L.mem x = true ↔ L.rejections x = 0 := by
  refine ⟨rejections_eq_zero_of_mem L x, fun h => ?_⟩
  unfold LocalTensorCode.rejections at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  unfold LocalTensorCode.mem
  rw [List.all_eq_true]
  intro v hv
  have := h v hv
  simpa using this

/-- Vertex-level soundness `κ`: every word is within `(rejections / V) · n / κ` of the code. This is
the conclusion of the robustness-plus-expansion theorems for good locally testable codes. -/
def LocalTensorCode.VertexSound {n V rA rB mA mB : Nat} (L : LocalTensorCode n V rA rB mA mB)
    (κ : Rat) : Prop :=
  ∀ x : F2Vec n, ∃ c : F2Vec n, L.mem c = true ∧
    (hammingDist x c : Rat) * κ * (V : Rat) ≤ (L.rejections x : Rat) * (n : Rat)

/-- **From Vertex Soundness to `LocallyTestableCSS` (`locallyTestableCSS_of_vertex_soundness`):**
if the `Z`-checks of a CSS code split into `V` groups of `r` checks, every rejecting vertex
violates at least one check (`rej ≤ syndromeWeight`), and vertex-level soundness `κ` holds, then the
code is `κ / r`-locally testable in the sense of `LocallyTestableCSS`. -/
theorem locallyTestableCSS_of_vertex_soundness {n mX mZ d : Nat} (C : CSSCode n mX mZ)
    (V r : Nat) (hmZ : mZ = V * r) (hV : 0 < V) (hr : 0 < r) (rej : F2Vec n → Nat)
    (hrej : ∀ x, rej x ≤ syndromeWeight C.hz x) {κ : Rat} (hκ : 0 < κ)
    (hsound : ∀ x : F2Vec n, ∃ c : F2Vec n, inKer C.hz c = true ∧
      (hammingDist x c : Rat) * κ * (V : Rat) ≤ (rej x : Rat) * (n : Rat)) :
    LocallyTestableCSS C (κ / r) d where
  kappa_pos := div_pos hκ (by exact_mod_cast hr)
  mZ_pos := hmZ ▸ Nat.mul_pos hV hr
  sound := by
    intro x
    obtain ⟨c, hc, hle⟩ := hsound x
    refine ⟨c, hc, ?_⟩
    have hr' : (r : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
    have heq : (hammingDist x c : Rat) * (κ / r) * (mZ : Rat) =
        (hammingDist x c : Rat) * κ * (V : Rat) := by
      rw [hmZ]
      push_cast
      field_simp
    have hsyn : (rej x : Rat) ≤ (syndromeWeight C.hz x : Rat) := by exact_mod_cast hrej x
    have hn : (0 : Rat) ≤ (n : Rat) := Nat.cast_nonneg n
    rw [heq]
    exact le_trans hle (mul_le_mul_of_nonneg_right hsyn hn)

/-! ## Section 5: A Concrete Locally Testable CSS Family -/

/-- The ordered pair of coordinates indexed by `p : Fin (n * n)`. -/
def pairIdx (n : Nat) (p : Fin (n * n)) : Fin n × Fin n :=
  finProdFinEquiv.symm p

/-- Pairwise parity check `e_i + e_j` for the pair indexed by `p`. -/
def pairCheck (n : Nat) (p : Fin (n * n)) : F2Vec n :=
  f2Add (f2Unit n (pairIdx n p).1) (f2Unit n (pairIdx n p).2)

/-- The pairwise check evaluates to `x_i + x_j`. -/
theorem f2Dot_pairCheck {n : Nat} (p : Fin (n * n)) (x : F2Vec n) :
    f2Dot (pairCheck n p) x = xor (x (pairIdx n p).1) (x (pairIdx n p).2) := by
  rw [pairCheck, f2Dot_add_left, f2Dot_unit_left, f2Dot_unit_left]

/-- Every pairwise check has weight at most `2`. -/
theorem pairCheck_weight_le {n : Nat} (p : Fin (n * n)) : f2Weight (pairCheck n p) ≤ 2 := by
  rw [f2Weight_eq_card]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := (pairIdx n p).1)
    (b := (pairIdx n p).2))
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  simp only [pairCheck, f2Add, f2Unit] at hi'
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : i = (pairIdx n p).1
  · exact Or.inl h1
  · by_cases h2 : i = (pairIdx n p).2
    · exact Or.inr h2
    · simp [h1, h2] at hi'

/-- The classical (`mX = 0`) CSS code whose `Z`-checks are all pairwise parities `x_i + x_j`. -/
def repPairCSS (n : Nat) : CSSCode n 0 (n * n) where
  hx := fun i => Fin.elim0 i
  hz := pairCheck n
  css_ortho := fun i => Fin.elim0 i
  checkWeight := 2
  hx_ldpc := fun i => Fin.elim0 i
  hz_ldpc := pairCheck_weight_le

/-- The kernel of the pairwise checks is the repetition code `{0ⁿ, 1ⁿ}`. -/
theorem repPair_inKer_iff {n : Nat} (x : F2Vec n) :
    inKer (pairCheck n) x = true ↔ ∀ i j, x i = x j := by
  rw [inKer_iff]
  constructor
  · intro h i j
    have hp := h (finProdFinEquiv (i, j))
    rw [f2Dot_pairCheck] at hp
    simp only [pairIdx, Equiv.symm_apply_apply] at hp
    cases hi : x i <;> cases hj : x j <;> simp_all
  · intro h p
    rw [f2Dot_pairCheck, h (pairIdx n p).1 (pairIdx n p).2]
    cases x (pairIdx n p).2 <;> rfl

/-- **Exact Syndrome Count (`repPair_syndrome_eq`):** with `T` ones and `F` zeros in `x`, exactly
`T · F + F · T` ordered pairwise checks are violated. -/
theorem repPair_syndrome_eq {n : Nat} (x : F2Vec n) :
    syndromeWeight (pairCheck n) x =
      (Finset.univ.filter fun i => x i = true).card *
          (Finset.univ.filter fun i => x i = false).card +
        (Finset.univ.filter fun i => x i = false).card *
          (Finset.univ.filter fun i => x i = true).card := by
  unfold syndromeWeight
  rw [length_filter_finRange]
  let St : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  let Sf : Finset (Fin n) := Finset.univ.filter fun i => x i = false
  have hcard : (Finset.univ.filter fun p : Fin (n * n) => f2Dot (pairCheck n p) x = true).card =
      (Finset.univ.filter fun q : Fin n × Fin n => xor (x q.1) (x q.2) = true).card := by
    refine Finset.card_equiv finProdFinEquiv.symm fun p => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f2Dot_pairCheck, pairIdx]
  have hsplit : (Finset.univ.filter fun q : Fin n × Fin n => xor (x q.1) (x q.2) = true) =
      St ×ˢ Sf ∪ Sf ×ˢ St := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, St, Sf]
    cases x q.1 <;> cases x q.2 <;> decide
  have hdisj : Disjoint (St ×ˢ Sf) (Sf ×ˢ St) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, St, Sf] at hq hq'
    rw [hq.1] at hq'
    cases hq'.1
  rw [hcard, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product,
    Finset.card_product]

/-- **Concrete Locally Testable CSS Family (`repPairCSS_locallyTestable`):** for every `n ≥ 1`, the
pairwise-parity CSS code is locally testable with soundness `κ = 1`: every `x` is within
`syndromeWeight · n / mZ` of a codeword (`0ⁿ` when `x` has at most `n / 2` ones, `1ⁿ` otherwise). -/
theorem repPairCSS_locallyTestable (n : Nat) (hn : 0 < n) :
    LocallyTestableCSS (repPairCSS n) 1 n where
  kappa_pos := one_pos
  mZ_pos := Nat.mul_pos hn hn
  sound := by
    intro x
    let T := (Finset.univ.filter fun i => x i = true).card
    let F := (Finset.univ.filter fun i => x i = false).card
    have hTF : T + F = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i => x i = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hsyn : syndromeWeight (repPairCSS n).hz x = T * F + F * T := by
      show syndromeWeight (pairCheck n) x = _
      exact repPair_syndrome_eq x
    have hTF' : (T : Rat) + (F : Rat) = (n : Rat) := by exact_mod_cast hTF
    have hT0 : (0 : Rat) ≤ (T : Rat) := Nat.cast_nonneg T
    have hF0 : (0 : Rat) ≤ (F : Rat) := Nat.cast_nonneg F
    by_cases h2 : 2 * T ≤ n
    · refine ⟨f2Zero n, inKer_zero _, ?_⟩
      have hd : hammingDist x (f2Zero n) = T := by
        rw [hammingDist, f2Add_zero_right, f2Weight_eq_card]
      rw [hd, hsyn]
      have h2' : 2 * (T : Rat) ≤ (n : Rat) := by exact_mod_cast h2
      have hTleF : (T : Rat) ≤ (F : Rat) := by linarith
      have key : 0 ≤ (T : Rat) * ((F : Rat) - T) * ((T : Rat) + F) :=
        mul_nonneg (mul_nonneg hT0 (by linarith)) (by linarith)
      push_cast
      rw [← hTF']
      nlinarith [key]
    · refine ⟨fun _ => true, ?_, ?_⟩
      · rw [repPairCSS, repPair_inKer_iff]
        intro i j
        rfl
      · have hd : hammingDist x (fun _ => true) = F := by
          rw [hammingDist_eq_card]
          congr 1
          ext i
          simp
        rw [hd, hsyn]
        have h2' : (n : Rat) < 2 * (T : Rat) := by exact_mod_cast Nat.lt_of_not_le h2
        have hFleT : (F : Rat) ≤ (T : Rat) := by linarith
        have key : 0 ≤ (F : Rat) * ((T : Rat) - F) * ((T : Rat) + F) :=
          mul_nonneg (mul_nonneg hF0 (by linarith)) (by linarith)
        push_cast
        rw [← hTF']
        nlinarith [key]

/-- **`ABN '23` Clustering on the Concrete Family (`repPair_low_energy_clusters`):** for every
distribution `μ` on `𝔽₂^n` with expected normalized syndrome `≤ ε`, the `α ε n`-neighbourhood of
the repetition code `{0ⁿ, 1ⁿ}` carries mass at least `1 - 1/α`. -/
theorem repPair_low_energy_clusters (n : Nat) (hn : 0 < n) (μ : ProbF2 n) {ε α : Rat}
    (hε : 0 < ε) (hα : 0 < α)
    (henergy : expectF2 μ (fun x => (syndromeWeight (repPairCSS n).hz x : Rat) /
      ((n * n : Nat) : Rat)) ≤ ε) :
    1 - 1 / α ≤ probEvent μ (codeNeighborhood (repPairCSS n) (α * ε * (n : Rat) / 1)) :=
  abn23_low_energy_clusters_in_code_nbhd (repPairCSS_locallyTestable n hn) μ hε hα henergy

end PNP.TensorCodeRobustTestabilityDELMCore
