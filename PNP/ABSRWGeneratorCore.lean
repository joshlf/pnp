/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProofComplexityGeneratorsCore
import PNP.AC02FregeWRPBarrierCore

/-!
# ABSRW Proof-Complexity Generators: Boundary Expanders, Subspace Immunity, and `NW` Circuits

This module builds the combinatorial, algebraic, and circuit-level foundation for unconditional
proof-complexity generator lower bounds in the framework of Alekhnovich–Ben-Sasson–Razborov–Wigderson
(*FOCS 2000* / *SICOMP 2002*, *Pseudorandom Generators in Propositional Proof Complexity*),
Krajíček (2004/2011), and Razborov (*FOCS 2015*), wired directly into
`PNP.ProofComplexityGeneratorsCore` and `PNP.AC02FregeWRPBarrierCore`.

Prior-art acknowledgement: complements `cslib-frontier`
(`Logics/Propositional/Resolution/TseitinExpander.lean` and `Foundations/Combinatorics/Expander/*`),
which mechanize Tseitin graph expansion and expander graphs but do not formalize bipartite
`(r, c)`-unique-neighbor boundary expanders, proof-complexity generator `τ`-formula hardness, or
linear-versus-nonlinear Nisan–Wigderson circuit separations.

## Main Components

1. **Bipartite `(r, c)`-Boundary Expanders & Double-Counting (`Section 1`):**
   - Defines `colDegIn`, `neighbors`, `uniqueNeighbors` (the unique-neighbor boundary `∂₁(I)` of
     columns occurring in exactly one row of `I`), `HasBoundedRowWeight`, `HasExactRowWeight`,
     `IsVertexExpander`, and `IsBoundaryExpander`.
   - Proves exact double-counting `vertexExpander_to_boundaryExpander` (`|∂₁(I)| ≥ (2c_v - D)|I|`),
     unique-row extraction `uniqueNeighbor_unique_row`, and connects `DAGResolutionWidthSize.grid4Graph`
     via `grid4Incidence_uniqueNeighbors_eq_cutEdges` and `grid4Incidence_boundary_expansion`.

2. **Gauss–Jordan Subspace Immunity & Constructive `𝔽₂` Fredholm Alternative (`Section 2`):**
   - Proves that every `(r, c)`-boundary expander (`c ≥ 1`) has dual distance strictly exceeding `r`
     (`boundaryExpander_linear_independence`, `boundaryExpander_dual_distance`) and satisfies every
     subsystem of at most `r` equations (`boundaryExpander_subsys_sat`) — including for arbitrary
     `1`-sensitive nonlinear gadgets (`boundaryExpander_sensitive_subsys_sat`).
   - Proves the constructive `𝔽₂` Fredholm alternative (`f2_inconsistent_has_dual_cert`): every
     unsatisfiable linear system `A · x = b` over `𝔽₂` admits a left-kernel certificate `u` with
     `uᵀ · A = 0` and `uᵀ · b = 1`, via choice-free Gaussian elimination.

3. **Explicit `NW` Generator Circuits & Nonlinear Gadgets (`Section 3`):**
   - Constructs pure, well-formed `OracleCircuit.Circuit` implementations of `ℓ`-ary parity
     (`xorCircuit`), degree-`2` `XOR-AND` (`xorAndCircuit`), `MAJ₃` (`maj3Circuit`), and `MOD₃`
     (`mod3Circuit`), proving `mod3_and_maj3_not_f2_affine`.
   - Wires `matrixSetSystem A` into `ProofComplexityGenerators.nwCircuit` to obtain linear
     `nwXorCircuit ℓ A` (`nwXorCircuit_eval`, `nwXorCircuit_wf`, `tauFormula_nwXor_iff_no_f2_sol`)
     and nonlinear degree-`2` `nwNonlinearCircuit ℓ A k hk` using the triangular pair enumeration
     `triPair`, proving `nwNonlinearCircuit_eval` and `nwNonlinearCircuit_no_f2_linear_witness`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWGenerator

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ConstructiveKarpLipton (emptyOracle evalPure)
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt
  lookup_append_singleton_eq)
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.OracleCircuit (lookup evalGates)
open PNP.HardnessVsRandomnessNW (finsetOfNodupList finsetElems finsetElems_nodup mem_finsetElems
  finsetElems_length restrictBit nwGen finVecToWord wordToFinVec lookup_finVecToWord
  finVecToWord_length finVecToWord_wordToFinVec wordToFinVec_finVecToWord
  nodup_length_le_of_subset)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier hiding Word

/-- Binary word represented as a list of Booleans. -/
abbrev Word := List Bool

/-! ## Section 1: Bipartite `(r, c)`-Boundary Expanders and Unique-Neighbor Structure -/

/-- Number of rows in `I` that have entry `true` in column `j` of `A`. -/
def colDegIn {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) (j : Fin n) : Nat :=
  (I.filter (fun i => A i j)).length

/-- Neighborhood `N(I)`: columns of `A` incident to at least one row in `I`. -/
def neighbors {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (1 ≤ colDegIn A I j))

/-- Unique-neighbor boundary `∂₁(I)`: columns of `A` incident to exactly one row in `I`. -/
def uniqueNeighbors {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (colDegIn A I j = 1))

/-- Every row of `A` has Hamming weight at most `D`. -/
def HasBoundedRowWeight {m n : Nat} (A : F2Matrix m n) (D : Nat) : Prop :=
  ∀ i : Fin m, (rowSupport A i).length ≤ D

/-- Every row of `A` has exact Hamming weight `D`. -/
def HasExactRowWeight {m n : Nat} (A : F2Matrix m n) (D : Nat) : Prop :=
  ∀ i : Fin m, (rowSupport A i).length = D

/-- Bipartite `(r, c)`-vertex expander: every duplicate-free row set `I` of size `≤ r` has
at least `c * |I|` total neighbors. -/
def IsVertexExpander {m n : Nat} (A : F2Matrix m n) (r c : Nat) : Prop :=
  ∀ I : List (Fin m), I.Nodup → I.length ≤ r → c * I.length ≤ (neighbors A I).length

/-- Bipartite `(r, c)`-boundary expander (unique-neighbor expander): every duplicate-free row
set `I` of size `≤ r` has at least `c * |I|` unique neighbors in `∂₁(I)`. -/
def IsBoundaryExpander {m n : Nat} (A : F2Matrix m n) (r c : Nat) : Prop :=
  ∀ I : List (Fin m), I.Nodup → I.length ≤ r → c * I.length ≤ (uniqueNeighbors A I).length

/-- `rowSupport A i` is always duplicate-free. -/
theorem rowSupport_nodup {m n : Nat} (A : F2Matrix m n) (i : Fin m) :
    (rowSupport A i).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership in `rowSupport A i` coincides with `A i j = true`. -/
@[simp] theorem mem_rowSupport_iff {m n : Nat} (A : F2Matrix m n) (i : Fin m) (j : Fin n) :
    j ∈ rowSupport A i ↔ A i j = true := by
  simp only [rowSupport, List.mem_filter, List.mem_finRange, true_and]

/-- `neighbors A I` is always duplicate-free. -/
theorem neighbors_nodup {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) :
    (neighbors A I).Nodup :=
  (List.nodup_finRange n).filter _

/-- `uniqueNeighbors A I` is always duplicate-free. -/
theorem uniqueNeighbors_nodup {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) :
    (uniqueNeighbors A I).Nodup :=
  (List.nodup_finRange n).filter _

/-- `j ∈ neighbors A I` iff `1 ≤ colDegIn A I j`, equivalently `∃ i ∈ I, A i j = true`. -/
theorem mem_neighbors_iff {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) (j : Fin n) :
    j ∈ neighbors A I ↔ ∃ i ∈ I, A i j = true := by
  simp only [neighbors, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  dsimp only [colDegIn]
  constructor
  · intro h
    cases hf : I.filter (fun i => A i j) with
    | nil => rw [hf, List.length_nil] at h; omega
    | cons i _ =>
        have hmem : i ∈ I.filter (fun i => A i j) := by rw [hf]; exact List.mem_cons_self
        exact ⟨i, (List.mem_filter.mp hmem).1, (List.mem_filter.mp hmem).2⟩
  · rintro ⟨i, hi, hA⟩
    have hmem : i ∈ I.filter (fun k => A k j) := List.mem_filter.mpr ⟨hi, hA⟩
    exact List.length_pos_of_mem hmem

/-- `j ∈ uniqueNeighbors A I` iff `colDegIn A I j = 1`. -/
theorem mem_uniqueNeighbors_iff {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) (j : Fin n) :
    j ∈ uniqueNeighbors A I ↔ colDegIn A I j = 1 := by
  simp only [uniqueNeighbors, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

/-- Every unique neighbor of `I` is a neighbor of `I`. -/
theorem uniqueNeighbors_subset_neighbors {m n : Nat} (A : F2Matrix m n) (I : List (Fin m))
    {j : Fin n} (hj : j ∈ uniqueNeighbors A I) : j ∈ neighbors A I := by
  rw [mem_uniqueNeighbors_iff] at hj
  simp only [neighbors, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  omega

/-- Additive decomposition of `colDegIn` on `i :: is`. -/
theorem colDegIn_cons {m n : Nat} (A : F2Matrix m n) (i : Fin m) (is : List (Fin m))
    (j : Fin n) :
    colDegIn A (i :: is) j = (if A i j = true then 1 else 0) + colDegIn A is j := by
  dsimp only [colDegIn]
  rw [List.filter_cons]
  cases hA : A i j <;> simp [Nat.add_comm]

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_map_ite_one_eq_filter_length {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x = true then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases hp : p x <;> simp [Nat.add_comm]

private theorem sum_map_le_const_mul {α : Type} (l : List α) (f : α → Nat) (D : Nat)
    (h : ∀ x ∈ l, f x ≤ D) : (l.map f).sum ≤ D * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
      omega

/-- **Exact Incidence Double-Counting:** the sum of row weights over `I` equals the sum of
column degrees `colDegIn A I j` over all columns `j : Fin n`. -/
theorem sum_rowSupport_eq_sum_colDegIn {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) :
    (I.map (fun i => (rowSupport A i).length)).sum =
      ((List.finRange n).map (colDegIn A I)).sum := by
  induction I with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : ∀ (l : List (Fin n)), (l.map (colDegIn A [])).sum = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [colDegIn, ih]
      exact (hz (List.finRange n)).symm
  | cons i is ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcol : (List.finRange n).map (colDegIn A (i :: is)) =
          (List.finRange n).map (fun j => (if A i j = true then 1 else 0) + colDegIn A is j) :=
        List.map_congr_left fun j _ => colDegIn_cons A i is j
      rw [hcol, sum_map_add, sum_map_ite_one_eq_filter_length]
      rfl

private theorem two_mul_ge1_le_eq1_add_deg (d : Nat) :
    2 * (if 1 ≤ d then 1 else 0) ≤ (if d = 1 then 1 else 0) + d := by
  cases d with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp
      | succ k' => simp

/-- Every neighbor with degree `≥ 2` contributes at least `2` to the incidence sum, yielding
`2 * |N(I)| ≤ |∂₁(I)| + ∑_j colDegIn A I j`. -/
theorem two_mul_neighbors_le_unique_add_sum_colDeg {m n : Nat} (A : F2Matrix m n)
    (I : List (Fin m)) :
    2 * (neighbors A I).length ≤
      (uniqueNeighbors A I).length + ((List.finRange n).map (colDegIn A I)).sum := by
  have hL : (neighbors A I).length =
      ((List.finRange n).map (fun j => if 1 ≤ colDegIn A I j then 1 else 0)).sum := by
    dsimp only [neighbors]
    rw [← sum_map_ite_one_eq_filter_length]
    congr 1; apply List.map_congr_left; intro j _
    by_cases h : 1 ≤ colDegIn A I j <;> simp [h]
  have hU : (uniqueNeighbors A I).length =
      ((List.finRange n).map (fun j => if colDegIn A I j = 1 then 1 else 0)).sum := by
    dsimp only [uniqueNeighbors]
    rw [← sum_map_ite_one_eq_filter_length]
    congr 1; apply List.map_congr_left; intro j _
    by_cases h : colDegIn A I j = 1 <;> simp [h]
  rw [hL, hU, ← sum_map_add]
  suffices hgen : ∀ (l : List (Fin n)),
      2 * (l.map (fun j => if 1 ≤ colDegIn A I j then 1 else 0)).sum ≤
        (l.map (fun j => (if colDegIn A I j = 1 then 1 else 0) + colDegIn A I j)).sum from
    hgen (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (two_mul_ge1_le_eq1_add_deg (colDegIn A I j)) ih

/-- **Double-Counting Boundary-Expansion Lemma (`vertexExpander_to_boundaryExpander`):**
if every row of `A` has weight at most `D` and `A` is an `(r, c_v)`-vertex expander, then `A` is
an `(r, 2 * c_v - D)`-boundary expander. -/
theorem vertexExpander_to_boundaryExpander {m n r D cv : Nat} (A : F2Matrix m n)
    (hwt : HasBoundedRowWeight A D) (hv : IsVertexExpander A r cv) :
    IsBoundaryExpander A r (2 * cv - D) := by
  intro I hnd hlen
  have h1 := two_mul_neighbors_le_unique_add_sum_colDeg A I
  have h2 := sum_rowSupport_eq_sum_colDegIn A I
  have h3 := sum_map_le_const_mul I (fun i => (rowSupport A i).length) D (fun i _ => hwt i)
  have h4 := hv I hnd hlen
  have h5 : 2 * cv * I.length ≤ (uniqueNeighbors A I).length + D * I.length := by
    calc 2 * cv * I.length = 2 * (cv * I.length) := Nat.mul_assoc 2 cv I.length
      _ ≤ 2 * (neighbors A I).length := Nat.mul_le_mul_left 2 h4
      _ ≤ (uniqueNeighbors A I).length + ((List.finRange n).map (colDegIn A I)).sum := h1
      _ = (uniqueNeighbors A I).length + (I.map (fun i => (rowSupport A i).length)).sum := by
          rw [h2]
      _ ≤ (uniqueNeighbors A I).length + D * I.length := Nat.add_le_add_left h3 _
  rw [Nat.sub_mul]
  omega

/-- Computable finder returning the unique row `i ∈ I` incident to column `j`, if any. -/
def uniqueRowOf {m n : Nat} (A : F2Matrix m n) (I : List (Fin m)) (j : Fin n) : Option (Fin m) :=
  (I.filter (fun i => A i j)).head?

/-- **Unique-Neighbor Row Characterization:** for `j ∈ uniqueNeighbors A I`,
`uniqueRowOf A I j` returns the unique row `i₀ ∈ I` with `A i₀ j = true`, and every other
row `i ∈ I` (`i ≠ i₀`) satisfies `A i j = false`. -/
theorem uniqueNeighbor_unique_row {m n : Nat} (A : F2Matrix m n) {I : List (Fin m)}
    {j : Fin n} (hj : j ∈ uniqueNeighbors A I) :
    ∃ i₀ ∈ I, A i₀ j = true ∧ (∀ i ∈ I, i ≠ i₀ → A i j = false) ∧
      uniqueRowOf A I j = some i₀ := by
  have hdeg : (I.filter (fun i => A i j)).length = 1 := (mem_uniqueNeighbors_iff A I j).mp hj
  cases hf : I.filter (fun i => A i j) with
  | nil => rw [hf, List.length_nil] at hdeg; cases hdeg
  | cons i₀ rest =>
      rw [hf, List.length_cons] at hdeg
      have hrest : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hdeg)
      subst hrest
      have hi₀_mem : i₀ ∈ I.filter (fun i => A i j) := by rw [hf]; exact List.mem_cons_self
      obtain ⟨hi₀I, hAi₀⟩ := List.mem_filter.mp hi₀_mem
      refine ⟨i₀, hi₀I, hAi₀, fun i hi hne => ?_, ?_⟩
      · cases hAi : A i j with
        | false => rfl
        | true =>
            exfalso
            have hi_f : i ∈ I.filter (fun k => A k j) := List.mem_filter.mpr ⟨hi, hAi⟩
            rw [hf, List.mem_singleton] at hi_f
            exact hne hi_f
      · dsimp only [uniqueRowOf]; rw [hf]; rfl

/-! ### Explicit Connection to `DAGResolutionWidthSize.grid4Graph` -/

/-- Vertex–edge incidence matrix of a `TseitinGraph`: entry `(v, e)` is `true` iff edge `e`
is incident to vertex `v` (i.e., `e ∈ incEdges G v`). -/
def tseitinIncidence (G : TseitinGraph) : F2Matrix G.numV G.numE :=
  fun v e => decide ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v)

/-- Incidence matrix of the explicit 4D grid `grid4Graph m hm`. -/
def grid4Incidence (m : Nat) (hm : 2 ≤ m) :
    F2Matrix (grid4Graph m hm).numV (grid4Graph m hm).numE :=
  tseitinIncidence (grid4Graph m hm)

/-- For any `TseitinGraph`, `rowSupport (tseitinIncidence G) v` coincides with `incEdges G v`. -/
theorem rowSupport_tseitinIncidence (G : TseitinGraph) (v : Fin G.numV) :
    rowSupport (tseitinIncidence G) v = incEdges G v := by
  dsimp only [rowSupport, tseitinIncidence, incEdges]
  congr 1; funext e
  cases h1 : decide ((G.endpoints e).1 = v) <;> cases h2 : decide ((G.endpoints e).2 = v) <;>
    simp_all

/-- Every row of `grid4Incidence m hm` has Hamming weight at most `8`. -/
theorem grid4Incidence_rowWeight_le_8 (m : Nat) (hm : 2 ≤ m) :
    HasBoundedRowWeight (grid4Incidence m hm) 8 := by
  intro v
  rw [grid4Incidence, rowSupport_tseitinIncidence]
  exact grid4_maxDeg_le_8 m hm v

private theorem colDegIn_tseitinIncidence (G : TseitinGraph) {S : List (Fin G.numV)}
    (hnd : S.Nodup) (e : Fin G.numE) :
    colDegIn (tseitinIncidence G) S e =
      (if (G.endpoints e).1 ∈ S then 1 else 0) + (if (G.endpoints e).2 ∈ S then 1 else 0) := by
  have hne : (G.endpoints e).1 ≠ (G.endpoints e).2 := G.no_self_loop e
  dsimp only [colDegIn, tseitinIncidence]
  induction S with
  | nil => simp
  | cons v vs ih =>
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      have ih' := ih hvs_nd
      by_cases h1 : (G.endpoints e).1 = v
      · have h2 : (G.endpoints e).2 ≠ v := fun h => hne (h1.trans h.symm)
        have h1_nin : (G.endpoints e).1 ∉ vs := fun hm => hv_nin (h1 ▸ hm)
        have hd : decide ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v) = true :=
          decide_eq_true (Or.inl h1)
        simp only [hd, ↓reduceIte, List.length_cons, ih']
        by_cases h2vs : (G.endpoints e).2 ∈ vs <;>
          simp [h1, h2, h1_nin, h2vs] <;> omega
      · by_cases h2 : (G.endpoints e).2 = v
        · have h2_nin : (G.endpoints e).2 ∉ vs := fun hm => hv_nin (h2 ▸ hm)
          have hd : decide ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v) = true :=
            decide_eq_true (Or.inr h2)
          simp only [hd, ↓reduceIte, List.length_cons, ih']
          by_cases h1vs : (G.endpoints e).1 ∈ vs <;>
            simp [h1, h2, h2_nin, h1vs] <;> omega
        · have h1' : ¬ ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v) := fun h =>
            h.elim h1 h2
          have hd : decide ((G.endpoints e).1 = v ∨ (G.endpoints e).2 = v) = false :=
            decide_eq_false h1'
          simp only [hd, Bool.false_eq_true, ↓reduceIte, ih']
          by_cases h1vs : (G.endpoints e).1 ∈ vs <;> by_cases h2vs : (G.endpoints e).2 ∈ vs <;>
            simp [h1, h2, h1vs, h2vs]

private theorem memBool_iff_mem {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with h1 | h2
        · exact (of_decide_eq_true h1) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp h2)
      · intro h
        rcases List.mem_cons.mp h with rfl | h2
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr h2))

/-- For any loopless `TseitinGraph` and duplicate-free vertex set `S`, the unique-neighbor
boundary `uniqueNeighbors (tseitinIncidence G) S` equals `cutEdges G S`. -/
theorem tseitinIncidence_uniqueNeighbors_eq_cutEdges (G : TseitinGraph) {S : List (Fin G.numV)}
    (hnd : S.Nodup) :
    uniqueNeighbors (tseitinIncidence G) S = cutEdges G S := by
  dsimp only [uniqueNeighbors, cutEdges]
  congr 1; funext e
  rw [colDegIn_tseitinIncidence G hnd e]
  by_cases h1 : (G.endpoints e).1 ∈ S <;> by_cases h2 : (G.endpoints e).2 ∈ S
  · have hm1 : memBool (G.endpoints e).1 S = true := memBool_iff_mem.mpr h1
    have hm2 : memBool (G.endpoints e).2 S = true := memBool_iff_mem.mpr h2
    simp [h1, h2, hm1, hm2]
  · have hm1 : memBool (G.endpoints e).1 S = true := memBool_iff_mem.mpr h1
    have hm2 : memBool (G.endpoints e).2 S = false :=
      Bool.eq_false_iff.mpr fun hm => h2 (memBool_iff_mem.mp hm)
    simp [h1, h2, hm1, hm2]
  · have hm1 : memBool (G.endpoints e).1 S = false :=
      Bool.eq_false_iff.mpr fun hm => h1 (memBool_iff_mem.mp hm)
    have hm2 : memBool (G.endpoints e).2 S = true := memBool_iff_mem.mpr h2
    simp [h1, h2, hm1, hm2]
  · have hm1 : memBool (G.endpoints e).1 S = false :=
      Bool.eq_false_iff.mpr fun hm => h1 (memBool_iff_mem.mp hm)
    have hm2 : memBool (G.endpoints e).2 S = false :=
      Bool.eq_false_iff.mpr fun hm => h2 (memBool_iff_mem.mp hm)
    simp [h1, h2, hm1, hm2]

/-- **4D Grid Incidence Boundary Expansion (`grid4Incidence_boundary_expansion`):**
every balanced vertex subset `S` (`m^4 / 3 < |S| ≤ 2 * m^4 / 3`) of `grid4Graph m hm` has
unique-neighbor boundary size at least `m^3 / 9`. -/
theorem grid4Incidence_boundary_expansion (m : Nat) (hm : 2 ≤ m)
    (S : List (Fin (grid4Graph m hm).numV)) (hnd : S.Nodup)
    (hlo : m ^ 4 / 3 < S.length) (hhi : S.length ≤ 2 * m ^ 4 / 3) :
    m ^ 3 / 9 ≤ (uniqueNeighbors (grid4Incidence m hm) S).length := by
  rw [grid4Incidence, tseitinIncidence_uniqueNeighbors_eq_cutEdges _ hnd]
  exact grid4_expansion m hm S hnd hlo hhi

/-! ## Section 2: Gauss–Jordan Subspace Immunity and Constructive `𝔽₂` Fredholm Alternative -/

/-- Flip coordinate `j` of a Boolean vector `x : Fin n → Bool`. -/
def flipBit {n : Nat} (x : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  fun k => if k = j then !(x k) else x k

/-- Flipping coordinate `j` twice is the identity. -/
@[simp] theorem flipBit_flipBit {n : Nat} (x : Fin n → Bool) (j : Fin n) :
    flipBit (flipBit x j) j = x := by
  funext k
  dsimp only [flipBit]
  by_cases h : k = j
  · simp [h]
  · simp [h]

/-- `flipBit x j` leaves all coordinates `k ≠ j` unchanged. -/
theorem flipBit_ne {n : Nat} (x : Fin n → Bool) {j k : Fin n} (hne : k ≠ j) :
    flipBit x j k = x k := by
  simp [flipBit, hne]

/-- `flipBit x j` negates coordinate `j`. -/
@[simp] theorem flipBit_self {n : Nat} (x : Fin n → Bool) (j : Fin n) :
    flipBit x j j = !(x j) := by
  simp [flipBit]

private theorem foldl_xor_init_core {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init =
        xor init (l.foldl (fun acc x => xor acc (f x)) false)
  | [], init => (Bool.xor_false init).symm
  | a :: rest, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init_core f rest (xor init (f a)), foldl_xor_init_core f rest (f a),
        Bool.xor_assoc]

private theorem foldl_xor_eq_xorList {α : Type} (f : α → Bool) :
    ∀ (l : List α), l.foldl (fun acc x => xor acc (f x)) false = xorList f l
  | [] => rfl
  | a :: rest => by
      rw [List.foldl_cons, Bool.false_xor, foldl_xor_init_core, foldl_xor_eq_xorList f rest,
        xorList]

/-- `f2Dot u v` equals `xorList (fun j => u j && v j) (List.finRange k)`. -/
theorem f2Dot_eq_xorList {k : Nat} (u v : Fin k → Bool) :
    f2Dot u v = xorList (fun j => u j && v j) (List.finRange k) :=
  foldl_xor_eq_xorList (fun j => u j && v j) (List.finRange k)

private theorem xorList_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → xorList f l = xorList g l
  | [], _ => rfl
  | a :: rest, h => by
      rw [xorList, xorList, h a List.mem_cons_self,
        xorList_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem xorList_false {α : Type} {f : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = false) → xorList f l = false
  | [], _ => rfl
  | a :: rest, h => by
      rw [xorList, h a List.mem_cons_self, Bool.false_xor]
      exact xorList_false (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem xorList_add {α : Type} (f g : α → Bool) :
    ∀ (l : List α), xorList (fun x => xor (f x) (g x)) l = xor (xorList f l) (xorList g l)
  | [] => rfl
  | a :: rest => by
      rw [xorList, xorList, xorList, xorList_add f g rest]
      cases f a <;> cases g a <;> cases xorList f rest <;> cases xorList g rest <;> rfl

private theorem xorList_single_true {α : Type} [DecidableEq α] (f : α → Bool) :
    ∀ {l : List α}, l.Nodup → ∀ x ∈ l, (∀ y ∈ l, y ≠ x → f y = false) → xorList f l = f x
  | [], _, _, hx, _ => False.elim (by cases hx)
  | a :: rest, hnd, x, hx, hother => by
      obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rw [xorList]
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hrest0 : xorList f rest = false :=
          xorList_false fun y hy => hother y (List.mem_cons_of_mem x hy) (fun heq => ha_nin (heq ▸ hy))
        rw [hrest0, Bool.xor_false]
      · have hne : a ≠ x := fun heq => ha_nin (heq ▸ hx')
        rw [hother a List.mem_cons_self hne, Bool.false_xor]
        exact xorList_single_true f hrest_nd x hx' (fun y hy => hother y (List.mem_cons_of_mem a hy))

/-- Flipping coordinate `j` of `x` flips `f2Dot row x` iff `row j = true`. -/
theorem f2Dot_flipBit {n : Nat} (row x : Fin n → Bool) (j : Fin n) :
    f2Dot row (flipBit x j) = xor (f2Dot row x) (row j) := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
  have hpt : ∀ k : Fin n,
      (row k && flipBit x j k) = xor (row k && x k) (if k = j then row j else false) := by
    intro k
    dsimp only [flipBit]
    by_cases hk : k = j
    · subst hk; simp only [↓reduceIte]; cases row k <;> cases x k <;> rfl
    · simp [hk]
  have h1 : xorList (fun k => row k && flipBit x j k) (List.finRange n) =
      xorList (fun k => xor (row k && x k) (if k = j then row j else false)) (List.finRange n) :=
    xorList_congr fun k _ => hpt k
  rw [h1, xorList_add]
  congr 1
  have hs := xorList_single_true (fun k => if k = j then row j else false)
    (List.nodup_finRange n) j (List.mem_finRange j) (fun k _ hne => by simp [hne])
  simpa using hs

/-- **Linear Independence / Subspace Immunity of Boundary Expanders:**
in any `(r, c)`-boundary expander `A` with `1 ≤ c`, every nonempty duplicate-free row set `I`
of size at most `r` has nonzero `𝔽₂`-sum (some column has odd parity over `I`). -/
theorem boundaryExpander_linear_independence {m n r c : Nat} (A : F2Matrix m n)
    (hexp : IsBoundaryExpander A r c) (hc : 1 ≤ c)
    (I : List (Fin m)) (hnd : I.Nodup) (hne : I ≠ []) (hlen : I.length ≤ r) :
    ∃ j : Fin n, xorList (fun i => A i j) I = true := by
  have hpos : 0 < I.length := List.length_pos_of_ne_nil hne
  have huniq_pos : 0 < (uniqueNeighbors A I).length := by
    have h := hexp I hnd hlen
    have hc1 : 1 * I.length ≤ c * I.length := Nat.mul_le_mul_right I.length hc
    omega
  cases hu : uniqueNeighbors A I with
  | nil => rw [hu, List.length_nil] at huniq_pos; omega
  | cons j _ =>
      have hj : j ∈ uniqueNeighbors A I := by rw [hu]; exact List.mem_cons_self
      obtain ⟨i₀, hi₀I, hAi₀, hother, _⟩ := uniqueNeighbor_unique_row A hj
      refine ⟨j, ?_⟩
      rw [xorList_single_true (fun i => A i j) hnd i₀ hi₀I hother, hAi₀]

/-- **Dual Distance Lower Bound:** every nonzero vector `u` in the left kernel of an
`(r, c)`-boundary expander `A` (`1 ≤ c`) has Hamming weight strictly greater than `r`. -/
theorem boundaryExpander_dual_distance {m n r c : Nat} (A : F2Matrix m n)
    (hexp : IsBoundaryExpander A r c) (hc : 1 ≤ c) (u : Fin m → Bool)
    (hnonzero : ∃ i₀ : Fin m, u i₀ = true)
    (hker : ∀ j : Fin n, f2Dot u (fun i => A i j) = false) :
    r < ((List.finRange m).filter u).length := by
  let I := (List.finRange m).filter u
  have hnd : I.Nodup := (List.nodup_finRange m).filter u
  have hne : I ≠ [] := by
    obtain ⟨i₀, hi₀⟩ := hnonzero
    intro hnil
    have hm : i₀ ∈ I := List.mem_filter.mpr ⟨List.mem_finRange i₀, hi₀⟩
    rw [hnil] at hm; cases hm
  by_contra hle
  have hlen : I.length ≤ r := Nat.le_of_not_lt hle
  obtain ⟨j, hj⟩ := boundaryExpander_linear_independence A hexp hc I hnd hne hlen
  have hdot : f2Dot u (fun i => A i j) = xorList (fun i => A i j) I := by
    rw [f2Dot_eq_xorList]
    dsimp only [I]
    suffices hgen : ∀ (l : List (Fin m)),
        xorList (fun i => u i && A i j) l = xorList (fun i => A i j) (l.filter u) from
      hgen (List.finRange m)
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
        rw [List.filter_cons, xorList]
        cases hui : u i <;> simp [xorList, ih]
  have hk := hker j
  rw [hdot, hj] at hk
  cases hk

/-- A local Boolean gadget family `f : Fin m → (Fin n → Bool) → Bool` is **linearly sensitive**
with respect to matrix `A` if flipping seed bit `j` flips `f i x` whenever `A i j = true` and
leaves `f i x` unchanged whenever `A i j = false`. -/
def IsLinearlySensitive {m n : Nat} (A : F2Matrix m n)
    (f : Fin m → (Fin n → Bool) → Bool) : Prop :=
  ∀ (i : Fin m) (j : Fin n) (x : Fin n → Bool),
    f i (flipBit x j) = if A i j = true then !(f i x) else f i x

/-- `f2MatVec A` is linearly sensitive with respect to `A`. -/
theorem f2MatVec_isLinearlySensitive {m n : Nat} (A : F2Matrix m n) :
    IsLinearlySensitive A (fun i x => f2MatVec A x i) := by
  intro i j x
  dsimp only [f2MatVec]
  rw [f2Dot_flipBit]
  cases A i j <;> cases f2Dot (A i) x <;> rfl

/-- **ABSRW Local Satisfiability for Arbitrary 1-Sensitive Gadgets:**
in any `(r, c)`-boundary expander `A` (`1 ≤ c`) with a linearly sensitive gadget family `f`,
every subsystem of at most `r` equations `f i x = b i` (`i ∈ I`) is simultaneously satisfiable. -/
theorem boundaryExpander_sensitive_subsys_sat {m n r c : Nat} (A : F2Matrix m n)
    (hexp : IsBoundaryExpander A r c) (hc : 1 ≤ c)
    (f : Fin m → (Fin n → Bool) → Bool) (hsens : IsLinearlySensitive A f)
    (b : Fin m → Bool) :
    ∀ (I : List (Fin m)), I.Nodup → I.length ≤ r →
      ∃ x : Fin n → Bool, ∀ i ∈ I, f i x = b i := by
  intro I hnd hlen
  induction hn : I.length generalizing I with
  | zero =>
      have hnil : I = [] := List.length_eq_zero_iff.mp hn
      subst hnil
      exact ⟨fun _ => false, fun _ h => False.elim (by cases h)⟩
  | succ k ih =>
      have huniq_pos : 0 < (uniqueNeighbors A I).length := by
        have h := hexp I hnd hlen
        have hc1 : 1 * I.length ≤ c * I.length := Nat.mul_le_mul_right I.length hc
        omega
      cases hu : uniqueNeighbors A I with
      | nil => rw [hu, List.length_nil] at huniq_pos; omega
      | cons j _ =>
          have hj : j ∈ uniqueNeighbors A I := by rw [hu]; exact List.mem_cons_self
          obtain ⟨i₀, hi₀I, hAi₀, hother, _⟩ := uniqueNeighbor_unique_row A hj
          let I' := removeFirst i₀ I
          have hI'_nd : I'.Nodup := by
            have hrm : ∀ (l : List (Fin m)), l.Nodup → (removeFirst i₀ l).Nodup := by
              intro l
              induction l with
              | nil => intro _; exact List.nodup_nil
              | cons y ys ihl =>
                  intro hly
                  obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hly
                  dsimp only [removeFirst]
                  split_ifs with hy
                  · exact hys_nd
                  · refine List.nodup_cons.mpr ⟨fun hmem => hy_nin ?_, ihl hys_nd⟩
                    have hsub : ∀ z ∈ removeFirst i₀ ys, z ∈ ys := by
                      clear * -
                      induction ys with
                      | nil => intro _ h; cases h
                      | cons u us ihu =>
                          intro z hz
                          dsimp only [removeFirst] at hz
                          split_ifs at hz with hu
                          · exact List.mem_cons_of_mem u hz
                          · rcases List.mem_cons.mp hz with rfl | hz'
                            · exact List.mem_cons_self
                            · exact List.mem_cons_of_mem u (ihu z hz')
                    exact hsub y hmem
            exact hrm I hnd
          have hI'_len : I'.length = k := by
            have hrem : ∀ (l : List (Fin m)), i₀ ∈ l → (removeFirst i₀ l).length + 1 = l.length := by
              intro l
              induction l with
              | nil => intro h; cases h
              | cons y ys ihl =>
                  intro hmem
                  dsimp only [removeFirst]
                  split_ifs with hy
                  · rw [List.length_cons]
                  · rcases List.mem_cons.mp hmem with rfl | hys
                    · exact absurd rfl hy
                    · have := ihl hys; rw [List.length_cons, List.length_cons]; omega
            have := hrem I hi₀I
            dsimp only [I']
            omega
          have hI'_mem : ∀ i ∈ I, i ≠ i₀ → i ∈ I' := by
            have hrm : ∀ (l : List (Fin m)) (i : Fin m), i ∈ l → i ≠ i₀ → i ∈ removeFirst i₀ l := by
              intro l i
              induction l with
              | nil => intro h _; cases h
              | cons y ys ihl =>
                  intro hi hne
                  dsimp only [removeFirst]
                  split_ifs with hy
                  · rcases List.mem_cons.mp hi with rfl | hys
                    · exact absurd hy hne
                    · exact hys
                  · rcases List.mem_cons.mp hi with rfl | hys
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem y (ihl hys hne)
            exact fun i hi hne => hrm I i hi hne
          obtain ⟨x, hx⟩ := ih I' hI'_nd (by omega) hI'_len
          by_cases hsat0 : f i₀ x = b i₀
          · refine ⟨x, fun i hi => ?_⟩
            by_cases hie : i = i₀
            · subst hie; exact hsat0
            · exact hx i (hI'_mem i hi hie)
          · refine ⟨flipBit x j, fun i hi => ?_⟩
            by_cases hie : i = i₀
            · subst hie
              rw [hsens i j x]
              simp only [hAi₀, ↓reduceIte]
              cases hfx : f i x <;> cases hbi : b i <;> simp_all
            · rw [hsens i j x, hother i hi hie]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hx i (hI'_mem i hi hie)

/-- **Local Satisfiability of Linear Boundary-Expander Subsystems:**
for any `(r, c)`-boundary expander `A` (`1 ≤ c`), every subsystem of `≤ r` equations
`f2Dot (A i) x = b i` (`i ∈ I`) has a solution `x : Fin n → Bool`. -/
theorem boundaryExpander_subsys_sat {m n r c : Nat} (A : F2Matrix m n)
    (hexp : IsBoundaryExpander A r c) (hc : 1 ≤ c) (b : Fin m → Bool)
    (I : List (Fin m)) (hnd : I.Nodup) (hlen : I.length ≤ r) :
    ∃ x : Fin n → Bool, ∀ i ∈ I, f2Dot (A i) x = b i :=
  boundaryExpander_sensitive_subsys_sat A hexp hc (fun i x => f2MatVec A x i)
    (f2MatVec_isLinearlySensitive A) b I hnd hlen

/-! ### Constructive `𝔽₂` Fredholm Alternative (Gaussian-Elimination Dual Certificate) -/

private theorem f2Dot_succ {n : Nat} (u v : Fin (n + 1) → Bool) :
    f2Dot u v = xor (u 0 && v 0) (f2Dot (fun j : Fin n => u j.succ) (fun j : Fin n => v j.succ)) := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList, List.finRange_succ, xorList]
  congr 1
  have hmap : ∀ (l : List (Fin n)),
      xorList (fun j : Fin (n + 1) => u j && v j) (l.map Fin.succ) =
        xorList (fun j : Fin n => u j.succ && v j.succ) l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, xorList, xorList, ih]
  exact hmap (List.finRange n)

private theorem f2Dot_zero {k : Nat} (u : Fin k → Bool) :
    f2Dot u (fun _ => false) = false := by
  rw [f2Dot_eq_xorList]
  exact xorList_false fun _ _ => Bool.and_false _

private theorem f2Dot_xor_right {k : Nat} (u v w : Fin k → Bool) :
    f2Dot u (fun i => xor (v i) (w i)) = xor (f2Dot u v) (f2Dot u w) := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← xorList_add]
  exact xorList_congr fun i _ => by cases u i <;> cases v i <;> cases w i <;> rfl

private theorem f2Dot_xor_left {k : Nat} (u v w : Fin k → Bool) :
    f2Dot (fun i => xor (u i) (v i)) w = xor (f2Dot u w) (f2Dot v w) := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList, f2Dot_eq_xorList, ← xorList_add]
  exact xorList_congr fun i _ => by cases u i <;> cases v i <;> cases w i <;> rfl

private theorem f2Dot_basis_left {k : Nat} (p : Fin k) (v : Fin k → Bool) :
    f2Dot (fun i => decide (i = p)) v = v p := by
  rw [f2Dot_eq_xorList]
  have hs := xorList_single_true (fun i => decide (i = p) && v i)
    (List.nodup_finRange k) p (List.mem_finRange p) (fun i _ hne => by simp [hne])
  simpa using hs

private theorem f2Dot_const_and_right {k : Nat} (u v : Fin k → Bool) (c : Bool) :
    f2Dot u (fun i => c && v i) = (c && f2Dot u v) := by
  cases c
  · simp [f2Dot_zero]
  · simp

private theorem f2Dot_comm {k : Nat} (u v : Fin k → Bool) :
    f2Dot u v = f2Dot v u := by
  rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
  exact xorList_congr fun i _ => Bool.and_comm _ _

/-- **Constructive `𝔽₂` Fredholm Alternative (`f2_inconsistent_has_dual_cert`):**
if the linear system `A · x = b` over `𝔽₂` has no solution `x : Fin n → Bool`, then constructive
Gaussian column elimination produces a dual certificate `u : Fin m → Bool` satisfying
`uᵀ · A = 0` and `uᵀ · b = true`. -/
theorem f2_inconsistent_has_dual_cert :
    ∀ {m n : Nat} (A : F2Matrix m n) (b : Fin m → Bool),
      (∀ x : Fin n → Bool, f2MatVec A x ≠ b) →
      ∃ u : Fin m → Bool,
        (∀ j : Fin n, f2Dot u (fun i => A i j) = false) ∧ f2Dot u b = true
  | m, 0, A, b, hunsat => by
      have hne : ∃ i₀ : Fin m, b i₀ = true := by
        cases hf : (List.finRange m).find? (fun i => b i) with
        | some i₀ => exact ⟨i₀, List.find?_some hf⟩
        | none =>
            exfalso
            apply hunsat (fun j => Fin.elim0 j)
            funext i
            have hbi : b i = false := Bool.eq_false_iff.mpr fun ht =>
              List.find?_eq_none.mp hf i (List.mem_finRange i) ht
            rw [hbi]; rfl
      obtain ⟨i₀, hi₀⟩ := hne
      refine ⟨fun i => decide (i = i₀), fun j => Fin.elim0 j, ?_⟩
      rw [f2Dot_basis_left, hi₀]
  | m, n + 1, A, b, hunsat => by
      let c : Fin m → Bool := fun i => A i 0
      let A' : F2Matrix m n := fun i j => A i j.succ
      cases hpiv : (List.finRange m).find? (fun i => c i) with
      | none =>
          have hc0 : ∀ i : Fin m, c i = false := fun i =>
            Bool.eq_false_iff.mpr fun ht =>
              List.find?_eq_none.mp hpiv i (List.mem_finRange i) ht
          have hunsat' : ∀ x' : Fin n → Bool, f2MatVec A' x' ≠ b := by
            intro x' hsol
            apply hunsat (Fin.cons false x')
            funext i
            dsimp only [f2MatVec]
            rw [f2Dot_succ]
            have h0 : A i 0 = false := hc0 i
            simp only [h0, Bool.false_and, Bool.false_xor, Fin.cons_succ]
            exact congrFun hsol i
          obtain ⟨u, hker', hrhs⟩ := f2_inconsistent_has_dual_cert A' b hunsat'
          refine ⟨u, fun j => ?_, hrhs⟩
          refine Fin.cases ?_ (fun j' => hker' j') j
          have hzero : (fun i => A i 0) = (fun _ => false) := funext hc0
          rw [hzero, f2Dot_zero]
      | some p =>
          have hcp : c p = true := List.find?_some hpiv
          let A'' : F2Matrix m n := fun i j =>
            if i = p then false else if c i then xor (A' i j) (A' p j) else A' i j
          let b'' : Fin m → Bool := fun i =>
            if i = p then false else if c i then xor (b i) (b p) else b i
          have hunsat'' : ∀ x' : Fin n → Bool, f2MatVec A'' x' ≠ b'' := by
            intro x' hsol
            let x0 : Bool := xor (b p) (f2Dot (A' p) x')
            apply hunsat (Fin.cons x0 x')
            funext i
            dsimp only [f2MatVec]
            rw [f2Dot_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            by_cases hip : i = p
            · subst hip
              have hp0 : A i 0 = true := hcp
              rw [hp0, Bool.true_and]
              dsimp only [x0, A']
              cases b i <;> cases f2Dot (fun j : Fin n => A i j.succ) x' <;> rfl
            · have hi_eq := congrFun hsol i
              dsimp only [f2MatVec, A'', b''] at hi_eq
              simp only [hip, ↓reduceIte] at hi_eq
              cases hci : c i with
              | false =>
                  have ha0 : A i 0 = false := hci
                  simp only [hci, Bool.false_eq_true, ↓reduceIte] at hi_eq
                  rw [ha0, Bool.false_and, Bool.false_xor]
                  exact hi_eq
              | true =>
                  have ha0 : A i 0 = true := hci
                  simp only [hci, ↓reduceIte] at hi_eq
                  have hlin : f2Dot (fun j => xor (A' i j) (A' p j)) x' =
                      xor (f2Dot (A' i) x') (f2Dot (A' p) x') :=
                    f2Dot_xor_left (A' i) (A' p) x'
                  rw [hlin] at hi_eq
                  rw [ha0, Bool.true_and]
                  dsimp only [x0]
                  have : xor (xor (b p) (f2Dot (A' p) x')) (f2Dot (A' i) x') =
                      xor (b p) (xor (f2Dot (A' i) x') (f2Dot (A' p) x')) := by
                    cases b p <;> cases f2Dot (A' p) x' <;> cases f2Dot (A' i) x' <;> rfl
                  change xor (xor (b p) (f2Dot (A' p) x')) (f2Dot (A' i) x') = b i
                  rw [this, hi_eq]
                  cases b i <;> cases b p <;> rfl
          obtain ⟨u'', hker'', hrhs''⟩ := f2_inconsistent_has_dual_cert A'' b'' hunsat''
          let v : Fin m → Bool := fun i => if i = p then false else u'' i
          have hv_dot : ∀ (g : Fin m → Bool), g p = false → f2Dot v g = f2Dot u'' g := by
            intro g hgp
            rw [f2Dot_eq_xorList, f2Dot_eq_xorList]
            refine xorList_congr fun i _ => ?_
            dsimp only [v]
            by_cases hip : i = p
            · subst hip; simp [hgp]
            · simp [hip]
          have hv_ker : ∀ j : Fin n, f2Dot v (fun i => A'' i j) = false := fun j => by
            rw [hv_dot _ (by simp [A'']), hker'' j]
          have hv_rhs : f2Dot v b'' = true := by
            rw [hv_dot _ (by simp [b'']), hrhs'']
          let up : Bool := f2Dot v c
          let u : Fin m → Bool := fun i => if i = p then up else v i
          have hu_eq : ∀ (w : Fin m → Bool),
              f2Dot u w = xor (up && w p) (f2Dot v w) := by
            intro w
            have hdecomp : u = fun i => xor (if i = p then up else false) (v i) := by
              funext i
              dsimp only [u, v]
              by_cases hip : i = p
              · simp [hip]
              · simp [hip]
            rw [hdecomp, f2Dot_xor_left]
            congr 1
            have hterm : (fun i => if i = p then up else false) =
                (fun i => up && decide (i = p)) := by
              funext i; by_cases hip : i = p <;> simp [hip]
            rw [hterm, f2Dot_comm, f2Dot_const_and_right, f2Dot_comm, f2Dot_basis_left]
          have hv_elim : ∀ (w w'' : Fin m → Bool),
              (∀ i, w'' i = if i = p then false else if c i then xor (w i) (w p) else w i) →
              f2Dot v w'' = xor (f2Dot v w) (up && w p) := by
            intro w w'' hw''
            have hpt : ∀ i : Fin m, (v i && w'' i) = xor (v i && w i) (v i && (c i && w p)) := by
              intro i
              rw [hw'' i]
              dsimp only [v]
              by_cases hip : i = p
              · simp [hip]
              · simp only [hip, ↓reduceIte]
                cases u'' i <;> cases c i <;> cases w i <;> cases w p <;> rfl
            rw [f2Dot_eq_xorList]
            have h1 := xorList_congr (l := List.finRange m) fun i _ => hpt i
            rw [h1, xorList_add, ← f2Dot_eq_xorList, ← f2Dot_eq_xorList]
            congr 1
            have h2 : f2Dot v (fun i => c i && w p) = (w p && f2Dot v c) := by
              have hc' : (fun i => c i && w p) = (fun i => w p && c i) :=
                funext fun i => Bool.and_comm _ _
              rw [hc', f2Dot_const_and_right]
            rw [h2, Bool.and_comm]
          refine ⟨u, fun j => ?_, ?_⟩
          · refine Fin.cases ?_ (fun j' => ?_) j
            · change f2Dot u c = false
              rw [hu_eq c, hcp, Bool.and_true]
              dsimp only [up]
              exact Bool.xor_self _
            · change f2Dot u (fun i => A' i j') = false
              rw [hu_eq]
              have he := hv_elim (fun i => A' i j') (fun i => A'' i j') (fun _ => rfl)
              rw [hv_ker j'] at he
              have : xor (up && A' p j') (f2Dot v (fun i => A' i j')) =
                  xor (f2Dot v (fun i => A' i j')) (up && A' p j') := Bool.xor_comm _ _
              rw [this, ← he]
          · rw [hu_eq b]
            have he := hv_elim b b'' (fun _ => rfl)
            rw [hv_rhs] at he
            rw [Bool.xor_comm, ← he]

/-! ## Section 3: Explicit `NW` Circuits (`nwXorCircuit`, `nwNonlinearCircuit`) and Gadgets -/

/-- Append a 7-gate `XOR` subcircuit `a ⊕ b = ¬(a ∧ b) ∧ ¬(¬a ∧ ¬b)` at gate offset `base`. -/
def xor2Gates (a b base : Nat) : List OracleCircuit.Gate :=
  [ .conj a b,
    .neg base,
    .neg a,
    .neg b,
    .conj (base + 2) (base + 3),
    .neg (base + 4),
    .conj (base + 1) (base + 5) ]

/-- `xor2Gates` contains exactly `7` gates. -/
@[simp] theorem xor2Gates_length (a b base : Nat) : (xor2Gates a b base).length = 7 := rfl

/-- Every gate in `xor2Gates` is pure (oracle-free). -/
theorem xor2Gates_pure (a b base : Nat) :
    ∀ g ∈ xor2Gates a b base, isPureGate g = true := by
  intro g hg
  simp only [xor2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Exact evaluation of `xor2Gates a b acc.length` appended to accumulator `acc`. -/
theorem evalGates_xor2Gates (x acc : Word) {a b : Nat} (ha : a < acc.length) (hb : b < acc.length) :
    lookup (evalGates emptyOracle x (xor2Gates a b acc.length) acc) (acc.length + 6) =
      xor (lookup acc a) (lookup acc b) := by
  let L := acc.length
  let va := lookup acc a
  let vb := lookup acc b
  have hstep : ∀ (w : Word) (v : Bool) (i : Nat), i < w.length → lookup (w ++ [v]) i = lookup w i :=
    fun _ _ _ hi => lookup_append_left_lt hi
  have hlast : ∀ (w : Word) (v : Bool), lookup (w ++ [v]) w.length = v :=
    fun _ _ => lookup_append_singleton_eq rfl
  let w1 := acc ++ [va && vb]
  let w2 := w1 ++ [!(va && vb)]
  let w3 := w2 ++ [!va]
  let w4 := w3 ++ [!vb]
  let w5 := w4 ++ [!va && !vb]
  let w6 := w5 ++ [!(!va && !vb)]
  let w7 := w6 ++ [!(va && vb) && !(!va && !vb)]
  have hl1 : w1.length = L + 1 := by simp [w1, L]
  have hl2 : w2.length = L + 2 := by simp [w2, hl1]
  have hl3 : w3.length = L + 3 := by simp [w3, hl2]
  have hl4 : w4.length = L + 4 := by simp [w4, hl3]
  have hl5 : w5.length = L + 5 := by simp [w5, hl4]
  have hl6 : w6.length = L + 6 := by simp [w6, hl5]
  have ha1 : lookup w1 a = va := hstep acc (va && vb) a ha
  have hb1 : lookup w1 b = vb := hstep acc (va && vb) b hb
  have hg0_1 : lookup w1 L = (va && vb) := hlast acc (va && vb)
  have ha2 : lookup w2 a = va := by rw [hstep w1 _ a (by omega), ha1]
  have hb2 : lookup w2 b = vb := by rw [hstep w1 _ b (by omega), hb1]
  have hg1_2 : lookup w2 (L + 1) = !(va && vb) := by rw [← hl1]; exact hlast w1 _
  have hb3 : lookup w3 b = vb := by rw [hstep w2 _ b (by omega), hb2]
  have hg1_3 : lookup w3 (L + 1) = !(va && vb) := by rw [hstep w2 _ _ (by omega), hg1_2]
  have hg2_3 : lookup w3 (L + 2) = !va := by rw [← hl2]; exact hlast w2 _
  have hg1_4 : lookup w4 (L + 1) = !(va && vb) := by rw [hstep w3 _ _ (by omega), hg1_3]
  have hg2_4 : lookup w4 (L + 2) = !va := by rw [hstep w3 _ _ (by omega), hg2_3]
  have hg3_4 : lookup w4 (L + 3) = !vb := by rw [← hl3]; exact hlast w3 _
  have hg1_5 : lookup w5 (L + 1) = !(va && vb) := by rw [hstep w4 _ _ (by omega), hg1_4]
  have hg4_5 : lookup w5 (L + 4) = (!va && !vb) := by rw [← hl4]; exact hlast w4 _
  have hg1_6 : lookup w6 (L + 1) = !(va && vb) := by rw [hstep w5 _ _ (by omega), hg1_5]
  have hg5_6 : lookup w6 (L + 5) = !(!va && !vb) := by rw [← hl5]; exact hlast w5 _
  have hev : evalGates emptyOracle x (xor2Gates a b L) acc = w7 := by
    dsimp only [xor2Gates]
    rw [evalGates]
    change evalGates emptyOracle x
      [.neg L, .neg a, .neg b, .conj (L + 2) (L + 3), .neg (L + 4), .conj (L + 1) (L + 5)] w1 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg0_1]
    change evalGates emptyOracle x
      [.neg a, .neg b, .conj (L + 2) (L + 3), .neg (L + 4), .conj (L + 1) (L + 5)] w2 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, ha2]
    change evalGates emptyOracle x
      [.neg b, .conj (L + 2) (L + 3), .neg (L + 4), .conj (L + 1) (L + 5)] w3 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hb3]
    change evalGates emptyOracle x
      [.conj (L + 2) (L + 3), .neg (L + 4), .conj (L + 1) (L + 5)] w4 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg2_4, hg3_4]
    change evalGates emptyOracle x [.neg (L + 4), .conj (L + 1) (L + 5)] w5 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg4_5]
    change evalGates emptyOracle x [.conj (L + 1) (L + 5)] w6 = w7
    rw [evalGates]; simp only [OracleCircuit.Gate.eval, hg1_6, hg5_6]
    rfl
  change lookup (evalGates emptyOracle x (xor2Gates a b L) acc) (L + 6) = xor va vb
  rw [hev, ← hl6, hlast w6 _]
  cases va <;> cases vb <;> rfl

/-- Build the gate list computing `x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{k}` for `k + 1` inputs (chain of `xor2Gates`). -/
def xorGatesChain : Nat → List OracleCircuit.Gate
  | 0 => [.input 0]
  | k + 1 =>
      let prev := xorGatesChain k
      let pOut := prev.length - 1
      let inPos := prev.length
      prev ++ [.input (k + 1)] ++ xor2Gates pOut inPos (inPos + 1)

/-- Gate count of `xorGatesChain k` is `8 * k + 1`. -/
@[simp] theorem xorGatesChain_length (k : Nat) : (xorGatesChain k).length = 8 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [xorGatesChain, List.length_append, List.length_singleton, xor2Gates_length, ih]
      omega

/-- Every gate in `xorGatesChain k` is pure. -/
theorem xorGatesChain_pure (k : Nat) : ∀ g ∈ xorGatesChain k, isPureGate g = true := by
  induction k with
  | zero =>
      intro g hg; rw [xorGatesChain, List.mem_singleton] at hg; subst hg; rfl
  | succ k ih =>
      intro g hg
      simp only [xorGatesChain, List.mem_append, List.mem_singleton] at hg
      rcases hg with (h1 | rfl) | h2
      · exact ih g h1
      · rfl
      · exact xor2Gates_pure _ _ _ g h2

/-- Well-formedness of every gate in `xorGatesChain k` with `varCount ≥ k + 1`. -/
theorem xorGatesChain_wf (k v : Nat) (hkv : k + 1 ≤ v) :
    ∀ (i : Fin (xorGatesChain k).length), ((xorGatesChain k).get i).valid v i.val = true := by
  induction k with
  | zero =>
      intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [xorGatesChain] at this; omega
      have : i = ⟨0, Nat.one_pos⟩ := Fin.ext hi0
      subst this
      simp only [xorGatesChain, List.get_eq_getElem, List.getElem_cons_zero,
        OracleCircuit.Gate.valid, decide_eq_true_eq]
      omega
  | succ k ih =>
      intro i
      let prev := xorGatesChain k
      let cur := xorGatesChain (k + 1)
      let x2 := xor2Gates (prev.length - 1) prev.length (prev.length + 1)
      have hpL : prev.length = 8 * k + 1 := xorGatesChain_length k
      have hcurL : cur.length = 8 * (k + 1) + 1 := xorGatesChain_length (k + 1)
      have hsplit : cur = prev ++ [.input (k + 1)] ++ x2 := rfl
      have hi : i.val < 8 * (k + 1) + 1 := hcurL ▸ i.isLt
      change cur[i.val].valid v i.val = true
      by_cases h1 : i.val < prev.length
      · have hget : cur[i.val] = prev[i.val] := by
          simp only [hsplit, List.append_assoc, List.getElem_append_left h1]
        rw [hget]
        exact ih (by omega) ⟨i.val, h1⟩
      · by_cases h2 : i.val = prev.length
        · have hget : cur[i.val] = .input (k + 1) := by
            simp only [hsplit, List.append_assoc, h2, List.getElem_append_right (Nat.le_refl _),
              Nat.sub_self, List.cons_append, List.nil_append, List.getElem_cons_zero]
          rw [hget]
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]
          omega
        · have hge : prev.length + 1 ≤ i.val := by omega
          have hlt7 : i.val - (prev.length + 1) < x2.length := by
            dsimp only [x2]; rw [xor2Gates_length]; omega
          have hget : cur[i.val] = x2[i.val - (prev.length + 1)] := by
            have hl : (prev ++ [OracleCircuit.Gate.input (k + 1)]).length = prev.length + 1 := by
              simp
            have hge' : (prev ++ [OracleCircuit.Gate.input (k + 1)]).length ≤ i.val := by omega
            simp only [hsplit, List.getElem_append_right hge']
            congr 1; rw [hl]
          rw [hget]
          have hcases : i.val - (prev.length + 1) = 0 ∨ i.val - (prev.length + 1) = 1 ∨
              i.val - (prev.length + 1) = 2 ∨ i.val - (prev.length + 1) = 3 ∨
              i.val - (prev.length + 1) = 4 ∨ i.val - (prev.length + 1) = 5 ∨
              i.val - (prev.length + 1) = 6 := by
            dsimp only [x2] at hlt7; rw [xor2Gates_length] at hlt7; omega
          rcases hcases with h | h | h | h | h | h | h <;>
            simp only [h, x2, xor2Gates, List.getElem_cons_zero, List.getElem_cons_succ,
              OracleCircuit.Gate.valid, decide_eq_true_eq] <;> omega

/-- Exact evaluation of the output gate of `xorGatesChain k` on word `x`. -/
theorem evalPureAt_xorGatesChain (k : Nat) (x : Word) :
    evalPureAt (xorGatesChain k) x ((xorGatesChain k).length - 1) =
      xorList (lookup x) (List.range (k + 1)) := by
  induction k with
  | zero =>
      simp only [xorGatesChain, List.length_singleton, Nat.sub_self, evalPureAt, evalGates,
        OracleCircuit.Gate.eval, List.nil_append, List.range_succ, List.range_zero, xorList,
        Bool.xor_false]
      rfl
  | succ k ih =>
      let prev := xorGatesChain k
      let acc := evalGates emptyOracle x prev []
      have hacc_len : acc.length = prev.length := by
        dsimp only [acc]; rw [evalGates_length, List.length_nil, Nat.zero_add]
      have hpos : 0 < prev.length := by rw [xorGatesChain_length]; omega
      have hpOut_lt : prev.length - 1 < (acc ++ [lookup x (k + 1)]).length := by
        rw [List.length_append, List.length_singleton, hacc_len]; omega
      have hinPos_lt : prev.length < (acc ++ [lookup x (k + 1)]).length := by
        rw [List.length_append, List.length_singleton, hacc_len]; omega
      have hlen_ext : (acc ++ [lookup x (k + 1)]).length = prev.length + 1 := by
        rw [List.length_append, List.length_singleton, hacc_len]
      have hout_idx : (xorGatesChain (k + 1)).length - 1 = (acc ++ [lookup x (k + 1)]).length + 6 := by
        rw [xorGatesChain_length, hlen_ext, xorGatesChain_length]; omega
      unfold evalPureAt
      rw [hout_idx]
      change lookup (evalGates emptyOracle x
        (prev ++ [.input (k + 1)] ++ xor2Gates (prev.length - 1) prev.length (prev.length + 1)) [])
        ((acc ++ [lookup x (k + 1)]).length + 6) = _
      rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append]
      have hev1 : evalGates emptyOracle x [.input (k + 1)] acc = acc ++ [lookup x (k + 1)] := rfl
      change lookup (evalGates emptyOracle x
        (xor2Gates (prev.length - 1) prev.length (prev.length + 1))
        (evalGates emptyOracle x [.input (k + 1)] acc))
        ((acc ++ [lookup x (k + 1)]).length + 6) = _
      rw [hev1, ← hlen_ext, evalGates_xor2Gates x (acc ++ [lookup x (k + 1)]) hpOut_lt hinPos_lt]
      have hL : lookup (acc ++ [lookup x (k + 1)]) (prev.length - 1) =
          evalPureAt prev x (prev.length - 1) := by
        rw [lookup_append_left_lt (by rw [hacc_len]; omega)]; rfl
      have hR : lookup (acc ++ [lookup x (k + 1)]) prev.length = lookup x (k + 1) := by
        rw [← hacc_len, lookup_append_singleton_eq rfl]
      rw [hL, hR, ih]
      conv_rhs => rw [List.range_succ]
      have hxor_app : ∀ (l₁ l₂ : List Nat),
          xorList (lookup x) (l₁ ++ l₂) = xor (xorList (lookup x) l₁) (xorList (lookup x) l₂) := by
        intro l₁ l₂
        induction l₁ with
        | nil => simp [xorList]
        | cons a as iha =>
            simp only [List.cons_append, xorList, iha, Bool.xor_assoc]
      rw [hxor_app, xorList, xorList, Bool.xor_false]

/-- Explicit pure well-formed `OracleCircuit.Circuit` computing `ℓ`-ary parity
`x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{ℓ-1}` on `ℓ` Boolean inputs. -/
def xorCircuit : Nat → OracleCircuit.Circuit
  | 0 => ⟨0, [.falsum], 0⟩
  | k + 1 => ⟨k + 1, xorGatesChain k, (xorGatesChain k).length - 1⟩

/-- `xorCircuit ℓ` has `1` gate for `ℓ = 0` and `8 * (ℓ - 1) + 1` gates for `ℓ ≥ 1`. -/
theorem xorCircuit_gates_length (ℓ : Nat) :
    (xorCircuit ℓ).gates.length = if ℓ = 0 then 1 else 8 * (ℓ - 1) + 1 := by
  cases ℓ with
  | zero => rfl
  | succ k => simp [xorCircuit]

/-- `xorCircuit ℓ` is always pure (oracle-free). -/
theorem xorCircuit_pure (ℓ : Nat) : IsPureCircuit (xorCircuit ℓ) := by
  cases ℓ with
  | zero =>
      intro g hg; rw [xorCircuit, List.mem_singleton] at hg; subst hg; rfl
  | succ k => exact xorGatesChain_pure k

/-- `xorCircuit ℓ` is always well-formed. -/
theorem xorCircuit_wf (ℓ : Nat) : (xorCircuit ℓ).WellFormed := by
  cases ℓ with
  | zero =>
      refine ⟨Nat.one_pos, fun i => ?_⟩
      have hi0 : i.val = 0 := by have := i.isLt; simp [xorCircuit] at this; omega
      simp [xorCircuit, hi0, OracleCircuit.Gate.valid]
  | succ k =>
      refine ⟨by dsimp only [xorCircuit]; rw [xorGatesChain_length]; omega, fun i => ?_⟩
      exact xorGatesChain_wf k (k + 1) (Nat.le_refl _) i

/-- Exact evaluation of `xorCircuit ℓ`: computes the parity of the first `ℓ` bits of `x`. -/
theorem xorCircuit_eval_word (ℓ : Nat) (x : Word) :
    evalPure (xorCircuit ℓ) x = xorList (lookup x) (List.range ℓ) := by
  cases ℓ with
  | zero => rfl
  | succ k => exact evalPureAt_xorGatesChain k x

/-- Exact evaluation of `xorCircuit ℓ` on a `Fin ℓ → Bool` vector. -/
theorem xorCircuit_eval (ℓ : Nat) (v : Fin ℓ → Bool) :
    evalPure (xorCircuit ℓ) (finVecToWord v) = xorList v (List.finRange ℓ) := by
  rw [xorCircuit_eval_word]
  have h1 : (List.range ℓ) = (List.finRange ℓ).map Fin.val := by
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [h1]
  suffices hgen : ∀ (l : List (Fin ℓ)),
      xorList (lookup (finVecToWord v)) (l.map Fin.val) = xorList v l from
    hgen (List.finRange ℓ)
  intro l
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons, xorList, xorList, lookup_finVecToWord, ih]

/-- Convert a binary matrix `A : F2Matrix m n` into a Nisan–Wigderson set system
`Fin m → Finset (Fin n)` whose `i`-th set is the support of row `i`. -/
def matrixSetSystem {m n : Nat} (A : F2Matrix m n) : Fin m → Finset (Fin n) :=
  fun i => finsetOfNodupList (rowSupport A i) (rowSupport_nodup A i)

/-- The canonical ordered list `finsetElems (matrixSetSystem A i)` equals `rowSupport A i`. -/
theorem finsetElems_matrixSetSystem {m n : Nat} (A : F2Matrix m n) (i : Fin m) :
    finsetElems (matrixSetSystem A i) = rowSupport A i := by
  dsimp only [finsetElems, matrixSetSystem, rowSupport]
  congr 1; funext j
  have hiff : j ∈ finsetOfNodupList (rowSupport A i) (rowSupport_nodup A i) ↔ A i j = true := by
    rw [HardnessVsRandomnessNW.mem_finsetOfNodupList, mem_rowSupport_iff]
  cases hA : A i j
  · exact decide_eq_false (fun hm => by have := hiff.mp hm; rw [hA] at this; cases this)
  · exact decide_eq_true (hiff.mpr hA)

/-- Cardinality of `matrixSetSystem A i` equals `(rowSupport A i).length`. -/
theorem matrixSetSystem_card {m n : Nat} (A : F2Matrix m n) (i : Fin m) :
    (matrixSetSystem A i).card = (rowSupport A i).length := rfl

/-- **Linear `NW` Generator Circuit (`nwXorCircuit`):** instantiates
`ProofComplexityGenerators.nwCircuit` with `matrixSetSystem A` and `xorCircuit ℓ`. -/
def nwXorCircuit {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) : MultiOutputCircuit :=
  nwCircuit ℓ (matrixSetSystem A) (xorCircuit ℓ)

/-- Dimension and gate count of `nwXorCircuit ℓ A`. -/
theorem nwXorCircuit_size {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) :
    (nwXorCircuit ℓ A).inLen = n ∧
    (nwXorCircuit ℓ A).outputs.length = m ∧
    (nwXorCircuit ℓ A).gates.length = m * (xorCircuit ℓ).gates.length :=
  nwGen_circuit_size_poly ℓ (matrixSetSystem A) (xorCircuit ℓ)

/-- Relocating a pure gate produces a pure gate. -/
theorem relocGate_pure (σ : Nat → Nat) (off : Nat) (g : OracleCircuit.Gate)
    (hp : isPureGate g = true) : isPureGate (relocGate σ off g) = true := by
  cases g <;> simp [isPureGate, relocGate] at hp ⊢

/-- `nwCircuit` built from any pure base circuit `C` is oracle-free (`IsPure`). -/
theorem nwCircuit_pure {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hp : IsPureCircuit C) : (nwCircuit ℓ S C).IsPure := by
  intro g hg
  have hgen : ∀ j, ∀ g ∈ nwGates ℓ S C j, isPureGate g = true := by
    intro j
    induction j with
    | zero => intro _ h; cases h
    | succ j ih =>
        intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact ih g h1
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp h2
          exact relocGate_pure _ _ g₀ (hp g₀ hg₀)
  exact hgen m g hg

/-- `nwXorCircuit ℓ A` is always oracle-free (`IsPure`). -/
theorem nwXorCircuit_pure {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) :
    (nwXorCircuit ℓ A).IsPure :=
  nwCircuit_pure ℓ (matrixSetSystem A) (xorCircuit ℓ) (xorCircuit_pure ℓ)

/-- `nwCircuit` is well-formed whenever `C` is well-formed with `C.varCount ≤ ℓ` and every set
`S j` has cardinality at least `ℓ`. -/
theorem nwCircuit_wf {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hvar : C.varCount ≤ ℓ)
    (hcard : ∀ j : Fin m, ℓ ≤ (S j).card) : (nwCircuit ℓ S C).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hgen : ∀ (k : Nat), k ≤ m → ∀ (idx : Fin (nwGates ℓ S C k).length),
        OracleCircuit.Gate.valid d idx.val ((nwGates ℓ S C k).get idx) = true := by
      intro k
      induction k with
      | zero => intro _ idx; exact False.elim (Nat.not_lt_zero _ idx.isLt)
      | succ k ih =>
          intro hkm idx
          let gsPrev := nwGates ℓ S C k
          let gsCur := nwGates ℓ S C (k + 1)
          have hcurL : gsCur.length = (k + 1) * C.gates.length := nwGates_length ℓ S C (k + 1)
          have hi' : idx.val < (k + 1) * C.gates.length := hcurL ▸ idx.isLt
          have hpref : gsPrev.length = k * C.gates.length := nwGates_length ℓ S C k
          have hsplit : gsCur = gsPrev ++
              C.gates.map (relocGate (nwInputMap ℓ S k) (k * C.gates.length)) := rfl
          change OracleCircuit.Gate.valid d idx.val gsCur[idx.val] = true
          by_cases hlt : idx.val < gsPrev.length
          · have hget : gsCur[idx.val] = gsPrev[idx.val] := by
              simp only [hsplit, List.getElem_append_left hlt]
            rw [hget]; exact ih (Nat.le_of_lt hkm) ⟨idx.val, hlt⟩
          · have hge : gsPrev.length ≤ idx.val := Nat.le_of_not_lt hlt
            let o := idx.val - k * C.gates.length
            have ho : o < C.gates.length := by
              dsimp only [o]; rw [Nat.succ_mul] at hi'; omega
            have hget : gsCur[idx.val] =
                relocGate (nwInputMap ℓ S k) (k * C.gates.length) C.gates[o] := by
              simp only [hsplit, List.getElem_append_right hge, List.getElem_map]
              congr 1; simp [o, hpref]
            rw [hget]
            have hgv := hwf.2 ⟨o, ho⟩
            cases hgo : C.gates[o] with
            | falsum => rfl
            | verum => rfl
            | input jdx =>
                rw [hgo] at hgv
                have hidx : jdx < C.varCount := of_decide_eq_true hgv
                have hidxℓ : jdx < ℓ := Nat.lt_of_lt_of_le hidx hvar
                let elems := finsetElems (S ⟨k, hkm⟩)
                have hlt_e : jdx < (elems.map Fin.val).length := by
                  rw [List.length_map, finsetElems_length]
                  exact Nat.lt_of_lt_of_le hidxℓ (hcard ⟨k, hkm⟩)
                have hlt_e' : jdx < elems.length := by simpa using hlt_e
                have hkm' : k < m := hkm
                dsimp only [relocGate, OracleCircuit.Gate.valid, nwInputMap]
                simp only [hkm', ↓reduceDIte, hidxℓ, ↓reduceIte]
                rw [decide_eq_true_eq]
                change (elems.map Fin.val).getD jdx d < d
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_e, Option.getD_some,
                  List.getElem_map]
                exact (elems[jdx]'hlt_e').isLt
            | neg a =>
                rw [hgo] at hgv
                have ha : a < o := of_decide_eq_true hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid]
                rw [decide_eq_true_eq]; dsimp only [o] at ha; omega
            | conj a b =>
                rw [hgo] at hgv
                obtain ⟨ha, hb⟩ := of_decide_eq_true hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid]
                rw [decide_eq_true_eq]; dsimp only [o] at ha hb; omega
            | oracle is =>
                rw [hgo] at hgv
                dsimp only [relocGate, OracleCircuit.Gate.valid] at hgv ⊢
                rw [List.all_eq_true] at hgv ⊢
                intro x hx
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                have halt : a < o := of_decide_eq_true (hgv a ha)
                rw [decide_eq_true_eq]; dsimp only [o] at halt; omega
    exact hgen m (Nat.le_refl m) ⟨i, hi⟩
  · intro o ho
    dsimp only [nwCircuit] at ho ⊢
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    have hjm : j < m := List.mem_range.mp hj
    rw [nwGates_length]
    exact block_lt hjm hwf.1

/-- `nwXorCircuit ℓ A` is well-formed whenever every row of `A` has exact weight `ℓ`. -/
theorem nwXorCircuit_wf {m n : Nat} (ℓ : Nat) (A : F2Matrix m n)
    (hwt : HasExactRowWeight A ℓ) : (nwXorCircuit ℓ A).WellFormed :=
  nwCircuit_wf ℓ (matrixSetSystem A) (xorCircuit ℓ) (xorCircuit_wf ℓ)
    (by cases ℓ <;> simp [xorCircuit]) (fun j => Nat.le_of_eq (hwt j).symm)

private theorem xorList_rowSupport_eq_f2Dot {m n : Nat} (A : F2Matrix m n) (i : Fin m)
    (z : Fin n → Bool) : xorList z (rowSupport A i) = f2Dot (A i) z := by
  rw [f2Dot_eq_xorList]
  dsimp only [rowSupport]
  suffices hgen : ∀ (l : List (Fin n)),
      xorList z (l.filter (fun j => A i j)) = xorList (fun j => A i j && z j) l from
    hgen (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons j js ih =>
      rw [List.filter_cons, xorList]
      cases hA : A i j <;> simp [xorList, ih]

private theorem xorList_restrictBit_eq {n ℓ : Nat} (S : Finset (Fin n)) (hcard : S.card ≤ ℓ)
    (z : Fin n → Bool) :
    xorList (restrictBit S z : Fin ℓ → Bool) (List.finRange ℓ) = xorList z (finsetElems S) := by
  let elems := finsetElems S
  have helen : elems.length ≤ ℓ := by rw [finsetElems_length]; exact hcard
  have h1 : xorList (restrictBit S z : Fin ℓ → Bool) (List.finRange ℓ) =
      xorList (fun idx => match elems[idx]? with | some p => z p | none => false)
        (List.range ℓ) := by
    have hr : List.range ℓ = (List.finRange ℓ).map Fin.val := by
      refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [hr]
    suffices hgen : ∀ (l : List (Fin ℓ)),
        xorList (restrictBit S z : Fin ℓ → Bool) l =
          xorList (fun idx => match elems[idx]? with | some p => z p | none => false)
            (l.map Fin.val) from hgen (List.finRange ℓ)
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        rw [List.map_cons, xorList, xorList, ih]; rfl
  rw [h1]
  have hsplit : List.range ℓ = List.range elems.length ++
      (List.range (ℓ - elems.length)).map (elems.length + ·) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    by_cases hi : i < elems.length
    · rw [List.getElem_append_left (by simp; exact hi)]; simp
    · rw [List.getElem_append_right (by simp; omega)]; simp; omega
  have hxor_app : ∀ (f : Nat → Bool) (l₁ l₂ : List Nat),
      xorList f (l₁ ++ l₂) = xor (xorList f l₁) (xorList f l₂) := by
    intro f l₁ l₂
    induction l₁ with
    | nil => simp [xorList]
    | cons a as ih => simp only [List.cons_append, xorList, ih, Bool.xor_assoc]
  rw [hsplit, hxor_app]
  have htail : xorList (fun idx => match elems[idx]? with | some p => z p | none => false)
      ((List.range (ℓ - elems.length)).map (elems.length + ·)) = false := by
    refine xorList_false fun idx hidx => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hidx
    rw [List.getElem?_eq_none (by omega)]
  rw [htail, Bool.xor_false]
  suffices hgen : ∀ (xs : List (Fin n)),
      xorList (fun idx => match xs[idx]? with | some p => z p | none => false)
        (List.range xs.length) = xorList z xs from hgen elems
  intro xs
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      have hrc : List.range (ps.length + 1) = 0 :: (List.range ps.length).map (· + 1) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        cases i <;> simp
      rw [List.length_cons, hrc, xorList, List.getElem?_cons_zero, xorList]
      congr 1
      let pps := p :: ps
      have hshift : ∀ (l : List Nat),
          xorList (fun idx => match pps[idx]? with | some q => z q | none => false)
            (l.map (· + 1)) =
          xorList (fun idx => match ps[idx]? with | some q => z q | none => false) l := by
        intro l
        induction l with
        | nil => rfl
        | cons a as iha =>
            rw [List.map_cons, xorList, xorList, iha]
            dsimp only [pps]
            rw [List.getElem?_cons_succ]
      exact Eq.trans (hshift (List.range ps.length)) ih

/-- **Correctness of `nwXorCircuit`:** whenever every row of `A` has weight at most `ℓ`,
`nwXorCircuit ℓ A` computes the exact `𝔽₂` linear map `z ↦ A · z`. -/
theorem nwXorCircuit_eval {m n : Nat} (ℓ : Nat) (A : F2Matrix m n)
    (hwt : HasBoundedRowWeight A ℓ) (z : Fin n → Bool) :
    evalMulti (nwXorCircuit ℓ A) (finVecToWord z) = finVecToWord (f2MatVec A z) := by
  dsimp only [nwXorCircuit]
  rw [nwCircuit_eval ℓ (matrixSetSystem A) (xorCircuit ℓ) (xorCircuit_wf ℓ).1 z]
  congr 1
  funext i
  dsimp only [nwGen, f2MatVec]
  rw [xorCircuit_eval, xorList_restrictBit_eq (matrixSetSystem A i) (hwt i) z,
    finsetElems_matrixSetSystem, xorList_rowSupport_eq_f2Dot]

/-- **`τ`-Formula Characterization of `nwXorCircuit`:** `τ(NW_{A, ⊕})_b` is a propositional
tautology iff `A · x = b` has no solution over `𝔽₂`. -/
theorem tauFormula_nwXor_iff_no_f2_sol {m n : Nat} (ℓ : Nat) (A : F2Matrix m n)
    (hwt : HasBoundedRowWeight A ℓ) (b : Fin m → Bool) :
    FregeTautology (tauFormula (nwXorCircuit ℓ A) (finVecToWord b)) ↔
      ∀ z : Fin n → Bool, f2MatVec A z ≠ b := by
  rw [tauFormula_tautology_iff_not_in_range _ (by simp [nwXorCircuit, nwCircuit])]
  constructor
  · intro h z hz
    apply h (finVecToWord z) (finVecToWord_length z)
    rw [nwXorCircuit_eval ℓ A hwt z, hz]
  · intro h x hx hev
    have hx' : x.length = n := hx
    rw [← finVecToWord_wordToFinVec hx', nwXorCircuit_eval ℓ A hwt] at hev
    exact h _ (finVecToWord_injective hev)

/-! ### Nonlinear Gadgets (`XOR-AND`, `MAJ₃`, `MOD₃`) and Discrete Second Derivatives -/

/-- Discrete second derivative `Δ_{a, b} F(0) = F(0) ⊕ F(e_a) ⊕ F(e_b) ⊕ F(e_a ⊕ e_b)` of a
Boolean function `F : (Fin k → Bool) → Bool` along coordinates `a, b`. -/
def discreteSecondDeriv {k : Nat} (F : (Fin k → Bool) → Bool) (a b : Fin k) : Bool :=
  let z0 : Fin k → Bool := fun _ => false
  let ea : Fin k → Bool := fun j => decide (j = a)
  let eb : Fin k → Bool := fun j => decide (j = b)
  let eab : Fin k → Bool := fun j => xor (decide (j = a)) (decide (j = b))
  xor (xor (F z0) (F ea)) (xor (F eb) (F eab))

/-- Every `𝔽₂`-affine function `x ↦ c ⊕ ⟨w, x⟩` has identically zero discrete second derivative. -/
theorem discreteSecondDeriv_affine {k : Nat} (c : Bool) (w : Fin k → Bool) (a b : Fin k) :
    discreteSecondDeriv (fun x => xor c (f2Dot w x)) a b = false := by
  dsimp only [discreteSecondDeriv]
  have h0 : f2Dot w (fun _ => false) = false := f2Dot_zero w
  have ha : f2Dot w (fun j => decide (j = a)) = w a := by
    rw [f2Dot_comm, f2Dot_basis_left]
  have hb : f2Dot w (fun j => decide (j = b)) = w b := by
    rw [f2Dot_comm, f2Dot_basis_left]
  have hab : f2Dot w (fun j => xor (decide (j = a)) (decide (j = b))) = xor (w a) (w b) := by
    rw [f2Dot_xor_right, ha, hb]
  rw [h0, ha, hb, hab]
  cases c <;> cases w a <;> cases w b <;> rfl

/-- Discrete second derivative distributes over pointwise XOR of Boolean functions. -/
theorem discreteSecondDeriv_xor {k : Nat} (F G : (Fin k → Bool) → Bool) (a b : Fin k) :
    discreteSecondDeriv (fun x => xor (F x) (G x)) a b =
      xor (discreteSecondDeriv F a b) (discreteSecondDeriv G a b) := by
  dsimp only [discreteSecondDeriv]
  cases F (fun _ => false) <;> cases G (fun _ => false) <;>
    cases F (fun j => decide (j = a)) <;> cases G (fun j => decide (j = a)) <;>
    cases F (fun j => decide (j = b)) <;> cases G (fun j => decide (j = b)) <;>
    cases F (fun j => xor (decide (j = a)) (decide (j = b))) <;>
    cases G (fun j => xor (decide (j = a)) (decide (j = b))) <;> rfl

/-- Discrete second derivative of a quadratic monomial `x_p ∧ x_q` (`p < q`) at `(a, b)` (`a < b`)
equals `true` iff `(p, q) = (a, b)`. -/
theorem discreteSecondDeriv_and_pair {k : Nat} {p q a b : Fin k} (hpq : p < q) (hab : a < b) :
    discreteSecondDeriv (fun x => x p && x q) a b = decide (p = a ∧ q = b) := by
  dsimp only [discreteSecondDeriv]
  have hne_ab : a ≠ b := Fin.ne_of_lt hab
  have hne_pq : p ≠ q := Fin.ne_of_lt hpq
  by_cases hpa : p = a
  · subst hpa
    by_cases hqb : q = b
    · subst hqb
      simp [hne_ab, hne_ab.symm]
    · have hqa : q ≠ p := hne_pq.symm
      simp [hqa, hqb, hne_ab]
  · by_cases hpb : p = b
    · subst hpb
      have hqa : q ≠ a := fun h => by
        have hlt : p < a := h ▸ hpq
        have := Fin.lt_trans hab hlt
        exact Nat.lt_irrefl a.val this
      have hqb : q ≠ p := hne_pq.symm
      simp [hpa, hqa, hqb, hne_ab]
    · simp [hpa, hpb]

/-- 3-input Majority function `MAJ₃(x₀, x₁, x₂)`. -/
def maj3Fn (v : Fin 3 → Bool) : Bool :=
  (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

/-- 3-input `MOD₃` predicate (`(x₀ + x₁ + x₂) % 3 = 0`). -/
def mod3Fn (v : Fin 3 → Bool) : Bool :=
  decide (((if v 0 then 1 else 0) + (if v 1 then 1 else 0) + (if v 2 then 1 else 0)) % 3 = 0)

/-- **`MOD₂`-Immunity of `MAJ₃` and `MOD₃` (`mod3_and_maj3_not_f2_affine`):**
neither `MAJ₃` nor `MOD₃` is an `𝔽₂`-affine function of its inputs, witnessed by nonzero
discrete second derivatives at `(0, 1)`. -/
theorem mod3_and_maj3_not_f2_affine :
    (∀ (c : Bool) (w : Fin 3 → Bool), maj3Fn ≠ fun x => xor c (f2Dot w x)) ∧
    (∀ (c : Bool) (w : Fin 3 → Bool), mod3Fn ≠ fun x => xor c (f2Dot w x)) := by
  constructor
  · intro c w heq
    have h1 : discreteSecondDeriv maj3Fn 0 1 = true := by decide
    have h2 : discreteSecondDeriv (fun x => xor c (f2Dot w x)) 0 1 = false :=
      discreteSecondDeriv_affine c w 0 1
    rw [heq] at h1; rw [h1] at h2; cases h2
  · intro c w heq
    have h1 : discreteSecondDeriv mod3Fn 0 1 = true := by decide
    have h2 : discreteSecondDeriv (fun x => xor c (f2Dot w x)) 0 1 = false :=
      discreteSecondDeriv_affine c w 0 1
    rw [heq] at h1; rw [h1] at h2; cases h2

/-- Degree-`2` `2`-`XOR-AND` base circuit on `ℓ + 2` inputs computing
`x₀ ⊕ ⋯ ⊕ x_{ℓ-1} ⊕ (x_ℓ ∧ x_{ℓ+1})`. -/
def xorAndCircuit (ℓ : Nat) : OracleCircuit.Circuit :=
  let base := (xorCircuit ℓ).gates
  let bOut := (xorCircuit ℓ).output
  let p0 := base.length
  let gs := base ++ [.input ℓ, .input (ℓ + 1), .conj p0 (p0 + 1)] ++
    xor2Gates bOut (p0 + 2) (p0 + 3)
  ⟨ℓ + 2, gs, p0 + 9⟩

/-- Gate count of `xorAndCircuit ℓ` is `(xorCircuit ℓ).gates.length + 10`. -/
@[simp] theorem xorAndCircuit_gates_length (ℓ : Nat) :
    (xorAndCircuit ℓ).gates.length = (xorCircuit ℓ).gates.length + 10 := by
  simp only [xorAndCircuit, List.length_append, List.length_cons, List.length_nil, xor2Gates_length]

/-- `xorAndCircuit ℓ` is always pure (oracle-free). -/
theorem xorAndCircuit_pure (ℓ : Nat) : IsPureCircuit (xorAndCircuit ℓ) := by
  intro g hg
  simp only [xorAndCircuit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (h1 | rfl | rfl | rfl) | h2
  · exact xorCircuit_pure ℓ g h1
  · rfl
  · rfl
  · rfl
  · exact xor2Gates_pure _ _ _ g h2

/-- `xorAndCircuit ℓ` is always well-formed. -/
theorem xorAndCircuit_wf (ℓ : Nat) : (xorAndCircuit ℓ).WellFormed := by
  have hwf0 := xorCircuit_wf ℓ
  let base := (xorCircuit ℓ).gates
  let bOut := (xorCircuit ℓ).output
  let p0 := base.length
  let mid : List OracleCircuit.Gate := [.input ℓ, .input (ℓ + 1), .conj p0 (p0 + 1)]
  let x2 := xor2Gates bOut (p0 + 2) (p0 + 3)
  refine ⟨by rw [xorAndCircuit_gates_length]; dsimp only [xorAndCircuit]; omega, fun i => ?_⟩
  have hsplit : (xorAndCircuit ℓ).gates = (base ++ mid) ++ x2 := rfl
  by_cases h1 : i.val < p0
  · have hget : (xorAndCircuit ℓ).gates[i.val] = base[i.val] := by
      simp only [hsplit, List.append_assoc, List.getElem_append_left h1]
    rw [hget]
    have hv := hwf0.2 ⟨i.val, h1⟩
    have hvar_eq : (xorCircuit ℓ).varCount = ℓ := by cases ℓ <;> rfl
    cases hg : base[i.val] with
    | falsum => rfl
    | verum => rfl
    | input idx =>
        rw [hg] at hv
        dsimp only [OracleCircuit.Gate.valid] at hv
        have hidx : idx < ℓ := hvar_eq ▸ of_decide_eq_true hv
        change decide (idx < ℓ + 2) = true
        rw [decide_eq_true_eq]
        omega
    | neg a => rw [hg] at hv; exact hv
    | conj a b => rw [hg] at hv; exact hv
    | oracle is => rw [hg] at hv; exact hv
  · by_cases h2 : i.val < p0 + 3
    · have hltm : i.val - p0 < mid.length := by dsimp only [mid]; simp; omega
      have hge1 : base.length ≤ i.val := Nat.le_of_not_lt h1
      have hget : (xorAndCircuit ℓ).gates[i.val] = mid[i.val - p0] := by
        have hlt1 : i.val < (base ++ mid).length := by simp [mid, p0]; omega
        simp only [hsplit, List.getElem_append_left hlt1, List.getElem_append_right hge1]
        rfl
      rw [hget]
      have hcases : i.val - p0 = 0 ∨ i.val - p0 = 1 ∨ i.val - p0 = 2 := by omega
      rcases hcases with h | h | h
      · simp only [h, mid, List.getElem_cons_zero]
        change decide (ℓ < ℓ + 2) = true; rw [decide_eq_true_eq]; omega
      · simp only [h, mid, List.getElem_cons_succ, List.getElem_cons_zero]
        change decide (ℓ + 1 < ℓ + 2) = true; rw [decide_eq_true_eq]; omega
      · simp only [h, mid, List.getElem_cons_succ, List.getElem_cons_zero]
        change decide (p0 < i.val ∧ p0 + 1 < i.val) = true; rw [decide_eq_true_eq]; omega
    · have hl : (base ++ mid).length = p0 + 3 := by simp [mid, p0]
      have hi_lt : i.val < p0 + 10 := by
        have hgl := xorAndCircuit_gates_length ℓ
        exact (show (xorAndCircuit ℓ).gates.length = p0 + 10 from hgl) ▸ i.isLt
      have hlt7 : i.val - (p0 + 3) < x2.length := by
        dsimp only [x2]; rw [xor2Gates_length]; omega
      have hge2 : (base ++ mid).length ≤ i.val := by omega
      have hget : (xorAndCircuit ℓ).gates[i.val] = x2[i.val - (p0 + 3)] := by
        simp only [hsplit, List.getElem_append_right hge2]
        congr 1; rw [hl]
      rw [hget]
      have hbOut_lt : bOut < p0 := hwf0.1
      have hcases : i.val - (p0 + 3) = 0 ∨ i.val - (p0 + 3) = 1 ∨ i.val - (p0 + 3) = 2 ∨
          i.val - (p0 + 3) = 3 ∨ i.val - (p0 + 3) = 4 ∨ i.val - (p0 + 3) = 5 ∨
          i.val - (p0 + 3) = 6 := by
        dsimp only [x2] at hlt7; rw [xor2Gates_length] at hlt7; omega
      rcases hcases with h | h | h | h | h | h | h <;>
        simp only [h, x2, xor2Gates, List.getElem_cons_zero, List.getElem_cons_succ, xorAndCircuit,
          OracleCircuit.Gate.valid, decide_eq_true_eq] <;> omega

/-- Exact evaluation of `xorAndCircuit ℓ` on a word `x`. -/
theorem xorAndCircuit_eval_word (ℓ : Nat) (x : Word) :
    evalPure (xorAndCircuit ℓ) x =
      xor (xorList (lookup x) (List.range ℓ)) (lookup x ℓ && lookup x (ℓ + 1)) := by
  let base := (xorCircuit ℓ).gates
  let bOut := (xorCircuit ℓ).output
  let p0 := base.length
  let acc := evalGates emptyOracle x base []
  have hacc_len : acc.length = p0 := by
    dsimp only [acc, p0]; rw [evalGates_length, List.length_nil, Nat.zero_add]
  have hbOut_lt : bOut < p0 := (xorCircuit_wf ℓ).1
  unfold evalPure OracleCircuit.evaluate
  dsimp only [xorAndCircuit]
  rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates_append]
  let acc3 := acc ++ [lookup x ℓ] ++ [lookup x (ℓ + 1)] ++ [lookup x ℓ && lookup x (ℓ + 1)]
  have hev3 : evalGates emptyOracle x [.input ℓ, .input (ℓ + 1), .conj p0 (p0 + 1)] acc = acc3 := by
    simp only [evalGates, OracleCircuit.Gate.eval]
    have h1 : lookup (acc ++ [lookup x ℓ] ++ [lookup x (ℓ + 1)]) p0 = lookup x ℓ := by
      rw [lookup_append_left_lt (by simp [hacc_len]), ← hacc_len, lookup_append_singleton_eq rfl]
    have h2 : lookup (acc ++ [lookup x ℓ] ++ [lookup x (ℓ + 1)]) (p0 + 1) = lookup x (ℓ + 1) := by
      have hl : (acc ++ [lookup x ℓ]).length = p0 + 1 := by simp [hacc_len]
      rw [← hl, lookup_append_singleton_eq rfl]
    rw [h1, h2]
  have hl3 : acc3.length = p0 + 3 := by simp [acc3, hacc_len]
  have hidx : p0 + 9 = acc3.length + 6 := by omega
  change lookup (evalGates emptyOracle x (xor2Gates bOut (p0 + 2) (p0 + 3))
    (evalGates emptyOracle x [.input ℓ, .input (ℓ + 1), .conj p0 (p0 + 1)] acc)) (p0 + 9) = _
  rw [hev3, hidx, ← hl3, evalGates_xor2Gates x acc3 (by omega) (by omega)]
  have hL : lookup acc3 bOut = evalPure (xorCircuit ℓ) x := by
    dsimp only [acc3]
    rw [lookup_append_left_lt (by simp [hacc_len]; omega),
      lookup_append_left_lt (by simp [hacc_len]; omega),
      lookup_append_left_lt (by rw [hacc_len]; exact hbOut_lt)]
    rfl
  have hR : lookup acc3 (p0 + 2) = (lookup x ℓ && lookup x (ℓ + 1)) := by
    have hl2 : (acc ++ [lookup x ℓ] ++ [lookup x (ℓ + 1)]).length = p0 + 2 := by simp [hacc_len]
    dsimp only [acc3]
    rw [← hl2, lookup_append_singleton_eq rfl]
  rw [hL, hR, xorCircuit_eval_word]

/-! ### Triangular Enumeration of Pairwise Distinct Quadratic Monomials & `nwNonlinearCircuit` -/

/-- Canonical enumeration of strictly ordered pairs `(a, b)` with `a < b`:
`(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), ...`. -/
def triPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 =>
      let (a, b) := triPair k
      if a + 1 < b then (a + 1, b) else (0, b + 1)

/-- Exact triangular-number invariant for `triPair`: `a < b` and `2 * k = b * (b - 1) + 2 * a`. -/
theorem triPair_spec (k : Nat) :
    (triPair k).1 < (triPair k).2 ∧
    2 * k = (triPair k).2 * ((triPair k).2 - 1) + 2 * (triPair k).1 := by
  induction k with
  | zero => simp [triPair]
  | succ k ih =>
      obtain ⟨hlt, heq⟩ := ih
      dsimp only [triPair]
      split_ifs with h
      · refine ⟨h, ?_⟩; dsimp only; omega
      · refine ⟨Nat.zero_lt_succ _, ?_⟩
        have ha : (triPair k).1 + 1 = (triPair k).2 := by omega
        have hmul : ((triPair k).2 + 1) * (triPair k).2 =
            (triPair k).2 * ((triPair k).2 - 1) + 2 * (triPair k).2 := by
          cases hb : (triPair k).2 with
          | zero => omega
          | succ b' =>
              simp only [Nat.add_sub_cancel]
              ring
        simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.add_zero]
        omega

/-- `triPair` is injective: distinct indices produce distinct strictly ordered pairs. -/
theorem triPair_injective {k₁ k₂ : Nat} (h : triPair k₁ = triPair k₂) : k₁ = k₂ := by
  have h1 := (triPair_spec k₁).2
  have h2 := (triPair_spec k₂).2
  rw [h] at h1
  omega

/-- If `k < B * (B - 1) / 2`, then both coordinates of `triPair k` are strictly less than `B`. -/
theorem triPair_snd_lt {k B : Nat} (hk : 2 * k < B * (B - 1)) : (triPair k).2 < B := by
  have ⟨_, heq⟩ := triPair_spec k
  by_contra hge
  have hle : B ≤ (triPair k).2 := Nat.le_of_not_lt hge
  have hmul : B * (B - 1) ≤ (triPair k).2 * ((triPair k).2 - 1) :=
    Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
  omega

/-- Nonlinear row coordinate set on `n + k` variables: the support of row `i` of `A` in
`{0, ..., n - 1}` union the dedicated quadratic pair `{n + a_i, n + b_i}` in `{n, ..., n + k - 1}`. -/
def nonlinearRowList {m n : Nat} (A : F2Matrix m n) (k : Nat) (hk : 2 * m ≤ k * (k - 1))
    (i : Fin m) : List (Fin (n + k)) :=
  let p := triPair i.val
  have hlt1 : p.1 < p.2 := (triPair_spec i.val).1
  have hlt2 : p.2 < k := triPair_snd_lt (Nat.lt_of_lt_of_le (by omega) hk)
  (rowSupport A i).map (fun j => ⟨j.val, by omega⟩) ++
    [⟨n + p.1, by omega⟩, ⟨n + p.2, by omega⟩]

/-- `nonlinearRowList` is duplicate-free. -/
theorem nonlinearRowList_nodup {m n : Nat} (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) (i : Fin m) : (nonlinearRowList A k hk i).Nodup := by
  dsimp only [nonlinearRowList]
  have hlt1 : (triPair i.val).1 < (triPair i.val).2 := (triPair_spec i.val).1
  have hlt2 : (triPair i.val).2 < k :=
    triPair_snd_lt (k := i.val) (B := k) (Nat.lt_of_lt_of_le (by omega) hk)
  have hnd1 : ((rowSupport A i).map (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + k)))).Nodup :=
    (rowSupport_nodup A i).map fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)
  have hnd2 : ([⟨n + (triPair i.val).1, by omega⟩,
      ⟨n + (triPair i.val).2, by omega⟩] : List (Fin (n + k))).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton, Fin.ext_iff]
    omega
  refine List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx y hy hxy => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_cons.mp hy with rfl | hy'
  · have hval := congrArg Fin.val hxy; dsimp only at hval; omega
  · obtain rfl := List.mem_singleton.mp hy'
    have hval := congrArg Fin.val hxy; dsimp only at hval; omega

/-- Set system for the nonlinear `2`-`XOR-AND` generator over `A` and `k` auxiliary inputs. -/
def nonlinearSetSystem {m n : Nat} (A : F2Matrix m n) (k : Nat) (hk : 2 * m ≤ k * (k - 1)) :
    Fin m → Finset (Fin (n + k)) :=
  fun i => finsetOfNodupList (nonlinearRowList A k hk i) (nonlinearRowList_nodup A k hk i)

/-- `finsetElems (nonlinearSetSystem A k hk i)` equals `nonlinearRowList A k hk i` (already
strictly sorted!). -/
theorem finsetElems_nonlinearSetSystem {m n : Nat} (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) (i : Fin m) :
    finsetElems (nonlinearSetSystem A k hk i) = nonlinearRowList A k hk i := by
  have hsorted : ∀ (l₁ l₂ : List (Fin (n + k))),
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ hiff
        cases l₂ with
        | nil => rfl
        | cons y _ => exact False.elim ((hiff y).mpr List.mem_cons_self |> List.not_mem_nil)
    | cons x xs ih =>
        intro l₂ hp1 hp2 hiff
        cases l₂ with
        | nil => exact False.elim ((hiff x).mp List.mem_cons_self |> List.not_mem_nil)
        | cons y ys =>
            obtain ⟨hx_lt, hxs_p⟩ := List.pairwise_cons.mp hp1
            obtain ⟨hy_lt, hys_p⟩ := List.pairwise_cons.mp hp2
            have hxy : x = y := by
              rcases List.mem_cons.mp ((hiff x).mp List.mem_cons_self) with rfl | hx_ys
              · rfl
              · rcases List.mem_cons.mp ((hiff y).mpr List.mem_cons_self) with rfl | hy_xs
                · rfl
                · exact absurd (lt_trans (hy_lt x hx_ys) (hx_lt y hy_xs)) (lt_irrefl y)
            subst hxy
            congr 1
            refine ih ys hxs_p hys_p fun z => ?_
            have hz := hiff z
            simp only [List.mem_cons] at hz
            constructor
            · intro hzx
              rcases hz.mp (Or.inr hzx) with rfl | hzy
              · exact absurd (hx_lt z hzx) (lt_irrefl z)
              · exact hzy
            · intro hzy
              rcases hz.mpr (Or.inr hzy) with rfl | hzx
              · exact absurd (hy_lt z hzy) (lt_irrefl z)
              · exact hzx
  have hp_fin : ∀ N : Nat, (List.finRange N).Pairwise (· < ·) := by
    intro N
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [Fin.lt_def] using hab
  have hp1 : (finsetElems (nonlinearSetSystem A k hk i)).Pairwise (· < ·) :=
    (hp_fin (n + k)).filter _
  have hp2 : (nonlinearRowList A k hk i).Pairwise (· < ·) := by
    dsimp only [nonlinearRowList]
    have hlt1 : (triPair i.val).1 < (triPair i.val).2 := (triPair_spec i.val).1
    have hlt2 : (triPair i.val).2 < k := triPair_snd_lt (Nat.lt_of_lt_of_le (by omega) hk)
    have hpa : ((rowSupport A i).map (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + k)))).Pairwise
        (· < ·) := by
      have hpR : (rowSupport A i).Pairwise (· < ·) := (hp_fin n).filter _
      exact List.pairwise_map.mpr (hpR.imp fun h => h)
    have hpb : ([⟨n + (triPair i.val).1, by omega⟩,
        ⟨n + (triPair i.val).2, by omega⟩] : List (Fin (n + k))).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hy
      exact Fin.mk_lt_mk.mpr (by omega)
    refine List.pairwise_append.mpr ⟨hpa, hpb, fun x hx y hy => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Fin.mk_lt_mk.mpr (by omega)
    · obtain rfl := List.mem_singleton.mp hy'
      exact Fin.mk_lt_mk.mpr (by omega)
  refine hsorted _ _ hp1 hp2 fun x => ?_
  rw [mem_finsetElems]
  rfl

/-- **Nonlinear Degree-`2` `2`-`XOR-AND` `NW` Generator Circuit (`nwNonlinearCircuit`):**
wires `nonlinearSetSystem A k hk` and `xorAndCircuit ℓ` directly into
`ProofComplexityGenerators.nwCircuit`. -/
def nwNonlinearCircuit {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) : MultiOutputCircuit :=
  nwCircuit (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ)

/-- Dimension and gate count of `nwNonlinearCircuit`. -/
theorem nwNonlinearCircuit_size {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) :
    (nwNonlinearCircuit ℓ A k hk).inLen = n + k ∧
    (nwNonlinearCircuit ℓ A k hk).outputs.length = m ∧
    (nwNonlinearCircuit ℓ A k hk).gates.length = m * (xorAndCircuit ℓ).gates.length :=
  nwGen_circuit_size_poly (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ)

/-- `nwNonlinearCircuit` is always oracle-free (`IsPure`). -/
theorem nwNonlinearCircuit_pure {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) : (nwNonlinearCircuit ℓ A k hk).IsPure :=
  nwCircuit_pure (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) (xorAndCircuit_pure ℓ)

/-- `nwNonlinearCircuit` is well-formed whenever every row of `A` has exact weight `ℓ`. -/
theorem nwNonlinearCircuit_wf {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) (hwt : HasExactRowWeight A ℓ) :
    (nwNonlinearCircuit ℓ A k hk).WellFormed :=
  nwCircuit_wf (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) (xorAndCircuit_wf ℓ)
    (Nat.le_refl _) fun i => by
      have hc : (nonlinearSetSystem A k hk i).card = (nonlinearRowList A k hk i).length := rfl
      rw [hc]
      simp [nonlinearRowList, hwt i]

/-- Functional specification of the nonlinear `2`-`XOR-AND` generator on `z : Fin (n + k) → Bool`. -/
def nwNonlinearFn {m n : Nat} (A : F2Matrix m n) (k : Nat) (hk : 2 * m ≤ k * (k - 1))
    (z : Fin (n + k) → Bool) (i : Fin m) : Bool :=
  let p := triPair i.val
  have hlt1 : p.1 < p.2 := (triPair_spec i.val).1
  have hlt2 : p.2 < k := triPair_snd_lt (Nat.lt_of_lt_of_le (by omega) hk)
  xor (f2Dot (A i) (fun j : Fin n => z ⟨j.val, by omega⟩))
    (z ⟨n + p.1, by omega⟩ && z ⟨n + p.2, by omega⟩)

/-- **Correctness of `nwNonlinearCircuit`:** whenever every row of `A` has exact weight `ℓ`,
`nwNonlinearCircuit ℓ A k hk` computes `nwNonlinearFn A k hk` on every seed `z`. -/
theorem nwNonlinearCircuit_eval {m n : Nat} (ℓ : Nat) (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) (hwt : HasExactRowWeight A ℓ) (z : Fin (n + k) → Bool) :
    evalMulti (nwNonlinearCircuit ℓ A k hk) (finVecToWord z) =
      finVecToWord (nwNonlinearFn A k hk z) := by
  dsimp only [nwNonlinearCircuit]
  rw [nwCircuit_eval (ℓ + 2) (nonlinearSetSystem A k hk) (xorAndCircuit ℓ) (xorAndCircuit_wf ℓ).1 z]
  congr 1
  funext i
  dsimp only [nwGen, nwNonlinearFn]
  rw [xorAndCircuit_eval_word]
  let elems := finsetElems (nonlinearSetSystem A k hk i)
  have heq : elems = nonlinearRowList A k hk i := finsetElems_nonlinearSetSystem A k hk i
  let nl := nonlinearRowList A k hk i
  let w := finVecToWord (restrictBit (nonlinearSetSystem A k hk i) z : Fin (ℓ + 2) → Bool)
  have hget : ∀ idx : Nat, idx < ℓ + 2 →
      lookup w idx = match nl[idx]? with | some q => z q | none => false := by
    intro idx hidx
    dsimp only [w]
    have hlu := lookup_finVecToWord
      (restrictBit (nonlinearSetSystem A k hk i) z : Fin (ℓ + 2) → Bool) ⟨idx, hidx⟩
    rw [hlu]
    dsimp only [restrictBit]
    rw [finsetElems_nonlinearSetSystem]
    have hnl : nl = nonlinearRowList A k hk i := rfl
    rw [← hnl]
    cases nl[idx]? <;> rfl
  have hlenR : (rowSupport A i).length = ℓ := hwt i
  have hlt1 : (triPair i.val).1 < (triPair i.val).2 := (triPair_spec i.val).1
  have hlt2 : (triPair i.val).2 < k :=
    triPair_snd_lt (k := i.val) (B := k) (Nat.lt_of_lt_of_le (by omega) hk)
  have h1 : lookup w ℓ = z ⟨n + (triPair i.val).1, by omega⟩ := by
    rw [hget ℓ (by omega)]
    dsimp only [nl, nonlinearRowList]
    rw [List.getElem?_append_right (by rw [List.length_map, hlenR]), List.length_map, hlenR,
      Nat.sub_self, List.getElem?_cons_zero]
  have h2 : lookup w (ℓ + 1) = z ⟨n + (triPair i.val).2, by omega⟩ := by
    rw [hget (ℓ + 1) (by omega)]
    dsimp only [nl, nonlinearRowList]
    rw [List.getElem?_append_right (by rw [List.length_map, hlenR]; omega), List.length_map, hlenR]
    have hsub : ℓ + 1 - ℓ = 1 := by omega
    rw [hsub, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [h1, h2]
  congr 1
  have hlin : xorList (lookup w) (List.range ℓ) =
      xorList (fun j : Fin n => z ⟨j.val, by omega⟩) (rowSupport A i) := by
    let rs := rowSupport A i
    have hrw : xorList (lookup w) (List.range ℓ) =
        xorList (fun idx => match rs[idx]? with
          | some j => z ⟨j.val, by omega⟩ | none => false) (List.range ℓ) := by
      refine xorList_congr fun idx hidx => ?_
      have hlt : idx < ℓ := List.mem_range.mp hidx
      rw [hget idx (by omega)]
      dsimp only [nl, nonlinearRowList]
      rw [List.getElem?_append_left (by rw [List.length_map, hlenR]; exact hlt),
        List.getElem?_map]
      change (match Option.map (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + k))) rs[idx]? with
        | some q => z q | none => false) = _
      cases rs[idx]? <;> rfl
    rw [hrw, ← hlenR]
    suffices hgen : ∀ (xs : List (Fin n)),
        xorList (fun idx => match xs[idx]? with | some j => z ⟨j.val, by omega⟩ | none => false)
          (List.range xs.length) =
        xorList (fun j : Fin n => z ⟨j.val, by omega⟩) xs from hgen rs
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
        have hrc : List.range (as.length + 1) = 0 :: (List.range as.length).map (· + 1) := by
          refine List.ext_getElem (by simp) fun t h1 h2 => ?_
          cases t <;> simp
        rw [List.length_cons, hrc, xorList, List.getElem?_cons_zero, xorList]
        congr 1
        let aas := a :: as
        have hsh : ∀ (l : List Nat),
            xorList (fun idx => match aas[idx]? with
              | some j => z ⟨j.val, by omega⟩ | none => false) (l.map (· + 1)) =
            xorList (fun idx => match as[idx]? with
              | some j => z ⟨j.val, by omega⟩ | none => false) l := by
          intro l
          induction l with
          | nil => rfl
          | cons t ts iht =>
              rw [List.map_cons, xorList, xorList, iht]
              dsimp only [aas]
              rw [List.getElem?_cons_succ]
        exact Eq.trans (hsh (List.range as.length)) ih
  rw [hlin, xorList_rowSupport_eq_f2Dot]

/-- **Immunity of `nwNonlinearFn` Against Pure `𝔽₂`-Linear Parity-Sum Witnesses:**
for ANY nonempty row combination `u : Fin m → Bool`, the parity sum
`z ↦ ⨁_{i : u i} nwNonlinearFn A k hk z i` is NOT an `𝔽₂`-affine (nor constant) function of `z`,
proving that pure `𝔽₂`-linear Gaussian elimination over output equations fails unconditionally. -/
theorem nwNonlinearFn_no_f2_linear_witness {m n : Nat} (A : F2Matrix m n) (k : Nat)
    (hk : 2 * m ≤ k * (k - 1)) (u : Fin m → Bool) (hnonzero : ∃ i₀ : Fin m, u i₀ = true) :
    ∀ (c : Bool) (w : Fin (n + k) → Bool),
      (fun z => f2Dot u (nwNonlinearFn A k hk z)) ≠ (fun z => xor c (f2Dot w z)) := by
  intro c w heq
  obtain ⟨i₀, hi₀⟩ := hnonzero
  let p0 := triPair i₀.val
  have hp0_1 : p0.1 < p0.2 := (triPair_spec i₀.val).1
  have hp0_2 : p0.2 < k := triPair_snd_lt (Nat.lt_of_lt_of_le (by omega) hk)
  let fa : Fin (n + k) := ⟨n + p0.1, by omega⟩
  let fb : Fin (n + k) := ⟨n + p0.2, by omega⟩
  have hfab : fa < fb := Fin.mk_lt_mk.mpr (by omega)
  have hderiv_rhs : discreteSecondDeriv (fun z => xor c (f2Dot w z)) fa fb = false :=
    discreteSecondDeriv_affine c w fa fb
  have hderiv_lhs : discreteSecondDeriv (fun z => f2Dot u (nwNonlinearFn A k hk z)) fa fb = true := by
    have hdot_eq : ∀ z, f2Dot u (nwNonlinearFn A k hk z) =
        xorList (fun i => u i && nwNonlinearFn A k hk z i) (List.finRange m) :=
      fun z => f2Dot_eq_xorList u (nwNonlinearFn A k hk z)
    have hfun : (fun z => f2Dot u (nwNonlinearFn A k hk z)) =
        (fun z => xorList (fun i => u i && nwNonlinearFn A k hk z i) (List.finRange m)) :=
      funext hdot_eq
    rw [hfun]
    have hdist : ∀ (l : List (Fin m)),
        discreteSecondDeriv (fun z => xorList (fun i => u i && nwNonlinearFn A k hk z i) l) fa fb =
          xorList (fun i => discreteSecondDeriv (fun z => u i && nwNonlinearFn A k hk z i) fa fb) l := by
      intro l
      induction l with
      | nil => rfl
      | cons i is ih =>
          have hstep : (fun z => xorList (fun j => u j && nwNonlinearFn A k hk z j) (i :: is)) =
              (fun z => xor (u i && nwNonlinearFn A k hk z i)
                (xorList (fun j => u j && nwNonlinearFn A k hk z j) is)) := rfl
          rw [hstep, discreteSecondDeriv_xor, ih, xorList]
    rw [hdist]
    have hterm : ∀ i : Fin m,
        discreteSecondDeriv (fun z => u i && nwNonlinearFn A k hk z i) fa fb =
          if i = i₀ then true else false := by
      intro i
      cases hui : u i with
      | false =>
          have hne : i ≠ i₀ := fun h => by rw [h, hi₀] at hui; cases hui
          simp only [hne, ↓reduceIte, Bool.false_and]
          rfl
      | true =>
          simp only [Bool.true_and]
          let pi := triPair i.val
          have hpi1 : pi.1 < pi.2 := (triPair_spec i.val).1
          have hpi2 : pi.2 < k := triPair_snd_lt (Nat.lt_of_lt_of_le (by omega) hk)
          let pa : Fin (n + k) := ⟨n + pi.1, by omega⟩
          let pb : Fin (n + k) := ⟨n + pi.2, by omega⟩
          have hpab : pa < pb := Fin.mk_lt_mk.mpr (by omega)
          have hrow_lin : discreteSecondDeriv
              (fun z : Fin (n + k) → Bool => f2Dot (A i) (fun j : Fin n => z ⟨j.val, by omega⟩))
              fa fb = false := by
            let w' : Fin (n + k) → Bool := fun t => if ht : t.val < n then A i ⟨t.val, ht⟩ else false
            have hlin_eq : ∀ z : Fin (n + k) → Bool,
                f2Dot (A i) (fun j : Fin n => z ⟨j.val, by omega⟩) = xor false (f2Dot w' z) := by
              intro z
              rw [Bool.false_xor, f2Dot_eq_xorList, f2Dot_eq_xorList]
              have hsplit : List.finRange (n + k) =
                  (List.finRange n).map (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + k))) ++
                  (List.finRange k).map (fun t : Fin k => (⟨n + t.val, by omega⟩ : Fin (n + k))) := by
                refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
                by_cases hlt : idx < n
                · rw [List.getElem_append_left (by simp; exact hlt)]; simp
                · rw [List.getElem_append_right (by simp; omega)]; simp; omega
              have hxor_app : ∀ (f : Fin (n + k) → Bool) (l₁ l₂ : List (Fin (n + k))),
                  xorList f (l₁ ++ l₂) = xor (xorList f l₁) (xorList f l₂) := by
                intro f l₁ l₂
                induction l₁ with
                | nil => simp [xorList]
                | cons a as ih => simp only [List.cons_append, xorList, ih, Bool.xor_assoc]
              rw [hsplit, hxor_app]
              have htail0 : xorList (fun j => w' j && z j)
                  ((List.finRange k).map (fun t : Fin k => (⟨n + t.val, by omega⟩ : Fin (n + k)))) =
                  false := by
                refine xorList_false fun x hx => ?_
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
                dsimp only [w']; simp [Nat.not_lt.mpr (Nat.le_add_right n t.val)]
              rw [htail0, Bool.xor_false]
              suffices hmap : ∀ (l : List (Fin n)),
                  xorList (fun j => A i j && z ⟨j.val, by omega⟩) l =
                  xorList (fun j => w' j && z j)
                    (l.map (fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + k)))) from
                hmap (List.finRange n)
              intro l
              induction l with
              | nil => rfl
              | cons j js ih =>
                  rw [List.map_cons, xorList, xorList, ih]
                  dsimp only [w']; simp [j.isLt]
            have hfn : (fun z : Fin (n + k) → Bool =>
                f2Dot (A i) (fun j : Fin n => z ⟨j.val, by omega⟩)) =
                (fun z => xor false (f2Dot w' z)) := funext hlin_eq
            rw [hfn]
            exact discreteSecondDeriv_affine false w' fa fb
          have hfn_i : (fun z => nwNonlinearFn A k hk z i) =
              (fun z => xor (f2Dot (A i) (fun j : Fin n => z ⟨j.val, by omega⟩)) (z pa && z pb)) := rfl
          rw [hfn_i, discreteSecondDeriv_xor, hrow_lin, Bool.false_xor,
            discreteSecondDeriv_and_pair hpab hfab]
          by_cases hii : i = i₀
          · subst hii; simp [pa, pb, fa, fb, pi, p0]
          · simp only [hii, ↓reduceIte]
            refine decide_eq_false fun hpair => hii ?_
            have h1 : pi.1 = p0.1 := by
              have hv := congrArg Fin.val hpair.1; dsimp only [pa, fa] at hv; omega
            have h2 : pi.2 = p0.2 := by
              have hv := congrArg Fin.val hpair.2; dsimp only [pb, fb] at hv; omega
            exact Fin.ext (triPair_injective (Prod.ext h1 h2))
    have hcongr := xorList_congr (l := List.finRange m) fun i _ => hterm i
    rw [hcongr]
    have hs := xorList_single_true (fun i => if i = i₀ then true else false)
      (List.nodup_finRange m) i₀ (List.mem_finRange i₀) (fun i _ hne => by simp [hne])
    simpa using hs
  rw [heq] at hderiv_lhs
  rw [hderiv_lhs] at hderiv_rhs
  cases hderiv_rhs

end PNP.ABSRWGenerator
