/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABRWDAGResGeneratorLowerBound
import PNP.ABRWAllFieldGeneratorLowerBound
import PNP.PKFregeToFregeCompiler
import PNP.TC0FregeSimulations

/-!
# Razborov Subspace-Kernel Restriction Closure, `P/poly` Short-`EF` Bridge, & ABRW Generator Atlas

Mechanizes the subspace-restriction closure, circuit-collapse falsification bridge, Krajíček
`PV₁` / `APC₁` `dWPHP` witnessing link, and unified four-pillar atlas for expander Nisan–Wigderson
(`NW`) proof-complexity generators (Alekhnovich–Ben-Sasson–Razborov–Wigderson, *FOCS 2000* /
*SIAM J. Comput.* 34(1):67–88, 2004, `doi:10.1137/S0097539701389944`; Krajíček, *Fund. Math.*
170:123–140, 2001 / *J. Symbolic Logic* 69(1):213–224, 2004; Razborov, *Comput. Complex.*
12(1–2):42–64, 2003 / *Theory Comput.* 1(1):17–24, 2005 / *Ann. Math.* 181(2):415–472, 2015,
`doi:10.4007/annals.2015.181.2.1`):

1. **Subspace, Row-Selection, & Coordinate-Deletion Restrictions (`Section 1`):**
   - Formalizes row submatrices `restrictRows`, column restrictions `restrictCols`, `𝔽₂`-affine
     subspaces `AffineMap`, and restricted generator evaluation `subspaceRestrictedEval`.
   - Proves exact preservation of `(r, d, c)`-boundary expansion under injective row selections
     (`restrictRows_isExpanderNWDesign`), linear boundary-loss bounds under column deletion
     (`restrictCols_uniqueNeighbors_drop_le`), unconditional `DAGRes` (`2^{Ω(n)}`) and `PC_F`
     (`char F ≠ 2`) hardness closure under row-submatrix restriction, range-avoidance closure
     under arbitrary affine subspaces (`isAvoidSolution_affine_subspace`), dual-kernel certification
     for affine-composed linear generators (`affine_subspace_linear_nw_dual_cert`), and
     junta non-immunity (`isKJunta_not_immune`).

2. **Unconditional `EF`/`Frege` Collapse of Linear `NW` & `P/poly` Falsification Bridge (`Section 2`):**
   - Proves `polyBoundedOn_of_bussPSimulates` for arbitrary `PCGen` families.
   - Composes `ABSRWGeneratorLowerBounds`, `TC0FregeSimulations`, `PKFregeToFregeCompiler`, and
     `ExtendedFregeTFNPWitnessing` to establish **unconditionally** that `abrwLinearPCGen` is
     `PolyBoundedOn` (and `¬ HardFor`) `AC⁰[2]`-Frege, `TC⁰`-Frege, `PK`-Frege, Hilbert `Frege`,
     `EF`, and symbol-measured `EF` (`abrwLinearPCGen_polyBoundedOn_frege_and_ef`), yielding a
     sharp unconditional separation from `DAGRes` and `PC_F`/`PCR_F` (`char F ≠ 2`).
   - Proves `p_poly_upper_bound_breaks_nw_ef_conjecture` and
     `razborov_conjecture_implies_circuit_lb_and_ef_lb`, keeping all `EF`/`Frege` lower bounds and
     `NP ≠ coNP` implications strictly conditional.

3. **Algebraic Monotonicity, Truncation Closure, & Krajíček `PV₁`/`dWPHP` Bridge (`Section 3`):**
   - Proves exact monotonicity of `pcCNFSystem R` and `pcrCNFSystem R` (`pcCNFSystem_monotone`,
     `pcrCNFSystem_monotone`), yielding unconditional prefix-truncation hardness of `nwAllFieldGen`
     across every `[Field F]` and across `DAGRes` / `RegularRes` / `TreeRes`.
   - Connects `abrwLinearPCGen`, `abrwXorAnd62PCGen`, and `nwAllFieldGen` to `AVOID`/`dWPHP`,
     `PV₁(α)` pseudo-surjectivity, `APC₁(α)` provability of `rWPHP`, and `KPT` Student–Teacher
     witnessing (`abrw_krajicek_pv1_dwphp_avoid_bridge`).

4. **Unified Four-Pillar Grand Atlas (`Section 4`):**
   - `abrw_razborov_generator_grand_atlas`: packages Pillars 1–4 in one theorem without any
     unconditional claim of `EF` lower bounds or `NP ≠ coNP`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazborovKernelGeneratorAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.RegularResAndROBP (regularResSystem)
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.ConstructiveKarpLipton (emptyOracle evalPure circuitTable)
open PNP.OracleCircuit (lookup)
open PNP.HardnessVsRandomnessNW (finsetElems finVecToWord wordToFinVec
  lookup_finVecToWord finVecToWord_length finVecToWord_wordToFinVec
  wordToFinVec_finVecToWord mem_finsetElems nodup_length_le_of_subset nwGen)
open PNP.NaturalProofsBarrier (TruthTableProperty UsefulAgainstBitSize LargeDensity
  PRFEnsemble PRFSecure ConstructiveProperty)
open PNP.PV1BoundedArithmetic (OracleFamily PV1Func pv1RwphpBody pv1_apc1_proves_rwphp
  PV1APC1Proof)
open PNP.ProofComplexityGenerators
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ABSRWGenerator hiding Word
open PNP.ExpanderNWGeneratorTauCore
open PNP.ABRWDAGResGeneratorLowerBound
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.ABRWAlgebraicGeneratorLowerBound
open PNP.ABRWAllFieldGeneratorLowerBound
open PNP.BussFregePHP (cnfSize treeResSystem pkFregeSystem)
open PNP.TC0Frege (tc0PKFregeSystem frege_p_simulates_tc0_frege frege_p_simulates_ac02_frege)
open PNP.ExtendedResAndPR (efSymbolSystem)
open PNP.PKFregeToFregeCompiler (frege_p_simulates_pkFrege ef_p_simulates_pkFrege)

/-! ## Section 1: Subspace, Row-Selection, & Coordinate-Deletion Restrictions (`NW_{A|_V, f}`) -/

/-- Restrict the rows of an `m × n` binary matrix `A` along a row index map `σ : Fin m' → Fin m`. -/
def restrictRows {m m' n : Nat} (A : F2Matrix m n) (σ : Fin m' → Fin m) : F2Matrix m' n :=
  fun i j => A (σ i) j

/-- Restrict the columns of an `m × n` binary matrix `A` along a column map `ι : Fin k → Fin n`. -/
def restrictCols {m n k : Nat} (A : F2Matrix m n) (ι : Fin k → Fin n) : F2Matrix m k :=
  fun i j => A i (ι j)

/-- An `𝔽₂`-affine subspace parameterization `Φ(u) = L · u ⊕ c` mapping `Fin k → Bool` into
`Fin n → Bool`. -/
structure AffineMap (k n : Nat) where
  lin : F2Matrix n k
  shift : Fin n → Bool

/-- Evaluate an `𝔽₂`-affine map `Φ : AffineMap k n` at seed `u : Fin k → Bool`. -/
def AffineMap.eval {k n : Nat} (Φ : AffineMap k n) (u : Fin k → Bool) : Fin n → Bool :=
  fun j => xor (Φ.shift j) (f2Dot (Φ.lin j) u)

/-- Identity `𝔽₂`-affine map on `Fin n → Bool`. -/
def AffineMap.id (n : Nat) : AffineMap n n where
  lin i j := decide (i = j)
  shift _ := false

/-- Evaluation of the Nisan–Wigderson generator `NW_{A, f}` restricted to an `𝔽₂`-affine subspace
`Φ : AffineMap k n`. -/
def subspaceRestrictedEval {m n k d : Nat} (A : F2Matrix m n) (f : (Fin d → Bool) → Bool)
    (Φ : AffineMap k n) (u : Fin k → Bool) : Fin m → Bool :=
  nwGen (matrixSetSystem A) f (Φ.eval u)

private theorem rowSupport_restrictRows {m m' n : Nat} (A : F2Matrix m n)
    (σ : Fin m' → Fin m) (i : Fin m') :
    rowSupport (restrictRows A σ) i = rowSupport A (σ i) := rfl

private theorem colDegIn_restrictRows {m m' n : Nat} (A : F2Matrix m n)
    (σ : Fin m' → Fin m) (I : List (Fin m')) (j : Fin n) :
    colDegIn (restrictRows A σ) I j = colDegIn A (I.map σ) j := by
  dsimp only [colDegIn, restrictRows]
  rw [List.filter_map, List.length_map]
  rfl

private theorem uniqueNeighbors_restrictRows {m m' n : Nat} (A : F2Matrix m n)
    (σ : Fin m' → Fin m) (I : List (Fin m')) :
    uniqueNeighbors (restrictRows A σ) I = uniqueNeighbors A (I.map σ) := by
  dsimp only [uniqueNeighbors]
  congr 1; funext j; rw [colDegIn_restrictRows]

/-- Every row-selection submatrix `restrictRows A σ` preserves exact row weight `d`. -/
theorem restrictRows_exactRowWeight {m m' n d : Nat} {A : F2Matrix m n}
    (hwt : HasExactRowWeight A d) (σ : Fin m' → Fin m) :
    HasExactRowWeight (restrictRows A σ) d :=
  fun i => hwt (σ i)

/-- **Row-Submatrix Boundary-Expansion Closure (`restrictRows_boundary_expander`):**
every injective row-selection submatrix `restrictRows A σ` of an `(r, c)`-boundary expander `A`
remains an `(r, c)`-boundary expander. -/
theorem restrictRows_boundary_expander {m m' n r c : Nat} {A : F2Matrix m n}
    (hexp : IsBoundaryExpander A r c) {σ : Fin m' → Fin m} (hσ : Function.Injective σ) :
    IsBoundaryExpander (restrictRows A σ) r c := by
  intro I hnd hlen
  rw [uniqueNeighbors_restrictRows]
  have hnd' : (I.map σ).Nodup := hnd.map hσ
  have hlen' : (I.map σ).length ≤ r := by simpa using hlen
  have h := hexp (I.map σ) hnd' hlen'
  simpa using h

/-- Injective row selections preserve the full `(r, d, c)`-expander `NW` design property. -/
theorem restrictRows_isExpanderNWDesign {m m' n r d c : Nat} {A : F2Matrix m n}
    (hdes : IsExpanderNWDesign A r d c) {σ : Fin m' → Fin m} (hσ : Function.Injective σ) :
    IsExpanderNWDesign (restrictRows A σ) r d c :=
  ⟨restrictRows_exactRowWeight hdes.1 σ, restrictRows_boundary_expander hdes.2 hσ⟩

private theorem colDegIn_restrictCols {m n k : Nat} (A : F2Matrix m n)
    (ι : Fin k → Fin n) (I : List (Fin m)) (j : Fin k) :
    colDegIn (restrictCols A ι) I j = colDegIn A I (ι j) := rfl

/-- **Column-Deletion Boundary-Expansion Stability (`restrictCols_uniqueNeighbors_drop_le`):**
if an injective column restriction `ι : Fin k → Fin n` omits a set `D ⊆ Fin n` of columns
(every column `v ∉ D` lies in `range ι`), then for every row subset `I`, the unique-neighbor
boundary shrinks by at most `|D|`: `|∂₁(A, I)| ≤ |∂₁(A|_ι, I)| + |D|`. -/
theorem restrictCols_uniqueNeighbors_drop_le {m n k : Nat} (A : F2Matrix m n)
    {ι : Fin k → Fin n} (hι : Function.Injective ι)
    (D : Finset (Fin n)) (hcov : ∀ v : Fin n, v ∉ D → ∃ j : Fin k, ι j = v)
    (I : List (Fin m)) :
    (uniqueNeighbors A I).length ≤ (uniqueNeighbors (restrictCols A ι) I).length + D.card := by
  classical
  let U : Finset (Fin n) := (uniqueNeighbors A I).toFinset
  let Uk : Finset (Fin k) := (uniqueNeighbors (restrictCols A ι) I).toFinset
  have hU_card : U.card = (uniqueNeighbors A I).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)
  have hUk_card : Uk.card = (uniqueNeighbors (restrictCols A ι) I).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)
  have hsub : U ⊆ Uk.image ι ∪ D := by
    intro v hv
    rw [Finset.mem_union]
    by_cases hvD : v ∈ D
    · exact Or.inr hvD
    · left
      obtain ⟨j, rfl⟩ := hcov v hvD
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      rw [List.mem_toFinset] at hv ⊢
      simp only [uniqueNeighbors, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hv ⊢
      rw [colDegIn_restrictCols]
      exact hv
  have hle : U.card ≤ (Uk.image ι).card + D.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have himg : (Uk.image ι).card = Uk.card := Finset.card_image_of_injective Uk hι
  rw [← hU_card, ← hUk_card, ← himg]
  exact hle

/-- **Subspace / Row-Submatrix Closure of Unconditional `DAGRes` Lower Bounds
(`restrictRows_kImmune_nw_dagRes_exp_lb`):**
restricting any `(r, d, c)`-boundary-expander `NW` design `A` to any injective row selection `σ`
preserves the unconditional `Ω(r)` width and `2^{Ω(r² / N)}` `DAGRes` size lower bounds for
every `k`-immune base circuit `C` (`d < c + k`). -/
theorem restrictRows_kImmune_nw_dagRes_exp_lb {m m' n r d c k : Nat} (A : F2Matrix m n)
    (hdes : IsExpanderNWDesign A r d c) (hr : 2 ≤ r)
    {σ : Fin m' → Fin m} (hσ : Function.Injective σ)
    (C : OracleCircuit.Circuit) (hwf : C.WellFormed) (hpure : IsPureCircuit C)
    (hk : 1 ≤ k) (hkd : k ≤ d) (hcd : d < c + k)
    (himm : IsKImmune (fun v : Fin d → Bool => evalPure C (finVecToWord v)) k)
    (bv : Fin m' → Bool) :
    let W := ((c + k - d) * (r / 2 + 1)) / k
    let N := n + m' * C.gates.length
    (∀ π : DAGResProof (nwTauCNF d (restrictRows A σ) C (finVecToWord bv)), W ≤ π.width) ∧
    (∀ π : DAGResProof (nwTauCNF d (restrictRows A σ) C (finVecToWord bv)),
      2 ^ ((W - 3) ^ 2 / (8 * N)) ≤ π.size) :=
  kImmune_nw_dagRes_exp_lb (restrictRows A σ) (restrictRows_isExpanderNWDesign hdes hσ)
    hr C hwf hpure hk hkd hcd himm bv

/-- **Row-Submatrix Closure of `PC_F` Degree Lower Bounds (`char F ≠ 2`):**
any injective row selection `σ` of an `8`-regular `(r, 2)`-boundary expander `M` preserves the
`((r / 3) - 9) / 8 < π.deg` `PC_F` lower bound for `nwXorCircuit 8 (restrictRows M σ)`. -/
theorem restrictRows_nwXor_pc_deg_lb_ne_two {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m m' k r : Nat} (M : F2Matrix m k) (hm'_pos : 0 < m')
    (hexp : IsBoundaryExpander M r 2) (hwt : HasExactRowWeight M 8)
    {σ : Fin m' → Fin m} (hσ : Function.Injective σ)
    (hK17 : 17 ≤ r / 3) (b : Word) (hb : b.length = m')
    (π : PCProof F ((tauCNF (nwXorCircuit 8 (restrictRows M σ)) b).map (clausePoly F))) :
    (r / 3 - 9) / 8 < π.deg :=
  nwXorCircuit_pc_deg_lb_ne_two h2 (restrictRows M σ) hm'_pos
    (restrictRows_boundary_expander hexp hσ) (restrictRows_exactRowWeight hwt σ) hK17 b hb π

/-- **Range-Avoidance Closure Under Arbitrary Affine Subspaces (`isAvoidSolution_affine_subspace`):**
if `b` is outside the image of `NW_{A, f}`, then `b` remains outside the image of the
subspace-restricted generator `u ↦ NW_{A, f}(Φ(u))` for **every** `𝔽₂`-affine subspace `Φ`. -/
theorem isAvoidSolution_affine_subspace {m n k d : Nat} (A : F2Matrix m n)
    (f : (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (havoid : ∀ x : Fin n → Bool, nwGen (matrixSetSystem A) f x ≠ b)
    (Φ : AffineMap k n) :
    ∀ u : Fin k → Bool, subspaceRestrictedEval A f Φ u ≠ b :=
  fun u => havoid (Φ.eval u)

private theorem foldl_xor_init {α : Type} (f : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by cases init <;> rfl
  | x :: xs, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init f xs (xor init (f x)), foldl_xor_init f xs (f x)]
      cases init <;> cases f x <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> rfl

private theorem foldl_xor_add {α : Type} (f g : α → Bool) :
    ∀ l : List α,
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) false =
        xor (l.foldl (fun acc x => xor acc (f x)) false) (l.foldl (fun acc x => xor acc (g x)) false)
  | [] => rfl
  | x :: xs => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init (fun y => xor (f y) (g y)) xs, foldl_xor_init f xs, foldl_xor_init g xs,
        foldl_xor_add f g xs]
      cases f x <;> cases g x <;>
        cases xs.foldl (fun acc y => xor acc (f y)) false <;>
        cases xs.foldl (fun acc y => xor acc (g y)) false <;> rfl

private theorem foldl_xor_scale {α : Type} (c : Bool) (f : α → Bool) :
    ∀ l : List α,
      (c && l.foldl (fun acc x => xor acc (f x)) false) =
        l.foldl (fun acc x => xor acc (c && f x)) false
  | [] => by cases c <;> rfl
  | x :: xs => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init f xs, foldl_xor_init (fun y => c && f y) xs, ← foldl_xor_scale c f xs]
      cases c <;> cases f x <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> rfl

private theorem foldl_xor_swap {α β : Type} (f : α → β → Bool) :
    ∀ (la : List α) (lb : List β),
      la.foldl (fun acc a => xor acc (lb.foldl (fun acc2 b => xor acc2 (f a b)) false)) false =
      lb.foldl (fun acc2 b => xor acc2 (la.foldl (fun acc a => xor acc (f a b)) false)) false
  | [], lb => by
      simp only [List.foldl_nil]
      induction lb with
      | nil => rfl
      | cons b bs ih =>
          simp only [List.foldl_cons, Bool.false_xor]
          exact ih
  | a :: rest, lb => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init _ rest, foldl_xor_swap f rest lb, ← foldl_xor_add (fun b => f a b)
        (fun b => rest.foldl (fun acc a' => xor acc (f a' b)) false) lb]
      congr 1; funext acc2 b
      rw [foldl_xor_init (fun a' => f a' b) rest (f a b)]

private theorem f2Dot_xor_right {n : Nat} (a x y : Fin n → Bool) :
    f2Dot a (fun j => xor (x j) (y j)) = xor (f2Dot a x) (f2Dot a y) := by
  dsimp only [f2Dot]
  rw [← foldl_xor_add (fun j => a j && x j) (fun j => a j && y j) (List.finRange n)]
  congr 1; funext acc j; congr 1
  cases a j <;> cases x j <;> cases y j <;> rfl

private theorem f2Dot_bilinear {m n : Nat} (u : Fin m → Bool) (A : F2Matrix m n) (x : Fin n → Bool) :
    f2Dot u (fun i => f2Dot (A i) x) = f2Dot (fun j => f2Dot u (fun i => A i j)) x := by
  dsimp only [f2Dot]
  have hL : (List.finRange m).foldl (fun acc i => xor acc (u i &&
      (List.finRange n).foldl (fun acc2 j => xor acc2 (A i j && x j)) false)) false =
      (List.finRange m).foldl (fun acc i => xor acc
        ((List.finRange n).foldl (fun acc2 j => xor acc2 ((u i && A i j) && x j)) false)) false := by
    congr 1; funext acc i; congr 1
    rw [foldl_xor_scale (u i) (fun j => A i j && x j) (List.finRange n)]
    congr 1; funext acc2 j; congr 1; exact (Bool.and_assoc _ _ _).symm
  have hR : (List.finRange n).foldl (fun acc j => xor acc
      ((List.finRange m).foldl (fun acc2 i => xor acc2 (u i && A i j)) false && x j)) false =
      (List.finRange n).foldl (fun acc j => xor acc
        ((List.finRange m).foldl (fun acc2 i => xor acc2 ((u i && A i j) && x j)) false)) false := by
    congr 1; funext acc j; congr 1
    rw [Bool.and_comm, foldl_xor_scale (x j) (fun i => u i && A i j) (List.finRange m)]
    congr 1; funext acc2 i; congr 1; exact Bool.and_comm _ _
  rw [hL, hR]
  exact foldl_xor_swap (fun i j => (u i && A i j) && x j) (List.finRange m) (List.finRange n)

/-- **Affine-Subspace Collapse of Linear `𝔽₂` Generators (`f2MatVec_affine_subspace`):**
composing an `𝔽₂`-linear map `x ↦ A · x` with any affine subspace `Φ(u) = L · u ⊕ c` yields the
explicit affine map `u ↦ (A · L) · u ⊕ (A · c)`. -/
theorem f2MatVec_affine_subspace {m n k : Nat} (A : F2Matrix m n) (Φ : AffineMap k n)
    (u : Fin k → Bool) :
    f2MatVec A (Φ.eval u) = fun i => xor (f2MatVec A Φ.shift i) (f2MatVec (f2MatMul A Φ.lin) u i) := by
  funext i
  dsimp only [f2MatVec, f2MatMul]
  change f2Dot (A i) (fun j => xor (Φ.shift j) (f2Dot (Φ.lin j) u)) = _
  rw [f2Dot_xor_right]
  congr 1
  exact f2Dot_bilinear (A i) Φ.lin u

/-- **Dual Kernel Certification Across Every Affine Subspace (`affine_subspace_linear_nw_dual_cert`):**
any dual kernel vector `v ∈ ker(Aᵀ)` (`vᵀ A = 0`) with `⟨v, b⟩ = true` simultaneously certifies
that `b ∉ im(A ∘ Φ)` for **every** `𝔽₂`-affine subspace `Φ : AffineMap k n`. -/
theorem affine_subspace_linear_nw_dual_cert {m n k : Nat} (A : F2Matrix m n)
    (b : Fin m → Bool) (v : Fin m → Bool)
    (hker : ∀ j : Fin n, f2Dot v (fun i => A i j) = false)
    (hrhs : f2Dot v b = true) (Φ : AffineMap k n) :
    ∀ u : Fin k → Bool, f2MatVec A (Φ.eval u) ≠ b := fun u heq => by
  have hunsat := f2LinearSystem_unsat_of_dual_cert A b v hker hrhs
  have hsat := (f2LinearSystemCNF_eval_iff A b (Φ.eval u)).mpr heq
  rw [hunsat (Φ.eval u)] at hsat; cases hsat

/-- A Boolean function `f : (Fin d → Bool) → Bool` is a **`k`-junta** if its output depends on at
most `k` coordinates `J : Finset (Fin d)`. -/
def IsKJunta {d : Nat} (f : (Fin d → Bool) → Bool) (k : Nat) : Prop :=
  ∃ J : Finset (Fin d), J.card ≤ k ∧
    ∀ x y : Fin d → Bool, (∀ j ∈ J, x j = y j) → f x = f y

/-- A Boolean function `f : (Fin d → Bool) → Bool` collapses to a `k`-junta under an `𝔽₂`-affine
subspace restriction `Φ : AffineMap r d` if `u ↦ f (Φ.eval u)` is a `k`-junta. -/
def CollapsesToJuntaUnderAffine {d r : Nat} (f : (Fin d → Bool) → Bool)
    (Φ : AffineMap r d) (k : Nat) : Prop :=
  IsKJunta (fun u : Fin r → Bool => f (Φ.eval u)) k

/-- **Junta Non-Immunity (`isKJunta_not_immune`):**
no `k`-junta can be `(k + 1)`-immune: fixing its `≤ k` relevant coordinates `J` forces `f` to a
constant value, violating the `(k + 1)`-immunity requirement that both `false` and `true` remain
reachable. -/
theorem isKJunta_not_immune {d k : Nat} {f : (Fin d → Bool) → Bool}
    (hj : IsKJunta f k) : ¬ IsKImmune f (k + 1) := by
  intro himm
  obtain ⟨J, hJcard, hJdep⟩ := hj
  have hlt : J.card < k + 1 := Nat.lt_succ_of_le hJcard
  obtain ⟨⟨x₀, hx₀, hf₀⟩, ⟨x₁, hx₁, hf₁⟩⟩ := himm J (fun _ => false) hlt
  have heq : f x₀ = f x₁ := hJdep x₀ x₁ fun j hjJ => (hx₀ j hjJ).trans (hx₁ j hjJ).symm
  rw [hf₀, hf₁] at heq
  cases heq

/-- **Zero-Junta Affine Collapse Forces Constant Restricted Output (`junta_zero_affine_const`):**
if `f` collapses to a `0`-junta under an affine restriction `Φ`, then `u ↦ f (Φ.eval u)` is
constant across the entire affine subspace. -/
theorem junta_zero_affine_const {d r : Nat} {f : (Fin d → Bool) → Bool}
    {Φ : AffineMap r d} (h0 : CollapsesToJuntaUnderAffine f Φ 0) :
    ∃ c : Bool, ∀ u : Fin r → Bool, f (Φ.eval u) = c := by
  obtain ⟨J, hJcard, hJdep⟩ := h0
  have hJempty : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJcard)
  refine ⟨f (Φ.eval (fun _ => false)), fun u => hJdep u (fun _ => false) fun j hj => ?_⟩
  rw [hJempty] at hj; exact absurd hj (Finset.notMem_empty j)

/-! ## Section 2: Unconditional `EF`/`Frege` Collapse of Linear `NW` & `P/poly` Falsification Bridge -/

private theorem cnfSize_le_four_mul_length {n : Nat} :
    ∀ (cnf : CNF n), (∀ c ∈ cnf, c.length ≤ 3) → cnfSize cnf ≤ 4 * cnf.length
  | [], _ => by simp [cnfSize]
  | c :: cs, hw => by
      have hc : c.length ≤ 3 := hw c List.mem_cons_self
      have hcs : cnfSize cs ≤ 4 * cs.length :=
        cnfSize_le_four_mul_length cs fun d hd => hw d (List.mem_cons_of_mem c hd)
      simp only [cnfSize, List.length_cons]
      omega

/-- **Simulation Transfer of Polynomial Boundedness (`polyBoundedOn_of_bussPSimulates`):**
if proof system `S` `p`-simulates `T` (`BussFregePHP.PSimulates S T`) and `T` refutes `τ(g_n)_b`
in polynomial size (`PolyBoundedOn T g`), then `S` also refutes `τ(g_n)_b` in polynomial size
(`PolyBoundedOn S g`) for **every** generator `g : PCGen`. -/
theorem polyBoundedOn_of_bussPSimulates {S T : CNFProofSystem}
    (hsim : BussFregePHP.PSimulates S T) {g : PCGen} (hpb : PolyBoundedOn T g) :
    PolyBoundedOn S g := by
  obtain ⟨cs, ks, hsim⟩ := hsim
  obtain ⟨ct, dt, hpb⟩ := hpb
  let C := cs * (ct + 15) ^ ks
  let D := (dt + 1) * ks
  refine ⟨C, D, fun n b hb => ?_⟩
  obtain ⟨π, hπ⟩ := hpb n b hb
  obtain ⟨π', hπ'⟩ := hsim π
  refine ⟨π', le_trans hπ' ?_⟩
  have hlen : (tauCNF (g.circ n) b).length ≤ 3 * g.tauSize n := by
    have h := tauCNF_length_le (g.circ n) b
    unfold PCGen.tauSize
    omega
  have hcsz : cnfSize (tauCNF (g.circ n) b) ≤ 12 * g.tauSize n := by
    have h4 := cnfSize_le_four_mul_length (tauCNF (g.circ n) b) (tauCNF_width_le (g.circ n) b)
    omega
  have hN : (g.circ n).inLen + (g.circ n).gates.length ≤ g.tauSize n := by
    unfold PCGen.tauSize; omega
  set M := g.tauSize n + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMpow : M ≤ M ^ (dt + 1) := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ (dt + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have hMdt : M ^ dt ≤ M ^ (dt + 1) := Nat.pow_le_pow_right hM1 (by omega)
  have hsum : T.size π + cnfSize (tauCNF (g.circ n) b) +
      ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤ (ct + 15) * M ^ (dt + 1) := by
    have h1 : T.size π ≤ ct * M ^ (dt + 1) := le_trans hπ (Nat.mul_le_mul_left ct hMdt)
    have h2 : cnfSize (tauCNF (g.circ n) b) +
        ((g.circ n).inLen + (g.circ n).gates.length) + 2 ≤ 15 * M := by omega
    have h3 : 15 * M ≤ 15 * M ^ (dt + 1) := Nat.mul_le_mul_left 15 hMpow
    have h4 : ct * M ^ (dt + 1) + 15 * M ^ (dt + 1) = (ct + 15) * M ^ (dt + 1) := by ring
    omega
  calc cs * (T.size π + cnfSize (tauCNF (g.circ n) b) +
        ((g.circ n).inLen + (g.circ n).gates.length) + 2) ^ ks
      ≤ cs * ((ct + 15) * M ^ (dt + 1)) ^ ks :=
        Nat.mul_le_mul_left cs (Nat.pow_le_pow_left hsum ks)
    _ = cs * ((ct + 15) ^ ks * (M ^ (dt + 1)) ^ ks) := by rw [Nat.mul_pow]
    _ = C * M ^ D := by rw [← Nat.pow_mul]; dsimp only [C, D]; ring

/-- Extended Frege (`efSystem`) `p`-simulates Hilbert Frege (`fregeSystem`) in the
`BussFregePHP.PSimulates` sense with zero overhead (`fregeToEF`). -/
theorem efSystem_bussPSimulates_frege :
    BussFregePHP.PSimulates efSystem fregeSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨fregeToEF π, ?_⟩⟩
  have heq : efSystem.size (fregeToEF π) = fregeSystem.size π := ef_p_simulates_frege π
  rw [heq, Nat.one_mul, Nat.pow_one]
  omega

/-- Hilbert Frege (`fregeSystem`) `p`-simulates depth-`d` `AC⁰[2]`-Frege (`ac02FregeSystem d`). -/
theorem fregeSystem_bussPSimulates_ac02 (d : Nat) :
    BussFregePHP.PSimulates fregeSystem (ac02FregeSystem d) :=
  PNP.TC0Frege.PSimulates.trans frege_p_simulates_pkFrege (frege_p_simulates_ac02_frege d)

/-- Extended Frege (`efSystem`) `p`-simulates depth-`d` `AC⁰[2]`-Frege (`ac02FregeSystem d`). -/
theorem efSystem_bussPSimulates_ac02 (d : Nat) :
    BussFregePHP.PSimulates efSystem (ac02FregeSystem d) :=
  PNP.TC0Frege.PSimulates.trans efSystem_bussPSimulates_frege
    (fregeSystem_bussPSimulates_ac02 d)

/-- Symbol-measured Extended Frege (`efSymbolSystem`) `p`-simulates depth-`d` `AC⁰[2]`-Frege. -/
theorem efSymbolSystem_bussPSimulates_ac02 (d : Nat) :
    BussFregePHP.PSimulates efSymbolSystem (ac02FregeSystem d) :=
  PNP.TC0Frege.PSimulates.trans ef_p_simulates_pkFrege (frege_p_simulates_ac02_frege d)

/-- **Unconditional Polynomial Refutation of `abrwLinearPCGen` in `AC⁰[2]`-Frege, `TC⁰`-Frege,
`PK`-Frege, `Frege`, and `EF` (`abrwLinearPCGen_polyBoundedOn_frege_and_ef`):**
because `abrwLinearPCGen` is `𝔽₂`-linear, Gaussian dual certificates yield polynomial-size
refutations in depth-`6` `AC⁰[2]`-Frege and therefore unconditionally across the entire
`TC⁰`-Frege / `Frege` / `EF` tower — proving unconditionally that linear `NW` generators CANNOT
be hard for `EF` or `Frege`. -/
theorem abrwLinearPCGen_polyBoundedOn_frege_and_ef :
    (PolyBoundedOn (ac02FregeSystem 6) abrwLinearPCGen ∧
      PolyBoundedOn (tc0PKFregeSystem 26) abrwLinearPCGen ∧
      PolyBoundedOn pkFregeSystem abrwLinearPCGen ∧
      PolyBoundedOn fregeSystem abrwLinearPCGen ∧
      PolyBoundedOn efSystem abrwLinearPCGen ∧
      PolyBoundedOn efSymbolSystem abrwLinearPCGen) ∧
    (¬ HardFor (ac02FregeSystem 6) abrwLinearPCGen ∧
      ¬ HardFor (tc0PKFregeSystem 26) abrwLinearPCGen ∧
      ¬ HardFor pkFregeSystem abrwLinearPCGen ∧
      ¬ HardFor fregeSystem abrwLinearPCGen ∧
      ¬ HardFor efSystem abrwLinearPCGen ∧
      ¬ HardFor efSymbolSystem abrwLinearPCGen) := by
  have hac02 : PolyBoundedOn (ac02FregeSystem 6) abrwLinearPCGen :=
    absrw_linear_vs_nonlinear_dichotomy.2.2.2.1
  have htc0 : PolyBoundedOn (tc0PKFregeSystem 26) abrwLinearPCGen :=
    polyBoundedOn_of_bussPSimulates (PNP.TC0Frege.tc0_frege_p_simulates_ac02_frege 6) hac02
  have hpk : PolyBoundedOn pkFregeSystem abrwLinearPCGen :=
    polyBoundedOn_of_bussPSimulates (frege_p_simulates_ac02_frege 6) hac02
  have hfr : PolyBoundedOn fregeSystem abrwLinearPCGen :=
    polyBoundedOn_of_bussPSimulates (fregeSystem_bussPSimulates_ac02 6) hac02
  have hef : PolyBoundedOn efSystem abrwLinearPCGen :=
    polyBoundedOn_of_bussPSimulates (efSystem_bussPSimulates_ac02 6) hac02
  have hefs : PolyBoundedOn efSymbolSystem abrwLinearPCGen :=
    polyBoundedOn_of_bussPSimulates (efSymbolSystem_bussPSimulates_ac02 6) hac02
  exact ⟨⟨hac02, htc0, hpk, hfr, hef, hefs⟩,
    ⟨fun h => hardFor_not_polyBoundedOn h hac02,
     fun h => hardFor_not_polyBoundedOn h htc0,
     fun h => hardFor_not_polyBoundedOn h hpk,
     fun h => hardFor_not_polyBoundedOn h hfr,
     fun h => hardFor_not_polyBoundedOn h hef,
     fun h => hardFor_not_polyBoundedOn h hefs⟩⟩

/-- **Full Unconditional Phase Transition on `abrwLinearPCGen`:**
unconditionally hard (`2^{Ω(n)}`) for `DAGRes`, `RegularRes`, `TreeRes`, and `PC_F`/`PCR_F`/`AlgNS_F`
in every characteristic `≠ 2`, yet unconditionally polynomially refutable (`PolyBoundedOn`,
`¬ HardFor`) in `PC_F`/`PCR_F` in characteristic `2`, `AC⁰[2]`-Frege, `TC⁰`-Frege, `Frege`, and
`EF`. -/
theorem abrwLinearPCGen_weak_vs_strong_phase_transition :
    (HardFor dagResSystem abrwLinearPCGen ∧
      HardFor regularResSystem abrwLinearPCGen ∧
      HardFor treeResSystem abrwLinearPCGen) ∧
    (∀ F : Type, [Field F] → (2 : F) ≠ 0 →
      HardFor (pcrCNFSystem F) abrwLinearPCGen ∧
      HardFor (pcCNFSystem F) abrwLinearPCGen ∧
      HardFor (algNSCNFSystem F) abrwLinearPCGen) ∧
    (∀ F : Type, [Field F] → (2 : F) = 0 →
      PolyBoundedOn (pcCNFSystem F) abrwLinearPCGen ∧
      PolyBoundedOn (pcrCNFSystem F) abrwLinearPCGen) ∧
    (PolyBoundedOn (ac02FregeSystem 6) abrwLinearPCGen ∧
      PolyBoundedOn fregeSystem abrwLinearPCGen ∧
      PolyBoundedOn efSystem abrwLinearPCGen ∧
      ¬ HardFor efSystem abrwLinearPCGen) :=
  ⟨⟨abrwLinearPCGen_hardFor_dagRes, abrwLinearPCGen_hardFor_regularRes, abrwLinearPCGen_hardFor_treeRes⟩,
   fun _ _ h2 => abrwLinearPCGen_hardFor_ne_two h2,
   fun _ _ h2 => abrwLinearPCGen_polyBoundedOn_char_two h2,
   ⟨abrwLinearPCGen_polyBoundedOn_frege_and_ef.1.1,
    abrwLinearPCGen_polyBoundedOn_frege_and_ef.1.2.2.2.1,
    abrwLinearPCGen_polyBoundedOn_frege_and_ef.1.2.2.2.2.1,
    abrwLinearPCGen_polyBoundedOn_frege_and_ef.2.2.2.2.2.1⟩⟩

/-- **Circuit-Witnessed Short-`EF` Falsification Bridge (`p_poly_upper_bound_breaks_nw_ef_conjecture`):**
1. If a generator `g : PCGen` admits polynomial-size refutations in any proof system `Q` that
   Extended Frege `p`-simulates (e.g., `AC⁰[2]`-Frege, `TC⁰`-Frege, `Frege`, or `EF` itself), then
   `g` is `PolyBoundedOn efSystem` and **cannot** satisfy `HardFor efSystem g`.
2. If a Boolean function family `f_n` is computed by a circuit `C_n` of encoded gate count `≤ s n`
   (`C_n.WellFormed`, `C_n.varCount = n`), then its truth table `circuitTable n C_n` fails
   `HardTruthTable n (s n)` and `τ(tt_{n, s n})_{circuitTable n C_n}` is **not** a tautology and
   admits **no** `EFProof` (it is satisfiable by `C_n` itself).
3. Unconditionally, `abrwLinearPCGen` exemplifies this falsification (`¬ HardFor efSystem abrwLinearPCGen`). -/
theorem p_poly_upper_bound_breaks_nw_ef_conjecture :
    (∀ (Q : CNFProofSystem) (g : PCGen),
      BussFregePHP.PSimulates efSystem Q → PolyBoundedOn Q g →
      PolyBoundedOn efSystem g ∧ ¬ HardFor efSystem g) ∧
    (∀ (n s : Nat), 1 ≤ s → ∀ (C : OracleCircuit.Circuit),
      C.WellFormed → C.varCount = n → C.gates.length ≤ s →
      ¬ HardTruthTable n s (circuitTable n C) ∧
      ¬ IsAvoidSolution (universalTTGen n s) (circuitTable n C) ∧
      ¬ Nonempty (EFProof (tauCNF (universalTTGen n s) (circuitTable n C)))) ∧
    ¬ HardFor efSystem abrwLinearPCGen := by
  refine ⟨fun Q g hsim hpb => ?_, fun n s hs C hwf hvar hsz => ?_,
    abrwLinearPCGen_polyBoundedOn_frege_and_ef.2.2.2.2.2.1⟩
  · have hef := polyBoundedOn_of_bussPSimulates hsim hpb
    exact ⟨hef, fun hhard => hardFor_not_polyBoundedOn hhard hef⟩
  · have hnh := circuitTable_not_hard hwf hvar hsz
    have hlen : (circuitTable n C).length = 2 ^ n :=
      PNP.ConstructiveKarpLipton.circuitTable_length n C
    have hnav : ¬ IsAvoidSolution (universalTTGen n s) (circuitTable n C) := fun hav =>
      hnh ((AvoidAndIntuitionisticBounds.universalTTGen_avoid_iff_hard_truth_table n s hs _).mp hav).2
    have hnef : ¬ Nonempty (EFProof (tauCNF (universalTTGen n s) (circuitTable n C))) := fun ⟨π⟩ => by
      have hout : (circuitTable n C).length = (universalTTGen n s).outputs.length := by
        rw [universalTTGen_outputs_length]; exact hlen
      exact hnav ((tauCNF_unsat_iff_avoid _ hout).mp (efSystem.sound π))
    exact ⟨hnh, hnav, hnef⟩

/-- **Razborov's Conjecture Conditional Implications (`razborov_conjecture_implies_circuit_lb_and_ef_lb`):**
strictly **conditional** structural consequences of assuming `HardFor efSystem g` for a stretching
generator `g : PCGen` (never claiming `HardFor efSystem g` unconditionally):
1. `HardFor efSystem g` implies `HardFor fregeSystem g`, `¬ PolyBoundedSystem efSystem`,
   `¬ PolyBoundedSystem fregeSystem`, `HardFor Q g` for every `Q` `p`-simulated by `efSystem`
   (including `pkFregeSystem`, `tc0PKFregeSystem d`, `ac02FregeSystem d`, and `dagResSystem`), and
   rules out every polynomial-size `EF`-verifiable refutation family (`¬ PolyBoundedOn efSystem g`).
2. Every stretching prefix truncation `truncGen g m' h1 h2` inherits `HardFor efSystem`.
3. Under Razborov–Rudich PRF security (`PRFSecure F invDenom`), no constructive large property
   certifies `s`-gate circuit lower bounds in `efSystem` (`no_constructive_ef_circuit_lb_certifier`).
4. Conditionally, a generator `HardForVerifier S g` across all Cook–Reckhow systems `S` implies
   `NP` is not closed under complement (`krajicek_hard_generator_implies_np_ne_conp`). -/
theorem razborov_conjecture_implies_circuit_lb_and_ef_lb :
    (∀ g : PCGen, HardFor efSystem g →
      HardFor fregeSystem g ∧
      ¬ PolyBoundedSystem efSystem ∧
      ¬ PolyBoundedSystem fregeSystem ∧
      ¬ PolyBoundedOn efSystem g ∧
      (∀ Q : CNFProofSystem, BussFregePHP.PSimulates efSystem Q →
        HardFor Q g ∧ ¬ PolyBoundedOn Q g) ∧
      (∀ (m' : Nat → Nat) (h1 : ∀ n, (g.circ n).inLen < m' n)
        (h2 : ∀ n, m' n ≤ (g.circ n).outputs.length),
        HardFor efSystem (truncGen g m' h1 h2))) ∧
    (∀ (s invDenom : Nat → Nat), (∀ n, 1 ≤ s n) →
      ∀ (F : PRFEnsemble s), PRFSecure F invDenom →
        ∀ D : TruthTableProperty,
          ¬ (ConstructiveProperty D ∧ LargeDensity D invDenom ∧ CertifiesCircuitLB efSystem s D)) ∧
    (∀ g : PCGen, (∀ S : OptimalProofSystems.CookReckhowSystem, HardForVerifier S g) →
      ¬ (∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x))) := by
  refine ⟨fun g h => ?_, fun s invDenom hs F hSec D => no_constructive_ef_circuit_lb_certifier hs F hSec D,
    fun g h => (krajicek_hard_generator_implies_np_ne_conp g h).2.2⟩
  have hfr := ef_hard_implies_frege_hard h
  refine ⟨hfr,
    hard_generator_implies_not_poly_bounded h,
    hard_generator_implies_not_poly_bounded hfr,
    hardFor_not_polyBoundedOn h,
    fun Q hsim => ?_,
    fun m' h1 h2 => ef_truncation_preserves_hardness g m' h1 h2 h⟩
  have hQ := hardFor_of_bussPSimulates hsim h
  exact ⟨hQ, hardFor_not_polyBoundedOn hQ⟩

/-! ## Section 3: Algebraic Monotonicity, Truncation Closure, & Krajíček `PV₁` / `dWPHP` Bridge -/

private noncomputable def reindexPCStep {R : Type} [CommRing R] {n : Nat}
    (f : Nat → Nat) : PCStep R n → PCStep R n
  | .axiomStep j => .axiomStep (f j)
  | .boolStep i => .boolStep i
  | .lincomb a i₁ b i₂ => .lincomb a i₁ b i₂
  | .mulVar idx v => .mulVar idx v

private theorem pcLinesAux_reindex {R : Type} [CommRing R] {n : Nat}
    (ax₁ ax₂ : List (MvPolynomial (Fin n) R)) (f : Nat → Nat)
    (hf : ∀ j : Nat, ax₂.getD (f j) 0 = ax₁.getD j 0) :
    ∀ (steps : List (PCStep R n)) (acc : List (MvPolynomial (Fin n) R)),
      pcLinesAux ax₂ acc (steps.map (reindexPCStep f)) = pcLinesAux ax₁ acc steps
  | [], _ => rfl
  | s :: ss, acc => by
      simp only [List.map_cons, pcLinesAux]
      have hstep : pcEvalStep ax₂ acc (reindexPCStep f s) = pcEvalStep ax₁ acc s := by
        cases s with
        | axiomStep j => exact hf j
        | boolStep i => rfl
        | lincomb a i₁ b i₂ => rfl
        | mulVar idx v => rfl
      rw [hstep]
      exact pcLinesAux_reindex ax₁ ax₂ f hf ss _

/-- **Exact Axiom-Subset Monotonicity of `PCProof` (`pcProof_mono`):**
if every axiom in `ax₁` appears in `ax₂`, any `PCProof R ax₁` translates to a `PCProof R ax₂`
with identical derived lines, monomial size, and degree. -/
theorem pcProof_mono {R : Type} [CommRing R] {n : Nat}
    (ax₁ ax₂ : List (MvPolynomial (Fin n) R)) (hsub : ∀ p ∈ ax₁, p ∈ ax₂)
    (π : PCProof R ax₁) :
    ∃ π' : PCProof R ax₂, π'.size = π.size ∧ π'.deg = π.deg := by
  classical
  have hex : ∀ j : Nat, ∃ k : Nat, ax₂.getD k 0 = ax₁.getD j 0 := fun j => by
    by_cases hj : j < ax₁.length
    · have hmem : ax₁[j]'hj ∈ ax₂ := hsub _ (List.getElem_mem hj)
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨k, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkeq,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    · refine ⟨ax₂.length, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_refl _), Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
  let f : Nat → Nat := fun j => Classical.choose (hex j)
  have hf : ∀ j : Nat, ax₂.getD (f j) 0 = ax₁.getD j 0 := fun j => Classical.choose_spec (hex j)
  have hlines : pcLines ax₂ (π.steps.map (reindexPCStep f)) = pcLines ax₁ π.steps :=
    pcLinesAux_reindex ax₁ ax₂ f hf π.steps []
  refine ⟨⟨π.steps.map (reindexPCStep f), by rw [hlines]; exact π.last_one⟩, ?_, ?_⟩
  · dsimp only [PCProof.size]; rw [hlines]
  · dsimp only [PCProof.deg]; rw [hlines]

/-- Polynomial Calculus (`pcCNFSystem R`) is monotone under CNF clause inclusion. -/
theorem pcCNFSystem_monotone (R : Type) [CommRing R] [Nontrivial R] :
    MonotoneSystem (pcCNFSystem R) := by
  intro N c₁ c₂ hsub π
  have hsub' : ∀ p ∈ c₁.map (clausePoly R), p ∈ c₂.map (clausePoly R) := fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    exact List.mem_map.mpr ⟨c, hsub c hc, rfl⟩
  obtain ⟨π', hsz, _⟩ := pcProof_mono _ _ hsub' π
  exact ⟨π', le_of_eq hsz⟩

/-- Polynomial Calculus with Resolution (`pcrCNFSystem R`) is monotone under CNF clause inclusion. -/
theorem pcrCNFSystem_monotone (R : Type) [CommRing R] [Nontrivial R] :
    MonotoneSystem (pcrCNFSystem R) := by
  intro N c₁ c₂ hsub π
  have hsub' : ∀ p ∈ pcrAxioms R c₁, p ∈ pcrAxioms R c₂ := fun p hp => by
    dsimp only [pcrAxioms] at hp ⊢
    rcases List.mem_append.mp hp with hcl | htw
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcl
      exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hsub c hc, rfl⟩)
    · exact List.mem_append_right _ htw
  obtain ⟨π', hsz, _⟩ := pcProof_mono _ _ hsub' π
  exact ⟨π', le_of_eq hsz⟩

/-- **Truncation-Closed Universal All-Field Hardness (`nwAllFieldGen_trunc_hardFor_all_fields`):**
every stretching prefix truncation `truncGen nwAllFieldGen m' h1 h2` remains unconditionally hard
for `DAGRes`, `RegularRes`, `TreeRes`, and for `PCR_F` and `PC_F` over **every** field `F`. -/
theorem nwAllFieldGen_trunc_hardFor_all_fields (m' : Nat → Nat)
    (h1 : ∀ n, (nwAllFieldGen.circ n).inLen < m' n)
    (h2 : ∀ n, m' n ≤ (nwAllFieldGen.circ n).outputs.length) :
    HardFor dagResSystem (truncGen nwAllFieldGen m' h1 h2) ∧
    HardFor regularResSystem (truncGen nwAllFieldGen m' h1 h2) ∧
    HardFor treeResSystem (truncGen nwAllFieldGen m' h1 h2) ∧
    (∀ F : Type, [Field F] →
      HardFor (pcrCNFSystem F) (truncGen nwAllFieldGen m' h1 h2) ∧
      HardFor (pcCNFSystem F) (truncGen nwAllFieldGen m' h1 h2)) :=
  ⟨pcGen_compose_preserves_hardness dagResSystem_monotone nwAllFieldGen m' h1 h2
      nwAllFieldGen_hardFor_dagRes,
   pcGen_compose_preserves_hardness regularResSystem_monotone nwAllFieldGen m' h1 h2
      nwAllFieldGen_hardFor_regularRes,
   pcGen_compose_preserves_hardness treeResSystem_monotone nwAllFieldGen m' h1 h2
      nwAllFieldGen_hardFor_treeRes,
   fun F _ =>
     ⟨pcGen_compose_preserves_hardness (pcrCNFSystem_monotone F) nwAllFieldGen m' h1 h2
        (nwAllFieldGen_hardFor_all_fields F).1,
      pcGen_compose_preserves_hardness (pcCNFSystem_monotone F) nwAllFieldGen m' h1 h2
        (nwAllFieldGen_hardFor_all_fields F).2.1⟩⟩

/-- **Krajíček `PV₁` / `APC₁` `dWPHP` Witnessing & `AVOID` Bridge for Unconditional `NW` Generators
(`abrw_krajicek_pv1_dwphp_avoid_bridge`):**
connects our unconditional `NW` generator families (`abrwLinearPCGen`, `abrwXorAnd62PCGen`,
`nwAllFieldGen`) to the `AVOID` / `dWPHP` search-problem correspondence, `PV₁(α)`
pseudo-surjectivity iff no `PV₁(α)` KPT Student–Teacher witness, `APC₁(α)` provability of `rWPHP`,
and exact `KPT` game equivalence. -/
theorem abrw_krajicek_pv1_dwphp_avoid_bridge :
    (∀ (n : Nat) (b : Word),
      AvoidAndIntuitionisticBounds.avoidSearchProblem.rel
          (AvoidAndIntuitionisticBounds.encodeMultiCircuit (abrwLinearPCGen.circ n)) b ↔
        (b.length = 2 * (abrwLinearPCGen.circ n).inLen ∧
          FregeTautology (tauFormula (abrwLinearPCGen.circ n) b))) ∧
    (∀ (n : Nat) (b : Word),
      AvoidAndIntuitionisticBounds.avoidSearchProblem.rel
          (AvoidAndIntuitionisticBounds.encodeMultiCircuit (abrwXorAnd62PCGen.circ n)) b ↔
        (b.length = 2 * (abrwXorAnd62PCGen.circ n).inLen ∧
          FregeTautology (tauFormula (abrwXorAnd62PCGen.circ n) b))) ∧
    (∀ (n : Nat) (b : Word),
      AvoidAndIntuitionisticBounds.avoidSearchProblem.rel
          (AvoidAndIntuitionisticBounds.encodeMultiCircuit (nwAllFieldGen.circ n)) b ↔
        (b.length = (nwAllFieldGen.circ n).outputs.length ∧
          FregeTautology (tauFormula (nwAllFieldGen.circ n) b))) ∧
    (∀ Adm : OracleFamily → Prop,
      PseudoSurjectiveInPV1 Adm ↔ ¬ ∃ w : PV1Func true 1, PV1KPTWitness Adm w) ∧
    PseudoSurjectiveInPV1 (fun _ => True) ∧
    PV1APC1Proof [] [] pv1RwphpBody ∧
    (∀ (G : MultiOutputCircuit) (St : Student) (k : Nat),
      (gameCNF (k * blockWidth G St) G St k).Unsatisfiable ↔
        KPTWins G k (St.strategy G.inLen G.outputs.length)) :=
  ⟨unconditional_absrw_kpt_and_dwphp_corollaries.2.2.2.1,
   fun n b =>
     tau_dWPHPGen_iff_avoid abrwXorAnd62PCGen.circ
       (fun k => by rw [abrwXorAnd62PCGen_inLen]; omega)
       (fun k => by rw [abrwXorAnd62PCGen_inLen, abrwXorAnd62PCGen_outputs_length])
       n (abrwXorAnd62PCGen_wf n) (abrwXorAnd62PCGen_pure n) b,
   fun n b =>
     tau_avoid_instance_iff (nwAllFieldGen.circ n)
       (nwAllFieldCircuit_wf n) (nwAllFieldCircuit_pure n) (nwAllFieldGen.stretch n) b,
   pcGen_pseudo_surjective_in_pv1_iff_no_kpt_witness,
   generic_generator_pseudo_surjective_in_pv1,
   pv1_apc1_proves_rwphp,
   fun G St _ => gameCNF_unsat_iff_kptWins G St rfl⟩

/-! ## Section 4: Unified Four-Pillar Grand Atlas (`abrw_razborov_generator_grand_atlas`) -/

/-- **Unified Four-Pillar ABRW–Razborov Proof-Complexity Generator Grand Atlas
(`abrw_razborov_generator_grand_atlas`):**
synthesizes all four pillars of the unconditional expander `NW` generator program together with the
strictly conditional Razborov `EF` / `Frege` frontier:
1. **Pillar 1 (Unconditional `2^{Ω(n)}` `DAGRes` / `RegularRes` / `TreeRes` `NW` Hardness &
   Subspace/Row-Selection Closure):** all four linear-size generator families (`abrwLinearPCGen`,
   `abrwXorAnd62PCGen`, `abrwNonlinearQuadPCGen`, `nwAllFieldGen`) are unconditionally hard across
   Resolution, with row-submatrix closure and exact `k`-junta non-immunity.
2. **Pillar 2 (Unconditional All-Field `2^{Ω(n)}` `PC_F` / `PCR_F` / `AlgNS_F` Hardness,
   Characteristic-`2` Phase Transition, & `EF`/`Frege` Linear Collapse):** `abrwLinearPCGen`
   exhibits an exact characteristic-`2` phase transition and unconditional collapse in
   `AC⁰[2]`-Frege / `TC⁰`-Frege / `Frege` / `EF`, `nwMod3MaskedGen` is hard for `char F ≠ 3`,
   `nwAllFieldGen` (and every stretching prefix truncation thereof) is unconditionally hard across
   **every** `[Field F]`, and `PCR_{𝔽₂} ⋈_p PCR_{𝔽₃}`.
3. **Pillar 3 (Krajíček `PV₁` / `APC₁` `dWPHP` Witnessing, `AVOID`, & KPT Student–Teacher
   Bridge):** exact `AVOID`/`dWPHP` equivalence for `abrwLinearPCGen`, `abrwXorAnd62PCGen`, and
   `nwAllFieldGen`, `PV₁(α)` pseudo-surjectivity iff no KPT witness, and `APC₁(α)` provability.
4. **Pillar 4 (Strictly Conditional Razborov `EF` / `Frege` Frontier & `P/poly` Falsification
   Bridge):** `p_poly_upper_bound_breaks_nw_ef_conjecture` and
   `razborov_conjecture_implies_circuit_lb_and_ef_lb` (no unconditional `EF` lower bound or
   `NP ≠ coNP` is claimed). -/
theorem abrw_razborov_generator_grand_atlas :
    -- Pillar 1: Unconditional DAGRes / RegularRes / TreeRes hardness & subspace/junta closure
    ((abrwLinearPCGen.PolySize ∧ HardFor dagResSystem abrwLinearPCGen ∧
        HardFor regularResSystem abrwLinearPCGen ∧ HardFor treeResSystem abrwLinearPCGen ∧
        ¬ PolyBoundedOn dagResSystem abrwLinearPCGen) ∧
     (abrwXorAnd62PCGen.PolySize ∧ HardFor dagResSystem abrwXorAnd62PCGen ∧
        HardFor regularResSystem abrwXorAnd62PCGen ∧ HardFor treeResSystem abrwXorAnd62PCGen ∧
        ¬ PolyBoundedOn dagResSystem abrwXorAnd62PCGen) ∧
     (abrwNonlinearQuadPCGen.PolySize ∧ HardFor dagResSystem abrwNonlinearQuadPCGen ∧
        HardFor regularResSystem abrwNonlinearQuadPCGen ∧ HardFor treeResSystem abrwNonlinearQuadPCGen ∧
        ¬ PolyBoundedOn dagResSystem abrwNonlinearQuadPCGen) ∧
     (nwAllFieldGen.PolySize ∧ HardFor dagResSystem nwAllFieldGen ∧
        HardFor regularResSystem nwAllFieldGen ∧ HardFor treeResSystem nwAllFieldGen ∧
        ¬ PolyBoundedOn dagResSystem nwAllFieldGen) ∧
     (∀ {d k : Nat} {f : (Fin d → Bool) → Bool}, IsKJunta f k → ¬ IsKImmune f (k + 1))) ∧
    -- Pillar 2: All-field PC_F / PCR_F / AlgNS_F hardness, char-2 phase transition, & linear EF collapse
    ((∀ F : Type, [Field F] →
        ((2 : F) = 0 → PolyBoundedOn (pcCNFSystem F) abrwLinearPCGen ∧
          PolyBoundedOn (pcrCNFSystem F) abrwLinearPCGen) ∧
        ((2 : F) ≠ 0 → HardFor (pcrCNFSystem F) abrwLinearPCGen ∧
          HardFor (pcCNFSystem F) abrwLinearPCGen ∧ HardFor (algNSCNFSystem F) abrwLinearPCGen)) ∧
     (∀ F : Type, [Field F] → (3 : F) ≠ 0 →
        HardFor (pcrCNFSystem F) nwMod3MaskedGen ∧
        HardFor (pcCNFSystem F) nwMod3MaskedGen ∧
        HardFor (algNSCNFSystem F) nwMod3MaskedGen) ∧
     (∀ F : Type, [Field F] →
        HardFor (pcrCNFSystem F) nwAllFieldGen ∧
        HardFor (pcCNFSystem F) nwAllFieldGen ∧
        HardFor (algNSCNFSystem F) nwAllFieldGen) ∧
     (AlekhnovichRazborovExpanderPC.PIncomparable (pcrCNFSystem (ZMod 2)) (pcrCNFSystem (ZMod 3)) ∧
      AlekhnovichRazborovExpanderPC.PIncomparable (pcCNFSystem (ZMod 2)) (pcCNFSystem (ZMod 3))) ∧
     (PolyBoundedOn (ac02FregeSystem 6) abrwLinearPCGen ∧
      PolyBoundedOn fregeSystem abrwLinearPCGen ∧
      PolyBoundedOn efSystem abrwLinearPCGen ∧
      ¬ HardFor efSystem abrwLinearPCGen)) ∧
    -- Pillar 3: Krajíček PV₁ / APC₁ dWPHP witnessing & AVOID bridge
    ((∀ (n : Nat) (b : Word),
        AvoidAndIntuitionisticBounds.avoidSearchProblem.rel
            (AvoidAndIntuitionisticBounds.encodeMultiCircuit (nwAllFieldGen.circ n)) b ↔
          (b.length = (nwAllFieldGen.circ n).outputs.length ∧
            FregeTautology (tauFormula (nwAllFieldGen.circ n) b))) ∧
     (∀ Adm : OracleFamily → Prop,
        PseudoSurjectiveInPV1 Adm ↔ ¬ ∃ w : PV1Func true 1, PV1KPTWitness Adm w) ∧
     PseudoSurjectiveInPV1 (fun _ => True) ∧
     PV1APC1Proof [] [] pv1RwphpBody) ∧
    -- Pillar 4: Strictly conditional Razborov EF/Frege frontier & P/poly falsification bridge
    ((∀ (Q : CNFProofSystem) (g : PCGen),
        BussFregePHP.PSimulates efSystem Q → PolyBoundedOn Q g →
        PolyBoundedOn efSystem g ∧ ¬ HardFor efSystem g) ∧
     (∀ g : PCGen, HardFor efSystem g →
        HardFor fregeSystem g ∧ ¬ PolyBoundedSystem efSystem ∧ ¬ PolyBoundedSystem fregeSystem ∧
        ¬ PolyBoundedOn efSystem g) ∧
     (∀ (s invDenom : Nat → Nat), (∀ n, 1 ≤ s n) →
        ∀ (F : PRFEnsemble s), PRFSecure F invDenom →
          ∀ D : TruthTableProperty,
            ¬ (ConstructiveProperty D ∧ LargeDensity D invDenom ∧ CertifiesCircuitLB efSystem s D)) ∧
     (∀ g : PCGen, (∀ S : OptimalProofSystems.CookReckhowSystem, HardForVerifier S g) →
        ¬ (∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)))) := by
  have hp1 := abrw_dagRes_generator_lower_bound_summary
  have hp2 := abrw_algebraic_generator_lower_bound_summary
  have hp3 := abrw_krajicek_pv1_dwphp_avoid_bridge
  have hp4_f := p_poly_upper_bound_breaks_nw_ef_conjecture
  have hp4_c := razborov_conjecture_implies_circuit_lb_and_ef_lb
  exact ⟨⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2, fun hj => isKJunta_not_immune hj⟩,
    ⟨hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2,
     ⟨abrwLinearPCGen_polyBoundedOn_frege_and_ef.1.1,
      abrwLinearPCGen_polyBoundedOn_frege_and_ef.1.2.2.2.1,
      abrwLinearPCGen_polyBoundedOn_frege_and_ef.1.2.2.2.2.1,
      abrwLinearPCGen_polyBoundedOn_frege_and_ef.2.2.2.2.2.1⟩⟩,
    ⟨hp3.2.2.1, hp3.2.2.2.1, hp3.2.2.2.2.1, hp3.2.2.2.2.2.1⟩,
    ⟨hp4_f.1,
     fun g h => let r := hp4_c.1 g h; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩,
     hp4_c.2.1, hp4_c.2.2⟩⟩

end PNP.RazborovKernelGeneratorAtlas
