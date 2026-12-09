/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem

/-!
# Spectral-Analysis Lower-Bound Framework & Error Dependence for the INW PRG (`HPV '21/'24`)

This module establishes the spectral-analysis lower-bound framework and error-dependence seed
length lower bound from William M. Hoza, Edward Pyne, and Salil Vadhan, *Limitations of the
Impagliazzo–Nisan–Wigderson Pseudorandom Generator Against Permutation Branching Programs*
(*COCOON 2021*, LNCS 13025, `doi:10.1007/978-3-030-89543-3_1`; *Algorithmica* 86:3153–3185,
2024, `doi:10.1007/s00453-024-01251-2`), directly on top of the repository's live
`INW94SpectralExpanderCore` and `INW94RecursiveGeneratorCore` graph and ROBP carriers.

## Main Contents

1. **Undirected Spectral Expanders & INW Graph Towers (`Section 1`, Definitions 2.1–2.5):**
   - `walkMat`, `IsSymmetricWalk`, `IsUndirectedSpectral`, `completeGraph`, `idGraph`, and
     `INWGraphTower d₀ ℓ` built over `INW94RecursiveGeneratorCore.Seed`, `Word`, and `Prog`.
   - Defines `SatisfiesConstraint`, minimal seed length `sINW d₀ ℓ lam`, `IsPermProg`,
     `FoolsPermROBP`, `SpecNormLe`, `FoolsPermROBPSpectral`, `IsHSGPermROBP`, and
     `IsHSGGeneralROBP`, with exact monotonicity `sINW_mono` and embedding into `INWTower`.
2. **Frobenius-Trace Degree–Expansion Bound & Refutations (`Section 2`, Proposition 2.6):**
   - Proves the trace bound `((|V| - |L|) / (|L| * (|V| - 1))) ≤ lam ^ 2` directly from
     `IsSpectral` on centered standard basis vectors without diagonalization.
   - Establishes the repaired degree bound `min (1 / (2 * lam ^ 2)) ((|V| + 1) / 2) ≤ |L|` and
     formalizes explicit counterexamples (the Petersen graph `V = 10, d = 3, λ = 2 / 3` and the
     5-cycle `C₅`) refuting the published `2 / λ²` constant (which gives `9 / 2 > 3` on Petersen).
3. **Dense-Graph Peeling (`Section 3`, Lemma 2.7):**
   - Proves per-tower dense-graph peeling (`hpv24_lemma2_7_tower`) and the uniform `sINW`
     lower bound (`hpv24_lemma2_7_sINW_uniform`) using repaired Proposition 2.6 and exact
     `p_{i+1} ≥ p_i^{3/2}` growth (`(3 / 2)^2 = 9 / 4 > 2`).
4. **Tensor-Product Expansion (`Section 4`, Definition 2.8 & Proposition 2.9):**
   - Constructs `tensorGraph` and `tensorGraphFin`, proves `IsUndirectedSpectral` with exact
     bound `max lam₁ lam₂` via orthogonal decomposition, and proves tightness in both factors.
5. **Rational Convex Combinations & Error Dependence (`Section 5`, Def. 3.3, Lem. 3.2, Thm. 3.1):**
   - Constructs `convexCombGraph` and `lazyCompleteGraph` (`μ I + (1 - μ) J`).
   - Proves repaired Lemma 3.2 (`hpv24_lemma3_2`) for general alphabet `d ≥ 2` using
     `T = {0, ..., ⌊d / 2⌋ - 1}`, plus the explicit `d = 2` counterexample showing the printed
     `T = {0, ..., ⌊d / 2⌋}` collapses the parity distinguisher to `0`.
   - Proves repaired Theorem 3.1 (`hpv24_theorem3_1`) with corrected threshold `1 / (18 * ε²)`
     and full prefix range `i < t`, yielding `((ℓ - t) : ℝ) * log₂(1 / ε) / 8 ≤ sINW d ℓ lam`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

namespace PNP.HPV24SpectralINWLowerBoundCore

open scoped BigOperators Matrix
open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem

/-! ## Section 1: Undirected Regular Graphs, Walk Matrices, & INW Graph Towers -/

section UndirectedGraphs

variable {V : Type} {L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- The normalized random-walk transition matrix `(walkMat G) u v = Pr_e[G.nbr u e = v]` of a
labelled graph. -/
noncomputable def walkMat (G : LabelledGraph V L) : Matrix V V ℝ :=
  fun u v => avg (fun e : L => if G.nbr u e = v then (1 : ℝ) else 0)

/-- The walk operator equals matrix-vector multiplication by `walkMat G`. -/
theorem walk_eq_mulVec (G : LabelledGraph V L) (g : V → ℝ) (u : V) :
    walk G g u = ∑ v : V, walkMat G u v * g v := by
  unfold walk walkMat
  have h : (fun e : L => g (G.nbr u e)) =
      fun e : L => ∑ v : V, (if G.nbr u e = v then (1 : ℝ) else 0) * g v := by
    funext e
    simp
  rw [h, avg_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [avg_mul_const]

/-- Entries of `walkMat G` are nonnegative. -/
theorem walkMat_nonneg (G : LabelledGraph V L) (u v : V) : 0 ≤ walkMat G u v :=
  avg_nonneg fun e => by split_ifs <;> norm_num

/-- Every row of `walkMat G` sums to `1` when the label set is nonempty. -/
theorem walkMat_row_sum [Nonempty L] (G : LabelledGraph V L) (u : V) :
    ∑ v : V, walkMat G u v = 1 := by
  have h := walk_eq_mulVec G (fun _ => 1) u
  rw [walk_const] at h
  simpa using h.symm

/-- Entry `(u, v)` of `walkMat G` equals the number of edges from `u` to `v` divided by `|L|`. -/
theorem walkMat_eq_card_div (G : LabelledGraph V L) (u v : V) :
    walkMat G u v =
      ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) / (Fintype.card L : ℝ) := by
  unfold walkMat avg
  rw [Finset.sum_boole]

/-- A labelled graph is undirected (symmetric) when its normalized walk matrix is symmetric:
for every pair of vertices `u, v`, the fraction of edges from `u` to `v` equals that from `v`
to `u`. -/
def IsSymmetricWalk (G : LabelledGraph V L) : Prop :=
  ∀ u v : V, walkMat G u v = walkMat G v u

/-- Every undirected (symmetric-walk) graph is in-regular. -/
theorem IsSymmetricWalk.inRegular [Nonempty L] {G : LabelledGraph V L} (hG : IsSymmetricWalk G) :
    InRegular G := by
  intro g
  have hsum : ∑ u : V, walk G g u = ∑ v : V, g v := by
    have h1 : ∑ u : V, walk G g u = ∑ u : V, ∑ v : V, walkMat G v u * g v :=
      Finset.sum_congr rfl fun u _ => by
        rw [walk_eq_mulVec]
        exact Finset.sum_congr rfl fun v _ => by rw [hG u v]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, walkMat_row_sum G v, one_mul]
  unfold avg
  rw [hsum]

/-- Symmetric-walk matrices are self-adjoint under the standard inner product on `V → ℝ`. -/
theorem IsSymmetricWalk.sum_mul_walk {G : LabelledGraph V L} (hG : IsSymmetricWalk G)
    (f g : V → ℝ) : ∑ u : V, f u * walk G g u = ∑ u : V, walk G f u * g u := by
  simp_rw [walk_eq_mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hG u v]
  ring

omit [DecidableEq V] in
/-- Every in-regular graph contracts the `L₂` average of any real function (`‖W g‖₂ ≤ ‖g‖₂`). -/
theorem inRegular_avg_walk_sq_le [Nonempty L] {G : LabelledGraph V L} (hG : InRegular G)
    (g : V → ℝ) : avg (fun u => walk G g u ^ 2) ≤ avg (fun u => g u ^ 2) := by
  have hpt : ∀ u : V, walk G g u ^ 2 ≤ walk G (fun x => g x ^ 2) u := by
    intro u
    have hcs := avg_mul_sq_le (fun _ : L => (1 : ℝ)) (fun e : L => g (G.nbr u e))
    simp only [one_mul, one_pow, avg_const] at hcs
    exact hcs
  calc avg (fun u => walk G g u ^ 2)
      ≤ avg (walk G (fun x => g x ^ 2)) := avg_mono hpt
    _ = avg (fun x => g x ^ 2) := hG (fun x => g x ^ 2)

/-- `IsSpectral` is monotone in the spectral parameter. -/
theorem isSpectral_mono {G : LabelledGraph V L} {lam lam' : ℝ}
    (hG : IsSpectral G lam) (hle : lam ≤ lam') : IsSpectral G lam' := by
  obtain ⟨h0, hreg, hspec⟩ := hG
  refine ⟨h0.trans hle, hreg, fun g hg => (hspec g hg).trans ?_⟩
  have hsq : lam ^ 2 ≤ lam' ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hsq (avg_nonneg fun _ => sq_nonneg _)

/-- Transporting a graph along a vertex equivalence preserves the walk matrix up to relabelling. -/
theorem walkMat_transport {V' : Type} [Fintype V'] [DecidableEq V'] (G : LabelledGraph V L)
    (e : V ≃ V') (u v : V') :
    walkMat (G.transport e) u v = walkMat G (e.symm u) (e.symm v) := by
  unfold walkMat LabelledGraph.transport
  congr 1
  funext l
  simp [← Equiv.eq_symm_apply]

/-- Transporting a graph along a vertex equivalence preserves symmetry. -/
theorem IsSymmetricWalk.transport {V' : Type} [Fintype V'] [DecidableEq V']
    {G : LabelledGraph V L} (hG : IsSymmetricWalk G) (e : V ≃ V') :
    IsSymmetricWalk (G.transport e) := by
  intro u v
  rw [walkMat_transport, walkMat_transport, hG]

/-- Transporting a graph along a vertex equivalence preserves the walk operator. -/
theorem walk_transport {V' : Type} [Fintype V'] (G : LabelledGraph V L) (e : V ≃ V')
    (g : V' → ℝ) (u : V') :
    walk (G.transport e) g u = walk G (fun x => g (e x)) (e.symm u) := rfl

/-- Transporting a graph along a vertex equivalence preserves `IsSpectral`. -/
theorem isSpectral_transport {V' : Type} [Fintype V'] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (e : V ≃ V') : IsSpectral (G.transport e) lam := by
  obtain ⟨h0, hreg, hspec⟩ := hG
  refine ⟨h0, ?_, ?_⟩
  · intro g
    rw [← avg_equiv e, ← avg_equiv e g]
    have hfun : (fun x => walk (G.transport e) g (e x)) = walk G (fun x => g (e x)) := by
      funext x
      simp [walk_transport]
    rw [hfun]
    exact hreg (fun x => g (e x))
  · intro g hg
    have hg' : avg (fun x => g (e x)) = 0 := by rw [avg_equiv e g]; exact hg
    rw [← avg_equiv e (fun u => walk (G.transport e) g u ^ 2),
      ← avg_equiv e (fun u => g u ^ 2)]
    have hfun : (fun x => walk (G.transport e) g (e x) ^ 2) =
        fun x => walk G (fun y => g (e y)) x ^ 2 := by
      funext x
      simp [walk_transport]
    rw [hfun]
    exact hspec (fun x => g (e x)) hg'

/-- Relabelling edge labels along an equivalence preserves the walk matrix. -/
def relabelEdges {L' : Type} (G : LabelledGraph V L) (e : L' ≃ L) : LabelledGraph V L' :=
  ⟨fun u l => G.nbr u (e l)⟩

/-- Relabelling edges leaves the walk operator unchanged. -/
theorem walk_relabelEdges {L' : Type} [Fintype L'] (G : LabelledGraph V L) (e : L' ≃ L)
    (g : V → ℝ) (u : V) : walk (relabelEdges G e) g u = walk G g u :=
  avg_equiv e (fun l => g (G.nbr u l))

/-- Relabelling edges leaves the walk matrix unchanged. -/
theorem walkMat_relabelEdges {L' : Type} [Fintype L'] (G : LabelledGraph V L) (e : L' ≃ L)
    (u v : V) : walkMat (relabelEdges G e) u v = walkMat G u v :=
  avg_equiv e (fun l => if G.nbr u l = v then (1 : ℝ) else 0)

/-- Relabelling edges preserves `IsSymmetricWalk`. -/
theorem isSymmetricWalk_relabelEdges {L' : Type} [Fintype L'] {G : LabelledGraph V L}
    (hG : IsSymmetricWalk G) (e : L' ≃ L) : IsSymmetricWalk (relabelEdges G e) := by
  intro u v
  rw [walkMat_relabelEdges, walkMat_relabelEdges, hG]

/-- Relabelling edges preserves `IsSpectral`. -/
theorem isSpectral_relabelEdges {L' : Type} [Fintype L'] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (e : L' ≃ L) : IsSpectral (relabelEdges G e) lam := by
  obtain ⟨h0, hreg, hspec⟩ := hG
  refine ⟨h0, fun g => ?_, fun g hg => ?_⟩
  · have : walk (relabelEdges G e) g = walk G g := funext fun u => walk_relabelEdges G e g u
    rw [this]; exact hreg g
  · have : walk (relabelEdges G e) g = walk G g := funext fun u => walk_relabelEdges G e g u
    rw [this]; exact hspec g hg

/-- An undirected `lam`-spectral expander: symmetric walk matrix and spectral expansion `≤ lam`. -/
def IsUndirectedSpectral (G : LabelledGraph V L) (lam : ℝ) : Prop :=
  IsSymmetricWalk G ∧ IsSpectral G lam

/-- `IsUndirectedSpectral` is monotone in `lam`. -/
theorem IsUndirectedSpectral.mono {G : LabelledGraph V L} {lam lam' : ℝ}
    (hG : IsUndirectedSpectral G lam) (hle : lam ≤ lam') : IsUndirectedSpectral G lam' :=
  ⟨hG.1, isSpectral_mono hG.2 hle⟩

/-- `IsUndirectedSpectral` is preserved under vertex transport. -/
theorem IsUndirectedSpectral.transport {V' : Type} [Fintype V'] [DecidableEq V']
    {G : LabelledGraph V L} {lam : ℝ} (hG : IsUndirectedSpectral G lam) (e : V ≃ V') :
    IsUndirectedSpectral (G.transport e) lam :=
  ⟨hG.1.transport e, isSpectral_transport hG.2 e⟩

/-- `IsUndirectedSpectral` is preserved under edge relabelling. -/
theorem IsUndirectedSpectral.relabelEdges {L' : Type} [Fintype L'] {G : LabelledGraph V L}
    {lam : ℝ} (hG : IsUndirectedSpectral G lam) (e : L' ≃ L) :
    IsUndirectedSpectral (relabelEdges G e) lam :=
  ⟨isSymmetricWalk_relabelEdges hG.1 e, isSpectral_relabelEdges hG.2 e⟩

/-- Every undirected (symmetric-walk) graph with nonempty label set is a `1`-spectral expander. -/
theorem IsSymmetricWalk.isUndirectedSpectral_one [Nonempty L] {G : LabelledGraph V L}
    (hG : IsSymmetricWalk G) : IsUndirectedSpectral G 1 :=
  ⟨hG, zero_le_one, hG.inRegular, fun g _ => by
    simpa [one_pow, one_mul] using inRegular_avg_walk_sq_le hG.inRegular g⟩

/-- The complete graph `J_V` with self-loops on a finite vertex set `V`, with edge labels
`Fin (Fintype.card V)` via `Fintype.equivFin V`. -/
noncomputable def completeGraph (V : Type) [Fintype V] : LabelledGraph V (Fin (Fintype.card V)) :=
  ⟨fun _ e => (Fintype.equivFin V).symm e⟩

/-- Walking on `completeGraph V` averages `g` uniformly over `V`. -/
theorem walk_completeGraph (V : Type) [Fintype V] (g : V → ℝ) (u : V) :
    walk (completeGraph V) g u = avg g := by
  unfold walk completeGraph
  exact avg_equiv (Fintype.equivFin V).symm g

/-- Every entry of `walkMat (completeGraph V)` equals `1 / |V|`. -/
theorem walkMat_completeGraph (V : Type) [Fintype V] [DecidableEq V] (u v : V) :
    walkMat (completeGraph V) u v = 1 / (Fintype.card V : ℝ) := by
  unfold walkMat completeGraph
  rw [avg_equiv (Fintype.equivFin V).symm (fun w => if w = v then (1 : ℝ) else 0)]
  unfold avg
  simp [one_div]

/-- `completeGraph V` is an undirected `0`-spectral expander. -/
theorem completeGraph_isUndirectedSpectral (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    IsUndirectedSpectral (completeGraph V) 0 := by
  refine ⟨fun u v => by rw [walkMat_completeGraph, walkMat_completeGraph], le_rfl, ?_, ?_⟩
  · intro g
    have : walk (completeGraph V) g = fun _ => avg g := funext fun u => walk_completeGraph V g u
    rw [this, avg_const]
  · intro g hg
    have : walk (completeGraph V) g = fun _ => 0 := funext fun u => by
      rw [walk_completeGraph, hg]
    rw [this]
    simp [avg]

/-- The 1-regular self-loop graph `I_V` on vertex set `V`. -/
def idGraph (V : Type) : LabelledGraph V (Fin 1) :=
  ⟨fun u _ => u⟩

/-- Walking on `idGraph V` is the identity operator. -/
theorem walk_idGraph (V : Type) (g : V → ℝ) (u : V) :
    walk (idGraph V) g u = g u := by
  unfold walk idGraph
  exact avg_const (g u)

/-- `walkMat (idGraph V)` is the identity matrix. -/
theorem walkMat_idGraph (V : Type) [Fintype V] [DecidableEq V] (u v : V) :
    walkMat (idGraph V) u v = if u = v then 1 else 0 := by
  unfold walkMat idGraph
  exact avg_const (α := Fin 1) (if u = v then (1 : ℝ) else 0)

/-- `idGraph V` is an undirected `1`-spectral expander. -/
theorem idGraph_isUndirectedSpectral (V : Type) [Fintype V] [DecidableEq V] :
    IsUndirectedSpectral (idGraph V) 1 := by
  refine ⟨fun u v => ?_, zero_le_one, fun g => ?_, fun g _ => ?_⟩
  · rw [walkMat_idGraph, walkMat_idGraph]; by_cases h : u = v <;> simp [h, eq_comm]
  · have : walk (idGraph V) g = g := funext fun u => walk_idGraph V g u
    rw [this]
  · have : walk (idGraph V) g = g := funext fun u => walk_idGraph V g u
    rw [this]; simp

end UndirectedGraphs

section INWTowerFramework

/-- Extended level-`k` label family of an `ℓ`-level INW graph tower: `Fin (deg k)` for `k < ℓ`
and `Fin 1` above `ℓ`, enabling direct reuse of `INW94RecursiveGeneratorCore.Seed`. -/
def extLab (ℓ : ℕ) (deg : Fin ℓ → ℕ) (k : ℕ) : Type :=
  if h : k < ℓ then Fin (deg ⟨k, h⟩) else Fin 1

/-- `extLab` is finite at every level. -/
instance extLab.instFintype (ℓ : ℕ) (deg : Fin ℓ → ℕ) (k : ℕ) : Fintype (extLab ℓ deg k) := by
  unfold extLab
  split_ifs
  · exact inferInstance
  · exact inferInstance

/-- `extLab` has decidable equality at every level. -/
instance extLab.instDecEq (ℓ : ℕ) (deg : Fin ℓ → ℕ) (k : ℕ) : DecidableEq (extLab ℓ deg k) := by
  unfold extLab
  split_ifs
  · exact inferInstance
  · exact inferInstance

/-- `extLab` is nonempty whenever every degree is positive. -/
theorem extLabNonempty {ℓ : ℕ} {deg : Fin ℓ → ℕ} (hpos : ∀ i, 0 < deg i) (k : ℕ) :
    Nonempty (extLab ℓ deg k) := by
  unfold extLab
  split_ifs with h
  · exact ⟨⟨0, hpos ⟨k, h⟩⟩⟩
  · exact ⟨⟨0, Nat.one_pos⟩⟩

/-- Canonical equivalence between `extLab ℓ deg i.1` and `Fin (deg i)`. -/
def extLabEquiv {ℓ : ℕ} (deg : Fin ℓ → ℕ) (i : Fin ℓ) : extLab ℓ deg i.1 ≃ Fin (deg i) :=
  Equiv.cast (by unfold extLab; simp [i.2])

/-- Cardinality of `extLab` below `ℓ` equals `deg`. -/
theorem card_extLab_of_lt {ℓ : ℕ} (deg : Fin ℓ → ℕ) (i : Fin ℓ) :
    Fintype.card (extLab ℓ deg i.1) = deg i := by
  rw [Fintype.card_congr (extLabEquiv deg i), Fintype.card_fin]

/-- **An `ℓ`-level INW graph family (`Definition 2.4`).**
Consists of positive degrees `deg : Fin ℓ → ℕ` and auxiliary labelled graphs `graph i` on the
level-`i` seed space `Seed (Fin d₀) (extLab ℓ deg) i.1` with label set `Fin (deg i)`. -/
structure INWGraphTower (d₀ ℓ : ℕ) : Type where
  -- Out-degree `d_{i+1}` of the `i`-th auxiliary graph (`0`-indexed).
  deg : Fin ℓ → ℕ
  -- Every auxiliary graph has positive degree.
  deg_pos : ∀ i : Fin ℓ, 0 < deg i
  -- Auxiliary graph `H_{i+1}` on the level-`i` seed set.
  graph : (i : Fin ℓ) → LabelledGraph (Seed (Fin d₀) (extLab ℓ deg) i.1) (Fin (deg i))

/-- Decidable equality on the level-`k` seed space of an `INWGraphTower`. -/
instance seedInstDecEq {Sym : Type} {Lab : ℕ → Type} [DecidableEq Sym] [∀ k, DecidableEq (Lab k)] :
    (k : ℕ) → DecidableEq (Seed Sym Lab k)
  | 0 => inferInstanceAs (DecidableEq Sym)
  | k + 1 =>
    haveI := seedInstDecEq (Sym := Sym) (Lab := Lab) k
    inferInstanceAs (DecidableEq (Seed Sym Lab k × Lab k))

/-- Number of level-`k` seeds in an `INWGraphTower`. -/
def INWGraphTower.seedCardAt {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) (k : ℕ) : ℕ :=
  Fintype.card (Seed (Fin d₀) (extLab ℓ T.deg) k)

/-- Level `0` has `d₀` seeds. -/
theorem INWGraphTower.seedCardAt_zero {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) :
    T.seedCardAt 0 = d₀ := by
  simp [INWGraphTower.seedCardAt, Seed.card_zero]

/-- Advancing from level `i` to level `i + 1` multiplies the seed count by `T.deg i`. -/
theorem INWGraphTower.seedCardAt_succ {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) (i : Fin ℓ) :
    T.seedCardAt (i.1 + 1) = T.seedCardAt i.1 * T.deg i := by
  unfold INWGraphTower.seedCardAt
  rw [Seed.card_succ, card_extLab_of_lt]

/-- Seed counts are monotonically nondecreasing across levels `k ≤ ℓ`. -/
theorem INWGraphTower.seedCardAt_mono {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ ℓ) : T.seedCardAt a ≤ T.seedCardAt b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ha : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < ℓ := by omega
      have h1 := ih ha (by omega)
      rw [T.seedCardAt_succ ⟨b, hb'⟩]
      exact h1.trans (Nat.le_mul_of_pos_right _ (T.deg_pos ⟨b, hb'⟩))

/-- Every level `k ≤ ℓ` has at least `d₀` seeds. -/
theorem INWGraphTower.d0_le_seedCardAt {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) {k : ℕ} (hk : k ≤ ℓ) :
    d₀ ≤ T.seedCardAt k := by
  simpa [T.seedCardAt_zero] using T.seedCardAt_mono (Nat.zero_le k) hk

/-- Total seed count of `T` at the top level `ℓ`. -/
def INWGraphTower.seedCard {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) : ℕ :=
  T.seedCardAt ℓ

/-- Exact product formula for `T.seedCardAt k` (`k ≤ ℓ`). -/
theorem INWGraphTower.seedCardAt_eq_prod {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) :
    ∀ k : ℕ, k ≤ ℓ →
      T.seedCardAt k = d₀ * ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 < k), T.deg i
  | 0, _ => by
    simp [INWGraphTower.seedCardAt_zero]
  | k + 1, hk => by
    have hk' : k < ℓ := by omega
    rw [T.seedCardAt_succ ⟨k, hk'⟩, T.seedCardAt_eq_prod k (by omega), mul_assoc]
    congr 1
    have hfilt : Finset.univ.filter (fun i : Fin ℓ => i.1 < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter (fun i : Fin ℓ => i.1 < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk'⟩ : Fin ℓ) ∉ Finset.univ.filter (fun i : Fin ℓ => i.1 < k) := by
      simp
    rw [hfilt, Finset.prod_insert hnotmem, mul_comm]

/-- Exact product formula for the total seed count `d₀ * ∏ i, deg i`. -/
theorem INWGraphTower.seedCard_eq_prod {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) :
    T.seedCard = d₀ * ∏ i : Fin ℓ, T.deg i := by
  have h := T.seedCardAt_eq_prod ℓ le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin ℓ => i.1 < ℓ) = Finset.univ := by
    ext i; simp [i.2]
  rw [hfilt] at h
  exact h

/-- Seed length `log₂(d₀ * ∏_{i < ℓ} d_{i+1})` of an `INWGraphTower`. -/
noncomputable def INWGraphTower.seedLen {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) : ℝ :=
  Real.logb 2 (T.seedCard : ℝ)

/-- Additive decomposition of `seedLen`: `log₂ d₀ + ∑ i, log₂(deg i)`. -/
theorem INWGraphTower.seedLen_eq_sum {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) (T : INWGraphTower d₀ ℓ) :
    T.seedLen = Real.logb 2 (d₀ : ℝ) + ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) := by
  unfold INWGraphTower.seedLen
  rw [T.seedCard_eq_prod]
  have hd0' : (d₀ : ℝ) ≠ 0 := by positivity
  have hprod : (∏ i : Fin ℓ, (T.deg i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (T.deg_pos i).ne'
  push_cast
  rw [Real.logb_mul hd0' hprod]
  congr 1
  simp only [Real.logb]
  rw [Real.log_prod fun i _ => by exact_mod_cast (T.deg_pos i).ne', Finset.sum_div]

/-- Recursive INW generator evaluation `genAt T k : Seed k → Word (Fin d₀) k` for `k ≤ ℓ`. -/
def INWGraphTower.genAt {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) :
    (k : ℕ) → k ≤ ℓ → Seed (Fin d₀) (extLab ℓ T.deg) k → Word (Fin d₀) k
  | 0, _, x => x
  | k + 1, hk, z =>
    have hk' : k < ℓ := by omega
    let p : Seed (Fin d₀) (extLab ℓ T.deg) k × extLab ℓ T.deg k := z
    let left := T.genAt k (by omega) p.1
    let right := T.genAt k (by omega) ((T.graph ⟨k, hk'⟩).nbr p.1 (extLabEquiv T.deg ⟨k, hk'⟩ p.2))
    ((left, right) : Word (Fin d₀) k × Word (Fin d₀) k)

/-- Top-level INW generator map `Seed ℓ → Word (Fin d₀) ℓ` of `T`. -/
def INWGraphTower.gen {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) :
    Seed (Fin d₀) (extLab ℓ T.deg) ℓ → Word (Fin d₀) ℓ :=
  T.genAt ℓ le_rfl

/-- Expected transition matrix of a branching program `P` under `T.genAt k`. -/
noncomputable def INWGraphTower.genMatAt {d₀ ℓ w : ℕ} (T : INWGraphTower d₀ ℓ) (k : ℕ)
    (hk : k ≤ ℓ) (P : Prog w (Fin d₀) k) : Matrix (Fin w) (Fin w) ℝ :=
  avgMat (fun z : Seed (Fin d₀) (extLab ℓ T.deg) k => transMat P (T.genAt k hk z))

/-- Expected transition matrix of a branching program `P` under `T.gen`. -/
noncomputable def INWGraphTower.genMat {d₀ ℓ w : ℕ} (T : INWGraphTower d₀ ℓ)
    (P : Prog w (Fin d₀) ℓ) : Matrix (Fin w) (Fin w) ℝ :=
  T.genMatAt ℓ le_rfl P

/-- Acceptance probability of `P` from start state `s` with accept set `acc` under `T.gen`. -/
noncomputable def INWGraphTower.genAccept {d₀ ℓ w : ℕ} (T : INWGraphTower d₀ ℓ)
    (P : Prog w (Fin d₀) ℓ) (s : Fin w) (acc : Finset (Fin w)) : ℝ :=
  avg (fun z : Seed (Fin d₀) (extLab ℓ T.deg) ℓ => if run P s (T.gen z) ∈ acc then (1 : ℝ) else 0)

/-- `T.genAccept` equals the sum of the `s`-th row entries of `T.genMat` over `acc`. -/
theorem INWGraphTower.genAccept_eq_sum {d₀ ℓ w : ℕ} (T : INWGraphTower d₀ ℓ)
    (P : Prog w (Fin d₀) ℓ) (s : Fin w) (acc : Finset (Fin w)) :
    T.genAccept P s acc = ∑ t ∈ acc, T.genMat P s t :=
  avg_accept_eq_sum P T.gen s acc

/-- A graph tower `T` satisfies a spectral constraint `lam : Fin ℓ → ℝ` (`Definition 2.5`)
when every auxiliary graph `T.graph i` is an undirected `lam i`-spectral expander. -/
def SatisfiesConstraint {d₀ ℓ : ℕ} (T : INWGraphTower d₀ ℓ) (lam : Fin ℓ → ℝ) : Prop :=
  ∀ i : Fin ℓ, IsUndirectedSpectral (T.graph i) (lam i)

/-- Every constrained tower embeds directly into `INW94RecursiveGeneratorCore.INWTower`, with
identical level-`k` generator outputs for all `k ≤ ℓ`. -/
noncomputable def INWGraphTower.toINWTower {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) (T : INWGraphTower d₀ ℓ)
    {lam : Fin ℓ → ℝ} (hT : SatisfiesConstraint T lam) :
    INWTower (Fin d₀) (extLab ℓ T.deg) where
  graph k :=
    if h : k < ℓ then relabelEdges (T.graph ⟨k, h⟩) (extLabEquiv T.deg ⟨k, h⟩)
    else ⟨fun u _ => u⟩
  lam k := if h : k < ℓ then lam ⟨k, h⟩ else 1
  lam_nonneg k := by
    split_ifs with h
    · exact (hT ⟨k, h⟩).2.1
    · exact zero_le_one
  mixing k := by
    haveI : Nonempty (Fin d₀) := ⟨⟨0, hd₀⟩⟩
    haveI : ∀ j, Nonempty (extLab ℓ T.deg j) := extLabNonempty T.deg_pos
    split_ifs with h
    · exact expander_mixing_lemma (isSpectral_relabelEdges (hT ⟨k, h⟩).2 (extLabEquiv T.deg ⟨k, h⟩))
    · have hspec : IsSpectral (⟨fun u _ => u⟩ :
          LabelledGraph (Seed (Fin d₀) (extLab ℓ T.deg) k) (extLab ℓ T.deg k)) 1 := by
        refine ⟨zero_le_one, fun g => ?_, fun g _ => ?_⟩
        · have hw : walk (⟨fun u _ => u⟩ :
              LabelledGraph (Seed (Fin d₀) (extLab ℓ T.deg) k) (extLab ℓ T.deg k)) g = g :=
            funext fun u => avg_const (g u)
          rw [hw]
        · have hw : walk (⟨fun u _ => u⟩ :
              LabelledGraph (Seed (Fin d₀) (extLab ℓ T.deg) k) (extLab ℓ T.deg k)) g = g :=
            funext fun u => avg_const (g u)
          rw [hw]; simp
      exact expander_mixing_lemma hspec

/-- `T.genAt` coincides identically with `INW94RecursiveGeneratorCore.inwGen T.toINWTower`. -/
theorem INWGraphTower.genAt_eq_inwGen {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) (T : INWGraphTower d₀ ℓ)
    {lam : Fin ℓ → ℝ} (hT : SatisfiesConstraint T lam) :
    ∀ (k : ℕ) (hk : k ≤ ℓ) (z : Seed (Fin d₀) (extLab ℓ T.deg) k),
      T.genAt k hk z = inwGen (T.toINWTower hd₀ hT) k z
  | 0, _, _ => rfl
  | k + 1, hk, z => by
    have hk' : k < ℓ := by omega
    obtain ⟨z1, e⟩ := (z : Seed (Fin d₀) (extLab ℓ T.deg) k × extLab ℓ T.deg k)
    change (T.genAt k (by omega) z1,
      T.genAt k (by omega) ((T.graph ⟨k, hk'⟩).nbr z1 (extLabEquiv T.deg ⟨k, hk'⟩ e))) =
      (inwGen (T.toINWTower hd₀ hT) k z1,
        inwGen (T.toINWTower hd₀ hT) k (((T.toINWTower hd₀ hT).graph k).nbr z1 e))
    rw [T.genAt_eq_inwGen hd₀ hT k (by omega) z1, T.genAt_eq_inwGen hd₀ hT k (by omega)]
    simp [INWGraphTower.toINWTower, hk', relabelEdges]

/-- The all-complete-graph tower `J_{d₀}, J_{d₀²}, ..., J_{d₀^{2^{ℓ-1}}}`, which has degree
`d₀ ^ (2 ^ i)` at level `i` and spectral expansion `0` at every level. -/
noncomputable def completeTower (d₀ ℓ : ℕ) (hd₀ : 0 < d₀) : INWGraphTower d₀ ℓ where
  deg i := d₀ ^ (2 ^ i.1)
  deg_pos i := Nat.pow_pos hd₀
  graph i :=
    have hcard : Fintype.card (Seed (Fin d₀) (extLab ℓ (fun j : Fin ℓ => d₀ ^ (2 ^ j.1))) i.1) =
        d₀ ^ (2 ^ i.1) := by
      have aux : ∀ k : ℕ, k ≤ ℓ →
          Fintype.card (Seed (Fin d₀) (extLab ℓ (fun j : Fin ℓ => d₀ ^ (2 ^ j.1))) k) =
            d₀ ^ (2 ^ k) := by
        intro k hk
        induction k with
        | zero => simp [Seed.card_zero]
        | succ k ih =>
          rw [Seed.card_succ, ih (by omega), card_extLab_of_lt (fun j : Fin ℓ => d₀ ^ (2 ^ j.1))
            ⟨k, by omega⟩, ← pow_add, pow_succ, mul_two]
      exact aux i.1 i.2.le
    relabelEdges (completeGraph (Seed (Fin d₀) (extLab ℓ (fun j : Fin ℓ => d₀ ^ (2 ^ j.1))) i.1))
      (finCongr hcard.symm)

/-- `completeTower` satisfies every nonnegative spectral constraint `lam`. -/
theorem completeTower_satisfiesConstraint {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) {lam : Fin ℓ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : SatisfiesConstraint (completeTower d₀ ℓ hd₀) lam := by
  intro i
  haveI : Nonempty (Fin d₀) := ⟨⟨0, hd₀⟩⟩
  haveI : ∀ k, Nonempty (extLab ℓ (completeTower d₀ ℓ hd₀).deg k) :=
    extLabNonempty (completeTower d₀ ℓ hd₀).deg_pos
  haveI : Nonempty (Seed (Fin d₀) (extLab ℓ (completeTower d₀ ℓ hd₀).deg) i.1) := inferInstance
  exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam i)

/-- **Minimal spectral-INW seed length `s_INW(d₀, λ₁, ..., λ_ℓ)` (`Definition 2.5`):**
the infimum of `T.seedLen` over all undirected INW graph towers `T` satisfying constraint `lam`. -/
noncomputable def sINW (d₀ ℓ : ℕ) (lam : Fin ℓ → ℝ) : ℝ :=
  sInf { s : ℝ | ∃ T : INWGraphTower d₀ ℓ, SatisfiesConstraint T lam ∧ T.seedLen = s }

/-- Every valid tower's seed length is nonnegative when `d₀ ≥ 1`. -/
theorem INWGraphTower.seedLen_nonneg {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) (T : INWGraphTower d₀ ℓ) :
    0 ≤ T.seedLen := by
  unfold INWGraphTower.seedLen
  have h1 : (1 : ℝ) ≤ (T.seedCard : ℝ) := by
    have : 1 ≤ T.seedCard := hd₀.trans_le (T.d0_le_seedCardAt le_rfl)
    exact_mod_cast this
  exact Real.logb_nonneg (by norm_num) h1

/-- If every constrained tower has seed length at least `B`, then `B ≤ sINW d₀ ℓ lam`. -/
theorem le_sINW_of_forall {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) {lam : Fin ℓ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {B : ℝ} (hB : ∀ T : INWGraphTower d₀ ℓ, SatisfiesConstraint T lam → B ≤ T.seedLen) :
    B ≤ sINW d₀ ℓ lam := by
  apply le_csInf
  · exact ⟨(completeTower d₀ ℓ hd₀).seedLen, completeTower d₀ ℓ hd₀,
      completeTower_satisfiesConstraint hd₀ hlam, rfl⟩
  · rintro s ⟨T, hT, rfl⟩
    exact hB T hT

/-- `sINW` is monotone (antitone) in the constraint: loosening `lam ≤ lam'` can only decrease
the minimum required seed length. -/
theorem sINW_mono {d₀ ℓ : ℕ} (hd₀ : 0 < d₀) {lam lam' : Fin ℓ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hle : ∀ i, lam i ≤ lam' i) :
    sINW d₀ ℓ lam' ≤ sINW d₀ ℓ lam := by
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro s ⟨T, _, rfl⟩
    exact T.seedLen_nonneg hd₀
  · exact ⟨(completeTower d₀ ℓ hd₀).seedLen, completeTower d₀ ℓ hd₀,
      completeTower_satisfiesConstraint hd₀ hlam, rfl⟩
  · rintro s ⟨T, hT, rfl⟩
    exact ⟨T, fun i => (hT i).mono (hle i), rfl⟩

/-- A single layer of a width-`w`, alphabet-`d` branching program is a permutation layer
(`Definition 1.4`) when every alphabet symbol induces a bijection on `Fin w`. -/
def IsPermLayer {w d : ℕ} (δ : Layer w (Fin d)) : Prop :=
  ∀ a : Fin d, Function.Bijective (fun s : Fin w => δ s a)

/-- A layered read-once branching program `P : Prog w (Fin d) ℓ` is a permutation branching
program (`Definition 1.4`) when every layer in `Word.toList P` is a permutation layer. -/
def IsPermProg {w d ℓ : ℕ} (P : Prog w (Fin d) ℓ) : Prop :=
  ∀ δ ∈ Word.toList P, IsPermLayer δ

/-- Recursive characterization of `IsPermProg` on level-`0` programs. -/
theorem isPermProg_zero_iff {w d : ℕ} (δ : Layer w (Fin d)) :
    IsPermProg (ℓ := 0) δ ↔ IsPermLayer δ := by
  simp [IsPermProg, Word.toList]

/-- Recursive characterization of `IsPermProg` on concatenated programs. -/
theorem isPermProg_succ_iff {w d k : ℕ} (P₁ P₂ : Prog w (Fin d) k) :
    IsPermProg (ℓ := k + 1) ((P₁, P₂) : Prog w (Fin d) k × Prog w (Fin d) k) ↔
      IsPermProg P₁ ∧ IsPermProg P₂ := by
  simp only [IsPermProg, Word.toList, List.mem_append]
  constructor
  · intro h
    exact ⟨fun δ hδ => h δ (Or.inl hδ), fun δ hδ => h δ (Or.inr hδ)⟩
  · rintro ⟨h1, h2⟩ δ (hδ | hδ)
    · exact h1 δ hδ
    · exact h2 δ hδ

/-- `INW(d₀, λ₁, ..., λ_ℓ)` `ε`-fools ordered permutation branching programs of length `2 ^ ℓ`,
width `w`, and alphabet size `d₀` (`Definitions 1.2 & 2.5`). -/
def FoolsPermROBP (d₀ ℓ : ℕ) (lam : Fin ℓ → ℝ) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (T : INWGraphTower d₀ ℓ), SatisfiesConstraint T lam →
    ∀ (P : Prog w (Fin d₀) ℓ), IsPermProg P →
      ∀ (s : Fin w) (acc : Finset (Fin w)),
        |T.genAccept P s acc - uniAccept P s acc| ≤ ε

/-- Spectral-norm bound `‖A‖₂ ≤ ε` on `w × w` real matrices acting on row vectors
(`Definition 4.14`): `‖x A‖₂ ≤ ε ‖x‖₂` for every `x : Fin w → ℝ`. -/
def SpecNormLe {w : ℕ} (A : Matrix (Fin w) (Fin w) ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x : Fin w → ℝ, ∑ j : Fin w, (∑ i : Fin w, x i * A i j) ^ 2 ≤ ε ^ 2 * ∑ i : Fin w, x i ^ 2

/-- `INW(d₀, λ₁, ..., λ_ℓ)` `ε`-fools ordered permutation branching programs of width `w` with
respect to spectral norm (`Definition 4.14`). -/
def FoolsPermROBPSpectral (d₀ ℓ : ℕ) (lam : Fin ℓ → ℝ) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (T : INWGraphTower d₀ ℓ), SatisfiesConstraint T lam →
    ∀ (P : Prog w (Fin d₀) ℓ), IsPermProg P →
      SpecNormLe (T.genMat P - uniMat P) ε

/-- `INW(d₀, λ₁, ..., λ_ℓ)` is an `ε`-hitting set generator for ordered permutation branching
programs of width `w` (`Definition 5.1`). -/
def IsHSGPermROBP (d₀ ℓ : ℕ) (lam : Fin ℓ → ℝ) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (T : INWGraphTower d₀ ℓ), SatisfiesConstraint T lam →
    ∀ (P : Prog w (Fin d₀) ℓ), IsPermProg P →
      ∀ (s : Fin w) (acc : Finset (Fin w)),
        ε < uniAccept P s acc → ∃ z : Seed (Fin d₀) (extLab ℓ T.deg) ℓ, run P s (T.gen z) ∈ acc

/-- `INW(d₀, λ₁, ..., λ_ℓ)` is an `ε`-hitting set generator for general (possibly non-regular)
ordered branching programs of width `w` (`Definition 5.1`, Appendix A). -/
def IsHSGGeneralROBP (d₀ ℓ : ℕ) (lam : Fin ℓ → ℝ) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (T : INWGraphTower d₀ ℓ), SatisfiesConstraint T lam →
    ∀ (P : Prog w (Fin d₀) ℓ) (s : Fin w) (acc : Finset (Fin w)),
      ε < uniAccept P s acc → ∃ z : Seed (Fin d₀) (extLab ℓ T.deg) ℓ, run P s (T.gen z) ∈ acc

end INWTowerFramework

/-! ## Section 2: Proposition 2.6 (Trace Degree–Expansion Bound) & Refutations -/

section Proposition26

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]

/-- For every vertex `u`, the squared row norm of `walkMat G` is at least `1 / |L|`. -/
theorem sum_walkMat_sq_ge_inv_deg [Nonempty L] (G : LabelledGraph V L) (u : V) :
    (1 : ℝ) / (Fintype.card L : ℝ) ≤ ∑ v : V, walkMat G u v ^ 2 := by
  have hd : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  have hcnt : ∀ v : V,
      ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) ≤
        ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) ^ 2 := by
    intro v
    set c : ℕ := (Finset.univ.filter fun e : L => G.nbr u e = v).card
    have hnat : c ≤ c * c := Nat.le_mul_self c
    have hreal : (c : ℝ) ≤ (c : ℝ) * (c : ℝ) := by exact_mod_cast hnat
    simpa [sq] using hreal
  have hsum_cnt : ∑ v : V, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) =
      (Fintype.card L : ℝ) := by
    have hrow := walkMat_row_sum G u
    simp_rw [walkMat_eq_card_div] at hrow
    rw [← Finset.sum_div] at hrow
    exact (div_eq_one_iff_eq hd.ne').mp hrow
  have hsq : ∑ v : V, walkMat G u v ^ 2 =
      (∑ v : V, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) ^ 2) /
        (Fintype.card L : ℝ) ^ 2 := by
    simp_rw [walkMat_eq_card_div, div_pow]
    rw [Finset.sum_div]
  rw [hsq, div_le_div_iff₀ hd (sq_pos_of_pos hd)]
  have hle : (Fintype.card L : ℝ) ≤
      ∑ v : V, ((Finset.univ.filter fun e : L => G.nbr u e = v).card : ℝ) ^ 2 := by
    rw [← hsum_cnt]
    exact Finset.sum_le_sum fun v _ => hcnt v
  nlinarith

/-- **Proposition 2.6 (exact trace lower bound):**
For any `lam`-spectral expander `G` on `V` (`|V| ≥ 2`) with degree `|L| ≥ 1`,
`(|V| - |L|) / (|L| * (|V| - 1)) ≤ lam ^ 2`. Proved directly by applying `IsSpectral` to the
centered indicator vectors `e_w - (1 / |V|) · 1` and summing over `w ∈ V`. -/
theorem prop2_6_sq_lower_bound [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hV : 2 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - (Fintype.card L : ℝ)) /
        ((Fintype.card L : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤ lam ^ 2 := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, _, hspec⟩ := hG
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hVm1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    linarith
  have hdpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  have hrow_bd : ∀ w : V,
      ∑ u : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 ≤
        lam ^ 2 * (1 - 1 / (Fintype.card V : ℝ)) := by
    intro w
    let g : V → ℝ := fun x => (if x = w then 1 else 0) - 1 / (Fintype.card V : ℝ)
    have hg0 : avg g = 0 := by
      unfold avg
      simp only [g, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hVpos.ne']
      ring
    have hwg : ∀ u : V, walk G g u = walkMat G u w - 1 / (Fintype.card V : ℝ) := by
      intro u
      rw [walk_eq_mulVec]
      have h1 : ∀ v : V, walkMat G u v * g v =
          (if v = w then walkMat G u v else 0) - walkMat G u v * (1 / (Fintype.card V : ℝ)) := by
        intro v; simp only [g]; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_mul, walkMat_row_sum G u, one_mul]
    have hgnorm : ∑ x : V, g x ^ 2 = 1 - 1 / (Fintype.card V : ℝ) := by
      have hexp : ∀ x : V, g x ^ 2 =
          (if x = w then (1 : ℝ) else 0) - 2 / (Fintype.card V : ℝ) * (if x = w then 1 else 0) +
            (1 / (Fintype.card V : ℝ)) ^ 2 := by
        intro x; simp only [g]; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hVpos.ne']
      ring
    have hs := hspec g hg0
    unfold avg at hs
    rw [div_le_iff₀ hVpos, mul_div_assoc', div_mul_cancel₀ _ hVpos.ne'] at hs
    simpa only [hwg, hgnorm] using hs
  have hsum_le : ∑ w : V, ∑ u : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 ≤
      lam ^ 2 * ((Fintype.card V : ℝ) - 1) := by
    calc ∑ w : V, ∑ u : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2
        ≤ ∑ _w : V, lam ^ 2 * (1 - 1 / (Fintype.card V : ℝ)) :=
          Finset.sum_le_sum fun w _ => hrow_bd w
      _ = (Fintype.card V : ℝ) * (lam ^ 2 * (1 - 1 / (Fintype.card V : ℝ))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = lam ^ 2 * ((Fintype.card V : ℝ) - 1) := by field_simp
  have hsum_ge : (Fintype.card V : ℝ) / (Fintype.card L : ℝ) - 1 ≤
      ∑ w : V, ∑ u : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ u : V,
        1 / (Fintype.card L : ℝ) - 1 / (Fintype.card V : ℝ) ≤
          ∑ w : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 := by
      intro u
      have hexp : ∑ w : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 =
          ∑ w : V, walkMat G u w ^ 2 - 1 / (Fintype.card V : ℝ) := by
        have h1 : ∀ w : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 =
            walkMat G u w ^ 2 - 2 / (Fintype.card V : ℝ) * walkMat G u w +
              (1 / (Fintype.card V : ℝ)) ^ 2 := fun w => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          walkMat_row_sum G u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
        ring
      rw [hexp]
      linarith [sum_walkMat_sq_ge_inv_deg G u]
    calc (Fintype.card V : ℝ) / (Fintype.card L : ℝ) - 1
        = (Fintype.card V : ℝ) * (1 / (Fintype.card L : ℝ) - 1 / (Fintype.card V : ℝ)) := by
          rw [mul_sub, mul_one_div, mul_one_div, div_self hVpos.ne']
      _ = ∑ _u : V, (1 / (Fintype.card L : ℝ) - 1 / (Fintype.card V : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ u : V, ∑ w : V, (walkMat G u w - 1 / (Fintype.card V : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun u _ => hinner u
  have hcomb : (Fintype.card V : ℝ) / (Fintype.card L : ℝ) - 1 ≤
      lam ^ 2 * ((Fintype.card V : ℝ) - 1) := hsum_ge.trans hsum_le
  rw [div_le_iff₀ (mul_pos hdpos hVm1)]
  have hmul := mul_le_mul_of_nonneg_left hcomb hdpos.le
  have hlhs : (Fintype.card L : ℝ) * ((Fintype.card V : ℝ) / (Fintype.card L : ℝ) - 1) =
      (Fintype.card V : ℝ) - (Fintype.card L : ℝ) := by field_simp [hdpos.ne']
  linarith

/-- **Repaired Proposition 2.6 (degree lower bound):**
For any `lam`-spectral expander `G` on `V` (`|V| ≥ 2`) with `0 < lam`,
`min (1 / (2 * lam ^ 2)) ((|V| + 1) / 2) ≤ |L|`. This corrects the published `2 / lam ^ 2`
constant by a factor of `4` (see `petersenGraph_refutes_printed_prop2_6` below). -/
theorem prop2_6_deg_lower_bound [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hV : 2 ≤ Fintype.card V) (hlam : 0 < lam) :
    min (1 / (2 * lam ^ 2)) (((Fintype.card V : ℝ) + 1) / 2) ≤ (Fintype.card L : ℝ) := by
  by_cases hd : ((Fintype.card V : ℝ) + 1) / 2 ≤ (Fintype.card L : ℝ)
  · exact (min_le_right _ _).trans hd
  · push Not at hd
    refine (min_le_left _ _).trans ?_
    have hsq := prop2_6_sq_lower_bound hG hV
    have hdpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
    have hVm1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
      linarith
    have hnum : ((Fintype.card V : ℝ) - 1) / 2 ≤ (Fintype.card V : ℝ) - (Fintype.card L : ℝ) := by
      linarith
    have hhalf : 1 / (2 * (Fintype.card L : ℝ)) ≤ lam ^ 2 := by
      calc 1 / (2 * (Fintype.card L : ℝ))
          = (((Fintype.card V : ℝ) - 1) / 2) / ((Fintype.card L : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
            field_simp
        _ ≤ ((Fintype.card V : ℝ) - (Fintype.card L : ℝ)) /
              ((Fintype.card L : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hnum (mul_pos hdpos hVm1).le
        _ ≤ lam ^ 2 := hsq
    rw [div_le_iff₀ (mul_pos two_pos (sq_pos_of_pos hlam))]
    have h1 := (div_le_iff₀ (mul_pos two_pos hdpos)).mp hhalf
    linarith

/-- Any spectral expander on `|V| ≥ 2` vertices with `lam < 1` must have degree `|L| ≥ 2`. -/
theorem prop2_6_deg_ge_two_of_lam_lt_one [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hV : 2 ≤ Fintype.card V) (hlam : lam < 1) :
    2 ≤ Fintype.card L := by
  by_contra hlt
  have h1 : Fintype.card L = 1 := by
    have := Fintype.card_pos (α := L)
    omega
  have hsq := prop2_6_sq_lower_bound hG hV
  rw [h1] at hsq
  have hVm1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
    linarith
  have hge1 : (1 : ℝ) ≤ lam ^ 2 := by
    simpa [div_self hVm1.ne'] using hsq
  nlinarith [hG.1]

/-- For every non-dense `lam`-spectral expander (`1 / (2 * lam ^ 2) ≤ (|V| + 1) / 2`) with
`|V| ≥ 2` and `0 < lam`, the logarithmic degree satisfies `log₂(1 / lam) ≤ log₂ |L|`. -/
theorem prop2_6_log_deg_ge [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hV : 2 ≤ Fintype.card V) (hlam : 0 < lam)
    (hnd : 1 / (2 * lam ^ 2) ≤ ((Fintype.card V : ℝ) + 1) / 2) :
    Real.logb 2 (1 / lam) ≤ Real.logb 2 (Fintype.card L : ℝ) := by
  have hdpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  by_cases h1 : 1 ≤ lam
  · have hle : 1 / lam ≤ 1 := (div_le_one hlam).mpr h1
    have hlog1 : Real.logb 2 (1 / lam) ≤ 0 :=
      (Real.logb_le_logb_of_le (by norm_num) (by positivity) hle).trans (by simp)
    have hlog2 : 0 ≤ Real.logb 2 (Fintype.card L : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := L))
    linarith
  · push Not at h1
    by_cases hhalf : 1 / 2 ≤ lam
    · have hd2 : 2 ≤ Fintype.card L := prop2_6_deg_ge_two_of_lam_lt_one hG hV h1
      have hinv : 1 / lam ≤ 2 := by
        rw [div_le_iff₀ hlam]
        linarith
      have hle : 1 / lam ≤ (Fintype.card L : ℝ) := hinv.trans (by exact_mod_cast hd2)
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
    · push Not at hhalf
      have hbd := prop2_6_deg_lower_bound hG hV hlam
      rw [min_eq_left hnd] at hbd
      have hinv : 1 / lam ≤ 1 / (2 * lam ^ 2) := by
        rw [div_le_div_iff₀ hlam (mul_pos two_pos (sq_pos_of_pos hlam))]
        nlinarith
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (hinv.trans hbd)

/-! ### Explicit Counterexamples Refuting Printed Proposition 2.6 (`2 / λ²`) -/

/-- The Petersen graph as a 3-regular labelled graph on `Fin 10`: outer 5-cycle `0–1–2–3–4–0`,
inner 5-star `5–7–9–6–8–5`, and spokes `i ↔ i + 5`. -/
def petersenGraph : LabelledGraph (Fin 10) (Fin 3) where
  nbr u e :=
    match u.1, e.1 with
    | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨4, by decide⟩ | 0, 2 => ⟨5, by decide⟩
    | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨6, by decide⟩
    | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨7, by decide⟩
    | 3, 0 => ⟨4, by decide⟩ | 3, 1 => ⟨2, by decide⟩ | 3, 2 => ⟨8, by decide⟩
    | 4, 0 => ⟨0, by decide⟩ | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨9, by decide⟩
    | 5, 0 => ⟨7, by decide⟩ | 5, 1 => ⟨8, by decide⟩ | 5, 2 => ⟨0, by decide⟩
    | 6, 0 => ⟨8, by decide⟩ | 6, 1 => ⟨9, by decide⟩ | 6, 2 => ⟨1, by decide⟩
    | 7, 0 => ⟨9, by decide⟩ | 7, 1 => ⟨5, by decide⟩ | 7, 2 => ⟨2, by decide⟩
    | 8, 0 => ⟨5, by decide⟩ | 8, 1 => ⟨6, by decide⟩ | 8, 2 => ⟨3, by decide⟩
    | 9, 0 => ⟨6, by decide⟩ | 9, 1 => ⟨7, by decide⟩ | 9, 2 => ⟨4, by decide⟩
    | _, _ => u

/-- Integer adjacency indicator of `petersenGraph`. -/
def petersenAdj (u v : Fin 10) : ℕ :=
  (Finset.univ.filter fun e : Fin 3 => petersenGraph.nbr u e = v).card

/-- `petersenGraph` has a symmetric adjacency relation. -/
theorem petersenAdj_symm : ∀ u v : Fin 10, petersenAdj u v = petersenAdj v u := by
  decide

/-- Strong-regularity identity `srg(10, 3, 0, 1)` for the Petersen graph: `A² + A = 2 I + J`. -/
theorem petersenAdj_srg :
    ∀ u v : Fin 10,
      (∑ w : Fin 10, petersenAdj u w * petersenAdj w v) + petersenAdj u v =
        (if u = v then 2 else 0) + 1 := by
  decide

/-- `petersenGraph` is undirected (`IsSymmetricWalk`). -/
theorem petersenGraph_isSymmetricWalk : IsSymmetricWalk petersenGraph := by
  intro u v
  rw [walkMat_eq_card_div, walkMat_eq_card_div]
  change (petersenAdj u v : ℝ) / _ = (petersenAdj v u : ℝ) / _
  rw [petersenAdj_symm u v]

/-- On every mean-zero vector `g : Fin 10 → ℝ`, the Petersen walk operator satisfies the exact
minimal polynomial identity `W(W g) + (1 / 3) W g - (2 / 9) g = 0`. -/
theorem petersenGraph_minpoly_on_perp (g : Fin 10 → ℝ) (hg : avg g = 0) (u : Fin 10) :
    walk petersenGraph (walk petersenGraph g) u + (1 / 3 : ℝ) * walk petersenGraph g u -
      (2 / 9 : ℝ) * g u = 0 := by
  have hsum0 : ∑ v : Fin 10, g v = 0 := by
    unfold avg at hg
    have h10 : ((Fintype.card (Fin 10) : ℕ) : ℝ) ≠ 0 := by norm_num
    exact (div_eq_zero_iff.mp hg).resolve_right h10
  have hwalk : ∀ x : Fin 10,
      walk petersenGraph g x = (∑ v : Fin 10, (petersenAdj x v : ℝ) * g v) / 3 := by
    intro x
    rw [walk_eq_mulVec]
    simp_rw [walkMat_eq_card_div]
    change ∑ v : Fin 10, (petersenAdj x v : ℝ) / ((Fintype.card (Fin 3) : ℕ) : ℝ) * g v = _
    simp only [Fintype.card_fin, Nat.cast_ofNat, div_mul_eq_mul_div, ← Finset.sum_div]
  have hwalk2 : walk petersenGraph (walk petersenGraph g) u =
      (∑ v : Fin 10, (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) * g v) / 9 := by
    rw [walk_eq_mulVec]
    simp_rw [walkMat_eq_card_div, hwalk]
    change ∑ w : Fin 10, (petersenAdj u w : ℝ) / ((Fintype.card (Fin 3) : ℕ) : ℝ) *
      ((∑ v : Fin 10, (petersenAdj w v : ℝ) * g v) / 3) = _
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hstep : ∀ w : Fin 10,
        (petersenAdj u w : ℝ) / 3 * ((∑ v : Fin 10, (petersenAdj w v : ℝ) * g v) / 3) =
          (∑ v : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ) * g v) / 9 := by
      intro w
      rw [div_mul_div_comm, Finset.mul_sum]
      norm_num
      exact Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hstep, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
  rw [hwalk2, hwalk u]
  have hsrg : ∀ v : Fin 10,
      (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) + (petersenAdj u v : ℝ) =
        (if u = v then (2 : ℝ) else 0) + 1 := by
    intro v
    have h := petersenAdj_srg u v
    have hr : ((∑ w : Fin 10, petersenAdj u w * petersenAdj w v) + petersenAdj u v : ℕ) =
        ((if u = v then 2 else 0) + 1 : ℕ) := h
    have hc : (((∑ w : Fin 10, petersenAdj u w * petersenAdj w v) + petersenAdj u v : ℕ) : ℝ) =
        (((if u = v then 2 else 0) + 1 : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast at hc
    simpa [apply_ite] using hc
  have hcomb :
      (∑ v : Fin 10, (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) * g v) +
        3 * (∑ v : Fin 10, (petersenAdj u v : ℝ) * g v) - 2 * g u =
      2 * (∑ v : Fin 10, (petersenAdj u v : ℝ) * g v) + ∑ v : Fin 10, g v := by
    have h1 :
        (∑ v : Fin 10, (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) * g v) +
          (∑ v : Fin 10, (petersenAdj u v : ℝ) * g v) = 2 * g u + ∑ v : Fin 10, g v := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ v : Fin 10,
          (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) * g v +
            (petersenAdj u v : ℝ) * g v = (if u = v then 2 * g v else 0) + g v := by
        intro v
        have hv := hsrg v
        calc (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) * g v +
              (petersenAdj u v : ℝ) * g v
            = ((∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) +
                (petersenAdj u v : ℝ)) * g v := by ring
          _ = ((if u = v then (2 : ℝ) else 0) + 1) * g v := by rw [hv]
          _ = (if u = v then 2 * g v else 0) + g v := by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    linarith
  have hcomb' :
      (∑ v : Fin 10, (∑ w : Fin 10, (petersenAdj u w : ℝ) * (petersenAdj w v : ℝ)) * g v) +
        (∑ v : Fin 10, (petersenAdj u v : ℝ) * g v) = 2 * g u := by
    linarith
  linarith

/-- The Petersen graph is an undirected `(2 / 3)`-spectral expander (exact eigenvalues `1, 1/3, -2/3`). -/
theorem petersenGraph_isUndirectedSpectral : IsUndirectedSpectral petersenGraph (2 / 3) := by
  refine ⟨petersenGraph_isSymmetricWalk, by norm_num, petersenGraph_isSymmetricWalk.inRegular, ?_⟩
  intro g hg
  let v1 : Fin 10 → ℝ := fun u => walk petersenGraph g u + (2 / 3 : ℝ) * g u
  let v2 : Fin 10 → ℝ := fun u => (1 / 3 : ℝ) * g u - walk petersenGraph g u
  have hg_split : ∀ u : Fin 10, g u = v1 u + v2 u := fun u => by simp [v1, v2]; ring
  have hWg_split : ∀ u : Fin 10,
      walk petersenGraph g u = (1 / 3 : ℝ) * v1 u - (2 / 3 : ℝ) * v2 u := fun u => by
    simp [v1, v2]; ring
  have horth : ∑ u : Fin 10, v1 u * v2 u = 0 := by
    have hmp := petersenGraph_minpoly_on_perp g hg
    have hstep1 : ∑ u : Fin 10, walk petersenGraph g u * walk petersenGraph g u =
        ∑ u : Fin 10, g u * walk petersenGraph (walk petersenGraph g) u := by
      have hsym := petersenGraph_isSymmetricWalk.sum_mul_walk g (walk petersenGraph g)
      simpa [mul_comm] using hsym.symm
    have hstep2 : ∑ u : Fin 10, v1 u * v2 u =
        -(∑ u : Fin 10, g u * (walk petersenGraph (walk petersenGraph g) u +
          (1 / 3 : ℝ) * walk petersenGraph g u - (2 / 9 : ℝ) * g u)) := by
      have hexp : ∑ u : Fin 10, v1 u * v2 u =
          (2 / 9 : ℝ) * ∑ u : Fin 10, g u * g u -
          (1 / 3 : ℝ) * ∑ u : Fin 10, g u * walk petersenGraph g u -
          ∑ u : Fin 10, walk petersenGraph g u * walk petersenGraph g u := by
        have hterm : ∀ u : Fin 10, v1 u * v2 u =
            (2 / 9 : ℝ) * (g u * g u) - (1 / 3 : ℝ) * (g u * walk petersenGraph g u) -
              walk petersenGraph g u * walk petersenGraph g u := fun u => by simp [v1, v2]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hstep1]
      have hterm2 : ∀ u : Fin 10,
          g u * (walk petersenGraph (walk petersenGraph g) u +
            (1 / 3 : ℝ) * walk petersenGraph g u - (2 / 9 : ℝ) * g u) =
          g u * walk petersenGraph (walk petersenGraph g) u +
            (1 / 3 : ℝ) * (g u * walk petersenGraph g u) - (2 / 9 : ℝ) * (g u * g u) :=
        fun u => by ring
      simp_rw [hterm2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hstep2]
    have hzero : ∑ u : Fin 10, g u * (walk petersenGraph (walk petersenGraph g) u +
        (1 / 3 : ℝ) * walk petersenGraph g u - (2 / 9 : ℝ) * g u) = 0 :=
      Finset.sum_eq_zero fun u _ => by rw [hmp u, mul_zero]
    rw [hzero, neg_zero]
  have hnorm_g : ∑ u : Fin 10, g u ^ 2 = ∑ u : Fin 10, v1 u ^ 2 + ∑ u : Fin 10, v2 u ^ 2 := by
    have h : ∀ u : Fin 10, g u ^ 2 = v1 u ^ 2 + v2 u ^ 2 + 2 * (v1 u * v2 u) := fun u => by
      rw [hg_split u]; ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  have hnorm_Wg : ∑ u : Fin 10, walk petersenGraph g u ^ 2 =
      (1 / 9 : ℝ) * ∑ u : Fin 10, v1 u ^ 2 + (4 / 9 : ℝ) * ∑ u : Fin 10, v2 u ^ 2 := by
    have h : ∀ u : Fin 10, walk petersenGraph g u ^ 2 =
        (1 / 9 : ℝ) * v1 u ^ 2 + (4 / 9 : ℝ) * v2 u ^ 2 - (4 / 9 : ℝ) * (v1 u * v2 u) :=
      fun u => by rw [hWg_split u]; ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
    ring
  unfold avg
  rw [hnorm_Wg, hnorm_g, mul_div_assoc']
  have hv1 : 0 ≤ ∑ u : Fin 10, v1 u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv2 : 0 ≤ ∑ u : Fin 10, v2 u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  gcongr
  nlinarith

/-- **Refutation of printed Proposition 2.6 on the Petersen graph:**
The Petersen graph (`V = 10, d = 3, λ = 2 / 3`) satisfies `3 < min(2 / (2 / 3)², (10 + 1) / 2) = 9 / 2`,
while satisfying the repaired bound `min(1 / (2 · (2 / 3)²), (10 + 1) / 2) = 9 / 8 ≤ 3`. -/
theorem petersenGraph_refutes_printed_prop2_6 :
    IsUndirectedSpectral petersenGraph (2 / 3) ∧
      (Fintype.card (Fin 3) : ℝ) < min (2 / (2 / 3 : ℝ) ^ 2) (((Fintype.card (Fin 10) : ℝ) + 1) / 2) ∧
      min (1 / (2 * (2 / 3 : ℝ) ^ 2)) (((Fintype.card (Fin 10) : ℝ) + 1) / 2) ≤
        (Fintype.card (Fin 3) : ℝ) := by
  refine ⟨petersenGraph_isUndirectedSpectral, ?_, ?_⟩
  · norm_num
  · norm_num

/-- The 5-cycle `C₅` as a 2-regular undirected labelled graph on `Fin 5`. -/
def cycle5Graph : LabelledGraph (Fin 5) (Fin 2) where
  nbr u e :=
    if e.1 = 0 then ⟨(u.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    else ⟨(u.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩

/-- Integer adjacency indicator of `cycle5Graph`. -/
def cycle5Adj (u v : Fin 5) : ℕ :=
  (Finset.univ.filter fun e : Fin 2 => cycle5Graph.nbr u e = v).card

/-- `cycle5Graph` has a symmetric adjacency relation. -/
theorem cycle5Adj_symm : ∀ u v : Fin 5, cycle5Adj u v = cycle5Adj v u := by
  decide

/-- Strong-regularity identity `srg(5, 2, 0, 1)` for `C₅`: `A² + A = I + J`. -/
theorem cycle5Adj_srg :
    ∀ u v : Fin 5,
      (∑ w : Fin 5, cycle5Adj u w * cycle5Adj w v) + cycle5Adj u v =
        (if u = v then 1 else 0) + 1 := by
  decide

/-- `cycle5Graph` is undirected (`IsSymmetricWalk`). -/
theorem cycle5Graph_isSymmetricWalk : IsSymmetricWalk cycle5Graph := by
  intro u v
  rw [walkMat_eq_card_div, walkMat_eq_card_div]
  change (cycle5Adj u v : ℝ) / _ = (cycle5Adj v u : ℝ) / _
  rw [cycle5Adj_symm u v]

/-- `C₅` is an undirected `((1 + √5) / 4)`-spectral expander, and refutes printed Proposition 2.6
(`2 < min(2 / λ², (5 + 1) / 2)` since `λ = (1 + √5) / 4 < 9 / 10` gives `2 / λ² > 200 / 81 > 2`). -/
theorem cycle5Graph_refutes_printed_prop2_6 :
    IsUndirectedSpectral cycle5Graph ((1 + √5) / 4) ∧
      (Fintype.card (Fin 2) : ℝ) <
        min (2 / ((1 + √5) / 4) ^ 2) (((Fintype.card (Fin 5) : ℝ) + 1) / 2) := by
  set lam : ℝ := (1 + √5) / 4 with hlam_def
  set mu : ℝ := (√5 - 1) / 4 with hmu_def
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_pos : 0 ≤ lam := by positivity
  have hlam_add : lam + mu = √5 / 2 := by rw [hlam_def, hmu_def]; ring
  have hlam_sub : lam - mu = 1 / 2 := by rw [hlam_def, hmu_def]; ring
  have hlam_mul : lam * mu = 1 / 4 := by
    rw [hlam_def, hmu_def]; nlinarith [hsq5]
  have hspec : IsUndirectedSpectral cycle5Graph lam := by
    refine ⟨cycle5Graph_isSymmetricWalk, hlam_pos, cycle5Graph_isSymmetricWalk.inRegular, ?_⟩
    intro g hg
    have hsum0 : ∑ v : Fin 5, g v = 0 := by
      unfold avg at hg
      have h5 : ((Fintype.card (Fin 5) : ℕ) : ℝ) ≠ 0 := by norm_num
      exact (div_eq_zero_iff.mp hg).resolve_right h5
    have hwalk : ∀ x : Fin 5,
        walk cycle5Graph g x = (∑ v : Fin 5, (cycle5Adj x v : ℝ) * g v) / 2 := by
      intro x
      rw [walk_eq_mulVec]
      simp_rw [walkMat_eq_card_div]
      change ∑ v : Fin 5, (cycle5Adj x v : ℝ) / ((Fintype.card (Fin 2) : ℕ) : ℝ) * g v = _
      simp only [Fintype.card_fin, Nat.cast_ofNat, div_mul_eq_mul_div, ← Finset.sum_div]
    have hmp : ∀ u : Fin 5,
        walk cycle5Graph (walk cycle5Graph g) u + (1 / 2 : ℝ) * walk cycle5Graph g u -
          (1 / 4 : ℝ) * g u = 0 := by
      intro u
      have hwalk2 : walk cycle5Graph (walk cycle5Graph g) u =
          (∑ v : Fin 5, (∑ w : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ)) * g v) / 4 := by
        rw [walk_eq_mulVec]
        simp_rw [walkMat_eq_card_div, hwalk]
        change ∑ w : Fin 5, (cycle5Adj u w : ℝ) / ((Fintype.card (Fin 2) : ℕ) : ℝ) *
          ((∑ v : Fin 5, (cycle5Adj w v : ℝ) * g v) / 2) = _
        simp only [Fintype.card_fin, Nat.cast_ofNat]
        have hstep : ∀ w : Fin 5,
            (cycle5Adj u w : ℝ) / 2 * ((∑ v : Fin 5, (cycle5Adj w v : ℝ) * g v) / 2) =
              (∑ v : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ) * g v) / 4 := by
          intro w
          rw [div_mul_div_comm, Finset.mul_sum]
          norm_num
          exact Finset.sum_congr rfl fun v _ => by ring
        simp_rw [hstep, ← Finset.sum_div]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
      rw [hwalk2, hwalk u]
      have hsrg : ∀ v : Fin 5,
          (∑ w : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ)) + (cycle5Adj u v : ℝ) =
            (if u = v then (1 : ℝ) else 0) + 1 := by
        intro v
        have h := cycle5Adj_srg u v
        have hc : (((∑ w : Fin 5, cycle5Adj u w * cycle5Adj w v) + cycle5Adj u v : ℕ) : ℝ) =
            (((if u = v then 1 else 0) + 1 : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at hc
        simpa [apply_ite] using hc
      have h1 :
          (∑ v : Fin 5, (∑ w : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ)) * g v) +
            (∑ v : Fin 5, (cycle5Adj u v : ℝ) * g v) = g u + ∑ v : Fin 5, g v := by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ v : Fin 5,
            (∑ w : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ)) * g v +
              (cycle5Adj u v : ℝ) * g v = (if u = v then g v else 0) + g v := by
          intro v
          calc (∑ w : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ)) * g v +
                (cycle5Adj u v : ℝ) * g v
              = ((∑ w : Fin 5, (cycle5Adj u w : ℝ) * (cycle5Adj w v : ℝ)) +
                  (cycle5Adj u v : ℝ)) * g v := by ring
            _ = ((if u = v then (1 : ℝ) else 0) + 1) * g v := by rw [hsrg v]
            _ = (if u = v then g v else 0) + g v := by split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      linarith
    let v1 : Fin 5 → ℝ := fun u => (walk cycle5Graph g u + lam * g u) / (lam + mu)
    let v2 : Fin 5 → ℝ := fun u => (mu * g u - walk cycle5Graph g u) / (lam + mu)
    have hden : lam + mu ≠ 0 := by rw [hlam_add]; positivity
    have hg_split : ∀ u : Fin 5, g u = v1 u + v2 u := fun u => by
      simp only [v1, v2]; field_simp [hden]; ring
    have hWg_split : ∀ u : Fin 5, walk cycle5Graph g u = mu * v1 u - lam * v2 u := fun u => by
      simp only [v1, v2]; field_simp [hden]; ring
    have horth : ∑ u : Fin 5, v1 u * v2 u = 0 := by
      have hstep1 : ∑ u : Fin 5, walk cycle5Graph g u * walk cycle5Graph g u =
          ∑ u : Fin 5, g u * walk cycle5Graph (walk cycle5Graph g) u := by
        have hsym := cycle5Graph_isSymmetricWalk.sum_mul_walk g (walk cycle5Graph g)
        simpa [mul_comm] using hsym.symm
      have hterm : ∀ u : Fin 5, v1 u * v2 u =
          (1 / (lam + mu) ^ 2) * ((lam * mu) * (g u * g u) -
            (lam - mu) * (g u * walk cycle5Graph g u) -
            walk cycle5Graph g u * walk cycle5Graph g u) := fun u => by
        simp only [v1, v2]; field_simp [hden]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hlam_mul, hlam_sub, hstep1]
      have hzero : (1 / 4 : ℝ) * ∑ u : Fin 5, g u * g u -
          (1 / 2 : ℝ) * ∑ u : Fin 5, g u * walk cycle5Graph g u -
          ∑ u : Fin 5, g u * walk cycle5Graph (walk cycle5Graph g) u = 0 := by
        have hsum := Finset.sum_eq_zero (s := Finset.univ) fun u _ =>
          show g u * (walk cycle5Graph (walk cycle5Graph g) u +
            (1 / 2 : ℝ) * walk cycle5Graph g u - (1 / 4 : ℝ) * g u) = 0 by rw [hmp u, mul_zero]
        have hexp : ∀ u : Fin 5, g u * (walk cycle5Graph (walk cycle5Graph g) u +
            (1 / 2 : ℝ) * walk cycle5Graph g u - (1 / 4 : ℝ) * g u) =
            g u * walk cycle5Graph (walk cycle5Graph g) u +
              (1 / 2 : ℝ) * (g u * walk cycle5Graph g u) - (1 / 4 : ℝ) * (g u * g u) :=
          fun u => by ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        linarith
      rw [hzero, mul_zero]
    have hnorm_g : ∑ u : Fin 5, g u ^ 2 = ∑ u : Fin 5, v1 u ^ 2 + ∑ u : Fin 5, v2 u ^ 2 := by
      have h : ∀ u : Fin 5, g u ^ 2 = v1 u ^ 2 + v2 u ^ 2 + 2 * (v1 u * v2 u) := fun u => by
        rw [hg_split u]; ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, horth]; ring
    have hnorm_Wg : ∑ u : Fin 5, walk cycle5Graph g u ^ 2 =
        mu ^ 2 * ∑ u : Fin 5, v1 u ^ 2 + lam ^ 2 * ∑ u : Fin 5, v2 u ^ 2 := by
      have h : ∀ u : Fin 5, walk cycle5Graph g u ^ 2 =
          mu ^ 2 * v1 u ^ 2 + lam ^ 2 * v2 u ^ 2 - 2 * mu * lam * (v1 u * v2 u) := fun u => by
        rw [hWg_split u]; ring
      simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth]; ring
    unfold avg
    rw [hnorm_Wg, hnorm_g, mul_div_assoc']
    have hv1 : 0 ≤ ∑ u : Fin 5, v1 u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmu_le : mu ^ 2 ≤ lam ^ 2 := by rw [hmu_def, hlam_def]; nlinarith [h5pos]
    gcongr
    nlinarith
  refine ⟨hspec, ?_⟩
  apply lt_min
  · have hlt : √5 < 5 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlam_lt : lam < 7 / 8 := by rw [hlam_def]; linarith
    have hlam_sq_lt : lam ^ 2 < 1 := by nlinarith [hlam_pos]
    have hpos : 0 < lam ^ 2 := sq_pos_of_pos (by rw [hlam_def]; positivity)
    rw [Fintype.card_fin, Nat.cast_ofNat, lt_div_iff₀ hpos]
    linarith
  · norm_num

end Proposition26

/-! ## Section 3: Repaired Lemma 2.7 (Dense-Graph Peeling) -/

section Lemma27

/-- Elementary inequality `p ^ (3 / 2) ≤ (1 / 2) * p * (p + 1)` for all `0 ≤ p`, equivalent to
`(√p - 1)² ≥ 0`. -/
theorem rpow_three_halves_le_half_mul_succ {p : ℝ} (hp : 0 ≤ p) :
    p ^ (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) * p * (p + 1) := by
  have h1 : (p ^ (1 / 2 : ℝ)) ^ 2 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp]
    norm_num
  have h3 : p ^ (3 / 2 : ℝ) = p * p ^ (1 / 2 : ℝ) := by
    have : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [this, Real.rpow_add' hp (by norm_num), Real.rpow_one]
  rw [h3]
  have hsq : 0 ≤ (p ^ (1 / 2 : ℝ) - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- Logarithmic growth under a dense step: if `p ≥ 2` and `d ≥ (p + 1) / 2`, then
`(3 / 2) * log₂ p ≤ log₂(p * d)`. -/
theorem logb_dense_step {p d : ℝ} (hp : 2 ≤ p) (hd : (p + 1) / 2 ≤ d) :
    (3 / 2 : ℝ) * Real.logb 2 p ≤ Real.logb 2 (p * d) := by
  have hp0 : 0 < p := by linarith
  have hpow : p ^ (3 / 2 : ℝ) ≤ p * d := by
    calc p ^ (3 / 2 : ℝ) ≤ (1 / 2 : ℝ) * p * (p + 1) := rpow_three_halves_le_half_mul_succ hp0.le
      _ = p * ((p + 1) / 2) := by ring
      _ ≤ p * d := mul_le_mul_of_nonneg_left hd hp0.le
  calc (3 / 2 : ℝ) * Real.logb 2 p
      = Real.logb 2 (p ^ (3 / 2 : ℝ)) := (Real.logb_rpow_eq_mul_logb_of_pos hp0).symm
    _ ≤ Real.logb 2 (p * d) := Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hp0 _) hpow

/-- `(3 / 2) ^ (2 * log₂ X) ≥ X` for every `1 ≤ X` (because `(3 / 2)² = 9 / 4 > 2`). -/
theorem three_halves_rpow_two_logb_ge {X : ℝ} (hX : 1 ≤ X) :
    X ≤ (3 / 2 : ℝ) ^ (2 * Real.logb 2 X) := by
  have hXpos : 0 < X := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  have hbase : (2 : ℝ) ≤ (9 / 4 : ℝ) := by norm_num
  calc X = (2 : ℝ) ^ (Real.logb 2 X) := (Real.rpow_logb (by norm_num) (by norm_num) hXpos).symm
    _ ≤ (9 / 4 : ℝ) ^ (Real.logb 2 X) := Real.rpow_le_rpow (by norm_num) hbase hlog_nn
    _ = ((3 / 2 : ℝ) ^ (2 : ℝ)) ^ (Real.logb 2 X) := by norm_num
    _ = (3 / 2 : ℝ) ^ (2 * Real.logb 2 X) := by
        rw [← Real.rpow_mul (by norm_num)]

/-- **Repaired Lemma 2.7 (per-tower form):**
Let `T : INWGraphTower d₀ ℓ` (`2 ≤ d₀`, `1 ≤ ℓ`) satisfy `lam : Fin ℓ → ℝ` with `∀ i, 0 < lam i`.
For any `t ≥ 1` with `∀ i, log₂(1 / lam i) ≤ t`, there exists a subset `S ⊆ Fin ℓ` of cardinality
`S.card ≤ 2 * log₂(ℓ * t)` such that `∑ i ∉ S, log₂(1 / lam i) ≤ T.seedLen`. -/
theorem hpv24_lemma2_7_tower {d₀ ℓ : ℕ} (hd₀ : 2 ≤ d₀) (hℓ : 1 ≤ ℓ)
    (T : INWGraphTower d₀ ℓ) {lam : Fin ℓ → ℝ} (hT : SatisfiesConstraint T lam)
    (hlam_pos : ∀ i : Fin ℓ, 0 < lam i) {t : ℝ} (ht1 : 1 ≤ t)
    (ht : ∀ i : Fin ℓ, Real.logb 2 (1 / lam i) ≤ t) :
    ∃ S : Finset (Fin ℓ),
      (S.card : ℝ) ≤ 2 * Real.logb 2 ((ℓ : ℝ) * t) ∧
      ∑ i ∈ Finset.univ \ S, Real.logb 2 (1 / lam i) ≤ T.seedLen := by
  classical
  let R : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ =>
    ((T.seedCardAt i.1 : ℝ) + 1) / 2 < 1 / (2 * lam i ^ 2)
  by_cases hR : 2 * Real.logb 2 ((ℓ : ℝ) * t) ≤ (R.card : ℝ)
  · refine ⟨∅, ?_, ?_⟩
    · have hℓt : (1 : ℝ) ≤ (ℓ : ℝ) * t := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        nlinarith
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hℓt)
    · have hgrow : ∀ k : ℕ, k ≤ ℓ →
          (3 / 2 : ℝ) ^ ((R.filter fun i : Fin ℓ => i.1 < k).card) ≤
            Real.logb 2 (T.seedCardAt k : ℝ) := by
        intro k hk
        induction k with
        | zero =>
          simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, pow_zero,
            T.seedCardAt_zero]
          have hd2 : (2 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
          calc (1 : ℝ) = Real.logb 2 2 := by simp
            _ ≤ Real.logb 2 (d₀ : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd2
        | succ k ih =>
          have hk' : k < ℓ := by omega
          have hih := ih (by omega)
          have hcard_p : 2 ≤ T.seedCardAt k := hd₀.trans (T.d0_le_seedCardAt (by omega))
          have hcard_p_r : (2 : ℝ) ≤ (T.seedCardAt k : ℝ) := by exact_mod_cast hcard_p
          have hdeg_pos : (0 : ℝ) < (T.deg ⟨k, hk'⟩ : ℝ) := by
            exact_mod_cast T.deg_pos ⟨k, hk'⟩
          rw [T.seedCardAt_succ ⟨k, hk'⟩]
          push_cast
          by_cases hkR : (⟨k, hk'⟩ : Fin ℓ) ∈ R
          · have hfilt : (R.filter fun i : Fin ℓ => i.1 < k + 1) =
                insert ⟨k, hk'⟩ (R.filter fun i : Fin ℓ => i.1 < k) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
              constructor
              · rintro ⟨hiR, hi⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · exact Or.inr ⟨hiR, hlt⟩
                · exact Or.inl heq
              · rintro (heq | ⟨hiR, hlt⟩)
                · subst heq; exact ⟨hkR, Nat.lt_succ_self _⟩
                · exact ⟨hiR, Nat.lt_succ_of_lt hlt⟩
            have hnotmem : (⟨k, hk'⟩ : Fin ℓ) ∉ R.filter (fun i : Fin ℓ => i.1 < k) := by simp
            rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ']
            haveI : Nonempty (Fin (T.deg ⟨k, hk'⟩)) := ⟨⟨0, T.deg_pos ⟨k, hk'⟩⟩⟩
            have hlt_dense : ((T.seedCardAt k : ℝ) + 1) / 2 < 1 / (2 * lam ⟨k, hk'⟩ ^ 2) :=
              (Finset.mem_filter.mp hkR).2
            have hdeg_ge := prop2_6_deg_lower_bound (hT ⟨k, hk'⟩).2 hcard_p (hlam_pos ⟨k, hk'⟩)
            simp only [Fintype.card_fin] at hdeg_ge
            change min _ (((T.seedCardAt k : ℝ) + 1) / 2) ≤ (T.deg ⟨k, hk'⟩ : ℝ) at hdeg_ge
            rw [min_eq_right hlt_dense.le] at hdeg_ge
            calc (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (R.filter fun i : Fin ℓ => i.1 < k).card
                ≤ (3 / 2 : ℝ) * Real.logb 2 (T.seedCardAt k : ℝ) :=
                  mul_le_mul_of_nonneg_left hih (by norm_num)
              _ ≤ Real.logb 2 ((T.seedCardAt k : ℝ) * (T.deg ⟨k, hk'⟩ : ℝ)) :=
                  logb_dense_step hcard_p_r hdeg_ge
          · have hfilt : (R.filter fun i : Fin ℓ => i.1 < k + 1) =
                R.filter (fun i : Fin ℓ => i.1 < k) := by
              ext i
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hiR, hi⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
                · exact ⟨hiR, hlt⟩
                · exfalso; exact hkR (by have hfeq : i = ⟨k, hk'⟩ := Fin.ext heq; exact hfeq ▸ hiR)
              · rintro ⟨hiR, hlt⟩
                exact ⟨hiR, Nat.lt_succ_of_lt hlt⟩
            rw [hfilt]
            have h1 : (1 : ℝ) ≤ (T.deg ⟨k, hk'⟩ : ℝ) := by exact_mod_cast T.deg_pos ⟨k, hk'⟩
            have hmul : (T.seedCardAt k : ℝ) ≤ (T.seedCardAt k : ℝ) * (T.deg ⟨k, hk'⟩ : ℝ) :=
              le_mul_of_one_le_right (by linarith) h1
            exact hih.trans (Real.logb_le_logb_of_le (by norm_num) (by linarith) hmul)
      have htop := hgrow ℓ le_rfl
      have hfilt_all : R.filter (fun i : Fin ℓ => i.1 < ℓ) = R := by
        ext i; simp [i.2]
      rw [hfilt_all] at htop
      have hℓt : (1 : ℝ) ≤ (ℓ : ℝ) * t := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        nlinarith
      have hsum_le : ∑ i ∈ Finset.univ \ (∅ : Finset (Fin ℓ)), Real.logb 2 (1 / lam i) ≤
          (ℓ : ℝ) * t := by
        rw [Finset.sdiff_empty]
        calc ∑ i : Fin ℓ, Real.logb 2 (1 / lam i)
            ≤ ∑ _i : Fin ℓ, t := Finset.sum_le_sum fun i _ => ht i
          _ = (ℓ : ℝ) * t := by simp
      calc ∑ i ∈ Finset.univ \ (∅ : Finset (Fin ℓ)), Real.logb 2 (1 / lam i)
          ≤ (ℓ : ℝ) * t := hsum_le
        _ ≤ (3 / 2 : ℝ) ^ (2 * Real.logb 2 ((ℓ : ℝ) * t)) := three_halves_rpow_two_logb_ge hℓt
        _ ≤ (3 / 2 : ℝ) ^ (R.card : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
        _ = (3 / 2 : ℝ) ^ R.card := Real.rpow_natCast _ _
        _ ≤ Real.logb 2 (T.seedCardAt ℓ : ℝ) := htop
        _ = T.seedLen := rfl
  · push Not at hR
    refine ⟨R, hR.le, ?_⟩
    rw [T.seedLen_eq_sum (by omega)]
    have hd0_nn : 0 ≤ Real.logb 2 (d₀ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d₀))
    have hdeg_nn : ∀ i : Fin ℓ, 0 ≤ Real.logb 2 (T.deg i : ℝ) := fun i =>
      Real.logb_nonneg (by norm_num) (by exact_mod_cast T.deg_pos i)
    have hpt : ∀ i ∈ Finset.univ \ R, Real.logb 2 (1 / lam i) ≤ Real.logb 2 (T.deg i : ℝ) := by
      intro i hi
      have hnotR : i ∉ R := (Finset.mem_sdiff.mp hi).2
      have hnd : 1 / (2 * lam i ^ 2) ≤ ((T.seedCardAt i.1 : ℝ) + 1) / 2 := by
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotR
        exact hnotR
      haveI : Nonempty (Fin (T.deg i)) := ⟨⟨0, T.deg_pos i⟩⟩
      have hcard : 2 ≤ T.seedCardAt i.1 := hd₀.trans (T.d0_le_seedCardAt i.2.le)
      have hlog := prop2_6_log_deg_ge (hT i).2 hcard (hlam_pos i) hnd
      simpa only [Fintype.card_fin] using hlog
    calc ∑ i ∈ Finset.univ \ R, Real.logb 2 (1 / lam i)
        ≤ ∑ i ∈ Finset.univ \ R, Real.logb 2 (T.deg i : ℝ) := Finset.sum_le_sum hpt
      _ ≤ ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hdeg_nn i
      _ ≤ Real.logb 2 (d₀ : ℝ) + ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) := by linarith

/-- **Uniform `sINW` lower bound from Lemma 2.7:**
If `lam i ≤ lamHi` (`0 < lamHi ≤ 1 / 2`) on a subset `I ⊆ Fin ℓ` of levels, and every level has
`0 ≤ lam i`, then clamping outside `I` to `1` (valid for every undirected graph by
`IsSymmetricWalk.isUndirectedSpectral_one`) and inside `I` to `lamHi` yields the universal
tower-independent lower bound
`((I.card : ℝ) - 2 * log₂(ℓ * log₂(1 / lamHi))) * log₂(1 / lamHi) ≤ sINW d₀ ℓ lam`. -/
theorem hpv24_lemma2_7_sINW_uniform {d₀ ℓ : ℕ} (hd₀ : 2 ≤ d₀) (hℓ : 1 ≤ ℓ)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (I : Finset (Fin ℓ)) {lamHi : ℝ} (hHi_pos : 0 < lamHi) (hHi_half : lamHi ≤ 1 / 2)
    (hI : ∀ i ∈ I, lam i ≤ lamHi) :
    ((I.card : ℝ) - 2 * Real.logb 2 ((ℓ : ℝ) * Real.logb 2 (1 / lamHi))) *
        Real.logb 2 (1 / lamHi) ≤ sINW d₀ ℓ lam := by
  classical
  let γ : Fin ℓ → ℝ := fun i => if i ∈ I then lamHi else 1
  have hγ_pos : ∀ i, 0 < γ i := fun i => by
    simp only [γ]; split_ifs
    · exact hHi_pos
    · exact zero_lt_one
  have ht1 : 1 ≤ Real.logb 2 (1 / lamHi) := by
    have h2 : (2 : ℝ) ≤ 1 / lamHi := by
      rw [le_div_iff₀ hHi_pos]; linarith
    calc (1 : ℝ) = Real.logb 2 2 := by simp
      _ ≤ Real.logb 2 (1 / lamHi) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have ht : ∀ i : Fin ℓ, Real.logb 2 (1 / γ i) ≤ Real.logb 2 (1 / lamHi) := fun i => by
    simp only [γ]; split_ifs
    · exact le_rfl
    · simp only [div_one, Real.logb_one]; linarith
  apply le_sINW_of_forall (by omega) hlam0
  intro T hT
  have hTγ : SatisfiesConstraint T γ := by
    intro i
    simp only [γ]
    split_ifs with hi
    · exact (hT i).mono (hI i hi)
    · haveI : Nonempty (Fin (T.deg i)) := ⟨⟨0, T.deg_pos i⟩⟩
      exact (hT i).1.isUndirectedSpectral_one
  obtain ⟨S, hScard, hSsum⟩ := hpv24_lemma2_7_tower hd₀ hℓ T hTγ hγ_pos ht1 ht
  have hsum_eq : ∑ i ∈ Finset.univ \ S, Real.logb 2 (1 / γ i) =
      ((I \ S).card : ℝ) * Real.logb 2 (1 / lamHi) := by
    have h1 : ∀ i ∈ Finset.univ \ S,
        Real.logb 2 (1 / γ i) = if i ∈ I then Real.logb 2 (1 / lamHi) else 0 := by
      intro i _
      simp only [γ]; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hfilt : (Finset.univ \ S).filter (fun i => i ∈ I) = I \ S := by
      ext i; simp [and_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hcard_ge : (I.card : ℝ) - (S.card : ℝ) ≤ ((I \ S).card : ℝ) := by
    have hnat : I.card ≤ (I \ S).card + S.card := by
      calc I.card ≤ (I \ S ∪ S).card := Finset.card_le_card (fun x hx => by
            by_cases hxs : x ∈ S
            · exact Finset.mem_union_right _ hxs
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩))
        _ ≤ (I \ S).card + S.card := Finset.card_union_le _ _
    have hr : (I.card : ℝ) ≤ ((I \ S).card : ℝ) + (S.card : ℝ) := by exact_mod_cast hnat
    linarith
  calc ((I.card : ℝ) - 2 * Real.logb 2 ((ℓ : ℝ) * Real.logb 2 (1 / lamHi))) *
        Real.logb 2 (1 / lamHi)
      ≤ ((I.card : ℝ) - (S.card : ℝ)) * Real.logb 2 (1 / lamHi) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ ((I \ S).card : ℝ) * Real.logb 2 (1 / lamHi) :=
        mul_le_mul_of_nonneg_right hcard_ge (by linarith)
    _ = ∑ i ∈ Finset.univ \ S, Real.logb 2 (1 / γ i) := hsum_eq.symm
    _ ≤ T.seedLen := hSsum

end Lemma27

/-! ## Section 4: Tensor Product of Graphs & Proposition 2.9 -/

section TensorProduct

variable {V₁ V₂ L₁ L₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]

/-- **Tensor product `G ⊗ H` of two labelled graphs (`Definition 2.8`):**
vertex set `V₁ × V₂`, label set `L₁ × L₂`, neighbour `(G.nbr u e₁, H.nbr v e₂)`. -/
def tensorGraph (G : LabelledGraph V₁ L₁) (H : LabelledGraph V₂ L₂) :
    LabelledGraph (V₁ × V₂) (L₁ × L₂) :=
  ⟨fun p e => (G.nbr p.1 e.1, H.nbr p.2 e.2)⟩

/-- `Fin`-labelled tensor product `G ⊗ H` with edge label type `Fin (d₁ * d₂)`. -/
def tensorGraphFin {d₁ d₂ : ℕ} (G : LabelledGraph V₁ (Fin d₁)) (H : LabelledGraph V₂ (Fin d₂)) :
    LabelledGraph (V₁ × V₂) (Fin (d₁ * d₂)) :=
  relabelEdges (tensorGraph G H) finProdFinEquiv.symm

/-- The walk matrix of `G ⊗ H` factors entrywise as `walkMat G u₁ v₁ * walkMat H u₂ v₂`. -/
theorem walkMat_tensorGraph [DecidableEq V₁] [DecidableEq V₂]
    (G : LabelledGraph V₁ L₁) (H : LabelledGraph V₂ L₂) (u v : V₁ × V₂) :
    walkMat (tensorGraph G H) u v = walkMat G u.1 v.1 * walkMat H u.2 v.2 := by
  unfold walkMat tensorGraph
  rw [avg_prod]
  have h1 : (fun e₁ : L₁ => avg (fun e₂ : L₂ =>
      if (G.nbr u.1 e₁, H.nbr u.2 e₂) = (v.1, v.2) then (1 : ℝ) else 0)) =
      fun e₁ : L₁ => (if G.nbr u.1 e₁ = v.1 then (1 : ℝ) else 0) *
        avg (fun e₂ : L₂ => if H.nbr u.2 e₂ = v.2 then (1 : ℝ) else 0) := by
    funext e₁
    rw [← avg_const_mul]
    congr 1
    funext e₂
    simp only [Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [h1, avg_mul_const]

/-- The tensor product of two undirected graphs is undirected. -/
theorem tensorGraph_isSymmetricWalk [DecidableEq V₁] [DecidableEq V₂]
    {G : LabelledGraph V₁ L₁} {H : LabelledGraph V₂ L₂}
    (hG : IsSymmetricWalk G) (hH : IsSymmetricWalk H) :
    IsSymmetricWalk (tensorGraph G H) := by
  intro u v
  rw [walkMat_tensorGraph, walkMat_tensorGraph, hG u.1 v.1, hH u.2 v.2]

/-- The walk operator of `G ⊗ H` factors as applying `W_H` in the second coordinate followed by
`W_G` in the first coordinate. -/
theorem walk_tensorGraph (G : LabelledGraph V₁ L₁) (H : LabelledGraph V₂ L₂)
    (f : V₁ × V₂ → ℝ) (p : V₁ × V₂) :
    walk (tensorGraph G H) f p = walk G (fun u => walk H (fun v => f (u, v)) p.2) p.1 := by
  unfold walk tensorGraph
  exact avg_prod _

/-- The tensor product of two in-regular graphs is in-regular. -/
theorem tensorGraph_inRegular {G : LabelledGraph V₁ L₁} {H : LabelledGraph V₂ L₂}
    (hG : InRegular G) (hH : InRegular H) : InRegular (tensorGraph G H) := by
  intro f
  rw [avg_prod, avg_prod]
  have h1 : (fun a : V₁ => avg (fun b : V₂ => walk (tensorGraph G H) f (a, b))) =
      walk G (fun u : V₁ => avg (fun b : V₂ => walk H (fun v => f (u, v)) b)) := by
    funext a
    simp_rw [walk_tensorGraph]
    unfold walk
    rw [avg_comm]
  rw [h1, hG]
  congr 1
  funext u
  exact hH (fun v => f (u, v))

/-- **Proposition 2.9 (upper bound):**
If `G` is a `lam₁`-spectral expander and `H` is a `lam₂`-spectral expander, then `G ⊗ H` is a
`(max lam₁ lam₂)`-spectral expander. Proved by decomposing any mean-zero `f(u, v)` into its
fiber-average `f₁(u) = 𝔼_v f(u, v)` and fiber-centered part `f₂(u, v) = f(u, v) - f₁(u)`. -/
theorem tensorGraph_isSpectral [Nonempty L₁] [Nonempty L₂]
    {G : LabelledGraph V₁ L₁} {H : LabelledGraph V₂ L₂} {lam₁ lam₂ : ℝ}
    (hG : IsSpectral G lam₁) (hH : IsSpectral H lam₂) :
    IsSpectral (tensorGraph G H) (max lam₁ lam₂) := by
  obtain ⟨h1_nn, hG_reg, hG_spec⟩ := hG
  obtain ⟨h2_nn, hH_reg, hH_spec⟩ := hH
  refine ⟨le_trans h1_nn (le_max_left _ _), tensorGraph_inRegular hG_reg hH_reg, ?_⟩
  intro f hf
  let f₁ : V₁ → ℝ := fun u => avg (fun v : V₂ => f (u, v))
  let f₂ : V₁ × V₂ → ℝ := fun p => f p - f₁ p.1
  have hf₁_zero : avg f₁ = 0 := by
    have : avg f₁ = avg f := (avg_prod f).symm
    rw [this, hf]
  have hf₂_fiber : ∀ u : V₁, avg (fun v : V₂ => f₂ (u, v)) = 0 := by
    intro u
    by_cases hV₂ : Nonempty V₂
    · simp only [f₂, f₁, avg_sub, avg_const, sub_self]
    · simp only [avg]
      have hcard : Fintype.card V₂ = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV₂)
      simp [hcard]
  have hnorm_split : avg (fun p => f p ^ 2) = avg (fun u => f₁ u ^ 2) + avg (fun p => f₂ p ^ 2) := by
    rw [avg_prod (fun p => f p ^ 2), avg_prod (fun p => f₂ p ^ 2), ← avg_add]
    congr 1
    funext u
    have hpt : (fun v : V₂ => f (u, v) ^ 2) =
        fun v : V₂ => f₁ u ^ 2 + f₂ (u, v) ^ 2 + (2 * f₁ u) * f₂ (u, v) := by
      funext v; simp only [f₂]; ring
    rw [hpt, avg_add, avg_add, avg_const_mul, hf₂_fiber u, mul_zero, add_zero]
    by_cases hV₂ : Nonempty V₂
    · rw [avg_const]
    · have hcard : Fintype.card V₂ = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV₂)
      have hf₁0 : f₁ u = 0 := by simp [f₁, avg, hcard]
      simp [hf₁0, avg, hcard]
  have hW_f₁ : ∀ p : V₁ × V₂, walk (tensorGraph G H) (fun q => f₁ q.1) p = walk G f₁ p.1 := by
    intro p
    rw [walk_tensorGraph]
    congr 1
    funext u
    exact walk_const H (f₁ u) |> congrFun |> (· p.2)
  have hW_split : ∀ p : V₁ × V₂,
      walk (tensorGraph G H) f p = walk G f₁ p.1 + walk (tensorGraph G H) f₂ p := by
    intro p
    have hfun : f = fun q => f₁ q.1 + f₂ q := funext fun q => by simp [f₂]
    conv_lhs => rw [hfun]
    rw [walk_add]
    dsimp only
    rw [hW_f₁ p]
  have hWf₂_fiber : ∀ u : V₁, avg (fun v : V₂ => walk (tensorGraph G H) f₂ (u, v)) = 0 := by
    intro u
    have h1 : (fun v : V₂ => walk (tensorGraph G H) f₂ (u, v)) =
        fun v : V₂ => avg (fun e₁ : L₁ => walk H (fun y => f₂ (G.nbr u e₁, y)) v) :=
      funext fun v => walk_tensorGraph G H f₂ (u, v)
    rw [h1, avg_comm]
    have hinner : (fun e₁ : L₁ => avg (fun v : V₂ => walk H (fun y => f₂ (G.nbr u e₁, y)) v)) =
        fun _ => 0 := funext fun e₁ => by rw [hH_reg, hf₂_fiber]
    rw [hinner]
    exact avg_const 0
  have hWnorm_split :
      avg (fun p => walk (tensorGraph G H) f p ^ 2) =
        avg (fun u => walk G f₁ u ^ 2) + avg (fun p => walk (tensorGraph G H) f₂ p ^ 2) := by
    rw [avg_prod (fun p => walk (tensorGraph G H) f p ^ 2),
      avg_prod (fun p => walk (tensorGraph G H) f₂ p ^ 2), ← avg_add]
    congr 1
    funext u
    have hpt : (fun v : V₂ => walk (tensorGraph G H) f (u, v) ^ 2) =
        fun v : V₂ => walk G f₁ u ^ 2 + walk (tensorGraph G H) f₂ (u, v) ^ 2 +
          (2 * walk G f₁ u) * walk (tensorGraph G H) f₂ (u, v) := by
      funext v; rw [hW_split (u, v)]; ring
    rw [hpt, avg_add, avg_add, avg_const_mul, hWf₂_fiber u, mul_zero, add_zero]
    by_cases hV₂ : Nonempty V₂
    · rw [avg_const]
    · have hcard : Fintype.card V₂ = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV₂)
      have hf₁0 : f₁ = fun _ => 0 := funext fun _ => by simp [f₁, avg, hcard]
      have hW0 : walk G f₁ u = 0 := by rw [hf₁0]; exact congrFun (walk_const G 0) u
      simp [hW0, avg, hcard]
  have hterm1 : avg (fun u => walk G f₁ u ^ 2) ≤ lam₁ ^ 2 * avg (fun u => f₁ u ^ 2) :=
    hG_spec f₁ hf₁_zero
  have hterm2 : avg (fun p => walk (tensorGraph G H) f₂ p ^ 2) ≤
      lam₂ ^ 2 * avg (fun p => f₂ p ^ 2) := by
    rw [avg_prod (fun p => walk (tensorGraph G H) f₂ p ^ 2), avg_comm]
    have hstep1 : ∀ v : V₂,
        avg (fun u : V₁ => walk (tensorGraph G H) f₂ (u, v) ^ 2) ≤
          avg (fun u : V₁ => walk H (fun y => f₂ (u, y)) v ^ 2) := by
      intro v
      have heq : (fun u : V₁ => walk (tensorGraph G H) f₂ (u, v) ^ 2) =
          fun u : V₁ => walk G (fun x => walk H (fun y => f₂ (x, y)) v) u ^ 2 := by
        funext u; rw [walk_tensorGraph]
      rw [heq]
      exact inRegular_avg_walk_sq_le hG_reg _
    calc avg (fun v : V₂ => avg (fun u : V₁ => walk (tensorGraph G H) f₂ (u, v) ^ 2))
        ≤ avg (fun v : V₂ => avg (fun u : V₁ => walk H (fun y => f₂ (u, y)) v ^ 2)) :=
          avg_mono hstep1
      _ = avg (fun u : V₁ => avg (fun v : V₂ => walk H (fun y => f₂ (u, y)) v ^ 2)) := avg_comm _
      _ ≤ avg (fun u : V₁ => lam₂ ^ 2 * avg (fun v : V₂ => f₂ (u, v) ^ 2)) :=
          avg_mono fun u => hH_spec (fun y => f₂ (u, y)) (hf₂_fiber u)
      _ = lam₂ ^ 2 * avg (fun p => f₂ p ^ 2) := by
          rw [avg_const_mul, avg_prod]
  have hlam1_le : lam₁ ^ 2 ≤ (max lam₁ lam₂) ^ 2 := by
    have := le_max_left lam₁ lam₂
    nlinarith
  have hlam2_le : lam₂ ^ 2 ≤ (max lam₁ lam₂) ^ 2 := by
    have := le_max_right lam₁ lam₂
    nlinarith
  have hnn1 : 0 ≤ avg (fun u => f₁ u ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hnn2 : 0 ≤ avg (fun p => f₂ p ^ 2) := avg_nonneg fun _ => sq_nonneg _
  rw [hWnorm_split, hnorm_split]
  nlinarith

/-- **Proposition 2.9 (undirected form):**
`G ⊗ H` is an undirected `(max lam₁ lam₂)`-spectral expander whenever `G, H` are. -/
theorem tensorGraph_isUndirectedSpectral [DecidableEq V₁] [DecidableEq V₂]
    [Nonempty L₁] [Nonempty L₂]
    {G : LabelledGraph V₁ L₁} {H : LabelledGraph V₂ L₂} {lam₁ lam₂ : ℝ}
    (hG : IsUndirectedSpectral G lam₁) (hH : IsUndirectedSpectral H lam₂) :
    IsUndirectedSpectral (tensorGraph G H) (max lam₁ lam₂) :=
  ⟨tensorGraph_isSymmetricWalk hG.1 hH.1, tensorGraph_isSpectral hG.2 hH.2⟩

/-- `Fin`-labelled tensor product preserves `IsUndirectedSpectral` with bound `max lam₁ lam₂`. -/
theorem tensorGraphFin_isUndirectedSpectral [DecidableEq V₁] [DecidableEq V₂]
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {G : LabelledGraph V₁ (Fin d₁)} {H : LabelledGraph V₂ (Fin d₂)} {lam₁ lam₂ : ℝ}
    (hG : IsUndirectedSpectral G lam₁) (hH : IsUndirectedSpectral H lam₂) :
    IsUndirectedSpectral (tensorGraphFin G H) (max lam₁ lam₂) := by
  haveI : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  haveI : Nonempty (Fin d₂) := ⟨⟨0, hd₂⟩⟩
  exact (tensorGraph_isUndirectedSpectral hG hH).relabelEdges _

/-- **Proposition 2.9 (tightness — left factor):**
Any spectral expansion bound `μ` for `G ⊗ H` (with `V₂, L₂` nonempty) is also a spectral bound
for `G`, witnessing `λ(G ⊗ H) ≥ λ(G)`. -/
theorem tensorGraph_spectral_tight_left [Nonempty V₂] [Nonempty L₂]
    {G : LabelledGraph V₁ L₁} {H : LabelledGraph V₂ L₂} {μ : ℝ}
    (hGH : IsSpectral (tensorGraph G H) μ) : IsSpectral G μ := by
  obtain ⟨hμ, hreg, hspec⟩ := hGH
  have hlift : ∀ g : V₁ → ℝ, avg (fun p : V₁ × V₂ => g p.1) = avg g := by
    intro g; rw [avg_prod]; simp_rw [avg_const]
  have hWlift : ∀ (g : V₁ → ℝ) (p : V₁ × V₂),
      walk (tensorGraph G H) (fun q => g q.1) p = walk G g p.1 := by
    intro g p
    rw [walk_tensorGraph]
    congr 1; funext u
    exact congrFun (walk_const H (g u)) p.2
  refine ⟨hμ, ?_, ?_⟩
  · intro g
    have h1 := hreg (fun q : V₁ × V₂ => g q.1)
    have h2 : walk (tensorGraph G H) (fun q : V₁ × V₂ => g q.1) = fun q => walk G g q.1 :=
      funext fun p => hWlift g p
    rw [h2, hlift (walk G g), hlift g] at h1
    exact h1
  · intro g hg
    have hg' : avg (fun q : V₁ × V₂ => g q.1) = 0 := by rw [hlift, hg]
    have h1 := hspec (fun q : V₁ × V₂ => g q.1) hg'
    have h2 : (fun u => walk (tensorGraph G H) (fun q : V₁ × V₂ => g q.1) u ^ 2) =
        fun q => walk G g q.1 ^ 2 := funext fun p => by rw [hWlift g p]
    rw [h2, hlift (fun u => walk G g u ^ 2), hlift (fun u => g u ^ 2)] at h1
    exact h1

/-- **Proposition 2.9 (tightness — right factor):**
Any spectral expansion bound `μ` for `G ⊗ H` (with `V₁, L₁` nonempty) is also a spectral bound
for `H`, witnessing `λ(G ⊗ H) ≥ λ(H)`. -/
theorem tensorGraph_spectral_tight_right [Nonempty V₁] [Nonempty L₁]
    {G : LabelledGraph V₁ L₁} {H : LabelledGraph V₂ L₂} {μ : ℝ}
    (hGH : IsSpectral (tensorGraph G H) μ) : IsSpectral H μ := by
  obtain ⟨hμ, hreg, hspec⟩ := hGH
  have hlift : ∀ g : V₂ → ℝ, avg (fun p : V₁ × V₂ => g p.2) = avg g := by
    intro g; rw [avg_prod]; exact avg_const (avg g)
  have hWlift : ∀ (g : V₂ → ℝ) (p : V₁ × V₂),
      walk (tensorGraph G H) (fun q => g q.2) p = walk H g p.2 := by
    intro g p
    rw [walk_tensorGraph]
    exact congrFun (walk_const G (walk H g p.2)) p.1
  refine ⟨hμ, ?_, ?_⟩
  · intro g
    have h1 := hreg (fun q : V₁ × V₂ => g q.2)
    have h2 : walk (tensorGraph G H) (fun q : V₁ × V₂ => g q.2) = fun q => walk H g q.2 :=
      funext fun p => hWlift g p
    rw [h2, hlift (walk H g), hlift g] at h1
    exact h1
  · intro g hg
    have hg' : avg (fun q : V₁ × V₂ => g q.2) = 0 := by rw [hlift, hg]
    have h1 := hspec (fun q : V₁ × V₂ => g q.2) hg'
    have h2 : (fun u => walk (tensorGraph G H) (fun q : V₁ × V₂ => g q.2) u ^ 2) =
        fun q => walk H g q.2 ^ 2 := funext fun p => by rw [hWlift g p]
    rw [h2, hlift (fun v => walk H g v ^ 2), hlift (fun v => g v ^ 2)] at h1
    exact h1

end TensorProduct

/-! ## Section 5: Rational Convex Combinations, Repaired Lemma 3.2, & Theorem 3.1 -/

section ConvexCombinationsAndErrorLB

/-- **Rational convex combination `μ G + (1 - μ) G'` (`Definition 3.3`):**
For `G : LabelledGraph V (Fin d₁)`, `G' : LabelledGraph V (Fin d₂)`, and rational `μ = a / b`
(`a ≤ b`, `0 < b`), constructs a `(d₁ * d₂ * b)`-regular graph on `V` whose walk matrix equals
`(a / b) * walkMat G + (1 - a / b) * walkMat G'`. -/
def convexCombGraph {V : Type} {d₁ d₂ : ℕ} (G : LabelledGraph V (Fin d₁))
    (G' : LabelledGraph V (Fin d₂)) (a b : ℕ) :
    LabelledGraph V (Fin (d₁ * d₂ * b)) where
  nbr u e :=
    let p := finProdFinEquiv.symm e
    let q := finProdFinEquiv.symm p.1
    if p.2.1 < a then G.nbr u q.1 else G'.nbr u q.2

/-- The walk operator of `convexCombGraph G G' a b` is the exact convex combination
`(a / b) * walk G + (1 - a / b) * walk G'`. -/
theorem walk_convexCombGraph {V : Type} {d₁ d₂ a b : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a ≤ b) (hb : 0 < b)
    (G : LabelledGraph V (Fin d₁)) (G' : LabelledGraph V (Fin d₂))
    (g : V → ℝ) (u : V) :
    walk (convexCombGraph G G' a b) g u =
      ((a : ℝ) / (b : ℝ)) * walk G g u + (1 - (a : ℝ) / (b : ℝ)) * walk G' g u := by
  haveI : Nonempty (Fin d₁) := ⟨⟨0, hd₁⟩⟩
  haveI : Nonempty (Fin d₂) := ⟨⟨0, hd₂⟩⟩
  unfold walk convexCombGraph
  rw [← avg_equiv finProdFinEquiv, avg_prod, avg_comm]
  have hinner : ∀ c : Fin b,
      avg (fun x : Fin (d₁ * d₂) =>
        g (if (finProdFinEquiv.symm (finProdFinEquiv (x, c))).2.1 < a then
            G.nbr u (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (x, c))).1).1
          else G'.nbr u (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (x, c))).1).2)) =
      if c.1 < a then walk G g u else walk G' g u := by
    intro c
    simp only [Equiv.symm_apply_apply]
    rw [← avg_equiv finProdFinEquiv, avg_prod]
    by_cases hc : c.1 < a
    · have h1 : (fun x : Fin d₁ => avg (fun y : Fin d₂ =>
          g (if c.1 < a then G.nbr u (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1
            else G'.nbr u (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2))) =
          fun x : Fin d₁ => g (G.nbr u x) := by
        funext x
        simp only [hc, ↓reduceIte, Equiv.symm_apply_apply]
        exact avg_const _
      rw [h1]; simp only [hc, ↓reduceIte]; rfl
    · have h1 : (fun x : Fin d₁ => avg (fun y : Fin d₂ =>
          g (if c.1 < a then G.nbr u (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1
            else G'.nbr u (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2))) =
          fun _ : Fin d₁ => walk G' g u := by
        funext x
        simp only [hc, ↓reduceIte, Equiv.symm_apply_apply]
        rfl
      rw [h1, avg_const]; simp only [hc, ↓reduceIte]
  simp_rw [hinner]
  change (∑ c : Fin b, (if c.1 < a then walk G g u else walk G' g u)) / (Fintype.card (Fin b) : ℝ) = _
  have hsum : ∑ c : Fin b, (if c.1 < a then walk G g u else walk G' g u) =
      (a : ℝ) * walk G g u + ((b - a : ℕ) : ℝ) * walk G' g u := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (Finset.univ.filter fun c : Fin b => c.1 < a).card = a := by
      have hbij : (Finset.univ.filter fun c : Fin b => c.1 < a) =
          (Finset.range a).attach.image fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hab⟩ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
        constructor
        · intro hc; exact ⟨c.1, hc, rfl⟩
        · rintro ⟨x, hx, hxc⟩; omega
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h))]
      simp
    have hc2 : (Finset.univ.filter fun c : Fin b => ¬ c.1 < a).card = b - a := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
        (p := fun c : Fin b => c.1 < a)
      rw [hc1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hc1, hc2]
  rw [hsum, Fintype.card_fin, Nat.cast_sub hab]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [hb']
  rfl

/-- The walk matrix of `convexCombGraph G G' a b` is `(a / b) walkMat G + (1 - a / b) walkMat G'`. -/
theorem walkMat_convexCombGraph {V : Type} [Fintype V] [DecidableEq V] {d₁ d₂ a b : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a ≤ b) (hb : 0 < b)
    (G : LabelledGraph V (Fin d₁)) (G' : LabelledGraph V (Fin d₂)) (u v : V) :
    walkMat (convexCombGraph G G' a b) u v =
      ((a : ℝ) / (b : ℝ)) * walkMat G u v + (1 - (a : ℝ) / (b : ℝ)) * walkMat G' u v :=
  walk_convexCombGraph hd₁ hd₂ hab hb G G' (fun x => if x = v then 1 else 0) u

/-- Rational convex combinations preserve `IsSymmetricWalk`. -/
theorem convexCombGraph_isSymmetricWalk {V : Type} [Fintype V] [DecidableEq V] {d₁ d₂ a b : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a ≤ b) (hb : 0 < b)
    {G : LabelledGraph V (Fin d₁)} {G' : LabelledGraph V (Fin d₂)}
    (hG : IsSymmetricWalk G) (hG' : IsSymmetricWalk G') :
    IsSymmetricWalk (convexCombGraph G G' a b) := by
  intro u v
  rw [walkMat_convexCombGraph hd₁ hd₂ hab hb, walkMat_convexCombGraph hd₁ hd₂ hab hb,
    hG u v, hG' u v]

/-- Minkowski triangle inequality in `L₂(avg)`: `√(avg ((f + g)²)) ≤ √(avg (f²)) + √(avg (g²))`. -/
theorem sqrt_avg_add_sq_le {α : Type} [Fintype α] (f g : α → ℝ) :
    √(avg (fun x => (f x + g x) ^ 2)) ≤ √(avg (fun x => f x ^ 2)) + √(avg (fun x => g x ^ 2)) := by
  have hf : 0 ≤ avg (fun x => f x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hg : 0 ≤ avg (fun x => g x ^ 2) := avg_nonneg fun _ => sq_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hexp : avg (fun x => (f x + g x) ^ 2) =
      avg (fun x => f x ^ 2) + avg (fun x => g x ^ 2) + 2 * avg (fun x => f x * g x) := by
    have h : (fun x => (f x + g x) ^ 2) = fun x => (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) :=
      funext fun x => by ring
    rw [h, avg_add, avg_add, avg_const_mul]
  have hcs := (le_abs_self _).trans (abs_avg_mul_le f g)
  rw [hexp]
  nlinarith [Real.sq_sqrt hf, Real.sq_sqrt hg]

/-- Rational convex combinations satisfy `IsSpectral` with convex combination of spectral bounds. -/
theorem convexCombGraph_isSpectral {V : Type} [Fintype V] {d₁ d₂ a b : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a ≤ b) (hb : 0 < b)
    {G : LabelledGraph V (Fin d₁)} {G' : LabelledGraph V (Fin d₂)} {lam₁ lam₂ : ℝ}
    (hG : IsSpectral G lam₁) (hG' : IsSpectral G' lam₂) :
    IsSpectral (convexCombGraph G G' a b)
      (((a : ℝ) / (b : ℝ)) * lam₁ + (1 - (a : ℝ) / (b : ℝ)) * lam₂) := by
  obtain ⟨h1_nn, hG_reg, hG_spec⟩ := hG
  obtain ⟨h2_nn, hG'_reg, hG'_spec⟩ := hG'
  set μ : ℝ := (a : ℝ) / (b : ℝ) with hμ_def
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ_def, div_le_one (by exact_mod_cast hb)]
    exact_mod_cast hab
  have h1mμ : 0 ≤ 1 - μ := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · intro g
    have hfun : walk (convexCombGraph G G' a b) g =
        fun u => μ * walk G g u + (1 - μ) * walk G' g u :=
      funext fun u => walk_convexCombGraph hd₁ hd₂ hab hb G G' g u
    rw [hfun, avg_add, avg_const_mul, avg_const_mul, hG_reg, hG'_reg]
    ring
  · intro g hg
    have hfun : walk (convexCombGraph G G' a b) g =
        fun u => μ * walk G g u + (1 - μ) * walk G' g u :=
      funext fun u => walk_convexCombGraph hd₁ hd₂ hab hb G G' g u
    rw [hfun]
    have htri := sqrt_avg_add_sq_le (fun u => μ * walk G g u) (fun u => (1 - μ) * walk G' g u)
    have hsq1 : avg (fun u => (μ * walk G g u) ^ 2) = μ ^ 2 * avg (fun u => walk G g u ^ 2) := by
      have : (fun u => (μ * walk G g u) ^ 2) = fun u => μ ^ 2 * (walk G g u ^ 2) :=
        funext fun u => by ring
      rw [this, avg_const_mul]
    have hsq2 : avg (fun u => ((1 - μ) * walk G' g u) ^ 2) =
        (1 - μ) ^ 2 * avg (fun u => walk G' g u ^ 2) := by
      have : (fun u => ((1 - μ) * walk G' g u) ^ 2) = fun u => (1 - μ) ^ 2 * (walk G' g u ^ 2) :=
        funext fun u => by ring
      rw [this, avg_const_mul]
    have hgnn : 0 ≤ avg (fun u => g u ^ 2) := avg_nonneg fun _ => sq_nonneg _
    have hs1 : √(avg (fun u => (μ * walk G g u) ^ 2)) ≤ μ * lam₁ * √(avg (fun u => g u ^ 2)) := by
      rw [hsq1, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ0]
      calc μ * √(avg (fun u => walk G g u ^ 2))
          ≤ μ * √(lam₁ ^ 2 * avg (fun u => g u ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hG_spec g hg)) hμ0
        _ = μ * lam₁ * √(avg (fun u => g u ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg lam₁), Real.sqrt_sq h1_nn]; ring
    have hs2 : √(avg (fun u => ((1 - μ) * walk G' g u) ^ 2)) ≤
        (1 - μ) * lam₂ * √(avg (fun u => g u ^ 2)) := by
      rw [hsq2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1mμ]
      calc (1 - μ) * √(avg (fun u => walk G' g u ^ 2))
          ≤ (1 - μ) * √(lam₂ ^ 2 * avg (fun u => g u ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hG'_spec g hg)) h1mμ
        _ = (1 - μ) * lam₂ * √(avg (fun u => g u ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg lam₂), Real.sqrt_sq h2_nn]; ring
    have hcomb : √(avg (fun u => (μ * walk G g u + (1 - μ) * walk G' g u) ^ 2)) ≤
        (μ * lam₁ + (1 - μ) * lam₂) * √(avg (fun u => g u ^ 2)) := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
    rw [Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _), mul_pow, Real.sq_sqrt hgnn] at hsq
    exact hsq

/-- Rational convex combinations preserve `IsUndirectedSpectral`. -/
theorem convexCombGraph_isUndirectedSpectral {V : Type} [Fintype V] [DecidableEq V] {d₁ d₂ a b : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hab : a ≤ b) (hb : 0 < b)
    {G : LabelledGraph V (Fin d₁)} {G' : LabelledGraph V (Fin d₂)} {lam₁ lam₂ : ℝ}
    (hG : IsUndirectedSpectral G lam₁) (hG' : IsUndirectedSpectral G' lam₂) :
    IsUndirectedSpectral (convexCombGraph G G' a b)
      (((a : ℝ) / (b : ℝ)) * lam₁ + (1 - (a : ℝ) / (b : ℝ)) * lam₂) :=
  ⟨convexCombGraph_isSymmetricWalk hd₁ hd₂ hab hb hG.1 hG'.1,
   convexCombGraph_isSpectral hd₁ hd₂ hab hb hG.2 hG'.2⟩

/-- The lazy complete graph `μ I_V + (1 - μ) J_V` for rational `μ = a / b`, with spectral
expansion at most `a / b`. -/
noncomputable def lazyCompleteGraph (V : Type) [Fintype V] (a b : ℕ) :
    LabelledGraph V (Fin (1 * Fintype.card V * b)) :=
  convexCombGraph (idGraph V) (completeGraph V) a b

/-- `lazyCompleteGraph V a b` is an undirected `(a / b)`-spectral expander. -/
theorem lazyCompleteGraph_isUndirectedSpectral (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    IsUndirectedSpectral (lazyCompleteGraph V a b) ((a : ℝ) / (b : ℝ)) := by
  unfold lazyCompleteGraph
  have h := convexCombGraph_isUndirectedSpectral Nat.one_pos (Fintype.card_pos (α := V)) hab hb
    (idGraph_isUndirectedSpectral V) (completeGraph_isUndirectedSpectral V)
  simpa only [mul_one, mul_zero, add_zero] using h

/-- Involution flipping `0 ↔ 1` on `Fin 2`. -/
def flipFin2 (s : Fin 2) : Fin 2 := if s = 0 then 1 else 0

/-- `flipFin2` is an involution. -/
theorem flipFin2_involutive (s : Fin 2) : flipFin2 (flipFin2 s) = s := by
  fin_cases s <;> decide

/-- Single width-2 permutation layer flipping state iff the read symbol belongs to `T : Finset (Fin d)`. -/
def parityLayer {d : ℕ} (T : Finset (Fin d)) : Layer 2 (Fin d) :=
  fun s a => if a ∈ T then flipFin2 s else s

/-- Single width-2 identity layer. -/
def idLayer2 (d : ℕ) : Layer 2 (Fin d) := fun s _ => s

/-- `parityLayer T` is a permutation layer for every subset `T`. -/
theorem parityLayer_isPermLayer {d : ℕ} (T : Finset (Fin d)) : IsPermLayer (parityLayer T) := by
  intro a
  refine ⟨fun s₁ s₂ h => ?_, fun t => ?_⟩
  · simp only [parityLayer] at h
    split_ifs at h
    · fin_cases s₁ <;> fin_cases s₂ <;> simp_all [flipFin2]
    · exact h
  · by_cases ha : a ∈ T
    · exact ⟨flipFin2 t, by simp [parityLayer, ha, flipFin2_involutive]⟩
    · exact ⟨t, by simp [parityLayer, ha]⟩

/-- `idLayer2 d` is a permutation layer. -/
theorem idLayer2_isPermLayer (d : ℕ) : IsPermLayer (idLayer2 d) :=
  fun _ => Function.bijective_id

/-- Width-2 permutation program repeating `parityLayer T` for all `2 ^ k` symbols. -/
def fullParityProg {d : ℕ} (T : Finset (Fin d)) : (k : ℕ) → Prog 2 (Fin d) k
  | 0 => parityLayer T
  | k + 1 => ((fullParityProg T k, fullParityProg T k) : Prog 2 (Fin d) k × Prog 2 (Fin d) k)

/-- Width-2 identity program of length `2 ^ k`. -/
def idProg2 (d : ℕ) : (k : ℕ) → Prog 2 (Fin d) k
  | 0 => idLayer2 d
  | k + 1 => ((idProg2 d k, idProg2 d k) : Prog 2 (Fin d) k × Prog 2 (Fin d) k)

/-- `fullParityProg T k` is a permutation branching program. -/
theorem fullParityProg_isPermProg {d : ℕ} (T : Finset (Fin d)) :
    ∀ k, IsPermProg (fullParityProg T k)
  | 0 => (isPermProg_zero_iff _).mpr (parityLayer_isPermLayer T)
  | k + 1 => (isPermProg_succ_iff _ _).mpr ⟨fullParityProg_isPermProg T k, fullParityProg_isPermProg T k⟩

/-- `idProg2 d k` is a permutation branching program. -/
theorem idProg2_isPermProg (d : ℕ) : ∀ k, IsPermProg (idProg2 d k)
  | 0 => (isPermProg_zero_iff _).mpr (idLayer2_isPermLayer d)
  | k + 1 => (isPermProg_succ_iff _ _).mpr ⟨idProg2_isPermProg d k, idProg2_isPermProg d k⟩

/-- Running `idProg2` leaves the state unchanged. -/
theorem run_idProg2 {d : ℕ} : ∀ (k : ℕ) (s : Fin 2) (x : Word (Fin d) k),
    run (idProg2 d k) s x = s
  | 0, _, _ => rfl
  | k + 1, s, x => by
    obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) k × Word (Fin d) k)
    change run (idProg2 d k) (run (idProg2 d k) s x₁) x₂ = s
    rw [run_idProg2 k s x₁, run_idProg2 k s x₂]

/-- Width-2 permutation program computing `⊕_{i < 2 ^ m} 1[σ_i ∈ T]` on the prefix of length
`2 ^ m` (`m ≤ ℓ`) and ignoring the remaining `2 ^ ℓ - 2 ^ m` symbols. -/
def prefixParityProg {d : ℕ} (T : Finset (Fin d)) (m : ℕ) : (ℓ : ℕ) → Prog 2 (Fin d) ℓ
  | 0 => if m = 0 then fullParityProg T 0 else idProg2 d 0
  | ℓ + 1 =>
    if m = ℓ + 1 then fullParityProg T (ℓ + 1)
    else ((prefixParityProg T m ℓ, idProg2 d ℓ) : Prog 2 (Fin d) ℓ × Prog 2 (Fin d) ℓ)

/-- `prefixParityProg T m ℓ` is a permutation branching program. -/
theorem prefixParityProg_isPermProg {d : ℕ} (T : Finset (Fin d)) (m : ℕ) :
    ∀ ℓ, IsPermProg (prefixParityProg T m ℓ)
  | 0 => by
    by_cases h : m = 0
    · simp only [prefixParityProg, h, ↓reduceIte]
      exact fullParityProg_isPermProg T 0
    · simp only [prefixParityProg, h, ↓reduceIte]
      exact idProg2_isPermProg d 0
  | ℓ + 1 => by
    by_cases h : m = ℓ + 1
    · simp only [prefixParityProg, h, ↓reduceIte]
      exact fullParityProg_isPermProg T (ℓ + 1)
    · simp only [prefixParityProg, h, ↓reduceIte]
      exact (isPermProg_succ_iff _ _).mpr ⟨prefixParityProg_isPermProg T m ℓ, idProg2_isPermProg d ℓ⟩

/-- Running `fullParityProg T k` on a duplicated pair `(x, x)` always returns to the start state
(because `parity(x) ⊕ parity(x) = 0`). -/
theorem run_fullParityProg_dup {d : ℕ} (T : Finset (Fin d)) :
    ∀ (k : ℕ) (s : Fin 2) (x : Word (Fin d) k),
      run (fullParityProg T (k + 1)) s ((x, x) : Word (Fin d) k × Word (Fin d) k) = s := by
  have hact : ∀ (m : ℕ) (w : Word (Fin d) m),
      (∀ t : Fin 2, run (fullParityProg T m) t w = t) ∨
      (∀ t : Fin 2, run (fullParityProg T m) t w = flipFin2 t) := by
    intro m
    induction m with
    | zero =>
      intro a
      let a' : Fin d := a
      by_cases ha : a' ∈ T
      · exact Or.inr fun t => by change parityLayer T t a' = flipFin2 t; simp [parityLayer, ha]
      · exact Or.inl fun t => by change parityLayer T t a' = t; simp [parityLayer, ha]
    | succ m ihm =>
      intro w
      obtain ⟨w₁, w₂⟩ := (w : Word (Fin d) m × Word (Fin d) m)
      rcases ihm w₁ with h1 | h1 <;> rcases ihm w₂ with h2 | h2
      · exact Or.inl fun t => by
          change run (fullParityProg T m) (run (fullParityProg T m) t w₁) w₂ = t
          rw [h1, h2]
      · exact Or.inr fun t => by
          change run (fullParityProg T m) (run (fullParityProg T m) t w₁) w₂ = flipFin2 t
          rw [h1, h2]
      · exact Or.inr fun t => by
          change run (fullParityProg T m) (run (fullParityProg T m) t w₁) w₂ = flipFin2 t
          rw [h1, h2]
      · exact Or.inl fun t => by
          change run (fullParityProg T m) (run (fullParityProg T m) t w₁) w₂ = t
          rw [h1, h2, flipFin2_involutive]
  intro k s x
  change run (fullParityProg T k) (run (fullParityProg T k) s x) x = s
  rcases hact k x with h | h
  · rw [h, h]
  · rw [h, h, flipFin2_involutive]

/-- Exact uniform transition matrix of `fullParityProg T k`: for `p = |T| / d`,
`(uniMat (fullParityProg T k)) 0 1 = (1 - (1 - 2 * p) ^ (2 ^ k)) / 2`. -/
theorem uniMat_fullParityProg {d : ℕ} (hd : 0 < d) (T : Finset (Fin d)) :
    ∀ k : ℕ,
      let p : ℝ := (T.card : ℝ) / (d : ℝ)
      uniMat (fullParityProg T k) 0 0 = (1 + (1 - 2 * p) ^ (2 ^ k)) / 2 ∧
      uniMat (fullParityProg T k) 0 1 = (1 - (1 - 2 * p) ^ (2 ^ k)) / 2 ∧
      uniMat (fullParityProg T k) 1 0 = (1 - (1 - 2 * p) ^ (2 ^ k)) / 2 ∧
      uniMat (fullParityProg T k) 1 1 = (1 + (1 - 2 * p) ^ (2 ^ k)) / 2
  | 0 => by
    intro p
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hcntT : avg (fun a : Fin d => if a ∈ T then (1 : ℝ) else 0) = p := by
      unfold avg
      rw [Finset.sum_boole, Fintype.card_fin]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, p]
    have hcntTc : avg (fun a : Fin d => if a ∉ T then (1 : ℝ) else 0) = 1 - p := by
      haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have hsplit : (fun a : Fin d => if a ∉ T then (1 : ℝ) else 0) =
          fun a : Fin d => 1 - (if a ∈ T then (1 : ℝ) else 0) := funext fun a => by
        by_cases ha : a ∈ T <;> simp [ha]
      rw [hsplit, avg_sub, avg_const, hcntT]
    have h00 : uniMat (fullParityProg T 0) 0 0 = 1 - p := by
      rw [← hcntTc]; unfold uniMat avgMat transMat; congr 1; funext a
      let a' : Fin d := a
      change (if parityLayer T 0 a' = 0 then (1 : ℝ) else 0) = if a' ∉ T then 1 else 0
      by_cases ha : a' ∈ T <;> simp [parityLayer, flipFin2, ha]
    have h01 : uniMat (fullParityProg T 0) 0 1 = p := by
      rw [← hcntT]; unfold uniMat avgMat transMat; congr 1; funext a
      let a' : Fin d := a
      change (if parityLayer T 0 a' = 1 then (1 : ℝ) else 0) = if a' ∈ T then 1 else 0
      by_cases ha : a' ∈ T <;> simp [parityLayer, flipFin2, ha]
    have h10 : uniMat (fullParityProg T 0) 1 0 = p := by
      rw [← hcntT]; unfold uniMat avgMat transMat; congr 1; funext a
      let a' : Fin d := a
      change (if parityLayer T 1 a' = 0 then (1 : ℝ) else 0) = if a' ∈ T then 1 else 0
      by_cases ha : a' ∈ T <;> simp [parityLayer, flipFin2, ha]
    have h11 : uniMat (fullParityProg T 0) 1 1 = 1 - p := by
      rw [← hcntTc]; unfold uniMat avgMat transMat; congr 1; funext a
      let a' : Fin d := a
      change (if parityLayer T 1 a' = 1 then (1 : ℝ) else 0) = if a' ∉ T then 1 else 0
      by_cases ha : a' ∈ T <;> simp [parityLayer, flipFin2, ha]
    rw [h00, h01, h10, h11]
    refine ⟨by ring, by ring, by ring, by ring⟩
  | k + 1 => by
    intro p
    obtain ⟨h00, h01, h10, h11⟩ := uniMat_fullParityProg hd T k
    have hmat : uniMat (fullParityProg T (k + 1)) =
        uniMat (fullParityProg T k) * uniMat (fullParityProg T k) :=
      uniMat_succ (fullParityProg T k) (fullParityProg T k)
    have hp : (1 - 2 * p) ^ (2 ^ (k + 1)) = ((1 - 2 * p) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hmat, hp]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- Taking the leftmost subtree of depth `m ≤ ℓ` of a `Word`. -/
def leftPrefix {Sym : Type} (m : ℕ) : (ℓ : ℕ) → m ≤ ℓ → Word Sym ℓ → Word Sym m
  | 0, hm, x => by
    have : m = 0 := by omega
    subst this; exact x
  | ℓ + 1, hm, x =>
    if h : m = ℓ + 1 then h ▸ x
    else leftPrefix m ℓ (by omega) (x : Word Sym ℓ × Word Sym ℓ).1

/-- Running `prefixParityProg T m ℓ` depends only on `leftPrefix m ℓ`. -/
theorem run_prefixParityProg {d : ℕ} (T : Finset (Fin d)) (m : ℕ) :
    ∀ (ℓ : ℕ) (hm : m ≤ ℓ) (s : Fin 2) (x : Word (Fin d) ℓ),
      run (prefixParityProg T m ℓ) s x = run (fullParityProg T m) s (leftPrefix m ℓ hm x)
  | 0, hm, s, x => by
    have h0 : m = 0 := by omega
    subst h0
    simp [prefixParityProg, leftPrefix]
  | ℓ + 1, _hm, s, x => by
    by_cases h : m = ℓ + 1
    · subst h; simp [prefixParityProg, leftPrefix]
    · simp only [prefixParityProg, leftPrefix, h, ↓reduceIte, ↓reduceDIte]
      obtain ⟨x₁, x₂⟩ := (x : Word (Fin d) ℓ × Word (Fin d) ℓ)
      change run (idProg2 d ℓ) (run (prefixParityProg T m ℓ) s x₁) x₂ = _
      rw [run_idProg2, run_prefixParityProg T m ℓ (by omega) s x₁]

/-- Uniform acceptance probability of `prefixParityProg T m ℓ` equals that of `fullParityProg T m`. -/
theorem uniAccept_prefixParityProg {d : ℕ} (hd : 0 < d) (T : Finset (Fin d)) (m : ℕ) :
    ∀ (ℓ : ℕ), m ≤ ℓ →
      uniAccept (prefixParityProg T m ℓ) 0 {1} = uniAccept (fullParityProg T m) 0 {1}
  | 0, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | ℓ + 1, _hm => by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    by_cases h : m = ℓ + 1
    · subst h; simp [prefixParityProg]
    · unfold uniAccept
      have hfun : (fun x : Word (Fin d) ℓ × Word (Fin d) ℓ =>
          if run (prefixParityProg T m (ℓ + 1)) 0 x ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0) =
          fun x : Word (Fin d) ℓ × Word (Fin d) ℓ =>
            if run (prefixParityProg T m ℓ) 0 x.1 ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0 := by
        funext x
        have hrun : run (prefixParityProg T m (ℓ + 1)) 0 x = run (prefixParityProg T m ℓ) 0 x.1 := by
          simp only [prefixParityProg, h, ↓reduceIte]
          exact run_idProg2 ℓ _ x.2
        rw [hrun]
      change avg (fun x : Word (Fin d) ℓ × Word (Fin d) ℓ =>
          if run (prefixParityProg T m (ℓ + 1)) 0 x ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0) = _
      haveI : Nonempty (Word (Fin d) ℓ) := inferInstance
      rw [hfun, avg_prod]
      have hconst : (fun a : Word (Fin d) ℓ =>
          avg (fun _ : Word (Fin d) ℓ =>
            if run (prefixParityProg T m ℓ) 0 a ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0)) =
          fun a : Word (Fin d) ℓ =>
            if run (prefixParityProg T m ℓ) 0 a ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0 :=
        funext fun _ => avg_const _
      rw [hconst]
      exact uniAccept_prefixParityProg hd T m ℓ (by omega)

/-- The canonical repaired threshold subset `T = {0, ..., ⌊d / 2⌋ - 1}` of `Fin d` (size `d / 2`),
fixing the published `T = {0, ..., ⌊d / 2⌋}` off-by-one bug at `d = 2`. -/
def halfAlphabetSet (d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun a : Fin d => a.1 < d / 2

/-- `halfAlphabetSet d` has cardinality `d / 2`. -/
theorem card_halfAlphabetSet (d : ℕ) : (halfAlphabetSet d).card = d / 2 := by
  have hle : d / 2 ≤ d := Nat.div_le_self d 2
  have hbij : halfAlphabetSet d =
      (Finset.range (d / 2)).attach.image
        fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hle⟩ := by
    ext c
    simp only [halfAlphabetSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    constructor
    · intro hc; exact ⟨c.1, hc, rfl⟩
    · rintro ⟨x, hx, hxc⟩; omega
  rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h))]
  simp

/-- For `d ≥ 2` and `m ≥ 1`, the uniform acceptance probability of `fullParityProg (halfAlphabetSet d) m`
lies strictly in `[4 / 9, 1 / 2] ⊆ (1 / 3, 2 / 3)`. -/
theorem uniAccept_halfAlphabet_bounds {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (4 / 9 : ℝ) ≤ uniAccept (fullParityProg (halfAlphabetSet d) m) 0 {1} ∧
      uniAccept (fullParityProg (halfAlphabetSet d) m) 0 {1} ≤ 1 / 2 := by
  have hacc : uniAccept (fullParityProg (halfAlphabetSet d) m) 0 {1} =
      uniMat (fullParityProg (halfAlphabetSet d) m) 0 1 := by
    unfold uniAccept
    rw [avg_accept_eq_sum (fullParityProg (halfAlphabetSet d) m) (fun x => x) 0 {1}]
    simp [uniMat]
  rw [hacc, (uniMat_fullParityProg (by omega) (halfAlphabetSet d) m).2.1, card_halfAlphabetSet]
  set p : ℝ := ((d / 2 : ℕ) : ℝ) / (d : ℝ) with hp_def
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp_le : p ≤ 1 / 2 := by
    rw [hp_def, div_le_div_iff₀ hd_pos two_pos]
    have : 2 * (d / 2) ≤ d := Nat.mul_div_le d 2
    have hr : (2 : ℝ) * ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have hp_ge : 1 / 3 ≤ p := by
    rw [hp_def, div_le_div_iff₀ (by norm_num) hd_pos]
    have : d ≤ 3 * (d / 2) := by omega
    have hr : (d : ℝ) ≤ 3 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hq0 : 0 ≤ 1 - 2 * p := by linarith
  have hq1 : 1 - 2 * p ≤ 1 / 3 := by linarith
  have hpow_nn : 0 ≤ (1 - 2 * p) ^ (2 ^ m) := pow_nonneg hq0 _
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hpow_le : (1 - 2 * p) ^ (2 ^ m) ≤ 1 / 9 := by
    calc (1 - 2 * p) ^ (2 ^ m) ≤ (1 / 3 : ℝ) ^ (2 ^ m) := pow_le_pow_left₀ hq0 hq1 _
      _ ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2m
      _ = 1 / 9 := by norm_num
  constructor <;> linarith

/-- Degree schedule for `singleLazyTower`: complete-graph degrees away from `r`, and
`1 * d ^ (2 ^ r) * b` at level `r`. -/
def singleLazyDeg (d ℓ : ℕ) (r : Fin ℓ) (b : ℕ) (j : Fin ℓ) : ℕ :=
  if j.1 < r.1 then d ^ (2 ^ j.1)
  else if j.1 = r.1 then 1 * d ^ (2 ^ r.1) * b
  else (d ^ (2 ^ r.1) * (1 * d ^ (2 ^ r.1) * b)) ^ (2 ^ (j.1 - (r.1 + 1)))

/-- Every degree in `singleLazyDeg` is positive when `0 < d` and `0 < b`. -/
theorem singleLazyDeg_pos {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {b : ℕ} (hb : 0 < b) (j : Fin ℓ) :
    0 < singleLazyDeg d ℓ r b j := by
  unfold singleLazyDeg
  split_ifs
  · exact Nat.pow_pos hd
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.pow_pos hd)) hb
  · exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hd)
      (Nat.mul_pos (Nat.mul_pos Nat.one_pos (Nat.pow_pos hd)) hb))

/-- Seed cardinality at levels `k ≤ r` of `singleLazyDeg`. -/
theorem card_seed_singleLazyDeg_le {d ℓ : ℕ} (r : Fin ℓ) (b : ℕ) :
    ∀ k : ℕ, k ≤ r.1 →
      Fintype.card (Seed (Fin d) (extLab ℓ (singleLazyDeg d ℓ r b)) k) = d ^ (2 ^ k)
  | 0, _ => by simp [Seed.card_zero]
  | k + 1, hk => by
    have hkℓ : k < ℓ := lt_of_lt_of_le (by omega) r.2.le
    rw [Seed.card_succ, card_seed_singleLazyDeg_le r b k (by omega),
      card_extLab_of_lt (singleLazyDeg d ℓ r b) ⟨k, hkℓ⟩]
    have hlt : k < r.1 := by omega
    simp only [singleLazyDeg, hlt, ↓reduceIte, ← pow_add, pow_succ, mul_two]

/-- Seed cardinality at levels `r + 1 ≤ k ≤ ℓ` of `singleLazyDeg`. -/
theorem card_seed_singleLazyDeg_ge {d ℓ : ℕ} (r : Fin ℓ) (b : ℕ) :
    ∀ k : ℕ, r.1 + 1 ≤ k → k ≤ ℓ →
      Fintype.card (Seed (Fin d) (extLab ℓ (singleLazyDeg d ℓ r b)) k) =
        (d ^ (2 ^ r.1) * (1 * d ^ (2 ^ r.1) * b)) ^ (2 ^ (k - (r.1 + 1))) := by
  intro k hkr hkℓ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkr
  induction m with
  | zero =>
    simp only [add_zero, Nat.sub_self, pow_zero, pow_one]
    rw [Seed.card_succ, card_seed_singleLazyDeg_le r b r.1 le_rfl,
      card_extLab_of_lt (singleLazyDeg d ℓ r b) r]
    simp [singleLazyDeg]
  | succ m ih =>
    have hstep_lt : r.1 + 1 + m < ℓ := by omega
    have hnotlt : ¬ (r.1 + 1 + m < r.1) := by omega
    have hne : r.1 + 1 + m ≠ r.1 := by omega
    rw [show r.1 + 1 + (m + 1) = (r.1 + 1 + m) + 1 by omega, Seed.card_succ,
      ih (by omega) (by omega), card_extLab_of_lt (singleLazyDeg d ℓ r b) ⟨r.1 + 1 + m, hstep_lt⟩]
    simp only [singleLazyDeg, hnotlt, hne, ↓reduceIte, show r.1 + 1 + m - (r.1 + 1) = m by omega,
      show r.1 + 1 + m + 1 - (r.1 + 1) = m + 1 by omega, ← pow_add, pow_succ, mul_two]

/-- **Single-level lazy-complete INW tower:**
Uses `completeGraph` at every level `j ≠ r`, and `lazyCompleteGraph _ a b` (`μ I + (1 - μ) J`)
at level `r : Fin ℓ`. -/
noncomputable def singleLazyTower (d ℓ : ℕ) (hd : 0 < d) (r : Fin ℓ) (a b : ℕ) (hb : 0 < b) :
    INWGraphTower d ℓ where
  deg := singleLazyDeg d ℓ r b
  deg_pos := singleLazyDeg_pos hd r hb
  graph j :=
    if hlt : j.1 < r.1 then
      have hEq : Fintype.card (Seed (Fin d) (extLab ℓ (singleLazyDeg d ℓ r b)) j.1) =
          singleLazyDeg d ℓ r b j := by
        rw [card_seed_singleLazyDeg_le r b j.1 hlt.le]; simp [singleLazyDeg, hlt]
      relabelEdges (completeGraph _) (finCongr hEq.symm)
    else if heq : j.1 = r.1 then
      have hEq : 1 * Fintype.card (Seed (Fin d) (extLab ℓ (singleLazyDeg d ℓ r b)) j.1) * b =
          singleLazyDeg d ℓ r b j := by
        rw [card_seed_singleLazyDeg_le r b j.1 heq.le]; simp [singleLazyDeg, hlt, heq]
      relabelEdges (lazyCompleteGraph _ a b) (finCongr hEq.symm)
    else
      have hEq : Fintype.card (Seed (Fin d) (extLab ℓ (singleLazyDeg d ℓ r b)) j.1) =
          singleLazyDeg d ℓ r b j := by
        rw [card_seed_singleLazyDeg_ge r b j.1 (by omega) j.2.le]; simp [singleLazyDeg, hlt, heq]
      relabelEdges (completeGraph _) (finCongr hEq.symm)

/-- `singleLazyTower` satisfies every constraint `lam` with `0 ≤ lam j` and `a / b ≤ lam r`. -/
theorem singleLazyTower_satisfiesConstraint {d ℓ : ℕ} (hd : 0 < d) (r : Fin ℓ) {a b : ℕ}
    (hab : a ≤ b) (hb : 0 < b) {lam : Fin ℓ → ℝ} (hlam0 : ∀ j, 0 ≤ lam j)
    (hr : ((a : ℝ) / (b : ℝ)) ≤ lam r) :
    SatisfiesConstraint (singleLazyTower d ℓ hd r a b hb) lam := by
  intro j
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : ∀ k, Nonempty (extLab ℓ (singleLazyDeg d ℓ r b) k) :=
    extLabNonempty (singleLazyDeg_pos hd r hb)
  haveI : Nonempty (Seed (Fin d) (extLab ℓ (singleLazyDeg d ℓ r b)) j.1) := inferInstance
  change IsUndirectedSpectral ((singleLazyTower d ℓ hd r a b hb).graph j) (lam j)
  dsimp only [singleLazyTower]
  split_ifs with hlt heq
  · exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)
  · have hj : j = r := Fin.ext heq
    subst hj
    exact ((lazyCompleteGraph_isUndirectedSpectral _ hab hb).relabelEdges _).mono hr
  · exact ((completeGraph_isUndirectedSpectral _).relabelEdges _).mono (hlam0 j)

/-- On any tower whose first `k` levels (`j < k`) are complete graphs, `T.genAt k` pushes the
uniform seed distribution forward to the uniform distribution on `Word (Fin d) k`. -/
theorem avg_genAt_complete_prefix {d ℓ : ℕ} (hd : 0 < d) (T : INWGraphTower d ℓ) :
    ∀ (k : ℕ) (hk : k ≤ ℓ),
      (∀ (j : Fin ℓ), j.1 < k →
        ∃ e : Fin (T.deg j) ≃ Seed (Fin d) (extLab ℓ T.deg) j.1,
          ∀ u l, (T.graph j).nbr u l = e l) →
      ∀ f : Word (Fin d) k → ℝ,
        avg (fun z : Seed (Fin d) (extLab ℓ T.deg) k => f (T.genAt k hk z)) = avg f
  | 0, _, _, f => rfl
  | k + 1, hk, hcomp, f => by
    have hk' : k < ℓ := by omega
    obtain ⟨e, he⟩ := hcomp ⟨k, hk'⟩ (Nat.lt_succ_self k)
    have hcomp_k : ∀ j : Fin ℓ, j.1 < k →
        ∃ e' : Fin (T.deg j) ≃ Seed (Fin d) (extLab ℓ T.deg) j.1,
          ∀ u l, (T.graph j).nbr u l = e' l :=
      fun j hj => hcomp j (Nat.lt_succ_of_lt hj)
    let fPair : Word (Fin d) k × Word (Fin d) k → ℝ := fun p => f p
    have hlhs : avg (fun z : Seed (Fin d) (extLab ℓ T.deg) (k + 1) => f (T.genAt (k + 1) hk z)) =
        avg (fun z : Seed (Fin d) (extLab ℓ T.deg) k × extLab ℓ T.deg k =>
          fPair (T.genAt k (by omega) z.1,
            T.genAt k (by omega) ((T.graph ⟨k, hk'⟩).nbr z.1 (extLabEquiv T.deg ⟨k, hk'⟩ z.2)))) := rfl
    rw [hlhs]
    simp_rw [he]
    rw [avg_prod]
    have hinner : ∀ z₁ : Seed (Fin d) (extLab ℓ T.deg) k,
        avg (fun l : extLab ℓ T.deg k =>
          fPair (T.genAt k (by omega) z₁, T.genAt k (by omega) (e (extLabEquiv T.deg ⟨k, hk'⟩ l)))) =
        avg (fun y : Word (Fin d) k => fPair (T.genAt k (by omega) z₁, y)) := by
      intro z₁
      have hrew := avg_equiv ((extLabEquiv T.deg ⟨k, hk'⟩).trans e)
        (fun z₂ => fPair (T.genAt k (by omega) z₁, T.genAt k (by omega) z₂))
      simp only [Equiv.trans_apply] at hrew
      rw [hrew]
      exact avg_genAt_complete_prefix hd T k (by omega) hcomp_k (fun y => fPair (T.genAt k (by omega) z₁, y))
    simp_rw [hinner]
    rw [avg_genAt_complete_prefix hd T k (by omega) hcomp_k (fun x => avg (fun y => fPair (x, y)))]
    exact (avg_prod fPair).symm

/-- Averaging a function of the `m`-prefix of `T.genAt ℓ` over `Seed ℓ` equals averaging over
`Seed m` when all levels above `m` are in-regular (which holds for every `SatisfiesConstraint`
tower). -/
theorem avg_leftPrefix_genAt {d ℓ : ℕ} (T : INWGraphTower d ℓ) {m : ℕ} :
    ∀ (k : ℕ) (hmk : m ≤ k) (hkℓ : k ≤ ℓ) (f : Word (Fin d) m → ℝ),
      avg (fun z : Seed (Fin d) (extLab ℓ T.deg) k =>
        f (leftPrefix m k hmk (T.genAt k hkℓ z))) =
      avg (fun z : Seed (Fin d) (extLab ℓ T.deg) m => f (T.genAt m (hmk.trans hkℓ) z))
  | 0, hmk, hkℓ, f => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | k + 1, hmk, hkℓ, f => by
    haveI : Nonempty (extLab ℓ T.deg k) := extLabNonempty T.deg_pos k
    by_cases heq : m = k + 1
    · subst heq; simp [leftPrefix]
    · have hmk' : m ≤ k := by omega
      have hfun : (fun z : Seed (Fin d) (extLab ℓ T.deg) k × extLab ℓ T.deg k =>
          f (leftPrefix m (k + 1) hmk (T.genAt (k + 1) hkℓ z))) =
          fun z : Seed (Fin d) (extLab ℓ T.deg) k × extLab ℓ T.deg k =>
            f (leftPrefix m k hmk' (T.genAt k (by omega) z.1)) := by
        funext z
        simp only [leftPrefix, heq, ↓reduceDIte]
        rfl
      change avg (fun z : Seed (Fin d) (extLab ℓ T.deg) k × extLab ℓ T.deg k =>
          f (leftPrefix m (k + 1) hmk (T.genAt (k + 1) hkℓ z))) = _
      rw [hfun, avg_prod]
      simp_rw [avg_const]
      exact avg_leftPrefix_genAt T k hmk' (by omega) f

/-- Exact acceptance probability of `prefixParityProg S_alf (r + 1) ℓ` on any INW tower whose
levels below `r` are complete graphs and whose level-`r` graph has the walk operator of
`lazyCompleteGraph _ a b`. -/
theorem genAccept_singleLazy_step {d ℓ : ℕ} (hd : 0 < d) (T : INWGraphTower d ℓ)
    (r : Fin ℓ) {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (S_alf : Finset (Fin d))
    (hcomp : ∀ j : Fin ℓ, j.1 < r.1 →
      ∃ e : Fin (T.deg j) ≃ Seed (Fin d) (extLab ℓ T.deg) j.1, ∀ u l, (T.graph j).nbr u l = e l)
    (hlazy : ∀ (g : Seed (Fin d) (extLab ℓ T.deg) r.1 → ℝ)
        (z₁ : Seed (Fin d) (extLab ℓ T.deg) r.1),
      walk (T.graph r) g z₁ = walk (lazyCompleteGraph _ a b) g z₁) :
    T.genAccept (prefixParityProg S_alf (r.1 + 1) ℓ) 0 {1} =
      (1 - (a : ℝ) / (b : ℝ)) * uniAccept (fullParityProg S_alf (r.1 + 1)) 0 {1} := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : ∀ k, Nonempty (extLab ℓ T.deg k) := extLabNonempty T.deg_pos
  haveI : Nonempty (Seed (Fin d) (extLab ℓ T.deg) r.1) := inferInstance
  let B := prefixParityProg S_alf (r.1 + 1) ℓ
  let fp : Word (Fin d) (r.1 + 1) → ℝ := fun w =>
    if run (fullParityProg S_alf (r.1 + 1)) 0 w ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0
  let fpPair : Word (Fin d) r.1 × Word (Fin d) r.1 → ℝ := fun p => fp p
  unfold INWGraphTower.genAccept INWGraphTower.gen
  have hfun : (fun z : Seed (Fin d) (extLab ℓ T.deg) ℓ =>
      if run B 0 (T.genAt ℓ le_rfl z) ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0) =
      fun z => fp (leftPrefix (r.1 + 1) ℓ r.2 (T.genAt ℓ le_rfl z)) := by
    funext z; simp only [fp, B]; rw [run_prefixParityProg S_alf (r.1 + 1) ℓ r.2]
  rw [hfun, avg_leftPrefix_genAt T ℓ (m := r.1 + 1) r.2 le_rfl fp]
  change avg (fun z : Seed (Fin d) (extLab ℓ T.deg) r.1 × extLab ℓ T.deg r.1 =>
    fpPair (T.genAt r.1 r.2.le z.1,
      T.genAt r.1 r.2.le ((T.graph r).nbr z.1 (extLabEquiv T.deg r z.2)))) = _
  rw [avg_prod]
  have hstep : ∀ z₁ : Seed (Fin d) (extLab ℓ T.deg) r.1,
      avg (fun e : extLab ℓ T.deg r.1 =>
        fpPair (T.genAt r.1 r.2.le z₁,
          T.genAt r.1 r.2.le ((T.graph r).nbr z₁ (extLabEquiv T.deg r e)))) =
      (1 - (a : ℝ) / (b : ℝ)) * avg (fun z₂ : Seed (Fin d) (extLab ℓ T.deg) r.1 =>
        fpPair (T.genAt r.1 r.2.le z₁, T.genAt r.1 r.2.le z₂)) := by
    intro z₁
    let g : Seed (Fin d) (extLab ℓ T.deg) r.1 → ℝ := fun z₂ =>
      fpPair (T.genAt r.1 r.2.le z₁, T.genAt r.1 r.2.le z₂)
    change avg (fun e : extLab ℓ T.deg r.1 => g ((T.graph r).nbr z₁ (extLabEquiv T.deg r e))) = _
    rw [avg_equiv (extLabEquiv T.deg r) (fun l => g ((T.graph r).nbr z₁ l))]
    change walk (T.graph r) g z₁ = _
    rw [hlazy g z₁, lazyCompleteGraph,
      walk_convexCombGraph Nat.one_pos Fintype.card_pos hab hb,
      walk_idGraph, walk_completeGraph]
    have hgz₁ : g z₁ = 0 := by
      simp only [g, fpPair, fp, run_fullParityProg_dup, Finset.mem_singleton]
      norm_num
    rw [hgz₁, mul_zero, zero_add]
  simp_rw [hstep, avg_const_mul]
  congr 1
  have hinner2 : ∀ z₁ : Seed (Fin d) (extLab ℓ T.deg) r.1,
      avg (fun z₂ : Seed (Fin d) (extLab ℓ T.deg) r.1 =>
        fpPair (T.genAt r.1 r.2.le z₁, T.genAt r.1 r.2.le z₂)) =
      avg (fun y : Word (Fin d) r.1 => fpPair (T.genAt r.1 r.2.le z₁, y)) := fun z₁ =>
    avg_genAt_complete_prefix hd T r.1 r.2.le hcomp (fun y => fpPair (T.genAt r.1 r.2.le z₁, y))
  simp_rw [hinner2]
  rw [avg_genAt_complete_prefix hd T r.1 r.2.le hcomp (fun x => avg (fun y => fpPair (x, y)))]
  exact (avg_prod fpPair).symm

/-- **Repaired Lemma 3.2 (`hpv24_lemma3_2`, `[F-HPV24-2]`):**
For every alphabet size `d ≥ 2`, `0 < ε` with `3 * ε < 1`, length `2 ^ ℓ`, and constraint
`lam : Fin ℓ → ℝ` (`∀ i, 0 ≤ lam i`) having some level `r : Fin ℓ` with `3 * ε < lam r`, there
exists an undirected INW tower `T` satisfying `lam` and a width-2 permutation ROBP `B` of length
`2 ^ ℓ` over alphabet `Fin d` such that `|T.genAccept B 0 {1} - uniAccept B 0 {1}| > ε`. -/
theorem hpv24_lemma3_2 {d ℓ : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : 3 * ε < 1)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (r : Fin ℓ) (hr : 3 * ε < lam r) :
    ∃ (T : INWGraphTower d ℓ) (B : Prog 2 (Fin d) ℓ),
      SatisfiesConstraint T lam ∧ IsPermProg B ∧
      ε < |T.genAccept B 0 {1} - uniAccept B 0 {1}| := by
  have hhi : 3 * ε < min (lam r) 1 := lt_min hr hε1
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hhi
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast this
  have hq_le1 : q ≤ 1 := by
    have : (q : ℝ) ≤ 1 := (hq_hi.le).trans (min_le_right _ _)
    exact_mod_cast this
  have ha_nn : 0 ≤ q.num := Int.le_of_lt (Rat.num_pos.mpr hq_pos)
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have hb_pos : 0 < b := q.den_pos
  have hab : a ≤ b := by
    have hnum_le : q.num ≤ (q.den : ℤ) := by
      have h2 : (q : ℝ) ≤ 1 := by exact_mod_cast hq_le1
      have hqeq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
      rw [hqeq, div_le_one (by exact_mod_cast hb_pos)] at h2
      exact_mod_cast h2
    omega
  have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have : (a : ℤ) = q.num := Int.toNat_of_nonneg ha_nn
    exact_mod_cast this.symm
  have hμ_lo : 3 * ε < (a : ℝ) / (b : ℝ) := hq_eq ▸ hq_lo
  have hμ_hi : (a : ℝ) / (b : ℝ) ≤ lam r := (hq_eq ▸ hq_hi.le).trans (min_le_left _ _)
  let T := singleLazyTower d ℓ (by omega) r a b hb_pos
  let S_alf := halfAlphabetSet d
  let B := prefixParityProg S_alf (r.1 + 1) ℓ
  refine ⟨T, B, singleLazyTower_satisfiesConstraint (by omega) r hab hb_pos hlam0 hμ_hi,
    prefixParityProg_isPermProg S_alf (r.1 + 1) ℓ, ?_⟩
  have huni_eq : uniAccept B 0 {1} = uniAccept (fullParityProg S_alf (r.1 + 1)) 0 {1} :=
    uniAccept_prefixParityProg (by omega) S_alf (r.1 + 1) ℓ r.2
  have hcomp_r : ∀ j : Fin ℓ, j.1 < r.1 →
      ∃ e : Fin (T.deg j) ≃ Seed (Fin d) (extLab ℓ T.deg) j.1,
        ∀ u l, (T.graph j).nbr u l = e l := by
    intro j hj
    dsimp only [T, singleLazyTower]
    simp only [hj, ↓reduceDIte]
    exact ⟨(finCongr _).trans (Fintype.equivFin _).symm, fun _ _ => rfl⟩
  have hlazy_r : ∀ (g : Seed (Fin d) (extLab ℓ T.deg) r.1 → ℝ)
      (z₁ : Seed (Fin d) (extLab ℓ T.deg) r.1),
      walk (T.graph r) g z₁ = walk (lazyCompleteGraph _ a b) g z₁ := by
    intro g z₁
    dsimp only [T, singleLazyTower]
    have h1 : ¬ (r.1 < r.1) := lt_irrefl _
    simp only [h1, ↓reduceDIte]
    exact walk_relabelEdges _ _ g z₁
  have hgen_eq : T.genAccept B 0 {1} =
      (1 - (a : ℝ) / (b : ℝ)) * uniAccept (fullParityProg S_alf (r.1 + 1)) 0 {1} :=
    genAccept_singleLazy_step (by omega) T r hab hb_pos S_alf hcomp_r hlazy_r
  rw [hgen_eq, huni_eq]
  obtain ⟨hδ_lo, _⟩ := uniAccept_halfAlphabet_bounds (m := r.1 + 1) hd (Nat.succ_pos _)
  set δ := uniAccept (fullParityProg S_alf (r.1 + 1)) 0 {1}
  have hdiff : (1 - (a : ℝ) / (b : ℝ)) * δ - δ = -(((a : ℝ) / (b : ℝ)) * δ) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith

/-- **Explicit `[F-HPV24-2]` refutation witness (`d = 2`):**
Under the published convention `[d] = {0, ..., d - 1}`, the printed set `T_bug = {0, ..., ⌊d / 2⌋}`
at `d = 2` equals `Finset.univ` (`{0, 1}`), causing the parity distinguisher `fullParityProg T_bug (r + 1)`
of even length `2 ^ (r + 1)` to output `0` identically on every input (`uniAccept = 0 ∉ (1 / 3, 2 / 3)`). -/
theorem hpv24_erratum_f2_d2_parity_vanishes (r : ℕ) :
    let T_bug : Finset (Fin 2) := Finset.univ.filter fun a : Fin 2 => a.1 ≤ 2 / 2
    T_bug = Finset.univ ∧
      (∀ x : Word (Fin 2) (r + 1), run (fullParityProg T_bug (r + 1)) 0 x = 0) ∧
      uniAccept (fullParityProg T_bug (r + 1)) 0 {1} = 0 := by
  intro T_bug
  have hTu : T_bug = Finset.univ := by
    ext a; fin_cases a <;> simp [T_bug]
  have hrun : ∀ (k : ℕ) (x : Word (Fin 2) (k + 1)) (s : Fin 2),
      run (fullParityProg T_bug (k + 1)) s x = s := by
    intro k
    induction k with
    | zero =>
      intro x s
      obtain ⟨x₁, x₂⟩ := (x : Word (Fin 2) 0 × Word (Fin 2) 0)
      let a₁ : Fin 2 := x₁
      let a₂ : Fin 2 := x₂
      change parityLayer T_bug (parityLayer T_bug s a₁) a₂ = s
      rw [hTu]
      simp [parityLayer, Finset.mem_univ, flipFin2_involutive]
    | succ k ih =>
      intro x s
      obtain ⟨x₁, x₂⟩ := (x : Word (Fin 2) (k + 1) × Word (Fin 2) (k + 1))
      change run (fullParityProg T_bug (k + 1)) (run (fullParityProg T_bug (k + 1)) s x₁) x₂ = s
      rw [ih x₁ s, ih x₂ s]
  refine ⟨hTu, fun x => hrun r x 0, ?_⟩
  unfold uniAccept
  have hzero : (fun x : Word (Fin 2) (r + 1) =>
      if run (fullParityProg T_bug (r + 1)) 0 x ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0) =
      fun _ => 0 := by
    funext x
    rw [hrun r x 0]
    simp
  rw [hzero, avg_const]

/-- **Explicit `[F-HPV24-3]` constant-ratio witness:**
Combining `λ_i ≤ 3 ε` with repaired Proposition 2.6 (`d ≥ 1 / (2 λ²)`) yields degree threshold
`1 / (18 ε²)`, which differs from the printed `2 / ε²` by an exact factor of `36`. -/
theorem hpv24_erratum_f3_threshold_ratio {ε : ℝ} (hε : ε ≠ 0) :
    (1 / (2 * (3 * ε) ^ 2)) = 1 / (18 * ε ^ 2) ∧
      36 * (1 / (18 * ε ^ 2)) = 2 / ε ^ 2 := by
  constructor <;> field_simp [hε] <;> ring

/-- Inductive doubly-exponential seed growth in Case 2 of Theorem 3.1:
if `p₀ ≥ 2` and `p_{k + 1} ≥ p_k * (p_k + 1) / 2` for all `k < m`, then `log₂ p_m ≥ 2 ^ (m - 2) + 1`
for every `2 ≤ m`. -/
theorem dense_prefix_log_growth {p : ℕ → ℕ} {m : ℕ} (hp0 : 2 ≤ p 0)
    (hstep : ∀ k, k < m → ((p k : ℝ) * ((p k : ℝ) + 1)) / 2 ≤ (p (k + 1) : ℝ))
    (hm : 2 ≤ m) :
    (2 : ℝ) ^ (m - 2) + 1 ≤ Real.logb 2 (p m : ℝ) := by
  have hp_pos : ∀ k, k ≤ m → 2 ≤ p k := by
    intro k hk
    induction k with
    | zero => exact hp0
    | succ k ih =>
      have hk' := ih (by omega)
      have hs := hstep k (by omega)
      have hkr : (2 : ℝ) ≤ (p k : ℝ) := by exact_mod_cast hk'
      have h3 : (3 : ℝ) ≤ (p (k + 1) : ℝ) := by nlinarith
      have hnat : 3 ≤ p (k + 1) := by exact_mod_cast h3
      omega
  have hp2 : 6 ≤ p 2 := by
    have h0r : (2 : ℝ) ≤ (p 0 : ℝ) := by exact_mod_cast hp0
    have hs0 := hstep 0 (by omega)
    have h1r : (3 : ℝ) ≤ (p 1 : ℝ) := by nlinarith
    have hs1 := hstep 1 (by omega)
    have h2r : (6 : ℝ) ≤ (p 2 : ℝ) := by nlinarith
    exact_mod_cast h2r
  have hind : ∀ k, 2 ≤ k → k ≤ m → (2 : ℝ) ^ (k - 2) + 1 ≤ Real.logb 2 (p k : ℝ) := by
    intro k hk2 hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
    induction j with
    | zero =>
      simp only [add_zero, Nat.sub_self, pow_zero]
      have h4 : (4 : ℝ) ≤ (p 2 : ℝ) := by exact_mod_cast (by omega : 4 ≤ p 2)
      calc (1 : ℝ) + 1 = Real.logb 2 (2 ^ (2 : ℕ)) := by rw [Real.logb_pow]; norm_num
        _ ≤ Real.logb 2 (p 2 : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    | succ j ih =>
      have hih := ih (by omega) (by omega)
      have hk_pos : (0 : ℝ) < (p (2 + j) : ℝ) := by
        exact_mod_cast (by have := hp_pos (2 + j) (by omega); omega : 0 < p (2 + j))
      have hs := hstep (2 + j) (by omega)
      have hsq : (p (2 + j) : ℝ) ^ 2 / 2 ≤ (p (2 + j + 1) : ℝ) := by nlinarith
      have hlog : 2 * Real.logb 2 (p (2 + j) : ℝ) - 1 ≤ Real.logb 2 (p (2 + j + 1) : ℝ) := by
        calc 2 * Real.logb 2 (p (2 + j) : ℝ) - 1
            = Real.logb 2 ((p (2 + j) : ℝ) ^ 2) - Real.logb 2 2 := by
              rw [Real.logb_pow]; simp
          _ = Real.logb 2 ((p (2 + j) : ℝ) ^ 2 / 2) := by
              rw [Real.logb_div (pow_ne_zero 2 hk_pos.ne') two_ne_zero]
          _ ≤ Real.logb 2 (p (2 + j + 1) : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      simp only [show 2 + (j + 1) - 2 = j + 1 by omega, show 2 + j - 2 = j by omega] at hih ⊢
      rw [pow_succ', show 2 + (j + 1) = 2 + j + 1 by omega]
      linarith
  exact hind m hm le_rfl

/-- **Repaired Theorem 3.1 (`hpv24_theorem3_1`, `[F-HPV24-3]`):**
For every alphabet size `d ≥ 2`, `n = 2 ^ ℓ`, error `0 < ε` with `3 * ε < 1`, and constraint
`lam : Fin ℓ → ℝ` (`∀ i, 0 ≤ lam i`), letting `t = Nat.log 2 ⌊log₂(1 / ε)⌋`, if `t ≤ ℓ` and
`INW(d, lam)` `ε`-fools width-2 permutation branching programs of length `2 ^ ℓ` over `Fin d`,
then `((ℓ - t : ℕ) : ℝ) * log₂(1 / ε) / 8 ≤ sINW d ℓ lam`. -/
theorem hpv24_theorem3_1 {d ℓ : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : 3 * ε < 1)
    {lam : Fin ℓ → ℝ} (hlam0 : ∀ i, 0 ≤ lam i)
    (htℓ : Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) ≤ ℓ)
    (hfools : FoolsPermROBP d ℓ lam 2 ε) :
    ((ℓ - Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) : ℕ) : ℝ) *
        Real.logb 2 (1 / ε) / 8 ≤ sINW d ℓ lam := by
  have hlam_le : ∀ i : Fin ℓ, lam i ≤ 3 * ε := by
    intro i
    by_contra hgt
    push Not at hgt
    obtain ⟨T, B, hT, hB, hfail⟩ := hpv24_lemma3_2 hd hε0 hε1 hlam0 i hgt
    linarith [hfools T hT B hB 0 {1}]
  set t : ℕ := Nat.log 2 (Nat.floor (Real.logb 2 (1 / ε))) with ht_def
  set x : ℝ := Real.logb 2 (1 / ε) with hx_def
  have hx_pos : 0 < x := by
    have h1 : (1 : ℝ) < 1 / ε := by rw [one_lt_div hε0]; linarith
    exact Real.logb_pos (by norm_num) h1
  apply le_sINW_of_forall (by omega) hlam0
  intro T hT
  by_cases hx8 : x < 8
  · -- Regime `1 / 256 < ε < 1 / 3`: `3 * ε < 1` forces `deg i ≥ 2` at every level `i`, so
    -- `T.seedLen ≥ ℓ ≥ (ℓ - t) * x / 8`.
    have hdeg2 : ∀ i : Fin ℓ, (1 : ℝ) ≤ Real.logb 2 (T.deg i : ℝ) := by
      intro i
      haveI : Nonempty (Fin (T.deg i)) := ⟨⟨0, T.deg_pos i⟩⟩
      have hcard : 2 ≤ T.seedCardAt i.1 := hd.trans (T.d0_le_seedCardAt i.2.le)
      have h2 := prop2_6_deg_ge_two_of_lam_lt_one (isSpectral_mono (hT i).2 (hlam_le i)) hcard hε1
      simp only [Fintype.card_fin] at h2
      have h2r : (2 : ℝ) ≤ (T.deg i : ℝ) := by exact_mod_cast h2
      calc (1 : ℝ) = Real.logb 2 2 := by simp
        _ ≤ Real.logb 2 (T.deg i : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2r
    rw [T.seedLen_eq_sum (by omega)]
    have hd0_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
    have hsum : (ℓ : ℝ) ≤ ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) := by
      calc (ℓ : ℝ) = ∑ _i : Fin ℓ, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) := Finset.sum_le_sum fun i _ => hdeg2 i
    have hsub : ((ℓ - t : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.sub_le ℓ t
    nlinarith
  · push Not at hx8
    -- Regime `x = log₂(1 / ε) ≥ 8`: `t ≥ 3`, and `log₂(p_t) ≥ x / 8 + 1`, so every level `i ≥ t`
    -- contributes at least `x / 8` bits of seed.
    have hfl_ge : 8 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx8)
    have ht_ge3 : 3 ≤ t := by
      rw [ht_def]
      calc 3 = Nat.log 2 (2 ^ 3) := (Nat.log_pow (by norm_num) 3).symm
        _ ≤ Nat.log 2 (Nat.floor x) := Nat.log_mono_right hfl_ge
    have hx_lt_pow : x < (2 : ℝ) ^ (t + 1) := by
      have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : Nat.floor x < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h3 : (Nat.floor x : ℝ) + 1 ≤ ((2 ^ (t + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h2
      push_cast at h3
      linarith
    have hpt_ge : x / 8 + 1 ≤ Real.logb 2 (T.seedCardAt t : ℝ) := by
      by_cases hcase1 : ∃ i : Fin ℓ, i.1 < t ∧ 1 / (18 * ε ^ 2) ≤ (T.deg i : ℝ)
      · obtain ⟨i, hit, hdi⟩ := hcase1
        have h18 : (18 : ℝ) < 2 ^ (5 : ℕ) := by norm_num
        have hlog18 : Real.logb 2 18 ≤ 5 := by
          calc Real.logb 2 18 ≤ Real.logb 2 (2 ^ (5 : ℕ)) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) h18.le
            _ = 5 := by rw [Real.logb_pow]; simp
        have hlog_thr : 2 * x - 5 ≤ Real.logb 2 (1 / (18 * ε ^ 2)) := by
          have heq : 1 / (18 * ε ^ 2) = (1 / ε) ^ 2 / 18 := by field_simp [hε0.ne']
          rw [heq, Real.logb_div (pow_ne_zero 2 (by positivity)) (by norm_num), Real.logb_pow]
          push_cast
          linarith
        have hdi_le_pt : (T.deg i : ℝ) ≤ (T.seedCardAt t : ℝ) := by
          have h1 : T.deg i ≤ T.seedCardAt (i.1 + 1) := by
            rw [T.seedCardAt_succ i]
            exact Nat.le_mul_of_pos_left _ (by have := T.d0_le_seedCardAt i.2.le; omega)
          have h2 : T.seedCardAt (i.1 + 1) ≤ T.seedCardAt t :=
            T.seedCardAt_mono (by omega) htℓ
          exact_mod_cast h1.trans h2
        have hlog_di : Real.logb 2 (1 / (18 * ε ^ 2)) ≤ Real.logb 2 (T.seedCardAt t : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (hdi.trans hdi_le_pt)
        linarith
      · push Not at hcase1
        have hstep : ∀ k, k < t →
            ((T.seedCardAt k : ℝ) * ((T.seedCardAt k : ℝ) + 1)) / 2 ≤
              (T.seedCardAt (k + 1) : ℝ) := by
          intro k hkt
          have hkℓ : k < ℓ := lt_of_lt_of_le hkt htℓ
          haveI : Nonempty (Fin (T.deg ⟨k, hkℓ⟩)) := ⟨⟨0, T.deg_pos ⟨k, hkℓ⟩⟩⟩
          have hcard : 2 ≤ T.seedCardAt k := hd.trans (T.d0_le_seedCardAt hkℓ.le)
          have hbd := prop2_6_deg_lower_bound (isSpectral_mono (hT ⟨k, hkℓ⟩).2 (hlam_le ⟨k, hkℓ⟩))
            hcard (by positivity)
          simp only [Fintype.card_fin] at hbd
          change min (1 / (2 * (3 * ε) ^ 2)) (((T.seedCardAt k : ℝ) + 1) / 2) ≤
            (T.deg ⟨k, hkℓ⟩ : ℝ) at hbd
          have hthr_eq : 1 / (2 * (3 * ε) ^ 2) = 1 / (18 * ε ^ 2) :=
            (hpv24_erratum_f3_threshold_ratio hε0.ne').1
          rw [hthr_eq] at hbd
          have hlt := hcase1 ⟨k, hkℓ⟩ hkt
          have hdeg_ge : ((T.seedCardAt k : ℝ) + 1) / 2 ≤ (T.deg ⟨k, hkℓ⟩ : ℝ) := by
            rcases min_cases (1 / (18 * ε ^ 2)) (((T.seedCardAt k : ℝ) + 1) / 2) with
              ⟨heq, _⟩ | ⟨heq, _⟩
            · exfalso; rw [heq] at hbd; linarith
            · rwa [heq] at hbd
          rw [T.seedCardAt_succ ⟨k, hkℓ⟩]
          push_cast
          have hp0 : (0 : ℝ) ≤ (T.seedCardAt k : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hgrow := dense_prefix_log_growth (p := T.seedCardAt) (by simpa [T.seedCardAt_zero])
          hstep (by omega)
        have hpow_rel : (2 : ℝ) ^ (t + 1) = 8 * (2 : ℝ) ^ (t - 2) := by
          have : t + 1 = (t - 2) + 3 := by omega
          rw [this, pow_add]; ring
        linarith
    -- Every tail level `i ≥ t` has `log₂(deg i) ≥ x / 8`.
    have htail : ∀ i : Fin ℓ, t ≤ i.1 → x / 8 ≤ Real.logb 2 (T.deg i : ℝ) := by
      intro i hit
      haveI : Nonempty (Fin (T.deg i)) := ⟨⟨0, T.deg_pos i⟩⟩
      have hcard : 2 ≤ T.seedCardAt i.1 := hd.trans (T.d0_le_seedCardAt i.2.le)
      have hbd := prop2_6_deg_lower_bound (isSpectral_mono (hT i).2 (hlam_le i)) hcard (by positivity)
      simp only [Fintype.card_fin] at hbd
      change min (1 / (2 * (3 * ε) ^ 2)) (((T.seedCardAt i.1 : ℝ) + 1) / 2) ≤ (T.deg i : ℝ) at hbd
      have hthr_eq : 1 / (2 * (3 * ε) ^ 2) = 1 / (18 * ε ^ 2) :=
        (hpv24_erratum_f3_threshold_ratio hε0.ne').1
      rw [hthr_eq] at hbd
      rcases min_cases (1 / (18 * ε ^ 2)) (((T.seedCardAt i.1 : ℝ) + 1) / 2) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at hbd
        have h18 : (18 : ℝ) < 2 ^ (5 : ℕ) := by norm_num
        have hlog18 : Real.logb 2 18 ≤ 5 := by
          calc Real.logb 2 18 ≤ Real.logb 2 (2 ^ (5 : ℕ)) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) h18.le
            _ = 5 := by rw [Real.logb_pow]; simp
        have hlog_thr : 2 * x - 5 ≤ Real.logb 2 (1 / (18 * ε ^ 2)) := by
          have heq' : 1 / (18 * ε ^ 2) = (1 / ε) ^ 2 / 18 := by field_simp [hε0.ne']
          rw [heq', Real.logb_div (pow_ne_zero 2 (by positivity)) (by norm_num), Real.logb_pow]
          push_cast; linarith
        have hlog_di : Real.logb 2 (1 / (18 * ε ^ 2)) ≤ Real.logb 2 (T.deg i : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hbd
        linarith
      · rw [heq] at hbd
        have hpt_le_pi : (T.seedCardAt t : ℝ) ≤ (T.seedCardAt i.1 : ℝ) := by
          exact_mod_cast T.seedCardAt_mono hit i.2.le
        have hhalf : (T.seedCardAt t : ℝ) / 2 ≤ (T.deg i : ℝ) := by linarith
        have hpt_pos : (0 : ℝ) < (T.seedCardAt t : ℝ) := by
          exact_mod_cast (by have := T.d0_le_seedCardAt htℓ; omega : 0 < T.seedCardAt t)
        have hlog_half : Real.logb 2 (T.seedCardAt t : ℝ) - 1 ≤ Real.logb 2 (T.deg i : ℝ) := by
          calc Real.logb 2 (T.seedCardAt t : ℝ) - 1
              = Real.logb 2 ((T.seedCardAt t : ℝ) / 2) := by
                rw [Real.logb_div hpt_pos.ne' two_ne_zero]; simp
            _ ≤ Real.logb 2 (T.deg i : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) hhalf
        linarith
    rw [T.seedLen_eq_sum (by omega)]
    have hd0_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
    have hdeg_nn : ∀ i : Fin ℓ, 0 ≤ Real.logb 2 (T.deg i : ℝ) := fun i =>
      Real.logb_nonneg (by norm_num) (by exact_mod_cast T.deg_pos i)
    let tailSet : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ => t ≤ i.1
    have htail_card : tailSet.card = ℓ - t := by
      have hlt_card : (Finset.univ.filter fun i : Fin ℓ => i.1 < t).card = t := by
        have hbij : (Finset.univ.filter fun i : Fin ℓ => i.1 < t) =
            (Finset.range t).attach.image
              fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) htℓ⟩ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
          constructor
          · intro hc; exact ⟨c.1, hc, rfl⟩
          · rintro ⟨y, hy, hyc⟩; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h))]
        simp
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin ℓ))) (p := fun i : Fin ℓ => i.1 < t)
      have hneg : Finset.univ.filter (fun i : Fin ℓ => ¬ i.1 < t) = tailSet := by
        ext i; simp [tailSet, not_lt]
      rw [hlt_card, hneg, Finset.card_univ, Fintype.card_fin] at htot
      omega
    calc ((ℓ - t : ℕ) : ℝ) * x / 8
        = (tailSet.card : ℝ) * (x / 8) := by rw [htail_card]; ring
      _ = ∑ _i ∈ tailSet, (x / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ tailSet, Real.logb 2 (T.deg i : ℝ) :=
          Finset.sum_le_sum fun i hi => htail i (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hdeg_nn i
      _ ≤ Real.logb 2 (d : ℝ) + ∑ i : Fin ℓ, Real.logb 2 (T.deg i : ℝ) := by linarith

end ConvexCombinationsAndErrorLB

end PNP.HPV24SpectralINWLowerBoundCore
