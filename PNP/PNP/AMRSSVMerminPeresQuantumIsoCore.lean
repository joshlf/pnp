/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KRSZNPAHierarchyQuantumIsoCore

/-!
# Explicit `24`-Vertex AMRSSV `K_{3,3}` / Mermin–Peres Quantum Isomorphism Separation

This module completes the KRSZ '26 / AMRSSV '19 mechanization started in
`PNP.KRSZNPAHierarchyQuantumIsoCore` by constructing the explicit `24`-vertex CFI-over-`K_{3,3}`
graph pair `(amrssvG0, amrssvG1)` (Atserias–Mančinska–Roberson–Šámal–Severini–Varvitsiotis,
*J. Combin. Theory Ser. B* 2019, `doi:10.1016/j.jctb.2018.11.002`) and proving its complete
hierarchy separation profile:

1. **`K_{3,3}` Treewidth `≤ 3` & Level-2 Lasserre Preservation (`Section 1`):**
   - Defines `k33SimpleGraph : SimpleGraphSpec 6` and proves
     `k33SimpleGraph_treewidth_le_three : HasSimpleTreeWidth k33SimpleGraph 3` via an explicit
     3-bag `BagTree`.
   - Proves `lasserre2_preserves_k33_hom`: every `LasserreLevelSolution G H 2` preserves
     `homCount k33SimpleGraph G = homCount k33SimpleGraph H` via symmetric 3-way PSD nullspace
     intertwining on `(Fin 2 → Fin n)` blocks.

2. **Explicit `24`-Vertex `(amrssvG0, amrssvG1)` & Exact `K_{3,3}` Homomorphism Counts (`Section 2`):**
   - Defines `amrssvG0` (even parity on all 6 `K_{3,3}` fibers) and `amrssvG1` (odd parity charge
     `k33Charge` on fiber `5`).
   - Proves vertex-transitivity of both `amrssvG0` and `amrssvG1` using 4 explicit `decide`-verified
     automorphism generators and evaluates the common-neighbor cube sum at vertex `0` by `decide`,
     establishing `amrssv_k33_hom_counts`:
     `homCount k33SimpleGraph amrssvG0 = 119448` and
     `homCount k33SimpleGraph amrssvG1 = 120600` (`24 * 4977 ≠ 24 * 5025`).

3. **Explicit `M_4(ℤ)` Magic Unitary from `merminPeresMat` → `QuantumIso` & All `NPA_k` (`Section 3`):**
   - Lifts the 9 integer `{0, ±1}` Mermin–Peres observables `merminPeresMat`
     (`PNP.ArkhipovMerminPeresNonPlanarLB`) to an explicit `4 × 4` magic unitary
     `amrssvFiniteDimQuantumIso : FiniteDimQuantumIso 4 amrssvG0 amrssvG1`, yielding
     `amrssv_quantum_iso : QuantumIso amrssvG0 amrssvG1` and
     `amrssv_all_npa : ∀ k, Nonempty (NPALevelSolution amrssvG0 amrssvG1 k)`.

4. **`3-OWL` / `SA_3` Indistinguishability & Full Hierarchy Separation (`Section 4`):**
   - Constructs an explicit single-edge-flip `3`-pebble bijective strategy
     (`amrssv_3owl_sa3_indistinguishable`), while proving `IsEmpty (SALevelSolution amrssvG0
     amrssvG1 4)`, `IsEmpty (LasserreLevelSolution amrssvG0 amrssvG1 2)`, and
     `IsEmpty (GraphIso amrssvG0 amrssvG1)` (`amrssv_hierarchy_separation_capstone`).

## Prior Art & References

- Albert Atserias, Laura Mančinska, David E. Roberson, Robert Šámal, Simone Severini, and
  Antonios Varvitsiotis (2019), *Quantum and non-signalling graph isomorphisms*,
  *J. Combin. Theory Ser. B* 136:289–328 (`doi:10.1016/j.jctb.2018.11.002`).
- Prem Nigam Kar, David E. Roberson, Tim Seppelt, and Peter Zeman (2026), *NPA Hierarchy for
  Quantum Isomorphism and Homomorphism Indistinguishability*, *Quantum* 10:1989
  (`doi:10.22331/q-2026-01-28-1989`).
- David E. Roberson and Tim Seppelt (2024), *Lasserre Hierarchy for Graph Isomorphism and
  Homomorphism Indistinguishability*, *TheoretiCS* 3:20 (`doi:10.46298/theoretics.24.20`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MagicSquare.lean`, `FiniteVariable/{CFI,WeisfeilerLeman}.lean`, `TwoProverGame/*`).
-/

namespace PNP.KRSZNPAHierarchyQuantumIsoCore

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.QuantumPermGroupPlanarIntertwinerCore
open PNP.RobersonSeppeltLasserreTreewidthCore
open PNP.LocalCommNCFormulaIPSCore
open PNP.ArkhipovMerminPeresNonPlanarLB

/-! ## Section 1: `K_{3,3}` Simple Graph, Treewidth `≤ 3`, & Level-2 Lasserre Preservation -/

/-- The complete bipartite graph `K_{3,3}` on `6` vertices (`{0, 1, 2}` vs `{3, 4, 5}`). -/
def k33SimpleGraph : SimpleGraphSpec 6 where
  adj u v := decide ((u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3))
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Explicit width-`3` tree decomposition of `K_{3,3}` using three 4-vertex bags
`{0, 1, 2, 3}`, `{0, 1, 2, 4}`, and `{0, 1, 2, 5}` joined at `{0, 1, 2, 3}`. -/
def k33TreeDecomp : SimpleTreeDecomp k33SimpleGraph 3 where
  tree := .join ({0, 1, 2, 3} : Finset (Fin 6)) (.leaf {0, 1, 2, 4}) (.leaf {0, 1, 2, 5})
  width_le := by decide
  running_inter := by
    refine ⟨trivial, trivial, ?_, ?_, ?_⟩ <;> decide
  cover_vert := by
    intro v; fin_cases v <;> decide
  cover_edge := by
    intro u v h
    fin_cases u <;> fin_cases v <;>
      first | exact absurd h (by decide) | simp [BagTree.CoversEdge]

/-- `K_{3,3}` has treewidth at most `3`. -/
theorem k33SimpleGraph_treewidth_le_three : HasSimpleTreeWidth k33SimpleGraph 3 :=
  ⟨k33TreeDecomp⟩

/-- Pair-of-pairs index `{(a 0, b 0), (a 1, b 1)} : LasserreIndex n 2`. -/
private def tuplePair2 {n : Nat} (a b : Fin 2 → Fin n) : LasserreIndex n 2 :=
  ⟨{(a 0, b 0), (a 1, b 1)}, by
    calc ({(a 0, b 0), (a 1, b 1)} : Finset (Fin n × Fin n)).card
        ≤ ({(a 1, b 1)} : Finset (Fin n × Fin n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp⟩

/-- Marginalizing `tuplePair2 a b` over all `b : Fin 2 → Fin n` collapses to `∅`. -/
private theorem lasserre2_sum_right {n : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H 2) (a : Fin 2 → Fin n) (J : LasserreIndex n 2) :
    (∑ b : Fin 2 → Fin n, L.M (tuplePair2 a b) J) = L.M ⟨∅, Nat.zero_le 2⟩ J := by
  let eqv : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun b := (b 0, b 1)
      invFun p i := if i.val = 0 then p.1 else p.2
      left_inv b := funext fun i => by fin_cases i <;> rfl
      right_inv p := Prod.ext rfl rfl }
  rw [Fintype.sum_equiv eqv _
    (fun p : Fin n × Fin n => L.M (tuplePair2 a (eqv.symm p)) J)
    (fun b => by rw [eqv.symm_apply_apply]), Fintype.sum_prod_type]
  have hstep : ∀ y0 : Fin n,
      (∑ y1 : Fin n, L.M (tuplePair2 a (eqv.symm (y0, y1))) J) =
      L.M ⟨{(a 0, y0)}, by simp⟩ J := fun y0 => by
    have hm := L.row_marginal ⟨{(a 0, y0)}, by simp⟩ J (by simp) (a 1)
    refine (Finset.sum_congr rfl fun y1 _ => ?_).trans hm
    congr 1; apply Subtype.ext; ext x
    simp [tuplePair2, eqv, or_comm]
  simp_rw [hstep]
  have hm0 := L.row_marginal ⟨∅, Nat.zero_le 2⟩ J (by simp) (a 0)
  refine (Finset.sum_congr rfl fun y0 _ => ?_).trans hm0
  congr 1

/-- Marginalizing `tuplePair2 a b` over all `a : Fin 2 → Fin n` collapses to `∅`. -/
private theorem lasserre2_sum_left {n : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H 2) (b : Fin 2 → Fin n) (J : LasserreIndex n 2) :
    (∑ a : Fin 2 → Fin n, L.M (tuplePair2 a b) J) = L.M ⟨∅, Nat.zero_le 2⟩ J := by
  let eqv : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
    { toFun a := (a 0, a 1)
      invFun p i := if i.val = 0 then p.1 else p.2
      left_inv a := funext fun i => by fin_cases i <;> rfl
      right_inv p := Prod.ext rfl rfl }
  rw [Fintype.sum_equiv eqv _
    (fun p : Fin n × Fin n => L.M (tuplePair2 (eqv.symm p) b) J)
    (fun a => by rw [eqv.symm_apply_apply]), Fintype.sum_prod_type]
  have hstep : ∀ x0 : Fin n,
      (∑ x1 : Fin n, L.M (tuplePair2 (eqv.symm (x0, x1)) b) J) =
      L.M ⟨{(x0, b 0)}, by simp⟩ J := fun x0 => by
    have hm := L.col_marginal ⟨{(x0, b 0)}, by simp⟩ J (by simp) (b 1)
    refine (Finset.sum_congr rfl fun x1 _ => ?_).trans hm
    congr 1; apply Subtype.ext; ext x
    simp [tuplePair2, eqv, or_comm]
  simp_rw [hstep]
  have hm0 := L.col_marginal ⟨∅, Nat.zero_le 2⟩ J (by simp) (b 0)
  refine (Finset.sum_congr rfl fun x0 _ => ?_).trans hm0
  congr 1

/- Symmetric indicator `k33PairInd G a b ∈ {0, 1}` testing whether `(a 0, b 0)` and `(a 1, b 1)`
form a `K_{2,2}` subgraph in `G`. Three cyclic factors yield exactly `K_{3,3}`. -/
private noncomputable def k33PairInd {n : Nat} (G : SimpleGraphSpec n)
    (a b : Fin 2 → Fin n) : ℝ :=
  if G.adj (a 0) (a 1) = true ∧ G.adj (b 0) (b 1) = true ∧
     G.adj (a 0) (b 1) = true ∧ G.adj (a 1) (b 0) = true then 1 else 0

private theorem k33PairInd_symm {n : Nat} (G : SimpleGraphSpec n) (a b : Fin 2 → Fin n) :
    k33PairInd G a b = k33PairInd G b a := by
  dsimp only [k33PairInd]
  refine if_congr ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, ?_, ?_⟩,
      fun ⟨h2, h1, h3, h4⟩ => ⟨h1, h2, ?_, ?_⟩⟩ rfl rfl
  · rw [G.symm]; exact h4
  · rw [G.symm]; exact h3
  · rw [G.symm]; exact h4
  · rw [G.symm]; exact h3

private theorem k33PairInd_mul_self {n : Nat} (G : SimpleGraphSpec n) (a b : Fin 2 → Fin n) :
    k33PairInd G a b * k33PairInd G a b = k33PairInd G a b := by
  dsimp only [k33PairInd]; split_ifs <;> ring

private theorem k33PairInd_eq_of_partialIso {n : Nat} {G H : SimpleGraphSpec n}
    {a₁ a₂ b₁ b₂ : Fin 2 → Fin n}
    (hp : IsFinsetPartialIso G H ((tuplePair2 a₁ b₁).1 ∪ (tuplePair2 a₂ b₂).1)) :
    k33PairInd G a₁ a₂ = k33PairInd H b₁ b₂ := by
  have h10 : (a₁ 0, b₁ 0) ∈ (tuplePair2 a₁ b₁).1 ∪ (tuplePair2 a₂ b₂).1 := by
    simp [tuplePair2]
  have h11 : (a₁ 1, b₁ 1) ∈ (tuplePair2 a₁ b₁).1 ∪ (tuplePair2 a₂ b₂).1 := by
    simp [tuplePair2]
  have h20 : (a₂ 0, b₂ 0) ∈ (tuplePair2 a₁ b₁).1 ∪ (tuplePair2 a₂ b₂).1 := by
    simp [tuplePair2]
  have h21 : (a₂ 1, b₂ 1) ∈ (tuplePair2 a₁ b₁).1 ∪ (tuplePair2 a₂ b₂).1 := by
    simp [tuplePair2]
  dsimp only [k33PairInd]
  rw [(hp _ h10 _ h11).2, (hp _ h20 _ h21).2, (hp _ h10 _ h21).2, (hp _ h11 _ h20).2]

private theorem sum_k33PairInd_cube_eq_homCount {n : Nat} (G : SimpleGraphSpec n) :
    (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
      k33PairInd G a b * k33PairInd G b c * k33PairInd G c a) =
    (homCount k33SimpleGraph G : ℝ) := by
  classical
  rw [homCount_eq_sum]
  push_cast
  let eqv : (Fin 6 → Fin n) ≃ (Fin 2 → Fin n) × (Fin 2 → Fin n) × (Fin 2 → Fin n) :=
    { toFun φ :=
        (fun i => if i.val = 0 then φ 0 else φ 3,
         fun i => if i.val = 0 then φ 1 else φ 4,
         fun i => if i.val = 0 then φ 2 else φ 5)
      invFun t x := match x.val with
        | 0 => t.1 0 | 1 => t.2.1 0 | 2 => t.2.2 0
        | 3 => t.1 1 | 4 => t.2.1 1 | _ => t.2.2 1
      left_inv φ := funext fun x => by fin_cases x <;> rfl
      right_inv t := Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  symm
  refine (Fintype.sum_equiv eqv _
    (fun t => k33PairInd G t.1 t.2.1 * k33PairInd G t.2.1 t.2.2 * k33PairInd G t.2.2 t.1)
    fun φ => ?_).trans ?_
  · dsimp only [eqv, Equiv.coe_fn_mk, k33PairInd]
    have hiff : (isGraphHom k33SimpleGraph G φ = true) ↔
        (G.adj (φ 0) (φ 3) = true ∧ G.adj (φ 1) (φ 4) = true ∧
          G.adj (φ 0) (φ 4) = true ∧ G.adj (φ 3) (φ 1) = true) ∧
        (G.adj (φ 1) (φ 4) = true ∧ G.adj (φ 2) (φ 5) = true ∧
          G.adj (φ 1) (φ 5) = true ∧ G.adj (φ 4) (φ 2) = true) ∧
        (G.adj (φ 2) (φ 5) = true ∧ G.adj (φ 0) (φ 3) = true ∧
          G.adj (φ 2) (φ 3) = true ∧ G.adj (φ 5) (φ 0) = true) := by
      rw [isGraphHom_iff]
      constructor
      · intro h
        exact ⟨⟨h 0 3 rfl, h 1 4 rfl, h 0 4 rfl, h 3 1 rfl⟩,
          ⟨h 1 4 rfl, h 2 5 rfl, h 1 5 rfl, h 4 2 rfl⟩,
          ⟨h 2 5 rfl, h 0 3 rfl, h 2 3 rfl, h 5 0 rfl⟩⟩
      · rintro ⟨⟨h03, h14, h04, h31⟩, ⟨_, h25, h15, h42⟩, ⟨_, _, h23, h50⟩⟩ u v huv
        have h13 : G.adj (φ 1) (φ 3) = true := by rw [G.symm]; exact h31
        have h24 : G.adj (φ 2) (φ 4) = true := by rw [G.symm]; exact h42
        have h05 : G.adj (φ 0) (φ 5) = true := by rw [G.symm]; exact h50
        have h30 : G.adj (φ 3) (φ 0) = true := by rw [G.symm]; exact h03
        have h41 : G.adj (φ 4) (φ 1) = true := by rw [G.symm]; exact h14
        have h40 : G.adj (φ 4) (φ 0) = true := by rw [G.symm]; exact h04
        have h52 : G.adj (φ 5) (φ 2) = true := by rw [G.symm]; exact h25
        have h51 : G.adj (φ 5) (φ 1) = true := by rw [G.symm]; exact h15
        have h32 : G.adj (φ 3) (φ 2) = true := by rw [G.symm]; exact h23
        fin_cases u <;> fin_cases v <;>
          first | exact absurd huv (by decide) | assumption
    change (if isGraphHom k33SimpleGraph G φ = true then (1 : ℝ) else 0) =
      (if G.adj (φ 0) (φ 3) = true ∧ G.adj (φ 1) (φ 4) = true ∧
          G.adj (φ 0) (φ 4) = true ∧ G.adj (φ 3) (φ 1) = true then (1 : ℝ) else 0) *
      (if G.adj (φ 1) (φ 4) = true ∧ G.adj (φ 2) (φ 5) = true ∧
          G.adj (φ 1) (φ 5) = true ∧ G.adj (φ 4) (φ 2) = true then (1 : ℝ) else 0) *
      (if G.adj (φ 2) (φ 5) = true ∧ G.adj (φ 0) (φ 3) = true ∧
          G.adj (φ 2) (φ 3) = true ∧ G.adj (φ 5) (φ 0) = true then (1 : ℝ) else 0)
    split_ifs with hL h1 h2 h3 <;> simp_all
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- **Level-2 Lasserre preserves `K_{3,3}` homomorphism counts (`lasserre2_preserves_k33_hom`):**
whenever `LasserreLevelSolution G H 2` exists, `homCount k33SimpleGraph G =
homCount k33SimpleGraph H`. -/
theorem lasserre2_preserves_k33_hom {n : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H 2) :
    homCount k33SimpleGraph G = homCount k33SimpleGraph H := by
  classical
  have hinter : ∀ (a b c d : Fin 2 → Fin n),
      (∑ a' : Fin 2 → Fin n, k33PairInd G a a' * L.M (tuplePair2 c d) (tuplePair2 a' b)) =
      ∑ b' : Fin 2 → Fin n, k33PairInd H b' b * L.M (tuplePair2 c d) (tuplePair2 a b') := by
    intro a b c d
    let vG : LasserreIndex n 2 → ℝ := fun I =>
      ∑ a' : Fin 2 → Fin n, k33PairInd G a a' * (if I = tuplePair2 a' b then (1 : ℝ) else 0)
    let vH : LasserreIndex n 2 → ℝ := fun I =>
      ∑ b' : Fin 2 → Fin n, k33PairInd H b' b * (if I = tuplePair2 a b' then (1 : ℝ) else 0)
    have hmulG : ∀ I, (L.M *ᵥ vG) I =
        ∑ a' : Fin 2 → Fin n, k33PairInd G a a' * L.M I (tuplePair2 a' b) := fun I => by
      dsimp only [Matrix.mulVec, dotProduct, vG]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single (tuplePair2 a' b)]
      · simp [mul_comm]
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hmulH : ∀ I, (L.M *ᵥ vH) I =
        ∑ b' : Fin 2 → Fin n, k33PairInd H b' b * L.M I (tuplePair2 a b') := fun I => by
      dsimp only [Matrix.mulVec, dotProduct, vH]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single (tuplePair2 a b')]
      · simp [mul_comm]
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hdotG : ∀ w : LasserreIndex n 2 → ℝ, vG ⬝ᵥ w =
        ∑ a' : Fin 2 → Fin n, k33PairInd G a a' * w (tuplePair2 a' b) := fun w => by
      dsimp only [dotProduct, vG]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single (tuplePair2 a' b)]
      · simp
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hdotH : ∀ w : LasserreIndex n 2 → ℝ, vH ⬝ᵥ w =
        ∑ b' : Fin 2 → Fin n, k33PairInd H b' b * w (tuplePair2 a b') := fun w => by
      dsimp only [dotProduct, vH]
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single (tuplePair2 a b')]
      · simp
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hGG : vG ⬝ᵥ (L.M *ᵥ vG) =
        ∑ a' : Fin 2 → Fin n, k33PairInd G a a' * L.M (tuplePair2 a' b) ⟨∅, Nat.zero_le 2⟩ := by
      rw [hdotG]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [hmulG, Finset.mul_sum, Finset.sum_eq_single a₁]
      · rw [← mul_assoc, k33PairInd_mul_self]
        congr 1; exact L.union_consistent _ _ _ _ (by simp)
      · intro a₂ _ hne
        have hzero : L.M (tuplePair2 a₁ b) (tuplePair2 a₂ b) = 0 := by
          apply L.partial_iso_support; intro hp; apply hne; funext i
          fin_cases i
          · exact ((hp (a₁ 0, b 0) (by simp [tuplePair2]) (a₂ 0, b 0)
              (by simp [tuplePair2])).1.mpr rfl).symm
          · exact ((hp (a₁ 1, b 1) (by simp [tuplePair2]) (a₂ 1, b 1)
              (by simp [tuplePair2])).1.mpr rfl).symm
        rw [hzero, mul_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hHH : vH ⬝ᵥ (L.M *ᵥ vH) =
        ∑ b' : Fin 2 → Fin n, k33PairInd H b' b * L.M (tuplePair2 a b') ⟨∅, Nat.zero_le 2⟩ := by
      rw [hdotH]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [hmulH, Finset.mul_sum, Finset.sum_eq_single b₁]
      · rw [← mul_assoc, k33PairInd_mul_self]
        congr 1; exact L.union_consistent _ _ _ _ (by simp)
      · intro b₂ _ hne
        have hzero : L.M (tuplePair2 a b₁) (tuplePair2 a b₂) = 0 := by
          apply L.partial_iso_support; intro hp; apply hne; funext i
          fin_cases i
          · exact ((hp (a 0, b₁ 0) (by simp [tuplePair2]) (a 0, b₂ 0)
              (by simp [tuplePair2])).1.mp rfl).symm
          · exact ((hp (a 1, b₁ 1) (by simp [tuplePair2]) (a 1, b₂ 1)
              (by simp [tuplePair2])).1.mp rfl).symm
        rw [hzero, mul_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hGH_eq_GG : vG ⬝ᵥ (L.M *ᵥ vH) = vG ⬝ᵥ (L.M *ᵥ vG) := by
      rw [hdotG, hGG]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [hmulH, Finset.mul_sum]
      have hrep : ∀ b' : Fin 2 → Fin n,
          k33PairInd G a a' * (k33PairInd H b' b * L.M (tuplePair2 a' b) (tuplePair2 a b')) =
          k33PairInd G a a' * L.M (tuplePair2 a' b) (tuplePair2 a b') := fun b' => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePair2 a' b).1 ∪ (tuplePair2 a b').1)
        · have heq := k33PairInd_eq_of_partialIso hp
          rw [k33PairInd_symm G a' a, k33PairInd_symm H b b'] at heq
          rw [← heq, ← mul_assoc, k33PairInd_mul_self]
        · rw [L.partial_iso_support _ _ hp, mul_zero, mul_zero]
      simp_rw [hrep]; rw [← Finset.mul_sum]; congr 1
      calc (∑ b' : Fin 2 → Fin n, L.M (tuplePair2 a' b) (tuplePair2 a b'))
          = ∑ b' : Fin 2 → Fin n, L.M (tuplePair2 a b') (tuplePair2 a' b) :=
            Finset.sum_congr rfl fun b' _ => L.symm _ _
        _ = L.M ⟨∅, Nat.zero_le 2⟩ (tuplePair2 a' b) := lasserre2_sum_right L a _
        _ = L.M (tuplePair2 a' b) ⟨∅, Nat.zero_le 2⟩ := L.symm _ _
    have hGH_eq_HH : vG ⬝ᵥ (L.M *ᵥ vH) = vH ⬝ᵥ (L.M *ᵥ vH) := by
      rw [hdotG, hHH]
      simp_rw [hmulH, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hrep : ∀ a' : Fin 2 → Fin n,
          k33PairInd G a a' * (k33PairInd H b' b * L.M (tuplePair2 a' b) (tuplePair2 a b')) =
          k33PairInd H b' b * L.M (tuplePair2 a' b) (tuplePair2 a b') := fun a' => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePair2 a' b).1 ∪ (tuplePair2 a b').1)
        · have heq := k33PairInd_eq_of_partialIso hp
          rw [k33PairInd_symm G a' a, k33PairInd_symm H b b'] at heq
          rw [heq, ← mul_assoc, k33PairInd_mul_self]
        · rw [L.partial_iso_support _ _ hp, mul_zero, mul_zero]
      simp_rw [hrep]; rw [← Finset.mul_sum]; congr 1
      calc (∑ a' : Fin 2 → Fin n, L.M (tuplePair2 a' b) (tuplePair2 a b'))
          = L.M ⟨∅, Nat.zero_le 2⟩ (tuplePair2 a b') := lasserre2_sum_left L b _
        _ = L.M (tuplePair2 a b') ⟨∅, Nat.zero_le 2⟩ := L.symm _ _
    have hHG : vH ⬝ᵥ (L.M *ᵥ vG) = vG ⬝ᵥ (L.M *ᵥ vH) := by
      have hsym : L.Mᵀ = L.M := by ext I J; exact L.symm J I
      calc vH ⬝ᵥ (L.M *ᵥ vG) = (L.Mᵀ *ᵥ vH) ⬝ᵥ vG := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = vG ⬝ᵥ (L.M *ᵥ vH) := by rw [hsym, dotProduct_comm]
    have hquad0 : (vG - vH) ⬝ᵥ (L.M *ᵥ (vG - vH)) = 0 := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hHG]
      linarith [hGH_eq_GG, hGH_eq_HH]
    have hnull := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero L.psd hquad0
    have hI := congrFun hnull (tuplePair2 c d)
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, hmulG, hmulH] at hI
    exact hI
  -- Step 2: Cycle `k33PairInd G` across the 3 blocks into `k33PairInd H` via `hinter`.
  have hreal : (homCount k33SimpleGraph G : ℝ) = (homCount k33SimpleGraph H : ℝ) := by
    rw [← sum_k33PairInd_cube_eq_homCount G, ← sum_k33PairInd_cube_eq_homCount H]
    have h1 : (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
          k33PairInd G a b * k33PairInd G b c * k33PairInd G c a) =
        ∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
          ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd G c a *
              L.M (tuplePair2 a d) (tuplePair2 c e) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      have hmarg : (∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
          L.M (tuplePair2 a d) (tuplePair2 c e)) = 1 := by
        have hin : ∀ d : Fin 2 → Fin n,
            (∑ e : Fin 2 → Fin n, L.M (tuplePair2 a d) (tuplePair2 c e)) =
            L.M (tuplePair2 a d) ⟨∅, Nat.zero_le 2⟩ := fun d => by
          calc (∑ e : Fin 2 → Fin n, L.M (tuplePair2 a d) (tuplePair2 c e))
              = ∑ e : Fin 2 → Fin n, L.M (tuplePair2 c e) (tuplePair2 a d) :=
                Finset.sum_congr rfl fun e _ => L.symm _ _
            _ = L.M ⟨∅, Nat.zero_le 2⟩ (tuplePair2 a d) := lasserre2_sum_right L c _
            _ = L.M (tuplePair2 a d) ⟨∅, Nat.zero_le 2⟩ := L.symm _ _
        simp_rw [hin]
        rw [lasserre2_sum_right L a _, L.norm_empty]
      simp_rw [← Finset.mul_sum]; rw [hmarg, mul_one]
    have h2 : (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
          ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd G c a *
              L.M (tuplePair2 a d) (tuplePair2 c e)) =
        ∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
          ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 c e) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun e _ => ?_
      by_cases hp : IsFinsetPartialIso G H ((tuplePair2 a d).1 ∪ (tuplePair2 c e).1)
      · have heq := k33PairInd_eq_of_partialIso hp
        rw [k33PairInd_symm G c a, heq]
      · rw [L.partial_iso_support _ _ hp, mul_zero, mul_zero]
    have h3 : (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
          ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 c e)) =
        ∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n,
          ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n, ∑ f : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd H f e * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 b f) := by
      have hinner : ∀ (a b d e : Fin 2 → Fin n),
          (∑ c : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 c e)) =
          ∑ f : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd H f e * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 b f) := fun a b d e => by
        calc (∑ c : Fin 2 → Fin n,
              k33PairInd G a b * k33PairInd G b c * k33PairInd H d e *
                L.M (tuplePair2 a d) (tuplePair2 c e))
            = (k33PairInd G a b * k33PairInd H d e) *
                (∑ c : Fin 2 → Fin n, k33PairInd G b c * L.M (tuplePair2 a d) (tuplePair2 c e)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = (k33PairInd G a b * k33PairInd H d e) *
                (∑ f : Fin 2 → Fin n, k33PairInd H f e * L.M (tuplePair2 a d) (tuplePair2 b f)) := by
              rw [hinter b e a d]
          _ = ∑ f : Fin 2 → Fin n,
                k33PairInd G a b * k33PairInd H f e * k33PairInd H d e *
                  L.M (tuplePair2 a d) (tuplePair2 b f) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => by ring
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      have hsw : ∀ d : Fin 2 → Fin n,
          (∑ c : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 c e)) =
          ∑ e : Fin 2 → Fin n, ∑ c : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd G b c * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 c e) := fun _ => Finset.sum_comm
      simp_rw [hsw, hinner]
    have h4 : (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n,
          ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n, ∑ f : Fin 2 → Fin n,
            k33PairInd G a b * k33PairInd H f e * k33PairInd H d e *
              L.M (tuplePair2 a d) (tuplePair2 b f)) =
        ∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n, ∑ f : Fin 2 → Fin n,
          k33PairInd H d f * k33PairInd H f e * k33PairInd H e d := by
      have hrep : ∀ a b d e f : Fin 2 → Fin n,
          k33PairInd G a b * k33PairInd H f e * k33PairInd H d e *
            L.M (tuplePair2 a d) (tuplePair2 b f) =
          k33PairInd H d f * k33PairInd H f e * k33PairInd H e d *
            L.M (tuplePair2 a d) (tuplePair2 b f) := fun a b d e f => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePair2 a d).1 ∪ (tuplePair2 b f).1)
        · rw [k33PairInd_eq_of_partialIso hp, k33PairInd_symm H d e]
        · rw [L.partial_iso_support _ _ hp, mul_zero, mul_zero]
      simp_rw [hrep]
      have hmarg : ∀ d e f : Fin 2 → Fin n,
          (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n,
            k33PairInd H d f * k33PairInd H f e * k33PairInd H e d *
              L.M (tuplePair2 a d) (tuplePair2 b f)) =
          k33PairInd H d f * k33PairInd H f e * k33PairInd H e d := fun d e f => by
        have hsum1 : (∑ a : Fin 2 → Fin n, ∑ b : Fin 2 → Fin n,
            L.M (tuplePair2 a d) (tuplePair2 b f)) = 1 := by
          have hin : ∀ a : Fin 2 → Fin n,
              (∑ b : Fin 2 → Fin n, L.M (tuplePair2 a d) (tuplePair2 b f)) =
              L.M (tuplePair2 a d) ⟨∅, Nat.zero_le 2⟩ := fun a => by
            calc (∑ b : Fin 2 → Fin n, L.M (tuplePair2 a d) (tuplePair2 b f))
                = ∑ b : Fin 2 → Fin n, L.M (tuplePair2 b f) (tuplePair2 a d) :=
                  Finset.sum_congr rfl fun b _ => L.symm _ _
              _ = L.M ⟨∅, Nat.zero_le 2⟩ (tuplePair2 a d) := lasserre2_sum_left L f _
              _ = L.M (tuplePair2 a d) ⟨∅, Nat.zero_le 2⟩ := L.symm _ _
          simp_rw [hin]
          rw [lasserre2_sum_left L d _, L.norm_empty]
        simp_rw [← Finset.mul_sum]; rw [hsum1, mul_one]
      have hpull : ∀ (F : (Fin 2 → Fin n) → (Fin 2 → Fin n) → (Fin 2 → Fin n) →
            (Fin 2 → Fin n) → (Fin 2 → Fin n) → ℝ),
          (∑ a, ∑ b, ∑ d, ∑ e, ∑ f, F a b d e f) =
          ∑ d, ∑ e, ∑ f, ∑ a, ∑ b, F a b d e f := fun F => by
        have hs1 : ∀ a, (∑ b, ∑ d, ∑ e, ∑ f, F a b d e f) =
            ∑ d, ∑ e, ∑ f, ∑ b, F a b d e f := fun a => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
        simp_rw [hs1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
      rw [hpull]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun f _ => hmarg d e f
    have h5 : (∑ d : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n, ∑ f : Fin 2 → Fin n,
          k33PairInd H d f * k33PairInd H f e * k33PairInd H e d) =
        ∑ d : Fin 2 → Fin n, ∑ f : Fin 2 → Fin n, ∑ e : Fin 2 → Fin n,
          k33PairInd H d f * k33PairInd H f e * k33PairInd H e d :=
      Finset.sum_congr rfl fun d _ => Finset.sum_comm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  exact_mod_cast hreal

/-! ## Section 2: Explicit `24`-Vertex AMRSSV `K_{3,3}` Pair & Exact `K_{3,3}` Homomorphism Counts -/

/-- The `j`-th edge of `K_{3,3}` incident to vertex `v : Fin 6`, matching `k33Graph.inc v`. -/
def amrssvEdge (v : Fin 6) (j : Fin 3) : Fin 9 :=
  if h : v.val < 3 then ⟨3 * v.val + j.val, by omega⟩
  else ⟨3 * j.val + (v.val - 3), by omega⟩

/-- The `j`-th incident edge bit of fiber code `c : Fin 4` at vertex `v : Fin 6` with parity charge
`charge v`: `(b0, b1, b0 ⊕ b1 ⊕ charge v)`. -/
def amrssvBit (charge : Fin 6 → Bool) (v : Fin 6) (c : Fin 4) (j : Fin 3) : Bool :=
  let b0 := decide (c.val / 2 = 1)
  let b1 := decide (c.val % 2 = 1)
  match j.val with
  | 0 => b0
  | 1 => b1
  | _ => xor (xor b0 b1) (charge v)

/-- General `24`-vertex CFI-over-`K_{3,3}` graph with vertex parity charge `charge : Fin 6 → Bool`
and fiber cliques (`AMRSSV '19`, `doi:10.1016/j.jctb.2018.11.002`). -/
def amrssvGraph (charge : Fin 6 → Bool) : SimpleGraphSpec 24 where
  adj x y :=
    let v1 : Fin 6 := ⟨x.val / 4, by omega⟩
    let c1 : Fin 4 := ⟨x.val % 4, by omega⟩
    let v2 : Fin 6 := ⟨y.val / 4, by omega⟩
    let c2 : Fin 4 := ⟨y.val % 4, by omega⟩
    if v1 = v2 then decide (c1 ≠ c2)
    else if h1 : v1.val < 3 ∧ 3 ≤ v2.val then
      decide (amrssvBit charge v1 c1 ⟨v2.val - 3, by omega⟩ ≠
              amrssvBit charge v2 c2 ⟨v1.val, by omega⟩)
    else if h2 : 3 ≤ v1.val ∧ v2.val < 3 then
      decide (amrssvBit charge v1 c1 ⟨v2.val, by omega⟩ ≠
              amrssvBit charge v2 c2 ⟨v1.val - 3, by omega⟩)
    else false
  symm x y := by
    dsimp only
    by_cases hv : x.val / 4 = y.val / 4
    · have hf1 : (⟨x.val / 4, by omega⟩ : Fin 6) = ⟨y.val / 4, by omega⟩ := Fin.ext hv
      have hf2 : (⟨y.val / 4, by omega⟩ : Fin 6) = ⟨x.val / 4, by omega⟩ := hf1.symm
      rw [ite_eq_left_iff.mpr fun h => absurd hf1 h, ite_eq_left_iff.mpr fun h => absurd hf2 h]
      exact decide_eq_decide.mpr ne_comm
    · have hf1 : (⟨x.val / 4, by omega⟩ : Fin 6) ≠ ⟨y.val / 4, by omega⟩ :=
        fun h => hv (congrArg Fin.val h)
      have hf2 : (⟨y.val / 4, by omega⟩ : Fin 6) ≠ ⟨x.val / 4, by omega⟩ := Ne.symm hf1
      rw [ite_eq_right_iff.mpr fun h => absurd h hf1, ite_eq_right_iff.mpr fun h => absurd h hf2]
      by_cases h1 : x.val / 4 < 3 ∧ 3 ≤ y.val / 4
      · have h3 : ¬ (y.val / 4 < 3 ∧ 3 ≤ x.val / 4) := by omega
        have h4 : 3 ≤ y.val / 4 ∧ x.val / 4 < 3 := ⟨h1.2, h1.1⟩
        rw [dite_eq_left_of_eq_true (eq_true h1),
            dite_eq_right_of_eq_false (eq_false h3),
            dite_eq_left_of_eq_true (eq_true h4)]
        exact decide_eq_decide.mpr ne_comm
      · by_cases h2 : 3 ≤ x.val / 4 ∧ y.val / 4 < 3
        · have h3 : y.val / 4 < 3 ∧ 3 ≤ x.val / 4 := ⟨h2.2, h2.1⟩
          rw [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_left_of_eq_true (eq_true h2),
              dite_eq_left_of_eq_true (eq_true h3)]
          exact decide_eq_decide.mpr ne_comm
        · have h3 : ¬ (y.val / 4 < 3 ∧ 3 ≤ x.val / 4) := by omega
          have h4 : ¬ (3 ≤ y.val / 4 ∧ x.val / 4 < 3) := by omega
          rw [dite_eq_right_of_eq_false (eq_false h1),
              dite_eq_right_of_eq_false (eq_false h2),
              dite_eq_right_of_eq_false (eq_false h3),
              dite_eq_right_of_eq_false (eq_false h4)]
  irrefl x := by simp

/-- Even-charge `24`-vertex AMRSSV `K_{3,3}` graph `G_0`. -/
def amrssvG0 : SimpleGraphSpec 24 := amrssvGraph (fun _ => false)

/-- Odd-charge `24`-vertex AMRSSV `K_{3,3}` graph `G_1` (using `k33Charge` on vertex `5`). -/
def amrssvG1 : SimpleGraphSpec 24 := amrssvGraph k33Charge

/-- Number of common neighbors of `a, b, c : Fin 24` in `G`. -/
def commonNbr24 (G : SimpleGraphSpec 24) (a b c : Fin 24) : Nat :=
  ((List.finRange 24).filter fun y => G.adj a y && G.adj b y && G.adj c y).length

/-- Contribution of vertex `a : Fin 24` (image of vertex `0` of `K_{3,3}`) to
`homCount k33SimpleGraph G`: `∑ b c, (commonNbr24 G a b c)^3`. -/
def perVertexK33 (G : SimpleGraphSpec 24) (a : Fin 24) : Nat :=
  ((List.finRange 24).map fun b =>
    ((List.finRange 24).map fun c =>
      let d := commonNbr24 G a b c
      d * d * d).sum).sum

private theorem list_sum_map_finRange {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ x : Fin n, f x := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih hl]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  congr 1; ext x; simp

private theorem commonNbr24_eq_sum (G : SimpleGraphSpec 24) (a b c : Fin 24) :
    commonNbr24 G a b c =
      ∑ y : Fin 24, if G.adj a y = true ∧ G.adj b y = true ∧ G.adj c y = true then 1 else 0 := by
  have hlen : ∀ (l : List (Fin 24)) (p : Fin 24 → Bool),
      (l.filter p).length = (l.map fun y => if p y = true then 1 else 0).sum := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p x <;> simp [ih, Nat.add_comm]
  rw [commonNbr24, hlen, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Bool.and_eq_true, and_assoc]

/-- Exact factorization of `homCount k33SimpleGraph G` into the sum of `perVertexK33 G a`. -/
theorem homCount_k33_eq_sum_perVertexK33 (G : SimpleGraphSpec 24) :
    homCount k33SimpleGraph G = ∑ a : Fin 24, perVertexK33 G a := by
  classical
  rw [homCount_eq_sum]
  let eqv : (Fin 6 → Fin 24) ≃
      ((Fin 24 × Fin 24 × Fin 24) × (Fin 24 × Fin 24 × Fin 24)) :=
    { toFun φ := ((φ 0, φ 1, φ 2), (φ 3, φ 4, φ 5))
      invFun p x := match x.val with
        | 0 => p.1.1 | 1 => p.1.2.1 | 2 => p.1.2.2
        | 3 => p.2.1 | 4 => p.2.2.1 | _ => p.2.2.2
      left_inv φ := funext fun x => by fin_cases x <;> rfl
      right_inv p := rfl }
  rw [Fintype.sum_equiv eqv _
    (fun p => if isGraphHom k33SimpleGraph G (eqv.symm p) = true then 1 else 0)
    (fun φ => by rw [eqv.symm_apply_apply]),
    Fintype.sum_prod_type]
  have hmul3 : ∀ (f : Fin 24 → Nat),
      (∑ y0 : Fin 24, ∑ y1 : Fin 24, ∑ y2 : Fin 24, f y0 * f y1 * f y2) =
      (∑ y : Fin 24, f y) * (∑ y : Fin 24, f y) * (∑ y : Fin 24, f y) := fun f => by
    calc (∑ y0 : Fin 24, ∑ y1 : Fin 24, ∑ y2 : Fin 24, f y0 * f y1 * f y2)
        = ∑ y0 : Fin 24, ∑ y1 : Fin 24, (f y0 * f y1) * (∑ y2 : Fin 24, f y2) := by
          refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
            (Finset.mul_sum _ _ _).symm
      _ = ∑ y0 : Fin 24, (∑ y1 : Fin 24, f y0 * f y1) * (∑ y2 : Fin 24, f y2) := by
          refine Finset.sum_congr rfl fun y0 _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ y0 : Fin 24, (f y0 * (∑ y1 : Fin 24, f y1)) * (∑ y2 : Fin 24, f y2) := by
          refine Finset.sum_congr rfl fun y0 _ => by rw [← Finset.mul_sum]
      _ = (∑ y0 : Fin 24, f y0 * (∑ y1 : Fin 24, f y1)) * (∑ y2 : Fin 24, f y2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (∑ y : Fin 24, f y) * (∑ y : Fin 24, f y) * (∑ y : Fin 24, f y) := by
          rw [← Finset.sum_mul]
  have hsplit : ∀ a b c : Fin 24,
      (∑ q : Fin 24 × Fin 24 × Fin 24,
        if isGraphHom k33SimpleGraph G (eqv.symm ((a, b, c), q)) = true then 1 else 0) =
      commonNbr24 G a b c * commonNbr24 G a b c * commonNbr24 G a b c := fun a b c => by
    let P (y : Fin 24) : Prop := G.adj a y = true ∧ G.adj b y = true ∧ G.adj c y = true
    have hiff : ∀ y0 y1 y2 : Fin 24,
        (isGraphHom k33SimpleGraph G (eqv.symm ((a, b, c), (y0, y1, y2))) = true) ↔
        (P y0 ∧ P y1 ∧ P y2) := fun y0 y1 y2 => by
      rw [isGraphHom_iff]
      constructor
      · intro h
        exact ⟨⟨h 0 3 rfl, h 1 3 rfl, h 2 3 rfl⟩,
          ⟨h 0 4 rfl, h 1 4 rfl, h 2 4 rfl⟩,
          ⟨h 0 5 rfl, h 1 5 rfl, h 2 5 rfl⟩⟩
      · rintro ⟨⟨ha0, hb0, hc0⟩, ⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩⟩ u v huv
        have hlr : (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) := by
          simpa [k33SimpleGraph] using huv
        have hstep : ∀ x y : Fin 6, x.val < 3 → 3 ≤ y.val →
            G.adj (eqv.symm ((a, b, c), (y0, y1, y2)) x)
                  (eqv.symm ((a, b, c), (y0, y1, y2)) y) = true := fun x y hx hy => by
          rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩
          dsimp only at hx hy
          match xv, yv with
          | 0, 3 => exact ha0 | 1, 3 => exact hb0 | 2, 3 => exact hc0
          | 0, 4 => exact ha1 | 1, 4 => exact hb1 | 2, 4 => exact hc1
          | 0, 5 => exact ha2 | 1, 5 => exact hb2 | 2, 5 => exact hc2
        rcases hlr with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hstep u v hu hv
        · rw [G.symm]; exact hstep v u hv hu
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, commonNbr24_eq_sum]
    have hterm : ∀ y0 y1 y2 : Fin 24,
        (if isGraphHom k33SimpleGraph G (eqv.symm ((a, b, c), (y0, y1, y2))) = true then 1 else 0) =
        (if P y0 then 1 else 0) * (if P y1 then 1 else 0) * (if P y2 then 1 else 0) := by
      intro y0 y1 y2
      rw [if_congr (hiff y0 y1 y2) rfl rfl]
      by_cases h0 : P y0 <;> by_cases h1 : P y1 <;> by_cases h2 : P y2 <;> simp [h0, h1, h2]
    simp_rw [hterm]
    exact hmul3 (fun y => if P y then 1 else 0)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [hsplit]
  dsimp only [perVertexK33]
  rw [list_sum_map_finRange]
  refine Finset.sum_congr rfl fun b _ => (list_sum_map_finRange _).symm

/-- Automorphisms of `G` preserve `perVertexK33 G`. -/
private theorem perVertexK33_map_aut (G : SimpleGraphSpec 24) (f fInv : Fin 24 → Fin 24)
    (hleft : ∀ x, fInv (f x) = x) (hright : ∀ x, f (fInv x) = x)
    (hadj : ∀ x y, G.adj (f x) (f y) = G.adj x y) (a : Fin 24) :
    perVertexK33 G (f a) = perVertexK33 G a := by
  let eqv : Fin 24 ≃ Fin 24 := ⟨f, fInv, hleft, hright⟩
  have hcn : ∀ a b c : Fin 24,
      commonNbr24 G (f a) (f b) (f c) = commonNbr24 G a b c := by
    intro a b c
    rw [commonNbr24_eq_sum, commonNbr24_eq_sum]
    refine (Fintype.sum_equiv eqv.symm _ _ fun y => ?_)
    have he1 : G.adj (f a) y = G.adj a (eqv.symm y) := by
      have hm := hadj a (eqv.symm y)
      simpa [eqv, hright y] using hm
    have he2 : G.adj (f b) y = G.adj b (eqv.symm y) := by
      have hm := hadj b (eqv.symm y)
      simpa [eqv, hright y] using hm
    have he3 : G.adj (f c) y = G.adj c (eqv.symm y) := by
      have hm := hadj c (eqv.symm y)
      simpa [eqv, hright y] using hm
    simp only [he1, he2, he3]
  dsimp only [perVertexK33]
  rw [list_sum_map_finRange, list_sum_map_finRange]
  refine (Fintype.sum_equiv eqv.symm _ _ fun b => ?_)
  rw [list_sum_map_finRange, list_sum_map_finRange]
  refine (Fintype.sum_equiv eqv.symm _ _ fun c => ?_)
  have hb : b = f (eqv.symm b) := (hright b).symm
  have hc : c = f (eqv.symm c) := (hright c).symm
  conv_lhs => rw [hb, hc]
  rw [hcn]

/-- Lookup helper for explicit `Fin 24 → Fin 24` automorphism tables. -/
private def table24 (xs : List Nat) (x : Fin 24) : Fin 24 :=
  ⟨(xs.getD x.val 0) % 24, Nat.mod_lt _ (by omega)⟩

/-- Automorphism generator `g1` shared by both `amrssvG0` and `amrssvG1` (fiber Klein-4 flip). -/
private def amrssvAut1 : Fin 24 → Fin 24 :=
  table24 [3, 2, 1, 0, 7, 6, 5, 4, 8, 9, 10, 11, 15, 14, 13, 12, 19, 18, 17, 16, 20, 21, 22, 23]

/-- Automorphism generator `g2` shared by both `amrssvG0` and `amrssvG1` (fiber Klein-4 flip). -/
private def amrssvAut2 : Fin 24 → Fin 24 :=
  table24 [2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 15, 14, 13, 12, 16, 17, 18, 19, 23, 22, 21, 20]

/-- Automorphism generator `g3` for `amrssvG0` (cyclic 3-shift of rows and columns). -/
private def amrssvAut3G0 : Fin 24 → Fin 24 :=
  table24 [4, 6, 7, 5, 8, 10, 11, 9, 0, 2, 3, 1, 16, 18, 19, 17, 20, 22, 23, 21, 12, 14, 15, 13]

/-- Automorphism generator `g3` for `amrssvG1` (twisted cyclic 3-shift preserving `k33Charge`). -/
private def amrssvAut3G1 : Fin 24 → Fin 24 :=
  table24 [4, 6, 7, 5, 8, 10, 11, 9, 2, 0, 1, 3, 16, 18, 19, 17, 22, 20, 21, 23, 12, 14, 15, 13]

/-- Automorphism generator `g4` shared by both `amrssvG0` and `amrssvG1` (bipartition swap). -/
private def amrssvAut4 : Fin 24 → Fin 24 :=
  table24 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- Inverse of `amrssvAut3G0`. -/
private def amrssvAut3G0Inv : Fin 24 → Fin 24 :=
  fun x => amrssvAut3G0 (amrssvAut3G0 x)

/-- Inverse of `amrssvAut3G1`. -/
private def amrssvAut3G1Inv : Fin 24 → Fin 24 :=
  fun x => amrssvAut3G1 (amrssvAut3G1 (amrssvAut3G1 (amrssvAut3G1 (amrssvAut3G1 x))))

private def amrssvGenG0 : Fin 4 → Fin 24 → Fin 24
  | ⟨0, _⟩ => amrssvAut1
  | ⟨1, _⟩ => amrssvAut2
  | ⟨2, _⟩ => amrssvAut3G0
  | ⟨3, _⟩ => amrssvAut4

private def amrssvGenG0Inv : Fin 4 → Fin 24 → Fin 24
  | ⟨0, _⟩ => amrssvAut1
  | ⟨1, _⟩ => amrssvAut2
  | ⟨2, _⟩ => amrssvAut3G0Inv
  | ⟨3, _⟩ => amrssvAut4

private def amrssvGenG1 : Fin 4 → Fin 24 → Fin 24
  | ⟨0, _⟩ => amrssvAut1
  | ⟨1, _⟩ => amrssvAut2
  | ⟨2, _⟩ => amrssvAut3G1
  | ⟨3, _⟩ => amrssvAut4

private def amrssvGenG1Inv : Fin 4 → Fin 24 → Fin 24
  | ⟨0, _⟩ => amrssvAut1
  | ⟨1, _⟩ => amrssvAut2
  | ⟨2, _⟩ => amrssvAut3G1Inv
  | ⟨3, _⟩ => amrssvAut4

private def amrssvWordG0 (a : Fin 24) : List (Fin 4) :=
  match a.val with
  | 0 => [] | 1 => [1, 0] | 2 => [1] | 3 => [0]
  | 4 => [2] | 5 => [2, 0] | 6 => [1, 2] | 7 => [2, 1]
  | 8 => [2, 2] | 9 => [2, 2, 1] | 10 => [2, 2, 0] | 11 => [2, 1, 2]
  | 12 => [3] | 13 => [3, 1, 0] | 14 => [3, 1] | 15 => [3, 0]
  | 16 => [3, 2] | 17 => [3, 2, 0] | 18 => [3, 1, 2] | 19 => [3, 2, 1]
  | 20 => [3, 2, 2] | 21 => [3, 2, 2, 1] | 22 => [3, 2, 2, 0]
  | _ => [3, 2, 1, 2]

private def amrssvWordG1 (a : Fin 24) : List (Fin 4) :=
  match a.val with
  | 0 => [] | 1 => [1, 0] | 2 => [1] | 3 => [0]
  | 4 => [2] | 5 => [2, 0] | 6 => [1, 2] | 7 => [2, 1]
  | 8 => [2, 2] | 9 => [2, 2, 1] | 10 => [2, 2, 0] | 11 => [2, 1, 2]
  | 12 => [3] | 13 => [3, 1, 0] | 14 => [3, 1] | 15 => [3, 0]
  | 16 => [3, 2] | 17 => [3, 2, 0] | 18 => [3, 1, 2] | 19 => [3, 2, 1]
  | 20 => [3, 2, 2] | 21 => [3, 2, 2, 1] | 22 => [2, 3, 2]
  | _ => [2, 3, 2, 1]

private def applyAutWord (gen : Fin 4 → Fin 24 → Fin 24) : List (Fin 4) → Fin 24 → Fin 24
  | [], x => x
  | g :: gs, x => gen g (applyAutWord gen gs x)

/-- Kernel `decide` verification of all 4 automorphism generators and transitive orbits on both
`amrssvG0` and `amrssvG1`. -/
private theorem amrssv_aut_laws_decide :
    (∀ g : Fin 4, ∀ x : Fin 24, amrssvGenG0Inv g (amrssvGenG0 g x) = x ∧
      amrssvGenG0 g (amrssvGenG0Inv g x) = x) ∧
    (∀ g : Fin 4, ∀ x y : Fin 24,
      amrssvG0.adj (amrssvGenG0 g x) (amrssvGenG0 g y) = amrssvG0.adj x y) ∧
    (∀ a : Fin 24, applyAutWord amrssvGenG0 (amrssvWordG0 a) 0 = a) ∧
    (∀ g : Fin 4, ∀ x : Fin 24, amrssvGenG1Inv g (amrssvGenG1 g x) = x ∧
      amrssvGenG1 g (amrssvGenG1Inv g x) = x) ∧
    (∀ g : Fin 4, ∀ x y : Fin 24,
      amrssvG1.adj (amrssvGenG1 g x) (amrssvGenG1 g y) = amrssvG1.adj x y) ∧
    (∀ a : Fin 24, applyAutWord amrssvGenG1 (amrssvWordG1 a) 0 = a) := by
  decide

/-- Kernel `decide` evaluation of the per-vertex `K_{3,3}` homomorphism count at vertex `0`
for `amrssvG0` (`4977`) and `amrssvG1` (`5025`). -/
theorem amrssv_k33_per_vertex_decide :
    perVertexK33 amrssvG0 0 = 4977 ∧ perVertexK33 amrssvG1 0 = 5025 := by
  decide

/-- **Exact `K_{3,3}` Homomorphism Counts on `(amrssvG0, amrssvG1)` (`amrssv_k33_hom_counts`):**
by vertex-transitivity and `amrssv_k33_per_vertex_decide`,
`homCount k33SimpleGraph amrssvG0 = 24 * 4977 = 119448` while
`homCount k33SimpleGraph amrssvG1 = 24 * 5025 = 120600`. -/
theorem amrssv_k33_hom_counts :
    homCount k33SimpleGraph amrssvG0 = 119448 ∧ homCount k33SimpleGraph amrssvG1 = 120600 := by
  have hlaw := amrssv_aut_laws_decide
  have hword0 : ∀ w : List (Fin 4),
      perVertexK33 amrssvG0 (applyAutWord amrssvGenG0 w 0) = perVertexK33 amrssvG0 0 := by
    intro w; induction w with
    | nil => rfl
    | cons g gs ih =>
      exact (perVertexK33_map_aut amrssvG0 (amrssvGenG0 g) (amrssvGenG0Inv g)
        (fun x => (hlaw.1 g x).1) (fun x => (hlaw.1 g x).2)
        (fun x y => hlaw.2.1 g x y) (applyAutWord amrssvGenG0 gs 0)).trans ih
  have hword1 : ∀ w : List (Fin 4),
      perVertexK33 amrssvG1 (applyAutWord amrssvGenG1 w 0) = perVertexK33 amrssvG1 0 := by
    intro w; induction w with
    | nil => rfl
    | cons g gs ih =>
      exact (perVertexK33_map_aut amrssvG1 (amrssvGenG1 g) (amrssvGenG1Inv g)
        (fun x => (hlaw.2.2.2.1 g x).1) (fun x => (hlaw.2.2.2.1 g x).2)
        (fun x y => hlaw.2.2.2.2.1 g x y) (applyAutWord amrssvGenG1 gs 0)).trans ih
  have hall0 : ∀ a : Fin 24, perVertexK33 amrssvG0 a = 4977 := fun a => by
    rw [← hlaw.2.2.1 a, hword0 (amrssvWordG0 a), amrssv_k33_per_vertex_decide.1]
  have hall1 : ∀ a : Fin 24, perVertexK33 amrssvG1 a = 5025 := fun a => by
    rw [← hlaw.2.2.2.2.2 a, hword1 (amrssvWordG1 a), amrssv_k33_per_vertex_decide.2]
  constructor
  · rw [homCount_k33_eq_sum_perVertexK33]
    simp only [hall0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [homCount_k33_eq_sum_perVertexK33]
    simp only [hall1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Section 3: Explicit `M_4(ℤ)` Magic Unitary from `merminPeresMat` → `QuantumIso` & All `NPA_k` -/

/-- Scaled `4 × 4` integer spectral projection `4 • P_{v, idx} ∈ M_4(ℤ)` built directly from the
Mermin–Peres observables `merminPeresMat` (`PNP.ArkhipovMerminPeresNonPlanarLB`). -/
def amrssvQ4Int (v : Fin 6) (idx : Fin 4) : Matrix (Fin 4) (Fin 4) Int :=
  let b0 := decide (idx.val / 2 = 1)
  let b1 := decide (idx.val % 2 = 1)
  let s0 : Int := if b0 then -1 else 1
  let s1 : Int := if b1 then -1 else 1
  ((1 : Matrix (Fin 4) (Fin 4) Int) + s0 • merminPeresMat (amrssvEdge v 0)) *
  ((1 : Matrix (Fin 4) (Fin 4) Int) + s1 • merminPeresMat (amrssvEdge v 1))

/-- Kernel `decide` verification of all `24` integer projection blocks `amrssvQ4Int`:
symmetry, scaled idempotence (`Q^2 = 4•Q`), fiber partition of `4•I`, and cross-fiber
bit-marginal equality across all `9` edges of `K_{3,3}`. -/
private theorem amrssvQ4Int_laws_decide :
    (∀ v : Fin 6, ∀ idx : Fin 4, (amrssvQ4Int v idx)ᵀ = amrssvQ4Int v idx) ∧
    (∀ v : Fin 6, ∀ idx : Fin 4,
      amrssvQ4Int v idx * amrssvQ4Int v idx = (4 : Int) • amrssvQ4Int v idx) ∧
    (∀ v : Fin 6, (∑ idx : Fin 4, amrssvQ4Int v idx) = (4 : Int) • 1) ∧
    (∀ (v w : Fin 3) (s : Bool),
      (∑ idx : Fin 4,
        if amrssvBit k33Charge ⟨v.val, by omega⟩ idx w = s then
          amrssvQ4Int ⟨v.val, by omega⟩ idx else 0) =
      (∑ idx : Fin 4,
        if amrssvBit k33Charge ⟨w.val + 3, by omega⟩ idx v = s then
          amrssvQ4Int ⟨w.val + 3, by omega⟩ idx else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v idx; fin_cases v <;> fin_cases idx <;> decide
  · intro v idx; fin_cases v <;> fin_cases idx <;> decide
  · intro v; fin_cases v <;> decide
  · intro v w s; fin_cases v <;> fin_cases w <;> cases s <;> decide

/-- XOR on `Fin 4` codes (`c ^^^ b`). -/
private def fin4Xor (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by omega)⟩

private theorem fin4Xor_laws_decide :
    (∀ a b : Fin 4, fin4Xor (fin4Xor a b) b = a) ∧
    (∀ a b : Fin 4, fin4Xor a b = fin4Xor b a) ∧
    (∀ (v : Fin 6) (c b : Fin 4) (j : Fin 3),
      amrssvBit k33Charge v (fin4Xor c b) j =
        xor (amrssvBit (fun _ => false) v c j) (amrssvBit k33Charge v b j)) := by
  decide

private theorem fin4Xor_left_inv (c x : Fin 4) : fin4Xor c (fin4Xor c x) = x := by
  revert c x; decide

/-- Scaled `24 × 24` block-diagonal integer magic unitary `4 • U` intertwining `amrssvG0` and
`amrssvG1` over `M_4(ℤ)`. -/
def amrssvUInt (x y : Fin 24) : Matrix (Fin 4) (Fin 4) Int :=
  if x.val / 4 = y.val / 4 then
    amrssvQ4Int ⟨x.val / 4, by omega⟩ (fin4Xor ⟨x.val % 4, by omega⟩ ⟨y.val % 4, by omega⟩)
  else 0

private theorem amrssvUInt_intertwine (g h : Fin 24) :
    (∑ g' : Fin 24, if amrssvG0.adj g g' = true then amrssvUInt g' h else 0) =
    (∑ h' : Fin 24, if amrssvG1.adj h' h = true then amrssvUInt g h' else 0) := by
  let v : Fin 6 := ⟨g.val / 4, by omega⟩
  let c : Fin 4 := ⟨g.val % 4, by omega⟩
  let w : Fin 6 := ⟨h.val / 4, by omega⟩
  let b : Fin 4 := ⟨h.val % 4, by omega⟩
  let mkV (u : Fin 6) (d : Fin 4) : Fin 24 := ⟨4 * u.val + d.val, by omega⟩
  have hL_fib : (∑ g' : Fin 24, if amrssvG0.adj g g' = true then amrssvUInt g' h else 0) =
      ∑ c' : Fin 4, if amrssvG0.adj g (mkV w c') = true then
        amrssvQ4Int w (fin4Xor c' b) else 0 := by
    let eqv : Fin 24 ≃ Fin 6 × Fin 4 :=
      { toFun x := (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)
        invFun p := mkV p.1 p.2
        left_inv x := Fin.ext (by dsimp only [mkV]; omega)
        right_inv p := Prod.ext (Fin.ext (by dsimp only [mkV]; omega))
          (Fin.ext (by dsimp only [mkV]; omega)) }
    rw [Fintype.sum_equiv eqv _
      (fun p : Fin 6 × Fin 4 =>
        if amrssvG0.adj g (mkV p.1 p.2) = true then amrssvUInt (mkV p.1 p.2) h else 0)
      (fun x => by
        have hx : mkV ⟨x.val / 4, by omega⟩ ⟨x.val % 4, by omega⟩ = x :=
          Fin.ext (by dsimp only [mkV]; omega)
        simp only [eqv, Equiv.coe_fn_mk, hx]),
      Fintype.sum_prod_type, Finset.sum_eq_single w]
    · refine Finset.sum_congr rfl fun c' _ => ?_
      have hdiv : (mkV w c').val / 4 = h.val / 4 := by dsimp only [mkV, w]; omega
      have hmod : (mkV w c').val % 4 = c'.val := by dsimp only [mkV]; omega
      have hcf : (⟨(mkV w c').val % 4, by omega⟩ : Fin 4) = c' := Fin.ext hmod
      dsimp only [amrssvUInt]; simp only [hdiv, ↓reduceIte, hcf]; rfl
    · intro u _ hne
      refine Finset.sum_eq_zero fun c' _ => ?_
      have hdiv : (mkV u c').val / 4 ≠ h.val / 4 := by
        intro heq; apply hne; exact Fin.ext (by dsimp only [mkV, w] at heq ⊢; omega)
      simp [amrssvUInt, hdiv]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hR_fib : (∑ h' : Fin 24, if amrssvG1.adj h' h = true then amrssvUInt g h' else 0) =
      ∑ b' : Fin 4, if amrssvG1.adj (mkV v b') h = true then
        amrssvQ4Int v (fin4Xor c b') else 0 := by
    let eqv : Fin 24 ≃ Fin 6 × Fin 4 :=
      { toFun x := (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)
        invFun p := mkV p.1 p.2
        left_inv x := Fin.ext (by dsimp only [mkV]; omega)
        right_inv p := Prod.ext (Fin.ext (by dsimp only [mkV]; omega))
          (Fin.ext (by dsimp only [mkV]; omega)) }
    rw [Fintype.sum_equiv eqv _
      (fun p : Fin 6 × Fin 4 =>
        if amrssvG1.adj (mkV p.1 p.2) h = true then amrssvUInt g (mkV p.1 p.2) else 0)
      (fun x => by
        have hx : mkV ⟨x.val / 4, by omega⟩ ⟨x.val % 4, by omega⟩ = x :=
          Fin.ext (by dsimp only [mkV]; omega)
        simp only [eqv, Equiv.coe_fn_mk, hx]),
      Fintype.sum_prod_type, Finset.sum_eq_single v]
    · refine Finset.sum_congr rfl fun b' _ => ?_
      have hdiv : g.val / 4 = (mkV v b').val / 4 := by dsimp only [mkV, v]; omega
      have hmod : (mkV v b').val % 4 = b'.val := by dsimp only [mkV]; omega
      have hvf : (⟨(mkV v b').val / 4, by omega⟩ : Fin 6) = v := Fin.ext hdiv.symm
      have hcf : (⟨(mkV v b').val % 4, by omega⟩ : Fin 4) = b' := Fin.ext hmod
      dsimp only [amrssvUInt]; simp only [hdiv, ↓reduceIte, hvf, hcf]; rfl
    · intro u _ hne
      refine Finset.sum_eq_zero fun b' _ => ?_
      have hdiv : g.val / 4 ≠ (mkV u b').val / 4 := by
        intro heq; apply hne; exact Fin.ext (by dsimp only [mkV, v] at heq ⊢; omega)
      simp [amrssvUInt, hdiv]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  rw [hL_fib, hR_fib]
  have hmk_div_val : ∀ u d, (mkV u d).val / 4 = u.val := fun u d => by dsimp only [mkV]; omega
  have hmk_div : ∀ u d, (⟨(mkV u d).val / 4, by omega⟩ : Fin 6) = u := fun u d =>
    Fin.ext (hmk_div_val u d)
  have hmk_mod : ∀ u d, (⟨(mkV u d).val % 4, by omega⟩ : Fin 4) = d := fun u d =>
    Fin.ext (by dsimp only [mkV]; omega)
  by_cases hvw : v = w
  · have hL_eq : (∑ c' : Fin 4, if amrssvG0.adj g (mkV w c') = true then
        amrssvQ4Int w (fin4Xor c' b) else 0) =
        ∑ idx : Fin 4, if idx ≠ fin4Xor c b then amrssvQ4Int w idx else 0 := by
      let eqv : Fin 4 ≃ Fin 4 :=
        ⟨fun c' => fin4Xor c' b, fun idx => fin4Xor idx b,
          fun x => fin4Xor_laws_decide.1 x b, fun x => fin4Xor_laws_decide.1 x b⟩
      refine Fintype.sum_equiv eqv _ _ fun c' => ?_
      have hadj : amrssvG0.adj g (mkV w c') = decide (c ≠ c') := by
        dsimp only [amrssvG0, amrssvGraph]
        simp only [hmk_div, hmk_mod]
        have hgv : (⟨g.val / 4, by omega⟩ : Fin 6) = w := hvw
        simp only [hgv, ↓reduceIte]; rfl
      rw [hadj]
      have hne_iff : (c ≠ c') ↔ (fin4Xor c' b ≠ fin4Xor c b) :=
        ⟨fun h he => h (by
            have := congrArg (fun z => fin4Xor z b) he
            rw [fin4Xor_laws_decide.1, fin4Xor_laws_decide.1] at this
            exact this.symm),
         fun h he => h (by rw [he])⟩
      simp only [decide_eq_true_eq, eqv, Equiv.coe_fn_mk]
      exact if_congr hne_iff rfl rfl
    have hR_eq : (∑ b' : Fin 4, if amrssvG1.adj (mkV v b') h = true then
        amrssvQ4Int v (fin4Xor c b') else 0) =
        ∑ idx : Fin 4, if idx ≠ fin4Xor c b then amrssvQ4Int v idx else 0 := by
      let eqv : Fin 4 ≃ Fin 4 :=
        ⟨fun b' => fin4Xor c b', fun idx => fin4Xor c idx,
          fun x => fin4Xor_left_inv c x, fun x => fin4Xor_left_inv c x⟩
      refine Fintype.sum_equiv eqv _ _ fun b' => ?_
      have hadj : amrssvG1.adj (mkV v b') h = decide (b' ≠ b) := by
        dsimp only [amrssvG1, amrssvGraph]
        simp only [hmk_div, hmk_mod]
        have hhw : v = (⟨h.val / 4, by omega⟩ : Fin 6) := hvw
        simp only [hhw, ↓reduceIte]; rfl
      rw [hadj]
      have hne_iff : (b' ≠ b) ↔ (fin4Xor c b' ≠ fin4Xor c b) :=
        ⟨fun h he => h (by
            have := congrArg (fun z => fin4Xor z c) he
            rw [fin4Xor_laws_decide.2.1 c b', fin4Xor_laws_decide.2.1 c b,
              fin4Xor_laws_decide.1, fin4Xor_laws_decide.1] at this
            exact this),
         fun h he => h (by rw [he])⟩
      simp only [decide_eq_true_eq, eqv, Equiv.coe_fn_mk]
      exact if_congr hne_iff rfl rfl
    rw [hL_eq, hR_eq, hvw]
  · by_cases h1 : v.val < 3 ∧ 3 ≤ w.val
    · let v3 : Fin 3 := ⟨v.val, h1.1⟩
      let w3 : Fin 3 := ⟨w.val - 3, by omega⟩
      have hv_eq : v = ⟨v3.val, by omega⟩ := Fin.ext rfl
      have hw_eq : w = ⟨w3.val + 3, by omega⟩ := Fin.ext (by dsimp only [w3]; omega)
      let s : Bool := !(xor (amrssvBit (fun _ => false) v c w3) (amrssvBit k33Charge w b v3))
      have hL_eq : (∑ c' : Fin 4, if amrssvG0.adj g (mkV w c') = true then
          amrssvQ4Int w (fin4Xor c' b) else 0) =
          ∑ idx : Fin 4, if amrssvBit k33Charge w idx v3 = s then amrssvQ4Int w idx else 0 := by
        let eqv : Fin 4 ≃ Fin 4 :=
          ⟨fun c' => fin4Xor c' b, fun idx => fin4Xor idx b,
            fun x => fin4Xor_laws_decide.1 x b, fun x => fin4Xor_laws_decide.1 x b⟩
        refine Fintype.sum_equiv eqv _ _ fun c' => ?_
        have hadj : amrssvG0.adj g (mkV w c') =
            decide (amrssvBit (fun _ => false) v c w3 ≠ amrssvBit (fun _ => false) w c' v3) := by
          dsimp only [amrssvG0, amrssvGraph]
          simp only [hmk_mod, hmk_div_val]
          have hne : (⟨g.val / 4, by omega⟩ : Fin 6) ≠ w := hvw
          have h1' : g.val / 4 < 3 ∧ 3 ≤ w.val := h1
          simp only [hne, ↓reduceIte, h1']; rfl
        rw [hadj]
        have hlin := fin4Xor_laws_decide.2.2 w c' b v3
        have hiff : (amrssvBit (fun _ => false) v c w3 ≠ amrssvBit (fun _ => false) w c' v3) ↔
            (amrssvBit k33Charge w (fin4Xor c' b) v3 = s) := by
          rw [hlin]; dsimp only [s]
          cases amrssvBit (fun _ => false) v c w3 <;>
            cases amrssvBit (fun _ => false) w c' v3 <;>
            cases amrssvBit k33Charge w b v3 <;> decide
        simp only [decide_eq_true_eq, eqv, Equiv.coe_fn_mk]
        exact if_congr hiff rfl rfl
      have hR_eq : (∑ b' : Fin 4, if amrssvG1.adj (mkV v b') h = true then
          amrssvQ4Int v (fin4Xor c b') else 0) =
          ∑ idx : Fin 4, if amrssvBit k33Charge v idx w3 = s then amrssvQ4Int v idx else 0 := by
        let eqv : Fin 4 ≃ Fin 4 :=
          ⟨fun b' => fin4Xor c b', fun idx => fin4Xor c idx,
            fun x => fin4Xor_left_inv c x, fun x => fin4Xor_left_inv c x⟩
        refine Fintype.sum_equiv eqv _ _ fun b' => ?_
        have hadj : amrssvG1.adj (mkV v b') h =
            decide (amrssvBit k33Charge v b' w3 ≠ amrssvBit k33Charge w b v3) := by
          dsimp only [amrssvG1, amrssvGraph]
          simp only [hmk_mod, hmk_div_val]
          have hne : v ≠ (⟨h.val / 4, by omega⟩ : Fin 6) := hvw
          have h1' : v.val < 3 ∧ 3 ≤ h.val / 4 := h1
          simp only [hne, ↓reduceIte, h1']; rfl
        rw [hadj]
        have hlin := fin4Xor_laws_decide.2.2 v c b' w3
        have hiff : (amrssvBit k33Charge v b' w3 ≠ amrssvBit k33Charge w b v3) ↔
            (amrssvBit k33Charge v (fin4Xor c b') w3 = s) := by
          rw [hlin]; dsimp only [s]
          cases amrssvBit (fun _ => false) v c w3 <;>
            cases amrssvBit k33Charge v b' w3 <;>
            cases amrssvBit k33Charge w b v3 <;> decide
        simp only [decide_eq_true_eq, eqv, Equiv.coe_fn_mk]
        exact if_congr hiff rfl rfl
      rw [hL_eq, hR_eq, hv_eq, hw_eq]
      exact (amrssvQ4Int_laws_decide.2.2.2 v3 w3 s).symm
    · by_cases h2 : 3 ≤ v.val ∧ w.val < 3
      · let v3 : Fin 3 := ⟨v.val - 3, by omega⟩
        let w3 : Fin 3 := ⟨w.val, h2.2⟩
        have hv_eq : v = ⟨v3.val + 3, by omega⟩ := Fin.ext (by dsimp only [v3]; omega)
        have hw_eq : w = ⟨w3.val, by omega⟩ := Fin.ext rfl
        let s : Bool := !(xor (amrssvBit (fun _ => false) v c w3) (amrssvBit k33Charge w b v3))
        have hL_eq : (∑ c' : Fin 4, if amrssvG0.adj g (mkV w c') = true then
            amrssvQ4Int w (fin4Xor c' b) else 0) =
            ∑ idx : Fin 4, if amrssvBit k33Charge w idx v3 = s then amrssvQ4Int w idx else 0 := by
          let eqv : Fin 4 ≃ Fin 4 :=
            ⟨fun c' => fin4Xor c' b, fun idx => fin4Xor idx b,
              fun x => fin4Xor_laws_decide.1 x b, fun x => fin4Xor_laws_decide.1 x b⟩
          refine Fintype.sum_equiv eqv _ _ fun c' => ?_
          have hadj : amrssvG0.adj g (mkV w c') =
              decide (amrssvBit (fun _ => false) v c w3 ≠ amrssvBit (fun _ => false) w c' v3) := by
            dsimp only [amrssvG0, amrssvGraph]
            simp only [hmk_mod, hmk_div_val]
            have hne : (⟨g.val / 4, by omega⟩ : Fin 6) ≠ w := hvw
            have h1' : ¬ (g.val / 4 < 3 ∧ 3 ≤ w.val) := h1
            have h2' : 3 ≤ g.val / 4 ∧ w.val < 3 := h2
            simp only [hne, ↓reduceIte, h1', h2', ↓reduceDIte]; rfl
          rw [hadj]
          have hlin := fin4Xor_laws_decide.2.2 w c' b v3
          have hiff : (amrssvBit (fun _ => false) v c w3 ≠ amrssvBit (fun _ => false) w c' v3) ↔
              (amrssvBit k33Charge w (fin4Xor c' b) v3 = s) := by
            rw [hlin]; dsimp only [s]
            cases amrssvBit (fun _ => false) v c w3 <;>
              cases amrssvBit (fun _ => false) w c' v3 <;>
              cases amrssvBit k33Charge w b v3 <;> decide
          simp only [decide_eq_true_eq, eqv, Equiv.coe_fn_mk]
          exact if_congr hiff rfl rfl
        have hR_eq : (∑ b' : Fin 4, if amrssvG1.adj (mkV v b') h = true then
            amrssvQ4Int v (fin4Xor c b') else 0) =
            ∑ idx : Fin 4, if amrssvBit k33Charge v idx w3 = s then amrssvQ4Int v idx else 0 := by
          let eqv : Fin 4 ≃ Fin 4 :=
            ⟨fun b' => fin4Xor c b', fun idx => fin4Xor c idx,
              fun x => fin4Xor_left_inv c x, fun x => fin4Xor_left_inv c x⟩
          refine Fintype.sum_equiv eqv _ _ fun b' => ?_
          have hadj : amrssvG1.adj (mkV v b') h =
              decide (amrssvBit k33Charge v b' w3 ≠ amrssvBit k33Charge w b v3) := by
            dsimp only [amrssvG1, amrssvGraph]
            simp only [hmk_mod, hmk_div_val]
            have hne : v ≠ (⟨h.val / 4, by omega⟩ : Fin 6) := hvw
            have h1' : ¬ (v.val < 3 ∧ 3 ≤ h.val / 4) := h1
            have h2' : 3 ≤ v.val ∧ h.val / 4 < 3 := h2
            simp only [hne, ↓reduceIte, h1', h2', ↓reduceDIte]; rfl
          rw [hadj]
          have hlin := fin4Xor_laws_decide.2.2 v c b' w3
          have hiff : (amrssvBit k33Charge v b' w3 ≠ amrssvBit k33Charge w b v3) ↔
              (amrssvBit k33Charge v (fin4Xor c b') w3 = s) := by
            rw [hlin]; dsimp only [s]
            cases amrssvBit (fun _ => false) v c w3 <;>
              cases amrssvBit k33Charge v b' w3 <;>
              cases amrssvBit k33Charge w b v3 <;> decide
          simp only [decide_eq_true_eq, eqv, Equiv.coe_fn_mk]
          exact if_congr hiff rfl rfl
        rw [hL_eq, hR_eq, hv_eq, hw_eq]
        exact amrssvQ4Int_laws_decide.2.2.2 w3 v3 s
      · have hL0 : ∀ c' : Fin 4, amrssvG0.adj g (mkV w c') = false := fun c' => by
          dsimp only [amrssvG0, amrssvGraph]; simp only [hmk_mod, hmk_div_val]
          have hne : (⟨g.val / 4, by omega⟩ : Fin 6) ≠ w := hvw
          have h1' : ¬ (g.val / 4 < 3 ∧ 3 ≤ w.val) := h1
          have h2' : ¬ (3 ≤ g.val / 4 ∧ w.val < 3) := h2
          simp only [hne, ↓reduceIte, h1', h2', ↓reduceDIte]
        have hR0 : ∀ b' : Fin 4, amrssvG1.adj (mkV v b') h = false := fun b' => by
          dsimp only [amrssvG1, amrssvGraph]; simp only [hmk_mod, hmk_div_val]
          have hne : v ≠ (⟨h.val / 4, by omega⟩ : Fin 6) := hvw
          have h1' : ¬ (v.val < 3 ∧ 3 ≤ h.val / 4) := h1
          have h2' : ¬ (3 ≤ v.val ∧ h.val / 4 < 3) := h2
          simp only [hne, ↓reduceIte, h1', h2', ↓reduceDIte]
        simp [hL0, hR0]

/-- Explicit `4 × 4` finite-dimensional quantum isomorphism `FiniteDimQuantumIso 4 amrssvG0 amrssvG1`
constructed from the Mermin–Peres integer observables `merminPeresMat`. -/
noncomputable def amrssvFiniteDimQuantumIso : FiniteDimQuantumIso 4 amrssvG0 amrssvG1 where
  entry g h := ((1 / 4 : ℂ)) • matIntCast ℂ (amrssvUInt g h)
  selfAdj g h := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      matIntCast, Matrix.map_apply, eq_intCast]
    have hsym : (amrssvUInt g h)ᵀ = amrssvUInt g h := by
      dsimp only [amrssvUInt]; split_ifs
      · exact amrssvQ4Int_laws_decide.1 _ _
      · simp
    have hent : amrssvUInt g h j i = amrssvUInt g h i j := by
      have := congrFun (congrFun hsym i) j; simpa using this
    rw [hent, star_div₀, star_one, star_ofNat, Complex.star_def, map_intCast, mul_comm]
  idem g h := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← matIntCast_mul]
    have hsq : amrssvUInt g h * amrssvUInt g h = (4 : Int) • amrssvUInt g h := by
      dsimp only [amrssvUInt]; split_ifs
      · exact amrssvQ4Int_laws_decide.2.1 _ _
      · simp
    rw [hsq]
    have hcast : matIntCast ℂ ((4 : Int) • amrssvUInt g h) = (4 : ℂ) • matIntCast ℂ (amrssvUInt g h) := by
      ext i j
      rw [matIntCast, Matrix.map_apply, Matrix.smul_apply, zsmul_eq_mul,
        Matrix.smul_apply, smul_eq_mul, matIntCast, Matrix.map_apply, map_mul, eq_intCast]
      norm_num
    rw [hcast, smul_smul]
    congr 1; ring
  row_sum g := by
    rw [← Finset.smul_sum]
    have hsum : (∑ h : Fin 24, matIntCast ℂ (amrssvUInt g h)) =
        matIntCast ℂ (∑ h : Fin 24, amrssvUInt g h) := by
      ext i j; simp [matIntCast, Matrix.sum_apply]
    rw [hsum]
    have hInt : (∑ h : Fin 24, amrssvUInt g h) = (4 : Int) • (1 : Matrix (Fin 4) (Fin 4) Int) := by
      let v : Fin 6 := ⟨g.val / 4, by omega⟩
      let c : Fin 4 := ⟨g.val % 4, by omega⟩
      let mkV (u : Fin 6) (d : Fin 4) : Fin 24 := ⟨4 * u.val + d.val, by omega⟩
      let eqv : Fin 24 ≃ Fin 6 × Fin 4 :=
        { toFun x := (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)
          invFun p := mkV p.1 p.2
          left_inv x := Fin.ext (by dsimp only [mkV]; omega)
          right_inv p := Prod.ext (Fin.ext (by dsimp only [mkV]; omega))
            (Fin.ext (by dsimp only [mkV]; omega)) }
      rw [Fintype.sum_equiv eqv _ (fun p => amrssvUInt g (mkV p.1 p.2))
        (fun x => by
          have hx : mkV ⟨x.val / 4, by omega⟩ ⟨x.val % 4, by omega⟩ = x :=
            Fin.ext (by dsimp only [mkV]; omega)
          simp only [eqv, Equiv.coe_fn_mk, hx]),
        Fintype.sum_prod_type, Finset.sum_eq_single v]
      · have hstep : ∀ d : Fin 4, amrssvUInt g (mkV v d) = amrssvQ4Int v (fin4Xor c d) := fun d => by
          have hdiv : g.val / 4 = (mkV v d).val / 4 := by dsimp only [mkV, v]; omega
          have hvf : (⟨(mkV v d).val / 4, by omega⟩ : Fin 6) = v := Fin.ext hdiv.symm
          have hmod : (⟨(mkV v d).val % 4, by omega⟩ : Fin 4) = d :=
            Fin.ext (by dsimp only [mkV]; omega)
          dsimp only [amrssvUInt]; simp only [hdiv, ↓reduceIte, hvf, hmod]; rfl
        simp_rw [hstep]
        let eqv4 : Fin 4 ≃ Fin 4 :=
          ⟨fun d => fin4Xor c d, fun d => fin4Xor c d,
            fun x => fin4Xor_left_inv c x, fun x => fin4Xor_left_inv c x⟩
        refine (Fintype.sum_equiv eqv4 _ (fun idx => amrssvQ4Int v idx) (fun _ => rfl)).trans ?_
        exact amrssvQ4Int_laws_decide.2.2.1 v
      · intro u _ hne
        refine Finset.sum_eq_zero fun d _ => ?_
        have hdiv : g.val / 4 ≠ (mkV u d).val / 4 := by
          intro heq; apply hne; exact Fin.ext (by dsimp only [mkV, v] at heq ⊢; omega)
        simp [amrssvUInt, hdiv]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hInt]
    have hcast : matIntCast ℂ ((4 : Int) • (1 : Matrix (Fin 4) (Fin 4) Int)) =
        (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j
      rw [matIntCast, Matrix.map_apply, Matrix.smul_apply, zsmul_eq_mul,
        Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hcast, smul_smul]; norm_num
  col_sum h := by
    rw [← Finset.smul_sum]
    have hsum : (∑ g : Fin 24, matIntCast ℂ (amrssvUInt g h)) =
        matIntCast ℂ (∑ g : Fin 24, amrssvUInt g h) := by
      ext i j; simp [matIntCast, Matrix.sum_apply]
    rw [hsum]
    have hInt : (∑ g : Fin 24, amrssvUInt g h) = (4 : Int) • (1 : Matrix (Fin 4) (Fin 4) Int) := by
      let w : Fin 6 := ⟨h.val / 4, by omega⟩
      let b : Fin 4 := ⟨h.val % 4, by omega⟩
      let mkV (u : Fin 6) (d : Fin 4) : Fin 24 := ⟨4 * u.val + d.val, by omega⟩
      let eqv : Fin 24 ≃ Fin 6 × Fin 4 :=
        { toFun x := (⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩)
          invFun p := mkV p.1 p.2
          left_inv x := Fin.ext (by dsimp only [mkV]; omega)
          right_inv p := Prod.ext (Fin.ext (by dsimp only [mkV]; omega))
            (Fin.ext (by dsimp only [mkV]; omega)) }
      rw [Fintype.sum_equiv eqv _ (fun p => amrssvUInt (mkV p.1 p.2) h)
        (fun x => by
          have hx : mkV ⟨x.val / 4, by omega⟩ ⟨x.val % 4, by omega⟩ = x :=
            Fin.ext (by dsimp only [mkV]; omega)
          simp only [eqv, Equiv.coe_fn_mk, hx]),
        Fintype.sum_prod_type, Finset.sum_eq_single w]
      · have hstep : ∀ d : Fin 4, amrssvUInt (mkV w d) h = amrssvQ4Int w (fin4Xor d b) := fun d => by
          have hdiv : (mkV w d).val / 4 = h.val / 4 := by dsimp only [mkV, w]; omega
          have hmod : (⟨(mkV w d).val % 4, by omega⟩ : Fin 4) = d :=
            Fin.ext (by dsimp only [mkV]; omega)
          dsimp only [amrssvUInt]; simp only [hdiv, ↓reduceIte, hmod]; rfl
        simp_rw [hstep]
        let eqv4 : Fin 4 ≃ Fin 4 :=
          ⟨fun d => fin4Xor d b, fun d => fin4Xor d b,
            fun x => fin4Xor_laws_decide.1 x b, fun x => fin4Xor_laws_decide.1 x b⟩
        refine (Fintype.sum_equiv eqv4 _ (fun idx => amrssvQ4Int w idx) (fun _ => rfl)).trans ?_
        exact amrssvQ4Int_laws_decide.2.2.1 w
      · intro u _ hne
        refine Finset.sum_eq_zero fun d _ => ?_
        have hdiv : (mkV u d).val / 4 ≠ h.val / 4 := by
          intro heq; apply hne; exact Fin.ext (by dsimp only [mkV, w] at heq ⊢; omega)
        simp [amrssvUInt, hdiv]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hInt]
    have hcast : matIntCast ℂ ((4 : Int) • (1 : Matrix (Fin 4) (Fin 4) Int)) =
        (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j
      rw [matIntCast, Matrix.map_apply, Matrix.smul_apply, zsmul_eq_mul,
        Matrix.smul_apply, smul_eq_mul, map_mul, eq_intCast]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hcast, smul_smul]; norm_num
  intertwine g h := by
    have hL : (∑ g' : Fin 24, if amrssvG0.adj g g' = true then
        ((1 / 4 : ℂ)) • matIntCast ℂ (amrssvUInt g' h) else 0) =
        ((1 / 4 : ℂ)) • matIntCast ℂ
          (∑ g' : Fin 24, if amrssvG0.adj g g' = true then amrssvUInt g' h else 0) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matIntCast,
        Matrix.map_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      split_ifs <;> simp
    have hR : (∑ h' : Fin 24, if amrssvG1.adj h' h = true then
        ((1 / 4 : ℂ)) • matIntCast ℂ (amrssvUInt g h') else 0) =
        ((1 / 4 : ℂ)) • matIntCast ℂ
          (∑ h' : Fin 24, if amrssvG1.adj h' h = true then amrssvUInt g h' else 0) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matIntCast,
        Matrix.map_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      split_ifs <;> simp
    rw [hL, hR, amrssvUInt_intertwine g h]

/-- **Quantum Isomorphism of `(amrssvG0, amrssvG1)` (`amrssv_quantum_iso`):**
the explicit `24`-vertex Mermin–Peres graphs satisfy `amrssvG0 ≅_{qc} amrssvG1` (in fact
`amrssvG0 ≅_q amrssvG1` in dimension `4`). -/
theorem amrssv_quantum_iso : QuantumIso amrssvG0 amrssvG1 :=
  finiteDimQuantumIso_implies_quantumIso (by omega) amrssvFiniteDimQuantumIso

/-- `(amrssvG0, amrssvG1)` fools **every** level `k : Nat` of the NPA SDP hierarchy. -/
theorem amrssv_all_npa : ∀ k : Nat, Nonempty (NPALevelSolution amrssvG0 amrssvG1 k) :=
  fun k => quantumIso_implies_all_npa amrssv_quantum_iso k

/-! ## Section 4: `3-OWL` / `SA_3` Indistinguishability & Complete Hierarchy Separation -/

/-- Parity XOR of an edge-mask `mask : Fin 9 → Bool` around vertex `v : Fin 6` of `K_{3,3}`. -/
private def k33IncXor (mask : Fin 9 → Bool) (v : Fin 6) : Bool :=
  xor (xor (mask (amrssvEdge v 0)) (mask (amrssvEdge v 1))) (mask (amrssvEdge v 2))

/-- Fiber shift code `Fin 4` induced by `mask` at vertex `v : Fin 6`. -/
private def k33ShiftCode (mask : Fin 9 → Bool) (v : Fin 6) : Fin 4 :=
  ⟨2 * (mask (amrssvEdge v 0)).toNat + (mask (amrssvEdge v 1)).toNat, by
    have h0 : (mask (amrssvEdge v 0)).toNat ≤ 1 := by cases mask (amrssvEdge v 0) <;> decide
    have h1 : (mask (amrssvEdge v 1)).toNat ≤ 1 := by cases mask (amrssvEdge v 1) <;> decide
    omega⟩

/-- Fiberwise shift map `Fin 24 → Fin 24` induced by `mask : Fin 9 → Bool`. -/
private def amrssvShift (mask : Fin 9 → Bool) (p : Fin 24) : Fin 24 :=
  let v : Fin 6 := ⟨p.val / 4, by omega⟩
  let c : Fin 4 := ⟨p.val % 4, by omega⟩
  ⟨4 * v.val + (fin4Xor c (k33ShiftCode mask v)).val, by omega⟩

private theorem amrssvShift_bit (mask : Fin 9 → Bool) (v : Fin 6)
    (hpar : k33IncXor mask v = k33Charge v) (c : Fin 4) (j : Fin 3) :
    amrssvBit k33Charge v (fin4Xor c (k33ShiftCode mask v)) j =
      xor (amrssvBit (fun _ => false) v c j) (mask (amrssvEdge v j)) := by
  have hbit : ∀ (b0 b1 b2 : Bool) (v : Fin 6) (c : Fin 4) (j : Fin 3),
      xor (xor b0 b1) b2 = k33Charge v →
      let code : Fin 4 := ⟨2 * b0.toNat + b1.toNat, by cases b0 <;> cases b1 <;> decide⟩
      amrssvBit k33Charge v (fin4Xor c code) j =
        xor (amrssvBit (fun _ => false) v c j)
          (match j.val with | 0 => b0 | 1 => b1 | _ => b2) := by
    decide
  have hspec := hbit (mask (amrssvEdge v 0)) (mask (amrssvEdge v 1))
    (mask (amrssvEdge v 2)) v c j hpar
  have hcode : (⟨2 * (mask (amrssvEdge v 0)).toNat + (mask (amrssvEdge v 1)).toNat,
      by cases mask (amrssvEdge v 0) <;> cases mask (amrssvEdge v 1) <;> decide⟩ : Fin 4) =
      k33ShiftCode mask v := Fin.ext rfl
  rw [hcode] at hspec
  fin_cases j <;> exact hspec

private theorem amrssvShift_adj (mask : Fin 9 → Bool) (d : Fin 6)
    (hpar : ∀ v : Fin 6, v ≠ d → k33IncXor mask v = k33Charge v)
    (p₁ p₂ : Fin 24) (h1 : (⟨p₁.val / 4, by omega⟩ : Fin 6) ≠ d)
    (h2 : (⟨p₂.val / 4, by omega⟩ : Fin 6) ≠ d) :
    amrssvG1.adj (amrssvShift mask p₁) (amrssvShift mask p₂) = amrssvG0.adj p₁ p₂ := by
  let v₁ : Fin 6 := ⟨p₁.val / 4, by omega⟩
  let c₁ : Fin 4 := ⟨p₁.val % 4, by omega⟩
  let v₂ : Fin 6 := ⟨p₂.val / 4, by omega⟩
  let c₂ : Fin 4 := ⟨p₂.val % 4, by omega⟩
  have hdiv1 : (amrssvShift mask p₁).val / 4 = v₁.val := by dsimp only [amrssvShift, v₁]; omega
  have hdiv2 : (amrssvShift mask p₂).val / 4 = v₂.val := by dsimp only [amrssvShift, v₂]; omega
  have hmod1 : (⟨(amrssvShift mask p₁).val % 4, by omega⟩ : Fin 4) =
      fin4Xor c₁ (k33ShiftCode mask v₁) := Fin.ext (by dsimp only [amrssvShift, v₁, c₁]; omega)
  have hmod2 : (⟨(amrssvShift mask p₂).val % 4, by omega⟩ : Fin 4) =
      fin4Xor c₂ (k33ShiftCode mask v₂) := Fin.ext (by dsimp only [amrssvShift, v₂, c₂]; omega)
  have hv1' : (⟨(amrssvShift mask p₁).val / 4, by omega⟩ : Fin 6) = v₁ := Fin.ext hdiv1
  have hv2' : (⟨(amrssvShift mask p₂).val / 4, by omega⟩ : Fin 6) = v₂ := Fin.ext hdiv2
  dsimp only [amrssvG1, amrssvG0, amrssvGraph]
  simp only [hdiv1, hdiv2, hmod1, hmod2]
  by_cases hv : v₁ = v₂
  · have hv_lhs : (⟨v₁.val, by omega⟩ : Fin 6) = ⟨v₂.val, by omega⟩ := hv
    have hv_rhs : (⟨p₁.val / 4, by omega⟩ : Fin 6) = ⟨p₂.val / 4, by omega⟩ := hv
    rw [ite_eq_left_iff.mpr fun h => absurd hv_lhs h,
        ite_eq_left_iff.mpr fun h => absurd hv_rhs h]
    have hiff : (fin4Xor c₁ (k33ShiftCode mask v₁) ≠ fin4Xor c₂ (k33ShiftCode mask v₂)) ↔
        (c₁ ≠ c₂) := by
      rw [hv]
      exact ⟨fun h he => h (by rw [he]),
        fun h he => h (by
          have := congrArg (fun z => fin4Xor z (k33ShiftCode mask v₂)) he
          rwa [fin4Xor_laws_decide.1, fin4Xor_laws_decide.1] at this)⟩
    exact decide_eq_decide.mpr hiff
  · have hv_lhs : (⟨v₁.val, by omega⟩ : Fin 6) ≠ ⟨v₂.val, by omega⟩ := hv
    have hv_rhs : (⟨p₁.val / 4, by omega⟩ : Fin 6) ≠ ⟨p₂.val / 4, by omega⟩ := hv
    rw [ite_eq_right_iff.mpr fun h => absurd h hv_lhs,
        ite_eq_right_iff.mpr fun h => absurd h hv_rhs]
    by_cases ha : v₁.val < 3 ∧ 3 ≤ v₂.val
    · have ha' : p₁.val / 4 < 3 ∧ 3 ≤ p₂.val / 4 := ha
      rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha')]
      have hedge : amrssvEdge v₁ ⟨v₂.val - 3, by omega⟩ = amrssvEdge v₂ ⟨v₁.val, by omega⟩ := by
        dsimp only [amrssvEdge]
        have h1lt : v₁.val < 3 := ha.1
        have h2lt : ¬ v₂.val < 3 := by omega
        rw [dite_eq_left_of_eq_true (eq_true h1lt), dite_eq_right_of_eq_false (eq_false h2lt)]
      have hbit1 := amrssvShift_bit mask v₁ (hpar v₁ h1) c₁ ⟨v₂.val - 3, by omega⟩
      have hbit2 := amrssvShift_bit mask v₂ (hpar v₂ h2) c₂ ⟨v₁.val, by omega⟩
      change decide (amrssvBit k33Charge v₁ (fin4Xor c₁ (k33ShiftCode mask v₁)) ⟨v₂.val - 3, by omega⟩ ≠
          amrssvBit k33Charge v₂ (fin4Xor c₂ (k33ShiftCode mask v₂)) ⟨v₁.val, by omega⟩) =
        decide (amrssvBit (fun _ => false) v₁ c₁ ⟨v₂.val - 3, by omega⟩ ≠
          amrssvBit (fun _ => false) v₂ c₂ ⟨v₁.val, by omega⟩)
      rw [hbit1, hbit2, hedge]
      cases amrssvBit (fun _ => false) v₁ c₁ ⟨v₂.val - 3, by omega⟩ <;>
        cases amrssvBit (fun _ => false) v₂ c₂ ⟨v₁.val, by omega⟩ <;>
        cases mask (amrssvEdge v₂ ⟨v₁.val, by omega⟩) <;> decide
    · by_cases hb : 3 ≤ v₁.val ∧ v₂.val < 3
      · have ha' : ¬ (p₁.val / 4 < 3 ∧ 3 ≤ p₂.val / 4) := ha
        have hb' : 3 ≤ p₁.val / 4 ∧ p₂.val / 4 < 3 := hb
        rw [dite_eq_right_of_eq_false (eq_false ha),
            dite_eq_left_of_eq_true (eq_true hb),
            dite_eq_right_of_eq_false (eq_false ha'),
            dite_eq_left_of_eq_true (eq_true hb')]
        have hedge : amrssvEdge v₁ ⟨v₂.val, by omega⟩ = amrssvEdge v₂ ⟨v₁.val - 3, by omega⟩ := by
          dsimp only [amrssvEdge]
          have h1lt : ¬ v₁.val < 3 := by omega
          have h2lt : v₂.val < 3 := hb.2
          rw [dite_eq_right_of_eq_false (eq_false h1lt), dite_eq_left_of_eq_true (eq_true h2lt)]
        have hbit1 := amrssvShift_bit mask v₁ (hpar v₁ h1) c₁ ⟨v₂.val, by omega⟩
        have hbit2 := amrssvShift_bit mask v₂ (hpar v₂ h2) c₂ ⟨v₁.val - 3, by omega⟩
        change decide (amrssvBit k33Charge v₁ (fin4Xor c₁ (k33ShiftCode mask v₁)) ⟨v₂.val, by omega⟩ ≠
            amrssvBit k33Charge v₂ (fin4Xor c₂ (k33ShiftCode mask v₂)) ⟨v₁.val - 3, by omega⟩) =
          decide (amrssvBit (fun _ => false) v₁ c₁ ⟨v₂.val, by omega⟩ ≠
            amrssvBit (fun _ => false) v₂ c₂ ⟨v₁.val - 3, by omega⟩)
        rw [hbit1, hbit2, hedge]
        cases amrssvBit (fun _ => false) v₁ c₁ ⟨v₂.val, by omega⟩ <;>
          cases amrssvBit (fun _ => false) v₂ c₂ ⟨v₁.val - 3, by omega⟩ <;>
          cases mask (amrssvEdge v₂ ⟨v₁.val - 3, by omega⟩) <;> decide
      · have ha' : ¬ (p₁.val / 4 < 3 ∧ 3 ≤ p₂.val / 4) := ha
        have hb' : ¬ (3 ≤ p₁.val / 4 ∧ p₂.val / 4 < 3) := hb
        rw [dite_eq_right_of_eq_false (eq_false ha),
            dite_eq_right_of_eq_false (eq_false hb),
            dite_eq_right_of_eq_false (eq_false ha'),
            dite_eq_right_of_eq_false (eq_false hb')]

/-- Unique `K_{3,3}` edge connecting opposite-side vertices `d` and `w`. -/
private def k33EdgeBetween (d w : Fin 6) : Fin 9 :=
  if d.val < 3 then ⟨(3 * d.val + (w.val - 3)) % 9, Nat.mod_lt _ (by omega)⟩
  else ⟨(3 * w.val + (d.val - 3)) % 9, Nat.mod_lt _ (by omega)⟩

/-- Combinatorial parity-slide facts for `K_{3,3}` edges. -/
private theorem k33_edge_flip_laws (d w : Fin 6) (hadj : k33SimpleGraph.adj d w = true)
    (mask : Fin 9 → Bool) :
    let e := k33EdgeBetween d w
    let mask' := Function.update mask e (!mask e)
    k33IncXor mask' d = !k33IncXor mask d ∧
    (∀ v : Fin 6, v ≠ d → v ≠ w → ∀ j : Fin 3, amrssvEdge v j ≠ e) := by
  have h1 : ∀ (d w : Fin 6) (b0 b1 b2 : Bool), k33SimpleGraph.adj d w = true →
      let e := k33EdgeBetween d w
      let c0 := decide (amrssvEdge d 0 = e)
      let c1 := decide (amrssvEdge d 1 = e)
      let c2 := decide (amrssvEdge d 2 = e)
      xor (xor (if c0 then !b0 else b0) (if c1 then !b1 else b1)) (if c2 then !b2 else b2) =
        !xor (xor b0 b1) b2 := by
    decide
  have h2 : ∀ (d w v : Fin 6) (j : Fin 3),
      k33SimpleGraph.adj d w = true → v ≠ d → v ≠ w → amrssvEdge v j ≠ k33EdgeBetween d w := by
    decide
  refine ⟨?_, fun v hvd hvw j => h2 d w v j hadj hvd hvw⟩
  dsimp only [k33IncXor]
  have hsp := h1 d w (mask (amrssvEdge d 0)) (mask (amrssvEdge d 1))
    (mask (amrssvEdge d 2)) hadj
  have hupd : ∀ a : Fin 9,
      Function.update mask (k33EdgeBetween d w) (!mask (k33EdgeBetween d w)) a =
        if a = k33EdgeBetween d w then !mask a else mask a := fun a => by
    by_cases h : a = k33EdgeBetween d w
    · subst h; simp
    · simp [h]
  rw [hupd, hupd, hupd]
  simpa using hsp

/-- Parity sum of `k33IncXor mask v` across all `6` vertices of `K_{3,3}` is always `false`. -/
private theorem k33IncXor_total_false (mask : Fin 9 → Bool) :
    xor (xor (xor (k33IncXor mask 0) (k33IncXor mask 1))
             (xor (k33IncXor mask 2) (k33IncXor mask 3)))
        (xor (k33IncXor mask 4) (k33IncXor mask 5)) = false := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool),
      xor (xor (xor (xor (xor b0 b1) b2) (xor (xor b3 b4) b5))
               (xor (xor (xor b6 b7) b8) (xor (xor b0 b3) b6)))
          (xor (xor (xor b1 b4) b7) (xor (xor b2 b5) b8)) = false := by
    decide
  exact h (mask 0) (mask 1) (mask 2) (mask 3) (mask 4) (mask 5) (mask 6) (mask 7) (mask 8)

/-- If `k33IncXor mask v = k33Charge v` for all `v ≠ d`, then `k33IncXor mask d = !k33Charge d`. -/
private theorem k33IncXor_defect_neg (mask : Fin 9 → Bool) (d : Fin 6)
    (hpar : ∀ v : Fin 6, v ≠ d → k33IncXor mask v = k33Charge v) :
    k33IncXor mask d = !k33Charge d := by
  have htot := k33IncXor_total_false mask
  have h0 : ∀ v : Fin 6, v ≠ d → k33IncXor mask v = decide (v.val = 5) := hpar
  fin_cases d
  · rw [h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), h0 4 (by decide),
      h0 5 (by decide)] at htot
    cases hx : k33IncXor mask 0 <;> simp_all [k33Charge]
  · rw [h0 0 (by decide), h0 2 (by decide), h0 3 (by decide), h0 4 (by decide),
      h0 5 (by decide)] at htot
    cases hx : k33IncXor mask 1 <;> simp_all [k33Charge]
  · rw [h0 0 (by decide), h0 1 (by decide), h0 3 (by decide), h0 4 (by decide),
      h0 5 (by decide)] at htot
    cases hx : k33IncXor mask 2 <;> simp_all [k33Charge]
  · rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 4 (by decide),
      h0 5 (by decide)] at htot
    cases hx : k33IncXor mask 3 <;> simp_all [k33Charge]
  · rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
      h0 5 (by decide)] at htot
    cases hx : k33IncXor mask 4 <;> simp_all [k33Charge]
  · rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
      h0 4 (by decide)] at htot
    cases hx : k33IncXor mask 5 <;> simp_all [k33Charge]

/-- **3-Pebble Bijective & `SA_3` Indistinguishability of `(amrssvG0, amrssvG1)`
(`amrssv_3owl_sa3_indistinguishable`):**
Duplicator maintains a single defect fiber `d : Fin 6` and slides it across an unoccupied
`K_{3,3}` edge (`deg = 3 > 2` remaining pebbles) on every move. -/
theorem amrssv_3owl_sa3_indistinguishable :
    DuplicatorWinsBijPebble amrssvG0 amrssvG1 3 ∧
    Nonempty (SALevelSolution amrssvG0 amrssvG1 3) := by
  classical
  let Win : PebbleConfig 24 3 → Prop := fun cfg =>
    ∃ (d : Fin 6) (mask : Fin 9 → Bool),
      (∀ v : Fin 6, v ≠ d → k33IncXor mask v = k33Charge v) ∧
      ∀ (j : Fin 3) (p q : Fin 24), cfg j = some (p, q) →
        (⟨p.val / 4, by omega⟩ : Fin 6) ≠ d ∧ q = amrssvShift mask p
  have hbij : DuplicatorWinsBijPebble amrssvG0 amrssvG1 3 := by
    refine ⟨{
      Win := Win
      start_win := by
        refine ⟨5, fun _ => false, fun v hv => ?_, fun j _ _ hj => by simp [emptyConfig] at hj⟩
        fin_cases v <;> first | exact absurd rfl hv | decide
      win_partialIso := fun cfg hwin => by
        obtain ⟨d, mask, hpar, hmatch⟩ := hwin
        rw [isPartialIso_eq_true_iff]
        intro i j p₁ q₁ p₂ q₂ hci hcj
        obtain ⟨hd1, rfl⟩ := hmatch i p₁ q₁ hci
        obtain ⟨hd2, rfl⟩ := hmatch j p₂ q₂ hcj
        constructor
        · constructor
          · rintro rfl; rfl
          · intro heq
            have hdiv := congrArg (fun x : Fin 24 => x.val / 4) heq
            have hmod := congrArg (fun x : Fin 24 => x.val % 4) heq
            dsimp only [amrssvShift] at hdiv hmod
            have hv : p₁.val / 4 = p₂.val / 4 := by omega
            have hvf : (⟨p₁.val / 4, by omega⟩ : Fin 6) = ⟨p₂.val / 4, by omega⟩ := Fin.ext hv
            have hxf : fin4Xor ⟨p₁.val % 4, by omega⟩ (k33ShiftCode mask ⟨p₁.val / 4, by omega⟩) =
                fin4Xor ⟨p₂.val % 4, by omega⟩ (k33ShiftCode mask ⟨p₁.val / 4, by omega⟩) := by
              apply Fin.ext
              rw [hvf] at hmod ⊢
              omega
            have hcf := congrArg (fun z => fin4Xor z (k33ShiftCode mask ⟨p₁.val / 4, by omega⟩)) hxf
            rw [fin4Xor_laws_decide.1, fin4Xor_laws_decide.1] at hcf
            have hm : p₁.val % 4 = p₂.val % 4 := congrArg Fin.val hcf
            exact Fin.ext (by omega)
        · exact (amrssvShift_adj mask d hpar p₁ p₂ hd1 hd2).symm
      win_step := fun cfg hwin i => by
        obtain ⟨d, mask, hpar, hmatch⟩ := hwin
        let fOcc (j : Fin 3) : Finset (Fin 6) :=
          match cfg j with
          | none => ∅
          | some (p, _) => {⟨p.val / 4, by omega⟩}
        let occ : Finset (Fin 6) := (Finset.univ.erase i).biUnion fOcc
        have hocc_le : occ.card ≤ 2 := by
          calc occ.card
              ≤ ∑ j ∈ Finset.univ.erase i, (fOcc j).card := Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
                refine Finset.sum_le_sum fun j _ => ?_
                dsimp only [fOcc]
                cases cfg j <;> simp
            _ = 2 := by simp
        let nbrs : Finset (Fin 6) := Finset.univ.filter fun w => k33SimpleGraph.adj d w = true
        have hnbrs_card : nbrs.card = 3 := by
          dsimp only [nbrs]; fin_cases d <;> decide
        have hfree : (nbrs \ occ).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hsub : nbrs ⊆ occ := Finset.sdiff_eq_empty_iff_subset.mp hempty
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨w, hw⟩ := hfree
        have hadj : k33SimpleGraph.adj d w = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
        have hw_not_occ : w ∉ occ := (Finset.mem_sdiff.mp hw).2
        have hdw : d ≠ w := fun h => by subst h; rw [k33SimpleGraph.irrefl] at hadj; cases hadj
        let e := k33EdgeBetween d w
        let mask' := Function.update mask e (!mask e)
        have hfl := k33_edge_flip_laws d w hadj mask
        have hpar' : ∀ v : Fin 6, v ≠ w → k33IncXor mask' v = k33Charge v := fun v hvw => by
          by_cases hvd : v = d
          · subst hvd
            rw [hfl.1, k33IncXor_defect_neg mask v hpar, Bool.not_not]
          · have hsame : ∀ j : Fin 3, mask' (amrssvEdge v j) = mask (amrssvEdge v j) := fun j =>
              Function.update_of_ne (hfl.2 v hvd hvw j) _ _
            have hx : k33IncXor mask' v = k33IncXor mask v := by
              dsimp only [k33IncXor]; rw [hsame 0, hsame 1, hsame 2]
            rw [hx, hpar v hvd]
        let fFun : Fin 24 → Fin 24 := fun a =>
          if (⟨a.val / 4, by omega⟩ : Fin 6) = d then amrssvShift mask' a
          else amrssvShift mask a
        have hfinj : Function.Injective fFun := by
          intro a₁ a₂ heq
          have hdiv_shift : ∀ m x, (amrssvShift m x).val / 4 = x.val / 4 := fun m x => by
            dsimp only [amrssvShift]; omega
          have hdiv : a₁.val / 4 = a₂.val / 4 := by
            have hd := congrArg (fun x : Fin 24 => x.val / 4) heq
            dsimp only [fFun] at hd
            split_ifs at hd <;> rw [hdiv_shift, hdiv_shift] at hd <;> exact hd
          have hvf : (⟨a₁.val / 4, by omega⟩ : Fin 6) = ⟨a₂.val / 4, by omega⟩ := Fin.ext hdiv
          by_cases hd1 : (⟨a₁.val / 4, by omega⟩ : Fin 6) = d
          · have hd2 : (⟨a₂.val / 4, by omega⟩ : Fin 6) = d := hvf.symm.trans hd1
            dsimp only [fFun] at heq; simp only [hd1, hd2, ↓reduceIte] at heq
            have hmod := congrArg (fun x : Fin 24 => x.val % 4) heq
            dsimp only [amrssvShift] at hmod
            have hxf : fin4Xor ⟨a₁.val % 4, by omega⟩ (k33ShiftCode mask' d) =
                fin4Xor ⟨a₂.val % 4, by omega⟩ (k33ShiftCode mask' d) := by
              apply Fin.ext; rw [hd1, hd2] at hmod; omega
            have hcf := congrArg (fun z => fin4Xor z (k33ShiftCode mask' d)) hxf
            rw [fin4Xor_laws_decide.1, fin4Xor_laws_decide.1] at hcf
            have hm : a₁.val % 4 = a₂.val % 4 := congrArg Fin.val hcf
            exact Fin.ext (by omega)
          · have hd2 : (⟨a₂.val / 4, by omega⟩ : Fin 6) ≠ d := fun h => hd1 (hvf.trans h)
            dsimp only [fFun] at heq; simp only [hd1, hd2, ↓reduceIte] at heq
            have hmod := congrArg (fun x : Fin 24 => x.val % 4) heq
            dsimp only [amrssvShift] at hmod
            let v2 : Fin 6 := ⟨a₂.val / 4, by omega⟩
            have hxf : fin4Xor ⟨a₁.val % 4, by omega⟩ (k33ShiftCode mask v2) =
                fin4Xor ⟨a₂.val % 4, by omega⟩ (k33ShiftCode mask v2) := by
              apply Fin.ext; rw [hvf] at hmod; dsimp only [v2]; omega
            have hcf := congrArg (fun z => fin4Xor z (k33ShiftCode mask v2)) hxf
            rw [fin4Xor_laws_decide.1, fin4Xor_laws_decide.1] at hcf
            have hm : a₁.val % 4 = a₂.val % 4 := congrArg Fin.val hcf
            exact Fin.ext (by omega)
        let f : FinBij 24 := finBijOfInjective fFun hfinj
        refine ⟨f, fun a => ?_⟩
        by_cases had : (⟨a.val / 4, by omega⟩ : Fin 6) = d
        · refine ⟨w, mask', hpar', fun j p q hj => ?_⟩
          dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            refine ⟨by rw [had]; exact hdw, ?_⟩
            change fFun a = amrssvShift mask' a
            simp [fFun, had]
          · simp only [hji, ↓reduceIte] at hj
            obtain ⟨hpd, rfl⟩ := hmatch j p q hj
            have hp_occ : (⟨p.val / 4, by omega⟩ : Fin 6) ∈ occ := by
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
              dsimp only [fOcc]; rw [hj]; exact Finset.mem_singleton_self _
            have hpw : (⟨p.val / 4, by omega⟩ : Fin 6) ≠ w := fun h => hw_not_occ (h ▸ hp_occ)
            refine ⟨hpw, ?_⟩
            have hsame : k33ShiftCode mask ⟨p.val / 4, by omega⟩ =
                k33ShiftCode mask' ⟨p.val / 4, by omega⟩ := by
              apply Fin.ext
              dsimp only [k33ShiftCode, mask']
              rw [Function.update_of_ne (hfl.2 _ hpd hpw 0),
                  Function.update_of_ne (hfl.2 _ hpd hpw 1)]
            apply Fin.ext
            dsimp only [amrssvShift]
            rw [hsame]
        · refine ⟨d, mask, hpar, fun j p q hj => ?_⟩
          dsimp only [setPebble] at hj
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            refine ⟨had, ?_⟩
            change fFun a = amrssvShift mask a
            simp [fFun, had]
          · simp only [hji, ↓reduceIte] at hj
            exact hmatch j p q hj
    }⟩
  exact ⟨hbij, bijPebble_implies_saLevel hbij⟩

/-- `(amrssvG0, amrssvG1)` is separated by `SA_4` (since `tw(K_{3,3}) ≤ 3` and `hom(K_{3,3}, G_0)
= 119448 ≠ 120600 = hom(K_{3,3}, G_1)`). -/
theorem amrssv_not_sa4 : IsEmpty (SALevelSolution amrssvG0 amrssvG1 4) := by
  refine ⟨fun S => ?_⟩
  have hwin : DuplicatorWinsBijPebble amrssvG0 amrssvG1 4 :=
    (atserias_maneva_sandwich_theorem amrssvG0 amrssvG1 4).1.mp ⟨S⟩
  have heq := bijPebble_implies_bounded_tw_hom_eq k33SimpleGraph hwin
    k33SimpleGraph_treewidth_le_three
  have hcnt := amrssv_k33_hom_counts
  omega

/-- `(amrssvG0, amrssvG1)` is separated by level-2 Lasserre SDP (`Lasserre_2` preserves
`homCount k33SimpleGraph`, yet `119448 ≠ 120600`). -/
theorem amrssv_not_lasserre2 : IsEmpty (LasserreLevelSolution amrssvG0 amrssvG1 2) := by
  refine ⟨fun L => ?_⟩
  have heq := lasserre2_preserves_k33_hom L
  have hcnt := amrssv_k33_hom_counts
  omega

/-- `(amrssvG0, amrssvG1)` are non-isomorphic (`IsEmpty (GraphIso amrssvG0 amrssvG1)`). -/
theorem amrssv_not_iso : IsEmpty (GraphIso amrssvG0 amrssvG1) := by
  refine ⟨fun e => ?_⟩
  have heq : homCount k33SimpleGraph amrssvG0 = homCount k33SimpleGraph amrssvG1 := by
    let eqv : Fin 24 ≃ Fin 24 := ⟨e.bij.toFun, e.bij.invFun, e.bij.left_inv, e.bij.right_inv⟩
    rw [homCount_eq_sum, homCount_eq_sum]
    let fEqv : (Fin 6 → Fin 24) ≃ (Fin 6 → Fin 24) := Equiv.piCongrRight fun _ => eqv
    refine Fintype.sum_equiv fEqv _ _ fun φ => ?_
    have hiff : isGraphHom k33SimpleGraph amrssvG0 φ = true ↔
        isGraphHom k33SimpleGraph amrssvG1 (fEqv φ) = true := by
      rw [isGraphHom_iff, isGraphHom_iff]
      refine forall₂_congr fun u v => imp_congr_right fun _ => ?_
      change amrssvG0.adj (φ u) (φ v) = true ↔ amrssvG1.adj (e.bij.toFun (φ u)) (e.bij.toFun (φ v)) = true
      rw [← e.map_adj (φ u) (φ v)]
    exact if_congr hiff rfl rfl
  have hcnt := amrssv_k33_hom_counts
  omega

/-- **Complete AMRSSV `K_{3,3}` Hierarchy Separation Capstone (`amrssv_hierarchy_separation_capstone`):**
the explicit `24`-vertex Mermin–Peres pair `(amrssvG0, amrssvG1)` satisfies `QuantumIso`, fools
every level `k` of `NPA_k`, fools `3-OWL` / `SA_3` and `Lasserre_1`, yet is separated by
`hom(K_{3,3}, G_0) = 119448 ≠ 120600 = hom(K_{3,3}, G_1)`, `SA_4`, `Lasserre_2`, and `GraphIso`. -/
theorem amrssv_hierarchy_separation_capstone :
    QuantumIso amrssvG0 amrssvG1 ∧
    (∀ k : Nat, Nonempty (NPALevelSolution amrssvG0 amrssvG1 k)) ∧
    DuplicatorWinsBijPebble amrssvG0 amrssvG1 3 ∧
    Nonempty (SALevelSolution amrssvG0 amrssvG1 3) ∧
    Nonempty (LasserreLevelSolution amrssvG0 amrssvG1 1) ∧
    homCount k33SimpleGraph amrssvG0 = 119448 ∧
    homCount k33SimpleGraph amrssvG1 = 120600 ∧
    IsEmpty (SALevelSolution amrssvG0 amrssvG1 4) ∧
    IsEmpty (LasserreLevelSolution amrssvG0 amrssvG1 2) ∧
    IsEmpty (GraphIso amrssvG0 amrssvG1) := by
  refine ⟨amrssv_quantum_iso, amrssv_all_npa,
    amrssv_3owl_sa3_indistinguishable.1, amrssv_3owl_sa3_indistinguishable.2,
    (npa1_iff_lasserre1 amrssvG0 amrssvG1).mp (amrssv_all_npa 1),
    amrssv_k33_hom_counts.1, amrssv_k33_hom_counts.2,
    amrssv_not_sa4, amrssv_not_lasserre2, amrssv_not_iso⟩

end PNP.KRSZNPAHierarchyQuantumIsoCore
