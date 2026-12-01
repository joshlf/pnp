/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PebblingDAGAndBWCore
import PNP.AlgebraicBlockLifting

/-!
# BCIP (2002): Exponential Separation of Static Nullstellensatz vs. Polynomial Calculus

This module formalizes the unconditional exponential separation between static Nullstellensatz
(`AlgNS_F`) and dynamic Polynomial Calculus (`PC_F` / `PCR_F`) over every field `F`, following
Buresh-Oppenheim, Clegg, Impagliazzo, and Pitassi (*Comput. Complex.* 11(3–4):91–108, 2002,
*Homogenization and the polynomial calculus*) combined with block-lifted pebbling contradictions:

1. **Plain Pebbling Contradictions (`pebCNF G`) & Reversible Pebbling `NS`-Designs:**
   Over any fan-in-`2` DAG `G : PebDAG`, defines the width-`≤ 3`, linear-size unsatisfiable CNF
   `pebCNF G` (`1 - x_s` at sources, `x_u x_w (1 - x_v)` at internal vertices, `x_{sink}` at the
   sink) and proves that any reversible pebbling lower bound `L ≤ revPebCost(G)` yields
   `L ≤ π'.bdeg id` for every `AlgNS_R` refutation `π'` over every `[CommRing R] [Nontrivial R]`.
2. **Pyramid Reversible-Pebbling Lower Bound & Exponential `AlgNS_F` Size Lower Bound:**
   Proves by a self-contained disjoint-ray argument on the height-`h` pyramid `pyrPebDAG h`
   (`tri h = h * (h + 1) / 2` vertices) that any reversible pebbling reaching the apex requires at
   least `h` pebbles (`pyrPeb_revPeb_lower_bound`), forcing `h ≤ π'.bdeg id` on `pebCNF` and hence
   exponential monomial size `2 ^ ((h - 3) / 3) ≤ π.size` (as well as linear degree `h ≤ π.deg`)
   for every `AlgNS_R` refutation of the block-lifted pyramid pebbling contradiction `pyrLiftCNF h`
   over every `[CommRing R] [Nontrivial R]`.
3. **Constant-Degree (`≤ 6`), Linear-Size `PC_F` and `PCR_F` Upper Bounds:**
   Over every commutative ring `R`, `PC_R` and `PCR_R` refute `pyrLiftCNF h` (in fact
   `blockLiftCNF id (pebCNF G)` for any `G : PebDAG`) in constant degree `≤ 6` and linear
   monomial size `O(tri h) = O(h ^ 2)` by evaluating each block gadget `g_v` dynamically along the
   topological order of `G`.
4. **All-Field Strict Simulation Separation (`AlgNS_F ⊊_p PC_F ≤_p PCR_F`):**
   Derives `¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F)`,
   `¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F)`, and the full strict chain
   `AlgNS_F ⊊_p PC_F ≤_p PCR_F` over every `[Field F]`.
-/

namespace PNP.BCIPPebblingNSVsPCExponentialSep

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.FiniteSearch
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.TreeCPDensityCore (tri tri_zero tri_succ tri_mono tri_pos)

/-! ## Section 1: Plain Pebbling CNF (`pebCNF G`) and Reversible-Pebbling `NS`-Designs -/

/-- Clause generated at vertex `v` in `pebCNF G`: `[⟨v, true⟩]` for a source (`1 - X v = 0`)
and `[⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩]` for an internal vertex `(u, w)` (`X u * X w * (1 - X v) = 0`). -/
def pebVertexClause (G : PebDAG) (v : Fin G.numVerts) : Clause G.numVerts :=
  match G.parents v with
  | none => [⟨v, true⟩]
  | some (u, w) => [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩]

/-- Sink unit clause `[⟨G.sink, false⟩]` forcing `x_{sink} = false`. -/
def pebSinkClause (G : PebDAG) : Clause G.numVerts :=
  [⟨G.sink, false⟩]

/-- Plain pebbling contradiction `pebCNF G` over `G.numVerts` Boolean variables. -/
def pebCNF (G : PebDAG) : CNF G.numVerts :=
  (List.finRange G.numVerts).map (pebVertexClause G) ++ [pebSinkClause G]

/-- `pebCNF G` has exactly `G.numVerts + 1` clauses. -/
theorem pebCNF_length (G : PebDAG) : (pebCNF G).length = G.numVerts + 1 := by
  simp [pebCNF]

/-- Every clause in `pebCNF G` has list length at most `3`. -/
theorem pebCNF_clause_length_le_3 {G : PebDAG} {c : Clause G.numVerts} (hc : c ∈ pebCNF G) :
    c.length ≤ 3 := by
  simp only [pebCNF, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨v, _, rfl⟩ | rfl
  · dsimp only [pebVertexClause]
    cases G.parents v <;> simp
  · simp [pebSinkClause]

/-- Every clause in `pebCNF G` has width at most `3`. -/
theorem cnfWidth_pebCNF_le_3 (G : PebDAG) : cnfWidth (pebCNF G) ≤ 3 := by
  apply cnfWidth_le_of_all
  intro c hc
  exact le_trans (clauseWidth_le_length c) (pebCNF_clause_length_le_3 hc)

/-- `pebCNF G` has linear CNF size `≤ 4 * (G.numVerts + 1)`. -/
theorem cnfSize_pebCNF_le (G : PebDAG) : cnfSize (pebCNF G) ≤ 4 * (G.numVerts + 1) := by
  have hwid : ∀ c ∈ pebCNF G, c.length + 1 ≤ 4 := fun c hc => by
    have := pebCNF_clause_length_le_3 hc; omega
  have hcs := cnfSize_le 4 (pebCNF G) hwid
  rw [pebCNF_length] at hcs
  exact le_trans hcs (by omega)

/-- Block-width of every clause of `pebCNF G` under `id` is at most `3`. -/
theorem blockWidth_pebCNF_le_3 (G : PebDAG) {c : Clause G.numVerts} (hc : c ∈ pebCNF G) :
    blockWidth id c ≤ 3 := by
  dsimp only [blockWidth]
  have hnodup := nodup_clauseBlocks id c
  have hsub : ∀ b ∈ clauseBlocks id c, b ∈ c.map Lit.var := fun b hb => by
    rcases (mem_clauseBlocks_iff id c b).mp hb with ⟨l, hl, rfl⟩
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  have hlen : (clauseBlocks id c).length ≤ (c.map Lit.var).length :=
    List.Nodup.length_le_of_subset hnodup hsub
  rw [List.length_map] at hlen
  exact le_trans hlen (pebCNF_clause_length_le_3 hc)

/-- Unsatisfiability of `pebCNF G` for every `G : PebDAG`. -/
theorem pebCNF_unsat (G : PebDAG) : CNF.Unsatisfiable (pebCNF G) := by
  intro α
  by_contra hne
  have hall : (pebCNF G).eval α = true := by
    cases h : (pebCNF G).eval α <;> simp_all
  rw [CNF.eval_eq_true_iff] at hall
  have hvert : ∀ k (hk : k < G.numVerts), α ⟨k, hk⟩ = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let v : Fin G.numVerts := ⟨k, hk⟩
      have hvc : (pebVertexClause G v).eval α = true := by
        apply hall
        simp only [pebCNF, List.mem_append, List.mem_map]
        exact Or.inl ⟨v, List.mem_finRange v, rfl⟩
      unfold pebVertexClause at hvc
      cases hpar : G.parents v with
      | none =>
          rw [hpar] at hvc
          simpa [Clause.eval, Lit.eval] using hvc
      | some uw =>
          rw [hpar] at hvc
          rcases uw with ⟨u, w⟩
          have hac := G.acyclic v u w hpar
          have hu : α u = true := ih u.val hac.1 u.isLt
          have hw : α w = true := ih w.val hac.2 w.isLt
          simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
            hu, hw] at hvc
          simpa using hvc
  have hsink_true : α G.sink = true := hvert G.sink.val G.sink.isLt
  have hsink_false : (pebSinkClause G).eval α = true := by
    apply hall
    simp only [pebCNF, List.mem_append, List.mem_singleton]
    exact Or.inr True.intro
  simp only [pebSinkClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
    beq_false, Bool.not_eq_true'] at hsink_false
  rw [hsink_true] at hsink_false
  cases hsink_false

private theorem clausePoly_pebVertex_none (R : Type) [CommRing R] {G : PebDAG}
    {v : Fin G.numVerts} (hpar : G.parents v = none) :
    clausePoly R (pebVertexClause G v) = 1 - MvPolynomial.X v := by
  simp [pebVertexClause, hpar, clausePoly, litPoly]

private theorem clausePoly_pebVertex_some (R : Type) [CommRing R] {G : PebDAG}
    {v u w : Fin G.numVerts} (hpar : G.parents v = some (u, w)) :
    clausePoly R (pebVertexClause G v) =
      MvPolynomial.X u * (MvPolynomial.X w * (1 - MvPolynomial.X v)) := by
  simp [pebVertexClause, hpar, clausePoly, litPoly]

private theorem clausePoly_pebSink (R : Type) [CommRing R] (G : PebDAG) :
    clausePoly R (pebSinkClause G) = MvPolynomial.X G.sink := by
  simp [pebSinkClause, clausePoly, litPoly]

/-- One symmetric reversible pebbling transition on a `PebDAG G` with pebble budget at most `q`:
a source vertex may be placed/removed unconditionally, and an internal vertex `(u, w)` may be
placed/removed whenever both `u` and `w` carry pebbles. -/
def ValidRevPebStep (G : PebDAG) (q : Nat) (A B : Finset (Fin G.numVerts)) : Prop :=
  A.card ≤ q ∧ B.card ≤ q ∧
    ((∃ s : Fin G.numVerts, G.parents s = none ∧ (B = insert s A ∨ A = insert s B)) ∨
      ∃ (v u w : Fin G.numVerts), G.parents v = some (u, w) ∧
        ((u ∈ A ∧ w ∈ A ∧ B = insert v A) ∨ (u ∈ B ∧ w ∈ B ∧ A = insert v B)))

/-- Symmetry of `ValidRevPebStep`. -/
theorem validRevPebStep_symm {G : PebDAG} {q : Nat} {A B : Finset (Fin G.numVerts)}
    (h : ValidRevPebStep G q A B) : ValidRevPebStep G q B A := by
  rcases h with ⟨hA, hB, ⟨s, hs, h1 | h1⟩ | ⟨v, u, w, hp, h1 | h1⟩⟩
  · exact ⟨hB, hA, Or.inl ⟨s, hs, Or.inr h1⟩⟩
  · exact ⟨hB, hA, Or.inl ⟨s, hs, Or.inl h1⟩⟩
  · exact ⟨hB, hA, Or.inr ⟨v, u, w, hp, Or.inr h1⟩⟩
  · exact ⟨hB, hA, Or.inr ⟨v, u, w, hp, Or.inl h1⟩⟩

/-- Reflexive-transitive closure of `ValidRevPebStep G q` starting from `∅`. -/
inductive ReachRevPeb (G : PebDAG) (q : Nat) : Finset (Fin G.numVerts) → Prop where
  | empty : ReachRevPeb G q ∅
  | step {A B : Finset (Fin G.numVerts)} :
      ReachRevPeb G q A → ValidRevPebStep G q A B → ReachRevPeb G q B

/-- Any `ValidRevPebStep G q` step preserves `ReachRevPeb G q` in both directions. -/
theorem reachRevPeb_iff_of_step {G : PebDAG} {q : Nat} {A B : Finset (Fin G.numVerts)}
    (h : ValidRevPebStep G q A B) : ReachRevPeb G q A ↔ ReachRevPeb G q B :=
  ⟨fun hA => ReachRevPeb.step hA h, fun hB => ReachRevPeb.step hB (validRevPebStep_symm h)⟩

/-- Monomial weight for the reversible-pebbling `NS`-design on `pebCNF G`. -/
noncomputable def pebDesignWeight (R : Type) [CommRing R] (G : PebDAG) (d : Nat)
    (S : Finset (Fin G.numVerts)) : R :=
  if ReachRevPeb G d S then 1 else 0

/-- `R`-linear evaluation functional `pebDesignEval R G d` on `MvPolynomial (Fin G.numVerts) R`. -/
noncomputable def pebDesignEval (R : Type) [CommRing R] (G : PebDAG) (d : Nat) :
    MvPolynomial (Fin G.numVerts) R →ₗ[R] R where
  toFun p := ∑ μ ∈ p.support, p.coeff μ * pebDesignWeight R G d μ.support
  map_add' p q := by
    let U := p.support ∪ q.support
    have hsubp : p.support ⊆ U := Finset.subset_union_left
    have hsubq : q.support ⊆ U := Finset.subset_union_right
    have hsubpq : (p + q).support ⊆ U :=
      Finset.Subset.trans MvPolynomial.support_add (Finset.union_subset hsubp hsubq)
    have hp : (∑ μ ∈ p.support, p.coeff μ * pebDesignWeight R G d μ.support) =
        ∑ μ ∈ U, p.coeff μ * pebDesignWeight R G d μ.support :=
      Finset.sum_subset hsubp fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have hq : (∑ μ ∈ q.support, q.coeff μ * pebDesignWeight R G d μ.support) =
        ∑ μ ∈ U, q.coeff μ * pebDesignWeight R G d μ.support :=
      Finset.sum_subset hsubq fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    have hpq : (∑ μ ∈ (p + q).support, (p + q).coeff μ * pebDesignWeight R G d μ.support) =
        ∑ μ ∈ U, (p + q).coeff μ * pebDesignWeight R G d μ.support :=
      Finset.sum_subset hsubpq fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
      MvPolynomial.lcoeff_apply, add_mul]
  map_smul' a p := by
    have hsub : (a • p).support ⊆ p.support := MvPolynomial.support_smul
    have hap : (∑ μ ∈ (a • p).support, (a • p).coeff μ * pebDesignWeight R G d μ.support) =
        ∑ μ ∈ p.support, (a • p).coeff μ * pebDesignWeight R G d μ.support :=
      Finset.sum_subset hsub fun μ _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hap, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem pebDesignEval_monomial (R : Type) [CommRing R] (G : PebDAG) (d : Nat)
    (m : Fin G.numVerts →₀ Nat) :
    pebDesignEval R G d (MvPolynomial.monomial m (1 : R)) = pebDesignWeight R G d m.support := by
  dsimp only [pebDesignEval, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h10 : (1 : R) = 0
  · have hzero : MvPolynomial.monomial m (1 : R) = 0 := by rw [h10, MvPolynomial.monomial_zero]
    rw [hzero, MvPolynomial.support_zero, Finset.sum_empty]
    dsimp only [pebDesignWeight]
    split_ifs
    · exact h10.symm
    · rfl
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => absurd h h10),
      Finset.sum_singleton, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), one_mul]

private theorem pebDesignEval_one (R : Type) [CommRing R] (G : PebDAG) (d : Nat) :
    pebDesignEval R G d 1 = 1 := by
  have hone : (1 : MvPolynomial (Fin G.numVerts) R) = MvPolynomial.monomial 0 (1 : R) := by
    rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
  rw [hone, pebDesignEval_monomial]
  dsimp only [pebDesignWeight]
  rw [Finsupp.support_zero]
  exact ite_eq_left_iff.mpr fun h => absurd ReachRevPeb.empty h

private theorem support_add_two_single_eq {k : Nat} (m : Fin k →₀ Nat) (i : Fin k) :
    (m + 2 • Finsupp.single i 1).support = (m + Finsupp.single i 1).support := by
  ext v
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  by_cases hvi : i = v
  · subst hvi; simp only [↓reduceIte]; omega
  · simp [hvi]

private theorem pebDesignEval_bool_mul (R : Type) [CommRing R] (G : PebDAG) (d : Nat)
    (P : MvPolynomial (Fin G.numVerts) R) (i : Fin G.numVerts) :
    pebDesignEval R G d (P * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  have hmono : ∀ m : Fin G.numVerts →₀ Nat,
      pebDesignEval R G d
        (MvPolynomial.monomial m (1 : R) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
    intro m
    have hX2 : (MvPolynomial.X i : MvPolynomial (Fin G.numVerts) R) ^ 2 =
        MvPolynomial.monomial (2 • Finsupp.single i 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hX1 : (MvPolynomial.X i : MvPolynomial (Fin G.numVerts) R) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 := by rw [MvPolynomial.X]
    rw [mul_sub, hX2, hX1, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, map_sub, pebDesignEval_monomial, pebDesignEval_monomial,
      support_add_two_single_eq, sub_self]
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m, smul_zero]

private theorem support_add_single_eq_insert {k : Nat} (m : Fin k →₀ Nat) (v : Fin k) :
    (m + Finsupp.single v 1).support = insert v m.support := by
  ext z
  simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hzv : v = z
  · subst hzv; simp
  · simp [hzv, Ne.symm hzv]

private theorem pebDesignEval_source_mul (R : Type) [CommRing R] (G : PebDAG) (d : Nat)
    (s : Fin G.numVerts) (hs : G.parents s = none)
    (P : MvPolynomial (Fin G.numVerts) R) (hbd : polyBdeg id P + 1 ≤ d) :
    pebDesignEval R G d (P * (1 - MvPolynomial.X s)) = 0 := by
  have hmono : ∀ m : Fin G.numVerts →₀ Nat, m.support.card + 1 ≤ d →
      pebDesignEval R G d (MvPolynomial.monomial m (1 : R) * (1 - MvPolynomial.X s)) = 0 := by
    intro m hm_card
    rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, map_sub,
      pebDesignEval_monomial, pebDesignEval_monomial, support_add_single_eq_insert]
    dsimp only [pebDesignWeight]
    have hvs : ValidRevPebStep G d m.support (insert s m.support) := by
      refine ⟨by omega, le_trans (Finset.card_insert_le s m.support) (by omega),
        Or.inl ⟨s, hs, Or.inl rfl⟩⟩
    have hiff := reachRevPeb_iff_of_step hvs
    by_cases hA : ReachRevPeb G d m.support
    · have hB := hiff.mp hA
      rw [ite_eq_left_iff.mpr fun h => absurd hA h,
        ite_eq_left_iff.mpr fun h => absurd hB h, sub_self]
    · have hB : ¬ ReachRevPeb G d (insert s m.support) := fun h => hA (hiff.mpr h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hA,
        ite_eq_right_iff.mpr fun h => absurd h hB, sub_self]
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmc : m.support.card ≤ polyBdeg id P := by
    calc
      m.support.card = monoBdeg (id : Fin G.numVerts → Fin G.numVerts) m := by
        simp [monoBdeg]
      _ ≤ polyBdeg id P := Finset.le_sup (f := monoBdeg (id : Fin G.numVerts → Fin G.numVerts)) hm
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m (by omega), smul_zero]

private theorem pebDesignEval_internal_mul (R : Type) [CommRing R] (G : PebDAG) (d : Nat)
    (v u w : Fin G.numVerts) (hp : G.parents v = some (u, w))
    (P : MvPolynomial (Fin G.numVerts) R) (hbd : polyBdeg id P + 3 ≤ d) :
    pebDesignEval R G d (P * (MvPolynomial.X u * (MvPolynomial.X w * (1 - MvPolynomial.X v)))) = 0 := by
  have hmono : ∀ m : Fin G.numVerts →₀ Nat, m.support.card + 3 ≤ d →
      pebDesignEval R G d
        (MvPolynomial.monomial m (1 : R) *
          (MvPolynomial.X u * (MvPolynomial.X w * (1 - MvPolynomial.X v)))) = 0 := by
    intro m hm_card
    have hstep_eq : (MvPolynomial.X u * (MvPolynomial.X w * (1 - MvPolynomial.X v)) :
          MvPolynomial (Fin G.numVerts) R) =
        MvPolynomial.X u * MvPolynomial.X w -
          MvPolynomial.X u * MvPolynomial.X w * MvPolynomial.X v := by ring
    have h1 : MvPolynomial.monomial m (1 : R) * (MvPolynomial.X u * MvPolynomial.X w) =
        MvPolynomial.monomial (m + Finsupp.single u 1 + Finsupp.single w 1) 1 := by
      rw [← mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    have h2 : MvPolynomial.monomial m (1 : R) * (MvPolynomial.X u * MvPolynomial.X w * MvPolynomial.X v) =
        MvPolynomial.monomial (m + Finsupp.single u 1 + Finsupp.single w 1 + Finsupp.single v 1) 1 := by
      rw [← mul_assoc, h1, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hsupp1 : (m + Finsupp.single u 1 + Finsupp.single w 1).support =
        insert w (insert u m.support) := by
      rw [support_add_single_eq_insert, support_add_single_eq_insert]
    have hsupp2 : (m + Finsupp.single u 1 + Finsupp.single w 1 + Finsupp.single v 1).support =
        insert v (insert w (insert u m.support)) := by
      rw [support_add_single_eq_insert, hsupp1]
    rw [hstep_eq, mul_sub, h1, h2, map_sub,
      pebDesignEval_monomial, pebDesignEval_monomial, hsupp1, hsupp2]
    dsimp only [pebDesignWeight]
    let A := insert w (insert u m.support)
    let B := insert v A
    have hA_le : A.card ≤ m.support.card + 2 := by
      have h1' : A.card ≤ (insert u m.support).card + 1 := Finset.card_insert_le w _
      have h2' : (insert u m.support).card ≤ m.support.card + 1 := Finset.card_insert_le u _
      omega
    have hA_card : A.card ≤ d := by omega
    have hB_card : B.card ≤ d := by
      have h3' : B.card ≤ A.card + 1 := Finset.card_insert_le v A
      omega
    have hvs : ValidRevPebStep G d A B := by
      refine ⟨hA_card, hB_card, Or.inr ⟨v, u, w, hp, Or.inl ⟨?_, ?_, rfl⟩⟩⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self u m.support)
      · exact Finset.mem_insert_self w _
    have hiff := reachRevPeb_iff_of_step hvs
    change (if ReachRevPeb G d A then (1 : R) else 0) -
        (if ReachRevPeb G d B then 1 else 0) = 0
    by_cases hA : ReachRevPeb G d A
    · have hB := hiff.mp hA
      rw [ite_eq_left_iff.mpr fun h => absurd hA h,
        ite_eq_left_iff.mpr fun h => absurd hB h, sub_self]
    · have hB : ¬ ReachRevPeb G d B := fun h => hA (hiff.mpr h)
      rw [ite_eq_right_iff.mpr fun h => absurd h hA,
        ite_eq_right_iff.mpr fun h => absurd h hB, sub_self]
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmc : m.support.card ≤ polyBdeg id P := by
    calc
      m.support.card = monoBdeg (id : Fin G.numVerts → Fin G.numVerts) m := by
        simp [monoBdeg]
      _ ≤ polyBdeg id P := Finset.le_sup (f := monoBdeg (id : Fin G.numVerts → Fin G.numVerts)) hm
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m (by omega), smul_zero]

private theorem pebDesignEval_sink_mul (R : Type) [CommRing R] (G : PebDAG) (d : Nat)
    (hsink : ∀ T, ReachRevPeb G d T → G.sink ∉ T)
    (P : MvPolynomial (Fin G.numVerts) R) :
    pebDesignEval R G d (P * MvPolynomial.X G.sink) = 0 := by
  have hmono : ∀ m : Fin G.numVerts →₀ Nat,
      pebDesignEval R G d (MvPolynomial.monomial m (1 : R) * MvPolynomial.X G.sink) = 0 := by
    intro m
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, pebDesignEval_monomial,
      support_add_single_eq_insert]
    dsimp only [pebDesignWeight]
    have hnot : ¬ ReachRevPeb G d (insert G.sink m.support) := fun hr =>
      hsink _ hr (Finset.mem_insert_self G.sink m.support)
    exact ite_eq_right_iff.mpr fun h => absurd h hnot
  nth_rw 1 [MvPolynomial.as_sum P]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hsc : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsc, smul_mul_assoc, map_smul, hmono m, smul_zero]

private theorem pebVertexClause_bdeg {R : Type} [CommRing R] [Nontrivial R] {G : PebDAG}
    (v : Fin G.numVerts) :
    clausePoly R (pebVertexClause G v) ≠ 0 ∧
      (G.parents v = none → 1 ≤ polyBdeg id (clausePoly R (pebVertexClause G v))) ∧
      (∀ u w, G.parents v = some (u, w) →
        3 ≤ polyBdeg id (clausePoly R (pebVertexClause G v))) := by
  cases hpar : G.parents v with
  | none =>
      have heq := clausePoly_pebVertex_none R hpar
      let μ : Fin G.numVerts →₀ Nat := Finsupp.single v 1
      have hcoeff : (clausePoly R (pebVertexClause G v)).coeff μ = -1 := by
        rw [heq, MvPolynomial.X, ← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
          MvPolynomial.lcoeff_apply, ← MvPolynomial.C_1, MvPolynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h => by
            have := congrArg (fun f : Fin G.numVerts →₀ Nat => f v) h
            simp [μ] at this),
          MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_sub]
      have hmem : μ ∈ (clausePoly R (pebVertexClause G v)).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]; exact neg_ne_zero.mpr one_ne_zero
      refine ⟨fun hz => by rw [hz, MvPolynomial.support_zero] at hmem; simp at hmem,
        fun _ => ?_, fun u w h => by simp at h⟩
      have hsub := Finset.le_sup (f := monoBdeg (id : Fin G.numVerts → Fin G.numVerts)) hmem
      have hm1 : monoBdeg (id : Fin G.numVerts → Fin G.numVerts) μ = 1 := by simp [monoBdeg, μ]
      exact hm1 ▸ hsub
  | some uw =>
      rcases uw with ⟨u, w⟩
      have heq := clausePoly_pebVertex_some R hpar
      have hac := G.acyclic v u w hpar
      have huv : u ≠ v := fun h => by subst h; omega
      have hwv : w ≠ v := fun h => by subst h; omega
      have huw : u ≠ w := G.distinct_parents v u w hpar
      let μ : Fin G.numVerts →₀ Nat :=
        Finsupp.single u 1 + Finsupp.single w 1 + Finsupp.single v 1
      have hpow : MvPolynomial.X u * (MvPolynomial.X w * (1 - MvPolynomial.X v :
            MvPolynomial (Fin G.numVerts) R)) =
          MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single w 1) 1 -
            MvPolynomial.monomial μ 1 := by
        rw [mul_sub, mul_one, mul_sub, ← mul_assoc, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial, mul_one]
      have hcoeff : (clausePoly R (pebVertexClause G v)).coeff μ = -1 := by
        rw [heq, hpow, ← MvPolynomial.lcoeff_apply, map_sub, MvPolynomial.lcoeff_apply,
          MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single u 1 + Finsupp.single w 1 ≠ μ := fun h => by
          have hc := congrArg (fun f : Fin G.numVerts →₀ Nat => f v) h
          simp [μ, huv, hwv] at hc
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
          ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_sub]
      have hmem : μ ∈ (clausePoly R (pebVertexClause G v)).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]; exact neg_ne_zero.mpr one_ne_zero
      refine ⟨fun hz => by rw [hz, MvPolynomial.support_zero] at hmem; simp at hmem,
        fun h => by simp at h, fun u' w' h => ?_⟩
      have hsup : μ.support.card ≤ polyBdeg id (clausePoly R (pebVertexClause G v)) := by
        calc
          μ.support.card = monoBdeg (id : Fin G.numVerts → Fin G.numVerts) μ := by
            simp [monoBdeg]
          _ ≤ polyBdeg id (clausePoly R (pebVertexClause G v)) :=
            Finset.le_sup (f := monoBdeg (id : Fin G.numVerts → Fin G.numVerts)) hmem
      have h3 : μ.support.card = 3 := by
        have hs_eq : μ.support = {u, w, v} := by
          ext z; simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton, μ,
            Finsupp.add_apply, Finsupp.single_apply]
          by_cases h1 : u = z <;> by_cases h2 : w = z <;> by_cases h3 : v = z <;>
            simp [h1, h2, h3, eq_comm]
        rw [hs_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwv]
        · simp [huw, huv]
      omega

/-- **Reversible Pebbling Soundness for `AlgNS_R` Block-Degree (`pebCNF_ns_bdeg_lb`):**
If no `ReachRevPeb G d` trace can pebble `G.sink`, then every static Nullstellensatz refutation
`π` of `pebCNF G` over `[CommRing R] [Nontrivial R]` has block-degree `d < π.bdeg id`. -/
theorem pebCNF_ns_bdeg_lb {R : Type} [CommRing R] [Nontrivial R] (G : PebDAG) (d : Nat)
    (hsink : ∀ T, ReachRevPeb G d T → G.sink ∉ T)
    (π : AlgNSRefutation R ((pebCNF G).map (clausePoly R))) :
    d < π.bdeg id := by
  by_contra hle
  have hdeg : π.bdeg id ≤ d := Nat.le_of_not_gt hle
  let D := pebDesignEval R G d
  let axioms := (pebCNF G).map (clausePoly R)
  have hlen : axioms.length = G.numVerts + 1 := by
    dsimp only [axioms]; rw [List.length_map, pebCNF_length]
  have hbool_zero : ∀ i : Fin G.numVerts,
      D (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 :=
    fun i => pebDesignEval_bool_mul R G d (π.boolPolys i) i
  let xs := (List.finRange G.numVerts).map (pebVertexClause G)
  have hl_xs : xs.length = G.numVerts := by simp [xs]
  have hpeb_len : (xs ++ [pebSinkClause G]).length = G.numVerts + 1 := by
    rw [List.length_append, List.length_singleton, hl_xs]
  let xsAll := xs ++ [pebSinkClause G]
  have hax_zero : ∀ j : Fin axioms.length,
      D ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) = 0 := by
    intro j
    have hj : j.val < G.numVerts + 1 := by rw [← hlen]; exact j.isLt
    have hj_peb : j.val < xsAll.length := by rw [hpeb_len]; exact hj
    set p := π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
    have hax_def : axioms = xsAll.map (clausePoly R) := rfl
    have hget : axioms[j.val] = clausePoly R (xsAll[j.val]'hj_peb) := by
      simp only [hax_def, List.getElem_map]
    change D (p * axioms[j.val]) = 0
    by_cases hj_last : j.val = G.numVerts
    · have hcl : xsAll[j.val]'hj_peb = pebSinkClause G := by
        dsimp only [xsAll]
        rw [List.getElem_append_right (by rw [hl_xs]; omega)]
        simp [hj_last, hl_xs]
      rw [hget, hcl, clausePoly_pebSink]
      exact pebDesignEval_sink_mul R G d hsink p
    · have hj_lt : j.val < G.numVerts := by omega
      let v : Fin G.numVerts := ⟨j.val, hj_lt⟩
      have hcl : xsAll[j.val]'hj_peb = pebVertexClause G v := by
        dsimp only [xsAll]
        rw [List.getElem_append_left (by rw [hl_xs]; exact hj_lt)]
        simp [xs, v]
      rw [hget, hcl]
      by_cases hp0 : p = 0
      · rw [hp0, zero_mul, map_zero]
      · obtain ⟨hne, hnone, hsome⟩ := pebVertexClause_bdeg (R := R) v
        have hax_ne : axioms[j.val] ≠ 0 := by rw [hget, hcl]; exact hne
        have hterm : polyBdeg id p + polyBdeg id axioms[j.val] ≤ π.bdeg id := by
          have hsup : (if p = 0 ∨ axioms[j.val] = 0 then 0
              else polyBdeg id p + polyBdeg id axioms[j.val]) ≤ π.bdeg id := by
            dsimp only [AlgNSRefutation.bdeg]
            refine le_trans (Finset.le_sup (f := fun k : Fin axioms.length =>
              if (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) = 0 ∨ axioms[k.val] = 0
              then 0
              else polyBdeg id (π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt)) +
                polyBdeg id axioms[k.val]) (Finset.mem_univ j)) (le_max_left _ _)
          rwa [ite_eq_right_iff.mpr (fun h => by rcases h with h | h <;> contradiction)] at hsup
        cases hpar : G.parents v with
        | none =>
            have h1 : 1 ≤ polyBdeg id axioms[j.val] := by
              rw [hget, hcl]; exact hnone hpar
            rw [clausePoly_pebVertex_none R hpar]
            exact pebDesignEval_source_mul R G d v hpar p (by omega)
        | some uw =>
            rcases uw with ⟨u, w⟩
            have h3 : 3 ≤ polyBdeg id axioms[j.val] := by
              rw [hget, hcl]; exact hsome u w hpar
            rw [clausePoly_pebVertex_some R hpar]
            exact pebDesignEval_internal_mul R G d v u w hpar p (by omega)
  have hzero : (1 : R) = 0 := by
    calc
      (1 : R) = D 1 := (pebDesignEval_one R G d).symm
      _ = D ((∑ j : Fin axioms.length,
            (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val]) +
            ∑ i : Fin G.numVerts, π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
            rw [π.sum_eq_one]
      _ = (∑ j : Fin axioms.length,
            D ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axioms[j.val])) +
            ∑ i : Fin G.numVerts,
              D (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
            rw [map_add, map_sum, map_sum]
      _ = 0 := by simp only [hax_zero, hbool_zero, Finset.sum_const_zero, add_zero]
  exact one_ne_zero hzero

/-! ## Section 2: Pyramid Reversible Pebbling Lower Bound & Exponential `AlgNS_F` Size LB -/

/-- Vertex of `pyrPebDAG h hh` at row `r < h` and column `c ≤ r`. -/
def pyrVert (h : Nat) (hh : 1 ≤ h) (r c : Nat) (hr : r < h) (hc : c ≤ r) : Fin (tri h) :=
  ⟨tri h - 1 - (tri r + c), by
    have htri : tri r + c < tri h := by
      have hsucc : tri (r + 1) = tri r + (r + 1) := tri_succ r
      have hmono : tri (r + 1) ≤ tri h := tri_mono hr
      omega
    have hpos : 1 ≤ tri h := tri_pos hh
    omega⟩

private theorem tri_add_col_lt {r c : Nat} (hc : c ≤ r) : tri r + c < tri (r + 1) := by
  rw [tri_succ]; omega

private theorem pyrVert_eq_iff {h : Nat} {hh : 1 ≤ h} {r₁ c₁ r₂ c₂ : Nat}
    {hr₁ : r₁ < h} {hc₁ : c₁ ≤ r₁} {hr₂ : r₂ < h} {hc₂ : c₂ ≤ r₂} :
    pyrVert h hh r₁ c₁ hr₁ hc₁ = pyrVert h hh r₂ c₂ hr₂ hc₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  constructor
  · intro heq
    have hv := congrArg Fin.val heq
    dsimp only [pyrVert] at hv
    have h1 : tri r₁ + c₁ < tri h := lt_of_lt_of_le (tri_add_col_lt hc₁) (tri_mono hr₁)
    have h2 : tri r₂ + c₂ < tri h := lt_of_lt_of_le (tri_add_col_lt hc₂) (tri_mono hr₂)
    have hsum : tri r₁ + c₁ = tri r₂ + c₂ := by omega
    have hreq : r₁ = r₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := lt_of_lt_of_le (tri_add_col_lt hc₁) (tri_mono hlt)
        omega
      · have := lt_of_lt_of_le (tri_add_col_lt hc₂) (tri_mono hgt)
        omega
    subst hreq
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem pyrVert_zero (h : Nat) (hh : 1 ≤ h) :
    pyrVert h hh 0 0 hh (Nat.le_refl 0) = (pyrPebDAG h hh).sink := by
  ext; simp [pyrVert, pyrPebDAG, tri]

private theorem pyrParents_pyrVert {h : Nat} {hh : 1 ≤ h} {r c : Nat}
    (hr : r < h) (hc : c ≤ r) :
    (pyrPebDAG h hh).parents (pyrVert h hh r c hr hc) =
      if hlt : r + 1 < h then
        some (pyrVert h hh (r + 1) c hlt (by omega),
              pyrVert h hh (r + 1) (c + 1) hlt (by omega))
      else none := by
  have hpos : 1 ≤ tri h := tri_pos hh
  have hlt_tri : tri r + c < tri h := lt_of_lt_of_le (tri_add_col_lt hc) (tri_mono hr)
  have hp_eq : tri h - 1 - (pyrVert h hh r c hr hc).val = tri r + c := by
    dsimp only [pyrVert]; omega
  have hcoord : ∀ (hp : tri h - 1 - (pyrVert h hh r c hr hc).val < tri h),
      (pyrCoords h (tri h - 1 - (pyrVert h hh r c hr hc).val) hp).val.1 = r ∧
      (pyrCoords h (tri h - 1 - (pyrVert h hh r c hr hc).val) hp).val.2 = c := by
    intro hp
    set dec := pyrCoords h (tri h - 1 - (pyrVert h hh r c hr hc).val) hp
    have hdec_eq : tri dec.val.1 + dec.val.2 = tri r + c := by rw [dec.2.2.2, hp_eq]
    have hr_dec : dec.val.1 = r := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have := lt_of_lt_of_le (tri_add_col_lt dec.2.2.1) (tri_mono h1); omega
      · have := lt_of_lt_of_le (tri_add_col_lt hc) (tri_mono h2); omega
    have hc_dec : dec.val.2 = c := by rw [hr_dec] at hdec_eq; omega
    exact ⟨hr_dec, hc_dec⟩
  dsimp only [pyrPebDAG, pyrParents]
  split_ifs with h1 h2
  · have hc' := hcoord (by dsimp only [pyrVert]; omega)
    congr 1
    ext <;>
    · have hc1 := hc'.1
      have hc2 := hc'.2
      dsimp only [pyrVert] at hc1 hc2 ⊢
      rw [hc1, hc2]
  · have hc' := hcoord (by dsimp only [pyrVert]; omega); omega
  · have hc' := hcoord (by dsimp only [pyrVert]; omega); omega
  · rfl

/-- Existence of a path from `(r, c)` down `k` steps to row `h - 1` (`k + r = h - 1`) avoiding
vertex set `S` in `pyrPebDAG h hh`. -/
def OpenToBase (h : Nat) (hh : 1 ≤ h) (S : Finset (Fin (tri h))) :
    (k r c : Nat) → k + r < h → c ≤ r → Prop
  | 0, r, c, hr, hc => pyrVert h hh r c (by omega) hc ∉ S
  | k + 1, r, c, hkr, hc =>
      pyrVert h hh r c (by omega) hc ∉ S ∧
      (OpenToBase h hh S k (r + 1) c (by omega) (by omega) ∨
       OpenToBase h hh S k (r + 1) (c + 1) (by omega) (by omega))

private theorem openToBase_mono {h : Nat} {hh : 1 ≤ h} {S₁ S₂ : Finset (Fin (tri h))}
    (hsub : S₁ ⊆ S₂) :
    ∀ k r c (hkr : k + r < h) (hc : c ≤ r),
      OpenToBase h hh S₂ k r c hkr hc → OpenToBase h hh S₁ k r c hkr hc := by
  intro k
  induction k with
  | zero => intro r c hkr hc ho hn; exact ho (hsub hn)
  | succ k ih =>
      intro r c hkr hc ⟨hn, hchild⟩
      refine ⟨fun hm => hn (hsub hm), ?_⟩
      rcases hchild with hL | hR
      · exact Or.inl (ih (r + 1) c (by omega) (by omega) hL)
      · exact Or.inr (ih (r + 1) (c + 1) (by omega) (by omega) hR)

private theorem openToBase_place_internal {h : Nat} {hh : 1 ≤ h} {S : Finset (Fin (tri h))}
    {v u w : Fin (tri h)} (hp : (pyrPebDAG h hh).parents v = some (u, w))
    (hu : u ∈ S) (hw : w ∈ S) :
    ∀ k r c (hkr : k + r < h) (_heq_base : k + r = h - 1) (hc : c ≤ r),
      OpenToBase h hh S k r c hkr hc → OpenToBase h hh (insert v S) k r c hkr hc := by
  intro k
  induction k with
  | zero =>
      intro r c hkr heq_base hc ho
      dsimp only [OpenToBase]
      intro hm
      rcases Finset.mem_insert.mp hm with heq | hmS
      · have hpar := pyrParents_pyrVert (h := h) (hh := hh) (by omega : r < h) hc
        have hveq : pyrVert h hh r c (by omega) hc = v := heq
        have hp' : (pyrPebDAG h hh).parents (pyrVert h hh r c (by omega) hc) = some (u, w) := by
          dsimp only [pyrPebDAG] at hp ⊢
          rw [hveq]; exact hp
        rw [hp'] at hpar
        have hnot_lt : ¬ (r + 1 < h) := by omega
        simp only [hnot_lt, ↓reduceDIte] at hpar
        cases hpar
      · exact ho hmS
  | succ k ih =>
      intro r c hkr heq_base hc ⟨hn, hchild⟩
      dsimp only [OpenToBase]
      refine ⟨?_, ?_⟩
      · intro hm
        rcases Finset.mem_insert.mp hm with heq | hmS
        · have hpar := pyrParents_pyrVert (h := h) (hh := hh) (by omega : r < h) hc
          have hveq : pyrVert h hh r c (by omega) hc = v := heq
          have hp' : (pyrPebDAG h hh).parents (pyrVert h hh r c (by omega) hc) = some (u, w) := by
            dsimp only [pyrPebDAG] at hp ⊢
            rw [hveq]; exact hp
          rw [hp'] at hpar
          have hlt : r + 1 < h := by omega
          simp only [hlt, ↓reduceDIte] at hpar
          injection hpar with hpair
          have hu_eq : u = pyrVert h hh (r + 1) c hlt (by omega) := congrArg Prod.fst hpair
          have hw_eq : w = pyrVert h hh (r + 1) (c + 1) hlt (by omega) := congrArg Prod.snd hpair
          rcases hchild with hL | hR
          · cases k with
            | zero => exact hL (hu_eq ▸ hu)
            | succ k' => exact hL.1 (hu_eq ▸ hu)
          · cases k with
            | zero => exact hR (hw_eq ▸ hw)
            | succ k' => exact hR.1 (hw_eq ▸ hw)
        · exact hn hmS
      · rcases hchild with hL | hR
        · exact Or.inl (ih (r + 1) c (by omega) (by omega) (by omega) hL)
        · exact Or.inr (ih (r + 1) (c + 1) (by omega) (by omega) (by omega) hR)

private theorem openToBase_exists_path_fin {h : Nat} {hh : 1 ≤ h} (S : Finset (Fin (tri h))) :
    ∀ k r c (hkr : k + r < h) (hc : c ≤ r),
      OpenToBase h hh S k r c hkr hc →
      ∃ cols : Nat → Nat,
        cols r = c ∧
        (∀ j, r ≤ j → j < r + k → cols (j + 1) = cols j ∨ cols (j + 1) = cols j + 1) ∧
        (∀ j, r ≤ j → j ≤ r + k →
          ∃ (hj : j < h) (hcj : cols j ≤ j), pyrVert h hh j (cols j) hj hcj ∉ S) := by
  intro k
  induction k with
  | zero =>
      intro r c hkr hc ho
      refine ⟨fun _ => c, rfl, fun j h1 h2 => by omega, fun j h1 h2 => ?_⟩
      have hj_eq : j = r := by omega
      subst hj_eq
      exact ⟨by omega, hc, ho⟩
  | succ k ih =>
      intro r c hkr hc ⟨hn, hchild⟩
      rcases hchild with hL | hR
      · obtain ⟨cols, hcr, hstep, hmem⟩ := ih (r + 1) c (by omega) (by omega) hL
        let cols' (j : Nat) : Nat := if j = r then c else cols j
        refine ⟨cols', by simp [cols'], fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
        · by_cases hjr : j = r
          · subst hjr; simp [cols', hcr]
          · have h1' : r + 1 ≤ j := by omega
            have h2' : j + 1 ≠ r := by omega
            simp only [cols', hjr, h2', ↓reduceIte]
            exact hstep j h1' (by omega)
        · by_cases hjr : j = r
          · subst hjr; simp only [cols', ↓reduceIte]; exact ⟨by omega, hc, hn⟩
          · simp only [cols', hjr, ↓reduceIte]
            exact hmem j (by omega) (by omega)
      · obtain ⟨cols, hcr, hstep, hmem⟩ := ih (r + 1) (c + 1) (by omega) (by omega) hR
        let cols' (j : Nat) : Nat := if j = r then c else cols j
        refine ⟨cols', by simp [cols'], fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
        · by_cases hjr : j = r
          · subst hjr; simp [cols', hcr]
          · have h1' : r + 1 ≤ j := by omega
            have h2' : j + 1 ≠ r := by omega
            simp only [cols', hjr, h2', ↓reduceIte]
            exact hstep j h1' (by omega)
        · by_cases hjr : j = r
          · subst hjr; simp only [cols', ↓reduceIte]; exact ⟨by omega, hc, hn⟩
          · simp only [cols', hjr, ↓reduceIte]
            exact hmem j (by omega) (by omega)

private theorem openToBase_cast {h : Nat} {hh : 1 ≤ h} {S : Finset (Fin (tri h))}
    {k r c c' : Nat} {hkr hkr' : k + r < h} {hc : c ≤ r} {hc' : c' ≤ r}
    (heq : c = c') (ho : OpenToBase h hh S k r c hkr hc) :
    OpenToBase h hh S k r c' hkr' hc' := by
  subst heq; exact ho

private theorem openToBase_of_path {h : Nat} {hh : 1 ≤ h} {S : Finset (Fin (tri h))}
    (cols : Nat → Nat) :
    ∀ k r (hkr : k + r < h) (hc : cols r ≤ r),
      (∀ j, r ≤ j → j < r + k → cols (j + 1) = cols j ∨ cols (j + 1) = cols j + 1) →
      (∀ j, r ≤ j → j ≤ r + k →
        ∃ (hj : j < h) (hcj : cols j ≤ j), pyrVert h hh j (cols j) hj hcj ∉ S) →
      OpenToBase h hh S k r (cols r) hkr hc := by
  intro k
  induction k with
  | zero =>
      intro r hkr hc _ hmem
      obtain ⟨hj, hcj, hn⟩ := hmem r le_rfl (by omega)
      exact hn
  | succ k ih =>
      intro r hkr hc hstep hmem
      obtain ⟨hj, hcj, hn⟩ := hmem r le_rfl (by omega)
      refine ⟨hn, ?_⟩
      have hst := hstep r le_rfl (by omega)
      have hc1 : cols (r + 1) ≤ r + 1 := by omega
      have hrec := ih (r + 1) (by omega) hc1 (fun j h1 h2 => hstep j (by omega) (by omega))
        (fun j h1 h2 => hmem j (by omega) (by omega))
      rcases hst with hL | hR
      · exact Or.inl (openToBase_cast hL hrec)
      · exact Or.inr (openToBase_cast hR hrec)

private theorem pyrRay_card_witness {h : Nat} {hh : 1 ≤ h} (T : Finset (Fin (tri h)))
    (cBase : Nat) (hcBase : cBase ≤ h - 1)
    (hclosed : ¬ OpenToBase h hh T (h - 1) 0 0 (by omega) (Nat.zero_le 0))
    (hopen : OpenToBase h hh (T.erase (pyrVert h hh (h - 1) cBase (by omega) hcBase))
      (h - 1) 0 0 (by omega) (Nat.zero_le 0)) :
    h ≤ T.card := by
  let b := pyrVert h hh (h - 1) cBase (by omega) hcBase
  obtain ⟨cols, hcol0, hstep, hmem⟩ := openToBase_exists_path_fin (T.erase b) (h - 1) 0 0
    (by omega) (Nat.zero_le 0) hopen
  have hcol_le : ∀ j, j < h → cols j ≤ j := fun j hj => by
    obtain ⟨_, hcj, _⟩ := hmem j (Nat.zero_le j) (by omega)
    exact hcj
  have hpath_not_T : ∀ j (hj : j < h), j < h - 1 →
      ∃ hcj : cols j ≤ j, pyrVert h hh j (cols j) hj hcj ∉ T := by
    intro j hj hj_lt
    obtain ⟨hj', hcj, hnot⟩ := hmem j (Nat.zero_le j) (by omega)
    refine ⟨hcj, fun hm => hnot (Finset.mem_erase.mpr ⟨?_, hm⟩)⟩
    intro heq
    have hrc := (pyrVert_eq_iff (hh := hh)).mp heq
    omega
  have hb_mem : b ∈ T := by
    by_contra hb_nmem
    apply hclosed
    have her : T.erase (pyrVert h hh (h - 1) cBase (by omega) hcBase) = T :=
      Finset.erase_eq_self.mpr hb_nmem
    rwa [her] at hopen
  have hmono_cols : ∀ a b_r, a ≤ b_r → b_r < h →
      cols a ≤ cols b_r ∧ cols b_r + a ≤ cols a + b_r := by
    intro a b_r hab hbh
    induction b_r with
    | zero =>
        have ha : a = 0 := by omega
        subst ha; exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
        by_cases hak : a = k + 1
        · subst hak; exact ⟨le_rfl, le_rfl⟩
        · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
          have hst := hstep k (Nat.zero_le k) (by omega)
          omega
  let rayCol (r k : Nat) : Nat :=
    if cols (r + 1) = cols r then cols r + (k - r) else cols r
  have rayCol_le : ∀ r k, r < h - 1 → r + 1 ≤ k → k < h → rayCol r k ≤ k := fun r k hr h1 h2 => by
    dsimp only [rayCol]
    have hc_r := hcol_le r (by omega)
    split_ifs <;> omega
  let ray (r : Nat) : Finset (Fin (tri h)) :=
    if hr : r < h - 1 then
      (Finset.Icc (r + 1) (h - 1)).attach.image fun k =>
        pyrVert h hh k.val (rayCol r k.val)
          (by have := k.prop; simp only [Finset.mem_Icc] at this; omega)
          (rayCol_le r k.val hr
            (by have := k.prop; simp only [Finset.mem_Icc] at this; exact this.1)
            (by have := k.prop; simp only [Finset.mem_Icc] at this; omega))
    else if r = h - 1 then {b} else ∅
  have hdisj : ∀ r₁ r₂, r₁ < r₂ → r₂ < h → Disjoint (ray r₁) (ray r₂) := by
    intro r₁ r₂ hr12 hr2h
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hr1_lt : r₁ < h - 1 := by omega
    simp only [ray, hr1_lt, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_Icc] at hv1
    rcases hv1 with ⟨k₁, hk1, rfl⟩
    by_cases hr2_lt : r₂ < h - 1
    · simp only [ray, hr2_lt, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Icc] at hv2
      rcases hv2 with ⟨k₂, hk2, heq⟩
      obtain ⟨rfl, hc_eq⟩ := (pyrVert_eq_iff (hh := hh)).mp heq
      dsimp only [rayCol] at hc_eq
      obtain ⟨hcm, hdm⟩ := hmono_cols (r₁ + 1) r₂ (by omega) hr2h
      have hst1 := hstep r₁ (Nat.zero_le r₁) (by omega)
      by_cases hdir1 : cols (r₁ + 1) = cols r₁
      · simp only [hdir1, ↓reduceIte] at hc_eq
        split_ifs at hc_eq with hdir2
        · omega
        · omega
      · have hdir1' : cols (r₁ + 1) = cols r₁ + 1 := by omega
        simp only [hdir1, ↓reduceIte] at hc_eq
        split_ifs at hc_eq with hdir2
        · omega
        · omega
    · have hr2_eq : r₂ = h - 1 := by omega
      dsimp only [ray] at hv2
      simp only [hr2_lt, ↓reduceDIte] at hv2
      simp only [hr2_eq, ↓reduceIte, Finset.mem_singleton] at hv2
      obtain ⟨hk_eq, hc_eq⟩ := (pyrVert_eq_iff (hh := hh)).mp hv2
      dsimp only [rayCol] at hc_eq
      obtain ⟨hcm, hdm⟩ := hmono_cols (r₁ + 1) (h - 1) (by omega) (by omega)
      have hst1 := hstep r₁ (Nat.zero_le r₁) (by omega)
      have hcol_last : cols (h - 1) = cBase := by
        obtain ⟨_, hcj, hnot⟩ := hmem (h - 1) (Nat.zero_le _) (by omega)
        by_contra hne
        have hn' : pyrVert h hh (h - 1) (cols (h - 1)) (by omega) hcj ∉ T := fun hm =>
          hnot (Finset.mem_erase.mpr ⟨fun he => hne ((pyrVert_eq_iff (hh := hh)).mp he).2, hm⟩)
        apply hclosed
        refine openToBase_cast hcol0 (openToBase_of_path cols (h - 1) 0 (by omega)
          (by omega : cols 0 ≤ 0) (fun j h1 h2 => hstep j h1 h2) fun j h1 h2 => ?_)
        by_cases hj_last : j = h - 1
        · subst hj_last; exact ⟨by omega, hcj, hn'⟩
        · obtain ⟨hcj', hnT⟩ := hpath_not_T j (by omega) (by omega)
          exact ⟨by omega, hcj', hnT⟩
      by_cases hdir1 : cols (r₁ + 1) = cols r₁
      · simp only [hdir1, ↓reduceIte] at hc_eq
        omega
      · have hdir1' : cols (r₁ + 1) = cols r₁ + 1 := by omega
        simp only [hdir1, ↓reduceIte] at hc_eq
        omega
  have hmeet : ∀ r < h, (ray r ∩ T).Nonempty := by
    intro r hr
    by_cases hr_lt : r < h - 1
    · by_contra hdisjT
      rw [Finset.not_nonempty_iff_eq_empty] at hdisjT
      apply hclosed
      let branchCols (j : Nat) : Nat := if j ≤ r then cols j else rayCol r j
      have hbc0 : branchCols 0 = 0 := by simp [branchCols, hcol0]
      refine openToBase_cast hbc0 (openToBase_of_path branchCols (h - 1) 0 (by omega)
        (by omega : branchCols 0 ≤ 0) ?_ ?_)
      · intro j _ hj
        dsimp only [branchCols]
        by_cases hjr : j < r
        · have hj1 : j + 1 ≤ r := by omega
          simp only [show j ≤ r by omega, hj1, ↓reduceIte]
          exact hstep j (Nat.zero_le j) (by omega)
        · by_cases hjeq : j = r
          · subst hjeq
            have hnot : ¬ j + 1 ≤ j := by omega
            simp only [le_rfl, hnot, ↓reduceIte, rayCol]
            split_ifs with hdir
            · right; omega
            · left; exact rfl
          · have hj0 : ¬ j ≤ r := by omega
            have hj1 : ¬ j + 1 ≤ r := by omega
            simp only [hj0, hj1, ↓reduceIte, rayCol]
            split_ifs <;> omega
      · intro j _ hj
        dsimp only [branchCols]
        by_cases hjr : j ≤ r
        · simp only [hjr, ↓reduceIte]
          obtain ⟨hcj, hnT⟩ := hpath_not_T j (by omega) (by omega)
          exact ⟨by omega, hcj, hnT⟩
        · have hj1 : r + 1 ≤ j := by omega
          have hjh : j < h := by omega
          have hcj := rayCol_le r j hr_lt hj1 hjh
          have hbc_eq : (if j ≤ r then cols j else rayCol r j) = rayCol r j :=
            ite_eq_right_iff.mpr fun h => absurd h hjr
          have hcj' : (if j ≤ r then cols j else rayCol r j) ≤ j := by
            rw [hbc_eq]; exact hcj
          refine ⟨hjh, hcj', fun hm => ?_⟩
          have hvc : pyrVert h hh j (if j ≤ r then cols j else rayCol r j) hjh hcj' =
              pyrVert h hh j (rayCol r j) hjh hcj := by
            ext; dsimp only [pyrVert]; rw [hbc_eq]
          have hin : pyrVert h hh j (rayCol r j) hjh hcj ∈ ray r ∩ T := by
            refine Finset.mem_inter.mpr ⟨?_, hvc ▸ hm⟩
            simp only [ray, hr_lt, ↓reduceDIte, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists, Finset.mem_Icc]
            exact ⟨j, ⟨hj1, by omega⟩, rfl⟩
          rw [hdisjT] at hin
          simp at hin
    · have hreq : r = h - 1 := by omega
      refine ⟨b, Finset.mem_inter.mpr ⟨?_, hb_mem⟩⟩
      dsimp only [ray]
      simp only [hr_lt, ↓reduceDIte]
      simp only [hreq, ↓reduceIte, Finset.mem_singleton]
  have hmap : ∀ r ∈ Finset.range h, ∃ v ∈ T, v ∈ ray r := fun r hr => by
    obtain ⟨v, hv⟩ := hmeet r (Finset.mem_range.mp hr)
    exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
  choose f hfT hfray using hmap
  have hf_inj : Set.InjOn (fun r => if hr : r ∈ Finset.range h then f r hr else b)
      (Finset.range h : Set Nat) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have hr1 : r₁ ∈ Finset.range h := Finset.mem_coe.mp hr₁
    have hr2 : r₂ ∈ Finset.range h := Finset.mem_coe.mp hr₂
    simp only [hr1, hr2, ↓reduceDIte] at heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hd := hdisj r₁ r₂ hlt (Finset.mem_range.mp hr2)
      exact Finset.disjoint_left.mp hd (hfray r₁ hr1) (heq ▸ hfray r₂ hr2)
    · have hd := hdisj r₂ r₁ hgt (Finset.mem_range.mp hr1)
      exact Finset.disjoint_left.mp hd (hfray r₂ hr2) (heq.symm ▸ hfray r₁ hr1)
  have hsub : (Finset.range h).attach.image (fun r => f r.val r.prop) ⊆ T := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
    exact hfT r.val r.prop
  have hcard_img : ((Finset.range h).attach.image (fun r => f r.val r.prop)).card =
      (Finset.range h).attach.card := by
    refine Finset.card_image_of_injOn fun r₁ _ r₂ _ heq => ?_
    ext
    exact hf_inj r₁.prop r₂.prop (by simpa [r₁.prop, r₂.prop] using heq)
  rw [Finset.card_attach, Finset.card_range] at hcard_img
  exact le_trans (le_of_eq hcard_img.symm) (Finset.card_le_card hsub)

private theorem pyrPeb_openToBase_invariant {h q : Nat} (hh : 1 ≤ h) (hq : q < h) :
    ∀ T : Finset (Fin (tri h)), ReachRevPeb (pyrPebDAG h hh) q T →
      OpenToBase h hh T (h - 1) 0 0 (by omega) (Nat.zero_le 0) := by
  intro T hT
  refine ReachRevPeb.rec (motive := fun T _ =>
      OpenToBase h hh T (h - 1) 0 0 (by omega) (Nat.zero_le 0)) ?_ ?_ hT
  · refine openToBase_of_path (fun _ => 0) (h - 1) 0 (by omega) (Nat.zero_le 0)
      (fun _ _ _ => Or.inl rfl) (fun j _ hj => ⟨by omega, Nat.zero_le j, Finset.notMem_empty _⟩)
  · intro A B hA hs ih
    dsimp only [pyrPebDAG] at A B hs
    rcases hs with ⟨_, hBcard, ⟨s, hs_par, rfl | rfl⟩ | ⟨v, u, w, hp, ⟨hu, hw, rfl⟩ | ⟨_, _, rfl⟩⟩⟩
    · by_contra hnot
      have hopen_er : OpenToBase h hh ((insert s A).erase s) (h - 1) 0 0
          (by omega) (Nat.zero_le 0) :=
        openToBase_mono (h := h) (hh := hh) (Finset.erase_insert_subset s A)
          (h - 1) 0 0 (by omega) (Nat.zero_le 0) ih
      have hpos : 1 ≤ tri h := tri_pos hh
      let p := tri h - 1 - s.val
      have hp_lt : p < tri h := by omega
      set dec := pyrCoords h p hp_lt
      have hr_eq : dec.val.1 = h - 1 := by
        have hpar := pyrParents_pyrVert (h := h) (hh := hh) dec.2.1 dec.2.2.1
        dsimp only [pyrPebDAG] at hpar hs_par
        have hs_eq : pyrVert h hh dec.val.1 dec.val.2 dec.2.1 dec.2.2.1 = s := by
          ext; dsimp only [pyrVert]; rw [dec.2.2.2]; omega
        rw [hs_eq, hs_par] at hpar
        by_contra hne
        have hlt : dec.val.1 + 1 < h := by have := dec.2.1; omega
        simp only [hlt, ↓reduceDIte] at hpar
        cases hpar
      have hc_le : dec.val.2 ≤ h - 1 := hr_eq ▸ dec.2.2.1
      have hs_vert : s = pyrVert h hh (h - 1) dec.val.2 (by omega) hc_le := by
        ext; dsimp only [pyrVert]; rw [← hr_eq, dec.2.2.2]; omega
      have hopen_er' : OpenToBase h hh
          ((insert s A).erase (pyrVert h hh (h - 1) dec.val.2 (by omega) hc_le))
          (h - 1) 0 0 (by omega) (Nat.zero_le 0) := by
        rwa [← hs_vert]
      have hcard_ge := pyrRay_card_witness (insert s A) dec.val.2 hc_le hnot hopen_er'
      omega
    · exact openToBase_mono (h := h) (hh := hh) (Finset.subset_insert s B)
        (h - 1) 0 0 (by omega) (Nat.zero_le 0) ih
    · exact openToBase_place_internal hp hu hw (h - 1) 0 0 (by omega) (by omega) (Nat.zero_le 0) ih
    · exact openToBase_mono (h := h) (hh := hh) (Finset.subset_insert v B)
        (h - 1) 0 0 (by omega) (Nat.zero_le 0) ih

/-- **Pyramid Reversible-Pebbling Lower Bound (`pyrPeb_revPeb_lower_bound`):**
No `ValidRevPebStep (pyrPebDAG h hh) q` sequence with `q < h` pebbles can ever place a pebble on
the apex `(pyrPebDAG h hh).sink`. -/
theorem pyrPeb_revPeb_lower_bound (h q : Nat) (hh : 1 ≤ h) (hq : q < h) :
    ∀ T : Finset (Fin (tri h)), ReachRevPeb (pyrPebDAG h hh) q T → (pyrPebDAG h hh).sink ∉ T := by
  intro T hT
  have hopen := pyrPeb_openToBase_invariant hh hq T hT
  rw [← pyrVert_zero h hh]
  cases hk : h - 1 with
  | zero =>
      have heq1 : h = 1 := by omega
      subst heq1
      have hopen0 : OpenToBase 1 hh T 0 0 0 (by omega) (Nat.zero_le 0) := by
        simpa [hk] using hopen
      exact hopen0
  | succ k' =>
      have hopen' : OpenToBase h hh T (k' + 1) 0 0 (by omega) (Nat.zero_le 0) := by
        simpa [hk] using hopen
      exact hopen'.1

/-- Every `AlgNS_R` refutation of the plain pyramid pebbling CNF `pebCNF (pyrPebDAG h hh)` has
block-degree at least `h` over any `[CommRing R] [Nontrivial R]`. -/
theorem pyrPeb_ns_bdeg_lb (R : Type) [CommRing R] [Nontrivial R] (h : Nat) (hh : 1 ≤ h)
    (π : AlgNSRefutation R ((pebCNF (pyrPebDAG h hh)).map (clausePoly R))) :
    h ≤ π.bdeg id := by
  have hlt := pebCNF_ns_bdeg_lb (pyrPebDAG h hh) (h - 1)
    (pyrPeb_revPeb_lower_bound h (h - 1) hh (Nat.sub_lt hh Nat.zero_lt_one)) π
  omega

/-- Block-lifted pyramid pebbling contradiction `pyrLiftCNF h hh` over `2 * tri h + tri h` variables
(`BCIP 2002` / block-lifting instantiation). -/
def pyrLiftCNF (h : Nat) (hh : 1 ≤ h) : CNF (2 * tri h + tri h) :=
  blockLiftCNF (id : Fin (tri h) → Fin (tri h)) (pebCNF (pyrPebDAG h hh))

/-- `pyrLiftCNF h hh` is unsatisfiable for every `h ≥ 1`. -/
theorem pyrLiftCNF_unsat (h : Nat) (hh : 1 ≤ h) : CNF.Unsatisfiable (pyrLiftCNF h hh) :=
  (blockLiftCNF_unsat_iff (id : Fin (tri h) → Fin (tri h)) (pebCNF (pyrPebDAG h hh))).mpr
    (pebCNF_unsat (pyrPebDAG h hh))

/-- Every clause of `blockLiftCNF id (pebCNF G)` has length at most `6`. -/
theorem blockLiftPeb_clause_length_le_6 (G : PebDAG)
    {c' : Clause (2 * G.numVerts + G.numVerts)}
    (hc' : c' ∈ blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)) :
    c'.length ≤ 6 := by
  simp only [blockLiftCNF, List.mem_flatMap] at hc'
  rcases hc' with ⟨c, hc, hc'_mem⟩
  have hlen := blockLiftClause_clause_length (id : Fin G.numVerts → Fin G.numVerts) c hc'_mem
  have hw := blockWidth_pebCNF_le_3 G hc
  have hcl := pebCNF_clause_length_le_3 hc
  omega

/-- `blockLiftCNF id (pebCNF G)` has width at most `6` and linear clause count `≤ 8 * (G.numVerts + 1)`. -/
theorem blockLiftPeb_width_and_size (G : PebDAG) :
    cnfWidth (blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)) ≤ 6 ∧
    (blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)).length ≤ 8 * (G.numVerts + 1) ∧
    cnfSize (blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)) ≤
      56 * (G.numVerts + 1) := by
  let L := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
  have hwid : cnfWidth L ≤ 6 := by
    apply cnfWidth_le_of_all
    intro c hc
    exact le_trans (clauseWidth_le_length c) (blockLiftPeb_clause_length_le_6 G hc)
  have hlen_map : ∀ c ∈ pebCNF G,
      (blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) c).length ≤ 8 := fun c hc => by
    rw [blockLiftClause_length]
    have hw := blockWidth_pebCNF_le_3 G hc
    exact le_trans (Nat.pow_le_pow_right (by decide) hw) (by decide)
  have hflat : ∀ (xs : CNF G.numVerts),
      (∀ c ∈ xs, (blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) c).length ≤ 8) →
      (xs.flatMap (blockLiftClause (id : Fin G.numVerts → Fin G.numVerts))).length ≤ 8 * xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hx := hxs x List.mem_cons_self
        have hr := ih fun c hc => hxs c (List.mem_cons_of_mem _ hc)
        omega
  have hL_len : L.length ≤ 8 * (G.numVerts + 1) := by
    have h := hflat (pebCNF G) hlen_map
    rwa [pebCNF_length] at h
  have hwid7 : ∀ c ∈ L, c.length + 1 ≤ 7 := fun c hc => by
    have := blockLiftPeb_clause_length_le_6 G hc; omega
  have hsz := cnfSize_le 7 L hwid7
  refine ⟨hwid, hL_len, le_trans hsz (by omega)⟩

/-- `pyrLiftCNF h hh` has width at most `6` and quadratic CNF size `≤ 56 * (tri h + 1)`. -/
theorem cnfSize_pyrLiftCNF_le (h : Nat) (hh : 1 ≤ h) :
    cnfWidth (pyrLiftCNF h hh) ≤ 6 ∧ cnfSize (pyrLiftCNF h hh) ≤ 56 * (tri h + 1) :=
  ⟨(blockLiftPeb_width_and_size (pyrPebDAG h hh)).1,
   (blockLiftPeb_width_and_size (pyrPebDAG h hh)).2.2⟩

/-- **BCIP (2002): Exponential `AlgNS_F` Monomial-Size Lower Bound on `pyrLiftCNF`:**
Over every nontrivial commutative ring `R` (in particular every field `F`), every static
Nullstellensatz refutation `π` of `pyrLiftCNF h hh` has monomial support size at least
`2 ^ ((h - 3) / 3)` (exponential in height `h`, hence `2 ^ Ω(√N)` in the formula size `N = Θ(h^2)`). -/
theorem pyrLiftCNF_ns_exp_size_lb (R : Type) [CommRing R] [Nontrivial R] (h : Nat) (hh : 1 ≤ h)
    (π : AlgNSRefutation R ((pyrLiftCNF h hh).map (clausePoly R))) :
    2 ^ ((h - 3) / 3) ≤ π.size :=
  algNS_blockLift_exp_size_lb (id : Fin (tri h) → Fin (tri h)) (pebCNF (pyrPebDAG h hh))
    (fun _ hc => blockWidth_pebCNF_le_3 (pyrPebDAG h hh) hc)
    (fun π' => pyrPeb_ns_bdeg_lb R h hh π') π

private theorem polyDeg_nsLiftRestrictHom_le (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (ρ : LiftRestriction B n)
    (p : MvPolynomial (Fin (2 * n + B)) R) :
    polyDeg (nsLiftRestrictHom R blockOf ρ p) ≤ polyDeg p := by
  have hbind : nsLiftRestrictHom R blockOf ρ p =
      MvPolynomial.bind₁ (nsLiftRestrictVar R blockOf ρ) p := by
    dsimp only [nsLiftRestrictHom, MvPolynomial.bind₁]
    rfl
  rw [hbind]
  have hle : (Finset.univ.sup fun v : Fin (2 * n + B) =>
      polyDeg (nsLiftRestrictVar R blockOf ρ v)) ≤ 1 := by
    refine Finset.sup_le fun u _ => ?_
    dsimp only [nsLiftRestrictVar]
    by_cases h0 : u.val < n
    · simp only [h0, ↓reduceDIte]
      by_cases hb : ρ.1 (blockOf ⟨u.val, h0⟩) = false
      · simp only [hb, ↓reduceIte]
        exact polyDeg_X_le _
      · simp only [hb, Bool.true_eq_false, ↓reduceIte]
        rw [polyDeg, MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
    · by_cases h1 : u.val < 2 * n
      · simp only [h0, h1, ↓reduceDIte]
        by_cases hb : ρ.1 (blockOf ⟨u.val - n, by omega⟩) = true
        · simp only [hb, ↓reduceIte]
          exact polyDeg_X_le _
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          rw [polyDeg, MvPolynomial.totalDegree_C]
          exact Nat.zero_le 1
      · simp only [h0, h1, ↓reduceDIte]
        rw [polyDeg, MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
  exact le_trans (polyDeg_bind₁_le (nsLiftRestrictVar R blockOf ρ) p)
    (le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_one _).le)

/-- Variable collapse sending both gadget copies `x_{v,0}` and `x_{v,1}` to `X v` and all
selectors `s_b` to `0`. -/
noncomputable def collapseLiftVar (R : Type) [CommRing R] {n B : Nat}
    (u : Fin (2 * n + B)) : MvPolynomial (Fin n) R :=
  if h0 : u.val < n then MvPolynomial.X ⟨u.val, h0⟩
  else if h1 : u.val < 2 * n then MvPolynomial.X ⟨u.val - n, by omega⟩
  else 0

/-- Ring homomorphism collapsing `blockLiftCNF` variables onto base variables `Fin n`. -/
noncomputable def collapseLiftHom (R : Type) [CommRing R] {n B : Nat} :
    MvPolynomial (Fin (2 * n + B)) R →+* MvPolynomial (Fin n) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (collapseLiftVar R)

@[simp] private theorem collapseLiftHom_X (R : Type) [CommRing R] {n B : Nat}
    (u : Fin (2 * n + B)) :
    collapseLiftHom R (MvPolynomial.X u) = collapseLiftVar R (n := n) (B := B) u :=
  MvPolynomial.eval₂Hom_X' _ _ u

@[simp] private theorem collapseLiftHom_C (R : Type) [CommRing R] {n B : Nat} (a : R) :
    collapseLiftHom R (n := n) (B := B) (MvPolynomial.C a) =
      (MvPolynomial.C a : MvPolynomial (Fin n) R) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem collapseLiftVar_liftX0 (R : Type) [CommRing R] {n B : Nat} (v : Fin n) :
    collapseLiftVar R (liftX0 (B := B) v) = MvPolynomial.X v := by
  simp [collapseLiftVar, liftX0, v.isLt]

private theorem collapseLiftVar_liftX1 (R : Type) [CommRing R] {n B : Nat} (v : Fin n) :
    collapseLiftVar R (liftX1 (B := B) v) = MvPolynomial.X v := by
  have h0 : ¬ (n + v.val < n) := by omega
  have h1 : n + v.val < 2 * n := by omega
  dsimp only [collapseLiftVar, liftX1]
  simp only [h0, h1, ↓reduceDIte]
  congr 1
  ext
  simp only
  omega

private theorem collapseLiftVar_liftSel (R : Type) [CommRing R] {n B : Nat} (b : Fin B) :
    collapseLiftVar R (liftSel (n := n) b) = 0 := by
  have h0 : ¬ (2 * n + b.val < n) := by omega
  have h1 : ¬ (2 * n + b.val < 2 * n) := by omega
  simp [collapseLiftVar, liftSel, h0, h1]

private theorem polyDeg_collapseLiftHom_le (R : Type) [CommRing R] {n B : Nat}
    (p : MvPolynomial (Fin (2 * n + B)) R) :
    polyDeg (collapseLiftHom R (n := n) (B := B) p) ≤ polyDeg p := by
  have hbind : collapseLiftHom R (n := n) (B := B) p = MvPolynomial.bind₁ (collapseLiftVar R) p := by
    dsimp only [collapseLiftHom, MvPolynomial.bind₁]; rfl
  rw [hbind]
  have hle : (Finset.univ.sup fun v : Fin (2 * n + B) =>
      polyDeg (collapseLiftVar R (n := n) (B := B) v)) ≤ 1 := by
    refine Finset.sup_le fun u _ => ?_
    dsimp only [collapseLiftVar]
    split_ifs
    · exact le_trans (polyDeg_X_le _) (le_refl 1)
    · exact le_trans (polyDeg_X_le _) (le_refl 1)
    · rw [polyDeg, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1
  exact le_trans (polyDeg_bind₁_le (collapseLiftVar R) p)
    (le_trans (Nat.mul_le_mul_left _ hle) (Nat.mul_one _).le)

private theorem collapseLiftHom_blockLiftClauseGo (R : Type) [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (bs : List (Fin B)) (c : Clause n)
    (selAcc : List (Lit (2 * n + B))) (σ : Fin B → Bool)
    (hsel : ∀ l ∈ selAcc, ∃ (b : Fin B) (sbit : Bool), l = ⟨liftSel b, sbit⟩) :
    ∀ c' ∈ blockLiftClauseGo blockOf bs c selAcc σ,
      collapseLiftHom R (n := n) (B := B) (clausePoly R c') = 0 ∨
      collapseLiftHom R (n := n) (B := B) (clausePoly R c') = clausePoly R c := by
  induction bs generalizing selAcc σ with
  | nil =>
      intro c' hc'
      simp only [blockLiftClauseGo, List.mem_singleton] at hc'
      subst hc'
      have hcp_app : ∀ c₁ c₂ : Clause (2 * n + B),
          clausePoly R (c₁ ++ c₂) = clausePoly R c₁ * clausePoly R c₂ := fun c₁ c₂ => by
        simp [clausePoly, List.map_append, List.prod_append]
      have hcp_cons : ∀ (l : Lit (2 * n + B)) (ls : List (Lit (2 * n + B))),
          clausePoly R (l :: ls) = litPoly R l * clausePoly R ls := fun l ls => by
        simp [clausePoly, List.map_cons, List.prod_cons]
      have hcp_cons_n : ∀ (l : Lit n) (ls : List (Lit n)),
          clausePoly R (l :: ls) = litPoly R l * clausePoly R ls := fun l ls => by
        simp [clausePoly, List.map_cons, List.prod_cons]
      rw [hcp_app, map_mul]
      have hsel_val : collapseLiftHom R (n := n) (B := B) (clausePoly R selAcc.reverse) = 0 ∨
          collapseLiftHom R (n := n) (B := B) (clausePoly R selAcc.reverse) = 1 := by
        have hstep : ∀ (ls : List (Lit (2 * n + B))),
            (∀ l ∈ ls, ∃ (b : Fin B) (sbit : Bool), l = ⟨liftSel b, sbit⟩) →
            collapseLiftHom R (n := n) (B := B) (clausePoly R ls) = 0 ∨
            collapseLiftHom R (n := n) (B := B) (clausePoly R ls) = 1 := by
          intro ls hls
          induction ls with
          | nil => right; simp [clausePoly]
          | cons l rest ih =>
              rw [hcp_cons, map_mul]
              obtain ⟨b, sbit, rfl⟩ := hls l List.mem_cons_self
              have hlit : collapseLiftHom R (n := n) (B := B)
                  (litPoly R ⟨liftSel b, sbit⟩) = if sbit then 1 else 0 := by
                cases sbit <;> simp [litPoly, collapseLiftVar_liftSel]
              rcases ih (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')) with h0 | h1
              · left; rw [h0, mul_zero]
              · rw [hlit, h1, mul_one]
                cases sbit <;> simp
        exact hstep selAcc.reverse fun l hl => hsel l (List.mem_reverse.mp hl)
      rcases hsel_val with h0 | h1
      · left; rw [h0, zero_mul]
      · right
        rw [h1, one_mul]
        induction c with
        | nil => simp [clausePoly]
        | cons l ls ih =>
            simp only [List.map_cons]
            rw [hcp_cons, hcp_cons_n, map_mul]
            rcases l with ⟨lv, lsign⟩
            have hlit : collapseLiftHom R (n := n) (B := B)
                (litPoly R ⟨if σ (blockOf lv) then liftX1 lv else liftX0 lv, lsign⟩) =
                litPoly R ⟨lv, lsign⟩ := by
              by_cases hσ : σ (blockOf lv) = true
              · simp only [hσ, ↓reduceIte]
                cases lsign <;> simp [litPoly, collapseLiftVar_liftX1]
              · simp only [hσ, Bool.false_eq_true, ↓reduceIte]
                cases lsign <;> simp [litPoly, collapseLiftVar_liftX0]
            rw [hlit, ih]
  | cons b rest ih =>
      intro c' hc'
      rcases List.mem_append.mp hc' with h0 | h1
      · refine ih _ _ (fun l hl => ?_) c' h0
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact ⟨b, true, rfl⟩
        · exact hsel l hl'
      · refine ih _ _ (fun l hl => ?_) c' h1
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact ⟨b, false, rfl⟩
        · exact hsel l hl'

private theorem collapseAxSum_deg_le {R : Type} [CommRing R] {n B D F_len : Nat}
    (G : CNF (2 * n + B)) (axPolys : List (MvPolynomial (Fin (2 * n + B)) R))
    (hlen : axPolys.length = G.length)
    (tagAx : Fin G.length → Option (Fin F_len))
    (cTarget : Clause n) (k : Fin F_len)
    (htagAx : ∀ j : Fin G.length, tagAx j = some k →
      collapseLiftHom R (n := n) (B := B) (clausePoly R G[j.val]) = clausePoly R cTarget)
    (hdeg_G : ∀ j : Fin G.length,
      axPolys[j.val]'(by rw [hlen]; exact j.isLt) = 0 ∨ clausePoly R G[j.val] = 0 ∨
      polyDeg (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) +
        polyDeg (clausePoly R G[j.val]) ≤ D) :
    let φ := collapseLiftHom R (n := n) (B := B)
    let S := ∑ j : Fin G.length,
      if tagAx j = some k then φ (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) else 0
    S = 0 ∨ clausePoly R cTarget = 0 ∨ polyDeg S + polyDeg (clausePoly R cTarget) ≤ D := by
  intro φ S
  by_cases hS0 : S = 0
  · exact Or.inl hS0
  · by_cases hc0 : clausePoly R cTarget = 0
    · exact Or.inr (Or.inl hc0)
    · right; right
      have hne_term : ∃ j₀ : Fin G.length,
          (if tagAx j₀ = some k then
            φ (axPolys[j₀.val]'(by rw [hlen]; exact j₀.isLt)) else 0) ≠ 0 := by
        by_contra hall
        apply hS0
        refine Finset.sum_eq_zero fun j _ => ?_
        by_contra hj
        exact hall ⟨j, hj⟩
      obtain ⟨j₀, hj₀⟩ := hne_term
      have hfin_nonempty : (Finset.univ : Finset (Fin G.length)).Nonempty :=
        ⟨j₀, Finset.mem_univ _⟩
      obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) hfin_nonempty
        (fun j : Fin G.length =>
          polyDeg (if tagAx j = some k then
            φ (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) else 0))
      have hsup_le : polyDeg S ≤ polyDeg (if tagAx j_max = some k then
          φ (axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt)) else 0) :=
        le_trans (polyDeg_sum_le Finset.univ _) hj_max.le
      by_cases hjm0 : (if tagAx j_max = some k then
          φ (axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt)) else 0) = 0
      · have hSdeg0 : polyDeg S = 0 := by
          have := hsup_le
          rw [hjm0] at this
          exact Nat.eq_zero_of_le_zero (by simpa [polyDeg] using this)
        have htag0 : tagAx j₀ = some k := by
          by_contra hne; simp [hne] at hj₀
        have hφj0 : φ (axPolys[j₀.val]'(by rw [hlen]; exact j₀.isLt)) ≠ 0 := by
          simpa [htag0] using hj₀
        have hp0 : axPolys[j₀.val]'(by rw [hlen]; exact j₀.isLt) ≠ 0 := fun hp =>
          hφj0 (by rw [hp, map_zero])
        have hcG0 : clausePoly R G[j₀.val] ≠ 0 := fun hcg => by
          have hs := htagAx j₀ htag0
          rw [hcg, map_zero] at hs
          exact hc0 hs.symm
        have hdeg_j0 : polyDeg (axPolys[j₀.val]'(by rw [hlen]; exact j₀.isLt)) +
            polyDeg (clausePoly R G[j₀.val]) ≤ D := by
          rcases hdeg_G j₀ with h | h | h
          · exact absurd h hp0
          · exact absurd h hcG0
          · exact h
        have h2 := polyDeg_collapseLiftHom_le R (clausePoly R G[j₀.val])
        have hdeg_cl : polyDeg (clausePoly R cTarget) = polyDeg (φ (clausePoly R G[j₀.val])) :=
          congrArg polyDeg (htagAx j₀ htag0).symm
        dsimp only [φ] at hdeg_cl
        omega
      · have htag_m : tagAx j_max = some k := by
          by_contra hne; simp [hne] at hjm0
        have hφjm : φ (axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt)) ≠ 0 := by
          simpa [htag_m] using hjm0
        have hp0 : axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt) ≠ 0 := fun hp =>
          hφjm (by rw [hp, map_zero])
        have hcG0 : clausePoly R G[j_max.val] ≠ 0 := fun hcg => by
          have hs := htagAx j_max htag_m
          rw [hcg, map_zero] at hs
          exact hc0 hs.symm
        have hdeg_jm : polyDeg (axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt)) +
            polyDeg (clausePoly R G[j_max.val]) ≤ D := by
          rcases hdeg_G j_max with h | h | h
          · exact absurd h hp0
          · exact absurd h hcG0
          · exact h
        have h1 := polyDeg_collapseLiftHom_le R (axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt))
        have h2 := polyDeg_collapseLiftHom_le R (clausePoly R G[j_max.val])
        have hdeg_cl : polyDeg (clausePoly R cTarget) = polyDeg (φ (clausePoly R G[j_max.val])) :=
          congrArg polyDeg (htagAx j_max htag_m).symm
        have hdeg_S : polyDeg S ≤ polyDeg (φ (axPolys[j_max.val]'(by rw [hlen]; exact j_max.isLt))) := by
          simpa [htag_m] using hsup_le
        dsimp only [φ] at hdeg_cl hdeg_S
        omega

/-- Collapse any `AlgNSRefutation` of `blockLiftCNF blockOf F₀` onto an `AlgNSRefutation` of `F₀`
without increasing total degree (`π'.deg ≤ π.deg`). -/
noncomputable def collapseAlgNSRefutation {R : Type} [CommRing R] {n B : Nat}
    (blockOf : Fin n → Fin B) (F₀ : CNF n)
    (π : AlgNSRefutation R ((blockLiftCNF blockOf F₀).map (clausePoly R))) :
    { π' : AlgNSRefutation R (F₀.map (clausePoly R)) // π'.deg ≤ π.deg } := by
  classical
  let G := blockLiftCNF blockOf F₀
  let φ := collapseLiftHom R (n := n) (B := B)
  have hclause : ∀ j : Fin G.length, ∃ tag : Option (Fin F₀.length),
      match tag with
      | none => φ (clausePoly R G[j.val]) = 0
      | some k => φ (clausePoly R G[j.val]) = clausePoly R F₀[k.val] := by
    intro j
    have hj_mem : G[j.val] ∈ G := List.getElem_mem j.isLt
    dsimp only [G, blockLiftCNF] at hj_mem
    rcases List.mem_flatMap.mp hj_mem with ⟨c, hcF, hc'_mem⟩
    have hc_mem := collapseLiftHom_blockLiftClauseGo R blockOf (clauseBlocks blockOf c) c []
      (fun _ => false) (fun _ h => nomatch h) G[j.val] hc'_mem
    rcases hc_mem with h0 | h1
    · exact ⟨none, h0⟩
    · obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hcF
      exact ⟨some ⟨k, hk⟩, by simpa only [hck] using h1⟩
  let tagAx (j : Fin G.length) : Option (Fin F₀.length) := Classical.choose (hclause j)
  have htagAx (j : Fin G.length) :
      match tagAx j with
      | none => φ (clausePoly R G[j.val]) = 0
      | some k => φ (clausePoly R G[j.val]) = clausePoly R F₀[k.val] :=
    Classical.choose_spec (hclause j)
  have hlenG : π.axPolys.length = G.length := by rw [π.axLen, List.length_map]
  let newAxPolys : List (MvPolynomial (Fin n) R) :=
    (List.finRange F₀.length).map fun k =>
      ∑ j : Fin G.length,
        if tagAx j = some k then φ (π.axPolys[j.val]'(by omega)) else 0
  let newBoolPolys (v : Fin n) : MvPolynomial (Fin n) R :=
    φ (π.boolPolys (liftX0 v)) + φ (π.boolPolys (liftX1 v))
  let axF₀ := F₀.map (clausePoly R)
  have hnew_len : newAxPolys.length = axF₀.length := by simp [newAxPolys, axF₀]
  let π' : AlgNSRefutation R axF₀ :=
    { axPolys := newAxPolys
      axLen := hnew_len
      boolPolys := newBoolPolys
      sum_eq_one := by
        let axG := G.map (clausePoly R)
        have hlen_axG : axG.length = G.length := by simp [axG]
        have heq_sum := π.sum_eq_one
        have hφ := congrArg φ heq_sum
        rw [map_one, map_add, map_sum, map_sum] at hφ
        have hax_eq :
            (∑ j : Fin axG.length,
              φ ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * axG[j.val])) =
            ∑ k : Fin axF₀.length,
              (newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt)) * axF₀[k.val] := by
          let eG := finCongr hlen_axG
          rw [← Equiv.sum_comp eG.symm]
          have hterm : ∀ j : Fin G.length,
              φ ((π.axPolys[(eG.symm j).val]'(by rw [π.axLen]; exact (eG.symm j).isLt)) *
                  axG[(eG.symm j).val]) =
                match tagAx j with
                | none => 0
                | some k => φ (π.axPolys[j.val]'(by omega)) * clausePoly R F₀[k.val] := by
            intro j
            have hj_eq : (eG.symm j).val = j.val := rfl
            have hax_g : axG[(eG.symm j).val] = clausePoly R G[j.val] := by
              simp [axG, hj_eq]
            have hpoly : π.axPolys[(eG.symm j).val]'(by rw [π.axLen]; exact (eG.symm j).isLt) =
                π.axPolys[j.val]'(by omega) := by congr 1
            rw [map_mul, hax_g, hpoly]
            have hs := htagAx j
            cases htag : tagAx j with
            | none => rw [htag] at hs; simp [hs]
            | some k => rw [htag] at hs; simp [hs]
          simp only [hterm]
          have hswap :
              (∑ j : Fin G.length,
                match tagAx j with
                | none => (0 : MvPolynomial (Fin n) R)
                | some k => φ (π.axPolys[j.val]'(by omega)) * clausePoly R F₀[k.val]) =
              ∑ k : Fin F₀.length,
                (∑ j : Fin G.length,
                  if tagAx j = some k then φ (π.axPolys[j.val]'(by omega)) else 0) *
                  clausePoly R F₀[k.val] := by
            have hinner : ∀ j : Fin G.length,
                (match tagAx j with
                  | none => (0 : MvPolynomial (Fin n) R)
                  | some k => φ (π.axPolys[j.val]'(by omega)) * clausePoly R F₀[k.val]) =
                ∑ k : Fin F₀.length,
                  (if tagAx j = some k then φ (π.axPolys[j.val]'(by omega)) else 0) *
                    clausePoly R F₀[k.val] := by
              intro j
              cases htag : tagAx j with
              | none => simp
              | some k₀ =>
                  rw [Finset.sum_eq_single k₀]
                  · simp
                  · intro k _ hne; simp [Ne.symm hne]
                  · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
            simp_rw [hinner, Finset.sum_mul]
            exact Finset.sum_comm
          rw [hswap]
          have hlen_f : axF₀.length = F₀.length := by simp [axF₀]
          let eF := finCongr hlen_f
          rw [← Equiv.sum_comp eF.symm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hkf : (eF.symm k).val = k.val := rfl
          have hget_f : axF₀[(eF.symm k).val] = clausePoly R F₀[k.val] := by
            simp [axF₀, hkf]
          have hget_n : newAxPolys[(eF.symm k).val]'(by rw [hnew_len]; exact (eF.symm k).isLt) =
              ∑ j : Fin G.length,
                if tagAx j = some k then φ (π.axPolys[j.val]'(by omega)) else 0 := by
            let fr := List.finRange F₀.length
            have hidx : fr[(eF.symm k).val]'(by dsimp only [fr]; rw [List.length_finRange]; exact k.isLt) = k := by
              ext; simp [fr, hkf]
            dsimp only [newAxPolys]
            rw [List.getElem_map]
            change (∑ j : Fin G.length, if tagAx j = some (fr[(eF.symm k).val]'(by
              dsimp only [fr]; rw [List.length_finRange]; exact k.isLt))
              then φ (π.axPolys[j.val]'(by omega)) else 0) = _
            rw [hidx]
          rw [← hget_f, ← hget_n]
        have hbool_eq :
            (∑ u : Fin (2 * n + B),
              φ (π.boolPolys u * (MvPolynomial.X u ^ 2 - MvPolynomial.X u))) =
            ∑ v : Fin n, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
          rw [sum_lift_split]
          have hsel0 :
              (∑ b : Fin B,
                φ (π.boolPolys (liftSel b) *
                  (MvPolynomial.X (liftSel b) ^ 2 - MvPolynomial.X (liftSel b)))) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            simp [φ, collapseLiftVar_liftSel]
          rw [hsel0, add_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h0 : φ (MvPolynomial.X (liftX0 (B := B) v) ^ 2 - MvPolynomial.X (liftX0 v)) =
              MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
            simp [φ, collapseLiftVar_liftX0]
          have h1 : φ (MvPolynomial.X (liftX1 (B := B) v) ^ 2 - MvPolynomial.X (liftX1 v)) =
              MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
            simp [φ, collapseLiftVar_liftX1]
          simp only [map_mul, h0, h1, newBoolPolys, add_mul]
        rw [hax_eq, hbool_eq] at hφ
        exact hφ }
  refine ⟨π', ?_⟩
  have hzero_deg : 0 ≤ π.deg := Nat.zero_le _
  have hdeg_G : ∀ j : Fin G.length,
      π.axPolys[j.val]'(by omega) = 0 ∨ clausePoly R G[j.val] = 0 ∨
      polyDeg (π.axPolys[j.val]'(by omega)) + polyDeg (clausePoly R G[j.val]) ≤ π.deg := by
    intro j
    by_cases hp0 : π.axPolys[j.val]'(by omega) = 0
    · exact Or.inl hp0
    · by_cases hcl0 : clausePoly R G[j.val] = 0
      · exact Or.inr (Or.inl hcl0)
      · right; right
        let axG := G.map (clausePoly R)
        have hlen_axG : axG.length = G.length := by simp [axG]
        let j' : Fin axG.length := ⟨j.val, by rw [hlen_axG]; exact j.isLt⟩
        have hsup := Finset.le_sup (f := fun m : Fin axG.length =>
          if (π.axPolys[m.val]'(by rw [π.axLen]; exact m.isLt)) = 0 ∨
              axG[m.val] = 0 then 0
          else polyDeg (π.axPolys[m.val]'(by rw [π.axLen]; exact m.isLt)) +
            polyDeg axG[m.val]) (Finset.mem_univ j')
        have hax_deg_le : (Finset.univ.sup fun m : Fin axG.length =>
            if (π.axPolys[m.val]'(by rw [π.axLen]; exact m.isLt)) = 0 ∨
                axG[m.val] = 0 then 0
            else polyDeg (π.axPolys[m.val]'(by rw [π.axLen]; exact m.isLt)) +
              polyDeg axG[m.val]) ≤ π.deg := by
          dsimp only [AlgNSRefutation.deg]
          exact le_max_left _ _
        have hle_m := le_trans hsup hax_deg_le
        have hget_g : axG[j'.val] = clausePoly R G[j.val] := by simp [axG, j']
        rw [hget_g] at hle_m
        rwa [ite_eq_right_iff.mpr (fun h => by rcases h with h | h <;> contradiction)] at hle_m
  dsimp only [AlgNSRefutation.deg, π']
  apply max_le
  · refine Finset.sup_le fun k _ => ?_
    split_ifs with h0
    · exact hzero_deg
    · have hk_lt : k.val < F₀.length := by simpa [axF₀] using k.isLt
      have hget_ax : newAxPolys[k.val]'(by rw [hnew_len]; exact k.isLt) =
          ∑ j : Fin G.length,
            if tagAx j = some ⟨k.val, hk_lt⟩ then φ (π.axPolys[j.val]'(by omega)) else 0 := by
        simp [newAxPolys]
      have hget_f : axF₀[k.val] = clausePoly R F₀[k.val] := by simp [axF₀]
      have hax := collapseAxSum_deg_le G π.axPolys hlenG tagAx F₀[k.val] ⟨k.val, hk_lt⟩
        (fun j hj => by have hs := htagAx j; rw [hj] at hs; exact hs) hdeg_G
      dsimp only at hax
      rw [hget_ax, hget_f]
      rcases hax with hS0 | hc0 | hbd
      · exact absurd (Or.inl (hget_ax ▸ hS0)) h0
      · exact absurd (Or.inr (hget_f ▸ hc0)) h0
      · exact hbd
  · refine Finset.sup_le fun v _ => ?_
    split_ifs with hb0
    · exact hzero_deg
    · have hadd : polyDeg (newBoolPolys v) ≤
          max (polyDeg (φ (π.boolPolys (liftX0 v)))) (polyDeg (φ (π.boolPolys (liftX1 v)))) :=
        MvPolynomial.totalDegree_add _ _
      have hsub : ∀ u : Fin (2 * n + B),
          polyDeg (φ (π.boolPolys u)) + 2 ≤ π.deg ∨ φ (π.boolPolys u) = 0 := by
        intro u
        by_cases hφ0 : φ (π.boolPolys u) = 0
        · exact Or.inr hφ0
        · left
          have hu0 : π.boolPolys u ≠ 0 := fun hu => hφ0 (by rw [hu, map_zero])
          have hsup := Finset.le_sup (f := fun w : Fin (2 * n + B) =>
            if π.boolPolys w = 0 then 0 else polyDeg (π.boolPolys w) + 2) (Finset.mem_univ u)
          have hbool_deg_le : (Finset.univ.sup fun w : Fin (2 * n + B) =>
              if π.boolPolys w = 0 then 0 else polyDeg (π.boolPolys w) + 2) ≤ π.deg := by
            dsimp only [AlgNSRefutation.deg]
            exact le_max_right _ _
          have hle := le_trans hsup hbool_deg_le
          rw [ite_eq_right_iff.mpr (fun h => absurd h hu0)] at hle
          exact le_trans (Nat.add_le_add_right (polyDeg_collapseLiftHom_le R _) 2) hle
      rcases hsub (liftX0 v) with h0 | hz0 <;> rcases hsub (liftX1 v) with h1 | hz1
      · have hm : max (polyDeg (φ (π.boolPolys (liftX0 v))))
            (polyDeg (φ (π.boolPolys (liftX1 v)))) + 2 ≤ π.deg := by omega
        exact le_trans (Nat.add_le_add_right hadd 2) hm
      · have hm : polyDeg (newBoolPolys v) ≤ polyDeg (φ (π.boolPolys (liftX0 v))) := by
          dsimp only [newBoolPolys]; rw [hz1, add_zero]
        exact le_trans (Nat.add_le_add_right hm 2) h0
      · have hm : polyDeg (newBoolPolys v) ≤ polyDeg (φ (π.boolPolys (liftX1 v))) := by
          dsimp only [newBoolPolys]; rw [hz0, zero_add]
        exact le_trans (Nat.add_le_add_right hm 2) h1
      · exact absurd (by dsimp only [newBoolPolys]; rw [hz0, hz1, add_zero]) hb0

/-- **BCIP (2002): Linear-Height `AlgNS_F` Degree Lower Bound on `pyrLiftCNF`:**
Over every nontrivial commutative ring `R`, every static Nullstellensatz refutation `π` of
`pyrLiftCNF h hh` has total degree at least `h`. -/
theorem pyrLiftCNF_ns_linear_deg_lb (R : Type) [CommRing R] [Nontrivial R] (h : Nat) (hh : 1 ≤ h)
    (π : AlgNSRefutation R ((pyrLiftCNF h hh).map (clausePoly R))) :
    h ≤ π.deg := by
  obtain ⟨π', hdeg⟩ := collapseAlgNSRefutation (id : Fin (tri h) → Fin (tri h))
    (pebCNF (pyrPebDAG h hh)) π
  have hb := pyrPeb_ns_bdeg_lb R h hh π'
  have hbd : π'.bdeg id ≤ π'.deg := by
    dsimp only [AlgNSRefutation.bdeg, AlgNSRefutation.deg]
    apply max_le
    · refine Finset.sup_le fun j _ => ?_
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
      split_ifs
      · exact le_rfl
      · exact Nat.add_le_add (polyBdeg_le_polyDeg id _) (polyBdeg_le_polyDeg id _)
    · refine Finset.sup_le fun i _ => ?_
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
      split_ifs
      · exact le_rfl
      · exact le_trans (Nat.add_le_add_right (polyBdeg_le_polyDeg (R := R) id _) 1) (by omega)
  exact le_trans hb (le_trans hbd hdeg)

/-! ## Section 3: Constant-Degree (`≤ 6`), Linear-Size `PC_F` and `PCR_F` Upper Bounds -/

private noncomputable def liftG (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    MvPolynomial (Fin (2 * n + n)) R :=
  liftPoly R (id : Fin n → Fin n) (MvPolynomial.X v)

private noncomputable def liftOneSubG (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    MvPolynomial (Fin (2 * n + n)) R :=
  liftPoly R (id : Fin n → Fin n) (1 - MvPolynomial.X v)

private theorem liftG_eq (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    liftG R v =
      (1 - MvPolynomial.X (liftSel (n := n) (B := n) v)) * MvPolynomial.X (liftX0 (B := n) v) +
        MvPolynomial.X (liftSel (n := n) (B := n) v) * MvPolynomial.X (liftX1 (B := n) v) := by
  have h1 := sum_clausePoly_blockLiftClause R (id : Fin n → Fin n) [⟨v, false⟩]
  have hcp : clausePoly R [⟨v, false⟩] = MvPolynomial.X v := by simp [clausePoly, litPoly]
  rw [hcp] at h1
  dsimp only [liftG]; rw [← h1]
  have hcb : clauseBlocks (id : Fin n → Fin n) [⟨v, false⟩] = [v] := by
    simp [clauseBlocks]
  simp only [blockLiftClause, hcb, blockLiftClauseGo, List.map_cons,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte,
    clausePoly, litPoly, id_eq]

private theorem liftOneSubG_eq (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    liftOneSubG R v = 1 - liftG R v := by
  have h1 := sum_clausePoly_blockLiftClause R (id : Fin n → Fin n) [⟨v, true⟩]
  have hcp : clausePoly R [⟨v, true⟩] = 1 - MvPolynomial.X v := by simp [clausePoly, litPoly]
  rw [hcp] at h1
  dsimp only [liftOneSubG]; rw [← h1, liftG_eq]
  have hcb : clauseBlocks (id : Fin n → Fin n) [⟨v, true⟩] = [v] := by
    simp [clauseBlocks]
  simp only [blockLiftClause, hcb, blockLiftClauseGo, List.map_cons,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero, Bool.false_eq_true, ↓reduceIte,
    clausePoly, litPoly, id_eq]
  ring

private theorem liftPoly_pebSource (R : Type) [CommRing R] {G : PebDAG}
    {v : Fin G.numVerts} (hp : G.parents v = none) :
    ((blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebVertexClause G v)).map
      (clausePoly R)).sum = 1 - liftG R v := by
  rw [sum_clausePoly_blockLiftClause, clausePoly_pebVertex_none R hp]
  exact liftOneSubG_eq R v

private theorem liftPoly_pebSink (R : Type) [CommRing R] (G : PebDAG) :
    ((blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebSinkClause G)).map
      (clausePoly R)).sum = liftG R G.sink := by
  rw [sum_clausePoly_blockLiftClause, clausePoly_pebSink]
  rfl

private theorem liftPoly_pebInternal (R : Type) [CommRing R] {G : PebDAG}
    {v u w : Fin G.numVerts} (hp : G.parents v = some (u, w)) :
    ((blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebVertexClause G v)).map
      (clausePoly R)).sum = liftG R u * (liftG R w * (1 - liftG R v)) := by
  have hac := G.acyclic v u w hp
  have huv : u ≠ v := fun h => by subst h; omega
  have hwv : w ≠ v := fun h => by subst h; omega
  have huw : u ≠ w := G.distinct_parents v u w hp
  have hcl_eq : pebVertexClause G v = [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] := by
    simp [pebVertexClause, hp]
  have hcb : clauseBlocks (id : Fin G.numVerts → Fin G.numVerts)
      [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] = [u, w, v] := by
    dsimp only [clauseBlocks, List.map, id_eq]
    have h1 : ([v] : List (Fin G.numVerts)).dedup = [v] := by simp
    have h2 : ([w, v] : List (Fin G.numVerts)).dedup = [w, v] := by
      rw [List.dedup_cons_of_notMem (by simp [hwv]), h1]
    rw [List.dedup_cons_of_notMem (by simp [huw, huv]), h2]
  rw [hcl_eq]
  dsimp only [blockLiftClause]
  rw [hcb]
  simp only [blockLiftClauseGo, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero,
    Bool.false_eq_true, ↓reduceIte, huw, huv, hwv,
    clausePoly, litPoly, id_eq, liftG_eq]
  ring

private theorem liftG_deg_size (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (liftG R v) ≤ 2 ∧ polySize (liftG R v) ≤ 3 := by
  rw [liftG_eq]
  have h1s : (1 - MvPolynomial.X (liftSel (B := n) v) : MvPolynomial (Fin (2 * n + n)) R) *
      MvPolynomial.X (liftX0 (B := n) v) =
      MvPolynomial.X (liftX0 v) - MvPolynomial.X (liftSel v) * MvPolynomial.X (liftX0 v) := by ring
  have hdeg_s : polyDeg (MvPolynomial.X (liftSel (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) ≤ 1 := polyDeg_X_le _
  have hdeg_0 : polyDeg (MvPolynomial.X (liftX0 (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) ≤ 1 := polyDeg_X_le _
  have hdeg_1 : polyDeg (MvPolynomial.X (liftX1 (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) ≤ 1 := polyDeg_X_le _
  have hdeg_1s : polyDeg (1 - MvPolynomial.X (liftSel (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add 1 _) (max_le ?_ ?_)
    · simp only [MvPolynomial.totalDegree_one, Nat.zero_le]
    · change polyDeg (-MvPolynomial.X (liftSel (B := n) v) : MvPolynomial (Fin (2 * n + n)) R) ≤ 1
      rw [polyDeg_neg]; exact hdeg_s
  have hdeg_a : polyDeg ((1 - MvPolynomial.X (liftSel (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) * MvPolynomial.X (liftX0 v)) ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hdeg_1s hdeg_0)
  have hdeg_b : polyDeg (MvPolynomial.X (liftSel (B := n) v) *
      MvPolynomial.X (liftX1 (B := n) v) : MvPolynomial (Fin (2 * n + n)) R) ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hdeg_s hdeg_1)
  have hdeg : polyDeg ((1 - MvPolynomial.X (liftSel (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) * MvPolynomial.X (liftX0 v) +
      MvPolynomial.X (liftSel v) * MvPolynomial.X (liftX1 v)) ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le hdeg_a hdeg_b)
  have hsz_neg : ∀ p : MvPolynomial (Fin (2 * n + n)) R, polySize (-p) = polySize p := fun p => by
    have : (-p).support = p.support := by ext m; simp [MvPolynomial.mem_support_iff]
    dsimp only [polySize]; rw [this]
  have hsz_x0 : polySize (MvPolynomial.X (liftX0 (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) ≤ 1 := polySize_X_le _
  have hsz_sx0 : polySize (MvPolynomial.X (liftSel (B := n) v) *
      MvPolynomial.X (liftX0 (B := n) v) : MvPolynomial (Fin (2 * n + n)) R) ≤ 1 :=
    le_trans (polySize_mul_le _ _) (by simpa using Nat.mul_le_mul (polySize_X_le _) (polySize_X_le _))
  have hsz_sx1 : polySize (MvPolynomial.X (liftSel (B := n) v) *
      MvPolynomial.X (liftX1 (B := n) v) : MvPolynomial (Fin (2 * n + n)) R) ≤ 1 :=
    le_trans (polySize_mul_le _ _) (by simpa using Nat.mul_le_mul (polySize_X_le _) (polySize_X_le _))
  have hsz_a : polySize ((1 - MvPolynomial.X (liftSel (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) * MvPolynomial.X (liftX0 v)) ≤ 2 := by
    rw [h1s, sub_eq_add_neg]
    exact le_trans (polySize_add_le _ _) (by rw [hsz_neg]; exact Nat.add_le_add hsz_x0 hsz_sx0)
  have hsz : polySize ((1 - MvPolynomial.X (liftSel (B := n) v) :
      MvPolynomial (Fin (2 * n + n)) R) * MvPolynomial.X (liftX0 v) +
      MvPolynomial.X (liftSel v) * MvPolynomial.X (liftX1 v)) ≤ 3 :=
    le_trans (polySize_add_le _ _) (Nat.add_le_add hsz_a hsz_sx1)
  exact ⟨hdeg, hsz⟩

private theorem liftOneSubG_deg_size (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    polyDeg (1 - liftG R v) ≤ 2 ∧ polySize (1 - liftG R v) ≤ 4 := by
  obtain ⟨hd, hs⟩ := liftG_deg_size R v
  have hdn : polyDeg (-liftG R v) = polyDeg (liftG R v) := polyDeg_neg _
  have hsn : polySize (-liftG R v) = polySize (liftG R v) := by
    have : (-liftG R v).support = (liftG R v).support := by ext m; simp [MvPolynomial.mem_support_iff]
    dsimp only [polySize]; rw [this]
  rw [sub_eq_add_neg]
  have hd' : polyDeg (1 + -liftG R v) ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_add 1 _)
      (max_le (by simp only [MvPolynomial.totalDegree_one, Nat.zero_le])
        (by change polyDeg (-liftG R v) ≤ 2; rw [hdn]; exact hd))
  have hs1 : polySize (1 : MvPolynomial (Fin (2 * n + n)) R) ≤ 1 := by
    simpa [MvPolynomial.C_1] using polySize_C_le (R := R) (n := 2 * n + n) 1
  have hs' : polySize (1 + -liftG R v) ≤ 4 :=
    le_trans (polySize_add_le _ _) (by rw [hsn]; omega)
  exact ⟨hd', hs'⟩

private theorem polyDeg_sub_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polyDeg (p - q) ≤ max (polyDeg p) (polyDeg q) := by
  rw [sub_eq_add_neg]
  have hadd : polyDeg (p + -q) ≤ max (polyDeg p) (polyDeg (-q)) := MvPolynomial.totalDegree_add p (-q)
  rw [polyDeg_neg] at hadd
  exact hadd

private theorem polySize_sub_le' {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) : polySize (p - q) ≤ polySize p + polySize q := by
  rw [sub_eq_add_neg]
  have hsn : polySize (-q) = polySize q := by
    have : (-q).support = q.support := by ext μ; simp [MvPolynomial.mem_support_iff]
    dsimp only [polySize]; rw [this]
  exact le_trans (polySize_add_le p (-q)) (by rw [hsn])

private noncomputable def pcEmitSumTail {R : Type} [CommRing R] {m : Nat}
    (cnf : CNF m) (curSumIdx nextIdx : Nat) : List (Clause m) → List (PCStep R m) × Nat
  | [] => ([], curSumIdx)
  | c :: cs =>
      let res := pcEmitSumTail cnf (nextIdx + 1) (nextIdx + 2) cs
      (.axiomStep (cnf.idxOf c) :: .lincomb 1 curSumIdx 1 nextIdx :: res.1, res.2)

private noncomputable def pcEmitSumClauses {R : Type} [CommRing R] {m : Nat}
    (cnf : CNF m) (cs : List (Clause m)) (nextIdx : Nat) : List (PCStep R m) × Nat :=
  match cs with
  | [] => ([.lincomb 0 0 0 0], nextIdx)
  | c :: rest =>
      let res := pcEmitSumTail cnf nextIdx (nextIdx + 1) rest
      (.axiomStep (cnf.idxOf c) :: res.1, res.2)

private theorem pcEmitSumTail_spec {R : Type} [CommRing R] {m : Nat}
    (cnf : CNF m) (cs : List (Clause m))
    (hmem : ∀ c ∈ cs, c ∈ cnf)
    (hlen : ∀ c ∈ cs, c.length ≤ 6)
    (acc : List (MvPolynomial (Fin m) R)) (curSumIdx : Nat) (base : MvPolynomial (Fin m) R)
    (hcur_lt : curSumIdx < acc.length) (hcur_eq : acc.getD curSumIdx 0 = base)
    (hbase_deg : polyDeg base ≤ 6)
    (hbase_sz : polySize base + cs.length * 64 ≤ 512) :
    let axioms := cnf.map (clausePoly R)
    let res := pcEmitSumTail (R := R) cnf curSumIdx acc.length cs
    let out := pcLinesAux axioms acc res.1
    res.1.length = 2 * cs.length ∧
    res.2 < out.length ∧
    out.getD res.2 0 = base + (cs.map (clausePoly R)).sum ∧
    ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 512) := by
  induction cs generalizing acc curSumIdx base with
  | nil =>
      intro axioms
      simp only [pcEmitSumTail, pcLinesAux, List.length_nil, Nat.mul_zero, List.map_nil,
        List.sum_nil, add_zero]
      exact ⟨True.intro, hcur_lt, hcur_eq, fun q hq => Or.inl hq⟩
  | cons c rest ih =>
      intro axioms
      have hc_mem : c ∈ cnf := hmem c List.mem_cons_self
      have hc_len : c.length ≤ 6 := hlen c List.mem_cons_self
      have hidx_lt : cnf.idxOf c < cnf.length := List.idxOf_lt_length_of_mem hc_mem
      have hget_ax : axioms.getD (cnf.idxOf c) 0 = clausePoly R c := by
        dsimp only [axioms]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hidx_lt, Option.map_some, Option.getD_some,
          List.getElem_idxOf]
      have hc_deg : polyDeg (clausePoly R c) ≤ 6 :=
        le_trans (polyDeg_clausePoly_le R c) hc_len
      have hc_sz : polySize (clausePoly R c) ≤ 64 :=
        le_trans (polySize_clausePoly_le R c) (Nat.pow_le_pow_right (by decide) hc_len)
      let p1 := clausePoly R c
      let acc1 := acc ++ [p1]
      have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
      have hcur1_lt : curSumIdx < acc1.length := by rw [hacc1_len]; omega
      have hcur1_eq : acc1.getD curSumIdx 0 = base := by
        dsimp only [acc1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hcur_lt,
          ← List.getD_eq_getElem?_getD, hcur_eq]
      have hnext_eq : acc1.getD acc.length 0 = p1 := by
        dsimp only [acc1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      let p2 := base + p1
      let acc2 := acc1 ++ [p2]
      have hacc2_len : acc2.length = acc.length + 2 := by
        simp only [acc2, List.length_append, List.length_singleton, hacc1_len]
      have hp2_deg : polyDeg p2 ≤ 6 :=
        le_trans (MvPolynomial.totalDegree_add base p1) (max_le hbase_deg hc_deg)
      have hp2_sz : polySize p2 ≤ polySize base + 64 :=
        le_trans (polySize_add_le base p1) (Nat.add_le_add_left hc_sz _)
      have hp2_sz_rest : polySize p2 + rest.length * 64 ≤ 512 := by
        simp only [List.length_cons] at hbase_sz; omega
      have hsum2_lt : acc.length + 1 < acc2.length := by rw [hacc2_len]; omega
      have hsum2_eq : acc2.getD (acc.length + 1) 0 = p2 := by
        dsimp only [acc2]
        rw [← hacc1_len, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hstep1 : pcEvalStep axioms acc (.axiomStep (cnf.idxOf c)) = p1 := by
        simpa [pcEvalStep] using hget_ax
      have hstep2 : pcEvalStep axioms acc1 (.lincomb 1 curSumIdx 1 acc.length) = p2 := by
        simp only [pcEvalStep, hcur1_eq, hnext_eq, one_smul, p2]
      have hrec := ih (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hlen c' (List.mem_cons_of_mem _ hc'))
        acc2 (acc.length + 1) p2 hsum2_lt hsum2_eq hp2_deg hp2_sz_rest
      have hres_eq : pcEmitSumTail (R := R) cnf curSumIdx acc.length (c :: rest) =
          (.axiomStep (cnf.idxOf c) :: .lincomb 1 curSumIdx 1 acc.length ::
            (pcEmitSumTail (R := R) cnf (acc.length + 1) acc2.length rest).1,
            (pcEmitSumTail (R := R) cnf (acc.length + 1) acc2.length rest).2) := by
        simp only [pcEmitSumTail, hacc2_len]
      have hout_eq : pcLinesAux axioms acc
          (pcEmitSumTail (R := R) cnf curSumIdx acc.length (c :: rest)).1 =
          pcLinesAux axioms acc2
            (pcEmitSumTail (R := R) cnf (acc.length + 1) acc2.length rest).1 := by
        rw [hres_eq, pcLinesAux, hstep1]
        change pcLinesAux axioms acc1 (.lincomb 1 curSumIdx 1 acc.length :: _) = _
        rw [pcLinesAux, hstep2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hres_eq]; simp only [List.length_cons]; rw [hrec.1]; omega
      · rw [hout_eq, hres_eq]; exact hrec.2.1
      · rw [hout_eq, hres_eq, hrec.2.2.1]
        dsimp only [p2, p1]
        simp only [List.map_cons, List.sum_cons]
        ring
      · intro q hq
        rw [hout_eq] at hq
        rcases hrec.2.2.2 q hq with hq2 | hbd
        · simp only [acc2, acc1, List.mem_append, List.mem_singleton] at hq2
          rcases hq2 with (hq0 | rfl) | rfl
          · exact Or.inl hq0
          · exact Or.inr ⟨hc_deg, le_trans hc_sz (by omega)⟩
          · exact Or.inr ⟨hp2_deg, by omega⟩
        · exact Or.inr hbd

private theorem pcEmitSumClauses_spec {R : Type} [CommRing R] {m : Nat}
    (cnf : CNF m) (cs : List (Clause m))
    (hmem : ∀ c ∈ cs, c ∈ cnf)
    (hlen : ∀ c ∈ cs, c.length ≤ 6)
    (hclen : cs.length ≤ 8)
    (acc : List (MvPolynomial (Fin m) R)) :
    let axioms := cnf.map (clausePoly R)
    let res := pcEmitSumClauses (R := R) cnf cs acc.length
    let out := pcLinesAux axioms acc res.1
    res.1.length ≤ 2 * cs.length + 1 ∧
    res.2 < out.length ∧
    out.getD res.2 0 = (cs.map (clausePoly R)).sum ∧
    ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 512) := by
  intro axioms
  cases cs with
  | nil =>
      simp only [pcEmitSumClauses, pcLinesAux, List.length_nil, List.length_cons,
        List.map_nil, List.sum_nil]
      have hstep : pcEvalStep axioms acc (.lincomb (0 : R) 0 0 0) = 0 := by
        simp [pcEvalStep]
      rw [hstep]
      refine ⟨by omega, by simp, ?_, fun q hq => ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      · simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact Or.inl hq
        · exact Or.inr ⟨by simp [polyDeg], by simp [polySize]⟩
  | cons c rest =>
      have hc_mem : c ∈ cnf := hmem c List.mem_cons_self
      have hc_len : c.length ≤ 6 := hlen c List.mem_cons_self
      have hidx_lt : cnf.idxOf c < cnf.length := List.idxOf_lt_length_of_mem hc_mem
      have hget_ax : axioms.getD (cnf.idxOf c) 0 = clausePoly R c := by
        dsimp only [axioms]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hidx_lt, Option.map_some, Option.getD_some,
          List.getElem_idxOf]
      have hc_deg : polyDeg (clausePoly R c) ≤ 6 :=
        le_trans (polyDeg_clausePoly_le R c) hc_len
      have hc_sz : polySize (clausePoly R c) ≤ 64 :=
        le_trans (polySize_clausePoly_le R c) (Nat.pow_le_pow_right (by decide) hc_len)
      let p1 := clausePoly R c
      let acc1 := acc ++ [p1]
      have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
      have hcur_lt : acc.length < acc1.length := by rw [hacc1_len]; omega
      have hcur_eq : acc1.getD acc.length 0 = p1 := by
        dsimp only [acc1]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      have hsz_rest : polySize p1 + rest.length * 64 ≤ 512 := by
        dsimp only [p1]; simp only [List.length_cons] at hclen; omega
      have htail := pcEmitSumTail_spec (R := R) cnf rest
        (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hlen c' (List.mem_cons_of_mem _ hc'))
        acc1 acc.length p1 hcur_lt hcur_eq hc_deg hsz_rest
      have hstep0 : pcEvalStep axioms acc (.axiomStep (cnf.idxOf c)) = p1 := by
        simpa [pcEvalStep] using hget_ax
      have hres_eq : pcEmitSumClauses (R := R) cnf (c :: rest) acc.length =
          (.axiomStep (cnf.idxOf c) ::
            (pcEmitSumTail (R := R) cnf acc.length acc1.length rest).1,
            (pcEmitSumTail (R := R) cnf acc.length acc1.length rest).2) := by
        simp only [pcEmitSumClauses, hacc1_len]
      have hout_eq : pcLinesAux axioms acc
          (pcEmitSumClauses (R := R) cnf (c :: rest) acc.length).1 =
          pcLinesAux axioms acc1 (pcEmitSumTail (R := R) cnf acc.length acc1.length rest).1 := by
        rw [hres_eq, pcLinesAux, hstep0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hres_eq]; simp only [List.length_cons]; rw [htail.1]; omega
      · rw [hout_eq, hres_eq]; exact htail.2.1
      · rw [hout_eq, hres_eq, htail.2.2.1]; simp [p1]
      · intro q hq
        rw [hout_eq] at hq
        rcases htail.2.2.2 q hq with hq1 | hbd
        · simp only [acc1, List.mem_append, List.mem_singleton] at hq1
          rcases hq1 with hq0 | rfl
          · exact Or.inl hq0
          · exact Or.inr ⟨hc_deg, le_trans hc_sz (by omega)⟩
        · exact Or.inr hbd

private noncomputable def pcEmitMulG (R : Type) [CommRing R] {n : Nat}
    (x : Fin n) (idxP nextIdx : Nat) : List (PCStep R (2 * n + n)) × Nat :=
  ( [ .mulVar idxP (liftX0 (B := n) x),
      .mulVar nextIdx (liftSel (n := n) (B := n) x),
      .mulVar idxP (liftX1 (B := n) x),
      .mulVar (nextIdx + 2) (liftSel (n := n) (B := n) x),
      .lincomb 1 nextIdx (-1) (nextIdx + 1),
      .lincomb 1 (nextIdx + 4) 1 (nextIdx + 3) ],
    nextIdx + 5 )

private noncomputable def pcEmitMulOneSubG (R : Type) [CommRing R] {n : Nat}
    (x : Fin n) (idxP nextIdx : Nat) : List (PCStep R (2 * n + n)) × Nat :=
  let res := pcEmitMulG R x idxP nextIdx
  (res.1 ++ [.lincomb 1 idxP (-1) res.2], nextIdx + 6)

private theorem pcEmitMulG_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin (2 * n + n)) R))
    (acc : List (MvPolynomial (Fin (2 * n + n)) R))
    (x : Fin n) (idxP : Nat) (p : MvPolynomial (Fin (2 * n + n)) R)
    (hidx_lt : idxP < acc.length) (hidx_eq : acc.getD idxP 0 = p)
    (hdeg : polyDeg p ≤ 4) (hsz : polySize p ≤ 16) :
    let res := pcEmitMulG R x idxP acc.length
    let out := pcLinesAux axioms acc res.1
    res.1.length = 6 ∧
    res.2 < out.length ∧
    out.getD res.2 0 = liftG R x * p ∧
    ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 48) := by
  let x0 := MvPolynomial.X (R := R) (liftX0 (B := n) x)
  let x1 := MvPolynomial.X (R := R) (liftX1 (B := n) x)
  let xs := MvPolynomial.X (R := R) (liftSel (n := n) (B := n) x)
  let q0 := x0 * p
  let q1 := xs * q0
  let q2 := x1 * p
  let q3 := xs * q2
  let q4 := q0 - q1
  let q5 := q4 + q3
  let acc1 := acc ++ [q0]
  let acc2 := acc1 ++ [q1]
  let acc3 := acc2 ++ [q2]
  let acc4 := acc3 ++ [q3]
  let acc5 := acc4 ++ [q4]
  let acc6 := acc5 ++ [q5]
  have hs0 : pcEvalStep axioms acc (.mulVar idxP (liftX0 (B := n) x)) = q0 := by
    simp only [pcEvalStep, hidx_eq, q0, x0]
  have hs1 : pcEvalStep axioms acc1 (.mulVar acc.length (liftSel (n := n) (B := n) x)) = q1 := by
    have hg : acc1.getD acc.length 0 = q0 := by
      dsimp only [acc1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    simp only [pcEvalStep, hg, q1, xs]
  have hs2 : pcEvalStep axioms acc2 (.mulVar idxP (liftX1 (B := n) x)) = q2 := by
    have hg : acc2.getD idxP 0 = p := by
      dsimp only [acc2, acc1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left hidx_lt, ← List.getD_eq_getElem?_getD, hidx_eq]
    simp only [pcEvalStep, hg, q2, x1]
  have hs3 :
      pcEvalStep axioms acc3 (.mulVar (acc.length + 2) (liftSel (n := n) (B := n) x)) = q3 := by
    have hg : acc3.getD (acc.length + 2) 0 = q2 := by
      have hl : acc2.length = acc.length + 2 := by simp [acc2, acc1]
      dsimp only [acc3]
      rw [← hl, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    simp only [pcEvalStep, hg, q3, xs]
  have hs4 : pcEvalStep axioms acc4 (.lincomb 1 acc.length (-1) (acc.length + 1)) = q4 := by
    have hg0 : acc4.getD acc.length 0 = q0 := by
      have hl1 : acc1.length = acc.length + 1 := by simp [acc1]
      have hl2 : acc2.length = acc.length + 2 := by simp [acc2, acc1]
      have hl3 : acc3.length = acc.length + 3 := by simp [acc3, acc2, acc1]
      dsimp only [acc4, acc3, acc2, acc1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
        List.getElem?_append_left (by simp), List.getElem?_append_left (by simp),
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hg1 : acc4.getD (acc.length + 1) 0 = q1 := by
      dsimp only [acc4, acc3, acc2]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [acc1]),
        List.getElem?_append_left (by simp [acc1]),
        List.getElem?_append_right (by simp [acc1]), show acc.length + 1 - acc1.length = 0 by
          simp [acc1], List.getElem?_cons_zero, Option.getD_some]
    simp only [pcEvalStep, hg0, hg1, one_smul, neg_smul, q4, sub_eq_add_neg]
  have hs5 : pcEvalStep axioms acc5 (.lincomb 1 (acc.length + 4) 1 (acc.length + 3)) = q5 := by
    have hg4 : acc5.getD (acc.length + 4) 0 = q4 := by
      have hl : acc4.length = acc.length + 4 := by simp [acc4, acc3, acc2, acc1]
      dsimp only [acc5]
      rw [← hl, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    have hg3 : acc5.getD (acc.length + 3) 0 = q3 := by
      have hl3 : acc3.length = acc.length + 3 := by simp [acc3, acc2, acc1]
      dsimp only [acc5, acc4]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hl3]),
        ← hl3, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    simp only [pcEvalStep, hg4, hg3, one_smul, q5]
  have hout : pcLinesAux axioms acc (pcEmitMulG R x idxP acc.length).1 = acc6 := by
    dsimp only [pcEmitMulG]
    rw [pcLinesAux, hs0]; change pcLinesAux axioms acc1 _ = acc6
    rw [pcLinesAux, hs1]; change pcLinesAux axioms acc2 _ = acc6
    rw [pcLinesAux, hs2]; change pcLinesAux axioms acc3 _ = acc6
    rw [pcLinesAux, hs3]; change pcLinesAux axioms acc4 _ = acc6
    rw [pcLinesAux, hs4]; change pcLinesAux axioms acc5 _ = acc6
    rw [pcLinesAux, hs5]; rfl
  have hdx0 : polyDeg x0 ≤ 1 := polyDeg_X_le _
  have hdx1 : polyDeg x1 ≤ 1 := polyDeg_X_le _
  have hdxs : polyDeg xs ≤ 1 := polyDeg_X_le _
  have hsx0 : polySize x0 ≤ 1 := polySize_X_le _
  have hsx1 : polySize x1 ≤ 1 := polySize_X_le _
  have hsxs : polySize xs ≤ 1 := polySize_X_le _
  have hq0d : polyDeg q0 ≤ 5 :=
    le_trans (MvPolynomial.totalDegree_mul x0 p) (Nat.add_le_add hdx0 hdeg)
  have hq0s : polySize q0 ≤ 16 :=
    le_trans (polySize_mul_le x0 p) (by simpa using Nat.mul_le_mul hsx0 hsz)
  have hq1d : polyDeg q1 ≤ 6 :=
    le_trans (MvPolynomial.totalDegree_mul xs q0) (Nat.add_le_add hdxs hq0d)
  have hq1s : polySize q1 ≤ 16 :=
    le_trans (polySize_mul_le xs q0) (by simpa using Nat.mul_le_mul hsxs hq0s)
  have hq2d : polyDeg q2 ≤ 5 :=
    le_trans (MvPolynomial.totalDegree_mul x1 p) (Nat.add_le_add hdx1 hdeg)
  have hq2s : polySize q2 ≤ 16 :=
    le_trans (polySize_mul_le x1 p) (by simpa using Nat.mul_le_mul hsx1 hsz)
  have hq3d : polyDeg q3 ≤ 6 :=
    le_trans (MvPolynomial.totalDegree_mul xs q2) (Nat.add_le_add hdxs hq2d)
  have hq3s : polySize q3 ≤ 16 :=
    le_trans (polySize_mul_le xs q2) (by simpa using Nat.mul_le_mul hsxs hq2s)
  have hq4d : polyDeg q4 ≤ 6 := le_trans (polyDeg_sub_le' q0 q1) (max_le (le_trans hq0d (by omega)) hq1d)
  have hq4s : polySize q4 ≤ 32 := le_trans (polySize_sub_le' q0 q1) (by omega)
  have hq5d : polyDeg q5 ≤ 6 := le_trans (MvPolynomial.totalDegree_add q4 q3) (max_le hq4d hq3d)
  have hq5s : polySize q5 ≤ 48 := le_trans (polySize_add_le q4 q3) (by omega)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hout]; simp only [acc6, acc5, acc4, acc3, acc2, acc1, List.length_append,
      List.length_singleton, pcEmitMulG]; omega
  · rw [hout]
    have hl5 : acc5.length = acc.length + 5 := by simp [acc5, acc4, acc3, acc2, acc1]
    have hget : acc6.getD (acc.length + 5) 0 = q5 := by
      dsimp only [acc6]
      rw [← hl5, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    rw [show (pcEmitMulG R x idxP acc.length).2 = acc.length + 5 from rfl, hget]
    dsimp only [q5, q4, q3, q2, q1, q0, x0, x1, xs]
    rw [liftG_eq]; ring
  · intro q hq
    rw [hout] at hq
    simp only [acc6, acc5, acc4, acc3, acc2, acc1, List.mem_append, List.mem_singleton] at hq
    rcases hq with (((((hq | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact Or.inl hq
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

private theorem pcEmitMulOneSubG_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin (2 * n + n)) R))
    (acc : List (MvPolynomial (Fin (2 * n + n)) R))
    (x : Fin n) (idxP : Nat) (p : MvPolynomial (Fin (2 * n + n)) R)
    (hidx_lt : idxP < acc.length) (hidx_eq : acc.getD idxP 0 = p)
    (hdeg : polyDeg p ≤ 2) (hsz : polySize p ≤ 4) :
    let res := pcEmitMulOneSubG R x idxP acc.length
    let out := pcLinesAux axioms acc res.1
    res.1.length = 7 ∧
    res.2 < out.length ∧
    out.getD res.2 0 = (1 - liftG R x) * p ∧
    ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 48) := by
  have hmul := pcEmitMulG_spec axioms acc x idxP p hidx_lt hidx_eq (by omega) (by omega)
  let acc1 := pcLinesAux axioms acc (pcEmitMulG R x idxP acc.length).1
  have hacc1_len : acc1.length = acc.length + 6 := by
    dsimp only [acc1]; rw [pcLinesAux_length_eq, hmul.1]
  have hget_p : acc1.getD idxP 0 = p := by
    rw [pcLinesAux_getD_lt axioms acc _ idxP hidx_lt, hidx_eq]
  have hget_gp : acc1.getD (acc.length + 5) 0 = liftG R x * p := hmul.2.2.1
  let r := (1 - liftG R x) * p
  have hstep : pcEvalStep axioms acc1 (.lincomb 1 idxP (-1) (pcEmitMulG R x idxP acc.length).2) = r := by
    change pcEvalStep axioms acc1 (.lincomb 1 idxP (-1) (acc.length + 5)) = r
    simp only [pcEvalStep, hget_p, hget_gp, one_smul, neg_smul, r]
    ring
  have hout : pcLinesAux axioms acc (pcEmitMulOneSubG R x idxP acc.length).1 = acc1 ++ [r] := by
    dsimp only [pcEmitMulOneSubG]
    rw [pcLinesAux_append, pcLinesAux, hstep, pcLinesAux]
  obtain ⟨hd1g, hs1g⟩ := liftOneSubG_deg_size R x
  have hrd : polyDeg r ≤ 4 := le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hd1g hdeg)
  have hrs : polySize r ≤ 16 := le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hs1g hsz)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [pcEmitMulOneSubG]; simp [hmul.1]
  · rw [hout, List.length_append, List.length_singleton, hacc1_len]
    dsimp only [pcEmitMulOneSubG]; omega
  · rw [hout]
    dsimp only [pcEmitMulOneSubG]
    rw [← hacc1_len, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  · intro q hq
    rw [hout, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq1 | rfl
    · exact hmul.2.2.2 q hq1
    · exact Or.inr ⟨le_trans hrd (by omega), le_trans hrs (by omega)⟩

private theorem peb_blockLift_subset {G : PebDAG} {c : Clause G.numVerts} (hc : c ∈ pebCNF G) :
    ∀ c' ∈ blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) c,
      c' ∈ blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G) := by
  intro c' hc'
  exact List.mem_flatMap.mpr ⟨c, hc, hc'⟩

private theorem peb_blockLift_clause_len {G : PebDAG} {c : Clause G.numVerts} (hc : c ∈ pebCNF G) :
    ∀ c' ∈ blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) c, c'.length ≤ 6 := by
  intro c' hc'
  exact blockLiftPeb_clause_length_le_6 G (peb_blockLift_subset hc c' hc')

private theorem peb_blockLift_len {G : PebDAG} {c : Clause G.numVerts} (hc : c ∈ pebCNF G) :
    (blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) c).length ≤ 8 := by
  rw [blockLiftClause_length]
  exact le_trans (Nat.pow_le_pow_right (by decide) (blockWidth_pebCNF_le_3 G hc)) (by decide)

private noncomputable def pcStepSource {R : Type} [CommRing R] (G : PebDAG)
    (v : Fin G.numVerts) (idxOf : Fin G.numVerts → Nat) (n0 : Nat) :
    List (PCStep R (2 * G.numVerts + G.numVerts)) × (Fin G.numVerts → Nat) × Nat :=
  let cnf := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
  let cs := blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebVertexClause G v)
  let resS := pcEmitSumClauses (R := R) cnf cs n0
  let idxOf' := fun z : Fin G.numVerts => if z = v then resS.2 else idxOf z
  (resS.1, idxOf', n0 + resS.1.length)

private noncomputable def pcStepInternal {R : Type} [CommRing R] (G : PebDAG)
    (v u w : Fin G.numVerts) (idxOf : Fin G.numVerts → Nat) (n0 : Nat) :
    List (PCStep R (2 * G.numVerts + G.numVerts)) × (Fin G.numVerts → Nat) × Nat :=
  let cnf := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
  let cs := blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebVertexClause G v)
  let resS := pcEmitSumClauses (R := R) cnf cs n0
  let n1 := n0 + resS.1.length
  let resU := pcEmitMulOneSubG R v (idxOf u) n1
  let n2 := n1 + resU.1.length
  let resW := pcEmitMulOneSubG R v (idxOf w) n2
  let n3 := n2 + resW.1.length
  let resG := pcEmitMulG R u resW.2 n3
  let n4 := n3 + resG.1.length
  let stTail : List (PCStep R (2 * G.numVerts + G.numVerts)) :=
    [.lincomb 1 resU.2 1 resG.2, .lincomb 1 n4 1 resS.2]
  let idxOf' := fun z : Fin G.numVerts => if z = v then n4 + 1 else idxOf z
  (resS.1 ++ resU.1 ++ resW.1 ++ resG.1 ++ stTail, idxOf', n4 + 2)

private noncomputable def pcBuildPebLoop {R : Type} [CommRing R] (G : PebDAG) :
    (k : Nat) → k ≤ G.numVerts → (Fin G.numVerts → Nat) → Nat →
      List (PCStep R (2 * G.numVerts + G.numVerts)) × (Fin G.numVerts → Nat) × Nat
  | 0, _, idxOf, nextIdx => ([], idxOf, nextIdx)
  | k + 1, hk, idxOf, nextIdx =>
      let prev := pcBuildPebLoop G k (Nat.le_of_lt hk) idxOf nextIdx
      let v : Fin G.numVerts := ⟨k, hk⟩
      let step := match G.parents v with
        | none => pcStepSource (R := R) G v prev.2.1 prev.2.2
        | some (u, w) => pcStepInternal (R := R) G v u w prev.2.1 prev.2.2
      (prev.1 ++ step.1, step.2.1, step.2.2)

private theorem pcStepSource_spec {R : Type} [CommRing R] (G : PebDAG)
    (v : Fin G.numVerts) (hpar : G.parents v = none)
    (idxOf : Fin G.numVerts → Nat)
    (acc : List (MvPolynomial (Fin (2 * G.numVerts + G.numVerts)) R)) :
    let cnf := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
    let axioms := cnf.map (clausePoly R)
    let step := pcStepSource (R := R) G v idxOf acc.length
    let out := pcLinesAux axioms acc step.1
    step.2.2 = out.length ∧
    step.1.length ≤ 39 ∧
    step.2.1 v < out.length ∧
    out.getD (step.2.1 v) 0 = 1 - liftG R v ∧
    (∀ z : Fin G.numVerts, z ≠ v → step.2.1 z = idxOf z) ∧
    ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 576) := by
  intro cnf axioms
  let cs := blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebVertexClause G v)
  have hv_cnf : pebVertexClause G v ∈ pebCNF G := by
    simp only [pebCNF, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_finRange v, rfl⟩
  have hsum := pcEmitSumClauses_spec (R := R) cnf cs (peb_blockLift_subset hv_cnf)
    (peb_blockLift_clause_len hv_cnf) (peb_blockLift_len hv_cnf) acc
  let resS := pcEmitSumClauses (R := R) cnf cs acc.length
  let out := pcLinesAux axioms acc resS.1
  have hout_len : out.length = acc.length + resS.1.length := pcLinesAux_length_eq axioms acc resS.1
  have hsum_val : out.getD resS.2 0 = 1 - liftG R v := by
    rw [hsum.2.2.1]; exact liftPoly_pebSource R hpar
  have hcs_num : cs.length ≤ 8 := peb_blockLift_len hv_cnf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pcStepSource]; exact hout_len.symm
  · dsimp only [pcStepSource]
    change (pcEmitSumClauses cnf cs acc.length).1.length ≤ 39
    have h1 := hsum.1
    omega
  · dsimp only [pcStepSource]; simp only [↓reduceIte]; exact hsum.2.1
  · dsimp only [pcStepSource]; simp only [↓reduceIte]; exact hsum_val
  · intro z hzv; dsimp only [pcStepSource]; simp only [hzv, ↓reduceIte]
  · intro q hq
    rcases hsum.2.2.2 q hq with hqa | hbd
    · exact Or.inl hqa
    · exact Or.inr ⟨hbd.1, le_trans hbd.2 (by omega)⟩

private theorem pcStepInternal_spec {R : Type} [CommRing R] (G : PebDAG)
    (v u w : Fin G.numVerts) (hpar : G.parents v = some (u, w))
    (idxOf : Fin G.numVerts → Nat)
    (acc : List (MvPolynomial (Fin (2 * G.numVerts + G.numVerts)) R))
    (hu_lt : idxOf u < acc.length) (hu_eq : acc.getD (idxOf u) 0 = 1 - liftG R u)
    (hw_lt : idxOf w < acc.length) (hw_eq : acc.getD (idxOf w) 0 = 1 - liftG R w) :
    let cnf := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
    let axioms := cnf.map (clausePoly R)
    let step := pcStepInternal (R := R) G v u w idxOf acc.length
    let out := pcLinesAux axioms acc step.1
    step.2.2 = out.length ∧
    step.1.length ≤ 39 ∧
    step.2.1 v < out.length ∧
    out.getD (step.2.1 v) 0 = 1 - liftG R v ∧
    (∀ z : Fin G.numVerts, z ≠ v → step.2.1 z = idxOf z) ∧
    ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 576) := by
  intro cnf axioms
  let cs := blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebVertexClause G v)
  have hv_cnf : pebVertexClause G v ∈ pebCNF G := by
    simp only [pebCNF, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_finRange v, rfl⟩
  have hcs_num : cs.length ≤ 8 := peb_blockLift_len hv_cnf
  obtain ⟨hd1g, hs1g⟩ := liftOneSubG_deg_size R v
  obtain ⟨hdu, hsu⟩ := liftOneSubG_deg_size R u
  obtain ⟨hdw, hsw⟩ := liftOneSubG_deg_size R w
  let n0 := acc.length
  let resS := pcEmitSumClauses (R := R) cnf cs n0
  let acc1 := pcLinesAux axioms acc resS.1
  let n1 := n0 + resS.1.length
  have hS := pcEmitSumClauses_spec (R := R) cnf cs (peb_blockLift_subset hv_cnf)
    (peb_blockLift_clause_len hv_cnf) hcs_num acc
  have hn1 : n1 = acc1.length := (pcLinesAux_length_eq axioms acc resS.1).symm
  have hS_val : acc1.getD resS.2 0 = liftG R u * (liftG R w * (1 - liftG R v)) := by
    rw [hS.2.2.1]; exact liftPoly_pebInternal R hpar
  have hu1_lt : idxOf u < acc1.length := lt_of_lt_of_le hu_lt (pcLinesAux_length_ge _ _ _)
  have hu1_eq : acc1.getD (idxOf u) 0 = 1 - liftG R u := by
    rw [pcLinesAux_getD_lt axioms acc _ _ hu_lt, hu_eq]
  let resU := pcEmitMulOneSubG R v (idxOf u) n1
  let acc2 := pcLinesAux axioms acc1 resU.1
  let n2 := n1 + resU.1.length
  have hU : resU.1.length = 7 ∧ resU.2 < acc2.length ∧
      acc2.getD resU.2 0 = (1 - liftG R v) * (1 - liftG R u) ∧
      ∀ q ∈ acc2, q ∈ acc1 ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 48) := by
    have hU0 := pcEmitMulOneSubG_spec axioms acc1 v (idxOf u) (1 - liftG R u) hu1_lt hu1_eq hdu hsu
    dsimp only [resU, acc2]; rw [hn1]; exact hU0
  have hn2 : n2 = acc2.length := by
    rw [pcLinesAux_length_eq axioms acc1 resU.1, ← hn1]
  have hw1_lt : idxOf w < acc1.length := lt_of_lt_of_le hw_lt (pcLinesAux_length_ge _ _ _)
  have hw2_lt : idxOf w < acc2.length := lt_of_lt_of_le hw1_lt (pcLinesAux_length_ge _ _ _)
  have hw2_eq : acc2.getD (idxOf w) 0 = 1 - liftG R w := by
    rw [pcLinesAux_getD_lt axioms acc1 _ _ hw1_lt, pcLinesAux_getD_lt axioms acc _ _ hw_lt, hw_eq]
  let resW := pcEmitMulOneSubG R v (idxOf w) n2
  let acc3 := pcLinesAux axioms acc2 resW.1
  let n3 := n2 + resW.1.length
  have hW : resW.1.length = 7 ∧ resW.2 < acc3.length ∧
      acc3.getD resW.2 0 = (1 - liftG R v) * (1 - liftG R w) ∧
      ∀ q ∈ acc3, q ∈ acc2 ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 48) := by
    have hW0 := pcEmitMulOneSubG_spec axioms acc2 v (idxOf w) (1 - liftG R w) hw2_lt hw2_eq hdw hsw
    dsimp only [resW, acc3]; rw [hn2]; exact hW0
  have hn3 : n3 = acc3.length := by
    rw [pcLinesAux_length_eq axioms acc2 resW.1, ← hn2]
  have hW_deg : polyDeg ((1 - liftG R v) * (1 - liftG R w)) ≤ 4 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hd1g hdw)
  have hW_sz : polySize ((1 - liftG R v) * (1 - liftG R w)) ≤ 16 :=
    le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hs1g hsw)
  let resG := pcEmitMulG R u resW.2 n3
  let acc4 := pcLinesAux axioms acc3 resG.1
  let n4 := n3 + resG.1.length
  have hG : resG.1.length = 6 ∧ resG.2 < acc4.length ∧
      acc4.getD resG.2 0 = liftG R u * ((1 - liftG R v) * (1 - liftG R w)) ∧
      ∀ q ∈ acc4, q ∈ acc3 ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 48) := by
    have hG0 := pcEmitMulG_spec axioms acc3 u resW.2 ((1 - liftG R v) * (1 - liftG R w))
      hW.2.1 hW.2.2.1 hW_deg hW_sz
    dsimp only [resG, acc4]; rw [hn3]; exact hG0
  have hn4 : n4 = acc4.length := by
    rw [pcLinesAux_length_eq axioms acc3 resG.1, ← hn3]
  let pB := (1 - liftG R v) * (1 - liftG R u)
  let pC := liftG R u * ((1 - liftG R v) * (1 - liftG R w))
  let pA := liftG R u * (liftG R w * (1 - liftG R v))
  let pBC := pB + pC
  let pBCA := pBC + pA
  have hU3_lt : resU.2 < acc3.length := lt_of_lt_of_le hU.2.1 (pcLinesAux_length_ge _ _ _)
  have hgetU4 : acc4.getD resU.2 0 = pB := by
    rw [pcLinesAux_getD_lt axioms acc3 _ _ hU3_lt,
      pcLinesAux_getD_lt axioms acc2 _ _ hU.2.1, hU.2.2.1]
  have hgetG4 : acc4.getD resG.2 0 = pC := hG.2.2.1
  have hstep1 : pcEvalStep axioms acc4 (.lincomb 1 resU.2 1 resG.2) = pBC := by
    simp only [pcEvalStep, hgetU4, hgetG4, one_smul, pBC]
  let acc5 := acc4 ++ [pBC]
  have hgetBC5 : acc5.getD n4 0 = pBC := by
    dsimp only [acc5]
    rw [hn4, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  have hS2_lt : resS.2 < acc2.length := lt_of_lt_of_le hS.2.1 (pcLinesAux_length_ge _ _ _)
  have hS3_lt : resS.2 < acc3.length := lt_of_lt_of_le hS2_lt (pcLinesAux_length_ge _ _ _)
  have hS4_lt : resS.2 < acc4.length := lt_of_lt_of_le hS3_lt (pcLinesAux_length_ge _ _ _)
  have hgetS5 : acc5.getD resS.2 0 = pA := by
    dsimp only [acc5]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hS4_lt,
      ← List.getD_eq_getElem?_getD,
      pcLinesAux_getD_lt axioms acc3 _ _ hS3_lt,
      pcLinesAux_getD_lt axioms acc2 _ _ hS2_lt,
      pcLinesAux_getD_lt axioms acc1 _ _ hS.2.1, hS_val]
  have hstep2 : pcEvalStep axioms acc5 (.lincomb 1 n4 1 resS.2) = pBCA := by
    simp only [pcEvalStep, hgetBC5, hgetS5, one_smul, pBCA]
  have hpBCA_eq : pBCA = 1 - liftG R v := by dsimp only [pBCA, pBC, pB, pC, pA]; ring
  let stTail : List (PCStep R (2 * G.numVerts + G.numVerts)) :=
    [.lincomb 1 resU.2 1 resG.2, .lincomb 1 n4 1 resS.2]
  let out := acc5 ++ [pBCA]
  have h12 : pcLinesAux axioms acc (resS.1 ++ resU.1) = acc2 := pcLinesAux_append _ _ _ _
  have h123 : pcLinesAux axioms acc (resS.1 ++ resU.1 ++ resW.1) = acc3 := by
    rw [pcLinesAux_append, h12]
  have h1234 : pcLinesAux axioms acc (resS.1 ++ resU.1 ++ resW.1 ++ resG.1) = acc4 := by
    rw [pcLinesAux_append, h123]
  have hfull_eq : pcLinesAux axioms acc (pcStepInternal (R := R) G v u w idxOf acc.length).1 =
      out := by
    dsimp only [pcStepInternal]
    change pcLinesAux axioms acc (resS.1 ++ resU.1 ++ resW.1 ++ resG.1 ++ stTail) = out
    rw [pcLinesAux_append, h1234]
    dsimp only [stTail]
    rw [pcLinesAux, hstep1]
    change pcLinesAux axioms acc5 [.lincomb 1 n4 1 resS.2] = out
    rw [pcLinesAux, hstep2, pcLinesAux]
  have hdB : polyDeg pB ≤ 4 := le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hd1g hdu)
  have hsB : polySize pB ≤ 16 := le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hs1g hsu)
  obtain ⟨hdGu, hsGu⟩ := liftG_deg_size R u
  have hdC : polyDeg pC ≤ 6 := le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hdGu hW_deg)
  have hsC : polySize pC ≤ 48 := le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hsGu hW_sz)
  have hdBC : polyDeg pBC ≤ 6 :=
    le_trans (MvPolynomial.totalDegree_add pB pC) (max_le (le_trans hdB (by omega)) hdC)
  have hsBC : polySize pBC ≤ 64 := le_trans (polySize_add_le pB pC) (by omega)
  have hout_len : out.length = n4 + 2 := by
    dsimp only [out, acc5]; simp only [List.length_append, List.length_singleton, ← hn4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfull_eq, hout_len]; rfl
  · change (resS.1 ++ resU.1 ++ resW.1 ++ resG.1 ++ stTail).length ≤ 39
    simp only [List.length_append, stTail, List.length_cons, List.length_nil]
    have h1 : resS.1.length ≤ 2 * cs.length + 1 := hS.1
    have h2 := hU.1; have h3 := hW.1; have h4 := hG.1
    omega
  · rw [hfull_eq, hout_len]
    dsimp only [pcStepInternal]; simp only [↓reduceIte]
    change n4 + 1 < n4 + 2
    omega
  · rw [hfull_eq]
    dsimp only [pcStepInternal, out, acc5]
    simp only [↓reduceIte]
    have hl5 : (acc4 ++ [pBC]).length = n4 + 1 := by simp [← hn4]
    rw [← hl5, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hpBCA_eq]
  · intro z hzv; dsimp only [pcStepInternal]; simp only [hzv, ↓reduceIte]
  · intro q hq
    rw [hfull_eq] at hq
    simp only [out, acc5, List.mem_append, List.mem_singleton] at hq
    rcases hq with (hq4 | rfl) | rfl
    · rcases hG.2.2.2 q hq4 with hq3 | hbd
      · rcases hW.2.2.2 q hq3 with hq2 | hbd
        · rcases hU.2.2.2 q hq2 with hq1 | hbd
          · rcases hS.2.2.2 q hq1 with hq0 | hbd
            · exact Or.inl hq0
            · exact Or.inr ⟨hbd.1, le_trans hbd.2 (by omega)⟩
          · exact Or.inr ⟨hbd.1, le_trans hbd.2 (by omega)⟩
        · exact Or.inr ⟨hbd.1, le_trans hbd.2 (by omega)⟩
      · exact Or.inr ⟨hbd.1, le_trans hbd.2 (by omega)⟩
    · exact Or.inr ⟨hdBC, le_trans hsBC (by omega)⟩
    · rw [hpBCA_eq]; exact Or.inr ⟨le_trans hd1g (by omega), le_trans hs1g (by omega)⟩

private theorem pcBuildPebLoop_spec {R : Type} [CommRing R] (G : PebDAG) :
    ∀ (k : Nat) (hk : k ≤ G.numVerts),
      let cnf := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
      let axioms := cnf.map (clausePoly R)
      let res := pcBuildPebLoop (R := R) G k hk (fun _ => 0) 0
      let out := pcLinesAux axioms [] res.1
      res.2.2 = out.length ∧
      res.1.length ≤ 39 * k ∧
      (∀ z : Fin G.numVerts, z.val < k →
        res.2.1 z < out.length ∧ out.getD (res.2.1 z) 0 = 1 - liftG R z) ∧
      ∀ q ∈ out, polyDeg q ≤ 6 ∧ polySize q ≤ 576 := by
  intro k
  induction k with
  | zero =>
      intro hk cnf axioms
      dsimp only [pcBuildPebLoop, pcLinesAux]
      exact ⟨rfl, Nat.zero_le 0, fun z hz => by omega, fun q hq => by simp at hq⟩
  | succ k ih =>
      intro hk cnf axioms
      have hprev := ih (Nat.le_of_lt hk)
      dsimp only at hprev
      set prev := pcBuildPebLoop (R := R) G k (Nat.le_of_lt hk) (fun _ => 0) 0
      let acc := pcLinesAux axioms [] prev.1
      have hacc_len : acc.length = prev.2.2 := hprev.1.symm
      let v : Fin G.numVerts := ⟨k, hk⟩
      have hstep_gen :
          let step := match G.parents v with
            | none => pcStepSource (R := R) G v prev.2.1 acc.length
            | some (u, w) => pcStepInternal (R := R) G v u w prev.2.1 acc.length
          let out := pcLinesAux axioms acc step.1
          step.2.2 = out.length ∧
          step.1.length ≤ 39 ∧
          step.2.1 v < out.length ∧
          out.getD (step.2.1 v) 0 = 1 - liftG R v ∧
          (∀ z : Fin G.numVerts, z ≠ v → step.2.1 z = prev.2.1 z) ∧
          ∀ q ∈ out, q ∈ acc ∨ (polyDeg q ≤ 6 ∧ polySize q ≤ 576) := by
        cases hpar : G.parents v with
        | none => exact pcStepSource_spec G v hpar prev.2.1 acc
        | some uw =>
            rcases uw with ⟨u, w⟩
            have hac := G.acyclic v u w hpar
            obtain ⟨hu_lt, hu_eq⟩ := hprev.2.2.1 u hac.1
            obtain ⟨hw_lt, hw_eq⟩ := hprev.2.2.1 w hac.2
            exact pcStepInternal_spec G v u w hpar prev.2.1 acc hu_lt hu_eq hw_lt hw_eq
      dsimp only at hstep_gen
      let step := match G.parents v with
        | none => pcStepSource (R := R) G v prev.2.1 acc.length
        | some (u, w) => pcStepInternal (R := R) G v u w prev.2.1 acc.length
      let out := pcLinesAux axioms acc step.1
      have hres_eq : pcBuildPebLoop (R := R) G (k + 1) hk (fun _ => 0) 0 =
          (prev.1 ++ step.1, step.2.1, step.2.2) := by
        dsimp only [pcBuildPebLoop]; rw [← hacc_len]
      have hfull_eq : pcLinesAux axioms [] (prev.1 ++ step.1) = out := pcLinesAux_append _ _ _ _
      rw [hres_eq]
      dsimp only
      rw [hfull_eq]
      refine ⟨hstep_gen.1, ?_, ?_, ?_⟩
      · simp only [List.length_append]
        have h1 := hprev.2.1
        have h2 : step.1.length ≤ 39 := hstep_gen.2.1
        omega
      · intro z hz
        by_cases hzv : z = v
        · subst hzv; exact ⟨hstep_gen.2.2.1, hstep_gen.2.2.2.1⟩
        · have hz_lt : z.val < k := by
            have hne : z.val ≠ k := fun h => hzv (Fin.ext h)
            omega
          obtain ⟨hz_acc, hz_eq⟩ := hprev.2.2.1 z hz_lt
          rw [hstep_gen.2.2.2.2.1 z hzv]
          exact ⟨lt_of_lt_of_le hz_acc (pcLinesAux_length_ge _ _ _),
            by rw [pcLinesAux_getD_lt axioms acc _ _ hz_acc, hz_eq]⟩
      · intro q hq
        rcases hstep_gen.2.2.2.2.2 q hq with hqa | hbd
        · exact hprev.2.2.2 q hqa
        · exact hbd

private theorem foldl_max_le {xs : List Nat} {init B : Nat}
    (hi : init ≤ B) (hx : ∀ y ∈ xs, y ≤ B) : xs.foldl max init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons y ys ih =>
      exact ih (max_le hi (hx y List.mem_cons_self)) fun z hz => hx z (List.mem_cons_of_mem _ hz)

private theorem sum_map_le_mul {α : Type} {f : α → Nat} {B : Nat} (xs : List α)
    (hx : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hx a List.mem_cons_self
      have hr := ih fun b hb => hx b (List.mem_cons_of_mem _ hb)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Constant-Degree (`≤ 6`), Linear-Size `PC_R` Refutation of `blockLiftCNF id (pebCNF G)`:**
Over every commutative ring `R` and every fan-in-`2` DAG `G : PebDAG`, `PC_R` refutes
`blockLiftCNF id (pebCNF G)` in total degree at most `6` and monomial size at most
`23000 * G.numVerts + 11000`. -/
theorem blockLiftPeb_pc_deg6_linear_size (R : Type) [CommRing R] (G : PebDAG) :
    ∃ π : PCProof R ((blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)).map
        (clausePoly R)),
      π.deg ≤ 6 ∧ π.size ≤ 23000 * G.numVerts + 11000 := by
  let cnf := blockLiftCNF (id : Fin G.numVerts → Fin G.numVerts) (pebCNF G)
  let axioms := cnf.map (clausePoly R)
  have hloop := pcBuildPebLoop_spec (R := R) G G.numVerts le_rfl
  dsimp only at hloop
  set loop := pcBuildPebLoop (R := R) G G.numVerts le_rfl (fun _ => 0) 0
  let acc := pcLinesAux axioms [] loop.1
  have hacc_len : acc.length = loop.2.2 := hloop.1.symm
  obtain ⟨hs_lt, hs_eq⟩ := hloop.2.2.1 G.sink G.sink.isLt
  have hsink_cnf : pebSinkClause G ∈ pebCNF G := by
    simp only [pebCNF, List.mem_append, List.mem_singleton]; exact Or.inr True.intro
  let cs := blockLiftClause (id : Fin G.numVerts → Fin G.numVerts) (pebSinkClause G)
  have hcs_mem : ∀ c' ∈ cs, c' ∈ cnf := peb_blockLift_subset hsink_cnf
  have hcs_len : ∀ c' ∈ cs, c'.length ≤ 6 := peb_blockLift_clause_len hsink_cnf
  have hcs_num : cs.length ≤ 8 := peb_blockLift_len hsink_cnf
  have hsum := pcEmitSumClauses_spec (R := R) cnf cs hcs_mem hcs_len hcs_num acc
  let resS := pcEmitSumClauses (R := R) cnf cs acc.length
  let acc1 := pcLinesAux axioms acc resS.1
  have hget_one_sub : acc1.getD (loop.2.1 G.sink) 0 = 1 - liftG R G.sink := by
    rw [pcLinesAux_getD_lt axioms acc _ _ hs_lt, hs_eq]
  have hget_g : acc1.getD resS.2 0 = liftG R G.sink := by
    dsimp only [acc1, resS]; rw [hsum.2.2.1]; exact liftPoly_pebSink R G
  have hstep1 : pcEvalStep axioms acc1 (.lincomb 1 (loop.2.1 G.sink) 1 resS.2) = 1 := by
    simp only [pcEvalStep, hget_one_sub, hget_g, one_smul]
    ring
  let steps := loop.1 ++ resS.1 ++ [.lincomb 1 (loop.2.1 G.sink) 1 resS.2]
  have hlines : pcLines axioms steps = acc1 ++ [1] := by
    dsimp only [pcLines, steps]
    rw [List.append_assoc, pcLinesAux_append]
    change pcLinesAux axioms acc (resS.1 ++ [.lincomb 1 (loop.2.1 G.sink) 1 resS.2]) = acc1 ++ [1]
    rw [pcLinesAux_append]
    change pcLinesAux axioms acc1 [.lincomb 1 (loop.2.1 G.sink) 1 resS.2] = acc1 ++ [1]
    rw [pcLinesAux, hstep1, pcLinesAux]
  have hlast : (pcLines axioms steps).getLast? = some 1 := by
    rw [hlines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  let π : PCProof R axioms := ⟨steps, hlast⟩
  have hall_bd : ∀ q ∈ pcLines axioms steps, polyDeg q ≤ 6 ∧ polySize q ≤ 576 := by
    intro q hq
    rw [hlines, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq1 | rfl
    · rcases hsum.2.2.2 q hq1 with hq0 | hbd
      · exact hloop.2.2.2 q hq0
      · exact ⟨hbd.1, le_trans hbd.2 (by omega)⟩
    · exact ⟨by simp [polyDeg], by simpa [MvPolynomial.C_1] using polySize_C_le (R := R) 1 |>.trans (by decide)⟩
  have hdeg : π.deg ≤ 6 := by
    dsimp only [PCProof.deg]
    refine foldl_max_le (Nat.zero_le 6) fun d hd => ?_
    rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
    exact (hall_bd q hq).1
  have hsteps_len : steps.length ≤ 39 * G.numVerts + 18 := by
    dsimp only [steps]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := hloop.2.1
    have h2 : resS.1.length ≤ 2 * cs.length + 1 := hsum.1
    have hcs2 : cs.length ≤ 8 := hcs_num
    omega
  have hlen_lines : (pcLines axioms steps).length = steps.length := by
    simpa [pcLines] using pcLinesAux_length_eq axioms [] steps
  have hsz : π.size ≤ 23000 * G.numVerts + 11000 := by
    dsimp only [PCProof.size, π]
    have hsum_bd := sum_map_le_mul (f := polySize) (pcLines axioms steps) fun q hq => (hall_bd q hq).2
    rw [hlen_lines] at hsum_bd
    have hmul : steps.length * 576 ≤ (39 * G.numVerts + 18) * 576 :=
      Nat.mul_le_mul_right 576 hsteps_len
    omega
  exact ⟨π, hdeg, hsz⟩

/-- **BCIP (2002): Constant-Degree (`≤ 6`), Polynomial-Size `PC_F` Refutation of `pyrLiftCNF`:**
Over every commutative ring `R` (hence every field `F`), `PC_R` refutes `pyrLiftCNF h hh` in
constant degree `≤ 6` and quadratic size `≤ 23000 * tri h + 11000`. -/
theorem pyrLiftCNF_pc_deg6_poly_size (R : Type) [CommRing R] (h : Nat) (hh : 1 ≤ h) :
    ∃ π : PCProof R ((pyrLiftCNF h hh).map (clausePoly R)),
      π.deg ≤ 6 ∧ π.size ≤ 23000 * tri h + 11000 :=
  blockLiftPeb_pc_deg6_linear_size R (pyrPebDAG h hh)

/-- **BCIP (2002): Polynomial-Size `PCR_F` Refutation of `pyrLiftCNF`:**
Over every nontrivial commutative ring `R`, `PCR_R` polynomially refutes `pyrLiftCNF h hh`. -/
theorem pyrLiftCNF_pcr_poly_size (R : Type) [CommRing R] [Nontrivial R] :
    ∃ c k : Nat, ∀ (h : Nat) (hh : 1 ≤ h),
      ∃ π : PCRProof R (pyrLiftCNF h hh),
        π.size ≤ c * ((23000 * tri h + 11000) + 56 * (tri h + 1) + (2 * tri h + tri h) + 2) ^ k := by
  obtain ⟨c, k, hsim⟩ := pcr_p_simulates_pc R
  refine ⟨c, k, fun h hh => ?_⟩
  obtain ⟨π_pc, _, hsz⟩ := pyrLiftCNF_pc_deg6_poly_size R h hh
  obtain ⟨π_pcr, hsim_sz⟩ := hsim π_pc
  refine ⟨π_pcr, le_trans hsim_sz (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ k))⟩
  have hcnf := (cnfSize_pyrLiftCNF_le h hh).2
  change π_pc.size + cnfSize (pyrLiftCNF h hh) + (2 * tri h + tri h) + 2 ≤
    (23000 * tri h + 11000) + 56 * (tri h + 1) + (2 * tri h + tri h) + 2
  omega

/-! ## Section 4: Exponential Separation `AlgNS_F ⊊_p PC_F ≤_p PCR_F` over Every `[Field F]` -/

private theorem exists_exp_div3_gt_poly (B D d : Nat) :
    ∃ h : Nat, 2 ≤ h ∧ B * (h + D) ^ d < 2 ^ ((h - 3) / 3) := by
  let K : Nat := 3 * (d + 1) + 3 + D
  let C : Nat := B * K ^ d + 1
  let n : Nat := C * (d + 1)
  have h1C : 1 ≤ C := by dsimp only [C]; omega
  let h : Nat := 3 * n + 3
  have hh2 : 2 ≤ h := by omega
  have hdiv : (h - 3) / 3 = n := by dsimp only [h]; omega
  have hadd_le : h + D ≤ C * K := by
    have h1 : h + D = 3 * C * (d + 1) + 3 + D := by
      dsimp only [h, n]
      ring
    rw [h1]
    dsimp only [K]
    have hmul : C * (3 * (d + 1) + 3 + D) = 3 * C * (d + 1) + C * 3 + C * D := by ring
    rw [hmul]
    have h3 : 3 ≤ C * 3 := Nat.le_mul_of_pos_left 3 h1C
    have hD : D ≤ C * D := Nat.le_mul_of_pos_left D h1C
    omega
  have hpow_le : (h + D) ^ d ≤ C ^ d * K ^ d := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hadd_le d
  have hB_lt_C : B * K ^ d < C := by dsimp only [C]; omega
  have hC_pos : 0 < C ^ d := Nat.pos_of_ne_zero (pow_ne_zero d (by omega))
  have hstep1 : B * (h + D) ^ d ≤ B * (C ^ d * K ^ d) := Nat.mul_le_mul_left B hpow_le
  have hstep2 : B * (C ^ d * K ^ d) = (B * K ^ d) * C ^ d := by ring
  have hstep3 : (B * K ^ d) * C ^ d < C * C ^ d := Nat.mul_lt_mul_of_pos_right hB_lt_C hC_pos
  have hC_pow_lt : C < 2 ^ C := Nat.lt_two_pow_self
  have hCd_le : C ^ d ≤ (2 ^ C) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt hC_pow_lt) d
  have hstep4 : C * C ^ d < 2 ^ C * (2 ^ C) ^ d := by
    calc
      C * C ^ d < 2 ^ C * C ^ d := Nat.mul_lt_mul_of_pos_right hC_pow_lt hC_pos
      _ ≤ 2 ^ C * (2 ^ C) ^ d := Nat.mul_le_mul_left (2 ^ C) hCd_le
  have hstep5 : 2 ^ C * (2 ^ C) ^ d = 2 ^ ((h - 3) / 3) := by
    rw [hdiv]
    dsimp only [n]
    rw [← Nat.pow_succ', ← Nat.pow_mul, Nat.succ_eq_add_one]
  exact ⟨h, hh2, lt_of_le_of_lt hstep1 (by rw [hstep2]; exact lt_trans hstep3 (hstep4.trans_eq hstep5))⟩

private theorem tri_le_sq (k : Nat) : tri k ≤ k ^ 2 := by
  induction k with
  | zero => simp [tri_zero]
  | succ m ih =>
      rw [tri_succ]
      have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega

/-- **BCIP (2002): `AlgNS_F` Cannot `p`-Simulate `PC_F` over Any Field `F`:**
Over every `[Field F]` (in fact over every `[CommRing R] [Nontrivial R]`), `algNSCNFSystem F` does
not `p`-simulate `pcCNFSystem F`, witnessed by the block-lifted pyramid pebbling family
`pyrLiftCNF h`. -/
theorem algNS_cannot_p_simulate_pc (R : Type) [CommRing R] [Nontrivial R] :
    ¬ PSimulates (algNSCNFSystem R) (pcCNFSystem R) := by
  rintro ⟨c, k, hsim⟩
  let D : Nat := 1
  obtain ⟨h, hh, hexp⟩ := exists_exp_div3_gt_poly (c * 200 ^ (2 * k)) D (2 * k)
  have hh1 : 1 ≤ h := by omega
  obtain ⟨π_pc, _, hpc_sz⟩ := pyrLiftCNF_pc_deg6_poly_size R h hh1
  obtain ⟨π_ns, hns_ub⟩ := hsim π_pc
  have hns_lb := pyrLiftCNF_ns_exp_size_lb R h hh1 π_ns
  have hcnf := (cnfSize_pyrLiftCNF_le h hh1).2
  have htri : tri h ≤ h ^ 2 := tri_le_sq h
  have hZ : (pcCNFSystem R).size π_pc + cnfSize (pyrLiftCNF h hh1) + (2 * tri h + tri h) + 2 ≤
      (200 * (h + D)) ^ 2 := by
    change π_pc.size + cnfSize (pyrLiftCNF h hh1) + (2 * tri h + tri h) + 2 ≤ (200 * (h + D)) ^ 2
    have hsq : (200 * (h + D)) ^ 2 = 40000 * (h ^ 2 + 2 * h * D + D ^ 2) := by ring
    rw [hsq]
    nlinarith
  have hpow : ((pcCNFSystem R).size π_pc + cnfSize (pyrLiftCNF h hh1) +
      (2 * tri h + tri h) + 2) ^ k ≤ 200 ^ (2 * k) * (h + D) ^ (2 * k) := by
    calc
      ((pcCNFSystem R).size π_pc + cnfSize (pyrLiftCNF h hh1) +
          (2 * tri h + tri h) + 2) ^ k ≤ ((200 * (h + D)) ^ 2) ^ k :=
        Nat.pow_le_pow_left hZ k
      _ = (200 * (h + D)) ^ (2 * k) := by rw [← Nat.pow_mul, Nat.mul_comm 2 k]
      _ = 200 ^ (2 * k) * (h + D) ^ (2 * k) := Nat.mul_pow 200 (h + D) (2 * k)
  have hbad : 2 ^ ((h - 3) / 3) ≤ c * 200 ^ (2 * k) * (h + D) ^ (2 * k) :=
    le_trans hns_lb (le_trans hns_ub (by
      calc
        c * ((pcCNFSystem R).size π_pc + cnfSize (pyrLiftCNF h hh1) +
            (2 * tri h + tri h) + 2) ^ k
          ≤ c * (200 ^ (2 * k) * (h + D) ^ (2 * k)) := Nat.mul_le_mul_left c hpow
        _ = c * 200 ^ (2 * k) * (h + D) ^ (2 * k) := by ring))
  exact absurd hbad (not_le_of_gt hexp)

/-- **BCIP (2002): `AlgNS_F` Cannot `p`-Simulate `PCR_F` over Any Field `F`.** -/
theorem algNS_cannot_p_simulate_pcr (R : Type) [CommRing R] [Nontrivial R] :
    ¬ PSimulates (algNSCNFSystem R) (pcrCNFSystem R) := by
  rintro ⟨c₁, k₁, hns_pcr⟩
  obtain ⟨c₂, k₂, hpcr_pc⟩ := pcr_p_simulates_pc R
  apply algNS_cannot_p_simulate_pc R
  refine ⟨c₁ * (c₂ + 1) ^ k₁, k₁ * (k₂ + 1), ?_⟩
  intro n cnf π
  obtain ⟨pi2, h2⟩ := hpcr_pc π
  obtain ⟨pi1, h1⟩ := hns_pcr pi2
  refine ⟨pi1, le_trans h1 ?_⟩
  have hZpos : 2 ≤ (pcCNFSystem R).size π + cnfSize cnf + n + 2 := by omega
  have hle : (pcrCNFSystem R).size pi2 + cnfSize cnf + n + 2 ≤
      (c₂ + 1) * ((pcCNFSystem R).size π + cnfSize cnf + n + 2) ^ (k₂ + 1) := by
    have hpow_le : ((pcCNFSystem R).size π + cnfSize cnf + n + 2) ^ k₂ ≤
        ((pcCNFSystem R).size π + cnfSize cnf + n + 2) ^ (k₂ + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ k₂)
    have hbase_le : (pcCNFSystem R).size π + cnfSize cnf + n + 2 ≤
        ((pcCNFSystem R).size π + cnfSize cnf + n + 2) ^ (k₂ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero k₂) _
    nlinarith
  calc
    c₁ * ((pcrCNFSystem R).size pi2 + cnfSize cnf + n + 2) ^ k₁
      ≤ c₁ * ((c₂ + 1) * ((pcCNFSystem R).size π + cnfSize cnf + n + 2) ^ (k₂ + 1)) ^ k₁ :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hle k₁)
    _ = c₁ * (c₂ + 1) ^ k₁ * ((pcCNFSystem R).size π + cnfSize cnf + n + 2) ^ (k₁ * (k₂ + 1)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← mul_assoc, Nat.mul_comm (k₂ + 1) k₁]

/-- **Master BCIP (2002) All-Field Strict Simulation Hierarchy `AlgNS_F ⊊_p PC_F ≤_p PCR_F`:**
Over every `[Field F]`:
1. `PC_F` `p`-simulates `AlgNS_F` (`pc_p_simulates_algNS F`).
2. `PCR_F` `p`-simulates `PC_F` and `AlgNS_F` (`pcr_p_simulates_pc F`, `pcr_p_simulates_algNS F`).
3. Neither `AlgNS_F` `p`-simulates `PC_F` nor `PCR_F` (`¬ PSimulates (algNSCNFSystem F) ...`).
4. Witnessed explicitly by `pyrLiftCNF h`: width `≤ 6`, CNF size `≤ 56 * (tri h + 1)`,
   constant-degree (`≤ 6`) linear-size `PC_F` refutations (`≤ 23000 * tri h + 11000`), vs.
   linear-height `AlgNS_F` degree (`h ≤ π.deg`) and exponential monomial size
   (`2 ^ ((h - 3) / 3) ≤ π.size`). -/
theorem algNS_strictly_p_dominated_by_pc_all_fields (F : Type) [Field F] :
    PSimulates (pcCNFSystem F) (algNSCNFSystem F) ∧
    PSimulates (pcrCNFSystem F) (pcCNFSystem F) ∧
    PSimulates (pcrCNFSystem F) (algNSCNFSystem F) ∧
    ¬ PSimulates (algNSCNFSystem F) (pcCNFSystem F) ∧
    ¬ PSimulates (algNSCNFSystem F) (pcrCNFSystem F) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      (pyrLiftCNF h hh).Unsatisfiable ∧
      cnfWidth (pyrLiftCNF h hh) ≤ 6 ∧
      cnfSize (pyrLiftCNF h hh) ≤ 56 * (tri h + 1) ∧
      (∃ π : PCProof F ((pyrLiftCNF h hh).map (clausePoly F)),
        π.deg ≤ 6 ∧ π.size ≤ 23000 * tri h + 11000) ∧
      (∀ π : AlgNSRefutation F ((pyrLiftCNF h hh).map (clausePoly F)),
        h ≤ π.deg ∧ 2 ^ ((h - 3) / 3) ≤ π.size)) :=
  ⟨pc_p_simulates_algNS F,
   pcr_p_simulates_pc F,
   pcr_p_simulates_algNS F,
   algNS_cannot_p_simulate_pc F,
   algNS_cannot_p_simulate_pcr F,
   fun h hh =>
     ⟨pyrLiftCNF_unsat h hh,
      (cnfSize_pyrLiftCNF_le h hh).1,
      (cnfSize_pyrLiftCNF_le h hh).2,
      pyrLiftCNF_pc_deg6_poly_size F h hh,
      fun π => ⟨pyrLiftCNF_ns_linear_deg_lb F h hh π, pyrLiftCNF_ns_exp_size_lb F h hh π⟩⟩⟩

end PNP.BCIPPebblingNSVsPCExponentialSep
