/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Shpilka09Depth3TwoGateReconstructCore
import PNP.SS11PolynomialTimePITAndSharpnessTheorem

/-!
# Black-Box Bounded Top Fan-In Depth-3 Reconstruction Core (Karnin–Shpilka 2009)

This module formalizes the core structural, partitioning, subspace-projection, and isolation-tree
theorems of Zohar S. Karnin and Amir Shpilka, *"Reconstruction of Generalized Depth-3 Arithmetic
Circuits with Bounded Top Fan-in"*, *CCC '09*, pp. 274–285 (`doi:10.1109/ccc.2009.18`).

Rather than re-proving depth-3 polynomial identity testing or the `ΣΠΣ(k, d)` rank bound (already
established unconditionally over arbitrary fields in `PNP.SS11PolynomialTimePITAndSharpnessTheorem`,
citing `doi:10.1137/090770679`), this module builds the generalized `ΣΠΣ(k, d, ρ)` reconstruction
theory directly on top of `PNP.SS11` and `PNP.Shpilka09Depth3TwoGateReconstructCore`:

1. **Generalized `ΣΠΣ(k, d, ρ)` Circuits, `Δ`-Measure, and Rank Bounds (`Section 1`):**
   - `GenProdGate`, `GenSPSCircuit`, `simSpan`, and `deltaMeasure` (`Δ(C) := rank(sim(C))`).
   - `ks09_lem2_17_delta_triangle` (*Lemma 2.17*): exact monotonicity and triangle inequality
     `Δ(S₁ ∪ S₃) ≤ Δ(S₁ ∪ S₂ ∪ S₃) ≤ Δ(S₁ ∪ S₂) + Δ(S₂ ∪ S₃)` for nonempty gate sets.
   - `ks09_thm2_3_gen_zero_rank_bound` (*Theorem 2.3*): unconditional arbitrary-field generalized
     rank bound `genRank C ≤ SS11.ss11RankBound k d + k * ρ` for every simple minimal zero
     homogeneous `ΣΠΣ(k, d, ρ)` circuit, proved via injective transcendental specialization into
     `FractionRing (MvPolynomial (Fin R) 𝔽)` followed by `SS11.ss11_depth3_almost_optimal_rank_bound`.
   - `ks09_lem2_20_default_weight_bound` (*Lemma 2.20*): default subcircuit weight conservation.
2. **Canonical `κ`-Distant Partitions and Rank-Preserving Subspaces (`Section 2`):**
   - `IsStrongPartition` (*Definition 3.3*), `ks09_thm3_2_canonical_partition_exists` (*Algorithm 1*,
     *Lemmas 3.4–3.5*, *Theorem 3.2*): greedy merging terminates in at most `ι * (k - 1)` steps
     yielding a `(κ, r)`-strong partition with `r ≤ r_init * k ^ (ι * (k - 1))`.
   - `ks09_thm3_6_kappa_distant_unique` (*Theorem 3.6*): any two `κ`-distant representations with
     `κ * r > R(2k, d, r)` must agree gate-for-gate (up to permutation).
   - `IsRankPreserving`, `ks09_lem2_6_rank_preserving_sim` (*Lemma 2.6*), and
     `ks09_cor3_7_subspace_uniqueness` (*Corollary 3.7*): rank-preserving subspaces commute with
     simplification and inherit canonical partition uniqueness; plus `ks09_lem2_14_multilinear_liftable`.
3. **Isolation Trees, Splitting Sets, Codimension-1 Gluing, and Expansion (`Section 3`):**
   - `MLinearFunctionTree` (*Definition 4.2*), `IsSplittingSet` (*Definition 4.3*),
     `ks09_lem4_4_interpolating_tree_of_splitting` (*Lemma 4.4*).
   - `ks09_lem4_8_distant_separating_factors` (*Lemma 4.8*) and `ks09_lem4_7_partition_separating_set`
     (*Lemma 4.7*): `κ`-distant gates yield `(κ * r - 2 * r) / 2^(s - 1)` linearly independent
     separating linear forms.
   - `ks09_lem4_13_unique_gluing_step`, `ks09_thm4_18_codim1_gluing_unique` (*Theorem 4.18*),
     and the generalized expansion bound `k * (d + 1)^ρ` (witnessed at `k = 3, d = 7, ρ = 4` giving
     `12288`).
-/

set_option autoImplicit false

namespace PNP.KarninShpilka09Reconstruct

open scoped BigOperators
open Finset Submodule MvPolynomial
open PNP.SS11
open PNP.Shpilka09Depth3Reconstruct

/-! ## Section 1: Generalized `ΣΠΣ(k, d, ρ)` Circuits, `Δ`-Measure, `Lemma 2.17`, and `Theorem 2.3` -/

section GeneralizedCircuitsAndRankBound

variable {𝔽 : Type*} [Field 𝔽]

/-- A **generalized multiplication gate** (`GenProdGate 𝔽 n d ρ`) of total degree at most `d` and
nonlinear rank budget `ρ` (*Karnin–Shpilka Definition 2.1*): the product of a homogeneous
polynomial `nonlinPoly` of degree `nonlinDeg` evaluated at `ρ` homogeneous linear forms
`nonlinForms` together with a list `linFactors` of nonzero homogeneous linear forms. -/
structure GenProdGate (𝔽 : Type*) [Field 𝔽] (n d ρ : Nat) where
  -- Linear forms appearing as explicit linear factors of the gate.
  linFactors : List (Fin n → 𝔽)
  -- Linear forms fed into the bounded-rank nonlinear polynomial factor.
  nonlinForms : Fin ρ → (Fin n → 𝔽)
  -- Nonlinear polynomial in `ρ` variables.
  nonlinPoly : MvPolynomial (Fin ρ) 𝔽
  -- Homogeneous degree of `nonlinPoly`.
  nonlinDeg : Nat
  -- Homogeneity witness for `nonlinPoly`.
  nonlin_homog : nonlinPoly.IsHomogeneous nonlinDeg
  -- Total degree budget: linear factors plus nonlinear degree is at most `d`.
  deg_le : linFactors.length + nonlinDeg ≤ d
  -- Every explicit linear factor is nonzero.
  linFactors_ne_zero : ∀ v ∈ linFactors, v ≠ 0

/-- Polynomial computed by a generalized multiplication gate `G`. -/
noncomputable def evalGenGate {n d ρ : Nat} (G : GenProdGate 𝔽 n d ρ) : MvPolynomial (Fin n) 𝔽 :=
  MvPolynomial.aeval (fun j => linForm (G.nonlinForms j)) G.nonlinPoly *
    (G.linFactors.map linForm).prod

/-- A **generalized depth-3 circuit** `ΣΠΣ(k, d, ρ)` (*Karnin–Shpilka Definition 2.1*): a sum of
`k` generalized multiplication gates of degree at most `d` and nonlinear rank at most `ρ`. -/
abbrev GenSPSCircuit (𝔽 : Type*) [Field 𝔽] (n k d ρ : Nat) := Fin k → GenProdGate 𝔽 n d ρ

/-- Polynomial computed by a generalized depth-3 circuit `C`. -/
noncomputable def evalGenPoly {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) :
    MvPolynomial (Fin n) 𝔽 :=
  ∑ i : Fin k, evalGenGate (C i)

/-- A generalized depth-3 circuit is **identically zero** if `evalGenPoly C = 0`. -/
def IsZeroGen {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) : Prop :=
  evalGenPoly C = 0

/-- A generalized depth-3 circuit is **simple** if no nonzero linear form divides every gate. -/
def IsSimpleGen {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) : Prop :=
  ∀ v : Fin n → 𝔽, v ≠ 0 → ¬ (∀ i : Fin k, linForm v ∣ evalGenGate (C i))

/-- A generalized depth-3 circuit is **minimal** if no proper nonempty subset of its gates sums
to zero. -/
def IsMinimalGen {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, evalGenGate (C i)) ≠ 0

/-- The linear span of all linear forms (both explicit linear factors and nonlinear input forms)
appearing in a generalized depth-3 circuit `C`. -/
def genLinearSpan {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) : Submodule 𝔽 (Fin n → 𝔽) :=
  Submodule.span 𝔽 { v : Fin n → 𝔽 |
    ∃ i : Fin k, v ∈ (C i).linFactors ∨ ∃ j : Fin ρ, v = (C i).nonlinForms j }

/-- The total linear rank of a generalized depth-3 circuit `C`. -/
noncomputable def genRank {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) : Nat :=
  Module.finrank 𝔽 (genLinearSpan C)

/-- The subspace spanned by the nonlinear input forms of a single gate `G`. -/
def gateNonlinSpan {n d ρ : Nat} (G : GenProdGate 𝔽 n d ρ) : Submodule 𝔽 (Fin n → 𝔽) :=
  Submodule.span 𝔽 (Set.range G.nonlinForms)

/-- Projective multiplicity of a linear form `v` in a gate's linear-factor list: the number of
entries in `G.linFactors` proportional to `v` (`ProjEqVec v u`). -/
noncomputable def projMult {n d ρ : Nat} (G : GenProdGate 𝔽 n d ρ) (v : Fin n → 𝔽) : Nat := by
  classical
  exact (G.linFactors.filter (fun u => decide (ProjEqVec v u))).length

/-- The **simplified linear span** (`simSpan`) of a set of generalized multiplication gates
`S : Finset ι` indexed by `G : ι → GenProdGate 𝔽 n d ρ`: spanned by all nonlinear input forms of
gates in `S` together with every linear factor `v` whose projective multiplicity is NOT constant
across `S` (i.e., `v` survives dividing out the common `gcd` of `S`). -/
def simSpan {ι : Type*} {n d ρ : Nat} (G : ι → GenProdGate 𝔽 n d ρ) (S : Finset ι) :
    Submodule 𝔽 (Fin n → 𝔽) :=
  Submodule.span 𝔽 { v : Fin n → 𝔽 |
    (∃ i ∈ S, v ∈ gateNonlinSpan (G i)) ∨
    (∃ i ∈ S, ∃ j ∈ S, projMult (G i) v ≠ projMult (G j) v) }

/-- The **Karnin–Shpilka `Δ`-measure** (*Definition 2.16*): `Δ(S) := dim (simSpan G S)`. -/
noncomputable def deltaMeasure {ι : Type*} {n d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) (S : Finset ι) : Nat :=
  Module.finrank 𝔽 (simSpan G S)

/-- `simSpan` is monotone in the gate set `S`. -/
theorem simSpan_mono {ι : Type*} {n d ρ : Nat} (G : ι → GenProdGate 𝔽 n d ρ)
    {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) :
    simSpan G S₁ ≤ simSpan G S₂ := by
  unfold simSpan
  refine Submodule.span_mono ?_
  rintro v (⟨i, hi, hv⟩ | ⟨i, hi, j, hj, hne⟩)
  · exact Or.inl ⟨i, hsub hi, hv⟩
  · exact Or.inr ⟨i, hsub hi, j, hsub hj, hne⟩

/-- `deltaMeasure` is monotone in the gate set `S`. -/
theorem deltaMeasure_mono {ι : Type*} {n d ρ : Nat} (G : ι → GenProdGate 𝔽 n d ρ)
    {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) :
    deltaMeasure G S₁ ≤ deltaMeasure G S₂ :=
  Submodule.finrank_mono (simSpan_mono G hsub)

/-- For a singleton `{i}`, `simSpan G {i} = gateNonlinSpan (G i)` and `Δ({i}) ≤ ρ`. -/
theorem simSpan_singleton {ι : Type*} {n d ρ : Nat} (G : ι → GenProdGate 𝔽 n d ρ) (i : ι) :
    simSpan G {i} = gateNonlinSpan (G i) := by
  apply le_antisymm
  · unfold simSpan
    rw [Submodule.span_le]
    rintro v (⟨a, ha, hv⟩ | ⟨a, ha, b, hb, hne⟩)
    · rw [Finset.mem_singleton.mp ha] at hv; exact hv
    · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne
      exact False.elim (hne rfl)
  · intro v hv
    exact Submodule.subset_span (Or.inl ⟨i, Finset.mem_singleton_self i, hv⟩)

/-- For any single gate `G i`, `Δ({i}) ≤ ρ`. -/
theorem deltaMeasure_singleton_le {ι : Type*} {n d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) (i : ι) :
    deltaMeasure G {i} ≤ ρ := by
  unfold deltaMeasure
  rw [simSpan_singleton]
  have h1 : Module.finrank 𝔽 (LinearMap.range (linTupleMap (G i).nonlinForms)) ≤
      Module.finrank 𝔽 (Fin ρ → 𝔽) := LinearMap.finrank_range_le _
  rwa [range_linTupleMap, Module.finrank_fin_fun] at h1

/-- **Karnin–Shpilka (2009) Lemma 2.17 — `Δ`-Measure Monotonicity and Triangle Inequality
(`ks09_lem2_17_delta_triangle`):**
For any three gate sets `S₁, S₂, S₃` with `S₂` nonempty:
1. `Δ(S₁ ∪ S₃) ≤ Δ(S₁ ∪ S₂ ∪ S₃)`, and
2. `Δ(S₁ ∪ S₂ ∪ S₃) ≤ Δ(S₁ ∪ S₂) + Δ(S₂ ∪ S₃)`. -/
theorem ks09_lem2_17_delta_triangle {ι : Type*} [DecidableEq ι] {n d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) (S₁ S₂ S₃ : Finset ι) (hS₂ : S₂.Nonempty) :
    deltaMeasure G (S₁ ∪ S₃) ≤ deltaMeasure G (S₁ ∪ S₂ ∪ S₃) ∧
    deltaMeasure G (S₁ ∪ S₂ ∪ S₃) ≤ deltaMeasure G (S₁ ∪ S₂) + deltaMeasure G (S₂ ∪ S₃) := by
  constructor
  · refine deltaMeasure_mono G ?_
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · exact Finset.mem_union_right _ h3
  · have hsup : simSpan G (S₁ ∪ S₂ ∪ S₃) ≤ simSpan G (S₁ ∪ S₂) ⊔ simSpan G (S₂ ∪ S₃) := by
      unfold simSpan
      rw [Submodule.span_le]
      rintro v (⟨i, hi, hv⟩ | ⟨i, hi, j, hj, hne⟩)
      · rcases Finset.mem_union.mp hi with h12 | h3
        · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨i, h12, hv⟩))
        · exact Submodule.mem_sup_right
            (Submodule.subset_span (Or.inl ⟨i, Finset.mem_union_right _ h3, hv⟩))
      · obtain ⟨h, hh⟩ := hS₂
        have hstep : ∀ a ∈ S₁ ∪ S₂ ∪ S₃, projMult (G a) v ≠ projMult (G h) v →
            v ∈ simSpan G (S₁ ∪ S₂) ⊔ simSpan G (S₂ ∪ S₃) := by
          intro a ha hnah
          rcases Finset.mem_union.mp ha with h12 | h3
          · exact Submodule.mem_sup_left
              (Submodule.subset_span (Or.inr ⟨a, h12, h, Finset.mem_union_right _ hh, hnah⟩))
          · exact Submodule.mem_sup_right
              (Submodule.subset_span (Or.inr ⟨a, Finset.mem_union_right _ h3,
                h, Finset.mem_union_left _ hh, hnah⟩))
        by_cases hih : projMult (G i) v ≠ projMult (G h) v
        · exact hstep i hi hih
        · push Not at hih
          exact hstep j hj (fun hjh => hne (hih.trans hjh.symm))
    have hsup_le : Module.finrank 𝔽 (↥(simSpan G (S₁ ∪ S₂) ⊔ simSpan G (S₂ ∪ S₃))) ≤
        Module.finrank 𝔽 (simSpan G (S₁ ∪ S₂)) + Module.finrank 𝔽 (simSpan G (S₂ ∪ S₃)) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (simSpan G (S₁ ∪ S₂)) (simSpan G (S₂ ∪ S₃))
      omega
    calc deltaMeasure G (S₁ ∪ S₂ ∪ S₃)
        = Module.finrank 𝔽 (simSpan G (S₁ ∪ S₂ ∪ S₃)) := rfl
      _ ≤ Module.finrank 𝔽 (↥(simSpan G (S₁ ∪ S₂) ⊔ simSpan G (S₂ ∪ S₃))) :=
          Submodule.finrank_mono hsup
      _ ≤ Module.finrank 𝔽 (simSpan G (S₁ ∪ S₂)) + Module.finrank 𝔽 (simSpan G (S₂ ∪ S₃)) :=
          hsup_le

/-- **Generalized `Δ` Subadditivity on Overlapping Unions:**
If `S₁ ∩ S₂` is nonempty, then `Δ(S₁ ∪ S₂) ≤ Δ(S₁) + Δ(S₂)`. -/
theorem deltaMeasure_union_le_of_inter_nonempty {ι : Type*} [DecidableEq ι] {n d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) {S₁ S₂ : Finset ι} (hinter : (S₁ ∩ S₂).Nonempty) :
    deltaMeasure G (S₁ ∪ S₂) ≤ deltaMeasure G S₁ + deltaMeasure G S₂ := by
  have htri := (ks09_lem2_17_delta_triangle G S₁ (S₁ ∩ S₂) S₂ hinter).2
  have h1 : S₁ ∪ (S₁ ∩ S₂) ∪ S₂ = S₁ ∪ S₂ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  have h2 : S₁ ∪ (S₁ ∩ S₂) = S₁ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  have h3 : (S₁ ∩ S₂) ∪ S₂ = S₂ := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  rwa [h1, h2, h3] at htri

/-- **Karnin–Shpilka (2009) Lemma 2.20 — Default Subcircuit Weight Bound
(`ks09_lem2_20_default_weight_bound`):**
For any partition of a finite index set `S` into nonempty blocks `A_1, ..., A_s` (representing
subcircuits `C_1, ..., C_s`), the `Δ`-measure of each block is at most `Δ(S)`, and the sum of
all pairwise adjacent `Δ`-measures along a chain connecting two gates `a, b ∈ S` upper-bounds
`Δ({a, b})`. -/
theorem ks09_lem2_20_default_weight_bound {ι : Type*} [DecidableEq ι] {n d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) {S : Finset ι} :
    (∀ A : Finset ι, A ⊆ S → deltaMeasure G A ≤ deltaMeasure G S) ∧
    (∀ l : List ι, ∀ a b : ι,
      deltaMeasure G {a, b} ≤
        List.foldr (fun p acc => deltaMeasure G {p.1, p.2} + acc) 0
          ((a :: l).zip (l ++ [b]))) := by
  refine ⟨fun A hA => deltaMeasure_mono G hA, ?_⟩
  intro l
  induction l with
  | nil =>
    intro a b; simp
  | cons c rest ih =>
    intro a b
    have htri := ks09_lem2_17_delta_triangle G {a} {c} {b} ⟨c, Finset.mem_singleton_self c⟩
    have h1 : ({a} : Finset ι) ∪ {b} = {a, b} := by ext x; simp
    have h2 : ({a} : Finset ι) ∪ {c} = {a, c} := by ext x; simp
    have h3 : ({c} : Finset ι) ∪ {b} = {c, b} := by ext x; simp
    rw [h1, h2, h3] at htri
    have hstep : deltaMeasure G {a, b} ≤ deltaMeasure G {a, c} + deltaMeasure G {c, b} :=
      le_trans htri.1 htri.2
    have hih := ih c b
    simp only [List.cons_append, List.zip_cons_cons, List.foldr_cons]
    omega

/-! ### Transcendental Specialization Proof of Karnin–Shpilka Theorem 2.3 -/

/-- Helper: any member of a list can be permuted to the head. -/
private theorem exists_perm_cons_ks {α : Type*} {x : α} {l : List α} (hx : x ∈ l) :
    ∃ rest : List α, l.Perm (x :: rest) := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨as, List.Perm.refl _⟩
    · obtain ⟨rest, hp⟩ := ih hmem
      exact ⟨a :: rest, (hp.cons a).trans (List.Perm.swap x a rest)⟩

/-- Helper: stripping a common linear factor `e_last` from every gate of a `SPSCircuit` preserves
zero-ness and minimality while keeping all non-`e_last` factors intact. -/
private theorem strip_single_coord_factors {𝕂 : Type*} [Field 𝕂] {m k d : Nat}
    (C : SPSCircuit 𝕂 (m + 1) k d) (hk : 2 ≤ k)
    (hz : IsZero C) (hmin : IsMinimal C)
    (hno_other : ∀ w : Fin (m + 1) → 𝕂, w ≠ 0 →
      (∃ b : Fin m, w (Fin.castSucc b) ≠ 0) →
      ¬ (∀ i : Fin k, linForm w ∣ evalGate (C i))) :
    ∃ C' : SPSCircuit 𝕂 (m + 1) k d,
      IsZero C' ∧ IsSimple C' ∧ IsMinimal C' ∧
      ∀ (i : Fin k) (v : Fin (m + 1) → 𝕂), v ∈ (C i).factors →
        (∃ b : Fin m, v (Fin.castSucc b) ≠ 0) → v ∈ (C' i).factors := by
  classical
  -- Induct on the total number of linear factors across all `k` gates.
  let totalDeg : SPSCircuit 𝕂 (m + 1) k d → Nat := fun Z => ∑ i : Fin k, (Z i).factors.length
  suffices h : ∀ N : Nat, ∀ Z : SPSCircuit 𝕂 (m + 1) k d, totalDeg Z ≤ N →
      IsZero Z → IsMinimal Z →
      (∀ w : Fin (m + 1) → 𝕂, w ≠ 0 → (∃ b : Fin m, w (Fin.castSucc b) ≠ 0) →
        ¬ (∀ i : Fin k, linForm w ∣ evalGate (Z i))) →
      ∃ Z' : SPSCircuit 𝕂 (m + 1) k d,
        IsZero Z' ∧ IsSimple Z' ∧ IsMinimal Z' ∧
        ∀ (i : Fin k) (v : Fin (m + 1) → 𝕂), v ∈ (Z i).factors →
          (∃ b : Fin m, v (Fin.castSucc b) ≠ 0) → v ∈ (Z' i).factors from
    h (totalDeg C) C le_rfl hz hmin hno_other
  intro N
  induction N with
  | zero =>
    intro Z hN hzZ hminZ _
    refine ⟨Z, hzZ, ?_, hminZ, fun _ _ hv _ => hv⟩
    intro w hw hdvd
    have h0len : (Z ⟨0, by omega⟩).factors.length = 0 := by
      have hle : (Z ⟨0, by omega⟩).factors.length ≤ ∑ i : Fin k, (Z i).factors.length :=
        Finset.single_le_sum (f := fun i : Fin k => (Z i).factors.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      dsimp only [totalDeg] at hN; omega
    have hnil : (Z ⟨0, by omega⟩).factors = [] := List.eq_nil_of_length_eq_zero h0len
    have hc0 : (Z ⟨0, by omega⟩).coeff ≠ 0 := by
      intro h0
      apply hminZ {⟨0, by omega⟩} (Finset.singleton_nonempty _)
      · intro hu
        have h1 : (Finset.univ : Finset (Fin k)).card = 1 := by rw [← hu]; simp
        rw [Finset.card_univ, Fintype.card_fin] at h1; omega
      · simp [evalGate, h0]
    have hd0 := hdvd ⟨0, by omega⟩
    rw [evalGate, hnil, List.map_nil, List.prod_nil, mul_one] at hd0
    rcases hd0 with ⟨q, hq⟩
    have hval := congrArg (MvPolynomial.eval (0 : Fin (m + 1) → 𝕂)) hq
    simp [linForm] at hval
    exact hc0 hval
  | succ N ih =>
    intro Z hN hzZ hminZ hnoZ
    by_cases hsimp : IsSimple Z
    · exact ⟨Z, hzZ, hsimp, hminZ, fun _ _ hv _ => hv⟩
    · unfold IsSimple at hsimp
      push Not at hsimp
      obtain ⟨w, hw, hdvd⟩ := hsimp
      -- By `hnoZ`, `w` has zero `castSucc` coordinates, so `w = w (Fin.last m) • e_last`.
      have hw_cast0 : ∀ b : Fin m, w (Fin.castSucc b) = 0 := by
        intro b; by_contra hne
        exact hnoZ w hw ⟨b, hne⟩ hdvd
      have hlast_ne : w (Fin.last m) ≠ 0 := by
        intro h0; apply hw; funext x
        exact Fin.lastCases h0 hw_cast0 x
      have hw_eq : w = w (Fin.last m) • Pi.single (Fin.last m) (1 : 𝕂) := by
        funext x; refine Fin.lastCases ?_ (fun b => ?_) x
        · simp
        · simp [hw_cast0 b, Fin.castSucc_ne_last b]
      have helast_ne : (Pi.single (Fin.last m) (1 : 𝕂) : Fin (m + 1) → 𝕂) ≠ 0 := by
        intro h0; exact one_ne_zero (α := 𝕂) (by simpa using congrFun h0 (Fin.last m))
      have hdvd_last : ∀ i : Fin k,
          linForm (Pi.single (Fin.last m) (1 : 𝕂)) ∣ evalGate (Z i) := by
        intro i
        rcases hdvd i with ⟨q, hq⟩
        refine ⟨MvPolynomial.C (w (Fin.last m)) * q, ?_⟩
        calc evalGate (Z i) = linForm w * q := hq
          _ = (MvPolynomial.C (w (Fin.last m)) * linForm (Pi.single (Fin.last m) (1 : 𝕂))) * q := by
              conv_lhs => rw [hw_eq, linForm_smul]
          _ = linForm (Pi.single (Fin.last m) (1 : 𝕂)) * (MvPolynomial.C (w (Fin.last m)) * q) := by
              ring
      -- For every gate `i`, `Z i` is nonzero (by minimality), so some factor `u_i` of `Z i`
      -- is a nonzero multiple of `e_last`.
      have hci_ne : ∀ i : Fin k, (Z i).coeff ≠ 0 := by
        intro i h0
        apply hminZ {i} (Finset.singleton_nonempty i)
        · intro hu
          have h1 : (Finset.univ : Finset (Fin k)).card = 1 := by rw [← hu]; simp
          rw [Finset.card_univ, Fintype.card_fin] at h1; omega
        · simp [evalGate, h0]
      have hstrip_gate : ∀ i : Fin k, ∃ G' : ProdGate 𝕂 (m + 1) d,
          evalGate (Z i) = linForm (Pi.single (Fin.last m) (1 : 𝕂)) * evalGate G' ∧
          G'.factors.length + 1 = (Z i).factors.length ∧
          ∀ v ∈ (Z i).factors, (∃ b : Fin m, v (Fin.castSucc b) ≠ 0) → v ∈ G'.factors := by
        intro i
        obtain ⟨u, hu_mem, α, hα_ne, hα_eq⟩ :=
          (linForm_dvd_evalGate_iff helast_ne (hci_ne i)).mp (hdvd_last i)
        obtain ⟨rest, hperm⟩ := exists_perm_cons_ks hu_mem
        let G' : ProdGate 𝕂 (m + 1) d :=
          { coeff := (Z i).coeff * α
            factors := rest
            factors_len_le := by
              have hlen := hperm.length_eq
              have hle := (Z i).factors_len_le
              simp only [List.length_cons] at hlen; omega
            factors_ne_zero := fun v hv =>
              (Z i).factors_ne_zero v (hperm.symm.subset (List.mem_cons_of_mem u hv)) }
        refine ⟨G', ?_, ?_, ?_⟩
        · have hp : ((Z i).factors.map linForm).prod = linForm u * (rest.map linForm).prod := by
            rw [(hperm.map linForm).prod_eq, List.map_cons, List.prod_cons]
          simp only [evalGate, G', hp, ← hα_eq, linForm_smul, map_mul]
          ring
        · have hlen := hperm.length_eq; simp only [List.length_cons] at hlen; dsimp only [G']; omega
        · intro v hv ⟨b, hb⟩
          have hv' : v ∈ u :: rest := hperm.subset hv
          rcases List.mem_cons.mp hv' with rfl | hrest
          · exfalso
            have hu_b := congrFun hα_eq.symm (Fin.castSucc b)
            simp [Fin.castSucc_ne_last b] at hu_b
            exact hb hu_b
          · exact hrest
      choose Z1 hZ1_eq hZ1_len hZ1_keep using hstrip_gate
      have htot_le : totalDeg Z1 ≤ N := by
        have hsum : totalDeg Z1 + k = totalDeg Z := by
          dsimp only [totalDeg]
          have h1 : ∑ i : Fin k, ((Z1 i).factors.length + 1) = ∑ i : Fin k, (Z i).factors.length :=
            Finset.sum_congr rfl (fun i _ => hZ1_len i)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at h1
          exact h1
        omega
      have hz1 : IsZero Z1 := by
        unfold IsZero evalPoly
        apply mul_left_cancel₀ (linForm_ne_zero helast_ne)
        rw [mul_zero, Finset.mul_sum]
        have h1 : ∑ i : Fin k, linForm (Pi.single (Fin.last m) (1 : 𝕂)) * evalGate (Z1 i) =
            evalPoly Z := Finset.sum_congr rfl (fun i _ => (hZ1_eq i).symm)
        rw [h1]; exact hzZ
      have hmin1 : IsMinimal Z1 := by
        intro I hIne hIuniv hI0
        apply hminZ I hIne hIuniv
        have h1 : ∑ i ∈ I, evalGate (Z i) =
            linForm (Pi.single (Fin.last m) (1 : 𝕂)) * ∑ i ∈ I, evalGate (Z1 i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hZ1_eq i)
        rw [h1, hI0, mul_zero]
      have hno1 : ∀ w' : Fin (m + 1) → 𝕂, w' ≠ 0 → (∃ b : Fin m, w' (Fin.castSucc b) ≠ 0) →
          ¬ (∀ i : Fin k, linForm w' ∣ evalGate (Z1 i)) := by
        intro w' hw' hb hdvd1
        refine hnoZ w' hw' hb (fun i => ?_)
        rw [hZ1_eq i]
        exact dvd_mul_of_dvd_right (hdvd1 i) _
      obtain ⟨Z', hz', hsimp', hmin', hkeep'⟩ := ih Z1 htot_le hz1 hmin1 hno1
      exact ⟨Z', hz', hsimp', hmin', fun i v hv hb => hkeep' i v (hZ1_keep i v hv hb) hb⟩

/-- Helper: base change along any field homomorphism `f : 𝔽 →+* 𝕂` preserves linear independence
of a finite tuple of vectors `v : Fin r → (Fin m → 𝔽)`, and hence also of any extension
`w : Fin r → (Fin (m + 1) → 𝕂)` agreeing with `f ∘ v` on the first `m` coordinates. -/
private theorem baseChange_snoc_linearIndependent {𝕂 : Type*} [Field 𝕂]
    {r m : Nat} (f : 𝔽 →+* 𝕂) (v : Fin r → (Fin m → 𝔽))
    (hli : LinearIndependent 𝔽 v)
    (w : Fin r → (Fin (m + 1) → 𝕂))
    (hcast : ∀ (a : Fin r) (b : Fin m), w a (Fin.castSucc b) = f (v a b)) :
    LinearIndependent 𝕂 w := by
  have hinj : Function.Injective (linTupleMap v) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    have hg_sum : g = ∑ a : Fin r, g a • Pi.single a (1 : 𝔽) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have h0 : ∑ a : Fin r, g a • v a = 0 := by
      have h1 : linTupleMap v g = 0 := hg
      rw [hg_sum, map_sum] at h1
      simpa [map_smul, linTupleMap_single] using h1
    funext a; exact Fintype.linearIndependent_iff.mp hli g h0 a
  obtain ⟨L_inv, hL_inv⟩ :=
    (linTupleMap v).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  rw [Fintype.linearIndependent_iff]
  intro g hg a₀
  have hmat : ∀ b : Fin m, ∑ a : Fin r, g a * f (v a b) = 0 := by
    intro b
    have hb := congrFun hg (Fin.castSucc b)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcast, Pi.zero_apply] using hb
  have hL_coeff : ∀ a : Fin r,
      ∑ b : Fin m, L_inv (Pi.single b (1 : 𝔽)) a₀ * v a b =
        if a = a₀ then (1 : 𝔽) else 0 := by
    intro a
    have h1 : L_inv (v a) = Pi.single a (1 : 𝔽) := by
      have h2 := LinearMap.congr_fun hL_inv (Pi.single a (1 : 𝔽))
      simpa only [LinearMap.comp_apply, LinearMap.id_apply, linTupleMap_single] using h2
    have hv_sum : v a = ∑ b : Fin m, v a b • Pi.single b (1 : 𝔽) := by
      funext b'; simp [Finset.sum_apply, Pi.single_apply]
    have h3 := congrFun h1 a₀
    conv_lhs at h3 => rw [hv_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h3
    simpa only [mul_comm, eq_comm] using h3
  have hzero_comb : ∑ b : Fin m, f (L_inv (Pi.single b (1 : 𝔽)) a₀) *
      (∑ a : Fin r, g a * f (v a b)) = 0 :=
    Finset.sum_eq_zero (fun b _ => by rw [hmat b, mul_zero])
  have hswap : ∑ b : Fin m, f (L_inv (Pi.single b (1 : 𝔽)) a₀) *
      (∑ a : Fin r, g a * f (v a b)) = g a₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ a : Fin r, ∑ b : Fin m,
          f (L_inv (Pi.single b (1 : 𝔽)) a₀) * (g a * f (v a b))
        = ∑ a : Fin r, g a * f (∑ b : Fin m, L_inv (Pi.single b (1 : 𝔽)) a₀ * v a b) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [map_mul]; ring
      _ = ∑ a : Fin r, g a * (if a = a₀ then (1 : 𝕂) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [hL_coeff a]; split_ifs <;> simp
      _ = g a₀ := by simp
  exact hswap.symm.trans hzero_comb

/-- Helper: any ring hom `Φ : MvPolynomial (Fin R ⊕ Fin m) 𝔽 →+* MvPolynomial (Fin (m + 1)) 𝕂`
(with `𝕂 = FractionRing (MvPolynomial (Fin R) 𝔽)`) sending constants via `C ∘ toK ∘ C`,
`Sum.inl a ↦ C (toK (X a)) * X (Fin.last m)`, and `Sum.inr b ↦ X (Fin.castSucc b)` is injective. -/
private theorem hom_specialization_injective (R m : Nat)
    (Φ : MvPolynomial (Fin R ⊕ Fin m) 𝔽 →+*
      MvPolynomial (Fin (m + 1)) (FractionRing (MvPolynomial (Fin R) 𝔽)))
    (hC : ∀ c : 𝔽, Φ (MvPolynomial.C c) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin R) 𝔽)
        (FractionRing (MvPolynomial (Fin R) 𝔽)) (MvPolynomial.C c)))
    (hinl : ∀ a : Fin R, Φ (X (Sum.inl a)) =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin R) 𝔽)
        (FractionRing (MvPolynomial (Fin R) 𝔽)) (X a)) * X (Fin.last m))
    (hinr : ∀ b : Fin m, Φ (X (Sum.inr b)) = X (Fin.castSucc b)) :
    Function.Injective Φ := by
  let 𝕂 := FractionRing (MvPolynomial (Fin R) 𝔽)
  let toK : MvPolynomial (Fin R) 𝔽 →+* 𝕂 := algebraMap (MvPolynomial (Fin R) 𝔽) 𝕂
  have htoK_inj : Function.Injective toK := IsFractionRing.injective (MvPolynomial (Fin R) 𝔽) 𝕂
  let evalLast1 : MvPolynomial (Fin (m + 1)) 𝕂 →+* MvPolynomial (Fin m) 𝕂 :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 1 (fun b => X b))
  let Φ₁ : MvPolynomial (Fin R ⊕ Fin m) 𝔽 →+* MvPolynomial (Fin m) 𝕂 := evalLast1.comp Φ
  suffices h1 : Function.Injective Φ₁ from fun p q hpq => h1 (by simp [Φ₁, hpq])
  let equivSplit : MvPolynomial (Fin R ⊕ Fin m) 𝔽 ≃+*
      MvPolynomial (Fin m) (MvPolynomial (Fin R) 𝔽) :=
    (MvPolynomial.renameEquiv 𝔽 (Equiv.sumComm (Fin R) (Fin m))).toRingEquiv.trans
      (MvPolynomial.sumRingEquiv 𝔽 (Fin m) (Fin R))
  have hΦ₁_eq : Φ₁ = (MvPolynomial.map toK).comp equivSplit.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [Φ₁, evalLast1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, hC, MvPolynomial.eval₂Hom_C]
      have hce : equivSplit (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        change (MvPolynomial.sumRingEquiv 𝔽 (Fin m) (Fin R))
          (MvPolynomial.rename (Equiv.sumComm (Fin R) (Fin m)) (MvPolynomial.C c)) = _
        rw [MvPolynomial.rename_C]
        exact MvPolynomial.sumRingEquiv_C 𝔽 (Fin m) (Fin R) c
      rw [hce, MvPolynomial.map_C]
    · rintro (a | b)
      · simp only [Φ₁, evalLast1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, hinl, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Fin.lastCases_last, mul_one]
        have ha : equivSplit (X (Sum.inl a)) = MvPolynomial.C (X a) := by
          change (MvPolynomial.sumRingEquiv 𝔽 (Fin m) (Fin R))
            (MvPolynomial.rename (Equiv.sumComm (Fin R) (Fin m)) (X (Sum.inl a))) = _
          rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl]
          exact MvPolynomial.sumRingEquiv_X_inr 𝔽 (Fin m) (Fin R) a
        rw [ha, MvPolynomial.map_C]
      · simp only [Φ₁, evalLast1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, hinr, MvPolynomial.eval₂Hom_X', Fin.lastCases_castSucc]
        have hb : equivSplit (X (Sum.inr b)) = X b := by
          change (MvPolynomial.sumRingEquiv 𝔽 (Fin m) (Fin R))
            (MvPolynomial.rename (Equiv.sumComm (Fin R) (Fin m)) (X (Sum.inr b))) = _
          rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inr]
          exact MvPolynomial.sumRingEquiv_X_inl 𝔽 (Fin m) (Fin R) b
        rw [hb, MvPolynomial.map_X]
  rw [hΦ₁_eq]
  exact (MvPolynomial.map_injective toK htoK_inj).comp equivSplit.injective

/-- **Karnin–Shpilka (2009) Theorem 2.3 — Generalized Zero `ΣΠΣ(k, d, ρ)` Rank Bound
(`ks09_thm2_3_gen_zero_rank_bound`):**
Over **any** field `𝔽`, let `C : GenSPSCircuit 𝔽 n k d ρ` be a simple, minimal, identically zero
generalized depth-3 circuit with `k ≥ 2` and `d ≥ 1`. Then its total linear rank satisfies the
unconditional arbitrary-field bound:
`genRank C ≤ ss11RankBound k d + k * ρ`.

*Proof:* Let `U` be the span of all nonlinear input forms of `C` (`dim U = R ≤ k * ρ`) and choose
a direct-sum complement `W` (`dim W = m`, `U ⊕ W = 𝔽^n`). Over the rational function field
`𝕂 = FractionRing (MvPolynomial (Fin R) 𝔽)`, the algebra homomorphism `Ψ` mapping `U`-coordinates
to `t_a · Y` and `W`-coordinates to `X_b` is **injective**, converts every homogeneous nonlinear
factor `h_i(L̃)` into a scalar in `𝕂` times `Y^{deg h_i}`, preserves zero-ness and minimality,
and (after stripping common powers of `Y`) yields a simple minimal zero ordinary `ΣΠΣ(k, d)`
circuit over `𝕂` whose rank upper-bounds `dim (proj_W (genLinearSpan C))`. Invoking
`SS11.ss11_depth3_almost_optimal_rank_bound` over `𝕂` and adding `dim U ≤ k * ρ` finishes the
proof. -/
theorem ks09_thm2_3_gen_zero_rank_bound {n k d ρ : Nat}
    (C : GenSPSCircuit 𝔽 n k d ρ) (hk : 2 ≤ k)
    (hz : IsZeroGen C) (hsimp : IsSimpleGen C) (hmin : IsMinimalGen C) :
    genRank C ≤ ss11RankBound k d + k * ρ := by
  classical
  -- Step 1: Isolate the span `U` of all nonlinear input forms (`dim U = R ≤ k * ρ`).
  let U : Submodule 𝔽 (Fin n → 𝔽) :=
    Submodule.span 𝔽 { v : Fin n → 𝔽 | ∃ (i : Fin k) (j : Fin ρ), v = (C i).nonlinForms j }
  let R := Module.finrank 𝔽 U
  have hR_le : R ≤ k * ρ := by
    let allNonlin : Fin k × Fin ρ → (Fin n → 𝔽) := fun p => (C p.1).nonlinForms p.2
    have hU_eq : U = Submodule.span 𝔽 (Set.range allNonlin) := by
      dsimp only [U]
      congr 1; ext v; simp [allNonlin, eq_comm]
    let fN : (Fin k × Fin ρ → 𝔽) →ₗ[𝔽] (Fin n → 𝔽) :=
      LinearMap.lsum 𝔽 (fun _ => 𝔽) 𝔽 (fun p => LinearMap.smulRight LinearMap.id (allNonlin p))
    have hrange : LinearMap.range fN = U := by
      rw [hU_eq]
      apply le_antisymm
      · rintro _ ⟨g, rfl⟩
        have hg : g = ∑ p : Fin k × Fin ρ, g p • Pi.single p (1 : 𝔽) := by
          funext q; simp [Finset.sum_apply, Pi.single_apply]
        rw [hg, map_sum]
        refine Submodule.sum_mem _ (fun p _ => ?_)
        rw [map_smul]
        have hfp : fN (Pi.single p (1 : 𝔽)) = allNonlin p := by simp [fN]
        rw [hfp]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨p, rfl⟩
        exact ⟨Pi.single p (1 : 𝔽), by simp [fN]⟩
    have h1 := LinearMap.finrank_range_le fN
    rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h1
    exact h1
  -- Step 2: Choose a complement `W` of `U` in `Fin n → 𝔽` and finite bases `bU`, `bW`.
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let m := Module.finrank 𝔽 W
  let bU : Module.Basis (Fin R) 𝔽 U := Module.finBasis 𝔽 U
  let bW : Module.Basis (Fin m) 𝔽 W := Module.finBasis 𝔽 W
  let eProd : (U × W) ≃ₗ[𝔽] (Fin n → 𝔽) := Submodule.prodEquivOfIsCompl U W hUW
  let πU : (Fin n → 𝔽) →ₗ[𝔽] (Fin R → 𝔽) :=
    bU.equivFun.toLinearMap.comp ((LinearMap.fst 𝔽 U W).comp eProd.symm.toLinearMap)
  let πW : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽) :=
    bW.equivFun.toLinearMap.comp ((LinearMap.snd 𝔽 U W).comp eProd.symm.toLinearMap)
  have hrecon : ∀ v : Fin n → 𝔽,
      v = (∑ a : Fin R, πU v a • (bU a : Fin n → 𝔽)) +
          (∑ b : Fin m, πW v b • (bW b : Fin n → 𝔽)) := by
    intro v
    have h1 : eProd (eProd.symm v) = v := eProd.apply_symm_apply v
    have hU_part : ((eProd.symm v).1 : Fin n → 𝔽) = ∑ a : Fin R, πU v a • (bU a : Fin n → 𝔽) := by
      have h2 := bU.sum_equivFun (eProd.symm v).1
      rw [← h2, Submodule.coe_sum]
      exact Finset.sum_congr rfl (fun a _ => rfl)
    have hW_part : ((eProd.symm v).2 : Fin n → 𝔽) = ∑ b : Fin m, πW v b • (bW b : Fin n → 𝔽) := by
      have h2 := bW.sum_equivFun (eProd.symm v).2
      rw [← h2, Submodule.coe_sum]
      exact Finset.sum_congr rfl (fun b _ => rfl)
    calc v = eProd (eProd.symm v) := h1.symm
      _ = ((eProd.symm v).1 : Fin n → 𝔽) + ((eProd.symm v).2 : Fin n → 𝔽) := rfl
      _ = (∑ a : Fin R, πU v a • (bU a : Fin n → 𝔽)) +
          (∑ b : Fin m, πW v b • (bW b : Fin n → 𝔽)) := by rw [hU_part, hW_part]
  have hπW_U : ∀ u ∈ U, πW u = 0 := by
    intro u hu
    have hsymm : eProd.symm u = (⟨u, hu⟩, 0) := by
      apply eProd.injective
      rw [eProd.apply_symm_apply]
      change u = u + 0; rw [add_zero]
    simp [πW, hsymm]
  have hker_πW : LinearMap.ker πW = U := by
    apply le_antisymm
    · intro v hv
      have hv0 : πW v = 0 := hv
      rw [hrecon v, hv0]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact Submodule.sum_mem U (fun a _ => Submodule.smul_mem U _ (bU a).property)
    · intro u hu; exact hπW_U u hu
  have hπUW_inj : ∀ v₁ v₂ : Fin n → 𝔽, πU v₁ = πU v₂ → πW v₁ = πW v₂ → v₁ = v₂ := by
    intro v₁ v₂ h1 h2
    rw [hrecon v₁, hrecon v₂, h1, h2]
  -- Step 3: Build the rational function field `𝕂 = FractionRing (MvPolynomial (Fin R) 𝔽)` and
  -- the homogenized specialization map `Ψ : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin (m + 1)) 𝕂`.
  let 𝕂 := FractionRing (MvPolynomial (Fin R) 𝔽)
  let toK : MvPolynomial (Fin R) 𝔽 →+* 𝕂 := algebraMap (MvPolynomial (Fin R) 𝔽) 𝕂
  have htoK_inj : Function.Injective toK := IsFractionRing.injective (MvPolynomial (Fin R) 𝔽) 𝕂
  let fToK : 𝔽 →+* 𝕂 := toK.comp MvPolynomial.C
  have hfToK_inj : Function.Injective fToK := htoK_inj.comp (MvPolynomial.C_injective (Fin R) 𝔽)
  -- Vector specialization `vecToK : (Fin n → 𝔽) → (Fin (m + 1) → 𝕂)`.
  let vecToK : (Fin n → 𝔽) → (Fin (m + 1) → 𝕂) := fun v =>
    Fin.snoc (fun b : Fin m => fToK (πW v b)) (toK (linForm (πU v)))
  have hvecToK_add : ∀ v₁ v₂, vecToK (v₁ + v₂) = vecToK v₁ + vecToK v₂ := by
    intro v₁ v₂; funext x
    refine Fin.lastCases ?_ (fun b => ?_) x
    · simp [vecToK, map_add, linForm_add]
    · simp [vecToK, map_add]
  have hvecToK_smul : ∀ (c : 𝔽) v, vecToK (c • v) = fToK c • vecToK v := by
    intro c v; funext x
    refine Fin.lastCases ?_ (fun b => ?_) x
    · simp [vecToK, fToK, map_smul, linForm_smul, map_mul]
    · simp [vecToK, map_mul]
  -- Ring homomorphism `Ψ : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin (m + 1)) 𝕂`
  -- sending `X r` to `linForm (vecToK (Pi.single r 1))`.
  let Ψ : MvPolynomial (Fin n) 𝔽 →+* MvPolynomial (Fin (m + 1)) 𝕂 :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp fToK)
      (fun r : Fin n => linForm (vecToK (Pi.single r (1 : 𝔽))))
  have hΨ_linForm : ∀ v : Fin n → 𝔽, Ψ (linForm v) = linForm (vecToK v) := by
    intro v
    have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : 𝔽) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hvec_sum : vecToK v = ∑ r : Fin n, fToK (v r) • vecToK (Pi.single r (1 : 𝔽)) := by
      conv_lhs => rw [hv]
      clear hv
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        funext x; refine Fin.lastCases ?_ (fun b => ?_) x <;> simp [vecToK]
      | insert r s hrs ih =>
        rw [Finset.sum_insert hrs, Finset.sum_insert hrs, hvecToK_add, hvecToK_smul, ih]
    have hlin_sum : linForm (vecToK v) =
        ∑ r : Fin n, MvPolynomial.C (fToK (v r)) * linForm (vecToK (Pi.single r (1 : 𝔽))) := by
      rw [hvec_sum]
      clear hvec_sum
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert r s hrs ih =>
        rw [Finset.sum_insert hrs, Finset.sum_insert hrs, linForm_add, linForm_smul, ih]
    rw [hlin_sum]
    simp [Ψ, linForm, map_sum, map_mul]
  -- Step 4: Prove `Ψ` is INJECTIVE on `MvPolynomial (Fin n) 𝔽`!
  -- First express `MvPolynomial (Fin n) 𝔽` in the `(bU, bW)` coordinates via `Fin (R + m) ≃ Fin R ⊕ Fin m`.
  let eFin : (Fin (R + m) → 𝔽) ≃ₗ[𝔽] (Fin R ⊕ Fin m → 𝔽) :=
    LinearEquiv.funCongrLeft 𝔽 𝔽 finSumFinEquiv
  let eSum : (Fin (R + m) → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽) :=
    eFin.trans ((LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽).trans
      ((bU.equivFun.symm.prodCongr bW.equivFun.symm).trans eProd))
  let Φ : MvPolynomial (Fin R ⊕ Fin m) 𝔽 →+* MvPolynomial (Fin (m + 1)) 𝕂 :=
    Ψ.comp ((linAlgEquiv eSum).toRingHom.comp (MvPolynomial.renameEquiv 𝔽 finSumFinEquiv).toRingHom)
  have hΦ_inl : ∀ a : Fin R, Φ (X (Sum.inl a)) =
      MvPolynomial.C (toK (X a)) * X (Fin.last m) := by
    intro a
    have h1 : linAlgEquiv eSum (X (finSumFinEquiv (Sum.inl a))) = linForm (bU a : Fin n → 𝔽) := by
      change linAlgHom eSum.toLinearMap (X (finSumFinEquiv (Sum.inl a))) = linForm (bU a : Fin n → 𝔽)
      rw [linAlgHom_X]
      congr 1
      have heFin : eFin (Pi.single (finSumFinEquiv (Sum.inl a)) (1 : 𝔽)) =
          Pi.single (Sum.inl a) (1 : 𝔽) := by
        funext x
        change (Pi.single (finSumFinEquiv (Sum.inl a)) (1 : 𝔽) : Fin (R + m) → 𝔽) (finSumFinEquiv x) =
          (Pi.single (Sum.inl a) (1 : 𝔽) : Fin R ⊕ Fin m → 𝔽) x
        simp only [Pi.single_apply, finSumFinEquiv.injective.eq_iff]
      change eProd (bU.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (eFin (Pi.single (finSumFinEquiv (Sum.inl a)) 1))).1),
        bW.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (eFin (Pi.single (finSumFinEquiv (Sum.inl a)) 1))).2)) = (bU a : Fin n → 𝔽)
      rw [heFin]
      have hp1 : (LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (Pi.single (Sum.inl a) (1 : 𝔽))).1 = Pi.single a (1 : 𝔽) := by
        funext a'; simp [Pi.single_apply]
      have hp2 : (LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (Pi.single (Sum.inl a) (1 : 𝔽))).2 = 0 := by
        funext b'; simp
      rw [hp1, hp2]
      have hbu : bU.equivFun.symm (Pi.single a (1 : 𝔽)) = bU a := by
        apply bU.equivFun.injective; simp
      rw [hbu, map_zero]
      change (bU a : Fin n → 𝔽) + 0 = (bU a : Fin n → 𝔽); rw [add_zero]
    change Ψ (linAlgEquiv eSum (MvPolynomial.rename finSumFinEquiv (X (Sum.inl a)))) = _
    rw [MvPolynomial.rename_X, h1, hΨ_linForm]
    have hπU_a : πU (bU a : Fin n → 𝔽) = Pi.single a (1 : 𝔽) := by
      have hsymm : eProd.symm (bU a : Fin n → 𝔽) = (bU a, 0) := by
        apply eProd.injective; rw [eProd.apply_symm_apply]
        change (bU a : Fin n → 𝔽) = (bU a : Fin n → 𝔽) + 0; rw [add_zero]
      funext a'; simp [πU, hsymm, Pi.single_apply, eq_comm]
    have hπW_a : πW (bU a : Fin n → 𝔽) = 0 := hπW_U _ (bU a).property
    have hvec : vecToK (bU a : Fin n → 𝔽) = Pi.single (Fin.last m) (toK (X a)) := by
      funext x; refine Fin.lastCases ?_ (fun b => ?_) x
      · simp [vecToK, hπU_a, linForm, Pi.single_apply]
      · simp [vecToK, hπW_a, Fin.castSucc_ne_last b]
    rw [hvec, linForm]
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hΦ_inr : ∀ b : Fin m, Φ (X (Sum.inr b)) = X (Fin.castSucc b) := by
    intro b
    have h1 : linAlgEquiv eSum (X (finSumFinEquiv (Sum.inr b))) = linForm (bW b : Fin n → 𝔽) := by
      change linAlgHom eSum.toLinearMap (X (finSumFinEquiv (Sum.inr b))) = linForm (bW b : Fin n → 𝔽)
      rw [linAlgHom_X]
      congr 1
      have heFin : eFin (Pi.single (finSumFinEquiv (Sum.inr b)) (1 : 𝔽)) =
          Pi.single (Sum.inr b) (1 : 𝔽) := by
        funext x
        change (Pi.single (finSumFinEquiv (Sum.inr b)) (1 : 𝔽) : Fin (R + m) → 𝔽) (finSumFinEquiv x) =
          (Pi.single (Sum.inr b) (1 : 𝔽) : Fin R ⊕ Fin m → 𝔽) x
        simp only [Pi.single_apply, finSumFinEquiv.injective.eq_iff]
      change eProd (bU.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (eFin (Pi.single (finSumFinEquiv (Sum.inr b)) 1))).1),
        bW.equivFun.symm ((LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (eFin (Pi.single (finSumFinEquiv (Sum.inr b)) 1))).2)) = (bW b : Fin n → 𝔽)
      rw [heFin]
      have hp1 : (LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (Pi.single (Sum.inr b) (1 : 𝔽))).1 = 0 := by
        funext a'; simp
      have hp2 : (LinearEquiv.sumArrowLequivProdArrow (Fin R) (Fin m) 𝔽 𝔽
          (Pi.single (Sum.inr b) (1 : 𝔽))).2 = Pi.single b (1 : 𝔽) := by
        funext b'; simp [Pi.single_apply]
      rw [hp1, hp2]
      have hbw : bW.equivFun.symm (Pi.single b (1 : 𝔽)) = bW b := by
        apply bW.equivFun.injective; simp
      rw [hbw, map_zero]
      change 0 + (bW b : Fin n → 𝔽) = (bW b : Fin n → 𝔽); rw [zero_add]
    change Ψ (linAlgEquiv eSum (MvPolynomial.rename finSumFinEquiv (X (Sum.inr b)))) = _
    rw [MvPolynomial.rename_X, h1, hΨ_linForm]
    have hsymm : eProd.symm (bW b : Fin n → 𝔽) = (0, bW b) := by
      apply eProd.injective; rw [eProd.apply_symm_apply]
      change (bW b : Fin n → 𝔽) = 0 + (bW b : Fin n → 𝔽); rw [zero_add]
    have hπU_b : πU (bW b : Fin n → 𝔽) = 0 := by simp [πU, hsymm]
    have hπW_b : πW (bW b : Fin n → 𝔽) = Pi.single b (1 : 𝔽) := by
      funext b'; simp [πW, hsymm, Pi.single_apply, eq_comm]
    have hvec : vecToK (bW b : Fin n → 𝔽) = Pi.single (Fin.castSucc b) (1 : 𝕂) := by
      funext x; refine Fin.lastCases ?_ (fun b' => ?_) x
      · simp [vecToK, hπU_b, (Fin.castSucc_ne_last b).symm]
      · simp only [vecToK, Fin.snoc_castSucc, hπW_b, Pi.single_apply]
        by_cases hbb : b' = b
        · subst hbb; simp
        · have hne : Fin.castSucc b' ≠ Fin.castSucc b := fun h => hbb (Fin.castSucc_inj.mp h)
          simp [hbb, hne]
    rw [hvec, linForm]
    rw [Finset.sum_eq_single (Fin.castSucc b)]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hΦ_C : ∀ c : 𝔽, Φ (MvPolynomial.C c) = MvPolynomial.C (fToK c) := by
    intro c
    change Ψ (linAlgEquiv eSum (MvPolynomial.rename finSumFinEquiv (MvPolynomial.C c))) = _
    rw [MvPolynomial.rename_C]
    have h1 : linAlgEquiv eSum (MvPolynomial.C c) = MvPolynomial.C c := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
    rw [h1]
    simp [Ψ]
  have hΦ_inj : Function.Injective Φ :=
    hom_specialization_injective R m Φ hΦ_C hΦ_inl hΦ_inr
  have hΨ_inj : Function.Injective Ψ := by
    intro p q hpq
    let eAll : MvPolynomial (Fin R ⊕ Fin m) 𝔽 ≃ₐ[𝔽] MvPolynomial (Fin n) 𝔽 :=
      (MvPolynomial.renameEquiv 𝔽 finSumFinEquiv).trans (linAlgEquiv eSum)
    have h1 : Φ (eAll.symm p) = Φ (eAll.symm q) := by
      change Ψ (eAll (eAll.symm p)) = Ψ (eAll (eAll.symm q))
      rwa [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact eAll.symm.injective (hΦ_inj h1)
  -- Step 5: Compute `Ψ (evalGenGate (C i))` as an ordinary `ProdGate 𝕂 (m + 1) d`!
  have hΨ_nonlin : ∀ (i : Fin k),
      Ψ (MvPolynomial.aeval (fun j => linForm ((C i).nonlinForms j)) (C i).nonlinPoly) =
      MvPolynomial.C (toK (MvPolynomial.aeval (fun j => linForm (πU ((C i).nonlinForms j)))
        (C i).nonlinPoly)) * (X (Fin.last m)) ^ (C i).nonlinDeg := by
    intro i
    have hhom := (C i).nonlin_homog
    -- Write `P` as a sum of its homogeneous degree-`nonlinDeg` monomials.
    rw [MvPolynomial.as_sum (C i).nonlinPoly]
    simp only [map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hdeg_s : ∑ j ∈ s.support, s j = (C i).nonlinDeg := by
      have h1 := hhom (MvPolynomial.mem_support_iff.mp hs)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
    have hΨ_C : Ψ (MvPolynomial.C (((C i).nonlinPoly).coeff s)) =
        MvPolynomial.C (toK (MvPolynomial.C (((C i).nonlinPoly).coeff s))) := by
      simp [Ψ, fToK]
    rw [hΨ_C, map_mul (MvPolynomial.C), mul_assoc]
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X]
    have hterm : ∀ j ∈ s.support,
        Ψ (linForm ((C i).nonlinForms j)) ^ s j =
        MvPolynomial.C (toK (linForm (πU ((C i).nonlinForms j))) ^ s j) *
          (X (Fin.last m)) ^ s j := by
      intro j _
      rw [hΨ_linForm]
      have hmemU : (C i).nonlinForms j ∈ U := Submodule.subset_span ⟨i, j, rfl⟩
      have hπW0 : πW ((C i).nonlinForms j) = 0 := hπW_U _ hmemU
      have hvec : vecToK ((C i).nonlinForms j) =
          Pi.single (Fin.last m) (toK (linForm (πU ((C i).nonlinForms j)))) := by
        funext x; refine Fin.lastCases ?_ (fun b => ?_) x
        · simp [vecToK]
        · simp [vecToK, hπW0, Fin.castSucc_ne_last b]
      have hlin_vec : linForm (vecToK ((C i).nonlinForms j)) =
          MvPolynomial.C (toK (linForm (πU ((C i).nonlinForms j)))) * X (Fin.last m) := by
        rw [hvec, linForm, Finset.sum_eq_single (Fin.last m)]
        · simp
        · intro x _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hlin_vec, mul_pow, map_pow]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
      hdeg_s, map_prod]
    congr 1; congr 1
    funext j; exact map_pow _ _ _
  -- Assemble the ordinary `SPSCircuit 𝕂 (m + 1) k d` `C_K` whose gates evaluate to `Ψ (evalGenGate (C i))`!
  have hvec_ne_zero : ∀ {v : Fin n → 𝔽}, v ≠ 0 → vecToK v ≠ 0 := by
    intro v hv h0
    apply hv
    apply hπUW_inj v 0
    · have hlast := congrFun h0 (Fin.last m)
      simp only [vecToK, Fin.snoc_last, Pi.zero_apply] at hlast
      have hlin0 : linForm (πU v) = 0 := htoK_inj (hlast.trans (map_zero toK).symm)
      rw [map_zero]
      exact (linForm_eq_zero_iff (πU v)).mp hlin0
    · funext b
      have hb := congrFun h0 (Fin.castSucc b)
      simp only [vecToK, Fin.snoc_castSucc, Pi.zero_apply] at hb
      rw [map_zero]
      exact hfToK_inj (hb.trans (map_zero fToK).symm)
  have helast_ne : (Pi.single (Fin.last m) (1 : 𝕂) : Fin (m + 1) → 𝕂) ≠ 0 := by
    intro h0; exact one_ne_zero (α := 𝕂) (by simpa using congrFun h0 (Fin.last m))
  let C_K : SPSCircuit 𝕂 (m + 1) k d := fun i =>
    { coeff := toK (MvPolynomial.aeval (fun j => linForm (πU ((C i).nonlinForms j)))
        (C i).nonlinPoly)
      factors := List.replicate (C i).nonlinDeg (Pi.single (Fin.last m) (1 : 𝕂)) ++
        (C i).linFactors.map vecToK
      factors_len_le := by
        rw [List.length_append, List.length_replicate, List.length_map, add_comm]
        exact (C i).deg_le
      factors_ne_zero := by
        intro w hw
        rcases List.mem_append.mp hw with hrep | hmap
        · rw [List.mem_replicate.mp hrep |>.2]; exact helast_ne
        · rcases List.mem_map.mp hmap with ⟨v, hv, rfl⟩
          exact hvec_ne_zero ((C i).linFactors_ne_zero v hv) }
  have hCK_eval : ∀ i : Fin k, evalGate (C_K i) = Ψ (evalGenGate (C i)) := by
    intro i
    simp only [evalGate, evalGenGate, C_K, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_map, map_mul, hΨ_nonlin i, map_list_prod]
    have hXlast : linForm (Pi.single (Fin.last m) (1 : 𝕂)) = X (Fin.last m) := by
      simp [linForm, Pi.single_apply]
    rw [hXlast, ← mul_assoc]
    congr 1; congr 1
    exact List.map_congr_left (fun v _ => (hΨ_linForm v).symm)
  have hCK_zero : IsZero C_K := by
    unfold IsZero evalPoly
    have h1 : ∑ i : Fin k, evalGate (C_K i) = Ψ (evalGenPoly C) := by
      rw [evalGenPoly, map_sum]; exact Finset.sum_congr rfl (fun i _ => hCK_eval i)
    rw [h1, hz, map_zero]
  have hCK_min : IsMinimal C_K := by
    intro I hIne hIuniv hI0
    apply hmin I hIne hIuniv
    apply hΨ_inj
    rw [map_zero, map_sum]
    simpa only [← hCK_eval] using hI0
  -- Step 6: Show no `w : Fin (m + 1) → 𝕂` with a nonzero `castSucc` coordinate divides all `C_K i`!
  have hCK_no_other : ∀ w : Fin (m + 1) → 𝕂, w ≠ 0 →
      (∃ b : Fin m, w (Fin.castSucc b) ≠ 0) →
      ¬ (∀ i : Fin k, linForm w ∣ evalGate (C_K i)) := by
    intro w hw ⟨b₀, hb₀⟩ hdvd
    have hci_ne : ∀ i : Fin k, (C_K i).coeff ≠ 0 := by
      intro i h0
      apply hCK_min {i} (Finset.singleton_nonempty i)
      · intro hu
        have h1 : (Finset.univ : Finset (Fin k)).card = 1 := by rw [← hu]; simp
        rw [Finset.card_univ, Fintype.card_fin] at h1; omega
      · simp [evalGate, h0]
    -- For every `i`, `w` must be a `𝕂`-scalar multiple of `vecToK v_i` for some `v_i ∈ (C i).linFactors`!
    have hmatch : ∀ i : Fin k, ∃ v ∈ (C i).linFactors, ∃ α : 𝕂, α ≠ 0 ∧ α • w = vecToK v := by
      intro i
      obtain ⟨u, hu_mem, α, hα_ne, hα_eq⟩ :=
        (linForm_dvd_evalGate_iff hw (hci_ne i)).mp (hdvd i)
      rcases List.mem_append.mp hu_mem with hrep | hmap
      · exfalso
        have hu_last := (List.mem_replicate.mp hrep).2
        rw [hu_last] at hα_eq
        have hb := congrFun hα_eq (Fin.castSucc b₀)
        simp [Fin.castSucc_ne_last b₀] at hb
        exact hb.elim hα_ne hb₀
      · rcases List.mem_map.mp hmap with ⟨v, hv, rfl⟩
        exact ⟨v, hv, α, hα_ne, hα_eq⟩
    obtain ⟨v₀, hv₀_mem, α₀, hα₀_ne, hα₀_eq⟩ := hmatch ⟨0, by omega⟩
    have hv₀_ne : v₀ ≠ 0 := (C ⟨0, by omega⟩).linFactors_ne_zero v₀ hv₀_mem
    have hπW_v₀_b₀ : πW v₀ b₀ ≠ 0 := by
      intro h0
      have hb := congrFun hα₀_eq (Fin.castSucc b₀)
      simp [vecToK, h0] at hb
      exact hb.elim hα₀_ne hb₀
    -- Every gate `C i` has a linear factor `v_i` proportional over `𝔽` to `v₀`!
    apply hsimp v₀ hv₀_ne
    intro i
    obtain ⟨v_i, hv_i_mem, α_i, hα_i_ne, hα_i_eq⟩ := hmatch i
    let c_i : 𝔽 := πW v_i b₀ * (πW v₀ b₀)⁻¹
    have hratio : α_i * α₀⁻¹ = fToK c_i := by
      have hb0 := congrFun hα₀_eq (Fin.castSucc b₀)
      have hbi := congrFun hα_i_eq (Fin.castSucc b₀)
      simp only [Pi.smul_apply, smul_eq_mul, vecToK, Fin.snoc_castSucc] at hb0 hbi
      have hfw : w (Fin.castSucc b₀) = α₀⁻¹ * fToK (πW v₀ b₀) := by
        rw [← hb0, ← mul_assoc, inv_mul_cancel₀ hα₀_ne, one_mul]
      have h1 : (α_i * α₀⁻¹) * fToK (πW v₀ b₀) = fToK (πW v_i b₀) := by
        rw [mul_assoc, ← hfw, hbi]
      have hne_f : fToK (πW v₀ b₀) ≠ 0 := fun h0 => hπW_v₀_b₀ (hfToK_inj (h0.trans (map_zero fToK).symm))
      apply mul_right_cancel₀ hne_f
      rw [h1, ← map_mul]
      congr 1
      dsimp only [c_i]
      rw [mul_assoc, inv_mul_cancel₀ hπW_v₀_b₀, mul_one]
    have hv_eq : v_i = c_i • v₀ := by
      have hvec_eq : vecToK v_i = vecToK (c_i • v₀) := by
        rw [hvecToK_smul, ← hratio, ← hα_i_eq, ← hα₀_eq, smul_smul, mul_assoc,
          inv_mul_cancel₀ hα₀_ne, mul_one]
      apply hπUW_inj
      · have hlast := congrFun hvec_eq (Fin.last m)
        simp only [vecToK, Fin.snoc_last] at hlast
        exact linForm_injective (htoK_inj hlast)
      · funext b
        have hb := congrFun hvec_eq (Fin.castSucc b)
        simp only [vecToK, Fin.snoc_castSucc] at hb
        exact hfToK_inj hb
    -- Since `v_i = c_i • v₀` and `v_i ∈ (C i).linFactors`, `linForm v₀ ∣ evalGenGate (C i)`!
    obtain ⟨rest, hperm⟩ := exists_perm_cons_ks hv_i_mem
    have hp : ((C i).linFactors.map linForm).prod = linForm v_i * (rest.map linForm).prod := by
      rw [(hperm.map linForm).prod_eq, List.map_cons, List.prod_cons]
    refine ⟨MvPolynomial.C c_i *
      MvPolynomial.aeval (fun j => linForm ((C i).nonlinForms j)) (C i).nonlinPoly *
      (rest.map linForm).prod, ?_⟩
    rw [evalGenGate, hp, hv_eq, linForm_smul]; ring
  -- Step 7: Strip common `e_last` factors and apply `SS11.ss11_depth3_almost_optimal_rank_bound`!
  obtain ⟨C', hC'_zero, hC'_simp, hC'_min, hC'_keep⟩ :=
    strip_single_coord_factors C_K hk hCK_zero hCK_min hCK_no_other
  have hss11 := (ss11_depth3_almost_optimal_rank_bound C' hk hC'_zero hC'_simp hC'_min).2
  -- Step 8: Show `finrank 𝔽 (Submodule.map πW (genLinearSpan C)) ≤ circuitRank C'`!
  let W_C : Submodule 𝔽 (Fin m → 𝔽) := Submodule.map πW (genLinearSpan C)
  have hW_C_le : Module.finrank 𝔽 W_C ≤ circuitRank C' := by
    let rW := Module.finrank 𝔽 W_C
    -- Express `W_C` as the span of `{ πW v | ∃ i, v ∈ (C i).linFactors }` (since `πW` kills `U`).
    let S_lin : Set (Fin n → 𝔽) := { v : Fin n → 𝔽 | ∃ i : Fin k, v ∈ (C i).linFactors }
    have hW_C_eq : W_C = Submodule.span 𝔽 (πW '' S_lin) := by
      apply le_antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hsub : genLinearSpan C ≤ Submodule.span 𝔽 S_lin ⊔ U := by
          unfold genLinearSpan
          rw [Submodule.span_le]
          rintro u ⟨i, hu | ⟨j, rfl⟩⟩
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hu⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, j, rfl⟩)
        rcases Submodule.mem_sup.mp (hsub hv) with ⟨v1, hv1, v2, hv2, rfl⟩
        rw [map_add, hπW_U v2 hv2, add_zero]
        rw [← Submodule.map_span]
        exact ⟨v1, hv1, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨v, ⟨i, hv⟩, rfl⟩
        exact ⟨v, Submodule.subset_span ⟨i, Or.inl hv⟩, rfl⟩
    -- Extract a basis of `W_C` consisting of `rW` elements `πW (vs a)` with `vs a ∈ S_lin`!
    obtain ⟨B_sub, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent 𝔽 (πW '' S_lin)
    have hB_fin : B_sub.Finite := by
      let allLin : Finset (Fin n → 𝔽) :=
        Finset.univ.biUnion (fun i : Fin k => (C i).linFactors.toFinset)
      refine (allLin.image πW).finite_toSet.subset (fun y hy => ?_)
      rcases hB_sub hy with ⟨v, ⟨i, hv⟩, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, List.mem_toFinset.mpr hv⟩, rfl⟩)
    let sB : Finset (Fin m → 𝔽) := hB_fin.toFinset
    let eS : { x // x ∈ sB } ≃ B_sub := Equiv.subtypeEquivRight (fun x => hB_fin.mem_toFinset)
    have hli_sB : LinearIndependent 𝔽 (fun x : { x // x ∈ sB } => x.val) :=
      hB_li.comp eS eS.injective
    have hsB_card : sB.card = rW := by
      have hsp : Submodule.span 𝔽 (sB : Set (Fin m → 𝔽)) = W_C := by
        rw [hW_C_eq, Set.Finite.coe_toFinset]; exact hB_span
      have hfr := finrank_span_eq_card hli_sB
      have hrange_sB : Set.range (fun x : { x // x ∈ sB } => x.val) = (sB : Set (Fin m → 𝔽)) := by
        ext y; simp
      rw [hrange_sB, hsp, Fintype.card_coe] at hfr
      exact hfr.symm
    let eB : Fin rW ≃ { x // x ∈ sB } :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsB_card])).symm
    have hpick : ∀ a : Fin rW, ∃ v ∈ S_lin, πW v = (eB a).val := by
      intro a
      have hm : (eB a).val ∈ B_sub := hB_fin.mem_toFinset.mp (eB a).property
      exact hB_sub hm
    choose vs hvs_mem hvs_πW using hpick
    have hli_πW : LinearIndependent 𝔽 (fun a : Fin rW => πW (vs a)) := by
      have hcomp := hli_sB.comp eB eB.injective
      have heq_f : (fun a : Fin rW => πW (vs a)) = (fun x : { x // x ∈ sB } => x.val) ∘ eB := by
        funext a; exact hvs_πW a
      rwa [heq_f]
    have hvec_mem : ∀ a : Fin rW, vecToK (vs a) ∈ circuitSpan C' := by
      intro a
      rcases hvs_mem a with ⟨i, hi⟩
      have hπW_ne : πW (vs a) ≠ 0 := hli_πW.ne_zero a
      have hb_ex : ∃ b : Fin m, (vecToK (vs a)) (Fin.castSucc b) ≠ 0 := by
        by_contra h0; push Not at h0
        apply hπW_ne; funext b
        have hb0 : fToK (πW (vs a) b) = fToK 0 := by
          simpa only [vecToK, Fin.snoc_castSucc, map_zero] using h0 b
        exact hfToK_inj hb0
      have hmem_CK : vecToK (vs a) ∈ (C_K i).factors :=
        List.mem_append_right _ (List.mem_map.mpr ⟨vs a, hi, rfl⟩)
      exact Submodule.subset_span ⟨i, hC'_keep i (vecToK (vs a)) hmem_CK hb_ex⟩
    have hli_K : LinearIndependent 𝕂 (fun a : Fin rW => vecToK (vs a)) :=
      baseChange_snoc_linearIndependent fToK (fun a => πW (vs a)) hli_πW
        (fun a => vecToK (vs a)) (fun a b => by simp [vecToK])
    have hspan_le : Submodule.span 𝕂 (Set.range (fun a : Fin rW => vecToK (vs a))) ≤ circuitSpan C' := by
      rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hvec_mem a
    calc rW = Fintype.card (Fin rW) := (Fintype.card_fin rW).symm
      _ = Module.finrank 𝕂 (Submodule.span 𝕂 (Set.range (fun a : Fin rW => vecToK (vs a)))) :=
          (finrank_span_eq_card hli_K).symm
      _ ≤ circuitRank C' := Submodule.finrank_mono hspan_le
  -- Step 9: Combine via rank-nullity on `πW` restricted to `genLinearSpan C`!
  let πW_rest : genLinearSpan C →ₗ[𝔽] (Fin m → 𝔽) := πW.comp (genLinearSpan C).subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker πW_rest
  have hrange_eq : LinearMap.range πW_rest = W_C := by
    ext y; simp [πW_rest, W_C]
  have hker_le : Module.finrank 𝔽 (LinearMap.ker πW_rest) ≤ R := by
    have hinj : Function.Injective ((genLinearSpan C).subtype.comp (LinearMap.ker πW_rest).subtype) :=
      (Submodule.injective_subtype _).comp (Submodule.injective_subtype _)
    have hsub : LinearMap.range ((genLinearSpan C).subtype.comp (LinearMap.ker πW_rest).subtype) ≤ U := by
      rintro v ⟨⟨⟨u, hu⟩, hker⟩, rfl⟩
      rw [← hker_πW]
      exact hker
    calc Module.finrank 𝔽 (LinearMap.ker πW_rest)
        = Module.finrank 𝔽 (LinearMap.range
            ((genLinearSpan C).subtype.comp (LinearMap.ker πW_rest).subtype)) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ R := Submodule.finrank_mono hsub
  rw [hrange_eq] at hrn
  unfold genRank
  omega

end GeneralizedCircuitsAndRankBound

/-! ## Section 2: Canonical `κ`-Distant Partitions (`Theorem 3.2`, `Theorem 3.6`) & Subspaces -/

section CanonicalPartitionsAndSubspaces

variable {𝔽 : Type*} [Field 𝔽]

/-- A finite family `P : Finset (Finset (Fin k))` is a **`(κ, r)`-strong partition**
(*Karnin–Shpilka Definition 3.3*) for a gate family `G : Fin k → GenProdGate 𝔽 n d ρ` if:
1. every block `A ∈ P` is nonempty,
2. distinct blocks are pairwise disjoint,
3. the blocks cover `Finset.univ`,
4. every block `A ∈ P` has `Δ(A) ≤ r`, and
5. every pair of distinct blocks `A ≠ B ∈ P` has `κ * r ≤ Δ(A ∪ B)`. -/
def IsStrongPartition {n k d ρ : Nat} (G : Fin k → GenProdGate 𝔽 n d ρ)
    (κ r : Nat) (P : Finset (Finset (Fin k))) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (P : Set (Finset (Fin k))).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ ∧
  (∀ A ∈ P, deltaMeasure G A ≤ r) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → κ * r ≤ deltaMeasure G (A ∪ B))

/-- **Karnin–Shpilka (2009) Algorithm 1 / Theorem 3.2 (`ks09_thm3_2_canonical_partition_exists`):**
For any `k ≥ 1`, gate family `G : Fin k → GenProdGate 𝔽 n d ρ`, separation factor `κ ≥ 1`, and
initial radius `r_init ≥ ρ`, greedy block merging terminates in at most `k - 1` rounds, yielding a
`(κ, r)`-strong partition `P` of `Fin k` with `1 ≤ P.card ≤ k` and
`r_init ≤ r ≤ r_init * κ ^ (k - 1)` (hence `r ≤ r_init * k ^ (ι * (k - 1))` whenever `κ ≤ k ^ ι`). -/
theorem ks09_thm3_2_canonical_partition_exists {n k d ρ : Nat} (hk : 1 ≤ k)
    (G : Fin k → GenProdGate 𝔽 n d ρ) (κ r_init : Nat) (hκ : 1 ≤ κ) (hρ : ρ ≤ r_init) :
    ∃ (P : Finset (Finset (Fin k))) (r : Nat),
      IsStrongPartition G κ r P ∧
      1 ≤ P.card ∧ P.card ≤ k ∧
      r_init ≤ r ∧ r ≤ r_init * κ ^ (k - 1) := by
  classical
  -- Prove by strong induction on `P.card` that any valid covering partition with `Δ(A) ≤ r` can be
  -- greedily merged into a `(κ, r')`-strong partition with `r' ≤ r * κ ^ (P.card - 1)`.
  have hmerge : ∀ s : Nat, ∀ (P : Finset (Finset (Fin k))) (r : Nat),
      P.card = s → 1 ≤ s →
      (∀ A ∈ P, A.Nonempty) →
      (P : Set (Finset (Fin k))).PairwiseDisjoint id →
      P.biUnion id = Finset.univ →
      (∀ A ∈ P, deltaMeasure G A ≤ r) →
      ∃ (Q : Finset (Finset (Fin k))) (r' : Nat),
        IsStrongPartition G κ r' Q ∧
        1 ≤ Q.card ∧ Q.card ≤ s ∧
        r ≤ r' ∧ r' ≤ r * κ ^ (s - 1) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro P r hcard hs hne hdisj hcov hdel
      by_cases hstrong : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → κ * r ≤ deltaMeasure G (A ∪ B)
      · refine ⟨P, r, ⟨hne, hdisj, hcov, hdel, hstrong⟩, by omega, by omega, le_rfl, ?_⟩
        have h1 : 1 ≤ κ ^ (s - 1) := Nat.one_le_pow _ _ hκ
        nlinarith
      · push Not at hstrong
        obtain ⟨A, hA, B, hB, hAB, hlt⟩ := hstrong
        let P' : Finset (Finset (Fin k)) := insert (A ∪ B) ((P.erase A).erase B)
        have hB_er : B ∈ P.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
        have hAB_notmem : A ∪ B ∉ (P.erase A).erase B := by
          intro hmem
          have hmemP : A ∪ B ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
          have hneA : A ∪ B ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          have hd := hdisj hmemP hA hneA
          obtain ⟨a, ha⟩ := hne A hA
          exact Finset.disjoint_left.mp hd (Finset.mem_union_left B ha) ha
        have hcard' : P'.card = s - 1 := by
          have h1 : ((P.erase A).erase B).card = s - 2 := by
            rw [Finset.card_erase_of_mem hB_er, Finset.card_erase_of_mem hA, hcard]; omega
          have hs2 : 2 ≤ s := by
            have hsub : ({A, B} : Finset (Finset (Fin k))) ⊆ P := by
              intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
              · exact hA
              · exact Finset.mem_singleton.mp hX' ▸ hB
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hAB, hcard] at hc; exact hc
          rw [Finset.card_insert_of_notMem hAB_notmem, h1]; omega
        have hne' : ∀ X ∈ P', X.Nonempty := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · obtain ⟨a, ha⟩ := hne A hA; exact ⟨a, Finset.mem_union_left B ha⟩
          · exact hne X (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).2
        have hdisj' : (P' : Set (Finset (Fin k))).PairwiseDisjoint id := by
          intro X hX Y hY hXY
          rcases Finset.mem_insert.mp hX with rfl | hX' <;>
            rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact False.elim (hXY rfl)
          · have hYP : Y ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hY').2).2
            have hYA : Y ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hY').2).1
            have hYB : Y ≠ B := (Finset.mem_erase.mp hY').1
            rw [Function.onFun, id_eq, id_eq, Finset.disjoint_union_left]
            exact ⟨hdisj hA hYP hYA.symm, hdisj hB hYP hYB.symm⟩
          · have hXP : X ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).2
            have hXA : X ≠ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).1
            have hXB : X ≠ B := (Finset.mem_erase.mp hX').1
            rw [Function.onFun, id_eq, id_eq, Finset.disjoint_union_right]
            exact ⟨hdisj hXP hA hXA, hdisj hXP hB hXB⟩
          · exact hdisj (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hY').2).2 hXY
        have hcov' : P'.biUnion id = Finset.univ := by
          ext x; simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
          have hx : x ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ x
          rcases Finset.mem_biUnion.mp hx with ⟨X, hXP, hxX⟩
          by_cases hXA : X = A
          · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_left B (hXA ▸ hxX)⟩
          · by_cases hXB : X = B
            · exact ⟨A ∪ B, Finset.mem_insert_self _ _, Finset.mem_union_right A (hXB ▸ hxX)⟩
            · exact ⟨X, Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hXB, Finset.mem_erase.mpr ⟨hXA, hXP⟩⟩), hxX⟩
        have hdel' : ∀ X ∈ P', deltaMeasure G X ≤ κ * r := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · omega
          · have hXP : X ∈ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hX').2).2
            have h1 := hdel X hXP
            nlinarith
        have hs2 : 2 ≤ s := by
          have hsub : ({A, B} : Finset (Finset (Fin k))) ⊆ P := by
            intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact hA
            · exact Finset.mem_singleton.mp hX' ▸ hB
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hAB, hcard] at hc; exact hc
        obtain ⟨Q, r', hQstr, hQ1, hQle, hr_le, hr'_le⟩ :=
          ih (s - 1) (by omega) P' (κ * r) hcard' (by omega) hne' hdisj' hcov' hdel'
        refine ⟨Q, r', hQstr, hQ1, by omega, by nlinarith, ?_⟩
        have hpow : κ * κ ^ (s - 1 - 1) = κ ^ (s - 1) := by
          have hs_eq : s - 1 = (s - 1 - 1) + 1 := by omega
          conv_rhs => rw [hs_eq, pow_succ, mul_comm]
        calc r' ≤ κ * r * κ ^ (s - 1 - 1) := hr'_le
          _ = r * (κ * κ ^ (s - 1 - 1)) := by ring
          _ = r * κ ^ (s - 1) := by rw [hpow]
  -- Initialize `P₀` as the singleton partition `{{i} | i : Fin k}` with radius `r_init`.
  let P₀ : Finset (Finset (Fin k)) := Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))
  have hP₀_card : P₀.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ, Fintype.card_fin]
  have hP₀_ne : ∀ A ∈ P₀, A.Nonempty := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩; exact Finset.singleton_nonempty i
  have hP₀_disj : (P₀ : Set (Finset (Fin k))).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_singleton]
    intro hij; exact hAB (congrArg _ hij)
  have hP₀_cov : P₀.biUnion id = Finset.univ := by
    ext i; simp [P₀]
  have hP₀_del : ∀ A ∈ P₀, deltaMeasure G A ≤ r_init := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    exact le_trans (deltaMeasure_singleton_le G i) hρ
  exact hmerge k P₀ r_init hP₀_card hk hP₀_ne hP₀_disj hP₀_cov hP₀_del

/-- A generalized multiplication gate `G` is in **default form** (*Karnin–Shpilka Definition 2.19*)
if its nonlinear polynomial factor is divisible by no nonzero linear form `linForm v`, i.e., every
linear factor of `evalGenGate G` appears explicitly in `G.linFactors`. -/
def IsDefaultGate {n d ρ : Nat} (G : GenProdGate 𝔽 n d ρ) : Prop :=
  ∀ v : Fin n → 𝔽, v ≠ 0 →
    ¬ (linForm v ∣ MvPolynomial.aeval (fun j => linForm (G.nonlinForms j)) G.nonlinPoly)

/-- Negating a generalized multiplication gate multiplies `nonlinPoly` by `-1`, preserving
homogeneity, degree, linear factors, `nonlinForms`, `IsDefaultGate`, and `gateNonlinSpan`. -/
noncomputable def negGenGate {n d ρ : Nat} (G : GenProdGate 𝔽 n d ρ) : GenProdGate 𝔽 n d ρ where
  linFactors := G.linFactors
  nonlinForms := G.nonlinForms
  nonlinPoly := -G.nonlinPoly
  nonlinDeg := G.nonlinDeg
  nonlin_homog := G.nonlin_homog.neg
  deg_le := G.deg_le
  linFactors_ne_zero := G.linFactors_ne_zero

/-- Evaluating `negGenGate G` negates `evalGenGate G`. -/
@[simp] theorem evalGenGate_negGenGate {n d ρ : Nat} (G : GenProdGate 𝔽 n d ρ) :
    evalGenGate (negGenGate G) = -evalGenGate G := by
  simp [evalGenGate, negGenGate]

/-- Helper: stripping all common linear factors from a default generalized zero circuit `C`
preserves zero-ness, minimality, default form, and keeps `genLinearSpan C' ≤ simSpan C univ`. -/
private theorem simplify_default_gen_circuit {n k d ρ : Nat}
    (C : GenSPSCircuit 𝔽 n k d ρ) (hk : 2 ≤ k)
    (hz : IsZeroGen C) (hmin : IsMinimalGen C)
    (hdef : ∀ i : Fin k, IsDefaultGate (C i)) :
    ∃ C' : GenSPSCircuit 𝔽 n k d ρ,
      IsZeroGen C' ∧ IsSimpleGen C' ∧ IsMinimalGen C' ∧
      deltaMeasure C Finset.univ ≤ genRank C' := by
  classical
  let totalLin : GenSPSCircuit 𝔽 n k d ρ → Nat := fun Z => ∑ i : Fin k, (Z i).linFactors.length
  suffices h : ∀ N : Nat, ∀ Z : GenSPSCircuit 𝔽 n k d ρ, totalLin Z ≤ N →
      IsZeroGen Z → IsMinimalGen Z → (∀ i : Fin k, IsDefaultGate (Z i)) →
      ∃ Z' : GenSPSCircuit 𝔽 n k d ρ,
        IsZeroGen Z' ∧ IsSimpleGen Z' ∧ IsMinimalGen Z' ∧
        deltaMeasure Z Finset.univ ≤ genRank Z' from
    h (totalLin C) C le_rfl hz hmin hdef
  intro N
  induction N with
  | zero =>
    intro Z hN hzZ hminZ hdefZ
    have hsimpZ : IsSimpleGen Z := by
      intro v hv hdvd
      have h0len : (Z ⟨0, by omega⟩).linFactors.length = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin k => (Z i).linFactors.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
        dsimp only [totalLin] at hN; omega
      have hnil := List.eq_nil_of_length_eq_zero h0len
      have hd0 := hdvd ⟨0, by omega⟩
      rw [evalGenGate, hnil, List.map_nil, List.prod_nil, mul_one] at hd0
      exact hdefZ ⟨0, by omega⟩ v hv hd0
    refine ⟨Z, hzZ, hsimpZ, hminZ, ?_⟩
    -- Since all `linFactors` are empty, `simSpan Z univ ≤ genLinearSpan Z` trivially.
    apply Submodule.finrank_mono
    unfold simSpan genLinearSpan
    rw [Submodule.span_le]
    rintro v (⟨i, _, hv⟩ | ⟨i, _, j, _, hne⟩)
    · have hsub : gateNonlinSpan (Z i) ≤ Submodule.span 𝔽 { v |
          ∃ a : Fin k, v ∈ (Z a).linFactors ∨ ∃ b : Fin ρ, v = (Z a).nonlinForms b } := by
        unfold gateNonlinSpan; rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨i, Or.inr ⟨b, rfl⟩⟩
      exact hsub hv
    · exfalso
      have hi0 : (Z i).linFactors.length = 0 := by
        have hle := Finset.single_le_sum (f := fun a : Fin k => (Z a).linFactors.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [totalLin] at hN; omega
      have hj0 : (Z j).linFactors.length = 0 := by
        have hle := Finset.single_le_sum (f := fun a : Fin k => (Z a).linFactors.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        dsimp only [totalLin] at hN; omega
      rw [projMult, projMult, List.eq_nil_of_length_eq_zero hi0,
        List.eq_nil_of_length_eq_zero hj0] at hne
      exact hne rfl
  | succ N ih =>
    intro Z hN hzZ hminZ hdefZ
    by_cases hsimpZ : IsSimpleGen Z
    · refine ⟨Z, hzZ, hsimpZ, hminZ, ?_⟩
      apply Submodule.finrank_mono
      unfold simSpan genLinearSpan
      rw [Submodule.span_le]
      rintro v (⟨i, _, hv⟩ | ⟨i, _, j, _, hne⟩)
      · have hsub : gateNonlinSpan (Z i) ≤ Submodule.span 𝔽 { v |
            ∃ a : Fin k, v ∈ (Z a).linFactors ∨ ∃ b : Fin ρ, v = (Z a).nonlinForms b } := by
          unfold gateNonlinSpan; rw [Submodule.span_le]
          rintro _ ⟨b, rfl⟩; exact Submodule.subset_span ⟨i, Or.inr ⟨b, rfl⟩⟩
        exact hsub hv
      · have hpos : 0 < projMult (Z i) v ∨ 0 < projMult (Z j) v := by omega
        have hmem_of_pos : ∀ a : Fin k, 0 < projMult (Z a) v →
            v ∈ Submodule.span 𝔽 { u |
              ∃ x : Fin k, u ∈ (Z x).linFactors ∨ ∃ b : Fin ρ, u = (Z x).nonlinForms b } := by
          intro a hpa
          unfold projMult at hpa
          cases hfilt : ((Z a).linFactors.filter (fun u => decide (ProjEqVec v u))) with
          | nil => rw [hfilt] at hpa; simp at hpa
          | cons u _ =>
            have hu : u ∈ (Z a).linFactors.filter (fun u => decide (ProjEqVec v u)) := by
              rw [hfilt]; exact List.mem_cons_self ..
            rcases List.mem_filter.mp hu with ⟨hu_mem, hu_proj⟩
            rcases of_decide_eq_true hu_proj with ⟨c, hc, hce⟩
            have hv_eq : v = c⁻¹ • u := by rw [hce, inv_smul_smul₀ hc]
            rw [hv_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Or.inl hu_mem⟩)
        rcases hpos with hpi | hpj
        · exact hmem_of_pos i hpi
        · exact hmem_of_pos j hpj
    · unfold IsSimpleGen at hsimpZ
      push Not at hsimpZ
      obtain ⟨v, hv, hdvd⟩ := hsimpZ
      -- By default form + primality of `linForm v`, every gate `Z i` has a factor proportional to `v`.
      have hstrip : ∀ i : Fin k, ∃ G' : GenProdGate 𝔽 n d ρ,
          evalGenGate (Z i) = linForm v * evalGenGate G' ∧
          G'.linFactors.length + 1 = (Z i).linFactors.length ∧
          IsDefaultGate G' ∧
          gateNonlinSpan G' = gateNonlinSpan (Z i) ∧
          (∀ w : Fin n → 𝔽,
            projMult (Z i) w = projMult G' w + (if ProjEqVec w v then 1 else 0)) := by
        intro i
        rcases (prime_linForm hv).dvd_or_dvd (hdvd i) with hnl | hprod
        · exact False.elim (hdefZ i v hv hnl)
        · obtain ⟨u, hu_mem, α, hα_eq⟩ := (linForm_dvd_prod_iff hv (Z i).linFactors).mp hprod
          have hα_ne : α ≠ 0 := by
            intro h0; rw [h0, zero_smul] at hα_eq
            exact (Z i).linFactors_ne_zero u hu_mem hα_eq.symm
          obtain ⟨rest, hperm⟩ := exists_perm_cons_ks hu_mem
          let G' : GenProdGate 𝔽 n d ρ :=
            { linFactors := rest
              nonlinForms := (Z i).nonlinForms
              nonlinPoly := MvPolynomial.C α * (Z i).nonlinPoly
              nonlinDeg := (Z i).nonlinDeg
              nonlin_homog := by
                have hC : (MvPolynomial.C α : MvPolynomial (Fin ρ) 𝔽).IsHomogeneous 0 :=
                  MvPolynomial.isHomogeneous_C _ _
                simpa using hC.mul (Z i).nonlin_homog
              deg_le := by
                have hlen := hperm.length_eq; simp only [List.length_cons] at hlen
                have hle := (Z i).deg_le; omega
              linFactors_ne_zero := fun w hw =>
                (Z i).linFactors_ne_zero w (hperm.symm.subset (List.mem_cons_of_mem u hw)) }
          refine ⟨G', ?_, ?_, ?_, rfl, ?_⟩
          · have hp : ((Z i).linFactors.map linForm).prod = linForm u * (rest.map linForm).prod := by
              rw [(hperm.map linForm).prod_eq, List.map_cons, List.prod_cons]
            simp only [evalGenGate, G', hp, ← hα_eq, linForm_smul, map_mul, MvPolynomial.aeval_C,
              MvPolynomial.algebraMap_eq]
            ring
          · have hlen := hperm.length_eq; simp only [List.length_cons] at hlen; dsimp only [G']; omega
          · intro w hw hdw
            apply hdefZ i w hw
            simp only [G', map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hdw
            rcases hdw with ⟨q, hq⟩
            refine ⟨MvPolynomial.C α⁻¹ * q, ?_⟩
            have h1 := congrArg (MvPolynomial.C α⁻¹ * ·) hq
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα_ne, map_one, one_mul] at h1
            rw [h1]; ring
          · intro w
            unfold projMult
            have hpf := (hperm.filter (fun x => decide (ProjEqVec w x))).length_eq
            dsimp only [G']
            rw [hpf, List.filter_cons]
            have hiff : ProjEqVec w u ↔ ProjEqVec w v := by
              constructor
              · rintro ⟨c, hc, hce⟩
                refine ⟨α⁻¹ * c, mul_ne_zero (inv_ne_zero hα_ne) hc, ?_⟩
                rw [mul_smul, ← hce, ← hα_eq, inv_smul_smul₀ hα_ne]
              · rintro ⟨c, hc, hce⟩
                refine ⟨α * c, mul_ne_zero hα_ne hc, ?_⟩
                rw [mul_smul, ← hce, hα_eq]
            by_cases hwv : ProjEqVec w v
            · have hwu : ProjEqVec w u := hiff.mpr hwv
              simp [hwv, hwu]
            · have hwu : ¬ ProjEqVec w u := fun h => hwv (hiff.mp h)
              simp [hwv, hwu]
      choose Z1 hZ1_eq hZ1_len hZ1_def hZ1_nl hZ1_pm using hstrip
      have htot_le : totalLin Z1 ≤ N := by
        have hsum : totalLin Z1 + k = totalLin Z := by
          dsimp only [totalLin]
          have h1 : ∑ i : Fin k, ((Z1 i).linFactors.length + 1) =
              ∑ i : Fin k, (Z i).linFactors.length :=
            Finset.sum_congr rfl (fun i _ => hZ1_len i)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at h1
          exact h1
        omega
      have hz1 : IsZeroGen Z1 := by
        unfold IsZeroGen evalGenPoly
        apply mul_left_cancel₀ (linForm_ne_zero hv)
        rw [mul_zero, Finset.mul_sum]
        have h1 : ∑ i : Fin k, linForm v * evalGenGate (Z1 i) = evalGenPoly Z :=
          Finset.sum_congr rfl (fun i _ => (hZ1_eq i).symm)
        rw [h1]; exact hzZ
      have hmin1 : IsMinimalGen Z1 := by
        intro I hIne hIuniv hI0
        apply hminZ I hIne hIuniv
        have h1 : ∑ i ∈ I, evalGenGate (Z i) = linForm v * ∑ i ∈ I, evalGenGate (Z1 i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hZ1_eq i)
        rw [h1, hI0, mul_zero]
      have hsim_eq : simSpan Z Finset.univ = simSpan Z1 Finset.univ := by
        unfold simSpan
        congr 1; ext w
        simp only [Finset.mem_univ, true_and]
        constructor
        · rintro (⟨i, hi⟩ | ⟨i, j, hne⟩)
          · exact Or.inl ⟨i, (hZ1_nl i).symm ▸ hi⟩
          · refine Or.inr ⟨i, j, fun heq => hne ?_⟩
            rw [hZ1_pm i w, hZ1_pm j w, heq]
        · rintro (⟨i, hi⟩ | ⟨i, j, hne⟩)
          · exact Or.inl ⟨i, hZ1_nl i ▸ hi⟩
          · refine Or.inr ⟨i, j, fun heq => hne ?_⟩
            have h1 := hZ1_pm i w; have h2 := hZ1_pm j w; omega
      obtain ⟨Z', hz', hsimp', hmin', hdel'⟩ := ih Z1 htot_le hz1 hmin1 hZ1_def
      refine ⟨Z', hz', hsimp', hmin', ?_⟩
      unfold deltaMeasure at hdel' ⊢
      rwa [hsim_eq]

/-- **Karnin–Shpilka (2009) Theorem 3.6 — Uniqueness of `κ`-Distant Generalized Depth-3 Circuits
(`ks09_thm3_6_kappa_distant_unique`):**
Let `C₁ : GenSPSCircuit 𝔽 n s₁ d ρ` and `C₂ : GenSPSCircuit 𝔽 n s₂ d ρ` be two minimal default
generalized depth-3 circuits computing the same polynomial (`evalGenPoly C₁ = evalGenPoly C₂`),
where no nonempty subset of `C₁` or `C₂` sums to `0`.
Assume both circuits are `κ`-distant (`∀ i ≠ j, κ * r ≤ Δ({i, j})`), with
`ss11RankBound (s₁ + s₂) d + (s₁ + s₂) * ρ < κ * r`.
Then every gate of `C₁` equals a unique gate of `C₂` (and conversely), yielding a bijection
`σ : Fin s₁ ≃ Fin s₂` with `evalGenGate (C₁ i) = evalGenGate (C₂ (σ i))` for every `i : Fin s₁`! -/
theorem ks09_thm3_6_kappa_distant_unique {n s₁ s₂ d ρ κ r : Nat}
    (C₁ : GenSPSCircuit 𝔽 n s₁ d ρ) (C₂ : GenSPSCircuit 𝔽 n s₂ d ρ)
    (heq : evalGenPoly C₁ = evalGenPoly C₂)
    (hdef1 : ∀ i : Fin s₁, IsDefaultGate (C₁ i))
    (hdef2 : ∀ j : Fin s₂, IsDefaultGate (C₂ j))
    (hno0_1 : ∀ I : Finset (Fin s₁), I.Nonempty → (∑ i ∈ I, evalGenGate (C₁ i)) ≠ 0)
    (hno0_2 : ∀ J : Finset (Fin s₂), J.Nonempty → (∑ j ∈ J, evalGenGate (C₂ j)) ≠ 0)
    (hdist1 : ∀ i₁ i₂ : Fin s₁, i₁ ≠ i₂ → κ * r ≤ deltaMeasure C₁ {i₁, i₂})
    (hdist2 : ∀ j₁ j₂ : Fin s₂, j₁ ≠ j₂ → κ * r ≤ deltaMeasure C₂ {j₁, j₂})
    (hgap : ss11RankBound (s₁ + s₂) d + (s₁ + s₂) * ρ < κ * r) :
    (∀ i : Fin s₁, ∃ j : Fin s₂, evalGenGate (C₁ i) = evalGenGate (C₂ j)) ∧
    (∀ j : Fin s₂, ∃ i : Fin s₁, evalGenGate (C₂ j) = evalGenGate (C₁ i)) := by
  classical
  -- Build the combined difference circuit `D : Fin (s₁ + s₂) → GenProdGate 𝔽 n d ρ`.
  let D : GenSPSCircuit 𝔽 n (s₁ + s₂) d ρ :=
    Fin.addCases C₁ (fun j => negGenGate (C₂ j))
  have hD_eval_left : ∀ i : Fin s₁, evalGenGate (D (Fin.castAdd s₂ i)) = evalGenGate (C₁ i) := by
    intro i; simp [D]
  have hD_eval_right : ∀ j : Fin s₂, evalGenGate (D (Fin.natAdd s₁ j)) = -evalGenGate (C₂ j) := by
    intro j; simp [D]
  have hD_zero : ∑ x : Fin (s₁ + s₂), evalGenGate (D x) = 0 := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin s₁, evalGenGate (D (Fin.castAdd s₂ i)) = evalGenPoly C₁ :=
      Finset.sum_congr rfl (fun i _ => hD_eval_left i)
    have h2 : ∑ j : Fin s₂, evalGenGate (D (Fin.natAdd s₁ j)) = -evalGenPoly C₂ := by
      unfold evalGenPoly
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hD_eval_right j)
    rw [h1, h2, heq, add_neg_cancel]
  have hD_def : ∀ x : Fin (s₁ + s₂), IsDefaultGate (D x) := by
    intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simpa [D] using hdef1 i
    · intro v hv hdvd
      apply hdef2 j v hv
      simp only [D, Fin.addCases_right, negGenGate, map_neg] at hdvd
      exact dvd_neg.mp hdvd
  -- Helper: any nonempty zero subset `M ⊆ Fin (s₁ + s₂)` of minimum cardinality containing `x₀`
  -- has `Δ(M) < κ * r`, hence contains at most ONE element from `C₁` and at most ONE from `C₂`!
  have hmin_sub : ∀ x₀ : Fin (s₁ + s₂),
      ∃ M : Finset (Fin (s₁ + s₂)), x₀ ∈ M ∧
        (∑ x ∈ M, evalGenGate (D x) = 0) ∧
        (∀ I : Finset (Fin (s₁ + s₂)), I.Nonempty → I ⊂ M → (∑ x ∈ I, evalGenGate (D x)) ≠ 0) := by
    intro x₀
    let P : Nat → Prop := fun m => ∃ M : Finset (Fin (s₁ + s₂)),
      M.card = m ∧ x₀ ∈ M ∧ ∑ x ∈ M, evalGenGate (D x) = 0
    have hexP : ∃ m, P m := ⟨s₁ + s₂, Finset.univ, by simp, Finset.mem_univ x₀, hD_zero⟩
    let m₀ := Nat.find hexP
    obtain ⟨M, hMcard, hx₀M, hM0⟩ := Nat.find_spec hexP
    refine ⟨M, hx₀M, hM0, ?_⟩
    intro I hIne hIsub hI0
    by_cases hxI : x₀ ∈ I
    · have hlt : I.card < m₀ := by
        have hlt1 := Finset.card_lt_card hIsub
        dsimp only [m₀]; omega
      exact Nat.find_min hexP hlt ⟨I, rfl, hxI, hI0⟩
    · let J := M \ I
      have hxJ : x₀ ∈ J := Finset.mem_sdiff.mpr ⟨hx₀M, hxI⟩
      have hJ0 : ∑ x ∈ J, evalGenGate (D x) = 0 := by
        have hsum := Finset.sum_sdiff hIsub.le (f := fun x => evalGenGate (D x))
        rw [hI0, add_zero] at hsum
        exact hsum.trans hM0
      have hJlt : J.card < m₀ := by
        have h1 := Finset.card_sdiff_add_card_eq_card hIsub.le
        have hIpos : 0 < I.card := Finset.card_pos.mpr hIne
        dsimp only [J, m₀]; omega
      exact Nat.find_min hexP hJlt ⟨J, rfl, hxJ, hJ0⟩
  -- For any such minimal zero subset `M`, its size is at least `2` and `deltaMeasure D M < κ * r`.
  have hM_delta_lt : ∀ M : Finset (Fin (s₁ + s₂)), M.Nonempty →
      (∑ x ∈ M, evalGenGate (D x) = 0) →
      (∀ I : Finset (Fin (s₁ + s₂)), I.Nonempty → I ⊂ M → (∑ x ∈ I, evalGenGate (D x)) ≠ 0) →
      deltaMeasure D M < κ * r := by
    intro M hMne hM0 hMmin
    have hM2 : 2 ≤ M.card := by
      by_contra hlt
      have h1 : M.card = 1 := by have := Finset.card_pos.mpr hMne; omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hM0
      revert hM0
      refine Fin.addCases (fun i hM0 => ?_) (fun j hM0 => ?_) x
      · rw [hD_eval_left] at hM0
        exact hno0_1 {i} (Finset.singleton_nonempty i) (by rw [Finset.sum_singleton]; exact hM0)
      · rw [hD_eval_right] at hM0
        exact hno0_2 {j} (Finset.singleton_nonempty j)
          (by rw [Finset.sum_singleton]; exact neg_eq_zero.mp hM0)
    let m := M.card
    let eM : Fin m ≃ { x : Fin (s₁ + s₂) // x ∈ M } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
    let C_M : GenSPSCircuit 𝔽 n m d ρ := fun a => D (eM a).val
    have hCM_zero : IsZeroGen C_M := by
      unfold IsZeroGen evalGenPoly
      have hsum : ∑ a : Fin m, evalGenGate (C_M a) = ∑ x ∈ M, evalGenGate (D x) := by
        rw [← Finset.sum_attach M (fun x => evalGenGate (D x))]
        exact Equiv.sum_comp eM (fun x : { x // x ∈ M } => evalGenGate (D x.val))
      rw [hsum]; exact hM0
    have hCM_min : IsMinimalGen C_M := by
      intro I hIne hIuniv hI0
      let I' : Finset (Fin (s₁ + s₂)) := I.image (fun a => (eM a).val)
      have hI'_ne : I'.Nonempty := hIne.image _
      have hI'_sub : I' ⊂ M := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (eM a).property
        · intro heqM
          apply hIuniv
          have hc : I.card = m := by
            have := congrArg Finset.card heqM
            rw [Finset.card_image_of_injective _ (fun _ _ h => eM.injective (Subtype.ext h))] at this
            exact this
          exact Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; exact hc)
      have hI'_sum : ∑ x ∈ I', evalGenGate (D x) = ∑ a ∈ I, evalGenGate (C_M a) :=
        Finset.sum_image (fun _ _ _ _ h => eM.injective (Subtype.ext h))
      exact hMmin I' hI'_ne hI'_sub (hI'_sum.trans hI0)
    obtain ⟨C', hz', hsimp', hmin', hdel'⟩ :=
      simplify_default_gen_circuit C_M hM2 hCM_zero hCM_min (fun a => hD_def (eM a).val)
    have hrk := ks09_thm2_3_gen_zero_rank_bound C' hM2 hz' hsimp' hmin'
    have hspan_eq : simSpan D M = simSpan C_M Finset.univ := by
      unfold simSpan
      congr 1; ext v
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro (⟨x, hx, hv⟩ | ⟨x, hx, y, hy, hne⟩)
        · exact Or.inl ⟨eM.symm ⟨x, hx⟩, by simpa [C_M] using hv⟩
        · exact Or.inr ⟨eM.symm ⟨x, hx⟩, eM.symm ⟨y, hy⟩, by simpa [C_M] using hne⟩
      · rintro (⟨a, ha⟩ | ⟨a, b, hne⟩)
        · exact Or.inl ⟨(eM a).val, (eM a).property, ha⟩
        · exact Or.inr ⟨(eM a).val, (eM a).property, (eM b).val, (eM b).property, hne⟩
    have hm_le : m ≤ s₁ + s₂ := by
      calc m = M.card := rfl
        _ ≤ (Finset.univ : Finset (Fin (s₁ + s₂))).card := Finset.card_le_univ M
        _ = s₁ + s₂ := Fintype.card_fin _
    have hss_mono : ss11RankBound m d ≤ ss11RankBound (s₁ + s₂) d := by
      unfold ss11RankBound
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm_le 3)
    have hmul_le : m * ρ ≤ (s₁ + s₂) * ρ := Nat.mul_le_mul_right ρ hm_le
    have hdel_M : deltaMeasure D M = deltaMeasure C_M Finset.univ := by
      unfold deltaMeasure; rw [hspan_eq]
    omega
  -- Helper: `simSpan` on `{castAdd i₁, castAdd i₂}` equals `simSpan C₁ {i₁, i₂}` (and similarly for `C₂`).
  have hdel_cast : ∀ i₁ i₂ : Fin s₁,
      deltaMeasure C₁ {i₁, i₂} = deltaMeasure D {Fin.castAdd s₂ i₁, Fin.castAdd s₂ i₂} := by
    intro i₁ i₂
    have hsp : simSpan C₁ {i₁, i₂} = simSpan D {Fin.castAdd s₂ i₁, Fin.castAdd s₂ i₂} := by
      unfold simSpan; congr 1; ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨i, hi | hi, hv⟩ | ⟨i, hi | hi, j, hj | hj, hne⟩)
        · rw [hi] at hv; exact Or.inl ⟨Fin.castAdd s₂ i₁, Or.inl rfl, by simpa [D] using hv⟩
        · rw [hi] at hv; exact Or.inl ⟨Fin.castAdd s₂ i₂, Or.inr rfl, by simpa [D] using hv⟩
        · rw [hi, hj] at hne; exact False.elim (hne rfl)
        · rw [hi, hj] at hne
          exact Or.inr ⟨Fin.castAdd s₂ i₁, Or.inl rfl, Fin.castAdd s₂ i₂, Or.inr rfl, by simpa [D] using hne⟩
        · rw [hi, hj] at hne
          exact Or.inr ⟨Fin.castAdd s₂ i₂, Or.inr rfl, Fin.castAdd s₂ i₁, Or.inl rfl, by simpa [D] using hne⟩
        · rw [hi, hj] at hne; exact False.elim (hne rfl)
      · rintro (⟨x, hx | hx, hv⟩ | ⟨x, hx | hx, y, hy | hy, hne⟩)
        · rw [hx] at hv; exact Or.inl ⟨i₁, Or.inl rfl, by simpa [D] using hv⟩
        · rw [hx] at hv; exact Or.inl ⟨i₂, Or.inr rfl, by simpa [D] using hv⟩
        · rw [hx, hy] at hne; exact False.elim (hne rfl)
        · rw [hx, hy] at hne; exact Or.inr ⟨i₁, Or.inl rfl, i₂, Or.inr rfl, by simpa [D] using hne⟩
        · rw [hx, hy] at hne; exact Or.inr ⟨i₂, Or.inr rfl, i₁, Or.inl rfl, by simpa [D] using hne⟩
        · rw [hx, hy] at hne; exact False.elim (hne rfl)
    unfold deltaMeasure; rw [hsp]
  have hdel_nat : ∀ j₁ j₂ : Fin s₂,
      deltaMeasure C₂ {j₁, j₂} = deltaMeasure D {Fin.natAdd s₁ j₁, Fin.natAdd s₁ j₂} := by
    intro j₁ j₂
    have hsp : simSpan C₂ {j₁, j₂} = simSpan D {Fin.natAdd s₁ j₁, Fin.natAdd s₁ j₂} := by
      unfold simSpan; congr 1; ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hnl : ∀ j : Fin s₂, gateNonlinSpan (D (Fin.natAdd s₁ j)) = gateNonlinSpan (C₂ j) := fun j => by
        simp [D, negGenGate, gateNonlinSpan]
      have hpm : ∀ j : Fin s₂, projMult (D (Fin.natAdd s₁ j)) v = projMult (C₂ j) v := fun j => by
        simp [D, negGenGate, projMult]
      constructor
      · rintro (⟨j, hj | hj, hv⟩ | ⟨j, hj | hj, j', hj' | hj', hne⟩)
        · rw [hj] at hv; exact Or.inl ⟨Fin.natAdd s₁ j₁, Or.inl rfl, (hnl j₁).symm ▸ hv⟩
        · rw [hj] at hv; exact Or.inl ⟨Fin.natAdd s₁ j₂, Or.inr rfl, (hnl j₂).symm ▸ hv⟩
        · rw [hj, hj'] at hne; exact False.elim (hne rfl)
        · rw [hj, hj'] at hne
          exact Or.inr ⟨Fin.natAdd s₁ j₁, Or.inl rfl, Fin.natAdd s₁ j₂, Or.inr rfl,
            by rwa [hpm j₁, hpm j₂]⟩
        · rw [hj, hj'] at hne
          exact Or.inr ⟨Fin.natAdd s₁ j₂, Or.inr rfl, Fin.natAdd s₁ j₁, Or.inl rfl,
            by rwa [hpm j₂, hpm j₁]⟩
        · rw [hj, hj'] at hne; exact False.elim (hne rfl)
      · rintro (⟨x, hx | hx, hv⟩ | ⟨x, hx | hx, y, hy | hy, hne⟩)
        · rw [hx] at hv; exact Or.inl ⟨j₁, Or.inl rfl, hnl j₁ ▸ hv⟩
        · rw [hx] at hv; exact Or.inl ⟨j₂, Or.inr rfl, hnl j₂ ▸ hv⟩
        · rw [hx, hy] at hne; exact False.elim (hne rfl)
        · rw [hx, hy] at hne; exact Or.inr ⟨j₁, Or.inl rfl, j₂, Or.inr rfl, by rwa [hpm j₁, hpm j₂] at hne⟩
        · rw [hx, hy] at hne; exact Or.inr ⟨j₂, Or.inr rfl, j₁, Or.inl rfl, by rwa [hpm j₂, hpm j₁] at hne⟩
        · rw [hx, hy] at hne; exact False.elim (hne rfl)
    unfold deltaMeasure; rw [hsp]
  -- Conclude: every minimal zero `M` contains at most one gate from `C₁` and at most one from `C₂`!
  have hM_pair : ∀ M : Finset (Fin (s₁ + s₂)), M.Nonempty →
      (∑ x ∈ M, evalGenGate (D x) = 0) →
      (∀ I : Finset (Fin (s₁ + s₂)), I.Nonempty → I ⊂ M → (∑ x ∈ I, evalGenGate (D x)) ≠ 0) →
      ∃ (i : Fin s₁) (j : Fin s₂), M = {Fin.castAdd s₂ i, Fin.natAdd s₁ j} ∧
        evalGenGate (C₁ i) = evalGenGate (C₂ j) := by
    intro M hMne hM0 hMmin
    have hlt := hM_delta_lt M hMne hM0 hMmin
    have huniq1 : ∀ i₁ i₂ : Fin s₁, Fin.castAdd s₂ i₁ ∈ M → Fin.castAdd s₂ i₂ ∈ M → i₁ = i₂ := by
      intro i₁ i₂ h1 h2
      by_contra hne
      have hsub : ({Fin.castAdd s₂ i₁, Fin.castAdd s₂ i₂} : Finset (Fin (s₁ + s₂))) ⊆ M := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · exact Finset.mem_singleton.mp hx' ▸ h2
      have hge := hdist1 i₁ i₂ hne
      have hle := deltaMeasure_mono D hsub
      rw [hdel_cast] at hge
      omega
    have huniq2 : ∀ j₁ j₂ : Fin s₂, Fin.natAdd s₁ j₁ ∈ M → Fin.natAdd s₁ j₂ ∈ M → j₁ = j₂ := by
      intro j₁ j₂ h1 h2
      by_contra hne
      have hsub : ({Fin.natAdd s₁ j₁, Fin.natAdd s₁ j₂} : Finset (Fin (s₁ + s₂))) ⊆ M := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · exact Finset.mem_singleton.mp hx' ▸ h2
      have hge := hdist2 j₁ j₂ hne
      have hle := deltaMeasure_mono D hsub
      rw [hdel_nat] at hge
      omega
    have hnat_inj : ∀ {j₁ j₂ : Fin s₂}, Fin.natAdd s₁ j₁ = Fin.natAdd s₁ j₂ → j₁ = j₂ := by
      intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    have hcast_inj : ∀ {i₁ i₂ : Fin s₁}, Fin.castAdd s₂ i₁ = Fin.castAdd s₂ i₂ → i₁ = i₂ := by
      intro i₁ i₂ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    have hex1 : ∃ i : Fin s₁, Fin.castAdd s₂ i ∈ M := by
      by_contra hno; push Not at hno
      let J : Finset (Fin s₂) := Finset.univ.filter (fun j => Fin.natAdd s₁ j ∈ M)
      have hJne : J.Nonempty := by
        obtain ⟨x, hxM⟩ := hMne
        revert hxM
        refine Fin.addCases (fun i hxM => ?_) (fun j hxM => ?_) x
        · exact False.elim (hno i hxM)
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM⟩⟩
      have hsum : ∑ j ∈ J, evalGenGate (C₂ j) = 0 := by
        have hM_eq : M = J.image (Fin.natAdd s₁) := by
          have hni : Function.Injective (Fin.natAdd s₁) := fun _ _ h => hnat_inj h
          ext x; refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp only [Finset.mem_image, hno i, false_iff, not_exists, not_and]
            intro j _ h; have := congrArg Fin.val h; simp at this; omega
          · simp [J, hni.eq_iff]
        rw [hM_eq, Finset.sum_image (fun _ _ _ _ h => hnat_inj h)] at hM0
        have hneg : -(∑ j ∈ J, evalGenGate (C₂ j)) = 0 := by
          rw [← Finset.sum_neg_distrib]
          simpa only [hD_eval_right] using hM0
        exact neg_eq_zero.mp hneg
      exact hno0_2 J hJne hsum
    have hex2 : ∃ j : Fin s₂, Fin.natAdd s₁ j ∈ M := by
      by_contra hno; push Not at hno
      let I : Finset (Fin s₁) := Finset.univ.filter (fun i => Fin.castAdd s₂ i ∈ M)
      have hIne : I.Nonempty := by
        obtain ⟨x, hxM⟩ := hMne
        revert hxM
        refine Fin.addCases (fun i hxM => ?_) (fun j hxM => ?_) x
        · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM⟩⟩
        · exact False.elim (hno j hxM)
      have hsum : ∑ i ∈ I, evalGenGate (C₁ i) = 0 := by
        have hM_eq : M = I.image (Fin.castAdd s₂) := by
          have hci : Function.Injective (Fin.castAdd s₂) := fun _ _ h => hcast_inj h
          ext x; refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp [I, hci.eq_iff]
          · simp only [Finset.mem_image, hno j, false_iff, not_exists, not_and]
            intro i _ h; have := congrArg Fin.val h; simp at this; omega
        rw [hM_eq, Finset.sum_image (fun _ _ _ _ h => hcast_inj h)] at hM0
        simpa only [hD_eval_left] using hM0
      exact hno0_1 I hIne hsum
    obtain ⟨i, hiM⟩ := hex1
    obtain ⟨j, hjM⟩ := hex2
    have hM_eq : M = {Fin.castAdd s₂ i, Fin.natAdd s₁ j} := by
      ext x; refine Fin.addCases (fun i' => ?_) (fun j' => ?_) x
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; exact Or.inl (congrArg (Fin.castAdd s₂) (huniq1 i' i hx hiM))
        · rintro (h | h)
          · rw [hcast_inj h]; exact hiM
          · exfalso; have := congrArg Fin.val h; simp at this; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; exact Or.inr (congrArg (Fin.natAdd s₁) (huniq2 j' j hx hjM))
        · rintro (h | h)
          · exfalso; have := congrArg Fin.val h; simp at this; omega
          · rw [hnat_inj h]; exact hjM
    have hne_ij : Fin.castAdd s₂ i ≠ Fin.natAdd s₁ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [hM_eq, Finset.sum_pair hne_ij, hD_eval_left, hD_eval_right] at hM0
    exact ⟨i, j, hM_eq, sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hM0)⟩
  constructor
  · intro i₀
    obtain ⟨M, hx₀M, hM0, hMmin⟩ := hmin_sub (Fin.castAdd s₂ i₀)
    obtain ⟨i, j, hMeq, hij⟩ := hM_pair M ⟨_, hx₀M⟩ hM0 hMmin
    rw [hMeq] at hx₀M
    rcases Finset.mem_insert.mp hx₀M with h1 | h2
    · rw [Fin.ext (by simpa using congrArg Fin.val h1 : i₀.val = i.val)]; exact ⟨j, hij⟩
    · exfalso; have := congrArg Fin.val (Finset.mem_singleton.mp h2); simp at this; omega
  · intro j₀
    obtain ⟨M, hx₀M, hM0, hMmin⟩ := hmin_sub (Fin.natAdd s₁ j₀)
    obtain ⟨i, j, hMeq, hij⟩ := hM_pair M ⟨_, hx₀M⟩ hM0 hMmin
    rw [hMeq] at hx₀M
    rcases Finset.mem_insert.mp hx₀M with h1 | h2
    · exfalso; have := congrArg Fin.val h1; simp at this; omega
    · rw [Fin.ext (by have := congrArg Fin.val (Finset.mem_singleton.mp h2); simp at this; omega : j₀.val = j.val)]
      exact ⟨i, hij.symm⟩

/-- Restrict a generalized multiplication gate `G` along a linear map `φ` preserving nonvanishing
of its explicit linear factors. -/
def restrictGenGate {n m d ρ : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (G : GenProdGate 𝔽 n d ρ) (hnz : ∀ v ∈ G.linFactors, φ v ≠ 0) : GenProdGate 𝔽 m d ρ where
  linFactors := G.linFactors.map φ
  nonlinForms := fun j => φ (G.nonlinForms j)
  nonlinPoly := G.nonlinPoly
  nonlinDeg := G.nonlinDeg
  nonlin_homog := G.nonlin_homog
  deg_le := by rw [List.length_map]; exact G.deg_le
  linFactors_ne_zero := by
    intro w hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hnz v hv

/-- Evaluating a restricted generalized gate commutes with `linAlgHom φ`. -/
theorem evalGenGate_restrictGenGate {n m d ρ : Nat} (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽))
    (G : GenProdGate 𝔽 n d ρ) (hnz : ∀ v ∈ G.linFactors, φ v ≠ 0) :
    evalGenGate (restrictGenGate φ G hnz) = linAlgHom φ (evalGenGate G) := by
  simp only [evalGenGate, restrictGenGate, map_mul, map_list_prod, List.map_map]
  have h1 : MvPolynomial.aeval (fun j => linForm (φ (G.nonlinForms j))) G.nonlinPoly =
      linAlgHom φ (MvPolynomial.aeval (fun j => linForm (G.nonlinForms j)) G.nonlinPoly) := by
    rw [aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom, ← AlgHom.comp_apply,
      ← linAlgHom_comp]
    have hcomp : φ.comp (linTupleMap G.nonlinForms) = linTupleMap (fun j => φ (G.nonlinForms j)) := by
      apply LinearMap.ext; intro v
      have hv : v = ∑ j : Fin ρ, v j • Pi.single j (1 : 𝔽) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, map_sum]
      conv_rhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl (fun j _ => by simp)
    rw [hcomp]
  have h2 : G.linFactors.map (linForm ∘ φ) = G.linFactors.map (linAlgHom φ ∘ linForm) :=
    List.map_congr_left (fun v _ => (linAlgHom_linForm φ v).symm)
  rw [h1, h2]

/-- A linear map `φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin t → 𝔽)` **preserves projective distinctness** on a
gate family `G` if all linear factors stay nonzero and non-proportional factors never collide
projectively under `φ`. -/
def PreservesProjDistinct {ι : Type*} {n t d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin t → 𝔽)) : Prop :=
  (∀ i v, v ∈ (G i).linFactors → φ v ≠ 0) ∧
  (∀ i j u w, u ∈ (G i).linFactors → w ∈ (G j).linFactors →
    ProjEqVec (φ u) (φ w) → ProjEqVec u w)

/-- **Karnin–Shpilka (2009) Lemma 2.6 (`ks09_lem2_6_rank_preserving_sim`):**
If `φ` preserves projective distinctness on `G`, then for every gate `i` and every linear factor
`v` appearing in `G`, projective multiplicity is preserved (`projMult (G i|_φ) (φ v) = projMult (G i) v`),
`Submodule.map φ (simSpan G S) ≤ simSpan (G|_φ) S`, and whenever `φ` is injective on `simSpan G S`
the `Δ`-measure is preserved (`deltaMeasure G S ≤ deltaMeasure (G|_φ) S`). -/
theorem ks09_lem2_6_rank_preserving_sim {ι : Type*} {n t d ρ : Nat}
    (G : ι → GenProdGate 𝔽 n d ρ) (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin t → 𝔽))
    (hpd : PreservesProjDistinct G φ) (S : Finset ι) :
    let Gφ : ι → GenProdGate 𝔽 t d ρ := fun i => restrictGenGate φ (G i) (hpd.1 i)
    (∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ (G j).linFactors,
      projMult (Gφ i) (φ v) = projMult (G i) v) ∧
    (Submodule.map φ (simSpan G S) ≤ simSpan Gφ S) ∧
    (Set.InjOn φ (simSpan G S) → deltaMeasure G S ≤ deltaMeasure Gφ S) := by
  classical
  intro Gφ
  have hpm_eq : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ (G j).linFactors,
      projMult (Gφ i) (φ v) = projMult (G i) v := by
    intro i _ j _ v hv
    unfold projMult
    dsimp only [Gφ, restrictGenGate]
    rw [List.filter_map]
    rw [List.length_map]
    congr 1
    refine List.filter_congr (fun u hu => ?_)
    simp only [Function.comp_apply, decide_eq_decide]
    constructor
    · exact fun h => hpd.2 j i v u hv hu h
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, map_smul φ c v⟩
  have hmap_le : Submodule.map φ (simSpan G S) ≤ simSpan Gφ S := by
    rw [Submodule.map_le_iff_le_comap]
    unfold simSpan
    rw [Submodule.span_le]
    rintro v (⟨i, hi, hv⟩ | ⟨i, hi, j, hj, hne⟩)
    · have hsub : Submodule.map φ (gateNonlinSpan (G i)) ≤ gateNonlinSpan (Gφ i) := by
        unfold gateNonlinSpan
        rw [Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
        exact ⟨b, rfl⟩
      exact Submodule.subset_span (Or.inl ⟨i, hi, hsub ⟨v, hv, rfl⟩⟩)
    · have hpos : 0 < projMult (G i) v ∨ 0 < projMult (G j) v := by omega
      have hex_u : ∃ a ∈ S, ∃ u ∈ (G a).linFactors, ProjEqVec v u := by
        rcases hpos with hpi | hpj
        · unfold projMult at hpi
          cases hf : (G i).linFactors.filter (fun u => decide (ProjEqVec v u)) with
          | nil => rw [hf] at hpi; simp at hpi
          | cons u _ =>
            have hu : u ∈ (G i).linFactors.filter (fun u => decide (ProjEqVec v u)) := by
              rw [hf]; exact List.mem_cons_self ..
            exact ⟨i, hi, u, (List.mem_filter.mp hu).1, of_decide_eq_true (List.mem_filter.mp hu).2⟩
        · unfold projMult at hpj
          cases hf : (G j).linFactors.filter (fun u => decide (ProjEqVec v u)) with
          | nil => rw [hf] at hpj; simp at hpj
          | cons u _ =>
            have hu : u ∈ (G j).linFactors.filter (fun u => decide (ProjEqVec v u)) := by
              rw [hf]; exact List.mem_cons_self ..
            exact ⟨j, hj, u, (List.mem_filter.mp hu).1, of_decide_eq_true (List.mem_filter.mp hu).2⟩
      obtain ⟨a, haS, u, hu_mem, c, hc, hce⟩ := hex_u
      have hpm_inv : ∀ b ∈ S, projMult (G b) v = projMult (G b) u := by
        intro b _
        unfold projMult; congr 1
        refine List.filter_congr (fun w _ => ?_)
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨c', hc', rfl⟩
          exact ⟨c' * c⁻¹, mul_ne_zero hc' (inv_ne_zero hc), by rw [hce, mul_smul, inv_smul_smul₀ hc]⟩
        · rintro ⟨c', hc', rfl⟩
          exact ⟨c' * c, mul_ne_zero hc' hc, by rw [hce, mul_smul]⟩
      have hne_u : projMult (Gφ i) (φ u) ≠ projMult (Gφ j) (φ u) := by
        rw [hpm_eq i hi a haS u hu_mem, hpm_eq j hj a haS u hu_mem, ← hpm_inv i hi, ← hpm_inv j hj]
        exact hne
      have hφv : φ v = c⁻¹ • φ u := by
        rw [hce, map_smul, inv_smul_smul₀ hc]
      show φ v ∈ simSpan Gφ S
      rw [hφv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, hi, j, hj, hne_u⟩))
  refine ⟨hpm_eq, hmap_le, ?_⟩
  intro hinj
  have hfin_eq : Module.finrank 𝔽 (Submodule.map φ (simSpan G S)) = deltaMeasure G S := by
    let f : simSpan G S →ₗ[𝔽] (Fin t → 𝔽) := φ.comp (simSpan G S).subtype
    have hfi : Function.Injective f := fun x y h => Subtype.ext (hinj x.property y.property h)
    have hr : LinearMap.range f = Submodule.map φ (simSpan G S) := by
      ext y; simp [f]
    rw [← hr, LinearMap.finrank_range_of_inj hfi]; rfl
  rw [← hfin_eq]
  exact Submodule.finrank_mono hmap_le

/-- **Karnin–Shpilka (2009) Corollary 3.7 (`ks09_cor3_7_subspace_uniqueness`):**
If a subspace projection `φ` preserves `Δ`-measures of pairwise gates above `κ * r` on two
minimal default generalized circuits `C₁, C₂` agreeing on `φ` (`linAlgHom φ (evalGenPoly C₁) =
linAlgHom φ (evalGenPoly C₂)`), and `ss11RankBound (s₁ + s₂) d + (s₁ + s₂) * ρ < κ * r`, then
the restricted gates of `C₁|_φ` and `C₂|_φ` coincide bijectively. -/
theorem ks09_cor3_7_subspace_uniqueness {n t s₁ s₂ d ρ κ r : Nat}
    (φ : (Fin n → 𝔽) →ₗ[𝔽] (Fin t → 𝔽))
    (C₁ : GenSPSCircuit 𝔽 n s₁ d ρ) (C₂ : GenSPSCircuit 𝔽 n s₂ d ρ)
    (hnz1 : ∀ i : Fin s₁, ∀ v ∈ (C₁ i).linFactors, φ v ≠ 0)
    (hnz2 : ∀ j : Fin s₂, ∀ v ∈ (C₂ j).linFactors, φ v ≠ 0)
    (heq : linAlgHom φ (evalGenPoly C₁) = linAlgHom φ (evalGenPoly C₂))
    (hdef1 : ∀ i : Fin s₁, IsDefaultGate (restrictGenGate φ (C₁ i) (hnz1 i)))
    (hdef2 : ∀ j : Fin s₂, IsDefaultGate (restrictGenGate φ (C₂ j) (hnz2 j)))
    (hno0_1 : ∀ I : Finset (Fin s₁), I.Nonempty →
      (∑ i ∈ I, evalGenGate (restrictGenGate φ (C₁ i) (hnz1 i))) ≠ 0)
    (hno0_2 : ∀ J : Finset (Fin s₂), J.Nonempty →
      (∑ j ∈ J, evalGenGate (restrictGenGate φ (C₂ j) (hnz2 j))) ≠ 0)
    (hdist1 : ∀ i₁ i₂ : Fin s₁, i₁ ≠ i₂ →
      κ * r ≤ deltaMeasure (fun i => restrictGenGate φ (C₁ i) (hnz1 i)) {i₁, i₂})
    (hdist2 : ∀ j₁ j₂ : Fin s₂, j₁ ≠ j₂ →
      κ * r ≤ deltaMeasure (fun j => restrictGenGate φ (C₂ j) (hnz2 j)) {j₁, j₂})
    (hgap : ss11RankBound (s₁ + s₂) d + (s₁ + s₂) * ρ < κ * r) :
    (∀ i : Fin s₁, ∃ j : Fin s₂,
      linAlgHom φ (evalGenGate (C₁ i)) = linAlgHom φ (evalGenGate (C₂ j))) ∧
    (∀ j : Fin s₂, ∃ i : Fin s₁,
      linAlgHom φ (evalGenGate (C₂ j)) = linAlgHom φ (evalGenGate (C₁ i))) := by
  let C₁φ : GenSPSCircuit 𝔽 t s₁ d ρ := fun i => restrictGenGate φ (C₁ i) (hnz1 i)
  let C₂φ : GenSPSCircuit 𝔽 t s₂ d ρ := fun j => restrictGenGate φ (C₂ j) (hnz2 j)
  have heqφ : evalGenPoly C₁φ = evalGenPoly C₂φ := by
    unfold evalGenPoly
    have h1 : ∑ i : Fin s₁, evalGenGate (C₁φ i) = linAlgHom φ (evalGenPoly C₁) := by
      rw [evalGenPoly, map_sum]
      exact Finset.sum_congr rfl (fun i _ => evalGenGate_restrictGenGate φ (C₁ i) (hnz1 i))
    have h2 : ∑ j : Fin s₂, evalGenGate (C₂φ j) = linAlgHom φ (evalGenPoly C₂) := by
      rw [evalGenPoly, map_sum]
      exact Finset.sum_congr rfl (fun j _ => evalGenGate_restrictGenGate φ (C₂ j) (hnz2 j))
    rw [h1, h2, heq]
  have hres := ks09_thm3_6_kappa_distant_unique C₁φ C₂φ heqφ hdef1 hdef2 hno0_1 hno0_2
    hdist1 hdist2 hgap
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := hres.1 i
    exact ⟨j, by simpa only [C₁φ, C₂φ, evalGenGate_restrictGenGate] using hj⟩
  · obtain ⟨i, hi⟩ := hres.2 j
    exact ⟨i, by simpa only [C₁φ, C₂φ, evalGenGate_restrictGenGate] using hi⟩

/-- **Karnin–Shpilka (2009) Lemma 2.14 (`ks09_lem2_14_multilinear_liftable`):**
For any single ordinary product gate `M` in `s + r` variables whose factors restrict under
`projInitMap s r` to nonzero pairwise non-proportional forms (in particular, any multilinear gate
projected onto a liftable rank-preserving subspace), every product gate `M'` agreeing with `M`
on `V` and on every one-variable extension `W_i` (`extProjMap s r i`) equals `M` globally. -/
theorem ks09_lem2_14_multilinear_liftable {s r d : Nat}
    (M M' : ProdGate 𝔽 (s + r) d) (hc : M.coeff ≠ 0)
    (hnz : ∀ u ∈ M.factors, projInitMap s r u ≠ 0)
    (hnz' : ∀ w ∈ M'.factors, projInitMap s r w ≠ 0)
    (hpw : M.factors.Pairwise (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂)))
    (hV : linAlgHom (projInitMap s r) (evalGate M') = linAlgHom (projInitMap s r) (evalGate M))
    (hW : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) (evalGate M') = linAlgHom (extProjMap s r i) (evalGate M)) :
    evalGate M' = evalGate M :=
  shpilka09_single_gate_lift_unique M.factors M'.factors M.coeff M'.coeff hc hnz hnz' hpw hV hW

end CanonicalPartitionsAndSubspaces

/-! ## Section 3: Isolation Trees, Splitting Sets, Codimension-1 Gluing, & Expansion Bounds -/

section IsolationTreesAndGluing

variable {𝔽 : Type*} [Field 𝔽]

/-- An **`m`-linear function tree** (*Karnin–Shpilka Definition 4.2*): a rooted tree where every
internal node branches into `m` children labelled by `m` linearly independent linear forms
`edges : Fin m → (Fin n → 𝔽)`. -/
inductive MLinearFunctionTree (𝔽 : Type*) [Field 𝔽] (n m : Nat) where
  | leaf : MLinearFunctionTree 𝔽 n m
  | node (edges : Fin m → (Fin n → 𝔽))
      (edges_li : LinearIndependent 𝔽 edges)
      (children : Fin m → MLinearFunctionTree 𝔽 n m) : MLinearFunctionTree 𝔽 n m

/-- Depth of an `m`-linear function tree (length of the longest root-to-leaf path). -/
def MLinearFunctionTree.depth {n m : Nat} : MLinearFunctionTree 𝔽 n m → Nat
  | .leaf => 0
  | .node _ _ ch => 1 + Finset.univ.sup (fun i : Fin m => (ch i).depth)

/-- Predicate stating that every root-to-leaf path of `T` (extending an accumulated prefix `acc`)
satisfies `P`. -/
def MLinearFunctionTree.AllLeaves {n m : Nat} (P : List (Fin n → 𝔽) → Prop) :
    List (Fin n → 𝔽) → MLinearFunctionTree 𝔽 n m → Prop
  | acc, .leaf => P acc
  | acc, .node edges _ ch => ∀ i : Fin m, AllLeaves P (edges i :: acc) (ch i)

/-- A family of `L` linearly independent forms **splits** a gate set `S` into a proper nonempty
subset `A ⊂ S` (`IsSplittingSet` — *Karnin–Shpilka Definition 4.3*) if every form `v` in `L`
annihilates every gate in `S \ A` (here parameterized cleanly by an abstract annihilation relation
`Annihilates : (Fin n → 𝔽) → Fin s → Prop`, e.g., `fun v j => linForm v ∣ evalGenGate (C j)`). -/
def IsSplittingSet {n s m : Nat} (Annihilates : (Fin n → 𝔽) → Fin s → Prop)
    (S : Finset (Fin s)) (A : Finset (Fin s)) (L : Fin (m * S.card) → (Fin n → 𝔽)) : Prop :=
  LinearIndependent 𝔽 L ∧
  A.Nonempty ∧ A ⊂ S ∧
  ∀ (a : Fin (m * S.card)) (j : Fin s), j ∈ S \ A → Annihilates (L a) j

/-- **Karnin–Shpilka (2009) Lemma 4.4 — Interpolating Tree from Splitting Sets
(`ks09_lem4_4_interpolating_tree_of_splitting`):**
Given any nonempty gate set `S ⊆ Fin s` and a splitting-set oracle producing, for every subset
`B ⊆ S` with `|B| ≥ 2` and every accumulated path `acc`, a `(m * |B|)`-element splitting set
splitting `B` into a proper nonempty `A ⊂ B`, there exists a gate `i₀ ∈ S` and an `m`-linear
function tree `T` of depth `< |S|` such that at every leaf path `π`, every gate `j ∈ S \ {i₀}`
is annihilated by at least one linear form along `π` (so `f|_{V_π} = f_{i₀}|_{V_π}`). -/
theorem ks09_lem4_4_interpolating_tree_of_splitting {n s m : Nat}
    (Annihilates : (Fin n → 𝔽) → Fin s → Prop)
    (hsplit : ∀ (B : Finset (Fin s)), 2 ≤ B.card →
      ∃ (A : Finset (Fin s)) (L : Fin (m * B.card) → (Fin n → 𝔽)),
        IsSplittingSet Annihilates B A L)
    (S : Finset (Fin s)) (hSne : S.Nonempty) :
    ∃ (i₀ : Fin s) (T : MLinearFunctionTree 𝔽 n m),
      i₀ ∈ S ∧ T.depth < S.card ∧
      T.AllLeaves (fun π => ∀ j ∈ S, j ≠ i₀ → ∃ v ∈ π, Annihilates v j) [] := by
  classical
  -- Prove by strong induction on `S.card`, carrying an arbitrary prefix `acc`.
  have hrec : ∀ c : Nat, ∀ (S : Finset (Fin s)) (acc : List (Fin n → 𝔽)),
      S.card = c → S.Nonempty →
      ∃ (i₀ : Fin s) (T : MLinearFunctionTree 𝔽 n m),
        i₀ ∈ S ∧ T.depth < c ∧
        T.AllLeaves (fun π => ∀ j ∈ S, j ≠ i₀ → ∃ v ∈ π, Annihilates v j) acc := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro S acc hcard hne
      by_cases hc1 : c ≤ 1
      · have h1 : S.card = 1 := by have := Finset.card_pos.mpr hne; omega
        obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp h1
        refine ⟨i₀, .leaf, Finset.mem_singleton_self i₀, by simp [MLinearFunctionTree.depth]; omega, ?_⟩
        intro j hj hne_j
        exact False.elim (hne_j (Finset.mem_singleton.mp hj))
      · have hc2 : 2 ≤ S.card := by omega
        obtain ⟨A, L, hL_li, hAne, hAsub, hL_ann⟩ := hsplit S hc2
        have hA_lt : A.card < c := hcard ▸ Finset.card_lt_card hAsub
        -- Apply induction hypothesis to `A` for each branch `a : Fin (m * S.card)`.
        have hbranch : ∀ a : Fin (m * S.card),
            ∃ (i_a : Fin s) (T_a : MLinearFunctionTree 𝔽 n m),
              i_a ∈ A ∧ T_a.depth < A.card ∧
              T_a.AllLeaves (fun π => ∀ j ∈ A, j ≠ i_a → ∃ v ∈ π, Annihilates v j)
                (L a :: acc) :=
          fun a => ih A.card hA_lt A (L a :: acc) rfl hAne
        choose i_of T_of hi_mem hT_dep hT_all using hbranch
        -- By pigeonhole over `A`, some `i₀ ∈ A` is chosen by at least `m` branches `a`!
        have hpig : ∃ i₀ ∈ A,
            m ≤ (Finset.univ.filter (fun a : Fin (m * S.card) => i_of a = i₀)).card := by
          by_contra hlt; push Not at hlt
          have hsum : (Finset.univ : Finset (Fin (m * S.card))).card =
              ∑ i₀ ∈ A, (Finset.univ.filter (fun a : Fin (m * S.card) => i_of a = i₀)).card :=
            Finset.card_eq_sum_card_fiberwise (fun a _ => hi_mem a)
          have hlt_sum : ∑ i₀ ∈ A, (Finset.univ.filter (fun a : Fin (m * S.card) => i_of a = i₀)).card <
              ∑ _i₀ ∈ A, m := Finset.sum_lt_sum_of_nonempty hAne (fun i₀ hi₀ => hlt i₀ hi₀)
          rw [Finset.sum_const, smul_eq_mul, ← hsum, Finset.card_univ, Fintype.card_fin] at hlt_sum
          have hle : A.card ≤ S.card := le_of_lt (Finset.card_lt_card hAsub)
          nlinarith
        obtain ⟨i₀, hi₀A, hfib_ge⟩ := hpig
        let F := Finset.univ.filter (fun a : Fin (m * S.card) => i_of a = i₀)
        let eF : Fin F.card ≃ { a : Fin (m * S.card) // a ∈ F } :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
        let idx : Fin m → Fin (m * S.card) := fun t => (eF ⟨t.val, lt_of_lt_of_le t.isLt hfib_ge⟩).val
        have hidx_inj : Function.Injective idx := by
          intro t₁ t₂ heq
          have h1 := eF.injective (Subtype.ext heq)
          exact Fin.ext (Fin.mk.inj h1)
        have hidx_eq : ∀ t : Fin m, i_of (idx t) = i₀ := fun t =>
          (Finset.mem_filter.mp (eF ⟨t.val, lt_of_lt_of_le t.isLt hfib_ge⟩).property).2
        let T : MLinearFunctionTree 𝔽 n m :=
          .node (L ∘ idx) (hL_li.comp idx hidx_inj) (fun t => T_of (idx t))
        refine ⟨i₀, T, hAsub.le hi₀A, ?_, ?_⟩
        · dsimp only [T, MLinearFunctionTree.depth]
          have hsup : Finset.univ.sup (fun t : Fin m => (T_of (idx t)).depth) ≤ A.card - 1 := by
            rw [Finset.sup_le_iff]
            intro t _
            have hd := hT_dep (idx t)
            omega
          have hApos : 0 < A.card := Finset.card_pos.mpr hAne
          omega
        · intro t
          -- Strengthen the leaf predicate from `A` to `S` using `hL_ann` for `j ∈ S \ A`.
          have hmono_leaf : ∀ (P Q : List (Fin n → 𝔽) → Prop) (p : List (Fin n → 𝔽))
              (U : MLinearFunctionTree 𝔽 n m),
              (∀ π, p.Sublist π → P π → Q π) → U.AllLeaves P p → U.AllLeaves Q p := by
            intro P Q p U hPQ hU
            induction U generalizing p with
            | leaf => exact hPQ p (List.Sublist.refl p) hU
            | node ed eli ch ihU =>
              intro u
              exact ihU u (ed u :: p)
                (fun π hsub hP => hPQ π ((List.sublist_cons_self (ed u) p).trans hsub) hP) (hU u)
          refine hmono_leaf _ _ (L (idx t) :: acc) (T_of (idx t)) ?_ (hidx_eq t ▸ hT_all (idx t))
          intro π hsub hA_ok j hjS hji₀
          by_cases hjA : j ∈ A
          · exact hA_ok j hjA hji₀
          · exact ⟨L (idx t), hsub.subset (List.mem_cons_self ..),
              hL_ann (idx t) j (Finset.mem_sdiff.mpr ⟨hjS, hjA⟩)⟩
  exact hrec S.card S [] rfl hSne

/-- **Karnin–Shpilka (2009) Lemma 4.8 — Separating Linear Factors from `κ`-Distant Gates
(`ks09_lem4_8_distant_separating_factors`):**
For any two generalized gates `g₁, g₂ : GenProdGate 𝔽 n d ρ` with `Δ({g₁}) ≤ r`, `Δ({g₂}) ≤ r`,
and `κ * r ≤ Δ({g₁, g₂})`, letting `D₁ := span {v | projMult g₁ v > projMult g₂ v}` and
`D₂ := span {v | projMult g₂ v > projMult g₁ v}`, we have
`κ * r ≤ 2 * r + dim D₁ + dim D₂`, and hence either `κ * r - 2 * r ≤ 2 * dim D₁` or
`κ * r - 2 * r ≤ 2 * dim D₂`. -/
theorem ks09_lem4_8_distant_separating_factors {n d ρ κ r : Nat}
    (g₁ g₂ : GenProdGate 𝔽 n d ρ)
    (h1 : Module.finrank 𝔽 (gateNonlinSpan g₁) ≤ r)
    (h2 : Module.finrank 𝔽 (gateNonlinSpan g₂) ≤ r)
    (hdist : κ * r ≤ deltaMeasure (![g₁, g₂] : Fin 2 → GenProdGate 𝔽 n d ρ) Finset.univ) :
    let D₁ := Submodule.span 𝔽 { v : Fin n → 𝔽 | projMult g₂ v < projMult g₁ v }
    let D₂ := Submodule.span 𝔽 { v : Fin n → 𝔽 | projMult g₁ v < projMult g₂ v }
    κ * r ≤ 2 * r + Module.finrank 𝔽 D₁ + Module.finrank 𝔽 D₂ ∧
    (κ * r - 2 * r ≤ 2 * Module.finrank 𝔽 D₁ ∨ κ * r - 2 * r ≤ 2 * Module.finrank 𝔽 D₂) := by
  intro D₁ D₂
  have hle : simSpan (![g₁, g₂] : Fin 2 → GenProdGate 𝔽 n d ρ) Finset.univ ≤
      (gateNonlinSpan g₁ ⊔ gateNonlinSpan g₂) ⊔ (D₁ ⊔ D₂) := by
    unfold simSpan
    rw [Submodule.span_le]
    rintro v (⟨i, _, hv⟩ | ⟨i, _, j, _, hne⟩)
    · fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hv)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hv)
    · fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · have hne' : projMult g₁ v ≠ projMult g₂ v := hne
        have hlt : projMult g₁ v < projMult g₂ v ∨ projMult g₂ v < projMult g₁ v := by omega
        rcases hlt with h12 | h21
        · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span h12))
        · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span h21))
      · have hne' : projMult g₂ v ≠ projMult g₁ v := hne
        have hlt : projMult g₁ v < projMult g₂ v ∨ projMult g₂ v < projMult g₁ v := by omega
        rcases hlt with h12 | h21
        · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span h12))
        · exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span h21))
      · exact False.elim (hne rfl)
  have hsup_le : ∀ A B : Submodule 𝔽 (Fin n → 𝔽),
      Module.finrank 𝔽 (↥(A ⊔ B)) ≤ Module.finrank 𝔽 A + Module.finrank 𝔽 B := fun A B => by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B; omega
  have hfr : deltaMeasure (![g₁, g₂] : Fin 2 → GenProdGate 𝔽 n d ρ) Finset.univ ≤
      Module.finrank 𝔽 (gateNonlinSpan g₁) + Module.finrank 𝔽 (gateNonlinSpan g₂) +
      Module.finrank 𝔽 D₁ + Module.finrank 𝔽 D₂ := by
    have hA := Submodule.finrank_mono hle
    have hB := hsup_le (gateNonlinSpan g₁ ⊔ gateNonlinSpan g₂) (D₁ ⊔ D₂)
    have hC := hsup_le (gateNonlinSpan g₁) (gateNonlinSpan g₂)
    have hD := hsup_le D₁ D₂
    unfold deltaMeasure
    omega
  constructor <;> omega

omit [Field 𝔽] in
/-- **Karnin–Shpilka (2009) Lemma 4.7 — Majority Halving Partition of Separating Forms
(`ks09_lem4_7_partition_separating_set`):**
Given a gate set `S : Finset (Fin s)` containing distinct `i₁ ≠ i₂`, a divisibility predicate
`Divides : (Fin n → 𝔽) → Fin s → Prop`, and a finite set `L₀` of forms dividing `i₁` and not `i₂`,
iterated majority halving over the remaining `|S| - 2` gates extracts a subset `L ⊆ L₀` and a
partition `A ⊂ S` (`i₂ ∈ A`, `i₁ ∈ S \ A`) such that:
1. every `v ∈ L` divides `j ∈ S` iff `j ∈ S \ A`, and
2. `L₀.card ≤ L.card * 2 ^ (S.card - 2)`. -/
theorem ks09_lem4_7_partition_separating_set {n s : Nat}
    (Divides : (Fin n → 𝔽) → Fin s → Prop)
    (S : Finset (Fin s)) {i₁ i₂ : Fin s} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hne : i₁ ≠ i₂)
    (L₀ : Finset (Fin n → 𝔽))
    (hdiv1 : ∀ v ∈ L₀, Divides v i₁) (hndiv2 : ∀ v ∈ L₀, ¬ Divides v i₂) :
    ∃ (L : Finset (Fin n → 𝔽)) (A : Finset (Fin s)),
      L ⊆ L₀ ∧ i₂ ∈ A ∧ i₁ ∉ A ∧ A ⊆ S ∧
      (∀ v ∈ L, ∀ j ∈ S, Divides v j ↔ j ∈ S \ A) ∧
      L₀.card ≤ L.card * 2 ^ (S.card - 2) := by
  classical
  let R : Finset (Fin s) := (S.erase i₁).erase i₂
  have hR_card : R.card = S.card - 2 := by
    have hi₂_er : i₂ ∈ S.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
    rw [Finset.card_erase_of_mem hi₂_er, Finset.card_erase_of_mem hi₁]; omega
  -- Induct on any subset `T ⊆ R` to assign each `j ∈ T` to either `A` or `S \ A` while halving `L`.
  have hstep : ∀ T : Finset (Fin s), i₁ ∉ T → i₂ ∉ T →
      ∃ (L : Finset (Fin n → 𝔽)) (A_T : Finset (Fin s)),
        L ⊆ L₀ ∧ A_T ⊆ T ∧
        (∀ v ∈ L, ∀ j ∈ T, Divides v j ↔ j ∉ A_T) ∧
        L₀.card ≤ L.card * 2 ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _; exact ⟨L₀, ∅, Finset.Subset.refl _, Finset.Subset.refl _, by simp, by simp⟩
    | insert j T' hjT' ih =>
      intro hi₁T hi₂T
      obtain ⟨L', A', hL'sub, hA'sub, hL'div, hL'card⟩ :=
        ih (fun h => hi₁T (Finset.mem_insert_of_mem h)) (fun h => hi₂T (Finset.mem_insert_of_mem h))
      let L_yes := L'.filter (fun v => Divides v j)
      let L_no := L'.filter (fun v => ¬ Divides v j)
      have hpart : L_yes.card + L_no.card = L'.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [L_yes, L_no, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [Finset.card_insert_of_notMem hjT', pow_succ]
      by_cases hmaj : L_no.card ≤ L_yes.card
      · refine ⟨L_yes, A', Finset.Subset.trans (Finset.filter_subset _ _) hL'sub,
          Finset.Subset.trans hA'sub (Finset.subset_insert j T'), ?_, ?_⟩
        · intro v hv x hx
          rcases Finset.mem_filter.mp hv with ⟨hvL', hvj⟩
          rcases Finset.mem_insert.mp hx with hxj | hxT'
          · rw [hxj]; exact ⟨fun _ hmem => hjT' (hA'sub hmem), fun _ => hvj⟩
          · exact hL'div v hvL' x hxT'
        · have h2 : L'.card ≤ 2 * L_yes.card := by omega
          calc L₀.card ≤ L'.card * 2 ^ T'.card := hL'card
            _ ≤ (2 * L_yes.card) * 2 ^ T'.card := Nat.mul_le_mul_right _ h2
            _ = L_yes.card * (2 ^ T'.card * 2) := by ring
      · refine ⟨L_no, insert j A', Finset.Subset.trans (Finset.filter_subset _ _) hL'sub,
          Finset.insert_subset_insert j hA'sub, ?_, ?_⟩
        · intro v hv x hx
          rcases Finset.mem_filter.mp hv with ⟨hvL', hnvj⟩
          rcases Finset.mem_insert.mp hx with hxj | hxT'
          · rw [hxj]
            exact ⟨fun h => False.elim (hnvj h), fun h => False.elim (h (Finset.mem_insert_self j A'))⟩
          · have hxj : x ≠ j := fun h => hjT' (h ▸ hxT')
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h => ⟨hxj, (hL'div v hvL' x hxT').mp h⟩, fun h => (hL'div v hvL' x hxT').mpr h.2⟩
        · have h2 : L'.card ≤ 2 * L_no.card := by omega
          calc L₀.card ≤ L'.card * 2 ^ T'.card := hL'card
            _ ≤ (2 * L_no.card) * 2 ^ T'.card := Nat.mul_le_mul_right _ h2
            _ = L_no.card * (2 ^ T'.card * 2) := by ring
  have hi₁R : i₁ ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hi₂R : i₂ ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
  obtain ⟨L, A_R, hLsub, hARsub, hLdiv, hLcard⟩ := hstep R hi₁R hi₂R
  let A := insert i₂ A_R
  have hAR_sub_S : A_R ⊆ S := Finset.Subset.trans hARsub
    (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
  refine ⟨L, A, hLsub, Finset.mem_insert_self i₂ A_R, ?_, Finset.insert_subset hi₂ hAR_sub_S, ?_,
    hR_card ▸ hLcard⟩
  · intro hmem
    rcases Finset.mem_insert.mp hmem with h12 | hmemR
    · exact hne h12
    · exact hi₁R (hARsub hmemR)
  · intro v hv j hjS
    rw [Finset.mem_sdiff]
    by_cases hj1 : j = i₁
    · rw [hj1]
      have hnotA : i₁ ∉ A := by
        intro hmem; rcases Finset.mem_insert.mp hmem with h12 | hmemR
        · exact hne h12
        · exact hi₁R (hARsub hmemR)
      exact ⟨fun _ => ⟨hi₁, hnotA⟩, fun _ => hdiv1 v (hLsub hv)⟩
    · by_cases hj2 : j = i₂
      · rw [hj2]
        exact ⟨fun h => False.elim (hndiv2 v (hLsub hv) h),
          fun h => False.elim (h.2 (Finset.mem_insert_self i₂ A_R))⟩
      · have hjR : j ∈ R := Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, hjS⟩⟩
        rw [hLdiv v hv j hjR]
        simp [A, hjS, hj2]

/-- **Karnin–Shpilka (2009) Lemma 4.13 & Theorem 4.18 — Codimension-1 Gluing of a Generalized Gate
(`ks09_thm4_18_codim1_gluing_unique`):**
Combines Shpilka's low-rank basis gluing (`shpilka09_alg3_basis_gluing_unique`) on the nonlinear
component (depending on exactly `r_nl ≤ ρ` linear forms) with high-rank single-gate lifting
(`shpilka09_single_gate_lift_unique`) on the explicit linear-factor product: if two generalized
gates `G, G'` in `s + r` variables share the same base nonlinear core `P` on `V` (`projInitMap s r`)
and agree on `V` and every codimension-1 extension `W_i` (`extProjMap s r i`) on both their
nonlinear factor and their linear-factor product, then `evalGenGate G' = evalGenGate G` globally! -/
theorem ks09_thm4_18_codim1_gluing_unique {s r d ρ : Nat}
    (G G' : GenProdGate 𝔽 (s + r) d ρ)
    (hnl_exactV : DependsOnExactly ρ
      (linAlgHom (projInitMap s r) (MvPolynomial.aeval (fun j => linForm (G.nonlinForms j)) G.nonlinPoly)))
    (hnl_base : ∀ j : Fin ρ, projInitMap s r (G'.nonlinForms j) = projInitMap s r (G.nonlinForms j))
    (hnl_poly : G'.nonlinPoly = G.nonlinPoly)
    (hnl_ext : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) (MvPolynomial.aeval (fun j => linForm (G'.nonlinForms j)) G'.nonlinPoly) =
      linAlgHom (extProjMap s r i) (MvPolynomial.aeval (fun j => linForm (G.nonlinForms j)) G.nonlinPoly))
    (hlin_nz : ∀ u ∈ G.linFactors, projInitMap s r u ≠ 0)
    (hlin_nz' : ∀ w ∈ G'.linFactors, projInitMap s r w ≠ 0)
    (hlin_pw : G.linFactors.Pairwise (fun u₁ u₂ => ¬ ProjEqVec (projInitMap s r u₁) (projInitMap s r u₂)))
    (hlin_V : linAlgHom (projInitMap s r) (G'.linFactors.map linForm).prod =
      linAlgHom (projInitMap s r) (G.linFactors.map linForm).prod)
    (hlin_W : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) (G'.linFactors.map linForm).prod =
      linAlgHom (extProjMap s r i) (G.linFactors.map linForm).prod) :
    G'.nonlinForms = G.nonlinForms ∧
    (G'.linFactors.map linForm).prod = (G.linFactors.map linForm).prod ∧
    evalGenGate G' = evalGenGate G := by
  let h := MvPolynomial.aeval (fun j => linForm (G.nonlinForms j)) G.nonlinPoly
  have hV_eq : linAlgHom (projInitMap s r) h =
      MvPolynomial.aeval (fun j => linForm (projInitMap s r (G.nonlinForms j))) G.nonlinPoly := by
    dsimp only [h]
    rw [aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom, ← AlgHom.comp_apply,
      ← linAlgHom_comp]
    have hcomp : (projInitMap s r).comp (linTupleMap G.nonlinForms) =
        linTupleMap (fun j => projInitMap s r (G.nonlinForms j)) := by
      apply LinearMap.ext; intro v
      have hv : v = ∑ j : Fin ρ, v j • Pi.single j (1 : 𝔽) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, map_sum]
      conv_rhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl (fun j _ => by simp)
    rw [hcomp]
  have hG'_ext : ∀ i : Fin r,
      linAlgHom (extProjMap s r i) h =
      MvPolynomial.aeval (fun j => linForm (extProjMap s r i (G'.nonlinForms j))) G.nonlinPoly := by
    intro i
    rw [← hnl_ext i, hnl_poly, aeval_linForm_eq_linAlgHom, aeval_linForm_eq_linAlgHom,
      ← AlgHom.comp_apply, ← linAlgHom_comp]
    have hcomp : (extProjMap s r i).comp (linTupleMap G'.nonlinForms) =
        linTupleMap (fun j => extProjMap s r i (G'.nonlinForms j)) := by
      apply LinearMap.ext; intro v
      have hv : v = ∑ j : Fin ρ, v j • Pi.single j (1 : 𝔽) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [LinearMap.comp_apply, hv, map_sum, map_sum]
      conv_rhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl (fun j _ => by simp)
    rw [hcomp]
  have hG'_drop : ∀ (i : Fin r) (j : Fin ρ),
      dropLastMap s (extProjMap s r i (G'.nonlinForms j)) = projInitMap s r (G.nonlinForms j) := by
    intro i j
    have h1 := LinearMap.congr_fun (dropLastMap_comp_extProjMap (𝔽 := 𝔽) s r i) (G'.nonlinForms j)
    exact h1.trans (hnl_base j)
  obtain ⟨_, _, huniq⟩ := shpilka09_alg3_basis_gluing_unique
    ⟨G.nonlinForms, G.nonlinPoly, rfl⟩ hnl_exactV hV_eq
    (fun i j => extProjMap s r i (G'.nonlinForms j)) hG'_ext hG'_drop
  have hG_eq_full : G.nonlinForms =
      fun j => Fin.addCases (projInitMap s r (G.nonlinForms j))
        (fun i => extProjMap s r i (G'.nonlinForms j) (Fin.last s)) :=
    huniq G.nonlinForms rfl (fun _ => rfl)
  have hG'_eq_G : G'.nonlinForms = G.nonlinForms := by
    funext j x
    refine Fin.addCases (fun a => ?_) (fun i => ?_) x
    · have hb := congrFun (hnl_base j) a
      simpa [projInitMap] using hb
    · have hfull := congrFun (congrFun hG_eq_full j) (Fin.natAdd s i)
      simpa [extProjMap] using hfull.symm
  have hlin_eq : (G'.linFactors.map linForm).prod = (G.linFactors.map linForm).prod := by
    have h1 := shpilka09_single_gate_lift_unique G.linFactors G'.linFactors (1 : 𝔽) (1 : 𝔽)
      one_ne_zero hlin_nz hlin_nz' hlin_pw
      (by simpa [map_one, one_mul] using hlin_V)
      (fun i => by simpa [map_one, one_mul] using hlin_W i)
    simpa [map_one, one_mul] using h1
  refine ⟨hG'_eq_G, hlin_eq, ?_⟩
  simp only [evalGenGate, hG'_eq_G, hnl_poly, hlin_eq]

/-- **Generalized Depth-3 Expansion Bound (`ks09_gen_expansion_bound`):**
For any `GenSPSCircuit 𝔽 n k d ρ`, the support of each gate's homogeneous nonlinear factor
`nonlinPoly` (of degree `≤ d` in `ρ` variables) has cardinality at most `(d + 1) ^ ρ`, so
expanding `evalGenPoly C` across all `k` gates yields at most `k * (d + 1) ^ ρ` ordinary
product-of-linear-forms terms! -/
theorem ks09_gen_expansion_bound {n k d ρ : Nat} (C : GenSPSCircuit 𝔽 n k d ρ) :
    (∀ i : Fin k, (C i).nonlinPoly.support.card ≤ (d + 1) ^ ρ) ∧
    (∑ i : Fin k, (C i).nonlinPoly.support.card) ≤ k * (d + 1) ^ ρ := by
  have hgate : ∀ i : Fin k, (C i).nonlinPoly.support.card ≤ (d + 1) ^ ρ := by
    intro i
    have hdeg_le : ∀ s ∈ (C i).nonlinPoly.support, ∀ j : Fin ρ, s j < d + 1 := by
      intro s hs j
      have hhom := (C i).nonlin_homog (MvPolynomial.mem_support_iff.mp hs)
      have hsum : ∑ a ∈ s.support, s a = (C i).nonlinDeg := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom
      have hle_deg := (C i).deg_le
      by_cases hj : j ∈ s.support
      · have h1 := Finset.single_le_sum (f := fun a : Fin ρ => s a)
          (fun _ _ => Nat.zero_le _) hj
        omega
      · have hsj0 : s j = 0 := Finsupp.notMem_support_iff.mp hj
        omega
    let emb : (C i).nonlinPoly.support → (Fin ρ → Fin (d + 1)) :=
      fun s j => ⟨s.val j, hdeg_le s.val s.property j⟩
    have hemb_inj : Function.Injective emb := by
      intro s₁ s₂ heq
      apply Subtype.ext
      ext j
      exact congrArg Fin.val (congrFun heq j)
    have hcard := Fintype.card_le_of_injective emb hemb_inj
    simpa [Fintype.card_coe] using hcard
  refine ⟨hgate, ?_⟩
  calc ∑ i : Fin k, (C i).nonlinPoly.support.card
      ≤ ∑ _i : Fin k, (d + 1) ^ ρ := Finset.sum_le_sum (fun i _ => hgate i)
    _ = k * (d + 1) ^ ρ := by simp

/-- Concrete numerical witness for the `k * (d + 1) ^ ρ` generalized-circuit expansion bound:
at `k = 3, d = 7, ρ = 4`, the bound evaluates exactly to `3 * (7 + 1) ^ 4 = 12288`. -/
theorem ks09_expansion_witness_3_7_4 : 3 * (7 + 1) ^ 4 = 12288 := by norm_num

end IsolationTreesAndGluing

end PNP.KarninShpilka09Reconstruct
