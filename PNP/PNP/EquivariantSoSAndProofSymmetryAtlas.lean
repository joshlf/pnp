/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SpechtSymmetryAdaptedSoSCore
import PNP.GraphDensityNonSoSAndBRSTCore
import PNP.BerkholzGroheSymmetryPCAndMaschkeCore
import PNP.IPSSymmetricPolynomialReductionCore
import PNP.AtseriasManevaCFISheraliAdamsLowerBound
import PNP.ExpanderSoSLowerBounds
import PNP.SymmetryProofComplexityAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import Mathlib.Tactic.FinCases

/-!
# Unordered CFI `PC`/`SoS` Lower Bounds & Equivariant Proof-Symmetry Grand Atlas

This module completes the equivariant Sum-of-Squares, graph-density Flag-`SoS`, and algebraic
proof-symmetry synthesis across `PNP` in two sections:

1. **Unconditional `Ω(n)` `PC_F` (`(2 : F) ≠ 0`) & `SoS`/`Psatz` Lower Bounds on Unordered CFI
   (`Section 1`, `UnorderedCFIPCSosLB`):**
   - Proves `(M / 2, 900)` edge expansion for `explicitCubicExpander n` (`n ≥ 64`) together with
     `6 * n ≤ cubicNumV (explicitMGTGraph n)` (`explicitCubicExpander_isEdgeExpander`).
   - Constructs the exact `±1` Tseitin coset `R`-operator `tseitinZReduce F B hreg χ r C D`
     whenever `(2 : F) ≠ 0` and `4 * C * D ≤ r` (`r ≤ M / 2`, `2 * r < M`), proving both
     `tseitinZ_pc_degree_lb` (every `PCProof F` requires degree `> D`) and
     `tseitinZ_psatz_sq_nonneg` (`0 ≤ (tseitinZReduce ℚ ... (p ^ 2)).coeff 0` for `p.totalDegree ≤
     D / 2`).
   - Pulls both bounds back via `cfiToTseitinZHom` to **unordered** CFI (`graphIsoPolySys` and
     `cfiColoredIsoPolySys`) on `(cfiExpanderGraph0 n, cfiExpanderGraph1 n)`, proving unconditional
     `Ω(n)` `PC_F` (`(2 : F) ≠ 0`) degree lower bounds (`cfi_unordered_pc_linear_lb`) and rational
     Positivstellensatz/`SoS` degree lower bounds (`cfi_unordered_sos_psatz_linear_lb`) contrasting
     sharply with Section 2 of `PNP.BerkholzGroheSymmetryPCAndMaschkeCore` (`NS_{𝔽₂}` deg `≤ 2`).

2. **Equivariant `SoS` & Proof-Symmetry Atlas (`Section 2`, `EquivariantSoSAndProofSymmetryAtlas`):**
   - Bridges `PNP.SpechtSymmetryAdaptedSoSCore`, `PNP.GraphDensityNonSoSAndBRSTCore`,
     `PNP.BerkholzGroheSymmetryPCAndMaschkeCore`, and `Section 1` directly to
     `PNP.IPSSymmetricPolynomialReductionCore`, `PNP.AtseriasManevaCFISheraliAdamsLowerBound`,
     `PNP.ExpanderSoSLowerBounds`, `PNP.SymmetryProofComplexityAtlas`, `PNP.NaturalProofsBarrier`,
     and `PNP.GrandBarrierSynthesis`.
   - Exports `equivariant_sos_and_proof_symmetry_unconditional_core` with **zero Peano axioms**
     and `equivariant_sos_and_proof_symmetry_atlas [Entailment.Consistent Peano]` isolating
     Peano consistency strictly to Peano barrier statements.

## Prior-Art Attribution & Clean Partitioning

This development extends the symmetry formalizations of
`https://github.com/cslib-community/cslib-frontier` (`PseudoBoolean/Symmetry.lean`) with
representation-theoretic `SoS` stabilization, Flag-`SoS` `H²` gluing obstructions, algebraic
`PC`/`NS`/`SoS` CFI symmetry-breaking thresholds, and modular Maschke barriers, while remaining
cleanly partitioned from Resolution width saturation in `PNP.BerkholzResolutionWidthHardness`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EquivariantSoSAndProofSymmetryAtlas

open Classical
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.AlgebraicProofCore
open PNP.AtseriasManevaCFISheraliAdamsLowerBound
open PNP.BerkholzGroheSymmetryPCAndMaschkeCore

/-! ## Section 1: Edge Expansion, `±1` Tseitin Coset `R`-Operator, & Unordered CFI `PC`/`Psatz` LB -/

section UnorderedCFIPCSosLB

/-- Symmetric difference of two finite subsets `A, B ⊆ Fin N`. -/
noncomputable def xorFinset {N : Nat} (A B : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun x => decide (x ∈ A) ≠ decide (x ∈ B)

@[simp] private theorem mem_xorFinset_iff {N : Nat} (A B : Finset (Fin N)) (x : Fin N) :
    x ∈ xorFinset A B ↔ (decide (x ∈ A) ≠ decide (x ∈ B)) := by
  simp [xorFinset]

private theorem xorFinset_comm {N : Nat} (A B : Finset (Fin N)) : xorFinset A B = xorFinset B A := by
  ext x; simp only [mem_xorFinset_iff, ne_comm]

private theorem xorFinset_assoc {N : Nat} (A B C : Finset (Fin N)) :
    xorFinset (xorFinset A B) C = xorFinset A (xorFinset B C) := by
  ext x; simp only [mem_xorFinset_iff]
  cases decide (x ∈ A) <;> cases decide (x ∈ B) <;> cases decide (x ∈ C) <;> decide

@[simp] private theorem xorFinset_self {N : Nat} (A : Finset (Fin N)) : xorFinset A A = ∅ := by
  ext x; simp

@[simp] private theorem xorFinset_empty_left {N : Nat} (B : Finset (Fin N)) : xorFinset ∅ B = B := by
  ext x; simp

@[simp] private theorem xorFinset_empty_right {N : Nat} (A : Finset (Fin N)) : xorFinset A ∅ = A := by
  ext x; simp

private theorem xorFinset_eq_empty_iff {N : Nat} (A B : Finset (Fin N)) :
    xorFinset A B = ∅ ↔ A = B := by
  constructor
  · intro h; ext x
    have hx := Finset.ext_iff.mp h x
    simp only [mem_xorFinset_iff, Finset.notMem_empty, iff_false, not_not, decide_eq_decide] at hx
    exact hx
  · rintro rfl; exact xorFinset_self A

private theorem xorFinset_eq_iff {N : Nat} (A B C : Finset (Fin N)) :
    xorFinset A B = C ↔ A = xorFinset B C := by
  constructor
  · rintro rfl
    rw [xorFinset_comm A B, ← xorFinset_assoc, xorFinset_self, xorFinset_empty_left]
  · rintro rfl
    rw [xorFinset_comm, ← xorFinset_assoc, xorFinset_self, xorFinset_empty_left]

private theorem xorFinset_card_le {N : Nat} (A B : Finset (Fin N)) :
    (xorFinset A B).card ≤ A.card + B.card := by
  have hsub : xorFinset A B ⊆ A ∪ B := fun x hx => by
    rw [mem_xorFinset_iff] at hx
    rw [Finset.mem_union]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)

private theorem xorFinset_card_mod2 {N : Nat} (A B : Finset (Fin N)) :
    (xorFinset A B).card % 2 = (A.card + B.card) % 2 := by
  have hdisj : Disjoint (xorFinset A B) (A ∩ B) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    rw [mem_xorFinset_iff] at hx1; rw [Finset.mem_inter] at hx2
    simp [hx2.1, hx2.2] at hx1
  have hunion : xorFinset A B ∪ (A ∩ B) = A ∪ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, mem_xorFinset_iff]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
  have h1 : (xorFinset A B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2 := Finset.card_union_add_card_inter A B
  have hsum : (xorFinset A B).card + 2 * (A ∩ B).card = A.card + B.card := by omega
  omega

/-- Edge cut `edgeCut B U` of vertex subset `U ⊆ Fin M` in base graph `B`. -/
def edgeCut {M : Nat} (B : SimpleGraphSpec M) (U : Finset (Fin M)) :
    Finset (Fin (baseNumE B)) :=
  Finset.univ.filter fun e =>
    decide ((edgeEndpoints B e).1 ∈ U) ≠ decide ((edgeEndpoints B e).2 ∈ U)

@[simp] private theorem mem_edgeCut_iff {M : Nat} (B : SimpleGraphSpec M) (U : Finset (Fin M))
    (e : Fin (baseNumE B)) :
    e ∈ edgeCut B U ↔ decide ((edgeEndpoints B e).1 ∈ U) ≠ decide ((edgeEndpoints B e).2 ∈ U) := by
  simp [edgeCut]

private theorem edgeCut_compl {M : Nat} (B : SimpleGraphSpec M) (U : Finset (Fin M)) :
    edgeCut B (Finset.univ \ U) = edgeCut B U := by
  ext e; simp only [mem_edgeCut_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases h1 : (edgeEndpoints B e).1 ∈ U <;>
    by_cases h2 : (edgeEndpoints B e).2 ∈ U <;> simp [h1, h2]

private theorem edgeCut_xorFinset {M : Nat} (B : SimpleGraphSpec M) (U₁ U₂ : Finset (Fin M)) :
    edgeCut B (xorFinset U₁ U₂) = xorFinset (edgeCut B U₁) (edgeCut B U₂) := by
  ext e; simp only [mem_edgeCut_iff, mem_xorFinset_iff]
  cases decide ((edgeEndpoints B e).1 ∈ U₁) <;> cases decide ((edgeEndpoints B e).2 ∈ U₁) <;>
    cases decide ((edgeEndpoints B e).1 ∈ U₂) <;> cases decide ((edgeEndpoints B e).2 ∈ U₂) <;>
    decide

@[simp] private theorem edgeCut_empty {M : Nat} (B : SimpleGraphSpec M) : edgeCut B ∅ = ∅ := by
  ext e; simp

@[simp] private theorem edgeCut_univ {M : Nat} (B : SimpleGraphSpec M) : edgeCut B Finset.univ = ∅ := by
  ext e; simp

private theorem mem_edgeCut_singleton_iff {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (v : Fin M) (e : Fin (baseNumE B)) :
    e ∈ edgeCut B {v} ↔ ∃ t : Fin 3, incEdge3 B hreg v t = e := by
  rw [mem_edgeCut_iff]
  have hep := (edgeEndpoints_valid B e).1
  have hne : (edgeEndpoints B e).1 ≠ (edgeEndpoints B e).2 := fun h => by rw [h] at hep; omega
  have heqv : (decide ((edgeEndpoints B e).1 ∈ ({v} : Finset (Fin M))) ≠
      decide ((edgeEndpoints B e).2 ∈ ({v} : Finset (Fin M)))) ↔
      ((edgeEndpoints B e).1 = v ∨ (edgeEndpoints B e).2 = v) := by
    simp only [Finset.mem_singleton]
    by_cases h1 : (edgeEndpoints B e).1 = v <;> by_cases h2 : (edgeEndpoints B e).2 = v
    · exact False.elim (hne (h1.trans h2.symm))
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [heqv, ← incEdgeIdx_isSome_iff B hreg v e]
  constructor
  · intro his
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp his
    exact ⟨t, incEdge3_of_incEdgeIdx B hreg ht⟩
  · rintro ⟨t, rfl⟩
    rw [incEdgeIdx_incEdge3]; rfl

/-- `(r, C)` edge-expansion predicate on a base graph `B : SimpleGraphSpec M`. -/
def IsGraphEdgeExpander {M : Nat} (B : SimpleGraphSpec M) (r C : Nat) : Prop :=
  ∀ U : Finset (Fin M), U.card ≤ r → U.card ≤ C * (edgeCut B U).card

private theorem edgeCut_empty_iff {M C : Nat} {B : SimpleGraphSpec M}
    (hexp : IsGraphEdgeExpander B (M / 2) C) (U : Finset (Fin M)) :
    edgeCut B U = ∅ → U = ∅ ∨ U = Finset.univ := by
  intro he
  by_cases hle : U.card ≤ M / 2
  · have h0 := hexp U hle
    rw [he, Finset.card_empty, mul_zero] at h0
    exact Or.inl (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
  · let Uc := Finset.univ \ U
    have hUc_le : Uc.card ≤ M / 2 := by
      have hcard := Finset.card_sdiff_add_card_inter Finset.univ U
      have h1 : (Finset.univ ∩ U : Finset (Fin M)) = U := Finset.univ_inter U
      rw [h1, Finset.card_univ, Fintype.card_fin] at hcard
      dsimp only [Uc]; omega
    have h0 := hexp Uc hUc_le
    rw [edgeCut_compl, he, Finset.card_empty, mul_zero] at h0
    have hUc0 : Uc = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    right; ext x
    have hx := Finset.ext_iff.mp hUc0 x
    simp only [Uc, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_not] at hx
    exact ⟨fun _ => Finset.mem_univ x, fun _ => hx⟩

/-- Minimum vertex-count lower bound for `cubicGraph (explicitMGTGraph n)`: `6 * n ≤ M`. -/
theorem explicitCubicExpander_numV_ge (n : Nat) (hn : 4 ≤ n) :
    6 * n ≤ cubicNumV (explicitMGTGraph n) := by
  have hgen : ∀ us : List (Fin n),
      6 * us.length ≤ (us.flatMap fun u => (List.finRange ((nbrs (explicitMGTGraph n) u).length + 4)).map
        fun i => (⟨u, i⟩ : CubicVert (explicitMGTGraph n))).length := fun us => by
    induction us with
    | nil => simp
    | cons u rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          List.length_cons]
        have hmin := explicitMGTGraph_min_deg_ge_2 n hn u
        omega
  have h := hgen (List.finRange n)
  simpa only [cubicNumV, allCubicVerts, List.length_finRange] using h

private theorem explicitCubicExpander_half_cut (n : Nat) (hn : 64 ≤ n)
    (A : Finset (Fin (cubicNumV (explicitMGTGraph n))))
    (hfull : (Finset.univ.filter fun u : Fin n =>
      ∀ i : Fin ((nbrs (explicitMGTGraph n) u).length + 4),
        cubicEncode (explicitMGTGraph n) ⟨u, i⟩ ∈ A).card ≤ n / 2) :
    A.card ≤ 831 * (edgeCut (explicitCubicExpander n) A).card := by
  let G := explicitMGTGraph n
  let B := explicitCubicExpander n
  have hdeg : HasMaxDeg G 22 := explicitMGTGraph_deg_le_22 n hn
  have hmin : ∀ u : Fin n, 2 ≤ (nbrs G u).length := explicitMGTGraph_min_deg_ge_2 n (by omega)
  let Full : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
    ∀ i : Fin ((nbrs G u).length + 4), cubicEncode G ⟨u, i⟩ ∈ A
  let Part : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
    (∃ i, cubicEncode G ⟨u, i⟩ ∈ A) ∧ (∃ j, cubicEncode G ⟨u, j⟩ ∉ A)
  let Esame : Finset (Fin (baseNumE B)) := (edgeCut B A).filter fun e =>
    decide (cubicBase G (edgeEndpoints B e).1 = cubicBase G (edgeEndpoints B e).2)
  let Ecross : Finset (Fin (baseNumE B)) := (edgeCut B A).filter fun e =>
    decide (cubicBase G (edgeEndpoints B e).1 ≠ cubicBase G (edgeEndpoints B e).2)
  have hcut_sum : Esame.card + Ecross.card = (edgeCut B A).card := by
    have heq : Ecross = (edgeCut B A).filter fun e =>
        !decide (cubicBase G (edgeEndpoints B e).1 = cubicBase G (edgeEndpoints B e).2) := by
      ext e; simp [Ecross, decide_eq_false_iff_not]
    rw [heq]
    have hdisj : Disjoint Esame ((edgeCut B A).filter fun e =>
        !decide (cubicBase G (edgeEndpoints B e).1 = cubicBase G (edgeEndpoints B e).2)) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        simp only [Esame, Finset.mem_filter, Bool.not_eq_true'] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hunion : Esame ∪ ((edgeCut B A).filter fun e =>
        !decide (cubicBase G (edgeEndpoints B e).1 = cubicBase G (edgeEndpoints B e).2)) =
        edgeCut B A := by
      ext e; simp only [Esame, Finset.mem_union, Finset.mem_filter]
      by_cases h : cubicBase G (edgeEndpoints B e).1 = cubicBase G (edgeEndpoints B e).2 <;>
        simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hpart_le : Part.card ≤ Esame.card := by
    have hcut_u : ∀ u ∈ Part, ∃ e ∈ Esame,
        cubicBase G (edgeEndpoints B e).1 = u ∧ cubicBase G (edgeEndpoints B e).2 = u := by
      intro u hu
      obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := (Finset.mem_filter.mp hu).2
      let L := (nbrs G u).length + 4
      have hex_step : ∃ k : Nat, ∃ hk : k + 1 < L,
          (decide (cubicEncode G ⟨u, ⟨k, by omega⟩⟩ ∈ A) ≠
            decide (cubicEncode G ⟨u, ⟨k + 1, hk⟩⟩ ∈ A)) := by
        by_contra hno
        push Not at hno
        have hall : ∀ k : Nat, ∀ hk : k < L,
            (decide (cubicEncode G ⟨u, ⟨k, hk⟩⟩ ∈ A) =
              decide (cubicEncode G ⟨u, ⟨0, by omega⟩⟩ ∈ A)) := fun k => by
          induction k with
          | zero => intro _; rfl
          | succ m ih =>
              intro hk
              exact (hno m hk).symm.trans (ih (by omega))
        have h1 := hall i₀.val i₀.isLt
        have h2 := hall j₀.val j₀.isLt
        simp only [Fin.eta] at h1 h2
        have hc := h1.trans h2.symm
        simp [hi₀, hj₀] at hc
      obtain ⟨k, hk, hdiff⟩ := hex_step
      let p₀ := cubicEncode G ⟨u, ⟨k, by omega⟩⟩
      let p₁ := cubicEncode G ⟨u, ⟨k + 1, hk⟩⟩
      have hadj : B.adj p₀ p₁ = true := by
        dsimp only [B, explicitCubicExpander, cubicGraph, p₀, p₁]
        rw [cubicDecode_cubicEncode, cubicDecode_cubicEncode]
        dsimp only [cubicAdjRaw]
        simp only [↓reduceDIte, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Nat.mod_eq_of_lt hk)))))
      let e := edgeOfAdj B hadj
      have hep := edgeEndpoints_edgeOfAdj B hadj
      have hb0 : cubicBase G p₀ = u := cubicBase_cubicEncode G _
      have hb1 : cubicBase G p₁ = u := cubicBase_cubicEncode G _
      have he_cut : e ∈ edgeCut B A := by
        rw [mem_edgeCut_iff, hep]
        dsimp only [p₀, p₁] at hdiff ⊢
        by_cases hlt : p₀.val < p₁.val
        · simpa [hlt, p₀, p₁] using hdiff
        · simpa [hlt, p₀, p₁] using hdiff.symm
      have hsame : cubicBase G (edgeEndpoints B e).1 = u ∧
          cubicBase G (edgeEndpoints B e).2 = u := by
        rw [hep]; by_cases hlt : p₀.val < p₁.val <;> simp [hlt, hb0, hb1]
      exact ⟨e, Finset.mem_filter.mpr ⟨he_cut, decide_eq_true (hsame.1.trans hsame.2.symm)⟩, hsame⟩
    refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ Part then Classical.choose (hcut_u u h)
        else ⟨0, by
          have : 0 < baseNumE B := by
            have h1 := explicitCubicExpander_numV_ge n (by omega)
            have h2 := two_mul_baseNumE_eq B (cubicGraph_three_regular hmin)
            omega
          exact this⟩) ?_ ?_
    · intro u hu
      have hu' : u ∈ Part := Finset.mem_coe.mp hu
      simp only [hu', ↓reduceDIte]
      exact (Classical.choose_spec (hcut_u u hu')).1
    · intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ Part := Finset.mem_coe.mp hu₁
      have hu₂' : u₂ ∈ Part := Finset.mem_coe.mp hu₂
      simp only [hu₁', hu₂', ↓reduceDIte] at heq
      have h1 := (Classical.choose_spec (hcut_u u₁ hu₁')).2.1
      have h2 := (Classical.choose_spec (hcut_u u₂ hu₂')).2.1
      rw [← h1, ← h2, heq]
  have hA_le : A.card ≤ 26 * Full.card + 25 * Part.card := by
    have hfiber : ∀ u : Fin n,
        (A.filter fun w => cubicBase G w = u).card ≤ (nbrs G u).length + 4 := fun u => by
      have hinj : (A.filter fun w => cubicBase G w = u).card ≤
          (Finset.univ : Finset (Fin ((nbrs G u).length + 4))).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : cubicBase G w = u then
            ⟨(cubicDecode G w).2.val, by
              dsimp only [cubicBase] at h; rw [← h]; exact (cubicDecode G w).2.isLt⟩
            else ⟨0, by omega⟩) ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro w₁ hw₁ w₂ hw₂ heq
          have hb1 : cubicBase G w₁ = u := (Finset.mem_filter.mp hw₁).2
          have hb2 : cubicBase G w₂ = u := (Finset.mem_filter.mp hw₂).2
          simp only [hb1, hb2, ↓reduceDIte, Fin.mk.injEq] at heq
          have hd : cubicDecode G w₁ = cubicDecode G w₂ := by
            cases hw1d : cubicDecode G w₁ with | mk u1 i1 =>
            cases hw2d : cubicDecode G w₂ with | mk u2 i2 =>
            dsimp only [cubicBase] at hb1 hb2
            rw [hw1d] at hb1; rw [hw2d] at hb2
            rw [hw1d, hw2d] at heq; dsimp only at heq
            subst hb1; subst hb2
            congr 1; exact Fin.ext heq
          have := congrArg (cubicEncode G) hd
          simpa only [cubicEncode_cubicDecode] using this
      simpa [Finset.card_univ, Fintype.card_fin] using hinj
    have hfiber_part : ∀ u ∈ Part, (A.filter fun w => cubicBase G w = u).card ≤ 25 := fun u hu => by
      obtain ⟨_, ⟨j, hj⟩⟩ := (Finset.mem_filter.mp hu).2
      have hinj : (A.filter fun w => cubicBase G w = u).card ≤
          ((Finset.univ : Finset (Fin ((nbrs G u).length + 4))).erase j).card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : cubicBase G w = u then
            ⟨(cubicDecode G w).2.val, by
              dsimp only [cubicBase] at h; rw [← h]; exact (cubicDecode G w).2.isLt⟩
            else j)
          ?_ ?_
        · intro w hw
          have hbw : cubicBase G w = u := (Finset.mem_filter.mp hw).2
          simp only [hbw, ↓reduceDIte]
          refine Finset.mem_erase.mpr ⟨fun heqj => ?_, Finset.mem_univ _⟩
          have hd : cubicDecode G w = ⟨u, j⟩ := by
            have heqv : (cubicDecode G w).2.val = j.val := congrArg Fin.val heqj
            cases hdw : cubicDecode G w with | mk u1 i1 =>
            dsimp only [cubicBase] at hbw; rw [hdw] at hbw heqv
            subst hbw
            have hij : i1 = j := Fin.ext heqv
            subst hij; rfl
          have hw_eq : w = cubicEncode G ⟨u, j⟩ := by rw [← hd, cubicEncode_cubicDecode]
          exact hj (hw_eq ▸ (Finset.mem_filter.mp hw).1)
        · intro w₁ hw₁ w₂ hw₂ heq
          have hb1 : cubicBase G w₁ = u := (Finset.mem_filter.mp hw₁).2
          have hb2 : cubicBase G w₂ = u := (Finset.mem_filter.mp hw₂).2
          simp only [hb1, hb2, ↓reduceDIte, Fin.mk.injEq] at heq
          have hd : cubicDecode G w₁ = cubicDecode G w₂ := by
            cases hw1d : cubicDecode G w₁ with | mk u1 i1 =>
            cases hw2d : cubicDecode G w₂ with | mk u2 i2 =>
            dsimp only [cubicBase] at hb1 hb2
            rw [hw1d] at hb1; rw [hw2d] at hb2
            rw [hw1d, hw2d] at heq; dsimp only at heq
            subst hb1; subst hb2
            congr 1; exact Fin.ext heq
          have := congrArg (cubicEncode G) hd
          simpa only [cubicEncode_cubicDecode] using this
      have her := Finset.card_erase_of_mem (Finset.mem_univ j)
      have hdu := hdeg u
      simp only [Finset.card_univ, Fintype.card_fin] at hinj her
      omega
    have hsub : A ⊆ (Full ∪ Part).biUnion fun u => A.filter fun w => cubicBase G w = u := by
      intro w hw
      refine Finset.mem_biUnion.mpr ⟨cubicBase G w, ?_, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      rw [Finset.mem_union]
      by_cases hfull_w : cubicBase G w ∈ Full
      · exact Or.inl hfull_w
      · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
        · refine ⟨(cubicDecode G w).2, ?_⟩
          have hw_eq : cubicEncode G ⟨cubicBase G w, (cubicDecode G w).2⟩ = w :=
            cubicEncode_cubicDecode G w
          simpa only [hw_eq] using hw
        · simp only [Full, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hfull_w
          exact hfull_w
    have hle_bi := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hdisj_fp : Disjoint Full Part := Finset.disjoint_left.mpr fun u h1 h2 => by
      have hf := (Finset.mem_filter.mp h1).2
      obtain ⟨_, ⟨j, hj⟩⟩ := (Finset.mem_filter.mp h2).2
      exact hj (hf j)
    rw [Finset.sum_union hdisj_fp] at hle_bi
    have hsf : (∑ u ∈ Full, (A.filter fun w => cubicBase G w = u).card) ≤ 26 * Full.card := by
      calc (∑ u ∈ Full, (A.filter fun w => cubicBase G w = u).card)
          ≤ ∑ _u ∈ Full, 26 := Finset.sum_le_sum fun u _ =>
            (hfiber u).trans (by have := hdeg u; omega)
        _ = 26 * Full.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsp : (∑ u ∈ Part, (A.filter fun w => cubicBase G w = u).card) ≤ 25 * Part.card := by
      calc (∑ u ∈ Part, (A.filter fun w => cubicBase G w = u).card)
          ≤ ∑ _u ∈ Part, 25 := Finset.sum_le_sum fun u hu => hfiber_part u hu
        _ = 25 * Part.card := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    exact le_trans hle_bi (Nat.add_le_add hsf hsp)
  have hext_le : (extNbrs G Full.toList).length ≤ Part.card + Ecross.card := by
    let extF := (extNbrs G Full.toList).toFinset
    have hlen_eq : (extNbrs G Full.toList).length = extF.card := by
      have hnd : (extNbrs G Full.toList).Nodup := (List.nodup_finRange n).filter _
      exact (List.toFinset_card_of_nodup hnd).symm
    let extPart := extF.filter fun v => v ∈ Part
    let extCross := extF.filter fun v => v ∉ Part
    have hext_split : extF.card = extPart.card + extCross.card := by
      have hdisj : Disjoint extPart extCross := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : extPart ∪ extCross = extF := by
        ext v; simp only [extPart, extCross, Finset.mem_union, Finset.mem_filter]
        by_cases hp : v ∈ Part <;> simp [hp]
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    have hp1 : extPart.card ≤ Part.card :=
      Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2
    have he_of_extCross : ∀ v ∈ extCross, ∃ e ∈ Ecross,
        (if cubicBase G (edgeEndpoints B e).1 ∈ Full then cubicBase G (edgeEndpoints B e).2
          else cubicBase G (edgeEndpoints B e).1) = v := fun v hv => by
      have hv_ext := (mem_extNbrs_iff G Full.toList v).mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
      have hv_nfull : v ∉ Full := fun hm => hv_ext.1 (Finset.mem_toList.mpr hm)
      have hv_npart : v ∉ Part := (Finset.mem_filter.mp hv).2
      obtain ⟨u, hu_mem, hadj_uv⟩ := hv_ext.2
      have hu_full : u ∈ Full := Finset.mem_toList.mp hu_mem
      have huv_ne : u ≠ v := fun he => by rw [he, G.irrefl v] at hadj_uv; cases hadj_uv
      have hv_in : v ∈ nbrs G u := (mem_nbrs_iff G u v).mpr hadj_uv
      have hu_in : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr ((G.symm u v).symm ▸ hadj_uv)
      let p_u : Fin (cubicNumV G) := cubicEncode G
        ⟨u, ⟨(nbrs G u).idxOf v, Nat.lt_trans (List.idxOf_lt_length_of_mem hv_in) (by omega)⟩⟩
      let q_v : Fin (cubicNumV G) := cubicEncode G
        ⟨v, ⟨(nbrs G v).idxOf u, Nat.lt_trans (List.idxOf_lt_length_of_mem hu_in) (by omega)⟩⟩
      have hadjB : B.adj p_u q_v = true := by
        dsimp only [B, explicitCubicExpander, cubicGraph, p_u, q_v]
        rw [cubicDecode_cubicEncode, cubicDecode_cubicEncode]
        dsimp only [cubicAdjRaw]
        have hlt_u := List.idxOf_lt_length_of_mem hv_in
        have hlt_v := List.idxOf_lt_length_of_mem hu_in
        have hu_get : (nbrs (explicitMGTGraph n) u).get
            ⟨(nbrs (explicitMGTGraph n) u).idxOf v, hlt_u⟩ = v := by
          simpa only [List.get_eq_getElem] using List.getElem_idxOf hlt_u
        have hv_get : (nbrs (explicitMGTGraph n) v).get
            ⟨(nbrs (explicitMGTGraph n) v).idxOf u, hlt_v⟩ = u := by
          simpa only [List.get_eq_getElem] using List.getElem_idxOf hlt_v
        have hadj_g : (explicitMGTGraph n).adj u v = true := hadj_uv
        simp only [G, huv_ne, ↓reduceDIte, hadj_g, hlt_u, hlt_v, hu_get, hv_get,
          decide_true, Bool.and_self]
      have hpu_in : p_u ∈ A := (Finset.mem_filter.mp hu_full).2 _
      have hqv_nin : q_v ∉ A := fun hqin => by
        by_cases hall : ∀ j, cubicEncode G ⟨v, j⟩ ∈ A
        · exact hv_nfull (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall⟩)
        · push Not at hall
          exact hv_npart (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨_, hqin⟩, hall⟩)
      let e := edgeOfAdj B hadjB
      have hep := edgeEndpoints_edgeOfAdj B hadjB
      have hbu : cubicBase G p_u = u := cubicBase_cubicEncode G _
      have hbv : cubicBase G q_v = v := cubicBase_cubicEncode G _
      have he_cut : e ∈ edgeCut B A := by
        rw [mem_edgeCut_iff, hep]
        by_cases hlt : p_u.val < q_v.val
        · simp [hlt, hpu_in, hqv_nin]
        · simp [hlt, hpu_in, hqv_nin]
      have hcross : cubicBase G (edgeEndpoints B e).1 ≠ cubicBase G (edgeEndpoints B e).2 := by
        rw [hep]; by_cases hlt : p_u.val < q_v.val <;> simp [hlt, hbu, hbv, huv_ne, huv_ne.symm]
      have hnonfull : (if cubicBase G (edgeEndpoints B e).1 ∈ Full
          then cubicBase G (edgeEndpoints B e).2
          else cubicBase G (edgeEndpoints B e).1) = v := by
        rw [hep]; by_cases hlt : p_u.val < q_v.val <;> simp [hlt, hbu, hbv, hu_full, hv_nfull]
      exact ⟨e, Finset.mem_filter.mpr ⟨he_cut, decide_eq_true hcross⟩, hnonfull⟩
    have hp2 : extCross.card ≤ Ecross.card := by
      refine Finset.card_le_card_of_injOn (fun v => if h : v ∈ extCross then
          Classical.choose (he_of_extCross v h) else ⟨0, by
            have h1 := explicitCubicExpander_numV_ge n (by omega)
            have h2 := two_mul_baseNumE_eq B (cubicGraph_three_regular hmin)
            omega⟩) ?_ ?_
      · intro v hv
        have hv' : v ∈ extCross := Finset.mem_coe.mp hv
        simp only [hv', ↓reduceDIte]
        exact (Classical.choose_spec (he_of_extCross v hv')).1
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁' : v₁ ∈ extCross := Finset.mem_coe.mp hv₁
        have hv₂' : v₂ ∈ extCross := Finset.mem_coe.mp hv₂
        simp only [hv₁', hv₂', ↓reduceDIte] at heq
        have h1 := (Classical.choose_spec (he_of_extCross v₁ hv₁')).2
        have h2 := (Classical.choose_spec (he_of_extCross v₂ hv₂')).2
        rw [← h1, ← h2, heq]
    omega
  have hFull_le : Full.card ≤ 31 * (edgeCut B A).card := by
    by_cases h0 : Full.card = 0
    · omega
    · have hexp_G := explicitMGTGraph_vertexExpander n hn Full.toList
        (Finset.nodup_toList Full) (by rw [Finset.length_toList]; omega)
        (by rw [Finset.length_toList]; exact hfull)
      rw [Finset.length_toList] at hexp_G
      have : (extNbrs G Full.toList).length ≤ (edgeCut B A).card := by omega
      exact le_trans hexp_G (Nat.mul_le_mul_left 31 this)
  have hPart_le' : Part.card ≤ (edgeCut B A).card := by omega
  calc A.card ≤ 26 * Full.card + 25 * Part.card := hA_le
    _ ≤ 26 * (31 * (edgeCut B A).card) + 25 * (edgeCut B A).card := by omega
    _ = 831 * (edgeCut B A).card := by ring

/-- **Unconditional `(M / 2, 900)` Edge Expansion of `explicitCubicExpander n` (`n ≥ 64`):**
bridges `explicitMGTGraph_vertexExpander` (`31`) and `cubicGraph` (`≤ 26` vertices per gadget). -/
theorem explicitCubicExpander_isEdgeExpander (n : Nat) (hn : 64 ≤ n) :
    IsGraphEdgeExpander (explicitCubicExpander n) (cubicNumV (explicitMGTGraph n) / 2) 900 := by
  intro U hU
  let G := explicitMGTGraph n
  let FullU : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
    ∀ i : Fin ((nbrs G u).length + 4), cubicEncode G ⟨u, i⟩ ∈ U
  by_cases hle : FullU.card ≤ n / 2
  · exact le_trans (explicitCubicExpander_half_cut n hn U hle)
      (Nat.mul_le_mul_right _ (by decide))
  · let Uc := Finset.univ \ U
    let FullUc : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
      ∀ i : Fin ((nbrs G u).length + 4), cubicEncode G ⟨u, i⟩ ∈ Uc
    have hdisj : Disjoint FullU FullUc := Finset.disjoint_left.mpr fun u h1 h2 => by
      have hmin := explicitMGTGraph_min_deg_ge_2 n (by omega) u
      have hm1 := (Finset.mem_filter.mp h1).2 ⟨0, by omega⟩
      have hm2 := (Finset.mem_filter.mp h2).2 ⟨0, by omega⟩
      exact (Finset.mem_sdiff.mp hm2).2 hm1
    have hsum : FullU.card + FullUc.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (FullU ∪ FullUc)
    have hFullUc : FullUc.card ≤ n / 2 := by omega
    have hcut_c := explicitCubicExpander_half_cut n hn Uc hFullUc
    rw [edgeCut_compl] at hcut_c
    have hcard_c : U.card ≤ Uc.card := by
      have huc := Finset.card_sdiff_add_card_inter Finset.univ U
      have h1 : (Finset.univ ∩ U : Finset (Fin (cubicNumV G))) = U := Finset.univ_inter U
      rw [h1, Finset.card_univ, Fintype.card_fin] at huc
      dsimp only [Uc]; omega
    exact le_trans hcard_c (le_trans hcut_c (Nat.mul_le_mul_right _ (by decide)))

/-- Odd-exponent support `oddMonoSupp μ := { e | μ e % 2 = 1 }`, invariant modulo `{Y_e^2 - 1}`. -/
noncomputable def oddMonoSupp {E : Nat} (μ : Fin E →₀ Nat) : Finset (Fin E) :=
  μ.support.filter fun e => decide (μ e % 2 = 1)

@[simp] private theorem mem_oddMonoSupp_iff {E : Nat} (μ : Fin E →₀ Nat) (e : Fin E) :
    e ∈ oddMonoSupp μ ↔ μ e % 2 = 1 := by
  simp only [oddMonoSupp, Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private theorem oddMonoSupp_zero {E : Nat} : oddMonoSupp (0 : Fin E →₀ Nat) = ∅ := by
  ext e; simp

private theorem oddMonoSupp_single {E : Nat} (e : Fin E) :
    oddMonoSupp (Finsupp.single e 1) = {e} := by
  ext x; simp only [mem_oddMonoSupp_iff, Finsupp.single_apply, Finset.mem_singleton]
  by_cases hx : e = x <;> simp [hx, eq_comm]

private theorem oddMonoSupp_add {E : Nat} (μ ν : Fin E →₀ Nat) :
    oddMonoSupp (μ + ν) = xorFinset (oddMonoSupp μ) (oddMonoSupp ν) := by
  ext e; simp only [mem_oddMonoSupp_iff, mem_xorFinset_iff, Finsupp.add_apply]
  rcases Nat.mod_two_eq_zero_or_one (μ e) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (ν e) with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

private theorem oddMonoSupp_card_le_sum {E : Nat} (μ : Fin E →₀ Nat) :
    (oddMonoSupp μ).card ≤ μ.sum fun _ k => k := by
  have hsub : oddMonoSupp μ ⊆ μ.support := Finset.filter_subset _ _
  have h1 : (oddMonoSupp μ).card ≤ ∑ e ∈ μ.support, μ e := by
    calc (oddMonoSupp μ).card = ∑ _e ∈ oddMonoSupp μ, 1 := by simp
      _ ≤ ∑ e ∈ oddMonoSupp μ, μ e := Finset.sum_le_sum fun e he => by
          have := (mem_oddMonoSupp_iff μ e).mp he; omega
      _ ≤ ∑ e ∈ μ.support, μ e := Finset.sum_le_sum_of_subset hsub
  exact h1

/-- Canonical multilinear projection modulo `{Y_e ^ 2 - 1}` over `{±1}` Tseitin variables. -/
noncomputable def mlTseitinVec (F : Type) [CommRing F] {E : Nat} :
    MvPolynomial (Fin E) F →ₗ[F] (Finset (Fin E) → F) where
  toFun p S := ∑ μ ∈ p.support, if oddMonoSupp μ = S then p.coeff μ else 0
  map_add' p q := by
    funext S; dsimp only [Pi.add_apply]
    let T := p.support ∪ q.support
    have hsum_sub : ∀ (r : MvPolynomial (Fin E) F) (hr : r.support ⊆ T),
        (∑ μ ∈ r.support, if oddMonoSupp μ = S then r.coeff μ else 0) =
        ∑ μ ∈ T, if oddMonoSupp μ = S then r.coeff μ else 0 := fun r hr =>
      Finset.sum_subset hr fun μ _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm]; simp
    rw [hsum_sub (p + q) MvPolynomial.support_add, hsum_sub p Finset.subset_union_left,
      hsum_sub q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; split_ifs <;> ring
  map_smul' a p := by
    funext S; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsupp : (a • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsupp
      fun μ _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]; split_ifs <;> ring

private theorem mlTseitinVec_monomial (F : Type) [CommRing F] {E : Nat} (μ : Fin E →₀ Nat) (c : F)
    (S : Finset (Fin E)) :
    mlTseitinVec F (MvPolynomial.monomial μ c) S = if oddMonoSupp μ = S then c else 0 := by
  dsimp only [mlTseitinVec, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h => False.elim (hc h)),
      Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

@[simp] private theorem mlTseitinVec_one (F : Type) [CommRing F] {E : Nat} (S : Finset (Fin E)) :
    mlTseitinVec F 1 S = if S = ∅ then 1 else 0 := by
  rw [show (1 : MvPolynomial (Fin E) F) = MvPolynomial.monomial 0 1 from rfl,
    mlTseitinVec_monomial, oddMonoSupp_zero]
  by_cases h : S = ∅ <;> simp [h, ne_comm]

private theorem mlTseitinVec_mul (F : Type) [CommRing F] {E : Nat}
    (p q : MvPolynomial (Fin E) F) (S : Finset (Fin E)) :
    mlTseitinVec F (p * q) S =
      ∑ S₁ : Finset (Fin E), ∑ S₂ : Finset (Fin E),
        if xorFinset S₁ S₂ = S then mlTseitinVec F p S₁ * mlTseitinVec F q S₂ else 0 := by
  revert q S
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
      intro q
      induction q using MvPolynomial.induction_on' with
      | monomial ν d =>
          intro S
          rw [MvPolynomial.monomial_mul_monomial, mlTseitinVec_monomial, oddMonoSupp_add]
          simp only [mlTseitinVec_monomial]
          have h1 : ∀ S₁ : Finset (Fin E),
              (∑ S₂ : Finset (Fin E), if xorFinset S₁ S₂ = S then
                (if oddMonoSupp μ = S₁ then c else 0) *
                  (if oddMonoSupp ν = S₂ then d else 0) else 0) =
              if oddMonoSupp μ = S₁ then
                if xorFinset S₁ (oddMonoSupp ν) = S then c * d else 0 else 0 := fun S₁ => by
            by_cases hS1 : oddMonoSupp μ = S₁
            · subst hS1; simp only [↓reduceIte]
              have hr : (∑ S₂ : Finset (Fin E), if xorFinset (oddMonoSupp μ) S₂ = S then
                  c * (if oddMonoSupp ν = S₂ then d else 0) else 0) =
                  ∑ S₂ : Finset (Fin E), if S₂ = oddMonoSupp ν then
                    (if xorFinset (oddMonoSupp μ) S₂ = S then c * d else 0) else 0 := by
                refine Finset.sum_congr rfl fun S₂ _ => by
                  by_cases h2 : oddMonoSupp ν = S₂
                  · subst h2; simp
                  · simp [h2, ne_comm.mp h2]
              rw [hr, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
            · simp [hS1]
          simp_rw [h1]
          have hr2 : (∑ S₁ : Finset (Fin E), if oddMonoSupp μ = S₁ then
              if xorFinset S₁ (oddMonoSupp ν) = S then c * d else 0 else 0) =
              ∑ S₁ : Finset (Fin E), if S₁ = oddMonoSupp μ then
                (if xorFinset S₁ (oddMonoSupp ν) = S then c * d else 0) else 0 := by
            refine Finset.sum_congr rfl fun S₁ _ => by
              by_cases h1' : oddMonoSupp μ = S₁
              · subst h1'; simp
              · simp [h1', ne_comm.mp h1']
          rw [hr2, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
      | add q₁ q₂ ih1 ih2 =>
          intro S; simp only [mul_add, map_add, Pi.add_apply, ih1, ih2]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S₂ _ => by split_ifs <;> ring
  | add p₁ p₂ ih1 ih2 =>
      intro q S; simp only [add_mul, map_add, Pi.add_apply, ih1, ih2]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S₂ _ => by split_ifs <;> ring

private theorem mlTseitinVec_X_mul (F : Type) [CommRing F] {E : Nat} (e : Fin E)
    (p : MvPolynomial (Fin E) F) (S : Finset (Fin E)) :
    mlTseitinVec F (MvPolynomial.X e * p) S = mlTseitinVec F p (xorFinset S {e}) := by
  rw [mlTseitinVec_mul]
  have hX : ∀ S₁ : Finset (Fin E),
      mlTseitinVec F (MvPolynomial.X e : MvPolynomial (Fin E) F) S₁ = if S₁ = {e} then 1 else 0 := by
    intro S₁
    rw [show (MvPolynomial.X e : MvPolynomial (Fin E) F) =
        MvPolynomial.monomial (Finsupp.single e 1) 1 from by
      rw [← pow_one (MvPolynomial.X e), MvPolynomial.X_pow_eq_monomial]]
    rw [mlTseitinVec_monomial, oddMonoSupp_single]
    by_cases h : S₁ = {e} <;> simp [h, ne_comm]
  simp_rw [hX]
  have h1 : (∑ S₁ : Finset (Fin E), ∑ S₂ : Finset (Fin E),
      if xorFinset S₁ S₂ = S then (if S₁ = {e} then (1 : F) else 0) * mlTseitinVec F p S₂ else 0) =
      ∑ S₂ : Finset (Fin E), if xorFinset {e} S₂ = S then mlTseitinVec F p S₂ else 0 := by
    have hsum1 : ∀ S₁ : Finset (Fin E), (∑ S₂ : Finset (Fin E),
        if xorFinset S₁ S₂ = S then (if S₁ = {e} then (1 : F) else 0) * mlTseitinVec F p S₂ else 0) =
        if S₁ = {e} then ∑ S₂ : Finset (Fin E),
          if xorFinset {e} S₂ = S then mlTseitinVec F p S₂ else 0 else 0 := fun S₁ => by
      by_cases h : S₁ = {e}
      · subst h; simp
      · simp [h]
    simp_rw [hsum1, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
  rw [h1]
  have h2 : (∑ S₂ : Finset (Fin E), if xorFinset {e} S₂ = S then mlTseitinVec F p S₂ else 0) =
      ∑ S₂ : Finset (Fin E), if S₂ = xorFinset S {e} then mlTseitinVec F p S₂ else 0 := by
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    have heq : (xorFinset {e} S₂ = S) ↔ (S₂ = xorFinset S {e}) := by
      rw [xorFinset_comm {e} S₂, xorFinset_eq_iff, xorFinset_comm {e} S, eq_comm]
    simp only [heq]
  rw [h2, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]

private theorem mlTseitinVec_mul_bool (F : Type) [CommRing F] {E : Nat}
    (q : MvPolynomial (Fin E) F) (e : Fin E) :
    mlTseitinVec F (q * (MvPolynomial.X e ^ 2 - 1)) = 0 := by
  funext S
  have h0 : ∀ S' : Finset (Fin E), mlTseitinVec F (MvPolynomial.X e ^ 2 - 1 : MvPolynomial (Fin E) F) S' = 0 := by
    intro S'
    rw [map_sub, Pi.sub_apply, MvPolynomial.X_pow_eq_monomial, mlTseitinVec_monomial, mlTseitinVec_one]
    have hs : oddMonoSupp (Finsupp.single e 2) = ∅ := by
      ext x; by_cases hx : e = x <;> simp [mem_oddMonoSupp_iff, Finsupp.single_apply, hx]
    rw [hs]; by_cases h : S' = ∅ <;> simp [h, ne_comm]
  rw [mlTseitinVec_mul]
  simp [h0]

private theorem mlTseitinVec_supp_deg {F : Type} [CommRing F] {E : Nat}
    {p : MvPolynomial (Fin E) F} {S : Finset (Fin E)}
    (hne : mlTseitinVec F p S ≠ 0) : S.card ≤ p.totalDegree := by
  dsimp only [mlTseitinVec, LinearMap.coe_mk, AddHom.coe_mk] at hne
  by_contra hlt
  apply hne
  refine Finset.sum_eq_zero fun μ hμ => ?_
  by_cases he : oddMonoSupp μ = S
  · subst he
    have h1 := oddMonoSupp_card_le_sum μ
    have h2 : (μ.sum fun _ k => k) ≤ p.totalDegree := MvPolynomial.le_totalDegree hμ
    omega
  · simp [he]

/-- Lift a multilinear `{±1}` vector back to `MvPolynomial (Fin E) F`. -/
noncomputable def mlTseitinLift (F : Type) [CommRing F] {E : Nat} (v : Finset (Fin E) → F) :
    MvPolynomial (Fin E) F :=
  ∑ T : Finset (Fin E), v T • (∏ e ∈ T, MvPolynomial.X e)

private theorem prod_X_eq_monomial (F : Type) [CommRing F] {E : Nat} (T : Finset (Fin E)) :
    (∏ e ∈ T, (MvPolynomial.X e : MvPolynomial (Fin E) F)) =
      MvPolynomial.monomial (∑ e ∈ T, Finsupp.single e 1) 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        show (MvPolynomial.X a : MvPolynomial (Fin E) F) =
          MvPolynomial.monomial (Finsupp.single a 1) 1 from by
          rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial],
        MvPolynomial.monomial_mul_monomial, one_mul]

/-- Multilinear coefficient extraction is exact left inverse to `mlTseitinLift`. -/
@[simp] theorem mlTseitinVec_mlTseitinLift (F : Type) [CommRing F] {E : Nat}
    (v : Finset (Fin E) → F) :
    mlTseitinVec F (mlTseitinLift F v) = v := by
  funext S
  dsimp only [mlTseitinLift]
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ T : Finset (Fin E),
      mlTseitinVec F (v T • ∏ e ∈ T, (MvPolynomial.X e : MvPolynomial (Fin E) F)) S =
      if T = S then v T else 0 := fun T => by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, prod_X_eq_monomial, mlTseitinVec_monomial]
    have hsupp : oddMonoSupp (∑ e ∈ T, Finsupp.single e 1) = T := by
      ext x
      rw [mem_oddMonoSupp_iff]
      have hsum : (∑ e ∈ T, Finsupp.single e 1) x = if x ∈ T then 1 else 0 := by
        rw [Finset.sum_apply']
        by_cases hx : x ∈ T
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hx), Finset.sum_eq_single x]
          · simp
          · intro b _ hbx; simp [Finsupp.single_apply, ne_comm.mp hbx]
          · intro hnx; exact absurd hx hnx
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hx h)]
          exact Finset.sum_eq_zero fun b hb => by
            have hne : b ≠ x := fun he => hx (he ▸ hb)
            simp [Finsupp.single_apply, hne]
      rw [hsum]; by_cases hx : x ∈ T <;> simp [hx]
    rw [hsupp]; split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]

private theorem totalDegree_sum_le_unordered {F ι : Type} [CommRing F] {N : Nat}
    (s : Finset ι) (f : ι → MvPolynomial (Fin N) F) (B : Nat)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact hf a (Finset.mem_insert_self a t)
      · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private theorem totalDegree_mlTseitinLift_le (F : Type) [CommRing F] {E : Nat}
    (v : Finset (Fin E) → F) (D : Nat) (hv : ∀ T : Finset (Fin E), v T ≠ 0 → T.card ≤ D) :
    (mlTseitinLift F v).totalDegree ≤ D := by
  dsimp only [mlTseitinLift]
  refine totalDegree_sum_le_unordered _ _ D fun T _ => ?_
  by_cases h0 : v T = 0
  · simp [h0]
  · rw [MvPolynomial.smul_eq_C_mul]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, prod_X_eq_monomial]
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ (1 : F)) ?_
    have hsum : ∀ U : Finset (Fin E), (∑ e ∈ U, Finsupp.single e 1).sum (fun _ => id) = U.card := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, ih]; dsimp only [id]; omega
    rw [hsum T]; exact hv T h0

@[simp] private theorem mlTseitinLift_coeff_zero (F : Type) [CommRing F] {E : Nat}
    (v : Finset (Fin E) → F) :
    (mlTseitinLift F v).coeff 0 = v ∅ := by
  dsimp only [mlTseitinLift]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ T : Finset (Fin E),
      (v T • ∏ e ∈ T, (MvPolynomial.X e : MvPolynomial (Fin E) F)).coeff 0 =
      if T = ∅ then v ∅ else 0 := fun T => by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
      prod_X_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hT : T = ∅
    · subst hT; simp
    · have hne : (∑ e ∈ T, Finsupp.single e 1) ≠ 0 := fun hz => by
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        have := congrArg (fun f : Fin E →₀ Nat => f a) hz
        simp only [Finset.sum_apply', Finsupp.zero_apply] at this
        have hpos : 0 < ∑ e ∈ T, (Finsupp.single e 1) a :=
          Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨a, ha, by rw [Finsupp.single_eq_same]; exact Nat.one_pos⟩
        omega
      simp [hT, hne]
  simp_rw [hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]

/-- Sign `(-1)^{|U ∩ χ|}` of a vertex set `U` relative to Tseitin charge `χ : Fin M → Bool`. -/
def cosetSign (F : Type) [CommRing F] {M : Nat} (χ : Fin M → Bool) (U : Finset (Fin M)) : F :=
  if (U.filter fun v => χ v = true).card % 2 = 0 then 1 else -1

private theorem cosetSign_xorFinset (F : Type) [CommRing F] {M : Nat} (χ : Fin M → Bool)
    (U₁ U₂ : Finset (Fin M)) :
    cosetSign F χ (xorFinset U₁ U₂) = cosetSign F χ U₁ * cosetSign F χ U₂ := by
  have hfilt : (xorFinset U₁ U₂).filter (fun v => χ v = true) =
      xorFinset (U₁.filter fun v => χ v = true) (U₂.filter fun v => χ v = true) := by
    ext v; simp only [Finset.mem_filter, mem_xorFinset_iff]
    by_cases hv : χ v = true <;> simp [hv]
  have hmod := xorFinset_card_mod2
    (U₁.filter fun v => χ v = true) (U₂.filter fun v => χ v = true)
  rw [← hfilt] at hmod
  dsimp only [cosetSign]
  have ha := Nat.mod_lt ((U₁.filter fun v => χ v = true).card) (by decide : 0 < 2)
  have hb := Nat.mod_lt ((U₂.filter fun v => χ v = true).card) (by decide : 0 < 2)
  have hc := Nat.mod_lt (((xorFinset U₁ U₂).filter fun v => χ v = true).card) (by decide : 0 < 2)
  have heqv : ((xorFinset U₁ U₂).filter fun v => χ v = true).card % 2 =
      ((U₁.filter fun v => χ v = true).card % 2 +
        (U₂.filter fun v => χ v = true).card % 2) % 2 := by omega
  rw [heqv]
  rcases Nat.mod_two_eq_zero_or_one ((U₁.filter fun v => χ v = true).card) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one ((U₂.filter fun v => χ v = true).card) with h2 | h2 <;>
    simp [h1, h2]

@[simp] private theorem cosetSign_empty (F : Type) [CommRing F] {M : Nat} (χ : Fin M → Bool) :
    cosetSign F χ ∅ = 1 := by
  simp [cosetSign]

@[simp] private theorem cosetSign_singleton (F : Type) [CommRing F] {M : Nat} (χ : Fin M → Bool)
    (v : Fin M) :
    cosetSign F χ {v} = if χ v then -1 else 1 := by
  dsimp only [cosetSign]
  cases h : χ v <;> simp [Finset.filter_singleton, h]

/-- Tseitin vertex-parity polynomial `∏_{t : Fin 3} Y_{inc(v, t)} - sgn(χ v)` over `{±1}`. -/
noncomputable def tseitinVertexAx (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (χ : Fin M → Bool) (v : Fin M) :
    MvPolynomial (Fin (baseNumE B)) F :=
  (∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t)) -
    MvPolynomial.C (if χ v then -1 else 1)

/-- Full `{±1}` Tseitin polynomial system `[Y_e^2 - 1] ++ [tseitinVertexAx v]`. -/
noncomputable def tseitinZPolySys (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (χ : Fin M → Bool) :
    List (MvPolynomial (Fin (baseNumE B)) F) :=
  ((List.finRange (baseNumE B)).map fun e => MvPolynomial.X e ^ 2 - 1) ++
    ((List.finRange M).map fun v => tseitinVertexAx F B hreg χ v)

/-- Bounded-weight edge-cut equivalence on edge subsets of size `≤ D`. -/
def CutEquiv {M : Nat} (B : SimpleGraphSpec M) (r D : Nat)
    (S₁ S₂ : Finset (Fin (baseNumE B))) : Prop :=
  S₁.card ≤ D ∧ S₂.card ≤ D ∧
    ∃ U : Finset (Fin M), U.card ≤ r ∧ xorFinset S₁ S₂ = edgeCut B U

private theorem cutEquiv_refl {M : Nat} (B : SimpleGraphSpec M) (r D : Nat)
    {S : Finset (Fin (baseNumE B))} (hS : S.card ≤ D) : CutEquiv B r D S S :=
  ⟨hS, hS, ∅, Nat.zero_le _, by simp⟩

private theorem cutEquiv_symm {M : Nat} {B : SimpleGraphSpec M} {r D : Nat}
    {S₁ S₂ : Finset (Fin (baseNumE B))} (h : CutEquiv B r D S₁ S₂) : CutEquiv B r D S₂ S₁ :=
  ⟨h.2.1, h.1, let ⟨U, hU, hcut⟩ := h.2.2; ⟨U, hU, by rwa [xorFinset_comm]⟩⟩

private theorem cutEquiv_trans {M C : Nat} {B : SimpleGraphSpec M}
    (hexp : IsGraphEdgeExpander B (M / 2) C) {r D : Nat}
    (hr : r ≤ M / 2) (hcd : 4 * C * D ≤ r)
    {S₁ S₂ S₃ : Finset (Fin (baseNumE B))}
    (h12 : CutEquiv B r D S₁ S₂) (h23 : CutEquiv B r D S₂ S₃) :
    CutEquiv B r D S₁ S₃ := by
  obtain ⟨hS1, hS2, U₁₂, hU12, hc12⟩ := h12
  obtain ⟨_, hS3, U₂₃, hU23, hc23⟩ := h23
  have hb12 : U₁₂.card ≤ C * (edgeCut B U₁₂).card := hexp U₁₂ (le_trans hU12 hr)
  have hb23 : U₂₃.card ≤ C * (edgeCut B U₂₃).card := hexp U₂₃ (le_trans hU23 hr)
  have he12 : (edgeCut B U₁₂).card ≤ 2 * D := by
    rw [← hc12]; exact (xorFinset_card_le S₁ S₂).trans (by omega)
  have he23 : (edgeCut B U₂₃).card ≤ 2 * D := by
    rw [← hc23]; exact (xorFinset_card_le S₂ S₃).trans (by omega)
  have hm12 : C * (edgeCut B U₁₂).card ≤ C * (2 * D) := Nat.mul_le_mul_left C he12
  have hm23 : C * (edgeCut B U₂₃).card ≤ C * (2 * D) := Nat.mul_le_mul_left C he23
  have h12_2 : U₁₂.card ≤ 2 * C * D := by
    calc U₁₂.card ≤ C * (edgeCut B U₁₂).card := hb12
      _ ≤ C * (2 * D) := hm12
      _ = 2 * C * D := by ring
  have h23_2 : U₂₃.card ≤ 2 * C * D := by
    calc U₂₃.card ≤ C * (edgeCut B U₂₃).card := hb23
      _ ≤ C * (2 * D) := hm23
      _ = 2 * C * D := by ring
  have hU_le : (xorFinset U₁₂ U₂₃).card ≤ r := by
    calc (xorFinset U₁₂ U₂₃).card ≤ U₁₂.card + U₂₃.card := xorFinset_card_le U₁₂ U₂₃
      _ ≤ 2 * C * D + 2 * C * D := Nat.add_le_add h12_2 h23_2
      _ = 4 * C * D := by ring
      _ ≤ r := hcd
  refine ⟨hS1, hS3, xorFinset U₁₂ U₂₃, hU_le, ?_⟩
  rw [edgeCut_xorFinset, ← hc12, ← hc23]
  ext e; simp only [mem_xorFinset_iff]
  cases decide (e ∈ S₁) <;> cases decide (e ∈ S₂) <;> cases decide (e ∈ S₃) <;> decide

/-- Bounded cut witness sets are unique below `r` on `(M / 2, C)` edge expanders. -/
theorem cutEquiv_unique_U {M C : Nat} {B : SimpleGraphSpec M}
    (hexp : IsGraphEdgeExpander B (M / 2) C) {r : Nat} (hr2 : 2 * r < M)
    {U₁ U₂ : Finset (Fin M)} (h1 : U₁.card ≤ r) (h2 : U₂.card ≤ r)
    (heq : edgeCut B U₁ = edgeCut B U₂) : U₁ = U₂ := by
  have he0 : edgeCut B (xorFinset U₁ U₂) = ∅ := by
    rw [edgeCut_xorFinset, heq, xorFinset_self]
  rcases edgeCut_empty_iff hexp (xorFinset U₁ U₂) he0 with hmt | huniv
  · exact (xorFinset_eq_empty_iff U₁ U₂).mp hmt
  · have hlt : (xorFinset U₁ U₂).card ≤ U₁.card + U₂.card := xorFinset_card_le U₁ U₂
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega

/-- Injective cardinality-first score used to pick canonical minimum-weight coset reps. -/
noncomputable def cutScore {E : Nat} (T : Finset (Fin E)) : Nat :=
  T.card * Fintype.card (Finset (Fin E)) + (Fintype.equivFin (Finset (Fin E)) T).val

private theorem cutScore_inj {E : Nat} {T₁ T₂ : Finset (Fin E)} (h : cutScore T₁ = cutScore T₂) :
    T₁ = T₂ := by
  have hb : (Fintype.equivFin (Finset (Fin E)) T₁).val < Fintype.card (Finset (Fin E)) :=
    (Fintype.equivFin (Finset (Fin E)) T₁).isLt
  have hb2 : (Fintype.equivFin (Finset (Fin E)) T₂).val < Fintype.card (Finset (Fin E)) :=
    (Fintype.equivFin (Finset (Fin E)) T₂).isLt
  have h1 := congrArg (· / Fintype.card (Finset (Fin E))) h
  have h2 := congrArg (· % Fintype.card (Finset (Fin E))) h
  dsimp only [cutScore] at h1 h2
  have hm : Fintype.card (Finset (Fin E)) ≠ 0 := by omega
  have heqv : (Fintype.equivFin (Finset (Fin E)) T₁).val =
      (Fintype.equivFin (Finset (Fin E)) T₂).val := by
    rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hb2] at h2
  exact (Fintype.equivFin (Finset (Fin E))).injective (Fin.ext heqv)

private theorem card_le_of_cutScore_le {E : Nat} {T₁ T₂ : Finset (Fin E)}
    (h : cutScore T₁ ≤ cutScore T₂) : T₁.card ≤ T₂.card := by
  dsimp only [cutScore] at h
  have hb1 := (Fintype.equivFin (Finset (Fin E)) T₁).isLt
  have hb2 := (Fintype.equivFin (Finset (Fin E)) T₂).isLt
  by_contra hgt
  push Not at hgt
  have hmul : (T₂.card + 1) * Fintype.card (Finset (Fin E)) ≤
      T₁.card * Fintype.card (Finset (Fin E)) :=
    Nat.mul_le_mul_right _ hgt
  have : T₂.card * Fintype.card (Finset (Fin E)) + Fintype.card (Finset (Fin E)) =
      (T₂.card + 1) * Fintype.card (Finset (Fin E)) := by ring
  omega

/-- Canonical minimum-cardinality coset representative of `S` (for `S.card ≤ D`). -/
noncomputable def cosetRep {M : Nat} (B : SimpleGraphSpec M) (r D : Nat)
    (S : Finset (Fin (baseNumE B))) : Finset (Fin (baseNumE B)) :=
  if hS : S.card ≤ D then
    let cls := Finset.univ.filter fun T => CutEquiv B r D S T
    have hne : cls.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cutEquiv_refl B r D hS⟩⟩
    Classical.choose (Finset.exists_min_image cls cutScore hne)
  else S

private theorem cosetRep_spec {M : Nat} {B : SimpleGraphSpec M} (r : Nat) {D : Nat}
    {S : Finset (Fin (baseNumE B))} (hS : S.card ≤ D) :
    CutEquiv B r D S (cosetRep B r D S) ∧
    (∀ T, CutEquiv B r D S T → cutScore (cosetRep B r D S) ≤ cutScore T) ∧
    (cosetRep B r D S).card ≤ S.card := by
  dsimp only [cosetRep]
  simp only [hS, ↓reduceDIte]
  let cls := Finset.univ.filter fun T => CutEquiv B r D S T
  have hne : cls.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cutEquiv_refl B r D hS⟩⟩
  have hsp := Classical.choose_spec (Finset.exists_min_image cls cutScore hne)
  have hcut : CutEquiv B r D S (Classical.choose (Finset.exists_min_image cls cutScore hne)) :=
    (Finset.mem_filter.mp hsp.1).2
  have hmin : ∀ T, CutEquiv B r D S T →
      cutScore (Classical.choose (Finset.exists_min_image cls cutScore hne)) ≤ cutScore T :=
    fun T hT => hsp.2 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  exact ⟨hcut, hmin, card_le_of_cutScore_le (hmin S (cutEquiv_refl B r D hS))⟩

private theorem cosetRep_eq_of_cutEquiv {M C : Nat} {B : SimpleGraphSpec M}
    (hexp : IsGraphEdgeExpander B (M / 2) C) {r D : Nat}
    (hr : r ≤ M / 2) (hcd : 4 * C * D ≤ r)
    {S₁ S₂ : Finset (Fin (baseNumE B))} (h12 : CutEquiv B r D S₁ S₂) :
    cosetRep B r D S₁ = cosetRep B r D S₂ := by
  have hs1 := cosetRep_spec r h12.1
  have hs2 := cosetRep_spec r h12.2.1
  have h1r2 : CutEquiv B r D S₁ (cosetRep B r D S₂) := cutEquiv_trans hexp hr hcd h12 hs2.1
  have h2r1 : CutEquiv B r D S₂ (cosetRep B r D S₁) :=
    cutEquiv_trans hexp hr hcd (cutEquiv_symm h12) hs1.1
  exact cutScore_inj (le_antisymm (hs1.2.1 _ h1r2) (hs2.2.1 _ h2r1))

/-- Unique small vertex set `U` (`U.card ≤ r`) realizing `S ∆ cosetRep S = edgeCut B U`. -/
noncomputable def cosetU {M : Nat} (B : SimpleGraphSpec M) (r D : Nat)
    (S : Finset (Fin (baseNumE B))) : Finset (Fin M) :=
  if hS : S.card ≤ D then
    Classical.choose (cosetRep_spec r hS).1.2.2
  else ∅

private theorem cosetU_spec {M : Nat} {B : SimpleGraphSpec M} (r : Nat) {D : Nat}
    {S : Finset (Fin (baseNumE B))} (hS : S.card ≤ D) :
    (cosetU B r D S).card ≤ r ∧ xorFinset S (cosetRep B r D S) = edgeCut B (cosetU B r D S) := by
  dsimp only [cosetU]
  simp only [hS, ↓reduceDIte]
  exact Classical.choose_spec (cosetRep_spec r hS).1.2.2

/-- Reduced coefficient vector on canonical coset representatives for polynomials of degree `≤ D`. -/
noncomputable def tseitinRedVec (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) (p : MvPolynomial (Fin (baseNumE B)) F) :
    Finset (Fin (baseNumE B)) → F := fun T =>
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
      S.card ≤ D ∧ cosetRep B r D S = T),
    mlTseitinVec F p S * cosetSign F χ (cosetU B r D S)

/-- Exact `±1` Tseitin coset `R`-operator `tseitinZReduce` over any ring `F`. -/
noncomputable def tseitinZReduce (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) (p : MvPolynomial (Fin (baseNumE B)) F) :
    MvPolynomial (Fin (baseNumE B)) F :=
  mlTseitinLift F (tseitinRedVec F B χ r D p)

private theorem cosetU_card_le {M C r D : Nat} {B : SimpleGraphSpec M}
    (hexp : IsGraphEdgeExpander B (M / 2) C) (hr : r ≤ M / 2)
    {X : Finset (Fin (baseNumE B))} (hX : X.card ≤ D) :
    (cosetU B r D X).card ≤ 2 * C * D := by
  have huX := cosetU_spec r hX
  have hb := hexp _ (le_trans huX.1 hr)
  have he : (edgeCut B (cosetU B r D X)).card ≤ 2 * D := by
    rw [← huX.2]; exact (xorFinset_card_le _ _).trans (by
      have hc := (cosetRep_spec r hX).2.2; omega)
  calc (cosetU B r D X).card ≤ C * (edgeCut B (cosetU B r D X)).card := hb
    _ ≤ C * (2 * D) := Nat.mul_le_mul_left C he
    _ = 2 * C * D := by ring

private theorem tseitinZReduce_add (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) (p q : MvPolynomial (Fin (baseNumE B)) F) :
    tseitinZReduce F B χ r D (p + q) =
      tseitinZReduce F B χ r D p + tseitinZReduce F B χ r D q := by
  dsimp only [tseitinZReduce, mlTseitinLift, tseitinRedVec]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← add_smul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by simp [map_add, add_mul]

private theorem tseitinZReduce_smul (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) (a : F) (p : MvPolynomial (Fin (baseNumE B)) F) :
    tseitinZReduce F B χ r D (a • p) = a • tseitinZReduce F B χ r D p := by
  dsimp only [tseitinZReduce, mlTseitinLift, tseitinRedVec]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [smul_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by simp [map_smul, mul_assoc]

private theorem tseitinZReduce_zero (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) :
    tseitinZReduce F B χ r D 0 = 0 := by
  have h := tseitinZReduce_smul F B χ r D 0 0
  simpa using h

private theorem tseitinZReduce_one (F : Type) [CommRing F] {M C : Nat} (B : SimpleGraphSpec M)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool) {r D : Nat} (hr2 : 2 * r < M) :
    tseitinZReduce F B χ r D 1 = 1 := by
  dsimp only [tseitinZReduce, mlTseitinLift, tseitinRedVec]
  have hT : ∀ T : Finset (Fin (baseNumE B)),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
          S.card ≤ D ∧ cosetRep B r D S = T),
        mlTseitinVec F 1 S * cosetSign F χ (cosetU B r D S)) •
        (∏ e ∈ T, (MvPolynomial.X e : MvPolynomial (Fin (baseNumE B)) F)) =
      if T = ∅ then 1 else 0 := fun T => by
    have hS : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
        S.card ≤ D ∧ cosetRep B r D S = T),
        mlTseitinVec F 1 S * cosetSign F χ (cosetU B r D S) =
        if S = ∅ then 1 else 0 := fun S hSm => by
      by_cases hs0 : S = ∅
      · subst hs0
        have hrep0 : cosetRep B r D ∅ = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((cosetRep_spec r (Nat.zero_le D)).2.2))
        have hu := cosetU_spec (B := B) r (S := ∅) (Nat.zero_le D)
        rw [hrep0, xorFinset_empty_left] at hu
        have hu0 : cosetU B r D ∅ = ∅ :=
          cutEquiv_unique_U hexp hr2 hu.1 (Nat.zero_le r) (hu.2.symm.trans (edgeCut_empty B).symm)
        simp [hu0]
      · simp [hs0]
    rw [Finset.sum_congr rfl hS]
    by_cases hT0 : T = ∅
    · subst hT0
      have h0in : (∅ : Finset (Fin (baseNumE B))) ∈ Finset.univ.filter
          (fun S : Finset (Fin (baseNumE B)) => S.card ≤ D ∧ cosetRep B r D S = ∅) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le D,
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((cosetRep_spec r (Nat.zero_le D)).2.2))⟩
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => False.elim (h h0in)]
      simp
    · have h0nin : (∅ : Finset (Fin (baseNumE B))) ∉ Finset.univ.filter
          (fun S : Finset (Fin (baseNumE B)) => S.card ≤ D ∧ cosetRep B r D S = T) := fun h => by
        have hc := (Finset.mem_filter.mp h).2.2
        have hrep0 : cosetRep B r D ∅ = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((cosetRep_spec r (Nat.zero_le D)).2.2))
        exact hT0 (hc.symm.trans hrep0)
      rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun h => False.elim (h0nin h)]
      simp [hT0]
  simp_rw [hT, Finset.sum_ite_eq']
  simp

/-- `tseitinZReduce` never increases total degree when `p.totalDegree ≤ D`. -/
theorem tseitinZReduce_deg_le (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) {p : MvPolynomial (Fin (baseNumE B)) F}
    (_hp : p.totalDegree ≤ D) :
    (tseitinZReduce F B χ r D p).totalDegree ≤ p.totalDegree := by
  dsimp only [tseitinZReduce]
  refine totalDegree_mlTseitinLift_le F _ _ fun T hT => ?_
  dsimp only [tseitinRedVec] at hT
  by_contra hgt
  apply hT
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨hSD, rfl⟩ := (Finset.mem_filter.mp hS).2
  by_cases hml : mlTseitinVec F p S = 0
  · simp [hml]
  · have hdeg := mlTseitinVec_supp_deg hml
    have hcard := (cosetRep_spec r hSD).2.2
    omega

/-- `tseitinZReduce` annihilates every multiple of `Y_e ^ 2 - 1`. -/
theorem tseitinZReduce_mul_bool (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) (q : MvPolynomial (Fin (baseNumE B)) F)
    (e : Fin (baseNumE B)) :
    tseitinZReduce F B χ r D (q * (MvPolynomial.X e ^ 2 - 1)) = 0 := by
  dsimp only [tseitinZReduce, mlTseitinLift, tseitinRedVec]
  rw [mlTseitinVec_mul_bool]
  simp

/-- `tseitinZReduce` annihilates `q * tseitinVertexAx v` when `q.totalDegree + 3 ≤ D`. -/
theorem tseitinZReduce_mul_vertex (F : Type) [CommRing F] {M C : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (v : Fin M) {q : MvPolynomial (Fin (baseNumE B)) F} (hq : q.totalDegree + 3 ≤ D) :
    tseitinZReduce F B χ r D (q * tseitinVertexAx F B hreg χ v) = 0 := by
  dsimp only [tseitinVertexAx, tseitinZReduce]
  have hsub : tseitinRedVec F B χ r D
      (q * (∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t) - MvPolynomial.C (if χ v then -1 else 1))) = 0 := by
    funext T
    dsimp only [Pi.zero_apply]
    have hsub_red : tseitinRedVec F B χ r D
        (q * ∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t) -
          q * MvPolynomial.C (if χ v then (-1 : F) else 1)) T =
        tseitinRedVec F B χ r D (q * ∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t)) T -
          tseitinRedVec F B χ r D (q * MvPolynomial.C (if χ v then (-1 : F) else 1)) T := by
      dsimp only [tseitinRedVec]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [map_sub, sub_mul]
    rw [mul_sub, hsub_red]
    have hprod_eq : (∏ t : Fin 3, (MvPolynomial.X (incEdge3 B hreg v t) : MvPolynomial (Fin (baseNumE B)) F)) =
        ∏ e ∈ edgeCut B {v}, MvPolynomial.X e := by
      have hsub_fin : (edgeCut B {v} : Finset (Fin (baseNumE B))) =
          ({incEdge3 B hreg v (0 : Fin 3), incEdge3 B hreg v (1 : Fin 3),
            incEdge3 B hreg v (2 : Fin 3)} : Finset (Fin (baseNumE B))) := by
        ext e; rw [mem_edgeCut_singleton_iff B hreg v e]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨t, rfl⟩; fin_cases t <;> simp
        · rintro (rfl | rfl | rfl)
          · exact ⟨(0 : Fin 3), rfl⟩
          · exact ⟨(1 : Fin 3), rfl⟩
          · exact ⟨(2 : Fin 3), rfl⟩
      have h01 : incEdge3 B hreg v (0 : Fin 3) ≠ incEdge3 B hreg v (1 : Fin 3) := fun h => by
        have := congrArg (incEdgeIdx B hreg v) h
        rw [incEdgeIdx_incEdge3, incEdgeIdx_incEdge3] at this; cases this
      have h02 : incEdge3 B hreg v (0 : Fin 3) ≠ incEdge3 B hreg v (2 : Fin 3) := fun h => by
        have := congrArg (incEdgeIdx B hreg v) h
        rw [incEdgeIdx_incEdge3, incEdgeIdx_incEdge3] at this; cases this
      have h12 : incEdge3 B hreg v (1 : Fin 3) ≠ incEdge3 B hreg v (2 : Fin 3) := fun h => by
        have := congrArg (incEdgeIdx B hreg v) h
        rw [incEdgeIdx_incEdge3, incEdgeIdx_incEdge3] at this; cases this
      rw [hsub_fin, Finset.prod_insert (by simp [h01, h02]),
        Finset.prod_insert (by simp [h12]), Finset.prod_singleton, Fin.prod_univ_three, mul_assoc]
    have hcut_card : (edgeCut B {v}).card ≤ 3 := by
      have hsub_fin : edgeCut B {v} ⊆ ({incEdge3 B hreg v (0 : Fin 3),
          incEdge3 B hreg v (1 : Fin 3), incEdge3 B hreg v (2 : Fin 3)} :
          Finset (Fin (baseNumE B))) := fun e he => by
        obtain ⟨t, rfl⟩ := (mem_edgeCut_singleton_iff B hreg v e).mp he
        fin_cases t <;> simp
      exact (Finset.card_le_card hsub_fin).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
    have hmul_ml : ∀ S : Finset (Fin (baseNumE B)),
        mlTseitinVec F (q * ∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t)) S =
        mlTseitinVec F q (xorFinset S (edgeCut B {v})) := fun S => by
      rw [hprod_eq, mlTseitinVec_mul]
      have hLift : ∀ S₂ : Finset (Fin (baseNumE B)),
          mlTseitinVec F (∏ e ∈ edgeCut B {v}, MvPolynomial.X e : MvPolynomial (Fin (baseNumE B)) F) S₂ =
          if S₂ = edgeCut B {v} then 1 else 0 := fun S₂ => by
        have h1 := mlTseitinVec_mlTseitinLift F (fun U => if U = edgeCut B {v} then (1 : F) else 0)
        dsimp only [mlTseitinLift] at h1
        have hs : (∑ U : Finset (Fin (baseNumE B)),
            (if U = edgeCut B {v} then (1 : F) else 0) •
              ∏ e ∈ U, (MvPolynomial.X e : MvPolynomial (Fin (baseNumE B)) F)) =
            ∏ e ∈ edgeCut B {v}, MvPolynomial.X e := by
          simp_rw [ite_smul, zero_smul, one_smul]
          rw [Finset.sum_ite_eq',
            ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
        rw [hs] at h1
        exact congrFun h1 S₂
      simp_rw [hLift]
      have hs1 : ∀ S₁ : Finset (Fin (baseNumE B)), (∑ S₂ : Finset (Fin (baseNumE B)),
          if xorFinset S₁ S₂ = S then mlTseitinVec F q S₁ * (if S₂ = edgeCut B {v} then 1 else 0) else 0) =
          if xorFinset S₁ (edgeCut B {v}) = S then mlTseitinVec F q S₁ else 0 := fun S₁ => by
        have hr : (∑ S₂ : Finset (Fin (baseNumE B)),
            if xorFinset S₁ S₂ = S then mlTseitinVec F q S₁ * (if S₂ = edgeCut B {v} then 1 else 0) else 0) =
            ∑ S₂ : Finset (Fin (baseNumE B)), if S₂ = edgeCut B {v} then
              (if xorFinset S₁ S₂ = S then mlTseitinVec F q S₁ else 0) else 0 := by
          refine Finset.sum_congr rfl fun S₂ _ => by split_ifs <;> simp
        rw [hr, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
      simp_rw [hs1]
      have hr2 : (∑ S₁ : Finset (Fin (baseNumE B)),
          if xorFinset S₁ (edgeCut B {v}) = S then mlTseitinVec F q S₁ else 0) =
          ∑ S₁ : Finset (Fin (baseNumE B)),
            if S₁ = xorFinset S (edgeCut B {v}) then mlTseitinVec F q S₁ else 0 := by
        refine Finset.sum_congr rfl fun S₁ _ => by
          have heq : (xorFinset S₁ (edgeCut B {v}) = S) ↔ (S₁ = xorFinset S (edgeCut B {v})) := by
            rw [xorFinset_eq_iff, xorFinset_comm (edgeCut B {v}) S]
          simp only [heq]
      rw [hr2, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => False.elim (h (Finset.mem_univ _)))]
    have hC_ml : ∀ S : Finset (Fin (baseNumE B)),
        mlTseitinVec F (q * MvPolynomial.C (if χ v then (-1 : F) else 1)) S =
        (if χ v then -1 else 1) * mlTseitinVec F q S := fun S => by
      rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul]
    have hC1 : 1 ≤ C := by
      by_contra hc0
      have hc' : C = 0 := by omega
      have h1 := hexp {v} (by simpa using le_trans hr1 hr)
      simp [hc'] at h1
    dsimp only [tseitinRedVec]
    have hterm_1 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
          S.card ≤ D ∧ cosetRep B r D S = T),
        mlTseitinVec F (q * ∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t)) S *
          cosetSign F χ (cosetU B r D S)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
          S.card ≤ q.totalDegree ∧ cosetRep B r D S = T),
        mlTseitinVec F q S * (cosetSign F χ {v} * cosetSign F χ (cosetU B r D S)) := by
      let A := Finset.univ.filter fun S : Finset (Fin (baseNumE B)) =>
        (xorFinset S (edgeCut B {v})).card ≤ q.totalDegree ∧
        cosetRep B r D S = T ∧ S.card ≤ D
      have hl_sub : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = T),
          mlTseitinVec F (q * ∏ t : Fin 3, MvPolynomial.X (incEdge3 B hreg v t)) S *
            cosetSign F χ (cosetU B r D S)) =
          ∑ S ∈ A, mlTseitinVec F q (xorFinset S (edgeCut B {v})) * cosetSign F χ (cosetU B r D S) := by
        refine (Finset.sum_subset (fun S hS => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2.2, (Finset.mem_filter.mp hS).2.2.1⟩)
          fun S hS hnin => ?_).symm.trans (Finset.sum_congr rfl fun S _ => by rw [hmul_ml])
        have hml0 : mlTseitinVec F q (xorFinset S (edgeCut B {v})) = 0 := by
          by_contra hnz
          exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mlTseitinVec_supp_deg hnz, (Finset.mem_filter.mp hS).2.2, (Finset.mem_filter.mp hS).2.1⟩)
        rw [hmul_ml, hml0, zero_mul]
      rw [hl_sub]
      refine Finset.sum_bij (fun S _ => xorFinset S (edgeCut B {v})) ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hqd, hrep, hSD⟩ := (Finset.mem_filter.mp hS).2
        have hS'd : (xorFinset S (edgeCut B {v})).card ≤ D := le_trans hqd (by omega)
        have hcut : CutEquiv B r D S (xorFinset S (edgeCut B {v})) :=
          ⟨hSD, hS'd, {v}, by simp [hr1], by
            rw [← xorFinset_assoc, xorFinset_self, xorFinset_empty_left]⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqd, ?_⟩
        rw [← hrep, cosetRep_eq_of_cutEquiv hexp hr hcd hcut]
      · intro S₁ _ S₂ _ heq
        have h := congrArg (fun X => xorFinset X (edgeCut B {v})) heq
        rwa [xorFinset_assoc, xorFinset_self, xorFinset_empty_right,
          xorFinset_assoc, xorFinset_self, xorFinset_empty_right] at h
      · intro S' hS'
        obtain ⟨hqd, hrep⟩ := (Finset.mem_filter.mp hS').2
        have hS'd : S'.card ≤ D := le_trans hqd (by omega)
        have hSd : (xorFinset S' (edgeCut B {v})).card ≤ D :=
          (xorFinset_card_le _ _).trans (by omega)
        have hcut : CutEquiv B r D (xorFinset S' (edgeCut B {v})) S' :=
          ⟨hSd, hS'd, {v}, by simp [hr1], by
            rw [xorFinset_comm, ← xorFinset_assoc, xorFinset_self, xorFinset_empty_left]⟩
        refine ⟨xorFinset S' (edgeCut B {v}), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hSd⟩, ?_⟩
        · rwa [xorFinset_assoc, xorFinset_self, xorFinset_empty_right]
        · rwa [cosetRep_eq_of_cutEquiv hexp hr hcd hcut]
        · rw [xorFinset_assoc, xorFinset_self, xorFinset_empty_right]
      · intro S hS
        obtain ⟨hqd, hrep, hSD⟩ := (Finset.mem_filter.mp hS).2
        have hS'd : (xorFinset S (edgeCut B {v})).card ≤ D := le_trans hqd (by omega)
        have hcut : CutEquiv B r D S (xorFinset S (edgeCut B {v})) :=
          ⟨hSD, hS'd, {v}, by simp [hr1], by
            rw [← xorFinset_assoc, xorFinset_self, xorFinset_empty_left]⟩
        have hrep_eq := cosetRep_eq_of_cutEquiv hexp hr hcd hcut
        have hu1 := cosetU_spec r hSD
        have hu2 := cosetU_spec r hS'd
        have he12 : edgeCut B (cosetU B r D (xorFinset S (edgeCut B {v}))) =
            edgeCut B (xorFinset {v} (cosetU B r D S)) := by
          rw [edgeCut_xorFinset, ← hu2.2, ← hu1.2, hrep_eq]
          ext x; simp only [mem_xorFinset_iff]
          by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ edgeCut B {v} <;>
            by_cases h3 : x ∈ cosetRep B r D S <;> simp [h1, h2, h3]
        have hu1_b : (cosetU B r D S).card ≤ 2 * C * D := cosetU_card_le hexp hr hSD
        have hu_sum : (xorFinset {v} (cosetU B r D S)).card ≤ r := by
          have hxv := xorFinset_card_le {v} (cosetU B r D S)
          have h12D : 1 ≤ 2 * C * D := by nlinarith
          calc (xorFinset {v} (cosetU B r D S)).card
              ≤ ({v} : Finset (Fin M)).card + (cosetU B r D S).card := hxv
            _ = 1 + (cosetU B r D S).card := by simp
            _ ≤ 2 * C * D + 2 * C * D := Nat.add_le_add h12D hu1_b
            _ = 4 * C * D := by ring
            _ ≤ r := hcd
        have hu_eq := cutEquiv_unique_U hexp hr2 hu2.1 hu_sum he12
        have hsq : cosetSign F χ {v} * cosetSign F χ {v} = 1 := by
          rw [← cosetSign_xorFinset, xorFinset_self, cosetSign_empty]
        rw [hu_eq, cosetSign_xorFinset, ← mul_assoc (cosetSign F χ {v}), hsq, one_mul]
    have hterm_2 : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
          S.card ≤ D ∧ cosetRep B r D S = T),
        mlTseitinVec F (q * MvPolynomial.C (if χ v then (-1 : F) else 1)) S *
          cosetSign F χ (cosetU B r D S)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
          S.card ≤ q.totalDegree ∧ cosetRep B r D S = T),
        mlTseitinVec F q S * ((if χ v then -1 else 1) * cosetSign F χ (cosetU B r D S)) := by
      have hr' : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = T),
          mlTseitinVec F (q * MvPolynomial.C (if χ v then (-1 : F) else 1)) S *
            cosetSign F χ (cosetU B r D S)) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ q.totalDegree ∧ cosetRep B r D S = T),
          mlTseitinVec F (q * MvPolynomial.C (if χ v then (-1 : F) else 1)) S *
            cosetSign F χ (cosetU B r D S) := by
        refine (Finset.sum_subset (fun S hS => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hS).2.1 (by omega),
            (Finset.mem_filter.mp hS).2.2⟩) fun S hS hnin => ?_).symm
        have hml0 : mlTseitinVec F q S = 0 := by
          by_contra hne
          exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mlTseitinVec_supp_deg hne,
            (Finset.mem_filter.mp hS).2.2⟩)
        rw [hC_ml, hml0, mul_zero, zero_mul]
      rw [hr']
      refine Finset.sum_congr rfl fun S _ => by rw [hC_ml]; ring
    rw [hterm_1, hterm_2, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [cosetSign_singleton]; ring
  dsimp only [mlTseitinLift]; rw [hsub]; simp

private theorem tseitinZReduce_mul_X (F : Type) [CommRing F] {M C : Nat} (B : SimpleGraphSpec M)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (e : Fin (baseNumE B)) {p : MvPolynomial (Fin (baseNumE B)) F} (hp : p.totalDegree < D) :
    tseitinZReduce F B χ r D (MvPolynomial.X e * p) =
      tseitinZReduce F B χ r D (MvPolynomial.X e * tseitinZReduce F B χ r D p) := by
  have h1 : ∀ T : Finset (Fin (baseNumE B)),
      tseitinRedVec F B χ r D (MvPolynomial.X e * p) T =
      tseitinRedVec F B χ r D (MvPolynomial.X e * tseitinZReduce F B χ r D p) T := by
    intro T
    have hvec_eval : ∀ q : MvPolynomial (Fin (baseNumE B)) F, q.totalDegree < D →
        tseitinRedVec F B χ r D (MvPolynomial.X e * q) T =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
          S.card < D ∧ cosetRep B r D (xorFinset S {e}) = T),
          mlTseitinVec F q S * cosetSign F χ (cosetU B r D (xorFinset S {e})) := fun q hq => by
      dsimp only [tseitinRedVec]
      let A := Finset.univ.filter fun S' : Finset (Fin (baseNumE B)) =>
        (xorFinset S' {e}).card < D ∧ cosetRep B r D S' = T ∧ S'.card ≤ D
      have hl : (∑ S' ∈ Finset.univ.filter (fun S' : Finset (Fin (baseNumE B)) =>
            S'.card ≤ D ∧ cosetRep B r D S' = T),
          mlTseitinVec F (MvPolynomial.X e * q) S' * cosetSign F χ (cosetU B r D S')) =
          ∑ S' ∈ A, mlTseitinVec F q (xorFinset S' {e}) * cosetSign F χ (cosetU B r D S') := by
        refine (Finset.sum_subset (fun S' hS' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hS').2.2.2, (Finset.mem_filter.mp hS').2.2.1⟩)
          fun S' hS' hnin => ?_).symm.trans (Finset.sum_congr rfl fun S' _ => by rw [mlTseitinVec_X_mul])
        have hml0 : mlTseitinVec F q (xorFinset S' {e}) = 0 := by
          by_contra hnz
          exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_lt (mlTseitinVec_supp_deg hnz) hq,
            (Finset.mem_filter.mp hS').2.2, (Finset.mem_filter.mp hS').2.1⟩)
        rw [mlTseitinVec_X_mul, hml0, zero_mul]
      rw [hl]
      refine Finset.sum_bij (fun S' _ => xorFinset S' {e}) ?_ ?_ ?_ ?_
      · intro S' hS'
        obtain ⟨h1', h2', _⟩ := (Finset.mem_filter.mp hS').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', ?_⟩
        rwa [xorFinset_assoc, xorFinset_self, xorFinset_empty_right]
      · intro S₁ _ S₂ _ heq
        have h := congrArg (fun X => xorFinset X {e}) heq
        rwa [xorFinset_assoc, xorFinset_self, xorFinset_empty_right,
          xorFinset_assoc, xorFinset_self, xorFinset_empty_right] at h
      · intro S hS
        obtain ⟨h1', h2'⟩ := (Finset.mem_filter.mp hS).2
        have hS'd : (xorFinset S {e}).card ≤ D := by
          have := xorFinset_card_le S {e}; simp only [Finset.card_singleton] at this; omega
        refine ⟨xorFinset S {e}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2', hS'd⟩, ?_⟩
        · rwa [xorFinset_assoc, xorFinset_self, xorFinset_empty_right]
        · rw [xorFinset_assoc, xorFinset_self, xorFinset_empty_right]
      · intro S' _
        rw [xorFinset_assoc, xorFinset_self, xorFinset_empty_right]
    have hred_deg : (tseitinZReduce F B χ r D p).totalDegree < D :=
      lt_of_le_of_lt (tseitinZReduce_deg_le F B χ r D (le_of_lt hp)) hp
    rw [hvec_eval p hp, hvec_eval (tseitinZReduce F B χ r D p) hred_deg]
    dsimp only [tseitinZReduce]; rw [mlTseitinVec_mlTseitinLift]
    have hrhs_expand : (∑ T₀ ∈ Finset.univ.filter (fun T₀ : Finset (Fin (baseNumE B)) =>
          T₀.card < D ∧ cosetRep B r D (xorFinset T₀ {e}) = T),
        tseitinRedVec F B χ r D p T₀ * cosetSign F χ (cosetU B r D (xorFinset T₀ {e}))) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) => S.card < D),
          ∑ T₀ : Finset (Fin (baseNumE B)),
            if T₀ = cosetRep B r D S then
              if T₀.card < D ∧ cosetRep B r D (xorFinset T₀ {e}) = T then
                mlTseitinVec F p S * cosetSign F χ (cosetU B r D S) *
                  cosetSign F χ (cosetU B r D (xorFinset T₀ {e}))
              else 0
            else 0 := by
      have h1_rw : ∀ T₀ : Finset (Fin (baseNumE B)),
          tseitinRedVec F B χ r D p T₀ =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) => S.card < D),
            if cosetRep B r D S = T₀ then mlTseitinVec F p S * cosetSign F χ (cosetU B r D S)
            else 0 := fun T₀ => by
        dsimp only [tseitinRedVec]
        have hdrop : (Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
              S.card ≤ D ∧ cosetRep B r D S = T₀)) =
            Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
              S.card < D ∧ cosetRep B r D S = T₀) ∪
            Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
              S.card = D ∧ cosetRep B r D S = T₀) := by
          ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : S.card < D
          · simp [hlt, le_of_lt hlt]
          · simp only [hlt, false_and, false_or]
            exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
        have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
              S.card < D ∧ cosetRep B r D S = T₀))
            (Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
              S.card = D ∧ cosetRep B r D S = T₀)) :=
          Finset.disjoint_left.mpr fun S h1' h2' => by
            have := (Finset.mem_filter.mp h1').2.1
            have := (Finset.mem_filter.mp h2').2.1
            omega
        have hzeroD : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
              S.card = D ∧ cosetRep B r D S = T₀),
            mlTseitinVec F p S * cosetSign F χ (cosetU B r D S)) = 0 :=
          Finset.sum_eq_zero fun S hS => by
            have hSD := (Finset.mem_filter.mp hS).2.1
            have hml0 : mlTseitinVec F p S = 0 := by
              by_contra hnz
              have := mlTseitinVec_supp_deg hnz; omega
            simp [hml0]
        rw [hdrop, Finset.sum_union hdisj, hzeroD, add_zero, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl
      have hite_push : ∀ (P : Prop) [Decidable P] (g : Finset (Fin (baseNumE B)) → F),
          (if P then ∑ a : Finset (Fin (baseNumE B)), g a else 0) = ∑ a, if P then g a else 0 :=
        fun P _ g => by by_cases h : P <;> simp [h]
      simp_rw [h1_rw, Finset.sum_mul, Finset.sum_filter, hite_push]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_congr rfl fun T₀ _ => ?_
      by_cases hSD' : S.card < D
      · by_cases hrep : cosetRep B r D S = T₀
        · subst hrep; by_cases hcond :
              (cosetRep B r D S).card < D ∧ cosetRep B r D (xorFinset (cosetRep B r D S) {e}) = T <;>
            simp [hSD', hcond]
        · have hrep' : T₀ ≠ cosetRep B r D S := Ne.symm hrep
          by_cases hcond : T₀.card < D ∧ cosetRep B r D (xorFinset T₀ {e}) = T <;>
            · simp only [hSD', hrep, hrep', hcond, ↓reduceIte, mul_zero, zero_mul]
              try simp
      · simp [hSD']
    rw [hrhs_expand]
    have hinner : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) => S.card < D),
        (∑ T₀ : Finset (Fin (baseNumE B)),
          if T₀ = cosetRep B r D S then
            if T₀.card < D ∧ cosetRep B r D (xorFinset T₀ {e}) = T then
              mlTseitinVec F p S * cosetSign F χ (cosetU B r D S) *
                cosetSign F χ (cosetU B r D (xorFinset T₀ {e}))
            else 0
          else 0) =
        if cosetRep B r D (xorFinset S {e}) = T then
          mlTseitinVec F p S * cosetSign F χ (cosetU B r D (xorFinset S {e}))
        else 0 := fun S hS => by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => False.elim (h (Finset.mem_univ _))]
      have hSD_lt : S.card < D := (Finset.mem_filter.mp hS).2
      have hSD : S.card ≤ D := le_of_lt hSD_lt
      have hrep_lt : (cosetRep B r D S).card < D :=
        lt_of_le_of_lt (cosetRep_spec r hSD).2.2 hSD_lt
      have hSe_le : (xorFinset S {e}).card ≤ D := by
        have := xorFinset_card_le S {e}; simp only [Finset.card_singleton] at this; omega
      have hTe_le : (xorFinset (cosetRep B r D S) {e}).card ≤ D := by
        have := xorFinset_card_le (cosetRep B r D S) {e}
        simp only [Finset.card_singleton] at this; omega
      have hcut_e : CutEquiv B r D (xorFinset S {e}) (xorFinset (cosetRep B r D S) {e}) := by
        have hu := cosetU_spec r hSD
        refine ⟨hSe_le, hTe_le, cosetU B r D S, hu.1, ?_⟩
        rw [← hu.2]
        ext x; simp only [mem_xorFinset_iff]
        by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ cosetRep B r D S <;>
          by_cases h3 : x = e <;> simp [h1, h2, h3]
      have hrep_e := cosetRep_eq_of_cutEquiv hexp hr hcd hcut_e
      rw [← hrep_e]
      by_cases heqT : cosetRep B r D (xorFinset S {e}) = T
      · simp only [hrep_lt, heqT, and_self, ↓reduceIte]
        have huS := cosetU_spec r hSD
        have huSe := cosetU_spec r hSe_le
        have huTe := cosetU_spec r hTe_le
        have heq_cut : edgeCut B (cosetU B r D (xorFinset S {e})) =
            edgeCut B (xorFinset (cosetU B r D S)
              (cosetU B r D (xorFinset (cosetRep B r D S) {e}))) := by
          rw [edgeCut_xorFinset, ← huSe.2, ← huS.2, ← huTe.2, hrep_e]
          ext x; simp only [mem_xorFinset_iff]
          by_cases h4 : x = e
          · subst h4
            by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ cosetRep B r D S <;>
              by_cases h3 : x ∈ cosetRep B r D (xorFinset (cosetRep B r D S) {x}) <;>
              simp [h1, h2, h3]
          · by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ cosetRep B r D S <;>
              by_cases h3 : x ∈ cosetRep B r D (xorFinset (cosetRep B r D S) {e}) <;>
              simp [h1, h2, h3, h4]
        have hu_sum : (xorFinset (cosetU B r D S)
            (cosetU B r D (xorFinset (cosetRep B r D S) {e}))).card ≤ r := by
          have hle := xorFinset_card_le (cosetU B r D S)
            (cosetU B r D (xorFinset (cosetRep B r D S) {e}))
          have hb1 := cosetU_card_le hexp hr hSD
          have hb2 := cosetU_card_le hexp hr hTe_le
          calc (xorFinset (cosetU B r D S)
                (cosetU B r D (xorFinset (cosetRep B r D S) {e}))).card
              ≤ (cosetU B r D S).card +
                (cosetU B r D (xorFinset (cosetRep B r D S) {e})).card := hle
            _ ≤ 2 * C * D + 2 * C * D := Nat.add_le_add hb1 hb2
            _ = 4 * C * D := by ring
            _ ≤ r := hcd
        have hu_eq := cutEquiv_unique_U hexp hr2 huSe.1 hu_sum heq_cut
        rw [hu_eq, cosetSign_xorFinset, mul_assoc]
      · simp [heqT]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    exact (Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl).symm
  change ∑ T, tseitinRedVec F B χ r D (MvPolynomial.X e * p) T • (∏ x ∈ T, MvPolynomial.X x) =
    ∑ T, tseitinRedVec F B χ r D (MvPolynomial.X e * tseitinZReduce F B χ r D p) T •
      (∏ x ∈ T, MvPolynomial.X x)
  exact Finset.sum_congr rfl fun T _ => congrArg (· • _) (h1 T)

private theorem tseitinZReduce_mul_var_mul (F : Type) [CommRing F] {M C : Nat} (B : SimpleGraphSpec M)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (e₁ e₂ : Fin (baseNumE B)) {p : MvPolynomial (Fin (baseNumE B)) F}
    (hp : p.totalDegree + 2 ≤ D) :
    tseitinZReduce F B χ r D (MvPolynomial.X e₁ * MvPolynomial.X e₂ * p) =
      tseitinZReduce F B χ r D (MvPolynomial.X e₁ * MvPolynomial.X e₂ * tseitinZReduce F B χ r D p) := by
  have hp1 : (MvPolynomial.X e₂ * p).totalDegree < D := by
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
    have hx := polyDeg_X_le (R := F) e₂
    dsimp only [polyDeg] at hx; omega
  have hp_lt : p.totalDegree < D := by omega
  have hred_deg : (MvPolynomial.X e₂ * tseitinZReduce F B χ r D p).totalDegree < D := by
    refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
    have hx := polyDeg_X_le (R := F) e₂
    have hrdeg := tseitinZReduce_deg_le F B χ r D (le_of_lt hp_lt)
    dsimp only [polyDeg] at hx; omega
  rw [mul_assoc, tseitinZReduce_mul_X F B hexp χ hr hr2 hcd e₁ hp1,
    tseitinZReduce_mul_X F B hexp χ hr hr2 hcd e₂ hp_lt,
    ← tseitinZReduce_mul_X F B hexp χ hr hr2 hcd e₁ hred_deg, mul_assoc]

private theorem tseitinZReduce_mul_sq_var (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) (e : Fin (baseNumE B))
    (p : MvPolynomial (Fin (baseNumE B)) F) :
    tseitinZReduce F B χ r D (MvPolynomial.X e ^ 2 * p) = tseitinZReduce F B χ r D p := by
  have hsub : MvPolynomial.X e ^ 2 * p = p * (MvPolynomial.X e ^ 2 - 1) + p := by ring
  rw [hsub, tseitinZReduce_add, tseitinZReduce_mul_bool, zero_add]

/-- `tseitinZReduce` is idempotent on bounded-degree polynomials. -/
theorem tseitinZReduce_idemp (F : Type) [CommRing F] {M C : Nat} (B : SimpleGraphSpec M)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (p : MvPolynomial (Fin (baseNumE B)) F) :
    tseitinZReduce F B χ r D (tseitinZReduce F B χ r D p) = tseitinZReduce F B χ r D p := by
  change ∑ T, tseitinRedVec F B χ r D (tseitinZReduce F B χ r D p) T •
      (∏ x ∈ T, MvPolynomial.X x) =
    ∑ T, tseitinRedVec F B χ r D p T • (∏ x ∈ T, MvPolynomial.X x)
  refine Finset.sum_congr rfl fun T _ => ?_
  refine congrArg (· • _) ?_
  dsimp only [tseitinRedVec]
  rw [show mlTseitinVec F (tseitinZReduce F B χ r D p) = tseitinRedVec F B χ r D p from by
    dsimp only [tseitinZReduce]; exact mlTseitinVec_mlTseitinLift F _]
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
        S.card ≤ D ∧ cosetRep B r D S = T),
      tseitinRedVec F B χ r D p S * cosetSign F χ (cosetU B r D S) =
      if S = T then tseitinRedVec F B χ r D p T else 0 := fun S hS => by
    obtain ⟨hSD, hrep⟩ := (Finset.mem_filter.mp hS).2
    by_cases hST : S = T
    · subst hST
      have hu := cosetU_spec r hSD
      rw [hrep, xorFinset_self] at hu
      have hu0 := cutEquiv_unique_U hexp hr2 (U₂ := ∅) hu.1 (by simp)
        (hu.2.symm.trans (edgeCut_empty B).symm)
      simp [hu0]
    · simp only [hST, ↓reduceIte]
      dsimp only [tseitinRedVec]
      have hmt : Finset.univ.filter (fun S' : Finset (Fin (baseNumE B)) =>
          S'.card ≤ D ∧ cosetRep B r D S' = S) = ∅ := by
        ext S'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hS'D heq
        have hcut := (cosetRep_spec r hS'D).1
        have heq_rep := cosetRep_eq_of_cutEquiv hexp hr hcd hcut
        rw [heq] at heq_rep
        exact hST (heq_rep.trans hrep)
      rw [hmt, Finset.sum_empty, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hT
  · rfl
  · refine (Finset.sum_eq_zero fun S' hS' => ?_).symm
    obtain ⟨hS'D, hrep'⟩ := (Finset.mem_filter.mp hS').2
    exact False.elim (hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (hrep' ▸ (cosetRep_spec r hS'D).2.2) hS'D, by
        rw [← hrep']
        exact (cosetRep_eq_of_cutEquiv hexp hr hcd (cosetRep_spec r hS'D).1).symm⟩))

private theorem tseitinZReduce_sum (F : Type) [CommRing F] {M : Nat} (B : SimpleGraphSpec M)
    (χ : Fin M → Bool) (r D : Nat) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (baseNumE B)) F) :
    tseitinZReduce F B χ r D (∑ i ∈ s, f i) = ∑ i ∈ s, tseitinZReduce F B χ r D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [tseitinZReduce_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, tseitinZReduce_add, ih, Finset.sum_insert ha]

private theorem tseitinZReduce_mul_poly_deg2 (F : Type) [CommRing F] {M C : Nat} (B : SimpleGraphSpec M)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    {m p : MvPolynomial (Fin (baseNumE B)) F} (hm : m.totalDegree ≤ 2)
    (hp : p.totalDegree + 2 ≤ D) :
    tseitinZReduce F B χ r D (m * p) =
      tseitinZReduce F B χ r D (m * tseitinZReduce F B χ r D p) := by
  have hmon : ∀ (μ : Fin (baseNumE B) →₀ Nat) (c : F), (μ.sum fun _ k => k) ≤ 2 →
      tseitinZReduce F B χ r D (MvPolynomial.monomial μ c * p) =
        tseitinZReduce F B χ r D (MvPolynomial.monomial μ c * tseitinZReduce F B χ r D p) := by
    intro μ c hdeg
    let ls : List (Fin (baseNumE B)) :=
      (List.finRange (baseNumE B)).flatMap fun e => List.replicate (μ e) e
    have hlen : ls.length ≤ 2 := by
      have hsum_eq : (μ.sum fun _ k => k) = ∑ e : Fin (baseNumE B), μ e := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have hls_len : ls.length = ∑ e : Fin (baseNumE B), μ e := by
        dsimp only [ls]
        have hgen : ∀ us : List (Fin (baseNumE B)), us.Nodup →
            (us.flatMap fun e => List.replicate (μ e) e).length = ∑ e ∈ us.toFinset, μ e := by
          intro us hnd
          induction us with
          | nil => simp
          | cons a rest ih =>
              obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hnd
              rw [List.flatMap_cons, List.length_append, List.length_replicate,
                List.toFinset_cons, Finset.sum_insert (by simpa using ha), ih hrest]
        have h1 := hgen (List.finRange (baseNumE B)) (List.nodup_finRange _)
        rwa [show (List.finRange (baseNumE B)).toFinset = Finset.univ by
          ext x; simp [List.mem_finRange]] at h1
      omega
    have hmon_eq : MvPolynomial.monomial μ c = c • (ls.map MvPolynomial.X).prod := by
      have hμ : μ = (ls.map fun e => Finsupp.single e 1).sum := by
        ext e
        have hcnt : ∀ us : List (Fin (baseNumE B)), us.Nodup →
            ((us.flatMap fun x => List.replicate (μ x) x).map
              fun x => Finsupp.single x 1).sum e =
            if e ∈ us then μ e else 0 := fun us hnd => by
          induction us with
          | nil => simp
          | cons a rest ih =>
              obtain ⟨ha_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
              rw [List.flatMap_cons, List.map_append, List.sum_append, Finsupp.add_apply, ih hrest_nd]
              have hrep : ∀ k : Nat,
                  ((List.replicate k a).map fun x => Finsupp.single x 1).sum e =
                  if a = e then k else 0 := fun k => by
                induction k with
                | zero => simp
                | succ m ih' =>
                    rw [List.replicate_succ, List.map_cons, List.sum_cons, Finsupp.add_apply, ih',
                      Finsupp.single_apply]
                    by_cases hae : a = e <;> simp [hae]; omega
              rw [hrep]
              by_cases ha : a = e
              · subst ha; simp [ha_nin]
              · simp [ha, ne_comm.mp ha]
        have h1 := hcnt (List.finRange (baseNumE B)) (List.nodup_finRange _)
        simp only [List.mem_finRange, ↓reduceIte] at h1
        exact h1.symm
      have hprod_mon : ∀ xs : List (Fin (baseNumE B)),
          (xs.map (MvPolynomial.X : Fin (baseNumE B) → MvPolynomial (Fin (baseNumE B)) F)).prod =
          MvPolynomial.monomial (xs.map fun e => Finsupp.single e 1).sum 1 := fun xs => by
        induction xs with
        | nil => simp
        | cons a rest ih =>
            rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, ih,
              show (MvPolynomial.X a : MvPolynomial (Fin (baseNumE B)) F) =
                MvPolynomial.monomial (Finsupp.single a 1) 1 from by
                rw [← pow_one (MvPolynomial.X a), MvPolynomial.X_pow_eq_monomial],
              MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hprod_mon, ← hμ, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon_eq, smul_mul_assoc, smul_mul_assoc, tseitinZReduce_smul, tseitinZReduce_smul]
    refine congrArg (c • ·) ?_
    rcases ls with _ | ⟨e₁, _ | ⟨e₂, _ | ⟨_, _⟩⟩⟩
    · simp only [List.map_nil, List.prod_nil, one_mul]
      exact (tseitinZReduce_idemp F B hexp χ hr hr2 hcd p).symm
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact tseitinZReduce_mul_X F B hexp χ hr hr2 hcd e₁ (by omega)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact tseitinZReduce_mul_var_mul F B hexp χ hr hr2 hcd e₁ e₂ hp
    · simp only [List.length_cons] at hlen; omega
  conv_lhs => rw [m.as_sum]
  conv_rhs => rw [m.as_sum]
  rw [Finset.sum_mul, Finset.sum_mul, tseitinZReduce_sum, tseitinZReduce_sum]
  exact Finset.sum_congr rfl fun μ hμ => hmon μ (m.coeff μ) (le_trans (MvPolynomial.le_totalDegree hμ) hm)

private theorem totalDegree_lt_of_X_mul_le {F : Type} [CommRing F] [Nontrivial F] {N : Nat}
    {v : Fin N} {q : MvPolynomial (Fin N) F} {d : Nat} (hd : 1 ≤ d)
    (hle : (MvPolynomial.X v * q).totalDegree ≤ d) : q.totalDegree < d := by
  by_cases hq : q = 0
  · subst hq; simpa
  · have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_mem_eq_sup q.support hne fun m => m.sum fun _ k => k
    have hdeg_q : q.totalDegree = μ.sum fun _ k => k := hmax
    have hcoeff_ne : (MvPolynomial.X v * q).coeff (Finsupp.single v 1 + μ) ≠ 0 := by
      have hmul : MvPolynomial.X v * q =
          ∑ ν ∈ q.support, MvPolynomial.monomial (Finsupp.single v 1 + ν) (q.coeff ν) := by
        conv_lhs => rw [q.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [show (MvPolynomial.X v : MvPolynomial (Fin N) F) =
            MvPolynomial.monomial (Finsupp.single v 1) 1 from by
            rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial],
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hmul, MvPolynomial.coeff_sum]
      have hterm : ∀ ν ∈ q.support,
          (MvPolynomial.monomial (Finsupp.single v 1 + ν) (q.coeff ν)).coeff
            (Finsupp.single v 1 + μ) =
          if ν = μ then q.coeff μ else 0 := fun ν _ => by
        rw [MvPolynomial.coeff_monomial]
        by_cases hν : ν = μ
        · subst hν; simp
        · have hne' : Finsupp.single v 1 + ν ≠ Finsupp.single v 1 + μ := fun he =>
            hν (add_left_cancel he)
          simp [hν, hne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h => False.elim (h hμ)]
      exact MvPolynomial.mem_support_iff.mp hμ
    have hsup : Finsupp.single v 1 + μ ∈ (MvPolynomial.X v * q).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have hsum : (Finsupp.single v 1 + μ).sum (fun _ k => k) = 1 + (μ.sum fun _ k => k) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have hbound := MvPolynomial.le_totalDegree hsup
    omega

private theorem foldl_max_le_unordered (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a rest ih =>
      obtain ⟨h1, h2⟩ := ih (max acc a)
      refine ⟨le_trans (le_max_left acc a) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right acc x) h1
      · exact h2 x hx'

/-- **Grigoriev / Berkholz–Grohe Tseitin `PC_F` Degree Lower Bound (`tseitinZ_pc_degree_lb`):**
for any `(M / 2, C)` edge expander `B`, any `{±1}`-step `PCProof F (tseitinZPolySys F B hreg χ)`
(using the `{Y_e^2 - 1}` axioms of `tseitinZPolySys` rather than `{0,1}` `boolStep`) over a
nontrivial commutative ring `F` requires degree strictly exceeding `D` whenever `3 ≤ D` and
`4 * C * D ≤ r ≤ M / 2` (`2 * r < M`). -/
theorem tseitinZ_pc_degree_lb (F : Type) [CommRing F] [Nontrivial F] {M C : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M)
    (hcd : 4 * C * D ≤ r) (hD3 : 3 ≤ D)
    (π : PCProof F (tseitinZPolySys F B hreg χ))
    (hno_bool : ∀ st ∈ π.steps, ∀ e, st ≠ .boolStep e) :
    D < π.deg := by
  by_contra hle
  push Not at hle
  have hlines_zero : ∀ (steps : List (PCStep F (baseNumE B)))
      (acc : List (MvPolynomial (Fin (baseNumE B)) F)),
      (∀ st ∈ steps, ∀ e, st ≠ .boolStep e) →
      (∀ p ∈ acc, p.totalDegree ≤ D ∧ tseitinZReduce F B χ r D p = 0) →
      (∀ p ∈ pcLinesAux (tseitinZPolySys F B hreg χ) acc steps, p.totalDegree ≤ D) →
      ∀ p ∈ pcLinesAux (tseitinZPolySys F B hreg χ) acc steps,
        tseitinZReduce F B χ r D p = 0 := by
    intro steps
    induction steps with
    | nil => intro acc _ hacc _ p hp; exact (hacc p hp).2
    | cons st rest ih =>
        intro acc hst hacc hdeg p hp
        dsimp only [pcLinesAux] at hp hdeg
        refine ih (acc ++ [pcEvalStep (tseitinZPolySys F B hreg χ) acc st])
          (fun s hs => hst s (List.mem_cons_of_mem _ hs)) ?_ hdeg p hp
        intro q hq
        rcases List.mem_append.mp hq with hqa | hqs
        · exact hacc q hqa
        · obtain rfl := List.mem_singleton.mp hqs
          have hq_deg : (pcEvalStep (tseitinZPolySys F B hreg χ) acc st).totalDegree ≤ D :=
            hdeg _ (pcLinesAux_prefix_mem (tseitinZPolySys F B hreg χ)
              (acc ++ [pcEvalStep (tseitinZPolySys F B hreg χ) acc st]) rest
              (pcEvalStep (tseitinZPolySys F B hreg χ) acc st)
              (List.mem_append_right _ (List.mem_singleton_self _)))
          refine ⟨hq_deg, ?_⟩
          cases st with
          | axiomStep j =>
              dsimp only [pcEvalStep]
              by_cases hj : j < (tseitinZPolySys F B hreg χ).length
              · rw [List.getD_eq_getElem _ _ hj]
                have hmem := List.getElem_mem hj
                rcases List.mem_append.mp hmem with hb | hv
                · obtain ⟨e, _, heq⟩ := List.mem_map.mp hb
                  rw [← heq]
                  simpa using tseitinZReduce_mul_bool F B χ r D 1 e
                · obtain ⟨v, _, heq⟩ := List.mem_map.mp hv
                  rw [← heq]
                  simpa using tseitinZReduce_mul_vertex F B hreg hexp χ hr1 hr hr2 hcd v
                    (q := 1) (by simpa using hD3)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
                exact tseitinZReduce_zero F B χ r D
          | boolStep e =>
              exact False.elim (hst (.boolStep e) List.mem_cons_self e rfl)
          | lincomb a idx₁ b idx₂ =>
              dsimp only [pcEvalStep]
              have hget_z : ∀ k : Nat, tseitinZReduce F B χ r D (acc.getD k 0) = 0 := fun k => by
                by_cases hk : k < acc.length
                · rw [List.getD_eq_getElem _ _ hk]; exact (hacc _ (List.getElem_mem hk)).2
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
                  exact tseitinZReduce_zero F B χ r D
              rw [tseitinZReduce_add, tseitinZReduce_smul, tseitinZReduce_smul,
                hget_z idx₁, hget_z idx₂, smul_zero, smul_zero, add_zero]
          | mulVar idx e =>
              dsimp only [pcEvalStep] at hq_deg ⊢
              have hq_lt : (acc.getD idx 0).totalDegree < D :=
                totalDegree_lt_of_X_mul_le (by omega) hq_deg
              have hget_z : tseitinZReduce F B χ r D (acc.getD idx 0) = 0 := by
                by_cases hk : idx < acc.length
                · rw [List.getD_eq_getElem _ _ hk]; exact (hacc _ (List.getElem_mem hk)).2
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
                  exact tseitinZReduce_zero F B χ r D
              rw [tseitinZReduce_mul_X F B hexp χ hr hr2 hcd e hq_lt, hget_z, mul_zero,
                tseitinZReduce_zero]
  have hall_deg : ∀ p ∈ pcLines (tseitinZPolySys F B hreg χ) π.steps, p.totalDegree ≤ D := fun p hp =>
    le_trans ((foldl_max_le_unordered _ 0).2 (polyDeg p) (List.mem_map.mpr ⟨p, hp, rfl⟩)) hle
  have h1_mem : (1 : MvPolynomial (Fin (baseNumE B)) F) ∈
      pcLines (tseitinZPolySys F B hreg χ) π.steps :=
    List.mem_of_getLast? π.last_one
  have h1_z := hlines_zero π.steps [] hno_bool (fun _ h => by cases h) hall_deg 1 h1_mem
  rw [tseitinZReduce_one F B hexp χ hr2] at h1_z
  exact one_ne_zero h1_z

/-- **Tseitin `±1` Positivstellensatz Square-Nonnegativity (`tseitinZ_psatz_sq_nonneg`):**
for any `q : MvPolynomial (Fin (baseNumE B)) ℚ` with `2 * q.totalDegree ≤ D` (and `4 * C * D ≤ r ≤
M / 2`, `2 * r < M`), `0 ≤ (tseitinZReduce ℚ B χ r D (q ^ 2)).coeff 0`. -/
theorem tseitinZ_psatz_sq_nonneg {M C : Nat} (B : SimpleGraphSpec M)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (χ : Fin M → Bool)
    {r D : Nat} (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    {q : MvPolynomial (Fin (baseNumE B)) ℚ} (hq : 2 * q.totalDegree ≤ D) :
    0 ≤ (tseitinZReduce ℚ B χ r D (q ^ 2)).coeff 0 := by
  dsimp only [tseitinZReduce]
  rw [mlTseitinLift_coeff_zero]
  dsimp only [tseitinRedVec]
  rw [sq]
  have hml_mul : ∀ S : Finset (Fin (baseNumE B)),
      mlTseitinVec ℚ (q * q) S =
      ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) => S₁.card ≤ q.totalDegree),
        ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) => S₂.card ≤ q.totalDegree),
          if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0 := fun S => by
    rw [mlTseitinVec_mul]
    have hs2 : ∀ S₁ : Finset (Fin (baseNumE B)),
        (∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) => S₂.card ≤ q.totalDegree),
          if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0) =
        ∑ S₂ : Finset (Fin (baseNumE B)),
          if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0 := fun S₁ => by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun S₂ _ hnin => ?_
      have hml0 : mlTseitinVec ℚ q S₂ = 0 := by
        by_contra hnz
        exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mlTseitinVec_supp_deg hnz⟩)
      simp [hml0]
    refine Eq.symm ?_
    calc
      (∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) => S₁.card ≤ q.totalDegree),
          ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) => S₂.card ≤ q.totalDegree),
            if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0)
          = ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) => S₁.card ≤ q.totalDegree),
              ∑ S₂ : Finset (Fin (baseNumE B)),
                if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0 :=
            Finset.sum_congr rfl fun S₁ _ => hs2 S₁
      _ = ∑ S₁ : Finset (Fin (baseNumE B)), ∑ S₂ : Finset (Fin (baseNumE B)),
            if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0 := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun S₁ _ hnin => ?_
            have hml0 : mlTseitinVec ℚ q S₁ = 0 := by
              by_contra hnz
              exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mlTseitinVec_supp_deg hnz⟩)
            simp [hml0]
  have hrep0 : cosetRep B r D ∅ = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((cosetRep_spec r (Nat.zero_le D)).2.2))
  have hsum_swap : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
        S.card ≤ D ∧ cosetRep B r D S = ∅),
      mlTseitinVec ℚ (q * q) S * cosetSign ℚ χ (cosetU B r D S)) =
      ∑ T : Finset (Fin (baseNumE B)), (tseitinRedVec ℚ B χ r D q T) ^ 2 := by
    simp_rw [hml_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hs1_rw : ∀ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) =>
          S₁.card ≤ q.totalDegree),
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = ∅),
          ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
            S₂.card ≤ q.totalDegree),
            (if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0) *
              cosetSign ℚ χ (cosetU B r D S)) =
        ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
            S₂.card ≤ q.totalDegree),
          if cosetRep B r D S₁ = cosetRep B r D S₂ then
            (mlTseitinVec ℚ q S₁ * cosetSign ℚ χ (cosetU B r D S₁)) *
              (mlTseitinVec ℚ q S₂ * cosetSign ℚ χ (cosetU B r D S₂))
          else 0 := fun S₁ hS1 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ hS2 => ?_
      have h1d : S₁.card ≤ q.totalDegree := (Finset.mem_filter.mp hS1).2
      have h2d : S₂.card ≤ q.totalDegree := (Finset.mem_filter.mp hS2).2
      have h1D : S₁.card ≤ D := by omega
      have h2D : S₂.card ≤ D := by omega
      have hxD : (xorFinset S₁ S₂).card ≤ D := (xorFinset_card_le S₁ S₂).trans (by omega)
      have hite_rw : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = ∅),
          (if xorFinset S₁ S₂ = S then mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂ else 0) *
            cosetSign ℚ χ (cosetU B r D S)) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = ∅),
          if S = xorFinset S₁ S₂ then
            (mlTseitinVec ℚ q S₁ * mlTseitinVec ℚ q S₂) * cosetSign ℚ χ (cosetU B r D S)
          else 0 := by
        refine Finset.sum_congr rfl fun S _ => by
          by_cases he : S = xorFinset S₁ S₂
          · subst he; simp
          · simp [he, ne_comm.mp he]
      rw [hite_rw, Finset.sum_ite_eq']
      by_cases heq_rep : cosetRep B r D S₁ = cosetRep B r D S₂
      · have hu_sum : (xorFinset (cosetU B r D S₁) (cosetU B r D S₂)).card ≤ r := by
          have hxv := xorFinset_card_le (cosetU B r D S₁) (cosetU B r D S₂)
          have hb1 := cosetU_card_le hexp hr h1D; have hb2 := cosetU_card_le hexp hr h2D
          calc (xorFinset (cosetU B r D S₁) (cosetU B r D S₂)).card
              ≤ (cosetU B r D S₁).card + (cosetU B r D S₂).card := hxv
            _ ≤ 2 * C * D + 2 * C * D := Nat.add_le_add hb1 hb2
            _ = 4 * C * D := by ring
            _ ≤ r := hcd
        have hx_rep0 : cosetRep B r D (xorFinset S₁ S₂) = ∅ := by
          have hu1 := cosetU_spec r h1D
          have hu2 := cosetU_spec r h2D
          have hcut0 : CutEquiv B r D (xorFinset S₁ S₂) ∅ := by
            refine ⟨hxD, Nat.zero_le D, xorFinset (cosetU B r D S₁) (cosetU B r D S₂), hu_sum, ?_⟩
            rw [edgeCut_xorFinset, ← hu1.2, ← hu2.2, heq_rep]
            ext x; simp only [mem_xorFinset_iff]
            by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;>
              by_cases h3 : x ∈ cosetRep B r D S₂ <;> simp [h1, h2, h3]
          rw [cosetRep_eq_of_cutEquiv hexp hr hcd hcut0, hrep0]
        have hmem : xorFinset S₁ S₂ ∈ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = ∅) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD, hx_rep0⟩
        simp only [hmem, heq_rep, ↓reduceIte]
        have hu1 := cosetU_spec r h1D
        have hu2 := cosetU_spec r h2D
        have hux := cosetU_spec r hxD
        have heq_cut : edgeCut B (cosetU B r D (xorFinset S₁ S₂)) =
            edgeCut B (xorFinset (cosetU B r D S₁) (cosetU B r D S₂)) := by
          rw [edgeCut_xorFinset, ← hux.2, ← hu1.2, ← hu2.2, hx_rep0, heq_rep]
          ext x; simp only [mem_xorFinset_iff]
          by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;>
            by_cases h3 : x ∈ cosetRep B r D S₂ <;> simp [h1, h2, h3]
        have hu_eq := cutEquiv_unique_U hexp hr2 hux.1 hu_sum heq_cut
        rw [hu_eq, cosetSign_xorFinset]; ring
      · have hnin : xorFinset S₁ S₂ ∉ Finset.univ.filter (fun S : Finset (Fin (baseNumE B)) =>
            S.card ≤ D ∧ cosetRep B r D S = ∅) := fun hm => by
          have hrc := (Finset.mem_filter.mp hm).2.2
          have hux := cosetU_spec r hxD
          rw [hrc, xorFinset_empty_right] at hux
          have hcut12 : CutEquiv B r D S₁ S₂ := ⟨h1D, h2D, cosetU B r D (xorFinset S₁ S₂), hux.1, hux.2⟩
          exact heq_rep (cosetRep_eq_of_cutEquiv hexp hr hcd hcut12)
        simp [hnin, heq_rep]
    rw [Finset.sum_congr rfl hs1_rw]
    have hsq_sum : ∀ T : Finset (Fin (baseNumE B)),
        (tseitinRedVec ℚ B χ r D q T) ^ 2 =
        (∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) =>
            S₁.card ≤ q.totalDegree ∧ cosetRep B r D S₁ = T),
          mlTseitinVec ℚ q S₁ * cosetSign ℚ χ (cosetU B r D S₁)) *
        (∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
            S₂.card ≤ q.totalDegree ∧ cosetRep B r D S₂ = T),
          mlTseitinVec ℚ q S₂ * cosetSign ℚ χ (cosetU B r D S₂)) := fun T => by
      rw [sq]
      dsimp only [tseitinRedVec]
      congr 1 <;> refine (Finset.sum_subset (fun S hS => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hS).2.1 (by omega),
            (Finset.mem_filter.mp hS).2.2⟩) fun S hS hnin => ?_).symm <;>
        exact by
          have hml0 : mlTseitinVec ℚ q S = 0 := by
            by_contra hnz
            exact hnin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mlTseitinVec_supp_deg hnz,
              (Finset.mem_filter.mp hS).2.2⟩)
          simp [hml0]
    simp_rw [hsq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap1 : (∑ T : Finset (Fin (baseNumE B)),
        ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) =>
          S₁.card ≤ q.totalDegree ∧ cosetRep B r D S₁ = T),
        ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
          S₂.card ≤ q.totalDegree ∧ cosetRep B r D S₂ = T),
        mlTseitinVec ℚ q S₁ * cosetSign ℚ χ (cosetU B r D S₁) *
          (mlTseitinVec ℚ q S₂ * cosetSign ℚ χ (cosetU B r D S₂))) =
        ∑ S₁ ∈ Finset.univ.filter (fun S₁ : Finset (Fin (baseNumE B)) => S₁.card ≤ q.totalDegree),
          ∑ T : Finset (Fin (baseNumE B)),
            if cosetRep B r D S₁ = T then
              ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
                S₂.card ≤ q.totalDegree ∧ cosetRep B r D S₂ = T),
                (mlTseitinVec ℚ q S₁ * cosetSign ℚ χ (cosetU B r D S₁)) *
                  (mlTseitinVec ℚ q S₂ * cosetSign ℚ χ (cosetU B r D S₂))
            else 0 := by
      have hite_push : ∀ (P : Prop) [Decidable P] (g : Finset (Fin (baseNumE B)) → ℚ),
          (if P then ∑ a : Finset (Fin (baseNumE B)), g a else 0) = ∑ a, if P then g a else 0 :=
        fun P _ g => by by_cases h : P <;> simp [h]
      simp_rw [Finset.sum_filter, hite_push]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun T _ => by
        by_cases h1 : S₁.card ≤ q.totalDegree <;> by_cases h2 : cosetRep B r D S₁ = T <;>
          simp [h1, h2]
    rw [hswap1]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    have hT_eq : (∑ T : Finset (Fin (baseNumE B)),
        if cosetRep B r D S₁ = T then
          ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
            S₂.card ≤ q.totalDegree ∧ cosetRep B r D S₂ = T),
            (mlTseitinVec ℚ q S₁ * cosetSign ℚ χ (cosetU B r D S₁)) *
              (mlTseitinVec ℚ q S₂ * cosetSign ℚ χ (cosetU B r D S₂))
        else 0) =
        ∑ S₂ ∈ Finset.univ.filter (fun S₂ : Finset (Fin (baseNumE B)) =>
            S₂.card ≤ q.totalDegree ∧ cosetRep B r D S₂ = cosetRep B r D S₁),
          (mlTseitinVec ℚ q S₁ * cosetSign ℚ χ (cosetU B r D S₁)) *
            (mlTseitinVec ℚ q S₂ * cosetSign ℚ χ (cosetU B r D S₂)) := by
      rw [Finset.sum_ite_eq Finset.univ (cosetRep B r D S₁),
        ite_eq_left_iff.mpr fun h => False.elim (h (Finset.mem_univ _))]
    rw [hT_eq, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext S₂; simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, eq_comm]) fun _ _ => by ring
  rw [hsum_swap]
  exact Finset.sum_nonneg fun T _ => sq_nonneg _

/-- `{±1}` indicator polynomial `flipInd e b := (1 + sgn(b) * Y_e) / 2` over any field `(2 : F) ≠ 0`. -/
noncomputable def flipInd (F : Type) [Field F] {E : Nat} (e : Fin E) (b : Bool) :
    MvPolynomial (Fin E) F :=
  (1 + MvPolynomial.C (if b then (-1 : F) else 1) * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹)

private theorem flipInd_deg_le (F : Type) [Field F] {E : Nat} (e : Fin E) (b : Bool) :
    (flipInd F e b).totalDegree ≤ 1 := by
  dsimp only [flipInd]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact polyDeg_X_le (R := F) e

private theorem flipInd_add (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {E : Nat} (e : Fin E) :
    flipInd F e false + flipInd F e true = 1 := by
  dsimp only [flipInd]
  simp only [Bool.false_eq_true, ↓reduceIte, map_one, map_neg]
  have hmul : (1 + 1 * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹) +
      (1 + -1 * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹) =
      MvPolynomial.C (2 * (2 : F)⁻¹) := by
    rw [MvPolynomial.C_mul]; simp only [map_ofNat]; ring
  rw [hmul, mul_inv_cancel₀ h2, map_one]

private theorem flipInd_bool_ml (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {E : Nat} (e : Fin E) (b : Bool) :
    mlTseitinVec F (flipInd F e b ^ 2 - flipInd F e b) = 0 := by
  let s : F := if b then -1 else 1
  have hs2 : s * s = 1 := by cases b <;> simp [s]
  have h2i : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hid : flipInd F e b ^ 2 - flipInd F e b =
      MvPolynomial.C (((2 : F)⁻¹) ^ 2) * (MvPolynomial.X e ^ 2 - 1) := by
    dsimp only [flipInd]
    change ((1 + MvPolynomial.C s * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹)) ^ 2 -
        (1 + MvPolynomial.C s * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹) = _
    have hcalc : ((1 + MvPolynomial.C s * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹)) ^ 2 -
        (1 + MvPolynomial.C s * MvPolynomial.X e) * MvPolynomial.C ((2 : F)⁻¹) =
        MvPolynomial.C (((2 : F)⁻¹) ^ 2) * (MvPolynomial.C (s * s) * MvPolynomial.X e ^ 2 - 1) +
        MvPolynomial.C (s * (2 : F)⁻¹ * (2 * (2 : F)⁻¹ - 1)) * MvPolynomial.X e +
        MvPolynomial.C ((2 : F)⁻¹ * (2 * (2 : F)⁻¹ - 1)) := by
      simp only [map_mul, map_sub, map_one, map_pow, map_ofNat]; ring
    rw [hcalc, hs2, h2i, map_one, one_mul, sub_self, mul_zero, map_zero, zero_mul, add_zero,
      mul_zero, map_zero, add_zero]
  rw [hid, mlTseitinVec_mul_bool]

private theorem flipInd_mul_not_ml (F : Type) [Field F] {E : Nat} (e : Fin E) (b : Bool) :
    mlTseitinVec F (flipInd F e b * flipInd F e (!b)) = 0 := by
  have hid : flipInd F e b * flipInd F e (!b) =
      (-MvPolynomial.C (((2 : F)⁻¹) ^ 2)) * (MvPolynomial.X e ^ 2 - 1) := by
    dsimp only [flipInd]
    cases b <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
      · simp only [map_neg, map_one, map_pow]; ring
  rw [hid, mlTseitinVec_mul_bool]

/-- Ring homomorphism image of isomorphism variable `X_{x, y}` in `{±1}` Tseitin variables. -/
noncomputable def cfiVarImg (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (i : Fin (cfiNumV B * cfiNumV B)) : MvPolynomial (Fin (baseNumE B)) F :=
  let (x, y) := pairOfVar (cfiNumV B) i
  if hx : x.val < 4 * M then
    if hy : y.val < 4 * M then
      let vx : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
      let cx : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
      let vy : Fin M := ⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
      let cy : Fin 4 := ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩
      if vx = vy then
        flipInd F (incEdge3 B hreg vx ⟨0, by decide⟩)
          (cfiBit f₀ vx cx ⟨0, by decide⟩ ≠ cfiBit f₁ vy cy ⟨0, by decide⟩) *
        flipInd F (incEdge3 B hreg vx ⟨1, by decide⟩)
          (cfiBit f₀ vx cx ⟨1, by decide⟩ ≠ cfiBit f₁ vy cy ⟨1, by decide⟩)
      else 0
    else 0
  else
    if hy : y.val < 4 * M then 0
    else
      let ex : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
        have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
      let bx : Bool := decide ((x.val - 4 * M) % 2 = 1)
      let ey : Fin (baseNumE B) := ⟨(y.val - 4 * M) / 2, by
        have := y.isLt; dsimp only [cfiNumV] at this; omega⟩
      let by' : Bool := decide ((y.val - 4 * M) % 2 = 1)
      if ex = ey then flipInd F ex (bx ≠ by') else 0

private theorem cfiVarImg_deg_le (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (i : Fin (cfiNumV B * cfiNumV B)) :
    (cfiVarImg F B hreg f₀ f₁ i).totalDegree ≤ 2 := by
  dsimp only [cfiVarImg]
  split_ifs
  · exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (Nat.add_le_add (flipInd_deg_le F _ _) (flipInd_deg_le F _ _))
  · simp
  · simp
  · simp
  · exact le_trans (flipInd_deg_le F _ _) (by decide)
  · simp

/-- Exact `F`-algebra homomorphism `cfiToTseitinZHom` pulling unordered CFI (`graphIsoPolySys` and
`cfiColoredIsoPolySys`) back to `{±1}` Tseitin variables. -/
noncomputable def cfiToTseitinZHom (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool) :
    MvPolynomial (Fin (cfiNumV B * cfiNumV B)) F →ₐ[F] MvPolynomial (Fin (baseNumE B)) F :=
  MvPolynomial.aeval (cfiVarImg F B hreg f₀ f₁)

/-- `cfiToTseitinZHom` at most doubles total degree (`≤ 2 * deg p`). -/
theorem cfiToTseitinZHom_deg_le (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (p : MvPolynomial (Fin (cfiNumV B * cfiNumV B)) F) :
    (cfiToTseitinZHom F B hreg f₀ f₁ p).totalDegree ≤ 2 * p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_sum_le_unordered _ _ _ fun μ hμ => ?_
  rw [MvPolynomial.monomial_eq, map_mul]; dsimp only [cfiToTseitinZHom]
  rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  rw [Finsupp.prod]; simp_rw [map_pow]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hstep : ∑ i ∈ μ.support, (cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X i) ^ μ i).totalDegree ≤
      ∑ i ∈ μ.support, μ i * 2 := Finset.sum_le_sum fun i _ => by
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    dsimp only [cfiToTseitinZHom]; rw [MvPolynomial.aeval_X]
    exact Nat.mul_le_mul_left _ (cfiVarImg_deg_le F B hreg f₀ f₁ i)
  dsimp only [cfiToTseitinZHom] at hstep
  have hsum_deg := MvPolynomial.le_totalDegree hμ
  have hmul : (∑ i ∈ μ.support, μ i * 2) = 2 * (μ.sum fun _ k => k) := by
    rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _
  omega

private theorem cfiToTseitinZHom_color_zero (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    {x y : Fin (cfiNumV B)} (hc : cfiColor B x ≠ cfiColor B y) :
    cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y)) = 0 := by
  dsimp only [cfiToTseitinZHom]; rw [MvPolynomial.aeval_X]; dsimp only [cfiVarImg]
  rw [pairOfVar_isoVar]
  by_cases hx : x.val < 4 * M <;> by_cases hy : y.val < 4 * M
  · simp only [hx, hy, ↓reduceDIte]
    have hne : (⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) ≠
        ⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ := fun he => by
      apply hc; dsimp only [cfiColor]; simp only [hx, hy, ↓reduceIte]; exact congrArg Fin.val he
    simp [hne]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceDIte]
    have hne : (⟨(x.val - 4 * M) / 2, by
        have := x.isLt; dsimp only [cfiNumV] at this; omega⟩ : Fin (baseNumE B)) ≠
        ⟨(y.val - 4 * M) / 2, by
          have := y.isLt; dsimp only [cfiNumV] at this; omega⟩ := fun he => by
      apply hc; dsimp only [cfiColor]; simp only [hx, hy, ↓reduceIte]
      have hv := congrArg Fin.val he; dsimp only at hv; omega
    simp [hne]

private theorem cfiEdge_bit_decode {M : Nat} (B : SimpleGraphSpec M)
    (e : Fin (baseNumE B)) (b : Bool) :
    decide (((cfiEdge B e b).val - 4 * M) % 2 = 1) = b := by
  have hm : ∀ (m k : Nat) (b' : Bool),
      decide (((4 * m + 2 * k + if b' then 1 else 0) - 4 * m) % 2 = 1) = b' := fun m k b' => by
    cases b' <;> simp [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.mul_add_mod]
  dsimp only [cfiEdge]
  exact hm M e.val b

/-- `cfiToTseitinZHom` identically annihilates all CFI row-sum and column-sum axioms. -/
private theorem cfiVtx_var_img (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (v : Fin M) (c₁ c₂ : Fin 4) :
    cfiToTseitinZHom F B hreg f₀ f₁
      (MvPolynomial.X (isoVar (cfiNumV B) (cfiVtx B v c₁) (cfiVtx B v c₂))) =
      flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
        (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩) *
      flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
        (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩) := by
  dsimp only [cfiToTseitinZHom]; rw [MvPolynomial.aeval_X]; dsimp only [cfiVarImg]
  rw [pairOfVar_isoVar]
  have hx' : (cfiVtx B v c₁).val < 4 * M := by dsimp only [cfiVtx]; omega
  have hy' : (cfiVtx B v c₂).val < 4 * M := by dsimp only [cfiVtx]; omega
  simp only [hx', hy', ↓reduceDIte]
  have hv1 : (⟨(cfiVtx B v c₁).val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) = v :=
    Fin.ext (by dsimp only [cfiVtx]; omega)
  have hc1 : (⟨(cfiVtx B v c₁).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c₁ :=
    Fin.ext (by dsimp only [cfiVtx]; omega)
  have hv2 : (⟨(cfiVtx B v c₂).val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩ : Fin M) = v :=
    Fin.ext (by dsimp only [cfiVtx]; omega)
  have hc2 : (⟨(cfiVtx B v c₂).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c₂ :=
    Fin.ext (by dsimp only [cfiVtx]; omega)
  simp [hv1, hc1, hv2, hc2]

private theorem cfiEdge_var_img (F : Type) [Field F] {M : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (e : Fin (baseNumE B)) (b₁ b₂ : Bool) :
    cfiToTseitinZHom F B hreg f₀ f₁
      (MvPolynomial.X (isoVar (cfiNumV B) (cfiEdge B e b₁) (cfiEdge B e b₂))) =
      flipInd F e (b₁ ≠ b₂) := by
  dsimp only [cfiToTseitinZHom]; rw [MvPolynomial.aeval_X]; dsimp only [cfiVarImg]
  rw [pairOfVar_isoVar]
  have hx' : ¬ (cfiEdge B e b₁).val < 4 * M := by
    dsimp only [cfiEdge]; cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hy' : ¬ (cfiEdge B e b₂).val < 4 * M := by
    dsimp only [cfiEdge]; cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  simp only [hx', hy', ↓reduceDIte]
  have he1 : (⟨((cfiEdge B e b₁).val - 4 * M) / 2, by
      have := (cfiEdge B e b₁).isLt; dsimp only [cfiNumV] at this; omega⟩ : Fin (baseNumE B)) = e :=
    Fin.ext (by dsimp only [cfiEdge]; cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  have he2 : (⟨((cfiEdge B e b₂).val - 4 * M) / 2, by
      have := (cfiEdge B e b₂).isLt; dsimp only [cfiNumV] at this; omega⟩ : Fin (baseNumE B)) = e :=
    Fin.ext (by dsimp only [cfiEdge]; cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
  simp [he1, he2, cfiEdge_bit_decode]

private theorem tseitinZReduce_eq_zero_of_ml (F : Type) [CommRing F] {M : Nat}
    (B : SimpleGraphSpec M) (χ : Fin M → Bool) (r D : Nat)
    {p : MvPolynomial (Fin (baseNumE B)) F} (hp : mlTseitinVec F p = 0) :
    tseitinZReduce F B χ r D p = 0 := by
  dsimp only [tseitinZReduce, mlTseitinLift, tseitinRedVec]; rw [hp]; simp

private theorem mlTseitinVec_mul_zero_of_right (F : Type) [CommRing F] {E : Nat}
    (a b : MvPolynomial (Fin E) F) (hb : mlTseitinVec F b = 0) :
    mlTseitinVec F (a * b) = 0 := by
  funext S; rw [mlTseitinVec_mul]; simp [hb]

/-- `cfiToTseitinZHom` identically annihilates all CFI row-sum and column-sum axioms. -/
theorem cfiToTseitinZHom_row_col_zero (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {M : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool) :
    (∀ x : Fin (cfiNumV B), cfiToTseitinZHom F B hreg f₀ f₁
      ((∑ y : Fin (cfiNumV B), MvPolynomial.X (isoVar (cfiNumV B) x y)) - 1) = 0) ∧
    (∀ y : Fin (cfiNumV B), cfiToTseitinZHom F B hreg f₀ f₁
      ((∑ x : Fin (cfiNumV B), MvPolynomial.X (isoVar (cfiNumV B) x y)) - 1) = 0) := by
  have hvtx_sum : ∀ (v : Fin M) (c : Fin 4) (f₀' f₁' : Fin M → Bool),
      (∑ c' : Fin 4,
        flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
          (cfiBit f₀' v c ⟨0, by decide⟩ ≠ cfiBit f₁' v c' ⟨0, by decide⟩) *
        flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
          (cfiBit f₀' v c ⟨1, by decide⟩ ≠ cfiBit f₁' v c' ⟨1, by decide⟩)) = 1 := by
    intro v c f₀' f₁'
    let b0 := cfiBit f₀' v c ⟨0, by decide⟩
    let b1 := cfiBit f₀' v c ⟨1, by decide⟩
    have hcodeL : ∀ u0 u1 p1 p2 : Bool,
        (decide (u0 ≠ decide (((if xor u0 p1 then 1 else 0) +
            2 * (if xor u1 p2 then 1 else 0)) % 2 = 1)),
         decide (u1 ≠ decide (((if xor u0 p1 then 1 else 0) +
            2 * (if xor u1 p2 then 1 else 0)) / 2 = 1))) = (p1, p2) := by decide
    have hcodeR : ∀ (u0 u1 : Bool) (c' : Fin 4),
        (if xor u0 (decide (u0 ≠ decide (c'.val % 2 = 1))) then (1 : Nat) else 0) +
          2 * (if xor u1 (decide (u1 ≠ decide (c'.val / 2 = 1))) then 1 else 0) =
          c'.val := by decide
    let eFin : (Bool × Bool) ≃ Fin 4 :=
      { toFun := fun p => cfiCodeOfBits (xor b0 p.1) (xor b1 p.2)
        invFun := fun c' =>
          (decide (b0 ≠ cfiBit f₁' v c' ⟨0, by decide⟩),
           decide (b1 ≠ cfiBit f₁' v c' ⟨1, by decide⟩))
        left_inv := fun ⟨p1, p2⟩ => by dsimp only [cfiBit, cfiCodeOfBits]; exact hcodeL b0 b1 p1 p2
        right_inv := fun c' => Fin.ext (by dsimp only [cfiBit, cfiCodeOfBits]; exact hcodeR b0 b1 c') }
    refine (Fintype.sum_equiv eFin.symm _ (fun p : Bool × Bool =>
        flipInd F (incEdge3 B hreg v ⟨0, by decide⟩) p.1 *
        flipInd F (incEdge3 B hreg v ⟨1, by decide⟩) p.2) fun _ => rfl).trans ?_
    rw [Fintype.sum_prod_type]
    have h0 : ∀ p1 : Bool, (∑ p2 : Bool,
        flipInd F (incEdge3 B hreg v ⟨0, by decide⟩) p1 *
        flipInd F (incEdge3 B hreg v ⟨1, by decide⟩) p2) =
        flipInd F (incEdge3 B hreg v ⟨0, by decide⟩) p1 *
        (flipInd F (incEdge3 B hreg v ⟨1, by decide⟩) false +
          flipInd F (incEdge3 B hreg v ⟨1, by decide⟩) true) := fun p1 => by
      simp [Fintype.sum_bool, add_comm]; ring
    simp_rw [h0, flipInd_add F h2, mul_one, Fintype.sum_bool]
    rw [add_comm, flipInd_add F h2]
  have hedge_sum : ∀ (e : Fin (baseNumE B)) (b : Bool), (∑ b' : Bool, flipInd F e (b ≠ b')) = 1 :=
    fun e b => by rw [Fintype.sum_bool]; cases b <;> simp [flipInd_add F h2, add_comm]
  constructor
  · intro x; rw [map_sub, map_sum, map_one, sub_eq_zero]
    by_cases hx : x.val < 4 * M
    · let v : Fin M := ⟨x.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
      let c : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
      have hxd : x = cfiVtx B v c := cfiVtx_decode B x hx
      have hfilt : (∑ y : Fin (cfiNumV B),
          cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y))) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin (cfiNumV B) => cfiColor B y = v.val),
            cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : cfiColor B y = v.val
        · simp [hy]
        · have hne : cfiColor B x ≠ cfiColor B y := by rw [hxd, cfiColor_vtx]; exact fun h => hy h.symm
          simp [hy, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hne]
      rw [hfilt]
      refine (Finset.sum_bij (fun y _ => ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).trans (hvtx_sum v c f₀ f₁)
      · intro y₁ hy₁ y₂ hy₂ he
        obtain ⟨c₁, hc1⟩ := (cfiColor_eq_vtx_iff B v y₁).mp (Finset.mem_filter.mp hy₁).2
        obtain ⟨c₂, hc2⟩ := (cfiColor_eq_vtx_iff B v y₂).mp (Finset.mem_filter.mp hy₂).2
        have hv' := congrArg Fin.val he; subst hc1; subst hc2; dsimp only [cfiVtx] at hv'
        rw [Fin.ext (by omega : c₁.val = c₂.val)]
      · intro c' _; exact ⟨cfiVtx B v c', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cfiColor_vtx B v c'⟩, Fin.ext (by dsimp only [cfiVtx]; omega)⟩
      · intro y hy
        obtain ⟨c', rfl⟩ := (cfiColor_eq_vtx_iff B v y).mp (Finset.mem_filter.mp hy).2
        rw [show (⟨(cfiVtx B v c').val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c' from
          Fin.ext (by dsimp only [cfiVtx]; omega), hxd, cfiVtx_var_img]
    · let e : Fin (baseNumE B) := ⟨(x.val - 4 * M) / 2, by
        have := x.isLt; dsimp only [cfiNumV] at this; omega⟩
      let b : Bool := decide ((x.val - 4 * M) % 2 = 1)
      have hxd : x = cfiEdge B e b := cfiEdge_decode B x hx
      have hfilt : (∑ y : Fin (cfiNumV B),
          cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y))) =
          ∑ y ∈ Finset.univ.filter (fun y : Fin (cfiNumV B) => cfiColor B y = M + e.val),
            cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : cfiColor B y = M + e.val
        · simp [hy]
        · have hne : cfiColor B x ≠ cfiColor B y := by rw [hxd, cfiColor_edge]; exact fun h => hy h.symm
          simp [hy, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hne]
      rw [hfilt]
      refine (Finset.sum_bij (fun y _ => decide ((y.val - 4 * M) % 2 = 1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).trans (hedge_sum e b)
      · intro y₁ hy₁ y₂ hy₂ he
        obtain ⟨b₁, hb1⟩ := (cfiColor_eq_edge_iff B e y₁).mp (Finset.mem_filter.mp hy₁).2
        obtain ⟨b₂, hb2⟩ := (cfiColor_eq_edge_iff B e y₂).mp (Finset.mem_filter.mp hy₂).2
        subst hb1; subst hb2
        have h1 : decide (((cfiEdge B e b₁).val - 4 * M) % 2 = 1) = b₁ := cfiEdge_bit_decode B e b₁
        have h2' : decide (((cfiEdge B e b₂).val - 4 * M) % 2 = 1) = b₂ := cfiEdge_bit_decode B e b₂
        rw [h1, h2'] at he; rw [he]
      · intro b' _; exact ⟨cfiEdge B e b', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cfiColor_edge B e b'⟩, cfiEdge_bit_decode B e b'⟩
      · intro y hy
        obtain ⟨b', rfl⟩ := (cfiColor_eq_edge_iff B e y).mp (Finset.mem_filter.mp hy).2
        have hbb : decide (((cfiEdge B e b').val - 4 * M) % 2 = 1) = b' := cfiEdge_bit_decode B e b'
        rw [hbb, hxd, cfiEdge_var_img]
  · intro y; rw [map_sub, map_sum, map_one, sub_eq_zero]
    by_cases hy : y.val < 4 * M
    · let v : Fin M := ⟨y.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
      let c' : Fin 4 := ⟨y.val % 4, Nat.mod_lt _ (by decide)⟩
      have hyd : y = cfiVtx B v c' := cfiVtx_decode B y hy
      have hfilt : (∑ x : Fin (cfiNumV B),
          cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y))) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (cfiNumV B) => cfiColor B x = v.val),
            cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : cfiColor B x = v.val
        · simp [hx]
        · have hne : cfiColor B x ≠ cfiColor B y := by rw [hyd, cfiColor_vtx]; exact hx
          simp [hx, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hne]
      rw [hfilt]
      refine (Finset.sum_bij (fun x _ => ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).trans (hvtx_sum v c' f₁ f₀)
      · intro x₁ hx₁ x₂ hx₂ he
        obtain ⟨c₁, hc1⟩ := (cfiColor_eq_vtx_iff B v x₁).mp (Finset.mem_filter.mp hx₁).2
        obtain ⟨c₂, hc2⟩ := (cfiColor_eq_vtx_iff B v x₂).mp (Finset.mem_filter.mp hx₂).2
        have hv' := congrArg Fin.val he; subst hc1; subst hc2; dsimp only [cfiVtx] at hv'
        rw [Fin.ext (by omega : c₁.val = c₂.val)]
      · intro c _; exact ⟨cfiVtx B v c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cfiColor_vtx B v c⟩, Fin.ext (by dsimp only [cfiVtx]; omega)⟩
      · intro x hx
        obtain ⟨c, rfl⟩ := (cfiColor_eq_vtx_iff B v x).mp (Finset.mem_filter.mp hx).2
        rw [show (⟨(cfiVtx B v c).val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = c from
          Fin.ext (by dsimp only [cfiVtx]; omega), hyd, cfiVtx_var_img]; simp [ne_comm]
    · let e : Fin (baseNumE B) := ⟨(y.val - 4 * M) / 2, by
        have := y.isLt; dsimp only [cfiNumV] at this; omega⟩
      let b' : Bool := decide ((y.val - 4 * M) % 2 = 1)
      have hyd : y = cfiEdge B e b' := cfiEdge_decode B y hy
      have hfilt : (∑ x : Fin (cfiNumV B),
          cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y))) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (cfiNumV B) => cfiColor B x = M + e.val),
            cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X (isoVar (cfiNumV B) x y)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : cfiColor B x = M + e.val
        · simp [hx]
        · have hne : cfiColor B x ≠ cfiColor B y := by rw [hyd, cfiColor_edge]; exact hx
          simp [hx, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hne]
      rw [hfilt]
      refine (Finset.sum_bij (fun x _ => decide ((x.val - 4 * M) % 2 = 1))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_).trans (hedge_sum e b')
      · intro x₁ hx₁ x₂ hx₂ he
        obtain ⟨b₁, hb1⟩ := (cfiColor_eq_edge_iff B e x₁).mp (Finset.mem_filter.mp hx₁).2
        obtain ⟨b₂, hb2⟩ := (cfiColor_eq_edge_iff B e x₂).mp (Finset.mem_filter.mp hx₂).2
        subst hb1; subst hb2
        have h1 : decide (((cfiEdge B e b₁).val - 4 * M) % 2 = 1) = b₁ := cfiEdge_bit_decode B e b₁
        have h2' : decide (((cfiEdge B e b₂).val - 4 * M) % 2 = 1) = b₂ := cfiEdge_bit_decode B e b₂
        rw [h1, h2'] at he; rw [he]
      · intro b _; exact ⟨cfiEdge B e b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          cfiColor_edge B e b⟩, cfiEdge_bit_decode B e b⟩
      · intro x hx
        obtain ⟨b, rfl⟩ := (cfiColor_eq_edge_iff B e x).mp (Finset.mem_filter.mp hx).2
        have hbb : decide (((cfiEdge B e b).val - 4 * M) % 2 = 1) = b := cfiEdge_bit_decode B e b
        rw [hbb, hyd, cfiEdge_var_img]; simp [ne_comm]

/-- `cfiToTseitinZHom` maps `{0, 1}` Boolean constraints into the `{±1}` ideal (`mlTseitinVec = 0`). -/
theorem cfiToTseitinZHom_bool_ml (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {M : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3) (f₀ f₁ : Fin M → Bool)
    (i : Fin (cfiNumV B * cfiNumV B)) :
    mlTseitinVec F (cfiToTseitinZHom F B hreg f₀ f₁ (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 := by
  rw [map_sub, map_pow]; dsimp only [cfiToTseitinZHom]; rw [MvPolynomial.aeval_X]
  dsimp only [cfiVarImg]
  split_ifs
  · have hm : ∀ (e₀ e₁ : Fin (baseNumE B)) (b₀ b₁ : Bool),
        (flipInd F e₀ b₀ * flipInd F e₁ b₁) ^ 2 - flipInd F e₀ b₀ * flipInd F e₁ b₁ =
        (flipInd F e₀ b₀ ^ 2 - flipInd F e₀ b₀) * flipInd F e₁ b₁ ^ 2 +
          flipInd F e₀ b₀ * (flipInd F e₁ b₁ ^ 2 - flipInd F e₁ b₁) := fun e₀ e₁ b₀ b₁ => by ring
    rw [hm]
    have hsplit : ∀ (p q r s : MvPolynomial (Fin (baseNumE B)) F),
        mlTseitinVec F p = 0 → mlTseitinVec F s = 0 →
        mlTseitinVec F (p * q + r * s) = 0 := fun p q r s hp hs => by
      funext S; rw [map_add, Pi.add_apply, mlTseitinVec_mul, mlTseitinVec_mul]
      simp [hp, hs]
    exact hsplit _ _ _ _ (flipInd_bool_ml F h2 _ _) (flipInd_bool_ml F h2 _ _)
  · simp
  · simp
  · simp
  · exact flipInd_bool_ml F h2 _ _
  · simp

private theorem flipInd_triple_adj_decomp (F : Type) [Field F] {M : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (χ : Fin M → Bool) (v : Fin M) (d₀ d₁ d₂ : Bool)
    (hne : xor (xor d₀ d₁) d₂ ≠ χ v) :
    ∃ (q1 b0 b1 b2 : MvPolynomial (Fin (baseNumE B)) F),
      q1.totalDegree ≤ 1 ∧
      flipInd F (incEdge3 B hreg v (0 : Fin 3)) d₀ *
        flipInd F (incEdge3 B hreg v (1 : Fin 3)) d₁ *
        flipInd F (incEdge3 B hreg v (2 : Fin 3)) d₂ =
        q1 * tseitinVertexAx F B hreg χ v +
          b0 * (MvPolynomial.X (incEdge3 B hreg v (0 : Fin 3)) ^ 2 - 1) +
          b1 * (MvPolynomial.X (incEdge3 B hreg v (1 : Fin 3)) ^ 2 - 1) +
          b2 * (MvPolynomial.X (incEdge3 B hreg v (2 : Fin 3)) ^ 2 - 1) := by
  let e₀ := incEdge3 B hreg v (0 : Fin 3)
  let e₁ := incEdge3 B hreg v (1 : Fin 3)
  let e₂ := incEdge3 B hreg v (2 : Fin 3)
  let s₀ : F := if d₀ then -1 else 1
  let s₁ : F := if d₁ then -1 else 1
  let s₂ : F := if d₂ then -1 else 1
  let sv : F := if χ v then -1 else 1
  let inv2 : F := (2 : F)⁻¹
  have hs0 : s₀ * s₀ = 1 := by cases d₀ <;> simp [s₀]
  have hs1 : s₁ * s₁ = 1 := by cases d₁ <;> simp [s₁]
  have hs2 : s₂ * s₂ = 1 := by cases d₂ <;> simp [s₂]
  have hsv : sv * sv = 1 := by cases hcv : χ v <;> simp [sv, hcv]
  have hprod : s₀ * s₁ * s₂ = -sv := by
    cases hb0 : d₀ <;> cases hb1 : d₁ <;> cases hb2 : d₂ <;> cases hcv : χ v <;>
      simp [hb0, hb1, hb2, hcv] at hne <;> simp [s₀, s₁, s₂, sv, hb0, hb1, hb2, hcv]
  have h12 : s₁ * s₂ = -(s₀ * sv) := by
    calc s₁ * s₂ = (s₀ * s₀) * (s₁ * s₂) := by rw [hs0, one_mul]
      _ = s₀ * (s₀ * s₁ * s₂) := by ring
      _ = -(s₀ * sv) := by rw [hprod]; ring
  have h02 : s₀ * s₂ = -(s₁ * sv) := by
    calc s₀ * s₂ = (s₁ * s₁) * (s₀ * s₂) := by rw [hs1, one_mul]
      _ = s₁ * (s₀ * s₁ * s₂) := by ring
      _ = -(s₁ * sv) := by rw [hprod]; ring
  have h01 : s₀ * s₁ = -(s₂ * sv) := by
    calc s₀ * s₁ = (s₂ * s₂) * (s₀ * s₁) := by rw [hs2, one_mul]
      _ = s₂ * (s₀ * s₁ * s₂) := by ring
      _ = -(s₂ * sv) := by rw [hprod]; ring
  let q1 : MvPolynomial (Fin (baseNumE B)) F :=
    MvPolynomial.C (-sv * inv2 ^ 3) * (1 + MvPolynomial.C s₀ * MvPolynomial.X e₀ +
      MvPolynomial.C s₁ * MvPolynomial.X e₁ + MvPolynomial.C s₂ * MvPolynomial.X e₂)
  let b0 : MvPolynomial (Fin (baseNumE B)) F :=
    MvPolynomial.C (inv2 ^ 3 * s₀ * sv) * MvPolynomial.X e₁ * MvPolynomial.X e₂
  let b1 : MvPolynomial (Fin (baseNumE B)) F :=
    MvPolynomial.C (inv2 ^ 3 * s₁ * sv) * MvPolynomial.X e₀ * MvPolynomial.X e₂
  let b2 : MvPolynomial (Fin (baseNumE B)) F :=
    MvPolynomial.C (inv2 ^ 3 * s₂ * sv) * MvPolynomial.X e₀ * MvPolynomial.X e₁
  refine ⟨q1, b0, b1, b2, ?_, ?_⟩
  · dsimp only [q1]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]; exact polyDeg_X_le (R := F) _
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]; exact polyDeg_X_le (R := F) _
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact polyDeg_X_le (R := F) _
  · dsimp only [flipInd, tseitinVertexAx, q1, b0, b1, b2]
    rw [Fin.prod_univ_three]; dsimp only [e₀, e₁, e₂]
    have hinv_alg : MvPolynomial.C sv * MvPolynomial.C sv =
        (1 : MvPolynomial (Fin (baseNumE B)) F) := by
      rw [← map_mul, hsv, map_one]
    have hp_alg : (MvPolynomial.C s₀ * MvPolynomial.C s₁ * MvPolynomial.C s₂ :
        MvPolynomial (Fin (baseNumE B)) F) = -MvPolynomial.C sv := by
      rw [← map_mul, ← map_mul, hprod, map_neg]
    have h12_alg : (MvPolynomial.C s₁ * MvPolynomial.C s₂ :
        MvPolynomial (Fin (baseNumE B)) F) = -(MvPolynomial.C s₀ * MvPolynomial.C sv) := by
      rw [← map_mul, h12, map_neg, map_mul]
    have h02_alg : (MvPolynomial.C s₀ * MvPolynomial.C s₂ :
        MvPolynomial (Fin (baseNumE B)) F) = -(MvPolynomial.C s₁ * MvPolynomial.C sv) := by
      rw [← map_mul, h02, map_neg, map_mul]
    have h01_alg : (MvPolynomial.C s₀ * MvPolynomial.C s₁ :
        MvPolynomial (Fin (baseNumE B)) F) = -(MvPolynomial.C s₂ * MvPolynomial.C sv) := by
      rw [← map_mul, h01, map_neg, map_mul]
    simp only [map_mul, map_neg, map_pow]
    calc
      ((1 + MvPolynomial.C s₀ * MvPolynomial.X e₀) * MvPolynomial.C inv2) *
          ((1 + MvPolynomial.C s₁ * MvPolynomial.X e₁) * MvPolynomial.C inv2) *
          ((1 + MvPolynomial.C s₂ * MvPolynomial.X e₂) * MvPolynomial.C inv2)
          = MvPolynomial.C inv2 ^ 3 * (1 + MvPolynomial.C s₀ * MvPolynomial.X e₀ +
              MvPolynomial.C s₁ * MvPolynomial.X e₁ + MvPolynomial.C s₂ * MvPolynomial.X e₂ +
              (MvPolynomial.C s₀ * MvPolynomial.C s₁) * (MvPolynomial.X e₀ * MvPolynomial.X e₁) +
              (MvPolynomial.C s₀ * MvPolynomial.C s₂) * (MvPolynomial.X e₀ * MvPolynomial.X e₂) +
              (MvPolynomial.C s₁ * MvPolynomial.C s₂) * (MvPolynomial.X e₁ * MvPolynomial.X e₂) +
              (MvPolynomial.C s₀ * MvPolynomial.C s₁ * MvPolynomial.C s₂) *
                (MvPolynomial.X e₀ * MvPolynomial.X e₁ * MvPolynomial.X e₂)) := by ring
      _ = MvPolynomial.C inv2 ^ 3 * ((MvPolynomial.C sv * MvPolynomial.C sv) *
              (1 + MvPolynomial.C s₀ * MvPolynomial.X e₀ +
                MvPolynomial.C s₁ * MvPolynomial.X e₁ + MvPolynomial.C s₂ * MvPolynomial.X e₂) +
              (-(MvPolynomial.C s₂ * MvPolynomial.C sv)) * (MvPolynomial.X e₀ * MvPolynomial.X e₁) +
              (-(MvPolynomial.C s₁ * MvPolynomial.C sv)) * (MvPolynomial.X e₀ * MvPolynomial.X e₂) +
              (-(MvPolynomial.C s₀ * MvPolynomial.C sv)) * (MvPolynomial.X e₁ * MvPolynomial.X e₂) +
              (-MvPolynomial.C sv) * (MvPolynomial.X e₀ * MvPolynomial.X e₁ * MvPolynomial.X e₂)) := by
            rw [hinv_alg, one_mul, hp_alg, h01_alg, h02_alg, h12_alg]
      _ = _ := by ring

private theorem cfiToTseitinZHom_adjAx_vtx_edge (F : Type) [Field F] {M C r D : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C)
    (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (f₀ f₁ : Fin M → Bool) (x₁ x₂ y₁ y₂ : Fin (cfiNumV B))
    (hx1 : x₁.val < 4 * M) (hx2 : ¬ x₂.val < 4 * M)
    (hne : (cfiGraph B hreg f₀).adj x₁ x₂ ≠ (cfiGraph B hreg f₁).adj y₁ y₂)
    {a : MvPolynomial (Fin (baseNumE B)) F} (ha : a.totalDegree + 4 ≤ D) :
    tseitinZReduce F B (fun v => decide (f₀ v ≠ f₁ v)) r D
      (a * cfiToTseitinZHom F B hreg f₀ f₁
        (MvPolynomial.X (isoVar (cfiNumV B) x₁ y₁) *
          MvPolynomial.X (isoVar (cfiNumV B) x₂ y₂))) = 0 := by
  by_cases hc1 : cfiColor B x₁ = cfiColor B y₁
  · by_cases hc2 : cfiColor B x₂ = cfiColor B y₂
    · let v : Fin M := ⟨x₁.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
      let c₁ : Fin 4 := ⟨x₁.val % 4, Nat.mod_lt _ (by decide)⟩
      have hx1_eq : x₁ = cfiVtx B v c₁ := cfiVtx_decode B x₁ hx1
      obtain ⟨c₂, hy1_eq⟩ := (cfiColor_eq_vtx_iff B v y₁).mp (by
        rw [← hc1, hx1_eq, cfiColor_vtx])
      let e : Fin (baseNumE B) := ⟨(x₂.val - 4 * M) / 2, by
        have := x₂.isLt; dsimp only [cfiNumV] at this; omega⟩
      let b₁ : Bool := decide ((x₂.val - 4 * M) % 2 = 1)
      have hx2_eq : x₂ = cfiEdge B e b₁ := cfiEdge_decode B x₂ hx2
      obtain ⟨b₂, hy2_eq⟩ := (cfiColor_eq_edge_iff B e y₂).mp (by
        rw [← hc2, hx2_eq, cfiColor_edge])
      rw [hx1_eq, hy1_eq, hx2_eq, hy2_eq] at hne ⊢
      rw [cfiGraph_adj_vtx_edge, cfiGraph_adj_vtx_edge] at hne
      dsimp only [cfiVtxEdgeAdj] at hne
      cases hidx : incEdgeIdx B hreg v e with
      | none => simp [hidx] at hne
      | some t =>
          simp only [hidx] at hne
          have he_t := incEdge3_of_incEdgeIdx B hreg hidx
          rw [map_mul, cfiVtx_var_img, cfiEdge_var_img]
          have hml_zero : ∀ p : MvPolynomial (Fin (baseNumE B)) F, mlTseitinVec F p = 0 →
              tseitinZReduce F B (fun v => decide (f₀ v ≠ f₁ v)) r D (a * p) = 0 := fun p hp =>
            tseitinZReduce_eq_zero_of_ml F B _ r D (mlTseitinVec_mul_zero_of_right F a p hp)
          have hnot_rule : ∀ a0 a1 u1 u2 : Bool,
              decide (a0 = u1) ≠ decide (a1 = u2) → decide (u1 ≠ u2) = !(decide (a0 ≠ a1)) := by decide
          have h01_xor : ∀ u0 u1 u2 w : Bool, xor (xor u0 u1) u2 = w → xor u0 u1 = xor u2 w := by decide
          have h4_xor : ∀ a0 c0 a1 c1 : Bool,
              xor (decide (a0 ≠ c0)) (decide (a1 ≠ c1)) = xor (xor a0 a1) (xor c0 c1) := by decide
          have hxor_rule : ∀ a2 c2 b1' b2' f0v f1v : Bool,
              decide (a2 = b1') ≠ decide (c2 = b2') →
              xor (xor (xor a2 f0v) (xor c2 f1v)) (decide (b1' ≠ b2')) ≠ decide (f0v ≠ f1v) := by decide
          fin_cases t
          · rw [← he_t]
            have hne0 : decide (cfiBit f₀ v c₁ ⟨0, by decide⟩ = b₁) ≠
                decide (cfiBit f₁ v c₂ ⟨0, by decide⟩ = b₂) := by simpa using hne
            have hnot := hnot_rule _ _ _ _ hne0
            rw [hnot]
            refine hml_zero _ ?_
            rw [show (flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩) *
                flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                  (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩)) *
                flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                  (!(cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩)) =
                flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                  (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩) *
                (flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                  (decide (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩)) *
                  flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                    (!(decide (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩)))) by ring]
            exact mlTseitinVec_mul_zero_of_right F _ _ (flipInd_mul_not_ml F _ _)
          · rw [← he_t]
            have hne1 : decide (cfiBit f₀ v c₁ ⟨1, by decide⟩ = b₁) ≠
                decide (cfiBit f₁ v c₂ ⟨1, by decide⟩ = b₂) := by simpa using hne
            have hnot := hnot_rule _ _ _ _ hne1
            rw [hnot]
            refine hml_zero _ ?_
            rw [show (flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩) *
                flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                  (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩)) *
                flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                  (!(cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩)) =
                flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                  (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩) *
                (flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                  (decide (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩)) *
                  flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                    (!(decide (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩)))) by ring]
            exact mlTseitinVec_mul_zero_of_right F _ _ (flipInd_mul_not_ml F _ _)
          · rw [← he_t]
            let d₀ := decide (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩)
            let d₁ := decide (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩)
            let d₂ := decide (b₁ ≠ b₂)
            have hne2 : decide (cfiBit f₀ v c₁ ⟨2, by decide⟩ = b₁) ≠
                decide (cfiBit f₁ v c₂ ⟨2, by decide⟩ = b₂) := by simpa using hne
            have hdiff : xor (xor d₀ d₁) d₂ ≠ decide (f₀ v ≠ f₁ v) := by
              have hb0 := h01_xor _ _ _ _ (cfiBit_xor_eq f₀ v c₁)
              have hb1 := h01_xor _ _ _ _ (cfiBit_xor_eq f₁ v c₂)
              dsimp only [d₀, d₁, d₂]
              rw [h4_xor, hb0, hb1]
              exact hxor_rule _ _ b₁ b₂ _ _ hne2
            obtain ⟨q1, b0, b1, b2, hq1_deg, hdec⟩ :=
              flipInd_triple_adj_decomp F B hreg (fun v => decide (f₀ v ≠ f₁ v)) v d₀ d₁ d₂ hdiff
            have hdec' : flipInd F (incEdge3 B hreg v ⟨0, by decide⟩)
                  (cfiBit f₀ v c₁ ⟨0, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨0, by decide⟩) *
                flipInd F (incEdge3 B hreg v ⟨1, by decide⟩)
                  (cfiBit f₀ v c₁ ⟨1, by decide⟩ ≠ cfiBit f₁ v c₂ ⟨1, by decide⟩) *
                flipInd F (incEdge3 B hreg v ⟨2, by decide⟩) (b₁ ≠ b₂) =
                q1 * tseitinVertexAx F B hreg (fun v => decide (f₀ v ≠ f₁ v)) v +
                  b0 * (MvPolynomial.X (incEdge3 B hreg v ⟨0, by decide⟩) ^ 2 - 1) +
                  b1 * (MvPolynomial.X (incEdge3 B hreg v ⟨1, by decide⟩) ^ 2 - 1) +
                  b2 * (MvPolynomial.X (incEdge3 B hreg v ⟨2, by decide⟩) ^ 2 - 1) := by
              simpa [d₀, d₁, d₂] using hdec
            rw [hdec', mul_add, mul_add, mul_add, tseitinZReduce_add, tseitinZReduce_add,
              tseitinZReduce_add, ← mul_assoc a q1 _, ← mul_assoc a b0 _, ← mul_assoc a b1 _,
              ← mul_assoc a b2 _]
            rw [tseitinZReduce_mul_vertex F B hreg hexp _ hr1 hr hr2 hcd v
                (le_trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul a q1) 3)
                  (by omega)),
              tseitinZReduce_mul_bool, tseitinZReduce_mul_bool, tseitinZReduce_mul_bool,
              add_zero, add_zero, add_zero]
    · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc2, mul_zero, mul_zero,
        tseitinZReduce_zero]
  · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc1, zero_mul, mul_zero,
      tseitinZReduce_zero]

/-- `tseitinZReduce` annihilates multiples of pulled-back CFI adjacency-conflict axioms. -/
theorem cfiToTseitinZHom_adjAx_zero (F : Type) [Field F] {M C r D : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C)
    (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (f₀ f₁ : Fin M → Bool) (x₁ x₂ y₁ y₂ : Fin (cfiNumV B))
    (hne : (cfiGraph B hreg f₀).adj x₁ x₂ ≠ (cfiGraph B hreg f₁).adj y₁ y₂)
    {a : MvPolynomial (Fin (baseNumE B)) F} (ha : a.totalDegree + 4 ≤ D) :
    tseitinZReduce F B (fun v => decide (f₀ v ≠ f₁ v)) r D
      (a * cfiToTseitinZHom F B hreg f₀ f₁
        (MvPolynomial.X (isoVar (cfiNumV B) x₁ y₁) *
          MvPolynomial.X (isoVar (cfiNumV B) x₂ y₂))) = 0 := by
  by_cases hx1 : x₁.val < 4 * M
  · by_cases hx2 : x₂.val < 4 * M
    · by_cases hc1 : cfiColor B x₁ = cfiColor B y₁
      · by_cases hc2 : cfiColor B x₂ = cfiColor B y₂
        · let v₁ : Fin M := ⟨x₁.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          let c₁ : Fin 4 := ⟨x₁.val % 4, Nat.mod_lt _ (by decide)⟩
          let v₂ : Fin M := ⟨x₂.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
          let c₂ : Fin 4 := ⟨x₂.val % 4, Nat.mod_lt _ (by decide)⟩
          have hx1e : x₁ = cfiVtx B v₁ c₁ := cfiVtx_decode B x₁ hx1
          have hx2e : x₂ = cfiVtx B v₂ c₂ := cfiVtx_decode B x₂ hx2
          obtain ⟨cy1, hy1e⟩ := (cfiColor_eq_vtx_iff B v₁ y₁).mp (by rw [← hc1, hx1e, cfiColor_vtx])
          obtain ⟨cy2, hy2e⟩ := (cfiColor_eq_vtx_iff B v₂ y₂).mp (by rw [← hc2, hx2e, cfiColor_vtx])
          rw [hx1e, hx2e, hy1e, hy2e, cfiGraph_adj_vtx_vtx, cfiGraph_adj_vtx_vtx] at hne
          exact False.elim (hne rfl)
        · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc2, mul_zero, mul_zero,
            tseitinZReduce_zero]
      · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc1, zero_mul, mul_zero,
          tseitinZReduce_zero]
    · exact cfiToTseitinZHom_adjAx_vtx_edge F B hreg hexp hr1 hr hr2 hcd f₀ f₁ x₁ x₂ y₁ y₂
        hx1 hx2 hne ha
  · by_cases hx2 : x₂.val < 4 * M
    · have hswap : (MvPolynomial.X (isoVar (cfiNumV B) x₁ y₁) : MvPolynomial _ F) *
          MvPolynomial.X (isoVar (cfiNumV B) x₂ y₂) =
          MvPolynomial.X (isoVar (cfiNumV B) x₂ y₂) *
          MvPolynomial.X (isoVar (cfiNumV B) x₁ y₁) := mul_comm _ _
      have hne' : (cfiGraph B hreg f₀).adj x₂ x₁ ≠ (cfiGraph B hreg f₁).adj y₂ y₁ := by
        rw [(cfiGraph B hreg f₀).symm x₂ x₁, (cfiGraph B hreg f₁).symm y₂ y₁]; exact hne
      rw [hswap]
      exact cfiToTseitinZHom_adjAx_vtx_edge F B hreg hexp hr1 hr hr2 hcd f₀ f₁ x₂ x₁ y₂ y₁
        hx2 hx1 hne' ha
    · by_cases hc1 : cfiColor B x₁ = cfiColor B y₁
      · by_cases hc2 : cfiColor B x₂ = cfiColor B y₂
        · let e₁ : Fin (baseNumE B) := ⟨(x₁.val - 4 * M) / 2, by
            have := x₁.isLt; dsimp only [cfiNumV] at this; omega⟩
          let b₁ : Bool := decide ((x₁.val - 4 * M) % 2 = 1)
          let e₂ : Fin (baseNumE B) := ⟨(x₂.val - 4 * M) / 2, by
            have := x₂.isLt; dsimp only [cfiNumV] at this; omega⟩
          let b₂ : Bool := decide ((x₂.val - 4 * M) % 2 = 1)
          have hx1e : x₁ = cfiEdge B e₁ b₁ := cfiEdge_decode B x₁ hx1
          have hx2e : x₂ = cfiEdge B e₂ b₂ := cfiEdge_decode B x₂ hx2
          obtain ⟨by1, hy1e⟩ := (cfiColor_eq_edge_iff B e₁ y₁).mp (by rw [← hc1, hx1e, cfiColor_edge])
          obtain ⟨by2, hy2e⟩ := (cfiColor_eq_edge_iff B e₂ y₂).mp (by rw [← hc2, hx2e, cfiColor_edge])
          rw [hx1e, hx2e, hy1e, hy2e] at hne ⊢
          rw [cfiGraph_adj_edge_edge, cfiGraph_adj_edge_edge] at hne
          have heq : e₁ = e₂ := by
            by_contra he
            simp [he] at hne
          clear_value e₁ e₂; subst heq
          have hnot_rule : ∀ u₁ u₂ v₁ v₂ : Bool,
              (true && decide (u₁ ≠ u₂)) ≠ (true && decide (v₁ ≠ v₂)) →
              decide (u₂ ≠ v₂) = !(decide (u₁ ≠ v₁)) := by decide
          have hnot : decide (b₂ ≠ by2) = !(decide (b₁ ≠ by1)) :=
            hnot_rule b₁ b₂ by1 by2 (by simpa using hne)
          rw [map_mul, cfiEdge_var_img, cfiEdge_var_img, hnot]
          exact tseitinZReduce_eq_zero_of_ml F B _ r D
            (mlTseitinVec_mul_zero_of_right F a _ (flipInd_mul_not_ml F e₁ _))
        · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc2, mul_zero, mul_zero,
            tseitinZReduce_zero]
      · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc1, zero_mul, mul_zero,
          tseitinZReduce_zero]

private theorem cfiToTseitinZHom_uniq_ml (F : Type) [Field F] {M : Nat}
    (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (f₀ f₁ : Fin M → Bool) (x₁ x₂ y₁ y₂ : Fin (cfiNumV B))
    (hne : (x₁ = x₂ ∧ y₁ ≠ y₂) ∨ (y₁ = y₂ ∧ x₁ ≠ x₂)) :
    mlTseitinVec F (cfiToTseitinZHom F B hreg f₀ f₁
      (MvPolynomial.X (isoVar (cfiNumV B) x₁ y₁) *
        MvPolynomial.X (isoVar (cfiNumV B) x₂ y₂))) = 0 := by
  have hkill_b : ∀ (e : Fin (baseNumE B)) (p q : Bool), p ≠ q →
      mlTseitinVec F (flipInd F e p * flipInd F e q) = 0 := fun e p q hpq => by
    have hq : q = !p := by cases p <;> cases q <;> simp_all
    subst hq; exact flipInd_mul_not_ml F e p
  by_cases hc1 : cfiColor B x₁ = cfiColor B y₁
  · by_cases hc2 : cfiColor B x₂ = cfiColor B y₂
    · have hcx : cfiColor B x₁ = cfiColor B x₂ := by
        rcases hne with ⟨rfl, _⟩ | ⟨hy, _⟩; exact rfl; exact hc1.trans (hy ▸ hc2.symm)
      by_cases hx1 : x₁.val < 4 * M
      · let v : Fin M := ⟨x₁.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)⟩
        let c₁ : Fin 4 := ⟨x₁.val % 4, Nat.mod_lt _ (by decide)⟩
        have hx1e : x₁ = cfiVtx B v c₁ := cfiVtx_decode B x₁ hx1
        obtain ⟨c₂, hx2e⟩ := (cfiColor_eq_vtx_iff B v x₂).mp (by rw [← hcx, hx1e, cfiColor_vtx])
        obtain ⟨cy1, hy1e⟩ := (cfiColor_eq_vtx_iff B v y₁).mp (by rw [← hc1, hx1e, cfiColor_vtx])
        obtain ⟨cy2, hy2e⟩ := (cfiColor_eq_vtx_iff B v y₂).mp (by rw [← hc2, ← hcx, hx1e, cfiColor_vtx])
        rw [hx1e, hx2e, hy1e, hy2e] at hne ⊢
        have hinj : ∀ a b : Fin 4, cfiVtx B v a = cfiVtx B v b → a = b := fun a b hab =>
          Fin.ext (by have hv := congrArg Fin.val hab; dsimp only [cfiVtx] at hv; omega)
        have hne_c : (c₁ = c₂ ∧ cy1 ≠ cy2) ∨ (cy1 = cy2 ∧ c₁ ≠ c₂) := by
          rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hinj _ _ h1, fun h => h2 (congrArg (cfiVtx B v) h)⟩
          · exact Or.inr ⟨hinj _ _ h1, fun h => h2 (congrArg (cfiVtx B v) h)⟩
        have hbits : ∀ a₁ a₂ b₁ b₂ : Fin 4, ((a₁ = a₂ ∧ b₁ ≠ b₂) ∨ (b₁ = b₂ ∧ a₁ ≠ a₂)) →
            xor (decide (a₁.val % 2 = 1)) (decide (b₁.val % 2 = 1)) ≠
              xor (decide (a₂.val % 2 = 1)) (decide (b₂.val % 2 = 1)) ∨
            xor (decide (a₁.val / 2 = 1)) (decide (b₁.val / 2 = 1)) ≠
              xor (decide (a₂.val / 2 = 1)) (decide (b₂.val / 2 = 1)) := by decide
        have h2k0 : ∀ (e₀ e₁ : Fin (baseNumE B)) (p₀ p₁ q₀ q₁ : Bool), p₀ ≠ q₀ →
            mlTseitinVec F ((flipInd F e₀ p₀ * flipInd F e₁ p₁) *
              (flipInd F e₀ q₀ * flipInd F e₁ q₁)) = 0 := fun e₀ e₁ p₀ p₁ q₀ q₁ hpq => by
          rw [show (flipInd F e₀ p₀ * flipInd F e₁ p₁) * (flipInd F e₀ q₀ * flipInd F e₁ q₁) =
            (flipInd F e₁ p₁ * flipInd F e₁ q₁) * (flipInd F e₀ p₀ * flipInd F e₀ q₀) by ring]
          exact mlTseitinVec_mul_zero_of_right F _ _ (hkill_b e₀ p₀ q₀ hpq)
        have h2k1 : ∀ (e₀ e₁ : Fin (baseNumE B)) (p₀ p₁ q₀ q₁ : Bool), p₁ ≠ q₁ →
            mlTseitinVec F ((flipInd F e₀ p₀ * flipInd F e₁ p₁) *
              (flipInd F e₀ q₀ * flipInd F e₁ q₁)) = 0 := fun e₀ e₁ p₀ p₁ q₀ q₁ hpq => by
          rw [show (flipInd F e₀ p₀ * flipInd F e₁ p₁) * (flipInd F e₀ q₀ * flipInd F e₁ q₁) =
            (flipInd F e₀ p₀ * flipInd F e₀ q₀) * (flipInd F e₁ p₁ * flipInd F e₁ q₁) by ring]
          exact mlTseitinVec_mul_zero_of_right F _ _ (hkill_b e₁ p₁ q₁ hpq)
        have hc0 : ∀ (f : Fin M → Bool) (v : Fin M) (c : Fin 4),
            cfiBit f v c ⟨0, by decide⟩ = decide (c.val % 2 = 1) := fun _ _ _ => rfl
        have hc1 : ∀ (f : Fin M → Bool) (v : Fin M) (c : Fin 4),
            cfiBit f v c ⟨1, by decide⟩ = decide (c.val / 2 = 1) := fun _ _ _ => rfl
        have hfb : ∀ (e : Fin (baseNumE B)) (u w : Bool),
            flipInd F e (u ≠ w) = flipInd F e (xor u w) := fun e u w => by
          cases u <;> cases w <;> simp
        rw [map_mul, cfiVtx_var_img, cfiVtx_var_img, hc0, hc0, hc0, hc0, hc1, hc1, hc1, hc1,
          hfb, hfb, hfb, hfb]
        rcases hbits c₁ c₂ cy1 cy2 hne_c with hb0 | hb1
        · exact h2k0 _ _ _ _ _ _ hb0
        · exact h2k1 _ _ _ _ _ _ hb1
      · let e : Fin (baseNumE B) := ⟨(x₁.val - 4 * M) / 2, by
          have := x₁.isLt; dsimp only [cfiNumV] at this; omega⟩
        let b₁ : Bool := decide ((x₁.val - 4 * M) % 2 = 1)
        have hx1e : x₁ = cfiEdge B e b₁ := cfiEdge_decode B x₁ hx1
        obtain ⟨b₂, hx2e⟩ := (cfiColor_eq_edge_iff B e x₂).mp (by rw [← hcx, hx1e, cfiColor_edge])
        obtain ⟨by1, hy1e⟩ := (cfiColor_eq_edge_iff B e y₁).mp (by rw [← hc1, hx1e, cfiColor_edge])
        obtain ⟨by2, hy2e⟩ := (cfiColor_eq_edge_iff B e y₂).mp (by rw [← hc2, ← hcx, hx1e, cfiColor_edge])
        rw [hx1e, hx2e, hy1e, hy2e] at hne ⊢
        have hinj : ∀ a b : Bool, cfiEdge B e a = cfiEdge B e b → a = b := fun a b hab => by
          have hv := congrArg Fin.val hab; dsimp only [cfiEdge] at hv
          cases a <;> cases b <;> simp_all
        have hne_b : (b₁ = b₂ ∧ by1 ≠ by2) ∨ (by1 = by2 ∧ b₁ ≠ b₂) := by
          rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hinj _ _ h1, fun h => h2 (congrArg (cfiEdge B e) h)⟩
          · exact Or.inr ⟨hinj _ _ h1, fun h => h2 (congrArg (cfiEdge B e) h)⟩
        have hed : ∀ u₁ u₂ v₁ v₂ : Bool, ((u₁ = u₂ ∧ v₁ ≠ v₂) ∨ (v₁ = v₂ ∧ u₁ ≠ u₂)) →
            decide (u₁ ≠ v₁) ≠ decide (u₂ ≠ v₂) := by decide
        have hnot : decide (b₁ ≠ by1) ≠ decide (b₂ ≠ by2) := hed b₁ b₂ by1 by2 hne_b
        rw [map_mul, cfiEdge_var_img, cfiEdge_var_img]
        exact hkill_b e _ _ (by simpa [decide_eq_true_eq] using hnot)
    · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc2, mul_zero, map_zero]
  · rw [map_mul, cfiToTseitinZHom_color_zero F B hreg f₀ f₁ hc1, zero_mul, map_zero]

/-- Rational Positivstellensatz (`Psatz` / `SoS` + ideal) refutation of a multivariate polynomial
system `sys` over `{0, 1}^N`. -/
structure CFIUnorderedPsatzProof {N : Nat} (sys : List (MvPolynomial (Fin N) ℚ)) where
  axPolys : List (MvPolynomial (Fin N) ℚ)
  boolPolys : Fin N → MvPolynomial (Fin N) ℚ
  sqPolys : List (MvPolynomial (Fin N) ℚ)
  axLen : axPolys.length = sys.length
  deg : Nat
  ax_deg_le : ∀ j : Fin sys.length,
    axPolys[j.val]'(by rw [axLen]; exact j.isLt) = 0 ∨ sys[j.val] = 0 ∨
      (axPolys[j.val]'(by rw [axLen]; exact j.isLt)).totalDegree + sys[j.val].totalDegree ≤ deg
  bool_deg_le : ∀ i : Fin N,
    boolPolys i = 0 ∨ (boolPolys i).totalDegree + 2 ≤ deg
  sq_deg_le : ∀ q ∈ sqPolys, 2 * q.totalDegree ≤ deg
  sum_eq_neg_one :
    (∑ j : Fin sys.length, axPolys[j.val]'(by rw [axLen]; exact j.isLt) * sys[j.val]) +
      (∑ i : Fin N, boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) +
      (sqPolys.map fun q => q ^ 2).sum = -1

/-- Every `AlgNSRefutation ℚ sys` embeds cleanly into `CFIUnorderedPsatzProof sys` (negating
coefficients with `sqPolys := []`). -/
noncomputable def algNS_to_cfiUnorderedPsatz {N : Nat} {sys : List (MvPolynomial (Fin N) ℚ)}
    (π : AlgNSRefutation ℚ sys) : CFIUnorderedPsatzProof sys where
  axPolys := π.axPolys.map (- ·)
  boolPolys := fun i => -π.boolPolys i
  sqPolys := []
  axLen := by simp [π.axLen]
  deg := π.deg
  ax_deg_le := fun j => by
    by_cases h0 : π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0
    · left; simp [h0]
    · by_cases hs0 : sys[j.val] = 0
      · exact Or.inr (Or.inl hs0)
      · right; right; simp only [List.getElem_map]
        dsimp only [AlgNSRefutation.deg]
        refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
        split_ifs with hbad
        · rcases hbad with h1 | h2 <;> contradiction
        · rw [show (-π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)).totalDegree =
              (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)).totalDegree from polyDeg_neg _]
          exact le_rfl
  bool_deg_le := fun i => by
    by_cases h0 : π.boolPolys i = 0
    · left; simp [h0]
    · right
      dsimp only [AlgNSRefutation.deg]
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ i))
      split_ifs
      rw [show (-π.boolPolys i).totalDegree = (π.boolPolys i).totalDegree from polyDeg_neg _]
      exact le_rfl
  sq_deg_le := fun _ h => by cases h
  sum_eq_neg_one := by
    simp only [List.getElem_map, List.map_nil, List.sum_nil, add_zero, neg_mul,
      Finset.sum_neg_distrib, ← neg_add]
    exact congrArg (- ·) π.sum_eq_one

private theorem mem_cfiColoredIsoPolySys_reduce (F : Type) [Field F] (h2 : (2 : F) ≠ 0)
    {M C r D : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C)
    (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (f₀ f₁ : Fin M → Bool) {ax : MvPolynomial (Fin (cfiNumV B * cfiNumV B)) F}
    (hax : ax ∈ cfiColoredIsoPolySys F B hreg f₀ f₁)
    {a : MvPolynomial (Fin (baseNumE B)) F} (ha : a.totalDegree + 4 ≤ D) :
    tseitinZReduce F B (fun v => decide (f₀ v ≠ f₁ v)) r D
      (a * cfiToTseitinZHom F B hreg f₀ f₁ ax) = 0 := by
  rcases List.mem_append.mp hax with hg | hc
  · rcases List.mem_append.mp hg with h1234 | hadj
    · rcases List.mem_append.mp h1234 with h123 | hcolU
      · rcases List.mem_append.mp h123 with h12 | hrowU
        · rcases List.mem_append.mp h12 with hrow | hcol
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hrow
            rw [(cfiToTseitinZHom_row_col_zero F h2 B hreg f₀ f₁).1 x, mul_zero,
              tseitinZReduce_zero]
          · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hcol
            rw [(cfiToTseitinZHom_row_col_zero F h2 B hreg f₀ f₁).2 y, mul_zero,
              tseitinZReduce_zero]
        · obtain ⟨u, _, hm1⟩ := List.mem_flatMap.mp hrowU
          obtain ⟨v₁, _, hm2⟩ := List.mem_flatMap.mp hm1
          obtain ⟨v₂, hv2, rfl⟩ := List.mem_map.mp hm2
          exact tseitinZReduce_eq_zero_of_ml F B _ r D (mlTseitinVec_mul_zero_of_right F a _
            (cfiToTseitinZHom_uniq_ml F B hreg f₀ f₁ u u v₁ v₂
              (Or.inl ⟨rfl, of_decide_eq_true (List.mem_filter.mp hv2).2⟩)))
      · obtain ⟨u₁, _, hm1⟩ := List.mem_flatMap.mp hcolU
        obtain ⟨u₂, hu2, hm2⟩ := List.mem_flatMap.mp hm1
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hm2
        exact tseitinZReduce_eq_zero_of_ml F B _ r D (mlTseitinVec_mul_zero_of_right F a _
          (cfiToTseitinZHom_uniq_ml F B hreg f₀ f₁ u₁ u₂ v v
            (Or.inr ⟨rfl, of_decide_eq_true (List.mem_filter.mp hu2).2⟩)))
    · obtain ⟨x₁, _, hm1⟩ := List.mem_flatMap.mp hadj
      obtain ⟨x₂, _, hm2⟩ := List.mem_flatMap.mp hm1
      obtain ⟨y₁, _, hm3⟩ := List.mem_flatMap.mp hm2
      obtain ⟨y₂, hy2, rfl⟩ := List.mem_map.mp hm3
      exact cfiToTseitinZHom_adjAx_zero F B hreg hexp hr1 hr hr2 hcd f₀ f₁ x₁ x₂ y₁ y₂
        (of_decide_eq_true (List.mem_filter.mp hy2).2) ha
  · obtain ⟨x, _, hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    rw [cfiToTseitinZHom_color_zero F B hreg f₀ f₁ (of_decide_eq_true (List.mem_filter.mp hy).2),
      mul_zero, tseitinZReduce_zero]

/-- **Berkholz–Grohe Unordered CFI `Ω(n)` `PC_F` Lower Bound (`(2 : F) ≠ 0`):**
for every `n ≥ 21600` (`N = cfiNumV (explicitCubicExpander n) ≤ 182 * n`, `d = n / 7200 ≥ 3`),
and every field `F` with `(2 : F) ≠ 0`, EVERY `PCProof F` refuting either the unlabeled
`graphIsoPolySys F (cfiExpanderGraph0 n _) (cfiExpanderGraph1 n _)` OR the base-colored
`cfiColoredIsoPolySys F (explicitCubicExpander n) ...` requires degree strictly `> d`. -/
private theorem cfi_unordered_pc_lb_aux (F : Type) [Field F] (h2 : (2 : F) ≠ 0)
    {M C d r D : Nat} (B : SimpleGraphSpec M) (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (f₀ f₁ : Fin M → Bool)
    (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (hd1 : 1 ≤ d) (hD : 2 * d + 4 ≤ D)
    (sys : List (MvPolynomial (Fin (cfiNumV B * cfiNumV B)) F))
    (hsub : ∀ ax ∈ sys, ax ∈ cfiColoredIsoPolySys F B hreg f₀ f₁)
    (π : PCProof F sys) : d < π.deg := by
  by_contra hle; push Not at hle
  let χ := fun v => decide (f₀ v ≠ f₁ v)
  have hlines_zero : ∀ (steps : List (PCStep F (cfiNumV B * cfiNumV B)))
      (acc : List (MvPolynomial (Fin (cfiNumV B * cfiNumV B)) F)),
      (∀ p ∈ acc, p.totalDegree ≤ d ∧
        tseitinZReduce F B χ r D (cfiToTseitinZHom F B hreg f₀ f₁ p) = 0) →
      (∀ p ∈ pcLinesAux sys acc steps, p.totalDegree ≤ d) →
      ∀ p ∈ pcLinesAux sys acc steps,
        tseitinZReduce F B χ r D (cfiToTseitinZHom F B hreg f₀ f₁ p) = 0 := by
    intro steps
    induction steps with
    | nil => intro acc hacc _ p hp; exact (hacc p hp).2
    | cons st rest ih =>
        intro acc hacc hdeg p hp
        dsimp only [pcLinesAux] at hp hdeg
        refine ih (acc ++ [pcEvalStep sys acc st]) ?_ hdeg p hp
        intro q hq
        rcases List.mem_append.mp hq with hqa | hqs
        · exact hacc q hqa
        · obtain rfl := List.mem_singleton.mp hqs
          have hq_deg : (pcEvalStep sys acc st).totalDegree ≤ d :=
            hdeg _ (pcLinesAux_prefix_mem sys (acc ++ [pcEvalStep sys acc st]) rest
              (pcEvalStep sys acc st) (List.mem_append_right _ (List.mem_singleton_self _)))
          refine ⟨hq_deg, ?_⟩
          cases st with
          | axiomStep j =>
              dsimp only [pcEvalStep]
              by_cases hj : j < sys.length
              · rw [List.getD_eq_getElem _ _ hj]
                have hm := mem_cfiColoredIsoPolySys_reduce F h2 B hreg hexp hr1 hr hr2 hcd f₀ f₁
                  (hsub _ (List.getElem_mem hj)) (a := 1) (by simp only [MvPolynomial.totalDegree_one, zero_add]; omega)
                rwa [one_mul] at hm
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj), map_zero]; exact tseitinZReduce_zero F B χ r D
          | boolStep i =>
              dsimp only [pcEvalStep, tseitinZReduce, mlTseitinLift, tseitinRedVec]
              rw [cfiToTseitinZHom_bool_ml F h2 B hreg f₀ f₁ i]; simp
          | lincomb a idx₁ b idx₂ =>
              dsimp only [pcEvalStep]
              have hget_z : ∀ k : Nat,
                  tseitinZReduce F B χ r D (cfiToTseitinZHom F B hreg f₀ f₁ (acc.getD k 0)) = 0 := fun k => by
                by_cases hk : k < acc.length
                · rw [List.getD_eq_getElem _ _ hk]; exact (hacc _ (List.getElem_mem hk)).2
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk), map_zero]; exact tseitinZReduce_zero F B χ r D
              rw [map_add, map_smul, map_smul, tseitinZReduce_add, tseitinZReduce_smul,
                tseitinZReduce_smul, hget_z idx₁, hget_z idx₂, smul_zero, smul_zero, add_zero]
          | mulVar idx i =>
              dsimp only [pcEvalStep] at hq_deg ⊢
              have hq_lt : (acc.getD idx 0).totalDegree < d := totalDegree_lt_of_X_mul_le hd1 hq_deg
              have hget_z :
                  tseitinZReduce F B χ r D (cfiToTseitinZHom F B hreg f₀ f₁ (acc.getD idx 0)) = 0 := by
                by_cases hk : idx < acc.length
                · rw [List.getD_eq_getElem _ _ hk]; exact (hacc _ (List.getElem_mem hk)).2
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk), map_zero]; exact tseitinZReduce_zero F B χ r D
              have hdeg2 : (cfiToTseitinZHom F B hreg f₀ f₁ (acc.getD idx 0)).totalDegree + 2 ≤ D := by
                have hcd_deg := cfiToTseitinZHom_deg_le F B hreg f₀ f₁ (acc.getD idx 0); omega
              rw [map_mul, tseitinZReduce_mul_poly_deg2 F B hexp χ hr hr2 hcd
                (by dsimp only [cfiToTseitinZHom]; rw [MvPolynomial.aeval_X]; exact cfiVarImg_deg_le F B hreg f₀ f₁ i)
                hdeg2, hget_z, mul_zero, tseitinZReduce_zero]
  have hall_deg : ∀ p ∈ pcLines sys π.steps, p.totalDegree ≤ d := fun p hp =>
    le_trans ((foldl_max_le_unordered _ 0).2 (polyDeg p) (List.mem_map.mpr ⟨p, hp, rfl⟩)) hle
  have h1_mem : (1 : MvPolynomial (Fin (cfiNumV B * cfiNumV B)) F) ∈ pcLines sys π.steps :=
    List.mem_of_getLast? π.last_one
  have h1_z := hlines_zero π.steps [] (fun _ h => by cases h) hall_deg 1 h1_mem
  rw [map_one, tseitinZReduce_one F B hexp χ hr2] at h1_z
  exact one_ne_zero h1_z

/-- **Berkholz–Grohe Unordered CFI `Ω(n)` `PC_F` Lower Bound (`(2 : F) ≠ 0`):**
for every `n ≥ 21600`, every `PCProof F` refuting either unlabeled `graphIsoPolySys` or
`cfiColoredIsoPolySys` on `(cfiExpanderGraph0 n, cfiExpanderGraph1 n)` requires degree `> n / 7200`. -/
theorem cfi_unordered_pc_linear_lb (F : Type) [Field F] (h2 : (2 : F) ≠ 0)
    (n : Nat) (hn : 21600 ≤ n) :
    let B := explicitCubicExpander n
    let hreg := cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega))
    let f₀ := allFalseCharge (cubicNumV (explicitMGTGraph n))
    let f₁ := deltaCharge (explicitCubicOrigin n (by omega))
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    let d := n / 7200
    3 ≤ d ∧ cfiNumV B ≤ 182 * n ∧ cfiNumV B ≤ 1747200 * d ∧
    (∀ π : PCProof F (graphIsoPolySys F G₀ G₁), d < π.deg) ∧
    (∀ π : PCProof F (cfiColoredIsoPolySys F B hreg f₀ f₁), d < π.deg) := by
  intro B hreg f₀ f₁ G₀ G₁ d
  have hM6 : 6 * n ≤ cubicNumV (explicitMGTGraph n) := explicitCubicExpander_numV_ge n (by omega)
  have hexp : IsGraphEdgeExpander B (cubicNumV (explicitMGTGraph n) / 2) 900 :=
    explicitCubicExpander_isEdgeExpander n (by omega)
  let M := cubicNumV (explicitMGTGraph n)
  let r := M / 2 - 1
  let D := 2 * d + 4
  have hgen := fun sys hsub π => cfi_unordered_pc_lb_aux F h2 B hreg hexp f₀ f₁
    (r := r) (D := D) (by dsimp only [r, M]; omega) (Nat.sub_le _ _)
    (by dsimp only [r, M]; omega) (by dsimp only [D, d, r, M]; omega)
    (by dsimp only [d]; omega) le_rfl sys hsub π
  refine ⟨by dsimp only [d]; omega, cfiExpander_numV_le n (by omega), ?_, ?_, ?_⟩
  · have := cfiExpander_numV_le n (by omega); dsimp only [d, B]; omega
  · exact hgen (graphIsoPolySys F G₀ G₁) (fun ax hax => List.mem_append_left _ hax)
  · exact hgen (cfiColoredIsoPolySys F B hreg f₀ f₁) (fun _ h => h)

private theorem cfi_unordered_sos_lb_aux {M C d r D : Nat} (B : SimpleGraphSpec M)
    (hreg : ∀ v : Fin M, (nbrs B v).length = 3)
    (hexp : IsGraphEdgeExpander B (M / 2) C) (f₀ f₁ : Fin M → Bool)
    (hr1 : 1 ≤ r) (hr : r ≤ M / 2) (hr2 : 2 * r < M) (hcd : 4 * C * D ≤ r)
    (hD : 2 * d + 4 ≤ D) (sys : List (MvPolynomial (Fin (cfiNumV B * cfiNumV B)) ℚ))
    (hsub : ∀ ax ∈ sys, ax ∈ cfiColoredIsoPolySys ℚ B hreg f₀ f₁)
    (π : CFIUnorderedPsatzProof sys) : d < π.deg := by
  by_contra hle; push Not at hle
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  let χ := fun v => decide (f₀ v ≠ f₁ v)
  let L : MvPolynomial (Fin (baseNumE B)) ℚ → ℚ := fun p => (tseitinZReduce ℚ B χ r D p).coeff 0
  have hL_add : ∀ p q, L (p + q) = L p + L q := fun p q => by
    dsimp only [L]; rw [tseitinZReduce_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hL_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → MvPolynomial (Fin (baseNumE B)) ℚ),
      L (∑ i ∈ s, g i) = ∑ i ∈ s, L (g i) := fun s g => by
    dsimp only [L]; rw [tseitinZReduce_sum, MvPolynomial.coeff_sum]
  have hL_list_sum : ∀ xs : List (MvPolynomial (Fin (baseNumE B)) ℚ), L xs.sum = (xs.map L).sum := fun xs => by
    induction xs with
    | nil => simp [L, tseitinZReduce_zero]
    | cons a rest ih => rw [List.sum_cons, hL_add, ih, List.map_cons, List.sum_cons]
  have hax0 : (∑ j : Fin sys.length, L (cfiToTseitinZHom ℚ B hreg f₀ f₁
      ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * sys[j.val]))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only [L]
    rcases π.ax_deg_le j with h0 | hs0 | hd
    · rw [h0, zero_mul, show cfiToTseitinZHom ℚ B hreg f₀ f₁ 0 = 0 by simp,
        tseitinZReduce_zero]; simp
    · rw [hs0, mul_zero, show cfiToTseitinZHom ℚ B hreg f₀ f₁ 0 = 0 by simp,
        tseitinZReduce_zero]; simp
    · rw [map_mul, mem_cfiColoredIsoPolySys_reduce ℚ h2q B hreg hexp hr1 hr hr2 hcd f₀ f₁
        (hsub _ (List.getElem_mem j.isLt)) (by
          have ha_deg := cfiToTseitinZHom_deg_le ℚ B hreg f₀ f₁
            (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))
          omega)]; simp
  have hbool0 : (∑ i : Fin (cfiNumV B * cfiNumV B), L (cfiToTseitinZHom ℚ B hreg f₀ f₁
      (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only [L]; rw [map_mul]
    rw [tseitinZReduce_eq_zero_of_ml ℚ B χ r D (mlTseitinVec_mul_zero_of_right ℚ _ _
      (cfiToTseitinZHom_bool_ml ℚ h2q B hreg f₀ f₁ i))]; simp
  have hsq_nonneg : 0 ≤ ((π.sqPolys.map fun q => q ^ 2).map (L ∘ cfiToTseitinZHom ℚ B hreg f₀ f₁)).sum := by
    rw [List.map_map]; refine List.sum_nonneg ?_; intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    dsimp only [Function.comp_def, L]; rw [map_pow]
    refine tseitinZ_psatz_sq_nonneg B hexp χ hr hr2 hcd ?_
    have hq_deg := π.sq_deg_le q hq; have hhd := cfiToTseitinZHom_deg_le ℚ B hreg f₀ f₁ q; omega
  have hhom := congrArg (cfiToTseitinZHom ℚ B hreg f₀ f₁) π.sum_eq_neg_one
  rw [map_add, map_add, map_sum, map_sum, map_list_sum] at hhom
  have hL_eq := congrArg L hhom
  have hev_lhs : L ((∑ j : Fin sys.length,
      cfiToTseitinZHom ℚ B hreg f₀ f₁ (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) * sys[j.val])) +
      (∑ i : Fin (cfiNumV B * cfiNumV B), cfiToTseitinZHom ℚ B hreg f₀ f₁
        (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) +
      ((π.sqPolys.map fun q => q ^ 2).map (cfiToTseitinZHom ℚ B hreg f₀ f₁)).sum) =
      ((π.sqPolys.map fun q => q ^ 2).map (L ∘ cfiToTseitinZHom ℚ B hreg f₀ f₁)).sum := by
    rw [hL_add, hL_add, hL_sum, hL_sum, hax0, hbool0, zero_add, zero_add, hL_list_sum, List.map_map]
  have hneg1 : L (cfiToTseitinZHom ℚ B hreg f₀ f₁ (-1)) = -1 := by
    dsimp only [L]
    rw [map_neg, map_one, ← neg_one_smul ℚ (1 : MvPolynomial (Fin (baseNumE B)) ℚ),
      tseitinZReduce_smul, tseitinZReduce_one ℚ B hexp χ hr2]; simp
  rw [hev_lhs, hneg1] at hL_eq; linarith

/-- **Unordered CFI `Ω(n)` Rational `SoS`/`Psatz` Degree Lower Bound (`cfi_unordered_sos_psatz_linear_lb`):**
for every `n ≥ 21600` (`d = n / 7200 ≥ 3`), every `CFIUnorderedPsatzProof` (and in particular every
`AlgNSRefutation ℚ`) of either `graphIsoPolySys ℚ G₀ G₁` or `cfiColoredIsoPolySys ℚ B hreg f₀ f₁`
requires degree strictly `> d`. -/
theorem cfi_unordered_sos_psatz_linear_lb (n : Nat) (hn : 21600 ≤ n) :
    let B := explicitCubicExpander n
    let hreg := cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega))
    let f₀ := allFalseCharge (cubicNumV (explicitMGTGraph n))
    let f₁ := deltaCharge (explicitCubicOrigin n (by omega))
    let G₀ := cfiExpanderGraph0 n (by omega)
    let G₁ := cfiExpanderGraph1 n (by omega)
    let d := n / 7200
    3 ≤ d ∧ cfiNumV B ≤ 1747200 * d ∧
    (∀ π : CFIUnorderedPsatzProof (graphIsoPolySys ℚ G₀ G₁), d < π.deg) ∧
    (∀ π : CFIUnorderedPsatzProof (cfiColoredIsoPolySys ℚ B hreg f₀ f₁), d < π.deg) := by
  intro B hreg f₀ f₁ G₀ G₁ d
  have hM6 : 6 * n ≤ cubicNumV (explicitMGTGraph n) := explicitCubicExpander_numV_ge n (by omega)
  have hexp : IsGraphEdgeExpander B (cubicNumV (explicitMGTGraph n) / 2) 900 :=
    explicitCubicExpander_isEdgeExpander n (by omega)
  let M := cubicNumV (explicitMGTGraph n)
  let r := M / 2 - 1
  let D := 2 * d + 4
  have hgen := fun sys hsub π => cfi_unordered_sos_lb_aux B hreg hexp f₀ f₁
    (r := r) (D := D) (by dsimp only [r, M]; omega) (Nat.sub_le _ _)
    (by dsimp only [r, M]; omega) (by dsimp only [D, d, r, M]; omega) le_rfl sys hsub π
  refine ⟨by dsimp only [d]; omega, ?_, ?_, ?_⟩
  · have := cfiExpander_numV_le n (by omega); dsimp only [d, B]; omega
  · exact hgen (graphIsoPolySys ℚ G₀ G₁) (fun ax hax => List.mem_append_left _ hax)
  · exact hgen (cfiColoredIsoPolySys ℚ B hreg f₀ f₁) (fun _ h => h)

end UnorderedCFIPCSosLB

/-! ## Section 2: Equivariant `SoS`, Flag-`SoS` Non-Completeness, & Proof-Symmetry Grand Atlas -/

section EquivariantSoSAndProofSymmetryAtlas

open PNP.SpechtSymmetryAdaptedSoSCore
open PNP.GraphDensityNonSoSAndBRSTCore
open PNP.IPSSymmetricPolynomialReductionCore
open PNP.ExpanderSoSLowerBounds
open PNP.SymmetryProofComplexityAtlas
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis
open PNP.PigeonholeTreeResolution (CNF)
open PNP.SheraliAdamsCore (SAProof)
open PNP.SumOfSquaresCoreAndDuality (SoSProof SoSPseudoExpectation)
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)

open scoped BigOperators Matrix Kronecker

/-- **Unconditional Core Equivariant `SoS` & Proof-Symmetry Synthesis (Zero Peano Axioms):**
aggregates all four equivariant `SoS`/symmetry pillars together with Section 1's unordered CFI
lower bounds and the live constructive/symmetry/expander bridge theorems (`0` Peano hypotheses). -/
structure EquivariantSoSUnconditionalCore : Prop where
  sos_reynolds_and_wedderburn :
    (∀ {n D : Nat} {cnf : CNF n} (G : FiniteCNFVarGroup cnf)
      (E : SoSPseudoExpectation D cnf),
      IsInvariantPseudoExpectation G.elems (symmetrizeSoSPseudo G E)) ∧
    (∀ {n D : Nat} {cnf : CNF n} (_G : FiniteCNFVarGroup cnf)
      (_E : SoSPseudoExpectation D cnf) (π : SoSProof cnf), π.degree ≤ D → False) ∧
    (∀ {N K : Nat} (P : Fin K → Matrix (Fin N) (Fin N) ℚ)
      (M : Matrix (Fin N) (Fin N) ℚ),
      OrthoIdempotentDecomp N K P → M.IsSymm → (∀ k, M * P k = P k * M) →
      (M = ∑ k : Fin K, P k * M * P k) ∧
      (∀ k : Fin K, (P k * M * P k).IsSymm) ∧
      (PSDMatrix N M ↔ ∀ k : Fin K, PSDMatrix N (P k * M * P k))) ∧
    (∀ {m d : Nat}, 0 < d → ∀ A : Matrix (Fin m) (Fin m) ℚ,
      PSDMatrixProd m d (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℚ)) ↔ PSDMatrix m A) ∧
    (∀ a b : ℚ, PSDMatrix 3 (s3Degree1Gram a b) ↔ 0 ≤ a + 2 * b ∧ 0 ≤ a - b)
  specht_stabilization_and_witness :
    (∀ (n t : Nat), 2 * t ≤ n →
      Nonempty (SmallTailPartition t ≃ { μ : YoungPartition n // μ.tailWeight ≤ t })) ∧
    (∀ {n d : Nat}, 0 < d → n < 2 * d → ∀ A B : Finset (Fin n),
      A.card = d → B.card = d → (A ∩ B).Nonempty) ∧
    ((partitionsOf 3).map (fun μ => μ.spechtDim) = [1, 2, 1] ∧
      ((partitionsOf 3).map (fun μ => μ.spechtDim ^ 2)).sum = Nat.factorial 3 ∧
      (partitionsOf 4).map (fun μ => μ.spechtDim) = [1, 3, 2, 3, 1] ∧
      ((partitionsOf 4).map (fun μ => μ.spechtDim ^ 2)).sum = Nat.factorial 4) ∧
    (((partitionsOf 4).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 5 ∧
      ((partitionsOf 5).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 7 ∧
      ((partitionsOf 8).filter (fun μ => decide (μ.tailWeight ≤ 4))).length = 12 ∧
      ((List.range 5).map (fun k => (partitionsOf k).length)).sum = 12)
  flag_sos_h2_gluing_obstruction :
    InOnePlusSoSSoS
      (fun {_N} W => homDensity (edgePath 2) W - (homDensity k2Graph W) ^ 2) ∧
    (∀ (k : Nat), 1 ≤ k →
      (∃ (isTheta : Fin (2 * k + 1) → Bool) (side : Fin (2 * k + 1) → Fin 2)
        (swap : Fin (2 * k + 1) → Fin (2 * k + 1)),
        Nonempty (IsNontrivialH2Gluing (edgePath (2 * k)) isTheta side swap)) ∧
      (∀ (isTheta : Fin (2 * k + 2) → Bool) (side : Fin (2 * k + 2) → Fin 2)
        (swap : Fin (2 * k + 2) → Fin (2 * k + 2)),
        ¬ IsNontrivialH2Gluing (edgePath (2 * k + 1)) isTheta side swap) ∧
      (∀ lam : ℚ, ¬ InOnePlusSoSSoS (fun {_N} W =>
        lam * homDensity (edgePath (2 * k + 1)) W - (homDensity k2Graph W) ^ (2 * k + 1)))) ∧
    ((∀ (isTheta : Fin 10 → Bool) (side : Fin 10 → Fin 2) (swap : Fin 10 → Fin 10),
        ¬ IsNontrivialH2Gluing k55MinusC10 isTheta side swap) ∧
      ∀ lam : ℚ, ¬ InOnePlusSoSSoS (fun {_N} W =>
        lam * homDensity k55MinusC10 W - (homDensity k2Graph W) ^ 15)) ∧
    (∀ (s : Nat) (x₀ x₁ z : ℚ) (y : Fin s → ℚ),
      let v : Fin (s + 3) → ℚ := fun i =>
        if hi0 : i.val = 0 then x₀
        else if hi1 : i.val = 1 then x₁
        else if his : i.val < s + 2 then y ⟨i.val - 2, by omega⟩
        else z
      0 ≤ ∑ i : Fin (s + 3), ∑ j : Fin (s + 3),
        (p3Dual3Edge (p3DualGlued3Edge s i j) : ℚ) * v i * v j) ∧
    (p3Dual3Edge .p3 - p3Dual3Edge .threeK2 = -1 ∧
      p3Dual3Edge .k13 = 8 ∧
      p3Dual3Edge .p2PlusK2 = 2 ∧
      p3Dual3Edge .c3 = 0 ∧
      (List.finRange 5).all (fun i =>
        (List.finRange 5).all fun j =>
          let dot := (List.finRange 4).foldl (fun acc r =>
            acc + p3DualCholeskyEntry r i * p3DualCholeskyEntry r j) 0
          decide (p3Dual3Edge (p3DualGlued3Edge 2 i j) = dot)) = true)
  kwl_mon_pc_and_colored_collapse :
    (∀ {n : Nat} (G H : SimpleGraphSpec n) (k : Nat),
      KWLIndistinguishable G H k ↔ ¬ ∃ π : MonPCProof G H, π.deg ≤ k) ∧
    (∀ {n : Nat} {G H : SimpleGraphSpec n} {k : Nat},
      KWLIndistinguishable G H k →
      ∀ π : AlgNSRefutation ℚ (graphIsoPolySys ℚ G H), k < π.deg) ∧
    (∀ (n : Nat) (hn : 256 ≤ n),
      let B := explicitCubicExpander n
      let hreg := cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega))
      let f₀ := allFalseCharge (cubicNumV (explicitMGTGraph n))
      let f₁ := deltaCharge (explicitCubicOrigin n (by omega))
      IsEmpty (ColoredGraphIso (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)
        (cfiColor B) (cfiColor B)) ∧
      ColoredDuplicatorWinsBijPebble (cfiGraph B hreg f₀) (cfiGraph B hreg f₁)
        (cfiColor B) (cfiColor B) (n / 256) ∧
      Nonempty { π : AlgNSRefutation (ZMod 2) (cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁) //
        π.deg ≤ 2 } ∧
      Nonempty { π : PCProof (ZMod 2) (cfiColoredIsoPolySys (ZMod 2) B hreg f₀ f₁) //
        π.deg ≤ 2 })
  unordered_cfi_pc_and_psatz_lb :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (n : Nat) (hn : 21600 ≤ n),
      let d := n / 7200
      (∀ π : PCProof F (graphIsoPolySys F (cfiExpanderGraph0 n (by omega))
        (cfiExpanderGraph1 n (by omega))), d < π.deg) ∧
      (∀ π : PCProof F (cfiColoredIsoPolySys F (explicitCubicExpander n)
        (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
        (allFalseCharge _) (deltaCharge (explicitCubicOrigin n (by omega)))), d < π.deg)) ∧
    (∀ (n : Nat) (hn : 21600 ≤ n),
      let d := n / 7200
      (∀ π : CFIUnorderedPsatzProof (graphIsoPolySys ℚ (cfiExpanderGraph0 n (by omega))
        (cfiExpanderGraph1 n (by omega))), d < π.deg) ∧
      (∀ π : CFIUnorderedPsatzProof (cfiColoredIsoPolySys ℚ (explicitCubicExpander n)
        (cubicGraph_three_regular (explicitMGTGraph_min_deg_ge_2 n (by omega)))
        (allFalseCharge _) (deltaCharge (explicitCubicOrigin n (by omega)))), d < π.deg))
  maschke_and_ips_dichotomy :
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : Nat) [Fact p.Prime],
      (∃ W : Submodule (ZMod p) (G → ZMod p),
        (∀ g f, f ∈ W → regAct G p g f ∈ W) ∧ IsCompl (finGroupTrivSubmodule G p) W) ↔
      ¬ (p ∣ Fintype.card G)) ∧
    (∀ (m p : Nat) (hm : 0 < m) [Fact p.Prime],
      ((∃ W : Submodule (ZMod p) (Fin m → ZMod p),
        (∀ σ f, f ∈ W → permAct p σ f ∈ W) ∧ IsCompl (smTrivSubmodule m p) W) ↔
        ¬ (p ∣ m)) ∧
      (smTrivSubmodule m p ≤ smAugSubmodule m p ↔ p ∣ m) ∧
      (∀ (F : Type) [Field F] (n : Nat) (k : F), KnapsackCharCondition F n →
        ∀ (σ : Equiv.Perm (Fin n)) (pPoly q : MvPolynomial (Fin n) F) (i : Fin n),
        ipsSymEval F n k (MvPolynomial.rename σ pPoly) = ipsSymEval F n k pPoly ∧
        ipsSymEval F n k 1 = 1 ∧
        ipsSymEval F n k (q * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 0 ∧
        (pPoly.totalDegree < n →
          ipsSymEval F n k (pPoly * knapsackLinPoly F n k) = 0)))
  live_symmetry_and_expander_bridges :
    SymmetryAtlas ∧
    (∀ (n : Nat) (hn : 256 ≤ n),
      IsEmpty (GraphIso (cfiExpanderGraph0 n (by omega)) (cfiExpanderGraph1 n (by omega))) ∧
      DuplicatorWinsBijPebble (cfiExpanderGraph0 n (by omega))
        (cfiExpanderGraph1 n (by omega)) (n / 256) ∧
      KWLIndistinguishable (cfiExpanderGraph0 n (by omega))
        (cfiExpanderGraph1 n (by omega)) (n / 256) ∧
      (∀ π : SAProof (graphIsoCNF (cfiExpanderGraph0 n (by omega))
        (cfiExpanderGraph1 n (by omega))), n / 256 ≤ π.degree)) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SoSProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.monomialSize ∧ 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) →
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : SAProof (f2LinearSystemCNF (explicitExpanderMat n) b),
        2 ^ (n / C) ≤ π.termCount ∧ 2 ^ (n / C) ≤ π.size)
  constructive_separations_and_natural_proofs :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
      (∀ w N₀ : Nat, ∃ xs : GrandBarrierSynthesis.Word, N₀ ≤ xs.length ∧
        PNP.UniformSATRefuter.hasLocalDefect w xs = true)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))

/-- **Unconditional Core Synthesis Theorem (`equivariant_sos_and_proof_symmetry_unconditional_core`):**
Proves `EquivariantSoSUnconditionalCore` with **zero Peano axioms**. -/
theorem equivariant_sos_and_proof_symmetry_unconditional_core :
    EquivariantSoSUnconditionalCore where
  sos_reynolds_and_wedderburn :=
    ⟨fun G E => symmetrizeSoSPseudo_invariant G E,
     fun G E π hdeg => symmetric_sos_duality_no_loss G E π hdeg,
     fun _P _M hP hsymm hcomm => wedderburn_block_diagonalize_psd hP hsymm hcomm,
     fun {_ _} hd A => schur_multiplicity_kron_psd_iff hd A,
     s3_gram_wedderburn_psd_iff⟩
  specht_stabilization_and_witness :=
    ⟨fun n t hle => ⟨rsst_tail_stabilization_bijection n t hle⟩,
     fun {_ _} hd hlt A B hA hB => rsst_small_n_collision_of_le_two_d hd hlt A B hA hB,
     specht_s3_s4_hook_dim_burnside_witness,
     rsst_deg2_stabilization_counts_witness⟩
  flag_sos_h2_gluing_obstruction :=
    ⟨p2_minus_k2_sq_in_one_plus_sos_sos,
     fun k hk =>
       ⟨edgePath_even_has_h2_gluing k hk,
        edgePath_odd_no_h2_gluing k hk,
        odd_path_not_in_one_plus_sos_sos k hk⟩,
     ⟨k55MinusC10_no_h2_gluing, k55MinusC10_not_in_one_plus_sos_sos⟩,
     p3Dual_flag_quadratic_nonneg,
     p3_dual_matrix_psd_witness_int⟩
  kwl_mon_pc_and_colored_collapse :=
    ⟨fun G H k => kwl_iff_not_monPC G H k,
     fun hkwl π => kwl_blocks_algNS_rat hkwl π,
     fun n hn => explicitCubicExpander_colored_ns_collapse_vs_colored_kwl n hn⟩
  unordered_cfi_pc_and_psatz_lb :=
    ⟨fun F _ h2 n hn =>
       let h := cfi_unordered_pc_linear_lb F h2 n hn
       ⟨h.2.2.2.1, h.2.2.2.2⟩,
     fun n hn =>
       let h := cfi_unordered_sos_psatz_linear_lb n hn
       ⟨h.2.2.1, h.2.2.2⟩⟩
  maschke_and_ips_dichotomy :=
    ⟨fun G _ _ _ p _ => maschke_group_reg_breakdown_iff G p,
     fun m p hm _ => maschke_vs_ips_trivial_irrep_dichotomy m p hm⟩
  live_symmetry_and_expander_bridges :=
    ⟨symmetry_proof_complexity_grand_atlas,
     fun n hn =>
       let h := atserias_maneva_cfi_linear_sa_lower_bound n hn
       ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩,
     expander_sos_exp_monomial_size_lb,
     expander_sa_exp_size_lb⟩
  constructive_separations_and_natural_proofs :=
    let hc := unconditional_constructive_separations_choice_free
    let h7 := seven_way_not_inP_satWord_equivalence
    ⟨hc.1, hc.2.1,
     h7.1.trans (h7.2.1.trans (h7.2.2.1.trans (h7.2.2.2.1.trans (h7.2.2.2.2.1.trans h7.2.2.2.2.2)))),
     razborov_rudich_natural_proofs_barrier⟩

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Equivariant `SoS` & Proof-Symmetry Grand Atlas:**
Unites `EquivariantSoSUnconditionalCore` (`0` Peano axioms) with the Peano consistency-guarded
non-collapse and conservativity syntheses from `PNP.NaturalProofsBarrier` and
`PNP.GrandBarrierSynthesis`. -/
structure EquivariantSoSGrandAtlas : Prop where
  unconditional_core : EquivariantSoSUnconditionalCore.{0}
  pa_non_collapse_guards :
    (∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
    (Peano ⊬ switchedGuardASTSentence) ∧
    (Peano ⊬ switchedGuardBlueprintSentence) ∧
    (Peano ⊬ switchedNonCollapsePiSentence)
  conservativity_and_oracle_separations :
    (∀ (R : ArithmeticSemisentence 2),
      PNP.BoundedTranslation.Bounded R →
      ((Peano ⊢ ∀¹ (∃¹ R)) ↔
        (PNP.StandardRoot.Heyting ⊢
          ∀¹ (∃¹ PNP.StandardRoot.intuitionisticReading R)))) ∧
    (Peano ⊢ PNP.Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ PNP.StandardRoot.intuitionisticReading
      PNP.Pi2AdviceVsSigma2Uniform.switchedAdviceCert) ∧
    (∀ k : Nat, Peano ⊬
      PNP.UnextractableInvariants.kInductiveDef/[(↑k : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)

/-- **Master Capstone Theorem (`equivariant_sos_and_proof_symmetry_atlas`):**
Derives the complete `EquivariantSoSGrandAtlas` under `[Entailment.Consistent Peano]`,
isolating Peano consistency strictly to the Peano barrier fields while exporting
`equivariant_sos_and_proof_symmetry_unconditional_core` axiom-independently. -/
theorem equivariant_sos_and_proof_symmetry_atlas [Entailment.Consistent Peano] :
    EquivariantSoSGrandAtlas where
  unconditional_core := equivariant_sos_and_proof_symmetry_unconditional_core.{0}
  pa_non_collapse_guards :=
    let ⟨h0, h1, h2, h3, _⟩ := pa_cannot_prove_no_contradiction_trigger
    ⟨h0, h1, h2, h3⟩
  conservativity_and_oracle_separations :=
    let ⟨_, _, ⟨hfried, hcls, _, hhey⟩, _, ⟨hk_ind, _⟩⟩ :=
      unconditional_proved_separations_and_conservativity_panorama
    let ⟨⟨⟨_, _, _, _, _, _, hpeq⟩, _⟩, _, _, _⟩ :=
      four_barrier_and_escape_route_synthesis
    ⟨hfried, hcls, hhey, hk_ind, hpeq⟩

end EquivariantSoSAndProofSymmetryAtlas

end PNP.EquivariantSoSAndProofSymmetryAtlas
