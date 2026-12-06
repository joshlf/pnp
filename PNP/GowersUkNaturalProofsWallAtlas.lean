/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GowersCubeSumF2Core
import PNP.GowersRandomPolyFirstMomentCore
import PNP.GowersDegenerateCubeFloorAndGIPkCore
import PNP.NaturalProofsBarrier
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.CompositeModulusPolynomialCore
import PNP.Depth3TC0AndPRFFrontier
import PNP.GrandBarrierSynthesis

/-!
# Gowers `U^k` Hierarchy Wall & Razborov–Rudich Natural-Proofs Synthesis Atlas

This atlas synthesizes the three integer Gowers `U^k` core modules (`PNP.GowersCubeSumF2Core`,
`PNP.GowersRandomPolyFirstMomentCore`, `PNP.GowersDegenerateCubeFloorAndGIPkCore`) and bridges
them directly to seven live `pnp` anchor modules (with zero direct Mathlib imports):

1. `PNP.Smol93AC0pLinearAlgebraLBTheorem` (`AC0pDagCircuit`, `ac0pDag_razborov_smolensky_approx`)
2. `PNP.CompositeModulusPolynomialCore` (`ZModMLPoly`, `ZModMLPoly.degree`)
3. `PNP.BPSNOFDiscrepancyAndGIPBounds` (`gip`, `gip_bns_discrepancy_bound`, `gip_nof_comm_lb`)
4. `PNP.ThresholdAndNaturalProofsFrontier` (`highDiscrepancyProp`, `lindsey_lemma_ip2`,
   `discrepancy_razborov_rudich_barrier`)
5. `PNP.NaturalProofsBarrier` (`TruthTableProperty`, `LargeDensity`, `uniformHits`,
   `razborov_rudich_natural_proofs_barrier`, `firstHardTable_useful_yet_anti_large`)
6. `PNP.Depth3TC0AndPRFFrontier` (`no_natural_proof_against_depth3_tc0_under_prf`)
7. `PNP.GrandBarrierSynthesis` (`seven_way_not_inP_satWord_equivalence`,
   `four_barrier_and_escape_route_synthesis`, isolating `[Entailment.Consistent Peano]`
   strictly to the final capstone).

## Prior-Art Credits

We explicitly credit the public Lean 4 formalizations in:
- `https://github.com/cslib-community/cslib-frontier`:
  - `Fourier/GowersNorm` (`gowersNorm_mul_phase_eq`, `gowersNorm_le_succ`),
  - `Razborov/{Natural,Useful}.lean` (the Razborov–Smolensky rank property that *does* reach
    `AC⁰[2]`), and
  - `Computability/MCSP/PolynomialBarrier.lean` (exact Reed–Muller degree property `isDeg`).
- `https://github.com/facebookresearch/atlas-lean`:
  - `Additive/GowersNorm` (`gowersNorm_le_gowersNorm_succ`).

## Scope Honesty & Negative Result

This atlas proves a **calibrated barrier and negative wall**, NOT a circuit lower bound:
- For every order `k ≥ 1`, the raw Gowers threshold `Q_k` (`gowersRawProp k`) rejects all
  degree-`< k` polynomials (`RM(k - 1, n)`), yet accepts strictly more than half of all
  degree-`≤ k` polynomials (`RM(k, n)`) once `n ≥ 2^k + k + 1` and accepts the explicit
  depth-2, linear-size `AC⁰[2]` circuit family `GIP_{k, m}` (`gipAC02Dag k m`) for all
  sufficiently large `m`.
- Consequently, the entire Gowers `U^k` hierarchy yields **no** `AC⁰[2]` lower bound and
  **no** composite-modulus (`MOD_6` / `ACC⁰`) circuit lower bound, and resolves neither
  `TC⁰` lower bounds nor `P vs NP`.
- Furthermore, strictly on the raw predicate `Q_k` (without any small-`n` bypass), the
  degenerate-cube floor forces `uniformHits (gowersRawProp k) n = 0` for all
  `k ≥ Nat.log 2 n + 2` (and whenever `2^n < (2^(k - 1) - 1) · 2^(2^k)`).
- The `[Entailment.Consistent Peano]` assumption is isolated exclusively to the final
  `GrandBarrierSynthesis` capstone (`gowers_uk_natural_proofs_wall_atlas`).

## References

- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. System Sci.
  55(1):24–35, 1997, `doi:10.1006/jcss.1997.1494`.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992,
  `doi:10.1016/0022-0000(92)90047-M`.
-/

namespace PNP.GowersUkNaturalProofsWallAtlas

open scoped BigOperators
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.NaturalProofsBarrier (TruthTableProperty ConstructiveProperty LargeDensity
  UsefulAgainstBitSize uniformHits PRFEnsemble PRFSecure razborov_rudich_natural_proofs_barrier
  isFirstHardProp firstHardTable_useful_yet_anti_large allTruthTables allTruthTables_length)
open PNP.ThresholdAndNaturalProofsFrontier (highDiscrepancyProp highDiscrepancyProp_largeDensity
  lindsey_lemma_ip2 discrepancy_razborov_rudich_barrier)
open PNP.Depth3TC0AndPRFFrontier (TC0Depth3PRF UsefulAgainstDepth3TC0 tc0CompiledPolyBound
  no_natural_proof_against_depth3_tc0_under_prf)
open PNP.MultipartyNOFAndLSProtocolCore (NOFDomain CylPred)
open PNP.DegreeKThresholdAndCCProofCore (NOFProtocol)
open PNP.BPSNOFDiscrepancyAndGIPBounds (gip cylCorr gip_bns_discrepancy_bound gip_nof_comm_lb)
open PNP.Smol93HilbertDimensionCore (Cube PolyLe boolToField errSet)
open PNP.Smol93AC0pLinearAlgebraLBTheorem (AC0pGateOp AC0pDagCircuit
  ac0pDag_razborov_smolensky_approx)
open PNP.CompositeModulusPolynomialCore (ZModMLPoly)
open PNP.GowersCubeSumF2Core
open PNP.GowersRandomPolyFirstMomentCore
open PNP.GowersDegenerateCubeFloorAndGIPkCore

/-! ## Section 1: Depth-2 `AC⁰[2]` DAG Compilation of `RM(k, n)` & `GIP_{k, m}` -/

/-- Support finset of nonzero monomials of a multilinear `𝔽₂`-polynomial `P : ZModMLPoly 2 n`. -/
def polySupport {n : Nat} (P : ZModMLPoly 2 n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) => P S ≠ 0

/-- Compile ANY multilinear `𝔽₂`-polynomial `P : ZModMLPoly 2 n` into a depth-`≤ 2`
`AC0pDagCircuit n 2` (`MOD_2 ∘ AND`) of exact size `(polySupport P).card + 1`. -/
noncomputable def mlPolyToAC02Dag {n : Nat} (P : ZModMLPoly 2 n) : AC0pDagCircuit n 2 :=
  let supp := polySupport P
  let m := supp.card
  let e : Fin m ≃ {S : Finset (Fin n) // S ∈ supp} := supp.equivFin.symm
  { numGates := m + 1
    gates := fun i =>
      if hi : i.val < m then
        let S := (e ⟨i.val, hi⟩).1
        AC0pGateOp.bigAnd (S.image fun j : Fin n => ⟨j.val, by omega⟩)
      else
        AC0pGateOp.modP (Finset.univ.image fun r : Fin m => ⟨n + r.val, by omega⟩)
    output := ⟨n + m, by omega⟩ }

private theorem mlPolyToAC02Dag_evalWire_input {n : Nat} (P : ZModMLPoly 2 n) (x : Cube n)
    (j : Fin n) :
    (mlPolyToAC02Dag P).evalWire x ⟨j.val, by dsimp [mlPolyToAC02Dag]; omega⟩ = x j := by
  conv_lhs => unfold AC0pDagCircuit.evalWire
  simp [j.isLt]

private theorem mlPolyToAC02Dag_wireDepth_input {n : Nat} (P : ZModMLPoly 2 n) (j : Fin n) :
    (mlPolyToAC02Dag P).wireDepth ⟨j.val, by dsimp [mlPolyToAC02Dag]; omega⟩ = 0 := by
  conv_lhs => unfold AC0pDagCircuit.wireDepth
  simp [j.isLt]

private theorem zmod2_sum_indicators_eq (m : Nat) (f : Fin m → Bool) :
    (∑ r : Fin m, boolToZMod2 (f r)) =
      boolToZMod2 (decide ((Finset.univ.filter fun r : Fin m => f r = true).card % 2 ≠ 0)) := by
  have hsum : (∑ r : Fin m, boolToZMod2 (f r)) =
      (((Finset.univ.filter fun r : Fin m => f r = true).card : Nat) : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases f r <;> simp [boolToZMod2]
  rw [hsum]
  set c := (Finset.univ.filter fun r : Fin m => f r = true).card
  have hmod : (c : ZMod 2) = ((c % 2 : Nat) : ZMod 2) := by
    have hdiv := Nat.div_add_mod c 2
    have h2 : ((2 : Nat) : ZMod 2) = 0 := by decide
    calc
      (c : ZMod 2) = (((2 * (c / 2) + c % 2 : Nat) : ZMod 2)) := by rw [hdiv]
      _ = ((2 : Nat) : ZMod 2) * ((c / 2 : Nat) : ZMod 2) + ((c % 2 : Nat) : ZMod 2) := by
          push_cast; rfl
      _ = ((c % 2 : Nat) : ZMod 2) := by rw [h2, zero_mul, zero_add]
  rw [hmod]
  have hlt : c % 2 < 2 := Nat.mod_lt c (by decide)
  have hcases : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · simp [h0, boolToZMod2]
  · simp [h1, boolToZMod2]

/-- Exact functional correctness of `mlPolyToAC02Dag P`: its circuit evaluation agrees with
`zmod2ToBool (P.eval (boolVecEquivF2Vec n x))` on every input `x : Cube n`. -/
theorem mlPolyToAC02Dag_eval {n : Nat} (P : ZModMLPoly 2 n) (x : Cube n) :
    (mlPolyToAC02Dag P).eval x = zmod2ToBool (P.eval (boolVecEquivF2Vec n x)) := by
  let supp := polySupport P
  let m := supp.card
  let e : Fin m ≃ {S : Finset (Fin n) // S ∈ supp} := supp.equivFin.symm
  let C := mlPolyToAC02Dag P
  have hnum : C.numGates = m + 1 := rfl
  have hgate_r : ∀ r : Fin m,
      C.evalWire x ⟨n + r.val, by rw [hnum]; omega⟩ =
        decide (∀ j ∈ (e r).1, x j = true) := by
    intro r
    have hnw : ¬ (n + r.val < n) := by omega
    have hi : (⟨r.val, by rw [hnum]; omega⟩ : Fin C.numGates) =
        ⟨(n + r.val) - n, by rw [hnum]; omega⟩ := by ext; simp
    rw [AC0pDagCircuit.evalWire_gate C x _ hnw ⟨r.val, by rw [hnum]; omega⟩ hi]
    have hgi : C.gates ⟨r.val, by rw [hnum]; omega⟩ =
        AC0pGateOp.bigAnd ((e r).1.image fun j : Fin n => ⟨j.val, by omega⟩) := by
      simp [C, mlPolyToAC02Dag, r.isLt, e, supp, m]
    rw [hgi]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Finset.mem_image]
    constructor
    · intro h j hj
      have h' := h ⟨j.val, by omega⟩ ⟨j, hj, rfl⟩
      simpa [C, mlPolyToAC02Dag_evalWire_input P x j] using h'
    · rintro h u ⟨j, hj, rfl⟩
      simpa [C, mlPolyToAC02Dag_evalWire_input P x j] using h j hj
  have htop : C.eval x =
      decide ((Finset.univ.filter fun r : Fin m =>
        decide (∀ j ∈ (e r).1, x j = true) = true).card % 2 ≠ 0) := by
    change C.evalWire x ⟨n + m, by rw [hnum]; omega⟩ = _
    have hnw : ¬ (n + m < n) := by omega
    have hi : (⟨m, by rw [hnum]; omega⟩ : Fin C.numGates) =
        ⟨(n + m) - n, by rw [hnum]; omega⟩ := by ext; simp
    rw [AC0pDagCircuit.evalWire_gate C x _ hnw ⟨m, by rw [hnum]; omega⟩ hi]
    have hgi : C.gates ⟨m, by rw [hnum]; omega⟩ =
        AC0pGateOp.modP (Finset.univ.image fun r : Fin m => ⟨n + r.val, by dsimp; omega⟩) := by
      simp [C, mlPolyToAC02Dag, supp, m]
    rw [hgi]
    dsimp only
    refine congrArg (fun k : Nat => decide (k % 2 ≠ 0)) ?_
    symm
    refine Finset.card_bij (fun (r : Fin m) _ => (⟨n + r.val, by omega⟩ : Fin (n + m))) ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, ?_⟩
      rw [hgate_r r]
      exact hr.2
    · intro r₁ _ r₂ _ heq
      have hval := congrArg Fin.val heq
      ext
      dsimp at hval
      omega
    · intro u hu
      rw [Finset.mem_filter] at hu
      rcases Finset.mem_image.mp hu.1 with ⟨r, _, rfl⟩
      refine ⟨r, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hgate_r r]
      exact hu.2
  rw [htop]
  apply boolToZMod2_injective
  rw [boolToZMod2_zmod2ToBool, ← zmod2_sum_indicators_eq]
  have hmon : ∀ S : Finset (Fin n),
      monomialF2 S (boolVecEquivF2Vec n x) = boolToZMod2 (decide (∀ j ∈ S, x j = true)) := by
    intro S
    by_cases hall : ∀ j ∈ S, x j = true
    · rw [decide_eq_true hall]
      simp only [boolToZMod2, ↓reduceIte, monomialF2]
      exact Finset.prod_eq_one fun j hj => by simp [boolVecEquivF2Vec, hall j hj, boolToZMod2]
    · rw [decide_eq_false hall]
      simp only [boolToZMod2, Bool.false_eq_true, ↓reduceIte, monomialF2]
      push Not at hall
      obtain ⟨j, hjS, hjf⟩ := hall
      have hxf : x j = false := by cases hx : x j <;> simp_all
      exact Finset.prod_eq_zero hjS (by simp [boolVecEquivF2Vec, hxf, boolToZMod2])
  rw [zmodMLPoly_eval_eq_sum_monomial]
  have hfilt : (∑ S : Finset (Fin n), P S * monomialF2 S (boolVecEquivF2Vec n x)) =
      ∑ S ∈ supp, monomialF2 S (boolVecEquivF2Vec n x) := by
    have h1 : (∑ S : Finset (Fin n), P S * monomialF2 S (boolVecEquivF2Vec n x)) =
        ∑ S ∈ supp, P S * monomialF2 S (boolVecEquivF2Vec n x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ supp) fun S _ hnot => ?_
      have h0 : P S = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
      simp [h0]
    rw [h1]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hne : P S ≠ 0 := (Finset.mem_filter.mp hS).2
    have h1P : P S = 1 := (zmod2_eq_zero_or_one (P S)).resolve_left hne
    rw [h1P, one_mul]
  rw [hfilt]
  symm
  calc
    ∑ S ∈ supp, monomialF2 S (boolVecEquivF2Vec n x)
      = ∑ S : {S : Finset (Fin n) // S ∈ supp}, monomialF2 S.1 (boolVecEquivF2Vec n x) :=
        Finset.sum_subtype supp (fun _ => Iff.rfl) (fun S => monomialF2 S (boolVecEquivF2Vec n x))
    _ = ∑ r : Fin m, monomialF2 (e r).1 (boolVecEquivF2Vec n x) :=
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ r : Fin m, boolToZMod2 (decide (∀ j ∈ (e r).1, x j = true)) :=
        Finset.sum_congr rfl fun r _ => hmon (e r).1

/-- Every `mlPolyToAC02Dag P` has exact depth at most `2` (`MOD_2` over `AND`). -/
theorem mlPolyToAC02Dag_depth_le {n : Nat} (P : ZModMLPoly 2 n) :
    (mlPolyToAC02Dag P).depth ≤ 2 := by
  let supp := polySupport P
  let m := supp.card
  let C := mlPolyToAC02Dag P
  have hnum : C.numGates = m + 1 := rfl
  have hdepth_r : ∀ r : Fin m,
      C.wireDepth ⟨n + r.val, by rw [hnum]; omega⟩ ≤ 1 := by
    intro r
    conv_lhs => unfold AC0pDagCircuit.wireDepth
    have hnw : ¬ (n + r.val < n) := by omega
    simp only [hnw, ↓reduceDIte]
    have hlt : n + r.val - n < m := by omega
    have hgi : C.gates ⟨n + r.val - n, by rw [hnum]; omega⟩ =
        AC0pGateOp.bigAnd ((supp.equivFin.symm ⟨n + r.val - n, hlt⟩).1.image
          fun j : Fin n => ⟨j.val, by dsimp; omega⟩) := by
      simp only [C, mlPolyToAC02Dag, supp, m, hlt, ↓reduceDIte]
    rw [hgi]
    dsimp only
    have hsup0 : ((supp.equivFin.symm ⟨n + r.val - n, hlt⟩).1.image
        fun j : Fin n => (⟨j.val, by omega⟩ : Fin (n + (n + r.val - n)))).sup
        (fun u => C.wireDepth ⟨u.val, by rw [hnum]; omega⟩) ≤ 0 := by
      refine Finset.sup_le fun u hu => ?_
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      exact le_of_eq (mlPolyToAC02Dag_wireDepth_input P j)
    omega
  unfold AC0pDagCircuit.depth
  change C.wireDepth ⟨n + m, by rw [hnum]; omega⟩ ≤ 2
  conv_lhs => unfold AC0pDagCircuit.wireDepth
  have hnw : ¬ (n + m < n) := by omega
  simp only [hnw, ↓reduceDIte]
  have hnotlt : ¬ (n + m - n < m) := by omega
  have hgi : C.gates ⟨n + m - n, by rw [hnum]; omega⟩ =
      AC0pGateOp.modP (Finset.univ.image fun r : Fin m => ⟨n + r.val, by dsimp; omega⟩) := by
    simp only [C, mlPolyToAC02Dag, supp, m, hnotlt, ↓reduceDIte]
  rw [hgi]
  dsimp only
  have hsup1 : (Finset.univ.image fun r : Fin m => (⟨n + r.val, by omega⟩ : Fin (n + (n + m - n)))).sup
      (fun u => C.wireDepth ⟨u.val, by rw [hnum]; omega⟩) ≤ 1 := by
    refine Finset.sup_le fun u hu => ?_
    rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
    exact hdepth_r r
  omega

/-- Size bound for `mlPolyToAC02Dag` on `p : RMPoly k n`: at most `#{S | |S| ≤ k} + 1` gates. -/
theorem rmPolyToAC02Dag_size_le {k n : Nat} (p : RMPoly k n) :
    (mlPolyToAC02Dag p.toZModMLPoly).size ≤
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)).card + 1 := by
  dsimp [mlPolyToAC02Dag, AC0pDagCircuit.size]
  have hsub : polySupport p.toZModMLPoly ⊆ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k) := by
    intro S hS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ S, ?_⟩
    have hne : p.toZModMLPoly S ≠ 0 := (Finset.mem_filter.mp hS).2
    by_contra hgt
    exact hne (p.degLe S (Nat.lt_of_not_ge hgt))
  exact Nat.add_le_add_right (Finset.card_le_card hsub) 1

/-- Exact monomial count of `gipBlock k m`: at most `m` monomials (so `mlPolyToAC02Dag` has
linear size `≤ m + 1` and depth `≤ 2`). -/
theorem polySupport_gipBlock_card_le (k : Nat) :
    ∀ m : Nat, (polySupport (polyOfF2Fn (gipBlock k m))).card ≤ m
  | 0 => by
      have h0 : polyOfF2Fn (gipBlock k 0) = 0 := by
        refine zmodMLPoly_eq_of_eval_eq fun x => ?_
        rw [eval_polyOfF2Fn]
        simp [gipBlock, boolToZMod2, PNP.ModularBoundedArith.MultilinearPoly.eval]
      simp [polySupport, h0]
  | m + 1 => by
      let Pprev := polyOfF2Fn (gipBlock k m)
      let Q : ZModMLPoly 2 (k * (m + 1)) := fun S =>
        (if S ⊆ Finset.univ.image (Fin.castAdd k) then
            Pprev (Finset.univ.filter fun i : Fin (k * m) => Fin.castAdd k i ∈ S)
          else 0) +
        (if S = Finset.univ.image (Fin.natAdd (k * m)) then 1 else 0)
      have hQeval : ∀ z : F2Vec (k * (m + 1)), Q.eval z = boolToZMod2 (gipBlock k (m + 1) z) := by
        intro z
        have hsplit : Q.eval z =
            (∑ S ∈ (Finset.univ.image (Fin.castAdd k)).powerset,
              Pprev (Finset.univ.filter fun i : Fin (k * m) => Fin.castAdd k i ∈ S) *
                monomialF2 S z) +
            monomialF2 (Finset.univ.image (Fin.natAdd (k * m))) z := by
          rw [zmodMLPoly_eval_eq_sum_monomial]
          simp_rw [Q, add_mul]
          rw [Finset.sum_add_distrib]
          congr 1
          · simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext S; simp [Finset.mem_powerset]
          · simp_rw [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_ite_eq']
            simp
        have hpart1 : (∑ S ∈ (Finset.univ.image (Fin.castAdd k)).powerset,
              Pprev (Finset.univ.filter fun i : Fin (k * m) => Fin.castAdd k i ∈ S) *
                monomialF2 S z) =
            Pprev.eval (fun i => z (Fin.castAdd k i)) := by
          rw [zmodMLPoly_eval_eq_sum_monomial]
          symm
          refine Finset.sum_bij (fun A _ => A.image (Fin.castAdd k)) ?_ ?_ ?_ ?_
          · intro A _
            rw [Finset.mem_powerset]
            exact Finset.image_subset_image (Finset.subset_univ A)
          · intro A₁ _ A₂ _ heq
            ext i
            have hiff : Fin.castAdd k i ∈ A₁.image (Fin.castAdd k) ↔
                Fin.castAdd k i ∈ A₂.image (Fin.castAdd k) := by rw [heq]
            simpa only [Finset.mem_image, Fin.castAdd_inj, exists_eq_right] using hiff
          · intro S hS
            rw [Finset.mem_powerset] at hS
            refine ⟨Finset.univ.filter fun i : Fin (k * m) => Fin.castAdd k i ∈ S,
              Finset.mem_univ _, ?_⟩
            ext u
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hu
              rcases Finset.mem_image.mp (hS hu) with ⟨i, _, rfl⟩
              exact ⟨i, hu, rfl⟩
          · intro A _
            have hfilt : (Finset.univ.filter fun i : Fin (k * m) =>
                Fin.castAdd k i ∈ A.image (Fin.castAdd k)) = A := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Fin.castAdd_inj, exists_eq_right]
            have hmon : monomialF2 (A.image (Fin.castAdd k)) z =
                monomialF2 A (fun i => z (Fin.castAdd k i)) := by
              unfold monomialF2
              exact Finset.prod_image fun _ _ _ _ h => Fin.castAdd_inj.mp h
            rw [hfilt, hmon]
        have hpart2 : monomialF2 (Finset.univ.image (Fin.natAdd (k * m))) z =
            boolToZMod2 (andFn k (fun j => z (Fin.natAdd (k * m) j))) := by
          simp only [andFn, boolToZMod2_zmod2ToBool, monomialF2]
          exact Finset.prod_image fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
        rw [hsplit, hpart1, hpart2, eval_polyOfF2Fn]
        simp [gipBlock, disjXor]
      have hPeq : polyOfF2Fn (gipBlock k (m + 1)) = Q :=
        zmodMLPoly_eq_of_eval_eq fun z => by rw [eval_polyOfF2Fn, hQeval]
      rw [hPeq]
      have hsub : polySupport Q ⊆
          (polySupport Pprev).image (fun A => A.image (Fin.castAdd k)) ∪
            {Finset.univ.image (Fin.natAdd (k * m))} := by
        intro S hS
        have hne : Q S ≠ 0 := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_union, Finset.mem_singleton]
        by_cases htop : S = Finset.univ.image (Fin.natAdd (k * m))
        · exact Or.inr htop
        · left
          simp only [Q, htop, ↓reduceIte, add_zero] at hne
          by_cases hsub_cast : S ⊆ Finset.univ.image (Fin.castAdd k)
          · simp only [hsub_cast, ↓reduceIte] at hne
            let A := Finset.univ.filter fun i : Fin (k * m) => Fin.castAdd k i ∈ S
            refine Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hne⟩, ?_⟩
            ext u
            simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hu
              rcases Finset.mem_image.mp (hsub_cast hu) with ⟨i, _, rfl⟩
              exact ⟨i, hu, rfl⟩
          · simp [hsub_cast] at hne
      calc
        (polySupport Q).card
          ≤ ((polySupport Pprev).image (fun A => A.image (Fin.castAdd k)) ∪
              {Finset.univ.image (Fin.natAdd (k * m))}).card := Finset.card_le_card hsub
        _ ≤ ((polySupport Pprev).image (fun A => A.image (Fin.castAdd k))).card + 1 :=
            Finset.card_union_le _ _
        _ ≤ (polySupport Pprev).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ m + 1 := Nat.add_le_add_right (polySupport_gipBlock_card_le k m) 1

/-- **Negative Result (`U^k` Never Reaches `AC⁰[2]`):**
For every `k ≥ 1`:
1. At every slice `n ≥ 2^k + k + 1`, there exists an `AC0pDagCircuit n 2` of depth `≤ 2` and
   polynomial size `≤ #{S | |S| ≤ k} + 1` (coming from an exact degree-`k` polynomial) whose
   truth table is ACCEPTED by `Q_k` (`gowersRawProp k`).
2. Deterministically, there exists `m₀` such that for all `m ≥ m₀`, `GIP_{k, m}` is computed by
   a depth-`≤ 2`, linear-size (`≤ m + 1`) `AC0pDagCircuit (k * m) 2` whose truth table is
   ACCEPTED by `Q_k` (with explicit `k = 3, m = 6` witness on `n = 18` bits of size `≤ 7`). -/
theorem gowers_uk_never_reaches_ac02_dag {k : Nat} (hk : 1 ≤ k) :
    (∀ n : Nat, 2 ^ k + k + 1 ≤ n →
      ∃ C : AC0pDagCircuit n 2,
        C.depth ≤ 2 ∧
        C.size ≤ (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)).card + 1 ∧
        gowersRawProp k n (f2FnToTable n (fun x => C.eval ((boolVecEquivF2Vec n).symm x))) = true) ∧
    (∃ m₀ : Nat, ∀ m ≥ m₀,
      ∃ C : AC0pDagCircuit (k * m) 2,
        C.depth ≤ 2 ∧ C.size ≤ m + 1 ∧
        (∀ x : Cube (k * m), C.eval x = gipBlock k m (boolVecEquivF2Vec (k * m) x)) ∧
        gowersRawProp k (k * m) (f2FnToTable (k * m) (gipBlock k m)) = true) := by
  constructor
  · intro n hn
    obtain ⟨p, _, hp_pass⟩ := (rm_k_vs_k_minus_1_sharpness hk hn).2.2
    refine ⟨mlPolyToAC02Dag p.toZModMLPoly, mlPolyToAC02Dag_depth_le _,
      rmPolyToAC02Dag_size_le p, ?_⟩
    have hfun : (fun x : F2Vec n =>
        (mlPolyToAC02Dag p.toZModMLPoly).eval ((boolVecEquivF2Vec n).symm x)) = p.evalFn := by
      ext x
      rw [mlPolyToAC02Dag_eval, Equiv.apply_symm_apply]
      rfl
    rw [hfun]
    exact hp_pass
  · obtain ⟨m₀, hm₀⟩ := exists_gipBlock_passes_gowersRawThresholdFn hk
    refine ⟨m₀, fun m hm => ?_⟩
    let P := polyOfF2Fn (gipBlock k m)
    refine ⟨mlPolyToAC02Dag P, mlPolyToAC02Dag_depth_le P, ?_, ?_, ?_⟩
    · dsimp [mlPolyToAC02Dag, AC0pDagCircuit.size]
      exact Nat.add_le_add_right (polySupport_gipBlock_card_le k m) 1
    · intro x
      rw [mlPolyToAC02Dag_eval, eval_polyOfF2Fn, zmod2ToBool_boolToZMod2]
    · simp only [gowersRawProp, tableToF2Fn_f2FnToTable]
      exact hm₀ m hm

/-! ## Section 2: Raw `Q_k` vs. Padded `P_k` Natural-Proofs Calibration & `U²` Contrast -/

/-- Small-`n`-padded variant `P_k(n, T) := (n < 2^k + k + 1) ∨ Q_k(n, T)`, defined strictly
to contrast with the raw threshold `Q_k` (`gowersRawProp k`) on the `W2` emptiness regime. -/
def gowersPaddedProp (k : Nat) : TruthTableProperty :=
  fun n T => decide (n < 2 ^ k + k + 1) || gowersRawProp k n T

/-- The padded variant `gowersPaddedProp k` satisfies `LargeDensity` (`invDenom = 2`) globally
for every `k ≥ 1`. -/
theorem gowersPaddedProp_largeDensity {k : Nat} (hk : 1 ≤ k) :
    LargeDensity (gowersPaddedProp k) (fun _ => 2) := by
  intro n
  by_cases hn : n < 2 ^ k + k + 1
  · have hall : uniformHits (gowersPaddedProp k) n = 2 ^ (2 ^ n) := by
      unfold uniformHits
      have htrue : ∀ T ∈ allTruthTables n, gowersPaddedProp k n T = true := by
        intro T _
        simp [gowersPaddedProp, hn]
      rw [List.filter_eq_self.mpr htrue, allTruthTables_length]
    rw [hall]
    dsimp only
    omega
  · have hge : 2 ^ k + k + 1 ≤ n := Nat.le_of_not_lt hn
    have hsame : uniformHits (gowersPaddedProp k) n = uniformHits (gowersRawProp k) n := by
      unfold uniformHits
      congr 1
      refine List.filter_congr fun T _ => ?_
      simp [gowersPaddedProp, hn]
    rw [hsame]
    exact Nat.le_of_lt (uniformHits_gowersRawProp_ge_half_of_large_n hk hge)

/-- **Raw `Q_k` vs. Padded `P_k` Dichotomy & Razborov–Rudich Barrier Calibration:**
Unifies the exact natural-proofs wall across every `k ≥ 1`:
1. Strictly on the raw predicate `Q_k` (`gowersRawProp k`), `uniformHits (gowersRawProp k) n = 0`
   whenever `2^n < (2^(k - 1) - 1) · 2^(2^k)` (in particular for all `k ≥ Nat.log 2 n + 2`).
2. Above `n ≥ 2^k + k + 1`, `Q_k` accepts `> 1/2` of all truth tables AND `> 1/2` of `RM(k, n)`.
3. Under any `PRFSecure F (fun _ => 2)` (and in particular any `TC0Depth3PRF`), the globally
   large padded property `P_k` cannot be both constructive and useful against `S` (or depth-3 `TC⁰`),
   parallel to the `U²` discrepancy barrier (`highDiscrepancyProp`, `lindsey_lemma_ip2`). -/
theorem gowers_uk_rr97_calibration :
    -- (1) Raw `Q_k` empties out (`uniformHits = 0`) for all `k ≥ Nat.log 2 n + 2`:
    (∀ n k : Nat, Nat.log 2 n + 2 ≤ k → uniformHits (gowersRawProp k) n = 0) ∧
    -- (2) Above `n ≥ 2^k + k + 1`, raw `Q_k` hits `> 1/2` of all tables and `> 1/2` of `RM(k, n)`:
    (∀ k n : Nat, 1 ≤ k → 2 ^ k + k + 1 ≤ n →
      2 ^ (2 ^ n) < 2 * uniformHits (gowersRawProp k) n ∧
      Fintype.card (RMPoly k n) <
        2 * (Finset.univ.filter (fun p : RMPoly k n =>
          gowersRawProp k n (f2FnToTable n p.evalFn) = true)).card) ∧
    -- (3) Global `LargeDensity` of padded `P_k` triggers `NaturalProofsBarrier` and depth-3 `TC⁰` PRF wall:
    (∀ k : Nat, 1 ≤ k →
      LargeDensity (gowersPaddedProp k) (fun _ => 2) ∧
      (∀ {S : Nat → Nat} (F : PRFEnsemble S), PRFSecure F (fun _ => 2) →
        ¬(ConstructiveProperty (gowersPaddedProp k) ∧ UsefulAgainstBitSize (gowersPaddedProp k) S)) ∧
      (∀ {A d : Nat}, TC0Depth3PRF A d (fun _ => 2) →
        ¬(ConstructiveProperty (gowersPaddedProp k) ∧ UsefulAgainstDepth3TC0 (gowersPaddedProp k) A d))) ∧
    -- (4) `U²` discrepancy contrast (`ThresholdAndNaturalProofsFrontier`) & Smolensky `AC⁰[p]` contrast:
    (LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      (∀ {n p ℓ : Nat} [Fact p.Prime], 1 ≤ ℓ → ∀ C : AC0pDagCircuit n p,
        ∃ P ∈ PolyLe (ZMod p) n ((ℓ * (p - 1)) ^ C.depth),
          p ^ ℓ * (errSet P (fun x => boolToField (ZMod p) (C.eval x))).card ≤ C.size * 2 ^ n)) := by
  refine ⟨fun n k hk => uniformHits_gowersRawProp_eq_zero_of_log_le hk,
    fun k n hk hn => ⟨uniformHits_gowersRawProp_ge_half_of_large_n hk hn,
      (rm_k_vs_k_minus_1_sharpness hk hn).2.1⟩,
    fun k hk => ?_,
    ⟨highDiscrepancyProp_largeDensity,
      fun {_ _ _} _ hℓ C => ac0pDag_razborov_smolensky_approx hℓ C⟩⟩
  have hL := gowersPaddedProp_largeDensity hk
  refine ⟨hL, fun {_} F hSec ⟨hC, hU⟩ =>
      razborov_rudich_natural_proofs_barrier F hSec (gowersPaddedProp k) ⟨hC, hL, hU⟩,
    fun {_ _} F ⟨hC, hU⟩ =>
      (no_natural_proof_against_depth3_tc0_under_prf F (gowersPaddedProp k)).1 ⟨hC, hL, hU⟩⟩

/-! ## Section 3: `GIP_k` Gowers-vs-BNS NOF Discrepancy Synthesis & Witness Suite -/

/-- **`GIP_k` Gowers-vs-BNS Synthesis:**
Combines our exact `GIP_k` Gowers norm (`‖GIP_{k, m}‖_{U^k}^{2^k} = c_k^m`,
`‖GIP_k^{(n)}‖_{U^k}^{2^k} = c_k^{⌊n/k⌋}`) and exact evaluation bridge `gipBlock_eq_bps_gip`
with `BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound` and `gip_nof_comm_lb`. -/
theorem gip_gowers_vs_bns_frontier :
    -- (1) Exact `GIP_k` Gowers norm (`c_k^m` and `c_k^{⌊n/k⌋}`) + exact equality with `BPS.gip`:
    (∀ k m : Nat,
      (cubeSum k (gipBlock k m) : ℚ) / ((2 ^ (k * m) : ℚ) ^ (k + 1)) = (andGowersConst k) ^ m ∧
      ∀ x : NOFDomain k (fun _ => Fin m → Bool), gipBlock k m (nofToF2Vec k m x) = gip k m x) ∧
    (∀ k n : Nat,
      (cubeSum k (gipOnN k n) : ℚ) / ((2 ^ n : ℚ) ^ (k + 1)) = (andGowersConst k) ^ (n / k)) ∧
    -- (2) Live BNS multiparty discrepancy & communication lower bounds (`BPSNOFDiscrepancyAndGIPBounds`):
    (∀ (m n : Nat) (C : CylPred (m + 1) (fun _ => Fin n → Bool)),
      (cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (2 ^ m) ^ n ≤
        (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n) ∧
    (∀ {m : Nat}, 1 ≤ m → ∀ (n : Nat) (π : NOFProtocol (m + 1) (fun _ => Fin n → Bool) Bool),
      (∀ x, π.eval x = gip (m + 1) n x) → n < 4 ^ m * (π.cost + 1)) ∧
    -- (3) Lindsey's Lemma `IP_2` contrast (`ThresholdAndNaturalProofsFrontier`):
    (∀ (n : Nat) (A B : PNP.NaturalProofsBarrier.Word → Int),
      PNP.ThresholdAndNaturalProofsFrontier.intSum (wordsOfLen n) (fun x =>
        PNP.ThresholdAndNaturalProofsFrontier.intSum (wordsOfLen n) (fun y =>
          A x * B y * PNP.ThresholdAndNaturalProofsFrontier.hadamardEntry x y)) *
      PNP.ThresholdAndNaturalProofsFrontier.intSum (wordsOfLen n) (fun x =>
        PNP.ThresholdAndNaturalProofsFrontier.intSum (wordsOfLen n) (fun y =>
          A x * B y * PNP.ThresholdAndNaturalProofsFrontier.hadamardEntry x y)) ≤
        ((PNP.ThresholdAndNaturalProofsFrontier.intSum (wordsOfLen n) (fun x => A x * A x) *
          PNP.ThresholdAndNaturalProofsFrontier.intSum (wordsOfLen n) (fun y => B y * B y)) *
          ((2 ^ n : Nat) : Int))) :=
  ⟨fun k m => ⟨cubeSum_gipBlock_rat_eq k m, gipBlock_eq_bps_gip k m⟩,
   cubeSum_gipOnN_rat_eq,
   gip_bns_discrepancy_bound,
   fun hm n π hcomp => gip_nof_comm_lb hm n π hcomp,
   lindsey_lemma_ip2⟩

/-- Consolidated non-vacuity and exact calibration witness suite bundling all `W1`, `W2`, and
`W3` numerical witnesses. -/
theorem consolidated_gowers_uk_witness_suite :
    -- (W1) Random degree-`≤ k` polynomial expectations = `Pr[dep]`:
    ((∑ p : RMPoly 2 4, (cubeSum 2 p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly 2 4) : ℚ) * ((2 ^ 4 : ℚ) ^ 3)) = 23 / 128 ∧
      (∑ p : RMPoly 2 5, (cubeSum 2 p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly 2 5) : ℚ) * ((2 ^ 5 : ℚ) ^ 3)) = 47 / 512 ∧
      (∑ p : RMPoly 3 4, (cubeSum 3 p.evalFn : ℚ)) /
        ((Fintype.card (RMPoly 3 4) : ℚ) * ((2 ^ 4 : ℚ) ^ 4)) = 197 / 512) ∧
    -- (W2) Concrete empty slices on raw `Q_k` (`uniformHits = 0`):
    (uniformHits (gowersRawProp 2) 3 = 0 ∧
      uniformHits (gowersRawProp 3) 9 = 0 ∧
      uniformHits (gowersRawProp 4) 18 = 0) ∧
    -- (W3) Exact `AND_{2,3,4}` and `GIP_{2,3}` norms + `GIP_{3,6}` passing `Q_3`:
    (andGowersConst 2 = 1 / 4 ∧
      andGowersConst 3 = 11 / 32 ∧
      andGowersConst 4 = 197 / 512 ∧
      (cubeSum 2 (gipBlock 2 2) : ℚ) / ((2 ^ (2 * 2) : ℚ) ^ 3) = 1 / 16 ∧
      (cubeSum 3 (gipBlock 3 2) : ℚ) / ((2 ^ (3 * 2) : ℚ) ^ 4) = 121 / 1024 ∧
      gowersRawThresholdFn 3 18 (gipBlock 3 6) = true) := by
  have hw2 := decide_direct_f1_and_w2_boundary_witnesses
  refine ⟨rm_first_moment_exact_witnesses,
    ⟨uniformHits_gowersRawProp_eq_zero_of_cond (by decide) hw2.2.2.1,
     uniformHits_gowersRawProp_eq_zero_of_cond (by decide) hw2.2.2.2.1,
     uniformHits_gowersRawProp_eq_zero_of_cond (by decide) hw2.2.2.2.2⟩,
    ⟨gip_and_exact_rat_witnesses.1,
     gip_and_exact_rat_witnesses.2.1,
     gip_and_exact_rat_witnesses.2.2.1,
     gip_and_exact_rat_witnesses.2.2.2.1,
     gip_and_exact_rat_witnesses.2.2.2.2,
     gip3_m6_passes_gowersRawProp.1⟩⟩

/-! ## Section 4: Master Capstone (Isolating `[Entailment.Consistent Peano]`) -/

/-- **Master Capstone (`gowers_uk_natural_proofs_wall_atlas`, isolating
`[Entailment.Consistent Peano]`):**
Unifies all three integer Gowers `U^k` cores (`F1`/`F2`, `W1` random-polynomial first moment,
`W2` degenerate-cube floor on raw `Q_k`, `W3` exact `GIP_k` norm) with `AC⁰[2]` DAG compilation,
`BPSNOFDiscrepancyAndGIPBounds`, `NaturalProofsBarrier`, `ThresholdAndNaturalProofsFrontier`,
`Depth3TC0AndPRFFrontier`, and `GrandBarrierSynthesis`.
Strictly scoped: proves exact natural-proofs wall calibrations and explicitly records that the
Gowers `U^k` hierarchy yields no `AC⁰[2]` or composite-modulus circuit lower bound and does not
resolve `SATCertificate.InP satWord`. -/
theorem gowers_uk_natural_proofs_wall_atlas [Entailment.Consistent Peano] :
    -- (A) Exact F1/F2 core: non-negativity & Reed–Muller characterization `cubeSum = N^(k+1) ↔ deg < k`:
    (∀ {k n : Nat}, 1 ≤ k → ∀ f : F2Vec n → Bool,
      0 ≤ cubeSum k f ∧ cubeSum k f ≤ (2 ^ n : Int) ^ (k + 1) ∧
      (cubeSum k f = (2 ^ n : Int) ^ (k + 1) ↔ (polyOfF2Fn f).degree < k)) ∧
    -- (B) W1 exact first-moment calibration & `AC⁰[2]` depth-2 failure of `Q_k`:
    ((∀ k n : Nat,
        (2 ^ (2 ^ n) : Int) * (∑ p : RMPoly k n, cubeSum k p.evalFn) =
          (Fintype.card (RMPoly k n) : Int) * (∑ f : F2Vec n → Bool, cubeSum k f)) ∧
      (∀ {k n : Nat}, 1 ≤ k → 2 ^ k + k + 1 ≤ n →
        ∃ C : AC0pDagCircuit n 2,
          C.depth ≤ 2 ∧
          C.size ≤ (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ k)).card + 1 ∧
          gowersRawProp k n (f2FnToTable n (fun x => C.eval ((boolVecEquivF2Vec n).symm x))) = true)) ∧
    -- (C) W2 degenerate-cube emptiness strictly on raw `Q_k` (`uniformHits Q_k n = 0`):
    (∀ n k : Nat, Nat.log 2 n + 2 ≤ k → uniformHits (gowersRawProp k) n = 0) ∧
    -- (D) W3 exact `GIP_k` norm (`c_k^{⌊n/k⌋}`) & live BNS NOF discrepancy bridge:
    ((∀ k n : Nat,
        (cubeSum k (gipOnN k n) : ℚ) / ((2 ^ n : ℚ) ^ (k + 1)) = (andGowersConst k) ^ (n / k)) ∧
      (∀ (m n : Nat) (C : CylPred (m + 1) (fun _ => Fin n → Bool)),
        (cylCorr (gip (m + 1) n) C).natAbs ^ (2 ^ m) * (2 ^ m) ^ n ≤
          (2 ^ ((m + 1) * n)) ^ (2 ^ m) * (2 ^ m - 1) ^ n)) ∧
    -- (E) `GrandBarrierSynthesis` seven-way neutral equivalence & Razborov–Rudich barrier:
    (((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S))) := by
  have h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨h7.1, h4.2.1.1⟩⟩
  · intro _ _ hk f
    exact ⟨cubeSum_nonneg hk f, cubeSum_le_max _ f, cubeSum_eq_max_iff_deg_lt hk f⟩
  · intro k n
    convert rm_first_moment_eq_uniform_first_moment k n
  · intro _ _ hk hn
    exact (gowers_uk_never_reaches_ac02_dag hk).1 _ hn
  · intro n k hk
    exact uniformHits_gowersRawProp_eq_zero_of_log_le hk
  · exact cubeSum_gipOnN_rat_eq
  · exact gip_bns_discrepancy_bound

end PNP.GowersUkNaturalProofsWallAtlas
