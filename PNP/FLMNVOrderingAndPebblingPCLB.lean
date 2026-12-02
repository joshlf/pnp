/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import PNP.PigeonholeTreeResolution
import PNP.FiniteSearch
import PNP.BussFregePHPPolyProof
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.RegularResAndROBP
import PNP.OrderingPrincipleSeparation
import PNP.GraphOrderingPrincipleCore
import PNP.GalesiLauriaPCDegreeOptimalityLB
import PNP.AlgebraicProofCore
import PNP.AlgebraicProofSimulations
import PNP.PCRMultilinearizationCore
import PNP.CEIResWidthToPCDegreeAndAutom
import PNP.ABSRWBoundaryExpansion
import PNP.AC02FregeWRPBarrierCore
import PNP.BoundaryExpanderKCNFCore
import PNP.AlekhnovichRazborovExpanderPC
import PNP.PebblingDAGAndBWCore
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.ResolutionBlackboardSpaceCore
import PNP.BlackboardProofSpaceCore
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.PebblingSubstitutionTimeSpace
import PNP.AlgebraicPebblingSpaceCore
import PNP.AlgebraicProofSpaceTradeoffAtlas
import PNP.PCXORSubstitutionCore
import PNP.FLMNVPCRVsPCSeparation

/-!
# Ordering Principles, Pebbling Contradictions, and Characteristic Sensitivity under XOR-Lifting

This module formalizes the ordering-principle, pebbling, and field-characteristic analyses from
Filmus, Lauria, Mikša, Nordström, and Vinyals (*Towards an Understanding of Polynomial Calculus:
New Separations and Lower Bounds*, *Theory of Computing* **21**(4):1–48, 2025; *ICALP 2013*),
connecting the XOR-substitution engine (`PNP.PCXORSubstitutionCore`) and the `PCR` monomial-size
lifting framework (`PNP.FLMNVPCRVsPCSeparation`) with the published ordering-principle, pebbling,
and boundary-expander infrastructure:

1. **Ordering Principles (`gtCNF n`, `mgtCNF (explicitMGTGraph n)`, and `MGT(G)[⊕_2]`):**
   - `gtCNF_dagRes_poly_ub` and `gtCNF_pcr_poly_ub`: polynomial-size `DAGRes` (`≤ 3 n^3 + n`) and
     `PCR_F` refutations of the linear ordering principle `gtCNF n` over every `[Field F]`.
   - `gtCNF_pc_exp_lb` and `gtCNF_algNS_exp_lb`: unconditional `≥ 2 ^ (n - 1) + 1` monomial-size
     lower bounds on `gtCNF n` for Polynomial Calculus without twin variables (`PC_R`) and algebraic
     Nullstellensatz (`AlgNS_R`) over every nontrivial commutative ring `R`, derived via the
     maximum-element assignments `gtMaxAssign n i` and the exact `2 ^ (n - 1)` positive-clause
     monomial expansion `posClause_pc_size_eq_two_pow`.
   - `mgtCNF_and_xorSubst_ordering_synthesis`: simultaneous three-formula ordering-principle
     separation across `gtCNF n`, `mgtCNF (explicitMGTGraph n)` (`O(n^3 log n)` `PCR_F` size yet
     `> n / 512` `PC_F`/`PCR_F` degree), and `xorSubstCNF (mgtCNF (explicitMGTGraph n))`
     (`> n / 512` degree and `≥ 2 ^ (n / 3072)` `PCR_F` monomial size over every `[Field F]`).

2. **Pebbling Contradictions (`pebCNF G`, `pebXorCNF G`, and `xorSubstCNF (pebCNF G)`):**
   - `mem_pebXorCNF_iff_mem_xorSubst_pebCNF`: exact clause-for-clause equality of clause sets
     between the published XOR-pebbling formula `pebXorCNF G` and the generic XOR-substitution
     `xorSubstCNF (pebCNF G)`.
   - `xorSubst_pebCNF_dagRes_linear_const_width` and `xorSubst_pebCNF_pcr_linear_const_deg`:
     linear-size (`≤ 26 |G| + 6`), constant-width (`≤ 6`) `DAGRes` and linear-size, constant-degree
     (`≤ 7` in `PCRProof F`, `≤ 6` in `PCRSpaceProof F`) refutations of `xorSubstCNF (pebCNF G)`
     over every `[Field F]`.
   - `xorSubst_pyrPeb_algNS_deg_lb` and `pebbling_xor_algNS_vs_pcr_and_space_synthesis`:
     unconditional `≥ h` static `AlgNS_R` degree lower bound on
     `xorSubstCNF (pebCNF (pyrPebDAG h hh))` (via `flmnv_xorSubst_algNS_degree_pullback` and
     `pyrPeb_ns_bdeg_lb`) contrasted against constant-degree linear-size `PCR_F` refutations and
     `Ω(h)` `PCR_F` / `NS_F` monomial space lower bounds on `pebXorCNF (treePebDAG h hh)`.

3. **Characteristic-Dependent (`char = 2` vs. `char ≠ 2`) vs. Characteristic-Independent Lifting:**
   - `xorCharTwoHom` and `char_two_xorSubst_algNS_lift`: over any `[CommRing R]` with `(2 : R) = 0`,
     the linear substitution `X v ↦ X (xorL v) + X (xorR v)` maps `X v ^ 2 - X v` to
     `(X (xorL v) ^ 2 - X (xorL v)) + (X (xorR v) ^ 2 - X (xorR v))` and collapses
     `∑_{c' ∈ xorSubstClause c} clausePoly c'` identically to `xorCharTwoHom (clausePoly c)`,
     lifting any `AlgNS_R` refutation of `cnf` into an `AlgNS_R` refutation of `xorSubstCNF cnf`
     of degree `≤ π.deg + 2 * cnfMaxLen cnf` (and `≤ 2 * cnfMaxLen cnf` for `{0, 1}` multipliers).
   - `xorSubst_expanderMod2_zmod2_poly_ub`: on `xorSubstCNF (expanderMod2CNF n)`, characteristic `2`
     collapses to constant-degree (`≤ 16`), linear-size `AlgNS (ZMod 2)` and polynomial-size
     `PC (ZMod 2)` and `PCR (ZMod 2)` refutations.
   - `characteristic_sensitive_vs_field_independent_xor_lifting`: contrasts this characteristic-2
     collapse against `char ≠ 2` exponential hardness (`deg ≥ (n / 604) / 3 - 1`, size
     `≥ 2 ^ (n / 12000)`) on the same formula and characteristic-independent all-field hardness on
     `xorSubstCNF (universalExpanderKCNF n)` and `xorSubstCNF (mgtCNF (explicitMGTGraph n))`, which
     force linear/`Ω(√N)` degree and exponential `PCR_F` monomial size over every `[Field F]`
     including `ZMod 2`.
-/

namespace PNP.FLMNVOrderingAndPebblingPCLB

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.FiniteSearch
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.GraphOrderingPrincipleCore
open PNP.GalesiLauriaPCDegreeOptimalityLB
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.PCRMultilinearizationCore
open PNP.CEIResWidthToPCDegreeAndAutom
open PNP.ABSRWGenerator
open PNP.AC02FregeWRPBarrier
open PNP.BoundaryExpanderKCNFCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.BCIPPebblingNSVsPCExponentialSep
open PNP.ResolutionBlackboardSpaceCore
open PNP.BlackboardProofSpaceCore
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.AlgebraicPebblingSpaceCore
open PNP.AlgebraicProofSpaceTradeoffAtlas
open PNP.PCXORSubstitutionCore
open PNP.FLMNVPCRVsPCSeparation

/-! ## Section 1: Ordering Principles (`gtCNF n`, `mgtCNF`, and `MGT(G)[⊕_2]`) -/

/-- **Polynomial-Size `DAGRes` Refutation of `gtCNF n` (`gtCNF_dagRes_poly_ub`):**
For every `n ≥ 1`, the linear ordering principle `gtCNF n` admits a `DAGResProof` of size at most
`3 * n ^ 3 + n`. -/
theorem gtCNF_dagRes_poly_ub (n : Nat) (hn : 1 ≤ n) :
    ∃ π : DAGResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n := by
  obtain ⟨π_reg, hsz⟩ := gtCNF_regularRes_poly_refutation n hn
  exact ⟨regularRes_to_dagRes π_reg, by rw [regularRes_to_dagRes_size]; exact hsz⟩

private theorem cnfSize_append_eq {n : Nat} (xs ys : CNF n) :
    cnfSize (xs ++ ys) = cnfSize xs + cnfSize ys := by
  induction xs with
  | nil => simp [cnfSize]
  | cons c cs ih => simp [cnfSize, ih, Nat.add_assoc]

private theorem flatMap_length_le_mul {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hf : ∀ a ∈ l, (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := hf a List.mem_cons_self
      have has := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      omega

/-- **Cubic CNF Size Bound on `gtCNF n` (`cnfSize_gtCNF_le`):**
For every `n : Nat`, `cnfSize (gtCNF n) ≤ 9 * (n + 1) ^ 3`. -/
theorem cnfSize_gtCNF_le (n : Nat) : cnfSize (gtCNF n) ≤ 9 * (n + 1) ^ 3 := by
  dsimp only [gtCNF]
  rw [cnfSize_append_eq, cnfSize_append_eq]
  have hasym_len : (gtAsymClauses n).length ≤ n * n := by
    dsimp only [gtAsymClauses]
    have h1 := flatMap_length_le_mul (List.finRange n)
      (fun i => ((List.finRange n).filter (fun j => decide (j ≠ i))).map (gtAsymClause n i)) n
      (fun i _ => by
        rw [List.length_map]
        exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
    simpa only [List.length_finRange] using h1
  have hasym_sz : cnfSize (gtAsymClauses n) ≤ (gtAsymClauses n).length * 3 := by
    refine cnfSize_le 3 (gtAsymClauses n) fun c hc => ?_
    dsimp only [gtAsymClauses] at hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hci
    simp [gtAsymClause]
  have htrans_len : (gtTransClauses n).length ≤ n * (n * n) := by
    dsimp only [gtTransClauses]
    have h1 := flatMap_length_le_mul (List.finRange n)
      (fun i => ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
        ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map fun k =>
          gtTransClause n i j k) (n * n)
      (fun i _ => by
        have h2 := flatMap_length_le_mul ((List.finRange n).filter (fun j => decide (j ≠ i)))
          (fun j => ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map
            fun k => gtTransClause n i j k) n
          (fun j _ => by
            rw [List.length_map]
            exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
        have hfl : ((List.finRange n).filter (fun j => decide (j ≠ i))).length ≤ n :=
          le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        exact le_trans h2 (Nat.mul_le_mul_right n hfl))
    simpa only [List.length_finRange] using h1
  have htrans_sz : cnfSize (gtTransClauses n) ≤ (gtTransClauses n).length * 4 := by
    refine cnfSize_le 4 (gtTransClauses n) fun c hc => ?_
    dsimp only [gtTransClauses] at hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hci
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcj
    simp [gtTransClause]
  have hnm_len : (gtNoMaxClauses n).length = n := by
    simp [gtNoMaxClauses]
  have hnm_sz : cnfSize (gtNoMaxClauses n) ≤ (gtNoMaxClauses n).length * (n + 1) := by
    refine cnfSize_le (n + 1) (gtNoMaxClauses n) fun c hc => ?_
    dsimp only [gtNoMaxClauses] at hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [gtNoMaxClause]
    rw [List.length_map]
    have hfl : ((List.finRange n).filter (fun j => decide (j ≠ i))).length ≤ n :=
      le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
    omega
  rw [hnm_len] at hnm_sz
  have h1 : (gtAsymClauses n).length * 3 ≤ n * n * 3 := Nat.mul_le_mul_right 3 hasym_len
  have h2 : (gtTransClauses n).length * 4 ≤ n * (n * n) * 4 := Nat.mul_le_mul_right 4 htrans_len
  nlinarith

/-- **Polynomial-Size `PCR_F` Refutation of `gtCNF n` Over Every Field (`gtCNF_pcr_poly_ub`):**
Over every `[Field F]`, there exist uniform constants `C, d` (`1 ≤ d`) such that for every `n ≥ 1`,
`gtCNF n` admits a `PCRProof F` of monomial size at most `C * (n + 2) ^ d`. -/
theorem gtCNF_pcr_poly_ub (F : Type) [Field F] :
    ∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 1 ≤ n →
      ∃ π : PCRProof F (gtCNF n), π.size ≤ C * (n + 2) ^ d := by
  obtain ⟨C₀, d₀, hsim⟩ := pcr_p_simulates_dagRes F
  refine ⟨C₀ * 15 ^ d₀, 3 * d₀ + 1, by omega, fun n hn => ?_⟩
  obtain ⟨π_dag, hdag⟩ := gtCNF_dagRes_poly_ub n hn
  obtain ⟨π_pcr, hpcr⟩ := hsim π_dag
  refine ⟨π_pcr, ?_⟩
  change π_pcr.size ≤ C₀ * (π_dag.size + cnfSize (gtCNF n) + n * n + 2) ^ d₀ at hpcr
  have hcs := cnfSize_gtCNF_le n
  have hbase : π_dag.size + cnfSize (gtCNF n) + n * n + 2 ≤ 15 * (n + 2) ^ 3 := by
    have h1 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : n * n + n + 2 ≤ 2 * (n + 2) ^ 3 := by nlinarith
    nlinarith
  have hpow : (π_dag.size + cnfSize (gtCNF n) + n * n + 2) ^ d₀ ≤ (15 * (n + 2) ^ 3) ^ d₀ :=
    Nat.pow_le_pow_left hbase d₀
  have hpow2 : (15 * (n + 2) ^ 3) ^ d₀ = 15 ^ d₀ * (n + 2) ^ (3 * d₀) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hmono : (n + 2) ^ (3 * d₀) ≤ (n + 2) ^ (3 * d₀ + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc π_pcr.size
      ≤ C₀ * (π_dag.size + cnfSize (gtCNF n) + n * n + 2) ^ d₀ := hpcr
    _ ≤ C₀ * (15 * (n + 2) ^ 3) ^ d₀ := Nat.mul_le_mul_left C₀ hpow
    _ = (C₀ * 15 ^ d₀) * (n + 2) ^ (3 * d₀) := by rw [hpow2, Nat.mul_assoc]
    _ ≤ (C₀ * 15 ^ d₀) * (n + 2) ^ (3 * d₀ + 1) := Nat.mul_le_mul_left _ hmono

/-- The total linear-order assignment on `Fin n` placing element `i` as the unique maximum and
ordering all elements `a ≠ i` by their natural index `a.val < b.val`. It satisfies every clause of
`gtCNF n` except `gtNoMaxClause n i`. -/
def gtMaxAssign (n : Nat) (i : Fin n) : Assignment (n * n) :=
  fun v =>
    let p := decodeGtVar n v
    decide (p.1 ≠ i ∧ (p.2 = i ∨ p.1.val < p.2.val))

private theorem gtMaxAssign_gtVar (n : Nat) (i a b : Fin n) :
    gtMaxAssign n i (gtVar n a b) = decide (a ≠ i ∧ (b = i ∨ a.val < b.val)) := by
  simp [gtMaxAssign]

private theorem gtMaxAssign_satisfies_other_clauses {n : Nat} (i : Fin n)
    {c : Clause (n * n)} (hc : c ∈ gtCNF n) (hfalse : c.eval (gtMaxAssign n i) = false) :
    c = gtNoMaxClause n i := by
  dsimp only [gtCNF] at hc
  rw [List.mem_append, List.mem_append] at hc
  rcases hc with (hasym | htrans) | hnm
  · exfalso
    dsimp only [gtAsymClauses] at hasym
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hasym
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp only [gtAsymClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff, beq_false, Bool.not_eq_false', gtMaxAssign_gtVar,
      decide_eq_true_eq] at hfalse
    rcases hfalse with ⟨⟨hai, hbi | hab⟩, ⟨hbi', hai' | hba⟩⟩
    · exact hbi' hbi
    · exact hbi' hbi
    · exact hai hai'
    · omega
  · exfalso
    dsimp only [gtTransClauses] at htrans
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp htrans
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    simp only [gtTransClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff, beq_false, beq_true, Bool.not_eq_false', gtMaxAssign_gtVar,
      decide_eq_true_eq, decide_eq_false_iff_not] at hfalse
    rcases hfalse with ⟨⟨hai, hbi | hab⟩, ⟨hbi', hdi | hbd⟩, hnot⟩
    · exact hbi' hbi
    · exact hbi' hbi
    · exact hnot ⟨hai, Or.inl hdi⟩
    · exact hnot ⟨hai, Or.inr (Nat.lt_trans hab hbd)⟩
  · dsimp only [gtNoMaxClauses] at hnm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hnm
    by_cases hai : a = i
    · rw [hai]
    · exfalso
      have hmem_lit : (⟨gtVar n a i, true⟩ : Lit (n * n)) ∈ gtNoMaxClause n a := by
        dsimp only [gtNoMaxClause]
        exact List.mem_map.mpr ⟨i, List.mem_filter.mpr
          ⟨List.mem_finRange i, decide_eq_true (Ne.symm hai)⟩, rfl⟩
      have hlit_eval : (⟨gtVar n a i, true⟩ : Lit (n * n)).eval (gtMaxAssign n i) = true := by
        simp [Lit.eval, gtMaxAssign_gtVar, hai]
      have hctrue : (gtNoMaxClause n a).eval (gtMaxAssign n i) = true :=
        List.any_eq_true.mpr ⟨⟨gtVar n a i, true⟩, hmem_lit, hlit_eval⟩
      rw [hctrue] at hfalse
      cases hfalse

private theorem length_filter_ne_nodup {α : Type} [DecidableEq α] (x : α) :
    ∀ (xs : List α), xs.Nodup → x ∈ xs → (xs.filter (fun y => decide (y ≠ x))).length + 1 = xs.length
  | [], _, hmem => by cases hmem
  | a :: as, hnd, hmem => by
      rw [List.nodup_cons] at hnd
      rw [List.filter_cons, List.length_cons]
      by_cases hax : a = x
      · subst hax
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hall : as.filter (fun y => decide (y ≠ a)) = as :=
          List.filter_eq_self.mpr fun y hy => decide_eq_true fun hya => hnd.1 (hya ▸ hy)
        rw [hall]
      · simp only [decide_eq_true hax, ↓reduceIte, List.length_cons]
        have hmem_as : x ∈ as := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hax
          · exact h
        have ih := length_filter_ne_nodup x as hnd.2 hmem_as
        omega

/-- **Exact `2 ^ (n - 1)` Monomial Size of Every No-Maximum Clause in `PC_R`
(`gtNoMaxClause_pc_size_eq_two_pow`):**
Over every nontrivial commutative ring `R` and every `i : Fin n`, the Boolean encoding
`clausePoly R (gtNoMaxClause n i)` has exactly `2 ^ (n - 1)` nonzero monomials. -/
theorem gtNoMaxClause_pc_size_eq_two_pow (R : Type) [CommRing R] [Nontrivial R]
    {n : Nat} (i : Fin n) :
    polySize (clausePoly R (gtNoMaxClause n i)) = 2 ^ (n - 1) := by
  let vs : List (Fin (n * n)) :=
    ((List.finRange n).filter (fun j => decide (j ≠ i))).map (gtVar n i)
  have hcl : gtNoMaxClause n i = posClause vs := by
    dsimp only [gtNoMaxClause, posClause, vs]
    rw [List.map_map]
    rfl
  have hnd : vs.Nodup := by
    dsimp only [vs]
    refine List.Nodup.map (fun a b hab => (gtVar_injective hab).2) ?_
    exact (List.nodup_finRange n).filter _
  have hlen : vs.length = n - 1 := by
    dsimp only [vs]
    rw [List.length_map]
    have h1 := length_filter_ne_nodup i (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
    rw [List.length_finRange] at h1
    omega
  rw [hcl, posClause_pc_size_eq_two_pow hnd, hlen]

/-- **Unconditional Exponential `PC_R` Lower Bound on `gtCNF n` (`gtCNF_pc_exp_lb`):**
Over every nontrivial commutative ring `R` and every `n ≥ 1`, every Polynomial Calculus refutation
(without twin variables) of `gtCNF n` must derive every no-maximum clause `gtNoMaxClause n i` and
therefore has monomial size at least `2 ^ (n - 1) + 1`. -/
theorem gtCNF_pc_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat) (hn : 1 ≤ n)
    (π : PCProof R ((gtCNF n).map (clausePoly R))) :
    2 ^ (n - 1) + 1 ≤ π.size := by
  let i0 : Fin n := ⟨0, by omega⟩
  let cnf := gtCNF n
  let ax := cnf.map (clausePoly R)
  have hmem_acc : ∀ (acc : List (MvPolynomial (Fin (n * n)) R)) (ss : List (PCStep R (n * n)))
      (p : MvPolynomial (Fin (n * n)) R), p ∈ acc → p ∈ pcLinesAux ax acc ss := by
    intro acc ss p hp
    induction ss generalizing acc with
    | nil => exact hp
    | cons s ss ih =>
        exact ih (acc ++ [pcEvalStep ax acc s]) (List.mem_append_left _ hp)
  have hex : ∃ q ∈ pcLines ax π.steps, q = clausePoly R (gtNoMaxClause n i0) := by
    by_contra hno_raw
    have hno : ∀ q ∈ pcLines ax π.steps, q ≠ clausePoly R (gtNoMaxClause n i0) :=
      fun q hq heq => hno_raw ⟨q, hq, heq⟩
    let α := gtMaxAssign n i0
    let aR : Fin (n * n) → R := boolAssign R α
    have hzero : ∀ (acc : List (MvPolynomial (Fin (n * n)) R)) (ss : List (PCStep R (n * n))),
        (∀ p ∈ acc, MvPolynomial.eval aR p = 0) →
        (∀ q ∈ pcLinesAux ax acc ss, q ≠ clausePoly R (gtNoMaxClause n i0)) →
        ∀ p ∈ pcLinesAux ax acc ss, MvPolynomial.eval aR p = 0 := by
      intro acc ss
      induction ss generalizing acc with
      | nil => intro hacc _; exact hacc
      | cons s ss ih =>
          intro hacc hne
          dsimp only [pcLinesAux] at hne ⊢
          refine ih (acc ++ [pcEvalStep ax acc s]) ?_ hne
          intro p hp
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hacc p hp
          · have hstep_mem : pcEvalStep ax acc s ∈ pcLinesAux ax (acc ++ [pcEvalStep ax acc s]) ss :=
              hmem_acc (acc ++ [pcEvalStep ax acc s]) ss _
                (List.mem_append_right _ List.mem_cons_self)
            have hstep_ne : pcEvalStep ax acc s ≠ clausePoly R (gtNoMaxClause n i0) :=
              hne _ hstep_mem
            cases s with
            | axiomStep j =>
                dsimp only [pcEvalStep] at hstep_ne ⊢
                by_cases hj : j < cnf.length
                · have hget : ax.getD j 0 = clausePoly R (cnf[j]'hj) := by
                    dsimp only [ax]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
                  rw [hget] at hstep_ne ⊢
                  have hc_ne : cnf[j]'hj ≠ gtNoMaxClause n i0 :=
                    fun heq => hstep_ne (congrArg (clausePoly R) heq)
                  have hc_true : (cnf[j]'hj).eval α = true := by
                    cases hev : (cnf[j]'hj).eval α with
                    | true => rfl
                    | false =>
                        exact absurd (gtMaxAssign_satisfies_other_clauses i0
                          (List.getElem_mem hj) hev) hc_ne
                  dsimp only [aR]
                  rw [eval_clausePoly, hc_true]
                  rfl
                · have hget : ax.getD j 0 = 0 := by
                    dsimp only [ax]
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_none (by rw [List.length_map]; omega), Option.getD_none]
                  rw [hget, map_zero]
            | boolStep v =>
                dsimp only [pcEvalStep, aR]
                exact eval_boolAxiom α v
            | lincomb a i b j =>
                dsimp only [pcEvalStep]
                have hi : MvPolynomial.eval aR (acc.getD i 0) = 0 := by
                  rw [List.getD_eq_getElem?_getD]
                  cases hgi : acc[i]? with
                  | none => simp
                  | some q => exact hacc q (List.mem_of_getElem? hgi)
                have hj : MvPolynomial.eval aR (acc.getD j 0) = 0 := by
                  rw [List.getD_eq_getElem?_getD]
                  cases hgj : acc[j]? with
                  | none => simp
                  | some q => exact hacc q (List.mem_of_getElem? hgj)
                rw [map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
                  map_mul, map_mul, hi, hj, mul_zero, mul_zero, add_zero]
            | mulVar i v =>
                dsimp only [pcEvalStep]
                have hi : MvPolynomial.eval aR (acc.getD i 0) = 0 := by
                  rw [List.getD_eq_getElem?_getD]
                  cases hgi : acc[i]? with
                  | none => simp
                  | some q => exact hacc q (List.mem_of_getElem? hgi)
                rw [map_mul, hi, mul_zero]
    have h1_mem : (1 : MvPolynomial (Fin (n * n)) R) ∈ pcLines ax π.steps :=
      List.mem_of_getLast? π.last_one
    have h1_zero := hzero [] π.steps (fun _ h => by cases h) hno 1 h1_mem
    rw [map_one] at h1_zero
    exact one_ne_zero h1_zero
  obtain ⟨q, hq_mem, hq_eq⟩ := hex
  have hsum_ge : ∀ (xs : List (MvPolynomial (Fin (n * n)) R)),
      q ∈ xs → polySize q ≤ (xs.map polySize).sum := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
        intro hx
        rw [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | hxs
        · omega
        · have := ih hxs; omega
  have hsz_q : polySize q = 2 ^ (n - 1) := by
    rw [hq_eq]
    exact gtNoMaxClause_pc_size_eq_two_pow R i0
  have hsum := hsum_ge (pcLines ax π.steps) hq_mem
  dsimp only [PCProof.size]
  change 2 ^ (n - 1) + 1 ≤ ((pcLines ax π.steps).map polySize).sum + 1
  omega

/-- **Unconditional Exponential `AlgNS_R` Lower Bound on `gtCNF n` (`gtCNF_algNS_exp_lb`):**
Over every nontrivial commutative ring `R` and every `n ≥ 1`, every algebraic Nullstellensatz
refutation of `gtCNF n` has monomial size at least `2 ^ (n - 1) + 1`. -/
theorem gtCNF_algNS_exp_lb (R : Type) [CommRing R] [Nontrivial R] (n : Nat) (hn : 1 ≤ n)
    (π : AlgNSRefutation R ((gtCNF n).map (clausePoly R))) :
    2 ^ (n - 1) + 1 ≤ π.size := by
  let i0 : Fin n := ⟨0, by omega⟩
  let cnf := gtCNF n
  let ax := cnf.map (clausePoly R)
  have hex : ∃ j : Fin ax.length,
      cnf[j.val]'(by have := j.isLt; simp only [ax, List.length_map] at this; exact this) =
        gtNoMaxClause n i0 ∧
      π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) ≠ 0 := by
    by_contra hno_raw
    have hno : ∀ j : Fin ax.length,
        cnf[j.val]'(by have := j.isLt; simp only [ax, List.length_map] at this; exact this) =
          gtNoMaxClause n i0 →
        π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt) = 0 := by
      intro j hj
      by_contra hne
      exact hno_raw ⟨j, hj, hne⟩
    let α := gtMaxAssign n i0
    let aR : Fin (n * n) → R := boolAssign R α
    have hev := congrArg (MvPolynomial.eval aR) π.sum_eq_one
    rw [map_add, map_sum, map_sum, map_one] at hev
    have hsum1 : ∑ j : Fin ax.length,
        MvPolynomial.eval aR ((π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * ax[j.val]) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_mul]
      have hj_lt : j.val < cnf.length := by
        have := j.isLt; simp only [ax, List.length_map] at this; exact this
      have hax_eq : ax[j.val] = clausePoly R (cnf[j.val]'hj_lt) := by
        simp [ax]
      by_cases hnm : cnf[j.val]'hj_lt = gtNoMaxClause n i0
      · rw [hno j hnm, map_zero, zero_mul]
      · have htrue : (cnf[j.val]'hj_lt).eval α = true := by
          cases heval : (cnf[j.val]'hj_lt).eval α with
          | true => rfl
          | false =>
              exact absurd (gtMaxAssign_satisfies_other_clauses i0 (List.getElem_mem hj_lt) heval) hnm
        rw [hax_eq]
        dsimp only [aR]
        rw [eval_clausePoly, htrue]
        simp
    have hsum2 : ∑ v : Fin (n * n),
        MvPolynomial.eval aR (π.boolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [map_mul]
      dsimp only [aR]
      rw [eval_boolAxiom α v, mul_zero]
    rw [hsum1, hsum2, add_zero] at hev
    exact zero_ne_one hev
  obtain ⟨j0, hj0_eq, hj0_ne⟩ := hex
  have hp_pos : 1 ≤ polySize (π.axPolys[j0.val]'(by rw [π.axLen]; exact j0.isLt)) := by
    dsimp only [polySize]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      (fun he => hj0_ne (MvPolynomial.support_eq_empty.mp he)))
  have hj0_lt : j0.val < cnf.length := by
    have := j0.isLt; simp only [ax, List.length_map] at this; exact this
  have hax_sz : polySize ax[j0.val] = 2 ^ (n - 1) := by
    have hax_eq : ax[j0.val] = clausePoly R (gtNoMaxClause n i0) := by
      simp [ax, hj0_eq]
    rw [hax_eq]
    exact gtNoMaxClause_pc_size_eq_two_pow R i0
  have hsingle : polySize (π.axPolys[j0.val]'(by rw [π.axLen]; exact j0.isLt)) * polySize ax[j0.val] ≤
      ∑ j : Fin ax.length,
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize ax[j.val] :=
    Finset.single_le_sum (f := fun j : Fin ax.length =>
      polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize ax[j.val])
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
  have hmul : 2 ^ (n - 1) ≤
      polySize (π.axPolys[j0.val]'(by rw [π.axLen]; exact j0.isLt)) * polySize ax[j0.val] := by
    rw [hax_sz]
    calc 2 ^ (n - 1) = 1 * 2 ^ (n - 1) := (Nat.one_mul _).symm
      _ ≤ polySize (π.axPolys[j0.val]'(by rw [π.axLen]; exact j0.isLt)) * 2 ^ (n - 1) :=
          Nat.mul_le_mul_right _ hp_pos
  dsimp only [AlgNSRefutation.size]
  change 2 ^ (n - 1) + 1 ≤ (∑ j : Fin ax.length,
    polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize ax[j.val]) +
    (∑ i : Fin (n * n), polySize (π.boolPolys i) * 2) + 1
  omega

/-- **Three-Formula Ordering-Principle Synthesis (`mgtCNF_and_xorSubst_ordering_synthesis`):**
Over every `[Field F]`:
1. `gtCNF n` (`n ≥ 1`): `O(n^3)` `DAGRes` and polynomial-size `PCR_F`, yet `≥ 2 ^ (n - 1)` `TreeRes`
   and `≥ 2 ^ (n - 1) + 1` `PC_F` (without twin variables) and `AlgNS_F` monomial size;
2. `mgtCNF (explicitMGTGraph n)` (`n ≥ 12288`): `O(n^3 log n)` `PCR_F` monomial size
   (`≤ 48 (n + 1)^3 (log₂ n + 2)`), yet `> n / 512` `PC_F` and `PCR_F` refutation degree;
3. `xorSubstCNF (mgtCNF (explicitMGTGraph n))` (`n ≥ 12288`): width `≤ 44`, `> n / 512` `PCR_F`
   degree, AND exponential `≥ 2 ^ (n / 3072)` `PCR_F` monomial size — breaking the quadratic `d^2 / N`
   barrier over every field. -/
theorem mgtCNF_and_xorSubst_ordering_synthesis (F : Type) [Field F] :
    (∀ n : Nat, 1 ≤ n →
      (gtCNF n).Unsatisfiable ∧
      (∃ π : DAGResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      (∀ t : TreeResProof (gtCNF n), 2 ^ (n - 1) ≤ t.tree.size) ∧
      (∀ π : PCProof F ((gtCNF n).map (clausePoly F)), 2 ^ (n - 1) + 1 ≤ π.size) ∧
      (∀ π : AlgNSRefutation F ((gtCNF n).map (clausePoly F)), 2 ^ (n - 1) + 1 ≤ π.size)) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 1 ≤ n →
      ∃ π : PCRProof F (gtCNF n), π.size ≤ C * (n + 2) ^ d) ∧
    (∀ n : Nat, 12288 ≤ n →
      let G := explicitMGTGraph n
      (∃ π : PCRProof F (mgtCNF G), π.size ≤ 48 * (n + 1) ^ 3 * (Nat.log2 n + 2)) ∧
      (∀ π : PCProof F ((mgtCNF G).map (clausePoly F)), n / 512 < π.deg) ∧
      (∀ π : PCRProof F (mgtCNF G), n / 512 < π.deg) ∧
      cnfMaxLen (xorSubstCNF (mgtCNF G)) ≤ 44 ∧
      (∀ π : PCRProof F (xorSubstCNF (mgtCNF G)),
        n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size)) := by
  refine ⟨fun n hn => ?_, gtCNF_pcr_poly_ub F, fun n hn => ?_⟩
  · refine ⟨(gtCNF_unsat n hn).1, gtCNF_dagRes_poly_ub n hn,
      fun t => (gtCNF_treeRes_exp_lower_bound n t).2.1,
      gtCNF_pc_exp_lb F n hn, gtCNF_algNS_exp_lb F n hn⟩
  · let G := explicitMGTGraph n
    have hml := mgtCNF_xorSubst_pcr_exp_size_lb F hn
    exact ⟨mgtCNF_pcr_poly_refutation F G (by omega),
      fun π => mgtCNF_explicit_pc_deg_lb (by omega) π,
      fun π => mgtCNF_explicit_pcr_deg_lb (by omega) π,
      hml.2.1,
      hml.2.2.2⟩

/-! ## Section 2: Pebbling Contradictions (`pebCNF G`, `pebXorCNF G`, and `xorSubstCNF (pebCNF G)`) -/

/-- **Exact Clause-Set Equivalence `pebXorCNF G ↔ xorSubstCNF (pebCNF G)`
(`mem_pebXorCNF_iff_mem_xorSubst_pebCNF`):**
For every `PebDAG G`, the specialized XOR-pebbling formula `pebXorCNF G` and the generic
XOR-substitution `xorSubstCNF (pebCNF G)` contain the exact same set of clauses (not merely up to
literal permutation). -/
theorem mem_pebXorCNF_iff_mem_xorSubst_pebCNF (G : PebDAG) (c : Clause (2 * G.numVerts)) :
    c ∈ pebXorCNF G ↔ c ∈ xorSubstCNF (pebCNF G) := by
  have htrue : ∀ (v : Fin G.numVerts),
      c ∈ pebXorTrueClauses G v ↔ c ∈ xorSubstClause [⟨v, true⟩] := by
    intro v
    simp only [pebXorTrueClauses, xorSubstClause, xorVarX, xorVarY, xorL, xorR,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, Bool.not_true]
  have hfalse : ∀ (v : Fin G.numVerts),
      c ∈ pebXorFalseClauses G v ↔ c ∈ xorSubstClause [⟨v, false⟩] := by
    intro v
    simp only [pebXorFalseClauses, xorSubstClause, xorVarX, xorVarY, xorL, xorR,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, Bool.not_false]
  have hintern : ∀ (u w v : Fin G.numVerts),
      c ∈ pebXorInternalClauses G u w v ↔
        c ∈ xorSubstClause [⟨u, false⟩, ⟨w, false⟩, ⟨v, true⟩] := by
    intro u w v
    simp only [pebXorInternalClauses, pebXorPropClause, xorSubstClause,
      xorVarX, xorVarY, xorL, xorR, List.product, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false, Bool.not_false, Bool.not_true]
    tauto
  dsimp only [pebXorCNF, xorSubstCNF, pebCNF]
  rw [List.mem_append, List.mem_flatMap, List.mem_flatMap]
  constructor
  · rintro (⟨v, hv, hcv⟩ | hsink)
    · refine ⟨pebVertexClause G v,
        List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_⟩
      dsimp only [pebXorVertexClauses, pebVertexClause] at hcv ⊢
      cases hpar : G.parents v with
      | none => rw [hpar] at hcv; exact (htrue v).mp hcv
      | some uw => rw [hpar] at hcv; exact (hintern uw.1 uw.2 v).mp hcv
    · exact ⟨pebSinkClause G, List.mem_append_right _ List.mem_cons_self, (hfalse G.sink).mp hsink⟩
  · rintro ⟨cl, hcl, hc⟩
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hcl
    rcases hcl with ⟨v, hv, rfl⟩ | rfl
    · refine Or.inl ⟨v, hv, ?_⟩
      dsimp only [pebXorVertexClauses, pebVertexClause] at hc ⊢
      cases hpar : G.parents v with
      | none => rw [hpar] at hc; exact (htrue v).mpr hc
      | some uw => rw [hpar] at hc; exact (hintern uw.1 uw.2 v).mpr hc
    · exact Or.inr ((hfalse G.sink).mpr hc)

/-- **Subset Monotonicity of `DAGResProof` (`dagResProof_of_subset`):**
If every clause of `cnf₁` belongs to `cnf₂`, then any `DAGResProof cnf₁` is immediately a
`DAGResProof cnf₂` with the exact same step list, proof size, and proof width. -/
def dagResProof_of_subset {n : Nat} {cnf₁ cnf₂ : CNF n} (hsub : ∀ c, c ∈ cnf₁ → c ∈ cnf₂)
    (π : DAGResProof cnf₁) : DAGResProof cnf₂ where
  steps := π.steps
  valid := by
    have hmono : ∀ (prev : List (Clause n)) (ss : List (DAGResStep n)),
        dagStepsValid cnf₁ prev ss = true → dagStepsValid cnf₂ prev ss = true := by
      intro prev ss
      induction ss generalizing prev with
      | nil => intro _; rfl
      | cons s ss ih =>
          intro h
          simp only [dagStepsValid, Bool.and_eq_true] at h ⊢
          refine ⟨?_, ih _ h.2⟩
          cases s with
          | axiomClause c =>
              simp only [DAGResStep.isValid, decide_eq_true_eq] at h ⊢
              exact hsub c h.1
          | weaken idx c => exact h.1
          | resolve v iL iR c => exact h.1
    exact hmono [] π.steps π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- **Linear-Size, Constant-Width `DAGRes` Refutation of `xorSubstCNF (pebCNF G)`
(`xorSubst_pebCNF_dagRes_linear_const_width`):**
For every `PebDAG G`, `xorSubstCNF (pebCNF G)` has clause length `≤ 6` and admits a `DAGResProof`
of size at most `26 * G.numVerts + 6` and width at most `6`. -/
theorem xorSubst_pebCNF_dagRes_linear_const_width (G : PebDAG) :
    cnfMaxLen (xorSubstCNF (pebCNF G)) ≤ 6 ∧
    ∃ π : DAGResProof (xorSubstCNF (pebCNF G)),
      π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6 := by
  have hmax : cnfMaxLen (xorSubstCNF (pebCNF G)) ≤ 6 := by
    have hpeb : cnfMaxLen (pebCNF G) ≤ 3 :=
      cnfMaxLen_le_of_all fun c hc => pebCNF_clause_length_le_3 hc
    have h2 := cnfMaxLen_xorSubstCNF_le (pebCNF G)
    omega
  obtain ⟨π_cfg, hlen, hwid⟩ := pebXorCNF_linear_length_const_width G
  let π_dag0 := resConfig_to_dagRes π_cfg
  have hspec := resConfig_to_dagRes_spec π_cfg
  let π_dag := dagResProof_of_subset
    (fun c hc => (mem_pebXorCNF_iff_mem_xorSubst_pebCNF G c).mp hc) π_dag0
  refine ⟨hmax, π_dag, ?_, ?_⟩
  · change π_dag0.size ≤ 26 * G.numVerts + 6
    dsimp only [π_dag0]; omega
  · change π_dag0.width ≤ 6
    dsimp only [π_dag0]; omega

/-- **Linear-Size, Constant-Degree `PCR_F` and `PC_F` Refutations of `xorSubstCNF (pebCNF G)`
(`xorSubst_pebCNF_pcr_linear_const_deg`):**
Over every `[Field F]` and every `PebDAG G`, `xorSubstCNF (pebCNF G)` admits a `PCRProof F` of
degree at most `7` and step length at most `49 * (26 * G.numVerts + 6) + 1`, and a `PCProof F` of
degree at most `7`. -/
theorem xorSubst_pebCNF_pcr_linear_const_deg (F : Type) [Field F] (G : PebDAG) :
    (∃ π : PCRProof F (xorSubstCNF (pebCNF G)),
      π.deg ≤ 7 ∧ π.steps.length ≤ 49 * (26 * G.numVerts + 6) + 1) ∧
    (∃ π : PCProof F ((xorSubstCNF (pebCNF G)).map (clausePoly F)), π.deg ≤ 7) := by
  obtain ⟨hmax, π_dag, hsz, hwid⟩ := xorSubst_pebCNF_dagRes_linear_const_width G
  have hconv := dagRes_width_to_pcr_and_pc_degree F π_dag
  have hD : max (π_dag.width + 1) (cnfMaxLen (xorSubstCNF (pebCNF G))) ≤ 7 := by omega
  obtain ⟨π_pcr, hpcr_deg, hpcr_len⟩ := hconv.1
  obtain ⟨π_pc, hpc_deg⟩ := hconv.2.1
  refine ⟨⟨π_pcr, le_trans hpcr_deg hD, ?_⟩, ⟨π_pc, le_trans hpc_deg hD⟩⟩
  have hm : max (cnfMaxLen (xorSubstCNF (pebCNF G)) * (cnfMaxLen (xorSubstCNF (pebCNF G)) + 2) + 1)
      (3 * π_dag.width + 6) ≤ 49 := by
    have h1 : cnfMaxLen (xorSubstCNF (pebCNF G)) * (cnfMaxLen (xorSubstCNF (pebCNF G)) + 2) + 1 ≤
        6 * (6 + 2) + 1 := by
      have := Nat.mul_le_mul hmax (Nat.add_le_add_right hmax 2)
      omega
    omega
  have hmul : π_dag.size *
      max (cnfMaxLen (xorSubstCNF (pebCNF G)) * (cnfMaxLen (xorSubstCNF (pebCNF G)) + 2) + 1)
        (3 * π_dag.width + 6) ≤ (26 * G.numVerts + 6) * 49 :=
    Nat.mul_le_mul hsz hm
  omega

private theorem algNS_bdeg_id_le_deg {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : AlgNSRefutation R axioms) :
    π.bdeg id ≤ π.deg := by
  have hmono_le : ∀ (μ : Fin n →₀ Nat), monoBdeg id μ ≤ μ.sum (fun _ e => e) := by
    intro μ
    dsimp only [monoBdeg]
    rw [Finset.image_id, Finsupp.sum]
    calc μ.support.card
        = ∑ _ ∈ μ.support, (1 : Nat) := by simp
      _ ≤ ∑ v ∈ μ.support, μ v := Finset.sum_le_sum fun v hv =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hpoly_le : ∀ (p : MvPolynomial (Fin n) R), polyBdeg id p ≤ polyDeg p := by
    intro p
    dsimp only [polyBdeg, polyDeg, MvPolynomial.totalDegree]
    exact Finset.sup_mono_fun fun μ _ => hmono_le μ
  dsimp only [AlgNSRefutation.bdeg, AlgNSRefutation.deg]
  refine max_le ?_ ?_
  · refine le_trans ?_ (le_max_left _ _)
    refine Finset.sup_mono_fun fun j _ => ?_
    split_ifs
    · exact Nat.le_refl 0
    · exact Nat.add_le_add (hpoly_le _) (hpoly_le _)
  · refine le_trans ?_ (le_max_right _ _)
    refine Finset.sup_mono_fun fun i _ => ?_
    split_ifs
    · exact Nat.le_refl 0
    · have h := hpoly_le (π.boolPolys i)
      omega

/-- **Unconditional `Ω(h)` Static `AlgNS_R` Degree Lower Bound on `xorSubstCNF (pebCNF (pyrPebDAG h))`
(`xorSubst_pyrPeb_algNS_deg_lb`):**
Over every nontrivial commutative ring `R` and every pyramid height `h ≥ 1`, every algebraic
Nullstellensatz refutation of `xorSubstCNF (pebCNF (pyrPebDAG h hh))` requires degree at least `h`. -/
theorem xorSubst_pyrPeb_algNS_deg_lb (R : Type) [CommRing R] [Nontrivial R]
    (h : Nat) (hh : 1 ≤ h)
    (π : AlgNSRefutation R ((xorSubstCNF (pebCNF (pyrPebDAG h hh))).map (clausePoly R))) :
    h ≤ π.deg := by
  obtain ⟨π', hdeg⟩ := flmnv_xorSubst_algNS_degree_pullback π
  have hb := pyrPeb_ns_bdeg_lb R h hh π'
  have hbd := algNS_bdeg_id_le_deg π'
  omega

/-- **Pebbling XOR-Substitution Synthesis Across Degree, Size, and Monomial Space
(`pebbling_xor_algNS_vs_pcr_and_space_synthesis`):**
Over every `[Field F]`:
1. For every `PebDAG G`, `pebXorCNF G` and `xorSubstCNF (pebCNF G)` have the exact same clause set
   and admit linear-size, constant-width (`≤ 6`) `DAGRes` and linear-size, constant-degree (`≤ 7`
   in `PCRProof F`, `≤ 6` in `PCRSpaceProof F`) refutations;
2. On `xorSubstCNF (pebCNF (pyrPebDAG h hh))`, static `AlgNS_F` requires degree `≥ h` despite
   dynamic `PCR_F` having degree `≤ 7` and linear step length;
3. On `pebXorCNF (treePebDAG h hh)` (`2 ≤ h`), dynamic `PCR_F` has degree `≤ 6` and linear step
   length (`≤ 1000 * |G| + 200`), yet `PCR_F` monomial space satisfies `h / 2 ≤ 4 * s + 4` and
   `NS_F` monomial space satisfies `h / 2 ≤ 4 * s + 28`. -/
theorem pebbling_xor_algNS_vs_pcr_and_space_synthesis (F : Type) [Field F] :
    (∀ G : PebDAG,
      (∀ c, c ∈ pebXorCNF G ↔ c ∈ xorSubstCNF (pebCNF G)) ∧
      cnfMaxLen (xorSubstCNF (pebCNF G)) ≤ 6 ∧
      (∃ π : DAGResProof (xorSubstCNF (pebCNF G)), π.size ≤ 26 * G.numVerts + 6 ∧ π.width ≤ 6) ∧
      (∃ π : PCRProof F (xorSubstCNF (pebCNF G)),
        π.deg ≤ 7 ∧ π.steps.length ≤ 49 * (26 * G.numVerts + 6) + 1) ∧
      (∃ π : PCRSpaceProof F (pebXorCNF G),
        π.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree π ≤ 6)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      (∀ π : AlgNSRefutation F ((xorSubstCNF (pebCNF (pyrPebDAG h hh))).map (clausePoly F)),
        h ≤ π.deg) ∧
      (∃ π : PCRProof F (xorSubstCNF (pebCNF (pyrPebDAG h hh))),
        π.deg ≤ 7 ∧ π.steps.length ≤ 49 * (26 * (pyrPebDAG h hh).numVerts + 6) + 1)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h) (_hh2 : 2 ≤ h),
      let G := treePebDAG h hh
      cnfWidth (pebXorCNF G) ≤ 6 ∧
      (∃ p_res : DAGResProof (pebXorCNF G), p_res.width ≤ 6) ∧
      (∃ p1 : PCRSpaceProof F (pebXorCNF G),
        p1.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree p1 ≤ 6) ∧
      (∀ π : PCRSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * pcrMonomialSpace π + 4) ∧
      (∀ π : NSSpaceProof F (pebXorCNF G), h / 2 ≤ 4 * nsMonomialSpace π + 28)) := by
  refine ⟨fun G => ?_, fun h hh => ?_, fun h hh hh2 => ?_⟩
  · have hdag := xorSubst_pebCNF_dagRes_linear_const_width G
    have hpcr := (xorSubst_pebCNF_pcr_linear_const_deg F G).1
    exact ⟨mem_pebXorCNF_iff_mem_xorSubst_pebCNF G, hdag.1, hdag.2, hpcr,
      pcr_pebXorCNF_linear_size_const_degree F G⟩
  · exact ⟨xorSubst_pyrPeb_algNS_deg_lb F h hh,
      (xorSubst_pebCNF_pcr_linear_const_deg F (pyrPebDAG h hh)).1⟩
  · exact xor_pebbling_projection_degree_space_pillar.2.2 F h hh hh2

/-! ## Section 3: Characteristic-Dependent (`char = 2` vs. `char ≠ 2`) vs. All-Field XOR-Lifting -/

/-- Characteristic-2 linear XOR substitution homomorphism sending `X v ↦ X (xorL v) + X (xorR v)`. -/
noncomputable def xorCharTwoHom (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.aeval fun v => MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v)

/-- Evaluating `xorCharTwoHom R n` on a variable `X v`. -/
@[simp] theorem xorCharTwoHom_X (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    xorCharTwoHom R n (MvPolynomial.X v) = MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v) := by
  simp [xorCharTwoHom]

/-- Over any ring of characteristic `2` (`(2 : R) = 0`), `xorCharTwoHom` maps each Boolean axiom
`X v ^ 2 - X v` into the exact sum `(X (xorL v) ^ 2 - X (xorL v)) + (X (xorR v) ^ 2 - X (xorR v))`. -/
theorem xorCharTwoHom_boolAx {R : Type} [CommRing R] (h2 : (2 : R) = 0) {n : Nat} (v : Fin n) :
    xorCharTwoHom R n (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
      (MvPolynomial.X (xorL v) ^ 2 - MvPolynomial.X (xorL v)) +
        (MvPolynomial.X (xorR v) ^ 2 - MvPolynomial.X (xorR v)) := by
  rw [map_sub, map_pow, xorCharTwoHom_X]
  have h2p : (2 : MvPolynomial (Fin (2 * n)) R) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R) 2, h2, map_zero]
  calc (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v)) ^ 2 -
          (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v))
      = (MvPolynomial.X (xorL v) ^ 2 - MvPolynomial.X (xorL v)) +
          (MvPolynomial.X (xorR v) ^ 2 - MvPolynomial.X (xorR v)) +
          2 * (MvPolynomial.X (xorL v) * MvPolynomial.X (xorR v)) := by ring
    _ = (MvPolynomial.X (xorL v) ^ 2 - MvPolynomial.X (xorL v)) +
          (MvPolynomial.X (xorR v) ^ 2 - MvPolynomial.X (xorR v)) := by rw [h2p]; ring

/-- Over any ring of characteristic `2`, the sum of the Boolean clause polynomials over
`xorSubstClause c` equals `xorCharTwoHom R n (clausePoly R c)` identically. -/
theorem sum_clausePoly_xorSubstClause_charTwo {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    {n : Nat} (c : Clause n) :
    ((xorSubstClause c).map (clausePoly R)).sum = xorCharTwoHom R n (clausePoly R c) := by
  have h2p : (2 : MvPolynomial (Fin (2 * n)) R) = 0 := by
    rw [← map_ofNat (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R) 2, h2, map_zero]
  have hmap_cons2 : ∀ (l₁ l₂ : Lit (2 * n)) (cs : CNF (2 * n)),
      ((cs.map fun d => l₁ :: l₂ :: d).map (clausePoly R)).sum =
        litPoly R l₁ * litPoly R l₂ * (cs.map (clausePoly R)).sum := by
    intro l₁ l₂ cs
    induction cs with
    | nil => simp
    | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, clausePoly, List.prod_cons, ih]
        ring
  induction c with
  | nil => simp [xorSubstClause, clausePoly]
  | cons l ls ih =>
      rcases l with ⟨v, s⟩
      dsimp only [xorSubstClause]
      rw [List.map_append, List.sum_append, hmap_cons2, hmap_cons2, ih, ← add_mul]
      simp only [clausePoly, List.map_cons, List.prod_cons, map_mul]
      congr 1
      cases s
      · simp only [litPoly, Bool.not_false, ↓reduceIte, Bool.false_eq_true, xorCharTwoHom_X]
        calc ((1 : MvPolynomial (Fin (2 * n)) R) - MvPolynomial.X (xorL v)) *
                MvPolynomial.X (xorR v) +
                MvPolynomial.X (xorL v) * (1 - MvPolynomial.X (xorR v))
            = (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v)) -
                2 * (MvPolynomial.X (xorL v) * MvPolynomial.X (xorR v)) := by ring
          _ = MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v) := by rw [h2p]; ring
      · simp only [litPoly, Bool.not_true, ↓reduceIte, Bool.false_eq_true, map_sub, map_one,
          xorCharTwoHom_X]
        calc ((1 : MvPolynomial (Fin (2 * n)) R) - MvPolynomial.X (xorL v)) *
                (1 - MvPolynomial.X (xorR v)) +
                MvPolynomial.X (xorL v) * MvPolynomial.X (xorR v)
            = 1 - (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v)) +
                2 * (MvPolynomial.X (xorL v) * MvPolynomial.X (xorR v)) := by ring
          _ = 1 - (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v)) := by rw [h2p]; ring

/-- `xorCharTwoHom R n` does not increase total polynomial degree. -/
theorem polyDeg_xorCharTwoHom_le (R : Type) [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    polyDeg (xorCharTwoHom R n p) ≤ polyDeg p := by
  have heq : xorCharTwoHom R n =
      MvPolynomial.bind₁ (fun v => (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v) :
        MvPolynomial (Fin (2 * n)) R)) := by
    apply MvPolynomial.algHom_ext
    intro v; simp [xorCharTwoHom]
  rw [heq]
  refine le_trans (polyDeg_bind₁_le _ p) ?_
  have hsup : (Finset.univ.sup fun v : Fin n =>
      polyDeg (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v) :
        MvPolynomial (Fin (2 * n)) R)) ≤ 1 := by
    refine Finset.sup_le fun v _ => ?_
    dsimp only [polyDeg]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (polyDeg_X_le (R := R) (xorL v)) (polyDeg_X_le (R := R) (xorR v)))
  calc polyDeg p * (Finset.univ.sup fun v : Fin n =>
        polyDeg (MvPolynomial.X (xorL v) + MvPolynomial.X (xorR v) :
          MvPolynomial (Fin (2 * n)) R))
      ≤ polyDeg p * 1 := Nat.mul_le_mul_left _ hsup
    _ = polyDeg p := Nat.mul_one _

/-- **General Characteristic-2 `AlgNS_R` Lifting Under XOR-Substitution (`char_two_xorSubst_algNS_lift`):**
Over any commutative ring `R` with `(2 : R) = 0`, any `AlgNSRefutation R (cnf.map (clausePoly R))`
lifts directly to an `AlgNSRefutation R ((xorSubstCNF cnf).map (clausePoly R))` such that:
1. If every clause polynomial of `cnf` is nonzero (automatic over any integral domain / field), then
   `π'.deg ≤ π.deg + 2 * cnfMaxLen cnf`;
2. If every `axPoly` of `π` is `0` or `1` and `boolPolys = 0`, then `π'.deg ≤ 2 * cnfMaxLen cnf` and
   `π'.size ≤ cnf.length * 2 ^ (3 * cnfMaxLen cnf) + 1`. -/
theorem char_two_xorSubst_algNS_lift {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    {n : Nat} (cnf : CNF n)
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    ∃ π' : AlgNSRefutation R ((xorSubstCNF cnf).map (clausePoly R)),
      ((∀ c ∈ cnf, clausePoly R c ≠ 0) → π'.deg ≤ π.deg + 2 * cnfMaxLen cnf) ∧
      ((∀ j : Fin cnf.length,
          (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt) = 0 ∨
           π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt) = 1)) →
        (∀ i : Fin n, π.boolPolys i = 0) →
        π'.deg ≤ 2 * cnfMaxLen cnf ∧ π'.size ≤ cnf.length * 2 ^ (3 * cnfMaxLen cnf) + 1) := by
  let ax0 := cnf.map (clausePoly R)
  let xcnf := xorSubstCNF cnf
  let axX := xcnf.map (clausePoly R)
  let pairs := π.axPolys.zip cnf
  let axPolys' : List (MvPolynomial (Fin (2 * n)) R) :=
    pairs.flatMap fun (p, c) => (xorSubstClause c).map fun _ => xorCharTwoHom R n p
  have haxLen' : axPolys'.length = axX.length := by
    dsimp only [axX, xcnf, axPolys', xorSubstCNF, pairs]
    rw [List.length_map]
    have hgen : ∀ (ps : List (MvPolynomial (Fin n) R)) (cs : List (Clause n)),
        ps.length = cs.length →
        ((ps.zip cs).flatMap fun (p, c) => (xorSubstClause c).map fun _ =>
          xorCharTwoHom R n p).length = (cs.flatMap xorSubstClause).length := by
      intro ps cs
      induction ps generalizing cs with
      | nil =>
          cases cs with
          | nil => intro _; rfl
          | cons _ _ => intro h; cases h
      | cons p ps ih =>
          cases cs with
          | nil => intro h; cases h
          | cons c cs =>
              intro h
              simp only [List.length_cons, Nat.add_right_cancel_iff] at h
              simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_map,
                ih cs h]
    exact hgen π.axPolys cnf (by rw [π.axLen, List.length_map])
  let boolPolys' : Fin (2 * n) → MvPolynomial (Fin (2 * n)) R :=
    fun w => xorCharTwoHom R n (π.boolPolys (xorPairOf w))
  have hzip_sum : ∀ {α β γ : Type} [AddCommMonoid γ] (f : α → β → γ) (xs : List α) (ys : List β)
      (hlen : xs.length = ys.length),
      (∑ j : Fin ys.length, f (xs[j.val]'(by rw [hlen]; exact j.isLt)) ys[j.val]) =
        ((xs.zip ys).map fun (a, b) => f a b).sum := by
    intro α β γ _ f xs ys hlen
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => cases hlen
    | cons x xs ih =>
        cases ys with
        | nil => cases hlen
        | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            rw [Fin.sum_univ_def]
            have hfr : List.finRange (y :: ys).length =
                (0 : Fin (ys.length + 1)) :: (List.finRange ys.length).map Fin.succ :=
              List.finRange_succ
            rw [hfr, List.map_cons, List.sum_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
            congr 1
            rw [List.map_map]
            simpa only [Function.comp_def, Fin.val_succ, List.getElem_cons_succ, ← Fin.sum_univ_def]
              using ih ys hlen
  have hsum_ax : (∑ j : Fin axX.length,
        (axPolys'[j.val]'(by rw [haxLen']; exact j.isLt)) * axX[j.val]) =
      xorCharTwoHom R n (∑ j : Fin ax0.length,
        (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * ax0[j.val]) := by
    rw [hzip_sum (fun p q => p * q) axPolys' axX haxLen',
      hzip_sum (fun p q => p * q) π.axPolys ax0 π.axLen]
    have hflat_zip : ∀ (ps : List (MvPolynomial (Fin n) R)) (cs : List (Clause n)),
        ps.length = cs.length →
        ((((ps.zip cs).flatMap fun (p, c) => (xorSubstClause c).map fun _ =>
            xorCharTwoHom R n p).zip ((cs.flatMap xorSubstClause).map (clausePoly R))).map
            fun (a, b) => a * b).sum =
        xorCharTwoHom R n (((ps.zip (cs.map (clausePoly R))).map fun (a, b) => a * b).sum) := by
      intro ps cs
      induction ps generalizing cs with
      | nil =>
          cases cs with
          | nil => intro _; simp
          | cons _ _ => intro h; cases h
      | cons p ps ih =>
          cases cs with
          | nil => intro h; cases h
          | cons c cs =>
              intro h
              simp only [List.length_cons, Nat.add_right_cancel_iff] at h
              simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.map_append]
              have hlen_c : ((xorSubstClause c).map fun _ => xorCharTwoHom R n p).length =
                  ((xorSubstClause c).map (clausePoly R)).length := by simp
              rw [List.zip_append hlen_c, List.map_append, List.sum_append, ih cs h,
                List.sum_cons, map_add, map_mul]
              congr 1
              rw [← sum_clausePoly_xorSubstClause_charTwo h2 c]
              have hmul_const : ∀ (xs : List (Clause (2 * n))) (a : MvPolynomial (Fin (2 * n)) R),
                  (((xs.map fun _ => a).zip (xs.map (clausePoly R))).map fun (x, y) => x * y).sum =
                    a * (xs.map (clausePoly R)).sum := by
                intro xs a
                induction xs with
                | nil => simp
                | cons x xs ihx =>
                    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons,
                      List.sum_cons, ihx, List.sum_cons, mul_add]
              exact hmul_const (xorSubstClause c) (xorCharTwoHom R n p)
    exact hflat_zip π.axPolys cnf (by rw [π.axLen, List.length_map])
  have hsum_bool : (∑ w : Fin (2 * n), boolPolys' w * (MvPolynomial.X w ^ 2 - MvPolynomial.X w)) =
      xorCharTwoHom R n (∑ i : Fin n, π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
    rw [map_sum]
    have hsplit : (∑ w : Fin (2 * n), boolPolys' w * (MvPolynomial.X w ^ 2 - MvPolynomial.X w)) =
        ∑ i : Fin n, (boolPolys' (xorL i) * (MvPolynomial.X (xorL i) ^ 2 - MvPolynomial.X (xorL i)) +
          boolPolys' (xorR i) * (MvPolynomial.X (xorR i) ^ 2 - MvPolynomial.X (xorR i))) := by
      let f : Fin (2 * n) → MvPolynomial (Fin (2 * n)) R :=
        fun w => boolPolys' w * (MvPolynomial.X w ^ 2 - MvPolynomial.X w)
      change ∑ w : Fin (2 * n), f w = ∑ i : Fin n, (f (xorL i) + f (xorR i))
      have hbij : (∑ w : Fin (2 * n), f w) =
          ∑ p : Fin n × Bool, f (if p.2 then xorR p.1 else xorL p.1) := by
        refine Finset.sum_nbij'
          (fun w => (xorPairOf w, xorSide w))
          (fun p => if p.2 then xorR p.1 else xorL p.1)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ => Finset.mem_univ _)
          (fun w _ => xor_reconstruct w)
          (fun ⟨i, b⟩ _ => by
            cases b
            · simp [xorPairOf_xorL, xorSide_xorL]
            · simp [xorPairOf_xorR, xorSide_xorR])
          (fun w _ => congrArg f (xor_reconstruct w).symm)
      rw [hbij, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => by simp [add_comm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [boolPolys']
    rw [xorPairOf_xorL, xorPairOf_xorR, ← mul_add, ← xorCharTwoHom_boolAx h2 i, map_mul]
  let π' : AlgNSRefutation R axX :=
    { axPolys := axPolys'
      axLen := haxLen'
      boolPolys := boolPolys'
      sum_eq_one := by
        rw [hsum_ax, hsum_bool, ← map_add, π.sum_eq_one, map_one] }
  have hcl_deg : ∀ j : Fin axX.length, polyDeg axX[j.val] ≤ 2 * cnfMaxLen cnf := by
    intro j
    have hj_lt : j.val < xcnf.length := by
      have h := j.isLt
      have hlm : axX.length = xcnf.length := List.length_map _
      omega
    have hax_eq : axX[j.val] = clausePoly R (xcnf[j.val]'hj_lt) := by
      dsimp only [axX]; exact List.getElem_map _
    rw [hax_eq]
    have hdeg_len : ∀ (d : Clause (2 * n)), polyDeg (clausePoly R d) ≤ d.length := by
      intro d
      induction d with
      | nil => simp [clausePoly, polyDeg]
      | cons l ls ih =>
          dsimp only [clausePoly] at ih ⊢
          rw [List.map_cons, List.prod_cons, List.length_cons]
          have h1 : polyDeg (litPoly R l * (ls.map (litPoly R)).prod) ≤
              polyDeg (litPoly R l) + polyDeg (ls.map (litPoly R)).prod :=
            MvPolynomial.totalDegree_mul _ _
          have h2 := polyDeg_litPoly_le R l
          omega
    exact le_trans (hdeg_len _) (le_trans (length_le_cnfMaxLen (List.getElem_mem hj_lt))
      (cnfMaxLen_xorSubstCNF_le cnf))
  refine ⟨π', ?_, ?_⟩
  · intro hne_cl
    classical
    change max _ _ ≤ π.deg + 2 * cnfMaxLen cnf
    refine max_le ?_ ?_
    · refine Finset.sup_le fun j _ => ?_
      dsimp only [π']
      split_ifs with hzero
      · exact Nat.zero_le _
      · have hmem : axPolys'[j.val]'(by rw [haxLen']; exact j.isLt) ∈ axPolys' :=
          List.getElem_mem _
        dsimp only [axPolys', pairs] at hmem
        obtain ⟨⟨p, c⟩, hpc, hqm⟩ := List.mem_flatMap.mp hmem
        obtain ⟨_, _, hp_eq⟩ := List.mem_map.mp hqm
        obtain ⟨k, hk, hpair⟩ := List.mem_iff_getElem.mp hpc
        have hk_len : k < cnf.length := by
          rw [List.length_zip, π.axLen, List.length_map, min_self] at hk; exact hk
        have hk_ax0 : k < ax0.length := by dsimp only [ax0]; rwa [List.length_map]
        have hk_pairs : k < pairs.length := hk
        have hq' : pairs[k]'hk_pairs =
            (π.axPolys[k]'(by rw [π.axLen, List.length_map]; exact hk_len), cnf[k]'hk_len) := by
          dsimp only [pairs]; exact List.getElem_zip
        rw [hpair] at hq'
        have hp_k : p = π.axPolys[k]'(by rw [π.axLen]; exact hk_ax0) := (Prod.mk.inj hq').1
        have hp_ne : p ≠ 0 := fun hp0 => by
          apply hzero; left; rw [← hp_eq, hp0, map_zero]
        have hax_ne : ax0[k]'hk_ax0 ≠ 0 := by
          have : ax0[k]'hk_ax0 = clausePoly R (cnf[k]'hk_len) := by simp [ax0]
          rw [this]; exact hne_cl _ (List.getElem_mem hk_len)
        have hp_deg : polyDeg p ≤ π.deg := by
          have hsup := Finset.le_sup (f := fun idx : Fin ax0.length =>
            let q := π.axPolys[idx.val]'(by rw [π.axLen]; exact idx.isLt)
            if q = 0 ∨ ax0[idx.val] = 0 then 0 else polyDeg q + polyDeg ax0[idx.val])
            (Finset.mem_univ (⟨k, hk_ax0⟩ : Fin ax0.length))
          dsimp only at hsup
          rw [← hp_k] at hsup
          have hcond : ¬ (p = 0 ∨ ax0[k]'hk_ax0 = 0) := by
            rintro (h1 | h2)
            · exact hp_ne h1
            · exact hax_ne h2
          simp only [hcond, ↓reduceIte] at hsup
          have hle_deg : polyDeg p + polyDeg (ax0[k]'hk_ax0) ≤ π.deg := by
            dsimp only [AlgNSRefutation.deg]
            exact le_trans hsup (le_max_left _ _)
          omega
        have h1 : polyDeg (axPolys'[j.val]'(by rw [haxLen']; exact j.isLt)) ≤ polyDeg p := by
          rw [← hp_eq]; exact polyDeg_xorCharTwoHom_le R p
        have h2 := hcl_deg j
        exact Nat.add_le_add (le_trans h1 hp_deg) h2
    · refine Finset.sup_le fun w _ => ?_
      dsimp only [π']
      split_ifs with hbw
      · exact Nat.zero_le _
      · have hne : π.boolPolys (xorPairOf w) ≠ 0 := fun h0 => by
          apply hbw; dsimp only [boolPolys']; rw [h0, map_zero]
        have hsup := Finset.le_sup (f := fun i : Fin n =>
          if π.boolPolys i = 0 then 0 else polyDeg (π.boolPolys i) + 2)
          (Finset.mem_univ (xorPairOf w))
        simp only [hne, ↓reduceIte] at hsup
        have hle_deg : polyDeg (π.boolPolys (xorPairOf w)) + 2 ≤ π.deg := by
          dsimp only [AlgNSRefutation.deg]
          exact le_trans hsup (le_max_right _ _)
        have h1 : polyDeg (boolPolys' w) ≤ polyDeg (π.boolPolys (xorPairOf w)) :=
          polyDeg_xorCharTwoHom_le R _
        omega
  · intro h01 hbool0
    have hpoly_01 : ∀ p ∈ axPolys', p = 0 ∨ p = 1 := by
      intro p hp
      dsimp only [axPolys', pairs] at hp
      obtain ⟨⟨q, c⟩, hqc, hpm⟩ := List.mem_flatMap.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpm
      obtain ⟨k, hk, hpair⟩ := List.mem_iff_getElem.mp hqc
      have hk_len : k < cnf.length := by
        rw [List.length_zip, π.axLen, List.length_map, min_self] at hk; exact hk
      have hk_pairs : k < pairs.length := hk
      have hq' : pairs[k]'hk_pairs =
          (π.axPolys[k]'(by rw [π.axLen, List.length_map]; exact hk_len), cnf[k]'hk_len) := by
        dsimp only [pairs]; exact List.getElem_zip
      rw [hpair] at hq'
      have hq_eq : q = π.axPolys[k]'(by rw [π.axLen, List.length_map]; exact hk_len) :=
        (Prod.mk.inj hq').1
      rcases h01 ⟨k, hk_len⟩ with h0 | h1
      · left; rw [hq_eq, h0, map_zero]
      · right; rw [hq_eq, h1, map_one]
    have hdeg_le : π'.deg ≤ 2 * cnfMaxLen cnf := by
      dsimp only [AlgNSRefutation.deg, π']
      refine max_le ?_ ?_
      · refine Finset.sup_le fun j _ => ?_
        split_ifs
        · exact Nat.zero_le _
        · have hp0 : polyDeg (axPolys'[j.val]'(by rw [haxLen']; exact j.isLt)) = 0 := by
            rcases hpoly_01 _ (List.getElem_mem _) with h0 | h0 <;> rw [h0] <;> simp [polyDeg]
          rw [hp0, Nat.zero_add]
          exact hcl_deg j
      · refine Finset.sup_le fun w _ => ?_
        have hbw : boolPolys' w = 0 := by
          dsimp only [boolPolys']; rw [hbool0 (xorPairOf w), map_zero]
        simp [hbw]
    refine ⟨hdeg_le, ?_⟩
    have hpoly_le1 : ∀ p ∈ axPolys', polySize p ≤ 1 := fun p hp => by
      rcases hpoly_01 p hp with rfl | rfl
      · simp [polySize]
      · simpa only [map_one] using polySize_C_le (R := R) (n := 2 * n) (1 : R)
    have hbool_sz : ∑ w : Fin (2 * n), polySize (boolPolys' w) * 2 = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      dsimp only [boolPolys']
      rw [hbool0 (xorPairOf w), map_zero]
      simp [polySize]
    have hps_all : ∀ d : Clause (2 * n), polySize (clausePoly R d) ≤ 2 ^ d.length := by
      intro d
      induction d with
      | nil =>
          dsimp only [clausePoly]; rw [List.map_nil, List.prod_nil, List.length_nil, Nat.pow_zero]
          simpa only [map_one] using polySize_C_le (R := R) (n := 2 * n) (1 : R)
      | cons l ls ih =>
          dsimp only [clausePoly] at ih ⊢
          rw [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ,
            Nat.mul_comm (2 ^ ls.length) 2]
          have hl2 : polySize (litPoly R l) ≤ 2 := by
            cases hl : l.sign
            · simp only [litPoly, hl, Bool.false_eq_true, ↓reduceIte]
              exact le_trans (polySize_X_le (R := R) l.var) (by omega)
            · simp only [litPoly, hl, ↓reduceIte]
              rw [sub_eq_add_neg]
              refine le_trans (polySize_add_le _ _) ?_
              rw [polySize_neg]
              have h1 : polySize (1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
                simpa only [map_one] using polySize_C_le (R := R) (n := 2 * n) (1 : R)
              have h2 := polySize_X_le (R := R) l.var
              omega
          exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul hl2 ih)
    have hcl_sz : ∀ c' ∈ xcnf, polySize (clausePoly R c') ≤ 2 ^ (2 * cnfMaxLen cnf) := fun c' hc' =>
      le_trans (hps_all c') (Nat.pow_le_pow_right Nat.zero_lt_two
        (le_trans (length_le_cnfMaxLen hc') (cnfMaxLen_xorSubstCNF_le cnf)))
    have hlen_xor : xcnf.length ≤ cnf.length * 2 ^ cnfMaxLen cnf :=
      length_xorSubstCNF_le cnf
    dsimp only [AlgNSRefutation.size, π']
    change (∑ j : Fin axX.length,
        polySize (axPolys'[j.val]'(by rw [haxLen']; exact j.isLt)) * polySize axX[j.val]) +
      (∑ w : Fin (2 * n), polySize (boolPolys' w) * 2) + 1 ≤
      cnf.length * 2 ^ (3 * cnfMaxLen cnf) + 1
    rw [hbool_sz, add_zero]
    have hsum_le : ∑ j : Fin axX.length,
        polySize (axPolys'[j.val]'(by rw [haxLen']; exact j.isLt)) * polySize axX[j.val] ≤
        xcnf.length * 2 ^ (2 * cnfMaxLen cnf) := by
      calc ∑ j : Fin axX.length,
            polySize (axPolys'[j.val]'(by rw [haxLen']; exact j.isLt)) * polySize axX[j.val]
          ≤ ∑ _j : Fin axX.length, 1 * 2 ^ (2 * cnfMaxLen cnf) := by
            refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul
              (hpoly_le1 _ (List.getElem_mem _)) ?_
            have hj_lt : j.val < xcnf.length := by
              have h := j.isLt
              have hlm : axX.length = xcnf.length := List.length_map _
              omega
            have haxj : axX[j.val] = clausePoly R (xcnf[j.val]'hj_lt) := by
              dsimp only [axX]; exact List.getElem_map _
            rw [haxj]
            exact hcl_sz _ (List.getElem_mem hj_lt)
        _ = xcnf.length * 2 ^ (2 * cnfMaxLen cnf) := by
            simp [axX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, List.length_map]
    have hpow_mul : cnf.length * 2 ^ cnfMaxLen cnf * 2 ^ (2 * cnfMaxLen cnf) =
        cnf.length * 2 ^ (3 * cnfMaxLen cnf) := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have htot := le_trans hsum_le (Nat.mul_le_mul_right _ hlen_xor)
    rw [hpow_mul] at htot
    omega

private theorem parityClausesAux_sum_zmod2 {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool),
      ((parityClausesAux vs target).map (clausePoly (ZMod 2))).sum =
        (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
          if target then 1 else 0
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux, clausePoly]
  | v :: vs, target => by
      have h2z : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
        have hz : (2 : ZMod 2) = 0 := by decide
        rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)) 2, hz, map_zero]
      have hmul_c : ∀ (l : Lit n) (cs : CNF n),
          ((cs.map (fun c => l :: c)).map (clausePoly (ZMod 2))).sum =
            litPoly (ZMod 2) l * (cs.map (clausePoly (ZMod 2))).sum := by
        intro l cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, clausePoly, List.prod_cons, ih, mul_add]
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, hmul_c, hmul_c,
        parityClausesAux_sum_zmod2 vs (!target), parityClausesAux_sum_zmod2 vs target,
        List.map_cons, List.sum_cons]
      cases target
      · change MvPolynomial.X v *
              ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2))) +
            (1 - MvPolynomial.X v) * ((vs.map MvPolynomial.X).sum + 0) =
          (MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 0
        ring
      · change MvPolynomial.X v * ((vs.map MvPolynomial.X).sum + 0) +
            (1 - MvPolynomial.X v) *
              ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2))) =
          (MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 1
        rw [← sub_eq_zero]
        calc (MvPolynomial.X v * ((vs.map MvPolynomial.X).sum + 0) +
                (1 - MvPolynomial.X v) *
                  ((vs.map MvPolynomial.X).sum + (1 : MvPolynomial (Fin n) (ZMod 2)))) -
              ((MvPolynomial.X v + (vs.map MvPolynomial.X).sum) + 1)
            = -(2 * MvPolynomial.X v) := by ring
          _ = 0 := by rw [h2z]; ring

private theorem expanderMod2CNF_zmod2_scalar_algNS (n : Nat) :
    ∃ π : AlgNSRefutation (ZMod 2) ((expanderMod2CNF n).map (clausePoly (ZMod 2))),
      (∀ j : Fin (expanderMod2CNF n).length,
        π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt) = 0 ∨
        π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt) = 1) ∧
      (∀ i : Fin n, π.boolPolys i = 0) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hdef : expanderMod2CNF 0 = [[]] := rfl
    let π₀ : AlgNSRefutation (ZMod 2) ((expanderMod2CNF 0).map (clausePoly (ZMod 2))) :=
      { axPolys := [1]
        axLen := by simp [hdef]
        boolPolys := fun i => Fin.elim0 i
        sum_eq_one := by simp [hdef, clausePoly] }
    refine ⟨π₀, fun j => Or.inr ?_, fun i => Fin.elim0 i⟩
    have hj0 : j.val = 0 := by
      have := j.isLt; simp [hdef] at this; omega
    simp [π₀, hj0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let M := explicitExpanderMat n
    let b := expanderMod2RHS n
    let u := expanderMod2Dual n
    obtain ⟨hker, hrhs⟩ := expanderMod2Dual_spec hn1
    have hdef : expanderMod2CNF n = f2LinearSystemCNF M b := by simp [expanderMod2CNF, hn0, M, b]
    let ax := (expanderMod2CNF n).map (clausePoly (ZMod 2))
    let rowMults : Fin (2 * n) → List (MvPolynomial (Fin n) (ZMod 2)) := fun i =>
      (parityClausesAux (rowSupport M i) (b i)).map fun _ =>
        if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0
    let axPolys := (List.finRange (2 * n)).flatMap rowMults
    have hlen_eq : axPolys.length = ax.length := by
      dsimp only [ax]
      rw [hdef, List.length_map]
      dsimp only [axPolys, f2LinearSystemCNF]
      have hgen : ∀ l : List (Fin (2 * n)),
          (l.flatMap rowMults).length =
            (l.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).length := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih => simp [rowMults]
      exact hgen (List.finRange (2 * n))
    have hsum_one : (∑ j : Fin ax.length,
          (axPolys[j.val]'(by rw [hlen_eq]; exact j.isLt)) * ax[j.val]) +
        (∑ i : Fin n, (0 : MvPolynomial (Fin n) (ZMod 2)) *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      have hzip_sum : ∀ (xs ys : List (MvPolynomial (Fin n) (ZMod 2))) (hl : xs.length = ys.length),
          (∑ j : Fin ys.length, (xs[j.val]'(by rw [hl]; exact j.isLt)) * ys[j.val]) =
            ((xs.zip ys).map fun (a, b) => a * b).sum := by
        intro xs ys hl
        induction xs generalizing ys with
        | nil => cases ys with | nil => simp | cons _ _ => cases hl
        | cons x xs ih =>
            cases ys with
            | nil => cases hl
            | cons y ys =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
                rw [Fin.sum_univ_def]
                have hfr : List.finRange (y :: ys).length =
                    (0 : Fin (ys.length + 1)) :: (List.finRange ys.length).map Fin.succ :=
                  List.finRange_succ
                rw [hfr, List.map_cons, List.sum_cons, List.zip_cons_cons, List.map_cons,
                  List.sum_cons]
                congr 1
                rw [List.map_map]
                simpa only [Function.comp_def, Fin.val_succ, List.getElem_cons_succ,
                  ← Fin.sum_univ_def] using ih ys hl
      rw [hzip_sum axPolys ax hlen_eq]
      have hby_row : ∀ l : List (Fin (2 * n)),
          (((l.flatMap rowMults).zip
            ((l.flatMap fun i => parityClausesAux (rowSupport M i) (b i)).map
              (clausePoly (ZMod 2)))).map fun (a, c) => a * c).sum =
          (l.map fun i =>
            (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
              (((rowSupport M i).map MvPolynomial.X).sum + if b i then 1 else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons i is ih =>
            simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons]
            have hrl : (rowMults i).length =
                ((parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 2))).length := by
              simp [rowMults]
            rw [List.zip_append hrl, List.map_append, List.sum_append, ih]
            congr 1
            rw [← parityClausesAux_sum_zmod2 (rowSupport M i) (b i)]
            have hmc : ∀ (cs : CNF n) (a : MvPolynomial (Fin n) (ZMod 2)),
                (((cs.map fun _ => a).zip (cs.map (clausePoly (ZMod 2)))).map
                  fun (x, y) => x * y).sum = a * (cs.map (clausePoly (ZMod 2))).sum := by
              intro cs a
              induction cs with
              | nil => simp
              | cons c cs ihc =>
                  rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons,
                    List.sum_cons, ihc, List.sum_cons, mul_add]
            exact hmc (parityClausesAux (rowSupport M i) (b i)) _
      have hdef_rw : ax =
          ((List.finRange (2 * n)).flatMap fun i =>
            parityClausesAux (rowSupport M i) (b i)).map (clausePoly (ZMod 2)) := by
        dsimp only [ax]; rw [hdef]; rfl
      rw [hdef_rw, hby_row (List.finRange (2 * n))]
      have hrow_eq : ∀ i : Fin (2 * n),
          ((rowSupport M i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
            ∑ j : Fin n, if M i j then MvPolynomial.X j else 0 := by
        intro i
        dsimp only [rowSupport]
        have hfilt : ∀ (l : List (Fin n)),
            ((l.filter fun j => M i j).map
              (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
            (l.map fun j => if M i j then MvPolynomial.X j else 0).sum := by
          intro l; induction l with
          | nil => rfl
          | cons j js ih =>
              rw [List.filter_cons, List.map_cons, List.sum_cons]
              cases M i j <;> simp [ih]
        rw [hfilt (List.finRange n), Fin.sum_univ_def]
      have hbool_xor : ∀ (p : Fin (2 * n) → Bool),
          ((List.finRange (2 * n)).map fun i => if p i then (1 : ZMod 2) else 0).sum =
            if (List.finRange (2 * n)).foldl (fun acc i => xor acc (p i)) false then 1 else 0 := by
        intro p
        have hfold_init : ∀ (l : List (Fin (2 * n))) (init : Bool),
            l.foldl (fun acc i => xor acc (p i)) init =
              xor init (l.foldl (fun acc i => xor acc (p i)) false) := by
          intro l; induction l with
          | nil => simp
          | cons a as ih =>
              intro init; simp only [List.foldl_cons, Bool.false_xor]
              rw [ih (xor init (p a)), ih (p a), Bool.xor_assoc]
        suffices hgen : ∀ l : List (Fin (2 * n)),
            (l.map fun i => if p i then (1 : ZMod 2) else 0).sum =
              if l.foldl (fun acc i => xor acc (p i)) false then 1 else 0 from
          hgen (List.finRange (2 * n))
        intro l; induction l with
        | nil => simp
        | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.foldl_cons, Bool.false_xor]
            rw [hfold_init as (p a), ih]
            cases p a <;> cases as.foldl (fun acc i => xor acc (p i)) false <;> decide
      rw [← Fin.sum_univ_def]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      have hcol_zero : (∑ i : Fin (2 * n),
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            ((rowSupport M i).map MvPolynomial.X).sum) = 0 := by
        simp_rw [hrow_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfac : (∑ i : Fin (2 * n),
            (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
              (if M i j then MvPolynomial.X j else 0)) =
            MvPolynomial.C (∑ i : Fin (2 * n), if (u i && M i j) then (1 : ZMod 2) else 0) *
              MvPolynomial.X j := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by cases u i <;> cases M i j <;> simp
        rw [hfac, Fin.sum_univ_def, hbool_xor (fun i => u i && M i j)]
        have hk := hker j
        dsimp only [PNP.ExtendedFregeTFNPWitnessing.f2Dot] at hk
        rw [hk]; simp
      have hrhs_one : (∑ i : Fin (2 * n),
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (if b i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0)) = 1 := by
        have hfac : (∑ i : Fin (2 * n),
            (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
              (if b i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0)) =
            MvPolynomial.C (∑ i : Fin (2 * n), if (u i && b i) then (1 : ZMod 2) else 0) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => by cases u i <;> cases b i <;> simp
        rw [hfac, Fin.sum_univ_def, hbool_xor (fun i => u i && b i)]
        dsimp only [PNP.ExtendedFregeTFNPWitnessing.f2Dot] at hrhs
        rw [hrhs]; simp
      rw [hcol_zero, hrhs_one, zero_add]
    let π : AlgNSRefutation (ZMod 2) ax :=
      { axPolys := axPolys
        axLen := hlen_eq
        boolPolys := fun _ => 0
        sum_eq_one := hsum_one }
    have hall01 : ∀ p ∈ axPolys, p = 0 ∨ p = 1 := by
      intro p hp
      dsimp only [axPolys] at hp
      obtain ⟨i, _, hpi⟩ := List.mem_flatMap.mp hp
      dsimp only [rowMults] at hpi
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpi
      cases u i <;> simp
    exact ⟨π, fun j => hall01 _ (List.getElem_mem _), fun _ => rfl⟩

/-- **Characteristic-2 Collapse on `xorSubstCNF (expanderMod2CNF n)`
(`xorSubst_expanderMod2_zmod2_poly_ub`):**
Over `ZMod 2`, `xorSubstCNF (expanderMod2CNF n)` collapses to:
1. A constant-degree (`π.deg ≤ 16`), linear-size `AlgNSRefutation (ZMod 2)` for every `n ≥ 8`
   (`π.size ≤ 2 ^ 33 * (n + 2)`), and
2. Uniform polynomial-size `AlgNS (ZMod 2)`, `PC (ZMod 2)`, and `PCR (ZMod 2)` refutations for all
   `n ≥ 8`. -/
theorem xorSubst_expanderMod2_zmod2_poly_ub :
    (∀ n : Nat, 8 ≤ n →
      ∃ π : AlgNSRefutation (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.deg ≤ 16 ∧ π.size ≤ 2 ^ 33 * (n + 2)) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 8 ≤ n →
      ∃ π : PCProof (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 8 ≤ n →
      ∃ π : PCRProof (ZMod 2) (xorSubstCNF (expanderMod2CNF n)),
        π.size ≤ C * (n + 2) ^ d) := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have halg : ∀ n : Nat, 8 ≤ n →
      ∃ π : AlgNSRefutation (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.deg ≤ 16 ∧ π.size ≤ 2 ^ 33 * (n + 2) := by
    intro n hn8
    obtain ⟨π₀, h01, hbool0⟩ := expanderMod2CNF_zmod2_scalar_algNS n
    obtain ⟨π', _, hsz'⟩ := char_two_xorSubst_algNS_lift h2z (expanderMod2CNF n) π₀
    have hprops := expanderMod2CNF_props n
    have hml8 : cnfMaxLen (expanderMod2CNF n) ≤ 8 :=
      cnfMaxLen_le_of_all fun c hc => hprops.2.1 hn8 c hc
    have hlen_le : (expanderMod2CNF n).length ≤ 512 * n + 1 := hprops.2.2.2
    obtain ⟨hdeg1, hsz1⟩ := hsz' h01 hbool0
    have hpow_le : 2 ^ (3 * cnfMaxLen (expanderMod2CNF n)) ≤ 2 ^ 24 :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hmul_le : (expanderMod2CNF n).length * 2 ^ (3 * cnfMaxLen (expanderMod2CNF n)) ≤
        (512 * n + 1) * 2 ^ 24 := Nat.mul_le_mul hlen_le hpow_le
    refine ⟨π', by omega, ?_⟩
    have hnum : (512 * n + 1) * 2 ^ 24 + 1 ≤ 2 ^ 33 * (n + 2) := by omega
    omega
  have hcs_xor : ∀ n : Nat, 8 ≤ n →
      cnfSize (xorSubstCNF (expanderMod2CNF n)) ≤ 2 ^ 22 * (n + 2) := by
    intro n hn8
    have hprops := expanderMod2CNF_props n
    have hml8 : cnfMaxLen (expanderMod2CNF n) ≤ 8 :=
      cnfMaxLen_le_of_all fun c hc => hprops.2.1 hn8 c hc
    have hlen_le : (expanderMod2CNF n).length ≤ 512 * n + 1 := hprops.2.2.2
    have hsz := cnfSize_xorSubstCNF_le (expanderMod2CNF n)
    have hpow : 2 ^ cnfMaxLen (expanderMod2CNF n) ≤ 256 :=
      Nat.pow_le_pow_right Nat.zero_lt_two hml8
    have hm1 : (expanderMod2CNF n).length * 2 ^ cnfMaxLen (expanderMod2CNF n) ≤
        (512 * n + 1) * 256 := Nat.mul_le_mul hlen_le hpow
    have hm2 : (expanderMod2CNF n).length * 2 ^ cnfMaxLen (expanderMod2CNF n) *
        (2 * cnfMaxLen (expanderMod2CNF n) + 1) ≤ (512 * n + 1) * 256 * 17 :=
      Nat.mul_le_mul hm1 (by omega)
    have hnum : (512 * n + 1) * 256 * 17 ≤ 2 ^ 22 * (n + 2) := by omega
    omega
  refine ⟨halg, ?_, ?_⟩
  · obtain ⟨C, d, hsim⟩ := pc_p_simulates_algNS (ZMod 2)
    refine ⟨C * (2 ^ 34) ^ d, d + 1, by omega, fun n hn8 => ?_⟩
    obtain ⟨π_ns, _, hns_sz⟩ := halg n hn8
    obtain ⟨π_pc, hpc_sz⟩ := hsim π_ns
    change π_pc.size ≤ C * (π_ns.size + cnfSize (xorSubstCNF (expanderMod2CNF n)) + 2 * n + 2) ^ d
      at hpc_sz
    have hbase : π_ns.size + cnfSize (xorSubstCNF (expanderMod2CNF n)) + 2 * n + 2 ≤
        2 ^ 34 * (n + 2) := by
      have hcs := hcs_xor n hn8; omega
    refine ⟨π_pc, ?_⟩
    calc π_pc.size
        ≤ C * (2 ^ 34 * (n + 2)) ^ d :=
            le_trans hpc_sz (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d))
      _ = (C * (2 ^ 34) ^ d) * (n + 2) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (C * (2 ^ 34) ^ d) * (n + 2) ^ (d + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · obtain ⟨C, d, hsim⟩ := pcr_p_simulates_algNS (ZMod 2)
    refine ⟨C * (2 ^ 34) ^ d, d + 1, by omega, fun n hn8 => ?_⟩
    obtain ⟨π_ns, _, hns_sz⟩ := halg n hn8
    obtain ⟨π_pcr, hpcr_sz⟩ := hsim π_ns
    change π_pcr.size ≤ C * (π_ns.size + cnfSize (xorSubstCNF (expanderMod2CNF n)) + 2 * n + 2) ^ d
      at hpcr_sz
    have hbase : π_ns.size + cnfSize (xorSubstCNF (expanderMod2CNF n)) + 2 * n + 2 ≤
        2 ^ 34 * (n + 2) := by
      have hcs := hcs_xor n hn8; omega
    refine ⟨π_pcr, ?_⟩
    calc π_pcr.size
        ≤ C * (2 ^ 34 * (n + 2)) ^ d :=
            le_trans hpcr_sz (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d))
      _ = (C * (2 ^ 34) ^ d) * (n + 2) ^ d := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (C * (2 ^ 34) ^ d) * (n + 2) ^ (d + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Characteristic-Sensitive (`char = 2` vs. `char ≠ 2`) vs. Characteristic-Independent
All-Field XOR-Lifting Separation (`characteristic_sensitive_vs_field_independent_xor_lifting`):**
1. **Characteristic-2 collapse vs. `char ≠ 2` exponential hardness on `xorSubstCNF (expanderMod2CNF n)`:**
   Over `ZMod 2`, `xorSubstCNF (expanderMod2CNF n)` collapses to degree-`0`-multiplier
   linear-size `AlgNS (ZMod 2)` and polynomial-size `PC (ZMod 2)` / `PCR (ZMod 2)` refutations,
   whereas over every `[Field F]` with `(2 : F) ≠ 0`, every `PCR_F` refutation requires degree
   `≥ (n / 604) / 3 - 1` and monomial size `≥ 2 ^ (n / 12000)` (`n ≥ 40000`).
2. **Characteristic-independent all-field hardness (including `ZMod 2`):**
   Over **EVERY `[Field F]`** (both `char = 2` and `char ≠ 2`), both
   `xorSubstCNF (universalExpanderKCNF n)` (`n ≥ 40000`, degree `≥ (n / 604) / 3 - 1`, size
   `≥ 2 ^ (n / 12000)`) and `xorSubstCNF (mgtCNF (explicitMGTGraph n))` (`n ≥ 12288`, degree
   `> n / 512`, size `≥ 2 ^ (n / 3072)`) defeat `PCR_F` exponentially. -/
theorem characteristic_sensitive_vs_field_independent_xor_lifting :
    -- Part 1: char = 2 polynomial collapse on xorSubstCNF (expanderMod2CNF n)
    ((∀ n : Nat, 8 ≤ n →
      ∃ π : AlgNSRefutation (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.deg ≤ 16 ∧ π.size ≤ 2 ^ 33 * (n + 2)) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 8 ≤ n →
      ∃ π : PCProof (ZMod 2) ((xorSubstCNF (expanderMod2CNF n)).map (clausePoly (ZMod 2))),
        π.size ≤ C * (n + 2) ^ d) ∧
    (∃ C d : Nat, 1 ≤ d ∧ ∀ n : Nat, 8 ≤ n →
      ∃ π : PCRProof (ZMod 2) (xorSubstCNF (expanderMod2CNF n)),
        π.size ≤ C * (n + 2) ^ d)) ∧
    -- Part 2: char ≠ 2 exponential hardness on the same xorSubstCNF (expanderMod2CNF n)
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n : Nat, 40000 ≤ n →
      ∀ π : PCRProof F (xorSubstCNF (expanderMod2CNF n)),
        (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
    -- Part 3: characteristic-independent all-field hardness (including char = 2)
    (∀ (F : Type) [Field F],
      (∀ n : Nat, 40000 ≤ n →
        ∀ π : PCRProof F (xorSubstCNF (universalExpanderKCNF n)),
          (n / 604) / 3 - 1 ≤ π.deg ∧ 2 ^ (n / 12000) ≤ π.size) ∧
      (∀ n : Nat, 12288 ≤ n →
        ∀ π : PCRProof F (xorSubstCNF (mgtCNF (explicitMGTGraph n))),
          n / 512 < π.deg ∧ 2 ^ (n / 3072) ≤ π.size)) := by
  refine ⟨xorSubst_expanderMod2_zmod2_poly_ub, ?_, ?_⟩
  · intro F _ h2 n hn π
    exact (expanderMod2_xorSubst_pcr_exp_size_lb h2 hn).2 π
  · intro F _
    exact ⟨fun n hn π => (universalExpander_xorSubst_pcr_exp_size_lb F hn).2 π,
      fun n hn π => (mgtCNF_xorSubst_pcr_exp_size_lb F hn).2.2.2 π⟩

end PNP.FLMNVOrderingAndPebblingPCLB
