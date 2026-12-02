/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0FregeWithCountingAxiomsCore
import PNP.IS01NullstellensatzOverAC0Trees
import PNP.ModularFregeRefutations
import PNP.ModularFregeHierarchy
import PNP.AC0ModPFregeCountingSeparations

/-!
# Impagliazzo–Segerlind (2001) Counting Axioms vs. Counting Gates Separations

This module establishes the exponential and linear-degree separations between static modular
counting axioms (`AC⁰_d-Frege + Count_p`, `IS01TreeRefutation p`, `AlgNS (ZMod p)`, `V⁰ + Count_p`)
and native counting gates / dynamic algebraic and propositional proof systems (`AC⁰[p]-Frege`,
`PC (ZMod p)`, `DAGRes`, `TC⁰-Frege`, `V⁰(p)`), following Impagliazzo & Segerlind (*FOCS 2001*,
pp. 200–209, `doi:10.1109/SFCS.2001.959894`) and Beame–Impagliazzo–Krajíček–Pitassi–Pudlák
(*Proc. LMS* 73(1):1–26, 1996):

1. **Linear-Size `DAGRes` & Polynomial Depth-`1` `AC⁰[p]`-Frege Refutations of `pyramidCNF k` (`Section 1`):**
   - Constructs an explicit width-`≤ 3`, linear-size `DAGResProof` (`≤ 3 * pyrNumVars k + 2` lines)
     for `pyramidCNF k` (`pyramidCNF_dagRes_linear_refutation`).
   - Lifts via `ac0ModPFrege_p_simulates_dagRes` and `ac0PKFrege_p_simulates_dagRes_ge` to obtain
     explicit polynomial-size depth-`d` (`d ≥ 1`) `AC⁰[p]`-Frege (`∀ p ≥ 2`) and `AC⁰`-Frege
     refutations of `pyramidCNF k`.
2. **Tree-Height Proof System `is01TreeRefutationSystem p` & Exponential Separations (`Section 2`):**
   - Packages `IS01TreeRefutation p` into `is01TreeRefutationSystem p : CNFProofSystem` with
     height-cost `2 ^ h`, proving `2^{Ω(·)}` exponential proof-size lower bounds and unconditional
     non-simulation across four distinct witnessing families:
     - **Same-prime `p` Pyramid Pebbling `pyramidCNF k`:** `k ≤ 5 * h` and `2 ^ (k / 5) ≤ size`
       in `is01TreeRefutationSystem p` (plus `k ≤ π.deg` in `AlgNS (ZMod p)`), against degree-`≤ 3`
       linear-size `PC (ZMod p)`, linear-size `DAGRes`, and polynomial depth-`1` `AC⁰[p]`-Frege,
       yielding `¬ PSimulates (is01TreeRefutationSystem p) (pcCNFSystem (ZMod p))`,
       `¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem p d hp0)`, and
       `¬ PSimulates (is01TreeRefutationSystem p) dagResSystem` for EVERY prime `p`.
     - **Non-Onto Pigeonhole `phpCNFM (n + 1) n` (all primes `p`):** `n / 2 < 5 * h` in
       `is01TreeRefutationSystem p` (plus `n / 2 < π.deg` in `AlgNS (ZMod p)` and `2^{n/8}` in
       `NS_{𝔽_p}`) against polynomial-size `CP*` / `TC⁰`-Frege / `Frege` / `IPS_LIN_{𝔽_p}`.
     - **Cross-Prime Counting `countCompleteCNF q N` (`q ≠ p`):** `Ω(N / q²)` `AlgNS (ZMod p)`
       degree and `QMatchTreeDeriv` height lower bounds against polynomial depth-`1` `AC⁰[q]`-Frege.
     - **Cross-Prime Expander `Mod_q` `expanderModQCNF q n` (`q ≠ p`):** `Ω(n)` height lower bound
       in `is01TreeRefutationSystem p` and `2^{Ω(n)}` `PCR_{𝔽_p}` size lower bound against
       quadratic-size `AlgNS (ZMod q)`, yielding
       `¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))`.
3. **Master Synthesis Theorem (`is01_counting_axioms_strictly_weaker_than_gates`, `Section 3`):**
   - Unites the unrestricted syntactic propositional chain
     `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege` (`∀ p ≥ 2, d ≥ 2`), the
     unrestricted two-sorted bounded-arithmetic chain `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p)` (`∀ p` prime),
     same-prime `pyramidCNF` and `benSassonTseitin` / `cyclicModPTseitin` separations, and the
     four-family `IS01TreeRefutation` / `AC0CountKEval` / `AlgNS (ZMod p)` lower bounds.

## Scope & Precision

The propositional separations `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege` and the
two-sorted bounded-arithmetic strict chain `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p)` hold unconditionally on the
full unrestricted syntactic proof systems. The lower bounds separating `Count_p` axioms from
`PC (ZMod p)` and `AC⁰[p]`-Frege on `pyramidCNF`, `phpCNFM`, `countCompleteCNF`, and
`expanderModQCNF` hold unconditionally on `AlgNS (ZMod p)`, `IS01TreeRefutation p`, and every
syntactic `AC0CountFregeRefutation p` admitting a bounded-height `k`-evaluation `AC0CountKEval`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.IS01CountingAxiomsVsGatesSep

open scoped BigOperators
open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates exp_dominates_poly)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations (StrictPSimulates ac0Frege_tseitin_exponential_lower_bound)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeRefutations
open PNP.ModularFregeHierarchy
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignLB
open PNP.BIKPPAllPrimeAlgebraicIncomparability
open PNP.AC0ModPFregeCountingCore
open PNP.AC0ModPFregeCountingSeparations
open PNP.CountMV0Independence
open PNP.AC0FregeWithCountingAxiomsCore
open PNP.IS01NullstellensatzOverAC0Trees

/-! ## Section 1: Linear-Size `DAGRes` & Polynomial `AC⁰[p]`-Frege Refutations of `pyramidCNF k` -/

private theorem dagStepsValid_append_loc {n : Nat} (cnf : CNF n)
    (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ &&
        dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s rest ih =>
      simp only [List.cons_append, dagStepsValid, List.map_cons, List.append_assoc,
        List.singleton_append, List.nil_append, ih, Bool.and_assoc]

private structure PyrDAGAcc (k : Nat) (hk : 1 ≤ k) (m : Nat) where
  steps : List (DAGResStep (pyrNumVars k))
  valid : dagStepsValid (pyramidCNF k) [] steps = true
  idxOf : Fin (pyrNumVars k) → Nat
  idx_lt : ∀ v : Fin (pyrNumVars k), pyrNumVars k - m ≤ v.val → idxOf v < steps.length
  idx_eq : ∀ v : Fin (pyrNumVars k), pyrNumVars k - m ≤ v.val →
    let cls := steps.map DAGResStep.clause
    cls[idxOf v]? = some [⟨v, true⟩]
  len_le : steps.length ≤ 3 * m

private theorem pyrDAGAcc_step {k : Nat} (hk : 1 ≤ k) {m : Nat} (hm : m < pyrNumVars k)
    (acc : PyrDAGAcc k hk m) : Nonempty (PyrDAGAcc k hk (m + 1)) := by
  let N := pyrNumVars k
  let cnf := pyramidCNF k
  let prev := acc.steps.map DAGResStep.clause
  let len := acc.steps.length
  have hprev_len : prev.length = len := List.length_map _
  let v : Fin N := ⟨N - 1 - m, by omega⟩
  have hv_mem : pyrNodeClause v ∈ cnf := by
    simp only [cnf, pyramidCNF, hk, ↓reduceDIte]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
  by_cases hlt : (pyrNodeOf v).r + 1 < k
  · let uL := pyrIdx (pyrLeft (pyrNodeOf v) hlt)
    let uR := pyrIdx (pyrRight (pyrNodeOf v) hlt)
    have hL_gt : v.val < uL.val := by
      have hv_eq : v.val = pyrRowStart (pyrNodeOf v).r + (pyrNodeOf v).c :=
        (congrArg Fin.val (pyrIdx_pyrNodeOf v)).symm
      have hL_eq : uL.val = pyrRowStart ((pyrNodeOf v).r + 1) + (pyrNodeOf v).c := rfl
      have hs : pyrRowStart ((pyrNodeOf v).r + 1) = pyrRowStart (pyrNodeOf v).r + ((pyrNodeOf v).r + 1) := by
        dsimp only [pyrRowStart]
        have heq : ((pyrNodeOf v).r + 1) * ((pyrNodeOf v).r + 1 + 1) =
            (pyrNodeOf v).r * ((pyrNodeOf v).r + 1) + 2 * ((pyrNodeOf v).r + 1) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [hv_eq, hL_eq, hs]; omega
    have hR_gt : v.val < uR.val := by
      have hv_eq : v.val = pyrRowStart (pyrNodeOf v).r + (pyrNodeOf v).c :=
        (congrArg Fin.val (pyrIdx_pyrNodeOf v)).symm
      have hR_eq : uR.val = pyrRowStart ((pyrNodeOf v).r + 1) + ((pyrNodeOf v).c + 1) := rfl
      have hs : pyrRowStart ((pyrNodeOf v).r + 1) = pyrRowStart (pyrNodeOf v).r + ((pyrNodeOf v).r + 1) := by
        dsimp only [pyrRowStart]
        have heq : ((pyrNodeOf v).r + 1) * ((pyrNodeOf v).r + 1 + 1) =
            (pyrNodeOf v).r * ((pyrNodeOf v).r + 1) + 2 * ((pyrNodeOf v).r + 1) := by ring
        rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [hv_eq, hR_eq, hs]; omega
    have hv_val : v.val = pyrNumVars k - 1 - m := rfl
    have hL_lt : acc.idxOf uL < len := acc.idx_lt uL (by omega)
    have hR_lt : acc.idxOf uR < len := acc.idx_lt uR (by omega)
    have hL_eq : prev[acc.idxOf uL]? = some [⟨uL, true⟩] := acc.idx_eq uL (by omega)
    have hR_eq : prev[acc.idxOf uR]? = some [⟨uR, true⟩] := acc.idx_eq uR (by omega)
    let c0 : Clause N := [⟨uL, false⟩, ⟨uR, false⟩, ⟨v, true⟩]
    have hc0_mem : c0 ∈ cnf := by
      simpa [pyrNodeClause, hlt, c0, uL, uR] using hv_mem
    let c1 : Clause N := [⟨uR, false⟩, ⟨v, true⟩]
    let c2 : Clause N := [⟨v, true⟩]
    let s1 : DAGResStep N := .axiomClause c0
    let s2 : DAGResStep N := .resolve uL (acc.idxOf uL) len c1
    let s3 : DAGResStep N := .resolve uR (acc.idxOf uR) (len + 1) c2
    have hval_blk : dagStepsValid cnf prev [s1, s2, s3] = true := by
      simp only [dagStepsValid, Bool.and_true, Bool.and_eq_true]
      refine ⟨?_, ?_, ?_⟩
      · simp [s1, DAGResStep.isValid, hc0_mem]
      · dsimp only [s2, s1, DAGResStep.isValid, DAGResStep.clause]
        let p1 := prev ++ [c0]
        have hg1 : p1[acc.idxOf uL]? = some [⟨uL, true⟩] := by
          dsimp only [p1]; rw [List.getElem?_append_left (by rw [hprev_len]; exact hL_lt)]; exact hL_eq
        have hg2 : p1[len]? = some c0 := by
          dsimp only [p1]; rw [← hprev_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        rw [show prev ++ [c0] = p1 from rfl, hg1, hg2]; simp [c0, c1]
      · dsimp only [s3, s2, s1, DAGResStep.isValid, DAGResStep.clause]
        let p2 := (prev ++ [c0]) ++ [c1]
        have hg1 : p2[acc.idxOf uR]? = some [⟨uR, true⟩] := by
          dsimp only [p2]
          rw [List.getElem?_append_left (by simp [hprev_len]; omega),
            List.getElem?_append_left (by rw [hprev_len]; exact hR_lt)]
          exact hR_eq
        have hg2 : p2[len + 1]? = some c1 := by
          dsimp only [p2]
          have hl : (prev ++ [c0]).length = len + 1 := by simp [hprev_len]
          rw [← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        rw [show (prev ++ [c0]) ++ [c1] = p2 from rfl, hg1, hg2]; simp [c1, c2]
    refine ⟨{
      steps := acc.steps ++ [s1, s2, s3]
      valid := by
        rw [dagStepsValid_append_loc, acc.valid, Bool.true_and, List.nil_append]
        exact hval_blk
      idxOf := fun w => if w = v then len + 2 else acc.idxOf w
      idx_lt := fun w hw => by
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]
        split_ifs with hwv
        · omega
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          have := acc.idx_lt w hw'; omega
      idx_eq := fun w hw => by
        dsimp only
        rw [List.map_append]
        split_ifs with hwv
        · subst hwv
          rw [List.getElem?_append_right (by rw [List.length_map]; dsimp only [len]; omega),
            List.length_map]
          have hsub : len + 2 - acc.steps.length = 2 := by dsimp only [len]; omega
          rw [hsub]; rfl
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          rw [List.getElem?_append_left (by rw [List.length_map]; exact acc.idx_lt w hw')]
          exact acc.idx_eq w hw'
      len_le := by
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]
        have := acc.len_le; omega
    }⟩
  · have hc0_mem : [⟨v, true⟩] ∈ cnf := by
      simpa [pyrNodeClause, hlt] using hv_mem
    let s1 : DAGResStep N := .axiomClause [⟨v, true⟩]
    refine ⟨{
      steps := acc.steps ++ [s1]
      valid := by
        rw [dagStepsValid_append_loc, acc.valid, Bool.true_and, List.nil_append]
        have hc0' : [⟨v, true⟩] ∈ pyramidCNF k := hc0_mem
        simp [dagStepsValid, s1, DAGResStep.isValid, hc0']
      idxOf := fun w => if w = v then len else acc.idxOf w
      idx_lt := fun w hw => by
        rw [List.length_append, List.length_singleton]
        split_ifs with hwv
        · omega
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          have := acc.idx_lt w hw'; omega
      idx_eq := fun w hw => by
        dsimp only
        rw [List.map_append]
        split_ifs with hwv
        · subst hwv
          rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map]
          have hsub : len - acc.steps.length = 0 := by dsimp only [len]; omega
          rw [hsub]; rfl
        · have hw' : N - m ≤ w.val := by
            have hne : w.val ≠ v.val := fun h => hwv (Fin.ext h)
            dsimp only [v] at hne; omega
          rw [List.getElem?_append_left (by rw [List.length_map]; exact acc.idx_lt w hw')]
          exact acc.idx_eq w hw'
      len_le := by
        rw [List.length_append, List.length_singleton]; have := acc.len_le; omega
    }⟩

/-- **Linear-Size `DAGRes` Refutation of `pyramidCNF k` (`pyramidCNF_dagRes_linear_refutation`):**
for every `k ≥ 1`, `pyramidCNF k` admits a `DAGResProof` of size at most `3 * pyrNumVars k + 2`. -/
theorem pyramidCNF_dagRes_linear_refutation {k : Nat} (hk : 1 ≤ k) :
    ∃ π : DAGResProof (pyramidCNF k), π.size ≤ 3 * pyrNumVars k + 2 := by
  have hbuild : ∀ m : Nat, m ≤ pyrNumVars k → Nonempty (PyrDAGAcc k hk m) := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨{
          steps := []
          valid := rfl
          idxOf := fun _ => 0
          idx_lt := fun v hv => by omega
          idx_eq := fun v hv => by omega
          len_le := Nat.le_refl 0
        }⟩
    | succ m ih =>
        intro hm
        obtain ⟨acc⟩ := ih (by omega)
        exact pyrDAGAcc_step hk (by omega) acc
  obtain ⟨acc⟩ := hbuild (pyrNumVars k) (Nat.le_refl _)
  let apexVar := pyrIdx (pyrApex hk)
  have hapex_lt : acc.idxOf apexVar < acc.steps.length := acc.idx_lt apexVar (by omega)
  let prevApex := acc.steps.map DAGResStep.clause
  have hapex_eq : prevApex[acc.idxOf apexVar]? = some [⟨apexVar, true⟩] :=
    acc.idx_eq apexVar (by omega)
  have hsink_mem : [⟨apexVar, false⟩] ∈ pyramidCNF k := by
    simp only [pyramidCNF, hk, ↓reduceDIte]
    exact List.mem_append_right _ List.mem_cons_self
  let s1 : DAGResStep (pyrNumVars k) := .axiomClause [⟨apexVar, false⟩]
  let s2 : DAGResStep (pyrNumVars k) := .resolve apexVar (acc.idxOf apexVar) acc.steps.length []
  let allSteps := acc.steps ++ [s1, s2]
  have hne : allSteps ≠ [] := by
    intro h; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h
  let π : DAGResProof (pyramidCNF k) :=
    { steps := allSteps
      valid := by
        rw [dagStepsValid_append_loc, acc.valid, Bool.true_and, List.nil_append]
        simp only [dagStepsValid, Bool.and_true, Bool.and_eq_true]
        refine ⟨by simp [s1, DAGResStep.isValid, hsink_mem], ?_⟩
        dsimp only [s2, s1, DAGResStep.isValid, DAGResStep.clause]
        let pFin := prevApex ++ [[⟨apexVar, false⟩]]
        have hg1 : pFin[acc.idxOf apexVar]? = some [⟨apexVar, true⟩] := by
          dsimp only [pFin, prevApex]
          rw [List.getElem?_append_left (by rw [List.length_map]; exact hapex_lt)]
          exact hapex_eq
        have hg2 : pFin[acc.steps.length]? = some [⟨apexVar, false⟩] := by
          dsimp only [pFin, prevApex]
          have hl : (acc.steps.map DAGResStep.clause).length = acc.steps.length := List.length_map _
          rw [← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        rw [show acc.steps.map DAGResStep.clause ++ [[⟨apexVar, false⟩]] = pFin from rfl,
          hg1, hg2]; simp
      nonempty := hne
      last_nil := by
        have hlast : allSteps.getLast hne = s2 := by
          dsimp only [allSteps]
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        rw [hlast]; rfl }
  refine ⟨π, ?_⟩
  dsimp only [DAGResProof.size, π, allSteps]
  rw [List.length_append]; simp only [List.length_cons, List.length_nil]
  have := acc.len_le; omega

/-- **Polynomial-Size Depth-`d` (`1 ≤ d`) `AC⁰[p]`-Frege Refutation of `pyramidCNF k` (`∀ p ≥ 2`):**
transfers `pyramidCNF_dagRes_linear_refutation` through `ac0ModPFrege_p_simulates_dagRes`. -/
theorem pyramidCNF_ac0ModPFrege_poly_refutation (p d : Nat) (hp : 0 < p) (hd : 1 ≤ d) :
    ∃ C e : Nat, ∀ k : Nat, 1 ≤ k →
      ∃ π : AC0ModPFregeRefutation p hp (pyramidCNF k) d,
        π.symbolSize ≤ C * (pyrNumVars k + 2) ^ e := by
  obtain ⟨c, e, hsim⟩ := ac0ModPFrege_p_simulates_dagRes p d hp hd
  refine ⟨c * 8 ^ e, e, fun k hk => ?_⟩
  obtain ⟨πd, hπd⟩ := pyramidCNF_dagRes_linear_refutation hk
  obtain ⟨πm, hπm⟩ := hsim πd
  refine ⟨πm, le_trans hπm ?_⟩
  have hcnf := cnfSize_pyramidCNF_le k
  have harg : πd.size + cnfSize (pyramidCNF k) + pyrNumVars k + 2 ≤ 8 * (pyrNumVars k + 2) := by
    omega
  have hpow := Nat.pow_le_pow_left harg e
  rw [mul_pow] at hpow
  calc c * (πd.size + cnfSize (pyramidCNF k) + pyrNumVars k + 2) ^ e
      ≤ c * (8 ^ e * (pyrNumVars k + 2) ^ e) := Nat.mul_le_mul_left c hpow
    _ = c * 8 ^ e * (pyrNumVars k + 2) ^ e := by ring

/-- **Polynomial-Size Depth-`d` (`1 ≤ d`) `AC⁰`-Frege Refutation of `pyramidCNF k`:**
transfers `pyramidCNF_dagRes_linear_refutation` through `ac0PKFrege_p_simulates_dagRes_ge`. -/
theorem pyramidCNF_ac0Frege_poly_refutation (d : Nat) (hd : 1 ≤ d) :
    ∃ C e : Nat, ∀ k : Nat, 1 ≤ k →
      ∃ π : AC0FregeRefutation (pyramidCNF k) d,
        π.symbolSize ≤ C * (pyrNumVars k + 2) ^ e := by
  obtain ⟨c, e, hsim⟩ := ac0PKFrege_p_simulates_dagRes_ge hd
  refine ⟨c * 8 ^ e, e, fun k hk => ?_⟩
  obtain ⟨πd, hπd⟩ := pyramidCNF_dagRes_linear_refutation hk
  obtain ⟨πa, hπa⟩ := hsim πd
  refine ⟨πa, le_trans hπa ?_⟩
  have hcnf := cnfSize_pyramidCNF_le k
  have harg : πd.size + cnfSize (pyramidCNF k) + pyrNumVars k + 2 ≤ 8 * (pyrNumVars k + 2) := by
    omega
  have hpow := Nat.pow_le_pow_left harg e
  rw [mul_pow] at hpow
  calc c * (πd.size + cnfSize (pyramidCNF k) + pyrNumVars k + 2) ^ e
      ≤ c * (8 ^ e * (pyrNumVars k + 2) ^ e) := Nat.mul_le_mul_left c hpow
    _ = c * 8 ^ e * (pyrNumVars k + 2) ^ e := by ring

/-! ## Section 2: `is01TreeRefutationSystem p` & Four-Family Exponential Separations -/

/-- Packaged `IS01TreeRefutation p cnf` carrying its height parameter `h`. -/
structure IS01TreeProof (p : Nat) {n : Nat} (cnf : CNF n) where
  height : Nat
  refutation : IS01TreeRefutation p cnf height

/-- `CNFProofSystem` instance for height-costed `IS01TreeRefutation p` (`size = 2 ^ height`),
representing the `k`-evaluated decision-tree complexity of `AC⁰-Frege + Count_p` proofs. -/
def is01TreeRefutationSystem (p : Nat) [Fact p.Prime] : CNFProofSystem where
  Proof := fun cnf => IS01TreeProof p cnf
  size := fun π => 2 ^ π.height
  sound := fun π => is01TreeRefutation_sound π.refutation

private theorem pyrNumVars_le_sq (k : Nat) : pyrNumVars k ≤ k * k + k := by
  dsimp only [pyrNumVars, pyrRowStart]
  have h1 : k * (k + 1) / 2 ≤ k * (k + 1) := Nat.div_le_self _ 2
  have h2 : k * (k + 1) = k * k + k := by ring
  omega

/-- **Exponential `2^{Ω(√N)}` Lower Bound for `is01TreeRefutationSystem p` on `pyramidCNF k`
(`is01TreeRefutation_pyramid_exp_size_lb`):**
for EVERY prime `p`, every `k ≥ 1`, and every `π : (is01TreeRefutationSystem p).Proof (pyramidCNF k)`,
`2 ^ (k / 5) ≤ (is01TreeRefutationSystem p).size π`. -/
theorem is01TreeRefutation_pyramid_exp_size_lb (p : Nat) [Fact p.Prime] {k : Nat} (hk : 1 ≤ k)
    (π : (is01TreeRefutationSystem p).Proof (pyramidCNF k)) :
    2 ^ (k / 5) ≤ (is01TreeRefutationSystem p).size π := by
  have hlin := is01TreeRefutation_pyramid_linear_height_lb p hk π.refutation
  have hdiv : k / 5 ≤ π.height := by omega
  exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdiv

/-- **Same-Prime `p` Non-Simulation of `PC (ZMod p)`, `DAGRes`, and `AC⁰[p]`-Frege by
`is01TreeRefutationSystem p` (`is01TreeRefutation_cannot_p_simulate_same_prime_dynamic`):**
witnessed by `pyramidCNF k`, for EVERY prime `p` and depth `d ≥ 1`, `is01TreeRefutationSystem p`
cannot polynomially simulate `pcCNFSystem (ZMod p)`, `dagResSystem`, `ac0PKFregeSystem d`, or
`ac0ModPFregeSystem p d`. -/
theorem is01TreeRefutation_cannot_p_simulate_same_prime_dynamic (p d : Nat) [Fact p.Prime]
    (hd : 1 ≤ d) :
    ¬ PSimulates (is01TreeRefutationSystem p) (pcCNFSystem (ZMod p)) ∧
    ¬ PSimulates (is01TreeRefutationSystem p) dagResSystem ∧
    ¬ PSimulates (is01TreeRefutationSystem p) (ac0PKFregeSystem d) ∧
    ¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) := by
  have hnot_poly : ∀ (S : CNFProofSystem) (C e : Nat),
      (∀ k : Nat, 1 ≤ k → ∃ π : S.Proof (pyramidCNF k), S.size π ≤ C * (pyrNumVars k + 2) ^ e) →
      ¬ PSimulates (is01TreeRefutationSystem p) S := by
    intro S C e hpoly ⟨c, deg, hsim⟩
    let E := max 1 e
    let A := C + 6
    let D := 2 * E * deg + 1
    let B := c * (A * 5 ^ E) ^ deg + 1
    obtain ⟨m, hm1, hexp⟩ := exp_dominates_poly D (B * 5 ^ D + 1)
    let k := 5 * m
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    obtain ⟨πS, hπS⟩ := hpoly k hk1
    obtain ⟨πT, hπT⟩ := hsim πS
    have hlb := is01TreeRefutation_pyramid_exp_size_lb p hk1 πT
    have hdiv : k / 5 = m := by dsimp only [k]; omega
    rw [hdiv] at hlb
    have hN_le : pyrNumVars k + 2 ≤ 5 * k ^ 2 := by
      have h1 := pyrNumVars_le_sq k
      have h2 : k ≤ k ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left k hk1
      have h3 : 2 ≤ 2 * k ^ 2 := by nlinarith
      nlinarith
    have hcnf := cnfSize_pyramidCNF_le k
    have hpowE : (pyrNumVars k + 2) ^ e ≤ (pyrNumVars k + 2) ^ E :=
      Nat.pow_le_pow_right (by omega) (le_max_right 1 e)
    have hbase1 : pyrNumVars k + 2 ≤ (pyrNumVars k + 2) ^ E := by
      calc pyrNumVars k + 2 = (pyrNumVars k + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (pyrNumVars k + 2) ^ E := Nat.pow_le_pow_right (by omega) (le_max_left 1 e)
    have hM_le : S.size πS + cnfSize (pyramidCNF k) + pyrNumVars k + 2 ≤
        A * (5 ^ E * k ^ (2 * E)) := by
      have h1 : S.size πS ≤ C * (pyrNumVars k + 2) ^ E :=
        le_trans hπS (Nat.mul_le_mul_left C hpowE)
      have h2 : cnfSize (pyramidCNF k) + pyrNumVars k + 2 ≤ 6 * (pyrNumVars k + 2) := by omega
      have h3 : 6 * (pyrNumVars k + 2) ≤ 6 * (pyrNumVars k + 2) ^ E :=
        Nat.mul_le_mul_left 6 hbase1
      have hsum : S.size πS + cnfSize (pyramidCNF k) + pyrNumVars k + 2 ≤
          A * (pyrNumVars k + 2) ^ E := by
        have hA : A * (pyrNumVars k + 2) ^ E = C * (pyrNumVars k + 2) ^ E + 6 * (pyrNumVars k + 2) ^ E := by
          dsimp only [A]; ring
        omega
      have hpow5 := Nat.pow_le_pow_left hN_le E
      rw [mul_pow, ← Nat.pow_mul] at hpow5
      exact le_trans hsum (Nat.mul_le_mul_left A hpow5)
    have hsim_bd : c * (S.size πS + cnfSize (pyramidCNF k) + pyrNumVars k + 2) ^ deg ≤
        (B * 5 ^ D + 1) * (m + 2) ^ D := by
      have hpowd := Nat.pow_le_pow_left hM_le deg
      have hrhs : (A * (5 ^ E * k ^ (2 * E))) ^ deg = (A * 5 ^ E) ^ deg * k ^ (2 * E * deg) := by
        calc (A * (5 ^ E * k ^ (2 * E))) ^ deg
            = A ^ deg * (5 ^ E * k ^ (2 * E)) ^ deg := mul_pow _ _ _
          _ = A ^ deg * ((5 ^ E) ^ deg * (k ^ (2 * E)) ^ deg) := by rw [mul_pow]
          _ = (A ^ deg * (5 ^ E) ^ deg) * (k ^ (2 * E)) ^ deg := (mul_assoc _ _ _).symm
          _ = (A * 5 ^ E) ^ deg * k ^ (2 * E * deg) := by rw [← mul_pow, ← Nat.pow_mul]
      rw [hrhs] at hpowd
      have hkpow : k ^ (2 * E * deg) ≤ k ^ D :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
      have hk5m : k ^ D = 5 ^ D * m ^ D := by dsimp only [k]; rw [mul_pow]
      have h1 : c * (S.size πS + cnfSize (pyramidCNF k) + pyrNumVars k + 2) ^ deg ≤
          B * k ^ D := by
        have hmul := Nat.mul_le_mul_left c hpowd
        have hre : c * ((A * 5 ^ E) ^ deg * k ^ (2 * E * deg)) =
            (c * (A * 5 ^ E) ^ deg) * k ^ (2 * E * deg) := (mul_assoc _ _ _).symm
        rw [hre] at hmul
        exact le_trans hmul (Nat.mul_le_mul (by dsimp only [B]; omega) hkpow)
      rw [hk5m] at h1
      have h2 : B * (5 ^ D * m ^ D) = (B * 5 ^ D) * m ^ D := (mul_assoc _ _ _).symm
      rw [h2] at h1
      have h3 : (B * 5 ^ D) * m ^ D ≤ (B * 5 ^ D + 1) * (m + 2) ^ D :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) D)
      exact le_trans h1 h3
    exact Nat.not_lt_of_ge (le_trans hlb (le_trans hπT hsim_bd)) hexp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hnot_poly (pcCNFSystem (ZMod p)) 25 1 fun k hk => ?_
    obtain ⟨π, _, hsz⟩ := pyramid_pc_deg3_linear_size (ZMod p) hk
    exact ⟨π, by dsimp only [pcCNFSystem]; rw [Nat.pow_one]; omega⟩
  · refine hnot_poly dagResSystem 4 1 fun k hk => ?_
    obtain ⟨π, hsz⟩ := pyramidCNF_dagRes_linear_refutation hk
    exact ⟨π, by dsimp only [dagResSystem]; rw [Nat.pow_one]; omega⟩
  · obtain ⟨C, e, hpoly⟩ := pyramidCNF_ac0Frege_poly_refutation d hd
    exact hnot_poly (ac0PKFregeSystem d) C e hpoly
  · obtain ⟨C, e, hpoly⟩ := pyramidCNF_ac0ModPFrege_poly_refutation p d (Fact.out : p.Prime).pos hd
    exact hnot_poly (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) C e hpoly

private theorem pcLinesAux_append_loc {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem list_getD_append_left_mv {α : Type} (d : α) {xs ys : List α} {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem list_getD_append_eq_mv {α : Type} (d : α) (xs : List α) (y : α) :
    (xs ++ [y]).getD xs.length d = y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

private theorem pcLinesAux_len_loc {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) :
    (pcLinesAux axioms acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [pcLinesAux]
  | cons s ss ih =>
      dsimp only [pcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem pcLinesAux_prefix_loc {R : Type} [CommRing R] {n : Nat}
    (axioms acc : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) :
    ∃ extra : List (MvPolynomial (Fin n) R), pcLinesAux axioms acc steps = acc ++ extra := by
  induction steps generalizing acc with
  | nil => exact ⟨[], by simp [pcLinesAux]⟩
  | cons s ss ih =>
      obtain ⟨ex, hex⟩ := ih (acc ++ [pcEvalStep axioms acc s])
      exact ⟨pcEvalStep axioms acc s :: ex, by dsimp only [pcLinesAux]; rw [hex]; simp⟩

private theorem polyDeg_smul_le_loc {R : Type} [CommRing R] {n : Nat}
    (c : R) (p : MvPolynomial (Fin n) R) : polyDeg (c • p) ≤ polyDeg p := by
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  refine Finset.sup_le fun μ hμ => ?_
  have hmem : μ ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hμ ⊢
    intro hp0; apply hμ; rw [MvPolynomial.coeff_smul, hp0, smul_zero]
  exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem

private theorem polyDeg_X_mul_le_loc {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (p : MvPolynomial (Fin n) R) : polyDeg (MvPolynomial.X v * p) ≤ polyDeg p + 1 := by
  have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin n) R) p
  have hx := polyDeg_X_le (R := R) v
  dsimp only [polyDeg] at hm hx ⊢; omega

private theorem polyDeg_add_le_loc {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private theorem pcLines_append_single {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) (st : PCStep R n) :
    pcLines axioms (steps ++ [st]) =
      pcLines axioms steps ++ [pcEvalStep axioms (pcLines axioms steps) st] := by
  dsimp only [pcLines]; rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux]

private theorem pcEmitMono_deg {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat)
    (b : MvPolynomial (Fin n) R) (idx_b : Nat) :
    ∀ (k : Nat) (μ : Fin n →₀ Nat) (c : R) (steps : List (PCStep R n)),
      μ.sum (fun _ e => e) = k →
      (pcLines axioms steps).getD idx_b 0 = b →
      (∀ g ∈ pcLines axioms steps, polyDeg g ≤ D) →
      k + polyDeg b ≤ D →
      ∃ extraSteps : List (PCStep R n),
        0 < extraSteps.length ∧
        (pcLines axioms (steps ++ extraSteps)).getD
          ((pcLines axioms (steps ++ extraSteps)).length - 1) 0 =
          MvPolynomial.monomial μ c * b ∧
        (∀ g ∈ pcLines axioms (steps ++ extraSteps), polyDeg g ≤ D)
  | 0, μ, c, steps, hsum, hi, hdeg_prev, hbd => by
      have hμ0 : μ = 0 := by
        ext v; by_contra hne
        have hmem : v ∈ μ.support := Finsupp.mem_support_iff.mpr hne
        have hle : μ v ≤ μ.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun w => μ w) (fun _ _ => Nat.zero_le _) hmem
        have hpos : 0 < μ v := Nat.pos_of_ne_zero hne
        rw [hsum] at hle; omega
      subst hμ0
      let st : PCStep R n := .lincomb c idx_b 0 idx_b
      refine ⟨[st], by simp, ?_, ?_⟩
      · have heval : pcEvalStep axioms (pcLines axioms steps) st = MvPolynomial.monomial 0 c * b := by
          dsimp only [pcEvalStep, st]
          rw [hi, zero_smul, add_zero, MvPolynomial.monomial_zero', MvPolynomial.C_mul']
        rw [pcLines_append_single, heval, List.length_append, List.length_singleton,
          Nat.add_sub_cancel, list_getD_append_eq_mv]
      · intro g hg
        rw [pcLines_append_single, List.mem_append, List.mem_singleton] at hg
        rcases hg with h1 | rfl
        · exact hdeg_prev g h1
        · dsimp only [pcEvalStep, st]; rw [hi, zero_smul, add_zero]
          exact le_trans (polyDeg_smul_le_loc c b) (by omega)
  | k + 1, μ, c, steps, hsum, hi, hdeg_prev, hbd => by
      have hne0 : μ ≠ 0 := by intro h0; subst h0; simp at hsum
      have hsupp : μ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne0
      obtain ⟨v, hv⟩ := hsupp
      have hv_pos : 0 < μ v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      let μ' : Fin n →₀ Nat := μ - Finsupp.single v 1
      have hμ_eq : μ = Finsupp.single v 1 + μ' := by
        ext w; dsimp only [μ']; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hvw : v = w
        · subst hvw; simp; omega
        · simp [hvw]
      have hsum' : μ'.sum (fun _ e => e) = k := by
        have hadd : μ.sum (fun _ e => e) =
            (Finsupp.single v 1).sum (fun _ e => e) + μ'.sum (fun _ e => e) := by
          conv_lhs => rw [hμ_eq]
          exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        simp only [Finsupp.sum_single_index] at hadd
        omega
      obtain ⟨ex1, hex1_pos, hex1_last, hex1_deg⟩ :=
        pcEmitMono_deg axioms D b idx_b k μ' c steps hsum' hi hdeg_prev (by omega)
      let s1 := steps ++ ex1
      let l1 := pcLines axioms s1
      have hl1_pos : 0 < l1.length := by
        dsimp only [l1, pcLines]; rw [pcLinesAux_len_loc, List.length_nil, List.length_append]; omega
      let st : PCStep R n := .mulVar (l1.length - 1) v
      have hmon_eq : MvPolynomial.X v * (MvPolynomial.monomial μ' c * b) =
          MvPolynomial.monomial μ c * b := by
        rw [← mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hμ_eq]
      have hdeg_mon : polyDeg (MvPolynomial.monomial μ c * b) ≤ D := by
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.monomial μ c) b
        have hdm : polyDeg (MvPolynomial.monomial μ c) ≤ k + 1 := by
          dsimp only [polyDeg, MvPolynomial.totalDegree]
          refine Finset.sup_le fun ν hν => ?_
          have heq : ν = μ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)
          subst heq; rw [hsum]
        dsimp only [polyDeg] at hm hdm hbd ⊢; omega
      refine ⟨ex1 ++ [st], by simp, ?_, ?_⟩
      · have heval : pcEvalStep axioms l1 st = MvPolynomial.monomial μ c * b := by
          dsimp only [pcEvalStep, st]; rw [hex1_last, hmon_eq]
        rw [← List.append_assoc]
        change (pcLines axioms (s1 ++ [st])).getD ((pcLines axioms (s1 ++ [st])).length - 1) 0 = _
        dsimp only [pcLines]
        rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux]
        change (l1 ++ [pcEvalStep axioms l1 st]).getD ((l1 ++ [pcEvalStep axioms l1 st]).length - 1) 0 = _
        rw [heval, List.length_append, List.length_singleton, Nat.add_sub_cancel,
          list_getD_append_eq_mv]
      · intro g hg
        rw [← List.append_assoc] at hg
        change g ∈ pcLines axioms (s1 ++ [st]) at hg
        dsimp only [pcLines] at hg
        rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux] at hg
        change g ∈ l1 ++ [pcEvalStep axioms l1 st] at hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hex1_deg g h1
        · rcases List.mem_singleton.mp h2 with rfl
          dsimp only [pcEvalStep, st]; rw [hex1_last, hmon_eq]
          exact hdeg_mon

private theorem pcEmitMonoList_deg {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat)
    (P b : MvPolynomial (Fin n) R) (idx_b : Nat) :
    ∀ (ms : List (Fin n →₀ Nat)) (steps : List (PCStep R n)),
      0 < steps.length →
      (pcLines axioms steps).getD idx_b 0 = b →
      (∀ g ∈ pcLines axioms steps, polyDeg g ≤ D) →
      (∀ μ ∈ ms, (μ.sum fun _ e => e) + polyDeg b ≤ D) →
      ∃ extraSteps : List (PCStep R n),
        0 < extraSteps.length ∧
        (pcLines axioms (steps ++ extraSteps)).getD
          ((pcLines axioms (steps ++ extraSteps)).length - 1) 0 =
          (ms.map fun μ => MvPolynomial.monomial μ (P.coeff μ) * b).sum ∧
        (∀ g ∈ pcLines axioms (steps ++ extraSteps), polyDeg g ≤ D)
  | [], steps, hpos, _, hdeg_prev, _ => by
      let st : PCStep R n := .lincomb 0 0 0 0
      refine ⟨[st], by simp, ?_, ?_⟩
      · have heval : pcEvalStep axioms (pcLines axioms steps) st = 0 := by
          dsimp only [pcEvalStep, st]; simp
        rw [pcLines_append_single, heval, List.length_append,
          List.length_singleton, Nat.add_sub_cancel, list_getD_append_eq_mv]; rfl
      · intro g hg
        rw [pcLines_append_single, List.mem_append, List.mem_singleton] at hg
        rcases hg with h1 | rfl
        · exact hdeg_prev g h1
        · dsimp only [pcEvalStep, st]; simp [polyDeg]
  | μ :: rest, steps, hpos, hi, hdeg_prev, hms => by
      have hidx_lt : idx_b < (pcLines axioms steps).length ∨ (pcLines axioms steps).length ≤ idx_b :=
        Nat.lt_or_ge _ _
      -- Emit `μ` first
      obtain ⟨ex1, hex1_pos, hex1_last, hex1_deg⟩ :=
        pcEmitMono_deg axioms D b idx_b (μ.sum fun _ e => e) μ (P.coeff μ) steps rfl hi hdeg_prev
          (hms μ List.mem_cons_self)
      let s1 := steps ++ ex1
      let l1 := pcLines axioms s1
      have hl1_pos : 0 < l1.length := by
        dsimp only [l1, pcLines]; rw [pcLinesAux_len_loc, List.length_nil, List.length_append]; omega
      let idx1 := l1.length - 1
      have hhi1 : idx_b < (pcLines axioms steps).length → l1.getD idx_b 0 = b := fun hlt => by
        obtain ⟨exL, hexL⟩ := pcLinesAux_prefix_loc axioms (pcLines axioms steps) ex1
        have hl1_eq : l1 = pcLines axioms steps ++ exL := by
          dsimp only [l1, s1, pcLines]; rw [pcLinesAux_append_loc]; exact hexL
        rw [hl1_eq, list_getD_append_left_mv 0 hlt, hi]
      -- Note: we only call `pcEmitMonoList_deg` when `idx_b < (pcLines axioms steps).length`!
      -- Wait: if `idx_b ≥ length`, `b = 0`, so we can handle both or require `idx_b < length`.
      -- Let's check: when `b = 0`, we don't even need `idx_b < length` if we pass `hidx : idx_b < ...`!
      -- Wait: here we didn't take `hidx`, so let's handle `hidx_lt`:
      by_cases hlt_b : idx_b < (pcLines axioms steps).length
      · have hi1 : l1.getD idx_b 0 = b := hhi1 hlt_b
        obtain ⟨ex2, hex2_pos, hex2_last, hex2_deg⟩ :=
          pcEmitMonoList_deg axioms D P b idx_b rest s1 (by simp [s1]; omega) hi1 hex1_deg
            (fun ν hν => hms ν (List.mem_cons_of_mem _ hν))
        let s2 := s1 ++ ex2
        let l2 := pcLines axioms s2
        let idx2 := l2.length - 1
        have hidx1_lt : idx1 < l1.length := by omega
        obtain ⟨exL2, hexL2⟩ := pcLinesAux_prefix_loc axioms l1 ex2
        have hl2_eq : l2 = l1 ++ exL2 := by
          dsimp only [l2, s2, pcLines]; rw [pcLinesAux_append_loc]; exact hexL2
        have hget1 : l2.getD idx1 0 = MvPolynomial.monomial μ (P.coeff μ) * b := by
          rw [hl2_eq, list_getD_append_left_mv 0 hidx1_lt]; exact hex1_last
        let st : PCStep R n := .lincomb 1 idx1 1 idx2
        have hsum_val : pcEvalStep axioms l2 st =
            MvPolynomial.monomial μ (P.coeff μ) * b +
              (rest.map fun ν => MvPolynomial.monomial ν (P.coeff ν) * b).sum := by
          dsimp only [pcEvalStep, st]; rw [hget1, hex2_last, one_smul, one_smul]
        have hdeg_st : polyDeg (pcEvalStep axioms l2 st) ≤ D := by
          rw [hsum_val]
          refine le_trans (polyDeg_add_le_loc _ _) (max_le ?_ ?_)
          · rw [← hex1_last]
            exact hex1_deg _ (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1_lt, Option.getD_some]
              exact List.getElem_mem hidx1_lt)
          · rw [← hex2_last]
            have hl2_pos : 0 < l2.length := by
              dsimp only [l2, s2, pcLines]
              rw [pcLinesAux_len_loc, List.length_nil, List.length_append]; omega
            have hidx2_lt : idx2 < l2.length := by omega
            exact hex2_deg _ (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2_lt, Option.getD_some]
              exact List.getElem_mem hidx2_lt)
        refine ⟨ex1 ++ ex2 ++ [st], by simp, ?_, ?_⟩
        · have hs_eq : steps ++ (ex1 ++ ex2 ++ [st]) = s2 ++ [st] := by
            simp [s2, s1, List.append_assoc]
          rw [hs_eq]
          dsimp only [pcLines]
          rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux]
          change (l2 ++ [pcEvalStep axioms l2 st]).getD ((l2 ++ [pcEvalStep axioms l2 st]).length - 1) 0 = _
          rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
            list_getD_append_eq_mv, hsum_val]
          simp [List.map_cons, List.sum_cons]
        · intro g hg
          have hs_eq : steps ++ (ex1 ++ ex2 ++ [st]) = s2 ++ [st] := by
            simp [s2, s1, List.append_assoc]
          rw [hs_eq] at hg
          dsimp only [pcLines] at hg
          rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux] at hg
          change g ∈ l2 ++ [pcEvalStep axioms l2 st] at hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact hex2_deg g h1
          · rcases List.mem_singleton.mp h2 with rfl; exact hdeg_st
      · -- `b = 0` since `idx_b ≥ length`: emit `0` in one step!
        have hb0 : b = 0 := by
          rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt_b)]
          rfl
        subst hb0
        have hzero : ((μ :: rest).map fun ν =>
            MvPolynomial.monomial ν (P.coeff ν) * (0 : MvPolynomial (Fin n) R)).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨ν, _, rfl⟩ := List.mem_map.mp hx; exact mul_zero _
        let st : PCStep R n := .lincomb 0 0 0 0
        refine ⟨[st], by simp, ?_, ?_⟩
        · have heval : pcEvalStep axioms (pcLines axioms steps) st = 0 := by
            dsimp only [pcEvalStep, st]; simp
          rw [pcLines_append_single, heval, List.length_append,
            List.length_singleton, Nat.add_sub_cancel, list_getD_append_eq_mv, hzero]
        · intro g hg
          rw [pcLines_append_single, List.mem_append, List.mem_singleton] at hg
          rcases hg with h1 | rfl
          · exact hdeg_prev g h1
          · dsimp only [pcEvalStep, st]; simp [polyDeg]

private theorem pcEmitTermList_deg {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (D : Nat) :
    ∀ (terms : List (PCStep R n × MvPolynomial (Fin n) R)) (steps : List (PCStep R n)),
      0 < steps.length →
      (∀ g ∈ pcLines axioms steps, polyDeg g ≤ D) →
      (∀ pr ∈ terms,
        (∀ l : List (MvPolynomial (Fin n) R), pcEvalStep axioms l pr.1 = pcEvalStep axioms [] pr.1) ∧
        (pr.2 = 0 ∨ pcEvalStep axioms [] pr.1 = 0 ∨
          polyDeg pr.2 + polyDeg (pcEvalStep axioms [] pr.1) ≤ D) ∧
        (pr.2 = 0 ∨ polyDeg (pcEvalStep axioms [] pr.1) ≤ D)) →
      ∃ extraSteps : List (PCStep R n),
        0 < extraSteps.length ∧
        (pcLines axioms (steps ++ extraSteps)).getD
          ((pcLines axioms (steps ++ extraSteps)).length - 1) 0 =
          (terms.map fun pr => pr.2 * pcEvalStep axioms [] pr.1).sum ∧
        (∀ g ∈ pcLines axioms (steps ++ extraSteps), polyDeg g ≤ D)
  | [], steps, _, hdeg_prev, _ => by
      let st : PCStep R n := .lincomb 0 0 0 0
      refine ⟨[st], by simp, ?_, ?_⟩
      · have heval : pcEvalStep axioms (pcLines axioms steps) st = 0 := by
          dsimp only [pcEvalStep, st]; simp
        rw [pcLines_append_single, heval, List.length_append,
          List.length_singleton, Nat.add_sub_cancel, list_getD_append_eq_mv]; rfl
      · intro g hg
        rw [pcLines_append_single, List.mem_append, List.mem_singleton] at hg
        rcases hg with h1 | rfl
        · exact hdeg_prev g h1
        · dsimp only [pcEvalStep, st]; simp [polyDeg]
  | pr :: rest, steps, hpos, hdeg_prev, hterms => by
      have hpr := hterms pr List.mem_cons_self
      let b := pcEvalStep axioms [] pr.1
      -- First emit `pr.2 * b` (either 0 in 1 step, or emit `pr.1` + `pcEmitMonoList_deg`):
      have hhead : ∃ ex1 : List (PCStep R n), 0 < ex1.length ∧
          (pcLines axioms (steps ++ ex1)).getD ((pcLines axioms (steps ++ ex1)).length - 1) 0 =
            pr.2 * b ∧
          (∀ g ∈ pcLines axioms (steps ++ ex1), polyDeg g ≤ D) := by
        by_cases hp0 : pr.2 = 0
        · let st : PCStep R n := .lincomb 0 0 0 0
          refine ⟨[st], by simp, ?_, ?_⟩
          · have heval : pcEvalStep axioms (pcLines axioms steps) st = 0 := by
              dsimp only [pcEvalStep, st]; simp
            rw [pcLines_append_single, heval, List.length_append,
              List.length_singleton, Nat.add_sub_cancel, list_getD_append_eq_mv, hp0, zero_mul]
          · intro g hg
            rw [pcLines_append_single, List.mem_append, List.mem_singleton] at hg
            rcases hg with h1 | rfl
            · exact hdeg_prev g h1
            · dsimp only [pcEvalStep, st]; simp [polyDeg]
        · by_cases hb0 : b = 0
          · let st : PCStep R n := .lincomb 0 0 0 0
            refine ⟨[st], by simp, ?_, ?_⟩
            · have heval : pcEvalStep axioms (pcLines axioms steps) st = 0 := by
                dsimp only [pcEvalStep, st]; simp
              rw [pcLines_append_single, heval, List.length_append,
                List.length_singleton, Nat.add_sub_cancel, list_getD_append_eq_mv, hb0, mul_zero]
            · intro g hg
              rw [pcLines_append_single, List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact hdeg_prev g h1
              · dsimp only [pcEvalStep, st]; simp [polyDeg]
          · have hbd : polyDeg pr.2 + polyDeg b ≤ D :=
              (hpr.2.1.resolve_left hp0).resolve_left hb0
            have hb_deg : polyDeg b ≤ D := hpr.2.2.resolve_left hp0
            let s0 := steps ++ [pr.1]
            let l0 := pcLines axioms s0
            let idx_b := (pcLines axioms steps).length
            have hl0_eq : l0 = pcLines axioms steps ++ [b] := by
              dsimp only [l0, s0, pcLines]
              rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux, hpr.1]
            have hget_b : l0.getD idx_b 0 = b := by
              rw [hl0_eq]; exact list_getD_append_eq_mv 0 _ b
            have hdeg_l0 : ∀ g ∈ l0, polyDeg g ≤ D := by
              intro g hg; rw [hl0_eq, List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact hdeg_prev g h1
              · exact hb_deg
            have hms_bd : ∀ μ ∈ pr.2.support.toList, (μ.sum fun _ e => e) + polyDeg b ≤ D := by
              intro μ hμ
              have hmem : μ ∈ pr.2.support := Finset.mem_toList.mp hμ
              have hle : μ.sum (fun _ e => e) ≤ polyDeg pr.2 :=
                Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
              omega
            obtain ⟨exM, hexM_pos, hexM_last, hexM_deg⟩ :=
              pcEmitMonoList_deg axioms D pr.2 b idx_b pr.2.support.toList s0
                (by simp [s0]) hget_b hdeg_l0 hms_bd
            have hsum_P : (pr.2.support.toList.map fun μ =>
                MvPolynomial.monomial μ (pr.2.coeff μ) * b).sum = pr.2 * b := by
              have h1 : (pr.2.support.toList.map fun μ =>
                  MvPolynomial.monomial μ (pr.2.coeff μ) * b).sum =
                  ∑ μ ∈ pr.2.support, MvPolynomial.monomial μ (pr.2.coeff μ) * b := by
                dsimp only [Finset.toList]
                rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
              rw [h1, ← Finset.sum_mul, ← MvPolynomial.as_sum pr.2]
            rw [hsum_P] at hexM_last
            refine ⟨pr.1 :: exM, by simp, ?_, ?_⟩
            · have hs_eq : steps ++ (pr.1 :: exM) = s0 ++ exM := by simp [s0]
              rw [hs_eq]; exact hexM_last
            · intro g hg
              have hs_eq : steps ++ (pr.1 :: exM) = s0 ++ exM := by simp [s0]
              rw [hs_eq] at hg; exact hexM_deg g hg
      obtain ⟨ex1, hex1_pos, hex1_last, hex1_deg⟩ := hhead
      let s1 := steps ++ ex1
      let l1 := pcLines axioms s1
      have hl1_pos : 0 < l1.length := by
        dsimp only [l1, s1, pcLines]; rw [pcLinesAux_len_loc, List.length_nil, List.length_append]; omega
      let idx1 := l1.length - 1
      obtain ⟨ex2, hex2_pos, hex2_last, hex2_deg⟩ :=
        pcEmitTermList_deg axioms D rest s1 (by simp [s1]; omega) hex1_deg
          (fun x hx => hterms x (List.mem_cons_of_mem _ hx))
      let s2 := s1 ++ ex2
      let l2 := pcLines axioms s2
      let idx2 := l2.length - 1
      have hidx1_lt : idx1 < l1.length := by omega
      obtain ⟨exL2, hexL2⟩ := pcLinesAux_prefix_loc axioms l1 ex2
      have hl2_eq : l2 = l1 ++ exL2 := by
        dsimp only [l2, s2, pcLines]; rw [pcLinesAux_append_loc]; exact hexL2
      have hget1 : l2.getD idx1 0 = pr.2 * b := by
        rw [hl2_eq, list_getD_append_left_mv 0 hidx1_lt]; exact hex1_last
      let st : PCStep R n := .lincomb 1 idx1 1 idx2
      have hsum_val : pcEvalStep axioms l2 st =
          pr.2 * b + (rest.map fun q => q.2 * pcEvalStep axioms [] q.1).sum := by
        change (1 : R) • l2.getD idx1 0 + (1 : R) • l2.getD idx2 0 = _
        rw [hget1, hex2_last, one_smul, one_smul]
      have hdeg_st : polyDeg (pcEvalStep axioms l2 st) ≤ D := by
        rw [hsum_val]
        refine le_trans (polyDeg_add_le_loc _ _) (max_le ?_ ?_)
        · rw [← hex1_last]
          exact hex1_deg _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1_lt, Option.getD_some]
            exact List.getElem_mem hidx1_lt)
        · rw [← hex2_last]
          have hl2_pos : 0 < l2.length := by
            dsimp only [l2, s2, pcLines]
            rw [pcLinesAux_len_loc, List.length_nil, List.length_append]; omega
          have hidx2_lt : idx2 < l2.length := by omega
          exact hex2_deg _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2_lt, Option.getD_some]
            exact List.getElem_mem hidx2_lt)
      refine ⟨ex1 ++ ex2 ++ [st], by simp, ?_, ?_⟩
      · have hs_eq : steps ++ (ex1 ++ ex2 ++ [st]) = s2 ++ [st] := by
          simp [s2, s1, List.append_assoc]
        rw [hs_eq]
        dsimp only [pcLines]
        rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux]
        change (l2 ++ [pcEvalStep axioms l2 st]).getD ((l2 ++ [pcEvalStep axioms l2 st]).length - 1) 0 = _
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          list_getD_append_eq_mv, hsum_val]; rfl
      · intro g hg
        have hs_eq : steps ++ (ex1 ++ ex2 ++ [st]) = s2 ++ [st] := by
          simp [s2, s1, List.append_assoc]
        rw [hs_eq] at hg
        dsimp only [pcLines] at hg
        rw [pcLinesAux_append_loc, pcLinesAux, pcLinesAux] at hg
        change g ∈ l2 ++ [pcEvalStep axioms l2 st] at hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hex2_deg g h1
        · rcases List.mem_singleton.mp h2 with rfl; exact hdeg_st

private theorem algNS_to_pc_deg_le {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (ref : AlgNSRefutation R axioms) :
    ∃ π : PCProof R axioms, π.deg ≤ ref.deg := by
  let axTerms : List (PCStep R n × MvPolynomial (Fin n) R) :=
    (List.finRange axioms.length).map fun j =>
      (.axiomStep j.val, ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt))
  let boolTerms : List (PCStep R n × MvPolynomial (Fin n) R) :=
    (List.finRange n).map fun i => (.boolStep i, ref.boolPolys i)
  have hterms : ∀ pr ∈ axTerms ++ boolTerms,
      (∀ l : List (MvPolynomial (Fin n) R), pcEvalStep axioms l pr.1 = pcEvalStep axioms [] pr.1) ∧
      (pr.2 = 0 ∨ pcEvalStep axioms [] pr.1 = 0 ∨
        polyDeg pr.2 + polyDeg (pcEvalStep axioms [] pr.1) ≤ ref.deg) ∧
      (pr.2 = 0 ∨ polyDeg (pcEvalStep axioms [] pr.1) ≤ ref.deg) := by
    intro pr hpr
    rcases List.mem_append.mp hpr with h1 | h2
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
      have hget : axioms.getD j.val 0 = axioms[j.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
      have hsup : (if (ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
          then 0 else polyDeg (ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) +
            polyDeg axioms[j.val]) ≤ ref.deg :=
        le_trans (Finset.le_sup (f := fun k : Fin axioms.length =>
          let p0 := ref.axPolys[k.val]'(by rw [ref.axLen]; exact k.isLt)
          if p0 = 0 ∨ axioms[k.val] = 0 then 0 else polyDeg p0 + polyDeg axioms[k.val])
          (Finset.mem_univ j)) (le_max_left _ _)
      refine ⟨fun _ => rfl, ?_, ?_⟩
      · dsimp only [pcEvalStep]; rw [hget]
        by_cases h0 : (ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) = 0 ∨ axioms[j.val] = 0
        · rcases h0 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · right; right; simpa [h0] using hsup
      · dsimp only [pcEvalStep]; rw [hget]
        by_cases h0 : (ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) = 0
        · exact Or.inl h0
        · right
          by_cases ha0 : axioms[j.val] = 0
          · rw [ha0]; simp [polyDeg]
          · have hcond : ¬ ((ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) = 0 ∨
                axioms[j.val] = 0) := fun hc => hc.elim h0 ha0
            simp only [hcond, ↓reduceIte] at hsup; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
      have hbd2 : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2 := by
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_pow _ 2) ?_
          have := polyDeg_X_le (R := R) i; dsimp only [polyDeg] at this; omega
        · have hneg : polyDeg (-MvPolynomial.X i : MvPolynomial (Fin n) R) =
              polyDeg (MvPolynomial.X i : MvPolynomial (Fin n) R) := by
            dsimp only [polyDeg, MvPolynomial.totalDegree]
            have hs : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support =
                (MvPolynomial.X i : MvPolynomial (Fin n) R).support := by
              ext m; simp [MvPolynomial.mem_support_iff]
            rw [hs]
          change polyDeg (-MvPolynomial.X i : MvPolynomial (Fin n) R) ≤ 2
          rw [hneg]; exact le_trans (polyDeg_X_le (R := R) i) (by decide)
      have hsup : (if ref.boolPolys i = 0 then 0 else polyDeg (ref.boolPolys i) + 2) ≤ ref.deg :=
        le_trans (Finset.le_sup (f := fun k : Fin n =>
          if ref.boolPolys k = 0 then 0 else polyDeg (ref.boolPolys k) + 2)
          (Finset.mem_univ i)) (le_max_right _ _)
      refine ⟨fun _ => rfl, ?_, ?_⟩
      · by_cases h0 : ref.boolPolys i = 0
        · exact Or.inl h0
        · right; right; simp only [h0, ↓reduceIte] at hsup; dsimp only [pcEvalStep]; omega
      · by_cases h0 : ref.boolPolys i = 0
        · exact Or.inl h0
        · right; simp only [h0, ↓reduceIte] at hsup; dsimp only [pcEvalStep]; omega
  let init : List (PCStep R n) := [.lincomb 0 0 0 0]
  have hdeg_init : ∀ g ∈ pcLines axioms init, polyDeg g ≤ ref.deg := by
    intro g hg; dsimp only [init, pcLines, pcLinesAux, pcEvalStep] at hg
    simp only [List.nil_append, List.mem_singleton] at hg; subst hg; simp [polyDeg]
  obtain ⟨ex, hex_pos, hlast, hdeg_all⟩ :=
    pcEmitTermList_deg axioms ref.deg (axTerms ++ boolTerms) init (by simp [init]) hdeg_init hterms
  have hsum_one : ((axTerms ++ boolTerms).map fun pr => pr.2 * pcEvalStep axioms [] pr.1).sum = 1 := by
    rw [List.map_append, List.sum_append]
    have h1 : (axTerms.map fun pr => pr.2 * pcEvalStep axioms [] pr.1).sum =
        ∑ j : Fin axioms.length,
          (ref.axPolys[j.val]'(by rw [ref.axLen]; exact j.isLt)) * axioms[j.val] := by
      dsimp only [axTerms]; rw [List.map_map, Fin.sum_univ_def]
      congr 1; refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_def, pcEvalStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    have h2 : (boolTerms.map fun pr => pr.2 * pcEvalStep axioms [] pr.1).sum =
        ∑ i : Fin n, ref.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
      dsimp only [boolTerms]; rw [List.map_map, Fin.sum_univ_def]; rfl
    rw [h1, h2]; exact ref.sum_eq_one
  rw [hsum_one] at hlast
  let allSteps := init ++ ex
  have hlen_pos : 0 < (pcLines axioms allSteps).length := by
    dsimp only [pcLines, allSteps]; rw [pcLinesAux_len_loc, List.length_nil, List.length_append]; omega
  have hlast_opt : (pcLines axioms allSteps).getLast? = some 1 := by
    rw [List.getLast?_eq_getElem?, ← hlast, List.getD_eq_getElem?_getD]
    have hlt : (pcLines axioms allSteps).length - 1 < (pcLines axioms allSteps).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  refine ⟨{ steps := allSteps, last_one := hlast_opt }, ?_⟩
  dsimp only [PCProof.deg]
  have haux : ∀ (l : List Nat) (acc0 : Nat), acc0 ≤ ref.deg → (∀ x ∈ l, x ≤ ref.deg) →
      l.foldl max acc0 ≤ ref.deg := by
    intro l; induction l with
    | nil => intro acc0 hi _; exact hi
    | cons a rs ihl =>
        intro acc0 hi hm
        exact ihl (max acc0 a) (max_le hi (hm a List.mem_cons_self))
          fun x hx => hm x (List.mem_cons_of_mem _ hx)
  refine haux _ 0 (Nat.zero_le _) fun d hd => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hd
  exact hdeg_all g hg

/-- **Cross-Prime Linear Height LB for `IS01TreeRefutation p` on `expanderModQCNF q n` (`p ≠ q`):**
for any distinct primes `p ≠ q`, there exists `C_lb ≥ 1` such that for all `n ≥ C_lb`, every
`R : IS01TreeRefutation p (expanderModQCNF q n) h` requires `n / C_lb < 5 * h`. -/
theorem is01TreeRefutation_expanderModQ_linear_height_lb (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    ∃ C_lb : Nat, 1 ≤ C_lb ∧ ∀ (n h : Nat), C_lb ≤ n →
      ∀ _R : IS01TreeRefutation p (expanderModQCNF q n) h, n / C_lb < 5 * h := by
  have hqZp : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)).mp hdvd)
  obtain ⟨C_lb, hC1, hlb⟩ := expanderModQCNF_pcr_exp_lb q (ZMod p) hqZp
  refine ⟨C_lb, hC1, fun n h hn R => ?_⟩
  obtain ⟨ref, hdeg⟩ := is01TreeRefutation_compiles_to_algNS R
  obtain ⟨π_pc, hpc_deg⟩ := algNS_to_pc_deg_le ref
  exact lt_of_lt_of_le ((hlb n hn).2 π_pc) (le_trans hpc_deg hdeg)

/-- **Cross-Prime Non-Simulation `¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))`:**
for any distinct primes `p ≠ q`, `is01TreeRefutationSystem p` cannot polynomially simulate
`algNSCNFSystem (ZMod q)` (witnessed by `expanderModQCNF q n`). -/
theorem is01TreeRefutation_cannot_p_simulate_cross_prime_ns (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) :
    ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q)) := by
  intro ⟨c, k, hsim⟩
  obtain ⟨C_lb, hClb1, hlb⟩ := is01TreeRefutation_expanderModQ_linear_height_lb p q hne
  obtain ⟨C_q, hns_q⟩ := expanderModQCNF_zmodq_algNS_poly q
  let C_sz := 3 * q ^ 8 * (8 * q + 1) + 4
  let A := C_q + C_sz + q + 1
  let D := 2 * k + 1
  let B := c * (A * (5 * C_lb + 2) ^ 2) ^ k + 1
  obtain ⟨m, hm1, hexp⟩ := exp_dominates_poly D (B * (5 * C_lb) ^ D + 1)
  let n := 5 * C_lb * m
  have hn_ge : C_lb ≤ n := by
    have h1 : 1 ≤ 5 * m := by omega
    have h2 := Nat.mul_le_mul_left C_lb h1
    dsimp only [n]; nlinarith
  obtain ⟨πq, hπq⟩ := hns_q n
  obtain ⟨πT, hπT⟩ := hsim (n := (q - 1) * n) (cnf := expanderModQCNF q n) πq
  have hlin := hlb n πT.height hn_ge πT.refutation
  have hdiv : n / C_lb = 5 * m := by
    dsimp only [n]
    rw [show 5 * C_lb * m = C_lb * (5 * m) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv] at hlin
  have hm_le_h : m ≤ πT.height := by omega
  have h2m_le : 2 ^ m ≤ (is01TreeRefutationSystem p).size πT :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm_le_h
  have hcs := (expanderModQCNF_props q n).2
  have hV : (q - 1) * n ≤ q * (n + 2) := by
    have : q - 1 ≤ q := Nat.sub_le q 1; nlinarith
  have hn2_sq : n + 2 ≤ (n + 2) ^ 2 := by nlinarith
  have hZ : (algNSCNFSystem (ZMod q)).size πq + cnfSize (expanderModQCNF q n) + (q - 1) * n + 2 ≤
      A * (n + 2) ^ 2 := by
    have h1 : C_sz * (n + 2) ≤ C_sz * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hn2_sq
    have h2 : q * (n + 2) ≤ q * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hn2_sq
    have h3 : 2 ≤ 1 * (n + 2) ^ 2 := by nlinarith
    have hcs' : cnfSize (expanderModQCNF q n) ≤ C_sz * (n + 2) := hcs
    have hπq' : (algNSCNFSystem (ZMod q)).size πq ≤ C_q * (n + 2) ^ 2 := hπq
    have hA : A * (n + 2) ^ 2 = C_q * (n + 2) ^ 2 + C_sz * (n + 2) ^ 2 +
        q * (n + 2) ^ 2 + 1 * (n + 2) ^ 2 := by dsimp only [A]; ring
    omega
  have hn2_m : n + 2 ≤ (5 * C_lb + 2) * m := by
    dsimp only [n]; nlinarith
  have hZ_m : (algNSCNFSystem (ZMod q)).size πq + cnfSize (expanderModQCNF q n) + (q - 1) * n + 2 ≤
      A * (5 * C_lb + 2) ^ 2 * m ^ 2 := by
    have hsq := Nat.pow_le_pow_left hn2_m 2
    rw [mul_pow] at hsq
    calc _ ≤ A * (n + 2) ^ 2 := hZ
      _ ≤ A * ((5 * C_lb + 2) ^ 2 * m ^ 2) := Nat.mul_le_mul_left A hsq
      _ = A * (5 * C_lb + 2) ^ 2 * m ^ 2 := by ring
  have hpowk := Nat.pow_le_pow_left hZ_m k
  rw [mul_pow, ← Nat.pow_mul] at hpowk
  have hm_pow : m ^ (2 * k) ≤ m ^ D :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [D]; omega)
  have hbd : c * ((algNSCNFSystem (ZMod q)).size πq + cnfSize (expanderModQCNF q n) +
      (q - 1) * n + 2) ^ k ≤ (B * (5 * C_lb) ^ D + 1) * (m + 2) ^ D := by
    have h1 : c * ((algNSCNFSystem (ZMod q)).size πq + cnfSize (expanderModQCNF q n) +
        (q - 1) * n + 2) ^ k ≤ B * m ^ D := by
      have hmul := Nat.mul_le_mul_left c hpowk
      have hre : c * ((A * (5 * C_lb + 2) ^ 2) ^ k * m ^ (2 * k)) =
          (c * (A * (5 * C_lb + 2) ^ 2) ^ k) * m ^ (2 * k) := (mul_assoc _ _ _).symm
      rw [hre] at hmul
      exact le_trans hmul (Nat.mul_le_mul (by dsimp only [B]; omega) hm_pow)
    have h5pos : 1 ≤ (5 * C_lb) ^ D := Nat.pow_pos (by omega)
    have hB : B ≤ B * (5 * C_lb) ^ D + 1 := by
      have := Nat.le_mul_of_pos_right B h5pos; omega
    exact le_trans h1 (Nat.mul_le_mul hB (Nat.pow_le_pow_left (by omega) D))
  exact Nat.not_lt_of_ge (le_trans h2m_le (le_trans hπT hbd)) hexp

/-! ## Section 3: Master Impagliazzo–Segerlind Synthesis Theorem -/

/-- **Main Impagliazzo–Segerlind (2001) Synthesis Theorem (`is01_counting_axioms_strictly_weaker_than_gates`):**
unifies all four verified dimensions of the counting-axioms vs. counting-gates separation:
1. **Unrestricted Syntactic Propositional Chain (`∀ p ≥ 2, d ≥ 2`):**
   `AC⁰_d-Frege ⊊_p AC⁰_d-Frege + Count_p ≤_p AC⁰[p]-Frege`, with `¬ PSimulates (ac0PKFregeSystem d₀)
   (ac0CountFregeSystem p d)` across all depths `d₀`.
2. **Unrestricted Bounded-Arithmetic Chain (`∀ p` prime):**
   `V⁰ ⊊ V⁰ + Count_p ⊊ V⁰(p)` with arbitrary `Σ^B_0`-substituted `Count_p` axioms `Fs`, constructive
   `AC⁰` witnessing for `Σ^B_1` theorems of `V⁰ + Count_p`, and independence of `isModQPrefixForm p`
   (and `isParityPrefixForm` at `p = 2`).
3. **Same-Prime `p` Dynamic-vs-Static Separation (`∀ p` prime, `d ≥ 1`):**
   `pyramidCNF k` (`3`-CNF on `N = k(k+1)/2` variables) separates `PC (ZMod p)` (degree `≤ 3`,
   linear size), `DAGRes` (linear size), and depth-`d` `AC⁰[p]`-Frege (poly size) from
   `AlgNS (ZMod p)` (degree `≥ k = Ω(√N)`) and `is01TreeRefutationSystem p` (height `≥ k / 5`,
   size `≥ 2^{k/5}`, `¬ PSimulates`), alongside polynomial `AC⁰[2]`-Frege vs. exponential
   `AC⁰`-Frege on `benSassonTseitin` and polynomial `AC⁰[p]`-Frege on `cyclicModPTseitin`.
4. **Cross-Prime & Non-Onto `PHP` Obstructions (`∀ p, q` distinct primes):**
   linear height / degree lower bounds on non-onto `phpCNFM (n + 1) n`, `countCompleteCNF q N`,
   and `expanderModQCNF q n`, plus `¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))`. -/
theorem is01_counting_axioms_strictly_weaker_than_gates :
    (∀ (p d : Nat) (hp : 2 ≤ p), 2 ≤ d →
      StrictPSimulates (ac0CountFregeSystem p d) (ac0PKFregeSystem d) ∧
      PSimulates (ac0ModPFregeSystem p (d + 2) (by omega)) (ac0CountFregeSystem p d) ∧
      (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0CountFregeSystem p d))) ∧
    (∀ (p : Nat) [Fact p.Prime],
      ((∀ {Γ Δ : List SigmaB0Form}, Nonempty (V0Proof Γ Δ) → Nonempty (V0PlusCountProof p [] Γ Δ)) ∧
        Nonempty (V0PlusCountProof p [] [] [countSigmaB0Form p]) ∧
        IsEmpty (V0Proof [] [countSigmaB0Form p])) ∧
      (∀ Fs : List SigmaB0StrDef,
        IsEmpty (V0PlusCountSigmaB1Proof p Fs [] []
          [.bExStr 1 (.mul (numConst p) (.len 0)) (isModQPrefixForm p)])) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef p).eval (fun _ => 0) (singleStr w)
        y.length = p * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm p) = true)) ∧
    (∀ (p d : Nat) [Fact p.Prime], 1 ≤ d →
      (∀ k : Nat, 1 ≤ k →
        (∃ π : PCProof (ZMod p) ((pyramidCNF k).map (clausePoly (ZMod p))),
          π.deg ≤ 3 ∧ π.size ≤ 24 * pyrNumVars k + 4) ∧
        (∀ π : AlgNSRefutation (ZMod p) ((pyramidCNF k).map (clausePoly (ZMod p))), k ≤ π.deg) ∧
        (∀ (h : Nat) (_R : IS01TreeRefutation p (pyramidCNF k) h), k ≤ 5 * h)) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (pcCNFSystem (ZMod p)) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) dagResSystem ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
    (∀ (p q : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      (∀ (m n h : Nat), 1 ≤ n →
        ∀ _R : IS01TreeRefutation p (PNP.PolynomialCalculusPHP.phpCNFM m n) h, n / 2 < 5 * h) ∧
      (∀ (N h : Nat), ¬ (q ∣ N) → 35 * 30804 * q ^ 2 ≤ N →
        ∀ _π : QMatchTreeDeriv p q N h (.leaf false),
          ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) ∧
      ¬ PSimulates (is01TreeRefutationSystem p) (algNSCNFSystem (ZMod q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p d hp hd
    exact ⟨(ac0CountFrege_strictly_p_dominates_ac0Frege p d hp hd).1,
      ac0ModPFrege_p_simulates_ac0CountFrege p d hp,
      (ac0CountFrege_strictly_p_dominates_ac0Frege p d hp hd).2.2.2⟩
  · intro p _
    have h := v0_strictly_below_v0PlusCount_strictly_below_v0ModP p
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro p d _ hd
    have hns := is01TreeRefutation_cannot_p_simulate_same_prime_dynamic p d hd
    refine ⟨fun k hk => ⟨pyramid_pc_deg3_linear_size (ZMod p) hk,
      fun π => pyramid_ns_linear_deg_lb (ZMod p) hk π,
      fun h R => is01TreeRefutation_pyramid_linear_height_lb p hk R⟩,
      hns.1, hns.2.1, hns.2.2.2⟩
  · intro p q _ _ hne
    exact ⟨fun m n h hn R => is01TreeRefutation_php_linear_height_lb p hn R,
      fun N h hndiv hN π => bikpp_ac0_plus_countP_on_countQ_height_lb hne hndiv hN π,
      is01TreeRefutation_cannot_p_simulate_cross_prime_ns p q hne⟩

end PNP.IS01CountingAxiomsVsGatesSep
