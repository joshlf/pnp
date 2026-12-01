/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPPNullstellensatzDesignLB
import PNP.ModularFregeHierarchy

/-!
# `AC⁰[p]`-Frege Counting Refutations, `AC⁰`-Frege Lower Bounds, & BIKPP `q`-Tree `k`-Evaluation

This module formalizes the constant-depth modular and pure Frege results for the Modular
Counting Principles `Count_m^N` (Ajtai 1994; Beame–Impagliazzo–Krajíček–Pitassi–Pudlák
*FOCS* 1994 / *Proc. LMS* 1996; Riis *APAL* 1997):

1. **Polynomial-Size Depth-`1` `AC⁰[p]`-Frege Refutations of `Count_m^N` (`p ∣ m`, `p ∤ N`):**
   - Lifts `ModularFregeRefutations.refuteViaModPGateSum` and `modPOneOfMutuallyExclDeriv` to ANY
     `UniformCountSpec m` whenever `p ≥ 2`, `p ∣ m`, and `¬ (p ∣ S.numV)`, constructing explicit
     polynomial-size depth-`d` (`1 ≤ d`) `AC⁰[p]`-Frege refutations `countCNF_ac0ModPFrege_poly_refutation`
     (with zero `2^Δ` blowup) and specializing to `countCompleteCNF` and `countCycleCNF`.
2. **Unconditional `AC⁰`-Frege Exp LB & All-Modulus Dominance `AC⁰ ⊊_p AC⁰[p]`:**
   - Pulls back `AC⁰`-Frege refutations of `countCompleteCNF m (m * n + 1)` (`m ≥ 2`, `n ≥ 1`)
     along `countToPhpVarMap` into `fOntoPhpCNF n`, establishing the unconditional exponential
     `2^{n^{1 / 5^{d+4}}}` lower bound (`countCompleteCNF_ac0Frege_exp_lower_bound`) and
     superpolynomial separation (`countCompleteCNF_ac0Frege_superpoly_lower_bound`).
   - Proves unconditional strict dominance `StrictPSimulates (ac0ModPFregeSystem p d hp)
     (ac0PKFregeSystem d)` (plus `ac0FregeSystem d` and `dagResSystem`) for EVERY modulus `p ≥ 2`
     and depth `d ≥ 1` (`ac0ModP_strictly_p_dominates_ac0PKFrege_all`).
3. **BIKPP `q`-Matching Decision Trees & Unconditional `Ω(N / q²)` Height Lower Bound:**
   - Defines `q`-matching decision trees `QMatchTree q N`, polynomial representation `qTreeToPoly`,
     ideal membership `IdealDegLe`, and `k`-evaluated derivation calculus `QMatchTreeDeriv p q N h`
     combining `Count_q^N` axioms with arbitrary `Count_p` / modular tree steps.
   - Proves soundness (`qMatchTreeDeriv_sound`), explicit height-`1` refutation when `p ∣ q`
     (`qMatchTreeDeriv_char_div_q_height_one`), compilation to `AlgNSRefutation (ZMod p)` of
     degree `≤ 2 * h + 2` (`qMatchTreeDeriv_compiles_to_algNS`), and the unconditional linear height
     lower bound `Ω(N / q²)` (`bikpp_ac0_plus_countP_on_countQ_height_lb`) via
     `bgip_bikpp_count_q_linear_lb_all_fields`.

## Attribution

Constructively builds on `cslib-community/cslib-frontier` (`Logics/Propositional/Frege.lean`),
`open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`), and published modules
`PNP.ModularFregeRefutations`, `PNP.ModularFregeHierarchy`, `PNP.AC0FregeTseitinCore`, and
`PNP.BIKPPNullstellensatzDesignLB`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AC0ModPFregeCountingCore

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations (StrictPSimulates ac0PKFrege_p_simulates_ac0Frege)
open PNP.AC0FregePHPLowerBound (natRoot natRoot_ge_of_pow_le natRoot_pow_le)
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation (finSumList)
open PNP.ModularFregeRefutations
open PNP.ModularFregeHierarchy
open PNP.AlgebraicProofCore
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore
open PNP.BIKPPNullstellensatzDesignLB

/-! ## Section 1: Polynomial `AC⁰[p]`-Frege Refutations of `Count_m^N` (`p ∣ m`, `p ∤ N`) -/

private theorem replicate_flatMap_replicate {α : Type} (e : α) (p : Nat) :
    ∀ k : Nat, (List.replicate k e).flatMap (List.replicate p) = List.replicate (k * p) e
  | 0 => by simp
  | k + 1 => by
      rw [List.replicate_succ, List.flatMap_cons, replicate_flatMap_replicate e p k,
        Nat.succ_mul, Nat.add_comm (k * p) p, ← List.replicate_add]

private theorem finSumList_replicate_const {p : Nat} (hp : 0 < p) (r : Fin p) :
    ∀ k : Nat, (finSumList hp (List.replicate k r)).val = (k * r.val) % p
  | 0 => by simp [finSumList]
  | k + 1 => by
      simp only [List.replicate_succ, finSumList]
      change (r.val + (finSumList hp (List.replicate k r)).val) % p = ((k + 1) * r.val) % p
      rw [finSumList_replicate_const hp r k, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl p),
        ← Nat.add_mod, Nat.succ_mul, Nat.add_comm r.val]

/-- **Polynomial-Size Depth-`d` (`1 ≤ d`) `AC⁰[p]`-Frege Refutation of General `Count_m^N`:**
for every `p ≥ 2`, `d ≥ 1`, `p ∣ m`, and `UniformCountSpec m` `S` with vertex degrees `≤ Δ` and
`¬ (p ∣ S.numV)`, `countCNF S` has an explicit depth-`d` `AC⁰[p]`-Frege refutation of symbol size
at most `S.numV * (500 * p * p * (Δ + 12) ^ 3) + 6000 * p ^ 3 * (m * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4`. -/
def countCNF_ac0ModPFrege_poly_refutation {p m d Δ : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hdiv : p ∣ m) (S : UniformCountSpec m)
    (hdeg : ∀ v : Fin S.numV, (S.inc v).length ≤ Δ) (hndiv : ¬ (p ∣ S.numV)) :
    { π : AC0ModPFregeRefutation p (by omega : 0 < p) (countCNF S) d //
      π.symbolSize ≤ S.numV * (500 * p * p * (Δ + 12) ^ 3) +
        6000 * p ^ 3 * (m * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4 } := by
  have hp0 : 0 < p := by omega
  let cnf := countCNF S
  let r1 : Fin p := ⟨1 % p, Nat.mod_lt 1 hp0⟩
  let xs := List.finRange S.numV
  let g : Fin S.numV → Fin p × List (Fin S.numE) := fun v => (r1, S.inc v)
  let reps : List (Fin S.numE) := (List.finRange S.numE).flatMap (List.replicate (m / p))
  let M_v := 500 * p * p * (Δ + 12) ^ 3
  let hds : ∀ v : Fin S.numV,
      { D : AC0ModPFregeDerivation p hp0 cnf 1 ⟨[], [.modPGate (g v).1 ((g v).2.map .var)]⟩ //
        D.symbolSize ≤ M_v } := fun v => by
    have hmem_v : ∀ c ∈ modPExactlyOneClauses (S.inc v), c ∈ cnf := fun c hc => by
      dsimp only [cnf, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
      exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
    have hcov : (S.inc v).map (fun e => ⟨e, true⟩) ∈ cnf := hmem_v _ List.mem_cons_self
    have hpairs : ∀ (i j : Fin (S.inc v).length), i.val < j.val →
        [⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] ∈ cnf := fun i j hij => by
      apply hmem_v
      dsimp only [modPExactlyOneClauses]
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
      simp only [hij, ↓reduceIte]
    let ⟨D, hD⟩ := modPOneOfMutuallyExclDeriv hp0 cnf (S.inc v) hcov hpairs
    have h1 : (S.inc v).length + 12 ≤ Δ + 12 := Nat.add_le_add_right (hdeg v) 12
    exact ⟨D, Nat.le_trans hD (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3))⟩
  have hm_eq : (m / p) * p = m := Nat.div_mul_cancel hdiv
  have hperm' : ((xs.map g).flatMap Prod.snd).Perm (reps.flatMap (List.replicate p)) := by
    have hfe : (xs.map g).flatMap Prod.snd = (List.finRange S.numV).flatMap S.inc := by
      dsimp only [xs, g]; rw [List.flatMap_map]
    have hrep_map : ∀ es : List (Fin S.numE),
        (es.flatMap (List.replicate (m / p))).flatMap (List.replicate p) =
          es.flatMap (List.replicate m) := by
      intro es; induction es with
      | nil => rfl
      | cons e rest ih =>
          rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, ih,
            replicate_flatMap_replicate e p (m / p), hm_eq]
    have hreps : reps.flatMap (List.replicate p) = (List.finRange S.numE).flatMap (List.replicate m) :=
      hrep_map (List.finRange S.numE)
    rw [hfe, hreps]
    exact S.uniform
  have hne : finSumList hp0 ((xs.map g).map Prod.fst) ≠ ⟨0, hp0⟩ := by
    have hmp : (xs.map g).map Prod.fst = List.replicate S.numV r1 := by
      dsimp only [xs, g]
      rw [List.map_map, Function.comp_def, List.map_const', List.length_finRange]
    rw [hmp]
    intro heq
    have hval := congrArg Fin.val heq
    rw [finSumList_replicate_const hp0 r1 S.numV] at hval
    have hr1 : r1.val = 1 := Nat.mod_eq_of_lt hp
    rw [hr1, Nat.mul_one] at hval
    exact hndiv (Nat.dvd_of_mod_eq_zero hval)
  let ⟨π₀, hπ₀⟩ := refuteViaModPGateSum hp0 cnf xs g reps M_v hds hperm' hne
  refine ⟨π₀.weakenDepth hd, ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have hlen_xs : xs.length = S.numV := List.length_finRange
  have hlen_reps : p * reps.length = m * S.numE := by
    dsimp only [reps]
    have hfl : ∀ es : List (Fin S.numE),
        (es.flatMap (List.replicate (m / p))).length = es.length * (m / p) := by
      intro es
      induction es with
      | nil => simp
      | cons _ ts ih =>
          rw [List.flatMap_cons, List.length_append, List.length_replicate, ih, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hfl, List.length_finRange, ← Nat.mul_assoc, Nat.mul_comm p S.numE, Nat.mul_assoc,
      Nat.mul_comm (m / p) p |>.symm, hm_eq, Nat.mul_comm]
  have hlen_fl : ((xs.map g).flatMap Prod.snd).length ≤ S.numV * Δ := by
    have hfe : (xs.map g).flatMap Prod.snd = (List.finRange S.numV).flatMap S.inc := by
      dsimp only [xs, g]; rw [List.flatMap_map]
    rw [hfe, List.length_flatMap]
    have hper : ∀ x ∈ (List.finRange S.numV).map (fun v => (S.inc v).length), x ≤ Δ := by
      intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact hdeg v
    have hs := List.sum_le_length_nsmul _ Δ hper
    rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
    exact hs
  have hpow : (p * reps.length + ((xs.map g).flatMap Prod.snd).length + xs.length + p + 12) ^ 4 ≤
      (m * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  refine Nat.le_trans hπ₀ (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hpow))
  rw [hlen_xs]

/-- Specialization to complete `m`-hypergraphs `countCompleteCNF m N`: polynomial size for fixed `m`
whenever `2 ≤ p`, `p ∣ m`, and `¬ (p ∣ N)`. -/
def countCompleteCNF_ac0ModPFrege_poly_refutation {p m N d : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hdiv : p ∣ m) (hndiv : ¬ (p ∣ N)) :
    { π : AC0ModPFregeRefutation p (by omega : 0 < p) (countCompleteCNF m N) d //
      π.symbolSize ≤ N * (500 * p * p * ((combLists m N).length + 12) ^ 3) +
        6000 * p ^ 3 * (m * (combLists m N).length + N * (combLists m N).length + N + p + 12) ^ 4 } :=
  countCNF_ac0ModPFrege_poly_refutation hp hd hdiv (completeCountSpec m N)
    (fun v => by
      dsimp only [completeCountSpec, completeInc]
      exact le_trans (List.length_filter_le _ _) (le_of_eq List.length_finRange))
    hndiv

/-- Specialization to bounded-degree cyclic hypergraphs `countCycleCNF m N`: `O(p^3 * m^4 * N^4)`
symbol size in depth `d ≥ 1` whenever `2 ≤ p`, `p ∣ m`, `m ≤ N`, and `¬ (p ∣ N)`. -/
def countCycleCNF_ac0ModPFrege_poly_refutation {p m N d : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hN : m ≤ N) (hdiv : p ∣ m) (hndiv : ¬ (p ∣ N)) :
    { π : AC0ModPFregeRefutation p (by omega : 0 < p) (countCycleCNF m N hm hN) d //
      π.symbolSize ≤ N * (500 * p * p * (m + 12) ^ 3) +
        6000 * p ^ 3 * (m * N + N * m + N + p + 12) ^ 4 } :=
  countCNF_ac0ModPFrege_poly_refutation hp hd hdiv (cycleCountSpec m N hm hN)
    (fun _ => by simp [cycleCountSpec]) hndiv

/-! ## Section 2: Unconditional `AC⁰`-Frege Exp LB & All-Modulus `AC⁰ ⊊_p AC⁰[p]` -/

/-- Substitution mapping `K_{m*n+1}^{(m)}` hyperedges to `fOntoPhpCNF n` variables or `.const false`. -/
noncomputable def countToPhpSubst (m n : Nat) (hm : 2 ≤ m)
    (e : Fin (combLists m (m * n + 1)).length) : AC02Formula ((n + 1) * n) :=
  match countToPhpVarMap m n hm e with
  | none => .const false
  | some u => .var u

private theorem countToPhpSubst_noXor (m n : Nat) (hm : 2 ≤ m)
    (e : Fin (combLists m (m * n + 1)).length) : (countToPhpSubst m n hm e).hasNoXor = true := by
  dsimp only [countToPhpSubst]
  cases countToPhpVarMap m n hm e <;> rfl

private theorem countToPhpSubst_depth (m n : Nat) (hm : 2 ≤ m)
    (e : Fin (combLists m (m * n + 1)).length) : (countToPhpSubst m n hm e).depth ≤ 0 := by
  dsimp only [countToPhpSubst]
  cases countToPhpVarMap m n hm e <;> rfl

private theorem countToPhpSubst_size (m n : Nat) (hm : 2 ≤ m)
    (e : Fin (combLists m (m * n + 1)).length) : (countToPhpSubst m n hm e).size ≤ 1 := by
  dsimp only [countToPhpSubst]
  cases countToPhpVarMap m n hm e <;> rfl

private theorem substAC02_litToAC02_none {m n : Nat} (hm : 2 ≤ m)
    (l : Lit (combLists m (m * n + 1)).length) (hlf : l.sign = false)
    (hnone : countToPhpVarMap m n hm l.var = none) :
    substAC02 (countToPhpSubst m n hm) (litToAC02 l) = .neg (.const false) := by
  dsimp only [litToAC02]
  rw [hlf]
  simp only [Bool.false_eq_true, ↓reduceIte, substAC02, countToPhpSubst, hnone]

private theorem substAC02_litToAC02_some {m n : Nat} (hm : 2 ≤ m)
    (l : Lit (combLists m (m * n + 1)).length) (l' : Lit ((n + 1) * n))
    (hsome : countToPhpVarMap m n hm l.var = some l'.var) (hsign : l.sign = l'.sign) :
    substAC02 (countToPhpSubst m n hm) (litToAC02 l) = litToAC02 l' := by
  dsimp only [litToAC02]
  rw [hsign]
  cases l'.sign <;> simp [substAC02, countToPhpSubst, hsome]

private theorem substAC02_clauseToAC02_eq {n₁ n₂ : Nat} (σ : Fin n₁ → AC02Formula n₂)
    (c : Clause n₁) :
    substAC02 σ (clauseToAC02 c) = .orList (c.map fun l => substAC02 σ (litToAC02 l)) := by
  dsimp only [clauseToAC02, substAC02]
  congr 1
  induction c with
  | nil => rfl
  | cons l ls ih =>
      change substAC02 σ (litToAC02 l) :: substAC02.substList σ (ls.map litToAC02) =
        substAC02 σ (litToAC02 l) :: ls.map fun x => substAC02 σ (litToAC02 x)
      rw [ih]

private theorem substAC02_litToAC02_depth {m n : Nat} (hm : 2 ≤ m)
    (l : Lit (combLists m (m * n + 1)).length) :
    (substAC02 (countToPhpSubst m n hm) (litToAC02 l)).depth ≤ 0 := by
  dsimp only [litToAC02]
  cases hs : l.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, substAC02, countToPhpSubst] <;>
    cases countToPhpVarMap m n hm l.var <;> rfl

private theorem substAC02_litToAC02_size {m n : Nat} (hm : 2 ≤ m)
    (l : Lit (combLists m (m * n + 1)).length) :
    (substAC02 (countToPhpSubst m n hm) (litToAC02 l)).size ≤ 2 := by
  dsimp only [litToAC02]
  cases hs : l.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, substAC02, countToPhpSubst] <;>
    cases countToPhpVarMap m n hm l.var <;> simp [AC02Formula.size]

private theorem maxDepth_le_zero_of_forall {n : Nat} :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.depth ≤ 0) →
      AC02Formula.depth.maxDepth fs = 0
  | [], _ => rfl
  | f :: fs, h => by
      dsimp only [AC02Formula.depth.maxDepth]
      have h1 : f.depth = 0 := Nat.eq_zero_of_le_zero (h f List.mem_cons_self)
      rw [h1, maxDepth_le_zero_of_forall fs (fun g hg => h g (List.mem_cons_of_mem _ hg))]
      rfl

private theorem sumSize_le_mul_of_forall {n : Nat} (M : Nat) :
    ∀ fs : List (AC02Formula n), (∀ f ∈ fs, f.size ≤ M) →
      AC02Formula.size.sumSize fs ≤ fs.length * M
  | [], _ => Nat.zero_le _
  | f :: fs, h => by
      dsimp only [AC02Formula.size.sumSize, List.length_cons]
      have h1 := h f List.mem_cons_self
      have h2 := sumSize_le_mul_of_forall M fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      rw [Nat.succ_mul]
      omega

private theorem countCompleteCNF_clause_len_le (m N : Nat)
    {c : Clause (combLists m N).length} (hc : c ∈ countCompleteCNF m N) :
    c.length ≤ (combLists m N).length + 2 := by
  dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
    completeCountSpec] at hc
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  dsimp only [modPExactlyOneClauses] at hcv
  rcases List.mem_cons.mp hcv with rfl | hpairs
  · rw [List.length_map]; dsimp only [completeInc]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; omega)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hpairs
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hj; subst hj; simp
    · simp [hlt] at hj

private theorem fOntoPhpCNF_clause_len_le (n : Nat) (hn : 1 ≤ n) {c : Clause ((n + 1) * n)}
    (hc : c ∈ fOntoPhpCNF n) : c.length ≤ n + 1 := by
  rcases fOntoPhpCNF_clause_cases hc with hphp | ⟨j, rfl⟩ | ⟨i, j₁, j₂, _, rfl⟩
  · dsimp only [phpCNF] at hphp
    rcases List.mem_append.mp hphp with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      simp [phpTotalityClause]
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      simp only [phpInjectivityClause, List.length_cons, List.length_nil]
      omega
  · simp [ontoHoleClause]
  · simp only [pigeonFuncClause, List.length_cons, List.length_nil]; omega

private theorem litToAC02_hasNoXor {n : Nat} (l : Lit n) : (litToAC02 l).hasNoXor = true := by
  dsimp only [litToAC02]; cases l.sign <;> rfl

private theorem litToAC02_size {n : Nat} (l : Lit n) : (litToAC02 l).size ≤ 2 := by
  dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size]

private noncomputable def deriveCountClauseUnderPhpSubst (m n : Nat) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (c : Clause (combLists m (m * n + 1)).length) (hc : c ∈ countCompleteCNF m (m * n + 1)) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (countToPhpSubst m n hm) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) } := by
  let σ := countToPhpSubst m n hm
  let fs := c.map fun l => substAC02 σ (litToAC02 l)
  let G := AC02Formula.orList fs
  have hG_eq : substAC02 σ (clauseToAC02 c) = G := substAC02_clauseToAC02_eq σ c
  have hfs_nx : fs.all AC02Formula.hasNoXor = true := by
    rw [List.all_eq_true]
    intro f hf; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    dsimp only [litToAC02]
    cases hs : l.sign <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, substAC02, σ, countToPhpSubst] <;>
      cases countToPhpVarMap m n hm l.var <;> rfl
  have hfs_depth0 : AC02Formula.depth.maxDepth fs = 0 :=
    maxDepth_le_zero_of_forall fs (fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact substAC02_litToAC02_depth hm l)
  have hG_depth : G.depth ≤ 1 := by
    dsimp only [G, AC02Formula.depth]; rw [hfs_depth0]
  have hcl_len := countCompleteCNF_clause_len_le m (m * n + 1) hc
  have hfs_len : fs.length ≤ (combLists m (m * n + 1)).length + 2 := by
    dsimp only [fs]; rw [List.length_map]; exact hcl_len
  have hfs_sz : AC02Formula.size.sumSize fs ≤ 2 * ((combLists m (m * n + 1)).length + 2) := by
    refine le_trans (sumSize_le_mul_of_forall 2 fs fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact substAC02_litToAC02_size hm l) ?_
    have hmul := Nat.mul_le_mul_left 2 hfs_len
    omega
  have hG_sz : G.size ≤ 2 * ((combLists m (m * n + 1)).length + 2) + 1 := by
    dsimp only [G, AC02Formula.size]; omega
  let maxSz := 10 * ((combLists m (m * n + 1)).length + n + 4)
  have hG_maxSz : G.size + 4 ≤ maxSz := by dsimp only [maxSz]; omega
  let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
  have hcase := countCompleteCNF_restrict_to_fOntoPhp m n hm hn hc
  let p1 : Lit (combLists m (m * n + 1)).length → Bool :=
    fun l => !l.sign && (countToPhpVarMap m n hm l.var).isNone
  match hfind1 : c.find? p1 with
  | some l =>
      have hl : l ∈ c := List.mem_of_find?_eq_some hfind1
      have hpred : (!l.sign) = true ∧ (countToPhpVarMap m n hm l.var).isNone = true := by
        have hfind_p := List.find?_some hfind1
        simp only [p1, Bool.and_eq_true] at hfind_p
        exact hfind_p
      have hsign : l.sign = false := Bool.eq_false_iff.mpr (fun ht => by
        have := hpred.1; rw [ht] at this; cases this)
      have hnone : countToPhpVarMap m n hm l.var = none := Option.isNone_iff_eq_none.mp hpred.2
      have hex_k := List.mem_iff_getElem.mp hl
      let k : Nat := Classical.choose hex_k
      have hk : k < c.length := (Classical.choose_spec hex_k).1
      have hck : c[k] = l := (Classical.choose_spec hex_k).2
      have hk_fs : k < fs.length := by dsimp only [fs]; rw [List.length_map]; exact hk
      have hget_k : fs.getD k (.const false) = .neg (.const false) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_fs, Option.getD_some]
        dsimp only [fs]; rw [List.getElem_map, hck]
        exact substAC02_litToAC02_none hm l hsign hnone
      have r1 := pushSt b0 .constFalseL rfl (Nat.zero_le 2) (by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size, maxSz]
        omega)
      have r2 := pushNegR r1.builder r1.idx (.const false) [] [] r1.get_eq
        (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; decide)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]; omega)
      have hget2 : ac0FregeGet (ac0FregeRun [] r2.builder.steps) r2.idx =
          some ⟨[], [fs.getD k (.const false)]⟩ := by
        rw [hget_k]; exact r2.get_eq
      have r3 := pushOrR r2.builder r2.idx k fs [] [] hk_fs hfs_nx hget2
        (by
          dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]
          rw [Nat.max_zero]
          exact le_trans hG_depth (by omega))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]
            omega)
      have hne : r3.builder.steps ≠ [] := by
        have hlen : r3.builder.steps.length = b0.steps.length + 3 := by
          rw [r3.len_eq, r2.len_eq, r1.len_eq]
        exact List.ne_nil_of_length_pos (by omega)
      have hlast : ac0FregeGet (ac0FregeRun [] r3.builder.steps) (r3.builder.steps.length - 1) =
          some ⟨[], [G]⟩ := by
        have hlen : r3.builder.steps.length - 1 = r3.idx := by
          rw [r3.idx_eq, r3.len_eq]
        rw [hlen]; exact r3.get_eq
      rw [hG_eq]
      refine ⟨r3.builder.toDerivation hne hlast, ?_⟩
      have hsz := r3.builder.toDerivation_symbolSize_le hne hlast
      have hlen : r3.builder.steps.length = 3 := by
        rw [r3.len_eq, r2.len_eq, r1.len_eq]; rfl
      rw [hlen] at hsz
      refine le_trans hsz ?_
      have h31 : 31 ≤ 20 * (n + 4) := by omega
      have hU1 : 1 ≤ (combLists m (m * n + 1)).length + n + 4 := by omega
      dsimp only [maxSz]
      calc 3 * (10 * ((combLists m (m * n + 1)).length + n + 4)) + 1
          = 30 * ((combLists m (m * n + 1)).length + n + 4) + 1 := by ring
        _ ≤ 31 * ((combLists m (m * n + 1)).length + n + 4) := by omega
        _ ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) :=
            Nat.mul_le_mul_right _ h31
  | none =>
      have hno1 : ¬ ∃ l ∈ c, l.sign = false ∧ countToPhpVarMap m n hm l.var = none := by
        rintro ⟨l, hl, hs, hn_eq⟩
        have hfp := List.find?_eq_none.mp hfind1 l hl
        apply hfp
        dsimp only [p1]
        simp [hs, hn_eq]
      have h2 := hcase.resolve_left hno1
      let p2 : Clause ((n + 1) * n) → Bool := fun c' =>
        c'.all fun l' => c.any fun l => decide (countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign)
      match hfind2 : (fOntoPhpCNF n).find? p2 with
      | none =>
          exfalso
          obtain ⟨c', hc', hcov, _⟩ := h2
          have hfp := List.find?_eq_none.mp hfind2 c' hc'
          apply hfp
          dsimp only [p2]
          rw [List.all_eq_true]; intro l' hl'
          rw [List.any_eq_true]
          obtain ⟨l, hl, hmap, hsg⟩ := hcov l' hl'
          exact ⟨l, hl, decide_eq_true ⟨hmap, hsg⟩⟩
      | some c' =>
          have hc' : c' ∈ fOntoPhpCNF n := List.mem_of_find?_eq_some hfind2
          have hcov : ∀ l' ∈ c', ∃ l ∈ c, countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign := by
            intro l' hl'
            have hfind_p := List.find?_some hfind2
            dsimp only [p2] at hfind_p
            have ha := (List.all_eq_true.mp hfind_p) l' hl'
            obtain ⟨l, hl, hp⟩ := List.any_eq_true.mp ha
            exact ⟨l, hl, of_decide_eq_true hp⟩
          let fs' := c'.map litToAC02
          have hfs'_nx : fs'.all AC02Formula.hasNoXor = true := by
            rw [List.all_eq_true]; intro f hf; obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf
            exact litToAC02_hasNoXor l'
          have hfs'_depth : ∀ f ∈ fs', f.depth ≤ 0 := fun f hf => by
            obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf
            exact le_of_eq (litToAC02_depth l')
          have hfs'_d0 : AC02Formula.depth.maxDepth fs' = 0 := maxDepth_le_zero_of_forall fs' hfs'_depth
          have hc'_len := fOntoPhpCNF_clause_len_le n hn hc'
          have hfs'_len : fs'.length ≤ n + 1 := by dsimp only [fs']; rw [List.length_map]; exact hc'_len
          have hfs'_sz : AC02Formula.size.sumSize fs' ≤ 2 * (n + 1) := by
            refine le_trans (sumSize_le_mul_of_forall 2 fs' fun f hf => by
              obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf; exact litToAC02_size l') ?_
            have hmul := Nat.mul_le_mul_left 2 hfs'_len
            omega
          have hc'G_d : (clauseToAC02 c').depth ≤ 2 := by rw [clauseToAC02_depth]; decide
          have hG_seq_sz : (⟨[], [G]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz := by
            dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
          have hhyp_v : (AC0FregeStep.hyp c').isValid (fOntoPhpCNF n) (ac0FregeRun [] b0.steps) = true :=
            decide_eq_true hc'
          have rhyp := pushSt b0 (.hyp c') hhyp_v
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                rw [clauseToAC02_depth]; decide)
            (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
                change 0 + ((1 + AC02Formula.size.sumSize fs') + 0) + 1 ≤ maxSz
                dsimp only [maxSz]; omega)
          have hloop : ∀ (k : Nat) (hk : k ≤ fs'.length),
              { q : AC0FregeBuilder (fOntoPhpCNF n) 2 maxSz × List Nat //
                (∀ i S, ac0FregeGet (ac0FregeRun [] rhyp.builder.steps) i = some S →
                  ac0FregeGet (ac0FregeRun [] q.1.steps) i = some S) ∧
                q.2.length = k ∧
                (∀ j : Nat, (hj : j < k) →
                  ac0FregeGet (ac0FregeRun [] q.1.steps) (q.2.getD j 0) =
                    some ⟨[fs'[j]'(Nat.lt_of_lt_of_le hj hk)], [G]⟩) ∧
                q.1.steps.length ≤ rhyp.builder.steps.length + 2 * k } := by
            intro k
            induction k with
            | zero =>
                intro _
                exact ⟨(rhyp.builder, []), fun _ _ h => h, rfl, (fun _ hj => by cases hj),
                  Nat.le_add_right _ _⟩
            | succ k ih =>
                intro hk
                let rprev := ih (Nat.le_of_succ_le hk)
                let l' := c'[k]'(by dsimp only [fs'] at hk; rw [List.length_map] at hk; exact hk)
                have hl'_mem : l' ∈ c' := List.getElem_mem _
                have hex_l := hcov l' hl'_mem
                let l := Classical.choose hex_l
                have hl_mem : l ∈ c := (Classical.choose_spec hex_l).1
                have hmap_l := (Classical.choose_spec hex_l).2.1
                have hsign_l := (Classical.choose_spec hex_l).2.2
                have hex_idx := List.mem_iff_getElem.mp hl_mem
                let idx_c : Nat := Classical.choose hex_idx
                have hidx_c : idx_c < c.length := (Classical.choose_spec hex_idx).1
                have hl_eq : c[idx_c] = l := (Classical.choose_spec hex_idx).2
                have hidx_fs : idx_c < fs.length := by dsimp only [fs]; rw [List.length_map]; exact hidx_c
                have hsub_eq : fs.getD idx_c (.const false) = fs'[k]'hk := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_fs, Option.getD_some]
                  dsimp only [fs, fs']
                  rw [List.getElem_map, List.getElem_map, hl_eq]
                  exact substAC02_litToAC02_some hm l l' hmap_l hsign_l
                let phi := fs'[k]'hk
                have hphi_nx : phi.hasNoXor = true := List.all_eq_true.mp hfs'_nx phi (List.getElem_mem hk)
                have hphi_d : phi.depth ≤ 0 := hfs'_depth phi (List.getElem_mem hk)
                have hphi_sz : phi.size ≤ 2 := by
                  dsimp only [phi, fs']; rw [List.getElem_map]; exact litToAC02_size _
                have r_ax := pushSt rprev.1.1 (.ax phi) hphi_nx
                  (by dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
                      omega)
                  (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz]
                      omega)
                have hget_ax : ac0FregeGet (ac0FregeRun [] r_ax.builder.steps) r_ax.idx =
                    some ⟨[phi], [fs.getD idx_c (.const false)]⟩ := by
                  rw [hsub_eq]; exact r_ax.get_eq
                have r_or := pushOrR r_ax.builder r_ax.idx idx_c fs [phi] [] hidx_fs hfs_nx hget_ax
                  (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                      rw [hfs_depth0]; omega)
                  (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]
                      omega)
                refine ⟨(r_or.builder, rprev.1.2 ++ [r_or.idx]), ?_, ?_, ?_, ?_⟩
                · intro i S hi; exact r_or.mono _ _ (r_ax.mono _ _ (rprev.2.1 _ _ hi))
                · rw [List.length_append, List.length_singleton, rprev.2.2.1]
                · intro j hj
                  by_cases hjk : j < k
                  · have hg : (rprev.1.2 ++ [r_or.idx]).getD j 0 = rprev.1.2.getD j 0 := by
                      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (by rw [rprev.2.2.1]; exact hjk)]
                    rw [hg]
                    exact r_or.mono _ _ (r_ax.mono _ _ (rprev.2.2.2.1 j hjk))
                  · have hjeq : j = k := by omega
                    subst j
                    have hg : (rprev.1.2 ++ [r_or.idx]).getD k 0 = r_or.idx := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [rprev.2.2.1]),
                        rprev.2.2.1, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                    rw [hg]; exact r_or.get_eq
                · have h1 := rprev.2.2.2.2
                  have h2 : r_or.builder.steps.length = rprev.1.1.steps.length + 2 := by
                    rw [r_or.len_eq, r_ax.len_eq]
                  dsimp only
                  omega
          let rAll := hloop fs'.length (Nat.le_refl _)
          have hG_nx : G.hasNoXor = true := by
            dsimp only [G, AC02Formula.hasNoXor]
            have : AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor := by
              clear * -
              induction fs with
              | nil => rfl
              | cons _ _ ih => simp [AC02Formula.hasNoXor.allNoXor, ih]
            rw [this, hfs_nx]
          have hor_fs'_nx : (AC02Formula.orList fs').hasNoXor = true := by
            have hall_or : ∀ (l : List (AC02Formula ((n + 1) * n))),
                l.all AC02Formula.hasNoXor = true → (AC02Formula.orList l).hasNoXor = true := by
              intro l hl
              dsimp only [AC02Formula.hasNoXor]
              induction l with
              | nil => rfl
              | cons x xs ih =>
                  simp only [List.all_cons, Bool.and_eq_true] at hl
                  dsimp only [AC02Formula.hasNoXor.allNoXor]
                  rw [hl.1, ih hl.2]; rfl
            exact hall_or fs' hfs'_nx
          have rOrL := pushOrL rAll.1.1 rAll.1.2 fs' [] [G] rAll.2.2.1 rfl
            (by simp only [List.all_cons, List.all_nil, Bool.and_true, hG_nx])
            (fun p hp => by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
              rw [List.length_zip, rAll.2.2.1, min_self] at hj
              simp only [List.getElem_zip]
              have hjd : rAll.1.2[j]'(by rw [rAll.2.2.1]; exact hj) = rAll.1.2.getD j 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rAll.2.2.1]; exact hj),
                  Option.getD_some]
              rw [hjd]; exact rAll.2.2.2.1 j hj)
            (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                rw [hfs'_d0]; omega)
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]
                omega)
          have hhyp_at : ac0FregeGet (ac0FregeRun [] rOrL.builder.steps) rhyp.idx =
              some ⟨[], [AC02Formula.orList fs']⟩ :=
            rOrL.mono _ _ (rAll.2.1 _ _ rhyp.get_eq)
          have rHypW := pushStruct rOrL.builder rhyp.idx [] [.orList fs'] [] [.orList fs', G] hhyp_at
            (fun _ h => by cases h)
            (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
            rfl
            (by simp only [List.all_cons, List.all_nil, Bool.and_true, hor_fs'_nx, hG_nx])
            (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]
                rw [hfs'_d0]; omega)
            (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]
                omega)
          have rCut := pushCut rHypW.builder rHypW.idx rOrL.idx (.orList fs') [] [G]
            rHypW.get_eq (rHypW.mono _ _ rOrL.get_eq)
            (by dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega)
            hG_seq_sz
          have hne : rCut.builder.steps ≠ [] := by
            have hlen : rCut.builder.steps.length = rHypW.builder.steps.length + 1 := rCut.len_eq
            exact List.ne_nil_of_length_pos (by omega)
          have hlast : ac0FregeGet (ac0FregeRun [] rCut.builder.steps) (rCut.builder.steps.length - 1) =
              some ⟨[], [G]⟩ := by
            have hlen : rCut.builder.steps.length - 1 = rCut.idx := by
              rw [rCut.idx_eq, rCut.len_eq]
            rw [hlen]; exact rCut.get_eq
          rw [hG_eq]
          refine ⟨rCut.builder.toDerivation hne hlast, ?_⟩
          have hsz := rCut.builder.toDerivation_symbolSize_le hne hlast
          have hlen_tot : rCut.builder.steps.length ≤ 2 * (n + 1) + 4 := by
            have h1 : rhyp.builder.steps.length = 1 := by rw [rhyp.len_eq]; rfl
            have h2 := rAll.2.2.2.2
            rw [rCut.len_eq, rHypW.len_eq, rOrL.len_eq]
            omega
          refine le_trans hsz ?_
          have hmul : rCut.builder.steps.length * maxSz + 1 ≤ (2 * n + 7) * maxSz := by
            have h1 : 1 ≤ maxSz := by dsimp only [maxSz]; omega
            have hle_m := Nat.mul_le_mul_right maxSz hlen_tot
            have hdist : (2 * (n + 1) + 4) * maxSz + maxSz = (2 * n + 7) * maxSz := by ring
            omega
          refine le_trans hmul ?_
          dsimp only [maxSz]
          calc (2 * n + 7) * (10 * ((combLists m (m * n + 1)).length + n + 4))
              = (20 * n + 70) * ((combLists m (m * n + 1)).length + n + 4) := by ring
            _ ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) :=
                Nat.mul_le_mul_right _ (by omega)

/-- **Pullback of `AC⁰`-Frege Refutations from `Count_m^{m·n+1}` to `fOntoPhpCNF n`:**
every depth-`d` `AC⁰`-Frege refutation of `countCompleteCNF m (m * n + 1)` (`m ≥ 2`, `n ≥ 1`)
pulls back via `ac0Frege_cnf_pullback` to a depth-`max d 2` refutation of `fOntoPhpCNF n`
of symbol size multiplied by at most `20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)`. -/
noncomputable def countCompleteCNF_ac0Frege_pullback_fOntoPhp {m n d : Nat} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d) :
    { π' : AC0FregeRefutation (fOntoPhpCNF n) (max d 2) //
      π'.symbolSize ≤ π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) } := by
  let B := 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)
  have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith
  have r := ac0Frege_cnf_pullback (countToPhpSubst m n hm) (countToPhpSubst_noXor m n hm)
    (countToPhpSubst_depth m n hm) (Nat.le_refl 1) (countToPhpSubst_size m n hm) hB1
    (fun c hc => deriveCountClauseUnderPhpSubst m n hm hn c hc) π
  have hmax : max 1 B = B := Nat.max_eq_right hB1
  exact ⟨r.1, by simpa [hmax] using r.2⟩

/-- **Unconditional Exponential `AC⁰`-Frege Lower Bound for `Count_m^{m·n+1}` (`∀ m ≥ 2`):**
for EVERY `m ≥ 2` and depth bound `d : Nat`, letting `E := 5 ^ (max d 2 + 2)` and `N₀ := 4 ^ E`,
every `n ≥ max 1 N₀` and every `π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d` satisfies
`4 ≤ natRoot E n` and
`2 ^ (natRoot E n) ≤ π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4))`. -/
theorem countCompleteCNF_ac0Frege_exp_lower_bound (m d : Nat) (hm : 2 ≤ m) :
    let E := 5 ^ (max d 2 + 2)
    let N₀ := 4 ^ E
    ∀ (n : Nat), max 1 N₀ ≤ n →
      ∀ (π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d),
        4 ≤ natRoot E n ∧
        2 ^ (natRoot E n) ≤
          π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) := by
  intro E N₀ n hn π
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hN0 : N₀ ≤ n := le_trans (Nat.le_max_right _ _) hn
  obtain ⟨π', hπ'⟩ := countCompleteCNF_ac0Frege_pullback_fOntoPhp hm hn1 π
  obtain ⟨h4, hlb⟩ := ac0Frege_fOntoPhp_exponential_lower_bound (max d 2) n hN0 π'
  exact ⟨h4, le_trans hlb hπ'⟩

private theorem nat_pow_mono {a k : Nat} (ha : 1 ≤ a) (hk : 1 ≤ k) : a ≤ a ^ k := by
  calc a = a ^ 1 := (Nat.pow_one a).symm
    _ ≤ a ^ k := Nat.pow_le_pow_right ha hk

/-- Standard combinatorial upper bound `Nat.choose N m ≤ N ^ m`. -/
theorem choose_le_pow_self (N m : Nat) : Nat.choose N m ≤ N ^ m := by
  induction m generalizing N with
  | zero => simp
  | succ m ih =>
      induction N with
      | zero => simp
      | succ N ihN =>
          rw [Nat.choose_succ_succ]
          have h1 : Nat.choose N m ≤ (N + 1) ^ m := le_trans (ih N) (Nat.pow_le_pow_left (by omega) m)
          have h2 : Nat.choose N (m + 1) ≤ N ^ (m + 1) := ihN
          have ha : N ^ (m + 1) ≤ N * (N + 1) ^ m := by
            rw [Nat.pow_succ']; exact Nat.mul_le_mul_left N (Nat.pow_le_pow_left (by omega) m)
          have hN_le : N ^ (m + 1) + (N + 1) ^ m ≤ (N + 1) ^ (m + 1) := by
            calc N ^ (m + 1) + (N + 1) ^ m
                ≤ N * (N + 1) ^ m + (N + 1) ^ m := Nat.add_le_add_right ha _
              _ = (N + 1) * (N + 1) ^ m := by ring
              _ = (N + 1) ^ (m + 1) := by rw [Nat.pow_succ']
          change Nat.choose N m + Nat.choose N (m + 1) ≤ (N + 1) ^ (m + 1)
          omega

private theorem sq_le_two_pow_local : ∀ r : Nat, 10 ≤ r → 8 * r ^ 2 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h => by omega
  | 10, _ => by decide
  | r + 11, _ => by
      have ih := sq_le_two_pow_local (r + 10) (by omega)
      have h1 : (r + 11) ^ 2 ≤ 2 * (r + 10) ^ 2 := by rw [Nat.pow_two, Nat.pow_two]; nlinarith
      have h2 : 2 ^ (r + 11) = 2 * 2 ^ (r + 10) := by rw [Nat.pow_succ]; omega
      omega

private theorem countComplete_cnfSize_le (m N : Nat) :
    cnfSize (countCompleteCNF m N) ≤
      (N * (1 + (combLists m N).length * (combLists m N).length)) * ((combLists m N).length + 2) := by
  have hcl_succ : ∀ c ∈ countCompleteCNF m N, c.length + 1 ≤ (combLists m N).length + 2 := by
    intro c hc
    dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
      completeCountSpec] at hc
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
    dsimp only [modPExactlyOneClauses] at hcv
    rcases List.mem_cons.mp hcv with rfl | hpairs
    · rw [List.length_map]
      have hL : (completeInc m N v).length ≤ (combLists m N).length := by
        dsimp only [completeInc]
        exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
      omega
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hpairs
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
      by_cases hlt : i.val < j.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hj; subst hj
        have h1 : i.val + 1 < j.val + 1 := by omega
        have hlen : (completeInc m N v).length ≤ (combLists m N).length := by
          dsimp only [completeInc]
          exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
        have h2 : 2 ≤ (combLists m N).length := by omega
        simp only [List.length_cons, List.length_nil]
        omega
      · simp [hlt] at hj
  have hlen_cnf : (countCompleteCNF m N).length ≤
      N * (1 + (combLists m N).length * (combLists m N).length) := by
    dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
      completeCountSpec]
    have hlen_v : ∀ v : Fin N,
        (modPExactlyOneClauses (completeInc m N v)).length ≤ 1 + (combLists m N).length * (combLists m N).length := by
      intro v
      dsimp only [modPExactlyOneClauses]
      rw [List.length_cons]
      have hL : (completeInc m N v).length ≤ (combLists m N).length := by
        dsimp only [completeInc]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
      have hp : ((List.finRange (completeInc m N v).length).flatMap fun i =>
          (List.finRange (completeInc m N v).length).filterMap fun j =>
            if i.val < j.val then some ([⟨(completeInc m N v).get i, false⟩,
              ⟨(completeInc m N v).get j, false⟩] : Clause (combLists m N).length) else none).length ≤
          (combLists m N).length * (combLists m N).length := by
        rw [List.length_flatMap]
        have hper : ∀ x ∈ (List.finRange (completeInc m N v).length).map (fun i =>
            ((List.finRange (completeInc m N v).length).filterMap fun j =>
              if i.val < j.val then some ([⟨(completeInc m N v).get i, false⟩,
                ⟨(completeInc m N v).get j, false⟩] : Clause (combLists m N).length) else none).length),
            x ≤ (completeInc m N v).length := by
          intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
          exact le_trans (List.length_filterMap_le _ _) (le_of_eq List.length_finRange)
        have hs := List.sum_le_length_nsmul _ _ hper
        rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
        exact le_trans hs (Nat.mul_le_mul hL hL)
      omega
    rw [List.length_flatMap]
    have hper : ∀ x ∈ (List.finRange N).map (fun v => (modPExactlyOneClauses (completeInc m N v)).length),
        x ≤ 1 + (combLists m N).length * (combLists m N).length := by
      intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact hlen_v v
    have hs := List.sum_le_length_nsmul _ _ hper
    rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
    exact hs
  exact le_trans (cnfSize_le ((combLists m N).length + 2) (countCompleteCNF m N) hcl_succ)
    (Nat.mul_le_mul_right _ hlen_cnf)

/-- **Superpolynomial `AC⁰`-Frege Lower Bound for `countCompleteCNF m (m * n + 1)`:**
for every `m ≥ 2`, depth `d`, exponent `k`, and constant `C`, there exists `n ≥ 1` such that
every depth-`d` `AC⁰`-Frege refutation `π` of `countCompleteCNF m (m * n + 1)` exceeds
`C * ((combLists m (m * n + 1)).length + cnfSize (countCompleteCNF m (m * n + 1)) + m * n + 10) ^ k`. -/
theorem countCompleteCNF_ac0Frege_superpoly_lower_bound (m d k C : Nat) (hm : 2 ≤ m) :
    ∃ n : Nat, 1 ≤ n ∧
      ∀ (π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d),
        C * ((combLists m (m * n + 1)).length + cnfSize (countCompleteCNF m (m * n + 1)) +
          m * n + 10) ^ k < π.symbolSize := by
  let E := 5 ^ (max d 2 + 2)
  have hEpos : 1 ≤ E := Nat.pow_pos (by decide)
  let N₀ := 4 ^ E
  let D := (3 * m + 4) * (k + 1)
  let C_big := (C + 1) * (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1)
  let t := max N₀ (max 10 (max C_big (D * E + 1))) + 1
  let r := t * (D * E + 1)
  let n := r ^ E
  have ht10 : 10 ≤ t := by dsimp only [t]; omega
  have htDE : D * E + 1 ≤ t := by dsimp only [t]; omega
  have hr4 : max 1 N₀ ≤ n := by
    have hrt : t ≤ r := Nat.le_mul_of_pos_right t (by omega)
    have h4 : max 1 N₀ ≤ r := by dsimp only [t] at *; omega
    exact le_trans h4 (nat_pow_mono (by omega) hEpos)
  have hr_root : r ≤ natRoot E n := natRoot_ge_of_pow_le hEpos (le_refl n)
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_left _ _) hr4
  refine ⟨n, hn1, fun π => ?_⟩
  have hlb := (countCompleteCNF_ac0Frege_exp_lower_bound m d hm n hr4 π).2
  have hpow2 : 2 ^ r ≤ 2 ^ natRoot E n := Nat.pow_le_pow_right Nat.two_pos hr_root
  have hV_le : m * n + 1 ≤ (m + 2) * (n + 2) := by nlinarith
  have hE_le : (combLists m (m * n + 1)).length ≤ (m + 2) ^ m * (n + 2) ^ m := by
    rw [combLists_length]
    calc Nat.choose (m * n + 1) m
        ≤ (m * n + 1) ^ m := choose_le_pow_self _ m
      _ ≤ ((m + 2) * (n + 2)) ^ m := Nat.pow_le_pow_left hV_le m
      _ = (m + 2) ^ m * (n + 2) ^ m := Nat.mul_pow _ _ m
  have hsz_le : (combLists m (m * n + 1)).length + cnfSize (countCompleteCNF m (m * n + 1)) +
      m * n + 10 ≤ 4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2) := by
    have hcnf := countComplete_cnfSize_le m (m * n + 1)
    have hm_pos : 1 ≤ m + 2 := by omega
    have hn_pos : 1 ≤ n + 2 := by omega
    have hpowE : ∀ a : Nat, a ≤ 3 * m + 2 → (n + 2) ^ a ≤ (n + 2) ^ (3 * m + 2) :=
      fun a ha => Nat.pow_le_pow_right hn_pos ha
    have hpowM : ∀ a : Nat, a ≤ 3 * m + 3 → (m + 2) ^ a ≤ (m + 2) ^ (3 * m + 3) :=
      fun a ha => Nat.pow_le_pow_right hm_pos ha
    let U := (combLists m (m * n + 1)).length
    have hU2 : U ≤ (m + 2) ^ m * (n + 2) ^ m := hE_le
    have hsq : U * U ≤ (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m) := by
      calc U * U ≤ ((m + 2) ^ m * (n + 2) ^ m) * ((m + 2) ^ m * (n + 2) ^ m) :=
            Nat.mul_le_mul hU2 hU2
        _ = ((m + 2) ^ m * (m + 2) ^ m) * ((n + 2) ^ m * (n + 2) ^ m) := by ring
        _ = (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m) := by rw [← Nat.pow_add, ← Nat.pow_add, Nat.two_mul]
    have h1_u2 : 1 + U * U ≤ 2 * (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m) := by
      have hpos : 1 ≤ (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m) := Nat.mul_pos (Nat.pow_pos hm_pos) (Nat.pow_pos hn_pos)
      rw [Nat.mul_assoc]; omega
    have hterm1 : (m * n + 1) * (1 + U * U) ≤ 2 * (m + 2) ^ (2 * m + 1) * (n + 2) ^ (2 * m + 1) := by
      calc (m * n + 1) * (1 + U * U)
          ≤ ((m + 2) * (n + 2)) * (2 * (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m)) :=
            Nat.mul_le_mul hV_le h1_u2
        _ = 2 * ((m + 2) ^ (2 * m) * (m + 2)) * ((n + 2) ^ (2 * m) * (n + 2)) := by ring
        _ = 2 * (m + 2) ^ (2 * m + 1) * (n + 2) ^ (2 * m + 1) := by rw [← Nat.pow_succ, ← Nat.pow_succ]
    have hU_2 : U + 2 ≤ 2 * (m + 2) ^ m * (n + 2) ^ m := by
      have hm2 : 2 ≤ (m + 2) ^ m := le_trans (by omega) (nat_pow_mono (by omega) (by omega : 1 ≤ m))
      have hpos2 : 2 ≤ (m + 2) ^ m * (n + 2) ^ m :=
        le_trans hm2 (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn_pos))
      rw [Nat.mul_assoc]; omega
    have hcnf2 : cnfSize (countCompleteCNF m (m * n + 1)) ≤
        4 * (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) := by
      calc cnfSize (countCompleteCNF m (m * n + 1))
          ≤ (m * n + 1) * (1 + U * U) * (U + 2) := hcnf
        _ ≤ (2 * (m + 2) ^ (2 * m + 1) * (n + 2) ^ (2 * m + 1)) *
              (2 * (m + 2) ^ m * (n + 2) ^ m) := Nat.mul_le_mul hterm1 hU_2
        _ = 4 * ((m + 2) ^ (2 * m + 1) * (m + 2) ^ m) *
              ((n + 2) ^ (2 * m + 1) * (n + 2) ^ m) := by ring
        _ = 4 * (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) := by
            rw [← Nat.pow_add, ← Nat.pow_add, show 2 * m + 1 + m = 3 * m + 1 by omega]
    have hM_big : (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2) ≥
        (m + 2) ^ m * (n + 2) ^ m + 4 * (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) +
        (m * n + 10) := by
      have hA : (m + 2) ^ m * (n + 2) ^ m ≤ (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hm_pos (by omega : m ≤ 3 * m + 1))
          (Nat.pow_le_pow_right hn_pos (by omega : m ≤ 3 * m + 1))
      have hB : m * n + 10 ≤ 4 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) := by
        have hm3 : m + 10 ≤ 4 * (m + 2) ^ (3 * m + 1) := by
          have : m + 2 ≤ (m + 2) ^ (3 * m + 1) :=
            nat_pow_mono (by omega) (by omega : 1 ≤ 3 * m + 1)
          have h4 : 16 ≤ 4 * (m + 2) ^ (3 * m + 1) := by omega
          omega
        have hn1' : n + 1 ≤ (n + 2) ^ (3 * m + 1) :=
          le_trans (by omega) (nat_pow_mono (by omega) (by omega : 1 ≤ 3 * m + 1))
        have hmn : m * n + 10 ≤ (m + 10) * (n + 1) := by
          calc m * n + 10 ≤ m * n + m + 10 * n + 10 := by omega
            _ = (m + 10) * (n + 1) := by ring
        exact le_trans hmn (le_trans (Nat.mul_le_mul hm3 hn1') (by rw [Nat.mul_assoc]))
      have h9 : 9 ≤ (m + 2) ^ 2 := by
        have : 4 ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      have hpow_m2 : (m + 2) ^ (3 * m + 3) = (m + 2) ^ (3 * m + 1) * (m + 2) ^ 2 := by
        rw [← Nat.pow_add]
      have hpow_e2 : (n + 2) ^ (3 * m + 1) ≤ (n + 2) ^ (3 * m + 2) := hpowE (3 * m + 1) (by omega)
      have hsum9 : (m + 2) ^ m * (n + 2) ^ m + 4 * (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) + (m * n + 10) ≤
          9 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) := by
        rw [Nat.mul_assoc 4]
        omega
      calc (m + 2) ^ m * (n + 2) ^ m + 4 * (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) + (m * n + 10)
          ≤ 9 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) := hsum9
        _ ≤ (m + 2) ^ 2 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 2)) :=
            Nat.mul_le_mul h9 (Nat.mul_le_mul_left _ hpow_e2)
        _ = (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2) := by rw [hpow_m2]; ring
    rw [Nat.mul_assoc 4] at hcnf2
    have hM_big' : (m + 2) ^ m * (n + 2) ^ m + 4 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) +
        (m * n + 10) ≤ (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2) := by
      rw [← Nat.mul_assoc 4]; exact hM_big
    have htot : U + cnfSize (countCompleteCNF m (m * n + 1)) + m * n + 10 ≤
        (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2) := by omega
    rw [Nat.mul_assoc]
    exact le_trans htot (Nat.le_mul_of_pos_left _ (by decide))
  have hB_le : 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) ≤
      40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2) := by
    have hn4 : n + 4 ≤ 2 * (n + 2) := by omega
    have hU4 : (combLists m (m * n + 1)).length + n + 4 ≤ 2 * (m + 2) ^ m * (n + 2) ^ (m + 1) := by
      have hm_pos : 1 ≤ m + 2 := by omega
      have hn_pos : 1 ≤ n + 2 := by omega
      have h1 : (combLists m (m * n + 1)).length ≤ (m + 2) ^ m * (n + 2) ^ (m + 1) :=
        le_trans hE_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_pos (Nat.le_succ m)))
      have h2 : n + 4 ≤ (m + 2) ^ m * (n + 2) ^ (m + 1) := by
        have hm4 : 2 ≤ (m + 2) ^ m := le_trans (by omega) (nat_pow_mono (by omega) (by omega : 1 ≤ m))
        have hn2 : n + 2 ≤ (n + 2) ^ (m + 1) := nat_pow_mono (by omega) (by omega : 1 ≤ m + 1)
        nlinarith
      rw [Nat.mul_assoc]
      omega
    have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hn4) hU4
    have h40 : 80 ≤ 40 * (m + 2) := by omega
    calc 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)
        ≤ (20 * (2 * (n + 2))) * (2 * (m + 2) ^ m * (n + 2) ^ (m + 1)) := hp
      _ = 80 * (m + 2) ^ m * ((n + 2) ^ (m + 1) * (n + 2)) := by ring
      _ ≤ (40 * (m + 2)) * (m + 2) ^ m * (n + 2) ^ (m + 2) := by
          rw [Nat.pow_succ (n + 2) (m + 1)]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h40)
      _ = 40 * ((m + 2) * (m + 2) ^ m) * (n + 2) ^ (m + 2) := by ring
      _ = 40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2) := by rw [← Nat.pow_succ']
  have hr_pow : n + 2 ≤ (r + 2) ^ E := by
    have hpos : ∀ a b t' : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ t' → a ^ t' + b ^ t' ≤ (a + b) ^ t' := by
      intro a b t' ha hb ht'
      induction t' with
      | zero => omega
      | succ e ih =>
          by_cases he : e = 0
          · subst he; simp
          · have ih' := ih (by omega)
            rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
            have hdist : (a + b) ^ e * (a + b) = (a + b) ^ e * a + (a + b) ^ e * b := by ring
            have hmul1 : a ^ e * a ≤ (a + b) ^ e * a :=
              Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega) e)
            have hmul2 : b ^ e * b ≤ (a + b) ^ e * b :=
              Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega) e)
            omega
    have hr_pos : 1 ≤ r := Nat.mul_pos (by dsimp only [t]; omega) (by omega)
    have hbi := hpos r 2 E hr_pos (by decide) hEpos
    have h2e : 2 ≤ 2 ^ E := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hEpos)
    dsimp only [n]; omega
  have hRHS_big : (C * ((combLists m (m * n + 1)).length + cnfSize (countCompleteCNF m (m * n + 1)) +
      m * n + 10) ^ k + 1) * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) ≤
      C_big * (r + 2) ^ (D * E) := by
    have hC1 : C * ((4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k) + 1 ≤
        (C + 1) * (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k := by
      have hp : 1 ≤ (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k := Nat.pow_pos (by positivity)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow_k := Nat.pow_le_pow_left hsz_le k
    have hmain : (C * ((combLists m (m * n + 1)).length + cnfSize (countCompleteCNF m (m * n + 1)) +
        m * n + 10) ^ k + 1) * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) ≤
        ((C + 1) * (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k) *
          (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2)) :=
      Nat.mul_le_mul (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left C hpow_k) 1) hC1) hB_le
    have hpow_comb : ((4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k) *
        (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2)) ≤
        (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1) * (n + 2) ^ ((3 * m + 4) * (k + 1)) := by
      have hm4 : 4 * (m + 2) ^ (3 * m + 3) ≤ 40 * (m + 2) ^ (3 * m + 5) := by
        have hle : (m + 2) ^ (3 * m + 3) ≤ (m + 2) ^ (3 * m + 5) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hm40 : 40 * (m + 2) ^ (m + 1) ≤ 40 * (m + 2) ^ (3 * m + 5) :=
        Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right (by omega) (by omega))
      have he1 : (n + 2) ^ (3 * m + 2) ≤ (n + 2) ^ (3 * m + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have he2 : (n + 2) ^ (m + 2) ≤ (n + 2) ^ (3 * m + 4) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      calc (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k *
              (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2))
          ≤ ((40 * (m + 2) ^ (3 * m + 5)) * (n + 2) ^ (3 * m + 4)) ^ k *
              ((40 * (m + 2) ^ (3 * m + 5)) * (n + 2) ^ (3 * m + 4)) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul hm4 he1) k) (Nat.mul_le_mul hm40 he2)
        _ = ((40 * (m + 2) ^ (3 * m + 5)) * (n + 2) ^ (3 * m + 4)) ^ (k + 1) := (Nat.pow_succ _ k).symm
        _ = (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1) * ((n + 2) ^ (3 * m + 4)) ^ (k + 1) := Nat.mul_pow _ _ _
        _ = (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1) * (n + 2) ^ ((3 * m + 4) * (k + 1)) := by
            rw [← Nat.pow_mul]
    have hD_pow : (n + 2) ^ D ≤ (r + 2) ^ (D * E) := by
      calc (n + 2) ^ D ≤ ((r + 2) ^ E) ^ D := Nat.pow_le_pow_left hr_pow D
        _ = (r + 2) ^ (E * D) := (Nat.pow_mul _ E D).symm
        _ = (r + 2) ^ (D * E) := by rw [Nat.mul_comm]
    refine le_trans hmain ?_
    calc (C + 1) * (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k *
            (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2))
        = (C + 1) * ((4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k *
            (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2))) := by ring
      _ ≤ (C + 1) * ((40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1) * (n + 2) ^ D) :=
          Nat.mul_le_mul_left (C + 1) hpow_comb
      _ = C_big * (n + 2) ^ D := by dsimp only [C_big]; ring
      _ ≤ C_big * (r + 2) ^ (D * E) := Nat.mul_le_mul_left C_big hD_pow
  have hbeat : C_big * (r + 2) ^ (D * E) < 2 ^ r := by
    have hr_sq : r + 2 ≤ 2 ^ t := by
      have h1 : r ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left t htDE
      have h2 : r + 2 ≤ 8 * t ^ 2 := by nlinarith
      exact le_trans h2 (sq_le_two_pow_local t ht10)
    have hC_lt : C_big < 2 ^ t := by
      have h1 : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left t (by omega)
      have hCt : C_big < t := by dsimp only [t]; omega
      exact lt_of_lt_of_le (by omega : C_big < 8 * t ^ 2) (sq_le_two_pow_local t ht10)
    have hmul : C_big * (r + 2) ^ (D * E) < 2 ^ t * (2 ^ t) ^ (D * E) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega)))
        (Nat.mul_le_mul_left (2 ^ t) (Nat.pow_le_pow_left hr_sq (D * E)))
    have hpow_r : 2 ^ t * (2 ^ t) ^ (D * E) = 2 ^ r := by
      dsimp only [r]; rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    exact hpow_r ▸ hmul
  by_contra hle
  have hle' := Nat.le_of_not_gt hle
  have h1 : π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) < 2 ^ r :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : π.symbolSize ≤ _ + 1)) (lt_of_le_of_lt hRHS_big hbeat)
  exact Nat.not_lt_of_ge (le_trans hpow2 hlb) h1

/-- **Unconditional All-Modulus Strict Separation `AC⁰-Frege ⊊_p AC⁰[p]-Frege` (`∀ p ≥ 2, d ≥ 1`):**
for EVERY modulus `p ≥ 2` and EVERY depth bound `d ≥ 1`:
1. `ac0ModPFregeSystem p d _` strictly `p`-dominates `ac0PKFregeSystem d`;
2. `ac0ModPFregeSystem p d _` strictly `p`-dominates formula-based `ac0FregeSystem d`;
3. `ac0ModPFregeSystem p d _` strictly `p`-dominates general DAG Resolution `dagResSystem`;
4. for EVERY `d₀ : Nat`, `¬ PSimulates (ac0PKFregeSystem d₀) (ac0ModPFregeSystem p d _)`. -/
theorem ac0ModP_strictly_p_dominates_ac0PKFrege_all (p d : Nat) (hp : 2 ≤ p) (hd : 1 ≤ d) :
    StrictPSimulates (ac0ModPFregeSystem p d (by omega)) (ac0PKFregeSystem d) ∧
    StrictPSimulates (ac0ModPFregeSystem p d (by omega)) (ac0FregeSystem d) ∧
    StrictPSimulates (ac0ModPFregeSystem p d (by omega)) dagResSystem ∧
    (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0ModPFregeSystem p d (by omega))) := by
  have hp0 : 0 < p := by omega
  have hno_sim : ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (ac0ModPFregeSystem p d hp0) := by
    intro d₀ ⟨c, k, hsim⟩
    let C_ub := (500 * p ^ 2 + 6000 * p ^ 3) * (2 * p + 25) ^ 4
    let C_tot := c * (C_ub + 2) ^ k + 1
    let K_tot := 8 * k
    obtain ⟨n, hn1, hlb⟩ := countCompleteCNF_ac0Frege_superpoly_lower_bound p d₀ K_tot C_tot hp
    have hndiv : ¬ (p ∣ p * n + 1) := by
      intro hdvd; have h1 : p ∣ 1 := (Nat.dvd_add_right ⟨n, rfl⟩).mp hdvd
      exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
    obtain ⟨πp, hπp⟩ := countCompleteCNF_ac0ModPFrege_poly_refutation hp hd (dvd_refl p) hndiv
    obtain ⟨π0, hπ0⟩ := hsim (n := (combLists p (p * n + 1)).length)
      (cnf := countCompleteCNF p (p * n + 1)) πp
    let U := (combLists p (p * n + 1)).length
    let S_p := U + cnfSize (countCompleteCNF p (p * n + 1)) + p * n + 10
    have hS1 : 1 ≤ S_p := by dsimp only [S_p]; omega
    have hπp_le : (ac0ModPFregeSystem p d hp0).size πp + cnfSize (countCompleteCNF p (p * n + 1)) +
        U + 2 ≤ (C_ub + 2) * S_p ^ 8 := by
      have hV_le : p * n + 1 ≤ S_p := by dsimp only [S_p]; omega
      have hU_le : U ≤ S_p := by dsimp only [S_p, U]; omega
      have hS_sq : S_p ≤ S_p ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S_p hS1
      have hU12 : U + 12 ≤ 2 * S_p := by dsimp only [S_p, U]; omega
      have hU3 : (U + 12) ^ 3 ≤ 8 * S_p ^ 3 := by
        calc (U + 12) ^ 3 ≤ (2 * S_p) ^ 3 := Nat.pow_le_pow_left hU12 3
          _ = 8 * S_p ^ 3 := by ring
      have hA : (p * n + 1) * (500 * p * p * (U + 12) ^ 3) ≤ 4000 * p ^ 2 * S_p ^ 8 := by
        have hS48 : S_p ^ 4 ≤ S_p ^ 8 := Nat.pow_le_pow_right hS1 (by decide)
        calc (p * n + 1) * (500 * p * p * (U + 12) ^ 3)
            ≤ S_p * (500 * p * p * (8 * S_p ^ 3)) := Nat.mul_le_mul hV_le (Nat.mul_le_mul_left _ hU3)
          _ = 4000 * p ^ 2 * S_p ^ 4 := by ring
          _ ≤ 4000 * p ^ 2 * S_p ^ 8 := Nat.mul_le_mul_left _ hS48
      have hlin : p * U + (p * n + 1) * U + (p * n + 1) + p + 12 ≤ (2 * p + 25) * S_p ^ 2 := by
        have h1 : p * U ≤ p * S_p ^ 2 := Nat.mul_le_mul_left p (le_trans hU_le hS_sq)
        have h2 : (p * n + 1) * U ≤ S_p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hV_le hU_le
        have h3 : p * n + 1 ≤ S_p ^ 2 := le_trans hV_le hS_sq
        have h1_sq : 1 ≤ S_p ^ 2 := Nat.pow_pos hS1
        have h4 : p + 12 ≤ (p + 12) * S_p ^ 2 := Nat.le_mul_of_pos_right _ h1_sq
        have : p * S_p ^ 2 + S_p ^ 2 + S_p ^ 2 + (p + 12) * S_p ^ 2 = (2 * p + 14) * S_p ^ 2 := by ring
        nlinarith
      have hB : 6000 * p ^ 3 * (p * U + (p * n + 1) * U + (p * n + 1) + p + 12) ^ 4 ≤
          6000 * p ^ 3 * (2 * p + 25) ^ 4 * S_p ^ 8 := by
        have hp4 := Nat.pow_le_pow_left hlin 4
        have heq : ((2 * p + 25) * S_p ^ 2) ^ 4 = (2 * p + 25) ^ 4 * S_p ^ 8 := by ring
        rw [heq] at hp4
        calc 6000 * p ^ 3 * (p * U + (p * n + 1) * U + (p * n + 1) + p + 12) ^ 4
            ≤ 6000 * p ^ 3 * ((2 * p + 25) ^ 4 * S_p ^ 8) := Nat.mul_le_mul_left _ hp4
          _ = 6000 * p ^ 3 * (2 * p + 25) ^ 4 * S_p ^ 8 := by ring
      have hS8 : 1 ≤ S_p ^ 8 := Nat.pow_pos hS1
      have hC_pos : 4000 * p ^ 2 ≤ 500 * p ^ 2 * (2 * p + 25) ^ 4 := by
        have h1 : 8 ≤ (2 * p + 25) ^ 4 :=
          le_trans (by decide : 8 ≤ 25 ^ 4) (Nat.pow_le_pow_left (by omega : 25 ≤ 2 * p + 25) 4)
        have hmul := Nat.mul_le_mul_left (500 * p ^ 2) h1
        nlinarith
      have hcnf_le : cnfSize (countCompleteCNF p (p * n + 1)) + U + 2 ≤ 2 * S_p ^ 8 := by
        have : cnfSize (countCompleteCNF p (p * n + 1)) + U + 2 ≤ 2 * S_p := by
          dsimp only [S_p, U]; omega
        have hS18 : S_p ≤ S_p ^ 8 := nat_pow_mono hS1 (by decide)
        omega
      have hpi_sz : (ac0ModPFregeSystem p d hp0).size πp ≤
          (p * n + 1) * (500 * p * p * (U + 12) ^ 3) +
          6000 * p ^ 3 * (p * U + (p * n + 1) * U + (p * n + 1) + p + 12) ^ 4 := hπp
      have hA' : (p * n + 1) * (500 * p * p * (U + 12) ^ 3) ≤
          500 * p ^ 2 * (2 * p + 25) ^ 4 * S_p ^ 8 :=
        le_trans hA (Nat.mul_le_mul_right _ hC_pos)
      have hAB : (p * n + 1) * (500 * p * p * (U + 12) ^ 3) +
          6000 * p ^ 3 * (p * U + (p * n + 1) * U + (p * n + 1) + p + 12) ^ 4 ≤ C_ub * S_p ^ 8 := by
        have hadd := Nat.add_le_add hA' hB
        have heq : 500 * p ^ 2 * (2 * p + 25) ^ 4 * S_p ^ 8 +
            6000 * p ^ 3 * (2 * p + 25) ^ 4 * S_p ^ 8 = C_ub * S_p ^ 8 := by
          dsimp only [C_ub]; ring
        exact le_trans hadd (le_of_eq heq)
      have hsum_add : (ac0ModPFregeSystem p d hp0).size πp + cnfSize (countCompleteCNF p (p * n + 1)) + U + 2 =
          (ac0ModPFregeSystem p d hp0).size πp + (cnfSize (countCompleteCNF p (p * n + 1)) + U + 2) := by ring
      calc (ac0ModPFregeSystem p d hp0).size πp + cnfSize (countCompleteCNF p (p * n + 1)) + U + 2
          = (ac0ModPFregeSystem p d hp0).size πp +
              (cnfSize (countCompleteCNF p (p * n + 1)) + U + 2) := hsum_add
        _ ≤ C_ub * S_p ^ 8 + 2 * S_p ^ 8 := Nat.add_le_add (le_trans hpi_sz hAB) hcnf_le
        _ = (C_ub + 2) * S_p ^ 8 := by ring
    have hpow_k : c * ((ac0ModPFregeSystem p d hp0).size πp +
        cnfSize (countCompleteCNF p (p * n + 1)) + U + 2) ^ k ≤ C_tot * S_p ^ K_tot := by
      have hp1 := Nat.pow_le_pow_left hπp_le k
      have heq : ((C_ub + 2) * S_p ^ 8) ^ k = (C_ub + 2) ^ k * S_p ^ K_tot := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      rw [heq] at hp1
      have hc_le : c * (C_ub + 2) ^ k ≤ C_tot := by dsimp only [C_tot]; omega
      calc c * ((ac0ModPFregeSystem p d hp0).size πp + cnfSize (countCompleteCNF p (p * n + 1)) + U + 2) ^ k
          ≤ c * ((C_ub + 2) ^ k * S_p ^ K_tot) := Nat.mul_le_mul_left c hp1
        _ = (c * (C_ub + 2) ^ k) * S_p ^ K_tot := by ring
        _ ≤ C_tot * S_p ^ K_tot := Nat.mul_le_mul_right _ hc_le
    exact Nat.not_lt_of_ge (le_trans hπ0 hpow_k) (hlb π0)
  exact ⟨⟨ac0ModPFrege_p_simulates_ac0PKFrege p d hp0, hno_sim d⟩,
    ⟨ac0ModPFrege_p_simulates_ac0Frege p d hp0,
      fun h => hno_sim d (psimulates_trans (ac0PKFrege_p_simulates_ac0Frege d) h)⟩,
    ⟨ac0ModPFrege_p_simulates_dagRes p d hp0 hd,
      fun h => hno_sim d (psimulates_trans (ac0PKFrege_p_simulates_dagRes_ge hd) h)⟩,
    hno_sim⟩

/-! ## Section 3: BIKPP `q`-Matching Decision Trees & Unconditional `Ω(N / q²)` Height LB -/

/-- **BIKPP `q`-Matching Decision Tree (`QMatchTree q N`):**
adaptive query tree over hyperedges of `K_N^{(q)}`. Each internal node `.query v cont` queries
vertex `v : Fin N` and branches on which hyperedge `e : Fin (combLists q N).length` covers `v`. -/
inductive QMatchTree (q N : Nat) : Type where
  | leaf (val : Bool) : QMatchTree q N
  | query (v : Fin N) (cont : Fin (combLists q N).length → QMatchTree q N) : QMatchTree q N

/-- Leaf negation `T.neg` flipping Boolean verdicts `true ↔ false` at every leaf. -/
def QMatchTree.neg {q N : Nat} : QMatchTree q N → QMatchTree q N
  | .leaf b => .leaf (!b)
  | .query v cont => .query v fun e => (cont e).neg

/-- Height of a `QMatchTree q N` (maximum query depth over all incident hyperedges). -/
noncomputable def QMatchTree.height {q N : Nat} : QMatchTree q N → Nat
  | .leaf _ => 0
  | .query v cont => ((completeInc q N v).toFinset.sup fun e => (cont e).height) + 1

/-- Height is invariant under `QMatchTree.neg`. -/
theorem QMatchTree.height_neg {q N : Nat} (T : QMatchTree q N) : T.neg.height = T.height := by
  induction T with
  | leaf _ => rfl
  | query v cont ih =>
      dsimp only [QMatchTree.neg, QMatchTree.height]
      congr 1
      refine Finset.sup_congr rfl fun e _ => ih e

/-- Atomic variable tree of height `1` testing `e = e₀` by querying vertex `v`. -/
def QMatchTree.ofVar {q N : Nat} (v : Fin N) (e₀ : Fin (combLists q N).length) : QMatchTree q N :=
  .query v fun e => .leaf (decide (e = e₀))

/-- Exact multilinear polynomial representation `qTreeToPoly R q N T` of a `q`-matching decision
tree `T : QMatchTree q N` over any commutative ring `R`. -/
noncomputable def qTreeToPoly (R : Type) [CommRing R] (q N : Nat) :
    QMatchTree q N → MvPolynomial (Fin (combLists q N).length) R
  | .leaf true => 1
  | .leaf false => 0
  | .query v cont =>
      ∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e * qTreeToPoly R q N (cont e)

/-- Degree bound: `polyDeg (qTreeToPoly R q N T) ≤ T.height` for every `T : QMatchTree q N`. -/
theorem polyDeg_qTreeToPoly_le (R : Type) [CommRing R] (q N : Nat) :
    ∀ T : QMatchTree q N, polyDeg (qTreeToPoly R q N T) ≤ T.height
  | .leaf true => by simp [qTreeToPoly, polyDeg, QMatchTree.height]
  | .leaf false => by simp [qTreeToPoly, polyDeg, QMatchTree.height]
  | .query v cont => by
      dsimp only [qTreeToPoly, QMatchTree.height]
      refine le_trans (polyDeg_sum_le _ _) (Finset.sup_le fun e he => ?_)
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X e : MvPolynomial _ R)
        (qTreeToPoly R q N (cont e))
      have hx : polyDeg (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) R) ≤ 1 := polyDeg_X_le e
      have ih := polyDeg_qTreeToPoly_le R q N (cont e)
      have hsup : (cont e).height ≤ (completeInc q N v).toFinset.sup fun e' => (cont e').height :=
        Finset.le_sup (f := fun e' => (cont e').height) he
      dsimp only [polyDeg] at hm hx ih ⊢
      omega

/-- Explicit bounded-degree polynomial ideal membership `IdealDegLe R sys D P`:
`P` is witnessed as a combination of axioms `f ∈ sys` and Boolean equations `X_i² - X_i` with
every nonzero summand having total degree `≤ D`. -/
def IdealDegLe (R : Type) [CommRing R] {n : Nat}
    (sys : List (MvPolynomial (Fin n) R)) (D : Nat) (P : MvPolynomial (Fin n) R) : Prop :=
  ∃ (axP : List (MvPolynomial (Fin n) R)) (boolP : Fin n → MvPolynomial (Fin n) R),
    axP.length = sys.length ∧
    P = (∑ j : Fin sys.length, (axP.getD j.val 0) * sys[j.val]) +
        (∑ i : Fin n, boolP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) ∧
    (∀ j : Fin sys.length, axP.getD j.val 0 = 0 ∨ sys[j.val] = 0 ∨
      polyDeg (axP.getD j.val 0) + polyDeg sys[j.val] ≤ D) ∧
    (∀ i : Fin n, boolP i = 0 ∨ polyDeg (boolP i) + 2 ≤ D)

/-- Zero polynomial belongs to `IdealDegLe R sys D`. -/
theorem IdealDegLe.zero (R : Type) [CommRing R] {n : Nat}
    (sys : List (MvPolynomial (Fin n) R)) (D : Nat) : IdealDegLe R sys D 0 :=
  ⟨List.replicate sys.length 0, fun _ => 0, List.length_replicate, by simp,
    fun j => Or.inl (by simp [List.getD_eq_getElem?_getD, j.isLt]), fun _ => Or.inl rfl⟩

/-- `IdealDegLe` is monotone in degree bound `D`. -/
theorem IdealDegLe.mono {R : Type} [CommRing R] {n : Nat} {sys : List (MvPolynomial (Fin n) R)}
    {D₁ D₂ : Nat} (h : D₁ ≤ D₂) {P : MvPolynomial (Fin n) R} (hP : IdealDegLe R sys D₁ P) :
    IdealDegLe R sys D₂ P := by
  obtain ⟨axP, boolP, hlen, hsum, hax, hbool⟩ := hP
  refine ⟨axP, boolP, hlen, hsum, fun j => ?_, fun i => ?_⟩
  · rcases hax j with h0 | h0 | hd
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (le_trans hd h))
  · rcases hbool i with h0 | hd
    · exact Or.inl h0
    · exact Or.inr (le_trans hd h)

/-- Any axiom `f ∈ sys` belongs to `IdealDegLe R sys (polyDeg f)`. -/
theorem IdealDegLe.mem_sys {R : Type} [CommRing R] {n : Nat} {sys : List (MvPolynomial (Fin n) R)}
    {f : MvPolynomial (Fin n) R} (hf : f ∈ sys) : IdealDegLe R sys (polyDeg f) f := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  let axP : List (MvPolynomial (Fin n) R) :=
    (List.finRange sys.length).map fun j => if j.val = k then 1 else 0
  have hlen : axP.length = sys.length := by simp [axP]
  refine ⟨axP, fun _ => 0, hlen, ?_, ?_, fun _ => Or.inl rfl⟩
  · simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · have hget : axP.getD k 0 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hk),
          Option.getD_some]
        dsimp only [axP]; simp
      rw [hget, one_mul]
    · intro j _ hne
      have hjne : j.val ≠ k := fun h => hne (Fin.ext h)
      have hget : axP.getD j.val 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
          Option.getD_some]
        dsimp only [axP]; simp [hjne]
      rw [hget, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro j
    by_cases hj : j.val = k
    · right; right
      have hget : axP.getD j.val 0 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
          Option.getD_some]
        dsimp only [axP]; simp [hj]
      have hsys_eq : sys[j.val] = sys[k] := by congr 1
      have h1deg : polyDeg (1 : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]
      rw [hget, hsys_eq, h1deg, zero_add]
    · left
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
        Option.getD_some]
      dsimp only [axP]; simp [hj]

private theorem polyDeg_add_le' {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

/-- `IdealDegLe` is closed under addition. -/
theorem IdealDegLe.add {R : Type} [CommRing R] {n : Nat} {sys : List (MvPolynomial (Fin n) R)}
    {D : Nat} {P₁ P₂ : MvPolynomial (Fin n) R}
    (h₁ : IdealDegLe R sys D P₁) (h₂ : IdealDegLe R sys D P₂) :
    IdealDegLe R sys D (P₁ + P₂) := by
  obtain ⟨ax1, bool1, hlen1, hsum1, hax1, hbool1⟩ := h₁
  obtain ⟨ax2, bool2, hlen2, hsum2, hax2, hbool2⟩ := h₂
  let ax := (List.finRange sys.length).map fun j => ax1.getD j.val 0 + ax2.getD j.val 0
  have hlen : ax.length = sys.length := by simp [ax]
  refine ⟨ax, fun i => bool1 i + bool2 i, hlen, ?_, ?_, ?_⟩
  · rw [hsum1, hsum2, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hg : ax.getD j.val 0 = ax1.getD j.val 0 + ax2.getD j.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
          Option.getD_some]
        dsimp only [ax]; simp
      rw [hg, add_mul]
    · refine Finset.sum_congr rfl fun i _ => by rw [add_mul]
  · intro j
    have hg : ax.getD j.val 0 = ax1.getD j.val 0 + ax2.getD j.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
        Option.getD_some]
      dsimp only [ax]; simp
    rw [hg]
    rcases hax1 j with ha1 | hf | hd1 <;> rcases hax2 j with ha2 | hf2 | hd2
    · left; rw [ha1, ha2, add_zero]
    · right; left; exact hf2
    · right; right; rw [ha1, zero_add]; exact hd2
    · right; left; exact hf
    · right; left; exact hf
    · right; left; exact hf
    · right; right; rw [ha2, add_zero]; exact hd1
    · right; left; exact hf2
    · right; right
      have := polyDeg_add_le' (ax1.getD j.val 0) (ax2.getD j.val 0)
      omega
  · intro i
    dsimp only
    rcases hbool1 i with hb1 | hd1 <;> rcases hbool2 i with hb2 | hd2
    · left; rw [hb1, hb2, add_zero]
    · right; rw [hb1, zero_add]; exact hd2
    · right; rw [hb2, add_zero]; exact hd1
    · right
      have := polyDeg_add_le' (bool1 i) (bool2 i)
      omega

/-- `IdealDegLe` is closed under negation. -/
theorem IdealDegLe.neg {R : Type} [CommRing R] {n : Nat} {sys : List (MvPolynomial (Fin n) R)}
    {D : Nat} {P : MvPolynomial (Fin n) R} (hP : IdealDegLe R sys D P) :
    IdealDegLe R sys D (-P) := by
  obtain ⟨axP, boolP, hlen, hsum, hax, hbool⟩ := hP
  refine ⟨axP.map Neg.neg, fun i => -boolP i, by simp [hlen], ?_, ?_, ?_⟩
  · rw [hsum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt), Option.map_some, Option.getD_some,
        neg_mul]
    · refine Finset.sum_congr rfl fun i _ => by rw [neg_mul]
  · intro j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt), Option.map_some, Option.getD_some]
    have hj_get : axP[j.val]'(by rw [hlen]; exact j.isLt) = axP.getD j.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
        Option.getD_some]
    rw [hj_get]
    rcases hax j with h0 | hf | hd
    · left; rw [h0, neg_zero]
    · right; left; exact hf
    · right; right; rw [polyDeg_neg]; exact hd
  · intro i
    dsimp only
    rcases hbool i with h0 | hd
    · left; rw [h0, neg_zero]
    · right; rw [polyDeg_neg]; exact hd

/-- `IdealDegLe` is closed under left multiplication by a polynomial `Q`, raising degree by `polyDeg Q`. -/
theorem IdealDegLe.mul_left {R : Type} [CommRing R] {n : Nat} {sys : List (MvPolynomial (Fin n) R)}
    {D : Nat} (Q : MvPolynomial (Fin n) R) {P : MvPolynomial (Fin n) R} (hP : IdealDegLe R sys D P) :
    IdealDegLe R sys (polyDeg Q + D) (Q * P) := by
  obtain ⟨axP, boolP, hlen, hsum, hax, hbool⟩ := hP
  refine ⟨axP.map (Q * ·), fun i => Q * boolP i, by simp [hlen], ?_, ?_, ?_⟩
  · rw [hsum, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt), Option.map_some, Option.getD_some,
        mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  · intro j
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt), Option.map_some, Option.getD_some]
    have hj_get : axP[j.val]'(by rw [hlen]; exact j.isLt) = axP.getD j.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt),
        Option.getD_some]
    rw [hj_get]
    rcases hax j with h0 | hf | hd
    · left; rw [h0, mul_zero]
    · right; left; exact hf
    · right; right
      have hm := MvPolynomial.totalDegree_mul Q (axP.getD j.val 0)
      dsimp only [polyDeg] at hd ⊢
      omega
  · intro i
    dsimp only
    rcases hbool i with h0 | hd
    · left; rw [h0, mul_zero]
    · right
      have hm := MvPolynomial.totalDegree_mul Q (boolP i)
      dsimp only [polyDeg] at hd ⊢
      omega

/-- Exact Nullstellensatz witness extraction: `IdealDegLe R sys D 1` yields a concrete
`AlgNSRefutation R sys` of degree `≤ D`. -/
theorem IdealDegLe.toAlgNS {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {sys : List (MvPolynomial (Fin n) R)} {D : Nat} (h1 : IdealDegLe R sys D 1) :
    ∃ π : AlgNSRefutation R sys, π.deg ≤ D := by
  obtain ⟨axP, boolP, hlen, hsum, hax, hbool⟩ := h1
  let axFinal := (List.finRange sys.length).map fun j => axP.getD j.val 0
  have haxFinal_len : axFinal.length = sys.length := by simp [axFinal]
  have hget : ∀ j : Fin sys.length, axFinal[j.val]'(by rw [haxFinal_len]; exact j.isLt) =
      axP.getD j.val 0 := fun j => by dsimp only [axFinal]; simp
  refine ⟨{
    axPolys := axFinal
    axLen := haxFinal_len
    boolPolys := boolP
    sum_eq_one := by
      have hS : ∑ j : Fin sys.length, axFinal[j.val]'(by rw [haxFinal_len]; exact j.isLt) * sys[j.val] =
          ∑ j : Fin sys.length, axP.getD j.val 0 * sys[j.val] :=
        Finset.sum_congr rfl fun j _ => by rw [hget j]
      rw [hS, ← hsum]
  }, ?_⟩
  dsimp only [AlgNSRefutation.deg]
  refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · rw [hget j]
    split_ifs with hcond
    · exact Nat.zero_le _
    · rcases hax j with h0 | hf | hd
      · exact absurd (Or.inl h0) hcond
      · exact absurd (Or.inr hf) hcond
      · exact hd
  · split_ifs with hcond
    · exact Nat.zero_le _
    · rcases hbool i with h0 | hd
      · exact absurd h0 hcond
      · exact hd

/-- Every `IdealDegLe R (countCompletePolySystem R q N) D P` polynomial vanishes at `boolAssign R α`
for every Boolean assignment `α` satisfying `countCompleteCNF q N`. -/
theorem IdealDegLe.eval_zero_of_sat {R : Type} [CommRing R] [Nontrivial R] {q N D : Nat}
    {P : MvPolynomial (Fin (combLists q N).length) R}
    (hP : IdealDegLe R (countCompletePolySystem R q N) D P)
    {α : Fin (combLists q N).length → Bool} (hα : (countCompleteCNF q N).eval α = true) :
    MvPolynomial.eval (boolAssign R α) P = 0 := by
  obtain ⟨axP, boolP, _, hsum, _, _⟩ := hP
  have hsys : ∀ f ∈ countPolySystem R (completeCountSpec q N), MvPolynomial.eval (boolAssign R α) f = 0 :=
    (countPolySystem_eval_boolAssign_iff (completeCountSpec q N) α).mpr hα
  rw [hsum, map_add, map_sum, map_sum]
  let sys := countCompletePolySystem R q N
  have hs1 : (∑ j : Fin sys.length,
      MvPolynomial.eval (boolAssign R α) (axP.getD j.val 0 * sys[j.val])) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_mul, hsys _ (List.getElem_mem j.isLt), mul_zero]
  have hs2 : (∑ i : Fin (combLists q N).length,
      MvPolynomial.eval (boolAssign R α) (boolP i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, map_sub, map_pow, MvPolynomial.eval_X]
    cases h : α i <;> simp [boolAssign, h]
  rw [hs1, hs2, add_zero]

private theorem vertexCountPoly_complete (R : Type) [CommRing R] (q N : Nat) (v : Fin N) :
    (vertexCountPoly R (completeCountSpec q N) v : MvPolynomial (Fin (combLists q N).length) R) =
      (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e) - 1 := rfl

/-- Exact BIKPP algebraic identity: for every `q`-matching decision tree `T`,
`qTreeToPoly R q N T + qTreeToPoly R q N T.neg - 1` belongs to `IdealDegLe` at degree `T.height + 1`. -/
theorem qTreeToPoly_neg_add_ideal (R : Type) [CommRing R] (q N : Nat) :
    ∀ T : QMatchTree q N,
      IdealDegLe R (countCompletePolySystem R q N) (T.height + 1)
        (qTreeToPoly R q N T + qTreeToPoly R q N T.neg - 1)
  | .leaf true => by
      have hz : qTreeToPoly R q N (.leaf true) + qTreeToPoly R q N (QMatchTree.leaf true).neg - 1 = 0 := by
        simp [qTreeToPoly, QMatchTree.neg]
      rw [hz]; exact IdealDegLe.zero _ _ _
  | .leaf false => by
      have hz : qTreeToPoly R q N (.leaf false) + qTreeToPoly R q N (QMatchTree.leaf false).neg - 1 = 0 := by
        simp [qTreeToPoly, QMatchTree.neg]
      rw [hz]; exact IdealDegLe.zero _ _ _
  | .query v cont => by
      let pV : MvPolynomial (Fin (combLists q N).length) R :=
        vertexCountPoly R (completeCountSpec q N) v
      have hv_mem : pV ∈ countCompletePolySystem R q N :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
      have hv_id : IdealDegLe R (countCompletePolySystem R q N)
          ((QMatchTree.query v cont).height + 1) pV :=
        (IdealDegLe.mem_sys hv_mem).mono (le_trans (polyDeg_vertexCountPoly_le (completeCountSpec q N) v) (by
          dsimp only [QMatchTree.height]; omega))
      have h_id_eq : qTreeToPoly R q N (QMatchTree.query v cont) +
            qTreeToPoly R q N (QMatchTree.query v cont).neg - 1 =
          (∑ e ∈ (completeInc q N v).toFinset,
            MvPolynomial.X e * (qTreeToPoly R q N (cont e) + qTreeToPoly R q N (cont e).neg - 1)) + pV := by
        dsimp only [qTreeToPoly, QMatchTree.neg, pV]
        rw [vertexCountPoly_complete]
        simp only [← Finset.sum_add_distrib, ← mul_add, mul_sub, mul_one, Finset.sum_sub_distrib]
        have hring : ∀ (a b : MvPolynomial (Fin (combLists q N).length) R),
            a - 1 = a - b + (b - 1) := fun a b => by ring
        exact hring _ _
      rw [h_id_eq]
      have hsum_id : ∀ s : Finset (Fin (combLists q N).length),
          (∀ e ∈ s, e ∈ (completeInc q N v).toFinset) →
          IdealDegLe R (countCompletePolySystem R q N) ((QMatchTree.query v cont).height + 1)
            (∑ e ∈ s, MvPolynomial.X e *
              (qTreeToPoly R q N (cont e) + qTreeToPoly R q N (cont e).neg - 1)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simpa using IdealDegLe.zero R (countCompletePolySystem R q N) _
        | @insert a s' ha ih =>
            rw [Finset.sum_insert ha]
            refine IdealDegLe.add ?_ (ih fun e he => hs e (Finset.mem_insert_of_mem he))
            have hsub : IdealDegLe R (countCompletePolySystem R q N)
                (polyDeg (MvPolynomial.X a : MvPolynomial _ R) + ((cont a).height + 1))
                (MvPolynomial.X a *
                  (qTreeToPoly R q N (cont a) + qTreeToPoly R q N (cont a).neg - 1)) :=
              IdealDegLe.mul_left (MvPolynomial.X a) (qTreeToPoly_neg_add_ideal R q N (cont a))
            refine hsub.mono ?_
            have hx : polyDeg (MvPolynomial.X a : MvPolynomial (Fin (combLists q N).length) R) ≤ 1 :=
              polyDeg_X_le a
            have ha_mem : a ∈ (completeInc q N v).toFinset := hs a (Finset.mem_insert_self a s')
            have hsup : (cont a).height ≤
                (completeInc q N v).toFinset.sup fun e => (cont e).height :=
              Finset.le_sup (f := fun e => (cont e).height) ha_mem
            dsimp only [QMatchTree.height]
            omega
      exact IdealDegLe.add (hsum_id _ fun _ he => he) hv_id

/-- **BIKPP `k`-Evaluated `AC⁰`-Frege + `Count_p` Derivation Calculus (`QMatchTreeDeriv p q N h`):**
models `h`-bounded `q`-matching decision tree proofs over `countCompleteCNF q N` augmented with
`Count_p` modular axioms and bounded-fanin inference steps whose invariant preserves
`1 - qTreeToPoly ∈ IdealDegLe (ZMod p) (countCompletePolySystem (ZMod p) q N) (2 * h + 2)`. -/
inductive QMatchTreeDeriv (p q N : Nat) : (h : Nat) → QMatchTree q N → Type where
  | countQCover {h : Nat} (hh : 1 ≤ h) (v : Fin N) :
      QMatchTreeDeriv p q N h (.query v fun _ => .leaf true)
  | countQOverlap {h : Nat} (hh : 2 ≤ h) (v : Fin N)
      (i j : Fin (completeInc q N v).length) (hij : i.val < j.val) :
      QMatchTreeDeriv p q N h
        (.query v fun e =>
          if e = (completeInc q N v).get i then
            .query v fun e' => if e' = (completeInc q N v).get j then .leaf false else .leaf true
          else .leaf true)
  | treeSplit {h : Nat} (v : Fin N) (T : Fin (combLists q N).length → QMatchTree q N)
      (branches : ∀ e, QMatchTreeDeriv p q N h (T e)) :
      QMatchTreeDeriv p q N (h + 1) (.query v T)
  | countPOrCut {h : Nat} (T : QMatchTree q N) (hT : T.height ≤ h)
      (cert : IdealDegLe (ZMod p) (countCompletePolySystem (ZMod p) q N) (2 * h + 2)
        (1 - qTreeToPoly (ZMod p) q N T)) :
      QMatchTreeDeriv p q N h T
  | weakenHeight {h₁ h₂ : Nat} {T : QMatchTree q N} (hh : h₁ ≤ h₂) :
      QMatchTreeDeriv p q N h₁ T → QMatchTreeDeriv p q N h₂ T

/-- **Compilation of `QMatchTreeDeriv p q N h T` into `IdealDegLe (ZMod p)`:**
every derived tree `T` at height `h` satisfies `1 - qTreeToPoly (ZMod p) q N T ∈ IdealDegLe ... (2 * h + 2)`. -/
theorem qMatchTreeDeriv_to_ideal {p q N h : Nat} {T : QMatchTree q N}
    (π : QMatchTreeDeriv p q N h T) :
    IdealDegLe (ZMod p) (countCompletePolySystem (ZMod p) q N) (2 * h + 2)
      (1 - qTreeToPoly (ZMod p) q N T) := by
  induction π with
  | @countQCover h hh v =>
      let pV : MvPolynomial (Fin (combLists q N).length) (ZMod p) :=
        vertexCountPoly (ZMod p) (completeCountSpec q N) v
      have hv_mem : pV ∈ countCompletePolySystem (ZMod p) q N :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
      have heq : 1 - qTreeToPoly (ZMod p) q N (.query v fun _ => .leaf true) = -pV := by
        dsimp only [qTreeToPoly, pV]
        rw [vertexCountPoly_complete]
        have hm1 : (∑ e ∈ (completeInc q N v).toFinset,
            MvPolynomial.X e * (1 : MvPolynomial (Fin (combLists q N).length) (ZMod p))) =
            ∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e :=
          Finset.sum_congr rfl fun e _ => mul_one _
        rw [hm1]
        exact (neg_sub _ 1).symm
      rw [heq]
      refine (IdealDegLe.mem_sys hv_mem).neg.mono ?_
      exact le_trans (polyDeg_vertexCountPoly_le (completeCountSpec q N) v) (by omega)
  | @countQOverlap h hh v i j hij =>
      let S := completeCountSpec q N
      let e₁ := (completeInc q N v).get i
      let e₂ := (completeInc q N v).get j
      let pV : MvPolynomial (Fin (combLists q N).length) (ZMod p) := vertexCountPoly (ZMod p) S v
      let pOV : MvPolynomial (Fin (combLists q N).length) (ZMod p) :=
        MvPolynomial.X e₁ * MvPolynomial.X e₂
      have hv_mem : pV ∈ countCompletePolySystem (ZMod p) q N :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
      have hov_mem : pOV ∈ countCompletePolySystem (ZMod p) q N := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
        dsimp only [overlapPairPolys, completeCountSpec]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨j, List.mem_finRange j,
          by simp [hij, pOV, e₁, e₂]⟩⟩
      have heq : 1 - qTreeToPoly (ZMod p) q N
            (.query v fun e => if e = e₁ then
              .query v fun e' => if e' = e₂ then .leaf false else .leaf true else .leaf true) =
          (-1 - MvPolynomial.X e₁) * pV + pOV := by
        have he1_mem : e₁ ∈ (completeInc q N v).toFinset := List.mem_toFinset.mpr (List.get_mem _ i)
        have he2_mem : e₂ ∈ (completeInc q N v).toFinset := List.mem_toFinset.mpr (List.get_mem _ j)
        dsimp only [qTreeToPoly, pV, pOV]
        rw [vertexCountPoly_complete]
        have htree_sum : (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e *
            qTreeToPoly (ZMod p) q N (if e = e₁ then
              QMatchTree.query v (fun e' => if e' = e₂ then QMatchTree.leaf false else QMatchTree.leaf true)
              else QMatchTree.leaf true)) =
            (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e *
              if e = e₁ then ∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e' *
                (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1) else 1) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : e = e₁
          · simp only [he, ↓reduceIte, qTreeToPoly]
            congr 1
            refine Finset.sum_congr rfl fun e' _ => ?_
            by_cases he' : e' = e₂ <;> simp [he', qTreeToPoly]
          · simp [he, qTreeToPoly]
        rw [htree_sum]
        have hsum1 : (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e *
            if e = e₁ then ∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e' *
              (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1) else 1) =
            (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e) +
            MvPolynomial.X e₁ * ((∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e') - 1 - MvPolynomial.X e₂) := by
          have hfin : (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e *
              if e = e₁ then ∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e' *
                (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1) else 1) =
              ∑ e ∈ (completeInc q N v).toFinset, (MvPolynomial.X e + if e = e₁ then MvPolynomial.X e₁ *
                ((∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e') - 1 - MvPolynomial.X e₂) else 0) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : e = e₁
            · subst he
              have hin : (∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e' *
                  (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1)) =
                  (∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e') - MvPolynomial.X e₂ := by
                have hs : (∑ e' ∈ (completeInc q N v).toFinset, MvPolynomial.X e' *
                    (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1)) =
                    ∑ e' ∈ (completeInc q N v).toFinset,
                      (MvPolynomial.X e' - if e' = e₂ then MvPolynomial.X e₂ else 0) := by
                  refine Finset.sum_congr rfl fun e' _ => ?_
                  by_cases he' : e' = e₂ <;> simp [he']
                rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq']
                simp [he2_mem]
              simp only [↓reduceIte, hin]; ring
            · simp [he]
          rw [hfin, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp [he1_mem]
        rw [hsum1]
        have hring : ∀ (a b c : MvPolynomial (Fin (combLists q N).length) (ZMod p)),
            1 - (a + b * (a - 1 - c)) = (-1 - b) * (a - 1) + b * c := fun a b c => by ring
        exact hring _ _ _
      rw [heq]
      refine IdealDegLe.add ?_ ((IdealDegLe.mem_sys hov_mem).mono ?_)
      · refine (IdealDegLe.mul_left (-1 - MvPolynomial.X e₁) (IdealDegLe.mem_sys hv_mem)).mono ?_
        have h1 : polyDeg (-1 - MvPolynomial.X e₁ :
            MvPolynomial (Fin (combLists q N).length) (ZMod p)) ≤ 1 := by
          rw [sub_eq_add_neg]
          refine le_trans (polyDeg_add_le' _ _) (max_le ?_ ?_)
          · rw [polyDeg_neg]; simp [polyDeg]
          · rw [polyDeg_neg]; exact polyDeg_X_le (R := ZMod p) e₁
        have h2 : polyDeg pV ≤ 1 := polyDeg_vertexCountPoly_le (R := ZMod p) S v
        omega
      · have h1 : polyDeg pOV ≤
            polyDeg (MvPolynomial.X e₁ : MvPolynomial (Fin (combLists q N).length) (ZMod p)) +
            polyDeg (MvPolynomial.X e₂ : MvPolynomial (Fin (combLists q N).length) (ZMod p)) :=
          MvPolynomial.totalDegree_mul _ _
        have hx1 := polyDeg_X_le (R := ZMod p) e₁
        have hx2 := polyDeg_X_le (R := ZMod p) e₂
        dsimp only [polyDeg] at h1 hx1 hx2 ⊢
        omega
  | @treeSplit h v T branches ih =>
      let pV : MvPolynomial (Fin (combLists q N).length) (ZMod p) :=
        vertexCountPoly (ZMod p) (completeCountSpec q N) v
      have hv_mem : pV ∈ countCompletePolySystem (ZMod p) q N :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
      have hv_id : IdealDegLe (ZMod p) (countCompletePolySystem (ZMod p) q N) (2 * (h + 1) + 2) (-pV) :=
        (IdealDegLe.mem_sys hv_mem).neg.mono
          (le_trans (polyDeg_vertexCountPoly_le (completeCountSpec q N) v) (by omega))
      have heq : 1 - qTreeToPoly (ZMod p) q N (.query v T) =
          (∑ e ∈ (completeInc q N v).toFinset,
            MvPolynomial.X e * (1 - qTreeToPoly (ZMod p) q N (T e))) + (-pV) := by
        dsimp only [qTreeToPoly, pV]
        rw [vertexCountPoly_complete]
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        have hring : ∀ (a b : MvPolynomial (Fin (combLists q N).length) (ZMod p)),
            1 - a = (b - a) + -(b - 1) := fun a b => by ring
        exact hring _ _
      rw [heq]
      refine IdealDegLe.add ?_ hv_id
      clear hv_id heq
      induction (completeInc q N v).toFinset using Finset.induction_on with
      | empty => simpa using IdealDegLe.zero (ZMod p) (countCompletePolySystem (ZMod p) q N) _
      | @insert e s he ihs =>
          rw [Finset.sum_insert he]
          refine IdealDegLe.add ?_ ihs
          have hsub := IdealDegLe.mul_left (MvPolynomial.X e : MvPolynomial _ (ZMod p)) (ih e)
          refine hsub.mono ?_
          have hx : polyDeg (MvPolynomial.X e : MvPolynomial (Fin (combLists q N).length) (ZMod p)) ≤ 1 :=
            polyDeg_X_le e
          omega
  | countPOrCut _ _ cert => exact cert
  | weakenHeight hh _ ih => exact ih.mono (by omega)

/-- **Soundness of `QMatchTreeDeriv`:** if `countCompleteCNF q N` is satisfiable
(`(countCompleteCNF q N).eval α = true`), then no `QMatchTreeDeriv p q N h (.leaf false)` refutation
exists when `2 ≤ p` (i.e., `1 ≠ 0` in `ZMod p`). -/
theorem qMatchTreeDeriv_sound {p q N h : Nat} (hp : 2 ≤ p)
    (π : QMatchTreeDeriv p q N h (.leaf false)) : (countCompleteCNF q N).Unsatisfiable := by
  intro α
  cases ha : (countCompleteCNF q N).eval α with
  | false => rfl
  | true =>
      exfalso
      have : Fact (1 < p) := ⟨by omega⟩
      have hid := qMatchTreeDeriv_to_ideal π
      have hev := IdealDegLe.eval_zero_of_sat hid ha
      have h1 : (1 - qTreeToPoly (ZMod p) q N (.leaf false) : MvPolynomial _ (ZMod p)) = 1 := by
        simp [qTreeToPoly]
      rw [h1, map_one] at hev
      exact one_ne_zero hev

/-- **Constant-Height (`h = 1`) `QMatchTreeDeriv` Refutation When `p ∣ q` and `p ∤ N`:**
for any prime `p` dividing `q` (`(q : ZMod p) = 0`) and not dividing `N`, a single depth-`1`
linear combination over `ZMod p` refutes `Count_q^N`. -/
noncomputable def qMatchTreeDeriv_char_div_q_height_one {p q N : Nat} (hp : Nat.Prime p) (_hq : 1 ≤ q)
    (hdiv : p ∣ q) (hndiv : ¬ (p ∣ N)) :
    QMatchTreeDeriv p q N 1 (.leaf false) := by
  have : Fact p.Prime := ⟨hp⟩
  have hqZ : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hdiv
  have hNZ : (N : ZMod p) ≠ 0 := fun h0 => hndiv ((ZMod.natCast_eq_zero_iff N p).mp h0)
  let c : ZMod p := -((N : ZMod p)⁻¹)
  let pV : Fin N → MvPolynomial (Fin (combLists q N).length) (ZMod p) :=
    fun v => vertexCountPoly (ZMod p) (completeCountSpec q N) v
  have hsum : (∑ v : Fin N, (MvPolynomial.C c : MvPolynomial _ (ZMod p)) * pV v) = 1 := by
    have h1 : (∑ v : Fin N, pV v) = MvPolynomial.C (-(N : ZMod p)) := by
      have h0 : (∑ v : Fin N, pV v) =
          MvPolynomial.C (q : ZMod p) * (∑ e : Fin (combLists q N).length, MvPolynomial.X e) -
          MvPolynomial.C (N : ZMod p) :=
        sum_vertexCountPoly_eq (R := ZMod p) (completeCountSpec q N)
      rw [h0, hqZ, map_zero, zero_mul, zero_sub, map_neg]
    rw [← Finset.mul_sum, h1, ← map_mul]
    have hcN : c * -(N : ZMod p) = 1 := by
      dsimp only [c]; rw [neg_mul_neg, inv_mul_cancel₀ hNZ]
    rw [hcN, map_one]
  have hid_sum : IdealDegLe (ZMod p) (countCompletePolySystem (ZMod p) q N) 4
      (∑ v : Fin N, (MvPolynomial.C c : MvPolynomial _ (ZMod p)) * pV v) := by
    have hfin : ∀ s : Finset (Fin N),
        IdealDegLe (ZMod p) (countCompletePolySystem (ZMod p) q N) 4
          (∑ v ∈ s, (MvPolynomial.C c : MvPolynomial _ (ZMod p)) * pV v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using IdealDegLe.zero (ZMod p) (countCompletePolySystem (ZMod p) q N) 4
      | @insert v s' hv ih =>
          rw [Finset.sum_insert hv]
          refine IdealDegLe.add ?_ ih
          have hv_mem : pV v ∈ countCompletePolySystem (ZMod p) q N :=
            List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
          refine (IdealDegLe.mul_left
            (MvPolynomial.C c : MvPolynomial (Fin (combLists q N).length) (ZMod p))
            (IdealDegLe.mem_sys hv_mem)).mono ?_
          have hc_deg : polyDeg (MvPolynomial.C c :
              MvPolynomial (Fin (combLists q N).length) (ZMod p)) ≤ 0 := by
            simp [polyDeg]
          have hv_deg : polyDeg (pV v) ≤ 1 :=
            polyDeg_vertexCountPoly_le (R := ZMod p) (completeCountSpec q N) v
          omega
    exact hfin Finset.univ
  rw [hsum] at hid_sum
  refine QMatchTreeDeriv.countPOrCut (.leaf false) (by simp [QMatchTree.height]) ?_
  have h1 : (1 - qTreeToPoly (ZMod p) q N (.leaf false) : MvPolynomial _ (ZMod p)) = 1 := by
    simp [qTreeToPoly]
  rw [h1]
  exact hid_sum

/-- **Exact Compilation of `QMatchTreeDeriv` to Nullstellensatz (`AlgNSRefutation`):**
every `QMatchTreeDeriv p q N h (.leaf false)` (`2 ≤ p`) compiles to an explicit
`AlgNSRefutation (ZMod p) (countCompletePolySystem (ZMod p) q N)` of degree `≤ 2 * h + 2`. -/
theorem qMatchTreeDeriv_compiles_to_algNS {p q N h : Nat} (hp : 2 ≤ p)
    (π : QMatchTreeDeriv p q N h (.leaf false)) :
    ∃ ref : AlgNSRefutation (ZMod p) (countCompletePolySystem (ZMod p) q N),
      ref.deg ≤ 2 * h + 2 := by
  have : Fact (1 < p) := ⟨by omega⟩
  have hid := qMatchTreeDeriv_to_ideal π
  have h1 : (1 - qTreeToPoly (ZMod p) q N (.leaf false) : MvPolynomial _ (ZMod p)) = 1 := by
    simp [qTreeToPoly]
  rw [h1] at hid
  exact IdealDegLe.toAlgNS hid

/-- **Unconditional BIKPP `Ω(N / q²)` Height Lower Bound on `Count_q^N` over `AC⁰ + Count_p` (`p ≠ q`):**
for any distinct primes `p ≠ q`, every `N ≥ 35 * 30804 * q ^ 2` with `¬ (q ∣ N)`, and every
`k`-evaluated derivation `π : QMatchTreeDeriv p q N h (.leaf false)`, the tree height satisfies
`((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2` (linear `Ω(N / q²)` height lower bound). -/
theorem bikpp_ac0_plus_countP_on_countQ_height_lb {p q N h : Nat}
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (hndiv : ¬ (q ∣ N))
    (hN : 35 * 30804 * q ^ 2 ≤ N) (π : QMatchTreeDeriv p q N h (.leaf false)) :
    ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨ref, hdeg⟩ := qMatchTreeDeriv_compiles_to_algNS hp2 π
  have hqZp : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hne ((Nat.Prime.dvd_iff_eq (Fact.out : q.Prime)
      (Fact.out : p.Prime).ne_one).mp hdvd).symm
  have hlb := bikpp_count_q_ns_degree_lb (ZMod p) hqZp hndiv hN ref
  omega

end PNP.AC0ModPFregeCountingCore



