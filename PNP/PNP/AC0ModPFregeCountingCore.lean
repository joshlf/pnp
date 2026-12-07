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
  cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, substAC02, countToPhpSubst] <;>
    cases countToPhpVarMap m n hm l.var <;> rfl

private theorem substAC02_litToAC02_size {m n : Nat} (hm : 2 ≤ m)
    (l : Lit (combLists m (m * n + 1)).length) :
    (substAC02 (countToPhpSubst m n hm) (litToAC02 l)).size ≤ 2 := by
  dsimp only [litToAC02]
  cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, substAC02, countToPhpSubst] <;>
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
    c.length ≤ (combLists m N).length := by
  dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
    completeCountSpec] at hc
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  dsimp only [modPExactlyOneClauses] at hcv
  rcases List.mem_cons.mp hcv with rfl | hpairs
  · rw [List.length_map]; dsimp only [completeInc]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hpairs
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hj; subst hj
      have hlen : (completeInc m N v).length ≤ (combLists m N).length := by
        dsimp only [completeInc]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
      simp only [List.length_cons, List.length_nil]; omega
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

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) (j : Nat) (hj : j < l.length) :
    l.getD j d = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem deriveCount_base_facts (m n : Nat) (hm : 2 ≤ m)
    (c : Clause (combLists m (m * n + 1)).length) (hc : c ∈ countCompleteCNF m (m * n + 1)) :
    let fs := c.map fun l => substAC02 (countToPhpSubst m n hm) (litToAC02 l)
    let G := AC02Formula.orList fs
    let maxSz := 10 * ((combLists m (m * n + 1)).length + n + 4)
    fs.all AC02Formula.hasNoXor = true ∧ AC02Formula.depth.maxDepth fs = 0 ∧
      G.size + 2 * (n + 1) + 4 ≤ maxSz ∧ G.hasNoXor = true ∧ G.depth ≤ 1 ∧
      (⟨[], [G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 ∧
      (⟨[], [G]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz ∧
      (⟨[], [.neg (.const false)]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 ∧
      (⟨[], [.neg (.const false)]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz ∧
      (AC0FregeStep.constFalseL : AC0FregeStep ((n + 1) * n)).sequent.size ≤ maxSz := by
  intro fs G maxSz
  have hfs_nx : fs.all AC02Formula.hasNoXor = true := by
    rw [List.all_eq_true]; intro f hf; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    dsimp only [litToAC02]
    cases l.sign <;> simp only [Bool.false_eq_true, ↓reduceIte, substAC02, countToPhpSubst] <;>
      cases countToPhpVarMap m n hm l.var <;> rfl
  have hfs_d0 : AC02Formula.depth.maxDepth fs = 0 :=
    maxDepth_le_zero_of_forall fs fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact substAC02_litToAC02_depth hm l
  have hfs_len : fs.length ≤ (combLists m (m * n + 1)).length + 2 := by
    dsimp only [fs]; rw [List.length_map]; exact le_trans (countCompleteCNF_clause_len_le m (m * n + 1) hc) (by omega)
  have hfs_sz : AC02Formula.size.sumSize fs ≤ 2 * ((combLists m (m * n + 1)).length + 2) := by
    refine le_trans (sumSize_le_mul_of_forall 2 fs fun f hf => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf; exact substAC02_litToAC02_size hm l) ?_
    have := Nat.mul_le_mul_left 2 hfs_len; omega
  have hG_sz : G.size + 2 * (n + 1) + 4 ≤ maxSz := by dsimp only [G, AC02Formula.size, maxSz]; omega
  have hG_nx : G.hasNoXor = true := by
    dsimp only [G, AC02Formula.hasNoXor]
    have hall : AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor := by
      clear * -; induction fs with
      | nil => rfl
      | cons _ _ ih => simp [AC02Formula.hasNoXor.allNoXor, ih]
    rw [hall, hfs_nx]
  have hG_d1 : G.depth ≤ 1 := by dsimp only [G, AC02Formula.depth]; rw [hfs_d0]
  have hG_d : (⟨[], [G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 := by
    dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth]; rw [Nat.max_zero]; exact le_trans hG_d1 (by omega)
  refine ⟨hfs_nx, hfs_d0, hG_sz, hG_nx, hG_d1, hG_d, ?_, ?_, ?_, ?_⟩
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega
  · dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; decide
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]; omega
  · dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]; omega

private theorem deriveCount_none_facts {m n k : Nat} (hm : 2 ≤ m)
    (c : Clause (combLists m (m * n + 1)).length) (l : Lit (combLists m (m * n + 1)).length)
    (hfind1 : c.find? (fun l => !l.sign && (countToPhpVarMap m n hm l.var).isNone) = some l)
    (hk : k < c.length) (hck : c[k] = l) :
    let fs := c.map fun l => substAC02 (countToPhpSubst m n hm) (litToAC02 l)
    k < fs.length ∧ fs.getD k (.const false) = .neg (.const false) := by
  intro fs
  have hpred : (!l.sign) = true ∧ (countToPhpVarMap m n hm l.var).isNone = true := by
    simpa [Bool.and_eq_true] using List.find?_some hfind1
  have hsign : l.sign = false := Bool.eq_false_iff.mpr fun ht => by
    have := hpred.1; rw [ht] at this; cases this
  have hnone : countToPhpVarMap m n hm l.var = none := Option.isNone_iff_eq_none.mp hpred.2
  have hk_fs : k < fs.length := by dsimp only [fs]; rw [List.length_map]; exact hk
  refine ⟨hk_fs, ?_⟩
  rw [list_getD_eq_getElem _ _ _ hk_fs]; dsimp only [fs]; rw [List.getElem_map, hck]
  exact substAC02_litToAC02_none hm l hsign hnone

private theorem deriveCount_wrap {n U maxSz idx : Nat}
    (b : AC0FregeBuilder (fOntoPhpCNF n) 2 maxSz) (G : AC02Formula ((n + 1) * n))
    (hmax : maxSz = 10 * (U + n + 4)) (hpos : 0 < b.steps.length) (hlen : b.steps.length ≤ 2 * n + 6)
    (hidx : idx = b.steps.length - 1) (hget : ac0FregeGet (ac0FregeRun [] b.steps) idx = some ⟨[], [G]⟩) :
    ∃ (hne : b.steps ≠ [])
      (hlast : ac0FregeGet (ac0FregeRun [] b.steps) (b.steps.length - 1) = some ⟨[], [G]⟩),
      (b.toDerivation hne hlast).symbolSize ≤ 20 * (n + 4) * (U + n + 4) := by
  have hne : b.steps ≠ [] := List.ne_nil_of_length_pos hpos
  have hlast : ac0FregeGet (ac0FregeRun [] b.steps) (b.steps.length - 1) = some ⟨[], [G]⟩ := hidx ▸ hget
  refine ⟨hne, hlast, le_trans (b.toDerivation_symbolSize_le hne hlast) ?_⟩
  have hmul : b.steps.length * maxSz + 1 ≤ (2 * n + 7) * maxSz := by
    have h1 : 1 ≤ maxSz := by omega
    have hle_m := Nat.mul_le_mul_right maxSz hlen
    have hdist : (2 * n + 6) * maxSz + maxSz = (2 * n + 7) * maxSz := by ring
    omega
  refine le_trans hmul ?_
  rw [hmax]
  calc (2 * n + 7) * (10 * (U + n + 4)) = (20 * n + 70) * (U + n + 4) := by ring
    _ ≤ 20 * (n + 4) * (U + n + 4) := Nat.mul_le_mul_right _ (by omega)

private theorem deriveCount_cov_none_false {m n : Nat} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (c : Clause (combLists m (m * n + 1)).length) (hc : c ∈ countCompleteCNF m (m * n + 1))
    (hfind1 : c.find? (fun l => !l.sign && (countToPhpVarMap m n hm l.var).isNone) = none)
    (hfind2 : (fOntoPhpCNF n).find? (fun c' =>
      c'.all fun l' => c.any fun l =>
        decide (countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign)) = none) : False := by
  have hno1 : ¬ ∃ l ∈ c, l.sign = false ∧ countToPhpVarMap m n hm l.var = none := by
    rintro ⟨l, hl, hs, hn_eq⟩; exact List.find?_eq_none.mp hfind1 l hl (by simp [hs, hn_eq])
  obtain ⟨c', hc', hcov, _⟩ := (countCompleteCNF_restrict_to_fOntoPhp m n hm hn hc).resolve_left hno1
  apply List.find?_eq_none.mp hfind2 c' hc'
  rw [List.all_eq_true]; intro l' hl'; rw [List.any_eq_true]
  obtain ⟨l, hl, hmap, hsg⟩ := hcov l' hl'
  exact ⟨l, hl, decide_eq_true ⟨hmap, hsg⟩⟩

private theorem deriveCount_cov_facts {m n : Nat} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (c : Clause (combLists m (m * n + 1)).length) (c' : Clause ((n + 1) * n))
    (hfind2 : (fOntoPhpCNF n).find? (fun c' =>
      c'.all fun l' => c.any fun l =>
        decide (countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign)) = some c') :
    let fs' := c'.map litToAC02
    let maxSz := 10 * ((combLists m (m * n + 1)).length + n + 4)
    (∀ l' ∈ c', ∃ l ∈ c, countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign) ∧
      fs'.all AC02Formula.hasNoXor = true ∧ (∀ f ∈ fs', f.depth ≤ 0) ∧
      AC02Formula.depth.maxDepth fs' = 0 ∧ AC02Formula.size.sumSize fs' ≤ 2 * (n + 1) ∧
      (AC0FregeStep.hyp c').isValid (fOntoPhpCNF n)
        (ac0FregeRun [] ([] : List (AC0FregeStep ((n + 1) * n)))) = true ∧
      (AC0FregeStep.hyp c' : AC0FregeStep ((n + 1) * n)).sequent.depth ≤ 2 ∧
      (AC0FregeStep.hyp c' : AC0FregeStep ((n + 1) * n)).sequent.size ≤ maxSz ∧
      (AC02Formula.orList fs').hasNoXor = true ∧ fs'.length ≤ n + 1 := by
  intro fs' maxSz
  have hc' : c' ∈ fOntoPhpCNF n := List.mem_of_find?_eq_some hfind2
  have hcov : ∀ l' ∈ c', ∃ l ∈ c, countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign := by
    intro l' hl'
    have hfp := List.find?_some hfind2
    obtain ⟨l, hl, hp⟩ := List.any_eq_true.mp ((List.all_eq_true.mp hfp) l' hl')
    exact ⟨l, hl, of_decide_eq_true hp⟩
  have hfs'_nx : fs'.all AC02Formula.hasNoXor = true := by
    rw [List.all_eq_true]; intro f hf; obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf; exact litToAC02_hasNoXor l'
  have hfs'_d : ∀ f ∈ fs', f.depth ≤ 0 := fun f hf => by
    obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf; exact le_of_eq (litToAC02_depth l')
  have hfs'_d0 : AC02Formula.depth.maxDepth fs' = 0 := maxDepth_le_zero_of_forall fs' hfs'_d
  have hfs'_len : fs'.length ≤ n + 1 := by
    dsimp only [fs']; rw [List.length_map]; exact fOntoPhpCNF_clause_len_le n hn hc'
  have hfs'_sz : AC02Formula.size.sumSize fs' ≤ 2 * (n + 1) := by
    refine le_trans (sumSize_le_mul_of_forall 2 fs' fun f hf => by
      obtain ⟨l', _, rfl⟩ := List.mem_map.mp hf; exact litToAC02_size l') ?_
    have := Nat.mul_le_mul_left 2 hfs'_len; omega
  have hor_nx : (AC02Formula.orList fs').hasNoXor = true := by
    dsimp only [AC02Formula.hasNoXor]
    have hall : ∀ l : List (AC02Formula ((n + 1) * n)),
        l.all AC02Formula.hasNoXor = true → AC02Formula.hasNoXor.allNoXor l = true := by
      intro l hl; induction l with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hl
          dsimp only [AC02Formula.hasNoXor.allNoXor]; rw [hl.1, ih hl.2]; rfl
    exact hall fs' hfs'_nx
  refine ⟨hcov, hfs'_nx, hfs'_d, hfs'_d0, hfs'_sz, decide_eq_true hc', ?_, ?_, hor_nx, hfs'_len⟩
  · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
    rw [clauseToAC02_depth]; decide
  · dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    change 0 + ((1 + AC02Formula.size.sumSize fs') + 0) + 1 ≤ maxSz
    dsimp only [maxSz]; omega

private theorem deriveCount_loop_step_facts {m n k idx_c : Nat} (hm : 2 ≤ m)
    (c : Clause (combLists m (m * n + 1)).length) (c' : Clause ((n + 1) * n))
    (hk : k < (c'.map litToAC02).length) (hidx_c : idx_c < c.length)
    (hfs_d0 : AC02Formula.depth.maxDepth
      (c.map fun l => substAC02 (countToPhpSubst m n hm) (litToAC02 l)) = 0)
    (hG_sz : (AC02Formula.orList
      (c.map fun l => substAC02 (countToPhpSubst m n hm) (litToAC02 l))).size + 2 * (n + 1) + 4 ≤
      10 * ((combLists m (m * n + 1)).length + n + 4))
    (hfs'_nx : (c'.map litToAC02).all AC02Formula.hasNoXor = true)
    (hfs'_d : ∀ f ∈ c'.map litToAC02, f.depth ≤ 0)
    (hmap_l : countToPhpVarMap m n hm (c[idx_c]'hidx_c).var =
      some (c'[k]'(by simpa [List.length_map] using hk)).var)
    (hsign_l : (c[idx_c]'hidx_c).sign = (c'[k]'(by simpa [List.length_map] using hk)).sign) :
    let fs := c.map fun l => substAC02 (countToPhpSubst m n hm) (litToAC02 l)
    let fs' := c'.map litToAC02
    let phi := fs'[k]'hk
    let G := AC02Formula.orList fs
    let maxSz := 10 * ((combLists m (m * n + 1)).length + n + 4)
    idx_c < fs.length ∧ fs.getD idx_c (.const false) = phi ∧ phi.hasNoXor = true ∧
      (AC0FregeStep.ax phi : AC0FregeStep ((n + 1) * n)).sequent.depth ≤ 2 ∧
      (AC0FregeStep.ax phi : AC0FregeStep ((n + 1) * n)).sequent.size ≤ maxSz ∧
      (⟨[phi], [G] ++ []⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 ∧
      (⟨[phi], [G] ++ []⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz := by
  intro fs fs' phi G maxSz
  have hidx_fs : idx_c < fs.length := by dsimp only [fs]; rw [List.length_map]; exact hidx_c
  have hsub : fs.getD idx_c (.const false) = phi := by
    rw [list_getD_eq_getElem _ _ _ hidx_fs]; dsimp only [phi, fs, fs']; rw [List.getElem_map, List.getElem_map]
    exact substAC02_litToAC02_some hm (c[idx_c]'hidx_c) _ hmap_l hsign_l
  have hphi_nx : phi.hasNoXor = true := List.all_eq_true.mp hfs'_nx phi (List.getElem_mem hk)
  have hphi_d : phi.depth ≤ 0 := hfs'_d phi (List.getElem_mem hk)
  have hphi_sz : phi.size ≤ 2 := by dsimp only [phi, fs']; rw [List.getElem_map]; exact litToAC02_size _
  refine ⟨hidx_fs, hsub, hphi_nx, ?_, ?_, ?_, ?_⟩
  · dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]; omega
  · dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz]; omega
  · simp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth, List.singleton_append, G, fs, hfs_d0]
    omega
  · simp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, List.singleton_append, G, fs, maxSz] at *
    omega

private theorem deriveCount_loop_post {n k maxSz : Nat}
    {rhyp_b b_prev b_or : AC0FregeBuilder (fOntoPhpCNF n) 2 maxSz}
    {idxs : List Nat} {idx_new : Nat} {fs' : List (AC02Formula ((n + 1) * n))}
    {G : AC02Formula ((n + 1) * n)} (hk : k + 1 ≤ fs'.length)
    (hm1 : ∀ i S, ac0FregeGet (ac0FregeRun [] b_prev.steps) i = some S →
      ac0FregeGet (ac0FregeRun [] b_or.steps) i = some S)
    (hget_new : ac0FregeGet (ac0FregeRun [] b_or.steps) idx_new = some ⟨[fs'[k]'hk], [G]⟩)
    (hlen2 : b_or.steps.length = b_prev.steps.length + 2)
    (hprev1 : ∀ i S, ac0FregeGet (ac0FregeRun [] rhyp_b.steps) i = some S →
      ac0FregeGet (ac0FregeRun [] b_prev.steps) i = some S)
    (hprev2 : idxs.length = k)
    (hprev3 : ∀ j (hj : j < k), ac0FregeGet (ac0FregeRun [] b_prev.steps) (idxs.getD j 0) =
      some ⟨[fs'[j]'(Nat.lt_of_lt_of_le hj (Nat.le_of_succ_le hk))], [G]⟩)
    (hprev4 : b_prev.steps.length ≤ rhyp_b.steps.length + 2 * k) :
    (∀ i S, ac0FregeGet (ac0FregeRun [] rhyp_b.steps) i = some S →
      ac0FregeGet (ac0FregeRun [] b_or.steps) i = some S) ∧
    (idxs ++ [idx_new]).length = k + 1 ∧
    (∀ j (hj : j < k + 1), ac0FregeGet (ac0FregeRun [] b_or.steps) ((idxs ++ [idx_new]).getD j 0) =
      some ⟨[fs'[j]'(Nat.lt_of_lt_of_le hj hk)], [G]⟩) ∧
    b_or.steps.length ≤ rhyp_b.steps.length + 2 * (k + 1) := by
  refine ⟨fun i S hi => hm1 _ _ (hprev1 _ _ hi), by rw [List.length_append, List.length_singleton, hprev2],
    ?_, by omega⟩
  intro j hj
  by_cases hjk : j < k
  · have hg : (idxs ++ [idx_new]).getD j 0 = idxs.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hprev2]; exact hjk)]
    rw [hg]; exact hm1 _ _ (hprev3 j hjk)
  · have hjeq : j = k := by omega
    subst j
    have hg : (idxs ++ [idx_new]).getD k 0 = idx_new := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hprev2]),
        hprev2, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hg]; exact hget_new

private theorem deriveCount_orL_facts {n maxSz : Nat}
    {rhyp_b bAll : AC0FregeBuilder (fOntoPhpCNF n) 2 maxSz}
    {idxs : List Nat} {fs' : List (AC02Formula ((n + 1) * n))} {G : AC02Formula ((n + 1) * n)}
    (hG_nx : G.hasNoXor = true) (hG_d1 : G.depth ≤ 1) (hfs'_d0 : AC02Formula.depth.maxDepth fs' = 0)
    (hG_sz : G.size + 2 * (n + 1) + 4 ≤ maxSz) (hfs'_sz : AC02Formula.size.sumSize fs' ≤ 2 * (n + 1))
    (hor_nx : (AC02Formula.orList fs').hasNoXor = true)
    (hmAll : ∀ i S, ac0FregeGet (ac0FregeRun [] rhyp_b.steps) i = some S →
      ac0FregeGet (ac0FregeRun [] bAll.steps) i = some S)
    (hlen : idxs.length = fs'.length)
    (hlines : ∀ j (hj : j < fs'.length),
      ac0FregeGet (ac0FregeRun [] bAll.steps) (idxs.getD j 0) = some ⟨[fs'[j]'hj], [G]⟩)
    (rhyp_idx : Nat) (hget_rhyp : ac0FregeGet (ac0FregeRun [] rhyp_b.steps) rhyp_idx = some ⟨[], [.orList fs']⟩) :
    ([G] : List (AC02Formula ((n + 1) * n))).all AC02Formula.hasNoXor = true ∧
      (∀ p ∈ idxs.zip fs', ac0FregeGet (ac0FregeRun [] bAll.steps) p.1 = some ⟨[p.2], [] ++ [G]⟩) ∧
      (⟨[.orList fs'], [G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 ∧
      (⟨[.orList fs'], [G]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz ∧
      ac0FregeGet (ac0FregeRun [] bAll.steps) rhyp_idx = some ⟨[], [.orList fs']⟩ ∧
      ([.orList fs', G] : List (AC02Formula ((n + 1) * n))).all AC02Formula.hasNoXor = true ∧
      (⟨[], [.orList fs', G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 ∧
      (⟨[], [.orList fs', G]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz ∧
      (⟨[] ++ [], [G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 := by
  have hlines' : ∀ p ∈ idxs.zip fs', ac0FregeGet (ac0FregeRun [] bAll.steps) p.1 = some ⟨[p.2], [] ++ [G]⟩ := by
    intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zip, hlen, min_self] at hj; simp only [List.getElem_zip]
    rw [← list_getD_eq_getElem idxs 0 j (by rw [hlen]; exact hj)]; exact hlines j hj
  have hd1 : (⟨[.orList fs'], [G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 := by
    dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; rw [hfs'_d0]; omega
  have hsz1 : (⟨[.orList fs'], [G]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega
  have hd2 : (⟨[], [.orList fs', G]⟩ : AC0Sequent ((n + 1) * n)).depth ≤ 2 := by
    dsimp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth]; rw [hfs'_d0]; omega
  have hsz2 : (⟨[], [.orList fs', G]⟩ : AC0Sequent ((n + 1) * n)).size ≤ maxSz := by
    dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega
  refine ⟨by simp [hG_nx], hlines', hd1, hsz1, hmAll _ _ hget_rhyp, by simp [hor_nx, hG_nx], hd2, hsz2, ?_⟩
  simp only [AC0Sequent.depth, AC02Formula.depth.maxDepth, List.nil_append]; omega

private noncomputable def deriveCountClauseUnderPhpSubst (m n : Nat) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (c : Clause (combLists m (m * n + 1)).length) (hc : c ∈ countCompleteCNF m (m * n + 1)) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (countToPhpSubst m n hm) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) } :=
  let σ := countToPhpSubst m n hm
  let fs := c.map fun l => substAC02 σ (litToAC02 l)
  let G := AC02Formula.orList fs
  let maxSz := 10 * ((combLists m (m * n + 1)).length + n + 4)
  let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
  let bf := deriveCount_base_facts m n hm c hc
  let hG_eq : substAC02 σ (clauseToAC02 c) = G := substAC02_clauseToAC02_eq σ c
  let p1 : Lit (combLists m (m * n + 1)).length → Bool :=
    fun l => !l.sign && (countToPhpVarMap m n hm l.var).isNone
  let wrapG (res : { πc : AC0FregeDerivation (fOntoPhpCNF n) 2 ⟨[], [G]⟩ //
      πc.symbolSize ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) }) :
      { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
          ⟨[], [substAC02 σ (clauseToAC02 c)]⟩ //
        πc.symbolSize ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) } :=
    Eq.mp (congrArg (fun φ => { πc : AC0FregeDerivation (fOntoPhpCNF n) 2 ⟨[], [φ]⟩ //
      πc.symbolSize ≤ 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4) }) hG_eq.symm) res
  match hfind1 : c.find? p1 with
  | some l =>
      let hex_k := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hfind1)
      let k : Nat := Classical.choose hex_k
      let ks := Classical.choose_spec hex_k
      let nf := deriveCount_none_facts hm c l hfind1 ks.1 ks.2
      let r1 := pushSt b0 .constFalseL rfl (Nat.zero_le 2) bf.2.2.2.2.2.2.2.2.2
      let r2 := pushNegR r1.builder r1.idx (.const false) [] [] r1.get_eq
        bf.2.2.2.2.2.2.2.1 bf.2.2.2.2.2.2.2.2.1
      let r3 := pushOrR r2.builder r2.idx k fs [] [] nf.1 bf.1 (nf.2.symm ▸ r2.get_eq)
        bf.2.2.2.2.2.1 bf.2.2.2.2.2.2.1
      let w := deriveCount_wrap r3.builder G rfl (by rw [r3.len_eq, r2.len_eq, r1.len_eq]; exact Nat.zero_lt_succ _)
        (by rw [r3.len_eq, r2.len_eq, r1.len_eq]; change 3 ≤ 2 * n + 6; omega)
        (by rw [r3.idx_eq, r3.len_eq]) r3.get_eq
      wrapG ⟨r3.builder.toDerivation w.choose w.choose_spec.choose, w.choose_spec.choose_spec⟩
  | none =>
      let p2 : Clause ((n + 1) * n) → Bool := fun c' =>
        c'.all fun l' => c.any fun l =>
          decide (countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign)
      match hfind2 : (fOntoPhpCNF n).find? p2 with
      | none => False.elim (deriveCount_cov_none_false hm hn c hc hfind1 hfind2)
      | some c' =>
          let fs' := c'.map litToAC02
          let cf := deriveCount_cov_facts hm hn c c' hfind2
          let rhyp := pushSt b0 (.hyp c') cf.2.2.2.2.2.1 cf.2.2.2.2.2.2.1 cf.2.2.2.2.2.2.2.1
          let LoopRes (k : Nat) (hk : k ≤ fs'.length) :=
            { q : AC0FregeBuilder (fOntoPhpCNF n) 2 maxSz × List Nat //
              (∀ i S, ac0FregeGet (ac0FregeRun [] rhyp.builder.steps) i = some S →
                ac0FregeGet (ac0FregeRun [] q.1.steps) i = some S) ∧
              q.2.length = k ∧
              (∀ j : Nat, (hj : j < k) →
                ac0FregeGet (ac0FregeRun [] q.1.steps) (q.2.getD j 0) =
                  some ⟨[fs'[j]'(Nat.lt_of_lt_of_le hj hk)], [G]⟩) ∧
              q.1.steps.length ≤ rhyp.builder.steps.length + 2 * k }
          let hloop : ∀ k (hk : k ≤ fs'.length), LoopRes k hk :=
            Nat.rec (motive := fun k => ∀ (hk : k ≤ fs'.length), LoopRes k hk)
              (fun _ => ⟨(rhyp.builder, []), fun _ _ h => h, rfl,
                fun _ hj => absurd hj (Nat.not_lt_zero _), Nat.le_add_right _ _⟩)
              (fun k ih hk =>
                let rprev := ih (Nat.le_of_succ_le hk)
                let l' := c'[k]'(by simpa [fs', List.length_map] using hk)
                let hex_l := cf.1 l' (List.getElem_mem _)
                let l := Classical.choose hex_l
                let hsl := Classical.choose_spec hex_l
                let hex_idx := List.mem_iff_getElem.mp hsl.1
                let idx_c : Nat := Classical.choose hex_idx
                let hsidx := Classical.choose_spec hex_idx
                let sf := deriveCount_loop_step_facts hm c c' hk hsidx.1 bf.2.1 bf.2.2.1
                  cf.2.1 cf.2.2.1 (hsidx.2.symm ▸ hsl.2.1) (hsidx.2.symm ▸ hsl.2.2)
                let phi := fs'[k]'hk
                let r_ax := pushSt rprev.1.1 (.ax phi) sf.2.2.1 sf.2.2.2.1 sf.2.2.2.2.1
                let r_or := pushOrR r_ax.builder r_ax.idx idx_c fs [phi] [] sf.1 bf.1
                  (sf.2.1.symm ▸ r_ax.get_eq) sf.2.2.2.2.2.1 sf.2.2.2.2.2.2
                let pf := deriveCount_loop_post hk
                  (fun i S h => r_or.mono _ _ (r_ax.mono _ _ h)) r_or.get_eq
                  (by rw [r_or.len_eq, r_ax.len_eq]) rprev.2.1 rprev.2.2.1 rprev.2.2.2.1 rprev.2.2.2.2
                ⟨(r_or.builder, rprev.1.2 ++ [r_or.idx]), pf⟩)
          let rAll := hloop fs'.length (Nat.le_refl _)
          let of := deriveCount_orL_facts bf.2.2.2.1 bf.2.2.2.2.1 cf.2.2.2.1 bf.2.2.1 cf.2.2.2.2.1
            cf.2.2.2.2.2.2.2.2.1 rAll.2.1 rAll.2.2.1 rAll.2.2.2.1 rhyp.idx rhyp.get_eq
          let rOrL := pushOrL rAll.1.1 rAll.1.2 fs' [] [G] rAll.2.2.1 rfl of.1 of.2.1
            of.2.2.1 of.2.2.2.1
          let rHypW := pushStruct rOrL.builder rhyp.idx [] [.orList fs'] [] [.orList fs', G]
            (rOrL.mono _ _ of.2.2.2.2.1) (fun _ h => by cases h)
            (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self) rfl
            of.2.2.2.2.2.1 of.2.2.2.2.2.2.1 of.2.2.2.2.2.2.2.1
          let rCut := pushCut rHypW.builder rHypW.idx rOrL.idx (.orList fs') [] [G]
            rHypW.get_eq (rHypW.mono _ _ rOrL.get_eq) of.2.2.2.2.2.2.2.2 bf.2.2.2.2.2.2.1
          let cw := deriveCount_wrap rCut.builder G rfl (by rw [rCut.len_eq]; exact Nat.zero_lt_succ _)
            (by have h1 : rhyp.builder.steps.length = 1 := by rw [rhyp.len_eq]; rfl
                have h2 := rAll.2.2.2.2; have h3 := cf.2.2.2.2.2.2.2.2.2
                dsimp only [fs'] at h2; rw [rCut.len_eq, rHypW.len_eq, rOrL.len_eq]; omega)
            (by rw [rCut.idx_eq, rCut.len_eq]) rCut.get_eq
          wrapG ⟨rCut.builder.toDerivation cw.choose cw.choose_spec.choose, cw.choose_spec.choose_spec⟩



/-- **Pullback of `AC⁰`-Frege Refutations from `Count_m^{m·n+1}` to `fOntoPhpCNF n`:**
every depth-`d` `AC⁰`-Frege refutation of `countCompleteCNF m (m * n + 1)` (`m ≥ 2`, `n ≥ 1`)
pulls back via `ac0Frege_cnf_pullback` to a depth-`max d 2` refutation of `fOntoPhpCNF n`
of symbol size multiplied by at most `20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)`. -/
noncomputable def countCompleteCNF_ac0Frege_pullback_fOntoPhp {m n d : Nat} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (π : AC0FregeRefutation (countCompleteCNF m (m * n + 1)) d) :
    { π' : AC0FregeRefutation (fOntoPhpCNF n) (max d 2) //
      π'.symbolSize ≤ π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) } := by
  let B := 20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)
  have hB1 : 1 ≤ B := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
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

private theorem sq_le_two_pow_local (r : Nat) (hr : 10 ≤ r) : 8 * r ^ 2 ≤ 2 ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => decide
  | succ k ih =>
      have h1 : 8 * (k + 1 + 10) ^ 2 ≤ 2 * (8 * (k + 10) ^ 2) := by
        have hsq : (k + 1 + 10) ^ 2 ≤ 2 * (k + 10) ^ 2 := by
          have : 0 ≤ k * k + 18 * k + 79 := Nat.zero_le _
          have hl : (k + 1 + 10) ^ 2 = k * k + 22 * k + 121 := by ring
          have hr' : 2 * (k + 10) ^ 2 = 2 * (k * k + 20 * k + 100) := by ring
          omega
        omega
      have h2 : 2 ^ (k + 1 + 10) = 2 * 2 ^ (k + 10) := by
        rw [show k + 1 + 10 = (k + 10) + 1 by omega, Nat.pow_succ']
      omega

private theorem completeInc_len_le (m N : Nat) (v : Fin N) :
    (completeInc m N v).length ≤ (combLists m N).length := by
  dsimp only [completeInc]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])

private theorem countComplete_cnfSize_le (m N : Nat) :
    cnfSize (countCompleteCNF m N) ≤
      (N * (1 + (combLists m N).length * (combLists m N).length)) * ((combLists m N).length + 2) := by
  let L := (combLists m N).length
  have hcl_succ : ∀ c ∈ countCompleteCNF m N, c.length + 1 ≤ L + 2 := fun c hc => by
    have := countCompleteCNF_clause_len_le m N hc; omega
  have hlen_v : ∀ v : Fin N, (modPExactlyOneClauses (completeInc m N v)).length ≤ 1 + L * L := fun v => by
    have hL := completeInc_len_le m N v
    dsimp only [modPExactlyOneClauses]; rw [List.length_cons, List.length_flatMap]
    have hper : ∀ x ∈ (List.finRange (completeInc m N v).length).map (fun i =>
        ((List.finRange (completeInc m N v).length).filterMap fun j =>
          if i.val < j.val then some ([⟨(completeInc m N v).get i, false⟩,
            ⟨(completeInc m N v).get j, false⟩] : Clause L) else none).length),
        x ≤ (completeInc m N v).length := fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact le_trans (List.length_filterMap_le _ _) (le_of_eq List.length_finRange)
    have hs := List.sum_le_length_nsmul _ _ hper
    rw [List.length_map, List.length_finRange, smul_eq_mul] at hs
    have := Nat.mul_le_mul hL hL; dsimp only [L]; omega
  have hlen_cnf : (countCompleteCNF m N).length ≤ N * (1 + L * L) := by
    dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
      completeCountSpec]
    rw [List.length_flatMap]
    have hs := List.sum_le_length_nsmul ((List.finRange N).map fun v =>
        (modPExactlyOneClauses (completeInc m N v)).length) (1 + L * L)
      (fun _ hx => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact hlen_v v)
    simpa [List.length_map, List.length_finRange, smul_eq_mul] using hs
  exact le_trans (cnfSize_le (L + 2) (countCompleteCNF m N) hcl_succ) (Nat.mul_le_mul_right _ hlen_cnf)

/-- **Superpolynomial `AC⁰`-Frege Lower Bound for `countCompleteCNF m (m * n + 1)`:**
for every `m ≥ 2`, depth `d`, exponent `k`, and constant `C`, there exists `n ≥ 1` such that
every depth-`d` `AC⁰`-Frege refutation `π` of `countCompleteCNF m (m * n + 1)` exceeds
`C * ((combLists m (m * n + 1)).length + cnfSize (countCompleteCNF m (m * n + 1)) + m * n + 10) ^ k`. -/
private theorem superpoly_sz_le (m n U cnfSz : Nat) (hm : 2 ≤ m)
    (hE_le : U ≤ (m + 2) ^ m * (n + 2) ^ m)
    (hcnf : cnfSz ≤ (m * n + 1) * (1 + U * U) * (U + 2)) :
    U + cnfSz + m * n + 10 ≤ 4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2) := by
  have hm_pos : 1 ≤ m + 2 := by omega
  have hn_pos : 1 ≤ n + 2 := by omega
  have hV_le : m * n + 1 ≤ (m + 2) * (n + 2) := by
    have : (m + 2) * (n + 2) = m * n + 2 * m + 2 * n + 4 := by ring
    omega
  have hsq : U * U ≤ (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m) := by
    have := Nat.mul_le_mul hE_le hE_le
    rw [show ((m + 2) ^ m * (n + 2) ^ m) * ((m + 2) ^ m * (n + 2) ^ m) =
        ((m + 2) ^ m * (m + 2) ^ m) * ((n + 2) ^ m * (n + 2) ^ m) by ring,
      ← Nat.pow_add, ← Nat.pow_add, ← Nat.two_mul] at this
    exact this
  have h1_u2 : 1 + U * U ≤ 2 * (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m) := by
    have := Nat.mul_pos (Nat.pow_pos hm_pos (n := 2 * m)) (Nat.pow_pos hn_pos (n := 2 * m))
    rw [Nat.mul_assoc]; omega
  have hterm1 : (m * n + 1) * (1 + U * U) ≤ 2 * (m + 2) ^ (2 * m + 1) * (n + 2) ^ (2 * m + 1) := by
    have := Nat.mul_le_mul hV_le h1_u2
    rw [show (m + 2) * (n + 2) * (2 * (m + 2) ^ (2 * m) * (n + 2) ^ (2 * m)) =
        2 * ((m + 2) ^ (2 * m) * (m + 2)) * ((n + 2) ^ (2 * m) * (n + 2)) by ring,
      ← Nat.pow_succ, ← Nat.pow_succ] at this
    exact this
  have hU_2 : U + 2 ≤ 2 * (m + 2) ^ m * (n + 2) ^ m := by
    have h2 : 2 ≤ (m + 2) ^ m * (n + 2) ^ m :=
      le_trans (le_trans (by omega) (nat_pow_mono (by omega : 1 ≤ m + 2) (by omega : 1 ≤ m)))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn_pos))
    rw [Nat.mul_assoc]
    omega
  have hcnf2 : cnfSz ≤ 4 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) := by
    have := le_trans hcnf (Nat.mul_le_mul hterm1 hU_2)
    rw [show (2 * (m + 2) ^ (2 * m + 1) * (n + 2) ^ (2 * m + 1)) * (2 * (m + 2) ^ m * (n + 2) ^ m) =
        4 * (((m + 2) ^ (2 * m + 1) * (m + 2) ^ m) * ((n + 2) ^ (2 * m + 1) * (n + 2) ^ m)) by ring,
      ← Nat.pow_add, ← Nat.pow_add, show 2 * m + 1 + m = 3 * m + 1 by omega] at this
    exact this
  have hA : U ≤ (m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1) :=
    le_trans hE_le (Nat.mul_le_mul (Nat.pow_le_pow_right hm_pos (by omega)) (Nat.pow_le_pow_right hn_pos (by omega)))
  have hm3 : m + 10 ≤ 4 * (m + 2) ^ (3 * m + 1) := by
    have := nat_pow_mono (by omega : 1 ≤ m + 2) (by omega : 1 ≤ 3 * m + 1); omega
  have hn1' : n + 1 ≤ (n + 2) ^ (3 * m + 1) :=
    le_trans (by omega) (nat_pow_mono (by omega) (by omega : 1 ≤ 3 * m + 1))
  have hmn : m * n + 10 ≤ (m + 10) * (n + 1) := by
    have : (m + 10) * (n + 1) = m * n + m + 10 * n + 10 := by ring
    omega
  have hB : m * n + 10 ≤ 4 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) :=
    le_trans hmn (le_trans (Nat.mul_le_mul hm3 hn1') (by rw [Nat.mul_assoc]))
  have htot : U + cnfSz + m * n + 10 ≤ 9 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 1)) := by omega
  have h9 : 9 ≤ (m + 2) ^ 2 := by
    have : 4 ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  have hM := Nat.mul_le_mul h9 (Nat.mul_le_mul_left ((m + 2) ^ (3 * m + 1))
    (Nat.pow_le_pow_right hn_pos (by omega : 3 * m + 1 ≤ 3 * m + 2)))
  rw [show (m + 2) ^ 2 * ((m + 2) ^ (3 * m + 1) * (n + 2) ^ (3 * m + 2)) =
      ((m + 2) ^ (3 * m + 1) * (m + 2) ^ 2) * (n + 2) ^ (3 * m + 2) by ring,
    ← Nat.pow_add] at hM
  rw [Nat.mul_assoc]
  exact le_trans htot (le_trans hM (Nat.le_mul_of_pos_left _ (by decide)))

private theorem superpoly_B_le (m n U : Nat) (hm : 2 ≤ m)
    (hE_le : U ≤ (m + 2) ^ m * (n + 2) ^ m) :
    20 * (n + 4) * (U + n + 4) ≤ 40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2) := by
  have h1 : U ≤ (m + 2) ^ m * (n + 2) ^ (m + 1) :=
    le_trans hE_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)))
  have h2 : n + 4 ≤ (m + 2) ^ m * (n + 2) ^ (m + 1) := by
    have h4m : 4 ≤ (m + 2) ^ m := le_trans (by omega) (nat_pow_mono (by omega) (by omega : 1 ≤ m))
    have hm2 : 2 ≤ (m + 2) ^ m := by omega
    have hn2 := nat_pow_mono (by omega : 1 ≤ n + 2) (by omega : 1 ≤ m + 1)
    have hp := Nat.mul_le_mul hm2 hn2
    have hlin : n + 4 ≤ 2 * (n + 2) := by omega
    omega
  have hU4 : U + n + 4 ≤ 2 * (m + 2) ^ m * (n + 2) ^ (m + 1) := by rw [Nat.mul_assoc]; omega
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega : n + 4 ≤ 2 * (n + 2))) hU4
  have h40 : 80 ≤ 40 * (m + 2) := by omega
  have hstep := Nat.mul_le_mul_right ((n + 2) ^ (m + 2)) (Nat.mul_le_mul_right ((m + 2) ^ m) h40)
  rw [show (20 * (2 * (n + 2))) * (2 * (m + 2) ^ m * (n + 2) ^ (m + 1)) =
      80 * (m + 2) ^ m * ((n + 2) ^ (m + 1) * (n + 2)) by ring, ← Nat.pow_succ] at hp
  rw [Nat.mul_assoc 40, ← Nat.pow_succ'] at hstep
  exact le_trans hp hstep

private theorem pow_add_ge_sum_pow (a b t : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    a ^ t + b ^ t ≤ (a + b) ^ t := by
  induction t with
  | zero => omega
  | succ e ih =>
      by_cases he : e = 0
      · subst he; simp
      · have := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
        have : (a + b) ^ e * (a + b) = (a + b) ^ e * a + (a + b) ^ e * b := by ring
        have := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega : a ≤ a + b) e)
        have := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (by omega : b ≤ a + b) e)
        omega

private theorem superpoly_beat (m n k C E D C_big t r U cnfSz : Nat)
    (hm : 2 ≤ m) (hEpos : 1 ≤ E) (ht10 : 10 ≤ t) (htDE : D * E + 1 ≤ t)
    (hCt : C_big < t) (hD : D = (3 * m + 4) * (k + 1))
    (hC_big : C_big = (C + 1) * (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1))
    (hr : r = t * (D * E + 1)) (hn : n = r ^ E)
    (hE_le : U ≤ (m + 2) ^ m * (n + 2) ^ m) (hcnf : cnfSz ≤ (m * n + 1) * (1 + U * U) * (U + 2)) :
    (C * (U + cnfSz + m * n + 10) ^ k + 1) * (20 * (n + 4) * (U + n + 4)) < 2 ^ r := by
  have hr_pos : 1 ≤ r := by rw [hr]; exact Nat.mul_pos (by omega) (by omega)
  have hr_pow : n + 2 ≤ (r + 2) ^ E := by
    have := pow_add_ge_sum_pow r 2 E hr_pos (by decide) hEpos
    have := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hEpos)
    rw [hn]; omega
  have hC1 : C * (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k + 1 ≤
      (C + 1) * (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k := by
    have : 1 ≤ (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k := Nat.pow_pos (by positivity)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hmain := Nat.mul_le_mul (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (superpoly_sz_le m n U cnfSz hm hE_le hcnf) k)) 1) hC1)
    (superpoly_B_le m n U hm hE_le)
  have hm4 : 4 * (m + 2) ^ (3 * m + 3) ≤ 40 * (m + 2) ^ (3 * m + 5) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ m + 2) (by omega : 3 * m + 3 ≤ 3 * m + 5); omega
  have hpow_comb : (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k *
      (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2)) ≤
      (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1) * (n + 2) ^ D := by
    calc (4 * (m + 2) ^ (3 * m + 3) * (n + 2) ^ (3 * m + 2)) ^ k *
            (40 * (m + 2) ^ (m + 1) * (n + 2) ^ (m + 2))
        ≤ ((40 * (m + 2) ^ (3 * m + 5)) * (n + 2) ^ (3 * m + 4)) ^ k *
            ((40 * (m + 2) ^ (3 * m + 5)) * (n + 2) ^ (3 * m + 4)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul hm4
            (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : 3 * m + 2 ≤ 3 * m + 4))) k)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right (by omega : 1 ≤ m + 2)
              (by omega : m + 1 ≤ 3 * m + 5)))
              (Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by omega : m + 2 ≤ 3 * m + 4)))
      _ = ((40 * (m + 2) ^ (3 * m + 5)) * (n + 2) ^ (3 * m + 4)) ^ (k + 1) := (Nat.pow_succ _ k).symm
      _ = (40 * (m + 2) ^ (3 * m + 5)) ^ (k + 1) * (n + 2) ^ D := by
          rw [Nat.mul_pow, ← Nat.pow_mul, hD]
  have hD_pow : (n + 2) ^ D ≤ (r + 2) ^ (D * E) := by
    have := Nat.pow_le_pow_left hr_pow D
    rwa [← Nat.pow_mul, Nat.mul_comm E D] at this
  have hRHS_big : (C * (U + cnfSz + m * n + 10) ^ k + 1) * (20 * (n + 4) * (U + n + 4)) ≤
      C_big * (r + 2) ^ (D * E) := by
    refine le_trans hmain (le_trans ?_ (Nat.mul_le_mul_left C_big hD_pow))
    rw [mul_assoc, hC_big, mul_assoc (C + 1)]
    exact Nat.mul_le_mul_left _ (by rw [mul_assoc, ← Nat.mul_assoc 4]; exact hpow_comb)
  have ht_sq : t ≤ t ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left t (by omega)
  have h1pos : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
  have hr_sq : r + 2 ≤ 2 ^ t := by
    have h1 : r ≤ t ^ 2 := by
      rw [hr, Nat.pow_two]
      exact Nat.mul_le_mul_left t htDE
    exact le_trans (by omega : r + 2 ≤ 8 * t ^ 2) (sq_le_two_pow_local t ht10)
  have hC_lt : C_big < 2 ^ t := lt_of_lt_of_le (by omega : C_big < 8 * t ^ 2) (sq_le_two_pow_local t ht10)
  have hmul := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (by omega)))
    (Nat.mul_le_mul_left (2 ^ t) (Nat.pow_le_pow_left hr_sq (D * E)))
  have hpow_r : 2 ^ t * (2 ^ t) ^ (D * E) = 2 ^ r := by
    rw [hr, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    ring
  exact lt_of_le_of_lt hRHS_big (hpow_r ▸ hmul)

/-- **Unconditional Superpolynomial `AC⁰`-Frege Lower Bound for `Count_m^{m·n+1}` (`∀ m ≥ 2`):**
for EVERY `m ≥ 2`, depth `d`, and polynomial parameters `k, C : Nat`, there exists `n ≥ 1`
such that EVERY depth-`d` `AC⁰`-Frege refutation `π` of `countCompleteCNF m (m * n + 1)` has
`symbolSize > C * (vars + cnfSize + m * n + 10) ^ k`. -/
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
  have hCt : C_big < t := by dsimp only [t]; omega
  have hr4 : max 1 N₀ ≤ n := by
    have hrt : t ≤ r := Nat.le_mul_of_pos_right t (by omega)
    have h4 : max 1 N₀ ≤ r := by dsimp only [t] at *; omega
    exact le_trans h4 (nat_pow_mono (by omega) hEpos)
  have hr_root : r ≤ natRoot E n := natRoot_ge_of_pow_le hEpos (le_refl n)
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_left _ _) hr4
  refine ⟨n, hn1, fun π => ?_⟩
  have hlb := (countCompleteCNF_ac0Frege_exp_lower_bound m d hm n hr4 π).2
  have hpow2 : 2 ^ r ≤ 2 ^ natRoot E n := Nat.pow_le_pow_right Nat.two_pos hr_root
  have hV_le : m * n + 1 ≤ (m + 2) * (n + 2) := by
    have : (m + 2) * (n + 2) = m * n + 2 * m + 2 * n + 4 := by ring
    omega
  have hE_le : (combLists m (m * n + 1)).length ≤ (m + 2) ^ m * (n + 2) ^ m := by
    rw [combLists_length]
    exact le_trans (choose_le_pow_self _ m) (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hV_le m)
  have hbeat := superpoly_beat m n k C E D C_big t r (combLists m (m * n + 1)).length
    (cnfSize (countCompleteCNF m (m * n + 1))) hm hEpos ht10 htDE hCt rfl rfl rfl rfl
    hE_le (countComplete_cnfSize_le m (m * n + 1))
  by_contra hle
  have hle' := Nat.le_of_not_gt hle
  have h1 : π.symbolSize * (20 * (n + 4) * ((combLists m (m * n + 1)).length + n + 4)) < 2 ^ r :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : π.symbolSize ≤ _ + 1)) hbeat
  exact Nat.not_lt_of_ge (le_trans hpow2 hlb) h1

private theorem ac0ModP_dom_poly_bound (p n U cnfSz c k size_pi S_p C_ub C_tot K_tot : Nat)
    (hS : S_p = U + cnfSz + p * n + 10)
    (hCub : C_ub = (500 * p ^ 2 + 6000 * p ^ 3) * (2 * p + 25) ^ 4)
    (hCtot : C_tot = c * (C_ub + 2) ^ k + 1) (hK : K_tot = 8 * k)
    (hpi : size_pi ≤ (p * n + 1) * (500 * p * p * (U + 12) ^ 3) +
      6000 * p ^ 3 * (p * U + (p * n + 1) * U + (p * n + 1) + p + 12) ^ 4) :
    c * (size_pi + cnfSz + U + 2) ^ k ≤ C_tot * S_p ^ K_tot := by
  have hS1 : 1 ≤ S_p := by omega
  have hS_sq : S_p ≤ S_p ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S_p hS1
  have hU3 := Nat.pow_le_pow_left (by omega : U + 12 ≤ 2 * S_p) 3
  rw [mul_pow] at hU3
  have hA := Nat.mul_le_mul (by omega : p * n + 1 ≤ S_p) (Nat.mul_le_mul_left (500 * p * p) hU3)
  rw [show S_p * (500 * p * p * (2 ^ 3 * S_p ^ 3)) = 4000 * p ^ 2 * S_p ^ 4 by ring] at hA
  have hA8 := le_trans hA (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (by decide : 4 ≤ 8)))
  have hlin : p * U + (p * n + 1) * U + (p * n + 1) + p + 12 ≤ (2 * p + 25) * S_p ^ 2 := by
    have := Nat.mul_le_mul_left p (le_trans (by omega : U ≤ S_p) hS_sq)
    have : (p * n + 1) * U ≤ S_p ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have := le_trans (by omega : p * n + 1 ≤ S_p) hS_sq
    have := Nat.le_mul_of_pos_right (p + 12) (Nat.pow_pos hS1 (n := 2))
    have : p * S_p ^ 2 + S_p ^ 2 + S_p ^ 2 + (p + 12) * S_p ^ 2 = (2 * p + 14) * S_p ^ 2 := by ring
    have := Nat.mul_le_mul_right (S_p ^ 2) (by omega : 2 * p + 14 ≤ 2 * p + 25)
    omega
  have hB := Nat.mul_le_mul_left (6000 * p ^ 3) (Nat.pow_le_pow_left hlin 4)
  rw [mul_pow, ← Nat.pow_mul, ← mul_assoc] at hB
  have h1 : 8 ≤ (2 * p + 25) ^ 4 := le_trans (by decide : 8 ≤ 25 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
  have hC : 4000 * p ^ 2 ≤ 500 * p ^ 2 * (2 * p + 25) ^ 4 := by
    rw [show 4000 * p ^ 2 = 500 * p ^ 2 * 8 by ring]; exact Nat.mul_le_mul_left _ h1
  have hA' := le_trans hA8 (Nat.mul_le_mul_right (S_p ^ 8) hC)
  have hAB : size_pi ≤ C_ub * S_p ^ 8 := le_trans hpi (le_trans (Nat.add_le_add hA' hB) (by
    rw [hCub]; exact le_of_eq (by ring)))
  have hS18 : S_p ≤ S_p ^ 8 := nat_pow_mono hS1 (by decide)
  have hπp_le : size_pi + cnfSz + U + 2 ≤ (C_ub + 2) * S_p ^ 8 := by
    have := Nat.add_le_add hAB (by omega : cnfSz + U + 2 ≤ 2 * S_p ^ 8)
    rw [← add_mul] at this; omega
  have hp1 := Nat.pow_le_pow_left hπp_le k
  rw [mul_pow, ← Nat.pow_mul, ← hK] at hp1
  have hc_le : c * (C_ub + 2) ^ k ≤ C_tot := by rw [hCtot]; omega
  exact le_trans (Nat.mul_le_mul_left c hp1) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hc_le)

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
    have hpow_k := ac0ModP_dom_poly_bound p n U (cnfSize (countCompleteCNF p (p * n + 1)))
      c k ((ac0ModPFregeSystem p d hp0).size πp) S_p C_ub C_tot K_tot rfl rfl rfl rfl hπp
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
        rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; exact hk)]
        simp [axP]
      rw [hget, one_mul]
    · intro j _ hne
      have hjne : j.val ≠ k := fun h => hne (Fin.ext h)
      have hget : axP.getD j.val 0 = 0 := by
        rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; exact j.isLt)]
        simp [axP, hjne]
      rw [hget, zero_mul]
    · exact fun hnot => absurd (Finset.mem_univ _) hnot
  · intro j
    by_cases hj : j.val = k
    · refine Or.inr (Or.inr ?_)
      have hget : axP.getD j.val 0 = 1 := by
        rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; exact j.isLt)]
        simp [axP, hj]
      have hsys_eq : sys[j.val] = sys[k] := by congr 1
      have h1deg : polyDeg (1 : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]
      rw [hget, hsys_eq, h1deg, zero_add]
    · left
      rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; exact j.isLt)]
      simp [axP, hj]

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
  have hax_get : ∀ j : Fin sys.length, ax.getD j.val 0 = ax1.getD j.val 0 + ax2.getD j.val 0 := fun j => by
    rw [list_getD_eq_getElem _ _ _ (by rw [hlen]; exact j.isLt)]
    simp [ax]
  refine ⟨ax, fun i => bool1 i + bool2 i, hlen, ?_, ?_, ?_⟩
  · rw [hsum1, hsum2, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by rw [hax_get j, add_mul]
    · refine Finset.sum_congr rfl fun i _ => by rw [add_mul]
  · intro j
    rw [hax_get j]
    rcases hax1 j with ha1 | hf | hd1 <;> rcases hax2 j with ha2 | hf2 | hd2
    · exact Or.inl (by rw [ha1, ha2, add_zero])
    · exact Or.inr (Or.inl hf2)
    · exact Or.inr (Or.inr (by rw [ha1, zero_add]; exact hd2))
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr (by rw [ha2, add_zero]; exact hd1))
    · exact Or.inr (Or.inl hf2)
    · right
      right
      have := polyDeg_add_le' (ax1.getD j.val 0) (ax2.getD j.val 0)
      omega
  · intro i
    dsimp only
    rcases hbool1 i with hb1 | hd1 <;> rcases hbool2 i with hb2 | hd2
    · exact Or.inl (by rw [hb1, hb2, add_zero])
    · exact Or.inr (by rw [hb1, zero_add]; exact hd2)
    · exact Or.inr (by rw [hb2, add_zero]; exact hd1)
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
      rw [list_getD_eq_getElem (axP.map Neg.neg) 0 j.val (by simp [hlen, j.isLt]), List.getElem_map,
        ← list_getD_eq_getElem axP 0 j.val (by rw [hlen]; exact j.isLt), neg_mul]
    · refine Finset.sum_congr rfl fun i _ => by rw [neg_mul]
  · intro j
    rw [list_getD_eq_getElem (axP.map Neg.neg) 0 j.val (by simp [hlen, j.isLt]), List.getElem_map,
      ← list_getD_eq_getElem axP 0 j.val (by rw [hlen]; exact j.isLt)]
    rcases hax j with h0 | hf | hd
    · exact Or.inl (by rw [h0, neg_zero])
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr (by rw [polyDeg_neg]; exact hd))
  · intro i
    dsimp only
    rcases hbool i with h0 | hd
    · exact Or.inl (by rw [h0, neg_zero])
    · exact Or.inr (by rw [polyDeg_neg]; exact hd)

/-- `IdealDegLe` is closed under left multiplication by a polynomial `Q`, raising degree by `polyDeg Q`. -/
theorem IdealDegLe.mul_left {R : Type} [CommRing R] {n : Nat} {sys : List (MvPolynomial (Fin n) R)}
    {D : Nat} (Q : MvPolynomial (Fin n) R) {P : MvPolynomial (Fin n) R} (hP : IdealDegLe R sys D P) :
    IdealDegLe R sys (polyDeg Q + D) (Q * P) := by
  obtain ⟨axP, boolP, hlen, hsum, hax, hbool⟩ := hP
  refine ⟨axP.map (Q * ·), fun i => Q * boolP i, by simp [hlen], ?_, ?_, ?_⟩
  · rw [hsum, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [list_getD_eq_getElem (axP.map (Q * ·)) 0 j.val (by simp [hlen, j.isLt]), List.getElem_map,
        ← list_getD_eq_getElem axP 0 j.val (by rw [hlen]; exact j.isLt), mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  · intro j
    rw [list_getD_eq_getElem (axP.map (Q * ·)) 0 j.val (by simp [hlen, j.isLt]), List.getElem_map,
      ← list_getD_eq_getElem axP 0 j.val (by rw [hlen]; exact j.isLt)]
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

private theorem idealDegLe_sum_X_mul {R : Type} [CommRing R] {q N D : Nat}
    (v : Fin N) (f : Fin (combLists q N).length → MvPolynomial (Fin (combLists q N).length) R)
    (hD : ∀ e ∈ (completeInc q N v).toFinset, IdealDegLe R (countCompletePolySystem R q N) D (f e)) :
    ∀ s : Finset (Fin (combLists q N).length), (∀ e ∈ s, e ∈ (completeInc q N v).toFinset) →
      IdealDegLe R (countCompletePolySystem R q N) (D + 1)
        (∑ e ∈ s, MvPolynomial.X e * f e) := by
  intro s hs
  induction s using Finset.induction_on with
  | empty => simpa using IdealDegLe.zero R (countCompletePolySystem R q N) _
  | @insert e s' ha ih =>
      rw [Finset.sum_insert ha]
      refine IdealDegLe.add ((IdealDegLe.mul_left _ (hD e (hs e (Finset.mem_insert_self e s')))).mono ?_)
        (ih fun e' he' => hs e' (Finset.mem_insert_of_mem he'))
      have hx := polyDeg_X_le (R := R) e
      omega

/-- Exact BIKPP algebraic identity: for every `q`-matching decision tree `T`,
`qTreeToPoly R q N T + qTreeToPoly R q N T.neg - 1` belongs to `IdealDegLe` at degree `T.height + 1`. -/
theorem qTreeToPoly_neg_add_ideal (R : Type) [CommRing R] (q N : Nat) :
    ∀ T : QMatchTree q N,
      IdealDegLe R (countCompletePolySystem R q N) (T.height + 1)
        (qTreeToPoly R q N T + qTreeToPoly R q N T.neg - 1) := by
  intro T
  induction T with
  | leaf b =>
      have hz : qTreeToPoly R q N (.leaf b) + qTreeToPoly R q N (QMatchTree.leaf b).neg - 1 = 0 := by
        cases b <;> simp [qTreeToPoly, QMatchTree.neg]
      rw [hz]; exact IdealDegLe.zero _ _ _
  | query v cont ih =>
      let pV : MvPolynomial (Fin (combLists q N).length) R := vertexCountPoly R (completeCountSpec q N) v
      have hv_mem : pV ∈ countCompletePolySystem R q N :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v))
      have hv_id : IdealDegLe R (countCompletePolySystem R q N) ((QMatchTree.query v cont).height + 1) pV :=
        (IdealDegLe.mem_sys hv_mem).mono
          (le_trans (polyDeg_vertexCountPoly_le (completeCountSpec q N) v) (by
            dsimp only [QMatchTree.height]; omega))
      have h_id_eq : qTreeToPoly R q N (.query v cont) + qTreeToPoly R q N (QMatchTree.query v cont).neg - 1 =
          (∑ e ∈ (completeInc q N v).toFinset,
            MvPolynomial.X e * (qTreeToPoly R q N (cont e) + qTreeToPoly R q N (cont e).neg - 1)) + pV := by
        dsimp only [qTreeToPoly, QMatchTree.neg, pV]; rw [vertexCountPoly_complete]
        simp only [← Finset.sum_add_distrib, ← mul_add, mul_sub, mul_one, Finset.sum_sub_distrib]
        exact (fun a b => by ring : ∀ a b : MvPolynomial _ R, a - 1 = a - b + (b - 1)) _ _
      rw [h_id_eq]
      have hsum := idealDegLe_sum_X_mul (R := R) v
        (fun e => qTreeToPoly R q N (cont e) + qTreeToPoly R q N (cont e).neg - 1)
        (D := (QMatchTree.query v cont).height) (fun e he => (ih e).mono (by
          have := Finset.le_sup (f := fun e => (cont e).height) he
          dsimp only [QMatchTree.height]; omega))
        (completeInc q N v).toFinset fun _ h => h
      exact IdealDegLe.add hsum hv_id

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
      let inc := (completeInc q N v).toFinset
      let e₁ := (completeInc q N v).get i
      let e₂ := (completeInc q N v).get j
      let pV : MvPolynomial (Fin (combLists q N).length) (ZMod p) := vertexCountPoly (ZMod p) S v
      let pOV : MvPolynomial (Fin (combLists q N).length) (ZMod p) := MvPolynomial.X e₁ * MvPolynomial.X e₂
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
        have he1 : e₁ ∈ inc := List.mem_toFinset.mpr (List.get_mem _ i)
        have he2 : e₂ ∈ inc := List.mem_toFinset.mpr (List.get_mem _ j)
        dsimp only [qTreeToPoly, pV, pOV]; rw [vertexCountPoly_complete]
        have hin : (∑ e' ∈ inc, MvPolynomial.X e' *
            (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1)) =
            (∑ e' ∈ inc, MvPolynomial.X e') - MvPolynomial.X e₂ := by
          have hs : (∑ e' ∈ inc, MvPolynomial.X e' * (if e' = e₂ then (0 : MvPolynomial _ (ZMod p)) else 1)) =
              ∑ e' ∈ inc, (MvPolynomial.X e' - if e' = e₂ then MvPolynomial.X e₂ else 0) :=
            Finset.sum_congr rfl fun e' _ => by by_cases he' : e' = e₂ <;> simp [he']
          rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp [he2]
        have hfin : (∑ e ∈ inc, MvPolynomial.X e *
            qTreeToPoly (ZMod p) q N (if e = e₁ then
              QMatchTree.query v (fun e' => if e' = e₂ then QMatchTree.leaf false else QMatchTree.leaf true)
              else QMatchTree.leaf true)) =
            ∑ e ∈ inc, (MvPolynomial.X e + if e = e₁ then
              MvPolynomial.X e₁ * ((∑ e' ∈ inc, MvPolynomial.X e') - 1 - MvPolynomial.X e₂) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : e = e₁
          · simp only [he, ↓reduceIte, qTreeToPoly]
            have : (∑ e' ∈ inc, MvPolynomial.X e' * qTreeToPoly (ZMod p) q N
                (if e' = e₂ then QMatchTree.leaf false else QMatchTree.leaf true)) =
                (∑ e' ∈ inc, MvPolynomial.X e') - MvPolynomial.X e₂ := by
              rw [← hin]
              exact Finset.sum_congr rfl fun e' _ => by by_cases he' : e' = e₂ <;> simp [he', qTreeToPoly]
            rw [this]
            ring
          · simp [he, qTreeToPoly]
        rw [hfin, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [he1, ↓reduceIte]
        dsimp only [inc]
        have hring : ∀ a b c : MvPolynomial (Fin (combLists q N).length) (ZMod p),
            1 - (a + b * (a - 1 - c)) = (-1 - b) * (a - 1) + b * c := fun a b c => by ring
        exact hring (∑ e ∈ (completeInc q N v).toFinset, MvPolynomial.X e)
          (MvPolynomial.X e₁) (MvPolynomial.X e₂)
      rw [heq]
      refine IdealDegLe.add ?_ ((IdealDegLe.mem_sys hov_mem).mono ?_)
      · refine (IdealDegLe.mul_left (-1 - MvPolynomial.X e₁) (IdealDegLe.mem_sys hv_mem)).mono ?_
        have h1 : polyDeg (-1 - MvPolynomial.X e₁ : MvPolynomial (Fin (combLists q N).length) (ZMod p)) ≤ 1 := by
          rw [sub_eq_add_neg]
          refine le_trans (polyDeg_add_le' _ _) (max_le ?_ ?_)
          · rw [polyDeg_neg]
            simp [polyDeg]
          · rw [polyDeg_neg]
            exact polyDeg_X_le (R := ZMod p) e₁
        have h2 : polyDeg pV ≤ 1 := polyDeg_vertexCountPoly_le (R := ZMod p) S v
        omega
      · have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X e₁ : MvPolynomial _ (ZMod p)) (MvPolynomial.X e₂)
        have hx1 := polyDeg_X_le (R := ZMod p) e₁
        have hx2 := polyDeg_X_le (R := ZMod p) e₂
        dsimp only [polyDeg, pOV] at h1 hx1 hx2 ⊢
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
      have hsum := idealDegLe_sum_X_mul (R := ZMod p) v
        (fun e => 1 - qTreeToPoly (ZMod p) q N (T e)) (D := 2 * h + 2) (fun e _ => ih e)
        (completeInc q N v).toFinset fun _ h => h
      exact IdealDegLe.add (hsum.mono (by omega)) hv_id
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



