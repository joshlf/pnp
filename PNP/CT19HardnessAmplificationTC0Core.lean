/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CT19TC0BootstrappingCore
import PNP.HardnessVsRandomnessNW

/-!
# Low-Depth `TC⁰` Nisan–Wigderson Reconstruction & Depth-Tracked `S_5` Bootstrapping

This module formalizes the two core amplification engines underlying Lijie Chen & Roei Tell
(*"Bootstrapping Results for Threshold Circuits 'Just Beyond' Known Lower Bounds"*, *STOC 2019*,
pp. 34–41, `doi:10.1145/3313276.3316333`):

1. **`TC⁰` Evaluation of Nisan–Wigderson Outputs (`Section 1`):**
   - Rewires any `ℓ`-input `TC0Circuit` computing `f` onto the `ℓ` seed coordinates `S i` of an
     `(ℓ, a)`-design `S : Fin m → Finset (Fin d)` (`projectNWBitTC0`, `nwGenTC0Multi`), preserving
     exact threshold depth `≤ C_f.depth` and explicit gate/wire/weight bounds.
2. **Depth-2 Unit-Weight `TC⁰` Truth-Table Synthesis (`Section 2`):**
   - Synthesizes any Boolean function depending only on a list `vars` of `≤ a` active coordinates
     as an explicit depth-`≤ 2`, unit-weight (`maxAbsWeight ≤ 1`) `TC0MultiCircuit`
     (`tc0TruthTableOnVars`) using `±1`-weighted minterm `LTF` gates followed by a single `OR` gate,
     with size `≤ ℓ + 2 ^ a + 1` and wires `≤ ℓ + (a + 2) * 2 ^ a + 1`.
3. **Low-Depth `TC⁰` Nisan–Wigderson Reconstruction & `TC⁰`-`CAPP` Derandomization (`Section 3`):**
   - Combines `HardnessVsRandomnessNW.distinguisher_to_nextBit_predictor` with `tc0TruthTableOnVars`
     and `appendTC0Subcircuit` (`nwTC0ReconstructionCircuit`) to prove
     `ct19_nw_tc0_distinguisher_to_approximator`: any depth-`d_D`, size-`S_D` `TC0Circuit`
     distinguishing `nwGen S f (U_d)` from `U_m` with advantage `≥ 1 / invEps` yields an `ℓ`-input
     `TC0Circuit` of depth `≤ d_D + 2`, size `≤ S_D + m * (2 * ℓ + 2 ^ a + 2) + 1`, and weight
     `≤ max D.maxAbsWeight 1` agreeing with `f` on at least `1/2 + 1 / (invEps * m)` of `{0,1}^ℓ`.
   - Derives the contrapositive `TC⁰` PRG theorem (`ct19_nw_tc0_hardness_implies_prg`) and
     deterministic `TC⁰`-`CAPP` derandomization (`ct19_nw_tc0_derandomizes_capp`).
4. **Depth-Tracked `S_5` Word-Product `TC⁰` Bootstrapping & Self-Bootstrapping (`Section 4`):**
   - Proves `ct19_s5_explicit_depth_bootstrapping`: any depth-`d₀`, degree-`c` polynomial `TC⁰`
     gate (resp. wire) family for `wordProblemS5Word` yields for every `k ≥ 1` a depth-`≤ r *
     (d₀ + 1) + 1` (`r = max c 1 * k`) near-linear `O(n · n^{1/k})` `TC⁰` gate (resp. wire) family.
   - Proves `ct19_s5_iterative_self_bootstrapping`: any depth-`d₀`, near-linear `O(n · n^{1/s})`
     `TC⁰` gate (resp. wire) family for `wordProblemS5Word` self-bootstraps in `q` rounds to depth
     `≤ q * (d₀ + 1) + 1` and sharper size `O(n · n^{1/(q * s)})`.

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.CT19HardnessAmplificationTC0Core

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons TC0GateOp TC0Circuit
  ltfWireSum tc0EvalGates tc0GateDepth tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount)
open PNP.AllenderKouckySelfReducibility
open PNP.AllenderKouckyTC0Amplification
open PNP.CT19TC0BootstrappingCore
open PNP.HardnessVsRandomnessNW (IsNWDesign finsetElems finsetElems_nodup mem_finsetElems
  finsetElems_length nodup_length_le_of_inj_maps allFinVecs allFinVecs_length allFinVecs_nodup
  mem_allFinVecs finVecToWord finVecToWord_length lookup_finVecToWord filter_length_involution
  exists_mem_nat_mul_ge_sum indexInList restrictBit nwGen acceptCount genAcceptCount
  distinguishGap DistinguishesWithInvAdv agreeCount nextBitPred
  distinguisher_to_nextBit_predictor mergeSeed restrictBit_mergeSeed
  mergeSeed_restrictBit_inv overlapVarIndices)

/-! ## Section 1: `TC⁰` Evaluation of Nisan–Wigderson Output Bits -/

/-- Evaluates a `TC0Circuit` on a finite bit vector `x : Fin n → Bool`. -/
def evalTC0Fin {n : Nat} (C : TC0Circuit) (x : Fin n → Bool) : Bool :=
  C.eval (finVecToWord x)

/-- Input-wire projection selecting coordinate `j` of `finsetElems A` from a `d`-bit seed. -/
def nwSeedWireSrc {d : Nat} (A : Finset (Fin d)) (j : Nat) : WireSrc :=
  let elems := finsetElems A
  match elems[j]? with
  | some p => .input p.val
  | none => .const false

private theorem nwSeedWireSrc_valid {d : Nat} (A : Finset (Fin d)) (bound j : Nat) :
    (nwSeedWireSrc A j).valid d bound := by
  dsimp only [nwSeedWireSrc]
  let elems := finsetElems A
  cases h : elems[j]? with
  | none => trivial
  | some p => exact p.isLt

private theorem getElem?_finRange_lt (n j : Nat) (hj : j < n) :
    let xs := List.finRange n
    xs[j]? = some ⟨j, hj⟩ := by
  intro xs
  have hlt : j < xs.length := by dsimp only [xs]; rw [List.length_finRange]; exact hj
  rw [List.getElem?_eq_getElem hlt]
  dsimp only [xs]
  rw [List.getElem_finRange]
  rfl

private theorem evalWireSrcWord_nwSeedWireSrc {d ℓ : Nat} (A : Finset (Fin d))
    (z : Fin d → Bool) (vals : Word) :
    evalWireSrcWord (finVecToWord z) vals ℓ (nwSeedWireSrc A) =
      finVecToWord (restrictBit (ℓ := ℓ) A z) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < ℓ
  · dsimp only [evalWireSrcWord, finVecToWord, nwSeedWireSrc, restrictBit]
    rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
      List.getElem?_map, getElem?_finRange_lt ℓ j hj, Option.map_some]
    congr 1
    let elems := finsetElems A
    change (match elems[j]? with | some p => WireSrc.input p.val | none => .const false).eval
        (finVecToWord z) vals =
        match elems[j]? with | some p => z p | none => false
    cases h : elems[j]? with
    | none => rfl
    | some p =>
        dsimp only [WireSrc.eval]
        rw [lookup_finVecToWord]
  · dsimp only [evalWireSrcWord, finVecToWord]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Rewires an `ℓ`-input `TC0Circuit` `C_f` onto the `ℓ` seed coordinates `S i` to compute
the `i`-th output bit of `nwGen S f` with zero extra threshold depth. -/
def projectNWBitTC0 {m d : Nat} (S : Fin m → Finset (Fin d)) (i : Fin m)
    (C_f : TC0Circuit) : TC0Circuit :=
  let res := appendTC0Subcircuit [] (TC0Circuit.toMulti C_f) (nwSeedWireSrc (S i))
  (TC0MultiCircuit.mk d res.1 res.2).toSingle

/-- **Exact Zero-Depth-Overhead Specification of `projectNWBitTC0` (`projectNWBitTC0_spec`):**
If `C_f` computes `f` on `ℓ` bits, then `projectNWBitTC0 S i C_f` is a well-formed `d`-input
`TC0Circuit` of depth `≤ C_f.depth`, size `ℓ + C_f.gates.length`, wire count
`≤ 2 * ℓ + 2 * tc0WireCount C_f`, and weight `C_f.maxAbsWeight` computing `z ↦ nwGen S f z i`. -/
theorem projectNWBitTC0_spec {m d ℓ : Nat} (S : Fin m → Finset (Fin d)) (i : Fin m)
    (f : (Fin ℓ → Bool) → Bool) (C_f : TC0Circuit)
    (hC : C_f.WellFormed) (hvc : C_f.varCount = ℓ)
    (hf : ∀ x : Fin ℓ → Bool, evalTC0Fin C_f x = f x) :
    let P := projectNWBitTC0 S i C_f
    P.WellFormed ∧
    P.varCount = d ∧
    P.depth ≤ C_f.depth ∧
    P.gates.length = ℓ + C_f.gates.length ∧
    tc0WireCount P ≤ 2 * ℓ + 2 * tc0WireCount C_f ∧
    P.maxAbsWeight = C_f.maxAbsWeight ∧
    (∀ z : Fin d → Bool, evalTC0Fin P z = nwGen S f z i) := by
  intro P
  have hcm := toMultiTC0_spec C_f hC
  have hinp_v : ∀ j < (TC0Circuit.toMulti C_f).varCount,
      (nwSeedWireSrc (S i) j).valid d ([] : List TC0GateOp).length :=
    fun j _ => nwSeedWireSrc_valid (S i) 0 j
  have hinp_w : ∀ j < (TC0Circuit.toMulti C_f).varCount,
      match nwSeedWireSrc (S i) j with | .wire w => w < ([] : List TC0GateOp).length | _ => True := by
    intro j _
    dsimp only [nwSeedWireSrc]
    let elems := finsetElems (S i)
    change match (match elems[j]? with | some p => WireSrc.input p.val | none => .const false) with
      | .wire w => w < 0 | _ => True
    cases elems[j]? <;> trivial
  have hval := appendTC0Subcircuit_valid d [] (TC0Circuit.toMulti C_f) (nwSeedWireSrc (S i))
    (fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _)) hcm.1 hinp_v
  have hdep := appendTC0Subcircuit_depths 0 0 C_f.depth [] (TC0Circuit.toMulti C_f)
    (nwSeedWireSrc (S i)) (Nat.le_refl 0) (fun _ hw => absurd hw (Nat.not_lt_zero _))
    (fun _ hd => by cases hd) (by rw [hcm.2.2.2.1]; omega) hinp_w
  have hbd := appendTC0Subcircuit_bounds [] (TC0Circuit.toMulti C_f) (nwSeedWireSrc (S i))
  let res := appendTC0Subcircuit [] (TC0Circuit.toMulti C_f) (nwSeedWireSrc (S i))
  have hts := TC0MultiCircuit.toSingle_spec ⟨d, res.1, res.2⟩ ⟨hval.1, hval.2.1⟩
    (by rw [hval.2.2.2, hcm.2.2.1])
  dsimp only [P, projectNWBitTC0]
  refine ⟨hts.1, hts.2.1, ?_, ?_, ?_, ?_, fun z => ?_⟩
  · rw [hts.2.2.1]
    exact foldl_max_le_of_mem _ id 0 C_f.depth (Nat.zero_le _) hdep.2
  · rw [hts.2.2.2.1]; change res.1.length = ℓ + C_f.gates.length
    rw [hval.2.2.1, hcm.2.1, hvc]; simp [TC0Circuit.toMulti]
  · rw [hts.2.2.2.2.1]
    have hbd2 := hbd.2
    rw [hcm.2.1, hvc, hcm.2.2.2.2.2.1] at hbd2
    simpa [TC0MultiCircuit.wireCount] using hbd2
  · rw [hts.2.2.2.2.2.1]
    have hbd1 := hbd.1
    rw [hcm.2.2.2.2.2.2.1] at hbd1
    simpa [TC0MultiCircuit.maxAbsWeight] using hbd1
  · dsimp only [evalTC0Fin]
    rw [hts.2.2.2.2.2.2 (finVecToWord z)]
    have hev := (appendTC0Subcircuit_eval [] (TC0Circuit.toMulti C_f) (nwSeedWireSrc (S i))
      hcm.1 hinp_w (finVecToWord z)).2
    change lookup (res.2.map (lookup (tc0EvalGates (finVecToWord z) res.1 []))) 0 = nwGen S f z i
    rw [hev, hcm.2.2.2.2.2.2.2, hcm.2.1, hvc, evalWireSrcWord_nwSeedWireSrc]
    dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some, nwGen]
    exact hf (restrictBit (S i) z)

/-- Multi-output `TC0MultiCircuit` computing all `m` output bits of `nwGen S f` in parallel with
depth `≤ C_f.depth`. -/
def nwGenTC0Multi {m d : Nat} (S : Fin m → Finset (Fin d)) (C_f : TC0Circuit) : TC0MultiCircuit :=
  let rep := replicateLayerTC0 m [] (TC0Circuit.toMulti C_f)
    (fun i j => if hi : i < m then nwSeedWireSrc (S ⟨i, hi⟩) j else .const false)
  ⟨d, rep.1, rep.2⟩

/-- **Exact Multi-Output Specification of `nwGenTC0Multi` (`nwGenTC0Multi_spec`):**
Computes the entire `m`-bit word `finVecToWord (nwGen S f z)` at depth `≤ C_f.depth`, size
`m * (ℓ + C_f.gates.length)`, wire count `≤ m * (2 * ℓ + 2 * tc0WireCount C_f)`, and weight
`≤ C_f.maxAbsWeight`. -/
theorem nwGenTC0Multi_spec {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (C_f : TC0Circuit)
    (hC : C_f.WellFormed) (hvc : C_f.varCount = ℓ)
    (hf : ∀ x : Fin ℓ → Bool, evalTC0Fin C_f x = f x) :
    let G := nwGenTC0Multi S C_f
    G.WellFormed ∧
    G.varCount = d ∧
    G.outputs.length = m ∧
    G.depth ≤ C_f.depth ∧
    G.size = m * (ℓ + C_f.gates.length) ∧
    G.wireCount ≤ m * (2 * ℓ + 2 * tc0WireCount C_f) ∧
    G.maxAbsWeight ≤ C_f.maxAbsWeight ∧
    (∀ z : Fin d → Bool, G.eval (finVecToWord z) = finVecToWord (nwGen S f z)) := by
  intro G
  have hcm := toMultiTC0_spec C_f hC
  let inpFn : Nat → Nat → WireSrc :=
    fun i j => if hi : i < m then nwSeedWireSrc (S ⟨i, hi⟩) j else .const false
  have hinp : ∀ i < m, ∀ j < (TC0Circuit.toMulti C_f).varCount,
      (inpFn i j).valid d ([] : List TC0GateOp).length := by
    intro i hi j _
    dsimp only [inpFn]
    simp only [hi, ↓reduceDIte]
    exact nwSeedWireSrc_valid (S ⟨i, hi⟩) 0 j
  have hrep := replicateLayerTC0_spec d m 0 [] (TC0Circuit.toMulti C_f) inpFn
    (fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _)) (fun _ hd => by cases hd) hcm.1 hinp
  refine ⟨⟨hrep.1, hrep.2.1⟩, rfl, ?_, ?_, ?_, ?_, ?_, fun z => ?_⟩
  · have h1 := hrep.2.2.2.1; rw [hcm.2.2.1, Nat.mul_one] at h1; exact h1
  · exact foldl_max_le_of_mem _ id 0 C_f.depth (Nat.zero_le _)
      (by simpa [G, nwGenTC0Multi, hcm.2.2.2.1] using hrep.2.2.2.2.1)
  · have h1 := hrep.2.2.1
    rw [hcm.2.1, hvc] at h1
    simpa [G, nwGenTC0Multi, TC0MultiCircuit.size, TC0Circuit.toMulti] using h1
  · have h1 := hrep.2.2.2.2.2.2.1
    rw [hcm.2.1, hvc, hcm.2.2.2.2.2.1] at h1
    simpa [G, nwGenTC0Multi, TC0MultiCircuit.wireCount] using h1
  · have h1 := hrep.2.2.2.2.2.1
    rw [hcm.2.2.2.2.2.2.1] at h1
    simpa [G, nwGenTC0Multi, TC0MultiCircuit.maxAbsWeight] using h1
  · have hev := (hrep.2.2.2.2.2.2.2 (finVecToWord z)).2
    have hflat : ∀ (xs : List Nat) (h : Nat → Bool),
        (xs.map fun i => [h i]).flatten = xs.map h := by
      intro xs h
      induction xs with
      | nil => rfl
      | cons a xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
    change (replicateLayerTC0 m [] (TC0Circuit.toMulti C_f) inpFn).2.map
        (lookup (tc0EvalGates (finVecToWord z)
          (replicateLayerTC0 m [] (TC0Circuit.toMulti C_f) inpFn).1 [])) = _
    rw [hev]
    have hmap_eq : ((List.range m).map fun i =>
        (TC0Circuit.toMulti C_f).eval
          (evalWireSrcWord (finVecToWord z) (tc0EvalGates (finVecToWord z) [] [])
            (TC0Circuit.toMulti C_f).varCount (inpFn i))) =
        ((List.range m).map fun i =>
          [if hi : i < m then nwGen S f z ⟨i, hi⟩ else false]) := by
      apply List.map_congr_left
      intro i hi
      have hi' : i < m := List.mem_range.mp hi
      rw [hcm.2.2.2.2.2.2.2, hcm.2.1, hvc]
      have hinp_eq : inpFn i = nwSeedWireSrc (S ⟨i, hi'⟩) := by
        funext j; simp [inpFn, hi']
      rw [hinp_eq, evalWireSrcWord_nwSeedWireSrc]
      simp only [hi', ↓reduceDIte, nwGen]
      exact congrArg (fun b => [b]) (hf (restrictBit (S ⟨i, hi'⟩) z))
    rw [hmap_eq, hflat]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < m
    · dsimp only [finVecToWord]
      rw [List.getElem?_map, List.getElem?_range hi, Option.map_some,
        List.getElem?_map, getElem?_finRange_lt m i hi, Option.map_some]
      simp [hi]
    · dsimp only [finVecToWord]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## Section 2: Depth-2 Unit-Weight `TC⁰` Truth-Table Synthesis on `≤ a` Active Variables -/

/-- Single depth-1 unit-weight (`±1`) `LTF` minterm detector checking that every wire `vars[t]`
equals `α[t]`. -/
def mintermLTFGate (vars : List Nat) (α : Word) : TC0GateOp :=
  TC0GateOp.ltf vars (α.map fun b => if b then (1 : Int) else -1) ((α.count true : Nat) : Int)

private theorem mintermLTFGate_sum_le_and_eq (prev : List Bool) :
    ∀ (vars : List Nat) (α : Word), vars.length = α.length →
      let ws := α.map fun b => if b then (1 : Int) else -1
      ltfWireSum prev vars ws ≤ ((α.count true : Nat) : Int) ∧
      (ltfWireSum prev vars ws = ((α.count true : Nat) : Int) ↔
        (vars.zip α).all (fun pr => lookup prev pr.1 == pr.2) = true)
  | [], [], _ => by simp [ltfWireSum]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | v :: vs, b :: bs, hlen => by
      have hsub : vs.length = bs.length := by simp at hlen; omega
      obtain ⟨ih_le, ih_iff⟩ := mintermLTFGate_sum_le_and_eq prev vs bs hsub
      dsimp only [ltfWireSum] at ih_le ih_iff ⊢
      simp only [List.map_cons, List.zip_cons_cons, intSum_cons, List.all_cons, Bool.and_eq_true]
      cases b with
      | true =>
          have hcnt : (true :: bs).count true = bs.count true + 1 := by simp
          rw [hcnt, Int.natCast_add, Int.natCast_one]
          cases hv : lookup prev v with
          | true =>
              simp only [↓reduceIte, beq_self_eq_true, true_and]
              exact ⟨by omega, ⟨fun heq => ih_iff.mp (by omega), fun hall => by rw [ih_iff.mpr hall]; omega⟩⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, false_and, iff_false]
              exact ⟨by omega, by omega⟩
      | false =>
          have hcnt : (false :: bs).count true = bs.count true := by simp
          rw [hcnt]
          cases hv : lookup prev v with
          | true =>
              simp only [↓reduceIte, Bool.true_beq, Bool.false_eq_true, false_and, iff_false]
              exact ⟨by omega, by omega⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, true_and, Int.zero_add]
              exact ⟨ih_le, ih_iff⟩

private theorem mintermLTFGate_eval (x prev : Word) (vars : List Nat) (α : Word)
    (hlen : vars.length = α.length) :
    (mintermLTFGate vars α).eval x prev =
      (vars.zip α).all (fun pr => lookup prev pr.1 == pr.2) := by
  obtain ⟨hle, hiff⟩ := mintermLTFGate_sum_le_and_eq prev vars α hlen
  dsimp only [mintermLTFGate, TC0GateOp.eval]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro hge
    exact hiff.mp (Int.le_antisymm hle hge)
  · intro hall
    rw [hiff.mpr hall]

/-- Reconstructs a canonical `Fin ℓ → Bool` vector assigning `α[idx]` to coordinate `vars[idx]`
and `false` outside `vars`. -/
def assignFromVars (ℓ : Nat) (vars : List Nat) (α : Word) : Fin ℓ → Bool :=
  fun k =>
    match indexInList vars k.val with
    | some idx => lookup α idx
    | none => false

private theorem indexInList_getElem_local {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (i : Nat) (hi : i < l.length),
      indexInList l (l[i]'hi) = some i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys, hnd, 0, _ => by simp [indexInList]
  | y :: ys, hnd, i + 1, hi => by
      obtain ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
      have hi' : i < ys.length := Nat.lt_of_succ_lt_succ hi
      have hne : y ≠ ys[i]'hi' := fun h => hy_not (h ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, indexInList, hne, ↓reduceIte,
        indexInList_getElem_local ys hys_nd i hi', Option.map_some]

private theorem indexInList_some_local {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (i : Nat),
      indexInList l x = some i → ∃ hi : i < l.length, l[i]'hi = x
  | [], _, _, h => by cases h
  | y :: ys, x, i, h => by
      dsimp only [indexInList] at h
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, hyx⟩
      · simp only [hyx, ↓reduceIte] at h
        cases hsub : indexInList ys x with
        | none => rw [hsub] at h; cases h
        | some j =>
            rw [hsub] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hj, hget⟩ := indexInList_some_local ys x j hsub
            exact ⟨Nat.succ_lt_succ hj, hget⟩

private theorem mem_zip_all_iff {α β : Type} (xs : List α) (ys : List β) (h : xs.length = ys.length)
    (p : α × β → Bool) :
    (xs.zip ys).all p = true ↔
      ∀ (t : Nat) (ht : t < xs.length), p (xs[t]'ht, ys[t]'(by omega)) = true := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => simp at h
  | cons a xs ih =>
      cases ys with
      | nil => simp at h
      | cons b ys =>
          have hsub : xs.length = ys.length := by simp at h; omega
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih ys hsub]
          constructor
          · rintro ⟨h0, hrest⟩ t ht
            cases t with
            | zero => exact h0
            | succ t => exact hrest t (Nat.lt_of_succ_lt_succ ht)
          · intro hall
            exact ⟨hall 0 (Nat.zero_lt_succ _), fun t ht => hall (t + 1) (Nat.succ_lt_succ ht)⟩

/-- Explicit depth-`≤ 2`, unit-weight `TC0MultiCircuit` synthesizing any Boolean function `g`
depending only on coordinates `vars` (`∀ v ∈ vars, v < ℓ`, `vars.Nodup`): Layer 0 copies the `ℓ`
inputs, Layer 1 emits one `±1`-weighted `mintermLTFGate` per accepting assignment of `vars`, and
Layer 2 ORs all accepting minterms. -/
def tc0TruthTableOnVars (ℓ : Nat) (vars : List Nat) (g : (Fin ℓ → Bool) → Bool) :
    TC0MultiCircuit :=
  let inGates := (List.range ℓ).map TC0GateOp.input
  let accPats := (wordsOfLen vars.length).filter (fun α => g (assignFromVars ℓ vars α))
  let minGates := accPats.map (mintermLTFGate vars)
  let orGate := tc0OrGate ((List.range accPats.length).map (ℓ + ·))
  ⟨ℓ, inGates ++ minGates ++ [orGate], [ℓ + accPats.length]⟩

private theorem tc0EvalGates_map_const_prev (x : Word) (prev : Word) :
    ∀ (gs : List TC0GateOp),
      (∀ g ∈ gs, ∀ extra : Word, g.eval x (prev ++ extra) = g.eval x prev) →
      tc0EvalGates x gs prev = prev ++ gs.map (fun g => g.eval x prev)
  | [], _ => by simp [tc0EvalGates]
  | g :: gs, hstab => by
      have hg0 : g.eval x prev = g.eval x prev := rfl
      have hstep : tc0EvalGates x (g :: gs) prev =
          tc0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [hstep]
      have hrest : ∀ g' ∈ gs, ∀ extra : Word,
          g'.eval x ((prev ++ [g.eval x prev]) ++ extra) = g'.eval x (prev ++ [g.eval x prev]) := by
        intro g' hg' extra
        rw [List.append_assoc, hstab g' (List.mem_cons_of_mem g hg'),
          hstab g' (List.mem_cons_of_mem g hg')]
      rw [tc0EvalGates_map_const_prev x (prev ++ [g.eval x prev]) gs hrest, List.append_assoc,
        List.map_cons, List.singleton_append]
      congr 2
      apply List.map_congr_left
      intro g' hg'
      exact hstab g' (List.mem_cons_of_mem g hg') [g.eval x prev]

private theorem ltfWireSum_append_left (prev extra : Word) (srcs : List Nat) (ws : List Int)
    (hsrcs : ∀ s ∈ srcs, s < prev.length) :
    ltfWireSum (prev ++ extra) srcs ws = ltfWireSum prev srcs ws := by
  dsimp only [ltfWireSum]
  apply PNP.ThresholdAndNaturalProofsFrontier.intSum_congr
  intro pr hpr
  have hs : pr.1 ∈ srcs := (List.of_mem_zip hpr).1
  have hlt : pr.1 < prev.length := hsrcs pr.1 hs
  have hlu : lookup (prev ++ extra) pr.1 = lookup prev pr.1 := by
    dsimp only [lookup]; rw [List.getElem?_append_left hlt]
  rw [hlu]

private theorem tc0Depths_append_minterms (ℓ : Nat) (vars : List Nat) (hvars : ∀ v ∈ vars, v < ℓ) :
    ∀ (pats : List Word),
      let pre := (List.range ℓ).map TC0GateOp.input
      tc0Depths (pre ++ pats.map (mintermLTFGate vars)) =
        List.replicate ℓ 0 ++ List.replicate pats.length 1 := by
  intro pats
  induction pats using List.reverseRecOn with
  | nil =>
      simp only [List.map_nil, List.append_nil, List.length_nil, List.replicate_zero]
      dsimp only [tc0Depths]
      suffices h : ∀ k : Nat,
          ((List.range k).map TC0GateOp.input).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) [] =
            List.replicate k 0 from h ℓ
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          have hrep : List.replicate (k + 1) 0 = List.replicate k 0 ++ [0] := by
            rw [List.replicate_add]; rfl
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
            ih, hrep]; rfl
  | append_singleton pats α ih =>
      dsimp only at ih ⊢
      rw [List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
      dsimp only [tc0Depths] at ih ⊢
      rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      have hfold : vars.foldl
          (fun acc s => max acc ((List.replicate ℓ 0 ++ List.replicate pats.length 1).getD s 0)) 0 = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply foldl_max_le_of_mem _ _ 0 0 (Nat.le_refl 0)
        intro s hs
        have hs' : s < ℓ := hvars s hs
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_replicate]; exact hs'),
          List.getElem?_replicate]
        simp [hs']
      have hrep : List.replicate (pats.length + 1) 1 = List.replicate pats.length 1 ++ [1] := by
        rw [List.replicate_add]; rfl
      simp only [mintermLTFGate, tc0GateDepth, hfold, Nat.add_zero, List.length_append,
        List.length_singleton, hrep, List.append_assoc]

private theorem tc0WireCount_foldl_shift (gs : List TC0GateOp) (init : Nat) :
    gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
      init + gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
  induction gs generalizing init with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + 1 + tc0GateFanIn g), ih (1 + tc0GateFanIn g)]
      omega

private theorem maxAbsWeight_foldl_le (B : Nat) :
    ∀ (gs : List TC0GateOp) (init : Nat), init ≤ B →
      (∀ g ∈ gs, match g with
        | .ltf _ ws _ => ∀ w ∈ ws, w.natAbs ≤ B
        | _ => True) →
      gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ B
  | [], _, hi, _ => hi
  | g :: gs, init, hi, hg => by
      simp only [List.foldl_cons]
      apply maxAbsWeight_foldl_le B gs _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem g hg'))
      have hg0 := hg g List.mem_cons_self
      cases g with
      | const _ | input _ | neg _ | maj _ => exact hi
      | ltf _ ws _ =>
          exact Nat.max_le.mpr ⟨hi,
            foldl_max_le_of_mem ws Int.natAbs 0 B (Nat.zero_le B) hg0⟩

/-- **Exact Depth-2 Unit-Weight Truth-Table Synthesis (`tc0TruthTableOnVars_spec`):**
If `vars` is duplicate-free with all entries `< ℓ` and `g` depends only on coordinates in `vars`,
then `tc0TruthTableOnVars ℓ vars g` is a well-formed 1-output `TC0MultiCircuit` of depth `≤ 2`,
size `≤ ℓ + 2 ^ vars.length + 1`, wire count `≤ ℓ + (vars.length + 2) * 2 ^ vars.length + 1`,
weight `≤ 1`, computing `[g x]` on every `x : Fin ℓ → Bool`. -/
theorem tc0TruthTableOnVars_spec (ℓ : Nat) (vars : List Nat) (hnd : vars.Nodup)
    (hvars : ∀ v ∈ vars, v < ℓ) (g : (Fin ℓ → Bool) → Bool)
    (hlocal : ∀ x₁ x₂ : Fin ℓ → Bool,
      (∀ k : Fin ℓ, k.val ∈ vars → x₁ k = x₂ k) → g x₁ = g x₂) :
    let T := tc0TruthTableOnVars ℓ vars g
    T.WellFormed ∧
    T.varCount = ℓ ∧
    T.outputs.length = 1 ∧
    T.depth ≤ 2 ∧
    T.size ≤ ℓ + 2 ^ vars.length + 1 ∧
    T.wireCount ≤ ℓ + (vars.length + 2) * 2 ^ vars.length + 1 ∧
    T.maxAbsWeight ≤ 1 ∧
    (∀ x : Fin ℓ → Bool, T.eval (finVecToWord x) = [g x]) := by
  intro T
  let inGates := (List.range ℓ).map TC0GateOp.input
  let accPats := (wordsOfLen vars.length).filter (fun α => g (assignFromVars ℓ vars α))
  let minGates := accPats.map (mintermLTFGate vars)
  let orGate := tc0OrGate ((List.range accPats.length).map (ℓ + ·))
  have hacc_le : accPats.length ≤ 2 ^ vars.length := by
    calc
      accPats.length ≤ (wordsOfLen vars.length).length := List.length_filter_le _ _
      _ = 2 ^ vars.length := PNP.ConstructiveKarpLipton.wordsOfLen_length vars.length
  have hacc_len_mem : ∀ α ∈ accPats, α.length = vars.length := by
    intro α hα
    exact (mem_wordsOfLen_iff vars.length α).mp (List.mem_filter.mp hα).1
  have hlen_in : inGates.length = ℓ := by simp [inGates]
  have hlen_min : minGates.length = accPats.length := by simp [minGates]
  have hlen_all : T.gates.length = ℓ + accPats.length + 1 := by
    simp [T, tc0TruthTableOnVars, accPats]; omega
  have hsz_le : T.gates.length ≤ ℓ + 2 ^ vars.length + 1 := by
    rw [hlen_all]; exact Nat.add_le_add_right (Nat.add_le_add_left hacc_le ℓ) 1
  refine ⟨⟨fun o ho => by
      dsimp only [T, tc0TruthTableOnVars] at ho
      rw [List.mem_singleton.mp ho]
      change ℓ + accPats.length < T.gates.length
      rw [hlen_all]; omega,
    fun ⟨i, hi⟩ => ?_⟩,
    rfl, rfl, ?_, hsz_le, ?_, ?_, fun x => ?_⟩
  · let allG := inGates ++ minGates ++ [orGate]
    have hi' : i < allG.length := hi
    change (allG[i]'hi').valid ℓ i = true
    by_cases h1 : i < ℓ
    · have hget : allG[i]'hi' = TC0GateOp.input i := by
        dsimp only [allG]
        rw [List.getElem_append_left (by rw [List.length_append, hlen_in]; omega),
          List.getElem_append_left (by rw [hlen_in]; exact h1)]
        simp [inGates]
      rw [hget]; exact decide_eq_true h1
    · by_cases h2 : i < ℓ + accPats.length
      · have hk : i - ℓ < accPats.length := by omega
        have hget : allG[i]'hi' = mintermLTFGate vars (accPats[i - ℓ]'hk) := by
          dsimp only [allG]
          rw [List.getElem_append_left (by rw [List.length_append, hlen_in, hlen_min]; exact h2),
            List.getElem_append_right (by rw [hlen_in]; omega)]
          simp [minGates, hlen_in]
        rw [hget]
        dsimp only [mintermLTFGate, TC0GateOp.valid]
        have hαlen := hacc_len_mem _ (List.getElem_mem hk)
        simp only [List.length_map, hαlen, decide_true, Bool.true_and, List.all_eq_true,
          decide_eq_true_eq]
        intro s hs; have := hvars s hs; omega
      · have hieq : i = ℓ + accPats.length := by rw [hlen_all] at hi; omega
        have hget : allG[i]'hi' = orGate := by
          dsimp only [allG]
          rw [List.getElem_append_right (by rw [List.length_append, hlen_in, hlen_min]; omega)]
          simp [hlen_in, hlen_min, hieq]
        rw [hget]
        simp only [orGate, tc0OrGate, TC0GateOp.valid, List.length_map, List.length_range,
          List.length_replicate, decide_true, Bool.true_and, List.all_map, List.all_eq_true,
          Function.comp_apply, List.mem_range, decide_eq_true_eq]
        intro j hj; omega
  · dsimp only [T, tc0TruthTableOnVars, TC0MultiCircuit.depth, tc0Depths]
    rw [List.foldl_append]
    have hpre := tc0Depths_append_minterms ℓ vars hvars accPats
    dsimp only [tc0Depths] at hpre
    rw [hpre, List.foldl_cons, List.foldl_nil]
    apply foldl_max_le_of_mem _ id 0 2 (Nat.zero_le 2)
    intro d hd; dsimp only [id]
    rcases List.mem_append.mp hd with hm | hm
    · rcases List.mem_append.mp hm with hm1 | hm2
      · rw [List.eq_of_mem_replicate hm1]; omega
      · rw [List.eq_of_mem_replicate hm2]; omega
    · rw [List.mem_singleton.mp hm]
      dsimp only [orGate, tc0OrGate, tc0GateDepth]
      have hfold : ((List.range accPats.length).map (ℓ + ·)).foldl
          (fun acc s => max acc ((List.replicate ℓ 0 ++ List.replicate accPats.length 1).getD s 0)) 0 ≤ 1 := by
        apply foldl_max_le_of_mem _ _ 0 1 (Nat.zero_le 1)
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
        have hj' : j < accPats.length := List.mem_range.mp hj
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_replicate]
        simp [hj']
      change 1 + ((List.range accPats.length).map (ℓ + ·)).foldl
        (fun acc s => max acc ((List.replicate ℓ 0 ++ List.replicate accPats.length 1).getD s 0)) 0 ≤ 2
      omega
  · dsimp only [T, tc0TruthTableOnVars, TC0MultiCircuit.wireCount]
    rw [List.foldl_append, List.foldl_append, tc0WireCount_foldl_shift, tc0WireCount_foldl_shift]
    have hin_wc : inGates.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 = ℓ := by
      dsimp only [inGates]
      suffices h : ∀ k : Nat,
          ((List.range k).map TC0GateOp.input).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 = k from h ℓ
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]; rfl
    have hmin_wc : minGates.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
        accPats.length * (1 + vars.length) := by
      dsimp only [minGates]
      suffices h : ∀ ps : List Word,
          (ps.map (mintermLTFGate vars)).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
            ps.length * (1 + vars.length) from h accPats
      intro ps; induction ps with
      | nil => simp
      | cons p ps ih =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, tc0WireCount_foldl_shift,
            ih, List.length_cons, Nat.succ_mul]
          dsimp only [mintermLTFGate, tc0GateFanIn]
          omega
    have hor_wc : ([orGate]).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
        1 + accPats.length := by
      simp [orGate, tc0OrGate, tc0GateFanIn]
    rw [hin_wc, hmin_wc, hor_wc]
    have hmul : accPats.length * (vars.length + 2) ≤ 2 ^ vars.length * (vars.length + 2) :=
      Nat.mul_le_mul_right _ hacc_le
    rw [Nat.mul_comm (2 ^ vars.length)] at hmul
    have hsum : accPats.length * (1 + vars.length) + (1 + accPats.length) =
        accPats.length * (vars.length + 2) + 1 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    omega
  · dsimp only [T, tc0TruthTableOnVars, TC0MultiCircuit.maxAbsWeight]
    apply maxAbsWeight_foldl_le 1 _ 0 (Nat.zero_le 1)
    intro g hg
    rcases List.mem_append.mp hg with hg12 | hg3
    · rcases List.mem_append.mp hg12 with hg1 | hg2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg1; trivial
      · obtain ⟨α, _, rfl⟩ := List.mem_map.mp hg2
        intro w hw
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw
        cases b <;> decide
    · rw [List.mem_singleton.mp hg3]
      intro w hw
      rw [List.eq_of_mem_replicate hw]; decide
  · let xw := finVecToWord x
    have hin_ev : tc0EvalGates xw inGates [] = xw := by
      have h1 : ∀ k : Nat, tc0EvalGates xw ((List.range k).map TC0GateOp.input) [] =
          (List.range k).map (lookup xw) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
            dsimp only [tc0EvalGates] at ih ⊢
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
              ih, List.map_append]; rfl
      rw [h1 ℓ]
      apply List.ext_getElem?
      intro j
      by_cases hj : j < ℓ
      · rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]
        dsimp only [xw, finVecToWord, lookup]
        rw [List.getElem?_map, getElem?_finRange_lt ℓ j hj, Option.map_some, Option.getD_some]
      · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by rw [finVecToWord_length]; omega)]
    have hmin_ev : tc0EvalGates xw minGates xw =
        xw ++ accPats.map (fun α => (mintermLTFGate vars α).eval xw xw) := by
      have hstab : ∀ g ∈ minGates, ∀ extra : Word, g.eval xw (xw ++ extra) = g.eval xw xw := by
        intro g hg extra
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hg
        dsimp only [mintermLTFGate, TC0GateOp.eval]
        rw [ltfWireSum_append_left xw extra vars _ (fun s hs => by rw [finVecToWord_length]; exact hvars s hs)]
      rw [tc0EvalGates_map_const_prev xw xw minGates hstab, List.map_map]
      rfl
    dsimp only [T, tc0TruthTableOnVars, TC0MultiCircuit.eval]
    have hfold : tc0EvalGates xw (inGates ++ minGates ++ [orGate]) [] =
        (xw ++ accPats.map (fun α => (mintermLTFGate vars α).eval xw xw)) ++
          [orGate.eval xw (xw ++ accPats.map (fun α => (mintermLTFGate vars α).eval xw xw))] := by
      dsimp only [tc0EvalGates] at hin_ev hmin_ev ⊢
      rw [List.foldl_append, List.foldl_append, hin_ev, hmin_ev, List.foldl_cons, List.foldl_nil]
    rw [hfold, List.map_singleton]
    congr 1
    have hlen_pre : (xw ++ accPats.map (fun α => (mintermLTFGate vars α).eval xw xw)).length =
        ℓ + accPats.length := by
      rw [List.length_append, finVecToWord_length, List.length_map]
    dsimp only [lookup]
    rw [List.getElem?_append_right (Nat.le_of_eq hlen_pre), hlen_pre, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    rw [tc0OrGate_eval]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨w, hw, hlu⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj' : j < accPats.length := List.mem_range.mp hj
      dsimp only [lookup] at hlu
      rw [List.getElem?_append_right (by rw [finVecToWord_length]; omega),
        finVecToWord_length, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some] at hlu
      let α := accPats[j]'hj'
      have hα_mem : α ∈ accPats := List.getElem_mem hj'
      have hα_len : α.length = vars.length := hacc_len_mem α hα_mem
      have hα_g : g (assignFromVars ℓ vars α) = true := (List.mem_filter.mp hα_mem).2
      rw [mintermLTFGate_eval xw xw vars α hα_len.symm] at hlu
      have hall := (mem_zip_all_iff vars α hα_len.symm _).mp hlu
      have hagree : ∀ k : Fin ℓ, k.val ∈ vars → assignFromVars ℓ vars α k = x k := by
        intro k hk
        obtain ⟨t, ht, hvt⟩ := List.mem_iff_getElem.mp hk
        have hidx : indexInList vars k.val = some t := by
          rw [← hvt]; exact indexInList_getElem_local vars hnd t ht
        dsimp only [assignFromVars]
        rw [hidx]
        dsimp only
        have hmatch := beq_iff_eq.mp (hall t ht)
        have hlu_x : lookup xw (vars[t]'ht) = x k := by
          rw [hvt]; exact lookup_finVecToWord x k
        rw [hlu_x] at hmatch
        have hαt : lookup α t = α[t]'(by omega) := by
          dsimp only [lookup]
          have ht_α : t < α.length := by omega
          rw [List.getElem?_eq_getElem ht_α, Option.getD_some]
        rw [hαt, hmatch]
      rw [← hlocal (assignFromVars ℓ vars α) x hagree, hα_g]
    · intro hgx
      let α_x : Word := vars.map fun v => if hv : v < ℓ then x ⟨v, hv⟩ else false
      have hαx_len : α_x.length = vars.length := by simp [α_x]
      have hagree_x : ∀ k : Fin ℓ, k.val ∈ vars → assignFromVars ℓ vars α_x k = x k := by
        intro k hk
        obtain ⟨t, ht, hvt⟩ := List.mem_iff_getElem.mp hk
        have hidx : indexInList vars k.val = some t := by
          rw [← hvt]; exact indexInList_getElem_local vars hnd t ht
        dsimp only [assignFromVars]
        rw [hidx]
        dsimp only [lookup, α_x]
        rw [List.getElem?_map, List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]
        simp only [hvt, k.isLt, ↓reduceDIte, Fin.eta]
      have hαx_mem : α_x ∈ accPats :=
        List.mem_filter.mpr ⟨(mem_wordsOfLen_iff vars.length α_x).mpr hαx_len,
          by rw [hlocal _ _ hagree_x, hgx]⟩
      obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hαx_mem
      refine ⟨ℓ + j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
      dsimp only [lookup]
      rw [List.getElem?_append_right (by rw [finVecToWord_length]; omega),
        finVecToWord_length, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hget_j,
        mintermLTFGate_eval xw xw vars α_x hαx_len.symm]
      rw [mem_zip_all_iff vars α_x hαx_len.symm]
      intro t ht
      have hvt : vars[t]'ht < ℓ := hvars _ (List.getElem_mem ht)
      have hlu_x : lookup xw (vars[t]'ht) = x ⟨vars[t]'ht, hvt⟩ := lookup_finVecToWord x ⟨_, hvt⟩
      have hαt : α_x[t]'(by omega) = x ⟨vars[t]'ht, hvt⟩ := by
        simp [α_x, hvt]
      rw [hlu_x, hαt, beq_self_eq_true]

/-! ## Section 3: Low-Depth `TC⁰` Nisan–Wigderson Reconstruction & `TC⁰`-`CAPP` Derandomization -/

/-- `f : (Fin ℓ → Bool) → Bool` is `(d_c, s_c, w_c, invBias)`-average-case hard for `TC⁰` if no
well-formed `ℓ`-input `TC0Circuit` of depth `≤ d_c`, size `≤ s_c`, and weight `≤ w_c` agrees with
`f` on at least `1/2 + 1 / invBias` of `{0,1}^ℓ`. -/
def IsAvgCaseHardTC0 (ℓ d_c s_c w_c invBias : Nat) (f : (Fin ℓ → Bool) → Bool) : Prop :=
  ∀ C : TC0Circuit, C.WellFormed → C.varCount = ℓ → C.depth ≤ d_c →
    C.gates.length ≤ s_c → C.maxAbsWeight ≤ w_c →
    ¬ (invBias * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * invBias * agreeCount ℓ (evalTC0Fin C) f)

/-- `G : (Fin d → Bool) → (Fin m → Bool)` fools every depth-`≤ d_c`, size-`≤ s_c`, weight-`≤ w_c`
`TC0Circuit` distinguisher to within strictly less than `1 / invEps`. -/
def FoolsTC0Circuits (d m : Nat) (G : (Fin d → Bool) → (Fin m → Bool))
    (d_c s_c w_c invEps : Nat) : Prop :=
  ∀ D : TC0Circuit, D.WellFormed → D.varCount = m → D.depth ≤ d_c →
    D.gates.length ≤ s_c → D.maxAbsWeight ≤ w_c →
    ¬ DistinguishesWithInvAdv d m G (evalTC0Fin D) invEps

/-- Builds the `m` precomputed `WireSrc` inputs for the `TC⁰` NW reconstruction circuit at index
`i`: coordinates `j < i` synthesize `x ↦ f (restrictBit (S j) (mergeSeed (S i) z₀ x))` via a
depth-2 unit-weight `tc0TruthTableOnVars` subcircuit; coordinates `j ≥ i` are constant `r₀ j`. -/
def buildNWTC0Inputs {m d ℓ : Nat} (S : Fin m → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool)
    (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    Nat → List TC0GateOp → List TC0GateOp × List WireSrc
  | 0, gs => (gs, [])
  | k + 1, gs =>
      let prev := buildNWTC0Inputs S f i r₀ z₀ k gs
      if hk : k < m then
        if k < i.val then
          let vars := overlapVarIndices (ℓ := ℓ) (S i) (S ⟨k, hk⟩)
          let gFun : (Fin ℓ → Bool) → Bool :=
            fun x => f (restrictBit (S ⟨k, hk⟩) (mergeSeed (S i) z₀ x))
          let T := tc0TruthTableOnVars ℓ vars gFun
          let app := appendTC0Subcircuit prev.1 T WireSrc.input
          (app.1, prev.2 ++ [.wire (app.2.headD 0)])
        else
          (prev.1, prev.2 ++ [.const (r₀ ⟨k, hk⟩)])
      else
        (prev.1, prev.2 ++ [.const false])

private theorem overlapVarIndices_nodup {d ℓ : Nat} (A B : Finset (Fin d)) :
    (overlapVarIndices (ℓ := ℓ) A B).Nodup := by
  dsimp only [overlapVarIndices]
  exact ((List.nodup_finRange ℓ).filter _).map fun _ _ h => Fin.ext h

private theorem overlapVarIndices_lt_local {d ℓ : Nat} (A B : Finset (Fin d)) :
    ∀ v ∈ overlapVarIndices (ℓ := ℓ) A B, v < ℓ := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  exact k.isLt

private theorem overlapVarIndices_length_le_local {d ℓ : Nat} {A B : Finset (Fin d)}
    (hA : A.card = ℓ) : (overlapVarIndices (ℓ := ℓ) A B).length ≤ (B ∩ A).card := by
  dsimp only [overlapVarIndices]
  rw [List.length_map, ← finsetElems_length (B ∩ A)]
  let elemsA := finsetElems A
  let flt := (List.finRange ℓ).filter (fun k =>
    match elemsA[k.val]? with
    | some p => decide (p ∈ B)
    | none => false)
  have hnd : flt.Nodup := (List.nodup_finRange ℓ).filter _
  let f : Fin ℓ → Fin d := fun k =>
    elemsA[k.val]'(by dsimp only [elemsA]; rw [finsetElems_length, hA]; exact k.isLt)
  apply nodup_length_le_of_inj_maps f hnd
  · intro k hk
    have hk_p := (List.mem_filter.mp hk).2
    have hk_lt : k.val < elemsA.length := by
      dsimp only [elemsA]; rw [finsetElems_length, hA]; exact k.isLt
    rw [List.getElem?_eq_getElem hk_lt] at hk_p
    have hfB : f k ∈ B := decide_eq_true_eq.mp hk_p
    have hfA : f k ∈ A := mem_finsetElems.mp (List.getElem_mem hk_lt)
    exact mem_finsetElems.mpr (Finset.mem_inter.mpr ⟨hfB, hfA⟩)
  · intro k₁ _ k₂ _ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff (finsetElems_nodup A)).mp heq)

private theorem restrictBit_mergeSeed_local_ct19 {d ℓ : Nat} {A B : Finset (Fin d)}
    (hA : A.card = ℓ) (z₀ : Fin d → Bool) {x₁ x₂ : Fin ℓ → Bool}
    (hagree : ∀ k : Fin ℓ, k.val ∈ overlapVarIndices (ℓ := ℓ) A B → x₁ k = x₂ k) :
    restrictBit (ℓ := ℓ) B (mergeSeed A z₀ x₁) = restrictBit (ℓ := ℓ) B (mergeSeed A z₀ x₂) := by
  funext q
  dsimp only [restrictBit]
  let elemsB := finsetElems B
  cases hB : elemsB[q.val]? with
  | none => rfl
  | some p =>
      have hpB : p ∈ B := by
        by_cases hlt : q.val < elemsB.length
        · rw [List.getElem?_eq_getElem hlt] at hB
          exact mem_finsetElems.mp (Option.some.inj hB ▸ List.getElem_mem hlt)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hB; cases hB
      dsimp only [mergeSeed]
      let elemsA := finsetElems A
      cases hidx : indexInList elemsA p with
      | none => rfl
      | some k =>
          obtain ⟨hk_lt, hp_eqA⟩ := indexInList_some_local elemsA p k hidx
          have hk : k < ℓ := by
            dsimp only [elemsA] at hk_lt; rw [finsetElems_length, hA] at hk_lt; exact hk_lt
          simp only [hk, ↓reduceDIte]
          apply hagree ⟨k, hk⟩
          refine List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
          change (match elemsA[k]? with | some p => decide (p ∈ B) | none => false) = true
          rw [List.getElem?_eq_getElem hk_lt, hp_eqA]
          exact decide_eq_true hpB

private theorem buildNWTC0Inputs_spec {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    ∀ k : Nat, k ≤ m →
      let res := buildNWTC0Inputs S f i r₀ z₀ k []
      res.2.length = k ∧
      res.1.length ≤ k * (2 * ℓ + 2 ^ a + 1) ∧
      (∀ idx : Fin res.1.length, (res.1[idx.val]).valid ℓ idx.val = true) ∧
      (∀ s ∈ res.2, s.valid ℓ res.1.length ∧
        match s with | .wire w => w < res.1.length | _ => True) ∧
      (∀ u ∈ tc0Depths res.1, u ≤ 2) ∧
      (TC0MultiCircuit.mk 0 res.1 []).maxAbsWeight ≤ 1 ∧
      (TC0MultiCircuit.mk 0 res.1 []).wireCount ≤ k * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2) ∧
      ∀ (j : Fin m), j.val < k → ∀ (x : Fin ℓ → Bool),
        (res.2.getD j.val (.const false)).eval (finVecToWord x)
            (tc0EvalGates (finVecToWord x) res.1 []) =
          if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨rfl, Nat.zero_le _, (fun idx => absurd idx.isLt (Nat.not_lt_zero _)),
        (fun _ h => by cases h), (fun _ h => by cases h), Nat.zero_le 1, Nat.zero_le _,
        (fun _ hj => absurd hj (Nat.not_lt_zero _))⟩
  | succ k ih =>
      intro hkm
      have hk : k < m := Nat.lt_of_succ_le hkm
      let P : List TC0GateOp × List WireSrc → Prop := fun res =>
        res.2.length = k + 1 ∧
        res.1.length ≤ (k + 1) * (2 * ℓ + 2 ^ a + 1) ∧
        (∀ idx : Fin res.1.length, (res.1[idx.val]).valid ℓ idx.val = true) ∧
        (∀ s ∈ res.2, s.valid ℓ res.1.length ∧
          match s with | .wire w => w < res.1.length | _ => True) ∧
        (∀ u ∈ tc0Depths res.1, u ≤ 2) ∧
        (TC0MultiCircuit.mk 0 res.1 []).maxAbsWeight ≤ 1 ∧
        (TC0MultiCircuit.mk 0 res.1 []).wireCount ≤ (k + 1) * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2) ∧
        ∀ (j : Fin m), j.val < k + 1 → ∀ (x : Fin ℓ → Bool),
          (res.2.getD j.val (.const false)).eval (finVecToWord x)
              (tc0EvalGates (finVecToWord x) res.1 []) =
            if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j
      change P (buildNWTC0Inputs S f i r₀ z₀ (k + 1) [])
      set prev := buildNWTC0Inputs S f i r₀ z₀ k []
      have hprev := ih (Nat.le_of_succ_le hkm)
      change prev.2.length = k ∧
        prev.1.length ≤ k * (2 * ℓ + 2 ^ a + 1) ∧
        (∀ idx : Fin prev.1.length, (prev.1[idx.val]).valid ℓ idx.val = true) ∧
        (∀ s ∈ prev.2, s.valid ℓ prev.1.length ∧
          match s with | .wire w => w < prev.1.length | _ => True) ∧
        (∀ u ∈ tc0Depths prev.1, u ≤ 2) ∧
        (TC0MultiCircuit.mk 0 prev.1 []).maxAbsWeight ≤ 1 ∧
        (TC0MultiCircuit.mk 0 prev.1 []).wireCount ≤ k * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2) ∧
        ∀ (j : Fin m), j.val < k → ∀ (x : Fin ℓ → Bool),
          (prev.2.getD j.val (.const false)).eval (finVecToWord x)
              (tc0EvalGates (finVecToWord x) prev.1 []) =
            if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j at hprev
      obtain ⟨hplen, hpsz, hpwf, hpval, hpdep, hpwt, hpwc, hpev⟩ := hprev
      by_cases hki : k < i.val
      · set vars := overlapVarIndices (ℓ := ℓ) (S i) (S ⟨k, hk⟩)
        set gFun : (Fin ℓ → Bool) → Bool :=
          fun x => f (restrictBit (S ⟨k, hk⟩) (mergeSeed (S i) z₀ x))
        have hloc : ∀ x₁ x₂ : Fin ℓ → Bool,
            (∀ t : Fin ℓ, t.val ∈ vars → x₁ t = x₂ t) → gFun x₁ = gFun x₂ := fun x₁ x₂ hag =>
          congrArg f (restrictBit_mergeSeed_local_ct19 (hDes.1 i) z₀ hag)
        have hT := tc0TruthTableOnVars_spec ℓ vars (overlapVarIndices_nodup _ _)
          (overlapVarIndices_lt_local _ _) gFun hloc
        set T := tc0TruthTableOnVars ℓ vars gFun
        have hne : (⟨k, hk⟩ : Fin m) ≠ i := fun h => by
          have hv : k = i.val := congrArg Fin.val h; omega
        have hvars_le : vars.length ≤ a :=
          Nat.le_trans (overlapVarIndices_length_le_local (hDes.1 i)) (hDes.2 ⟨k, hk⟩ i hne)
        have hpow_le : 2 ^ vars.length ≤ 2 ^ a := Nat.pow_le_pow_right Nat.zero_lt_two hvars_le
        have hval := appendTC0Subcircuit_valid ℓ prev.1 T WireSrc.input hpwf hT.1
          (fun j hj => by rw [hT.2.1] at hj; exact hj)
        have hT_d : T.depth ≤ 2 := hT.2.2.2.1
        have hdep := appendTC0Subcircuit_depths 0 0 2 prev.1 T WireSrc.input
          (Nat.zero_le _) (fun _ hw => absurd hw (Nat.not_lt_zero _)) hpdep
          (by omega) (fun _ _ => trivial)
        have hbd := appendTC0Subcircuit_bounds prev.1 T WireSrc.input
        set app := appendTC0Subcircuit prev.1 T WireSrc.input
        have hstep : buildNWTC0Inputs S f i r₀ z₀ (k + 1) [] =
            (app.1, prev.2 ++ [WireSrc.wire (app.2.headD 0)]) := by
          simp only [buildNWTC0Inputs, hk, ↓reduceDIte, hki, ↓reduceIte]; rfl
        rw [hstep]
        dsimp only [P]
        have hout_lt : app.2.headD 0 < app.1.length := by
          cases ho : app.2 with
          | nil => have hl := hval.2.2.2; rw [ho, hT.2.2.1] at hl; simp at hl
          | cons o _ =>
              simp only [List.headD_cons]
              exact hval.1 o (by rw [ho]; exact List.mem_cons_self)
        have hlen_ge : prev.1.length ≤ app.1.length := by
          have h1 : app.1.length = prev.1.length + T.varCount + T.gates.length := hval.2.2.1
          omega
        refine ⟨by rw [List.length_append, List.length_singleton, hplen], ?_, hval.2.1, ?_,
          hdep.2, ?_, ?_, ?_⟩
        · have h1 : app.1.length = prev.1.length + ℓ + T.gates.length := by
            have hv := hval.2.2.1; rw [hT.2.1] at hv; exact hv
          have h2 : T.gates.length ≤ ℓ + 2 ^ a + 1 :=
            Nat.le_trans hT.2.2.2.2.1 (by omega)
          change app.1.length ≤ (k + 1) * (2 * ℓ + 2 ^ a + 1)
          rw [Nat.succ_mul]; omega
        · intro s hs
          rcases List.mem_append.mp hs with hs1 | hs2
          · obtain ⟨hv1, hw1⟩ := hpval s hs1
            cases s with
            | const _ => exact ⟨trivial, trivial⟩
            | input idx => exact ⟨hv1, trivial⟩
            | wire w => exact ⟨Nat.lt_of_lt_of_le hv1 hlen_ge, Nat.lt_of_lt_of_le hw1 hlen_ge⟩
          · rw [List.mem_singleton.mp hs2]; exact ⟨hout_lt, hout_lt⟩
        · have h1 : (TC0MultiCircuit.mk 0 app.1 []).maxAbsWeight =
              (TC0MultiCircuit.mk 0 app.1 app.2).maxAbsWeight := rfl
          rw [h1, hbd.1]
          exact Nat.max_le.mpr ⟨hpwt, hT.2.2.2.2.2.2.1⟩
        · have h1 : (TC0MultiCircuit.mk 0 app.1 []).wireCount =
              (TC0MultiCircuit.mk 0 app.1 app.2).wireCount := rfl
          change (TC0MultiCircuit.mk 0 app.1 []).wireCount ≤
            (k + 1) * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2)
          rw [h1]
          have h2 : (TC0MultiCircuit.mk 0 app.1 app.2).wireCount ≤
              (TC0MultiCircuit.mk 0 prev.1 []).wireCount + 2 * ℓ + 2 * T.wireCount := by
            have hb := hbd.2; rw [hT.2.1] at hb; exact hb
          have htwc : T.wireCount ≤ ℓ + (a + 2) * 2 ^ a + 1 := by
            have hmul : (vars.length + 2) * 2 ^ vars.length ≤ (a + 2) * 2 ^ a :=
              Nat.mul_le_mul (by omega) hpow_le
            have hT_wc : T.wireCount ≤ ℓ + (vars.length + 2) * 2 ^ vars.length + 1 :=
              hT.2.2.2.2.2.1
            omega
          have h2a : 2 * ((a + 2) * 2 ^ a) = 2 * (a + 2) * 2 ^ a :=
            (Nat.mul_assoc 2 (a + 2) (2 ^ a)).symm
          rw [Nat.succ_mul]; omega
        · intro j hj x
          have hev_app := appendTC0Subcircuit_eval prev.1 T WireSrc.input hT.1
            (fun _ _ => trivial) (finVecToWord x)
          by_cases hjk : j.val < k
          · have hlt_p : j.val < prev.2.length := by omega
            have hget : (prev.2 ++ [WireSrc.wire (app.2.headD 0)]).getD j.val (.const false) =
                prev.2.getD j.val (.const false) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hlt_p]
            rw [hget]
            have hmem_p : prev.2.getD j.val (.const false) ∈ prev.2 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_p, Option.getD_some]
              exact List.getElem_mem hlt_p
            have hpres : (prev.2.getD j.val (.const false)).eval (finVecToWord x)
                (tc0EvalGates (finVecToWord x) app.1 []) =
                (prev.2.getD j.val (.const false)).eval (finVecToWord x)
                  (tc0EvalGates (finVecToWord x) prev.1 []) := by
              have hw := (hpval _ hmem_p).2
              cases hsrc : prev.2.getD j.val (.const false) with
              | const _ | input _ => rfl
              | wire w =>
                  rw [hsrc] at hw
                  exact hev_app.1 w hw
            rw [hpres]
            exact hpev j hjk x
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            subst hjeq
            have hget : (prev.2 ++ [WireSrc.wire (app.2.headD 0)]).getD k (.const false) =
                .wire (app.2.headD 0) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hplen),
                hplen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            dsimp only [WireSrc.eval]
            have hhead : lookup (tc0EvalGates (finVecToWord x) app.1 []) (app.2.headD 0) =
                lookup (app.2.map (lookup (tc0EvalGates (finVecToWord x) app.1 []))) 0 := by
              cases ho : app.2 with
              | nil => have hl := hval.2.2.2; rw [ho, hT.2.2.1] at hl; simp at hl
              | cons o _ => rfl
            rw [hhead, hev_app.2]
            have hin_id : evalWireSrcWord (finVecToWord x)
                (tc0EvalGates (finVecToWord x) prev.1 []) T.varCount WireSrc.input =
                finVecToWord x := by
              rw [hT.2.1]
              apply List.ext_getElem?
              intro t
              by_cases ht : t < ℓ
              · dsimp only [evalWireSrcWord, WireSrc.eval]
                rw [List.getElem?_map, List.getElem?_range ht, Option.map_some,
                  lookup_finVecToWord x ⟨t, ht⟩]
                simp [finVecToWord, ht]
              · dsimp only [evalWireSrcWord]
                rw [List.getElem?_eq_none (by simp; omega),
                  List.getElem?_eq_none (by rw [finVecToWord_length]; omega)]
            rw [hin_id, hT.2.2.2.2.2.2.2 x]
            simp only [lookup, List.getElem?_cons_zero, Option.getD_some, hki, ↓reduceIte,
              gFun, nwGen]
      · have hstep : buildNWTC0Inputs S f i r₀ z₀ (k + 1) [] =
            (prev.1, prev.2 ++ [WireSrc.const (r₀ ⟨k, hk⟩)]) := by
          simp only [buildNWTC0Inputs, hk, ↓reduceDIte, hki, ↓reduceIte]; rfl
        rw [hstep]
        dsimp only [P]
        refine ⟨by rw [List.length_append, List.length_singleton, hplen],
          Nat.le_trans hpsz (Nat.mul_le_mul_right _ (Nat.le_succ k)), hpwf, ?_, hpdep,
          hpwt, Nat.le_trans hpwc (Nat.mul_le_mul_right _ (Nat.le_succ k)), ?_⟩
        · intro s hs
          rcases List.mem_append.mp hs with hs1 | hs2
          · exact hpval s hs1
          · rw [List.mem_singleton.mp hs2]; exact ⟨trivial, trivial⟩
        · intro j hj x
          by_cases hjk : j.val < k
          · have hlt_p : j.val < prev.2.length := by omega
            have hget : (prev.2 ++ [WireSrc.const (r₀ ⟨k, hk⟩)]).getD j.val (.const false) =
                prev.2.getD j.val (.const false) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hlt_p]
            rw [hget]
            exact hpev j hjk x
          · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            subst hjeq
            have hget : (prev.2 ++ [WireSrc.const (r₀ ⟨k, hk⟩)]).getD k (.const false) =
                WireSrc.const (r₀ ⟨k, hk⟩) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hplen),
                hplen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hget]
            simp only [WireSrc.eval, hki, ↓reduceIte]

/-- **Explicit Low-Depth `TC⁰` Nisan–Wigderson Reconstruction Circuit (`nwTC0ReconstructionCircuit`):**
Given a design `S`, function `f`, `TC0Circuit` distinguisher `D`, polarity `flip`, index `i`,
suffix `r₀`, and fixed outside-`S i` seed bits `z₀`, constructs an `ℓ`-input `TC0Circuit` of depth
`≤ D.depth + 2` computing `x ↦ nextBitPred (evalTC0Fin D) flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x))`. -/
def nwTC0ReconstructionCircuit {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (D : TC0Circuit) (flip : Bool) (i : Fin m)
    (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) : TC0Circuit :=
  let built := buildNWTC0Inputs S f i r₀ z₀ m []
  let app := appendTC0Subcircuit built.1 (TC0Circuit.toMulti D)
    (fun j => built.2.getD j (.const false))
  let outW := app.2.headD 0
  if xor flip (!(r₀ i)) then
    ⟨ℓ, app.1 ++ [.neg outW], app.1.length⟩
  else
    ⟨ℓ, app.1, outW⟩

/-- **Exact Depth, Size, Wire, Weight, & Semantic Specification of `nwTC0ReconstructionCircuit`:**
Reconstructs Yao's next-bit predictor as a well-formed `ℓ`-input `TC0Circuit` with depth
`≤ D.depth + 2`, size `≤ D.gates.length + m * (2 * ℓ + 2 ^ a + 2) + 1`, wire count
`≤ 2 * tc0WireCount D + m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 4) + 2`, and weight
`≤ max D.maxAbsWeight 1`. -/
theorem nwTC0ReconstructionCircuit_spec {m d ℓ a : Nat} {S : Fin m → Finset (Fin d)}
    (hDes : IsNWDesign m d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    {D : TC0Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (flip : Bool) (i : Fin m) (r₀ : Fin m → Bool) (z₀ : Fin d → Bool) :
    let C := nwTC0ReconstructionCircuit S f D flip i r₀ z₀
    C.WellFormed ∧
    C.varCount = ℓ ∧
    C.depth ≤ D.depth + 2 ∧
    C.gates.length ≤ D.gates.length + m * (2 * ℓ + 2 ^ a + 2) + 1 ∧
    tc0WireCount C ≤ 2 * tc0WireCount D + m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 4) + 2 ∧
    C.maxAbsWeight ≤ max D.maxAbsWeight 1 ∧
    ∀ x : Fin ℓ → Bool,
      evalTC0Fin C x = nextBitPred (evalTC0Fin D) flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x)) := by
  intro C
  dsimp only [C, nwTC0ReconstructionCircuit]
  set built := buildNWTC0Inputs S f i r₀ z₀ m []
  have hbuilt := buildNWTC0Inputs_spec hDes f i r₀ z₀ m (Nat.le_refl m)
  change built.2.length = m ∧
    built.1.length ≤ m * (2 * ℓ + 2 ^ a + 1) ∧
    (∀ idx : Fin built.1.length, (built.1[idx.val]).valid ℓ idx.val = true) ∧
    (∀ s ∈ built.2, s.valid ℓ built.1.length ∧
      match s with | .wire w => w < built.1.length | _ => True) ∧
    (∀ u ∈ tc0Depths built.1, u ≤ 2) ∧
    (TC0MultiCircuit.mk 0 built.1 []).maxAbsWeight ≤ 1 ∧
    (TC0MultiCircuit.mk 0 built.1 []).wireCount ≤ m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2) ∧
    ∀ (j : Fin m), j.val < m → ∀ (x : Fin ℓ → Bool),
      (built.2.getD j.val (.const false)).eval (finVecToWord x)
          (tc0EvalGates (finVecToWord x) built.1 []) =
        if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j at hbuilt
  obtain ⟨hblen, hbsz, hbwf, hbval, hbdep, hbwt, hbwc, hbev⟩ := hbuilt
  have hDm := toMultiTC0_spec D hDwf
  set inp : Nat → WireSrc := fun j => built.2.getD j (.const false)
  have hinp_mem : ∀ j < m, inp j ∈ built.2 := fun j hj => by
    have hj' : j < built.2.length := by omega
    dsimp only [inp]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact List.getElem_mem hj'
  have hinp_v : ∀ j < (TC0Circuit.toMulti D).varCount, (inp j).valid ℓ built.1.length := by
    intro j hj; rw [hDm.2.1, hDvc] at hj; exact (hbval _ (hinp_mem j hj)).1
  have hinp_w : ∀ j < (TC0Circuit.toMulti D).varCount,
      match inp j with | .wire w => w < built.1.length | _ => True := by
    intro j hj; rw [hDm.2.1, hDvc] at hj; exact (hbval _ (hinp_mem j hj)).2
  have hval := appendTC0Subcircuit_valid ℓ built.1 (TC0Circuit.toMulti D) inp hbwf hDm.1 hinp_v
  have hdep := appendTC0Subcircuit_depths built.1.length 2 (D.depth + 2) built.1
    (TC0Circuit.toMulti D) inp (Nat.le_refl _)
    (fun w hw => by
      have hdl := tc0Depths_length built.1
      have hw' : w < (tc0Depths built.1).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
      exact hbdep _ (List.getElem_mem hw'))
    (fun u hu => Nat.le_trans (hbdep u hu) (by omega))
    (by rw [hDm.2.2.2.1]; omega) hinp_w
  have hbd := appendTC0Subcircuit_bounds built.1 (TC0Circuit.toMulti D) inp
  set app := appendTC0Subcircuit built.1 (TC0Circuit.toMulti D) inp
  set outW := app.2.headD 0
  have hout_lt : outW < app.1.length := by
    cases ho : app.2 with
    | nil => have hl := hval.2.2.2; rw [ho, hDm.2.2.1] at hl; simp at hl
    | cons o _ =>
        dsimp only [outW]; rw [ho, List.headD_cons]
        exact hval.1 o (by rw [ho]; exact List.mem_cons_self)
  have happ_sz : app.1.length ≤ D.gates.length + m * (2 * ℓ + 2 ^ a + 2) := by
    have h1 : app.1.length = built.1.length + m + D.gates.length := by
      have hv := hval.2.2.1
      rw [hDm.2.1, hDvc] at hv
      simpa [app, TC0Circuit.toMulti] using hv
    have hmul : m * (2 * ℓ + 2 ^ a + 1) + m = m * (2 * ℓ + 2 ^ a + 2) := by
      conv_rhs => rw [show 2 * ℓ + 2 ^ a + 2 = (2 * ℓ + 2 ^ a + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  have happ_wc : (TC0MultiCircuit.mk 0 app.1 []).wireCount ≤
      2 * tc0WireCount D + m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 4) := by
    have h1 : (TC0MultiCircuit.mk 0 app.1 []).wireCount =
        (TC0MultiCircuit.mk 0 app.1 app.2).wireCount := rfl
    rw [h1]
    have h2 : (TC0MultiCircuit.mk 0 app.1 app.2).wireCount ≤
        (TC0MultiCircuit.mk 0 built.1 []).wireCount + 2 * m + 2 * tc0WireCount D := by
      have hb := hbd.2
      rw [hDm.2.1, hDvc, hDm.2.2.2.2.2.1] at hb
      simpa [app] using hb
    have hmul : m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2) + 2 * m =
        m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 4) := by
      conv_rhs =>
        rw [show 4 * ℓ + 2 * (a + 2) * 2 ^ a + 4 = (4 * ℓ + 2 * (a + 2) * 2 ^ a + 2) + 2 by omega,
          Nat.mul_add, Nat.mul_comm m 2]
    omega
  have happ_wt : (TC0MultiCircuit.mk 0 app.1 []).maxAbsWeight ≤ max D.maxAbsWeight 1 := by
    have h1 : (TC0MultiCircuit.mk 0 app.1 []).maxAbsWeight =
        (TC0MultiCircuit.mk 0 app.1 app.2).maxAbsWeight := rfl
    rw [h1, hbd.1, hDm.2.2.2.2.2.2.1]
    exact Nat.max_le.mpr ⟨Nat.le_trans hbwt (Nat.le_max_right _ _), Nat.le_max_left _ _⟩
  have happ_eval : ∀ x : Fin ℓ → Bool,
      lookup (tc0EvalGates (finVecToWord x) app.1 []) outW =
        evalTC0Fin D (fun j => if j.val < i.val then nwGen S f (mergeSeed (S i) z₀ x) j else r₀ j) := by
    intro x
    have hev := (appendTC0Subcircuit_eval built.1 (TC0Circuit.toMulti D) inp hDm.1 hinp_w
      (finVecToWord x)).2
    have hhead : lookup (tc0EvalGates (finVecToWord x) app.1 []) outW =
        lookup (app.2.map (lookup (tc0EvalGates (finVecToWord x) app.1 []))) 0 := by
      cases ho : app.2 with
      | nil => have hl := hval.2.2.2; rw [ho, hDm.2.2.1] at hl; simp at hl
      | cons o _ => dsimp only [outW]; rw [ho]; rfl
    rw [hhead, hev, hDm.2.2.2.2.2.2.2, hDm.2.1, hDvc]
    dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some, evalTC0Fin]
    congr 1
    apply List.ext_getElem?
    intro j
    by_cases hj : j < m
    · dsimp only [evalWireSrcWord, finVecToWord]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        List.getElem?_map, getElem?_finRange_lt m j hj, Option.map_some]
      exact congrArg some (hbev ⟨j, hj⟩ hj x)
    · dsimp only [evalWireSrcWord, finVecToWord]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hbool_t : ∀ a b c : Bool, xor b (!c) = true → (!a) = (if xor a b then c else !c) := by decide
  have hbool_f : ∀ a b c : Bool, xor b (!c) = false → a = (if xor a b then c else !c) := by decide
  change (if xor flip (!(r₀ i)) then
      TC0Circuit.mk ℓ (app.1 ++ [.neg outW]) app.1.length
    else
      TC0Circuit.mk ℓ app.1 outW).WellFormed ∧ _
  split_ifs with hneg
  · refine ⟨⟨by simp, fun ⟨idx, hidx⟩ => ?_⟩, rfl, ?_, ?_, ?_, ?_, fun x => ?_⟩
    · by_cases hlt : idx < app.1.length
      · rw [List.getElem_append_left hlt]; exact hval.2.1 ⟨idx, hlt⟩
      · have hieq : idx = app.1.length := by simp at hidx; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        simp [hieq, TC0GateOp.valid, hout_lt]
    · dsimp only [TC0Circuit.depth, tc0Depths]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      apply foldl_max_le_of_mem _ id 0 (D.depth + 2) (Nat.zero_le _)
      intro u hu; dsimp only [id]
      rcases List.mem_append.mp hu with hu1 | hu2
      · exact hdep.2 u hu1
      · rw [List.mem_singleton.mp hu2]
        dsimp only [tc0GateDepth]
        have hdl := tc0Depths_length app.1
        have hout' : outW < (tc0Depths app.1).length := by omega
        change (tc0Depths app.1).getD outW 0 ≤ D.depth + 2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hout', Option.getD_some]
        exact hdep.2 _ (List.getElem_mem hout')
    · change (app.1 ++ [TC0GateOp.neg outW]).length ≤ _
      rw [List.length_append, List.length_singleton]; omega
    · have hwc_neg : tc0WireCount ⟨ℓ, app.1 ++ [.neg outW], app.1.length⟩ =
          (TC0MultiCircuit.mk 0 app.1 []).wireCount + 2 := by
        dsimp only [tc0WireCount, TC0MultiCircuit.wireCount]
        rw [List.foldl_append, tc0WireCount_foldl_shift]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, tc0GateFanIn]
      rw [hwc_neg]; omega
    · dsimp only [TC0Circuit.maxAbsWeight]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact happ_wt
    · dsimp only [evalTC0Fin, TC0Circuit.eval, tc0EvalGates]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hlen_ev : (tc0EvalGates (finVecToWord x) app.1 []).length = app.1.length := by
        dsimp only [tc0EvalGates]
        suffices h : ∀ (gs : List TC0GateOp) (p : Word),
            (gs.foldl (fun acc g => acc ++ [g.eval (finVecToWord x) acc]) p).length =
              p.length + gs.length by simpa using h app.1 []
        intro gs; induction gs with
        | nil => intro _; simp
        | cons g gs ih => intro p; rw [List.foldl_cons, ih]; simp; omega
      change lookup (tc0EvalGates (finVecToWord x) app.1 [] ++
          [(TC0GateOp.neg outW).eval (finVecToWord x)
            (tc0EvalGates (finVecToWord x) app.1 [])]) app.1.length = _
      dsimp only [lookup]
      rw [List.getElem?_append_right (Nat.le_of_eq hlen_ev), hlen_ev, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      dsimp only [TC0GateOp.eval]
      rw [happ_eval x]
      dsimp only [nextBitPred]
      exact hbool_t _ flip (r₀ i) hneg
  · refine ⟨⟨hout_lt, hval.2.1⟩, rfl, ?_, Nat.le_trans happ_sz (Nat.le_succ _),
      by change (TC0MultiCircuit.mk 0 app.1 []).wireCount ≤ _; omega, happ_wt, fun x => ?_⟩
    · exact foldl_max_le_of_mem _ id 0 (D.depth + 2) (Nat.zero_le _) hdep.2
    · dsimp only [evalTC0Fin, TC0Circuit.eval]
      rw [happ_eval x]
      dsimp only [nextBitPred]
      exact hbool_f _ flip (r₀ i) (Bool.eq_false_iff.mpr hneg)

private theorem swapSlice_count_eq_ct19 {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (Q : (Fin d → Bool) → Bool) :
    ((allFinVecs d).map fun z_out =>
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum =
    2 ^ ℓ * ((allFinVecs d).filter Q).length := by
  let pairs : List ((Fin d → Bool) × (Fin ℓ → Bool)) :=
    (allFinVecs d).flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    refine List.nodup_flatMap.mpr ⟨fun z _ =>
      (allFinVecs_nodup ℓ).map (fun x₁ x₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (allFinVecs_nodup d).pairwise_of_forall_ne ?_
    intro z₁ _ z₂ _ hne p hp₁ hp₂
    obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨x₂, _, h2⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj h2).1.symm
  have hpairs_mem : ∀ p : (Fin d → Bool) × (Fin ℓ → Bool), p ∈ pairs := by
    rintro ⟨z, x⟩
    exact List.mem_flatMap.mpr ⟨z, mem_allFinVecs d z, List.mem_map.mpr ⟨x, mem_allFinVecs ℓ x, rfl⟩⟩
  let σ : (Fin d → Bool) × (Fin ℓ → Bool) → (Fin d → Bool) × (Fin ℓ → Bool) :=
    fun p => (mergeSeed A p.1 p.2, restrictBit A p.1)
  have hσ_inv : ∀ p, σ (σ p) = p := by
    rintro ⟨z, x⟩
    exact Prod.ext (mergeSeed_restrictBit_inv hA z x) (restrictBit_mergeSeed hA z x)
  have hflat_filter : ∀ (xs : List (Fin d → Bool)) (P : (Fin d → Bool) × (Fin ℓ → Bool) → Bool),
      ((xs.flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)).filter P).length =
      (xs.map fun z => ((allFinVecs ℓ).filter (fun x => P (z, x))).length).sum := by
    intro xs P
    induction xs with
    | nil => simp
    | cons z zs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
          List.sum_cons, ih]
        apply congrArg (· + _); rw [List.filter_map, List.length_map]; rfl
  have hinv := filter_length_involution hpairs_nodup hpairs_mem σ hσ_inv (fun p => Q p.1)
  have hlhs : (pairs.filter (fun p => Q (σ p).1)).length =
      ((allFinVecs d).map fun z_out =>
        ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum :=
    hflat_filter (allFinVecs d) (fun p => Q (mergeSeed A p.1 p.2))
  have hrhs : (pairs.filter (fun p => Q p.1)).length =
      2 ^ ℓ * ((allFinVecs d).filter Q).length := by
    rw [hflat_filter (allFinVecs d) (fun p => Q p.1)]
    have hstep : ∀ z : Fin d → Bool,
        ((allFinVecs ℓ).filter (fun _ => Q z)).length = if Q z then 2 ^ ℓ else 0 := fun z => by
      cases Q z <;> simp [allFinVecs_length]
    simp only [hstep]
    have hsum_ite : ∀ (xs : List (Fin d → Bool)),
        (xs.map fun z => if Q z then 2 ^ ℓ else 0).sum = (xs.filter Q).length * 2 ^ ℓ := by
      intro xs; induction xs with
      | nil => simp
      | cons z zs ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          cases Q z <;> simp [Nat.add_mul, Nat.add_comm]
    rw [hsum_ite, Nat.mul_comm]
  rw [← hlhs, hinv, hrhs]

/-- **Low-Depth `TC⁰` Nisan–Wigderson Reconstruction Theorem (`ct19_nw_tc0_distinguisher_to_approximator`):**
If `S` is an `(ℓ, a)`-design (`1 ≤ m`) and a well-formed `m`-input `TC0Circuit` `D` distinguishes
`nwGen S f (U_d)` from `U_m` with advantage at least `1 / invEps`, then there exists a well-formed
`ℓ`-input `TC0Circuit` `C` of depth `≤ D.depth + 2`, size `≤ D.gates.length + m * (2 * ℓ + 2 ^ a + 2) + 1`,
wire count `≤ 2 * tc0WireCount D + m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 4) + 2`, and weight
`≤ max D.maxAbsWeight 1` agreeing with `f` on at least `1/2 + 1 / (invEps * m)` of `{0,1}^ℓ`. -/
theorem ct19_nw_tc0_distinguisher_to_approximator {m d ℓ a invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) {D : TC0Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (hDist : DistinguishesWithInvAdv d m (nwGen S f) (evalTC0Fin D) invEps) :
    ∃ C : TC0Circuit,
      C.WellFormed ∧
      C.varCount = ℓ ∧
      C.depth ≤ D.depth + 2 ∧
      C.gates.length ≤ D.gates.length + m * (2 * ℓ + 2 ^ a + 2) + 1 ∧
      tc0WireCount C ≤ 2 * tc0WireCount D + m * (4 * ℓ + 2 * (a + 2) * 2 ^ a + 4) + 2 ∧
      C.maxAbsWeight ≤ max D.maxAbsWeight 1 ∧
      (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (invEps * m) * agreeCount ℓ (evalTC0Fin C) f := by
  obtain ⟨i, flip, r₀, hpred⟩ := distinguisher_to_nextBit_predictor hm (nwGen S f) (evalTC0Fin D)
  let Q : (Fin d → Bool) → Bool :=
    fun z => nextBitPred (evalTC0Fin D) flip i r₀ (nwGen S f z) == nwGen S f z i
  have hne_d : allFinVecs d ≠ [] := by
    intro hnil
    have h := congrArg List.length hnil
    rw [allFinVecs_length, List.length_nil] at h
    have := Nat.one_le_two_pow (n := d)
    omega
  obtain ⟨z₀, _, hz₀⟩ := exists_mem_nat_mul_ge_sum (allFinVecs d) hne_d
    (fun z_out => ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z_out x))).length)
  rw [swapSlice_count_eq_ct19 (hDes.1 i) Q, allFinVecs_length] at hz₀
  obtain ⟨hCwf, hCvc, hCdep, hCsz, hCwc, hCwt, hCeval⟩ :=
    nwTC0ReconstructionCircuit_spec hDes f hDwf hDvc flip i r₀ z₀
  let C := nwTC0ReconstructionCircuit S f D flip i r₀ z₀
  refine ⟨C, hCwf, hCvc, hCdep, hCsz, hCwc, hCwt, ?_⟩
  have hagree_eq : agreeCount ℓ (evalTC0Fin C) f =
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length := by
    dsimp only [agreeCount, Q]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    rw [hCeval x]; dsimp only [nwGen]; rw [restrictBit_mergeSeed (hDes.1 i) z₀ x]
  rw [hagree_eq]
  dsimp only [DistinguishesWithInvAdv] at hDist
  have hpow_pos : 0 < 2 ^ d * 2 ^ m := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos m)
  have hstep1 : invEps * m * 2 ^ d * 2 ^ m + 2 * (2 ^ d * 2 ^ m) ≤
      2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length := by
    have h1 := Nat.mul_le_mul_left invEps hpred
    have h2 := Nat.mul_le_mul_left 2 hDist
    dsimp only [Q]; rw [Nat.mul_add] at h1; simp only [Nat.mul_assoc] at h1 h2 ⊢
    rw [Nat.mul_left_comm invEps 2, Nat.mul_left_comm invEps 2] at h1; omega
  have hstep2 : (2 ^ d * 2 ^ m) * ((invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) ≤
      (2 ^ d * 2 ^ m) *
        (2 * (invEps * m) * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by
    have h1 := Nat.mul_le_mul_right (2 ^ ℓ) hstep1
    have h2 := Nat.mul_le_mul_left (2 * invEps * m * 2 ^ m) hz₀
    have hl : (invEps * m * 2 ^ d * 2 ^ m + 2 * (2 ^ d * 2 ^ m)) * 2 ^ ℓ =
        (2 ^ d * 2 ^ m) * ((invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) := by
      rw [Nat.add_mul, Nat.mul_add]; exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)
    have hm1 : 2 * invEps * m * 2 ^ m * ((allFinVecs d).filter Q).length * 2 ^ ℓ =
        2 * invEps * m * 2 ^ m * (2 ^ ℓ * ((allFinVecs d).filter Q).length) := by ac_rfl
    have hr : 2 * invEps * m * 2 ^ m *
        (2 ^ d * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) =
        (2 ^ d * 2 ^ m) * (2 * (invEps * m) *
          ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by ac_rfl
    rw [hl, hm1] at h1; rw [hr] at h2; exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left hstep2 hpow_pos

/-- **Low-Depth `TC⁰` Hardness-to-PRG Theorem (`ct19_nw_tc0_hardness_implies_prg`):**
If `f` is average-case hard for depth-`(d_c + 2)` `TC⁰` circuits of size
`s_c + m * (2 * ℓ + 2 ^ a + 2) + 1` and weight `max w_c 1` with inverse bias `invEps * m`, then
`nwGen S f` fools every depth-`d_c`, size-`s_c`, weight-`w_c` `TC0Circuit` with error `< 1 / invEps`. -/
theorem ct19_nw_tc0_hardness_implies_prg {m d ℓ a d_c s_c w_c invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardTC0 ℓ (d_c + 2) (s_c + m * (2 * ℓ + 2 ^ a + 2) + 1)
      (max w_c 1) (invEps * m) f) :
    FoolsTC0Circuits d m (nwGen S f) d_c s_c w_c invEps := by
  intro D hDwf hDvc hDdep hDsz hDwt hDist
  obtain ⟨C, hCwf, hCvc, hCdep, hCsz, _, hCwt, hCagree⟩ :=
    ct19_nw_tc0_distinguisher_to_approximator hm hDes f hDwf hDvc hDist
  exact hHard C hCwf hCvc (Nat.le_trans hCdep (Nat.add_le_add_right hDdep 2))
    (Nat.le_trans hCsz (by omega))
    (Nat.le_trans hCwt (Nat.max_le.mpr ⟨Nat.le_trans hDwt (Nat.le_max_left _ _), Nat.le_max_right _ _⟩))
    hCagree

/-- Deterministic `TC⁰`-`CAPP` acceptance-probability estimator averaging `D (nwGen S f z)` over
all `2 ^ d` seeds `z ∈ allFinVecs d`. -/
def nwTC0CAPPEstimator {m d ℓ : Nat} (S : Fin m → Finset (Fin d))
    (f : (Fin ℓ → Bool) → Bool) (D : TC0Circuit) : Nat :=
  genAcceptCount d m (nwGen S f) (evalTC0Fin D)

/-- **Deterministic `TC⁰`-`CAPP` Derandomization from `TC⁰` NW Hardness (`ct19_nw_tc0_derandomizes_capp`):**
Under `IsAvgCaseHardTC0` for depth-`(d_c + 2)`, `nwTC0CAPPEstimator S f` approximates the
acceptance probability of every depth-`d_c`, size-`s_c`, weight-`w_c` `m`-input `TC0Circuit` `D`
to within strictly less than `1 / invEps` (`invEps * |est * 2^m - acc * 2^d| < 2^d * 2^m`). -/
theorem ct19_nw_tc0_derandomizes_capp {m d ℓ a d_c s_c w_c invEps : Nat}
    (hm : 1 ≤ m) {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardTC0 ℓ (d_c + 2) (s_c + m * (2 * ℓ + 2 ^ a + 2) + 1)
      (max w_c 1) (invEps * m) f) :
    ∀ D : TC0Circuit, D.WellFormed → D.varCount = m → D.depth ≤ d_c →
      D.gates.length ≤ s_c → D.maxAbsWeight ≤ w_c →
      let g := nwTC0CAPPEstimator S f D * 2 ^ m
      let u := acceptCount m (evalTC0Fin D) * 2 ^ d
      invEps * (if u ≤ g then g - u else u - g) < 2 ^ d * 2 ^ m := by
  intro D hDwf hDvc hDdep hDsz hDwt
  have hFool := ct19_nw_tc0_hardness_implies_prg hm hDes hHard D hDwf hDvc hDdep hDsz hDwt
  dsimp only [DistinguishesWithInvAdv, distinguishGap, nwTC0CAPPEstimator] at hFool ⊢
  exact Nat.lt_of_not_ge hFool

/-! ## Section 4: Depth-Tracked `S_5` Word-Product Bootstrapping & Self-Bootstrapping -/

private def constFalseTC0Local (n : Nat) : TC0Circuit := ⟨n, [.const false], 0⟩

private def buildCT19S5ChunkTC0 (r : Nat) (C : Nat → TC0Circuit) (n : Nat) : TC0Circuit :=
  if n == 0 || n % 7 != 0 then
    constFalseTC0Local n
  else
    let N := n / 7
    let m := natCeilRoot r N
    let C_blk := s5BlockMultiTC0 m (C (7 * (m + 1)))
    let baseInp (p : Nat) : WireSrc := if p < n then .input p else .const false
    let treeM := composeBlockTreeTC0 n 7 m C_blk baseInp (r - 1)
    let top := appendTC0Subcircuit treeM.gates (orKTC0 7) (fun b => .wire (treeM.outputs.getD b 0))
    (TC0MultiCircuit.mk n top.1 top.2).toSingle

private theorem padZero_encodePerm5_local :
    ∀ cnt : Nat, List.replicate (7 * cnt) false = encodePerm5List (List.replicate cnt Perm5.id)
  | 0 => rfl
  | cnt + 1 => by
      have hid : encodePerm5 Perm5.id = List.replicate 7 false := encodePerm5_id
      have h1 : 7 * (cnt + 1) = 7 + 7 * cnt := by omega
      have h2 : encodePerm5List (List.replicate (cnt + 1) Perm5.id) =
          encodePerm5 Perm5.id ++ encodePerm5List (List.replicate cnt Perm5.id) := by
        rw [List.replicate_succ]; rfl
      rw [h1, List.replicate_add, padZero_encodePerm5_local cnt, h2, hid]

private theorem wordProblemS5_rep_id_local :
    ∀ cnt : Nat, wordProblemS5 (List.replicate cnt Perm5.id) = Perm5.id
  | 0 => rfl
  | cnt + 1 => by
      rw [List.replicate_succ, wordProblemS5_cons, wordProblemS5_rep_id_local cnt, Perm5.id_mul]

private theorem basePadWord_eq_local (x : Word) (M : Nat) (hle : x.length ≤ M) :
    evalWireSrcWord x [] M (fun p => if p < x.length then .input p else .const false) =
      x ++ List.replicate (M - x.length) false := by
  apply List.ext_getElem?; intro p
  by_cases hp : p < M
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_map, List.getElem?_range hp, Option.map_some]
    by_cases hpx : p < x.length
    · simp only [hpx, ↓reduceIte, WireSrc.eval, lookup, List.getElem?_append_left hpx,
        List.getElem?_eq_getElem hpx, Option.getD_some]
    · simp only [hpx, ↓reduceIte, WireSrc.eval]
      have hsub : p - x.length < M - x.length := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp only [hsub, ↓reduceIte]
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [List.length_append, List.length_replicate]; omega)]

private theorem wireForwardWord_eq_local (x vals : Word) (outs : List Nat) :
    evalWireSrcWord x vals outs.length (fun b => .wire (outs.getD b 0)) =
      outs.map (lookup vals) := by
  apply List.ext_getElem?; intro b
  by_cases hb : b < outs.length
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_map, List.getElem?_range hb, Option.map_some,
      List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    rfl
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem range7_any_encodePerm5_local (g : Perm5) :
    (List.range 7).any (lookup (encodePerm5 g)) = decide (g ≠ Perm5.id) := by
  rw [← encodePerm5_any_iff_ne_id g]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, id_eq]
  exact ⟨fun ⟨i, hi, hlu⟩ => by
      dsimp only [lookup] at hlu
      have hi' : i < (encodePerm5 g).length := by rw [encodePerm5_length]; exact hi
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at hlu
      exact ⟨_, List.getElem_mem hi', hlu⟩,
    fun ⟨b, hb, hbt⟩ => by
      subst hbt
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
      refine ⟨i, by rw [encodePerm5_length] at hi; exact hi, ?_⟩
      dsimp only [lookup]; rw [List.getElem?_eq_getElem hi, Option.getD_some, hget]⟩

private theorem orKTC0_7_spec :
    (orKTC0 7).WellFormed ∧ (orKTC0 7).varCount = 7 ∧ (orKTC0 7).outputs.length = 1 ∧
    (orKTC0 7).depth ≤ 1 ∧ (orKTC0 7).size = 8 ∧
    (orKTC0 7).maxAbsWeight ≤ 1 ∧ (orKTC0 7).wireCount ≤ 15 ∧
    (∀ w : Word, (orKTC0 7).eval w = [(List.range 7).any (lookup w)]) := by
  have hwf : (orKTC0 7).WellFormed := by
    refine ⟨fun o ho => by rw [List.mem_singleton.mp ho]; decide, fun ⟨i, hi⟩ => ?_⟩
    match i with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
    | i + 8 => simp [orKTC0] at hi
  refine ⟨hwf, rfl, rfl, by decide, rfl, by decide, by decide, fun w => ?_⟩
  have hev : tc0EvalGates w ((List.range 7).map TC0GateOp.input) [] =
      (List.range 7).map (lookup w) := by
    rfl
  dsimp only [orKTC0, TC0MultiCircuit.eval, tc0EvalGates] at hev ⊢
  rw [List.foldl_append, hev, List.foldl_cons, List.foldl_nil, List.map_singleton]
  congr 1
  dsimp only [lookup]
  rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, tc0OrGate_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨s, hs, hlu⟩ => by
      dsimp only [lookup] at hlu
      rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some] at hlu
      exact ⟨s, hs, hlu⟩,
    fun ⟨s, hs, hlu⟩ => ⟨s, hs, by
      dsimp only [lookup]
      rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some]; exact hlu⟩⟩

private theorem ct19_s5_chunk_core {r d₀ : Nat} (hr : 1 ≤ r) (C : Nat → TC0Circuit)
    (hwf : ∀ n, (C n).WellFormed) (hvc : ∀ n, (C n).varCount = n)
    (hdep : ∀ n, (C n).depth ≤ d₀)
    (hev : ∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = wordProblemS5Word x) (n : Nat) :
    let D := buildCT19S5ChunkTC0 r C n
    D.WellFormed ∧ D.varCount = n ∧ D.depth ≤ r * (d₀ + 1) + 1 ∧
    (n ≠ 0 → n % 7 = 0 →
      let N := n / 7
      let m := natCeilRoot r N
      let C_m := C (7 * (m + 1))
      D.gates.length ≤ r * m ^ (r - 1) * (7 * m + 120 * (7 * (m + 1) + C_m.gates.length) + 2047) + 15 ∧
      tc0WireCount D ≤ r * m ^ (r - 1) *
        (14 * m + 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount C_m) + 6074)) + 44 ∧
      D.maxAbsWeight ≤ max C_m.maxAbsWeight 1) ∧
    (n = 0 ∨ n % 7 ≠ 0 → D.gates.length = 1 ∧ tc0WireCount D = 1 ∧ D.maxAbsWeight = 0) ∧
    (∀ x ∈ wordsOfLen n, D.eval x = wordProblemS5Word x) := by
  intro D
  dsimp only [D, buildCT19S5ChunkTC0]
  by_cases hbad : (n == 0 || n % 7 != 0) = true
  · simp only [hbad, ↓reduceIte]
    have hwf0 : (constFalseTC0Local n).WellFormed :=
      ⟨by simp [constFalseTC0Local], fun ⟨i, hi⟩ => by simp [constFalseTC0Local] at hi; subst hi; rfl⟩
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
    refine ⟨hwf0, rfl, Nat.zero_le _, fun hn0 hm0 => by rcases hbad with h1 | h2 <;> omega,
      fun _ => ⟨rfl, rfl, rfl⟩, fun x hx => ?_⟩
    have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    change false = wordProblemS5Word x
    dsimp only [wordProblemS5Word]; rw [hxlen]
    rcases hbad with rfl | hmod
    · have hx0 : x = [] := List.eq_nil_of_length_eq_zero hxlen; subst hx0; rfl
    · simp [hmod]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbad
    obtain ⟨hn0, hmod0⟩ := hbad
    let N := n / 7
    have hn_eq : n = 7 * N := by dsimp only [N]; omega
    have hN : 1 ≤ N := by omega
    let m := natCeilRoot r N
    have hm_pos : 1 ≤ m := natCeilRoot_pos hr hN
    have hN_le : N ≤ m ^ r := le_pow_natCeilRoot hr N
    have hblk := s5BlockMultiTC0_spec m (C (7 * (m + 1))) (hwf _) (hvc _) (hev _)
    let C_blk := s5BlockMultiTC0 m (C (7 * (m + 1)))
    let baseInp (p : Nat) : WireSrc := if p < n then .input p else .const false
    have hr_eq : (r - 1) + 1 = r := by omega
    have hbase : ∀ p < 7 * m ^ ((r - 1) + 1), (baseInp p).valid n 0 := by
      intro p _; dsimp only [baseInp]; split_ifs with hp
      · exact hp
      · trivial
    have htree := composeBlockTreeTC0_spec n 7 m hm_pos C_blk hblk.1 hblk.2.1 hblk.2.2.1
      (r - 1) baseInp hbase
    let treeM := composeBlockTreeTC0 n 7 m C_blk baseInp (r - 1)
    have hor7 := orKTC0_7_spec
    have htop_in : ∀ b < (orKTC0 7).varCount,
        (WireSrc.wire (treeM.outputs.getD b 0)).valid n treeM.gates.length ∧
        treeM.outputs.getD b 0 < treeM.gates.length := by
      intro b hb
      have hb' : b < treeM.outputs.length := by rw [htree.2.2.1]; exact hb
      have hlt : treeM.outputs.getD b 0 < treeM.gates.length := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
        exact htree.1.1 _ (List.getElem_mem hb')
      exact ⟨hlt, hlt⟩
    have hv_top := appendTC0Subcircuit_valid n treeM.gates (orKTC0 7)
      (fun b => .wire (treeM.outputs.getD b 0)) htree.1.2 hor7.1 (fun b hb => (htop_in b hb).1)
    have htree_d : treeM.depth ≤ r * (d₀ + 1) := by
      have ht_d := htree.2.2.2.1; rw [hr_eq] at ht_d
      exact Nat.le_trans ht_d
        (Nat.mul_le_mul_left r (Nat.le_trans hblk.2.2.2.1 (Nat.add_le_add_right (hdep _) 1)))
    have hds_mem : ∀ u ∈ tc0Depths treeM.gates, u ≤ treeM.depth := by
      intro u hu
      dsimp only [TC0MultiCircuit.depth]
      suffices hm_le : ∀ (ds : List Nat) (x : Nat), x ∈ ds → x ≤ ds.foldl max 0 from hm_le _ u hu
      intro ds; induction ds using List.reverseRecOn with
      | nil => intro _ h; cases h
      | append_singleton ds a ih =>
          intro x hx; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases List.mem_append.mp hx with h1 | h1
          · exact Nat.le_trans (ih x h1) (Nat.le_max_left _ _)
          · rw [List.mem_singleton.mp h1]; exact Nat.le_max_right _ _
    have hds_top := appendTC0Subcircuit_depths treeM.gates.length (r * (d₀ + 1)) (r * (d₀ + 1) + 1)
      treeM.gates (orKTC0 7) (fun b => .wire (treeM.outputs.getD b 0)) (Nat.le_refl _)
      (fun w hw => by
        have hdl := tc0Depths_length treeM.gates
        have hw' : w < (tc0Depths treeM.gates).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
        exact Nat.le_trans (hds_mem _ (List.getElem_mem hw')) htree_d)
      (fun u hu => Nat.le_trans (Nat.le_trans (hds_mem u hu) htree_d) (Nat.le_succ _))
      (by have := hor7.2.2.2.1; omega) (fun b hb => (htop_in b hb).2)
    have hb_top := appendTC0Subcircuit_bounds treeM.gates (orKTC0 7)
      (fun b => .wire (treeM.outputs.getD b 0))
    let top := appendTC0Subcircuit treeM.gates (orKTC0 7) (fun b => .wire (treeM.outputs.getD b 0))
    have hs_single := TC0MultiCircuit.toSingle_spec ⟨n, top.1, top.2⟩ ⟨hv_top.1, hv_top.2.1⟩
      (by rw [hv_top.2.2.2, hor7.2.2.1])
    refine ⟨hs_single.1, hs_single.2.1, ?_, fun _ _ => ⟨?_, ?_, ?_⟩,
      fun h => by rcases h with h1 | h2 <;> omega, fun x hx => ?_⟩
    · rw [hs_single.2.2.1]
      exact foldl_max_le_of_mem _ id 0 (r * (d₀ + 1) + 1) (Nat.zero_le _) hds_top.2
    · rw [hs_single.2.2.2.1]
      change top.1.length ≤
        r * m ^ (r - 1) * (7 * m + 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) + 2047) + 15
      have htsz : treeM.gates.length ≤
          r * m ^ (r - 1) * (7 * m + 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) + 2047) := by
        have h1 := htree.2.2.2.2.1
        rw [hr_eq, hblk.2.1, hblk.2.2.2.2.1, ← Nat.add_assoc] at h1
        exact h1
      have htop_len : top.1.length = treeM.gates.length + (orKTC0 7).varCount + (orKTC0 7).gates.length :=
        hv_top.2.2.1
      have h8 : (orKTC0 7).gates.length = 8 := hor7.2.2.2.2.1
      rw [htop_len, hor7.2.1, h8]; omega
    · rw [hs_single.2.2.2.2.1]
      change (TC0MultiCircuit.mk n top.1 top.2).wireCount ≤
        r * m ^ (r - 1) *
          (14 * m + 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074)) + 44
      have htwc : treeM.wireCount ≤ r * m ^ (r - 1) * (2 * (7 * m) + 2 * C_blk.wireCount) := by
        have h1 := htree.2.2.2.2.2.2.1; rw [hr_eq, hblk.2.1] at h1; exact h1
      have h1 : (TC0MultiCircuit.mk n top.1 top.2).wireCount =
          (TC0MultiCircuit.mk 0 top.1 top.2).wireCount := rfl
      rw [h1]
      have h2 : (TC0MultiCircuit.mk 0 top.1 top.2).wireCount ≤
          treeM.wireCount + 2 * 7 + 2 * (orKTC0 7).wireCount := by
        have hb := hb_top.2; rw [hor7.2.1] at hb; exact hb
      have h4 : (orKTC0 7).wireCount ≤ 15 := hor7.2.2.2.2.2.2.1
      have h5 := hblk.2.2.2.2.2.2.1
      have h6 : 2 * C_blk.wireCount ≤ 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074) :=
        Nat.mul_le_mul_left 2 h5
      have h7 : r * m ^ (r - 1) * (2 * (7 * m) + 2 * C_blk.wireCount) ≤
          r * m ^ (r - 1) * (14 * m + 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [hs_single.2.2.2.2.2.1]
      have h1 : (TC0MultiCircuit.mk n top.1 top.2).maxAbsWeight =
          (TC0MultiCircuit.mk 0 top.1 top.2).maxAbsWeight := rfl
      rw [h1, hb_top.1]
      have h2 : (TC0MultiCircuit.mk 0 treeM.gates []).maxAbsWeight = treeM.maxAbsWeight := rfl
      rw [h2]
      exact Nat.max_le.mpr ⟨Nat.le_trans htree.2.2.2.2.2.1 hblk.2.2.2.2.2.1,
        Nat.le_trans hor7.2.2.2.2.2.1 (Nat.le_max_right _ _)⟩
    · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
      rw [hs_single.2.2.2.2.2.2 x]
      have hev_top := (appendTC0Subcircuit_eval treeM.gates (orKTC0 7)
        (fun b => .wire (treeM.outputs.getD b 0)) hor7.1 (fun b hb => (htop_in b hb).2) x).2
      change lookup (top.2.map (lookup (tc0EvalGates x top.1 []))) 0 = wordProblemS5Word x
      rw [hev_top, hor7.2.2.2.2.2.2.2]
      dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
      have hfw : evalWireSrcWord x (tc0EvalGates x treeM.gates []) (orKTC0 7).varCount
          (fun b => .wire (treeM.outputs.getD b 0)) = treeM.eval x := by
        have hlen7 : treeM.outputs.length = (orKTC0 7).varCount := htree.2.2.1
        rw [← hlen7]; exact wireForwardWord_eq_local x (tc0EvalGates x treeM.gates []) treeM.outputs
      rw [hfw, htree.2.2.2.2.2.2.2 x, hr_eq]
      -- Connect `evalReduceLayers 7 m C_blk.eval r` to `wordProblemS5Word x`
      have hle_M : x.length ≤ 7 * m ^ r := by rw [hxlen, hn_eq]; exact Nat.mul_le_mul_left 7 hN_le
      have hv_eq : evalWireSrcWord x [] (7 * m ^ r) baseInp =
          x ++ List.replicate (7 * (m ^ r - N)) false := by
        have hfun : baseInp = (fun p => if p < x.length then WireSrc.input p else .const false) := by
          funext p; dsimp only [baseInp]; rw [hxlen]
        rw [hfun, basePadWord_eq_local x (7 * m ^ r) hle_M]
        congr 2; omega
      have hv_len : (evalWireSrcWord x [] (7 * m ^ r) baseInp).length = 7 * m ^ ((r - 1) + 1) := by
        rw [hv_eq, List.length_append, List.length_replicate, hxlen, hr_eq]; omega
      have hred := (evalReduceLayers_s5_spec m C_blk.eval hblk.2.2.2.2.2.2.2 (r - 1) _ hv_len).1
      rw [hr_eq] at hred
      rw [hred]
      have hdec : decodePerm5Blocks (evalWireSrcWord x [] (7 * m ^ r) baseInp) =
          decodePerm5Blocks x ++ List.replicate (m ^ r - N) Perm5.id := by
        rw [hv_eq, padZero_encodePerm5_local,
          decodePerm5Blocks_append x _ (by rw [hxlen]; exact hmod0),
          decodePerm5Blocks_encodePerm5List]
      rw [hdec, wordProblemS5_append, wordProblemS5_rep_id_local, Perm5.mul_id,
        range7_any_encodePerm5_local]
      dsimp only [wordProblemS5Word]; rw [hxlen]; simp [hmod0]

/-- **Depth-Tracked `S_5` Polynomial-to-Near-Linear `TC⁰` Bootstrapping (`ct19_s5_explicit_depth_bootstrapping`):**
If `wordProblemS5Word` has a depth-`d₀`, polynomial-size `A * (n + 2) ^ c` `TC⁰` gate (resp. wire)
family, then for EVERY `k ≥ 1`, setting `r = max c 1 * k`, `wordProblemS5Word` has a depth-`≤
r * (d₀ + 1) + 1` near-linear `O(n · n^{1/k})` `TC⁰` gate (resp. wire) family! -/
theorem ct19_s5_explicit_depth_bootstrapping {d₀ A c k : Nat} (hk : 1 ≤ k) :
    let r := max c 1 * k
    (TC0DepthSizeBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c) wordProblemS5Word →
      NearLinearTC0AtDepth (r * (d₀ + 1) + 1) k wordProblemS5Word) ∧
    (TC0DepthWireBound d₀ (fun n => A * (n + 2) ^ c) (fun n => A * (n + 2) ^ c) wordProblemS5Word →
      NearLinearTC0WiresAtDepth (r * (d₀ + 1) + 1) k wordProblemS5Word) := by
  intro r
  have hc' : 1 ≤ max c 1 := Nat.le_max_right c 1
  have hr : 1 ≤ r := Nat.mul_pos hc' hk
  let c' := max c 1
  have hpow_m : ∀ m : Nat, 1 ≤ m → (7 * (m + 1) + 2) ^ c ≤ 16 ^ c' * m ^ c' := by
    intro m hm
    have h1 : 7 * (m + 1) + 2 ≤ 16 * m := by omega
    calc
      (7 * (m + 1) + 2) ^ c ≤ (7 * (m + 1) + 2) ^ c' :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
      _ ≤ (16 * m) ^ c' := Nat.pow_le_pow_left h1 c'
      _ = 16 ^ c' * m ^ c' := Nat.mul_pow 16 m c'
  have hwt_m : ∀ n m : Nat, m ≤ n / 7 → (7 * (m + 1) + 2) ^ c ≤ 5 ^ c' * (n + 2) ^ c' := by
    intro n m hmn
    have h1 : 7 * (m + 1) + 2 ≤ 5 * (n + 2) := by omega
    calc
      (7 * (m + 1) + 2) ^ c ≤ (7 * (m + 1) + 2) ^ c' :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
      _ ≤ (5 * (n + 2)) ^ c' := Nat.pow_le_pow_left h1 c'
      _ = 5 ^ c' * (n + 2) ^ c' := Nat.mul_pow 5 (n + 2) c'
  constructor
  · rintro ⟨C, hwf, hvc, hdep, hsz, hwt, hev⟩
    let K_g := 7 + 120 * (14 + A * 16 ^ c') + 2047
    let B_g := r * K_g * 2 ^ (r + c') + 16 + A * 5 ^ c' + 1
    refine ⟨B_g, c', buildCT19S5ChunkTC0 r C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).1
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).2.1
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).2.2.1
    · intro n
      have hcore := ct19_s5_chunk_core hr C hwf hvc hdep hev n
      have hr_pos : 1 ≤ natCeilRoot k (n + 2) := natCeilRoot_pos hk (by omega)
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨hgsz, _, _⟩ := hcore.2.2.2.1 hn0 hmod0
        let N := n / 7
        have hN : 1 ≤ N := by omega
        have hN_le : N ≤ n + 2 := by dsimp only [N]; omega
        let m := natCeilRoot r N
        have hak := ct19_chunking_exponent_bound (c := c') (k := k) (N := N) hc' hk hN
        have hm_pos : 1 ≤ m := hak.1
        have hmc' : 1 ≤ m ^ c' := Nat.pow_pos hm_pos
        have hm_le_mc' : m ≤ m ^ c' := by
          calc m = m ^ 1 := (Nat.pow_one m).symm
            _ ≤ m ^ c' := Nat.pow_le_pow_right hm_pos hc'
        have hblock : 7 * m + 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) + 2047 ≤
            K_g * m ^ c' := by
          have hC : (C (7 * (m + 1))).gates.length ≤ (A * 16 ^ c') * m ^ c' := by
            rw [Nat.mul_assoc]; exact Nat.le_trans (hsz _) (Nat.mul_le_mul_left A (hpow_m m hm_pos))
          have hm1 : 7 * (m + 1) ≤ 14 * m ^ c' := by omega
          have h120 : 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) ≤
              120 * (14 + A * 16 ^ c') * m ^ c' := by
            have : 7 * (m + 1) + (C (7 * (m + 1))).gates.length ≤ (14 + A * 16 ^ c') * m ^ c' := by
              rw [Nat.add_mul]; exact Nat.add_le_add hm1 hC
            calc 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length)
                ≤ 120 * ((14 + A * 16 ^ c') * m ^ c') := Nat.mul_le_mul_left 120 this
              _ = 120 * (14 + A * 16 ^ c') * m ^ c' := (Nat.mul_assoc _ _ _).symm
          have h2047 : 2047 ≤ 2047 * m ^ c' := Nat.le_mul_of_pos_right 2047 hmc'
          have h7m : 7 * m ≤ 7 * m ^ c' := Nat.mul_le_mul_left 7 hm_le_mc'
          dsimp only [K_g]; rw [Nat.add_mul, Nat.add_mul]
          exact Nat.add_le_add (Nat.add_le_add h7m h120) h2047
        have hexp : m ^ (r - 1) * m ^ c' = m ^ (r + c' - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hroot_mono : natCeilRoot k N ≤ natCeilRoot k (n + 2) := natCeilRoot_mono hk hN_le
        have hpow_bd : m ^ (r + c' - 1) ≤ 2 ^ (r + c') * (n + 2) * natCeilRoot k (n + 2) :=
          Nat.le_trans hak.2.2.1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN_le) hroot_mono)
        have hprod_pos : 1 ≤ (n + 2) * natCeilRoot k (n + 2) := Nat.mul_pos (by omega) hr_pos
        have h15 : 15 ≤ 16 * ((n + 2) * natCeilRoot k (n + 2)) :=
          Nat.le_trans (by omega : 15 ≤ 16) (Nat.le_mul_of_pos_right 16 hprod_pos)
        calc (buildCT19S5ChunkTC0 r C n).gates.length
            ≤ r * m ^ (r - 1) * (K_g * m ^ c') + 15 :=
              Nat.le_trans hgsz (Nat.add_le_add_right (Nat.mul_le_mul_left _ hblock) 15)
          _ = r * K_g * (m ^ (r - 1) * m ^ c') + 15 := by ac_rfl
          _ = r * K_g * m ^ (r + c' - 1) + 15 := by rw [hexp]
          _ ≤ r * K_g * (2 ^ (r + c') * (n + 2) * natCeilRoot k (n + 2)) +
              16 * ((n + 2) * natCeilRoot k (n + 2)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hpow_bd) h15
          _ = (r * K_g * 2 ^ (r + c') + 16) * ((n + 2) * natCeilRoot k (n + 2)) := by
              have hl : r * K_g * (2 ^ (r + c') * (n + 2) * natCeilRoot k (n + 2)) =
                  (r * K_g * 2 ^ (r + c')) * ((n + 2) * natCeilRoot k (n + 2)) := by ac_rfl
              rw [hl, ← Nat.add_mul]
          _ ≤ B_g * ((n + 2) * natCeilRoot k (n + 2)) :=
              Nat.mul_le_mul_right _ (by dsimp only [B_g]; omega)
          _ = B_g * (n + 2) * natCeilRoot k (n + 2) := (Nat.mul_assoc _ _ _).symm
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').1]
        have h1 : 1 ≤ B_g := by dsimp only [B_g]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot k (n + 2) := Nat.mul_pos (by omega) hr_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_g * ((n + 2) * natCeilRoot k (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_g * (n + 2) * natCeilRoot k (n + 2) := (Nat.mul_assoc _ _ _).symm
    · intro n
      have hcore := ct19_s5_chunk_core hr C hwf hvc hdep hev n
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨_, _, hwt_d⟩ := hcore.2.2.2.1 hn0 hmod0
        have hm_le : natCeilRoot r (n / 7) ≤ n / 7 := natCeilRoot_le_self hr (n / 7)
        have hCw := Nat.le_trans (hwt _) (Nat.mul_le_mul_left A (hwt_m n _ hm_le))
        have hp_pos : 1 ≤ (n + 2) ^ c' := Nat.pow_pos (by omega)
        have h1 : 1 ≤ B_g * (n + 2) ^ c' := Nat.mul_pos (by dsimp only [B_g]; omega) hp_pos
        have h2 : A * (5 ^ c' * (n + 2) ^ c') ≤ B_g * (n + 2) ^ c' := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by dsimp only [B_g]; omega)
        exact Nat.le_trans hwt_d (Nat.max_le.mpr ⟨Nat.le_trans hCw h2, h1⟩)
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').2.2]
        exact Nat.zero_le _
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).2.2.2.2.2
  · rintro ⟨C, hwf, hvc, hdep, hwc, hwt, hev⟩
    let K_w := 14 + 2 * (120 * (28 + 2 * A * 16 ^ c') + 6074)
    let B_w := r * K_w * 2 ^ (r + c') + 45 + A * 5 ^ c' + 1
    refine ⟨B_w, c', buildCT19S5ChunkTC0 r C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).1
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).2.1
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).2.2.1
    · intro n
      have hcore := ct19_s5_chunk_core hr C hwf hvc hdep hev n
      have hr_pos : 1 ≤ natCeilRoot k (n + 2) := natCeilRoot_pos hk (by omega)
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨_, hwc_d, _⟩ := hcore.2.2.2.1 hn0 hmod0
        let N := n / 7
        have hN : 1 ≤ N := by omega
        have hN_le : N ≤ n + 2 := by dsimp only [N]; omega
        let m := natCeilRoot r N
        have hak := ct19_chunking_exponent_bound (c := c') (k := k) (N := N) hc' hk hN
        have hm_pos : 1 ≤ m := hak.1
        have hmc' : 1 ≤ m ^ c' := Nat.pow_pos hm_pos
        have hm_le_mc' : m ≤ m ^ c' := by
          calc m = m ^ 1 := (Nat.pow_one m).symm
            _ ≤ m ^ c' := Nat.pow_le_pow_right hm_pos hc'
        have hblock : 14 * m + 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074) ≤
            K_w * m ^ c' := by
          have hC := Nat.le_trans (hwc _) (Nat.mul_le_mul_left A (hpow_m m hm_pos))
          have hm1 : 14 * (m + 1) ≤ 28 * m ^ c' := by omega
          have h2C : 2 * tc0WireCount (C (7 * (m + 1))) ≤ (2 * A * 16 ^ c') * m ^ c' := by
            calc 2 * tc0WireCount (C (7 * (m + 1)))
                ≤ 2 * (A * (16 ^ c' * m ^ c')) := Nat.mul_le_mul_left 2 hC
              _ = 2 * A * 16 ^ c' * m ^ c' := by ac_rfl
          have h120 : 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) ≤
              120 * (28 + 2 * A * 16 ^ c') * m ^ c' := by
            have : 14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1))) ≤ (28 + 2 * A * 16 ^ c') * m ^ c' := by
              rw [Nat.add_mul]; omega
            calc 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1))))
                ≤ 120 * ((28 + 2 * A * 16 ^ c') * m ^ c') := Nat.mul_le_mul_left 120 this
              _ = 120 * (28 + 2 * A * 16 ^ c') * m ^ c' := (Nat.mul_assoc _ _ _).symm
          have h6074 : 6074 ≤ 6074 * m ^ c' := Nat.le_mul_of_pos_right 6074 hmc'
          have h2in : 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074) ≤
              2 * (120 * (28 + 2 * A * 16 ^ c') + 6074) * m ^ c' := by
            have : 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074 ≤
                (120 * (28 + 2 * A * 16 ^ c') + 6074) * m ^ c' := by
              rw [Nat.add_mul]; omega
            calc 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074)
                ≤ 2 * ((120 * (28 + 2 * A * 16 ^ c') + 6074) * m ^ c') := Nat.mul_le_mul_left 2 this
              _ = 2 * (120 * (28 + 2 * A * 16 ^ c') + 6074) * m ^ c' := (Nat.mul_assoc _ _ _).symm
          have h14m : 14 * m ≤ 14 * m ^ c' := Nat.mul_le_mul_left 14 hm_le_mc'
          dsimp only [K_w]; rw [Nat.add_mul]; exact Nat.add_le_add h14m h2in
        have hexp : m ^ (r - 1) * m ^ c' = m ^ (r + c' - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hroot_mono : natCeilRoot k N ≤ natCeilRoot k (n + 2) := natCeilRoot_mono hk hN_le
        have hpow_bd : m ^ (r + c' - 1) ≤ 2 ^ (r + c') * (n + 2) * natCeilRoot k (n + 2) :=
          Nat.le_trans hak.2.2.1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN_le) hroot_mono)
        have hprod_pos : 1 ≤ (n + 2) * natCeilRoot k (n + 2) := Nat.mul_pos (by omega) hr_pos
        have h44 : 44 ≤ 45 * ((n + 2) * natCeilRoot k (n + 2)) :=
          Nat.le_trans (by omega : 44 ≤ 45) (Nat.le_mul_of_pos_right 45 hprod_pos)
        calc tc0WireCount (buildCT19S5ChunkTC0 r C n)
            ≤ r * m ^ (r - 1) * (K_w * m ^ c') + 44 :=
              Nat.le_trans hwc_d (Nat.add_le_add_right (Nat.mul_le_mul_left _ hblock) 44)
          _ = r * K_w * (m ^ (r - 1) * m ^ c') + 44 := by ac_rfl
          _ = r * K_w * m ^ (r + c' - 1) + 44 := by rw [hexp]
          _ ≤ r * K_w * (2 ^ (r + c') * (n + 2) * natCeilRoot k (n + 2)) +
              45 * ((n + 2) * natCeilRoot k (n + 2)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hpow_bd) h44
          _ = (r * K_w * 2 ^ (r + c') + 45) * ((n + 2) * natCeilRoot k (n + 2)) := by
              have hl : r * K_w * (2 ^ (r + c') * (n + 2) * natCeilRoot k (n + 2)) =
                  (r * K_w * 2 ^ (r + c')) * ((n + 2) * natCeilRoot k (n + 2)) := by ac_rfl
              rw [hl, ← Nat.add_mul]
          _ ≤ B_w * ((n + 2) * natCeilRoot k (n + 2)) :=
              Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega)
          _ = B_w * (n + 2) * natCeilRoot k (n + 2) := (Nat.mul_assoc _ _ _).symm
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').2.1]
        have h1 : 1 ≤ B_w := by dsimp only [B_w]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot k (n + 2) := Nat.mul_pos (by omega) hr_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_w * ((n + 2) * natCeilRoot k (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_w * (n + 2) * natCeilRoot k (n + 2) := (Nat.mul_assoc _ _ _).symm
    · intro n
      have hcore := ct19_s5_chunk_core hr C hwf hvc hdep hev n
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨_, _, hwt_d⟩ := hcore.2.2.2.1 hn0 hmod0
        have hm_le : natCeilRoot r (n / 7) ≤ n / 7 := natCeilRoot_le_self hr (n / 7)
        have hCw := Nat.le_trans (hwt _) (Nat.mul_le_mul_left A (hwt_m n _ hm_le))
        have hp_pos : 1 ≤ (n + 2) ^ c' := Nat.pow_pos (by omega)
        have h1 : 1 ≤ B_w * (n + 2) ^ c' := Nat.mul_pos (by dsimp only [B_w]; omega) hp_pos
        have h2 : A * (5 ^ c' * (n + 2) ^ c') ≤ B_w * (n + 2) ^ c' := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega)
        exact Nat.le_trans hwt_d (Nat.max_le.mpr ⟨Nat.le_trans hCw h2, h1⟩)
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').2.2]
        exact Nat.zero_le _
    · intro n; exact (ct19_s5_chunk_core hr C hwf hvc hdep hev n).2.2.2.2.2

/-- **Iterative `S_5` Near-Linear Self-Bootstrapping (`ct19_s5_iterative_self_bootstrapping`):**
If `wordProblemS5Word` ALREADY has a depth-`d₀`, near-linear `O(n · n^{1/s})` `TC⁰` gate (resp.
wire) family (`s ≥ 1`), then for EVERY `q ≥ 1`, `q`-round chunking yields a depth-`≤ q * (d₀ + 1) + 1`
`TC⁰` gate (resp. wire) family of sharper near-linear size `O(n · n^{1/(q * s)})`! -/
theorem ct19_s5_iterative_self_bootstrapping {d₀ s q : Nat} (hs : 1 ≤ s) (hq : 1 ≤ q) :
    (NearLinearTC0AtDepth d₀ s wordProblemS5Word →
      NearLinearTC0AtDepth (q * (d₀ + 1) + 1) (q * s) wordProblemS5Word) ∧
    (NearLinearTC0WiresAtDepth d₀ s wordProblemS5Word →
      NearLinearTC0WiresAtDepth (q * (d₀ + 1) + 1) (q * s) wordProblemS5Word) := by
  have hqs : 1 ≤ q * s := Nat.mul_pos hq hs
  have hroot_scale : ∀ m : Nat, 1 ≤ m →
      natCeilRoot s (7 * (m + 1) + 2) ≤ 16 * natCeilRoot s m := by
    intro m hm
    have h1 : 7 * (m + 1) + 2 ≤ 16 * m := by omega
    have h16 : 16 ≤ 16 ^ s := by
      calc 16 = 16 ^ 1 := (Nat.pow_one 16).symm
        _ ≤ 16 ^ s := Nat.pow_le_pow_right (by omega) hs
    have hpow : 7 * (m + 1) + 2 ≤ (16 * natCeilRoot s m) ^ s := by
      rw [Nat.mul_pow]
      exact Nat.le_trans h1 (Nat.mul_le_mul h16 (le_pow_natCeilRoot hs m))
    by_contra hgt
    have hlt := Nat.lt_of_not_le hgt
    have hmin := natCeilRoot_min hs (7 * (m + 1) + 2) (16 * natCeilRoot s m) hlt
    omega
  constructor
  · rintro ⟨B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩
    let K_g := 7 + 120 * (14 + 256 * B) + 2047
    let B_g := q * K_g * 2 ^ q + 16 + B * 5 ^ max wExp 1 + 1
    refine ⟨B_g, max wExp 1, buildCT19S5ChunkTC0 q C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).1
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).2.1
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).2.2.1
    · intro n
      have hcore := ct19_s5_chunk_core hq C hwf hvc hdep hev n
      have hR_pos : 1 ≤ natCeilRoot (q * s) (n + 2) := natCeilRoot_pos hqs (by omega)
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨hgsz, _, _⟩ := hcore.2.2.2.1 hn0 hmod0
        let N := n / 7
        have hN : 1 ≤ N := by omega
        have hN_le : N ≤ n + 2 := by dsimp only [N]; omega
        let m := natCeilRoot q N
        have hsb := ct19_self_bootstrapping_exponent_lemma hq hs hN
        have hm_pos : 1 ≤ m := hsb.1
        have hrm_pos : 1 ≤ natCeilRoot s m := natCeilRoot_pos hs hm_pos
        have hm_le_prod : m ≤ m * natCeilRoot s m := Nat.le_mul_of_pos_right m hrm_pos
        have h1_le_prod : 1 ≤ m * natCeilRoot s m := Nat.mul_pos hm_pos hrm_pos
        have hC_bd : (C (7 * (m + 1))).gates.length ≤ 256 * B * (m * natCeilRoot s m) := by
          have h1 := hsz (7 * (m + 1))
          have h2 : 7 * (m + 1) + 2 ≤ 16 * m := by omega
          have h3 := hroot_scale m hm_pos
          calc (C (7 * (m + 1))).gates.length
              ≤ B * (7 * (m + 1) + 2) * natCeilRoot s (7 * (m + 1) + 2) := h1
            _ ≤ B * (16 * m) * (16 * natCeilRoot s m) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left B h2) h3
            _ = 256 * B * (m * natCeilRoot s m) := by ac_rfl
        have hblock : 7 * m + 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) + 2047 ≤
            K_g * (m * natCeilRoot s m) := by
          have hm1 : 7 * (m + 1) ≤ 14 * (m * natCeilRoot s m) := by omega
          have h120 : 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) ≤
              120 * (14 + 256 * B) * (m * natCeilRoot s m) := by
            have : 7 * (m + 1) + (C (7 * (m + 1))).gates.length ≤
                (14 + 256 * B) * (m * natCeilRoot s m) := by rw [Nat.add_mul]; omega
            calc 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length)
                ≤ 120 * ((14 + 256 * B) * (m * natCeilRoot s m)) := Nat.mul_le_mul_left 120 this
              _ = 120 * (14 + 256 * B) * (m * natCeilRoot s m) := (Nat.mul_assoc _ _ _).symm
          have h2047 : 2047 ≤ 2047 * (m * natCeilRoot s m) :=
            Nat.le_mul_of_pos_right 2047 h1_le_prod
          have h7m : 7 * m ≤ 7 * (m * natCeilRoot s m) := Nat.mul_le_mul_left 7 hm_le_prod
          dsimp only [K_g]; rw [Nat.add_mul, Nat.add_mul]
          exact Nat.add_le_add (Nat.add_le_add h7m h120) h2047
        have hroot_mono : natCeilRoot (q * s) N ≤ natCeilRoot (q * s) (n + 2) :=
          natCeilRoot_mono hqs hN_le
        have hsb_bd : m ^ (q - 1) * (m * natCeilRoot s m) ≤
            2 ^ q * (n + 2) * natCeilRoot (q * s) (n + 2) :=
          Nat.le_trans hsb.2.2.1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN_le) hroot_mono)
        have hprod_pos : 1 ≤ (n + 2) * natCeilRoot (q * s) (n + 2) := Nat.mul_pos (by omega) hR_pos
        have h15 : 15 ≤ 16 * ((n + 2) * natCeilRoot (q * s) (n + 2)) :=
          Nat.le_trans (by omega : 15 ≤ 16) (Nat.le_mul_of_pos_right 16 hprod_pos)
        calc (buildCT19S5ChunkTC0 q C n).gates.length
            ≤ q * m ^ (q - 1) * (K_g * (m * natCeilRoot s m)) + 15 :=
              Nat.le_trans hgsz (Nat.add_le_add_right (Nat.mul_le_mul_left _ hblock) 15)
          _ = q * K_g * (m ^ (q - 1) * (m * natCeilRoot s m)) + 15 := by ac_rfl
          _ ≤ q * K_g * (2 ^ q * (n + 2) * natCeilRoot (q * s) (n + 2)) +
              16 * ((n + 2) * natCeilRoot (q * s) (n + 2)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hsb_bd) h15
          _ = (q * K_g * 2 ^ q + 16) * ((n + 2) * natCeilRoot (q * s) (n + 2)) := by
              have hl : q * K_g * (2 ^ q * (n + 2) * natCeilRoot (q * s) (n + 2)) =
                  (q * K_g * 2 ^ q) * ((n + 2) * natCeilRoot (q * s) (n + 2)) := by ac_rfl
              rw [hl, ← Nat.add_mul]
          _ ≤ B_g * ((n + 2) * natCeilRoot (q * s) (n + 2)) :=
              Nat.mul_le_mul_right _ (by dsimp only [B_g]; omega)
          _ = B_g * (n + 2) * natCeilRoot (q * s) (n + 2) := (Nat.mul_assoc _ _ _).symm
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').1]
        have h1 : 1 ≤ B_g := by dsimp only [B_g]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot (q * s) (n + 2) := Nat.mul_pos (by omega) hR_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_g * ((n + 2) * natCeilRoot (q * s) (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_g * (n + 2) * natCeilRoot (q * s) (n + 2) := (Nat.mul_assoc _ _ _).symm
    · intro n
      have hcore := ct19_s5_chunk_core hq C hwf hvc hdep hev n
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨_, _, hwt_d⟩ := hcore.2.2.2.1 hn0 hmod0
        have hm_le : natCeilRoot q (n / 7) ≤ n / 7 := natCeilRoot_le_self hq (n / 7)
        have hlin : 7 * (natCeilRoot q (n / 7) + 1) + 2 ≤ 5 * (n + 2) := by omega
        have hpow : (7 * (natCeilRoot q (n / 7) + 1) + 2) ^ wExp ≤
            5 ^ max wExp 1 * (n + 2) ^ max wExp 1 := by
          calc (7 * (natCeilRoot q (n / 7) + 1) + 2) ^ wExp
              ≤ (7 * (natCeilRoot q (n / 7) + 1) + 2) ^ max wExp 1 :=
                Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
            _ ≤ (5 * (n + 2)) ^ max wExp 1 := Nat.pow_le_pow_left hlin _
            _ = 5 ^ max wExp 1 * (n + 2) ^ max wExp 1 := Nat.mul_pow _ _ _
        have hCw := Nat.le_trans (hwt _) (Nat.mul_le_mul_left B hpow)
        have hp_pos : 1 ≤ (n + 2) ^ max wExp 1 := Nat.pow_pos (by omega)
        have h1 : 1 ≤ B_g * (n + 2) ^ max wExp 1 := Nat.mul_pos (by dsimp only [B_g]; omega) hp_pos
        have h2 : B * (5 ^ max wExp 1 * (n + 2) ^ max wExp 1) ≤ B_g * (n + 2) ^ max wExp 1 := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by dsimp only [B_g]; omega)
        exact Nat.le_trans hwt_d (Nat.max_le.mpr ⟨Nat.le_trans hCw h2, h1⟩)
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').2.2]; exact Nat.zero_le _
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).2.2.2.2.2
  · rintro ⟨B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩
    let K_w := 14 + 2 * (120 * (28 + 512 * B) + 6074)
    let B_w := q * K_w * 2 ^ q + 45 + B * 5 ^ max wExp 1 + 1
    refine ⟨B_w, max wExp 1, buildCT19S5ChunkTC0 q C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).1
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).2.1
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).2.2.1
    · intro n
      have hcore := ct19_s5_chunk_core hq C hwf hvc hdep hev n
      have hR_pos : 1 ≤ natCeilRoot (q * s) (n + 2) := natCeilRoot_pos hqs (by omega)
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨_, hwc_d, _⟩ := hcore.2.2.2.1 hn0 hmod0
        let N := n / 7
        have hN : 1 ≤ N := by omega
        have hN_le : N ≤ n + 2 := by dsimp only [N]; omega
        let m := natCeilRoot q N
        have hsb := ct19_self_bootstrapping_exponent_lemma hq hs hN
        have hm_pos : 1 ≤ m := hsb.1
        have hrm_pos : 1 ≤ natCeilRoot s m := natCeilRoot_pos hs hm_pos
        have hm_le_prod : m ≤ m * natCeilRoot s m := Nat.le_mul_of_pos_right m hrm_pos
        have h1_le_prod : 1 ≤ m * natCeilRoot s m := Nat.mul_pos hm_pos hrm_pos
        have hC_bd : 2 * tc0WireCount (C (7 * (m + 1))) ≤ 512 * B * (m * natCeilRoot s m) := by
          have h1 := hwc (7 * (m + 1))
          have h2 : 7 * (m + 1) + 2 ≤ 16 * m := by omega
          have h3 := hroot_scale m hm_pos
          calc 2 * tc0WireCount (C (7 * (m + 1)))
              ≤ 2 * (B * (7 * (m + 1) + 2) * natCeilRoot s (7 * (m + 1) + 2)) :=
                Nat.mul_le_mul_left 2 h1
            _ ≤ 2 * (B * (16 * m) * (16 * natCeilRoot s m)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left B h2) h3)
            _ = 512 * B * (m * natCeilRoot s m) := by ac_rfl
        have hblock : 14 * m + 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074) ≤
            K_w * (m * natCeilRoot s m) := by
          have hm1 : 14 * (m + 1) ≤ 28 * (m * natCeilRoot s m) := by omega
          have h120 : 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) ≤
              120 * (28 + 512 * B) * (m * natCeilRoot s m) := by
            have : 14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1))) ≤
                (28 + 512 * B) * (m * natCeilRoot s m) := by rw [Nat.add_mul]; omega
            calc 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1))))
                ≤ 120 * ((28 + 512 * B) * (m * natCeilRoot s m)) := Nat.mul_le_mul_left 120 this
              _ = 120 * (28 + 512 * B) * (m * natCeilRoot s m) := (Nat.mul_assoc _ _ _).symm
          have h6074 : 6074 ≤ 6074 * (m * natCeilRoot s m) :=
            Nat.le_mul_of_pos_right 6074 h1_le_prod
          have h2in : 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074) ≤
              2 * (120 * (28 + 512 * B) + 6074) * (m * natCeilRoot s m) := by
            have : 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074 ≤
                (120 * (28 + 512 * B) + 6074) * (m * natCeilRoot s m) := by rw [Nat.add_mul]; omega
            calc 2 * (120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) + 6074)
                ≤ 2 * ((120 * (28 + 512 * B) + 6074) * (m * natCeilRoot s m)) := Nat.mul_le_mul_left 2 this
              _ = 2 * (120 * (28 + 512 * B) + 6074) * (m * natCeilRoot s m) := (Nat.mul_assoc _ _ _).symm
          have h14m : 14 * m ≤ 14 * (m * natCeilRoot s m) := Nat.mul_le_mul_left 14 hm_le_prod
          dsimp only [K_w]; rw [Nat.add_mul]; exact Nat.add_le_add h14m h2in
        have hroot_mono : natCeilRoot (q * s) N ≤ natCeilRoot (q * s) (n + 2) :=
          natCeilRoot_mono hqs hN_le
        have hsb_bd : m ^ (q - 1) * (m * natCeilRoot s m) ≤
            2 ^ q * (n + 2) * natCeilRoot (q * s) (n + 2) :=
          Nat.le_trans hsb.2.2.1 (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN_le) hroot_mono)
        have hprod_pos : 1 ≤ (n + 2) * natCeilRoot (q * s) (n + 2) := Nat.mul_pos (by omega) hR_pos
        have h44 : 44 ≤ 45 * ((n + 2) * natCeilRoot (q * s) (n + 2)) :=
          Nat.le_trans (by omega : 44 ≤ 45) (Nat.le_mul_of_pos_right 45 hprod_pos)
        calc tc0WireCount (buildCT19S5ChunkTC0 q C n)
            ≤ q * m ^ (q - 1) * (K_w * (m * natCeilRoot s m)) + 44 :=
              Nat.le_trans hwc_d (Nat.add_le_add_right (Nat.mul_le_mul_left _ hblock) 44)
          _ = q * K_w * (m ^ (q - 1) * (m * natCeilRoot s m)) + 44 := by ac_rfl
          _ ≤ q * K_w * (2 ^ q * (n + 2) * natCeilRoot (q * s) (n + 2)) +
              45 * ((n + 2) * natCeilRoot (q * s) (n + 2)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hsb_bd) h44
          _ = (q * K_w * 2 ^ q + 45) * ((n + 2) * natCeilRoot (q * s) (n + 2)) := by
              have hl : q * K_w * (2 ^ q * (n + 2) * natCeilRoot (q * s) (n + 2)) =
                  (q * K_w * 2 ^ q) * ((n + 2) * natCeilRoot (q * s) (n + 2)) := by ac_rfl
              rw [hl, ← Nat.add_mul]
          _ ≤ B_w * ((n + 2) * natCeilRoot (q * s) (n + 2)) :=
              Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega)
          _ = B_w * (n + 2) * natCeilRoot (q * s) (n + 2) := (Nat.mul_assoc _ _ _).symm
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').2.1]
        have h1 : 1 ≤ B_w := by dsimp only [B_w]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot (q * s) (n + 2) := Nat.mul_pos (by omega) hR_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_w * ((n + 2) * natCeilRoot (q * s) (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_w * (n + 2) * natCeilRoot (q * s) (n + 2) := (Nat.mul_assoc _ _ _).symm
    · intro n
      have hcore := ct19_s5_chunk_core hq C hwf hvc hdep hev n
      by_cases hgood : n ≠ 0 ∧ n % 7 = 0
      · obtain ⟨hn0, hmod0⟩ := hgood
        obtain ⟨_, _, hwt_d⟩ := hcore.2.2.2.1 hn0 hmod0
        have hm_le : natCeilRoot q (n / 7) ≤ n / 7 := natCeilRoot_le_self hq (n / 7)
        have hlin : 7 * (natCeilRoot q (n / 7) + 1) + 2 ≤ 5 * (n + 2) := by omega
        have hpow : (7 * (natCeilRoot q (n / 7) + 1) + 2) ^ wExp ≤
            5 ^ max wExp 1 * (n + 2) ^ max wExp 1 := by
          calc (7 * (natCeilRoot q (n / 7) + 1) + 2) ^ wExp
              ≤ (7 * (natCeilRoot q (n / 7) + 1) + 2) ^ max wExp 1 :=
                Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
            _ ≤ (5 * (n + 2)) ^ max wExp 1 := Nat.pow_le_pow_left hlin _
            _ = 5 ^ max wExp 1 * (n + 2) ^ max wExp 1 := Nat.mul_pow _ _ _
        have hCw := Nat.le_trans (hwt _) (Nat.mul_le_mul_left B hpow)
        have hp_pos : 1 ≤ (n + 2) ^ max wExp 1 := Nat.pow_pos (by omega)
        have h1 : 1 ≤ B_w * (n + 2) ^ max wExp 1 := Nat.mul_pos (by dsimp only [B_w]; omega) hp_pos
        have h2 : B * (5 ^ max wExp 1 * (n + 2) ^ max wExp 1) ≤ B_w * (n + 2) ^ max wExp 1 := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by dsimp only [B_w]; omega)
        exact Nat.le_trans hwt_d (Nat.max_le.mpr ⟨Nat.le_trans hCw h2, h1⟩)
      · have hbad' : n = 0 ∨ n % 7 ≠ 0 := by
          by_cases hn0 : n = 0
          · exact Or.inl hn0
          · exact Or.inr fun hm0 => hgood ⟨hn0, hm0⟩
        rw [(hcore.2.2.2.2.1 hbad').2.2]; exact Nat.zero_le _
    · intro n; exact (ct19_s5_chunk_core hq C hwf hvc hdep hev n).2.2.2.2.2

end PNP.CT19HardnessAmplificationTC0Core
