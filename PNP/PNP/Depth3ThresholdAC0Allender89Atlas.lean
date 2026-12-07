/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Allender89QuasipolyTC0AndSharpnessTheorem
import PNP.AC0ParityLowerBound
import PNP.Depth3TC0AndPRFFrontier
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Allender (1989) `AC⁰ ⊆ qTC⁰_3` Unified Atlas (`PNP.Depth3ThresholdAC0Allender89Atlas`)

Unified capstone atlas synthesizing the four-module formalization of Eric Allender (1989),
*"A note on the power of threshold circuits"*, *Proceedings of the 30th Annual Symposium on
Foundations of Computer Science (FOCS 1989)*, pp. 580–584 (`doi:10.1109/sfcs.1989.63538`),
and bridging it to five live modules in `PNP`:

1. **Probabilistic `GF(2)` Polynomials (`PNP.Allender89ProbGF2PolyAndParityCore`):**
   Concrete multilinear `GF(2)` polynomials (`GF2Poly n`) with computable modulo-2 reduction
   (`reduce_monomialCount_le`), exact pure-`ℕ` `probOrGF2`/`probAndGF2` error counting
   (`probOrGF2_nonzero_err_card`, `probOrGF2_err_bound`), and inductive layered `AC⁰` composition
   (`allender89_ac0_prob_gf2_poly`).
2. **Depth-3 Unweighted Threshold Collapse (`PNP.Allender89Depth3ThresholdCollapseCore`):**
   Exact telescoping `PARITY → MAJ ∘ MAJ` identity (`parity_eq_alt_sum_thresholds`,
   `posParityThresholdCount_eq`), zero-error `MAJ ∘ PARITY ∘ AND → MAJ ∘ MAJ ∘ AND` compilation
   (`compileMajOfGF2Polys_eval`, `compileMajOfGF2Polys_bounds`), and pure-`ℕ` majority
   amplification with Adleman union-bound derandomization (`allender89_adleman_majority_derand`,
   `allender89_ac0_to_depth3_maj`).
3. **Flagship Theorems, Sharpness, and `decide` Witnesses
   (`PNP.Allender89QuasipolyTC0AndSharpnessTheorem`):**
   `allender89_ac0_in_depth3_quasipoly_maj`, `allender89_ac0_subset_quasipoly_tc0_3`,
   `allender89_lower_bound_transfer`, `parity_exact_depth2_maj_size`, `xor2_not_single_threshold`,
   `parity_not_single_threshold`, `det_gf2_poly_or_degree_ge`, and kernel-checked `decide`
   witnesses.
4. **Five Live `PNP` Bridges (`PNP.Depth3ThresholdAC0Allender89Atlas`):**
   - `PNP.AC0ParityLowerBound`: exact `parityFn = parityVec` agreement, constructive `DNF → AC⁰ →
     Depth3MAJCircuit` compilation, and the `PARITY ∉ AC⁰` vs. `O(n)` depth-2 `MAJ ∘ MAJ` contrast.
   - `PNP.Depth3TC0AndPRFFrontier`: connecting `AC⁰ ⊆ qTC⁰_3` with the depth-3 `TC⁰` lower-bound
     and PRF evasion frontier (`firstHardDepth3TC0Prop_evades_g10b`).
   - `PNP.ThresholdAndNaturalProofsFrontier`: uniting the depth-1 / depth-2 / depth-3 threshold
     hierarchy (`LTF` fails on `PARITY_2`, `MAJ ∘ MAJ` computes `PARITY_n` in `O(n)` gates yet obeys
     exponential discrepancy lower bounds on `IP_2`, while depth-3 unit-weight `TC⁰` computes both
     `IP_2` and all of `AC⁰`).
   - `PNP.FiniteAutomata`: compiling arbitrary finite word-list regular languages (`decideWord`) to
     exact `AC0Circuit n 3` and `Depth3MAJCircuit n` realizations.
   - `PNP.GrandBarrierSynthesis`: grand capstone synthesis uniting Allender's simulation with
     `four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.Depth3ThresholdAC0Allender89Atlas

open PNP.Allender89ProbGF2PolyAndParityCore
open PNP.Allender89Depth3ThresholdCollapseCore
open PNP.Allender89QuasipolyTC0AndSharpnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.AC0ParityLowerBound` (`PARITY`, `DNF`, and `AC⁰` Contrast) -/

private theorem parityWord_eq_foldr_xor (xs : List Bool) :
    PNP.AC0ParityLowerBound.parityWord xs = xs.foldr Bool.xor false := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      rw [PNP.AC0ParityLowerBound.parityWord_cons, ih, List.foldr_cons]

private theorem foldr_ofFn_xor {n : Nat} (x : Fin n → Bool) :
    (List.ofFn x).foldr Bool.xor false = parityFn n x := by
  unfold parityFn
  rw [List.ofFn_eq_map]
  have h : ∀ l : List (Fin n),
      (l.map x).foldr Bool.xor false = l.foldr (fun i acc => Bool.xor (x i) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih => simp [ih]
  exact h (List.finRange n)

/-- Exact agreement between `parityFn n` and `PNP.AC0ParityLowerBound.parityVec` on every
`x : Fin n → Bool`. -/
theorem parityFn_eq_parityVec {n : Nat} (x : Fin n → Bool) :
    parityFn n x = PNP.AC0ParityLowerBound.parityVec x := by
  unfold PNP.AC0ParityLowerBound.parityVec
  rw [parityWord_eq_foldr_xor, foldr_ofFn_xor]

/-- For every `n`-bit word `w`, `parityDepth2MAJ n` evaluated on `wordAssignment w` equals
`PNP.AC0ParityLowerBound.parityWord w`. -/
theorem parityDepth2MAJ_wordAssignment_eq_parityWord {n : Nat} {w : PNP.OracleCircuit.Word}
    (hw : w.length = n) :
    (parityDepth2MAJ n).eval (PNP.ConstructiveKarpLipton.wordAssignment (m := n) w) =
      PNP.AC0ParityLowerBound.parityWord w := by
  rw [(parity_exact_depth2_maj_size n).2.1, parityFn_eq_parityVec,
    PNP.AC0ParityLowerBound.parityVec_wordAssignment hw]

/-- Converts a literal from `PNP.AC0ParityLowerBound.Literal n` into a wire index in the `2 * n`
dual-rail input layer (`i` for positive `x_i`, `n + i` for negated `!x_i`). -/
def dualRailWire {n : Nat} (l : PNP.AC0ParityLowerBound.Literal n) : Fin (2 * n) :=
  if l.pos then ⟨l.var.val, by omega⟩ else ⟨n + l.var.val, by omega⟩

/-- Compiles any `PNP.AC0ParityLowerBound.DNF n` formula into a concrete depth-3 layered
`AC0Circuit n 3` (`dual-rail NOT` → `AND` terms → top `OR`). -/
def dnfToAC0 {n : Nat} (f : PNP.AC0ParityLowerBound.DNF n) : AC0Circuit n 3 where
  outWidth := 1
  layers :=
    AC0Layers.cons
      (fun j : Fin (2 * n) =>
        if h : j.val < n then AC0Gate.input ⟨j.val, h⟩
        else AC0Gate.notGate ⟨j.val - n, by omega⟩)
      (AC0Layers.cons
        (fun j : Fin f.length => AC0Gate.andGate (f[j.val].map dualRailWire))
        (AC0Layers.cons
          (fun _ : Fin 1 => AC0Gate.orGate (List.finRange f.length))
          (AC0Layers.nil 1)))
  outWire := 0

/-- Exact gate count of `dnfToAC0 f`: `2 * n + f.length + 1`. -/
theorem size_dnfToAC0 {n : Nat} (f : PNP.AC0ParityLowerBound.DNF n) :
    (dnfToAC0 f).size = 2 * n + f.length + 1 := by
  simp [dnfToAC0, AC0Circuit.size, AC0Layers.gateCount]
  omega

/-- Exact semantic preservation: `(dnfToAC0 f).eval x = PNP.AC0ParityLowerBound.DNF.eval x f`
for every `x : Fin n → Bool`. -/
theorem eval_dnfToAC0 {n : Nat} (f : PNP.AC0ParityLowerBound.DNF n) (x : Fin n → Bool) :
    (dnfToAC0 f).eval x = PNP.AC0ParityLowerBound.DNF.eval x f := by
  let rail : Fin (2 * n) → Bool := fun j =>
    if h : j.val < n then x ⟨j.val, h⟩ else !(x ⟨j.val - n, by omega⟩)
  have hrail : ∀ l : PNP.AC0ParityLowerBound.Literal n,
      rail (dualRailWire l) = PNP.AC0ParityLowerBound.Literal.eval x l := by
    intro l
    unfold dualRailWire PNP.AC0ParityLowerBound.Literal.eval
    cases hpos : l.pos
    · have hnot : ¬ (n + l.var.val < n) := by omega
      have hsub : n + l.var.val - n = l.var.val := Nat.add_sub_cancel_left n l.var.val
      simp only [rail, Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]
      congr 2
      exact Fin.ext hsub
    · have hlt : l.var.val < n := l.var.isLt
      simp only [rail, ↓reduceIte, hlt, ↓reduceDIte]
  have hterm : ∀ j : Fin f.length,
      (f[j.val].map dualRailWire).all rail = PNP.AC0ParityLowerBound.Term.eval x f[j.val] := by
    intro j
    rw [List.all_map]
    unfold PNP.AC0ParityLowerBound.Term.eval
    have hfn : rail ∘ dualRailWire = PNP.AC0ParityLowerBound.Literal.eval x := by
      funext l
      exact hrail l
    rw [hfn]
  have hlayer1 :
      (fun j : Fin (2 * n) =>
        (if h : j.val < n then AC0Gate.input ⟨j.val, h⟩
         else AC0Gate.notGate ⟨j.val - n, by omega⟩).eval x) = rail := by
    funext j
    by_cases hj : j.val < n <;> simp [rail, hj, AC0Gate.eval]
  have heval : (dnfToAC0 f).eval x =
      (List.finRange f.length).any (fun j => (f[j.val].map dualRailWire).all rail) := by
    simp only [dnfToAC0, AC0Circuit.eval, AC0Layers.eval]
    rw [hlayer1]
    rfl
  rw [heval]
  have hany : (List.finRange f.length).any (fun j => (f[j.val].map dualRailWire).all rail) =
      (List.finRange f.length).any (fun j => PNP.AC0ParityLowerBound.Term.eval x f[j.val]) := by
    congr 1
    funext j
    exact hterm j
  rw [hany]
  unfold PNP.AC0ParityLowerBound.DNF.eval
  cases h : f.any (PNP.AC0ParityLowerBound.Term.eval x)
  · rw [Bool.eq_false_iff]
    intro htrue
    rcases List.any_eq_true.mp htrue with ⟨j, _, hj⟩
    have hf := List.any_eq_false.mp h f[j.val] (List.getElem_mem j.isLt)
    exact hf hj
  · rw [List.any_eq_true]
    rcases List.any_eq_true.mp h with ⟨t, ht_mem, ht_true⟩
    rcases List.getElem_of_mem ht_mem with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, List.mem_finRange _, ht_true⟩

/-- Every `PNP.AC0ParityLowerBound.DNF n` compiles via Allender (1989) into an exact unweighted
`Depth3MAJCircuit n` of size at most `allender89SizeBound n 3 (2 * n + f.length + 1)`. -/
theorem dnf_to_depth3_maj {n : Nat} (f : PNP.AC0ParityLowerBound.DNF n) :
    ∃ M : Depth3MAJCircuit n,
      M.WellFormed ∧
      (∀ x : Fin n → Bool, M.eval x = PNP.AC0ParityLowerBound.DNF.eval x f) ∧
      M.totalSize ≤ allender89SizeBound n 3 (2 * n + f.length + 1) := by
  obtain ⟨M, hwf, hev, _, _, _, htot⟩ := allender89_ac0_in_depth3_quasipoly_maj (dnfToAC0 f)
  rw [size_dnfToAC0] at htot
  exact ⟨M, hwf, fun x => (hev x).trans (eval_dnfToAC0 f x), htot⟩

/-- **Bridge 1 (`allender89_bridge_ac0_parity_contrast`):**
Unites the unconditional `PARITY ∉ AC⁰` separation and `rsApproxProp` usefulness from
`PNP.AC0ParityLowerBound` with Allender's linear-size depth-2 `MAJ ∘ MAJ` circuit for `PARITY` and
quasipolynomial depth-3 `MAJ ∘ MAJ ∘ AND` simulation of all of `AC⁰`. -/
theorem allender89_bridge_ac0_parity_contrast :
    -- (1) `PARITY ∉ AC⁰` (from `PNP.AC0ParityLowerBound`):
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) ∧
    -- (2) Yet `PARITY` has an exact `O(n)`-size unweighted depth-2 `MAJ ∘ MAJ` circuit:
    (∀ n : Nat,
      (parityDepth2MAJ n).WellFormed ∧
      (parityDepth2MAJ n).maxAndFanIn ≤ 1 ∧
      (parityDepth2MAJ n).topFanIn ≤ n + 1 ∧
      (∀ w : PNP.OracleCircuit.Word, w.length = n →
        (parityDepth2MAJ n).eval (PNP.ConstructiveKarpLipton.wordAssignment (m := n) w) =
          PNP.AC0ParityLowerBound.parityWord w)) ∧
    -- (3) `rsApproxProp` is useful against every constant-depth poly-size `AC⁰` class:
    (∀ d A k : Nat,
      PNP.AC0ParityLowerBound.UsefulAgainstAC0
        PNP.AC0ParityLowerBound.rsApproxProp d (fun n => A * (n + 2) ^ k)) ∧
    -- (4) All of `AC⁰` collapses into quasipolynomial depth-3 `MAJ ∘ MAJ ∘ AND`:
    (∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
      InAC0Family F → InQuasipolyDepth3MAJFamily F) := by
  refine ⟨fun d A k C hwf hvc hd hsz =>
      PNP.AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz,
    fun n =>
      let hp := parity_exact_depth2_maj_size n
      ⟨hp.1, hp.2.2.1, hp.2.2.2.2.2.1, fun _ hw => parityDepth2MAJ_wordAssignment_eq_parityWord hw⟩,
    fun d A k => PNP.AC0ParityLowerBound.rsApproxProp_usefulAgainstAC0 d A k,
    fun _ hF => allender89_ac0_subset_quasipoly_tc0_3 hF⟩

/-! ## Section 2: Bridge 2 — `PNP.Depth3TC0AndPRFFrontier` -/

/-- **Bridge 2 (`allender89_bridge_depth3_tc0_prf_frontier`):**
Connects Allender's `AC⁰ ⊆ qTC⁰_3` simulation and contrapositive lower-bound transfer with
`PNP.Depth3TC0AndPRFFrontier`: polynomial-size depth-3 `TC⁰` lies inside `TC⁰` and is beaten by the
anti-large slice `firstHardDepth3TC0Prop subexpDepth3Size` (`uniformHits = 1`), whereas Allender
shows that proving super-quasipolynomial depth-3 `MAJ ∘ MAJ ∘ AND` lower bounds suffices to rule
out `AC⁰`. -/
theorem allender89_bridge_depth3_tc0_prf_frontier :
    -- (1) Allender's exact `AC⁰ ⊆ qTC⁰_3` simulation and lower-bound transfer:
    ((∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
        InAC0Family F → InQuasipolyDepth3MAJFamily F) ∧
      (∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
        ¬ InQuasipolyDepth3MAJFamily F → ¬ InAC0Family F)) ∧
    -- (2) Depth-3 `TC⁰` embeds in `TC⁰`:
    (∀ L : PNP.Depth3TC0AndPRFFrontier.Word → Bool,
      PNP.Depth3TC0AndPRFFrontier.InDepth3TC0 L →
        PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
    -- (3) Anti-large depth-3 `TC⁰` separation evading Razborov–Rudich:
    ((∀ A k : Nat,
        PNP.Depth3TC0AndPRFFrontier.UsefulAgainstDepth3TC0
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) A k) ∧
      (∀ n : Nat,
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) n = 1) ∧
      (∀ d : Nat,
        ¬ PNP.NaturalProofsBarrier.LargeDensity
          (PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop
            PNP.Depth3TC0AndPRFFrontier.subexpDepth3Size) (fun n => 2 ^ (n ^ d)))) :=
  ⟨⟨fun _ hF => allender89_ac0_subset_quasipoly_tc0_3 hF,
    fun _ hlb => allender89_super_quasipoly_not_in_ac0 hlb⟩,
   fun _ h => PNP.Depth3TC0AndPRFFrontier.inDepth3TC0_implies_inTC0 h,
   ⟨PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop_evades_g10b.1,
    PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop_evades_g10b.2.1,
    PNP.Depth3TC0AndPRFFrontier.firstHardDepth3TC0Prop_evades_g10b.2.2.2⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.ThresholdAndNaturalProofsFrontier` -/

/-- **Bridge 3 (`allender89_bridge_threshold_natural_proofs`):**
Unites the exact depth-1 / depth-2 / depth-3 threshold hierarchy across our formalization and
`PNP.ThresholdAndNaturalProofsFrontier`:
- Depth 1 (`LinearThresholdGate`): fails already on `PARITY_2` (`xor2_not_single_threshold`),
- Depth 2 (`MAJ ∘ MAJ` / `MAJ ∘ LTF`): computes `PARITY_n` in `O(n)` unweighted gates
  (`parity_exact_depth2_maj_size`), yet obeys the exponential discrepancy lower bound on `IP_2`
  (`highDiscrepancyProp_useful_against_depth2_tc0`),
- Depth 3 (`MAJ ∘ MAJ ∘ AND` / unit-weight `TC⁰_3`): computes `IP_2` in linear size and breaks
  discrepancy (`highDiscrepancyProp_fails_at_depth3_TC0`), AND simulates all of `AC⁰` in
  quasipolynomial size (`allender89_ac0_in_depth3_quasipoly_maj`). -/
theorem allender89_bridge_threshold_natural_proofs :
    -- (1) Depth-1 failure on `PARITY_2`:
    (∀ w₀ w₁ θ : Int,
      ¬ (∀ x : Fin 2 → Bool,
        decide (θ ≤ (if x 0 then w₀ else 0) + (if x 1 then w₁ else 0)) =
          Bool.xor (x 0) (x 1))) ∧
    -- (2) Depth-2 `MAJ ∘ MAJ` linear upper bound on `PARITY_n`:
    (∀ n : Nat,
      (parityDepth2MAJ n).WellFormed ∧ (parityDepth2MAJ n).maxAndFanIn ≤ 1 ∧
      (parityDepth2MAJ n).totalSize ≤ 2 * n + 2 ∧
      (∀ x : Fin n → Bool, (parityDepth2MAJ n).eval x = parityFn n x)) ∧
    -- (3) Depth-2 `MAJ ∘ LTF` discrepancy lower bound:
    (∀ (n W : Nat) (T : PNP.ThresholdAndNaturalProofsFrontier.Word),
      T.length = 2 ^ (2 * n) →
      PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (2 * n) T = true →
      ∀ C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = PNP.ConstructiveKarpLipton.evalTable (2 * n) T (x ++ y)) →
        2 ^ (2 * n) ≤
          (1 + C.gates.length * (4 * W + 3)) *
            PNP.ThresholdAndNaturalProofsFrontier.rectThresh (2 * n)) ∧
    -- (4) Depth-3 unit-weight `TC⁰` computes `IP_2` and breaks discrepancy:
    (∀ n : Nat,
      (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * n)).WellFormed ∧
      (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
      (PNP.ThresholdAndNaturalProofsFrontier.ip2TC0Depth3Circuit (2 * n)).maxAbsWeight ≤ 1 ∧
      PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp (2 * n)
        (PNP.ThresholdAndNaturalProofsFrontier.ip2Table n) = true) ∧
    -- (5) Depth-3 unweighted `MAJ ∘ MAJ ∘ AND` simulates every `AC0Circuit n d`:
    (∀ {n d : Nat} (C : AC0Circuit n d),
      ∃ M : Depth3MAJCircuit n,
        M.WellFormed ∧ (∀ x : Fin n → Bool, M.eval x = C.eval x) ∧
        M.totalSize ≤ allender89SizeBound n d C.size) := by
  refine ⟨xor2_not_single_threshold,
    fun n =>
      let hp := parity_exact_depth2_maj_size n
      ⟨hp.1, hp.2.2.1, hp.2.2.2.2.2.2, hp.2.1⟩,
    fun n W T hT hP C hW hcomp =>
      PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp_useful_against_depth2_tc0
        n W T hT hP C hW hcomp,
    fun n =>
      let h3 := PNP.ThresholdAndNaturalProofsFrontier.highDiscrepancyProp_fails_at_depth3_TC0 n
      ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.2⟩,
    fun C =>
      let ⟨M, hwf, hev, _, _, _, htot⟩ := allender89_ac0_in_depth3_quasipoly_maj C
      ⟨M, hwf, hev, htot⟩⟩

/-! ## Section 4: Bridge 4 — `PNP.FiniteAutomata` (Regular Finite-List Languages in `Depth3MAJ`) -/

/-- Builds a `PNP.AC0ParityLowerBound.Term n` matching a specific length-`n` Boolean word `w`. -/
def wordMatchTerm (n : Nat) (w : List Bool) : PNP.AC0ParityLowerBound.Term n :=
  (List.finRange n).map (fun i => ⟨i, w.getD i.val false⟩)

private theorem eval_wordMatchTerm {n : Nat} (w : List Bool) (hw : w.length = n)
    (x : Fin n → Bool) :
    PNP.AC0ParityLowerBound.Term.eval x (wordMatchTerm n w) = decide (List.ofFn x = w) := by
  unfold PNP.AC0ParityLowerBound.Term.eval wordMatchTerm
  rw [List.all_map]
  by_cases heq : List.ofFn x = w
  · rw [decide_eq_true_eq.mpr heq, List.all_eq_true]
    intro i _
    have hget : w.getD i.val false = x i := by
      rw [← heq]
      simp [List.getD]
    simp only [Function.comp_def, PNP.AC0ParityLowerBound.Literal.eval, hget]
    cases x i <;> rfl
  · rw [decide_eq_false_iff_not.mpr heq, Bool.eq_false_iff]
    intro hall
    apply heq
    apply List.ext_getElem (by simp [hw])
    intro idx h1 h2
    have hidx : idx < n := by simp at h1; exact h1
    let i : Fin n := ⟨idx, hidx⟩
    have hi := List.all_eq_true.mp hall i (List.mem_finRange i)
    simp only [Function.comp_def, PNP.AC0ParityLowerBound.Literal.eval] at hi
    have hget : w.getD idx false = w[idx] := by
      simp [List.getD, List.getElem?_eq_getElem h2]
    change (if w.getD idx false then x i else !(x i)) = true at hi
    rw [hget] at hi
    simp only [List.getElem_ofFn]
    cases hwi : w[idx] <;> cases hxi : x i <;> simp [hwi, hxi] at hi ⊢

/-- Converts a finite list of Boolean words into a `DNF n` recognizing all length-`n` words in
`words`. -/
def wordsToDNF (n : Nat) (words : List (List Bool)) : PNP.AC0ParityLowerBound.DNF n :=
  (words.filter (fun w => decide (w.length = n))).map (wordMatchTerm n)

/-- Concrete depth-3 `AC0Circuit n 3` recognizing the length-`n` slice of
`PNP.FiniteAutomata.decideWord words`. -/
def dnfAC0OfWords (n : Nat) (words : List (List Bool)) : AC0Circuit n 3 :=
  dnfToAC0 (wordsToDNF n words)

/-- Exact semantic agreement: `(dnfAC0OfWords n words).eval x` equals
`PNP.FiniteAutomata.decideWord words (List.ofFn x)` for every `x : Fin n → Bool`. -/
theorem eval_dnfAC0OfWords_eq_decideWord (n : Nat) (words : List (List Bool))
    (x : Fin n → Bool) :
    (dnfAC0OfWords n words).eval x = PNP.FiniteAutomata.decideWord words (List.ofFn x) := by
  unfold dnfAC0OfWords
  rw [eval_dnfToAC0]
  unfold PNP.AC0ParityLowerBound.DNF.eval wordsToDNF
  rw [List.any_map]
  cases hd : PNP.FiniteAutomata.decideWord words (List.ofFn x)
  · rw [Bool.eq_false_iff]
    intro hany
    rcases List.any_eq_true.mp hany with ⟨w, hw_filt, hw_eval⟩
    rw [List.mem_filter] at hw_filt
    have hlen : w.length = n := decide_eq_true_eq.mp hw_filt.2
    have hmatch : List.ofFn x = w := by
      have h := eval_wordMatchTerm w hlen x
      simp only [Function.comp_def] at hw_eval
      rw [h] at hw_eval
      exact decide_eq_true_eq.mp hw_eval
    have hmem : List.ofFn x ∈ words := hmatch ▸ hw_filt.1
    have htrue := (PNP.FiniteAutomata.decideWord_iff words (List.ofFn x)).mpr hmem
    rw [htrue] at hd
    cases hd
  · have hmem : List.ofFn x ∈ words :=
      (PNP.FiniteAutomata.decideWord_iff words (List.ofFn x)).mp hd
    rw [List.any_eq_true]
    refine ⟨List.ofFn x, ?_, ?_⟩
    · rw [List.mem_filter]
      exact ⟨hmem, decide_eq_true_eq.mpr (List.length_ofFn)⟩
    · simp only [Function.comp_def, eval_wordMatchTerm (List.ofFn x) List.length_ofFn x,
        decide_true]

/-- **Bridge 4 (`allender89_bridge_finite_automata`):**
Every explicit finite word-list language `words` is regular (`FiniteAutomata.list_language_regular`)
and at every fixed input length `n` compiles via Allender (1989) into an exact well-formed
unweighted `Depth3MAJCircuit n` agreeing with `FiniteAutomata.decideWord words` on all `2 ^ n`
inputs. -/
theorem allender89_bridge_finite_automata (n : Nat) (words : List (List Bool)) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    ∃ M : Depth3MAJCircuit n,
      M.WellFormed ∧
      (∀ x : Fin n → Bool, M.eval x = PNP.FiniteAutomata.decideWord words (List.ofFn x)) ∧
      M.totalSize ≤ allender89SizeBound n 3 (2 * n + words.length + 1) := by
  refine ⟨PNP.FiniteAutomata.list_language_regular words, ?_⟩
  obtain ⟨M, hwf, hev, _, _, _, htot⟩ :=
    allender89_ac0_in_depth3_quasipoly_maj (dnfAC0OfWords n words)
  have hlen : (wordsToDNF n words).length ≤ words.length := by
    unfold wordsToDNF
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hsz : (dnfAC0OfWords n words).size ≤ 2 * n + words.length + 1 := by
    unfold dnfAC0OfWords
    rw [size_dnfToAC0]
    omega
  refine ⟨M, hwf, fun x => (hev x).trans (eval_dnfAC0OfWords_eq_decideWord n words x), ?_⟩
  exact Nat.le_trans htot (allender89SizeBound_mono hsz)

/-! ## Section 5: Bridge 5 — Grand Atlas & `PNP.GrandBarrierSynthesis` -/

/-- **Capstone 1 (`depth3ThresholdAC0_allender89_grand_atlas`):**
Unified atlas assembling all flagship theorems of the four-module Allender (1989) formalization:
1. Exact probabilistic `GF(2)` polynomial approximation for `AC⁰` (`allender89_ac0_prob_gf2_poly`),
2. Exact telescoping `PARITY → MAJ ∘ MAJ` identity (`parity_eq_alt_sum_thresholds`),
3. Flagship simulation `AC⁰ ⊆ qTC⁰_3` (`allender89_ac0_in_depth3_quasipoly_maj` and
   `allender89_ac0_subset_quasipoly_tc0_3`) and contrapositive lower-bound transfer
   (`allender89_super_quasipoly_not_in_ac0`),
4. Sharpness triad: linear depth-2 `MAJ ∘ MAJ` circuit for `PARITY_n`, depth-1 `LTF` impossibility on
   `PARITY_n` (`n ≥ 2`), and deterministic `GF(2)` degree lower bound `≥ n` for `OR_n`,
5. Kernel-checked executable `decide` witnesses for `m = 3, 4` telescoping, `m = 3, t = 2` exact
   `2 ^ (-t)` error counts, and `OR_3` / `AND_2 ∘ OR_2` depth-3 threshold circuits. -/
theorem depth3ThresholdAC0_allender89_grand_atlas :
    -- (1) Exact telescoping identity:
    (∀ m S : Nat, S ≤ m →
      (if S % 2 = 1 then (1 : Int) else 0) =
        ∑ j ∈ Finset.Icc 1 m,
          (if j % 2 = 1 then (1 : Int) else -1) * (if j ≤ S then 1 else 0)) ∧
    -- (2) Concrete `AC⁰ → Depth3MAJCircuit` simulation:
    (∀ {n d : Nat} (C : AC0Circuit n d),
      ∃ M : Depth3MAJCircuit n,
        M.WellFormed ∧ (∀ x : Fin n → Bool, M.eval x = C.eval x) ∧
        M.maxAndFanIn ≤ allender89DegBound d C.size ∧
        M.totalSize ≤ allender89SizeBound n d C.size) ∧
    -- (3) Uniform inclusion `AC⁰ ⊆ qTC⁰_3` and contrapositive transfer:
    ((∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
        InAC0Family F → InQuasipolyDepth3MAJFamily F) ∧
      (∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
        ¬ InQuasipolyDepth3MAJFamily F → ¬ InAC0Family F)) ∧
    -- (4) Sharpness triad (`PARITY` depth-2 upper bound, depth-1 impossibility, `OR` deg ≥ n):
    ((∀ n : Nat,
        (parityDepth2MAJ n).WellFormed ∧ (parityDepth2MAJ n).maxAndFanIn ≤ 1 ∧
        (parityDepth2MAJ n).topFanIn ≤ n + 1 ∧
        (∀ x : Fin n → Bool, (parityDepth2MAJ n).eval x = parityFn n x)) ∧
      (∀ {n : Nat}, 2 ≤ n → ∀ g : LinearThresholdGate n,
        ¬ (∀ x : Fin n → Bool, g.eval x = parityFn n x)) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ p : GF2Poly n,
        (∀ x : Fin n → Bool, GF2Poly.eval p x = exactOr x) → n ≤ GF2Poly.deg p)) ∧
    -- (5) Executable `decide` witnesses:
    ((∀ k : Fin 8, or3WitnessCircuit.eval (maskToVec 3 k.val) = exactOr (maskToVec 3 k.val)) ∧
      (∀ k : Fin 16,
        and2Or2WitnessCircuit.eval (maskToVec 4 k.val) = and2Or2AC0.eval (maskToVec 4 k.val))) :=
  ⟨parity_eq_alt_sum_thresholds,
   fun C =>
     let ⟨M, hwf, hev, hand, _, _, htot⟩ := allender89_ac0_in_depth3_quasipoly_maj C
     ⟨M, hwf, hev, hand, htot⟩,
   ⟨fun _ hF => allender89_ac0_subset_quasipoly_tc0_3 hF,
    fun _ hlb => allender89_super_quasipoly_not_in_ac0 hlb⟩,
   ⟨fun n =>
      let hp := parity_exact_depth2_maj_size n
      ⟨hp.1, hp.2.2.1, hp.2.2.2.2.2.1, hp.2.1⟩,
    fun hn g => parity_not_single_threshold hn g,
    fun hn p hor => det_gf2_poly_or_degree_ge hn p hor⟩,
   ⟨or3_depth3_maj_witness_decide.2, and2_or2_depth3_maj_witness_decide⟩⟩

/-- **Capstone 2 (`depth3ThresholdAC0_allender89_with_barriers`):**
Combines Allender (1989)'s `AC⁰ ⊆ qTC⁰_3` grand atlas and all four circuit/automata bridges with
the four-barrier synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`),
placing constant-depth threshold simulation cleanly alongside relativization, Razborov–Rudich
natural proofs, indirect diagonalization, and Williams's Circuit-SAT frontier. -/
theorem depth3ThresholdAC0_allender89_with_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Uniform `AC⁰ ⊆ qTC⁰_3` & contrapositive transfer:
    ((∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
        InAC0Family F → InQuasipolyDepth3MAJFamily F) ∧
      (∀ F : ∀ n : Nat, (Fin n → Bool) → Bool,
        ¬ InQuasipolyDepth3MAJFamily F → ¬ InAC0Family F)) ∧
    -- (2) `PARITY` depth-2 `MAJ ∘ MAJ` upper bound vs. `PARITY ∉ AC⁰`:
    ((∀ n : Nat,
        (parityDepth2MAJ n).WellFormed ∧ (parityDepth2MAJ n).topFanIn ≤ n + 1 ∧
        (∀ x : Fin n → Bool, (parityDepth2MAJ n).eval x = parityFn n x)) ∧
      (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x))) ∧
    -- (3) Razborov–Rudich natural-proofs barrier vs. anti-large evasion (from `GrandBarrierSynthesis`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    -- (4) Williams faster-SAT lower-bound frontier (from `GrandBarrierSynthesis`):
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  let hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨fun _ hF => allender89_ac0_subset_quasipoly_tc0_3 hF,
    fun _ hlb => allender89_super_quasipoly_not_in_ac0 hlb⟩,
   ⟨fun n =>
      let hp := parity_exact_depth2_maj_size n
      ⟨hp.1, hp.2.2.2.2.2.1, hp.2.1⟩,
    fun d A k C hwf hvc hd hsz =>
      PNP.AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz⟩,
   hbar.2.1,
   hbar.2.2.2.1⟩

end PNP.Depth3ThresholdAC0Allender89Atlas
