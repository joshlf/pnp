/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ABO84ProbAC0CircuitCore
import PNP.ABO84DepthAmplificationCore
import PNP.ABO84RandomizedAC0CollapseTheorem
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.HardnessVsRandomnessNW
import PNP.NisanZuckermanExtractorCore
import PNP.GrandBarrierSynthesis

/-!
# Probabilistic Constant-Depth Circuits (`RAC⁰ = AC⁰`) — Ajtai & Ben-Or (1984) Atlas

This atlas integrates our complete formalization of Miklós Ajtai & Michael Ben-Or,
*A theorem on probabilistic constant depth computations*, *Proceedings of the Sixteenth Annual
ACM Symposium on Theory of Computing (STOC '84)*, pp. 471–474, 1984
(`doi:10.1145/800057.808715`), with five foundational complexity-theory modules in `PNP`:

1. **`PNP.AC0ParityLowerBound` (Exact Bidirectional Equivalence & Polynomial-Method Contrast)**:
   - Adds the reverse zero-blowup compiler `compilePublishedToABO84` mapping any `mod3`-free
     `AC0ParityLowerBound.AC0Circuit` into `AC0Circ n` while preserving `WellFormed`, depth
     (`≤ P.depth`), size (`≤ P.gates.length`), and evaluation.
   - Pairs it with `compileABO84ToPublished` to prove the exact bidirectional class equivalence
     `InAC0 L ↔ InPublishedPureAC0 L` and `InBPPAC0 L ↔ InPublishedPureAC0 L`, compiles
     `(1/2 + γ, 1/2 - γ)`-Approximate Majority directly into `mod3`-free `AC0Circuit`, and
     contrasts `ApproxMaj ∈ AC⁰` with `parity_not_in_AC0` and
     `razborov_rudich_polynomial_method_barrier`.
2. **`PNP.ThresholdAndNaturalProofsFrontier` (`RAC⁰ = AC⁰` vs. Exact `MAJ` and `TC⁰`)**:
   - Bridges `RAC⁰ = AC⁰ ⊆ AC⁰[3]`, `ApproxMaj_{1/6} ∈ AC⁰`, and `Th_{O(log n)}^n ∈ AC⁰`
     against exact `majWord ∉ AC⁰`, `PARITY ∈ TC⁰ \ AC⁰[3]`, the exponential depth-2
     `MAJ ∘ LTF` lower bound for `IP₂`, and the linear-size depth-3 unit-weight `TC⁰` upper
     bound `ip2Word_in_TC0`.
3. **`PNP.HardnessVsRandomnessNW` (Exact Counting Identity & Non-Uniform vs. Uniform Derandomization)**:
   - Proves the exact rational counting identity
     `accProb C x = acceptCount r (fun ρ => C.eval (appendVec x ρ)) / 2^r` and contrasts
     unconditional non-uniform Adleman derandomization (`RAC⁰ = AC⁰`) with conditional uniform
     Nisan–Wigderson `prBPP` derandomization and its CAPP-to-lower-bound converse dichotomy.
4. **`PNP.NisanZuckermanExtractorCore` (Exact Uniform-Distribution Bridge & Amplification vs. Extraction)**:
   - Proves `accProb C x = probEvent (unifDist (Fin r → Bool)) (fun ρ => C.eval (appendVec x ρ))`,
     lifts the exact `repOR`/`repAND` product-probability laws to `probEvent (unifDist _)`, and
     contrasts i.i.d. constant-depth amplification with seeded Leftover Hash Lemma extraction
     (`toeplitzHash_lhl`) and `2r`-wise independent polynomial hashing (`kWise_zero_prob_le`).
5. **`PNP.GrandBarrierSynthesis` (Grand Synthesis & Four-Barrier Context)**:
   - Packages the unconditional atlas theorem `probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis`
     (bridging `unconditional_constructive_separations_choice_free`) alongside the Peano-consistent
     companion `abo84_grand_barrier_companion` wiring into `four_barrier_and_escape_route_synthesis`.

## Honest Scope & Historical Context

- **Non-Uniform `RAC⁰ = AC⁰` vs. Uniform `AC⁰` Derandomization**: Ajtai & Ben-Or (1984)
  establishes the *non-uniform* collapse `RAC⁰ = AC⁰` via constant-depth amplification plus
  Adleman's union bound over `{0, 1}^n` (`abo84_derandomize_promise`). Uniform derandomization of
  `AC⁰` (without non-uniform coin-fixing advice) is a distinct line of work initiated by Ajtai &
  Wigderson (1985, `doi:10.1109/SFCS.1985.19`) and developed via pseudorandom generators and
  bounded independence by Nisan (1991, `doi:10.1007/bf01375474`) and Braverman (2010,
  `doi:10.1145/1754399.1754401`). For sharp depth-versus-size bounds on approximate majority in
  `AC⁰`, see Viola (2009).
- **Exact Amplification Sharpness**: Constant additive gaps (`InRAC0Gap γ`), one-sided `1/poly`
  gaps (`InRPAC0`), multiplicative `1/poly` gaps (`InMultGapRAC0`), and `1/O(log n)` additive gaps
  (`InLogGapRAC0`) all collapse into `InAC0` (`abo84_rac0_eq_ac0`). By contrast, an arbitrary
  `1 / (4n + 2)` additive gap around `1/2` *cannot* be amplified inside `AC⁰`
  (`abo84_inverse_n_additive_gap_around_half_impossible`), because doing so would place exact
  `MAJ`—and hence `PARITY`—into `AC⁰`.
- **Axiom Profile**: All theorems in this 4-module development depend strictly on Lean's standard
  logical axioms (`propext`, `Classical.choice`, `Quot.sound`), with `Classical.choice` entering
  only to package pointwise per-input-length circuit existence into uniform family functions; no
  custom axioms and no compiler-trusted reflection tactics are used.
-/

set_option autoImplicit false

namespace PNP.ProbabilisticAC0AjtaiBenOr84Atlas

open scoped BigOperators
open PNP.ABO84ProbAC0CircuitCore
open PNP.ABO84DepthAmplificationCore
open PNP.ABO84RandomizedAC0CollapseTheorem

/-! ## Section 1: Exact Bidirectional Equivalence with `PNP.AC0ParityLowerBound` -/

section AC0ParityBridge

/-- A published `AC0ParityLowerBound.AC0Circuit` is pure (`mod3`-free) if every gate satisfies
`IsPurePublishedGate`. -/
def IsPurePublishedCircuit (P : AC0ParityLowerBound.AC0Circuit) : Prop :=
  ∀ g ∈ P.gates, IsPurePublishedGate g

/-- Language class `AC⁰` defined directly over `mod3`-free `AC0ParityLowerBound.AC0Circuit`
families (constant depth, polynomial gate count, exact evaluation on `wordsOfLen n`). -/
def InPublishedPureAC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
    (∀ n, (C n).WellFormed) ∧
    (∀ n, IsPurePublishedCircuit (C n)) ∧
    (∀ n, (C n).varCount = n) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = L x)

/-- Single reverse-compilation step translating one `mod3`-free `AC0ParityLowerBound.AC0GateOp`
into `AC0Circ n` gates and wire references. `const`, `input`, and `neg` add zero gates; `andGate`
and `orGate` each append one gate. -/
def compilePubStep (n : Nat) (st : List (AC0Gate n) × List (WireRef n))
    (g : AC0ParityLowerBound.AC0GateOp) : List (AC0Gate n) × List (WireRef n) :=
  let (gs, refs) := st
  match g with
  | .const b => (gs, refs ++ [.const b])
  | .input idx =>
      if h : idx < n then (gs, refs ++ [.input ⟨idx, h⟩ true])
      else (gs, refs ++ [.const false])
  | .neg s => (gs, refs ++ [(refs.getD s (.const false)).neg])
  | .andGate srcs =>
      let ins := srcs.map (fun s => refs.getD s (.const false))
      (gs ++ [.andGate ins], refs ++ [.gate gs.length true])
  | .orGate srcs =>
      let ins := srcs.map (fun s => refs.getD s (.const false))
      (gs ++ [.orGate ins], refs ++ [.gate gs.length true])
  | .mod3 _ => (gs, refs ++ [.const false])

/-- Reverse-compile a list of `AC0ParityLowerBound.AC0GateOp` gates into an `AC0Gate n` list
together with the per-wire `WireRef n` translation table. -/
def compilePubGates (n : Nat) (gs : List AC0ParityLowerBound.AC0GateOp) :
    List (AC0Gate n) × List (WireRef n) :=
  gs.foldl (compilePubStep n) ([], [])

/-- Reverse compiler from any `mod3`-free `AC0ParityLowerBound.AC0Circuit` on `n` variables into
an `AC0Circ n` without size or depth blowup. -/
def compilePublishedToABO84 (n : Nat) (P : AC0ParityLowerBound.AC0Circuit) : AC0Circ n :=
  let st := compilePubGates n P.gates
  ⟨st.1, st.2.getD P.output (.const false)⟩

private theorem wireRef_valid_neg {n bound : Nat} (r : WireRef n) :
    r.neg.valid bound = r.valid bound := by
  cases r <;> rfl

private theorem wireRef_depthOf_neg {n : Nat} (ds : List Nat) (r : WireRef n) :
    r.neg.depthOf ds = r.depthOf ds := by
  cases r <;> rfl

private theorem wireRef_eval_neg {n : Nat} (x : Fin n → Bool) (vs : List Bool) (r : WireRef n) :
    r.neg.eval x vs = !(r.eval x vs) := by
  cases r with
  | const b => rfl
  | input idx pos => cases pos <;> simp [WireRef.neg, WireRef.eval]
  | gate idx pos => cases pos <;> simp [WireRef.neg, WireRef.eval]

private theorem compilePubGates_append (n : Nat)
    (gs₁ gs₂ : List AC0ParityLowerBound.AC0GateOp) :
    compilePubGates n (gs₁ ++ gs₂) = gs₂.foldl (compilePubStep n) (compilePubGates n gs₁) := by
  unfold compilePubGates
  exact List.foldl_append

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) {i : Nat} (hi : i < l₁.length)
    (d : α) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

private theorem getD_append_right_eq {α : Type} (l₁ : List α) (a : α) {m : Nat}
    (hm : l₁.length = m) (d : α) : (l₁ ++ [a]).getD m d = a := by
  subst hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem lookup_append_left (l₁ l₂ : List Bool) {i : Nat} (hi : i < l₁.length) :
    OracleCircuit.lookup (l₁ ++ l₂) i = OracleCircuit.lookup l₁ i := by
  rw [OracleCircuit.lookup, List.getElem?_append_left hi, ← OracleCircuit.lookup]

private theorem lookup_append_right_eq (l₁ : List Bool) (a : Bool) {m : Nat}
    (hm : l₁.length = m) : OracleCircuit.lookup (l₁ ++ [a]) m = a := by
  subst hm
  rw [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Exact correctness of the reverse compiler `compilePublishedToABO84`: preserves `WellFormed`,
does not increase depth (`≤ P.depth`) or gate count (`≤ P.gates.length`), and computes the exact
same Boolean function on every `x : Fin n → Bool`. -/
theorem compilePublishedToABO84_spec (n : Nat) {P : AC0ParityLowerBound.AC0Circuit}
    (hwf : P.WellFormed) (hpure : IsPurePublishedCircuit P) (hvc : P.varCount = n) :
    let C := compilePublishedToABO84 n P
    C.WellFormed ∧ C.depth ≤ P.depth ∧ C.size ≤ P.gates.length ∧
    ∀ x : Fin n → Bool, C.eval x = P.eval (HardnessVsRandomnessNW.finVecToWord x) := by
  have hinv : ∀ k : Nat, k ≤ P.gates.length →
      let st := compilePubGates n (P.gates.take k)
      let gs := st.1
      let refs := st.2
      let pDs := AC0ParityLowerBound.ac0Depths (P.gates.take k)
      let cDs := gateDepths gs
      refs.length = k ∧
      gs.length ≤ k ∧
      (∀ (j : Nat) (g' : AC0Gate n), gs[j]? = some g' → g'.valid j = true) ∧
      (∀ s < k, (refs.getD s (.const false)).valid gs.length = true) ∧
      pDs.length = k ∧
      (∀ s < k, (refs.getD s (.const false)).depthOf cDs = pDs.getD s 0) ∧
      (∀ j < gs.length, ∃ s < k, cDs.getD j 0 = pDs.getD s 0) ∧
      (∀ x : Fin n → Bool,
        let pVs := AC0ParityLowerBound.ac0EvalGates
          (HardnessVsRandomnessNW.finVecToWord x) (P.gates.take k) []
        let cVs := evalGates x gs []
        pVs.length = k ∧
        ∀ s < k, (refs.getD s (.const false)).eval x cVs = OracleCircuit.lookup pVs s) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨rfl, Nat.zero_le 0, fun _ _ h => by simp [compilePubGates] at h,
          fun _ hs => absurd hs (Nat.not_lt_zero _), rfl,
          fun _ hs => absurd hs (Nat.not_lt_zero _),
          fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun _ => ⟨rfl, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩⟩
    | succ k ih =>
        intro hk
        obtain ⟨ih_rlen, ih_glen, ih_gwf, ih_rval, ih_dlen, ih_rdep, ih_cdep, ih_ev⟩ :=
          ih (Nat.le_of_succ_le hk)
        have hk_lt : k < P.gates.length := hk
        let g := P.gates[k]'hk_lt
        have hg_val : g.valid n k = true := by
          have hv := hwf.2 ⟨k, hk_lt⟩
          rw [hvc] at hv
          exact hv
        have hg_pure : IsPurePublishedGate g := hpure g (List.getElem_mem hk_lt)
        let st := compilePubGates n (P.gates.take k)
        let gs := st.1
        let refs := st.2
        let pDs := AC0ParityLowerBound.ac0Depths (P.gates.take k)
        let cDs := gateDepths gs
        have hrlen : refs.length = k := ih_rlen
        have hdlen : pDs.length = k := ih_dlen
        have htake : P.gates.take (k + 1) = P.gates.take k ++ [g] :=
          List.take_succ_eq_append_getElem hk_lt
        have hst_next : compilePubGates n (P.gates.take (k + 1)) =
            compilePubStep n (gs, refs) g := by
          rw [htake, compilePubGates_append]; rfl
        have hpDs_next : AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1)) =
            pDs ++ [AC0ParityLowerBound.ac0GateDepth pDs g] := by
          rw [htake]
          unfold AC0ParityLowerBound.ac0Depths
          rw [List.foldl_append]; rfl
        have hpVs_next : ∀ x : Fin n → Bool,
            AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
              (P.gates.take (k + 1)) [] =
            AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
              (P.gates.take k) [] ++
              [g.eval (HardnessVsRandomnessNW.finVecToWord x)
                (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
                  (P.gates.take k) [])] := by
          intro x
          rw [htake]
          unfold AC0ParityLowerBound.ac0EvalGates
          rw [List.foldl_append]; rfl
        have hcDs_len : cDs.length = gs.length := by
          unfold cDs gateDepths
          rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
        have hstep_no_gate : ∀ (r_new : WireRef n),
            compilePubStep n (gs, refs) g = (gs, refs ++ [r_new]) →
            r_new.valid gs.length = true →
            r_new.depthOf cDs = AC0ParityLowerBound.ac0GateDepth pDs g →
            (∀ x : Fin n → Bool,
              r_new.eval x (evalGates x gs []) =
                g.eval (HardnessVsRandomnessNW.finVecToWord x)
                  (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
                    (P.gates.take k) [])) →
            let st' := compilePubGates n (P.gates.take (k + 1))
            st'.2.length = k + 1 ∧
            st'.1.length ≤ k + 1 ∧
            (∀ (j : Nat) (g' : AC0Gate n), st'.1[j]? = some g' → g'.valid j = true) ∧
            (∀ s < k + 1, (st'.2.getD s (.const false)).valid st'.1.length = true) ∧
            (AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1))).length = k + 1 ∧
            (∀ s < k + 1, (st'.2.getD s (.const false)).depthOf (gateDepths st'.1) =
              (AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1))).getD s 0) ∧
            (∀ j < st'.1.length, ∃ s < k + 1, (gateDepths st'.1).getD j 0 =
              (AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1))).getD s 0) ∧
            (∀ x : Fin n → Bool,
              let pVs' := AC0ParityLowerBound.ac0EvalGates
                (HardnessVsRandomnessNW.finVecToWord x) (P.gates.take (k + 1)) []
              pVs'.length = k + 1 ∧
              ∀ s < k + 1, (st'.2.getD s (.const false)).eval x (evalGates x st'.1 []) =
                OracleCircuit.lookup pVs' s) := by
          intro r_new hst_eq hr_val hr_dep hr_ev
          have hst' : compilePubGates n (P.gates.take (k + 1)) = (gs, refs ++ [r_new]) := by
            rw [hst_next, hst_eq]
          dsimp only
          rw [hst', hpDs_next]
          dsimp only
          refine ⟨by rw [List.length_append, List.length_singleton, hrlen],
            Nat.le_succ_of_le ih_glen, ih_gwf, ?_,
            by rw [List.length_append, List.length_singleton, hdlen], ?_, ?_, fun x => ?_⟩
          · intro s hs
            by_cases hsk : s < k
            · rw [getD_append_left _ _ (hrlen.symm ▸ hsk)]
              exact ih_rval s hsk
            · have hseq : s = k := by omega
              subst hseq
              rw [getD_append_right_eq _ _ hrlen]
              exact hr_val
          · intro s hs
            by_cases hsk : s < k
            · rw [getD_append_left _ _ (hrlen.symm ▸ hsk),
                getD_append_left _ _ (hdlen.symm ▸ hsk)]
              exact ih_rdep s hsk
            · have hseq : s = k := by omega
              subst hseq
              rw [getD_append_right_eq _ _ hrlen, getD_append_right_eq _ _ hdlen]
              exact hr_dep
          · intro j hj
            obtain ⟨s, hsk, hjeq⟩ := ih_cdep j hj
            refine ⟨s, Nat.lt_succ_of_lt hsk, ?_⟩
            rw [getD_append_left _ _ (hdlen.symm ▸ hsk)]
            exact hjeq
          · obtain ⟨ih_vlen, ih_vev⟩ := ih_ev x
            rw [hpVs_next x]
            refine ⟨by rw [List.length_append, List.length_singleton, ih_vlen], fun s hs => ?_⟩
            by_cases hsk : s < k
            · rw [getD_append_left _ _ (hrlen.symm ▸ hsk),
                lookup_append_left _ _ (ih_vlen.symm ▸ hsk)]
              exact ih_vev s hsk
            · have hseq : s = k := by omega
              subst hseq
              rw [getD_append_right_eq _ _ hrlen, lookup_append_right_eq _ _ ih_vlen]
              exact hr_ev x
        have hstep_gate : ∀ (g_new : AC0Gate n),
            compilePubStep n (gs, refs) g = (gs ++ [g_new], refs ++ [.gate gs.length true]) →
            g_new.valid gs.length = true →
            g_new.depthOf cDs = AC0ParityLowerBound.ac0GateDepth pDs g →
            (∀ x : Fin n → Bool,
              g_new.eval x (evalGates x gs []) =
                g.eval (HardnessVsRandomnessNW.finVecToWord x)
                  (AC0ParityLowerBound.ac0EvalGates (HardnessVsRandomnessNW.finVecToWord x)
                    (P.gates.take k) [])) →
            let st' := compilePubGates n (P.gates.take (k + 1))
            st'.2.length = k + 1 ∧
            st'.1.length ≤ k + 1 ∧
            (∀ (j : Nat) (g' : AC0Gate n), st'.1[j]? = some g' → g'.valid j = true) ∧
            (∀ s < k + 1, (st'.2.getD s (.const false)).valid st'.1.length = true) ∧
            (AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1))).length = k + 1 ∧
            (∀ s < k + 1, (st'.2.getD s (.const false)).depthOf (gateDepths st'.1) =
              (AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1))).getD s 0) ∧
            (∀ j < st'.1.length, ∃ s < k + 1, (gateDepths st'.1).getD j 0 =
              (AC0ParityLowerBound.ac0Depths (P.gates.take (k + 1))).getD s 0) ∧
            (∀ x : Fin n → Bool,
              let pVs' := AC0ParityLowerBound.ac0EvalGates
                (HardnessVsRandomnessNW.finVecToWord x) (P.gates.take (k + 1)) []
              pVs'.length = k + 1 ∧
              ∀ s < k + 1, (st'.2.getD s (.const false)).eval x (evalGates x st'.1 []) =
                OracleCircuit.lookup pVs' s) := by
          intro g_new hst_eq hg_new_val hg_new_dep hg_new_ev
          have hst' : compilePubGates n (P.gates.take (k + 1)) =
              (gs ++ [g_new], refs ++ [.gate gs.length true]) := by
            rw [hst_next, hst_eq]
          dsimp only
          rw [hst', hpDs_next]
          dsimp only
          have hcDs_next : gateDepths (gs ++ [g_new]) = cDs ++ [g_new.depthOf cDs] := by
            unfold gateDepths; rw [gateDepthsFrom_append]; rfl
          have hcVs_next : ∀ x : Fin n → Bool,
              evalGates x (gs ++ [g_new]) [] = evalGates x gs [] ++ [g_new.eval x (evalGates x gs [])] := by
            intro x; rw [evalGates_append]; rfl
          refine ⟨by rw [List.length_append, List.length_singleton, hrlen],
            by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ ih_glen,
            ?_, ?_, by rw [List.length_append, List.length_singleton, hdlen], ?_, ?_, fun x => ?_⟩
          · intro j g' hg'
            rcases Nat.lt_trichotomy j gs.length with hjg | rfl | hgt
            · rw [List.getElem?_append_left hjg] at hg'
              exact ih_gwf j g' hg'
            · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hg'
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hg'
              subst hg'
              exact hg_new_val
            · let gs' := gs ++ [g_new]
              have hnone : gs'[j]? = none := List.getElem?_eq_none (by simp [gs']; omega)
              change gs'[j]? = some g' at hg'
              rw [hnone] at hg'
              cases hg'
          · intro s hs
            by_cases hsk : s < k
            · rw [getD_append_left _ _ (hrlen.symm ▸ hsk)]
              have hle : gs.length ≤ (gs ++ [g_new]).length := by
                rw [List.length_append, List.length_singleton]; exact Nat.le_succ _
              exact WireRef.valid_mono hle (ih_rval s hsk)
            · have hseq : s = k := by omega
              subst hseq
              rw [getD_append_right_eq _ _ hrlen]
              simp [WireRef.valid]
          · intro s hs
            by_cases hsk : s < k
            · rw [getD_append_left _ _ (hrlen.symm ▸ hsk),
                getD_append_left _ _ (hdlen.symm ▸ hsk)]
              unfold gateDepths
              rw [gateDepthsFrom_append]
              change (refs.getD s (.const false)).depthOf (gateDepthsFrom [g_new] cDs) = pDs.getD s 0
              rw [WireRef.depthOf_stable [g_new] cDs (by rw [hcDs_len]; exact ih_rval s hsk)]
              exact ih_rdep s hsk
            · have hseq : s = k := by omega
              subst hseq
              rw [getD_append_right_eq _ _ hrlen, getD_append_right_eq _ _ hdlen, hcDs_next]
              dsimp only [WireRef.depthOf]
              rw [getD_append_right_eq _ _ hcDs_len]
              exact hg_new_dep
          · intro j hj
            rw [hcDs_next]
            by_cases hjg : j < gs.length
            · obtain ⟨s, hsk, hjeq⟩ := ih_cdep j hjg
              refine ⟨s, Nat.lt_succ_of_lt hsk, ?_⟩
              rw [getD_append_left _ _ (hcDs_len.symm ▸ hjg),
                getD_append_left _ _ (hdlen.symm ▸ hsk)]
              exact hjeq
            · have hjeq : j = gs.length := by simp at hj; omega
              subst hjeq
              refine ⟨k, Nat.lt_succ_self k, ?_⟩
              rw [getD_append_right_eq _ _ hcDs_len, getD_append_right_eq _ _ hdlen]
              exact hg_new_dep
          · obtain ⟨ih_vlen, ih_vev⟩ := ih_ev x
            have hcVs_len : (evalGates x gs []).length = gs.length := by
              rw [evalGates_length, List.length_nil, Nat.zero_add]
            rw [hpVs_next x]
            refine ⟨by rw [List.length_append, List.length_singleton, ih_vlen], fun s hs => ?_⟩
            by_cases hsk : s < k
            · rw [getD_append_left _ _ (hrlen.symm ▸ hsk),
                lookup_append_left _ _ (ih_vlen.symm ▸ hsk), evalGates_append]
              rw [WireRef.eval_stable x [g_new] (evalGates x gs [])
                (by rw [hcVs_len]; exact ih_rval s hsk)]
              exact ih_vev s hsk
            · have hseq : s = k := by omega
              subst hseq
              rw [getD_append_right_eq _ _ hrlen, lookup_append_right_eq _ _ ih_vlen,
                hcVs_next x]
              dsimp only [WireRef.eval]
              rw [getD_append_right_eq _ _ hcVs_len]
              exact hg_new_ev x
        cases hg_eq : g with
        | const b =>
            apply hstep_no_gate (.const b) (by rw [hg_eq]; rfl) rfl
            · rw [hg_eq]; rfl
            · intro x; rw [hg_eq]; rfl
        | input idx =>
            rw [hg_eq] at hg_val
            have hidx : idx < n := decide_eq_true_eq.mp hg_val
            apply hstep_no_gate (.input ⟨idx, hidx⟩ true)
            · rw [hg_eq]; simp [compilePubStep, hidx]
            · rfl
            · rw [hg_eq]; rfl
            · intro x
              rw [hg_eq]
              simp only [WireRef.eval, AC0ParityLowerBound.AC0GateOp.eval]
              exact (HardnessVsRandomnessNW.lookup_finVecToWord x ⟨idx, hidx⟩).symm
        | neg s =>
            rw [hg_eq] at hg_val
            have hsk : s < k := decide_eq_true_eq.mp hg_val
            apply hstep_no_gate ((refs.getD s (.const false)).neg) (by rw [hg_eq]; rfl)
            · rw [wireRef_valid_neg]; exact ih_rval s hsk
            · rw [hg_eq, wireRef_depthOf_neg]; exact ih_rdep s hsk
            · intro x
              rw [hg_eq, wireRef_eval_neg]
              exact congrArg (!·) ((ih_ev x).2 s hsk)
        | andGate srcs =>
            rw [hg_eq] at hg_val
            simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true,
              decide_eq_true_eq] at hg_val
            let ins := srcs.map (fun s => refs.getD s (.const false))
            have hfold : ∀ (l : List Nat) (init : Nat), (∀ s ∈ l, s < k) →
                (l.map (fun s => refs.getD s (.const false))).foldl
                  (fun acc r => max acc (r.depthOf cDs)) init =
                l.foldl (fun acc s => max acc (pDs.getD s 0)) init := by
              intro l
              induction l with
              | nil => intro _ _; rfl
              | cons s ss ihs =>
                  intro init hl
                  rw [List.map_cons, List.foldl_cons, List.foldl_cons]
                  have h1 : (refs.getD s (.const false)).depthOf cDs = pDs.getD s 0 :=
                    ih_rdep s (hl s List.mem_cons_self)
                  rw [h1]
                  exact ihs _ fun s' hs' => hl s' (List.mem_cons_of_mem s hs')
            apply hstep_gate (.andGate ins) (by rw [hg_eq]; rfl)
            · simp only [AC0Gate.valid, List.all_eq_true, ins, List.mem_map]
              rintro _ ⟨s, hs, rfl⟩
              exact ih_rval s (hg_val s hs)
            · rw [hg_eq]
              dsimp only [AC0Gate.depthOf, AC0ParityLowerBound.ac0GateDepth, ins]
              rw [hfold srcs 0 hg_val]
            · intro x
              rw [hg_eq]
              apply Bool.eq_iff_iff.mpr
              simp only [AC0Gate.eval, AC0ParityLowerBound.AC0GateOp.eval, ins, List.all_map,
                Function.comp_def, List.all_eq_true]
              constructor
              · intro hall s hs
                rw [← (ih_ev x).2 s (hg_val s hs)]
                exact hall s hs
              · intro hall s hs
                rw [(ih_ev x).2 s (hg_val s hs)]
                exact hall s hs
        | orGate srcs =>
            rw [hg_eq] at hg_val
            simp only [AC0ParityLowerBound.AC0GateOp.valid, List.all_eq_true,
              decide_eq_true_eq] at hg_val
            let ins := srcs.map (fun s => refs.getD s (.const false))
            have hfold : ∀ (l : List Nat) (init : Nat), (∀ s ∈ l, s < k) →
                (l.map (fun s => refs.getD s (.const false))).foldl
                  (fun acc r => max acc (r.depthOf cDs)) init =
                l.foldl (fun acc s => max acc (pDs.getD s 0)) init := by
              intro l
              induction l with
              | nil => intro _ _; rfl
              | cons s ss ihs =>
                  intro init hl
                  rw [List.map_cons, List.foldl_cons, List.foldl_cons]
                  have h1 : (refs.getD s (.const false)).depthOf cDs = pDs.getD s 0 :=
                    ih_rdep s (hl s List.mem_cons_self)
                  rw [h1]
                  exact ihs _ fun s' hs' => hl s' (List.mem_cons_of_mem s hs')
            apply hstep_gate (.orGate ins) (by rw [hg_eq]; rfl)
            · simp only [AC0Gate.valid, List.all_eq_true, ins, List.mem_map]
              rintro _ ⟨s, hs, rfl⟩
              exact ih_rval s (hg_val s hs)
            · rw [hg_eq]
              dsimp only [AC0Gate.depthOf, AC0ParityLowerBound.ac0GateDepth, ins]
              rw [hfold srcs 0 hg_val]
            · intro x
              rw [hg_eq]
              apply Bool.eq_iff_iff.mpr
              simp only [AC0Gate.eval, AC0ParityLowerBound.AC0GateOp.eval, ins, List.any_map,
                Function.comp_def, List.any_eq_true]
              constructor
              · rintro ⟨s, hs, hsv⟩
                exact ⟨s, hs, (ih_ev x).2 s (hg_val s hs) ▸ hsv⟩
              · rintro ⟨s, hs, hsv⟩
                exact ⟨s, hs, ((ih_ev x).2 s (hg_val s hs)).symm ▸ hsv⟩
        | mod3 srcs =>
            rw [hg_eq] at hg_pure
            exact False.elim hg_pure
  have hfull := hinv P.gates.length le_rfl
  rw [List.take_length] at hfull
  obtain ⟨_, hglen, hgwf, hrval, _, _, hcdep, hev⟩ := hfull
  refine ⟨⟨hrval P.output hwf.1, fun ⟨j, hj⟩ => hgwf j _ (List.getElem?_eq_getElem hj)⟩,
    ?_, hglen, fun x => (hev x).2 P.output hwf.1⟩
  unfold AC0Circ.depth
  apply foldl_max_le_of_forall (Nat.zero_le _)
  intro d hd
  let cDs := gateDepths (compilePubGates n P.gates).1
  change d ∈ cDs at hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  have hcDs_len : cDs.length = (compilePubGates n P.gates).1.length := by
    unfold cDs gateDepths
    rw [gateDepthsFrom_length, List.length_nil, Nat.zero_add]
  have hj_lt : j < (compilePubGates n P.gates).1.length := hcDs_len ▸ hj
  have hget : cDs[j]'hj = cDs.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [hget]
  obtain ⟨s, _, hjeq⟩ := hcdep j hj_lt
  rw [hjeq]
  exact getD_le_foldl_max (AC0ParityLowerBound.ac0Depths P.gates) s

/-- **Exact Bidirectional Equivalence (`inAC0_iff_published_pure_ac0`):**
The `ABO84` circuit class `InAC0` coincides identically with `InPublishedPureAC0` (languages
decided by constant-depth polynomial-size `mod3`-free `AC0ParityLowerBound.AC0Circuit` families). -/
theorem inAC0_iff_published_pure_ac0 (L : Word → Bool) :
    InAC0 L ↔ InPublishedPureAC0 L := by
  constructor
  · rintro ⟨d, A, k, C, hwf, hdep, hsz, hev⟩
    refine ⟨d, 2 * A + 2, k + 1, fun n => compileABO84ToPublished n (C n),
      fun n => (compileABO84ToPublished_spec n (hwf n)).1,
      fun n => compileABO84ToPublished_pure n (C n),
      fun _ => rfl,
      fun n => le_trans (compileABO84ToPublished_spec n (hwf n)).2.2.2.1 (hdep n),
      fun n => ?_,
      fun n w hw => ?_⟩
    · rw [(compileABO84ToPublished_spec n (hwf n)).2.2.1]
      have hCsz := hsz n
      have hpow_ge : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have hn2_pow : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      have hn2_le : n + 2 ≤ (n + 2) ^ (k + 1) := by
        conv_lhs => rw [← Nat.pow_one (n + 2)]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 * n + 2 + 2 * (C n).size
          ≤ 2 * (n + 2) + 2 * (A * (n + 2) ^ k) := by omega
        _ ≤ 2 * (n + 2) ^ (k + 1) + (2 * A) * (n + 2) ^ (k + 1) := by nlinarith
        _ = (2 * A + 2) * (n + 2) ^ (k + 1) := by ring
    · have hlen := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
      have hspec := (compileABO84ToPublished_spec n (hwf n)).2.2.2.2
        (HardnessVsRandomnessNW.wordToFinVec n w)
      rw [HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen] at hspec
      rw [hspec]
      exact hev n w hw
  · rintro ⟨d, A, k, P, hwf, hpure, hvc, hdep, hsz, hev⟩
    refine ⟨d, A, k, fun n => compilePublishedToABO84 n (P n),
      fun n => (compilePublishedToABO84_spec n (hwf n) (hpure n) (hvc n)).1,
      fun n => le_trans (compilePublishedToABO84_spec n (hwf n) (hpure n) (hvc n)).2.1 (hdep n),
      fun n => le_trans (compilePublishedToABO84_spec n (hwf n) (hpure n) (hvc n)).2.2.1 (hsz n),
      fun n w hw => ?_⟩
    have hlen := (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mp hw
    unfold evalWordCirc
    rw [(compilePublishedToABO84_spec n (hwf n) (hpure n) (hvc n)).2.2.2
      (HardnessVsRandomnessNW.wordToFinVec n w),
      HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen]
    exact hev n w hw

/-- Every `(1/2 + γ, 1/2 - γ)`-Promise Approximate Majority problem (`0 < γ ≤ 1/2`) is solved
by deterministic depth-`≤ 7`, size-`O_γ(n^5)`, `mod3`-free `AC0ParityLowerBound.AC0Circuit`s. -/
theorem abo84_approx_maj_in_published_pure_ac0 {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ (1 : ℚ) / 2) :
    ∃ A : Nat, 1 ≤ A ∧
      ∀ n : Nat, 1 ≤ n →
        ∃ P : AC0ParityLowerBound.AC0Circuit,
          P.WellFormed ∧ IsPurePublishedCircuit P ∧ P.varCount = n ∧
          P.depth ≤ 7 ∧ P.gates.length ≤ A * (n + 2) ^ 5 ∧
          (∀ w : Word, w.length = n → HasMajorFractionWord γ w → P.eval w = true) ∧
          (∀ w : Word, w.length = n → HasMinorFractionWord γ w → P.eval w = false) := by
  obtain ⟨A, hA1, hfam⟩ := abo84_approx_majority_in_ac0 hγ0 hγ1
  refine ⟨2 * A + 2, by omega, fun n hn => ?_⟩
  obtain ⟨C, hwf, hdep, hsz, hmaj, hmin⟩ := hfam n hn
  obtain ⟨hP_wf, hP_vc, hP_len, hP_dep, hP_ev⟩ := compileABO84ToPublished_spec n hwf
  refine ⟨compileABO84ToPublished n C, hP_wf, compileABO84ToPublished_pure n C, hP_vc,
    le_trans hP_dep hdep, ?_, fun w hlen hmw => ?_, fun w hlen hmw => ?_⟩
  · have hn2_le : n + 2 ≤ (n + 2) ^ 5 := by
      conv_lhs => rw [← Nat.pow_one (n + 2)]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hP_len]
    calc 2 * n + 2 + 2 * C.size
        ≤ 2 * (n + 2) + 2 * (A * (n + 2) ^ 5) := by omega
      _ ≤ 2 * (n + 2) ^ 5 + (2 * A) * (n + 2) ^ 5 := by nlinarith
      _ = (2 * A + 2) * (n + 2) ^ 5 := by ring
  · have hvec : HasMajorFraction γ (HardnessVsRandomnessNW.wordToFinVec n w) := by
      unfold HasMajorFraction HasMajorFractionWord at *
      rw [wtVec_wordToFinVec hlen, ← hlen]
      exact hmw
    have heq := hP_ev (HardnessVsRandomnessNW.wordToFinVec n w)
    rw [HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen] at heq
    rw [heq]
    exact hmaj _ hvec
  · have hvec : HasMinorFraction γ (HardnessVsRandomnessNW.wordToFinVec n w) := by
      unfold HasMinorFraction HasMinorFractionWord at *
      rw [wtVec_wordToFinVec hlen, ← hlen]
      exact hmw
    have heq := hP_ev (HardnessVsRandomnessNW.wordToFinVec n w)
    rw [HardnessVsRandomnessNW.finVecToWord_wordToFinVec hlen] at heq
    rw [heq]
    exact hmin _ hvec

/-- **Bridge 1 (`PNP.AC0ParityLowerBound`):**
Packages exact bidirectional equivalence `InAC0 ↔ InPublishedPureAC0` and
`InBPPAC0 ↔ InPublishedPureAC0`, deterministic pure `AC0Circuit` approximate majority
(`ApproxMaj_{1/6}`), unconditional `parityWord ∉ InPublishedPureAC0`, and the Razborov–Rudich
polynomial-method naturalization barrier. -/
theorem abo84_ac0_parity_bridge :
    (∀ L : Word → Bool, InAC0 L ↔ InPublishedPureAC0 L) ∧
    (∀ L : Word → Bool, InBPPAC0 L ↔ InPublishedPureAC0 L) ∧
    (∃ A : Nat, 1 ≤ A ∧
      ∀ n : Nat, 1 ≤ n →
        ∃ P : AC0ParityLowerBound.AC0Circuit,
          P.WellFormed ∧ IsPurePublishedCircuit P ∧ P.varCount = n ∧
          P.depth ≤ 7 ∧ P.gates.length ≤ A * (n + 2) ^ 5 ∧
          (∀ w : Word, w.length = n → HasMajorFractionWord ((1 : ℚ) / 6) w → P.eval w = true) ∧
          (∀ w : Word, w.length = n → HasMinorFractionWord ((1 : ℚ) / 6) w → P.eval w = false)) ∧
    ¬ InPublishedPureAC0 AC0ParityLowerBound.parityWord ∧
    (∀ {S : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F (fun _ => 2) →
      NaturalProofsBarrier.LargeDensity AC0ParityLowerBound.rsApproxProp (fun _ => 2) ∧
      (∀ d A k, AC0ParityLowerBound.UsefulAgainstAC0
        AC0ParityLowerBound.rsApproxProp d (fun n => A * (n + 2) ^ k)) ∧
      (NaturalProofsBarrier.UsefulAgainstBitSize AC0ParityLowerBound.rsApproxProp S →
        ¬ NaturalProofsBarrier.ConstructiveProperty AC0ParityLowerBound.rsApproxProp)) := by
  refine ⟨inAC0_iff_published_pure_ac0,
    fun L => (abo84_inBPPAC0_eq_inAC0 L).trans (inAC0_iff_published_pure_ac0 L),
    abo84_approx_maj_in_published_pure_ac0 (by norm_num) (by norm_num),
    ?_,
    fun F hSec => ?_⟩
  · rintro ⟨d, A, k, C, hwf, _, hvc, hdep, hsz, hev⟩
    exact AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hdep hsz hev
  · have hb := AC0ParityLowerBound.razborov_rudich_polynomial_method_barrier F hSec
    exact ⟨hb.1, hb.2.2.1, fun hUse => (hb.2.2.2.1 _ hb.1 hUse).2⟩

end AC0ParityBridge

/-! ## Section 2: `PNP.ThresholdAndNaturalProofsFrontier` Bridge (`RAC⁰ = AC⁰` vs. `TC⁰`) -/

section ThresholdFrontierBridge

/-- **Bridge 2 (`PNP.ThresholdAndNaturalProofsFrontier`):**
Unites the Ajtai–Ben-Or positive upper bounds (`BPP-AC⁰ = AC⁰ ⊆ AC⁰[3]`, `ApproxMaj_{1/6} ∈ AC⁰`,
and `Th_{O(log n)}^n ∈ AC⁰`) with the threshold-circuit frontier (`majWord ∉ AC⁰`,
`PARITY ∈ TC⁰ \ AC⁰[3]`, the depth-2 `MAJ ∘ LTF` exponential lower bound for `IP₂`, and the
depth-3 linear-size unit-weight `TC⁰` upper bound `ip2Word_in_TC0`). -/
theorem abo84_threshold_tc0_frontier_bridge :
    (∀ L : Word → Bool, InBPPAC0 L → ThresholdAndNaturalProofsFrontier.InAC0_3 L) ∧
    ¬ InAC0 majWord ∧
    (∃ A : Nat, 1 ≤ A ∧
      ∀ n : Nat, 1 ≤ n →
        ∃ C : AC0Circ n,
          C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ 5 ∧
          (∀ x : Fin n → Bool, HasMajorFraction ((1 : ℚ) / 6) x → C.eval x = true) ∧
          (∀ x : Fin n → Bool, HasMinorFraction ((1 : ℚ) / 6) x → C.eval x = false)) ∧
    (∀ c : Nat, ∃ A E : Nat, 1 ≤ A ∧
      ∀ n k : Nat, k ≤ c * Nat.log2 (n + 2) →
        ∃ C : AC0Circ n,
          C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ E ∧
          ∀ w ∈ ConstructiveKarpLipton.wordsOfLen n, evalWordCirc C w = thresholdWord k w) ∧
    (ThresholdAndNaturalProofsFrontier.InTC0 AC0ParityLowerBound.parityWord ∧
      ¬ ThresholdAndNaturalProofsFrontier.InAC0_3 AC0ParityLowerBound.parityWord) ∧
    (∀ (n W : Nat) (C : ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    ThresholdAndNaturalProofsFrontier.InTC0 ThresholdAndNaturalProofsFrontier.ip2Word :=
  ⟨fun L hBPP => inAC0_to_InAC0_3 ((abo84_inBPPAC0_eq_inAC0 L).mp hBPP),
   exact_maj_not_in_ac0,
   abo84_approx_majority_in_ac0 (by norm_num) (by norm_num),
   abo84_polylog_threshold_in_ac0,
   ⟨ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.1,
    ThresholdAndNaturalProofsFrontier.parity_separates_TC0_from_AC0_3.2.1⟩,
   fun n W C hW hcomp => (ThresholdAndNaturalProofsFrontier.ip2_depth2_tc0_exp_lower_bound
     n W C hW hcomp).2,
   ThresholdAndNaturalProofsFrontier.ip2Word_in_TC0⟩

end ThresholdFrontierBridge

/-! ## Section 3: `PNP.HardnessVsRandomnessNW` Bridge (Counting Identity & Derandomization Contrast) -/

section HardnessVsRandomnessBridge

/-- Exact rational bridge between `ProbAC0` acceptance probability `accProb C x` and the
choice-free exhaustive coin count `HardnessVsRandomnessNW.acceptCount`. -/
theorem accProb_eq_nw_acceptCount {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    accProb C x =
      (HardnessVsRandomnessNW.acceptCount r (fun ρ => C.eval (appendVec x ρ)) : ℚ) /
        (2 ^ r : ℚ) := by
  unfold accProb HardnessVsRandomnessNW.acceptCount
  congr 1
  norm_cast
  let l := (HardnessVsRandomnessNW.allFinVecs r).filter (fun ρ => C.eval (appendVec x ρ))
  have hnodup : l.Nodup := (HardnessVsRandomnessNW.allFinVecs_nodup r).filter _
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  congr 1
  ext ρ
  simp [l, List.mem_toFinset, HardnessVsRandomnessNW.mem_allFinVecs]

/-- **Bridge 3 (`PNP.HardnessVsRandomnessNW`):**
Links `accProb` identically to `HardnessVsRandomnessNW.acceptCount / 2^r` and contrasts
unconditional non-uniform Ajtai–Ben-Or derandomization (`RAC⁰ = AC⁰`) with conditional uniform
Nisan–Wigderson `prBPP` derandomization and its CAPP-to-lower-bound converse dichotomy. -/
theorem abo84_nw_derandomization_bridge :
    (∀ {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool),
      accProb C x =
        (HardnessVsRandomnessNW.acceptCount r (fun ρ => C.eval (appendVec x ρ)) : ℚ) /
          (2 ^ r : ℚ)) ∧
    (∀ L : Word → Bool,
      (InBPPAC0 L ↔ InAC0 L) ∧ (InRPAC0 L ↔ InAC0 L) ∧ (InLogGapRAC0 L ↔ InAC0 L)) ∧
    (∀ {n m d ℓ a s : Nat}, 1 ≤ m →
      ∀ {S : Fin m → Finset (Fin d)}, HardnessVsRandomnessNW.IsNWDesign m d ℓ a S →
      ∀ {f : (Fin ℓ → Bool) → Bool},
        HardnessVsRandomnessNW.IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
        ∀ {C : NearMaxCircuitAndLinearBounds.B2Circuit}, C.size ≤ s →
        ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
          HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L →
        ∀ x : Fin n → Bool, prom x →
          HardnessVsRandomnessNW.derandBPP n d m (HardnessVsRandomnessNW.nwGen S f) C x = L x) ∧
    (∀ {n G s scale invErr : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) → 4 * 2 ^ n < invErr →
      ∀ {est : NearMaxCircuitAndLinearBounds.B2Circuit → Nat},
        HardnessVsRandomnessNW.IsCAPPEstimatorB2 s scale invErr est →
      let isB2Avoid : Word → Bool := fun y =>
        !((ConstructiveKarpLipton.wordsOfLen (2 ^ n - 1)).map
          (NearMaxCircuitAndLinearBounds.b2TruthTableGen n G)).contains y
      (¬ NearMaxCircuitAndLinearBounds.HasB2Size isB2Avoid (2 ^ n) s) ∨
      ∃ y : Word, NearMaxCircuitAndLinearBounds.SolvesAvoid (fun _ => y)
        (NearMaxCircuitAndLinearBounds.b2TruthTableGen n G) (2 ^ n - 1) (2 ^ n) ∧
        ¬ NearMaxCircuitAndLinearBounds.HasB2Size
          (ConstructiveKarpLipton.evalTable n y) n G) :=
  ⟨fun C x => accProb_eq_nw_acceptCount C x,
   fun L => ⟨abo84_inBPPAC0_eq_inAC0 L, abo84_inRPAC0_eq_inAC0 L, abo84_inLogGapRAC0_eq_inAC0 L⟩,
   HardnessVsRandomnessNW.hardness_vs_randomness_synthesis.2.2.1,
   HardnessVsRandomnessNW.hardness_vs_randomness_synthesis.2.2.2⟩

end HardnessVsRandomnessBridge

/-! ## Section 4: `PNP.NisanZuckermanExtractorCore` Bridge (Uniform `Dist` & Extraction Contrast) -/

section ExtractorBridge

/-- Exact rational bridge between `ProbAC0` acceptance probability `accProb C x` and
`NisanZuckermanExtractorCore.probEvent` under `unifDist (Fin r → Bool)`. -/
theorem accProb_eq_nz_probEvent {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool) :
    accProb C x =
      NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
        (fun ρ => C.eval (appendVec x ρ)) := by
  unfold accProb NisanZuckermanExtractorCore.probEvent
  simp only [NisanZuckermanExtractorCore.unifDist_apply, Finset.sum_ite, Finset.sum_const,
    nsmul_eq_mul, mul_zero, add_zero, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

/-- Exact `repOR` product-probability law lifted directly to
`NisanZuckermanExtractorCore.probEvent (unifDist _)`. -/
theorem probEvent_repOR_unif {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed)
    (x : Fin n → Bool) :
    NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin (k * r) → Bool))
        (fun ρ => (repOR k C).eval (appendVec x ρ)) =
      1 - (1 - NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
        (fun ρ => C.eval (appendVec x ρ))) ^ k := by
  rw [← accProb_eq_nz_probEvent, ← accProb_eq_nz_probEvent]
  exact accProb_repOR k hwf x

/-- Exact `repAND` product-probability law lifted directly to
`NisanZuckermanExtractorCore.probEvent (unifDist _)`. -/
theorem probEvent_repAND_unif {n r : Nat} (k : Nat) {C : ProbAC0 n r} (hwf : C.WellFormed)
    (x : Fin n → Bool) :
    NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin (k * r) → Bool))
        (fun ρ => (repAND k C).eval (appendVec x ρ)) =
      (NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
        (fun ρ => C.eval (appendVec x ρ))) ^ k := by
  rw [← accProb_eq_nz_probEvent, ← accProb_eq_nz_probEvent]
  exact accProb_repAND k hwf x

/-- **Bridge 4 (`PNP.NisanZuckermanExtractorCore`):**
Connects `accProb` and its `repOR`/`repAND` independent-repetition laws to the finite-support
rational distribution calculus (`probEvent`, `unifDist`), alongside the Leftover Hash Lemma
for Toeplitz hashing (`toeplitzHash_lhl`) and the `2r`-wise independent polynomial-hash
concentration bound (`kWise_zero_prob_le`). -/
theorem abo84_nz_extractor_bridge :
    (∀ {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool),
      accProb C x =
        NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
          (fun ρ => C.eval (appendVec x ρ))) ∧
    (∀ {n r : Nat} (k : Nat) {C : ProbAC0 n r}, C.WellFormed → ∀ x : Fin n → Bool,
      NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin (k * r) → Bool))
          (fun ρ => (repOR k C).eval (appendVec x ρ)) =
        1 - (1 - NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
          (fun ρ => C.eval (appendVec x ρ))) ^ k ∧
      NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin (k * r) → Bool))
          (fun ρ => (repAND k C).eval (appendVec x ρ)) =
        (NisanZuckermanExtractorCore.probEvent
          (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
          (fun ρ => C.eval (appendVec x ρ))) ^ k) ∧
    (∀ {m n : Nat} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}, 0 ≤ ε →
      (2 : ℚ) ^ m * NisanZuckermanExtractorCore.colProb D ≤ 4 * ε ^ 2 →
      NisanZuckermanExtractorCore.tvDist
        (NisanZuckermanExtractorCore.lhlJointDist
          (NisanZuckermanExtractorCore.toeplitzHash (m := m) (n := n)) D)
        (NisanZuckermanExtractorCore.unifDist
          (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε) ∧
    (∀ {p r t : Nat} [Fact p.Prime], 1 ≤ r → t ≤ p → 1 ≤ t → ∀ (B : ZMod p → Bool),
      let μ : ℚ := NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (ZMod p)) B
      0 < μ →
      NisanZuckermanExtractorCore.probEvent
        (NisanZuckermanExtractorCore.unifDist (Fin (2 * r) → ZMod p))
        (fun a => decide (∀ u : Fin t,
          B (NisanZuckermanExtractorCore.polyEvalZMod a (u.1 : ZMod p)) = false)) ≤
        ((t : ℚ) ^ r * (r : ℚ) ^ (2 * r)) / ((t : ℚ) * μ) ^ (2 * r)) :=
  ⟨fun C x => accProb_eq_nz_probEvent C x,
   fun {_ _} k {_} hwf x => ⟨probEvent_repOR_unif k hwf x, probEvent_repAND_unif k hwf x⟩,
   fun {_ _} D {_} hε hcol => NisanZuckermanExtractorCore.toeplitzHash_lhl D hε hcol,
   fun hr ht htpos B hμ => NisanZuckermanExtractorCore.kWise_zero_prob_le hr ht htpos B hμ⟩

end ExtractorBridge

/-! ## Section 5: Master Atlas Synthesis & `PNP.GrandBarrierSynthesis` Bridge -/

section GrandBarrierBridge

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Master Unconditional Atlas Theorem (`probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis`):**
Unites all flagship theorems, sharpness boundaries, concrete verified witnesses, and all five
`PNP` cross-module bridges of Ajtai & Ben-Or (1984) (`doi:10.1145/800057.808715`) with zero
extra hypotheses:
1. Full `RAC⁰ = AC⁰` collapse (`InBPPAC0`, `InRPAC0`, `InRAC0Gap γ`, `InMultGapRAC0`,
   `InLogGapRAC0`) and exact bidirectional equivalence `InAC0 ↔ InPublishedPureAC0`.
2. Unconditional constant-depth deterministic algorithms: `(1/2 + γ, 1/2 - γ)`-Approximate
   Majority (`depth ≤ 7`, `O_γ(n^5)`) and `O(log n)` thresholds `Th_k^n` (`depth ≤ 7`, poly size).
3. Exact sharpness & concrete witnesses: `majWord ∉ AC⁰`, impossibility of amplifying an arbitrary
   `1/(4m)` additive gap around `1/2` in `AC⁰`, single-layer `OR`/`AND` impossibility for two-sided
   error, depth-2 `6`-gate `approxMaj8Witness`, and exact `AND_4(OR_3)` rational amplification.
4. `TC⁰` / `AC⁰[3]` frontier (`PARITY ∈ TC⁰ \ AC⁰[3]`, `IP₂` depth-2 exponential lower bound vs.
   depth-3 unit-weight `TC⁰` upper bound).
5. Derandomization & extractor bridges (`accProb = acceptCount / 2^r = probEvent (unifDist _)`,
   Nisan–Wigderson uniform `prBPP` derandomization + CAPP converse, Leftover Hash Lemma, and
   `2r`-wise independent polynomial-hash concentration).
6. Constructive circuit-lower-bound core from `GrandBarrierSynthesis` (active-variable SAT
   equivalence, Shannon diagonal `∉ P/poly`, and constructive `Σ₃^p` / `Σ₂^p` Kannan lower bounds). -/
theorem probabilistic_ac0_ajtai_ben_or_84_atlas_synthesis :
    -- (1) Full RAC⁰ = AC⁰ collapse & exact bidirectional AC0ParityLowerBound equivalence:
    ((∀ L : Word → Bool,
        (InBPPAC0 L ↔ InAC0 L) ∧
        (InRPAC0 L ↔ InAC0 L) ∧
        (∀ {γ : ℚ}, 0 < γ → γ ≤ 1 → (InRAC0Gap γ L ↔ InAC0 L)) ∧
        (InMultGapRAC0 L ↔ InAC0 L) ∧
        (InLogGapRAC0 L ↔ InAC0 L)) ∧
      (∀ L : Word → Bool, InAC0 L ↔ InPublishedPureAC0 L)) ∧
    -- (2) Deterministic AC⁰ Approximate Majority & O(log n) Thresholds:
    ((∀ {γ : ℚ}, 0 < γ → γ ≤ (1 : ℚ) / 2 →
        ∃ A : Nat, 1 ≤ A ∧
          ∀ n : Nat, 1 ≤ n →
            ∃ C : AC0Circ n,
              C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ 5 ∧
              (∀ x : Fin n → Bool, HasMajorFraction γ x → C.eval x = true) ∧
              (∀ x : Fin n → Bool, HasMinorFraction γ x → C.eval x = false)) ∧
      (∀ c : Nat, ∃ A E : Nat, 1 ≤ A ∧
        ∀ n k : Nat, k ≤ c * Nat.log2 (n + 2) →
          ∃ C : AC0Circ n,
            C.WellFormed ∧ C.depth ≤ 7 ∧ C.size ≤ A * (n + 2) ^ E ∧
            ∀ w ∈ ConstructiveKarpLipton.wordsOfLen n, evalWordCirc C w = thresholdWord k w)) ∧
    -- (3) Exact Sharpness & Concrete Verified Witnesses:
    (¬ InAC0 majWord ∧
      (¬ ∃ (d A k : Nat),
        ∀ (m : Nat), 1 ≤ m → ∀ {r : Nat} (C : ProbAC0 m r) (L : (Fin m → Bool) → Bool),
          C.WellFormed → C.depth ≤ 2 → C.size ≤ 16 * (m + 2) ^ 4 →
          TwoSidedErr C L ((1 : ℚ) / 2 - (1 : ℚ) / (4 * m : ℚ))
            ((1 : ℚ) / 2 + (1 : ℚ) / (4 * m : ℚ)) →
          ∃ (r' : Nat) (C' : ProbAC0 m r'),
            C'.WellFormed ∧ C'.depth ≤ d ∧ C'.size ≤ A * (m + 2) ^ k ∧
            TwoSidedErr C' L ((1 : ℚ) / 3) ((2 : ℚ) / 3)) ∧
      (approxMaj8Witness.WellFormed ∧ approxMaj8Witness.depth = 2 ∧
        approxMaj8Witness.size = 6 ∧
        (∀ x : Fin 8 → Bool, HasMajorFraction ((1 : ℚ) / 4) x →
          approxMaj8Witness.eval x = true) ∧
        (∀ x : Fin 8 → Bool, HasMinorFraction ((1 : ℚ) / 4) x →
          approxMaj8Witness.eval x = false)) ∧
      (∀ {n r : Nat} {C : ProbAC0 n r}, C.WellFormed →
        ∀ {Yes No : (Fin n → Bool) → Prop},
          PromiseTwoSidedErr C Yes No ((1 : ℚ) / 4) ((3 : ℚ) / 4) →
          let C' := repAND 4 (repOR 3 C)
          C'.WellFormed ∧ C'.depth ≤ C.depth + 2 ∧ C'.size = 12 * C.size + 5 ∧
          PromiseTwoSidedErr C' Yes No (1874161 / 16777216) (15752961 / 16777216) ∧
          ((1874161 : ℚ) / 16777216 < (1 : ℚ) / 8 ∧
            (15 : ℚ) / 16 < (15752961 : ℚ) / 16777216)) ∧
      (∃ B : ProbAC0 1 2, B.WellFormed ∧
        accProb B (fun _ => false) = (1 : ℚ) / 4 ∧
        accProb B (fun _ => true) = (3 : ℚ) / 4 ∧
        (∀ k ≥ 2, (1 : ℚ) / 3 < accProb (repOR k B) (fun _ => false)) ∧
        (∀ k ≥ 2, accProb (repAND k B) (fun _ => true) < (2 : ℚ) / 3))) ∧
    -- (4) TC⁰ / AC⁰[3] Frontier:
    ((ThresholdAndNaturalProofsFrontier.InTC0 AC0ParityLowerBound.parityWord ∧
        ¬ ThresholdAndNaturalProofsFrontier.InAC0_3 AC0ParityLowerBound.parityWord) ∧
      (∀ (n W : Nat) (C : ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
          C.eval (x ++ y) = ThresholdAndNaturalProofsFrontier.ip2 x y) →
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      ThresholdAndNaturalProofsFrontier.InTC0 ThresholdAndNaturalProofsFrontier.ip2Word) ∧
    -- (5) Derandomization & Extractor Bridges:
    ((∀ {n r : Nat} (C : ProbAC0 n r) (x : Fin n → Bool),
        accProb C x =
          (HardnessVsRandomnessNW.acceptCount r (fun ρ => C.eval (appendVec x ρ)) : ℚ) /
            (2 ^ r : ℚ) ∧
        accProb C x =
          NisanZuckermanExtractorCore.probEvent
            (NisanZuckermanExtractorCore.unifDist (Fin r → Bool))
            (fun ρ => C.eval (appendVec x ρ))) ∧
      (∀ {n m d ℓ a s : Nat}, 1 ≤ m →
        ∀ {S : Fin m → Finset (Fin d)}, HardnessVsRandomnessNW.IsNWDesign m d ℓ a S →
        ∀ {f : (Fin ℓ → Bool) → Bool},
          HardnessVsRandomnessNW.IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) f →
          ∀ {C : NearMaxCircuitAndLinearBounds.B2Circuit}, C.size ≤ s →
          ∀ {prom : (Fin n → Bool) → Prop} {L : (Fin n → Bool) → Bool},
            HardnessVsRandomnessNW.IsPromiseBPPCircuit n m C prom L →
          ∀ x : Fin n → Bool, prom x →
            HardnessVsRandomnessNW.derandBPP n d m (HardnessVsRandomnessNW.nwGen S f) C x = L x) ∧
      (∀ {m n : Nat} (D : NisanZuckermanExtractorCore.Dist (Fin n → Bool)) {ε : ℚ}, 0 ≤ ε →
        (2 : ℚ) ^ m * NisanZuckermanExtractorCore.colProb D ≤ 4 * ε ^ 2 →
        NisanZuckermanExtractorCore.tvDist
          (NisanZuckermanExtractorCore.lhlJointDist
            (NisanZuckermanExtractorCore.toeplitzHash (m := m) (n := n)) D)
          (NisanZuckermanExtractorCore.unifDist
            (((Fin (m + n) → Bool) × (Fin m → Bool)) × (Fin m → Bool))) ≤ ε)) ∧
    -- (6) GrandBarrierSynthesis Constructive Separations Core:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  obtain ⟨_, _, B, hB_wf, hB_f, hB_t, _, hB_or, _, hB_and⟩ :=
    abo84_single_layer_or_and_impossibility
  have hgb := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨⟨abo84_rac0_eq_ac0, inAC0_iff_published_pure_ac0⟩,
    ⟨fun hγ0 hγ1 => abo84_approx_majority_in_ac0 hγ0 hγ1, abo84_polylog_threshold_in_ac0⟩,
    ⟨exact_maj_not_in_ac0, abo84_inverse_n_additive_gap_around_half_impossible,
      approxMaj8Witness_spec, fun {_ _ _} hwf {_ _} herr => abo84_and4_or3_witness hwf herr,
      ⟨B, hB_wf, hB_f, hB_t, hB_or, hB_and⟩⟩,
    ⟨abo84_threshold_tc0_frontier_bridge.2.2.2.2.1,
      abo84_threshold_tc0_frontier_bridge.2.2.2.2.2.1,
      abo84_threshold_tc0_frontier_bridge.2.2.2.2.2.2⟩,
    ⟨fun C x => ⟨accProb_eq_nw_acceptCount C x, accProb_eq_nz_probEvent C x⟩,
      abo84_nw_derandomization_bridge.2.2.1,
      abo84_nz_extractor_bridge.2.2.1⟩,
    ⟨hgb.2.1, hgb.2.2.1⟩⟩

/-- **Four-Barrier Companion (`abo84_grand_barrier_companion`):**
Pairs the unconditional Ajtai–Ben-Or `RAC⁰ = AC⁰` collapse and exact `MAJ ∉ AC⁰` separation with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under `Entailment.Consistent Peano`
(relativization, Razborov–Rudich natural proofs vs. anti-largeness, indirect-diagonalization
time-space ceilings, and Williams / meta-complexity thresholds). -/
theorem abo84_grand_barrier_companion [Entailment.Consistent Peano] :
    (∀ L : Word → Bool,
      (InBPPAC0 L ↔ InAC0 L) ∧ (InRPAC0 L ↔ InAC0 L) ∧ (InLogGapRAC0 L ↔ InAC0 L) ∧
      (InAC0 L ↔ InPublishedPureAC0 L)) ∧
    ¬ InAC0 majWord ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) := by
  have hfour := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun L => ⟨abo84_inBPPAC0_eq_inAC0 L, abo84_inRPAC0_eq_inAC0 L,
      abo84_inLogGapRAC0_eq_inAC0 L, inAC0_iff_published_pure_ac0 L⟩,
    exact_maj_not_in_ac0,
    hfour.2.1.1,
    ⟨hfour.1.1.2.1, hfour.1.1.2.2.1, hfour.1.1.2.2.2.1, hfour.1.1.2.2.2.2.1⟩,
    hfour.2.2.2.1⟩

end GrandBarrierBridge

end PNP.ProbabilisticAC0AjtaiBenOr84Atlas
