/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MullerPichProvableLBCore
import PNP.Depth3TC0AndPRFFrontier
import PNP.PichSanthanamMetaComplexity
import PNP.RazborovUnprovabilityBarrier
import PNP.ProofComplexityGenerators

/-!
# Bounded-Arithmetic Natural-Proofs Phase Transition (`AC⁰` / Monotone vs. `Depth-3 TC⁰` / `P/poly`)

Building on `PNP.MullerPichProvableLBCore`, this module establishes the sharp two-sided
phase transition of Razborov (1995) and Müller–Pich (2020, *Annals of Pure and Applied Logic* /
`ECCC TR17-144`) between feasibly provable weak circuit lower bounds and conditionally unprovable
strong lower bounds:

1. **Section 1 — Feasible Witness Extraction (`APC₁` Refuters) & Unconditional Non-PRF Theorems:**
   - Applies Jeřábek's `APC₁` randomized/`dWPHP` witnessing (`apc1_lb_extracts_randomized_refuter`)
     to extract polynomial-time (`BMPolyTimeFn`) counterexample refuters against small `AC⁰`
     circuits on `PARITY` (`apc1_extracts_ac0_parity_refuter`) and small monotone circuits on
     `CLIQUE` (`apc1_extracts_monotone_clique_refuter`).
   - Proves why these constructive refuters do **not** contradict Razborov–Rudich natural proofs
     (`PNP.NaturalProofsBarrier`): `AC⁰` fails unconditionally to support cryptographic PRFs via
     Razborov–Smolensky approximation (`no_ac0_prf_unconditional`), and `MonotoneCircuit` fails
     unconditionally via the 2-query `O(1)` monotonicity test (`monotoneBreakTable`, hitting `0`
     monotone circuits and `1 / 4` of all truth tables, `no_monotone_prf_unconditional`) plus
     failure of approximator closure under negation (`parity_linear_interp_vs_monotone_inapprox`).
2. **Section 2 — Sharp Bounded-Arithmetic Phase Transition:**
   - `muller_pich_bounded_arithmetic_phase_transition` pins the exact threshold between:
     * **Below the PRF threshold** (`DNF`/`CNF`, `AC⁰`, `Monotone`, `Depth-2 Poly-Weight TC⁰`):
       unconditional explicit superpolynomial lower bounds with feasible `PV₁` / `APC₁` proofs and
       constructive refuter extraction; and
     * **At and above the PRF threshold** (`Depth-3 TC⁰`, `P/poly`): conditional unprovability of
       natural / `dWPHP` lower bounds in `PV₁` and `APC₁` under `TC⁰`-PRF / `P/poly`-PRF security
       (`Depth3TC0AndPRFFrontier` and `PichSanthanamMetaComplexity`).
3. **Section 3 — Proof-Complexity `tt(f, s)` Phase Transition Corollary:**
   - `muller_pich_tt_proof_complexity_phase_transition` translates the bounded-arithmetic dichotomy
     to propositional truth-table tautologies `tt(f, s)` (`pich_santhanam_2021_ef_tfnp_tt_bridge`,
     `ef_tfnp_ttGen_natural_proofs_barrier`, `bounded_arith_tt_succinct_arg_equivalence`, and
     `dagRes_cliqueColoring_exp_lower_bound`).
-/

namespace PNP.MullerPichBoundedArithPhaseTransition

open PNP.MullerPichProvableLBCore
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding Word
open PNP.APC1ApproxCounting
open PNP.RazborovUnprovability
open PNP.PichSanthanamUnprov
open PNP.PichSanthanamMetaComplexity
open PNP.AC0ParityLowerBound
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (MonotoneCircuit InterpCircuit)
open PNP.MonotoneKWAndRazborovBarrier
open PNP.Depth3TC0AndPRFFrontier
open PNP.KPTStudentTeacherAndT12PLS (natToBits evalQFPure)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn)

/-! ## Section 1: `APC₁` Refuter Extraction & Unconditional Non-PRF Theorems -/

section RefutersAndNonPRF

/-- **Constructive `APC₁` Refuter Extraction for `AC⁰` `PARITY`
(`apc1_extracts_ac0_parity_refuter`):**
From any `PV1DWPHPProof` witnessing a counterexample to `evalCircuitNat C x = parityPV1(x)` for
circuits of size `≤ sizeBd(N)`, Jeřábek's `APC₁` witnessing extracts a clocked polynomial-time
`BinaryMachine` transducer (`BMPolyTimeFn`) `B_amp` computing an amplified randomized refuter
`refFn` failing with probability `≤ 2 ^ (-t)`, complementing the unconditional `≥ 1 / 8`
`AC⁰` discrepancy refuters (`findParityDNFDisagreement`, `ttFindAC0ParityDisagreement`, and
`ac0_parity_dwphp_trial_compression`). -/
theorem apc1_extracts_ac0_parity_refuter
    (sizeBd : PV1Func false 1)
    (π : PV1DWPHPProof false [] [] (lbTargetQF parityPV1 sizeBd))
    (t : Nat) :
    (∃ (B_amp : PolyBound) (refFn : PV1Func false 2),
      BMPolyTimeFn
        (fun w => natToBits (evalPV1Pure refFn (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec w))) ∧
      ∀ (N C N_bits : Nat),
        C ≤ evalPV1Pure sizeBd (fun _ => N) →
        B_amp.eval (bitLen (pairNat N C)) ≤ N_bits →
        2 ^ t *
          ((List.range (2 ^ N_bits)).filter (fun coins =>
            let x := evalPV1Pure refFn (consEnv coins (fun _ => pairNat N C))
            !(decide (x ≤ N ∧
              evalCircuitNat C x ≠ evalPV1Pure parityPV1 (fun _ => x))))).length ≤
          (2 ^ N_bits)) ∧
    (∀ {n ℓ : Nat} (_hℓ : 1 ≤ ℓ) (s : Nat) (C : AC0Circuit),
      C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      ttFindAC0ParityDisagreement n C ∈ wordsOfLen n ∧
      C.eval (ttFindAC0ParityDisagreement n C) ≠
        parityWord (ttFindAC0ParityDisagreement n C) ∧
      2 ^ s * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length ^ (8 * s) ≤
        (2 ^ n) ^ (8 * s)) := by
  refine ⟨apc1_lb_extracts_randomized_refuter π t, fun hℓ s C hwf hvc hsz hdeg => ?_⟩
  have htt := pv1_tt_proves_ac0_parity_lb.1 hℓ C hwf hvc hsz hdeg
  exact ⟨htt.1, htt.2, ac0_parity_dwphp_trial_compression hℓ s C hwf hvc hsz hdeg⟩

/-- **Constructive `APC₁` Refuter Extraction for Monotone `CLIQUE`
(`apc1_extracts_monotone_clique_refuter`):**
From any `PV1DWPHPProof` witnessing a counterexample against `cliqueFn` for circuits of size
`≤ sizeBd(N)`, `APC₁` extracts a polynomial-time (`BMPolyTimeFn`) amplified randomized refuter
with failure probability `≤ 2 ^ (-s)`, complementing the unconditional monotone sunflower
`4 * k_amp`-trial compression refuter (`monotone_clique_dwphp_trial_compression`) and deterministic
truth-table finder (`ttFindMonotoneCliqueDisagreement`). -/
theorem apc1_extracts_monotone_clique_refuter
    (cliqueFn sizeBd : PV1Func false 1)
    (π : PV1DWPHPProof false [] [] (lbTargetQF cliqueFn sizeBd))
    (s : Nat) :
    (∃ (B_amp : PolyBound) (refFn : PV1Func false 2),
      BMPolyTimeFn
        (fun w => natToBits (evalPV1Pure refFn (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec w))) ∧
      ∀ (N C N_bits : Nat),
        C ≤ evalPV1Pure sizeBd (fun _ => N) →
        B_amp.eval (bitLen (pairNat N C)) ≤ N_bits →
        2 ^ s *
          ((List.range (2 ^ N_bits)).filter (fun coins =>
            let x := evalPV1Pure refFn (consEnv coins (fun _ => pairNat N C))
            !(decide (x ≤ N ∧
              evalCircuitNat C x ≠ evalPV1Pure cliqueFn (fun _ => x))))).length ≤
          (2 ^ N_bits)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ (k_amp : Nat) (C : MonotoneCircuit (n * n)),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      let z := ttFindMonotoneCliqueDisagreement n k C
      ((hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true)) ∧
      (2 ^ k_amp * ((allKCliques n k).filter (fun S => C.eval (cliqueAssign S))).card ^ (4 * k_amp) ≤
          (n.choose k) ^ (4 * k_amp) ∨
        2 ^ k_amp * ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
            (fun col => !C.eval (coloringAssign col))).card ^ (4 * k_amp) ≤
          ((k - 1) ^ n) ^ (4 * k_amp))) := by
  refine ⟨apc1_lb_extracts_randomized_refuter π s, fun ht hn k_amp C hsz => ?_⟩
  exact ⟨pv1_tt_proves_monotone_clique_lb.1 ht hn C hsz,
    monotone_clique_dwphp_trial_compression ht hn k_amp C hsz⟩

/-- **Unconditional Non-PRF Theorem for `AC⁰` (`no_ac0_prf_unconditional`):**
Why `apc1_extracts_ac0_parity_refuter` does **not** violate Razborov–Rudich natural-proofs
unprovability: Razborov–Smolensky low-degree `F₃`-polynomial approximation defines an explicit
`1 / 2`-dense property (`rsApproxProp`) that vanishes on all polynomial-size `AC⁰` circuits
(`rsApproxProp_usefulAgainstAC0`), distinguishes every candidate `AC0PRFEnsemble` from random
with `0` hits on the ensemble (`ac0_prf_distinguished`), and witnesses `PARITY ∉ AC⁰`
(`parity_not_in_AC0`). -/
theorem no_ac0_prf_unconditional :
    (∀ n : Nat,
      2 ^ 2 ^ n ≤ 2 * PNP.NaturalProofsBarrier.uniformHits rsApproxProp n) ∧
    (∀ d A k : Nat, UsefulAgainstAC0 rsApproxProp d (fun n => A * (n + 2) ^ k)) ∧
    (∀ (d A k : Nat) (F : AC0PRFEnsemble d (fun n => A * (n + 2) ^ k)),
      ∃ n₀ : Nat, ∀ n ≥ n₀,
        ac0PrfHits F rsApproxProp n = 0 ∧
        2 ^ 2 ^ n ≤ 2 * PNP.NaturalProofsBarrier.uniformHits rsApproxProp n ∧
        2 ^ 2 ^ n * F.seedCount n ≤
          2 * (PNP.NaturalProofsBarrier.uniformHits rsApproxProp n * F.seedCount n -
            ac0PrfHits F rsApproxProp n * 2 ^ 2 ^ n)) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n : Nat, (C n).WellFormed) →
      (∀ n : Nat, (C n).varCount = n) →
      (∀ n : Nat, (C n).depth ≤ d) →
      (∀ n : Nat, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ ∀ n : Nat, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x) :=
  ⟨fun n => rsApproxProp_largeDensity n,
   fun d A k => rsApproxProp_usefulAgainstAC0 d A k,
   fun d A k F => ac0_prf_distinguished d A k F,
   fun d A k C hwf hvc hd hsz => parity_not_in_AC0 d A k C hwf hvc hd hsz⟩

/-- Canonical `O(1)` monotonicity distinguisher on Boolean truth tables `T : Fin (2 ^ n) → Bool`:
returns `true` iff the all-`false` entry `0` maps to `true` and the all-`true` entry `2 ^ n - 1`
maps to `false`. -/
def monotoneBreakTable (n : Nat) (T : Fin (2 ^ n) → Bool) : Bool :=
  (T ⟨0, Nat.two_pow_pos n⟩ == true) &&
    (T ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by decide)⟩ == false)

/-- Evaluating the little-endian binary index `∑ i, (if x i then 2 ^ i else 0)` of `x : Assignment n`. -/
def evalAssignIndex (n : Nat) (x : Assignment n) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + if x i then 2 ^ i.val else 0) 0

private theorem foldl_const_false {n : Nat} : ∀ (l : List (Fin n)) (acc : Nat),
    l.foldl (fun a i => a + if (fun _ : Fin n => false) i then 2 ^ i.val else 0) acc = acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons _ l ih => intro acc; exact ih acc

private theorem evalAssignIndex_allFalse (n : Nat) :
    evalAssignIndex n (fun _ => false) = 0 :=
  foldl_const_false (List.finRange n) 0

private theorem foldl_pow2_eq : ∀ (m : Nat) (f : Fin m → Nat) (acc : Nat),
    (∀ i, f i = 2 ^ i.val) →
    (List.finRange m).foldl (fun a i => a + f i) acc = acc + (2 ^ m - 1) := by
  intro m
  induction m with
  | zero => intro f acc _; simp
  | succ m ih =>
      intro f acc hf
      rw [List.finRange_succ_last, List.foldl_concat, List.foldl_map]
      have hih := ih (fun i => f i.castSucc) acc (fun i => by simp [hf])
      rw [hih, hf (Fin.last m), Fin.val_last]
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hsucc : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem evalAssignIndex_allTrue (n : Nat) :
    evalAssignIndex n (fun _ => true) = 2 ^ n - 1 := by
  dsimp only [evalAssignIndex]
  simpa only [↓reduceIte, Nat.zero_add] using
    foldl_pow2_eq n (fun i => if true then 2 ^ i.val else 0) 0 (fun _ => rfl)

private theorem foldl_assign_bound : ∀ (m : Nat) (x : Nat → Bool) (acc : Nat),
    (List.finRange m).foldl (fun a (i : Fin m) => a + if x i.val then 2 ^ i.val else 0) acc ≤
      acc + (2 ^ m - 1) := by
  intro m
  induction m with
  | zero => intro x acc; simp
  | succ m ih =>
      intro x acc
      rw [List.finRange_succ_last, List.foldl_concat, List.foldl_map]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hih := ih x acc
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hsucc : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ, Nat.mul_two]
      cases x m
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

private theorem foldl_eq_of_pointwise {α : Type*} (l : List α)
    (f g : Nat → α → Nat) (h : ∀ a x, f a x = g a x) :
    ∀ acc, l.foldl f acc = l.foldl g acc := by
  induction l with
  | nil => intro acc; rfl
  | cons x l ih =>
      intro acc
      simp only [List.foldl_cons, h acc x]
      exact ih (g acc x)

private theorem evalAssignIndex_lt (n : Nat) (x : Assignment n) :
    evalAssignIndex n x < 2 ^ n := by
  dsimp only [evalAssignIndex]
  let xb : Nat → Bool := fun k => if hk : k < n then x ⟨k, hk⟩ else false
  have hcongr : (List.finRange n).foldl (fun acc (i : Fin n) => acc + if x i then 2 ^ i.val else 0) 0 =
      (List.finRange n).foldl (fun a (i : Fin n) => a + if xb i.val then 2 ^ i.val else 0) 0 :=
    foldl_eq_of_pointwise (List.finRange n) _ _ (fun a i => by simp only [xb, i.isLt, ↓reduceDIte]) 0
  rw [hcongr]
  have hb := foldl_assign_bound n xb 0
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Exact `1 / 4` density of `monotoneBreakTable n` over all `2 ^ (2 ^ n)` truth tables when
`1 ≤ n`: `4 * |{T : Fin (2 ^ n) → Bool | monotoneBreakTable n T = true}| = 2 ^ (2 ^ n)`. -/
theorem monotoneBreakTable_density {n : Nat} (hn : 1 ≤ n) :
    4 * (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => monotoneBreakTable n T = true)).card =
      2 ^ (2 ^ n) := by
  let idx0 : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  let idx1 : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by decide)⟩
  have h2n : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hne : idx0 ≠ idx1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [idx0, idx1] at hv
    omega
  let Q : Bool → Bool → Finset (Fin (2 ^ n) → Bool) := fun b₀ b₁ =>
    Finset.univ.filter (fun T => T idx0 = b₀ ∧ T idx1 = b₁)
  have hQ_eq : ∀ b₀ b₁ : Bool, (Q b₀ b₁).card = (Q true false).card := by
    intro b₀ b₁
    refine Finset.card_bij (fun T _ => Function.update (Function.update T idx0 true) idx1 false)
      ?_ ?_ ?_
    · intro T _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp only [Function.update, hne, ↓reduceDIte]
      · simp only [Function.update, ↓reduceDIte]
    · intro T₁ h₁ T₂ h₂ heq
      have h1 := (Finset.mem_filter.mp h₁).2
      have h2 := (Finset.mem_filter.mp h₂).2
      funext i
      by_cases hi1 : i = idx1
      · subst hi1; exact h1.2.trans h2.2.symm
      · by_cases hi0 : i = idx0
        · subst hi0; exact h1.1.trans h2.1.symm
        · have hv := congrFun heq i
          simpa only [Function.update, hi1, hi0, ↓reduceDIte] using hv
    · intro U hU
      have hU' := (Finset.mem_filter.mp hU).2
      refine ⟨Function.update (Function.update U idx0 b₀) idx1 b₁,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp only [Function.update, hne, ↓reduceDIte]
      · simp only [Function.update, ↓reduceDIte]
      · funext i
        by_cases hi1 : i = idx1
        · subst hi1; simpa [Function.update] using hU'.2.symm
        · by_cases hi0 : i = idx0
          · subst hi0; simp only [Function.update, hne, ↓reduceDIte]; exact hU'.1.symm
          · simp only [Function.update, hi1, hi0, ↓reduceDIte]
  have huniv_eq : (Finset.univ : Finset (Fin (2 ^ n) → Bool)).card =
      (Q false false).card + (Q false true).card + (Q true false).card + (Q true true).card := by
    have hsplit0 : (Finset.univ : Finset (Fin (2 ^ n) → Bool)).card =
        (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = false)).card +
        (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = true)).card := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ n) → Bool))) (p := fun T => T idx0 = false)
      have heq : Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => ¬ (T idx0 = false)) =
          Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = true) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
      rw [heq] at hp
      exact hp.symm
    have hsplitF : (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = false)).card =
        (Q false false).card + (Q false true).card := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = false))
        (p := fun T => T idx1 = false)
      have h1 : (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = false)).filter
          (fun T => T idx1 = false) = Q false false := by
        ext T; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = false)).filter
          (fun T => ¬ (T idx1 = false)) = Q false true := by
        ext T; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
      rw [h1, h2] at hp
      exact hp.symm
    have hsplitT : (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = true)).card =
        (Q true false).card + (Q true true).card := by
      have hp := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = true))
        (p := fun T => T idx1 = false)
      have h1 : (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = true)).filter
          (fun T => T idx1 = false) = Q true false := by
        ext T; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => T idx0 = true)).filter
          (fun T => ¬ (T idx1 = false)) = Q true true := by
        ext T; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
      rw [h1, h2] at hp
      exact hp.symm
    omega
  have hQtf : Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => monotoneBreakTable n T = true) =
      Q true false := by
    ext T
    simp only [Q, monotoneBreakTable, idx0, idx1, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, beq_iff_eq]
  rw [hQtf]
  rw [hQ_eq false false, hQ_eq false true, hQ_eq true true] at huniv_eq
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at huniv_eq
  omega

/-- **Unconditional Non-PRF Theorem for `MonotoneCircuit` (`no_monotone_prf_unconditional`):**
1. **`O(1)` Distinguisher (`monotoneBreakTable`):** On the truth table `T` of ANY
   `MonotoneCircuit n` `C` (evaluated at `evalAssignIndex`), `monotoneBreakTable n T = false`
   (`0` hits on all monotone circuits of any size), whereas `monotoneBreakTable n` accepts exact
   `1 / 4` of all truth tables (`4 * count = 2 ^ (2 ^ n)` for `1 ≤ n`).
2. **Negation-Gate Barrier (`parity_linear_interp_vs_monotone_inapprox`):** General Boolean
   circuits compute `parityFn m` in linear size (`O(m)` gates) while every `MonotoneCircuit m`
   errs on at least `2 ^ (m - 2)` inputs. -/
theorem no_monotone_prf_unconditional :
    (∀ {n : Nat} (C : MonotoneCircuit n) (T : Fin (2 ^ n) → Bool),
      (∀ x : Assignment n, T ⟨evalAssignIndex n x, evalAssignIndex_lt n x⟩ = C.eval x) →
      monotoneBreakTable n T = false) ∧
    (∀ {n : Nat}, 1 ≤ n →
      4 * (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => monotoneBreakTable n T = true)).card =
        2 ^ (2 ^ n)) ∧
    (∀ {n : Nat} (C : MonotoneCircuit n),
      !(C.eval (fun _ => false) == true && C.eval (fun _ => true) == false) = true) ∧
    (∀ {m : Nat}, 2 ≤ m →
      (∃ C : InterpCircuit m, C.gates.length ≤ 4 * m ∧
        ∀ x : Assignment m, C.eval x = parityFn m x) ∧
      ∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter (fun x : Assignment m => C.eval x ≠ parityFn m x)).card) := by
  refine ⟨?_, fun hn => monotoneBreakTable_density hn, ?_, ?_⟩
  · intro n C T hT
    have h0 := hT (fun _ => false)
    have h1 := hT (fun _ => true)
    have hidx0 : (⟨evalAssignIndex n (fun _ => false), evalAssignIndex_lt n _⟩ : Fin (2 ^ n)) =
        ⟨0, Nat.two_pow_pos n⟩ := Fin.ext (evalAssignIndex_allFalse n)
    have hidx1 : (⟨evalAssignIndex n (fun _ => true), evalAssignIndex_lt n _⟩ : Fin (2 ^ n)) =
        ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) (by decide)⟩ :=
      Fin.ext (evalAssignIndex_allTrue n)
    rw [hidx0] at h0
    rw [hidx1] at h1
    dsimp only [monotoneBreakTable]
    rw [h0, h1]
    cases hf : C.eval (fun _ => false) with
    | false => rfl
    | true =>
        have ht : C.eval (fun _ => true) = true :=
          C.eval_monotone (fun _ h => by cases h) hf
        rw [ht]
        rfl
  · intro n C
    cases hf : C.eval (fun _ => false) with
    | false => rfl
    | true =>
        have ht : C.eval (fun _ => true) = true :=
          C.eval_monotone (fun _ h => by cases h) hf
        rw [ht]
        rfl
  · intro m hm
    obtain ⟨hlin, hmono⟩ := parity_linear_interp_vs_monotone_inapprox hm
    refine ⟨⟨parityInterpCircuit m, Nat.le_of_eq hlin.2.1, hlin.2.2⟩, hmono⟩

end RefutersAndNonPRF

/-! ## Section 2: Sharp Bounded-Arithmetic Phase Transition -/

section PhaseTransition

/-- **Bounded-Arithmetic Natural-Proofs Phase Transition Theorem
(`muller_pich_bounded_arithmetic_phase_transition`):**
Establishes the sharp two-sided dichotomy of Razborov (1995) and Müller–Pich (2020) across the
PRF threshold:
1. **Below the PRF Threshold (Feasibly Provable & Constructively Refutable):**
   - `DNF`/`CNF` `PARITY`: `O(|C| · n)` `PV₁`-witnessed lower bound (`findParityDNFDisagreement`),
   - `AC⁰` `PARITY`: `≥ 1 / 8` discrepancy, `PV₁` truth-table lower bound
     (`ttFindAC0ParityDisagreement`), succinct `APC₁` `dWPHP` compression, and unconditional
     non-PRF (`no_ac0_prf_unconditional`),
   - `Monotone` `CLIQUE` & `PARITY`: `≥ 1 / 2`-clique / `≥ 1 / 4`-coloring discrepancy, `PV₁`
     truth-table lower bound (`ttFindMonotoneCliqueDisagreement`), succinct `APC₁` `dWPHP`
     compression, and unconditional non-PRF (`no_monotone_prf_unconditional`),
   - `Depth-2 Poly-Weight TC⁰`: exponential `IP₂` separation below the `Depth-3 TC⁰` PRF threshold
     (`depth2_vs_depth3_prf_sharpness.1` and `g10_chokepoint2b_depth3_tc0_barrier_and_evasion.1`).
2. **At and Above the PRF Threshold (Conditionally Unprovable in `PV₁` and `APC₁`):**
   - `Depth-3 TC⁰`: under `F : TC0Depth3PRF A k invDenom`, no natural (`ConstructiveProperty` +
     `LargeDensity`) property is `UsefulAgainstDepth3TC0`, `UsefulAgainstTC0 d` (`d ≥ 3`), or
     `UsefulAgainstBitSize (tc0CompiledPolyBound A k)` (`no_natural_proof_against_depth3_tc0_under_prf`),
   - `P/poly` in `APC₁` & `PV₁`: under `DemiSecurePRF` / `PRFSecure` / small-circuit realizability,
     neither natural circuit lower bounds `tableLBForm premise sizeBd` (`APC1Proof`) nor
     positive-fraction `dWPHP` counting bounds `avgLbProbForm f sizeBd num den` (`PV1APC1Proof`)
     are provable (`apc1_cannot_prove_natural_lb_under_prf`,
     `pv1_apc1_cannot_prove_prob_lb_of_small_circuit`). -/
theorem muller_pich_bounded_arithmetic_phase_transition :
    (∀ {n : Nat} (hn : 1 ≤ n) (f : DNF n),
      f.length < 2 ^ (n - 1) →
      f.eval (findParityDNFDisagreement hn f) ≠ parityVec (findParityDNFDisagreement hn f)) ∧
    (∀ {n ℓ : Nat} (_hℓ : 1 ≤ ℓ) (t : Nat) (C : AC0Circuit),
      C.WellFormed → C.varCount = n →
      8 * C.gates.length ≤ 3 ^ ℓ →
      16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1 →
      ttFindAC0ParityDisagreement n C ∈ wordsOfLen n ∧
      C.eval (ttFindAC0ParityDisagreement n C) ≠
        parityWord (ttFindAC0ParityDisagreement n C) ∧
      2 ^ t * ((wordsOfLen n).filter (fun x => decide (C.eval x = parityWord x))).length ^ (8 * t) ≤
        (2 ^ n) ^ (8 * t)) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n → ∀ (s : Nat) (C : MonotoneCircuit (n * n)),
      2 * C.size ≤ 2 ^ t →
      let k := t ^ 2 + 1
      let z := ttFindMonotoneCliqueDisagreement n k C
      ((hasClique n k z ∧ C.eval z = false) ∨ (¬ hasClique n k z ∧ C.eval z = true)) ∧
      (2 ^ s * ((allKCliques n k).filter (fun S => C.eval (cliqueAssign S))).card ^ (4 * s) ≤
          (n.choose k) ^ (4 * s) ∨
        2 ^ s * ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
            (fun col => !C.eval (coloringAssign col))).card ^ (4 * s) ≤
          ((k - 1) ^ n) ^ (4 * s))) ∧
    (InDepth3TC0 (keyedDepth3TC0Family []) ∧ ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])) ∧
    (∀ {A k : Nat} {invDenom : Nat → Nat},
      TC0Depth3PRF A k invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            UsefulAgainstDepth3TC0 P A k) ∧
        (∀ d : Nat, 3 ≤ d →
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              UsefulAgainstTC0 P d A k))) ∧
    (∀ (sizeBd : PV1Func false 1) (F : CodePRF fun N => evalPV1Pure sizeBd fun _ => N)
      {invDenom : Nat → Nat},
      DemiSecurePRF F IsSigma0bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma0b premise = true →
      PNP.NaturalProofsBarrier.LargeDensity (tableSigma0bProp premise) invDenom →
      ¬ APC1Proof [] [tableLBForm premise sizeBd]) ∧
    (∀ {f sizeBd : PV1Func false 1} {num den a C : Nat},
      1 ≤ num → C ≤ evalPV1Pure sizeBd (fun _ => a) →
      (∀ x < 2 ^ bitLen a, evalCircuitNat C x = evalPV1Pure f (fun _ => x)) →
      ¬ PV1APC1Proof [] [avgLbProbForm f sizeBd num den] PV1QFFormula.bot) := by
  refine ⟨fun hn f h => findParityDNFDisagreement_spec hn f (Or.inl h),
    fun hℓ t C hwf hvc hsz hdeg => ?_,
    fun ht hn s C hsz => ?_,
    g10_chokepoint2b_depth3_tc0_barrier_and_evasion.1.2.2,
    fun F P => ⟨(no_natural_proof_against_depth3_tc0_under_prf F P).1,
      (no_natural_proof_against_depth3_tc0_under_prf F P).2.1⟩,
    fun sizeBd F {invDenom} hDemi premise hSig hLarge =>
      (apc1_cannot_prove_natural_lb_under_prf sizeBd).1 F hDemi premise hSig hLarge,
    fun hnum hC hcomp => pv1_apc1_cannot_prove_prob_lb_of_small_circuit hnum hC hcomp⟩
  · have htt := pv1_tt_proves_ac0_parity_lb.1 hℓ C hwf hvc hsz hdeg
    exact ⟨htt.1, htt.2, ac0_parity_dwphp_trial_compression hℓ t C hwf hvc hsz hdeg⟩
  · exact ⟨pv1_tt_proves_monotone_clique_lb.1 ht hn C hsz,
      monotone_clique_dwphp_trial_compression ht hn s C hsz⟩

end PhaseTransition

/-! ## Section 3: Proof-Complexity `tt(f, s)` Phase Transition Corollary -/

section TTProofComplexity

/-- **Proof-Complexity `tt(f, s)` Phase Transition Corollary
(`muller_pich_tt_proof_complexity_phase_transition`):**
Translates the bounded-arithmetic dichotomy into propositional proof complexity over `tt(f, s)`:
1. **Short Weak-Class Truth-Table Witnessing & Monotone Interpolation Separation:**
   - Below the PRF threshold, `ttFindAC0ParityDisagreement` and `ttFindMonotoneCliqueDisagreement`
     yield deterministic polynomial-in-`2 ^ n` counterexamples alongside formal `PV1SeqProof` /
     `PV1DWPHPProof` truth-table derivations (`pv1_tt_proves_ac0_parity_lb`,
     `pv1_tt_proves_monotone_clique_lb`) and exponential `DAGRes` separation on
     `cliqueColoringSplitCNF` (`dagRes_cliqueColoring_exp_lower_bound`).
2. **Conditional `EF` / `⟨EF, R⟩` Hardness & Bounded-Arithmetic Equivalence for `P/poly`:**
   - Every `EF` proof of `witnessFailureCNF (ttDisagreeSigma1 G hG f)` reconstructs an explicit
     polynomial-size counterexample circuit (`pich_santhanam_2021_ef_tfnp_tt_bridge.2.1`);
   - Under `PRFSecure` ensembles, no constructive `LargeDensity` property certifies `s`-gate
     lower bounds in `⟨EF, R⟩` (`ef_tfnp_ttGen_natural_proofs_barrier`);
   - `PV₁` and `APC₁` consistency and equivalence between unprovability of `S`-lower bounds on
     `tt(f, s)` and soundness against provable adversaries (`bounded_arith_tt_succinct_arg_equivalence`). -/
theorem muller_pich_tt_proof_complexity_phase_transition :
    (∀ (evalTT : PV1Func false 2) (sizeBd ttFn witFn : PV1Func false 1),
      let cert : PV1QFFormula false 1 :=
        .impl (.le (sndT (.var 0)) (app1T sizeBd (fstT (.var 0))))
          (.conj (.le (app1T witFn (.var 0)) (fstT (.var 0)))
            (.neg (.eq (app2T evalTT (sndT (.var 0)) (app1T witFn (.var 0)))
              (bitT (app1T ttFn (fstT (.var 0))) (app1T witFn (.var 0))))))
      let target : PV1QFFormula false 2 :=
        .impl (.le (sndT (.var 1)) (app1T sizeBd (fstT (.var 1))))
          (.conj (.le (.var 0) (fstT (.var 1)))
            (.neg (.eq (app2T evalTT (sndT (.var 1)) (.var 0))
              (bitT (app1T ttFn (fstT (.var 1))) (.var 0)))))
      PV1SeqProof false [cert] [] target) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : PNP.DAGResolutionWidthSize.DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
      2 ^ t ≤ 2 * π.size + 1 ∧ 2 ^ (t - 1) ≤ π.size) ∧
    (∀ {d K : Nat} (G : PNP.ExtendedFregeTFNPWitnessing.MultiCircuit d K) (hG : G.WellFormed)
      (f : Fin K → Bool),
      PNP.ExtendedFregeTFNPWitnessing.EFProof
        (PNP.ExtendedFregeTFNPWitnessing.witnessFailureCNF (ttDisagreeSigma1 G hG f)) →
      ∃ w : PNP.ExtendedFregeTFNPWitnessing.WitnessesSigma1ViaEFTFNP
          PNP.ExtendedFregeTFNPWitnessing.botCircuitTFNP (ttDisagreeSigma1 G hG f),
        ∀ c : Assignment d, ∃ i,
          w.bwd.evalAssign (PNP.BoundedDepthFregeAndInterpolation.concatAssign c Fin.elim0) i = true ∧
          G.evalAssign c i ≠ f i) ∧
    (∀ (R : PNP.ExtendedFregeTFNPWitnessing.CircuitTFNP)
      {s invDenom : Nat → Nat}, (∀ n, 1 ≤ s n) →
      (F : PNP.NaturalProofsBarrier.PRFEnsemble s) →
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      (D : PNP.NaturalProofsBarrier.TruthTableProperty) →
      ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty D ∧
          PNP.NaturalProofsBarrier.LargeDensity D invDenom ∧
          PNP.ProofComplexityGenerators.CertifiesCircuitLB
            (PNP.ExtendedFregeTFNPWitnessing.efTFNPSystem R) s D)) ∧
    (pv1BoundedArithTheory.Consistent ∧ apc1BoundedArithTheory.Consistent) :=
  ⟨fun evalTT sizeBd ttFn witFn => pv1_tt_proves_ac0_parity_lb.2.2 evalTT sizeBd ttFn witFn,
   fun ht hn π => dagRes_cliqueColoring_exp_lower_bound ht hn π,
   fun G hG f π => pich_santhanam_2021_ef_tfnp_tt_bridge.2.1 G hG f π,
   fun R _ _ hs F hSec D => ef_tfnp_ttGen_natural_proofs_barrier R hs F hSec D,
   ⟨bounded_arith_tt_succinct_arg_equivalence.1, bounded_arith_tt_succinct_arg_equivalence.2.1⟩⟩

/-- **Grand Synthesis of Feasibly Constructive Lower Bounds & Bounded-Arithmetic Phase Transition
(`muller_pich_grand_synthesis`):**
Combines all four pillars of Razborov (1995) and Müller–Pich (2020):
1. Constructive refuter extraction from `APC₁` lower bounds (`apc1_extracts_ac0_parity_refuter`,
   `apc1_extracts_monotone_clique_refuter`),
2. Unconditional non-PRF barriers below the threshold (`no_ac0_prf_unconditional`,
   `no_monotone_prf_unconditional`),
3. Sharp phase transition across `Depth-2` / `AC⁰` / `Monotone` vs. `Depth-3 TC⁰` / `P/poly`
   (`muller_pich_bounded_arithmetic_phase_transition`), and
4. The propositional `tt(f, s)` proof-complexity bridge (`muller_pich_tt_proof_complexity_phase_transition`). -/
theorem muller_pich_grand_synthesis :
    (∀ (sizeBd : PV1Func false 1),
      PV1DWPHPProof false [] [] (lbTargetQF parityPV1 sizeBd) →
      ∀ t : Nat, ∃ (B_amp : PolyBound) (refFn : PV1Func false 2),
        BMPolyTimeFn
          (fun w => natToBits (evalPV1Pure refFn (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec w))) ∧
        ∀ (N C N_bits : Nat),
          C ≤ evalPV1Pure sizeBd (fun _ => N) →
          B_amp.eval (bitLen (pairNat N C)) ≤ N_bits →
          2 ^ t *
            ((List.range (2 ^ N_bits)).filter (fun coins =>
              let x := evalPV1Pure refFn (consEnv coins (fun _ => pairNat N C))
              !(decide (x ≤ N ∧
                evalCircuitNat C x ≠ evalPV1Pure parityPV1 (fun _ => x))))).length ≤
            (2 ^ N_bits)) ∧
    (∀ {n : Nat}, 1 ≤ n →
      4 * (Finset.univ.filter (fun T : Fin (2 ^ n) → Bool => monotoneBreakTable n T = true)).card =
        2 ^ (2 ^ n)) ∧
    (InDepth3TC0 (keyedDepth3TC0Family []) ∧ ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])) ∧
    (pv1BoundedArithTheory.Consistent ∧ apc1BoundedArithTheory.Consistent) :=
  ⟨fun sizeBd π t => (apc1_extracts_ac0_parity_refuter sizeBd π t).1,
   fun hn => monotoneBreakTable_density hn,
   muller_pich_bounded_arithmetic_phase_transition.2.2.2.1,
   muller_pich_tt_proof_complexity_phase_transition.2.2.2.2⟩

end TTProofComplexity

end PNP.MullerPichBoundedArithPhaseTransition
