/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ClockedStage2eRefutationsAndCatalyticCore
import PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
import PNP.HardnessVsRandomnessNW

/-!
# Clocked Repairs for Pairwise Derandomization (`GW '02`) & Pseudodeterministic Search (`GGR '13`)

This module supplies:

1. **Co-Defect Refutations (`CT '21`, `CTW '23`, `CLORS '23`) & `GW '02` / `GGR '13` Legacy Synthesis:**
   - Proves that unclocked `ChenTell21.PromiseBPPVerifier` and
     `ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p` collapse unconditionally.
   - Refutes `CTW23.PrBPPEqPrP` via `exists_not_inBM_P` and exhibits explicit unclocked witnesses
     inhabiting `CTW23.HasPolyCAPP` and `CTW23.HasFinePolyCAPP` (with dead runtime parameters) as well
     as unclocked `CLORS23.{AEPolyPseudodet, IOPolyPseudodet}`.
   - Re-exports the `GW '02` (`refute_gw02_inHeurPOnSlice_collapse`,
     `refute_gw02_seven_sibling_predicates_collapse`) and `GGR '13`
     (`refute_ggr13_psbpp_and_promise_collapse`) carrier refutations.

2. **Clocked `B2Circuit` & `BinaryMachine` Repairs for Goldreich–Wigderson (`RANDOM '02`,
   `doi:10.1007/3-540-45726-7_17`):**
   - Defines size-bounded `B2Circuit` slice classes (`ClockedInHeurPOnSlice`, `ClockedInBPPOnSlice`,
     `ClockedHasRarelyWrongDetSimOnSlice`, `ClockedHasTypicalGoodAdviceOnSlice`) and uniform clocked
     `BinaryMachine` counterparts (`ClockedUniformInHeurP`, `ClockedUniformInBPP`,
     `ClockedUniformHasRarelyWrongDetSim`, `ClockedUniformHasTypicalGoodAdvice`).
   - Proves zero-gate parity anti-collapse (`clocked_gw02_zero_gate_parity_anti_collapse`: at
     `size = 0`, every well-formed `B2Circuit` incurs uniform error exactly `1 / 2` against
     `parityFin n`), plus Shannon counting and Cantor diagonal anti-collapse
     (`clocked_gw02_shannon_and_cantor_anti_collapse`).
   - Constructs explicit `B2Circuit` subcircuit composition and an `O(M log M)` binary-adder
     majority gadget, proving `clocked_gw02_bpp_to_heur_p_from_short_seed_extractor` alongside
     honest `2 ^ (n + 2 * m)` seed accounting for `lhlExt`
     (`clocked_gw02_lhlExt_explicit_seed_accounting`).

3. **Clocked `BinaryMachine` Repairs for Goldreich–Goldwasser–Ron (`ITCS '13`,
   `doi:10.1145/2422436.2422453`):**
   - Re-anchors `DetSearchSolver`, `PseudodetSearchAlg`, `PromiseBPPVerifier`, `PromisePDecider`,
     `PsBPPEqFP`, `PromiseBPPCollapsedToP`, and `ClockedCAPPAlgorithm` on `BMPolyTimeFn` /
     `BMPolyTimeFn2` / `BMPolyTimeBoolFn2` / `evalBMCodeBounded`.
   - Proves Cantor anti-collapse (`clocked_ggr13_anti_collapse`) and the repaired prefix-query
     equivalence `clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp`.
-/

set_option autoImplicit false

namespace PNP.ClockedGW02AndGGR13DerandRepair

open scoped BigOperators
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup evalTable)
open PNP.NearMaxCircuitAndLinearBounds hiding Word
open PNP.NisanZuckermanExtractorCore
open PNP.GW02RarelyWrongAndShortAdviceCore
open PNP.GW02PairwiseExtractorAndAvgBPPDerandCore
open PNP.ChenTell21TargetedHSGBootstrapCore (PromiseProblem PromiseBPPVerifier)
open PNP.CTW23DerandomizationVsRefutationCore
open PNP.CLORS23IOPolyPseudodeterministicPrimesTheorem
open PNP.GGR13PseudodeterministicQueryAndClassCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice hiding Word
open PNP.ClockedClassRefutationAndKernelCore
  (exists_not_inBM_P corePolyTimeBool_iff_inBM_P)
open PNP.HardnessVsRandomnessNW (evalB2Fin)
open PNP.ClockedStage2eRefutationsAndCatalyticCore hiding Word

private abbrev Word := List Bool

/-! ## Section 1: Co-Defect Refutations (`CT '21`, `CTW '23`, `CLORS '23`) & Legacy Synthesis -/

section LegacyRefutations

/-- **Collapse of unclocked `ChenTell21.PromiseBPPVerifier`:**
every disjoint `PromiseProblem P` admits a zero-coin unclocked verifier. -/
theorem refute_ct21_promiseBPPVerifier_collapse (P : PromiseProblem) :
    Nonempty (PromiseBPPVerifier P) := by
  classical
  let ver : Word → Word → Bool := fun x _ => decide (P.yes x)
  refine ⟨{
    ver := ver
    randLen := fun _ => 0
    yes_dense := fun x hy => by
      have hflt : (wordsOfLen 0).filter (ver x) = [[]] := by
        simp [wordsOfLen, ver, hy]
      rw [hflt]
      decide
    no_sparse := fun x hn => by
      have hnot : ¬ P.yes x := fun hy => P.disjoint x ⟨hy, hn⟩
      have hflt : (wordsOfLen 0).filter (ver x) = [] := by
        simp [wordsOfLen, ver, hnot]
      rw [hflt]
      decide
  }⟩

/-- **Collapse of unclocked `ChenTell21` promise deciders:**
every `PromiseProblem` admits an unclocked separator `D : Word → Bool` trivially. -/
theorem refute_ct21_hardness_bootstrap_collapse (P : PromiseProblem) :
    Nonempty (PromiseBPPVerifier P) ∧
    ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false) := by
  classical
  refine ⟨refute_ct21_promiseBPPVerifier_collapse P, fun x => decide (P.yes x), fun x => ?_⟩
  refine ⟨fun hy => by simp [hy], fun hn => ?_⟩
  simp only [decide_eq_false_iff_not]
  intro hy
  exact P.disjoint x ⟨hy, hn⟩

/-- **Refutation of mixed unclocked/clocked `CTW23.PrBPPEqPrP`:**
since `PromiseBPPVerifier` is unclocked while `UniformPromiseDecider` uses a clocked
`BinaryMachine.Program`, diagonalizing against `InBM_P` (`exists_not_inBM_P`) shows
`¬ CTW23.PrBPPEqPrP` unconditionally. -/
theorem refute_ctw23_prBPP_eq_prP_false :
    ¬ PNP.CTW23DerandomizationVsRefutationCore.PrBPPEqPrP := by
  intro hPrP
  obtain ⟨L, hNotP⟩ := exists_not_inBM_P
  let P : PromiseProblem :=
    { yes := fun x => L x = true
      no := fun x => L x = false
      disjoint := fun x ⟨h1, h2⟩ => by rw [h1] at h2; cases h2 }
  obtain ⟨D⟩ := hPrP P (refute_ct21_promiseBPPVerifier_collapse P)
  have hdec : BMDecidableInP L := ⟨{
    prog := D.prog
    coeff := D.coeff
    deg := D.deg
    spec := fun x => by
      cases hLx : L x with
      | true => exact (D.correct x).1 hLx
      | false => exact (D.correct x).2 hLx
  }⟩
  exact hNotP ((corePolyTimeBool_iff_inBM_P L).mp (bmDecider_to_coreWordExpr_polyTimeFn hdec))

/-- **Trivial witness for unclocked `CTW23.HasFinePolyCAPP`:**
because `FinePolyCAPPEstimator` lacks any physical machine clock, brute-force counting over
`wordsOfLen (randLen |x|)` scaled by `epsInv + 1` inhabits `HasFinePolyCAPP` unconditionally. -/
theorem refute_ctw23_hasFinePolyCAPP_collapse :
    PNP.CTW23DerandomizationVsRefutationCore.HasFinePolyCAPP := by
  intro epsInv heps
  let sc : Nat := epsInv + 1
  refine ⟨{
    epsInv_pos := heps
    est := fun ver randLen x =>
      ((wordsOfLen (randLen x.length)).filter (ver x)).length * sc / 2 ^ (randLen x.length)
    scale := sc
    scale_pos := by omega
    accurate := fun ver randLen x => by
      dsimp only
      set m := randLen x.length
      set hits := ((wordsOfLen m).filter (ver x)).length
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hle : (hits * sc / 2 ^ m) * 2 ^ m ≤ hits * sc := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le (hits * sc) (2 ^ m)
      have hrem : hits * sc - (hits * sc / 2 ^ m) * 2 ^ m = (hits * sc) % 2 ^ m := by
        have hdm := Nat.div_add_mod (hits * sc) (2 ^ m)
        have hm' : 2 ^ m * (hits * sc / 2 ^ m) = (hits * sc / 2 ^ m) * 2 ^ m := Nat.mul_comm _ _
        omega
      have hlt : hits * sc - (hits * sc / 2 ^ m) * 2 ^ m < 2 ^ m := by
        rw [hrem]
        exact Nat.mod_lt _ hpos
      by_cases hcmp : hits * sc ≤ (hits * sc / 2 ^ m) * 2 ^ m
      · have heq : (hits * sc / 2 ^ m) * 2 ^ m = hits * sc := le_antisymm hle hcmp
        rw [ite_eq_left hcmp, heq, Nat.sub_self, Nat.mul_zero]
        exact Nat.mul_pos (by omega) hpos
      · rw [ite_eq_right hcmp]
        calc epsInv * (hits * sc - (hits * sc / 2 ^ m) * 2 ^ m)
            < epsInv * 2 ^ m := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ < sc * 2 ^ m := Nat.mul_lt_mul_of_pos_right (by omega) hpos
  }⟩

/-- **Trivial witness for unclocked `CTW23.HasPolyCAPP`:**
follows immediately from `refute_ctw23_hasFinePolyCAPP_collapse`. -/
theorem refute_ctw23_hasPolyCAPP_collapse :
    PNP.CTW23DerandomizationVsRefutationCore.HasPolyCAPP :=
  hasFinePolyCAPP_implies_hasPolyCAPP refute_ctw23_hasFinePolyCAPP_collapse

/-- **Collapse of unclocked `CLORS23.{AEPolyPseudodet, IOPolyPseudodet}`:**
dead runtime bounds (`timeC`, `timeK`) allow picking an arbitrary witness per length whenever `Q`
is eventually nonempty. -/
theorem refute_clors23_ae_io_collapse (Q : Word → Bool) (n₀ : Nat)
    (hQ : ∀ n : Nat, n₀ ≤ n → ∃ w : Word, w.length = n ∧ Q w = true) :
    AEPolyPseudodet Q ∧ IOPolyPseudodet Q := by
  classical
  let pick : Nat → Word := fun n =>
    if h : n₀ ≤ n then (hQ n h).choose else List.replicate n false
  have hlen : ∀ n : Nat, (pick n).length = n := fun n => by
    dsimp only [pick]
    by_cases h : n₀ ≤ n
    · rw [dite_eq_left h]; exact (hQ n h).choose_spec.1
    · rw [dite_eq_right h, List.length_replicate]
  let G : PolyPseudodetGenerator :=
    { randLen := fun _ => 0
      polyC := 0
      polyK := 0
      randLen_le := fun _ => Nat.le_refl 0
      timeC := 0
      timeK := 0
      gen := fun n _ => pick n
      gen_len := fun n _ => hlen n }
  have hAE : AEPolyPseudodet Q := by
    refine ⟨G, n₀, fun n hn => ⟨pick n, hlen n, ?_, ?_⟩⟩
    · dsimp only [pick]
      rw [dite_eq_left hn]
      exact (hQ n hn).choose_spec.2
    · simp [G, wordsOfLen]
  exact ⟨hAE, aePolyPseudodet_implies_io hAE⟩

/-- **Consolidated `GW '02` + `GGR '13` + Co-Defect Refutations Summary.** -/
theorem gw02_and_ggr13_legacy_refutations_summary :
    (∀ {n : Nat} (L : (Fin n → Bool) → Bool) (k s : Nat), InHeurPOnSlice L k s) ∧
    (PsBPPEqFP ∧ PromiseBPPCollapsedToP) ∧
    (∀ P : PromiseProblem, Nonempty (PromiseBPPVerifier P)) ∧
    (¬ PNP.CTW23DerandomizationVsRefutationCore.PrBPPEqPrP) ∧
    PNP.CTW23DerandomizationVsRefutationCore.HasPolyCAPP ∧
    PNP.CTW23DerandomizationVsRefutationCore.HasFinePolyCAPP :=
  ⟨fun L k s => refute_gw02_inHeurPOnSlice_collapse L k s,
   refute_ggr13_psbpp_and_promise_collapse,
   refute_ct21_promiseBPPVerifier_collapse,
   refute_ctw23_prBPP_eq_prP_false,
   refute_ctw23_hasPolyCAPP_collapse,
   refute_ctw23_hasFinePolyCAPP_collapse⟩

end LegacyRefutations

/-! ## Section 2: Clocked `GW '02` Circuit & Uniform Repairs, Anti-Collapse, & Honest `lhlExt` Accounting -/

section ClockedGW02

/-- Append two finite Boolean vectors `(x : Fin n → Bool)` and `(y : Fin m → Bool)` into
`Fin (n + m) → Bool`. -/
def finAppend {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + m) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else y ⟨i.val - n, by omega⟩

/-- Extract the `n`-bit prefix from `Fin (n + m) → Bool`. -/
def finPrefix {n m : Nat} (z : Fin (n + m) → Bool) : Fin n → Bool :=
  fun i => z ⟨i.val, by omega⟩

/-- Extract the `m`-bit suffix from `Fin (n + m) → Bool`. -/
def finSuffix {n m : Nat} (z : Fin (n + m) → Bool) : Fin m → Bool :=
  fun j => z ⟨n + j.val, by omega⟩

/-- Recovering the prefix of `finAppend x y` yields `x`. -/
@[simp] theorem finPrefix_finAppend {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) :
    finPrefix (finAppend x y) = x := by
  funext i; simp [finPrefix, finAppend, i.isLt]

/-- Recovering the suffix of `finAppend x y` yields `y`. -/
@[simp] theorem finSuffix_finAppend {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool) :
    finSuffix (finAppend x y) = y := by
  funext j
  have hnot : ¬ (n + j.val < n) := by omega
  simp [finSuffix, finAppend, hnot]

/-- Left-half lookup into `finAppend x y`. -/
@[simp] theorem finAppend_apply_left {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool)
    (i : Fin n) : finAppend x y ⟨i.val, by omega⟩ = x i := by
  simp [finAppend, i.isLt]

/-- Right-half lookup into `finAppend x y`. -/
@[simp] theorem finAppend_apply_right {n m : Nat} (x : Fin n → Bool) (y : Fin m → Bool)
    (j : Fin m) : finAppend x y ⟨n + j.val, by omega⟩ = y j := by
  have hnot : ¬ (n + j.val < n) := by omega
  simp [finAppend, hnot]

/-- **Clocked Non-Uniform Slice `BPP`:** decided within error `≤ η` by a well-formed
`(n + r)`-input `B2Circuit` with at most `sizeBound` gates. -/
def ClockedInBPPOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (r : Nat) (η : ℚ)
    (sizeBound : Nat) : Prop :=
  ∃ C : B2Circuit, C.WellFormed ∧ C.varCount = n + r ∧ C.size ≤ sizeBound ∧
    let R : RandAlg n r := { eval := fun x ω => evalB2Fin C (finAppend x ω) }
    ∀ x : Fin n → Bool, R.errProb L x ≤ η

/-- **Clocked Non-Uniform Slice Rarely-Wrong Simulation:** decided within uniform error `≤ ε`
by a well-formed `n`-input `B2Circuit` with at most `sizeBound` gates. -/
def ClockedHasRarelyWrongDetSimOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (ε : ℚ)
    (sizeBound : Nat) : Prop :=
  ∃ C : B2Circuit, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ sizeBound ∧
    ErrorFracOnUniform (evalB2Fin C) L n ≤ ε

/-- **Clocked Non-Uniform Slice Typically-Good Advice:** `m`-bit advice algorithm realized by a
well-formed `(n + m)`-input `B2Circuit` of size `≤ sizeBound` with bad-advice fraction `≤ δ`. -/
def ClockedHasTypicalGoodAdviceOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (m : Nat) (δ : ℚ)
    (sizeBound : Nat) : Prop :=
  ∃ C : B2Circuit, C.WellFormed ∧ C.varCount = n + m ∧ C.size ≤ sizeBound ∧
    badAdviceFrac (m := m) (fun (x : Fin n → Bool) (a : Fin m → Bool) => evalB2Fin C (finAppend x a)) L ≤ δ

/-- **Clocked Non-Uniform Slice `HeurP`:** realized by a well-formed `n`-input `B2Circuit` of size
`≤ sizeBound` achieving uniform error `< 2 ^ (-s)` and `(k + t)`-min-entropy error `< 2 ^ (-t)`. -/
def ClockedInHeurPOnSlice {n : Nat} (L : (Fin n → Bool) → Bool) (k s sizeBound : Nat) : Prop :=
  ∃ C : B2Circuit, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ sizeBound ∧
    ErrorFracOnUniform (evalB2Fin C) L n < (1 : ℚ) / (2 : ℚ) ^ s ∧
    ∀ (t : Nat) (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)),
      HasMinEntropy X (k + t) → probEvent X (fun x => evalB2Fin C x != L x) < (1 : ℚ) / (2 : ℚ) ^ t

/-- **Clocked Uniform `BPP`:** realized by a polynomial-time `BinaryMachine` transducer
`BMPolyTimeBoolFn2` over polynomial-length random coins. -/
def ClockedUniformInBPP (L : Word → Bool) (rFn : Nat → Nat) (η : Nat → ℚ) : Prop :=
  (∃ rc rk : Nat, ∀ n, rFn n ≤ rc * (n + 2) ^ rk) ∧
  ∃ eval : Word → Word → Bool, BMPolyTimeBoolFn2 eval ∧
    ∀ x : Word,
      let m := rFn x.length
      ((wordsOfLen m).filter (fun ω => eval x ω != L x)).length * (1 : ℚ) ≤ η x.length * (2 : ℚ) ^ m

/-- **Clocked Uniform Rarely-Wrong Deterministic Simulation:** realized by a clocked `BM` decider
within uniform error fraction `≤ ε n`. -/
def ClockedUniformHasRarelyWrongDetSim (L : Word → Bool) (ε : Nat → ℚ) : Prop :=
  ∃ D : Word → Bool, BMPolyTimeFn (fun x => [D x]) ∧
    ∀ n : Nat,
      ((wordsOfLen n).filter (fun x => D x != L x)).length * (1 : ℚ) ≤ ε n * (2 : ℚ) ^ n

/-- **Clocked Uniform Typically-Good Advice:** realized by a clocked `BMPolyTimeBoolFn2` verifier
over polynomial advice `α(n)` with bad-advice fraction `≤ δ(n)`. -/
def ClockedUniformHasTypicalGoodAdvice (L : Word → Bool) (α : Nat → Nat) (δ : Nat → ℚ) : Prop :=
  (∃ ac ak : Nat, ∀ n, α n ≤ ac * (n + 2) ^ ak) ∧
  ∃ A : Word → Word → Bool, BMPolyTimeBoolFn2 A ∧
    ∀ n : Nat,
      ((wordsOfLen (α n)).filter (fun a => !decide (∀ x ∈ wordsOfLen n, A x a = L x))).length *
        (1 : ℚ) ≤ δ n * (2 : ℚ) ^ (α n)

/-- **Clocked Uniform `HeurP`:** realized by a clocked `BM` decider achieving uniform error `< 2^(-s n)`
and error `< 2^(-t)` on every `(k n + t)`-min-entropy distribution over length-`n` words. -/
def ClockedUniformInHeurP (L : Word → Bool) (kFn sFn : Nat → Nat) : Prop :=
  ∃ D : Word → Bool, BMPolyTimeFn (fun x => [D x]) ∧
    ∀ n : Nat,
      ErrorFracOnUniform (fun v : Fin n → Bool => D (finVecToWord v))
        (fun v : Fin n → Bool => L (finVecToWord v)) n < (1 : ℚ) / (2 : ℚ) ^ (sFn n) ∧
      ∀ (t : Nat) (X : NisanZuckermanExtractorCore.Dist (Fin n → Bool)),
        HasMinEntropy X (kFn n + t) →
          probEvent X (fun v => D (finVecToWord v) != L (finVecToWord v)) < (1 : ℚ) / (2 : ℚ) ^ t

/-- Exact Boolean parity on `Fin n → Bool`. -/
def parityFin (n : Nat) (v : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun b i => xor b (v i)) false

private def flipCoord {n : Nat} (j : Fin n) (v : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = j then !v i else v i

private theorem flipCoord_flipCoord {n : Nat} (j : Fin n) (v : Fin n → Bool) :
    flipCoord j (flipCoord j v) = v := by
  funext i
  dsimp only [flipCoord]
  split_ifs with h
  · simp
  · rfl

private theorem foldl_xor_init {α : Type} :
    ∀ (xs : List α) (g : α → Bool) (init : Bool),
      xs.foldl (fun b i => xor b (g i)) init = xor init (xs.foldl (fun b i => xor b (g i)) false)
  | [], _, init => by simp
  | x :: xs, g, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init xs g (xor init (g x)), foldl_xor_init xs g (g x)]
      cases init <;> cases g x <;> cases xs.foldl (fun b i => xor b (g i)) false <;> rfl

private theorem exists_pow_two_gt_poly (rc rk k₀ : Nat) :
    ∃ N : Nat, k₀ ≤ N ∧ ∀ n : Nat, N ≤ n → rc * (n + 2) ^ rk < 2 ^ n := by
  have hsq : ∀ m : Nat, 7 ≤ m → m * m + 10 < 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hm7 : m = 6
        · subst hm7; decide
        · have ih' := ih (by omega)
          have h1 : (m + 1) * (m + 1) + 10 ≤ 2 * (m * m + 10) := by nlinarith
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
          omega
  let T := rc + 2 * rk + k₀ + 8
  let N := 2 ^ T
  have hT_lt : T < N := Nat.lt_pow_self (by decide)
  refine ⟨N, le_trans (by omega) hT_lt.le, fun n hn => ?_⟩
  let u := Nat.clog 2 (n + 2)
  have hpowT : 2 ^ T < n + 2 := lt_of_le_of_lt hn (by omega)
  have hu_ge : T + 1 ≤ u := by
    by_contra hlt
    have hle : u ≤ T := by omega
    have hclog := Nat.le_pow_clog (b := 2) (by decide) (n + 2)
    have hpow_le : 2 ^ u ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hle
    have hleT : n + 2 ≤ 2 ^ T := le_trans hclog hpow_le
    omega
  have hu9 : 9 ≤ u := by omega
  have hu1_ge : 7 ≤ u - 1 := by omega
  have hprev_lt : 2 ^ (u - 1) < n + 2 := by
    by_contra hge
    have hle : u ≤ u - 1 := (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (by omega)
    omega
  have hprev_sq : (u - 1) * (u - 1) + 10 < 2 ^ (u - 1) := hsq (u - 1) hu1_ge
  have hn_gt_sq : (u - 1) * (u - 1) + 8 < n := by omega
  have h2u : n + 2 ≤ 2 ^ u := Nat.le_pow_clog (b := 2) (by decide) (n + 2)
  have hrc_lt : rc + 1 ≤ 2 ^ rc := Nat.lt_pow_self (by decide)
  have hpow_rk : (n + 2) ^ rk ≤ 2 ^ (u * rk) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h2u rk
  have hprod : rc * (n + 2) ^ rk < 2 ^ (rc + u * rk) := by
    calc rc * (n + 2) ^ rk ≤ rc * 2 ^ (u * rk) := Nat.mul_le_mul_left rc hpow_rk
      _ < (rc + 1) * 2 ^ (u * rk) := by
          have := Nat.two_pow_pos (u * rk); nlinarith
      _ ≤ 2 ^ rc * 2 ^ (u * rk) := Nat.mul_le_mul_right _ hrc_lt
      _ = 2 ^ (rc + u * rk) := by rw [← pow_add]
  have hexp : rc + u * rk ≤ n := by
    let m := u - 9
    have hu_eq : u = m + 9 := by omega
    have hrc_m : rc ≤ m := by omega
    have hrk_m : 2 * rk ≤ m := by omega
    have hu_mul : 2 * (rc + u * rk) ≤ 2 * ((u - 1) * (u - 1) + 8) := by
      rw [hu_eq, show m + 9 - 1 = m + 8 by omega]
      nlinarith
    omega
  exact lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by decide) hexp)

private def diagProgList (e : Nat) : BinaryMachine.Program × Nat × Nat × Nat × Nat :=
  let a := Nat.unpair e
  let b := Nat.unpair a.2
  let c := Nat.unpair b.2
  let d := Nat.unpair c.2
  (Encodable.decode (α := BinaryMachine.Program) a.1 |>.getD [], b.1, c.1, d.1, d.2)

private noncomputable def diagHardBPPBound (e : Nat) : Nat :=
  Classical.choose (exists_pow_two_gt_poly (diagProgList e).2.2.2.1 (diagProgList e).2.2.2.2 (2 * e + 3))

private theorem diagHardBPPBound_spec (e : Nat) :
    2 * e + 3 ≤ diagHardBPPBound e ∧
    ∀ n : Nat, diagHardBPPBound e ≤ n →
      (diagProgList e).2.2.2.1 * (n + 2) ^ (diagProgList e).2.2.2.2 < 2 ^ n :=
  Classical.choose_spec
    (exists_pow_two_gt_poly (diagProgList e).2.2.2.1 (diagProgList e).2.2.2.2 (2 * e + 3))

private noncomputable def diagHardLen : Nat → Nat
  | 0 => 2 * (diagHardBPPBound 0) + 1
  | e + 1 =>
      let prev := diagHardLen e
      max (prev + 2) (2 * (diagHardBPPBound (e + 1)) + 1)

private theorem diagHardLen_strictMono : StrictMono diagHardLen := by
  refine strictMono_nat_of_lt_succ fun e => ?_
  dsimp only [diagHardLen]
  have := le_max_left (diagHardLen e + 2) (2 * diagHardBPPBound (e + 1) + 1)
  omega

private theorem diagHardLen_ge (e : Nat) : diagHardBPPBound e ≤ diagHardLen e := by
  cases e with
  | zero => dsimp only [diagHardLen]; omega
  | succ e =>
      dsimp only [diagHardLen]
      have := le_max_right (diagHardLen e + 2) (2 * diagHardBPPBound (e + 1) + 1)
      omega

private def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private def natToBits : Nat → Nat → Word
  | 0, _ => []
  | k + 1, m => (m % 2 == 1) :: natToBits k (m / 2)

private theorem natToBits_length : ∀ k m : Nat, (natToBits k m).length = k
  | 0, _ => rfl
  | k + 1, m => by simp [natToBits, natToBits_length k]

private theorem bitsToNat_natToBits : ∀ k m : Nat, bitsToNat (natToBits k m) = m % 2 ^ k
  | 0, m => by simp [natToBits, bitsToNat, Nat.mod_one]
  | k + 1, m => by
      simp only [natToBits, bitsToNat, bitsToNat_natToBits k]
      rw [Nat.pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private def wordAt (m i : Nat) (hi : i < 2 ^ m) : Word :=
  let ws := wordsOfLen m
  ws[i]'(wordsOfLen_length m ▸ hi)

private theorem majorityBool_fin_congr {a b : Nat} (h : a = b) (f : Fin a → Bool)
    (g : Fin b → Bool) (hf : ∀ i : Fin a, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    majorityBool f = majorityBool g := by
  subst h
  congr 1
  funext i
  exact hf i

private noncomputable def diagHardGW02Lang (x : Word) : Bool :=
  @dite Bool (∃ e, diagHardLen e = x.length) (Classical.propDecidable _)
    (fun h =>
      let e := Classical.choose h
      let tup := diagProgList e
      let m := bitsToNat x
      !majorityBool (fun ω : Fin (2 ^ m) =>
        let r := wordAt m ω.val ω.isLt
        (evalTransducer tup.1 (pairWord x r)
          (tup.2.1 * ((pairWord x r).length + 1) ^ tup.2.2.1)).getD [] == [true]))
    (fun _ =>
      let tup := diagProgList (x.length / 2)
      !((evalTransducer tup.1 x (tup.2.1 * (x.length + 1) ^ tup.2.2.1)).getD [] == [true]))

/-- **Shannon Counting & Cantor Diagonal Anti-Collapse (`GW '02`):**
1. *(Shannon slice separation)* For `n ≥ 2` and `G ≤ 2^n / (8 * n)`, `firstHardB2Table n G` escapes
   both `ClockedInHeurPOnSlice` (`s ≥ n`) and `ClockedHasRarelyWrongDetSimOnSlice` (`ε < 1/2^n`).
2. *(Cantor uniform separation)* A diagonal language `L` simultaneously escapes
   `ClockedUniformHasRarelyWrongDetSim` (`ε < 1/2`), `ClockedUniformInHeurP` (`s ≥ 1`), and
   `ClockedUniformInBPP` (`η < 1/2`) on clocked `BinaryMachine` transducers. -/
theorem clocked_gw02_shannon_and_cantor_anti_collapse :
    (∀ {n G : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
      let L : (Fin n → Bool) → Bool := fun v =>
        evalTable n (firstHardB2Table n G) (HardnessVsRandomnessNW.finVecToWord v)
      (∀ k s, n ≤ s → ¬ ClockedInHeurPOnSlice L k s G) ∧
      (∀ ε : ℚ, ε < (1 : ℚ) / (2 : ℚ) ^ n → ¬ ClockedHasRarelyWrongDetSimOnSlice L ε G)) ∧
    (∃ L : Word → Bool,
      (∀ εFn : Nat → ℚ, (∀ n, εFn n < 1 / 2) → ¬ ClockedUniformHasRarelyWrongDetSim L εFn) ∧
      (∀ kFn sFn : Nat → Nat, (∀ n, 1 ≤ sFn n) → ¬ ClockedUniformInHeurP L kFn sFn) ∧
      (∀ rFn : Nat → Nat, ∀ ηFn : Nat → ℚ, (∀ n, ηFn n < 1 / 2) →
        ¬ ClockedUniformInBPP L rFn ηFn)) := by
  constructor
  · intro n G hn hG L
    have hnot : ¬ HasB2Size (evalTable n (firstHardB2Table n G)) n G :=
      b2_shannon_near_max_slice hn hG
    have hexact : ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ G →
        ErrorFracOnUniform (evalB2Fin C) L n = 0 → False := by
      intro C hwf hvc hsz hzero
      have hall := (errorFracOnUniform_eq_zero_iff (evalB2Fin C) L).mp hzero
      refine hnot ⟨C, hsz, hwf, hvc, fun z hz => ?_⟩
      have hv := hall (HardnessVsRandomnessNW.wordToFinVec n z)
      dsimp only [evalB2Fin, L] at hv
      rwa [HardnessVsRandomnessNW.finVecToWord_wordToFinVec hz] at hv
    have herr_ge : ∀ C : B2Circuit, C.WellFormed → C.varCount = n → C.size ≤ G →
        (1 : ℚ) / (2 : ℚ) ^ n ≤ ErrorFracOnUniform (evalB2Fin C) L n := by
      intro C hwf hvc hsz
      by_contra hlt
      have hbad0 : (badInputSet (evalB2Fin C) L).card = 0 := by
        by_contra hne
        have h1 : (1 : ℚ) ≤ ((badInputSet (evalB2Fin C) L).card : ℚ) := by
          exact_mod_cast Nat.pos_of_ne_zero hne
        have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
        have hle : (1 : ℚ) / (2 : ℚ) ^ n ≤ ErrorFracOnUniform (evalB2Fin C) L n := by
          dsimp only [ErrorFracOnUniform]
          exact div_le_div_of_nonneg_right h1 (le_of_lt hpos)
        linarith
      have hzero : ErrorFracOnUniform (evalB2Fin C) L n = 0 := by
        dsimp only [ErrorFracOnUniform]; simp [hbad0]
      exact hexact C hwf hvc hsz hzero
    refine ⟨fun k s hs => ?_, fun ε hε => ?_⟩
    · rintro ⟨C, hwf, hvc, hsz, herr, _⟩
      have h1 := herr_ge C hwf hvc hsz
      have hpow : (2 : ℚ) ^ n ≤ (2 : ℚ) ^ s := pow_le_pow_right₀ (by norm_num) hs
      have hdiv : (1 : ℚ) / (2 : ℚ) ^ s ≤ (1 : ℚ) / (2 : ℚ) ^ n := by
        have hp1 : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
        have hp2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
        rw [div_le_div_iff₀ hp1 hp2]; linarith
      linarith
    · rintro ⟨C, hwf, hvc, hsz, herr⟩
      have h1 := herr_ge C hwf hvc hsz; linarith
  · have hodd_len : ∀ e, diagHardLen e % 2 = 1 := by
      intro e
      induction e with
      | zero => dsimp only [diagHardLen]; omega
      | succ e _ =>
          dsimp only [diagHardLen]
          by_cases h : diagHardLen e + 2 ≤ 2 * diagHardBPPBound (e + 1) + 1
          · rw [max_eq_right h]; omega
          · rw [max_eq_left (le_of_not_ge h)]; omega
    let eOfProg : BinaryMachine.Program → Nat → Nat → Nat → Nat → Nat := fun prog c d rc rk =>
      Nat.pair (Encodable.encode prog) (Nat.pair c (Nat.pair d (Nat.pair rc rk)))
    have hdiag_tup : ∀ prog c d rc rk,
        diagProgList (eOfProg prog c d rc rk) = (prog, c, d, rc, rk) := by
      intro prog c d rc rk
      simp [diagProgList, eOfProg, Nat.unpair_pair]
    have hnot_det : ∀ D : Word → Bool, BMPolyTimeFn (fun x => [D x]) →
        ∃ n : Nat, ∀ x : Word, x.length = n → D x ≠ diagHardGW02Lang x := by
      rintro D ⟨W⟩
      let e := eOfProg W.prog W.coeff W.deg 0 0
      refine ⟨2 * e, fun x hx => ?_⟩
      have heven : ¬ (∃ e', diagHardLen e' = x.length) := by
        rintro ⟨e', he'⟩
        have ho := hodd_len e'
        omega
      have hdiv2 : x.length / 2 = e := by rw [hx]; omega
      dsimp only [diagHardGW02Lang]
      rw [dite_eq_right heven, hdiv2, hdiag_tup]
      have hsp : (evalTransducer W.prog x (W.coeff * (x.length + 1) ^ W.deg)).getD [] = [D x] := by
        rw [W.spec x]; rfl
      rw [hsp]
      cases D x <;> decide
    refine ⟨diagHardGW02Lang, ?_, ?_, ?_⟩
    · rintro εFn hε ⟨D, hD, hbound⟩
      obtain ⟨n, hn⟩ := hnot_det D hD
      have hflt : (wordsOfLen n).filter (fun x => D x != diagHardGW02Lang x) = wordsOfLen n := by
        rw [List.filter_eq_self]
        intro x hx
        have hxl := (mem_wordsOfLen_iff n x).mp hx
        simp [hn x hxl]
      have hb := hbound n
      rw [hflt, wordsOfLen_length] at hb
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      have hb' : 1 * (2 : ℚ) ^ n ≤ εFn n * (2 : ℚ) ^ n := by
        rw [one_mul]
        simpa using hb
      have h1 : (1 : ℚ) ≤ εFn n := le_of_mul_le_mul_right hb' h2pos
      have := hε n
      linarith
    · rintro kFn sFn hs ⟨D, hD, hbound⟩
      obtain ⟨n, hn⟩ := hnot_det D hD
      have hunif := (hbound n).1
      have hall : ∀ v : Fin n → Bool, D (finVecToWord v) ≠ diagHardGW02Lang (finVecToWord v) := fun v =>
        hn (finVecToWord v) (HardnessVsRandomnessNW.finVecToWord_length v)
      have hset : badInputSet (fun v : Fin n → Bool => D (finVecToWord v))
          (fun v : Fin n → Bool => diagHardGW02Lang (finVecToWord v)) = Finset.univ := by
        ext v; simp [hall v]
      have herr1 : ErrorFracOnUniform (fun v : Fin n → Bool => D (finVecToWord v))
          (fun v : Fin n → Bool => diagHardGW02Lang (finVecToWord v)) n = 1 := by
        dsimp only [ErrorFracOnUniform]
        rw [hset, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
        push_cast
        exact div_self h2n
      rw [herr1] at hunif
      have hpow : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (sFn n) := pow_le_pow_right₀ (by norm_num) (hs n)
      have hp : (0 : ℚ) < (2 : ℚ) ^ (sFn n) := by positivity
      have : (1 : ℚ) / (2 : ℚ) ^ (sFn n) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hp (by norm_num)]; linarith
      linarith
    · rintro rFn ηFn hη ⟨⟨rc, rk, hr_le⟩, eval, ⟨W⟩, hbound⟩
      obtain ⟨e, he_def⟩ : ∃ e, e = eOfProg W.prog W.coeff W.deg rc rk := ⟨_, rfl⟩
      obtain ⟨n, hn_def⟩ : ∃ n, n = diagHardLen e := ⟨_, rfl⟩
      have hspec_e := diagHardBPPBound_spec e
      have hlen_ge : diagHardBPPBound e ≤ n := hn_def ▸ diagHardLen_ge e
      have htup : diagProgList e = (W.prog, W.coeff, W.deg, rc, rk) := by
        rw [he_def, hdiag_tup]
      have hrc_n : rc * (n + 2) ^ rk < 2 ^ n := by
        have h := hspec_e.2 n hlen_ge
        rw [htup] at h
        exact h
      let m := rFn n
      have hm_lt : m < 2 ^ n := lt_of_le_of_lt (hr_le n) hrc_n
      let x := natToBits n m
      have hx_len : x.length = n := natToBits_length n m
      have hm_idx : bitsToNat x = m := by
        dsimp only [x]
        rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hm_lt]
      have hex_e : ∃ e', diagHardLen e' = x.length := ⟨e, hn_def.symm.trans hx_len.symm⟩
      have he_eq : Classical.choose hex_e = e :=
        diagHardLen_strictMono.injective ((Classical.choose_spec hex_e).trans (hx_len.trans hn_def))
      have hlx : diagHardGW02Lang x =
          !majorityBool (fun ω : Fin (2 ^ m) => eval x (wordAt m ω.val ω.isLt)) := by
        dsimp only [diagHardGW02Lang]
        rw [dite_eq_left hex_e]
        rw [he_eq, htup]
        congr 1
        refine majorityBool_fin_congr (congrArg (2 ^ ·) hm_idx) _ _ fun ω => ?_
        let r := wordAt (bitsToNat x) ω.val ω.isLt
        let r' := wordAt m ω.val ((congrArg (2 ^ ·) hm_idx) ▸ ω.isLt)
        have hrr' : r = r' := by
          dsimp only [r, r']
          congr 1
        have hsp := W.spec (pairWord x r)
        simp only [fstWord_pairWord, sndWord_pairWord] at hsp
        change ((evalTransducer W.prog (pairWord x r)
            (W.coeff * ((pairWord x r).length + 1) ^ W.deg)).getD [] == [true]) = eval x r'
        rw [hsp, hrr']
        cases eval x r' <;> rfl
      have hcard_dis := card_le_two_mul_disagree_of_majorityBool_ne
        (fun ω : Fin (2 ^ m) => eval x (wordAt m ω.val ω.isLt))
        (diagHardGW02Lang x) (by rw [hlx]; simp)
      have hcard_eq :
          (Finset.univ.filter fun ω : Fin (2 ^ m) =>
            eval x (wordAt m ω.val ω.isLt) ≠ diagHardGW02Lang x).card =
          ((wordsOfLen m).filter (fun ω => eval x ω != diagHardGW02Lang x)).length := by
        have hnd : ((wordsOfLen m).filter (fun ω => eval x ω != diagHardGW02Lang x)).Nodup :=
          (wordsOfLen_nodup m).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_bij (fun (ω : Fin (2 ^ m)) _ => wordAt m ω.val ω.isLt) ?_ ?_ ?_
        · intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_toFinset, List.mem_filter, bne_iff_ne] at hω ⊢
          exact ⟨List.getElem_mem _, hω⟩
        · intro a _ b _ heq
          exact Fin.ext ((wordsOfLen_nodup m).getElem_inj_iff.mp heq)
        · intro r hr
          simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne,
            Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hr.1
          have hk' : k < 2 ^ m := (wordsOfLen_length m) ▸ hk
          refine ⟨⟨k, hk'⟩, ?_, ?_⟩
          · dsimp only [wordAt]; rw [heq]; exact hr.2
          · dsimp only [wordAt]; exact heq
      rw [Fintype.card_fin, hcard_eq] at hcard_dis
      have hb := hbound x
      dsimp only at hb
      rw [hx_len] at hb
      change ((wordsOfLen m).filter (fun ω => eval x ω != diagHardGW02Lang x)).length * (1 : ℚ) ≤
        ηFn n * (2 : ℚ) ^ m at hb
      have h2m_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      have hcard_q : (2 : ℚ) ^ m ≤
          2 * (((wordsOfLen m).filter (fun ω => eval x ω != diagHardGW02Lang x)).length : ℚ) := by
        exact_mod_cast hcard_dis
      have hhalf : (1 : ℚ) / 2 ≤ ηFn n := by
        nlinarith
      have := hη n
      linarith

private def allGatesWF (baseN : Nat) : List B2Gate → Bool
  | [] => true
  | g :: gs => decide (g.lhs < baseN ∧ g.rhs < baseN) && allGatesWF (baseN + 1) gs

private theorem allGatesWF_iff (baseN : Nat) :
    ∀ gs : List B2Gate,
      allGatesWF baseN gs = true ↔
        ∀ (i : Nat) (hi : i < gs.length),
          gs[i].lhs < baseN + i ∧ gs[i].rhs < baseN + i
  | [] => by simp [allGatesWF]
  | g :: gs => by
      simp only [allGatesWF, Bool.and_eq_true, decide_eq_true_eq]
      rw [allGatesWF_iff (baseN + 1) gs]
      constructor
      · rintro ⟨hg, hrest⟩ i hi
        cases i with
        | zero => simpa using hg
        | succ j =>
            have hj := hrest j (by simpa using hi)
            simpa only [List.getElem_cons_succ, show baseN + (j + 1) = (baseN + 1) + j by omega]
              using hj
      · intro h
        refine ⟨h 0 (by simp), fun j hj => ?_⟩
        have hj' := h (j + 1) (by simpa using hj)
        simpa only [List.getElem_cons_succ, show (baseN + 1) + j = baseN + (j + 1) by omega]
          using hj'

private theorem allGatesWF_append (baseN : Nat) :
    ∀ gs₁ gs₂ : List B2Gate,
      allGatesWF baseN gs₁ = true → allGatesWF (baseN + gs₁.length) gs₂ = true →
      allGatesWF baseN (gs₁ ++ gs₂) = true
  | [], gs₂, _, h2 => by simpa using h2
  | g :: gs₁, gs₂, h1, h2 => by
      simp only [List.cons_append, allGatesWF, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, allGatesWF_append (baseN + 1) gs₁ gs₂ h1.2 ?_⟩
      simpa only [List.length_cons, show (baseN + 1) + gs₁.length = baseN + (gs₁.length + 1) by omega]
        using h2

private def mapGateWire (offset k : Nat) (inWires : Fin k → Nat) (w : Nat) : Nat :=
  if h : w < k then inWires ⟨w, h⟩ else offset + (w - k)

private def notLeftOp : B2Op := ⟨true, true, false, false⟩

private def instantiateSubcircuit (baseN : Nat) (gs : List B2Gate) (wFalse : Nat)
    {k : Nat} (inWires : Fin k → Nat) (C : B2Circuit) : List B2Gate × Nat :=
  let offset := baseN + gs.length
  let mapped : List B2Gate := C.gates.map fun g : B2Gate =>
    ⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩
  let gs1 := gs ++ mapped
  match C.out with
  | .const false => (gs1, wFalse)
  | .const true => (gs1 ++ [⟨B2Op.constOp true, 0, 0⟩], baseN + gs1.length)
  | .wire idx false => (gs1, mapGateWire offset k inWires idx)
  | .wire idx true => (gs1 ++ [⟨notLeftOp, mapGateWire offset k inWires idx, 0⟩], baseN + gs1.length)

private theorem instantiateSubcircuit_wf {baseN : Nat} (hb : 0 < baseN) (gs : List B2Gate)
    (hwf_gs : allGatesWF baseN gs = true) (wFalse : Nat) (hwFalse : wFalse < baseN + gs.length)
    {k : Nat} (inWires : Fin k → Nat) (hin : ∀ i : Fin k, inWires i < baseN + gs.length)
    (C : B2Circuit) (hCwf : C.WellFormed) (hvc : C.varCount = k) :
    let res := instantiateSubcircuit baseN gs wFalse inWires C
    allGatesWF baseN res.1 = true ∧ res.2 < baseN + res.1.length ∧
      res.1.length ≤ gs.length + C.size + 1 := by
  dsimp only [instantiateSubcircuit]
  let offset := baseN + gs.length
  let mapped : List B2Gate := C.gates.map fun g : B2Gate =>
    ⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩
  have hmapW_lt : ∀ w m : Nat, w < k + m → mapGateWire offset k inWires w < offset + m := by
    intro w m hw
    dsimp only [mapGateWire]
    by_cases hwk : w < k
    · rw [dite_eq_left hwk]; exact lt_of_lt_of_le (hin ⟨w, hwk⟩) (Nat.le_add_right _ _)
    · rw [dite_eq_right hwk]; omega
  have hwf_mapped : allGatesWF (baseN + gs.length) mapped = true := by
    rw [allGatesWF_iff]
    intro i hi
    have hi' : i < C.gates.length := by simpa [mapped] using hi
    have hgi := hCwf.2 ⟨i, hi'⟩
    rw [hvc] at hgi
    simp only [mapped, List.getElem_map]
    exact ⟨hmapW_lt _ i hgi.1, hmapW_lt _ i hgi.2⟩
  have hwf_gs1 : allGatesWF baseN (gs ++ mapped) = true :=
    allGatesWF_append baseN gs mapped hwf_gs hwf_mapped
  have hlen_gs1 : (gs ++ mapped).length = gs.length + C.gates.length := by
    simp [mapped]
  have hout := hCwf.1
  rw [hvc] at hout
  cases houtC : C.out with
  | const b =>
      cases b with
      | false =>
          refine ⟨hwf_gs1, lt_of_lt_of_le hwFalse (by simp), by simp [B2Circuit.size]⟩
      | true =>
          refine ⟨allGatesWF_append baseN (gs ++ mapped) _ hwf_gs1 ?_, ?_, ?_⟩
          · simp only [allGatesWF, Bool.and_true, decide_eq_true_eq]
            exact ⟨Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _), Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)⟩
          · simp
          · dsimp only [B2Circuit.size]
            simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
            omega
  | wire idx neg =>
      rw [houtC] at hout
      simp only [B2Out.valid, decide_eq_true_eq] at hout
      have hidx_lt : mapGateWire offset k inWires idx < baseN + (gs ++ mapped).length := by
        rw [hlen_gs1, ← Nat.add_assoc]
        exact hmapW_lt idx C.gates.length hout
      cases neg with
      | false =>
          exact ⟨hwf_gs1, hidx_lt, by simp [B2Circuit.size]⟩
      | true =>
          refine ⟨allGatesWF_append baseN (gs ++ mapped) _ hwf_gs1 ?_, ?_, ?_⟩
          · simp only [allGatesWF, Bool.and_true, decide_eq_true_eq]
            exact ⟨hidx_lt, Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)⟩
          · simp
          · dsimp only [B2Circuit.size]
            simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
            omega

private theorem evalB2Gates_mapReloc (offset k : Nat) (inWires : Fin k → Nat)
    (hin : ∀ i : Fin k, inWires i < offset) :
    ∀ (cGates : List B2Gate) (p : Nat) (origVals curVals : Word),
      origVals.length = k + p → curVals.length = offset + p →
      (∀ i : Fin k, OracleCircuit.lookup curVals (inWires i) = OracleCircuit.lookup origVals i.val) →
      (∀ w : Nat, k ≤ w → w < k + p →
        OracleCircuit.lookup curVals (offset + (w - k)) = OracleCircuit.lookup origVals w) →
      (∀ (i : Nat) (hi : i < cGates.length),
        cGates[i].lhs < k + p + i ∧ cGates[i].rhs < k + p + i) →
      ∀ w : Nat, w < k + p + cGates.length →
        OracleCircuit.lookup (evalB2Gates (cGates.map fun g =>
            ⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩) curVals)
          (mapGateWire offset k inWires w) =
        OracleCircuit.lookup (evalB2Gates cGates origVals) w
  | [], p, origVals, curVals, horig, _, h_in, h_mid, _, w, hw => by
      dsimp only [List.map_nil, evalB2Gates, mapGateWire]
      by_cases hwk : w < k
      · rw [dite_eq_left hwk]; exact h_in ⟨w, hwk⟩
      · rw [dite_eq_right hwk]
        have hlt : w < k + p := by simpa using hw
        exact h_mid w (Nat.le_of_not_lt hwk) hlt
  | g :: rest, p, origVals, curVals, horig, hcur, h_in, h_mid, hwf, w, hw => by
      have hg0 := hwf 0 (by simp)
      simp only [Nat.add_zero] at hg0
      have hread_w : ∀ z : Nat, z < k + p →
          OracleCircuit.lookup curVals (mapGateWire offset k inWires z) =
            OracleCircuit.lookup origVals z := fun z hz => by
        dsimp only [mapGateWire]
        by_cases hzk : z < k
        · rw [dite_eq_left hzk]; exact h_in ⟨z, hzk⟩
        · rw [dite_eq_right hzk]; exact h_mid z (Nat.le_of_not_lt hzk) hz
      let bitVal := g.op.eval (OracleCircuit.lookup origVals g.lhs) (OracleCircuit.lookup origVals g.rhs)
      have heq_bit : g.op.eval (OracleCircuit.lookup curVals (mapGateWire offset k inWires g.lhs))
          (OracleCircuit.lookup curVals (mapGateWire offset k inWires g.rhs)) = bitVal := by
        rw [hread_w g.lhs hg0.1, hread_w g.rhs hg0.2]
      simp only [List.map_cons, evalB2Gates]
      rw [heq_bit]
      apply evalB2Gates_mapReloc offset k inWires hin rest (p + 1) (origVals ++ [bitVal])
        (curVals ++ [bitVal])
      · simp [horig, Nat.add_assoc]
      · simp [hcur, Nat.add_assoc]
      · intro i
        have hi_c : inWires i < curVals.length := hcur ▸ lt_of_lt_of_le (hin i) (Nat.le_add_right _ _)
        have hi_o : i.val < origVals.length := horig ▸ lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
        rw [lookup_append_left_lt hi_c, lookup_append_left_lt hi_o]
        exact h_in i
      · intro u hku hukp
        by_cases hlast : u = k + p
        · subst hlast
          have h1 : offset + (k + p - k) = curVals.length := by rw [hcur]; omega
          rw [h1, lookup_append_singleton_eq rfl, lookup_append_singleton_eq horig]
        · have hlt : u < k + p := by omega
          have hcu : offset + (u - k) < curVals.length := by rw [hcur]; omega
          have hou : u < origVals.length := by rw [horig]; omega
          rw [lookup_append_left_lt hcu, lookup_append_left_lt hou]
          exact h_mid u hku hlt
      · intro i hi
        have hi' := hwf (i + 1) (by simpa using hi)
        simpa only [List.getElem_cons_succ, show k + (p + 1) + i = k + p + (i + 1) by omega] using hi'
      · simpa only [List.length_cons, show k + (p + 1) + rest.length = k + p + (rest.length + 1) by omega]
          using hw

private theorem instantiateSubcircuit_eval {baseN : Nat} (_hb : 0 < baseN) (gs : List B2Gate)
    (wFalse : Nat) (hwFalse : wFalse < baseN + gs.length)
    (hwFalse_val : ∀ vals : Word, vals.length = baseN →
      OracleCircuit.lookup (evalB2Gates gs vals) wFalse = false)
    {k : Nat} (inWires : Fin k → Nat) (hin : ∀ i : Fin k, inWires i < baseN + gs.length)
    (C : B2Circuit) (hCwf : C.WellFormed) (hvc : C.varCount = k) (vals : Word)
    (hvals : vals.length = baseN) :
    let res := instantiateSubcircuit baseN gs wFalse inWires C
    OracleCircuit.lookup (evalB2Gates res.1 vals) res.2 =
      evalB2Fin C (fun i => OracleCircuit.lookup (evalB2Gates gs vals) (inWires i)) := by
  dsimp only [instantiateSubcircuit]
  let offset := baseN + gs.length
  let cur0 := evalB2Gates gs vals
  have hcur0_len : cur0.length = offset := by simp [cur0, evalB2Gates_length, hvals, offset]
  let inVec : Fin k → Bool := fun i => OracleCircuit.lookup cur0 (inWires i)
  have hmap_rel : ∀ w : Nat, w < k + C.gates.length →
      OracleCircuit.lookup (evalB2Gates (C.gates.map fun g =>
          ⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩) cur0)
        (mapGateWire offset k inWires w) =
      OracleCircuit.lookup (evalB2Gates C.gates (HardnessVsRandomnessNW.finVecToWord inVec)) w := by
    apply evalB2Gates_mapReloc offset k inWires hin C.gates 0
      (HardnessVsRandomnessNW.finVecToWord inVec) cur0
    · rw [HardnessVsRandomnessNW.finVecToWord_length, Nat.add_zero]
    · simp [hcur0_len]
    · intro i
      exact (HardnessVsRandomnessNW.lookup_finVecToWord inVec i).symm
    · intro w h1 h2; omega
    · intro i hi; have := hCwf.2 ⟨i, hi⟩; rw [hvc] at this; simpa using this
  have hgs1_eq : evalB2Gates (gs ++ C.gates.map fun g =>
      ⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩) vals =
      evalB2Gates (C.gates.map fun g =>
        ⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩) cur0 :=
    evalB2Gates_append gs _ vals
  have hC_eval : evalB2Fin C inVec =
      C.out.eval (evalB2Gates C.gates (HardnessVsRandomnessNW.finVecToWord inVec)) := by
    dsimp only [evalB2Fin, B2Circuit.eval]
    rw [hvc, padInput_eq_self (HardnessVsRandomnessNW.finVecToWord_length inVec)]
  rw [hC_eval]
  have hout := hCwf.1; rw [hvc] at hout
  cases houtC : C.out with
  | const b =>
      cases b with
      | false =>
          rw [hgs1_eq, evalB2Gates_prefix _ cur0 (by rw [hcur0_len]; exact hwFalse)]
          exact hwFalse_val vals hvals
      | true =>
          rw [evalB2Gates_append, hgs1_eq]
          have hlen : (evalB2Gates (C.gates.map fun g : B2Gate =>
              (⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩ : B2Gate)) cur0).length =
              baseN + (gs ++ C.gates.map fun g : B2Gate =>
                (⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩ : B2Gate)).length := by
            simp [evalB2Gates_length, hcur0_len, offset, Nat.add_assoc]
          rw [evalB2Gates, evalB2Gates, lookup_append_singleton_eq hlen]
          simp only [B2Op.constOp, B2Op.eval, B2Out.eval]
          cases OracleCircuit.lookup (evalB2Gates (C.gates.map fun g : B2Gate =>
            (⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩ : B2Gate)) cur0) 0 <;> rfl
  | wire idx neg =>
      rw [houtC] at hout
      simp only [B2Out.valid, decide_eq_true_eq] at hout
      have hidx := hmap_rel idx hout
      cases neg with
      | false =>
          rw [hgs1_eq]; simpa [B2Out.eval] using hidx
      | true =>
          rw [evalB2Gates_append, hgs1_eq]
          let mid := evalB2Gates (C.gates.map fun g : B2Gate =>
            (⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩ : B2Gate)) cur0
          have hlen : mid.length =
              baseN + (gs ++ C.gates.map fun g : B2Gate =>
                (⟨g.op, mapGateWire offset k inWires g.lhs, mapGateWire offset k inWires g.rhs⟩ : B2Gate)).length := by
            simp [mid, evalB2Gates_length, hcur0_len, offset, Nat.add_assoc]
          have hgate : evalB2Gates [⟨notLeftOp, mapGateWire offset k inWires idx, 0⟩] mid =
              mid ++ [!(OracleCircuit.lookup mid (mapGateWire offset k inWires idx))] := by
            simp only [evalB2Gates, notLeftOp, B2Op.eval]
            cases OracleCircuit.lookup mid (mapGateWire offset k inWires idx) <;>
              cases OracleCircuit.lookup mid 0 <;> rfl
          rw [hgate, lookup_append_singleton_eq hlen]
          rw [hidx]
          simp [B2Out.eval]

private theorem instantiateSubcircuit_append {baseN : Nat} (gs : List B2Gate) (wFalse : Nat)
    {k : Nat} (inWires : Fin k → Nat) (C : B2Circuit) :
    ∃ suf : List B2Gate, (instantiateSubcircuit baseN gs wFalse inWires C).1 = gs ++ suf := by
  dsimp only [instantiateSubcircuit]
  cases C.out with
  | const b => cases b <;> [exact ⟨_, rfl⟩; exact ⟨_, List.append_assoc _ _ _⟩]
  | wire idx neg => cases neg <;> [exact ⟨_, rfl⟩; exact ⟨_, List.append_assoc _ _ _⟩]

private theorem bitsToNat_lt : ∀ bs : Word, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt bs
      simp only [bitsToNat, List.length_cons, Nat.pow_succ']
      cases b <;> simp <;> omega

private theorem bitsToNat_replicate_false : ∀ k : Nat, bitsToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, bitsToNat, bitsToNat_replicate_false k]

private def addCarryBit (baseN : Nat) (gs : List B2Gate) :
    List Nat → Nat → List B2Gate × List Nat
  | [], _ => (gs, [])
  | a :: as, c =>
      let sumWire := baseN + gs.length
      let carryWire := sumWire + 1
      let gs1 := gs ++ [⟨B2Op.xorOp, a, c⟩, ⟨B2Op.andOp, a, c⟩]
      let res := addCarryBit baseN gs1 as carryWire
      (res.1, sumWire :: res.2)

private theorem addCarryBit_wf (baseN : Nat) :
    ∀ (acc : List Nat) (gs : List B2Gate) (c : Nat),
      allGatesWF baseN gs = true → (∀ w ∈ acc, w < baseN + gs.length) →
      c < baseN + gs.length →
      let res := addCarryBit baseN gs acc c
      allGatesWF baseN res.1 = true ∧ res.2.length = acc.length ∧
      (∀ w ∈ res.2, w < baseN + res.1.length) ∧
      res.1.length = gs.length + 2 * acc.length ∧ ∃ suf, res.1 = gs ++ suf
  | [], gs, _, hwf, _, _ => ⟨hwf, rfl, (fun _ h => by cases h), rfl, ⟨[], by simp [addCarryBit]⟩⟩
  | a :: as, gs, c, hwf, hacc, hc => by
      have ha : a < baseN + gs.length := hacc a List.mem_cons_self
      let g1 : B2Gate := ⟨B2Op.xorOp, a, c⟩
      let g2 : B2Gate := ⟨B2Op.andOp, a, c⟩
      let gs1 := gs ++ [g1, g2]
      have hwf12 : allGatesWF (baseN + gs.length) [g1, g2] = true := by
        simp only [allGatesWF, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, g1, g2]
        exact ⟨⟨ha, hc⟩, Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hc⟩
      have hwf1 : allGatesWF baseN gs1 = true := allGatesWF_append baseN gs [g1, g2] hwf hwf12
      have hlen1 : gs1.length = gs.length + 2 := by simp [gs1]
      have has : ∀ w ∈ as, w < baseN + gs1.length := fun w hw => by
        have := hacc w (List.mem_cons_of_mem a hw); rw [hlen1]; omega
      have hcw : baseN + gs.length + 1 < baseN + gs1.length := by rw [hlen1]; omega
      obtain ⟨hwf_r, hlen_r, hmem_r, hgs_r, suf, hsuf⟩ :=
        addCarryBit_wf baseN as gs1 (baseN + gs.length + 1) hwf1 has hcw
      dsimp only [gs1, g1, g2] at hwf_r hlen_r hmem_r hgs_r hsuf
      dsimp only [addCarryBit]
      refine ⟨hwf_r, by simp [hlen_r], fun w hw => ?_, ?_,
        ⟨[g1, g2] ++ suf, by rw [hsuf, List.append_assoc]⟩⟩
      · rcases List.mem_cons.mp hw with rfl | hmem
        · rw [hgs_r, List.length_append, List.length_cons, List.length_cons, List.length_nil]
          omega
        · exact hmem_r w hmem
      · rw [hgs_r, List.length_append, List.length_cons, List.length_cons, List.length_nil,
          List.length_cons]
        omega

private theorem evalB2Gates_two_gates {baseN : Nat} (gs : List B2Gate) (a c : Nat)
    (vals : Word) (hvals : vals.length = baseN)
    (ha : a < baseN + gs.length) (hc : c < baseN + gs.length) :
    let v0 := evalB2Gates gs vals
    evalB2Gates (gs ++ [⟨B2Op.xorOp, a, c⟩, ⟨B2Op.andOp, a, c⟩]) vals =
      v0 ++ [xor (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c),
        OracleCircuit.lookup v0 a && OracleCircuit.lookup v0 c] := by
  intro v0
  have hv0 : v0.length = baseN + gs.length := by simp [v0, evalB2Gates_length, hvals]
  have ha' : a < v0.length := hv0 ▸ ha
  have hc' : c < v0.length := hv0 ▸ hc
  rw [evalB2Gates_append]
  change evalB2Gates [⟨B2Op.xorOp, a, c⟩, ⟨B2Op.andOp, a, c⟩] v0 = _
  rw [evalB2Gates, evalB2Gates, evalB2Gates]
  rw [lookup_append_left_lt ha', lookup_append_left_lt hc']
  have hx : B2Op.xorOp.eval (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) =
      xor (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) := by
    cases OracleCircuit.lookup v0 a <;> cases OracleCircuit.lookup v0 c <;> rfl
  have hand : B2Op.andOp.eval (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) =
      (OracleCircuit.lookup v0 a && OracleCircuit.lookup v0 c) := by
    cases OracleCircuit.lookup v0 a <;> cases OracleCircuit.lookup v0 c <;> rfl
  rw [hx, hand, List.append_assoc]
  rfl

private theorem addCarryBit_eval (baseN : Nat) (vals : Word) (hvals : vals.length = baseN) :
    ∀ (acc : List Nat) (gs : List B2Gate) (c : Nat),
      allGatesWF baseN gs = true → (∀ w ∈ acc, w < baseN + gs.length) →
      c < baseN + gs.length →
      let v0 := evalB2Gates gs vals
      bitsToNat (acc.map (OracleCircuit.lookup v0)) +
          (if OracleCircuit.lookup v0 c then 1 else 0) < 2 ^ acc.length →
      let res := addCarryBit baseN gs acc c
      bitsToNat (res.2.map (OracleCircuit.lookup (evalB2Gates res.1 vals))) =
        bitsToNat (acc.map (OracleCircuit.lookup v0)) +
          (if OracleCircuit.lookup v0 c then 1 else 0)
  | [], gs, c, _, _, _, hlt => by
      dsimp only at hlt ⊢
      have hcF : OracleCircuit.lookup (evalB2Gates gs vals) c = false := by
        cases h : OracleCircuit.lookup (evalB2Gates gs vals) c with
        | false => rfl
        | true => simp [bitsToNat, h] at hlt
      simp [addCarryBit, bitsToNat, hcF]
  | a :: as, gs, c, hwf, hacc, hc, hlt => by
      dsimp only at hlt ⊢
      let v0 := evalB2Gates gs vals
      have hv0_len : v0.length = baseN + gs.length := by simp [v0, evalB2Gates_length, hvals]
      have ha : a < baseN + gs.length := hacc a List.mem_cons_self
      let g1 : B2Gate := ⟨B2Op.xorOp, a, c⟩
      let g2 : B2Gate := ⟨B2Op.andOp, a, c⟩
      let gs1 := gs ++ [g1, g2]
      have hwf12 : allGatesWF (baseN + gs.length) [g1, g2] = true := by
        simp only [allGatesWF, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, g1, g2]
        exact ⟨⟨ha, hc⟩, Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hc⟩
      have hwf1 : allGatesWF baseN gs1 = true := allGatesWF_append baseN gs [g1, g2] hwf hwf12
      have hlen1 : gs1.length = gs.length + 2 := by simp [gs1]
      have has : ∀ w ∈ as, w < baseN + gs1.length := fun w hw => by
        have := hacc w (List.mem_cons_of_mem a hw); rw [hlen1]; omega
      have hcw : baseN + gs.length + 1 < baseN + gs1.length := by rw [hlen1]; omega
      have hv1_eq : evalB2Gates gs1 vals =
          v0 ++ [xor (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c),
            OracleCircuit.lookup v0 a && OracleCircuit.lookup v0 c] :=
        evalB2Gates_two_gates gs a c vals hvals ha hc
      have hv1_pre : ∀ w < baseN + gs.length,
          OracleCircuit.lookup (evalB2Gates gs1 vals) w = OracleCircuit.lookup v0 w := fun w hw => by
        rw [hv1_eq, lookup_append_left_lt (hv0_len ▸ hw)]
      have hmap_as : as.map (OracleCircuit.lookup (evalB2Gates gs1 vals)) =
          as.map (OracleCircuit.lookup v0) :=
        List.map_congr_left fun w hw => hv1_pre w (hacc w (List.mem_cons_of_mem a hw))
      have hcw_val : OracleCircuit.lookup (evalB2Gates gs1 vals) (baseN + gs.length + 1) =
          (OracleCircuit.lookup v0 a && OracleCircuit.lookup v0 c) := by
        rw [hv1_eq, ← hv0_len]
        simp only [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        rfl
      have hsw_val : OracleCircuit.lookup (evalB2Gates gs1 vals) (baseN + gs.length) =
          xor (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) := by
        rw [hv1_eq, ← hv0_len]
        simp only [OracleCircuit.lookup, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have hsplit_bits :
          2 * (if OracleCircuit.lookup v0 a && OracleCircuit.lookup v0 c then 1 else 0) +
            (if xor (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) then 1 else 0) =
          (if OracleCircuit.lookup v0 a then 1 else 0) +
            (if OracleCircuit.lookup v0 c then 1 else 0) := by
        cases OracleCircuit.lookup v0 a <;> cases OracleCircuit.lookup v0 c <;> rfl
      have hih_pre : bitsToNat (as.map (OracleCircuit.lookup (evalB2Gates gs1 vals))) +
          (if OracleCircuit.lookup (evalB2Gates gs1 vals) (baseN + gs.length + 1) then 1 else 0) <
          2 ^ as.length := by
        rw [hmap_as, hcw_val]
        simp only [List.map_cons, List.length_cons, bitsToNat, Nat.pow_succ'] at hlt
        dsimp only [v0] at hsplit_bits ⊢
        have _ := hsplit_bits
        omega
      have ih := addCarryBit_eval baseN vals hvals as gs1 (baseN + gs.length + 1)
        hwf1 has hcw hih_pre
      obtain ⟨_, _, _, _, suf, hsuf⟩ := addCarryBit_wf baseN as gs1 (baseN + gs.length + 1) hwf1 has hcw
      have hsw_res : OracleCircuit.lookup (evalB2Gates
          (addCarryBit baseN (gs ++ [⟨B2Op.xorOp, a, c⟩, ⟨B2Op.andOp, a, c⟩]) as
            (baseN + gs.length + 1)).1 vals) (baseN + gs.length) =
          xor (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) := by
        dsimp only [gs1, g1, g2] at hsuf
        rw [hsuf, evalB2Gates_append, evalB2Gates_prefix suf _ (by
          rw [evalB2Gates_length, hvals, List.length_append, List.length_cons, List.length_cons,
            List.length_nil]
          omega)]
        exact hsw_val
      dsimp only [gs1, g1, g2] at ih hmap_as hcw_val
      have hstep : addCarryBit baseN gs (a :: as) c =
          ((addCarryBit baseN (gs ++ [⟨B2Op.xorOp, a, c⟩, ⟨B2Op.andOp, a, c⟩]) as
            (baseN + gs.length + 1)).1,
           (baseN + gs.length) :: (addCarryBit baseN
             (gs ++ [⟨B2Op.xorOp, a, c⟩, ⟨B2Op.andOp, a, c⟩]) as (baseN + gs.length + 1)).2) :=
        rfl
      dsimp only [v0] at ih hmap_as hcw_val hsw_res
      rw [hstep]
      simp only [List.map_cons, bitsToNat]
      rw [hsw_res, ih, hmap_as, hcw_val]
      cases OracleCircuit.lookup (evalB2Gates gs vals) a <;>
        cases OracleCircuit.lookup (evalB2Gates gs vals) c <;>
        simp <;> omega

private def addCarryLoop (baseN : Nat) (gs : List B2Gate) :
    List Nat → List Nat → List B2Gate × List Nat
  | [], acc => (gs, acc)
  | x :: xs, acc =>
      let r1 := addCarryBit baseN gs acc x
      addCarryLoop baseN r1.1 xs r1.2

private theorem addCarryLoop_wf (baseN : Nat) :
    ∀ (inputs acc : List Nat) (gs : List B2Gate),
      allGatesWF baseN gs = true →
      (∀ w ∈ inputs, w < baseN + gs.length) →
      (∀ w ∈ acc, w < baseN + gs.length) →
      let res := addCarryLoop baseN gs inputs acc
      allGatesWF baseN res.1 = true ∧ res.2.length = acc.length ∧
      (∀ w ∈ res.2, w < baseN + res.1.length) ∧
      res.1.length = gs.length + 2 * inputs.length * acc.length ∧
      ∃ suf, res.1 = gs ++ suf
  | [], acc, gs, hwf, _, hacc => ⟨hwf, rfl, hacc, by simp [addCarryLoop], ⟨[], by simp [addCarryLoop]⟩⟩
  | x :: xs, acc, gs, hwf, hin, hacc => by
      obtain ⟨hwf1, hlen1, hacc1, hgs1, suf1, hsuf1⟩ :=
        addCarryBit_wf baseN acc gs x hwf hacc (hin x List.mem_cons_self)
      let r1 := addCarryBit baseN gs acc x
      have hxs : ∀ w ∈ xs, w < baseN + r1.1.length := fun w hw => by
        have := hin w (List.mem_cons_of_mem x hw); dsimp only [r1]; rw [hgs1]; omega
      obtain ⟨hwf2, hlen2, hacc2, hgs2, suf2, hsuf2⟩ :=
        addCarryLoop_wf baseN xs r1.2 r1.1 hwf1 hxs hacc1
      dsimp only [r1] at hwf2 hlen2 hacc2 hgs2 hsuf2
      dsimp only [addCarryLoop]
      refine ⟨hwf2, hlen2.trans hlen1, hacc2, ?_, ⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩⟩
      rw [hgs2, hgs1, hlen1, List.length_cons]
      ring

private theorem addCarryLoop_eval (baseN : Nat) (vals : Word) (hvals : vals.length = baseN) :
    ∀ (inputs acc : List Nat) (gs : List B2Gate),
      allGatesWF baseN gs = true →
      (∀ w ∈ inputs, w < baseN + gs.length) →
      (∀ w ∈ acc, w < baseN + gs.length) →
      let v0 := evalB2Gates gs vals
      bitsToNat (acc.map (OracleCircuit.lookup v0)) +
          inputs.countP (fun w => OracleCircuit.lookup v0 w) < 2 ^ acc.length →
      let res := addCarryLoop baseN gs inputs acc
      bitsToNat (res.2.map (OracleCircuit.lookup (evalB2Gates res.1 vals))) =
        bitsToNat (acc.map (OracleCircuit.lookup v0)) +
          inputs.countP (fun w => OracleCircuit.lookup v0 w)
  | [], acc, gs, _, _, _, _ => by simp [addCarryLoop]
  | x :: xs, acc, gs, hwf, hin, hacc, hlt => by
      dsimp only at hlt ⊢
      let v0 := evalB2Gates gs vals
      have hv0_len : v0.length = baseN + gs.length := by simp [v0, evalB2Gates_length, hvals]
      have hx : x < baseN + gs.length := hin x List.mem_cons_self
      obtain ⟨hwf1, hlen1, hacc1, hgs1, suf1, hsuf1⟩ :=
        addCarryBit_wf baseN acc gs x hwf hacc hx
      let r1 := addCarryBit baseN gs acc x
      let v1 := evalB2Gates r1.1 vals
      have hv1_pre : ∀ w < baseN + gs.length, OracleCircuit.lookup v1 w = OracleCircuit.lookup v0 w :=
        fun w hw => by
          dsimp only [v1, r1]
          rw [hsuf1, evalB2Gates_append, evalB2Gates_prefix suf1 _ (hv0_len ▸ hw)]
      have hxs : ∀ w ∈ xs, w < baseN + r1.1.length := fun w hw => by
        have := hin w (List.mem_cons_of_mem x hw); dsimp only [r1]; rw [hgs1]; omega
      have hcnt_xs : xs.countP (fun w => OracleCircuit.lookup (evalB2Gates
            (addCarryBit baseN gs acc x).1 vals) w) =
          xs.countP (fun w => OracleCircuit.lookup (evalB2Gates gs vals) w) :=
        List.countP_congr fun w hw => by
          simp [hv1_pre w (hin w (List.mem_cons_of_mem x hw)), r1, v1, v0]
      have hstep_lt : bitsToNat (acc.map (OracleCircuit.lookup v0)) +
          (if OracleCircuit.lookup v0 x then 1 else 0) < 2 ^ acc.length := by
        dsimp only [v0] at hlt ⊢
        rw [List.countP_cons] at hlt
        by_cases hxval : OracleCircuit.lookup (evalB2Gates gs vals) x = true <;>
          simp [hxval] at hlt ⊢ <;> omega
      have hbit := addCarryBit_eval baseN vals hvals acc gs x hwf hacc hx hstep_lt
      have hih_lt : bitsToNat (r1.2.map (OracleCircuit.lookup v1)) +
          xs.countP (fun w => OracleCircuit.lookup v1 w) < 2 ^ r1.2.length := by
        rw [hlen1]
        dsimp only [r1, v1, v0] at hbit hlt ⊢
        rw [hcnt_xs, hbit]
        rw [List.countP_cons] at hlt
        by_cases hxval : OracleCircuit.lookup (evalB2Gates gs vals) x = true <;>
          simp [hxval] at hlt ⊢ <;> omega
      have ih := addCarryLoop_eval baseN vals hvals xs r1.2 r1.1 hwf1 hxs hacc1 hih_lt
      dsimp only [addCarryLoop]
      rw [ih]
      dsimp only [r1, v1, v0] at hcnt_xs ⊢
      rw [hcnt_xs, hbit, List.countP_cons]
      by_cases hxval : OracleCircuit.lookup (evalB2Gates gs vals) x = true <;>
        (simp [hxval]; try omega)

private def cmpGeLoop (baseN : Nat) (gs : List B2Gate) :
    List Nat → Nat → Nat → List B2Gate × Nat
  | [], _, c => (gs, c)
  | a :: rest, T, c =>
      let op := if T % 2 == 1 then B2Op.andOp else B2Op.orOp
      let cWire := baseN + gs.length
      cmpGeLoop baseN (gs ++ [⟨op, a, c⟩]) rest (T / 2) cWire

private theorem cmpGeLoop_wf (baseN : Nat) :
    ∀ (acc : List Nat) (gs : List B2Gate) (T c : Nat),
      allGatesWF baseN gs = true →
      (∀ w ∈ acc, w < baseN + gs.length) →
      c < baseN + gs.length →
      let res := cmpGeLoop baseN gs acc T c
      allGatesWF baseN res.1 = true ∧ res.2 < baseN + res.1.length ∧
      res.1.length = gs.length + acc.length ∧ ∃ suf, res.1 = gs ++ suf
  | [], gs, _, c, hwf, _, hc => ⟨hwf, hc, rfl, ⟨[], by simp [cmpGeLoop]⟩⟩
  | a :: rest, gs, T, c, hwf, hacc, hc => by
      let op := if T % 2 == 1 then B2Op.andOp else B2Op.orOp
      let g : B2Gate := ⟨op, a, c⟩
      let gs1 := gs ++ [g]
      have ha : a < baseN + gs.length := hacc a List.mem_cons_self
      have hwf1 : allGatesWF baseN gs1 = true :=
        allGatesWF_append baseN gs [g] hwf
          (by simp only [allGatesWF, Bool.and_true, decide_eq_true_eq, g]; exact ⟨ha, hc⟩)
      have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
      have hrest : ∀ w ∈ rest, w < baseN + gs1.length := fun w hw => by
        have := hacc w (List.mem_cons_of_mem a hw); rw [hlen1]; omega
      have hcw : baseN + gs.length < baseN + gs1.length := by rw [hlen1]; omega
      obtain ⟨hwf2, hres2, hlen2, suf, hsuf⟩ :=
        cmpGeLoop_wf baseN rest gs1 (T / 2) (baseN + gs.length) hwf1 hrest hcw
      dsimp only [gs1, g, op] at hwf2 hres2 hlen2 hsuf
      dsimp only [cmpGeLoop]
      refine ⟨hwf2, hres2, by rw [hlen2, hlen1, List.length_cons]; omega,
        ⟨g :: suf, by rw [hsuf, List.append_assoc]; rfl⟩⟩

private theorem cmpGeLoop_eval (baseN : Nat) (vals : Word) (hvals : vals.length = baseN) :
    ∀ (acc : List Nat) (gs : List B2Gate) (T c : Nat),
      allGatesWF baseN gs = true →
      (∀ w ∈ acc, w < baseN + gs.length) →
      c < baseN + gs.length →
      T < 2 ^ acc.length →
      let v0 := evalB2Gates gs vals
      let res := cmpGeLoop baseN gs acc T c
      OracleCircuit.lookup (evalB2Gates res.1 vals) res.2 =
        decide (if OracleCircuit.lookup v0 c then
          T ≤ bitsToNat (acc.map (OracleCircuit.lookup v0))
        else T < bitsToNat (acc.map (OracleCircuit.lookup v0)))
  | [], gs, T, c, _, _, _, hT => by
      dsimp only at hT ⊢
      have hT0 : T = 0 := by simp at hT; exact hT
      subst hT0
      cases hvc : OracleCircuit.lookup (evalB2Gates gs vals) c <;>
        simp [cmpGeLoop, bitsToNat, hvc]
  | a :: rest, gs, T, c, hwf, hacc, hc, hT => by
      dsimp only at hT ⊢
      let v0 := evalB2Gates gs vals
      have hv0_len : v0.length = baseN + gs.length := by simp [v0, evalB2Gates_length, hvals]
      have ha : a < baseN + gs.length := hacc a List.mem_cons_self
      let op := if T % 2 == 1 then B2Op.andOp else B2Op.orOp
      let g : B2Gate := ⟨op, a, c⟩
      let gs1 := gs ++ [g]
      have hwf1 : allGatesWF baseN gs1 = true :=
        allGatesWF_append baseN gs [g] hwf
          (by simp only [allGatesWF, Bool.and_true, decide_eq_true_eq, g]; exact ⟨ha, hc⟩)
      have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
      have hrest : ∀ w ∈ rest, w < baseN + gs1.length := fun w hw => by
        have := hacc w (List.mem_cons_of_mem a hw); rw [hlen1]; omega
      have hcw : baseN + gs.length < baseN + gs1.length := by rw [hlen1]; omega
      have hv1_eq : evalB2Gates gs1 vals =
          v0 ++ [op.eval (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c)] := by
        rw [evalB2Gates_append]
        change evalB2Gates [⟨op, a, c⟩] v0 = _
        simp only [evalB2Gates]
      have hmap_rest : rest.map (OracleCircuit.lookup (evalB2Gates gs1 vals)) =
          rest.map (OracleCircuit.lookup v0) :=
        List.map_congr_left fun w hw => by
          rw [hv1_eq, lookup_append_left_lt (hv0_len ▸ hacc w (List.mem_cons_of_mem a hw))]
      have hT2 : T / 2 < 2 ^ rest.length := by
        simp only [List.length_cons, Nat.pow_succ'] at hT
        omega
      have ih := cmpGeLoop_eval baseN vals hvals rest gs1 (T / 2) (baseN + gs.length) hwf1 hrest hcw hT2
      have hcw_val : OracleCircuit.lookup (evalB2Gates gs1 vals) (baseN + gs.length) =
          op.eval (OracleCircuit.lookup v0 a) (OracleCircuit.lookup v0 c) := by
        rw [hv1_eq, ← hv0_len, lookup_append_singleton_eq rfl]
      dsimp only [cmpGeLoop]
      rw [ih, hmap_rest, hcw_val]
      simp only [List.map_cons, bitsToNat, op]
      dsimp only [v0] at *
      have hdiv := Nat.div_add_mod T 2
      rcases Nat.mod_two_eq_zero_or_one T with hmod | hmod <;>
        cases hvc : OracleCircuit.lookup (evalB2Gates gs vals) c <;>
        cases hva : OracleCircuit.lookup (evalB2Gates gs vals) a <;>
        (simp [hmod, B2Op.andOp, B2Op.orOp, B2Op.eval];
          try (constructor <;> intro <;> omega))

private def appendMajorityGadget (baseN : Nat) (gs : List B2Gate) (wFalse wTrue : Nat)
    {M : Nat} (inWires : Fin M → Nat) : List B2Gate × Nat :=
  let w := Nat.clog 2 (M + 1)
  let initAcc := List.replicate w wFalse
  let inputList := (List.finRange M).map inWires
  let rAdd := addCarryLoop baseN gs inputList initAcc
  cmpGeLoop baseN rAdd.1 rAdd.2 (M / 2 + 1) wTrue

private theorem appendMajorityGadget_wf (baseN : Nat) (gs : List B2Gate)
    (wFalse wTrue : Nat) (hwf : allGatesWF baseN gs = true)
    (hwF : wFalse < baseN + gs.length) (hwT : wTrue < baseN + gs.length)
    {M : Nat} (inWires : Fin M → Nat) (hin : ∀ i : Fin M, inWires i < baseN + gs.length) :
    let res := appendMajorityGadget baseN gs wFalse wTrue inWires
    allGatesWF baseN res.1 = true ∧ res.2 < baseN + res.1.length ∧
    res.1.length = gs.length + (2 * M + 1) * Nat.clog 2 (M + 1) ∧
    ∃ suf, res.1 = gs ++ suf := by
  dsimp only [appendMajorityGadget]
  let w := Nat.clog 2 (M + 1)
  let initAcc := List.replicate w wFalse
  let inputList := (List.finRange M).map inWires
  have hinList : ∀ u ∈ inputList, u < baseN + gs.length := fun u hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact hin i
  have haccList : ∀ u ∈ initAcc, u < baseN + gs.length := fun u hu => by
    rw [List.mem_replicate.mp hu |>.2]; exact hwF
  obtain ⟨hwf1, hlen1, hmem1, hgs1, suf1, hsuf1⟩ :=
    addCarryLoop_wf baseN inputList initAcc gs hwf hinList haccList
  let rAdd := addCarryLoop baseN gs inputList initAcc
  have hwT1 : wTrue < baseN + rAdd.1.length := by dsimp only [rAdd]; rw [hgs1]; omega
  obtain ⟨hwf2, hres2, hgs2, suf2, hsuf2⟩ :=
    cmpGeLoop_wf baseN rAdd.2 rAdd.1 (M / 2 + 1) wTrue hwf1 hmem1 hwT1
  refine ⟨hwf2, hres2, ?_, ⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩⟩
  rw [hgs2, hlen1, hgs1]
  simp only [inputList, initAcc, List.length_map, List.length_finRange, List.length_replicate]
  ring

private theorem appendMajorityGadget_eval (baseN : Nat) (gs : List B2Gate)
    (wFalse wTrue : Nat) (hwf : allGatesWF baseN gs = true)
    (hwF : wFalse < baseN + gs.length) (hwT : wTrue < baseN + gs.length)
    {M : Nat} (hM : 1 ≤ M) (inWires : Fin M → Nat)
    (hin : ∀ i : Fin M, inWires i < baseN + gs.length)
    (vals : Word) (hvals : vals.length = baseN)
    (hvF : OracleCircuit.lookup (evalB2Gates gs vals) wFalse = false)
    (hvT : OracleCircuit.lookup (evalB2Gates gs vals) wTrue = true) :
    let res := appendMajorityGadget baseN gs wFalse wTrue inWires
    OracleCircuit.lookup (evalB2Gates res.1 vals) res.2 =
      majorityBool (fun i : Fin M => OracleCircuit.lookup (evalB2Gates gs vals) (inWires i)) := by
  dsimp only [appendMajorityGadget]
  let w := Nat.clog 2 (M + 1)
  let initAcc := List.replicate w wFalse
  let inputList := (List.finRange M).map inWires
  let v0 := evalB2Gates gs vals
  have hv0_len : v0.length = baseN + gs.length := by simp [v0, evalB2Gates_length, hvals]
  have hinList : ∀ u ∈ inputList, u < baseN + gs.length := fun u hu => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact hin i
  have haccList : ∀ u ∈ initAcc, u < baseN + gs.length := fun u hu => by
    rw [List.mem_replicate.mp hu |>.2]; exact hwF
  have hmap_init : initAcc.map (OracleCircuit.lookup v0) = List.replicate w false := by
    dsimp only [v0]
    simp only [initAcc, List.map_replicate, hvF]
  have hbits_init : bitsToNat (initAcc.map (OracleCircuit.lookup v0)) = 0 := by
    rw [hmap_init, bitsToNat_replicate_false]
  have hw_pow : M + 1 ≤ 2 ^ w := Nat.le_pow_clog (b := 2) (by decide) (M + 1)
  have hcnt_le : inputList.countP (fun u => OracleCircuit.lookup v0 u) ≤ M := by
    refine le_trans List.countP_le_length ?_
    simp [inputList]
  have hadd_lt : bitsToNat (initAcc.map (OracleCircuit.lookup v0)) +
      inputList.countP (fun u => OracleCircuit.lookup v0 u) < 2 ^ initAcc.length := by
    rw [hbits_init]; simp only [initAcc, List.length_replicate]; omega
  obtain ⟨hwf1, hlen1, hmem1, hgs1, suf1, hsuf1⟩ :=
    addCarryLoop_wf baseN inputList initAcc gs hwf hinList haccList
  let rAdd := addCarryLoop baseN gs inputList initAcc
  have hadd_ev := addCarryLoop_eval baseN vals hvals inputList initAcc gs hwf hinList haccList hadd_lt
  have hwT1 : wTrue < baseN + rAdd.1.length := by dsimp only [rAdd]; rw [hgs1]; omega
  have hwT_val : OracleCircuit.lookup (evalB2Gates rAdd.1 vals) wTrue = true := by
    dsimp only [rAdd]
    rw [hsuf1, evalB2Gates_append, evalB2Gates_prefix suf1 _ (hv0_len ▸ hwT)]
    exact hvT
  have hT_lt : M / 2 + 1 < 2 ^ rAdd.2.length := by
    rw [hlen1]; simp only [initAcc, List.length_replicate]; omega
  have hcmp_ev := cmpGeLoop_eval baseN vals hvals rAdd.2 rAdd.1 (M / 2 + 1) wTrue hwf1 hmem1 hwT1 hT_lt
  rw [hcmp_ev, hwT_val]
  dsimp only [rAdd] at ⊢
  dsimp only at hadd_ev
  simp only [↓reduceIte]
  rw [hadd_ev, hbits_init, Nat.zero_add]
  have hcnt_eq : inputList.countP (fun u => OracleCircuit.lookup v0 u) =
      (Finset.univ.filter fun i : Fin M => OracleCircuit.lookup v0 (inWires i) = true).card := by
    dsimp only [inputList]
    rw [List.countP_map, List.countP_eq_length_filter]
    simp only [Function.comp_def]
    have hnd : ((List.finRange M).filter (fun i => OracleCircuit.lookup v0 (inWires i))).Nodup :=
      (List.nodup_finRange M).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  rw [hcnt_eq]
  unfold majorityBool
  rw [Fintype.card_fin]
  have hiff : M / 2 + 1 ≤
      (Finset.univ.filter fun i : Fin M => OracleCircuit.lookup v0 (inWires i) = true).card ↔
      M < 2 * (Finset.univ.filter fun i : Fin M => OracleCircuit.lookup v0 (inWires i) = true).card := by
    omega
  simp [hiff, v0]

/-- Explicit `O(M log M)`-gate well-formed `B2Circuit` computing `majorityBool` over `M ≥ 1`
input wires. -/
def majCircuit (M : Nat) (_hM : 1 ≤ M) : B2Circuit :=
  let gs0 : List B2Gate := [⟨B2Op.constOp false, 0, 0⟩, ⟨B2Op.constOp true, 0, 0⟩]
  let res := appendMajorityGadget M gs0 M (M + 1) (fun i : Fin M => i.val)
  { varCount := M, gates := res.1, out := .wire res.2 false }

private theorem evalB2Gates_const01 (vs : Word) :
    evalB2Gates [⟨B2Op.constOp false, 0, 0⟩, ⟨B2Op.constOp true, 0, 0⟩] vs =
      vs ++ [false, true] := by
  rw [evalB2Gates, evalB2Gates, evalB2Gates]
  have hf1 : (B2Op.constOp false).eval (OracleCircuit.lookup vs 0)
      (OracleCircuit.lookup vs 0) = false := by
    cases OracleCircuit.lookup vs 0 <;> rfl
  have ht1 : (B2Op.constOp true).eval (OracleCircuit.lookup (vs ++ [false]) 0)
      (OracleCircuit.lookup (vs ++ [false]) 0) = true := by
    cases OracleCircuit.lookup (vs ++ [false]) 0 <;> rfl
  rw [hf1, ht1, List.append_assoc]
  rfl

/-- **Explicit `B2Circuit` Majority Correctness & Size Bound (`majCircuit_spec`):**
for every `M ≥ 1`, `majCircuit M hM` is well-formed on `M` inputs, uses exactly
`2 + (2 * M + 1) * Nat.clog 2 (M + 1)` gates, and computes `majorityBool f` identically. -/
theorem majCircuit_spec (M : Nat) (hM : 1 ≤ M) :
    (majCircuit M hM).WellFormed ∧ (majCircuit M hM).varCount = M ∧
    (majCircuit M hM).size = 2 + (2 * M + 1) * Nat.clog 2 (M + 1) ∧
    ∀ f : Fin M → Bool, evalB2Fin (majCircuit M hM) f = majorityBool f := by
  let gs0 : List B2Gate := [⟨B2Op.constOp false, 0, 0⟩, ⟨B2Op.constOp true, 0, 0⟩]
  have hMpos : 0 < M := hM
  have hwf0 : allGatesWF M gs0 = true := by
    simp only [gs0, allGatesWF, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hMpos, hMpos⟩, Nat.lt_succ_of_lt hMpos, Nat.lt_succ_of_lt hMpos⟩
  have hwF : M < M + gs0.length := by simp [gs0]
  have hwT : M + 1 < M + gs0.length := by simp [gs0]
  have hin : ∀ i : Fin M, i.val < M + gs0.length := fun i => by simp [gs0]; omega
  obtain ⟨hwf_r, hout_r, hlen_r, _⟩ :=
    appendMajorityGadget_wf M gs0 M (M + 1) hwf0 hwF hwT (fun i : Fin M => i.val) hin
  dsimp only [gs0] at hwf_r hout_r hlen_r
  refine ⟨⟨?_, ?_⟩, rfl, ?_, fun f => ?_⟩
  · dsimp only [majCircuit, B2Out.valid]
    exact decide_eq_true hout_r
  · intro ⟨i, hi⟩
    exact (allGatesWF_iff M _).mp hwf_r i hi
  · dsimp only [majCircuit, B2Circuit.size]
    rw [hlen_r]
    rfl
  · let vals := HardnessVsRandomnessNW.finVecToWord f
    have hvals : vals.length = M := HardnessVsRandomnessNW.finVecToWord_length f
    have hgs0_val : evalB2Gates gs0 vals = vals ++ [false, true] :=
      evalB2Gates_const01 vals
    have hvF : OracleCircuit.lookup (evalB2Gates gs0 vals) M = false := by
      rw [hgs0_val, ← hvals]
      simp [OracleCircuit.lookup]
    have hvT : OracleCircuit.lookup (evalB2Gates gs0 vals) (M + 1) = true := by
      rw [hgs0_val, ← hvals]
      simp [OracleCircuit.lookup]
    have hev := appendMajorityGadget_eval M gs0 M (M + 1) hwf0 hwF hwT hM
      (fun i : Fin M => i.val) hin vals hvals hvF hvT
    have heval_eq : evalB2Fin (majCircuit M hM) f =
        OracleCircuit.lookup (evalB2Gates (majCircuit M hM).gates vals)
          (appendMajorityGadget M gs0 M (M + 1) (fun i : Fin M => i.val)).2 := by
      dsimp only [evalB2Fin, B2Circuit.eval, majCircuit]
      rw [padInput_eq_self hvals]
      simp [B2Out.eval]
      dsimp only [gs0]
    rw [heval_eq]
    change OracleCircuit.lookup (evalB2Gates (appendMajorityGadget M gs0 M (M + 1) _).1 vals) _ = _
    rw [hev]
    congr 1
    funext i
    rw [hgs0_val, lookup_append_left_lt (by simp [vals, hvals]),
      HardnessVsRandomnessNW.lookup_finVecToWord]

/-- **Clocked Short-Seed Extractor (`B2Circuit` family):**
each output bit `j : Fin m` of `Ext : (Fin n → Bool) → (Fin sLen → Bool) → (Fin m → Bool)` is
computed by a well-formed `(n + sLen)`-input `B2Circuit` of size at most `extSize`. -/
structure ClockedShortSeedExtractor (n m sLen k : Nat) (ε : ℚ) (extSize : Nat) where
  -- Circuit computing each extracted bit `j : Fin m` on `(x, s)`.
  circuits : Fin m → B2Circuit
  -- Well-formedness of every output-bit circuit.
  wf : ∀ j : Fin m, (circuits j).WellFormed
  -- Input arity `n + sLen` of every output-bit circuit.
  varCount_eq : ∀ j : Fin m, (circuits j).varCount = n + sLen
  -- Per-bit gate-size budget.
  size_le : ∀ j : Fin m, (circuits j).size ≤ extSize
  -- Seeded `(k, ε)`-extractor guarantee.
  isExt : IsSeededExtractor
    (fun (x : Fin n → Bool) (s : Fin sLen → Bool) (j : Fin m) =>
      evalB2Fin (circuits j) (finAppend x s)) k ε

private def instExtBitsAux (n m sLen baseN wFalse wTrue : Nat)
    (extC : Fin m → B2Circuit) (s : Fin sLen → Bool) :
    (k : Nat) → k ≤ m → List B2Gate → List B2Gate × List Nat
  | 0, _, gs => (gs, [])
  | k + 1, hk, gs =>
      let res1 := instExtBitsAux n m sLen baseN wFalse wTrue extC s k (by omega) gs
      let inWires : Fin (n + sLen) → Nat := fun i =>
        if _h : i.val < n then i.val else if s ⟨i.val - n, by omega⟩ then wTrue else wFalse
      let res2 := instantiateSubcircuit baseN res1.1 wFalse inWires (extC ⟨k, hk⟩)
      (res2.1, res1.2 ++ [res2.2])

private theorem instExtBitsAux_wf {n m sLen baseN wFalse wTrue extSize : Nat}
    (hb : 0 < baseN) (hn : n ≤ baseN) (extC : Fin m → B2Circuit)
    (hCwf : ∀ j, (extC j).WellFormed) (hvc : ∀ j, (extC j).varCount = n + sLen)
    (hsz : ∀ j, (extC j).size ≤ extSize) (s : Fin sLen → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (gs : List B2Gate),
      allGatesWF baseN gs = true →
      wFalse < baseN + gs.length → wTrue < baseN + gs.length →
      let res := instExtBitsAux n m sLen baseN wFalse wTrue extC s k hk gs
      allGatesWF baseN res.1 = true ∧ res.2.length = k ∧
      (∀ w ∈ res.2, w < baseN + res.1.length) ∧
      res.1.length ≤ gs.length + k * (extSize + 1) ∧ ∃ suf, res.1 = gs ++ suf
  | 0, _, gs, hwf, _, _ =>
      ⟨hwf, rfl, (fun _ h => by cases h), by simp [instExtBitsAux], ⟨[], by simp [instExtBitsAux]⟩⟩
  | k + 1, hk, gs, hwf, hwF, hwT => by
      obtain ⟨hwf1, hlen1, hmem1, hsz1, suf1, hsuf1⟩ :=
        instExtBitsAux_wf hb hn extC hCwf hvc hsz s k (by omega) gs hwf hwF hwT
      let res1 := instExtBitsAux n m sLen baseN wFalse wTrue extC s k (by omega) gs
      have hwF1 : wFalse < baseN + res1.1.length := by
        dsimp only [res1]; rw [hsuf1, List.length_append]; omega
      have hwT1 : wTrue < baseN + res1.1.length := by
        dsimp only [res1]; rw [hsuf1, List.length_append]; omega
      let inWires : Fin (n + sLen) → Nat := fun i =>
        if _h : i.val < n then i.val else if s ⟨i.val - n, by omega⟩ then wTrue else wFalse
      have hin : ∀ i : Fin (n + sLen), inWires i < baseN + res1.1.length := fun i => by
        dsimp only [inWires]
        split_ifs <;> omega
      obtain ⟨hwf2, hres2, hsz2⟩ := instantiateSubcircuit_wf hb res1.1 hwf1 wFalse hwF1
        inWires hin (extC ⟨k, hk⟩) (hCwf ⟨k, hk⟩) (hvc ⟨k, hk⟩)
      obtain ⟨suf2, hsuf2⟩ := instantiateSubcircuit_append res1.1 wFalse inWires (extC ⟨k, hk⟩)
      let res2 := instantiateSubcircuit baseN res1.1 wFalse inWires (extC ⟨k, hk⟩)
      dsimp only [instExtBitsAux]
      refine ⟨hwf2, by simp [hlen1], fun w hw => ?_, ?_, ⟨suf1 ++ suf2,
        by rw [hsuf2, hsuf1, List.append_assoc]⟩⟩
      · rcases List.mem_append.mp hw with hm | hm
        · have := hmem1 w hm
          dsimp only [res1] at hsuf2
          rw [hsuf2, List.length_append]
          omega
        · rw [List.mem_singleton.mp hm]
          exact hres2
      · have hszC := hsz ⟨k, hk⟩
        dsimp only [res1] at hsz2
        calc res2.1.length
            ≤ res1.1.length + (extC ⟨k, hk⟩).size + 1 := hsz2
          _ ≤ (gs.length + k * (extSize + 1)) + extSize + 1 := by
              have hsz1' : res1.1.length ≤ gs.length + k * (extSize + 1) := hsz1
              omega
          _ = gs.length + (k + 1) * (extSize + 1) := by ring

private theorem instExtBitsAux_eval {n m sLen baseN wFalse wTrue extSize : Nat}
    (hb : 0 < baseN) (hn : n ≤ baseN) (extC : Fin m → B2Circuit)
    (hCwf : ∀ j, (extC j).WellFormed) (hvc : ∀ j, (extC j).varCount = n + sLen)
    (hsz : ∀ j, (extC j).size ≤ extSize) (s : Fin sLen → Bool)
    (vals : Word) (hvals : vals.length = baseN) (x : Fin n → Bool)
    (hx : ∀ i : Fin n, OracleCircuit.lookup vals i.val = x i) :
    ∀ (k : Nat) (hk : k ≤ m) (gs : List B2Gate)
      (hwf : allGatesWF baseN gs = true)
      (hwF : wFalse < baseN + gs.length)
      (hwT : wTrue < baseN + gs.length),
      (∀ vs : Word, vs.length = baseN → OracleCircuit.lookup (evalB2Gates gs vs) wFalse = false) →
      OracleCircuit.lookup (evalB2Gates gs vals) wTrue = true →
      let res := instExtBitsAux n m sLen baseN wFalse wTrue extC s k hk gs
      ∀ (j : Nat) (hj : j < k),
        OracleCircuit.lookup (evalB2Gates res.1 vals) (res.2[j]'(lt_of_lt_of_eq hj
          (instExtBitsAux_wf hb hn extC hCwf hvc hsz s k hk gs hwf hwF hwT).2.1.symm)) =
          evalB2Fin (extC ⟨j, by omega⟩) (finAppend x s)
  | 0, _, _, _, _, _, _, _ => fun _ hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, hk, gs, hwf, hwF, hwT, hvF_all, hvT => by
      obtain ⟨hwf1, hlen1, hmem1, hsz1, suf1, hsuf1⟩ :=
        instExtBitsAux_wf hb hn extC hCwf hvc hsz s k (by omega) gs hwf hwF hwT
      let res1 := instExtBitsAux n m sLen baseN wFalse wTrue extC s k (by omega) gs
      have hwF1 : wFalse < baseN + res1.1.length := by
        dsimp only [res1]; rw [hsuf1, List.length_append]; omega
      have hwT1 : wTrue < baseN + res1.1.length := by
        dsimp only [res1]; rw [hsuf1, List.length_append]; omega
      let inWires : Fin (n + sLen) → Nat := fun i =>
        if _h : i.val < n then i.val else if s ⟨i.val - n, by omega⟩ then wTrue else wFalse
      have hin : ∀ i : Fin (n + sLen), inWires i < baseN + res1.1.length := fun i => by
        dsimp only [inWires]
        split_ifs <;> omega
      have hvF1_all : ∀ vs : Word, vs.length = baseN →
          OracleCircuit.lookup (evalB2Gates res1.1 vs) wFalse = false := fun vs hvs => by
        dsimp only [res1]
        rw [hsuf1, evalB2Gates_append, evalB2Gates_prefix suf1 _ (by
          rw [evalB2Gates_length, hvs]; exact hwF)]
        exact hvF_all vs hvs
      obtain ⟨suf2, hsuf2⟩ := instantiateSubcircuit_append res1.1 wFalse inWires (extC ⟨k, hk⟩)
      let res2 := instantiateSubcircuit baseN res1.1 wFalse inWires (extC ⟨k, hk⟩)
      have hv1_len : (evalB2Gates res1.1 vals).length = baseN + res1.1.length := by
        simp [evalB2Gates_length, hvals]
      have hin_eq : (fun i : Fin (n + sLen) =>
          OracleCircuit.lookup (evalB2Gates res1.1 vals) (inWires i)) = finAppend x s := by
        funext i
        dsimp only [inWires, finAppend]
        by_cases hi : i.val < n
        · rw [dite_eq_left hi, dite_eq_left hi]
          dsimp only [res1]
          rw [hsuf1, evalB2Gates_append, evalB2Gates_prefix suf1 _ (by
            rw [evalB2Gates_length, hvals]; omega),
            evalB2Gates_prefix gs vals (by rw [hvals]; omega)]
          exact hx ⟨i.val, hi⟩
        · rw [dite_eq_right hi, dite_eq_right hi]
          cases hs : s ⟨i.val - n, by omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hvF1_all vals hvals
          · simp only [↓reduceIte]
            dsimp only [res1]
            rw [hsuf1, evalB2Gates_append, evalB2Gates_prefix suf1 _ (by
              rw [evalB2Gates_length, hvals]; exact hwT)]
            exact hvT
      dsimp only
      intro j hj
      dsimp only [instExtBitsAux]
      by_cases hjk : j < k
      · have ih := instExtBitsAux_eval hb hn extC hCwf hvc hsz s vals hvals x hx k (by omega) gs
          hwf hwF hwT hvF_all hvT j hjk
        have hlen1' : res1.2.length = k := hlen1
        have hmem_j : res1.2[j]'(by rw [hlen1']; exact hjk) < baseN + res1.1.length :=
          hmem1 _ (List.getElem_mem _)
        let l0 := res1.2 ++ [res2.2]
        have hget : l0[j]'(by simp [l0, hlen1']; omega) =
            res1.2[j]'(by rw [hlen1']; exact hjk) :=
          List.getElem_append_left (by rw [hlen1']; exact hjk)
        change OracleCircuit.lookup (evalB2Gates res2.1 vals) (l0[j]'(by simp [l0, hlen1']; omega)) = _
        rw [hget]
        rw [hsuf2, evalB2Gates_append, evalB2Gates_prefix suf2 _ (hv1_len ▸ hmem_j)]
        exact ih
      · have hjeq : j = k := by omega
        subst hjeq
        have hlen1' : res1.2.length = j := hlen1
        let l0 := res1.2 ++ [res2.2]
        have hget : l0[j]'(by simp [l0, hlen1']) = res2.2 := by
          dsimp only [l0]
          simp [List.getElem_append_right (by omega : res1.2.length ≤ j), hlen1']
        have hev2 := instantiateSubcircuit_eval hb res1.1 wFalse hwF1 hvF1_all inWires hin
          (extC ⟨j, hk⟩) (hCwf ⟨j, hk⟩) (hvc ⟨j, hk⟩) vals hvals
        dsimp only at hev2
        change OracleCircuit.lookup (evalB2Gates res2.1 vals) (l0[j]'(by simp [l0, hlen1'])) = _
        rw [hget]
        rw [hev2, hin_eq]

private theorem instExtBitsAux_len (n m sLen baseN wFalse wTrue : Nat)
    (extC : Fin m → B2Circuit) (s : Fin sLen → Bool) :
    ∀ (k : Nat) (hk : k ≤ m) (gs : List B2Gate),
      (instExtBitsAux n m sLen baseN wFalse wTrue extC s k hk gs).2.length = k
  | 0, _, _ => rfl
  | k + 1, hk, gs => by
      simp [instExtBitsAux, instExtBitsAux_len n m sLen baseN wFalse wTrue extC s k (by omega) gs]

private noncomputable def instSeedLoop {n m sLen : Nat} (baseN wFalse wTrue : Nat)
    (C_adv : B2Circuit) (extC : Fin m → B2Circuit) (eSeed : Fin (2 ^ sLen) ≃ (Fin sLen → Bool)) :
    Nat → List B2Gate → List B2Gate × List Nat
  | 0, gs => (gs, [])
  | k + 1, gs =>
      if h : k < 2 ^ sLen then
        let res0 := instSeedLoop (n := n) (m := m) baseN wFalse wTrue C_adv extC eSeed k gs
        let s := eSeed ⟨k, h⟩
        let resExt := instExtBitsAux n m sLen baseN wFalse wTrue extC s m le_rfl res0.1
        let inAdv : Fin (n + m) → Nat := fun i =>
          if hi : i.val < n then i.val
          else resExt.2[i.val - n]'(by
            rw [show resExt.2.length = m from instExtBitsAux_len ..]
            omega)
        let resAdv := instantiateSubcircuit baseN resExt.1 wFalse inAdv C_adv
        (resAdv.1, res0.2 ++ [resAdv.2])
      else (gs, [])

private theorem instSeedLoop_wf {n m sLen baseN wFalse wTrue advSize extSize : Nat}
    (hb : 0 < baseN) (hn : n ≤ baseN)
    (C_adv : B2Circuit) (hAdvWF : C_adv.WellFormed) (hAdvVC : C_adv.varCount = n + m)
    (hAdvSz : C_adv.size ≤ advSize)
    (extC : Fin m → B2Circuit) (hCwf : ∀ j, (extC j).WellFormed)
    (hvc : ∀ j, (extC j).varCount = n + sLen) (hsz : ∀ j, (extC j).size ≤ extSize)
    (eSeed : Fin (2 ^ sLen) ≃ (Fin sLen → Bool)) :
    ∀ (k : Nat) (_hk : k ≤ 2 ^ sLen) (gs : List B2Gate),
      allGatesWF baseN gs = true → wFalse < baseN + gs.length → wTrue < baseN + gs.length →
      let res := instSeedLoop (n := n) (m := m) baseN wFalse wTrue C_adv extC eSeed k gs
      allGatesWF baseN res.1 = true ∧ res.2.length = k ∧
      (∀ w ∈ res.2, w < baseN + res.1.length) ∧
      res.1.length ≤ gs.length + k * (m * (extSize + 1) + (advSize + 1)) ∧
      ∃ suf, res.1 = gs ++ suf
  | 0, _, gs, hwf, _, _ =>
      ⟨hwf, rfl, (fun _ h => by cases h), by simp [instSeedLoop], ⟨[], by simp [instSeedLoop]⟩⟩
  | k + 1, hk, gs, hwf, hwF, hwT => by
      have hk_lt : k < 2 ^ sLen := hk
      obtain ⟨hwf0, hlen0, hmem0, hsz0, suf0, hsuf0⟩ :=
        instSeedLoop_wf hb hn C_adv hAdvWF hAdvVC hAdvSz extC hCwf hvc hsz eSeed k
          (Nat.le_of_lt hk) gs hwf hwF hwT
      let res0 := instSeedLoop (n := n) (m := m) baseN wFalse wTrue C_adv extC eSeed k gs
      have hwF0 : wFalse < baseN + res0.1.length := by
        dsimp only [res0]; rw [hsuf0, List.length_append]; omega
      have hwT0 : wTrue < baseN + res0.1.length := by
        dsimp only [res0]; rw [hsuf0, List.length_append]; omega
      let s := eSeed ⟨k, hk_lt⟩
      obtain ⟨hwfE, hlenE, hmemE, hszE, sufE, hsufE⟩ :=
        instExtBitsAux_wf hb hn extC hCwf hvc hsz s m le_rfl res0.1 hwf0 hwF0 hwT0
      let resExt := instExtBitsAux n m sLen baseN wFalse wTrue extC s m le_rfl res0.1
      have hwFE : wFalse < baseN + resExt.1.length := by
        dsimp only [resExt]; rw [hsufE, List.length_append]; omega
      let inAdv : Fin (n + m) → Nat := fun i =>
        if hi : i.val < n then i.val else resExt.2[i.val - n]'(by rw [hlenE]; omega)
      have hinAdv : ∀ i : Fin (n + m), inAdv i < baseN + resExt.1.length := fun i => by
        dsimp only [inAdv]
        by_cases hi : i.val < n
        · rw [dite_eq_left hi]; exact lt_of_lt_of_le (lt_of_lt_of_le hi hn) (Nat.le_add_right _ _)
        · rw [dite_eq_right hi]
          have hmem := List.getElem_mem (l := resExt.2) (n := i.val - n) (by rw [hlenE]; omega)
          exact hmemE _ hmem
      obtain ⟨hwfA, hresA, hszA⟩ :=
        instantiateSubcircuit_wf hb resExt.1 hwfE wFalse hwFE inAdv hinAdv C_adv hAdvWF hAdvVC
      obtain ⟨sufA, hsufA⟩ := instantiateSubcircuit_append resExt.1 wFalse inAdv C_adv
      let resAdv := instantiateSubcircuit baseN resExt.1 wFalse inAdv C_adv
      dsimp only [instSeedLoop]
      rw [dite_eq_left hk_lt]
      refine ⟨hwfA, by simp [hlen0], fun w hw => ?_, ?_, ⟨suf0 ++ sufE ++ sufA,
        by
          dsimp only [resAdv, resExt, res0] at hsufA hsufE hsuf0 ⊢
          rw [hsufA, hsufE, hsuf0]
          simp only [List.append_assoc]⟩⟩
      · rcases List.mem_append.mp hw with hm | hm
        · have := hmem0 w hm
          dsimp only [resAdv]
          rw [hsufA]
          dsimp only [resExt]
          rw [hsufE]
          dsimp only [res0]
          rw [List.length_append, List.length_append]
          omega
        · rw [List.mem_singleton.mp hm]
          dsimp only [resAdv]
          exact hresA
      · have hszE' : resExt.1.length ≤ res0.1.length + m * (extSize + 1) := hszE
        have hsz0' : res0.1.length ≤ gs.length + k * (m * (extSize + 1) + (advSize + 1)) := hsz0
        calc resAdv.1.length ≤ resExt.1.length + C_adv.size + 1 := hszA
          _ ≤ (res0.1.length + m * (extSize + 1)) + advSize + 1 := by omega
          _ ≤ (gs.length + k * (m * (extSize + 1) + (advSize + 1))) + m * (extSize + 1) + advSize + 1 := by
              omega
          _ = gs.length + (k + 1) * (m * (extSize + 1) + (advSize + 1)) := by ring

private theorem instSeedLoop_eval {n m sLen baseN wFalse wTrue advSize extSize : Nat}
    (hb : 0 < baseN) (hn : n ≤ baseN)
    (C_adv : B2Circuit) (hAdvWF : C_adv.WellFormed) (hAdvVC : C_adv.varCount = n + m)
    (hAdvSz : C_adv.size ≤ advSize)
    (extC : Fin m → B2Circuit) (hCwf : ∀ j, (extC j).WellFormed)
    (hvc : ∀ j, (extC j).varCount = n + sLen) (hsz : ∀ j, (extC j).size ≤ extSize)
    (eSeed : Fin (2 ^ sLen) ≃ (Fin sLen → Bool))
    (vals : Word) (hvals : vals.length = baseN) (x : Fin n → Bool)
    (hx : ∀ i : Fin n, OracleCircuit.lookup vals i.val = x i) :
    ∀ (k : Nat) (hk : k ≤ 2 ^ sLen) (gs : List B2Gate)
      (hwf : allGatesWF baseN gs = true)
      (hwF : wFalse < baseN + gs.length)
      (hwT : wTrue < baseN + gs.length),
      (∀ vs : Word, vs.length = baseN → OracleCircuit.lookup (evalB2Gates gs vs) wFalse = false) →
      OracleCircuit.lookup (evalB2Gates gs vals) wTrue = true →
      let res := instSeedLoop (n := n) (m := m) baseN wFalse wTrue C_adv extC eSeed k gs
      ∀ (idx : Nat) (hidx : idx < k),
        OracleCircuit.lookup (evalB2Gates res.1 vals) (res.2[idx]'(lt_of_lt_of_eq hidx
          (instSeedLoop_wf hb hn C_adv hAdvWF hAdvVC hAdvSz extC hCwf hvc hsz eSeed k hk
            gs hwf hwF hwT).2.1.symm)) =
          evalB2Fin C_adv (finAppend x fun j : Fin m =>
            evalB2Fin (extC j) (finAppend x (eSeed ⟨idx, by omega⟩)))
  | 0, _, _, _, _, _, _, _ => fun _ hidx => absurd hidx (Nat.not_lt_zero _)
  | k + 1, hk, gs, hwf, hwF, hwT, hvF_all, hvT => by
      have hk_lt : k < 2 ^ sLen := hk
      obtain ⟨hwf0, hlen0, hmem0, hsz0, suf0, hsuf0⟩ :=
        instSeedLoop_wf hb hn C_adv hAdvWF hAdvVC hAdvSz extC hCwf hvc hsz eSeed k
          (Nat.le_of_lt hk) gs hwf hwF hwT
      let res0 := instSeedLoop (n := n) (m := m) baseN wFalse wTrue C_adv extC eSeed k gs
      have hwF0 : wFalse < baseN + res0.1.length := by
        dsimp only [res0]; rw [hsuf0, List.length_append]; omega
      have hwT0 : wTrue < baseN + res0.1.length := by
        dsimp only [res0]; rw [hsuf0, List.length_append]; omega
      have hvF0_all : ∀ vs : Word, vs.length = baseN →
          OracleCircuit.lookup (evalB2Gates res0.1 vs) wFalse = false := fun vs hvs => by
        dsimp only [res0]
        rw [hsuf0, evalB2Gates_append, evalB2Gates_prefix suf0 _ (by
          rw [evalB2Gates_length, hvs]; exact hwF)]
        exact hvF_all vs hvs
      have hvT0 : OracleCircuit.lookup (evalB2Gates res0.1 vals) wTrue = true := by
        dsimp only [res0]
        rw [hsuf0, evalB2Gates_append, evalB2Gates_prefix suf0 _ (by
          rw [evalB2Gates_length, hvals]; exact hwT)]
        exact hvT
      let s := eSeed ⟨k, hk_lt⟩
      obtain ⟨hwfE, hlenE, hmemE, hszE, sufE, hsufE⟩ :=
        instExtBitsAux_wf hb hn extC hCwf hvc hsz s m le_rfl res0.1 hwf0 hwF0 hwT0
      let resExt := instExtBitsAux n m sLen baseN wFalse wTrue extC s m le_rfl res0.1
      have hwFE : wFalse < baseN + resExt.1.length := by
        dsimp only [resExt]; rw [hsufE, List.length_append]; omega
      have hvFE_all : ∀ vs : Word, vs.length = baseN →
          OracleCircuit.lookup (evalB2Gates resExt.1 vs) wFalse = false := fun vs hvs => by
        dsimp only [resExt]
        rw [hsufE, evalB2Gates_append, evalB2Gates_prefix sufE _ (by
          rw [evalB2Gates_length, hvs]; exact hwF0)]
        exact hvF0_all vs hvs
      let inAdv : Fin (n + m) → Nat := fun i =>
        if hi : i.val < n then i.val else resExt.2[i.val - n]'(by rw [hlenE]; omega)
      have hinAdv : ∀ i : Fin (n + m), inAdv i < baseN + resExt.1.length := fun i => by
        dsimp only [inAdv]
        by_cases hi : i.val < n
        · rw [dite_eq_left hi]; exact lt_of_lt_of_le (lt_of_lt_of_le hi hn) (Nat.le_add_right _ _)
        · rw [dite_eq_right hi]
          exact hmemE _ (List.getElem_mem (l := resExt.2) (n := i.val - n) (by rw [hlenE]; omega))
      obtain ⟨sufA, hsufA⟩ := instantiateSubcircuit_append resExt.1 wFalse inAdv C_adv
      let resAdv := instantiateSubcircuit baseN resExt.1 wFalse inAdv C_adv
      have hresExt_ev := instExtBitsAux_eval hb hn extC hCwf hvc hsz s vals hvals x hx m le_rfl
        res0.1 hwf0 hwF0 hwT0 hvF0_all hvT0
      have hin_eq : (fun i : Fin (n + m) =>
          OracleCircuit.lookup (evalB2Gates resExt.1 vals) (inAdv i)) =
          finAppend x fun j : Fin m => evalB2Fin (extC j) (finAppend x s) := by
        funext i
        dsimp only [inAdv, finAppend]
        by_cases hi : i.val < n
        · rw [dite_eq_left hi, dite_eq_left hi]
          dsimp only [resExt]
          rw [hsufE, evalB2Gates_append, evalB2Gates_prefix sufE _ (by
            rw [evalB2Gates_length, hvals]; exact lt_of_lt_of_le (lt_of_lt_of_le hi hn) (Nat.le_add_right _ _))]
          dsimp only [res0]
          rw [hsuf0, evalB2Gates_append, evalB2Gates_prefix suf0 _ (by
            rw [evalB2Gates_length, hvals]; omega),
            evalB2Gates_prefix gs vals (by rw [hvals]; omega)]
          exact hx ⟨i.val, hi⟩
        · rw [dite_eq_right hi, dite_eq_right hi]
          exact hresExt_ev (i.val - n) (by omega)
      dsimp only
      intro idx hidx
      dsimp only [instSeedLoop]
      simp only [dite_eq_left hk_lt]
      have hlen0' : res0.2.length = k := hlen0
      by_cases hjk : idx < k
      · have ih := instSeedLoop_eval hb hn C_adv hAdvWF hAdvVC hAdvSz extC hCwf hvc hsz eSeed
          vals hvals x hx k (Nat.le_of_lt hk) gs hwf hwF hwT hvF_all hvT idx hjk
        have hmem_idx : res0.2[idx]'(by rw [hlen0']; exact hjk) < baseN + res0.1.length :=
          hmem0 _ (List.getElem_mem _)
        let l0 := res0.2 ++ [resAdv.2]
        have hget : l0[idx]'(by simp [l0, hlen0']; omega) =
            res0.2[idx]'(by rw [hlen0']; exact hjk) :=
          List.getElem_append_left (by rw [hlen0']; exact hjk)
        rw [hget]
        change OracleCircuit.lookup (evalB2Gates resAdv.1 vals)
          (res0.2[idx]'(by rw [hlen0']; exact hjk)) = _
        have hre_len : (evalB2Gates resExt.1 vals).length = baseN + resExt.1.length := by
          simp [evalB2Gates_length, hvals]
        have hr0_len : (evalB2Gates res0.1 vals).length = baseN + res0.1.length := by
          simp [evalB2Gates_length, hvals]
        rw [hsufA, evalB2Gates_append, evalB2Gates_prefix sufA _ (by
          rw [hre_len, hsufE, List.length_append]; omega)]
        dsimp only [resExt]
        rw [hsufE, evalB2Gates_append, evalB2Gates_prefix sufE _ (hr0_len ▸ hmem_idx)]
        exact ih
      · have hjeq : idx = k := by omega
        subst hjeq
        let l0 := res0.2 ++ [resAdv.2]
        have hget : l0[idx]'(by simp [l0, hlen0']) = resAdv.2 := by
          dsimp only [l0]
          simp [List.getElem_append_right (by omega : res0.2.length ≤ idx), hlen0']
        have hevA := instantiateSubcircuit_eval hb resExt.1 wFalse hwFE hvFE_all inAdv hinAdv
          C_adv hAdvWF hAdvVC vals hvals
        dsimp only at hevA
        rw [hget]
        change OracleCircuit.lookup (evalB2Gates resAdv.1 vals) resAdv.2 = _
        rw [hevA, hin_eq]

private theorem majorityBool_equiv_congr {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → Bool) : majorityBool (fun a => f (e a)) = majorityBool f := by
  unfold majorityBool
  rw [Fintype.card_congr e]
  congr 1
  congr 1
  congr 1
  refine Finset.card_bij (fun a _ => e a)
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ heq => e.injective heq)
    (fun b hb => ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)

/-- **Clocked Slice Advice-to-`HeurP` via Short-Seed Extractor (`GW '02`):**
given any clocked `(n + m)`-input typically-good advice circuit `C_adv` (`badAdviceFrac ≤ δ`, size
`≤ advSize`) and any clocked `B2Circuit` `(k, ε)`-extractor `E : ClockedShortSeedExtractor n m sLen
k ε extSize` with `δ + ε < 1 / 2` and `k + s ≤ n`, instantiating `E` across all `2 ^ sLen` seeds
inside an `O(2 ^ sLen · log(2 ^ sLen))`-gate binary-adder majority produces a single explicit
well-formed `n`-input `B2Circuit` placing `L` in both `ClockedInHeurPOnSlice` and
`ClockedHasRarelyWrongDetSimOnSlice`. -/
theorem clocked_gw02_adv_to_heur_p_from_short_seed_extractor {n m sLen k s advSize extSize : Nat}
    {δ ε : ℚ} (L : (Fin n → Bool) → Bool)
    (hAdv : ClockedHasTypicalGoodAdviceOnSlice L m δ advSize)
    (E : ClockedShortSeedExtractor n m sLen k ε extSize)
    (hthresh : δ + ε < 1 / 2) (hks : k + s ≤ n) :
    let sizeBound :=
      2 + 2 ^ sLen * (m * (extSize + 1) + (advSize + 1)) + (2 * 2 ^ sLen + 1) * (sLen + 1)
    ClockedInHeurPOnSlice L k s sizeBound ∧
    ClockedHasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s) sizeBound := by
  intro sizeBound
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hk0; subst hs0
    let C0 : B2Circuit := ⟨0, [], .const (L Fin.elim0)⟩
    have hwf0 : C0.WellFormed := ⟨by simp [C0, B2Out.valid], fun ⟨_, hi⟩ => by simp [C0] at hi⟩
    have hev0 : ∀ v : Fin 0 → Bool, evalB2Fin C0 v = L v := fun v => by
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv
      simp [evalB2Fin, B2Circuit.eval, C0, B2Out.eval]
    have herr0 : ErrorFracOnUniform (evalB2Fin C0) L 0 = 0 :=
      (errorFracOnUniform_eq_zero_iff (evalB2Fin C0) L).mpr hev0
    refine ⟨⟨C0, hwf0, rfl, Nat.zero_le _, by simp [herr0], fun t X _ => ?_⟩,
      ⟨C0, hwf0, rfl, Nat.zero_le _, by simp [herr0]⟩⟩
    have hp0 : probEvent X (fun x => evalB2Fin C0 x != L x) = 0 := by
      unfold probEvent
      apply Finset.sum_eq_zero
      intro x _
      simp [hev0 x]
    rw [hp0]
    positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨C_adv, hAdvWF, hAdvVC, hAdvSz, hBad⟩ := hAdv
    let eSeed : Fin (2 ^ sLen) ≃ (Fin sLen → Bool) :=
      Fintype.equivOfCardEq (by simp)
    let gs0 : List B2Gate := [⟨B2Op.constOp false, 0, 0⟩, ⟨B2Op.constOp true, 0, 0⟩]
    have hwf0 : allGatesWF n gs0 = true := by
      simp only [gs0, allGatesWF, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hn_pos, hn_pos⟩, Nat.lt_succ_of_lt hn_pos, Nat.lt_succ_of_lt hn_pos⟩
    have hwF0 : n < n + gs0.length := by simp [gs0]
    have hwT0 : n + 1 < n + gs0.length := by simp [gs0]
    let resSeeds := instSeedLoop (n := n) (m := m) n n (n + 1) C_adv E.circuits eSeed (2 ^ sLen) gs0
    obtain ⟨hwfS, hlenS, hmemS, hszS, sufS, hsufS⟩ :=
      instSeedLoop_wf hn_pos le_rfl C_adv hAdvWF hAdvVC hAdvSz E.circuits E.wf E.varCount_eq
        E.size_le eSeed (2 ^ sLen) le_rfl gs0 hwf0 hwF0 hwT0
    have hwFS : n < n + resSeeds.1.length := by
      dsimp only [resSeeds]; rw [hsufS, List.length_append]; omega
    have hwTS : n + 1 < n + resSeeds.1.length := by
      dsimp only [resSeeds]; rw [hsufS, List.length_append]; omega
    let seedWires : Fin (2 ^ sLen) → Nat := fun idx => resSeeds.2[idx.val]'(by rw [hlenS]; exact idx.isLt)
    have hseedWires : ∀ idx : Fin (2 ^ sLen), seedWires idx < n + resSeeds.1.length := fun idx =>
      hmemS _ (List.getElem_mem _)
    let resMaj := appendMajorityGadget n resSeeds.1 n (n + 1) seedWires
    obtain ⟨hwfM, houtM, hszM, sufM, hsufM⟩ :=
      appendMajorityGadget_wf n resSeeds.1 n (n + 1) hwfS hwFS hwTS seedWires hseedWires
    let C_det : B2Circuit := ⟨n, resMaj.1, .wire resMaj.2 false⟩
    have hdet_wf : C_det.WellFormed := ⟨by simpa [C_det, B2Out.valid] using houtM, fun ⟨i, hi⟩ =>
      (allGatesWF_iff n resMaj.1).mp hwfM i hi⟩
    have hclog : Nat.clog 2 (2 ^ sLen + 1) ≤ sLen + 1 :=
      (Nat.clog_le_iff_le_pow (b := 2) (by decide)).mpr (by
        have hpos : 1 ≤ 2 ^ sLen := Nat.one_le_two_pow
        rw [Nat.pow_succ']
        omega)
    have hdet_sz : C_det.size ≤ sizeBound := by
      dsimp only [C_det, B2Circuit.size, sizeBound]
      have hmul : (2 * 2 ^ sLen + 1) * Nat.clog 2 (2 ^ sLen + 1) ≤ (2 * 2 ^ sLen + 1) * (sLen + 1) :=
        Nat.mul_le_mul_left _ hclog
      have hszS' : resSeeds.1.length ≤ 2 + 2 ^ sLen * (m * (extSize + 1) + (advSize + 1)) := hszS
      calc resMaj.1.length
          = resSeeds.1.length + (2 * 2 ^ sLen + 1) * Nat.clog 2 (2 ^ sLen + 1) := hszM
        _ ≤ (2 + 2 ^ sLen * (m * (extSize + 1) + (advSize + 1))) +
              (2 * 2 ^ sLen + 1) * (sLen + 1) := Nat.add_le_add hszS' hmul
    let Ext : (Fin n → Bool) → (Fin sLen → Bool) → (Fin m → Bool) :=
      fun x s j => evalB2Fin (E.circuits j) (finAppend x s)
    let A : AdviceAlg n m := fun x a => evalB2Fin C_adv (finAppend x a)
    have hdet_eval : ∀ x : Fin n → Bool, evalB2Fin C_det x = gw02DetAlg A Ext x := by
      intro x
      let vals := HardnessVsRandomnessNW.finVecToWord x
      have hvals : vals.length = n := HardnessVsRandomnessNW.finVecToWord_length x
      have hx_val : ∀ i : Fin n, OracleCircuit.lookup vals i.val = x i :=
        HardnessVsRandomnessNW.lookup_finVecToWord x
      have hgs0_val : evalB2Gates gs0 vals = vals ++ [false, true] := evalB2Gates_const01 vals
      have hvF0_all : ∀ vs : Word, vs.length = n →
          OracleCircuit.lookup (evalB2Gates gs0 vs) n = false := fun vs hvs => by
        have hgs0_vs : evalB2Gates gs0 vs = vs ++ [false, true] := evalB2Gates_const01 vs
        rw [hgs0_vs, ← hvs]
        simp [OracleCircuit.lookup]
      have hvT0 : OracleCircuit.lookup (evalB2Gates gs0 vals) (n + 1) = true := by
        rw [hgs0_val, ← hvals]
        simp [OracleCircuit.lookup]
      have hgs0_len : (evalB2Gates gs0 vals).length = n + gs0.length := by
        simp [evalB2Gates_length, hvals]
      have hvFS : OracleCircuit.lookup (evalB2Gates resSeeds.1 vals) n = false := by
        dsimp only [resSeeds]
        rw [hsufS, evalB2Gates_append, evalB2Gates_prefix sufS _ (hgs0_len ▸ hwF0)]
        exact hvF0_all vals hvals
      have hvTS : OracleCircuit.lookup (evalB2Gates resSeeds.1 vals) (n + 1) = true := by
        dsimp only [resSeeds]
        rw [hsufS, evalB2Gates_append, evalB2Gates_prefix sufS _ (hgs0_len ▸ hwT0)]
        exact hvT0
      have hMaj := appendMajorityGadget_eval n resSeeds.1 n (n + 1) hwfS hwFS hwTS
        Nat.one_le_two_pow seedWires hseedWires vals hvals hvFS hvTS
      have hSeedEv := instSeedLoop_eval hn_pos le_rfl C_adv hAdvWF hAdvVC hAdvSz E.circuits E.wf
        E.varCount_eq E.size_le eSeed vals hvals x hx_val (2 ^ sLen) le_rfl gs0 hwf0 hwF0 hwT0
        hvF0_all hvT0
      have hevC : evalB2Fin C_det x =
          OracleCircuit.lookup (evalB2Gates resMaj.1 vals) resMaj.2 := by
        dsimp only [evalB2Fin, B2Circuit.eval, C_det]
        rw [padInput_eq_self hvals]
        simp [B2Out.eval]
      rw [hevC]
      change OracleCircuit.lookup (evalB2Gates resMaj.1 vals) resMaj.2 = gw02DetAlg A Ext x
      rw [hMaj]
      have hfn : (fun idx : Fin (2 ^ sLen) =>
          OracleCircuit.lookup (evalB2Gates resSeeds.1 vals) (seedWires idx)) =
          (fun idx : Fin (2 ^ sLen) => A x (Ext x (eSeed idx))) := by
        funext idx
        exact hSeedEv idx.val idx.isLt
      rw [hfn]
      exact majorityBool_equiv_congr eSeed (fun seed => A x (Ext x seed))
    have hfun_eq : evalB2Fin C_det = gw02DetAlg A Ext := funext hdet_eval
    have hExt : IsSeededExtractor Ext k ε := E.isExt
    have hErr0 : ErrorFracOnUniform (gw02DetAlg A Ext) L n < (2 : ℚ) ^ k / (2 : ℚ) ^ n :=
      gw02_short_advice_to_rarely_wrong_derand (k := k) (σ := Fin sLen → Bool)
        A L Ext (by convert hBad) (by convert hExt) hthresh
    have hpow : (2 : ℚ) ^ k / (2 : ℚ) ^ n ≤ (1 : ℚ) / (2 : ℚ) ^ s := by
      have h2ks : (2 : ℚ) ^ (k + s) ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hks
      have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
      have h2s_pos : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
      rw [div_le_div_iff₀ h2n_pos h2s_pos, one_mul, ← pow_add]
      exact h2ks
    have hErr : ErrorFracOnUniform (evalB2Fin C_det) L n < (1 : ℚ) / (2 : ℚ) ^ s := by
      rw [hfun_eq]
      exact lt_of_lt_of_le hErr0 hpow
    refine ⟨⟨C_det, hdet_wf, rfl, hdet_sz, hErr, fun t X hX => ?_⟩,
      ⟨C_det, hdet_wf, rfl, hdet_sz, le_of_lt hErr⟩⟩
    rw [hfun_eq]
    exact gw02_samplable_distribution_rarely_wrong (k := k) (σ := Fin sLen → Bool)
      A L Ext (by convert hBad) (by convert hExt) hthresh X hX

/-- **Clocked Slice `BPP`-to-`HeurP` via Short-Seed Extractor (`GW '02`):**
given any clocked `(n + r)`-input `B2Circuit` `BPP` algorithm with per-input error `≤ η` and a
clocked `B2Circuit` `(k, ε)`-extractor `E : ClockedShortSeedExtractor n r sLen k ε extSize` with
`2^n · η + ε < 1 / 2` and `k + s ≤ n`, Adleman's union bound turns `C_bpp` into typically-good
`r`-bit advice with bad-advice fraction `≤ 2^n · η`, and `E` derandomizes it into a single
`n`-input `B2Circuit` witnessing `ClockedInHeurPOnSlice` and `ClockedHasRarelyWrongDetSimOnSlice`. -/
theorem clocked_gw02_bpp_to_heur_p_from_short_seed_extractor {n r sLen k s bppSize extSize : Nat}
    {η ε : ℚ} (L : (Fin n → Bool) → Bool)
    (hBPP : ClockedInBPPOnSlice L r η bppSize)
    (E : ClockedShortSeedExtractor n r sLen k ε extSize)
    (hsmall : (2 : ℚ) ^ n * η + ε < 1 / 2) (hks : k + s ≤ n) :
    let sizeBound :=
      2 + 2 ^ sLen * (r * (extSize + 1) + (bppSize + 1)) + (2 * 2 ^ sLen + 1) * (sLen + 1)
    ClockedInHeurPOnSlice L k s sizeBound ∧
    ClockedHasRarelyWrongDetSimOnSlice L ((1 : ℚ) / (2 : ℚ) ^ s) sizeBound := by
  obtain ⟨C_bpp, hwf, hvc, hsz, hErr⟩ := hBPP
  let R : RandAlg n r := { eval := fun x ω => evalB2Fin C_bpp (finAppend x ω) }
  have hBad : badAdviceFrac (m := r)
      (fun (x : Fin n → Bool) (a : Fin r → Bool) => evalB2Fin C_bpp (finAppend x a)) L ≤
      (2 : ℚ) ^ n * η :=
    adleman_bad_tape_frac_le R L hErr
  have hAdv : ClockedHasTypicalGoodAdviceOnSlice L r ((2 : ℚ) ^ n * η) bppSize :=
    ⟨C_bpp, hwf, hvc, hsz, hBad⟩
  exact clocked_gw02_adv_to_heur_p_from_short_seed_extractor L hAdv E hsmall hks

private theorem xorAll_eq_foldl_xor : ∀ {k : Nat} (f : Fin k → Bool),
    xorAll f = (List.finRange k).foldl (fun b j => xor b (f j)) false
  | 0, _ => rfl
  | k + 1, f => by
      dsimp only [xorAll]
      rw [List.finRange_succ, List.foldl_cons, Bool.false_xor, List.foldl_map]
      rw [foldl_xor_init, ← xorAll_eq_foldl_xor (fun j : Fin k => f j.succ)]

private def xorFoldWires (baseN : Nat) :
    List B2Gate → Nat → List Nat → List B2Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
      let wNext := baseN + gs.length
      xorFoldWires baseN (gs ++ [⟨B2Op.xorOp, acc, w⟩]) wNext ws

private theorem list_foldl_xor_congr {α : Type} (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = g x) (init : Bool) :
    xs.foldl (fun b x => xor b (f x)) init = xs.foldl (fun b x => xor b (g x)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, h x List.mem_cons_self]
      exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) _

private theorem xorFoldWires_spec (baseN : Nat) :
    ∀ (ws : List Nat) (gs : List B2Gate) (acc : Nat),
      allGatesWF baseN gs = true → (∀ w ∈ ws, w < baseN + gs.length) →
      acc < baseN + gs.length →
      let res := xorFoldWires baseN gs acc ws
      allGatesWF baseN res.1 = true ∧ res.2 < baseN + res.1.length ∧
      res.1.length = gs.length + ws.length ∧
      (∀ vals : Word, vals.length = baseN →
        let v0 := evalB2Gates gs vals
        OracleCircuit.lookup (evalB2Gates res.1 vals) res.2 =
          ws.foldl (fun b w => xor b (OracleCircuit.lookup v0 w)) (OracleCircuit.lookup v0 acc))
  | [], gs, acc, hwf, _, hacc => ⟨hwf, hacc, rfl, fun _ _ => by simp [xorFoldWires]⟩
  | w :: ws, gs, acc, hwf, hws, hacc => by
      have hw : w < baseN + gs.length := hws w List.mem_cons_self
      let g : B2Gate := ⟨B2Op.xorOp, acc, w⟩
      let gs1 := gs ++ [g]
      have hwf1 : allGatesWF baseN gs1 = true :=
        allGatesWF_append baseN gs [g] hwf
          (by simp only [allGatesWF, Bool.and_true, decide_eq_true_eq, g]; exact ⟨hacc, hw⟩)
      have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
      have hws1 : ∀ u ∈ ws, u < baseN + gs1.length := fun u hu => by
        have := hws u (List.mem_cons_of_mem w hu); rw [hlen1]; omega
      have hacc1 : baseN + gs.length < baseN + gs1.length := by rw [hlen1]; omega
      obtain ⟨hwf2, hres2, hlen2, hev2⟩ :=
        xorFoldWires_spec baseN ws gs1 (baseN + gs.length) hwf1 hws1 hacc1
      dsimp only [xorFoldWires]
      refine ⟨hwf2, hres2, by rw [hlen2, hlen1, List.length_cons]; omega, fun vals hvals => ?_⟩
      let v0 := evalB2Gates gs vals
      have hv0_len : v0.length = baseN + gs.length := by simp [v0, evalB2Gates_length, hvals]
      have hv1_eq : evalB2Gates gs1 vals =
          v0 ++ [xor (OracleCircuit.lookup v0 acc) (OracleCircuit.lookup v0 w)] := by
        rw [evalB2Gates_append]
        change evalB2Gates [⟨B2Op.xorOp, acc, w⟩] v0 = _
        simp only [evalB2Gates, B2Op.xorOp, B2Op.eval]
        cases OracleCircuit.lookup v0 acc <;> cases OracleCircuit.lookup v0 w <;> rfl
      have hv1_pre : ∀ u < baseN + gs.length,
          OracleCircuit.lookup (evalB2Gates gs1 vals) u = OracleCircuit.lookup v0 u := fun u hu => by
        rw [hv1_eq, lookup_append_left_lt (hv0_len ▸ hu)]
      have hacc_val : OracleCircuit.lookup (evalB2Gates gs1 vals) (baseN + gs.length) =
          xor (OracleCircuit.lookup v0 acc) (OracleCircuit.lookup v0 w) := by
        rw [hv1_eq, ← hv0_len, lookup_append_singleton_eq rfl]
      rw [hev2 vals hvals, List.foldl_cons, hacc_val]
      exact list_foldl_xor_congr ws _ _ (fun u hu =>
        hv1_pre u (hws u (List.mem_cons_of_mem w hu))) _

private theorem evalB2Gates_map_fixed :
    ∀ (gs : List B2Gate) (v0 : Word),
      (∀ g ∈ gs, g.lhs < v0.length ∧ g.rhs < v0.length) →
      evalB2Gates gs v0 =
        v0 ++ gs.map fun g => g.op.eval (OracleCircuit.lookup v0 g.lhs) (OracleCircuit.lookup v0 g.rhs)
  | [], v0, _ => by simp [evalB2Gates]
  | g :: gs, v0, hgs => by
      have hg := hgs g List.mem_cons_self
      let bit := g.op.eval (OracleCircuit.lookup v0 g.lhs) (OracleCircuit.lookup v0 g.rhs)
      have ih := evalB2Gates_map_fixed gs (v0 ++ [bit]) fun g' hg' => by
        have h' := hgs g' (List.mem_cons_of_mem g hg')
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hcongr : (gs.map fun g' => g'.op.eval (OracleCircuit.lookup (v0 ++ [bit]) g'.lhs)
            (OracleCircuit.lookup (v0 ++ [bit]) g'.rhs)) =
          (gs.map fun g' => g'.op.eval (OracleCircuit.lookup v0 g'.lhs)
            (OracleCircuit.lookup v0 g'.rhs)) :=
        List.map_congr_left fun g' hg' => by
          have h' := hgs g' (List.mem_cons_of_mem g hg')
          rw [lookup_append_left_lt h'.1, lookup_append_left_lt h'.2]
      dsimp only [evalB2Gates]
      rw [ih, hcongr, List.append_assoc]
      rfl

private theorem lookup_append_right_ge (xs ys : Word) {i : Nat} (hi : xs.length ≤ i) :
    OracleCircuit.lookup (xs ++ ys) i = OracleCircuit.lookup ys (i - xs.length) := by
  simp only [OracleCircuit.lookup, List.getElem?_append_right hi]

/-- Flatten `(x : Fin n → Bool)` and `seed : LhlSeed n m` into `Fin (2 * n + 2 * m) → Bool`. -/
def lhlFlattenInput (n m : Nat) (x : Fin n → Bool) (seed : LhlSeed n m) :
    Fin (2 * n + 2 * m) → Bool :=
  fun k =>
    if hk : k.val < n then x ⟨k.val, hk⟩
    else if hk2 : k.val < n + (m + n) then seed.1 ⟨k.val - n, by omega⟩
    else seed.2 ⟨k.val - (n + (m + n)), by omega⟩

/-- Explicit well-formed `B2Circuit` of size `≤ 2 * n + 2` computing bit `i : Fin m` of
`lhlExt n m x seed` over the flattened `(2 * n + 2 * m)`-bit input
`lhlFlattenInput n m x seed`. -/
def lhlExtBitCircuit (n m : Nat) (i : Fin m) : B2Circuit :=
  let N := 2 * n + 2 * m
  match n with
  | 0 => { varCount := N, gates := [], out := .wire (m + i.val) false }
  | k + 1 =>
      let andGates : List B2Gate := (List.finRange (k + 1)).map fun j : Fin (k + 1) =>
        ⟨B2Op.andOp, (k + 1) + (i.val + j.val), j.val⟩
      let tailTerms : List Nat := (List.finRange k).map fun j : Fin k => N + (j.val + 1)
      let xorRes := xorFoldWires N andGates N tailTerms
      let finalGates := xorRes.1 ++ [⟨B2Op.xorOp, xorRes.2, (k + 1) + (m + (k + 1)) + i.val⟩]
      { varCount := N, gates := finalGates, out := .wire (N + xorRes.1.length) false }

/-- **Exact Explicit `lhlExt` Seed-Space & Circuit Accounting (`GW '02`):**
proves simultaneously:
1. *(Exact seed count)* `Fintype.card (LhlSeed n m) = 2 ^ (n + 2 * m)` (`n + 2 * m` seed bits).
2. *(Polynomial-size explicit bit circuits)* Every output coordinate `i : Fin m` of `lhlExt n m`
   is computed by a well-formed `(2 * n + 2 * m)`-input `B2Circuit` (`lhlExtBitCircuit n m i`)
   of size `≤ 2 * n + 2`.
3. *(Explicit seeded extractor guarantee)* Whenever `m + 2 * t ≤ k`, `lhlExt n m` is a
   `(k, 2 ^ (-(t + 1)))`-seeded extractor (`gw02_lhl_explicit_extractor`). -/
theorem clocked_gw02_lhlExt_explicit_seed_accounting (n m : Nat) :
    Fintype.card (LhlSeed n m) = 2 ^ (n + 2 * m) ∧
    (∀ i : Fin m,
      (lhlExtBitCircuit n m i).WellFormed ∧
      (lhlExtBitCircuit n m i).varCount = 2 * n + 2 * m ∧
      (lhlExtBitCircuit n m i).size ≤ 2 * n + 2 ∧
      ∀ (x : Fin n → Bool) (seed : LhlSeed n m),
        evalB2Fin (lhlExtBitCircuit n m i) (lhlFlattenInput n m x seed) = lhlExt n m x seed i) ∧
    (∀ k t : Nat, m + 2 * t ≤ k →
      IsSeededExtractor (lhlExt n m) k ((1 : ℚ) / (2 : ℚ) ^ (t + 1))) := by
  refine ⟨?_, ?_, fun k t hmk => ?_⟩
  · dsimp only [LhlSeed]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_add]
    congr 1
    omega
  · intro i
    cases n with
    | zero =>
        refine ⟨⟨by simp [lhlExtBitCircuit, B2Out.valid]; omega,
          fun ⟨_, hi⟩ => by simp [lhlExtBitCircuit] at hi⟩,
          rfl, by simp [lhlExtBitCircuit, B2Circuit.size], fun x seed => ?_⟩
        dsimp only [evalB2Fin, B2Circuit.eval, lhlExtBitCircuit]
        rw [padInput_eq_self (HardnessVsRandomnessNW.finVecToWord_length _)]
        simp only [evalB2Gates, B2Out.eval]
        have hm_lt : m + i.val < 2 * 0 + 2 * m := by have := i.isLt; omega
        change (OracleCircuit.lookup (HardnessVsRandomnessNW.finVecToWord (lhlFlattenInput 0 m x seed))
          (⟨m + i.val, hm_lt⟩ : Fin (2 * 0 + 2 * m)).val != false) = lhlExt 0 m x seed i
        rw [HardnessVsRandomnessNW.lookup_finVecToWord]
        dsimp only [lhlFlattenInput]
        have h1 : ¬ (m + i.val < 0) := Nat.not_lt_zero _
        have h2 : ¬ (m + i.val < 0 + (m + 0)) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        have hidx : (⟨m + i.val - (0 + (m + 0)), by have := i.isLt; omega⟩ : Fin m) = i := by
          simp
        rw [hidx]
        simp [lhlExt, toeplitzHash, toeplitzMatMul, xorAll]
    | succ k =>
        let N := 2 * (k + 1) + 2 * m
        let andGates : List B2Gate := (List.finRange (k + 1)).map fun j : Fin (k + 1) =>
          ⟨B2Op.andOp, (k + 1) + (i.val + j.val), j.val⟩
        let tailTerms : List Nat := (List.finRange k).map fun j : Fin k => N + (j.val + 1)
        let xorRes := xorFoldWires N andGates N tailTerms
        have hN_pos : 0 < N := by have := i.isLt; dsimp only [N]; omega
        have handLen : andGates.length = k + 1 := by simp [andGates]
        have hwf_and : allGatesWF N andGates = true := by
          rw [allGatesWF_iff]
          intro r hr
          rw [handLen] at hr
          simp only [andGates, List.getElem_map, List.getElem_finRange]
          dsimp only [N]
          have := i.isLt
          omega
        have htail_lt : ∀ w ∈ tailTerms, w < N + andGates.length := fun w hw => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
          rw [handLen]; omega
        have hacc_lt : N < N + andGates.length := by rw [handLen]; omega
        obtain ⟨hwf_xor, hres_xor, hlen_xor, hev_xor⟩ :=
          xorFoldWires_spec N tailTerms andGates N hwf_and htail_lt hacc_lt
        have hwSeed2 : (k + 1) + (m + (k + 1)) + i.val < N + xorRes.1.length := by
          have := i.isLt
          dsimp only [xorRes, N]
          rw [hlen_xor, handLen]
          simp only [tailTerms, List.length_map, List.length_finRange]
          omega
        let finalGates := xorRes.1 ++ [⟨B2Op.xorOp, xorRes.2, (k + 1) + (m + (k + 1)) + i.val⟩]
        have hwf_fin : allGatesWF N finalGates = true :=
          allGatesWF_append N xorRes.1 _ hwf_xor
            (by simp only [allGatesWF, Bool.and_true, decide_eq_true_eq]; exact ⟨hres_xor, hwSeed2⟩)
        have hlen_fin : finalGates.length = xorRes.1.length + 1 := by simp [finalGates]
        have hsz_fin : finalGates.length ≤ 2 * (k + 1) + 2 := by
          rw [hlen_fin, hlen_xor, handLen]
          simp only [tailTerms, List.length_map, List.length_finRange]
          omega
        have hout_lt : N + xorRes.1.length < N + finalGates.length := by rw [hlen_fin]; omega
        refine ⟨⟨by dsimp only [lhlExtBitCircuit]; simp only [B2Out.valid, decide_eq_true_eq]; exact hout_lt,
            fun ⟨r, hr⟩ => (allGatesWF_iff N _).mp hwf_fin r hr⟩,
          rfl, by dsimp only [lhlExtBitCircuit, B2Circuit.size]; exact hsz_fin, fun x seed => ?_⟩
        let inp := lhlFlattenInput (k + 1) m x seed
        let vals := HardnessVsRandomnessNW.finVecToWord inp
        have hvals : vals.length = N := HardnessVsRandomnessNW.finVecToWord_length inp
        have hinp : ∀ idx : Fin N, OracleCircuit.lookup vals idx.val = inp idx :=
          HardnessVsRandomnessNW.lookup_finVecToWord inp
        let fTerm : Fin (k + 1) → Bool := fun j =>
          seed.1 ⟨i.val + j.val, by have := i.isLt; omega⟩ && x j
        have hand_val : evalB2Gates andGates vals =
            vals ++ (List.finRange (k + 1)).map fTerm := by
          have hwf_list : ∀ g ∈ andGates, g.lhs < vals.length ∧ g.rhs < vals.length := by
            intro g hg
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
            rw [hvals]
            dsimp only [N]
            have := i.isLt
            omega
          rw [evalB2Gates_map_fixed andGates vals hwf_list]
          congr 1
          dsimp only [andGates]
          rw [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          dsimp only [Function.comp_def, fTerm]
          have h1 : (k + 1) + (i.val + j.val) < N := by
            have := i.isLt; dsimp only [N]; omega
          have h2 : j.val < N := by dsimp only [N]; omega
          rw [hinp ⟨(k + 1) + (i.val + j.val), h1⟩, hinp ⟨j.val, h2⟩]
          have hs1 : inp ⟨(k + 1) + (i.val + j.val), h1⟩ =
              seed.1 ⟨i.val + j.val, by have := i.isLt; omega⟩ := by
            dsimp only [inp, lhlFlattenInput]
            have hn1 : ¬ ((k + 1) + (i.val + j.val) < k + 1) := by omega
            have hn2 : (k + 1) + (i.val + j.val) < (k + 1) + (m + (k + 1)) := by
              have := i.isLt; omega
            rw [dite_eq_right hn1, dite_eq_left hn2]
            exact congrArg seed.1 (Fin.ext (by dsimp only; omega))
          have hx1 : inp ⟨j.val, h2⟩ = x j := by
            simp only [inp, lhlFlattenInput]
            rw [dite_eq_left j.isLt]
          rw [hs1, hx1]
          cases seed.1 ⟨i.val + j.val, by have := i.isLt; omega⟩ <;> cases x j <;> rfl
        have hand_at : ∀ j : Fin (k + 1),
            OracleCircuit.lookup (evalB2Gates andGates vals) (N + j.val) = fTerm j := fun j => by
          rw [hand_val, ← hvals, lookup_append_right_ge _ _ (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          have hlen_map : ((List.finRange (k + 1)).map fTerm).length = k + 1 := by simp
          simp only [OracleCircuit.lookup]
          rw [List.getElem?_eq_getElem (by rw [hlen_map]; exact j.isLt)]
          simp
        have hxor_at : OracleCircuit.lookup (evalB2Gates xorRes.1 vals) xorRes.2 =
            toeplitzMatMul seed.1 x i := by
          rw [hev_xor vals hvals]
          have h0 : OracleCircuit.lookup (evalB2Gates andGates vals) N = fTerm 0 := by
            simpa using hand_at 0
          rw [h0]
          dsimp only [tailTerms]
          rw [List.foldl_map]
          have hcongr := list_foldl_xor_congr (List.finRange k)
            (fun j : Fin k => OracleCircuit.lookup (evalB2Gates andGates vals) (N + (j.val + 1)))
            (fun j : Fin k => fTerm j.succ)
            (fun j _ => by simpa using hand_at j.succ) (fTerm 0)
          have hfold_map : (List.finRange k).foldl (fun b (j : Fin k) => xor b (fTerm j.succ))
              (fTerm 0) = ((List.finRange k).map Fin.succ).foldl
                (fun b (j : Fin (k + 1)) => xor b (fTerm j)) (fTerm 0) := by
            rw [List.foldl_map]
          rw [hcongr, hfold_map, ← Bool.false_xor (fTerm 0), ← List.foldl_cons,
            ← List.finRange_succ, ← xorAll_eq_foldl_xor]
          rfl
        have hseed2_idx : (k + 1) + (m + (k + 1)) + i.val < N := by
          have := i.isLt; dsimp only [N]; omega
        have hseed2_at : OracleCircuit.lookup (evalB2Gates xorRes.1 vals)
            ((k + 1) + (m + (k + 1)) + i.val) = seed.2 i := by
          rw [evalB2Gates_prefix xorRes.1 vals (hvals ▸ hseed2_idx),
            hinp ⟨(k + 1) + (m + (k + 1)) + i.val, hseed2_idx⟩]
          dsimp only [inp, lhlFlattenInput]
          have hn1 : ¬ ((k + 1) + (m + (k + 1)) + i.val < k + 1) := by omega
          have hn2 : ¬ ((k + 1) + (m + (k + 1)) + i.val < (k + 1) + (m + (k + 1))) := by omega
          rw [dite_eq_right hn1, dite_eq_right hn2]
          exact congrArg seed.2 (Fin.ext (by dsimp only; omega))
        have hmid_len : (evalB2Gates xorRes.1 vals).length = N + xorRes.1.length := by
          simp [evalB2Gates_length, hvals]
        dsimp only [evalB2Fin, B2Circuit.eval, lhlExtBitCircuit]
        rw [padInput_eq_self hvals]
        change B2Out.eval (evalB2Gates finalGates vals) (.wire (N + xorRes.1.length) false) = _
        dsimp only [finalGates]
        rw [evalB2Gates_append]
        have hfin_ev : evalB2Gates [⟨B2Op.xorOp, xorRes.2, (k + 1) + (m + (k + 1)) + i.val⟩]
            (evalB2Gates xorRes.1 vals) =
            evalB2Gates xorRes.1 vals ++ [xor (toeplitzMatMul seed.1 x i) (seed.2 i)] := by
          simp only [evalB2Gates, B2Op.xorOp, B2Op.eval]
          rw [hxor_at, hseed2_at]
          cases toeplitzMatMul seed.1 x i <;> cases seed.2 i <;> rfl
        rw [hfin_ev]
        simp only [B2Out.eval, lhlExt, toeplitzHash]
        rw [lookup_append_singleton_eq hmid_len]
        simp
  · convert gw02_lhl_explicit_extractor n m k t hmk

end ClockedGW02

/-! ## Section 3: Clocked `BinaryMachine` Repairs for `GGR '13` -/

section ClockedGGR13

/-- Clocked deterministic polynomial-time search solver (`FP`) for a `SearchRel`, backed by a
physical `BinaryMachine` transducer `BMPolyTimeFn solve`. -/
structure ClockedDetSearchSolver (R : SearchRel) where
  -- Deterministic solver `x ↦ y`.
  solve : Word → Word
  -- Physical `BinaryMachine` polynomial-time computability.
  solve_poly : BMPolyTimeFn solve
  -- Soundness on every promised input `x`.
  sound : ∀ x : Word, R.dom x → R.rel x (solve x)

/-- Clocked uniform pseudodeterministic polynomial-time search solver (`psBPP`) for a `SearchRel`,
backed by `BMPolyTimeFn` unary coin/output bounds and a `BMPolyTimeFn2` runner. -/
structure ClockedPsBPPSolver (R : SearchRel) where
  -- Random-coin length `r(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length degree.
  polyK : Nat
  -- Polynomial bound on random coins.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 1) ^ polyK
  -- Physical poly-time unary coin-length generator.
  randLen_unary : BMPolyTimeFn (fun x => List.replicate (randLen x.length) true)
  -- Canonical output bit-length `L(n)`.
  outLen : Nat → Nat
  -- Physical poly-time unary output-length generator.
  outLen_unary : BMPolyTimeFn (fun x => List.replicate (outLen x.length) true)
  -- Deterministic runner `(x, r) ↦ y`.
  run : Word → Word → Word
  -- Physical `BinaryMachine` polynomial-time computability of `run`.
  run_poly : BMPolyTimeFn2 run
  -- Exact output length invariant.
  run_len : ∀ x r : Word, (run x r).length = outLen x.length
  -- Canonical witness occurs on at least `2 / 3` of coins of length `randLen x.length`.
  canonical : ∀ x : Word, R.dom x →
    ∃ y : Word, R.rel x y ∧ y.length = outLen x.length ∧
      2 * 2 ^ randLen x.length ≤
        3 * ((wordsOfLen (randLen x.length)).filter (fun r => decide (run x r = y))).length

/-- Clocked uniform `PromiseBPP` verifier backed by a `BMPolyTimeFn` unary coin-length generator
and a `BMPolyTimeBoolFn2` verifier predicate. -/
structure ClockedPromiseBPPVerifier (P : PromiseProblem) where
  -- Random-coin length `r(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length degree.
  polyK : Nat
  -- Polynomial bound on random coins.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 1) ^ polyK
  -- Physical poly-time unary coin-length generator.
  randLen_unary : BMPolyTimeFn (fun x => List.replicate (randLen x.length) true)
  -- Randomized verifier predicate `(x, r) ↦ Bool`.
  ver : Word → Word → Bool
  -- Physical `BinaryMachine` polynomial-time computability of `ver`.
  ver_poly : BMPolyTimeBoolFn2 ver
  -- Acceptance fraction `≥ 2 / 3` on `P.yes`.
  yes_dense : ∀ x : Word, P.yes x →
    2 * 2 ^ randLen x.length ≤ 3 * ((wordsOfLen (randLen x.length)).filter (ver x)).length
  -- Acceptance fraction `≤ 1 / 3` on `P.no`.
  no_sparse : ∀ x : Word, P.no x →
    3 * ((wordsOfLen (randLen x.length)).filter (ver x)).length ≤ 2 ^ randLen x.length

/-- Clocked deterministic polynomial-time promise decider (`prP`) backed by `BMDecidableInP`. -/
structure ClockedPromisePDecider (P : PromiseProblem) where
  -- Deterministic total decider `x ↦ Bool`.
  dec : Word → Bool
  -- Physical `BinaryMachine` polynomial-time decidability (`BMDecidableInP`).
  dec_poly : BMDecidableInP dec
  -- Promise separation soundness (`true` on `P.yes`, `false` on `P.no`).
  correct : ∀ x : Word, (P.yes x → dec x = true) ∧ (P.no x → dec x = false)

/-- Repaired clocked `psBPP = FP` (`ClockedPsBPPEqFP`). -/
def ClockedPsBPPEqFP : Prop :=
  ∀ R : SearchRel, Nonempty (ClockedPsBPPSolver R) → Nonempty (ClockedDetSearchSolver R)

/-- Repaired clocked `prBPP = prP` (`ClockedPromiseBPPCollapsedToP`). -/
def ClockedPromiseBPPCollapsedToP : Prop :=
  ∀ P : PromiseProblem, Nonempty (ClockedPromiseBPPVerifier P) → Nonempty (ClockedPromisePDecider P)

/-- Syntactic clocked polynomial-time `CAPP` estimator (`ClockedCAPPAlgorithm`):
takes an encoded query `pairWord (pairWord (encBMProg p) (replicate c true)) (pairWord (replicate d true)
(pairWord x (replicate m true)))` and returns a unary estimate `(estWord q).length` scaled by
`scale ≥ 1` with additive error strictly `< 1 / 12`. -/
structure ClockedCAPPAlgorithm where
  -- Unary rational estimate output `q ↦ replicate est true`.
  estWord : Word → Word
  -- Denominator scale factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scale factor.
  scale_pos : 1 ≤ scale
  -- Physical polynomial-time `BinaryMachine` transducer witness for `estWord`.
  est_poly : BMPolyTimeFn estWord
  -- Uniform `1 / 12` additive approximation guarantee for every clocked verifier program `(p, c, d)`.
  accurate : ∀ (p : BinaryMachine.Program) (c d : Nat) (ver : Word → Word → Bool),
    (∀ x r : Word, evalTransducer p (pairWord x r) (c * ((pairWord x r).length + 1) ^ d) =
      some [ver x r]) →
    ∀ (randLen : Nat → Nat) (x : Word),
      let m := randLen x.length
      let q := pairWord (pairWord (encBMProg p) (List.replicate c true))
        (pairWord (List.replicate d true) (pairWord x (List.replicate m true)))
      let est := (estWord q).length
      let hits := ((wordsOfLen m).filter (ver x)).length
      let a := est * 2 ^ m
      let b := hits * scale
      12 * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Repaired clocked `CAPP ∈ P` hypothesis (`HasClockedPolyCAPP`). -/
def HasClockedPolyCAPP : Prop := Nonempty ClockedCAPPAlgorithm

private theorem bmDecidableInP_iff_bmPolyTimeBool (L : Word → Bool) :
    BMDecidableInP L ↔ BMPolyTimeFn (fun x => [L x]) :=
  (PNP.SecondOrderBoundedArith.bmPolyTimeFn_singleton_iff_inBM_P L).symm

private theorem bmPolyTimeFn_loopBits {xsFn initFn : Word → Word}
    {stepFn : Bool → Word → Word → Word}
    (hxs : BMPolyTimeFn xsFn) (hinit : BMPolyTimeFn initFn)
    (hstep : BMPolyTimeFn
      (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : Word → Word → Prop) (cB kB : Nat) (hP0 : ∀ u, P u (initFn u))
    (hPstep : ∀ u b acc, P u acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ P u (stepFn b acc u)) :
    BMPolyTimeFn (fun u => (xsFn u).foldl (fun a b => stepFn b a u) (initFn u)) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp <|
    core_loopBits_bounded
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hxs)
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hinit)
      ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hstep)
      P cB kB hP0 hPstep

private theorem bmPolyTimeFn_headBool {f : Word → Word} (hf : BMPolyTimeFn f) :
    BMPolyTimeFn (fun x => [(f x).headD false]) :=
  (bmPolyTimeFn_eq (bmPolyTimeFn_comp bmPolyTimeFn_headBit hf)
    (bmPolyTimeFn_const [true])).of_eq fun x => by
    cases hfx : f x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem bmPolyTimeFn_consHeadBit {f g : Word → Word}
    (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => (f x).headD false :: g x) :=
  (bmPolyTimeFn_iteBool (bmPolyTimeFn_headBool hf)
    (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hg)
    (bmPolyTimeFn_comp (bmPolyTimeFn_consBit false) hg)).of_eq fun x => by
    cases (f x).headD false <;> rfl

private def revStepW (b : Bool) (acc _ : Word) : Word :=
  if (fstWord acc).isEmpty then acc else pairWord (fstWord acc).tail (b :: sndWord acc)

private theorem foldl_revStepW_empty (xs rev u : Word) :
    xs.foldl (fun a b => revStepW b a u) (pairWord [] rev) = pairWord [] rev := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have h0 : revStepW b (pairWord [] rev) u = pairWord [] rev := by
        simp [revStepW]
      rw [h0]
      exact ih

private theorem foldl_revStepW_spec :
    ∀ (xs rem rev u : Word),
      xs.foldl (fun a b => revStepW b a u) (pairWord rem rev) =
        pairWord (rem.drop xs.length) ((xs.take rem.length).reverse ++ rev)
  | [], rem, rev, _ => by simp
  | x :: xs, [], rev, u => by
      simp only [List.foldl_cons, List.drop_nil]
      have h0 : revStepW x (pairWord [] rev) u = pairWord [] rev := by simp [revStepW]
      rw [h0]
      exact foldl_revStepW_empty xs rev u
  | x :: xs, y :: ys, rev, u => by
      simp only [List.foldl_cons]
      have h0 : revStepW x (pairWord (y :: ys) rev) u = pairWord ys (x :: rev) := by
        simp [revStepW]
      rw [h0, foldl_revStepW_spec xs ys (x :: rev) u]
      simp [List.reverse_cons, List.append_assoc]

private theorem bmPolyTimeFn_revStepW :
    BMPolyTimeFn
      (fun p => revStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc := bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd
  have hrem := bmPolyTimeFn_comp bmPolyTimeFn_fst hacc
  have hrev := bmPolyTimeFn_comp bmPolyTimeFn_snd hacc
  have hnil := bmPolyTimeFn_comp bmPolyTimeFn_isNil hrem
  exact (bmPolyTimeFn_iteBool (hnil.of_eq fun _ => rfl) hacc
    (bmPolyTimeFn_pair (bmPolyTimeFn_comp bmPolyTimeFn_tailW hrem)
      (bmPolyTimeFn_consHeadBit bmPolyTimeFn_fst hrev))).of_eq fun p => by
    simp [revStepW]

private theorem bmPolyTimeFn_revTakeLoop {xsFn remFn : Word → Word}
    (hxs : BMPolyTimeFn xsFn) (hrem : BMPolyTimeFn remFn)
    (hbd : ∃ cB kB, ∀ u, (remFn u).length ≤ cB * (u.length + 1) ^ kB) :
    BMPolyTimeFn (fun u => sndWord ((xsFn u).foldl (fun a b => revStepW b a u) (pairWord (remFn u) []))) := by
  obtain ⟨cB, kB, hcB⟩ := hbd
  let Inv : Word → Word → Prop := fun u acc =>
    isPairWord acc = true ∧ (fstWord acc).length + (sndWord acc).length ≤ (remFn u).length
  refine bmPolyTimeFn_comp bmPolyTimeFn_snd ?_
  refine bmPolyTimeFn_loopBits hxs (bmPolyTimeFn_pair hrem (bmPolyTimeFn_const []))
    bmPolyTimeFn_revStepW Inv (2 * cB + 1) kB
    (fun u => ⟨isPairWord_pairWord _ _, by simp⟩) fun u b acc ⟨hp, hsum⟩ => ?_
  have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
    simpa only [isPairWord, beq_iff_eq] using hp
  have hlen_acc : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
    conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
  have hle_u := hcB u
  have hpow1 : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨by rw [hlen_acc]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega, ?_⟩
  dsimp only [revStepW]
  by_cases hempty : (fstWord acc).isEmpty = true
  · simp only [hempty, ↓reduceIte]; exact ⟨hp, hsum⟩
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (fstWord acc).length := by
      cases hfa : fstWord acc with | nil => simp [hfa] at hempty | cons _ _ => simp
    refine ⟨isPairWord_pairWord _ _, ?_⟩
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_tail, List.length_cons]
    omega

private theorem bmPolyTimeFn_reverse : BMPolyTimeFn (fun v : Word => v.reverse) :=
  (bmPolyTimeFn_revTakeLoop bmPolyTimeFn_id bmPolyTimeFn_id
    ⟨1, 1, fun u => by simp⟩).of_eq fun v => by
    rw [foldl_revStepW_spec]
    simp

private theorem bmPolyTimeFn_takePrefix {f g : Word → Word}
    (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => (f x).take (g x).length) := by
  have hloop : BMPolyTimeFn
      (fun u => sndWord ((fstWord u).foldl (fun a b => revStepW b a u) (pairWord (sndWord u) []))) :=
    bmPolyTimeFn_revTakeLoop bmPolyTimeFn_fst bmPolyTimeFn_snd
      ⟨1, 1, fun u => le_trans (sndWord_length_le u) (by simp)⟩
  have hcomp := bmPolyTimeFn_comp bmPolyTimeFn_reverse hloop
  exact (bmPolyTimeFn_comp hcomp (bmPolyTimeFn_pair hf hg)).of_eq fun x => by
    rw [fstWord_pairWord, sndWord_pairWord, foldl_revStepW_spec]
    simp

private def getBitStepW (b : Bool) (acc _ : Word) : Word :=
  if (fstWord acc).isEmpty then acc
  else
    let rem' := (fstWord acc).tail
    if rem'.isEmpty then pairWord [] [b] else pairWord rem' []

private theorem foldl_getBitStepW_empty (xs out u : Word) :
    xs.foldl (fun a b => getBitStepW b a u) (pairWord [] out) = pairWord [] out := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have h0 : getBitStepW b (pairWord [] out) u = pairWord [] out := by simp [getBitStepW]
      rw [h0]; exact ih

private theorem foldl_getBitStepW_spec :
    ∀ (xs rem u : Word), rem ≠ [] →
      sndWord (xs.foldl (fun a b => getBitStepW b a u) (pairWord rem [])) =
        match xs[rem.length - 1]? with
        | some b => [b]
        | none => []
  | [], _ :: _, _, _ => by simp
  | x :: xs, a :: as, u, _ => by
      simp only [List.foldl_cons, List.length_cons, Nat.add_sub_cancel]
      cases as with
      | nil =>
          have h0 : getBitStepW x (pairWord [a] []) u = pairWord [] [x] := by simp [getBitStepW]
          rw [h0, foldl_getBitStepW_empty]
          simp
      | cons a' as' =>
          have h0 : getBitStepW x (pairWord (a :: a' :: as') []) u =
              pairWord (a' :: as') [] := by
            simp [getBitStepW]
          rw [h0, foldl_getBitStepW_spec xs (a' :: as') u (by simp)]
          simp only [List.length_cons, Nat.add_sub_cancel]
          rfl

private theorem bmPolyTimeFn_getBit {f g : Word → Word}
    (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => [(f x).getD (g x).length false]) := by
  let Inv : Word → Word → Prop := fun u acc =>
    isPairWord acc = true ∧ (fstWord acc).length ≤ (sndWord u).length + 1 ∧
      (sndWord acc).length ≤ 1
  have hstep : BMPolyTimeFn
      (fun p => getBitStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd
    have hrem := bmPolyTimeFn_comp bmPolyTimeFn_fst hacc
    have htl := bmPolyTimeFn_comp bmPolyTimeFn_tailW hrem
    have hrem_nil := bmPolyTimeFn_comp bmPolyTimeFn_isNil hrem
    have htl_nil := bmPolyTimeFn_comp bmPolyTimeFn_isNil htl
    exact (bmPolyTimeFn_iteBool (hrem_nil.of_eq fun _ => rfl) hacc
      (bmPolyTimeFn_iteBool (htl_nil.of_eq fun _ => rfl)
        (bmPolyTimeFn_pair (bmPolyTimeFn_const []) (bmPolyTimeFn_consHeadBit bmPolyTimeFn_fst (bmPolyTimeFn_const [])))
        (bmPolyTimeFn_pair htl (bmPolyTimeFn_const [])))).of_eq fun p => by
      simp [getBitStepW]
  have hloop : BMPolyTimeFn
      (fun u => (fstWord u).foldl (fun a b => getBitStepW b a u) (pairWord (true :: sndWord u) [])) := by
    refine bmPolyTimeFn_loopBits bmPolyTimeFn_fst
      (bmPolyTimeFn_pair (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) bmPolyTimeFn_snd) (bmPolyTimeFn_const []))
      hstep Inv 4 1
      (fun u => ⟨isPairWord_pairWord _ _, by simp, by simp⟩) fun u b acc ⟨hp, hr, ho⟩ => ?_
    have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
      simpa only [isPairWord, beq_iff_eq] using hp
    have hlen_acc : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
      conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
    have hs_le : (sndWord u).length ≤ u.length := sndWord_length_le u
    refine ⟨by rw [hlen_acc, Nat.pow_one]; omega, ?_⟩
    dsimp only [getBitStepW]
    by_cases h0 : (fstWord acc).isEmpty = true
    · simp only [h0, ↓reduceIte]; exact ⟨hp, hr, ho⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < (fstWord acc).length := by
        cases hfa : fstWord acc with | nil => simp [hfa] at h0 | cons _ _ => simp
      by_cases h1 : (fstWord acc).tail.isEmpty = true
      · simp only [h1, ↓reduceIte]; exact ⟨isPairWord_pairWord _ _, by simp, by simp⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨isPairWord_pairWord _ _, ?_, by simp⟩
        simp only [fstWord_pairWord, List.length_tail]
        omega
  have heq_fn := bmPolyTimeFn_eq (bmPolyTimeFn_comp bmPolyTimeFn_snd hloop) (bmPolyTimeFn_const [true])
  exact (bmPolyTimeFn_comp heq_fn (bmPolyTimeFn_pair hf hg)).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]
    rw [foldl_getBitStepW_spec _ _ _ (by simp)]
    simp only [List.length_cons, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    let fx := f x
    cases fx[(g x).length]? with
    | none => rfl
    | some b => cases b <;> rfl

private def leadStepW (b : Bool) (acc _ : Word) : Word :=
  if (fstWord acc).isEmpty then acc
  else if b then pairWord (fstWord acc).tail (true :: sndWord acc)
  else pairWord [] (sndWord acc)

private theorem foldl_leadStepW_empty (xs acc u : Word) :
    xs.foldl (fun a b => leadStepW b a u) (pairWord [] acc) = pairWord [] acc := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have h0 : leadStepW b (pairWord [] acc) u = pairWord [] acc := by simp [leadStepW]
      rw [h0]; exact ih

private theorem foldl_leadStepW_spec :
    ∀ (xs rem jU u : Word), xs.length ≤ rem.length →
      sndWord (xs.foldl (fun a b => leadStepW b a u) (pairWord rem jU)) =
        match decodeWordNat xs with
        | some (_, j) => List.replicate j true ++ jU
        | none => List.replicate xs.length true ++ jU
  | [], _, _, _, _ => by simp [decodeWordNat]
  | _ :: _, [], _, _, hlen => by simp at hlen
  | false :: rest, r :: rs, jU, u, _ => by
      simp only [List.foldl_cons, decodeWordNat]
      have h0 : leadStepW false (pairWord (r :: rs) jU) u = pairWord [] jU := by simp [leadStepW]
      rw [h0, foldl_leadStepW_empty]
      simp
  | true :: rest, r :: rs, jU, u, hlen => by
      simp only [List.foldl_cons, decodeWordNat]
      have h0 : leadStepW true (pairWord (r :: rs) jU) u = pairWord rs (true :: jU) := by
        simp [leadStepW]
      rw [h0, foldl_leadStepW_spec rest rs (true :: jU) u (by simp only [List.length_cons] at hlen; omega)]
      have hrep : ∀ k (t : Word),
          List.replicate k true ++ true :: t = List.replicate (k + 1) true ++ t := by
        intro k t
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, ih]
      cases hdec : decodeWordNat rest with
      | none => simp [List.length_cons, hrep]
      | some p => simp [hrep]

private theorem bmPolyTimeFn_dropPrefix {f g : Word → Word}
    (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => (f x).drop (g x).length) := by
  let Inv : Word → Word → Prop := fun u acc => acc.length ≤ (fstWord u).length
  have hstep : BMPolyTimeFn (fun p => (fstWord (sndWord p)).tail) :=
    bmPolyTimeFn_comp bmPolyTimeFn_tailW (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd)
  have hloop : BMPolyTimeFn (fun u =>
      (sndWord u).foldl (fun rem _ => rem.tail) (fstWord u)) :=
    bmPolyTimeFn_loopBits bmPolyTimeFn_snd bmPolyTimeFn_fst hstep Inv 1 1
      (fun _ => le_rfl) fun u _ acc hle =>
        ⟨le_trans hle (le_trans (fstWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
          le_trans (by simp [List.length_tail]) hle⟩
  have hdrop : ∀ (xs init : Word),
      xs.foldl (fun rem _ => rem.tail) init = init.drop xs.length := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons _ xs ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons, ih, List.drop_tail]
  exact (bmPolyTimeFn_comp hloop (bmPolyTimeFn_pair hf hg)).of_eq fun x => by
    rw [fstWord_pairWord, sndWord_pairWord, hdrop]

private theorem bmPolyTimeFn_leUnary {f g : Word → Word}
    (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => [decide ((f x).length ≤ (g x).length)]) :=
  (bmPolyTimeFn_comp bmPolyTimeFn_isNil (bmPolyTimeFn_dropPrefix hf hg)).of_eq fun x => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [List.isEmpty_iff, List.drop_eq_nil_iff]

private theorem bmPolyTimeFn_decodeWordNat :
    BMPolyTimeFn (fun w =>
      match decodeWordNat w with
      | some (x, j) => pairWord [true] (pairWord (List.replicate j true) x)
      | none => pairWord [] (pairWord (List.replicate w.length true) [])) := by
  let Inv : Word → Word → Prop := fun w acc =>
    isPairWord acc = true ∧ (fstWord acc).length + (sndWord acc).length ≤ w.length
  have hstep : BMPolyTimeFn
      (fun p => leadStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd
    have hrem := bmPolyTimeFn_comp bmPolyTimeFn_fst hacc
    have hjU := bmPolyTimeFn_comp bmPolyTimeFn_snd hacc
    have hnil := bmPolyTimeFn_comp bmPolyTimeFn_isNil hrem
    exact (bmPolyTimeFn_iteBool (hnil.of_eq fun _ => rfl) hacc
      (bmPolyTimeFn_iteBool (bmPolyTimeFn_headBool bmPolyTimeFn_fst)
        (bmPolyTimeFn_pair (bmPolyTimeFn_comp bmPolyTimeFn_tailW hrem)
          (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hjU))
        (bmPolyTimeFn_pair (bmPolyTimeFn_const []) hjU))).of_eq fun p => by
      simp [leadStepW]
  have hlead : BMPolyTimeFn (fun w => sndWord (w.foldl (fun a b => leadStepW b a w) (pairWord w []))) := by
    refine bmPolyTimeFn_comp bmPolyTimeFn_snd ?_
    refine bmPolyTimeFn_loopBits bmPolyTimeFn_id (bmPolyTimeFn_pair bmPolyTimeFn_id (bmPolyTimeFn_const []))
      hstep Inv 3 1 (fun w => by simp [Inv, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord])
      fun w b acc ⟨hp, hsum⟩ => ?_
    have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
      simpa only [isPairWord, beq_iff_eq] using hp
    have hlen_acc : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
      conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
    refine ⟨by rw [hlen_acc, Nat.pow_one]; omega, ?_⟩
    dsimp only [leadStepW]
    by_cases h0 : (fstWord acc).isEmpty = true
    · simp only [h0, ↓reduceIte]; exact ⟨hp, hsum⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < (fstWord acc).length := by
        cases hfa : fstWord acc with | nil => simp [hfa] at h0 | cons _ _ => simp
      cases b <;> refine ⟨isPairWord_pairWord _ _, ?_⟩ <;> simp [List.length_tail] <;> omega
  have hhasF : BMPolyTimeFn (fun w =>
      [!(decide (w.length ≤ (sndWord (w.foldl (fun a b => leadStepW b a w) (pairWord w []))).length))]) :=
    (bmPolyTimeFn_iteBool (bmPolyTimeFn_leUnary bmPolyTimeFn_id hlead)
      (bmPolyTimeFn_const [false]) (bmPolyTimeFn_const [true])).of_eq fun w => by
      cases decide (w.length ≤ (sndWord (w.foldl (fun a b => leadStepW b a w) (pairWord w []))).length) <;>
        rfl
  have hseen := bmPolyTimeFn_iteBool hhasF (bmPolyTimeFn_const [true]) (bmPolyTimeFn_const [])
  have hrest := bmPolyTimeFn_dropPrefix bmPolyTimeFn_id (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hlead)
  have hfin := bmPolyTimeFn_pair hseen (bmPolyTimeFn_pair hlead hrest)
  have hdec_spec : ∀ (xs : Word) {x : Word} {j : Nat},
      decodeWordNat xs = some (x, j) → xs = List.replicate j true ++ [false] ++ x := by
    intro xs
    induction xs with
    | nil => intro x j h; simp [decodeWordNat] at h
    | cons b bs ih =>
        intro x j h
        cases b
        · simp only [decodeWordNat, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rfl
        · simp only [decodeWordNat, Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨⟨x', j'⟩, h', rfl, rfl⟩
          rw [ih h', List.replicate_succ]
          rfl
  exact hfin.of_eq fun w => by
    rw [foldl_leadStepW_spec w w [] w le_rfl]
    cases hdec : decodeWordNat w with
    | none =>
        have hdrop0 : w.drop (w.length + 1) = [] := List.drop_of_length_le (Nat.le_succ _)
        simp [hdrop0]
    | some p =>
        have hw := hdec_spec w hdec
        have hlen_lt : p.2 < w.length := by rw [hw]; simp
        have hp1 : (List.replicate p.2 true ++ [false]).length = p.2 + 1 := by simp
        have hdrop : w.drop (p.2 + 1) = p.1 := by rw [hw, ← hp1, List.drop_left]
        simp [hlen_lt, hdrop]

private theorem bmPolyTimeFn_rangeMap {outLen : Nat → Nat} {D : Word → Bool}
    (hOut : BMPolyTimeFn (fun x => List.replicate (outLen x.length) true))
    (hD : BMDecidableInP D) :
    BMPolyTimeFn (fun x => (List.range (outLen x.length)).map (fun j => D (encodeWordNat x j))) := by
  have hD_bm : BMPolyTimeFn (fun w => [D w]) := (bmDecidableInP_iff_bmPolyTimeBool D).mp hD
  obtain ⟨wCore⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hOut
  have hOut' : BMPolyTimeFn (fun x => List.replicate (outLen x.length) true) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp ⟨wCore⟩
  let step : Bool → Word → Word → Word := fun _ acc x =>
    if (fstWord acc).isEmpty then acc
    else
      let rem' := (fstWord acc).tail
      let st := sndWord acc
      let curJ := fstWord st
      let revAns := sndWord st
      let bit := D (curJ ++ [false] ++ x)
      pairWord rem' (pairWord (true :: curJ) (bit :: revAns))
  have hstep : BMPolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd
    have hx := bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_snd
    have hrem := bmPolyTimeFn_comp bmPolyTimeFn_fst hacc
    have hrem_nil := bmPolyTimeFn_comp bmPolyTimeFn_isNil hrem
    have htl := bmPolyTimeFn_comp bmPolyTimeFn_tailW hrem
    have hst := bmPolyTimeFn_comp bmPolyTimeFn_snd hacc
    have hcurJ := bmPolyTimeFn_comp bmPolyTimeFn_fst hst
    have hrevAns := bmPolyTimeFn_comp bmPolyTimeFn_snd hst
    have harg := bmPolyTimeFn_append (bmPolyTimeFn_append hcurJ (bmPolyTimeFn_const [false])) hx
    have hbit := bmPolyTimeFn_comp hD_bm harg
    have hbit_bool : BMPolyTimeFn (fun p =>
        [D (fstWord (sndWord (fstWord (sndWord p))) ++ [false] ++ sndWord (sndWord p))]) := hbit
    have hcons_bit := bmPolyTimeFn_iteBool hbit_bool
      (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hrevAns)
      (bmPolyTimeFn_comp (bmPolyTimeFn_consBit false) hrevAns)
    have hnext := bmPolyTimeFn_pair htl
      (bmPolyTimeFn_pair (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hcurJ) hcons_bit)
    exact (bmPolyTimeFn_iteBool (hrem_nil.of_eq fun _ => rfl) hacc hnext).of_eq fun p => by
      dsimp only [Function.comp_def, step]
      cases (fstWord (fstWord (sndWord p))).isEmpty with
      | true => rfl
      | false =>
          cases D (fstWord (sndWord (fstWord (sndWord p))) ++ [false] ++ sndWord (sndWord p)) <;> rfl
  let Inv : Word → Word → Prop := fun x acc =>
    isPairWord acc = true ∧ isPairWord (sndWord acc) = true ∧
    (fstWord acc).length + (fstWord (sndWord acc)).length ≤ outLen x.length ∧
    (fstWord acc).length + (sndWord (sndWord acc)).length ≤ outLen x.length
  have hloop : BMPolyTimeFn (fun x =>
      (List.replicate (outLen x.length) true).foldl (fun a b => step b a x)
        (pairWord (List.replicate (outLen x.length) true) (pairWord [] []))) := by
    refine bmPolyTimeFn_loopBits hOut'
      (bmPolyTimeFn_pair hOut' (bmPolyTimeFn_pair (bmPolyTimeFn_const []) (bmPolyTimeFn_const [])))
      hstep Inv (8 * wCore.coeff + 8) wCore.deg
      (fun x => by
        simp only [Inv, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
          List.length_nil, List.length_replicate, Nat.add_zero, le_refl, and_self])
      fun x b acc ⟨hp1, hp2, hs1, hs2⟩ => ?_
    have h1 : pairWord (fstWord acc) (sndWord acc) = acc := by
      simpa only [isPairWord, beq_iff_eq] using hp1
    have h2 : pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc)) = sndWord acc := by
      simpa only [isPairWord, beq_iff_eq] using hp2
    have hl2 : (sndWord acc).length =
        2 * (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length + 1 := by
      conv_lhs => rw [← h2]; exact pairWord_length _ _
    have hl1 : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
      conv_lhs => rw [← h1]; exact pairWord_length _ _
    have hbound : outLen x.length ≤ wCore.coeff * (x.length + 1) ^ wCore.deg := by
      have hlen := wCore.toPolyWitness.len_le x
      simpa using hlen
    have hpow1 : 1 ≤ (x.length + 1) ^ wCore.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    refine ⟨by rw [hl1, hl2]; simp only [Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
    dsimp only [step]
    by_cases h0 : (fstWord acc).isEmpty = true
    · simp only [h0, ↓reduceIte]; exact ⟨hp1, hp2, hs1, hs2⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < (fstWord acc).length := by
        cases hfa : fstWord acc with | nil => simp [hfa] at h0 | cons _ _ => simp
      simp only [Inv, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        List.length_tail, List.length_cons, true_and]
      constructor <;> omega
  have hfold_spec : ∀ (k : Nat) (rem : Word) (start : Nat) (revAns x : Word),
      k ≤ rem.length →
      (List.replicate k true).foldl (fun a b => step b a x)
        (pairWord rem (pairWord (List.replicate start true) revAns)) =
        pairWord (rem.drop k) (pairWord (List.replicate (start + k) true)
          (((List.range k).map fun i => D (encodeWordNat x (start + i))).reverse ++ revAns)) := by
    intro k
    induction k with
    | zero => intro rem start revAns x _; simp
    | succ k ih =>
        intro rem start revAns x hk
        cases rem with
        | nil => simp at hk
        | cons r rs =>
            simp only [List.replicate_succ, List.foldl_cons]
            have h0 : step true (pairWord (r :: rs) (pairWord (List.replicate start true) revAns)) x =
                pairWord rs (pairWord (List.replicate (start + 1) true)
                  (D (encodeWordNat x start) :: revAns)) := by
              simp [step, encodeWordNat, List.replicate_succ]
            rw [h0, ih rs (start + 1) (D (encodeWordNat x start) :: revAns) x
              (by simp only [List.length_cons] at hk; omega)]
            simp only [Nat.add_assoc, Nat.add_comm 1 k, List.drop_succ_cons]
            congr 2
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
              List.reverse_cons, List.append_assoc, List.singleton_append]
            congr 2
            refine List.map_congr_left fun i _ => ?_
            rw [Nat.add_comm 1 i]; rfl
  have hfin := bmPolyTimeFn_comp bmPolyTimeFn_reverse
    (bmPolyTimeFn_comp bmPolyTimeFn_snd (bmPolyTimeFn_comp bmPolyTimeFn_snd hloop))
  exact hfin.of_eq fun x => by
    have hs := hfold_spec (outLen x.length) (List.replicate (outLen x.length) true) 0 [] x (by simp)
    simp only [List.replicate_zero, Nat.zero_add] at hs
    rw [hs]
    simp

/-- Convert a `ClockedPromiseBPPVerifier P` into an explicit `ClockedPsBPPSolver` for
`promiseProblemSearchRel P`. -/
def clockedVerifierToPsBPP {P : PromiseProblem} (V : ClockedPromiseBPPVerifier P) :
    ClockedPsBPPSolver (promiseProblemSearchRel P) where
  randLen := V.randLen
  polyC := V.polyC
  polyK := V.polyK
  randLen_le := V.randLen_le
  randLen_unary := V.randLen_unary
  outLen := fun _ => 1
  outLen_unary := bmPolyTimeFn_const [true]
  run := fun x r => [V.ver x r]
  run_poly := V.ver_poly
  run_len := fun _ _ => rfl
  canonical := fun x hdom => (verifierToPseudodetAlg ⟨V.ver, V.randLen, V.yes_dense, V.no_sparse⟩
    V.polyC V.polyK (fun n => le_trans (V.randLen_le n) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))).canonical x hdom

/-- Exact unclocked-compatibility coercion from a `ClockedPsBPPSolver` to `PseudodetSearchAlg`. -/
private def toUnclockedPsBPP {R : SearchRel} (A : ClockedPsBPPSolver R) : PseudodetSearchAlg R where
  randLen := A.randLen
  polyC := A.polyC
  polyK := A.polyK
  randLen_le := fun n => le_trans (A.randLen_le n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  outLen := A.outLen
  run := A.run
  run_len := A.run_len
  canonical := A.canonical

/-- Coordinate-bit promise problem induced by a `ClockedPsBPPSolver A`. -/
def clockedBitRecoveryPromise {R : SearchRel} (A : ClockedPsBPPSolver R) : PromiseProblem :=
  bitRecoveryPromise (toUnclockedPsBPP A)

private theorem filter_length_le_imp_ggr {α : Type} (xs : List α) (p q : α → Bool)
    (hpq : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      have ih' := ih (fun b hb => hpq b (List.mem_cons_of_mem a hb))
      simp only [List.filter_cons]
      cases hp : p a with
      | false => cases q a <;> simp <;> omega
      | true =>
          simp only [hpq a List.mem_cons_self hp, ↓reduceIte, List.length_cons]
          omega

private theorem filter_add_not_length_ggr {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter (fun y => !p y)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p y <;> simp <;> omega

/-- Explicit clocked `ClockedPromiseBPPVerifier` for `clockedBitRecoveryPromise A`. Uses coin
length `A.polyC * (w.length + 1) ^ A.polyK` and computes bit `j` via `BMPolyTimeFn` gadgets. -/
def clockedBitRecoveryVerifier {R : SearchRel} (A : ClockedPsBPPSolver R) :
    ClockedPromiseBPPVerifier (clockedBitRecoveryPromise A) where
  randLen := fun n => A.polyC * (n + 1) ^ A.polyK
  polyC := A.polyC
  polyK := A.polyK
  randLen_le := fun _ => le_rfl
  randLen_unary := bmPolyTimeFn_polyBudget A.polyC A.polyK
  ver := fun w r =>
    match decodeWordNat w with
    | some (x, j) => (A.run x (r.take (A.randLen x.length))).getD j false
    | none => false
  ver_poly := by
    let hw := bmPolyTimeFn_comp bmPolyTimeFn_decodeWordNat bmPolyTimeFn_fst
    let hok := bmPolyTimeFn_comp bmPolyTimeFn_isNil (bmPolyTimeFn_comp bmPolyTimeFn_fst hw)
    let hjp := bmPolyTimeFn_comp bmPolyTimeFn_snd hw
    let hjU := bmPolyTimeFn_comp bmPolyTimeFn_fst hjp
    let hx := bmPolyTimeFn_comp bmPolyTimeFn_snd hjp
    let hr := bmPolyTimeFn_snd
    let hkU := bmPolyTimeFn_comp A.randLen_unary hx
    let htake := bmPolyTimeFn_takePrefix hr hkU
    let hrun := bmPolyTimeFn_comp2 A.run_poly hx htake
    let hbit := bmPolyTimeFn_getBit hrun hjU
    exact (bmPolyTimeFn_iteBool (hok.of_eq fun _ => rfl) (bmPolyTimeFn_const [false]) hbit).of_eq fun p => by
      dsimp only [Function.comp_def, hw, hok, hjp, hjU, hx, hr, hkU, htake, hrun, hbit]
      cases hdec : decodeWordNat (fstWord p) with
      | none => simp
      | some _ => simp
  yes_dense := by
    rintro w ⟨x, j, y, rfl, _, _, _, hy_maj, hbit⟩
    set m := A.polyC * ((encodeWordNat x j).length + 1) ^ A.polyK
    set k := A.randLen x.length
    have hk_le : k ≤ m := by
      have hlen : x.length ≤ (encodeWordNat x j).length := by simp [encodeWordNat]; omega
      exact le_trans (A.randLen_le x.length)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) _))
    have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
    have hsub : ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length ≤
        ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length := by
      refine filter_length_le_imp_ggr _ _ _ fun r _ hr => ?_
      have heq : A.run x r = y := of_decide_eq_true hr
      rw [heq, hbit]
    have hm_eq : m = k + (m - k) := (Nat.add_sub_of_le hk_le).symm
    have htake : ((wordsOfLen m).filter (fun r =>
        match decodeWordNat (encodeWordNat x j) with
        | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
        | none => false)).length =
        2 ^ (m - k) * ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length := by
      have hflt : (wordsOfLen m).filter (fun r =>
          match decodeWordNat (encodeWordNat x j) with
          | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
          | none => false) =
          (wordsOfLen (k + (m - k))).filter (fun r => (A.run x (r.take k)).getD j false) := by
        conv_lhs => rw [hm_eq]
        apply List.filter_congr
        intro r _
        simp only [decodeWordNat_encode]
        rfl
      rw [hflt, wordsOfLen_take_count k (m - k) (fun w => (A.run x w).getD j false)]
    rw [htake, hpow]
    change 2 * 2 ^ k ≤ 3 * ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length at hy_maj
    have hmul := Nat.mul_le_mul_left (2 ^ (m - k)) (Nat.le_trans hy_maj (Nat.mul_le_mul_left 3 hsub))
    linarith
  no_sparse := by
    rintro w ⟨x, j, y, rfl, _, _, _, hy_maj, hbit⟩
    set m := A.polyC * ((encodeWordNat x j).length + 1) ^ A.polyK
    set k := A.randLen x.length
    have hk_le : k ≤ m := by
      have hlen : x.length ≤ (encodeWordNat x j).length := by simp [encodeWordNat]; omega
      exact le_trans (A.randLen_le x.length)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) _))
    have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
    have hsub : ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length ≤
        ((wordsOfLen k).filter (fun r => !((A.run x r).getD j false))).length := by
      refine filter_length_le_imp_ggr _ _ _ fun r _ hr => ?_
      have heq : A.run x r = y := of_decide_eq_true hr
      rw [heq, hbit]; rfl
    have hpart : ((wordsOfLen k).filter (fun r => !((A.run x r).getD j false))).length +
        ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length = 2 ^ k := by
      simpa [wordsOfLen_length] using
        filter_add_not_length_ggr (wordsOfLen k) (fun r => (A.run x r).getD j false)
    have hle_k : 3 * ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length ≤ 2 ^ k := by
      change 2 * 2 ^ k ≤ 3 * ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length at hy_maj
      omega
    have hm_eq : m = k + (m - k) := (Nat.add_sub_of_le hk_le).symm
    have htake : ((wordsOfLen m).filter (fun r =>
        match decodeWordNat (encodeWordNat x j) with
        | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
        | none => false)).length =
        2 ^ (m - k) * ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length := by
      have hflt : (wordsOfLen m).filter (fun r =>
          match decodeWordNat (encodeWordNat x j) with
          | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
          | none => false) =
          (wordsOfLen (k + (m - k))).filter (fun r => (A.run x (r.take k)).getD j false) := by
        conv_lhs => rw [hm_eq]
        apply List.filter_congr
        intro r _
        simp only [decodeWordNat_encode]
        rfl
      rw [hflt, wordsOfLen_take_count k (m - k) (fun w => (A.run x w).getD j false)]
    rw [htake, hpow]
    have hmul := Nat.mul_le_mul_left (2 ^ (m - k)) hle_k
    linarith

private theorem word_ext_of_getD {u v : Word} (hlen : u.length = v.length)
    (hbits : ∀ j : Nat, j < u.length → u.getD j false = v.getD j false) :
    u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons a us ih =>
      cases v with
      | nil => simp at hlen
      | cons b vs =>
          have ha : a = b := by simpa using hbits 0 (by simp)
          subst ha
          congr 1
          refine ih (by simpa using hlen) fun j hj => ?_
          simpa using hbits (j + 1) (by simp only [List.length_cons]; omega)

/-- **Repaired `GGR '13` Main Theorem (`clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp`):**
On clocked `BinaryMachine` polynomial-time classes, `ClockedPsBPPEqFP` holds if and only if
`ClockedPromiseBPPCollapsedToP` holds. -/
theorem clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp :
    ClockedPsBPPEqFP ↔ ClockedPromiseBPPCollapsedToP := by
  constructor
  · intro hPs P ⟨V⟩
    obtain ⟨S⟩ := hPs (promiseProblemSearchRel P) ⟨clockedVerifierToPsBPP V⟩
    let D : Word → Bool := fun x => match S.solve x with | true :: _ => true | _ => false
    have hD_bm : BMPolyTimeFn (fun x => [D x]) :=
      (bmPolyTimeFn_eq (bmPolyTimeFn_comp bmPolyTimeFn_headBit S.solve_poly)
        (bmPolyTimeFn_const [true])).of_eq fun x => by
        dsimp only [D]
        cases hsx : S.solve x with
        | nil => rfl
        | cons b _ => cases b <;> rfl
    refine ⟨⟨D, (bmDecidableInP_iff_bmPolyTimeBool D).mpr hD_bm, fun x => ⟨fun hy => ?_, fun hn => ?_⟩⟩⟩
    · have hrel := S.sound x (Or.inl hy)
      dsimp only [D]
      rw [hrel.1 hy]
    · have hrel := S.sound x (Or.inr hn)
      dsimp only [D]
      rw [hrel.2 hn]
  · intro hPr R ⟨A⟩
    obtain ⟨D⟩ := hPr (clockedBitRecoveryPromise A) ⟨clockedBitRecoveryVerifier A⟩
    let solve : Word → Word := fun x =>
      (List.range (A.outLen x.length)).map (fun j => D.dec (encodeWordNat x j))
    have hsolve_poly : BMPolyTimeFn solve := bmPolyTimeFn_rangeMap A.outLen_unary D.dec_poly
    refine ⟨⟨solve, hsolve_poly, fun x hdom => ?_⟩⟩
    obtain ⟨y, hy_rel, hy_len, hy_maj⟩ := A.canonical x hdom
    have heq : solve x = y := by
      apply word_ext_of_getD
      · simp [solve, hy_len]
      · intro j hj
        simp only [solve, List.length_map, List.length_range] at hj
        simp only [solve, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
          Option.map_some, Option.getD_some]
        cases hbit : y.getD j false
        · have hno := (D.correct (encodeWordNat x j)).2
            ⟨x, j, y, rfl, hdom, hj, hy_len, hy_maj, hbit⟩
          rw [← hbit] at hno
          rw [← List.getD_eq_getElem?_getD]
          exact hno
        · have hyes := (D.correct (encodeWordNat x j)).1
            ⟨x, j, y, rfl, hdom, hj, hy_len, hy_maj, hbit⟩
          rw [← hbit] at hyes
          rw [← List.getD_eq_getElem?_getD]
          exact hyes
    rw [heq]
    exact hy_rel

/-- Every `ClockedCAPPAlgorithm` decides any `ClockedPromiseBPPVerifier P` in `BMDecidableInP`. -/
theorem clocked_capp_decides_promise_bpp (E : ClockedCAPPAlgorithm) {P : PromiseProblem}
    (V : ClockedPromiseBPPVerifier P) : Nonempty (ClockedPromisePDecider P) := by
  obtain ⟨w⟩ := V.ver_poly
  let q : Word → Word := fun x =>
    pairWord (pairWord (encBMProg w.prog) (List.replicate w.coeff true))
      (pairWord (List.replicate w.deg true) (pairWord x (List.replicate (V.randLen x.length) true)))
  have hq : BMPolyTimeFn q :=
    bmPolyTimeFn_pair (bmPolyTimeFn_const _)
      (bmPolyTimeFn_pair (bmPolyTimeFn_const _) (bmPolyTimeFn_pair bmPolyTimeFn_id V.randLen_unary))
  let D : Word → Bool := fun x => decide (E.scale ≤ 2 * (E.estWord (q x)).length)
  have hD_bm : BMPolyTimeFn (fun x => [D x]) :=
    (bmPolyTimeFn_leUnary (bmPolyTimeFn_const (List.replicate E.scale true))
      (bmPolyTimeFn_append (bmPolyTimeFn_comp E.est_poly hq)
        (bmPolyTimeFn_comp E.est_poly hq))).of_eq fun x => by
      dsimp only [D]
      simp only [List.length_replicate, List.length_append, Nat.two_mul]
  refine ⟨⟨D, (bmDecidableInP_iff_bmPolyTimeBool D).mpr hD_bm, fun x => ?_⟩⟩
  have hspec : ∀ u r : Word,
      evalTransducer w.prog (pairWord u r) (w.coeff * ((pairWord u r).length + 1) ^ w.deg) =
        some [V.ver u r] := fun u r => by
    simpa [fstWord_pairWord, sndWord_pairWord] using w.spec (pairWord u r)
  have hacc := E.accurate w.prog w.coeff w.deg V.ver hspec V.randLen x
  dsimp only at hacc
  set m := V.randLen x.length
  set est := (E.estWord (q x)).length
  set hits := ((wordsOfLen m).filter (V.ver x)).length
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsc : 1 ≤ E.scale := E.scale_pos
  have hgap : 12 * (if hits * E.scale ≤ est * 2 ^ m then est * 2 ^ m - hits * E.scale
      else hits * E.scale - est * 2 ^ m) < E.scale * 2 ^ m := hacc
  dsimp only [D]
  constructor
  · intro hyes
    have hd := V.yes_dense x hyes
    have hmul : 2 * (E.scale * 2 ^ m) ≤ 3 * (hits * E.scale) := by
      have h0 := Nat.mul_le_mul_right E.scale hd; linarith
    have hgt : E.scale * 2 ^ m < 2 * (est * 2 ^ m) := by
      by_cases hcmp : hits * E.scale ≤ est * 2 ^ m
      · have hsub : 12 * (est * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
      · have hsub : 12 * (hits * E.scale - est * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
    have hle : E.scale ≤ 2 * est := by
      by_contra hlt
      have h1 : 2 * est < E.scale := Nat.lt_of_not_ge hlt
      have h2 : 2 * (est * 2 ^ m) < E.scale * 2 ^ m := by
        simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 h2m
      omega
    exact decide_eq_true hle
  · intro hno
    have hs := V.no_sparse x hno
    have hmul : 3 * (hits * E.scale) ≤ E.scale * 2 ^ m := by
      have h0 := Nat.mul_le_mul_right E.scale hs; linarith
    have hlt : 2 * (est * 2 ^ m) < E.scale * 2 ^ m := by
      by_cases hcmp : hits * E.scale ≤ est * 2 ^ m
      · have hsub : 12 * (est * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
      · have hsub : 12 * (hits * E.scale - est * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
    have hnot : ¬ (E.scale ≤ 2 * est) := by
      intro hle
      have h1 : E.scale * 2 ^ m ≤ 2 * (est * 2 ^ m) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
      omega
    exact decide_eq_false hnot

/-- `HasClockedPolyCAPP` implies `ClockedPromiseBPPCollapsedToP`. -/
theorem clocked_hasPolyCAPP_implies_prbpp_eq_prp (hCAPP : HasClockedPolyCAPP) :
    ClockedPromiseBPPCollapsedToP := by
  rcases hCAPP with ⟨E⟩
  intro P ⟨V⟩
  exact clocked_capp_decides_promise_bpp E V

/-- `HasClockedPolyCAPP` implies `ClockedPsBPPEqFP`. -/
theorem clocked_hasPolyCAPP_implies_psbpp_eq_fp (hCAPP : HasClockedPolyCAPP) :
    ClockedPsBPPEqFP :=
  clocked_ggr13_psbpp_eq_fp_iff_prbpp_eq_prp.mpr (clocked_hasPolyCAPP_implies_prbpp_eq_prp hCAPP)

private def promiseOfBool (L : Word → Bool) : PromiseProblem where
  yes x := L x = true
  no x := L x = false
  disjoint x := by rintro ⟨h1, h2⟩; rw [h1] at h2; cases h2

/-- **Unconditional Anti-Collapse for Clocked `GGR '13` Classes (`clocked_ggr13_anti_collapse`):**
Cantor diagonalization over encoded `BinaryMachine.Program`s constructs a total Boolean language
`L` whose `promiseOfBool L` and `promiseProblemSearchRel (promiseOfBool L)` unconditionally escape
all four clocked `GGR '13` classes (`ClockedPromiseBPPVerifier`, `ClockedPromisePDecider`,
`ClockedPsBPPSolver`, `ClockedDetSearchSolver`). -/
theorem clocked_ggr13_anti_collapse :
    (∃ P : PromiseProblem, (∀ x : Word, P.yes x ∨ P.no x) ∧
      ¬ Nonempty (ClockedPromiseBPPVerifier P) ∧ ¬ Nonempty (ClockedPromisePDecider P)) ∧
    (∃ R : SearchRel, (∀ x : Word, R.dom x) ∧
      ¬ Nonempty (ClockedPsBPPSolver R) ∧ ¬ Nonempty (ClockedDetSearchSolver R)) := by
  let enumBPP : Nat → Word → Bool := fun e x =>
    let p1 := Nat.unpair e
    let pR := Nat.unpair p1.1
    let pR2 := Nat.unpair pR.2
    let pV := Nat.unpair p1.2
    let pV2 := Nat.unpair pV.2
    match (Encodable.decode pR.1 : Option BinaryMachine.Program),
        (Encodable.decode pV.1 : Option BinaryMachine.Program) with
    | some progR, some progV =>
        let m := ((evalTransducer progR (List.replicate x.length false)
          (pR2.1 * (x.length + 1) ^ pR2.2)).getD []).length
        let hits := ((wordsOfLen m).filter fun r =>
          (evalTransducer progV (pairWord x r)
            (pV2.1 * ((pairWord x r).length + 1) ^ pV2.2)).getD [] == [true]).length
        decide (2 * 2 ^ m ≤ 3 * hits)
    | _, _ => false
  have hnot : ∃ L : Word → Bool, ¬ Nonempty (ClockedPromiseBPPVerifier (promiseOfBool L)) := by
    apply PNP.ClockedClassRefutationAndKernelCore.exists_not_in_countable_class
      (𝒞 := fun L => Nonempty (ClockedPromiseBPPVerifier (promiseOfBool L)))
    refine ⟨enumBPP, fun L ⟨V⟩ => ?_⟩
    obtain ⟨wR⟩ := V.randLen_unary
    obtain ⟨wV⟩ := V.ver_poly
    let e := Nat.pair
      (Nat.pair (Encodable.encode wR.prog) (Nat.pair wR.coeff wR.deg))
      (Nat.pair (Encodable.encode wV.prog) (Nat.pair wV.coeff wV.deg))
    refine ⟨e, fun x => ?_⟩
    have hm_eq : ((evalTransducer wR.prog (List.replicate x.length false)
        (wR.coeff * (x.length + 1) ^ wR.deg)).getD []).length = V.randLen x.length := by
      have hsp := wR.spec (List.replicate x.length false)
      simp only [List.length_replicate] at hsp
      rw [hsp]
      simp
    have hv_eq : ∀ r : Word,
        ((evalTransducer wV.prog (pairWord x r)
          (wV.coeff * ((pairWord x r).length + 1) ^ wV.deg)).getD [] == [true]) = V.ver x r := by
      intro r
      have hsp := wV.spec (pairWord x r)
      simp only [fstWord_pairWord, sndWord_pairWord] at hsp
      rw [hsp]
      cases V.ver x r <;> rfl
    have henum_eq : enumBPP e x =
        decide (2 * 2 ^ V.randLen x.length ≤
          3 * ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) := by
      dsimp only [enumBPP, e]
      simp only [Nat.unpair_pair, Encodable.encodek]
      simp only [hm_eq]
      have hflt := List.filter_congr (l := wordsOfLen (V.randLen x.length)) fun r _ => hv_eq r
      rw [hflt]
    rw [henum_eq]
    cases hLx : L x with
    | false =>
        have hno := V.no_sparse x hLx
        have hpos : 1 ≤ 2 ^ V.randLen x.length := Nat.one_le_two_pow
        exact (decide_eq_false (by omega)).symm
    | true =>
        exact (decide_eq_true (V.yes_dense x hLx)).symm
  obtain ⟨L, hL⟩ := hnot
  have hNoDec : ¬ Nonempty (ClockedPromisePDecider (promiseOfBool L)) := by
    rintro ⟨D⟩
    refine hL ⟨⟨fun _ => 0, 0, 0, fun _ => Nat.zero_le _, bmPolyTimeFn_const [],
      fun x _ => D.dec x, ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
    · exact bmPolyTimeFn_comp ((bmDecidableInP_iff_bmPolyTimeBool D.dec).mp D.dec_poly) bmPolyTimeFn_fst
    · simp [wordsOfLen, (D.correct x).1 hx]
    · simp [wordsOfLen, (D.correct x).2 hx]
  have hNoPs : ¬ Nonempty (ClockedPsBPPSolver (promiseProblemSearchRel (promiseOfBool L))) := by
    rintro ⟨A⟩
    refine hL ⟨⟨A.randLen, A.polyC, A.polyK, A.randLen_le, A.randLen_unary,
      fun x r => A.run x r == [true], ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
    · exact (bmPolyTimeFn_eq A.run_poly (bmPolyTimeFn_const [true])).of_eq fun _ => rfl
    · obtain ⟨y, hy_rel, _, hy_maj⟩ := A.canonical x (Or.inl hx)
      rw [hy_rel.1 hx] at hy_maj
      have hflt : (wordsOfLen (A.randLen x.length)).filter (fun r => A.run x r == [true]) =
          (wordsOfLen (A.randLen x.length)).filter (fun r => decide (A.run x r = [true])) :=
        List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by simp)
      rw [hflt]
      exact hy_maj
    · obtain ⟨y, hy_rel, _, hy_maj⟩ := A.canonical x (Or.inr hx)
      rw [hy_rel.2 hx] at hy_maj
      let p : Word → Bool := fun r => A.run x r == [true]
      set k := A.randLen x.length
      set hitsF := ((wordsOfLen k).filter (fun r => decide (A.run x r = [false]))).length
      set hitsNot := ((wordsOfLen k).filter (fun y => !p y)).length
      set hitsT := ((wordsOfLen k).filter p).length
      have hsub : hitsF ≤ hitsNot := by
        refine filter_length_le_imp_ggr _ _ _ fun r _ hr => ?_
        have h0 : A.run x r = [false] := of_decide_eq_true hr
        simp [p, h0]
      have hpart : hitsNot + hitsT = 2 ^ k := by
        simpa [hitsNot, hitsT, wordsOfLen_length] using filter_add_not_length_ggr (wordsOfLen k) p
      have hmaj' : 2 * 2 ^ k ≤ 3 * hitsF := hy_maj
      change 3 * hitsT ≤ 2 ^ k
      omega
  have hNoDet : ¬ Nonempty (ClockedDetSearchSolver (promiseProblemSearchRel (promiseOfBool L))) := by
    rintro ⟨S⟩
    refine hNoPs ⟨clockedVerifierToPsBPP ⟨fun _ => 0, 0, 0, fun _ => Nat.zero_le _,
      bmPolyTimeFn_const [], fun x _ => match S.solve x with | true :: _ => true | _ => false,
      ?_, fun x hx => ?_, fun x hx => ?_⟩⟩
    · exact (bmPolyTimeFn_eq (bmPolyTimeFn_comp bmPolyTimeFn_headBit
        (bmPolyTimeFn_comp S.solve_poly bmPolyTimeFn_fst)) (bmPolyTimeFn_const [true])).of_eq fun z => by
        dsimp only [Function.comp_def]
        cases S.solve (fstWord z) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
    · have hrel := S.sound x (Or.inl hx)
      simp [wordsOfLen, hrel.1 hx]
    · have hrel := S.sound x (Or.inr hx)
      simp [wordsOfLen, hrel.2 hx]
  refine ⟨⟨promiseOfBool L, fun x => ?_, hL, hNoDec⟩,
    ⟨promiseProblemSearchRel (promiseOfBool L), fun x => ?_, hNoPs, hNoDet⟩⟩
  · cases hLx : L x with | false => exact Or.inr hLx | true => exact Or.inl hLx
  · cases hLx : L x with | false => exact Or.inr hLx | true => exact Or.inl hLx

end ClockedGGR13

end PNP.ClockedGW02AndGGR13DerandRepair

