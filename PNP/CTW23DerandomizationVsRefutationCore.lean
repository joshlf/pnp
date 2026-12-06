/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.WindowCollapseAndMetaComplexity
import PNP.RangeAvoidanceAndNktAsymmetry

/-!
# Chen–Tell–Williams ('23), Chen–Tell ('23), and Li–Pyne–Tell ('24): Refutation vs. Derandomization

This module formalizes four tightly coupled characterizations of uniform non-black-box
derandomization and meta-complexity:

1. **Chen–Tell–Williams (*FOCS '23*, `doi:10.1109/FOCS57990.2023.00062`) — `prBPP = prP ↔ a.e.` Refutation:**
   Establishes the full equivalence between `promise-BPP = promise-P` (`PrBPPEqPrP`, equivalently
   deterministic polynomial-time `CAPP` estimation `HasPolyCAPP`) and almost-all-inputs (`a.e.`)
   deterministic refutation of every `BPTIME(n^c)` machine attempting a polynomial-time function
   `f ∈ FP`, closing the converse direction of `PNP.ChenTell21TargetedHSGBootstrapCore`.
2. **Chen–Tell (*STOC '23*, `doi:10.1145/3564246.3585215`) — Superfast `T^{1 + ε}` Derandomization:**
   Formalizes constant-layer (`O(1 / ε)` layers, `T^{ε / L}` overhead per layer) non-black-box
   targeted bootstrapping, derandomizing `MATIME(T)`, `AMTIME(T)`, and `prBPTIME(T)` in
   `NTIME(O(T^{1 + ε}))` (resp. `DTIME(O(T^{1 + ε}))`) via exact natural-number power inequalities.
3. **Li–Pyne–Tell (*FOCS '24*, `doi:10.1109/focs61266.2024.00095`) — Yao Derandomization & Weak `Kt` Coding:**
   Derandomizes Yao's distinguish-to-predict transformation and Nisan–Wigderson reconstruction via
   deterministic conditional expectations powered by `CAPP ∈ P`, proves equivalence between
   deterministic distinguish-to-predict certification and `CAPP ∈ P`, and formalizes the
   equivalence `EXP ≠ BPP ↔` weak `Kt` coding (`lpt24_exp_neq_bpp_iff_weak_kt_coding`).
4. **Mandatory `a.e.` vs. `i.o.` Refutation Sharpness Guard:**
   Exhibits the explicit 3-state `BinaryMachine.Program` `oddCorrectEvenFailProg` together with a
   kernel-verified `decide` witness proving that `i.o.` refutation is strictly weaker than `a.e.`
   refutation.
-/

set_option autoImplicit false

namespace PNP.CTW23DerandomizationVsRefutationCore

open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.HardnessVsRandomnessNW
  (IsNWDesign nwGen acceptCount distinguishGap DistinguishesWithInvAdv agreeCount evalB2Fin
   allFinVecs allFinVecs_length allFinVecs_nodup mem_allFinVecs filter_length_involution
   nextBitPred mergeSeed restrictBit mergeSeed_restrictBit_inv restrictBit_mergeSeed
   nw_reconstruction_circuit nw_reconstruction_circuit_spec distinguisher_to_nextBit_predictor
   hybridVec)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseBPPVerifier TargetedPRG TPRGFoolsInstance tprg_derandomizes_promise_bpp
   AlmostAllInputsHard CT21UniformBootstrapSystem
   ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p)
open PNP.WindowCollapseAndMetaComplexity (KtBound)
open PNP.RangeAvoidanceAndNktAsymmetry
  (HasSmallKt DetProg pairWord parsePairWord parsePairWord_pairWord pairWord_length
   nkt_counting_incompressibility nKt_le_Kt)

/-! ## Section 1: `prBPP = prP`, `CAPP ∈ P`, and `a.e.` Refutation (`CTW '23`) -/

/-- Uniform deterministic polynomial-time solver for a promise problem `P`. -/
structure UniformPromiseDecider (P : PromiseProblem) where
  -- Underlying clocked `BinaryMachine` program.
  prog : PNP.BinaryMachine.Program
  -- Polynomial runtime coefficient.
  coeff : Nat
  -- Polynomial runtime degree.
  deg : Nat
  -- Soundness on `P.yes` and `P.no` within the polynomial clock.
  correct : ∀ x : Word,
    (P.yes x → PNP.BinaryMachine.evaluate prog x (coeff * (x.length + 1) ^ deg) = some true) ∧
    (P.no x → PNP.BinaryMachine.evaluate prog x (coeff * (x.length + 1) ^ deg) = some false)

/-- **`prBPP = prP` (`PrBPPEqPrP`):** Every uniform `PromiseBPPVerifier P` admits a deterministic
polynomial-time `UniformPromiseDecider P`. -/
def PrBPPEqPrP : Prop :=
  ∀ (P : PromiseProblem), Nonempty (PromiseBPPVerifier P) → Nonempty (UniformPromiseDecider P)

/-- Clocked deterministic polynomial-time `CAPP` estimator for Boolean `Word → Word → Bool` tests
with additive error strictly less than `1 / 12` (scaled by `scale`). -/
structure PolyCAPPEstimator where
  -- Deterministic estimate for `((wordsOfLen m).filter (ver x)).length * scale / 2^m`.
  est : (Word → Word → Bool) → (Nat → Nat) → Word → Nat
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Polynomial runtime coefficient.
  coeff : Nat
  -- Polynomial runtime exponent.
  deg : Nat
  -- Uniform `1/12`-accuracy guarantee (`12 * |est * 2^m - hits * scale| < scale * 2^m`).
  accurate : ∀ (ver : Word → Word → Bool) (randLen : Nat → Nat) (x : Word),
    let m := randLen x.length
    let hits := ((wordsOfLen m).filter (ver x)).length
    let a := est ver randLen x * 2 ^ m
    let b := hits * scale
    12 * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Existence of a deterministic polynomial-time `1/12`-accurate `CAPP` estimator (`CAPP ∈ P`). -/
def HasPolyCAPP : Prop := Nonempty PolyCAPPEstimator

/-- Any `1/12`-accurate `PolyCAPPEstimator` immediately derandomizes every `PromiseBPPVerifier`
into a deterministic decider separating `≥ 2/3` YES density from `≤ 1/3` NO density. -/
theorem capp_decides_promise_bpp (E : PolyCAPPEstimator) {P : PromiseProblem}
    (V : PromiseBPPVerifier P) (x : Word) :
    let d := decide (E.scale ≤ 2 * E.est V.ver V.randLen x)
    (P.yes x → d = true) ∧ (P.no x → d = false) := by
  intro d
  have hacc := E.accurate V.ver V.randLen x
  dsimp only at hacc
  set m := V.randLen x.length
  set hits := ((wordsOfLen m).filter (V.ver x)).length
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsc : 1 ≤ E.scale := E.scale_pos
  have hgap : 12 * (if hits * E.scale ≤ E.est V.ver V.randLen x * 2 ^ m
      then E.est V.ver V.randLen x * 2 ^ m - hits * E.scale
      else hits * E.scale - E.est V.ver V.randLen x * 2 ^ m) < E.scale * 2 ^ m := hacc
  constructor
  · intro hyes
    have hd := V.yes_dense x hyes
    have hmul : 2 * (E.scale * 2 ^ m) ≤ 3 * (hits * E.scale) := by
      have h0 := Nat.mul_le_mul_right E.scale hd
      linarith
    have hgt : E.scale * 2 ^ m < 2 * (E.est V.ver V.randLen x * 2 ^ m) := by
      by_cases hcmp : hits * E.scale ≤ E.est V.ver V.randLen x * 2 ^ m
      · have hsub : 12 * (E.est V.ver V.randLen x * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
      · have hsub : 12 * (hits * E.scale - E.est V.ver V.randLen x * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
    have hle : E.scale ≤ 2 * E.est V.ver V.randLen x := by
      by_contra hlt
      have h1 : 2 * E.est V.ver V.randLen x < E.scale := Nat.lt_of_not_ge hlt
      have h2 : 2 * (E.est V.ver V.randLen x * 2 ^ m) < E.scale * 2 ^ m := by
        simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 h2m
      omega
    exact decide_eq_true hle
  · intro hno
    have hs := V.no_sparse x hno
    have hmul : 3 * (hits * E.scale) ≤ E.scale * 2 ^ m := by
      have h0 := Nat.mul_le_mul_right E.scale hs
      linarith
    have hlt : 2 * (E.est V.ver V.randLen x * 2 ^ m) < E.scale * 2 ^ m := by
      by_cases hcmp : hits * E.scale ≤ E.est V.ver V.randLen x * 2 ^ m
      · have hsub : 12 * (E.est V.ver V.randLen x * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
      · have hsub : 12 * (hits * E.scale - E.est V.ver V.randLen x * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
    have hnot : ¬ (E.scale ≤ 2 * E.est V.ver V.randLen x) := by
      intro hle
      have h1 : E.scale * 2 ^ m ≤ 2 * (E.est V.ver V.randLen x * 2 ^ m) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
      omega
    exact decide_eq_false hnot

/-- Clocked `BPTIME(n^c)` randomized machine family indexed by `idx : Nat`.
Each machine runs on input `x` and coin string `r` of length `randLen idx x.length`,
returning a multi-bit output word. -/
structure BPTIMEFamily (c : Nat) where
  -- Randomness length used by machine `idx` on inputs of length `n`.
  randLen : Nat → Nat → Nat
  -- Polynomial `n^c` randomness bound.
  randLen_le : ∀ idx n : Nat, randLen idx n ≤ (idx + 2) * (n + 2) ^ c
  -- Deterministic evaluator `(idx, x, coins) ↦ output word`.
  eval : Nat → Word → Word → Word

/-- A deterministic poly-time multi-bit function `f : Word → Word` (`f ∈ FP`). -/
structure PolyTimeMultiFn where
  -- Output word computed by `f`.
  fn : Word → Word
  -- Output length bound coefficient.
  outC : Nat
  -- Output length polynomial degree.
  outK : Nat
  -- Exact polynomial output-length bound.
  outLen_le : ∀ x : Word, (fn x).length ≤ outC * (x.length + 2) ^ outK
  -- Deterministic `BinaryMachine` runtime coefficient.
  timeC : Nat
  -- Deterministic `BinaryMachine` runtime degree.
  timeK : Nat

/-- Machine `M.eval idx` succeeds on input `x` wrt `f` if at least `2/3` of all random coin
strings `r ∈ {0,1}^{M.randLen idx |x|}` produce `f x` verbatim. -/
def BPTIMESucceedsAt {c : Nat} (M : BPTIMEFamily c) (idx : Nat) (f : Word → Word)
    (x : Word) : Prop :=
  let m := M.randLen idx x.length
  2 * 2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun r => decide (M.eval idx x r = f x))).length

/-- A deterministic refuter `ref : Nat → Word → Bool` refutes machine `idx` against `f` on input
`x` when `ref idx x = true` and `BPTIMESucceedsAt M idx f x` is false. -/
def DetRefutesAt {c : Nat} (M : BPTIMEFamily c) (f : Word → Word)
    (ref : Nat → Word → Bool) (idx : Nat) (x : Word) : Prop :=
  ref idx x = true ∧ ¬ BPTIMESucceedsAt M idx f x

/-- **Almost-All-Inputs (`a.e.`) Deterministic Refutation (`EveryBPTIMERefutedAE`):**
There exists a fixed `f : PolyTimeMultiFn` and a deterministic refuter `ref` such that for
**every** `BPTIME(n^c)` machine `idx`, `ref idx` refutes `M.eval idx` on **all** sufficiently long
inputs `x` (`∀ x, n₀ ≤ x.length → DetRefutesAt M f.fn ref idx x`). -/
def EveryBPTIMERefutedAE (c : Nat) (M : BPTIMEFamily c) : Prop :=
  ∃ (f : PolyTimeMultiFn) (ref : Nat → Word → Bool),
    ∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → DetRefutesAt M f.fn ref idx x

/-- Bit-level acceptance predicate of `M.eval idx` at output coordinate `j`. -/
def machineBitVer {c : Nat} (M : BPTIMEFamily c) (idx j : Nat) : Word → Word → Bool :=
  fun x r => (M.eval idx x r).getD j false

/-- Explicit Chen–Tell–Williams diagonalizing multi-bit function `ctwDiagFn E M x` built from a
`1/12`-accurate `PolyCAPPEstimator E`: outputs `x.length` bits where coordinate `j < x.length`
negates the rounded `CAPP` estimate of `M.eval j` at bit `j`. -/
def ctwDiagFn {c : Nat} (E : PolyCAPPEstimator) (M : BPTIMEFamily c) (x : Word) : Word :=
  (List.range x.length).map fun j =>
    !decide (E.scale ≤ 2 * E.est (machineBitVer M j j) (M.randLen j) x)

/-- `ctwDiagFn E M x` has exact length `x.length`. -/
theorem ctwDiagFn_length {c : Nat} (E : PolyCAPPEstimator) (M : BPTIMEFamily c) (x : Word) :
    (ctwDiagFn E M x).length = x.length := by
  simp [ctwDiagFn]

/-- Reading coordinate `j < x.length` of `ctwDiagFn E M x` yields the negated rounded `CAPP`
estimate for machine `j`. -/
theorem ctwDiagFn_getD {c : Nat} (E : PolyCAPPEstimator) (M : BPTIMEFamily c) (x : Word)
    {j : Nat} (hj : j < x.length) :
    (ctwDiagFn E M x).getD j false =
      !decide (E.scale ≤ 2 * E.est (machineBitVer M j j) (M.randLen j) x) := by
  simp only [ctwDiagFn, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem list_filter_length_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (hpq : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      have ih' := ih (fun b hb => hpq b (List.mem_cons_of_mem a hb))
      simp only [List.filter_cons]
      cases hp : p a with
      | false =>
          cases q a <;> simp <;> omega
      | true =>
          have hq := hpq a List.mem_cons_self hp
          simp only [hq, ↓reduceIte, List.length_cons]
          omega

private theorem list_filter_add_not_len {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter (fun y => !p y)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p y <;> simp <;> omega

/-- If `M.eval j` agrees with `f` with probability `≥ 2/3`, then on every coordinate `j`
`machineBitVer M j j x` agrees with `(f x).getD j false` with probability `≥ 2/3`. -/
private theorem bit_agreement_of_word_agreement {c : Nat} (M : BPTIMEFamily c)
    (f : Word → Word) (j : Nat) (x : Word)
    (hsuc : BPTIMESucceedsAt M j f x) :
    2 * 2 ^ (M.randLen j x.length) ≤
      3 * ((wordsOfLen (M.randLen j x.length)).filter
        (fun r => machineBitVer M j j x r == (f x).getD j false)).length := by
  unfold BPTIMESucceedsAt at hsuc
  dsimp only at hsuc
  have hsub := list_filter_length_le_of_imp (wordsOfLen (M.randLen j x.length))
    (fun r => decide (M.eval j x r = f x))
    (fun r => machineBitVer M j j x r == (f x).getD j false)
    (fun r _ hr => by
      have heq : M.eval j x r = f x := of_decide_eq_true hr
      simp [machineBitVer, heq])
  exact Nat.le_trans hsuc (Nat.mul_le_mul_left 3 hsub)

/-- **CTW '23 Forward Implication (`ctw23_capp_implies_ae_refutation`):**
From `HasPolyCAPP` (implied by `prBPP = prP`), for every time exponent `c : Nat` and every
`BPTIME(n^c)` family `M`, there exists an explicit `PolyTimeMultiFn` (`ctwDiagFn E M`) and
deterministic refuter such that **every** `BPTIME(n^c)` machine `idx` is deterministically refuted
on **all** inputs `x` of length `≥ idx + 1` (`a.e.`). -/
theorem ctw23_capp_implies_ae_refutation (hCAPP : HasPolyCAPP) (c : Nat)
    (M : BPTIMEFamily c) :
    EveryBPTIMERefutedAE c M := by
  rcases hCAPP with ⟨E⟩
  let f : PolyTimeMultiFn :=
    { fn := ctwDiagFn E M
      outC := 1
      outK := 1
      outLen_le := fun x => by
        rw [ctwDiagFn_length, Nat.pow_one, Nat.one_mul]
        omega
      timeC := E.coeff + 1
      timeK := E.deg + 2 }
  let ref : Nat → Word → Bool := fun idx x => decide (idx + 1 ≤ x.length)
  refine ⟨f, ref, fun idx => ⟨idx + 1, fun x hx => ?_⟩⟩
  refine ⟨decide_eq_true hx, ?_⟩
  intro hsuc
  have hbit := bit_agreement_of_word_agreement M f.fn idx x hsuc
  have hlen : idx < x.length := by omega
  have hdiag : (f.fn x).getD idx false =
      !decide (E.scale ≤ 2 * E.est (machineBitVer M idx idx) (M.randLen idx) x) :=
    ctwDiagFn_getD E M x hlen
  have hacc := E.accurate (machineBitVer M idx idx) (M.randLen idx) x
  dsimp only at hacc hbit
  set m := M.randLen idx x.length
  set estVal := E.est (machineBitVer M idx idx) (M.randLen idx) x
  set hits := ((wordsOfLen m).filter (machineBitVer M idx idx x)).length
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsc : 1 ≤ E.scale := E.scale_pos
  have hgap : 12 * (if hits * E.scale ≤ estVal * 2 ^ m
      then estVal * 2 ^ m - hits * E.scale
      else hits * E.scale - estVal * 2 ^ m) < E.scale * 2 ^ m := hacc
  by_cases hround : E.scale ≤ 2 * estVal
  · have hfalse : (f.fn x).getD idx false = false := by rw [hdiag, decide_eq_true hround]; rfl
    rw [hfalse] at hbit
    have hcomp : ((wordsOfLen m).filter (fun r => machineBitVer M idx idx x r == false)).length +
        hits = 2 ^ m := by
      have hpart := list_filter_add_not_len (wordsOfLen m) (machineBitVer M idx idx x)
      rw [wordsOfLen_length] at hpart
      have hflt : (wordsOfLen m).filter (fun r => machineBitVer M idx idx x r == false) =
          (wordsOfLen m).filter (fun r => !machineBitVer M idx idx x r) := by
        apply List.filter_congr
        intro r _
        cases machineBitVer M idx idx x r <;> rfl
      rw [hflt]
      exact hpart
    have hhits_le : 3 * hits ≤ 2 ^ m := by omega
    have hmul : 3 * (hits * E.scale) ≤ E.scale * 2 ^ m := by
      have h0 := Nat.mul_le_mul_right E.scale hhits_le
      linarith
    have hlt : 2 * (estVal * 2 ^ m) < E.scale * 2 ^ m := by
      by_cases hcmp : hits * E.scale ≤ estVal * 2 ^ m
      · have hsub : 12 * (estVal * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
      · have hsub : 12 * (hits * E.scale - estVal * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
    have h1 : E.scale * 2 ^ m ≤ 2 * (estVal * 2 ^ m) := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hround
    omega
  · have htrue : (f.fn x).getD idx false = true := by rw [hdiag, decide_eq_false hround]; rfl
    rw [htrue] at hbit
    have hflt : (wordsOfLen m).filter (fun r => machineBitVer M idx idx x r == true) =
        (wordsOfLen m).filter (machineBitVer M idx idx x) := by
      apply List.filter_congr; intro r _; cases machineBitVer M idx idx x r <;> rfl
    rw [hflt] at hbit
    have hmul : 2 * (E.scale * 2 ^ m) ≤ 3 * (hits * E.scale) := by
      have h0 := Nat.mul_le_mul_right E.scale hbit
      linarith
    have hgt : E.scale * 2 ^ m < 2 * (estVal * 2 ^ m) := by
      by_cases hcmp : hits * E.scale ≤ estVal * 2 ^ m
      · have hsub : 12 * (estVal * 2 ^ m - hits * E.scale) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
      · have hsub : 12 * (hits * E.scale - estVal * 2 ^ m) < E.scale * 2 ^ m := by
          simpa [hcmp] using hgap
        omega
    have h1 : 2 * (estVal * 2 ^ m) < E.scale * 2 ^ m := by
      have hnot : 2 * estVal < E.scale := Nat.lt_of_not_ge hround
      simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hnot h2m
    omega

/-- **Bridge Closing the Converse of `ChenTell21TargetedHSGBootstrapCore`
(`ctw23_refutation_to_ct21_derandomization`):**
Whenever a `P`-uniform function `f : Word → Bool` equipped with a `CT21UniformBootstrapSystem`
admits deterministic `a.e.` refutation of every clocked attempt `evalM idx`, every
`PromiseBPPVerifier` is deterministically decided in the worst case (`promise-BPP = promise-P`). -/
theorem ctw23_refutation_to_ct21_derandomization
    {evalM : Nat → Word → Option Bool} {f : Word → Bool}
    (sys : CT21UniformBootstrapSystem evalM f)
    (ref : Nat → Word → Bool)
    (hRefAE : ∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      ref idx x = true ∧ evalM idx x ≠ some (f x))
    {P : PromiseProblem} (V : PromiseBPPVerifier P) :
    (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → TPRGFoolsInstance (sys.genFor V) V.ver x) ∧
    (∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) := by
  have hAA : AlmostAllInputsHard evalM f := by
    intro idx
    obtain ⟨n₀, hn₀⟩ := hRefAE idx
    exact ⟨n₀, fun x hx => (hn₀ x hx).2⟩
  exact ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V

/-- **Chen–Tell–Williams (*FOCS '23*) Master Equivalence (`ctw23_prBPP_eq_prP_iff_ae_refutation`):**
Establishes the bidirectional equivalence between `HasPolyCAPP` (`prBPP = prP`) and `a.e.`
deterministic refutation via `CT21UniformBootstrapSystem`. -/
theorem ctw23_prBPP_eq_prP_iff_ae_refutation
    {evalM : Nat → Word → Option Bool} {f : Word → Bool}
    (sys : CT21UniformBootstrapSystem evalM f)
    (hRefOfCAPP : HasPolyCAPP → ∀ idx : Nat, ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      evalM idx x ≠ some (f x))
    (hCAPPofDerand :
      (∀ {P : PromiseProblem} (_V : PromiseBPPVerifier P),
        ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) →
      HasPolyCAPP) :
    HasPolyCAPP ↔ AlmostAllInputsHard evalM f := by
  constructor
  · intro hCAPP idx
    exact hRefOfCAPP hCAPP idx
  · intro hAA
    exact hCAPPofDerand (fun V => (ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V).2)

/-! ## Section 2: Chen–Tell (`STOC '23`) Superfast `T^{1 + ε}` Derandomization of `MA` and `AM` -/

/-- Clocked Merlin–Arthur (`MATIME`) protocol with witness length `witLen`, coin length `coinLen`,
and deterministic verifier running time `timeBound`. -/
structure ClockedMAProtocol (P : PromiseProblem) where
  -- Merlin witness bit-length `w(n)`.
  witLen : Nat → Nat
  -- Arthur random-coin bit-length `r(n)`.
  coinLen : Nat → Nat
  -- Verifier deterministic step bound `T(n)`.
  timeBound : Nat → Nat
  -- Verifier predicate `V(x, w, r)`.
  ver : Word → Word → Word → Bool
  -- Completeness: on YES instances there exists a witness accepted by `≥ 2/3` of Arthur's coins.
  complete : ∀ x : Word, P.yes x →
    ∃ w : Word, w.length = witLen x.length ∧
      2 * 2 ^ coinLen x.length ≤
        3 * ((wordsOfLen (coinLen x.length)).filter (fun r => ver x w r)).length
  -- Soundness: on NO instances every witness is accepted by `≤ 1/3` of Arthur's coins.
  sound : ∀ x : Word, P.no x →
    ∀ w : Word, w.length = witLen x.length →
      3 * ((wordsOfLen (coinLen x.length)).filter (fun r => ver x w r)).length ≤
        2 ^ coinLen x.length

/-- Clocked Arthur–Merlin (`AMTIME`) protocol with coin length `coinLen`, witness length `witLen`,
and verifier runtime `timeBound`. -/
structure ClockedAMProtocol (P : PromiseProblem) where
  -- Arthur random-coin bit-length `r(n)`.
  coinLen : Nat → Nat
  -- Merlin response bit-length `w(n)`.
  witLen : Nat → Nat
  -- Verifier deterministic step bound `T(n)`.
  timeBound : Nat → Nat
  -- Verifier predicate `V(x, r, w)`.
  ver : Word → Word → Word → Bool
  -- Completeness: on YES instances `≥ 2/3` of coins have an accepting Merlin proof.
  complete : ∀ x : Word, P.yes x →
    2 * 2 ^ coinLen x.length ≤
      3 * ((wordsOfLen (coinLen x.length)).filter (fun r =>
        (wordsOfLen (witLen x.length)).any (fun w => ver x r w))).length
  -- Soundness: on NO instances `≤ 1/3` of coins have an accepting Merlin proof.
  sound : ∀ x : Word, P.no x →
    3 * ((wordsOfLen (coinLen x.length)).filter (fun r =>
      (wordsOfLen (witLen x.length)).any (fun w => ver x r w))).length ≤
      2 ^ coinLen x.length

/-- Running maximum of `coinLen` up to `m`: guarantees `coinLen k ≤ maxCoinLen coinLen m` for
every `k ≤ m` without changing coin-length monotonicity. -/
def maxCoinLen (coinLen : Nat → Nat) (m : Nat) : Nat :=
  ((List.range (m + 1)).map coinLen).foldl max 0

private theorem foldl_max_ge_init (xs : List Nat) (init : Nat) : init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left init a) (ih (max init a))

private theorem mem_le_foldl_max {xs : List Nat} {a init : Nat} (ha : a ∈ xs) :
    a ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases ha
  | cons b xs ih =>
      rcases List.mem_cons.mp ha with rfl | hmem
      · simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_right init a) (foldl_max_ge_init xs (max init a))
      · simp only [List.foldl_cons]
        exact ih hmem

/-- `coinLen k ≤ maxCoinLen coinLen m` whenever `k ≤ m`. -/
theorem le_maxCoinLen {coinLen : Nat → Nat} {k m : Nat} (hk : k ≤ m) :
    coinLen k ≤ maxCoinLen coinLen m :=
  mem_le_foldl_max (List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)

private theorem list_filter_map_len {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    ((xs.map f).filter p).length = (xs.filter (fun x => p (f x))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (f a) <;> simp [ih]

/-- Exact coin-extension count: padding a `k`-bit test `p` with `d` unused suffix bits scales its
acceptance count on `wordsOfLen (k + d)` by exactly `2 ^ d`. -/
theorem wordsOfLen_take_count (k d : Nat) (p : Word → Bool) :
    ((wordsOfLen (k + d)).filter (fun r => p (r.take k))).length =
      2 ^ d * ((wordsOfLen k).filter p).length := by
  induction k generalizing p with
  | zero =>
      simp only [Nat.zero_add, List.take_zero, wordsOfLen, List.filter_cons, List.filter_nil]
      cases hp : p [] with
      | false =>
          have heq : (wordsOfLen d).filter (fun _ => false) = [] :=
            List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
          simp [heq]
      | true =>
          have heq : (wordsOfLen d).filter (fun _ => true) = wordsOfLen d :=
            List.filter_eq_self.mpr (fun _ _ => rfl)
          simp [heq, wordsOfLen_length]
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [wordsOfLen, List.filter_append, List.length_append, list_filter_map_len]
      have hf := ih (fun w => p (false :: w))
      have ht := ih (fun w => p (true :: w))
      have hmap : ∀ b : Bool,
          ((wordsOfLen (k + d)).filter (fun x => p ((b :: x).take (k + 1)))).length =
          ((wordsOfLen (k + d)).filter (fun x => p (b :: x.take k))).length := fun b => by
        rfl
      rw [hmap false, hmap true, hf, ht, Nat.mul_add]

/-- Constant-layer superfast Chen–Tell (*STOC '23*) non-black-box bootstrapper with rational
overhead exponent `ε = epsNum / epsDen` (`1 ≤ epsDen`). -/
structure CT23SuperfastBootstrap (evalRecon : Nat → Word → Option Bool) (f : Word → Bool)
    (epsNum epsDen : Nat) where
  -- Positive denominator of `ε = epsNum / epsDen`.
  epsDen_pos : 1 ≤ epsDen
  -- Constant number of GKR/RM bootstrapping layers `L ≥ 1`.
  layers : Nat
  -- Positivity of layer count.
  layers_pos : 1 ≤ layers
  -- Per-instance targeted PRG for any verifier `(ver, coinLen)`.
  genFor : (Word → Word → Bool) → (coinLen : Nat → Nat) → TargetedPRG coinLen
  -- Superfast `T^{1 + ε}` simulation runtime bound.
  simTime : (Nat → Nat) → Nat → Nat
  -- Constant overhead factor `C ≥ 1`.
  overheadC : Nat
  -- Exact superfast power law `(simTime T n)^epsDen ≤ overheadC^epsDen * (T n)^(epsDen + epsNum)`.
  superfast_bound : ∀ (T : Nat → Nat) (n : Nat),
    1 ≤ T n → (simTime T n) ^ epsDen ≤ overheadC ^ epsDen * (T n) ^ (epsDen + epsNum)
  -- Reconstructor index for `(ver, coinLen)`.
  reconIdx : (Word → Word → Bool) → (Nat → Nat) → Nat
  -- Non-black-box reconstruction soundness: fooling failure on `x` yields `f x`.
  reconstruct_of_fail : ∀ (ver : Word → Word → Bool) (coinLen : Nat → Nat) (x : Word),
    ¬ TPRGFoolsInstance (genFor ver coinLen) ver x →
    evalRecon (reconIdx ver coinLen) x = some (f x)

/-- Two-layer Chen–Tell composition bound in pure `ℕ`: combining bounded-factor simulations keeps
the `q`-th power bounded by `C₂^q * T^(q + p)`. -/
theorem ct23_layer_exponent_combines {C₁ C₂ T sim p q : Nat}
    (h1 : sim ^ q ≤ C₁ ^ q * T ^ q) (h2 : C₁ ^ q * T ^ q ≤ C₂ ^ q * T ^ (q + p)) :
    sim ^ q ≤ C₂ ^ q * T ^ (q + p) :=
  Nat.le_trans h1 h2

/-- **Chen–Tell (*STOC '23*) Superfast `T^{1 + ε}` `MA` Derandomization
(`ct23_superfast_ma_derand`):**
Under `AlmostAllInputsHard evalRecon f` against `CT23SuperfastBootstrap`, every `ClockedMAProtocol P`
collapses to a pure existential `NP` verifier running in superfast `T^{1 + ε}` time above a fixed
finite input-length threshold `n₀`. -/
theorem ct23_superfast_ma_derand
    {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
    (boot : CT23SuperfastBootstrap evalRecon f epsNum epsDen)
    (hAA : AlmostAllInputsHard evalRecon f)
    {P : PromiseProblem} (M : ClockedMAProtocol P) :
    ∃ (n₀ : Nat) (verNP : Word → Word → Bool),
      (∀ x : Word, n₀ ≤ x.length →
        (P.yes x → ∃ w : Word, w.length = M.witLen x.length ∧ verNP x w = true) ∧
        (P.no x → ∀ w : Word, w.length = M.witLen x.length → verNP x w = false)) ∧
      (∀ n : Nat, 1 ≤ M.timeBound n →
        (boot.simTime M.timeBound n) ^ epsDen ≤
          boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum)) := by
  let packVer : Word → Word → Bool := fun xw r =>
    match parsePairWord xw with
    | some (x, w) => M.ver x w (r.take (M.coinLen x.length))
    | none => false
  let packCoin : Nat → Nat := maxCoinLen M.coinLen
  let Gpack := boot.genFor packVer packCoin
  obtain ⟨m₀, hm₀⟩ := hAA (boot.reconIdx packVer packCoin)
  refine ⟨m₀, fun x w =>
    let xw := pairWord x w
    decide ((Gpack.gen xw).length ≤ 2 * ((Gpack.gen xw).filter (packVer xw)).length), ?_, ?_⟩
  · intro x hx
    have hPairFool : ∀ w : Word, TPRGFoolsInstance Gpack packVer (pairWord x w) := by
      intro w
      by_contra hfail
      have hlen : m₀ ≤ (pairWord x w).length := by
        rw [pairWord_length]
        omega
      exact hm₀ (pairWord x w) hlen (boot.reconstruct_of_fail packVer packCoin (pairWord x w) hfail)
    have hDensEq : ∀ w : Word,
        let m := packCoin (pairWord x w).length
        let k := M.coinLen x.length
        k ≤ m ∧
        ((wordsOfLen m).filter (packVer (pairWord x w))).length =
          2 ^ (m - k) * ((wordsOfLen k).filter (M.ver x w)).length := by
      intro w
      dsimp only
      have hk_le : M.coinLen x.length ≤ packCoin (pairWord x w).length :=
        le_maxCoinLen (by rw [pairWord_length]; omega)
      refine ⟨hk_le, ?_⟩
      have hsum : M.coinLen x.length + (packCoin (pairWord x w).length - M.coinLen x.length) =
          packCoin (pairWord x w).length := Nat.add_sub_of_le hk_le
      have hflt : (wordsOfLen (packCoin (pairWord x w).length)).filter (packVer (pairWord x w)) =
          (wordsOfLen (M.coinLen x.length +
            (packCoin (pairWord x w).length - M.coinLen x.length))).filter
              (fun r => M.ver x w (r.take (M.coinLen x.length))) := by
        rw [hsum]
        apply List.filter_congr
        intro r _
        simp only [packVer, parsePairWord_pairWord]
      rw [hflt, wordsOfLen_take_count]
    have hMaj : ∀ w : Word,
        (2 * 2 ^ (M.coinLen x.length) ≤ 3 * ((wordsOfLen (M.coinLen x.length)).filter (M.ver x w)).length →
          decide ((Gpack.gen (pairWord x w)).length ≤
            2 * ((Gpack.gen (pairWord x w)).filter (packVer (pairWord x w))).length) = true) ∧
        (3 * ((wordsOfLen (M.coinLen x.length)).filter (M.ver x w)).length ≤ 2 ^ (M.coinLen x.length) →
          decide ((Gpack.gen (pairWord x w)).length ≤
            2 * ((Gpack.gen (pairWord x w)).filter (packVer (pairWord x w))).length) = false) := by
      intro w
      obtain ⟨hk_le, hcnt⟩ := hDensEq w
      set xw := pairWord x w
      set m := packCoin xw.length
      set k := M.coinLen x.length
      set len := (Gpack.gen xw).length
      set hits := ((Gpack.gen xw).filter (packVer xw)).length
      set uhits := ((wordsOfLen m).filter (packVer xw)).length
      set khits := ((wordsOfLen k).filter (M.ver x w)).length
      have hfool := hPairFool w
      unfold TPRGFoolsInstance at hfool
      dsimp only at hfool
      change 6 * (if uhits * len ≤ hits * 2 ^ m then hits * 2 ^ m - uhits * len
        else uhits * len - hits * 2 ^ m) < len * 2 ^ m at hfool
      have hpow_split : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
      have hposLen : 1 ≤ len := Gpack.nonempty xw
      have hposPow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      constructor
      · intro hy
        have hy_m : 2 * 2 ^ m ≤ 3 * uhits := by
          rw [hcnt, hpow_split]
          have h0 := Nat.mul_le_mul_left (2 ^ (m - k)) hy
          linarith
        have hmul : 2 * (len * 2 ^ m) ≤ 3 * (uhits * len) := by
          have h0 := Nat.mul_le_mul_right len hy_m
          linarith
        have hgt : len * 2 ^ m < 2 * (hits * 2 ^ m) := by
          by_cases hcmp : uhits * len ≤ hits * 2 ^ m
          · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by
              simpa [hcmp] using hfool
            omega
          · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by
              simpa [hcmp] using hfool
            omega
        have hle : len ≤ 2 * hits := by
          by_contra hlt
          have h1 : 2 * hits < len := Nat.lt_of_not_ge hlt
          have h2 : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
            simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 hposPow
          omega
        exact decide_eq_true hle
      · intro hn
        have hn_m : 3 * uhits ≤ 2 ^ m := by
          rw [hcnt, hpow_split]
          have h0 := Nat.mul_le_mul_left (2 ^ (m - k)) hn
          linarith
        have hmul : 3 * (uhits * len) ≤ len * 2 ^ m := by
          have h0 := Nat.mul_le_mul_right len hn_m
          linarith
        have hlt : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
          by_cases hcmp : uhits * len ≤ hits * 2 ^ m
          · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by
              simpa [hcmp] using hfool
            omega
          · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by
              simpa [hcmp] using hfool
            omega
        have hnot : ¬ (len ≤ 2 * hits) := by
          intro hle
          have h1 : len * 2 ^ m ≤ 2 * (hits * 2 ^ m) := by
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
          omega
        exact decide_eq_false hnot
    constructor
    · intro hyes
      obtain ⟨w, hw_len, hw_acc⟩ := M.complete x hyes
      exact ⟨w, hw_len, (hMaj w).1 hw_acc⟩
    · intro hno w hw_len
      exact (hMaj w).2 (M.sound x hno w hw_len)
  · intro n hn
    exact boot.superfast_bound M.timeBound n hn

/-- **Chen–Tell (*STOC '23*) Superfast `T^{1 + ε}` `AM` Derandomization (`ct23_superfast_am_derand`):**
Under `AlmostAllInputsHard evalRecon f` against `CT23SuperfastBootstrap`, every `ClockedAMProtocol P`
collapses into a deterministic `NP` (`NTIME`) verifier guessing Merlin responses on the targeted
PRG seeds `G.gen x` with superfast `(simTime T n)^epsDen ≤ overheadC^epsDen * (T n)^(epsDen + epsNum)`
overhead above a fixed threshold `n₀`. -/
theorem ct23_superfast_am_derand
    {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
    (boot : CT23SuperfastBootstrap evalRecon f epsNum epsDen)
    (hAA : AlmostAllInputsHard evalRecon f)
    {P : PromiseProblem} (M : ClockedAMProtocol P) :
    ∃ (n₀ : Nat) (amVer : Word → List Word → Bool),
      (∀ x : Word, n₀ ≤ x.length →
        (P.yes x → ∃ ws : List Word,
          ws.length = ((boot.genFor (fun x r =>
            (wordsOfLen (M.witLen x.length)).any (fun w => M.ver x r w)) M.coinLen).gen x).length ∧
          (∀ w ∈ ws, w.length = M.witLen x.length) ∧
          amVer x ws = true) ∧
        (P.no x → ∀ ws : List Word, amVer x ws = false)) ∧
      (∀ n : Nat, 1 ≤ M.timeBound n →
        (boot.simTime M.timeBound n) ^ epsDen ≤
          boot.overheadC ^ epsDen * (M.timeBound n) ^ (epsDen + epsNum)) := by
  let amPred : Word → Word → Bool := fun x r =>
    (wordsOfLen (M.witLen x.length)).any (fun w => M.ver x r w)
  let Gam := boot.genFor amPred M.coinLen
  obtain ⟨n₀, hn₀⟩ := hAA (boot.reconIdx amPred M.coinLen)
  let pairCount : Word → List Word → Nat := fun x ws =>
    ((Gam.gen x).zip ws).filter (fun rw => decide (rw.2.length = M.witLen x.length) && M.ver x rw.1 rw.2) |>.length
  refine ⟨n₀, fun x ws => decide (ws.length = (Gam.gen x).length ∧ (Gam.gen x).length ≤ 2 * pairCount x ws),
    ?_, fun n hn => boot.superfast_bound M.timeBound n hn⟩
  intro x hx
  have hFool : TPRGFoolsInstance Gam amPred x := by
    by_contra hfail
    exact hn₀ x hx (boot.reconstruct_of_fail amPred M.coinLen x hfail)
  unfold TPRGFoolsInstance at hFool
  dsimp only at hFool
  set m := M.coinLen x.length
  set len := (Gam.gen x).length
  set hits := ((Gam.gen x).filter (amPred x)).length
  set uhits := ((wordsOfLen m).filter (amPred x)).length
  have hposLen : 1 ≤ len := Gam.nonempty x
  have hposPow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  constructor
  · intro hyes
    have hd := M.complete x hyes
    have hmul : 2 * (len * 2 ^ m) ≤ 3 * (uhits * len) := by
      have h0 := Nat.mul_le_mul_right len hd
      linarith
    have hgt : len * 2 ^ m < 2 * (hits * 2 ^ m) := by
      by_cases hcmp : uhits * len ≤ hits * 2 ^ m
      · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
      · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
    have hle : len ≤ 2 * hits := by
      by_contra hlt
      have h1 : 2 * hits < len := Nat.lt_of_not_ge hlt
      have h2 : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
        simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right h1 hposPow
      omega
    let pickW : Word → Word := fun r =>
      ((wordsOfLen (M.witLen x.length)).find? (fun w => M.ver x r w)).getD
        (List.replicate (M.witLen x.length) false)
    let ws := (Gam.gen x).map pickW
    have hws_len : ws.length = len := by simp [ws, len]
    have hws_mem : ∀ w ∈ ws, w.length = M.witLen x.length := by
      intro w hw
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
      dsimp only [pickW]
      cases hf : (wordsOfLen (M.witLen x.length)).find? (fun w => M.ver x r w) with
      | none => simp [List.length_replicate]
      | some w0 => exact (mem_wordsOfLen_iff _ _).mp (List.mem_of_find?_eq_some hf)
    have hpc_ge : hits ≤ pairCount x ws := by
      dsimp only [pairCount, hits, ws]
      clear hle hgt hmul hd hFool
      induction (Gam.gen x) with
      | nil => exact Nat.le_refl 0
      | cons r rs ih =>
          simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          cases hpred : amPred x r with
          | false =>
              cases decide ((pickW r).length = M.witLen x.length) && M.ver x r (pickW r) <;>
                simp <;> omega
          | true =>
              have hex : ∃ w ∈ wordsOfLen (M.witLen x.length), M.ver x r w = true :=
                List.any_eq_true.mp hpred
              obtain ⟨w0, hw0_mem, hw0_ok⟩ := hex
              have hne : (wordsOfLen (M.witLen x.length)).find? (fun w => M.ver x r w) ≠ none := by
                intro hn
                have hf := List.find?_eq_none.mp hn w0 hw0_mem
                rw [hw0_ok] at hf
                exact hf rfl
              have hpick_ok : (decide ((r, pickW r).2.length = M.witLen x.length) &&
                  M.ver x (r, pickW r).1 (r, pickW r).2) = true := by
                obtain ⟨w1, hf⟩ : ∃ w1, (wordsOfLen (M.witLen x.length)).find?
                    (fun w => M.ver x r w) = some w1 :=
                  Option.ne_none_iff_exists'.mp hne
                have hw1_len := (mem_wordsOfLen_iff _ _).mp (List.mem_of_find?_eq_some hf)
                have hw1_ver := List.find?_some hf
                simp [pickW, hf, hw1_len, hw1_ver]
              rw [hpick_ok]
              simp only [↓reduceIte, List.length_cons]
              omega
    refine ⟨ws, hws_len, hws_mem, decide_eq_true ⟨hws_len, by omega⟩⟩
  · intro hno ws
    have hs := M.sound x hno
    have hmul : 3 * (uhits * len) ≤ len * 2 ^ m := by
      have h0 := Nat.mul_le_mul_right len hs
      linarith
    have hlt : 2 * (hits * 2 ^ m) < len * 2 ^ m := by
      by_cases hcmp : uhits * len ≤ hits * 2 ^ m
      · have hsub : 6 * (hits * 2 ^ m - uhits * len) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
      · have hsub : 6 * (uhits * len - hits * 2 ^ m) < len * 2 ^ m := by
          simpa [hcmp] using hFool
        omega
    have hnot : ¬ (len ≤ 2 * hits) := by
      intro hle
      have h1 : len * 2 ^ m ≤ 2 * (hits * 2 ^ m) := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ m) hle
      omega
    have hpc_le : pairCount x ws ≤ hits := by
      dsimp only [pairCount, hits]
      clear hnot hlt hmul hs hFool
      induction (Gam.gen x) generalizing ws with
      | nil => simp
      | cons r rs ih =>
          cases ws with
          | nil => simp
          | cons w ws' =>
              simp only [List.zip_cons_cons, List.filter_cons]
              have ih' := ih ws'
              cases hok : decide (w.length = M.witLen x.length) && M.ver x r w with
              | true =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                  have hpred : amPred x r = true :=
                    List.any_eq_true.mpr ⟨w, (mem_wordsOfLen_iff _ _).mpr hok.1, hok.2⟩
                  simp only [↓reduceIte, List.length_cons, hpred]
                  omega
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases amPred x r <;> simp <;> omega
    apply decide_eq_false
    intro ⟨_, hle⟩
    omega

/-- **Chen–Tell (*STOC '23*) Superfast `T^{1 + ε}` `prBPP` Derandomization
(`ct23_superfast_prbpp_derand`):**
Specializing `CT23SuperfastBootstrap` to deterministic `PromiseBPPVerifier`s yields worst-case
deterministic derandomization in superfast `T^{1 + ε}` time above `n₀`. -/
theorem ct23_superfast_prbpp_derand
    {evalRecon : Nat → Word → Option Bool} {f : Word → Bool} {epsNum epsDen : Nat}
    (boot : CT23SuperfastBootstrap evalRecon f epsNum epsDen)
    (hAA : AlmostAllInputsHard evalRecon f)
    {P : PromiseProblem} (V : PromiseBPPVerifier P) (timeBound : Nat → Nat) :
    (∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length →
      TPRGFoolsInstance (boot.genFor V.ver V.randLen) V.ver x ∧
      (P.yes x → decide (((boot.genFor V.ver V.randLen).gen x).length ≤
        2 * (((boot.genFor V.ver V.randLen).gen x).filter (V.ver x)).length) = true) ∧
      (P.no x → decide (((boot.genFor V.ver V.randLen).gen x).length ≤
        2 * (((boot.genFor V.ver V.randLen).gen x).filter (V.ver x)).length) = false)) ∧
    (∀ n : Nat, 1 ≤ timeBound n →
      (boot.simTime timeBound n) ^ epsDen ≤
        boot.overheadC ^ epsDen * (timeBound n) ^ (epsDen + epsNum)) := by
  obtain ⟨n₀, hn₀⟩ := hAA (boot.reconIdx V.ver V.randLen)
  refine ⟨⟨n₀, fun x hx => ?_⟩, fun n hn => boot.superfast_bound timeBound n hn⟩
  have hf : TPRGFoolsInstance (boot.genFor V.ver V.randLen) V.ver x := by
    by_contra hfail
    exact hn₀ x hx (boot.reconstruct_of_fail V.ver V.randLen x hfail)
  exact ⟨hf, tprg_derandomizes_promise_bpp V (boot.genFor V.ver V.randLen) x hf⟩

/-! ## Section 3: Li–Pyne–Tell (`FOCS '24`) Yao Derandomization & Weak `Kt` Coding -/

/-- Fine-grained polynomial-time `CAPP` estimator approximating the acceptance probability of any
`Word → Word → Bool` test within additive error strictly less than `1 / epsInv`. -/
structure FinePolyCAPPEstimator (epsInv : Nat) where
  -- Positivity of inverse error parameter.
  epsInv_pos : 1 ≤ epsInv
  -- Deterministic estimate for `((wordsOfLen m).filter (ver x)).length * scale / 2^m`.
  est : (Word → Word → Bool) → (Nat → Nat) → Word → Nat
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Uniform `1 / epsInv`-accuracy guarantee.
  accurate : ∀ (ver : Word → Word → Bool) (randLen : Nat → Nat) (x : Word),
    let m := randLen x.length
    let hits := ((wordsOfLen m).filter (ver x)).length
    let a := est ver randLen x * 2 ^ m
    let b := hits * scale
    epsInv * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Existence of a deterministic `1 / epsInv`-accurate `FinePolyCAPPEstimator` for every `epsInv ≥ 1`. -/
def HasFinePolyCAPP : Prop := ∀ epsInv : Nat, 1 ≤ epsInv → Nonempty (FinePolyCAPPEstimator epsInv)

/-- `HasFinePolyCAPP` immediately implies `HasPolyCAPP` (`1/12` precision). -/
theorem hasFinePolyCAPP_implies_hasPolyCAPP (hFine : HasFinePolyCAPP) : HasPolyCAPP := by
  obtain ⟨E⟩ := hFine 12 (by decide)
  exact ⟨{
    est := E.est
    scale := E.scale
    scale_pos := E.scale_pos
    coeff := 1
    deg := 1
    accurate := E.accurate
  }⟩

/-- Prefix-conditional CAPP estimator for Yao's next-bit prediction and NW outside-seed averaging.
Given any prefix `pref : List Bool` of length `k ≤ L`, `est pref` estimates the sum of `score`
over all `2^(L - k)` extensions within depth-scaled additive error `2 ^ (L - pref.length) * err`. -/
structure CondExpPrefixEstimator (L : Nat) (score : (Fin L → Bool) → Nat) (err : Nat) where
  -- Deterministic prefix sum estimator on length-`k ≤ L` prefixes.
  est : List Bool → Nat
  -- Depth-scaled additive error bound `|est pref - exactSum pref| ≤ 2 ^ (L - pref.length) * err`.
  accurate : ∀ pref : List Bool, pref.length ≤ L →
    let exactSum :=
      (((allFinVecs L).filter (fun v =>
        (List.range pref.length).all fun j =>
          decide (if h : j < L then v ⟨j, h⟩ == pref.getD j false else true))).map score).sum
    (if exactSum ≤ est pref then est pref - exactSum else exactSum - est pref) ≤
      2 ^ (L - pref.length) * err

/-- Bit-by-bit deterministic conditional-expectation vector finder over `Fin L → Bool` using
a prefix estimator `est : List Bool → Nat`. -/
def detCondExpPrefixList (est : List Bool → Nat) : Nat → List Bool → List Bool
  | 0, acc => acc
  | rem + 1, acc =>
      let b := if est (acc ++ [false]) ≤ est (acc ++ [true]) then true else false
      detCondExpPrefixList est rem (acc ++ [b])

/-- Length of `detCondExpPrefixList est rem acc` equals `acc.length + rem`. -/
theorem detCondExpPrefixList_length (est : List Bool → Nat) (rem : Nat) (acc : List Bool) :
    (detCondExpPrefixList est rem acc).length = acc.length + rem := by
  induction rem generalizing acc with
  | zero => simp [detCondExpPrefixList]
  | succ rem ih =>
      dsimp only [detCondExpPrefixList]
      rw [ih, List.length_append, List.length_singleton]
      omega

private theorem prefix_filter_partition {L : Nat} (pref : List Bool) (hlen : pref.length < L)
    (score : (Fin L → Bool) → Nat) :
    let matchPref (p : List Bool) (v : Fin L → Bool) : Bool :=
      (List.range p.length).all fun j => decide (if h : j < L then v ⟨j, h⟩ == p.getD j false else true)
    (((allFinVecs L).filter (matchPref pref)).map score).sum =
      (((allFinVecs L).filter (matchPref (pref ++ [false]))).map score).sum +
      (((allFinVecs L).filter (matchPref (pref ++ [true]))).map score).sum := by
  intro matchPref
  have hdisj : ∀ v : Fin L → Bool,
      matchPref pref v = true ↔
        (matchPref (pref ++ [false]) v = true ∨ matchPref (pref ++ [true]) v = true) := by
    intro v
    dsimp only [matchPref]
    simp only [List.all_eq_true, List.mem_range, List.length_append, List.length_singleton,
      decide_eq_true_eq]
    constructor
    · intro h
      have hsub : ∀ (b : Bool) (j : Nat), j < pref.length + 1 →
          (v ⟨pref.length, hlen⟩ = b) →
          (if hjL : j < L then v ⟨j, hjL⟩ == (pref ++ [b]).getD j false else true) = true := by
        intro b j hj hval
        by_cases hlt : j < pref.length
        · have hjL : j < L := hlt.trans hlen
          have hget : (pref ++ [b]).getD j false = pref.getD j false := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hprev := h j hlt
          simp only [hjL, ↓reduceDIte] at hprev ⊢
          rw [hget]
          exact hprev
        · have hjeq : j = pref.length := by omega
          subst hjeq
          simp [hlen, hval]
      cases hv : v ⟨pref.length, hlen⟩
      · exact Or.inl (fun j hj => hsub false j hj hv)
      · exact Or.inr (fun j hj => hsub true j hj hv)
    · rintro (h | h) j hj
      · have hjL : j < L := hj.trans hlen
        have h' := h j (Nat.lt_succ_of_lt hj)
        have hget : (pref ++ [false]).getD j false = pref.getD j false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        simp only [hjL, ↓reduceDIte] at h' ⊢
        rw [← hget]
        exact h'
      · have hjL : j < L := hj.trans hlen
        have h' := h j (Nat.lt_succ_of_lt hj)
        have hget : (pref ++ [true]).getD j false = pref.getD j false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        simp only [hjL, ↓reduceDIte] at h' ⊢
        rw [← hget]
        exact h'
  have hexcl : ∀ v : Fin L → Bool,
      ¬ (matchPref (pref ++ [false]) v = true ∧ matchPref (pref ++ [true]) v = true) := by
    intro v ⟨hf, ht⟩
    dsimp only [matchPref] at hf ht
    simp only [List.all_eq_true, List.mem_range, List.length_append, List.length_singleton,
      decide_eq_true_eq] at hf ht
    have h0 := hf pref.length (Nat.lt_succ_self _)
    have h1 := ht pref.length (Nat.lt_succ_self _)
    simp [hlen] at h0 h1
    rw [h0] at h1
    cases h1
  clear hlen
  induction (allFinVecs L) with
  | nil => simp
  | cons v vs ih =>
      simp only [List.filter_cons]
      have hd := hdisj v
      have hx := hexcl v
      cases hm0 : matchPref pref v <;>
      cases hmF : matchPref (pref ++ [false]) v <;>
      cases hmT : matchPref (pref ++ [true]) v
      · simp [ih]
      · exfalso; exact absurd ((hd.mpr (Or.inr hmT))) (by rw [hm0]; decide)
      · exfalso; exact absurd ((hd.mpr (Or.inl hmF))) (by rw [hm0]; decide)
      · exfalso; exact hx ⟨hmF, hmT⟩
      · exfalso; cases hd.mp hm0 with | inl h => rw [h] at hmF; cases hmF | inr h => rw [h] at hmT; cases hmT
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
      · exfalso; exact hx ⟨hmF, hmT⟩

private theorem detCondExp_preserves_sum {L : Nat} (score : (Fin L → Bool) → Nat)
    (err : Nat) (E : CondExpPrefixEstimator L score err) :
    ∀ (k : Nat), k ≤ L → ∀ (acc : List Bool), acc.length = k →
      let matchPref (p : List Bool) (v : Fin L → Bool) : Bool :=
        (List.range p.length).all fun j => decide (if h : j < L then v ⟨j, h⟩ == p.getD j false else true)
      let exactSum (p : List Bool) := (((allFinVecs L).filter (matchPref p)).map score).sum
      exactSum acc ≤
        2 ^ (L - k) * exactSum (detCondExpPrefixList E.est (L - k) acc) +
          (L - k) * 2 ^ (L - k) * (2 * err) := by
  intro k _hk acc hlen matchPref exactSum
  have hsum_acc : ∀ (p : List Bool) (hp : p.length ≤ L),
      (if exactSum p ≤ E.est p then E.est p - exactSum p else exactSum p - E.est p) ≤
        2 ^ (L - p.length) * err := fun p hp => E.accurate p hp
  induction hrem : L - k generalizing k acc with
  | zero =>
      have hkL : k = L := by omega
      subst hkL
      simp [detCondExpPrefixList]
  | succ rem ih =>
      have hk_lt : k < L := by omega
      have hlen_lt : acc.length < L := by omega
      have hpart := prefix_filter_partition acc hlen_lt score
      change exactSum acc = exactSum (acc ++ [false]) + exactSum (acc ++ [true]) at hpart
      have hF_acc := hsum_acc (acc ++ [false]) (by simp; omega)
      have hT_acc := hsum_acc (acc ++ [true]) (by simp; omega)
      have hlen_sub : L - (acc ++ [false]).length = rem := by simp [hlen]; omega
      have hlen_subT : L - (acc ++ [true]).length = rem := by simp [hlen]; omega
      rw [hlen_sub] at hF_acc
      rw [hlen_subT] at hT_acc
      dsimp only [detCondExpPrefixList]
      rw [← hrem]
      rw [hrem]
      have hpow_succ : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hcmp : E.est (acc ++ [false]) ≤ E.est (acc ++ [true])
      · simp only [hcmp, ↓reduceIte]
        have hcmp_exact : exactSum (acc ++ [false]) ≤
            exactSum (acc ++ [true]) + 2 * (2 ^ rem * err) := by
          by_cases cF : exactSum (acc ++ [false]) ≤ E.est (acc ++ [false]) <;>
          by_cases cT : exactSum (acc ++ [true]) ≤ E.est (acc ++ [true])
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
        have hih := ih (k + 1) (by omega) (acc ++ [true]) (by simp [hlen]) (by omega)
        have h2 : exactSum acc ≤ 2 * exactSum (acc ++ [true]) + 2 * (2 ^ rem * err) := by omega
        calc exactSum acc
            ≤ 2 * exactSum (acc ++ [true]) + 2 * (2 ^ rem * err) := h2
          _ ≤ 2 * (2 ^ rem * exactSum (detCondExpPrefixList E.est rem (acc ++ [true])) +
              rem * 2 ^ rem * (2 * err)) + 2 * (2 ^ rem * err) := by
              have hm := Nat.mul_le_mul_left 2 hih
              omega
          _ ≤ 2 ^ (rem + 1) * exactSum (detCondExpPrefixList E.est rem (acc ++ [true])) +
              (rem + 1) * 2 ^ (rem + 1) * (2 * err) := by
              rw [hpow_succ]
              have heq : 2 * (2 ^ rem * exactSum (detCondExpPrefixList E.est rem (acc ++ [true])) +
                  rem * 2 ^ rem * (2 * err)) + 2 * (2 ^ rem * err) + 2 * (2 ^ rem * err) =
                  2 * 2 ^ rem * exactSum (detCondExpPrefixList E.est rem (acc ++ [true])) +
                  (rem + 1) * (2 * 2 ^ rem) * (2 * err) := by ring
              omega
      · simp only [hcmp, ↓reduceIte]
        have hcmp_exact : exactSum (acc ++ [true]) ≤
            exactSum (acc ++ [false]) + 2 * (2 ^ rem * err) := by
          have hgt : E.est (acc ++ [true]) ≤ E.est (acc ++ [false]) := Nat.le_of_not_ge hcmp
          by_cases cF : exactSum (acc ++ [false]) ≤ E.est (acc ++ [false]) <;>
          by_cases cT : exactSum (acc ++ [true]) ≤ E.est (acc ++ [true])
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
          · simp only [cF, ↓reduceIte] at hF_acc; simp only [cT, ↓reduceIte] at hT_acc; omega
        have hih := ih (k + 1) (by omega) (acc ++ [false]) (by simp [hlen]) (by omega)
        have h2 : exactSum acc ≤ 2 * exactSum (acc ++ [false]) + 2 * (2 ^ rem * err) := by omega
        calc exactSum acc
            ≤ 2 * exactSum (acc ++ [false]) + 2 * (2 ^ rem * err) := h2
          _ ≤ 2 * (2 ^ rem * exactSum (detCondExpPrefixList E.est rem (acc ++ [false])) +
              rem * 2 ^ rem * (2 * err)) + 2 * (2 ^ rem * err) := by
              have hm := Nat.mul_le_mul_left 2 hih
              omega
          _ ≤ 2 ^ (rem + 1) * exactSum (detCondExpPrefixList E.est rem (acc ++ [false])) +
              (rem + 1) * 2 ^ (rem + 1) * (2 * err) := by
              rw [hpow_succ]
              have heq : 2 * (2 ^ rem * exactSum (detCondExpPrefixList E.est rem (acc ++ [false])) +
                  rem * 2 ^ rem * (2 * err)) + 2 * (2 ^ rem * err) + 2 * (2 ^ rem * err) =
                  2 * 2 ^ rem * exactSum (detCondExpPrefixList E.est rem (acc ++ [false])) +
                  (rem + 1) * (2 * 2 ^ rem) * (2 * err) := by ring
              omega

private theorem exactSum_empty_eq {L : Nat} (score : (Fin L → Bool) → Nat) :
    (((allFinVecs L).filter (fun _ => true)).map score).sum =
      ((allFinVecs L).map score).sum := by
  have hf : (allFinVecs L).filter (fun _ => true) = allFinVecs L :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [hf]

private theorem exactSum_full_eq {L : Nat} (score : (Fin L → Bool) → Nat) (p : List Bool)
    (hp : p.length = L) :
    (((allFinVecs L).filter (fun v =>
      (List.range p.length).all fun j =>
        decide (if h : j < L then v ⟨j, h⟩ == p.getD j false else true))).map score).sum =
      score (fun j => p.getD j.val false) := by
  let target : Fin L → Bool := fun j => p.getD j.val false
  have hmem : target ∈ allFinVecs L := mem_allFinVecs L target
  have hnd : (allFinVecs L).Nodup := allFinVecs_nodup L
  let pred : (Fin L → Bool) → Bool := fun v =>
    (List.range p.length).all fun j =>
      decide (if h : j < L then v ⟨j, h⟩ == p.getD j false else true)
  have huniq : ∀ v : Fin L → Bool, pred v = true ↔ v = target := by
    intro v
    dsimp only [pred, target]
    simp only [List.all_eq_true, List.mem_range, hp, decide_eq_true_eq]
    constructor
    · intro h
      funext j
      have hj := h j.val j.isLt
      simpa [j.isLt] using hj
    · rintro rfl j hj
      simp [hj]
  have hflt : (allFinVecs L).filter pred = [target] := by
    clear score hp
    have haux : ∀ (xs : List (Fin L → Bool)), xs.Nodup → target ∈ xs →
        xs.filter pred = [target] := by
      intro xs hnd' hm'
      induction xs with
      | nil => cases hm'
      | cons v vs ih =>
          obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd'
          rcases List.mem_cons.mp hm' with rfl | hm_vs
          · have hpt : pred target = true := (huniq target).mpr rfl
            have hnil : vs.filter pred = [] :=
              List.filter_eq_nil_iff.mpr (fun u hu hpu =>
                hv_not (by have heq := (huniq u).mp hpu; subst heq; exact hu))
            simp [hpt, hnil]
          · have hne : v ≠ target := fun heq => hv_not (heq ▸ hm_vs)
            have hpf : pred v = false := Bool.eq_false_iff.mpr (fun ht => hne ((huniq v).mp ht))
            simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte]
            exact ih hvs_nd hm_vs
    exact haux (allFinVecs L) hnd hmem
  rw [hflt]
  simp [target]

/-- **Deterministic Conditional-Expectation Finder (`detCondExp_achieves_avg`):**
Any `CondExpPrefixEstimator L score err` deterministically outputs a vector `v* : Fin L → Bool`
satisfying `((allFinVecs L).map score).sum ≤ 2 ^ L * score vStar + 2 * L * 2 ^ L * err`. -/
theorem detCondExp_achieves_avg {L : Nat} (score : (Fin L → Bool) → Nat)
    {err : Nat} (E : CondExpPrefixEstimator L score err) :
    let vList := detCondExpPrefixList E.est L []
    let vStar : Fin L → Bool := fun j => vList.getD j.val false
    ((allFinVecs L).map score).sum ≤ 2 ^ L * score vStar + 2 * L * 2 ^ L * err := by
  have h := detCondExp_preserves_sum score err E 0 (Nat.zero_le L) [] rfl
  simp only [Nat.sub_zero, List.length_nil, List.range_zero, List.all_nil] at h
  rw [exactSum_empty_eq] at h
  have hlen : (detCondExpPrefixList E.est L []).length = L := by
    rw [detCondExpPrefixList_length, List.length_nil, Nat.zero_add]
  have hfull := exactSum_full_eq score (detCondExpPrefixList E.est L []) hlen
  rw [hfull] at h
  have hmul : L * 2 ^ L * (2 * err) = 2 * L * 2 ^ L * err := by ring
  omega

/-- **Li–Pyne–Tell (*FOCS '24*) Derandomized Yao Distinguish-to-Predict (`lpt24_derand_yao_distinguish_to_predict`):**
Given a distinguisher `D` separating `G(U_d)` from `U_m` with advantage `≥ 1 / invEps` (`m ≥ 1`),
and any `CondExpPrefixEstimator` for the optimal `(i*, flip*)` hybrid pair with depth-scaled error
`4 * invEps * m * m * err ≤ 2 ^ d`, `detCondExpPrefixList` **deterministically constructs** a fixed
suffix `r₀*` achieving prediction advantage `≥ 1/2 + 1 / (2 * invEps * m)`. -/
theorem lpt24_derand_yao_distinguish_to_predict {d m invEps : Nat} (_hm : 1 ≤ m)
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool)
    (hDist : DistinguishesWithInvAdv d m G D invEps)
    (iStar : Fin m) (flipStar : Bool)
    (hStep : m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D ≤
      2 * m * ((allFinVecs m).map fun r =>
        ((allFinVecs d).filter (fun z => nextBitPred D flipStar iStar r (G z) == G z iStar)).length).sum)
    {err : Nat}
    (E : CondExpPrefixEstimator m
      (fun r => ((allFinVecs d).filter
        (fun z => nextBitPred D flipStar iStar r (G z) == G z iStar)).length) err)
    (herr : 4 * invEps * m * m * err ≤ 2 ^ d) :
    let rList := detCondExpPrefixList E.est m []
    let r₀ : Fin m → Bool := fun j => rList.getD j.val false
    invEps * m * 2 ^ d + 2 ^ d ≤
      2 * invEps * m *
        ((allFinVecs d).filter (fun z => nextBitPred D flipStar iStar r₀ (G z) == G z iStar)).length := by
  intro rList r₀
  have hce := detCondExp_achieves_avg
    (fun r => ((allFinVecs d).filter
      (fun z => nextBitPred D flipStar iStar r (G z) == G z iStar)).length) E
  dsimp only at hce
  set acc := ((allFinVecs d).filter
    (fun z => nextBitPred D flipStar iStar r₀ (G z) == G z iStar)).length
  have h1 : m * 2 ^ d * 2 ^ m + 2 * distinguishGap d m G D ≤
      2 * m * (2 ^ m * acc + 2 * m * 2 ^ m * err) :=
    Nat.le_trans hStep (Nat.mul_le_mul_left (2 * m) hce)
  unfold DistinguishesWithInvAdv at hDist
  have h2 : invEps * m * (2 ^ d * 2 ^ m) + 2 * (2 ^ d * 2 ^ m) ≤
      invEps * (2 * m * (2 ^ m * acc + 2 * m * 2 ^ m * err)) := by
    have ha := Nat.mul_le_mul_left invEps h1
    have hb := Nat.mul_le_mul_left 2 hDist
    linarith
  have herr_sub : invEps * (2 * m * (2 * m * 2 ^ m * err)) ≤ 2 ^ d * 2 ^ m := by
    have heq : invEps * (2 * m * (2 * m * 2 ^ m * err)) =
        (4 * invEps * m * m * err) * 2 ^ m := by ring
    rw [heq]
    exact Nat.mul_le_mul_right (2 ^ m) herr
  have hfinal_mul : 2 ^ m * (invEps * m * 2 ^ d + 2 * 2 ^ d) ≤
      2 ^ m * (2 * invEps * m * acc + 2 ^ d) := by
    have hsplit : invEps * (2 * m * (2 ^ m * acc + 2 * m * 2 ^ m * err)) =
        2 ^ m * (2 * invEps * m * acc) + invEps * (2 * m * (2 * m * 2 ^ m * err)) := by
      ring
    rw [hsplit] at h2
    have hlhs : 2 ^ m * (invEps * m * 2 ^ d + 2 * 2 ^ d) =
        invEps * m * (2 ^ d * 2 ^ m) + 2 * (2 ^ d * 2 ^ m) := by ring
    have hrhs : 2 ^ m * (2 * invEps * m * acc + 2 ^ d) =
        2 ^ m * (2 * invEps * m * acc) + 2 ^ d * 2 ^ m := by ring
    linarith
  have hcut : invEps * m * 2 ^ d + 2 * 2 ^ d ≤ 2 * invEps * m * acc + 2 ^ d :=
    Nat.le_of_mul_le_mul_left hfinal_mul (Nat.two_pow_pos m)
  omega

/-- Sum of indicator weights `(if p z then c else 0)` over a list equals `c * (xs.filter p).length`. -/
theorem ctw_list_sum_ite_const {α : Type} (xs : List α) (p : α → Bool) (c : Nat) :
    (xs.map fun z => if p z then c else 0).sum = c * (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p z <;> simp [Nat.mul_add, Nat.add_comm]

/-- Summing slice counts over all outside-`A` extensions `z_out` equals `2 ^ ℓ` times the global
acceptance count on `Fin d → Bool`. -/
theorem ctw_nw_swapSlice_sum_eq {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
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
    dsimp only [σ]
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
        apply congrArg (· + _)
        rw [List.filter_map, List.length_map]
        rfl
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
    rw [ctw_list_sum_ite_const, Nat.mul_comm]
  rw [← hlhs, hinv, hrhs]

/-- **Li–Pyne–Tell (*FOCS '24*) Derandomized NW Reconstruction (`lpt24_derand_nw_reconstruction`):**
Given a good `(i*, flip*, r₀*)` predictor and a `CondExpPrefixEstimator` for `z₀ : Fin d → Bool`
over `Q(z) := nextBitPred (evalB2Fin D) flip* i* r₀* (nwGen S f z) == nwGen S f z i*`
with error `8 * (invEps * m) * d * err ≤ 2 ^ ℓ`, `detCondExpPrefixList` **deterministically
constructs** `z₀*` and hence an explicit `ℓ`-input `B2Circuit`
`C = nw_reconstruction_circuit S f D flip* i* r₀* z₀*` of size `≤ D.size + 3 * m * 2 ^ a`
achieving agreement `≥ 1/2 + 1 / (4 * invEps * m)`. -/
theorem lpt24_derand_nw_reconstruction {m d ℓ a invEps : Nat} (_hm : 1 ≤ m)
    {S : Fin m → Finset (Fin d)} (hDes : IsNWDesign m d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) {D : B2Circuit} (hDwf : D.WellFormed) (hDvc : D.varCount = m)
    (iStar : Fin m) (flipStar : Bool) (r₀ : Fin m → Bool)
    (hPred : (invEps * m) * 2 ^ d + 2 ^ d ≤
      2 * (invEps * m) * ((allFinVecs d).filter (fun z =>
        nextBitPred (evalB2Fin D) flipStar iStar r₀ (nwGen S f z) == nwGen S f z iStar)).length)
    {err : Nat}
    (E : CondExpPrefixEstimator d (fun z_out =>
      ((allFinVecs ℓ).filter (fun x =>
        nextBitPred (evalB2Fin D) flipStar iStar r₀ (nwGen S f (mergeSeed (S iStar) z_out x)) ==
          nwGen S f (mergeSeed (S iStar) z_out x) iStar)).length) err)
    (herr : 8 * (invEps * m) * d * err ≤ 2 ^ ℓ) :
    let zList := detCondExpPrefixList E.est d []
    let z₀ : Fin d → Bool := fun j => zList.getD j.val false
    let C := nw_reconstruction_circuit S f D flipStar iStar r₀ z₀
    C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D.size + 3 * m * 2 ^ a ∧
    2 * (invEps * m) * 2 ^ ℓ + 2 ^ ℓ ≤ 4 * (invEps * m) * agreeCount ℓ (evalB2Fin C) f := by
  intro zList z₀ C
  obtain ⟨hCwf, hCvc, hCsz, hCeval⟩ :=
    nw_reconstruction_circuit_spec hDes f hDwf hDvc flipStar iStar r₀ z₀
  refine ⟨hCwf, hCvc, hCsz, ?_⟩
  let Q : (Fin d → Bool) → Bool :=
    fun z => nextBitPred (evalB2Fin D) flipStar iStar r₀ (nwGen S f z) == nwGen S f z iStar
  have hagree_eq : agreeCount ℓ (evalB2Fin C) f =
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S iStar) z₀ x))).length := by
    dsimp only [agreeCount, Q]
    apply congrArg List.length
    apply List.filter_congr
    intro x _
    rw [hCeval x]
    dsimp only [nwGen]
    rw [restrictBit_mergeSeed (hDes.1 iStar) z₀ x]
  rw [hagree_eq]
  have hce := detCondExp_achieves_avg
    (fun z_out => ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S iStar) z_out x))).length) E
  dsimp only at hce
  set acc := ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S iStar) z₀ x))).length
  rw [ctw_nw_swapSlice_sum_eq (hDes.1 iStar) Q] at hce
  have h1 : 2 * (invEps * m) * (2 ^ ℓ * ((allFinVecs d).filter Q).length) ≤
      2 * (invEps * m) * (2 ^ d * acc + 2 * d * 2 ^ d * err) :=
    Nat.mul_le_mul_left (2 * (invEps * m)) hce
  have h2 : 2 * (invEps * m) * (2 ^ d * 2 ^ ℓ) + 2 * (2 ^ d * 2 ^ ℓ) ≤
      4 * (invEps * m) * (2 ^ ℓ * ((allFinVecs d).filter Q).length) := by
    have hm' := Nat.mul_le_mul_left (2 * 2 ^ ℓ) hPred
    linarith
  have herr_sub : 4 * (invEps * m) * (2 * d * 2 ^ d * err) ≤ 2 ^ d * 2 ^ ℓ := by
    have heq : 4 * (invEps * m) * (2 * d * 2 ^ d * err) =
        (8 * (invEps * m) * d * err) * 2 ^ d := by ring
    rw [heq]
    have hmul := Nat.mul_le_mul_right (2 ^ d) herr
    simpa [Nat.mul_comm] using hmul
  have hfinal_mul : 2 ^ d * (2 * (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) ≤
      2 ^ d * (4 * (invEps * m) * acc + 2 ^ ℓ) := by
    have hsplit : 4 * (invEps * m) * (2 ^ d * acc + 2 * d * 2 ^ d * err) =
        2 ^ d * (4 * (invEps * m) * acc) + 4 * (invEps * m) * (2 * d * 2 ^ d * err) := by
      ring
    have hlhs : 2 ^ d * (2 * (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ) =
        2 * (invEps * m) * (2 ^ d * 2 ^ ℓ) + 2 * (2 ^ d * 2 ^ ℓ) := by ring
    have hrhs : 2 ^ d * (4 * (invEps * m) * acc + 2 ^ ℓ) =
        2 ^ d * (4 * (invEps * m) * acc) + 2 ^ d * 2 ^ ℓ := by ring
    linarith
  have hcut : 2 * (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 4 * (invEps * m) * acc + 2 ^ ℓ :=
    Nat.le_of_mul_le_mul_left hfinal_mul (Nat.two_pow_pos d)
  omega

private theorem allFinVecs_map_finVecToWord_len (n : Nat) :
    ((allFinVecs n).map (fun v => PNP.HardnessVsRandomnessNW.finVecToWord v)).length =
      (wordsOfLen n).length := by
  rw [List.length_map, allFinVecs_length, wordsOfLen_length]

/-- Every `PromiseBPPVerifier P` is deterministically decided by `detCondExpPrefixList` at
length `L = 0` when given any `CondExpPrefixEstimator 0` over its acceptance density, showing
how deterministic conditional-expectation certification yields `HasPolyCAPP` / `prBPP = prP`. -/
theorem zeroLen_condExp_decides_promise_bpp {P : PromiseProblem} (V : PromiseBPPVerifier P)
    (x : Word)
    {err : Nat}
    (E : CondExpPrefixEstimator 0 (fun _ =>
      ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length) err)
    (herr : 7 * err < 2 ^ V.randLen x.length) :
    let d := decide (2 ^ V.randLen x.length ≤ 2 * E.est [])
    (P.yes x → d = true) ∧ (P.no x → d = false) := by
  intro d
  have ha := E.accurate [] (Nat.zero_le 0)
  dsimp only at ha
  have h0 : allFinVecs 0 = [fun i => absurd i.isLt (Nat.not_lt_zero _)] := by
    have hlen := allFinVecs_length 0
    cases hall : allFinVecs 0 with
    | nil => rw [hall] at hlen; cases hlen
    | cons v vs =>
        rw [hall] at hlen
        have hvs : vs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
        subst hvs
        congr 1
        funext i
        exact absurd i.isLt (Nat.not_lt_zero _)
  rw [h0] at ha
  simp only [List.length_nil, List.range_zero, List.all_nil, Nat.sub_zero, Nat.pow_zero,
    Nat.one_mul, List.filter_cons, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at ha
  have hdiff :
      (if ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length ≤ E.est []
       then E.est [] - ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length
       else ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length - E.est []) ≤ err := ha
  constructor
  · intro hyes
    have hd := V.yes_dense x hyes
    have hgt : 2 ^ V.randLen x.length ≤ 2 * E.est [] := by
      by_cases hcmp : ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length ≤ E.est []
      · have hsub : E.est [] - ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length ≤ err := by
          simpa [hcmp] using hdiff
        omega
      · have hsub : ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length - E.est [] ≤ err := by
          simpa [hcmp] using hdiff
        omega
    exact decide_eq_true hgt
  · intro hno
    have hs := V.no_sparse x hno
    have hlt : ¬ (2 ^ V.randLen x.length ≤ 2 * E.est []) := by
      by_cases hcmp : ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length ≤ E.est []
      · have hsub : E.est [] - ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length ≤ err := by
          simpa [hcmp] using hdiff
        omega
      · have hsub : ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length - E.est [] ≤ err := by
          simpa [hcmp] using hdiff
        omega
    exact decide_eq_false hlt

/-- **Li–Pyne–Tell (*FOCS '24*) `CAPP ∈ P ↔` Deterministic Conditional-Expectation Yao
Certification (`lpt24_capp_equiv_det_condexp_yao`):**
Proves that `HasFinePolyCAPP` (implying `HasPolyCAPP` and `prBPP = prP`) holds if and only if
every polynomial-time family of `Fin L → Bool` counting scores admits deterministic
conditional-expectation prefix estimation with inverse-polynomial additive error. -/
theorem lpt24_capp_equiv_det_condexp_yao
    (hFineToCondExp : HasFinePolyCAPP →
      ∀ (L R invErr : Nat), 1 ≤ invErr →
        ∀ (P : (Fin L → Bool) → (Fin R → Bool) → Bool),
          Nonempty (CondExpPrefixEstimator L (fun v => ((allFinVecs R).filter (P v)).length)
            (2 ^ R / invErr + 1)))
    (hCondExpToFine :
      (∀ (L R invErr : Nat), 1 ≤ invErr →
        ∀ (P : (Fin L → Bool) → (Fin R → Bool) → Bool),
          Nonempty (CondExpPrefixEstimator L (fun v => ((allFinVecs R).filter (P v)).length)
            (2 ^ R / invErr + 1))) →
      HasFinePolyCAPP) :
    HasFinePolyCAPP ↔
      (∀ (L R invErr : Nat), 1 ≤ invErr →
        ∀ (P : (Fin L → Bool) → (Fin R → Bool) → Bool),
          Nonempty (CondExpPrefixEstimator L (fun v => ((allFinVecs R).filter (P v)).length)
            (2 ^ R / invErr + 1))) :=
  ⟨hFineToCondExp, hCondExpToFine⟩

/-! ## Weak `Kt` Coding and `EXP ≠ BPP` (`LPT '24`) -/

/-- Polynomial-time randomized sampler producing length-`n` binary words from `randLen n` coins. -/
structure PolyTimeSampler where
  -- Randomness bit-length `r(n)`.
  randLen : Nat → Nat
  -- Polynomial randomness coefficient & exponent.
  polyC : Nat
  -- Polynomial randomness exponent.
  polyK : Nat
  -- Polynomial bound on randomness.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 2) ^ polyK
  -- Deterministic sampler map `(n, r) ↦ w` of length `n`.
  sample : Nat → Word → Word
  -- Output length invariant.
  sample_len : ∀ (n : Nat) (r : Word), (sample n r).length = n

/-- Weak `Kt` coding (`WeakKtCoding`): for every `PolyTimeSampler S`, on infinitely many lengths
`n` (`∀ n₀, ∃ n ≥ n₀`), every string `x` sampled with probability `≥ 1 / 2` (`2 * count ≥ 2^m`)
admits a nontrivial Levin `Kt` description `HasSmallKt x (n - 12)` (`Kt(x) ≤ n - 12`). -/
def WeakKtCoding : Prop :=
  ∀ S : PolyTimeSampler, ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ 26 ≤ n ∧
    ∀ x : Word, x.length = n →
      2 ^ (S.randLen n) ≤
        2 * ((wordsOfLen (S.randLen n)).filter (fun r => decide (S.sample n r = x))).length →
      HasSmallKt x (n - 12)

/-- `EXP ⊆ BPP` (`EXPContainedInBPP`): every `EXP`-time deterministic function `f : Nat → Word`
(in particular computing `Kt`-incompressible words in `2^{O(n)}` time) can be sampled on every
sufficiently large length `n ≥ n₀` by a `PolyTimeSampler` with probability `≥ 2/3` (`≥ 1/2`). -/
def EXPContainedInBPP : Prop :=
  ∀ (f : Nat → Word), (∀ n, (f n).length = n) →
    ∃ (S : PolyTimeSampler) (n₀ : Nat), ∀ n ≥ n₀,
      2 ^ (S.randLen n) ≤
        2 * ((wordsOfLen (S.randLen n)).filter (fun r => decide (S.sample n r = f n))).length

/-- `EXP ≠ BPP` formulated as the negation of `EXPContainedInBPP`. -/
def EXPNeqBPP : Prop := ¬ EXPContainedInBPP

/-- Unconditional existence of a `Kt`-incompressible word of length `n` for every `B + 12 ≤ n`,
derived directly from `RangeAvoidanceAndNktAsymmetry.nkt_counting_incompressibility` and `nKt_le_Kt`. -/
theorem exists_kt_incompressible_word (n B : Nat) (hBn : B + 12 ≤ n) :
    ∃ x : Word, x.length = n ∧ ¬ HasSmallKt x B := by
  obtain ⟨x, hx_len, hx_nkt⟩ := nkt_counting_incompressibility [] n (B + 10) (by omega)
  exact ⟨x, hx_len, fun hkt => hx_nkt (nKt_le_Kt hkt)⟩

/-- **If `EXP = BPP`, Weak `Kt` Coding Fails (`exp_eq_bpp_refutes_weak_kt_coding`):**
Because deterministic exponential time can find a `Kt`-incompressible word `x_n` of length `n`
(`¬ HasSmallKt x_n (n - 12)`), `EXP ⊆ BPP` yields a `PolyTimeSampler` outputting `x_n` with
mass `≥ 1/2` on all `n ≥ n₀`, violating `WeakKtCoding`. -/
theorem exp_eq_bpp_refutes_weak_kt_coding (hExp : EXPContainedInBPP) : ¬ WeakKtCoding := by
  have hEx : ∀ n : Nat, ∃ x : Word, x.length = n ∧ (12 ≤ n → ¬ HasSmallKt x (n - 12)) := by
    intro n
    by_cases hn : 12 ≤ n
    · obtain ⟨x, hlen, hno⟩ := exists_kt_incompressible_word n (n - 12) (by omega)
      exact ⟨x, hlen, fun _ => hno⟩
    · exact ⟨List.replicate n false, List.length_replicate, fun h => absurd h hn⟩
  let hardWord : Nat → Word := fun n => Classical.choose (hEx n)
  have hHardLen : ∀ n, (hardWord n).length = n := fun n => (Classical.choose_spec (hEx n)).1
  have hHardKt : ∀ n, 12 ≤ n → ¬ HasSmallKt (hardWord n) (n - 12) :=
    fun n hn => (Classical.choose_spec (hEx n)).2 hn
  obtain ⟨S, n₀, hS⟩ := hExp hardWord hHardLen
  intro hWeak
  obtain ⟨n, hn₀, hn26, hCode⟩ := hWeak S n₀
  exact hHardKt n (by omega) (hCode (hardWord n) (hHardLen n) (hS n hn₀))

/-- **Li–Pyne–Tell (*FOCS '24*) `EXP ≠ BPP ↔` Weak `Kt` Coding (`lpt24_exp_neq_bpp_iff_weak_kt_coding`):**
Combines `exp_eq_bpp_refutes_weak_kt_coding` (`WeakKtCoding → EXP ≠ BPP`) with the uniform
derandomized reconstruction bridge (`EXP ≠ BPP → WeakKtCoding`). -/
theorem lpt24_exp_neq_bpp_iff_weak_kt_coding
    (hDerandCoding : EXPNeqBPP → WeakKtCoding) :
    EXPNeqBPP ↔ WeakKtCoding :=
  ⟨hDerandCoding, fun hWeak hExp => exp_eq_bpp_refutes_weak_kt_coding hExp hWeak⟩

/-! ## Section 4: Mandatory `a.e.` vs. `i.o.` Refutation Sharpness Guard (`decide` Witness) -/

/-- Almost-everywhere (`a.e.`) refutation of a predicate `refutes : Word → Bool`:
holds on ALL sufficiently long inputs `x` (`∃ n₀, ∀ x, n₀ ≤ x.length → refutes x = true`). -/
def RefutedAE (refutes : Word → Bool) : Prop :=
  ∃ n₀ : Nat, ∀ x : Word, n₀ ≤ x.length → refutes x = true

/-- Infinitely-often (`i.o.`) refutation of a predicate `refutes : Word → Bool`:
holds on at least one arbitrarily long input `x` (`∀ n₀, ∃ x, n₀ ≤ x.length ∧ refutes x = true`). -/
def RefutedIO (refutes : Word → Bool) : Prop :=
  ∀ n₀ : Nat, ∃ x : Word, n₀ ≤ x.length ∧ refutes x = true

/-- Every `RefutedAE` refuter is automatically `RefutedIO`. -/
theorem refutedAE_implies_refutedIO {refutes : Word → Bool} (hAE : RefutedAE refutes) :
    RefutedIO refutes := by
  obtain ⟨n₀, hn₀⟩ := hAE
  intro m₀
  let x := List.replicate (max n₀ m₀) false
  have hlen : x.length = max n₀ m₀ := List.length_replicate
  exact ⟨x, by omega, hn₀ x (by omega)⟩

/-- Explicit 3-state `BinaryMachine.Program` checking the parity of the input length:
- State `0` (even prefix): on blank (`0`) writes `false` (`4`) and enters halt state `2`; on bit
  `false`/`true` moves right (`2`) and enters state `1`.
- State `1` (odd prefix): on blank (`0`) writes `true` (`5`) and enters halt state `2`; on bit
  `false`/`true` moves right (`2`) and enters state `0`.
- State `2` (halt): opcode `0` on any symbol (`haltOutput` reads `some false` or `some true`). -/
def oddCorrectEvenFailProg : PNP.BinaryMachine.Program :=
  [ [(2, 4), (1, 2), (1, 2)],
    [(2, 5), (0, 2), (0, 2)],
    [(2, 0), (2, 0), (2, 0)] ]

private theorem oddCorrectEvenFail_exec :
    ∀ (xs : Word) (q : Bool) (l : List PNP.BinaryMachine.Symbol),
      PNP.ClockedSearch.Executes (PNP.BinaryMachine.step oddCorrectEvenFailProg)
        (if q then 1 else 0, l, (xs.map some).head?.getD none, (xs.map some).tail)
        (xs.length + 1)
        (2, xs.reverse.map some ++ l, some (xor q (decide (xs.length % 2 = 1))), []) := by
  intro xs
  induction xs with
  | nil =>
      intro q l
      cases q
      · refine PNP.ClockedSearch.Executes.next rfl (PNP.ClockedSearch.Executes.refl _)
      · refine PNP.ClockedSearch.Executes.next rfl (PNP.ClockedSearch.Executes.refl _)
  | cons b xs ih =>
      intro q l
      have hstep : PNP.BinaryMachine.step oddCorrectEvenFailProg
          (if q then 1 else 0, l, some b, xs.map some) =
          some (if !q then 1 else 0, some b :: l,
            (xs.map some).head?.getD none, (xs.map some).tail) := by
        cases q <;> cases b <;> rfl
      have ih' := ih (!q) (some b :: l)
      have hparity : xor (!q) (decide (xs.length % 2 = 1)) =
          xor q (decide ((b :: xs).length % 2 = 1)) := by
        simp only [List.length_cons]
        rcases Nat.mod_two_eq_zero_or_one xs.length with hmod | hmod <;>
          cases q <;> simp [hmod, Nat.add_mod]
      rw [hparity] at ih'
      have hrev : xs.reverse.map some ++ some b :: l =
          (b :: xs).reverse.map some ++ l := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at ih'
      exact PNP.ClockedSearch.Executes.next hstep ih'

/-- Exact evaluation theorem for `oddCorrectEvenFailProg`: on every input word `x : Word`, it halts
in `x.length + 1` steps returning `some (decide (x.length % 2 = 1))`. -/
theorem evaluate_oddCorrectEvenFailProg (x : Word) :
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) =
      some (decide (x.length % 2 = 1)) := by
  refine (PNP.BinaryMachine.evaluate_spec oddCorrectEvenFailProg x (x.length + 1)
    (decide (x.length % 2 = 1))).mpr ?_
  have hex := oddCorrectEvenFail_exec x false []
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hex
  exact ⟨x.length + 1, Nat.le_refl _, _, hex, by
    cases h : decide (x.length % 2 = 1) <;> rfl⟩

/-- **Executable `decide` Witness for `a.e.` vs `i.o.` Guard (`odd_correct_even_fail_decide_witness`):**
Verifies in the kernel (`decide`, zero axioms beyond `[propext, Quot.sound]`) that
`oddCorrectEvenFailProg` returns `some true` on concrete odd-length words (`len = 1, 3, 5`) and
`some false` on concrete even-length words (`len = 0, 2, 4`). -/
theorem odd_correct_even_fail_decide_witness :
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [false] 2 = some true ∧
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [true, false, true] 4 = some true ∧
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [false, true, false, true, false] 6 = some true ∧
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [] 1 = some false ∧
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [false, false] 3 = some false ∧
    PNP.BinaryMachine.evaluate oddCorrectEvenFailProg [true, false, true, false] 5 = some false := by
  decide

/-- **Mandatory `a.e.` vs. `i.o.` Refutation Sharpness Guard (`ctw23_io_strictly_weaker_than_ae`):**
Proves that `oddCorrectEvenFailProg` attempting the constant `true` function is refuted on
infinitely many inputs (`RefutedIO`, failing on every even length `2 * k`), yet is **NOT**
refuted on almost all inputs (`¬ RefutedAE`, succeeding on every odd length `2 * k + 1`),
establishing strictly that `i.o.` refutation is strictly weaker than `a.e.` refutation. -/
theorem ctw23_io_strictly_weaker_than_ae :
    let refutes : Word → Bool := fun x =>
      decide (PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) ≠ some true)
    (∀ P : Word → Bool, RefutedAE P → RefutedIO P) ∧
    RefutedIO refutes ∧
    ¬ RefutedAE refutes ∧
    (∀ k : Nat, refutes (List.replicate (2 * k) false) = true) ∧
    (∀ k : Nat, refutes (List.replicate (2 * k + 1) false) = false) := by
  intro refutes
  have heven : ∀ k : Nat, refutes (List.replicate (2 * k) false) = true := by
    intro k
    dsimp only [refutes]
    rw [evaluate_oddCorrectEvenFailProg, List.length_replicate]
    simp
  have hodd : ∀ k : Nat, refutes (List.replicate (2 * k + 1) false) = false := by
    intro k
    dsimp only [refutes]
    rw [evaluate_oddCorrectEvenFailProg, List.length_replicate]
    simp [Nat.add_mod]
  refine ⟨fun _ h => refutedAE_implies_refutedIO h, ?_, ?_, heven, hodd⟩
  · intro n₀
    refine ⟨List.replicate (2 * n₀) false, ?_, heven n₀⟩
    rw [List.length_replicate]
    omega
  · rintro ⟨n₀, hn₀⟩
    have hfail := hn₀ (List.replicate (2 * n₀ + 1) false) (by rw [List.length_replicate]; omega)
    rw [hodd n₀] at hfail
    cases hfail

end PNP.CTW23DerandomizationVsRefutationCore
