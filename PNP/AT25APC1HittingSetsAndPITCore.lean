/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AT25ConstructiveSchwartzZippelCoding
import PNP.ConstructiveKarpLipton
import PNP.CLO25UniformRefuterSubexpNPTheorem

/-!
# `APC₁` Hitting Sets, Small Witnesses, and `PIT ∈ P/poly` (Atserias–Tzameret §4)

This module formalizes Section 4 of Atserias–Tzameret (*Feasibly Constructive Proof of
Schwartz–Zippel Lemma and the Complexity of Finding Hitting Sets*, STOC '25,
`doi:10.1145/3717823.3718276`; ECCC TR24-174 §4):

1. **Clocked `PV`-definable circuit classes (Definition 3.1):**
   `DefinableCircuitClass` pairs a clocked `CorePolyTimeFn` binary decoder
   `decodeWord : BWord → BWord` (hence `BMPolyTimeFn`, `InPV1Func`, and
   `S12Sigma1bWitnessableFn`) with parameterized circuit slices `InClassSlice Cl e n d s m`,
   together with the concrete universal class `cktClass` (`Ckt(n, d, s)`).
2. **Integer hybrid-walk coding and Lemma 4.2 (Small Witnesses):**
   Extending the M2 hybrid-walk retraction `(encSZ, decSZ)` to arbitrary integer witnesses
   `a : Fin n → ℤ` (`encSZInt`, `decSZInt`), every `DWPHPWitnessFunctional` (with no
   unclocked oracle assumptions) maps any non-root `a ∈ ℤ^n` of a syntactic-degree-`d`
   circuit `C` to a small witness `a' ∈ S_q^n` whenever `q ≥ 2 * d * n`.
3. **Exact product-domain `dWPHP` inequality, Lemma 4.3, and Theorem 4.4 (`APC₁ ⊢ HS(C)`):**
   Proves the exact product-domain stretch inequality
   `2 * (2^m * (n * d)^r * q^((n - 1) * r + n)) ≤ q^(n * r)` for `q ≥ 2 * d * n` and
   `r > m + n * |q|` (with an explicit negative boundary refutation at `n = 3, d = 2,
   q = 12, m = 5, r = 16`), constructs the genuinely clocked `CorePolyTimeFn` product-domain
   generator `hitSetGenWord`, proves Lemma 4.3 (any tuple outside the image of `hitSetGenNat`
   is a hitting set for `InClassSlice Cl e n d s m`), derives Theorem 4.4 constructively as a
   functional `DWPHPWitnessFunctional → HSWitnessFunctional`, instantiates standard-model
   hitting-set existence, and connects to the syntactic `APC1Proof` surjection refutation
   `apc1_refutes_surjection`.
4. **Theorem 4.6 (`PIT ∈ P/poly`) and Corollary 4.7 (`PIT ≡ Bounded PIT`):**
   Constructs the clocked `CorePolyTimeFn` hitting-set evaluator `pitEvalHittingSetW`,
   compiles it via `SATCertificate.InP` and `ConstructiveKarpLipton.inP_implies_inPPoly` to
   pure well-formed Boolean `OracleCircuit.Circuit`s, hardwires the hitting set `H` into the
   right half of `pairWord` via `hardwirePairRight` (strictly preserving well-formedness and
   encoded bit-size), and establishes Theorem 4.6 (`PIT` and `Bounded PIT` simultaneously in
   `P/poly`) and Corollary 4.7 (equivalence of semantic `PIT`, `Bounded PIT`, and
   `C.IsZeroPoly` / `SchwartzZippelPIT.IsHittingSetFor`).

## Scope Note (Standard-Model vs. Syntactic `APC₁` Derivations)

Following the transparency discipline of `PNP/APC1ApproxCountingCore.lean`, all `PV` codecs,
decoders, generators, and evaluators in this module (`DefinableCircuitClass.decodeWord`,
`hitSetGenWord`, `pitEvalHittingSetW`) are backed by genuinely clocked `CorePolyTimeFn` /
`BMPolyTimeFn` witnesses (`InPV1Func` and `S12Sigma1bWitnessableFn`). The hitting-set
reduction (`dwphp_implies_hs_functional`, Lemma 4.2, Lemma 4.3, Theorem 4.4) is proved
constructively as a computable transformation from any `DWPHPWitnessFunctional` to an
`HSWitnessFunctional` (independent of any classical choice axiom), paired with direct
syntactic `APC1Proof` surjection-refutation hooks (`apc1_refutes_surjection`,
`apc1_dwphp_codomain`). Full syntactic internalization of the mixed-radix circuit-coding
arithmetic inside `PV₁` terms (analogous to Jeřábek's `APC₁` amplification noted in
`PNP/APC1ApproxCountingCore.lean`) is not claimed beyond the explicit `APC1Proof` bridges
proved here.
-/

namespace PNP.AT25APC1HittingSetsAndPITCore

open PNP.PV1BoundedArithmetic
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
open PNP.DAGResolutionWordCore (encodePairList)
open PNP.CuttingPlanesWordArith hiding
  core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of
open PNP.BellantoniCookFPCharacterization
  (InPV1Func S12Sigma1bWitnessableFn)
open PNP.AT25ConstructiveUnivariateFTAS12Core
open PNP.AT25ConstructiveSchwartzZippelCoding
open PNP.BussS12Witnessing (BussForm)
open PNP.S12FreeCutElimination (FullS12Proof FullS12ProofAx)
open PNP.APC1ApproxCounting
  (APC1Proof DWPHPWitness MapsOnto dwphpForm dwphpBody surjForm
    apc1_refutes_surjection apc1_dwphp_codomain apc1_dwphp_elim)
open PNP.ConstructiveKarpLipton
  (emptyOracle evalPure ComputesSlice HasCircuitOfBitSize InPPoly inP_implies_inPPoly)
open PNP.CLO25UniformRefuterSubexpNPTheorem
  (evaluate_eq_of_evalTransducer_singleton)

/-! ## Section 1: Clocked `PV`-Definable Circuit Classes & Integer Hybrid-Walk Coding -/

/-- **Clocked `PV`-Definable Class of Algebraic Circuits (Atserias–Tzameret Def. 3.1):**
A binary circuit decoder `decodeWord : BWord → BWord` backed by a genuinely clocked
`CorePolyTimeFn` witness (hence `BMPolyTimeFn`, `InPV1Func`, and `S12Sigma1bWitnessableFn`).
On input `pairWord (pairWord e (pairWord (unaryNat n) (pairWord (unaryNat d) (unaryNat s)))) x`,
`decodeWord` outputs the canonical encoding `encodeAlgCircuitNW C` of a circuit in the
parameterized slice `C_e(n, d, s, m)`. -/
structure DefinableCircuitClass where
  -- Clocked binary decoder mapping `(e, (n, (d, s)), x)` to an encoded algebraic circuit.
  decodeWord : BWord → BWord
  -- Genuine clocked polynomial-time witness for `decodeWord`.
  hcore : CorePolyTimeFn decodeWord

/-- Every `DefinableCircuitClass` decoder is simultaneously `BMPolyTimeFn`, `InPV1Func`, and
`S12Sigma1bWitnessableFn`. -/
theorem DefinableCircuitClass.toPV1AndS12 (Cl : DefinableCircuitClass) :
    BMPolyTimeFn Cl.decodeWord ∧ InPV1Func Cl.decodeWord ∧
      S12Sigma1bWitnessableFn Cl.decodeWord :=
  corePolyTimeFn_to_pv1_and_s12 Cl.hcore

/-- Canonical parameter header `pairWord e (pairWord (unaryNat n) (pairWord (unaryNat d)
(unaryNat s)))` passed to `DefinableCircuitClass.decodeWord`. -/
def classHeaderW (e : BWord) (n d s : Nat) : BWord :=
  pairWord e (pairWord (unaryNat n) (pairWord (unaryNat d) (unaryNat s)))

/-- Membership of an `n`-variable integer algebraic circuit `C` in the parameterized slice
`C_e(n, d, s, m)` of a clocked definable circuit class `Cl`: there exists an `m`-bit description
`x` whose decoded word equals `encodeAlgCircuitNW C`, and `C` is well-formed with syntactic
degree `at25MaxDeg C ≤ d` and gate count `C.size ≤ s`. -/
def InClassSlice (Cl : DefinableCircuitClass) (e : BWord) (n d s m : Nat)
    (C : AlgCircuit ℤ n) : Prop :=
  ∃ x : BWord, x.length = m ∧ C.WellFormed = true ∧ at25MaxDeg C ≤ d ∧ C.size ≤ s ∧
    encodeAlgCircuitNW C = Cl.decodeWord (pairWord (classHeaderW e n d s) x)

/-- Concrete universal clocked circuit class `Ckt(n, d, s)`: the description `x` directly encodes
the circuit (so `decodeWord` projects `sndWord`). -/
def cktClass : DefinableCircuitClass where
  decodeWord := sndWord
  hcore := core_snd

/-- Every well-formed circuit `C` with `at25MaxDeg C ≤ d` and `C.size ≤ s` belongs to the
universal slice `InClassSlice cktClass e n d s (encodeAlgCircuitNW C).length C`. -/
theorem cktClass_mem {n d s : Nat} (e : BWord) (C : AlgCircuit ℤ n)
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d) (hsize : C.size ≤ s) :
    InClassSlice cktClass e n d s (encodeAlgCircuitNW C).length C :=
  ⟨encodeAlgCircuitNW C, rfl, hwf, hdeg, hsize, by simp [cktClass]⟩

/-- Concrete clocked circuit class `cktTaggedClass` for `Theorem 4.6` (`PIT ∈ P/poly`): the
description `x = pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n)` carries
the circuit together with its unary degree and arity tags, and `decodeWord` projects
`fstWord (fstWord (sndWord inp))`. -/
def cktTaggedClass : DefinableCircuitClass where
  decodeWord := fun u => fstWord (fstWord (sndWord u))
  hcore := core_fst_of (core_fst_of core_snd)

/-- Every well-formed circuit `C` with `at25MaxDeg C ≤ d` and `C.size ≤ s` belongs to
`cktTaggedClass` at description length `L_x = (pairWord (pairWord (encodeAlgCircuitNW C)
(unaryNat d)) (unaryNat n)).length`. -/
theorem cktTaggedClass_mem {n d s : Nat} (e : BWord) (C : AlgCircuit ℤ n)
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d) (hsize : C.size ≤ s) :
    let xW := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n)
    InClassSlice cktTaggedClass e n d s xW.length C :=
  ⟨pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n), rfl,
    hwf, hdeg, hsize, by simp [cktTaggedClass]⟩

/-- Hybrid point interpolating from an arbitrary integer non-root `a : Fin n → ℤ` to a grid
point `b : Fin n → Nat`: first `k` coordinates use `(b j : ℤ)`, remaining coordinates use
`a j`. -/
def hybridPointZ {n : Nat} (a : Fin n → ℤ) (b : Fin n → Nat) (k : Nat) : Fin n → ℤ :=
  fun j => if j.val < k then (b j : ℤ) else a j

/-- `hybridPointZ a b 0 = a`. -/
@[simp] theorem hybridPointZ_zero {n : Nat} (a : Fin n → ℤ) (b : Fin n → Nat) :
    hybridPointZ a b 0 = a := by
  funext j; simp [hybridPointZ]

/-- `hybridPointZ a b n = fun j => (b j : ℤ)`. -/
@[simp] theorem hybridPointZ_end {n : Nat} (a : Fin n → ℤ) (b : Fin n → Nat) :
    hybridPointZ a b n = fun j => (b j : ℤ) := by
  funext j; simp [hybridPointZ, j.isLt]

/-- One-dimensional gate slice substituting `hybridPointZ a b k.val` for every variable `j ≠ k`. -/
def sliceGateZ {n : Nat} (a : Fin n → ℤ) (b : Fin n → Nat) (k : Fin n) :
    AlgGate ℤ n → AlgGate ℤ 1
  | .const c => .const c
  | .var j => if j = k then .var 0 else .const (hybridPointZ a b k.val j)
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- One-dimensional circuit slice `P_{k,a,b}(t) = C(b_0, ..., b_{k-1}, t, a_{k+1}, ..., a_{n-1})`
for an arbitrary integer witness `a : Fin n → ℤ`. -/
def sliceCircuitZ {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat) (k : Fin n) :
    AlgCircuit ℤ 1 :=
  ⟨C.gates.map (sliceGateZ a b k), C.out⟩

/-- `sliceCircuitZ` preserves circuit well-formedness. -/
theorem sliceCircuitZ_wellFormed {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat)
    (k : Fin n) (hwf : C.WellFormed = true) : (sliceCircuitZ C a b k).WellFormed = true := by
  have hgen : ∀ (m : Nat) (gs : List (AlgGate ℤ n)),
      algGatesValid m gs = true → algGatesValid m (gs.map (sliceGateZ a b k)) = true := by
    intro m gs; induction gs generalizing m with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro h; simp only [algGatesValid, Bool.and_eq_true] at h
        simp only [List.map_cons, algGatesValid, Bool.and_eq_true]
        refine ⟨?_, ih (m + 1) h.2⟩
        cases g with
        | const _ => rfl
        | var j => by_cases hjk : j = k <;> simp [sliceGateZ, AlgGate.valid, hjk]
        | add u v => simpa [sliceGateZ, AlgGate.valid] using h.1
        | mul u v => simpa [sliceGateZ, AlgGate.valid] using h.1
  unfold AlgCircuit.WellFormed at hwf ⊢
  unfold sliceCircuitZ
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map] at hwf ⊢
  exact ⟨hgen 0 C.gates hwf.1, hwf.2⟩

/-- Exact evaluation semantics of `sliceCircuitZ`: evaluating at `t : ℤ` equals evaluating `C` at
the updated hybrid point `Function.update (hybridPointZ a b k.val) k t`. -/
theorem sliceCircuitZ_eval {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat)
    (k : Fin n) (t : ℤ) :
    (sliceCircuitZ C a b k).eval (fun _ => t) =
      C.eval (Function.update (hybridPointZ a b k.val) k t) := by
  let env : Fin n → ℤ := Function.update (hybridPointZ a b k.val) k t
  have hgen : ∀ (vals : List ℤ) (gs : List (AlgGate ℤ n)),
      evalAlgGates (RingHom.id ℤ) (fun _ => t) vals (gs.map (sliceGateZ a b k)) =
        evalAlgGates (RingHom.id ℤ) env vals gs := by
    intro vals gs; induction gs generalizing vals with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, evalAlgGates]
        have hg : evalAlgGate (RingHom.id ℤ) (fun _ => t) vals (sliceGateZ a b k g) =
            evalAlgGate (RingHom.id ℤ) env vals g := by
          cases g with
          | const c => rfl
          | var j =>
              by_cases hjk : j = k
              · subst hjk; simp [sliceGateZ, evalAlgGate, env]
              · simp [sliceGateZ, evalAlgGate, env, hjk]
          | add u v => rfl
          | mul u v => rfl
        rw [hg, ih]
  unfold AlgCircuit.eval AlgCircuit.evalHom sliceCircuitZ
  rw [hgen [] C.gates]

/-- At `t = a k`, `sliceCircuitZ C a b k` evaluates to `C.eval (hybridPointZ a b k.val)`. -/
theorem sliceCircuitZ_eval_at_a {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat)
    (k : Fin n) :
    (sliceCircuitZ C a b k).eval (fun _ => a k) = C.eval (hybridPointZ a b k.val) := by
  rw [sliceCircuitZ_eval]
  congr 1; funext j
  by_cases hjk : j = k
  · subst hjk; simp [hybridPointZ]
  · simp [hjk]

/-- At `t = (b k : ℤ)`, `sliceCircuitZ C a b k` evaluates to
`C.eval (hybridPointZ a b (k.val + 1))`. -/
theorem sliceCircuitZ_eval_at_b {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat)
    (k : Fin n) :
    (sliceCircuitZ C a b k).eval (fun _ => (b k : ℤ)) =
      C.eval (hybridPointZ a b (k.val + 1)) := by
  rw [sliceCircuitZ_eval]
  congr 1; funext j
  by_cases hjk : j = k
  · subst hjk; simp [hybridPointZ]
  · simp only [Function.update_of_ne hjk, hybridPointZ]
    have hiff : j.val < k.val ↔ j.val < k.val + 1 := by
      have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      omega
    simp [hiff]

/-- The formal degree of `sliceCircuitZ C a b k` equals the individual degree `indivDeg C k`. -/
theorem sliceCircuitZ_formalDegree_eq {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ)
    (b : Fin n → Nat) (k : Fin n) :
    (sliceCircuitZ C a b k).formalDegree = indivDeg C k := by
  have hgen : ∀ (degs : List Nat) (gs : List (AlgGate ℤ n)),
      evalGateDegs degs (gs.map (sliceGateZ a b k)) = evalIndivDegs k degs gs := by
    intro degs gs; induction gs generalizing degs with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, evalGateDegs, evalIndivDegs]
        have hg : evalGateDeg degs (sliceGateZ a b k g) = evalIndivDegGate k degs g := by
          cases g with
          | const _ => rfl
          | var j => by_cases hjk : j = k <;> simp [sliceGateZ, evalGateDeg, evalIndivDegGate, hjk]
          | add _ _ => rfl
          | mul _ _ => rfl
        rw [hg, ih]
  unfold AlgCircuit.formalDegree indivDeg sliceCircuitZ
  rw [hgen [] C.gates]

/-- `sliceCircuitZ` depends only on coordinates `j ≠ k` of `b`. -/
theorem sliceCircuitZ_insertCoord_dropCoord {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ)
    (b : Fin n → Nat) {k : Nat} (hk : k < n) (v : Nat) :
    sliceCircuitZ C a (insertCoord (dropCoord b k) k v) ⟨k, hk⟩ =
      sliceCircuitZ C a b ⟨k, hk⟩ := by
  unfold sliceCircuitZ; congr 1
  refine List.map_congr_left fun g _ => ?_
  cases g with
  | const _ => rfl
  | var j =>
      by_cases hjk : j = ⟨k, hk⟩
      · simp [sliceGateZ, hjk]
      · simp only [sliceGateZ, hjk, ↓reduceIte]
        congr 1; unfold hybridPointZ
        by_cases hlt : j.val < k
        · have hlt' : j.val < n - 1 := by omega
          simp [hlt, hlt', insertCoord, dropCoord]
        · simp [hlt]
  | add _ _ => rfl
  | mul _ _ => rfl

/-- First coordinate `k < n` where the integer hybrid walk transitions from nonzero to zero. -/
def findPivotZ {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat) : Nat :=
  ((List.range n).find? fun k =>
    decide (C.eval (hybridPointZ a b k) ≠ 0) &&
    decide (C.eval (hybridPointZ a b (k + 1)) = 0)).getD n

/-- Pivot existence along the integer hybrid walk whenever `C.eval a ≠ 0` and `evalGrid C b = 0`. -/
theorem findPivotZ_spec {n : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat)
    (ha : C.eval a ≠ 0) (hb : evalGrid C b = 0) :
    let k := findPivotZ C a b
    k < n ∧ C.eval (hybridPointZ a b k) ≠ 0 ∧ C.eval (hybridPointZ a b (k + 1)) = 0 := by
  let pred : Nat → Bool := fun k =>
    decide (C.eval (hybridPointZ a b k) ≠ 0) &&
    decide (C.eval (hybridPointZ a b (k + 1)) = 0)
  have hex : ∃ k < n, pred k = true := by
    have hstep : ∀ m ≤ n, C.eval (hybridPointZ a b m) = 0 → ∃ k < m, pred k = true := by
      intro m; induction m with
      | zero => intro _ h0; rw [hybridPointZ_zero] at h0; exact absurd h0 ha
      | succ m' ih =>
          intro hm h0
          by_cases hm' : C.eval (hybridPointZ a b m') = 0
          · rcases ih (by omega) hm' with ⟨k, hk, hpk⟩
            exact ⟨k, by omega, hpk⟩
          · exact ⟨m', Nat.lt_succ_self _, by simp [pred, hm', h0]⟩
    exact hstep n (Nat.le_refl _) (by simpa [evalGrid] using hb)
  rcases hex with ⟨k₀, hk₀, hpk₀⟩
  cases hf : (List.range n).find? pred with
  | none =>
      have hfalse := (List.find?_eq_none.mp hf) k₀ (List.mem_range.mpr hk₀)
      simp [hpk₀] at hfalse
  | some k =>
      have hk_mem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hpk := List.find?_some hf
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpk
      unfold findPivotZ
      change ((List.range n).find? pred).getD n < n ∧
        C.eval (hybridPointZ a b (((List.range n).find? pred).getD n)) ≠ 0 ∧
        C.eval (hybridPointZ a b (((List.range n).find? pred).getD n + 1)) = 0
      rw [hf]; exact ⟨hk_mem, hpk.1, hpk.2⟩

/-- Hybrid-walk encoder for arbitrary integer witness `a : Fin n → ℤ`. -/
def encSZInt {n : Nat} (C : AlgCircuit ℤ n) (d q : Nat) (a : Fin n → ℤ) (b : Fin n → Nat) :
    Nat × Nat × (Fin (n - 1) → Nat) :=
  let k := findPivotZ C a b
  if hk : k < n then
    let S := sliceCircuitZ C a b ⟨k, hk⟩
    let Q := extractUniPoly S d
    let i := (uniRootsList Q q).idxOf (b ⟨k, hk⟩)
    (k, i, dropCoord b k)
  else (0, 0, fun _ => 0)

/-- Hybrid-walk decoder for arbitrary integer witness `a : Fin n → ℤ`. -/
def decSZInt {n : Nat} (C : AlgCircuit ℤ n) (d q : Nat) (a : Fin n → ℤ)
    (code : Nat × Nat × (Fin (n - 1) → Nat)) : Fin n → Nat :=
  let k := code.1; let i := code.2.1; let c := code.2.2
  if hk : k < n then
    let bDummy := insertCoord c k 0
    let S := sliceCircuitZ C a bDummy ⟨k, hk⟩
    let Q := extractUniPoly S d
    let v := uniRootEnum Q q i
    insertCoord c k v
  else fun _ => 0

/-- Exact left-inverse law for `(encSZInt, decSZInt)` for arbitrary integer witness `a ∈ ℤ^n`. -/
theorem decSZInt_encSZInt_eq {n d q : Nat} (C : AlgCircuit ℤ n) (a : Fin n → ℤ) (b : Fin n → Nat)
    (hwf : C.WellFormed = true) (hdeg : maxIndivDeg C ≤ d) (hbq : ∀ j, b j < q)
    (ha : C.eval a ≠ 0) (hb : evalGrid C b = 0) :
    let code := encSZInt C d q a b
    code.1 < n ∧ code.2.1 < d ∧ (∀ j, code.2.2 j < q) ∧ decSZInt C d q a code = b := by
  obtain ⟨hk, hne, hz⟩ := findPivotZ_spec C a b ha hb
  set k := findPivotZ C a b
  let S := sliceCircuitZ C a b ⟨k, hk⟩
  have hSwf : S.WellFormed = true := sliceCircuitZ_wellFormed C a b ⟨k, hk⟩ hwf
  have hSdeg : S.formalDegree ≤ d := by
    rw [sliceCircuitZ_formalDegree_eq]
    exact Nat.le_trans (indivDeg_le_maxIndivDeg C ⟨k, hk⟩) hdeg
  obtain ⟨hQ_in, hQeval⟩ := at25_lemma38_univariate_coeff_extraction S d hSwf hSdeg
  set Q := extractUniPoly S d
  have hQ_a : evalUniPoly Q (a ⟨k, hk⟩) ≠ 0 := by
    rw [hQeval, sliceCircuitZ_eval_at_a]; exact hne
  have hQ_b : evalUniPoly Q (b ⟨k, hk⟩ : ℤ) = 0 := by
    rw [hQeval, sliceCircuitZ_eval_at_b]; exact hz
  have hQnz : IsNonzeroUniPoly Q := by
    by_contra h0
    have hall : ∀ j < Q.length, uniCoeff Q j = 0 := by
      intro j hj; by_contra hcj; exact h0 ⟨j, hj, hcj⟩
    have hev0 : evalUniPoly Q (a ⟨k, hk⟩) = 0 := by
      rw [evalUniPoly_eq_sum]; unfold evalUniPolySum
      have hz' : ∀ m ≤ Q.length,
          (List.range m).foldl (fun acc j => acc + uniCoeff Q j * (a ⟨k, hk⟩) ^ j) 0 = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ m' ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ih (by omega), hall m' (by omega)]; ring
      exact hz' Q.length (Nat.le_refl _)
    exact hQ_a hev0
  have hQ_len : (uniRootsList Q q).length ≤ d := by
    let sQ := Q.foldl (fun m c => max m (intBitLen c)) 0
    have hle_max : ∀ (L : List ℤ) (acc : Nat) (x : ℤ), x ∈ L →
        intBitLen x ≤ L.foldl (fun m c => max m (intBitLen c)) acc := by
      intro L; induction L with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
          intro acc x hx
          have hmono : ∀ (M : List ℤ) (a1 a2 : Nat), a1 ≤ a2 →
              M.foldl (fun m c => max m (intBitLen c)) a1 ≤
                M.foldl (fun m c => max m (intBitLen c)) a2 := by
            intro M; induction M with
            | nil => intro _ _ h; exact h
            | cons z zs ihM => intro a1 a2 h; exact ihM _ _ (max_le_max h (Nat.le_refl _))
          have hge : ∀ (M : List ℤ) (a0 : Nat), a0 ≤ M.foldl (fun m c => max m (intBitLen c)) a0 := by
            intro M; induction M with
            | nil => intro _; exact Nat.le_refl _
            | cons z zs ihM => intro a0; exact Nat.le_trans (le_max_left _ _) (ihM _)
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact Nat.le_trans (le_max_right _ _) (hge ys _)
          · exact ih _ _ hxt
    have hQS : InUniPolyS d sQ Q := by
      refine ⟨hQ_in, fun j hj => ?_⟩
      have hmem : uniCoeff Q j ∈ Q := by
        have hlt : j < Q.length := by rw [hQ_in]; omega
        simp only [uniCoeff, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      exact hle_max Q 0 (uniCoeff Q j) hmem
    exact (at25_lemma34_univariate_fta_surj d q sQ d (Nat.le_refl d) Q
      (by simpa [synthBitBound] using hQS) hQnz).1
  have hmem : b ⟨k, hk⟩ ∈ uniRootsList Q q := by
    unfold uniRootsList
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hbq ⟨k, hk⟩), by simp [hQ_b]⟩
  set i := (uniRootsList Q q).idxOf (b ⟨k, hk⟩)
  have hidx_lt_len : i < (uniRootsList Q q).length := List.idxOf_lt_length_iff.mpr hmem
  have hidx_lt_d : i < d := Nat.lt_of_lt_of_le hidx_lt_len hQ_len
  have hval_eq : uniRootEnum Q q i = b ⟨k, hk⟩ := by
    simp only [uniRootEnum, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hidx_lt_len, Option.getD_some]
    exact List.getElem_idxOf hidx_lt_len
  have hcode : encSZInt C d q a b = (k, i, dropCoord b k) := by
    unfold encSZInt; simp [k, hk, S, Q, i]
  rw [hcode]
  refine ⟨hk, hidx_lt_d, dropCoord_lt hbq k, ?_⟩
  unfold decSZInt; simp only [hk, ↓reduceDIte]
  rw [sliceCircuitZ_insertCoord_dropCoord C a b hk 0]
  change insertCoord (dropCoord b k) k (uniRootEnum Q q i) = b
  rw [hval_eq, insertCoord_dropCoord b hk]

/-! ## Section 2: Constructive `dWPHP` Functionals, Mixed-Radix Codecs, & Lemma 4.2 -/

/-- **Constructive Dual Weak Pigeonhole Functional (`DWPHPWitnessFunctional`):**
Given any `1 ≤ a`, `2 * a ≤ b`, and `f : Nat → Nat`, produces an explicit element `y < b`
outside `f([0, a))`. Parameterizing Lemma 4.2 and Theorem 4.4 by `DWPHPWitnessFunctional`
makes the reduction completely constructive and independent of classical choice. -/
def DWPHPWitnessFunctional : Type :=
  (a b : Nat) → (f : Nat → Nat) → 1 ≤ a → 2 * a ≤ b →
    { y : Nat // y < b ∧ ∀ x, x < a → f x ≠ y }

/-- Standard-model constructive (choice-free) instantiation of `DWPHPWitnessFunctional`:
searches `[0, b)` in order for the first `y` not hit by `f([0, a))`. -/
def stdDWPHPWitnessFunctional : DWPHPWitnessFunctional := fun a b f _ hab =>
  let pred : Nat → Bool := fun y => !((List.range a).any (fun x => decide (f x = y)))
  have hex : ∃ y < b, pred y = true := by
    rcases PNP.APC1ApproxCounting.dwphp_witness_exists a f b (by omega) with ⟨y, hyb, hne⟩
    refine ⟨y, hyb, ?_⟩
    simp only [pred, Bool.not_eq_true', List.any_eq_false, List.mem_range, decide_eq_true_eq]
    exact fun x hx => hne x hx
  have hsome : ((List.range b).find? pred).isSome = true := by
    rcases hex with ⟨y, hyb, hpy⟩
    cases hf : (List.range b).find? pred with
    | some _ => rfl
    | none =>
        have hfalse := (List.find?_eq_none.mp hf) y (List.mem_range.mpr hyb)
        simp [hpy] at hfalse
  let y := ((List.range b).find? pred).get hsome
  have hfy : (List.range b).find? pred = some y := Option.some_get hsome |>.symm
  ⟨y, List.mem_range.mp (List.mem_of_find?_eq_some hfy), fun x hx => by
    have hpy := List.find?_some hfy
    simp only [pred, Bool.not_eq_true', List.any_eq_false, List.mem_range,
      decide_eq_true_eq] at hpy
    exact hpy x hx⟩

/-- Mixed-radix encoder for tuples `x : Fin k → Nat` in base `q`. -/
def encodeTuple (q : Nat) : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, x => x 0 + q * encodeTuple q (fun j => x j.succ)

/-- Mixed-radix decoder for tuples `Fin k → Nat` in base `q`. -/
def decodeTuple (q : Nat) : (k : Nat) → Nat → (Fin k → Nat)
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, idx => fun j =>
      Fin.cases (idx % q) (fun j' => decodeTuple q k (idx / q) j') j

/-- `encodeTuple q x < q ^ k` whenever every coordinate satisfies `x j < q`. -/
theorem encodeTuple_lt {q : Nat} : ∀ {k : Nat} (x : Fin k → Nat),
    (∀ j, x j < q) → encodeTuple q x < q ^ k
  | 0, _, _ => by simp [encodeTuple]
  | k + 1, x, hx => by
      simp only [encodeTuple, pow_succ']
      have hih : encodeTuple q (fun j => x j.succ) < q ^ k :=
        encodeTuple_lt (fun j => x j.succ) (fun j => hx j.succ)
      have h0 : x 0 < q := hx 0
      have hmul : q * (encodeTuple q (fun j => x j.succ) + 1) ≤ q * q ^ k :=
        Nat.mul_le_mul_left q hih
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

/-- Every coordinate of `decodeTuple q k idx` is strictly less than `q` when `1 ≤ q`. -/
theorem decodeTuple_lt {q : Nat} (hq : 1 ≤ q) : ∀ (k idx : Nat) (j : Fin k),
    decodeTuple q k idx j < q
  | 0, _, j => Fin.elim0 j
  | k + 1, idx, j => by
      refine Fin.cases ?_ ?_ j
      · simpa [decodeTuple] using Nat.mod_lt idx (by omega : 0 < q)
      · intro j'; simpa [decodeTuple] using decodeTuple_lt hq k (idx / q) j'

/-- Exact left-inverse law `decodeTuple q k (encodeTuple q x) = x` on `[0, q)^k`. -/
theorem decodeTuple_encodeTuple {q : Nat} : ∀ {k : Nat} (x : Fin k → Nat),
    (∀ j, x j < q) → decodeTuple q k (encodeTuple q x) = x
  | 0, x, _ => by funext j; exact Fin.elim0 j
  | k + 1, x, hx => by
      have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) (hx 0)
      funext j
      refine Fin.cases ?_ ?_ j
      · simp only [decodeTuple, encodeTuple, Fin.cases_zero,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0)]
      · intro j'
        have hdiv : (x 0 + q * encodeTuple q (fun i => x i.succ)) / q =
            encodeTuple q (fun i => x i.succ) := by
          rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (hx 0), Nat.zero_add]
        simp only [decodeTuple, encodeTuple, Fin.cases_succ, hdiv]
        exact congrFun (decodeTuple_encodeTuple (fun i => x i.succ) (fun i => hx i.succ)) j'

/-- Exact right-inverse law `encodeTuple q (decodeTuple q k idx) = idx` for `idx < q ^ k`. -/
theorem encodeTuple_decodeTuple {q : Nat} (hq : 1 ≤ q) : ∀ (k idx : Nat),
    idx < q ^ k → encodeTuple q (decodeTuple q k idx) = idx
  | 0, idx, h => by simp only [pow_zero] at h; simp [encodeTuple]; omega
  | k + 1, idx, h => by
      have hdiv : idx / q < q ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
        simpa [pow_succ, Nat.mul_comm] using h
      simp only [encodeTuple, decodeTuple, Fin.cases_zero, Fin.cases_succ]
      rw [encodeTuple_decodeTuple hq k (idx / q) hdiv]
      simpa [Nat.add_comm] using Nat.div_add_mod idx q

/-- Encode a single Schwartz–Zippel code `(k, i, c) ∈ [n] × [d] × S_q^{n-1}` into
`[n * d * q ^ (n - 1)]`. -/
def encodeSZCode (n d q : Nat) (code : Nat × Nat × (Fin (n - 1) → Nat)) : Nat :=
  encodeTuple q code.2.2 + q ^ (n - 1) * (code.2.1 + d * code.1)

/-- Decode an index in `[n * d * q ^ (n - 1)]` back to `[n] × [d] × S_q^{n-1}`. -/
def decodeSZCode (n d q : Nat) (idx : Nat) : Nat × Nat × (Fin (n - 1) → Nat) :=
  let B := q ^ (n - 1)
  let c := decodeTuple q (n - 1) (idx % B)
  let hi := idx / B
  (hi / d, hi % d, c)

/-- `encodeSZCode` lands strictly below `n * d * q ^ (n - 1)`. -/
theorem encodeSZCode_lt {n d q : Nat} {code : Nat × Nat × (Fin (n - 1) → Nat)}
    (hk : code.1 < n) (hi : code.2.1 < d) (hc : ∀ j, code.2.2 j < q) :
    encodeSZCode n d q code < n * d * q ^ (n - 1) := by
  have h1 : encodeTuple q code.2.2 < q ^ (n - 1) := encodeTuple_lt code.2.2 hc
  have h2 : code.2.1 + d * code.1 < n * d := by
    have hm : d * (code.1 + 1) ≤ d * n := Nat.mul_le_mul_left d hk
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d n] at hm
    omega
  have h3 : q ^ (n - 1) * (code.2.1 + d * code.1 + 1) ≤ q ^ (n - 1) * (n * d) :=
    Nat.mul_le_mul_left _ h2
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (q ^ (n - 1)) (n * d)] at h3
  unfold encodeSZCode; omega

/-- `decodeSZCode` is the exact left inverse of `encodeSZCode` on valid codes. -/
theorem decodeSZCode_encodeSZCode {n d q : Nat} {code : Nat × Nat × (Fin (n - 1) → Nat)}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hi : code.2.1 < d) (hc : ∀ j, code.2.2 j < q) :
    decodeSZCode n d q (encodeSZCode n d q code) = code := by
  have hB : 0 < q ^ (n - 1) := Nat.pos_of_ne_zero (by positivity)
  have hct : encodeTuple q code.2.2 < q ^ (n - 1) := encodeTuple_lt code.2.2 hc
  have hmod : encodeSZCode n d q code % q ^ (n - 1) = encodeTuple q code.2.2 := by
    unfold encodeSZCode
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hct]
  have hdiv : encodeSZCode n d q code / q ^ (n - 1) = code.2.1 + d * code.1 := by
    unfold encodeSZCode
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hct, Nat.zero_add]
  unfold decodeSZCode; dsimp only
  rw [hmod, hdiv, decodeTuple_encodeTuple code.2.2 hc,
    Nat.add_mul_div_left _ _ (by omega : 0 < d), Nat.div_eq_of_lt hi, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- **Lemma 4.2 (Small Witnesses from `dWPHP`, Constructive):**
Given any `DWPHPWitnessFunctional` `W`, parameters `1 ≤ n`, `1 ≤ d`, `2 * d * n ≤ q`, and a
well-formed algebraic circuit `C : AlgCircuit ℤ n` with `maxIndivDeg C ≤ d` possessing an
arbitrary integer non-root `a : Fin n → ℤ` (`C.eval a ≠ 0`), constructs a small witness
`a' : Fin n → Nat` inside `S_q^n` (`∀ j, a' j < q`) with `evalGrid C a' ≠ 0`. -/
def at25_lemma42_small_witnesses_from_dwphp (W : DWPHPWitnessFunctional)
    {n d q : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 * d * n ≤ q)
    (C : AlgCircuit ℤ n) (hwf : C.WellFormed = true) (hdeg : maxIndivDeg C ≤ d)
    (a : Fin n → ℤ) (ha : C.eval a ≠ 0) :
    { a' : Fin n → Nat // (∀ j, a' j < q) ∧ evalGrid C a' ≠ 0 } :=
  let A := n * d * q ^ (n - 1)
  let B := q ^ n
  let f : Nat → Nat := fun idx => encodeTuple q (decSZInt C d q a (decodeSZCode n d q idx))
  have hqpos : 1 ≤ q := by nlinarith
  have hApos : 1 ≤ A := by
    have hp : 1 ≤ q ^ (n - 1) := Nat.one_le_pow _ _ hqpos
    have hnd : 1 ≤ n * d := Nat.mul_pos hn hd
    exact Nat.mul_pos hnd hp
  have h2AB : 2 * A ≤ B := by
    have hqn : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    dsimp only [A, B]; rw [hqn]
    have hmul : (2 * d * n) * q ^ (n - 1) ≤ q * q ^ (n - 1) :=
      Nat.mul_le_mul_right _ hq
    have hrew : 2 * (n * d * q ^ (n - 1)) = (2 * d * n) * q ^ (n - 1) := by ring
    rw [hrew]; exact hmul
  let wit := W A B f hApos h2AB
  let a' := decodeTuple q n wit.val
  have ha'lt : ∀ j, a' j < q := decodeTuple_lt hqpos n wit.val
  ⟨a', ha'lt, fun hz => by
    have hrec := decSZInt_encSZInt_eq C a a' hwf hdeg ha'lt ha hz
    set code := encSZInt C d q a a'
    have hidx_lt : encodeSZCode n d q code < A :=
      encodeSZCode_lt hrec.1 hrec.2.1 hrec.2.2.1
    have hhit : f (encodeSZCode n d q code) = wit.val := by
      dsimp only [f]
      rw [decodeSZCode_encodeSZCode hd hqpos hrec.2.1 hrec.2.2.1,
        hrec.2.2.2, encodeTuple_decodeTuple hqpos n wit.val wit.property.1]
    exact wit.property.2 (encodeSZCode n d q code) hidx_lt hhit⟩

/-- Standard-model corollary of Lemma 4.2: every nonzero algebraic circuit of individual degree
`≤ d` over `ℤ^n` has a non-root in `S_q^n` whenever `q ≥ 2 * d * n`. -/
theorem at25_lemma42_small_witnesses_exists {n d q : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 * d * n ≤ q)
    (C : AlgCircuit ℤ n) (hwf : C.WellFormed = true) (hdeg : maxIndivDeg C ≤ d)
    (ha : ∃ a : Fin n → ℤ, C.eval a ≠ 0) :
    ∃ a' : Fin n → Nat, (∀ j, a' j < q) ∧ evalGrid C a' ≠ 0 := by
  rcases ha with ⟨a, hne⟩
  let r := at25_lemma42_small_witnesses_from_dwphp stdDWPHPWitnessFunctional
    hn hd hq C hwf hdeg a hne
  exact ⟨r.val, r.property⟩

/-! ## Section 3: Exact Product-Domain Inequality, Clocked Generator, Lemma 4.3, & Theorem 4.4 -/

/-- **Exact Product-Domain `dWPHP` Inequality (Atserias–Tzameret Eq. 36 & Thm. 4.4):**
For `1 ≤ n`, `1 ≤ d`, `2 * d * n ≤ q`, and `m + n * bitLen q < r`, the codomain size `q^(n*r)`
is at least twice the product-domain size `2^m * (n * d)^r * q^((n - 1) * r + n)`. -/
theorem at25_product_dwphp_ineq {n d q m r : Nat}
    (hn : 1 ≤ n) (hq : 2 * d * n ≤ q) (hr : m + n * bitLen q < r) :
    2 * (2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n)) ≤ q ^ (n * r) := by
  have hqn : q ^ (n * r) = q ^ r * q ^ ((n - 1) * r) := by
    rw [← pow_add]; congr 1
    have hsplit : n = 1 + (n - 1) := by omega
    conv_lhs => rw [hsplit, Nat.add_mul, Nat.one_mul]
  have h2nd_le : 2 ^ r * (n * d) ^ r ≤ q ^ r := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) r
  have h2r_ge : 2 * 2 ^ m * (2 ^ bitLen q) ^ n ≤ 2 ^ r := by
    rw [← pow_succ', ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm (bitLen q) n]; omega)
  have hq_lt_pow : q < 2 ^ bitLen q :=
    (bitLen_le_iff_lt_two_pow q (bitLen q)).mp (Nat.le_refl _)
  have hq_pow_le : q ^ n ≤ (2 ^ bitLen q) ^ n :=
    Nat.pow_le_pow_left (Nat.le_of_lt hq_lt_pow) n
  have hmain : 2 * 2 ^ m * q ^ n * (n * d) ^ r ≤ q ^ r := by
    have h1 : 2 * 2 ^ m * q ^ n ≤ 2 ^ r :=
      Nat.le_trans (Nat.mul_le_mul_left _ hq_pow_le) h2r_ge
    exact Nat.le_trans (Nat.mul_le_mul_right ((n * d) ^ r) h1) h2nd_le
  rw [hqn, pow_add]
  have hstep := Nat.mul_le_mul_right (q ^ ((n - 1) * r)) hmain
  have hrew : 2 * (2 ^ m * (n * d) ^ r * (q ^ ((n - 1) * r) * q ^ n)) =
      2 * 2 ^ m * q ^ n * (n * d) ^ r * q ^ ((n - 1) * r) := by ring
  rw [hrew]; exact hstep

/-- **Negative Boundary Counterexample (`at25_product_dwphp_boundary_refutation`):**
At `n = 3, d = 2, q = 12, m = 5, r = 16`, we have `q = 2 * d * n = 12` and
`m + n * bitLen q = 5 + 3 * 4 = 17`, so `r = 16` violates `r > m + n * |q|` by 1, and indeed
the `2 * A ≤ B` product-domain inequality FAILS strictly (`2 * A > B`). -/
theorem at25_product_dwphp_boundary_refutation :
    bitLen 12 = 4 ∧ 5 + 3 * bitLen 12 = 17 ∧
    2 * (2 ^ 5 * (3 * 2) ^ 16 * 12 ^ ((3 - 1) * 16 + 3)) > 12 ^ (3 * 16) := by
  have hb : bitLen 12 = 4 := by
    have h1 : bitLen 12 ≤ 4 := (bitLen_le_iff_lt_two_pow 12 4).mpr (by decide)
    have h2 : ¬(bitLen 12 ≤ 3) := fun h => by
      have := (bitLen_le_iff_lt_two_pow 12 3).mp h; omega
    omega
  refine ⟨hb, by omega, ?_⟩
  norm_num

/-- Fixed-width binary word encoder `BWord → Nat` (LSB first). -/
def encodeWordBits : BWord → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * encodeWordBits bs

/-- Fixed-width binary word decoder `Nat → BWord` of exact length `m` (LSB first). -/
def decodeWordBits : Nat → Nat → BWord
  | 0, _ => []
  | m + 1, idx => (idx % 2 == 1) :: decodeWordBits m (idx / 2)

/-- `decodeWordBits m idx` always has exact length `m`. -/
@[simp] theorem decodeWordBits_length (m idx : Nat) : (decodeWordBits m idx).length = m := by
  induction m generalizing idx with
  | zero => rfl
  | succ m ih => simp [decodeWordBits, ih]

/-- `encodeWordBits w < 2 ^ w.length`. -/
theorem encodeWordBits_lt (w : BWord) : encodeWordBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [encodeWordBits]
  | cons b bs ih =>
      simp only [encodeWordBits, List.length_cons, pow_succ']
      cases b <;> simp <;> omega

/-- Exact left-inverse law `decodeWordBits w.length (encodeWordBits w) = w`. -/
theorem decodeWordBits_encodeWordBits (w : BWord) :
    decodeWordBits w.length (encodeWordBits w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [encodeWordBits, List.length_cons, decodeWordBits]
      cases b with
      | false =>
          simp [ih]
      | true =>
          have hm : (1 + 2 * encodeWordBits bs) % 2 = 1 := by omega
          have hd : (1 + 2 * encodeWordBits bs) / 2 = encodeWordBits bs := by omega
          simp [hm, hd, ih]

/-- Encode an `r`-tuple of grid points `H : Fin r → (Fin n → Nat)` into `[q ^ (n * r)]`. -/
def encodeHittingSet (q : Nat) {r n : Nat} (H : Fin r → (Fin n → Nat)) : Nat :=
  encodeTuple (q ^ n) (fun i => encodeTuple q (H i))

/-- Decode an index in `[q ^ (n * r)]` into an `r`-tuple `H : Fin r → (Fin n → Nat)`. -/
def decodeHittingSet (q r n : Nat) (idx : Nat) : Fin r → (Fin n → Nat) :=
  fun i => decodeTuple q n (decodeTuple (q ^ n) r idx i)

/-- Every entry of `decodeHittingSet q r n idx` lies in `S_q` when `1 ≤ q`. -/
theorem decodeHittingSet_lt {q : Nat} (hq : 1 ≤ q) (r n idx : Nat) :
    ∀ i j, decodeHittingSet q r n idx i j < q :=
  fun _ j => decodeTuple_lt hq n _ j

/-- Exact right-inverse law `encodeHittingSet q (decodeHittingSet q r n idx) = idx` on
`[0, q ^ (n * r))`. -/
theorem encodeHittingSet_decodeHittingSet {q : Nat} (hq : 1 ≤ q) (r n idx : Nat)
    (hidx : idx < q ^ (n * r)) :
    encodeHittingSet q (decodeHittingSet q r n idx) = idx := by
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
  have hlt : idx < (q ^ n) ^ r := by rwa [← pow_mul]
  unfold encodeHittingSet decodeHittingSet
  have hinner : (fun i => encodeTuple q (decodeTuple q n (decodeTuple (q ^ n) r idx i))) =
      decodeTuple (q ^ n) r idx := by
    funext i
    exact encodeTuple_decodeTuple hq n _ (decodeTuple_lt hqn_pos r idx i)
  rw [hinner, encodeTuple_decodeTuple hqn_pos r idx hlt]

/-- Encode a product-domain witness `(x, a, codes)` into `[2^m * (n*d)^r * q^((n-1)*r + n)]`. -/
def encodeGenDomain (n d q r : Nat)
    (x : BWord) (a : Fin n → Nat) (codes : Fin r → Nat × Nat × (Fin (n - 1) → Nat)) : Nat :=
  let M := n * d * q ^ (n - 1)
  let cIdx := encodeTuple M (fun i => encodeSZCode n d q (codes i))
  let aIdx := encodeTuple q a
  let xIdx := encodeWordBits x
  cIdx + M ^ r * (aIdx + q ^ n * xIdx)

/-- Decode an index in `[2^m * (n*d)^r * q^((n-1)*r + n)]` back to `(x, a, codes)`. -/
def decodeGenDomain (n d q m r : Nat) (idx : Nat) :
    BWord × (Fin n → Nat) × (Fin r → Nat × Nat × (Fin (n - 1) → Nat)) :=
  let M := n * d * q ^ (n - 1)
  let cRaw := decodeTuple M r (idx % M ^ r)
  let rest := idx / M ^ r
  let a := decodeTuple q n (rest % q ^ n)
  let x := decodeWordBits m (rest / q ^ n)
  (x, a, fun i => decodeSZCode n d q (cRaw i))

/-- `encodeGenDomain` lands strictly below `2^m * (n * d)^r * q^((n - 1) * r + n)`. -/
theorem encodeGenDomain_lt {n d q m r : Nat}
    {x : BWord} (hx : x.length = m) {a : Fin n → Nat} (ha : ∀ j, a j < q)
    {codes : Fin r → Nat × Nat × (Fin (n - 1) → Nat)}
    (hc : ∀ i, (codes i).1 < n ∧ (codes i).2.1 < d ∧ ∀ j, (codes i).2.2 j < q) :
    encodeGenDomain n d q r x a codes <
      2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n) := by
  set M := n * d * q ^ (n - 1)
  have h1 : encodeTuple M (fun i => encodeSZCode n d q (codes i)) < M ^ r :=
    encodeTuple_lt _ fun i => encodeSZCode_lt (hc i).1 (hc i).2.1 (hc i).2.2
  have h2 : encodeTuple q a < q ^ n := encodeTuple_lt a ha
  have h3 : encodeWordBits x < 2 ^ m := by rw [← hx]; exact encodeWordBits_lt x
  have h4 : encodeTuple q a + q ^ n * encodeWordBits x < 2 ^ m * q ^ n := by
    have hm : q ^ n * (encodeWordBits x + 1) ≤ q ^ n * 2 ^ m := Nat.mul_le_mul_left _ h3
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (q ^ n) (2 ^ m)] at hm
    omega
  have h5 : M ^ r * (encodeTuple q a + q ^ n * encodeWordBits x + 1) ≤
      M ^ r * (2 ^ m * q ^ n) := Nat.mul_le_mul_left _ h4
  rw [Nat.mul_add, Nat.mul_one] at h5
  have hMr : M ^ r * (2 ^ m * q ^ n) = 2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n) := by
    dsimp only [M]
    rw [Nat.mul_pow, ← pow_mul, pow_add]; ring
  rw [hMr] at h5
  unfold encodeGenDomain; dsimp only
  have h6 : encodeTuple M (fun i => encodeSZCode n d q (codes i)) +
      M ^ r * (encodeTuple q a + q ^ n * encodeWordBits x) <
      M ^ r + M ^ r * (encodeTuple q a + q ^ n * encodeWordBits x) :=
    Nat.add_lt_add_right h1 _
  dsimp only [M] at h5 h6
  omega

/-- `decodeGenDomain` is the exact left inverse of `encodeGenDomain` on valid triples. -/
theorem decodeGenDomain_encodeGenDomain {n d q m r : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 1 ≤ q)
    {x : BWord} (hx : x.length = m) {a : Fin n → Nat} (ha : ∀ j, a j < q)
    {codes : Fin r → Nat × Nat × (Fin (n - 1) → Nat)}
    (hc : ∀ i, (codes i).1 < n ∧ (codes i).2.1 < d ∧ ∀ j, (codes i).2.2 j < q) :
    decodeGenDomain n d q m r (encodeGenDomain n d q r x a codes) = (x, a, codes) := by
  set M := n * d * q ^ (n - 1)
  have hMpos : 0 < M := Nat.mul_pos (Nat.mul_pos hn hd) (Nat.pos_of_ne_zero (by positivity))
  have hMr_pos : 0 < M ^ r := Nat.pos_of_ne_zero (by positivity)
  have hqn_pos : 0 < q ^ n := Nat.pos_of_ne_zero (by positivity)
  have hc_lt : encodeTuple M (fun i => encodeSZCode n d q (codes i)) < M ^ r :=
    encodeTuple_lt _ fun i => encodeSZCode_lt (hc i).1 (hc i).2.1 (hc i).2.2
  have ha_lt : encodeTuple q a < q ^ n := encodeTuple_lt a ha
  have hmod1 : encodeGenDomain n d q r x a codes % M ^ r =
      encodeTuple M (fun i => encodeSZCode n d q (codes i)) := by
    unfold encodeGenDomain; dsimp only
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
  have hdiv1 : encodeGenDomain n d q r x a codes / M ^ r =
      encodeTuple q a + q ^ n * encodeWordBits x := by
    unfold encodeGenDomain; dsimp only
    rw [Nat.add_mul_div_left _ _ hMr_pos, Nat.div_eq_of_lt hc_lt, Nat.zero_add]
  unfold decodeGenDomain; dsimp only
  rw [hmod1, hdiv1,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt,
    Nat.add_mul_div_left _ _ hqn_pos, Nat.div_eq_of_lt ha_lt, Nat.zero_add,
    ← hx, decodeWordBits_encodeWordBits x, decodeTuple_encodeTuple a ha,
    decodeTuple_encodeTuple _ (fun i => encodeSZCode_lt (hc i).1 (hc i).2.1 (hc i).2.2)]
  congr 1; congr 1; funext i
  exact decodeSZCode_encodeSZCode hd hq (hc i).2.1 (hc i).2.2

/-- Canonical word encoding of an `r`-tuple of Schwartz–Zippel codes. -/
def encodeCodesW {n r : Nat} (codes : Fin r → Nat × Nat × (Fin (n - 1) → Nat)) : BWord :=
  encodePairList ((List.finRange r).map fun i =>
    pairWord (unaryNat (codes i).1)
      (pairWord (unaryNat (codes i).2.1) (encodePointW (codes i).2.2)))

/-- Canonical word encoding of a hitting set `H : Fin r → (Fin n → Nat)`. -/
def encodeHittingSetW {r n : Nat} (H : Fin r → (Fin n → Nat)) : BWord :=
  encodePairList ((List.finRange r).map fun i => encodePointW (H i))

/-- Decode a point word back to `Fin n → Nat`. -/
def decodePointW (n : Nat) (w : BWord) : Fin n → Nat :=
  fun j => decodeNatB (pairListNthW w (unaryNat j.val))

/-- `decodePointW` is the exact left inverse of `encodePointW`. -/
theorem decodePointW_encodePointW {n : Nat} (p : Fin n → Nat) :
    decodePointW n (encodePointW p) = p := by
  funext j
  unfold decodePointW
  rw [pairListNthW_encodePointW p j, decodeNatB_encodeNatB]

/-- Decode a hitting-set word back to `Fin r → (Fin n → Nat)`. -/
def decodeHittingSetW (r n : Nat) (w : BWord) : Fin r → (Fin n → Nat) :=
  fun i => decodePointW n (pairListNthW w (unaryNat i.val))

/-- `decodeHittingSetW` is the exact left inverse of `encodeHittingSetW`. -/
theorem decodeHittingSetW_encodeHittingSetW {r n : Nat} (H : Fin r → (Fin n → Nat)) :
    decodeHittingSetW r n (encodeHittingSetW H) = H := by
  funext i
  unfold decodeHittingSetW encodeHittingSetW
  have hnth : pairListNthW (encodePairList ((List.finRange r).map fun j => encodePointW (H j)))
      (unaryNat i.val) = encodePointW (H i) := by
    rw [pairListNthW_encodePairList]
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hnth, decodePointW_encodePointW]

/-- **Clocked Product-Domain Generator `hitSetGenWord Cl` (Atserias–Tzameret Eq. 35):**
Input: `pairWord (pairWord hdr (pairWord qU rU)) (pairWord xW (pairWord aW codesW))`, where
`hdr = classHeaderW e n d s`. Decodes `circW := Cl.decodeWord (pairWord hdr xW)`, checks
whether `evalAlgCircuitW (pairWord (pairWord circW dU) aW) = encodeIntB 0` (returning `[]` if
so, matching AT25's don't-care convention when `P(a) = 0`), and otherwise decodes all `r`
Schwartz–Zippel codes via `decSZWord` into an encoded hitting-set tuple. -/
def hitSetGenWord (Cl : DefinableCircuitClass) (inp : BWord) : BWord :=
  let metaW := fstWord inp
  let hdr := fstWord metaW
  let nds := sndWord hdr
  let nU := unaryNat (fstWord nds).length
  let dU := unaryNat (fstWord (sndWord nds)).length
  let qU := unaryNat (fstWord (sndWord metaW)).length
  let rU := unaryNat (sndWord (sndWord metaW)).length
  let payload := sndWord inp
  let xW := fstWord payload
  let aW := fstWord (sndWord payload)
  let codesW := sndWord (sndWord payload)
  let circW := Cl.decodeWord (pairWord hdr xW)
  let params := pairWord (pairWord circW dU) (pairWord nU qU)
  if evalAlgCircuitW (pairWord (pairWord circW dU) aW) == encodeIntB 0 then []
  else
    let res := rU.foldl (fun acc _ =>
      let rem := fstWord acc; let st := sndWord acc
      if rem.isEmpty then acc
      else
        let cR := fstWord st; let out := sndWord st
        let pt := decSZWord (pairWord params (pairWord aW (fstWord cR)))
        pairWord rem.tail (pairWord (sndWord cR) (pairWord pt out)))
      (pairWord rU (pairWord codesW []))
    pairListRevW (sndWord (sndWord res))

/-- Helper: advancing `encodePairList (L.drop m)` yields `encodePairList (L.drop (m + 1))`. -/
private theorem sndWord_encodePairList_drop_m3 (L : List BWord) (m : Nat) :
    sndWord (encodePairList (L.drop m)) = encodePairList (L.drop (m + 1)) := by
  have hdt : ∀ (M : List BWord) (k : Nat), M.drop (k + 1) = (M.drop k).tail := by
    intro M k; induction k generalizing M with
    | zero => cases M <;> rfl
    | succ k ih => cases M with | nil => rfl | cons _ xs => exact ih xs
  cases h : L.drop m with
  | nil => rw [hdt L m, h]; rfl
  | cons a as => rw [hdt L m, h]; simp [encodePairList]

/-- Helper: `fstWord (encodePairList (L.drop m)) = L.getD m []`. -/
private theorem fstWord_encodePairList_drop_m3 (L : List BWord) (m : Nat) :
    fstWord (encodePairList (L.drop m)) = L.getD m [] := by
  cases h : L.drop m with
  | nil =>
      have hge : L.length ≤ m := List.drop_eq_nil_iff.mp h
      simp only [encodePairList, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge, Option.getD_none]; rfl
  | cons a as =>
      have hget : L[m]? = some a := by
        let D := L.drop m; have h0 : D[0]? = some a := by simp only [D]; rw [h]; rfl
        simpa [D, List.getElem?_drop] using h0
      simp only [encodePairList, fstWord_pairWord, List.getD_eq_getElem?_getD, hget,
        Option.getD_some]

/-- Exact semantics of `hitSetGenWord Cl`: whenever `C ∈ InClassSlice Cl e n d s m` is witnessed
by `x`, `evalGrid C a ≠ 0`, and `H i` vanishes under `C` for every `i : Fin r`, feeding
`codes i = encSZ C d q a (H i)` recovers `encodeHittingSetW H` verbatim. -/
theorem hitSetGenWord_spec (Cl : DefinableCircuitClass) {n d s q r : Nat}
    (e x : BWord) (C : AlgCircuit ℤ n) (a : Fin n → Nat) (H : Fin r → (Fin n → Nat))
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d)
    (hdec : encodeAlgCircuitNW C = Cl.decodeWord (pairWord (classHeaderW e n d s) x))
    (ha : evalGrid C a ≠ 0) (hHq : ∀ i j, H i j < q) (hHz : ∀ i, evalGrid C (H i) = 0) :
    let codes : Fin r → Nat × Nat × (Fin (n - 1) → Nat) := fun i => encSZ C d q a (H i)
    hitSetGenWord Cl
        (pairWord (pairWord (classHeaderW e n d s) (pairWord (unaryNat q) (unaryNat r)))
          (pairWord x (pairWord (encodePointW a) (encodeCodesW codes)))) =
      encodeHittingSetW H := by
  intro codes
  let hdr := classHeaderW e n d s
  let params := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d))
    (pairWord (unaryNat n) (unaryNat q))
  let Lc : List BWord := (List.finRange r).map fun i =>
    pairWord (unaryNat (codes i).1)
      (pairWord (unaryNat (codes i).2.1) (encodePointW (codes i).2.2))
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cR := fstWord st; let out := sndWord st
      let pt := decSZWord (pairWord params (pairWord (encodePointW a) (fstWord cR)))
      pairWord rem.tail (pairWord (sndWord cR) (pairWord pt out))
  have hpt : ∀ i : Fin r,
      decSZWord (pairWord params (pairWord (encodePointW a)
        (pairWord (unaryNat (codes i).1)
          (pairWord (unaryNat (codes i).2.1) (encodePointW (codes i).2.2))))) =
        encodePointW (H i) := by
    intro i
    have hsp := encSZWord_decSZWord_spec C a (H i) hwf hdeg (hHq i) ha (hHz i)
    have henc : encSZWord (pairWord params (pairWord (encodePointW a) (encodePointW (H i)))) =
        pairWord (unaryNat (codes i).1)
          (pairWord (unaryNat (codes i).2.1) (encodePointW (codes i).2.2)) := hsp.1
    rw [← henc]; exact hsp.2
  have hfold : ∀ (m rem : Nat), m + rem = r →
      (unaryNat m).foldl step (pairWord (unaryNat r) (pairWord (encodePairList Lc) [])) =
        pairWord (unaryNat rem) (pairWord (encodePairList (Lc.drop m))
          (encodePairList (((List.finRange r).take m).map fun i => encodePointW (H i)).reverse)) := by
    intro m; induction m with
    | zero => intro rem hr; simp [show rem = r by omega, unaryNat, encodePairList]
    | succ m' ih =>
        intro rem hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs =>
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
        have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by
          simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (rem + 1)).isEmpty = false := by
          simp [unaryNat, List.replicate_succ]
        have hlt : m' < r := by omega
        have hget : Lc.getD m' [] = pairWord (unaryNat (codes ⟨m', hlt⟩).1)
            (pairWord (unaryNat (codes ⟨m', hlt⟩).2.1) (encodePointW (codes ⟨m', hlt⟩).2.2)) := by
          simp [Lc, List.getD_eq_getElem?_getD, hlt]
        have htake : (List.finRange r).take (m' + 1) =
            (List.finRange r).take m' ++ [⟨m', hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail,
          fstWord_encodePairList_drop_m3, sndWord_encodePairList_drop_m3, hget, hpt ⟨m', hlt⟩,
          htake, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.singleton_append, encodePairList]
  have hev_ne : (evalAlgCircuitW (pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d))
      (encodePointW a)) == encodeIntB 0) = false := by
    rw [evalAlgCircuitW_spec C d a hwf hdeg, beq_eq_false_iff_ne]
    intro heq; exact ha (encodeIntB_inj heq)
  unfold hitSetGenWord classHeaderW
  simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  rw [show Cl.decodeWord (pairWord (pairWord e (pairWord (unaryNat n)
      (pairWord (unaryNat d) (unaryNat s)))) x) = encodeAlgCircuitNW C from hdec.symm]
  simp only [hev_ne, Bool.false_eq_true, ↓reduceIte]
  have h := hfold r 0 (Nat.add_zero _)
  dsimp only [step, params, Lc] at h
  unfold encodeCodesW encodeHittingSetW
  rw [h, sndWord_pairWord, sndWord_pairWord, List.take_of_length_le (by simp),
    pairListRevW_encodePairList, List.reverse_reverse]

/-- `hitSetGenWord Cl` is genuinely clocked `CorePolyTimeFn` for every `DefinableCircuitClass`. -/
theorem core_hitSetGenWord (Cl : DefinableCircuitClass) : CorePolyTimeFn (hitSetGenWord Cl) := by
  have hmeta := core_fst
  have hhdr := core_fst_of hmeta
  have hnds := core_snd_of hhdr
  have hdU := core_unaryLen_of (core_fst_of (core_snd_of hnds))
  have hrU := core_unaryLen_of (core_snd_of (core_snd_of hmeta))
  have hpay := core_snd
  have hxW := core_fst_of hpay
  have haW := core_fst_of (core_snd_of hpay)
  have hcodesW := core_snd_of (core_snd_of hpay)
  have hcirc := core_comp Cl.hcore (core_pair hhdr hxW)
  have hzero := core_eq (core_comp core_evalAlgCircuitW (core_pair (core_pair hcirc hdU) haW))
    (core_const (encodeIntB 0))
  have hinp := core_snd_of core_snd
  have hacc := core_fst_of core_snd
  have hm := core_fst_of hinp; have hh := core_fst_of hm; have hnd := core_snd_of hh
  have hn' := core_unaryLen_of (core_fst_of hnd)
  have hd' := core_unaryLen_of (core_fst_of (core_snd_of hnd))
  have hq' := core_unaryLen_of (core_fst_of (core_snd_of hm))
  have hp := core_snd_of hinp
  have hc' := core_comp Cl.hcore (core_pair hh (core_fst_of hp))
  have hpar' := core_pair (core_pair hc' hd') (core_pair hn' hq')
  have hcR := core_fst_of (core_snd_of hacc)
  have hdecIn := core_comp core_decSZWord
    (core_pair hpar' (core_pair (core_fst_of (core_snd_of hp)) (core_fst_of hcR)))
  obtain ⟨Cd, kd, hCd⟩ := core_out_bound (core_comp Cl.hcore (core_pair hhdr hxW))
  obtain ⟨Cp, kp, hCp⟩ := core_out_bound core_decSZWord
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let metaW := fstWord inp; let hdr := fstWord metaW; let nds := sndWord hdr
      let nU := unaryNat (fstWord nds).length
      let dU := unaryNat (fstWord (sndWord nds)).length
      let qU := unaryNat (fstWord (sndWord metaW)).length
      let payload := sndWord inp
      let circW := Cl.decodeWord (pairWord hdr (fstWord payload))
      let params := pairWord (pairWord circW dU) (pairWord nU qU)
      let cR := fstWord st; let out := sndWord st
      let pt := decSZWord (pairWord params (pairWord (fstWord (sndWord payload)) (fstWord cR)))
      pairWord rem.tail (pairWord (sndWord cR) (pairWord pt out))
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hrem := core_fst_of hacc; have hst := core_snd_of hacc
    have hout := core_snd_of hst
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_snd_of hcR) (core_pair hdecIn hout)))).of_eq fun _ => rfl
  -- Bound each `pt.length` by a uniform polynomial `Bpt u`.
  let K : Nat := 16 * (Cd + 1)
  let D : Nat := kd + 1
  let Bpt : BWord → Nat := fun u => Cp * (K * (u.length + 1) ^ D + 1) ^ kp
  have hpt_le : ∀ (u cR : BWord), cR.length ≤ u.length →
      let metaW := fstWord u; let hdr := fstWord metaW; let nds := sndWord hdr
      let nU := unaryNat (fstWord nds).length
      let dU := unaryNat (fstWord (sndWord nds)).length
      let qU := unaryNat (fstWord (sndWord metaW)).length
      let payload := sndWord u
      let circW := Cl.decodeWord (pairWord hdr (fstWord payload))
      let params := pairWord (pairWord circW dU) (pairWord nU qU)
      (decSZWord (pairWord params (pairWord (fstWord (sndWord payload)) (fstWord cR)))).length ≤
        Bpt u := by
    intro u cR hcRL
    dsimp only [Bpt]
    refine Nat.le_trans (hCp.2 _) (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left ?_ kp))
    have hcircL : (Cl.decodeWord (pairWord (fstWord (fstWord u)) (fstWord (sndWord u)))).length ≤
        Cd * (u.length + 1) ^ kd := hCd.2 u
    have hnL : (fstWord (sndWord (fstWord (fstWord u)))).length ≤ u.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _)
        (Nat.le_trans (fstWord_length_le _) (fstWord_length_le u)))
    have hdL : (fstWord (sndWord (sndWord (fstWord (fstWord u))))).length ≤ u.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _)
        (Nat.le_trans (sndWord_length_le _) (Nat.le_trans (fstWord_length_le _)
          (fstWord_length_le u))))
    have hqL : (fstWord (sndWord (fstWord u))).length ≤ u.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
    have haL : (fstWord (sndWord (sndWord u))).length ≤ u.length :=
      Nat.le_trans (fstWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u))
    have hfcL : (fstWord cR).length ≤ u.length := Nat.le_trans (fstWord_length_le _) hcRL
    have hpow1 : (u.length + 1) ^ kd ≤ (u.length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ kd)
    have hpow2 : u.length + 1 ≤ (u.length + 1) ^ D := by
      have h1 : (u.length + 1) ^ 1 ≤ (u.length + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos kd)
      simpa using h1
    have hmulCd : Cd * (u.length + 1) ^ kd ≤ Cd * (u.length + 1) ^ D :=
      Nat.mul_le_mul_left Cd hpow1
    have harg : (pairWord (pairWord (pairWord (Cl.decodeWord (pairWord (fstWord (fstWord u))
        (fstWord (sndWord u)))) (unaryNat (fstWord (sndWord (sndWord (fstWord (fstWord u))))).length))
        (pairWord (unaryNat (fstWord (sndWord (fstWord (fstWord u)))).length)
          (unaryNat (fstWord (sndWord (fstWord u))).length)))
        (pairWord (fstWord (sndWord (sndWord u))) (fstWord cR))).length ≤
        K * (u.length + 1) ^ D := by
      simp only [pairWord_length, unaryNat_length]
      dsimp only [K]
      nlinarith
    omega
  -- Uniform polynomial bound for the loop accumulator: `acc.length ≤ Ctot * (u.length + 1) ^ Dtot`.
  let Ctot : Nat := 16 * (Cp * (K + 1) ^ kp + 1)
  let Dtot : Nat := D * kp + 2
  have hBpt_le : ∀ u : BWord, Bpt u ≤ (Cp * (K + 1) ^ kp) * (u.length + 1) ^ (D * kp) := by
    intro u
    dsimp only [Bpt]
    have h1 : K * (u.length + 1) ^ D + 1 ≤ (K + 1) * (u.length + 1) ^ D := by
      have hpos : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : (K * (u.length + 1) ^ D + 1) ^ kp ≤
        ((K + 1) * (u.length + 1) ^ D) ^ kp := Nat.pow_le_pow_left h1 kp
    rw [Nat.mul_pow, ← pow_mul] at h2
    have h3 := Nat.mul_le_mul_left Cp h2
    simpa [Nat.mul_assoc] using h3
  have hloop := core_loopBits_bounded hrU
    (core_pair hrU (core_pair hcodesW (core_const []))) hstep
    (fun u acc => ∃ rem cR out, acc = pairWord rem (pairWord cR out) ∧
      rem.length ≤ (sndWord (sndWord (fstWord u))).length ∧
      cR.length ≤ u.length ∧
      out.length ≤ ((sndWord (sndWord (fstWord u))).length - rem.length) * (2 * Bpt u + 1))
    Ctot Dtot
    (fun u => ⟨unaryNat (sndWord (sndWord (fstWord u))).length,
      sndWord (sndWord (sndWord u)), [], rfl, by simp,
      Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)),
      by simp⟩)
    (fun u _ acc ⟨rem, cR, out, hacc, hrL, hcL, hoL⟩ => by
      subst hacc
      have hRL : (sndWord (sndWord (fstWord u))).length ≤ u.length :=
        Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (fstWord_length_le u))
      have hB := hBpt_le u
      have hpow_a : (u.length + 1) ^ (D * kp) * (u.length + 1) ≤ (u.length + 1) ^ Dtot := by
        have h1 : (u.length + 1) ^ (D * kp + 1) ≤ (u.length + 1) ^ Dtot :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dtot]; omega)
        simpa [pow_succ] using h1
      have hpow_b : u.length + 1 ≤ (u.length + 1) ^ Dtot := by
        have h1 : (u.length + 1) ^ 1 ≤ (u.length + 1) ^ Dtot :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [Dtot]; omega)
        simpa using h1
      have hmo : ((sndWord (sndWord (fstWord u))).length - rem.length) * (2 * Bpt u + 1) ≤
          (u.length + 1) * (2 * ((Cp * (K + 1) ^ kp) * (u.length + 1) ^ (D * kp)) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hprod : (u.length + 1) *
          (2 * ((Cp * (K + 1) ^ kp) * (u.length + 1) ^ (D * kp)) + 1) ≤
          (2 * (Cp * (K + 1) ^ kp) + 1) * (u.length + 1) ^ Dtot := by
        have hrew : (u.length + 1) *
            (2 * ((Cp * (K + 1) ^ kp) * (u.length + 1) ^ (D * kp)) + 1) =
            2 * (Cp * (K + 1) ^ kp) * ((u.length + 1) ^ (D * kp) * (u.length + 1)) +
              (u.length + 1) := by ring
        rw [hrew]
        have h1 := Nat.mul_le_mul_left (2 * (Cp * (K + 1) ^ kp)) hpow_a
        nlinarith
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length]
        dsimp only [Ctot]; nlinarith
      · cases rem with
        | nil => exact ⟨[], cR, out, by simp [step], hrL, hcL, hoL⟩
        | cons _ rs =>
            set pt := decSZWord (pairWord (pairWord (pairWord
              (Cl.decodeWord (pairWord (fstWord (fstWord u)) (fstWord (sndWord u))))
              (unaryNat (fstWord (sndWord (sndWord (fstWord (fstWord u))))).length))
              (pairWord (unaryNat (fstWord (sndWord (fstWord (fstWord u)))).length)
                (unaryNat (fstWord (sndWord (fstWord u))).length)))
              (pairWord (fstWord (sndWord (sndWord u))) (fstWord cR)))
            have hptL : pt.length ≤ Bpt u := hpt_le u cR hcL
            refine ⟨rs, sndWord cR, pairWord pt out, ?_,
              by simp only [List.length_cons] at hrL; omega,
              Nat.le_trans (sndWord_length_le _) hcL, ?_⟩
            · simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons, pt]
            · simp only [pairWord_length]
              have hdiff : ((sndWord (sndWord (fstWord u))).length - rs.length) * (2 * Bpt u + 1) ≥
                  ((sndWord (sndWord (fstWord u))).length - (rs.length + 1) + 1) *
                    (2 * Bpt u + 1) := Nat.mul_le_mul_right _ (by
                      simp only [List.length_cons] at hrL; omega)
              rw [Nat.add_mul, Nat.one_mul] at hdiff
              simp only [List.length_cons] at hoL
              omega)
  exact (core_iteBool hzero (core_const [])
    (core_pairListRevW_of (core_snd_of (core_snd_of hloop)))).of_eq fun u => by
    unfold hitSetGenWord; dsimp only [step]

/-- Numeric-index product-domain generator `hitSetGenNat Cl e n d s m q r : Nat → Nat` backed
directly by the clocked `CorePolyTimeFn` word transducer `hitSetGenWord Cl`. -/
def hitSetGenNat (Cl : DefinableCircuitClass) (e : BWord) (n d s m q r : Nat) (idx : Nat) : Nat :=
  let (xW, a, codes) := decodeGenDomain n d q m r idx
  let outW := hitSetGenWord Cl
    (pairWord (pairWord (classHeaderW e n d s) (pairWord (unaryNat q) (unaryNat r)))
      (pairWord xW (pairWord (encodePointW a) (encodeCodesW codes))))
  encodeHittingSet q (decodeHittingSetW r n outW)

/-- **Hitting Set Predicate (Atserias–Tzameret Def. 4.1):**
`H : Fin r → (Fin n → Nat)` is a hitting set over `S_q` for the parameterized slice
`InClassSlice Cl e n d s m` iff every entry of `H` lies in `S_q` and every circuit `C` in the
slice that has a non-root over `ℤ^n` is nonzero on at least one point `H i`. -/
def IsAT25HittingSet (Cl : DefinableCircuitClass) (e : BWord) (n d s m q r : Nat)
    (H : Fin r → (Fin n → Nat)) : Prop :=
  (∀ i j, H i j < q) ∧
    ∀ C : AlgCircuit ℤ n, InClassSlice Cl e n d s m C →
      (∃ a : Fin n → ℤ, C.eval a ≠ 0) → ∃ i : Fin r, evalGrid C (H i) ≠ 0

/-- **Constructive Hitting Set Witness Functional (`HSWitnessFunctional`):**
Given any clocked `DefinableCircuitClass`, parameter `e`, and valid `n, d, s, m, q, r` with
`1 ≤ n`, `1 ≤ d`, `2 * d * n ≤ q`, and `m + n * bitLen q < r`, returns an explicit hitting set
`H : Fin r → (Fin n → Nat)` over `S_q` for `InClassSlice Cl e n d s m`. -/
def HSWitnessFunctional : Type :=
  (Cl : DefinableCircuitClass) → (e : BWord) → (n d s m q r : Nat) →
    1 ≤ n → 1 ≤ d → 2 * d * n ≤ q → m + n * bitLen q < r →
      { H : Fin r → (Fin n → Nat) // IsAT25HittingSet Cl e n d s m q r H }

/-- For any `n`-variate integer algebraic circuit `C`, `C.formalDegree ≤ at25MaxDeg C`. -/
theorem formalDegree_le_at25MaxDeg {n : Nat} (C : AlgCircuit ℤ n) :
    C.formalDegree ≤ at25MaxDeg C := by
  have hgen : ∀ (d₁ d₂ : List Nat) (gs : List (AlgGate ℤ n)),
      d₁.length = d₂.length → (∀ i < d₁.length, d₁.getD i 0 ≤ d₂.getD i 1) →
      ∀ i, (evalGateDegs d₁ gs).getD i 0 ≤ (at25WireDegs d₂ gs).getD i 1 := by
    intro d₁ d₂ gs; induction gs generalizing d₁ d₂ with
    | nil =>
        intro hlen hle i
        by_cases hi : i < d₁.length
        · exact hle i hi
        · simp [evalGateDegs, at25WireDegs, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : d₁.length ≤ i),
            List.getElem?_eq_none (by omega : d₂.length ≤ i)]
    | cons g gs ih =>
        intro hlen hle i
        simp only [evalGateDegs, at25WireDegs]
        refine ih _ _ (by simp [hlen]) ?_ i
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < d₁.length
        · have h1 : (d₁ ++ [evalGateDeg d₁ g]).getD j 0 = d₁.getD j 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have h2 : (d₂ ++ [at25GateDeg d₂ g]).getD j 1 = d₂.getD j 1 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < d₂.length)]
          rw [h1, h2]; exact hle j hlt
        · have heq : j = d₁.length := by omega
          subst heq
          have h1 : (d₁ ++ [evalGateDeg d₁ g]).getD d₁.length 0 = evalGateDeg d₁ g := by
            simp [List.getD_eq_getElem?_getD]
          have h2 : (d₂ ++ [at25GateDeg d₂ g]).getD d₁.length 1 = at25GateDeg d₂ g := by
            simp [List.getD_eq_getElem?_getD, hlen]
          rw [h1, h2]
          cases g with
          | const _ => simp [evalGateDeg, at25GateDeg]
          | var _ => simp [evalGateDeg, at25GateDeg]
          | add u v =>
              have hu : d₁.getD u 0 ≤ d₂.getD u 1 := by
                by_cases h : u < d₁.length
                · exact hle u h
                · simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by omega : d₁.length ≤ u),
                    List.getElem?_eq_none (by omega : d₂.length ≤ u)]
              have hv : d₁.getD v 0 ≤ d₂.getD v 1 := by
                by_cases h : v < d₁.length
                · exact hle v h
                · simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by omega : d₁.length ≤ v),
                    List.getElem?_eq_none (by omega : d₂.length ≤ v)]
              simp only [evalGateDeg, at25GateDeg]; exact max_le_max hu hv
          | mul u v =>
              have hu : d₁.getD u 0 ≤ d₂.getD u 1 := by
                by_cases h : u < d₁.length
                · exact hle u h
                · simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by omega : d₁.length ≤ u),
                    List.getElem?_eq_none (by omega : d₂.length ≤ u)]
              have hv : d₁.getD v 0 ≤ d₂.getD v 1 := by
                by_cases h : v < d₁.length
                · exact hle v h
                · simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by omega : d₁.length ≤ v),
                    List.getElem?_eq_none (by omega : d₂.length ≤ v)]
              simp only [evalGateDeg, at25GateDeg]; exact Nat.add_le_add hu hv
  by_cases hlt : C.out < C.gates.length
  · have h1 : C.formalDegree ≤ (at25WireDegs [] C.gates).getD C.out 1 :=
      hgen [] [] C.gates rfl (fun _ h => nomatch h) C.out
    let D := at25WireDegs [] C.gates
    have hltD : C.out < D.length := by simpa [D, at25WireDegs_length] using hlt
    exact Nat.le_trans h1 (at25WireDegs_le_maxDeg C hltD)
  · have hlen_deg : (evalGateDegs [] C.gates).length = C.gates.length := by
      have haux : ∀ (ds : List Nat) (gs : List (AlgGate ℤ n)),
          (evalGateDegs ds gs).length = ds.length + gs.length := by
        intro ds gs; induction gs generalizing ds with
        | nil => simp [evalGateDegs]
        | cons g gs ih => simp [evalGateDegs, ih]; omega
      simpa using haux [] C.gates
    have hz : C.formalDegree = 0 := by
      unfold AlgCircuit.formalDegree
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (evalGateDegs [] C.gates).length ≤ C.out)]
    rw [hz]; exact Nat.zero_le _

/-- **Lemma 4.3 (Avoidance of `hitSetGenNat` Implies Hitting Set):**
Given any `DWPHPWitnessFunctional` `W` (for Lemma 4.2), if `H : Fin r → (Fin n → Nat)` has all
coordinates in `S_q` and `encodeHittingSet q H` avoids the image of `hitSetGenNat Cl e n d s m q r`
on `[0, 2^m * (n * d)^r * q^((n - 1) * r + n))`, then `H` is a hitting set for
`InClassSlice Cl e n d s m`. -/
theorem at25_lemma43_outside_img_is_hitting_set (W : DWPHPWitnessFunctional)
    (Cl : DefinableCircuitClass) (e : BWord) {n d s m q r : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 * d * n ≤ q)
    (H : Fin r → (Fin n → Nat)) (hHq : ∀ i j, H i j < q)
    (havoid : ∀ idx, idx < 2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n) →
      hitSetGenNat Cl e n d s m q r idx ≠ encodeHittingSet q H) :
    IsAT25HittingSet Cl e n d s m q r H := by
  refine ⟨hHq, fun C hmem ha => ?_⟩
  rcases hmem with ⟨x, hxm, hwf, hdeg, _, hdec⟩
  rcases ha with ⟨aZ, haZ⟩
  by_cases hhit : ∃ i : Fin r, evalGrid C (H i) ≠ 0
  · exact hhit
  · exfalso
    have hHz : ∀ i : Fin r, evalGrid C (H i) = 0 := fun i =>
      by_contra fun hne => hhit ⟨i, hne⟩
    have hqpos : 1 ≤ q := by nlinarith
    have hmid : maxIndivDeg C ≤ d :=
      Nat.le_trans (maxIndivDeg_le_formalDegree C)
        (Nat.le_trans (formalDegree_le_at25MaxDeg C) hdeg)
    -- Apply Lemma 4.2 (via `W`) to obtain a small witness `a ∈ S_q^n` with `evalGrid C a ≠ 0`.
    let sw := at25_lemma42_small_witnesses_from_dwphp W hn hd hq C hwf hmid aZ haZ
    set a := sw.val
    have haq : ∀ j, a j < q := sw.property.1
    have hane : evalGrid C a ≠ 0 := sw.property.2
    -- Encode each `H i` via M2's `encSZ C d q a (H i)` and pack `(x, a, codes)`.
    let codes : Fin r → Nat × Nat × (Fin (n - 1) → Nat) := fun i => encSZ C d q a (H i)
    have hcodes : ∀ i, (codes i).1 < n ∧ (codes i).2.1 < d ∧ ∀ j, (codes i).2.2 j < q := by
      intro i
      have hr := decSZ_encSZ_eq C a (H i) hwf hmid (hHq i) hane (hHz i)
      exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
    let idx := encodeGenDomain n d q r x a codes
    have hidx_lt : idx < 2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n) :=
      encodeGenDomain_lt hxm haq hcodes
    have hgen_eq : hitSetGenNat Cl e n d s m q r idx = encodeHittingSet q H := by
      unfold hitSetGenNat
      rw [decodeGenDomain_encodeGenDomain hn hd hqpos hxm haq hcodes]
      dsimp only
      rw [hitSetGenWord_spec Cl e x C a H hwf hdeg hdec hane hHq hHz,
        decodeHittingSetW_encodeHittingSetW]
    exact havoid idx hidx_lt hgen_eq

/-- **Theorem 4.4 (Constructive `dWPHP → HS` Functional, Atserias–Tzameret Thm. 4.4):**
Every `DWPHPWitnessFunctional` constructs an `HSWitnessFunctional` by applying `dWPHP` once to
the clocked product-domain generator `hitSetGenNat` (using `at25_product_dwphp_ineq`) and once
inside Lemma 4.2 via Lemma 4.3. -/
def dwphp_implies_hs_functional (W : DWPHPWitnessFunctional) : HSWitnessFunctional :=
  fun Cl e n d s m q r hn hd hq hr =>
    let A := 2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n)
    let B := q ^ (n * r)
    have hqpos : 1 ≤ q := by nlinarith
    have hApos : 1 ≤ A := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ (n * d) ^ r := Nat.one_le_pow _ _ (Nat.mul_pos hn hd)
      have h3 : 1 ≤ q ^ ((n - 1) * r + n) := Nat.one_le_pow _ _ hqpos
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have h2AB : 2 * A ≤ B := at25_product_dwphp_ineq hn hq hr
    let wit := W A B (hitSetGenNat Cl e n d s m q r) hApos h2AB
    let H := decodeHittingSet q r n wit.val
    ⟨H, at25_lemma43_outside_img_is_hitting_set W Cl e hn hd hq H
      (decodeHittingSet_lt hqpos r n wit.val) (fun idx hlt => by
        rw [encodeHittingSet_decodeHittingSet hqpos r n wit.val wit.property.1]
        exact wit.property.2 idx hlt)⟩

/-- Standard-model hitting-set existence corollary of Theorem 4.4. -/
theorem at25_hs_exists (Cl : DefinableCircuitClass) (e : BWord) {n d s m q r : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 * d * n ≤ q) (hr : m + n * bitLen q < r) :
    ∃ H : Fin r → (Fin n → Nat), IsAT25HittingSet Cl e n d s m q r H :=
  let res := dwphp_implies_hs_functional stdDWPHPWitnessFunctional Cl e n d s m q r hn hd hq hr
  ⟨res.val, res.property⟩

/-- **Syntactic `APC₁` Bridge for Theorem 4.4 (`apc1_refutes_hitSetGen_surj`):**
In the syntactic bounded-arithmetic sequent calculus `APC1Proof`, for any `PV₁` terms
`a, b, g` representing the product-domain sizes and generator `hitSetGenWord` satisfying
`a ≠ 0` and `2a ≤ b`, `APC₁` both refutes surjectivity (`surjForm a b g`) and derives the
existence of a `dWPHP` witness (`dwphpBody a b g`). -/
theorem apc1_refutes_hitSetGen_surj {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (a b : PV1Term false ctx) (g : PV1Term false (ctx + 1))
    (hne : .neg (.eq a zeroTerm) ∈ Γ) (hle : .le (s0Term a) b ∈ Γ) :
    (surjForm a b g ∈ Γ → APC1Proof Γ Δ) ∧
    (dwphpBody a b g ∈ Δ → APC1Proof Γ Δ) :=
  ⟨fun hs => apc1_refutes_surjection a b g hne hle hs,
   fun hd => apc1_dwphp_codomain a b g hne hle hd⟩

/-- **Theorem 4.4 Synthesis (`at25_theorem44_apc1_hitting_sets`):**
Packages:
1. the exact product-domain stretch inequality `2 * A ≤ B` and its boundary refutation,
2. the genuinely clocked `BMPolyTimeFn`/`InPV1Func`/`S12Sigma1bWitnessableFn` witness for
   `hitSetGenWord Cl`,
3. the constructive `DWPHPWitnessFunctional → HSWitnessFunctional` reduction and standard-model
   hitting-set existence,
4. the syntactic `APC1Proof` surjection refutation and codomain witness derivation. -/
theorem at25_theorem44_apc1_hitting_sets :
    (∀ {n d q m r : Nat}, 1 ≤ n → 2 * d * n ≤ q → m + n * bitLen q < r →
      2 * (2 ^ m * (n * d) ^ r * q ^ ((n - 1) * r + n)) ≤ q ^ (n * r)) ∧
    (∀ Cl : DefinableCircuitClass,
      BMPolyTimeFn (hitSetGenWord Cl) ∧ InPV1Func (hitSetGenWord Cl) ∧
        S12Sigma1bWitnessableFn (hitSetGenWord Cl)) ∧
    (∀ (Cl : DefinableCircuitClass) (e : BWord) {n d s m q r : Nat},
      1 ≤ n → 1 ≤ d → 2 * d * n ≤ q → m + n * bitLen q < r →
      ∃ H : Fin r → (Fin n → Nat), IsAT25HittingSet Cl e n d s m q r H) ∧
    (∀ {ctx : Nat} {Γ Δ : List (BussForm ctx)} (a b : PV1Term false ctx)
      (g : PV1Term false (ctx + 1)),
      .neg (.eq a zeroTerm) ∈ Γ → .le (s0Term a) b ∈ Γ →
      (surjForm a b g ∈ Γ → APC1Proof Γ Δ) ∧ (dwphpBody a b g ∈ Δ → APC1Proof Γ Δ)) :=
  ⟨fun hn hq hr => at25_product_dwphp_ineq hn hq hr,
   fun Cl => corePolyTimeFn_to_pv1_and_s12 (core_hitSetGenWord Cl),
   fun Cl e {_ _ _ _ _ _} hn hd hq hr => at25_hs_exists Cl e hn hd hq hr,
   fun a b g hne hle => apc1_refutes_hitSetGen_surj a b g hne hle⟩

/-! ## Section 4: Theorem 4.6 (`PIT ∈ P/poly`) & Corollary 4.7 (`PIT ≡ Bounded PIT`) -/

/-- **Clocked Hitting-Set PIT Evaluator (`pitEvalHittingSetW`):**
On input `pairWord xW hW` where `xW = pairWord (pairWord circW dU) nU` and
`hW = pairWord rU ptsW`, evaluates `circW` at all `r` points in `ptsW` via `evalAlgCircuitW`
and returns `[true]` iff every evaluation equals `encodeIntB 0` (`[false]` otherwise). -/
def pitEvalHittingSetW (inp : BWord) : BWord :=
  let xW := fstWord inp
  let cdW := fstWord xW
  let hW := sndWord inp
  let rU := unaryNat (fstWord hW).length
  let ptsW := sndWord hW
  let res := rU.foldl (fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord st; let ok := sndWord st
      let isZ := evalAlgCircuitW (pairWord cdW (fstWord pR)) == encodeIntB 0
      let nextOk := if (ok == [true]) && isZ then [true] else [false]
      pairWord rem.tail (pairWord (sndWord pR) nextOk))
    (pairWord rU (pairWord ptsW [true]))
  sndWord (sndWord res)

/-- Exact semantics of `pitEvalHittingSetW`: returns `[true]` iff `evalGrid C (H i) = 0` for
every `i : Fin r`, and `[false]` otherwise. -/
theorem pitEvalHittingSetW_spec {n d r : Nat} (C : AlgCircuit ℤ n) (H : Fin r → (Fin n → Nat))
    (hwf : C.WellFormed = true) (hdeg : at25MaxDeg C ≤ d) :
    let xW := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n)
    let hW := pairWord (unaryNat r) (encodeHittingSetW H)
    pitEvalHittingSetW (pairWord xW hW) =
      [(List.finRange r).all fun i => decide (evalGrid C (H i) = 0)] := by
  intro xW hW
  let cdW := pairWord (encodeAlgCircuitNW C) (unaryNat d)
  let Lp : List BWord := (List.finRange r).map fun i => encodePointW (H i)
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord st; let ok := sndWord st
      let isZ := evalAlgCircuitW (pairWord cdW (fstWord pR)) == encodeIntB 0
      pairWord rem.tail (pairWord (sndWord pR) (if (ok == [true]) && isZ then [true] else [false]))
  have hfold : ∀ (m rem : Nat), m + rem = r →
      (unaryNat m).foldl step (pairWord (unaryNat r) (pairWord (encodePairList Lp) [true])) =
        pairWord (unaryNat rem) (pairWord (encodePairList (Lp.drop m))
          [(((List.finRange r).take m).all fun i => decide (evalGrid C (H i) = 0))]) := by
    intro m; induction m with
    | zero => intro rem hr; simp [show rem = r by omega, unaryNat]
    | succ m' ih =>
        intro rem hr
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs =>
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (rem + 1) (by omega)]
        have htail : (unaryNat (rem + 1)).tail = unaryNat rem := by
          simp [unaryNat, List.replicate_succ]
        have hne : (unaryNat (rem + 1)).isEmpty = false := by
          simp [unaryNat, List.replicate_succ]
        have hlt : m' < r := by omega
        have hget : Lp.getD m' [] = encodePointW (H ⟨m', hlt⟩) := by
          simp [Lp, List.getD_eq_getElem?_getD, hlt]
        have hev : (evalAlgCircuitW (pairWord cdW (encodePointW (H ⟨m', hlt⟩))) == encodeIntB 0) =
            decide (evalGrid C (H ⟨m', hlt⟩) = 0) := by
          rw [evalAlgCircuitW_spec C d (H ⟨m', hlt⟩) hwf hdeg]
          by_cases h0 : evalGrid C (H ⟨m', hlt⟩) = 0
          · simp [h0]
          · simp only [h0, decide_false, beq_eq_false_iff_ne]
            intro heq; exact h0 (encodeIntB_inj heq)
        have htake : (List.finRange r).take (m' + 1) =
            (List.finRange r).take m' ++ [⟨m', hlt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, htail,
          fstWord_encodePairList_drop_m3, sndWord_encodePairList_drop_m3, hget, hev,
          htake, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        cases (((List.finRange r).take m').all fun i => decide (evalGrid C (H i) = 0)) <;>
          cases (decide (evalGrid C (H ⟨m', hlt⟩) = 0)) <;> rfl
  unfold pitEvalHittingSetW
  simp only [xW, hW, fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold r 0 (Nat.add_zero _)
  dsimp only [step, cdW, Lp] at h
  unfold encodeHittingSetW
  rw [h, sndWord_pairWord, sndWord_pairWord, List.take_of_length_le (by simp)]

/-- `pitEvalHittingSetW` is genuinely clocked `CorePolyTimeFn`. -/
theorem core_pitEvalHittingSetW : CorePolyTimeFn pitEvalHittingSetW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc inp =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let cdW := fstWord (fstWord inp); let pR := fstWord st; let ok := sndWord st
      let isZ := evalAlgCircuitW (pairWord cdW (fstWord pR)) == encodeIntB 0
      pairWord rem.tail (pairWord (sndWord pR) (if (ok == [true]) && isZ then [true] else [false]))
  have hacc := core_fst_of core_snd; have hinp := core_snd_of core_snd
  have hrem := core_fst_of hacc; have hst := core_snd_of hacc
  have hpR := core_fst_of hst; have hok := core_snd_of hst
  have hcd := core_fst_of (core_fst_of hinp)
  have hisZ := core_eq (core_comp core_evalAlgCircuitW (core_pair hcd (core_fst_of hpR)))
    (core_const (encodeIntB 0))
  have hokT := core_eq hok (core_const [true])
  have hcond : CorePolyTimeFn (fun p =>
      [(sndWord (sndWord (fstWord (sndWord p))) == [true]) &&
        (evalAlgCircuitW (pairWord (fstWord (fstWord (sndWord (sndWord p))))
          (fstWord (fstWord (sndWord (fstWord (sndWord p)))))) == encodeIntB 0)]) :=
    (core_iteBool hokT hisZ (core_const [false])).of_eq fun p => by
      cases (sndWord (sndWord (fstWord (sndWord p))) == [true]) <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_snd_of hpR)
          (core_iteBool hcond (core_const [true]) (core_const [false]))))).of_eq fun _ => rfl
  have hrU := core_unaryLen_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded hrU
    (core_pair hrU (core_pair (core_snd_of core_snd) (core_const [true]))) hstep
    (fun u acc => ∃ rem pR b, acc = pairWord rem (pairWord pR [b]) ∧
      rem.length ≤ u.length ∧ pR.length ≤ u.length) 16 1
    (fun u => ⟨unaryNat (fstWord (sndWord u)).length, sndWord (sndWord u), true, rfl,
      by simpa [unaryNat_length] using Nat.le_trans (fstWord_length_le _) (sndWord_length_le u),
      Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)⟩)
    (fun u _ acc ⟨rem, pR, b, hacc, hrL, hpL⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], pR, b, by simp [step], hrL, hpL⟩
      | cons _ rs =>
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          split_ifs
          · exact ⟨rs, sndWord pR, true, rfl, by simp at hrL; omega,
              Nat.le_trans (sndWord_length_le _) hpL⟩
          · exact ⟨rs, sndWord pR, false, rfl, by simp at hrL; omega,
              Nat.le_trans (sndWord_length_le _) hpL⟩)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

/-- Boolean decision language of `pitEvalHittingSetW`. -/
def pitEvalLang (z : BWord) : Bool :=
  (pitEvalHittingSetW z).headD false

/-- `pitEvalHittingSetW` always outputs a singleton bit `[pitEvalLang z]`. -/
theorem pitEvalHittingSetW_eq_singleton (z : BWord) :
    pitEvalHittingSetW z = [pitEvalLang z] := by
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let pR := fstWord st; let ok := sndWord st
      let isZ := evalAlgCircuitW (pairWord (fstWord (fstWord z)) (fstWord pR)) == encodeIntB 0
      pairWord rem.tail (pairWord (sndWord pR) (if (ok == [true]) && isZ then [true] else [false]))
  have hinv : ∀ (xs acc : BWord), (∃ b, sndWord (sndWord acc) = [b]) →
      ∃ b, sndWord (sndWord (xs.foldl step acc)) = [b] := by
    intro xs; induction xs with
    | nil => intro acc h; exact h
    | cons _ xs ih =>
        intro acc ⟨b, hb⟩
        rw [List.foldl_cons]
        apply ih
        dsimp only [step]
        cases hemp : (fstWord acc).isEmpty with
        | true => simp only [↓reduceIte]; exact ⟨b, hb⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, sndWord_pairWord]
            split_ifs
            · exact ⟨true, rfl⟩
            · exact ⟨false, rfl⟩
  have ⟨b, hb⟩ := hinv (unaryNat (fstWord (sndWord z)).length)
    (pairWord (unaryNat (fstWord (sndWord z)).length) (pairWord (sndWord (sndWord z)) [true]))
    ⟨true, by simp⟩
  have hval : pitEvalHittingSetW z = [b] := by simpa [pitEvalHittingSetW, step] using hb
  simp [pitEvalLang, hval]

/-- Every singleton-bit `CorePolyTimeFn` decides a language in `SATCertificate.InP`. -/
theorem corePolyTimeFn_bool_to_inP {L : BWord → Bool} (h : CorePolyTimeFn (fun z => [L z])) :
    SATCertificate.InP L := by
  have hbm : BMPolyTimeFn (fun z => [L z]) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp h
  rcases hbm with ⟨wb⟩
  exact ⟨wb.prog, wb.coeff, wb.deg, fun z => evaluate_eq_of_evalTransducer_singleton (wb.spec z)⟩

/-- `pitEvalLang` belongs to `SATCertificate.InP` and hence `ConstructiveKarpLipton.InPPoly`. -/
theorem pitEvalLang_inPPoly : InPPoly pitEvalLang :=
  inP_implies_inPPoly (corePolyTimeFn_bool_to_inP
    (core_pitEvalHittingSetW.of_eq fun z => pitEvalHittingSetW_eq_singleton z))

/-- Hardwire the right component `hW` of `pairWord x hW` (for `x.length = L_x`) into a single
`OracleCircuit.Gate`: maps `.input i` to `.verum`, `.falsum`, or `.input (i - (L_x + 1))`
according to the exact bit layout `pairWord x hW = 1^{L_x} ++ [false] ++ x ++ hW`. -/
def hardwireGatePairRight (L_x : Nat) (hW : BWord) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input i =>
      if i < L_x then .verum
      else if i = L_x then .falsum
      else if i < 2 * L_x + 1 then .input (i - (L_x + 1))
      else if hW.getD (i - (2 * L_x + 1)) false then .verum else .falsum
  | g => g

/-- Hardwire the right component `hW` of `pairWord x hW` into an `OracleCircuit.Circuit`,
producing a circuit on `L_x` inputs with the exact same gate count and no increase in encoded
bit-length. -/
def hardwirePairRight (L_x : Nat) (hW : BWord) (C : OracleCircuit.Circuit) :
    OracleCircuit.Circuit :=
  ⟨L_x, C.gates.map (hardwireGatePairRight L_x hW), C.output⟩

/-- `hardwirePairRight` preserves `OracleCircuit.Circuit.WellFormed`. -/
theorem hardwirePairRight_wellFormed (L_x : Nat) (hW : BWord) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) : (hardwirePairRight L_x hW C).WellFormed := by
  refine ⟨by simpa [hardwirePairRight] using hwf.1, fun i => ?_⟩
  have hi : i.val < C.gates.length := by simpa [hardwirePairRight] using i.isLt
  have hg := hwf.2 ⟨i.val, hi⟩
  simp only [hardwirePairRight, List.getElem_map]
  cases hgate : C.gates[i.val] with
  | falsum => rfl
  | verum => rfl
  | input j =>
      simp only [hardwireGatePairRight]
      split_ifs <;> simp [OracleCircuit.Gate.valid]
      omega
  | neg u => simpa [hardwireGatePairRight, hgate, OracleCircuit.Gate.valid] using hg
  | conj u v => simpa [hardwireGatePairRight, hgate, OracleCircuit.Gate.valid] using hg
  | oracle is => simpa [hardwireGatePairRight, hgate, OracleCircuit.Gate.valid] using hg

/-- Bit lookup of `pairWord x hW` at index `i` when `x.length = L_x`. -/
private theorem lookup_pairWord {L_x : Nat} {x hW : BWord} (hx : x.length = L_x) (i : Nat) :
    OracleCircuit.lookup (pairWord x hW) i =
      if i < L_x then true
      else if i = L_x then false
      else if i < 2 * L_x + 1 then OracleCircuit.lookup x (i - (L_x + 1))
      else hW.getD (i - (2 * L_x + 1)) false := by
  have hpw : pairWord x hW = (List.replicate L_x true ++ [false]) ++ (x ++ hW) := by
    simp only [pairWord, SATCertificate.unary, hx, List.append_assoc]
  unfold OracleCircuit.lookup
  rw [hpw]
  by_cases h1 : i < L_x
  · simp only [h1, ↓reduceIte]
    have hlt1 : i < (List.replicate L_x true ++ [false]).length := by simp; omega
    rw [List.getElem?_append_left hlt1,
      List.getElem?_append_left (by simpa using h1),
      List.getElem?_replicate]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = L_x
    · rw [h2]; simp only [↓reduceIte]
      have hlt1 : L_x < (List.replicate L_x true ++ [false]).length := by simp
      rw [List.getElem?_append_left hlt1,
        List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      rfl
    · simp only [h2, ↓reduceIte]
      have hge1 : (List.replicate L_x true ++ [false]).length ≤ i := by simp; omega
      rw [List.getElem?_append_right hge1]
      have hsub1 : i - (List.replicate L_x true ++ [false]).length = i - (L_x + 1) := by
        simp [List.length_append]
      rw [hsub1]
      by_cases h3 : i < 2 * L_x + 1
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_left (by omega)]
      · simp only [h3, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), hx,
          show i - (L_x + 1) - L_x = i - (2 * L_x + 1) by omega,
          List.getD_eq_getElem?_getD]

/-- Exact evaluation law for `hardwirePairRight`: for every `x` of length `L_x`,
`evalPure (hardwirePairRight L_x hW C) x = evalPure C (pairWord x hW)`. -/
theorem hardwirePairRight_evalPure (L_x : Nat) (hW : BWord) (C : OracleCircuit.Circuit)
    (x : BWord) (hx : x.length = L_x) :
    evalPure (hardwirePairRight L_x hW C) x = evalPure C (pairWord x hW) := by
  unfold evalPure OracleCircuit.evaluate hardwirePairRight
  have hgo : ∀ (gs : List OracleCircuit.Gate) (vals : List Bool),
      OracleCircuit.evalGates emptyOracle x (gs.map (hardwireGatePairRight L_x hW)) vals =
        OracleCircuit.evalGates emptyOracle (pairWord x hW) gs vals := by
    intro gs; induction gs with
    | nil => intro vals; rfl
    | cons g tl ih =>
        intro vals
        simp only [List.map_cons, OracleCircuit.evalGates]
        have hg : (hardwireGatePairRight L_x hW g).eval emptyOracle x vals =
            g.eval emptyOracle (pairWord x hW) vals := by
          cases g with
          | falsum => rfl
          | verum => rfl
          | input i =>
              simp only [hardwireGatePairRight]
              rw [OracleCircuit.Gate.eval, lookup_pairWord hx i]
              split_ifs with h1 h2 h3 h4
              · simp [OracleCircuit.Gate.eval]
              · simp [OracleCircuit.Gate.eval]
              · simp [OracleCircuit.Gate.eval]
              · rw [List.getD_eq_getElem?_getD] at h4
                simp [OracleCircuit.Gate.eval]; exact h4
              · rw [List.getD_eq_getElem?_getD] at h4
                simp [OracleCircuit.Gate.eval]
                cases hb : hW[i - (2 * L_x + 1)]?.getD false
                · rfl
                · exact absurd hb h4
          | neg _ => rfl
          | conj _ _ => rfl
          | oracle _ => rfl
        rw [hg]; exact ih _
  rw [hgo C.gates []]

/-- `hardwirePairRight` never increases `OracleCircuit.encode` bit-length when
`L_x ≤ C.varCount`. -/
theorem hardwirePairRight_encode_le (L_x : Nat) (hW : BWord) (C : OracleCircuit.Circuit)
    (hle : L_x ≤ C.varCount) :
    (OracleCircuit.encode (hardwirePairRight L_x hW C)).length ≤
      (OracleCircuit.encode C).length := by
  have hgates : (OracleCircuit.encodeGates (C.gates.map (hardwireGatePairRight L_x hW))).length ≤
      (OracleCircuit.encodeGates C.gates).length := by
    unfold OracleCircuit.encodeGates
    induction C.gates with
    | nil => simp
    | cons g gs ih =>
        simp only [List.map_cons, List.flatMap_cons, List.length_append]
        have hg : (OracleCircuit.encodeGate (hardwireGatePairRight L_x hW g)).length ≤
            (OracleCircuit.encodeGate g).length := by
          cases g with
          | input i =>
              simp only [hardwireGatePairRight]
              split_ifs <;> simp [OracleCircuit.encodeGate, OracleCircuit.unary_length]
          | _ => exact Nat.le_refl _
        exact Nat.add_le_add hg ih
  unfold OracleCircuit.encode hardwirePairRight
  simp only [List.length_append, OracleCircuit.unary_length, List.length_map]
  omega

/-- Length upper bound on `encodeHittingSetW H` when every coordinate lies in `S_q`. -/
theorem encodeHittingSetW_length_le {r n q : Nat} (H : Fin r → (Fin n → Nat))
    (hHq : ∀ i j, H i j < q) :
    (encodeHittingSetW H).length ≤ r * (2 * (n * (2 * bitLen q + 1)) + 1) := by
  have hpair_le : ∀ (L : List BWord) (B : Nat),
      (∀ w ∈ L, w.length ≤ B) → (encodePairList L).length ≤ L.length * (2 * B + 1) := by
    intro L B; induction L with
    | nil => intro _; simp [encodePairList]
    | cons w ws ih =>
        intro hmem
        rw [encodePairList, pairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hw := hmem w List.mem_cons_self
        have hws := ih fun u hu => hmem u (List.mem_cons_of_mem _ hu)
        exact Nat.le_trans
          (by omega : 2 * w.length + (encodePairList ws).length + 1 ≤
            (encodePairList ws).length + (2 * B + 1))
          (Nat.add_le_add_right hws _)
  have hpt_le : ∀ i : Fin r, (encodePointW (H i)).length ≤ n * (2 * bitLen q + 1) := by
    intro i
    have h1 := hpair_le ((List.finRange n).map fun j => encodeNatB (H i j)) (bitLen q) (by
      intro w hw
      rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
      rw [encodeNatB_length_eq_bitLen]
      exact AT25ConstructiveUnivariateFTAS12Core.bitLen_mono (Nat.le_of_lt (hHq i j)))
    simpa [encodePointW, List.length_map, List.length_finRange] using h1
  have h2 := hpair_le ((List.finRange r).map fun i => encodePointW (H i))
    (n * (2 * bitLen q + 1)) (by
      intro w hw
      rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
      exact hpt_le i)
  simpa [encodeHittingSetW, List.length_map, List.length_finRange] using h2

/-- **Theorem 4.6 (`PIT` and `Bounded PIT` Simultaneously in `P/poly`, Atserias–Tzameret Thm. 4.6):**
There exist uniform constants `c, k : Nat` (depending only on `pitEvalHittingSetW`) such that for
every `n, d, s, q, L_x` with `1 ≤ n`, `1 ≤ d`, and `2 * d * n ≤ q`, there exists a well-formed
pure Boolean circuit `B : OracleCircuit.Circuit` on `L_x` inputs of encoded bit-length
polynomial in `(L_x, n, d, q)` — explicitly
`≤ c * (2 * L_x + 2 + 2 * (L_x + n * bitLen q + 1) + 1 +
  (L_x + n * bitLen q + 1) * (2 * (n * (2 * bitLen q + 1)) + 1) + 1) ^ k` —
such that for every well-formed circuit `C : AlgCircuit ℤ n` with `at25MaxDeg C ≤ d`,
`C.size ≤ s`, and tagged description
`xW = pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n)` of length `L_x`:
1. If `evalPure B xW = true`, then `∀ a : Fin n → ℤ, C.eval a = 0` (semantic `PIT` YES);
2. If `evalPure B xW = false`, then `∃ a : Fin n → Nat, (∀ j, a j < q) ∧ evalGrid C a ≠ 0`
   (explicit `Bounded PIT` counterexample in `S_q^n`). -/
theorem at25_theorem46_pit_in_ppoly :
    ∃ c k : Nat, ∀ (n d s q L_x : Nat),
      1 ≤ n → 1 ≤ d → 2 * d * n ≤ q →
      let r := L_x + n * bitLen q + 1
      let hBound := 2 * r + 1 + r * (2 * (n * (2 * bitLen q + 1)) + 1)
      ∃ B : OracleCircuit.Circuit,
        B.WellFormed ∧ B.varCount = L_x ∧
        (OracleCircuit.encode B).length ≤ c * (2 * L_x + 1 + hBound + 1) ^ k ∧
        ∀ C : AlgCircuit ℤ n, C.WellFormed = true → at25MaxDeg C ≤ d → C.size ≤ s →
          let xW := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n)
          xW.length = L_x →
          (evalPure B xW = true → ∀ a : Fin n → ℤ, C.eval a = 0) ∧
          (evalPure B xW = false →
            ∃ a : Fin n → Nat, (∀ j, a j < q) ∧ evalGrid C a ≠ 0) := by
  rcases pitEvalLang_inPPoly with ⟨c, k, hpp⟩
  refine ⟨c, k, fun n d s q L_x hn hd hq => ?_⟩
  dsimp only
  set r := L_x + n * bitLen q + 1
  have hr : L_x + n * bitLen q < r := Nat.lt_succ_self _
  -- Obtain hitting set `H` for `cktTaggedClass` at slice `(n, d, s, L_x)` via Theorem 4.4.
  rcases at25_hs_exists cktTaggedClass [] hn hd hq hr with ⟨H, hHq, hHhit⟩
  let hW := pairWord (unaryNat r) (encodeHittingSetW H)
  have hhW_le : hW.length ≤ 2 * r + 1 + r * (2 * (n * (2 * bitLen q + 1)) + 1) := by
    have he := encodeHittingSetW_length_le H hHq
    simp only [hW, pairWord_length, unaryNat_length]; omega
  -- Instantiate the `P/poly` circuit for `pitEvalLang` at length `2 * L_x + 1 + hW.length`,
  -- then hardwire `hW` into the right half of `pairWord`.
  rcases hpp (2 * L_x + 1 + hW.length) with ⟨C0, hC0_size, hC0_wf, hC0_var, hC0_eval⟩
  let B := hardwirePairRight L_x hW C0
  refine ⟨B, hardwirePairRight_wellFormed L_x hW C0 hC0_wf, rfl, ?_, ?_⟩
  · have hle1 : (OracleCircuit.encode B).length ≤ (OracleCircuit.encode C0).length :=
      hardwirePairRight_encode_le L_x hW C0 (by omega)
    exact Nat.le_trans hle1 (Nat.le_trans hC0_size
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)))
  · intro C hwf hdeg hsize hxlen
    set xW := pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d)) (unaryNat n)
    have hpw_len : (pairWord xW hW).length = 2 * L_x + 1 + hW.length := by
      simp [pairWord_length, hxlen]; omega
    have hBeval : evalPure B xW = ((List.finRange r).all fun i => decide (evalGrid C (H i) = 0)) := by
      rw [hardwirePairRight_evalPure L_x hW C0 xW hxlen, hC0_eval _ hpw_len]
      unfold pitEvalLang
      have hsp := pitEvalHittingSetW_spec C H hwf hdeg
      dsimp only at hsp
      rw [show pairWord xW hW = pairWord (pairWord (pairWord (encodeAlgCircuitNW C) (unaryNat d))
          (unaryNat n)) (pairWord (unaryNat r) (encodeHittingSetW H)) from rfl, hsp]
      rfl
    have hmem : InClassSlice cktTaggedClass [] n d s L_x C := by
      rw [← hxlen]; exact cktTaggedClass_mem [] C hwf hdeg hsize
    refine ⟨fun ht a => ?_, fun hf => ?_⟩
    · by_contra hne
      rcases hHhit C hmem ⟨a, hne⟩ with ⟨i, hi⟩
      rw [hBeval, List.all_eq_true] at ht
      exact hi (of_decide_eq_true (ht i (List.mem_finRange i)))
    · rw [hBeval] at hf
      have hex : ∃ i : Fin r, evalGrid C (H i) ≠ 0 := by
        by_contra hall
        have hallT : ((List.finRange r).all fun i => decide (evalGrid C (H i) = 0)) = true := by
          rw [List.all_eq_true]; intro i _
          exact decide_eq_true (by_contra fun hne => hall ⟨i, hne⟩)
        rw [hallT] at hf; cases hf
      rcases hex with ⟨i, hi⟩
      exact ⟨H i, hHq i, hi⟩

/-- **Corollary 4.7 (`PIT ≡ Bounded PIT` & Bridge to `SchwartzZippelPIT`, Atserias–Tzameret Cor. 4.7):**
For all `1 ≤ n`, `1 ≤ d`, `2 * d * n ≤ q`, and every well-formed `C : AlgCircuit ℤ n` with
`maxIndivDeg C ≤ d`:
1. Semantic `PIT` (`∀ a : Fin n → ℤ, C.eval a = 0`) is equivalent to `Bounded PIT` over `S_q^n`
   (`∀ a : Fin n → Nat, (∀ j, a j < q) → evalGrid C a = 0`);
2. Both are equivalent to `C.IsZeroPoly` (`C.toMvPoly = 0`), bridging directly to
   `PNP.SchwartzZippelPIT.algCircuit_isZeroPoly_iff_intGrid`. -/
theorem at25_corollary47_pit_equiv_bounded_pit {n d q : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 * d * n ≤ q)
    (C : AlgCircuit ℤ n) (hwf : C.WellFormed = true) (hdeg : maxIndivDeg C ≤ d) :
    ((∀ a : Fin n → ℤ, C.eval a = 0) ↔
      (∀ a : Fin n → Nat, (∀ j, a j < q) → evalGrid C a = 0)) ∧
    ((∀ a : Fin n → ℤ, C.eval a = 0) ↔ C.IsZeroPoly) := by
  have h1 : (∀ a : Fin n → ℤ, C.eval a = 0) ↔
      (∀ a : Fin n → Nat, (∀ j, a j < q) → evalGrid C a = 0) := by
    refine ⟨fun hall a _ => hall (fun j => (a j : ℤ)), fun hbd a => ?_⟩
    by_contra hne
    rcases at25_lemma42_small_witnesses_exists hn hd hq C hwf hdeg ⟨a, hne⟩ with ⟨a', ha'q, ha'ne⟩
    exact ha'ne (hbd a' ha'q)
  have h2 : (∀ a : Fin n → ℤ, C.eval a = 0) ↔ C.IsZeroPoly := by
    rw [algCircuit_isZeroPoly_iff_intGrid C]
    refine ⟨fun hall x _ => hall x, fun hgrid a => ?_⟩
    have hzero : C.IsZeroPoly := (algCircuit_isZeroPoly_iff_intGrid C).mpr hgrid
    exact hzero (RingHom.id ℤ) a
  exact ⟨h1, h2⟩

/-- Bridge from `IsAT25HittingSet` to `PNP.SchwartzZippelPIT.IsHittingSetFor`: every hitting set
`H : Fin r → (Fin n → Nat)` for `InClassSlice Cl e n d s m` induces a finite hitting set
`Finset (Fin n → ℤ)` for all algebraic circuits in that slice. -/
theorem isAT25HittingSet_to_isHittingSetFor (Cl : DefinableCircuitClass) (e : BWord)
    {n d s m q r : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) (hq : 2 * d * n ≤ q)
    {H : Fin r → (Fin n → Nat)} (hH : IsAT25HittingSet Cl e n d s m q r H) :
    IsHittingSetFor ℤ
      (Finset.univ.image fun i : Fin r => fun j : Fin n => (H i j : ℤ))
      (InClassSlice Cl e n d s m) := by
  intro C hmem hnz
  rcases hmem with ⟨x, hxm, hwf, hdeg, hsize, hdec⟩
  have hmid : maxIndivDeg C ≤ d :=
    Nat.le_trans (maxIndivDeg_le_formalDegree C)
      (Nat.le_trans (formalDegree_le_at25MaxDeg C) hdeg)
  have ha : ∃ a : Fin n → ℤ, C.eval a ≠ 0 := by
    by_contra hall
    have hall' : ∀ a : Fin n → ℤ, C.eval a = 0 := fun a =>
      by_contra fun hne => hall ⟨a, hne⟩
    exact hnz ((at25_corollary47_pit_equiv_bounded_pit hn hd hq C hwf hmid).2.mp hall')
  rcases hH.2 C ⟨x, hxm, hwf, hdeg, hsize, hdec⟩ ha with ⟨i, hi⟩
  exact ⟨fun j => (H i j : ℤ), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-! ## Section 6: Compression Polynomial `A_{e,x}` & Algebraic Circuit Realization -/

/-- Exact bit-index `(i * n + j) * qBits + k` into the `m^3`-bit string `y`. -/
def compBitIdx (n qBits i j k : Nat) : Nat :=
  (i * n + j) * qBits + k

/-- Integer value decoded from `qBits` consecutive bits of `y` starting at `(i * n + j) * qBits`. -/
def compBitVal (n qBits : Nat) (y : BWord) (i j : Nat) : Nat :=
  (List.range qBits).foldl (fun acc k =>
    acc + if y.getD (compBitIdx n qBits i j k) false then 2 ^ k else 0) 0

/-- `compBitVal n qBits y i j < 2 ^ qBits` unconditionally for every bitstring `y`. -/
theorem compBitVal_lt_two_pow (n qBits : Nat) (y : BWord) (i j : Nat) :
    compBitVal n qBits y i j < 2 ^ qBits := by
  unfold compBitVal
  have haux : ∀ t, (List.range t).foldl (fun acc k =>
      acc + if y.getD (compBitIdx n qBits i j k) false then 2 ^ k else 0) 0 < 2 ^ t := by
    intro t; induction t with
    | zero => simp
    | succ t' ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have h2 : 2 ^ (t' + 1) = 2 ^ t' + 2 ^ t' := by rw [pow_succ]; omega
        split_ifs <;> omega
  exact haux qBits

/-- Encode a hitting set `H : Fin r → (Fin n → Nat)` into an `L`-bit word by placing bit `k` of
`H i j` at index `(i * n + j) * qBits + k` (padded with `false` outside `[0, r * n * qBits)`). -/
def encodeHittingSetBits (L n r qBits : Nat) (H : Fin r → (Fin n → Nat)) : BWord :=
  (List.range L).map fun idx =>
    let k := idx % qBits
    let ij := idx / qBits
    let j := ij % n
    let i := ij / n
    if hi : i < r then
      if hj : j < n then Nat.testBit (H ⟨i, hi⟩ ⟨j, hj⟩) k else false
    else false

/-- `encodeHittingSetBits L n r qBits H` has exact length `L`. -/
@[simp] theorem encodeHittingSetBits_length (L n r qBits : Nat) (H : Fin r → (Fin n → Nat)) :
    (encodeHittingSetBits L n r qBits H).length = L := by
  simp [encodeHittingSetBits]

/-- Exact bit-decoding recovery: when `r * n * qBits ≤ L` and `H i j < 2 ^ qBits`,
`compBitVal n qBits (encodeHittingSetBits L n r qBits H) i.val j.val = H i j`. -/
theorem compBitVal_encodeHittingSetBits {L n r qBits : Nat} (hqb : 1 ≤ qBits)
    (hL : r * n * qBits ≤ L) (H : Fin r → (Fin n → Nat))
    (hHlt : ∀ i j, H i j < 2 ^ qBits) (i : Fin r) (j : Fin n) :
    compBitVal n qBits (encodeHittingSetBits L n r qBits H) i.val j.val = H i j := by
  have hbit : ∀ k < qBits,
      (encodeHittingSetBits L n r qBits H).getD (compBitIdx n qBits i.val j.val k) false =
        Nat.testBit (H i j) k := by
    intro k hk
    have hidx_lt : compBitIdx n qBits i.val j.val k < L := by
      have hij : i.val * n + j.val < r * n := by
        have h1 : (i.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n i.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h2 : (i.val * n + j.val + 1) * qBits ≤ r * n * qBits :=
        Nat.mul_le_mul_right qBits hij
      rw [Nat.add_mul, Nat.one_mul] at h2
      unfold compBitIdx; omega
    unfold encodeHittingSetBits
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx_lt]),
      Option.getD_some, List.getElem_map, List.getElem_range]
    have hmod_k : compBitIdx n qBits i.val j.val k % qBits = k := by
      unfold compBitIdx
      rw [Nat.mul_comm _ qBits, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hdiv_k : compBitIdx n qBits i.val j.val k / qBits = i.val * n + j.val := by
      unfold compBitIdx
      rw [Nat.mul_comm _ qBits, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
    have hmod_n : (i.val * n + j.val) % n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hdiv_n : (i.val * n + j.val) / n = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    simp only [hmod_k, hdiv_k, hmod_n, hdiv_n, i.isLt, j.isLt, ↓reduceDIte]
  -- Standard binary reconstruction `∑_{k < t} testBit v k * 2^k = v % 2^t`.
  have hsum : ∀ t ≤ qBits,
      (List.range t).foldl (fun acc k =>
        acc + if (encodeHittingSetBits L n r qBits H).getD
            (compBitIdx n qBits i.val j.val k) false then 2 ^ k else 0) 0 =
        H i j % 2 ^ t := by
    intro t; induction t with
    | zero => intro _; simp [Nat.mod_one]
    | succ t' ih =>
        intro ht
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), hbit t' (by omega)]
        have htb : Nat.testBit (H i j) t' = ((H i j / 2 ^ t') % 2 == 1) := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [htb]
        have hmod_split : H i j % 2 ^ (t' + 1) =
            H i j % 2 ^ t' + ((H i j / 2 ^ t') % 2) * 2 ^ t' := by
          have h1 := Nat.div_add_mod (H i j) (2 ^ t')
          have h2 := Nat.div_add_mod (H i j / 2 ^ t') 2
          have hpow : 2 ^ (t' + 1) = 2 ^ t' * 2 := by rw [pow_succ]
          have hlt : H i j % 2 ^ t' + ((H i j / 2 ^ t') % 2) * 2 ^ t' < 2 ^ (t' + 1) := by
            have hrem1 : H i j % 2 ^ t' < 2 ^ t' := Nat.mod_lt _ (Nat.two_pow_pos t')
            have hrem2 : (H i j / 2 ^ t') % 2 < 2 := Nat.mod_lt _ (by decide)
            rw [hpow]; cases hm : (H i j / 2 ^ t') % 2 with
            | zero => omega
            | succ b => have : b = 0 := by omega
                        subst this; simp only [Nat.zero_add, Nat.one_mul]; omega
          have heq : H i j = 2 ^ (t' + 1) * ((H i j / 2 ^ t') / 2) +
              (H i j % 2 ^ t' + ((H i j / 2 ^ t') % 2) * 2 ^ t') := by
            rw [hpow]
            have h3 : 2 ^ t' * (H i j / 2 ^ t') =
                2 ^ t' * (2 * ((H i j / 2 ^ t') / 2) + (H i j / 2 ^ t') % 2) := by rw [h2]
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ t') ((H i j / 2 ^ t') % 2)] at h3
            omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hmod_split]
        cases hm : (H i j / 2 ^ t') % 2 with
        | zero => simp
        | succ b =>
            have hb0 : b = 0 := by have := Nat.mod_lt (H i j / 2 ^ t') (by decide : 0 < 2); omega
            subst hb0; simp
  unfold compBitVal
  rw [hsum qBits (Nat.le_refl qBits), Nat.mod_eq_of_lt (hHlt i j)]

/-- Closed-form polynomial value of the compression polynomial `A_{e,x}` (Eq. 40):
`∏_{i < r} ∑_{j < n} (z j - compBitVal n qBits y i j)^2`. -/
def compressionPolyVal (n r qBits : Nat) (y : BWord) (z : Fin n → ℤ) : ℤ :=
  (List.range r).foldl (fun prod i =>
    prod * (List.finRange n).foldl (fun rowSum j =>
      let diff : ℤ := z j - (compBitVal n qBits y i j.val : ℤ)
      rowSum + diff * diff) 0) 1

/-- **Non-Vanishing at `a_j = 2 * q` (`compressionPolyVal_pos_at_2q`):**
Whenever `1 ≤ n`, `1 ≤ q`, and `2 ^ qBits ≤ 2 * q` (which holds unconditionally for
`qBits = bitLen q`), `compressionPolyVal n r qBits y (fun _ => (2 * q : ℤ)) ≥ (n : ℤ) ^ r ≥ 1`. -/
theorem compressionPolyVal_pos_at_2q {n r q qBits : Nat} (hn : 1 ≤ n)
    (hq2 : 2 ^ qBits ≤ 2 * q) (y : BWord) :
    (n : ℤ) ^ r ≤ compressionPolyVal n r qBits y (fun _ => (2 * q : ℤ)) ∧
    1 ≤ (n : ℤ) ^ r := by
  have hrow : ∀ i, (n : ℤ) ≤ (List.finRange n).foldl (fun rowSum j =>
      let diff : ℤ := (2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)
      rowSum + diff * diff) 0 := by
    intro i
    have haux : ∀ (L : List (Fin n)) (acc : ℤ),
        acc + (L.length : ℤ) ≤ L.foldl (fun rowSum j =>
          let diff : ℤ := (2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)
          rowSum + diff * diff) acc := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons j js ih =>
          intro acc
          have hlt := compBitVal_lt_two_pow n qBits y i j.val
          have hdiff : (1 : ℤ) ≤ (2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ) := by omega
          have hsq : (1 : ℤ) ≤ ((2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)) *
              ((2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)) := by
            have := Int.mul_le_mul hdiff hdiff (by omega) (by omega)
            simpa using this
          have hstep := ih (acc + ((2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)) *
            ((2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)))
          simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          dsimp only at hstep ⊢
          omega
    simpa [List.length_finRange] using haux (List.finRange n) 0
  have hprod : ∀ t, (n : ℤ) ^ t ≤ (List.range t).foldl (fun prod i =>
      prod * (List.finRange n).foldl (fun rowSum j =>
        let diff : ℤ := (2 * q : ℤ) - (compBitVal n qBits y i j.val : ℤ)
        rowSum + diff * diff) 0) 1 := by
    intro t; induction t with
    | zero => simp
    | succ t' ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
        have hpos : (0 : ℤ) ≤ (n : ℤ) ^ t' := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
          exact pow_nonneg this t'
        have hrow_pos : (0 : ℤ) ≤ (List.finRange n).foldl (fun rowSum j =>
            let diff : ℤ := (2 * q : ℤ) - (compBitVal n qBits y t' j.val : ℤ)
            rowSum + diff * diff) 0 := le_trans (Nat.cast_nonneg n) (hrow t')
        exact Int.mul_le_mul ih (hrow t') (Nat.cast_nonneg n) (le_trans hpos ih)
  have h1 : (1 : ℤ) ≤ (n : ℤ) ^ r := by
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
    exact one_le_pow₀ hn1
  exact ⟨hprod r, h1⟩

/-- **Exact Vanishing on Every `H i` (`compressionPolyVal_vanishes_on_H`):**
When `y = encodeHittingSetBits L n r qBits H` (with `1 ≤ qBits`, `r * n * qBits ≤ L`,
`H i j < 2 ^ qBits`), `compressionPolyVal n r qBits y (fun j => (H i j : ℤ)) = 0` for every
`i : Fin r`. -/
theorem compressionPolyVal_vanishes_on_H {L n r qBits : Nat} (hqb : 1 ≤ qBits)
    (hL : r * n * qBits ≤ L) (H : Fin r → (Fin n → Nat))
    (hHlt : ∀ i j, H i j < 2 ^ qBits) (i : Fin r) :
    compressionPolyVal n r qBits (encodeHittingSetBits L n r qBits H)
      (fun j => (H i j : ℤ)) = 0 := by
  let y := encodeHittingSetBits L n r qBits H
  have hrow_zero : (List.finRange n).foldl (fun rowSum j =>
      let diff : ℤ := (H i j : ℤ) - (compBitVal n qBits y i.val j.val : ℤ)
      rowSum + diff * diff) 0 = 0 := by
    have haux : ∀ (L' : List (Fin n)), L'.foldl (fun rowSum j =>
        let diff : ℤ := (H i j : ℤ) - (compBitVal n qBits y i.val j.val : ℤ)
        rowSum + diff * diff) 0 = 0 := by
      intro L'; induction L' with
      | nil => rfl
      | cons j js ih =>
          simp only [List.foldl_cons]
          have hbv := compBitVal_encodeHittingSetBits hqb hL H hHlt i j
          dsimp only [y] at ih ⊢; rw [hbv]; simp [ih]
    exact haux (List.finRange n)
  have hmul_zero : ∀ (L' : List Nat) (acc : ℤ),
      (acc = 0 ∨ i.val ∈ L') →
      L'.foldl (fun prod idx =>
        prod * (List.finRange n).foldl (fun rowSum j =>
          let diff : ℤ := (H i j : ℤ) - (compBitVal n qBits y idx j.val : ℤ)
          rowSum + diff * diff) 0) acc = 0 := by
    intro L'; induction L' with
    | nil => intro acc h; rcases h with rfl | hm; rfl; cases hm
    | cons idx idxs ih =>
        intro acc h
        simp only [List.foldl_cons]
        rcases h with rfl | hm
        · apply ih; left; simp
        · rcases List.mem_cons.mp hm with rfl | htl
          · apply ih; left; rw [hrow_zero]; simp
          · apply ih; right; exact htl
  unfold compressionPolyVal
  exact hmul_zero (List.range r) 1 (Or.inr (List.mem_range.mpr i.isLt))

/-- **Negative Boundary Check at `a_j = q` (`compressionPolyVal_at_q_can_vanish`):**
At `q = 5, qBits = bitLen 5 = 3`, `n = 1, r = 1`, setting `y = [true, false, true]` encodes `5`,
so `A_{e,x}(5) = 0` — demonstrating why AT25 §5.3 must evaluate at `a_j = 2 * q` rather than `q`. -/
theorem compressionPolyVal_at_q_can_vanish :
    bitLen 5 = 3 ∧
    compressionPolyVal 1 1 3 [true, false, true] (fun _ => (5 : ℤ)) = 0 ∧
    compressionPolyVal 1 1 3 [true, false, true] (fun _ => (10 : ℤ)) = 25 := by
  have hb : bitLen 5 = 3 := by
    have h1 : bitLen 5 ≤ 3 := (bitLen_le_iff_lt_two_pow 5 3).mpr (by decide)
    have h2 : ¬(bitLen 5 ≤ 2) := fun h => by have := (bitLen_le_iff_lt_two_pow 5 2).mp h; omega
    omega
  exact ⟨hb, by decide, by decide⟩

/-- Fixed gate list for the base wires of `compressionCircuit`:
- wire `0`: `.const 0`
- wire `1`: `.const 1`
- wires `2 .. 2 + qBits - 1`: `-2^k` (`k = 0`: `.const (-1)`, `k > 0`: `.add (1 + k) (1 + k)`)
- wires `2 + qBits .. 2 + qBits + n - 1`: `.var j` (`j < n`). -/
def compBaseGates (n qBits : Nat) : List (AlgGate ℤ n) :=
  [.const 0, .const 1] ++
  ((List.range qBits).map fun k => if k = 0 then .const (-1) else .add (1 + k) (1 + k)) ++
  ((List.finRange n).map fun j => .var j)

/-- Exact number of gates in `compBaseGates n qBits`. -/
@[simp] theorem compBaseGates_length (n qBits : Nat) :
    (compBaseGates n qBits).length = 2 + qBits + n := by
  simp [compBaseGates]; omega

/-- Construct the explicit straight-line gate list and output wire index of `A_{e,x}`
(`compressionCircuit n r qBits y : AlgCircuit ℤ n`) using uniform deterministic wire indexing. -/
def compBuildLoop (n r qBits : Nat) (y : BWord) : List (AlgGate ℤ n) × Nat :=
  let initGs := compBaseGates n qBits
  let initLen := 2 + qBits + n
  -- Outer fold over `i = 0 .. r - 1`: maintain `(gatesRev, curLen, prodWire)`.
  let res := (List.range r).foldl (fun (st : List (AlgGate ℤ n) × Nat × Nat) i =>
    let gs0 := st.1; let len0 := st.2.1; let prodW := st.2.2
    -- Middle fold over `j = 0 .. n - 1`: maintain `(gatesRev, curLen, rowSumWire)`.
    let rowRes := (List.range n).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
      let gs1 := rst.1; let len1 := rst.2.1; let rowW := rst.2.2
      let varW := 2 + qBits + j
      -- Inner fold over `k = 0 .. qBits - 1`: subtract `bit(i, j, k) * 2^k` via wire `2 + k` or `0`.
      let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
        let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
        let termW := if y.getD (compBitIdx n qBits i j k) false then 2 + k else 0
        (.add accW termW :: gs2, len2 + 1, len2))
        (gs1, len1, varW)
      let gsD := diffRes.1; let lenD := diffRes.2.1; let diffW := diffRes.2.2
      -- Emit `sq := mul diffW diffW` at `lenD`, then `rowSum := add rowW sq` at `lenD + 1`.
      (.add rowW lenD :: .mul diffW diffW :: gsD, lenD + 2, lenD + 1))
      (gs0, len0, 0)
    let gsR := rowRes.1; let lenR := rowRes.2.1; let rowW := rowRes.2.2
    -- Emit `prod := mul prodW rowW` at `lenR`.
    (.mul prodW rowW :: gsR, lenR + 1, lenR))
    (initGs.reverse, initLen, 1)
  (res.1.reverse, res.2.2)

/-- Explicit algebraic circuit `A_{e,x} : AlgCircuit ℤ n` computing `compressionPolyVal n r qBits y`. -/
def compressionCircuit (n r qBits : Nat) (y : BWord) : AlgCircuit ℤ n :=
  let (gs, outW) := compBuildLoop n r qBits y
  ⟨gs, outW⟩

/-- Exact positive syntactic size (`gates.length + 1`) formula for `compressionCircuit n r qBits y`. -/
def compressionSize (n r qBits : Nat) : Nat :=
  3 + qBits + n + r * (n * (qBits + 2) + 1)


/-- Helper: extending `evalAlgGates` across concatenated gate lists. -/
private theorem evalAlgGates_append {n : Nat} (z : Fin n → ℤ) (vals : List ℤ)
    (gs₁ gs₂ : List (AlgGate ℤ n)) :
    evalAlgGates (RingHom.id ℤ) z vals (gs₁ ++ gs₂) =
      evalAlgGates (RingHom.id ℤ) z (evalAlgGates (RingHom.id ℤ) z vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalAlgGates, ih]

/-- Helper: length of `evalAlgGates`. -/
private theorem evalAlgGates_length {n : Nat} (z : Fin n → ℤ) (vals : List ℤ)
    (gs : List (AlgGate ℤ n)) :
    (evalAlgGates (RingHom.id ℤ) z vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalAlgGates]
  | cons g gs ih => simp only [evalAlgGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

/-- Helper: prefix preservation for `evalAlgGates`. -/
private theorem evalAlgGates_prefix_getD {n : Nat} (z : Fin n → ℤ) (vals : List ℤ)
    (gs : List (AlgGate ℤ n)) (idx : Nat) (hidx : idx < vals.length) :
    (evalAlgGates (RingHom.id ℤ) z vals gs).getD idx 0 = vals.getD idx 0 := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalAlgGates]
      rw [ih _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]

/-- Helper: `algGatesValid` across concatenated gate lists. -/
private theorem algGatesValid_append {n : Nat} (m : Nat) (gs₁ gs₂ : List (AlgGate ℤ n)) :
    algGatesValid m (gs₁ ++ gs₂) = (algGatesValid m gs₁ && algGatesValid (m + gs₁.length) gs₂) := by
  induction gs₁ generalizing m with
  | nil => simp [algGatesValid]
  | cons g gs ih =>
      simp only [List.cons_append, algGatesValid, List.length_cons, ih, Bool.and_assoc]
      rw [show m + 1 + gs.length = m + (gs.length + 1) by omega]

/-- Helper: `at25WireDegs` across concatenated gate lists. -/
private theorem at25WireDegs_append {n : Nat} (ds : List Nat) (gs₁ gs₂ : List (AlgGate ℤ n)) :
    at25WireDegs ds (gs₁ ++ gs₂) = at25WireDegs (at25WireDegs ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, at25WireDegs, ih]

/-- **Structural & Semantic Properties of `compressionCircuit n r qBits y`:**
1. Exact size `C.size = compressionSize n r qBits`;
2. `C.WellFormed = true`;
3. `HasUnitConstGates C` (every constant gate is in `{-1, 0, 1}`);
4. `at25MaxDeg C ≤ 2 * r + 1`;
5. Exact evaluation `C.eval z = compressionPolyVal n r qBits y z` for every `z : Fin n → ℤ`. -/
theorem compressionCircuit_spec (n r qBits : Nat) (y : BWord) :
    let C := compressionCircuit n r qBits y
    C.size = compressionSize n r qBits ∧
    C.WellFormed = true ∧
    HasUnitConstGates C ∧
    at25MaxDeg C ≤ 2 * r + 1 ∧
    ∀ z : Fin n → ℤ, C.eval z = compressionPolyVal n r qBits y z := by
  -- Step 1: Analyze `compBaseGates n qBits`.
  let base := compBaseGates n qBits
  have hbase_wf : algGatesValid 0 base = true := by
    have hpow : ∀ t, algGatesValid 2 ((List.range t).map fun k =>
        if k = 0 then (AlgGate.const (-1) : AlgGate ℤ n) else .add (1 + k) (1 + k)) = true := by
      intro t; induction t with
      | zero => rfl
      | succ t' ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, algGatesValid_append, ih,
            List.length_map, List.length_range]
          cases t' with
          | zero => rfl
          | succ t'' => simp [algGatesValid, AlgGate.valid]
    have hvar : ∀ (L : List (Fin n)) (m : Nat),
        algGatesValid m (L.map fun j => (AlgGate.var j : AlgGate ℤ n)) = true := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons j js ih => intro m; simp [algGatesValid, AlgGate.valid, ih]
    unfold base compBaseGates
    rw [algGatesValid_append, algGatesValid_append]
    simp [algGatesValid, AlgGate.valid, hpow qBits, hvar]
  have hbase_unit : ∀ g ∈ base, ∀ c : ℤ, g = .const c → c = -1 ∨ c = 0 ∨ c = 1 := by
    intro g hg c hgc
    unfold base compBaseGates at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with ((rfl | rfl) | ⟨k, _, rfl⟩) | ⟨j, _, rfl⟩
    · injection hgc with h; right; left; exact h.symm
    · injection hgc with h; right; right; exact h.symm
    · split_ifs at hgc; · injection hgc with h; left; exact h.symm
    · cases hgc
  have hbase_deg : ∀ d ∈ at25WireDegs [] base, d ≤ 1 := by
    have hpow_d : ∀ t, ∀ d ∈ at25WireDegs [1, 1] ((List.range t).map fun k =>
        if k = 0 then (AlgGate.const (-1) : AlgGate ℤ n) else .add (1 + k) (1 + k)), d ≤ 1 := by
      intro t; induction t with
      | zero => intro d hd; simp [at25WireDegs] at hd; subst hd; decide
      | succ t' ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, at25WireDegs_append]
          set ds := at25WireDegs [1, 1] ((List.range t').map fun k =>
            if k = 0 then (AlgGate.const (-1) : AlgGate ℤ n) else .add (1 + k) (1 + k))
          intro d hd
          simp only [at25WireDegs, List.mem_append, List.mem_singleton] at hd
          rcases hd with hmem | rfl
          · exact ih d hmem
          · cases t' with
            | zero => simp [at25GateDeg]
            | succ t'' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, at25GateDeg, max_self]
                by_cases hlt : 1 + (t'' + 1) < ds.length
                · have hget : ds.getD (1 + (t'' + 1)) 1 = ds[1 + (t'' + 1)]'hlt := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                  rw [hget]; exact ih _ (List.getElem_mem hlt)
                · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ds.length ≤ 1 + (t'' + 1))]
    have hvar_d : ∀ (L : List (Fin n)) (ds : List Nat), (∀ d ∈ ds, d ≤ 1) →
        ∀ d ∈ at25WireDegs ds (L.map fun j => (AlgGate.var j : AlgGate ℤ n)), d ≤ 1 := by
      intro L; induction L with
      | nil => intro ds hds d hd; exact hds d hd
      | cons j js ih =>
          intro ds hds
          simp only [List.map_cons, at25WireDegs, at25GateDeg]
          exact ih _ fun d hd => by
            rcases List.mem_append.mp hd with hm | hm
            · exact hds d hm
            · simp at hm; omega
    unfold base compBaseGates
    rw [at25WireDegs_append, at25WireDegs_append]
    exact hvar_d _ _ (hpow_d qBits)
  have hbase_eval : ∀ z : Fin n → ℤ,
      let vals := evalAlgGates (RingHom.id ℤ) z [] base
      vals.getD 0 0 = 0 ∧ vals.getD 1 0 = 1 ∧
      (∀ k < qBits, vals.getD (2 + k) 0 = -(2 : ℤ) ^ k) ∧
      (∀ j : Fin n, vals.getD (2 + qBits + j.val) 0 = z j) := by
    intro z
    have hpow_v : ∀ t,
        let v := evalAlgGates (RingHom.id ℤ) z [0, 1] ((List.range t).map fun k =>
          if k = 0 then (AlgGate.const (-1) : AlgGate ℤ n) else .add (1 + k) (1 + k))
        v.getD 0 0 = 0 ∧ v.getD 1 0 = 1 ∧ ∀ k < t, v.getD (2 + k) 0 = -(2 : ℤ) ^ k := by
      intro t; induction t with
      | zero => exact ⟨rfl, rfl, fun k hk => by omega⟩
      | succ t' ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, evalAlgGates_append]
          set v := evalAlgGates (RingHom.id ℤ) z [0, 1] ((List.range t').map fun k =>
            if k = 0 then (AlgGate.const (-1) : AlgGate ℤ n) else .add (1 + k) (1 + k))
          have hvlen : v.length = 2 + t' := by
            dsimp only [v]; rw [evalAlgGates_length]; simp
          have hpre : ∀ idx < 2 + t',
              (evalAlgGates (RingHom.id ℤ) z v
                [if t' = 0 then .const (-1) else .add (1 + t') (1 + t')]).getD idx 0 =
                v.getD idx 0 :=
            fun idx hidx => evalAlgGates_prefix_getD z v _ idx (by omega)
          refine ⟨by rw [hpre 0 (by omega)]; exact ih.1,
            by rw [hpre 1 (by omega)]; exact ih.2.1, fun k hk => ?_⟩
          by_cases hkt : k < t'
          · rw [hpre (2 + k) (by omega)]; exact ih.2.2 k hkt
          · have hkeq : k = t' := by omega
            subst hkeq
            simp only [evalAlgGates, List.getD_eq_getElem?_getD,
              show 2 + k = v.length by omega, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            cases k with
            | zero => simp [evalAlgGate]
            | succ k' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, evalAlgGate]
                have hprev := ih.2.2 k' (Nat.lt_succ_self k')
                rw [show 1 + (k' + 1) = 2 + k' by omega, hprev, pow_succ]
                omega
    have hvar_v : ∀ (m : Nat) (v0 : List ℤ), v0.length = 2 + qBits →
        let v := evalAlgGates (RingHom.id ℤ) z v0
          (((List.finRange n).take m).map fun j => (AlgGate.var j : AlgGate ℤ n))
        (∀ idx < 2 + qBits, v.getD idx 0 = v0.getD idx 0) ∧
        ∀ (j : Fin n), j.val < m → v.getD (2 + qBits + j.val) 0 = z j := by
      intro m; induction m with
      | zero => intro v0 _; exact ⟨fun _ _ => rfl, fun _ hj => by omega⟩
      | succ m' ih =>
          intro v0 hv0
          by_cases hm' : m' < n
          · have htake : (List.finRange n).take (m' + 1) =
                (List.finRange n).take m' ++ [⟨m', hm'⟩] := by
              rw [List.take_succ_eq_append_getElem (by simp [hm'])]; simp
            rw [htake, List.map_append, List.map_singleton, evalAlgGates_append]
            set v1 := evalAlgGates (RingHom.id ℤ) z v0
              (((List.finRange n).take m').map fun j => (AlgGate.var j : AlgGate ℤ n))
            have hv1len : v1.length = 2 + qBits + m' := by
              dsimp only [v1]; rw [evalAlgGates_length]; simp [hv0, Nat.min_eq_left (Nat.le_of_lt hm')]
            refine ⟨fun idx hidx => ?_, fun j hj => ?_⟩
            · rw [evalAlgGates_prefix_getD z v1 _ idx (by omega)]
              exact (ih v0 hv0).1 idx hidx
            · by_cases hjm : j.val < m'
              · rw [evalAlgGates_prefix_getD z v1 _ (2 + qBits + j.val) (by omega)]
                exact (ih v0 hv0).2 j hjm
              · have hjeq : j = ⟨m', hm'⟩ := Fin.ext (by change j.val = m'; omega)
                subst hjeq
                simp only [evalAlgGates, evalAlgGate, List.getD_eq_getElem?_getD]
                rw [show 2 + qBits + m' = v1.length by omega,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                rfl
          · have ht1 : (List.finRange n).take (m' + 1) = List.finRange n :=
              List.take_of_length_le (by simp; omega)
            have ht2 : (List.finRange n).take m' = List.finRange n :=
              List.take_of_length_le (by simp; omega)
            rw [ht1, ← ht2]
            exact ⟨(ih v0 hv0).1, fun j _ => (ih v0 hv0).2 j (by omega)⟩
    dsimp only [base, compBaseGates]
    rw [evalAlgGates_append, evalAlgGates_append]
    set vP := evalAlgGates (RingHom.id ℤ) z [0, 1] ((List.range qBits).map fun k =>
      if k = 0 then (AlgGate.const (-1) : AlgGate ℤ n) else .add (1 + k) (1 + k))
    have hvP_eq : evalAlgGates (RingHom.id ℤ) z [] [.const 0, .const 1] = [0, 1] := rfl
    rw [hvP_eq]
    have hvP_len : vP.length = 2 + qBits := by
      dsimp only [vP]; rw [evalAlgGates_length]; simp
    have hV := hvar_v n vP hvP_len
    rw [List.take_of_length_le (by simp)] at hV
    have hP := hpow_v qBits
    refine ⟨by rw [hV.1 0 (by omega)]; exact hP.1,
      by rw [hV.1 1 (by omega)]; exact hP.2.1,
      fun k hk => by rw [hV.1 (2 + k) (by omega)]; exact hP.2.2 k hk,
      fun j => hV.2 j j.isLt⟩
  -- Step 2: Unified invariant for the 3-level loop of `compBuildLoop`.
  let baseLen := 2 + qBits + n
  let ValidState (maxD : Nat) (gsRev : List (AlgGate ℤ n)) (len outW : Nat) (valFn : (Fin n → ℤ) → ℤ) : Prop :=
    let gs := gsRev.reverse
    gs.length = len ∧ baseLen ≤ len ∧ outW < len ∧
    algGatesValid 0 gs = true ∧
    (∀ g ∈ gs, ∀ c : ℤ, g = .const c → c = -1 ∨ c = 0 ∨ c = 1) ∧
    (∀ d ∈ at25WireDegs [] gs, d ≤ maxD) ∧
    (∀ z : Fin n → ℤ,
      let vals := evalAlgGates (RingHom.id ℤ) z [] gs
      vals.getD 0 0 = 0 ∧ vals.getD 1 0 = 1 ∧
      (∀ k < qBits, vals.getD (2 + k) 0 = -(2 : ℤ) ^ k) ∧
      (∀ j : Fin n, vals.getD (2 + qBits + j.val) 0 = z j) ∧
      vals.getD outW 0 = valFn z)
  -- Helper: pushing one `.add u v` or `.mul u v` gate preserves `ValidState`.
  have hpush_add : ∀ {gsRev len u v du dv maxD} {fu fv : (Fin n → ℤ) → ℤ},
      let gs := gsRev.reverse
      gs.length = len → baseLen ≤ len → u < len → v < len →
      algGatesValid 0 gs = true →
      (∀ g ∈ gs, ∀ c : ℤ, g = .const c → c = -1 ∨ c = 0 ∨ c = 1) →
      (∀ d ∈ at25WireDegs [] gs, d ≤ maxD) →
      (at25WireDegs [] gs).getD u 1 ≤ du → (at25WireDegs [] gs).getD v 1 ≤ dv →
      (∀ z, let vals := evalAlgGates (RingHom.id ℤ) z [] gs
        vals.getD 0 0 = 0 ∧ vals.getD 1 0 = 1 ∧
        (∀ k < qBits, vals.getD (2 + k) 0 = -(2 : ℤ) ^ k) ∧
        (∀ j : Fin n, vals.getD (2 + qBits + j.val) 0 = z j) ∧
        vals.getD u 0 = fu z ∧ vals.getD v 0 = fv z) →
      ValidState (max maxD (max du dv)) (.add u v :: gsRev) (len + 1) len (fun z => fu z + fv z) ∧
      (at25WireDegs [] (.add u v :: gsRev).reverse).getD len 1 ≤ max du dv := by
    intro gsRev len u v du dv maxD fu fv gs hlen hbl hu hv hwf hunit hdeg hdu hdv hev
    have hrev : (.add u v :: gsRev).reverse = gs ++ [.add u v] := by simp [gs]
    have hdeg_new : at25GateDeg (at25WireDegs [] gs) (.add u v : AlgGate ℤ n) ≤ max du dv :=
      max_le_max hdu hdv
    have hdeg_at : (at25WireDegs [] (gs ++ [.add u v])).getD len 1 =
        at25GateDeg (at25WireDegs [] gs) (.add u v : AlgGate ℤ n) := by
      rw [at25WireDegs_append]; simp only [at25WireDegs]
      have hl : (at25WireDegs [] gs).length = len := by simp [at25WireDegs_length, hlen]
      simp [List.getD_eq_getElem?_getD, hl]
    refine ⟨?_, by rw [hrev, hdeg_at]; exact hdeg_new⟩
    refine ⟨by simp [hrev, hlen], by omega, Nat.lt_succ_self len, ?_, ?_, ?_, ?_⟩
    · rw [hrev, algGatesValid_append, hwf, Nat.zero_add, hlen]
      simp [algGatesValid, AlgGate.valid, hu, hv]
    · intro g hg c hgc
      rw [hrev, List.mem_append, List.mem_singleton] at hg
      rcases hg with hm | rfl
      · exact hunit g hm c hgc
      · cases hgc
    · intro d hd
      rw [hrev, at25WireDegs_append] at hd
      simp only [at25WireDegs, List.mem_append, List.mem_singleton] at hd
      rcases hd with hm | rfl
      · exact Nat.le_trans (hdeg d hm) (le_max_left _ _)
      · exact Nat.le_trans hdeg_new (le_max_right _ _)
    · intro z
      rw [hrev, evalAlgGates_append]
      set vals := evalAlgGates (RingHom.id ℤ) z [] gs
      have hvlen : vals.length = len := by dsimp only [vals]; rw [evalAlgGates_length]; simp [hlen]
      have hpre : ∀ idx < len, (evalAlgGates (RingHom.id ℤ) z vals [.add u v]).getD idx 0 =
          vals.getD idx 0 := fun idx hi => evalAlgGates_prefix_getD z vals _ idx (by omega)
      have hz := hev z
      refine ⟨by rw [hpre 0 (by omega)]; exact hz.1,
        by rw [hpre 1 (by omega)]; exact hz.2.1,
        fun k hk => by rw [hpre (2 + k) (by omega)]; exact hz.2.2.1 k hk,
        fun j => by rw [hpre (2 + qBits + j.val) (by omega)]; exact hz.2.2.2.1 j, ?_⟩
      have huV : vals.getD u 0 = fu z := hz.2.2.2.2.1
      have hvV : vals.getD v 0 = fv z := hz.2.2.2.2.2
      simp only [evalAlgGates, evalAlgGate, huV, hvV, List.getD_eq_getElem?_getD, ← hvlen,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hpush_mul : ∀ {gsRev len u v du dv maxD} {fu fv : (Fin n → ℤ) → ℤ},
      let gs := gsRev.reverse
      gs.length = len → baseLen ≤ len → u < len → v < len →
      algGatesValid 0 gs = true →
      (∀ g ∈ gs, ∀ c : ℤ, g = .const c → c = -1 ∨ c = 0 ∨ c = 1) →
      (∀ d ∈ at25WireDegs [] gs, d ≤ maxD) →
      (at25WireDegs [] gs).getD u 1 ≤ du → (at25WireDegs [] gs).getD v 1 ≤ dv →
      (∀ z, let vals := evalAlgGates (RingHom.id ℤ) z [] gs
        vals.getD 0 0 = 0 ∧ vals.getD 1 0 = 1 ∧
        (∀ k < qBits, vals.getD (2 + k) 0 = -(2 : ℤ) ^ k) ∧
        (∀ j : Fin n, vals.getD (2 + qBits + j.val) 0 = z j) ∧
        vals.getD u 0 = fu z ∧ vals.getD v 0 = fv z) →
      ValidState (max maxD (du + dv)) (.mul u v :: gsRev) (len + 1) len (fun z => fu z * fv z) ∧
      (at25WireDegs [] (.mul u v :: gsRev).reverse).getD len 1 ≤ du + dv := by
    intro gsRev len u v du dv maxD fu fv gs hlen hbl hu hv hwf hunit hdeg hdu hdv hev
    have hrev : (.mul u v :: gsRev).reverse = gs ++ [.mul u v] := by simp [gs]
    have hdeg_new : at25GateDeg (at25WireDegs [] gs) (.mul u v : AlgGate ℤ n) ≤ du + dv :=
      Nat.add_le_add hdu hdv
    have hdeg_at : (at25WireDegs [] (gs ++ [.mul u v])).getD len 1 =
        at25GateDeg (at25WireDegs [] gs) (.mul u v : AlgGate ℤ n) := by
      rw [at25WireDegs_append]; simp only [at25WireDegs]
      have hl : (at25WireDegs [] gs).length = len := by simp [at25WireDegs_length, hlen]
      simp [List.getD_eq_getElem?_getD, hl]
    refine ⟨?_, by rw [hrev, hdeg_at]; exact hdeg_new⟩
    refine ⟨by simp [hrev, hlen], by omega, Nat.lt_succ_self len, ?_, ?_, ?_, ?_⟩
    · rw [hrev, algGatesValid_append, hwf, Nat.zero_add, hlen]
      simp [algGatesValid, AlgGate.valid, hu, hv]
    · intro g hg c hgc
      rw [hrev, List.mem_append, List.mem_singleton] at hg
      rcases hg with hm | rfl
      · exact hunit g hm c hgc
      · cases hgc
    · intro d hd
      rw [hrev, at25WireDegs_append] at hd
      simp only [at25WireDegs, List.mem_append, List.mem_singleton] at hd
      rcases hd with hm | rfl
      · exact Nat.le_trans (hdeg d hm) (le_max_left _ _)
      · exact Nat.le_trans hdeg_new (le_max_right _ _)
    · intro z
      rw [hrev, evalAlgGates_append]
      set vals := evalAlgGates (RingHom.id ℤ) z [] gs
      have hvlen : vals.length = len := by dsimp only [vals]; rw [evalAlgGates_length]; simp [hlen]
      have hpre : ∀ idx < len, (evalAlgGates (RingHom.id ℤ) z vals [.mul u v]).getD idx 0 =
          vals.getD idx 0 := fun idx hi => evalAlgGates_prefix_getD z vals _ idx (by omega)
      have hz := hev z
      refine ⟨by rw [hpre 0 (by omega)]; exact hz.1,
        by rw [hpre 1 (by omega)]; exact hz.2.1,
        fun k hk => by rw [hpre (2 + k) (by omega)]; exact hz.2.2.1 k hk,
        fun j => by rw [hpre (2 + qBits + j.val) (by omega)]; exact hz.2.2.2.1 j, ?_⟩
      have huV : vals.getD u 0 = fu z := hz.2.2.2.2.1
      have hvV : vals.getD v 0 = fv z := hz.2.2.2.2.2
      simp only [evalAlgGates, evalAlgGate, huV, hvV, List.getD_eq_getElem?_getD, ← hvlen,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  -- Helper: wire degrees of base wires `w < baseLen` remain `≤ 1` after any gate extension.
  have hbase_deg_at : ∀ {gs : List (AlgGate ℤ n)} {w : Nat},
      gs.take baseLen = base → baseLen ≤ gs.length → w < baseLen →
      (at25WireDegs [] gs).getD w 1 ≤ 1 := by
    intro gs w htk hlen hw
    have hsplit : gs = base ++ gs.drop baseLen := by rw [← htk, List.take_append_drop]
    rw [hsplit, at25WireDegs_append]
    have hpre : (at25WireDegs (at25WireDegs [] base) (gs.drop baseLen)).getD w 1 =
        (at25WireDegs [] base).getD w 1 := by
      have hlt : w < (at25WireDegs [] base).length := by simp [at25WireDegs_length, base, baseLen, hw]
      have haux : ∀ (ds : List Nat) (tl : List (AlgGate ℤ n)), w < ds.length →
          (at25WireDegs ds tl).getD w 1 = ds.getD w 1 := by
        intro ds tl; induction tl generalizing ds with
        | nil => intro _; rfl
        | cons g gs' ih =>
            intro hw'
            simp only [at25WireDegs]
            rw [ih _ (by simp; omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hw']
      exact haux _ _ hlt
    rw [hpre]
    have hlt : w < (at25WireDegs [] base).length := by simp [at25WireDegs_length, base, baseLen, hw]
    let D := at25WireDegs [] base
    have hget : D.getD w 1 = D[w]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    change D.getD w 1 ≤ 1; rw [hget]
    exact hbase_deg _ (List.getElem_mem hlt)
  -- Helper: `at25WireDegs` prefix preservation on any `gsRev.reverse`.
  have hdeg_pres : ∀ (ds : List Nat) (tl : List (AlgGate ℤ n)) (idx : Nat), idx < ds.length →
      (at25WireDegs ds tl).getD idx 1 = ds.getD idx 1 := by
    intro ds tl; induction tl generalizing ds with
    | nil => intro _ _; rfl
    | cons g gs' ih =>
        intro idx hidx
        simp only [at25WireDegs]
        rw [ih _ idx (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
  -- Helper: `ValidState` induction across the outer `r`-loop.
  have houter : ∀ t,
      let st := (List.range t).foldl (fun (st : List (AlgGate ℤ n) × Nat × Nat) i =>
        let gs0 := st.1; let len0 := st.2.1; let prodW := st.2.2
        let rowRes := (List.range n).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
          let gs1 := rst.1; let len1 := rst.2.1; let rowW := rst.2.2
          let varW := 2 + qBits + j
          let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
            let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
            let termW := if y.getD (compBitIdx n qBits i j k) false then 2 + k else 0
            (.add accW termW :: gs2, len2 + 1, len2))
            (gs1, len1, varW)
          let gsD := diffRes.1; let lenD := diffRes.2.1; let diffW := diffRes.2.2
          (.add rowW lenD :: .mul diffW diffW :: gsD, lenD + 2, lenD + 1))
          (gs0, len0, 0)
        let gsR := rowRes.1; let lenR := rowRes.2.1; let rowW := rowRes.2.2
        (.mul prodW rowW :: gsR, lenR + 1, lenR))
        (base.reverse, baseLen, 1)
      st.2.1 = baseLen + t * (n * (qBits + 2) + 1) ∧
      st.1.reverse.take baseLen = base ∧
      (at25WireDegs [] st.1.reverse).getD st.2.2 1 ≤ 2 * t + 1 ∧
      ValidState (2 * t + 1) st.1 st.2.1 st.2.2 (fun z =>
        (List.range t).foldl (fun prod i =>
          prod * (List.finRange n).foldl (fun rowSum j =>
            let diff : ℤ := z j - (compBitVal n qBits y i j.val : ℤ)
            rowSum + diff * diff) 0) 1) := by
    intro t; induction t with
    | zero =>
        dsimp only [ValidState]
        simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero,
          List.reverse_reverse]
        have hlen_b : base.length = baseLen := compBaseGates_length n qBits
        refine ⟨trivial, by rw [List.take_of_length_le (Nat.le_of_eq hlen_b)], ?_,
          hlen_b, Nat.le_refl _, by dsimp only [baseLen]; omega, hbase_wf, hbase_unit,
          fun d hd => Nat.le_trans (hbase_deg d hd) (Nat.le_refl 1), fun z => ?_⟩
        · have h1 : 1 < baseLen := by dsimp only [baseLen]; omega
          exact hbase_deg_at (List.take_of_length_le (Nat.le_of_eq hlen_b)) (Nat.le_of_eq hlen_b.symm) h1
        · have hv := hbase_eval z
          exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, hv.2.1⟩
    | succ t' ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st0 := (List.range t').foldl (fun (st : List (AlgGate ℤ n) × Nat × Nat) i =>
          let gs0 := st.1; let len0 := st.2.1; let prodW := st.2.2
          let rowRes := (List.range n).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
            let gs1 := rst.1; let len1 := rst.2.1; let rowW := rst.2.2
            let varW := 2 + qBits + j
            let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
              let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
              let termW := if y.getD (compBitIdx n qBits i j k) false then 2 + k else 0
              (.add accW termW :: gs2, len2 + 1, len2))
              (gs1, len1, varW)
            let gsD := diffRes.1; let lenD := diffRes.2.1; let diffW := diffRes.2.2
            (.add rowW lenD :: .mul diffW diffW :: gsD, lenD + 2, lenD + 1))
            (gs0, len0, 0)
          let gsR := rowRes.1; let lenR := rowRes.2.1; let rowW := rowRes.2.2
          (.mul prodW rowW :: gsR, lenR + 1, lenR))
          (base.reverse, baseLen, 1)
        rcases ih with ⟨hlen0, htk0, hdegP0, hvs0⟩
        let prodFn : (Fin n → ℤ) → ℤ := fun z =>
          (List.range t').foldl (fun prod i =>
            prod * (List.finRange n).foldl (fun rowSum j =>
              let diff : ℤ := z j - (compBitVal n qBits y i j.val : ℤ)
              rowSum + diff * diff) 0) 1
        -- Middle `j`-loop invariant for row `t'`.
        have hmid : ∀ m ≤ n,
            let rst := (List.range m).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
              let gs1 := rst.1; let len1 := rst.2.1; let rowW := rst.2.2
              let varW := 2 + qBits + j
              let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
                let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
                let termW := if y.getD (compBitIdx n qBits t' j k) false then 2 + k else 0
                (.add accW termW :: gs2, len2 + 1, len2))
                (gs1, len1, varW)
              let gsD := diffRes.1; let lenD := diffRes.2.1; let diffW := diffRes.2.2
              (.add rowW lenD :: .mul diffW diffW :: gsD, lenD + 2, lenD + 1))
              (st0.1, st0.2.1, 0)
            rst.2.1 = st0.2.1 + m * (qBits + 2) ∧
            rst.1.reverse.take st0.2.1 = st0.1.reverse ∧
            (at25WireDegs [] rst.1.reverse).getD rst.2.2 1 ≤ 2 ∧
            ValidState (max (2 * t' + 1) 2) rst.1 rst.2.1 rst.2.2 (fun z =>
              ((List.finRange n).take m).foldl (fun rowSum j =>
                let diff : ℤ := z j - (compBitVal n qBits y t' j.val : ℤ)
                rowSum + diff * diff) 0) := by
          intro m; induction m with
          | zero =>
              intro _
              simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.add_zero, List.take_zero]
              refine ⟨trivial, List.take_of_length_le (Nat.le_of_eq hvs0.1), ?_,
                hvs0.1, hvs0.2.1, by have := hvs0.2.1; dsimp only [baseLen] at this; omega,
                hvs0.2.2.2.1, hvs0.2.2.2.2.1,
                fun d hd => Nat.le_trans (hvs0.2.2.2.2.2.1 d hd) (le_max_left _ _),
                fun z => let hz := hvs0.2.2.2.2.2.2 z; ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.1⟩⟩
              exact Nat.le_trans (hbase_deg_at htk0 (by rw [hvs0.1]; exact hvs0.2.1) (by dsimp only [baseLen]; omega))
                (by decide)
          | succ m' ihm =>
              intro hm
              have hlt_n : m' < n := by omega
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              set rst1 := (List.range m').foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
                let gs1 := rst.1; let len1 := rst.2.1; let rowW := rst.2.2
                let varW := 2 + qBits + j
                let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
                  let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
                  let termW := if y.getD (compBitIdx n qBits t' j k) false then 2 + k else 0
                  (.add accW termW :: gs2, len2 + 1, len2))
                  (gs1, len1, varW)
                let gsD := diffRes.1; let lenD := diffRes.2.1; let diffW := diffRes.2.2
                (.add rowW lenD :: .mul diffW diffW :: gsD, lenD + 2, lenD + 1))
                (st0.1, st0.2.1, 0)
              rcases ihm (by omega) with ⟨hlen1, htk1, hdegR1, hvs1⟩
              let rowFn1 : (Fin n → ℤ) → ℤ := fun z =>
                ((List.finRange n).take m').foldl (fun rowSum j =>
                  let diff : ℤ := z j - (compBitVal n qBits y t' j.val : ℤ)
                  rowSum + diff * diff) 0
              -- Inner `k`-loop invariant for `(t', m')`.
              have hinner : ∀ qk ≤ qBits,
                  let dst := (List.range qk).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
                    let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
                    let termW := if y.getD (compBitIdx n qBits t' m' k) false then 2 + k else 0
                    (.add accW termW :: gs2, len2 + 1, len2))
                    (rst1.1, rst1.2.1, 2 + qBits + m')
                  dst.2.1 = rst1.2.1 + qk ∧
                  dst.1.reverse.take rst1.2.1 = rst1.1.reverse ∧
                  (at25WireDegs [] dst.1.reverse).getD dst.2.2 1 ≤ 1 ∧
                  ValidState (max (2 * t' + 1) 2) dst.1 dst.2.1 dst.2.2 (fun z =>
                    z ⟨m', hlt_n⟩ - Int.ofNat ((List.range qk).foldl (fun acc k =>
                      acc + if y.getD (compBitIdx n qBits t' m' k) false then 2 ^ k else 0) 0)) := by
                intro qk; induction qk with
                | zero =>
                    intro _
                    dsimp only [ValidState]
                    simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
                    have htk_b : rst1.1.reverse.take baseLen = base := by
                      have hsplit := List.take_append_drop st0.2.1 rst1.1.reverse
                      rw [htk1] at hsplit
                      rw [← hsplit, List.take_append_of_le_length (by rw [hvs0.1]; exact hvs0.2.1), htk0]
                    refine ⟨trivial, List.take_of_length_le (Nat.le_of_eq hvs1.1),
                      hbase_deg_at htk_b (by rw [hvs1.1]; exact hvs1.2.1) (by dsimp only [baseLen]; omega),
                      hvs1.1, hvs1.2.1, by have := hvs1.2.1; dsimp only [baseLen] at this; omega,
                      hvs1.2.2.2.1, hvs1.2.2.2.2.1, hvs1.2.2.2.2.2.1,
                      fun z => let hz := hvs1.2.2.2.2.2.2 z
                        ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, by simpa using hz.2.2.2.1 ⟨m', hlt_n⟩⟩⟩
                | succ qk' ihk =>
                    intro hqk
                    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    set dst' := (List.range qk').foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
                      let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
                      let termW := if y.getD (compBitIdx n qBits t' m' k) false then 2 + k else 0
                      (.add accW termW :: gs2, len2 + 1, len2))
                      (rst1.1, rst1.2.1, 2 + qBits + m')
                    rcases ihk (by omega) with ⟨hlenD', htkD', hdegD', hvsD'⟩
                    let termW := if y.getD (compBitIdx n qBits t' m' qk') false then 2 + qk' else 0
                    have htk_b : dst'.1.reverse.take baseLen = base := by
                      have h1 := List.take_append_drop rst1.2.1 dst'.1.reverse
                      rw [htkD'] at h1
                      have h2 := List.take_append_drop st0.2.1 rst1.1.reverse
                      rw [htk1] at h2
                      rw [← h1, List.take_append_of_le_length (by rw [hvs1.1]; exact hvs1.2.1),
                        ← h2, List.take_append_of_le_length (by rw [hvs0.1]; exact hvs0.2.1), htk0]
                    have hterm_lt : termW < dst'.2.1 := by
                      have hbl := hvsD'.2.1; dsimp only [termW, baseLen] at hbl ⊢
                      split_ifs <;> omega
                    have hterm_deg : (at25WireDegs [] dst'.1.reverse).getD termW 1 ≤ 1 :=
                      hbase_deg_at htk_b (by rw [hvsD'.1]; exact hvsD'.2.1)
                        (by dsimp only [termW, baseLen]; split_ifs <;> omega)
                    let termFn : (Fin n → ℤ) → ℤ := fun _ =>
                      if y.getD (compBitIdx n qBits t' m' qk') false then -(2 : ℤ) ^ qk' else 0
                    have hstep_add := hpush_add (maxD := max (2 * t' + 1) 2) (du := 1) (dv := 1)
                      (fu := fun z => z ⟨m', hlt_n⟩ - Int.ofNat ((List.range qk').foldl (fun acc k =>
                        acc + if y.getD (compBitIdx n qBits t' m' k) false then 2 ^ k else 0) 0))
                      (fv := termFn)
                      hvsD'.1 hvsD'.2.1 hvsD'.2.2.1 hterm_lt hvsD'.2.2.2.1 hvsD'.2.2.2.2.1
                      hvsD'.2.2.2.2.2.1 hdegD' hterm_deg (fun z => by
                        have hz := hvsD'.2.2.2.2.2.2 z
                        refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, ?_⟩
                        dsimp only [termW, termFn]
                        split_ifs
                        · exact hz.2.2.1 qk' (by omega)
                        · exact hz.1)
                    have hmax_eq : max (max (2 * t' + 1) 2) (max 1 1) = max (2 * t' + 1) 2 := by omega
                    rw [hmax_eq] at hstep_add
                    have hrev_t : (.add dst'.2.2 termW :: dst'.1).reverse.take rst1.2.1 =
                        rst1.1.reverse := by
                      rw [List.reverse_cons, List.take_append_of_le_length (by rw [hvsD'.1]; omega), htkD']
                    dsimp only [termW] at hrev_t hstep_add
                    refine ⟨by dsimp only; omega, hrev_t, hstep_add.2, ?_⟩
                    have hfun_eq : (fun z : Fin n → ℤ =>
                        (z ⟨m', hlt_n⟩ - Int.ofNat ((List.range qk').foldl (fun acc k =>
                          acc + if y.getD (compBitIdx n qBits t' m' k) false then 2 ^ k else 0) 0)) +
                        termFn z) =
                        (fun z : Fin n → ℤ => z ⟨m', hlt_n⟩ - Int.ofNat ((List.range qk').foldl (fun acc k =>
                          acc + if y.getD (compBitIdx n qBits t' m' k) false then 2 ^ k else 0) 0 +
                          if y.getD (compBitIdx n qBits t' m' qk') false then 2 ^ qk' else 0)) := by
                      funext z; dsimp only [termFn]; split_ifs <;> (simp; try omega)
                    rw [hfun_eq] at hstep_add
                    simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] using
                      hstep_add.1
              rcases hinner qBits (Nat.le_refl qBits) with ⟨hlenD, htkD, hdegD, hvsD⟩
              set dst := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
                let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
                let termW := if y.getD (compBitIdx n qBits t' m' k) false then 2 + k else 0
                (.add accW termW :: gs2, len2 + 1, len2))
                (rst1.1, rst1.2.1, 2 + qBits + m')
              let diffFn : (Fin n → ℤ) → ℤ := fun z => z ⟨m', hlt_n⟩ - (compBitVal n qBits y t' m' : ℤ)
              -- Push `sq := .mul diffW diffW`.
              have hsq := hpush_mul (maxD := max (2 * t' + 1) 2) (du := 1) (dv := 1)
                (fu := diffFn) (fv := diffFn)
                hvsD.1 hvsD.2.1 hvsD.2.2.1 hvsD.2.2.1 hvsD.2.2.2.1 hvsD.2.2.2.2.1
                hvsD.2.2.2.2.2.1 hdegD hdegD (fun z => by
                  have hz := hvsD.2.2.2.2.2.2 z
                  refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, ?_, ?_⟩ <;>
                    (unfold diffFn compBitVal; exact hz.2.2.2.2))
              have hmax2 : max (max (2 * t' + 1) 2) (1 + 1) = max (2 * t' + 1) 2 := by omega
              rw [hmax2] at hsq
              -- Recover `rowW` degree and value in `(.mul diffW diffW :: dst.1).reverse`.
              have hsplit_sq : (.mul dst.2.2 dst.2.2 :: dst.1).reverse =
                  rst1.1.reverse ++ (dst.1.reverse.drop rst1.2.1 ++ [.mul dst.2.2 dst.2.2]) := by
                rw [List.reverse_cons, ← List.append_assoc, ← htkD, List.take_append_drop]
              have hrow_deg : (at25WireDegs [] (.mul dst.2.2 dst.2.2 :: dst.1).reverse).getD rst1.2.2 1 ≤ 2 := by
                rw [hsplit_sq, at25WireDegs_append,
                  hdeg_pres _ _ rst1.2.2 (by simp [at25WireDegs_length, hvs1.1, hvs1.2.2.1])]
                exact hdegR1
              have hrow_val : ∀ z, (evalAlgGates (RingHom.id ℤ) z []
                  (.mul dst.2.2 dst.2.2 :: dst.1).reverse).getD rst1.2.2 0 = rowFn1 z := by
                intro z
                rw [hsplit_sq, evalAlgGates_append,
                  evalAlgGates_prefix_getD z _ _ rst1.2.2
                    (by rw [evalAlgGates_length]; simp [hvs1.1, hvs1.2.2.1])]
                exact (hvs1.2.2.2.2.2.2 z).2.2.2.2
              -- Push `rowSum := .add rowW lenD`.
              have haddR := hpush_add (maxD := max (2 * t' + 1) 2) (du := 2) (dv := 2)
                (fu := rowFn1) (fv := fun z => diffFn z * diffFn z)
                hsq.1.1 hsq.1.2.1 (by have := hvs1.2.2.1; omega) hsq.1.2.2.1
                hsq.1.2.2.2.1 hsq.1.2.2.2.2.1 hsq.1.2.2.2.2.2.1 hrow_deg hsq.2 (fun z => by
                  have hz := hsq.1.2.2.2.2.2.2 z
                  exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hrow_val z, hz.2.2.2.2⟩)
              have hmax3 : max (max (2 * t' + 1) 2) (max 2 2) = max (2 * t' + 1) 2 := by omega
              rw [hmax3] at haddR
              have htk_next : (.add rst1.2.2 dst.2.1 :: .mul dst.2.2 dst.2.2 :: dst.1).reverse.take st0.2.1 =
                  st0.1.reverse := by
                rw [List.reverse_cons, List.take_append_of_le_length (by rw [hsq.1.1]; omega),
                  hsplit_sq, List.take_append_of_le_length (by rw [hvs1.1]; omega), htk1]
              have htake_s : (List.finRange n).take (m' + 1) =
                  (List.finRange n).take m' ++ [⟨m', hlt_n⟩] := by
                rw [List.take_succ_eq_append_getElem (by simp [hlt_n])]; simp
              refine ⟨by dsimp only; rw [hlenD, hlen1, Nat.add_mul, Nat.one_mul]; omega,
                htk_next, haddR.2, ?_⟩
              simpa only [htake_s, List.foldl_append, List.foldl_cons, List.foldl_nil, rowFn1, diffFn] using
                haddR.1
        rcases hmid n (Nat.le_refl n) with ⟨hlenR, htkR, hdegR, hvsR⟩
        set rowRes := (List.range n).foldl (fun (rst : List (AlgGate ℤ n) × Nat × Nat) j =>
          let gs1 := rst.1; let len1 := rst.2.1; let rowW := rst.2.2
          let varW := 2 + qBits + j
          let diffRes := (List.range qBits).foldl (fun (dst : List (AlgGate ℤ n) × Nat × Nat) k =>
            let gs2 := dst.1; let len2 := dst.2.1; let accW := dst.2.2
            let termW := if y.getD (compBitIdx n qBits t' j k) false then 2 + k else 0
            (.add accW termW :: gs2, len2 + 1, len2))
            (gs1, len1, varW)
          let gsD := diffRes.1; let lenD := diffRes.2.1; let diffW := diffRes.2.2
          (.add rowW lenD :: .mul diffW diffW :: gsD, lenD + 2, lenD + 1))
          (st0.1, st0.2.1, 0)
        -- Recover `prodW` degree and value in `rowRes.1.reverse`.
        have hsplitR : rowRes.1.reverse = st0.1.reverse ++ rowRes.1.reverse.drop st0.2.1 := by
          rw [← htkR, List.take_append_drop]
        have hprod_deg : (at25WireDegs [] rowRes.1.reverse).getD st0.2.2 1 ≤ 2 * t' + 1 := by
          rw [hsplitR, at25WireDegs_append,
            hdeg_pres _ _ st0.2.2 (by simp [at25WireDegs_length, hvs0.1, hvs0.2.2.1])]
          exact hdegP0
        have hprod_val : ∀ z, (evalAlgGates (RingHom.id ℤ) z [] rowRes.1.reverse).getD st0.2.2 0 =
            prodFn z := by
          intro z
          rw [hsplitR, evalAlgGates_append,
            evalAlgGates_prefix_getD z _ _ st0.2.2
              (by rw [evalAlgGates_length]; simp [hvs0.1, hvs0.2.2.1])]
          exact (hvs0.2.2.2.2.2.2 z).2.2.2.2
        let rowFnN : (Fin n → ℤ) → ℤ := fun z =>
          (List.finRange n).foldl (fun rowSum j =>
            let diff : ℤ := z j - (compBitVal n qBits y t' j.val : ℤ)
            rowSum + diff * diff) 0
        have hmulP := hpush_mul (maxD := max (2 * t' + 1) 2) (du := 2 * t' + 1) (dv := 2)
          (fu := prodFn) (fv := rowFnN)
          hvsR.1 hvsR.2.1 (by have := hvs0.2.2.1; omega) hvsR.2.2.1
          hvsR.2.2.2.1 hvsR.2.2.2.2.1 hvsR.2.2.2.2.2.1 hprod_deg hdegR (fun z => by
            have hz := hvsR.2.2.2.2.2.2 z
            refine ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hprod_val z, ?_⟩
            simpa [rowFnN, List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] using hz.2.2.2.2)
        have hmaxP : max (max (2 * t' + 1) 2) (2 * t' + 1 + 2) = 2 * (t' + 1) + 1 := by omega
        rw [hmaxP] at hmulP
        have htk_next : (.mul st0.2.2 rowRes.2.2 :: rowRes.1).reverse.take baseLen = base := by
          rw [List.reverse_cons, List.take_append_of_le_length (by rw [hvsR.1]; exact hvsR.2.1),
            hsplitR, List.take_append_of_le_length (by rw [hvs0.1]; exact hvs0.2.1), htk0]
        refine ⟨by dsimp only; rw [hlenR, hlen0, Nat.add_mul, Nat.one_mul]; omega, htk_next,
          by rw [show 2 * (t' + 1) + 1 = 2 * t' + 1 + 2 by omega]; exact hmulP.2, ?_⟩
        simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          prodFn, rowFnN] using hmulP.1
  rcases houter r with ⟨hlen, _, _, hvs⟩
  have hmaxD_le : at25MaxDeg (compressionCircuit n r qBits y) ≤ 2 * r + 1 := by
    unfold at25MaxDeg
    have haux : ∀ (L : List Nat) (acc : Nat), acc ≤ 2 * r + 1 → (∀ d ∈ L, d ≤ 2 * r + 1) →
        L.foldl max acc ≤ 2 * r + 1 := by
      intro L; induction L with
      | nil => intro acc ha _; exact ha
      | cons d ds ih =>
          intro acc ha hmem
          exact ih (max acc d) (max_le ha (hmem d List.mem_cons_self))
            fun x hx => hmem x (List.mem_cons_of_mem _ hx)
    exact haux _ 0 (Nat.zero_le _) hvs.2.2.2.2.2.1
  refine ⟨by
      unfold AlgCircuit.size compressionCircuit compBuildLoop compressionSize
      have hlen1 : (compBuildLoop n r qBits y).1.length = baseLen + r * (n * (qBits + 2) + 1) :=
        hvs.1.trans hlen
      dsimp only [compBuildLoop, baseLen] at hlen1 ⊢
      omega,
    by
      unfold AlgCircuit.WellFormed compressionCircuit compBuildLoop; dsimp only
      rw [hvs.2.2.2.1, hvs.1, Bool.true_and, decide_eq_true_eq]
      exact hvs.2.2.1,
    fun c hc => hvs.2.2.2.2.1 (.const c) hc c rfl,
    hmaxD_le,
    fun z => (hvs.2.2.2.2.2.2 z).2.2.2.2⟩


/-! ## Section 7: Clocked Binary Word Transducers (`appendW`, `fixLenW`, `trimZerosW`, Slicers) -/

/-- Clocked word concatenation `appendW (pairWord u v) = u ++ v`. -/
def appendW (inp : BWord) : BWord :=
  let u := fstWord inp; let v := sndWord inp
  let uRev := u.reverse
  uRev.foldl (fun acc b => b :: acc) v

/-- `appendW (pairWord u v) = u ++ v`. -/
@[simp] theorem appendW_pairWord (u v : BWord) : appendW (pairWord u v) = u ++ v := by
  have hfold : ∀ (xs acc : BWord), xs.foldl (fun a b => b :: a) acc = xs.reverse ++ acc := by
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp [ih, List.append_assoc]
  unfold appendW; simp only [fstWord_pairWord, sndWord_pairWord, hfold, List.reverse_reverse]

/-- `appendW` is clocked `CorePolyTimeFn`. -/
theorem core_appendW : CorePolyTimeFn appendW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc; have hout := core_snd_of hacc
    have hcons := core_iteBool (core_headBool_of hrem)
      (core_consBit_of hout true) (core_consBit_of hout false)
    exact (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hcons)).of_eq
      fun p => by
        dsimp only [step]
        cases (fstWord (fstWord (sndWord p))).isEmpty with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  have hloop := core_loopBits_bounded (core_revW_of core_fst)
    (core_pair (core_revW_of core_fst) core_snd) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧
      rem.length + out.length = (fstWord u).length + (sndWord u).length) 8 1
    (fun u => ⟨(fstWord u).reverse, sndWord u, rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have h1 := fstWord_length_le u; have h2 := sndWord_length_le u
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b bs => exact ⟨bs, b :: out, by simp [step], by simp at hl ⊢; omega⟩)
  refine (core_snd_of hloop).of_eq fun u => ?_
  have hsim : ∀ (xs out : BWord),
      xs.foldl (fun acc b => step b acc u) (pairWord xs out) =
        pairWord [] (xs.foldl (fun a b => b :: a) out) := by
    intro xs; induction xs with
    | nil => intro out; simp
    | cons b bs ih =>
        intro out
        simp only [List.foldl_cons]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
        exact ih (b :: out)
  dsimp only [appendW]; rw [hsim, sndWord_pairWord]

/-- Exact clocked `appendW` wrapper for two `CorePolyTimeFn` functions. -/
theorem core_appendW_of {f g : BWord → BWord} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => f x ++ g x) :=
  (core_comp core_appendW (core_pair hf hg)).of_eq fun x => appendW_pairWord (f x) (g x)

/-- Clocked prefix-take `takePrefixW (pairWord kU w) = w.take kU.length`. -/
def takePrefixW (inp : BWord) : BWord :=
  let kU := unaryNat (fstWord inp).length; let w := sndWord inp
  let res := kU.foldl (fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (rem.headD false :: out))
    (pairWord w [])
  (sndWord res).reverse

/-- Exact semantics of `takePrefixW`: returns `w.take k`. -/
theorem takePrefixW_spec (k : Nat) (w : BWord) :
    takePrefixW (pairWord (unaryNat k) w) = w.take k := by
  let step : BWord → Bool → BWord := fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)
  have hfold : ∀ m, (unaryNat m).foldl step (pairWord w []) =
      pairWord (w.drop m) (w.take m).reverse := by
    intro m; induction m with
    | zero => simp [unaryNat]
    | succ m' ih =>
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord]
        cases hd : w.drop m' with
        | nil =>
            have hge : w.length ≤ m' := List.drop_eq_nil_iff.mp hd
            simp [List.drop_eq_nil_of_le (by omega : w.length ≤ m' + 1),
              List.take_of_length_le hge, List.take_of_length_le (by omega : w.length ≤ m' + 1)]
        | cons b bs =>
            have hlt : m' < w.length := by
              by_contra hge; have := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge); rw [this] at hd; cases hd
            have hdrop_s : w.drop (m' + 1) = bs := by
              have hdt : ∀ (M : BWord) (j : Nat), M.drop (j + 1) = (M.drop j).tail := by
                intro M j; induction j generalizing M with
                | zero => cases M <;> rfl
                | succ j' ihj => cases M with | nil => rfl | cons _ xs => exact ihj xs
              rw [hdt w m', hd]; rfl
            have hget : w[m']'hlt = b := by
              let D := w.drop m'
              have h0 : D[0]? = some b := by simp [D, hd]
              dsimp only [D] at h0
              rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
              exact Option.some.inj h0
            have htake_s : w.take (m' + 1) = w.take m' ++ [b] := by
              rw [List.take_succ_eq_append_getElem hlt, hget]
            simp [hdrop_s, htake_s]
  unfold takePrefixW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
  have h := hfold k; dsimp only [step] at h
  rw [h, sndWord_pairWord, List.reverse_reverse]

/-- `takePrefixW` is clocked `CorePolyTimeFn`. -/
theorem core_takePrefixW : CorePolyTimeFn takePrefixW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hcons : CorePolyTimeFn (fun p => (fstWord (fstWord (sndWord p))).headD false ::
      sndWord (fstWord (sndWord p))) :=
    (core_iteBool (core_headBool_of hrem)
      (core_consBit_of hout true) (core_consBit_of hout false)).of_eq fun p => by
      cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hcons)).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded (core_unaryLen_of core_fst)
    (core_pair core_snd (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (sndWord u).length)
    8 1
    (fun u => ⟨sndWord u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hlen⟩ => by
      subst hacc
      have hsL := sndWord_length_le u
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hlen⟩
      | cons b bs => exact ⟨bs, b :: out, by simp [step], by simp at hlen ⊢; omega⟩)
  exact (core_revW_of (core_snd_of hloop)).of_eq fun _ => rfl

/-- Clocked prefix-drop `dropPrefixW (pairWord kU w) = w.drop kU.length`. -/
def dropPrefixW (inp : BWord) : BWord :=
  let kU := unaryNat (fstWord inp).length; let w := sndWord inp
  kU.foldl (fun acc _ => acc.tail) w

/-- Exact semantics of `dropPrefixW`: returns `w.drop k`. -/
theorem dropPrefixW_spec (k : Nat) (w : BWord) :
    dropPrefixW (pairWord (unaryNat k) w) = w.drop k := by
  have hfold : ∀ m, (unaryNat m).foldl (fun acc _ => acc.tail) w = w.drop m := by
    intro m; induction m with
    | zero => simp [unaryNat]
    | succ m' ih =>
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        have hdt : ∀ (M : BWord) (j : Nat), M.drop (j + 1) = (M.drop j).tail := by
          intro M j; induction j generalizing M with
          | zero => cases M <;> rfl
          | succ j' ihj => cases M with | nil => rfl | cons _ xs => exact ihj xs
        exact (hdt w m').symm
  unfold dropPrefixW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length, hfold]

/-- `dropPrefixW` is clocked `CorePolyTimeFn`. -/
theorem core_dropPrefixW : CorePolyTimeFn dropPrefixW :=
  (core_loopBits_bounded (core_unaryLen_of core_fst) core_snd
    (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ u.length) 2 1
    (fun u => sndWord_length_le u)
    (fun u _ acc hacc => ⟨by simp only [Nat.pow_one]; omega,
      by cases acc with | nil => simp | cons _ _ => simp at hacc ⊢; omega⟩)).of_eq
    fun _ => rfl

/-- Clocked fixed-length normalizer `fixLenW (pairWord kU w)`: truncates or right-pads `w` with
`false` to exact length `kU.length`. -/
def fixLenW (inp : BWord) : BWord :=
  let kU := unaryNat (fstWord inp).length; let w := sndWord inp
  let res := kU.foldl (fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    pairWord rem.tail (rem.headD false :: out))
    (pairWord w [])
  (sndWord res).reverse

/-- Exact semantics of `fixLenW`: always has exact length `k`, and equals `w` whenever
`w.length = k`. -/
theorem fixLenW_spec (k : Nat) (w : BWord) :
    (fixLenW (pairWord (unaryNat k) w)).length = k ∧
    (w.length = k → fixLenW (pairWord (unaryNat k) w) = w) ∧
    (∀ j < k, (fixLenW (pairWord (unaryNat k) w)).getD j false = w.getD j false) := by
  let step : BWord → Bool → BWord := fun acc _ =>
    pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc)
  have hfold : ∀ m, (unaryNat m).foldl step (pairWord w []) =
      pairWord (w.drop m) ((List.range m).map (fun j => w.getD j false)).reverse := by
    intro m; induction m with
    | zero => simp [unaryNat]
    | succ m' ih =>
        have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
          simp [unaryNat, List.replicate_succ']
        conv_lhs => rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord]
        have hdt : ∀ (M : BWord) (j : Nat), M.drop (j + 1) = (M.drop j).tail := by
          intro M j; induction j generalizing M with
          | zero => cases M <;> rfl
          | succ j' ihj => cases M with | nil => rfl | cons _ xs => exact ihj xs
        have hhd : (w.drop m').headD false = w.getD m' false := by
          simp only [List.headD_eq_head?, List.head?_drop, List.getD_eq_getElem?_getD]
        rw [← hdt w m', hhd, List.range_succ, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
  have hval : fixLenW (pairWord (unaryNat k) w) = (List.range k).map (fun j => w.getD j false) := by
    unfold fixLenW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
    have h := hfold k; dsimp only [step] at h
    rw [h, sndWord_pairWord, List.reverse_reverse]
  rw [hval]
  refine ⟨by simp, fun hw => ?_, fun j hj => by simp [List.getD_eq_getElem?_getD, hj]⟩
  apply List.ext_getElem (by simp [hw])
  intro i hi1 hi2
  have hilt : i < k := by simpa using hi1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < w.length)]

/-- `fixLenW` is clocked `CorePolyTimeFn`. -/
theorem core_fixLenW : CorePolyTimeFn fixLenW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc)
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hcons : CorePolyTimeFn (fun p => (fstWord (fstWord (sndWord p))).headD false ::
      sndWord (fstWord (sndWord p))) :=
    (core_iteBool (core_headBool_of hrem)
      (core_consBit_of hout true) (core_consBit_of hout false)).of_eq fun p => by
      cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_pair (core_tailW_of hrem) hcons).of_eq fun _ => rfl
  -- Track remaining iteration counter in the invariant by bounding `out.length` via `rem` + steps.
  -- Notice `core_loopBits_bounded` loops `(fstWord u).length` times; embed countdown `remU`!
  have hlen_fix : ∀ (k : Nat) (w : BWord),
      fixLenW (pairWord (unaryNat k) w) =
        let res := (unaryNat k).foldl (fun acc _ =>
          let remU := fstWord acc; let st := sndWord acc
          if remU.isEmpty then acc
          else pairWord remU.tail (pairWord (fstWord st).tail
            ((fstWord st).headD false :: sndWord st)))
          (pairWord (unaryNat k) (pairWord w []))
        (sndWord (sndWord res)).reverse := by
    intro k w
    let step1 : BWord → Bool → BWord := fun acc _ =>
      pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc)
    let step2 : BWord → Bool → BWord := fun acc _ =>
      let remU := fstWord acc; let st := sndWord acc
      if remU.isEmpty then acc
      else pairWord remU.tail (pairWord (fstWord st).tail
        ((fstWord st).headD false :: sndWord st))
    have hsim : ∀ (m r : Nat), m + r = k →
        (unaryNat m).foldl step2 (pairWord (unaryNat k) (pairWord w [])) =
          pairWord (unaryNat r) ((unaryNat m).foldl step1 (pairWord w [])) := by
      intro m; induction m with
      | zero => intro r hr; simp [show r = k by omega, unaryNat]
      | succ m' ih =>
          intro r hr
          have hrep : unaryNat (m' + 1) = unaryNat m' ++ [true] := by
            simp [unaryNat, List.replicate_succ']
          rw [hrep, List.foldl_append, List.foldl_cons, List.foldl_nil,
            List.foldl_append, List.foldl_cons, List.foldl_nil, ih (r + 1) (by omega)]
          dsimp only [step2, step1]
          have hne : (unaryNat (r + 1)).isEmpty = false := by simp [unaryNat, List.replicate_succ]
          have htail : (unaryNat (r + 1)).tail = unaryNat r := by simp [unaryNat, List.replicate_succ]
          simp [hne, htail]
    unfold fixLenW; simp only [fstWord_pairWord, sndWord_pairWord, unaryNat_length]
    have h := hsim k 0 (Nat.add_zero _); dsimp only [step1, step2] at h
    rw [h, sndWord_pairWord]
  let step2 : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let remU := fstWord acc; let st := sndWord acc
    if remU.isEmpty then acc
    else pairWord remU.tail (pairWord (fstWord st).tail ((fstWord st).headD false :: sndWord st))
  have hremU := core_fst_of hacc; have hst := core_snd_of hacc
  have hrem2 := core_fst_of hst; have hout2 := core_snd_of hst
  have hcons2 : CorePolyTimeFn (fun p => (fstWord (sndWord (fstWord (sndWord p)))).headD false ::
      sndWord (sndWord (fstWord (sndWord p)))) :=
    (core_iteBool (core_headBool_of hrem2)
      (core_consBit_of hout2 true) (core_consBit_of hout2 false)).of_eq fun p => by
      cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> rfl
  have hstep2 : CorePolyTimeFn
      (fun p => step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hremU) hacc
      (core_pair (core_tailW_of hremU) (core_pair (core_tailW_of hrem2) hcons2))).of_eq fun _ => rfl
  have hkU := core_unaryLen_of core_fst
  have hloop2 := core_loopBits_bounded hkU
    (core_pair hkU (core_pair core_snd (core_const []))) hstep2
    (fun u acc => ∃ remU rem out, acc = pairWord remU (pairWord rem out) ∧
      remU.length + out.length = (fstWord u).length ∧ rem.length ≤ u.length) 16 1
    (fun u => ⟨unaryNat (fstWord u).length, sndWord u, [], rfl, by simp, sndWord_length_le u⟩)
    (fun u _ acc ⟨remU, rem, out, hacc, hl, hrL⟩ => by
      subst hacc
      have hfL := fstWord_length_le u
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases remU with
      | nil => exact ⟨[], rem, out, by simp [step2], hl, hrL⟩
      | cons _ rs =>
          exact ⟨rs, rem.tail, rem.headD false :: out, by simp [step2],
            by simp at hl ⊢; omega,
            by cases rem with | nil => simp | cons _ _ => simp at hrL ⊢; omega⟩)
  refine (core_revW_of (core_snd_of (core_snd_of hloop2))).of_eq fun u => ?_
  have h := hlen_fix (fstWord u).length (sndWord u)
  have hfix_u : fixLenW u = fixLenW (pairWord (unaryNat (fstWord u).length) (sndWord u)) := by
    unfold fixLenW; simp
  rw [hfix_u, h]

/-- Fixed-length normalization wrapper for any `g : BWord → BWord`: maps `{0,1}^m` to
`{0,1}^{m+1}` unconditionally. -/
def gFixed (g : BWord → BWord) (m : Nat) (x : BWord) : BWord :=
  fixLenW (pairWord (unaryNat (m + 1)) (g (fixLenW (pairWord (unaryNat m) x))))

/-- `gFixed g m x` always has exact length `m + 1`. -/
@[simp] theorem gFixed_length (g : BWord → BWord) (m : Nat) (x : BWord) :
    (gFixed g m x).length = m + 1 :=
  (fixLenW_spec (m + 1) _).1

/-- When `g` already maps `{0,1}^m` into `{0,1}^{m+1}`, `gFixed g m x = g x` for `x.length = m`. -/
theorem gFixed_eq_of_len {g : BWord → BWord} {m : Nat}
    (hg : ∀ x, x.length = m → (g x).length = m + 1) {x : BWord} (hx : x.length = m) :
    gFixed g m x = g x := by
  unfold gFixed
  rw [(fixLenW_spec m x).2.1 hx, (fixLenW_spec (m + 1) (g x)).2.1 (hg x hx)]

/-- Clocked trailing-zero trimmer `trimZerosW`: strips trailing `false` bits so fixed-width binary
words map cleanly to canonical `encodeNatB` words. -/
def trimZerosW (w : BWord) : BWord :=
  (w.reverse.foldl (fun acc b =>
    let seen := (fstWord acc).headD false
    let out := sndWord acc
    if seen || b then pairWord [true] (b :: out) else acc) (pairWord [] []) |> sndWord)

/-- `trimZerosW` is clocked `CorePolyTimeFn`. -/
theorem core_trimZerosW : CorePolyTimeFn trimZerosW := by
  let step : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc; let st := sndWord acc
    if rem.isEmpty then acc
    else
      let b := rem.headD false
      let seen := (fstWord st).headD false
      let out := sndWord st
      pairWord rem.tail (if seen || b then pairWord [true] (b :: out) else st)
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc; have hst := core_snd_of hacc
    have hb := core_headBool_of hrem; have hseen := core_headBool_of (core_fst_of hst)
    have hout := core_snd_of hst
    have hcons := core_iteBool hb (core_consBit_of hout true) (core_consBit_of hout false)
    have hnext := core_iteBool hseen (core_pair (core_const [true]) hcons)
      (core_iteBool hb (core_pair (core_const [true]) hcons) hst)
    exact (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hnext)).of_eq
      fun p => by
        dsimp only [step]
        cases (fstWord (fstWord (sndWord p))).isEmpty with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;>
            cases (fstWord (fstWord (sndWord p))).headD false <;> rfl
  have hloop := core_loopBits_bounded (core_revW_of core_id)
    (core_pair (core_revW_of core_id) (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem s out, acc = pairWord rem (pairWord s out) ∧
      s.length ≤ 1 ∧ rem.length + out.length ≤ u.length) 16 1
    (fun u => ⟨u.reverse, [], [], rfl, by decide, by simp⟩)
    (fun u _ acc ⟨rem, s, out, hacc, hsL, hl⟩ => by
      subst hacc
      refine ⟨by simp only [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], s, out, by simp [step], hsL, hl⟩
      | cons b bs =>
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          split_ifs
          · exact ⟨bs, [true], b :: out, rfl, by decide, by simp at hl ⊢; omega⟩
          · exact ⟨bs, s, out, rfl, hsL, by simp at hl ⊢; omega⟩)
  refine (core_snd_of (core_snd_of hloop)).of_eq fun u => ?_
  have hsim : ∀ (xs st : BWord),
      xs.foldl (fun acc b => step b acc u) (pairWord xs st) =
        pairWord [] (xs.foldl (fun a b =>
          let seen := (fstWord a).headD false; let out := sndWord a
          if seen || b then pairWord [true] (b :: out) else a) st) := by
    intro xs; induction xs with
    | nil => intro st; simp
    | cons b bs ih =>
        intro st
        simp only [List.foldl_cons]
        dsimp only [step]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
        exact ih _
  unfold trimZerosW; rw [hsim, sndWord_pairWord]

/-- Clocked fixed-width binary-to-unary converter `bitsToUnaryW k w = unaryNat (encodeWordBits (w.take k))`. -/
def bitsToUnaryW : Nat → BWord → BWord
  | 0, _ => []
  | k + 1, w =>
      let u := bitsToUnaryW k w.tail
      appendW (pairWord u (if w.headD false then true :: u else u))

/-- `bitsToUnaryW k` is clocked `CorePolyTimeFn` for every fixed bit-width `k`. -/
theorem core_bitsToUnaryW (k : Nat) : CorePolyTimeFn (bitsToUnaryW k) := by
  induction k with
  | zero => exact core_const []
  | succ k' ih =>
      have hu := core_comp ih (core_tailW_of core_id)
      have hsec := core_iteBool (core_headBool_of core_id) (core_consBit_of hu true) hu
      exact (core_comp core_appendW (core_pair hu hsec)).of_eq fun _ => rfl

/-- Fixed-dimension binary point slicer (`cnt` coordinates of `qB` bits each) to `encodePairList`. -/
def slicePointW (qB : Nat) : Nat → BWord → BWord
  | 0, _ => []
  | cnt + 1, w =>
      pairWord (trimZerosW (takePrefixW (pairWord (unaryNat qB) w)))
        (slicePointW qB cnt (dropPrefixW (pairWord (unaryNat qB) w)))

/-- `slicePointW qB cnt` is clocked `CorePolyTimeFn`. -/
theorem core_slicePointW (qB cnt : Nat) : CorePolyTimeFn (slicePointW qB cnt) := by
  induction cnt with
  | zero => exact core_const []
  | succ c' ih =>
      have hhd := core_comp core_trimZerosW (core_comp core_takePrefixW (core_pair (core_const (unaryNat qB)) core_id))
      have htl := core_comp ih (core_comp core_dropPrefixW (core_pair (core_const (unaryNat qB)) core_id))
      exact core_pair hhd htl

/-- Fixed-dimension binary SZ-codes slicer (`cnt` tuples of `bN + bD + n1 * qB` bits) to `encodePairList`. -/
def sliceCodesW (bN bD qB n1 : Nat) : Nat → BWord → BWord
  | 0, _ => []
  | cnt + 1, w =>
      let kU := bitsToUnaryW bN w
      let w1 := dropPrefixW (pairWord (unaryNat bN) w)
      let iU := bitsToUnaryW bD w1
      let w2 := dropPrefixW (pairWord (unaryNat bD) w1)
      let ptW := slicePointW qB n1 w2
      let w3 := dropPrefixW (pairWord (unaryNat (n1 * qB)) w2)
      pairWord (pairWord kU (pairWord iU ptW)) (sliceCodesW bN bD qB n1 cnt w3)

/-- `sliceCodesW` is clocked `CorePolyTimeFn`. -/
theorem core_sliceCodesW (bN bD qB n1 cnt : Nat) : CorePolyTimeFn (sliceCodesW bN bD qB n1 cnt) := by
  induction cnt with
  | zero => exact core_const []
  | succ c' ih =>
      have hkU := core_bitsToUnaryW bN
      have hw1 := core_comp core_dropPrefixW (core_pair (core_const (unaryNat bN)) core_id)
      have hiU := core_comp (core_bitsToUnaryW bD) hw1
      have hw2 := core_comp core_dropPrefixW (core_pair (core_const (unaryNat bD)) hw1)
      have hpt := core_comp (core_slicePointW qB n1) hw2
      have hw3 := core_comp core_dropPrefixW (core_pair (core_const (unaryNat (n1 * qB))) hw2)
      exact core_pair (core_pair hkU (core_pair hiU hpt)) (core_comp ih hw3)

/-- Pack a point word (`encodePointW p`) into exact `n * qB` binary bits. -/
def packPointBitsW (qB : Nat) : Nat → BWord → BWord
  | 0, _ => []
  | j + 1, pw =>
      appendW (pairWord (packPointBitsW qB j pw)
        (fixLenW (pairWord (unaryNat qB) (pairListNthW pw (unaryNat j)))))

/-- `packPointBitsW qB n` is clocked `CorePolyTimeFn` and outputs exact length `n * qB`. -/
theorem core_packPointBitsW (qB n : Nat) :
    CorePolyTimeFn (packPointBitsW qB n) ∧ ∀ pw, (packPointBitsW qB n pw).length = n * qB := by
  induction n with
  | zero => exact ⟨core_const [], fun _ => by simp [packPointBitsW]⟩
  | succ n' ih =>
      have hnth := core_pairListNthW_of core_id (core_const (unaryNat n'))
      have hfix := core_comp core_fixLenW (core_pair (core_const (unaryNat qB)) hnth)
      refine ⟨(core_comp core_appendW (core_pair ih.1 hfix)).of_eq fun _ => rfl, fun pw => ?_⟩
      simp only [packPointBitsW, appendW_pairWord, List.length_append, ih.2 pw, fixLenW_spec,
        Nat.add_mul, Nat.one_mul]

/-- Pack a hitting-set word (`encodeHittingSetW H`) into exact `r * n * qB` binary bits. -/
def packHSBitsW (n qB : Nat) : Nat → BWord → BWord
  | 0, _ => []
  | i + 1, hw =>
      appendW (pairWord (packHSBitsW n qB i hw)
        (packPointBitsW qB n (pairListNthW hw (unaryNat i))))

/-- `packHSBitsW n qB r` is clocked `CorePolyTimeFn` and outputs exact length `r * n * qB`. -/
theorem core_packHSBitsW (n qB r : Nat) :
    CorePolyTimeFn (packHSBitsW n qB r) ∧ ∀ hw, (packHSBitsW n qB r hw).length = r * n * qB := by
  induction r with
  | zero => exact ⟨core_const [], fun _ => by simp [packHSBitsW]⟩
  | succ r' ih =>
      have hnth := core_pairListNthW_of core_id (core_const (unaryNat r'))
      have hpt := core_comp (core_packPointBitsW qB n).1 hnth
      refine ⟨(core_comp core_appendW (core_pair ih.1 hpt)).of_eq fun _ => rfl, fun hw => ?_⟩
      simp only [packHSBitsW, appendW_pairWord, List.length_append, ih.2 hw,
        (core_packPointBitsW qB n).2, Nat.add_mul, Nat.one_mul]


/-- **Module 3 Master Synthesis (`at25_m3_apc1_hitting_sets_and_pit_synthesis`):**
Unifies Lemma 4.2 (constructive small witnesses), Theorem 4.4 (`APC₁ ⊢ HS(C)` with clocked
`hitSetGenWord` and syntactic `APC1Proof` bridge), Theorem 4.6 (`PIT` and `Bounded PIT`
simultaneously in `P/poly`), and Corollary 4.7 (`PIT ≡ Bounded PIT ≡ IsZeroPoly`). -/
theorem at25_m3_apc1_hitting_sets_and_pit_synthesis :
    (type_of% @at25_lemma42_small_witnesses_exists) ∧
    (type_of% @at25_product_dwphp_boundary_refutation) ∧
    (type_of% @at25_theorem44_apc1_hitting_sets) ∧
    (type_of% @at25_theorem46_pit_in_ppoly) ∧
    (type_of% @at25_corollary47_pit_equiv_bounded_pit) :=
  ⟨@at25_lemma42_small_witnesses_exists,
   at25_product_dwphp_boundary_refutation,
   at25_theorem44_apc1_hitting_sets,
   at25_theorem46_pit_in_ppoly,
   @at25_corollary47_pit_equiv_bounded_pit⟩

end PNP.AT25APC1HittingSetsAndPITCore
