/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookKrajicekKPTAdviceCollapse

/-!
# Cook–Krajíček (2007) Polynomial Hierarchy Collapses from Bounded Arithmetic Provability of `NP ⊆ P/poly`

This module formalizes the three flagship Polynomial Hierarchy collapse theorems and their
contrapositive unprovability corollaries from Stephen Cook & Jan Krajíček, *"Consequences of
the Provability of `NP ⊆ P/poly`"*, *The Journal of Symbolic Logic* **72**(4):1353–1371 (2007),
`doi:10.2178/jsl/1203350791`:

1. **Section 1 — Uniform-Length `Σ^p_2` Normal Form & `CorePolyTimeFn` Unary Logarithm:**
   - Proves `sigmaP2_uniform_coSat_form`: every `L ∈ InBM_SigmaP 2` reduces via an `InBM_FP`
     padded Cook–Levin transducer `Φ` to `∃ u (|u| ≤ (|x|+2)^d₀), coSatWord (Φ (pairWord x u))`
     where `|(Φ (pairWord x u))| = C * (2 * |x| + 2 * (|x| + 2)^d₀ + 3)^d` depends *only* on
     `|x|`, never on the existential witness `u`.
   - Constructs unary halving (`halveUnary`) and exact unary base-2 logarithm (`unaryLog2`,
     `core_unaryLog2`) in `CorePolyTimeFn` for MSB-to-LSB binary search over polynomial round
     budgets.
   - Proves the general `PH` collapse propagation helper `ph_collapse_to_class_of_sigmaP2_subset`
     connecting any complement-closed subclass `𝒞 ⊆ Σ^p_2` satisfying `Σ^p_2 ⊆ 𝒞` to full
     `InBM_PH` collapse (`∀ L, InBM_PH L ↔ InBM_SigmaP 2 L ∧ InBM_PiP 2 L ∧ 𝒞 L`) via
     `SecondOrderPHHierarchy.PHCollapse.ph_collapse_of_piP_subset`.
2. **Section 2 — `PV` (`k`-Round `KPT`) Collapse to the Boolean Hierarchy `BH`:**
   - Proves `pv_kpt_collapses_sigmaP2_to_BHLevel` and **`pv_kpt_collapses_PH_to_BH`**: any
     `k`-round `KPTCircuitProtocol (fun _ => k)` places every `Σ^p_2` language inside
     `InBM_BHLevel (2 * (k - 1) + 1)` by interleaving the `k` reachability guards `G_t` and
     acceptance predicates `Acc_t` inside `nestedBHChain`, thereby collapsing `coNP ⊆ NP / O(1)`
     and **`PH = Σ^p_2 = Π^p_2 = BH`**!
   - Also proves the `O(1)`-bit advice-enumeration variant (`constAdvice_monotone_eliminates_to_BH`)
     showing how any `c`-bit advice class with a monotone `NP` maximality certificate eliminates
     its `2^c` candidate advice strings into `InBM_BHLevel (2 * 2^c - 1)`.
3. **Section 3 — `S¹_2` (`O(log n)`-Round / `poly`-Round `KPT` & `FP^{NP[log n]}`) Collapse to
   `P^{NP[log n]}`:**
   - Formalizes fixed-width MSB binary search (`msbBitsFixed`) over `ReachableRound P m` using
     `unaryLog2 (P.roundCount m)` adaptive queries to an `NP` reachability oracle plus `1` final
     acceptance query (`polyRound_kpt_collapses_PH_to_PNPLog`,
     **`s12_logRound_kpt_collapses_PH_to_PNPLog`**).
   - Proves the unified `OracleCircuitFinder` collapse engine (`oracleCircuitFinder_collapses_sigmaP2`),
     yielding **`s12_oracleFinder_collapses_PH_to_PNPLog`** (`FP^{NP[log n]}` circuit-finding ⇒
     `coNP ⊆ P / O(log n) ⊆ NP / O(log n)` ∧ `PH = Σ^p_2 = Π^p_2 = P^{NP[log n]}`).
4. **Section 4 — `S²_2` (`FP^{NP}` Circuit-Finding) Collapse to `P^{NP}` & Contrapositive
   Unprovability Theorems:**
   - Instantiates the oracle-finder collapse engine to polynomial-query `FP^{NP}` circuit finders
     (**`s22_oracleFinder_collapses_PH_to_PNP`**): `PH = Σ^p_2 = Π^p_2 = P^{NP}` (sharpening
     classical Karp–Lipton `Σ^p_2 = Π^p_2` down to `Δ^p_2 = P^{NP}`!).
   - Packages all contrapositive unprovability theorems (`ph_ne_BH_implies_no_pv_kpt_circuit_protocol`,
     `ph_ne_PNPLog_implies_no_s12_circuit_protocol`, `ph_ne_PNP_implies_no_s22_circuit_finder`),
     plus syntactic `PV1KPTProof` / `S12KPTProof` / `S22Proof` conditional unprovability hooks.

## Scope Notes

All PH-collapse implications and their contrapositives in Sections 1–4 are unconditional theorems
over the explicit clocked `BinaryMachine` classes (`InBM_PH`, `InBM_SigmaP`, `InBM_PiP`,
`InBM_BH`, `InBM_PNPLog`, `InBM_PNP`) and `KPTCircuitProtocol` / `OracleCircuitFinder` witnessing
interfaces. No separation (`PH ≠ BH`, `PH ≠ P^{NP[log n]}`, `PH ≠ P^{NP}`) or collapse is claimed
unconditionally.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CookKrajicekPHCollapses

open PNP.SATCertificate hiding Word
open PNP.FiniteSearch
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.YapThirdLevelCollapseCore
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPHHierarchy
open PNP.SecondOrderPHHierarchy.PHCollapse
open PNP.ProofSystemsWithAdvice
open PNP.CookKrajicekKPTAdvice
open scoped Classical

/-- Binary word type (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Uniform-Length `Σ^p_2` Normal Form, Unary Logarithm, & Collapse Propagation -/

/-- Exact padded length of `pairWord x (padU x u)` for witness degree `d₀`:
`2 * n + 2 * (n + 2)^d₀ + 2`, depending solely on `n = |x|`. -/
def sigmaP2PadBaseLen (d₀ n : Nat) : Nat :=
  2 * n + 2 * (n + 2) ^ d₀ + 2

/-- Unary computability of `sigmaP2PadBaseLen d₀ |u|` in `CorePolyTimeFn`. -/
theorem core_sigmaP2PadBaseLen (d₀ : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (sigmaP2PadBaseLen d₀ (f u).length) true) := by
  have hxU := core_toUnary hf
  have hB := core_polyPlusTwoUnary hf d₀
  exact (core_append (core_append hxU hxU)
    (core_append (core_append hB hB) (core_const [true, true]))).of_eq fun u => by
    have h2 : [true, true] = List.replicate 2 true := rfl
    rw [h2]
    simp only [sigmaP2PadBaseLen, List.replicate_append_replicate]
    congr 1; omega

/-- Polynomial upper bound on `C * (sigmaP2PadBaseLen d₀ n + 1) ^ d` in `(n + 1)`. -/
theorem sigmaP2_targetLen_poly_bound (d₀ C d : Nat) :
    ∃ (cM dM : Nat), ∀ n : Nat,
      C * (sigmaP2PadBaseLen d₀ n + 1) ^ d ≤ cM * (n + 1) ^ dM := by
  let k0 := max d₀ 1
  let c0 := 2 + 2 * 2 ^ d₀ + 3
  refine ⟨C * c0 ^ d, k0 * d, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ k0 := Nat.one_le_pow k0 (n + 1) (Nat.succ_pos _)
  have hn : n + 1 ≤ (n + 1) ^ k0 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₀ 1)
  have hd0 : (n + 2) ^ d₀ ≤ 2 ^ d₀ * (n + 1) ^ k0 := by
    calc (n + 2) ^ d₀ ≤ (2 * (n + 1)) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
      _ = 2 ^ d₀ * (n + 1) ^ d₀ := Nat.mul_pow 2 (n + 1) d₀
      _ ≤ 2 ^ d₀ * (n + 1) ^ k0 :=
          Nat.mul_le_mul_left (2 ^ d₀) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d₀ 1))
  have hsum : sigmaP2PadBaseLen d₀ n + 1 ≤ c0 * (n + 1) ^ k0 := by
    dsimp only [sigmaP2PadBaseLen, c0]
    nlinarith
  calc C * (sigmaP2PadBaseLen d₀ n + 1) ^ d
      ≤ C * (c0 * (n + 1) ^ k0) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsum d)
    _ = C * c0 ^ d * (n + 1) ^ (k0 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- **Uniform-Length `Σ^p_2` Cook–Levin Normal Form:** Every `L ∈ InBM_SigmaP 2` admits an
`InBM_FP` formula compiler `Φ` and constants `d₀, C, d` such that for every `x` and every
witness `u` of length `≤ (|x| + 2)^d₀`, `Φ (pairWord x u)` has exact length
`C * (sigmaP2PadBaseLen d₀ |x| + 1) ^ d` (independent of `u`!), and
`L x = true ↔ ∃ u, |u| ≤ (|x| + 2)^d₀ ∧ coSatWord (Φ (pairWord x u)) = true`. -/
theorem sigmaP2_uniform_coSat_form {L : Word → Bool} (hL : InBM_SigmaP 2 L) :
    ∃ (d₀ C d : Nat) (Φ : Word → Word),
      InBM_FP Φ ∧
      (∀ (x u : Word), u.length ≤ (x.length + 2) ^ d₀ →
        (Φ (pairWord x u)).length = C * (sigmaP2PadBaseLen d₀ x.length + 1) ^ d) ∧
      (∀ x : Word, L x = true ↔
        ∃ u : Word, u.length ≤ (x.length + 2) ^ d₀ ∧ coSatWord (Φ (pairWord x u)) = true) := by
  rcases hL with ⟨degs, R, hR, hspec⟩
  let d₀ := degs 0
  let d₁ := degs 1
  let Q : Word → Bool := altQuantSatBool false 1 (fun _ => d₁) R
  have hQ : InBM_PiP 1 Q := by
    refine ⟨fun _ => d₁, R, hR, fun w => ?_⟩
    exact altQuantSatBool_iff false 1 (fun _ => d₁) R w
  let Qpad : Word → Bool := fun z => Q (pairWord (fstWord z) (fstWord (sndWord z)))
  have hQpad : InBM_PiP 1 Qpad :=
    inBM_Alt_precomp hQ ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair core_fst (core_fst_of core_snd)))
  obtain ⟨Ψ, C, d, hΨ, hΨlen, hΨred⟩ := inBM_PiP1_uniform_reduces_coSatWord hQpad
  have hΨc := (corePolyTimeFn_iff_bmPolyTimeFn Ψ).mpr hΨ
  let padU (x u : Word) : Word :=
    let rem := (List.replicate ((x.length + 2) ^ d₀) true).drop u.length
    pairWord u (rem ++ rem)
  let Φ (p : Word) : Word := Ψ (pairWord (fstWord p) (padU (fstWord p) (sndWord p)))
  have hΦ : InBM_FP Φ := by
    refine (corePolyTimeFn_iff_bmPolyTimeFn Φ).mp ?_
    have hx := core_fst
    have hu := core_snd
    have hrem := core_drop (core_polyPlusTwoUnary hx d₀) hu
    have hpad := core_pair hu (core_append hrem hrem)
    exact (core_comp hΨc (core_pair hx hpad)).of_eq fun _ => rfl
  have hpadLen : ∀ (x u : Word), u.length ≤ (x.length + 2) ^ d₀ →
      (pairWord x (padU x u)).length = sigmaP2PadBaseLen d₀ x.length := by
    intro x u hu
    simp only [padU, pairWord_length, List.length_append, List.length_drop, List.length_replicate,
      sigmaP2PadBaseLen]
    omega
  refine ⟨d₀, C, d, Φ, hΦ, fun x u hu => ?_, fun x => ?_⟩
  · simp only [Φ, fstWord_pairWord, sndWord_pairWord]
    rw [hΨlen, hpadLen x u hu]
  · rw [hspec x]
    show (∃ u : Word, u.length ≤ (x.length + 2) ^ d₀ ∧
        altQuantSat false 1 (fun j => degs j.succ) R (pairWord x u)) ↔ _
    refine exists_congr fun u => and_congr_right fun _ => ?_
    have hdegs : (fun j : Fin 1 => degs j.succ) = (fun _ => d₁) := by
      funext j; rw [Subsingleton.elim j 0]; rfl
    rw [hdegs, ← altQuantSatBool_iff false 1 (fun _ => d₁) R (pairWord x u)]
    have hred := hΨred (pairWord x (padU x u))
    simp only [Qpad, padU, fstWord_pairWord, sndWord_pairWord] at hred
    simp only [Φ, fstWord_pairWord, sndWord_pairWord, padU, ← hred]
    rfl

/-- **General `PH` Collapse Propagation to a Complement-Closed Subclass `𝒞 ⊆ Σ^p_2`:**
If `𝒞` is closed under complement, contained in `InBM_SigmaP 2`, and contains all of
`InBM_SigmaP 2`, then the entire Polynomial Hierarchy `InBM_PH` collapses to `𝒞 = Σ^p_2 = Π^p_2`. -/
theorem ph_collapse_to_class_of_sigmaP2_subset {𝒞 : (Word → Bool) → Prop}
    (hCompl : ∀ L, 𝒞 L → 𝒞 (fun x => !L x))
    (hSub : ∀ L, 𝒞 L → InBM_SigmaP 2 L)
    (hSup : ∀ L, InBM_SigmaP 2 L → 𝒞 L) :
    (∀ L : Word → Bool, InBM_PH L ↔ 𝒞 L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ 𝒞 L) ∧
    (∀ L : Word → Bool, InBM_PiP 2 L ↔ 𝒞 L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) := by
  have hPi2 : ∀ L : Word → Bool, InBM_PiP 2 L → InBM_SigmaP 2 L := fun L hL => by
    have hS : InBM_SigmaP 2 (fun x => !L x) := (inBM_SigmaP_compl_iff_inBM_PiP 2 L).mpr hL
    have hC : 𝒞 (fun x => !L x) := hSup _ hS
    have hCnn : 𝒞 (fun x => !(!L x)) := hCompl _ hC
    have heq : (fun x => !(!L x)) = L := funext fun x => Bool.not_not (L x)
    rw [heq] at hCnn
    exact hSub L hCnn
  obtain ⟨hPHsub, _, hEq2⟩ := ph_collapse_of_piP_subset (k := 1) hPi2
  refine ⟨fun L => ⟨fun h => hSup L (hPHsub L h), fun h => ⟨2, hSub L h⟩⟩,
    fun L => ⟨hSup L, hSub L⟩,
    fun L => ⟨fun h => hSup L (hPi2 L h), fun h => (hEq2 L).mp (hSub L h)⟩,
    hEq2⟩

/-- Drop every second element of a word (`(halveUnary w).length = w.length / 2`). -/
def halveUnary : Word → Word
  | [] => []
  | [_] => []
  | _ :: _ :: xs => true :: halveUnary xs

/-- Exact length of `halveUnary w`: `w.length / 2`. -/
@[simp] theorem halveUnary_length : ∀ w : Word, (halveUnary w).length = w.length / 2
  | [] => rfl
  | [_] => by simp [halveUnary]
  | _ :: _ :: xs => by
      simp only [halveUnary, List.length_cons, halveUnary_length xs]
      omega

private def halveUnaryStep (_b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  let st := sndWord acc
  let par := fstWord st
  let out := sndWord st
  if rem.isEmpty then acc
  else if par == [true] then
    pairWord rem.tail (pairWord [false] (true :: out))
  else
    pairWord rem.tail (pairWord [true] out)

private theorem foldl_halveUnaryStep_len : ∀ (xs rem out : Word) (p : Bool) (u : Word),
    xs.length ≤ rem.length →
    sndWord (sndWord (xs.foldl (fun a b => halveUnaryStep b a u)
      (pairWord rem (pairWord [p] out)))) =
      List.replicate ((xs.length + if p then 1 else 0) / 2) true ++ out := by
  intro xs
  induction xs with
  | nil =>
      intro rem out p u _
      cases p <;> simp
  | cons b xs ih =>
      intro rem out p u hle
      cases rem with
      | nil => simp at hle
      | cons r rem' =>
          have hle' : xs.length ≤ rem'.length := by simp at hle; omega
          cases p with
          | true =>
              have hs : halveUnaryStep b (pairWord (r :: rem') (pairWord [true] out)) u =
                  pairWord rem' (pairWord [false] (true :: out)) := by
                simp [halveUnaryStep]
              rw [List.foldl_cons, hs, ih rem' (true :: out) false u hle']
              simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              have hdiv : (xs.length + 1 + 1) / 2 = xs.length / 2 + 1 := by omega
              rw [hdiv, List.replicate_succ', List.append_assoc, List.singleton_append]
          | false =>
              have hs : halveUnaryStep b (pairWord (r :: rem') (pairWord [false] out)) u =
                  pairWord rem' (pairWord [true] out) := by
                simp [halveUnaryStep]
              rw [List.foldl_cons, hs, ih rem' out true u hle']
              simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem halveUnary_eq_replicate (w : Word) :
    halveUnary w = List.replicate (w.length / 2) true := by
  have hgen : ∀ n (w : Word), w.length = n → halveUnary w = List.replicate (n / 2) true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro w hw
        match w with
        | [] => subst hw; rfl
        | [_] => subst hw; simp [halveUnary]
        | _ :: _ :: xs =>
            simp only [List.length_cons] at hw
            have hdiv : n / 2 = xs.length / 2 + 1 := by omega
            rw [hdiv, List.replicate_succ, halveUnary, ih xs.length (by omega) xs rfl]
  exact hgen w.length w rfl

/-- Unary halving `u ↦ List.replicate (u.length / 2) true` lies in `CorePolyTimeFn`. -/
theorem core_halveUnary : CorePolyTimeFn halveUnary := by
  have hstep : CorePolyTimeFn (fun p =>
      halveUnaryStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accFn := core_fst_of core_snd
    let remFn := core_fst_of accFn
    let stFn := core_snd_of accFn
    let parFn := core_fst_of stFn
    let outFn := core_snd_of stFn
    exact (core_iteBool (core_isNil_of remFn) accFn
      (core_iteBool (core_eq parFn (core_const [true]))
        (core_pair (core_tailW_of remFn) (core_pair (core_const [false]) (core_consBit_of outFn true)))
        (core_pair (core_tailW_of remFn) (core_pair (core_const [true]) outFn)))).of_eq fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ (rem out : Word) (p : Bool),
      acc = pairWord rem (pairWord [p] out) ∧ rem.length + out.length ≤ u.length
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_const (pairWord [false] []))) hstep Inv 10 1
    (fun u => ⟨u, [], false, rfl, by simp⟩)
    (fun u _ acc hacc => by
      rcases hacc with ⟨rem, out, p, rfl, hsum⟩
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton, Nat.pow_one]; omega
      · cases rem with
        | nil => exact ⟨[], out, p, by simp [halveUnaryStep], hsum⟩
        | cons r rem' =>
            cases p with
            | true =>
                refine ⟨rem', true :: out, false, by simp [halveUnaryStep], ?_⟩
                simp at hsum ⊢; omega
            | false =>
                refine ⟨rem', out, true, by simp [halveUnaryStep], ?_⟩
                simp at hsum ⊢; omega)
  exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
    rw [foldl_halveUnaryStep_len u u [] false u (Nat.le_refl _)]
    simp [halveUnary_eq_replicate]

/-- Exact bit-width function `unaryLog2`: `0 ↦ 0`, `m + 1 ↦ unaryLog2 ((m + 1) / 2) + 1`. -/
def unaryLog2 : Nat → Nat
  | 0 => 0
  | m + 1 =>
      have : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
      unaryLog2 ((m + 1) / 2) + 1

private theorem unaryLog2_zero : unaryLog2 0 = 0 := by rw [unaryLog2]

/-- Every `m` strictly satisfies `m < 2 ^ unaryLog2 m`. -/
theorem lt_two_pow_unaryLog2 : ∀ m : Nat, m < 2 ^ unaryLog2 m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      cases m with
      | zero => rw [unaryLog2_zero]; decide
      | succ k =>
          rw [unaryLog2, Nat.pow_succ]
          have ih' := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))
          omega

/-- Exact relationship `unaryLog2 m ≤ Nat.log2 m + 1` (with equality for `m ≥ 1`). -/
theorem unaryLog2_le_log2_succ : ∀ m : Nat, unaryLog2 m ≤ Nat.log2 m + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      cases m with
      | zero => rw [unaryLog2_zero]; omega
      | succ k =>
          rw [unaryLog2]
          by_cases h2 : 2 ≤ k + 1
          · rw [Nat.log2_def]; simp only [h2, ↓reduceIte]
            have ih' := ih ((k + 1) / 2) (Nat.div_lt_self (Nat.succ_pos k) (by omega))
            omega
          · have hk0 : k = 0 := by omega
            subst hk0; rw [unaryLog2_zero]; decide

private def log2Step (_b : Bool) (acc _u : Word) : Word :=
  let cur := fstWord acc
  let out := sndWord acc
  if cur.isEmpty then acc
  else pairWord (halveUnary cur) (true :: out)

private theorem foldl_log2Step (ts cur out u : Word) (hle : cur.length ≤ ts.length) :
    sndWord (ts.foldl (fun a b => log2Step b a u) (pairWord cur out)) =
      List.replicate (unaryLog2 cur.length) true ++ out := by
  induction ts generalizing cur out with
  | nil =>
      have hc0 : cur = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hle)
      subst hc0; simp [unaryLog2_zero]
  | cons b ts ih =>
      cases cur with
      | nil =>
          have hs : log2Step b (pairWord [] out) u = pairWord [] out := by simp [log2Step]
          rw [List.foldl_cons, hs, ih [] out (Nat.zero_le _)]
      | cons c cur' =>
          have hs : log2Step b (pairWord (c :: cur') out) u =
              pairWord (halveUnary (c :: cur')) (true :: out) := by
            simp [log2Step]
          have hlen' : (halveUnary (c :: cur')).length ≤ ts.length := by
            simp only [halveUnary_length, List.length_cons] at hle ⊢; omega
          rw [List.foldl_cons, hs, ih (halveUnary (c :: cur')) (true :: out) hlen']
          simp only [halveUnary_length, List.length_cons]
          conv_rhs => rw [unaryLog2]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- Computing `List.replicate (unaryLog2 (f u).length) true` lies in `CorePolyTimeFn`. -/
theorem core_unaryLog2 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (unaryLog2 (f u).length) true) := by
  obtain ⟨cF, kF, hFlen⟩ := core_poly_length_bound hf
  have hstep : CorePolyTimeFn (fun p =>
      log2Step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accFn := core_fst_of core_snd
    let curFn := core_fst_of accFn
    let outFn := core_snd_of accFn
    exact (core_iteBool (core_isNil_of curFn) accFn
      (core_pair (core_comp core_halveUnary curFn) (core_consBit_of outFn true))).of_eq fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ cur out : Word, acc = pairWord cur out ∧ cur.length + out.length ≤ (f u).length
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep Inv (3 * cF + 2) kF
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc hacc => by
      rcases hacc with ⟨cur, out, rfl, hsum⟩
      refine ⟨?_, ?_⟩
      · have h1 : 1 ≤ (u.length + 1) ^ kF := Nat.one_le_pow kF (u.length + 1) (Nat.succ_pos _)
        have hf1 := hFlen u
        simp only [pairWord_length]
        nlinarith
      · cases cur with
        | nil => exact ⟨[], out, by simp [log2Step], hsum⟩
        | cons c cur' =>
            refine ⟨halveUnary (c :: cur'), true :: out, by simp [log2Step], ?_⟩
            simp only [halveUnary_length, List.length_cons] at hsum ⊢
            omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [foldl_log2Step (f u) (f u) [] u (Nat.le_refl _), List.append_nil]

/-! ## Section 2: `PV` (`k`-Round `KPT`) Collapse to the Boolean Hierarchy `BH` -/

/-- Reachability of round `t` for a polynomial-round `KPTCircuitProtocol P` at uniform-length
polynomial `M(|x|) = C * (sigmaP2PadBaseLen d₀ |x| + 1)^d` lies in `InBM_SigmaP 1` (`NP`). -/
theorem inBM_SigmaP1_reachableRound_at_poly {q : Nat → Nat} (P : KPTCircuitProtocol q)
    (d₀ C d t : Nat) :
    InBM_SigmaP 1 (fun x : Word =>
      decide (ReachableRound P (C * (sigmaP2PadBaseLen d₀ x.length + 1) ^ d) t)) := by
  let M (n : Nat) : Nat := C * (sigmaP2PadBaseLen d₀ n + 1) ^ d
  obtain ⟨cM, dM, hMbd⟩ := sigmaP2_targetLen_poly_bound d₀ C d
  have hMFn : CorePolyTimeFn (fun x : Word => List.replicate (M x.length) true) :=
    (BogdanovTrevisanAMDerandCore.core_polyUnary C d
      (core_sigmaP2PadBaseLen d₀ core_id)).of_eq fun x => by
      simp only [M, List.length_replicate]
  let R : Word → Bool := fun z =>
    checkValidRefutHist P (M (fstWord z).length) t (sndWord z)
  have hR : InBM_P R := by
    rw [inBM_P_iff_corePolyTimeFn]
    exact (core_checkValidRefutHist P (core_comp hMFn core_fst)
      (core_const (List.replicate t true)) core_snd).of_eq fun z => by
      simp [R, List.length_replicate]
  let degH := t * (6 * cM + 3) + dM + 1
  refine ⟨fun _ => degH, R, hR, fun x => ?_⟩
  simp only [decide_eq_true_eq]
  show ReachableRound P (M x.length) t ↔
    ∃ histW : Word, histW.length ≤ (x.length + 2) ^ degH ∧ R (pairWord x histW) = true
  simp only [R, fstWord_pairWord, sndWord_pairWord]
  constructor
  · rintro ⟨ps, hlen, hval⟩
    have hps_bd : ∀ p ∈ ps, p.1.length = M x.length ∧ p.2.length ≤ M x.length := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have href := hval j hj
      simp only [RefutesWitness, Bool.and_eq_true, decide_eq_true_eq] at href
      exact ⟨href.1.1.1, href.1.1.2⟩
    have hpack_len : (packRefutPairs ps).length ≤ (x.length + 2) ^ degH := by
      have h1 := packRefutPairs_length_le (M x.length) ps hps_bd
      have hM1 := hMbd x.length
      have hpow1 : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow dM (x.length + 1) (Nat.succ_pos _)
      have hpoly : (packRefutPairs ps).length ≤ t * (6 * cM + 3) * (x.length + 1) ^ dM := by
        rw [hlen] at h1
        calc (packRefutPairs ps).length
            ≤ t * (6 * M x.length + 3) := h1
          _ ≤ t * (6 * (cM * (x.length + 1) ^ dM) + 3 * (x.length + 1) ^ dM) :=
              Nat.mul_le_mul_left t (by dsimp only [M]; omega)
          _ = t * (6 * cM + 3) * (x.length + 1) ^ dM := by ring
      calc (packRefutPairs ps).length
          ≤ t * (6 * cM + 3) * (x.length + 1) ^ dM := hpoly
        _ ≤ (x.length + 2) ^ (t * (6 * cM + 3) + dM) := coeff_poly_le_pow_plus_two _ dM x.length
        _ ≤ (x.length + 2) ^ degH :=
            Nat.pow_le_pow_right (by omega) (by dsimp only [degH]; omega)
    refine ⟨packRefutPairs ps, hpack_len, ?_⟩
    have hchk := checkValidRefutHist_complete P hval
    rwa [hlen] at hchk
  · rintro ⟨histW, _, hchk⟩
    obtain ⟨hval, _⟩ := checkValidRefutHist_sound P hchk
    exact ⟨unpackRefutPairs t histW, unpackRefutPairs_length t histW, hval⟩

/-- **`PV` (`k`-Round `KPT`) `Σ^p_2 ⊆ BH_{2k-1}` Theorem (Cook–Krajíček 2007, Thm. 3.1):**
Given any `k`-round `KPTCircuitProtocol (fun _ => k)`, every language `L ∈ InBM_SigmaP 2` lies in
`InBM_BHLevel (2 * (k - 1) + 1) ⊆ InBM_BH`. -/
theorem pv_kpt_collapses_sigmaP2_to_BHLevel {k : Nat} (P : KPTCircuitProtocol (fun _ => k))
    {L : Word → Bool} (hL : InBM_SigmaP 2 L) :
    InBM_BHLevel (2 * (k - 1) + 1) L := by
  obtain ⟨d₀, C, d, Φ, hΦ, hΦlen, hLspec⟩ := sigmaP2_uniform_coSat_form hL
  have hΦc := (corePolyTimeFn_iff_bmPolyTimeFn Φ).mpr hΦ
  have hev := (corePolyTimeFn_iff_bmPolyTimeFn P.evalWit).mpr P.evalWit_fp
  have hst := (corePolyTimeFn_iff_bmPolyTimeFn P.student).mpr P.student_fp
  let M (n : Nat) : Nat := C * (sigmaP2PadBaseLen d₀ n + 1) ^ d
  obtain ⟨cM, dM, hMbd⟩ := sigmaP2_targetLen_poly_bound d₀ C d
  have hMFn : CorePolyTimeFn (fun x : Word => List.replicate (M x.length) true) :=
    (BogdanovTrevisanAMDerandCore.core_polyUnary C d
      (core_sigmaP2PadBaseLen d₀ core_id)).of_eq fun x => by
      simp only [M, List.length_replicate]
  let G (t : Nat) (x : Word) : Bool := decide (ReachableRound P (M x.length) t)
  have hG_np : ∀ t ≤ k - 1, InBM_SigmaP 1 (G t) := fun t _ =>
    inBM_SigmaP1_reachableRound_at_poly P d₀ C d t
  -- Acceptance predicate `Acc t x`: `∃ u histW` with `|u| ≤ (|x|+2)^d₀`, valid `t`-round history,
  -- and Student circuit failing on `Φ (pairWord x u)`.
  let AccProp (t : Nat) (x : Word) : Prop :=
    ∃ (u : Word) (ps : List (Word × Word)),
      u.length ≤ (x.length + 2) ^ d₀ ∧ ps.length = t ∧ ValidRefutHistory P (M x.length) ps ∧
      evalFormulaOk (Φ (pairWord x u))
        (P.evalWit (pairWord
          (P.student (pairWord (List.replicate (M x.length) true) (packRefutPairs ps)))
          (Φ (pairWord x u)))) = false
  let Acc (t : Nat) (x : Word) : Bool := decide (AccProp t x)
  have hAcc_np : ∀ t ≤ k - 1, InBM_SigmaP 1 (Acc t) := by
    intro t _
    let R : Word → Bool := fun z =>
      let x := fstWord z
      let w := sndWord z
      let u := fstWord w
      let histW := sndWord w
      let φ := Φ (pairWord x u)
      let W := P.student (pairWord (List.replicate (M x.length) true) (takePackedPrefix t histW))
      decide (u.length ≤ (x.length + 2) ^ d₀) &&
        checkValidRefutHist P (M x.length) t histW &&
        !evalFormulaOk φ (P.evalWit (pairWord W φ))
    have hR : InBM_P R := by
      rw [inBM_P_iff_corePolyTimeFn]
      have hx := core_fst
      have hw := core_snd
      have hu := core_fst_of hw
      have hhist := core_snd_of hw
      have hM' := core_comp hMFn hx
      have huLen : CorePolyTimeFn (fun z =>
          [decide ((fstWord (sndWord z)).length ≤ ((fstWord z).length + 2) ^ d₀)]) :=
        (core_lenLe hu (core_polyPlusTwoUnary hx d₀)).of_eq fun z => by simp [List.length_replicate]
      have hchk : CorePolyTimeFn (fun z =>
          [checkValidRefutHist P (M (fstWord z).length) t (sndWord (sndWord z))]) :=
        (core_checkValidRefutHist P hM' (core_const (List.replicate t true)) hhist).of_eq
          fun z => by simp [List.length_replicate]
      have hpre : CorePolyTimeFn (fun z => takePackedPrefix t (sndWord (sndWord z))) :=
        (core_takePackedPrefix (core_const (List.replicate t true)) hhist).of_eq
          fun z => by simp [List.length_replicate]
      have hφ := core_comp hΦc (core_pair hx hu)
      have hW := core_comp hst (core_pair hM' hpre)
      have hok := core_evalFormulaOk hφ (core_comp hev (core_pair hW hφ))
      exact (core_andBool (core_andBool huLen hchk) (core_notBool hok)).of_eq fun _ => rfl
    let cW := 2 * 2 ^ d₀ + t * (6 * cM + 3) + 1
    let dW := max d₀ dM
    let degW := cW + dW + 1
    refine ⟨fun _ => degW, R, hR, fun x => ?_⟩
    simp only [Acc, decide_eq_true_eq]
    show AccProp t x ↔ ∃ w : Word, w.length ≤ (x.length + 2) ^ degW ∧ R (pairWord x w) = true
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    constructor
    · rintro ⟨u, ps, hu, hlen, hval, hfail⟩
      have hps_bd : ∀ p ∈ ps, p.1.length = M x.length ∧ p.2.length ≤ M x.length := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have href := hval j hj
        simp only [RefutesWitness, Bool.and_eq_true, decide_eq_true_eq] at href
        exact ⟨href.1.1.1, href.1.1.2⟩
      have hpack_len : (packRefutPairs ps).length ≤ t * (6 * cM + 3) * (x.length + 1) ^ dM := by
        have h1 := packRefutPairs_length_le (M x.length) ps hps_bd
        have hM1 := hMbd x.length
        have hpow1 : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow dM (x.length + 1) (Nat.succ_pos _)
        rw [hlen] at h1
        calc (packRefutPairs ps).length
            ≤ t * (6 * M x.length + 3) := h1
          _ ≤ t * (6 * (cM * (x.length + 1) ^ dM) + 3 * (x.length + 1) ^ dM) :=
              Nat.mul_le_mul_left t (by dsimp only [M]; omega)
          _ = t * (6 * cM + 3) * (x.length + 1) ^ dM := by ring
      have hw_len : (pairWord u (packRefutPairs ps)).length ≤ (x.length + 2) ^ degW := by
        have h1 : 1 ≤ (x.length + 1) ^ dW := Nat.one_le_pow dW (x.length + 1) (Nat.succ_pos _)
        have hu' : u.length ≤ 2 ^ d₀ * (x.length + 1) ^ dW := by
          calc u.length ≤ (x.length + 2) ^ d₀ := hu
            _ ≤ (2 * (x.length + 1)) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
            _ = 2 ^ d₀ * (x.length + 1) ^ d₀ := Nat.mul_pow 2 (x.length + 1) d₀
            _ ≤ 2 ^ d₀ * (x.length + 1) ^ dW :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d₀ dM))
        have hp' : (packRefutPairs ps).length ≤ t * (6 * cM + 3) * (x.length + 1) ^ dW :=
          Nat.le_trans hpack_len (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₀ dM)))
        have hpoly : (pairWord u (packRefutPairs ps)).length ≤ cW * (x.length + 1) ^ dW := by
          simp only [pairWord_length, cW]; nlinarith
        calc (pairWord u (packRefutPairs ps)).length
            ≤ cW * (x.length + 1) ^ dW := hpoly
          _ ≤ (x.length + 2) ^ (cW + dW) := coeff_poly_le_pow_plus_two cW dW x.length
          _ ≤ (x.length + 2) ^ degW := Nat.pow_le_pow_right (by omega) (by dsimp only [degW]; omega)
      refine ⟨pairWord u (packRefutPairs ps), hw_len, ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨⟨hu, ?_⟩, ?_⟩
      · have hchk := checkValidRefutHist_complete P hval
        rwa [hlen] at hchk
      · have htake : takePackedPrefix t (packRefutPairs ps) = packRefutPairs ps := by
          rw [takePackedPrefix_packRefutPairs ps t (by omega), ← hlen, List.take_length]
        rwa [htake]
    · rintro ⟨w, _, ⟨hu, hchk⟩, hfail⟩
      obtain ⟨hval, hpack⟩ := checkValidRefutHist_sound P hchk
      refine ⟨fstWord w, unpackRefutPairs t (sndWord w), hu, unpackRefutPairs_length _ _, hval, ?_⟩
      rwa [hpack]
  refine inBM_BHLevel_congr (fun x => ?_) (inBM_BHLevel_nestedBHChain Acc G (k - 1) hAcc_np hG_np)
  obtain ⟨iStar, hiLt, hiReach, hiMax⟩ := exists_maxReachableRound P (M x.length)
  have hrcLe : P.roundCount (M x.length) ≤ k := P.rounds_le (M x.length)
  have hik : iStar ≤ k - 1 := by omega
  have hGhi : ∀ t, 1 ≤ t → t ≤ iStar → G t x = true := fun t _ hti => by
    simp only [G, decide_eq_true_eq]
    exact reachableRound_mono P hti hiReach
  have hGlo : ∀ t, iStar < t → t ≤ k - 1 → G t x = false := fun t hgt _ => by
    simp only [G, decide_eq_false_iff_not]
    intro hr; exact hiMax (reachableRound_mono P (Nat.succ_le_of_lt hgt) hr)
  have hAlo : ∀ t, iStar < t → t ≤ k - 1 → Acc t x = false := fun t hgt _ => by
    simp only [Acc, decide_eq_false_iff_not]
    rintro ⟨_, ps, _, hlen, hval, _⟩
    exact hiMax (reachableRound_mono P (Nat.succ_le_of_lt hgt) ⟨ps, hlen, hval⟩)
  rw [nestedBHChain_eval_at_max Acc G x (k - 1) iStar hik hGhi hGlo hAlo]
  apply Bool.eq_iff_iff.mpr
  rw [hLspec x]
  simp only [Acc, decide_eq_true_eq]
  constructor
  · rintro ⟨u, ps, hu, hlen, hval, hfail⟩
    have hsound := maxReachableRound_sound P hiMax hlen hval
    exact ⟨u, hu, (soundWitnessCircuit_decides_coSat hsound (hΦlen x u hu)).mpr hfail⟩
  · rintro ⟨u, hu, hco⟩
    rcases hiReach with ⟨ps, hlen, hval⟩
    exact ⟨u, ps, hu, hlen, hval, evalFormulaOk_false_of_coSat hco _⟩

/-- **Flagship Theorem 1 (`PV` Collapse — Cook–Krajíček 2007, Thm. 3.1 / Cor. 3.2):**
If a `k`-round `KPTCircuitProtocol (fun _ => k)` witnesses `SAT` witness-circuits (`PV ⊢ NP ⊆
P/poly` witnessing), then:
1. `coNP ⊆ NP / O(1)` with `⌈log₂ k⌉` advice bits and a polynomially bounded `⌈log₂ k⌉`-advice
   proof system,
2. Every `Σ^p_2` language lies in `BH_{2k-1}`, and
3. The **entire Polynomial Hierarchy collapses to the Boolean Hierarchy**:
   `PH = Σ^p_2 = Π^p_2 = BH`. -/
theorem pv_kpt_collapses_PH_to_BH {k : Nat} (P : KPTCircuitProtocol (fun _ => k)) :
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithConstAdvice L) ∧
    (∃ S : AdviceProofSystem (fun _ => Nat.clog 2 k), S.PolyBounded) ∧
    (∀ L : Word → Bool, InBM_PH L ↔ InBM_BH L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_BH L) ∧
    (∀ L : Word → Bool, InBM_PiP 2 L ↔ InBM_BH L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) := by
  have hAdv := pv_kpt_implies_const_advice_collapse P
  have hCol := ph_collapse_to_class_of_sigmaP2_subset (𝒞 := InBM_BH)
    (fun _ h => inBM_BH_compl h)
    (fun _ h => inBM_PNP_subset_inBM_SigmaP2 (inBM_PNPLog_subset_inBM_PNP (inBM_BH_subset_inBM_PNPLog h)))
    (fun _ h => ⟨2 * (k - 1) + 1, pv_kpt_collapses_sigmaP2_to_BHLevel P h⟩)
  exact ⟨hAdv.2.2, hAdv.2.1, hCol.1, hCol.2.1, hCol.2.2.1, hCol.2.2.2⟩

/-- **Advice-Elimination Lemma (`O(1)` Candidate Advice → `BH_{2·2^c - 1}`):**
Any language `L` whose decision is governed by a monotone `NP` maximality predicate `G` over
all `2^c` candidate `c`-bit advice strings (`0, ..., 2^c - 1`) together with an `NP` acceptance
predicate `Acc` lies in `InBM_BHLevel (2 * (2 ^ c - 1) + 1) ⊆ InBM_BH`. -/
theorem constAdvice_monotone_eliminates_to_BH (c : Nat) (Acc G : Nat → Word → Bool)
    (L : Word → Bool)
    (hAcc : ∀ t < 2 ^ c, InBM_SigmaP 1 (Acc t))
    (hG : ∀ t < 2 ^ c, InBM_SigmaP 1 (G t))
    (hmax : ∀ x : Word, ∃ iStar < 2 ^ c,
      (∀ t, 1 ≤ t → t ≤ iStar → G t x = true) ∧
      (∀ t, iStar < t → t < 2 ^ c → G t x = false ∧ Acc t x = false) ∧
      L x = Acc iStar x) :
    InBM_BHLevel (2 * (2 ^ c - 1) + 1) L := by
  have hpos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by omega)
  refine inBM_BHLevel_congr (fun x => ?_)
    (inBM_BHLevel_nestedBHChain Acc G (2 ^ c - 1)
      (fun t ht => hAcc t (by omega)) (fun t ht => hG t (by omega)))
  obtain ⟨iStar, hiLt, hGhi, hLo, hLeq⟩ := hmax x
  rw [nestedBHChain_eval_at_max Acc G x (2 ^ c - 1) iStar (by omega) hGhi
    (fun t h1 h2 => (hLo t h1 (by omega)).1)
    (fun t h1 h2 => (hLo t h1 (by omega)).2), hLeq]

/-! ## Section 3: `S¹_2` (`O(log n)`-Round / `poly`-Round `KPT` & `FP^{NP[log n]}`) Collapse to `P^{NP[log n]}` -/

/-- Fixed-width `L`-bit MSB binary encoding of `v` (`v < 2 ^ L`):
`(msbBitsFixed L v).length = L` and `msbBitsToNat (msbBitsFixed L v) = v`. -/
def msbBitsFixed : Nat → Nat → Word
  | 0, _ => []
  | L + 1, v => msbBitsFixed L (v / 2) ++ [decide (v % 2 = 1)]

/-- `msbBitsFixed L v` has exact length `L`. -/
@[simp] theorem msbBitsFixed_length : ∀ (L v : Nat), (msbBitsFixed L v).length = L
  | 0, _ => rfl
  | L + 1, v => by simp [msbBitsFixed, msbBitsFixed_length L (v / 2)]

/-- `msbBitsToNat (msbBitsFixed L v) = v` whenever `v < 2 ^ L`. -/
theorem msbBitsToNat_msbBitsFixed : ∀ (L v : Nat), v < 2 ^ L →
    msbBitsToNat (msbBitsFixed L v) = v
  | 0, v, hv => by simp at hv; subst hv; rfl
  | L + 1, v, hv => by
      rw [msbBitsFixed, msbBitsToNat, List.foldl_append]
      change 2 * msbBitsToNat (msbBitsFixed L (v / 2)) + (if decide (v % 2 = 1) then 1 else 0) = v
      have hdiv : v / 2 < 2 ^ L := by rw [Nat.pow_succ] at hv; omega
      rw [msbBitsToNat_msbBitsFixed L (v / 2) hdiv]
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

private theorem msbBitsToNat_append_zeros (pre : Word) : ∀ k : Nat,
    msbBitsToNat (pre ++ List.replicate k false) = msbBitsToNat pre * 2 ^ k
  | 0 => by simp
  | k + 1 => by
      rw [List.replicate_succ', ← List.append_assoc, msbBitsToNat, List.foldl_append]
      change 2 * msbBitsToNat (pre ++ List.replicate k false) + 0 = msbBitsToNat pre * 2 ^ (k + 1)
      rw [msbBitsToNat_append_zeros pre k, Nat.pow_succ]; ring

private theorem msbBitsToNat_split_append (pre suf : Word) :
    msbBitsToNat (pre ++ suf) = msbBitsToNat pre * 2 ^ suf.length + msbBitsToNat suf := by
  induction suf using List.reverseRecOn with
  | nil => simp [msbBitsToNat]
  | append_singleton suf b ih =>
      rw [← List.append_assoc, msbBitsToNat, List.foldl_append]
      change 2 * msbBitsToNat (pre ++ suf) + (if b then 1 else 0) =
        msbBitsToNat pre * 2 ^ (suf ++ [b]).length + msbBitsToNat (suf ++ [b])
      have hsuf : msbBitsToNat (suf ++ [b]) = 2 * msbBitsToNat suf + (if b then 1 else 0) := by
        simp [msbBitsToNat]
      rw [ih, hsuf, List.length_append, List.length_singleton, Nat.pow_succ]; ring

private theorem msbBitsToNat_lt_pow : ∀ w : Word, msbBitsToNat w < 2 ^ w.length := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [msbBitsToNat]
  | append_singleton w b ih =>
      have h1 : msbBitsToNat (w ++ [b]) = 2 * msbBitsToNat w + if b then 1 else 0 := by
        simp [msbBitsToNat]
      rw [h1, List.length_append, List.length_singleton, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Key MSB-to-LSB binary search bit-threshold identity:
if `v < 2 ^ L` and `s < L`, then appending `[true] ++ 0^{L - 1 - s}` to the first `s` MSB bits
of `msbBitsFixed L v` yields a value `≤ v` if and only if bit `s` of `msbBitsFixed L v` is `true`! -/
theorem msbBitsFixed_threshold_le_iff {L v s : Nat} (hv : v < 2 ^ L) (hs : s < L) :
    msbBitsToNat ((msbBitsFixed L v).take s ++ [true] ++ List.replicate (L - 1 - s) false) ≤ v ↔
      (msbBitsFixed L v).getD s false = true := by
  set w := msbBitsFixed L v
  have hwLen : w.length = L := msbBitsFixed_length L v
  have hwVal : msbBitsToNat w = v := msbBitsToNat_msbBitsFixed L v hv
  have hsplit : w = w.take s ++ [w.getD s false] ++ w.drop (s + 1) := by
    have hlt : s < w.length := by omega
    have h1 := (List.take_append_drop s w).symm
    have hdrop : w.drop s = w[s] :: w.drop (s + 1) := List.drop_eq_getElem_cons hlt
    have hget : w.getD s false = w[s] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hget, List.append_assoc, List.singleton_append, ← hdrop]; exact h1
  have hdropLen : (w.drop (s + 1)).length = L - 1 - s := by rw [List.length_drop, hwLen]; omega
  have hlowLt : msbBitsToNat (w.drop (s + 1)) < 2 ^ (L - 1 - s) := by
    rw [← hdropLen]; exact msbBitsToNat_lt_pow _
  have hvEq : v = (2 * msbBitsToNat (w.take s) + if w.getD s false then 1 else 0) *
      2 ^ (L - 1 - s) + msbBitsToNat (w.drop (s + 1)) := by
    rw [← hwVal]
    conv_lhs => rw [hsplit]
    rw [msbBitsToNat_split_append, hdropLen]
    have hpre : msbBitsToNat (w.take s ++ [w.getD s false]) =
        2 * msbBitsToNat (w.take s) + if w.getD s false then 1 else 0 := by
      simp [msbBitsToNat]
    rw [hpre]
  have hcandEq : msbBitsToNat (w.take s ++ [true] ++ List.replicate (L - 1 - s) false) =
      (2 * msbBitsToNat (w.take s) + 1) * 2 ^ (L - 1 - s) := by
    rw [msbBitsToNat_append_zeros]
    have hpre : msbBitsToNat (w.take s ++ [true]) = 2 * msbBitsToNat (w.take s) + 1 := by
      simp [msbBitsToNat]
    rw [hpre]
  rw [hcandEq, hvEq]
  cases hb : w.getD s false with
  | true =>
      simp only [↓reduceIte, iff_true]
      omega
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, iff_false, Nat.not_le]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private def flipToFalseStep (_b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (false :: out)

private theorem foldl_flipToFalseStep : ∀ (ts rem out u : Word), ts.length ≤ rem.length →
    sndWord (ts.foldl (fun a b => flipToFalseStep b a u) (pairWord rem out)) =
      List.replicate ts.length false ++ out := by
  intro ts
  induction ts with
  | nil => intro rem out u _; simp
  | cons b ts ih =>
      intro rem out u hle
      cases rem with
      | nil => simp at hle
      | cons r rem' =>
          have hs : flipToFalseStep b (pairWord (r :: rem') out) u =
              pairWord rem' (false :: out) := by simp [flipToFalseStep]
          rw [List.foldl_cons, hs, ih rem' (false :: out) u (by simp at hle; omega)]
          simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem core_toFalseUnary {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length false) := by
  obtain ⟨cF, kF, hFlen⟩ := core_poly_length_bound hf
  have hstep : CorePolyTimeFn (fun p =>
      flipToFalseStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accFn := core_fst_of core_snd
    let remFn := core_fst_of accFn
    let outFn := core_snd_of accFn
    exact (core_iteBool (core_isNil_of remFn) accFn
      (core_pair (core_tailW_of remFn) (core_consBit_of outFn false))).of_eq fun _ => rfl
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem out : Word, acc = pairWord rem out ∧ rem.length + out.length ≤ (f u).length
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep Inv (3 * cF + 2) kF
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc hacc => by
      rcases hacc with ⟨rem, out, rfl, hsum⟩
      refine ⟨?_, ?_⟩
      · have h1 : 1 ≤ (u.length + 1) ^ kF := Nat.one_le_pow kF (u.length + 1) (Nat.succ_pos _)
        have hf1 := hFlen u
        simp only [pairWord_length]; nlinarith
      · cases rem with
        | nil => exact ⟨[], out, by simp [flipToFalseStep], hsum⟩
        | cons r rem' =>
            refine ⟨rem', false :: out, by simp [flipToFalseStep], ?_⟩
            simp at hsum ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [foldl_flipToFalseStep (f u) (f u) [] u (Nat.le_refl _), List.append_nil]

private theorem nat_log2_poly_upper (c d n : Nat) :
    Nat.log2 (c * (n + 1) ^ d) + 2 ≤ (Nat.log2 (c + 1) + d + 5) * (Nat.log2 (n + 1) + 1) := by
  have hle : c * (n + 1) ^ d ≤ (c + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ (Nat.le_succ c)
  have hmono : ∀ a b : Nat, a ≤ b → Nat.log2 a ≤ Nat.log2 b := fun a b hab => by
    by_cases ha : a = 0
    · subst ha; exact Nat.zero_le _
    · by_cases hb : b = 0
      · omega
      · by_contra hlt
        have hgt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_ge hlt
        have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
        have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
        have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
          Nat.pow_le_pow_right (by omega) hgt
        omega
  have hmul : ∀ a b : Nat, Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := fun a b => by
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have ha' : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
        have hb' : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
        have hprod : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
          calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
                Nat.mul_lt_mul_of_lt_of_lt ha' hb'
            _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← Nat.pow_add]; congr 1; omega
        have hlt := (Nat.log2_lt (Nat.mul_ne_zero ha hb)).mpr hprod
        omega
  have hpow : ∀ e : Nat, Nat.log2 ((n + 1) ^ e) ≤ e * (Nat.log2 (n + 1) + 1) := fun e => by
    induction e with
    | zero => simp only [Nat.pow_zero, Nat.zero_mul]; decide
    | succ e ih =>
        rw [Nat.pow_succ]
        have := hmul ((n + 1) ^ e) (n + 1)
        rw [Nat.succ_mul]; omega
  have h1 := hmono _ _ hle
  have h2 := hmul (c + 1) ((n + 1) ^ d)
  have h3 := hpow d
  have hpos : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
  nlinarith

/-- **Binary-Search Collapse from Polynomial-Round `KPT` (`Σ^p_2 ⊆ P^{NP[log n]}`):**
Given any polynomial-round `KPTCircuitProtocol` `P` (`P.roundCount n ≤ cR * (n + 1)^dR`),
every language `L ∈ InBM_SigmaP 2` lies in `InBM_PNPLog` (`P^{NP[log n]}`):
MSB-to-LSB binary search finds `i*(M(|x|))` in `unaryLog2 (P.roundCount (M(|x|))) = O(log |x|)`
adaptive queries to an `NP` reachability oracle, followed by `1` final `NP` acceptance query! -/
theorem polyRound_kpt_collapses_sigmaP2_to_PNPLog {q : Nat → Nat}
    (P : KPTCircuitProtocol q) {cR dR : Nat}
    (hpolyR : ∀ n : Nat, P.roundCount n ≤ cR * (n + 1) ^ dR)
    {L : Word → Bool} (hL : InBM_SigmaP 2 L) :
    InBM_PNPLog L := by
  obtain ⟨d₀, C, d, Φ, hΦ, hΦlen, hLspec⟩ := sigmaP2_uniform_coSat_form hL
  have hΦc := (corePolyTimeFn_iff_bmPolyTimeFn Φ).mpr hΦ
  have hev := (corePolyTimeFn_iff_bmPolyTimeFn P.evalWit).mpr P.evalWit_fp
  have hst := (corePolyTimeFn_iff_bmPolyTimeFn P.student).mpr P.student_fp
  have hrd := (corePolyTimeFn_iff_bmPolyTimeFn P.rounds).mpr P.rounds_fp
  let M (n : Nat) : Nat := C * (sigmaP2PadBaseLen d₀ n + 1) ^ d
  obtain ⟨cM, dM, hMbd⟩ := sigmaP2_targetLen_poly_bound d₀ C d
  have hMFn : CorePolyTimeFn (fun x : Word => List.replicate (M x.length) true) :=
    (BogdanovTrevisanAMDerandCore.core_polyUnary C d
      (core_sigmaP2PadBaseLen d₀ core_id)).of_eq fun x => by
      simp only [M, List.length_replicate]
  -- Polynomial bound on `P.roundCount (M n)` in `(n + 1)`:
  let cRM := cR * (cM + 1) ^ dR
  let dRM := dM * dR
  have hRMbd : ∀ n : Nat, P.roundCount (M n) ≤ cRM * (n + 1) ^ dRM := by
    intro n
    have h1 : 1 ≤ (n + 1) ^ dM := Nat.one_le_pow dM (n + 1) (Nat.succ_pos _)
    have hsum : M n + 1 ≤ (cM + 1) * (n + 1) ^ dM := by
      have := hMbd n; dsimp only [M]; rw [Nat.add_mul, Nat.one_mul]; omega
    calc P.roundCount (M n) ≤ cR * (M n + 1) ^ dR := hpolyR (M n)
      _ ≤ cR * ((cM + 1) * (n + 1) ^ dM) ^ dR :=
          Nat.mul_le_mul_left cR (Nat.pow_le_pow_left hsum dR)
      _ = cRM * (n + 1) ^ dRM := by
          dsimp only [cRM, dRM]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  -- Bit-width `Llen x := unaryLog2 (P.roundCount (M |x|))`.
  let rUFn (x : Word) : Word := P.rounds (List.replicate (M x.length) true)
  have hrUFn : CorePolyTimeFn rUFn := core_comp hrd hMFn
  let lenUFn (x : Word) : Word := List.replicate (unaryLog2 (rUFn x).length) true
  have hlenUFn : CorePolyTimeFn lenUFn := core_unaryLog2 hrUFn
  -- Tagged `NP` oracle `O`:
  -- tag `[false]` on `pairWord x α`: `t := msbBitsToNat α < P.roundCount (M |x|) ∧ ReachableRound P (M |x|) t`
  -- tag `[true]` on `pairWord x α`: `t := min (msbBitsToNat α) (P.roundCount (M |x|))` and `Acc(x, t)`!
  let tCap (x α : Word) : Nat := min (msbBitsToNat α) (rUFn x).length
  let OreachProp (x α : Word) : Prop :=
    msbBitsToNat α < (rUFn x).length ∧ ReachableRound P (M x.length) (msbBitsToNat α)
  let OaccProp (x α : Word) : Prop :=
    ∃ (u : Word) (ps : List (Word × Word)),
      u.length ≤ (x.length + 2) ^ d₀ ∧ ps.length = tCap x α ∧ ValidRefutHistory P (M x.length) ps ∧
      evalFormulaOk (Φ (pairWord x u))
        (P.evalWit (pairWord
          (P.student (pairWord (List.replicate (M x.length) true) (packRefutPairs ps)))
          (Φ (pairWord x u)))) = false
  let O : Word → Bool := fun qz =>
    if fstWord qz == [false] then
      decide (OreachProp (fstWord (sndWord qz)) (sndWord (sndWord qz)))
    else if fstWord qz == [true] then
      decide (OaccProp (fstWord (sndWord qz)) (sndWord (sndWord qz)))
    else false
  have hO_np : InBM_SigmaP 1 O := by
    -- Show both branches lie in `InBM_SigmaP 1` and combine via `inBM_Alt_or`!
    let O1 : Word → Bool := fun qz =>
      (fstWord qz == [false]) && decide (OreachProp (fstWord (sndWord qz)) (sndWord (sndWord qz)))
    let O2 : Word → Bool := fun qz =>
      (fstWord qz == [true]) && decide (OaccProp (fstWord (sndWord qz)) (sndWord (sndWord qz)))
    have hOeq : ∀ qz, O qz = (O1 qz || O2 qz) := fun qz => by
      dsimp only [O, O1, O2]
      by_cases h1 : fstWord qz = [false]
      · simp [h1]
      · by_cases h2 : fstWord qz = [true]
        · simp [h1, h2]
        · simp [h1, h2]
    have hO1 : InBM_SigmaP 1 O1 := by
      -- Note `msbBitsToNat α < (rUFn x).length` iff `min (msbBitsToNat α) (rUFn x).length < (rUFn x).length`!
      -- Wait: check if `msbBitsToNat α = (rUFn x).length` -> `min = (rUFn x).length`, NOT `<`!
      -- YES!! For any `a, b : Nat`, `a < b ↔ min a b < b`!!
      let R1 : Word → Bool := fun pkt =>
        let qz := fstWord pkt
        let histW := sndWord pkt
        let x := fstWord (sndWord qz)
        let α := sndWord (sndWord qz)
        let t := tCap x α
        (fstWord qz == [false]) &&
        decide (t < (rUFn x).length) &&
        checkValidRefutHist P (M x.length) t histW
      have hR1 : InBM_P R1 := by
        rw [inBM_P_iff_corePolyTimeFn]
        have hqz := core_fst
        have hhist := core_snd
        have hx := core_fst_of (core_snd_of hqz)
        have hα := core_snd_of (core_snd_of hqz)
        have hr := core_comp hrUFn hx
        have hM' := core_comp hMFn hx
        have htU := core_msbBitsToUnaryCapped hα hr
        have htag := core_eq (core_fst_of hqz) (core_const [false])
        have hlt : CorePolyTimeFn (fun pkt =>
            [decide (tCap (fstWord (sndWord (fstWord pkt))) (sndWord (sndWord (fstWord pkt))) <
              (rUFn (fstWord (sndWord (fstWord pkt)))).length)]) :=
          (core_lenLt htU hr).of_eq fun pkt => by simp [tCap, List.length_replicate]
        have hchk : CorePolyTimeFn (fun pkt =>
            [checkValidRefutHist P (M (fstWord (sndWord (fstWord pkt))).length)
              (tCap (fstWord (sndWord (fstWord pkt))) (sndWord (sndWord (fstWord pkt))))
              (sndWord pkt)]) :=
          (core_checkValidRefutHist P hM' htU hhist).of_eq fun pkt => by
            simp [tCap, List.length_replicate]
        exact (core_andBool (core_andBool htag hlt) hchk).of_eq fun _ => rfl
      let cH := cRM * (6 * cM + 3)
      let dH := dRM + dM
      let degH := cH + dH + 1
      refine ⟨fun _ => degH, R1, hR1, fun qz => ?_⟩
      show O1 qz = true ↔ ∃ histW : Word, histW.length ≤ (qz.length + 2) ^ degH ∧
        R1 (pairWord qz histW) = true
      simp only [O1, R1, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      set x := fstWord (sndWord qz)
      set α := sndWord (sndWord qz)
      have hxLe : x.length ≤ qz.length :=
        Nat.le_trans (fstWord_length_le (sndWord qz)) (sndWord_length_le qz)
      constructor
      · rintro ⟨htag, hlt, ps, hlen, hval⟩
        have htEq : tCap x α = msbBitsToNat α := Nat.min_eq_left (Nat.le_of_lt hlt)
        have hps_bd : ∀ p ∈ ps, p.1.length = M x.length ∧ p.2.length ≤ M x.length := by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
          have href := hval j hj
          simp only [RefutesWitness, Bool.and_eq_true, decide_eq_true_eq] at href
          exact ⟨href.1.1.1, href.1.1.2⟩
        have hpack_len : (packRefutPairs ps).length ≤ (qz.length + 2) ^ degH := by
          have h1 := packRefutPairs_length_le (M x.length) ps hps_bd
          have hM1 := hMbd x.length
          have hR1b : ps.length ≤ cRM * (x.length + 1) ^ dRM := by
            have := hRMbd x.length; dsimp only [KPTCircuitProtocol.roundCount] at this
            dsimp only [rUFn] at hlt; omega
          have hpow1 : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow dM (x.length + 1) (Nat.succ_pos _)
          have hpoly : (packRefutPairs ps).length ≤ cH * (x.length + 1) ^ dH := by
            have hstep : 6 * M x.length + 3 ≤ (6 * cM + 3) * (x.length + 1) ^ dM := by
              dsimp only [M]; nlinarith
            calc (packRefutPairs ps).length
                ≤ ps.length * (6 * M x.length + 3) := h1
              _ ≤ (cRM * (x.length + 1) ^ dRM) * ((6 * cM + 3) * (x.length + 1) ^ dM) :=
                  Nat.mul_le_mul hR1b hstep
              _ = cRM * (6 * cM + 3) * ((x.length + 1) ^ dRM * (x.length + 1) ^ dM) := by ring
              _ = cH * (x.length + 1) ^ dH := by dsimp only [cH, dH]; rw [Nat.pow_add]
          calc (packRefutPairs ps).length ≤ cH * (x.length + 1) ^ dH := hpoly
            _ ≤ cH * (qz.length + 1) ^ dH :=
                Nat.mul_le_mul_left cH (Nat.pow_le_pow_left (by omega) dH)
            _ ≤ (qz.length + 2) ^ (cH + dH) := coeff_poly_le_pow_plus_two cH dH qz.length
            _ ≤ (qz.length + 2) ^ degH :=
                Nat.pow_le_pow_right (by omega) (by dsimp only [degH]; omega)
        refine ⟨packRefutPairs ps, hpack_len, ⟨htag, by rw [htEq]; exact hlt⟩, ?_⟩
        have hchk := checkValidRefutHist_complete P hval
        rwa [hlen, ← htEq] at hchk
      · rintro ⟨histW, _, ⟨htag, hlt⟩, hchk⟩
        have hltExact : msbBitsToNat α < (rUFn x).length := by
          dsimp only [tCap] at hlt; omega
        have htEq : tCap x α = msbBitsToNat α := Nat.min_eq_left (Nat.le_of_lt hltExact)
        rw [htEq] at hchk
        obtain ⟨hval, _⟩ := checkValidRefutHist_sound P hchk
        exact ⟨htag, hltExact, unpackRefutPairs (msbBitsToNat α) histW,
          unpackRefutPairs_length _ _, hval⟩
    have hO2 : InBM_SigmaP 1 O2 := by
      let R2 : Word → Bool := fun pkt =>
        let qz := fstWord pkt
        let w := sndWord pkt
        let x := fstWord (sndWord qz)
        let α := sndWord (sndWord qz)
        let u := fstWord w
        let histW := sndWord w
        let t := tCap x α
        let φ := Φ (pairWord x u)
        let W := P.student (pairWord (List.replicate (M x.length) true) (takePackedPrefix t histW))
        (fstWord qz == [true]) &&
        decide (u.length ≤ (x.length + 2) ^ d₀) &&
        checkValidRefutHist P (M x.length) t histW &&
        !evalFormulaOk φ (P.evalWit (pairWord W φ))
      have hR2 : InBM_P R2 := by
        rw [inBM_P_iff_corePolyTimeFn]
        have hqz := core_fst
        have hw := core_snd
        have hx := core_fst_of (core_snd_of hqz)
        have hα := core_snd_of (core_snd_of hqz)
        have hu := core_fst_of hw
        have hhist := core_snd_of hw
        have hr := core_comp hrUFn hx
        have hM' := core_comp hMFn hx
        have htU := core_msbBitsToUnaryCapped hα hr
        have htag := core_eq (core_fst_of hqz) (core_const [true])
        have huLen : CorePolyTimeFn (fun pkt =>
            [decide ((fstWord (sndWord pkt)).length ≤
              ((fstWord (sndWord (fstWord pkt))).length + 2) ^ d₀)]) :=
          (core_lenLe hu (core_polyPlusTwoUnary hx d₀)).of_eq fun pkt => by
            simp [List.length_replicate]
        have hchk : CorePolyTimeFn (fun pkt =>
            [checkValidRefutHist P (M (fstWord (sndWord (fstWord pkt))).length)
              (tCap (fstWord (sndWord (fstWord pkt))) (sndWord (sndWord (fstWord pkt))))
              (sndWord (sndWord pkt))]) :=
          (core_checkValidRefutHist P hM' htU hhist).of_eq fun pkt => by
            simp [tCap, List.length_replicate]
        have hpre : CorePolyTimeFn (fun pkt =>
            takePackedPrefix
              (tCap (fstWord (sndWord (fstWord pkt))) (sndWord (sndWord (fstWord pkt))))
              (sndWord (sndWord pkt))) :=
          (core_takePackedPrefix htU hhist).of_eq fun pkt => by
            simp [tCap, List.length_replicate]
        have hφ := core_comp hΦc (core_pair hx hu)
        have hW := core_comp hst (core_pair hM' hpre)
        have hok := core_evalFormulaOk hφ (core_comp hev (core_pair hW hφ))
        exact (core_andBool (core_andBool (core_andBool htag huLen) hchk)
          (core_notBool hok)).of_eq fun _ => rfl
      let cH := cRM * (6 * cM + 3)
      let dH := dRM + dM
      let cW := 2 * 2 ^ d₀ + cH + 1
      let dW := max d₀ dH
      let degW := cW + dW + 1
      refine ⟨fun _ => degW, R2, hR2, fun qz => ?_⟩
      show O2 qz = true ↔ ∃ w : Word, w.length ≤ (qz.length + 2) ^ degW ∧
        R2 (pairWord qz w) = true
      simp only [O2, R2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, Bool.not_eq_true']
      set x := fstWord (sndWord qz)
      set α := sndWord (sndWord qz)
      have hxLe : x.length ≤ qz.length :=
        Nat.le_trans (fstWord_length_le (sndWord qz)) (sndWord_length_le qz)
      constructor
      · rintro ⟨htag, u, ps, hu, hlen, hval, hfail⟩
        have hps_bd : ∀ p ∈ ps, p.1.length = M x.length ∧ p.2.length ≤ M x.length := by
          intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
          have href := hval j hj
          simp only [RefutesWitness, Bool.and_eq_true, decide_eq_true_eq] at href
          exact ⟨href.1.1.1, href.1.1.2⟩
        have hpack_len : (packRefutPairs ps).length ≤ cH * (x.length + 1) ^ dH := by
          have h1 := packRefutPairs_length_le (M x.length) ps hps_bd
          have hM1 := hMbd x.length
          have hR1b : ps.length ≤ cRM * (x.length + 1) ^ dRM := by
            have hrm := hRMbd x.length
            have hmin : tCap x α ≤ (rUFn x).length := Nat.min_le_right _ _
            dsimp only [KPTCircuitProtocol.roundCount] at hrm
            dsimp only [rUFn] at hmin
            omega
          have hpow1 : 1 ≤ (x.length + 1) ^ dM := Nat.one_le_pow dM (x.length + 1) (Nat.succ_pos _)
          have hstep : 6 * M x.length + 3 ≤ (6 * cM + 3) * (x.length + 1) ^ dM := by
            dsimp only [M]; nlinarith
          calc (packRefutPairs ps).length
              ≤ ps.length * (6 * M x.length + 3) := h1
            _ ≤ (cRM * (x.length + 1) ^ dRM) * ((6 * cM + 3) * (x.length + 1) ^ dM) :=
                Nat.mul_le_mul hR1b hstep
            _ = cRM * (6 * cM + 3) * ((x.length + 1) ^ dRM * (x.length + 1) ^ dM) := by ring
            _ = cH * (x.length + 1) ^ dH := by dsimp only [cH, dH]; rw [Nat.pow_add]
        have hw_len : (pairWord u (packRefutPairs ps)).length ≤ (qz.length + 2) ^ degW := by
          have h1 : 1 ≤ (x.length + 1) ^ dW := Nat.one_le_pow dW (x.length + 1) (Nat.succ_pos _)
          have hu' : u.length ≤ 2 ^ d₀ * (x.length + 1) ^ dW := by
            calc u.length ≤ (x.length + 2) ^ d₀ := hu
              _ ≤ (2 * (x.length + 1)) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
              _ = 2 ^ d₀ * (x.length + 1) ^ d₀ := Nat.mul_pow 2 (x.length + 1) d₀
              _ ≤ 2 ^ d₀ * (x.length + 1) ^ dW :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d₀ dH))
          have hp' : (packRefutPairs ps).length ≤ cH * (x.length + 1) ^ dW :=
            Nat.le_trans hpack_len (Nat.mul_le_mul_left cH
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d₀ dH)))
          have hpoly : (pairWord u (packRefutPairs ps)).length ≤ cW * (x.length + 1) ^ dW := by
            simp only [pairWord_length, cW]; nlinarith
          calc (pairWord u (packRefutPairs ps)).length ≤ cW * (x.length + 1) ^ dW := hpoly
            _ ≤ cW * (qz.length + 1) ^ dW :=
                Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (by omega) dW)
            _ ≤ (qz.length + 2) ^ (cW + dW) := coeff_poly_le_pow_plus_two cW dW qz.length
            _ ≤ (qz.length + 2) ^ degW :=
                Nat.pow_le_pow_right (by omega) (by dsimp only [degW]; omega)
        refine ⟨pairWord u (packRefutPairs ps), hw_len, ?_⟩
        simp only [fstWord_pairWord, sndWord_pairWord]
        refine ⟨⟨⟨htag, hu⟩, ?_⟩, ?_⟩
        · have hchk := checkValidRefutHist_complete P hval
          rwa [hlen] at hchk
        · have htake : takePackedPrefix (tCap x α) (packRefutPairs ps) = packRefutPairs ps := by
            rw [takePackedPrefix_packRefutPairs ps _ (by omega), ← hlen, List.take_length]
          rwa [htake]
      · rintro ⟨w, _, ⟨⟨htag, hu⟩, hchk⟩, hfail⟩
        obtain ⟨hval, hpack⟩ := checkValidRefutHist_sound P hchk
        refine ⟨htag, fstWord w, unpackRefutPairs (tCap x α) (sndWord w), hu,
          unpackRefutPairs_length _ _, hval, ?_⟩
        rwa [hpack]
    have hor := inBM_Alt_or hO1 hO2
    rcases hor with ⟨degs, R, hR, hspec⟩
    exact ⟨degs, R, hR, fun qz => by rw [hOeq qz]; exact hspec qz⟩
  -- Adaptive query algorithm:
  -- `budget x := true :: lenUFn x` (length `L + 1` where `L = unaryLog2 (P.roundCount (M |x|))`).
  -- For `|hist| < L`: query `[false]` on `pairWord x (hist ++ [true] ++ 0^{L - 1 - |hist|})`.
  -- For `|hist| = L`: query `[true]` on `pairWord x hist`.
  -- Final output: `decideOut (pairWord x hist) := hist.getD L false` (the last oracle bit!).
  let budget (x : Word) : Word := true :: lenUFn x
  let nextQuery (p : Word) : Word :=
    let x := fstWord p
    let hist := sndWord p
    let Lf := List.replicate (lenUFn x).length false
    if hist.length < (lenUFn x).length then
      let cand := hist ++ [true] ++ Lf.drop (hist.length + 1)
      pairWord [false] (pairWord x cand)
    else
      pairWord [true] (pairWord x hist)
  let decideOut (p : Word) : Bool :=
    (sndWord p).getD (lenUFn (fstWord p)).length false
  have hB : InBM_FP budget :=
    (corePolyTimeFn_iff_bmPolyTimeFn budget).mp (core_consBit_of hlenUFn true)
  have hQ : InBM_FP nextQuery := by
    refine (corePolyTimeFn_iff_bmPolyTimeFn nextQuery).mp ?_
    have hx := core_fst
    have hhist := core_snd
    have hLen := core_comp hlenUFn hx
    have hLf := core_toFalseUnary hLen
    have hcand := core_append (core_append hhist (core_const [true]))
      (core_drop hLf (core_consBit_of hhist true))
    exact (core_iteBool (core_lenLt hhist hLen)
      (core_pair (core_const [false]) (core_pair hx hcand))
      (core_pair (core_const [true]) (core_pair hx hhist))).of_eq fun p => by
      dsimp only [nextQuery]
      simp [List.length_cons]
  have hD : InBM_P decideOut := by
    rw [inBM_P_iff_corePolyTimeFn]
    have hx := core_fst
    have hhist := core_snd
    have hLen := core_comp hlenUFn hx
    exact (core_headBool (core_drop hhist hLen)).of_eq fun p => by
      dsimp only [decideOut]
      simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
  refine ⟨Nat.log2 (cRM + 1) + dRM + 5, O, hO_np, budget, nextQuery, decideOut, hB, hQ, hD,
    fun x => ?_, fun x => ?_⟩
  · simp only [budget, lenUFn, List.length_cons, List.length_replicate]
    have h1 := unaryLog2_le_log2_succ (rUFn x).length
    have h2 : Nat.log2 (rUFn x).length ≤ Nat.log2 (cRM * (x.length + 1) ^ dRM) := by
      have hrm := hRMbd x.length
      by_cases ha : (rUFn x).length = 0
      · rw [ha]; exact Nat.zero_le _
      · by_cases hb : cRM * (x.length + 1) ^ dRM = 0
        · dsimp only [KPTCircuitProtocol.roundCount] at hrm; dsimp only [rUFn] at ha; omega
        · by_contra hlt
          have hgt : Nat.log2 (cRM * (x.length + 1) ^ dRM) < Nat.log2 (rUFn x).length :=
            Nat.lt_of_not_ge hlt
          have h2a := Nat.log2_self_le ha
          have h2b := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
          have h2c : 2 ^ (Nat.log2 (cRM * (x.length + 1) ^ dRM) + 1) ≤ 2 ^ Nat.log2 (rUFn x).length :=
            Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt
          dsimp only [KPTCircuitProtocol.roundCount] at hrm
          dsimp only [rUFn] at h2a h2c; omega
    have h3 := nat_log2_poly_upper cRM dRM x.length
    omega
  · -- Prove that the first `L` oracle answers equal `msbBitsFixed L iStar`,
    -- and the `(L + 1)`-st oracle answer equals `L x`!
    obtain ⟨iStar, hiLt, hiReach, hiMax⟩ := exists_maxReachableRound P (M x.length)
    set Llen := (lenUFn x).length
    have hLlen : Llen = unaryLog2 (rUFn x).length := by simp [Llen, lenUFn]
    have hiPow : iStar < 2 ^ Llen := by
      rw [hLlen]
      exact Nat.lt_trans hiLt (lt_two_pow_unaryLog2 (rUFn x).length)
    have hprefix : ∀ s ≤ Llen,
        runAdaptiveOracle nextQuery O x s = (msbBitsFixed Llen iStar).take s := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
          have ih' := ih (Nat.le_of_lt hs)
          simp only [runAdaptiveOracle, ih']
          have htakeLen : ((msbBitsFixed Llen iStar).take s).length = s := by
            rw [List.length_take, msbBitsFixed_length]; omega
          have hqEq : nextQuery (pairWord x ((msbBitsFixed Llen iStar).take s)) =
              pairWord [false] (pairWord x ((msbBitsFixed Llen iStar).take s ++ [true] ++
                List.replicate (Llen - 1 - s) false)) := by
            have hsub : (lenUFn x).length - (s + 1) = Llen - 1 - s := by dsimp only [Llen]; omega
            simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, htakeLen,
              show s < (lenUFn x).length from hs, ↓reduceIte, List.drop_replicate, hsub]
          rw [hqEq]
          have hOstep : O (pairWord [false] (pairWord x
              ((msbBitsFixed Llen iStar).take s ++ [true] ++ List.replicate (Llen - 1 - s) false))) =
              (msbBitsFixed Llen iStar).getD s false := by
            simp only [O, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr
            rw [decide_eq_true_eq, ← msbBitsFixed_threshold_le_iff hiPow hs]
            constructor
            · rintro ⟨_, hreach⟩
              by_contra hgt
              have hlt : iStar < msbBitsToNat _ := Nat.lt_of_not_ge hgt
              exact hiMax (reachableRound_mono P (Nat.succ_le_of_lt hlt) hreach)
            · intro hle
              exact ⟨Nat.lt_of_le_of_lt hle hiLt, reachableRound_mono P hle hiReach⟩
          rw [hOstep]
          have hltW : s < (msbBitsFixed Llen iStar).length := by rw [msbBitsFixed_length]; exact hs
          rw [List.take_succ_eq_append_getElem hltW]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltW]
    have hfull := hprefix Llen (Nat.le_refl Llen)
    have htakeAll : (msbBitsFixed Llen iStar).take Llen = msbBitsFixed Llen iStar :=
      List.take_of_length_le (by rw [msbBitsFixed_length])
    rw [htakeAll] at hfull
    have hBud : (budget x).length = Llen + 1 := by simp [budget, Llen]
    simp only [decideOut, sndWord_pairWord, fstWord_pairWord, hBud, runAdaptiveOracle, hfull]
    have hbitLast : (msbBitsFixed Llen iStar ++
        [O (nextQuery (pairWord x (msbBitsFixed Llen iStar)))]).getD Llen false =
        O (nextQuery (pairWord x (msbBitsFixed Llen iStar))) := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [msbBitsFixed_length]), msbBitsFixed_length,
        Nat.sub_self]
      rfl
    rw [hbitLast]
    have hqLast : nextQuery (pairWord x (msbBitsFixed Llen iStar)) =
        pairWord [true] (pairWord x (msbBitsFixed Llen iStar)) := by
      simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, msbBitsFixed_length,
        show ¬ Llen < (lenUFn x).length from Nat.lt_irrefl Llen, ↓reduceIte]
    rw [hqLast]
    simp only [O, fstWord_pairWord, sndWord_pairWord, beq_iff_eq, List.cons.injEq,
      Bool.true_eq_false, and_true, ↓reduceIte]
    have htEq : tCap x (msbBitsFixed Llen iStar) = iStar := by
      dsimp only [tCap]
      rw [msbBitsToNat_msbBitsFixed Llen iStar hiPow]
      exact Nat.min_eq_left (Nat.le_of_lt hiLt)
    apply Bool.eq_iff_iff.mpr
    rw [hLspec x, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, hco⟩
      rcases hiReach with ⟨ps, hlen, hval⟩
      exact ⟨u, ps, hu, by rw [htEq]; exact hlen, hval, evalFormulaOk_false_of_coSat hco _⟩
    · rintro ⟨u, ps, hu, hlen, hval, hfail⟩
      rw [htEq] at hlen
      have hsound := maxReachableRound_sound P hiMax hlen hval
      exact ⟨u, hu, (soundWitnessCircuit_decides_coSat hsound (hΦlen x u hu)).mpr hfail⟩

/-- **Flagship Theorem 2a (`S¹_2` `O(log n)`-Round `KPT` Collapse — Cook–Krajíček 2007, Thm. 4.1):**
Any `O(log n)`-round `KPTCircuitProtocol` collapses `coNP ⊆ NP / O(log n)` (with a polynomially
bounded `O(log n)`-advice proof system) and collapses the **entire Polynomial Hierarchy to
`P^{NP[log n]}` (`Θ^p_2`)**: `PH = Σ^p_2 = Π^p_2 = P^{NP[log n]}`. -/
theorem s12_logRound_kpt_collapses_PH_to_PNPLog {c : Nat}
    (P : KPTCircuitProtocol (fun n => c * (Nat.log2 (n + 1) + 1))) :
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L) ∧
    (∃ c' : Nat, ∃ S : AdviceProofSystem (fun n => c' * (Nat.log2 (n + 1) + 1)), S.PolyBounded) ∧
    (∀ L : Word → Bool, InBM_PH L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_PiP 2 L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) := by
  have hlog_le : ∀ n : Nat, Nat.log2 (n + 1) + 1 ≤ n + 1 := by
    intro n
    have hsub : Nat.log2 (n + 1) ≤ n := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
          match n with
          | 0 => decide
          | 1 => decide
          | m + 2 =>
              have hge : 2 ≤ m + 2 + 1 := by omega
              rw [Nat.log2_def]; simp only [hge, ↓reduceIte]
              have hq : 1 ≤ (m + 2 + 1) / 2 := by omega
              have hih := ih ((m + 2 + 1) / 2 - 1) (by omega)
              rw [Nat.sub_add_cancel hq] at hih; omega
    omega
  have hpoly : ∀ n : Nat, P.roundCount n ≤ c * (n + 1) ^ 1 := fun n => by
    rw [Nat.pow_one]
    exact Nat.le_trans (P.rounds_le n) (Nat.mul_le_mul_left c (hlog_le n))
  have hAdv := logRound_kpt_implies_log_advice_collapse P
  have hCol := ph_collapse_to_class_of_sigmaP2_subset (𝒞 := InBM_PNPLog)
    (fun _ h => inBM_PNPLog_compl h)
    (fun _ h => inBM_PNP_subset_inBM_SigmaP2 (inBM_PNPLog_subset_inBM_PNP h))
    (fun _ h => polyRound_kpt_collapses_sigmaP2_to_PNPLog P hpoly h)
  exact ⟨hAdv.2.2.1, hAdv.2.2.2, hCol.1, hCol.2.1, hCol.2.2.1, hCol.2.2.2⟩

/-- **Strengthened `poly(n)`-Round `KPT` Collapse:** Even a `poly(n)`-round `KPTCircuitProtocol`
collapses `coNP ⊆ NP / O(log n)` and **`PH = Σ^p_2 = Π^p_2 = P^{NP[log n]}`**. -/
theorem polyRound_kpt_collapses_PH_to_PNPLog {c d : Nat}
    (P : KPTCircuitProtocol (fun n => c * (n + 1) ^ d)) :
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L) ∧
    (∃ c' : Nat, ∃ S : AdviceProofSystem (fun n => c' * (Nat.log2 (n + 1) + 1)), S.PolyBounded) ∧
    (∀ L : Word → Bool, InBM_PH L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_PiP 2 L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) := by
  have hAdv := polyRound_kpt_implies_log_advice_collapse P
  have hCol := ph_collapse_to_class_of_sigmaP2_subset (𝒞 := InBM_PNPLog)
    (fun _ h => inBM_PNPLog_compl h)
    (fun _ h => inBM_PNP_subset_inBM_SigmaP2 (inBM_PNPLog_subset_inBM_PNP h))
    (fun _ h => polyRound_kpt_collapses_sigmaP2_to_PNPLog P (fun n => P.rounds_le n) h)
  exact ⟨hAdv.2.1, hAdv.2.2, hCol.1, hCol.2.1, hCol.2.2.1, hCol.2.2.2⟩

/-- **Unified `OracleCircuitFinder` Advice & `Σ^p_2` Collapse Engine:**
1. Any `OracleCircuitFinder O q` gives `InPWithAdvice q coSatWord` (the `≤ q(n)`-bit oracle answer
   history reconstructs the sound witness circuit in `P`!).
2. For any `L ∈ InBM_SigmaP 2` with uniform-length reduction polynomial `M(n) = C * (sigmaP2PadBaseLen d₀ n + 1)^d`,
   `L` is decided in `InBM_PNPBounded (fun n => q (M n) + 1)`. -/
theorem oracleCircuitFinder_implies_advice_and_sigmaP2 {O : Word → Bool} {q : Nat → Nat}
    (F : OracleCircuitFinder O q) :
    InPWithAdvice q coSatWord ∧
    InNPWithAdvice q coSatWord ∧
    (∃ S : AdviceProofSystem q, S.PolyBounded) ∧
    (∀ {L : Word → Bool}, InBM_SigmaP 2 L →
      ∃ (d₀ C d : Nat),
        InBM_PNPBounded (fun n => q (C * (sigmaP2PadBaseLen d₀ n + 1) ^ d) + 1) L) := by
  have hev := (corePolyTimeFn_iff_bmPolyTimeFn F.evalWit).mpr F.evalWit_fp
  have hbd := (corePolyTimeFn_iff_bmPolyTimeFn F.budget).mpr F.budget_fp
  have hnq := (corePolyTimeFn_iff_bmPolyTimeFn F.nextQuery).mpr F.nextQuery_fp
  have hbc := (corePolyTimeFn_iff_bmPolyTimeFn F.buildCircuit).mpr F.buildCircuit_fp
  -- Part 1: `InPWithAdvice q coSatWord` using the `≤ q n`-bit oracle history as advice!
  let adv (n : Nat) : Word :=
    let u := List.replicate n true
    runAdaptiveOracle F.nextQuery O u (F.budget u).length
  have hadv_len (n : Nat) : (adv n).length ≤ q n := by
    simp only [adv, runAdaptiveOracle_length]; exact F.budget_le n
  let decV : Word → Bool := fun p =>
    let φ := fstWord p
    let hist := sndWord p
    let W := F.buildCircuit (pairWord (List.replicate φ.length true) hist)
    !evalFormulaOk φ (F.evalWit (pairWord W φ))
  have hdecV : InBM_P decV := by
    rw [inBM_P_iff_corePolyTimeFn]
    have hφ := core_fst
    have hhist := core_snd
    have hW := core_comp hbc (core_pair (core_toUnary hφ) hhist)
    exact (core_notBool (core_evalFormulaOk hφ (core_comp hev (core_pair hW hφ)))).of_eq fun _ => rfl
  have hPAdv : InPWithAdvice q coSatWord := by
    refine ⟨decV, adv, hdecV, hadv_len, fun φ => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decV, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true']
    exact soundWitnessCircuit_decides_coSat (F.sound φ.length) rfl
  have hNPAdv : InNPWithAdvice q coSatWord := inPWithAdvice_implies_inNPWithAdvice hPAdv
  refine ⟨hPAdv, hNPAdv,
    (coSatWord_inNPWithAdvice_iff_exists_polyBounded_adviceProofSystem q).mp hNPAdv, ?_⟩
  -- Part 2: `L ∈ InBM_SigmaP 2 → InBM_PNPBounded (fun n => q (M n) + 1) L`.
  intro L hL
  obtain ⟨d₀, C, d, Φ, hΦ, hΦlen, hLspec⟩ := sigmaP2_uniform_coSat_form hL
  have hΦc := (corePolyTimeFn_iff_bmPolyTimeFn Φ).mpr hΦ
  let M (n : Nat) : Nat := C * (sigmaP2PadBaseLen d₀ n + 1) ^ d
  have hMFn : CorePolyTimeFn (fun x : Word => List.replicate (M x.length) true) :=
    (BogdanovTrevisanAMDerandCore.core_polyUnary C d
      (core_sigmaP2PadBaseLen d₀ core_id)).of_eq fun x => by
      simp only [M, List.length_replicate]
  -- Tagged `NP` oracle `Otag`:
  -- `[false]` on `z` delegates directly to `O z`;
  -- `[true]` on `pairWord x W` checks `∃ u (|u| ≤ (|x|+2)^d₀), !evalFormulaOk (Φ(x,u)) (F.evalWit(W, Φ(x,u)))`.
  let O2 : Word → Bool := fun qz =>
    (fstWord qz == [true]) &&
      decide (∃ u : Word, u.length ≤ ((fstWord (sndWord qz)).length + 2) ^ d₀ ∧
        evalFormulaOk (Φ (pairWord (fstWord (sndWord qz)) u))
          (F.evalWit (pairWord (sndWord (sndWord qz)) (Φ (pairWord (fstWord (sndWord qz)) u)))) =
          false)
  have hO2_np : InBM_SigmaP 1 O2 := by
    let R2 : Word → Bool := fun pkt =>
      let qz := fstWord pkt
      let u := sndWord pkt
      let x := fstWord (sndWord qz)
      let W := sndWord (sndWord qz)
      let φ := Φ (pairWord x u)
      (fstWord qz == [true]) &&
      decide (u.length ≤ (x.length + 2) ^ d₀) &&
      !evalFormulaOk φ (F.evalWit (pairWord W φ))
    have hR2 : InBM_P R2 := by
      rw [inBM_P_iff_corePolyTimeFn]
      have hqz := core_fst
      have hu := core_snd
      have hx := core_fst_of (core_snd_of hqz)
      have hW := core_snd_of (core_snd_of hqz)
      have htag := core_eq (core_fst_of hqz) (core_const [true])
      have huLen : CorePolyTimeFn (fun pkt =>
          [decide ((sndWord pkt).length ≤ ((fstWord (sndWord (fstWord pkt))).length + 2) ^ d₀)]) :=
        (core_lenLe hu (core_polyPlusTwoUnary hx d₀)).of_eq fun pkt => by
          simp [List.length_replicate]
      have hφ := core_comp hΦc (core_pair hx hu)
      have hok := core_evalFormulaOk hφ (core_comp hev (core_pair hW hφ))
      exact (core_andBool (core_andBool htag huLen) (core_notBool hok)).of_eq fun _ => rfl
    refine ⟨fun _ => d₀, R2, hR2, fun qz => ?_⟩
    show O2 qz = true ↔ ∃ u : Word, u.length ≤ (qz.length + 2) ^ d₀ ∧ R2 (pairWord qz u) = true
    simp only [O2, R2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Bool.not_eq_true']
    have hxLe : (fstWord (sndWord qz)).length ≤ qz.length :=
      Nat.le_trans (fstWord_length_le (sndWord qz)) (sndWord_length_le qz)
    constructor
    · rintro ⟨htag, u, hu, hfail⟩
      exact ⟨u, Nat.le_trans hu (Nat.pow_le_pow_left (by omega) d₀), ⟨htag, hu⟩, hfail⟩
    · rintro ⟨u, _, ⟨htag, hu⟩, hfail⟩
      exact ⟨htag, u, hu, hfail⟩
  let O1 : Word → Bool := fun qz => (fstWord qz == [false]) && O (sndWord qz)
  have hO1_np : InBM_SigmaP 1 O1 := by
    have htag : InBM_P (fun qz : Word => fstWord qz == [false]) :=
      (inBM_P_iff_corePolyTimeFn _).mpr (core_eq core_fst (core_const [false]))
    exact inBM_Alt_and (inBM_P_to_alt true 1 htag)
      (inBM_Alt_precomp F.oracle_np ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_snd))
  let Otag : Word → Bool := fun qz => O1 qz || O2 qz
  have hOtag_np : InBM_SigmaP 1 Otag := inBM_Alt_or hO1_np hO2_np
  -- Run `t = |(F.budget 1^{M(|x|)})|` adaptive queries to `O` (tag `[false]`), then 1 query to `O2` (`[true]`).
  let budF (x : Word) : Word := F.budget (List.replicate (M x.length) true)
  have hbudF : CorePolyTimeFn budF := core_comp hbd hMFn
  let budget (x : Word) : Word := true :: budF x
  let nextQuery (p : Word) : Word :=
    let x := fstWord p
    let hist := sndWord p
    let uM := List.replicate (M x.length) true
    if hist.length < (budF x).length then
      pairWord [false] (F.nextQuery (pairWord uM hist))
    else
      pairWord [true] (pairWord x (F.buildCircuit (pairWord uM hist)))
  let decideOut (p : Word) : Bool :=
    (sndWord p).getD (budF (fstWord p)).length false
  have hB : InBM_FP budget := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_consBit_of hbudF true)
  have hQ : InBM_FP nextQuery := by
    refine (corePolyTimeFn_iff_bmPolyTimeFn nextQuery).mp ?_
    have hx := core_fst
    have hhist := core_snd
    have huM := core_comp hMFn hx
    have hbf := core_comp hbudF hx
    exact (core_iteBool (core_lenLt hhist hbf)
      (core_pair (core_const [false]) (core_comp hnq (core_pair huM hhist)))
      (core_pair (core_const [true])
        (core_pair hx (core_comp hbc (core_pair huM hhist))))).of_eq fun p => by
      dsimp only [nextQuery]; simp
  have hD : InBM_P decideOut := by
    rw [inBM_P_iff_corePolyTimeFn]
    exact (core_headBool (core_drop core_snd (core_comp hbudF core_fst))).of_eq fun p => by
      dsimp only [decideOut]
      simp only [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
  refine ⟨d₀, C, d, Otag, hOtag_np, budget, nextQuery, decideOut, hB, hQ, hD,
    fun x => ?_, fun x => ?_⟩
  · simp only [budget, budF, List.length_cons]
    have := F.budget_le (M x.length); dsimp only [M] at this ⊢; omega
  · set uM := List.replicate (M x.length) true
    set t := (budF x).length
    have hpre : ∀ s ≤ t,
        runAdaptiveOracle nextQuery Otag x s = runAdaptiveOracle F.nextQuery O uM s := by
      intro s hs
      induction s with
      | zero => rfl
      | succ s ih =>
          have ih' := ih (Nat.le_of_lt hs)
          simp only [runAdaptiveOracle, ih']
          have hq1 : nextQuery (pairWord x (runAdaptiveOracle F.nextQuery O uM s)) =
              pairWord [false] (F.nextQuery (pairWord uM (runAdaptiveOracle F.nextQuery O uM s))) := by
            simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, runAdaptiveOracle_length,
              show s < (budF x).length from hs, ↓reduceIte, uM]
          rw [hq1]
          simp only [Otag, O1, O2, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
            Bool.true_and, show ([false] == [true]) = false from rfl,
            Bool.false_and, Bool.or_false]
    have hfull := hpre t (Nat.le_refl t)
    have hBud : (budget x).length = t + 1 := by simp [budget, t]
    simp only [decideOut, sndWord_pairWord, fstWord_pairWord, hBud, runAdaptiveOracle, hfull]
    have hlast : (runAdaptiveOracle F.nextQuery O uM t ++
        [Otag (nextQuery (pairWord x (runAdaptiveOracle F.nextQuery O uM t)))]).getD t false =
        Otag (nextQuery (pairWord x (runAdaptiveOracle F.nextQuery O uM t))) := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [runAdaptiveOracle_length]), runAdaptiveOracle_length,
        Nat.sub_self]
      rfl
    rw [hlast]
    have hqLast : nextQuery (pairWord x (runAdaptiveOracle F.nextQuery O uM t)) =
        pairWord [true] (pairWord x
          (F.buildCircuit (pairWord uM (runAdaptiveOracle F.nextQuery O uM t)))) := by
      simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, runAdaptiveOracle_length,
        show ¬ t < (budF x).length from Nat.lt_irrefl t, ↓reduceIte, uM]
    rw [hqLast]
    simp only [Otag, O1, O2, fstWord_pairWord, sndWord_pairWord,
      show ([true] == [false]) = false from rfl, Bool.false_and, Bool.false_or,
      beq_self_eq_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [hLspec x, decide_eq_true_eq]
    have hsound := F.sound (M x.length)
    refine exists_congr fun u => and_congr_right fun hu => ?_
    exact soundWitnessCircuit_decides_coSat hsound (hΦlen x u hu)

/-- **Flagship Theorem 2b (`S¹_2` `FP^{NP[log n]}` Oracle Circuit-Finder Collapse — Cook–Krajíček 2007, Thm. 4.1):**
If an `OracleCircuitFinder O (O(log n))` witnesses `SAT` witness-circuits (`S¹_2` witnessing),
then:
1. `coSatWord ∈ P / O(log n) ⊆ NP / O(log n)`, `coNP ⊆ NP / O(log n)`, and there exists a
   polynomially bounded `O(log n)`-advice proof system, and
2. The **entire Polynomial Hierarchy collapses to `P^{NP[log n]}` (`Θ^p_2`)**:
   `PH = Σ^p_2 = Π^p_2 = P^{NP[log n]}`. -/
theorem s12_oracleFinder_collapses_PH_to_PNPLog {O : Word → Bool} {c : Nat}
    (F : OracleCircuitFinder O (fun n => c * (Nat.log2 (n + 1) + 1))) :
    InPWithAdvice (fun n => c * (Nat.log2 (n + 1) + 1)) coSatWord ∧
    (∀ L : Word → Bool, InBM_PiP 1 L → InNPWithLogAdvice L) ∧
    (∃ S : AdviceProofSystem (fun n => c * (Nat.log2 (n + 1) + 1)), S.PolyBounded) ∧
    (∀ L : Word → Bool, InBM_PH L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_PiP 2 L ↔ InBM_PNPLog L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) := by
  obtain ⟨hPAdv, hNPAdv, hPS, hSig2⟩ := oracleCircuitFinder_implies_advice_and_sigmaP2 F
  have hSup : ∀ L : Word → Bool, InBM_SigmaP 2 L → InBM_PNPLog L := fun L hL => by
    obtain ⟨d₀, C, d, hBnd⟩ := hSig2 hL
    obtain ⟨cM, dM, hMbd⟩ := sigmaP2_targetLen_poly_bound d₀ C d
    refine ⟨c * (Nat.log2 (cM + 2) + dM + 5) + 1, inBM_PNPBounded_mono (fun n => ?_) hBnd⟩
    have h1 : C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1 ≤ (cM + 1) * (n + 1) ^ dM := by
      have hp : 1 ≤ (n + 1) ^ dM := Nat.one_le_pow dM (n + 1) (Nat.succ_pos _)
      have hm := hMbd n
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlogM : Nat.log2 (C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1) ≤
        Nat.log2 ((cM + 1) * (n + 1) ^ dM) := by
      by_cases ha : C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1 = 0
      · omega
      · by_cases hb : (cM + 1) * (n + 1) ^ dM = 0
        · omega
        · by_contra hlt
          have hgt := Nat.lt_of_not_ge hlt
          have h2a := Nat.log2_self_le ha
          have h2b := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
          have h2c : 2 ^ (Nat.log2 ((cM + 1) * (n + 1) ^ dM) + 1) ≤
              2 ^ Nat.log2 (C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1) :=
            Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt
          omega
    have hup := nat_log2_poly_upper (cM + 1) dM n
    have hcm : cM + 1 + 1 = cM + 2 := by omega
    rw [hcm] at hup
    have hpos : 1 ≤ Nat.log2 (n + 1) + 1 := Nat.succ_pos _
    have hc1 : c * (Nat.log2 (C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1) + 1) ≤
        c * ((Nat.log2 (cM + 2) + dM + 5) * (Nat.log2 (n + 1) + 1)) := by
      apply Nat.mul_le_mul_left c
      omega
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hCol := ph_collapse_to_class_of_sigmaP2_subset (𝒞 := InBM_PNPLog)
    (fun _ h => inBM_PNPLog_compl h)
    (fun _ h => inBM_PNP_subset_inBM_SigmaP2 (inBM_PNPLog_subset_inBM_PNP h))
    hSup
  exact ⟨hPAdv, coSatWord_inNPWithLogAdvice_implies_coNP ⟨c, hNPAdv⟩, hPS,
    hCol.1, hCol.2.1, hCol.2.2.1, hCol.2.2.2⟩

/-! ## Section 4: `S²_2` Collapse to `P^{NP}` & Contrapositive Unprovability Theorems -/

/-- **Flagship Theorem 3 (`S²_2` `FP^{NP}` Collapse — Cook–Krajíček 2007, Thm. 5.1):**
If a polynomial-query `OracleCircuitFinder O (poly)` witnesses `SAT` witness-circuits (`S²_2`
witnessing of `NP ⊆ P/poly`), then the **entire Polynomial Hierarchy collapses to `P^{NP}`
(`Δ^p_2`)**: `PH = Σ^p_2 = Π^p_2 = P^{NP}` (sharpening Karp–Lipton's `Σ^p_2 = Π^p_2`!). -/
theorem s22_oracleFinder_collapses_PH_to_PNP {O : Word → Bool} {c k : Nat}
    (F : OracleCircuitFinder O (fun n => c * (n + 1) ^ k)) :
    (∀ L : Word → Bool, InBM_PH L ↔ InBM_PNP L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PNP L) ∧
    (∀ L : Word → Bool, InBM_PiP 2 L ↔ InBM_PNP L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) := by
  obtain ⟨_, _, _, hSig2⟩ := oracleCircuitFinder_implies_advice_and_sigmaP2 F
  have hSup : ∀ L : Word → Bool, InBM_SigmaP 2 L → InBM_PNP L := fun L hL => by
    obtain ⟨d₀, C, d, hBnd⟩ := hSig2 hL
    obtain ⟨cM, dM, hMbd⟩ := sigmaP2_targetLen_poly_bound d₀ C d
    refine ⟨c * (cM + 1) ^ k + 1, dM * k, inBM_PNPBounded_mono (fun n => ?_) hBnd⟩
    have h1 : 1 ≤ (n + 1) ^ dM := Nat.one_le_pow dM (n + 1) (Nat.succ_pos _)
    have h1k : 1 ≤ (n + 1) ^ (dM * k) := Nat.one_le_pow (dM * k) (n + 1) (Nat.succ_pos _)
    have hsum : C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1 ≤ (cM + 1) * (n + 1) ^ dM := by
      have hm := hMbd n; rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : c * (C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1) ^ k ≤
        c * (cM + 1) ^ k * (n + 1) ^ (dM * k) := by
      calc c * (C * (sigmaP2PadBaseLen d₀ n + 1) ^ d + 1) ^ k
          ≤ c * ((cM + 1) * (n + 1) ^ dM) ^ k :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsum k)
        _ = c * (cM + 1) ^ k * (n + 1) ^ (dM * k) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact ph_collapse_to_class_of_sigmaP2_subset (𝒞 := InBM_PNP)
    (fun _ h => inBM_PNP_compl h)
    (fun _ h => inBM_PNP_subset_inBM_SigmaP2 h)
    hSup

/-- **Contrapositive 1 (`PH ≠ BH ⇒ PV ⊬ NP ⊆ P/poly`):** If `PH` does not collapse to the Boolean
Hierarchy `BH`, then for every constant `k`, no `k`-round `KPTCircuitProtocol` can witness
`SAT` witness-circuits. -/
theorem ph_ne_BH_implies_no_pv_kpt_circuit_protocol
    (hSep : ∃ L : Word → Bool, InBM_PH L ∧ ¬ InBM_BH L) (k : Nat) :
    IsEmpty (KPTCircuitProtocol (fun _ => k)) := by
  refine ⟨fun P => ?_⟩
  rcases hSep with ⟨L, hPH, hNotBH⟩
  exact hNotBH ((pv_kpt_collapses_PH_to_BH P).2.2.1 L |>.mp hPH)

/-- **Contrapositive 1b (`coNP ⊈ NP / O(1) ⇒ PV ⊬ NP ⊆ P/poly`):** If `coNP` is not contained in
`NP / O(1)`, then no `k`-round `KPTCircuitProtocol` exists for any `k`. -/
theorem coNP_not_in_NPConst_implies_no_pv_kpt_circuit_protocol
    (hSep : ∃ L : Word → Bool, InBM_PiP 1 L ∧ ¬ InNPWithConstAdvice L) (k : Nat) :
    IsEmpty (KPTCircuitProtocol (fun _ => k)) := by
  refine ⟨fun P => ?_⟩
  rcases hSep with ⟨L, hPi1, hNot⟩
  exact hNot ((pv_kpt_collapses_PH_to_BH P).1 L hPi1)

/-- **Contrapositive 2a (`PH ≠ P^{NP[log n]} ⇒ S¹_2 ⊬ NP ⊆ P/poly` via `KPT`):** If `PH` does
not collapse to `P^{NP[log n]}`, then neither an `O(log n)`-round nor a `poly(n)`-round
`KPTCircuitProtocol` exists. -/
theorem ph_ne_PNPLog_implies_no_kpt_circuit_protocol
    (hSep : ∃ L : Word → Bool, InBM_PH L ∧ ¬ InBM_PNPLog L) :
    (∀ c : Nat, IsEmpty (KPTCircuitProtocol (fun n => c * (Nat.log2 (n + 1) + 1)))) ∧
    (∀ c d : Nat, IsEmpty (KPTCircuitProtocol (fun n => c * (n + 1) ^ d))) := by
  rcases hSep with ⟨L, hPH, hNot⟩
  exact ⟨fun c => ⟨fun P => hNot ((s12_logRound_kpt_collapses_PH_to_PNPLog P).2.2.1 L |>.mp hPH)⟩,
    fun c d => ⟨fun P => hNot ((polyRound_kpt_collapses_PH_to_PNPLog P).2.2.1 L |>.mp hPH)⟩⟩

/-- **Contrapositive 2b (`PH ≠ P^{NP[log n]} ⇒ S¹_2 ⊬ NP ⊆ P/poly` via `FP^{NP[log n]}`):** If
`PH` does not collapse to `P^{NP[log n]}`, then no `O(log n)`-query `OracleCircuitFinder` exists
for any `NP` oracle `O`. -/
theorem ph_ne_PNPLog_implies_no_s12_oracleFinder
    (hSep : ∃ L : Word → Bool, InBM_PH L ∧ ¬ InBM_PNPLog L)
    (O : Word → Bool) (c : Nat) :
    IsEmpty (OracleCircuitFinder O (fun n => c * (Nat.log2 (n + 1) + 1))) := by
  refine ⟨fun F => ?_⟩
  rcases hSep with ⟨L, hPH, hNot⟩
  exact hNot ((s12_oracleFinder_collapses_PH_to_PNPLog F).2.2.2.1 L |>.mp hPH)

/-- **Contrapositive 3 (`PH ≠ P^{NP} ⇒ S²_2 ⊬ NP ⊆ P/poly`):** If `PH` does not collapse to
`P^{NP}` (`Δ^p_2`), then no polynomial-query `OracleCircuitFinder` exists for any `NP` oracle `O`. -/
theorem ph_ne_PNP_implies_no_s22_oracleFinder
    (hSep : ∃ L : Word → Bool, InBM_PH L ∧ ¬ InBM_PNP L)
    (O : Word → Bool) (c k : Nat) :
    IsEmpty (OracleCircuitFinder O (fun n => c * (n + 1) ^ k)) := by
  refine ⟨fun F => ?_⟩
  rcases hSep with ⟨L, hPH, hNot⟩
  exact hNot ((s22_oracleFinder_collapses_PH_to_PNP F).1 L |>.mp hPH)

/-- **Contrapositive 4 (`PH` Proper ⇒ All Three Bounded-Arithmetic Witnessing Obstructions):**
If `PH` does not collapse to `Σ^p_2` (e.g., `PH` is infinite), then `PH ≠ BH`, `PH ≠ P^{NP[log n]}`,
and `PH ≠ P^{NP}`, ruling out all three witnessing tiers simultaneously! -/
theorem ph_not_in_sigmaP2_rules_out_all_three_tiers
    (hSep : ∃ L : Word → Bool, InBM_PH L ∧ ¬ InBM_SigmaP 2 L) :
    (∀ k : Nat, IsEmpty (KPTCircuitProtocol (fun _ => k))) ∧
    (∀ c d : Nat, IsEmpty (KPTCircuitProtocol (fun n => c * (n + 1) ^ d))) ∧
    (∀ (O : Word → Bool) (c : Nat),
      IsEmpty (OracleCircuitFinder O (fun n => c * (Nat.log2 (n + 1) + 1)))) ∧
    (∀ (O : Word → Bool) (c k : Nat),
      IsEmpty (OracleCircuitFinder O (fun n => c * (n + 1) ^ k))) := by
  rcases hSep with ⟨L, hPH, hNotS2⟩
  have hNotPNP : ¬ InBM_PNP L := fun h => hNotS2 (inBM_PNP_subset_inBM_SigmaP2 h)
  have hNotLog : ¬ InBM_PNPLog L := fun h => hNotPNP (inBM_PNPLog_subset_inBM_PNP h)
  have hNotBH : ¬ InBM_BH L := fun h => hNotLog (inBM_BH_subset_inBM_PNPLog h)
  exact ⟨ph_ne_BH_implies_no_pv_kpt_circuit_protocol ⟨L, hPH, hNotBH⟩,
    (ph_ne_PNPLog_implies_no_kpt_circuit_protocol ⟨L, hPH, hNotLog⟩).2,
    ph_ne_PNPLog_implies_no_s12_oracleFinder ⟨L, hPH, hNotLog⟩,
    ph_ne_PNP_implies_no_s22_oracleFinder ⟨L, hPH, hNotPNP⟩⟩

end PNP.CookKrajicekPHCollapses
