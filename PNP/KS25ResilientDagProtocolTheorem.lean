/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS25CircuitDagBridgeCore
import PNP.KS25DagTrimmingCore
import PNP.KS25DagTrimmingAndB2BinarizationCore
import PNP.KS25ConfidencePotentialCore
import PNP.KS25ConfidenceAndSimulationCore
import PNP.KS25TraceAndIntervalCore
import PNP.KS25BackIntervalAnalysisCore
import Mathlib.Tactic.Linarith

/-!
# KS '25 Main Theorems: Short-Circuit Resilient DAG Protocols (`Theorem 3.7`) & `NC` Circuits (`Theorem 3.6`)

This module completes the end-to-end mechanization of Yael Tauman Kalai and Raghuvansh R. Saxena,
*Polynomial Size, Short-Circuit Resilient Circuits for `NC`* (*ITCS 2025*, LIPIcs Vol. 325, Art. 90,
pp. 90:1–90:18, `https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`,
`https://eccc.weizmann.ac.il/report/2025/013/`), uniting Sections 3–4 and Appendix A into:

1. **Simulation Resilience (`simProtocol_rectangularCorrectDespiteTheta`):**
   Combines `Lemma 4.11` (output-sink correctness), `Lemma 4.12` (rewind-exhaustion emptiness),
   and `Lemma 4.6` (`cnf < ∇` on non-output layers) to prove that `simProtocol N` solves `S` with
   rectangular correctness despite `Ξ_{ksTheta B c}(simProtocol N)`.
2. **Closed-Form `s^{O(c log c)}` Polynomial Size Bound & `Theorem 3.7` (`ks25_theorem_3_7`):**
   Composes `normalizeDagProtocol` (`[KS25-BASEB-NORM]`) with `simProtocol` to transform any
   `DagProtocol` `P₀` of size `s` and depth `< (Nat.log 2 s)^(c₀ - 1)` (`c₀ ≥ 2`) into a
   `Ξ_Θ`-resilient `DagProtocol` `P'` with `1 ≤ Θ`, `depth(P') ≤ 150 * (c₀ + 2) * Θ`,
   `maxOutDeg(P') ≤ max 1 P₀.maxOutDeg + 1`, and explicit polynomial size bound
   `P'.size ≤ ksPolyPrefactor (c₀ + 2) * s ^ ksPolyExponent (c₀ + 2)` where
   `ksPolyExponent c = 6 * c + 7 + 3 * (c - 1) * (Nat.log 2 c + 1) = O(c log c)`.
3. **`[KS25-THM36-LOGS]` Counterexample & Repaired `Theorem 3.6` (`ks25_theorem_3_6`):**
   - Exhibits `ks36CounterCircuit : KSCircuit 1024 (Fin 8)` (`n = 1024, s = 8, d = 5, c₀ = 2`),
     refuting the literal unused-variable hypothesis `d < (log_2 n)^{c - 1} → d < (log_2 s)^{c - 1}`.
   - Proves **`ks25_theorem_3_6`** under `C₀.depth < (Nat.log 2 C₀.size)^(c₀ - 1)` by chaining
     `Theorem 3.4(1)` → `Theorem 3.7` → pre-`Theorem 3.5` out-degree-2 binarization
     (`binarizeOutDeg3_spec`) → `Theorem 3.5` → fan-in-2 `B2Circuit` compilation and
     Kleitman–Leighton–Ma (`IsKLMThetaFault`) gate-fault resilience.
   - Proves the `n ≤ C₀.size` (all inputs referenced) corollary
     `ks25_theorem_3_6_all_inputs_referenced` and the native end-to-end unate `B2Circuit` theorem
     `ks25_theorem_3_6_b2circuit_klm`.

## References

- Yael Tauman Kalai and Raghuvansh R. Saxena (2025), *Polynomial Size, Short-Circuit Resilient
  Circuits for `NC`*, *ITCS 2025*, LIPIcs Vol. 325, Art. 90, pp. 90:1–90:18
  (`https://doi.org/10.4230/LIPIcs.ITCS.2025.90`; *ECCC* `TR25-013`).
- Daniel J. Kleitman, Frank Thomson Leighton, and Yuan Ma (1997), *On the design of reliable
  Boolean circuits that contain partially unreliable gates*, *J. Comput. Syst. Sci.* 55(3),
  pp. 385–401 (`https://doi.org/10.1006/jcss.1997.1531`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.KS25ResilientDagProtocolTheorem

open Classical
open PNP.NearMaxCircuitAndLinearBounds
open PNP.KS25CircuitDagBridgeCore
open PNP.KS25DagTrimmingCore
open PNP.KS25DagTrimmingAndB2BinarizationCore
open PNP.KS25ConfidencePotentialCore
open PNP.KS25ConfidenceAndSimulationCore
open PNP.KS25TraceAndIntervalCore
open PNP.KS25BackIntervalAnalysisCore

/-! ## Section 1: Simulation Resilience & `s^{O(c log c)}` Polynomial Size Bound (`Theorem 3.7`) -/

/-- Any directed chain in `P.withTheta Θ` is a directed chain in `P` (identical edge set). -/
theorem withTheta_isChain {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) :
    ∀ W : List V, (P.withTheta Θ).IsChain W → P.IsChain W
  | [], h => h
  | [_], h => h
  | _ :: v :: tl, ⟨huv, hrest⟩ => ⟨huv, withTheta_isChain P Θ (v :: tl) hrest⟩

/-- Reachability from the root in `P.withTheta Θ` implies reachability in `P`. -/
theorem withTheta_reaches {X Y O V : Type} [Fintype V] [DecidableEq V]
    (P : DagProtocol X Y O V) (Θ : Nat) {v : V}
    (h : (P.withTheta Θ).Reaches (P.withTheta Θ).rt v) :
    P.Reaches P.rt v := by
  obtain ⟨W, hne, hch, hhead, hlast⟩ := h
  exact ⟨W, hne, withTheta_isChain P Θ W hch, hhead, hlast⟩

/-- Full rectangular correctness of `simProtocol N` despite `Ξ_{ksTheta B c}(simProtocol N)`:
unites `ks25_lemma_4_11` (original output sinks), `ks25_lemma_4_12` (rewind-budget exhaustion),
and `ks25_lemma_4_6` (`cnf < ∇` on non-output layers). -/
theorem simProtocol_rectangularCorrectDespiteTheta {X Y O V : Type} [Fintype V] [DecidableEq V]
    {B c : Nat} (N : NormalizedDagProtocol X Y O V B c) {S : SearchProblem X Y O}
    (hrc : N.proto.RectangularCorrect S) :
    (simProtocol N).RectangularCorrectDespiteTheta S (ksTheta B c) := by
  intro v' o hv_out ⟨x, ξA⟩ ⟨y, ξB⟩ hmem
  change S x y o
  change simKind N v' = .out o at hv_out
  cases hkv : N.proto.kind v'.v with
  | out o₀ =>
      have ho_eq : o₀ = o := by
        unfold simKind at hv_out
        rw [hkv] at hv_out
        exact DagNodeKind.out.inj hv_out
      subst ho_eq
      exact ks25_lemma_4_11 N hrc hkv hmem
  | alice =>
      exfalso
      have hfail : ¬(v'.rewA.val < ksNabla B c ∧ v'.rewB.val < ksNabla B c ∧
          v'.cnf.val < ksNabla B c) := by
        intro hok
        unfold simKind at hv_out
        rw [hkv] at hv_out
        simp only [hok, ↓reduceIte] at hv_out
        exact nomatch hv_out
      have hreach_w := reaches_rt_of_rect_nonempty ((simProtocol N).withTheta (ksTheta B c)) v'
        ⟨((x, ξA), (y, ξB)), hmem⟩
      have hreach : (simProtocol N).Reaches (simProtocol N).rt v' :=
        withTheta_reaches (simProtocol N) (ksTheta B c) hreach_w
      have hd_lt_top : N.d v'.v < B ^ (c - 1) := by
        by_contra hge
        have hd_eq : N.d v'.v = B ^ (c - 1) := by have := N.d_le_top v'.v; omega
        have hout := (N.eq9_out v'.v).mpr hd_eq
        rw [hkv] at hout; exact nomatch hout
      have hcnf_lt : v'.cnf.val < ksNabla B c :=
        (ks25_lemma_4_6 N hreach).corollaries.2.2.2.2.2 hd_lt_top
      have hmax : max v'.rewA.val v'.rewB.val = ksNabla B c := by
        have hA := v'.rewA.isLt
        have hB := v'.rewB.isLt
        omega
      have hemp := ks25_lemma_4_12 N hmax
      change ((x, ξA), (y, ξB)) ∈ ((simProtocol N).withTheta (ksTheta B c)).rect v' at hmem
      rw [hemp] at hmem
      exact hmem
  | bob =>
      exfalso
      have hfail : ¬(v'.rewA.val < ksNabla B c ∧ v'.rewB.val < ksNabla B c ∧
          v'.cnf.val < ksNabla B c) := by
        intro hok
        unfold simKind at hv_out
        rw [hkv] at hv_out
        simp only [hok, ↓reduceIte] at hv_out
        exact nomatch hv_out
      have hreach_w := reaches_rt_of_rect_nonempty ((simProtocol N).withTheta (ksTheta B c)) v'
        ⟨((x, ξA), (y, ξB)), hmem⟩
      have hreach : (simProtocol N).Reaches (simProtocol N).rt v' :=
        withTheta_reaches (simProtocol N) (ksTheta B c) hreach_w
      have hd_lt_top : N.d v'.v < B ^ (c - 1) := by
        by_contra hge
        have hd_eq : N.d v'.v = B ^ (c - 1) := by have := N.d_le_top v'.v; omega
        have hout := (N.eq9_out v'.v).mpr hd_eq
        rw [hkv] at hout; exact nomatch hout
      have hcnf_lt : v'.cnf.val < ksNabla B c :=
        (ks25_lemma_4_6 N hreach).corollaries.2.2.2.2.2 hd_lt_top
      have hmax : max v'.rewA.val v'.rewB.val = ksNabla B c := by
        have hA := v'.rewA.isLt
        have hB := v'.rewB.isLt
        omega
      have hemp := ks25_lemma_4_12 N hmax
      change ((x, ξA), (y, ξB)) ∈ ((simProtocol N).withTheta (ksTheta B c)).rect v' at hmem
      rw [hemp] at hmem
      exact hmem

/-- Explicit `c`-only prefactor `(2 * k + 8)^k * (17 * c^(3 * c))^3` (with
`k = (c - 1) * (2 * c + 2)`) for the `s^{O(c log c)}` size bound of `Theorem 3.7`. -/
def ksPolyPrefactor (c : Nat) : Nat :=
  let k := (c - 1) * (2 * c + 2)
  (2 * k + 8) ^ k * (17 * c ^ (3 * c)) ^ 3

/-- Explicit `O(c log c)` exponent `6 * c + 7 + 3 * (c - 1) * (Nat.log 2 c + 1)` in the
`s^{O(c log c)}` polynomial size bound of KS '25 `Theorems 3.6 & 3.7`. -/
def ksPolyExponent (c : Nat) : Nat :=
  6 * c + 7 + 3 * (c - 1) * (Nat.log 2 c + 1)

/-- Closed-form `s^{O(c log c)}` polynomial size bound `ksPolyPrefactor c * s ^ ksPolyExponent c`
(polynomial in `s` of degree `O(c log c)` for every fixed `c`). -/
def ksPolySizeBound (c s : Nat) : Nat :=
  ksPolyPrefactor c * s ^ ksPolyExponent c

/-- Elementary linear-vs-exponential bound: `t + 1 ≤ 2 * 2^t` for every `t : Nat`. -/
theorem nat_succ_le_two_mul_two_pow (t : Nat) : t + 1 ≤ 2 * 2 ^ t := by
  induction t with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

/-- Polylogarithmic-vs-linear absorption: for every `k ≥ 1` and `s ≥ 2`,
`(Nat.log 2 s + 4)^k ≤ (2 * k + 8)^k * s`. -/
theorem log_add_four_pow_le {k s : Nat} (hk : 1 ≤ k) (hs : 2 ≤ s) :
    (Nat.log 2 s + 4) ^ k ≤ (2 * k + 8) ^ k * s := by
  set m := Nat.log 2 s
  have hdiv : m < k * (m / k + 1) := by
    have h1 := Nat.div_add_mod m k
    have h2 := Nat.mod_lt m (by omega : 0 < k)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlin : m + 4 ≤ (k + 4) * (m / k + 1) := by
    have h4 : 4 ≤ 4 * (m / k + 1) := Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)
    rw [Nat.add_mul]
    omega
  have hbase : m + 4 ≤ (2 * k + 8) * 2 ^ (m / k) :=
    calc
      m + 4 ≤ (k + 4) * (m / k + 1) := hlin
      _ ≤ (k + 4) * (2 * 2 ^ (m / k)) := Nat.mul_le_mul_left _ (nat_succ_le_two_mul_two_pow _)
      _ = (2 * k + 8) * 2 ^ (m / k) := by ring
  have hpow2 : (2 ^ (m / k)) ^ k ≤ s :=
    calc
      (2 ^ (m / k)) ^ k = 2 ^ ((m / k) * k) := (Nat.pow_mul 2 _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self m k)
      _ ≤ s := Nat.pow_log_le_self 2 (by omega)
  calc
    (m + 4) ^ k ≤ ((2 * k + 8) * 2 ^ (m / k)) ^ k := Nat.pow_le_pow_left hbase k
    _ = (2 * k + 8) ^ k * (2 ^ (m / k)) ^ k := Nat.mul_pow _ _ _
    _ ≤ (2 * k + 8) ^ k * s := Nat.mul_le_mul_left _ hpow2

/-- Base conversion bound `c^(e * log_2 s) ≤ s^(e * (log_2 c + 1))` for `s ≥ 2`. -/
theorem pow_mul_log_le {c s : Nat} (hs : 2 ≤ s) (e : Nat) :
    c ^ (e * Nat.log 2 s) ≤ s ^ (e * (Nat.log 2 c + 1)) := by
  have hc_le : c ≤ 2 ^ (Nat.log 2 c + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) c)
  have h2_le : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
  calc
    c ^ (e * Nat.log 2 s)
      ≤ (2 ^ (Nat.log 2 c + 1)) ^ (e * Nat.log 2 s) := Nat.pow_le_pow_left hc_le _
    _ = 2 ^ ((Nat.log 2 c + 1) * (e * Nat.log 2 s)) := (Nat.pow_mul 2 _ _).symm
    _ = 2 ^ (Nat.log 2 s * (e * (Nat.log 2 c + 1))) := by congr 1; ring
    _ = (2 ^ Nat.log 2 s) ^ (e * (Nat.log 2 c + 1)) := Nat.pow_mul 2 _ _
    _ ≤ s ^ (e * (Nat.log 2 c + 1)) := Nat.pow_le_pow_left h2_le _

/-- `ksTheta B c` is always bounded above by `ksNabla B c`, and `(ksTheta B c + 1)^2 + 2` is
always bounded above by `(ksNabla B c + 1)^3` for `4 ≤ B`, `2 ≤ c`. -/
theorem ksTheta_le_ksNabla_and_pascal_le {B c : Nat} (hb : 4 ≤ B) (hc : 2 ≤ c) :
    ksTheta B c ≤ ksNabla B c ∧ (ksTheta B c + 1) ^ 2 + 2 ≤ (ksNabla B c + 1) ^ 3 := by
  have hD_pos : 0 < 5 * c * c ^ c := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hpow_le : (c - 1) ^ c ≤ 5 * c * c ^ c :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.sub_le c 1) c) (Nat.le_mul_of_pos_left _ (by omega))
  have hth_le : ksTheta B c ≤ ksNabla B c := by
    unfold ksTheta
    rw [Nat.div_le_iff_le_mul_add_pred hD_pos]
    have hmul : ksNabla B c * (c - 1) ^ c ≤ (5 * c * c ^ c) * ksNabla B c := by
      rw [Nat.mul_comm (5 * c * c ^ c)]
      exact Nat.mul_le_mul_left _ hpow_le
    exact Nat.le_trans hmul (Nat.le_add_right _ _)
  have h1 := (ks25_eq13_theta_spec hb hc).1
  have hnab1 : 1 ≤ ksNabla B c := Nat.le_trans h1 hth_le
  refine ⟨hth_le, ?_⟩
  have hsq_ge2 : 2 ≤ (ksNabla B c + 1) ^ 2 := by nlinarith
  calc
    (ksTheta B c + 1) ^ 2 + 2
      ≤ (ksNabla B c + 1) ^ 2 + 2 :=
        Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right hth_le 1) 2) 2
    _ ≤ (ksNabla B c + 1) ^ 2 + (ksNabla B c + 1) ^ 2 := Nat.add_le_add_left hsq_ge2 _
    _ = 2 * (ksNabla B c + 1) ^ 2 := by ring
    _ ≤ (ksNabla B c + 1) * (ksNabla B c + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = (ksNabla B c + 1) ^ 3 := by ring

/-- Explicit `s^{O(c log c)}` polynomial size bound for `simProtocol (normalizeDagProtocol P₀ ...)`:
`((s^2 + s + 1) * B^(c - 1))^(2 * c + 2) * (ksNabla B c + 1)^3 ≤ ksPolySizeBound c s`
for `4 ≤ c`, `2 ≤ s`, and `B = ksBase s`. -/
theorem ks25_simProtocol_size_poly_bound {c s : Nat} (hc : 4 ≤ c) (hs : 2 ≤ s) :
    let B := ksBase s
    ((s ^ 2 + s + 1) * B ^ (c - 1)) ^ (2 * c + 2) * (ksNabla B c + 1) ^ 3 ≤
      ksPolySizeBound c s := by
  dsimp only
  set B := ksBase s
  have ⟨hb4, _, _, hb_le⟩ := ksBase_spec s
  set k := (c - 1) * (2 * c + 2)
  have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
  have hs3 : s ^ 2 + s + 1 ≤ s ^ 3 := by nlinarith
  have hpart1 : ((s ^ 2 + s + 1) * B ^ (c - 1)) ^ (2 * c + 2) ≤
      (2 * k + 8) ^ k * s ^ (6 * c + 7) := by
    have hpowB : (B ^ (c - 1)) ^ (2 * c + 2) ≤ (2 * k + 8) ^ k * s :=
      calc
        (B ^ (c - 1)) ^ (2 * c + 2) = B ^ k := (Nat.pow_mul B _ _).symm
        _ ≤ (Nat.log 2 s + 4) ^ k := Nat.pow_le_pow_left hb_le k
        _ ≤ (2 * k + 8) ^ k * s := log_add_four_pow_le hk1 hs
    calc
      ((s ^ 2 + s + 1) * B ^ (c - 1)) ^ (2 * c + 2)
        = (s ^ 2 + s + 1) ^ (2 * c + 2) * (B ^ (c - 1)) ^ (2 * c + 2) := Nat.mul_pow _ _ _
      _ ≤ (s ^ 3) ^ (2 * c + 2) * ((2 * k + 8) ^ k * s) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hs3 _) hpowB
      _ = (2 * k + 8) ^ k * (s ^ (3 * (2 * c + 2)) * s) := by rw [← Nat.pow_mul]; ring
      _ = (2 * k + 8) ^ k * s ^ (6 * c + 7) := by
            rw [← Nat.pow_succ]; congr 2; omega
  have hnab_one : ksNabla B c + 1 ≤
      17 * c ^ (3 * c) * s ^ ((c - 1) * (Nat.log 2 c + 1)) := by
    have hup := (ks25_eq13_theta_spec hb4 (by omega : 2 ≤ c)).2.2.2.1
    have hexp_le : 1 + (c - 1) * (B - 1) ≤ 3 * c + (c - 1) * Nat.log 2 s := by
      have hB1 : B - 1 ≤ Nat.log 2 s + 3 := by omega
      have hmul : (c - 1) * (B - 1) ≤ (c - 1) * (Nat.log 2 s + 3) :=
        Nat.mul_le_mul_left (c - 1) hB1
      rw [Nat.mul_add] at hmul
      omega
    have hpow_pos : 1 ≤ c ^ (1 + (c - 1) * (B - 1)) := Nat.one_le_pow _ _ (by omega)
    calc
      ksNabla B c + 1 ≤ 16 * c ^ (1 + (c - 1) * (B - 1)) + 1 := Nat.add_le_add_right hup 1
      _ ≤ 17 * c ^ (1 + (c - 1) * (B - 1)) := by omega
      _ ≤ 17 * c ^ (3 * c + (c - 1) * Nat.log 2 s) :=
            Nat.mul_le_mul_left 17 (Nat.pow_le_pow_right (by omega) hexp_le)
      _ = 17 * (c ^ (3 * c) * c ^ ((c - 1) * Nat.log 2 s)) := by rw [Nat.pow_add]
      _ = 17 * c ^ (3 * c) * c ^ ((c - 1) * Nat.log 2 s) := by ring
      _ ≤ 17 * c ^ (3 * c) * s ^ ((c - 1) * (Nat.log 2 c + 1)) :=
            Nat.mul_le_mul_left _ (pow_mul_log_le hs (c - 1))
  have hpart2 : (ksNabla B c + 1) ^ 3 ≤
      (17 * c ^ (3 * c)) ^ 3 * s ^ (3 * (c - 1) * (Nat.log 2 c + 1)) :=
    calc
      (ksNabla B c + 1) ^ 3
        ≤ (17 * c ^ (3 * c) * s ^ ((c - 1) * (Nat.log 2 c + 1))) ^ 3 :=
          Nat.pow_le_pow_left hnab_one 3
      _ = (17 * c ^ (3 * c)) ^ 3 * (s ^ ((c - 1) * (Nat.log 2 c + 1))) ^ 3 := Nat.mul_pow _ _ 3
      _ = (17 * c ^ (3 * c)) ^ 3 * s ^ (3 * (c - 1) * (Nat.log 2 c + 1)) := by
            rw [← Nat.pow_mul]; congr 2; ring
  calc
    ((s ^ 2 + s + 1) * B ^ (c - 1)) ^ (2 * c + 2) * (ksNabla B c + 1) ^ 3
      ≤ ((2 * k + 8) ^ k * s ^ (6 * c + 7)) *
          ((17 * c ^ (3 * c)) ^ 3 * s ^ (3 * (c - 1) * (Nat.log 2 c + 1))) :=
        Nat.mul_le_mul hpart1 hpart2
    _ = ((2 * k + 8) ^ k * (17 * c ^ (3 * c)) ^ 3) *
          (s ^ (6 * c + 7) * s ^ (3 * (c - 1) * (Nat.log 2 c + 1))) := by ring
    _ = ksPolySizeBound c s := by
          unfold ksPolySizeBound ksPolyPrefactor ksPolyExponent
          rw [← Nat.pow_add]

/-- **`Theorem 3.7` (`ks25_theorem_3_7`, KS '25 Section 3.5, Page 17):**
For every `c₀ ≥ 2` and every `DagProtocol` `P₀` of size `s = P₀.size` and depth
`P₀.depth < (Nat.log 2 s)^(c₀ - 1)` solving `S` with rectangular correctness, there exists a
`DagProtocol` `P'` and an explicit threshold `Θ = ksTheta (ksBase s) (c₀ + 2) ≥ 1` such that:
1. `P'` solves `S` with rectangular correctness despite `Ξ_Θ(P')`;
2. `P'.depth ≤ 150 * (c₀ + 2) * Θ` (i.e. `O(c₀) · Θ`);
3. `P'.maxOutDeg ≤ max 1 P₀.maxOutDeg + 1`;
4. `P'.size ≤ ksPolySizeBound (c₀ + 2) s` (explicit `s^{O(c₀ log c₀)}` polynomial size bound) and
   `(Θ + 1)^2 + 2 ≤ P'.size`. -/
theorem ks25_theorem_3_7 {X Y O V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (P₀ : DagProtocol X Y O V₀) {S : SearchProblem X Y O} {c₀ : Nat}
    (hc₀ : 2 ≤ c₀) (hdepth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1))
    (hrc : P₀.RectangularCorrect S) :
    let B := ksBase P₀.size
    let c := c₀ + 2
    let Θ := ksTheta B c
    1 ≤ Θ ∧
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (P' : DagProtocol X Y O V'),
      P'.RectangularCorrectDespiteTheta S Θ ∧
      P'.depth ≤ 150 * c * Θ ∧
      P'.maxOutDeg ≤ max 1 P₀.maxOutDeg + 1 ∧
      P'.size ≤ ksPolySizeBound c P₀.size ∧
      (Θ + 1) ^ 2 + 2 ≤ P'.size := by
  dsimp only
  set B := ksBase P₀.size
  set c := c₀ + 2
  set Θ := ksTheta B c
  have hb4 := (ksBase_spec P₀.size).1
  have hc4 : 4 ≤ c := by dsimp [c]; omega
  have hlog_pos : 1 ≤ Nat.log 2 P₀.size := by
    by_contra h0
    have heq : Nat.log 2 P₀.size = 0 := by omega
    rw [heq, Nat.zero_pow (by omega)] at hdepth
    omega
  have hs_pos : 0 < P₀.size := Fintype.card_pos_iff.mpr ⟨P₀.rt⟩
  have hs2 : 2 ≤ P₀.size := by
    have h1 : 2 ^ 1 ≤ 2 ^ Nat.log 2 P₀.size := Nat.pow_le_pow_right (by omega) hlog_pos
    have h2 : 2 ^ Nat.log 2 P₀.size ≤ P₀.size := Nat.pow_log_le_self 2 (by omega)
    omega
  let N := normalizeDagProtocol P₀ hc₀ hdepth
  have ⟨hN_size, hN_deg, hN_rc⟩ := normalizeDagProtocol_spec P₀ hc₀ hdepth
  have hN_rc_S : N.proto.RectangularCorrect S := hN_rc hrc
  let P' := simProtocol N
  have ⟨hP'_size_eq, hP'_deg⟩ := simProtocol_size_and_outDeg N
  have hP'_depth : P'.depth ≤ 150 * c * Θ := (ks25_corollary_4_10 N).2
  have hP'_rc : P'.RectangularCorrectDespiteTheta S Θ :=
    simProtocol_rectangularCorrectDespiteTheta N hN_rc_S
  have hP'_size_le : P'.size ≤ ksPolySizeBound c P₀.size := by
    rw [hP'_size_eq]
    have hN_pow : N.proto.size ^ (2 * c + 2) ≤
        ((P₀.size ^ 2 + P₀.size + 1) * B ^ (c - 1)) ^ (2 * c + 2) := by
      have hc1 : c - 1 = c₀ + 1 := rfl
      rw [hc1]
      exact Nat.pow_le_pow_left hN_size (2 * c + 2)
    exact Nat.le_trans (Nat.mul_le_mul_right _ hN_pow) (ks25_simProtocol_size_poly_bound hc4 hs2)
  have hN_size_pos : 1 ≤ N.proto.size := Fintype.card_pos_iff.mpr ⟨N.proto.rt⟩
  have hpascal : (Θ + 1) ^ 2 + 2 ≤ P'.size := by
    rw [hP'_size_eq]
    have h1 := (ksTheta_le_ksNabla_and_pascal_le hb4 (by omega : 2 ≤ c)).2
    have h2 : 1 ≤ N.proto.size ^ (2 * c + 2) := Nat.one_le_pow _ _ hN_size_pos
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ h2)
  exact ⟨(ks25_eq13_theta_spec hb4 (by omega : 2 ≤ c)).1,
    SimVertex (NormV P₀ c₀) c (ksNabla B c), inferInstance, inferInstance, P',
    hP'_rc, hP'_depth, Nat.le_trans hP'_deg (Nat.add_le_add_right hN_deg 1),
    hP'_size_le, hpascal⟩

/-! ## Section 2: `[KS25-THM36-LOGS]` Counterexample & Repaired `Theorem 3.6` -/

/-- Edge adjacency predicate of the `[KS25-THM36-LOGS]` counterexample circuit on `Fin 8`:
a 5-edge unary `∧`-chain `0 → 1 → 2 → 3 → 4 → 5` (with two unused literal vertices `6, 7`). -/
def ks36CounterEdge (u v : Fin 8) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 4, 5 => true
  | _, _ => false

/-- Concrete `1024`-input, size-`8`, depth-`5` De Morgan circuit (`[KS25-THM36-LOGS]`) witnessing
that `d < (log_2 n)^(c₀ - 1)` does not imply `d < (log_2 s)^(c₀ - 1)` when unused input wires
make `n > s`. -/
def ks36CounterCircuit : KSCircuit 1024 (Fin 8) where
  edges := Finset.univ.filter fun p => ks36CounterEdge p.1 p.2
  kind := fun v =>
    if 1 ≤ v.val ∧ v.val ≤ 5 then .andGate else .lit ⟨⟨0, by decide⟩, false⟩
  out := 5
  rank := fun v => v.val
  strict_dag := by
    intro u v huv
    rw [Finset.mem_filter] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  lit_no_in := by
    intro u v huv
    rw [Finset.mem_filter] at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  gate_has_in := by
    intro v hv
    fin_cases v
    · simp [KSGateKind.isLit] at hv
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · simp [KSGateKind.isLit] at hv
    · simp [KSGateKind.isLit] at hv

/-- Arithmetic `decide` witness for `[KS25-THM36-LOGS]`: at `n = 1024, s = 8, d = 5, c₀ = 2`,
`d < (Nat.log 2 n)^(c₀ - 1)` (`5 < 10`) holds while `d < (Nat.log 2 s)^(c₀ - 1)` (`5 < 3`) fails. -/
theorem ks25_thm36_log_witness :
    Nat.log 2 1024 = 10 ∧
    Nat.log 2 8 = 3 ∧
    5 < (Nat.log 2 1024) ^ (2 - 1) ∧
    ¬(5 < (Nat.log 2 8) ^ (2 - 1)) := by
  decide

/-- Full specification of the `[KS25-THM36-LOGS]` counterexample circuit `ks36CounterCircuit`:
`size = 8`, `depth = 5`, `maxFanIn ≤ 2`, computes `fun x => x 0`, satisfies
`depth < (Nat.log 2 1024)^(2 - 1)`, and violates `depth < (Nat.log 2 size)^(2 - 1)`. -/
theorem ks25_thm36_unused_vars_counterexample :
    ks36CounterCircuit.size = 8 ∧
    ks36CounterCircuit.depth = 5 ∧
    ks36CounterCircuit.maxFanIn ≤ 2 ∧
    ks36CounterCircuit.Computes (fun x : KSInput 1024 => x ⟨0, by decide⟩) ∧
    ks36CounterCircuit.depth < (Nat.log 2 1024) ^ (2 - 1) ∧
    ¬(ks36CounterCircuit.depth < (Nat.log 2 ks36CounterCircuit.size) ^ (2 - 1)) := by
  have hsize : ks36CounterCircuit.size = 8 := by
    simp [KSCircuit.size]
  have hmem_e : ∀ u v : Fin 8, (u, v) ∈ ks36CounterCircuit.edges ↔ ks36CounterEdge u v = true :=
    fun u v => by simp [ks36CounterCircuit]
  have hin_eq : ∀ (k : Fin 8), 1 ≤ k.val → k.val ≤ 5 →
      ks36CounterCircuit.inNeighbors k = {⟨k.val - 1, by omega⟩} := by
    intro k hk1 hk5
    ext u
    rw [KSCircuit.mem_inNeighbors, hmem_e, Finset.mem_singleton]
    revert hk1 hk5
    fin_cases k <;> fin_cases u <;> decide
  have hht_step : ∀ (k : Fin 8), 1 ≤ k.val → k.val ≤ 5 →
      ks36CounterCircuit.heightTo k =
        ks36CounterCircuit.heightTo ⟨k.val - 1, by omega⟩ + 1 := by
    intro k hk1 hk5
    conv_lhs => rw [KSCircuit.heightTo]
    have hne := hin_eq k hk1 hk5
    apply le_antisymm
    · apply Finset.sup_le
      rintro ⟨u, hu⟩ _
      rw [hne, Finset.mem_singleton] at hu
      subst hu; exact le_refl _
    · have hmem : (⟨k.val - 1, by omega⟩ : Fin 8) ∈ ks36CounterCircuit.inNeighbors k := by
        rw [hne]; exact Finset.mem_singleton_self _
      exact Finset.le_sup
        (f := fun w : {x // x ∈ ks36CounterCircuit.inNeighbors k} =>
          ks36CounterCircuit.heightTo w.1 + 1)
        (Finset.mem_attach _ ⟨⟨k.val - 1, by omega⟩, hmem⟩)
  have hht0 : ks36CounterCircuit.heightTo 0 = 0 :=
    ks36CounterCircuit.heightTo_of_isLit (v := 0) (by decide)
  have hht1 : ks36CounterCircuit.heightTo 1 = 1 := by
    rw [hht_step 1 (by decide) (by decide)]; exact congrArg (· + 1) hht0
  have hht2 : ks36CounterCircuit.heightTo 2 = 2 := by
    rw [hht_step 2 (by decide) (by decide)]; exact congrArg (· + 1) hht1
  have hht3 : ks36CounterCircuit.heightTo 3 = 3 := by
    rw [hht_step 3 (by decide) (by decide)]; exact congrArg (· + 1) hht2
  have hht4 : ks36CounterCircuit.heightTo 4 = 4 := by
    rw [hht_step 4 (by decide) (by decide)]; exact congrArg (· + 1) hht3
  have hdepth : ks36CounterCircuit.depth = 5 := by
    unfold KSCircuit.depth
    change ks36CounterCircuit.heightTo 5 = 5
    rw [hht_step 5 (by decide) (by decide)]; exact congrArg (· + 1) hht4
  have hfan : ks36CounterCircuit.maxFanIn ≤ 2 := by
    unfold KSCircuit.maxFanIn
    apply Finset.sup_le
    intro v _
    by_cases h15 : 1 ≤ v.val ∧ v.val ≤ 5
    · rw [hin_eq v h15.1 h15.2]; simp
    · rw [ks36CounterCircuit.inNeighbors_eq_empty_of_isLit
        (by simp [ks36CounterCircuit, h15, KSGateKind.isLit])]
      simp
  have hcomp : ks36CounterCircuit.Computes (fun x : KSInput 1024 => x ⟨0, by decide⟩) := by
    intro x
    have hev_step : ∀ (k : Fin 8), 1 ≤ k.val → k.val ≤ 5 →
        ks36CounterCircuit.evalGate k x =
          ks36CounterCircuit.evalGate ⟨k.val - 1, by omega⟩ x := by
      intro k hk1 hk5
      have hk_and : ks36CounterCircuit.kind k = .andGate := by
        simp [ks36CounterCircuit, hk1, hk5]
      rw [Bool.eq_iff_iff, ks36CounterCircuit.evalGate_and_eq_true hk_and]
      have hne := hin_eq k hk1 hk5
      constructor
      · intro hall
        exact hall ⟨k.val - 1, by omega⟩
          ((ks36CounterCircuit.mem_inNeighbors).mp (by rw [hne]; exact Finset.mem_singleton_self _))
      · intro hprev u huk
        have hu : u ∈ ks36CounterCircuit.inNeighbors k := (ks36CounterCircuit.mem_inNeighbors).mpr huk
        rw [hne, Finset.mem_singleton] at hu
        exact hu ▸ hprev
    have hev0 : ks36CounterCircuit.evalGate 0 x = x ⟨0, by decide⟩ := by
      rw [ks36CounterCircuit.evalGate_lit (l := ⟨⟨0, by decide⟩, false⟩) (by decide)]
      simp [KSLit.eval]
    have hev1 : ks36CounterCircuit.evalGate 1 x = ks36CounterCircuit.evalGate 0 x :=
      hev_step 1 (by decide) (by decide)
    have hev2 : ks36CounterCircuit.evalGate 2 x = ks36CounterCircuit.evalGate 1 x :=
      hev_step 2 (by decide) (by decide)
    have hev3 : ks36CounterCircuit.evalGate 3 x = ks36CounterCircuit.evalGate 2 x :=
      hev_step 3 (by decide) (by decide)
    have hev4 : ks36CounterCircuit.evalGate 4 x = ks36CounterCircuit.evalGate 3 x :=
      hev_step 4 (by decide) (by decide)
    have hev5 : ks36CounterCircuit.evalGate 5 x = ks36CounterCircuit.evalGate 4 x :=
      hev_step 5 (by decide) (by decide)
    change ks36CounterCircuit.evalGate 5 x = x ⟨0, by decide⟩
    rw [hev5, hev4, hev3, hev2, hev1, hev0]
  refine ⟨hsize, hdepth, hfan, hcomp, ?_, ?_⟩
  · rw [hdepth]; exact ks25_thm36_log_witness.2.2.1
  · rw [hdepth, hsize]; exact ks25_thm36_log_witness.2.2.2

/-- **`Theorem 3.6` (`ks25_theorem_3_6`, KS '25 Section 3.5, Page 17, Repaired `[KS25-THM36-LOGS]`):**
For every `n ≥ 1`, every `c₀ ≥ 2`, and every fan-in-`≤ 2` De Morgan circuit `C₀ : KSCircuit n V₀`
of size `s = C₀.size` and depth `C₀.depth < (Nat.log 2 s)^(c₀ - 1)` computing `f : KSInput n → Bool`,
with explicit threshold `Θ = ksTheta (ksBase s) (c₀ + 2) ≥ 1`, there exists a fan-in-`≤ 2` De Morgan
circuit `C : KSCircuit n W` such that:
1. `C.ComputesDespiteETheta f Θ` (short-circuit resilient up to `Θ` `∨`-errors and `Θ` `∧`-errors
   per input-to-output path);
2. `C.depth ≤ 300 * (c₀ + 2) * Θ` (i.e. `O(c₀) · Θ`);
3. `C.size ≤ 2 * ksPolySizeBound (c₀ + 2) s` (explicit `s^{O(c₀ log c₀)}` polynomial blowup);
4. `C.maxFanIn ≤ 2`;
5. Its compiled unate `B2Circuit` `B = ksCircuitFanIn2ToB2Circuit C` satisfies `B.size ≤ C.size`,
   `B.IsU2`, `ComputesB2Slice B (fun z => f (wordToKSInput n z)) n`, and full Kleitman–Leighton–Ma
   gate-fault resilience (`IsKLMThetaFault C Θ`). -/
theorem ks25_theorem_3_6 {n : Nat} (hn : 0 < n) {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
    (C₀ : KSCircuit n V₀) {f : KSInput n → Bool}
    (hcomp : C₀.Computes f) (hfan : C₀.maxFanIn ≤ 2) {c₀ : Nat}
    (hc₀ : 2 ≤ c₀) (hdepth : C₀.depth < (Nat.log 2 C₀.size) ^ (c₀ - 1)) :
    let Θ := ksTheta (ksBase C₀.size) (c₀ + 2)
    1 ≤ Θ ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
      C.ComputesDespiteETheta f Θ ∧
      C.depth ≤ 300 * (c₀ + 2) * Θ ∧
      C.size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size ∧
      C.maxFanIn ≤ 2 ∧
      let B := ksCircuitFanIn2ToB2Circuit C
      B.size ≤ C.size ∧
      B.IsU2 ∧
      ComputesB2Slice B (fun z => f (wordToKSInput n z)) n ∧
      (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
        (ksB2CircuitWithFault C fault).WellFormed ∧
        ∀ z : Word, z.length = n →
          (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z)) := by
  dsimp only
  have ⟨hP0_s, hP0_d, hP0_deg, hP0_rc⟩ := ks25_theorem_3_4_part1 C₀ hcomp
  let P₀ := circuitToDag C₀ f
  have hP0_depth : P₀.depth < (Nat.log 2 P₀.size) ^ (c₀ - 1) := by
    simpa only [P₀, hP0_d, hP0_s] using hdepth
  have ⟨hΘ1, V₁, hfin₁, hdec₁, P₁, hP1_rc, hP1_d, hP1_deg, hP1_s, hP1_pasc⟩ :=
    ks25_theorem_3_7 P₀ hc₀ hP0_depth hP0_rc
  have hP0_s_eq : P₀.size = C₀.size := hP0_s
  rw [hP0_s_eq] at hΘ1 hP1_rc hP1_d hP1_s hP1_pasc
  set Θ := ksTheta (ksBase C₀.size) (c₀ + 2)
  have hP1_deg3 : P₁.maxOutDeg ≤ 3 := by
    have : P₀.maxOutDeg ≤ 2 := hP0_deg ▸ hfan
    omega
  have ⟨hPb_s, hPb_d, hPb_deg, hPb_rc⟩ := binarizeOutDeg3_spec P₁ hP1_deg3 hP1_rc
  obtain ⟨W, hfinW, hdecW, C, hC_s, hC_d, hC_fan, hC_res⟩ :=
    ks25_theorem_3_5 hn (binarizeOutDeg3 P₁) hPb_rc
  have hC_fan2 : C.maxFanIn ≤ 2 := by omega
  have hC_depth_le : C.depth ≤ 300 * (c₀ + 2) * Θ := by
    have h1 : (binarizeOutDeg3 P₁).depth ≤ 300 * (c₀ + 2) * Θ :=
      calc
        (binarizeOutDeg3 P₁).depth ≤ 2 * P₁.depth := hPb_d
        _ ≤ 2 * (150 * (c₀ + 2) * Θ) := Nat.mul_le_mul_left 2 hP1_d
        _ = 300 * (c₀ + 2) * Θ := by ring
    have h2 : 2 * Θ + 2 ≤ 300 * (c₀ + 2) * Θ := by nlinarith
    omega
  have hC_size_le : C.size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size := by
    have h1 : (binarizeOutDeg3 P₁).size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size := by omega
    have h2 : (Θ + 1) ^ 2 + 2 ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size := by omega
    omega
  have ⟨hB_s, hB_u2, hB_comp, hB_klm⟩ :=
    ksCircuitFanIn2ToB2Circuit_spec_and_klm_resilient C hC_fan2 hC_res
  exact ⟨hΘ1, W, hfinW, hdecW, C, hC_res, hC_depth_le, hC_size_le, hC_fan2,
    hB_s, hB_u2, hB_comp, hB_klm⟩

/-- **`Theorem 3.6` Corollary (`n ≤ C₀.size` / All Inputs Referenced):**
Whenever `n ≤ C₀.size` and `C₀.depth < (Nat.log 2 n)^(c₀ - 1)` (the literal KS '25 hypothesis
when every input wire is referenced), `C₀.depth < (Nat.log 2 C₀.size)^(c₀ - 1)` holds
automatically and `ks25_theorem_3_6` applies verbatim. -/
theorem ks25_theorem_3_6_all_inputs_referenced {n : Nat} (hn : 0 < n) {V₀ : Type}
    [Fintype V₀] [DecidableEq V₀] (C₀ : KSCircuit n V₀) {f : KSInput n → Bool}
    (hcomp : C₀.Computes f) (hfan : C₀.maxFanIn ≤ 2) (hns : n ≤ C₀.size)
    {c₀ : Nat} (hc₀ : 2 ≤ c₀) (hdepth : C₀.depth < (Nat.log 2 n) ^ (c₀ - 1)) :
    let Θ := ksTheta (ksBase C₀.size) (c₀ + 2)
    1 ≤ Θ ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit n W),
      C.ComputesDespiteETheta f Θ ∧
      C.depth ≤ 300 * (c₀ + 2) * Θ ∧
      C.size ≤ 2 * ksPolySizeBound (c₀ + 2) C₀.size ∧
      C.maxFanIn ≤ 2 ∧
      let B := ksCircuitFanIn2ToB2Circuit C
      B.size ≤ C.size ∧
      B.IsU2 ∧
      ComputesB2Slice B (fun z => f (wordToKSInput n z)) n ∧
      (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
        (ksB2CircuitWithFault C fault).WellFormed ∧
        ∀ z : Word, z.length = n →
          (ksB2CircuitWithFault C fault).eval z = f (wordToKSInput n z)) := by
  have hlog : Nat.log 2 n ≤ Nat.log 2 C₀.size := Nat.log_mono_right hns
  have hdepth_s : C₀.depth < (Nat.log 2 C₀.size) ^ (c₀ - 1) :=
    Nat.lt_of_lt_of_le hdepth (Nat.pow_le_pow_left hlog (c₀ - 1))
  exact ks25_theorem_3_6 hn C₀ hcomp hfan hc₀ hdepth_s

/-- **End-to-End Unate `B2Circuit` Compilation & Short-Circuit / KLM Resilience (`Theorem 3.6`):**
Starting directly from any well-formed unate `NearMaxCircuitAndLinearBounds.B2Circuit` `C₀`
(`0 < C₀.varCount`, `C₀.WellFormed`, `C₀.IsU2`) whose double-rail De Morgan realization
`KC = b2CircuitU2ToKSCircuit C₀ hn hwf` satisfies `KC.depth < (Nat.log 2 KC.size)^(c₀ - 1)`
(`c₀ ≥ 2`), constructs both a short-circuit-resilient fan-in-`≤ 2` De Morgan circuit `C` and a
compiled unate `B2Circuit` `B = ksCircuitFanIn2ToB2Circuit C` computing `C₀.eval` on all
`C₀.varCount`-bit words (`ComputesB2Slice B C₀.eval C₀.varCount`) with polynomial size
`≤ 2 * ksPolySizeBound (c₀ + 2) (2 * C₀.varCount + 2 * C₀.size + 1)`, depth
`≤ 300 * (c₀ + 2) * Θ`, and full `IsKLMThetaFault C Θ` resilience. -/
theorem ks25_theorem_3_6_b2circuit_klm (C₀ : B2Circuit) (hn : 0 < C₀.varCount)
    (hwf : C₀.WellFormed) (hu2 : C₀.IsU2) {c₀ : Nat} (hc₀ : 2 ≤ c₀)
    (hdepth : (b2CircuitU2ToKSCircuit C₀ hn hwf).depth <
      (Nat.log 2 (2 * C₀.varCount + 2 * C₀.size + 1)) ^ (c₀ - 1)) :
    let s := 2 * C₀.varCount + 2 * C₀.size + 1
    let Θ := ksTheta (ksBase s) (c₀ + 2)
    1 ≤ Θ ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (C : KSCircuit C₀.varCount W),
      C.ComputesDespiteETheta (fun x => C₀.eval (ksInputToWord C₀.varCount x)) Θ ∧
      C.depth ≤ 300 * (c₀ + 2) * Θ ∧
      C.size ≤ 2 * ksPolySizeBound (c₀ + 2) s ∧
      C.maxFanIn ≤ 2 ∧
      let B := ksCircuitFanIn2ToB2Circuit C
      B.size ≤ C.size ∧
      B.IsU2 ∧
      ComputesB2Slice B C₀.eval C₀.varCount ∧
      (∀ fault : W → Option B2Op, IsKLMThetaFault C Θ fault →
        (ksB2CircuitWithFault C fault).WellFormed ∧
        ∀ z : Word, z.length = C₀.varCount →
          (ksB2CircuitWithFault C fault).eval z = C₀.eval z) := by
  dsimp only
  let KC := b2CircuitU2ToKSCircuit C₀ hn hwf
  have ⟨hKC_size, hKC_fan⟩ := b2CircuitU2ToKSCircuit_size_and_fanIn C₀ hn hwf
  have hKC_comp : KC.Computes (fun x => C₀.eval (ksInputToWord C₀.varCount x)) :=
    fun x => b2CircuitU2ToKSCircuit_eval_eq C₀ hn hwf hu2 x
  have hKC_depth : KC.depth < (Nat.log 2 KC.size) ^ (c₀ - 1) := by
    rw [hKC_size]; exact hdepth
  have h36 := ks25_theorem_3_6 hn KC hKC_comp hKC_fan hc₀ hKC_depth
  rw [hKC_size] at h36
  rcases h36 with ⟨hΘ1, W, hfinW, hdecW, C, hC_res, hC_d, hC_s, hC_fan, hB_s, hB_u2, hB_comp, hB_klm⟩
  refine ⟨hΘ1, W, hfinW, hdecW, C, hC_res, hC_d, hC_s, hC_fan, hB_s, hB_u2, ?_, ?_⟩
  · refine ⟨hB_comp.1, hB_comp.2.1, fun z hz => ?_⟩
    have h := hB_comp.2.2 z hz
    dsimp only at h
    rw [h, ksInputToWord_wordToKSInput hz]
  · intro fault hfault
    have ⟨hwf_f, hev_f⟩ := hB_klm fault hfault
    refine ⟨hwf_f, fun z hz => ?_⟩
    rw [hev_f z hz, ksInputToWord_wordToKSInput hz]


end PNP.KS25ResilientDagProtocolTheorem
