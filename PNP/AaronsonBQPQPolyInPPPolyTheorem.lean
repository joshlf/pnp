/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Bitwise
import PNP.QuantumAdviceGentlePostselCore
import PNP.BFS09AdviceHierarchyCore
import PNP.FS04ProbabilisticAdviceMachineCore
import PNP.BeigelOraclePNPvPPTheorem
/-! # Aaronson's Theorem: `BQP/qpoly ⊆ PostBQP/poly = PP/poly`
Formalizes Scott Aaronson (*Theory of Computing* 1:1–28, 2005, `doi:10.4086/toc.2005.v001a001`; *CCC* 2004,
`doi:10.1109/ccc.2004.1313854`), proving `BQP/qpoly ⊆ PostBQP/poly = PP/poly` (`bqpQPoly_subset_postBQPPoly`,
`postBQPPoly_eq_ppPoly`, `aaronson_bqp_qpoly_in_pp_poly`; crediting `https://github.com/cslib-community/cslib-frontier`
`Classes/PostBQP.lean` and `QMA/Counting.lean`) with bridges to `PNP.BFS09AdviceHierarchyCore` and
`PNP.BeigelOraclePNPvPPTheorem` (`bqpqpoly_bfs09_beigel_bridge`). -/
set_option autoImplicit false
namespace PNP.AaronsonBQPQPolyInPPPolyTheorem
open Matrix Unitary PNP.QuantumAdviceGentlePostselCore PNP.FS04ProbabilisticAdviceMachineCore
open scoped MatrixOrder ComplexOrder BigOperators
/-- Binary word over `{false, true}`. -/
abbrev Word := PNP.BFS09AdviceHierarchyCore.Word
/-! ## Section 1: Quantum-Advice Verifier, Tensor Packings, & Weak Parallel Amplification -/
/-- Bounded-error quantum-advice verifier family with `m(n)` advice qubits and polynomial-size circuit `circuit n`. -/
structure QuantumAdviceSystem (L : Word → Bool) where
  -- Number of advice qubits on input length `n`.
  adviceQubits : ℕ → ℕ
  -- At least one advice qubit for every input length.
  advice_pos : ∀ n, 1 ≤ adviceQubits n
  -- Polynomial coefficient for `adviceQubits`.
  cAdv : ℕ
  -- Polynomial degree for `adviceQubits`.
  dAdv : ℕ
  -- Polynomial advice-size bound `adviceQubits n ≤ cAdv * (n + 1)^dAdv`.
  advice_poly : ∀ n, adviceQubits n ≤ cAdv * (n + 1) ^ dAdv
  -- Ancilla qubit count on input length `n` (`≥ 1` for the designated output qubit).
  ancillaQubits : ℕ → ℕ
  -- At least one ancilla (the output qubit).
  ancilla_pos : ∀ n, 1 ≤ ancillaQubits n
  -- Single polynomial-size quantum circuit `C_n` per input length `n`.
  circuit : (n : ℕ) → List (QuantumGate (adviceQubits n + (n + ancillaQubits n)))
  -- Polynomial coefficient for `ancillaQubits` and circuit gate count.
  cGate : ℕ
  -- Polynomial degree for `ancillaQubits` and circuit gate count.
  dGate : ℕ
  -- Polynomial ancilla bound.
  ancilla_poly : ∀ n, ancillaQubits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial gate-count bound for `C_n`.
  circuit_poly : ∀ n, (circuit n).length ≤ cGate * (n + 1) ^ dGate
  -- Honest quantum advice density matrix `ρ n` on `Fin (2 ^ adviceQubits n)`.
  adviceState : (n : ℕ) → Matrix (Fin (2 ^ adviceQubits n)) (Fin (2 ^ adviceQubits n)) ℂ
  -- Validity of each `adviceState n`.
  adviceState_valid : ∀ n, IsDensityMatrix (adviceState n)
  -- Bounded-error decision guarantee (`≥ 2/3` on YES, `≤ 1/3` on NO).
  decides : ∀ x : Word,
    let n := x.length
    let E := circuitOp (wordPrepareGatesAux 0 x ++ circuit n) (singleBitMask (adviceQubits n + (n + ancillaQubits n)) n)
    (L x = true → (2 / 3 : ℝ) ≤ effectProb E (adviceState n)) ∧ (L x = false → effectProb E (adviceState n) ≤ 1 / 3)
/-- `BQP/qpoly`: languages decided by a polynomial-size quantum-advice family. -/
def InBQPQPoly (L : Word → Bool) : Prop := Nonempty (QuantumAdviceSystem L)
/-! ### Weak Parallel Amplification -/
/-- Weakly parallel-amplified quantum advice system (`ε_n ≤ 1 / (512 * m'(n)^2)` on `K(n)` copies). -/
structure AmplifiedQuantumAdvice (L : Word → Bool) where
  -- Underlying unamplified quantum-advice verifier.
  base : QuantumAdviceSystem L
  -- Repetitions parameter `s(n) = amplifiedRepParam (base.adviceQubits n) + 3`.
  repParam : ℕ → ℕ
  -- Polynomial coefficient for amplified advice qubits.
  cAmp : ℕ
  -- Polynomial degree for amplified advice qubits.
  dAmp : ℕ
  -- Lower bound `1 ≤ ampQubits n`.
  amp_pos : ∀ n, 1 ≤ base.adviceQubits n * (2 * (6 * repParam n) + 1)
  -- Polynomial bound `ampQubits n ≤ cAmp * (n + 1)^dAmp`.
  amp_poly : ∀ n, base.adviceQubits n * (2 * (6 * repParam n) + 1) ≤ cAmp * (n + 1) ^ dAmp
  -- Amplified advice density state `ρ'_n = ρ_n^{⊗ K(n)}`.
  ampState : (n : ℕ) → Matrix (Fin (2 ^ (base.adviceQubits n * (2 * (6 * repParam n) + 1))))
      (Fin (2 ^ (base.adviceQubits n * (2 * (6 * repParam n) + 1)))) ℂ
  -- Validity of each amplified advice density state.
  ampState_valid : ∀ n, IsDensityMatrix (ampState n)
  -- Amplified POVM effect `E'_x` on `m'(n)` qubits.
  ampEffect : (x : Word) → Matrix (Fin (2 ^ (base.adviceQubits x.length * (2 * (6 * repParam x.length) + 1))))
      (Fin (2 ^ (base.adviceQubits x.length * (2 * (6 * repParam x.length) + 1)))) ℂ
  -- POVM validity of each amplified effect `E'_x`.
  ampEffect_povm : ∀ x, IsPOVMEffect (ampEffect x)
  -- Amplified error target `ε(n) = (1 / 2)^(repParam n)`.
  err : ℕ → ℝ
  -- Non-negativity of `err n`.
  err_nonneg : ∀ n, 0 ≤ err n
  -- Quadratic inverse-qubit error bound `err n ≤ 1 / (512 * m'(n)^2)`.
  err_amp : ∀ n, err n ≤ 1 / (512 * ((base.adviceQubits n * (2 * (6 * repParam n) + 1) : ℕ) : ℝ) ^ 2)
  -- Exact tensor definitions aligned with `bitsTupleEquiv`.
  state_def : ∀ n, ampState n = tensorPowerMatrix (bitsTupleEquiv (base.adviceQubits n) (2 * (6 * repParam n) + 1)).symm
      (base.adviceState n)
  -- Exact majority-tensor effect definition aligned with `bitsTupleEquiv`.
  effect_def : ∀ x : Word, let n := x.length
    let baseE := circuitOp (wordPrepareGatesAux 0 x ++ base.circuit n)
      (singleBitMask (base.adviceQubits n + (n + base.ancillaQubits n)) n)
    ampEffect x = majorityTensorEffect (bitsTupleEquiv (base.adviceQubits n) (2 * (6 * repParam n) + 1)).symm baseE
  -- Amplified bounded-error guarantee.
  decides_amp : ∀ x : Word, (L x = true → 1 - err x.length ≤ effectProb (ampEffect x) (ampState x.length)) ∧
    (L x = false → effectProb (ampEffect x) (ampState x.length) ≤ err x.length)
namespace AmplifiedQuantumAdvice
/-- Odd copy count `K(n) = 2 * (6 * repParam n) + 1`. -/
abbrev copyCount {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ) : ℕ := 2 * (6 * A.repParam n) + 1
/-- Amplified advice qubit count `m'(n) = base.adviceQubits n * copyCount n`. -/
abbrev ampQubits {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ) : ℕ := A.base.adviceQubits n * A.copyCount n
end AmplifiedQuantumAdvice
/-- Weak parallel amplification for `InBQPQPoly`: `m' = O(m log m)` advice qubits with error `≤ 1 / (512 * m'²)`. -/
theorem bqpqpoly_weak_parallel_amplification {L : Word → Bool} (hL : InBQPQPoly L) :
    Nonempty (AmplifiedQuantumAdvice L) := by
  rcases hL with ⟨S⟩; let s n := amplifiedRepParam (S.adviceQubits n) + 3
  let k n := 6 * s n; let K n := 2 * k n + 1; let m' n := S.adviceQubits n * K n
  have hm'_eq : ∀ n, m' n = S.adviceQubits n * (12 * amplifiedRepParam (S.adviceQubits n) + 37) :=
    fun n => by dsimp [m', K, k, s]; congr 1; omega
  have hm'_pos : ∀ n, 1 ≤ m' n := fun n => Nat.mul_pos (S.advice_pos n) (by dsimp [K]; omega)
  have hm'_poly_bound : ∀ n, m' n ≤ (S.cAdv * (48 * S.cAdv + 469)) * (n + 1) ^ (S.dAdv + S.dAdv) := fun n => by
    have hc := ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)).trans
      (Nat.add_le_add_right (S.advice_poly n) 2)
    have h1 : 1 ≤ (n + 1) ^ S.dAdv := Nat.one_le_pow _ _ (by omega)
    have hK : 12 * amplifiedRepParam (S.adviceQubits n) + 37 ≤ (48 * S.cAdv + 469) * (n + 1) ^ S.dAdv := by
      unfold amplifiedRepParam; have hmul := Nat.mul_le_mul_left 48 hc
      have h133 : 48 * (S.cAdv * (n + 1) ^ S.dAdv + 2) + 373 ≤ (48 * S.cAdv + 469) * (n + 1) ^ S.dAdv := by
        rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.add_mul, Nat.mul_comm 469]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left 469 h1) _
      rw [show 12 * (4 * Nat.clog 2 (S.adviceQubits n + 2) + 28) + 37 = 48 * Nat.clog 2 (S.adviceQubits n + 2) + 373
        by omega]; exact Nat.le_trans (Nat.add_le_add_right hmul _) h133
    rw [hm'_eq n]; exact (Nat.mul_le_mul (S.advice_poly n) hK).trans_eq (by rw [pow_add]; ac_rfl)
  have hlin_pow : ∀ c : ℕ, 48 * c + 373 ≤ 373 * 2 ^ c := fun c => by
    induction c with | zero => simp | succ c ih =>
      rw [pow_succ, Nat.mul_two, Nat.mul_add 48 c 1, Nat.mul_one, Nat.add_right_comm, Nat.mul_add]
      exact Nat.add_le_add ih (Nat.le_trans (by decide : 48 ≤ 373) (Nat.le_mul_of_pos_right 373 Nat.one_le_two_pow))
  have herr_amp : ∀ n, (1 / 2 : ℝ) ^ s n ≤ 1 / (512 * (m' n : ℝ) ^ 2) := fun n => by
    set m := S.adviceQubits n; set c := Nat.clog 2 (m + 2)
    have hm_le : m ≤ 2 ^ c := by have := Nat.le_pow_clog (by decide : 1 < 2) (m + 2); dsimp [m, c] at *; omega
    have hK_le : 12 * amplifiedRepParam m + 37 ≤ 373 * 2 ^ c := by
      rw [show 12 * amplifiedRepParam m + 37 = 48 * c + 373 by unfold amplifiedRepParam; omega]; exact hlin_pow c
    have hq_le : m' n ≤ 373 * (2 ^ c) ^ 2 := by
      rw [hm'_eq n]; exact (Nat.mul_le_mul hm_le hK_le).trans_eq (by rw [Nat.mul_left_comm, ← Nat.pow_two])
    have hexp : 2 ^ 31 * (2 ^ c) ^ 4 = 2 ^ s n := by
      rw [show s n = 31 + c * 4 by unfold s amplifiedRepParam; dsimp only [m, c]; omega, Nat.pow_add, Nat.pow_mul]
    have hmul_nat : 512 * m' n ^ 2 ≤ 2 ^ s n := ((Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hq_le 2)).trans_eq
      (by rw [mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl, ← mul_assoc, mul_comm 512])).trans
      ((Nat.mul_le_mul_right _ (by decide : 512 * 373 ^ 2 ≤ 2 ^ 31)).trans_eq hexp)
    rw [_root_.one_div_pow, one_div, one_div]; exact inv_anti₀
      (mul_pos (Nat.cast_pos.mpr (by decide)) (pow_pos (by exact_mod_cast hm'_pos n) 2)) (by exact_mod_cast hmul_nat)
  let baseE (x : Word) := circuitOp (wordPrepareGatesAux 0 x ++ S.circuit x.length)
    (singleBitMask (S.adviceQubits x.length + (x.length + S.ancillaQubits x.length)) x.length)
  let hbaseE x : IsPOVMEffect (baseE x) := circuitOp_isPOVMEffect _ _
  refine ⟨⟨S, s, S.cAdv * (48 * S.cAdv + 469), S.dAdv + S.dAdv, hm'_pos, hm'_poly_bound,
    fun n => tensorPowerMatrix (bitsTupleEquiv (S.adviceQubits n) (K n)).symm (S.adviceState n),
    fun n => tensorPowerMatrix_isDensityMatrix _ (S.adviceState_valid n),
    fun x => majorityTensorEffect (bitsTupleEquiv (S.adviceQubits x.length) (K x.length)).symm (baseE x),
    fun x => majorityTensorEffect_isPOVMEffect _ (hbaseE x), fun n => (1 / 2 : ℝ) ^ s n,
    fun _ => pow_nonneg (div_nonneg zero_le_one zero_le_two) _, herr_amp, fun _ => rfl, fun _ => rfl, fun x => ?_⟩⟩
  rw [effectProb_majorityTensorEffect (bitsTupleEquiv (S.adviceQubits x.length) (K x.length)).symm
    (hbaseE x) (S.adviceState_valid x.length)]
  have hbase := S.decides x; have htail_le := two_thirds_eight_ninths_six_pow_le (s x.length)
  have hp_bounds := effectProb_mem_unit (hbaseE x) (S.adviceState_valid x.length)
  exact ⟨fun ht => le_trans (sub_le_sub_left htail_le 1) (real_mgf_majority_lower_bound (k x.length) (hbase.1 ht)
    hp_bounds.2), fun hf => le_trans (real_mgf_majority_upper_bound (k x.length) hp_bounds.1 (hbase.2 hf)) htail_le⟩
/-- `PostBQP/poly` verifier family: classical advice `advice n`, postselection wire `n + advLen n`, output wire `n +
advLen n + 1`. -/
structure PostBQPPolyVerifier (L : Word → Bool) where
  -- Length of classical advice at input length `n`.
  advLen : ℕ → ℕ
  -- Classical advice string at length `n`.
  advice : (n : ℕ) → Word
  -- Advice length matches `advLen n`.
  advice_len : ∀ n, (advice n).length = advLen n
  -- Polynomial coefficient for `advLen`.
  cAdv : ℕ
  -- Polynomial degree for `advLen`.
  dAdv : ℕ
  -- Polynomial advice-size bound `advLen n ≤ cAdv * (n + 1)^dAdv`.
  adv_poly : ∀ n, advLen n ≤ cAdv * (n + 1) ^ dAdv
  -- Ancilla qubit count (`≥ 2`: designated postselection and output wires).
  ancillaQubits : ℕ → ℕ
  -- At least two ancilla qubits (`postQubit = n + advLen n`, `accQubit = n + advLen n + 1`).
  ancilla_pos : ∀ n, 2 ≤ ancillaQubits n
  -- Single polynomial-size circuit per input length `n`.
  circuit : (n : ℕ) → List (QuantumGate (n + advLen n + ancillaQubits n))
  -- Polynomial coefficient for `ancillaQubits` and circuit gate count.
  cGate : ℕ
  -- Polynomial degree for `ancillaQubits` and circuit gate count.
  dGate : ℕ
  -- Polynomial ancilla bound.
  ancilla_poly : ∀ n, ancillaQubits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial gate-count bound.
  circuit_poly : ∀ n, (circuit n).length ≤ cGate * (n + 1) ^ dGate
  -- Strict positive postselection probability and bounded conditional error (`≥ 2/3` vs `≤ 1/3`).
  post_ok : ∀ x : Word, let n := x.length; let q := n + advLen n + ancillaQubits n
    let initCirc : List (QuantumGate q) := wordPrepareGatesAux 0 (x ++ advice n)
    let ψ := fun z : Fin (2 ^ q) => circuitMatrix (initCirc ++ circuit n) z 0
    let postProb := ∑ z : Fin (2 ^ q), if z.val.testBit (n + advLen n) then Complex.normSq (ψ z) else 0
    let accAndPostProb := ∑ z : Fin (2 ^ q), if z.val.testBit (n + advLen n) && z.val.testBit (n + advLen n + 1) then
        Complex.normSq (ψ z) else 0
    0 < postProb ∧ (L x = true → (2 / 3 : ℝ) * postProb ≤ accAndPostProb) ∧
    (L x = false → accAndPostProb ≤ (1 / 3 : ℝ) * postProb)
/-- `PostBQP/poly`: languages decided by a polynomial-size postselected quantum verifier with classical advice. -/
def InPostBQPPoly (L : Word → Bool) : Prop := Nonempty (PostBQPPolyVerifier L)
private lemma effectProb_sq_le {d : ℕ} {E M : Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVMEffect E) (hM : M.PosSemidef) :
    effectProb (E * E) M ≤ effectProb E M := by
  have hR_psd : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hR_sq : CFC.sqrt M * CFC.sqrt M = M := by simpa [sq] using CFC.sq_sqrt M hM.nonneg
  have htr := loewner_trace_re_mono (loewner_conj_mono (povm_sq_properties hE).2.2.1 (CFC.sqrt M))
  have h1 : ∀ X : Matrix (Fin d) (Fin d) ℂ, (CFC.sqrt M * X * (CFC.sqrt M)ᴴ).trace.re = effectProb X M :=
    fun X => by rw [trace_mul_cycle, hR_psd.1.eq, hR_sq, trace_mul_comm]; rfl
  rw [← h1 (E * E), ← h1 E]; exact htr
private noncomputable def ampEffectAt {L : Word → Bool} (A : AmplifiedQuantumAdvice L)
    {n : ℕ} (x : Word) (hx : x.length = n) : Matrix (Fin (2 ^ A.ampQubits n)) (Fin (2 ^ A.ampQubits n)) ℂ :=
      hx ▸ A.ampEffect x
private lemma ampEffectAt_povm {L : Word → Bool} (A : AmplifiedQuantumAdvice L)
    {n : ℕ} (x : Word) (hx : x.length = n) : IsPOVMEffect (ampEffectAt A x hx) := by subst hx; exact A.ampEffect_povm x
private lemma ampEffectAt_decides {L : Word → Bool} (A : AmplifiedQuantumAdvice L) {n : ℕ} (x : Word)
    (hx : x.length = n) :
    (L x = true → 1 - A.err n ≤ effectProb (ampEffectAt A x hx) (A.ampState n)) ∧
    (L x = false → effectProb (ampEffectAt A x hx) (A.ampState n) ≤ A.err n) := by subst hx; exact A.decides_amp x
private noncomputable def stepOpAt {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (xb : Word × Bool) : Matrix (Fin (2 ^ A.ampQubits n)) (Fin (2 ^ A.ampQubits n)) ℂ :=
  if hx : xb.1.length = n then let E := ampEffectAt A xb.1 hx; let F := if xb.2 then E else 1 - E; F * F else 1
private lemma stepOpAt_isPOVM {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (xb : Word × Bool) : IsPOVMEffect (stepOpAt A n xb) := by
  unfold stepOpAt; by_cases hx : xb.1.length = n
  · simp only [hx, ↓reduceDIte]; refine (povm_sq_properties ?_).1; have hE := ampEffectAt_povm A xb.1 hx
    cases hbit : xb.2 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hE.2, by rw [sub_sub_cancel]; exact hE.1⟩
    | true => simp only [↓reduceIte]; exact hE
  · simp only [hx, ↓reduceDIte]; exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
/-- Helper: POVM sequence induced by a list of `(x, b)` postselection steps. -/
noncomputable def prefixStepOp {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (p : List (Word × Bool)) (t : ℕ) : Matrix (Fin (2 ^ A.ampQubits n)) (Fin (2 ^ A.ampQubits n)) ℂ :=
  if ht : t < p.length then stepOpAt A n (p[t]) else 1
private lemma prefixStepOp_isPOVM {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (p : List (Word × Bool)) (t : ℕ) : IsPOVMEffect (prefixStepOp A n p t) := by
  unfold prefixStepOp; by_cases ht : t < p.length
  · simp only [ht, ↓reduceDIte]; exact stepOpAt_isPOVM A n (p[t])
  · simp only [ht, ↓reduceDIte]; exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
private lemma postselectFromMaxMixed_prefix_congr {L : Word → Bool}
    (A : AmplifiedQuantumAdvice L) (n : ℕ) (p₁ p₂ : List (Word × Bool)) :
    ∀ t : ℕ, (∀ s < t, p₁.length > s ∧ p₂.length > s ∧ p₁[s]? = p₂[s]?) →
    postselectFromMaxMixed (prefixStepOp A n p₁) t = postselectFromMaxMixed (prefixStepOp A n p₂) t
  | 0, _ => rfl
  | t + 1, h => by
      have ih := postselectFromMaxMixed_prefix_congr A n p₁ p₂ t fun s hs => h s (Nat.lt_succ_of_lt hs)
      have hts := h t (Nat.lt_succ_self t); have hop : prefixStepOp A n p₁ t = prefixStepOp A n p₂ t := by
        unfold prefixStepOp; simp only [hts.1, hts.2.1, ↓reduceDIte]; have h1 := List.getElem?_eq_getElem hts.1
        rw [Option.some.inj (h1.symm.trans (hts.2.2.trans (List.getElem?_eq_getElem hts.2.1)))]
      dsimp only [postselectFromMaxMixed] at ih ⊢; simp only [seqPostselect, hop, ih]
private def goodAdviceOnLength {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (M : Matrix (Fin (2 ^ A.ampQubits n)) (Fin (2 ^ A.ampQubits n)) ℂ) : Prop :=
  ∀ (x : Word) (hx : x.length = n), (L x = true → (2 / 3 : ℝ) * M.trace.re ≤ effectProb (ampEffectAt A x hx) M) ∧
    (L x = false → effectProb (ampEffectAt A x hx) M ≤ (1 / 3 : ℝ) * M.trace.re)
section GreedyStep
open Classical
private noncomputable def greedyAdviceStep {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ) :
    ℕ → List (Word × Bool)
  | 0 => []
  | k + 1 => let p := greedyAdviceStep A n k; let ρt := postselectFromMaxMixed (prefixStepOp A n p) p.length
      if h : goodAdviceOnLength A n ρt then p else let hx : ∃ x : Word, ¬ (∀ hx : x.length = n,
        (L x = true → (2 / 3 : ℝ) * ρt.trace.re ≤ effectProb (ampEffectAt A x hx) ρt) ∧
        (L x = false → effectProb (ampEffectAt A x hx) ρt ≤ (1 / 3 : ℝ) * ρt.trace.re)) := not_forall.mp h
      p ++ [(Classical.choose hx, L (Classical.choose hx))]
private lemma greedyAdviceStep_invs {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ) :
    ∀ k : ℕ, let p := greedyAdviceStep A n k
      p.length ≤ k ∧ (∀ xb ∈ p, xb.1.length = n ∧ xb.2 = L xb.1) ∧
      (∀ s < p.length, let ρs := postselectFromMaxMixed (prefixStepOp A n p) s
        1 - 2 * A.err n ≤ effectProb (prefixStepOp A n p s) (A.ampState n) ∧
        effectProb (prefixStepOp A n p s) ρs ≤ (2 / 3 : ℝ) * ρs.trace.re) ∧
      (p.length < k → goodAdviceOnLength A n (postselectFromMaxMixed (prefixStepOp A n p) p.length))
  | 0 => ⟨le_refl 0, fun _ h => by simp [greedyAdviceStep] at h,
      fun _ hs => by simp [greedyAdviceStep] at hs, fun h => by simp [greedyAdviceStep] at h⟩
  | k + 1 => by
      rcases greedyAdviceStep_invs A n k with ⟨hlen, hmem, hstep, hdone⟩
      let p := greedyAdviceStep A n k; let ρt := postselectFromMaxMixed (prefixStepOp A n p) p.length
      dsimp only [greedyAdviceStep]; split_ifs with hgood
      · exact ⟨Nat.le_succ_of_le hlen, hmem, hstep, fun _ => hgood⟩
      · have hx : ∃ x : Word, ¬ (∀ hx : x.length = n,
          (L x = true → (2 / 3 : ℝ) * ρt.trace.re ≤ effectProb (ampEffectAt A x hx) ρt) ∧
          (L x = false → effectProb (ampEffectAt A x hx) ρt ≤ (1 / 3 : ℝ) * ρt.trace.re)) := not_forall.mp hgood
        let x := Classical.choose hx; have hx_spec := Classical.choose_spec hx
        have hx_len : x.length = n := by by_contra hne; exact hx_spec fun h => absurd h hne
        have hbad_prop : (L x = true ∧ effectProb (ampEffectAt A x hx_len) ρt < (2 / 3 : ℝ) * ρt.trace.re) ∨
            (L x = false ∧ (1 / 3 : ℝ) * ρt.trace.re < effectProb (ampEffectAt A x hx_len) ρt) := by
          have hneg : ¬ ((L x = true → (2 / 3 : ℝ) * ρt.trace.re ≤ effectProb (ampEffectAt A x hx_len) ρt) ∧
              (L x = false → effectProb (ampEffectAt A x hx_len) ρt ≤ (1 / 3 : ℝ) * ρt.trace.re)) :=
            fun ok => hx_spec fun _ => ok
          rwa [not_and_or, not_imp, not_imp, not_le, not_le] at hneg
        have hcongr_p : ∀ s ≤ p.length, postselectFromMaxMixed (prefixStepOp A n (p ++ [(x, L x)])) s =
            postselectFromMaxMixed (prefixStepOp A n p) s := fun s _ =>
          postselectFromMaxMixed_prefix_congr A n (p ++ [(x, L x)]) p s fun j _ =>
            ⟨by simp; omega, by omega, List.getElem?_append_left (by omega)⟩
        refine ⟨by simp; omega, fun xb hxb => ?_, fun s hs => ?_, fun hlt => ?_⟩
        · rcases List.mem_append.mp hxb with hp | h1; · exact hmem xb hp
          · obtain rfl := List.mem_singleton.mp h1; exact ⟨hx_len, rfl⟩
        · simp only [List.length_append, List.length_singleton] at hs; change s < p.length + 1 at hs
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
          · have heq_op : prefixStepOp A n (p ++ [(x, L x)]) s = prefixStepOp A n p s := by
              unfold prefixStepOp
              simp only [show s < (p ++ [(x, L x)]).length by simp; omega, hlt, ↓reduceDIte,
                List.getElem_append_left hlt]
            rw [heq_op, hcongr_p s hlt.le]; exact hstep s hlt
          · rw [heq]; let E := ampEffectAt A x hx_len; let F := if L x then E else 1 - E
            have hlt' : p.length < (p ++ [(x, L x)]).length := by simp
            have hpt : (p ++ [(x, L x)])[p.length]'hlt' = (x, L x) := by
              rw [List.getElem_append_right (le_refl _)]; simp
            have hnew_op : prefixStepOp A n (p ++ [(x, L x)]) p.length = F * F := by
              unfold prefixStepOp; simp only [hlt', ↓reduceDIte]
              rw [congrArg (stepOpAt A n) hpt]; unfold stepOpAt; simp only [hx_len, ↓reduceDIte]; rfl
            rw [hnew_op, hcongr_p p.length (le_refl _)]
            have hamp_s := ampEffectAt_decides A x hx_len; have hE_x := ampEffectAt_povm A x hx_len
            have hρ₀ := A.ampState_valid n; have hρt := postselectFromMaxMixed_posSemidef (prefixStepOp A n p) p.length
            have hF : IsPOVMEffect F ∧ 1 - A.err n ≤ effectProb F (A.ampState n) ∧
                effectProb F ρt ≤ (2 / 3 : ℝ) * ρt.trace.re := by
              cases hLx : L x
              · simp only [F, hLx, Bool.false_eq_true, ↓reduceIte]
                have hbad : (1 / 3 : ℝ) * ρt.trace.re < effectProb E ρt := by
                  rcases hbad_prop with ⟨ht, _⟩ | ⟨_, hf⟩ <;> [simp [hLx] at ht; exact hf]
                refine ⟨⟨hE_x.2, by rw [sub_sub_cancel]; exact hE_x.1⟩, ?_, ?_⟩
                · have hle := hamp_s.2 hLx; unfold effectProb at hle ⊢
                  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ₀.2, Complex.sub_re, Complex.one_re]
                  exact sub_le_sub_left hle 1
                · unfold effectProb; rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
                  change ρt.trace.re - effectProb E ρt ≤ (2 / 3 : ℝ) * ρt.trace.re
                  have hsub : ρt.trace.re - (2 / 3 : ℝ) * ρt.trace.re = (1 / 3 : ℝ) * ρt.trace.re := by
                    rw [← one_sub_mul]; congr 1; exact sub_eq_of_eq_add (by
                      rw [← add_div, show (1 : ℝ) + 2 = 3 by exact_mod_cast (rfl : 1 + 2 = 3)]
                      exact (div_self (by exact_mod_cast (by decide : 3 ≠ 0))).symm)
                  exact sub_le_comm.mp (hsub ▸ hbad.le)
              · simp only [F, hLx, ↓reduceIte]
                have hbad : effectProb E ρt < (2 / 3 : ℝ) * ρt.trace.re := by
                  rcases hbad_prop with ⟨_, ht⟩ | ⟨hf, _⟩ <;> [exact ht; simp [hLx] at hf]
                exact ⟨hE_x, hamp_s.1 hLx, le_of_lt hbad⟩
            exact ⟨(povm_sq_properties hF.1).2.2.2 hρ₀ hF.2.1, (effectProb_sq_le hF.1 hρt).trans hF.2.2⟩
        · simp only [List.length_append, List.length_singleton] at hlt
          exact False.elim (hgood (hdone (Nat.succ_lt_succ_iff.mp hlt)))
end GreedyStep
private lemma postselectionStepCeiling_le {m' : ℕ} (hm' : 1 ≤ m') :
    (postselectionStepCeiling m' : ℝ) ≤ (18 / 4 : ℝ) * (m' : ℝ) := by
  have h47 : (0 : ℝ) < (4 / 7 : ℝ) := div_pos (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))
  have hlog_pos : (0 : ℝ) < Real.logb 2 (3 / 2 : ℝ) := lt_trans h47 four_sevenths_lt_logb_two_three_halves
  have hm1_pos : (0 : ℝ) < (m' : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m') zero_lt_one
  have hm'_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
  have hlin : ((m' : ℝ) + 1) / (4 / 7 : ℝ) + 1 ≤ (18 / 4 : ℝ) * (m' : ℝ) := by
    have h74 : ((m' : ℝ) + 1) / (4 / 7 : ℝ) + 1 = (7 / 4 : ℝ) * (m' : ℝ) + (11 / 4 : ℝ) := by
      rw [div_div_eq_mul_div, mul_comm, mul_add, mul_one, add_div,
        show (1 : ℝ) = 4 / 4 from (div_self (by exact_mod_cast (by decide : 4 ≠ 0))).symm, add_assoc, ← add_div,
        show (7 : ℝ) + 4 = 11 by exact_mod_cast (rfl : 7 + 4 = 11), ← div_mul_eq_mul_div]
    have h18 : (18 / 4 : ℝ) * (m' : ℝ) = (7 / 4 : ℝ) * (m' : ℝ) + (11 / 4 : ℝ) * (m' : ℝ) := by
      rw [← add_mul, ← add_div, show (7 : ℝ) + 11 = 18 by exact_mod_cast (rfl : 7 + 11 = 18)]
    rw [h74, h18]
    exact add_le_add_right (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg 11) (Nat.cast_nonneg 4)) hm'_ge1) _
  exact (lt_trans (Nat.ceil_lt_add_one (div_nonneg hm1_pos.le hlog_pos.le)) ((add_lt_add_iff_right 1).mpr
    (div_lt_div_of_pos_left hm1_pos h47 four_sevenths_lt_logb_two_three_halves))).le.trans hlin
/-- **Adaptive Postselection Advice-Sequence Theorem (`adaptive_postselection_witness`):** Adaptive postselection from
`I_{2^{m'}} / 2^{m'}` yields `< postselectionStepCeiling m'` steps simulating `ρ_n` on all `x ∈ {0, 1}^n`. -/
theorem adaptive_postselection_witness {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ) :
    ∃ p : List (Word × Bool), p.length < postselectionStepCeiling (A.ampQubits n) ∧
    (∀ xb ∈ p, xb.1.length = n ∧ xb.2 = L xb.1) ∧ let ρT := postselectFromMaxMixed (prefixStepOp A n p) p.length
    0 < ρT.trace.re ∧ ∀ (x : Word) (hx : x.length = n),
    (L x = true → (2 / 3 : ℝ) * ρT.trace.re ≤ effectProb (ampEffectAt A x hx) ρT) ∧
    (L x = false → effectProb (ampEffectAt A x hx) ρT ≤ (1 / 3 : ℝ) * ρT.trace.re) := by
  let m' := A.ampQubits n; let T₀ := postselectionStepCeiling m'
  rcases greedyAdviceStep_invs A n T₀ with ⟨hlen, hmem, hstep, hdone⟩
  let p := greedyAdviceStep A n T₀; have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast A.amp_pos n
  have herr_nn : 0 ≤ 2 * A.err n := mul_nonneg zero_le_two (A.err_nonneg n)
  have herr2 : 2 * A.err n ≤ 1 / (256 * (m' : ℝ) ^ 2) := (mul_le_mul_of_nonneg_left (A.err_amp n) zero_le_two).trans_eq
    (by rw [mul_one_div, show (512 : ℝ) * (m' : ℝ) ^ 2 = 2 * (256 * (m' : ℝ) ^ 2) by
          rw [← mul_assoc, show (2 : ℝ) * 256 = 512 by exact_mod_cast (rfl : 2 * 256 = 512)]]
        nth_rw 1 [← mul_one (2 : ℝ)]; exact mul_div_mul_left 1 _ two_ne_zero)
  have hlt : p.length < T₀ := by
    by_contra hge; have heq : p.length = T₀ := Nat.le_antisymm hlen (Nat.not_lt.mp hge)
    rcases postselection_terminates_within_bound (A.amp_pos n) (prefixStepOp_isPOVM A n p) (A.ampState_valid n)
        herr_nn herr2 (fun s hs => (hstep s (lt_of_lt_of_eq hs heq.symm)).1) with ⟨t, ht, hgt⟩
    exact absurd hgt (not_lt.mpr (hstep t (lt_of_lt_of_eq ht heq.symm)).2)
  have hsqrt_le : Real.sqrt (2 * A.err n) ≤ 1 / (16 * (m' : ℝ)) := Real.sqrt_le_iff.mpr
    ⟨div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg 16) hm'_pos.le), herr2.trans_eq (by
      rw [div_pow, one_pow, mul_pow, show (16 : ℝ) ^ 2 = 256 by exact_mod_cast (rfl : 16 ^ 2 = 256)])⟩
  have hTsqrt : (p.length : ℝ) * Real.sqrt (2 * A.err n) ≤ 9 / 32 := by
    refine (mul_le_mul ((show (p.length : ℝ) ≤ (T₀ : ℝ) by exact_mod_cast hlt.le).trans
      (postselectionStepCeiling_le (A.amp_pos n))) hsqrt_le (Real.sqrt_nonneg _)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg 18) (Nat.cast_nonneg 4)) hm'_pos.le)).trans_eq ?_
    rw [mul_one_div, div_mul_eq_mul_div, div_div, show (4 : ℝ) * (16 * (m' : ℝ)) = (4 * 16) * (m' : ℝ) by ac_rfl,
      mul_div_mul_right _ _ hm'_pos.ne', show (4 : ℝ) * 16 = 64 by exact_mod_cast (rfl : 4 * 16 = 64),
      show (18 : ℝ) = 2 * 9 by exact_mod_cast (rfl : 18 = 2 * 9),
      show (64 : ℝ) = 2 * 32 by exact_mod_cast (rfl : 64 = 2 * 32)]; exact mul_div_mul_left 9 32 two_ne_zero
  have hlt1 : (p.length : ℝ) * Real.sqrt (2 * A.err n) < 1 :=
    lt_of_le_of_lt hTsqrt ((div_lt_one (Nat.cast_pos.mpr (by decide))).mpr (by exact_mod_cast (by decide : 9 < 32)))
  have hsand := loewner_postselection_trace_sandwich (prefixStepOp_isPOVM A n p) (A.ampState_valid n) herr_nn
    p.length hlt1.le (fun s hs => (hstep s hs).1) (fun s hs => (hstep s hs).2)
  exact ⟨p, hlt, hmem, lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr zero_lt_two) _) (sq_pos_of_pos (sub_pos.mpr hlt1)))
    hsand.1, hdone hlt⟩
/-! ### Full `BQP/qpoly ⊆ PostBQP/poly` Coherent Circuit Simulation -/
/-- Work-ancilla qubit count per coherent majority-amplified evaluation (`K * (n + a) + (K + 1)^2 + 1`). -/
def stepWorkQubits (a n K : ℕ) : ℕ := K * (n + a) + (K + 1) * (K + 1) + 1
/-- Total qubit count of the local forward evaluation gadget (`src + adv + stepWork`). -/
def evalFwdQubits (m a n K : ℕ) : ℕ := n + m * K + K * (n + a) + (K + 1) * (K + 1) + 1
/-- Canonical finite product-sum wire equivalence for `evalFwdQubits`. -/
def evalWireEquiv (m a n K : ℕ) : Fin n ⊕ Fin (m * K) ⊕ (Fin K × Fin (n + a)) ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1 ≃
    Fin (evalFwdQubits m a n K) :=
  let e4 : Fin (K * (n + a)) ⊕ Fin ((K + 1) * (K + 1)) ⊕ Fin 1 ≃ Fin (K * (n + a) + (K + 1) * (K + 1) + 1) :=
    (Equiv.sumAssoc _ _ _).symm.trans (((finSumFinEquiv (m := K * (n + a)) (n := (K + 1) * (K + 1))).sumCongr
      (Equiv.refl _)).trans finSumFinEquiv)
  ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr
    ((finProdFinEquiv.sumCongr (finProdFinEquiv.sumCongr (Equiv.refl _))).trans e4) |>.trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (Fin.castOrderIso (by dsimp [evalFwdQubits]; omega)).toEquiv)
private def evalCopySrc (m a n K : ℕ) (rj : Fin (K * n)) : Fin (evalFwdQubits m a n K) :=
  evalWireEquiv m a n K (.inl (finProdFinEquiv.symm rj).2)
private def evalCopyDst (m a n K : ℕ) (rj : Fin (K * n)) : Fin (evalFwdQubits m a n K) :=
  evalWireEquiv m a n K (.inr (.inr (.inl ((finProdFinEquiv.symm rj).1, ⟨(finProdFinEquiv.symm rj).2.val, by omega⟩))))
private lemma evalCopy_disj (m a n K : ℕ) (i j : Fin (K * n)) : evalCopySrc m a n K i ≠ evalCopyDst m a n K j :=
  fun h => by cases (evalWireEquiv m a n K).injective h
private lemma evalCopyDst_inj (m a n K : ℕ) : Function.Injective (evalCopyDst m a n K) := fun i j h => by
  have hinj := (evalWireEquiv m a n K).injective h
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at hinj
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext hinj.1) (Fin.ext hinj.2))
private def circuitSplitEquiv (m n a : ℕ) : Fin (n + a) ⊕ Fin m ≃ Fin (m + (n + a)) :=
  finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_comm (n + a) m)).toEquiv
private def copiesWireEquiv (m a n K : ℕ) :
    Fin K × Fin (m + (n + a)) ⊕ (Fin n ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1) ≃ Fin (evalFwdQubits m a n K) :=
  let e1 : Fin K × Fin (m + (n + a)) ≃ (Fin K × Fin (n + a)) ⊕ Fin (m * K) :=
    ((Equiv.refl _).prodCongr (circuitSplitEquiv m n a).symm).trans
      ((Equiv.prodSumDistrib (Fin K) (Fin (n + a)) (Fin m)).trans ((Equiv.refl _).sumCongr (wirePairEquiv m K)))
  let eRearrange : ((Fin K × Fin (n + a)) ⊕ Fin (m * K)) ⊕ (Fin n ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1) ≃
      Fin n ⊕ Fin (m * K) ⊕ (Fin K × Fin (n + a)) ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1 :=
    ⟨fun | .inl (.inl c) => .inr (.inr (.inl c)) | .inl (.inr v) => .inr (.inl v)
         | .inr (.inl s) => .inl s | .inr (.inr g) => .inr (.inr (.inr g)),
     fun | .inl s => .inr (.inl s) | .inr (.inl v) => .inl (.inr v)
         | .inr (.inr (.inl c)) => .inl (.inl c) | .inr (.inr (.inr g)) => .inr (.inr g),
     by rintro ((_ | _) | (_ | _)) <;> rfl, by rintro (_ | _ | _ | _) <;> rfl⟩
  ((e1.sumCongr (Equiv.refl _)).trans eRearrange).trans (evalWireEquiv m a n K)
private lemma copiesWireEquiv_symm_src (m a n K : ℕ) (j : Fin n) :
    (copiesWireEquiv m a n K).symm (evalWireEquiv m a n K (.inl j)) = .inr (.inl j) :=
  (Equiv.symm_apply_eq _).mpr (by simp [copiesWireEquiv])
private lemma copiesWireEquiv_symm_grid (m a n K : ℕ) (g : Fin (K + 1) × Fin (K + 1)) :
    (copiesWireEquiv m a n K).symm (evalWireEquiv m a n K (.inr (.inr (.inr (.inl g))))) = .inr (.inr (.inl g)) :=
  (Equiv.symm_apply_eq _).mpr (by simp [copiesWireEquiv])
private lemma copiesWireEquiv_symm_tgt (m a n K : ℕ) (t : Fin 1) :
    (copiesWireEquiv m a n K).symm (evalWireEquiv m a n K (.inr (.inr (.inr (.inr t))))) = .inr (.inr (.inr t)) :=
  (Equiv.symm_apply_eq _).mpr (by simp [copiesWireEquiv])
private noncomputable def majDecompEquiv (K : ℕ) : Fin K ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1 ≃ Fin (majTotal K) :=
  ((Equiv.sumAssoc _ _ _).symm.trans ((((Equiv.refl (Fin K)).sumCongr finProdFinEquiv).trans
    finSumFinEquiv).sumCongr (Equiv.refl (Fin 1)))).trans
    (finSumFinEquiv.trans (Fin.castOrderIso (by dsimp [majTotal])).toEquiv)
private lemma majDecompEquiv_inl (K : ℕ) (r : Fin K) : majDecompEquiv K (.inl r) = majInWire K r :=
  Fin.ext (by simp [majDecompEquiv, finSumFinEquiv_apply_left, majInWire])
private lemma majDecompEquiv_grid (K : ℕ) (g : Fin (K + 1) × Fin (K + 1)) :
    majDecompEquiv K (.inr (.inl g)) = majGridWire K g.1 g.2 := by
  apply Fin.ext; change Fin.val (finSumFinEquiv (.inl (finSumFinEquiv (.inr (finProdFinEquiv g))))) = _
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finProdFinEquiv, Equiv.coe_fn_mk,
    majGridWire, Fin.val_castAdd, Fin.val_natAdd]; rw [mul_comm, add_comm g.2.val]
private lemma majDecompEquiv_tgt (K : ℕ) (t : Fin 1) : majDecompEquiv K (.inr (.inr t)) = majTargetWire K := by
  rw [Fin.eq_zero t]; exact Fin.ext (by simp [majDecompEquiv, finSumFinEquiv_apply_right, majTargetWire])
private def majLiftOutEquiv (a n K : ℕ) (ha : 1 ≤ a) :
    Fin K ⊕ (Fin K × { j : Fin (n + a) // j.val ≠ n }) ≃ Fin K × Fin (n + a) :=
  ⟨fun | .inl r => (r, ⟨n, by omega⟩) | .inr (r, j) => (r, j.1),
   fun (r, j) => if hj : j.val = n then .inl r else .inr (r, ⟨j, hj⟩),
   fun | .inl r => by simp | .inr (r, j) => by simp [j.2],
   fun (r, j) => by by_cases hj : j.val = n <;> simp [hj, Fin.ext_iff]⟩
private noncomputable def majLiftEquiv (m a n K : ℕ) (ha : 1 ≤ a) :
    Fin (majTotal K) ⊕ (Fin n ⊕ Fin (m * K) ⊕ (Fin K × { j : Fin (n + a) // j.val ≠ n })) ≃
      Fin (evalFwdQubits m a n K) :=
  let eOut := majLiftOutEquiv a n K ha
  let eMid : (Fin K ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1) ⊕
      (Fin n ⊕ Fin (m * K) ⊕ (Fin K × { j : Fin (n + a) // j.val ≠ n })) ≃
      Fin n ⊕ Fin (m * K) ⊕ (Fin K × Fin (n + a)) ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1 :=
    ⟨fun | .inl (.inl r) => .inr (.inr (.inl (eOut (.inl r)))) | .inl (.inr (.inl g)) => .inr (.inr (.inr (.inl g)))
         | .inl (.inr (.inr t)) => .inr (.inr (.inr (.inr t))) | .inr (.inl s) => .inl s
         | .inr (.inr (.inl v)) => .inr (.inl v) | .inr (.inr (.inr rj)) => .inr (.inr (.inl (eOut (.inr rj)))),
     fun | .inl s => .inr (.inl s) | .inr (.inl v) => .inr (.inr (.inl v))
         | .inr (.inr (.inl c)) => match eOut.symm c with | .inl r => .inl (.inl r) | .inr rj => .inr (.inr (.inr rj))
         | .inr (.inr (.inr (.inl g))) => .inl (.inr (.inl g)) | .inr (.inr (.inr (.inr t))) => .inl (.inr (.inr t)),
     by rintro ((_ | (_ | _)) | (_ | (_ | _))) <;> simp [Equiv.symm_apply_apply],
     fun | .inl _ | .inr (.inl _) | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr _))) => rfl
         | .inr (.inr (.inl c)) => by rcases eOut.surjective c with ⟨(_ | _), rfl⟩ <;> simp [Equiv.symm_apply_apply]⟩
  (((majDecompEquiv K).symm.sumCongr (Equiv.refl _)).trans eMid).trans (evalWireEquiv m a n K)
private lemma majLift_inl_inj (m a n K : ℕ) (ha : 1 ≤ a) :
    Function.Injective (fun i : Fin (majTotal K) => majLiftEquiv m a n K ha (.inl i)) :=
  fun _ _ h => Sum.inl.inj ((majLiftEquiv m a n K ha).injective h)
private lemma majLift_symm_src (m a n K : ℕ) (ha : 1 ≤ a) (j : Fin n) :
    (majLiftEquiv m a n K ha).symm (evalWireEquiv m a n K (.inl j)) = .inr (.inl j) := (Equiv.symm_apply_eq _).mpr rfl
private lemma majLift_symm_adv (m a n K : ℕ) (ha : 1 ≤ a) (i : Fin (m * K)) :
    (majLiftEquiv m a n K ha).symm (evalWireEquiv m a n K (.inr (.inl i))) = .inr (.inr (.inl i)) :=
  (Equiv.symm_apply_eq _).mpr rfl
private lemma majLift_symm_copy_n (m a n K : ℕ) (ha : 1 ≤ a) (r : Fin K) :
    (majLiftEquiv m a n K ha).symm (evalWireEquiv m a n K (.inr (.inr (.inl (r, ⟨n, by omega⟩))))) =
    .inl (majInWire K r) := by
  rw [← majDecompEquiv_inl]; exact (Equiv.symm_apply_eq _).mpr (by simp [majLiftEquiv, Equiv.symm_apply_apply]; rfl)
private lemma majLift_symm_copy_ne (m a n K : ℕ) (ha : 1 ≤ a) (r : Fin K) (i : Fin (n + a)) (hin : i.val ≠ n) :
    (majLiftEquiv m a n K ha).symm (evalWireEquiv m a n K (.inr (.inr (.inl (r, i))))) =
    .inr (.inr (.inr (r, ⟨i, hin⟩))) := (Equiv.symm_apply_eq _).mpr rfl
private lemma majLift_symm_grid (m a n K : ℕ) (ha : 1 ≤ a) (g : Fin (K + 1) × Fin (K + 1)) :
    (majLiftEquiv m a n K ha).symm (evalWireEquiv m a n K (.inr (.inr (.inr (.inl g))))) =
    .inl (majGridWire K g.1 g.2) := by
  rw [← majDecompEquiv_grid]; exact (Equiv.symm_apply_eq _).mpr (by simp [majLiftEquiv, Equiv.symm_apply_apply])
private lemma majLift_symm_tgt (m a n K : ℕ) (ha : 1 ≤ a) (t : Fin 1) :
    (majLiftEquiv m a n K ha).symm (evalWireEquiv m a n K (.inr (.inr (.inr (.inr t))))) = .inl (majTargetWire K) := by
  rw [← majDecompEquiv_tgt K t]; exact (Equiv.symm_apply_eq _).mpr (by simp [majLiftEquiv, Equiv.symm_apply_apply])
/-- Canonical forward majority evaluation circuit over `evalFwdQubits`: copies `src` into `K` copies, evaluates
`S.circuit n` in parallel across the `K` copies, and writes `majCircuit K k`. -/
noncomputable def evalFwdCirc {L : Word → Bool} (S : QuantumAdviceSystem L) (k_maj n : ℕ) :
    List (QuantumGate (evalFwdQubits (S.adviceQubits n) (S.ancillaQubits n) n (2 * k_maj + 1))) :=
  let m := S.adviceQubits n; let a := S.ancillaQubits n; let K := 2 * k_maj + 1
  cnotCopy (evalCopySrc m a n K) (evalCopyDst m a n K) (evalCopy_disj m a n K) ++
    tensorSliceCircuit (copiesWireEquiv m a n K) (fun _ => S.circuit n) ++ liftCircuit
    (fun i => majLiftEquiv m a n K (S.ancilla_pos n) (.inl i)) (majLift_inl_inj m a n K (S.ancilla_pos n))
      (majCircuit K k_maj)
/-- Gate-count bound on `evalFwdCirc`. -/
theorem evalFwdCirc_length {L : Word → Bool} (S : QuantumAdviceSystem L) (k_maj n : ℕ) :
    (evalFwdCirc S k_maj n).length ≤ (2 * k_maj + 1) * n + (2 * k_maj + 1) * (S.circuit n).length +
    (10 * (2 * k_maj + 2) ^ 2 + (2 * k_maj + 2)) := by
  have h1 := (cnotCopy_spec (evalCopySrc (S.adviceQubits n) (S.ancillaQubits n) n (2 * k_maj + 1))
    (evalCopyDst _ _ _ _) (evalCopy_disj _ _ _ _) (evalCopyDst_inj _ _ _ _)).2.1
  have h2 := tensorSliceCircuit_length (copiesWireEquiv (S.adviceQubits n) (S.ancillaQubits n) n (2 * k_maj + 1))
    (fun _ => S.circuit n) (B := (S.circuit n).length) (fun _ => le_refl _)
  dsimp only [evalFwdCirc]; rw [List.length_append, List.length_append, h1, liftCircuit, List.length_map]
  exact Nat.add_le_add (Nat.add_le_add_left h2 _) (majCircuit_length (2 * k_maj + 1) k_maj)
private lemma copiesWireEquiv_circuitSplit_spec (m a n K : ℕ)
    (u : Fin (2 ^ (m * K))) (copyAnc : Fin K → Fin (2 ^ (n + a)))
    (s : Fin n → Bool) (grid : Fin (K + 1) × Fin (K + 1) → Bool) (tgt : Bool) : prodSliceEquiv (copiesWireEquiv m a n K)
    (fun r => finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u r, copyAnc r),
    fun | .inl j => s j | .inr (.inl g) => grid g | .inr (.inr _) => tgt) =
    bitsEquiv (evalFwdQubits m a n K) fun q => match (evalWireEquiv m a n K).symm q with
        | .inl j => s j | .inr (.inl i) => (bitsEquiv (m * K)).symm u i
        | .inr (.inr (.inl (r, i))) => (bitsEquiv (n + a)).symm (copyAnc r) i
        | .inr (.inr (.inr (.inl g))) => grid g | .inr (.inr (.inr (.inr _))) => tgt := by
  apply (bitsEquiv (evalFwdQubits m a n K)).symm.injective; funext q
  simp only [prodSliceEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rcases (evalWireEquiv m a n K).surjective q with ⟨j | i | ⟨r, i⟩ | g | t, rfl⟩
  · simp [copiesWireEquiv_symm_src]
  · rcases (wirePairEquiv m K).surjective i with ⟨⟨r, j⟩, rfl⟩
    have he : (copiesWireEquiv m a n K).symm (evalWireEquiv m a n K (.inr (.inl (wirePairEquiv m K (r, j))))) =
        .inl (r, circuitSplitEquiv m n a (.inr j)) :=
          (Equiv.symm_apply_eq _).mpr (by simp [copiesWireEquiv, Equiv.symm_apply_apply])
    have hidx : (circuitSplitEquiv m n a (.inr j)).val = n + a + j.val := by
      simp [circuitSplitEquiv, finSumFinEquiv, Nat.add_comm]
    simp only [Equiv.symm_apply_apply, he]
    change (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u r, copyAnc r)).val.testBit
      (circuitSplitEquiv m n a (.inr j)).val = (bitsEquiv (m * K)).symm u (wirePairEquiv m K (r, j))
    rw [hidx, finPowAddEquiv_testBit, ite_eq_right_iff.mpr (fun _ => by omega), Nat.add_sub_cancel_left]
    simp only [bitsTupleEquiv, bitsEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]; rw [bitsVal_testBit]; simp [j.isLt]
  · have he : (copiesWireEquiv m a n K).symm (evalWireEquiv m a n K (.inr (.inr (.inl (r, i))))) =
        .inl (r, circuitSplitEquiv m n a (.inl i)) :=
          (Equiv.symm_apply_eq _).mpr (by simp [copiesWireEquiv, Equiv.symm_apply_apply])
    simp only [Equiv.symm_apply_apply, he]
    change (finPowAddEquiv m (n + a) _).val.testBit (circuitSplitEquiv m n a (.inl i)).val = _
    rw [show (circuitSplitEquiv m n a (.inl i)).val = i.val by simp [circuitSplitEquiv, finSumFinEquiv],
      finPowAddEquiv_testBit]; simp [i.isLt]; rfl
  (· simp [copiesWireEquiv_symm_grid]); (· simp [copiesWireEquiv_symm_tgt])
private lemma finPowAddEquiv_wordPrepare_zero (m a : ℕ) (w : Word) (u : Fin (2 ^ m)) :
    evalPermCircuit (wordPrepareGatesAux 0 w)
    ((bitsEquiv (m + (w.length + a))).symm (finPowAddEquiv m (w.length + a) (u, 0))) =
    (bitsEquiv (m + (w.length + a))).symm (finPowAddEquiv m (w.length + a) (u,
    bitsEquiv (w.length + a) fun i => if hi : i.val < w.length then w[i.val] else false)) := by
  funext k; rw [evalPermCircuit_wordPrepareGatesAux 0 w (by simp; omega)]
  dsimp [bitsEquiv]; rw [finPowAddEquiv_testBit, finPowAddEquiv_testBit, bitsVal_testBit]
  by_cases hk1 : k.val < w.length + a <;> by_cases hk2 : k.val < w.length <;> first | omega | simp [hk1, hk2]
private lemma packMaj_eq_basisEquiv_majLift (m a n K : ℕ) (ha : 1 ≤ a)
    (s' : Fin n → Bool) (u' : Fin (2 ^ (m * K))) (copyAnc' : Fin K → Fin (2 ^ (n + a)))
    (grid' : Fin (K + 1) × Fin (K + 1) → Bool) (tgt' : Bool) :
    bitsEquiv (evalFwdQubits m a n K) (fun q => match (evalWireEquiv m a n K).symm q with
      | .inl j => s' j | .inr (.inl i) => (bitsEquiv (m * K)).symm u' i
      | .inr (.inr (.inl (r, i))) => (bitsEquiv (n + a)).symm (copyAnc' r) i
      | .inr (.inr (.inr (.inl g))) => grid' g | .inr (.inr (.inr (.inr _))) => tgt') =
    basisEquiv (majLiftEquiv m a n K ha) (bitsEquiv (majTotal K) fun i => match (majDecompEquiv K).symm i with
        | .inl r => (copyAnc' r).val.testBit n | .inr (.inl g) => grid' g | .inr (.inr _) => tgt',
       fun | .inl j => s' j | .inr (.inl i) => (bitsEquiv (m * K)).symm u' i
           | .inr (.inr (r, j)) => (bitsEquiv (n + a)).symm (copyAnc' r) j.1) := by
  apply (bitsEquiv (evalFwdQubits m a n K)).symm.injective; funext q
  simp only [basisEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rcases (evalWireEquiv m a n K).surjective q with ⟨j | i | ⟨r, i⟩ | g | t, rfl⟩ <;> simp only [Equiv.symm_apply_apply]
  (· rw [majLift_symm_src]); (· rw [majLift_symm_adv])
  · by_cases hin : i.val = n
    · rw [show i = ⟨n, Nat.lt_add_of_pos_right ha⟩ from Fin.ext hin, majLift_symm_copy_n m a n K ha r]
      dsimp only; rw [← majDecompEquiv_inl, Equiv.symm_apply_apply]; rfl
    · rw [majLift_symm_copy_ne m a n K ha r i hin]
  · rw [majLift_symm_grid m a n K ha g]; dsimp only; rw [← majDecompEquiv_grid, Equiv.symm_apply_apply]
  · rw [majLift_symm_tgt m a n K ha t]; dsimp only; rw [← majDecompEquiv_tgt K t, Equiv.symm_apply_apply]
private lemma evalFwdCirc_matrix_spec {L : Word → Bool} (S : QuantumAdviceSystem L) (k_maj n : ℕ)
    (w : Word) (hw : w.length = n) :
    let m := S.adviceQubits n; let a := S.ancillaQubits n; let K := 2 * k_maj + 1
    let wFun : Fin n → Bool := fun j => w[j.val]; let eOut := evalWireEquiv m a n K
    ∀ (s' : Fin n → Bool) (u' u : Fin (2 ^ (m * K))) (copyAnc' : Fin K → Fin (2 ^ (n + a)))
      (grid' : Fin (K + 1) × Fin (K + 1) → Bool) (tgt' : Bool),
      let y := bitsEquiv (evalFwdQubits m a n K) fun q => match eOut.symm q with
        | .inl j => s' j | .inr (.inl i) => (bitsEquiv (m * K)).symm u' i
        | .inr (.inr (.inl (r, i))) => (bitsEquiv (n + a)).symm (copyAnc' r) i
        | .inr (.inr (.inr (.inl g))) => grid' g | .inr (.inr (.inr (.inr _))) => tgt'
      let x₀ := bitsEquiv (evalFwdQubits m a n K) fun q => match eOut.symm q with
        | .inl j => wFun j | .inr (.inl i) => (bitsEquiv (m * K)).symm u i
        | .inr (.inr (.inl _)) => false | .inr (.inr (.inr (.inl _))) => false | .inr (.inr (.inr (.inr _))) => false
      let baseC := wordPrepareGatesAux 0 w ++ S.circuit n
      let majOut := decide (k_maj + 1 ≤ (Finset.univ.filter fun r : Fin K => (copyAnc' r).val.testBit n = true).card)
      circuitMatrix (evalFwdCirc S k_maj n) y x₀ =
        (if s' = wFun ∧ (∀ g, grid' g = false) ∧ tgt' = majOut then (1 : ℂ) else 0) * ∏ r : Fin K, circuitMatrix baseC
            (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u' r, copyAnc' r))
            (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u r, 0)) := by
  subst hw; intro m a K wFun eOut s' u' u copyAnc' grid' tgt' y x₀ baseC majOut
  let ha := S.ancilla_pos w.length; let eC := copiesWireEquiv m a w.length K; let eM := majLiftEquiv m a w.length K ha
  let copyP := cnotCopy (evalCopySrc m a w.length K) (evalCopyDst m a w.length K) (evalCopy_disj m a w.length K)
  have hcopy_spec := cnotCopy_spec (evalCopySrc m a w.length K) (evalCopyDst m a w.length K)
    (evalCopy_disj m a w.length K) (evalCopyDst_inj m a w.length K)
  let copiesC := tensorSliceCircuit eC (fun _ => S.circuit w.length)
  let majC := liftCircuit (fun i => eM (.inl i)) (majLift_inl_inj m a w.length K ha) (majCircuit K k_maj)
  let wAnc : Fin (2 ^ (w.length + a)) :=
    bitsEquiv (w.length + a) fun i => if hi : i.val < w.length then wFun ⟨i.val, hi⟩ else false
  let pack0 (u₀ : Fin (2 ^ (m * K))) (ca₀ : Fin K → Fin (2 ^ (w.length + a))) :=
    bitsEquiv (evalFwdQubits m a w.length K) fun q => match eOut.symm q with
      | .inl j => wFun j | .inr (.inl i) => (bitsEquiv (m * K)).symm u₀ i
      | .inr (.inr (.inl (r, i))) => (bitsEquiv (w.length + a)).symm (ca₀ r) i | _ => false
  have hpack_prod : ∀ u₀ ca₀, pack0 u₀ ca₀ = prodSliceEquiv eC
      (fun r => finPowAddEquiv m (w.length + a) ((bitsTupleEquiv m K).symm u₀ r, ca₀ r),
      fun | .inl j => wFun j | .inr (.inl _) => false | .inr (.inr _) => false) := fun u₀ ca₀ => by
    symm; refine Eq.trans ?_
      ((copiesWireEquiv_circuitSplit_spec m a w.length K u₀ ca₀ wFun (fun _ => false) false).trans ?_)
    · dsimp only [eC]; congr 2; funext x; rcases x with _ | _ | _ <;> rfl
    · exact congrArg (bitsEquiv _) (funext fun q => by
        rcases (evalWireEquiv m a w.length K).surjective q with ⟨(_ | _ | _ | _ | _), rfl⟩ <;>
          simp [eOut, Equiv.symm_apply_apply])
  let x₁ := pack0 u (fun _ => wAnc); let kTgt := pack0 u' copyAnc'
  have hcopy_perm : evalPermCircuit copyP ((bitsEquiv _).symm x₀) = (bitsEquiv _).symm x₁ := by
    funext q; dsimp only [x₁, pack0]; rw [Equiv.symm_apply_apply]
    rcases eOut.surjective q with ⟨(_ | _ | ⟨r, i⟩ | _ | _), rfl⟩
    · rw [(hcopy_spec.2.2 _).2 _ fun _ h => by cases eOut.injective h]; simp [eOut]
    · rw [(hcopy_spec.2.2 _).2 _ fun _ h => by cases eOut.injective h]; simp [eOut]
    · by_cases hi : i.val < w.length
      · have hq : eOut (.inr (.inr (.inl (r, i)))) =
            evalCopyDst m a w.length K (finProdFinEquiv (r, ⟨i.val, hi⟩)) := by simp [evalCopyDst, eOut]
        rw [hq, (hcopy_spec.2.2 _).1]; simp [evalCopySrc, evalCopyDst, wAnc, eOut, hi]
      · rw [(hcopy_spec.2.2 _).2 _ fun u hu => by
          have hinj := eOut.injective hu; simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at hinj
          exact hi (hinj.2 ▸ (finProdFinEquiv.symm u).2.isLt)]; simp [wAnc, eOut, hi]
    · rw [(hcopy_spec.2.2 _).2 _ fun _ h => by cases eOut.injective h]; simp [eOut]
    · rw [(hcopy_spec.2.2 _).2 _ fun _ h => by cases eOut.injective h]; simp [eOut]
  have hcopy_copies : ∀ k, circuitMatrix (copyP ++ copiesC) k x₀ = circuitMatrix copiesC k x₁ := fun k => by
    rw [circuitMatrix_append, Matrix.mul_apply]
    have hcl : ∀ q, circuitMatrix copyP q x₀ = if x₁ = q then 1 else 0 := fun q => by
      rw [circuitMatrix_classical copyP hcopy_spec.1 q x₀, hcopy_perm, Equiv.apply_symm_apply]
    simp [hcl]
  have hbase_eq : ∀ u'_r c'_r u_r, circuitMatrix baseC (finPowAddEquiv m (w.length + a) (u'_r, c'_r))
      (finPowAddEquiv m (w.length + a) (u_r, 0)) = circuitMatrix (S.circuit w.length)
      (finPowAddEquiv m (w.length + a) (u'_r, c'_r))
      (finPowAddEquiv m (w.length + a) (u_r, wAnc)) := fun u'_r c'_r u_r => by
    dsimp [baseC]; rw [circuitMatrix_append, Matrix.mul_apply]; let xwp := finPowAddEquiv m (w.length + a) (u_r, wAnc)
    have hcl : ∀ k, circuitMatrix (wordPrepareGatesAux 0 w) k (finPowAddEquiv m (w.length + a) (u_r, 0)) =
        if xwp = k then 1 else 0 := fun k => by
      rw [circuitMatrix_classical _ (wordPrepareGatesAux_classical 0 w) k _, finPowAddEquiv_wordPrepare_zero m a w u_r]
      congr 2; apply (bitsEquiv (m + (w.length + a))).symm.injective; simp only [Equiv.symm_apply_apply, xwp, wAnc]; rfl
    simp [hcl]; rfl
  have hy_eq : y = basisEquiv eM (bitsEquiv (majTotal K) fun i => match (majDecompEquiv K).symm i with
        | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl g) => grid' g | .inr (.inr _) => tgt',
       fun | .inl j => s' j | .inr (.inl i) => (bitsEquiv (m * K)).symm u' i
           | .inr (.inr (r, j)) => (bitsEquiv (w.length + a)).symm (copyAnc' r) j.1) :=
    (congrArg (bitsEquiv _) (funext fun q => by
      rcases (evalWireEquiv m a w.length K).symm q with _ | _ | ⟨_, _⟩ | _ | _ <;> rfl)).trans
      ((packMaj_eq_basisEquiv_majLift m a w.length K ha s' u' copyAnc' grid' tgt').trans
      (congrArg (basisEquiv eM) (Prod.ext rfl (funext fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl))))
  have hkTgt_maj : kTgt = basisEquiv eM (bitsEquiv (majTotal K) fun i => match (majDecompEquiv K).symm i with
        | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl _) => false | .inr (.inr _) => false,
       fun | .inl j => wFun j | .inr (.inl i) => (bitsEquiv (m * K)).symm u' i
           | .inr (.inr (r, j)) => (bitsEquiv (w.length + a)).symm (copyAnc' r) j.1) :=
    (congrArg (bitsEquiv _) (funext fun q => by
      rcases (evalWireEquiv m a w.length K).symm q with _ | _ | ⟨_, _⟩ | _ | _ <;> rfl)).trans
      ((packMaj_eq_basisEquiv_majLift m a w.length K ha wFun u' copyAnc' (fun _ => false) false).trans
      (congrArg (basisEquiv eM) (Prod.ext rfl (funext fun x => by rcases x with _ | _ | ⟨_, _⟩ <;> rfl))))
  have hperm_kTgt : evalPermCircuit (majCircuit K k_maj) (fun i => match (majDecompEquiv K).symm i with
        | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl _) => false | .inr (.inr _) => false) =
      fun i => match (majDecompEquiv K).symm i with
        | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl _) => false | .inr (.inr _) => majOut := by
    let f₀ : Fin (majTotal K) → Bool := fun i => match (majDecompEquiv K).symm i with
      | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl _) => false | .inr (.inr _) => false
    have hspec := majCircuit_spec K k_maj f₀ fun a₀ b₀ => by
      simp [f₀, ← majDecompEquiv_grid K (a₀, b₀), Equiv.symm_apply_apply]
    funext i; rcases (majDecompEquiv K).surjective i with ⟨r | g | t, rfl⟩ <;> simp only [Equiv.symm_apply_apply]
    · rw [majDecompEquiv_inl, hspec.1 r]; simp [f₀, ← majDecompEquiv_inl, Equiv.symm_apply_apply]
    · rw [majDecompEquiv_grid, hspec.2.1 g.1 g.2]
    · rw [majDecompEquiv_tgt, hspec.2.2, show f₀ (majTargetWire K) = false by
        simp [f₀, ← majDecompEquiv_tgt K 0, Equiv.symm_apply_apply], Bool.false_xor]
      simp [majOut, f₀, ← majDecompEquiv_inl, Equiv.symm_apply_apply]
  have hmaj_split : circuitMatrix (evalFwdCirc S k_maj w.length) y x₀ =
      if s' = wFun ∧ (∀ g, grid' g = false) ∧ tgt' = majOut then circuitMatrix copiesC kTgt x₁ else 0 := by
    dsimp only [evalFwdCirc]; rw [circuitMatrix_append, Matrix.mul_apply]
    change ∑ k, circuitMatrix majC y k * circuitMatrix (copyP ++ copiesC) k x₀ = _
    rw [Finset.sum_congr rfl fun k _ => by rw [hcopy_copies k]]
    have hzt : ∀ k, circuitMatrix majC y k * circuitMatrix copiesC k x₁ ≠ 0 →
        s' = wFun ∧ (∀ g, grid' g = false) ∧ tgt' = majOut ∧ k = kTgt := fun k hk => by
      rcases (basisEquiv eM).surjective k with ⟨⟨k₁, k₂⟩, rfl⟩
      rcases (prodSliceEquiv eC).surjective (basisEquiv eM (k₁, k₂)) with ⟨⟨zk, rk⟩, hk_eq⟩
      rw [hy_eq, circuitMatrix_liftCircuit eM (majCircuit K k_maj)] at hk
      split_ifs at hk with hk2 <;> [skip; exact absurd (by simp) hk]
      dsimp only [x₁] at hk; rw [← hk_eq, hpack_prod u (fun _ => wAnc), tensorSliceCircuit_matrix] at hk
      split_ifs at hk with hrk <;> [skip; exact absurd (by simp) hk]
      have hkg : ∀ a₀ b₀, (bitsEquiv (majTotal K)).symm k₁ (majGridWire K a₀ b₀) = false := fun a₀ b₀ => by
        have hb1 := congrArg (fun z => (bitsEquiv _).symm z (eM (.inl (majGridWire K a₀ b₀)))) hk_eq
        simp only [basisEquiv, prodSliceEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at hb1
        have hg1 : eM (.inl (majGridWire K a₀ b₀)) = eOut (.inr (.inr (.inr (.inl (a₀, b₀))))) :=
          ((Equiv.symm_apply_eq eM).mp (majLift_symm_grid m a w.length K ha (a₀, b₀))).symm
        rw [hg1, copiesWireEquiv_symm_grid, hrk] at hb1; exact hb1.symm
      have hkt : (bitsEquiv (majTotal K)).symm k₁ (majTargetWire K) = false := by
        have hb1 := congrArg (fun z => (bitsEquiv _).symm z (eM (.inl (majTargetWire K)))) hk_eq
        simp only [basisEquiv, prodSliceEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at hb1
        have ht1 : eM (.inl (majTargetWire K)) = eOut (.inr (.inr (.inr (.inr 0)))) :=
          ((Equiv.symm_apply_eq eM).mp (majLift_symm_tgt m a w.length K ha 0)).symm
        rw [ht1, copiesWireEquiv_symm_tgt, hrk] at hb1; exact hb1.symm
      rw [circuitMatrix_classical _ (majCircuit_classical K k_maj)] at hk
      split_ifs at hk with hperm <;> [skip; exact absurd (by simp) hk]
      have heval := congrArg (bitsEquiv (majTotal K)).symm hperm; rw [Equiv.symm_apply_apply] at heval
      have hspec := majCircuit_spec K k_maj ((bitsEquiv (majTotal K)).symm k₁) hkg
      have hs'_eq : s' = wFun := funext fun j => by
        have h1 := congrArg (fun z => (bitsEquiv _).symm z (eOut (.inl j))) hk_eq
        simp only [basisEquiv, prodSliceEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at h1
        rw [majLift_symm_src, copiesWireEquiv_symm_src, hrk, ← hk2] at h1; exact h1.symm
      have hgrid0 : ∀ g, grid' g = false := fun g => by
        have h1 := congrArg (fun f => f (majGridWire K g.1 g.2)) heval
        rw [hspec.2.1 g.1 g.2, ← majDecompEquiv_grid] at h1; simpa using h1.symm
      have hin_eq : ∀ r : Fin K, (bitsEquiv (majTotal K)).symm k₁ (majInWire K r) = (copyAnc' r).val.testBit w.length :=
        fun r => by
          have h1 := congrArg (· (majInWire K r)) heval; rw [hspec.1 r, ← majDecompEquiv_inl] at h1; simpa using h1
      have htgt_eq : tgt' = majOut := by
        have h1 := congrArg (fun f => f (majTargetWire K)) heval
        rw [hspec.2.2, hkt, Bool.false_xor, ← majDecompEquiv_tgt K 0] at h1
        simp only [Equiv.symm_apply_apply, hin_eq] at h1; exact h1.symm
      refine ⟨hs'_eq, hgrid0, htgt_eq, (bitsEquiv _).symm.injective (funext fun q => ?_)⟩
      rcases eOut.surjective q with ⟨j | i | ⟨r, i⟩ | g | t, rfl⟩ <;> dsimp only [kTgt, pack0, eC, eM, eOut]
      · rw [← hk_eq]; simp [eC, prodSliceEquiv, copiesWireEquiv_symm_src, hrk, Equiv.symm_apply_apply]
      · simp only [basisEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, majLift_symm_adv, ← hk2]
      · by_cases hin : i.val = w.length
        · obtain rfl : i = ⟨w.length, Nat.lt_add_of_pos_right ha⟩ := Fin.ext hin
          simp only [basisEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, majLift_symm_copy_n, hin_eq r]; rfl
        · simp only [basisEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
            majLift_symm_copy_ne m a w.length K ha r i hin, ← hk2]
      · rw [← hk_eq]; simp [eC, prodSliceEquiv, copiesWireEquiv_symm_grid, hrk, Equiv.symm_apply_apply]
      · rw [← hk_eq]; simp [eC, prodSliceEquiv, copiesWireEquiv_symm_tgt, hrk, Equiv.symm_apply_apply]
    by_cases hgood : s' = wFun ∧ (∀ g, grid' g = false) ∧ tgt' = majOut
    · simp only [hgood]; rw [← Finset.sum_subset (Finset.subset_univ {kTgt}) (fun k _ hk => by
        simp only [Finset.mem_singleton] at hk; by_contra hne; exact hk (hzt k hne).2.2.2), Finset.sum_singleton]
      rcases hgood with ⟨rfl, hgrid0, rfl⟩; rw [hy_eq, hkTgt_maj, circuitMatrix_liftCircuit eM (majCircuit K k_maj)]
      simp only [↓reduceIte, circuitMatrix_classical _ (majCircuit_classical K k_maj), Equiv.symm_apply_apply]
      have hgrid_eq : (fun i => match (majDecompEquiv K).symm i with
          | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl g) => grid' g | .inr (.inr _) => majOut) =
          (fun i => match (majDecompEquiv K).symm i with
            | .inl r => (copyAnc' r).val.testBit w.length | .inr (.inl _) => false | .inr (.inr _) => majOut) :=
        funext fun i => by rcases (majDecompEquiv K).symm i with _ | g | _ <;> simp [hgrid0]
      rw [hperm_kTgt, hgrid_eq]; simp
    · simp only [hgood]; exact Finset.sum_eq_zero fun k _ => by
        by_contra hne; have ⟨h1, h2, h3, _⟩ := hzt k hne; exact hgood ⟨h1, h2, h3⟩
  rw [hmaj_split]; by_cases hgood : s' = wFun ∧ (∀ g, grid' g = false) ∧ tgt' = majOut
  · rcases hgood with ⟨rfl, hgrid0, rfl⟩
    simp only [hgrid0, forall_const, and_true, ↓reduceIte, one_mul]; dsimp only [kTgt, x₁]
    rw [hpack_prod u' copyAnc', hpack_prod u (fun _ => wAnc), tensorSliceCircuit_matrix]
    simp only [↓reduceIte, one_mul]; exact Finset.prod_congr rfl fun r _ => (hbase_eq _ _ _).symm
  · simp only [hgood, ↓reduceIte, zero_mul]
private lemma ampEffect_eq_feynman_sum {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (w : Word) (hw : w.length = n) (b : Bool) (v u : Fin (2 ^ A.ampQubits n)) :
    let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n
    let k_maj := 6 * A.repParam n; let K := A.copyCount n; let baseC := wordPrepareGatesAux 0 w ++ S.circuit n
    (∑ u' : Fin (2 ^ A.ampQubits n), ∑ copyAnc' : Fin K → Fin (2 ^ (n + a)), if decide (k_maj + 1 ≤
          (Finset.univ.filter fun r : Fin K => (copyAnc' r).val.testBit n = true).card) = b then
        star (∏ r : Fin K, circuitMatrix baseC (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u' r, copyAnc' r))
            (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm v r, 0))) *
          (∏ r : Fin K, circuitMatrix baseC (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u' r, copyAnc' r))
            (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u r, 0)))
      else 0) =
    (if b then ampEffectAt A w hw else 1 - ampEffectAt A w hw) v u := by
  subst hw; intro S m a k_maj K baseC; change _ = (if b then A.ampEffect w else 1 - A.ampEffect w) v u
  let Qw := m + (w.length + a); let fp := finPowAddEquiv m (w.length + a)
  let baseE := circuitOp baseC (singleBitMask Qw w.length); let eOut := bitsTupleEquiv m K
  let D : Matrix (Fin (2 ^ Qw)) (Fin (2 ^ Qw)) ℂ :=
    Matrix.diagonal (fun k => if singleBitMask Qw w.length k then (1 : ℂ) else 0)
  have hM_anc : ∀ (M : Matrix (Fin (2 ^ Qw)) (Fin (2 ^ Qw)) ℂ) k w_r, (M * ancillaZeroLift m (w.length + a)) k w_r =
      M k (fp (w_r, 0)) := fun M k w_r => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (fp (w_r, 0))]
    (· simp [ancillaZeroLift, fp]); (· intro j _ hj; simp [ancillaZeroLift, fp, hj.symm])
    · intro h; exact absurd (Finset.mem_univ _) h
  let pairAmp (u'_r : Fin (2 ^ m)) (anc_r : Fin (2 ^ (w.length + a))) (v_r u_r : Fin (2 ^ m)) : ℂ :=
    star (circuitMatrix baseC (fp (u'_r, anc_r)) (fp (v_r, 0))) * circuitMatrix baseC (fp (u'_r, anc_r)) (fp (u_r, 0))
  have hE_eq : ∀ v_r u_r : Fin (2 ^ m), baseE v_r u_r = ∑ k : Fin (2 ^ Qw), if k.val.testBit w.length = true then
        star (circuitMatrix baseC k (fp (v_r, 0))) * circuitMatrix baseC k (fp (u_r, 0)) else 0 := fun v_r u_r => by
    let V := circuitMatrix baseC * ancillaZeroLift m (w.length + a); have hK_eq : baseE = Vᴴ * D * V := by
      dsimp only [baseE, circuitOp, V, D]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hK_eq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
    have hDV : (Vᴴ * D) v_r k = if k.val.testBit w.length = true then star (V k v_r) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · split_ifs with hk <;> simp [D, singleBitMask, Matrix.conjTranspose_apply, hk]
      (· intro j _ hj; simp [D, hj]); (· exact fun h => absurd (Finset.mem_univ _) h)
    rw [hDV]; split_ifs <;> simp [V, hM_anc]
  have hsingle : ∀ (vb : Bool) (v_r u_r : Fin (2 ^ m)), (∑ u'_r, ∑ anc_r,
      if anc_r.val.testBit w.length = vb then pairAmp u'_r anc_r v_r u_r else 0) =
      (if vb then baseE else 1 - baseE) v_r u_r := fun vb v_r u_r => by
    rw [← Fintype.sum_prod_type', show (∑ p : Fin (2 ^ m) × Fin (2 ^ (w.length + a)),
        if p.2.val.testBit w.length = vb then pairAmp p.1 p.2 v_r u_r else 0) = ∑ k : Fin (2 ^ Qw),
        if (fp.symm k).2.val.testBit w.length = vb then
        star (circuitMatrix baseC k (fp (v_r, 0))) * circuitMatrix baseC k (fp (u_r, 0)) else 0 from by
      rw [← Equiv.sum_comp fp.symm]
      exact Finset.sum_congr rfl fun k _ => by simp [pairAmp, fp, Equiv.apply_symm_apply]]
    have hk_bit : ∀ k : Fin (2 ^ Qw), (fp.symm k).2.val.testBit w.length = k.val.testBit w.length := fun k => by
      have ha := S.ancilla_pos w.length; have h := finPowAddEquiv_testBit m (w.length + a) w.length
        (fp.symm k).1 (fp.symm k).2; rw [Equiv.apply_symm_apply] at h
      rw [h, ite_eq_left_iff.mpr (fun hneg => absurd (by omega) hneg)]
    refine (Finset.sum_congr rfl fun k _ => by rw [hk_bit k]).trans ?_; cases vb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hU : (circuitMatrix baseC)ᴴ * circuitMatrix baseC = 1 :=
        Unitary.coe_star_mul_self ⟨circuitMatrix baseC, circuitMatrix_mem_unitary baseC⟩
      have hV_iso : (circuitMatrix baseC * ancillaZeroLift m (w.length + a))ᴴ *
          (circuitMatrix baseC * ancillaZeroLift m (w.length + a)) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (circuitMatrix baseC)ᴴ, hU, Matrix.one_mul,
          ancillaZeroLift_isometry]
      have htot : (∑ k : Fin (2 ^ Qw), star (circuitMatrix baseC k (fp (v_r, 0))) *
          circuitMatrix baseC k (fp (u_r, 0))) = (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) v_r u_r := by
        have h1 := congrArg (fun M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ => M v_r u_r) hV_iso
        rw [Matrix.mul_apply] at h1
        exact (Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply, hM_anc]).trans h1
      rw [Matrix.sub_apply, ← htot, hE_eq v_r u_r, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by cases k.val.testBit w.length <;> simp
    · exact (hE_eq v_r u_r).symm
  let term (u' : Fin (2 ^ (m * K))) (copyAnc' : Fin K → Fin (2 ^ (w.length + a))) : ℂ :=
    star (∏ r : Fin K, circuitMatrix baseC (fp (eOut.symm u' r, copyAnc' r)) (fp (eOut.symm v r, 0))) *
      (∏ r : Fin K, circuitMatrix baseC (fp (eOut.symm u' r, copyAnc' r)) (fp (eOut.symm u r, 0)))
  let popVec (vec : Fin K → Bool) : Bool := decide (k_maj + 1 ≤ (Finset.univ.filter fun r : Fin K => vec r = true).card)
  have hsum_v : ∀ vec : Fin K → Bool, (∑ u' : Fin (2 ^ (m * K)), ∑ copyAnc' : Fin K → Fin (2 ^ (w.length + a)),
      if (fun r : Fin K => (copyAnc' r).val.testBit w.length) = vec then term u' copyAnc' else 0) =
      ∏ r : Fin K, (if vec r then baseE else 1 - baseE) (eOut.symm v r) (eOut.symm u r) := fun vec => by
    rw [← Equiv.sum_comp eOut]; let eqP : (Fin K → Fin (2 ^ m)) × (Fin K → Fin (2 ^ (w.length + a))) ≃
      (Fin K → Fin (2 ^ m) × Fin (2 ^ (w.length + a))) :=
      ⟨fun (f, g) r => (f r, g r), fun h => (fun r => (h r).1, fun r => (h r).2), fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    have hprod_eq : (∑ us : Fin K → Fin (2 ^ m), ∑ anc : Fin K → Fin (2 ^ (w.length + a)),
        if (fun r : Fin K => (anc r).val.testBit w.length) = vec then term (eOut us) anc else 0) =
        ∑ p : Fin K → Fin (2 ^ m) × Fin (2 ^ (w.length + a)), ∏ r : Fin K, if (p r).2.val.testBit w.length = vec r then
        pairAmp (p r).1 (p r).2 (eOut.symm v r) (eOut.symm u r) else 0 := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqP.symm]; refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hvec : (fun r : Fin K => (p r).2.val.testBit w.length) = vec
      · simp only [eqP, Equiv.coe_fn_symm_mk, term, Equiv.symm_apply_apply, ↓reduceIte, congrFun hvec, star_prod,
          ← Finset.prod_mul_distrib]; rfl
      · obtain ⟨r₀, hr₀⟩ : ∃ r : Fin K, (p r).2.val.testBit w.length ≠ vec r := by
          by_contra hall; push Not at hall; exact hvec (funext hall)
        simp only [eqP, Equiv.coe_fn_symm_mk, hvec, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])).symm
    rw [hprod_eq, ← Fintype.prod_sum fun (r : Fin K) (ab : Fin (2 ^ m) × Fin (2 ^ (w.length + a))) =>
      if ab.2.val.testBit w.length = vec r then pairAmp ab.1 ab.2 (eOut.symm v r) (eOut.symm u r) else 0]
    exact Finset.prod_congr rfl
      fun r _ => (Fintype.sum_prod_type _).trans (hsingle (vec r) (eOut.symm v r) (eOut.symm u r))
  have hpart : (∑ u' : Fin (2 ^ (m * K)), ∑ copyAnc' : Fin K → Fin (2 ^ (w.length + a)),
      if popVec (fun r => (copyAnc' r).val.testBit w.length) = b then term u' copyAnc' else 0) =
      ∑ vec : Fin K → Bool, if popVec vec = b then
      ∏ r : Fin K, (if vec r then baseE else 1 - baseE) (eOut.symm v r) (eOut.symm u r) else 0 := by
    trans ∑ u' : Fin (2 ^ (m * K)), ∑ vec : Fin K → Bool, if popVec vec = b then
        ∑ copyAnc' : Fin K → Fin (2 ^ (w.length + a)),
          if (fun r => (copyAnc' r).val.testBit w.length) = vec then term u' copyAnc' else 0 else 0
    · refine Finset.sum_congr rfl fun u' _ => ?_
      trans ∑ copyAnc' : Fin K → Fin (2 ^ (w.length + a)), ∑ vec : Fin K → Bool, if popVec vec = b then
          if (fun r => (copyAnc' r).val.testBit w.length) = vec then term u' copyAnc' else 0 else 0
      · refine Finset.sum_congr rfl fun copyAnc' _ => ?_
        rw [Finset.sum_eq_single (fun r => (copyAnc' r).val.testBit w.length)]
        · simp
        (· intro _ _ hne; simp [hne.symm]); (· exact fun hm => absurd (Finset.mem_univ _) hm)
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun vec _ => by split_ifs <;> simp
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun vec _ => ?_
      split_ifs with hb; (· rw [← hsum_v vec]); (· simp)
  change (∑ u' : Fin (2 ^ (m * K)), ∑ copyAnc' : Fin K → Fin (2 ^ (w.length + a)),
      if popVec (fun r => (copyAnc' r).val.testBit w.length) = b then term u' copyAnc' else 0) = _
  rw [hpart]; let B : Finset (Fin K → Bool) :=
    Finset.univ.filter fun vec => k_maj + 1 ≤ (Finset.univ.filter fun i : Fin K => vec i = true).card
  have hamp_entry : A.ampEffect w v u = ∑ vec ∈ B, ∏ r : Fin K,
      (if vec r then baseE else 1 - baseE) (eOut.symm v r) (eOut.symm u r) := by
    rw [A.effect_def w, majorityTensorEffect, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => Matrix.of_apply _ v u
  cases b
  · have htot : (∑ vec : Fin K → Bool, ∏ r : Fin K,
      (if vec r then baseE else 1 - baseE) (eOut.symm v r) (eOut.symm u r)) = if v = u then (1 : ℂ) else 0 := by
      rw [(Fintype.prod_sum fun (r : Fin K) (bt : Bool) =>
        (if bt then baseE else 1 - baseE) (eOut.symm v r) (eOut.symm u r)).symm]
      have h1 : ∀ r : Fin K, (∑ bt : Bool, (if bt then baseE else 1 - baseE) (eOut.symm v r) (eOut.symm u r)) =
          (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (eOut.symm v r) (eOut.symm u r) := fun r => by
        rw [Fintype.sum_bool]; simp [Matrix.sub_apply]
      simp only [h1]; by_cases hvu : v = u
      · subst hvu; simp
      · obtain ⟨r₀, hr₀⟩ : ∃ r : Fin K, eOut.symm v r ≠ eOut.symm u r := by
          by_contra hall; push Not at hall; exact hvu (eOut.symm.injective (funext hall))
        simp only [hvu, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    rw [← Finset.sum_filter, show (Finset.univ.filter fun vec : Fin K → Bool => popVec vec = false) = Finset.univ \ B by
      ext vec; simp [B, popVec], Finset.sum_sdiff_eq_sub (Finset.subset_univ B), htot, ← hamp_entry]
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply]
  · simp only [↓reduceIte, hamp_entry, ← Finset.sum_filter]
    rw [show B = Finset.univ.filter fun vec : Fin K → Bool => popVec vec = true by ext vec; simp [B, popVec]]
private def encodeAdviceSeq : List (Word × Bool) → Word
  | [] => [] | (x, b) :: rest => (b :: x) ++ encodeAdviceSeq rest
private lemma encodeAdviceSeq_spec (n : ℕ) : ∀ (p : List (Word × Bool)), (∀ xb ∈ p, xb.1.length = n) →
    (encodeAdviceSeq p).length = p.length * (n + 1) ∧
    (∀ s : Fin p.length, (encodeAdviceSeq p)[s.val * (n + 1)]? = some p[s.val].2) ∧
    (∀ (s : Fin p.length) (j : Fin n), (encodeAdviceSeq p)[s.val * (n + 1) + 1 + j.val]? = p[s.val].1[j.val]?)
  | [], _ => ⟨by simp [encodeAdviceSeq], fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩
  | (x, b) :: rest, hp => by
      have hx : x.length = n := hp (x, b) (by simp); have hpre : (b :: x).length = n + 1 := by simp [hx]
      rcases encodeAdviceSeq_spec n rest (fun xb hxb => hp xb (by simp [hxb])) with ⟨hlen, hbit, hword⟩
      refine ⟨by simp [encodeAdviceSeq, hx, hlen, Nat.succ_mul]; omega, fun s => ?_, fun s j => ?_⟩
      · rcases s with ⟨_ | s, hs⟩
        · simp [encodeAdviceSeq]
        · dsimp only [encodeAdviceSeq]; rw [List.getElem?_append_right (by rw [hpre, Nat.succ_mul]; omega), hpre,
            show (s + 1) * (n + 1) - (n + 1) = s * (n + 1) by rw [Nat.succ_mul]; omega]
          exact hbit ⟨s, Nat.succ_lt_succ_iff.mp hs⟩
      · rcases s with ⟨_ | s, hs⟩
        · dsimp only [encodeAdviceSeq]; rw [List.getElem?_append_left (by simp [hpre]; omega),
            Nat.zero_mul, Nat.zero_add, Nat.add_comm 1 j.val]; simp [hx, j.isLt]
        · dsimp only [encodeAdviceSeq]; rw [List.getElem?_append_right (by rw [hpre, Nat.succ_mul]; omega), hpre,
            show (s + 1) * (n + 1) + 1 + j.val - (n + 1) = s * (n + 1) + 1 + j.val by rw [Nat.succ_mul]; omega]
          exact hword ⟨s, Nat.succ_lt_succ_iff.mp hs⟩ j
/-! ### Flat Coherent Postselection Simulator (`BQP/qpoly ⊆ PostBQP/poly`) -/
private lemma circuitMatrix_uncompute_check {q₁ Q : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (e : Fin q₁ ⊕ R ≃ Fin Q) (C : List (QuantumGate q₁)) (tgt : Fin q₁) (chk bW : R) (hcb : chk ≠ bW)
    (y₁ x₁ : Fin (2 ^ q₁)) (rY rX : R → Bool) (hyc : rY chk = false) (hxc : rX chk = false) :
    let liftC := liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C
    let htc : e (.inl tgt) ≠ e (.inr chk) := fun h => by cases e.injective h
    let hbc : e (.inr bW) ≠ e (.inr chk) := fun h => hcb (Sum.inr.inj (e.injective h)).symm
    circuitMatrix (liftC ++ [.gateCNOT (e (.inl tgt)) (e (.inr chk)) htc,
        .gateCNOT (e (.inr bW)) (e (.inr chk)) hbc] ++ liftC.reverse)
      (basisEquiv e (y₁, rY)) (basisEquiv e (x₁, rX)) =
    if rY = rX then ∑ k₁ : Fin (2 ^ q₁), if (bitsEquiv q₁).symm k₁ tgt = rX bW then
        star (circuitMatrix C k₁ y₁) * circuitMatrix C k₁ x₁ else 0
    else 0 := by
  intro liftC htc hbc; let c12 : List (QuantumGate Q) :=
    [.gateCNOT (e (.inl tgt)) (e (.inr chk)) htc, .gateCNOT (e (.inr bW)) (e (.inr chk)) hbc]
  let upd (k₁ : Fin (2 ^ q₁)) (rK : R → Bool) : R → Bool :=
    Function.update rK chk ((rK chk ^^ (bitsEquiv q₁).symm k₁ tgt) ^^ rK bW)
  have hc12_cl : ∀ g ∈ c12, isClassicalGate g = true := fun g hg => by
    simp only [c12, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> rfl
  have hc12_eval : ∀ k₁ rK, bitsEquiv Q (evalPermCircuit c12 ((bitsEquiv Q).symm (basisEquiv e (k₁, rK)))) =
      basisEquiv e (k₁, upd k₁ rK) := fun k₁ rK => by
    apply (bitsEquiv Q).symm.injective; funext q; rw [Equiv.symm_apply_apply]
    simp only [c12, evalPermCircuit, List.foldl_cons, List.foldl_nil, evalPermBits]
    rcases e.surjective q with ⟨i | r, rfl⟩
    · have hne : e (.inl i) ≠ e (.inr chk) := fun h => by cases e.injective h
      rw [Function.update_of_ne hne, Function.update_of_ne hne, basisEquiv_inl, basisEquiv_inl]
    · by_cases hr : r = chk
      · subst hr; dsimp only [upd]; rw [Function.update_self, Function.update_self, Function.update_of_ne hbc,
          basisEquiv_inr, basisEquiv_inl, basisEquiv_inr, basisEquiv_inr, Function.update_self]
      · have hne : e (.inr r) ≠ e (.inr chk) := fun h => hr (Sum.inr.inj (e.injective h))
        dsimp only [upd]; rw [Function.update_of_ne hne, Function.update_of_ne hne, basisEquiv_inr, basisEquiv_inr,
          Function.update_of_ne hr]
  rw [List.append_assoc, circuitMatrix_append, Matrix.mul_apply, ← Equiv.sum_comp (basisEquiv e), Fintype.sum_prod_type]
  have hrhs : ∀ k₁ rK, circuitMatrix (c12 ++ liftC.reverse) (basisEquiv e (y₁, rY)) (basisEquiv e (k₁, rK)) *
      circuitMatrix liftC (basisEquiv e (k₁, rK)) (basisEquiv e (x₁, rX)) = if rK = rX then
      (if rY = rX ∧ (bitsEquiv q₁).symm k₁ tgt = rX bW then star (circuitMatrix C k₁ y₁) else 0) * circuitMatrix C k₁ x₁
      else 0 := fun k₁ rK => by
    dsimp only [liftC]; rw [circuitMatrix_liftCircuit e C]; by_cases hkx : rK = rX
    · subst hkx; simp only [↓reduceIte]; congr 1; rw [circuitMatrix_append, Matrix.mul_apply, circuitMatrix_reverse]
      have hcl : ∀ z, circuitMatrix c12 z (basisEquiv e (k₁, rK)) = if basisEquiv e (k₁, upd k₁ rK) = z then 1 else 0 :=
        fun z => by rw [circuitMatrix_classical c12 hc12_cl z _, hc12_eval]
      rw [Finset.sum_congr rfl fun z _ => by rw [hcl z, mul_ite, mul_one, mul_zero], Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, circuitMatrix_liftCircuit e C k₁ y₁ _ rY]
      have hiff : upd k₁ rK = rY ↔ rY = rK ∧ (bitsEquiv q₁).symm k₁ tgt = rK bW := ⟨fun h => by
          have hc := congrFun h chk; dsimp only [upd] at hc; rw [Function.update_self, hxc, hyc, Bool.false_xor] at hc
          have hbit : (bitsEquiv q₁).symm k₁ tgt = rK bW := by
            revert hc; cases (bitsEquiv q₁).symm k₁ tgt <;> cases rK bW <;> decide
          refine ⟨funext fun r => if hr : r = chk then by rw [hr, hyc, hxc] else ?_, hbit⟩
          have h1 := congrFun h r; dsimp only [upd] at h1; rw [Function.update_of_ne hr] at h1; exact h1.symm,
        fun ⟨rfl, hbit⟩ => funext fun r => by
          dsimp only [upd]; by_cases hr : r = chk
          · rw [hr, Function.update_self, hbit, hyc, Bool.false_xor, Bool.xor_self]
          · rw [Function.update_of_ne hr]⟩
      by_cases hcond : rY = rK ∧ (bitsEquiv q₁).symm k₁ tgt = rK bW
      (· rw [hiff.mpr hcond]; simp [hcond]); (· simp [hcond, show ¬ (upd k₁ rK = rY) from fun h => hcond (hiff.mp h)])
    · simp only [hkx, ↓reduceIte, mul_zero]
  refine (Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun rK _ => hrhs k₁ rK).trans ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; by_cases hyx : rY = rX
  · subst hyx; simp only [↓reduceIte, true_and]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
  · simp only [hyx, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
private lemma circuitMatrix_classical_row {Q : ℕ} (C : List (QuantumGate Q)) (hC : ∀ g ∈ C, isClassicalGate g = true)
    (z k : Fin (2 ^ Q)) :
    circuitMatrix C z k = if k = bitsEquiv Q (evalPermCircuit C.reverse ((bitsEquiv Q).symm z)) then 1 else 0 := by
  rw [circuitMatrix_classical C hC z k]
  have hrev : ∀ f, evalPermCircuit C (evalPermCircuit C.reverse f) = f := fun f => by
    simpa using evalPermCircuit_reverse C.reverse (fun g hg => hC g (List.mem_reverse.mp hg)) f
  exact if_congr ⟨fun h => by
      have h1 := congrArg (fun u => bitsEquiv Q (evalPermCircuit C.reverse ((bitsEquiv Q).symm u))) h
      rwa [Equiv.symm_apply_apply, evalPermCircuit_reverse C hC, Equiv.apply_symm_apply] at h1,
    fun h => by subst h; rw [Equiv.symm_apply_apply, hrev, Equiv.apply_symm_apply]⟩ rfl rfl
private def stepWorkEquiv (a n K : ℕ) :
    (Fin K × Fin (n + a)) ⊕ (Fin (K + 1) × Fin (K + 1)) ⊕ Fin 1 ≃ Fin (stepWorkQubits a n K) :=
  (finProdFinEquiv.sumCongr (finProdFinEquiv.sumCongr (Equiv.refl _))).trans ((Equiv.sumAssoc _ _ _).symm.trans
    (((finSumFinEquiv (m := K * (n + a)) (n := (K + 1) * (K + 1))).sumCongr (Equiv.refl _)).trans finSumFinEquiv))
private def evalSplitEquiv (m a n K : ℕ) :
    Fin n ⊕ Fin (m * K) ⊕ Fin (stepWorkQubits a n K) ≃ Fin (evalFwdQubits m a n K) :=
  ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (stepWorkEquiv a n K).symm)).trans (evalWireEquiv m a n K)
private lemma evalSplitEquiv_tgt (m a n K : ℕ) :
    evalSplitEquiv m a n K (.inr (.inr ⟨K * (n + a) + (K + 1) * (K + 1), by dsimp [stepWorkQubits]; omega⟩)) =
    evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0)))) :=
  congrArg (evalWireEquiv m a n K ∘ .inr ∘ .inr) ((Equiv.symm_apply_eq (stepWorkEquiv a n K)).mpr (Fin.ext (by
    change K * (n + a) + (K + 1) * (K + 1) =
      Fin.val (finSumFinEquiv ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))) ((Equiv.sumAssoc _ _ _).symm
        ((Equiv.sumCongr finProdFinEquiv (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1)))) (.inr (.inr 0))))))
    simp [Equiv.sumCongr_apply, Equiv.sumAssoc_symm_apply_inr_inr, finSumFinEquiv_apply_right, Fin.val_natAdd])))
private def postAncQubits (m' W T : ℕ) : ℕ := 2 + 2 * m' + T * (W + 1) + W + T * (W + 1)
private def postTotalQubits (m' W n T : ℕ) : ℕ := n + T * (n + 1) + postAncQubits m' W T
private abbrev postQ {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) : ℕ :=
  postTotalQubits (A.ampQubits n) (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n T
private def pwPost (m' W n T : ℕ) : Fin (postTotalQubits m' W n T) :=
  ⟨n + T * (n + 1), by dsimp [postTotalQubits, postAncQubits]; omega⟩
private def pwAcc (m' W n T : ℕ) : Fin (postTotalQubits m' W n T) :=
  ⟨n + T * (n + 1) + 1, by dsimp [postTotalQubits, postAncQubits]; omega⟩
private def pwBell (m' W n T : ℕ) (p : Fin m' × Fin 2) : Fin (postTotalQubits m' W n T) :=
  ⟨n + T * (n + 1) + 2 + 2 * p.1.val + p.2.val, by dsimp [postTotalQubits, postAncQubits]; omega⟩
private def pwStepW (m' W n T : ℕ) (s : Fin T) (w : Fin W) : Fin (postTotalQubits m' W n T) :=
  have h := (Nat.succ_mul s.val (W + 1)).symm.trans_le (Nat.mul_le_mul_right (W + 1) s.isLt)
  ⟨n + T * (n + 1) + 2 + 2 * m' + s.val * (W + 1) + w.val, by dsimp [postTotalQubits, postAncQubits]; omega⟩
private def pwStepChk (m' W n T : ℕ) (s : Fin T) : Fin (postTotalQubits m' W n T) :=
  have h := (Nat.succ_mul s.val (W + 1)).symm.trans_le (Nat.mul_le_mul_right (W + 1) s.isLt)
  ⟨n + T * (n + 1) + 2 + 2 * m' + s.val * (W + 1) + W, by dsimp [postTotalQubits, postAncQubits]; omega⟩
private def pwFinalW (m' W n T : ℕ) (w : Fin W) : Fin (postTotalQubits m' W n T) :=
  ⟨n + T * (n + 1) + 2 + 2 * m' + T * (W + 1) + w.val, by dsimp [postTotalQubits, postAncQubits]; omega⟩
private def pwAdv (m' W n T : ℕ) (s : Fin T) (i : Fin (n + 1)) : Fin (postTotalQubits m' W n T) :=
  have h := (Nat.succ_mul s.val (n + 1)).symm.trans_le (Nat.mul_le_mul_right (n + 1) s.isLt)
  ⟨n + s.val * (n + 1) + i.val, by dsimp [postTotalQubits, postAncQubits]; omega⟩
private lemma pwBell_inj (m' W n T : ℕ) : Function.Injective (pwBell m' W n T) := fun a b h => by
  have hv := congrArg Fin.val h; dsimp [pwBell] at hv; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
private def stepFwdW (m a n K T : ℕ) (s : Fin T) (q : Fin (evalFwdQubits m a n K)) :
    Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T) := match (evalSplitEquiv m a n K).symm q with
  | .inl j => pwAdv (m * K) (stepWorkQubits a n K) n T s ⟨j.val + 1, by omega⟩
  | .inr (.inl i) => pwBell (m * K) (stepWorkQubits a n K) n T (i, 1)
  | .inr (.inr w) => pwStepW (m * K) (stepWorkQubits a n K) n T s w
private lemma stepFwdW_inj (m a n K T : ℕ) (s : Fin T) : Function.Injective (stepFwdW m a n K T s) := fun q₁ q₂ h => by
  let e := (evalSplitEquiv m a n K).symm; apply e.injective; have hv := congrArg Fin.val h; dsimp only [stepFwdW] at hv
  have hadv : ∀ j : Fin n, s.val * (n + 1) + (j.val + 1) ≤ T * (n + 1) := fun j => by
    have h := Nat.mul_le_mul_right (n + 1) s.isLt; rw [Nat.succ_mul] at h; omega
  rcases h1 : e q₁ with j₁ | i₁ | w₁ <;> rcases h2 : e q₂ with j₂ | i₂ | w₂ <;>
    rw [h1, h2] at hv <;> dsimp [pwAdv, pwBell, pwStepW] at hv <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] <;>
    (try have := hadv j₁) <;> (try have := hadv j₂) <;> omega
private def finalFwdW (m a n K T : ℕ) (q : Fin (evalFwdQubits m a n K)) :
    Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T) := match (evalSplitEquiv m a n K).symm q with
  | .inl j => ⟨j.val, by dsimp [postTotalQubits, postAncQubits]; omega⟩
  | .inr (.inl i) => pwBell (m * K) (stepWorkQubits a n K) n T (i, 1)
  | .inr (.inr w) => pwFinalW (m * K) (stepWorkQubits a n K) n T w
private abbrev flatRem (m a n K T : ℕ) : Type :=
  { w : Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T) // ∀ q, finalFwdW m a n K T q ≠ w }
private lemma finalFwdW_inj (m a n K T : ℕ) : Function.Injective (finalFwdW m a n K T) := fun q₁ q₂ h => by
  apply (evalSplitEquiv m a n K).symm.injective; have hv := congrArg Fin.val h; dsimp only [finalFwdW] at hv
  rcases h1 : (evalSplitEquiv m a n K).symm q₁ with j₁ | i₁ | w₁ <;>
    rcases h2 : (evalSplitEquiv m a n K).symm q₂ with j₂ | i₂ | w₂ <;> rw [h1, h2] at hv <;>
    dsimp [pwBell, pwFinalW] at hv <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] <;> omega
private def azW (m' W n T : ℕ) (k : Fin (T * (W + 1) + T * (W + 1) + 1)) : Fin (postTotalQubits m' W n T) :=
  let N := T * (W + 1)
  if _ : k.val < N then ⟨n + T * (n + 1) + 2 + 2 * m' + k.val, by dsimp [postTotalQubits, postAncQubits]; omega⟩
  else if _ : k.val < N + N then
    ⟨n + T * (n + 1) + 2 + 2 * m' + N + W + (k.val - N), by dsimp [postTotalQubits, postAncQubits]; omega⟩
  else pwPost m' W n T
private lemma azW_inj (m' W n T : ℕ) : Function.Injective (azW m' W n T) := fun i j h => by
  have hv := congrArg Fin.val h; dsimp [azW] at hv; apply Fin.ext; split_ifs at hv <;> (dsimp [pwPost] at hv; omega)
private noncomputable def stepGadget {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) (s : Fin T) :
    List (QuantumGate (postQ A n T)) :=
  let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n; let k_maj := 6 * A.repParam n
  let K := A.copyCount n; let W := stepWorkQubits a n K
  let fwd := liftCircuit (stepFwdW m a n K T s) (stepFwdW_inj m a n K T s) (evalFwdCirc S k_maj n)
  let tgtW := stepFwdW m a n K T s (evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0)))))
  let chkW := pwStepChk (m * K) W n T s; let advBW := pwAdv (m * K) W n T s 0
  have htc : tgtW ≠ chkW := fun h => by
    have hv := congrArg Fin.val h; dsimp only [tgtW] at hv; rw [← evalSplitEquiv_tgt] at hv
    dsimp only [stepFwdW] at hv; rw [Equiv.symm_apply_apply] at hv
    dsimp [pwStepW, chkW, pwStepChk, W, stepWorkQubits] at hv; omega
  have hac : advBW ≠ chkW := fun h => by
    have hv := congrArg Fin.val h; dsimp [advBW, chkW, pwAdv, pwStepChk] at hv
    have h := Nat.mul_le_mul_right (n + 1) s.isLt; rw [Nat.succ_mul] at h; omega
  fwd ++ [.gateCNOT tgtW chkW htc, .gateCNOT advBW chkW hac] ++ fwd.reverse
private noncomputable def stepsPrefix {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) : (t : ℕ) → t ≤ T →
    List (QuantumGate (postQ A n T))
  | 0, _ => [] | t + 1, ht => stepsPrefix A n T t (by omega) ++ stepGadget A n T ⟨t, ht⟩
private noncomputable def finalFwdGateList {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) :
    List (QuantumGate (postQ A n T)) :=
  let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n; let k_maj := 6 * A.repParam n
  let K := A.copyCount n; let W := stepWorkQubits a n K
  let tgtW := finalFwdW m a n K T (evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0))))); let accW := pwAcc (m * K) W n T
  have hfa : tgtW ≠ accW := fun h => by
    have hv := congrArg Fin.val h; dsimp only [tgtW] at hv; rw [← evalSplitEquiv_tgt] at hv
    dsimp only [finalFwdW] at hv; rw [Equiv.symm_apply_apply] at hv; dsimp [pwFinalW, accW, pwAcc] at hv; omega
  liftCircuit (finalFwdW m a n K T) (finalFwdW_inj m a n K T) (evalFwdCirc S k_maj n) ++ [.gateCNOT tgtW accW hfa]
private noncomputable def adaptivePostCircuit {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) :
    List (QuantumGate (postQ A n T)) :=
  let m' := A.ampQubits n; let W := stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)
  tensorSliceCircuit (equivOfInj (pwBell m' W n T) (pwBell_inj m' W n T)) (fun _ => bellPairGate) ++
    stepsPrefix A n T T (le_refl T) ++ finalFwdGateList A n T ++
    liftCircuit (azW m' W n T) (azW_inj m' W n T) (allZeroCircuit (T * (W + 1)))
private lemma seqPostselect_maxMixed_eq {m' : ℕ} (E : ℕ → Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ) (T : ℕ) :
    postselectFromMaxMixed E T = ((1 / ((2 ^ m' : ℕ) : ℝ) : ℝ) : ℂ) • (seqRoot E 1 T * (seqRoot E 1 T)ᴴ) := by
  have hsmul : ∀ (c : ℂ) (ρ : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ) (t : ℕ),
      seqPostselect E (c • ρ) t = c • seqPostselect E ρ t := fun c ρ t => by
    induction t with | zero => rfl | succ t ih =>
      rw [seqPostselect, ih, Matrix.mul_smul, Matrix.smul_mul, seqPostselect]
  have hroot : ∀ t : ℕ, seqRoot E 1 t * (seqRoot E 1 t)ᴴ = seqPostselect E 1 t := fun t => by
    induction t with | zero => simp [seqRoot, seqPostselect] | succ t ih =>
      rw [seqRoot, Matrix.conjTranspose_mul, ((CFC.sqrt_nonneg (E t)).posSemidef).1.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (seqRoot E 1 t), ih, ← Matrix.mul_assoc, seqPostselect]
  rw [postselectFromMaxMixed, hroot T]; unfold maxMixedMatrix; rw [hsmul _ 1 T]; push_cast; rfl
private def evalPackEquiv (m a n K : ℕ) : (Fin n → Bool) × Fin (2 ^ (m * K)) × (Fin K → Fin (2 ^ (n + a))) ×
    (Fin (K + 1) × Fin (K + 1) → Bool) × Bool ≃ Fin (2 ^ evalFwdQubits m a n K) :=
  ⟨fun ⟨sF, uF, caF, gF, tF⟩ => bitsEquiv (evalFwdQubits m a n K) fun q => match (evalWireEquiv m a n K).symm q with
    | .inl j => sF j | .inr (.inl i) => (bitsEquiv (m * K)).symm uF i
    | .inr (.inr (.inl (r, i))) => (bitsEquiv (n + a)).symm (caF r) i
    | .inr (.inr (.inr (.inl g))) => gF g | .inr (.inr (.inr (.inr _))) => tF,
   fun z => (fun j => (bitsEquiv _).symm z (evalWireEquiv m a n K (.inl j)),
     bitsEquiv (m * K) fun i => (bitsEquiv _).symm z (evalWireEquiv m a n K (.inr (.inl i))),
     fun r => bitsEquiv (n + a) fun i => (bitsEquiv _).symm z (evalWireEquiv m a n K (.inr (.inr (.inl (r, i))))),
     fun g => (bitsEquiv _).symm z (evalWireEquiv m a n K (.inr (.inr (.inr (.inl g))))),
     (bitsEquiv _).symm z (evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0)))))),
   fun ⟨_, _, _, _, _⟩ => Prod.ext (funext fun _ => by simp only [Equiv.symm_apply_apply])
     (Prod.ext ((bitsEquiv _).symm.injective (funext fun _ => by simp only [Equiv.symm_apply_apply]))
       (Prod.ext (funext fun _ => (bitsEquiv _).symm.injective (funext fun _ => by simp only [Equiv.symm_apply_apply]))
         (Prod.ext (funext fun _ => by simp only [Equiv.symm_apply_apply]) (by simp only [Equiv.symm_apply_apply])))),
   fun z => (bitsEquiv _).symm.injective (funext fun q => by
     rcases (evalWireEquiv m a n K).surjective q with ⟨_ | _ | ⟨_, _⟩ | _ | t, rfl⟩ <;>
       first | (simp only [Equiv.symm_apply_apply]; done) | (rw [Fin.eq_zero t]; simp only [Equiv.symm_apply_apply]))⟩
private def evalMidZero (m a n K : ℕ) (wFun : Fin n → Bool) (wF : Fin (2 ^ (m * K))) :
    Fin (2 ^ evalFwdQubits m a n K) := evalPackEquiv m a n K (wFun, wF, 0, fun _ => false, false)
private lemma evalFwd_amp_inner {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (w : Word) (hw : w.length = n) (b : Bool) (u' u : Fin (2 ^ A.ampQubits n)) :
    let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n; let k_maj := 6 * A.repParam n
    let K := A.copyCount n; let wFun : Fin n → Bool := fun j => w[j.val]'(hw ▸ j.isLt)
    let tgt := evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0))))
    (∑ k₁ : Fin (2 ^ evalFwdQubits m a n K), if (bitsEquiv _).symm k₁ tgt = b then
        star (circuitMatrix (evalFwdCirc S k_maj n) k₁ (evalMidZero m a n K wFun u')) *
          circuitMatrix (evalFwdCirc S k_maj n) k₁ (evalMidZero m a n K wFun u) else 0) =
      (if b then ampEffectAt A w hw else 1 - ampEffectAt A w hw) u' u := by
  intro S m a k_maj K wFun tgt; rw [← Equiv.sum_comp (evalPackEquiv m a n K), Fintype.sum_prod_type]
  have hsp : ∀ (s'' : Fin n → Bool) (u'' : Fin (2 ^ (m * K))) (ca'' : Fin K → Fin (2 ^ (n + a)))
      (g'' : Fin (K + 1) × Fin (K + 1) → Bool) (t'' : Bool) (wF : Fin (2 ^ A.ampQubits n)),
      circuitMatrix (evalFwdCirc S k_maj n) (evalPackEquiv m a n K (s'', u'', ca'', g'', t''))
        (evalMidZero m a n K wFun wF) = (if s'' = wFun ∧ (∀ g, g'' g = false) ∧ t'' = decide (k_maj + 1 ≤
          (Finset.univ.filter fun r : Fin K => (ca'' r).val.testBit n = true).card) then (1 : ℂ) else 0) *
      ∏ r : Fin K, circuitMatrix (wordPrepareGatesAux 0 w ++ S.circuit n)
        (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm u'' r, ca'' r))
        (finPowAddEquiv m (n + a) ((bitsTupleEquiv m K).symm wF r, 0)) := fun s'' u'' ca'' g'' t'' wF => by
    have hmeq : evalMidZero m a n K wFun wF = bitsEquiv (evalFwdQubits m a n K) fun q =>
        match (evalWireEquiv m a n K).symm q with
        | .inl j => wFun j | .inr (.inl i) => (bitsEquiv (m * K)).symm wF i
        | .inr (.inr (.inl _)) => false | .inr (.inr (.inr (.inl _))) => false | .inr (.inr (.inr (.inr _))) => false :=
      (bitsEquiv _).symm.injective (funext fun q => by
        dsimp only [evalMidZero, evalPackEquiv, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases (evalWireEquiv m a n K).symm q with _ | _ | ⟨_, _⟩ | _ | _ <;> simp [bitsEquiv])
    rw [hmeq]; dsimp only [evalPackEquiv, Equiv.coe_fn_mk]
    have hsp0 := evalFwdCirc_matrix_spec S k_maj n w hw s'' u'' wF ca'' g'' t''
    dsimp only [K, AmplifiedQuantumAdvice.copyCount, m, a, k_maj, S, wFun] at hsp0 ⊢
    exact (congrArg (circuitMatrix _ · _) (congrArg (bitsEquiv _) (funext fun q => by
      rcases (evalWireEquiv _ _ _ _).symm q with _ | _ | ⟨_, _⟩ | _ | _ <;> rfl))).trans hsp0
  rw [Finset.sum_eq_single wFun]
  · rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun u'' _ => ?_).trans (ampEffect_eq_feynman_sum A n w hw b u' u)
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun ca'' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (fun _ => false)]
    · let mOut := decide (k_maj + 1 ≤ (Finset.univ.filter fun r : Fin K => (ca'' r).val.testBit n = true).card)
      rw [Finset.sum_eq_single mOut]
      · have ht : (bitsEquiv _).symm (evalPackEquiv m a n K (wFun, u'', ca'', fun _ => false, mOut)) tgt = mOut := by
          dsimp [evalPackEquiv, tgt]; simp only [Equiv.symm_apply_apply]
        rw [ht, hsp wFun u'' ca'' (fun _ => false) mOut u', hsp wFun u'' ca'' (fun _ => false) mOut u]
        dsimp only [mOut]; simp only [implies_true, and_self, ↓reduceIte, one_mul]; rfl
      · intro t'' _ ht''; rw [hsp wFun u'' ca'' (fun _ => false) t'' u', hsp wFun u'' ca'' (fun _ => false) t'' u]
        dsimp only [mOut] at ht''; simp only [ht'', and_false, ↓reduceIte, zero_mul, star_zero, mul_zero, ite_self]
      · exact fun hm => absurd (Finset.mem_univ _) hm
    · intro g'' _ hg''; have hng : ¬ ∀ g, g'' g = false := fun h => hg'' (funext h)
      exact Finset.sum_eq_zero fun t'' _ => by
        rw [hsp wFun u'' ca'' g'' t'' u', hsp wFun u'' ca'' g'' t'' u]
        simp only [hng, false_and, and_false, ↓reduceIte, zero_mul, star_zero, mul_zero, ite_self]
    · exact fun hm => absurd (Finset.mem_univ _) hm
  · intro s'' _ hs''; rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun u'' _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun ca'' _ => ?_
    rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun g'' _ => Finset.sum_eq_zero fun t'' _ => by
      rw [hsp s'' u'' ca'' g'' t'' u', hsp s'' u'' ca'' g'' t'' u]
      simp only [hs'', false_and, ↓reduceIte, zero_mul, star_zero, mul_zero, ite_self]
  · exact fun hm => absurd (Finset.mem_univ _) hm
private lemma evalFwdCirc_preserves_src {L : Word → Bool} (S : QuantumAdviceSystem L) (k_maj n : ℕ)
    (j : Fin n) (y x : Fin (2 ^ evalFwdQubits (S.adviceQubits n) (S.ancillaQubits n) n (2 * k_maj + 1)))
    (h : circuitMatrix (evalFwdCirc S k_maj n) y x ≠ 0) :
    (bitsEquiv _).symm y (evalWireEquiv (S.adviceQubits n) (S.ancillaQubits n) n (2 * k_maj + 1) (.inl j)) =
    (bitsEquiv _).symm x (evalWireEquiv (S.adviceQubits n) (S.ancillaQubits n) n (2 * k_maj + 1) (.inl j)) := by
  let m := S.adviceQubits n; let a := S.ancillaQubits n; let K := 2 * k_maj + 1; let w := evalWireEquiv m a n K (.inl j)
  let cc := cnotCopy (evalCopySrc m a n K) (evalCopyDst m a n K) (evalCopy_disj m a n K)
  have h1 : ∀ y x, circuitMatrix cc y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := fun y x hnz => by
    have hsp := cnotCopy_spec (evalCopySrc m a n K) (evalCopyDst m a n K) (evalCopy_disj m a n K)
      (evalCopyDst_inj m a n K); rw [circuitMatrix_classical cc hsp.1] at hnz
    have hy : bitsEquiv _ (evalPermCircuit cc ((bitsEquiv _).symm x)) = y := by_contra fun hne => hnz (by simp [hne])
    rw [← hy, Equiv.symm_apply_apply]; exact (hsp.2.2 _).2 w fun _ h => by cases (evalWireEquiv m a n K).injective h
  have h2 : ∀ y x, circuitMatrix (tensorSliceCircuit (copiesWireEquiv m a n K) (fun _ => S.circuit n)) y x ≠ 0 →
      (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := fun y x hnz => by
    have hw : w = copiesWireEquiv m a n K (.inr (.inl j)) :=
      (Equiv.symm_apply_eq _).mp (copiesWireEquiv_symm_src m a n K j); rw [hw]
    exact circuitMatrix_tensor_preserves (copiesWireEquiv m a n K) _ (.inl j) y x hnz
  have h3 : ∀ y x, circuitMatrix (liftCircuit (fun i => majLiftEquiv m a n K (S.ancilla_pos n) (.inl i))
      (majLift_inl_inj m a n K (S.ancilla_pos n)) (majCircuit K k_maj)) y x ≠ 0 →
      (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := circuitMatrix_lift_preserves _ _ _ w fun i hi => by
    have := (Equiv.symm_apply_eq (majLiftEquiv m a n K (S.ancilla_pos n))).mpr hi.symm; rw [majLift_symm_src] at this
    cases this
  exact circuitMatrix_append_preserves _ _ w (circuitMatrix_append_preserves _ _ w h1 h2) h3 y x h
private lemma circuitMatrix_lift_preserves_of {q₁ Q : ℕ} (ι : Fin q₁ → Fin Q) (hι : Function.Injective ι)
    (C : List (QuantumGate q₁)) (i₀ : Fin q₁)
    (hC : ∀ y₁ x₁, circuitMatrix C y₁ x₁ ≠ 0 → (bitsEquiv q₁).symm y₁ i₀ = (bitsEquiv q₁).symm x₁ i₀)
    (y x : Fin (2 ^ Q)) (h : circuitMatrix (liftCircuit ι hι C) y x ≠ 0) :
    (bitsEquiv Q).symm y (ι i₀) = (bitsEquiv Q).symm x (ι i₀) := by
  classical let e := equivOfInj ι hι; rcases (basisEquiv e).surjective y with ⟨⟨y₁, rY⟩, rfl⟩
  rcases (basisEquiv e).surjective x with ⟨⟨x₁, rX⟩, rfl⟩
  change circuitMatrix (liftCircuit (fun i => e (.inl i)) (fun _ _ h => Sum.inl.inj (e.injective h)) C) _ _ ≠ 0 at h
  rw [circuitMatrix_liftCircuit e C] at h; have h1 : circuitMatrix C y₁ x₁ ≠ 0 := fun h0 => h (by simp [h0])
  have hi : ι i₀ = e (.inl i₀) := rfl; rw [hi, basisEquiv_inl, basisEquiv_inl]; exact hC y₁ x₁ h1
private lemma advBits_props (n : ℕ) (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word)
    (hx : x.length = n) : let adv := x ++ encodeAdviceSeq p; adv.length = n + p.length * (n + 1) ∧
    (∀ j : Fin n, adv[j.val]'(by rw [List.length_append, hx]; omega) = x[j.val]'(hx ▸ j.isLt)) ∧
    (∀ s : Fin p.length, adv[n + s.val * (n + 1)]'(by
        have hs := (encodeAdviceSeq_spec n p hp).1; have hlt := Nat.mul_le_mul_right (n + 1) s.isLt
        rw [List.length_append, hx, hs, Nat.succ_mul] at *; omega) = p[s.val].2) ∧
    (∀ (s : Fin p.length) (j : Fin n), adv[n + s.val * (n + 1) + (j.val + 1)]'(by
        have hs := (encodeAdviceSeq_spec n p hp).1; have hlt := Nat.mul_le_mul_right (n + 1) s.isLt
        rw [List.length_append, hx, hs, Nat.succ_mul] at *; omega) =
      p[s.val].1[j.val]'(by have := hp _ (List.getElem_mem s.isLt); omega)) := by
  subst hx; have hs := encodeAdviceSeq_spec x.length p hp
  refine ⟨by rw [List.length_append, hs.1], fun j => List.getElem_append_left (by omega), fun s => ?_, fun s j => ?_⟩
  · apply Option.some.inj
    rw [← List.getElem?_eq_getElem, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hs.2.1 s
  · apply Option.some.inj; rw [← List.getElem?_eq_getElem, List.getElem?_append_right (by omega),
      show x.length + s.val * (x.length + 1) + (j.val + 1) - x.length = s.val * (x.length + 1) + 1 + j.val by omega,
      hs.2.2 s j, List.getElem?_eq_getElem]
private lemma mul_add_lt_mul {a b k j : ℕ} (hk : k < a) (hj : j < b) : k * b + j < a * b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right b hk))
private lemma mul_add_add_le_mul {a b k j : ℕ} (hk : k < a) (hj : j + 1 ≤ b) : k * b + (j + 1) ≤ a * b :=
  Nat.le_trans (Nat.add_le_add_left hj _) (Nat.le_trans (by rw [← Nat.succ_mul]) (Nat.mul_le_mul_right b hk))
private lemma nat_sub_div2_lt {r B m : ℕ} (hB : B ≤ r) (hr : r < B + 2 * m) : (r - B) / 2 < m :=
  Nat.div_lt_of_lt_mul (Nat.sub_lt_left_of_lt_add hB (Nat.add_comm B (2 * m) ▸ hr))
private lemma nat_sub_div2_even {r B : ℕ} (hB : B ≤ r) (he : (r - B) % 2 = 0) : B + 2 * ((r - B) / 2) = r := by
  have h := Nat.div_add_mod (r - B) 2; rw [he, Nat.add_zero] at h; rw [h, Nat.add_sub_cancel' hB]
private lemma nat_sub_div2_odd {r B : ℕ} (hB : B ≤ r) (ho : (r - B) % 2 ≠ 0) : B + 2 * ((r - B) / 2) + 1 = r := by
  have hm : (r - B) % 2 = 1 := (Nat.mod_two_eq_zero_or_one (r - B)).elim (fun h0 => False.elim (ho h0)) id
  have h := Nat.div_add_mod (r - B) 2; rw [hm] at h; rw [Nat.add_assoc, h, Nat.add_sub_cancel' hB]
private lemma pwAdv_bounds (m' W n T : ℕ) (s : Fin T) (i : Fin (n + 1)) :
    n ≤ (pwAdv m' W n T s i).val ∧ (pwAdv m' W n T s i).val < n + T * (n + 1) := by
  dsimp [pwAdv]; refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
  rw [Nat.add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul s.isLt i.isLt) n
private lemma pwBell_bounds (m' W n T : ℕ) (p : Fin m' × Fin 2) :
    n + T * (n + 1) + 2 ≤ (pwBell m' W n T p).val ∧ (pwBell m' W n T p).val < n + T * (n + 1) + 2 + 2 * m' := by
  dsimp [pwBell]; refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), ?_⟩
  rw [Nat.add_assoc _ (2 * p.1.val), Nat.mul_comm 2 p.1.val, Nat.mul_comm 2 m']
  exact Nat.add_lt_add_left (mul_add_lt_mul p.1.isLt p.2.isLt) _
private lemma pwStepW_bounds (m' W n T : ℕ) (s : Fin T) (w : Fin W) :
    n + T * (n + 1) + 2 + 2 * m' + s.val * (W + 1) ≤ (pwStepW m' W n T s w).val ∧
    (pwStepW m' W n T s w).val < n + T * (n + 1) + 2 + 2 * m' + (s.val + 1) * (W + 1) := by
  dsimp [pwStepW]; refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_assoc _ (s.val * (W + 1)), Nat.add_mul s.val 1, Nat.one_mul]; exact Nat.add_lt_add_left (by omega) _
private lemma pwStepW_total_bounds (m' W n T : ℕ) (s : Fin T) (w : Fin W) :
    n + T * (n + 1) + 2 + 2 * m' ≤ (pwStepW m' W n T s w).val ∧
    (pwStepW m' W n T s w).val < n + T * (n + 1) + 2 + 2 * m' + T * (W + 1) :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) (pwStepW_bounds m' W n T s w).1, Nat.lt_of_lt_of_le
    (pwStepW_bounds m' W n T s w).2 (Nat.add_le_add_left (Nat.mul_le_mul_right (W + 1) s.isLt) _)⟩
private lemma pwStepChk_bounds (m' W n T : ℕ) (s : Fin T) :
    n + T * (n + 1) + 2 + 2 * m' + s.val * (W + 1) ≤ (pwStepChk m' W n T s).val ∧
    (pwStepChk m' W n T s).val < n + T * (n + 1) + 2 + 2 * m' + (s.val + 1) * (W + 1) := by
  dsimp [pwStepChk]; refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.add_assoc _ (s.val * (W + 1)), Nat.add_mul s.val 1, Nat.one_mul]; exact Nat.add_lt_add_left (by omega) _
private lemma pwStepChk_total_bounds (m' W n T : ℕ) (s : Fin T) :
    n + T * (n + 1) + 2 + 2 * m' ≤ (pwStepChk m' W n T s).val ∧
    (pwStepChk m' W n T s).val < n + T * (n + 1) + 2 + 2 * m' + T * (W + 1) :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) (pwStepChk_bounds m' W n T s).1, Nat.lt_of_lt_of_le
    (pwStepChk_bounds m' W n T s).2 (Nat.add_le_add_left (Nat.mul_le_mul_right (W + 1) s.isLt) _)⟩
private lemma stepFwdW_ne_of_outside (m a n K T : ℕ) (s : Fin T)
    (w : Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T))
    (hadv : ∀ j : Fin n, pwAdv (m * K) (stepWorkQubits a n K) n T s ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≠ w)
    (hbell : ∀ i : Fin (m * K), pwBell (m * K) (stepWorkQubits a n K) n T (i, 1) ≠ w)
    (hstep : ∀ wk : Fin (stepWorkQubits a n K), pwStepW (m * K) (stepWorkQubits a n K) n T s wk ≠ w) :
    ∀ q, stepFwdW m a n K T s q ≠ w := fun q hq => by
  dsimp only [stepFwdW] at hq; split at hq; exact hadv _ hq; exact hbell _ hq; exact hstep _ hq
private lemma stepFwdW_ne_of_out (m a n K T : ℕ) (s : Fin T)
    (w : Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T))
    (hw : w.val = n + T * (n + 1) ∨ w.val = n + T * (n + 1) + 1 ∨
      n + T * (n + 1) + 2 + 2 * (m * K) + T * (stepWorkQubits a n K + 1) ≤ w.val) :
    ∀ q, stepFwdW m a n K T s q ≠ w :=
  stepFwdW_ne_of_outside m a n K T s w
    (fun j h => by have hb := (pwAdv_bounds (m * K) (stepWorkQubits a n K) n T s ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).2
                   rw [h] at hb; rcases hw with hw | hw | hw <;> omega)
    (fun i h => by have hb := pwBell_bounds (m * K) (stepWorkQubits a n K) n T (i, 1)
                   rw [h] at hb; rcases hw with hw | hw | hw <;> omega)
    (fun wk h => by have hb := pwStepW_total_bounds (m * K) (stepWorkQubits a n K) n T s wk
                    rw [h] at hb; rcases hw with hw | hw | hw <;> omega)
private lemma stepFwdW_ne_pwBell0 (m a n K T : ℕ) (s : Fin T) (i₀ : Fin (m * K)) :
    ∀ q, stepFwdW m a n K T s q ≠ pwBell (m * K) (stepWorkQubits a n K) n T (i₀, 0) :=
  stepFwdW_ne_of_outside m a n K T s _
    (fun j h => absurd (h ▸ (pwAdv_bounds (m * K) (stepWorkQubits a n K) n T s ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).2)
      (Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ 2) (pwBell_bounds _ _ n T (i₀, 0)).1)))
    (fun i h => by have hv := congrArg Fin.val h; dsimp [pwBell] at hv; omega)
    (fun wk h => absurd (pwBell_bounds (m * K) (stepWorkQubits a n K) n T (i₀, 0)).2
      (Nat.not_lt.mpr (h ▸ (pwStepW_total_bounds _ _ n T s wk).1)))
private lemma pwBell0_ne_pwStepChk (m' W n T : ℕ) (s : Fin T) (i₀ : Fin m') :
    pwBell m' W n T (i₀, 0) ≠ pwStepChk m' W n T s := fun h => by
  have h1 := (pwBell_bounds m' W n T (i₀, 0)).2; have h2 := (pwStepChk_total_bounds m' W n T s).1
  rw [h] at h1; exact absurd h1 (Nat.not_lt.mpr h2)
private lemma azW_lo (m' W n T j : ℕ) (hj : j < T * (W + 1)) : azW m' W n T ⟨j, by omega⟩ =
    ⟨n + T * (n + 1) + 2 + 2 * m' + j, by dsimp [postTotalQubits, postAncQubits]; omega⟩ := by
  apply Fin.ext; dsimp [azW]; simp only [hj, ↓reduceDIte]
private lemma azW_hi (m' W n T j : ℕ) (hj : j < T * (W + 1)) : azW m' W n T ⟨T * (W + 1) + j, by omega⟩ =
    ⟨n + T * (n + 1) + 2 + 2 * m' + T * (W + 1) + W + j, by dsimp [postTotalQubits, postAncQubits]; omega⟩ := by
  apply Fin.ext; dsimp [azW]
  simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.add_lt_add_left hj _, ↓reduceDIte, Nat.add_sub_cancel_left]
private lemma azW_post (m' W n T : ℕ) : azW m' W n T ⟨T * (W + 1) + T * (W + 1), by omega⟩ = pwPost m' W n T := by
  apply Fin.ext; dsimp [azW, pwPost]; simp only [Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.lt_irrefl, ↓reduceDIte]
private lemma azW_ne_of_region (m' W n T : ℕ) (w : Fin (postTotalQubits m' W n T))
    (hw : w.val < n + T * (n + 1) ∨ w.val = n + T * (n + 1) + 1 ∨
      (n + T * (n + 1) + 2 ≤ w.val ∧ w.val < n + T * (n + 1) + 2 + 2 * m')) : ∀ u, azW m' W n T u ≠ w := fun u hu => by
  have hv := congrArg Fin.val hu; dsimp only [azW] at hv
  split_ifs at hv <;> (dsimp [pwPost] at hv; rcases hw with _ | _ | ⟨_, _⟩ <;> omega)
private def flatMidState (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (v u : Fin (2 ^ m')) : Fin (2 ^ postTotalQubits m' W n T) := bitsEquiv (postTotalQubits m' W n T) fun w =>
  if hw : w.val < n + T * (n + 1) then advBits[w.val]'(by omega)
  else if hB : n + T * (n + 1) + 2 ≤ w.val ∧ w.val < n + T * (n + 1) + 2 + 2 * m' then
    let off := w.val - (n + T * (n + 1) + 2); (bitsEquiv m').symm (if off % 2 = 0 then v else u) ⟨off / 2, by omega⟩
  else false
private lemma flatMid_adv (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (v u : Fin (2 ^ m')) (w : Fin (postTotalQubits m' W n T)) (hw : w.val < n + T * (n + 1)) :
    (bitsEquiv _).symm (flatMidState m' W n T advBits hadv v u) w = advBits[w.val]'(by omega) := by
  simp [flatMidState, hw]
private lemma flatMid_bell (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (v u : Fin (2 ^ m')) (i : Fin m') (c : Fin 2) :
    (bitsEquiv _).symm (flatMidState m' W n T advBits hadv v u) (pwBell m' W n T (i, c)) =
    (bitsEquiv m').symm (if c = 0 then v else u) i := by
  dsimp only [flatMidState, pwBell]; rw [Equiv.symm_apply_apply]
  have h1 : ¬ (n + T * (n + 1) + 2 + 2 * i.val + c.val < n + T * (n + 1)) := by omega
  have h2 : n + T * (n + 1) + 2 ≤ n + T * (n + 1) + 2 + 2 * i.val + c.val ∧
      n + T * (n + 1) + 2 + 2 * i.val + c.val < n + T * (n + 1) + 2 + 2 * m' := by omega
  have hoff : n + T * (n + 1) + 2 + 2 * i.val + c.val - (n + T * (n + 1) + 2) = 2 * i.val + c.val := by omega
  have hdiv : (2 * i.val + c.val) / 2 = i.val := by rcases c with ⟨_ | _, _⟩ <;> omega
  have hmod : (2 * i.val + c.val) % 2 = c.val := by rcases c with ⟨_ | _, _⟩ <;> omega
  simp only [h1, h2, and_self, ↓reduceDIte, hoff, hmod, hdiv]; rcases c with ⟨_ | _, _⟩ <;> rfl
private lemma flatMid_hi (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (v u : Fin (2 ^ m')) (w : Fin (postTotalQubits m' W n T))
    (hw : w.val = n + T * (n + 1) ∨ w.val = n + T * (n + 1) + 1 ∨ n + T * (n + 1) + 2 + 2 * m' ≤ w.val) :
    (bitsEquiv _).symm (flatMidState m' W n T advBits hadv v u) w = false := by
  dsimp only [flatMidState]; rw [Equiv.symm_apply_apply]; split_ifs <;> first | omega | rfl
private lemma flatMid_inj_u (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (v u₁ u₂ : Fin (2 ^ m')) (h : flatMidState m' W n T advBits hadv v u₁ = flatMidState m' W n T advBits hadv v u₂) :
    u₁ = u₂ := (bitsEquiv m').symm.injective (funext fun i => by
  have h1 := congrArg (fun z => (bitsEquiv _).symm z (pwBell m' W n T (i, 1))) h; simpa [flatMid_bell] using h1)
private lemma flatFinalFwdW_ne (m a n K T : ℕ) (w : Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T))
    (h : (n ≤ w.val ∧ w.val < n + T * (n + 1) + 2) ∨
      (∃ i : Fin (m * K), w = pwBell (m * K) (stepWorkQubits a n K) n T (i, 0)) ∨
    (n + T * (n + 1) + 2 + 2 * (m * K) ≤ w.val ∧
      w.val < n + T * (n + 1) + 2 + 2 * (m * K) + T * (stepWorkQubits a n K + 1)) ∨
    n + T * (n + 1) + 2 + 2 * (m * K) + T * (stepWorkQubits a n K + 1) + stepWorkQubits a n K ≤ w.val) :
    ∀ q, finalFwdW m a n K T q ≠ w := fun q hq => by
  have hv := congrArg Fin.val hq; dsimp only [finalFwdW] at hv; generalize (evalSplitEquiv m a n K).symm q = u at hv
  rcases u with j | i | wk <;> rcases h with ⟨_, _⟩ | ⟨i₀, rfl⟩ | ⟨_, _⟩ | _ <;> (dsimp [pwBell, pwFinalW] at hv; omega)
private lemma flatStep_pres {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) (s : Fin T)
    (w : Fin (postQ A n T))
    (h1 : ∀ q, stepFwdW (A.base.adviceQubits n) (A.base.ancillaQubits n) n (A.copyCount n) T s q ≠ w)
    (h2 : w ≠ pwStepChk (A.ampQubits n) (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n T s) :
    ∀ y x, circuitMatrix (stepGadget A n T s) y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := by
  have hfwd := circuitMatrix_lift_preserves (stepFwdW _ _ n _ T s) (stepFwdW_inj _ _ n _ T s)
    (evalFwdCirc A.base (6 * A.repParam n) n) w h1
  have hrev : ∀ y x, circuitMatrix (liftCircuit (stepFwdW _ _ n _ T s) (stepFwdW_inj _ _ n _ T s)
      (evalFwdCirc A.base (6 * A.repParam n) n)).reverse y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w :=
    fun y x h => by
      rw [circuitMatrix_reverse, Matrix.conjTranspose_apply] at h; exact (hfwd x y (fun h0 => h (by simp [h0]))).symm
  exact circuitMatrix_append_preserves _ _ w (circuitMatrix_append_preserves _ _ w hfwd
    (circuitMatrix_append_preserves [_] [_] w (circuitMatrix_cnot_preserves _ _ _ w h2)
      (circuitMatrix_cnot_preserves _ _ _ w h2))) hrev
private lemma flatPfx_pres {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) (t : ℕ) (ht : t ≤ T)
    (w : Fin (postQ A n T)) (hw : ∀ s : Fin T, s.val < t →
      (∀ q, stepFwdW (A.base.adviceQubits n) (A.base.ancillaQubits n) n (A.copyCount n) T s q ≠ w) ∧
    w ≠ pwStepChk (A.ampQubits n) (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n T s) :
    ∀ y x, circuitMatrix (stepsPrefix A n T t ht) y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := by
  induction t with
  | zero => intro y x h; simp only [stepsPrefix, circuitMatrix, Matrix.one_apply, ne_eq, ite_eq_right_iff,
              one_ne_zero] at h; obtain rfl : y = x := by_contra fun hne => h hne; rfl
  | succ t ih => exact circuitMatrix_append_preserves _ _ w (ih (by omega) fun s hs => hw s (by omega))
                   (flatStep_pres A n T ⟨t, ht⟩ w (hw ⟨t, ht⟩ (Nat.lt_succ_self t)).1
                     (hw ⟨t, ht⟩ (Nat.lt_succ_self t)).2)
private lemma flatStep_pres_adv {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) (s : Fin T)
    (w : Fin (postQ A n T)) (hw : w.val < n + T * (n + 1)) :
    ∀ y x, circuitMatrix (stepGadget A n T s) y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := by
  let m := A.base.adviceQubits n; let a := A.base.ancillaQubits n; let K := A.copyCount n
  let W := stepWorkQubits a n K; let m' := A.ampQubits n
  by_cases hmatch : ∃ j : Fin n, w = pwAdv m' W n T s ⟨j.val + 1, by omega⟩
  · rcases hmatch with ⟨j, hw_eq⟩; rw [hw_eq]
    have hsrc_eq : pwAdv m' W n T s ⟨j.val + 1, by omega⟩ = stepFwdW m a n K T s (evalWireEquiv m a n K (.inl j)) := by
      change _ = stepFwdW m a n K T s (evalSplitEquiv m a n K (.inl j)); dsimp [stepFwdW]; rw [Equiv.symm_apply_apply]
    have hfwd : ∀ y x, circuitMatrix (liftCircuit (stepFwdW m a n K T s) (stepFwdW_inj m a n K T s)
        (evalFwdCirc A.base (6 * A.repParam n) n)) y x ≠ 0 →
        (bitsEquiv _).symm y (pwAdv m' W n T s ⟨j.val + 1, by omega⟩) =
        (bitsEquiv _).symm x (pwAdv m' W n T s ⟨j.val + 1, by omega⟩) := fun y x h => by
      rw [hsrc_eq]
      exact circuitMatrix_lift_preserves_of _ _ _ _ (evalFwdCirc_preserves_src A.base (6 * A.repParam n) n j) y x h
    have hrev : ∀ y x, circuitMatrix (liftCircuit (stepFwdW m a n K T s) (stepFwdW_inj m a n K T s)
        (evalFwdCirc A.base (6 * A.repParam n) n)).reverse y x ≠ 0 →
        (bitsEquiv _).symm y (pwAdv m' W n T s ⟨j.val + 1, by omega⟩) =
        (bitsEquiv _).symm x (pwAdv m' W n T s ⟨j.val + 1, by omega⟩) := fun y x h => by
      rw [circuitMatrix_reverse, Matrix.conjTranspose_apply] at h; exact (hfwd x y (fun h0 => h (by simp [h0]))).symm
    have hne_chk : pwAdv m' W n T s ⟨j.val + 1, by omega⟩ ≠ pwStepChk m' W n T s := fun h => by
      have hv := congrArg Fin.val h; dsimp [pwAdv, pwStepChk] at hv
      have h := Nat.mul_le_mul_right (n + 1) s.isLt; rw [Nat.succ_mul] at h; omega
    exact circuitMatrix_append_preserves _ _ _ (circuitMatrix_append_preserves _ _ _ hfwd
      (circuitMatrix_append_preserves [_] [_] _ (circuitMatrix_cnot_preserves _ _ _ _ hne_chk)
        (circuitMatrix_cnot_preserves _ _ _ _ hne_chk))) hrev
  · push Not at hmatch; refine flatStep_pres A n T s w (fun q hq => ?_) (fun h => by
      have := congrArg Fin.val h; dsimp [pwStepChk] at this; omega)
    dsimp only [stepFwdW] at hq; generalize (evalSplitEquiv m a n K).symm q = u at hq; rcases u with j | i | wk
    (· exact hmatch j hq.symm); (· have := congrArg Fin.val hq; dsimp [pwBell] at this; omega)
    · have := congrArg Fin.val hq; dsimp [pwStepW] at this; omega
private lemma flatPfx_pres_adv {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) (t : ℕ) (ht : t ≤ T)
    (w : Fin (postQ A n T)) (hw : w.val < n + T * (n + 1)) :
    ∀ y x, circuitMatrix (stepsPrefix A n T t ht) y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w := by
  induction t with
  | zero => intro y x h; simp only [stepsPrefix, circuitMatrix, Matrix.one_apply, ne_eq, ite_eq_right_iff,
              one_ne_zero] at h; obtain rfl : y = x := by_contra fun hne => h hne; rfl
  | succ t ih => exact circuitMatrix_append_preserves _ _ w (ih (by omega)) (flatStep_pres_adv A n T ⟨t, ht⟩ w hw)
private lemma flatFin_pres {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) (w : Fin (postQ A n T))
    (h1 : ∀ q, finalFwdW (A.base.adviceQubits n) (A.base.ancillaQubits n) n (A.copyCount n) T q ≠ w)
    (h2 : w ≠ pwAcc (A.ampQubits n) (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n T) :
    ∀ y x, circuitMatrix (finalFwdGateList A n T) y x ≠ 0 → (bitsEquiv _).symm y w = (bitsEquiv _).symm x w :=
  circuitMatrix_append_preserves _ _ w
    (circuitMatrix_lift_preserves (finalFwdW _ _ n _ T) (finalFwdW_inj _ _ n _ T) _ w h1)
    (circuitMatrix_cnot_preserves _ _ _ w h2)
private lemma flatMid_nonBell1_eq (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (v u₁ u₂ : Fin (2 ^ m')) (w : Fin (postTotalQubits m' W n T)) (hnb1 : ∀ i : Fin m', w ≠ pwBell m' W n T (i, 1)) :
    (bitsEquiv _).symm (flatMidState m' W n T advBits hadv v u₁) w =
    (bitsEquiv _).symm (flatMidState m' W n T advBits hadv v u₂) w := by
  by_cases hw : w.val < n + T * (n + 1); · rw [flatMid_adv _ _ _ _ _ _ _ _ _ hw, flatMid_adv _ _ _ _ _ _ _ _ _ hw]
  · by_cases hB : n + T * (n + 1) + 2 ≤ w.val ∧ w.val < n + T * (n + 1) + 2 + 2 * m'
    · have hmod : (w.val - (n + T * (n + 1) + 2)) % 2 = 0 := by
        by_contra hne; exact hnb1 ⟨(w.val - (n + T * (n + 1) + 2)) / 2, by omega⟩ (Fin.ext (by dsimp [pwBell]; omega))
      dsimp only [flatMidState]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [hw, hB, and_self, ↓reduceDIte, hmod, ↓reduceIte]
    · dsimp only [flatMidState]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [hw, hB]
private lemma flatStep_mid {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word) (hx : x.length = n)
    (s : Fin p.length) (v u' u : Fin (2 ^ A.ampQubits n)) :
    let T := p.length; let W := stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)
    let hadv := (advBits_props n p hp x hx).1
    circuitMatrix (stepGadget A n T s) (flatMidState (A.ampQubits n) W n T (x ++ encodeAdviceSeq p) hadv v u')
      (flatMidState (A.ampQubits n) W n T (x ++ encodeAdviceSeq p) hadv v u) =
    (if p[s.val].2 then ampEffectAt A p[s.val].1 (hp _ (List.getElem_mem s.isLt))
      else 1 - ampEffectAt A p[s.val].1 (hp _ (List.getElem_mem s.isLt))) u' u := by
  let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n; let k_maj := 6 * A.repParam n
  let K := A.copyCount n; let T := p.length; let Ws := stepWorkQubits a n K
  let Q := postTotalQubits (m * K) Ws n T; let advBits := x ++ encodeAdviceSeq p
  have hadv_all := advBits_props n p hp x hx; let hadv := hadv_all.1
  let eS := equivOfInj (stepFwdW m a n K T s) (stepFwdW_inj m a n K T s)
  let wFun_s : Fin n → Bool := fun j => p[s.val].1[j.val]'(by have := hp _ (List.getElem_mem s.isLt); omega)
  let rS : { w : Fin Q // ∀ q, stepFwdW m a n K T s q ≠ w } → Bool :=
    fun w => (bitsEquiv Q).symm (flatMidState (m * K) Ws n T advBits hadv v u) w.1
  have hs := (Nat.succ_mul s.val (n + 1)).symm.trans_le (Nat.mul_le_mul_right (n + 1) s.isLt)
  have hpack : ∀ u₀, flatMidState (m * K) Ws n T advBits hadv v u₀ =
      basisEquiv eS (evalMidZero m a n K wFun_s u₀, rS) := fun u₀ => by
    apply (bitsEquiv Q).symm.injective; funext w; rcases eS.surjective w with ⟨q | r, rfl⟩
    · rw [basisEquiv_inl]
      change (bitsEquiv Q).symm (flatMidState (m * K) Ws n T advBits hadv v u₀) (stepFwdW m a n K T s q) = _
      dsimp only [stepFwdW]; rcases hq : (evalSplitEquiv m a n K).symm q with j | i | wk
      · have hqe : q = evalWireEquiv m a n K (.inl j) := by
          simpa [evalSplitEquiv] using (Equiv.symm_apply_eq (evalSplitEquiv m a n K)).mp hq
        rw [flatMid_adv _ _ _ _ _ _ _ _ _ (by dsimp only [pwAdv, T]; omega), hqe]
        simp [evalMidZero, evalPackEquiv, wFun_s, pwAdv]; exact hadv_all.2.2.2 s j
      · have hqe : q = evalWireEquiv m a n K (.inr (.inl i)) := by
          simpa [evalSplitEquiv] using (Equiv.symm_apply_eq (evalSplitEquiv m a n K)).mp hq
        rw [flatMid_bell, hqe]; simp [evalMidZero, evalPackEquiv]
      · have hqe : (evalWireEquiv m a n K).symm q = .inr (.inr ((stepWorkEquiv a n K).symm wk)) := by
          rw [(Equiv.symm_apply_eq (evalSplitEquiv m a n K)).mp hq]; simp [evalSplitEquiv, Equiv.symm_apply_apply]
        rw [flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (by dsimp [pwStepW]; omega)))]
        dsimp only [evalMidZero, evalPackEquiv, Equiv.coe_fn_mk]; rw [Equiv.symm_apply_apply, hqe]
        rcases (stepWorkEquiv a n K).symm wk with ⟨_, _⟩ | _ | _ <;> simp [bitsEquiv]
    · rw [basisEquiv_inr]; dsimp only [rS, eS, equivOfInj, Equiv.coe_fn_mk]
      refine flatMid_nonBell1_eq (m * K) Ws n T advBits hadv v u₀ u r.1 fun i hi =>
        r.2 (evalSplitEquiv m a n K (.inr (.inl i))) (by dsimp [stepFwdW]; rw [Equiv.symm_apply_apply]; exact hi.symm)
  have hchk_n : ∀ q, stepFwdW m a n K T s q ≠ pwStepChk (m * K) Ws n T s := fun q h => by
    have hv := congrArg Fin.val h; dsimp only [stepFwdW] at hv; generalize (evalSplitEquiv m a n K).symm q = u at hv
    rcases u with j | i | wk <;> [dsimp [pwAdv, pwStepChk, Ws, T] at hv; dsimp [pwBell, pwStepChk, Ws] at hv;
      dsimp [pwStepW, pwStepChk, Ws] at hv] <;> omega
  have hadv_n : ∀ q, stepFwdW m a n K T s q ≠ pwAdv (m * K) Ws n T s 0 := fun q h => by
    have hv := congrArg Fin.val h; dsimp only [stepFwdW] at hv; generalize (evalSplitEquiv m a n K).symm q = u at hv
    rcases u with j | i | wk <;> [dsimp [pwAdv] at hv; dsimp [pwAdv, pwBell, T] at hv;
      dsimp [pwAdv, pwStepW, Ws, T] at hv] <;> omega
  let chkR : { w : Fin Q // ∀ q, stepFwdW m a n K T s q ≠ w } := ⟨pwStepChk (m * K) Ws n T s, hchk_n⟩
  let advR : { w : Fin Q // ∀ q, stepFwdW m a n K T s q ≠ w } := ⟨pwAdv (m * K) Ws n T s 0, hadv_n⟩
  have hcb : chkR ≠ advR := fun h => by
    have hv := congrArg (fun x => x.1.val) h; dsimp [chkR, advR, pwStepChk, pwAdv, T] at hv; omega
  have hrc : rS chkR = false := flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (by dsimp [chkR, pwStepChk]; omega)))
  have hrb : rS advR = p[s.val].2 := (flatMid_adv _ _ _ _ _ _ _ _ _ (by dsimp [advR, pwAdv, T]; omega)).trans
    (by simpa [advR, pwAdv] using hadv_all.2.2.1 s)
  change circuitMatrix (stepGadget A n T s) (flatMidState (m * K) Ws n T advBits hadv v u')
    (flatMidState (m * K) Ws n T advBits hadv v u) = _; rw [hpack u', hpack u]
  have huc := circuitMatrix_uncompute_check eS (evalFwdCirc S k_maj n)
    (evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0)))))
    chkR advR hcb (evalMidZero m a n K wFun_s u') (evalMidZero m a n K wFun_s u) rS rS hrc hrc
  dsimp only at huc; simp only [↓reduceIte, hrb] at huc
  exact huc.trans (evalFwd_amp_inner A n p[s.val].1 (hp _ (List.getElem_mem s.isLt)) p[s.val].2 u' u)
private lemma flatPfx_mid {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word) (hx : x.length = n)
    (t : ℕ) (ht : t ≤ p.length) (v u' u : Fin (2 ^ A.ampQubits n)) :
    let T := p.length; let W := stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)
    let hadv := (advBits_props n p hp x hx).1; circuitMatrix (stepsPrefix A n T t ht)
      (flatMidState (A.ampQubits n) W n T (x ++ encodeAdviceSeq p) hadv v u')
      (flatMidState (A.ampQubits n) W n T (x ++ encodeAdviceSeq p) hadv v u) =
    seqRoot (prefixStepOp A n p) 1 t u' u := by
  intro T W hadv; let m := A.base.adviceQubits n; let a := A.base.ancillaQubits n; let K := A.copyCount n
  let m' := A.ampQubits n; let Q := postTotalQubits m' W n T; let advBits := x ++ encodeAdviceSeq p
  let mid := flatMidState m' W n T advBits hadv; induction t generalizing u' with
  | zero =>
      simp only [stepsPrefix, circuitMatrix, seqRoot, Matrix.one_apply]; by_cases hu : u' = u; · subst hu; simp
      · simp [hu]; exact fun h => hu (flatMid_inj_u m' W n T advBits hadv v u' u h)
  | succ t ih =>
      dsimp [stepsPrefix]; rw [circuitMatrix_append, Matrix.mul_apply]
      have hk_only : ∀ k : Fin (2 ^ Q), circuitMatrix (stepGadget A n T ⟨t, ht⟩) (mid v u') k *
          circuitMatrix (stepsPrefix A n T t (by omega)) k (mid v u) ≠ 0 → ∃ ku : Fin (2 ^ m'), k = mid v ku :=
        fun k hk => by
          obtain ⟨hk1, hk2⟩ := mul_ne_zero_iff.mp hk
          let ku := bitsEquiv m' fun i => (bitsEquiv Q).symm k (pwBell m' W n T (i, 1))
          refine ⟨ku, (bitsEquiv Q).symm.injective (funext fun w => ?_)⟩
          have hns : ∀ s : Fin T, (∀ i, w ≠ pwBell m' W n T (i, 1)) → (∀ wk, w ≠ pwStepW m' W n T s wk) →
              (∀ j : Fin n, w ≠ pwAdv m' W n T s ⟨j.val + 1, by omega⟩) → ∀ q, stepFwdW m a n K T s q ≠ w :=
            fun s hb hwk had q hq => by
              dsimp only [stepFwdW] at hq; generalize (evalSplitEquiv m a n K).symm q = uq at hq
              rcases uq with j | i | wk <;> [exact had j hq.symm; exact hb i hq.symm; exact hwk wk hq.symm]
          by_cases hbell1 : ∃ i : Fin m', w = pwBell m' W n T (i, 1)
          · rcases hbell1 with ⟨i, rfl⟩; rw [flatMid_bell]; simp [ku]
          · push Not at hbell1
            have hmid_eq : ∀ u₀, (bitsEquiv Q).symm (mid v u₀) w = (bitsEquiv Q).symm (mid v ku) w :=
              fun u₀ => flatMid_nonBell1_eq m' W n T advBits hadv v u₀ ku w hbell1
            by_cases hstep : n + T * (n + 1) + 2 + 2 * m' ≤ w.val ∧ w.val < n + T * (n + 1) + 2 + 2 * m' + t * (W + 1)
            · exact (flatStep_pres A n T ⟨t, ht⟩ w (hns ⟨t, ht⟩ hbell1
                (fun wk h => by have := congrArg Fin.val h; dsimp [pwStepW] at this; omega) (fun j h => by
                  have := congrArg Fin.val h; dsimp only [pwAdv, T, W, m'] at this hstep
                  have hht := Nat.mul_le_mul_right (n + 1) ht; rw [Nat.succ_mul] at hht; omega))
                (fun h => by have := congrArg Fin.val h; dsimp [pwStepChk, T, W, m'] at *; omega) _ k hk1).symm.trans
                (hmid_eq u')
            · by_cases hadv_w : w.val < n + T * (n + 1)
              · exact (flatPfx_pres_adv A n T t (by omega) w hadv_w k _ hk2).trans (hmid_eq u)
              · refine (flatPfx_pres A n T t (by omega) w (fun s hs => ⟨hns s hbell1
                  (fun wk h => hstep ⟨by have := congrArg Fin.val h; dsimp [pwStepW, T, W, m'] at *; omega, by
                    have hm := Nat.mul_le_mul_right (W + 1) hs; rw [Nat.succ_mul] at hm
                    have := congrArg Fin.val h; dsimp [pwStepW, T, W, m'] at *; omega⟩)
                  (fun j h => hadv_w (by
                    have := congrArg Fin.val h; dsimp [pwAdv, T] at this
                    have hs' := Nat.mul_le_mul_right (n + 1) s.isLt; rw [Nat.succ_mul] at hs'; omega)),
                  fun h => hstep ⟨by have := congrArg Fin.val h; dsimp [pwStepChk, T, W, m'] at *; omega, by
                    have hm := Nat.mul_le_mul_right (W + 1) hs; rw [Nat.succ_mul] at hm
                    have := congrArg Fin.val h; dsimp [pwStepChk, T, W, m'] at *; omega⟩⟩) k _ hk2).trans (hmid_eq u)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (mid v) Finset.univ)) (fun k _ hm => by
            by_contra hnz; obtain ⟨ku, rfl⟩ := hk_only k hnz
            exact hm (Finset.mem_image.mpr ⟨ku, Finset.mem_univ _, rfl⟩)),
        Finset.sum_image (fun u₁ _ u₂ _ heq => flatMid_inj_u m' W n T advBits hadv v u₁ u₂ heq)]
      have hx_len : p[t].1.length = n := hp _ (List.getElem_mem ht)
      let F := if p[t].2 then ampEffectAt A p[t].1 hx_len else 1 - ampEffectAt A p[t].1 hx_len
      have hF_povm : IsPOVMEffect F := by
        have hE := ampEffectAt_povm A p[t].1 hx_len
        cases hpf : p[t].2 <;> simp only [F, hpf, Bool.false_eq_true, ↓reduceIte]
        (· exact ⟨hE.2, by rw [sub_sub_cancel]; exact hE.1⟩); (· exact hE)
      have hop : prefixStepOp A n p t = F * F := by
        unfold prefixStepOp stepOpAt F; simp only [show t < p.length from ht, hx_len, ↓reduceDIte]
      rw [seqRoot, hop, (povm_sq_properties hF_povm).2.1, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun ku _ => by rw [flatStep_mid A n p hp x hx ⟨t, ht⟩ v u' ku, ih (by omega) ku]
private lemma flatBell_mat (m' W n T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (k : Fin (2 ^ postTotalQubits m' W n T)) : let eB := equivOfInj (pwBell m' W n T) (pwBell_inj m' W n T)
    circuitMatrix (tensorSliceCircuit eB (fun _ => bellPairGate)) k (flatMidState m' W n T advBits hadv 0 0) =
      if ∃ v : Fin (2 ^ m'), k = flatMidState m' W n T advBits hadv v v then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m' else 0 := by
  classical intro eB; let Q := postTotalQubits m' W n T; let mid := flatMidState m' W n T advBits hadv
  rcases (prodSliceEquiv eB).surjective k with ⟨⟨yk, gk⟩, rfl⟩
  let rem₀ : { w : Fin Q // ∀ p, pwBell m' W n T p ≠ w } → Bool := fun w => (bitsEquiv Q).symm (mid 0 0) w.1
  have hu0 : mid 0 0 = prodSliceEquiv eB (fun _ => 0, rem₀) := (bitsEquiv Q).symm.injective (funext fun w => by
    rcases eB.surjective w with ⟨⟨i, c⟩ | r, rfl⟩ <;> simp only [prodSliceEquiv, Equiv.coe_fn_mk] <;>
      (dsimp only [Q]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
    · change (bitsEquiv Q).symm (mid 0 0) (pwBell m' W n T (i, c)) = (bitsEquiv 2).symm 0 c
      rw [flatMid_bell]; simp [bitsEquiv]
    · rfl)
  have hrem_eq : ∀ v (r : { w : Fin Q // ∀ p, pwBell m' W n T p ≠ w }), (bitsEquiv Q).symm (mid v v) r.1 = rem₀ r :=
    fun v r => by
      dsimp only [rem₀]; by_cases hw : r.1.val < n + T * (n + 1)
      · rw [flatMid_adv _ _ _ _ _ _ _ _ _ hw, flatMid_adv _ _ _ _ _ _ _ _ _ hw]
      · have hnotB : ¬ (n + T * (n + 1) + 2 ≤ r.1.val ∧ r.1.val < n + T * (n + 1) + 2 + 2 * m') := fun hB =>
          r.2 (⟨(r.1.val - (n + T * (n + 1) + 2)) / 2, by omega⟩, ⟨(r.1.val - (n + T * (n + 1) + 2)) % 2, by omega⟩)
            (Fin.ext (by dsimp [pwBell]; omega))
        dsimp only [mid, flatMidState]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [hw, hnotB]
  change circuitMatrix _ _ (mid 0 0) = if ∃ v : Fin (2 ^ m'), _ = mid v v then _ else 0
  rw [hu0, tensorSliceCircuit_matrix]; simp only [circuitMatrix_bellPairGate]; by_cases hg : gk = rem₀
  · subst hg; simp only [↓reduceIte, one_mul]; by_cases hb : ∀ i : Fin m', (yk i).val.testBit 0 = (yk i).val.testBit 1
    · let v := bitsEquiv m' fun i => (yk i).val.testBit 0
      have hkv : prodSliceEquiv eB (yk, rem₀) = mid v v := (bitsEquiv Q).symm.injective (funext fun w => by
        rcases eB.surjective w with ⟨⟨i, c⟩ | r, rfl⟩ <;> simp only [prodSliceEquiv, Equiv.coe_fn_mk] <;>
          (dsimp only [Q]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
        · change (bitsEquiv 2).symm (yk i) c = (bitsEquiv Q).symm (mid v v) (pwBell m' W n T (i, c))
          rw [flatMid_bell]; rcases c with ⟨_ | _ | _, hc⟩
          · dsimp only [v]; simp only [show (⟨0, hc⟩ : Fin 2) = 0 from rfl, ↓reduceIte, Equiv.symm_apply_apply]; rfl
          · dsimp only [v]; simp only [show (⟨1, hc⟩ : Fin 2) ≠ 0 from Fin.ext_iff.not.mpr (Nat.succ_ne_zero _),
              ↓reduceIte, Equiv.symm_apply_apply]; exact (hb i).symm
          · omega
        · exact (hrem_eq v r).symm)
      simp only [show ∃ v', prodSliceEquiv eB (yk, rem₀) = mid v' v' from ⟨v, hkv⟩, ↓reduceIte]
      rw [show (fun i : Fin m' => if (yk i).val.testBit 0 = (yk i).val.testBit 1 then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) = fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ) from funext fun i =>
          by simp [hb i], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · push Not at hb; rcases hb with ⟨i₀, hi₀⟩
      have hnex : ¬ ∃ v, prodSliceEquiv eB (yk, rem₀) = mid v v := fun ⟨v, hv⟩ => hi₀ (by
        have h0 := congrArg (fun z => (bitsEquiv Q).symm z (eB (.inl (i₀, 0)))) hv
        have h1 := congrArg (fun z => (bitsEquiv Q).symm z (eB (.inl (i₀, 1)))) hv
        simp only [Q, prodSliceEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at h0 h1
        change (yk i₀).val.testBit 0 = (bitsEquiv Q).symm (mid v v) (pwBell m' W n T (i₀, 0)) at h0
        change (yk i₀).val.testBit 1 = (bitsEquiv Q).symm (mid v v) (pwBell m' W n T (i₀, 1)) at h1
        rw [flatMid_bell] at h0 h1; simp only [↓reduceIte, Fin.reduceEq] at h0 h1; exact h0.trans h1.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])]; simp only [hnex, ↓reduceIte]
  · have hnex : ¬ ∃ v, prodSliceEquiv eB (yk, gk) = mid v v := fun ⟨v, hv⟩ => hg (funext fun r => by
      have h1 := congrArg (fun z => (bitsEquiv Q).symm z (eB (.inr r))) hv
      simp only [Q, prodSliceEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply] at h1; exact h1.trans (hrem_eq v r))
    simp only [hg, hnex, ↓reduceIte, zero_mul]
private def flatGoodRem (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (r : flatRem m a n K T) : Bool :=
  let B := n + T * (n + 1); if _ : r.1.val < B then advBits[r.1.val]'(by omega)
  else if r.1.val = B then true else if r.1.val = B + 1 then b
  else if _ : B + 2 ≤ r.1.val ∧ r.1.val < B + 2 + 2 * (m * K) then
    (bitsEquiv (m * K)).symm v ⟨(r.1.val - (B + 2)) / 2, by omega⟩ else false
private lemma flatGoodRem_adv (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (r : flatRem m a n K T) (hr : r.1.val < n + T * (n + 1)) :
    flatGoodRem m a n K T advBits hadv b v r = advBits[r.1.val]'(hadv ▸ hr) := by unfold flatGoodRem; simp [hr]
private lemma flatGoodRem_post (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (r : flatRem m a n K T) (hr : r.1.val = n + T * (n + 1)) :
    flatGoodRem m a n K T advBits hadv b v r = true := by unfold flatGoodRem; simp [hr]
private lemma flatGoodRem_acc (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (r : flatRem m a n K T) (hr : r.1.val = n + T * (n + 1) + 1) :
    flatGoodRem m a n K T advBits hadv b v r = b := by unfold flatGoodRem; simp [hr]
private lemma flatGoodRem_bell (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (r : flatRem m a n K T) (h1 : n + T * (n + 1) + 2 ≤ r.1.val)
    (h2 : r.1.val < n + T * (n + 1) + 2 + 2 * (m * K)) : flatGoodRem m a n K T advBits hadv b v r =
      (bitsEquiv (m * K)).symm v ⟨(r.1.val - (n + T * (n + 1) + 2)) / 2, nat_sub_div2_lt h1 h2⟩ := by
  unfold flatGoodRem; dsimp only; simp only [show ¬ r.1.val < n + T * (n + 1) by omega,
    show r.1.val ≠ n + T * (n + 1) by omega, show r.1.val ≠ n + T * (n + 1) + 1 by omega, h1, h2, and_self,
    ↓reduceDIte, ↓reduceIte]
private lemma flatGoodRem_hi (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (r : flatRem m a n K T) (hr : n + T * (n + 1) + 2 + 2 * (m * K) ≤ r.1.val) :
    flatGoodRem m a n K T advBits hadv b v r = false := by
  unfold flatGoodRem; dsimp only; simp only [show ¬ r.1.val < n + T * (n + 1) by omega,
    show r.1.val ≠ n + T * (n + 1) by omega, show r.1.val ≠ n + T * (n + 1) + 1 by omega,
    show ¬ (n + T * (n + 1) + 2 ≤ r.1.val ∧ r.1.val < n + T * (n + 1) + 2 + 2 * (m * K)) by omega,
    ↓reduceDIte, ↓reduceIte]
private lemma flatGoodRem_bell0 (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v : Fin (2 ^ (m * K))) (i : Fin (m * K))
    (h : ∀ q, finalFwdW m a n K T q ≠ pwBell (m * K) (stepWorkQubits a n K) n T (i, 0)) :
    flatGoodRem m a n K T advBits hadv b v ⟨pwBell (m * K) (stepWorkQubits a n K) n T (i, 0), h⟩ =
    (bitsEquiv (m * K)).symm v i := by
  have hb := pwBell_bounds (m * K) (stepWorkQubits a n K) n T (i, 0)
  rw [flatGoodRem_bell m a n K T advBits hadv b v _ hb.1 hb.2]
  exact congrArg ((bitsEquiv (m * K)).symm v) (Fin.ext (by dsimp [pwBell]; omega))
private lemma finalFwdW_ne_bell_even (m a n K T : ℕ) (r : flatRem m a n K T)
    (h1 : n + T * (n + 1) + 2 ≤ r.1.val) (h2 : r.1.val < n + T * (n + 1) + 2 + 2 * (m * K)) :
    (r.1.val - (n + T * (n + 1) + 2)) % 2 = 0 := by_contra fun hne =>
  r.2 (evalSplitEquiv m a n K (.inr (.inl ⟨(r.1.val - (n + T * (n + 1) + 2)) / 2, nat_sub_div2_lt h1 h2⟩)))
    (Fin.ext (by dsimp only [finalFwdW]; rw [Equiv.symm_apply_apply]; dsimp [pwBell]; exact nat_sub_div2_odd h1 hne))
private lemma finalFwdW_ne_finalW_ge (m a n K T : ℕ) (r : flatRem m a n K T)
    (h1 : n + T * (n + 1) + 2 + 2 * (m * K) + T * (stepWorkQubits a n K + 1) ≤ r.1.val) :
    n + T * (n + 1) + 2 + 2 * (m * K) + T * (stepWorkQubits a n K + 1) + stepWorkQubits a n K ≤ r.1.val :=
  by_contra fun hlt => r.2 (evalSplitEquiv m a n K (.inr (.inr
    ⟨r.1.val - (n + T * (n + 1) + 2 + 2 * (m * K) + T * (stepWorkQubits a n K + 1)), by omega⟩)))
    (Fin.ext (by dsimp only [finalFwdW]; rw [Equiv.symm_apply_apply]; dsimp [pwFinalW]; omega))
private lemma flatPsi_pres {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ) :
    let m := A.base.adviceQubits n; let a := A.base.ancillaQubits n; let K := A.copyCount n; let m' := m * K
    let W := stepWorkQubits a n K; let Q := postTotalQubits m' W n T; let N := T * (W + 1)
    let eB := equivOfInj (pwBell m' W n T) (pwBell_inj m' W n T)
    let bellC := tensorSliceCircuit eB (fun _ => bellPairGate); let pfxC := stepsPrefix A n T T (le_refl T)
    let finalC := finalFwdGateList A n T
    (∀ w : Fin Q, (w.val = n + T * (n + 1) ∨ n + T * (n + 1) + 2 + 2 * m' + N + W ≤ w.val) →
      ∀ y x, circuitMatrix (bellC ++ pfxC ++ finalC) y x ≠ 0 → (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w) ∧
    (∀ w : Fin Q, (w.val < n + T * (n + 1) ∨ w.val = n + T * (n + 1) ∨ w.val = n + T * (n + 1) + 1 ∨
        n + T * (n + 1) + 2 + 2 * m' + N ≤ w.val) →
      ∀ y x, circuitMatrix (bellC ++ pfxC) y x ≠ 0 → (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w) := by
  intro m a K m' W Q N eB bellC pfxC finalC; have hbell_pres : ∀ (w : Fin Q), (∀ p, pwBell m' W n T p ≠ w) →
      ∀ y x, circuitMatrix bellC y x ≠ 0 → (bitsEquiv Q).symm y w = (bitsEquiv Q).symm x w := fun w hw y x h =>
    circuitMatrix_tensor_preserves eB (fun _ => bellPairGate) ⟨w, hw⟩ y x h
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hnb : ∀ p, pwBell m' W n T p ≠ w := fun p h => by
      have hb := pwBell_bounds m' W n T p; rw [h] at hb; rcases hw with hw | hw <;> omega
    have hns : ∀ s : Fin T, (∀ q, stepFwdW m a n K T s q ≠ w) ∧ w ≠ pwStepChk m' W n T s := fun s =>
      ⟨stepFwdW_ne_of_out m a n K T s w
        (hw.elim Or.inl fun h => Or.inr (Or.inr (Nat.le_trans (Nat.le_add_right _ _) h))),
       fun h => by have hb := pwStepChk_total_bounds m' W n T s; rw [← h] at hb; rcases hw with hw | hw <;> omega⟩
    have hnf : ∀ q, finalFwdW m a n K T q ≠ w := flatFinalFwdW_ne m a n K T w
      (by rcases hw with h1 | h2; exact Or.inl (by omega); exact Or.inr (Or.inr (Or.inr h2)))
    have hna : w ≠ pwAcc m' W n T := fun h => by
      have hv := congrArg Fin.val h; dsimp [pwAcc] at hv; rcases hw with hw | hw <;> omega
    exact circuitMatrix_append_preserves _ _ w (circuitMatrix_append_preserves _ _ w (hbell_pres w hnb)
      (flatPfx_pres A n T T (le_refl T) w fun s _ => hns s)) (flatFin_pres A n T w hnf hna)
  · have hnb : ∀ p, pwBell m' W n T p ≠ w := fun p h => by
      have hb := pwBell_bounds m' W n T p; rw [h] at hb; rcases hw with _ | _ | _ | _ <;> omega
    refine circuitMatrix_append_preserves _ _ w (hbell_pres w hnb) ?_; rcases hw with h1 | hw'
    · exact flatPfx_pres_adv A n T T (le_refl T) w h1
    · exact flatPfx_pres A n T T (le_refl T) w fun s _ => ⟨stepFwdW_ne_of_out m a n K T s w hw', fun h => by
        have hb := pwStepChk_total_bounds m' W n T s; rw [← h] at hb; rcases hw' with hw' | hw' | hw' <;> omega⟩
private lemma flatPsi_fin_eval {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n T : ℕ)
    (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v₀ : Fin (2 ^ (A.base.adviceQubits n * A.copyCount n)))
    (zF : Fin (2 ^ evalFwdQubits (A.base.adviceQubits n) (A.base.ancillaQubits n) n (A.copyCount n)))
    (k₁ : Fin (2 ^ postTotalQubits (A.base.adviceQubits n * A.copyCount n)
      (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n T)) :
    let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n; let k_maj := 6 * A.repParam n
    let K := A.copyCount n; let m' := m * K; let W := stepWorkQubits a n K; let Q := postTotalQubits m' W n T
    let eF := equivOfInj (finalFwdW m a n K T) (finalFwdW_inj m a n K T)
    let tgtLocal := evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0))))
    let goodRem := flatGoodRem m a n K T advBits hadv b
    let remKMid : flatRem m a n K T → Bool := fun r => if r.1.val = n + T * (n + 1) then false else goodRem v₀ r
    let remNext : flatRem m a n K T → Bool := fun r =>
      if r.1.val = n + T * (n + 1) + 1 then b ^^ (bitsEquiv _).symm zF tgtLocal else remKMid r
    circuitMatrix (finalFwdGateList A n T) (basisEquiv eF (zF, remKMid)) k₁ =
      if ∀ r, (bitsEquiv Q).symm k₁ r.1 = remNext r then
        circuitMatrix (evalFwdCirc S k_maj n) zF (bitsEquiv _ fun q => (bitsEquiv Q).symm k₁ (finalFwdW m a n K T q))
      else 0 := by
  intro S m a k_maj K m' W Q eF tgtLocal goodRem remKMid remNext
  have hnf_acc := flatFinalFwdW_ne m a n K T (pwAcc m' W n T) (Or.inl (by dsimp [pwAcc]; omega))
  rcases (basisEquiv eF).surjective k₁ with ⟨⟨k₁F, rK1⟩, rfl⟩
  dsimp only [finalFwdGateList]; rw [circuitMatrix_append, Matrix.mul_apply]
  have hcn : ∀ z₁, circuitMatrix [.gateCNOT (finalFwdW m a n K T tgtLocal) (pwAcc m' W n T) (hnf_acc tgtLocal)]
      (basisEquiv eF (zF, remKMid)) z₁ = if basisEquiv eF (zF, remNext) = z₁ then 1 else 0 := fun z₁ => by
    rw [circuitMatrix, circuitMatrix, Matrix.one_mul]; dsimp only [gateMatrix]
    have hfa : finalFwdW m a n K T tgtLocal ≠ pwAcc m' W n T := hnf_acc tgtLocal
    have hpt : cnotPerm (finalFwdW m a n K T tgtLocal) (pwAcc m' W n T) (basisEquiv eF (zF, remKMid)) =
        basisEquiv eF (zF, remNext) := by
      apply (bitsEquiv Q).symm.injective; rw [bitsEquiv_symm_cnotPerm]; funext w
      rcases eF.surjective w with ⟨q | r, rfl⟩
      · rw [show eF (.inl q) = finalFwdW m a n K T q from rfl, Function.update_of_ne (hnf_acc q),
          show finalFwdW m a n K T q = eF (.inl q) from rfl, basisEquiv_inl, basisEquiv_inl]
      · by_cases ha : r.1 = pwAcc m' W n T
        · rw [show eF (.inr r) = r.1 from rfl, ha, Function.update_self,
            show pwAcc m' W n T = eF (.inr ⟨pwAcc m' W n T, hnf_acc⟩) from rfl, basisEquiv_inr,
            show finalFwdW m a n K T tgtLocal = eF (.inl tgtLocal) from rfl, basisEquiv_inl, basisEquiv_inr]
          have hval : (pwAcc m' W n T).val = n + T * (n + 1) + 1 := rfl
          dsimp [remNext, remKMid, goodRem, flatGoodRem]; simp [hval]; rfl
        · rw [show eF (.inr r) = r.1 from rfl, Function.update_of_ne ha, show r.1 = eF (.inr r) from rfl,
            basisEquiv_inr, basisEquiv_inr]
          simp [remNext, show r.1.val ≠ n + T * (n + 1) + 1 from fun h => ha (Fin.ext (by dsimp [pwAcc]; omega))]
    rw [← hpt]; exact if_congr ⟨fun h => h ▸ cnotPerm_invol hfa z₁, fun h => h ▸ cnotPerm_invol hfa _⟩ rfl rfl
  rw [Finset.sum_congr rfl fun z₁ _ => by rw [hcn z₁, ite_mul, one_mul, zero_mul], Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  change circuitMatrix (liftCircuit (fun i => eF (.inl i)) (fun _ _ h => Sum.inl.inj (eF.injective h))
    (evalFwdCirc S k_maj n)) (basisEquiv eF (zF, remNext)) (basisEquiv eF (k₁F, rK1)) = _
  rw [circuitMatrix_liftCircuit eF (evalFwdCirc S k_maj n)]; have hkF : (bitsEquiv (evalFwdQubits m a n K) fun q =>
      (bitsEquiv Q).symm (basisEquiv eF (k₁F, rK1)) (finalFwdW m a n K T q)) = k₁F := (bitsEquiv _).symm.injective
    (funext fun q => by rw [congrFun (Equiv.symm_apply_apply (bitsEquiv _) _) q]; exact basisEquiv_inl eF k₁F rK1 q)
  have hr_iff : remNext = rK1 ↔ ∀ r, (bitsEquiv Q).symm (basisEquiv eF (k₁F, rK1)) r.1 = remNext r :=
    ⟨fun h r => by rw [show r.1 = eF (.inr r) from rfl, basisEquiv_inr, h],
     fun h => funext fun r => (h r).symm.trans (by rw [show r.1 = eF (.inr r) from rfl, basisEquiv_inr])⟩
  rw [hkF]; exact if_congr hr_iff rfl rfl
private lemma flatPsi_hkMid_eq (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1)) (b : Bool)
    (v₀ : Fin (2 ^ (m * K))) (z : Fin (2 ^ postTotalQubits (m * K) (stepWorkQubits a n K) n T))
    (hz_post : (bitsEquiv _).symm z (pwPost (m * K) (stepWorkQubits a n K) n T) = true) (hv0 : ∀ r : flatRem m a n K T,
      (bitsEquiv _).symm z r.1 = flatGoodRem m a n K T advBits hadv b v₀ r) :
    let m' := m * K; let W := stepWorkQubits a n K; let Q := postTotalQubits m' W n T; let N := T * (W + 1)
    let azC := liftCircuit (azW m' W n T) (azW_inj m' W n T) (allZeroCircuit N)
    bitsEquiv Q (evalPermCircuit azC.reverse ((bitsEquiv Q).symm z)) = setBit Q (pwPost m' W n T) false z := by
  intro m' W Q N azC
  have haz := evalPermCircuit_liftCircuit (azW m' W n T) (azW_inj m' W n T) _ (allZeroCircuit_spec_any N).1
  have haz_cl := haz.1; have haz_l := haz.2; let z0 := setBit Q (pwPost m' W n T) false z
  have hfw : evalPermCircuit azC ((bitsEquiv Q).symm z0) = (bitsEquiv Q).symm z := by
    have hl := haz_l ((bitsEquiv Q).symm z0)
    have hlo_hi : (∀ j : Fin N, (bitsEquiv Q).symm z0 (azW m' W n T ⟨j.val, by omega⟩) = false) ∧
        ∀ j (hj : j < N), (bitsEquiv Q).symm z0 (azW m' W n T ⟨N + j, by omega⟩) = false :=
      ⟨fun j => by
          rw [azW_lo m' W n T j.val j.isLt, bitsEquiv_symm_setBit,
            Function.update_of_ne (Fin.ext_iff.not.mpr (by dsimp [pwPost]; omega)), hv0 ⟨_, flatFinalFwdW_ne m a n K T _
            (Or.inr (Or.inr (Or.inl ⟨Nat.le_add_right _ j.val, Nat.add_lt_add_left j.isLt _⟩)))⟩]
          exact flatGoodRem_hi m a n K T advBits hadv b v₀ _ (Nat.le_add_right _ j.val),
        fun j hj => by
        rw [azW_hi m' W n T j hj, bitsEquiv_symm_setBit, Function.update_of_ne
          (Fin.ext_iff.not.mpr (by dsimp [pwPost]; omega)), hv0 ⟨_, flatFinalFwdW_ne m a n K T _
          (Or.inr (Or.inr (Or.inr (Nat.le_add_right _ j))))⟩]; exact flatGoodRem_hi m a n K T advBits hadv b v₀ _
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
    have hs := (allZeroCircuit_spec_any N).2.2 (fun u => (bitsEquiv Q).symm z0 (azW m' W n T u)) hlo_hi.2
    funext w; by_cases hmem : ∃ u, azW m' W n T u = w
    · rcases hmem with ⟨u, rfl⟩; rw [hl.1 u]; by_cases h1 : u.val < N
      · have h0 := hlo_hi.1 ⟨u.val, h1⟩; rw [bitsEquiv_symm_setBit, Function.update_of_ne
          (Fin.ext_iff.not.mpr (by rw [azW_lo m' W n T u.val h1]; dsimp [pwPost]; omega))] at h0
        exact (hs.1 u.val h1).trans ((hlo_hi.1 ⟨u.val, h1⟩).trans h0.symm)
      · by_cases h2 : u.val < N + N
        · have hj : u.val - N < N := by omega
          have h0 := hlo_hi.2 (u.val - N) hj; rw [bitsEquiv_symm_setBit, Function.update_of_ne
            (Fin.ext_iff.not.mpr (by rw [azW_hi m' W n T _ hj]; dsimp [pwPost]; omega))] at h0
          rw [show u = ⟨N + (u.val - N), by omega⟩ from Fin.ext (by dsimp; omega)]
          exact (hs.2.1 (u.val - N) hj).trans h0.symm
        · rw [show u = ⟨N + N, by omega⟩ from Fin.ext (by have := u.isLt; dsimp [N] at h1 h2 ⊢; omega),
            hs.2.2, azW_post, decide_eq_true hlo_hi.1, bitsEquiv_symm_setBit, Function.update_self, hz_post]; rfl
    · push Not at hmem; rw [hl.2 w (fun u => (hmem u).symm), bitsEquiv_symm_setBit,
        Function.update_of_ne fun h => hmem ⟨N + N, by omega⟩ (h ▸ azW_post m' W n T)]
  have h1 := congrArg (fun f => bitsEquiv Q (evalPermCircuit azC.reverse f)) hfw
  rw [evalPermCircuit_reverse azC haz_cl, Equiv.apply_symm_apply] at h1; exact h1.symm
private lemma flatPsi_hmid_rem (m a n K T : ℕ) (advBits : Word) (hadv : advBits.length = n + T * (n + 1))
    (b b_tgt : Bool) (v₀ u' : Fin (2 ^ (m * K))) (htb : b_tgt = b)
    (r : { w : Fin (postTotalQubits (m * K) (stepWorkQubits a n K) n T) // ∀ q, finalFwdW m a n K T q ≠ w }) :
    (bitsEquiv _).symm (flatMidState (m * K) (stepWorkQubits a n K) n T advBits hadv v₀ u') r.1 =
      if r.1.val = n + T * (n + 1) + 1 then b ^^ b_tgt
      else if r.1.val = n + T * (n + 1) then false else flatGoodRem m a n K T advBits hadv b v₀ r := by
  let B := n + T * (n + 1); let m' := m * K; let W := stepWorkQubits a n K; by_cases hw : r.1.val < B
  · rw [flatMid_adv _ _ _ _ _ _ _ _ _ hw,
    ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_of_lt hw))),
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_lt hw)), flatGoodRem_adv _ _ _ _ _ _ _ _ _ r hw]
  · have hgeB : B ≤ r.1.val := Nat.le_of_not_lt hw; by_cases hB0 : r.1.val = B
    · rw [flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inl hB0), ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
        ite_eq_left_iff.mpr (fun h => absurd hB0 h)]
    · by_cases hB1 : r.1.val = B + 1
      · rw [flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl hB1)), ite_eq_left_iff.mpr (fun h => absurd hB1 h), htb,
        Bool.xor_self]
      · have hgeB2 : B + 2 ≤ r.1.val := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hB1), ite_eq_right_iff.mpr (fun h => absurd h hB0)]
        by_cases hBl : r.1.val < B + 2 + 2 * m'
        · have heven := finalFwdW_ne_bell_even m a n K T r hgeB2 hBl
          rw [flatGoodRem_bell m a n K T advBits hadv b v₀ r hgeB2 hBl]; dsimp only [B, m'] at hw hgeB2 hBl
          dsimp only [flatMidState]; rw [Equiv.symm_apply_apply]
          simp only [hw, hgeB2, hBl, and_self, heven, ↓reduceDIte, ↓reduceIte]
        · have hgeHi := Nat.le_of_not_lt hBl
          rw [flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr hgeHi)), flatGoodRem_hi m a n K T advBits hadv b v₀ r hgeHi]
private lemma flatPsi_not_hex {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word) (hx : x.length = n) (b : Bool)
    (z : Fin (2 ^ postQ A n p.length))
    (hz_post : (bitsEquiv _).symm z (pwPost (A.ampQubits n)
      (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n p.length) = true)
    (hz_acc : (bitsEquiv _).symm z (pwAcc (A.ampQubits n)
      (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n p.length) = b)
    (hnz : circuitMatrix (tensorSliceCircuit (equivOfInj (pwBell (A.ampQubits n)
        (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n p.length)
        (pwBell_inj _ _ _ _)) (fun _ => bellPairGate) ++
        stepsPrefix A n p.length p.length (le_refl p.length) ++ finalFwdGateList A n p.length)
      (bitsEquiv _ (evalPermCircuit (liftCircuit (azW (A.ampQubits n)
        (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)) n p.length) (azW_inj _ _ _ _)
        (allZeroCircuit (p.length * (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n) + 1)))).reverse
        ((bitsEquiv _).symm z)))
      (flatMidState (A.ampQubits n) (stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n))
        n p.length (x ++ encodeAdviceSeq p) (advBits_props n p hp x hx).1 0 0) ≠ 0) :
    ∃ v : Fin (2 ^ (A.base.adviceQubits n * A.copyCount n)),
      ∀ r, (bitsEquiv _).symm z r.1 = flatGoodRem (A.base.adviceQubits n) (A.base.ancillaQubits n) n
        (A.copyCount n) p.length (x ++ encodeAdviceSeq p) (advBits_props n p hp x hx).1 b v r := by
  let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n; let K := A.copyCount n
  let m' := m * K; let T := p.length; let W := stepWorkQubits a n K; let Q := postTotalQubits m' W n T
  let N := T * (W + 1); let hadv := (advBits_props n p hp x hx).1; let advBits := x ++ encodeAdviceSeq p
  let mid := flatMidState m' W n T advBits hadv; let azC := liftCircuit _ (azW_inj m' W n T) (allZeroCircuit N)
  let kMid : Fin (2 ^ Q) := bitsEquiv Q (evalPermCircuit azC.reverse ((bitsEquiv Q).symm z))
  have ⟨hpre_avoid_az, hbp_pres_rest⟩ := flatPsi_pres A n T
  have haz := evalPermCircuit_liftCircuit (azW m' W n T) (azW_inj m' W n T) _ (allZeroCircuit_spec_any N).1
  have hzeq : (bitsEquiv Q).symm z = evalPermCircuit azC ((bitsEquiv Q).symm kMid) := by
    dsimp only [kMid]; rw [Equiv.symm_apply_apply, eq_comm]
    simpa using evalPermCircuit_reverse azC.reverse (fun g => haz.1 g ∘ List.mem_reverse.mp) ((bitsEquiv Q).symm z)
  have hk_post : (bitsEquiv Q).symm kMid (pwPost m' W n T) = false :=
    (hpre_avoid_az _ (Or.inl rfl) kMid (mid 0 0) hnz).trans (flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inl rfl))
  have hk_scr : ∀ j (hj : j < N), (bitsEquiv Q).symm kMid (azW m' W n T ⟨N + j, by omega⟩) = false := fun j hj => by
    rw [azW_hi m' W n T j hj]; exact (hpre_avoid_az _ (Or.inr (Nat.le_add_right _ j)) kMid (mid 0 0) hnz).trans
      (flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (by dsimp [m', m, a, K, W, T, S]; omega))))
  have hs := (allZeroCircuit_spec_any N).2.2 (fun u => (bitsEquiv Q).symm kMid (azW m' W n T u)) hk_scr
  have hl := haz.2 ((bitsEquiv Q).symm kMid)
  have hz_all0 : ∀ j : Fin N, (bitsEquiv Q).symm kMid (azW m' W n T ⟨j.val, by omega⟩) = false := by
    have h1 := congrFun hzeq (pwPost m' W n T)
    rw [hz_post, ← azW_post m' W n T, hl.1 ⟨N + N, by omega⟩, hs.2.2, azW_post, hk_post, Bool.false_xor] at h1
    exact decide_eq_true_eq.mp h1.symm
  have hne_az : ∀ (w : Fin Q), (w.val < n + T * (n + 1) ∨ w.val = n + T * (n + 1) + 1 ∨
      (n + T * (n + 1) + 2 ≤ w.val ∧ w.val < n + T * (n + 1) + 2 + 2 * m')) →
      (bitsEquiv Q).symm z w = (bitsEquiv Q).symm kMid w := fun w hw => by
    rw [hzeq, hl.2 w (fun u hu => azW_ne_of_region m' W n T w hw u hu.symm)]
  refine ⟨bitsEquiv m' fun i => (bitsEquiv Q).symm z (pwBell m' W n T (i, 0)), fun r => ?_⟩
  let B := n + T * (n + 1); by_cases hw : r.1.val < B
  · rw [flatGoodRem_adv _ _ _ _ _ _ _ _ _ r hw]
    have hna : r.1 ≠ pwAcc m' W n T := fun h => by have := congrArg Fin.val h; dsimp [pwAcc] at this; omega
    rw [hne_az r.1 (Or.inl hw), circuitMatrix_append_preserves _ (finalFwdGateList A n T) r.1
      (hbp_pres_rest r.1 (Or.inl hw)) (flatFin_pres A n T r.1 r.2 hna) kMid (mid 0 0) hnz,
        flatMid_adv _ _ _ _ _ _ _ _ _ hw]
  · by_cases hB0 : r.1.val = B
    · rw [flatGoodRem_post _ _ _ _ _ _ _ _ _ r hB0, show r.1 = pwPost m' W n T from Fin.ext hB0, hz_post]
    · by_cases hB1 : r.1.val = B + 1
      · rw [flatGoodRem_acc _ _ _ _ _ _ _ _ _ r hB1, show r.1 = pwAcc m' W n T from Fin.ext hB1, hz_acc]
      · have hgeB2 := (by omega : B + 2 ≤ r.1.val); by_cases hBl : r.1.val < B + 2 + 2 * m'
        · rw [flatGoodRem_bell m a n K T advBits hadv b _ r hgeB2 hBl,
            congrFun (Equiv.symm_apply_apply (bitsEquiv m') _) _]
          exact congrArg ((bitsEquiv Q).symm z) (Fin.ext (by
            dsimp [pwBell]; exact (nat_sub_div2_even hgeB2 (finalFwdW_ne_bell_even m a n K T r hgeB2 hBl)).symm))
        · have hgeHi := Nat.le_of_not_lt hBl
          rw [flatGoodRem_hi m a n K T advBits hadv b _ r hgeHi]; by_cases hSt : r.1.val < B + 2 + 2 * m' + N
          · have hsub : r.1.val - (B + 2 + 2 * m') < N := Nat.sub_lt_left_of_lt_add hgeHi hSt
            rw [hzeq, show r.1 = azW m' W n T ⟨r.1.val - (B + 2 + 2 * m'), by omega⟩ from
                (Fin.ext (by dsimp; omega)).trans (azW_lo m' W n T _ hsub).symm,
              hl.1 _, hs.1 _ hsub, hz_all0 ⟨r.1.val - (B + 2 + 2 * m'), hsub⟩]
          · have hgeFw := finalFwdW_ne_finalW_ge m a n K T r (Nat.le_of_not_lt hSt)
            have hsub : r.1.val - (B + 2 + 2 * m' + N + W) < N := Nat.sub_lt_left_of_lt_add hgeFw
              (by simpa [Q, postTotalQubits, postAncQubits, N, W, m', B, Nat.add_assoc] using r.1.isLt)
            rw [hzeq, show r.1 = azW m' W n T ⟨N + (r.1.val - (B + 2 + 2 * m' + N + W)), by
                dsimp [N] at hsub ⊢; omega⟩ from
                (Fin.ext (Nat.add_sub_cancel' hgeFw).symm).trans (azW_hi m' W n T _ hsub).symm, hl.1 _, hs.2.1 _ hsub]
private lemma flatPsi_eval {L : Word → Bool} (A : AmplifiedQuantumAdvice L) (n : ℕ)
    (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word) (hx : x.length = n) (b : Bool)
    (z : Fin (2 ^ postQ A n p.length))
    (hz : (z.val.testBit (n + p.length * (n + 1)) && (z.val.testBit (n + p.length * (n + 1) + 1) == b)) = true) :
    let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n
    let k_maj := 6 * A.repParam n; let K := A.copyCount n; let m' := m * K
    let T := p.length; let W := stepWorkQubits a n K; let hadv := (advBits_props n p hp x hx).1
    let xFun : Fin n → Bool := fun j => x[j.val]'(hx ▸ j.isLt)
    let tgtLocal := evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0))))
    circuitMatrix (wordPrepareGatesAux 0 (x ++ encodeAdviceSeq p) ++ adaptivePostCircuit A n T) z 0 =
      if ∃ v : Fin (2 ^ m'),
          ∀ r, (bitsEquiv _).symm z r.1 = flatGoodRem m a n K T (x ++ encodeAdviceSeq p) hadv b v r then
        let v := bitsEquiv m' fun i => (bitsEquiv _).symm z (pwBell m' W n T (i, 0))
        let zF := bitsEquiv (evalFwdQubits m a n K) fun q => (bitsEquiv _).symm z (finalFwdW m a n K T q)
        if (bitsEquiv _).symm zF tgtLocal = b then ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m' * ∑ u' : Fin (2 ^ m'),
            circuitMatrix (evalFwdCirc S k_maj n) zF (evalMidZero m a n K xFun u') *
              seqRoot (prefixStepOp A n p) 1 T u' v
        else 0
      else 0 := by
  classical intro S m a k_maj K m' T W hadv xFun tgtLocal
  let Q := postTotalQubits m' W n T; let N := T * (W + 1); let advBits := x ++ encodeAdviceSeq p
  let mid := flatMidState m' W n T advBits hadv; let goodRem := flatGoodRem m a n K T advBits hadv b
  let eB := equivOfInj (pwBell m' W n T) (pwBell_inj m' W n T)
  let eF := equivOfInj (finalFwdW m a n K T) (finalFwdW_inj m a n K T)
  let bellC := tensorSliceCircuit eB (fun _ => bellPairGate); let pfxC := stepsPrefix A n T T (le_refl T)
  let finalC := finalFwdGateList A n T; let azC := liftCircuit (azW m' W n T) (azW_inj m' W n T) (allZeroCircuit N)
  let prepC : List (QuantumGate Q) := wordPrepareGatesAux 0 advBits
  have hadv_x := (advBits_props n p hp x hx).2.1; have hadv_len : advBits.length = n + T * (n + 1) := hadv
  have hprep : ∀ k : Fin (2 ^ Q), circuitMatrix prepC k 0 = if mid 0 0 = k then 1 else 0 := fun k => by
    rw [circuitMatrix_classical prepC (wordPrepareGatesAux_classical 0 advBits) k 0]
    have h0 : bitsEquiv Q (evalPermCircuit prepC ((bitsEquiv Q).symm 0)) = mid 0 0 := by
      apply (bitsEquiv Q).symm.injective; funext w; rw [Equiv.symm_apply_apply]
      rw [show (bitsEquiv Q).symm (0 : Fin (2 ^ Q)) = fun _ => false from funext fun _ => by simp [bitsEquiv],
        evalPermCircuit_wordPrepareGatesAux 0 advBits (by dsimp [Q, postTotalQubits, postAncQubits]; omega)]
      by_cases hw : w.val < n + T * (n + 1)
      · rw [flatMid_adv _ _ _ _ _ _ _ _ _ hw]; simp [hadv_len, hw]
      · rw [dite_eq_right_iff.mpr (fun h => False.elim (hw (hadv_len ▸ (Nat.zero_add advBits.length ▸ h.2))))]
        dsimp only [mid, flatMidState]; rw [Equiv.symm_apply_apply, dite_eq_right_iff.mpr (fun h => False.elim (hw h))]
        split_ifs <;> simp [bitsEquiv]
    rw [h0]
  have ⟨_, hbp_pres_rest⟩ := flatPsi_pres A n T
  have haz := evalPermCircuit_liftCircuit (azW m' W n T) (azW_inj m' W n T) _ (allZeroCircuit_spec_any N).1
  have hcirc : wordPrepareGatesAux 0 (x ++ encodeAdviceSeq p) ++ adaptivePostCircuit A n T =
      prepC ++ (bellC ++ pfxC ++ finalC) ++ azC := by
    dsimp only [adaptivePostCircuit, prepC, bellC, pfxC, finalC, azC, advBits, eB, m', W, N, m, a, K, S]
    simp only [List.append_assoc]
  rw [hcirc, circuitMatrix_append, Matrix.mul_apply, circuitMatrix_append]
  let kMid : Fin (2 ^ Q) := bitsEquiv Q (evalPermCircuit azC.reverse ((bitsEquiv Q).symm z))
  have hcol : (∑ k, circuitMatrix azC z k * (circuitMatrix (bellC ++ pfxC ++ finalC) * circuitMatrix prepC) k 0) =
      circuitMatrix (bellC ++ pfxC ++ finalC) kMid (mid 0 0) := by
    rw [Finset.sum_congr rfl fun k _ => by
        rw [circuitMatrix_classical_row azC haz.1 z k, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun j _ => by rw [hprep j, mul_ite, mul_one, mul_zero], Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]; rfl
  rw [hcol]; have hpa := Bool.and_eq_true _ _ |>.mp hz
  have hz_post : (bitsEquiv Q).symm z (pwPost m' W n T) = true := hpa.1
  have hz_acc : (bitsEquiv Q).symm z (pwAcc m' W n T) = b := beq_iff_eq.mp hpa.2
  have hnf_post := flatFinalFwdW_ne m a n K T (pwPost m' W n T) (Or.inl (by dsimp [pwPost]; omega))
  have hnf_acc := flatFinalFwdW_ne m a n K T (pwAcc m' W n T) (Or.inl (by dsimp [pwAcc]; omega))
  change circuitMatrix (bellC ++ pfxC ++ finalC) kMid (mid 0 0) =
    if ∃ v : Fin (2 ^ m'), ∀ r, (bitsEquiv Q).symm z r.1 = goodRem v r then _ else 0
  by_cases hex : ∃ v : Fin (2 ^ m'), ∀ r, (bitsEquiv Q).symm z r.1 = goodRem v r
  · simp only [hex, ↓reduceIte]; rcases hex with ⟨v₀, hv0⟩
    have hv_eq : (bitsEquiv m' fun i => (bitsEquiv Q).symm z (pwBell m' W n T (i, 0))) = v₀ :=
      (bitsEquiv m').symm.injective (funext fun i => by
        rw [congrFun (Equiv.symm_apply_apply (bitsEquiv m') _) i,
          hv0 ⟨pwBell m' W n T (i, 0), flatFinalFwdW_ne m a n K T _ (Or.inr (Or.inl ⟨i, rfl⟩))⟩]
        exact flatGoodRem_bell0 m a n K T advBits hadv b v₀ i _)
    rw [hv_eq]; let zF := bitsEquiv (evalFwdQubits m a n K) fun q => (bitsEquiv Q).symm z (finalFwdW m a n K T q)
    have hkMid_eq : kMid = setBit Q (pwPost m' W n T) false z :=
      flatPsi_hkMid_eq m a n K T advBits hadv b v₀ z hz_post hv0
    rw [circuitMatrix_append, Matrix.mul_apply]
    let remKMid : flatRem m a n K T → Bool := fun r => if r.1.val = n + T * (n + 1) then false else goodRem v₀ r
    let remNext : flatRem m a n K T → Bool := fun r =>
      if r.1.val = n + T * (n + 1) + 1 then b ^^ (bitsEquiv _).symm zF tgtLocal else remKMid r
    have hkMid_b : kMid = basisEquiv eF (zF, remKMid) := by
      apply (bitsEquiv Q).symm.injective; funext w; rcases eF.surjective w with ⟨q | r, rfl⟩
      · rw [basisEquiv_inl, hkMid_eq, bitsEquiv_symm_setBit, show eF (.inl q) = finalFwdW m a n K T q from rfl,
          Function.update_of_ne (hnf_post q)]; dsimp only [zF]; rw [Equiv.symm_apply_apply]
      · rw [basisEquiv_inr, hkMid_eq, bitsEquiv_symm_setBit]
        by_cases hp : r.1 = pwPost m' W n T
        · rw [show eF (.inr r) = r.1 from rfl, hp, Function.update_self]; simp [remKMid, hp, pwPost]
        · rw [show eF (.inr r) = r.1 from rfl, Function.update_of_ne hp, hv0 r]
          simp [remKMid, show r.1.val ≠ n + T * (n + 1) from fun h => hp (Fin.ext (by dsimp [pwPost]; omega))]
    have hfin_eval : ∀ k₁ : Fin (2 ^ Q), circuitMatrix finalC kMid k₁ =
        if ∀ r, (bitsEquiv Q).symm k₁ r.1 = remNext r then circuitMatrix (evalFwdCirc S k_maj n) zF
        (bitsEquiv _ fun q => (bitsEquiv Q).symm k₁ (finalFwdW m a n K T q)) else 0 := fun k₁ => by
      rw [hkMid_b]; exact flatPsi_fin_eval A n T advBits hadv b v₀ zF k₁
    have hmid_rem : (bitsEquiv _).symm zF tgtLocal = b → ∀ u' r,
        (bitsEquiv Q).symm (mid v₀ u') r.1 = remNext r := fun htb u' r =>
      flatPsi_hmid_rem m a n K T advBits hadv b ((bitsEquiv _).symm zF tgtLocal) v₀ u' htb r
    have hterm_only : ∀ k₁ : Fin (2 ^ Q),
        circuitMatrix finalC kMid k₁ * circuitMatrix (bellC ++ pfxC) k₁ (mid 0 0) ≠ 0 →
        (bitsEquiv _).symm zF tgtLocal = b ∧ ∃ u' : Fin (2 ^ m'), k₁ = mid v₀ u' := fun k₁ hnz => by
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hnz; rw [hfin_eval k₁] at h1
      have hrem : ∀ r, (bitsEquiv Q).symm k₁ r.1 = remNext r := by_contra fun hne => h1 (by simp only [hne, ↓reduceIte])
      have hk1_acc : (bitsEquiv Q).symm k₁ (pwAcc m' W n T) = false :=
        (hbp_pres_rest _ (Or.inr (Or.inr (Or.inl rfl))) k₁ (mid 0 0) h2).trans
          (flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)))
      have hacc_r := hrem ⟨pwAcc m' W n T, hnf_acc⟩; rw [hk1_acc] at hacc_r; simp [remNext, pwAcc] at hacc_r
      have htb : (bitsEquiv _).symm zF tgtLocal = b := by
        revert hacc_r; cases (bitsEquiv _).symm zF tgtLocal <;> cases b <;> decide
      let u' : Fin (2 ^ m') := bitsEquiv m' fun i => (bitsEquiv Q).symm k₁ (pwBell m' W n T (i, 1))
      refine ⟨htb, u', (bitsEquiv Q).symm.injective (funext fun w => ?_)⟩
      by_cases hmem : ∃ q, finalFwdW m a n K T q = w
      · rcases hmem with ⟨q, rfl⟩; dsimp only [finalFwdW]; rcases hq : (evalSplitEquiv m a n K).symm q with j | i | wk
        · exact (hbp_pres_rest _ (Or.inl (Nat.lt_add_right _ j.isLt)) k₁ (mid 0 0) h2).trans
            ((flatMid_adv _ _ _ _ _ _ _ _ _ (Nat.lt_add_right _ j.isLt)).trans
              (flatMid_adv _ _ _ _ _ _ _ _ _ (Nat.lt_add_right _ j.isLt)).symm)
        · rw [flatMid_bell]; simp [u']; rfl
        · exact (hbp_pres_rest _ (Or.inr (Or.inr (Or.inr (Nat.le_add_right _ _)))) k₁ (mid 0 0) h2).trans
            ((flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (by dsimp [pwFinalW, m', m, a, K, W, T, S]; omega)))).trans
              (flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (by dsimp [pwFinalW, m', m, a, K, W, T, S]; omega)))).symm)
      · push Not at hmem; exact (hrem ⟨w, hmem⟩).trans (hmid_rem htb u' ⟨w, hmem⟩).symm
    change _ = if (bitsEquiv _).symm zF tgtLocal = b then _ else 0; by_cases htb : (bitsEquiv _).symm zF tgtLocal = b
    · simp only [htb, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (mid v₀) Finset.univ)) (fun k₁ _ hm => by
            by_contra hnz; obtain ⟨_, u', rfl⟩ := hterm_only k₁ hnz
            exact hm (Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩)),
        Finset.sum_image (fun u₁ _ u₂ _ heq => flatMid_inj_u m' W n T advBits hadv v₀ u₁ u₂ heq), Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_; have hbp : circuitMatrix (bellC ++ pfxC) (mid v₀ u') (mid 0 0) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m' * seqRoot (prefixStepOp A n p) 1 T u' v₀ := by
        rw [circuitMatrix_append, Matrix.mul_apply]
        have honly : ∀ k, circuitMatrix pfxC (mid v₀ u') k * circuitMatrix bellC k (mid 0 0) = if k = mid v₀ v₀ then
            seqRoot (prefixStepOp A n p) 1 T u' v₀ * ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m' else 0 := fun k => by
          rw [flatBell_mat m' W n T advBits hadv k]; split_ifs with h1 h2 h3
          · subst h2; rw [flatPfx_mid A n p hp x hx T (le_refl T) v₀ u' v₀]
          · rcases h1 with ⟨v₁, rfl⟩
            obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m', (bitsEquiv m').symm v₁ i ≠ (bitsEquiv m').symm v₀ i := by
              by_contra hall; push Not at hall; exact h2 (by rw [(bitsEquiv m').symm.injective (funext hall)])
            have h0 : circuitMatrix pfxC (mid v₀ u') (mid v₁ v₁) = 0 := by
              by_contra hnz; have heq := flatPfx_pres A n T T (le_refl T) (pwBell m' W n T (i₀, 0)) (fun s _ =>
                ⟨stepFwdW_ne_pwBell0 m a n K T s i₀, pwBell0_ne_pwStepChk m' W n T s i₀⟩) _ _ hnz
              rw [flatMid_bell, flatMid_bell] at heq; exact hi₀ heq.symm
            rw [h0, zero_mul]
          (· subst h3; exact absurd ⟨v₀, rfl⟩ h1); (· simp)
        rw [Finset.sum_congr rfl fun k _ => honly k, Finset.sum_ite_eq']; simp [mul_comm]
      have hfe : circuitMatrix finalC kMid (mid v₀ u') =
          circuitMatrix (evalFwdCirc S k_maj n) zF (evalMidZero m a n K xFun u') := by
        rw [hfin_eval (mid v₀ u')]; simp only [hmid_rem htb u', implies_true, ↓reduceIte]
        refine congrArg (circuitMatrix (evalFwdCirc S k_maj n) zF) ((bitsEquiv _).symm.injective (funext fun q => ?_))
        rw [Equiv.symm_apply_apply]; dsimp only [finalFwdW]; rcases hq : (evalSplitEquiv m a n K).symm q with j | i | wk
        · have hqe : q = evalWireEquiv m a n K (.inl j) := by
            simpa [evalSplitEquiv] using (Equiv.symm_apply_eq (evalSplitEquiv m a n K)).mp hq
          rw [flatMid_adv _ _ _ _ _ _ _ _ _ (Nat.lt_add_right _ j.isLt), hqe]
          dsimp only [evalMidZero, evalPackEquiv, Equiv.coe_fn_mk, K, k_maj, m, a, S, AmplifiedQuantumAdvice.copyCount]
          rw [Equiv.symm_apply_apply]; simp [xFun, advBits]; exact hadv_x j
        · have hqe : q = evalWireEquiv m a n K (.inr (.inl i)) := by
            simpa [evalSplitEquiv] using (Equiv.symm_apply_eq (evalSplitEquiv m a n K)).mp hq
          rw [flatMid_bell, hqe]
          dsimp only [evalMidZero, evalPackEquiv, Equiv.coe_fn_mk, K, k_maj, m, a, S, AmplifiedQuantumAdvice.copyCount]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
        · have hqe : (evalWireEquiv m a n K).symm q = .inr (.inr ((stepWorkEquiv a n K).symm wk)) := by
            rw [(Equiv.symm_apply_eq (evalSplitEquiv m a n K)).mp hq]; simp [evalSplitEquiv, Equiv.symm_apply_apply]
          rw [flatMid_hi _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (by dsimp [pwFinalW, m', m, a, K, W, T, S]; omega)))]
          dsimp only [evalMidZero, evalPackEquiv, Equiv.coe_fn_mk, K, k_maj, m, a, S,
            AmplifiedQuantumAdvice.copyCount] at hqe ⊢
          rw [Equiv.symm_apply_apply, hqe]
          rcases (stepWorkEquiv a n K).symm wk with ⟨_, _⟩ | _ | _ <;> simp [bitsEquiv]
      rw [hfe, hbp, ← mul_assoc, mul_comm (circuitMatrix (evalFwdCirc S k_maj n) zF _), mul_assoc]
    · simp only [htb, ↓reduceIte]
      exact Finset.sum_eq_zero fun k₁ _ => by by_contra hnz; exact htb (hterm_only k₁ hnz).1
  · simp only [hex, ↓reduceIte]; by_contra hnz; exact hex (flatPsi_not_hex A n p hp x hx b z hz_post hz_acc hnz)
private lemma flatMidState_bell_sum {L : Word → Bool} (A : AmplifiedQuantumAdvice L)
    (n : ℕ) (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word) (hx : x.length = n) (b : Bool) :
    let T := p.length; let W := stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)
    let Q := postTotalQubits (A.ampQubits n) W n T
    let ψ := fun z : Fin (2 ^ Q) =>
      circuitMatrix (wordPrepareGatesAux 0 (x ++ encodeAdviceSeq p) ++ adaptivePostCircuit A n T) z 0
    let postIdx := n + T * (n + 1); let accIdx := postIdx + 1; let ρT := postselectFromMaxMixed (prefixStepOp A n p) T
    (∑ z : Fin (2 ^ Q), if z.val.testBit postIdx && (z.val.testBit accIdx == b) then Complex.normSq (ψ z) else 0) =
      effectProb (if b then ampEffectAt A x hx else 1 - ampEffectAt A x hx) ρT := by
  classical intro T W Q ψ postIdx accIdx ρT; let S := A.base; let m := S.adviceQubits n; let a := S.ancillaQubits n
  let k_maj := 6 * A.repParam n; let K := A.copyCount n; let m' := m * K; let Ws := stepWorkQubits a n K
  let Qs := postTotalQubits m' Ws n T; let xFun : Fin n → Bool := fun j => x[j.val]'(hx ▸ j.isLt)
  let hadv := (advBits_props n p hp x hx).1; let eF := equivOfInj (finalFwdW m a n K T) (finalFwdW_inj m a n K T)
  let tgtLocal := evalWireEquiv m a n K (.inr (.inr (.inr (.inr 0))))
  let goodRem := flatGoodRem m a n K T (x ++ encodeAdviceSeq p) hadv b
  have hnf_post := flatFinalFwdW_ne m a n K T (pwPost m' Ws n T) (Or.inl (by dsimp [pwPost]; omega))
  have hnf_acc := flatFinalFwdW_ne m a n K T (pwAcc m' Ws n T) (Or.inl (by dsimp [pwAcc]; omega))
  have hnf_bell0 (i : Fin m') := flatFinalFwdW_ne m a n K T (pwBell m' Ws n T (i, 0)) (Or.inr (Or.inl ⟨i, rfl⟩))
  have hgood_bell0 : ∀ v (i : Fin m'), goodRem v ⟨pwBell m' Ws n T (i, 0), hnf_bell0 i⟩ =
      (bitsEquiv m').symm v i := fun v i => flatGoodRem_bell0 m a n K T _ hadv b v i (hnf_bell0 i)
  have hgood_inj : Function.Injective goodRem := fun v₁ v₂ h => (bitsEquiv m').symm.injective (funext fun i => by
    have h1 := congrFun h ⟨pwBell m' Ws n T (i, 0), hnf_bell0 i⟩; rwa [hgood_bell0, hgood_bell0] at h1)
  have hgood_pa : ∀ zF v, ((basisEquiv eF (zF, goodRem v)).val.testBit postIdx &&
      ((basisEquiv eF (zF, goodRem v)).val.testBit accIdx == b)) = true := fun zF v => by
    have hp1 : (basisEquiv eF (zF, goodRem v)).val.testBit postIdx = true := by
      change (bitsEquiv Qs).symm (basisEquiv eF (zF, goodRem v)) (eF (.inr ⟨pwPost m' Ws n T, hnf_post⟩)) = true
      rw [basisEquiv_inr]; simp [goodRem, flatGoodRem, pwPost]
    have ha1 : (basisEquiv eF (zF, goodRem v)).val.testBit accIdx = b := by
      change (bitsEquiv Qs).symm (basisEquiv eF (zF, goodRem v)) (eF (.inr ⟨pwAcc m' Ws n T, hnf_acc⟩)) = b
      rw [basisEquiv_inr]; simp [goodRem, flatGoodRem, pwAcc]
    simp [hp1, ha1]
  have hsum_split : (∑ z : Fin (2 ^ Q),
      if z.val.testBit postIdx && (z.val.testBit accIdx == b) then Complex.normSq (ψ z) else 0) =
      ∑ zF : Fin (2 ^ evalFwdQubits m a n K),
      ∑ v : Fin (2 ^ m'), Complex.normSq (ψ (basisEquiv eF (zF, goodRem v))) := by
    change (∑ z : Fin (2 ^ Qs), _) = _; rw [← Equiv.sum_comp (basisEquiv eF), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun zF _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image goodRem Finset.univ)) (fun zR _ hm => by
        by_cases hpa : ((basisEquiv eF (zF, zR)).val.testBit postIdx &&
            ((basisEquiv eF (zF, zR)).val.testBit accIdx == b)) = true
        · simp only [hpa, ↓reduceIte]; have h0 : ψ (basisEquiv eF (zF, zR)) = 0 := by
            dsimp only [ψ]; rw [flatPsi_eval A n p hp x hx b _ hpa]
            have hnex : ¬ ∃ v : Fin (2 ^ m'), ∀ r, (bitsEquiv Qs).symm (basisEquiv eF (zF, zR)) r.1 = goodRem v r :=
              fun ⟨v, hv⟩ => hm (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, funext fun r => (hv r).symm.trans
                (by rw [show r.1 = eF (.inr r) from rfl, basisEquiv_inr])⟩)
            change (if ∃ v : Fin (2 ^ m'), ∀ r,
              (bitsEquiv Qs).symm (basisEquiv eF (zF, zR)) r.1 = goodRem v r then _ else 0) = 0
            simp only [hnex, ↓reduceIte]
          rw [h0, map_zero]
        · simp [hpa]), Finset.sum_image fun _ _ _ _ h => hgood_inj h]
    exact Finset.sum_congr rfl fun v _ => by simp [hgood_pa zF v]
  rw [hsum_split]; apply Complex.ofReal_injective; rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
  let c₀ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ m'; let dInv : ℂ := ((1 / ((2 ^ m' : ℕ) : ℝ) : ℝ) : ℂ)
  let M : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ := seqRoot (prefixStepOp A n p) 1 T
  have hc₀_sq : star c₀ * c₀ = dInv := by
    dsimp [c₀, dInv]; rw [map_pow, Complex.conj_ofReal, ← mul_pow,
      show ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt zero_le_two], ← Complex.ofReal_pow]
    simp only [one_div, inv_pow]; push_cast; rfl
  let fwdM := circuitMatrix (evalFwdCirc S k_maj n)
  have hterm : ∀ zF v, ((Complex.normSq (ψ (basisEquiv eF (zF, goodRem v))) : ℝ) : ℂ) =
      if (bitsEquiv _).symm zF tgtLocal = b then ∑ u'₁ : Fin (2 ^ m'), ∑ u'₂ : Fin (2 ^ m'),
      (star (fwdM zF (evalMidZero m a n K xFun u'₁)) * fwdM zF (evalMidZero m a n K xFun u'₂)) *
      (dInv * (M u'₂ v * star (M u'₁ v))) else 0 := fun zF v => by
    have hpsi : ψ (basisEquiv eF (zF, goodRem v)) = if (bitsEquiv _).symm zF tgtLocal = b then
        c₀ * ∑ u' : Fin (2 ^ m'), fwdM zF (evalMidZero m a n K xFun u') * M u' v else 0 := by
      dsimp only [ψ]; rw [flatPsi_eval A n p hp x hx b _ (hgood_pa zF v)]
      have hex : ∃ v', ∀ r, (bitsEquiv Qs).symm (basisEquiv eF (zF, goodRem v)) r.1 =
          flatGoodRem m a n K T (x ++ encodeAdviceSeq p) hadv b v' r :=
        ⟨v, fun r => by dsimp only [goodRem]; rw [show r.1 = eF (.inr r) from rfl, basisEquiv_inr]⟩
      have hv_eq : (bitsEquiv m' fun i =>
          (bitsEquiv Qs).symm (basisEquiv eF (zF, goodRem v)) (pwBell m' Ws n T (i, 0))) = v :=
        (bitsEquiv m').symm.injective (funext fun i => by
          rw [congrFun (Equiv.symm_apply_apply (bitsEquiv m') _) i,
            show pwBell m' Ws n T (i, 0) = eF (.inr ⟨pwBell m' Ws n T (i, 0), hnf_bell0 i⟩) from rfl, basisEquiv_inr]
          exact hgood_bell0 v i)
      have hzF_eq : (bitsEquiv (evalFwdQubits m a n K) fun q =>
          (bitsEquiv Qs).symm (basisEquiv eF (zF, goodRem v)) (finalFwdW m a n K T q)) = zF :=
        (bitsEquiv _).symm.injective (funext fun q => by
          rw [congrFun (Equiv.symm_apply_apply (bitsEquiv _) _) q]; exact basisEquiv_inl eF zF (goodRem v) q)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hex), hv_eq, hzF_eq]
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, hpsi]
    by_cases htb : (bitsEquiv _).symm zF tgtLocal = b
    · simp only [htb, ↓reduceIte, ← RCLike.star_def]; rw [star_mul', show star c₀ * star (∑ u', _) * (c₀ * ∑ u', _) =
          (star c₀ * c₀) * (star (∑ u', _) * ∑ u', _) from mul_mul_mul_comm _ _ _ _,
        hc₀_sq, star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']; dsimp [M]; ac_rfl
    · simp [htb]
  simp_rw [hterm]
  let FM : Matrix (Fin (2 ^ m')) (Fin (2 ^ m')) ℂ := if b then ampEffectAt A x hx else 1 - ampEffectAt A x hx
  have hswap : (∑ zF : Fin (2 ^ evalFwdQubits m a n K), ∑ v : Fin (2 ^ m'),
      if (bitsEquiv _).symm zF tgtLocal = b then ∑ u'₁ : Fin (2 ^ m'), ∑ u'₂ : Fin (2 ^ m'),
      (star (fwdM zF (evalMidZero m a n K xFun u'₁)) * fwdM zF (evalMidZero m a n K xFun u'₂)) *
      (dInv * (M u'₂ v * star (M u'₁ v))) else 0) =
      ∑ u'₁ : Fin (2 ^ m'), ∑ u'₂ : Fin (2 ^ m'), FM u'₁ u'₂ * ρT u'₂ u'₁ := by
    let term (zF : Fin (2 ^ evalFwdQubits m a n K)) (v u'₁ u'₂ : Fin (2 ^ m')) : ℂ :=
      (if (bitsEquiv _).symm zF tgtLocal = b then
        star (fwdM zF (evalMidZero m a n K xFun u'₁)) * fwdM zF (evalMidZero m a n K xFun u'₂) else 0) *
      (dInv * (M u'₂ v * star (M u'₁ v)))
    calc _ = ∑ zF, ∑ v, ∑ u'₁, ∑ u'₂, term zF v u'₁ u'₂ :=
          Finset.sum_congr rfl fun zF _ => Finset.sum_congr rfl fun v _ => by dsimp only [term]; split_ifs <;> simp
      _ = ∑ u'₁, ∑ u'₂, ∑ zF, ∑ v, term zF v u'₁ u'₂ := by
          rw [Finset.sum_congr rfl fun zF _ =>
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)), Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun u'₁ _ => Finset.sum_congr rfl fun u'₂ _ => by
          dsimp only [term]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, evalFwd_amp_inner A n x hx b u'₁ u'₂]
          congr 1; change dInv * ∑ v : Fin (2 ^ m'), M u'₂ v * star (M u'₁ v) = ρT u'₂ u'₁
          rw [show ρT = dInv • (M * Mᴴ) from seqPostselect_maxMixed_eq (prefixStepOp A n p) T,
            Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]; rfl
  rw [hswap, show (∑ u'₁ : Fin (2 ^ m'), ∑ u'₂ : Fin (2 ^ m'), FM u'₁ u'₂ * ρT u'₂ u'₁) = (FM * ρT).trace by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun u'₁ _ => (Matrix.mul_apply (M := FM) (N := ρT) (i := u'₁) (k := u'₁)).symm]
  have hF_herm : FM.IsHermitian := by have hE := ampEffectAt_povm A x hx; cases b <;> [exact hE.2.1; exact hE.1.1]
  exact (Complex.conj_eq_iff_re.mp (show star (FM * ρT).trace = (FM * ρT).trace by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hF_herm.eq,
      (postselectFromMaxMixed_posSemidef _ _).1.eq, Matrix.trace_mul_comm])).symm
/-- Born-probability specification of `adaptivePostCircuit`: postselection equals `Re Tr(ρ̃_T)` and joint acceptance
equals `effectProb E'_x ρ̃_T`. -/
theorem adaptivePostCircuit_prob_spec {L : Word → Bool} (A : AmplifiedQuantumAdvice L)
    (n : ℕ) (p : List (Word × Bool)) (hp : ∀ xb ∈ p, xb.1.length = n) (x : Word) (hx : x.length = n) :
    let T := p.length; let W := stepWorkQubits (A.base.ancillaQubits n) n (A.copyCount n)
    let Q := postTotalQubits (A.ampQubits n) W n T
    let ψ := fun z : Fin (2 ^ Q) =>
      circuitMatrix (wordPrepareGatesAux 0 (x ++ encodeAdviceSeq p) ++ adaptivePostCircuit A n T) z 0
    let postIdx := n + T * (n + 1); let accIdx := n + T * (n + 1) + 1
    let ρT := postselectFromMaxMixed (prefixStepOp A n p) T
    (∑ z : Fin (2 ^ Q), if z.val.testBit postIdx then Complex.normSq (ψ z) else 0) = ρT.trace.re ∧
    (∑ z : Fin (2 ^ Q), if z.val.testBit postIdx && z.val.testBit accIdx then Complex.normSq (ψ z) else 0) =
      effectProb (ampEffectAt A x hx) ρT := by
  intro T W Q ψ postIdx accIdx ρT; have hprob_b := fun b => flatMidState_bell_sum A n p hp x hx b
  dsimp only at hprob_b; refine ⟨?_, ?_⟩
  · rw [show (∑ z : Fin (2 ^ Q), if z.val.testBit postIdx then Complex.normSq (ψ z) else 0) =
        (∑ z : Fin (2 ^ Q), if z.val.testBit postIdx && (z.val.testBit accIdx == false) then
          Complex.normSq (ψ z) else 0) + (∑ z : Fin (2 ^ Q), if z.val.testBit postIdx &&
          (z.val.testBit accIdx == true) then Complex.normSq (ψ z) else 0) from
        (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun z _ => by
          cases z.val.testBit postIdx <;> cases z.val.testBit accIdx <;> simp)).symm,
      hprob_b false, hprob_b true]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold effectProb; rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, sub_add_cancel]
  · have ht := hprob_b true; simp only [beq_true, ↓reduceIte] at ht; exact ht
/-- **Aaronson's Inclusion (`bqpQPoly_subset_postBQPPoly`):** `BQP/qpoly ⊆ PostBQP/poly`. -/
theorem bqpQPoly_subset_postBQPPoly {L : Word → Bool} (hL : InBQPQPoly L) : InPostBQPPoly L := by
  obtain ⟨A⟩ := bqpqpoly_weak_parallel_amplification hL; let S := A.base
  let witness : ∀ n : ℕ, { p : List (Word × Bool) // p.length < postselectionStepCeiling (A.ampQubits n) ∧
      (∀ xb ∈ p, xb.1.length = n ∧ xb.2 = L xb.1) ∧
      let ρT := postselectFromMaxMixed (prefixStepOp A n p) p.length
      0 < ρT.trace.re ∧ ∀ (x : Word) (hx : x.length = n),
        (L x = true → (2 / 3 : ℝ) * ρT.trace.re ≤ effectProb (ampEffectAt A x hx) ρT) ∧
        (L x = false → effectProb (ampEffectAt A x hx) ρT ≤ (1 / 3 : ℝ) * ρT.trace.re) } := fun n =>
    ⟨Classical.choose (adaptive_postselection_witness A n), Classical.choose_spec (adaptive_postselection_witness A n)⟩
  let advStr n := encodeAdviceSeq (witness n).1; let advLen n := (witness n).1.length * (n + 1)
  have hadv_len : ∀ n, (advStr n).length = advLen n := fun n =>
    (encodeAdviceSeq_spec n (witness n).1 fun xb h => ((witness n).2.2.1 xb h).1).1
  have hT_le : ∀ n, (witness n).1.length ≤ 5 * A.cAmp * (n + 1) ^ A.dAmp := fun n => by
    have h18_le : (18 / 4 : ℝ) ≤ 5 :=
      (div_le_iff₀ (Nat.cast_pos.mpr (by decide))).mpr (by exact_mod_cast (by decide : 18 ≤ 5 * 4))
    have hreal : ((witness n).1.length : ℝ) ≤ ((5 * A.ampQubits n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact (Nat.cast_lt.mpr (witness n).2.1).le.trans ((postselectionStepCeiling_le (A.amp_pos n)).trans
        (mul_le_mul_of_nonneg_right h18_le (Nat.cast_nonneg _)))
    exact (show (witness n).1.length ≤ 5 * A.ampQubits n by exact_mod_cast hreal).trans
      ((Nat.mul_le_mul_left 5 (A.amp_poly n)).trans_eq (mul_assoc _ _ _).symm)
  have hadv_poly : ∀ n, advLen n ≤ (5 * A.cAmp) * (n + 1) ^ (A.dAmp + 1) := fun n =>
    (Nat.mul_le_mul_right (n + 1) (hT_le n)).trans_eq (by rw [pow_succ, mul_assoc])
  let W n := stepWorkQubits (S.ancillaQubits n) n (A.copyCount n)
  let anc n := postAncQubits (A.ampQubits n) (W n) (witness n).1.length
  let cG := max (S.cGate + 1) (max A.cAmp 1); let dG := max S.dGate A.dAmp + 1
  have hcG1 : 1 ≤ cG := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1p : ∀ n, 1 ≤ (n + 1) ^ dG := fun n => Nat.one_le_pow _ _ (by omega)
  have hpow : ∀ n d, d ≤ dG → (n + 1) ^ d ≤ (n + 1) ^ dG := fun _ _ h => Nat.pow_le_pow_right (by omega) h
  have hpoly_bounds : ∀ n, anc n ≤ (2000 * cG ^ 3 + 2000) * (n + 1) ^ (3 * dG) ∧
      (adaptivePostCircuit A n (witness n).1.length).length ≤ (2000 * cG ^ 3 + 2000) * (n + 1) ^ (3 * dG) := fun n => by
    set P := (n + 1) ^ dG; set CP := cG * P; have h1 : 1 ≤ P := h1p n; have hCP1 : 1 ≤ CP := Nat.mul_pos hcG1 h1
    have hCP2 : CP ≤ CP * CP := Nat.le_mul_of_pos_right CP hCP1
    have hCP3 : CP * CP ≤ CP * CP * CP := Nat.le_mul_of_pos_right (CP * CP) hCP1
    have hP3 : 1 ≤ P * P * P := Nat.mul_pos (Nat.mul_pos h1 h1) h1
    have hn : n ≤ CP := ((Nat.le_succ n).trans (by simpa using hpow n 1 (by dsimp [dG]; omega))).trans
      (Nat.le_mul_of_pos_left _ hcG1)
    have hm : A.ampQubits n ≤ CP := (A.amp_poly n).trans (Nat.mul_le_mul
      (le_trans (le_max_left _ _) (le_max_right _ _)) (hpow n _ (by dsimp [dG]; omega)))
    have hK : A.copyCount n ≤ CP := (Nat.le_mul_of_pos_left _ (S.advice_pos n)).trans hm
    have hS_le : ∀ {x}, x ≤ S.cGate * (n + 1) ^ S.dGate → x ≤ CP := fun hx => hx.trans (Nat.mul_le_mul
      (le_trans (Nat.le_succ _) (le_max_left _ _)) (hpow n _ (by dsimp [dG]; omega)))
    have ha : S.ancillaQubits n ≤ CP := hS_le (S.ancilla_poly n)
    have hc : (S.circuit n).length ≤ CP := hS_le (S.circuit_poly n)
    have hT : (witness n).1.length ≤ 5 * CP := (hT_le n).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 5
      (le_trans (le_max_left _ _) (le_max_right _ _))) (hpow n _ (by dsimp [dG]; omega))).trans_eq (mul_assoc _ _ _))
    have hK1 : (A.copyCount n + 1) ^ 2 ≤ 3 * (CP * CP) + 1 := by
      rw [Nat.pow_two]; exact le_trans (Nat.mul_le_mul (show A.copyCount n + 1 ≤ CP + 1 by omega)
        (show A.copyCount n + 1 ≤ CP + 1 by omega)) (by rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega)
    have hWn : W n ≤ 5 * (CP * CP) + 2 := by
      have hKn2 := Nat.mul_le_mul hK (show n + S.ancillaQubits n ≤ 2 * CP by omega)
      rw [Nat.mul_left_comm] at hKn2; rw [Nat.pow_two] at hK1; dsimp only [W, stepWorkQubits, S] at hKn2 ⊢; omega
    let evL := (evalFwdCirc A.base (6 * A.repParam n) n).length
    have hst : ∀ t (ht : t ≤ (witness n).1.length), (stepsPrefix A n (witness n).1.length t ht).length ≤
        t * (2 * evL + 2) := fun t ht => by
      induction t with | zero => simp [stepsPrefix] | succ t ih =>
        have ih' := ih (by omega)
        rw [stepsPrefix, List.length_append, show (stepGadget A n (witness n).1.length ⟨t, ht⟩).length = 2 * evL + 2
          by dsimp [stepGadget, evL]; simp [liftCircuit]; omega, Nat.add_mul, one_mul]; omega
    have hcl : (adaptivePostCircuit A n (witness n).1.length).length ≤ A.ampQubits n * 2 +
        (witness n).1.length * (2 * evL + 2) + (evL + 1) + (6 * ((witness n).1.length * (W n + 1)) + 1) := by
      dsimp only [adaptivePostCircuit, finalFwdGateList]; simp only [List.length_append, List.length_singleton]
      have hbell := tensorSliceCircuit_length (equivOfInj (pwBell (A.ampQubits n) (W n) n (witness n).1.length)
        (pwBell_inj _ _ _ _)) (fun _ => bellPairGate) (B := 2) (fun _ => by simp [bellPairGate])
      have haz : (liftCircuit (azW (A.ampQubits n) (W n) n (witness n).1.length) (azW_inj _ _ _ _)
          (allZeroCircuit ((witness n).1.length * (W n + 1)))).length ≤ 6 * ((witness n).1.length * (W n + 1)) + 1 := by
        rw [liftCircuit, List.length_map]; exact (allZeroCircuit_spec_any _).2.1
      have hfin : (liftCircuit (finalFwdW (A.base.adviceQubits n) (A.base.ancillaQubits n) n (A.copyCount n)
          (witness n).1.length) (finalFwdW_inj _ _ _ _ _) (evalFwdCirc A.base (6 * A.repParam n) n)).length = evL :=
        List.length_map _
      have hstT := hst (witness n).1.length (le_refl _); dsimp only [W, S, evL] at hbell haz hfin hstT ⊢; omega
    have hEv : evL ≤ 35 * (CP * CP) + 12 := by
      have h0 := evalFwdCirc_length A.base (6 * A.repParam n) n
      change evL ≤ A.copyCount n * n + A.copyCount n * (S.circuit n).length +
        (10 * (A.copyCount n + 1) ^ 2 + (A.copyCount n + 1)) at h0
      have hKn := Nat.mul_le_mul hK hn; have hKc := Nat.mul_le_mul hK hc; omega
    have hTW : (witness n).1.length * (W n + 1) ≤ 25 * (CP * CP * CP) + 15 * CP :=
      (Nat.mul_le_mul hT (show W n + 1 ≤ 5 * (CP * CP) + 3 by omega)).trans_eq (by
        rw [Nat.mul_add, mul_assoc, mul_left_comm CP, ← mul_assoc, show 5 * 5 = 25 from rfl]; ac_rfl)
    have hTEv : (witness n).1.length * (2 * evL + 2) ≤ 350 * (CP * CP * CP) + 130 * CP :=
      (Nat.mul_le_mul hT (show 2 * evL + 2 ≤ 70 * (CP * CP) + 26 by omega)).trans_eq (by
        rw [Nat.mul_add, mul_assoc, mul_left_comm CP, ← mul_assoc, show 5 * 70 = 350 from rfl]; ac_rfl)
    have hCP13 : CP ≤ CP * CP * CP := hCP2.trans hCP3; rw [show (n + 1) ^ (3 * dG) = P * P * P by
        dsimp only [P]; rw [show 3 * dG = dG + dG + dG by omega, pow_add, pow_add],
      show (2000 * cG ^ 3 + 2000) * (P * P * P) = 2000 * (CP * CP * CP) + 2000 * (P * P * P) by
        dsimp only [CP]; rw [Nat.add_mul]; congr 1; rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]; ac_rfl]
    exact ⟨by dsimp only [anc, postAncQubits]; omega, by omega⟩
  refine ⟨⟨advLen, advStr, hadv_len, 5 * A.cAmp, A.dAmp + 1, hadv_poly, anc,
      fun n => by dsimp [anc, postAncQubits]; omega, fun n => adaptivePostCircuit A n (witness n).1.length,
      2000 * cG ^ 3 + 2000, 3 * dG, fun n => (hpoly_bounds n).1, fun n => (hpoly_bounds n).2, fun x => ?_⟩⟩
  have hspec := adaptivePostCircuit_prob_spec A x.length (witness x.length).1
    (fun xb hxb => ((witness x.length).2.2.1 xb hxb).1) x rfl
  have hw := (witness x.length).2.2.2; have h1 := le_of_eq hspec.1; have h1' := le_of_eq hspec.1.symm
  exact ⟨lt_of_lt_of_eq hw.1 hspec.1.symm, fun h => (mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg 2)
      (Nat.cast_nonneg 3))).trans (((hw.2 x rfl).1 h).trans_eq hspec.2.symm), fun h => (le_of_eq hspec.2).trans
    (((hw.2 x rfl).2 h).trans (mul_le_mul_of_nonneg_left h1' (div_nonneg zero_le_one (Nat.cast_nonneg 3))))⟩
/-! ## Section 3: Exact Characterization `PostBQP/poly = PP/poly` & `BQP/qpoly ⊆ PP/poly` -/
/-- Initial wire assignment for a `PP/poly` classical reversible verifier (`x`, `adv`, `c` coins `r`, `W` ancillas). -/
def ppInputBits (x adv : Word) (c W : ℕ) (r : Fin (2 ^ c)) : Fin (x.length + adv.length + c + W) → Bool := fun i =>
  if h1 : i.val < x.length then x[i.val]
  else if h2 : i.val < x.length + adv.length then adv[i.val - x.length]'(by omega)
  else if i.val < x.length + adv.length + c then r.val.testBit (i.val - (x.length + adv.length))
  else false
/-- `PP/poly` verifier family: classical advice `advice n` and reversible `{X, CNOT, CCX}` strict-majority circuit
`circuit n`. -/
structure PPAdviceVerifier (L : Word → Bool) where
  -- Length of classical advice at input length `n`.
  advLen : ℕ → ℕ
  -- Classical advice string at length `n`.
  advice : (n : ℕ) → Word
  -- Advice length matches `advLen n`.
  advice_len : ∀ n, (advice n).length = advLen n
  -- Polynomial coefficient for `advLen`.
  cAdv : ℕ
  -- Polynomial degree for `advLen`.
  dAdv : ℕ
  -- Polynomial advice-size bound.
  adv_poly : ∀ n, advLen n ≤ cAdv * (n + 1) ^ dAdv
  -- Number of random coin bits at input length `n`.
  coinBits : ℕ → ℕ
  -- Number of zero-initialized classical work wires at input length `n`.
  workBits : ℕ → ℕ
  -- Classical reversible gate list on `n + advLen n + coinBits n + workBits n` wires.
  circuit : (n : ℕ) → List (QuantumGate (n + advLen n + coinBits n + workBits n))
  -- Every gate in `circuit n` is classical (`X`, `CNOT`, or `CCX`).
  classical : ∀ n, ∀ g ∈ circuit n, isClassicalGate g = true
  -- Designated classical output wire.
  outWire : (n : ℕ) → Fin (n + advLen n + coinBits n + workBits n)
  -- Polynomial coefficient for `coinBits`, `workBits`, and `circuit`.
  cGate : ℕ
  -- Polynomial degree for `coinBits`, `workBits`, and `circuit`.
  dGate : ℕ
  -- Polynomial coin bound.
  coin_poly : ∀ n, coinBits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial work-wire bound.
  work_poly : ∀ n, workBits n ≤ cGate * (n + 1) ^ dGate
  -- Polynomial gate-count bound.
  circuit_poly : ∀ n, (circuit n).length ≤ cGate * (n + 1) ^ dGate
  -- Exact strict-majority decision guarantee.
  decides : ∀ x : Word,
    let n := x.length
    let cnt := (Finset.univ.filter fun r : Fin (2 ^ coinBits n) =>
      let inp : Fin (n + advLen n + coinBits n + workBits n) → Bool := fun i =>
        ppInputBits x (advice n) (coinBits n) (workBits n) r ⟨i.val, by rw [advice_len]; exact i.isLt⟩
      evalPermCircuit (circuit n) inp (outWire n) = true).card
    (L x = true → 2 ^ coinBits n < 2 * cnt) ∧ (L x = false → 2 * cnt ≤ 2 ^ coinBits n)
/-- `PP/poly`: languages decided by a polynomial-size strict-majority verifier with classical advice. -/
def InPPPoly (L : Word → Bool) : Prop := Nonempty (PPAdviceVerifier L)
/-! ### Direction 1: `PostBQP/poly ⊆ PP/poly` -/
private def postBQPTail7Core : List (QuantumGate 9) :=
  [.gateCCX 0 1 6 (by decide) (by decide), .gateCNOT 2 7 (by decide), .gateCNOT 3 7 (by decide),
   .gateCNOT 4 7 (by decide), .gateCNOT 5 7 (by decide), .gateCNOT 5 8 (by decide),
     .gateCCX 6 7 8 (by decide) (by decide)]
private lemma postBQPTail7Core_spec : (∀ g ∈ postBQPTail7Core, isClassicalGate g = true) ∧ postBQPTail7Core.length = 7 ∧
    ∀ f : Fin 9 → Bool, f 6 = false → f 7 = false → f 8 = false →
    evalPermCircuit postBQPTail7Core f 8 = if (f 0 && f 1) then (f 2 == (f 3 == f 4)) else f 5 := by
  have haux : ∀ b0 b1 b2 b3 b4 b5 : Bool, evalPermCircuit postBQPTail7Core (fun i : Fin 9 => match i with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false) 8 =
      if (b0 && b1) then (b2 == (b3 == b4)) else b5 := fun b0 b1 b2 b3 b4 b5 => by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
  refine ⟨fun g hg => by simp only [postBQPTail7Core, List.mem_cons, List.not_mem_nil, or_false] at hg
                         rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl, rfl, fun f h6 h7 h8 => ?_⟩
  rw [show f = (fun i : Fin 9 => match i with
      | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5 | _ => false) from funext fun i => by
    rcases i with ⟨k, hk⟩; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | rfl | exact h6 | exact h7 | exact h8 | omega]
  exact haux (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
private def pp1Q (B q h : ℕ) : ℕ := B + (2 * h + 1) + (3 * q + 6)
private def pp1Base (B h : ℕ) : ℕ := B + (2 * h + 1)
private def pp1St (s : Bool) (B q h : ℕ) (i : Fin q) : Fin (pp1Q B q h) :=
  ⟨pp1Base B h + (if s then q else 0) + i.val, by dsimp [pp1Q, pp1Base]; split_ifs <;> omega⟩
private abbrev pp1St1 := pp1St false
private abbrev pp1St2 := pp1St true
private def pp1Neg (s : Bool) (B q h : ℕ) : Fin (pp1Q B q h) :=
  ⟨pp1Base B h + 2 * q + (if s then 1 else 0), by dsimp [pp1Q, pp1Base]; split_ifs <;> omega⟩
private abbrev pp1Neg1 := pp1Neg false
private abbrev pp1Neg2 := pp1Neg true
private def pp1EqW (B q h : ℕ) : Fin (pp1Q B q h) := ⟨pp1Base B h + 3 * q + 2, by dsimp [pp1Q, pp1Base]; omega⟩
private def pp1OutW (B q h : ℕ) : Fin (pp1Q B q h) := ⟨pp1Base B h + 3 * q + 5, by dsimp [pp1Q, pp1Base]; omega⟩
private def pp1DW (B q h : ℕ) : Fin (pp1Q B q h) := ⟨B + 2 * h, by dsimp [pp1Q]; omega⟩
private def pp1Coin (s : Bool) (B q h : ℕ) (k : ℕ) : Fin (pp1Q B q h) :=
  if _ : k < h then ⟨B + (if s then h else 0) + k, by dsimp [pp1Q]; split_ifs <;> omega⟩ else pp1OutW B q h
private abbrev pp1Coin1 := pp1Coin false
private abbrev pp1Coin2 := pp1Coin true
private lemma pp1_compile_spec (s : Bool) {B q : ℕ} (C : List (QuantumGate q))
    (f : Fin (pp1Q B q (hadamardCount C)) → Bool) (st : Fin (2 ^ q)) (coins : List Bool)
      (hcl : coins.length = hadamardCount C)
    (hst : ∀ i : Fin q, f (pp1St s B q (hadamardCount C) i) = (bitsEquiv q).symm st i)
    (hneg : f (pp1Neg s B q (hadamardCount C)) = false)
    (hcn : ∀ k (hk : k < coins.length), f (pp1Coin s B q (hadamardCount C) (0 + k)) = coins[k]) :
    let h := hadamardCount C; let res := compileFeynmanRev C (pp1St s B q h) (pp1Neg s B q h) (pp1Coin s B q h) 0
    let f' := evalPermCircuit res.1 f; let p := evalCircuitPath C 1 st coins
    Function.Injective res.2 ∧ (∀ i, res.2 i = pp1St s B q h i ∨ ∃ k < h, res.2 i = pp1Coin s B q h (0 + k)) ∧
    (∀ w, (∀ i, w ≠ pp1St s B q h i) → w ≠ pp1Neg s B q h → (∀ k < h, w ≠ pp1Coin s B q h (0 + k)) → f' w = f w) ∧
    (∀ i : Fin q, f' (res.2 i) = (bitsEquiv q).symm p.2 i) ∧ f' (pp1Neg s B q h) = decide (p.1 = -1) := by
  let h := hadamardCount C; have hv : ∀ {a b : Fin (pp1Q B q h)}, a = b → a.val = b.val := congrArg Fin.val
  exact compileFeynmanRev_spec C (pp1St s B q h) (pp1Neg s B q h) (pp1Coin s B q h) 0 f st false coins
    (fun _ _ hij => Fin.ext (by have := hv hij; dsimp [pp1St] at this; omega))
    (fun _ hij => by have := hv hij; dsimp [pp1St, pp1Neg] at this; split_ifs at this <;> omega)
    (fun a b ha hb hij => by
      have := hv hij; dsimp [pp1Coin] at this
      simp only [Nat.zero_add, show a < h from ha, show b < h from hb, ↓reduceDIte] at this; omega)
    (fun k hk hij => by
      have := hv hij; dsimp [pp1Coin, pp1Neg, pp1Base] at this
      simp only [Nat.zero_add, show k < h from hk, ↓reduceDIte] at this; split_ifs at this <;> omega)
    (fun k hk _ hij => by
      have := hv hij; dsimp [pp1Coin, pp1St, pp1Base] at this
      simp only [Nat.zero_add, show k < h from hk, ↓reduceDIte] at this; split_ifs at this <;> omega)
    hcl hst hneg hcn
private lemma pp1_feyn_bounds {B q : ℕ} (C : List (QuantumGate q)) : let h := hadamardCount C
    let p1 := compileFeynmanRev C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
    let p2 := compileFeynmanRev C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0
    Function.Injective p1.2 ∧ Function.Injective p2.2 ∧
    (∀ i : Fin q, (B ≤ (p1.2 i).val ∧ (p1.2 i).val < B + h) ∨
      (pp1Base B h ≤ (p1.2 i).val ∧ (p1.2 i).val < pp1Base B h + q)) ∧
    (∀ i : Fin q, (B + h ≤ (p2.2 i).val ∧ (p2.2 i).val < B + 2 * h) ∨
      (pp1Base B h + q ≤ (p2.2 i).val ∧ (p2.2 i).val < pp1Base B h + 2 * q)) := by
  intro h p1 p2; have h1 := pp1_compile_spec false (B := B) C (fun _ => false) 0 (List.replicate h false) (by simp [h])
    (fun _ => by simp [bitsEquiv]) rfl (fun _ _ => by simp)
  have h2 := pp1_compile_spec true (B := B) C (fun _ => false) 0 (List.replicate h false) (by simp [h])
    (fun _ => by simp [bitsEquiv]) rfl (fun _ _ => by simp)
  refine ⟨h1.1, h2.1, fun i => ?_, fun i => ?_⟩
  · rcases h1.2.1 i with ha | ⟨k, hk, hb⟩
    · right; rw [ha]; dsimp [pp1St1, pp1St, h]; omega
    · left; rw [hb]; dsimp [pp1Coin1, pp1Coin, h] at hk ⊢; simp [hk]
  · rcases h2.2.1 i with ha | ⟨k, hk, hb⟩
    · right; rw [ha]; dsimp [pp1St2, pp1St, h]; omega
    · left; rw [hb]; dsimp [pp1Coin2, pp1Coin, h] at hk ⊢; simp only [Nat.zero_add, hk, ↓reduceDIte]; omega
private def pp1AzIdx {B q : ℕ} (C : List (QuantumGate q)) (j : Fin (q + q + 1)) : Fin (pp1Q B q (hadamardCount C)) :=
  let h := hadamardCount C
  if h1 : j.val < q then (compileFeynmanRev C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0).2 ⟨j.val, h1⟩
  else if _ : j.val < q + q then ⟨pp1Base B h + 2 * q + 2 + (j.val - q), by dsimp [pp1Q, pp1Base]; omega⟩
  else pp1EqW B q h
private lemma pp1AzIdx_inj {B q : ℕ} (C : List (QuantumGate q)) : Function.Injective (pp1AzIdx (B := B) C) := by
  have hb := pp1_feyn_bounds (B := B) C
  have hdisj : ∀ u v : Fin (q + q + 1), u.val < q → ¬ v.val < q → pp1AzIdx (B := B) C u ≠ pp1AzIdx (B := B) C v :=
    fun u v hu hv hij => by
      have hu_lt : (pp1AzIdx (B := B) C u).val < pp1Base B (hadamardCount C) + 2 * q := by
        dsimp only [pp1AzIdx]; simp only [hu, ↓reduceDIte]
        rcases hb.2.2.2 ⟨u.val, hu⟩ with h | h <;> (dsimp only [pp1Base] at *; omega)
      have hv_ge : pp1Base B (hadamardCount C) + 2 * q + 2 ≤ (pp1AzIdx (B := B) C v).val := by
        dsimp only [pp1AzIdx]; simp only [hv, ↓reduceDIte]; split_ifs <;> (dsimp only [pp1EqW, pp1Base]; omega)
      have := congrArg Fin.val hij; omega
  intro i j hij; by_cases h1 : i.val < q <;> by_cases h2 : j.val < q
  · dsimp only [pp1AzIdx] at hij; simp only [h1, h2, ↓reduceDIte] at hij
    exact Fin.ext (by have := congrArg Fin.val (hb.2.1 hij); simpa using this)
  (· exact absurd hij (hdisj i j h1 h2)); (· exact absurd hij.symm (hdisj j i h2 h1))
  · have hv := congrArg Fin.val hij; dsimp only [pp1AzIdx] at hv
    simp only [h1, h2, ↓reduceDIte] at hv; split_ifs at hv <;> (apply Fin.ext; dsimp [pp1EqW] at hv; omega)
private def pp1TailW {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q)) :
    Fin 9 → Fin (pp1Q B q (hadamardCount C)) := fun j =>
  let h := hadamardCount C; let p1 := compileFeynmanRev C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
  match j with
  | ⟨0, _⟩ => pp1EqW B q h | ⟨1, _⟩ => p1.2 ⟨B, by omega⟩ | ⟨2, _⟩ => p1.2 ⟨B + 1, by omega⟩
  | ⟨3, _⟩ => pp1Neg1 B q h | ⟨4, _⟩ => pp1Neg2 B q h | ⟨5, _⟩ => pp1DW B q h
  | ⟨6, _⟩ => ⟨pp1Base B h + 3 * q + 3, by dsimp [pp1Q, pp1Base]; omega⟩
  | ⟨7, _⟩ => ⟨pp1Base B h + 3 * q + 4, by dsimp [pp1Q, pp1Base]; omega⟩ | ⟨8, _⟩ => pp1OutW B q h
private def pp1TailSlot (B q h v : ℕ) : ℕ := if (B ≤ v ∧ v < B + h) ∨ (pp1Base B h ≤ v ∧ v < pp1Base B h + q) then 1
  else if v < pp1Base B h then 5 else if v < pp1Base B h + 3 * q then 3 + (v - (pp1Base B h + 2 * q))
  else match v - (pp1Base B h + 3 * q + 2) with | 0 => 0 | 1 => 6 | 2 => 7 | _ => 8
private lemma pp1TailSlot_eq {B q h v : ℕ} (h1 : ¬ ((B ≤ v ∧ v < B + h) ∨ (pp1Base B h ≤ v ∧ v < pp1Base B h + q)))
    (k : ℕ) (hk : (v < pp1Base B h ∧ k = 5) ∨
      (pp1Base B h + 2 * q ≤ v ∧ v < pp1Base B h + 3 * q ∧ k = 3 + (v - (pp1Base B h + 2 * q))) ∨
      (pp1Base B h + 3 * q ≤ v ∧ k = match v - (pp1Base B h + 3 * q + 2) with | 0 => 0 | 1 => 6 | 2 => 7 | _ => 8)) :
    pp1TailSlot B q h v = k := by
  dsimp only [pp1TailSlot]; simp only [h1, ↓reduceIte]; rcases hk with ⟨h2, rfl⟩ | ⟨_, h3, rfl⟩ | ⟨h3, rfl⟩
  (· simp only [h2, ↓reduceIte]); (· simp only [show ¬ v < pp1Base B h by omega, h3, ↓reduceIte])
  · simp only [show ¬ v < pp1Base B h by omega, show ¬ v < pp1Base B h + 3 * q by omega, ↓reduceIte]
private lemma pp1TailW_inj {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q)) : Function.Injective
    (pp1TailW hB C) := by
  have hb := pp1_feyn_bounds (B := B) C; intro i j hij
  have h12 : pp1TailW hB C 1 ≠ pp1TailW hB C 2 := hb.1.ne (Fin.ext_iff.not.mpr (by dsimp; omega))
  have hb1 := hb.2.2.1 ⟨B, by omega⟩; have hb2 := hb.2.2.1 ⟨B + 1, by omega⟩; let h := hadamardCount C
  have hnot_p1 : ∀ v, (v = B + 2 * h ∨ pp1Base B h + 2 * q ≤ v) →
      ¬ ((B ≤ v ∧ v < B + h) ∨ (pp1Base B h ≤ v ∧ v < pp1Base B h + q)) := fun v hv => by dsimp [pp1Base] at *; omega
  have hslot : ∀ k : Fin 9, pp1TailSlot B q h (pp1TailW hB C k).val = if k = 2 then 1 else k.val := fun k => by
    have hne2 : ∀ {j : Fin 9} (v : ℕ), j ≠ 2 → (pp1TailW hB C j).val = v → (v = B + 2 * h ∨ pp1Base B h + 2 * q ≤ v) →
        ((v < pp1Base B h ∧ j.val = 5) ∨
         (pp1Base B h + 2 * q ≤ v ∧ v < pp1Base B h + 3 * q ∧ j.val = 3 + (v - (pp1Base B h + 2 * q))) ∨
         (pp1Base B h + 3 * q ≤ v ∧
           j.val = match v - (pp1Base B h + 3 * q + 2) with | 0 => 0 | 1 => 6 | 2 => 7 | _ => 8)) →
        pp1TailSlot B q h (pp1TailW hB C j).val = if j = 2 then 1 else j.val := fun v hj hv hdis hk => by
      rw [ite_eq_right_iff.mpr (fun h => absurd h hj), hv]; exact pp1TailSlot_eq (hnot_p1 _ hdis) _ hk
    have hhi : ∀ {j : Fin 9} (d : ℕ), j ≠ 2 → (pp1TailW hB C j).val = pp1Base B h + 3 * q + 2 + d →
        (match d with | 0 => 0 | 1 => 6 | 2 => 7 | _ => 8) = j.val →
        pp1TailSlot B q h (pp1TailW hB C j).val = if j = 2 then 1 else j.val := fun d hj hv hm =>
      hne2 _ hj hv (Or.inr (by omega)) (Or.inr (Or.inr ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hm.symm⟩))
    rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 9) = 0 from rfl]; exact hhi 0 (by decide) rfl rfl
    · rw [show (⟨0 + 1, hk⟩ : Fin 9) = 1 from rfl]; simp only [show (1 : Fin 9) ≠ 2 by decide, ↓reduceIte]
      have hp1 : (B ≤ (pp1TailW hB C 1).val ∧ (pp1TailW hB C 1).val < B + h) ∨
        (pp1Base B h ≤ (pp1TailW hB C 1).val ∧ (pp1TailW hB C 1).val < pp1Base B h + q) := hb1
      dsimp only [pp1TailSlot]; simp only [hp1, ↓reduceIte]; rfl
    · rw [show (⟨0 + 1 + 1, hk⟩ : Fin 9) = 2 from rfl]; simp only [↓reduceIte]
      have hp2 : (B ≤ (pp1TailW hB C 2).val ∧ (pp1TailW hB C 2).val < B + h) ∨
        (pp1Base B h ≤ (pp1TailW hB C 2).val ∧ (pp1TailW hB C 2).val < pp1Base B h + q) := hb2
      dsimp only [pp1TailSlot]; simp only [hp2, ↓reduceIte]
    · rw [show (⟨0 + 1 + 1 + 1, hk⟩ : Fin 9) = 3 from rfl]
      exact hne2 (pp1Neg1 B q h).val (by decide) rfl (Or.inr (by dsimp [pp1Neg1, pp1Neg, pp1Base]; omega))
        (Or.inr (Or.inl ⟨le_refl _, by dsimp [pp1Neg1, pp1Neg, pp1Base]; omega,
          by dsimp [pp1Neg1, pp1Neg, pp1Base]; omega⟩))
    · rw [show (⟨0 + 1 + 1 + 1 + 1, hk⟩ : Fin 9) = 4 from rfl]
      exact hne2 (pp1Neg2 B q h).val (by decide) rfl (Or.inr (by dsimp [pp1Neg2, pp1Neg, pp1Base]; omega))
        (Or.inr (Or.inl ⟨by dsimp [pp1Neg2, pp1Neg, pp1Base]; omega,
          by dsimp [pp1Neg2, pp1Neg, pp1Base]; omega, by dsimp [pp1Neg2, pp1Neg, pp1Base]; omega⟩))
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 9) = 5 from rfl]
      exact hne2 (pp1DW B q h).val (by decide) rfl (Or.inl rfl) (Or.inl ⟨by dsimp [pp1DW, pp1Base]; omega, rfl⟩)
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 9) = 6 from rfl]; exact hhi 1 (by decide) rfl rfl
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 9) = 7 from rfl]; exact hhi 2 (by decide) rfl rfl
    · rw [show (⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1, hk⟩ : Fin 9) = 8 from rfl]; exact hhi 3 (by decide) rfl rfl
    · omega
  have hs := congrArg (fun w : Fin _ => pp1TailSlot B q h w.val) hij; rw [hslot i, hslot j] at hs
  by_cases hi : i = 2 <;> by_cases hj : j = 2; · rw [hi, hj]
  · simp only [hi, hj, ↓reduceIte] at hs; have hj1 : j = 1 := Fin.ext hs.symm
    rw [hi, hj1] at hij; exact absurd hij.symm h12
  · simp only [hi, hj, ↓reduceIte] at hs; have hi1 : i = 1 := Fin.ext hs; rw [hi1, hj] at hij; exact absurd hij h12
  · simp only [hi, hj, ↓reduceIte] at hs; exact Fin.ext hs
private lemma pp1_disj_s (s : Bool) {B q : ℕ} (hB : B + 2 ≤ q) (h : ℕ) (i j : Fin B) :
    (⟨i.val, by dsimp [pp1Q]; omega⟩ : Fin (pp1Q B q h)) ≠ pp1St s B q h ⟨j.val, by omega⟩ := fun hij => by
  have := congrArg Fin.val hij; dsimp [pp1St, pp1Base] at this; split_ifs at this <;> omega
private lemma pp1_st_inj (s : Bool) {B q : ℕ} (hB : B + 2 ≤ q) (h : ℕ) :
    Function.Injective (fun j : Fin B => pp1St s B q h ⟨j.val, by omega⟩) := fun _ _ hij =>
  Fin.ext (by have := congrArg Fin.val hij; dsimp [pp1St] at this; omega)
private lemma pp1_disj_x {B q : ℕ} (C : List (QuantumGate q)) : ∀ i j : Fin q,
    (compileFeynmanRev C (pp1St1 B q (hadamardCount C)) (pp1Neg1 B q (hadamardCount C))
      (pp1Coin1 B q (hadamardCount C)) 0).2 i ≠ (compileFeynmanRev C (pp1St2 B q (hadamardCount C))
      (pp1Neg2 B q (hadamardCount C)) (pp1Coin2 B q (hadamardCount C)) 0).2 j := fun i j heq => by
  have := congrArg Fin.val heq; have hb := pp1_feyn_bounds (B := B) C
  rcases hb.2.2.1 i with h1 | h1 <;> rcases hb.2.2.2 j with h2 | h2 <;> (dsimp only [pp1Base] at *; omega)
private def pp1Circ {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q)) :
    List (QuantumGate (pp1Q B q (hadamardCount C))) :=
  let h := hadamardCount C; let p1 := compileFeynmanRev C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
  let p2 := compileFeynmanRev C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0
  cnotCopy (fun j : Fin B => ⟨j.val, by dsimp [pp1Q]; omega⟩) (fun j => pp1St1 B q h ⟨j.val, by omega⟩)
    (pp1_disj_s false hB h) ++ cnotCopy (fun j : Fin B => ⟨j.val, by dsimp [pp1Q]; omega⟩)
    (fun j => pp1St2 B q h ⟨j.val, by omega⟩) (pp1_disj_s true hB h) ++ p1.1 ++ p2.1 ++
  cnotCopy p1.2 p2.2 (pp1_disj_x C) ++ liftCircuit (pp1AzIdx C) (pp1AzIdx_inj C) (allZeroCircuit q) ++
  liftCircuit (pp1TailW hB C) (pp1TailW_inj hB C) postBQPTail7Core
private lemma pp1Circ_classical_len {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q)) :
    (∀ g ∈ pp1Circ hB C, isClassicalGate g = true) ∧ (pp1Circ hB C).length ≤ 2 * B + 2 * C.length + 7 * q + 8 := by
  let h := hadamardCount C; have hb := pp1_feyn_bounds (B := B) C
  have h1 := compileFeynmanRev_classical_len C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
  have h2 := compileFeynmanRev_classical_len C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0
  have hc1 := cnotCopy_spec (fun j : Fin B => (⟨j.val, by dsimp [pp1Q]; omega⟩ : Fin (pp1Q B q h)))
    (fun j => pp1St1 B q h ⟨j.val, by omega⟩) (pp1_disj_s false hB h) (pp1_st_inj false hB h)
  have hc2 := cnotCopy_spec (fun j : Fin B => (⟨j.val, by dsimp [pp1Q]; omega⟩ : Fin (pp1Q B q h)))
    (fun j => pp1St2 B q h ⟨j.val, by omega⟩) (pp1_disj_s true hB h) (pp1_st_inj true hB h)
  have hcx := cnotCopy_spec _ _ (pp1_disj_x (B := B) C) hb.2.1
  have haz := evalPermCircuit_liftCircuit (pp1AzIdx (B := B) C) (pp1AzIdx_inj C) _ (allZeroCircuit_spec_any q).1
  have htl := evalPermCircuit_liftCircuit (pp1TailW hB C) (pp1TailW_inj hB C) _ postBQPTail7Core_spec.1
  refine ⟨fun g hg => ?_, ?_⟩
  · simp only [pp1Circ, List.mem_append] at hg; rcases hg with ((((((hg | hg) | hg) | hg) | hg) | hg) | hg) <;>
      first | exact hc1.1 g hg | exact hc2.1 g hg | exact h1.1 g hg | exact h2.1 g hg |
            exact hcx.1 g hg | exact haz.1 g hg | exact htl.1 g hg
  · simp only [pp1Circ, List.length_append, cnotCopy, List.length_map, List.length_finRange, liftCircuit,
    postBQPTail7Core_spec.2.1]; have := (allZeroCircuit_spec_any q).2.1; dsimp [h] at h1 h2; omega
private def pp1BoolFin2 : Bool ≃ Fin (2 ^ 1) :=
  ⟨fun b => if b then 1 else 0, fun z => z.val.testBit 0, fun b => by cases b <;> rfl,
    fun z => by rcases z with ⟨_ | _ | k, hk⟩; simp; simp; omega⟩
private def pp1SplitHi (hn : ℕ) : Fin (2 ^ hn) × Bool ≃ Fin (2 ^ (1 + hn)) :=
  (Equiv.prodComm _ _).trans ((pp1BoolFin2.prodCongr (Equiv.refl _)).trans (finPowAddEquiv 1 hn))
private def pp1SplitCoins (hn : ℕ) : Fin (2 ^ hn) × Fin (2 ^ hn) × Bool ≃ Fin (2 ^ (2 * hn + 1)) :=
  (((Equiv.refl _).prodCongr (pp1SplitHi hn)).trans ((Equiv.prodComm _ _).trans (finPowAddEquiv (1 + hn) hn))).trans
    (Fin.castOrderIso (congrArg (2 ^ ·) (by omega))).toEquiv
private lemma pp1SplitCoins_testBit (hn : ℕ) (r₁ r₂ : Fin (2 ^ hn)) (d : Bool) :
    (∀ k < hn, (pp1SplitCoins hn (r₁, r₂, d)).val.testBit k = r₁.val.testBit k) ∧
    (∀ k < hn, (pp1SplitCoins hn (r₁, r₂, d)).val.testBit (hn + k) = r₂.val.testBit k) ∧
    (pp1SplitCoins hn (r₁, r₂, d)).val.testBit (2 * hn) = d := by
  have hsc : (pp1SplitCoins hn (r₁, r₂, d)).val = (finPowAddEquiv (1 + hn) hn (pp1SplitHi hn (r₂, d), r₁)).val := rfl
  refine ⟨fun k hk => by rw [hsc, finPowAddEquiv_testBit]; simp [hk], fun k hk => ?_, ?_⟩
  · rw [hsc, finPowAddEquiv_testBit]; simp only [show ¬ hn + k < hn by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    dsimp only [pp1SplitHi, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
    rw [finPowAddEquiv_testBit]; simp [hk]
  · rw [hsc, finPowAddEquiv_testBit]; simp [show ¬ 2 * hn < hn by omega, show 2 * hn - hn = hn by omega]
    dsimp only [pp1SplitHi, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
    rw [finPowAddEquiv_testBit]; simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self]; cases d <;> simp [pp1BoolFin2]
private def pp1_f3_fn {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q))
    (inp : Fin (pp1Q B q (hadamardCount C)) → Bool) : Fin (pp1Q B q (hadamardCount C)) → Bool :=
  let h := hadamardCount C; let p1 := compileFeynmanRev C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
  let p2 := compileFeynmanRev C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0
  let f01 := evalPermCircuit (cnotCopy (fun j : Fin B => ⟨j.val, by dsimp [pp1Q]; omega⟩)
    (fun j => pp1St1 B q h ⟨j.val, by omega⟩) (pp1_disj_s false hB h)) inp
  let f1 := evalPermCircuit (cnotCopy (fun j : Fin B => ⟨j.val, by dsimp [pp1Q]; omega⟩)
    (fun j => pp1St2 B q h ⟨j.val, by omega⟩) (pp1_disj_s true hB h)) f01
  evalPermCircuit p2.1 (evalPermCircuit p1.1 f1)
private lemma pp1_f3_spec {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q)) (st₀ : Fin (2 ^ q))
    (inp : Fin (pp1Q B q (hadamardCount C)) → Bool) (r₁ r₂ : Fin (2 ^ hadamardCount C)) (d : Bool)
    (hst₀_hi : ∀ i : Fin q, ¬ i.val < B → (bitsEquiv q).symm st₀ i = false)
    (hinp_zero : ∀ w : Fin (pp1Q B q (hadamardCount C)), pp1Base B (hadamardCount C) ≤ w.val → inp w = false)
    (hinp_st₀ : ∀ j : Fin B, inp ⟨j.val, by dsimp [pp1Q]; omega⟩ = (bitsEquiv q).symm st₀ ⟨j.val, by omega⟩)
    (hr1 : ∀ k (hk : k < hadamardCount C), inp (pp1Coin1 B q (hadamardCount C) k) =
      (bitsOfFin (hadamardCount C) r₁)[k]'(by simp [bitsOfFin, hk]))
    (hr2 : ∀ k (hk : k < hadamardCount C), inp (pp1Coin2 B q (hadamardCount C) k) =
      (bitsOfFin (hadamardCount C) r₂)[k]'(by simp [bitsOfFin, hk]))
    (hd_bit : inp (pp1DW B q (hadamardCount C)) = d) :
    let h := hadamardCount C; let B0 := pp1Base B h; let f3 := pp1_f3_fn hB C inp
    let pathOf (s : Fin (2 ^ h)) : ℤ × Fin (2 ^ q) := evalCircuitPath C 1 st₀ (bitsOfFin h s)
    let p1 := compileFeynmanRev C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
    let p2 := compileFeynmanRev C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0
    (∀ i : Fin q, f3 (p1.2 i) = (bitsEquiv q).symm (pathOf r₁).2 i) ∧
    (∀ i : Fin q, f3 (p2.2 i) = (bitsEquiv q).symm (pathOf r₂).2 i) ∧
    f3 (pp1Neg1 B q h) = decide ((pathOf r₁).1 = -1) ∧ f3 (pp1Neg2 B q h) = decide ((pathOf r₂).1 = -1) ∧
    f3 (pp1DW B q h) = d ∧ (∀ w : Fin (pp1Q B q h), B0 + 2 * q + 2 ≤ w.val → f3 w = false) := by
  intro h B0 f3 pathOf p1 p2; have hfb := pp1_feyn_bounds (B := B) C
  have hne : ∀ {u v : Fin (pp1Q B q h)}, u.val ≠ v.val → u ≠ v := fun h1 h2 => h1 (congrArg Fin.val h2)
  let f01 := evalPermCircuit (cnotCopy (fun j : Fin B => ⟨j.val, by dsimp [pp1Q]; omega⟩)
    (fun j => pp1St1 B q h ⟨j.val, by omega⟩) (pp1_disj_s false hB h)) inp
  let f1 := evalPermCircuit (cnotCopy (fun j : Fin B => ⟨j.val, by dsimp [pp1Q]; omega⟩)
    (fun j => pp1St2 B q h ⟨j.val, by omega⟩) (pp1_disj_s true hB h)) f01
  have hc1 := (cnotCopy_spec (fun j : Fin B => (⟨j.val, by dsimp [pp1Q]; omega⟩ : Fin (pp1Q B q h)))
    (fun j => pp1St1 B q h ⟨j.val, by omega⟩) (pp1_disj_s false hB h) (pp1_st_inj false hB h)).2.2 inp
  have hc2 := (cnotCopy_spec (fun j : Fin B => (⟨j.val, by dsimp [pp1Q]; omega⟩ : Fin (pp1Q B q h)))
    (fun j => pp1St2 B q h ⟨j.val, by omega⟩) (pp1_disj_s true hB h) (pp1_st_inj true hB h)).2.2 f01
  have hf1_st1 : ∀ i : Fin q, f1 (pp1St1 B q h i) = (bitsEquiv q).symm st₀ i := fun i => by
    dsimp only [f1]; rw [hc2.2 _ (fun _ => hne (by dsimp [pp1St1, pp1St2, pp1St]; omega))]; dsimp only [f01]
    by_cases hi : i.val < B
    · rw [show pp1St1 B q h i = pp1St1 B q h ⟨(⟨i.val, hi⟩ : Fin B).val, by omega⟩ from rfl, hc1.1 ⟨i.val, hi⟩,
        hinp_zero _ (by dsimp [pp1St1, pp1St, B0, h]; omega), Bool.false_xor, hinp_st₀ ⟨i.val, hi⟩]
    · rw [hc1.2 _ (fun _ => hne (by dsimp [pp1St1, pp1St]; omega)),
        hinp_zero _ (by dsimp [pp1St1, pp1St, B0, h]; omega), hst₀_hi i hi]
  have hf1_st2 : ∀ i : Fin q, f1 (pp1St2 B q h i) = (bitsEquiv q).symm st₀ i := fun i => by
    dsimp only [f1]; by_cases hi : i.val < B
    · rw [show pp1St2 B q h i = pp1St2 B q h ⟨(⟨i.val, hi⟩ : Fin B).val, by omega⟩ from rfl, hc2.1 ⟨i.val, hi⟩]
      dsimp only [f01]; rw [hc1.2 _ (fun _ => hne (by dsimp [pp1St1, pp1St2, pp1St]; omega)),
        hc1.2 _ (fun _ => hne (by dsimp [pp1St1, pp1St, pp1Base]; omega)),
        hinp_zero _ (by dsimp [pp1St2, pp1St, B0, h]; omega), Bool.false_xor, hinp_st₀ ⟨i.val, hi⟩]
    · rw [hc2.2 _ (fun _ => hne (by dsimp [pp1St2, pp1St]; omega))]; dsimp only [f01]
      rw [hc1.2 _ (fun _ => hne (by dsimp [pp1St1, pp1St2, pp1St]; omega)),
        hinp_zero _ (by dsimp [pp1St2, pp1St, B0, h]; omega), hst₀_hi i hi]
  have hf1_pres : ∀ w : Fin (pp1Q B q h), (w.val < B0 ∨ B0 + 2 * q ≤ w.val) → f1 w = inp w := fun w _ => by
    dsimp only [f1]; rw [hc2.2 w (fun _ => hne (by dsimp [pp1St2, pp1St, B0]; omega))]; dsimp only [f01]
    rw [hc1.2 w (fun _ => hne (by dsimp [pp1St1, pp1St, B0]; omega))]
  let f2 := evalPermCircuit p1.1 f1
  have hp1_s := pp1_compile_spec false (B := B) C f1 st₀ (bitsOfFin h r₁) (by simp [bitsOfFin, h]) hf1_st1
    (by rw [hf1_pres _ (Or.inr (by dsimp [pp1Neg1, pp1Neg, B0, pp1Base]; omega)),
      hinp_zero _ (by dsimp [pp1Neg1, pp1Neg, B0, pp1Base]; omega)])
    (fun k hk => by
      have hkc : k < hadamardCount C := by simpa [bitsOfFin] using hk
      rw [Nat.zero_add, hf1_pres _ (Or.inl (by dsimp [pp1Coin1, pp1Coin, B0, pp1Base] at hkc ⊢; simp [hkc]; omega))]
      exact hr1 k hkc)
  have hf2_un : ∀ w : Fin (pp1Q B q h),
      (w.val < B ∨ (B + h ≤ w.val ∧ w.val < B0) ∨ (B0 + q ≤ w.val ∧ w.val ≠ B0 + 2 * q)) → f2 w = f1 w := fun w hw =>
    hp1_s.2.2.1 w (fun _ => hne (by dsimp [pp1St1, pp1St, B0, pp1Base] at hw ⊢; omega))
      (hne (by dsimp [pp1Neg1, pp1Neg, B0, pp1Base] at hw ⊢; omega))
      (fun k hk => hne (by
        have hkc : k < hadamardCount C := by simpa [bitsOfFin] using hk
        dsimp [pp1Coin1, pp1Coin, B0, pp1Base] at hw ⊢; simp only [Nat.zero_add, hkc, ↓reduceDIte]; omega))
  have hp2_s := pp1_compile_spec true (B := B) C f2 st₀ (bitsOfFin h r₂) (by simp [bitsOfFin, h])
    (fun i => (hf2_un _ (Or.inr (Or.inr ⟨by dsimp [pp1St2, pp1St, B0, pp1Base]; omega,
      by dsimp [pp1St2, pp1St, B0, pp1Base]; omega⟩))).trans (hf1_st2 i))
    (by rw [hf2_un _ (Or.inr (Or.inr ⟨by dsimp [pp1Neg2, pp1Neg, B0, pp1Base]; omega,
        by dsimp [pp1Neg2, pp1Neg, B0, pp1Base]; omega⟩)),
      hf1_pres _ (Or.inr (by dsimp [pp1Neg2, pp1Neg, B0, pp1Base]; omega)),
      hinp_zero _ (by dsimp [pp1Neg2, pp1Neg, B0, pp1Base]; omega)])
    (fun k hk => by
      have hkc : k < hadamardCount C := by simpa [bitsOfFin] using hk
      rw [Nat.zero_add, hf2_un _ (Or.inr (Or.inl ⟨by dsimp [pp1Coin2, pp1Coin, B0, pp1Base] at hkc ⊢; simp [hkc]; omega,
          by dsimp [pp1Coin2, pp1Coin, B0, pp1Base] at hkc ⊢; simp [hkc]; omega⟩)),
        hf1_pres _ (Or.inl (by dsimp [pp1Coin2, pp1Coin, B0, pp1Base] at hkc ⊢; simp [hkc]; omega))]; exact hr2 k hkc)
  have hf3_un : ∀ w : Fin (pp1Q B q h), (w.val < B + h ∨ w.val = B + 2 * h ∨
      (B0 ≤ w.val ∧ w.val < B0 + q) ∨ w.val = B0 + 2 * q ∨ B0 + 2 * q + 2 ≤ w.val) → f3 w = f2 w := fun w hw =>
    hp2_s.2.2.1 w (fun _ => hne (by dsimp [pp1St2, pp1St, B0, pp1Base] at hw ⊢; omega))
      (hne (by dsimp [pp1Neg2, pp1Neg, B0, pp1Base] at hw ⊢; omega))
      (fun k hk => hne (by
        have hkc : k < hadamardCount C := by simpa [bitsOfFin] using hk
        dsimp [pp1Coin2, pp1Coin, B0, pp1Base] at hw ⊢; simp only [Nat.zero_add, hkc, ↓reduceDIte]; omega))
  refine ⟨fun i => ?_, fun i => hp2_s.2.2.2.1 i,
    (hf3_un _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hp1_s.2.2.2.2, hp2_s.2.2.2.2, ?_, fun w hw => ?_⟩
  · exact (hf3_un _ ((hfb.2.2.1 i).elim (fun ha => Or.inl (by dsimp only [p1, h] at *; omega))
      (Or.inr ∘ Or.inr ∘ Or.inl))).trans (hp1_s.2.2.2.1 i)
  · rw [hf3_un _ (Or.inr (Or.inl rfl)),
      hf2_un _ (Or.inr (Or.inl ⟨by dsimp [pp1DW]; omega, by dsimp [pp1DW, B0, pp1Base]; omega⟩)),
      hf1_pres _ (Or.inl (by dsimp [pp1DW, B0, pp1Base]; omega)), hd_bit]
  · rw [hf3_un w (Or.inr (Or.inr (Or.inr (Or.inr hw)))), hf2_un w (Or.inr (Or.inr ⟨by omega, by omega⟩)),
      hf1_pres w (Or.inr (by omega)), hinp_zero w (by dsimp [B0, h] at hw ⊢; omega)]
private lemma pp1_hout_eval {B q : ℕ} (hB : B + 2 ≤ q) (C : List (QuantumGate q)) (st₀ : Fin (2 ^ q)) (x adv : Word)
    (hx : x.length + adv.length = B) (hst₀_lo : ∀ j : Fin B, (bitsEquiv q).symm st₀ ⟨j.val, by omega⟩ =
      if h1 : j.val < x.length then x[j.val] else adv[j.val - x.length]'(by omega))
    (hst₀_hi : ∀ i : Fin q, ¬ i.val < B → (bitsEquiv q).symm st₀ i = false)
    (r₁ r₂ : Fin (2 ^ hadamardCount C)) (d : Bool) :
    let h := hadamardCount C; let r := pp1SplitCoins h (r₁, r₂, d)
    let inp : Fin (pp1Q B q h) → Bool := fun i =>
      ppInputBits x adv (2 * h + 1) (3 * q + 6) r ⟨i.val, by dsimp [pp1Q]; omega⟩
    let pathOf (s : Fin (2 ^ h)) : ℤ × Fin (2 ^ q) := evalCircuitPath C 1 st₀ (bitsOfFin h s)
    evalPermCircuit (pp1Circ hB C) inp (pp1OutW B q h) =
      if (pathOf r₁).2 = (pathOf r₂).2 ∧ (pathOf r₁).2.val.testBit B = true then
      ((pathOf r₁).2.val.testBit (B + 1) == (decide ((pathOf r₁).1 = -1) == decide ((pathOf r₂).1 = -1))) else d := by
  intro h r inp pathOf; let B0 := pp1Base B h; have hfb := pp1_feyn_bounds (B := B) C
  let p1 := compileFeynmanRev C (pp1St1 B q h) (pp1Neg1 B q h) (pp1Coin1 B q h) 0
  let p2 := compileFeynmanRev C (pp1St2 B q h) (pp1Neg2 B q h) (pp1Coin2 B q h) 0
  let f3 := pp1_f3_fn hB C inp; have hbits := pp1SplitCoins_testBit h r₁ r₂ d
  have hinp_coin : ∀ k (hk : k < 2 * h + 1), inp ⟨B + k, by dsimp [pp1Q]; omega⟩ = r.val.testBit k := fun k hk => by
    dsimp only [inp, ppInputBits]
    simp only [show ¬ (B + k < x.length) by omega, show ¬ (B + k < x.length + adv.length) by omega,
      show B + k < x.length + adv.length + (2 * h + 1) by omega, ↓reduceDIte, ↓reduceIte,
      show B + k - (x.length + adv.length) = k by omega]
  have hf3_s := pp1_f3_spec hB C st₀ inp r₁ r₂ d hst₀_hi (fun w hw => by
      dsimp only [inp, ppInputBits]; dsimp [pp1Base] at hw
      simp [show ¬ w.val < x.length by omega, show ¬ w.val < x.length + adv.length by omega,
        show ¬ w.val < x.length + adv.length + (2 * h + 1) by omega])
    (fun j => by rw [hst₀_lo]; dsimp only [inp, ppInputBits]; split_ifs <;> first | rfl | omega)
    (fun k hk => by simp only [pp1Coin1, pp1Coin, hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      hinp_coin k (by omega), bitsOfFin, List.getElem_ofFn, r, hbits.1 k hk])
    (fun k hk => by
      rw [show pp1Coin2 B q h k = ⟨B + (h + k), by dsimp [pp1Q, h]; omega⟩ by
        simp only [pp1Coin2, pp1Coin, show k < h from hk, ↓reduceDIte, ↓reduceIte]; exact Fin.ext (by dsimp; omega),
        hinp_coin (h + k) (by omega), hbits.2.1 k hk]; simp [bitsOfFin])
    (by rw [show pp1DW B q h = ⟨B + 2 * h, by dsimp [pp1Q]; omega⟩ from rfl, hinp_coin (2 * h) (by omega), hbits.2.2])
  let f4 := evalPermCircuit (cnotCopy p1.2 p2.2 (pp1_disj_x C)) f3
  have hcx := (cnotCopy_spec p1.2 p2.2 (pp1_disj_x C) hfb.2.1).2.2 f3
  let f5 := evalPermCircuit (liftCircuit (pp1AzIdx (B := B) C) (pp1AzIdx_inj C) (allZeroCircuit q)) f4
  have haz := evalPermCircuit_liftCircuit (pp1AzIdx (B := B) C) (pp1AzIdx_inj C) _ (allZeroCircuit_spec_any q).1
  have haz_l := haz.2 f4; have hnp2 : ∀ w : Fin (pp1Q B q h),
      (w.val < B + h ∨ w.val = B + 2 * h ∨ (B0 ≤ w.val ∧ w.val < B0 + q) ∨ B0 + 2 * q ≤ w.val) →
      ∀ i : Fin q, w ≠ p2.2 i := fun w _ i heq => by
    have hv := congrArg Fin.val heq; rcases hfb.2.2.2 i with hb | hb <;> (dsimp only [B0, pp1Base, p2, h] at *; omega)
  have hnaz : ∀ w : Fin (pp1Q B q h), (∀ i : Fin q, w ≠ p2.2 i) →
      (w.val < B0 + 2 * q + 2 ∨ B0 + 3 * q + 3 ≤ w.val) → ∀ j : Fin (q + q + 1), w ≠ pp1AzIdx C j :=
    fun w hw1 hw2 j heq => by
      dsimp only [pp1AzIdx, B0, pp1Base, h] at heq hw2 ⊢; split_ifs at heq with h1 h2; · exact hw1 ⟨j.val, h1⟩ heq
      · have hv := congrArg Fin.val heq; have hj := j.isLt; dsimp only [pp1Base, h] at hv; omega
      · have hv := congrArg Fin.val heq; dsimp only [pp1EqW, pp1Base, h] at hv; omega
  have hf4_hi : ∀ w : Fin (pp1Q B q h), B0 + 2 * q + 2 ≤ w.val → f4 w = false := fun w hw => by
    dsimp only [f4]; rw [hcx.2 w (hnp2 w (Or.inr (Or.inr (Or.inr (by omega)))))]; exact hf3_s.2.2.2.2.2 w hw
  have hf5_eq : f5 (pp1EqW B q h) = decide ((pathOf r₁).2 = (pathOf r₂).2) := by
    have heq_idx : pp1AzIdx (B := B) C ⟨q + q, by omega⟩ = pp1EqW B q h := by
      apply Fin.ext; dsimp [pp1AzIdx, pp1EqW, h]; split_ifs <;> first | omega | rfl
    dsimp only [f5]; rw [← heq_idx, haz_l.1 ⟨q + q, by omega⟩]
    have hs := (allZeroCircuit_spec_any q).2.2 (fun j => f4 (pp1AzIdx C j)) (fun j hj => by
      have hv : pp1AzIdx (B := B) C ⟨q + j, by omega⟩ =
          ⟨B0 + 2 * q + 2 + j, by dsimp [pp1Q, B0, pp1Base, h]; omega⟩ := by
        apply Fin.ext; dsimp [pp1AzIdx, B0, h]; split_ifs <;> (dsimp [pp1Base]; omega)
      rw [hv]; exact hf4_hi _ (by dsimp; omega))
    rw [hs.2.2, heq_idx, hf4_hi _ (by dsimp [pp1EqW, B0]; omega), Bool.false_xor]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; have hf4_p2 : ∀ i : Fin q,
        f4 (p2.2 i) = ((bitsEquiv q).symm (pathOf r₂).2 i ^^ (bitsEquiv q).symm (pathOf r₁).2 i) := fun i => by
      dsimp only [f4]; rw [hcx.1 i]; exact congrArg₂ Bool.xor (hf3_s.2.1 i) (hf3_s.1 i)
    have hxor_eq : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
    have haz_i : ∀ i : Fin q, pp1AzIdx (B := B) C ⟨i.val, by omega⟩ = p2.2 i := fun i => by
      dsimp [pp1AzIdx, p2, h]; simp only [i.isLt, ↓reduceDIte]
    exact ⟨fun hall => (bitsEquiv q).symm.injective (funext fun i =>
        (hxor_eq _ _ (by rw [← hf4_p2 i, ← haz_i i]; exact hall i)).symm),
      fun heq i => by rw [haz_i i, hf4_p2 i, heq, Bool.xor_self]⟩
  have hfold : evalPermCircuit (pp1Circ hB C) inp (pp1OutW B q h) = evalPermCircuit
      (liftCircuit (pp1TailW hB C) (pp1TailW_inj hB C) postBQPTail7Core) f5 (pp1TailW hB C 8) := by
    simp only [pp1Circ, evalPermCircuit_append]; rfl
  have htl_l := (evalPermCircuit_liftCircuit (pp1TailW hB C) (pp1TailW_inj hB C) _ postBQPTail7Core_spec.1).2 f5
  have hf5_zero : ∀ w : Fin (pp1Q B q h), B0 + 3 * q + 3 ≤ w.val → f5 w = false := fun w hw => by
    dsimp [f5]; rw [haz_l.2 w (hnaz w (hnp2 w (Or.inr (Or.inr (Or.inr (by omega))))) (Or.inr hw)), hf4_hi w (by omega)]
  have hf5_un : ∀ w, (∀ i, w ≠ p2.2 i) → w.val < B0 + 2 * q + 2 → f5 w = f3 w := fun w h1 hlt => by
    dsimp only [f5]; rw [haz_l.2 _ (hnaz _ h1 (Or.inl hlt))]; dsimp only [f4]; rw [hcx.2 _ h1]
  have hf5_p1 : ∀ i : Fin q, f5 (p1.2 i) = (bitsEquiv q).symm (pathOf r₁).2 i := fun i => (hf5_un _ (pp1_disj_x C i)
      (by rcases hfb.2.2.1 i with ha | ha <;> (dsimp only [B0, pp1Base, p1, h] at *; omega))).trans (hf3_s.1 i)
  have hf5_n1 : f5 (pp1Neg1 B q h) = decide ((pathOf r₁).1 = -1) := (hf5_un _ (hnp2 _ (Or.inr (Or.inr (Or.inr
    (by dsimp [pp1Neg1, pp1Neg, B0]; omega))))) (by dsimp [pp1Neg1, pp1Neg, B0]; omega)).trans hf3_s.2.2.1
  have hf5_n2 : f5 (pp1Neg2 B q h) = decide ((pathOf r₂).1 = -1) := (hf5_un _ (hnp2 _ (Or.inr (Or.inr (Or.inr
    (by dsimp [pp1Neg2, pp1Neg, B0]; omega))))) (by dsimp [pp1Neg2, pp1Neg, B0]; omega)).trans hf3_s.2.2.2.1
  have hf5_d : f5 (pp1DW B q h) = d :=
    (hf5_un _ (hnp2 _ (Or.inr (Or.inl rfl))) (by dsimp [pp1DW, B0, pp1Base]; omega)).trans hf3_s.2.2.2.2.1
  rw [hfold, htl_l.1 8, postBQPTail7Core_spec.2.2 _ (hf5_zero _ (by dsimp [pp1TailW, B0, pp1Base]; omega))
    (hf5_zero _ (by dsimp [pp1TailW, B0, pp1Base]; omega))
    (hf5_zero _ (by dsimp [pp1TailW, pp1OutW, B0, pp1Base]; omega))]
  have hB_lt : B < q := (by omega); have hB1_lt : B + 1 < q := by omega
  change (if (f5 (pp1EqW B q h) && f5 (p1.2 ⟨B, hB_lt⟩)) = true then
      f5 (p1.2 ⟨B + 1, hB1_lt⟩) == (f5 (pp1Neg1 B q h) == f5 (pp1Neg2 B q h)) else f5 (pp1DW B q h)) = _
  rw [hf5_eq, hf5_p1 ⟨B, hB_lt⟩, hf5_p1 ⟨B + 1, hB1_lt⟩, hf5_n1, hf5_n2, hf5_d]
  change (if (decide ((pathOf r₁).2 = (pathOf r₂).2) && (pathOf r₁).2.val.testBit B) then _ else d) = _
  by_cases hc : (pathOf r₁).2 = (pathOf r₂).2 ∧ (pathOf r₁).2.val.testBit B = true; · simp [hc]; rfl
  · simp [hc, show (decide ((pathOf r₁).2 = (pathOf r₂).2) && (pathOf r₁).2.val.testBit B) = false by
      by_contra ht; simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at ht; exact hc ht]
/-- **First Direction (`postBQPPoly_subset_ppPoly`):** `PostBQP/poly ⊆ PP/poly` via reversible two-path Feynman
compilation. -/
theorem postBQPPoly_subset_ppPoly {L : Word → Bool} (hL : InPostBQPPoly L) : InPPPoly L := by
  obtain ⟨V⟩ := hL; let B n := n + V.advLen n; let q n := B n + V.ancillaQubits n
  let h n := hadamardCount (V.circuit n)
  have hB2 : ∀ n, B n + 2 ≤ q n := fun n => by dsimp [q]; have := V.ancilla_pos n; omega
  have hh_le : ∀ n, h n ≤ (V.circuit n).length := fun n => by
    have haux : ∀ {k : ℕ} (C : List (QuantumGate k)), hadamardCount C ≤ C.length := fun C => by
      induction C with | nil => simp [hadamardCount] | cons g _ ih => cases g <;> simp [hadamardCount] <;> omega
    exact haux (V.circuit n)
  let cTot := max (V.cAdv + 1) (max (V.cGate + 1) 1); let dTot := max V.dAdv V.dGate + 1
  have h1p : ∀ n, 1 ≤ (n + 1) ^ dTot := fun n => Nat.one_le_pow _ _ (by omega)
  have hpow : ∀ n d, d ≤ dTot → (n + 1) ^ d ≤ (n + 1) ^ dTot := fun _ _ hd => Nat.pow_le_pow_right (by omega) hd
  have hqB_le : ∀ n, B n ≤ 2 * cTot * (n + 1) ^ dTot ∧ q n ≤ 3 * cTot * (n + 1) ^ dTot ∧
      (V.circuit n).length ≤ cTot * (n + 1) ^ dTot := fun n => by
    have h1 := h1p n; have hc1 : 1 ≤ cTot := le_trans (le_max_right _ _) (le_max_right _ _)
    have hn : n ≤ cTot * (n + 1) ^ dTot := ((Nat.le_succ n).trans
      ((pow_one (n + 1)).symm.trans_le (hpow n 1 (by omega)))).trans (Nat.le_mul_of_pos_left _ hc1)
    have ha : V.advLen n ≤ cTot * (n + 1) ^ dTot := (V.adv_poly n).trans
      (Nat.mul_le_mul (le_trans (Nat.le_succ _) (le_max_left _ _)) (hpow n _ (Nat.le_succ_of_le (le_max_left _ _))))
    have hV_le : ∀ {x}, x ≤ V.cGate * (n + 1) ^ V.dGate → x ≤ cTot * (n + 1) ^ dTot := fun hx => hx.trans
      (Nat.mul_le_mul (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
        (hpow n _ (Nat.le_succ_of_le (le_max_right _ _))))
    have hanc := hV_le (V.ancilla_poly n); have hcl := hV_le (V.circuit_poly n)
    exact ⟨by dsimp [B]; rw [Nat.mul_assoc]; omega, by dsimp [q, B]; rw [Nat.mul_assoc]; omega, hcl⟩
  refine ⟨⟨V.advLen, V.advice, V.advice_len, V.cAdv, V.dAdv, V.adv_poly, fun n => 2 * h n + 1, fun n => 3 * q n + 6,
      fun n => pp1Circ (hB2 n) (V.circuit n), fun n => (pp1Circ_classical_len (hB2 n) (V.circuit n)).1,
      fun n => pp1OutW (B n) (q n) (h n), 30 * cTot + 16, dTot,
      fun n => by have := (hqB_le n).2.2; have := hh_le n; have := h1p n; rw [Nat.add_mul, Nat.mul_assoc]; omega,
      fun n => by
        have hq := (hqB_le n).2.1; have := h1p n; rw [Nat.mul_assoc] at hq; rw [Nat.add_mul, Nat.mul_assoc]; omega,
      fun n => by
        rcases hqB_le n with ⟨hB, hq, hcl⟩; have hlen := (pp1Circ_classical_len (hB2 n) (V.circuit n)).2
        have := hh_le n; have := h1p n; rw [Nat.mul_assoc] at hB hq; rw [Nat.add_mul]
        simp only [Nat.mul_assoc]; exact hlen.trans (by omega), ?_⟩⟩
  intro x; dsimp only; let n := x.length; let C := V.circuit n
  let initC : List (QuantumGate (q n)) := wordPrepareGatesAux 0 (x ++ V.advice n)
  let st₀ : Fin (2 ^ q n) := bitsEquiv (q n) (evalPermCircuit initC ((bitsEquiv (q n)).symm 0))
  have hxadv_len : (x ++ V.advice n).length = B n := by rw [List.length_append, V.advice_len]
  have hinit_le : 0 + (x ++ V.advice n).length ≤ q n := by rw [hxadv_len]; have := hB2 n; omega
  have hst₀_bit : ∀ i : Fin (q n), (bitsEquiv (q n)).symm st₀ i = if h1 : i.val < n then x[i.val]'(by omega)
      else if h2 : i.val < B n then (V.advice n)[i.val - n]'(by rw [V.advice_len]; dsimp [B] at h2; omega) else false :=
    fun i => by
      dsimp only [st₀]; rw [Equiv.symm_apply_apply, show (bitsEquiv (q n)).symm (0 : Fin (2 ^ q n)) = fun _ => false
          from funext fun _ => by simp [bitsEquiv], evalPermCircuit_wordPrepareGatesAux 0 (x ++ V.advice n) hinit_le]
      simp only [Nat.zero_le, Nat.zero_add, hxadv_len, Nat.sub_zero, Bool.false_xor]; by_cases h1 : i.val < n
      · simp only [h1, show i.val < B n by dsimp [B]; omega, and_self, ↓reduceDIte, List.getElem_append_left (by omega)]
      · by_cases h2 : i.val < B n
        · simp only [h1, h2, and_self, ↓reduceDIte]; exact List.getElem_append_right (by omega)
        · simp only [h1, h2, and_false, ↓reduceDIte]
  let Bn := B n; let qn := q n; let hn := h n
  let inpOf (r : Fin (2 ^ (2 * hn + 1))) : Fin (pp1Q Bn qn hn) → Bool := fun i =>
    ppInputBits x (V.advice n) (2 * hn + 1) (3 * qn + 6) r ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩
  let pathOf (r : Fin (2 ^ hn)) : ℤ × Fin (2 ^ qn) := evalCircuitPath C 1 st₀ (bitsOfFin hn r)
  have hout_eval : ∀ r₁ r₂ d, evalPermCircuit (pp1Circ (hB2 n) C) (inpOf (pp1SplitCoins hn (r₁, r₂, d)))
      (pp1OutW Bn qn hn) = if (pathOf r₁).2 = (pathOf r₂).2 ∧ (pathOf r₁).2.val.testBit Bn = true then
      ((pathOf r₁).2.val.testBit (Bn + 1) == (decide ((pathOf r₁).1 = -1) == decide ((pathOf r₂).1 = -1))) else d :=
    fun r₁ r₂ d => pp1_hout_eval (hB2 n) C st₀ x (V.advice n) (by rw [← List.length_append, hxadv_len])
      (fun j => by rw [hst₀_bit]; simp only [show j.val < B n from j.isLt, ↓reduceDIte]; rfl)
      (fun i hi => by
        rw [hst₀_bit]; simp only [hi, show ¬ i.val < n by dsimp [Bn, B] at hi; omega, ↓reduceDIte]) r₁ r₂ d
  let A : Fin (2 ^ qn) → ℤ := fun z => ∑ r : Fin (2 ^ hn), if (pathOf r).2 = z then (pathOf r).1 else 0
  have hnormSq : ∀ z : Fin (2 ^ qn),
      Complex.normSq (circuitMatrix (initC ++ C) z 0) = (1 / 2 : ℝ) ^ hn * ((A z : ℝ) ^ 2) := fun z => by
    have hha : ∀ {k : ℕ} (L₁ L₂ : List (QuantumGate k)),
        hadamardCount (L₁ ++ L₂) = hadamardCount L₁ + hadamardCount L₂ := fun L₁ L₂ => by
      induction L₁ with | nil => simp [hadamardCount] | cons g L₁ ih =>
        cases g <;> simp only [List.cons_append, hadamardCount, ih]; omega
    have hhc : hadamardCount (initC ++ C) = hn := by
      rw [hha, (evalCircuitPath_wordPrepare 0 (x ++ V.advice n) hinit_le 0 []).1, zero_add]
    have hψ : circuitMatrix (initC ++ C) z 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ hn * (A z : ℂ) := by
      rw [circuitMatrix_entry_eq_feynman, hhc]; congr 1; dsimp only [A]; rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evalCircuitPath_append, (evalCircuitPath_wordPrepare 0 (x ++ V.advice n) hinit_le 0 []).1,
        (evalCircuitPath_wordPrepare 0 (x ++ V.advice n) hinit_le 0 _).2, List.drop_zero]
      change (if (pathOf r).2 = z then ((pathOf r).1 : ℂ) else 0) =
        ((if (pathOf r).2 = z then (pathOf r).1 else 0 : ℤ) : ℂ); split_ifs <;> simp
    rw [hψ, map_mul, map_pow, Complex.normSq_ofReal, Complex.normSq_intCast, ← sq, ← sq,
      show (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]]
  let accOnly : ℤ := ∑ z : Fin (2 ^ qn), if z.val.testBit Bn && z.val.testBit (Bn + 1) then A z * A z else 0
  let rejOnly : ℤ := ∑ z : Fin (2 ^ qn), if z.val.testBit Bn && !(z.val.testBit (Bn + 1)) then A z * A z else 0
  have hpost_eq : (∑ z : Fin (2 ^ qn),
      if z.val.testBit Bn then Complex.normSq (circuitMatrix (initC ++ C) z 0) else 0) =
      (1 / 2 : ℝ) ^ hn * ((accOnly + rejOnly : ℤ) : ℝ) := by
    simp_rw [hnormSq, Int.cast_add, accOnly, rejOnly, Int.cast_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by cases z.val.testBit Bn <;> cases z.val.testBit (Bn + 1) <;> simp [sq]
  have hacc_eq : (∑ z : Fin (2 ^ qn), if z.val.testBit Bn && z.val.testBit (Bn + 1) then
      Complex.normSq (circuitMatrix (initC ++ C) z 0) else 0) = (1 / 2 : ℝ) ^ hn * ((accOnly : ℤ) : ℝ) := by
    simp_rw [hnormSq, accOnly, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by cases z.val.testBit Bn <;> cases z.val.testBit (Bn + 1) <;> simp [sq]
  have hdiff_eq : accOnly - rejOnly = ∑ r₁ : Fin (2 ^ hn), ∑ r₂ : Fin (2 ^ hn),
      if (pathOf r₁).2 = (pathOf r₂).2 ∧ (pathOf r₁).2.val.testBit Bn = true then
      (if (pathOf r₁).2.val.testBit (Bn + 1) then (1 : ℤ) else -1) * ((pathOf r₁).1 * (pathOf r₂).1) else 0 := by
    rw [show accOnly - rejOnly = ∑ z : Fin (2 ^ qn), (if z.val.testBit Bn then
          (if z.val.testBit (Bn + 1) then (1 : ℤ) else -1) * (A z * A z) else 0) by
      dsimp only [accOnly, rejOnly]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by cases z.val.testBit Bn <;> cases z.val.testBit (Bn + 1) <;> simp]
    have hexp : ∀ z : Fin (2 ^ qn),
        (if z.val.testBit Bn then (if z.val.testBit (Bn + 1) then (1 : ℤ) else -1) * (A z * A z) else 0) =
          ∑ r₁ : Fin (2 ^ hn), ∑ r₂ : Fin (2 ^ hn), if (pathOf r₁).2 = z ∧ (pathOf r₂).2 = z ∧
            z.val.testBit Bn = true then
          (if z.val.testBit (Bn + 1) then (1 : ℤ) else -1) * ((pathOf r₁).1 * (pathOf r₂).1) else 0 := fun z => by
      dsimp only [A]; by_cases hp : z.val.testBit Bn = true
      · simp only [hp, ↓reduceIte, and_true]; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₂ _ => by
          by_cases h1 : (pathOf r₁).2 = z <;> by_cases h2 : (pathOf r₂).2 = z <;> simp [h1, h2]
      · simp [hp]
    simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_eq_single (pathOf r₁).2 (fun _ _ hz => by simp [Ne.symm hz])
      (fun hm => absurd (Finset.mem_univ _) hm)]
    by_cases hc : (pathOf r₁).2 = (pathOf r₂).2 ∧ (pathOf r₁).2.val.testBit Bn = true
    · rcases hc with ⟨h1, h2⟩; rw [h1] at h2 ⊢; simp [h2]
    · simp [hc, show ¬ ((pathOf r₂).2 = (pathOf r₁).2 ∧ (pathOf r₁).2.val.testBit Bn = true)
        from fun h => hc ⟨h.1.symm, h.2⟩]
  let cnt := (Finset.univ.filter fun r : Fin (2 ^ (2 * hn + 1)) =>
    evalPermCircuit (pp1Circ (hB2 n) C) (inpOf r) (pp1OutW Bn qn hn) = true).card
  have hbias : (2 * (cnt : ℤ) - (2 ^ (2 * hn + 1) : ℤ)) = 2 * (accOnly - rejOnly) := by
    have hcnt_sum : (2 * (cnt : ℤ) - (2 ^ (2 * hn + 1) : ℤ)) = ∑ r : Fin (2 ^ (2 * hn + 1)),
        if evalPermCircuit (pp1Circ (hB2 n) C) (inpOf r) (pp1OutW Bn qn hn) = true then (1 : ℤ) else -1 := by
      rw [show (cnt : ℤ) = ∑ r, if evalPermCircuit (pp1Circ (hB2 n) C) (inpOf r) (pp1OutW Bn qn hn) = true
            then (1 : ℤ) else 0 by dsimp only [cnt]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; simp,
        show (2 ^ (2 * hn + 1) : ℤ) = ∑ _r : Fin (2 ^ (2 * hn + 1)), (1 : ℤ) by simp, Finset.mul_sum,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    rw [hcnt_sum, ← Equiv.sum_comp (pp1SplitCoins hn), Fintype.sum_prod_type, hdiff_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_; rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_; simp_rw [hout_eval r₁ r₂, Fintype.sum_bool]
    have hs1 : (pathOf r₁).1 = 1 ∨ (pathOf r₁).1 = -1 := evalCircuitPath_sgn_abs C 1 st₀ (bitsOfFin hn r₁) (Or.inl rfl)
    have hs2 : (pathOf r₂).1 = 1 ∨ (pathOf r₂).1 = -1 := evalCircuitPath_sgn_abs C 1 st₀ (bitsOfFin hn r₂) (Or.inl rfl)
    by_cases hc : (pathOf r₁).2 = (pathOf r₂).2 ∧ (pathOf r₁).2.val.testBit Bn = true
    · rcases hc with ⟨h1, h2⟩; rw [h1] at h2 ⊢; simp only [h2, and_self, ↓reduceIte]
      rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2' <;>
        cases (pathOf r₂).2.val.testBit (Bn + 1) <;> simp only [h1', h2'] <;> decide
    · simp only [hc, ↓reduceIte]; decide
  have hv := V.post_ok x; dsimp only [Bn, qn, hn, B, q, h, initC, C, n] at hpost_eq hacc_eq
  dsimp only at hv; rw [hpost_eq, hacc_eq] at hv
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ hadamardCount (V.circuit x.length) := pow_pos (div_pos one_pos zero_lt_two) _
  have hpos : (0 : ℤ) < accOnly + rejOnly := by exact_mod_cast pos_of_mul_pos_right hv.1 hpow_pos.le
  have h3p : (0 : ℝ) < 3 := Nat.cast_pos.mpr (by decide); refine ⟨fun ht => ?_, fun hf => ?_⟩
  · have h3 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ((mul_left_comm (2 / 3 : ℝ) _ _).symm.trans_le
      (hv.2.1 ht)) hpow_pos) h3p.le; rw [← mul_assoc, mul_div_cancel₀ _ h3p.ne'] at h3
    have hint : 2 * (accOnly + rejOnly) ≤ 3 * accOnly := by exact_mod_cast (show ((2 * (accOnly + rejOnly) : ℤ) : ℝ) ≤
      ((3 * accOnly : ℤ) : ℝ) by rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat]; exact h3)
    exact_mod_cast (show (2 ^ (2 * hn + 1) : ℤ) < 2 * (cnt : ℤ) by omega)
  · have h3 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ((hv.2.2 hf).trans_eq
      (mul_left_comm (1 / 3 : ℝ) _ _)) hpow_pos) h3p.le; rw [← mul_assoc, mul_one_div_cancel h3p.ne', one_mul] at h3
    have hint : 3 * accOnly ≤ accOnly + rejOnly := by exact_mod_cast (show ((3 * accOnly : ℤ) : ℝ) ≤
      ((accOnly + rejOnly : ℤ) : ℝ) by rw [Int.cast_mul, Int.cast_ofNat]; exact h3)
    exact_mod_cast (show 2 * (cnt : ℤ) ≤ (2 ^ (2 * hn + 1) : ℤ) by omega)
/-! ### Direction 2: `PP/poly ⊆ PostBQP/poly` -/
private lemma posB_of_fin {a B : ℕ} (u : Fin (a * B)) : 0 < B := by
  by_contra h; push Not at h; have := u.isLt; simp [Nat.le_zero.mp h] at this
private def ppGlobNaz (c : ℕ) : ℕ := (c + 3) * (c + 3) + (c + 2)
private def ppGlobAnc (B c W : ℕ) : ℕ := 2 + (c + 3) * ppBlkQ B c W + ppGlobNaz c
private def ppGlobQ (B c W : ℕ) : ℕ := B + ppGlobAnc B c W
private def ppGlobBlkW (B c W : ℕ) (k : Fin (c + 3)) (j : Fin (ppBlkQ B c W)) : Fin (ppGlobQ B c W) :=
  ⟨B + 2 + k.val * ppBlkQ B c W + j.val, by
    dsimp [ppGlobQ, ppGlobAnc]; have hk := Nat.mul_le_mul_right (ppBlkQ B c W) k.isLt; rw [Nat.succ_mul] at hk
    have := j.isLt; omega⟩
private abbrev ppGRem (B c W : ℕ) : Type :=
  { w : Fin (ppGlobQ B c W) // ∀ p : Fin (c + 3) × Fin (ppBlkQ B c W), ppGlobBlkW B c W p.1 p.2 ≠ w }
private lemma ppGlobBlkW_inj (B c W : ℕ) {k₁ k₂ j₁ j₂}
    (h : ppGlobBlkW B c W k₁ j₁ = ppGlobBlkW B c W k₂ j₂) : k₁ = k₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h; dsimp [ppGlobBlkW] at hv; by_cases hk : k₁.val = k₂.val
  · exact ⟨Fin.ext hk, Fin.ext (by rw [hk] at hv; omega)⟩
  · exfalso; have := j₁.isLt; have := j₂.isLt; rcases Nat.lt_or_gt_of_ne hk with hlt | hlt <;>
    (have hm := Nat.mul_le_mul_right (ppBlkQ B c W) (Nat.succ_le_of_lt hlt); rw [Nat.succ_mul] at hm; omega)
private noncomputable def ppGlobBlkEquiv (B c W : ℕ) :=
  equivOfInj (fun p : Fin (c + 3) × Fin (ppBlkQ B c W) => ppGlobBlkW B c W p.1 p.2)
    (fun _ _ h => Prod.ext (ppGlobBlkW_inj B c W h).1 (ppGlobBlkW_inj B c W h).2)
private lemma ppGlobBlkW_bounds (B c W : ℕ) (k : Fin (c + 3)) (j : Fin (ppBlkQ B c W)) :
    B + 2 ≤ (ppGlobBlkW B c W k j).val ∧ (ppGlobBlkW B c W k j).val < B + 2 + (c + 3) * ppBlkQ B c W := by
  dsimp [ppGlobBlkW]; have h := Nat.mul_le_mul_right (ppBlkQ B c W) k.isLt; rw [Nat.succ_mul] at h; have := j.isLt
  exact ⟨by omega, by omega⟩
private def ppGlobAzIdx (B c W : ℕ) : Fin (ppGlobNaz c + ppGlobNaz c + 1) → Fin (ppGlobQ B c W) := fun u =>
  let N := ppGlobNaz c
  if h1 : u.val < (c + 3) * (c + 3) then ppGlobBlkW B c W ⟨u.val / (c + 3), Nat.div_lt_of_lt_mul h1⟩
    ⟨B + u.val % (c + 3), by have := Nat.mod_lt u.val (show 0 < c + 3 by omega); dsimp [ppBlkQ]; omega⟩
  else if h2 : u.val < N then
    ppGlobBlkW B c W ⟨u.val - (c + 3) * (c + 3) + 1, by dsimp [N, ppGlobNaz] at h2; omega⟩ (ppBlkOutW B c W)
  else if _ : u.val < N + N then ⟨B + 2 + (c + 3) * ppBlkQ B c W + (u.val - N), by dsimp [ppGlobQ, ppGlobAnc, N]; omega⟩
  else ⟨B, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩
private lemma ppGlobAzIdx_inj (B c W : ℕ) : Function.Injective (ppGlobAzIdx B c W) := by
  have hne_lo_hi : ∀ u v : Fin (ppGlobNaz c + ppGlobNaz c + 1),
      u.val < (c + 3) * (c + 3) → ¬ (v.val < (c + 3) * (c + 3)) → ppGlobAzIdx B c W u ≠ ppGlobAzIdx B c W v :=
    fun u v hu hv hij => by
      have hval := congrArg Fin.val hij; have hb := ppGlobBlkW_bounds B c W ⟨u.val / (c + 3), Nat.div_lt_of_lt_mul hu⟩
        ⟨B + u.val % (c + 3), by have := Nat.mod_lt u.val (show 0 < c + 3 by omega); dsimp [ppBlkQ]; omega⟩
      dsimp only [ppGlobAzIdx] at hij hval; simp only [hu, hv, ↓reduceDIte] at hij hval; split_ifs at hij hval
      · have := congrArg Fin.val (ppGlobBlkW_inj B c W hij).2; have := Nat.mod_lt u.val (show 0 < c + 3 by omega)
        dsimp [ppBlkOutW, ppBlkTBase] at *; omega
      (· dsimp [ppGlobNaz] at *; omega); (· dsimp [ppGlobNaz] at *; omega)
  intro i j hij; by_cases hi1 : i.val < (c + 3) * (c + 3) <;> by_cases hj1 : j.val < (c + 3) * (c + 3)
  · dsimp only [ppGlobAzIdx] at hij; simp only [hi1, hj1, ↓reduceDIte] at hij
    have ⟨hk, hj'⟩ := ppGlobBlkW_inj B c W hij; have hk' := congrArg Fin.val hk; have hm' := congrArg Fin.val hj'
    dsimp at hk' hm'; have hdi := Nat.div_add_mod i.val (c + 3); have hdj := Nat.div_add_mod j.val (c + 3)
    exact Fin.ext (by rw [← hdi, ← hdj, hk', show i.val % (c + 3) = j.val % (c + 3) by omega])
  (· exact absurd hij (hne_lo_hi i j hi1 hj1)); (· exact absurd hij.symm (hne_lo_hi j i hj1 hi1))
  · have hv := congrArg Fin.val hij; dsimp only [ppGlobAzIdx] at hij hv; simp only [hi1, hj1, ↓reduceDIte] at hij hv
    by_cases hi2 : i.val < ppGlobNaz c <;> by_cases hj2 : j.val < ppGlobNaz c
    · simp only [hi2, hj2, ↓reduceDIte] at hij
      exact Fin.ext (by have := congrArg Fin.val (ppGlobBlkW_inj B c W hij).1; dsimp at this; omega)
    · simp only [hi2, hj2, ↓reduceDIte] at hv; have := ppGlobBlkW_bounds B c W
        ⟨i.val - (c + 3) * (c + 3) + 1, by dsimp [ppGlobNaz] at hi2; omega⟩ (ppBlkOutW B c W)
      split_ifs at hv <;> (dsimp at hv; omega)
    · simp only [hi2, hj2, ↓reduceDIte] at hv; have := ppGlobBlkW_bounds B c W
        ⟨j.val - (c + 3) * (c + 3) + 1, by dsimp [ppGlobNaz] at hj2; omega⟩ (ppBlkOutW B c W)
      split_ifs at hv <;> (dsimp at hv; omega)
    · simp only [hi2, hj2, ↓reduceDIte] at hv; split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))
private def ppGlobInitCopy (B c W : ℕ) : List (QuantumGate (ppGlobQ B c W)) := cnotCopy (k := (c + 3) * B)
    (fun u => ⟨u.val % B, by have := Nat.mod_lt u.val (posB_of_fin u); dsimp [ppGlobQ, ppGlobAnc]; omega⟩)
    (fun u => ppGlobBlkW B c W ⟨u.val / B, Nat.div_lt_of_lt_mul (mul_comm (c + 3) B ▸ u.isLt)⟩
      ⟨u.val % B, by have := Nat.mod_lt u.val (posB_of_fin u); dsimp [ppBlkQ]; omega⟩)
    (fun i _ heq => by have := congrArg Fin.val heq; have := Nat.mod_lt i.val (posB_of_fin i)
                       dsimp [ppGlobBlkW] at *; omega)
private def ppGlobTail (B c W : ℕ) : List (QuantumGate (ppGlobQ B c W)) :=
  cnotCopy (k := c + 2) (fun _ => ppGlobBlkW B c W ⟨0, by omega⟩ (ppBlkOutW B c W))
    (fun k => ppGlobBlkW B c W ⟨k.val + 1, by omega⟩ (ppBlkOutW B c W))
    (fun _ _ heq => by have := congrArg Fin.val (ppGlobBlkW_inj B c W heq).1; dsimp at this; omega) ++
  [.gateCNOT (ppGlobBlkW B c W ⟨0, by omega⟩ (ppBlkOutW B c W))
      ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ (Fin.ext_iff.not.mpr (by dsimp [ppGlobBlkW]; omega)),
   .gateX ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩] ++
  liftCircuit (ppGlobAzIdx B c W) (ppGlobAzIdx_inj B c W) (allZeroCircuit (ppGlobNaz c))
private noncomputable def ppGlobCirc {B c W : ℕ} (C : List (QuantumGate (B + c + W))) (oW : Fin (B + c + W)) :
    List (QuantumGate (ppGlobQ B c W)) :=
  ppGlobInitCopy B c W ++ tensorSliceCircuit (ppGlobBlkEquiv B c W) (fun k => ppBlkCircuit C oW k) ++ ppGlobTail B c W
private lemma ppGlobTail_spec (B c W : ℕ) (yk : Fin (c + 3) → Fin (2 ^ ppBlkQ B c W)) (rem : ppGRem B c W → Bool)
    (hrem0 : ∀ w : Fin (ppGlobQ B c W), (hw : ∀ p : Fin (c + 3) × Fin (ppBlkQ B c W), ppGlobBlkW B c W p.1 p.2 ≠ w) →
      B ≤ w.val → rem ⟨w, hw⟩ = false) :
    let g0 := (bitsEquiv (ppGlobQ B c W)).symm (prodSliceEquiv (ppGlobBlkEquiv B c W) (yk, rem))
    let gf := evalPermCircuit (ppGlobTail B c W) g0
    (gf ⟨B, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ = true ↔
      (∀ k j : Fin (c + 3), (bitsEquiv (ppBlkQ B c W)).symm (yk k) ⟨B + j.val, by dsimp [ppBlkQ]; omega⟩ = false) ∧
      (∀ k : Fin (c + 2), (bitsEquiv (ppBlkQ B c W)).symm (yk ⟨k.val + 1, by omega⟩) (ppBlkOutW B c W) =
        (bitsEquiv (ppBlkQ B c W)).symm (yk ⟨0, by omega⟩) (ppBlkOutW B c W))) ∧
    gf ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ =
      !((bitsEquiv (ppBlkQ B c W)).symm (yk ⟨0, by omega⟩) (ppBlkOutW B c W)) := by
  intro g0 gf; let bw := ppGlobBlkW B c W; let oW := ppBlkOutW B c W; let qB := ppBlkQ B c W
  have hg0_blk : ∀ k j, g0 (bw k j) = (bitsEquiv qB).symm (yk k) j := fun k j => by
    change (bitsEquiv _).symm _ (ppGlobBlkEquiv B c W (.inl (k, j))) = _; simp [prodSliceEquiv]; rfl
  have hg0_rem : ∀ w : Fin (ppGlobQ B c W), ¬ (B + 2 ≤ w.val ∧ w.val < B + 2 + (c + 3) * qB) →
      B ≤ w.val → g0 w = false := fun w hw hB => by
    have hnb : ∀ p : Fin (c + 3) × Fin qB, bw p.1 p.2 ≠ w := fun ⟨k, j⟩ heq => hw (heq ▸ ppGlobBlkW_bounds B c W k j)
    change (bitsEquiv _).symm _ (ppGlobBlkEquiv B c W (.inr ⟨w, hnb⟩)) = false
    simpa [prodSliceEquiv] using hrem0 w hnb hB
  have hdisj_eq : ∀ (_ : Fin (c + 2)) (k : Fin (c + 2)), bw ⟨0, by omega⟩ oW ≠ bw ⟨k.val + 1, by omega⟩ oW :=
    fun _ _ heq => by have := congrArg Fin.val (ppGlobBlkW_inj B c W heq).1; dsimp at this; omega
  let g1 := evalPermCircuit (cnotCopy (k := c + 2) (fun _ => bw ⟨0, by omega⟩ oW)
    (fun k => bw ⟨k.val + 1, by omega⟩ oW) hdisj_eq) g0
  have hc_eq := (cnotCopy_spec (k := c + 2) (fun _ => bw ⟨0, by omega⟩ oW) (fun k => bw ⟨k.val + 1, by omega⟩ oW)
    hdisj_eq (fun _ _ h => Fin.ext (by
      have := congrArg Fin.val (ppGlobBlkW_inj B c W h).1; dsimp at this; omega))).2.2 g0
  have hg1_rem : ∀ w : Fin (ppGlobQ B c W), ¬ (B + 2 ≤ w.val ∧ w.val < B + 2 + (c + 3) * qB) →
      B ≤ w.val → g1 w = false := fun w hw hB => by
    dsimp only [g1]; rw [hc_eq.2 _ (fun k heq =>
      hw ((congrArg Fin.val heq) ▸ ppGlobBlkW_bounds B c W ⟨k.val + 1, by omega⟩ oW)), hg0_rem w hw hB]
  have hg1_blk_in : ∀ (k : Fin (c + 3)) (j : Fin qB), j.val < B + (c + 3) →
      g1 (bw k j) = (bitsEquiv qB).symm (yk k) j := fun k j hj => by
    dsimp only [g1]; rw [hc_eq.2 _ (fun _ h => by
      have := congrArg Fin.val (ppGlobBlkW_inj B c W h).2; dsimp [oW, ppBlkOutW, ppBlkTBase] at this; omega), hg0_blk]
  have hcnot_acc : bw ⟨0, by omega⟩ oW ≠ ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ :=
    Fin.ext_iff.not.mpr (by dsimp [bw, ppGlobBlkW]; omega)
  let g2 := evalPermCircuit [.gateCNOT (bw ⟨0, by omega⟩ oW) ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ hcnot_acc,
    .gateX ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩] g1
  have hg2_ne : ∀ w : Fin (ppGlobQ B c W), w.val ≠ B + 1 → g2 w = g1 w := fun w hw => by
    simp [g2, evalPermCircuit, evalPermBits, show w ≠ ⟨B + 1, _⟩ from Fin.ext_iff.not.mpr hw]
  have hg2_acc : g2 ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ = !((bitsEquiv qB).symm (yk ⟨0, by omega⟩) oW) := by
    have h0 : g1 ⟨B + 1, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ = false := hg1_rem _ (by dsimp; omega) (by dsimp; omega)
    have hb0 : g1 (bw ⟨0, by omega⟩ oW) = (bitsEquiv qB).symm (yk ⟨0, by omega⟩) oW := by
      dsimp only [g1]; rw [hc_eq.2 _ (fun _ h => by
        have := congrArg Fin.val (ppGlobBlkW_inj B c W h).1; dsimp at this; omega), hg0_blk]
    simp only [g2, evalPermCircuit, List.foldl_cons, List.foldl_nil, evalPermBits]
    rw [Function.update_self, Function.update_self, h0, hb0]; simp
  have hl_az := (evalPermCircuit_liftCircuit (ppGlobAzIdx B c W) (ppGlobAzIdx_inj B c W) _
    (allZeroCircuit_spec_any (ppGlobNaz c)).1).2 g2
  have hs_az := (allZeroCircuit_spec_any (ppGlobNaz c)).2.2 (fun u => g2 (ppGlobAzIdx B c W u)) (fun j hj => by
    have hv : ppGlobAzIdx B c W ⟨ppGlobNaz c + j, by omega⟩ =
        ⟨B + 2 + (c + 3) * qB + j, by dsimp [ppGlobQ, ppGlobAnc, qB]; omega⟩ := by
      dsimp only [qB]; simp [ppGlobAzIdx, show ¬ (ppGlobNaz c + j < (c + 3) * (c + 3)) by dsimp [ppGlobNaz]; omega,
        show ¬ (ppGlobNaz c + j < ppGlobNaz c) by omega, show ppGlobNaz c + j < ppGlobNaz c + ppGlobNaz c by omega]
    rw [hv, hg2_ne _ (by dsimp; omega)]; exact hg1_rem _ (by dsimp; omega) (by dsimp; omega))
  have hfold : gf = evalPermCircuit (liftCircuit (ppGlobAzIdx B c W) (ppGlobAzIdx_inj B c W)
      (allZeroCircuit (ppGlobNaz c))) g2 := by simp only [gf, ppGlobTail, evalPermCircuit_append]; rfl
  rw [hfold]; constructor
  · have heq : ppGlobAzIdx B c W ⟨ppGlobNaz c + ppGlobNaz c, by omega⟩ = ⟨B, by dsimp [ppGlobQ, ppGlobAnc]; omega⟩ := by
      simp [ppGlobAzIdx, show ¬ (ppGlobNaz c + ppGlobNaz c < (c + 3) * (c + 3)) by dsimp [ppGlobNaz]; omega]
    rw [← heq, hl_az.1 _, hs_az.2.2, heq, hg2_ne _ (by dsimp; omega), hg1_rem _ (by dsimp; omega) (by dsimp; omega),
      Bool.false_xor, decide_eq_true_eq]
    have hxor_eq : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
    refine ⟨fun hall => ⟨fun k j => ?_, fun k => ?_⟩, fun ⟨hS, hO⟩ u => ?_⟩
    · have hlt : k.val * (c + 3) + j.val < (c + 3) * (c + 3) := by
        have hm := Nat.mul_le_mul_right (c + 3) k.isLt; rw [Nat.succ_mul] at hm; have := j.isLt; omega
      have hu := hall ⟨k.val * (c + 3) + j.val, by dsimp [ppGlobNaz]; omega⟩
      simp only [ppGlobAzIdx, hlt, ↓reduceDIte, show (k.val * (c + 3) + j.val) / (c + 3) = k.val by
          rw [mul_comm, add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add],
        show (k.val * (c + 3) + j.val) % (c + 3) = j.val by
          rw [mul_comm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]] at hu
      rw [hg2_ne _ (by dsimp [ppGlobBlkW]; omega), hg1_blk_in _ _ (by dsimp; omega)] at hu; exact hu
    · have hu := hall ⟨(c + 3) * (c + 3) + k.val, by dsimp [ppGlobNaz]; omega⟩
      simp only [ppGlobAzIdx, show ¬ ((c + 3) * (c + 3) + k.val < (c + 3) * (c + 3)) by omega,
        show (c + 3) * (c + 3) + k.val < ppGlobNaz c by dsimp [ppGlobNaz]; omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        at hu
      rw [hg2_ne _ (by dsimp [ppGlobBlkW]; omega)] at hu; dsimp only [g1] at hu
      rw [hc_eq.1 k, hg0_blk, hg0_blk] at hu; exact hxor_eq _ _ hu
    · dsimp only [ppGlobAzIdx]; by_cases h1 : u.val < (c + 3) * (c + 3)
      · simp only [h1, ↓reduceDIte]; rw [hg2_ne _ (by dsimp [ppGlobBlkW]; omega),
          hg1_blk_in _ _ (by have := Nat.mod_lt u.val (show 0 < c + 3 by omega); dsimp; omega)]
        exact hS ⟨u.val / (c + 3), Nat.div_lt_of_lt_mul h1⟩ ⟨u.val % (c + 3), Nat.mod_lt _ (by omega)⟩
      · simp only [h1, u.isLt, ↓reduceDIte]; rw [hg2_ne _ (by dsimp [ppGlobBlkW]; omega)]; dsimp only [g1]
        have hu_sub : u.val - (c + 3) * (c + 3) < c + 2 := by have := u.isLt; dsimp [ppGlobNaz] at this; omega
        rw [hc_eq.1 ⟨u.val - (c + 3) * (c + 3), hu_sub⟩, hg0_blk, hg0_blk, hO ⟨u.val - (c + 3) * (c + 3), hu_sub⟩,
          Bool.xor_self]
  · rw [hl_az.2 _ (fun _ hu => by
      have := congrArg Fin.val hu; dsimp [ppGlobAzIdx] at this; split_ifs at this <;>
        (dsimp [ppGlobBlkW] at this; omega)), hg2_acc]
private noncomputable def ppGlobZOf (Bn cn Wn : ℕ) (xBits : Fin Bn → Bool) (b : Bool) : Fin (2 ^ ppGlobQ Bn cn Wn) :=
  let qBlk := ppBlkQ Bn cn Wn
  let base0 : Fin (2 ^ qBlk) := bitsEquiv qBlk fun w => if hw : w.val < Bn then xBits ⟨w.val, hw⟩ else false
  let rem0 : ppGRem Bn cn Wn → Bool := fun w => if hw : w.1.val < Bn then xBits ⟨w.1.val, hw⟩ else false
  bitsEquiv (ppGlobQ Bn cn Wn) (evalPermCircuit (ppGlobTail Bn cn Wn) ((bitsEquiv (ppGlobQ Bn cn Wn)).symm
    (prodSliceEquiv (ppGlobBlkEquiv Bn cn Wn)
      (fun _ => if b then setBit qBlk (ppBlkOutW Bn cn Wn) true base0 else base0, rem0))))
private lemma ppGlobTail_classical (Bn cn Wn : ℕ) : ∀ g ∈ ppGlobTail Bn cn Wn, isClassicalGate g = true :=
    fun g hg => by
  simp only [ppGlobTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((h1 | (rfl | rfl)) | h3) <;> first | rfl | (rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rfl) |
    exact (evalPermCircuit_liftCircuit _ _ _ (allZeroCircuit_spec_any _).1).1 g h3
private lemma ppGlob_hpre_eq {Bn cn Wn : ℕ} (x adv : Word) (hlen : (x ++ adv).length = Bn)
    (xBits : Fin Bn → Bool) (hxBits : ∀ i : Fin Bn, xBits i =
      if h1 : i.val < x.length then x[i.val] else adv[i.val - x.length]'(by rw [List.length_append] at hlen; omega)) :
    let qBlk := ppBlkQ Bn cn Wn; let Qn := ppGlobQ Bn cn Wn
    let base0 : Fin (2 ^ qBlk) := bitsEquiv qBlk fun w => if hw : w.val < Bn then xBits ⟨w.val, hw⟩ else false
    let rem0 : ppGRem Bn cn Wn → Bool := fun w => if hw : w.1.val < Bn then xBits ⟨w.1.val, hw⟩ else false
    bitsEquiv Qn (evalPermCircuit (wordPrepareGatesAux 0 (x ++ adv) ++ ppGlobInitCopy Bn cn Wn)
      ((bitsEquiv Qn).symm 0)) = prodSliceEquiv (ppGlobBlkEquiv Bn cn Wn) (fun _ => base0, rem0) := by
  intro qBlk Qn base0 rem0; let eBlk := ppGlobBlkEquiv Bn cn Wn; let bw := ppGlobBlkW Bn cn Wn
  have hle : 0 + (x ++ adv).length ≤ Qn := by rw [hlen]; dsimp [Qn, ppGlobQ, ppGlobAnc]; omega
  have hf0 : evalPermCircuit (wordPrepareGatesAux 0 (x ++ adv)) ((bitsEquiv Qn).symm 0) =
      fun w => if hw : w.val < Bn then xBits ⟨w.val, hw⟩ else false := funext fun w => by
    rw [show (bitsEquiv Qn).symm (0 : Fin (2 ^ Qn)) = fun _ => false from funext fun _ => by simp [bitsEquiv],
      evalPermCircuit_wordPrepareGatesAux 0 (x ++ adv) hle]
    by_cases hw : w.val < Bn
    · simp only [Nat.zero_le, Nat.zero_add, hlen, hw, and_self, ↓reduceDIte, Nat.sub_zero, Bool.false_xor, hxBits]
      by_cases h1 : w.val < x.length
      · simp only [h1, ↓reduceDIte]; exact List.getElem_append_left h1
      · simp only [h1, ↓reduceDIte]; exact List.getElem_append_right (Nat.not_lt.mp h1)
    · simp [hlen, hw]
  let initDst (u : Fin ((cn + 3) * Bn)) : Fin Qn :=
    bw ⟨u.val / Bn, Nat.div_lt_of_lt_mul (mul_comm (cn + 3) Bn ▸ u.isLt)⟩
      ⟨u.val % Bn, by have := Nat.mod_lt u.val (posB_of_fin u); dsimp [ppBlkQ]; omega⟩
  have hdst_inj : Function.Injective initDst := fun a b hab => by
    have ⟨hk, hj⟩ := ppGlobBlkW_inj Bn cn Wn hab
    have hk' : a.val / Bn = b.val / Bn := congrArg Fin.val hk; have hj' : a.val % Bn = b.val % Bn := congrArg Fin.val hj
    exact Fin.ext (by rw [← Nat.div_add_mod a.val Bn, ← Nat.div_add_mod b.val Bn, hk', hj'])
  have hdisj_init : ∀ i j : Fin ((cn + 3) * Bn), (⟨i.val % Bn,
      by have := Nat.mod_lt i.val (posB_of_fin i); dsimp [Qn, ppGlobQ, ppGlobAnc]; omega⟩ : Fin Qn) ≠ initDst j :=
    fun i _ heq => by
      have := congrArg Fin.val heq; have := Nat.mod_lt i.val (posB_of_fin i)
      dsimp [initDst, bw, ppGlobBlkW] at *; omega
  have hc := (cnotCopy_spec _ initDst hdisj_init hdst_inj).2.2
    (evalPermCircuit (wordPrepareGatesAux 0 (x ++ adv)) ((bitsEquiv Qn).symm 0))
  apply (bitsEquiv Qn).symm.injective; funext w; rw [Equiv.symm_apply_apply, evalPermCircuit_append]
  rcases eBlk.surjective w with ⟨⟨k, j⟩ | r, rfl⟩
  · have hps : (bitsEquiv Qn).symm (prodSliceEquiv eBlk (fun _ => base0, rem0)) (eBlk (.inl (k, j))) =
        (bitsEquiv qBlk).symm base0 j := by
      change (bitsEquiv (ppGlobQ Bn cn Wn)).symm (bitsEquiv (ppGlobQ Bn cn Wn) _) _ = _
      rw [Equiv.symm_apply_apply]; simp; rfl
    rw [hps]; by_cases hj : j.val < Bn
    · have hBpos : 0 < Bn := by omega
      let u : Fin ((cn + 3) * Bn) :=
        ⟨k.val * Bn + j.val, by have hk := Nat.mul_le_mul_right Bn k.isLt; rw [Nat.succ_mul] at hk; omega⟩
      have hu_eq : initDst u = bw k j := by
        dsimp only [initDst]; congr 1
        · exact Fin.ext (by
            dsimp [u]; rw [mul_comm k.val, add_comm, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hj, zero_add])
        · exact Fin.ext (by dsimp [u]; rw [mul_comm k.val, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj])
      change evalPermCircuit (ppGlobInitCopy Bn cn Wn) _ (bw k j) = _
      dsimp only [ppGlobInitCopy]; rw [← hu_eq, hc.1 u, hf0]
      simp only [show ¬ (initDst u).val < Bn by dsimp [initDst, bw, ppGlobBlkW]; omega, ↓reduceDIte, Bool.false_xor,
        Nat.mod_lt _ hBpos, base0, Equiv.symm_apply_apply, hj]
      exact congrArg xBits
        (Fin.ext (by dsimp [u]; rw [mul_comm k.val, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]))
    · change evalPermCircuit (ppGlobInitCopy Bn cn Wn) _ (bw k j) = _; dsimp only [ppGlobInitCopy]
      rw [hc.2 _ (fun u heq => hj
        ((congrArg Fin.val (ppGlobBlkW_inj Bn cn Wn heq).2) ▸ Nat.mod_lt u.val (posB_of_fin u))), hf0]
      have hlt : ¬ (ppGlobBlkW Bn cn Wn k j).val < Bn := by dsimp [ppGlobBlkW]; omega
      simp [hlt, base0, hj]
  · have hps : (bitsEquiv Qn).symm (prodSliceEquiv eBlk (fun _ => base0, rem0)) (eBlk (.inr r)) = rem0 r := by
      change (bitsEquiv (ppGlobQ Bn cn Wn)).symm (bitsEquiv (ppGlobQ Bn cn Wn) _) _ = _
      rw [Equiv.symm_apply_apply]; simp
    rw [hps]; change evalPermCircuit (ppGlobInitCopy Bn cn Wn) _ r.1 = _; dsimp only [ppGlobInitCopy]
    rw [hc.2 r.1 (fun u heq => r.2 (_, _) heq.symm), hf0]
private lemma ppGlob_hz_bits (Bn cn Wn : ℕ) (xBits : Fin Bn → Bool) (b : Bool) :
    (ppGlobZOf Bn cn Wn xBits b).val.testBit Bn = true ∧ (ppGlobZOf Bn cn Wn xBits b).val.testBit (Bn + 1) = !b := by
  let qBlk := ppBlkQ Bn cn Wn; let Qn := ppGlobQ Bn cn Wn; let outW := ppBlkOutW Bn cn Wn
  let base0 : Fin (2 ^ qBlk) := bitsEquiv qBlk fun w => if hw : w.val < Bn then xBits ⟨w.val, hw⟩ else false
  let base1 : Fin (2 ^ qBlk) := setBit qBlk outW true base0
  let rem0 : ppGRem Bn cn Wn → Bool := fun w => if hw : w.1.val < Bn then xBits ⟨w.1.val, hw⟩ else false
  have hts := ppGlobTail_spec Bn cn Wn (fun _ => if b then base1 else base0) rem0
    (fun w _ hB => by simp [rem0, show ¬ w.val < Bn by omega]); refine ⟨?_, ?_⟩
  · change (bitsEquiv Qn).symm (ppGlobZOf Bn cn Wn xBits b) ⟨Bn, by dsimp [Qn, ppGlobQ, ppGlobAnc]; omega⟩ = true
    dsimp only [ppGlobZOf]; rw [Equiv.symm_apply_apply]; refine hts.1.mpr ⟨fun _ j => ?_, fun _ => rfl⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · change (bitsEquiv qBlk).symm base0 ⟨Bn + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false; simp [base0]
    · change (bitsEquiv qBlk).symm base1 ⟨Bn + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false
      simp only [base1, bitsEquiv, Equiv.coe_fn_symm_mk]
      rw [testBit_setBit_of_ne _ _ _ _ (by dsimp [outW, ppBlkOutW, ppBlkTBase]; have := j.isLt; omega)]
      change (bitsEquiv qBlk).symm base0 ⟨Bn + j.val, by dsimp [qBlk, ppBlkQ]; omega⟩ = false; simp [base0]
  · change (bitsEquiv Qn).symm (ppGlobZOf Bn cn Wn xBits b) ⟨Bn + 1, by dsimp [Qn, ppGlobQ, ppGlobAnc]; omega⟩ = !b
    dsimp only [ppGlobZOf]; rw [Equiv.symm_apply_apply, hts.2]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
    · change (!(bitsEquiv qBlk).symm base0 outW) = true; rw [show (bitsEquiv qBlk).symm base0 outW = false by
        simp [base0, outW, ppBlkOutW, ppBlkTBase, show ¬ (Bn + (cn + 3) + Wn + (cn + 3) + 4 < Bn) by omega]]; rfl
    · change (!(bitsEquiv qBlk).symm base1 outW) = false
      rw [show (bitsEquiv qBlk).symm base1 outW = true by simp [base1, bitsEquiv]]; rfl
private lemma ppGlob_hamp {Bn cn Wn : ℕ} (x adv : Word) (hlen : (x ++ adv).length = Bn)
    (C : List (QuantumGate (Bn + cn + Wn))) (hC : ∀ g ∈ C, isClassicalGate g = true) (outW_V : Fin (Bn + cn + Wn))
    (xBits : Fin Bn → Bool) (hxBits : ∀ i : Fin Bn, xBits i =
      if h1 : i.val < x.length then x[i.val] else adv[i.val - x.length]'(by rw [List.length_append] at hlen; omega)) :
    let cnt := (Finset.univ.filter fun r : Fin (2 ^ cn) => evalPermCircuit C (fun i =>
      ppInputBits x adv cn Wn r ⟨i.val, by rw [List.length_append] at hlen; omega⟩) outW_V = true).card
    let β : ℝ := ((4 * (2 * (cnt : ℤ) - (2 ^ cn : ℤ)) - 2 : ℤ) : ℝ) / (2 : ℝ) ^ (cn + 3)
    let fullC := wordPrepareGatesAux 0 (x ++ adv) ++ ppGlobCirc (B := Bn) (c := cn) (W := Wn) C outW_V
    ∀ z : Fin (2 ^ ppGlobQ Bn cn Wn), z.val.testBit Bn = true → circuitMatrix fullC z 0 =
      if z = ppGlobZOf Bn cn Wn xBits false then
        ((1 / 2 : ℝ) : ℂ) ^ (cn + 3) * ∏ k : Fin (cn + 3), (((2 : ℝ)⁻¹ ^ k.val : ℝ) + β)
      else if z = ppGlobZOf Bn cn Wn xBits true then
        ((1 / 2 : ℝ) : ℂ) ^ (cn + 3) * ∏ k : Fin (cn + 3), (((2 : ℝ)⁻¹ ^ k.val : ℝ) - β)
      else 0 := by
  intro cnt β fullC z hz_post; let qBlk := ppBlkQ Bn cn Wn; let Qn := ppGlobQ Bn cn Wn
  let eBlk := ppGlobBlkEquiv Bn cn Wn; let outW := ppBlkOutW Bn cn Wn
  let base0 : Fin (2 ^ qBlk) := bitsEquiv qBlk fun w => if hw : w.val < Bn then xBits ⟨w.val, hw⟩ else false
  let base1 : Fin (2 ^ qBlk) := setBit qBlk outW true base0
  let rem0 : ppGRem Bn cn Wn → Bool := fun w => if hw : w.1.val < Bn then xBits ⟨w.1.val, hw⟩ else false
  let stInit : Fin (2 ^ Qn) := prodSliceEquiv eBlk (fun _ => base0, rem0)
  let preC : List (QuantumGate Qn) := wordPrepareGatesAux 0 (x ++ adv) ++ ppGlobInitCopy Bn cn Wn
  let blksC : List (QuantumGate Qn) := tensorSliceCircuit eBlk (fun k => ppBlkCircuit C outW_V k)
  let tailC : List (QuantumGate Qn) := ppGlobTail Bn cn Wn
  have hpre_cl : ∀ g ∈ preC, isClassicalGate g = true := fun g hg => (List.mem_append.mp hg).elim
    (wordPrepareGatesAux_classical _ _ g) (fun h2 => by rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl)
  have htail_cl := ppGlobTail_classical Bn cn Wn
  have hpre_eq := ppGlob_hpre_eq x adv hlen xBits hxBits (cn := cn) (Wn := Wn)
  have hrem0_ok : ∀ w : Fin Qn, (hw : ∀ p : Fin (cn + 3) × Fin qBlk, ppGlobBlkW Bn cn Wn p.1 p.2 ≠ w) →
      Bn ≤ w.val → rem0 ⟨w, hw⟩ = false := fun w _ hB => by simp [rem0, show ¬ w.val < Bn by omega]
  have hcirc_eq : fullC = preC ++ blksC ++ tailC := by dsimp only [fullC, ppGlobCirc, preC, blksC, tailC, eBlk]; simp
  rw [hcirc_eq, circuitMatrix_append, Matrix.mul_apply, circuitMatrix_append]
  let y0 : Fin (2 ^ Qn) := bitsEquiv Qn (evalPermCircuit tailC.reverse ((bitsEquiv Qn).symm z))
  have hcol : (∑ k : Fin (2 ^ Qn), circuitMatrix tailC z k * (circuitMatrix blksC * circuitMatrix preC) k 0) =
      circuitMatrix blksC y0 stInit := by
    rw [Finset.sum_congr rfl fun k _ => by
        rw [circuitMatrix_classical_row tailC htail_cl z k, ite_mul, one_mul, zero_mul],
      Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun j _ => by
        rw [circuitMatrix_classical preC hpre_cl j 0, hpre_eq, mul_ite, mul_one, mul_zero],
      Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]; rfl
  rcases (prodSliceEquiv eBlk).surjective y0 with ⟨⟨yk, gy⟩, hy0⟩; rw [hcol]
  have hcnt_eq : cnt = (Finset.univ.filter fun r : Fin (2 ^ cn) => evalPermCircuit C (fun i =>
      if h1 : i.val < Bn then xBits ⟨i.val, h1⟩
      else if _ : i.val < Bn + cn then r.val.testBit (i.val - Bn) else false) outW_V = true).card := by
    dsimp only [cnt]; congr 1; refine Finset.filter_congr fun r _ => ?_; rw [show (fun i : Fin (Bn + cn + Wn) =>
        ppInputBits x adv cn Wn r ⟨i.val, by rw [List.length_append] at hlen; omega⟩) =
        (fun i => if h1 : i.val < Bn then xBits ⟨i.val, h1⟩
          else if _ : i.val < Bn + cn then r.val.testBit (i.val - Bn) else false) from funext fun i => by
      have hlen' : x.length + adv.length = Bn := List.length_append ▸ hlen; dsimp only [ppInputBits]; simp only [hlen']
      by_cases hB : i.val < Bn
      · simp only [hB, ↓reduceDIte, hxBits ⟨i.val, hB⟩]
      · by_cases h3 : i.val < Bn + cn <;> simp only [show ¬ i.val < x.length by omega, hB, h3, ↓reduceDIte, ↓reduceIte]]
  have hz_iff : ∀ b : Bool, z = ppGlobZOf Bn cn Wn xBits b ↔ (∀ k, yk k = if b then base1 else base0) ∧ gy = rem0 :=
    fun b => by
    have htail_rev_r : ∀ f, evalPermCircuit tailC (evalPermCircuit tailC.reverse f) = f := fun f => by
      simpa using evalPermCircuit_reverse tailC.reverse (fun g hg => htail_cl g (List.mem_reverse.mp hg)) f
    have hy0_z : y0 = prodSliceEquiv eBlk (fun _ => if b then base1 else base0, rem0) ↔
        z = ppGlobZOf Bn cn Wn xBits b := ⟨fun h => by
          have h1 := congrArg (fun u => bitsEquiv Qn (evalPermCircuit tailC ((bitsEquiv Qn).symm u))) h
          dsimp only [y0, ppGlobZOf] at h1 ⊢; rwa [Equiv.symm_apply_apply, htail_rev_r, Equiv.apply_symm_apply] at h1,
        fun h => by subst h; dsimp only [y0, ppGlobZOf]; rw [Equiv.symm_apply_apply,
          evalPermCircuit_reverse tailC htail_cl, Equiv.apply_symm_apply]⟩
    rw [← hy0_z, ← hy0, Equiv.apply_eq_iff_eq, Prod.mk.injEq, funext_iff]
  rw [← hy0, tensorSliceCircuit_matrix]; by_cases hgy : gy = rem0
  · subst hgy; simp only [↓reduceIte, one_mul]; have hts := ppGlobTail_spec Bn cn Wn yk rem0 hrem0_ok
    have hpost_t : evalPermCircuit tailC ((bitsEquiv Qn).symm (prodSliceEquiv eBlk (yk, rem0)))
        ⟨Bn, by dsimp [Qn, ppGlobQ, ppGlobAnc]; omega⟩ = true := by
      rw [hy0]; have hrev : ∀ f, evalPermCircuit tailC (evalPermCircuit tailC.reverse f) = f := fun f => by
        simpa using evalPermCircuit_reverse tailC.reverse (fun g hg => htail_cl g (List.mem_reverse.mp hg)) f
      have hz_eq : (bitsEquiv Qn).symm z = evalPermCircuit tailC ((bitsEquiv Qn).symm y0) := by
        dsimp only [y0]; rw [Equiv.symm_apply_apply, hrev]
      simpa [bitsEquiv, hz_post] using (congrFun hz_eq ⟨Bn, by dsimp [Qn, ppGlobQ, ppGlobAnc]; omega⟩).symm
    obtain ⟨hS0, hO_eq⟩ := hts.1.mp hpost_t
    have hspec_k : ∀ k : Fin (cn + 3), circuitMatrix (ppBlkCircuit C outW_V k) (yk k) base0 =
        if yk k = base0 then ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ k.val : ℝ) + β)
        else if yk k = base1 then ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ k.val : ℝ) - β) else 0 := fun k => by
      simpa [hcnt_eq, β] using (ppBlkCircuit_spec C hC outW_V k xBits).2 (yk k) (hS0 k)
    have h1_b1 : (bitsEquiv qBlk).symm base1 outW = true := by simp [base1, bitsEquiv]
    have h0_b0 : (bitsEquiv qBlk).symm base0 outW = false := by
      simp [base0, outW, ppBlkOutW, ppBlkTBase, show ¬ (Bn + (cn + 3) + Wn + (cn + 3) + 4 < Bn) by omega]
    have hb10 : base1 ≠ base0 := fun h => by
      have h' := congrArg (fun u => (bitsEquiv qBlk).symm u outW) h; rw [h1_b1, h0_b0] at h'; cases h'
    by_cases hall0 : ∀ k, yk k = base0
    · simp only [(hz_iff false).mpr ⟨hall0, rfl⟩, ↓reduceIte]
      have hterm : ∀ k : Fin (cn + 3), circuitMatrix (ppBlkCircuit C outW_V k) (yk k) base0 =
          ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ k.val : ℝ) + β) := fun k => by rw [hspec_k k, hall0 k]; simp
      simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
    · have hne0 : z ≠ ppGlobZOf Bn cn Wn xBits false := fun h => hall0 ((hz_iff false).mp h).1
      by_cases hall1 : ∀ k, yk k = base1
      · simp only [hne0, ↓reduceIte]; simp only [(hz_iff true).mpr ⟨hall1, rfl⟩, ↓reduceIte]
        have hterm : ∀ k : Fin (cn + 3), circuitMatrix (ppBlkCircuit C outW_V k) (yk k) base0 =
            ((1 / 2 : ℝ) : ℂ) * (((2 : ℝ)⁻¹ ^ k.val : ℝ) - β) := fun k => by rw [hspec_k k, hall1 k]; simp [hb10]
        simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      · simp only [hne0, show z ≠ ppGlobZOf Bn cn Wn xBits true from fun h => hall1 ((hz_iff true).mp h).1, ↓reduceIte]
        by_cases hex : ∃ k, yk k ≠ base0 ∧ yk k ≠ base1
        · rcases hex with ⟨k₀, h0, h1⟩
          exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hspec_k k₀]; simp [h0, h1])
        · exfalso; push Not at hex
          have h01 : ∀ k, yk k = base0 ∨ yk k = base1 :=
            fun k => if h0 : yk k = base0 then Or.inl h0 else Or.inr (hex k h0)
          have hsame : ∀ k : Fin (cn + 3), yk k = yk ⟨0, by omega⟩ := fun k =>
            if hk : k.val = 0 then congrArg yk (Fin.ext hk) else by
            have ho := hO_eq ⟨k.val - 1, by omega⟩
            rw [show (⟨k.val - 1 + 1, by omega⟩ : Fin (cn + 3)) = k from Fin.ext (by dsimp; omega)] at ho
            change (bitsEquiv qBlk).symm (yk k) outW = (bitsEquiv qBlk).symm (yk ⟨0, by omega⟩) outW at ho
            rcases h01 k with hA | hA <;> rcases h01 ⟨0, by omega⟩ with hB | hB <;>
              (rw [hA, hB] at ho ⊢; try simp [h0_b0, h1_b1] at ho)
          exact (h01 ⟨0, by omega⟩).elim (fun h0 => hall0 fun k => (hsame k).trans h0)
            (fun h1 => hall1 fun k => (hsame k).trans h1)
  · simp only [hgy, show z ≠ ppGlobZOf Bn cn Wn xBits false from fun h => hgy ((hz_iff false).mp h).2,
      show z ≠ ppGlobZOf Bn cn Wn xBits true from fun h => hgy ((hz_iff true).mp h).2, ↓reduceIte, zero_mul]
/-- **Second Direction (`ppPoly_subset_postBQPPoly`):** `PP/poly ⊆ PostBQP/poly` via `c + 3` dyadic phase-kickback
blocks. -/
theorem ppPoly_subset_postBQPPoly {L : Word → Bool} (hL : InPPPoly L) : InPostBQPPoly L := by
  obtain ⟨V⟩ := hL; let B n := n + V.advLen n; let c n := V.coinBits n; let W n := V.workBits n
  let cTot := max (V.cAdv + 1) (max (V.cGate + 1) 1); let dTot := max V.dAdv V.dGate + 1
  have hc1 : 1 ≤ cTot := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1p : ∀ n, 1 ≤ (n + 1) ^ dTot := fun n => Nat.one_le_pow _ _ (by omega)
  have hpow : ∀ n d, d ≤ dTot → (n + 1) ^ d ≤ (n + 1) ^ dTot := fun _ _ hd => Nat.pow_le_pow_right (by omega) hd
  have hpoly : ∀ n, ppGlobAnc (B n) (c n) (W n) ≤ (400 * cTot * cTot + 400) * (n + 1) ^ (2 * dTot) ∧
      (ppGlobCirc (V.circuit n) (V.outWire n)).length ≤ (400 * cTot * cTot + 400) * (n + 1) ^ (2 * dTot) := fun n => by
    set P := (n + 1) ^ dTot; set CP := cTot * P; have h1 : 1 ≤ P := h1p n
    have hCP_pos : 1 ≤ CP := Nat.mul_pos hc1 h1; have hCP : CP ≤ CP * CP := Nat.le_mul_of_pos_right CP hCP_pos
    have hP2 : 1 ≤ P * P := Nat.mul_pos h1 h1
    have hn : n ≤ CP := ((Nat.le_succ n).trans ((pow_one (n + 1)).symm.trans_le
      (hpow n 1 (by omega)))).trans (Nat.le_mul_of_pos_left _ hc1)
    have ha : V.advLen n ≤ CP := (V.adv_poly n).trans (Nat.mul_le_mul
      (le_trans (Nat.le_succ _) (le_max_left _ _)) (hpow n _ (Nat.le_succ_of_le (le_max_left _ _))))
    have hV_le : ∀ {x}, x ≤ V.cGate * (n + 1) ^ V.dGate → x ≤ CP := fun hx => hx.trans (Nat.mul_le_mul
      (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (hpow n _ (Nat.le_succ_of_le (le_max_right _ _))))
    have hc : c n ≤ CP := hV_le (V.coin_poly n); have hW : W n ≤ CP := hV_le (V.work_poly n)
    have hcl : (V.circuit n).length ≤ CP := hV_le (V.circuit_poly n); have hB' : B n ≤ 2 * CP := by dsimp [B]; omega
    have hsq : P * P = (n + 1) ^ (2 * dTot) := by dsimp only [P]; rw [← pow_add, ← two_mul]
    have hgoal : (400 * cTot * cTot + 400) * (P * P) = 400 * (CP * CP) + 400 * (P * P) := by
      dsimp only [CP]; rw [Nat.add_mul]; congr 1; ac_rfl
    have hblk : (c n + 3) * ppBlkQ (B n) (c n) (W n) ≤ 5 * (CP * CP) + 31 * CP + 48 := (Nat.mul_le_mul
      (show c n + 3 ≤ CP + 3 by omega) (show ppBlkQ (B n) (c n) (W n) ≤ 5 * CP + 16 by dsimp [ppBlkQ]; omega)).trans_eq
      (by simp only [Nat.mul_add, Nat.add_mul]; rw [show CP * (5 * CP) = 5 * (CP * CP) by ac_rfl]; omega)
    have hnaz : (c n + 3) * (c n + 3) ≤ CP * CP + 6 * CP + 9 := (Nat.mul_le_mul (show c n + 3 ≤ CP + 3 by omega)
      (show c n + 3 ≤ CP + 3 by omega)).trans_eq (by simp only [Nat.mul_add, Nat.add_mul]; omega)
    have hblks : (tensorSliceCircuit (ppGlobBlkEquiv (B n) (c n) (W n))
        (fun k => ppBlkCircuit (V.circuit n) (V.outWire n) k)).length ≤
        (c n + 3) * (2 * (V.circuit n).length + 26 * c n + 77) := tensorSliceCircuit_length _ _ fun k =>
      (ppBlkCircuit_spec (V.circuit n) (V.classical n) (V.outWire n) k (fun _ => false)).1
    have haz : (liftCircuit (ppGlobAzIdx (B n) (c n) (W n)) (ppGlobAzIdx_inj _ _ _)
        (allZeroCircuit (ppGlobNaz (c n)))).length ≤ 6 * ppGlobNaz (c n) + 1 := by
      rw [liftCircuit, List.length_map]; exact (allZeroCircuit_spec_any _).2.1
    have hmul1 : (c n + 3) * B n ≤ 2 * (CP * CP) + 6 * CP := (Nat.mul_le_mul (show c n + 3 ≤ CP + 3 by omega)
      hB').trans_eq (by simp only [Nat.add_mul]; rw [show CP * (2 * CP) = 2 * (CP * CP) by ac_rfl]; omega)
    have hmul2 : (c n + 3) * (2 * (V.circuit n).length + 26 * c n + 77) ≤ 28 * (CP * CP) + 161 * CP + 231 :=
      (Nat.mul_le_mul (show c n + 3 ≤ CP + 3 by omega)
        (show 2 * (V.circuit n).length + 26 * c n + 77 ≤ 28 * CP + 77 from by omega)).trans_eq
      (by simp only [Nat.mul_add, Nat.add_mul]; rw [show CP * (28 * CP) = 28 * (CP * CP) by ac_rfl]; omega)
    have hlen_all : (ppGlobCirc (V.circuit n) (V.outWire n)).length = (c n + 3) * B n +
        (tensorSliceCircuit (ppGlobBlkEquiv (B n) (c n) (W n))
          (fun k => ppBlkCircuit (V.circuit n) (V.outWire n) k)).length + ((c n + 2) + 2 +
        (liftCircuit (ppGlobAzIdx (B n) (c n) (W n)) (ppGlobAzIdx_inj (B n) (c n) (W n))
          (allZeroCircuit (ppGlobNaz (c n)))).length) := by
      dsimp only [ppGlobCirc, ppGlobInitCopy, ppGlobTail, cnotCopy, B, c, W]
      simp only [List.length_append, List.length_map, List.length_finRange, List.length_cons, List.length_nil]
    rw [← hsq, hgoal]; refine ⟨by dsimp only [ppGlobAnc, ppGlobNaz]; omega, ?_⟩
    rw [hlen_all]; dsimp only [ppGlobNaz] at haz ⊢; omega
  refine ⟨⟨V.advLen, V.advice, V.advice_len, V.cAdv, V.dAdv, V.adv_poly, fun n => ppGlobAnc (B n) (c n) (W n),
      fun n => by dsimp [ppGlobAnc]; omega, fun n => ppGlobCirc (V.circuit n) (V.outWire n),
      400 * cTot * cTot + 400, 2 * dTot, fun n => (hpoly n).1, fun n => (hpoly n).2, ?_⟩⟩
  intro x; dsimp only; let n := x.length; let Bn := B n; let cn := c n; let Wn := W n
  let xBits : Fin Bn → Bool := fun i => if h1 : i.val < n then x[i.val]'(by omega)
      else (V.advice n)[i.val - n]'(by rw [V.advice_len]; have := i.isLt; dsimp [Bn, B] at this; omega)
  let Qn := ppGlobQ Bn cn Wn
  let cnt := (Finset.univ.filter fun r : Fin (2 ^ cn) => evalPermCircuit (V.circuit n) (fun i =>
      ppInputBits x (V.advice n) cn Wn r ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩) (V.outWire n) = true).card
  let β : ℝ := ((4 * (2 * (cnt : ℤ) - (2 ^ cn : ℤ)) - 2 : ℤ) : ℝ) / (2 : ℝ) ^ (cn + 3)
  let fullC := wordPrepareGatesAux 0 (x ++ V.advice n) ++ ppGlobCirc (V.circuit n) (V.outWire n)
  let zOf := ppGlobZOf Bn cn Wn xBits
  have hxlen : (x ++ V.advice n).length = Bn := by rw [List.length_append, V.advice_len]
  have hamp : ∀ z : Fin (2 ^ Qn), z.val.testBit Bn = true → circuitMatrix fullC z 0 =
      if z = zOf false then ((1 / 2 : ℝ) : ℂ) ^ (cn + 3) * ∏ k : Fin (cn + 3), (((2 : ℝ)⁻¹ ^ k.val : ℝ) + β)
      else if z = zOf true then ((1 / 2 : ℝ) : ℂ) ^ (cn + 3) * ∏ k : Fin (cn + 3), (((2 : ℝ)⁻¹ ^ k.val : ℝ) - β)
      else 0 := ppGlob_hamp x (V.advice n) hxlen (V.circuit n) (V.classical n) (V.outWire n) xBits fun _ => rfl
  have hz_bits : ∀ b : Bool, (zOf b).val.testBit Bn = true ∧ (zOf b).val.testBit (Bn + 1) = !b :=
    ppGlob_hz_bits Bn cn Wn xBits
  have hz01_ne : zOf false ≠ zOf true := fun h => by
    have := congrArg (fun u : Fin (2 ^ Qn) => u.val.testBit (Bn + 1)) h
    rw [(hz_bits false).2, (hz_bits true).2] at this; cases this
  let P0 : ℝ := ((1 / 4 : ℝ) ^ (cn + 3)) * ∏ k : Fin (cn + 3), ((2 : ℝ)⁻¹ ^ k.val + β) ^ 2
  let P1 : ℝ := ((1 / 4 : ℝ) ^ (cn + 3)) * ∏ k : Fin (cn + 3), ((2 : ℝ)⁻¹ ^ k.val - β) ^ 2
  have hhalf_sq : ((1 / 2 : ℝ) * (1 / 2)) ^ (cn + 3) = (1 / 4 : ℝ) ^ (cn + 3) := by
    rw [div_mul_div_comm, one_mul, show (2 : ℝ) * 2 = 4 by exact_mod_cast (rfl : 2 * 2 = 4)]
  have hns0 : Complex.normSq (circuitMatrix fullC (zOf false) 0) = P0 := by
    rw [hamp (zOf false) (hz_bits false).1]; simp only [↓reduceIte, map_mul, map_pow, Complex.normSq_ofReal]
    dsimp only [P0]; rw [hhalf_sq, ← sq, ← Finset.prod_pow]
  have hns1 : Complex.normSq (circuitMatrix fullC (zOf true) 0) = P1 := by
    rw [hamp (zOf true) (hz_bits true).1]; simp only [hz01_ne.symm, ↓reduceIte, map_mul, map_pow, Complex.normSq_ofReal]
    dsimp only [P1]; rw [hhalf_sq, ← sq, ← Finset.prod_pow]
  have hpost_sum : (∑ z : Fin (2 ^ Qn), if z.val.testBit Bn then Complex.normSq (circuitMatrix fullC z 0) else 0) =
      P0 + P1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (zOf false)),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hz01_ne.symm, Finset.mem_univ (zOf true)⟩)]
    have hrest : (∑ z ∈ (Finset.univ.erase (zOf false)).erase (zOf true),
        if z.val.testBit Bn then Complex.normSq (circuitMatrix fullC z 0) else 0) = 0 :=
      Finset.sum_eq_zero fun z hz => by
        by_cases hp : z.val.testBit Bn = true
        · simp only [hp, ↓reduceIte]; rw [hamp z hp]; simp only [Finset.mem_erase] at hz; simp [hz.1, hz.2.1]
        · simp [hp]
    rw [hrest, zero_add]; simp only [(hz_bits true).1, (hz_bits false).1, ↓reduceIte]; rw [hns1, hns0, add_comm]
  have hacc_sum : (∑ z : Fin (2 ^ Qn), if z.val.testBit Bn && z.val.testBit (Bn + 1) then
      Complex.normSq (circuitMatrix fullC z 0) else 0) = P0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (zOf false))]
    have hrest : (∑ z ∈ Finset.univ.erase (zOf false), if z.val.testBit Bn && z.val.testBit (Bn + 1) then
        Complex.normSq (circuitMatrix fullC z 0) else 0) = 0 := Finset.sum_eq_zero fun z hz => by
      by_cases hpa : (z.val.testBit Bn && z.val.testBit (Bn + 1)) = true
      · simp only [hpa, ↓reduceIte]; rw [hamp z (Bool.and_eq_true _ _ |>.mp hpa).1]
        have hne1 : z ≠ zOf true := fun h => by
          have := (Bool.and_eq_true _ _ |>.mp hpa).2; rw [h, (hz_bits true).2] at this; exact Bool.false_ne_true this
        simp only [(Finset.mem_erase.mp hz).1, hne1, ↓reduceIte, map_zero]
      · simp [hpa]
    rw [hrest, zero_add]; simp [(hz_bits false).1, (hz_bits false).2]; exact hns0
  have hdec := V.decides x; dsimp only at hdec
  have h4_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ (cn + 3) := pow_pos (div_pos one_pos (Nat.cast_pos.mpr (by decide))) _
  have hcnt_z : (cnt : ℤ) ≤ (2 ^ cn : ℤ) := Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (cn + 3) := pow_pos zero_lt_two _
  have hP0_nn : 0 ≤ P0 := mul_nonneg h4_pos.le (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have hP1_nn : 0 ≤ P1 := mul_nonneg h4_pos.le (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have hnum_abs : ∀ m : ℤ, 2 ≤ |m| → |m| ≤ 4 * (2 ^ cn : ℤ) + 2 →
      (2 : ℝ)⁻¹ ^ (cn + 2) ≤ |(m : ℝ) / (2 : ℝ) ^ (cn + 3)| ∧ |(m : ℝ) / (2 : ℝ) ^ (cn + 3)| < 1 := fun m h1 h2 => by
    rw [abs_div, abs_of_pos hpow_pos]; refine ⟨?_, ?_⟩
    · rw [inv_pow, ← one_div, div_le_div_iff₀ (pow_pos zero_lt_two _) hpow_pos, pow_succ', one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (pow_nonneg zero_le_two _)
    · rw [div_lt_one hpow_pos, show (2 : ℝ) ^ (cn + 3) = 8 * (2 : ℝ) ^ cn by
        rw [pow_add, mul_comm]; congr 1; exact_mod_cast (rfl : 2 ^ 3 = 8)]
      have h2le : (2 : ℝ) ≤ 2 * (2 : ℝ) ^ cn := le_mul_of_one_le_right zero_le_two (one_le_pow₀ one_le_two)
      have h6 : (4 : ℝ) * (2 : ℝ) ^ cn + 2 * (2 : ℝ) ^ cn = 6 * (2 : ℝ) ^ cn := by
        rw [← add_mul]; congr 1; exact_mod_cast (rfl : 4 + 2 = 6)
      exact lt_of_le_of_lt (le_trans (by exact_mod_cast h2) ((add_le_add_right h2le _).trans_eq h6))
        (mul_lt_mul_of_pos_right (by exact_mod_cast (by decide : 6 < 8)) (pow_pos zero_lt_two _))
  have h30 : (0 : ℝ) < 3 := Nat.cast_pos.mpr (by decide); have h29 : (2 : ℝ) ≤ 9 := Nat.cast_le.mpr (by decide)
  have h312 : (3 : ℝ) = 1 + 2 := by exact_mod_cast (rfl : 3 = 1 + 2)
  have hgoal : 0 < P0 + P1 ∧ (L x = true → (2 / 3 : ℝ) * (P0 + P1) ≤ P0) ∧
      (L x = false → P0 ≤ (1 / 3 : ℝ) * (P0 + P1)) := by
    have h9_third : ∀ A B : ℝ, 0 ≤ A → 9 * A ≤ B → A ≤ (1 / 3 : ℝ) * (A + B) := fun A B hA h9 => by
      have h3m := mul_le_mul_of_nonneg_left ((by rw [h312, add_mul, one_mul] : (3 : ℝ) * A = A + 2 * A).trans_le
        (add_le_add_right ((mul_le_mul_of_nonneg_right h29 hA).trans h9) A)) (div_nonneg zero_le_one h30.le)
      rwa [← mul_assoc, one_div_mul_cancel h30.ne', one_mul] at h3m
    have h9_two3 : ∀ A B : ℝ, 0 ≤ A → 9 * A ≤ B → (2 / 3 : ℝ) * (B + A) ≤ B := fun A B hA h9 => by
      have h2le : (2 : ℝ) * (B + A) ≤ 3 * B := by
        rw [mul_add, show (3 : ℝ) * B = 2 * B + B by rw [h312, add_comm 1 2, add_mul, one_mul]]
        exact add_le_add_right ((mul_le_mul_of_nonneg_right h29 hA).trans h9) _
      have h3m := mul_le_mul_of_nonneg_left h2le (div_nonneg zero_le_one h30.le)
      rwa [← mul_assoc, one_div_mul_eq_div, ← mul_assoc, one_div_mul_cancel h30.ne', one_mul] at h3m
    cases hLx : L x
    · have hle_z : 2 * (cnt : ℤ) ≤ (2 ^ cn : ℤ) := by exact_mod_cast hdec.2 hLx
      have hβ_neg : β < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (by omega)) hpow_pos
      have ⟨hlo, hhi⟩ := hnum_abs (4 * (2 * (cnt : ℤ) - (2 ^ cn : ℤ)) - 2)
        (by rw [abs_of_neg (by omega)]; omega) (by rw [abs_of_neg (by omega)]; omega)
      have hrat := block_prod_ratio_ge_nine cn hlo hhi; dsimp only [β] at hrat hβ_neg
      simp_rw [abs_of_neg hβ_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hrat
      exact ⟨add_pos_of_nonneg_of_pos hP0_nn (mul_pos h4_pos hrat.1), by simp, fun _ => h9_third P0 P1
        hP0_nn (by dsimp only [P0, P1, β]; rw [← mul_left_comm]; exact mul_le_mul_of_nonneg_left hrat.2 h4_pos.le)⟩
    · have hgt_z : (2 ^ cn : ℤ) < 2 * (cnt : ℤ) := by exact_mod_cast hdec.1 hLx
      have hβ_pos : 0 < β := div_pos (Int.cast_pos.mpr (by omega)) hpow_pos
      have ⟨hlo, hhi⟩ := hnum_abs (4 * (2 * (cnt : ℤ) - (2 ^ cn : ℤ)) - 2)
        (by rw [abs_of_pos (by omega)]; omega) (by rw [abs_of_pos (by omega)]; omega)
      have hrat := block_prod_ratio_ge_nine cn hlo hhi; dsimp only [β] at hrat hβ_pos
      simp_rw [abs_of_pos hβ_pos] at hrat
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos h4_pos hrat.1) hP1_nn, fun _ => h9_two3 P1 P0 hP1_nn
        (by dsimp only [P0, P1, β]; rw [← mul_left_comm]; exact mul_le_mul_of_nonneg_left hrat.2 h4_pos.le), by simp⟩
  exact ⟨lt_of_lt_of_eq hgoal.1 hpost_sum.symm, fun h => (mul_le_mul_of_nonneg_left (le_of_eq hpost_sum)
      (div_nonneg (Nat.cast_nonneg 2) (Nat.cast_nonneg 3))).trans ((hgoal.2.1 h).trans_eq hacc_sum.symm),
    fun h => (le_of_eq hacc_sum).trans ((hgoal.2.2 h).trans (mul_le_mul_of_nonneg_left (le_of_eq hpost_sum.symm)
      (div_nonneg zero_le_one (Nat.cast_nonneg 3))))⟩
/-- **Exact Non-Uniform Equivalence (`postBQPPoly_eq_ppPoly`):** `PostBQP/poly = PP/poly`
(`doi:10.4086/toc.2005.v001a001`; crediting `https://github.com/cslib-community/cslib-frontier` `Classes/PostBQP.lean`
for uniform `PostBQP = PP`). -/
theorem postBQPPoly_eq_ppPoly (L : Word → Bool) : InPostBQPPoly L ↔ InPPPoly L :=
  ⟨postBQPPoly_subset_ppPoly, ppPoly_subset_postBQPPoly⟩
/-- **Aaronson's Main Theorem (`aaronson_bqp_qpoly_in_pp_poly`):** `BQP/qpoly ⊆ PostBQP/poly = PP/poly`
(`doi:10.4086/toc.2005.v001a001`). -/
theorem aaronson_bqp_qpoly_in_pp_poly {L : Word → Bool} (hL : InBQPQPoly L) : InPPPoly L :=
  postBQPPoly_subset_ppPoly (bqpQPoly_subset_postBQPPoly hL)
/-! ## Section 4: Bridges to `BFS09AdviceHierarchyCore` & `BeigelOraclePNPvPPTheorem` -/
/-- Lift a `PPAdviceVerifier L` along `xFn` (`(xFn n).length = n`) into a zero-query `PPOracleMachine`. -/
def ppAdviceVerifierToBeigel {L : Word → Bool} (V : PPAdviceVerifier L)
    (xFn : ℕ → Word) (hx : ∀ n, (xFn n).length = n) : PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine where
  paths n := 2 ^ V.coinBits n; c := V.cGate; k := V.dGate; time_poly := V.coin_poly
  tree n r := .halt (some (evalPermCircuit (V.circuit n) (fun i => ppInputBits (xFn n) (V.advice n) (V.coinBits n)
    (V.workBits n) r ⟨i.val, by rw [hx n, V.advice_len]; exact i.isLt⟩) (V.outWire n)))
  time n := V.coinBits n; height_le _ _ := Nat.zero_le _; paths_le _ := le_refl _; query_len _ _ := trivial
/-- The Beigel `PPOracleMachine` lifted from `V` accepts `L (xFn n)` identically for every oracle `A`. -/
theorem ppAdviceVerifierToBeigel_accepts {L : Word → Bool} (V : PPAdviceVerifier L)
    (xFn : ℕ → Word) (hx : ∀ n, (xFn n).length = n) (A : PNP.BeigelOraclePNPvPPTheorem.Orc) (n : ℕ) :
    (ppAdviceVerifierToBeigel V xFn hx).accepts A n = L (xFn n) := by
  let evalP (m : ℕ) (hm : (xFn n).length = m) (r : Fin (2 ^ V.coinBits m)) : Bool :=
    evalPermCircuit (V.circuit m) (fun i => ppInputBits (xFn n) (V.advice m) (V.coinBits m)
      (V.workBits m) r ⟨i.val, by rw [hm, V.advice_len]; exact i.isLt⟩) (V.outWire m)
  have hdec_at : ∀ (m : ℕ) (hm : (xFn n).length = m),
      (L (xFn n) = true → 2 ^ V.coinBits m < 2 * (Finset.univ.filter fun r => evalP m hm r = true).card) ∧
      (L (xFn n) = false → 2 * (Finset.univ.filter fun r => evalP m hm r = true).card ≤ 2 ^ V.coinBits m) := by
    intro m hm; subst hm; exact V.decides (xFn n)
  have hdec := hdec_at n (hx n); unfold PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine.accepts
    PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine.acc ppAdviceVerifierToBeigel; dsimp only
  have hcard : (Finset.univ.filter fun r : Fin (2 ^ V.coinBits n) => ClockedOracle.outcome
      (.halt (some (evalP n (hx n) r))) (PNP.BeigelOraclePNPvPPTheorem.asFun A) = some true).card =
      (Finset.univ.filter fun r => evalP n (hx n) r = true).card := by congr 1; ext r; simp [ClockedOracle.outcome]
  rw [hcard]; cases hL : L (xFn n)
  (· rw [decide_eq_false_iff_not]; have := hdec.2 hL; omega); (· rw [decide_eq_true_eq]; have := hdec.1 hL; omega)
/-- **Unified `BQP/qpoly` – `BFS09` – Beigel Bridge (`bqpqpoly_bfs09_beigel_bridge`):** Combines `BQP/qpoly ⊆ PP/poly`
with `PNP.BFS09AdviceHierarchyCore` and `PNP.BeigelOraclePNPvPPTheorem`. -/
theorem bqpqpoly_bfs09_beigel_bridge : (∀ L : Word → Bool, InBQPQPoly L → InPostBQPPoly L ∧ InPPPoly L) ∧
    (∀ {L : Word → Bool} (_ : PPAdviceVerifier L) (xFn : ℕ → Word), (∀ n, (xFn n).length = n) →
    ∃ M : PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine, ∀ A n, M.accepts A n = L (xFn n)) ∧
    (∀ Ms : ℕ → PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine, ¬ ∀ A : PNP.BeigelOraclePNPvPPTheorem.Orc,
    ∃ e, ∀ n, (Ms e).accepts A n = PNP.BeigelOraclePNPvPPTheorem.lomb A n) ∧
    (∀ (tSpec : PNP.BFS09AdviceHierarchyCore.TimeSpec) (a : ℕ → ℕ) (L : Word → Bool),
    PNP.BFS09AdviceHierarchyCore.InBPTIMEAdvice (PNP.BFS09AdviceHierarchyCore.evalTimeSpec tSpec) a L →
    PNP.BFS09AdviceHierarchyCore.InDTIMEAdvice
    (fun n => 2 ^ (2 * PNP.BFS09AdviceHierarchyCore.evalTimeSpec tSpec n + 3)) a L) ∧
    (∀ c : ℕ, ∃ L : Word → Bool, PNP.BFS09AdviceHierarchyCore.InEXP L ∧ ¬ ∃ c₀ d₀ : ℕ,
    PNP.BFS09AdviceHierarchyCore.InDTIMEAdvice (fun n => c₀ * (n + 1) ^ d₀) (fun n => n ^ c) L) :=
  ⟨fun _ hL => ⟨bqpQPoly_subset_postBQPPoly hL, aaronson_bqp_qpoly_in_pp_poly hL⟩,
   fun V xFn hx => ⟨ppAdviceVerifierToBeigel V xFn hx, ppAdviceVerifierToBeigel_accepts V xFn hx⟩,
   PNP.BeigelOraclePNPvPPTheorem.no_relativizing_PNP_in_PP,
   fun tSpec _ _ h => PNP.BFS09AdviceHierarchyCore.inBPTIMEAdvice_subset_inDTIMEAdvice_exp tSpec h,
   PNP.BFS09AdviceHierarchyCore.bfs09_exp_not_in_p_poly_advice⟩
end PNP.AaronsonBQPQPolyInPPPolyTheorem
