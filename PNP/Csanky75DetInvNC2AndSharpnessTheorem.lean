/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Csanky75NewtonTraceCore
import PNP.Csanky75ParallelMatPowAndTriCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Csanky (1975) `DET, CharPoly, MatInv ∈ NC²` Theorem and Characteristic-`p` Sharpness

This module assembles the algebraic Newton–Leverrier identities of `PNP.Csanky75NewtonTraceCore`
and the parallel fan-in-2 arithmetic circuit DAG primitives of `PNP.Csanky75ParallelMatPowAndTriCore`
into concrete `O(log² n)`-depth, `O(n⁴)`-size arithmetic circuit families over any characteristic-0
field `K` (in particular `ℚ`), proves the information-theoretic sharpness of the characteristic-0
hypothesis, and certifies concrete `2 × 2` and `3 × 3` rational witnesses inside the Lean kernel.

## Main Results

1. **Flagship Theorem 2 — Csanky 1975 `NC²` Arithmetic Circuit Families:**
   - `csankyCharPolyCircuit n`: computes the exact characteristic polynomial coefficients
     `(c_1, ..., c_n)` of any `n × n` matrix `A` over `K` (`[Field K] [CharZero K]`), with
     `NoVarDiv` (division only by fixed constants `1 / k`), `depth ≤ 9 * (log2Ceil n + 1)²`,
     and `size ≤ 14 * n⁴ + 2` (`csankyCharPolyCircuit_spec`).
   - `csankyDetCircuit n`: computes exact `Matrix.det A`, with `NoVarDiv`,
     `depth ≤ 10 * (log2Ceil n + 1)²`, and `size ≤ 14 * n⁴ + 4` (`csankyDetCircuit_spec`).
   - `csankyAdjugateCircuit n`: computes exact `Matrix.adjugate A` (avoiding division by `det A`,
     satisfying `A * adj A = A.det • 1` and `adj A * A = A.det • 1`), with `NoVarDiv`,
     `depth ≤ 12 * (log2Ceil n + 1)²`, and `size ≤ 18 * n⁴ + 10` (`csankyAdjugateCircuit_spec`).
   - `csankyInvCircuit n`: adds a single parallel depth-1 normalization layer dividing `adj A` by
     `det A`, computing exact `A⁻¹` whenever `A.det ≠ 0` in `depth ≤ 13 * (log2Ceil n + 1)²` and
     `size ≤ 19 * n⁴ + 12` (`csankyInvCircuit_spec`).
2. **Flagship Theorem 3a — Characteristic-`p` Breakdown Sharpness:**
   - Over `ZMod 2`, `0` (`det = 0`) and `!![0, 1; 1, 0]` (`det = 1`) have identical power traces
     `trace (A^k) = 0` for all `k : ℕ`, proving information-theoretically that no function of
     power traces computes `det` over `ZMod 2` (`csanky_char_2_sharpness`).
   - More generally, for every `p ≥ 2`, over `ZMod p`, the zero matrix and the `p × p` cyclic
     shift matrix have identical zero power traces for all `k : ℕ` yet distinct determinants
     (`0` vs `±1 ≠ 0`), proving that no trace-based algorithm computes `det` in positive
     characteristic (`csanky_char_p_sharpness`).
3. **Flagship Theorem 3b — Concrete Kernel-Checked Witnesses over `ℚ`:**
   - Evaluates `csankyDetCircuit`, `csankyCharPolyCircuit`, `csankyAdjugateCircuit`, and
     `csankyInvCircuit` on concrete `2 × 2` (`!![2, 1; 3, 4]`, `det = 5`) and `3 × 3`
     (`!![2, 1, 0; 1, 3, 1; 0, 1, 2]`, `det = 8`) rational matrices, verifying exact outputs
     and `A * A⁻¹ = 1` directly by computation (`csanky_concrete_witnesses_2x2_3x3`).
-/

namespace PNP.Csanky75DetInvNC2AndSharpnessTheorem

open Finset Matrix
open PNP.Csanky75NewtonTraceCore
open PNP.Csanky75ParallelMatPowAndTriCore

/-! ## Section 1: Matrix Input Environment and Circuit Pipeline Stages -/

/-- Row-major input wire assignment `idx ↦ A (idx / n) (idx % n)` for an `n × n` matrix `A`. -/
def matEnv {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (idx : ℕ) : K :=
  if h : idx < n * n then
    A ⟨idx / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
      intro hn0; subst hn0; simp at h))).mpr h⟩
      ⟨idx % n, Nat.mod_lt idx (Nat.pos_of_ne_zero (by
      intro hn0; subst hn0; simp at h))⟩
  else 0

/-- Row-major lookup recovers exact entry `A i j` at input wire `i.val * n + j.val`. -/
theorem matEnv_apply {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    matEnv A (i.val * n + j.val) = A i j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 i)
  have hlt : i.val * n + j.val < n * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n i.isLt
  unfold matEnv
  simp only [hlt, ↓reduceDIte]
  congr 1
  · ext
    dsimp only
    rw [mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  · ext
    dsimp only
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- Construct the `n × n` input wire layer (`n²` depth-0 input gates) starting from the empty DAG. -/
def buildMatInputs {K : Type} (n : ℕ) : MatWires n n × ArithDAG K :=
  buildFin n
    (fun i d =>
      buildFin n (fun j d' => (d'.length, ArithGate.input (i.val * n + j.val) :: d')) d)
    []

/-- Specification of `buildMatInputs`: depth `0`, size `≤ n²`, `WellFormed`, `NoVarDiv`, and
evaluates to `A` under `matEnv A`. -/
theorem buildMatInputs_spec {K : Type} [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) :
    let res := buildMatInputs (K := K) n
    WellFormed res.2 ∧ NoVarDiv res.2 ∧
      (∀ i j, res.1 i j < res.2.length ∧ depthWire res.2 (res.1 i j) ≤ 0) ∧
      res.2.length ≤ n * n ∧
      evalMat res.2 (matEnv A) res.1 = A := by
  have houter := buildFin_spec (K := K) n n
    (fun i d =>
      buildFin n (fun j d' => (d'.length, ArithGate.input (i.val * n + j.val) :: d')) d)
    (fun i row d => ∀ j : Fin n,
      row j < d.length ∧ depthWire d (row j) ≤ 0 ∧ evalWire d (matEnv A) (row j) = A i j)
    [] trivial trivial
    (fun i row d₁ d₂ hex hrow j =>
      ⟨lt_of_lt_of_le (hrow j).1 hex.length_le,
        by rw [depthWire_extends hex (hrow j).1]; exact (hrow j).2.1,
        by rw [evalWire_extends hex (hrow j).1]; exact (hrow j).2.2⟩)
    (fun i d _ hwd hnd => by
      have hinner := buildFin_spec n 1
        (fun j d' => (d'.length, ArithGate.input (i.val * n + j.val) :: d'))
        (fun j w d' => w < d'.length ∧ depthWire d' w ≤ 0 ∧ evalWire d' (matEnv A) w = A i j)
        d hwd hnd
        (fun j w d₁ d₂ hex ⟨hlt, hdep, hev⟩ =>
          ⟨lt_of_lt_of_le hlt hex.length_le,
            by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
        (fun j d' _ hwd' hnd' => by
          refine ⟨Extends.cons _ d', ⟨trivial, hwd'⟩, ⟨trivial, hnd'⟩, by simp, by simp, ?_, ?_⟩
          · rw [depthWire_cons_self, depthGate]
          · rw [evalWire_cons_self, evalGate, matEnv_apply])
      simpa [Nat.mul_one] using hinner)
  obtain ⟨_, hwf, hnvd, hsz, hrows⟩ := houter
  unfold buildMatInputs
  refine ⟨hwf, hnvd, fun i j => ⟨(hrows i j).1, (hrows i j).2.1⟩, by simpa using hsz, ?_⟩
  ext i j
  exact (hrows i j).2.2

/-- Extract all `n` power traces `s_1, ..., s_n` in parallel from power wire matrices `pows`. -/
def parTraces {K : Type} [Zero K] (n : ℕ) (pows : Fin n → MatWires n n) (dag : ArithDAG K) :
    (Fin n → ℕ) × ArithDAG K :=
  buildFin n (fun k d => parSumTree (List.ofFn fun j : Fin n => pows k j j) d) dag

/-- Specification of `parTraces`: depth `≤ D + log2Ceil n`, size `≤ dag.length + n * (n + 1)`,
and evaluates to `powerTraceVec A`. -/
theorem parTraces_spec {K : Type} [Field K] (n : ℕ) (pows : Fin n → MatWires n n)
    (dag : ArithDAG K) (A : Matrix (Fin n) (Fin n) K) (D : ℕ)
    (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (hpows : ∀ k i j, pows k i j < dag.length ∧ depthWire dag (pows k i j) ≤ D)
    (heval : ∀ k : Fin n, evalMat dag (matEnv A) (pows k) = A ^ (k.val + 1)) :
    let res := parTraces n pows dag
    Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
      (∀ k, res.1 k < res.2.length ∧ depthWire res.2 (res.1 k) ≤ D + log2Ceil n) ∧
      res.2.length ≤ dag.length + n * (n + 1) ∧
      ∀ k : Fin n, evalWire res.2 (matEnv A) (res.1 k) = powerTraceVec A k := by
  have h := buildFin_spec n (n + 1)
    (fun k d => parSumTree (List.ofFn fun j : Fin n => pows k j j) d)
    (fun k w d => w < d.length ∧ depthWire d w ≤ D + log2Ceil n ∧
      evalWire d (matEnv A) w = powerTraceVec A k)
    dag hwf hnvd
    (fun k w d₁ d₂ hex ⟨hlt, hdep, hev⟩ =>
      ⟨lt_of_lt_of_le hlt hex.length_le,
        by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
    (fun k d hexd hwd hnd => by
      have hws : ∀ w ∈ List.ofFn (fun j : Fin n => pows k j j),
          w < d.length ∧ depthWire d w ≤ D := by
        intro w hw
        rw [List.mem_ofFn] at hw
        rcases hw with ⟨j, rfl⟩
        exact ⟨lt_of_lt_of_le (hpows k j j).1 hexd.length_le,
          by rw [depthWire_extends hexd (hpows k j j).1]; exact (hpows k j j).2⟩
      have htree := parSumTree_spec (List.ofFn fun j : Fin n => pows k j j) d (matEnv A) D
        hwd hnd hws
      obtain ⟨hex', hwf', hnvd', hlt', hdep', hsz', hev'⟩ := htree
      have hlen : (List.ofFn fun j : Fin n => pows k j j).length = n := List.length_ofFn
      rw [hlen] at hdep'
      have hsz'' : (parSumTree (List.ofFn fun j : Fin n => pows k j j) d).2.length ≤
          d.length + (n + 1) := by
        rw [hlen] at hsz'
        split_ifs at hsz' <;> omega
      refine ⟨hex', hwf', hnvd', hsz'', hlt', hdep', ?_⟩
      rw [hev', List.map_ofFn, list_sum_ofFn, powerTraceVec, powerTrace, Matrix.trace]
      apply Finset.sum_congr rfl
      intro j _
      have hek := congrFun (congrFun (heval k) j) j
      simp only [Function.comp_apply, Matrix.diag_apply]
      rw [evalWire_extends hexd (hpows k j j).1]
      exact hek)
  obtain ⟨hex, hwf', hnvd', hsz, hP⟩ := h
  exact ⟨hex, hwf', hnvd', fun k => ⟨(hP k).1, (hP k).2.1⟩, hsz, fun k => (hP k).2.2⟩

/-- Assemble the lower-triangular Newton matrix `L(A)` wire handles from trace wires `s_1..s_n`:
adds `n` diagonal constants `1..n` and one `const 0` gate (`n + 1` gates total, depth unchanged). -/
def buildNewtonMatrix {K : Type} [Field K] (n : ℕ) (traces : Fin n → ℕ) (dag : ArithDAG K) :
    MatWires n n × ArithDAG K :=
  let zWire := dag.length
  let dag₀ := ArithGate.const (0 : K) :: dag
  let (diagW, dag₁) :=
    buildFin n (fun i d => (d.length, ArithGate.const ((i.val + 1 : ℕ) : K) :: d)) dag₀
  let L : MatWires n n := fun i j =>
    if i = j then diagW i
    else if h : j.val < i.val then traces ⟨i.val - j.val - 1, by omega⟩
    else zWire
  (L, dag₁)

/-- Specification of `buildNewtonMatrix`: evaluates to `newtonMatrix A`, preserves depth `≤ D`,
and adds at most `n + 1` gates. -/
theorem buildNewtonMatrix_spec {K : Type} [Field K] (n : ℕ) (traces : Fin n → ℕ)
    (dag : ArithDAG K) (A : Matrix (Fin n) (Fin n) K) (D : ℕ)
    (hwf : WellFormed dag) (hnvd : NoVarDiv dag)
    (htr : ∀ k, traces k < dag.length ∧ depthWire dag (traces k) ≤ D)
    (hev : ∀ k : Fin n, evalWire dag (matEnv A) (traces k) = powerTraceVec A k) :
    let res := buildNewtonMatrix (K := K) n traces dag
    Extends dag res.2 ∧ WellFormed res.2 ∧ NoVarDiv res.2 ∧
      (∀ i j, res.1 i j < res.2.length ∧ depthWire res.2 (res.1 i j) ≤ D) ∧
      res.2.length ≤ dag.length + n + 1 ∧
      evalMat res.2 (matEnv A) res.1 = newtonMatrix A := by
  let zWire := dag.length
  let dag₀ : ArithDAG K := ArithGate.const (0 : K) :: dag
  have hex₀ : Extends dag dag₀ := Extends.cons _ dag
  have hwf₀ : WellFormed dag₀ := ⟨trivial, hwf⟩
  have hnvd₀ : NoVarDiv dag₀ := ⟨trivial, hnvd⟩
  have hz_lt : zWire < dag₀.length := by simp [dag₀, zWire]
  have hz_dep : depthWire dag₀ zWire = 0 := by rw [depthWire_cons_self, depthGate]
  have hz_ev : evalWire dag₀ (matEnv A) zWire = 0 := by rw [evalWire_cons_self, evalGate]
  have hdiag := buildFin_spec n 1
    (fun i d => (d.length, ArithGate.const ((i.val + 1 : ℕ) : K) :: d))
    (fun i w d => w < d.length ∧ depthWire d w ≤ 0 ∧
      evalWire d (matEnv A) w = ((i.val + 1 : ℕ) : K))
    dag₀ hwf₀ hnvd₀
    (fun i w d₁ d₂ hex ⟨hlt, hdep, hev'⟩ =>
      ⟨lt_of_lt_of_le hlt hex.length_le,
        by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
    (fun i d _ hwd hnd => by
      refine ⟨Extends.cons _ d, ⟨trivial, hwd⟩, ⟨trivial, hnd⟩, by simp, by simp, ?_, ?_⟩
      · rw [depthWire_cons_self, depthGate]
      · rw [evalWire_cons_self, evalGate])
  rcases hd : buildFin n
    (fun i d => (d.length, ArithGate.const ((i.val + 1 : ℕ) : K) :: d)) dag₀ with ⟨diagW, dag₁⟩
  rw [hd] at hdiag
  dsimp only at hdiag
  obtain ⟨hex₁, hwf₁, hnvd₁, hsz₁, hP₁⟩ := hdiag
  have hex_all : Extends dag dag₁ := hex₀.trans hex₁
  have hres_eq : buildNewtonMatrix (K := K) n traces dag =
      (fun i j =>
        if i = j then diagW i
        else if h : j.val < i.val then traces ⟨i.val - j.val - 1, by omega⟩
        else zWire, dag₁) := by
    unfold buildNewtonMatrix
    dsimp only
    rw [hd]
  rw [hres_eq]
  dsimp only
  refine ⟨hex_all, hwf₁, hnvd₁, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact ⟨(hP₁ j).1, by have := (hP₁ j).2.1; omega⟩
    · simp only [hij, ↓reduceIte]
      by_cases hlt : j.val < i.val
      · simp only [hlt, ↓reduceDIte]
        have ht := htr ⟨i.val - j.val - 1, by omega⟩
        refine ⟨lt_of_lt_of_le ht.1 hex_all.length_le, ?_⟩
        rw [depthWire_extends hex_all ht.1]
        exact ht.2
      · simp only [hlt, ↓reduceDIte]
        refine ⟨lt_of_lt_of_le hz_lt hex₁.length_le, ?_⟩
        rw [depthWire_extends hex₁ hz_lt, hz_dep]
        omega
  · simp only [dag₀, List.length_cons, Nat.mul_one] at hsz₁
    omega
  · ext i j
    simp only [evalMat, newtonMatrix, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact (hP₁ j).2.2
    · simp only [hij, ↓reduceIte]
      by_cases hlt : j.val < i.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        rw [evalWire_extends hex_all (htr ⟨i.val - j.val - 1, by omega⟩).1,
          hev ⟨i.val - j.val - 1, by omega⟩, powerTraceVec]
        congr 1
        dsimp only
        omega
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        rw [evalWire_extends hex₁ hz_lt, hz_ev]

/-! ## Section 2: Core Csanky `NC²` Pipeline (`buildCsankyCore`) -/

/-- Full Csanky core output bundle on a single shared DAG: input wires, power matrices `A^1..A^n`,
characteristic polynomial coefficient wires `c_1..c_n`, and the shared `NoVarDiv` DAG. -/
structure CsankyCoreResult (K : Type) (n : ℕ) where
  -- Input matrix wire handles.
  inWires : MatWires n n
  -- Matrix power wires `A^1, ..., A^n`.
  powWires : Fin n → MatWires n n
  -- Characteristic polynomial coefficient wires `c_1, ..., c_n`.
  coeffWires : Fin n → ℕ
  -- Shared fan-in-2 arithmetic DAG.
  dag : ArithDAG K

/-- Build the core Csanky pipeline:
`inW → parMatPow → parTraces → buildNewtonMatrix → parTriInv → (-traces) → L⁻¹ * (-s)`. -/
def buildCsankyCore {K : Type} [Field K] (n : ℕ) : CsankyCoreResult K n :=
  let (inW, dag₀) := buildMatInputs (K := K) n
  let (pows, dag₁) := parMatPow n inW dag₀
  let (traces, dag₂) := parTraces n pows dag₁
  let (L, dag₃) := buildNewtonMatrix (K := K) n traces dag₂
  let (invL, dag₄) := parTriInv n (fun i => ((i.val + 1 : ℕ) : K)) L dag₃
  let (negS, dag₅) := parMatNeg n 1 (fun i _ => traces i) dag₄
  let (cCol, dag₆) := parMatMul n n 1 invL negS dag₅
  ⟨inW, pows, fun i => cCol i 0, dag₆⟩

/-- Master specification of `buildCsankyCore` over any characteristic-zero field `K`:
computes exact `A^1..A^n` and `charCoeffVec A` with `WellFormed`, `NoVarDiv`,
`depth ≤ 3 * (log2Ceil n)² + 4 * log2Ceil n + 2`, and `size ≤ 14 * n⁴ + 2`. -/
theorem buildCsankyCore_spec {K : Type} [Field K] [CharZero K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    let res := buildCsankyCore (K := K) n
    WellFormed res.dag ∧ NoVarDiv res.dag ∧
      (∀ k i j, res.powWires k i j < res.dag.length ∧
        depthWire res.dag (res.powWires k i j) ≤ log2Ceil n * (1 + log2Ceil n)) ∧
      (∀ k : Fin n, evalMat res.dag (matEnv A) (res.powWires k) = A ^ (k.val + 1)) ∧
      (∀ i, res.coeffWires i < res.dag.length ∧
        depthWire res.dag (res.coeffWires i) ≤ 3 * (log2Ceil n) ^ 2 + 4 * log2Ceil n + 2) ∧
      res.dag.length ≤ 14 * n ^ 4 + 2 ∧
      (fun i => evalWire res.dag (matEnv A) (res.coeffWires i)) = charCoeffVec A := by
  -- Step 0: inputs
  have h0 := buildMatInputs_spec (K := K) n A
  rcases hr0 : buildMatInputs (K := K) n with ⟨inW, dag₀⟩
  rw [hr0] at h0
  dsimp only at h0
  obtain ⟨hwf₀, hnvd₀, hbd₀, hsz₀, hev₀⟩ := h0
  -- Step 1: parMatPow
  have h1c := parMatPow_correct n inW dag₀ (matEnv A) 0 hwf₀ hnvd₀ hbd₀
  have h1d := parMatPow_depth_le n inW dag₀ 0 hwf₀ hnvd₀ hbd₀
  have h1s := parMatPow_size_le n inW dag₀ 0 hwf₀ hnvd₀ hbd₀
  rcases hr1 : parMatPow n inW dag₀ with ⟨pows, dag₁⟩
  rw [hr1] at h1c h1d h1s
  dsimp only at h1c h1d h1s
  obtain ⟨hex₁, hwf₁, hnvd₁, hlt₁, hev₁⟩ := h1c
  let D₁ := log2Ceil n * (1 + log2Ceil n)
  have hbd₁ : ∀ k i j, pows k i j < dag₁.length ∧ depthWire dag₁ (pows k i j) ≤ D₁ := by
    intro k i j
    refine ⟨hlt₁ k i j, ?_⟩
    have := (h1d k i j).1
    omega
  have hev₁' : ∀ k : Fin n, evalMat dag₁ (matEnv A) (pows k) = A ^ (k.val + 1) := by
    intro k; rw [hev₁ k, hev₀]
  -- Step 2: parTraces
  have h2 := parTraces_spec n pows dag₁ A D₁ hwf₁ hnvd₁ hbd₁ hev₁'
  rcases hr2 : parTraces n pows dag₁ with ⟨traces, dag₂⟩
  rw [hr2] at h2
  dsimp only at h2
  obtain ⟨hex₂, hwf₂, hnvd₂, hbd₂, hsz₂, hev₂⟩ := h2
  let D₂ := D₁ + log2Ceil n
  -- Step 3: buildNewtonMatrix
  have h3 := buildNewtonMatrix_spec (K := K) n traces dag₂ A D₂ hwf₂ hnvd₂ hbd₂ hev₂
  rcases hr3 : buildNewtonMatrix (K := K) n traces dag₂ with ⟨L, dag₃⟩
  rw [hr3] at h3
  dsimp only at h3
  obtain ⟨hex₃, hwf₃, hnvd₃, hbd₃, hsz₃, hev₃⟩ := h3
  -- Step 4: parTriInv
  have hdiag_ne : ∀ i : Fin n, ((i.val + 1 : ℕ) : K) ≠ 0 :=
    fun i => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
  have htriL : (evalMat dag₃ (matEnv A) L).IsLowerTriangular := by
    rw [hev₃]; exact newtonMatrix_isLowerTriangular A
  have hdiagL : ∀ i : Fin n, evalMat dag₃ (matEnv A) L i i = ((i.val + 1 : ℕ) : K) := by
    intro i; rw [hev₃, newtonMatrix_diag]
  have h4 := parTriInv_spec n (fun i => ((i.val + 1 : ℕ) : K)) L dag₃ (matEnv A) D₂
    hwf₃ hnvd₃ hdiag_ne hbd₃ htriL hdiagL
  rcases hr4 : parTriInv n (fun i => ((i.val + 1 : ℕ) : K)) L dag₃ with ⟨invL, dag₄⟩
  rw [hr4] at h4
  dsimp only at h4
  obtain ⟨hex₄, hwf₄, hnvd₄, hbd₄, hsz₄, _, _, hinv₄⟩ := h4
  let D₄ := D₂ + 1 + log2Ceil n * (2 * log2Ceil n + 1)
  -- Step 5: negate trace column
  have htr_d4 : ∀ (i : Fin n) (_ : Fin 1),
      traces i < dag₄.length ∧ depthWire dag₄ (traces i) ≤ D₂ := by
    intro i _
    have hex₂₄ := hex₃.trans hex₄
    exact ⟨lt_of_lt_of_le (hbd₂ i).1 hex₂₄.length_le,
      by rw [depthWire_extends hex₂₄ (hbd₂ i).1]; exact (hbd₂ i).2⟩
  have h5 := parMatNeg_spec n 1 (fun i _ => traces i) dag₄ (matEnv A) D₂ hwf₄ hnvd₄ htr_d4
  rcases hr5 : parMatNeg n 1 (fun i _ => traces i) dag₄ with ⟨negS, dag₅⟩
  rw [hr5] at h5
  dsimp only at h5
  obtain ⟨hex₅, hwf₅, hnvd₅, hbd₅, hsz₅, hev₅⟩ := h5
  -- Step 6: invL * (-s)
  have hinvL_d5 : ∀ i j, invL i j < dag₅.length ∧ depthWire dag₅ (invL i j) ≤ D₄ := by
    intro i j
    exact ⟨lt_of_lt_of_le (hbd₄ i j).1 hex₅.length_le,
      by rw [depthWire_extends hex₅ (hbd₄ i j).1]; exact (hbd₄ i j).2⟩
  have hnegS_d5 : ∀ (i : Fin n) (j : Fin 1),
      negS i j < dag₅.length ∧ depthWire dag₅ (negS i j) ≤ D₄ := by
    intro i j
    exact ⟨(hbd₅ i j).1, by have := (hbd₅ i j).2; dsimp only [D₄]; omega⟩
  have h6 := parMatMul_spec n n 1 invL negS dag₅ (matEnv A) D₄ hwf₅ hnvd₅ hinvL_d5 hnegS_d5
  rcases hr6 : parMatMul n n 1 invL negS dag₅ with ⟨cCol, dag₆⟩
  rw [hr6] at h6
  dsimp only at h6
  obtain ⟨hex₆, hwf₆, hnvd₆, hbd₆, hsz₆, hev₆⟩ := h6
  -- Assemble result equality
  have hcore_eq : buildCsankyCore (K := K) n = ⟨inW, pows, fun i => cCol i 0, dag₆⟩ := by
    unfold buildCsankyCore
    rw [hr0]; dsimp only
    rw [hr1]; dsimp only
    rw [hr2]; dsimp only
    rw [hr3]; dsimp only
    rw [hr4]; dsimp only
    rw [hr5]; dsimp only
    rw [hr6]
  rw [hcore_eq]
  dsimp only
  have hex₁₆ : Extends dag₁ dag₆ :=
    (((hex₂.trans hex₃).trans hex₄).trans hex₅).trans hex₆
  refine ⟨hwf₆, hnvd₆, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    have hlt := (hbd₁ k i j).1
    exact ⟨lt_of_lt_of_le hlt hex₁₆.length_le,
      by rw [depthWire_extends hex₁₆ hlt]; exact (hbd₁ k i j).2⟩
  · intro k
    have hcongr : evalMat dag₆ (matEnv A) (pows k) = evalMat dag₁ (matEnv A) (pows k) := by
      ext i j
      exact evalWire_extends hex₁₆ (hbd₁ k i j).1
    rw [hcongr, hev₁' k]
  · intro i
    refine ⟨(hbd₆ i 0).1, ?_⟩
    have hd := (hbd₆ i 0).2
    have hD_eq : D₄ + 1 + log2Ceil n = 3 * (log2Ceil n) ^ 2 + 4 * log2Ceil n + 2 := by
      dsimp only [D₄, D₂, D₁]
      ring
    omega
  · have hpoly :
        n * n + 3 * n ^ 4 + n * (n + 1) + n + 1 + 3 * n ^ 3 + n * 1 + 1 +
          n * 1 * (2 * n + 1) ≤ 14 * n ^ 4 + 2 := by
      cases n with
      | zero => norm_num
      | succ m =>
        have h1 : 1 ≤ m + 1 := Nat.succ_pos m
        have h2 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
        have h3 : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
        have h4 : (m + 1) ^ 3 = (m + 1) ^ 2 * (m + 1) := pow_succ (m + 1) 2
        have h5 : (m + 1) ^ 4 = (m + 1) ^ 3 * (m + 1) := pow_succ (m + 1) 3
        have hp1 : m + 1 ≤ (m + 1) ^ 4 := by nlinarith
        have hp2 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := by nlinarith
        have hp3 : (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by nlinarith
        nlinarith
    omega
  · ext i
    have hinv_eq : evalMat dag₅ (matEnv A) invL = (newtonMatrix A)⁻¹ := by
      have hcongr : evalMat dag₅ (matEnv A) invL = evalMat dag₄ (matEnv A) invL := by
        ext r c
        exact evalWire_extends hex₅ (hbd₄ r c).1
      rw [hcongr, hinv₄, hev₃]
    have hneg_eq : evalMat dag₅ (matEnv A) negS =
        Matrix.of (fun r (_ : Fin 1) => -powerTraceVec A r) := by
      rw [hev₅]
      ext r c
      have hex₂₄ := hex₃.trans hex₄
      simp only [Matrix.neg_apply, evalMat, Matrix.of_apply]
      rw [evalWire_extends hex₂₄ (hbd₂ r).1, hev₂ r]
    have hcol := congrFun (congrFun hev₆ i) 0
    change evalWire dag₆ (matEnv A) (cCol i 0) =
      (evalMat dag₅ (matEnv A) invL * evalMat dag₅ (matEnv A) negS) i 0 at hcol
    rw [hcol, hinv_eq, hneg_eq, charCoeffVec_eq_inv_mulVec_neg_powerTraceVec A,
      Matrix.mul_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    rfl

/-! ## Section 3: Flagship Theorem 2 — Concrete `NC²` Circuits for `CharPoly`, `DET`, `Adj`, `MatInv` -/

/-- **Csanky (1975) `CharPoly` Circuit (`NC²`):** concrete fan-in-2 arithmetic vector circuit
outputting `(c_1, ..., c_n)` for any `n × n` matrix over `K`. -/
def csankyCharPolyCircuit {K : Type} [Field K] (n : ℕ) : VecCircuit K n :=
  let core := buildCsankyCore (K := K) n
  ⟨core.dag, core.coeffWires⟩

/-- **Flagship Theorem 2a (`CharPoly ∈ NC²`):**
Over any characteristic-zero field `K`, `csankyCharPolyCircuit n` is well-formed, uses no
variable-denominator division (`NoVarDiv`), computes exact `charCoeffVec A`, has depth
`≤ 3 * (log2Ceil n)² + 4 * log2Ceil n + 2 ≤ 9 * (log2Ceil n + 1)²`, and size `≤ 14 * n⁴ + 2`. -/
theorem csankyCharPolyCircuit_spec {K : Type} [Field K] [CharZero K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    let C := csankyCharPolyCircuit (K := K) n
    WellFormed C.dag ∧ NoVarDiv C.dag ∧
      C.eval (matEnv A) = charCoeffVec A ∧
      C.depth ≤ 3 * (log2Ceil n) ^ 2 + 4 * log2Ceil n + 2 ∧
      C.depth ≤ 9 * (log2Ceil n + 1) ^ 2 ∧
      C.size ≤ 14 * n ^ 4 + 2 := by
  have hs := buildCsankyCore_spec (K := K) n A
  obtain ⟨hwf, hnvd, _, _, hcd, hsz, hev⟩ := hs
  refine ⟨hwf, hnvd, hev, ?_, ?_, hsz⟩
  · apply Finset.sup_le
    intro i _
    exact (hcd i).2
  · have h1 : (csankyCharPolyCircuit (K := K) n).depth ≤
        3 * (log2Ceil n) ^ 2 + 4 * log2Ceil n + 2 := by
      apply Finset.sup_le
      intro i _
      exact (hcd i).2
    nlinarith

/-- **Csanky (1975) `DET` Circuit (`NC²`):** concrete fan-in-2 arithmetic circuit computing
`Matrix.det A = (-1)^n * c_n` over `K`, with zero variable-denominator division. -/
def csankyDetCircuit {K : Type} [Field K] : (n : ℕ) → ArithCircuit K
  | 0 => ⟨[ArithGate.const 1], 0⟩
  | n + 1 =>
    let core := buildCsankyCore (K := K) (n + 1)
    let cnWire := core.coeffWires ⟨n, Nat.lt_succ_self n⟩
    if (n + 1) % 2 = 0 then
      ⟨core.dag, cnWire⟩
    else
      let zWire := core.dag.length
      let dag₁ := ArithGate.const (0 : K) :: core.dag
      let outWire := dag₁.length
      let dag₂ := ArithGate.sub zWire cnWire :: dag₁
      ⟨dag₂, outWire⟩

/-- **Flagship Theorem 2b (`DET ∈ NC²`):**
Over any characteristic-zero field `K`, `csankyDetCircuit n` is well-formed, uses no
variable-denominator division (`NoVarDiv`), computes exact `A.det`, has depth
`≤ 3 * (log2Ceil n)² + 4 * log2Ceil n + 3 ≤ 10 * (log2Ceil n + 1)²`, and size `≤ 14 * n⁴ + 4`. -/
theorem csankyDetCircuit_spec {K : Type} [Field K] [CharZero K] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      let C := csankyDetCircuit (K := K) n
      WellFormed C.dag ∧ NoVarDiv C.dag ∧
        C.eval (matEnv A) = A.det ∧
        C.depth ≤ 3 * (log2Ceil n) ^ 2 + 4 * log2Ceil n + 3 ∧
        C.depth ≤ 10 * (log2Ceil n + 1) ^ 2 ∧
        C.size ≤ 14 * n ^ 4 + 4
  | 0, A => by
    unfold csankyDetCircuit
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_, ?_, by simp [ArithCircuit.size]⟩
    · simp [ArithCircuit.eval, evalWire, evalAll, evalGate]
    · simp [ArithCircuit.depth, depthWire, depthAll, depthGate]
    · simp [ArithCircuit.depth, depthWire, depthAll, depthGate]
  | n + 1, A => by
    have hs := buildCsankyCore_spec (K := K) (n + 1) A
    dsimp only at hs
    obtain ⟨hwf, hnvd, _, _, hcd, hsz, hev⟩ := hs
    have hcn_ev : evalWire (buildCsankyCore (K := K) (n + 1)).dag (matEnv A)
        ((buildCsankyCore (K := K) (n + 1)).coeffWires ⟨n, Nat.lt_succ_self n⟩) =
        charCoeff A (n + 1) := by
      have h := congrFun hev ⟨n, Nat.lt_succ_self n⟩
      simpa [charCoeffVec] using h
    have hcn_bd := hcd ⟨n, Nat.lt_succ_self n⟩
    unfold csankyDetCircuit
    dsimp only
    by_cases hpar : (n + 1) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have heven : Even (n + 1) := Nat.even_iff.mpr hpar
      have hdet : A.det = charCoeff A (n + 1) := by
        rw [det_eq_sign_charCoeff, heven.neg_one_pow, one_mul]
      refine ⟨hwf, hnvd, ?_, ?_, ?_, ?_⟩
      · exact hcn_ev.trans hdet.symm
      · change depthWire (buildCsankyCore (K := K) (n + 1)).dag
            ((buildCsankyCore (K := K) (n + 1)).coeffWires ⟨n, Nat.lt_succ_self n⟩) ≤ _
        omega
      · change depthWire (buildCsankyCore (K := K) (n + 1)).dag
            ((buildCsankyCore (K := K) (n + 1)).coeffWires ⟨n, Nat.lt_succ_self n⟩) ≤ _
        nlinarith [hcn_bd.2]
      · change (buildCsankyCore (K := K) (n + 1)).dag.length ≤ _
        omega
    · simp only [hpar, ↓reduceIte]
      have hodd : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
      have hdet : A.det = -charCoeff A (n + 1) := by
        rw [det_eq_sign_charCoeff, hodd.neg_one_pow, neg_one_mul]
      let core := buildCsankyCore (K := K) (n + 1)
      let zWire := core.dag.length
      let dag₁ := ArithGate.const (0 : K) :: core.dag
      let outWire := dag₁.length
      let dag₂ := ArithGate.sub zWire (core.coeffWires ⟨n, Nat.lt_succ_self n⟩) :: dag₁
      have hwf₁ : WellFormed dag₁ := ⟨trivial, hwf⟩
      have hwf₂ : WellFormed dag₂ :=
        ⟨⟨by simp [dag₁, zWire],
          by simp only [dag₁, List.length_cons]; have := hcn_bd.1; dsimp only [core]; omega⟩, hwf₁⟩
      have hnvd₂ : NoVarDiv dag₂ := ⟨trivial, ⟨trivial, hnvd⟩⟩
      have hev_out : evalWire dag₂ (matEnv A) outWire = A.det := by
        rw [evalWire_cons_self, evalGate, evalWire_cons_self, evalGate,
          evalWire_cons_of_lt _ _ _ hcn_bd.1, hcn_ev, zero_sub, hdet]
      have hdep_out : depthWire dag₂ outWire ≤ 3 * (log2Ceil (n + 1)) ^ 2 + 4 * log2Ceil (n + 1) + 3 := by
        rw [depthWire_cons_self, depthGate, depthWire_cons_self, depthGate,
          depthWire_cons_of_lt _ _ hcn_bd.1]
        have := hcn_bd.2
        omega
      refine ⟨hwf₂, hnvd₂, hev_out, hdep_out, ?_, ?_⟩
      · change depthWire dag₂ outWire ≤ 10 * (log2Ceil (n + 1) + 1) ^ 2
        nlinarith [hdep_out]
      · change (buildCsankyCore (K := K) (n + 1)).dag.length + 2 ≤ 14 * (n + 1) ^ 4 + 4
        omega

/-- Internal builder producing BOTH the `det A` wire and the `adjugate A` wire matrix on a single
shared `NoVarDiv` DAG. -/
def buildCsankyDetAndAdjugate {K : Type} [Field K] :
    (n : ℕ) → (ℕ × MatWires n n) × ArithDAG K
  | 0 => ((0, Fin.elim0), [ArithGate.const 1])
  | n + 1 =>
    let core := buildCsankyCore (K := K) (n + 1)
    let cnWire := core.coeffWires ⟨n, Nat.lt_succ_self n⟩
    let zWire := core.dag.length
    let dag₁ := ArithGate.const (0 : K) :: core.dag
    let oneWire := dag₁.length
    let dag₂ := ArithGate.const (1 : K) :: dag₁
    let (detWire, dag₃) :=
      if (n + 1) % 2 = 0 then (cnWire, dag₂)
      else (dag₂.length, ArithGate.sub zWire cnWire :: dag₂)
    let cAll : Fin (n + 1) → ℕ := fun r =>
      if hr : r.val = 0 then oneWire else core.coeffWires ⟨r.val - 1, by omega⟩
    let powEntry : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ := fun k i j =>
      if hk : k.val = 0 then (if i = j then oneWire else zWire)
      else core.powWires ⟨k.val - 1, by omega⟩ i j
    let (fadW, dag₄) :=
      buildFin (n + 1)
        (fun i d =>
          buildFin (n + 1)
            (fun j d' =>
              parDot (n + 1) cAll (fun r => powEntry ⟨n - r.val, by omega⟩ i j) d')
            d)
        dag₃
    let (adjW, dag₅) :=
      if n % 2 = 0 then (fadW, dag₄)
      else parMatNeg (n + 1) (n + 1) fadW dag₄
    ((detWire, adjW), dag₅)

/-- Master specification of `buildCsankyDetAndAdjugate`: computes both `A.det` and
`Matrix.adjugate A` simultaneously on a single `NoVarDiv` DAG in `O(log² n)` depth and `O(n⁴)` size. -/
theorem buildCsankyDetAndAdjugate_spec {K : Type} [Field K] [CharZero K] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      let res := buildCsankyDetAndAdjugate (K := K) n
      WellFormed res.2 ∧ NoVarDiv res.2 ∧
        res.1.1 < res.2.length ∧
        depthWire res.2 res.1.1 ≤ 3 * (log2Ceil n) ^ 2 + 4 * log2Ceil n + 3 ∧
        evalWire res.2 (matEnv A) res.1.1 = A.det ∧
        (∀ i j, res.1.2 i j < res.2.length ∧
          depthWire res.2 (res.1.2 i j) ≤ 3 * (log2Ceil n) ^ 2 + 5 * log2Ceil n + 4) ∧
        res.2.length ≤ 18 * n ^ 4 + 10 ∧
        evalMat res.2 (matEnv A) res.1.2 = Matrix.adjugate A
  | 0, A => by
    unfold buildCsankyDetAndAdjugate
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by simp, ?_, ?_,
      fun i => Fin.elim0 i, by simp, ?_⟩
    · simp [depthWire, depthAll, depthGate]
    · simp [evalWire, evalAll, evalGate]
    · ext i; exact Fin.elim0 i
  | n + 1, A => by
    have hs := buildCsankyCore_spec (K := K) (n + 1) A
    let core := buildCsankyCore (K := K) (n + 1)
    obtain ⟨hwf, hnvd, hpow_bd, hpow_ev, hc_bd, hsz, hc_ev⟩ := hs
    let cnWire := core.coeffWires ⟨n, Nat.lt_succ_self n⟩
    let zWire := core.dag.length
    let dag₁ : ArithDAG K := ArithGate.const (0 : K) :: core.dag
    let oneWire := dag₁.length
    let dag₂ : ArithDAG K := ArithGate.const (1 : K) :: dag₁
    have hex₀₁ : Extends core.dag dag₁ := Extends.cons _ core.dag
    have hex₁₂ : Extends dag₁ dag₂ := Extends.cons _ dag₁
    have hex₀₂ : Extends core.dag dag₂ := hex₀₁.trans hex₁₂
    have hwf₂ : WellFormed dag₂ := ⟨trivial, ⟨trivial, hwf⟩⟩
    have hnvd₂ : NoVarDiv dag₂ := ⟨trivial, ⟨trivial, hnvd⟩⟩
    have hz_lt₂ : zWire < dag₂.length := by simp [dag₂, dag₁, zWire]
    have hone_lt₂ : oneWire < dag₂.length := by simp [dag₂, oneWire]
    have hz_dep₂ : depthWire dag₂ zWire = 0 := by
      rw [depthWire_cons_of_lt _ _ (by simp [dag₁, zWire]), depthWire_cons_self, depthGate]
    have hone_dep₂ : depthWire dag₂ oneWire = 0 := by
      rw [depthWire_cons_self, depthGate]
    have hz_ev₂ : evalWire dag₂ (matEnv A) zWire = 0 := by
      rw [evalWire_cons_of_lt _ _ _ (by simp [dag₁, zWire]), evalWire_cons_self, evalGate]
    have hone_ev₂ : evalWire dag₂ (matEnv A) oneWire = 1 := by
      rw [evalWire_cons_self, evalGate]
    let D_core := 3 * (log2Ceil (n + 1)) ^ 2 + 4 * log2Ceil (n + 1) + 2
    -- Determinant wire step
    rcases hdet_step : (if (n + 1) % 2 = 0 then (cnWire, dag₂)
      else (dag₂.length, ArithGate.sub zWire cnWire :: dag₂)) with ⟨detWire, dag₃⟩
    have hdet_spec : Extends dag₂ dag₃ ∧ WellFormed dag₃ ∧ NoVarDiv dag₃ ∧
        detWire < dag₃.length ∧ depthWire dag₃ detWire ≤ D_core + 1 ∧
        dag₃.length ≤ dag₂.length + 1 ∧
        evalWire dag₃ (matEnv A) detWire = A.det := by
      by_cases hpar : (n + 1) % 2 = 0
      · simp only [hpar, ↓reduceIte, Prod.mk.injEq] at hdet_step
        rcases hdet_step with ⟨rfl, rfl⟩
        have heven : Even (n + 1) := Nat.even_iff.mpr hpar
        have hlt_cn := (hc_bd ⟨n, Nat.lt_succ_self n⟩).1
        refine ⟨Extends.refl dag₂, hwf₂, hnvd₂, lt_of_lt_of_le hlt_cn hex₀₂.length_le, ?_,
          by omega, ?_⟩
        · rw [depthWire_extends hex₀₂ hlt_cn]
          have hcd_cn :
              depthWire core.dag
                ((buildCsankyCore (K := K) (n + 1)).coeffWires ⟨n, Nat.lt_succ_self n⟩) ≤ D_core :=
            (hc_bd ⟨n, Nat.lt_succ_self n⟩).2
          omega
        · rw [evalWire_extends hex₀₂ hlt_cn]
          have h := congrFun hc_ev ⟨n, Nat.lt_succ_self n⟩
          simp only [charCoeffVec] at h
          rw [h, det_eq_sign_charCoeff, heven.neg_one_pow, one_mul]
      · simp only [hpar, ↓reduceIte, Prod.mk.injEq] at hdet_step
        rcases hdet_step with ⟨rfl, rfl⟩
        have hodd : Odd (n + 1) := Nat.odd_iff.mpr (by omega)
        have hlt_cn := (hc_bd ⟨n, Nat.lt_succ_self n⟩).1
        have hlt_cn₂ : cnWire < dag₂.length := lt_of_lt_of_le hlt_cn hex₀₂.length_le
        refine ⟨Extends.cons _ dag₂, ⟨⟨hz_lt₂, hlt_cn₂⟩, hwf₂⟩, ⟨trivial, hnvd₂⟩,
          by simp, ?_, by simp, ?_⟩
        · rw [depthWire_cons_self, depthGate, hz_dep₂, depthWire_extends hex₀₂ hlt_cn]
          have hcd_cn :
              depthWire core.dag
                ((buildCsankyCore (K := K) (n + 1)).coeffWires ⟨n, Nat.lt_succ_self n⟩) ≤ D_core :=
            (hc_bd ⟨n, Nat.lt_succ_self n⟩).2
          omega
        · rw [evalWire_cons_self, evalGate, hz_ev₂, evalWire_extends hex₀₂ hlt_cn]
          have h := congrFun hc_ev ⟨n, Nat.lt_succ_self n⟩
          simp only [charCoeffVec] at h
          rw [h, zero_sub, det_eq_sign_charCoeff, hodd.neg_one_pow, neg_one_mul]
    obtain ⟨hex₂₃, hwf₃, hnvd₃, hdet_lt₃, hdet_dep₃, hsz₃, hdet_ev₃⟩ := hdet_spec
    have hex₀₃ : Extends core.dag dag₃ := hex₀₂.trans hex₂₃
    -- Prepare cAll and powEntry on dag₃
    let cAll : Fin (n + 1) → ℕ := fun r =>
      if hr : r.val = 0 then oneWire else core.coeffWires ⟨r.val - 1, by omega⟩
    let powEntry : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ := fun k i j =>
      if hk : k.val = 0 then (if i = j then oneWire else zWire)
      else core.powWires ⟨k.val - 1, by omega⟩ i j
    have hcAll_bd : ∀ r : Fin (n + 1),
        cAll r < dag₃.length ∧ depthWire dag₃ (cAll r) ≤ D_core ∧
        evalWire dag₃ (matEnv A) (cAll r) = charCoeff A r.val := by
      intro r
      dsimp only [cAll]
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceDIte]
        refine ⟨lt_of_lt_of_le hone_lt₂ hex₂₃.length_le, ?_, ?_⟩
        · rw [depthWire_extends hex₂₃ hone_lt₂, hone_dep₂]; omega
        · rw [evalWire_extends hex₂₃ hone_lt₂, hone_ev₂, charCoeff_zero]
      · simp only [hr, ↓reduceDIte]
        have hlt := (hc_bd ⟨r.val - 1, by omega⟩).1
        refine ⟨lt_of_lt_of_le hlt hex₀₃.length_le, ?_, ?_⟩
        · rw [depthWire_extends hex₀₃ hlt]
          exact (hc_bd ⟨r.val - 1, by omega⟩).2
        · rw [evalWire_extends hex₀₃ hlt]
          have h := congrFun hc_ev ⟨r.val - 1, by omega⟩
          simp only [charCoeffVec] at h
          rw [h]
          congr 1
          omega
    have hpowE_bd : ∀ (k i j : Fin (n + 1)),
        powEntry k i j < dag₃.length ∧ depthWire dag₃ (powEntry k i j) ≤ D_core ∧
        evalWire dag₃ (matEnv A) (powEntry k i j) = (A ^ k.val) i j := by
      intro k i j
      dsimp only [powEntry]
      by_cases hk : k.val = 0
      · simp only [hk, ↓reduceDIte, pow_zero]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Matrix.one_apply_eq]
          refine ⟨lt_of_lt_of_le hone_lt₂ hex₂₃.length_le, ?_, ?_⟩
          · rw [depthWire_extends hex₂₃ hone_lt₂, hone_dep₂]; omega
          · rw [evalWire_extends hex₂₃ hone_lt₂, hone_ev₂]
        · simp only [hij, ↓reduceIte, Matrix.one_apply_ne hij]
          refine ⟨lt_of_lt_of_le hz_lt₂ hex₂₃.length_le, ?_, ?_⟩
          · rw [depthWire_extends hex₂₃ hz_lt₂, hz_dep₂]; omega
          · rw [evalWire_extends hex₂₃ hz_lt₂, hz_ev₂]
      · simp only [hk, ↓reduceDIte]
        have hlt := (hpow_bd ⟨k.val - 1, by omega⟩ i j).1
        refine ⟨lt_of_lt_of_le hlt hex₀₃.length_le, ?_, ?_⟩
        · rw [depthWire_extends hex₀₃ hlt]
          have hd := (hpow_bd ⟨k.val - 1, by omega⟩ i j).2
          dsimp only [D_core]
          nlinarith
        · rw [evalWire_extends hex₀₃ hlt]
          have he := congrFun (congrFun (hpow_ev ⟨k.val - 1, by omega⟩) i) j
          simp only [evalMat, Matrix.of_apply] at he
          rw [he]
          have hsub : k.val - 1 + 1 = k.val := by omega
          rw [hsub]
    -- Build faddeevCoeff A n via nested buildFin + parDot
    have hfad := buildFin_spec (n + 1) ((n + 1) * (2 * (n + 1) + 1))
      (fun i d =>
        buildFin (n + 1)
          (fun j d' =>
            parDot (n + 1) cAll (fun r => powEntry ⟨n - r.val, by omega⟩ i j) d')
          d)
      (fun i row d => ∀ j : Fin (n + 1),
        row j < d.length ∧ depthWire d (row j) ≤ D_core + 1 + log2Ceil (n + 1) ∧
        evalWire d (matEnv A) (row j) = faddeevCoeff A n i j)
      dag₃ hwf₃ hnvd₃
      (fun i row d₁ d₂ hex hrow j =>
        ⟨lt_of_lt_of_le (hrow j).1 hex.length_le,
          by rw [depthWire_extends hex (hrow j).1]; exact (hrow j).2.1,
          by rw [evalWire_extends hex (hrow j).1]; exact (hrow j).2.2⟩)
      (fun i d hexd hwd hnd => by
        have hinner := buildFin_spec (n + 1) (2 * (n + 1) + 1)
          (fun j d' =>
            parDot (n + 1) cAll (fun r => powEntry ⟨n - r.val, by omega⟩ i j) d')
          (fun j w d' => w < d'.length ∧ depthWire d' w ≤ D_core + 1 + log2Ceil (n + 1) ∧
            evalWire d' (matEnv A) w = faddeevCoeff A n i j)
          d hwd hnd
          (fun j w d₁ d₂ hex ⟨hlt, hdep, hev'⟩ =>
            ⟨lt_of_lt_of_le hlt hex.length_le,
              by rwa [depthWire_extends hex hlt], by rwa [evalWire_extends hex hlt]⟩)
          (fun j d' hexd' hwd' hnd' => by
            have hex_d3 : Extends dag₃ d' := hexd.trans hexd'
            have hdot := parDot_spec (n + 1) cAll (fun r => powEntry ⟨n - r.val, by omega⟩ i j)
              d' (matEnv A) D_core hwd' hnd'
              (fun r => ⟨lt_of_lt_of_le (hcAll_bd r).1 hex_d3.length_le,
                by rw [depthWire_extends hex_d3 (hcAll_bd r).1]; exact (hcAll_bd r).2.1⟩)
              (fun r => ⟨lt_of_lt_of_le (hpowE_bd ⟨n - r.val, by omega⟩ i j).1 hex_d3.length_le,
                by rw [depthWire_extends hex_d3 (hpowE_bd ⟨n - r.val, by omega⟩ i j).1]
                   exact (hpowE_bd ⟨n - r.val, by omega⟩ i j).2.1⟩)
            obtain ⟨hex'', hwf'', hnvd'', hlt'', hdep'', hsz'', hev''⟩ := hdot
            refine ⟨hex'', hwf'', hnvd'', by omega, hlt'', hdep'', ?_⟩
            rw [hev'', faddeevCoeff, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range
              (fun r => (charCoeff A r • A ^ (n - r)) i j)]
            apply Finset.sum_congr rfl
            intro r _
            rw [evalWire_extends hex_d3 (hcAll_bd r).1, (hcAll_bd r).2.2,
              evalWire_extends hex_d3 (hpowE_bd ⟨n - r.val, by omega⟩ i j).1,
              (hpowE_bd ⟨n - r.val, by omega⟩ i j).2.2, Matrix.smul_apply, smul_eq_mul])
        exact hinner)
    rcases hr4 : buildFin (n + 1)
      (fun i d =>
        buildFin (n + 1)
          (fun j d' =>
            parDot (n + 1) cAll (fun r => powEntry ⟨n - r.val, by omega⟩ i j) d')
          d)
      dag₃ with ⟨fadW, dag₄⟩
    rw [hr4] at hfad
    dsimp only at hfad
    obtain ⟨hex₃₄, hwf₄, hnvd₄, hsz₄, hfad_rows⟩ := hfad
    have hfad_ev : evalMat dag₄ (matEnv A) fadW = faddeevCoeff A n := by
      ext i j; exact (hfad_rows i j).2.2
    -- Sign adjustment (-1)^n
    rcases hr5 : (if n % 2 = 0 then (fadW, dag₄) else parMatNeg (n + 1) (n + 1) fadW dag₄)
      with ⟨adjW, dag₅⟩
    have hadj_spec : Extends dag₄ dag₅ ∧ WellFormed dag₅ ∧ NoVarDiv dag₅ ∧
        (∀ i j, adjW i j < dag₅.length ∧ depthWire dag₅ (adjW i j) ≤ D_core + 2 + log2Ceil (n + 1)) ∧
        dag₅.length ≤ dag₄.length + (n + 1) * (n + 1) + 1 ∧
        evalMat dag₅ (matEnv A) adjW = Matrix.adjugate A := by
      by_cases hpar : n % 2 = 0
      · simp only [hpar, ↓reduceIte, Prod.mk.injEq] at hr5
        rcases hr5 with ⟨rfl, rfl⟩
        have heven : Even n := Nat.even_iff.mpr hpar
        refine ⟨Extends.refl dag₄, hwf₄, hnvd₄,
          fun i j => ⟨(hfad_rows i j).1, by have := (hfad_rows i j).2.1; omega⟩,
          by omega, ?_⟩
        rw [hfad_ev]
        have hfa := faddeev_adjugate_eq (Nat.succ_pos n) A
        change (-1 : K) ^ n • faddeevCoeff A n = Matrix.adjugate A at hfa
        rw [heven.neg_one_pow, one_smul] at hfa
        exact hfa
      · simp only [hpar, ↓reduceIte] at hr5
        have hodd : Odd n := Nat.odd_iff.mpr (by omega)
        have hneg := parMatNeg_spec (n + 1) (n + 1) fadW dag₄ (matEnv A)
          (D_core + 1 + log2Ceil (n + 1)) hwf₄ hnvd₄
          (fun i j => ⟨(hfad_rows i j).1, (hfad_rows i j).2.1⟩)
        rw [hr5] at hneg
        dsimp only at hneg
        obtain ⟨hex₄₅, hwf₅, hnvd₅, hbd₅, hsz₅, hev₅⟩ := hneg
        refine ⟨hex₄₅, hwf₅, hnvd₅, fun i j => ⟨(hbd₅ i j).1, by have := (hbd₅ i j).2; omega⟩,
          hsz₅, ?_⟩
        rw [hev₅, hfad_ev]
        have hfa := faddeev_adjugate_eq (Nat.succ_pos n) A
        change (-1 : K) ^ n • faddeevCoeff A n = Matrix.adjugate A at hfa
        rw [hodd.neg_one_pow, neg_one_smul] at hfa
        exact hfa
    obtain ⟨hex₄₅, hwf₅, hnvd₅, hadj_bd, hsz₅, hadj_ev⟩ := hadj_spec
    have hex₃₅ : Extends dag₃ dag₅ := hex₃₄.trans hex₄₅
    -- Match definition of buildCsankyDetAndAdjugate
    have hdef : buildCsankyDetAndAdjugate (K := K) (n + 1) = ((detWire, adjW), dag₅) := by
      unfold buildCsankyDetAndAdjugate
      dsimp only
      rw [hdet_step]
      dsimp only
      rw [hr4]
      dsimp only
      rw [hr5]
    rw [hdef]
    dsimp only
    refine ⟨hwf₅, hnvd₅, lt_of_lt_of_le hdet_lt₃ hex₃₅.length_le, ?_, ?_, ?_, ?_, hadj_ev⟩
    · rw [depthWire_extends hex₃₅ hdet_lt₃]
      exact hdet_dep₃
    · rw [evalWire_extends hex₃₅ hdet_lt₃, hdet_ev₃]
    · intro i j
      refine ⟨(hadj_bd i j).1, ?_⟩
      have hd := (hadj_bd i j).2
      dsimp only [D_core] at hd
      omega
    · have hlen₂ : dag₂.length = core.dag.length + 2 := rfl
      have hsz' : core.dag.length ≤ 14 * (n + 1) ^ 4 + 2 := hsz
      have hpoly :
          14 * (n + 1) ^ 4 + 2 + 2 + 1 + (n + 1) * ((n + 1) * (2 * (n + 1) + 1)) +
            (n + 1) * (n + 1) + 1 ≤ 18 * (n + 1) ^ 4 + 10 := by
        have h1 : 1 ≤ n + 1 := Nat.succ_pos n
        have h2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := sq (n + 1)
        have h3 : (n + 1) ^ 3 = (n + 1) ^ 2 * (n + 1) := pow_succ (n + 1) 2
        have h4 : (n + 1) ^ 4 = (n + 1) ^ 3 * (n + 1) := pow_succ (n + 1) 3
        have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by nlinarith
        have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by nlinarith
        nlinarith
      omega

/-- **Csanky (1975) Adjugate Circuit (`NC²`, Division-Free in `det A`):**
computes `Matrix.adjugate A = (-1)^{n-1} (A^{n-1} + c_1 A^{n-2} + ⋯ + c_{n-1} I)` with zero
variable-denominator division (`NoVarDiv`). -/
def csankyAdjugateCircuit {K : Type} [Field K] (n : ℕ) : MatCircuit K n n :=
  let res := buildCsankyDetAndAdjugate (K := K) n
  ⟨res.2, res.1.2⟩

/-- **Flagship Theorem 2c (`Adjugate ∈ NC²`, Division-Free in `det A`):**
Over any characteristic-zero field `K`, `csankyAdjugateCircuit n` is well-formed, uses no
variable-denominator division (`NoVarDiv`), computes exact `Matrix.adjugate A` (hence
`A * eval = A.det • 1` and `eval * A = A.det • 1`), has depth
`≤ 3 * (log2Ceil n)² + 5 * log2Ceil n + 4 ≤ 12 * (log2Ceil n + 1)²`, and size `≤ 18 * n⁴ + 10`. -/
theorem csankyAdjugateCircuit_spec {K : Type} [Field K] [CharZero K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    let C := csankyAdjugateCircuit (K := K) n
    WellFormed C.dag ∧ NoVarDiv C.dag ∧
      C.eval (matEnv A) = Matrix.adjugate A ∧
      A * C.eval (matEnv A) = A.det • 1 ∧
      C.eval (matEnv A) * A = A.det • 1 ∧
      C.depth ≤ 3 * (log2Ceil n) ^ 2 + 5 * log2Ceil n + 4 ∧
      C.depth ≤ 12 * (log2Ceil n + 1) ^ 2 ∧
      C.size ≤ 18 * n ^ 4 + 10 := by
  have hs := buildCsankyDetAndAdjugate_spec (K := K) n A
  obtain ⟨hwf, hnvd, _, _, _, hadj_bd, hsz, hadj_ev⟩ := hs
  have hdep : (csankyAdjugateCircuit (K := K) n).depth ≤
      3 * (log2Ceil n) ^ 2 + 5 * log2Ceil n + 4 := by
    apply Finset.sup_le
    intro p _
    exact (hadj_bd p.1 p.2).2
  refine ⟨hwf, hnvd, hadj_ev, ?_, ?_, hdep, by nlinarith, hsz⟩
  · change A * evalMat (buildCsankyDetAndAdjugate (K := K) n).2 (matEnv A)
        (buildCsankyDetAndAdjugate (K := K) n).1.2 = A.det • 1
    rw [hadj_ev, Matrix.mul_adjugate]
  · change evalMat (buildCsankyDetAndAdjugate (K := K) n).2 (matEnv A)
        (buildCsankyDetAndAdjugate (K := K) n).1.2 * A = A.det • 1
    rw [hadj_ev, Matrix.adjugate_mul]

/-- **Csanky (1975) `MatInv` Circuit (`NC²`):**
extends `buildCsankyDetAndAdjugate n` by a single parallel depth-1 layer of `n²` `.div` gates
computing `(adj A)_{i, j} / det A = A⁻¹_{i, j}` whenever `A.det ≠ 0`. -/
def csankyInvCircuit {K : Type} [Field K] (n : ℕ) : MatCircuit K n n :=
  let ((detWire, adjW), dag₀) := buildCsankyDetAndAdjugate (K := K) n
  let (invW, dag₁) :=
    buildFin n
      (fun i d =>
        buildFin n (fun j d' => (d'.length, ArithGate.div (adjW i j) detWire :: d')) d)
      dag₀
  ⟨dag₁, invW⟩

/-- **Flagship Theorem 2d (`MatInv ∈ NC²`):**
Over any characteristic-zero field `K`, `csankyInvCircuit n` is well-formed, has depth
`≤ 3 * (log2Ceil n)² + 5 * log2Ceil n + 5 ≤ 13 * (log2Ceil n + 1)²`, size `≤ 19 * n⁴ + 10`,
and for every invertible `A` (`A.det ≠ 0`) computes exact `A⁻¹` with `A * eval = 1` and
`eval * A = 1`. -/
theorem csankyInvCircuit_spec {K : Type} [Field K] [CharZero K] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0) :
    let C := csankyInvCircuit (K := K) n
    WellFormed C.dag ∧
      C.eval (matEnv A) = A⁻¹ ∧
      A * C.eval (matEnv A) = 1 ∧
      C.eval (matEnv A) * A = 1 ∧
      C.depth ≤ 3 * (log2Ceil n) ^ 2 + 5 * log2Ceil n + 5 ∧
      C.depth ≤ 13 * (log2Ceil n + 1) ^ 2 ∧
      C.size ≤ 19 * n ^ 4 + 10 := by
  have hs := buildCsankyDetAndAdjugate_spec (K := K) n A
  rcases hbase : buildCsankyDetAndAdjugate (K := K) n with ⟨⟨detWire, adjW⟩, dag₀⟩
  rw [hbase] at hs
  dsimp only at hs
  obtain ⟨hwf₀, _, hdet_lt, hdet_dep, hdet_ev, hadj_bd, hsz₀, hadj_ev⟩ := hs
  let D_adj := 3 * (log2Ceil n) ^ 2 + 5 * log2Ceil n + 4
  -- Build the single depth-1 division layer manually via nested induction on `buildFin`
  -- Note: `buildFin` only requires `WellFormed` if we prove the division-layer lemma directly.
  have hlayer : ∀ (m : ℕ) (f : Fin m → Fin n) (d : ArithDAG K),
      Extends dag₀ d → WellFormed d →
      let r := buildFin m
        (fun i d' =>
          buildFin n (fun j d'' => (d''.length, ArithGate.div (adjW (f i) j) detWire :: d'')) d')
        d
      Extends d r.2 ∧ WellFormed r.2 ∧ r.2.length ≤ d.length + m * n ∧
        ∀ (i : Fin m) (j : Fin n),
          r.1 i j < r.2.length ∧ depthWire r.2 (r.1 i j) ≤ D_adj + 1 ∧
          evalWire r.2 (matEnv A) (r.1 i j) = (Matrix.adjugate A (f i) j) / A.det := by
    intro m
    induction m with
    | zero =>
      intro f d _ hwd
      exact ⟨Extends.refl d, hwd, by simp [buildFin], fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro f d hexd hwd
      have hprev := ih (fun i => f i.castSucc) d hexd hwd
      rcases hr₁ : buildFin m
        (fun i d' =>
          buildFin n (fun j d'' =>
            (d''.length, ArithGate.div (adjW (f i.castSucc) j) detWire :: d'')) d')
        d with ⟨prev, d₁⟩
      rw [hr₁] at hprev
      dsimp only at hprev
      obtain ⟨hex₁, hwf₁, hsz₁, hP₁⟩ := hprev
      -- Inner row for `Fin.last m`
      have hrow : ∀ (k : ℕ) (g : Fin k → Fin n) (d' : ArithDAG K),
          Extends dag₀ d' → WellFormed d' →
          let r := buildFin k
            (fun j d'' => (d''.length, ArithGate.div (adjW (f (Fin.last m)) (g j)) detWire :: d''))
            d'
          Extends d' r.2 ∧ WellFormed r.2 ∧ r.2.length ≤ d'.length + k ∧
            ∀ j : Fin k,
              r.1 j < r.2.length ∧ depthWire r.2 (r.1 j) ≤ D_adj + 1 ∧
              evalWire r.2 (matEnv A) (r.1 j) = (Matrix.adjugate A (f (Fin.last m)) (g j)) / A.det := by
        intro k
        induction k with
        | zero =>
          intro g d' _ hwd'
          exact ⟨Extends.refl d', hwd', by simp [buildFin], fun j => Fin.elim0 j⟩
        | succ k ihk =>
          intro g d' hexd' hwd'
          have hpk := ihk (fun j => g j.castSucc) d' hexd' hwd'
          rcases hrk : buildFin k
            (fun j d'' =>
              (d''.length,
                ArithGate.div (adjW (f (Fin.last m)) (g j.castSucc)) detWire :: d''))
            d' with ⟨pk, dk⟩
          rw [hrk] at hpk
          dsimp only at hpk
          obtain ⟨hexk, hwfk, hszk, hPk⟩ := hpk
          have hex_all := hexd'.trans hexk
          have ha_lt := (hadj_bd (f (Fin.last m)) (g (Fin.last k))).1
          have hwf_next : WellFormed (ArithGate.div (adjW (f (Fin.last m)) (g (Fin.last k))) detWire :: dk) :=
            ⟨⟨lt_of_lt_of_le ha_lt hex_all.length_le, lt_of_lt_of_le hdet_lt hex_all.length_le⟩, hwfk⟩
          have hex_step : Extends dk (ArithGate.div (adjW (f (Fin.last m)) (g (Fin.last k))) detWire :: dk) :=
            Extends.cons _ dk
          dsimp only [buildFin]
          rw [hrk]
          dsimp only
          refine ⟨hexk.trans hex_step, hwf_next, by simp only [List.length_cons]; omega, ?_⟩
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last]
            refine ⟨by simp, ?_, ?_⟩
            · rw [depthWire_cons_self, depthGate,
                depthWire_extends hex_all ha_lt, depthWire_extends hex_all hdet_lt]
              have := (hadj_bd (f (Fin.last m)) (g (Fin.last k))).2
              omega
            · rw [evalWire_cons_self, evalGate,
                evalWire_extends hex_all ha_lt, evalWire_extends hex_all hdet_lt, hdet_ev]
              have ha := congrFun (congrFun hadj_ev (f (Fin.last m))) (g (Fin.last k))
              simpa [evalMat, Matrix.of_apply] using congrArg (· / A.det) ha
          · intro j'
            simp only [Fin.snoc_castSucc]
            have h0 := hPk j'
            exact ⟨lt_of_lt_of_le h0.1 hex_step.length_le,
              by rw [depthWire_extends hex_step h0.1]; exact h0.2.1,
              by rw [evalWire_extends hex_step h0.1]; exact h0.2.2⟩
      have hr_last := hrow n (fun j => j) d₁ (hexd.trans hex₁) hwf₁
      rcases hr₂ : buildFin n
        (fun j d'' => (d''.length, ArithGate.div (adjW (f (Fin.last m)) j) detWire :: d''))
        d₁ with ⟨lastRow, d₂⟩
      rw [hr₂] at hr_last
      dsimp only at hr_last
      obtain ⟨hex₂, hwf₂, hsz₂, hP₂⟩ := hr_last
      dsimp only [buildFin]
      rw [hr₁]
      dsimp only
      rw [hr₂]
      dsimp only
      refine ⟨hex₁.trans hex₂, hwf₂, ?_, ?_⟩
      · calc d₂.length ≤ d₁.length + n := hsz₂
          _ ≤ d.length + m * n + n := by omega
          _ = d.length + (m + 1) * n := by ring
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · simpa [Fin.snoc_last] using hP₂ j
        · intro i'
          simp only [Fin.snoc_castSucc]
          have h0 := hP₁ i' j
          exact ⟨lt_of_lt_of_le h0.1 hex₂.length_le,
            by rw [depthWire_extends hex₂ h0.1]; exact h0.2.1,
            by rw [evalWire_extends hex₂ h0.1]; exact h0.2.2⟩
  have hfin := hlayer n (fun i => i) dag₀ (Extends.refl dag₀) hwf₀
  rcases hr_fin : buildFin n
    (fun i d' => buildFin n (fun j d'' => (d''.length, ArithGate.div (adjW i j) detWire :: d'')) d')
    dag₀ with ⟨invW, dag₁⟩
  rw [hr_fin] at hfin
  dsimp only at hfin
  obtain ⟨_, hwf₁, hsz₁, hP₁⟩ := hfin
  have hC_eq : csankyInvCircuit (K := K) n = ⟨dag₁, invW⟩ := by
    unfold csankyInvCircuit
    rw [hbase]
    dsimp only
    rw [hr_fin]
  rw [hC_eq]
  dsimp only
  have hev_inv : evalMat dag₁ (matEnv A) invW = A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    ext i j
    have h0 := (hP₁ i j).2.2
    simp only [evalMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h0 ⊢
    rw [h0, div_eq_inv_mul]
  have hmul_r : A * evalMat dag₁ (matEnv A) invW = 1 := by
    rw [hev_inv]
    exact Matrix.mul_nonsing_inv A (Ne.isUnit hdet)
  have hmul_l : evalMat dag₁ (matEnv A) invW * A = 1 := by
    rw [hev_inv]
    exact Matrix.nonsing_inv_mul A (Ne.isUnit hdet)
  have hdep : (⟨dag₁, invW⟩ : MatCircuit K n n).depth ≤
      3 * (log2Ceil n) ^ 2 + 5 * log2Ceil n + 5 := by
    apply Finset.sup_le
    intro p _
    exact (hP₁ p.1 p.2).2.1
  have hpoly : 18 * n ^ 4 + 10 + n * n ≤ 19 * n ^ 4 + 10 := by
    cases n with
    | zero => norm_num
    | succ m =>
      have : (m + 1) * (m + 1) ≤ (m + 1) ^ 4 := by nlinarith
      omega
  refine ⟨hwf₁, hev_inv, hmul_r, hmul_l, hdep, by nlinarith, ?_⟩
  change dag₁.length ≤ 19 * n ^ 4 + 10
  omega

/-! ## Section 4: Flagship Theorem 3a — Characteristic-`p` Breakdown Sharpness -/

/-- The `2 × 2` swap matrix over `ZMod 2`. -/
def swapMat2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![(0 : ZMod 2), 1; 1, 0]

/-- `swapMat2` is an involution (`swapMat2 ^ 2 = 1`). -/
theorem swapMat2_sq : swapMat2 ^ 2 = 1 := by
  rw [sq]
  decide

/-- Every power of `swapMat2` over `ZMod 2` has trace `0`. -/
theorem powerTrace_swapMat2 (k : ℕ) : powerTrace swapMat2 k = 0 := by
  unfold powerTrace
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, pow_mul, swapMat2_sq, one_pow]
    decide
  · rw [pow_succ, pow_mul, swapMat2_sq, one_pow, one_mul]
    decide

/-- **Flagship Theorem 3a-i (Characteristic-2 Information-Theoretic Impossibility):**
Over `ZMod 2`, `0` (`det = 0`) and `swapMat2` (`det = 1`) have identical zero power traces for
ALL `k : ℕ` (including `k = 0`). Hence NO function `f : (ℕ → ZMod 2) → ZMod 2` reading only
power traces can compute `Matrix.det` over `ZMod 2`. -/
theorem csanky_char_2_sharpness :
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0 ∧
    swapMat2.det = 1 ∧
    (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ swapMat2.det ∧
    (∀ k : ℕ, powerTrace (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) k = powerTrace swapMat2 k) ∧
    (¬ ∃ f : (ℕ → ZMod 2) → ZMod 2,
      ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), f (powerTrace A) = A.det) := by
  have hdet0 : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 0 := by decide
  have hdet1 : swapMat2.det = 1 := by decide
  have hne : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ swapMat2.det := by
    rw [hdet0, hdet1]
    decide
  have htr : ∀ k : ℕ, powerTrace (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) k = powerTrace swapMat2 k := by
    intro k
    rw [powerTrace_swapMat2 k]
    cases k with
    | zero =>
      simp [powerTrace_zero]
      decide
    | succ k' =>
      simp [powerTrace, zero_pow (Nat.succ_ne_zero k')]
  refine ⟨hdet0, hdet1, hne, htr, ?_⟩
  rintro ⟨f, hf⟩
  have hfun : powerTrace (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = powerTrace swapMat2 := funext htr
  have h1 := hf (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))
  have h2 := hf swapMat2
  rw [hfun, h2] at h1
  exact hne h1.symm

/-- The `p × p` cyclic shift permutation matrix over `ZMod p`: entry `(i, j)` is `1` iff
`j.val = (i.val + 1) % p`. -/
def cyclicShiftMatrix (p : ℕ) : Matrix (Fin p) (Fin p) (ZMod p) :=
  Matrix.of fun i j => if j.val = (i.val + 1) % p then 1 else 0

/-- Exact entry formula for powers of `cyclicShiftMatrix p`: `(C^k)_{i, j} = 1` iff
`j.val = (i.val + k) % p`. -/
theorem cyclicShiftMatrix_pow (p : ℕ) (hp : 1 ≤ p) :
    ∀ (k : ℕ) (i j : Fin p),
      (cyclicShiftMatrix p ^ k) i j = if j.val = (i.val + k) % p then 1 else 0
  | 0, i, j => by
    simp only [pow_zero, add_zero, Nat.mod_eq_of_lt i.isLt, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hne]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    let m : Fin p := ⟨(i.val + k) % p, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single m]
    · rw [cyclicShiftMatrix_pow p hp k i m]
      simp only [m, ↓reduceIte, one_mul, cyclicShiftMatrix, Matrix.of_apply]
      have hmod : ((i.val + k) % p + 1) % p = (i.val + (k + 1)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hmod]
    · intro l _ hne
      rw [cyclicShiftMatrix_pow p hp k i l]
      have hval : l.val ≠ (i.val + k) % p := fun h => hne (Fin.ext h)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ m) hnot

/-- `cyclicShiftMatrix p` is invertible (`(cyclicShiftMatrix p) ^ p = 1`). -/
theorem cyclicShiftMatrix_pow_self (p : ℕ) (hp : 1 ≤ p) :
    cyclicShiftMatrix p ^ p = 1 := by
  ext i j
  rw [cyclicShiftMatrix_pow p hp p i j, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
    simp [hij, hne]

/-- Every power trace of `cyclicShiftMatrix p` over `ZMod p` vanishes identically for all `k : ℕ`. -/
theorem powerTrace_cyclicShiftMatrix (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    powerTrace (cyclicShiftMatrix p) k = 0 := by
  have hp1 : 1 ≤ p := by omega
  unfold powerTrace
  rw [Matrix.trace]
  by_cases hdvd : p ∣ k
  · have hsum : ∑ i : Fin p, (cyclicShiftMatrix p ^ k) i i = ∑ _ : Fin p, (1 : ZMod p) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [cyclicShiftMatrix_pow p hp1 k i i]
      rcases hdvd with ⟨q, rfl⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
      simp
    simp only [Matrix.diag_apply, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ZMod.natCast_self]
  · apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply, cyclicShiftMatrix_pow p hp1 k i i]
    have hne : i.val ≠ (i.val + k) % p := by
      intro heq
      have hkm : k % p = 0 := by
        have h1 : (i.val + k) % p = (i.val + k % p) % p := by
          rw [Nat.add_mod, Nat.add_mod i.val (k % p), Nat.mod_mod]
        rw [h1] at heq
        have hlt1 : i.val < p := i.isLt
        have hlt2 : k % p < p := Nat.mod_lt k (by omega)
        by_cases hsum_lt : i.val + k % p < p
        · rw [Nat.mod_eq_of_lt hsum_lt] at heq
          omega
        · have hsub : (i.val + k % p) % p = i.val + k % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at heq
          omega
      exact hdvd (Nat.dvd_of_mod_eq_zero hkm)
    simp [hne]

/-- **Flagship Theorem 3a-ii (General Positive-Characteristic Breakdown Sharpness):**
For every `p ≥ 2`, over `ZMod p`, the zero matrix (`det = 0`) and `cyclicShiftMatrix p`
(`det ≠ 0`) have identical zero power traces for ALL `k : ℕ`. Hence NO function of power traces
can compute `Matrix.det` over `ZMod p` for any `p ≥ 2`. -/
theorem csanky_char_p_sharpness (p : ℕ) (hp : 2 ≤ p) :
    (0 : Matrix (Fin p) (Fin p) (ZMod p)).det = 0 ∧
    (cyclicShiftMatrix p).det ≠ 0 ∧
    (∀ k : ℕ, powerTrace (0 : Matrix (Fin p) (Fin p) (ZMod p)) k =
      powerTrace (cyclicShiftMatrix p) k) ∧
    (¬ ∃ f : (ℕ → ZMod p) → ZMod p,
      ∀ A : Matrix (Fin p) (Fin p) (ZMod p), f (powerTrace A) = A.det) := by
  have : NeZero p := ⟨by omega⟩
  have hdet0 : (0 : Matrix (Fin p) (Fin p) (ZMod p)).det = 0 := by
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    exact Matrix.det_zero
  have hdet_ne : (cyclicShiftMatrix p).det ≠ 0 := by
    intro h0
    have hpow := congrArg Matrix.det (cyclicShiftMatrix_pow_self p (by omega))
    rw [Matrix.det_pow, h0, zero_pow (by omega), Matrix.det_one] at hpow
    have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact zero_ne_one hpow
  have htr : ∀ k : ℕ, powerTrace (0 : Matrix (Fin p) (Fin p) (ZMod p)) k =
      powerTrace (cyclicShiftMatrix p) k := by
    intro k
    rw [powerTrace_cyclicShiftMatrix p hp k]
    cases k with
    | zero =>
      simp [powerTrace_zero]
    | succ k' =>
      simp [powerTrace, zero_pow (Nat.succ_ne_zero k')]
  refine ⟨hdet0, hdet_ne, htr, ?_⟩
  rintro ⟨f, hf⟩
  have hfun : powerTrace (0 : Matrix (Fin p) (Fin p) (ZMod p)) =
      powerTrace (cyclicShiftMatrix p) := funext htr
  have h1 := hf (0 : Matrix (Fin p) (Fin p) (ZMod p))
  have h2 := hf (cyclicShiftMatrix p)
  rw [hfun, h2] at h1
  exact hdet_ne (h1.trans hdet0)

/-! ## Section 5: Flagship Theorem 3b — Concrete Kernel-Checked `2 × 2` and `3 × 3` Witnesses over `ℚ` -/

/-- Concrete `2 × 2` rational witness matrix `!![2, 1; 3, 4]` with `det = 5` and
`charpoly = X² - 6X + 5`. -/
def witnessMat2 : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(2 : ℚ), 1; 3, 4]

/-- Concrete `3 × 3` rational witness matrix `!![2, 1, 0; 1, 3, 1; 0, 1, 2]` with `det = 8` and
`charpoly = X³ - 7X² + 14X - 8`. -/
def witnessMat3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![(2 : ℚ), 1, 0; 1, 3, 1; 0, 1, 2]

/-- Kernel-checked determinant `witnessMat2.det = 5`. -/
theorem witnessMat2_det : witnessMat2.det = 5 := by
  simp [witnessMat2, Matrix.det_fin_two]
  norm_num

/-- Kernel-checked evaluation of `csankyDetCircuit 2` on `witnessMat2` equals `5`. -/
theorem witnessMat2_det_eval :
    (csankyDetCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = 5 := by
  rw [(csankyDetCircuit_spec (K := ℚ) 2 witnessMat2).2.2.1]
  exact witnessMat2_det

/-- Kernel-checked verification of `csankyCharPolyCircuit 2` on `witnessMat2` via the unique
Newton–Leverrier linear system (`newtonMatrix witnessMat2 *ᵥ ![-6, 5] = -powerTraceVec witnessMat2`). -/
theorem witnessMat2_charPoly_eval :
    (csankyCharPolyCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = ![-6, 5] := by
  rw [(csankyCharPolyCircuit_spec (K := ℚ) 2 witnessMat2).2.2.1]
  have hsys : newtonMatrix witnessMat2 *ᵥ ![-6, 5] = -powerTraceVec witnessMat2 := by
    ext i
    fin_cases i <;>
      simp [newtonMatrix, powerTraceVec, powerTrace, witnessMat2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply, pow_succ] <;>
      norm_num
  exact ((csanky_newton_system_unique witnessMat2 ![-6, 5] hsys).1).symm

/-- Kernel-checked evaluation of `csankyAdjugateCircuit 2` on `witnessMat2` equals
`!![4, -1; -3, 2]`. -/
theorem witnessMat2_adjugate_eval :
    (csankyAdjugateCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = !![4, -1; -3, 2] := by
  rw [(csankyAdjugateCircuit_spec (K := ℚ) 2 witnessMat2).2.2.1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessMat2, Matrix.adjugate_fin_two]

/-- Kernel-checked evaluation of `csankyInvCircuit 2` on `witnessMat2` equals
`!![4 / 5, -1 / 5; -3 / 5, 2 / 5]`. -/
theorem witnessMat2_inv_eval :
    (csankyInvCircuit (K := ℚ) 2).eval (matEnv witnessMat2) =
      !![(4 / 5 : ℚ), -1 / 5; -3 / 5, 2 / 5] := by
  have hdet : witnessMat2.det ≠ 0 := by rw [witnessMat2_det]; norm_num
  rw [(csankyInvCircuit_spec (K := ℚ) 2 witnessMat2 hdet).2.1]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMat2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Kernel-checked determinant `witnessMat3.det = 8`. -/
theorem witnessMat3_det : witnessMat3.det = 8 := by
  simp [witnessMat3, Matrix.det_fin_three]
  norm_num

/-- Kernel-checked evaluation of `csankyDetCircuit 3` on `witnessMat3` equals `8`. -/
theorem witnessMat3_det_eval :
    (csankyDetCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = 8 := by
  rw [(csankyDetCircuit_spec (K := ℚ) 3 witnessMat3).2.2.1]
  exact witnessMat3_det

/-- Kernel-checked verification of `csankyCharPolyCircuit 3` on `witnessMat3` via the unique
Newton–Leverrier linear system (`newtonMatrix witnessMat3 *ᵥ ![-7, 14, -8] = -powerTraceVec witnessMat3`). -/
theorem witnessMat3_charPoly_eval :
    (csankyCharPolyCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = ![-7, 14, -8] := by
  rw [(csankyCharPolyCircuit_spec (K := ℚ) 3 witnessMat3).2.2.1]
  have hsys : newtonMatrix witnessMat3 *ᵥ ![-7, 14, -8] = -powerTraceVec witnessMat3 := by
    ext i
    fin_cases i <;>
      simp [newtonMatrix, powerTraceVec, powerTrace, witnessMat3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, pow_succ] <;>
      norm_num
  exact ((csanky_newton_system_unique witnessMat3 ![-7, 14, -8] hsys).1).symm

/-- Kernel-checked evaluation of `csankyInvCircuit 3` on `witnessMat3` and verification that
`witnessMat3 * eval = 1`. -/
theorem witnessMat3_mul_inv_eval :
    witnessMat3 * (csankyInvCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = 1 ∧
      (csankyInvCircuit (K := ℚ) 3).eval (matEnv witnessMat3) =
        !![(5 / 8 : ℚ), -1 / 4, 1 / 8; -1 / 4, 1 / 2, -1 / 4; 1 / 8, -1 / 4, 5 / 8] := by
  have hdet : witnessMat3.det ≠ 0 := by rw [witnessMat3_det]; norm_num
  have hs := csankyInvCircuit_spec (K := ℚ) 3 witnessMat3 hdet
  refine ⟨hs.2.2.1, ?_⟩
  rw [hs.2.1]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMat3, Matrix.mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- **Flagship Theorem 3b (Kernel-Checked Concrete Witnesses over `ℚ`):**
Packages kernel-checked verification of Csanky's `DET`, `CharPoly`, `Adjugate`, and `MatInv`
circuits on both `witnessMat2` (`2 × 2`, `det = 5`) and `witnessMat3` (`3 × 3`, `det = 8`),
together with exact algebraic agreement with `Matrix.det` and `A * A⁻¹ = 1`. -/
theorem csanky_concrete_witnesses_2x2_3x3 :
    (csankyDetCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = 5 ∧
    witnessMat2.det = 5 ∧
    (csankyCharPolyCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = ![-6, 5] ∧
    (csankyAdjugateCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = !![4, -1; -3, 2] ∧
    witnessMat2 * (csankyInvCircuit (K := ℚ) 2).eval (matEnv witnessMat2) = 1 ∧
    (csankyDetCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = 8 ∧
    witnessMat3.det = 8 ∧
    (csankyCharPolyCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = ![-7, 14, -8] ∧
    witnessMat3 * (csankyInvCircuit (K := ℚ) 3).eval (matEnv witnessMat3) = 1 := by
  have hdet2 : witnessMat2.det ≠ 0 := by rw [witnessMat2_det]; norm_num
  refine ⟨witnessMat2_det_eval, witnessMat2_det, witnessMat2_charPoly_eval,
    witnessMat2_adjugate_eval, (csankyInvCircuit_spec (K := ℚ) 2 witnessMat2 hdet2).2.2.1,
    witnessMat3_det_eval, witnessMat3_det, witnessMat3_charPoly_eval,
    witnessMat3_mul_inv_eval.1⟩

end PNP.Csanky75DetInvNC2AndSharpnessTheorem
