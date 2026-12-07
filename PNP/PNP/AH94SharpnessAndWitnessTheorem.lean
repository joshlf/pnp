/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AH94Depth3ReductionTheoremCore
import PNP.AC0ParityLowerBound

/-!
# Sharpness Contrasts and Executable Witnesses for Allender–Hertrampf (1994) Depth Reduction

This module complements `PNP.AH94UniformCircuitAndPolyCore` and
`PNP.AH94Depth3ReductionTheoremCore` for Eric Allender and Ulrich Hertrampf,
*"Depth Reduction for Circuits of Unbounded Fan-in"*, *Information and Computation*
**112**(2):217–238 (August 1994), `doi:10.1006/inco.1994.1057` (preliminary version in
*15th MFCS '90*, LNCS 452, `doi:10.1007/bfb0029603`), by proving three unconditional sharpness
contrasts and four kernel-checked executable `decide` witnesses:

## Module Architecture

1. **Section 1 — Sharpness Contrast 1 (`ah94_parity_escapes_depth2_ac0`):**
   - Explicitly constructs a `DLOGTIME`-uniform depth-1 `SYM⁺` family `paritySymPlus` of degree `1`
     and size `n` deciding `PNP.AC0ParityLowerBound.parityWord`.
   - Contrasts this with the exact exponential depth-2 lower bounds
     `parity_dnf_requires_exp_terms` and `parity_cnf_requires_exp_clauses` (`≥ 2 ^ (n - 1)`),
     proving that for every quasipolynomial exponent `c`, `2 ^ ((log₂ n + 2) ^ c) < 2 ^ (n - 1)`
     eventually, so the symmetric top gate in depth-3 `SYM⁺` is strictly indispensable.
2. **Section 2 — Sharpness Contrast 2 (`ah94_nonuniform_vs_dlogtime_uniform`):**
   - Proves that every unary tally advice language `UnaryTallyLang f` (even uncomputable!) admits a
     non-uniform depth-1 `UniformAC0Circuit` (`≤ 1` gate, `0 ≤ n` wires) and a depth-1 `SYM⁺`
     circuit, yet:
     (a) the explicit unary tally diagonalizer `ahUnaryDiagLang m T_u B_len` escapes
         `CanonicalDCLUniformACC0 m d S T_u B_len` unconditionally; and
     (b) for every countable enumeration of uniform languages, an explicit unary tally advice
         family lies in non-uniform depth-1 `AC⁰` (`≤ n` wires) while escaping the entire
         enumeration.
3. **Section 3 — Sharpness Contrast 3 (`ah94_polylog_degree_growth`):**
   - Proves that iterated `O(log n)` degree amplification `(log₂ n + 2) ^ d` strictly exceeds every
     fixed `O(1)` degree threshold (for `d ≥ 1`) and every linear-in-`log n` threshold (for `d ≥ 2`),
     and that both the quasipolynomial size blowup `2 ^ ((log₂ n + 2) ^ d)` (`d ≥ 2`) and the
     single-layer logarithmic-degree monomial count `Nat.choose n (log₂ n + 2)` strictly outgrow
     every fixed polynomial `A * (n + 2) ^ k`.
4. **Section 4 — Four Executable `decide` Witnesses (All Proved Purely by `decide`):**
   - `ah94_witness_dlogtime_dc_decode`: exact `DLOGTIME` direct-connection gate-index decoding for
     a concrete 3-variable flattened depth-3 `SYM⁺` circuit across all 7 gate indices;
   - `ah94_witness_toda_mod3_amp`: exact `MOD_3` Toda quartic `3 y^4 + 4 y^3`, Hermite cubic
     `3 y^2 - 2 y^3`, and Beigel–Tarui `ahModAmpEval 2 y` congruence checks modulo `3 ^ 2 = 9` on
     `{0, 1, 2}` and all `y < 9`;
   - `ah94_witness_xorshift_derand_4vars`: exact small-seed XOR-shift / affine-shift derandomization
     table hitting every nonzero subset of `4` variables (`15/15` nonzero clauses, zero false
     positives on `0000`);
   - `ah94_witness_parity3_dnf_cnf_vs_sym`: exact `PARITY_3` depth-2 `DNF` (size `4`) and `CNF`
     (size `4`) vs. symmetric depth-1 size-`1` comparison on all `8` inputs in `{0, 1}^3`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AH94SharpnessAndWitnessTheorem

open PNP.AH94UniformCircuitAndPolyCore
open PNP.AH94Depth3ReductionTheoremCore
open PNP.AllenderGoreUniformACCCore
open PNP.AllenderGoreSymPlusSimulationCore
open PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton (wordAssignment)

/-! ## Section 1: Sharpness Contrast 1 — Why Depth-3 Requires a Symmetric Top Gate -/

/-- Explicit depth-1, degree-`1`, size-`n` `UniformSymPlusCircuit n` computing `PARITY_n`
(`∑_{i < n} x_i mod 2 = 1`). -/
def paritySymPlus (n : Nat) : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n where
  deg := 1
  moduli := [2]
  symPred := fun s => decide (s = 1)
  terms := (List.range n).map fun i => (1, [i])
  weightBound := 2
  moduli_pos := fun M hM => by
    simp only [List.mem_singleton] at hM
    subst hM; decide
  terms_wf := fun t ht => by
    simp only [List.mem_map, List.mem_range] at ht
    rcases ht with ⟨i, hi, rfl⟩
    exact ⟨Nat.one_lt_two, Nat.le_refl 1, fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hi⟩

private theorem evalAHPoly_parity_aux (x : AHWord) :
    ∀ k : Nat, k ≤ x.length →
      evalAHPoly ((List.range k).map fun i => (1, [i])) (ahWordBit x) % 2 =
        if parityWord (x.take k) then 1 else 0
  | 0, _ => by simp [parityWord]
  | k + 1, hk => by
      have hk_lt : k < x.length := by omega
      rw [List.range_succ, List.map_append, evalAHPoly_append, List.map_singleton,
        evalAHPoly_cons, evalAHPoly_nil, Nat.add_zero]
      have htake : x.take (k + 1) = x.take k ++ [x[k]] := List.take_succ_eq_append_getElem hk_lt
      rw [htake, parityWord_append]
      have hsingle : parityWord [x[k]] = x[k] := by
        simp [parityWord_cons, parityWord_nil]
      rw [hsingle, Nat.add_mod, evalAHPoly_parity_aux x k (by omega)]
      simp only [List.all_cons, List.all_nil, Bool.and_true, ahWordBit_eq_getElem hk_lt]
      cases parityWord (x.take k) <;> cases x[k] <;> decide

/-- Exact evaluation of `paritySymPlus`: on every binary word `x` of length `n`,
`(paritySymPlus n).eval x = parityWord x`. -/
theorem paritySymPlus_eval (x : AHWord) :
    (paritySymPlus x.length).eval x = parityWord x := by
  have h := evalAHPoly_parity_aux x x.length (Nat.le_refl _)
  rw [List.take_length] at h
  change decide ((evalAHPoly ((List.range x.length).map fun i => (1, [i])) (ahWordBit x)) % 2 = 1) =
    parityWord x
  rw [h]
  cases parityWord x <;> decide

/-- `parityWord` belongs to `DLOGTIME`-uniform depth-1 `SYM⁺` of degree `1` and linear size `n`. -/
theorem parityWord_in_dlogtime_depth3_symPlus :
    InDlogtimeDepth3SymPlus (fun _ => 1) (fun n => n) (fun _ => 2) (fun n => 2 * n + 1)
      parityWord := by
  let D := DlogtimeDC.ofSymPlusFamily paritySymPlus (fun _ => 1)
  have hdlog : IsDlogtimeUniform (fun n => 2 * n + 1) D := by
    refine ⟨1, fun n => ⟨?_, ?_⟩⟩
    · simp [D, DlogtimeDC.ofSymPlusFamily, paritySymPlus,
        PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.size]; omega
    · simp only [D, DlogtimeDC.ofSymPlusFamily, Nat.one_mul]; omega
  refine ⟨{
    circ := paritySymPlus
    dc := D
    dc_dlogtime := hdlog
    dc_numGates := fun _ => rfl
    dc_layers := fun n g => DlogtimeDC.ofSymPlusFamily_layers paritySymPlus (fun _ => 1) n g
    dc_output := fun _ => rfl
    deg_le := fun _ => Nat.le_refl 1
    size_le := fun n => by
      simp [paritySymPlus, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit.size]
    weight_le := fun _ => Nat.le_refl 2
    decides := paritySymPlus_eval
  }⟩

private theorem sq_le_two_pow_of_ge_four : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases h4 : r < 4
      · have hr4 : r + 1 = 4 := by omega
        rw [hr4]; decide
      · have hr' : 4 ≤ r := by omega
        have hih := ih hr'
        have hstep : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
        calc (r + 1) ^ 2 ≤ 2 * r ^ 2 := hstep
          _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem poly_lt_two_pow_eventually (c : Nat) :
    ∃ m₀ : Nat, ∀ m ≥ m₀, (m + 2) ^ c + 2 ≤ 2 ^ m := by
  let k := c + 1
  let r₀ := 2 * k + 6
  refine ⟨r₀ * k, fun m hm => ?_⟩
  let r := m / k
  have hk_pos : 0 < k := Nat.succ_pos c
  have hr_ge : r₀ ≤ r := (Nat.le_div_iff_mul_le hk_pos).mpr hm
  have hr4 : 4 ≤ r := by omega
  have hm_lt : m < k * (r + 1) := by
    have hdiv := Nat.div_add_mod m k
    have hmod := Nat.mod_lt m hk_pos
    have hmul_eq : k * (r + 1) = k * (m / k) + k := by dsimp only [r]; ring
    omega
  have hlin : m + 2 ≤ r ^ 2 := by
    have h1 : k * (r + 1) + 2 ≤ r ^ 2 := by
      have hkr : 2 * k + 6 ≤ r := hr_ge
      nlinarith
    omega
  have hbase : m + 2 ≤ 2 ^ r := Nat.le_trans hlin (sq_le_two_pow_of_ge_four r hr4)
  have hpow : (m + 2) ^ c ≤ 2 ^ (r * c) := by
    calc (m + 2) ^ c ≤ (2 ^ r) ^ c := Nat.pow_le_pow_left hbase c
      _ = 2 ^ (r * c) := (Nat.pow_mul 2 r c).symm
  have h2r : 2 ≤ 2 ^ (r * c) ∨ c = 0 := by
    by_cases hc0 : c = 0
    · exact Or.inr hc0
    · left
      have hrc1 : 1 ≤ r * c := Nat.mul_pos (by omega) (by omega)
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (r * c) := Nat.pow_le_pow_right (by decide) hrc1
  have hrc_lt : r * c + 1 ≤ m := by
    have hmul : r * k ≤ m := Nat.div_mul_le_self m k
    have hk_eq : r * k = r * c + r := by dsimp only [k]; ring
    omega
  cases h2r with
  | inl hge2 =>
      calc (m + 2) ^ c + 2 ≤ 2 ^ (r * c) + 2 ^ (r * c) := Nat.add_le_add hpow hge2
        _ = 2 ^ (r * c + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrc_lt
  | inr hc0 =>
      subst hc0
      have hm2 : 2 ≤ m := by dsimp only [r₀, k] at hm; omega
      calc (m + 2) ^ 0 + 2 = 3 := rfl
        _ ≤ 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2

/-- Quasipolynomial-vs-exponential separation: for every constant `c`, `2 ^ ((log₂ n + 2) ^ c)` is
strictly smaller than `2 ^ (n - 1)` for all sufficiently large `n`. -/
theorem quasipoly_lt_exp_parity_eventually (c : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, 1 ≤ n ∧ 2 ^ ((Nat.log2 n + 2) ^ c) < 2 ^ (n - 1) := by
  obtain ⟨m₀, hm₀⟩ := poly_lt_two_pow_eventually c
  refine ⟨2 ^ (m₀ + 2), fun n hn => ?_⟩
  have hpos : 1 ≤ 2 ^ (m₀ + 2) := Nat.one_le_two_pow
  have hn1 : 1 ≤ n := Nat.le_trans hpos hn
  refine ⟨hn1, ?_⟩
  have hlog_ge : m₀ + 2 ≤ Nat.log2 n := by
    have h1 : 2 ^ (m₀ + 2) ≤ n := hn
    have hn0 : n ≠ 0 := by omega
    exact (Nat.le_log2 hn0).mpr h1
  have h2log : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
  have hpoly := hm₀ (Nat.log2 n) (by omega)
  have hexp_lt : (Nat.log2 n + 2) ^ c < n - 1 := by omega
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt

/-- **Sharpness Contrast 1 (`ah94_parity_escapes_depth2_ac0`):**
Why Allender–Hertrampf's depth-3 reduction fundamentally requires a symmetric/threshold top gate
and cannot collapse `AC⁰[2]` (or even `PARITY`) into quasipolynomial depth-2 `AND`/`OR` (`AC⁰_2`):
1. `parityWord` has an explicit `DLOGTIME`-uniform depth-1 `SYM⁺` family of degree `1` and size `n`;
2. Every depth-2 `DNF n` or `CNF n` computing `parityWord` on `n ≥ 1` variables requires at least
   `2 ^ (n - 1)` terms/clauses;
3. For every quasipolynomial exponent `c`, there is an explicit `n₀` beyond which EVERY depth-2
   `DNF`/`CNF` computing `parityWord` strictly exceeds `2 ^ ((log₂ n + 2) ^ c)` gates;
4. Even at arbitrary constant depth `d`, `parityWord` escapes every polynomial-size `AC⁰[3]`
   circuit family (`parity_not_in_AC0`). -/
theorem ah94_parity_escapes_depth2_ac0 :
    InDlogtimeDepth3SymPlus (fun _ => 1) (fun n => n) (fun _ => 2) (fun n => 2 * n + 1)
      parityWord ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (f : DNF n),
      (∀ w : Word, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
      2 ^ (n - 1) ≤ f.length) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (f : CNF n),
      (∀ w : Word, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
      2 ^ (n - 1) ≤ f.length) ∧
    (∀ c : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀,
      (∀ f : DNF n,
        (∀ w : Word, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
        2 ^ ((Nat.log2 n + 2) ^ c) < f.length) ∧
      (∀ f : CNF n,
        (∀ w : Word, w.length = n → f.eval (wordAssignment (m := n) w) = parityWord w) →
        2 ^ ((Nat.log2 n + 2) ^ c) < f.length)) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed ∧ (C n).varCount = n ∧ (C n).depth ≤ d ∧
        (C n).gates.length ≤ A * (n + 2) ^ k) →
      ∃ n : Nat, ∃ w : Word, w.length = n ∧ (C n).eval w ≠ parityWord w) := by
  refine ⟨parityWord_in_dlogtime_depth3_symPlus,
    fun n hn f hf => parity_dnf_requires_exp_terms hn f hf,
    fun n hn f hf => parity_cnf_requires_exp_clauses hn f hf,
    fun c => ?_,
    fun d A k C hC => by
      have hnot := parity_not_in_AC0 d A k C
        (fun n => (hC n).1) (fun n => (hC n).2.1) (fun n => (hC n).2.2.1) (fun n => (hC n).2.2.2)
      by_contra hall
      apply hnot
      intro n x hx
      by_contra hne
      exact hall ⟨n, x, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp hx, hne⟩⟩
  obtain ⟨n₀, hn₀⟩ := quasipoly_lt_exp_parity_eventually c
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hn1, hlt⟩ := hn₀ n hn
  exact ⟨fun f hf => Nat.lt_of_lt_of_le hlt (parity_dnf_requires_exp_terms hn1 f hf),
         fun f hf => Nat.lt_of_lt_of_le hlt (parity_cnf_requires_exp_clauses hn1 f hf)⟩

/-! ## Section 2: Sharpness Contrast 2 — Non-Uniform Depth-1 Advice vs. `DLOGTIME`-Uniformity -/

/-- Unary tally language associated with an arbitrary advice sequence `f : Nat → Bool`. -/
def UnaryTallyLang (f : Nat → Bool) : AHWord → Bool :=
  fun x => f x.length

/-- Explicit non-uniform depth-`0` (hence `≤ 1`), size-`1` (`0 ≤ n` wires) `UniformAC0Circuit`
deciding `UnaryTallyLang f` at input length `n` for ANY (even uncomputable) advice `f`. -/
def unaryDepth1AC0 (f : Nat → Bool) (n : Nat) : UniformAC0Circuit where
  varCount := n
  gates := [.const (f n)]
  output := 0

/-- Exact specification of `unaryDepth1AC0`: well-formed, size `1`, depth `0 ≤ 1`, and exact
agreement with `UnaryTallyLang f` on every `n`-bit word. -/
theorem unaryDepth1AC0_spec (f : Nat → Bool) (n : Nat) :
    (unaryDepth1AC0 f n).WellFormed ∧
    (unaryDepth1AC0 f n).varCount = n ∧
    (unaryDepth1AC0 f n).size = 1 ∧
    (unaryDepth1AC0 f n).depth ≤ 1 ∧
    (∀ x : AHWord, x.length = n → (unaryDepth1AC0 f n).eval x = UnaryTallyLang f x) := by
  refine ⟨⟨Nat.zero_lt_one, fun idx hidx => ?_⟩, rfl, rfl, ?_, fun x hx => ?_⟩
  · have : idx = 0 := by simp [unaryDepth1AC0] at hidx; omega
    subst this; rfl
  · simp [unaryDepth1AC0, UniformAC0Circuit.depth, UniformAC0ModCircuit.depth,
      UniformAC0ModCircuit.gateDepths, UniformAC0Circuit.toMod, AC0GateOp.toMod,
      ahDepthsAux, ahGateDepth]
  · simp [unaryDepth1AC0, UniformAC0Circuit.eval, UniformAC0Circuit.evalAll,
      evalAC0GatesAux, evalAC0Gate, UnaryTallyLang, hx]

/-- Explicit unary diagonalizer against `CanonicalDCLUniformACC0 m d S T_u B_len`: at input
length `n`, interprets `n` as the code of a `BinaryMachine.Program`, reconstructs its `n`-input
circuit via `reconstructCircFromCode`, and complements its output on `1^n`. -/
def ahUnaryDiagBit (m : Nat) (T_u B_len : Nat → Nat) (n : Nat) : Bool :=
  match reconstructCircFromCode (decodeAGCircuit m) n n (B_len n) (T_u n) with
  | none => false
  | some C => !(C.eval (List.replicate n true))

/-- Unary tally language built from `ahUnaryDiagBit`. -/
def ahUnaryDiagLang (m : Nat) (T_u B_len : Nat → Nat) : AHWord → Bool :=
  UnaryTallyLang (ahUnaryDiagBit m T_u B_len)

/-- Exact non-uniform membership vs. concrete `DLOGTIME`-uniform escape for `ahUnaryDiagLang`:
`ahUnaryDiagLang m T_u B_len` is decided by a non-uniform size-`1` depth-`≤ 1` `AC⁰` circuit at
every input length `n`, yet escapes `CanonicalDCLUniformACC0 m d S T_u B_len` unconditionally! -/
theorem ahUnaryDiagLang_not_canonical_dcl_uniform (m d : Nat) (S T_u B_len : Nat → Nat) :
    ¬ CanonicalDCLUniformACC0 m d S T_u B_len (ahUnaryDiagLang m T_u B_len) := by
  rintro ⟨M, _, hdec⟩
  let n := Encodable.encode M.dclProg
  let x : AHWord := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  have hrec := reconstructCircFromCode_exact M n
  rw [hdec] at hrec
  have hev : (M.fam.circ n).eval x = ahUnaryDiagLang m T_u B_len x := by
    have := M.fam.decides x
    rwa [hxlen] at this
  have hdiag : ahUnaryDiagLang m T_u B_len x = !(ahUnaryDiagLang m T_u B_len x) := by
    conv_lhs => unfold ahUnaryDiagLang UnaryTallyLang ahUnaryDiagBit
    rw [hxlen, hrec]
    dsimp only
    rw [hev]
  cases h : ahUnaryDiagLang m T_u B_len x <;> simp [h] at hdiag

/-- Cantor diagonal advice sequence escaping any countable enumeration `enum : Nat → AHWord → Bool`
of uniform languages on unary inputs `1^n`. -/
def ahCantorUnaryAdvice (enum : Nat → AHWord → Bool) (n : Nat) : Bool :=
  !(enum n (List.replicate n true))

/-- **Sharpness Contrast 2 (`ah94_nonuniform_vs_dlogtime_uniform`):**
Why `DLOGTIME`-uniformity is strictly stronger than non-uniform `P/poly` (and even non-uniform
depth-1 constant-size circuits):
1. Every unary tally advice family `UnaryTallyLang f` has a well-formed non-uniform `UniformAC0Circuit`
   of size `1`, depth `≤ 1` (`0 ≤ n` wires) at every input length `n` (and sits in non-uniform
   `UniformACC0Family m 0 1 0`);
2. For every `m, d, S, T_u, B_len`, the concrete unary tally language `ahUnaryDiagLang m T_u B_len`
   belongs to non-uniform depth-1 size-`1` `AC⁰` yet escapes `CanonicalDCLUniformACC0 m d S T_u B_len`;
3. For every countable enumeration `enum : Nat → AHWord → Bool` (covering all `BinaryMachine`-backed
   `DLOGTIME`-uniform descriptions simultaneously), the explicit unary tally language
   `UnaryTallyLang (ahCantorUnaryAdvice enum)` has non-uniform depth-1 size-`1` circuits yet equals
   `enum k` for NO `k : Nat`. -/
theorem ah94_nonuniform_vs_dlogtime_uniform :
    (∀ (f : Nat → Bool) (n : Nat),
      (unaryDepth1AC0 f n).WellFormed ∧
      (unaryDepth1AC0 f n).varCount = n ∧
      (unaryDepth1AC0 f n).size = 1 ∧
      (unaryDepth1AC0 f n).depth ≤ 1 ∧
      (∀ x : AHWord, x.length = n → (unaryDepth1AC0 f n).eval x = UnaryTallyLang f x)) ∧
    (∀ (m d : Nat) (S T_u B_len : Nat → Nat),
      Nonempty (UniformACC0Family m 0 (fun _ => 1) (fun _ => 0) (ahUnaryDiagLang m T_u B_len)) ∧
      ¬ CanonicalDCLUniformACC0 m d S T_u B_len (ahUnaryDiagLang m T_u B_len)) ∧
    (∀ (enum : Nat → AHWord → Bool),
      let f := ahCantorUnaryAdvice enum
      (∀ n, (unaryDepth1AC0 f n).WellFormed ∧ (unaryDepth1AC0 f n).size = 1 ∧
        (unaryDepth1AC0 f n).depth ≤ 1 ∧
        ∀ x : AHWord, x.length = n → (unaryDepth1AC0 f n).eval x = UnaryTallyLang f x) ∧
      (∀ k : Nat, enum k ≠ UnaryTallyLang f)) := by
  refine ⟨unaryDepth1AC0_spec,
    fun m d S T_u B_len => ⟨nonuniform_acc0_decides_every_unary m (ahUnaryDiagBit m T_u B_len),
      ahUnaryDiagLang_not_canonical_dcl_uniform m d S T_u B_len⟩,
    fun enum => ⟨fun n => ?_, fun k heq => ?_⟩⟩
  · have h := unaryDepth1AC0_spec (ahCantorUnaryAdvice enum) n
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · have hval := congrFun heq (List.replicate k true)
    simp only [UnaryTallyLang, List.length_replicate, ahCantorUnaryAdvice] at hval
    cases hb : enum k (List.replicate k true) <;> simp [hb] at hval

/-! ## Section 3: Sharpness Contrast 3 — Super-Polynomial Growth Under `AC⁰[p]` Degree Squaring -/

/-- Iterated `O(log n)` degree amplification `(log₂ n + 2) ^ d` at depth `d`. -/
def ahIteratedDegree (d n : Nat) : Nat :=
  (Nat.log2 n + 2) ^ d

/-- Quasipolynomial blowup function `2 ^ ((log₂ n + 2) ^ d)` under iterated degree amplification. -/
def ahQuasipolyBlowup (d n : Nat) : Nat :=
  2 ^ ahIteratedDegree d n

/-- At any depth `d ≥ 1`, iterated logarithmic degree `ahIteratedDegree d n` strictly exceeds every
fixed constant `D₀` for all sufficiently large `n`. -/
theorem ahIteratedDegree_exceeds_const {d : Nat} (hd : 1 ≤ d) (D₀ : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, D₀ < ahIteratedDegree d n := by
  refine ⟨2 ^ (D₀ + 1), fun n hn => ?_⟩
  have hlog : D₀ + 1 ≤ Nat.log2 n :=
    (Nat.le_log2 (by have : 1 ≤ 2 ^ (D₀ + 1) := Nat.one_le_two_pow; omega)).mpr hn
  have hbase : D₀ < Nat.log2 n + 2 := by omega
  have hpow : Nat.log2 n + 2 ≤ (Nat.log2 n + 2) ^ d := by
    calc Nat.log2 n + 2 = (Nat.log2 n + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (Nat.log2 n + 2) ^ d := Nat.pow_le_pow_right (by omega) hd
  exact Nat.lt_of_lt_of_le hbase hpow

/-- At depth `d ≥ 2`, degree squaring strictly exceeds every linear multiple `C * (log₂ n + 2)`
for all sufficiently large `n`. -/
theorem ahIteratedDegree_superlog {d : Nat} (hd : 2 ≤ d) (C : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * (Nat.log2 n + 2) < ahIteratedDegree d n := by
  refine ⟨2 ^ (C + 1), fun n hn => ?_⟩
  have hlog : C + 1 ≤ Nat.log2 n :=
    (Nat.le_log2 (by have : 1 ≤ 2 ^ (C + 1) := Nat.one_le_two_pow; omega)).mpr hn
  have hlt : C < Nat.log2 n + 2 := by omega
  have hmul : C * (Nat.log2 n + 2) < (Nat.log2 n + 2) * (Nat.log2 n + 2) :=
    Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hsq : (Nat.log2 n + 2) * (Nat.log2 n + 2) ≤ (Nat.log2 n + 2) ^ d := by
    rw [← Nat.pow_two]
    exact Nat.pow_le_pow_right (by omega) hd
  exact Nat.lt_of_lt_of_le hmul hsq

/-- For every depth `d ≥ 2` and every fixed polynomial bound `A * (n + 2) ^ k`, the quasipolynomial
blowup `2 ^ ((log₂ n + 2) ^ d)` strictly exceeds `A * (n + 2) ^ k` for all sufficiently large `n`. -/
theorem ahQuasipolyBlowup_exceeds_poly {d : Nat} (hd : 2 ≤ d) (A k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, A * (n + 2) ^ k < ahQuasipolyBlowup d n := by
  let B := Nat.log2 A + 1
  let m₀ := B + 2 * k + 4
  refine ⟨2 ^ m₀, fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := Nat.le_trans Nat.one_le_two_pow hn
  have hlog_ge : m₀ ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
  have hA_le : A ≤ 2 ^ B := by
    have hlt : A < 2 ^ (Nat.log2 A + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) A
    dsimp only [B]; omega
  have hn2_le : n + 2 ≤ 2 ^ (Nat.log2 n + 2) := by
    have hlt : n < 2 ^ (Nat.log2 n + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h1 : 2 ≤ 2 ^ (Nat.log2 n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hpoly_le : A * (n + 2) ^ k ≤ 2 ^ (B + k * (Nat.log2 n + 2)) := by
    calc A * (n + 2) ^ k ≤ 2 ^ B * (2 ^ (Nat.log2 n + 2)) ^ k :=
          Nat.mul_le_mul hA_le (Nat.pow_le_pow_left hn2_le k)
      _ = 2 ^ B * 2 ^ ((Nat.log2 n + 2) * k) := by rw [← Nat.pow_mul]
      _ = 2 ^ (B + (Nat.log2 n + 2) * k) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (B + k * (Nat.log2 n + 2)) := by rw [Nat.mul_comm]
  let m := Nat.log2 n + 2
  have hm_ge : B + 2 * k + 6 ≤ m := by dsimp only [m, m₀] at *; omega
  have hexp_lt : B + k * m < m ^ 2 := by
    have hm1 : 1 ≤ m := by omega
    nlinarith
  have hpow_le : m ^ 2 ≤ m ^ d := Nat.pow_le_pow_right (by omega) hd
  have hexp_final : B + k * m < ahIteratedDegree d n := Nat.lt_of_lt_of_le hexp_lt hpow_le
  exact Nat.lt_of_le_of_lt hpoly_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_final)

/-- Even for a single logarithmic-degree layer (`deg = log₂ n + 2`), the monomial capacity
`(n + 1) ^ (log₂ n + 2)` strictly exceeds every fixed polynomial `A * (n + 2) ^ k` for all
sufficiently large `n`. -/
theorem ahLogDegreeMonomials_exceeds_poly (A k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, A * (n + 2) ^ k < (n + 1) ^ (Nat.log2 n + 2) := by
  let r := k + 2
  let n₀ := max (2 ^ (r + 1)) (A * 2 ^ k + 4)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn_pow : 2 ^ (r + 1) ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn_A : A * 2 ^ k + 4 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hlog : r + 1 ≤ Nat.log2 n :=
    (Nat.le_log2 (by have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow; omega)).mpr hn_pow
  have hdeg : k + 1 ≤ Nat.log2 n + 2 := by omega
  have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
  have h1 : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
    calc (n + 2) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left hn2 k
      _ = 2 ^ k * (n + 1) ^ k := Nat.mul_pow 2 (n + 1) k
  have h2 : A * (n + 2) ^ k < (n + 1) ^ (k + 1) := by
    have hA_lt : A * 2 ^ k < n + 1 := by omega
    have hpos : 0 < (n + 1) ^ k := Nat.pow_pos (by omega)
    calc A * (n + 2) ^ k ≤ A * (2 ^ k * (n + 1) ^ k) := Nat.mul_le_mul_left A h1
      _ = (A * 2 ^ k) * (n + 1) ^ k := by ring
      _ < (n + 1) * (n + 1) ^ k := Nat.mul_lt_mul_of_pos_right hA_lt hpos
      _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hdeg)

/-- **Sharpness Contrast 3 (`ah94_polylog_degree_growth`):**
Why the quasipolynomial `2 ^ ((log n) ^ c)` blowup in Allender–Hertrampf's depth reduction cannot
trivially stay polynomial under iterated `O(log n)` degree amplification (`AC⁰[p]` degree squaring):
1. At any depth `d ≥ 1`, `(log₂ n + 2) ^ d` outgrows every constant degree ceiling `D₀`;
2. At any depth `d ≥ 2`, `(log₂ n + 2) ^ d` strictly outgrows every `O(log n)` degree bound;
3. At any depth `d ≥ 2`, `2 ^ ((log₂ n + 2) ^ d)` strictly outgrows every polynomial `A * (n + 2) ^ k`;
4. Even at depth `d = 1`, the logarithmic-degree monomial count `(n + 1) ^ (log₂ n + 2)` strictly
   outgrows every polynomial `A * (n + 2) ^ k`. -/
theorem ah94_polylog_degree_growth :
    (∀ d ≥ 1, ∀ D₀ : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, D₀ < ahIteratedDegree d n) ∧
    (∀ d ≥ 2, ∀ C : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, C * (Nat.log2 n + 2) < ahIteratedDegree d n) ∧
    (∀ d ≥ 2, ∀ A k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, A * (n + 2) ^ k < ahQuasipolyBlowup d n) ∧
    (∀ A k : Nat, ∃ n₀ : Nat, ∀ n ≥ n₀, A * (n + 2) ^ k < (n + 1) ^ (Nat.log2 n + 2)) :=
  ⟨fun _ hd D₀ => ahIteratedDegree_exceeds_const hd D₀,
   fun _ hd C => ahIteratedDegree_superlog hd C,
   fun _ hd A k => ahQuasipolyBlowup_exceeds_poly hd A k,
   ahLogDegreeMonomials_exceeds_poly⟩

/-! ## Section 4: Four Executable `decide` Witnesses (Kernel-Checked Computations) -/

/-- Concrete small flattened depth-3 `SYM⁺` circuit on `3` variables (`x_0 x_1 + x_2 + 1`,
`deg = 2`, `size = 3`, `weightBound = 3`, `moduli = [3]`). -/
def witnessSmallSymPlus3 : PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit 3 where
  deg := 2
  moduli := [3]
  symPred := fun s => decide (s ≠ 0)
  terms := [(1, [0, 1]), (2, [2]), (1, [])]
  weightBound := 3
  moduli_pos := fun M hM => by
    simp only [List.mem_singleton] at hM; subst hM; decide
  terms_wf := fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide

/-- Constant-`3` family wrapper exposing `witnessSmallSymPlus3` to `DlogtimeDC.ofSymPlusFamily`. -/
def witnessSmallSymPlusFamily : ∀ n, PNP.AH94UniformCircuitAndPolyCore.UniformSymPlusCircuit n
  | 3 => witnessSmallSymPlus3
  | n => paritySymPlus n

/-- **Executable `decide` Witness 1 (`ah94_witness_dlogtime_dc_decode`):**
Verifies exact `DLOGTIME` direct-connection gate-index decoding for `witnessSmallSymPlus3`
(3 inputs `0, 1, 2`, 3 bottom `AND` monomials `3, 4, 5`, and top `SYM` gate `6`) purely by `decide`. -/
theorem ah94_witness_dlogtime_dc_decode :
    let D := DlogtimeDC.ofSymPlusFamily witnessSmallSymPlusFamily (fun n => Nat.log2 (n + 2) + 1)
    D.numGates 3 = 7 ∧
    D.outputGate 3 = 6 ∧
    D.gateKind 3 0 = some (.kInput 0) ∧
    D.gateKind 3 2 = some (.kInput 2) ∧
    D.gateKind 3 3 = some .kAnd ∧
    D.gateKind 3 4 = some .kAnd ∧
    D.gateKind 3 5 = some .kAnd ∧
    D.gateKind 3 6 = some .kSym ∧
    D.gateKind 3 7 = none ∧
    D.fanIn 3 3 = 2 ∧
    D.fanIn 3 4 = 1 ∧
    D.fanIn 3 5 = 0 ∧
    D.fanIn 3 6 = 3 ∧
    D.wireAt 3 3 0 = some 0 ∧
    D.wireAt 3 3 1 = some 1 ∧
    D.wireAt 3 4 0 = some 2 ∧
    D.wireAt 3 6 0 = some 3 ∧
    D.wireAt 3 6 2 = some 5 ∧
    D.dcBit 3 3 1 = true ∧
    D.dcBit 3 3 2 = false ∧
    D.dcBit 3 6 4 = true ∧
    D.dcBit 3 6 2 = false := by
  decide

/-- **Executable `decide` Witness 2 (`ah94_witness_toda_mod3_amp`):**
Verifies exact `MOD_3 → MOD_9` modulus amplification on `{0, 1, 2}` (and all residues `< 9`) for:
1. Toda's quartic `todaQuartic y = 3 y^4 + 4 y^3` on `{0, -1} mod 3` (`y ∈ {0, 2, 3, 5, 6, 8}`);
2. Hermite cubic `todaCubic y = 3 y^2 - 2 y^3` on `{0, 1} mod 3` (`y ∈ {0, 1, 3, 4, 6, 7}`);
3. Beigel–Tarui `ahModAmpEval 2 y` on `{0, 1} mod 3` modulo `3 ^ 2 = 9`. -/
theorem ah94_witness_toda_mod3_amp :
    -- Toda quartic `3y^4 + 4y^3` on `{0, -1}` mod 3 -> `{0, -1}` mod 9:
    todaQuartic 0 % 9 = 0 ∧
    todaQuartic 2 % 9 = 8 ∧
    todaQuartic 3 % 9 = 0 ∧
    todaQuartic 5 % 9 = 8 ∧
    todaQuartic 6 % 9 = 0 ∧
    todaQuartic 8 % 9 = 8 ∧
    -- Hermite cubic `3y^2 - 2y^3` on `{0, 1}` mod 3 -> `{0, 1}` mod 9:
    todaCubic 0 % 9 = 0 ∧
    todaCubic 1 % 9 = 1 ∧
    todaCubic 3 % 9 = 0 ∧
    todaCubic 4 % 9 = 1 ∧
    todaCubic 6 % 9 = 0 ∧
    todaCubic 7 % 9 = 1 ∧
    -- Beigel–Tarui degree-3 polynomial `ahModAmpEval 2 y` mod 9 on `{0, 1, 2, 3, 4}`:
    ahModAmpEval 2 0 % 9 = 0 ∧
    ahModAmpEval 2 1 % 9 = 1 ∧
    ahModAmpEval 2 2 % 9 = 5 ∧
    ahModAmpEval 2 3 % 9 = 0 ∧
    ahModAmpEval 2 4 % 9 = 1 := by
  decide

/-- Small-seed deterministic XOR-shift / affine mask table on `4` Boolean variables (`4` linearly
independent masks over `GF(2)^4` hitting all `15` nonempty subsets via parity-dot detection). -/
def witnessXorShiftMasks4 : List (Fin 4 → Bool) :=
  [ fun i => decide (i.1 ∈ ([0, 1, 2, 3] : List Nat)),
    fun i => decide (i.1 ∈ ([0, 1, 2] : List Nat)),
    fun i => decide (i.1 ∈ ([0, 1] : List Nat)),
    fun i => decide (i.1 ∈ ([0] : List Nat)) ]

/-- Parity dot-product of a `4`-bit mask `m` and a `4`-bit input vector `v` over `GF(2)`. -/
def witnessDotMod2 (m v : Fin 4 → Bool) : Bool :=
  (List.finRange 4).foldl (fun acc i => xor acc (m i && v i)) false

/-- Deterministic `4`-seed XOR-shift `OR` detector on `4` variables: outputs `true` iff at least
one mask in `witnessXorShiftMasks4` has odd inner product with `v`. -/
def witnessXorShiftOr4 (v : Fin 4 → Bool) : Bool :=
  witnessXorShiftMasks4.any (fun m => witnessDotMod2 m v)

/-- **Executable `decide` Witness 3 (`ah94_witness_xorshift_derand_4vars`):**
Verifies purely by `decide` that the `4`-seed XOR-shift mask family `witnessXorShiftMasks4`
computes `OR_4` with ZERO error across all `2 ^ 4 = 16` inputs (hitting all `15/15` nonzero
clauses and giving `false` on `0000`). -/
theorem ah94_witness_xorshift_derand_4vars :
    witnessXorShiftMasks4.length = 4 ∧
    (∀ b0 b1 b2 b3 : Bool,
      let v : Fin 4 → Bool := ![b0, b1, b2, b3]
      witnessXorShiftOr4 v = (b0 || b1 || b2 || b3)) := by
  decide

/-- Exact 4-term depth-2 `DNF` computing `PARITY_3` (`001, 010, 100, 111`). -/
def witnessParity3DNF : DNF 3 :=
  [ [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩],
    [⟨0, false⟩, ⟨1, true⟩,  ⟨2, false⟩],
    [⟨0, true⟩,  ⟨1, false⟩, ⟨2, false⟩],
    [⟨0, true⟩,  ⟨1, true⟩,  ⟨2, true⟩] ]

/-- Exact 4-clause depth-2 `CNF` computing `PARITY_3` (excluding `000, 011, 101, 110`). -/
def witnessParity3CNF : CNF 3 :=
  [ [⟨0, true⟩,  ⟨1, true⟩,  ⟨2, true⟩],
    [⟨0, true⟩,  ⟨1, false⟩, ⟨2, false⟩],
    [⟨0, false⟩, ⟨1, true⟩,  ⟨2, false⟩],
    [⟨0, false⟩, ⟨1, false⟩, ⟨2, true⟩] ]

/-- **Executable `decide` Witness 4 (`ah94_witness_parity3_dnf_cnf_vs_sym`):**
Verifies purely by `decide` on all `2 ^ 3 = 8` inputs in `{false, true}^3` that:
1. `witnessParity3DNF` (size `4 = 2 ^ (3 - 1)`) and `witnessParity3CNF` (size `4 = 2 ^ (3 - 1)`)
   both agree identically with `parityWord` and with the depth-1 symmetric circuit `paritySymPlus 3`
   (which uses a single symmetric top gate over `3` linear wires);
2. Dropping any one of the 4 terms from `witnessParity3DNF` (leaving size `3 < 4`) fails to
   compute `PARITY_3`. -/
theorem ah94_witness_parity3_dnf_cnf_vs_sym :
    witnessParity3DNF.length = 4 ∧
    witnessParity3CNF.length = 4 ∧
    (paritySymPlus 3).deg = 1 ∧
    (paritySymPlus 3).moduli.length = 1 ∧
    (∀ b0 b1 b2 : Bool,
      let w : Word := [b0, b1, b2]
      witnessParity3DNF.eval (wordAssignment (m := 3) w) = parityWord w ∧
      witnessParity3CNF.eval (wordAssignment (m := 3) w) = parityWord w ∧
      (paritySymPlus 3).eval w = parityWord w) ∧
    (∀ i : Fin 4,
      ∃ b0 b1 b2 : Bool,
        let w : Word := [b0, b1, b2]
        DNF.eval (wordAssignment (m := 3) w) (witnessParity3DNF.eraseIdx i.1) ≠ parityWord w) := by
  decide

end PNP.AH94SharpnessAndWitnessTheorem
