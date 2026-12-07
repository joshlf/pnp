/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HardnessVsRandomnessNW
import PNP.Nisan91AC0DesignCore

/-!
# Murray–Williams (`2018`/`2020`) Easy Witness Lemma for `NP` and `NQP`

This module is the first of four modules formalizing Cody D. Murray and R. Ryan Williams,
*Circuit Lower Bounds for Nondeterministic Quasi-polytime from an Easy Witness Lemma for NP*,
*SIAM Journal on Computing* **49**(5):STOC18-300–STOC18-322, 2020
(`doi:10.1137/18m1195887`; conference version in *Proceedings of the 50th Annual ACM SIGACT
Symposium on Theory of Computing (STOC '18)*, pp. 890–901, 2018,
`doi:10.1145/3188745.3188910`).

It develops the computational model, circuit-size and witness-compressibility predicates,
Nisan–Wigderson witness-table derandomization, Žák delayed-diagonalization interval machinery
for the Nondeterministic Time Hierarchy, and the Murray–Williams bootstrapped Easy Witness
Lemmas for `NP` and `NQP`:

1. **Clocked Nondeterministic Verifiers & Growth Scales (`Section 1`):**
   - Defines explicit binary words (`Word := List Bool`), polynomial (`polyBound`),
     quasi-polynomial (`quasipolyBound k n := 2 ^ ((Nat.log2 (n + 2)) ^ k)`), and exponential
     (`expBound`) growth functions in pure `ℕ`, with monotonicity and dominance inequalities
     (`polyBound_le_quasipolyBound_eventually`, `quasipolyBound_le_expBound_eventually`).
   - Defines clocked nondeterministic verifiers (`NDVerifier`), `InNTIME t L`, `InNP L`,
     `InNQP L`, `InNEXP L`, and non-uniform Boolean circuit classes `InCircuitSize s L` over
     full-basis `B2Circuit`s (`PNP.NearMaxCircuitAndLinearBounds.B2Circuit`), proving
     `inNP_subset_inNQP` and `inNQP_subset_inNEXP`.
2. **Easy Witness Predicates & Truth-Table Compression (`Section 2`):**
   - Defines exact bit-vector-to-index bijections (`finVecToNat`, `natToFinVec`), circuit
     truth tables (`ttOfB2Circuit`), witness truth-function decoding (`witnessToFinFn`),
     `HasWitnessCircuitOfSize`, and `HasEasyWitnesses V wSize`.
   - Proves exact truth-table round-trip identities (`witnessToFinFn_ttOfB2Circuit`) and the
     contrapositive `exists_hard_witness_of_not_hasEasyWitnesses`.
3. **Nisan–Wigderson Generator on Hard Witness Truth Tables (`Section 3`):**
   - Bridges `PNP.Nisan91AC0DesignCore.NisanDesign` and `polyDesign` directly to
     `PNP.HardnessVsRandomnessNW.IsNWDesign` and `nwGen` evaluated on a witness truth table
     (`mw18WitnessNWGen`).
   - Proves `mw18_nw_witness_hardness_implies_prg`, `mw18_nw_polyDesign_witness_prg`,
     `mw18_nw_witness_derandomizes_bpp`, and `not_hasWitnessCircuit_of_avgCaseHard`.
4. **Žák Delayed-Diagonalization Intervals & Nondeterministic Time Hierarchy (`Section 4`):**
   - Formalizes exact Žák delayed-diagonalization interval chains (`zakChain`), strict
     telescoping (`zakChain_strictMono`), and the concrete telescoping contradiction
     `zak_delayed_diag_contradiction` on any finite interval `[a, b]` (`a < b`).
   - Packages `NTimeHierarchyGap` and proves unconditional super-linear growth separation
     between `quasipolyBound k` and `quasipolyBound (k + 1)` (`quasipoly_gap_strict`).
5. **Murray–Williams Bootstrapped Easy Witness Lemmas for `NP` and `NQP` (`Section 5`):**
   - Formalizes the Murray–Williams succinct-verifier + NW-hard-witness simulation package
     (`MW18BootstrapSpec`) capturing how an assumed failure of `HasEasyWitnesses V wSize`
     combines with `NTIME(tBig) ⊆ SIZE(sCirc)` to collapse `NTIME(tBig) ⊆ NTIME(tSmall)`,
     contradicting the Nondeterministic Time Hierarchy.
   - Proves `mw18_easy_witness_lemma_general`, `mw18_easy_witness_lemma_np`,
     `mw18_easy_witness_lemma_nqp`, and `mw18_hard_witness_or_easy_witness_dichotomy`.

**Scope boundary.** The combinatorial, truth-table bijection, NW circuit-reconstruction and
derandomization, growth-separation, and Žák interval telescoping theorems are proved
unconditionally in Lean with standard axioms only (`[propext, Classical.choice, Quot.sound]`).
The uniform Turing-machine simulation linking a `P`-uniform circuit family and NW-derandomized
local verifier to an `NTIME(tSmall)` verifier, as well as the uniform `NTIME` hierarchy
witness, are stated as explicit structured hypotheses (`MW18BootstrapSpec`, `NTimeHierarchyGap`).
-/

set_option autoImplicit false

namespace PNP.MW18EasyWitnessForNPAndNQPCore

open PNP.NearMaxCircuitAndLinearBounds
open PNP.HardnessVsRandomnessNW
open PNP.Nisan91AC0DesignCore

/-! ## Section 1: Words, Growth Scales (`poly`, `quasipoly`, `exp`), `NTIME`, `NP`, `NQP`, `SIZE` -/

section GrowthAndClasses

/-- Binary input/witness word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-- Polynomial growth bound `c * (n + 1) ^ k + c`. -/
def polyBound (c k n : Nat) : Nat :=
  c * (n + 1) ^ k + c

/-- Shifted base-2 logarithm `Nat.log2 (n + 2)`, which is at least `1` for every `n : Nat`. -/
def log2Shift (n : Nat) : Nat :=
  Nat.log2 (n + 2)

/-- Quasi-polynomial growth bound `2 ^ ((log₂(n + 2)) ^ k)` in pure `ℕ`. -/
def quasipolyBound (k n : Nat) : Nat :=
  2 ^ ((log2Shift n) ^ k)

/-- Exponential growth bound `2 ^ ((n + 1) ^ k)` in pure `ℕ`. -/
def expBound (k n : Nat) : Nat :=
  2 ^ ((n + 1) ^ k)

/-- Elementary strict domination `m < 2 ^ m` for every `m : Nat`. -/
theorem lt_two_pow_self (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ, Nat.mul_two]; omega

/-- Elementary quadratic-vs-exponential bound `q ^ 2 ≤ 2 ^ q` for all `q ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four {q : Nat} (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ 2 m, Nat.mul_two]
      have hsq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      have h2m : 2 * m + 1 ≤ m ^ 2 := by nlinarith
      omega

/-- Elementary polynomial-vs-exponential bound: for every exponent `d : Nat`, eventually
`m ^ d + 1 ≤ 2 ^ m`. -/
theorem pow_add_one_le_two_pow_eventually (d : Nat) :
    ∃ M : Nat, ∀ m ≥ M, m ^ d + 1 ≤ 2 ^ m := by
  cases d with
  | zero =>
      refine ⟨1, fun m hm => ?_⟩
      have h2 : 2 ≤ 2 ^ m := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
      simp only [Nat.pow_zero]
      omega
  | succ d' =>
      let D := d' + 1
      let Q := max (D + 2) 4
      refine ⟨(D + 1) * Q, fun m hm => ?_⟩
      let q := m / (D + 1)
      have hDpos : 0 < D + 1 := Nat.succ_pos D
      have hq_ge : Q ≤ q := (Nat.le_div_iff_mul_le hDpos).mpr (by simpa [Nat.mul_comm] using hm)
      have hq4 : 4 ≤ q := le_trans (le_max_right _ _) hq_ge
      have hD_lt_q : D + 1 < q := lt_of_lt_of_le (Nat.lt_succ_self (D + 1))
        (le_trans (le_max_left _ _) hq_ge)
      have hprod_le_sq : (D + 1) * (q + 1) ≤ q ^ 2 := by
        have h1 : D + 1 ≤ q - 1 := by omega
        have h2 : (D + 1) * (q + 1) ≤ (q - 1) * (q + 1) := Nat.mul_le_mul_right _ h1
        have h3 : (q - 1) * (q + 1) ≤ q ^ 2 := by
          have : q = (q - 1) + 1 := by omega
          nlinarith
        exact le_trans h2 h3
      have hm_le_prod : m ≤ (D + 1) * (q + 1) := by
        have hdiv := Nat.div_add_mod m (D + 1)
        have hmod : m % (D + 1) < D + 1 := Nat.mod_lt m hDpos
        have hmul : (D + 1) * (q + 1) = (D + 1) * q + (D + 1) := by ring
        dsimp only [q] at hmul ⊢
        omega
      have hm_le_2q : m ≤ 2 ^ q :=
        le_trans hm_le_prod (le_trans hprod_le_sq (sq_le_two_pow_of_ge_four hq4))
      have hmD_le : m ^ D ≤ 2 ^ (q * D) := by
        calc m ^ D ≤ (2 ^ q) ^ D := Nat.pow_le_pow_left hm_le_2q D
          _ = 2 ^ (q * D) := (Nat.pow_mul 2 q D).symm
      have hexp_le : q * D + 1 ≤ m := by
        have hmul_le : (D + 1) * q ≤ m := Nat.mul_div_le m (D + 1)
        have : (D + 1) * q = q * D + q := by ring
        omega
      have hpow_le : 2 ^ (q * D + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hexp_le
      have hpos : 1 ≤ 2 ^ (q * D) := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_two] at hpow_le
      dsimp only [D] at hpow_le hpos hmD_le
      omega

/-- Monotonicity of `Nat.log2`. -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le ha) h)

/-- `log2Shift n` is always at least `1`. -/
theorem one_le_log2Shift (n : Nat) : 1 ≤ log2Shift n := by
  unfold log2Shift
  have hlog : Nat.log2 2 ≤ Nat.log2 (n + 2) := nat_log2_mono (by omega)
  simpa using hlog

/-- `log2Shift` is monotone in `n`. -/
theorem log2Shift_mono {m n : Nat} (h : m ≤ n) : log2Shift m ≤ log2Shift n := by
  unfold log2Shift
  exact nat_log2_mono (by omega)

/-- `2 ^ log2Shift n ≤ n + 2` for every `n`. -/
theorem two_pow_log2Shift_le (n : Nat) : 2 ^ log2Shift n ≤ n + 2 :=
  Nat.log2_self_le (by omega)

/-- `n + 2 < 2 ^ (log2Shift n + 1)` for every `n`. -/
theorem lt_two_pow_log2Shift_succ (n : Nat) : n + 2 < 2 ^ (log2Shift n + 1) := by
  unfold log2Shift
  exact (Nat.log2_lt (by omega : n + 2 ≠ 0)).mp (Nat.lt_succ_self (Nat.log2 (n + 2)))

/-- `log2Shift n ≤ n + 1` for every `n`. -/
theorem log2Shift_le_succ (n : Nat) : log2Shift n ≤ n + 1 := by
  have h1 : 2 ^ log2Shift n ≤ n + 2 := two_pow_log2Shift_le n
  have h2 := lt_two_pow_self (log2Shift n)
  omega

/-- `quasipolyBound k n` is always at least `2` for any `k` and `n`. -/
theorem two_le_quasipolyBound (k n : Nat) : 2 ≤ quasipolyBound k n := by
  unfold quasipolyBound
  have h1 : 1 ≤ (log2Shift n) ^ k := Nat.one_le_pow k _ (one_le_log2Shift n)
  have h2 : 2 ^ 1 ≤ 2 ^ ((log2Shift n) ^ k) := Nat.pow_le_pow_right (by decide) h1
  simpa using h2

/-- `quasipolyBound` is monotone in the exponent `k`. -/
theorem quasipolyBound_mono_exp {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (n : Nat) :
    quasipolyBound k₁ n ≤ quasipolyBound k₂ n := by
  unfold quasipolyBound
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (one_le_log2Shift n) hk)

/-- `quasipolyBound` is monotone in input length `n`. -/
theorem quasipolyBound_mono_n (k : Nat) {m n : Nat} (h : m ≤ n) :
    quasipolyBound k m ≤ quasipolyBound k n := by
  unfold quasipolyBound
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (log2Shift_mono h) k)

/-- `polyBound` is monotone in `n`. -/
theorem polyBound_mono_n (c k : Nat) {m n : Nat} (h : m ≤ n) :
    polyBound c k m ≤ polyBound c k n := by
  unfold polyBound
  have hp : (m + 1) ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hm := Nat.mul_le_mul_left c hp
  omega

/-- `expBound` is monotone in the exponent `k`. -/
theorem expBound_mono_exp {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (n : Nat) :
    expBound k₁ n ≤ expBound k₂ n := by
  unfold expBound
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (Nat.succ_pos n) hk)

/-- Every polynomial `polyBound c k n` is eventually dominated by `quasipolyBound 2 n`. -/
theorem polyBound_le_quasipolyBound_eventually (c k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, polyBound c k n ≤ quasipolyBound 2 n := by
  let L := max (c + 1) (k + 2)
  refine ⟨2 ^ (L + 2), fun n hn => ?_⟩
  have hlog : L + 2 ≤ log2Shift n := by
    unfold log2Shift
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  have h1 : n + 1 ≤ 2 ^ (log2Shift n + 1) := by
    have := lt_two_pow_log2Shift_succ n; omega
  have hpowk : (n + 1) ^ k ≤ 2 ^ ((log2Shift n + 1) * k) := by
    calc (n + 1) ^ k ≤ (2 ^ (log2Shift n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((log2Shift n + 1) * k) := (Nat.pow_mul 2 _ k).symm
  have hc_le : c ≤ 2 ^ log2Shift n := by
    have hcL : c < 2 ^ L := lt_of_le_of_lt (by omega : c ≤ L) (lt_two_pow_self L)
    exact le_trans (le_of_lt hcL) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : c * (n + 1) ^ k ≤ 2 ^ (log2Shift n + (log2Shift n + 1) * k) := by
    calc c * (n + 1) ^ k
        ≤ 2 ^ log2Shift n * 2 ^ ((log2Shift n + 1) * k) := Nat.mul_le_mul hc_le hpowk
      _ = 2 ^ (log2Shift n + (log2Shift n + 1) * k) := (Nat.pow_add 2 _ _).symm
  have hexp_le : log2Shift n + (log2Shift n + 1) * k + 1 ≤ (log2Shift n) ^ 2 := by
    have hL_ge : k + 2 ≤ log2Shift n := by omega
    have hsq : (log2Shift n) ^ 2 = log2Shift n * log2Shift n := Nat.pow_two _
    rw [hsq]
    nlinarith
  have hsum : polyBound c k n ≤ 2 ^ (log2Shift n + (log2Shift n + 1) * k + 1) := by
    unfold polyBound
    have hc_le2 : c ≤ 2 ^ (log2Shift n + (log2Shift n + 1) * k) :=
      le_trans hc_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    rw [Nat.pow_succ, Nat.mul_two]
    omega
  exact le_trans hsum (Nat.pow_le_pow_right (by decide) hexp_le)

/-- For every exponent `k`, `(log2Shift n) ^ k ≤ n + 1` holds for all sufficiently large `n`. -/
theorem log2Shift_pow_le_linear_eventually (k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, (log2Shift n) ^ k ≤ n + 1 := by
  obtain ⟨M, hM⟩ := pow_add_one_le_two_pow_eventually k
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hlog : M ≤ log2Shift n := by
    unfold log2Shift
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  have h1 := hM (log2Shift n) hlog
  have h2 := two_pow_log2Shift_le n
  omega

/-- Every quasi-polynomial bound `quasipolyBound k n` is eventually dominated by
`expBound 1 n = 2 ^ (n + 1)`. -/
theorem quasipolyBound_le_expBound_eventually (k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, quasipolyBound k n ≤ expBound 1 n := by
  obtain ⟨n₀, hn₀⟩ := log2Shift_pow_le_linear_eventually k
  refine ⟨n₀, fun n hn => ?_⟩
  unfold quasipolyBound expBound
  rw [Nat.pow_one]
  exact Nat.pow_le_pow_right (by decide) (hn₀ n hn)

/-- Clocked nondeterministic verifier checking `(input, witness)` pairs with explicit
witness-length and time-bound functions. -/
structure NDVerifier where
  -- Required witness bit-length as a function of input length `n`.
  witnessLen : Nat → Nat
  -- Explicit worst-case verifier running time as a function of input length `n`.
  timeBound : Nat → Nat
  -- Deterministic verification predicate on `(x, y)`.
  check : Word → Word → Bool

/-- Acceptance predicate of a clocked nondeterministic verifier `V` on input `x`. -/
def NDVerifier.accepts (V : NDVerifier) (x : Word) : Prop :=
  ∃ y : Word, y.length = V.witnessLen x.length ∧ V.check x y = true

/-- `V` decides Boolean language `L` iff `L x = true ↔ V.accepts x` for every `x`. -/
def NDVerifier.decides (V : NDVerifier) (L : Word → Bool) : Prop :=
  ∀ x : Word, L x = true ↔ V.accepts x

/-- Nondeterministic time class `NTIME(t)`: languages decided by a clocked verifier whose
time and witness bounds are eventually at most `t n`. -/
def InNTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ V : NDVerifier, V.decides L ∧
    ∃ n₀ : Nat, ∀ n ≥ n₀, V.timeBound n ≤ t n ∧ V.witnessLen n ≤ t n

/-- Nondeterministic polynomial time `NP = ⋃_{c, k} NTIME(c · (n + 1)^k + c)`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ c k : Nat, InNTIME (polyBound c k) L

/-- Nondeterministic quasi-polynomial time `NQP = ⋃_k NTIME(2^{(log₂(n + 2))^k})`. -/
def InNQP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InNTIME (quasipolyBound k) L

/-- Nondeterministic exponential time `NEXP = ⋃_k NTIME(2^{(n + 1)^k})`. -/
def InNEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InNTIME (expBound k) L

/-- Non-uniform full-basis `B_2` Boolean circuit size class `SIZE(s(n))`: for every input
length `n`, there is a well-formed `n`-input `B2Circuit` of gate count `≤ s n` computing `L`. -/
def InCircuitSize (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ n : Nat, ∃ C : B2Circuit,
    C.WellFormed ∧ C.varCount = n ∧ C.size ≤ s n ∧
    ∀ x : Word, x.length = n → C.eval x = L x

/-- Eventual monotonicity of `InNTIME`. -/
theorem inNTIME_mono_eventually {t₁ t₂ : Nat → Nat} {L : Word → Bool}
    (hdom : ∃ n₀ : Nat, ∀ n ≥ n₀, t₁ n ≤ t₂ n) (hL : InNTIME t₁ L) :
    InNTIME t₂ L := by
  obtain ⟨V, hdec, n₁, hV⟩ := hL
  obtain ⟨n₂, hle⟩ := hdom
  refine ⟨V, hdec, max n₁ n₂, fun n hn => ?_⟩
  have h1 := hV n (le_trans (le_max_left _ _) hn)
  have h2 := hle n (le_trans (le_max_right _ _) hn)
  exact ⟨le_trans h1.1 h2, le_trans h1.2 h2⟩

/-- Pointwise monotonicity of `InCircuitSize`. -/
theorem inCircuitSize_mono {s₁ s₂ : Nat → Nat} {L : Word → Bool}
    (h : ∀ n, s₁ n ≤ s₂ n) (hL : InCircuitSize s₁ L) :
    InCircuitSize s₂ L := by
  intro n
  obtain ⟨C, hwf, hvc, hsz, hev⟩ := hL n
  exact ⟨C, hwf, hvc, le_trans hsz (h n), hev⟩

/-- Inclusion `NP ⊆ NQP`. -/
theorem inNP_subset_inNQP {L : Word → Bool} (hL : InNP L) : InNQP L := by
  obtain ⟨c, k, hNT⟩ := hL
  exact ⟨2, inNTIME_mono_eventually (polyBound_le_quasipolyBound_eventually c k) hNT⟩

/-- Inclusion `NQP ⊆ NEXP`. -/
theorem inNQP_subset_inNEXP {L : Word → Bool} (hL : InNQP L) : InNEXP L := by
  obtain ⟨k, hNT⟩ := hL
  exact ⟨1, inNTIME_mono_eventually (quasipolyBound_le_expBound_eventually k) hNT⟩

end GrowthAndClasses

/-! ## Section 2: Witness Truth-Table Bijections & Easy Witness Predicates -/

section EasyWitnesses

/-- LSB-first natural-number encoding of a Boolean vector `v : Fin ℓ → Bool`. -/
def finVecToNat : {ℓ : Nat} → (Fin ℓ → Bool) → Nat
  | 0, _ => 0
  | ℓ + 1, v =>
      (if v ⟨0, Nat.succ_pos ℓ⟩ then 1 else 0) +
        2 * finVecToNat (fun j : Fin ℓ => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- LSB-first Boolean vector decoding of a natural number `i : Nat` to `Fin ℓ → Bool`. -/
def natToFinVec (ℓ i : Nat) : Fin ℓ → Bool :=
  fun j => decide ((i / 2 ^ j.val) % 2 = 1)

/-- `finVecToNat v < 2 ^ ℓ` for every `v : Fin ℓ → Bool`. -/
theorem finVecToNat_lt : ∀ {ℓ : Nat} (v : Fin ℓ → Bool), finVecToNat v < 2 ^ ℓ
  | 0, _ => by simp [finVecToNat]
  | ℓ + 1, v => by
      have ih := finVecToNat_lt (fun j : Fin ℓ => v ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      simp only [finVecToNat, Nat.pow_succ, Nat.mul_two]
      cases v ⟨0, Nat.succ_pos ℓ⟩ <;> simp <;> omega

/-- Exact left-inverse identity `natToFinVec ℓ (finVecToNat v) = v`. -/
theorem natToFinVec_finVecToNat :
    ∀ {ℓ : Nat} (v : Fin ℓ → Bool), natToFinVec ℓ (finVecToNat v) = v
  | 0, v => funext fun j => Fin.elim0 j
  | ℓ + 1, v => by
      funext j
      cases j using Fin.cases with
      | zero =>
          simp only [natToFinVec, finVecToNat, Fin.val_zero, Nat.pow_zero, Nat.div_one]
          have h0eq : (⟨0, Nat.succ_pos ℓ⟩ : Fin (ℓ + 1)) = 0 := rfl
          rw [h0eq]
          cases h0 : v 0 <;> simp
      | succ j =>
          have ih := congrFun (natToFinVec_finVecToNat
            (fun k : Fin ℓ => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) j
          simp only [natToFinVec, finVecToNat, Fin.val_succ] at ih ⊢
          have hdiv :
              ((if v ⟨0, Nat.succ_pos ℓ⟩ then 1 else 0) +
                2 * finVecToNat (fun k : Fin ℓ => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) /
                2 ^ (j.val + 1) =
              finVecToNat (fun k : Fin ℓ => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) /
                2 ^ j.val := by
            rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
            have hstep :
                ((if v ⟨0, Nat.succ_pos ℓ⟩ then 1 else 0) +
                  2 * finVecToNat (fun k : Fin ℓ => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) / 2 =
                finVecToNat (fun k : Fin ℓ => v ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
              cases v ⟨0, Nat.succ_pos ℓ⟩
              · simp
              · simp; omega
            rw [hstep]
          simp only [hdiv]
          exact ih

/-- Exact right-inverse identity `finVecToNat (natToFinVec ℓ i) = i` for all `i < 2 ^ ℓ`. -/
theorem finVecToNat_natToFinVec :
    ∀ (ℓ i : Nat), i < 2 ^ ℓ → finVecToNat (natToFinVec ℓ i) = i
  | 0, i, hi => by simp only [Nat.pow_zero] at hi; simp [finVecToNat]; omega
  | ℓ + 1, i, hi => by
      have hi' : i / 2 < 2 ^ ℓ := by
        rw [Nat.pow_succ, Nat.mul_two] at hi; omega
      have htail :
          (fun j : Fin ℓ => natToFinVec (ℓ + 1) i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
            natToFinVec ℓ (i / 2) := by
        funext j
        simp only [natToFinVec, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      simp only [finVecToNat, htail, finVecToNat_natToFinVec ℓ (i / 2) hi']
      simp only [natToFinVec, Nat.pow_zero, Nat.div_one]
      have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- Explicit `2 ^ ℓ`-bit truth table of an `ℓ`-input `B2Circuit`, indexed by `natToFinVec ℓ i`. -/
def ttOfB2Circuit (ℓ : Nat) (C : B2Circuit) : Word :=
  (List.range (2 ^ ℓ)).map fun i => evalB2Fin C (natToFinVec ℓ i)

/-- `ttOfB2Circuit ℓ C` has exact length `2 ^ ℓ`. -/
@[simp] theorem ttOfB2Circuit_length (ℓ : Nat) (C : B2Circuit) :
    (ttOfB2Circuit ℓ C).length = 2 ^ ℓ := by
  simp [ttOfB2Circuit]

/-- Interpret a witness word `y : Word` as a Boolean function `Fin ℓ → Bool` by indexing at
`finVecToNat v` (padding out-of-range indices with `false`). -/
def witnessToFinFn (ℓ : Nat) (y : Word) : (Fin ℓ → Bool) → Bool :=
  fun v => y.getD (finVecToNat v) false

/-- Round-trip identity: decoding `ttOfB2Circuit ℓ C` recovers `evalB2Fin C` identically. -/
theorem witnessToFinFn_ttOfB2Circuit (ℓ : Nat) (C : B2Circuit) :
    witnessToFinFn ℓ (ttOfB2Circuit ℓ C) = evalB2Fin C := by
  funext v
  unfold witnessToFinFn ttOfB2Circuit
  have hlt : finVecToNat v < 2 ^ ℓ := finVecToNat_lt v
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp [natToFinVec_finVecToNat]

/-- Prefix round-trip: if `C` computes a prefix matching `y` (`(ttOfB2Circuit ℓ C).take y.length = y`)
and `y.length = 2 ^ ℓ`, then `witnessToFinFn ℓ y = evalB2Fin C`. -/
theorem witnessToFinFn_eq_of_ttOfB2Circuit_eq {ℓ : Nat} {C : B2Circuit} {y : Word}
    (hlen : y.length = 2 ^ ℓ) (heq : (ttOfB2Circuit ℓ C).take y.length = y) :
    witnessToFinFn ℓ y = evalB2Fin C := by
  have htake : (ttOfB2Circuit ℓ C).take y.length = ttOfB2Circuit ℓ C := by
    rw [hlen, ← ttOfB2Circuit_length ℓ C, List.take_length]
  rw [htake] at heq
  rw [← heq]
  exact witnessToFinFn_ttOfB2Circuit ℓ C

/-- A witness word `y` has a `wSize`-size Boolean circuit description if there exists a well-formed
`ℓ`-input `B2Circuit` of size `≤ wSize` (`y.length ≤ 2 ^ ℓ < 2 * y.length + 2`) whose truth table
prefix of length `y.length` equals `y`. -/
def HasWitnessCircuitOfSize (wSize : Nat) (y : Word) : Prop :=
  ∃ (ℓ : Nat) (C : B2Circuit),
    y.length ≤ 2 ^ ℓ ∧ 2 ^ ℓ < 2 * y.length + 2 ∧
    C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ wSize ∧
    (ttOfB2Circuit ℓ C).take y.length = y

/-- Monotonicity of `HasWitnessCircuitOfSize` in the size bound `wSize`. -/
theorem hasWitnessCircuitOfSize_mono {w₁ w₂ : Nat} {y : Word} (h : w₁ ≤ w₂)
    (hy : HasWitnessCircuitOfSize w₁ y) : HasWitnessCircuitOfSize w₂ y := by
  obtain ⟨ℓ, C, h1, h2, hwf, hvc, hsz, htake⟩ := hy
  exact ⟨ℓ, C, h1, h2, hwf, hvc, le_trans hsz h, htake⟩

/-- **Murray–Williams Easy Witness Predicate (`HasEasyWitnesses V wSize`):**
Every yes-instance `x` of verifier `V` possesses an accepting witness `y` whose truth table is
computed by a well-formed `B2Circuit` of gate count `≤ wSize x.length`. -/
def HasEasyWitnesses (V : NDVerifier) (wSize : Nat → Nat) : Prop :=
  ∀ x : Word, V.accepts x →
    ∃ y : Word, y.length = V.witnessLen x.length ∧ V.check x y = true ∧
      HasWitnessCircuitOfSize (wSize x.length) y

/-- Monotonicity of `HasEasyWitnesses` in the witness-circuit bound `wSize`. -/
theorem hasEasyWitnesses_mono {V : NDVerifier} {w₁ w₂ : Nat → Nat}
    (h : ∀ n, w₁ n ≤ w₂ n) (hEasy : HasEasyWitnesses V w₁) :
    HasEasyWitnesses V w₂ := by
  intro x hacc
  obtain ⟨y, hlen, hchk, hcirc⟩ := hEasy x hacc
  exact ⟨y, hlen, hchk, hasWitnessCircuitOfSize_mono (h x.length) hcirc⟩

/-- **Hard-Witness Extraction Contrapositive (`exists_hard_witness_of_not_hasEasyWitnesses`):**
If `¬ HasEasyWitnesses V wSize`, then there exists an explicit yes-instance `x` of `V` such that
**every** accepting witness `y` of `V` on `x` lacks a `wSize x.length`-size circuit description. -/
theorem exists_hard_witness_of_not_hasEasyWitnesses {V : NDVerifier} {wSize : Nat → Nat}
    (hNot : ¬ HasEasyWitnesses V wSize) :
    ∃ x : Word, V.accepts x ∧
      ∀ y : Word, y.length = V.witnessLen x.length → V.check x y = true →
        ¬ HasWitnessCircuitOfSize (wSize x.length) y := by
  unfold HasEasyWitnesses at hNot
  push Not at hNot
  exact hNot

/-- Exact characterization of `¬ HasEasyWitnesses V wSize`. -/
theorem not_hasEasyWitnesses_iff (V : NDVerifier) (wSize : Nat → Nat) :
    ¬ HasEasyWitnesses V wSize ↔
      ∃ x : Word, V.accepts x ∧
        ∀ y : Word, y.length = V.witnessLen x.length → V.check x y = true →
          ¬ HasWitnessCircuitOfSize (wSize x.length) y := by
  constructor
  · exact exists_hard_witness_of_not_hasEasyWitnesses
  · rintro ⟨x, hacc, hall⟩ hEasy
    obtain ⟨y, hlen, hchk, hcirc⟩ := hEasy x hacc
    exact hall y hlen hchk hcirc

/-- **Witness-Circuit Compression Equivalence (`mw18_easy_witness_compresses_to_circuit_search`):**
Under `HasEasyWitnesses V wSize`, acceptance of `x` by `V` is equivalent to the existence of a
well-formed `B2Circuit` `C` of size `≤ wSize x.length` (on `ℓ` inputs with
`V.witnessLen x.length ≤ 2 ^ ℓ < 2 * V.witnessLen x.length + 2`) whose truncated truth table
passes `V.check x`. -/
theorem mw18_easy_witness_compresses_to_circuit_search {V : NDVerifier} {wSize : Nat → Nat}
    (hEasy : HasEasyWitnesses V wSize) (x : Word) :
    V.accepts x ↔
      ∃ (ℓ : Nat) (C : B2Circuit),
        V.witnessLen x.length ≤ 2 ^ ℓ ∧ 2 ^ ℓ < 2 * V.witnessLen x.length + 2 ∧
        C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ wSize x.length ∧
        V.check x ((ttOfB2Circuit ℓ C).take (V.witnessLen x.length)) = true := by
  constructor
  · intro hacc
    obtain ⟨y, hlen, hchk, ℓ, C, h1, h2, hwf, hvc, hsz, htake⟩ := hEasy x hacc
    rw [hlen] at h1 h2 htake
    refine ⟨ℓ, C, h1, h2, hwf, hvc, hsz, ?_⟩
    rwa [htake]
  · rintro ⟨ℓ, C, h1, _, _, _, _, hchk⟩
    refine ⟨(ttOfB2Circuit ℓ C).take (V.witnessLen x.length), ?_, hchk⟩
    rw [List.length_take, ttOfB2Circuit_length, Nat.min_eq_left h1]

/-- **Oblivious / Local-Checkable Witness Verifier (`LocalWitnessVerifier`):**
Models a succinct verifier whose witness check on input `x` of length `n` and `2 ^ ℓ`-bit witness
truth table `y` evaluates a local predicate `localCheck x r` over `m` coin/query bits `r` with
oracle access to `witnessToFinFn ℓ y`. -/
structure LocalWitnessVerifier where
  -- Log-length `ℓ(n)` of the witness truth table (`2 ^ ℓ(n)` bits).
  logWitnessLen : Nat → Nat
  -- Number of local query/randomness bits `m(n)`.
  queryBits : Nat → Nat
  -- Local check predicate querying the witness truth function `f : (Fin ℓ → Bool) → Bool`.
  localCheck : (x : Word) → (Fin (queryBits x.length) → Bool) →
    ((Fin (logWitnessLen x.length) → Bool) → Bool) → Bool

/-- Underlying `NDVerifier` obtained by checking `localCheck x r (witnessToFinFn ℓ y)` over all
`r ∈ allFinVecs (queryBits x.length)`. -/
def LocalWitnessVerifier.toNDVerifier (LV : LocalWitnessVerifier) (tBound : Nat → Nat) :
    NDVerifier where
  witnessLen n := 2 ^ LV.logWitnessLen n
  timeBound := tBound
  check x y :=
    decide (y.length = 2 ^ LV.logWitnessLen x.length) &&
      (allFinVecs (LV.queryBits x.length)).all fun r =>
        LV.localCheck x r (witnessToFinFn (LV.logWitnessLen x.length) y)

/-- **Local Witness Circuit Evaluation Equivalence (`localWitnessVerifier_circuit_iff`):**
For an `ℓ`-input `B2Circuit` `C`, `(LV.toNDVerifier tBound).check x (ttOfB2Circuit ℓ C) = true`
if and only if every local query `r : Fin (LV.queryBits x.length) → Bool` passes `LV.localCheck`
against `evalB2Fin C` directly (without materializing the `2 ^ ℓ`-bit witness string). -/
theorem localWitnessVerifier_circuit_iff (LV : LocalWitnessVerifier) (tBound : Nat → Nat)
    (x : Word) (C : B2Circuit) :
    (LV.toNDVerifier tBound).check x (ttOfB2Circuit (LV.logWitnessLen x.length) C) = true ↔
      ∀ r : Fin (LV.queryBits x.length) → Bool,
        LV.localCheck x r (evalB2Fin C) = true := by
  unfold LocalWitnessVerifier.toNDVerifier
  simp only [ttOfB2Circuit_length, decide_true, Bool.true_and, List.all_eq_true,
    witnessToFinFn_ttOfB2Circuit]
  constructor
  · intro h r
    exact h r (mem_allFinVecs (LV.queryBits x.length) r)
  · intro h r _
    exact h r

end EasyWitnesses

/-! ## Section 3: Nisan–Wigderson Generator & Derandomization on Hard Witness Truth Tables -/

section NWWitnessDerandomization

/-- Every `Nisan91AC0DesignCore.NisanDesign` satisfies `HardnessVsRandomnessNW.IsNWDesign`. -/
theorem nisanDesign_isNWDesign {m d ℓ a : Nat} (D : NisanDesign m d ℓ a) :
    IsNWDesign m d ℓ a D.sets :=
  ⟨D.card_eq, D.inter_le⟩

/-- Nisan–Wigderson pseudorandom generator instantiated with a combinatorial design `D` and the
truth function `witnessToFinFn ℓ y` of a guessed witness word `y`. -/
def mw18WitnessNWGen {m d ℓ a : Nat} (D : NisanDesign m d ℓ a) (y : Word) :
    (Fin d → Bool) → (Fin m → Bool) :=
  nwGen D.sets (witnessToFinFn ℓ y)

/-- **Witness-Table NW Hardness-to-PRG (`mw18_nw_witness_hardness_implies_prg`):**
If a combinatorial `(ℓ, a)`-design `D` has `m ≥ 1` sets in universe `Fin d` and the witness truth
function `witnessToFinFn ℓ y` is average-case hard for `B2Circuit`s of size `s + 3 * m * 2 ^ a`
with bias `1 / (invEps * m)`, then `mw18WitnessNWGen D y` fools every `m`-input `B2Circuit` of
size `≤ s` with advantage `< 1 / invEps`. -/
theorem mw18_nw_witness_hardness_implies_prg {m d ℓ a s invEps : Nat}
    (hm : 1 ≤ m) (D : NisanDesign m d ℓ a) {y : Word}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (invEps * m) (witnessToFinFn ℓ y)) :
    FoolsB2Circuits d m (mw18WitnessNWGen D y) s invEps :=
  nw_average_case_hardness_implies_prg hm (nisanDesign_isNWDesign D) hHard

/-- **Explicit Algebraic Design NW Witness PRG (`mw18_nw_polyDesign_witness_prg`):**
Instantiates `mw18_nw_witness_hardness_implies_prg` directly with `Nisan91AC0DesignCore.polyDesign`
over prime field `ZMod q` (`ℓ ≤ q`), stretching `q * q` seed bits to `q ^ (a + 1)` bits. -/
theorem mw18_nw_polyDesign_witness_prg {q ℓ a s invEps : Nat}
    (hq : Nat.Prime q) (hℓ : ℓ ≤ q) {y : Word}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * q ^ (a + 1) * 2 ^ a) (invEps * q ^ (a + 1))
      (witnessToFinFn ℓ y)) :
    FoolsB2Circuits (q * q) (q ^ (a + 1))
      (mw18WitnessNWGen (polyDesign q ℓ a hq hℓ) y) s invEps :=
  mw18_nw_witness_hardness_implies_prg
    (Nat.one_le_pow (a + 1) q hq.pos)
    (polyDesign q ℓ a hq hℓ)
    hHard

/-- **Witness-Table NW Derandomization of Local Promise-`BPP` Verifiers
(`mw18_nw_witness_derandomizes_bpp`):**
Given a combinatorial `(ℓ, a)`-design `D` (`1 ≤ m`) and a witness `y` whose truth function is
average-case hard for `B2Circuit`s of size `s + 3 * m * 2 ^ a` with bias `1 / (6 * m)`, averaging
over all `2 ^ d` seeds of `mw18WitnessNWGen D y` deterministically decides every size-`s`
promise-`BPP` verifier circuit `C` on every promise input `x`. -/
theorem mw18_nw_witness_derandomizes_bpp {n m d ℓ a s : Nat}
    (hm : 1 ≤ m) (D : NisanDesign m d ℓ a) {y : Word}
    (hHard : IsAvgCaseHardB2 ℓ (s + 3 * m * 2 ^ a) (6 * m) (witnessToFinFn ℓ y))
    {C : B2Circuit} {prom : (Fin n → Bool) → Prop} {target : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C prom target) (hCs : C.size ≤ s) :
    ∀ x : Fin n → Bool, prom x → derandBPP n d m (mw18WitnessNWGen D y) C x = target x :=
  nw_hardness_derandomizes_circuit_bpp hm (nisanDesign_isNWDesign D) hHard hCs hBPP

/-- **NW Distinguisher Reconstructs Small Witness-Approximating Circuit
(`mw18_nw_distinguisher_reconstructs_witness_circuit`):**
Contrapositive of witness-table fooling: if a well-formed `m`-input `B2Circuit` distinguisher `D_c`
separates `mw18WitnessNWGen D y` from the uniform distribution on `{0, 1}^m` with advantage
`≥ 1 / invEps`, then Nisan–Wigderson reconstruction explicitly builds an `ℓ`-input `B2Circuit`
of size `≤ D_c.size + 3 * m * 2 ^ a` computing `witnessToFinFn ℓ y` on at least
`1 / 2 + 1 / (invEps * m)` of `{0, 1}^ℓ`. -/
theorem mw18_nw_distinguisher_reconstructs_witness_circuit {m d ℓ a invEps : Nat}
    (hm : 1 ≤ m) (D : NisanDesign m d ℓ a) (y : Word) {D_c : B2Circuit}
    (hDwf : D_c.WellFormed) (hDvc : D_c.varCount = m)
    (hDist : DistinguishesWithInvAdv d m (mw18WitnessNWGen D y) (evalB2Fin D_c) invEps) :
    ∃ C : B2Circuit,
      C.WellFormed ∧ C.varCount = ℓ ∧ C.size ≤ D_c.size + 3 * m * 2 ^ a ∧
      (invEps * m) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤
        2 * (invEps * m) * agreeCount ℓ (evalB2Fin C) (witnessToFinFn ℓ y) :=
  nw_distinguisher_yields_small_circuit hm (nisanDesign_isNWDesign D) (witnessToFinFn ℓ y)
    hDwf hDvc hDist

/-- **Worst-Case-to-Average-Case Witness Encoder (`WorstToAvgWitnessEncoding`):**
Encapsulates local list-decodable error-correcting encoding (such as Sudans / Impagliazzo–Wigderson
Reed–Muller + Hadamard encoding) lifting worst-case hardness (`¬ HasWitnessCircuitOfSize wSize y`)
to average-case hardness `IsAvgCaseHardB2 ℓ_enc s_avg invBias` of the encoded witness `encode y`. -/
structure WorstToAvgWitnessEncoding (ℓ_enc wSize s_avg invBias : Nat) where
  -- Maps a witness word `y` to its error-corrected truth-table word of length `2 ^ ℓ_enc`.
  encode : Word → Word
  -- Encoded truth table has exact length `2 ^ ℓ_enc`.
  encode_length : ∀ y : Word, (encode y).length = 2 ^ ℓ_enc
  -- List-decoding contrapositive: any `s_avg`-size `(1/2 + 1/invBias)`-approximator for
  -- `encode y` yields an exact `wSize`-size `B2Circuit` for `y`.
  hard_lift : ∀ y : Word, ¬ HasWitnessCircuitOfSize wSize y →
    IsAvgCaseHardB2 ℓ_enc s_avg invBias (witnessToFinFn ℓ_enc (encode y))

/-- **End-to-End Worst-Case Hard Witness Derandomizes Local Promise-`BPP` Verifiers
(`mw18_worst_case_hard_witness_derandomizes_bpp`):**
Combining a `WorstToAvgWitnessEncoding` with an `(ℓ_enc, a)`-combinatorial design `D`, any witness
`y` lacking a `wSize`-size circuit description yields an explicit NW PRG on `enc.encode y` that
deterministically derandomizes every size-`s` promise-`BPP` circuit on `m` random bits. -/
theorem mw18_worst_case_hard_witness_derandomizes_bpp {n m d ℓ_enc a wSize s : Nat}
    (hm : 1 ≤ m) (D : NisanDesign m d ℓ_enc a)
    (enc : WorstToAvgWitnessEncoding ℓ_enc wSize (s + 3 * m * 2 ^ a) (6 * m))
    {y : Word} (hHard : ¬ HasWitnessCircuitOfSize wSize y)
    {C : B2Circuit} {prom : (Fin n → Bool) → Prop} {target : (Fin n → Bool) → Bool}
    (hBPP : IsPromiseBPPCircuit n m C prom target) (hCs : C.size ≤ s) :
    ∀ x : Fin n → Bool, prom x →
      derandBPP n d m (mw18WitnessNWGen D (enc.encode y)) C x = target x :=
  mw18_nw_witness_derandomizes_bpp hm D (enc.hard_lift y hHard) hBPP hCs

/-- Helper: if `g` and `f` agree identically on `Fin ℓ → Bool`, then `agreeCount ℓ g f = 2 ^ ℓ`. -/
theorem agreeCount_eq_two_pow_of_eq {ℓ : Nat} {g f : (Fin ℓ → Bool) → Bool}
    (heq : ∀ v : Fin ℓ → Bool, g v = f v) :
    agreeCount ℓ g f = 2 ^ ℓ := by
  unfold agreeCount
  have hfilt : (allFinVecs ℓ).filter (fun x => g x == f x) = allFinVecs ℓ := by
    apply List.filter_eq_self.mpr
    intro x _
    simp [heq x]
  rw [hfilt, allFinVecs_length]

/-- **Average-Case Hardness Implies Worst-Case Circuit Lower Bound on Power-of-Two Witnesses:**
If `y.length = 2 ^ ℓ` and `witnessToFinFn ℓ y` is average-case hard for `B2Circuit`s of size `s`
with inverse bias `invBias ≥ 2`, then no `s`-size `B2Circuit` computes `y` as its `2 ^ ℓ`-bit
truth table. -/
theorem not_exact_circuit_of_avgCaseHard {ℓ s invBias : Nat} {y : Word}
    (hinv : 2 ≤ invBias) (hlen : y.length = 2 ^ ℓ)
    (hHard : IsAvgCaseHardB2 ℓ s invBias (witnessToFinFn ℓ y)) :
    ∀ C : B2Circuit, C.WellFormed → C.varCount = ℓ → C.size ≤ s →
      (ttOfB2Circuit ℓ C).take y.length ≠ y := by
  intro C hwf hvc hsz htake
  have hfn : witnessToFinFn ℓ y = evalB2Fin C :=
    witnessToFinFn_eq_of_ttOfB2Circuit_eq hlen htake
  have hagree : agreeCount ℓ (evalB2Fin C) (witnessToFinFn ℓ y) = 2 ^ ℓ :=
    agreeCount_eq_two_pow_of_eq (fun v => (congrFun hfn v).symm)
  apply hHard C hwf hvc hsz
  rw [hagree]
  have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  nlinarith

end NWWitnessDerandomization

/-! ## Section 4: Žák Delayed-Diagonalization Intervals & Nondeterministic Time Hierarchy -/

section ZakDelayedDiagonalization

/-- One step of a Žák delayed-diagonalization interval chain, advancing by `g n + n + 1`. -/
def zakStep (g : Nat → Nat) (n : Nat) : Nat :=
  g n + n + 1

/-- Iterated Žák interval endpoints starting from `base`. -/
def zakChain (g : Nat → Nat) (base : Nat) : Nat → Nat
  | 0 => base
  | k + 1 => zakStep g (zakChain g base k)

/-- Each step of `zakChain` strictly increases the input length. -/
theorem zakChain_lt_succ (g : Nat → Nat) (base k : Nat) :
    zakChain g base k < zakChain g base (k + 1) := by
  simp only [zakChain, zakStep]
  omega

/-- `zakChain g base` is strictly monotone in the step index `k`. -/
theorem zakChain_strictMono (g : Nat → Nat) (base : Nat) :
    StrictMono (zakChain g base) := by
  intro i j hij
  induction hij with
  | refl => exact zakChain_lt_succ g base i
  | step _ ih => exact lt_trans ih (zakChain_lt_succ g base _)

/-- Linear growth lower bound `base + k ≤ zakChain g base k`. -/
theorem zakChain_ge_add (g : Nat → Nat) (base : Nat) :
    ∀ k : Nat, base + k ≤ zakChain g base k
  | 0 => by simp [zakChain]
  | k + 1 => by
      have ih := zakChain_ge_add g base k
      simp only [zakChain, zakStep]
      omega

/-- **Žák Delayed-Diagonalization Telescoping Contradiction (`zak_delayed_diag_contradiction`):**
On any non-empty interval `[a, b]` (`a < b`), if a language `L : Nat → Bool` simulates a
purported `NTIME(t₁)` decider `sim` with a `+1` length shift on `[a, b - 1]`
(`∀ m, a ≤ m → m < b → L m = sim (m + 1)`) and complements `sim a` at the top boundary `b`
(`L b = !(sim a)`), then `sim` cannot agree with `L` across `[a, b]`. -/
theorem zak_delayed_diag_contradiction {a b : Nat} (hab : a < b)
    (L sim : Nat → Bool)
    (hshift : ∀ m : Nat, a ≤ m → m < b → L m = sim (m + 1))
    (hboundary : L b = !(sim a)) :
    ¬ (∀ m : Nat, a ≤ m → m ≤ b → sim m = L m) := by
  intro hagree
  have htele : ∀ d : Nat, a + d ≤ b → sim (a + d) = sim a := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hle
        have hlt : a + d < b := by omega
        have h1 : sim (a + d) = L (a + d) := hagree (a + d) (by omega) (by omega)
        have h2 : L (a + d) = sim (a + d + 1) := hshift (a + d) (by omega) hlt
        have h3 : sim (a + d) = sim a := ih (by omega)
        rw [← Nat.add_assoc, ← h2, ← h1, h3]
  have htop : sim b = sim a := by
    have h := htele (b - a) (by omega)
    rwa [Nat.add_sub_of_le (le_of_lt hab)] at h
  have htopL : sim b = L b := hagree b (le_of_lt hab) (le_refl b)
  rw [htop, hboundary] at htopL
  cases h : sim a <;> simp [h] at htopL

/-- **Abstract Nondeterministic Time Hierarchy Gap (`NTimeHierarchyGap tSmall tBig`):**
Packages a concrete separating language `sepLang ∈ InNTIME tBig \ InNTIME tSmall` (justified
in complexity theory by Žák's 1983 delayed-diagonalization theorem whenever
`tSmall (n + 1) = o(tBig n)`). -/
structure NTimeHierarchyGap (tSmall tBig : Nat → Nat) where
  -- Separating language witnessing `NTIME(tSmall) ⊊ NTIME(tBig)`.
  sepLang : Word → Bool
  -- `sepLang` lies in `InNTIME tBig`.
  in_big : InNTIME tBig sepLang
  -- `sepLang` does not lie in `InNTIME tSmall`.
  not_in_small : ¬ InNTIME tSmall sepLang

/-- **Strict Quasi-Polynomial Time-Bound Separation (`quasipoly_gap_strict`):**
For every `k ≥ 1` and multiplicative overhead `c`, eventually
`c * quasipolyBound k (n + 1) + c < quasipolyBound (k + 1) n`, verifying the exact growth
condition for Žák's Nondeterministic Time Hierarchy inside `NQP`. -/
theorem quasipoly_gap_strict (k c : Nat) (hk : 1 ≤ k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, c * quasipolyBound k (n + 1) + c < quasipolyBound (k + 1) n := by
  let L := max (c + 3) (2 ^ k + 4)
  refine ⟨2 ^ (2 * L), fun n hn => ?_⟩
  have hlog_ge : 2 * L ≤ log2Shift n := by
    unfold log2Shift
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  have hlog_succ : log2Shift (n + 1) ≤ log2Shift n + 1 := by
    unfold log2Shift
    have hlt : n + 1 + 2 < 2 ^ (Nat.log2 (n + 2) + 2) := by
      have h := lt_two_pow_log2Shift_succ n
      unfold log2Shift at h
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hle : Nat.log2 (n + 1 + 2) < Nat.log2 (n + 2) + 2 :=
      (Nat.log2_lt (by omega)).mpr hlt
    omega
  -- Prove `(log2Shift n + 1) ^ k ≤ 2 ^ k * (log2Shift n) ^ k`? Wait, we want smaller:
  -- `(m + 1) ^ k ≤ 2 * m ^ k` when `m ≥ 2 * k`! Use the clean Bernoulli helper!
  have hbern : ∀ (m r : Nat), r ≤ m → (m + 1) ^ r * (m - r) ≤ m ^ (r + 1) := by
    intro m r
    induction r with
    | zero => intro _; simp
    | succ r ihr =>
        intro hr
        have hmul : (m + 1) * (m - (r + 1)) ≤ m * (m - r) := by
          have hsub : m - r = (m - (r + 1)) + 1 := by omega
          have hle : m - (r + 1) ≤ m := Nat.sub_le m (r + 1)
          rw [hsub]; nlinarith
        calc (m + 1) ^ (r + 1) * (m - (r + 1))
            = (m + 1) ^ r * ((m + 1) * (m - (r + 1))) := by ring
          _ ≤ (m + 1) ^ r * (m * (m - r)) := Nat.mul_le_mul_left _ hmul
          _ = m * ((m + 1) ^ r * (m - r)) := by ring
          _ ≤ m * m ^ (r + 1) := Nat.mul_le_mul_left _ (ihr (by omega))
          _ = m ^ (r + 2) := by ring
  set m := log2Shift n
  have hk_lt_2k : k < 2 ^ k := lt_two_pow_self k
  have hm_ge_2k : 2 * k ≤ m := by omega
  have hratio : (m + 1) ^ k ≤ 2 * m ^ k := by
    have hb := hbern m k (by omega)
    have hm2 : m ≤ 2 * (m - k) := by omega
    have h1 : (m + 1) ^ k * m ≤ (m + 1) ^ k * (2 * (m - k)) := Nat.mul_le_mul_left _ hm2
    have h2 : (m + 1) ^ k * (2 * (m - k)) ≤ 2 * m ^ (k + 1) := by
      calc (m + 1) ^ k * (2 * (m - k))
          = 2 * ((m + 1) ^ k * (m - k)) := by ring
        _ ≤ 2 * m ^ (k + 1) := Nat.mul_le_mul_left 2 hb
    have h3 : (m + 1) ^ k * m ≤ (2 * m ^ k) * m := by
      have : 2 * m ^ (k + 1) = (2 * m ^ k) * m := by ring
      omega
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hpow_succ : (log2Shift (n + 1)) ^ k ≤ 2 * m ^ k :=
    le_trans (Nat.pow_le_pow_left hlog_succ k) hratio
  have hc_lt : c + 1 < 2 ^ m := by
    have h1 : c + 1 < m := by omega
    exact lt_trans h1 (lt_two_pow_self m)
  have hmk_ge : m ≤ m ^ k := by
    calc m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk
  have hexp_gap : m + 2 * m ^ k + 1 ≤ m ^ (k + 1) := by
    have hm_ge4 : 4 ≤ m := by omega
    have hpow_eq : m ^ (k + 1) = m * m ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_eq]
    have : 4 * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ hm_ge4
    omega
  have hqp_succ_le : quasipolyBound k (n + 1) ≤ 2 ^ (2 * m ^ k) :=
    Nat.pow_le_pow_right (by decide) hpow_succ
  have hqp_ge_c : c + 1 ≤ quasipolyBound k (n + 1) := by
    have h1 : 2 ^ m ≤ quasipolyBound k n :=
      Nat.pow_le_pow_right (by decide) hmk_ge
    have h2 : quasipolyBound k n ≤ quasipolyBound k (n + 1) :=
      quasipolyBound_mono_n k (Nat.le_succ n)
    omega
  have hqp_ge1 : 1 ≤ quasipolyBound k (n + 1) := Nat.one_le_two_pow
  have htot : c * quasipolyBound k (n + 1) + c < (c + 1) * quasipolyBound k (n + 1) := by
    have : (c + 1) * quasipolyBound k (n + 1) =
        c * quasipolyBound k (n + 1) + quasipolyBound k (n + 1) := by ring
    omega
  have hmul_lt : (c + 1) * quasipolyBound k (n + 1) < 2 ^ (m + 2 * m ^ k) := by
    calc (c + 1) * quasipolyBound k (n + 1)
        < 2 ^ m * quasipolyBound k (n + 1) := Nat.mul_lt_mul_of_pos_right hc_lt hqp_ge1
      _ ≤ 2 ^ m * 2 ^ (2 * m ^ k) := Nat.mul_le_mul_left _ hqp_succ_le
      _ = 2 ^ (m + 2 * m ^ k) := (Nat.pow_add 2 _ _).symm
  have hstep : 2 ^ (m + 2 * m ^ k) < 2 ^ (m + 2 * m ^ k + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hfinal : 2 ^ (m + 2 * m ^ k + 1) ≤ quasipolyBound (k + 1) n :=
    Nat.pow_le_pow_right (by decide) hexp_gap
  omega

end ZakDelayedDiagonalization

/-! ## Section 5: Murray–Williams Bootstrapped Easy Witness Lemmas for `NP` and `NQP` -/

section MurrayWilliamsEasyWitness

/-- **Murray–Williams Bootstrapping & Witness-Compression Simulation Package (`MW18BootstrapSpec`):**
Encapsulates the uniform `P`-uniform circuit + NW-hard-witness PCP derandomization step from
Murray–Williams (`2018`/`2020`): if `NTIME(tBig) ⊆ SIZE(sCirc)` AND a verifier `V` violates
`HasEasyWitnesses V wSize` (yielding a yes-instance `x₀` whose every accepting witness has circuit
complexity `> wSize |x₀|`), then guessing a hard witness of `V` on `x₀` and running the NW
derandomizer against a `P`-uniform local verifier simulates every language in `NTIME(tBig)` inside
`NTIME(tSmall)`. -/
structure MW18BootstrapSpec (tSmall tBig sCirc wSize : Nat → Nat) (V : NDVerifier) where
  -- Uniform simulation step: circuit upper bound + existence of a hard-witness instance for `V`
  -- collapses `InNTIME tBig` into `InNTIME tSmall`.
  hardWitness_collapses_ntime :
    (∀ L : Word → Bool, InNTIME tBig L → InCircuitSize sCirc L) →
    (∃ x : Word, V.accepts x ∧
      ∀ y : Word, y.length = V.witnessLen x.length → V.check x y = true →
        ¬ HasWitnessCircuitOfSize (wSize x.length) y) →
    ∀ L : Word → Bool, InNTIME tBig L → InNTIME tSmall L

/-- **General Murray–Williams Bootstrapped Easy Witness Lemma (`mw18_easy_witness_lemma_general`):**
Suppose:
1. `NTIME(tBig) ⊆ SIZE(sCirc)`,
2. `boot : MW18BootstrapSpec tSmall tBig sCirc wSize V` (NW hard-witness derandomization collapses
   `NTIME(tBig)` into `NTIME(tSmall)` whenever `V` lacks `wSize`-easy witnesses), and
3. `hier : NTimeHierarchyGap tSmall tBig` (Žák Nondeterministic Time Hierarchy separating
   `NTIME(tSmall)` from `NTIME(tBig)`).

Then `V` MUST have `wSize`-size witness circuits on every yes-instance (`HasEasyWitnesses V wSize`). -/
theorem mw18_easy_witness_lemma_general {tSmall tBig sCirc wSize : Nat → Nat} {V : NDVerifier}
    (hCollapse : ∀ L : Word → Bool, InNTIME tBig L → InCircuitSize sCirc L)
    (boot : MW18BootstrapSpec tSmall tBig sCirc wSize V)
    (hier : NTimeHierarchyGap tSmall tBig) :
    HasEasyWitnesses V wSize := by
  by_contra hNotEasy
  have hHard := exists_hard_witness_of_not_hasEasyWitnesses hNotEasy
  have hSim := boot.hardWitness_collapses_ntime hCollapse hHard
  exact hier.not_in_small (hSim hier.sepLang hier.in_big)

/-- **Murray–Williams (`2018`/`2020`) Easy Witness Lemma for `NP` (`mw18_easy_witness_lemma_np`):**
Under `NP ⊆ SIZE(polyBound c_s k_s)` (polynomial-size circuits for `NP`), together with a
polynomial-time hierarchy gap `NTimeHierarchyGap (polyBound c₁ k₁) (polyBound c₂ k₂)` and the
Murray–Williams NW hard-witness bootstrap `MW18BootstrapSpec`, every `NP` verifier `V` admits
polynomial-size `polyBound c_w k_w` witness circuits (`HasEasyWitnesses V (polyBound c_w k_w)`). -/
theorem mw18_easy_witness_lemma_np
    {c₁ k₁ c₂ k₂ c_s k_s c_w k_w : Nat} {V : NDVerifier}
    (hNPInSize : ∀ L : Word → Bool, InNP L → InCircuitSize (polyBound c_s k_s) L)
    (boot : MW18BootstrapSpec (polyBound c₁ k₁) (polyBound c₂ k₂)
      (polyBound c_s k_s) (polyBound c_w k_w) V)
    (hier : NTimeHierarchyGap (polyBound c₁ k₁) (polyBound c₂ k₂)) :
    HasEasyWitnesses V (polyBound c_w k_w) :=
  mw18_easy_witness_lemma_general
    (fun L hL => hNPInSize L ⟨c₂, k₂, hL⟩)
    boot hier

/-- **Murray–Williams (`2018`/`2020`) Easy Witness Lemma for `NQP` (`mw18_easy_witness_lemma_nqp`):**
Under `NQP ⊆ SIZE(quasipolyBound k_s)` (quasi-polynomial-size circuits for `NQP`), together with a
quasi-polynomial hierarchy gap `NTimeHierarchyGap (quasipolyBound k₁) (quasipolyBound k₂)` and the
Murray–Williams NW hard-witness bootstrap `MW18BootstrapSpec`, every `NQP` verifier `V` admits
quasi-polynomial-size `quasipolyBound k_w` witness circuits
(`HasEasyWitnesses V (quasipolyBound k_w)`). -/
theorem mw18_easy_witness_lemma_nqp
    {k₁ k₂ k_s k_w : Nat} {V : NDVerifier}
    (hNQPInSize : ∀ L : Word → Bool, InNQP L → InCircuitSize (quasipolyBound k_s) L)
    (boot : MW18BootstrapSpec (quasipolyBound k₁) (quasipolyBound k₂)
      (quasipolyBound k_s) (quasipolyBound k_w) V)
    (hier : NTimeHierarchyGap (quasipolyBound k₁) (quasipolyBound k₂)) :
    HasEasyWitnesses V (quasipolyBound k_w) :=
  mw18_easy_witness_lemma_general
    (fun L hL => hNQPInSize L ⟨k₂, hL⟩)
    boot hier

/-- **Unconditional Easy-vs-Hard Witness Dichotomy (`mw18_hard_witness_or_easy_witness_dichotomy`):**
For every clocked verifier `V` and witness-circuit size bound `wSize`, unconditionally either:
- `HasEasyWitnesses V wSize` (every yes-instance has a `wSize`-compressed witness circuit), OR
- There exists an explicit yes-instance `x` of `V` whose every accepting witness escapes
  `HasWitnessCircuitOfSize (wSize x.length)`. -/
theorem mw18_hard_witness_or_easy_witness_dichotomy (V : NDVerifier) (wSize : Nat → Nat) :
    HasEasyWitnesses V wSize ∨
      ∃ x : Word, V.accepts x ∧
        ∀ y : Word, y.length = V.witnessLen x.length → V.check x y = true →
          ¬ HasWitnessCircuitOfSize (wSize x.length) y := by
  by_cases h : HasEasyWitnesses V wSize
  · exact Or.inl h
  · exact Or.inr (exists_hard_witness_of_not_hasEasyWitnesses h)

end MurrayWilliamsEasyWitness

end PNP.MW18EasyWitnessForNPAndNQPCore
