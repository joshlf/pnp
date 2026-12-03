/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.Cai89RandomOraclePSPACEvsPHTheorem
import PNP.SelfReduciblePSPACE

/-!
# Atlas: A Random Oracle Separates `PSPACE` from `PH` (Cai 1989)

This capstone collects, in four pillars, the formalization of Jin-Yi Cai, *With probability
one, a random oracle separates `PSPACE` from the polynomial-time hierarchy*, J. Comput. System
Sci. 38(1):68–85, 1989 (preliminary version STOC 1986, pp. 21–29), and links it to published
modules of this library.

1. **`AC0ParityCorrelation`** (`PNP.Cai89AC0ParityCorrelationCore`): small constant-depth
   circuits agree with `PARITY` on at most a `7 / 8` fraction of inputs; restrictions with a
   free variable leave parity perfectly balanced; formulas compile to `AC0Circuit`s.
2. **`PHOracleToAC0`** (`PNP.Cai89PHToAC0OracleCore`): every `Σ_k^{P,A}` machine becomes, on
   each oracle slice, a depth-`(k + 2)` quasipolynomial-size circuit over the slice bits; on all
   large slices it is correct for at most a `7 / 8` fraction of slice assignments; the parity
   language is decided in linear space.
3. **`MeasureOnePSPACEvsPH`** (`PNP.Cai89RandomOraclePSPACEvsPHTheorem`): under the uniform
   product measure on Cantor space, each machine succeeds on a null set, so with probability one
   `PSPACE^A ⊄ PH^A`, and in particular `P^A ≠ PSPACE^A` and `NP^A ≠ PSPACE^A`.
4. **`PublishedAC0AndPSPACEBridges`**: the average-case bound recovers worst-case lower bounds of
   the kind proved in `PNP.AC0ParityLowerBound` (whose `parity_not_in_AC0` is restated here); the
   published relativized classes of `PNP.OracleComplexityClasses` (`InPA ⊆ InNPA`) sit inside the
   polynomial hierarchy used here; and the unrelativized `TQBF` predicate of
   `PNP.SelfReduciblePSPACE` is primitive recursive, a reminder that the probability-one
   separation is a relativized statement that leaves unrelativized `P` vs `PSPACE` open.
-/

namespace PNP.RandomOraclePSPACEvsPHCai89Atlas

open MeasureTheory
open PNP.Cai89AC0ParityCorrelationCore PNP.Cai89PHToAC0OracleCore
open PNP.Cai89RandomOraclePSPACEvsPHTheorem PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length)

/-! ## Pillar 1: Average-Case `AC⁰` Parity Correlation -/

/-- Pillar 1: the average-case parity correlation bound for circuits and formulas, and perfect
balance of parity under restrictions. -/
structure AC0ParityCorrelation : Prop where
  -- Circuits of depth `d` with `8 * size ≤ 3 ^ ℓ` and `16 * ((2ℓ) ^ d + 1) ^ 2 ≤ N + 1` agree with
  -- parity on at most `7 / 8` of `{0,1}^N`.
  circuit : ∀ (N ℓ : Nat) (C : AC0Circuit), 1 ≤ ℓ → C.WellFormed → C.varCount = N →
    16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1 → 8 * C.gates.length ≤ 3 ^ ℓ →
    8 * ((wordsOfLen N).filter (fun x => C.eval x == parityWord x)).length ≤ 7 * 2 ^ N
  -- The same bound for formulas.
  formula : ∀ (N ℓ : Nat) (f : Fml), 1 ≤ ℓ → f.varsLt N = true →
    16 * ((2 * ℓ) ^ f.depth + 1) ^ 2 ≤ N + 1 → 8 * f.size ≤ 3 ^ ℓ →
    8 * ((wordsOfLen N).filter (fun x => f.eval x == parityWord x)).length ≤ 7 * 2 ^ N
  -- Restrictions with a free variable leave parity perfectly balanced.
  balanced : ∀ (ρ : Restriction), 1 ≤ ρ.stars → ∀ b : Bool,
    2 * restrictedParityCount ρ b = 2 ^ ρ.stars
  -- Formula compilation preserves semantics, size and depth, and yields well-formed circuits.
  compile : ∀ (N : Nat) (f : Fml), f.varsLt N = true →
    (f.toCircuit N).WellFormed ∧ (f.toCircuit N).gates.length = f.size ∧
      (f.toCircuit N).depth ≤ f.depth ∧ ∀ x, (f.toCircuit N).eval x = f.eval x

/-- Pillar 1 holds. -/
theorem ac0ParityCorrelation : AC0ParityCorrelation where
  circuit N ℓ C hℓ hwf hvc hdeg hsz := cai89_ac0_parity_correlation N ℓ hℓ C hwf hvc hdeg hsz
  formula N ℓ f hℓ hv hdeg hsz := fml_parity_agreement_le N ℓ hℓ f hv hdeg hsz
  balanced ρ hρ b := restriction_constant_agreement_half ρ hρ b
  compile N f hv := ⟨Fml.toCircuit_wellFormed N f hv, Fml.toCircuit_size N f,
    Fml.toCircuit_depth_le N f, Fml.toCircuit_eval N f⟩

/-! ## Pillar 2: From `Σ_k^{P,A}` Machines to Constant-Depth Circuits -/

/-- Pillar 2: locality, slice compilation, the per-slice error bound, and the `PSPACE` upper
bound. -/
structure PHOracleToAC0 : Prop where
  -- Countably many machines.
  countable : Countable SigmaMachine
  -- Runs on inputs of length `n` only read oracle words shorter than `sigmaFuelBound M n`.
  locality : ∀ (M : SigmaMachine) (A A' : Word → Bool) (x : Word),
    (∀ q : Word, q.length < sigmaFuelBound M x.length → A q = A' q) →
      sigmaAccept M A x = sigmaAccept M A' x
  -- Exact compilation of acceptance on `1^n` into a slice circuit.
  compile : ∀ (M : SigmaMachine) (n : Nat) (ω : Nat → Bool),
    ∃ C : AC0Circuit, C.WellFormed ∧ C.varCount = 2 ^ n ∧ C.depth ≤ M.alternations + 2 ∧
      C.gates.length ≤ 2 ^ sigmaSizeExp M n ∧
      ∀ x, C.eval x = sigmaAccept M (oracleOf (splice ω n x)) (List.replicate n true)
  -- On all sufficiently large slices, at most `7 / 8` of slice assignments make `M` correct.
  sliceError : ∀ M : SigmaMachine, ∃ n0, ∀ n ≥ n0, ∀ ω : Nat → Bool,
    8 * ((wordsOfLen (2 ^ n)).filter (fun x =>
      sigmaAccept M (oracleOf (splice ω n x)) (List.replicate n true) ==
        oddParityLang (splice ω n x) (List.replicate n true))).length ≤ 7 * 2 ^ (2 ^ n)
  -- The parity language is decided in linear space for every oracle.
  pspace : ∀ ω : Nat → Bool, InCounterPSPACEA (oracleOf ω) (oddParityLang ω)

/-- Pillar 2 holds. -/
theorem phOracleToAC0 : PHOracleToAC0 where
  countable := inferInstance
  locality := sigmaAccept_congr
  compile := ph_machine_to_ac0_circuit
  sliceError M := by
    obtain ⟨n0, h0⟩ := goodSlice_eventually M
    exact ⟨n0, fun n hn ω => cai89_single_slice_error M n (h0 n hn) ω⟩
  pspace := oddParityLang_inCounterPSPACE

/-! ## Pillar 3: The Probability-One Separation -/

/-- Pillar 3: the uniform random oracle, measure zero per machine, and the probability-one
separations. -/
structure MeasureOnePSPACEvsPH : Prop where
  -- The random oracle is a probability measure.
  probability : IsProbabilityMeasure oracleMeasure
  -- Each machine decides the parity language on a null set of oracles.
  machineNull : ∀ M : SigmaMachine,
    oracleMeasure {ω | ∀ x, sigmaAccept M (oracleOf ω) x = oddParityLang ω x} = 0
  -- With probability one, the parity language is in `PSPACE^ω` but not in `PH^ω`.
  pspaceNotPH : oracleMeasure {ω | InCounterPSPACEA (oracleOf ω) (oddParityLang ω) ∧
    ¬ InPHA (oracleOf ω) (oddParityLang ω)} = 1
  -- With probability one, `P^ω ≠ PSPACE^ω`.
  pNePSPACE : oracleMeasure {ω | ∃ L : Word → Bool, InCounterPSPACEA (oracleOf ω) L ∧
    ¬ OracleComplexityClasses.InPA (oracleOf ω) L} = 1
  -- With probability one, `NP^ω ≠ PSPACE^ω`.
  npNePSPACE : oracleMeasure {ω | ∃ L : Word → Bool, InCounterPSPACEA (oracleOf ω) L ∧
    ¬ OracleComplexityClasses.InNPA (oracleOf ω) L} = 1
  -- Some oracle separates `PSPACE` from `PH`.
  exists_separating : ∃ ω : Nat → Bool, ∃ L : Word → Bool,
    InCounterPSPACEA (oracleOf ω) L ∧ ¬ InPHA (oracleOf ω) L

/-- Pillar 3 holds. -/
theorem measureOnePSPACEvsPH : MeasureOnePSPACEvsPH where
  probability := inferInstance
  machineNull := measure_machine_decides_null
  pspaceNotPH := cai89_random_oracle_pspace_neq_ph_ae
  pNePSPACE := cai89_random_oracle_p_neq_pspace
  npNePSPACE := cai89_random_oracle_np_neq_pspace
  exists_separating := exists_oracle_pspace_not_subset_ph

/-! ## Pillar 4: Bridges to Published Modules -/

/-- The average-case bound implies a worst-case lower bound: under the hypotheses of the
correlation theorem, no circuit computes parity on all of `{0,1}^N`. -/
theorem worst_case_of_average_case (N ℓ : Nat) (hℓ : 1 ≤ ℓ) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = N)
    (hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1) (hsize : 8 * C.gates.length ≤ 3 ^ ℓ) :
    ¬ (∀ x ∈ wordsOfLen N, C.eval x = parityWord x) := by
  intro hall
  have h := cai89_ac0_parity_correlation N ℓ hℓ C hwf hvc hdeg hsize
  have hf : (wordsOfLen N).filter (fun x => C.eval x == parityWord x) = wordsOfLen N :=
    List.filter_eq_self.mpr (fun x hx => by simp [hall x hx])
  rw [hf, wordsOfLen_length] at h
  have : 0 < 2 ^ N := Nat.two_pow_pos N
  omega

/-- Pillar 4: bridges to `PNP.AC0ParityLowerBound`, `PNP.OracleComplexityClasses` and
`PNP.SelfReduciblePSPACE`. -/
structure PublishedAC0AndPSPACEBridges : Prop where
  -- Average-case hardness implies worst-case hardness.
  worstCase : ∀ (N ℓ : Nat) (C : AC0Circuit), 1 ≤ ℓ → C.WellFormed → C.varCount = N →
    16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1 → 8 * C.gates.length ≤ 3 ^ ℓ →
      ¬ (∀ x ∈ wordsOfLen N, C.eval x = parityWord x)
  -- The published asymptotic statement `PARITY ∉ AC⁰`.
  parityNotInAC0 : ∀ (d A k : Nat) (C : Nat → AC0Circuit), (∀ n, (C n).WellFormed) →
    (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = parityWord x)
  -- Published `P^A ⊆ NP^A`.
  pSubNP : ∀ A L : Word → Bool, OracleComplexityClasses.InPA A L →
    OracleComplexityClasses.InNPA A L
  -- Published `NP^A ⊆ PH^A` (as `Σ_1^{P,A}`).
  npSubPH : ∀ A L : Word → Bool, OracleComplexityClasses.InNPA A L → InPHA A L
  -- Published `P^A ⊆ PH^A` (as `Σ_0^{P,A}`).
  pSubPH : ∀ A L : Word → Bool, OracleComplexityClasses.InPA A L → InPHA A L
  -- The unrelativized `TQBF` predicate is primitive recursive.
  tqbfPrimrec : Primrec SelfReduciblePSPACE.qbfWord

/-- Pillar 4 holds. -/
theorem publishedAC0AndPSPACEBridges : PublishedAC0AndPSPACEBridges where
  worstCase N ℓ C hℓ hwf hvc hdeg hsz := worst_case_of_average_case N ℓ hℓ C hwf hvc hdeg hsz
  parityNotInAC0 := parity_not_in_AC0
  pSubNP _ _ h := OracleComplexityClasses.inPA_imp_inNPA h
  npSubPH _ _ h := inNPA_imp_inPHA h
  pSubPH _ _ h := inPA_imp_inPHA h
  tqbfPrimrec := SelfReduciblePSPACE.qbfWord_primrec

/-! ## Capstone -/

/-- All four pillars of the Cai 1989 formalization hold. -/
theorem cai89_four_pillar_atlas :
    AC0ParityCorrelation ∧ PHOracleToAC0 ∧ MeasureOnePSPACEvsPH ∧ PublishedAC0AndPSPACEBridges :=
  ⟨ac0ParityCorrelation, phOracleToAC0, measureOnePSPACEvsPH, publishedAC0AndPSPACEBridges⟩

/-- Headline statement: with probability one over a uniformly random oracle `A`, the parity
language is in `PSPACE^A` and not in `PH^A`; hence `PSPACE^A ⊄ PH^A` almost surely. -/
theorem cai89_headline :
    oracleMeasure {ω | InCounterPSPACEA (oracleOf ω) (oddParityLang ω) ∧
      ¬ InPHA (oracleOf ω) (oddParityLang ω)} = 1 :=
  cai89_random_oracle_pspace_neq_ph_ae

end PNP.RandomOraclePSPACEvsPHCai89Atlas
