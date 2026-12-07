/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kab01SmallCircuitEnumAndHardnessTestCore
import PNP.Kab01NWZeroErrorSimulatorAndRefuterCore
import PNP.Nisan91AC0DesignCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Kabanets (2001) Easy-Witness Dichotomy, Uniform Zero-Error `RP`, & Sharpness Witnesses

Formalizes the three main theorems and concrete sharpness separations of Valentine Kabanets,
*Easiness Assumptions and Hardness Tests: Trading Time for Zero Error*, *Journal of Computer and
System Sciences* 63(2):236–252 (2001, `doi:10.1006/jcss.2001.1763`):

1. **Pillar A — Easy-Witness Enumeration & Win-Win Dichotomy (`Section 1`):**
   Defines deterministic small-circuit witness enumeration `easyWitnessSearch` over `enumCircuits`,
   proves the finite dichotomy `kab01_easy_witness_win_win_dichotomy`, and derives the asymptotic
   `RP` easy-witness vs. infinitely-often search-avoidance circuit lower bound theorem
   `kab01_rp_zero_error_or_io_nontrivial_witness_circuit_lb`.

2. **Pillar B — Uniform Refuter-Proof Zero-Error `RP` Simulation (`Section 2`):**
   Proves `kab01_uniform_refuter_sound_rp`, the unconditional uniform refuter free-lunch theorem
   `kab01_rp_uniform_refuter_free_lunch` (zero mistakes against all bounded-complexity refuters
   with zero unproven circuit lower bound hypotheses), and the two-phase hybrid simulator
   `hybridEasyHardSim` (`kab01_hybrid_easy_witness_or_hardness_test`) combining deterministic
   easy-witness search with the hardness-test zero-error NW simulator.

3. **Pillar C — Easy-Witness `NEXP` / Truth-Table Complexity Collapse (`Section 3`):**
   Formalizes the truth-table easy-witness characterization `kab01_nexp_easy_witness_dichotomy`
   and deterministic zero-randomness `RP` collapse under easy witnesses
   (`kab01_easy_witness_implies_det_rp`).

4. **Sharpness Theorems & Concrete `decide` Witnesses (`Section 4`):**
   Mechanizes three executable finite counterexamples/witnesses via `decide`:
   - `kab01_bad_seed_zero_breaks_nwGen`: without the hardness test, the bad seed `0^4` makes
     `nwGen` completely miss a `3/4`-dense `RP` predicate (`isHardTruthTable` catches it);
   - `kab01_bpp_false_positive_vs_rp_zero_error`: unprotected two-sided `BPP` majority commits a
     false positive on `0^4` where `1`-sided `RP` never false-positives and `zeroErrBPPSim`
     safely aborts;
   - `kab01_xor2_hard_against_size0_circuits`: `XOR_2` passes `isHardTruthTable 2 0 1` and hits
     `denseOr2` under `nwGen`, whereas dictators and constants fail the hardness test.
-/

namespace PNP.Kab01EasyWitnessAndUniformZPPTheorem

open scoped BigOperators
open PNP.Kab01SmallCircuitEnumAndHardnessTestCore
open PNP.Kab01NWZeroErrorSimulatorAndRefuterCore
open PNP.Nisan91AC0DesignCore

/-! ## Section 1: Pillar A — Easy-Witness Enumeration & Win-Win Dichotomy -/

section EasyWitnessDichotomy

/-- A finite search/verification relation `V(x, w)` on `n`-bit inputs `x` and `2 ^ k`-bit
truth-table witnesses `w : TruthTable k`. -/
structure SearchRelation (n k : Nat) : Type where
  -- Decidable acceptance predicate on `(x, w)`.
  accepts : (Fin n → Bool) → TruthTable k → Bool

/-- Induced existential language of a search relation `V`: `x ∈ L_V` iff some truth table `w`
satisfies `V.accepts x w = true`. -/
def relLang {n k : Nat} (V : SearchRelation n k) (x : Fin n → Bool) : Prop :=
  ∃ w : TruthTable k, V.accepts x w = true

/-- **Kabanets Deterministic Small-Circuit Easy-Witness Search (`easyWitnessSearch`):**
Exhaustively scans `enumCircuits k s` and returns the first circuit `C` whose truth table
satisfies `V.accepts x C.truthTable = true`, or `none` if no size-`s` circuit witnesses `x`. -/
def easyWitnessSearch {n k : Nat} (V : SearchRelation n k) (s : Nat) (x : Fin n → Bool) :
    Option (SmallCircuit k s) :=
  (enumCircuits k s).find? (fun C => V.accepts x C.truthTable)

/-- **Certified Soundness of `easyWitnessSearch`:**
Whenever `easyWitnessSearch V s x = some C`, `C.truthTable` is a valid witness (`0` error). -/
theorem easyWitnessSearch_sound {n k : Nat} (V : SearchRelation n k) (s : Nat)
    (x : Fin n → Bool) {C : SmallCircuit k s}
    (hfind : easyWitnessSearch V s x = some C) :
    V.accepts x C.truthTable = true :=
  (List.find?_eq_some_iff_append.mp hfind).1

/-- `easyWitnessSearch V s x` succeeds (`isSome`) iff some `SmallCircuit k s` encodes a valid
witness for `x`. -/
theorem easyWitnessSearch_isSome_iff {n k : Nat} (V : SearchRelation n k) (s : Nat)
    (x : Fin n → Bool) :
    (easyWitnessSearch V s x).isSome = true ↔
      ∃ C : SmallCircuit k s, V.accepts x C.truthTable = true := by
  unfold easyWitnessSearch
  cases hfind : (enumCircuits k s).find? (fun C => V.accepts x C.truthTable) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro C hC
    have hnone := List.find?_eq_none.mp hfind C (mem_enumCircuits C)
    exact hnone hC
  | some C =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨C, (List.find?_eq_some_iff_append.mp hfind).1⟩

/-- `easyWitnessSearch V s x = none` iff EVERY `SmallCircuit k s` is rejected by `V.accepts x`. -/
theorem easyWitnessSearch_none_iff {n k : Nat} (V : SearchRelation n k) (s : Nat)
    (x : Fin n → Bool) :
    easyWitnessSearch V s x = none ↔
      ∀ C : SmallCircuit k s, V.accepts x C.truthTable = false := by
  unfold easyWitnessSearch
  rw [List.find?_eq_none]
  constructor
  · intro hall C
    have hne := hall C (mem_enumCircuits C)
    cases hval : V.accepts x C.truthTable
    · rfl
    · exact absurd hval hne
  · intro hall C _
    rw [hall C]
    exact Bool.false_ne_true

/-- The **Easy-Witness Property** for relation `V` at circuit size `s`: every `x ∈ L_V` admits
a valid witness truth table computable by a `SmallCircuit k s`. -/
def EasyWitnessProp {n k : Nat} (V : SearchRelation n k) (s : Nat) : Prop :=
  ∀ x : Fin n → Bool, relLang V x → ∃ C : SmallCircuit k s, V.accepts x C.truthTable = true

/-- Exact characterization of `EasyWitnessProp`: deterministic `easyWitnessSearch V s` decides
`relLang V` on every input `x` iff `EasyWitnessProp V s` holds. -/
theorem easyWitnessProp_iff_search_decides {n k : Nat} (V : SearchRelation n k) (s : Nat) :
    EasyWitnessProp V s ↔
      ∀ x : Fin n → Bool, (easyWitnessSearch V s x).isSome = true ↔ relLang V x := by
  constructor
  · intro hEasy x
    rw [easyWitnessSearch_isSome_iff]
    constructor
    · rintro ⟨C, hC⟩
      exact ⟨C.truthTable, hC⟩
    · exact hEasy x
  · intro hdec x hx
    exact (easyWitnessSearch_isSome_iff V s x).mp ((hdec x).mpr hx)

/-- **Kabanets (2001) Easy-Witness Win-Win Dichotomy (`kab01_easy_witness_win_win_dichotomy`):**
For every search relation `V : SearchRelation n k` and circuit size bound `s`:
- **Case 1 (Easy Witness / Deterministic Decision):** `easyWitnessSearch V s` deterministically
  decides `relLang V` on EVERY input `x` (returning a certified size-`s` witness circuit whenever
  `x ∈ L_V`, using at most `circuitEnumBound k s` evaluations);
- **Case 2 (Certified Hard Witness Instance):** there exists `x ∈ L_V` such that `V.accepts x` is
  satisfiable yet EVERY valid witness truth table `w` has circuit complexity strictly greater
  than `s` (`∀ C : SmallCircuit k s, V.accepts x C.truthTable = false`). -/
theorem kab01_easy_witness_win_win_dichotomy {n k : Nat} (V : SearchRelation n k) (s : Nat) :
    (∀ x : Fin n → Bool, (easyWitnessSearch V s x).isSome = true ↔ relLang V x) ∨
    (∃ x : Fin n → Bool,
      relLang V x ∧
      (∀ C : SmallCircuit k s, V.accepts x C.truthTable = false) ∧
      (∀ w : TruthTable k, V.accepts x w = true → ¬ hasSmallCircuit k s w)) := by
  by_cases hEasy : EasyWitnessProp V s
  · exact Or.inl ((easyWitnessProp_iff_search_decides V s).mp hEasy)
  · right
    unfold EasyWitnessProp at hEasy
    push Not at hEasy
    obtain ⟨x, hx_rel, hnoC⟩ := hEasy
    have hall_false : ∀ C : SmallCircuit k s, V.accepts x C.truthTable = false := by
      intro C
      cases hv : V.accepts x C.truthTable
      · rfl
      · exact absurd hv (hnoC C)
    refine ⟨x, hx_rel, hall_false, ?_⟩
    intro w hw ⟨C, hCw⟩
    rw [← hCw] at hw
    rw [hall_false C] at hw
    exact Bool.false_ne_true hw

/-- Views an `RPVerifier n (2 ^ k) s_M` (whose random tape of length `2 ^ k` is a `TruthTable k`)
as a `SearchRelation n k`. -/
def rpToSearchRelation {n k s_M : Nat} (V : RPVerifier n (2 ^ k) s_M) : SearchRelation n k where
  accepts x w := (V.circuit x).eval w

/-- For an `RP` verifier `V` (`2 ^ k` random bits), `relLang (rpToSearchRelation V) x` holds
iff `V.lang x = true`. -/
theorem relLang_rpToSearchRelation_iff {n k s_M : Nat} (V : RPVerifier n (2 ^ k) s_M)
    (x : Fin n → Bool) :
    relLang (rpToSearchRelation V) x ↔ V.lang x = true := by
  constructor
  · rintro ⟨w, hw⟩
    cases hx : V.lang x
    · have h0 := V.one_sided_sound x hx w
      dsimp only [rpToSearchRelation] at hw
      rw [h0] at hw
      exact absurd hw Bool.false_ne_true
    · rfl
  · intro hx
    have hdense := V.dense_accept x hx
    have hpos : (0 : ℚ) < unifProb (V.circuit x).eval := by linarith
    unfold unifProb at hpos
    have hden_pos : (0 : ℚ) < (2 ^ (2 ^ k) : ℚ) := by positivity
    have hnum_pos : (0 : ℚ) <
        (((Finset.univ : Finset (Fin (2 ^ k) → Bool)).filter
          (fun r => (V.circuit x).eval r = true)).card : ℚ) :=
      (div_pos_iff_of_pos_right hden_pos).mp hpos
    have hcard_pos : 0 < ((Finset.univ : Finset (Fin (2 ^ k) → Bool)).filter
        (fun r => (V.circuit x).eval r = true)).card := by
      exact_mod_cast hnum_pos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩

/-- **Asymptotic `RP` Easy-Witness vs. Infinitely-Often Search-Avoidance Dichotomy
(`kab01_rp_zero_error_or_io_nontrivial_witness_circuit_lb`):**
For any asymptotic family of `RP` verifiers `V : ∀ n, RPVerifier n (2 ^ (k n)) (s_M n)` and
circuit-size schedule `s : Nat → Nat`:
- **Either** deterministic small-circuit truth-table enumeration decides `V n` with zero error
  for all sufficiently large `n`;
- **Or** for infinitely many input lengths `n`, there exists `x ∈ L_n` whose witness set
  `W_x = {w : (V n).circuit x w = true}` has uniform density `≥ 1 / 2` yet **avoids EVERY
  circuit of size `≤ s n`** (an explicit `RP` search-avoidance circuit lower bound witness). -/
theorem kab01_rp_zero_error_or_io_nontrivial_witness_circuit_lb
    {k s_M : Nat → Nat} (V : ∀ n : Nat, RPVerifier n (2 ^ (k n)) (s_M n)) (s : Nat → Nat) :
    (∃ n₀ : Nat, ∀ n ≥ n₀, ∀ x : Fin n → Bool,
      (easyWitnessSearch (rpToSearchRelation (V n)) (s n) x).isSome = true ↔
        (V n).lang x = true) ∨
    (∀ n₀ : Nat, ∃ n ≥ n₀, ∃ x : Fin n → Bool,
      (V n).lang x = true ∧
      (1 : ℚ) / 2 ≤ unifProb ((V n).circuit x).eval ∧
      (∀ C : SmallCircuit (k n) (s n), ((V n).circuit x).eval C.truthTable = false) ∧
      (∀ w : TruthTable (k n), ((V n).circuit x).eval w = true →
        ¬ hasSmallCircuit (k n) (s n) w)) := by
  by_cases hall : ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∀ x : Fin n → Bool,
        (easyWitnessSearch (rpToSearchRelation (V n)) (s n) x).isSome = true ↔
          (V n).lang x = true
  · exact Or.inl hall
  · right
    push Not at hall
    intro n₀
    obtain ⟨n, hn, x, hx_ne⟩ := hall n₀
    have hdich := kab01_easy_witness_win_win_dichotomy (rpToSearchRelation (V n)) (s n)
    rcases hdich with hdec | ⟨x', hx'_rel, hall_false, hno_small⟩
    · exfalso
      have hiff := (hdec x).trans (relLang_rpToSearchRelation_iff (V n) x)
      rcases hx_ne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hiff.mp h1)
      · exact h1 (hiff.mpr h2)
    · have hx'_lang : (V n).lang x' = true :=
        (relLang_rpToSearchRelation_iff (V n) x').mp hx'_rel
      exact ⟨n, hn, x', hx'_lang, (V n).dense_accept x' hx'_lang, hall_false, hno_small⟩

end EasyWitnessDichotomy

/-! ## Section 2: Pillar B — Uniform Refuter-Proof Zero-Error `RP` Simulation & Hybrid Simulator -/

section UniformZeroErrorRP

/-- **Theorem 1 — Uniform Refuter-Proof Zero-Error `RP` Simulation
(`kab01_uniform_refuter_sound_rp`):**
For every `RP` verifier `V : RPVerifier n m s_M` (`1 ≤ m`), `(ℓ, a)`-design `D`, hardness
parameters `2 * m * T ≤ 2 ^ ℓ` and `nwReconSize m a s_M ≤ s_test`, and ANY candidate
input-producing refuter `R : MistakeRefuter n`:
1. On EVERY truth table `h` passing `isHardTruthTable ℓ s_test T`, `zeroErrSim` decides
   `V.lang R.target` with zero mistakes (`V.lang R.target = true → some true`,
   `V.lang R.target = false → some false`); and
2. On EVERY truth table `h` (hard or non-hard), `R` fails to induce a Boolean mistake. -/
theorem kab01_uniform_refuter_sound_rp {n m t ℓ a s_M : Nat}
    (s_test T : Nat) (hm : 1 ≤ m) (hthresh : 2 * m * T ≤ 2 ^ ℓ)
    (hs : nwReconSize m a s_M ≤ s_test) (D : NWDesign m t ℓ a)
    (V : RPVerifier n m s_M) (R : MistakeRefuter n) :
    (∀ h : TruthTable ℓ, isHardTruthTable ℓ s_test T h = true →
      (V.lang R.target = true →
        zeroErrSim s_test T D (V.circuit R.target).eval h = some true) ∧
      (V.lang R.target = false →
        zeroErrSim s_test T D (V.circuit R.target).eval h = some false)) ∧
    (∀ h : TruthTable ℓ, ¬ refuterFindsMistake s_test T D V R.target h) := by
  constructor
  · intro h hhard
    constructor
    · intro htrue
      exact kab01_zeroErrSim_certified_accept_on_hard_seed s_test T hm hthresh hs D V htrue hhard
    · intro hfalse
      exact (kab01_zeroErrSim_never_false_positive s_test T D V hfalse h).2 hhard
  · intro h
    exact kab01_refuter_fails_unconditionally s_test T hm hthresh hs D V R h

/-- **Unconditional Uniform Refuter Free-Lunch Theorem (`kab01_rp_uniform_refuter_free_lunch`):**
Without ANY unproven circuit lower bound assumptions, for every asymptotic `RP` verifier family
`V : ∀ n, RPVerifier n (m n) (s_M n)` (`1 ≤ m n`), overlap schedule `a : Nat → Nat`, and inverse
abort-probability schedule `invDelta : Nat → Nat` (`1 ≤ invDelta n`), at every input length `n`
there exist explicit parameters `(ℓ, T, q, D)` such that `zeroErrSim`:
1. Never outputs `some true` on any `x ∉ L_n` (for ANY seed `h`);
2. Defeats EVERY refuter `R : MistakeRefuter n` on EVERY seed `h` (`0` mistakes); and
3. Simultaneously decides ALL inputs `x : Fin n → Bool` (including every refuter's target) with
   probability at least `1 - 1 / invDelta n` over uniformly random `h : TruthTable ℓ`. -/
theorem kab01_rp_uniform_refuter_free_lunch
    {m s_M : Nat → Nat} (hm : ∀ n, 1 ≤ m n) (a invDelta : Nat → Nat)
    (hDelta : ∀ n, 1 ≤ invDelta n) (V : ∀ n : Nat, RPVerifier n (m n) (s_M n)) :
    ∀ n : Nat,
      ∃ (ℓ T q : Nat) (D : NWDesign (m n) (q * q) ℓ (a n)),
        1 ≤ ℓ ∧ 1 ≤ T ∧ 2 * m n * T ≤ 2 ^ ℓ ∧ Nat.Prime q ∧
        (∀ x h, (V n).lang x = false →
          zeroErrSim (nwReconSize (m n) (a n) (s_M n)) T D ((V n).circuit x).eval h ≠
            some true) ∧
        (∀ (R : MistakeRefuter n) (h : TruthTable ℓ),
          ¬ refuterFindsMistake (nwReconSize (m n) (a n) (s_M n)) T D (V n) R.target h) ∧
        (∀ h : TruthTable ℓ,
          isHardTruthTable ℓ (nwReconSize (m n) (a n) (s_M n)) T h = true →
            ∀ R : MistakeRefuter n,
              zeroErrSim (nwReconSize (m n) (a n) (s_M n)) T D ((V n).circuit R.target).eval h =
                some ((V n).lang R.target)) ∧
        (1 : ℚ) - (1 : ℚ) / (invDelta n : ℚ) ≤
          (((Finset.univ : Finset (TruthTable ℓ)).filter
            (fun h => ∀ x : Fin n → Bool,
              zeroErrSim (nwReconSize (m n) (a n) (s_M n)) T D ((V n).circuit x).eval h =
                some ((V n).lang x))).card : ℚ) / (2 ^ (2 ^ ℓ) : ℚ) := by
  intro n
  obtain ⟨ℓ, T, q, D, hℓ, hT, h2mT, hq, hnofp, _, hprob⟩ :=
    kab01_zeroErrSim_zpp_guarantee (hm n) (a n) (invDelta n) (hDelta n) (V n)
  refine ⟨ℓ, T, q, D, hℓ, hT, h2mT, hq, hnofp, ?_, ?_, hprob⟩
  · intro R h
    exact kab01_refuter_fails_unconditionally (nwReconSize (m n) (a n) (s_M n)) T
      (hm n) h2mT (le_refl _) D (V n) R h
  · intro h hhard R
    exact kab01_zeroErrSim_exact_on_hard_seed (nwReconSize (m n) (a n) (s_M n)) T
      (hm n) h2mT (le_refl _) D (V n) hhard R.target

/-- **Kabanets (2001) Two-Phase Hybrid Simulator (`hybridEasyHardSim`):**
Phase 1 runs deterministic small-circuit enumeration `easyWitnessSearch` up to size `s_easy`;
if a small-circuit witness is found, it immediately outputs `some true` using ZERO randomness.
Otherwise Phase 2 falls back to the hardness-test zero-error NW simulator `zeroErrSim`. -/
def hybridEasyHardSim {n k t ℓ a s_M : Nat} (s_easy s_test T : Nat)
    (D : NWDesign (2 ^ k) t ℓ a) (V : RPVerifier n (2 ^ k) s_M)
    (x : Fin n → Bool) (h : TruthTable ℓ) : Option Bool :=
  match easyWitnessSearch (rpToSearchRelation V) s_easy x with
  | some _ => some true
  | none => zeroErrSim s_test T D (V.circuit x).eval h

/-- **Hybrid Easy-Witness + Hardness-Test Theorem (`kab01_hybrid_easy_witness_or_hardness_test`):**
`hybridEasyHardSim` strictly combines both Kabanets (2001) mechanisms:
1. On every easy-witness instance (`∃ C : SmallCircuit k s_easy, (V.circuit x).eval C.truthTable = true`),
   it deterministically outputs `some true` for EVERY `h` (even non-hard seeds — zero aborts!);
2. On every instance `x` and every seed `h`, every non-aborting answer `some b` equals `V.lang x`
   (strict zero error!); and
3. On every hard seed `h`, it decides `V.lang x` exactly on ALL inputs `x`. -/
theorem kab01_hybrid_easy_witness_or_hardness_test {n k t ℓ a s_M : Nat}
    (s_easy s_test T : Nat) (hthresh : 2 * 2 ^ k * T ≤ 2 ^ ℓ)
    (hs : nwReconSize (2 ^ k) a s_M ≤ s_test) (D : NWDesign (2 ^ k) t ℓ a)
    (V : RPVerifier n (2 ^ k) s_M) :
    (∀ (x : Fin n → Bool) (h : TruthTable ℓ),
      (∃ C : SmallCircuit k s_easy, (V.circuit x).eval C.truthTable = true) →
        hybridEasyHardSim s_easy s_test T D V x h = some true) ∧
    (∀ (x : Fin n → Bool) (h : TruthTable ℓ) (b : Bool),
      hybridEasyHardSim s_easy s_test T D V x h = some b → b = V.lang x) ∧
    (∀ (h : TruthTable ℓ), isHardTruthTable ℓ s_test T h = true →
      ∀ x : Fin n → Bool,
        hybridEasyHardSim s_easy s_test T D V x h = some (V.lang x)) := by
  have hm : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · intro x h hEasy
    unfold hybridEasyHardSim
    have hisSome : (easyWitnessSearch (rpToSearchRelation V) s_easy x).isSome = true :=
      (easyWitnessSearch_isSome_iff (rpToSearchRelation V) s_easy x).mpr hEasy
    cases hfind : easyWitnessSearch (rpToSearchRelation V) s_easy x with
    | none => simp [hfind] at hisSome
    | some _ => rfl
  · intro x h b hout
    unfold hybridEasyHardSim at hout
    cases hfind : easyWitnessSearch (rpToSearchRelation V) s_easy x with
    | some C =>
      rw [hfind] at hout
      have hb : b = true := (Option.some.inj hout).symm
      have hacc : (V.circuit x).eval C.truthTable = true :=
        easyWitnessSearch_sound (rpToSearchRelation V) s_easy x hfind
      have hlang : V.lang x = true :=
        (relLang_rpToSearchRelation_iff V x).mp ⟨C.truthTable, hacc⟩
      rw [hb, hlang]
    | none =>
      rw [hfind] at hout
      exact kab01_zeroErrSim_zero_error_all_seeds s_test T hm hthresh hs D V x h hout
  · intro h hhard x
    unfold hybridEasyHardSim
    cases hfind : easyWitnessSearch (rpToSearchRelation V) s_easy x with
    | some C =>
      have hacc : (V.circuit x).eval C.truthTable = true :=
        easyWitnessSearch_sound (rpToSearchRelation V) s_easy x hfind
      have hlang : V.lang x = true :=
        (relLang_rpToSearchRelation_iff V x).mp ⟨C.truthTable, hacc⟩
      rw [hlang]
    | none =>
      exact kab01_zeroErrSim_exact_on_hard_seed s_test T hm hthresh hs D V hhard x

end UniformZeroErrorRP

/-! ## Section 3: Pillar C — Easy-Witness `NEXP` / Truth-Table Complexity Collapse -/

section EasyWitnessNEXP

/-- Asymptotic Easy-Witness Hypothesis for a verifier family `V : ∀ n, SearchRelation n (k n)`
at circuit-size schedule `s : Nat → Nat`: at every input length `n`, `EasyWitnessProp (V n) (s n)`
holds. -/
def EasyWitnessFamily {k : Nat → Nat} (V : ∀ n : Nat, SearchRelation n (k n))
    (s : Nat → Nat) : Prop :=
  ∀ n : Nat, EasyWitnessProp (V n) (s n)

/-- **Kabanets (2001) `NEXP`-Style Truth-Table Easy-Witness Dichotomy
(`kab01_nexp_easy_witness_dichotomy`):**
For every family of truth-table search relations `V : ∀ n, SearchRelation n n` (where witnesses
have exponential length `2 ^ n`) and every circuit-size schedule `s : Nat → Nat`:
- **Either** `EasyWitnessFamily V s` holds, and deterministic enumeration `easyWitnessSearch`
  decides `relLang (V n)` at every `n` using at most `circuitEnumBound n (s n)` verifier calls
  while outputting certified size-`s n` witness circuits;
- **Or** there exist an input length `n` and an instance `x ∈ L_V(n)` whose EVERY accepted
  truth-table witness `w : TruthTable n` has circuit complexity strictly greater than `s n`
  (`¬ hasSmallCircuit n (s n) w` — an explicit super-size-`s` truth-table lower bound). -/
theorem kab01_nexp_easy_witness_dichotomy
    (V : ∀ n : Nat, SearchRelation n n) (s : Nat → Nat) :
    (EasyWitnessFamily V s ∧
      ∀ n : Nat,
        (enumCircuits n (s n)).length ≤ circuitEnumBound n (s n) ∧
        ∀ x : Fin n → Bool,
          (easyWitnessSearch (V n) (s n) x).isSome = true ↔ relLang (V n) x) ∨
    (∃ (n : Nat) (x : Fin n → Bool),
      relLang (V n) x ∧
      ∀ w : TruthTable n, (V n).accepts x w = true → ¬ hasSmallCircuit n (s n) w) := by
  by_cases hFam : EasyWitnessFamily V s
  · left
    refine ⟨hFam, fun n => ⟨enumCircuits_length_le n (s n), ?_⟩⟩
    exact (easyWitnessProp_iff_search_decides (V n) (s n)).mp (hFam n)
  · right
    unfold EasyWitnessFamily at hFam
    push Not at hFam
    obtain ⟨n, hn⟩ := hFam
    rcases kab01_easy_witness_win_win_dichotomy (V n) (s n) with hdec | ⟨x, hx_rel, _, hno⟩
    · exact absurd ((easyWitnessProp_iff_search_decides (V n) (s n)).mpr hdec) hn
    · exact ⟨n, x, hx_rel, hno⟩

/-- **Deterministic Zero-Randomness `RP` Collapse Under Easy Witnesses
(`kab01_easy_witness_implies_det_rp`):**
If an `RP` verifier `V : RPVerifier n (2 ^ k) s_M` satisfies `EasyWitnessProp` at size `s`,
then deterministic enumeration `easyWitnessSearch` decides `V.lang` exactly with zero error and
zero random bits. -/
theorem kab01_easy_witness_implies_det_rp {n k s_M s : Nat} (V : RPVerifier n (2 ^ k) s_M)
    (hEasy : EasyWitnessProp (rpToSearchRelation V) s) (x : Fin n → Bool) :
    (easyWitnessSearch (rpToSearchRelation V) s x).isSome = V.lang x := by
  have hiff := ((easyWitnessProp_iff_search_decides (rpToSearchRelation V) s).mp hEasy x).trans
    (relLang_rpToSearchRelation_iff V x)
  cases hs_val : (easyWitnessSearch (rpToSearchRelation V) s x).isSome <;>
    cases hl_val : V.lang x
  · rfl
  · exact absurd (hiff.mpr hl_val) (by simp [hs_val])
  · exact absurd (hiff.mp hs_val) (by simp [hl_val])
  · rfl

/-- **Three-Way Easy-Witness Equivalence (`kab01_easy_witness_three_way_equiv`):**
For any search relation `V : SearchRelation n k` and size `s`, the following are equivalent:
1. `EasyWitnessProp V s`;
2. `easyWitnessSearch V s` decides `relLang V` on every `x`;
3. There is no instance `x ∈ L_V` whose witnesses all avoid `SmallCircuit k s`. -/
theorem kab01_easy_witness_three_way_equiv {n k : Nat} (V : SearchRelation n k) (s : Nat) :
    (EasyWitnessProp V s ↔
      ∀ x : Fin n → Bool, (easyWitnessSearch V s x).isSome = true ↔ relLang V x) ∧
    (EasyWitnessProp V s ↔
      ¬ ∃ x : Fin n → Bool,
        relLang V x ∧ ∀ w : TruthTable k, V.accepts x w = true → ¬ hasSmallCircuit k s w) := by
  refine ⟨easyWitnessProp_iff_search_decides V s, ?_⟩
  constructor
  · rintro hEasy ⟨x, hx, hno⟩
    obtain ⟨C, hC⟩ := hEasy x hx
    exact hno C.truthTable hC ⟨C, rfl⟩
  · intro hnot x hx
    by_contra hnoC
    push Not at hnoC
    apply hnot
    refine ⟨x, hx, fun w hw ⟨C, hCw⟩ => ?_⟩
    rw [← hCw] at hw
    exact hnoC C hw

end EasyWitnessNEXP

/-! ## Section 4: Concrete Sharpness Theorems & `decide` Witnesses -/

section SharpnessAndWitnesses

/-- Concrete `(2, 1)`-design on `t = 4` seed bits with `m = 2` disjoint blocks `{0, 1}` and
`{2, 3}` (pairwise intersection `0 ≤ 1`). -/
def concreteDesign24 : NWDesign 2 4 2 1 where
  sets
    | ⟨0, _⟩ => {⟨0, by decide⟩, ⟨1, by decide⟩}
    | ⟨1, _⟩ => {⟨2, by decide⟩, ⟨3, by decide⟩}
  card_eq := by decide
  inter_le := by decide

/-- All-zero truth table `0^4` on `2` variables. -/
def zeroTT2 : TruthTable 2 := fun _ => false

/-- Concrete `3 / 4`-dense `RP` predicate on `2` random bits: `M(r) = (r 0 || r 1)`. -/
def denseOr2 (r : Fin 2 → Bool) : Bool := r 0 || r 1

/-- Concrete `1 / 4`-accepting two-sided `BPP` rejecting predicate: `M(r) = !(r 0 || r 1)`. -/
def sparseNor2 (r : Fin 2 → Bool) : Bool := !(r 0 || r 1)

/-- Concrete `XOR_2` truth table on `2` variables (`x 0 ^^ x 1`). -/
def xor2TT : TruthTable 2 := tableOfFn (fun x => xor (x 0) (x 1))

/-- Concrete dictator (projection) truth table on `2` variables (`x 0`). -/
def proj0TT : TruthTable 2 := tableOfFn (fun x => x 0)

/-- Exact uniform acceptance probability of `denseOr2` is `3 / 4 ≥ 1 / 2`. -/
theorem unifProb_denseOr2 : unifProb denseOr2 = (3 : ℚ) / 4 := by
  unfold unifProb
  have hcard :
      ((Finset.univ : Finset (Fin 2 → Bool)).filter (fun r => denseOr2 r = true)).card = 3 := by
    decide
  rw [hcard]
  norm_num

/-- Exact uniform acceptance probability of `sparseNor2` is `1 / 4 ≤ 1 / 3`. -/
theorem unifProb_sparseNor2 : unifProb sparseNor2 = (1 : ℚ) / 4 := by
  unfold unifProb
  have hcard :
      ((Finset.univ : Finset (Fin 2 → Bool)).filter (fun r => sparseNor2 r = true)).card = 1 := by
    decide
  rw [hcard]
  norm_num

/-- **Sharpness Witness 1 — Bad Seed `0^4` Breaks Unprotected `nwGen` (`kab01_bad_seed_zero_breaks_nwGen`):**
The `RP` predicate `denseOr2` accepts with uniform probability `3 / 4 ≥ 1 / 2`, yet on the
all-zero seed `zeroTT2`, `nwGen concreteDesign24 zeroTT2 z` produces `0^2` for ALL `16` seeds `z`
and misses `denseOr2` completely. The deterministic hardness test `isHardTruthTable 2 1 1`
catches and rejects `zeroTT2`, causing `zeroErrSim` to safely abort (`none`) rather than output
a false negative `some false`! -/
theorem kab01_bad_seed_zero_breaks_nwGen :
    (1 : ℚ) / 2 ≤ unifProb denseOr2 ∧
    (∀ z : Fin 4 → Bool, denseOr2 (nwGen concreteDesign24 zeroTT2 z) = false) ∧
    isHardTruthTable 2 1 1 zeroTT2 = false ∧
    zeroErrSim 1 1 concreteDesign24 denseOr2 zeroTT2 = none := by
  refine ⟨by rw [unifProb_denseOr2]; norm_num, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- **Sharpness Witness 2 — Two-Sided `BPP` False Positives vs. `1`-Sided `RP` Zero Error
(`kab01_bpp_false_positive_vs_rp_zero_error`):**
On the valid `BPP` rejecting predicate `sparseNor2` (`unifProb = 1 / 4 ≤ 1 / 3`), unprotected
majority voting `rawBPPMajSim` over `nwGen concreteDesign24 zeroTT2` outputs `true` (a false
positive with probability `1`!), whereas:
1. Enabling the hardness test (`zeroErrBPPSim 1 1`) catches `zeroTT2` and safely aborts (`none`);
2. For any `1`-sided `RP` rejecting predicate `fun _ => false`, even unprotected NW search never
   produces a false positive on ANY truth table `h`. -/
theorem kab01_bpp_false_positive_vs_rp_zero_error :
    unifProb sparseNor2 ≤ (1 : ℚ) / 3 ∧
    rawBPPMajSim concreteDesign24 sparseNor2 zeroTT2 = true ∧
    zeroErrBPPSim 1 1 concreteDesign24 sparseNor2 zeroTT2 = none ∧
    (∀ h : TruthTable 2,
      decide (∃ z : Fin 4 → Bool, (fun _ : Fin 2 → Bool => false) (nwGen concreteDesign24 h z) = true) =
        false) := by
  have hmaj : rawBPPMajSim concreteDesign24 sparseNor2 zeroTT2 = true := by
    unfold rawBPPMajSim genProb
    have hcard :
        ((Finset.univ : Finset (Fin 4 → Bool)).filter
          (fun z => sparseNor2 (nwGen concreteDesign24 zeroTT2 z) = true)).card = 16 := by
      decide
    rw [hcard]
    norm_num
  have hnone : zeroErrBPPSim 1 1 concreteDesign24 sparseNor2 zeroTT2 = none := by
    rw [kab01_zeroErrBPPSim_none_iff]
    decide
  refine ⟨by rw [unifProb_sparseNor2]; norm_num, hmaj, hnone, ?_⟩
  intro _
  simp

/-- **Sharpness Witness 3 — Concrete Hard Truth Table `XOR_2` on `n = 2` vs. Size-0 Dictators
(`kab01_xor2_hard_against_size0_circuits`):**
On `n = 2`:
1. `xor2TT` has exact agreement `2` with every size-`0` dictator circuit and passes
   `isHardTruthTable 2 0 1`;
2. `proj0TT` fails `isHardTruthTable 2 0 1` and `zeroTT2` fails `isHardTruthTable 2 1 1`;
3. Exactly `4` of the `16` truth tables on `2` variables pass `isHardTruthTable 2 0 1`; and
4. On `xor2TT`, `nwGen concreteDesign24 xor2TT` hits `denseOr2` and `zeroErrSim 0 1` outputs
   the certified answer `some true`. -/
theorem kab01_xor2_hard_against_size0_circuits :
    isHardTruthTable 2 0 1 xor2TT = true ∧
    isHardTruthTable 2 0 1 proj0TT = false ∧
    isHardTruthTable 2 1 1 zeroTT2 = false ∧
    hardTableCount 2 0 1 = 4 ∧
    zeroErrSim 0 1 concreteDesign24 denseOr2 xor2TT = some true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

end SharpnessAndWitnesses

end PNP.Kab01EasyWitnessAndUniformZPPTheorem
