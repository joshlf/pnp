/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CCGH94RandomOracleIPCore
import PNP.CCGH94QueryCollisionMeasureCore
import PNP.CCGH94ROHFalseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Random Oracle Hypothesis Refutation Atlas (Chang–Chor–Goldreich–Hartmanis–Håstad–Ranjan–Rohatgi 1994)

Unified capstone atlas synthesizing our concrete formalization of Richard Chang, Benny Chor, Oded
Goldreich, Juris Hartmanis, Johan Håstad, Desh Ranjan, and Pankaj Rohatgi, *"The random oracle
hypothesis is false"*, *Journal of Computer and System Sciences* 49(1):24–39 (August 1994),
`doi:10.1016/s0022-0000(05)80084-4`, and bridging it to five live repository modules:

1. **Concrete Interactive Oracle Register Machines, `L_ROH`, & Outer Measure
   (`PNP.CCGH94RandomOracleIPCore`):**
   - Structured imperative interactive oracle register machine `OracleStmt` with adaptive oracle
     queries, private-coin multi-round prover interaction (`sendRecv`), exact query-count/address
     bounds, **Query-Hiding Agreement** (`runSteps_agree_of_oracle_eq`), bijective Gödel coding
     (`encodeStmt`/`decodeStmt`), concrete classes `InCoNPA`, `InPSPACEA`, `InIPA`, general
     compilation `inCoNPA_subset_inPSPACEA`, unconditional `L_ROH(A) ∈ co-NP^A ⊆ PSPACE^A`, and
     both constructive dyadic outer measure (`IsDyadicNull`, `ProbOne`) and Mathlib's Cantor
     product measure (`cantorMeasure := Measure.infinitePi (fun _ => coin)`).
2. **Planted-Block Coupling & Exponential Multi-Slice Decay
   (`PNP.CCGH94QueryCollisionMeasureCore`):**
   - Pure-`ℚ`/`ℕ` binomial density lower bound `M ^ M ≤ 4 * (M - 1) ^ M`, exact `(M - 1)`-to-`1`
     bipartite coupling between `Yes` and `No₁` slices (`card_yesSlices`, `card_uniqueZeroSlices`,
     `card_plant_preimage`, `yes_no1_double_count`), planted-block soundness violation counting
     (`planted_block_soundness_violation_count`), uniform `15 / 16` single-slice fooling bound
     (`single_slice_fooling_count`), sparse independent slice schedule (`sliceSeq`, `cutoffSeq`),
     `(15 / 16) ^ k` multi-slice decay (`multi_slice_goodPrefixes_bound`), and single-verifier
     nullity (`single_verifier_decides_lROH_null`, `single_verifier_decides_lROH_cantorMeasure_zero`).
3. **Measure-1 Separations, ROH Refutation, & Sharpness
   (`PNP.CCGH94ROHFalseAndSharpnessTheorem`):**
   - Flagship Theorem 1 (`ccgh94_measure_one_separations`): `Pr_A[co-NP^A ⊄ IP^A] = 1` and
     `Pr_A[IP^A ≠ PSPACE^A] = 1` in both constructive dyadic outer measure and `cantorMeasure`
     (plus `∀ᵐ A ∂cantorMeasure` and Fortnow–Sipser's existential oracle separation).
   - Flagship Theorem 2 (`roh_falsified_for_lROH`, `roh_falsified_by_coNP_subset_IP`,
     `roh_falsified_by_IP_eq_PSPACE`, `finite_degree1_sumcheck_completeness_soundness`).
   - Flagship Theorem 3 (`query_budget_sharpness_exp_queries`, `block_length_sharpness`, and
     kernel-checked `decide`/`rfl` witnesses `ccgh94_n2_bipartite_counts_decide`,
     `ccgh94_n2_one_query_verifiers_fail_decide`, `ccgh94_stmt_codec_roundtrip_rfl`).
4. **Five Live Cross-Module Bridges (this module):**
   - **`PNP.FiniteAutomata` (`ccgh94_finiteAutomata_bridge`):** Compiles every finite regular DFA
     indicator `FiniteAutomata.decideWord words` into a `0`-round, `0`-query oracle machine
     proving `FiniteAutomata.decideWord words ∈ IP^A ∩ co-NP^A ∩ PSPACE^A` for EVERY oracle `A`,
     contrasting directly with `L_ROH A` (`co-NP^A ∩ PSPACE^A` for all `A`, `IP^A` with
     probability `0`).
   - **`PNP.ComputablePeanoProof` (`ccgh94_computablePeanoProof_bridge`):** Pairs the explicit
     bijective Gödel codings (`encodeStmt`/`decodeStmt`, `encodeIPVerifier`/`decodeIPVerifier`)
     powering the countable union over `IP` verifiers with primitive-recursive Peano proof
     verification (`checkProofPeanoNat_primrec`, `checkProofPeanoNat_iff`).
   - **`PNP.CKSAPTimeEqPSPACETheorem` (`ccgh94_cks_aptime_pspace_bridge`):** Contrasts
     Chandra–Kozen–Stockmeyer's relativizing `APTIME = PSPACE` characterization
     (`aptime_pspace_simulations`, `qbfATM_eval`) against CCGH94's random-oracle separation
     `Pr_A[IP^A ≠ PSPACE^A] = 1`.
   - **`PNP.SelfReduciblePSPACE` (`ccgh94_selfReduciblePSPACE_tqbf_bridge`):** Connects the
     primitive-recursive `TQBF` language (`qbfWord_primrec`, `qbf_in_dspace`,
     `passesQBFLocalTests_iff_correct`) and our linear sum-check witness with the random-oracle
     refutation of `IP = PSPACE`.
   - **`PNP.GrandBarrierSynthesis` (`random_oracle_hypothesis_false_ccgh94_grand_atlas`):**
     Grand atlas uniting CCGH94 Flagship Theorems 1–3, all four bridges, and strictly non-wrapper
     projections from `GrandBarrierSynthesis` (`satActiveVars`, `¬ InPPoly diagonalHardLang`,
     white-box non-extensionality, Razborov–Rudich natural proofs, and `NP`/`co-NP` polarity).

## Honest Prior-Art & Scope Disclosures

- **Prior art credited:**
  - Charles H. Bennett and John Gill, *"Relative to a random oracle A, `P^A ≠ NP^A ≠ co-NP^A` with
    probability 1"*, *SIAM Journal on Computing* 10(1):96–113 (1981), `doi:10.1137/0210008`, who
    formulated the Random Oracle Hypothesis.
  - Lance Fortnow and Michael Sipser, *"Are there interactive protocols for co-NP languages?"*,
    *Information Processing Letters* 28(5):249–251 (1988), `doi:10.1016/0020-0190(88)90199-8`,
    who constructed an oracle `A` with `co-NP^A ⊄ IP^A`.
  - Carsten Lund, Lance Fortnow, Howard Karloff, and Noam Nisan (1990) and Adi Shamir (1992),
    who proved unrelativized `co-NP ⊆ IP` and `IP = PSPACE`.
  - Richard Chang, Benny Chor, Oded Goldreich, Juris Hartmanis, Johan Håstad, Desh Ranjan, and
    Pankaj Rohatgi, *"The random oracle hypothesis is false"*, *JCSS* 49(1):24–39 (1994),
    `doi:10.1016/s0022-0000(05)80084-4`.
- **Scope boundaries:**
  1. Our relativized classes `InCoNPA`, `InPSPACEA`, and `InIPA` are grounded in the concrete
     polynomial-time / polynomial-space interactive oracle register machine `OracleStmt`
     (with explicit `2^W` register width and `2^randPoly` private random tapes). Bit-level
     Turing-machine tape compilation of `OracleStmt` is outside current scope.
  2. The class-level ROH refutations `roh_falsified_by_coNP_subset_IP` and
     `roh_falsified_by_IP_eq_PSPACE` prove unconditionally that `Pr_A[co-NP^A ⊆ IP^A] = 0` and
     `Pr_A[IP^A = PSPACE^A] = 0` while taking the unrelativized Shamir/LFKN statements
     `CoNPSubsetIP emptyOracle` / `IPEqPSPACE emptyOracle` as explicit hypotheses; compiling the
     full multi-round Shamir sum-check verifier into `OracleStmt` is not carried out here. The
     language-level ROH refutation `roh_falsified_for_lROH` is completely unconditional.
  3. Constructive dyadic outer measure (`IsDyadicNull`, `ProbOne`) is rigorously bridged to
     Mathlib's product probability measure `cantorMeasure := Measure.infinitePi (fun _ => coin)`.
  4. This formalization makes no claim toward resolving unrelativized `P vs NP`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.RandomOracleHypothesisFalseCCGH94Atlas

open MeasureTheory
open PNP.CCGH94
open FFL
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.FiniteAutomata` — Regular DFA Languages in `IP^A ∩ co-NP^A ∩ PSPACE^A` -/

/-- Maximum length of any word in a finite list `words`. -/
def maxWordLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

/-- Every word in `words` has length at most `maxWordLen words`. -/
theorem length_le_maxWordLen {w : Word} {words : List Word} (hw : w ∈ words) :
    w.length ≤ maxWordLen words := by
  induction words with
  | nil => simp at hw
  | cons u us ih =>
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact le_max_left _ _
    · exact le_trans (ih hw) (le_max_right _ _)

/-- Statement testing whether `regs 0 = wordBits w` and `regs 1 = w.length`; if so, sets
`regs 4 := 1`, leaving `regs 0` and `regs 1` intact. -/
def checkMatchWordStmt (w : Word) : OracleStmt :=
  .seq (.setConst 5 w.length)
    (.seq (.sub 6 1 5)
      (.seq (.sub 7 5 1)
        (.seq (.add 6 6 7)
          (.ifZero 6
            (.seq (.setConst 5 (wordBits w))
              (.seq (.sub 6 0 5)
                (.seq (.sub 7 5 0)
                  (.seq (.add 6 6 7)
                    (.ifZero 6 (.setConst 4 1) .skip)))))
            .skip))))

/-- Statement checking membership in a finite list of words, setting `regs 4 := 1` if any word
matches. -/
def checkMatchListStmt : List Word → OracleStmt
  | [] => .skip
  | w :: ws => .seq (checkMatchWordStmt w) (checkMatchListStmt ws)

/-- Complete `0`-round, `0`-query statement deciding `FiniteAutomata.decideWord words`. -/
def finiteListDeciderStmt (words : List Word) : OracleStmt :=
  .seq (.setConst 4 0) (.seq (checkMatchListStmt words) (.copy 0 4))

/-- Helper executing the `9`-step equality-test-and-branch gadget on register `a` against constant
`v`, without modifying any register outside `{5, 6, 7}`. -/
private theorem runSteps_eqBranch (A : Oracle) (P : Prover) (cap : Nat)
    (a v : Nat) (tB eB : OracleStmt) (st : MachineState) (tail : List OracleStmt)
    (hstk : st.stack =
      (.seq (.setConst 5 v)
        (.seq (.sub 6 a 5)
          (.seq (.sub 7 5 a)
            (.seq (.add 6 6 7)
              (.ifZero 6 tB eB))))) :: tail)
    (ha5 : a ≠ 5) (ha6 : a ≠ 6)
    (ha_lt : st.regs a < cap) (hv_lt : v < cap) :
    let u := runSteps A P cap 9 st
    u.stack = (if st.regs a = v then tB else eB) :: tail ∧
    (∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → u.regs r = st.regs r) := by
  have hm_v : v % cap = v := Nat.mod_eq_of_lt hv_lt
  have hm_1 : (st.regs a - v) % cap = st.regs a - v := Nat.mod_eq_of_lt (by omega)
  have hm_2 : (v - st.regs a) % cap = v - st.regs a := Nat.mod_eq_of_lt (by omega)
  have hm_sum : (st.regs a - v + (v - st.regs a)) % cap = st.regs a - v + (v - st.regs a) :=
    Nat.mod_eq_of_lt (by omega)
  let s8 := runSteps A P cap 8 st
  have hs8_stk : s8.stack = (.ifZero 6 tB eB) :: tail := by
    simp [s8, runSteps_succ, runSteps_zero, stepOnce, hstk, MachineState.writeReg]
  have hs8_reg : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 7 → s8.regs r = st.regs r := by
    intro r hr5 hr6 hr7
    simp [s8, runSteps_succ, runSteps_zero, stepOnce, hstk, MachineState.writeReg,
      Function.update_of_ne hr5, Function.update_of_ne hr6, Function.update_of_ne hr7]
  have hs8_6 : s8.regs 6 = st.regs a - v + (v - st.regs a) := by
    simp [s8, runSteps_succ, runSteps_zero, stepOnce, hstk, MachineState.writeReg,
      Function.update_of_ne ha5, Function.update_of_ne ha6,
      hm_v, hm_1, hm_2, hm_sum]
  have hiff : s8.regs 6 % cap = 0 ↔ st.regs a = v := by
    rw [hs8_6, hm_sum]; omega
  have h9 : runSteps A P cap 9 st = stepOnce A P cap s8 := by
    change runSteps A P cap (8 + 1) st = stepOnce A P cap s8
    rw [runSteps_add, runSteps_succ, runSteps_zero]
  rw [h9]
  refine ⟨?_, ?_⟩
  · simp [stepOnce, hs8_stk, hiff]
  · intro r hr5 hr6 hr7
    simp [stepOnce, hs8_stk, hs8_reg r hr5 hr6 hr7]

/-- Exact execution of `checkMatchWordStmt w` in `≤ 20` steps when `x.length`, `wordBits x`,
`w.length`, and `wordBits w` all lie strictly below `cap`. -/
theorem runSteps_checkMatchWordStmt (A : Oracle) (P : Prover) (cap : Nat)
    (w : Word) (st : MachineState) (tail : List OracleStmt) (x : Word)
    (hstk : st.stack = checkMatchWordStmt w :: tail)
    (h0 : st.regs 0 = wordBits x) (h1 : st.regs 1 = x.length)
    (h4 : st.regs 4 = 0 ∨ st.regs 4 = 1)
    (hx_len : x.length < cap) (hx_bits : wordBits x < cap)
    (hw_len : w.length < cap) (hw_bits : wordBits w < cap) (hcap1 : 1 < cap) :
    ∃ t ≤ 20,
      let u := runSteps A P cap t st
      u.stack = tail ∧ u.regs 0 = wordBits x ∧ u.regs 1 = x.length ∧
      (u.regs 4 = 0 ∨ u.regs 4 = 1) ∧
      (u.regs 4 = 1 ↔ st.regs 4 = 1 ∨ x = w) := by
  let s1 := runSteps A P cap 9 st
  obtain ⟨hs1_stk, hs1_reg⟩ := runSteps_eqBranch A P cap 1 w.length
    (.seq (.setConst 5 (wordBits w))
      (.seq (.sub 6 0 5)
        (.seq (.sub 7 5 0)
          (.seq (.add 6 6 7)
            (.ifZero 6 (.setConst 4 1) .skip)))))
    .skip st tail hstk (by decide) (by decide) (by rw [h1]; exact hx_len) hw_len
  have hs1_0 : s1.regs 0 = wordBits x := by
    rw [hs1_reg 0 (by decide) (by decide) (by decide), h0]
  have hs1_1 : s1.regs 1 = x.length := by
    rw [hs1_reg 1 (by decide) (by decide) (by decide), h1]
  have hs1_4 : s1.regs 4 = st.regs 4 :=
    hs1_reg 4 (by decide) (by decide) (by decide)
  by_cases hlen : x.length = w.length
  · have hs1_stk' : s1.stack =
        (.seq (.setConst 5 (wordBits w))
          (.seq (.sub 6 0 5)
            (.seq (.sub 7 5 0)
              (.seq (.add 6 6 7)
                (.ifZero 6 (.setConst 4 1) .skip))))) :: tail := by
      simpa [s1, h1, hlen] using hs1_stk
    let s2 := runSteps A P cap 9 s1
    obtain ⟨hs2_stk, hs2_reg⟩ := runSteps_eqBranch A P cap 0 (wordBits w)
      (.setConst 4 1) .skip s1 tail hs1_stk' (by decide) (by decide)
      (by rw [hs1_0]; exact hx_bits) hw_bits
    have hs2_0 : s2.regs 0 = wordBits x := by
      rw [hs2_reg 0 (by decide) (by decide) (by decide), hs1_0]
    have hs2_1 : s2.regs 1 = x.length := by
      rw [hs2_reg 1 (by decide) (by decide) (by decide), hs1_1]
    have hs2_4 : s2.regs 4 = st.regs 4 := by
      rw [hs2_reg 4 (by decide) (by decide) (by decide), hs1_4]
    refine ⟨19, by omega, ?_⟩
    have hrun : runSteps A P cap 19 st = stepOnce A P cap s2 := by
      change runSteps A P cap (9 + 9 + 1) st = stepOnce A P cap s2
      rw [runSteps_add, runSteps_add, runSteps_succ, runSteps_zero]
    rw [hrun]
    by_cases hbits : wordBits x = wordBits w
    · have hx_eq : x = w := wordBits_injective_same_length hlen hbits
      have hs2_stk' : s2.stack = .setConst 4 1 :: tail := by
        simpa [s2, hs1_0, hbits] using hs2_stk
      have hm1 : 1 % cap = 1 := Nat.mod_eq_of_lt hcap1
      simp [stepOnce, hs2_stk', MachineState.writeReg, hs2_0, hs2_1, hm1, hx_eq]
    · have hx_ne : x ≠ w := fun h => hbits (congrArg wordBits h)
      have hs2_stk' : s2.stack = .skip :: tail := by
        simpa [s2, hs1_0, hbits] using hs2_stk
      simp [stepOnce, hs2_stk', hs2_0, hs2_1, hs2_4, h4, hx_ne]
  · have hx_ne : x ≠ w := fun h => hlen (congrArg List.length h)
    have hs1_stk' : s1.stack = .skip :: tail := by
      simpa [s1, h1, hlen] using hs1_stk
    refine ⟨10, by omega, ?_⟩
    have hrun : runSteps A P cap 10 st = stepOnce A P cap s1 := by
      change runSteps A P cap (9 + 1) st = stepOnce A P cap s1
      rw [runSteps_add, runSteps_succ, runSteps_zero]
    rw [hrun]
    simp [stepOnce, hs1_stk', hs1_0, hs1_1, hs1_4, h4, hx_ne]

/-- Exact execution of `checkMatchListStmt words` in `≤ 21 * words.length + 1` steps. -/
theorem runSteps_checkMatchListStmt (A : Oracle) (P : Prover) (cap : Nat)
    (words : List Word) (st : MachineState) (tail : List OracleStmt) (x : Word)
    (hstk : st.stack = checkMatchListStmt words :: tail)
    (h0 : st.regs 0 = wordBits x) (h1 : st.regs 1 = x.length)
    (h4 : st.regs 4 = 0 ∨ st.regs 4 = 1)
    (hx_len : x.length < cap) (hx_bits : wordBits x < cap)
    (hws : ∀ w ∈ words, w.length < cap ∧ wordBits w < cap) (hcap1 : 1 < cap) :
    ∃ t ≤ 21 * words.length + 1,
      let u := runSteps A P cap t st
      u.stack = tail ∧ u.regs 0 = wordBits x ∧ u.regs 1 = x.length ∧
      (u.regs 4 = 0 ∨ u.regs 4 = 1) ∧
      (u.regs 4 = 1 ↔ st.regs 4 = 1 ∨ x ∈ words) := by
  induction words generalizing st with
  | nil =>
    refine ⟨1, by omega, ?_⟩
    simp [checkMatchListStmt, runSteps_succ, stepOnce, hstk, h0, h1, h4]
  | cons w ws ih =>
    let s1 := stepOnce A P cap st
    have hs1 : s1 = { st with stack := checkMatchWordStmt w :: checkMatchListStmt ws :: tail } := by
      simp [s1, checkMatchListStmt, stepOnce, hstk]
    have hw := hws w List.mem_cons_self
    obtain ⟨t₁, ht₁, h2_stk, h2_0, h2_1, h2_4, h2_iff⟩ :=
      runSteps_checkMatchWordStmt A P cap w s1 (checkMatchListStmt ws :: tail) x
        (by rw [hs1]) (by rw [hs1]; exact h0) (by rw [hs1]; exact h1) (by rw [hs1]; exact h4)
        hx_len hx_bits hw.1 hw.2 hcap1
    let s2 := runSteps A P cap t₁ s1
    obtain ⟨t₂, ht₂, h3_stk, h3_0, h3_1, h3_4, h3_iff⟩ :=
      ih s2 h2_stk h2_0 h2_1 h2_4 (fun u hu => hws u (List.mem_cons_of_mem w hu))
    refine ⟨1 + t₁ + t₂, by simp only [List.length_cons]; omega, ?_⟩
    have hrun : runSteps A P cap (1 + t₁ + t₂) st = runSteps A P cap t₂ s2 := by
      rw [runSteps_add, runSteps_add, runSteps_succ, runSteps_zero]
    rw [hrun]
    refine ⟨h3_stk, h3_0, h3_1, h3_4, ?_⟩
    have h2_iff' : s2.regs 4 = 1 ↔ st.regs 4 = 1 ∨ x = w := by
      have hreg : s1.regs 4 = st.regs 4 := by rw [hs1]
      rw [← hreg]; exact h2_iff
    rw [h3_iff, h2_iff', List.mem_cons]
    exact or_assoc

/-- Every compiled finite-language DFA indicator `FiniteAutomata.decideWord words` is decided by
a concrete `0`-round, `0`-query interactive verifier (`InIPA A`) and deterministic `co-NP^A`
verifier (`InCoNPA A`, hence `InPSPACEA A`) for EVERY oracle `A`. -/
theorem compiledDFA_in_IPA_and_coNPA (words : List Word) (A : Oracle) :
    InIPA A (PNP.FiniteAutomata.decideWord words) ∧
    InCoNPA A (PNP.FiniteAutomata.decideWord words) ∧
    InPSPACEA A (PNP.FiniteAutomata.decideWord words) := by
  let M := maxWordLen words
  let spaceP : PolyBound := ⟨M + 2, 1⟩
  let timeP : PolyBound := ⟨21 * words.length + 10, 0⟩
  let witP : PolyBound := ⟨0, 0⟩
  have hexec : ∀ (x : Word) (w r : Nat) (P : Prover),
      let cap := 2 ^ spaceP.eval x.length
      let final := runSteps A P cap (timeP.eval x.length)
        (initState x w r cap (finiteListDeciderStmt words))
      final.stack = [] ∧
      stateAccepts cap final = PNP.FiniteAutomata.decideWord words x := by
    intro x w r P
    let n := x.length
    let cap := 2 ^ spaceP.eval n
    have hsp_ge : M + n + 4 ≤ spaceP.eval n := by
      dsimp [spaceP, PolyBound.eval]
      have : (M + 2 + 1) * (n + 2) ^ 1 = (M + 3) * (n + 2) := by ring
      nlinarith
    have hcap_n : 2 ^ n < cap := by
      dsimp [cap]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hcap_M : 2 ^ M < cap := by
      dsimp [cap]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hcap1 : 1 < cap := lt_of_le_of_lt Nat.one_le_two_pow hcap_n
    have hx_len : n < cap := lt_of_lt_of_le Nat.lt_two_pow_self (le_of_lt hcap_n)
    have hx_bits : wordBits x < cap := lt_trans (wordBits_lt_pow x) hcap_n
    have hws : ∀ u ∈ words, u.length < cap ∧ wordBits u < cap := by
      intro u hu
      have hle : u.length ≤ M := length_le_maxWordLen hu
      have hpow : 2 ^ u.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hle
      exact ⟨lt_of_lt_of_le Nat.lt_two_pow_self (le_trans hpow (le_of_lt hcap_M)),
        lt_of_lt_of_le (wordBits_lt_pow u) (le_trans hpow (le_of_lt hcap_M))⟩
    let st0 := initState x w r cap (finiteListDeciderStmt words)
    let st1 := runSteps A P cap 3 st0
    have hst1 : st1 =
        { st0 with
          stack := checkMatchListStmt words :: .copy 0 4 :: []
          regs := Function.update st0.regs 4 (0 % cap) } := by
      simp [st1, st0, initState, finiteListDeciderStmt, runSteps_succ, stepOnce,
        MachineState.writeReg]
    obtain ⟨tL, htL, h2_stk, _, _, h2_4, h2_iff⟩ :=
      runSteps_checkMatchListStmt A P cap words st1 [.copy 0 4] x
        (by rw [hst1])
        (by rw [hst1]; simp [st0, initState, Nat.mod_eq_of_lt hx_bits])
        (by rw [hst1]; simp [st0, initState, n, Nat.mod_eq_of_lt hx_len])
        (by rw [hst1]; simp) hx_len hx_bits hws hcap1
    let st2 := runSteps A P cap tL st1
    have h2_stk' : st2.stack = [.copy 0 4] := h2_stk
    have h2_4' : st2.regs 4 = 0 ∨ st2.regs 4 = 1 := h2_4
    have h2_iff' : st2.regs 4 = 1 ↔ st1.regs 4 = 1 ∨ x ∈ words := h2_iff
    let st3 := runSteps A P cap 1 st2
    have hst3_stk : st3.stack = [] := by
      simp [st3, runSteps_succ, stepOnce, h2_stk', MachineState.writeReg]
    have hst3_0 : st3.regs 0 = st2.regs 4 % cap := by
      simp [st3, runSteps_succ, stepOnce, h2_stk', MachineState.writeReg]
    have hrun : runSteps A P cap (3 + tL + 1) st0 = st3 := by
      rw [runSteps_add, runSteps_add]
    have htle : 3 + tL + 1 ≤ timeP.eval n := by
      dsimp [timeP, PolyBound.eval]; omega
    have heq := runSteps_eq_of_halted_le A P cap (3 + tL + 1) (timeP.eval n) st0 htle
      (by rw [hrun]; exact hst3_stk)
    refine ⟨by rw [heq, hrun]; exact hst3_stk, ?_⟩
    unfold stateAccepts
    rw [heq, hrun, hst3_0, Nat.mod_mod]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, PNP.FiniteAutomata.decideWord_iff]
    have hlt4 : st2.regs 4 < cap := by rcases h2_4' with h | h <;> omega
    rw [Nat.mod_eq_of_lt hlt4]
    have hiff4 : st2.regs 4 ≠ 0 ↔ st2.regs 4 = 1 := by rcases h2_4' with h | h <;> simp [h]
    rw [hiff4, h2_iff', hst1]
    simp
  have hcoNP : InCoNPA A (PNP.FiniteAutomata.decideWord words) := by
    let Vc : OracleCoNPVerifier := ⟨finiteListDeciderStmt words, timeP, witP, spaceP⟩
    refine ⟨Vc, ?_, ?_, ?_⟩
    · intro n
      dsimp [Vc, witP, spaceP, PolyBound.eval]
      have : (M + 2 + 1) * (n + 2) ^ 1 = (M + 3) * (n + 2) := by ring
      nlinarith
    · intro x y _
      exact (hexec x y 0 dummyProver).1
    · intro x
      constructor
      · intro hx y _
        unfold OracleCoNPVerifier.accepts OracleCoNPVerifier.run
        dsimp only [Vc]
        rw [(hexec x y 0 dummyProver).2, hx]
      · intro hall
        have h0 := hall 0 (Nat.two_pow_pos _)
        unfold OracleCoNPVerifier.accepts OracleCoNPVerifier.run at h0
        dsimp only [Vc] at h0
        rw [(hexec x 0 0 dummyProver).2] at h0
        exact h0
  have hIP : InIPA A (PNP.FiniteAutomata.decideWord words) := by
    let Vi : OracleIPVerifier := ⟨finiteListDeciderStmt words, timeP, ⟨0, 0⟩, spaceP⟩
    refine ⟨Vi, fun x => ?_⟩
    unfold OracleIPVerifier.succeedsAt
    by_cases hx : PNP.FiniteAutomata.decideWord words x = true
    · simp only [hx, ↓reduceIte]
      refine ⟨dummyProver, ?_⟩
      have hcnt : Vi.accCount A x dummyProver = 2 ^ Vi.randPoly.eval x.length := by
        unfold OracleIPVerifier.accCount OracleIPVerifier.accepts OracleIPVerifier.run
        dsimp only [Vi]
        have hall : ∀ r, stateAccepts (2 ^ spaceP.eval x.length)
            (runSteps A dummyProver (2 ^ spaceP.eval x.length) (timeP.eval x.length)
              (initState x 0 r (2 ^ spaceP.eval x.length) (finiteListDeciderStmt words))) = true :=
          fun r => by rw [(hexec x 0 r dummyProver).2, hx]
        simp [hall]
      rw [hcnt]; omega
    · simp only [hx, ↓reduceIte]
      intro P
      have hxf : PNP.FiniteAutomata.decideWord words x = false :=
        Bool.eq_false_iff.mpr hx
      have hcnt : Vi.accCount A x P = 0 := by
        unfold OracleIPVerifier.accCount OracleIPVerifier.accepts OracleIPVerifier.run
        dsimp only [Vi]
        have hall : ∀ r, stateAccepts (2 ^ spaceP.eval x.length)
            (runSteps A P (2 ^ spaceP.eval x.length) (timeP.eval x.length)
              (initState x 0 r (2 ^ spaceP.eval x.length) (finiteListDeciderStmt words))) = false :=
          fun r => by rw [(hexec x 0 r P).2, hxf]
        simp [hall]
      rw [hcnt]; simp
  exact ⟨hIP, hcoNP, inCoNPA_subset_inPSPACEA A _ hcoNP⟩

/-- **Bridge 1 (`ccgh94_finiteAutomata_bridge`):**
For every finite word list `words : List Word`, `FiniteAutomata.compile words` is regular and its
decision indicator `FiniteAutomata.decideWord words` lies in `IP^A ∩ co-NP^A ∩ PSPACE^A` for
EVERY oracle `A` (probability `1`), contrasting directly with CCGH94's test language `L_ROH A`
which lies in `co-NP^A ∩ PSPACE^A` for every `A` yet lies in `IP^A` with probability `0`. -/
theorem ccgh94_finiteAutomata_bridge (words : List Word) :
    Language.IsRegular (PNP.FiniteAutomata.compile words).accepts ∧
    (∀ A : Oracle, InIPA A (PNP.FiniteAutomata.decideWord words) ∧
      InCoNPA A (PNP.FiniteAutomata.decideWord words) ∧
      InPSPACEA A (PNP.FiniteAutomata.decideWord words)) ∧
    ProbOne (fun A => InIPA A (PNP.FiniteAutomata.decideWord words)) ∧
    ProbZero (fun A => InIPA A (L_ROH A)) := by
  have hreg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts := by
    have heq : (PNP.FiniteAutomata.compile words).accepts = {w | w ∈ words} := by
      ext w; exact PNP.FiniteAutomata.compile_accepts words w
    rw [heq]; exact PNP.FiniteAutomata.list_language_regular words
  have hall := compiledDFA_in_IPA_and_coNPA words
  have hp1 : ProbOne (fun A => InIPA A (PNP.FiniteAutomata.decideWord words)) := by
    have hemp : {A : Oracle | ¬ InIPA A (PNP.FiniteAutomata.decideWord words)} = ∅ := by
      ext A; simp [(hall A).1]
    unfold ProbOne
    rw [hemp]
    exact isDyadicNull_empty
  exact ⟨hreg, hall, hp1, lROH_in_IPA_isDyadicNull⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Verifier Enumeration & Peano Proofs -/

/-- **Bridge 2 (`ccgh94_computablePeanoProof_bridge`):**
Pairs the explicit bijective Gödel codings `encodeStmt`/`decodeStmt` and
`encodeIPVerifier`/`decodeIPVerifier` (powering the countable union over `IP` verifiers in
`lROH_in_IPA_isDyadicNull`) with primitive-recursive Peano proof verification
(`ComputablePeanoProof.checkProofPeanoNat_primrec`, `checkProofPeanoNat_iff`). -/
theorem ccgh94_computablePeanoProof_bridge :
    Function.Injective encodeStmt ∧
    (∀ V : OracleIPVerifier, decodeIPVerifier (encodeIPVerifier V) = V) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔ Proof (V := ℕ) Peano d φ) ∧
    IsDyadicNull {A : Oracle | InIPA A (L_ROH A)} :=
  ⟨encodeStmt_injective, decodeIPVerifier_encodeIPVerifier,
   PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
   lROH_in_IPA_isDyadicNull⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Relativizing `APTIME = PSPACE` vs. `IP^A ≠ PSPACE^A` -/

/-- **Bridge 3 (`ccgh94_cks_aptime_pspace_bridge`):**
Contrasts Chandra–Kozen–Stockmeyer's alternating-time/space theorem (`aptime_pspace_simulations`,
`qbfATM_eval` — a proof technique that relativizes) against CCGH94's measure-`1` random-oracle
separation `Pr_A[IP^A ≠ PSPACE^A] = 1` (showing that `IP = PSPACE` is strictly non-relativizing
and fails with probability `1` relative to a random oracle). -/
theorem ccgh94_cks_aptime_pspace_bridge :
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ A : Oracle, ∀ L : Lang, InCoNPA A L → InPSPACEA A L) ∧
    ProbOne (fun A => ¬ IPEqPSPACE A) ∧
    cantorMeasure {A : Oracle | ¬ IPEqPSPACE A} = 1 :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   inCoNPA_subset_inPSPACEA,
   ccgh94_IP_neq_PSPACE_probOne,
   probOne_imp_cantorMeasure_one ccgh94_IP_neq_PSPACE_probOne⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — `TQBF` Self-Reducibility vs. Random-Oracle `IP` -/

/-- **Bridge 4 (`ccgh94_selfReduciblePSPACE_tqbf_bridge`):**
Bridges the canonical `PSPACE`-complete `TQBF` language (`SelfReduciblePSPACE.qbfWord`,
`qbf_in_dspace`, `passesQBFLocalTests_iff_correct`) and our linear sum-check completeness/soundness
witness (`finite_degree1_sumcheck_completeness_soundness`) with CCGH94's random-oracle refutation
of `IP = PSPACE` (`roh_falsified_by_IP_eq_PSPACE`, `ccgh94_IP_neq_PSPACE_probOne`). -/
theorem ccgh94_selfReduciblePSPACE_tqbf_bridge :
    Primrec PNP.SelfReduciblePSPACE.qbfWord ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (a₀ a₁ : Rat) (S : Nat),
      (evalLinearRat a₀ a₁ 0 + evalLinearRat a₀ a₁ 1 = 2 * a₀ + a₁ ∧
        ∀ r : Fin S, evalLinearRat a₀ a₁ (r.val : Rat) = evalLinearRat a₀ a₁ (r.val : Rat)) ∧
      (∀ b₀ b₁ : Rat, (b₀ ≠ a₀ ∨ b₁ ≠ a₁) →
        ((Finset.univ : Finset (Fin S)).filter
          (fun r => evalLinearRat b₀ b₁ (r.val : Rat) = evalLinearRat a₀ a₁ (r.val : Rat))).card ≤ 1)) ∧
    (IPEqPSPACE emptyOracle → ¬ SatisfiesROH IPEqPSPACE ∧ ¬ SatisfiesROHMeasure IPEqPSPACE) :=
  ⟨PNP.SelfReduciblePSPACE.qbfWord_primrec,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   finite_degree1_sumcheck_completeness_soundness,
   roh_falsified_by_IP_eq_PSPACE⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas Capstone -/

/-- **Bridge 5 (`random_oracle_hypothesis_false_ccgh94_grand_atlas`):**
Grand capstone uniting:
1. CCGH94 Flagship Theorem 1: unconditional `L_ROH(A) ∈ co-NP^A ∩ PSPACE^A`, measure-`0` bad set
   `{A | L_ROH A ∈ IP^A}`, measure-`1` separations `Pr_A[co-NP^A ⊄ IP^A] = 1` and
   `Pr_A[IP^A ≠ PSPACE^A] = 1` (in both constructive dyadic outer measure and Mathlib's
   `cantorMeasure`), and Fortnow–Sipser's existential oracle separation;
2. CCGH94 Flagship Theorem 2: unconditional ROH refutation on `L_ROH` (`roh_falsified_for_lROH`)
   and class-level ROH refutations via `co-NP ⊆ IP` and `IP = PSPACE`;
3. CCGH94 Flagship Theorem 3: exponential query-budget sharpness, block-length sharpness
   (`b = n` vs. `b = 1` and `b = 3 * n`), and kernel-checked `decide`/`rfl` witnesses;
4. Live Bridges 1–4 (`FiniteAutomata`, `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`,
   `SelfReduciblePSPACE`);
5. Clean, non-wrapper projections from `GrandBarrierSynthesis`: constructive active-variable SAT
   equivalence (`satActiveVars`), constructive non-uniform circuit lower bound
   (`¬ InPPoly diagonalHardLang`), white-box non-extensionality of tableau compilation,
   Razborov–Rudich natural-proofs barrier, and `NP`/`co-NP` polarity equivalence. -/
theorem random_oracle_hypothesis_false_ccgh94_grand_atlas [Entailment.Consistent Peano] :
    -- (1) Flagship Theorem 1: Measure-1 separations & existential oracle corollary
    ((∀ A : Oracle, InCoNPA A (L_ROH A) ∧ InPSPACEA A (L_ROH A)) ∧
      IsDyadicNull {A : Oracle | InIPA A (L_ROH A)} ∧
      cantorMeasure {A : Oracle | InIPA A (L_ROH A)} = 0 ∧
      ProbOne (fun A => ¬ CoNPSubsetIP A) ∧
      cantorMeasure {A : Oracle | ¬ CoNPSubsetIP A} = 1 ∧
      ProbOne (fun A => ¬ IPEqPSPACE A) ∧
      cantorMeasure {A : Oracle | ¬ IPEqPSPACE A} = 1 ∧
      (∃ A : Oracle, (∃ L : Lang, InCoNPA A L ∧ ¬ InIPA A L) ∧
        (∃ L : Lang, InPSPACEA A L ∧ ¬ InIPA A L))) ∧
    -- (2) Flagship Theorem 2: Formal refutation of Bennett–Gill's Random Oracle Hypothesis
    ((¬ SatisfiesROH (fun A => InIPA A (L_ROH A)) ∧
        ¬ SatisfiesROHMeasure (fun A => InIPA A (L_ROH A))) ∧
      (CoNPSubsetIP emptyOracle →
        ¬ SatisfiesROH CoNPSubsetIP ∧ ¬ SatisfiesROHMeasure CoNPSubsetIP) ∧
      (IPEqPSPACE emptyOracle →
        ¬ SatisfiesROH IPEqPSPACE ∧ ¬ SatisfiesROHMeasure IPEqPSPACE)) ∧
    -- (3) Flagship Theorem 3: Query/block sharpness & kernel-checked `decide` / `rfl` witnesses
    ((∀ (A : Oracle) (n : Nat), 1 ≤ n →
        (evalSliceExact A n).1 = L_ROH A (unary n) ∧
        (evalSliceExact A n).2.length = n * 2 ^ n) ∧
      (∀ n : Nat, 1 ≤ n →
        let M := 2 ^ n
        (M ^ M ≤ 4 * (yesSlices M).card ∧ M ^ M ≤ 4 * (uniqueZeroSlices M).card) ∧
        (yesSlicesParam n 1).card = 1 ∧
        2 ^ (2 * n) * ((2 ^ (3 * n)) ^ (2 ^ n) - (yesSlicesParam n (3 * n)).card) ≤
          (2 ^ (3 * n)) ^ (2 ^ n)) ∧
      (countSlicesN2 isYesN2 = 81 ∧ countSlicesN2 isNo1N2 = 108) ∧
      ((allFin4 fun y₀ =>
          (List.range 16).all fun mask => decide (81 ≤ oneQueryErrCountN2 y₀ mask)) = true)) ∧
    -- (4) Live Bridges 1–4
    ((∀ words : List Word, ∀ A : Oracle, InIPA A (PNP.FiniteAutomata.decideWord words)) ∧
      Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    -- (5) Clean non-wrapper projections from `GrandBarrierSynthesis`
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hM := ccgh94_measure_one_separations
  refine ⟨⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.2.1,
      hM.2.2.2.2.2.2.2.1, exists_oracle_coNP_not_subset_IP_and_IP_neq_PSPACE⟩,
    ⟨roh_falsified_for_lROH, roh_falsified_by_coNP_subset_IP, roh_falsified_by_IP_eq_PSPACE⟩,
    ⟨query_budget_sharpness_exp_queries.1, block_length_sharpness,
      ⟨ccgh94_n2_bipartite_counts_decide.2.1, ccgh94_n2_bipartite_counts_decide.2.2.1⟩,
      ccgh94_n2_one_query_verifiers_fail_decide⟩,
    ⟨fun words A => (compiledDFA_in_IPA_and_coNPA words A).1,
      PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
      PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
      PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2,
      PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.2.2.2.2⟩⟩

end PNP.RandomOracleHypothesisFalseCCGH94Atlas
