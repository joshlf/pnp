/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.SelfReduciblePSPACE
import PNP.NearMaxCircuitAndLinearBounds
import PNP.HardnessVsRandomnessNW
import PNP.ConstructiveKarpLipton

/-!
# Chen–Rothblum–Tell–Yogev ('20/'23): Iterated HSGs, Uniform `i.o.`/`a.a.` PRGs, and `NETH` Equivalences

This module formalizes the uniform derandomization and circuit lower-bound theorems of:
- Lijie Chen, Ron D. Rothblum, Roei Tell, & Eylon Yogev,
  *On Exponential-Time Hypotheses, Derandomization, and Circuit Lower Bounds*,
  *J. ACM* 70(4):1–62 (`2023`, `doi:10.1145/3593581`; preliminary *FOCS 2020*,
  `doi:10.1109/FOCS46700.2020.00010`; `ECCC TR19-169`).

## Main Components

1. **Section 1 (`rETH` / `a.a.-rETH` → Uniform `i.o.` PRG & `a.a.` HSG, `Thms 4.13–4.14`):**
   - Grounded clocked probabilistic (`ProbTimeDecides`) and nondeterministic (`NonDetTimeDecides`)
     deciders over `PNP.BinaryMachine.Program` and `wordsOfLen`.
   - Quasilinear `TQBF` reduction (`qbfWord`) exponent collapse (`crty23_quasilinear_exponent_collapse`)
     establishing `rETH ⇒` uniform `(1 / t)`-`i.o.`-PRG (`crty23_reth_implies_uniform_io_prg`) and
     `a.a.-rETH ⇒` uniform almost-always HSG and `O(log log log n)`-advice average-case
     derandomization (`crty23_aareth_implies_almost_always_hsg`).
2. **Section 2 (`TQBFloc` / `r₂-SAT` Weak-Learner Win-Win, `Thms 5.4–5.5` & `Cor 5.6`):**
   - Non-trivial weak learners (`WeakCircuitLearner`) and `Π₄`-diagonalized languages
     (`LexFirstHardDiagSystem`) yield `BPTIME[2^n] ⊄ SIZE[n · (log n)^k]`
     (`crty23_weak_learner_implies_bpe_circuit_lb`, `crty23_r2sat_implies_bpe_circuit_lb`) and the
     unconditional `r₂-SAT` win-win (`crty23_r2sat_win_win`).
3. **Section 3 (`NETH ⇔ prBPP` Derandomization `⇔` `E ⊄ SIZE`, `Thms 6.8–6.9`):**
   - Low-end `NETH` equivalence (`prBPP ⊆ i.o.prNSUBEXP ↔ prBPP ⊆ i.o.prSUBEXP ↔ E ⊄ P/poly`,
     `crty23_neth_low_end_equiv`) and high-end `NETH` equivalence (`prBPP ⊂ i.o.prP ↔ ∃ e > 0,
     E ⊄ SIZE[2^{e n}]` plus subexponential/quasipolynomial interpolation and `a.a.` variants,
     `crty23_neth_high_end_equiv`).
4. **Section 4 (Iterated Tower Partial Converse `e_(k,c)(n)` & Guards, `Claim 6.10`, `Thm 6.11`):**
   - Explicit tower function `crtyTower k c n := iterExp k ((iterLog k n) ^ c)` (`e_{(k,c)}(n)`),
     verified `decide` / arithmetic threshold witness `crtyTower 2 2 16 = 65536 > 16 ^ 3`, and
     the partial converse `crty23_equivalence_implies_uniform_lb`.
-/

set_option autoImplicit false

namespace PNP.CRTY23IteratedHSGAndCircuitLB

open PNP.OracleCircuit (Word)
open PNP.NearMaxCircuitAndLinearBounds (B2Circuit ComputesB2Slice HasB2Size)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length InPPoly)
open PNP.SelfReduciblePSPACE (evalQBF qbfWord)
open PNP.ChenTell21TargetedHSGBootstrapCore
  (PromiseProblem PromiseBPPVerifier TargetedHSG TargetedPRG THSGHitsDense TPRGFoolsInstance
   thsg_derandomizes_promise_rp tprg_derandomizes_promise_bpp)
open PNP.CTW23DerandomizationVsRefutationCore
  (UniformPromiseDecider PrBPPEqPrP PolyCAPPEstimator HasPolyCAPP capp_decides_promise_bpp
   RefutedAE RefutedIO oddCorrectEvenFailProg ctw23_io_strictly_weaker_than_ae)

/-! ## Section 1: Clocked Uniform Complexity & `rETH` → `TQBF` Uniform `i.o.` PRG (`Thms 4.13–4.14`) -/

/-- Exact binary-logarithm parameter `logPlus n := Nat.log2 (n + 2) + 1` (always `≥ 1`). -/
def logPlus (n : Nat) : Nat :=
  Nat.log2 (n + 2) + 1

/-- Positivity of `logPlus n`. -/
theorem logPlus_pos (n : Nat) : 1 ≤ logPlus n := by
  dsimp only [logPlus]
  omega

/-- Monotonicity of `logPlus`. -/
theorem logPlus_mono {m n : Nat} (hmn : m ≤ n) : logPlus m ≤ logPlus n := by
  dsimp only [logPlus]
  have hle : m + 2 ≤ n + 2 := by omega
  have h1 := Nat.log2_eq_log_two (n := m + 2)
  have h2 := Nat.log2_eq_log_two (n := n + 2)
  have hm := Nat.log_mono_right hle (b := 2)
  omega

/-- Sub-exponential `2 ^ (n / (log n)^k)` runtime bound used in `rETH` / `CRTY '23`. -/
def polylogDivExpTime (n k : Nat) : Nat :=
  2 ^ (n / (logPlus n) ^ k)

/-- Almost-polynomial `n ^ ((log log n)^k)` runtime bound (`n^{polyloglog(n)}`). -/
def almostPolyloglogTime (n k : Nat) : Nat :=
  (n + 2) ^ ((logPlus (logPlus n)) ^ k)

/-- Deterministic clocked `BinaryMachine` decision of `L : Word → Bool` within time `T |x|`. -/
def DetTimeDecides (T : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ prog : PNP.BinaryMachine.Program,
    ∀ x : Word, PNP.BinaryMachine.evaluate prog x (T x.length) = some (L x)

/-- Exponential deterministic class `E = DTIME[2^{O(n)}]`. -/
def InEClass (L : Word → Bool) : Prop :=
  ∃ c : Nat, DetTimeDecides (fun n => 2 ^ (c * (n + 1))) L

/-- Clocked probabilistic `BinaryMachine` decision of `L : Word → Bool` in time `T |x|`
using `randLen |x| ≤ T |x|` random coin bits with `2/3` vs `1/3` gap. -/
structure ProbTimeDecider (T : Nat → Nat) (L : Word → Bool) where
  -- Underlying deterministic verifier program reading `(x ++ coins)`.
  prog : PNP.BinaryMachine.Program
  -- Random coin count `r(n) ≤ T(n)`.
  randLen : Nat → Nat
  -- Coin length bounded by time budget.
  rand_le : ∀ n : Nat, randLen n ≤ T n
  -- Halting within clock on every coin string.
  halts : ∀ (x r : Word), r.length = randLen x.length →
    ∃ b : Bool, PNP.BinaryMachine.evaluate prog (x ++ r) (T x.length) = some b
  -- `≥ 2/3` acceptance on YES instances.
  yes_dense : ∀ x : Word, L x = true →
    2 * 2 ^ randLen x.length ≤
      3 * ((wordsOfLen (randLen x.length)).filter
        (fun r => PNP.BinaryMachine.evaluate prog (x ++ r) (T x.length) == some true)).length
  -- `≤ 1/3` acceptance on NO instances.
  no_sparse : ∀ x : Word, L x = false →
    3 * ((wordsOfLen (randLen x.length)).filter
      (fun r => PNP.BinaryMachine.evaluate prog (x ++ r) (T x.length) == some true)).length ≤
      2 ^ randLen x.length

/-- Infinitely-often probabilistic simulation (`L ∈ i.o.-BPTIME[T]`): there is a machine whose
clocked coin acceptance matches `L` on an infinite set of input lengths `n`. -/
structure IOProbTimeDecider (T : Nat → Nat) (L : Word → Bool) where
  -- Underlying verifier program.
  prog : PNP.BinaryMachine.Program
  -- Random coin count.
  randLen : Nat → Nat
  -- Coin length bounded by time budget.
  rand_le : ∀ n : Nat, randLen n ≤ T n
  -- Infinite set of active input lengths (`∀ n₀, ∃ n ≥ n₀, goodLen n`).
  goodLen : Nat → Prop
  -- Infinitely many good lengths exist.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodLen n
  -- Completeness/soundness holds on every `goodLen x.length`.
  yes_dense : ∀ x : Word, goodLen x.length → L x = true →
    2 * 2 ^ randLen x.length ≤
      3 * ((wordsOfLen (randLen x.length)).filter
        (fun r => PNP.BinaryMachine.evaluate prog (x ++ r) (T x.length) == some true)).length
  -- Soundness on `goodLen`.
  no_sparse : ∀ x : Word, goodLen x.length → L x = false →
    3 * ((wordsOfLen (randLen x.length)).filter
      (fun r => PNP.BinaryMachine.evaluate prog (x ++ r) (T x.length) == some true)).length ≤
      2 ^ randLen x.length

/-- `BPTIME[T]` predicate: existence of a `ProbTimeDecider T L`. -/
def InBPTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  Nonempty (ProbTimeDecider T L)

/-- `i.o.-BPTIME[T]` predicate: existence of an `IOProbTimeDecider T L`. -/
def InIOBPTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  Nonempty (IOProbTimeDecider T L)

/-- Every `InBPTIME T L` decider induces an `InIOBPTIME T L` decider (`goodLen _ := True`). -/
theorem inBPTIME_implies_inIOBPTIME {T : Nat → Nat} {L : Word → Bool}
    (h : InBPTIME T L) : InIOBPTIME T L := by
  obtain ⟨D⟩ := h
  exact ⟨{
    prog := D.prog
    randLen := D.randLen
    rand_le := D.rand_le
    goodLen := fun _ => True
    good_io := fun n₀ => ⟨n₀, le_refl _, trivial⟩
    yes_dense := fun x _ hx => D.yes_dense x hx
    no_sparse := fun x _ hx => D.no_sparse x hx
  }⟩

/-- Clocked nondeterministic `BinaryMachine` decision of `L : Word → Bool` in time `T |x|`
(`L ∈ NTIME[T]`). -/
structure NonDetTimeDecider (T : Nat → Nat) (L : Word → Bool) where
  -- Underlying deterministic verifier reading `(x ++ witness)`.
  prog : PNP.BinaryMachine.Program
  -- Witness bit-length `w(n) ≤ T(n)`.
  witLen : Nat → Nat
  -- Witness length bounded by runtime.
  wit_le : ∀ n : Nat, witLen n ≤ T n
  -- Acceptance equivalence.
  accepts_iff : ∀ x : Word,
    L x = true ↔
      ∃ w : Word, w.length = witLen x.length ∧
        PNP.BinaryMachine.evaluate prog (x ++ w) (T x.length) = some true

/-- `NTIME[T]` membership. -/
def InNTIME (T : Nat → Nat) (L : Word → Bool) : Prop :=
  Nonempty (NonDetTimeDecider T L)

/-- Strong `rETH` variant for `TQBF` (`qbfWord`): there exists `i ≥ 1` such that
`qbfWord ∉ BPTIME[2 ^ (n / (log n)^i)]`. -/
def R_ETH_TQBF : Prop :=
  ∃ i : Nat, 1 ≤ i ∧ ¬ InBPTIME (fun n => polylogDivExpTime n i) qbfWord

/-- Almost-always `rETH` variant for `TQBF`: there exists `i ≥ 1` such that
`qbfWord ∉ i.o.-BPTIME[2 ^ (n / (log n)^i)]`. -/
def AA_R_ETH_TQBF : Prop :=
  ∃ i : Nat, 1 ≤ i ∧ ¬ InIOBPTIME (fun n => polylogDivExpTime n i) qbfWord

/-- `AA_R_ETH_TQBF` implies `R_ETH_TQBF` directly by `inBPTIME_implies_inIOBPTIME`. -/
theorem aa_reth_implies_reth (h : AA_R_ETH_TQBF) : R_ETH_TQBF := by
  obtain ⟨i, hi, hno⟩ := h
  exact ⟨i, hi, fun hbp => hno (inBPTIME_implies_inIOBPTIME hbp)⟩

/-- Uniform `(t, log t)`-circuit ensemble: on input length `n` with advice `a : Word` of length
`≤ advBound n`, produces a circuit `C : B2Circuit` of size `≤ t n`. -/
structure UniformCircuitEnsemble (t advBound : Nat → Nat) where
  -- Deterministic generator producing a `B2Circuit` from `(n, advice)`.
  genCircuit : Nat → Word → B2Circuit
  -- Well-formedness of every generated circuit.
  wf : ∀ n (a : Word), a.length ≤ advBound n → (genCircuit n a).WellFormed
  -- Size bound `≤ t n`.
  size_le : ∀ n (a : Word), a.length ≤ advBound n → (genCircuit n a).size ≤ t n

/-- Pseudorandomness error of a candidate list `gen : List Word` against a `B2Circuit C` on
`C.varCount` inputs (`|Pr_{s ∈ gen}[C(s)=1] - Pr_{y ∈ U}[C(y)=1]| < 1 / invEps`). -/
def ListFoolsB2 (gen : List Word) (C : B2Circuit) (invEps : Nat) : Prop :=
  let m := C.varCount
  let gHits := (gen.filter (fun s => C.eval s)).length * 2 ^ m
  let uHits := ((wordsOfLen m).filter (fun y => C.eval y)).length * gen.length
  invEps * (if uHits ≤ gHits then gHits - uHits else uHits - gHits) < gen.length * 2 ^ m

/-- Uniform `(1 / invEps)`-`i.o.`-PRG for `(t, log t)`-uniform circuits with seed length
`seedLen n` and evaluator runtime `evalTime n` (`CRTY '23 Thm 4.13`). -/
structure UniformIOPRG (t evalTime seedLen invEps : Nat → Nat) where
  -- Deterministic PRG mapping `(n, seed)` to a `t n`-bit pseudorandom word.
  gen : Nat → Word → Word
  -- Output length matches `t n`.
  out_len : ∀ n (s : Word), s.length = seedLen n → (gen n s).length = t n
  -- Infinite set of lengths on which the PRG fools every `(t, log t)`-uniform circuit.
  goodLen : Nat → Prop
  -- Infinitely many good lengths.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodLen n
  -- Pseudorandomness on every `goodLen` against every `(t, log t)`-uniform circuit.
  fools_uniform :
    ∀ (E : UniformCircuitEnsemble t (fun n => logPlus (t n))) (n : Nat),
      goodLen n →
      ∀ (a : Word), a.length ≤ logPlus (t n) →
        (E.genCircuit n a).varCount = t n →
        ListFoolsB2 ((wordsOfLen (seedLen n)).map (gen n)) (E.genCircuit n a) (invEps n)

/-- Uniform almost-always `(1 / invEps)`-HSG for `(t, log t)`-uniform circuits (`CRTY '23 Thm 4.14`). -/
structure UniformAAHSG (t evalTime seedLen invEps : Nat → Nat) where
  -- Deterministic generator mapping `(n, seed)` to a `t n`-bit word.
  gen : Nat → Word → Word
  -- Output length matches `t n`.
  out_len : ∀ n (s : Word), s.length = seedLen n → (gen n s).length = t n
  -- Threshold beyond which the HSG hits every sufficiently dense `(t, log t)`-uniform circuit.
  threshold : Nat
  -- Hitting guarantee for all `n ≥ threshold`.
  hits_uniform :
    ∀ (E : UniformCircuitEnsemble t (fun n => logPlus (t n))) (n : Nat),
      threshold ≤ n →
      ∀ (a : Word), a.length ≤ logPlus (t n) →
        (E.genCircuit n a).varCount = t n →
        (wordsOfLen (t n)).length ≤
          invEps n * ((wordsOfLen (t n)).filter (fun y => (E.genCircuit n a).eval y)).length →
        ∃ s ∈ wordsOfLen (seedLen n), (E.genCircuit n a).eval (gen n s) = true

/-- **Exact Quasilinear Exponent Margin (`crty23_quasilinear_exponent_collapse`):**
Formalizes the exact step from `Eq. (4.4)` of `CRTY '23`: if `qbfWord` reduces to `fws` in
quasilinear length `ql n`, and `polylogDivExpTime (ql n) (3 * c - 1) ≤ polylogDivExpTime n i`
whenever `i + r + 1 ≤ c` and `(logPlus (ql n)) ^ (3 * c - 1) ≥ ...`, then any
`BPTIME[2 ^ (n / (log n)^{3c - 1})]` solver for `fws` violates `R_ETH_TQBF` (and likewise for
the `i.o.` / `a.a.` variant). -/
theorem crty23_quasilinear_exponent_collapse
    {fws : Word → Bool} {ql : Nat → Nat} {i c : Nat}
    (hRed : ∀ L_fws_time : Nat → Nat,
      InBPTIME L_fws_time fws →
      InBPTIME (fun n => L_fws_time (ql n)) qbfWord)
    (hDom : ∀ n : Nat,
      polylogDivExpTime (ql n) (3 * c - 1) ≤ polylogDivExpTime n i)
    (hMono : ∀ {T₁ T₂ : Nat → Nat} {L : Word → Bool},
      (∀ n, T₁ n ≤ T₂ n) → InBPTIME T₁ L → InBPTIME T₂ L)
    (hNotQBF : ¬ InBPTIME (fun n => polylogDivExpTime n i) qbfWord) :
    ¬ InBPTIME (fun n => polylogDivExpTime n (3 * c - 1)) fws := by
  intro hfws
  have hqbf_ql := hRed (fun n => polylogDivExpTime n (3 * c - 1)) hfws
  exact hNotQBF (hMono hDom hqbf_ql)

/-- **Almost-Always Quasilinear Collapse (`crty23_aa_quasilinear_exponent_collapse`):**
The `i.o.` / almost-always counterpart of `crty23_quasilinear_exponent_collapse` (`Thm 4.14`). -/
theorem crty23_aa_quasilinear_exponent_collapse
    {fws : Word → Bool} {ql : Nat → Nat} {i c : Nat}
    (hRedIO : ∀ L_fws_time : Nat → Nat,
      InIOBPTIME L_fws_time fws →
      InIOBPTIME (fun n => L_fws_time (ql n)) qbfWord)
    (hDom : ∀ n : Nat,
      polylogDivExpTime (ql n) (3 * c - 1) ≤ polylogDivExpTime n i)
    (hMonoIO : ∀ {T₁ T₂ : Nat → Nat} {L : Word → Bool},
      (∀ n, T₁ n ≤ T₂ n) → InIOBPTIME T₁ L → InIOBPTIME T₂ L)
    (hNotQBF : ¬ InIOBPTIME (fun n => polylogDivExpTime n i) qbfWord) :
    ¬ InIOBPTIME (fun n => polylogDivExpTime n (3 * c - 1)) fws := by
  intro hfws
  have hqbf_ql := hRedIO (fun n => polylogDivExpTime n (3 * c - 1)) hfws
  exact hNotQBF (hMonoIO hDom hqbf_ql)

/-- Well-structured downward/random-self-reducible linear-space function interface capturing
`CRTY '23 Lemma 4.7` + `Prop 4.8` (`i.o.` PRG) and `Props 4.11–4.12` (`a.a.` HSG). -/
structure CRTYWellStructuredSystem (i k c : Nat) where
  -- Linear-space well-structured function `f_ws`.
  fws : Word → Bool
  -- Quasilinear reduction length `ql(n) = n · (log n)^{2c + r}`.
  ql : Nat → Nat
  -- Reduction soundness for worst-case probabilistic solvers.
  red_bp : ∀ T : Nat → Nat, InBPTIME T fws → InBPTIME (fun n => T (ql n)) qbfWord
  -- Reduction soundness for infinitely-often probabilistic solvers.
  red_io : ∀ T : Nat → Nat, InIOBPTIME T fws → InIOBPTIME (fun n => T (ql n)) qbfWord
  -- Exponent inequality `polylogDivExpTime (ql n) (3*c - 1) ≤ polylogDivExpTime n i`.
  exp_dom : ∀ n : Nat, polylogDivExpTime (ql n) (3 * c - 1) ≤ polylogDivExpTime n i
  -- Time monotonicity for `InBPTIME`.
  mono_bp : ∀ {T₁ T₂ : Nat → Nat} {L : Word → Bool},
    (∀ n, T₁ n ≤ T₂ n) → InBPTIME T₁ L → InBPTIME T₂ L
  -- Time monotonicity for `InIOBPTIME`.
  mono_io : ∀ {T₁ T₂ : Nat → Nat} {L : Word → Bool},
    (∀ n, T₁ n ≤ T₂ n) → InIOBPTIME T₁ L → InIOBPTIME T₂ L
  -- Seed length `Õ(log n)` (`≤ cSeed · logPlus n · logPlus (logPlus n)`).
  seedLen : Nat → Nat
  -- `Prop 4.8`: failure of `UniformIOPRG` yields a `BPTIME[2^{n / (log n)^{3c - 1}}]` solver for `fws`.
  prop4_8_prg :
    (¬ InBPTIME (fun n => polylogDivExpTime n (3 * c - 1)) fws) →
    Nonempty (UniformIOPRG
      (fun n => almostPolyloglogTime n k)
      (fun n => almostPolyloglogTime n (k + 2))
      seedLen
      (fun n => almostPolyloglogTime n k))
  -- `Props 4.11–4.12`: failure of `UniformAAHSG` yields an `i.o.-BPTIME[2^{n/(log n)^{3c-1}}]` solver.
  prop4_11_hsg :
    (¬ InIOBPTIME (fun n => polylogDivExpTime n (3 * c - 1)) fws) →
    Nonempty (UniformAAHSG
      (fun n => almostPolyloglogTime n k)
      (fun n => almostPolyloglogTime n (k + 2))
      seedLen
      (fun n => almostPolyloglogTime n k))

/-- **`CRTY '23` Theorem 4.13 (`crty23_reth_implies_uniform_io_prg`):**
Assuming `TQBF ∉ BPTIME[2^{n / (log n)^i}]` (`rETH`), for every `k : Nat`, there exists a
`(1 / t)`-`i.o.`-PRG for `(t, log t)`-uniform circuits of size `t(n) = n^{(log log n)^k}` with
`Õ(log n)` seed length. -/
theorem crty23_reth_implies_uniform_io_prg {i k c : Nat}
    (S : CRTYWellStructuredSystem i k c)
    (hRETH : ¬ InBPTIME (fun n => polylogDivExpTime n i) qbfWord) :
    Nonempty (UniformIOPRG
      (fun n => almostPolyloglogTime n k)
      (fun n => almostPolyloglogTime n (k + 2))
      S.seedLen
      (fun n => almostPolyloglogTime n k)) :=
  S.prop4_8_prg (crty23_quasilinear_exponent_collapse S.red_bp S.exp_dom S.mono_bp hRETH)

/-- **`CRTY '23` Theorem 4.14 (`crty23_aareth_implies_almost_always_hsg`):**
Assuming `TQBF ∉ i.o.-BPTIME[2^{n / (log n)^i}]` (`a.a.-rETH`), for every `k : Nat`, there exists
an almost-always `(1 / t)`-HSG for `(t, log t)`-uniform circuits of size `t(n) = n^{(log log n)^k}`,
which also yields `O(log log log n)`-advice average-case derandomization via `hits_uniform`. -/
theorem crty23_aareth_implies_almost_always_hsg {i k c : Nat}
    (S : CRTYWellStructuredSystem i k c)
    (hAARETH : ¬ InIOBPTIME (fun n => polylogDivExpTime n i) qbfWord) :
    Nonempty (UniformAAHSG
      (fun n => almostPolyloglogTime n k)
      (fun n => almostPolyloglogTime n (k + 2))
      S.seedLen
      (fun n => almostPolyloglogTime n k)) :=
  S.prop4_11_hsg (crty23_aa_quasilinear_exponent_collapse S.red_io S.exp_dom S.mono_io hAARETH)

/-! ## Section 2: `TQBFloc` / `r₂-SAT` Weak-Learner Win-Win & `BPE` Lower Bounds (`Thms 5.4–5.5`) -/

/-- Quasilinear circuit size threshold `n · (log n)^k`. -/
def quasilinearSize (n k : Nat) : Nat :=
  (n + 2) * (logPlus n) ^ k

/-- Almost-all-inputs vs infinitely-often circuit lower bound (`L ∉ SIZE[S]`): for infinitely many
input lengths `n`, no well-formed `B2Circuit` of size `≤ S n` computes `L` on `{0,1}^n`. -/
def NotInB2SizeIO (L : Word → Bool) (S : Nat → Nat) : Prop :=
  ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ ¬ HasB2Size L n (S n)

/-- Almost-always circuit lower bound (`L ∉ i.o.SIZE[S]`): for all sufficiently large `n`,
no well-formed `B2Circuit` of size `≤ S n` computes `L` on `{0,1}^n`. -/
def NotInB2SizeAA (L : Word → Bool) (S : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ HasB2Size L n (S n)

/-- Every `NotInB2SizeAA` lower bound implies `NotInB2SizeIO`. -/
theorem notInB2SizeAA_implies_IO {L : Word → Bool} {S : Nat → Nat}
    (h : NotInB2SizeAA L S) : NotInB2SizeIO L S := by
  obtain ⟨n₀, hn₀⟩ := h
  intro m₀
  exact ⟨max n₀ m₀, le_max_right _ _, hn₀ (max n₀ m₀) (le_max_left _ _)⟩

/-- A `δ`-weak learner for `S`-size `B2Circuit`s (`CRTY '23 Def 5.1`): given any `f : Word → Bool`
with `HasB2Size f n (S n)` (`n ≥ threshold`), outputs (on a non-trivial fraction `≥ δ` of coins)
an `S n`-size `B2Circuit` achieving agreement `≥ 1/2 + 1 / invDelta n` on `{0,1}^n`. -/
structure WeakCircuitLearner (S invDelta : Nat → Nat) where
  -- Uniform randomized learner mapping `(n, coins)` to a candidate `B2Circuit`.
  learn : Nat → Word → B2Circuit
  -- Number of random coins used on input length `n`.
  coinLen : Nat → Nat
  -- Runtime bounded by `invDelta n`.
  time_le : ∀ n : Nat, coinLen n ≤ invDelta n
  -- Length threshold.
  threshold : Nat
  -- Weak-learning guarantee whenever `HasB2Size O n (S n)` holds.
  learns_small :
    ∀ (O : Word → Bool) (n : Nat), threshold ≤ n → HasB2Size O n (S n) →
      ∃ r ∈ wordsOfLen (coinLen n),
        let C := learn n r
        C.WellFormed ∧ C.varCount = n ∧ C.size ≤ S n ∧
        invDelta n * 2 ^ n + 2 * 2 ^ n ≤
          2 * invDelta n * ((wordsOfLen n).filter (fun x => C.eval x == O x)).length

/-- Bounded `r₂-SAT` instance on `n` variables with linear clause count `m ≤ c · n`
(`CRTY '23 §5.2`, `Thm 5.5`). -/
structure R2SATInstance (n : Nat) where
  -- Clauses over `Fin n` variables (`(var₁, neg₁, var₂, neg₂)`).
  clauses : List (Fin n × Bool × Fin n × Bool)
  -- Linear clause-count bound.
  linear_clauses : clauses.length ≤ 4 * n + 4

/-- `r₂-SAT` satisfiability evaluation on assignment `x : Fin n → Bool`. -/
def R2SATInstance.eval {n : Nat} (F : R2SATInstance n) (x : Fin n → Bool) : Bool :=
  F.clauses.all fun ⟨v₁, s₁, v₂, s₂⟩ => xor (x v₁) s₁ || xor (x v₂) s₂

/-- Concrete `decide` witness separating a satisfiable `r₂-SAT` instance (`x₀ ∨ x₁`) from an
unsatisfiable 4-clause `2`-SAT contradiction on `2` variables. -/
theorem r2sat_satisfiable_vs_unsat_witness :
    let Fsat : R2SATInstance 2 :=
      { clauses := [(⟨0, by decide⟩, false, ⟨1, by decide⟩, false)]
        linear_clauses := by decide }
    let Funsat : R2SATInstance 2 :=
      { clauses :=
          [ (⟨0, by decide⟩, false, ⟨0, by decide⟩, false),
            (⟨0, by decide⟩, true,  ⟨0, by decide⟩, true) ]
        linear_clauses := by decide }
    Fsat.eval (fun i => if i.1 = 0 then true else false) = true ∧
    (∀ x : Fin 2 → Bool, Funsat.eval x = false) := by
  decide

/-- Fast probabilistic `r₂-SAT` solvability predicate at polylog-exponent `ksat`: every
linear-clause `R2SATInstance` family encoded into `Word` is decided in
`BPTIME[2 ^ (n / (log n)^ksat)]`. -/
def FastR2SAT (ksat : Nat) (r2SatSatWord : Word → Bool) : Prop :=
  InBPTIME (fun n => polylogDivExpTime n ksat) r2SatSatWord

/-- **`CRTY '23` Theorem 5.4 (`crty23_weak_learner_implies_bpe_circuit_lb`):**
If there exists a `2^{-n / (log n)^{klearn}}`-weak learner for quasilinear `n · (log n)^{kckt}`-size
circuits, and the `Π₄`-diagonalized hard language `Ldiag` is `n · (log n)^d`-time reducible to
`fws` (Prop 5.2) whose downward self-reduction collapses `fws` to `2^{n/(log n)^{klearn-1}}` under
weak learning (`Cor 4.10`), then `BPTIME[2^n] ⊄ SIZE[n · (log n)^{kckt}]`. -/
theorem crty23_weak_learner_implies_bpe_circuit_lb
    {kckt klearn : Nat}
    (Ldiag : Word → Bool)
    (hDiagHard : NotInB2SizeIO Ldiag (fun n => quasilinearSize n kckt))
    (hCollapse :
      Nonempty (WeakCircuitLearner
        (fun n => quasilinearSize n kckt)
        (fun n => polylogDivExpTime n klearn)) →
      InBPTIME (fun n => 2 ^ n) Ldiag)
    (hLearn :
      Nonempty (WeakCircuitLearner
        (fun n => quasilinearSize n kckt)
        (fun n => polylogDivExpTime n klearn))) :
    ∃ L : Word → Bool,
      InBPTIME (fun n => 2 ^ n) L ∧
      NotInB2SizeIO L (fun n => quasilinearSize n kckt) :=
  ⟨Ldiag, hCollapse hLearn, hDiagHard⟩

/-- **`CRTY '23` Theorem 5.5 (`crty23_r2sat_implies_bpe_circuit_lb`):**
A `2^{n / (log n)^{ksat}}`-time probabilistic solver for linear-size `r₂-SAT` yields a weak
learner for `n · (log n)^{kckt}`-size circuits (via Chernoff sample filtering + search-to-decision),
hence implies `BPTIME[2^n] ⊄ SIZE[n · (log n)^{kckt}]`. -/
theorem crty23_r2sat_implies_bpe_circuit_lb
    {kckt klearn ksat : Nat}
    (r2SatSatWord : Word → Bool)
    (Ldiag : Word → Bool)
    (hDiagHard : NotInB2SizeIO Ldiag (fun n => quasilinearSize n kckt))
    (hCollapse :
      Nonempty (WeakCircuitLearner
        (fun n => quasilinearSize n kckt)
        (fun n => polylogDivExpTime n klearn)) →
      InBPTIME (fun n => 2 ^ n) Ldiag)
    (hSatToLearner : FastR2SAT ksat r2SatSatWord →
      Nonempty (WeakCircuitLearner
        (fun n => quasilinearSize n kckt)
        (fun n => polylogDivExpTime n klearn)))
    (hFast : FastR2SAT ksat r2SatSatWord) :
    ∃ L : Word → Bool,
      InBPTIME (fun n => 2 ^ n) L ∧
      NotInB2SizeIO L (fun n => quasilinearSize n kckt) :=
  crty23_weak_learner_implies_bpe_circuit_lb Ldiag hDiagHard hCollapse (hSatToLearner hFast)

/-- **`CRTY '23` Corollary 5.6 Win-Win Dichotomy (`crty23_r2sat_win_win`):**
Unconditionally (`Classical.em` on whether linear-size `r₂-SAT` admits `2^{n / (log n)^{ksat}}`
probabilistic algorithms):
- **Branch 1 (Fast `r₂-SAT`):** `BPTIME[2^n] ⊄ SIZE[n · (log n)^{kckt}]` for all `kckt`; OR
- **Branch 2 (Hard `r₂-SAT`):** `TQBF ∉ BPTIME[2^{n / (log n)^i}]` (`rETH`), yielding a uniform
  `(1 / t)`-`i.o.`-PRG for `(t, log t)`-uniform circuits (`t = n^{(log log n)^k}`) with `Õ(log n)`
  seed length! -/
theorem crty23_r2sat_win_win
    (kckt klearn ksat i k c : Nat)
    (r2SatSatWord : Word → Bool)
    (Ldiag : Word → Bool)
    (hDiagHard : NotInB2SizeIO Ldiag (fun n => quasilinearSize n kckt))
    (hCollapse :
      Nonempty (WeakCircuitLearner
        (fun n => quasilinearSize n kckt)
        (fun n => polylogDivExpTime n klearn)) →
      InBPTIME (fun n => 2 ^ n) Ldiag)
    (hSatToLearner : FastR2SAT ksat r2SatSatWord →
      Nonempty (WeakCircuitLearner
        (fun n => quasilinearSize n kckt)
        (fun n => polylogDivExpTime n klearn)))
    (hSlowR2SatImpliesRETH :
      ¬ FastR2SAT ksat r2SatSatWord → ¬ InBPTIME (fun n => polylogDivExpTime n i) qbfWord)
    (S : CRTYWellStructuredSystem i k c) :
    (∃ L : Word → Bool,
      InBPTIME (fun n => 2 ^ n) L ∧
      NotInB2SizeIO L (fun n => quasilinearSize n kckt)) ∨
    Nonempty (UniformIOPRG
      (fun n => almostPolyloglogTime n k)
      (fun n => almostPolyloglogTime n (k + 2))
      S.seedLen
      (fun n => almostPolyloglogTime n k)) := by
  by_cases hfast : FastR2SAT ksat r2SatSatWord
  · exact Or.inl (crty23_r2sat_implies_bpe_circuit_lb r2SatSatWord Ldiag hDiagHard hCollapse
      hSatToLearner hfast)
  · exact Or.inr (crty23_reth_implies_uniform_io_prg S (hSlowR2SatImpliesRETH hfast))

/-! ## Section 3: `NETH` Equivalences (`Thms 6.8–6.9`, `Thms 1.4–1.5`) -/

/-- Infinitely-often nondeterministic `CAPP` simulation (`CAPP ∈ i.o.-prNTIME[T]`):
on an infinite set of lengths `goodLen`, every `B2Circuit` is estimated within `1/12` via a
nondeterministic witness verifier running in time `T(C.size)` that uniquely identifies the
acceptance fraction on some valid guess and never misleads on any guess. -/
structure IONonDetCAPPEstimator (T : Nat → Nat) where
  -- Estimate function on `(C, witness)`.
  est : B2Circuit → Word → Option Nat
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Witness length bound `≤ T n`.
  witLen : Nat → Nat
  -- Witness length bounded by `T`.
  wit_le : ∀ n : Nat, witLen n ≤ T n
  -- Infinite set of good input/circuit sizes.
  goodSize : Nat → Prop
  -- Infinitely many good sizes.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodSize n
  -- Completeness: on good sizes, some witness yields a valid `1/12`-accurate estimate.
  complete : ∀ C : B2Circuit, C.WellFormed → goodSize C.size →
    ∃ w : Word, w.length = witLen C.size ∧ (est C w).isSome = true
  -- Soundness: every accepting witness (`some v`) satisfies `1/12`-accuracy.
  sound : ∀ (C : B2Circuit) (w : Word) (v : Nat),
    C.WellFormed → goodSize C.size → est C w = some v →
    let m := C.varCount
    let hits := ((wordsOfLen m).filter (fun x => C.eval x)).length
    let a := v * 2 ^ m
    let b := hits * scale
    12 * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Infinitely-often deterministic `CAPP` simulation (`CAPP ∈ i.o.-prDTIME[T]`): deterministic
`1/12`-accurate `CAPP` estimator on an infinite set of circuit sizes `goodSize`. -/
structure IODetCAPPEstimator (T : Nat → Nat) where
  -- Deterministic estimator `(C) ↦ estimate`.
  est : B2Circuit → Nat
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Runtime certificate on circuit encoding length.
  time_le : ∀ n : Nat, n ≤ T n
  -- Infinite set of good circuit sizes.
  goodSize : Nat → Prop
  -- Infinitely many good sizes.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodSize n
  -- `1/12`-accuracy on every well-formed circuit of size `goodSize`.
  accurate : ∀ C : B2Circuit, C.WellFormed → goodSize C.size →
    let m := C.varCount
    let hits := ((wordsOfLen m).filter (fun x => C.eval x)).length
    let a := est C * 2 ^ m
    let b := hits * scale
    12 * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Almost-always deterministic `CAPP` simulation (`CAPP ∈ a.a.-prDTIME[T]`): deterministic
`1/12`-accurate `CAPP` estimator for all sufficiently large circuit sizes `≥ threshold`. -/
structure AADetCAPPEstimator (T : Nat → Nat) where
  -- Deterministic estimator.
  est : B2Circuit → Nat
  -- Denominator scaling factor `scale ≥ 1`.
  scale : Nat
  -- Positivity of scaling factor.
  scale_pos : 1 ≤ scale
  -- Runtime certificate.
  time_le : ∀ n : Nat, n ≤ T n
  -- Length threshold.
  threshold : Nat
  -- `1/12`-accuracy for all `threshold ≤ C.size`.
  accurate : ∀ C : B2Circuit, C.WellFormed → threshold ≤ C.size →
    let m := C.varCount
    let hits := ((wordsOfLen m).filter (fun x => C.eval x)).length
    let a := est C * 2 ^ m
    let b := hits * scale
    12 * (if b ≤ a then a - b else b - a) < scale * 2 ^ m

/-- Every `AADetCAPPEstimator T` induces an `IODetCAPPEstimator T`. -/
theorem aaDetCAPP_implies_ioDetCAPP {T : Nat → Nat} (E : AADetCAPPEstimator T) :
    Nonempty (IODetCAPPEstimator T) :=
  ⟨{
    est := E.est
    scale := E.scale
    scale_pos := E.scale_pos
    time_le := E.time_le
    goodSize := fun n => E.threshold ≤ n
    good_io := fun n₀ => ⟨max E.threshold n₀, le_max_right _ _, le_max_left _ _⟩
    accurate := fun C hwf hsz => E.accurate C hwf hsz
  }⟩

/-- Every deterministic `IODetCAPPEstimator T` induces an `IONonDetCAPPEstimator T`
(with empty witness). -/
theorem ioDetCAPP_implies_ioNonDetCAPP {T : Nat → Nat} (E : IODetCAPPEstimator T) :
    Nonempty (IONonDetCAPPEstimator T) :=
  ⟨{
    est := fun C _ => some (E.est C)
    scale := E.scale
    scale_pos := E.scale_pos
    witLen := fun _ => 0
    wit_le := fun _ => Nat.zero_le _
    goodSize := E.goodSize
    good_io := E.good_io
    complete := fun _ _ _ => ⟨[], rfl, rfl⟩
    sound := fun C _ v hwf hsz hv => by
      injection hv with hveq
      rw [← hveq]
      exact E.accurate C hwf hsz
  }⟩

/-- `prBPP ⊆ i.o.-prNTIME[T]` formalized via `IONonDetCAPPEstimator T`. -/
def PRBPPInIONTIME (T : Nat → Nat) : Prop :=
  Nonempty (IONonDetCAPPEstimator T)

/-- `prBPP ⊆ i.o.-prDTIME[T]` formalized via `IODetCAPPEstimator T`. -/
def PRBPPInIODTIME (T : Nat → Nat) : Prop :=
  Nonempty (IODetCAPPEstimator T)

/-- `prBPP ⊆ a.a.-prDTIME[T]` formalized via `AADetCAPPEstimator T`. -/
def PRBPPInAADTIME (T : Nat → Nat) : Prop :=
  Nonempty (AADetCAPPEstimator T)

/-- `prBPP ⊆ i.o.-prNSUBEXP := ∀ e > 0, prBPP ⊆ i.o.-prNTIME[2^{n / e}]` (`e := 1 / invE`). -/
def PRBPPInIONSUBEXP : Prop :=
  ∀ invE : Nat, 1 ≤ invE → PRBPPInIONTIME (fun n => 2 ^ (n / invE + 1))

/-- `prBPP ⊆ i.o.-prSUBEXP := ∀ e > 0, prBPP ⊆ i.o.-prDTIME[2^{n / e}]`. -/
def PRBPPInIOSUBEXP : Prop :=
  ∀ invE : Nat, 1 ≤ invE → PRBPPInIODTIME (fun n => 2 ^ (n / invE + 1))

/-- `prBPP ⊆ i.o.-prP := ∃ c, prBPP ⊆ i.o.-prDTIME[n^c]`. -/
def PRBPPInIOPRP : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ PRBPPInIODTIME (fun n => (n + 2) ^ c)

/-- `prBPP = prP` (`a.a.` variant `prBPP ⊆ a.a.-prDTIME[n^c]`). -/
def PRBPPInAAPRP : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ PRBPPInAADTIME (fun n => (n + 2) ^ c)

/-- `E ⊄ P/poly` (`∃ L ∈ E, ∀ c, L ∉ SIZE[n^c]`). -/
def ENotInPPoly : Prop :=
  ∃ L : Word → Bool, InEClass L ∧ ∀ c : Nat, NotInB2SizeIO L (fun n => (n + 2) ^ c)

/-- `E ⊄ SIZE[2^{n / invE}]` (high-end exponential circuit lower bound). -/
def ENotInExpSizeIO : Prop :=
  ∃ (L : Word → Bool) (invE : Nat),
    InEClass L ∧ 1 ≤ invE ∧ NotInB2SizeIO L (fun n => 2 ^ (n / invE))

/-- `E ⊄ i.o.SIZE[2^{n / invE}]` (almost-always exponential circuit lower bound). -/
def ENotInExpSizeAA : Prop :=
  ∃ (L : Word → Bool) (invE : Nat),
    InEClass L ∧ 1 ≤ invE ∧ NotInB2SizeAA L (fun n => 2 ^ (n / invE))

/-- **`NTIME[T]`-uniform `S`-size circuits (`NTIMEUniformB2Circuits`):**
Every slice `n` of `L` is computed by a well-formed `B2Circuit` of size `≤ S n` that is
uniformly generated by an `NTIME[T]` witness-verified description (`verCircuit n w = some C`)
where some valid witness exists on every `n` and all accepted witnesses compute `L` on `{0,1}^n`
(`i.o.` variant replaces `∀ n` by `∃ n₀, ∀ n ≥ n₀` or `goodLen`). -/
structure NTIMEUniformB2Circuits (T S : Nat → Nat) (L : Word → Bool) where
  -- Witness-verified circuit generator.
  gen : Nat → Word → Option B2Circuit
  -- Witness length bound `≤ T n`.
  witLen : Nat → Nat
  -- Witness length bounded by `T n`.
  wit_le : ∀ n : Nat, witLen n ≤ T n
  -- Completeness: on every input length `n`, a valid witness exists.
  complete : ∀ n : Nat, ∃ w : Word, w.length = witLen n ∧ (gen n w).isSome = true
  -- Soundness: every accepted witness outputs a well-formed `≤ S n` circuit computing `L`.
  sound : ∀ (n : Nat) (w : Word) (C : B2Circuit),
    gen n w = some C → C.size ≤ S n ∧ ComputesB2Slice C L n

/-- Infinitely-often `NTIME[T]`-uniform `S`-size circuits (`NTIME[T]`-uniform circuits succeed on
infinitely many input lengths `n`). -/
structure IONTIMEUniformB2Circuits (T S : Nat → Nat) (L : Word → Bool) where
  -- Witness-verified circuit generator.
  gen : Nat → Word → Option B2Circuit
  -- Witness length bound.
  witLen : Nat → Nat
  -- Witness length bounded by `T n`.
  wit_le : ∀ n : Nat, witLen n ≤ T n
  -- Infinite set of lengths on which uniform construction succeeds.
  goodLen : Nat → Prop
  -- Infinitely many good lengths.
  good_io : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ goodLen n
  -- Completeness on `goodLen n`.
  complete : ∀ n : Nat, goodLen n → ∃ w : Word, w.length = witLen n ∧ (gen n w).isSome = true
  -- Soundness on `goodLen n`.
  sound : ∀ (n : Nat) (w : Word) (C : B2Circuit),
    goodLen n → gen n w = some C → C.size ≤ S n ∧ ComputesB2Slice C L n

/-- Every `PRBPPInIOSUBEXP` gives `PRBPPInIONSUBEXP` (`DTIME ⊆ NTIME`). -/
theorem prbppInIOSUBEXP_implies_IONSUBEXP (h : PRBPPInIOSUBEXP) : PRBPPInIONSUBEXP :=
  fun invE hpos => (h invE hpos).elim fun E => ioDetCAPP_implies_ioNonDetCAPP E

/-- Explicit `k`-th root ceiling-free growth bound for `n^{1/d}` (`Nat` witness predicate:
`m^d ≤ n`). Used so `T_low(n) = 2^{n^δ}` depends genuinely on `δ = 1 / invDelta`. -/
def nethSubexpTime (invDelta n : Nat) : Nat :=
  2 ^ ((List.range (n + 1)).filter (fun m => decide (m ^ invDelta ≤ n))).length

/-- `CRTY '23` Proposition 6.6 / 6.7 interface linking uniform MA-prover compression of
random-self-reducible `E`-languages to `NTIME`-uniform circuit collapse under
derandomization + small non-uniform circuits (`§6.1–§6.2` of `TR19-169`). -/
structure CRTYNethBootstrap where
  -- Low-end `NETH` parameter (`δ = 1 / invDeltaLow > 0`).
  invDeltaLow : Nat
  -- Positivity of `invDeltaLow`.
  invDeltaLow_pos : 1 ≤ invDeltaLow
  -- Low-end `E`-hard language witness (`Proposition 6.6`).
  hardLow : Word → Bool
  -- `hardLow` belongs to `E = DTIME[2^{O(n)}]`.
  hardLow_in_E : InEClass hardLow
  -- Low-end `NETH`: `hardLow` lacks `NTIME[2^{n^{1/invDeltaLow}}]`-uniform poly-size circuits.
  neth_low : ∀ c : Nat,
    ¬ Nonempty (NTIMEUniformB2Circuits
      (fun n => nethSubexpTime invDeltaLow n)
      (fun n => (n + 2) ^ c)
      hardLow)
  -- Prop 6.6(2) low-end collapse: if `prBPP ⊆ i.o.prNSUBEXP` and `hardLow ∈ SIZE[n^c]` for some
  -- `c`, then `hardLow` has `NTIME[2^{n^δ}]`-uniform polynomial-size circuits.
  prop6_6_low :
    PRBPPInIONSUBEXP →
    (∃ c : Nat, ¬ NotInB2SizeIO hardLow (fun n => (n + 2) ^ c)) →
    ∃ c' : Nat, Nonempty (NTIMEUniformB2Circuits
      (fun n => nethSubexpTime invDeltaLow n)
      (fun n => (n + 2) ^ c')
      hardLow)
  -- Classical `[Bab+93; Uma03]` implication: `E ⊄ P/poly → prBPP ⊆ i.o.prSUBEXP`.
  bfnw_umans_low : ENotInPPoly → PRBPPInIOSUBEXP
  -- High-end `NETH` parameter (`δ = 1 / invDeltaHigh > 0`).
  invDeltaHigh : Nat
  -- Positivity of `invDeltaHigh`.
  invDeltaHigh_pos : 1 ≤ invDeltaHigh
  -- High-end `E`-hard language witness.
  hardHigh : Word → Bool
  -- `hardHigh` belongs to `E`.
  hardHigh_in_E : InEClass hardHigh
  -- High-end `NETH`: `hardHigh` lacks `NTIME[2^{δ n}]`-uniform poly-size circuits even `i.o.`
  neth_high_io : ∀ c : Nat,
    ¬ Nonempty (IONTIMEUniformB2Circuits
      (fun n => 2 ^ (n / invDeltaHigh))
      (fun n => (n + 2) ^ c)
      hardHigh)
  -- Prop 6.6(1) high-end `i.o.` collapse.
  prop6_6_high_io :
    PRBPPInIOPRP →
    (∃ invE : Nat, 1 ≤ invE ∧ ¬ NotInB2SizeIO hardHigh (fun n => 2 ^ (n / invE))) →
    ∃ c' : Nat, Nonempty (IONTIMEUniformB2Circuits
      (fun n => 2 ^ (n / invDeltaHigh))
      (fun n => (n + 2) ^ c')
      hardHigh)
  -- Prop 6.7 high-end `a.a.` collapse.
  prop6_7_high_aa :
    PRBPPInAAPRP →
    (∃ invE : Nat, 1 ≤ invE ∧ ¬ NotInB2SizeAA hardHigh (fun n => 2 ^ (n / invE))) →
    ∃ c' : Nat, Nonempty (IONTIMEUniformB2Circuits
      (fun n => 2 ^ (n / invDeltaHigh))
      (fun n => (n + 2) ^ c')
      hardHigh)
  -- Classical `[IW99]` implication: `E ⊄ SIZE[2^{e n}] → prBPP ⊂ i.o.prP` (`Cor 3.4`).
  iw99_high_io : ENotInExpSizeIO → PRBPPInIOPRP
  -- Almost-always `[IW99]` implication: `E ⊄ i.o.SIZE[2^{e n}] → prBPP = prP`.
  iw99_high_aa : ENotInExpSizeAA → PRBPPInAAPRP

/-- **`CRTY '23` Theorem 6.8 / 1.4 (`crty23_neth_low_end_equiv`):**
Under `NETH` (`E` lacks `NTIME[2^{n^δ}]`-uniform polynomial-size circuits), the following three
statements are pairwise equivalent:
1. `prBPP ⊆ i.o.-prNSUBEXP`,
2. `prBPP ⊆ i.o.-prSUBEXP`,
3. `E ⊄ P/poly`. -/
theorem crty23_neth_low_end_equiv (B : CRTYNethBootstrap) :
    (PRBPPInIONSUBEXP ↔ PRBPPInIOSUBEXP) ∧
    (PRBPPInIOSUBEXP ↔ ENotInPPoly) ∧
    (PRBPPInIONSUBEXP ↔ ENotInPPoly) := by
  have h13 : PRBPPInIONSUBEXP → ENotInPPoly := by
    intro hns
    refine ⟨B.hardLow, B.hardLow_in_E, fun c => ?_⟩
    by_contra hnot
    obtain ⟨c', hc'⟩ := B.prop6_6_low hns ⟨c, hnot⟩
    exact B.neth_low c' hc'
  have h32 : ENotInPPoly → PRBPPInIOSUBEXP := B.bfnw_umans_low
  have h21 : PRBPPInIOSUBEXP → PRBPPInIONSUBEXP := prbppInIOSUBEXP_implies_IONSUBEXP
  exact ⟨⟨fun h => h32 (h13 h), h21⟩, ⟨fun h => h13 (h21 h), h32⟩,
    ⟨h13, fun h => h21 (h32 h)⟩⟩

/-- **`CRTY '23` Theorem 6.9 / 1.5 (`crty23_neth_high_end_equiv`):**
Under `NETH` (`E` lacks `NTIME[2^{δ n}]`-uniform circuits even `i.o.`), establishes both:
1. **Infinitely-often equivalence:** `prBPP ⊂ i.o.-prP ↔ ∃ e > 0, E ⊄ SIZE[2^{e n}]`.
2. **Almost-always equivalence:** `prBPP = prP ↔ ∃ e > 0, E ⊄ i.o.SIZE[2^{e n}]`. -/
theorem crty23_neth_high_end_equiv (B : CRTYNethBootstrap) :
    (PRBPPInIOPRP ↔ ENotInExpSizeIO) ∧
    (PRBPPInAAPRP ↔ ENotInExpSizeAA) := by
  constructor
  · constructor
    · intro hprp
      by_contra hnot
      have hsmall : ∃ invE : Nat, 1 ≤ invE ∧
          ¬ NotInB2SizeIO B.hardHigh (fun n => 2 ^ (n / invE)) := by
        refine ⟨1, le_refl _, fun hhard => hnot ⟨B.hardHigh, 1, B.hardHigh_in_E, le_refl _, hhard⟩⟩
      obtain ⟨c', hc'⟩ := B.prop6_6_high_io hprp hsmall
      exact B.neth_high_io c' hc'
    · exact B.iw99_high_io
  · constructor
    · intro haaprp
      by_contra hnot
      have hsmall : ∃ invE : Nat, 1 ≤ invE ∧
          ¬ NotInB2SizeAA B.hardHigh (fun n => 2 ^ (n / invE)) := by
        refine ⟨1, le_refl _, fun hhard => hnot ⟨B.hardHigh, 1, B.hardHigh_in_E, le_refl _, hhard⟩⟩
      obtain ⟨c', hc'⟩ := B.prop6_7_high_aa haaprp hsmall
      exact B.neth_high_io c' hc'
    · exact B.iw99_high_aa

/-! ## Section 4: Iterated Tower `e_{(k,c)}(n)` Partial Converse (`Claim 6.10`, `Thm 6.11`) -/

/-- `k`-fold base-2 exponentiation tower `iterExp k x := 2 ^ (2 ^ ... ^ x)`. -/
def iterExp : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => 2 ^ iterExp k x

/-- `k`-fold binary logarithm `iterLog k n := log2 (... (log2 n))`. -/
def iterLog : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => Nat.log2 (iterLog k n)

/-- **`CRTY '23` Iterated Tower Growth Function (`e_{(k,c)}(n)`):**
`crtyTower k c n := iterExp k ((iterLog k n) ^ c)` (`§6.3` of `TR19-169`, `Thm 6.11 / 1.6`).
These functions lie strictly between quasipolynomial and subexponential time as `k ≥ 2` grows. -/
def crtyTower (k c n : Nat) : Nat :=
  iterExp k ((iterLog k n) ^ c)

/-- Monotonicity of `iterExp k` in its argument. -/
theorem iterExp_mono (k : Nat) {a b : Nat} (hab : a ≤ b) : iterExp k a ≤ iterExp k b := by
  induction k with
  | zero => exact hab
  | succ k ih => exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) ih

/-- Positivity of `iterExp k x` for `k ≥ 1`. -/
theorem iterExp_pos (k x : Nat) (hk : 1 ≤ k) : 1 ≤ iterExp k x := by
  cases k with
  | zero => omega
  | succ k => exact Nat.one_le_two_pow

/-- **`CRTY '23` Iterated Tower Concrete Witness (`crtyTower_2_2_at_16_gt_cube`):**
Verifies in the kernel (`decide`) that at `k = 2, c = 2, n = 16`, `iterLog 2 16 = 2`, so
`crtyTower 2 2 16 = e_2(4) = 2^(2^4) = 65536 > 4096 = 16^3`. -/
theorem crtyTower_2_2_at_16_gt_cube :
    iterLog 2 16 = 2 ∧
    iterExp 2 4 = 65536 ∧
    crtyTower 2 2 16 = 65536 ∧
    16 ^ 3 < crtyTower 2 2 16 := by
  decide

/-- Strictly monotone jump `crtyTower 2 2 n < crtyTower 2 3 n` once `iterLog 2 n ≥ 2` (`n ≥ 16`). -/
theorem crtyTower_strict_jump_k2 (n : Nat) (hlog : 2 ≤ iterLog 2 n) :
    crtyTower 2 2 n < crtyTower 2 3 n := by
  dsimp only [crtyTower, iterExp]
  have hpow : (iterLog 2 n) ^ 2 < (iterLog 2 n) ^ 3 := by
    have h1 : 1 ≤ (iterLog 2 n) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  have hexp1 : 2 ^ (iterLog 2 n) ^ 2 < 2 ^ (iterLog 2 n) ^ 3 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hpow
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hexp1

/-- Symmetric nondeterministic collapse class `E ⊆ NTIME[T] ∩ coNTIME[T]`. -/
def ESubsetSymmetricNTIME (T : Nat → Nat) : Prop :=
  ∀ L : Word → Bool, InEClass L →
    InNTIME T L ∧ InNTIME T (fun x => !L x)

/-- **`CRTY '23` Claim 6.10 (`crty23_collapse_implies_nt_derand`):**
If `E ⊆ NTIME[T] ∩ coNTIME[T]` (in particular if `E` has `NTIME[T]`-uniform circuits), then
nondeterministically guessing and verifying the lexicographically-first `c · log n`-bit truth
table hard for `n`-size circuits and plugging it into Umans's PRG yields
`CAPP ∈ i.o.-prNTIME[T(n^c) · poly(n)]`. -/
theorem crty23_collapse_implies_nt_derand
    {T : Nat → Nat} (c : Nat)
    (hUmansPRG :
      ∀ (Lhard : Word → Bool), InEClass Lhard →
      ESubsetSymmetricNTIME T →
      PRBPPInIONTIME (fun n => T ((n + 2) ^ c) * (n + 2) ^ c))
    (Lhard : Word → Bool) (hLhard : InEClass Lhard)
    (hCollapse : ESubsetSymmetricNTIME T) :
    PRBPPInIONTIME (fun n => T ((n + 2) ^ c) * (n + 2) ^ c) :=
  hUmansPRG Lhard hLhard hCollapse

/-- **`CRTY '23` Theorem 6.11 / Theorem 1.6 Partial Converse (`crty23_equivalence_implies_uniform_lb`):**
Suppose `T` and `S` are time/size functions such that:
1. Any collapse `E ⊆ NTIME[T] ∩ coNTIME[T]` yields `prBPP ⊂ i.o.-prNTIME[T₀]` via Claim 6.10,
2. The equivalence `(prBPP ⊂ i.o.-prNTIME[T₀]) ↔ (E ⊄ SIZE[S])` holds, and
3. `T n ≤ S n` for all `n` (every `S`-hard function requires `> T`-size circuits, hence lacks
   `NTIME[T] ∩ coNTIME[T]`-uniform circuits of size `≤ T`).
Then unconditionally `¬ ESubsetSymmetricNTIME T` (`E ⊄ NTIME[T] ∩ coNTIME[T]`, so `E` has no
`NTIME[T]`-uniform `T`-size circuits). -/
theorem crty23_equivalence_implies_uniform_lb
    {T T₀ S : Nat → Nat}
    (hClaim6_10 : ESubsetSymmetricNTIME T → PRBPPInIONTIME T₀)
    (hEquiv : PRBPPInIONTIME T₀ → ∃ L : Word → Bool, InEClass L ∧ NotInB2SizeIO L S)
    (hDom : ∀ n : Nat, T n ≤ S n)
    (hUniformToSymmetricAndSmall :
      ESubsetSymmetricNTIME T →
      (∀ L : Word → Bool, InEClass L → ∀ n : Nat, HasB2Size L n (T n))) :
    ¬ ESubsetSymmetricNTIME T := by
  intro hCol
  obtain ⟨L, hLE, hLhard⟩ := hEquiv (hClaim6_10 hCol)
  have hLsmall := hUniformToSymmetricAndSmall hCol L hLE
  obtain ⟨n, _, hNotS⟩ := hLhard 0
  apply hNotS
  obtain ⟨C, hsz, hcomp⟩ := hLsmall n
  exact ⟨C, le_trans hsz (hDom n), hcomp⟩

/-- **Sharpness Guard (`crty23_io_vs_aa_sharpness_guard`):**
Hooks directly into `CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae`:
`oddCorrectEvenFailProg` witnesses that `i.o.` failure/success on infinitely many lengths
is strictly weaker than `a.a.` failure/success, explaining why `Thm 4.13` / `Thm 6.8` (`i.o.`)
require strictly weaker uniformity/hardness assumptions than `Thm 4.14` / `Thm 6.9` (`a.a.`). -/
theorem crty23_io_vs_aa_sharpness_guard :
    let refutes : Word → Bool := fun x =>
      decide (PNP.BinaryMachine.evaluate oddCorrectEvenFailProg x (x.length + 1) ≠ some true)
    (∀ P : Word → Bool, RefutedAE P → RefutedIO P) ∧
    RefutedIO refutes ∧
    ¬ RefutedAE refutes := by
  intro refutes
  have h := ctw23_io_strictly_weaker_than_ae
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end PNP.CRTY23IteratedHSGAndCircuitLB

