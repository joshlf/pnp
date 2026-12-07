/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGGO93TerseVsSuperterseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Terse, Superterse, and Verbose Sets (BGGO 1993) — Unified Atlas

This atlas unifies the bounded-query complexity formalization of Richard Beigel, William I.
Gasarch, John Gill, and James C. Owings Jr., *Terse, Superterse, and Verbose Sets* (*Information
and Computation* 103(1):68–85, 1993, doi:10.1006/inco.1993.1014), with five live public modules:

1. **`PNP.FiniteAutomata` (`bggo93_bridge_finiteAutomata_regular_not_terse`):**
   Every finite word-list language compiled by `PNP.FiniteAutomata.compile` is regular and lies in
   `InP` via an explicit oracle-free matcher `wordListMemProg`, hence is never `p`-terse or
   `p`-superterse.
2. **`PNP.ComputablePeanoProof` (`bggo93_bridge_peano_provability_census_verbose`):**
   Using the primitive-recursive Peano proof checker `checkProofPeanoNat`, Peano provability
   `peanoProvableWord` is recursively enumerable (`IsRE`) and therefore `2 ^ k - 1` census-verbose
   in `k` adaptive queries via `bggo93_re_census_verbose`, contrasting sharply with the
   unconditionally `p`-superterse language `superterseE ∈ InE`.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`bggo93_bridge_cks_aptime_pspace_and_sat_superterse`):**
   Connects `CNF_SAT` `p`-superterseness (`IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT`, and `↔ P ≠ NP`
   under `NP`-completeness) and `superterseE ∈ InE` with the alternating-time `Σ_k ⊆ APTIME ⊆
   PSPACE` path-replay evaluator `sigma_in_dspace`.
4. **`PNP.SelfReduciblePSPACE` (`bggo93_bridge_qbf_self_reducible_vs_sat_or_pruning`):**
   Contrasts polynomial-time `CNF-SAT` bit-indexed OR-compression self-reduction pruning
   (`bggo93_frontier_erase_sat_iff`, `bggo93_sat_enum_implies_inP`) with the `QBF`-collapsing
   oracle non-uniformity barrier (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`).
5. **`PNP.GrandBarrierSynthesis` (`bggo93_bridge_grand_barrier_synthesis`):**
   Pairs `CNF_SAT` `p`-superterseness with the seven-way equivalence for
   `¬ SATCertificate.InP SATCertificate.satWord` (`seven_way_not_inP_satWord_equivalence`).

Finally, `bggo93_terse_superterse_grand_atlas` bundles all BGGO 1993 flagships, sharpness bounds,
executable `decide` witnesses, and cross-module bridges into a single entry point.
-/

namespace PNP.TerseSuperterseBGGO93Atlas

open PNP.BGGO93TerseSuperterseEnumCore
open PNP.BGGO93ExpDiagAndCnfCore
open PNP.BGGO93SatSuperterseAndExpDiagCore
open PNP.BGGO93TerseVsSuperterseAndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` (Finite Regular Languages Lie in `InP` & Are Non-Terse) -/

/-- Oracle-free `OracleProg` deciding membership of `var 0` in a fixed finite list of binary
words `words : List Word`. -/
def wordListMemProg : List Word → OracleProg
  | [] => .bit false
  | w :: ws => .cond (.eqVal (.var 0) (OracleProg.constVal (wordToVal w))) (.bit true)
      (wordListMemProg ws)

/-- `wordListMemProg words` is syntactically oracle-free. -/
theorem wordListMemProg_oracleFree (words : List Word) :
    (wordListMemProg words).OracleFree := by
  induction words with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨⟨trivial, OracleProg.constVal_oracleFree (wordToVal w)⟩, trivial, ih⟩

/-- Static step-overhead constant for `wordListMemProg words`. -/
def wordListMemConst : List Word → Nat
  | [] => 1
  | w :: ws => 6 + constValSteps (wordToVal w) + wordListMemConst ws

private theorem evalTo_wordListMemProg (words : List Word) (x : Word) :
    ∃ s, s ≤ words.length * (2 * x.length + 1) + wordListMemConst words ∧
      EvalTo none [] [wordToVal x] (wordListMemProg words) (.bit (decide (x ∈ words))) s 0 [] := by
  induction words with
  | nil =>
    exact ⟨1, by simp [wordListMemConst], EvalTo.bit⟩
  | cons w ws ih =>
    have hv0 : EvalTo none [] [wordToVal x] (.var 0) (wordToVal x) (1 + (wordToVal x).size) 0 [] :=
      EvalTo.var (idx := 0) (env := [wordToVal x])
    have hcw : EvalTo none [] [wordToVal x] (OracleProg.constVal (wordToVal w))
        (wordToVal w) (constValSteps (wordToVal w)) 0 [] :=
      EvalTo.constVal (wordToVal w)
    have heq := EvalTo.binOp (op := .eqVal) hv0 hcw
    simp only [BinOp.apply, Nat.add_zero] at heq
    have hEqIff : (wordToVal x == wordToVal w) = (x == w) := by
      by_cases hxw : x = w
      · subst hxw; simp
      · have hne : wordToVal x ≠ wordToVal w := fun h => hxw (by
          have := congrArg valToWord h; simpa using this)
        simp [hxw, hne]
    by_cases hxw : x = w
    · subst hxw
      have hcond := EvalTo.cond (fBr := wordListMemProg ws) heq
        (by simpa [Val.isTrue] using (EvalTo.bit (X := none) (ans := []) (env := [wordToVal x]) (b := true)))
      refine ⟨_, ?_, by simpa [wordListMemProg] using hcond⟩
      simp only [List.length_cons, wordListMemConst, Val.size]
      have hd : (ws.length + 1) * (2 * x.length + 1) =
          ws.length * (2 * x.length + 1) + (2 * x.length + 1) := by ring
      omega
    · obtain ⟨sRest, hsRest, hRest⟩ := ih
      have hne : wordToVal x ≠ wordToVal w := fun h => hxw (by
        have := congrArg valToWord h; simpa using this)
      have hcond := EvalTo.cond (t := .bit true) heq
        (by simpa [hne, Val.isTrue] using hRest)
      have hmem : decide (x ∈ w :: ws) = decide (x ∈ ws) := by simp [hxw]
      refine ⟨_, ?_, by simpa only [wordListMemProg, hmem, Nat.add_zero] using hcond⟩
      simp only [List.length_cons, wordListMemConst, size_wordToVal, Val.size]
      have hd : (ws.length + 1) * (2 * x.length + 1) =
          ws.length * (2 * x.length + 1) + (2 * x.length + 1) := by ring
      omega

/-- Every finite word-list DFA language `fun x => PNP.FiniteAutomata.decideWord words x` lies in
`InP` in the clocked `OracleProg` model. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (fun x => PNP.FiniteAutomata.decideWord words x) := by
  let B : PolyBound := PolyBound.linear (2 * words.length + wordListMemConst words + 10)
  refine ⟨wordListMemProg words, B, wordListMemProg_oracleFree words, fun x => ?_⟩
  obtain ⟨s, hs, hev⟩ := evalTo_wordListMemProg words x
  have hle : s ≤ B.eval x.length := by
    dsimp only [B, PolyBound.linear, PolyBound.eval]; simp only [Nat.pow_one]
    have h1 : (2 * words.length + wordListMemConst words + 10) * (x.length + 1) =
        2 * words.length * x.length + 2 * words.length +
          wordListMemConst words * x.length + wordListMemConst words + 10 * x.length + 10 := by ring
    have h2 : words.length * (2 * x.length + 1) =
        2 * words.length * x.length + words.length := by ring
    omega
  refine ⟨_, hev (B.eval x.length) hle, ?_⟩
  have hbit : (Val.bit (decide (x ∈ words))).isTrue = decide (x ∈ words) := by
    cases decide (x ∈ words) <;> rfl
  rw [hbit]
  dsimp only
  cases hd : PNP.FiniteAutomata.decideWord words x with
  | true => exact decide_eq_true ((PNP.FiniteAutomata.decideWord_iff words x).mp hd)
  | false =>
    have hnot : x ∉ words := fun hmem => by
      have := (PNP.FiniteAutomata.decideWord_iff words x).mpr hmem
      rw [this] at hd; cases hd
    exact decide_eq_false hnot

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Every finite word-list language `words : List Word` is simultaneously regular via
`PNP.FiniteAutomata.list_language_regular`, belongs to `InP` via `wordListMemProg`, and is
neither `p`-terse nor `p`-superterse (requiring `0` queries for arbitrary `n`-tuples). -/
theorem bggo93_bridge_finiteAutomata_regular_not_terse (words : List Word) :
    _root_.Language.IsRegular ({input | input ∈ words} : _root_.Language Bool) ∧
    (∀ input : Word,
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    InP (fun x => PNP.FiniteAutomata.decideWord words x) ∧
    ¬ IsPTerse (fun x => PNP.FiniteAutomata.decideWord words x) ∧
    ¬ IsPSuperterse (fun x => PNP.FiniteAutomata.decideWord words x) := by
  have hP := finiteAutomata_decideWord_inP words
  have hNotT := bggo93_inP_implies_not_pTerse hP
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.compile_accepts words,
    hP, hNotT, fun hSup => hNotT hSup.isPTerse⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Peano Provability Is `2 ^ k - 1` Census-Verbose) -/

/-- Binary-word encoding of Peano arithmetic provability: `w` represents a sentence code
`natOfBits w` admitting a formal `Peano` derivation `d`. -/
def peanoProvableWord (w : Word) : Prop :=
  ∃ d : Nat, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
    FFL.FirstOrder.Arithmetic.Peano d (natOfBits w)

/-- Peano provability `peanoProvableWord` is recursively enumerable (`IsRE`) via the
primitive-recursive proof verifier `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
theorem peanoProvableWord_isRE : IsRE peanoProvableWord := by
  refine isRE_of_enum (fun d w => PNP.ComputablePeanoProof.checkProofPeanoNat d (natOfBits w)) ?_
  intro w
  unfold peanoProvableWord
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d (natOfBits w)).mpr hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d (natOfBits w)).mp hd⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
Peano proof verification is primitive recursive (`primrecPred_proof_peano`, `primrecPred_badCode`),
so Peano provability `peanoProvableWord` is `IsRE` and solves `2 ^ k - 1` sentences in `k` adaptive
r.e. census queries (`bggo93_re_census_verbose`) — contrasting sharply with the unconditionally
`p`-superterse language `superterseE ∈ InE`. -/
theorem bggo93_bridge_peano_provability_census_verbose :
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    IsRE peanoProvableWord ∧
    (∀ (k : Nat), 1 ≤ k → ∀ xs : Fin (2 ^ k - 1) → Word,
      ∃ enum : Nat → Word → Bool,
        (∀ t x, enum t x = true → enum (t + 1) x = true) ∧
        (∀ x, peanoProvableWord x ↔ ∃ t, enum t x = true) ∧
        letI := Classical.propDecidable
        let q : Nat → Bool := fun m => decide (censusPred peanoProvableWord xs m)
        (censusSearchTrace q k).1.length = k ∧
        censusBinSearch q k = censusCount peanoProvableWord xs ∧
        ∃ T : Nat,
          (List.finRange (2 ^ k - 1)).countP (fun i => enum T (xs i)) = censusBinSearch q k ∧
          ∀ i : Fin (2 ^ k - 1), enum T (xs i) = true ↔ peanoProvableWord (xs i)) ∧
    (InE superterseE ∧ IsPSuperterse superterseE) := by
  refine ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode,
    peanoProvableWord_isRE,
    fun k hk xs => ?_,
    superterseE_inE, superterseE_properties.2.1⟩
  classical
  obtain ⟨enum, hmono, hspec, _, hlen, hbin, ⟨T, hTcnt⟩, hTdec⟩ :=
    bggo93_re_census_verbose peanoProvableWord_isRE hk xs
  exact ⟨enum, hmono, hspec, hlen, hbin, T, hTcnt, hTdec T hTcnt⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` (`SAT` Superterseness vs `Σ_k ⊆ APTIME ⊆ PSPACE`) -/

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects `CNF_SAT` `p`-superterseness (`IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT`, and `↔ P ≠ NP`
under `NP`-completeness) and `superterseE ∈ InE` with the alternating-time `Σ_k ⊆ APTIME ⊆
PSPACE` bounded-stack path-replay theorem `PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace`. -/
theorem bggo93_bridge_cks_aptime_pspace_and_sat_superterse :
    (IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT) ∧
    ((∀ L : Language, InNP L → PolyManyOneReduces L CNF_SAT) →
      (IsPSuperterse CNF_SAT ↔ ¬ ∀ L : Language, InNP L → InP L)) ∧
    (∃ A : Language, InE A ∧ IsPSuperterse A) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
        (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨bggo93_sat_superterse_iff_not_inP,
   bggo93_sat_superterse_iff_P_ne_NP,
   bggo93_exists_pSuperterse_in_E,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (`CNF-SAT` OR-Pruning vs `QBF` Oracle Non-Uniformity) -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Contrasts the polynomial-time `CNF-SAT` bit-indexed OR-compression pruning collapse
(`bggo93_frontier_erase_sat_iff`, `bggo93_sat_enum_implies_inP`,
`bggo93_sat_not_superterse_implies_sat_inP`) against the `QBF`-collapsing oracle non-uniformity
barrier (`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`) in `PNP.SelfReduciblePSPACE`. -/
theorem bggo93_bridge_qbf_self_reducible_vs_sat_or_pruning :
    (∀ {n : Nat} {F : List CNF}, F.length = 2 ^ n →
      ∀ {uStar : Nat}, uStar < 2 ^ n →
      natToVec n uStar ≠ (fun b : Fin n => decide (CNF.orDisjBit b.val F).sat) →
      ((∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F.eraseIdx uStar, φ.sat))) ∧
    (∀ {n : Nat}, 1 ≤ n → IsPBoundedEnum n (2 ^ n - 1) CNF_SAT → InP CNF_SAT) ∧
    (¬ IsPSuperterse CNF_SAT → InP CNF_SAT) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun hlen _ huLt hne => bggo93_frontier_erase_sat_iff hlen huLt hne,
   fun hn henum => bggo93_sat_enum_implies_inP hn henum,
   bggo93_sat_not_superterse_implies_sat_inP,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (`SAT` Superterseness & Seven-Way `¬ InP satWord`) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Aligns BGGO 1993 `CNF_SAT` `p`-superterseness (`IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT`, plus
`bggo93_sat_inNP`) alongside the seven-way equivalence for
`¬ SATCertificate.InP SATCertificate.satWord` in `PNP.GrandBarrierSynthesis`. -/
theorem bggo93_bridge_grand_barrier_synthesis :
    InNP CNF_SAT ∧
    (IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT) ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck) ∧
      (PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck ↔
        ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck)) ∧
      (ComputablePred (PNP.CounterexampleSearch.Correct PNP.SATPerturbation.satCheck) ↔
        ∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ∧
      ((∀ w : Nat, ∃ m : Nat, ∃ y ∈ PNP.UniformSATRefuter.gstRefuterCandidates w m,
          PNP.CodedClockedFamily.run w y ≠ some (PNP.SATCertificate.satWord y)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs))) ∧
      ((∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (PNP.SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : List Bool, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) :=
  ⟨bggo93_sat_inNP,
   bggo93_sat_superterse_iff_not_inP,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence⟩

/-! ## Unified Grand Atlas Theorem -/

/-- **BGGO 1993 Grand Atlas (`bggo93_terse_superterse_grand_atlas`):**
Master entry point bundling all flagship results of Beigel–Gasarch–Gill–Owings (1993,
doi:10.1006/inco.1993.1014):
1. `CNF_SAT` `NP`-membership & `p`-superterseness characterization (`↔ ¬ InP CNF_SAT`, and
   `↔ P ≠ NP` under `NP`-completeness);
2. Five-pillar verbose / terse / superterse taxonomy (including `p`-selective `⇒ p`-verbose,
   unconditional `superterseE ∈ InE`, and `haltSet` `k`-query census verbosity);
3. Exact sharpness bounds (`2 ^ n - 1` vs `2 ^ n` via `bggo93_trivial_two_pow_enum`, and `n = 1`
   via `bggo93_one_enum_iff_inP`);
4. Four kernel-checked `decide` witnesses (`n = 2` and `n = 3` OR-compression pruning, `selSort`
   `p`-verbosity, and `k = 3` census binary search);
5. All five live public `PNP` bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis`). -/
theorem bggo93_terse_superterse_grand_atlas :
    -- (1) `CNF_SAT` `NP`-membership and `p`-superterseness characterization:
    (InNP CNF_SAT ∧
      (IsPSuperterse CNF_SAT ↔ ¬ InP CNF_SAT) ∧
      ((∀ L : Language, InNP L → PolyManyOneReduces L CNF_SAT) →
        (IsPSuperterse CNF_SAT ↔ ¬ ∀ L : Language, InNP L → InP L))) ∧
    -- (2) Five-pillar verbose / terse / superterse taxonomy:
    ((∀ A : Language, IsPSuperterse A → IsPTerse A) ∧
      (∀ A : Language, InP A → ¬ IsPTerse A) ∧
      (∀ A : Language, InPSelective A → IsPVerbose A ∧ ¬ IsPTerse A) ∧
      (∃ A : Language, InE A ∧ IsPSuperterse A) ∧
      (∀ (k : Nat), 1 ≤ k → ∀ xs : Fin (2 ^ k - 1) → Word,
        letI := Classical.propDecidable
        let q : Nat → Bool := fun m => decide (censusPred haltSet xs m)
        (censusSearchTrace q k).1.length = k ∧
        censusBinSearch q k = censusCount haltSet xs ∧
        ∃ T : Nat,
          (List.finRange (2 ^ k - 1)).countP (fun i => haltStep T (xs i)) = censusBinSearch q k ∧
          ∀ i : Fin (2 ^ k - 1), haltStep T (xs i) = true ↔ haltSet (xs i))) ∧
    -- (3) Exact sharpness bounds (`2 ^ n` trivial enumeration and `(1, 1)`-enumeration `↔ InP`):
    ((∀ n A, IsPBoundedEnum n (2 ^ n) A) ∧
      (∀ A, IsPBoundedEnum 1 1 A ↔ InP A)) ∧
    -- (4) Concrete kernel-checked `decide` witnesses:
    (witnessFrontierN2.length = 4 ∧ witnessFrontierN3.length = 8 ∧
      Nat.clog 2 (5 + 1) = 3 ∧
      (List.range 8).all (fun c =>
        let q : Nat → Bool := fun m => decide (m ≤ c)
        decide ((censusSearchTrace q 3).1.length = 3) &&
        decide (censusBinSearch q 3 = c)) = true) ∧
    -- (5) Five live public `PNP` cross-module bridges:
    ((∀ words : List Word,
        InP (fun x => PNP.FiniteAutomata.decideWord words x) ∧
        ¬ IsPTerse (fun x => PNP.FiniteAutomata.decideWord words x)) ∧
      IsRE peanoProvableWord ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨bggo93_sat_inNP, bggo93_sat_superterse_iff_not_inP, bggo93_sat_superterse_iff_P_ne_NP⟩,
   bggo93_verbose_terse_superterse_taxonomy,
   ⟨bggo93_trivial_two_pow_enum, bggo93_one_enum_iff_inP⟩,
   ⟨bggo93_witness_n2_or_compression.1, bggo93_witness_n3_or_compression.1,
    bggo93_witness_selSort_verbose.1, bggo93_witness_census_k3⟩,
   ⟨fun words => ⟨(bggo93_bridge_finiteAutomata_regular_not_terse words).2.2.1,
      (bggo93_bridge_finiteAutomata_regular_not_terse words).2.2.2.1⟩,
    peanoProvableWord_isRE,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

end PNP.TerseSuperterseBGGO93Atlas
