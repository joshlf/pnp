/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MP91NoNPHardInTFNPAndTotalProblemsCore

/-!
# Megiddo–Papadimitriou (1991) Sharpness, Witness-Independence & Executable Witnesses

This module proves that both hypotheses of Megiddo and Papadimitriou's foundational theorem
(`mp91_tfnp_np_hard_implies_np_eq_conp`, *Theoretical Computer Science* **81**(2):317–324, 1991,
`doi:10.1016/0304-3975(91)90200-l`) are strictly load-bearing, and supplies kernel-checked
executable `decide` witnesses for every concrete total search problem and verifier formalized
in `PNP.MP91TFNPModelAndReductionCore` and `PNP.MP91NoNPHardInTFNPAndTotalProblemsCore`.

## Main Results

1. **Sharpness 1 — Why Totality (`IsTotal`) Is Essential (Section 1):**
   - Concrete Boolean circuit satisfiability search (`circuitSatSearchRel`) lies in `InFNP`
     (`circuitSatSearchRel_inFNP`), fails totality (`circuitSatSearchRel_not_total`), and admits
     a `1`-query deterministic polynomial-time reduction from `circuitSatLang` under a partial
     search oracle (`circuitSat_partialTuringRed_to_circuitSatSearch`).
   - More generally, EVERY language `L ∈ InNP` reduces in `1` query to a partial `FNP` search
     relation (`every_inNP_partialTuringRed_to_fnp`), proving that dropping `IsTotal` completely
     removes the `InCoNP` collapse of `mp91_turing_red_to_tfnp_implies_inCoNP`.

2. **Sharpness 2 — Why Witness-Independence (`∀ O, Realizes O R`) Is Essential (Section 2):**
   - Formalizes unique-witness total search (`InUTFNP`), proves `InP L → InUTFNP (decRel L)`,
     and shows that every `UTFNP` relation has a unique realization (`utfnp_realization_unique`).
   - Proves that all three canonical syntactic `TFNP` problems (`pigeonRel`, `localOptRel`,
     `oddDegreeOtherEndRel`) are genuinely multi-witness (`¬ IsUniqueWitness`).
   - Proves `mp91_witness_independence_is_essential`: for an explicit `2`-witness `TFNP` relation
     `twoBitChoiceRel` and ANY language `L : Lang` (even non-`co-NP` or undecidable), there is a
     `1`-query `OracleWordProg` `M` and a single valid realization `O_L` of `twoBitChoiceRel`
     such that `M` decides `L` under `O_L`, whereas witness-independent `TuringSearchRed` to
     `twoBitChoiceRel` implies `InP L` (and hence fails for every `L ∉ InP`).

3. **Executable `decide`-Checked Finite Witnesses (Section 3):**
   - Direct finite-domain `decide` witnesses for `PIGEON` (`Fin 4 → Fin 4`), `PPA` (`Fin 8`
     4-vertex path `0 — 1 — 3 — 2`, handshaking degree sum `12`), `LOCAL_OPT` (`Fin 8`),
     `NP ∩ co-NP → TFNP` (`npInterCoNPWitnessRel`), plus encoded `Word`-level witnesses for
     `pigeonRel`, `oddDegreeOtherEndRel`, `localOptRel`, `rejectTranscriptVerifier`, and
     `factoringSearchRel` (`N = 15` composite factor `3` and `N = 7` Pratt table `[2, 3, 7]`).
-/

namespace PNP.MP91

private theorem eval_andB (p q : WordProg) (w : Word) :
    (p.andB q).eval w = [p.accepts w && q.accepts w] := by
  unfold WordProg.andB WordProg.accepts
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-! ## Section 1: Sharpness 1 — Why Totality Is Essential -/

/-- **Concrete Circuit Satisfiability Search Relation (`circuitSatSearchRel`):**
On instance `x = pairWord nW cW` (dimension `n = nW.length`, Boolean circuit `cW`), witness `y`
is a satisfying assignment iff `y.length = n` and `evalCircuitBits cW y 1 = [true]`. -/
def circuitSatSearchRel : SearchRel :=
  fun x y =>
    let n := (fstWord x).length
    let cW := sndWord x
    decide (y.length = n) && decide (evalCircuitBits cW y 1 = [true])

/-- Concrete `WordProg` verifier for `circuitSatSearchRel`. -/
def circuitSatVerifierProg : WordProg :=
  let nP : WordProg := .comp .fst .fst
  let cP : WordProg := .comp .snd .fst
  let yP : WordProg := .snd
  let evalOut : WordProg :=
    .comp evalCircuitBitsProg (.pair cP (.pair yP (.const [true])))
  (yP.unaryLen.eqW nP.unaryLen).andB (evalOut.eqW (.const [true]))

/-- Exact evaluation of `circuitSatVerifierProg`. -/
theorem circuitSatVerifierProg_accepts (x y : Word) :
    circuitSatVerifierProg.accepts (pairWord x y) = circuitSatSearchRel x y := by
  unfold circuitSatVerifierProg circuitSatSearchRel
  rw [WordProg.accepts_andB]
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    wordToBool_singleton]
  have hun : ∀ a b : Nat, decide (unary a = unary b) = decide (a = b) := fun a b => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by have := congrArg List.length h; simpa using this, fun h => by rw [h]⟩
  have h1 : ([true] : Word) = unary 1 := rfl
  rw [hun, h1, evalCircuitBitsProg_eval]

/-- `circuitSatSearchRel` lies in `InFNP`. -/
theorem circuitSatSearchRel_inFNP : InFNP circuitSatSearchRel := by
  refine ⟨PolyBound.lin, circuitSatVerifierProg, ?_, circuitSatVerifierProg_accepts⟩
  intro x y hy
  simp only [circuitSatSearchRel, Bool.and_eq_true, decide_eq_true_eq] at hy
  have hfst := fstWord_length_le x
  have hlin : x.length ≤ PolyBound.lin.eval x.length := by
    simp [PolyBound.eval, PolyBound.lin]
  omega

/-- Executable decision language `circuitSatLang` associated with `circuitSatSearchRel`:
checks whether some `n`-bit input `u : Fin (2 ^ n)` makes `evalCircuitBits cW (finToWord n u) 1`
output `[true]`. -/
def circuitSatLang : Lang :=
  fun x =>
    let n := (fstWord x).length
    let cW := sndWord x
    (List.finRange (2 ^ n)).any fun u =>
      decide (evalCircuitBits cW (finToWord n u) 1 = [true])

/-- `circuitSatLang x = true` iff `x` has a satisfying assignment for `circuitSatSearchRel`. -/
theorem circuitSatLang_eq_true_iff (x : Word) :
    circuitSatLang x = true ↔ ∃ y : Word, circuitSatSearchRel x y = true := by
  set n := (fstWord x).length
  set cW := sndWord x
  unfold circuitSatLang circuitSatSearchRel
  simp only [List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨finToWord n u, finToWord_length n u, hu⟩
  · rintro ⟨y, hylen, hyeval⟩
    have hlt : natOfBits y < 2 ^ n := by
      have h := natOfBits_lt_two_pow y
      rwa [hylen] at h
    let u : Fin (2 ^ n) := ⟨natOfBits y, hlt⟩
    refine ⟨u, ?_⟩
    have hfw : finToWord n u = y := by
      apply word_eq_of_natOfBits_eq (by rw [finToWord_length, hylen])
      rw [natOfBits_finToWord]
    rwa [hfw]

/-- Constant-`false` 1-gate circuit word (`tag = []`). -/
def unsatCircuitW : Word :=
  encodeWordList [pairWord [] []]

/-- Concrete unsatisfiable `circuitSatSearchRel` instance on `n = 1` variable. -/
def unsatCircuitInst : Word :=
  pairWord (unary 1) unsatCircuitW

/-- Evaluating `unsatCircuitW` on any 1-bit input yields `[false]`. -/
theorem evalCircuitBits_unsatCircuitW (y : Word) (hy : y.length = 1) :
    evalCircuitBits unsatCircuitW y 1 = [false] := by
  match y, hy with
  | [false], _ =>
    simp only [evalCircuitBits, unsatCircuitW, decodeWordList_encodeWordList]
    decide
  | [true], _ =>
    simp only [evalCircuitBits, unsatCircuitW, decodeWordList_encodeWordList]
    decide

/-- **`circuitSatSearchRel` Is Not Total (`circuitSatSearchRel_not_total`):**
The concrete constant-`false` circuit `unsatCircuitInst` has no valid witness. -/
theorem circuitSatSearchRel_not_total : ¬ IsTotal circuitSatSearchRel := by
  intro hTot
  obtain ⟨y, hy⟩ := hTot unsatCircuitInst
  simp only [circuitSatSearchRel, unsatCircuitInst, fstWord_pairWord, sndWord_pairWord,
    unary_length, Bool.and_eq_true, decide_eq_true_eq] at hy
  have hev := evalCircuitBits_unsatCircuitW y hy.1
  rw [hev] at hy
  exact Bool.false_ne_true (List.cons.inj hy.2).1

/-- A **partial search oracle realization** `RealizesPartial O R` returns a valid witness `O x`
whenever `∃ y, R x y = true`, and is unconstrained on unsatisfiable queries (where every returned
word fails `R x`). -/
def RealizesPartial (O : Word → Word) (R : SearchRel) : Prop :=
  ∀ x : Word, (∃ y : Word, R x y = true) → R x (O x) = true

/-- **Polynomial-Time Turing Reduction to a Partial `FNP` Search Oracle (`PartialTuringSearchRed`):**
`L` reduces to `R` under partial realizations if there is a deterministic polynomial-time oracle
machine `M` deciding `L` correctly under EVERY `O` satisfying `RealizesPartial O R`. -/
def PartialTuringSearchRed (L : Lang) (R : SearchRel) : Prop :=
  ∃ M : OracleWordProg, ∀ O : Word → Word, RealizesPartial O R →
    ∀ x : Word, M.eval O x = [L x]

/-- **Every `NP` Language Reduces in `1` Query to a Partial `FNP` Search Oracle
(`every_inNP_partialTuringRed_to_fnp`):**
Given any `L ∈ InNP`, its underlying bounded witness relation `R` lies in `InFNP` and `L` reduces
to `R` in `1` adaptive query under `PartialTuringSearchRed`. Hence dropping `IsTotal` completely
removes the `InCoNP` collapse of `mp91_turing_red_to_tfnp_implies_inCoNP`! -/
theorem every_inNP_partialTuringRed_to_fnp {L : Lang} (hL : InNP L) :
    ∃ R : SearchRel, InFNP R ∧ PartialTuringSearchRed L R := by
  obtain ⟨pb, V, hV⟩ := hL
  let R : SearchRel := fun x y => decide (y.length ≤ pb.eval x.length) && V.accepts (pairWord x y)
  let VR : WordProg := (WordProg.snd.lenLe (.comp (polyUnaryProg pb) .fst)).andB V
  have hVR : ∀ x y : Word, VR.accepts (pairWord x y) = R x y := by
    intro x y
    dsimp only [VR, R]
    rw [WordProg.accepts_andB, WordProg.accepts_lenLe]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      polyUnaryProg_eval, unary_length]
  have hFNP : InFNP R := by
    refine ⟨pb, VR, ?_, hVR⟩
    intro x y hy
    simp only [R, Bool.and_eq_true, decide_eq_true_eq] at hy
    exact hy.1
  let M : OracleWordProg :=
    { initProg := .const []
      roundsProg := .const [true]
      stateClamp := .const [true]
      isHaltProg := .const [false]
      queryProg := .fst
      transProg := .comp VR (.pair .fst (.comp .snd .snd))
      outProg := .snd }
  refine ⟨R, hFNP, M, fun O hO x => ?_⟩
  have hevalV : VR.eval (pairWord x (O x)) = [R x (O x)] := by
    dsimp only [VR]
    rw [eval_andB, ← WordProg.accepts_andB]
    exact congrArg (fun b => [b]) (hVR x (O x))
  have hstep : M.runState O x 1 = [R x (O x)] := by
    simp only [OracleWordProg.runState, M, WordProg.accepts, WordProg.eval,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
      hevalV]
    rfl
  have hev : M.eval O x = [R x (O x)] := by
    unfold OracleWordProg.eval
    have hr1 : (M.roundsProg.eval x).length = 1 := rfl
    rw [hr1, hstep]
    simp [M, WordProg.eval]
  rw [hev]
  congr 1
  cases hLx : L x with
  | true =>
    obtain ⟨w, hwlen, hvw⟩ := (hV x).mp hLx
    exact hO x ⟨w, by simp [R, hwlen, hvw]⟩
  | false =>
    cases hrx : R x (O x) with
    | false => rfl
    | true =>
      simp only [R, Bool.and_eq_true, decide_eq_true_eq] at hrx
      have htrue : L x = true := (hV x).mpr ⟨O x, hrx.1, hrx.2⟩
      rw [hLx] at htrue
      exact absurd htrue Bool.false_ne_true

/-- **Concrete `circuitSatLang` 1-Query Partial Reduction (`circuitSat_partialTuringRed_to_circuitSatSearch`):**
`circuitSatLang` reduces in `1` query to the non-total `FNP` search relation `circuitSatSearchRel`. -/
theorem circuitSat_partialTuringRed_to_circuitSatSearch :
    PartialTuringSearchRed circuitSatLang circuitSatSearchRel := by
  let M : OracleWordProg :=
    { initProg := .const []
      roundsProg := .const [true]
      stateClamp := .const [true]
      isHaltProg := .const [false]
      queryProg := .fst
      transProg := .comp circuitSatVerifierProg (.pair .fst (.comp .snd .snd))
      outProg := .snd }
  refine ⟨M, fun O hO x => ?_⟩
  have hevalV : circuitSatVerifierProg.eval (pairWord x (O x)) = [circuitSatSearchRel x (O x)] := by
    unfold circuitSatVerifierProg
    rw [eval_andB, ← WordProg.accepts_andB]
    exact congrArg (fun b => [b]) (circuitSatVerifierProg_accepts x (O x))
  have hst : M.runState O x 1 = [circuitSatSearchRel x (O x)] := by
    simp only [OracleWordProg.runState, M, WordProg.accepts, WordProg.eval,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
      hevalV]
    rfl
  have hev : M.eval O x = [circuitSatSearchRel x (O x)] := by
    unfold OracleWordProg.eval
    have hr1 : (M.roundsProg.eval x).length = 1 := rfl
    rw [hr1, hst]
    simp [M, WordProg.eval]
  rw [hev]
  congr 1
  cases hLx : circuitSatLang x with
  | true =>
    obtain ⟨y, hy⟩ := (circuitSatLang_eq_true_iff x).mp hLx
    exact hO x ⟨y, hy⟩
  | false =>
    cases hrx : circuitSatSearchRel x (O x) with
    | false => rfl
    | true =>
      have htrue : circuitSatLang x = true := (circuitSatLang_eq_true_iff x).mpr ⟨O x, hrx⟩
      rw [hLx] at htrue
      exact absurd htrue Bool.false_ne_true

/-! ## Section 2: Sharpness 2 — Why Witness-Independence Is Essential (`UTFNP` vs Multi-Witness `TFNP`) -/

/-- A search relation `R` has the **unique-witness property** if every instance admits at most one
valid witness. -/
def IsUniqueWitness (R : SearchRel) : Prop :=
  ∀ x y₁ y₂ : Word, R x y₁ = true → R x y₂ = true → y₁ = y₂

/-- **`UTFNP` (Unique-Witness Total Functional `NP`):**
Total `FNP` search relations with a unique valid witness on every instance. -/
def InUTFNP (R : SearchRel) : Prop :=
  InTFNP R ∧ IsUniqueWitness R

/-- Every polynomial-time decision relation `decRel L` (`L ∈ P`) lies in `InUTFNP`. -/
theorem decRel_inUTFNP_of_inP {L : Lang} (hL : InP L) : InUTFNP (decRel L) := by
  refine ⟨(decRel_of_inP hL).2.1, ?_⟩
  intro x y₁ y₂ h₁ h₂
  simp only [decRel, decide_eq_true_eq] at h₁ h₂
  rw [h₁, h₂]

/-- Every `InUTFNP` relation admits a unique valid realization `O`: any two realizations `O₁, O₂`
coincide pointwise, so witness-independence is vacuous inside `UTFNP`. -/
theorem utfnp_realization_unique {R : SearchRel} (hU : InUTFNP R)
    {O₁ O₂ : Word → Word} (h₁ : Realizes O₁ R) (h₂ : Realizes O₂ R) :
    O₁ = O₂ := by
  funext x
  exact hU.2 x (O₁ x) (O₂ x) (h₁ x) (h₂ x)

/-- Trivial 2-witness `TFNP` search relation `twoBitChoiceRel`: on every input `x`, both `[false]`
and `[true]` are valid witnesses. -/
def twoBitChoiceRel : SearchRel :=
  fun _ y => decide (y = [false] ∨ y = [true])

/-- Concrete `WordProg` verifier for `twoBitChoiceRel`. -/
def twoBitChoiceVerifierProg : WordProg :=
  (WordProg.snd.eqW (.const [false])).orB (WordProg.snd.eqW (.const [true]))

/-- Exact evaluation of `twoBitChoiceVerifierProg`. -/
theorem twoBitChoiceVerifierProg_accepts (x y : Word) :
    twoBitChoiceVerifierProg.accepts (pairWord x y) = twoBitChoiceRel x y := by
  unfold twoBitChoiceVerifierProg twoBitChoiceRel
  rw [WordProg.accepts_orB]
  simp only [WordProg.accepts, WordProg.eval, sndWord_pairWord, wordToBool_singleton]
  by_cases h1 : y = [false] <;> by_cases h2 : y = [true] <;> simp [h1, h2]

/-- `twoBitChoiceRel` lies in `InTFNP`, is trivially solvable in `FP`, and is NOT unique-witness. -/
theorem twoBitChoiceRel_inTFNP_and_multiWitness :
    InTFNP twoBitChoiceRel ∧ SolvableInFP twoBitChoiceRel ∧ ¬ IsUniqueWitness twoBitChoiceRel := by
  refine ⟨⟨⟨PolyBound.const 1, twoBitChoiceVerifierProg, ?_, twoBitChoiceVerifierProg_accepts⟩,
      fun _ => ⟨[false], by simp [twoBitChoiceRel]⟩⟩,
    ⟨.const [false], fun _ => by simp [twoBitChoiceRel, WordProg.eval]⟩,
    fun hU => ?_⟩
  · intro x y hy
    simp only [twoBitChoiceRel, decide_eq_true_eq] at hy
    simp only [PolyBound.eval_const]
    rcases hy with rfl | rfl <;> simp
  · have heq := hU [] [false] [true] (by decide) (by decide)
    exact Bool.false_ne_true (List.cons.inj heq).1

/-- A 1-query `OracleWordProg` that simply forwards the oracle's answer on `x` (clamped to 1 bit). -/
def echoOracleProg : OracleWordProg where
  initProg := .const []
  roundsProg := .const [true]
  stateClamp := .const [true]
  isHaltProg := .const [false]
  queryProg := .fst
  transProg := .comp .snd .snd
  outProg := .snd

/-- **Sharpness 2 (`mp91_witness_independence_is_essential`):**
Witness-independence (`∀ O, Realizes O R`) in `TuringSearchRed` is strictly load-bearing:
1. For EVERY language `L : Lang` (even non-`co-NP` or uncomputable!), there exists a single valid
   realization `O_L` of the trivial `2`-witness `TFNP` relation `twoBitChoiceRel` under which
   `echoOracleProg` decides `L` in `1` query (`∀ x, echoOracleProg.eval O_L x = [L x]`).
2. Yet under witness-independent `TuringSearchRed (decRel L) twoBitChoiceRel`, `L` MUST lie in
   `InP` (because `twoBitChoiceRel` is solvable in `FP`) — so ANY `L ∉ InP` separates
   single-realization Turing reductions from witness-independent Megiddo–Papadimitriou reductions! -/
theorem mp91_witness_independence_is_essential :
    (∀ L : Lang, ∃ O : Word → Word, Realizes O twoBitChoiceRel ∧
      ∀ x : Word, echoOracleProg.eval O x = [L x]) ∧
    (∀ L : Lang, TuringSearchRed (decRel L) twoBitChoiceRel → InP L) := by
  constructor
  · intro L
    let O : Word → Word := fun x => [L x]
    refine ⟨O, fun x => ?_, fun x => ?_⟩
    · cases hLx : L x <;> simp [twoBitChoiceRel, O, hLx]
    · have hst : echoOracleProg.runState O x 1 = [L x] := by
        simp [OracleWordProg.runState, echoOracleProg, WordProg.accepts, WordProg.eval, O]
      unfold OracleWordProg.eval
      have hr1 : (echoOracleProg.roundsProg.eval x).length = 1 := rfl
      rw [hr1, hst]
      simp [echoOracleProg, WordProg.eval]
  · intro L hred
    have hsolv : SolvableInFP (decRel L) :=
      hred.solvableInFP twoBitChoiceRel_inTFNP_and_multiWitness.2.1
    exact inP_of_solvableInFP_decRel hsolv

/-! ## Section 3: Executable `decide`-Checked Finite Witnesses & Multi-Witness Proofs -/

/-- Direct finite `PIGEON` (`n = 2`) map `Fin 4 → Fin 4` sending `0, 1, 2 ↦ 1` and `3 ↦ 3`:
never hits `0` and collides on `0 ≠ 1`. -/
def pigeonFin4Map : Fin 4 → Fin 4
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | _ => ⟨1, by decide⟩

/-- **Executable `PIGEON` (`Fin 4 → Fin 4`) Direct Witness (`decide`):**
`pigeonFin4Map` never hits `0` and has an explicit collision `0 ≠ 1` with `f 0 = f 1`. -/
theorem pigeon_fin4_direct_witness_decide :
    (∀ u : Fin 4, (pigeonFin4Map u).val ≠ 0) ∧
    (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ ∧
    pigeonFin4Map ⟨0, by decide⟩ = pigeonFin4Map ⟨1, by decide⟩ := by
  decide

/-- Concrete `n = 2` `PIGEON` (`PPP`) circuit word with two output gates:
- Gate 0: constant `true` (`tag = [true]`, ensuring the output is never `[false, false]`);
- Gate 1: `AND(x_0, x_1)` (`tag = [false, true]`, mapping `00, 10, 01 ↦ [true, false]` and
  `11 ↦ [true, true]`). -/
def pigeonWitnessCircuitW : Word :=
  encodeWordList
    [ pairWord [true] []
    , pairWord [false, true] (pairWord (unary 0) (unary 1)) ]

/-- Concrete `n = 2` `PIGEON` instance built from `pigeonWitnessCircuitW`. -/
def pigeonWitnessInst : Word :=
  pairWord (unary 2) pigeonWitnessCircuitW

/-- **Executable `pigeonRel` First Collision Witness (`decide`):**
`pairWord [false, false] [true, false]` is a kernel-verified `pigeonRel` witness. -/
theorem pigeonRel_concrete_witness :
    pigeonRel pigeonWitnessInst (pairWord [false, false] [true, false]) = true := by
  simp only [pigeonRel, pigeonWitnessInst, pigeonWitnessCircuitW, fstWord_pairWord,
    sndWord_pairWord, evalCircuitBits, decodeWordList_encodeWordList]
  decide

/-- **Executable `pigeonRel` Second Distinct Collision Witness (`decide`):**
`pairWord [false, false] [false, true]` is a second distinct `pigeonRel` witness for the same
instance `pigeonWitnessInst`. -/
theorem pigeonRel_concrete_second_witness :
    pigeonRel pigeonWitnessInst (pairWord [false, false] [false, true]) = true := by
  simp only [pigeonRel, pigeonWitnessInst, pigeonWitnessCircuitW, fstWord_pairWord,
    sndWord_pairWord, evalCircuitBits, decodeWordList_encodeWordList]
  decide

/-- `pigeonRel` is genuinely multi-witness (NOT in `InUTFNP`). -/
theorem pigeonRel_not_uniqueWitness : ¬ IsUniqueWitness pigeonRel := by
  intro hU
  have heq := hU pigeonWitnessInst
    (pairWord [false, false] [true, false])
    (pairWord [false, false] [false, true])
    pigeonRel_concrete_witness
    pigeonRel_concrete_second_witness
  have hsnd := (pairWord_injective heq).2
  exact Bool.noConfusion (List.cons.inj hsnd).1

/-- Direct finite `PPA` (`n = 3`) undirected graph on `Fin 8` forming two disjoint 4-vertex paths
`0 — 1 — 3 — 2` and `4 — 5 — 7 — 6`. -/
def ppaFin8Adj (u v : Fin 8) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
  (u.val == 1 && v.val == 3) || (u.val == 3 && v.val == 1) ||
  (u.val == 3 && v.val == 2) || (u.val == 2 && v.val == 3) ||
  (u.val == 4 && v.val == 5) || (u.val == 5 && v.val == 4) ||
  (u.val == 5 && v.val == 7) || (u.val == 7 && v.val == 5) ||
  (u.val == 7 && v.val == 6) || (u.val == 6 && v.val == 7)

/-- Degree of vertex `u : Fin 8` in `ppaFin8Adj`. -/
def ppaFin8Deg (u : Fin 8) : Nat :=
  ((List.finRange 8).filter (ppaFin8Adj u)).length

/-- **Executable `PPA` (`Fin 8`) Direct Graph & Handshaking Witness (`decide`):**
`ppaFin8Adj` is symmetric and irreflexive, vertex `0` has odd degree `1`, interior vertices
`1` and `3` have even degree `2`, endpoint `2 ≠ 0` has odd degree `1`, and the total degree sum
over `Fin 8` is `12 = 2 * 6` (even). -/
theorem ppa_fin8_direct_witness_decide :
    (∀ u v : Fin 8, ppaFin8Adj u v = ppaFin8Adj v u) ∧
    (∀ u : Fin 8, ppaFin8Adj u u = false) ∧
    ppaFin8Deg ⟨0, by decide⟩ = 1 ∧
    ppaFin8Deg ⟨1, by decide⟩ = 2 ∧
    ppaFin8Deg ⟨2, by decide⟩ = 1 ∧
    (List.finRange 8).foldl (fun acc u => acc + ppaFin8Deg u) 0 = 12 := by
  decide

/-- Concrete `n = 3` `PPA` first neighbor circuit `c₁(x_0, x_1, x_2) = (¬x_0, x_1, x_2)`
(3 gates: `NOT(x_0)`, `OR(x_1, x_1)`, `OR(x_2, x_2)`), pairing `0↔1, 2↔3, 4↔5, 6↔7`. -/
def ppaWitnessC1 : Word :=
  encodeWordList
    [ pairWord [false] (pairWord (unary 0) (unary 0))
    , pairWord [true, false] (pairWord (unary 1) (unary 1))
    , pairWord [true, false] (pairWord (unary 2) (unary 2)) ]

/-- Concrete `n = 3` `PPA` second neighbor circuit `c₂(x_0, x_1, x_2) = (x_0, x_1 ⊕ x_0, x_2)`
(3 gates: `OR(x_0, x_0)`, `XOR(x_1, x_0)`, `OR(x_2, x_2)`), pairing `1↔3` and `5↔7` while fixing
even vertices. Together with `ppaWitnessC1`, this realizes the `Fin 8` graph `ppaFin8Adj`. -/
def ppaWitnessC2 : Word :=
  encodeWordList
    [ pairWord [true, false] (pairWord (unary 0) (unary 0))
    , pairWord [true, true] (pairWord (unary 1) (unary 0))
    , pairWord [true, false] (pairWord (unary 2) (unary 2)) ]

/-- Concrete `n = 3` `ODD_DEGREE_OTHER_END` (`PPA`) instance on `Fin 8`. -/
def ppaWitnessInst : Word :=
  pairWord (unary 3) (pairWord ppaWitnessC1 ppaWitnessC2)

/-- **Executable `oddDegreeOtherEndRel` (`Fin 8` Circuit) Witness (`decide`):**
In `ppaWitnessInst`, `000` has odd degree, `100` (vertex `1`) has even degree and is rejected,
and both `010` (vertex `2`) and `001` (vertex `4`) are accepted valid witnesses. -/
theorem ppa_circuit_witnesses_decide :
    ppaIsOddDeg ppaWitnessC1 ppaWitnessC2 3 [false, false, false] = true ∧
    oddDegreeOtherEndRel ppaWitnessInst [true, false, false] = false ∧
    oddDegreeOtherEndRel ppaWitnessInst [false, true, false] = true ∧
    oddDegreeOtherEndRel ppaWitnessInst [false, false, true] = true := by
  simp only [oddDegreeOtherEndRel, ppaWitnessInst, ppaIsOddDeg, ppaAdj, ppaWitnessC1,
    ppaWitnessC2, fstWord_pairWord, sndWord_pairWord, evalCircuitBits,
    decodeWordList_encodeWordList]
  decide

/-- `oddDegreeOtherEndRel` is genuinely multi-witness (NOT in `InUTFNP`). -/
theorem oddDegreeOtherEndRel_not_uniqueWitness : ¬ IsUniqueWitness oddDegreeOtherEndRel := by
  intro hU
  have heq := hU ppaWitnessInst [false, true, false] [false, false, true]
    ppa_circuit_witnesses_decide.2.2.1 ppa_circuit_witnesses_decide.2.2.2
  have htail := (List.cons.inj heq).2
  exact Bool.noConfusion (List.cons.inj htail).1

/-- Direct finite `LOCAL_OPT` (`n = 3`, `Fin 8`) neighbor function `N(u) = min (u + 1) 7` and
potential `c(u) = u.val`. -/
def localOptFin8Nbr (u : Fin 8) : Fin 8 :=
  if h : u.val + 1 < 8 then ⟨u.val + 1, h⟩ else ⟨7, by decide⟩

/-- **Executable `LOCAL_OPT` (`Fin 8`) Direct Witness (`decide`):**
`0` is strictly improved by `localOptFin8Nbr 0 = 1`, while `7` is a verified local maximum
(`c (N 7) ≤ c 7`). -/
theorem localOpt_fin8_direct_witness_decide :
    ¬ ((localOptFin8Nbr ⟨0, by decide⟩).val ≤ (⟨0, by decide⟩ : Fin 8).val) ∧
    (localOptFin8Nbr ⟨7, by decide⟩).val ≤ (⟨7, by decide⟩ : Fin 8).val := by
  decide

/-- Concrete `n = 3` `LOCAL_OPT` (`PLS`) neighbor circuit `cN(x_0, x_1, x_2) = (x_0 ∨ x_1, x_1 ∨ x_2, true)`,
strictly improving non-maximal points toward `7 = [true, true, true]`. -/
def localOptWitnessCN : Word :=
  encodeWordList
    [ pairWord [true, false] (pairWord (unary 0) (unary 1))
    , pairWord [true, false] (pairWord (unary 1) (unary 2))
    , pairWord [true] [] ]

/-- Concrete `n = 3` `LOCAL_OPT` (`PLS`) identity cost circuit (`decodeWordList [] = []`, so
`cost(u) = natOfBits u ∈ {0, ..., 7}`). -/
def localOptWitnessCCost : Word :=
  encodeWordList []

/-- Concrete `n = 3` `LOCAL_OPT` (`PLS`) instance on `Fin 8`. -/
def localOptWitnessInst : Word :=
  pairWord (unary 3) (pairWord localOptWitnessCN localOptWitnessCCost)

/-- **Executable `localOptRel` (`Fin 8` Circuit) Witness (`decide`):**
On `Fin 8`, `0 = [false, false, false]` is NOT a local optimum (its neighbor has cost `4 > 0`),
while `7 = [true, true, true]` IS a verified local maximum (`localOptRel = true`). -/
theorem localOpt_circuit_witness_decide :
    localOptRel localOptWitnessInst [false, false, false] = false ∧
    localOptRel localOptWitnessInst [true, true, true] = true := by
  simp only [localOptRel, localOptWitnessInst, localOptWitnessCN, localOptWitnessCCost,
    fstWord_pairWord, sndWord_pairWord, evalCircuitBits, decodeWordList_encodeWordList]
  decide

/-- Concrete `n = 3` `LOCAL_OPT` instance with identity neighbor map (every point is a local max). -/
def localOptFlatInst : Word :=
  pairWord (unary 3) (pairWord (encodeWordList []) (encodeWordList []))

/-- `localOptRel` is genuinely multi-witness (NOT in `InUTFNP`). -/
theorem localOptRel_not_uniqueWitness : ¬ IsUniqueWitness localOptRel := by
  intro hU
  have h1 : localOptRel localOptFlatInst [false, false, false] = true := by
    simp only [localOptRel, localOptFlatInst, fstWord_pairWord, sndWord_pairWord,
      evalCircuitBits, decodeWordList_encodeWordList]
    decide
  have h2 : localOptRel localOptFlatInst [true, false, false] = true := by
    simp only [localOptRel, localOptFlatInst, fstWord_pairWord, sndWord_pairWord,
      evalCircuitBits, decodeWordList_encodeWordList]
    decide
  have heq := hU localOptFlatInst [false, false, false] [true, false, false] h1 h2
  exact Bool.false_ne_true (List.cons.inj heq).1

/-- Concrete `NP ∩ co-NP` witness relation for the first-bit language (`L(x) = wordToBool x`),
using `Vpos = .fst` (checks `wordToBool x = true`) and `Vneg = WordProg.notB .fst`. -/
def headBitNPInterCoNPRel : SearchRel :=
  npInterCoNPWitnessRel (PolyBound.const 0) (PolyBound.const 0) .fst (WordProg.notB .fst)

/-- **Executable `NP ∩ co-NP → TFNP` Witness Relation Evaluation (`decide`):**
Verifies both positive (`x = [true]`, witness `pairWord [true] []`) and negative (`x = [false]`,
witness `pairWord [false] []`) certificates, and rejects mismatched tags. -/
theorem npInterCoNP_witness_rel_decide :
    headBitNPInterCoNPRel [true] (pairWord [true] []) = true ∧
    headBitNPInterCoNPRel [false] (pairWord [false] []) = true ∧
    headBitNPInterCoNPRel [true] (pairWord [false] []) = false := by
  decide

/-- **Executable `co-NP` Rejecting Transcript Verifier Witness (`rejectTranscriptVerifier_iff` + `decide`):**
Verifies `OracleWordProg.rejectTranscriptVerifier` on `echoOracleProg` with
`twoBitChoiceVerifierProg`: transcript `[[false]]` is accepted as a valid rejecting witness,
whereas `[[true]]` (outputs `[true]`) and `[[]]` (invalid witness for `twoBitChoiceRel`) are both
rejected! -/
theorem coNP_reject_transcript_verifier_witness :
    (echoOracleProg.rejectTranscriptVerifier twoBitChoiceVerifierProg).accepts
      (pairWord [true] (encodeWordList [[false]])) = true ∧
    (echoOracleProg.rejectTranscriptVerifier twoBitChoiceVerifierProg).accepts
      (pairWord [true] (encodeWordList [[true]])) = false ∧
    (echoOracleProg.rejectTranscriptVerifier twoBitChoiceVerifierProg).accepts
      (pairWord [true] (encodeWordList [[]])) = false := by
  have hiff := fun ysW =>
    echoOracleProg.rejectTranscriptVerifier_iff twoBitChoiceVerifierProg
      twoBitChoiceVerifierProg_accepts [true] ysW
  refine ⟨(hiff _).mpr ?_, ?_, ?_⟩
  · simp only [decodeWordList_encodeWordList]
    refine ⟨?_, by decide⟩
    refine ⟨?_, ?_⟩
    · intro i hi _
      have hi0 : i = 0 := by
        have : (echoOracleProg.roundsProg.eval [true]).length = 1 := rfl
        omega
      subst hi0
      decide
    · dsimp only
      intro i hi j hj _ _ _
      have h1 : (echoOracleProg.roundsProg.eval [true]).length = 1 := rfl
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; rfl
  · cases h : (echoOracleProg.rejectTranscriptVerifier twoBitChoiceVerifierProg).accepts
        (pairWord [true] (encodeWordList [[true]])) with
    | false => rfl
    | true =>
      have hout := ((hiff _).mp h).2
      rw [decodeWordList_encodeWordList] at hout
      exact absurd hout (by decide)
  · cases h : (echoOracleProg.rejectTranscriptVerifier twoBitChoiceVerifierProg).accepts
        (pairWord [true] (encodeWordList [[]])) with
    | false => rfl
    | true =>
      have hval := ((hiff _).mp h).1.1 (i := 0) (by decide) (by decide)
      rw [decodeWordList_encodeWordList] at hval
      exact absurd hval (by decide)

/-- Explicit LSB binary encoding of `2`, `3`, `7`, and `15` for kernel-direct Pratt and factoring
witness checks. -/
theorem binary_encodings_decide :
    natOfBits [false, true] = 2 ∧
    natOfBits [true, true] = 3 ∧
    natOfBits [true, true, true] = 7 ∧
    natOfBits [true, true, true, true] = 15 := by
  decide

/-- Concrete Pratt primality table for `p = 7` using explicit LSB binary words:
- Node `0`: `p = 2` (`[false, true]`),
- Node `1`: `p = 3` (`[true, true]`), primitive root `a = 2`, factor index `[0]`,
- Node `2`: `p = 7` (`[true, true, true]`), primitive root `a = 3`, factor indices `[0, 1]`. -/
def prattTable7 : List Word :=
  [ pairWord [false, true] (pairWord [] [])
  , pairWord [true, true] (pairWord [false, true] (encodeWordList [unary 0]))
  , pairWord [true, true, true] (pairWord [true, true] (encodeWordList [unary 0, unary 1])) ]

private theorem natToBits_three : natToBits 3 = [true, true] := by
  have h1 : natToBits 1 = [true] := by simp [natToBits]
  rw [natToBits]
  simp [h1]

/-- **Executable `FACTORING_SEARCH` Composite & Prime Pratt Witnesses (`decide`):**
Verifies `factoringSearchRel` on composite `N = 15` (nontrivial divisor `d = 3`) and prime
`N = 7` (full Pratt certificate `prattTable7`), and rejects invalid composite claim `d = 3` on
`N = 7`. -/
theorem factoringSearch_concrete_witnesses_decide :
    factoringSearchRel [true, true, true, true] (pairWord [false] [true, true]) = true ∧
    factoringSearchRel [true, true, true] (pairWord [true] (encodeWordList prattTable7)) = true ∧
    factoringSearchRel [true, true, true] (pairWord [false] [true, true]) = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [factoringSearchRel, fstWord_pairWord, sndWord_pairWord,
      show natOfBits [true, true] = 3 from by decide, natToBits_three]
    decide
  · simp only [factoringSearchRel, fstWord_pairWord, sndWord_pairWord, checkPrattTable,
      prattTable7, decodeWordList_encodeWordList, prattNodeValid, prattNodePrime, satMulList,
      List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.all_append,
      List.all_cons, List.all_nil, List.getD_eq_getElem?_getD]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList]
    decide
  · simp only [factoringSearchRel, fstWord_pairWord, sndWord_pairWord,
      show natOfBits [true, true] = 3 from by decide, natToBits_three]
    decide

/-! ## Section 4: Unified Sharpness & Witness Packaging Theorem -/

/-- **Unified Sharpness & Executable-Witness Theorem (`mp91_sharpness_and_witness_theorem`):**
Packages both sharpness obstructions (why `IsTotal` and witness-independence are each strictly
required for Megiddo–Papadimitriou's `NP = co-NP` collapse) together with multi-witness separations
and concrete `decide`-verified witnesses for `PIGEON`, `PPA`, `PLS`, `NP ∩ co-NP`, `co-NP`
transcript verification, and `FACTORING_SEARCH`. -/
theorem mp91_sharpness_and_witness_theorem :
    (InFNP circuitSatSearchRel ∧ ¬ IsTotal circuitSatSearchRel ∧
      PartialTuringSearchRed circuitSatLang circuitSatSearchRel) ∧
    (∀ L : Lang, InNP L → ∃ R : SearchRel, InFNP R ∧ PartialTuringSearchRed L R) ∧
    (∀ L : Lang, ∃ O : Word → Word, Realizes O twoBitChoiceRel ∧
      ∀ x : Word, echoOracleProg.eval O x = [L x]) ∧
    (∀ L : Lang, TuringSearchRed (decRel L) twoBitChoiceRel → InP L) ∧
    (¬ IsUniqueWitness pigeonRel ∧ ¬ IsUniqueWitness localOptRel ∧
      ¬ IsUniqueWitness oddDegreeOtherEndRel) ∧
    (pigeonRel pigeonWitnessInst (pairWord [false, false] [true, false]) = true ∧
      oddDegreeOtherEndRel ppaWitnessInst [false, true, false] = true ∧
      localOptRel localOptWitnessInst [true, true, true] = true ∧
      factoringSearchRel [true, true, true, true] (pairWord [false] [true, true]) = true ∧
      factoringSearchRel [true, true, true]
        (pairWord [true] (encodeWordList prattTable7)) = true) :=
  ⟨⟨circuitSatSearchRel_inFNP, circuitSatSearchRel_not_total,
      circuitSat_partialTuringRed_to_circuitSatSearch⟩,
    fun _ hL => every_inNP_partialTuringRed_to_fnp hL,
    mp91_witness_independence_is_essential.1,
    mp91_witness_independence_is_essential.2,
    ⟨pigeonRel_not_uniqueWitness, localOptRel_not_uniqueWitness,
      oddDegreeOtherEndRel_not_uniqueWitness⟩,
    ⟨pigeonRel_concrete_witness, ppa_circuit_witnesses_decide.2.2.1,
      localOpt_circuit_witness_decide.2, factoringSearch_concrete_witnesses_decide.1,
      factoringSearch_concrete_witnesses_decide.2.1⟩⟩

end PNP.MP91
