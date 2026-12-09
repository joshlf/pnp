/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedAADK25ProofAnalysisRefutationAndCore
import PNP.AADK25v1BoundedArithUnprovability
import PNP.BinaryBlock
import PNP.SATUniversalSearch
import PNP.BinarySATToCanonicalCNF
import PNP.BinarySATCodecBridge
import PNP.DAGResolutionWordCore
import PNP.ProofAutomatabilityCore
import PNP.PolyTimeTransducerBridge
import PNP.OptimalProofSystems
import PNP.ClockedAlternationCore

/-!
# Clocked Re-Anchoring of Proof Analysis, Automatability Equivalences, and Sound Core Preservation

This module re-anchors all proof-analysis, search-extraction, and automatability theorems of
Arteche, Atserias, de Rezende, and Khaniki, *The Proof Analysis Problem*, FOCS 2025
(`https://doi.org/10.1109/focs63196.2025.00133`, open-access preprint
`https://arxiv.org/abs/2506.16956v1`, 20 June 2025) on the genuine clocked 3-symbol
`BinaryMachine` carriers defined in `PNP.ClockedAADK25ProofAnalysisRefutationAndCore`, eliminating
every unclocked-predicate collapse while preserving all verified combinatorial and
bounded-arithmetic cores verbatim:

1. **Section 1 (Binary-to-Canonical-CNF Bridge & `InBM_NP` Lifting):**
   - `binToCanonCNF` composes `BinarySATToCanonicalCNF.binWordToCNFW` with
     `DAGResolutionWordCore.encodeCanonicalFormulaW` to map every raw binary word `xs` in
     polynomial time (`CorePolyTimeFn`) to an equisatisfiable canonical formula encoding
     `encodeFormula cnf.toFormula`.
   - `coSatWordBin` and `polyTimeReduces_coSatWord_coSatWordBin` lift any polynomially bounded
     `ClockedVerifierFor coSatWordBin` directly to `ClockedAlternationCore.InBM_NP coSatWordBin`
     and `SATCertificate.InNP OptimalProofSystems.coSatWord` (`coNP ⊆ NP`).
2. **Section 2 (Unbounded ↔ Size-Bounded Clocked Automatability Equivalence):**
   - Constructs the 2-step tape-preserving `peekHeadBlock : Block 2` and a verified
     `Block.loop` transducer lifting `ClockedSystemBoundedAutomatableOn S Dom` directly to
     unbounded `ClockedSystemAutomatableOn S Dom` (`clockedAutomatable_iff_boundedAutomatable`),
     providing the uniform guess-and-double / incremental-bound search engine required for
     unbounded Theorem 9.8.
3. **Section 3 (Re-Anchored `Prop 3.6`, `Cor 5.7`, `Prop 5.10`, and `Thm 8.2`):**
   - `clocked_aadk25_prop_3_6`: clocked `ClockedPAPDecider` + clocked `Ref`-automator on SAT
     instances (`ClockedRefAutoOnSAT`) place `SATCertificate.satWord` into both
     `SATCertificate.InP` and `ClockedAlternationCore.InBM_P`, with complexity-theoretic
     contrapositive anti-collapse under `P ≠ NP`.
   - `clocked_aadk25_corollary_5_7`: clocked `ClockedAgnosticResLowerBoundGen EF sFn` +
     clocked `S.PSimulates EF` + `ClockedPAPDecider S sFn` imply `SATCertificate.InP satWord`
     (and `ClockedAlternationCore.InBM_P satWord`).
   - `clocked_aadk25_prop_5_10`: proves all three parts genuinely—(1) `0`-step
     `ClockedPAPDecider (clockedQStarCRSystem Q) sFn`, (2) `PolyBounded` preservation, and
     (3) genuine `coNP ⊆ NP` (`ClockedAlternationCore.InBM_NP coSatWordBin` and
     `SATCertificate.InNP OptimalProofSystems.coSatWord`) using BOTH `S.Simulates EF` (for
     polynomial proof length) AND `ClockedPAPDecider S sFn` (for soundness rejecting all SAT
     instances!), plus `P = NP` under `S.PSimulates EF`.
   - `clocked_aadk25_theorem_8_2`: clocked `ClockedEFExtractionWitness EF` + clocked
     `ClockedRefAutoOnSAT EF W.sFn` yield a clocked `BMPolyTimeFn` search solver outputting
     verified satisfying assignments on every satisfiable canonical CNF and placing
     `SATCertificate.satWord` in `InP` and `InBM_P`.
4. **Section 4 (Re-Anchored `Thm 9.8`, `Thm 9.9`, `Thm 9.10`, and `Cor 9.11`):**
   - `ClockedReasonablyStrongSystem S` packages the clocked `BMPolyTimeFn` nested-reflection
     map, forward AM proof-size bound, and clocked backward proof translator.
   - `clocked_aadk25_theorem_9_8`: genuine unbounded
     `ClockedSystemAutomatableOn S AllFormulaWords ↔ ClockedSystemAutomatableOn S IsRefFormulaWord`.
   - `clocked_aadk25_theorem_9_9`: genuine unbounded
     `ClockedSystemWeaklyAutomatableOn S AllFormulaWords ↔ ClockedSystemWeaklyAutomatableOn S IsRefFormulaWord`
     wired through Pudlák's (2003) canonical-pair distinguisher theorem
     (`poly_distinguisher_sat_ref_implies_weaklyAutomatable`).
   - `clocked_aadk25_theorem_9_10` and `clocked_aadk25_corollary_9_11`: clocked Resolution
     and `Res(k)` (Atserias–Bonet 2004, `https://doi.org/10.1016/j.ic.2003.10.004`)
     automatability equivalences wired into live `automating_resolution_is_np_hard`
     (Atserias–Müller 2020, `https://doi.org/10.1145/3409472`).
5. **Section 5 (Verbatim Preservation of Verified Sound Cores):**
   - Synthesizes all re-anchored clocked results alongside the verified sound AADK '25
     combinatorial and bounded-arithmetic cores (`Thm 4.6`, `(VC-3)/(VC-4)`, Jeřábek
     contraposition, `Thm 7.4` Pudlák, Appendix A, `Thm 6.8` `PV₁ ⊢ AM`, `Thm 9.12`
     `AC⁰`-Frege nested `Ref(Ref(PHP))`, `Thm 9.13`, `Thm 9.15`, and `Cor 9.16`).

## Scope & Honest Limitations

All results in Sections 1–4 are genuine conditional complexity-theoretic reductions and
equivalences grounded on concrete clocked 3-symbol `BinaryMachine` programs. No unrelativized
`P ≠ NP` or `NP ≠ coNP` separation is claimed.
-/

namespace PNP.ClockedAADK25ProofAnalysisReanchor

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.SATCertificate (encodeFormula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore hiding BWord
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.PolyTimeTransducerBridge
open PNP.BinaryBlock
open PNP.ClockedSearch (Executes)
open PNP.SATUniversalSearch (encodeFields)
open PNP.BinarySATCodecBridge hiding exits1_app exits2_zero exits2_one
open PNP.BinarySATToCanonicalCNF
open PNP.ResolutionAutomatabilityHardness
open PNP.ParisWilkieAC0FregeIndependence (AC0FregeRefutation)
open PNP.AADK25v1ProofAnalysisCore
open PNP.AADK25v1S12ResLowerBoundVC
open PNP.AADK25v1ProofAnalysisPISigma
open PNP.AADK25v1BoundedArithUnprovability
open PNP.ClockedAADK25ProofAnalysisRefutationAndCore

/-! ## Section 1: Binary-to-Canonical-CNF Bridge and `InBM_NP` / `InNP` Lifting -/

section BinaryCanonBridge

/-- Total polynomial-time map sending every raw binary word `xs` to an equisatisfiable
canonical CNF encoding `encodeFormula cnf.toFormula` (relative to `satWordBin`). -/
def binToCanonCNF (xs : BWord) : BWord :=
  encodeCanonicalFormulaW (fstWord (binWordToCNFW xs)) (sndWord (binWordToCNFW xs))

/-- `binToCanonCNF` is a constructive `CorePolyTimeFn`. -/
theorem core_binToCanonCNF : CorePolyTimeFn binToCanonCNF :=
  (core_comp core_encodeCanonicalFormulaW core_binWordToCNFW).of_eq fun _ => rfl

/-- Exact specification of `binToCanonCNF`: every raw binary word `xs` maps to
`encodeFormula cnf.toFormula` for a canonical `CNF n` (`1 ≤ n ≤ |xs| + 1`, `|cnf| ≤ |xs| + 2`)
equisatisfiable with `satWordBin xs`. -/
theorem binToCanonCNF_spec (xs : BWord) :
    ∃ (n : Nat) (cnf : CNF n), 1 ≤ n ∧ n ≤ xs.length + 1 ∧ cnf.length ≤ xs.length + 2 ∧
      binToCanonCNF xs = encodeFormula cnf.toFormula ∧
      (satWordBin xs = true ↔ ∃ α : Assignment n, CNF.eval cnf α = true) := by
  obtain ⟨n, cnf, hn1, hnx, hcl, hpair, hsat⟩ := binWordToCNFW_spec xs
  refine ⟨n, cnf, hn1, hnx, hcl, ?_, hsat⟩
  dsimp only [binToCanonCNF]
  rw [hpair, fstWord_pairWord, sndWord_pairWord, encodeCanonicalFormulaW_eq]

/-- Complement of binary-indexed CNF satisfiability (`coSatWordBin xs := !satWordBin xs`). -/
def coSatWordBin (xs : BWord) : Bool :=
  !satWordBin xs

/-- `coSatWordBin xs = true` iff `satWordBin xs = false`. -/
@[simp] theorem coSatWordBin_eq_true_iff (xs : BWord) :
    coSatWordBin xs = true ↔ satWordBin xs = false := by
  simp only [coSatWordBin, Bool.not_eq_true']

/-- `OptimalProofSystems.coSatWord` reduces in polynomial time (`PolyTimeReduces`) to
`coSatWordBin` via the same unary-to-binary Tseitin block reducer as `satWord ≤_p satWordBin`. -/
theorem polyTimeReduces_coSatWord_coSatWordBin :
    PolyTimeReduces OptimalProofSystems.coSatWord coSatWordBin := by
  obtain ⟨f, hfBlock, hcorr⟩ := polyTimeReduces_satWord_satWordBin
  refine ⟨f, hfBlock, fun x => ?_⟩
  simp only [OptimalProofSystems.coSatWord, coSatWordBin, hcorr x]

/-- Any polynomially bounded `ClockedVerifierFor L` immediately witnesses BOTH
`ClockedAlternationCore.InBM_NP L` (on self-delimiting `bmTuple2 = pairProof` packets) AND
`SATCertificate.InNP L`. -/
theorem clockedVerifier_polyBounded_implies_inBM_NP {L : BWord → Bool}
    (V : ClockedVerifierFor L) (hpoly : PolyBoundedFor V) :
    PNP.ClockedAlternationCore.InBM_NP L ∧ SATCertificate.InNP L := by
  constructor
  · obtain ⟨cp, kp, hbd⟩ := hpoly
    refine ⟨V.prog, cp, kp, V.c, V.k, fun x => ?_⟩
    constructor
    · intro hLx
      obtain ⟨pf, hlen, hacc⟩ := hbd x hLx
      refine ⟨pf, hlen, ?_⟩
      rw [ClockedVerifierFor.accepts_eq_true_iff] at hacc
      dsimp only [PNP.ClockedAlternationCore.bmTuple2]
      rw [← PNP.ClockedAlternationCore.bmEvaluate_eq_evaluate] at hacc
      have hmono : V.c * ((pairProof x pf).length + 1) ^ V.k ≤
          V.c * ((pairProof x pf).length + 2) ^ V.k :=
        Nat.mul_le_mul_left V.c (Nat.pow_le_pow_left (Nat.le_succ _) V.k)
      exact PNP.ClockedAlternationCore.bmEvaluate_mono_fuel hmono hacc
    · rintro ⟨pf, _, hev⟩
      dsimp only [PNP.ClockedAlternationCore.bmTuple2] at hev
      obtain ⟨b, hb⟩ := V.total (pairProof x pf)
      have hb' : PNP.ClockedAlternationCore.bmEvaluate V.prog (pairProof x pf)
          (V.c * ((pairProof x pf).length + 1) ^ V.k) = some b := by
        rwa [PNP.ClockedAlternationCore.bmEvaluate_eq_evaluate]
      have hmono : V.c * ((pairProof x pf).length + 1) ^ V.k ≤
          V.c * ((pairProof x pf).length + 2) ^ V.k :=
        Nat.mul_le_mul_left V.c (Nat.pow_le_pow_left (Nat.le_succ _) V.k)
      have hev2 := PNP.ClockedAlternationCore.bmEvaluate_mono_fuel hmono hb'
      rw [hev] at hev2
      injection hev2 with hbt
      subst hbt
      exact V.sound x pf hb
  · exact OptimalProofSystems.exists_polyBounded_verifier_imp_inNP ⟨V, hpoly⟩

/-- Lifting `SATCertificate.InP satWordBin` to both `SATCertificate.InP SATCertificate.satWord`
and `ClockedAlternationCore.InBM_P SATCertificate.satWord`. -/
theorem inP_satWordBin_to_both (h : SATCertificate.InP satWordBin) :
    SATCertificate.InP SATCertificate.satWord ∧
    PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord := by
  have hSat := inP_satWordBin_iff_inP_satWord.mp h
  exact ⟨hSat, (inBM_P_iff_clockedInBM_P _).mp ((inBM_P_iff_satInP _).mpr hSat)⟩

/-- Helper lemma: `decide (o = some true)` equals `o == some true` for `Option Bool`. -/
private theorem decide_eq_some_true_eq_beq' (o : Option Bool) :
    decide (o = some true) = (o == some true) := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- Helper lemma: polynomial upper bound on output length of a `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_output_length_bound {f : BWord → BWord} (hf : BMPolyTimeFn f) :
    ∃ C D : Nat, ∀ x : BWord, (f x).length ≤ C * (x.length + 1) ^ D :=
  core_out_len_bound ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)

end BinaryCanonBridge

/-! ## Section 2: Unbounded ↔ Size-Bounded Clocked Automatability Equivalence -/

section BoundedToUnboundedAutomatable

/-- Terminal 0-exit 1-row halt block emitting `[constRow base 0]` so `haltWordOutput` returns
`tapeWord`. -/
private def haltWordBlock2 : Block 0 :=
  ⟨1, fun base _ => [constRow base 0], fun _ _ => rfl⟩

/-- Entry 1-exit block positioning `BinaryMachine.initial x` onto
`([], none, encodeFields [x] ++ blanks 1)` in 1 transition. -/
private def prepInitialFieldBlock2 : Block 1 :=
  Block.branch3 (0, 3) (0, 1) (0, 1)

private theorem prepInitialFieldBlock2_exec {p : BinaryMachine.Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed prepInitialFieldBlock2 p base exits) (x : BWord) :
    ∃ t, t ≤ 1 ∧ ∃ c',
      Executes (BinaryMachine.step p) (base, (BinaryMachine.initial x).2) t c' ∧
      BinaryMachine.toConfig c' =
        BinaryMachine.toConfig (exits 0, [], none, encodeFields [x] ++ FramedCallLayout.blanks 1) := by
  cases x with
  | nil =>
      have e1 := Block.branch3_exec h (t := ([], none, [])) (t' := ([], none, [])) rfl
      refine ⟨1, le_rfl, (exits 0, [], none, []), e1, ?_⟩
      simpa [encodeFields, FramedCallLayout.blanks] using
        (BinaryTapeCongruence.padding (exits 0) [] [] none 0 2).symm
  | cons b xs =>
      have e1 := Block.branch3_exec h
        (t := ([], some b, xs.map some))
        (t' := BinaryMachine.left ([], some b, xs.map some))
        (by cases b <;> rfl)
      cases b
      · have he1 : BinaryMachine.left ([], some false, xs.map some) =
            ([], none, some false :: xs.map some) := rfl
        simp only [he1] at e1
        refine ⟨1, le_rfl, (exits 0, [], none, some false :: xs.map some), e1, ?_⟩
        simpa [encodeFields, FramedCallLayout.blanks, List.cons_append, List.append_assoc] using
          (BinaryTapeCongruence.padding (exits 0) [] (some false :: xs.map some) none 0 2).symm
      · have he1 : BinaryMachine.left ([], some true, xs.map some) =
            ([], none, some true :: xs.map some) := rfl
        simp only [he1] at e1
        refine ⟨1, le_rfl, (exits 0, [], none, some true :: xs.map some), e1, ?_⟩
        simpa [encodeFields, FramedCallLayout.blanks, List.cons_append, List.append_assoc] using
          (BinaryTapeCongruence.padding (exits 0) [] (some true :: xs.map some) none 0 2).symm

/-- Tape-preserving 2-step, 2-state head-bit inspector (`peekHeadBlock : Block 2`):
starting on `(L, none, encodeFields [b :: rest] ++ blanks M)`, moves right onto `some b`,
then moves back left onto `(L, none, encodeFields [b :: rest] ++ blanks M)` taking:
- exit `0` (break out of `Block.loop`) when `b = true` (or blank);
- exit `1` (continue `Block.loop`) when `b = false`. -/
def peekHeadBlock : Block 2 :=
  (Block.atom 2).seq (Block.branch3 (0, 1) (1, 1) (0, 1))

/-- Exact 2-step tape-preserving specification of `peekHeadBlock` on every non-empty field
`b :: rest`. -/
theorem peekHeadBlock_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed peekHeadBlock p base exits) (L : List BinaryMachine.Symbol)
    (b : Bool) (rest : BWord) (M : Nat) :
    Executes (BinaryMachine.step p)
      (base, L, none, encodeFields [b :: rest] ++ FramedCallLayout.blanks M) 2
      (exits (if b then 0 else 1), L, none,
        encodeFields [b :: rest] ++ FramedCallLayout.blanks M) := by
  have i1 := h.seq_left (Or.inr (by simp [Block.branch3]))
  have i2 := h.seq_right
  have hR : encodeFields [b :: rest] ++ FramedCallLayout.blanks M =
      some b :: (rest.map some ++ [none] ++ FramedCallLayout.blanks M) := by
    simp [encodeFields, List.cons_append, List.append_assoc]
  rw [hR]
  have e1 := Block.atom_exec i1
    (t := (L, none, some b :: (rest.map some ++ [none] ++ FramedCallLayout.blanks M)))
    (t' := (none :: L, some b, rest.map some ++ [none] ++ FramedCallLayout.blanks M)) rfl
  rw [exits1_app, entry_of_pos (by simp [Block.branch3]), Block.atom_len] at e1
  cases b with
  | false =>
      have e2 := Block.branch3_exec i2
        (t := (none :: L, some false, rest.map some ++ [none] ++ FramedCallLayout.blanks M))
        (t' := (L, none, some false :: (rest.map some ++ [none] ++ FramedCallLayout.blanks M)))
        rfl
      simpa using execComp e1 e2
  | true =>
      have e2 := Block.branch3_exec i2
        (t := (none :: L, some true, rest.map some ++ [none] ++ FramedCallLayout.blanks M))
        (t' := (L, none, some true :: (rest.map some ++ [none] ++ FramedCallLayout.blanks M)))
        rfl
      simpa using execComp e1 e2

/-- **Bounded-to-Unbounded Clocked Automatability Lifting (`boundedAutomatable_implies_automatable`):**
Any size-bounded clocked automator (`ClockedSystemBoundedAutomatableOn S Dom`, taking `pairProof x u`
with `|pfOpt| ≤ |u|`) compiles via `Block.loop` and `peekHeadBlock` into a genuine **unbounded**
clocked automator (`ClockedSystemAutomatableOn S Dom`, taking bare `x` and halting in polynomial
time `C * (|x| + |pfOpt| + 1) ^ K`)! -/
theorem boundedAutomatable_implies_automatable {S : ClockedEncodedCRSystem} {Dom : BWord → Prop}
    (hB : ClockedSystemBoundedAutomatableOn S Dom) :
    ClockedSystemAutomatableOn S Dom := by
  obtain ⟨progB, cB, kB, hBspec⟩ := hB
  -- Initial state: `false :: pairWord x []`.
  let initFn : BWord → BWord := fun x => false :: pairWord x []
  have hInitCore : CorePolyTimeFn initFn :=
    core_consBit_of (core_pair core_id (core_const [])) false
  obtain ⟨B_init, cI, kI, hBI_pos, _, hBI_exec⟩ :=
    bmPolyTimeFn_implies_polyTimeBlockMap ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hInitCore)
  -- Loop step function on state `st` (where `st.tail = pairWord x u`):
  let iterStep : BWord → BWord := fun st =>
    let inner := st.tail
    let x := fstWord inner
    let u := sndWord inner
    let cand := (evalTransducer progB inner (cB * (inner.length + 1) ^ kB + 1)).getD []
    if S.verifier.accepts (pairWord [false] x) cand then
      true :: cand
    else
      false :: pairWord x (true :: u)
  have hIterCore : CorePolyTimeFn iterStep := by
    have hInner := core_tailW
    have hx := core_fst_of hInner
    have hu := core_snd_of hInner
    have hBud := core_comp (core_polyBudget cB kB) hInner
    have hCand := core_evalTransducerBounded hBud hInner progB
    have hAcc := core_runTotalBMProgBool S.verifier.total
      (core_pairProof_of (core_pair (core_const [false]) hx) hCand)
    have hTrueArm := core_consBit_of hCand true
    have hFalseArm := core_consBit_of (core_pair hx (core_consBit_of hu true)) false
    refine (core_ite hAcc hTrueArm hFalseArm).of_eq fun st => ?_
    dsimp only [iterStep, ClockedVerifierFor.accepts]
    have hbudLen : (List.replicate (cB * (st.tail.length + 1) ^ kB) true).length + 1 =
        cB * (st.tail.length + 1) ^ kB + 1 := by simp
    simp only [hbudLen, pairProof_length, pairWord_length, List.head?_cons]
    rw [decide_eq_some_true_eq_beq']
    cases (BinaryMachine.evaluate S.verifier.prog
      (pairProof (pairWord [false] (fstWord st.tail))
        ((evalTransducer progB st.tail (cB * (st.tail.length + 1) ^ kB + 1)).getD []))
      (S.verifier.c * (2 * (2 * [false].length + (fstWord st.tail).length + 1) +
        ((evalTransducer progB st.tail (cB * (st.tail.length + 1) ^ kB + 1)).getD []).length +
        1 + 1) ^ S.verifier.k) == some true) <;> simp
  obtain ⟨B_step, cS, kS, hBS_pos, _, hBS_exec⟩ :=
    bmPolyTimeFn_implies_polyTimeBlockMap ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hIterCore)
  -- Assemble closed 0-exit program:
  -- `prepInitialFieldBlock2 → B_init → loop(B_step → peekHeadBlock) → right → right → haltWordBlock2`.
  let loopBody : Block 2 := B_step.seq peekHeadBlock
  let loopBlk : Block 1 := Block.loop loopBody
  let tailBlk : Block 0 := (Block.atom 2).seq ((Block.atom 2).seq haltWordBlock2)
  let full : Block 0 := (prepInitialFieldBlock2.seq B_init).seq (loopBlk.seq tailBlk)
  let progAuto : BinaryMachine.Program := full.toProgram
  have hBody_pos : 0 < loopBody.len := by simp [loopBody, peekHeadBlock]
  have hLoop_pos : 0 < loopBlk.len := hBody_pos
  have hTail_pos : 0 < tailBlk.len := by simp [tailBlk, haltWordBlock2]
  have hFull : Installed full progAuto 0 Fin.elim0 := Installed.toProgram full
  have hLeft := hFull.seq_left (Or.inr (Nat.add_pos_right _ hTail_pos))
  have hRight := hFull.seq_right
  have iPrep : Installed prepInitialFieldBlock2 progAuto 0
      (exits1 prepInitialFieldBlock2.len) := by
    have hP := hLeft.seq_left (Or.inl Nat.zero_lt_one)
    simpa [Nat.zero_add, entry_of_pos hBI_pos] using hP
  let offInit : Nat := prepInitialFieldBlock2.len
  let offLoop : Nat := offInit + B_init.len
  let offTail : Nat := offLoop + loopBlk.len
  have iInit : Installed B_init progAuto offInit (exits1 offLoop) := by
    have hR := hLeft.seq_right
    simpa [offInit, offLoop, Nat.zero_add, entry_seq, entry_of_pos hLoop_pos] using hR
  have iLoop : Installed loopBlk progAuto offLoop (exits1 offTail) := by
    have hL := hRight.seq_left (Or.inr hTail_pos)
    simpa [offInit, offLoop, offTail, Nat.zero_add, Block.seq_len, entry_of_pos hTail_pos] using hL
  have iBody : Installed loopBody progAuto offLoop (exits2 offTail offLoop) :=
    iLoop.loop hBody_pos
  have iStep : Installed B_step progAuto offLoop (exits1 (offLoop + B_step.len)) := by
    have hS := iBody.seq_left (Or.inr (by simp [peekHeadBlock]))
    simpa [entry_of_pos (show 0 < peekHeadBlock.len by simp [peekHeadBlock])] using hS
  have iPeek : Installed peekHeadBlock progAuto (offLoop + B_step.len) (exits2 offTail offLoop) :=
    iBody.seq_right
  have iTail : Installed tailBlk progAuto offTail Fin.elim0 := by
    simpa [offInit, offLoop, offTail, Nat.zero_add, Block.seq_len, Nat.add_assoc] using
      hRight.seq_right
  have iMove1 : Installed (Block.atom 2) progAuto offTail (exits1 (offTail + 1)) := by
    have hM := iTail.seq_left (Or.inr (by simp [haltWordBlock2]))
    simpa [Block.atom_len, entry_of_pos (show 0 < ((Block.atom 2).seq haltWordBlock2).len by
      simp [haltWordBlock2])] using hM
  have iMove2 : Installed (Block.atom 2) progAuto (offTail + 1) (exits1 (offTail + 2)) := by
    have hM := iTail.seq_right.seq_left (Or.inr (by simp [haltWordBlock2]))
    simpa [Block.atom_len, Nat.add_assoc,
      entry_of_pos (show 0 < haltWordBlock2.len by simp [haltWordBlock2])] using hM
  have iHalt : Installed haltWordBlock2 progAuto (offTail + 2) Fin.elim0 := by
    simpa [Block.atom_len, Nat.add_assoc] using iTail.seq_right.seq_right
  -- Polynomial clock parameters for `progAuto`.
  let K : Nat := max kI (kS + 1)
  let C : Nat := cI * 10 ^ kI + cS * 12 ^ kS + 20
  refine ⟨progAuto, C, K, fun x pfOpt hDom hpfOpt => ?_⟩
  -- Induction on remaining iterations `rem` starting from `u = List.replicate j true` with `j + rem = pfOpt.length`:
  let m := pfOpt.length
  let stepBound := cS * (2 * (x.length + m + 1) + 10) ^ kS + 2
  have hLoopExec : ∀ (rem j : Nat), j + rem = m → ∀ M : Nat,
      ∃ (pf : BWord) (tL M' : Nat),
        S.verifier.accepts (pairWord [false] x) pf = true ∧
        tL ≤ (rem + 1) * stepBound ∧
        Executes (BinaryMachine.step progAuto)
          (offLoop, [], none,
            encodeFields [false :: pairWord x (List.replicate j true)] ++ FramedCallLayout.blanks M)
          tL
          (offTail, [], none, encodeFields [true :: pf] ++ FramedCallLayout.blanks M') := by
    intro rem
    induction rem with
    | zero =>
        intro j hj M
        have hjm : j = m := by omega
        subst hjm
        set st := false :: pairWord x (List.replicate m true)
        have hstLen : st.length ≤ 2 * (x.length + m + 1) := by
          simp [st, pairWord_length]; omega
        obtain ⟨tS, M1, htS, eStep⟩ := hBS_exec [] M iStep st
        rw [exits1_app] at eStep
        -- At `j = m = pfOpt.length`, `hBspec` guarantees `cand` is accepted!
        obtain ⟨pf, hpf_acc, hpf_ev⟩ := hBspec x pfOpt (List.replicate m true) hDom
          (by simp [m]) hpfOpt
        have hbud_le : cB * (x.length + (List.replicate m true).length + 1) ^ kB ≤
            cB * ((pairProof x (List.replicate m true)).length + 1) ^ kB + 1 := by
          have h1 : x.length + (List.replicate m true).length + 1 ≤
              (pairProof x (List.replicate m true)).length + 1 := by
            simp only [pairProof_length]; omega
          have h2 := Nat.mul_le_mul_left cB (Nat.pow_le_pow_left h1 kB)
          omega
        have hev2 : evalTransducer progB (pairWord x (List.replicate m true))
            (cB * ((pairWord x (List.replicate m true)).length + 1) ^ kB + 1) = some pf := by
          rw [pairWord_eq_pairProof]
          rw [evalTransducer_spec] at hpf_ev ⊢
          obtain ⟨t, ht, fin, hex, ho⟩ := hpf_ev
          exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
        have hIterEq : iterStep st = true :: pf := by
          dsimp only [iterStep, st]
          simp only [List.tail_cons, fstWord_pairWord, hev2,
            Option.getD_some, hpf_acc, ↓reduceIte]
        rw [hIterEq] at eStep
        have ePeek := peekHeadBlock_exec iPeek [] true pf M1
        simp only [↓reduceIte, exits2_zero] at ePeek
        have htS' : tS ≤ cS * (2 * (x.length + m + 1) + 10) ^ kS :=
          Nat.le_trans htS (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) kS))
        refine ⟨pf, tS + 2, M1, hpf_acc, ?_, execComp eStep ePeek⟩
        dsimp only [stepBound]; omega
    | succ rem ih =>
        intro j hj M
        set st := false :: pairWord x (List.replicate j true)
        have hstLen : st.length ≤ 2 * (x.length + m + 1) := by
          simp [st, pairWord_length]; omega
        obtain ⟨tS, M1, htS, eStep⟩ := hBS_exec [] M iStep st
        rw [exits1_app] at eStep
        have htS' : tS ≤ cS * (2 * (x.length + m + 1) + 10) ^ kS :=
          Nat.le_trans htS (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) kS))
        set cand := (evalTransducer progB (pairWord x (List.replicate j true))
          (cB * ((pairWord x (List.replicate j true)).length + 1) ^ kB + 1)).getD []
        cases hacc : S.verifier.accepts (pairWord [false] x) cand with
        | true =>
            have hIterEq : iterStep st = true :: cand := by
              dsimp only [iterStep, st]
              simp only [List.tail_cons, fstWord_pairWord, sndWord_pairWord]
              change (if S.verifier.accepts (pairWord [false] x) cand = true then true :: cand
                else _) = true :: cand
              simp [hacc]
            rw [hIterEq] at eStep
            have ePeek := peekHeadBlock_exec iPeek [] true cand M1
            simp only [↓reduceIte, exits2_zero] at ePeek
            refine ⟨cand, tS + 2, M1, hacc, ?_, execComp eStep ePeek⟩
            have hle1 : stepBound ≤ (rem + 1 + 1) * stepBound :=
              Nat.le_mul_of_pos_left stepBound (Nat.succ_pos _)
            dsimp only [stepBound] at hle1 ⊢; omega
        | false =>
            have hIterEq : iterStep st = false :: pairWord x (List.replicate (j + 1) true) := by
              dsimp only [iterStep, st]
              simp only [List.tail_cons, fstWord_pairWord, sndWord_pairWord]
              change (if S.verifier.accepts (pairWord [false] x) cand = true then _
                else false :: pairWord x (true :: List.replicate j true)) = _
              simp only [hacc, Bool.false_eq_true, ↓reduceIte, List.replicate_succ]
            rw [hIterEq] at eStep
            have ePeek := peekHeadBlock_exec iPeek [] false (pairWord x (List.replicate (j + 1) true)) M1
            simp only [Bool.false_eq_true, ↓reduceIte, exits2_one] at ePeek
            obtain ⟨pf, tRest, M', hpf_acc, htRest, eRest⟩ := ih (j + 1) (by omega) M1
            refine ⟨pf, tS + 2 + tRest, M', hpf_acc, ?_, execComp (execComp eStep ePeek) eRest⟩
            have hmul : (rem + 1 + 1) * stepBound = stepBound + (rem + 1) * stepBound := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
            dsimp only [stepBound] at hmul htRest ⊢; omega
  -- Wire prep → init → loop → move right × 2 → halt!
  obtain ⟨tP, htP, c1, ePrep, hcfg1⟩ := prepInitialFieldBlock2_exec iPrep x
  rw [exits1_app] at hcfg1
  obtain ⟨tI, M0, htI, eInit⟩ := hBI_exec [] 1 iInit x
  rw [exits1_app] at eInit
  obtain ⟨pf, tL, M', hpf_acc, htL, eLoop⟩ := hLoopExec m 0 (Nat.zero_add m) M0
  let rOut := encodeFields [true :: pf] ++ FramedCallLayout.blanks M'
  have hROut : rOut = some true :: (pf.map some ++ [none] ++ FramedCallLayout.blanks M') := by
    simp [rOut, encodeFields, List.cons_append, List.append_assoc]
  have eM1 := Block.atom_exec iMove1 (t := ([], none, rOut))
    (t' := BinaryMachine.right ([], none, rOut)) rfl
  rw [exits1_app] at eM1
  have eM2 := Block.atom_exec iMove2 (t := BinaryMachine.right ([], none, rOut))
    (t' := BinaryMachine.right (BinaryMachine.right ([], none, rOut))) rfl
  rw [exits1_app] at eM2
  have eTail : Executes (BinaryMachine.step progAuto)
      (offInit, [], none, encodeFields [x] ++ FramedCallLayout.blanks 1)
      (tI + tL + 2)
      (offTail + 2, BinaryMachine.right (BinaryMachine.right ([], none, rOut))) := by
    simpa [Nat.add_assoc] using execComp eInit (execComp eLoop (execComp eM1 eM2))
  obtain ⟨cEnd, eEnd, hcfgEnd⟩ := BinaryTapeCongruence.executes progAuto eTail hcfg1.symm
  have hHaltStd : haltWordOutput progAuto
      (offTail + 2, BinaryMachine.right (BinaryMachine.right ([], none, rOut))) = some pf := by
    have hrow := Nat.add_zero (offTail + 2) ▸ iHalt.2.2 0 Nat.zero_lt_one
    have hlook : BinaryMachine.lookup progAuto (offTail + 2)
        (BinaryMachine.right (BinaryMachine.right ([], none, rOut))).2.1 =
        some (offTail + 2, 0) := by
      simp only [BinaryMachine.lookup, hrow, haltWordBlock2, List.getElem?_cons_zero,
        Option.bind_some, constRow_get]
    have hhalt_cfg : isHaltConfig progAuto
        (offTail + 2, BinaryMachine.right (BinaryMachine.right ([], none, rOut))) = true := by
      simp [isHaltConfig, hlook]
    have htw : tapeWord (BinaryMachine.right (BinaryMachine.right ([], none, rOut))) = pf := by
      rw [hROut]
      dsimp only [BinaryMachine.right]
      cases hpf : pf with
      | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append,
            List.tail_cons, List.head?_cons, Option.getD_some, tapeWord, readTapePrefix]
      | cons b bs =>
          simp only [List.map_cons, List.cons_append, List.append_assoc,
            List.head?_cons, Option.getD_some, List.tail_cons, tapeWord, readTapePrefix]
          rw [readTapePrefix_map_some_cons_none]
    simp [haltWordOutput, hhalt_cfg, htw]
  have hHaltEnd : haltWordOutput progAuto cEnd = some pf :=
    (haltWordOutput_of_toConfig_eq progAuto hcfgEnd.symm).trans hHaltStd
  have hall : Executes (BinaryMachine.step progAuto) (BinaryMachine.initial x)
      (tP + (tI + tL + 2)) cEnd :=
    execComp ePrep eEnd
  -- Bound total runtime `tP + tI + tL + 2 ≤ C * (x.length + pfOpt.length + 1) ^ K`.
  set N := x.length + m + 1
  have hN1 : 1 ≤ N := by omega
  have hNK : 1 ≤ N ^ K := Nat.one_le_pow K N hN1
  have hNkI : N ^ kI ≤ N ^ K := Nat.pow_le_pow_right hN1 (le_max_left _ _)
  have hNkS1 : N ^ (kS + 1) ≤ N ^ K := Nat.pow_le_pow_right hN1 (le_max_right _ _)
  have htI_bd : tI ≤ cI * 10 ^ kI * N ^ K := by
    have hx10 : x.length + 10 ≤ 10 * N := by omega
    calc tI ≤ cI * (x.length + 10) ^ kI := htI
      _ ≤ cI * (10 * N) ^ kI := Nat.mul_le_mul_left cI (Nat.pow_le_pow_left hx10 kI)
      _ = cI * 10 ^ kI * N ^ kI := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ cI * 10 ^ kI * N ^ K := Nat.mul_le_mul_left _ hNkI
  have htL_bd : tL ≤ (cS * 12 ^ kS + 2) * N ^ K := by
    have h12 : 2 * N + 10 ≤ 12 * N := by omega
    have hsb : stepBound ≤ (cS * 12 ^ kS + 2) * N ^ kS := by
      have hp1 : cS * (2 * N + 10) ^ kS ≤ cS * 12 ^ kS * N ^ kS := by
        calc cS * (2 * N + 10) ^ kS ≤ cS * (12 * N) ^ kS :=
              Nat.mul_le_mul_left cS (Nat.pow_le_pow_left h12 kS)
          _ = cS * 12 ^ kS * N ^ kS := by rw [Nat.mul_pow, Nat.mul_assoc]
      have h2 : 2 ≤ 2 * N ^ kS := Nat.le_mul_of_pos_right 2 (Nat.one_le_pow kS N hN1)
      rw [Nat.add_mul]
      dsimp only [stepBound, N] at hp1 h2 ⊢; omega
    have hm1 : m + 1 ≤ N := by omega
    calc tL ≤ (m + 1) * stepBound := htL
      _ ≤ N * ((cS * 12 ^ kS + 2) * N ^ kS) := Nat.mul_le_mul hm1 hsb
      _ = (cS * 12 ^ kS + 2) * (N ^ kS * N) := by ring
      _ = (cS * 12 ^ kS + 2) * N ^ (kS + 1) := by rw [Nat.pow_succ]
      _ ≤ (cS * 12 ^ kS + 2) * N ^ K := Nat.mul_le_mul_left _ hNkS1
  have htot : tP + (tI + tL + 2) ≤ C * N ^ K := by
    have h18 : 18 ≤ 18 * N ^ K := Nat.le_mul_of_pos_right 18 hNK
    have hCeq : C * N ^ K =
        cI * 10 ^ kI * N ^ K + (cS * 12 ^ kS + 2) * N ^ K + 18 * N ^ K := by
      dsimp only [C]; ring
    omega
  exact ⟨pf, hpf_acc, (evalTransducer_spec progAuto x (C * N ^ K) pf).mpr
    ⟨tP + (tI + tL + 2), htot, cEnd, hall, hHaltEnd⟩⟩

/-- Converse (`automatable_implies_boundedAutomatable`): any unbounded clocked automator
immediately gives a size-bounded clocked automator on `pairProof x u`. -/
theorem automatable_implies_boundedAutomatable {S : ClockedEncodedCRSystem} {Dom : BWord → Prop}
    (hA : ClockedSystemAutomatableOn S Dom) :
    ClockedSystemBoundedAutomatableOn S Dom := by
  obtain ⟨prog, c, k, hAspec⟩ := hA
  have hx := core_unpackPair_fst core_id
  have hBud := core_polyBudget c k
  have hRun := core_evalTransducerBounded hBud hx prog
  obtain ⟨⟨progB, cB, kB, hBspec⟩⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hRun
  refine ⟨progB, cB * 3 ^ kB, kB, fun x pfOpt u hDom hlen hacc => ?_⟩
  obtain ⟨pf, hpf_acc, hpf_ev⟩ := hAspec x pfOpt hDom hacc
  have hbud_le : c * (x.length + pfOpt.length + 1) ^ k ≤
      c * ((pairProof x u).length + 1) ^ k + 1 := by
    have h1 : x.length + pfOpt.length + 1 ≤ (pairProof x u).length + 1 := by
      simp only [pairProof_length]; omega
    have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)
    omega
  have hev2 : evalTransducer prog x (c * ((pairProof x u).length + 1) ^ k + 1) = some pf := by
    rw [evalTransducer_spec] at hpf_ev ⊢
    obtain ⟨t, ht, fin, hex, ho⟩ := hpf_ev
    exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
  have hsp := hBspec (pairProof x u)
  have hbudLen : (List.replicate (c * ((pairProof x u).length + 1) ^ k) true).length + 1 =
      c * ((pairProof x u).length + 1) ^ k + 1 := by simp
  simp only [unpackPairProof_pairProof, hbudLen, hev2, Option.getD_some] at hsp
  have hlen_le : (pairProof x u).length + 1 ≤ 3 * (x.length + u.length + 1) := by
    simp only [pairProof_length]; omega
  have hfuel_le : cB * ((pairProof x u).length + 1) ^ kB ≤
      cB * 3 ^ kB * (x.length + u.length + 1) ^ kB := by
    calc cB * ((pairProof x u).length + 1) ^ kB
        ≤ cB * (3 * (x.length + u.length + 1)) ^ kB :=
          Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlen_le kB)
      _ = cB * 3 ^ kB * (x.length + u.length + 1) ^ kB := by rw [Nat.mul_pow, Nat.mul_assoc]
  refine ⟨pf, hpf_acc, ?_⟩
  rw [evalTransducer_spec] at hsp ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := hsp
  exact ⟨t, Nat.le_trans ht hfuel_le, fin, hex, ho⟩

/-- Exact equivalence between unbounded and size-bounded clocked automatability on any domain. -/
theorem clockedAutomatable_iff_boundedAutomatable (S : ClockedEncodedCRSystem) (Dom : BWord → Prop) :
    ClockedSystemAutomatableOn S Dom ↔ ClockedSystemBoundedAutomatableOn S Dom :=
  ⟨automatable_implies_boundedAutomatable, boundedAutomatable_implies_automatable⟩

end BoundedToUnboundedAutomatable

/-! ## Section 3: Re-Anchored `Prop 3.6`, `Cor 5.7`, `Prop 5.10`, and `Thm 8.2` -/

section ReanchoredProp36Cor57Prop510Thm82

/-- **Clocked Reflection-Formula Automator on Satisfiable CNFs (`ClockedRefAutoOnSAT`):**
Replaces the vacuous unclocked `auto` / `hAutoRef` premises of Proposition 3.6 and Theorem 8.2 with
a concrete clocked `BinaryMachine` transducer `prog` that, on every satisfiable canonical CNF
encoding `encodeFormula F.toFormula`, outputs a valid `S`-refutation of `.ref F (sFn n)` in
polynomial time `c * (|x| + 1) ^ k`, together with a polynomial-time `refMap` computing the
canonical reflection-formula word `encodeFormula (aadkRefCNF F (sFn n)).toFormula`. -/
structure ClockedRefAutoOnSAT (S : ClockedEncodedCRSystem) (sFn : Nat → Nat) where
  -- Clocked `BinaryMachine` transducer computing `Ref`-proofs for satisfiable CNFs.
  prog : BinaryMachine.Program
  -- Polynomial clock multiplier.
  c : Nat
  -- Polynomial clock degree.
  k : Nat
  -- Polynomial-time transducer computing `encodeFormula F.toFormula ↦ encodeFormula (aadkRefCNF F (sFn n)).toFormula`.
  refMap : BWord → BWord
  -- Clocked polynomial-time witness for `refMap`.
  refMap_poly : BMPolyTimeFn refMap
  -- Agreement of `refMap` on every canonical CNF encoding.
  refMap_eq : ∀ {n : Nat} (F : CNF n),
    refMap (encodeFormula F.toFormula) = encodeFormula (aadkRefCNF F (sFn n)).toFormula
  -- Completeness on satisfiable CNFs: outputs an `S`-accepted refutation of `.ref F (sFn n)` within clock.
  auto_sat : ∀ {n : Nat} (F : CNF n),
    (∃ α : Assignment n, CNF.eval F α = true) →
    ∃ pf : BWord,
      S.provesUnsat (.ref F (sFn n)) pf ∧
      evalTransducer prog (encodeFormula F.toFormula)
        (c * ((encodeFormula F.toFormula).length + 1) ^ k) = some pf

/-- **Re-Anchored Clocked Proposition 3.6 (`clocked_aadk25_prop_3_6`):**
1. If a clocked `ClockedEncodedCRSystem S` admits BOTH a `ClockedPAPDecider S sFn` AND a clocked
   `ClockedRefAutoOnSAT S sFn`, then `SATCertificate.satWord` lies in BOTH `SATCertificate.InP`
   AND `ClockedAlternationCore.InBM_P` (`P = NP`!).
2. Contrapositive anti-collapse: under `¬ SATCertificate.InP SATCertificate.satWord` (`P ≠ NP`),
   no clocked `ClockedEncodedCRSystem S` can simultaneously admit a `ClockedPAPDecider S sFn` and
   a `ClockedRefAutoOnSAT S sFn`! -/
theorem clocked_aadk25_prop_3_6 {S : ClockedEncodedCRSystem} {sFn : Nat → Nat}
    (D : ClockedPAPDecider S sFn) (A : ClockedRefAutoOnSAT S sFn) :
    SATCertificate.InP SATCertificate.satWord ∧
    PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord := by
  have hRefCore : CorePolyTimeFn A.refMap := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr A.refMap_poly
  have hx := core_binToCanonCNF
  have hBud := core_comp (core_polyBudget A.c A.k) hx
  have hCand := core_evalTransducerBounded hBud hx A.prog
  have hTag := core_pair (core_const [true]) (core_pair hx (core_comp hRefCore hx))
  have hAcc := core_runTotalBMProgBool S.verifier.total (core_pairProof_of hTag hCand)
  have hPkt := core_append hCand hx
  have hDec := core_runTotalBMProgBool D.total hPkt
  have hSatCore : CorePolyTimeFn (fun xs => [satWordBin xs]) := by
    refine (core_ite hAcc hDec (core_const [false])).of_eq fun xs => ?_
    obtain ⟨n, cnf, _, _, _, hxEq, hsatIff⟩ := binToCanonCNF_spec xs
    have hbudLen : (List.replicate (A.c * ((binToCanonCNF xs).length + 1) ^ A.k) true).length + 1 =
        A.c * ((binToCanonCNF xs).length + 1) ^ A.k + 1 := by simp
    simp only [hbudLen, List.head?_cons]
    set pf := (evalTransducer A.prog (binToCanonCNF xs)
      (A.c * ((binToCanonCNF xs).length + 1) ^ A.k + 1)).getD []
    rw [decide_eq_some_true_eq_beq', decide_eq_some_true_eq_beq']
    cases hS : S.verifier.accepts
        (pairWord [true] (pairWord (binToCanonCNF xs) (A.refMap (binToCanonCNF xs)))) pf with
    | false =>
        have hS' : (BinaryMachine.evaluate S.verifier.prog
            (pairProof (pairWord [true] (pairWord (binToCanonCNF xs) (A.refMap (binToCanonCNF xs)))) pf)
            (S.verifier.c * ((pairProof (pairWord [true] (pairWord (binToCanonCNF xs)
              (A.refMap (binToCanonCNF xs)))) pf).length + 1) ^ S.verifier.k) == some true) = false := by
          simpa [ClockedVerifierFor.accepts] using hS
        have hsf : (some false == some true) = false := rfl
        simp only [hS', hsf, Bool.false_eq_true, ↓reduceIte]
        cases hsb : satWordBin xs with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨pf0, hpf0_acc, hpf0_ev⟩ := A.auto_sat cnf (hsatIff.mp hsb)
            have hev1 : evalTransducer A.prog (encodeFormula cnf.toFormula)
                (A.c * ((encodeFormula cnf.toFormula).length + 1) ^ A.k + 1) = some pf0 := by
              rw [evalTransducer_spec] at hpf0_ev ⊢
              obtain ⟨t, ht, fin, hex, ho⟩ := hpf0_ev
              exact ⟨t, Nat.le_succ_of_le ht, fin, hex, ho⟩
            have hpf_eq : pf = pf0 := by
              dsimp only [pf]; rw [hxEq, hev1]; rfl
            rw [hpf_eq, hxEq, A.refMap_eq cnf] at hS
            have hacc0 : S.verifier.accepts
                (pairWord [true] (pairWord (encodeFormula cnf.toFormula)
                  (encodeFormula (aadkRefCNF cnf (sFn n)).toFormula))) pf0 = true := hpf0_acc
            rw [hacc0] at hS; cases hS
    | true =>
        have hS' : (BinaryMachine.evaluate S.verifier.prog
            (pairProof (pairWord [true] (pairWord (binToCanonCNF xs) (A.refMap (binToCanonCNF xs)))) pf)
            (S.verifier.c * ((pairProof (pairWord [true] (pairWord (binToCanonCNF xs)
              (A.refMap (binToCanonCNF xs)))) pf).length + 1) ^ S.verifier.k) == some true) = true := by
          simpa [ClockedVerifierFor.accepts] using hS
        simp only [hS', beq_self_eq_true, ↓reduceIte]
        rw [hxEq, A.refMap_eq cnf] at hS
        have hDsp := D.spec cnf pf (sFn n) (Nat.le_refl _) hS
        dsimp only [papPacket, papPacketWord] at hDsp
        rw [hxEq, hDsp]
        have hsatEq : FiniteSearch.sat cnf.toFormula = satWordBin xs := by
          apply Bool.eq_iff_iff.mpr
          rw [FiniteSearch.sat_iff_satisfiable, hsatIff]
          constructor
          · rintro ⟨α, hα⟩; exact ⟨α, (CNF.eval_toFormula cnf α).symm.trans hα⟩
          · rintro ⟨α, hα⟩; exact ⟨α, (CNF.eval_toFormula cnf α).trans hα⟩
        rw [hsatEq]
        cases satWordBin xs <;> rfl
  exact inP_satWordBin_to_both (corePolyTimeFn_bool_to_inP hSatCore)

/-- Complexity-theoretic anti-collapse for re-anchored Proposition 3.6: under `P ≠ NP`, no
clocked proof system `S` simultaneously admits a `ClockedPAPDecider` and a `ClockedRefAutoOnSAT`. -/
theorem clocked_aadk25_prop_3_6_anti_collapse {S : ClockedEncodedCRSystem} {sFn : Nat → Nat}
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord) :
    ¬ (Nonempty (ClockedPAPDecider S sFn) ∧ Nonempty (ClockedRefAutoOnSAT S sFn)) := by
  rintro ⟨⟨D⟩, ⟨A⟩⟩
  exact hPneNP (clocked_aadk25_prop_3_6 D A).1

/-- **Re-Anchored Clocked Corollary 5.7 (`clocked_aadk25_corollary_5_7`):**
If `EF` admits a clocked agnostic Resolution lower-bound proof generator
`G : ClockedAgnosticResLowerBoundGen EF sFn`, `S.PSimulates EF` (clocked `BMPolyTimeFn` translator),
and `S` admits a `ClockedPAPDecider S sFn`, then `SATCertificate.satWord` lies in BOTH
`SATCertificate.InP` AND `ClockedAlternationCore.InBM_P` (`P = NP`!). -/
theorem clocked_aadk25_corollary_5_7 {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat}
    (G : ClockedAgnosticResLowerBoundGen EF sFn) (hPSim : S.PSimulates EF)
    (D : ClockedPAPDecider S sFn) :
    SATCertificate.InP SATCertificate.satWord ∧
    PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord := by
  obtain ⟨fTrans, hfBM, hfCorr⟩ := hPSim
  have hfCore : CorePolyTimeFn fTrans := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hfBM
  have hTgtCore : CorePolyTimeFn G.genTarget := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.genTarget_poly
  have hRefCore : CorePolyTimeFn G.genTargetRef := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.genTargetRef_poly
  have hPrfCore : CorePolyTimeFn G.genProof := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.genProof_poly
  have hx := core_binToCanonCNF
  have hy := core_comp hTgtCore hx
  have hyRef := core_comp hRefCore hx
  have hpfEF := core_comp hPrfCore hx
  have hTag := core_pair (core_const [true]) (core_pair hy hyRef)
  have hpfS := core_comp hfCore (core_pairProof_of hTag hpfEF)
  have hPkt := core_append hpfS hy
  have hDec := core_runTotalBMProgBool D.total hPkt
  have hSatCore : CorePolyTimeFn (fun xs => [satWordBin xs]) := by
    refine hDec.of_eq fun xs => ?_
    obtain ⟨n, cnf, _, _, _, hxEq, hsatIff⟩ := binToCanonCNF_spec xs
    have haccEF : EF.provesUnsat (.ref (G.target cnf) (sFn (G.targetVars n cnf.length)))
        (G.genProof (encodeFormula cnf.toFormula)) := G.genProof_valid cnf
    have haccS : S.provesUnsat (.ref (G.target cnf) (sFn (G.targetVars n cnf.length)))
        (fTrans (pairProof (taggedEnc (.ref (G.target cnf) (sFn (G.targetVars n cnf.length))))
          (G.genProof (encodeFormula cnf.toFormula)))) :=
      hfCorr _ _ haccEF
    have hDsp := D.spec (G.target cnf) _ (sFn (G.targetVars n cnf.length)) (Nat.le_refl _) haccS
    dsimp only [papPacket, papPacketWord, taggedEnc] at hDsp
    rw [hxEq, G.genTarget_eq cnf, G.genTargetRef_eq cnf, hDsp]
    have hsatEq : FiniteSearch.sat (G.target cnf).toFormula = satWordBin xs := by
      apply Bool.eq_iff_iff.mpr
      rw [FiniteSearch.sat_iff_satisfiable, hsatIff, G.equisat cnf]
      constructor
      · rintro ⟨β, hβ⟩; exact ⟨β, (CNF.eval_toFormula _ β).symm.trans hβ⟩
      · rintro ⟨β, hβ⟩; exact ⟨β, (CNF.eval_toFormula _ β).trans hβ⟩
    rw [hsatEq]
    cases satWordBin xs <;> rfl
  exact inP_satWordBin_to_both (corePolyTimeFn_bool_to_inP hSatCore)

/-- Complexity-theoretic anti-collapse for re-anchored Corollary 5.7: under `P ≠ NP`, no system
`p`-simulating an `EF` with a clocked agnostic lower-bound generator can admit a `ClockedPAPDecider`. -/
theorem clocked_aadk25_corollary_5_7_anti_collapse {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat}
    (hPneNP : ¬ SATCertificate.InP SATCertificate.satWord)
    (G : ClockedAgnosticResLowerBoundGen EF sFn) (hPSim : S.PSimulates EF) :
    ¬ Nonempty (ClockedPAPDecider S sFn) :=
  fun ⟨D⟩ => hPneNP (clocked_aadk25_corollary_5_7 G hPSim D).1

/-- **Re-Anchored Clocked Proposition 5.10 (`clocked_aadk25_prop_5_10`):**
Repairs all three parts of Proposition 5.10 without any vacuity:
1. **(Part 1 — `0`-step `Q★` PAP Decider):** For every `CookReckhowVerifier Q` and threshold `sFn`,
   `clockedQStarCRSystem Q` admits a `k = 0` (`O(1)`-time, `0`-step on valid packets)
   `ClockedPAPDecider (clockedQStarCRSystem Q) sFn`.
2. **(Part 2 — `PolyBounded` Preservation):** Whenever `PolyBoundedProofs Q` (`NP = coNP`),
   `clockedQStarCRSystem Q` is simultaneously `PolyBounded`.
3. **(Part 3 — Genuine `coNP ⊆ NP` Using BOTH `S.Simulates EF` AND `ClockedPAPDecider S sFn`):**
   Given a clocked `ClockedAgnosticResLowerBoundGen EF sFn`, `S.Simulates EF`, AND a
   `ClockedPAPDecider S sFn`, constructs a genuine polynomially bounded `ClockedVerifierFor
   coSatWordBin` whose soundness critically relies on `D : ClockedPAPDecider S sFn` (rejecting all
   satisfiable formulas) and whose completeness critically relies on `S.Simulates EF` (polynomial
   `S`-proofs of `.ref (G.target cnf)`), proving **`ClockedAlternationCore.InBM_NP coSatWordBin`
   AND `SATCertificate.InNP OptimalProofSystems.coSatWord`** (`coNP ⊆ NP`)!
4. **(Part 3b — `P = NP` Under `p`-Simulation):** Upgrading `S.Simulates EF` to `S.PSimulates EF`
   yields `SATCertificate.InP SATCertificate.satWord ∧ ClockedAlternationCore.InBM_P satWord`. -/
theorem clocked_aadk25_prop_5_10 :
    -- (1) Constructive `k = 0` `ClockedPAPDecider` for `clockedQStarCRSystem Q`:
    (∀ (Q : CookReckhowVerifier) (sFn : Nat → Nat),
      ∃ D : ClockedPAPDecider (clockedQStarCRSystem Q) sFn, D.k = 0) ∧
    -- (2) `PolyBounded` preservation for `clockedQStarCRSystem Q`:
    (∀ Q : CookReckhowVerifier, PolyBoundedProofs Q → (clockedQStarCRSystem Q).PolyBounded) ∧
    -- (3) Genuine `coNP ⊆ NP` using BOTH `S.Simulates EF` and `ClockedPAPDecider S sFn`:
    (∀ {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
      ClockedAgnosticResLowerBoundGen EF sFn → S.Simulates EF → ClockedPAPDecider S sFn →
      PNP.ClockedAlternationCore.InBM_NP coSatWordBin ∧
      SATCertificate.InNP OptimalProofSystems.coSatWord) ∧
    -- (4) Genuine `P = NP` under `S.PSimulates EF` + `ClockedPAPDecider S sFn`:
    (∀ {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
      ClockedAgnosticResLowerBoundGen EF sFn → S.PSimulates EF → ClockedPAPDecider S sFn →
      SATCertificate.InP SATCertificate.satWord ∧
      PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord) := by
  refine ⟨fun Q sFn => ⟨clockedQStarPAPDecider Q sFn, rfl⟩,
    fun _ hQ => clockedQStarCRSystem_polyBounded_of_polyBounded hQ,
    ?_,
    fun G hPSim D => clocked_aadk25_corollary_5_7 G hPSim D⟩
  intro EF S sFn G hSim D
  -- Build a genuine `ClockedVerifierFor coSatWordBin` from `G`, `hSim`, and `D`.
  let verPred : BWord → Bool := fun pkt =>
    match unpackPairProof pkt with
    | none => false
    | some (xs, pf) =>
        let x := binToCanonCNF xs
        let y := G.genTarget x
        let yRef := G.genTargetRef x
        S.verifier.accepts (pairWord [true] (pairWord y yRef)) pf &&
          (BinaryMachine.evaluate D.prog (pf ++ y) (D.c * ((pf ++ y).length + 1) ^ D.k) == some false)
  have hVerCore : CorePolyTimeFn (fun pkt => [verPred pkt]) := by
    have hTgtCore : CorePolyTimeFn G.genTarget := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.genTarget_poly
    have hRefCore : CorePolyTimeFn G.genTargetRef := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr G.genTargetRef_poly
    have hxs := core_unpackPair_fst core_id
    have hpf := core_unpackPair_snd core_id
    have hok := core_unpackPair_ok core_id
    have hx := core_comp core_binToCanonCNF hxs
    have hy := core_comp hTgtCore hx
    have hyRef := core_comp hRefCore hx
    have hTag := core_pair (core_const [true]) (core_pair hy hyRef)
    have hSacc := core_runTotalBMProgBool S.verifier.total (core_pairProof_of hTag hpf)
    have hPkt := core_append hpf hy
    have hD := core_runTotalBMProgBool D.total hPkt
    have hDfalse := core_ite hD (core_const [false]) (core_const [true])
    have hBoth := core_ite hSacc hDfalse (core_const [false])
    refine (core_ite hok hBoth (core_const [false])).of_eq fun pkt => ?_
    dsimp only [verPred]
    rcases hu : unpackPairProof pkt with _ | ⟨xs, pf⟩
    · simp
    · have hsf : (some false == some true) = false := rfl
      simp only [Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte,
        ClockedVerifierFor.accepts, pairProof_length]
      rw [decide_eq_some_true_eq_beq', decide_eq_some_true_eq_beq']
      cases hS : (BinaryMachine.evaluate S.verifier.prog
          (pairProof (pairWord [true] (pairWord (G.genTarget (binToCanonCNF xs))
            (G.genTargetRef (binToCanonCNF xs)))) pf)
          (S.verifier.c * (2 * (pairWord [true] (pairWord (G.genTarget (binToCanonCNF xs))
            (G.genTargetRef (binToCanonCNF xs)))).length + pf.length + 1 + 1) ^ S.verifier.k) ==
          some true) with
      | false => simp [hsf]
      | true =>
          simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]
          obtain ⟨b, hb⟩ := D.total (pf ++ G.genTarget (binToCanonCNF xs))
          rw [hb]
          cases b <;> simp [hsf]
  obtain ⟨pV, cV, kV, hpV⟩ := corePolyTimeFn_bool_to_inP hVerCore
  let Vco : ClockedVerifierFor coSatWordBin :=
    { prog := pV
      c := cV
      k := kV
      total := fun w => ⟨verPred w, hpV w⟩
      sound := fun xs pf hev => by
        rw [hpV (pairProof xs pf)] at hev
        injection hev with ht
        dsimp only [verPred] at ht
        rw [unpackPairProof_pairProof] at ht
        dsimp only at ht
        rw [Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨n, cnf, _, _, _, hxEq, hsatIff⟩ := binToCanonCNF_spec xs
        rw [hxEq, G.genTarget_eq cnf, G.genTargetRef_eq cnf] at ht
        have hSacc : S.provesUnsat (.ref (G.target cnf) (sFn (G.targetVars n cnf.length))) pf := ht.1
        have hDsp := D.spec (G.target cnf) pf (sFn (G.targetVars n cnf.length)) (Nat.le_refl _) hSacc
        dsimp only [papPacket, papPacketWord] at hDsp
        rw [hDsp] at ht
        injection ht.2 with hsatF
        rw [coSatWordBin_eq_true_iff]
        cases hsb : satWordBin xs with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨β, hβ⟩ := (G.equisat cnf).mp (hsatIff.mp hsb)
            have hst : FiniteSearch.sat (G.target cnf).toFormula = true :=
              (FiniteSearch.sat_iff_satisfiable _).mpr ⟨β, (CNF.eval_toFormula _ β).trans hβ⟩
            rw [hst] at hsatF
            cases hsatF
      complete := fun xs hco => by
        obtain ⟨n, cnf, _, _, _, hxEq, hsatIff⟩ := binToCanonCNF_spec xs
        obtain ⟨cS, kS, hSimBd⟩ := hSim
        have haccEF := G.genProof_valid cnf
        obtain ⟨pfS, _, hpfS_acc⟩ := hSimBd _ _ haccEF
        refine ⟨pfS, ?_⟩
        rw [hpV (pairProof xs pfS)]
        congr 1
        dsimp only [verPred]
        rw [unpackPairProof_pairProof]
        dsimp only
        rw [hxEq, G.genTarget_eq cnf, G.genTargetRef_eq cnf]
        have hDsp := D.spec (G.target cnf) pfS (sFn (G.targetVars n cnf.length)) (Nat.le_refl _) hpfS_acc
        dsimp only [papPacket, papPacketWord] at hDsp
        have hsatF : FiniteSearch.sat (G.target cnf).toFormula = false := by
          cases hf : FiniteSearch.sat (G.target cnf).toFormula with
          | false => rfl
          | true =>
              exfalso
              obtain ⟨β, hβ⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hf
              have hsb : satWordBin xs = true :=
                hsatIff.mpr ((G.equisat cnf).mpr ⟨β, (CNF.eval_toFormula _ β).symm.trans hβ⟩)
              rw [coSatWordBin_eq_true_iff, hsb] at hco
              cases hco
        have hSacc' : S.verifier.accepts
            (pairWord [true] (pairWord (encodeFormula (G.target cnf).toFormula)
              (encodeFormula (aadkRefCNF (G.target cnf) (sFn (G.targetVars n cnf.length))).toFormula)))
            pfS = true := hpfS_acc
        rw [hSacc', hDsp, hsatF]
        rfl }
  -- Prove `PolyBoundedFor Vco` using `hSim` and the polynomial output lengths of `binToCanonCNF`,
  -- `G.genTarget`, `G.genTargetRef`, and `G.genProof`!
  have hPolyVco : PolyBoundedFor Vco := by
    obtain ⟨cS, kS, hSimBd⟩ := hSim
    obtain ⟨Cx, Dx, hCx⟩ := core_out_len_bound core_binToCanonCNF
    obtain ⟨Ct, Dt, hCt⟩ := bmPolyTimeFn_output_length_bound G.genTarget_poly
    obtain ⟨Cr, Dr, hCr⟩ := bmPolyTimeFn_output_length_bound G.genTargetRef_poly
    obtain ⟨Cp, Dp, hCp⟩ := bmPolyTimeFn_output_length_bound G.genProof_poly
    let D0 := max (max Dt Dr) Dp
    let C0 := (2 * (Ct + 1) + (Cr + 1) + (Cp + 1) + 10) * (Cx + 1) ^ D0
    let K0 := Dx * D0
    refine ⟨cS * (C0 + 1) ^ kS, K0 * kS, fun xs hco => ?_⟩
    obtain ⟨n, cnf, _, _, _, hxEq, hsatIff⟩ := binToCanonCNF_spec xs
    have haccEF := G.genProof_valid cnf
    obtain ⟨pfS, hpfS_len, hpfS_acc⟩ := hSimBd _ _ haccEF
    refine ⟨pfS, ?_, ?_⟩
    · -- Bound `(taggedEnc ...).length + (G.genProof ...).length + 1 ≤ (C0 + 1) * (xs.length + 1) ^ K0`.
      set x := binToCanonCNF xs
      have hxs1 : 1 ≤ xs.length + 1 := Nat.succ_pos _
      have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
      have hx_bd : x.length + 1 ≤ (Cx + 1) * (xs.length + 1) ^ Dx := by
        have h1 : x.length ≤ Cx * (xs.length + 1) ^ Dx := hCx xs
        have h2 : 1 ≤ (xs.length + 1) ^ Dx := Nat.one_le_pow Dx _ hxs1
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hpowD0 : (x.length + 1) ^ D0 ≤ (Cx + 1) ^ D0 * (xs.length + 1) ^ K0 := by
        calc (x.length + 1) ^ D0
            ≤ ((Cx + 1) * (xs.length + 1) ^ Dx) ^ D0 := Nat.pow_le_pow_left hx_bd D0
          _ = (Cx + 1) ^ D0 * ((xs.length + 1) ^ Dx) ^ D0 := Nat.mul_pow _ _ D0
          _ = (Cx + 1) ^ D0 * (xs.length + 1) ^ K0 := by rw [← Nat.pow_mul]
      have hy_bd : (G.genTarget x).length ≤ Ct * (x.length + 1) ^ D0 :=
        le_trans (hCt x) (Nat.mul_le_mul_left Ct (Nat.pow_le_pow_right hx1
          (le_trans (le_max_left Dt Dr) (le_max_left _ Dp))))
      have hyr_bd : (G.genTargetRef x).length ≤ Cr * (x.length + 1) ^ D0 :=
        le_trans (hCr x) (Nat.mul_le_mul_left Cr (Nat.pow_le_pow_right hx1
          (le_trans (le_max_right Dt Dr) (le_max_left _ Dp))))
      have hpf_bd : (G.genProof x).length ≤ Cp * (x.length + 1) ^ D0 :=
        le_trans (hCp x) (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right hx1 (le_max_right _ Dp)))
      have h1D0 : 1 ≤ (x.length + 1) ^ D0 := Nat.one_le_pow D0 _ hx1
      have hsum_x : (taggedEnc (.ref (G.target cnf) (sFn (G.targetVars n cnf.length)))).length +
          (G.genProof (encodeFormula cnf.toFormula)).length + 1 ≤
          (2 * (Ct + 1) + (Cr + 1) + (Cp + 1) + 10) * (x.length + 1) ^ D0 := by
        dsimp only [taggedEnc]
        rw [pairWord_length, pairWord_length, ← G.genTarget_eq cnf, ← G.genTargetRef_eq cnf, ← hxEq]
        have hlen1 : ([true] : BWord).length = 1 := rfl
        rw [hlen1]
        have hexp : (2 * (Ct + 1) + (Cr + 1) + (Cp + 1) + 10) * (x.length + 1) ^ D0 =
            2 * (Ct * (x.length + 1) ^ D0) + Cr * (x.length + 1) ^ D0 +
            Cp * (x.length + 1) ^ D0 + 14 * (x.length + 1) ^ D0 := by ring
        omega
      have hsum_xs : (taggedEnc (.ref (G.target cnf) (sFn (G.targetVars n cnf.length)))).length +
          (G.genProof (encodeFormula cnf.toFormula)).length + 1 ≤
          (C0 + 1) * (xs.length + 1) ^ K0 := by
        calc _ ≤ (2 * (Ct + 1) + (Cr + 1) + (Cp + 1) + 10) * (x.length + 1) ^ D0 := hsum_x
          _ ≤ (2 * (Ct + 1) + (Cr + 1) + (Cp + 1) + 10) *
                ((Cx + 1) ^ D0 * (xs.length + 1) ^ K0) := Nat.mul_le_mul_left _ hpowD0
          _ = C0 * (xs.length + 1) ^ K0 := by dsimp only [C0]; ring
          _ ≤ (C0 + 1) * (xs.length + 1) ^ K0 := Nat.mul_le_mul_right _ (Nat.le_succ C0)
      calc pfS.length
          ≤ cS * ((taggedEnc (.ref (G.target cnf) (sFn (G.targetVars n cnf.length)))).length +
              (G.genProof (encodeFormula cnf.toFormula)).length + 1) ^ kS := hpfS_len
        _ ≤ cS * ((C0 + 1) * (xs.length + 1) ^ K0) ^ kS :=
            Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hsum_xs kS)
        _ = cS * (C0 + 1) ^ kS * (xs.length + 1) ^ (K0 * kS) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
    · rw [ClockedVerifierFor.accepts_eq_true_iff]
      dsimp only [Vco]
      rw [hpV (pairProof xs pfS)]
      congr 1
      dsimp only [verPred]
      rw [unpackPairProof_pairProof]
      dsimp only
      rw [hxEq, G.genTarget_eq cnf, G.genTargetRef_eq cnf]
      have hDsp := D.spec (G.target cnf) pfS (sFn (G.targetVars n cnf.length)) (Nat.le_refl _) hpfS_acc
      dsimp only [papPacket, papPacketWord] at hDsp
      have hsatF : FiniteSearch.sat (G.target cnf).toFormula = false := by
        cases hf : FiniteSearch.sat (G.target cnf).toFormula with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨β, hβ⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hf
            have hsb : satWordBin xs = true :=
              hsatIff.mpr ((G.equisat cnf).mpr ⟨β, (CNF.eval_toFormula _ β).symm.trans hβ⟩)
            rw [coSatWordBin_eq_true_iff, hsb] at hco
            cases hco
      have hSacc' : S.verifier.accepts
          (pairWord [true] (pairWord (encodeFormula (G.target cnf).toFormula)
            (encodeFormula (aadkRefCNF (G.target cnf) (sFn (G.targetVars n cnf.length))).toFormula)))
          pfS = true := hpfS_acc
      rw [hSacc', hDsp, hsatF]
      rfl
  obtain ⟨hBM_NP, hNP_bin⟩ := clockedVerifier_polyBounded_implies_inBM_NP Vco hPolyVco
  exact ⟨hBM_NP, OptimalProofSystems.inNP_of_polyTimeReduces polyTimeReduces_coSatWord_coSatWordBin hNP_bin⟩

/-- **Re-Anchored Clocked Theorem 8.2 (`clocked_aadk25_theorem_8_2`):**
If `EF` admits BOTH a clocked `ClockedEFExtractionWitness EF` AND a clocked
`ClockedRefAutoOnSAT EF W.sFn`, then:
1. There exists a clocked `BMPolyTimeFn` search solver `solver : BWord → BWord` that on EVERY
   raw binary word `xs` (with canonical CNF `binToCanonCNF xs = encodeFormula cnf.toFormula`)
   outputs `true :: bits` encoding a verified satisfying assignment of `cnf` whenever `cnf` is
   satisfiable, and `[false]` whenever `cnf` is unsatisfiable;
2. `SATCertificate.satWord` lies in BOTH `SATCertificate.InP` AND `ClockedAlternationCore.InBM_P`! -/
theorem clocked_aadk25_theorem_8_2 {EF : ClockedEncodedCRSystem}
    (W : ClockedEFExtractionWitness EF) (A : ClockedRefAutoOnSAT EF W.sFn) :
    (∃ solver : BWord → BWord, BMPolyTimeFn solver ∧
      ∀ (xs : BWord) {n : Nat} (cnf : CNF n),
        binToCanonCNF xs = encodeFormula cnf.toFormula →
        ((∃ α : Assignment n, CNF.eval cnf α = true) →
          ∃ bits : BWord, solver xs = true :: bits ∧ bits.length = n ∧
            CNF.eval cnf (fun i => bits.getD i.val false) = true) ∧
        (CNF.Unsatisfiable cnf → solver xs = [false])) ∧
    SATCertificate.InP SATCertificate.satWord ∧
    PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord := by
  have hRefCore : CorePolyTimeFn A.refMap := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr A.refMap_poly
  have hx := core_binToCanonCNF
  have hBudA := core_comp (core_polyBudget A.c A.k) hx
  have hCand := core_evalTransducerBounded hBudA hx A.prog
  have hTag := core_pair (core_const [true]) (core_pair hx (core_comp hRefCore hx))
  have hAcc := core_runTotalBMProgBool EF.verifier.total (core_pairProof_of hTag hCand)
  have hPkt := core_append hCand hx
  have hBudW := core_comp (core_polyBudget W.c W.k) hPkt
  have hOut := core_evalTransducerBounded hBudW hPkt W.prog
  let solver : BWord → BWord := fun xs =>
    let x := binToCanonCNF xs
    let pf := (evalTransducer A.prog x (A.c * (x.length + 1) ^ A.k + 1)).getD []
    if EF.verifier.accepts (pairWord [true] (pairWord x (A.refMap x))) pf then
      (evalTransducer W.prog (pf ++ x) (W.c * ((pf ++ x).length + 1) ^ W.k + 1)).getD []
    else
      [false]
  have hSolverCore : CorePolyTimeFn solver := by
    refine (core_ite hAcc hOut (core_const [false])).of_eq fun xs => ?_
    dsimp only [solver, ClockedVerifierFor.accepts]
    have hbA : (List.replicate (A.c * ((binToCanonCNF xs).length + 1) ^ A.k) true).length + 1 =
        A.c * ((binToCanonCNF xs).length + 1) ^ A.k + 1 := by simp
    have hbW : ∀ w : BWord, (List.replicate (W.c * (w.length + 1) ^ W.k) true).length + 1 =
        W.c * (w.length + 1) ^ W.k + 1 := fun _ => by simp
    simp only [hbA, hbW, List.head?_cons, pairProof_length]
    rw [decide_eq_some_true_eq_beq']
    cases (BinaryMachine.evaluate EF.verifier.prog
      (pairProof (pairWord [true] (pairWord (binToCanonCNF xs) (A.refMap (binToCanonCNF xs))))
        ((evalTransducer A.prog (binToCanonCNF xs)
          (A.c * ((binToCanonCNF xs).length + 1) ^ A.k + 1)).getD []))
      (EF.verifier.c * (2 * (pairWord [true] (pairWord (binToCanonCNF xs)
        (A.refMap (binToCanonCNF xs)))).length +
        ((evalTransducer A.prog (binToCanonCNF xs)
          (A.c * ((binToCanonCNF xs).length + 1) ^ A.k + 1)).getD []).length + 1 + 1) ^
        EF.verifier.k) == some true) <;> simp
  have hSolverSpec : ∀ (xs : BWord) {n : Nat} (cnf : CNF n),
      binToCanonCNF xs = encodeFormula cnf.toFormula →
      ((∃ α : Assignment n, CNF.eval cnf α = true) →
        ∃ bits : BWord, solver xs = true :: bits ∧ bits.length = n ∧
          CNF.eval cnf (fun i => bits.getD i.val false) = true) ∧
      (CNF.Unsatisfiable cnf → solver xs = [false]) := by
    intro xs n cnf hxEq
    set pf := (evalTransducer A.prog (binToCanonCNF xs)
      (A.c * ((binToCanonCNF xs).length + 1) ^ A.k + 1)).getD []
    constructor
    · intro hsat
      obtain ⟨pf0, hpf0_acc, hpf0_ev⟩ := A.auto_sat cnf hsat
      have hev1 : evalTransducer A.prog (encodeFormula cnf.toFormula)
          (A.c * ((encodeFormula cnf.toFormula).length + 1) ^ A.k + 1) = some pf0 := by
        rw [evalTransducer_spec] at hpf0_ev ⊢
        obtain ⟨t, ht, fin, hex, ho⟩ := hpf0_ev
        exact ⟨t, Nat.le_succ_of_le ht, fin, hex, ho⟩
      have hpf_eq : pf = pf0 := by dsimp only [pf]; rw [hxEq, hev1]; rfl
      obtain ⟨out, hout_ev, hout_sat, _⟩ := W.extract_spec cnf pf0 hpf0_acc
      have hout_ev1 : evalTransducer W.prog (pf0 ++ encodeFormula cnf.toFormula)
          (W.c * ((pf0 ++ encodeFormula cnf.toFormula).length + 1) ^ W.k + 1) = some out := by
        dsimp only [papPacket, papPacketWord] at hout_ev
        rw [evalTransducer_spec] at hout_ev ⊢
        obtain ⟨t, ht, fin, hex, ho⟩ := hout_ev
        exact ⟨t, Nat.le_succ_of_le ht, fin, hex, ho⟩
      have hsol : solver xs = out := by
        dsimp only [solver]
        change (if EF.verifier.accepts
            (pairWord [true] (pairWord (binToCanonCNF xs) (A.refMap (binToCanonCNF xs)))) pf = true
          then (evalTransducer W.prog (pf ++ binToCanonCNF xs)
            (W.c * ((pf ++ binToCanonCNF xs).length + 1) ^ W.k + 1)).getD []
          else [false]) = out
        rw [hpf_eq, hxEq, A.refMap_eq cnf]
        have hacc0 : EF.verifier.accepts
            (pairWord [true] (pairWord (encodeFormula cnf.toFormula)
              (encodeFormula (aadkRefCNF cnf (W.sFn n)).toFormula))) pf0 = true := hpf0_acc
        simp only [hacc0, ↓reduceIte, hout_ev1, Option.getD_some]
      obtain ⟨bits, hbits_eq, hbits_len, hbits_eval⟩ := hout_sat hsat
      exact ⟨bits, hsol.trans hbits_eq, hbits_len, hbits_eval⟩
    · intro hunsat
      dsimp only [solver]
      change (if EF.verifier.accepts
          (pairWord [true] (pairWord (binToCanonCNF xs) (A.refMap (binToCanonCNF xs)))) pf = true
        then (evalTransducer W.prog (pf ++ binToCanonCNF xs)
          (W.c * ((pf ++ binToCanonCNF xs).length + 1) ^ W.k + 1)).getD []
        else [false]) = [false]
      rw [hxEq, A.refMap_eq cnf]
      cases hacc : EF.verifier.accepts
          (pairWord [true] (pairWord (encodeFormula cnf.toFormula)
            (encodeFormula (aadkRefCNF cnf (W.sFn n)).toFormula))) pf with
      | false => rfl
      | true =>
          simp only [↓reduceIte]
          obtain ⟨out, hout_ev, _, hout_unsat⟩ := W.extract_spec cnf pf hacc
          have hout_ev1 : evalTransducer W.prog (pf ++ encodeFormula cnf.toFormula)
              (W.c * ((pf ++ encodeFormula cnf.toFormula).length + 1) ^ W.k + 1) = some out := by
            dsimp only [papPacket, papPacketWord] at hout_ev
            rw [evalTransducer_spec] at hout_ev ⊢
            obtain ⟨t, ht, fin, hex, ho⟩ := hout_ev
            exact ⟨t, Nat.le_succ_of_le ht, fin, hex, ho⟩
          rw [hout_ev1, Option.getD_some]
          exact hout_unsat hunsat
  -- Head bit of `solver xs` decides `satWordBin xs` in `CorePolyTimeFn`!
  have hSatCore : CorePolyTimeFn (fun xs => [satWordBin xs]) := by
    refine (core_headBit_bool_of hSolverCore).of_eq fun xs => ?_
    obtain ⟨n, cnf, _, _, _, hxEq, hsatIff⟩ := binToCanonCNF_spec xs
    obtain ⟨hSatCase, hUnsatCase⟩ := hSolverSpec xs cnf hxEq
    cases hsb : satWordBin xs with
    | true =>
        obtain ⟨bits, hsol, _, _⟩ := hSatCase (hsatIff.mp hsb)
        rw [hsol]
    | false =>
        have hunsat : CNF.Unsatisfiable cnf := fun α => by
          cases he : CNF.eval cnf α with
          | false => rfl
          | true =>
              have ht := hsatIff.mpr ⟨α, he⟩
              rw [hsb] at ht; cases ht
        rw [hUnsatCase hunsat]
  obtain ⟨hP, hBMP⟩ := inP_satWordBin_to_both (corePolyTimeFn_bool_to_inP hSatCore)
  exact ⟨⟨solver, (corePolyTimeFn_iff_bmPolyTimeFn _).mp hSolverCore, hSolverSpec⟩, hP, hBMP⟩

end ReanchoredProp36Cor57Prop510Thm82

/-! ## Section 4: Re-Anchored `Thm 9.8`, `Thm 9.9`, `Thm 9.10`, and `Cor 9.11` -/

section ReanchoredThm98ToCor911

/-- **Clocked Reasonably Strong Proof System (`ClockedReasonablyStrongSystem`):**
Replaces the unclocked `ReasonablyStrongSystem` proof-translation interface with explicit clocked
`BMPolyTimeFn` maps grounding Theorem 9.8, Theorem 9.9, Theorem 9.10, and Corollary 9.11:
- `nestedRefMap : BWord → BWord` (`BMPolyTimeFn`) sending every formula word `x` into
  `IsRefFormulaWord` while preserving satisfiability (`coSatWord (nestedRefMap x) = coSatWord x`);
- forward proof-size preservation (`∃ pfN, |pfN| ≤ cFwd * (|x| + |pf| + 1) ^ kFwd`);
- clocked `BMPolyTimeFn` backward proof translator `backTrans` mapping `pairProof x pfN` to a
  valid `S`-refutation of `pairWord [false] x` (eliminating `p := pOpt` completely!). -/
structure ClockedReasonablyStrongSystem (S : ClockedEncodedCRSystem) where
  -- Polynomial-time map sending any formula word `x` to an equisatisfiable `Ref` formula word.
  nestedRefMap : BWord → BWord
  -- Clocked polynomial-time witness for `nestedRefMap`.
  nestedRefMap_poly : BMPolyTimeFn nestedRefMap
  -- Range guarantee: `nestedRefMap x` lies in `IsRefFormulaWord`.
  nestedRefMap_isRef : ∀ x : BWord, IsRefFormulaWord (nestedRefMap x)
  -- Equisatisfiability preservation: `coSatWord (nestedRefMap x) = coSatWord x`.
  nestedRefMap_coSat : ∀ x : BWord, coSatWord (nestedRefMap x) = coSatWord x
  -- Forward proof-size multiplier.
  cFwd : Nat
  -- Forward proof-size exponent.
  kFwd : Nat
  -- Forward `S`-proof existence with polynomial size overhead.
  forward_proof : ∀ x pf : BWord,
    S.verifier.accepts (pairWord [false] x) pf = true →
    ∃ pfN : BWord,
      pfN.length ≤ cFwd * (x.length + pf.length + 1) ^ kFwd ∧
      S.verifier.accepts (pairWord [false] (nestedRefMap x)) pfN = true
  -- Clocked polynomial-time backward proof translator `pairProof x pfN ↦ pfX`.
  backTrans : BWord → BWord
  -- Clocked polynomial-time witness for `backTrans`.
  backTrans_poly : BMPolyTimeFn backTrans
  -- Soundness of backward proof translation: valid `S`-refutation of `nestedRefMap x` yields a
  -- valid `S`-refutation of `x` (without inspecting `pfOpt`!).
  backTrans_sound : ∀ x pfN : BWord,
    S.verifier.accepts (pairWord [false] (nestedRefMap x)) pfN = true →
    S.verifier.accepts (pairWord [false] x) (backTrans (pairProof x pfN)) = true

/-- **Re-Anchored Clocked Theorem 9.8 (`clocked_aadk25_theorem_9_8`):**
For ANY `ClockedReasonablyStrongSystem S`, genuine **unbounded** clocked automatability on ALL
formula words is equivalent to clocked automatability restricted to `Ref` formulas:
`ClockedSystemAutomatableOn S AllFormulaWords ↔ ClockedSystemAutomatableOn S IsRefFormulaWord`! -/
theorem clocked_aadk25_theorem_9_8 {S : ClockedEncodedCRSystem}
    (hS : ClockedReasonablyStrongSystem S) :
    ClockedSystemAutomatableOn S AllFormulaWords ↔
    ClockedSystemAutomatableOn S IsRefFormulaWord := by
  constructor
  · rintro ⟨prog, c, k, hauto⟩
    exact ⟨prog, c, k, fun x pfOpt _ hacc => hauto x pfOpt trivial hacc⟩
  · intro hRef
    -- Step 1: Build `ClockedSystemBoundedAutomatableOn S AllFormulaWords` from `hRef`.
    apply boundedAutomatable_implies_automatable
    obtain ⟨progR, cR, kR, hRspec⟩ := hRef
    have hMapCore : CorePolyTimeFn hS.nestedRefMap :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hS.nestedRefMap_poly
    have hBackCore : CorePolyTimeFn hS.backTrans :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hS.backTrans_poly
    obtain ⟨Cm, Dm, hCm⟩ := bmPolyTimeFn_output_length_bound hS.nestedRefMap_poly
    -- Given `z = pairProof x u`: compute `y = nestedRefMap x`, run `progR` on `y` with budget
    -- polynomial in `|z|`, then apply `backTrans (pairProof x pfN)`.
    let Dbud : Nat := max Dm hS.kFwd
    let Cbud : Nat := cR * (Cm + hS.cFwd + 2) ^ kR
    let Kbud : Nat := Dbud * kR
    have hx := core_unpackPair_fst core_id
    have hy := core_comp hMapCore hx
    have hBud := core_polyBudget Cbud Kbud
    have hPfN := core_evalTransducerBounded hBud hy progR
    have hOutCore := core_comp hBackCore (core_pairProof_of hx hPfN)
    obtain ⟨⟨progB, cB, kB, hBspec⟩⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hOutCore
    refine ⟨progB, cB * 3 ^ kB, kB, fun x pfOpt u _ hlen hacc => ?_⟩
    obtain ⟨pfN, hpfN_len, hpfN_acc⟩ := hS.forward_proof x pfOpt hacc
    obtain ⟨pfN', hpfN'_acc, hpfN'_ev⟩ :=
      hRspec (hS.nestedRefMap x) pfN (hS.nestedRefMap_isRef x) hpfN_acc
    -- Show `cR * (|y| + |pfN| + 1) ^ kR ≤ Cbud * (|pairProof x u| + 1) ^ Kbud + 1`.
    set z := pairProof x u
    have hz1 : 1 ≤ z.length + 1 := Nat.succ_pos _
    have hx_le_z : x.length + 1 ≤ z.length + 1 := by simp only [z, pairProof_length]; omega
    have hxp_le_z : x.length + pfOpt.length + 1 ≤ z.length + 1 := by
      simp only [z, pairProof_length]; omega
    have hy_bd : (hS.nestedRefMap x).length ≤ Cm * (z.length + 1) ^ Dbud := by
      calc (hS.nestedRefMap x).length
          ≤ Cm * (x.length + 1) ^ Dm := hCm x
        _ ≤ Cm * (z.length + 1) ^ Dm := Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left hx_le_z Dm)
        _ ≤ Cm * (z.length + 1) ^ Dbud :=
            Nat.mul_le_mul_left Cm (Nat.pow_le_pow_right hz1 (le_max_left Dm hS.kFwd))
    have hpfN_bd : pfN.length ≤ hS.cFwd * (z.length + 1) ^ Dbud := by
      calc pfN.length
          ≤ hS.cFwd * (x.length + pfOpt.length + 1) ^ hS.kFwd := hpfN_len
        _ ≤ hS.cFwd * (z.length + 1) ^ hS.kFwd :=
            Nat.mul_le_mul_left hS.cFwd (Nat.pow_le_pow_left hxp_le_z hS.kFwd)
        _ ≤ hS.cFwd * (z.length + 1) ^ Dbud :=
            Nat.mul_le_mul_left hS.cFwd (Nat.pow_le_pow_right hz1 (le_max_right Dm hS.kFwd))
    have hsum : (hS.nestedRefMap x).length + pfN.length + 1 ≤
        (Cm + hS.cFwd + 2) * (z.length + 1) ^ Dbud := by
      have h1 : 1 ≤ (z.length + 1) ^ Dbud := Nat.one_le_pow Dbud _ hz1
      have hexp : (Cm + hS.cFwd + 2) * (z.length + 1) ^ Dbud =
          Cm * (z.length + 1) ^ Dbud + hS.cFwd * (z.length + 1) ^ Dbud +
          2 * (z.length + 1) ^ Dbud := by ring
      omega
    have hbud_le : cR * ((hS.nestedRefMap x).length + pfN.length + 1) ^ kR ≤
        Cbud * (z.length + 1) ^ Kbud + 1 := by
      have hp := Nat.pow_le_pow_left hsum kR
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left cR hp
      rw [← Nat.mul_assoc] at hm
      exact Nat.le_succ_of_le hm
    have hev2 : evalTransducer progR (hS.nestedRefMap x) (Cbud * (z.length + 1) ^ Kbud + 1) =
        some pfN' := by
      rw [evalTransducer_spec] at hpfN'_ev ⊢
      obtain ⟨t, ht, fin, hex, ho⟩ := hpfN'_ev
      exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
    have hsp := hBspec z
    have hbudLen : (List.replicate (Cbud * (z.length + 1) ^ Kbud) true).length + 1 =
        Cbud * (z.length + 1) ^ Kbud + 1 := by simp
    simp only [z, unpackPairProof_pairProof, hbudLen, hev2, Option.getD_some] at hsp
    have hlen_le : (pairProof x u).length + 1 ≤ 3 * (x.length + u.length + 1) := by
      simp only [pairProof_length]; omega
    have hfuel_le : cB * ((pairProof x u).length + 1) ^ kB ≤
        cB * 3 ^ kB * (x.length + u.length + 1) ^ kB := by
      calc cB * ((pairProof x u).length + 1) ^ kB
          ≤ cB * (3 * (x.length + u.length + 1)) ^ kB :=
            Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hlen_le kB)
        _ = cB * 3 ^ kB * (x.length + u.length + 1) ^ kB := by rw [Nat.mul_pow, Nat.mul_assoc]
    refine ⟨hS.backTrans (pairProof x pfN'), hS.backTrans_sound x pfN' hpfN'_acc, ?_⟩
    rw [evalTransducer_spec] at hsp ⊢
    obtain ⟨t, ht, fin, hex, ho⟩ := hsp
    exact ⟨t, Nat.le_trans ht hfuel_le, fin, hex, ho⟩

/-- **Re-Anchored Clocked Theorem 9.9 (`clocked_aadk25_theorem_9_9`):**
For ANY `ClockedReasonablyStrongSystem S`, genuine **unbounded** clocked weak automatability on
ALL formula words is equivalent to clocked weak automatability restricted to `Ref` formulas:
`ClockedSystemWeaklyAutomatableOn S AllFormulaWords ↔ ClockedSystemWeaklyAutomatableOn S IsRefFormulaWord`!
Proved via Pudlák's (2003) canonical-pair distinguisher characterization
(`poly_distinguisher_sat_ref_implies_weaklyAutomatable`)! -/
theorem clocked_aadk25_theorem_9_9 {S : ClockedEncodedCRSystem}
    (hS : ClockedReasonablyStrongSystem S) :
    ClockedSystemWeaklyAutomatableOn S AllFormulaWords ↔
    ClockedSystemWeaklyAutomatableOn S IsRefFormulaWord := by
  constructor
  · rintro ⟨Q, prog, c, k, hauto⟩
    exact ⟨Q, prog, c, k, fun x pfOpt _ hacc => hauto x pfOpt trivial hacc⟩
  · rintro ⟨Q, progR, cR, kR, hRspec⟩
    rw [clockedWeaklyAutomatable_iff_toCookReckhow]
    apply poly_distinguisher_sat_ref_implies_weaklyAutomatable
    -- Build a `CorePolyTimeFn` distinguisher `D` for `CanonPair(S.toCookReckhowVerifier)`.
    have hMapCore : CorePolyTimeFn hS.nestedRefMap :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hS.nestedRefMap_poly
    obtain ⟨Cm, Dm, hCm⟩ := bmPolyTimeFn_output_length_bound hS.nestedRefMap_poly
    let Dbud : Nat := max Dm hS.kFwd
    let Cbud : Nat := cR * (Cm + hS.cFwd + 2) ^ kR
    let Kbud : Nat := Dbud * kR
    have hx := core_unpackPair_fst core_id
    have hok := core_unpackPair_ok core_id
    have hy := core_comp hMapCore hx
    have hBud := core_polyBudget Cbud Kbud
    have hPfQ := core_evalTransducerBounded hBud hy progR
    have hQacc := core_runTotalBMProgBool Q.verifier.total
      (core_pairProof_of (core_pair (core_const [false]) hy) hPfQ)
    let distFn : BWord → Bool := fun z =>
      match unpackPairProof z with
      | none => false
      | some (x, _) =>
          let y := hS.nestedRefMap x
          let pfQ := (evalTransducer progR y (Cbud * (z.length + 1) ^ Kbud + 1)).getD []
          Q.verifier.accepts (pairWord [false] y) pfQ
    have hDistCore : CorePolyTimeFn (fun z => [distFn z]) := by
      refine (core_ite hok hQacc (core_const [false])).of_eq fun z => ?_
      dsimp only [distFn]
      rcases hu : unpackPairProof z with _ | ⟨x, u⟩
      · simp
      · dsimp only [ClockedVerifierFor.accepts]
        have hbudLen : (List.replicate (Cbud * (z.length + 1) ^ Kbud) true).length + 1 =
            Cbud * (z.length + 1) ^ Kbud + 1 := by simp
        simp only [Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte,
          hbudLen, pairProof_length, pairWord_length]
        congr 1
        exact decide_eq_some_true_eq_beq' _
    refine ⟨distFn, corePolyTimeFn_bool_to_inP hDistCore, fun x u hsat => ?_, fun x π u hlen hacc => ?_⟩
    · -- Soundness on SAT: `coSatWord (nestedRefMap x) = coSatWord x = false`, so `Q` rejects every proof!
      dsimp only [distFn]
      rw [unpackPairProof_pairProof]
      dsimp only
      cases hq : Q.verifier.accepts (pairWord [false] (hS.nestedRefMap x))
          ((evalTransducer progR (hS.nestedRefMap x)
            (Cbud * ((pairProof x u).length + 1) ^ Kbud + 1)).getD []) with
      | false => rfl
      | true =>
          have hco := Q.verifier.accepts_sound hq
          rw [taggedUnsatWord_plainWord, hS.nestedRefMap_coSat x, coSatWord_eq_true_iff, hsat] at hco
          cases hco
    · -- Completeness on short `S`-refutations: `progR` halts with a valid `Q`-proof within budget!
      dsimp only [distFn]
      rw [unpackPairProof_pairProof]
      dsimp only
      have hSacc : S.verifier.accepts (pairWord [false] x) π = true :=
        (S.toCookReckhowVerifier_accepts x π).mp hacc
      obtain ⟨pfN, hpfN_len, hpfN_acc⟩ := hS.forward_proof x π hSacc
      obtain ⟨pfQ, hpfQ_acc, hpfQ_ev⟩ :=
        hRspec (hS.nestedRefMap x) pfN (hS.nestedRefMap_isRef x) hpfN_acc
      set z := pairProof x u
      have hz1 : 1 ≤ z.length + 1 := Nat.succ_pos _
      have hx_le_z : x.length + 1 ≤ z.length + 1 := by simp only [z, pairProof_length]; omega
      have hxp_le_z : x.length + π.length + 1 ≤ z.length + 1 := by
        simp only [z, pairProof_length]; omega
      have hy_bd : (hS.nestedRefMap x).length ≤ Cm * (z.length + 1) ^ Dbud := by
        calc (hS.nestedRefMap x).length
            ≤ Cm * (x.length + 1) ^ Dm := hCm x
          _ ≤ Cm * (z.length + 1) ^ Dm := Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left hx_le_z Dm)
          _ ≤ Cm * (z.length + 1) ^ Dbud :=
              Nat.mul_le_mul_left Cm (Nat.pow_le_pow_right hz1 (le_max_left Dm hS.kFwd))
      have hpfN_bd : pfN.length ≤ hS.cFwd * (z.length + 1) ^ Dbud := by
        calc pfN.length
            ≤ hS.cFwd * (x.length + π.length + 1) ^ hS.kFwd := hpfN_len
          _ ≤ hS.cFwd * (z.length + 1) ^ hS.kFwd :=
              Nat.mul_le_mul_left hS.cFwd (Nat.pow_le_pow_left hxp_le_z hS.kFwd)
          _ ≤ hS.cFwd * (z.length + 1) ^ Dbud :=
              Nat.mul_le_mul_left hS.cFwd (Nat.pow_le_pow_right hz1 (le_max_right Dm hS.kFwd))
      have hsum : (hS.nestedRefMap x).length + pfN.length + 1 ≤
          (Cm + hS.cFwd + 2) * (z.length + 1) ^ Dbud := by
        have h1 : 1 ≤ (z.length + 1) ^ Dbud := Nat.one_le_pow Dbud _ hz1
        have hexp : (Cm + hS.cFwd + 2) * (z.length + 1) ^ Dbud =
            Cm * (z.length + 1) ^ Dbud + hS.cFwd * (z.length + 1) ^ Dbud +
            2 * (z.length + 1) ^ Dbud := by ring
        omega
      have hbud_le : cR * ((hS.nestedRefMap x).length + pfN.length + 1) ^ kR ≤
          Cbud * (z.length + 1) ^ Kbud + 1 := by
        have hp := Nat.pow_le_pow_left hsum kR
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp
        have hm := Nat.mul_le_mul_left cR hp
        rw [← Nat.mul_assoc] at hm
        exact Nat.le_succ_of_le hm
      have hev2 : evalTransducer progR (hS.nestedRefMap x) (Cbud * (z.length + 1) ^ Kbud + 1) =
          some pfQ := by
        rw [evalTransducer_spec] at hpfQ_ev ⊢
        obtain ⟨t, ht, fin, hex, ho⟩ := hpfQ_ev
        exact ⟨t, Nat.le_trans ht hbud_le, fin, hex, ho⟩
      rw [hev2]
      exact hpfQ_acc

/-- **Re-Anchored Clocked Theorem 9.10 (`clocked_aadk25_theorem_9_10`):**
Connects clocked Resolution (`clockedDagResCRSystem`) directly to live Atserias–Müller
`automating_resolution_is_np_hard` (`https://doi.org/10.1145/3409472`), Pudlák weak automatability,
and Theorem 9.8 / 9.9 `Ref`-universality, together with constructive Jeřábek contraposition. -/
theorem clocked_aadk25_theorem_9_10 :
    -- (1) Clocked automatability of Resolution implies `P = NP`:
    (ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords →
      SATCertificate.InP SATCertificate.satWord) ∧
    -- (2) Clocked weak automatability of Resolution coincides with live `WeaklyAutomatable dagResVerifier`:
    (ClockedSystemWeaklyAutomatableOn clockedDagResCRSystem AllFormulaWords ↔
      WeaklyAutomatable dagResVerifier) ∧
    -- (3) Under `ClockedReasonablyStrongSystem clockedDagResCRSystem`, `Ref`-automatability implies `P = NP`:
    (ClockedReasonablyStrongSystem clockedDagResCRSystem →
      ClockedSystemAutomatableOn clockedDagResCRSystem IsRefFormulaWord →
      SATCertificate.InP SATCertificate.satWord) ∧
    -- (4) Constructive Jeřábek pseudo-negation contraposition closure of `DAGRes`:
    ClosedUnderPseudoNegContraposition dagResAbstractSystem :=
  ⟨fun h => automating_resolution_is_np_hard
      ((clockedAutomatable_ofCookReckhow_iff dagResVerifier).mp h),
   clockedWeaklyAutomatable_ofCookReckhow_iff dagResVerifier,
   fun hRS hRef => automating_resolution_is_np_hard
      ((clockedAutomatable_ofCookReckhow_iff dagResVerifier).mp
        ((clocked_aadk25_theorem_9_8 hRS).mpr hRef)),
   aadk25_res_closed_under_pseudoNeg_contraposition⟩

/-- **Re-Anchored Clocked Corollary 9.11 (`clocked_aadk25_corollary_9_11`):**
For any `Res(k)` clocked proof system `ResK` carrying `ClockedReasonablyStrongSystem ResK` and
satisfying the Atserias–Bonet (2004, `https://doi.org/10.1016/j.ic.2003.10.004`) weak-automatability
equivalence with Resolution (`ClockedSystemWeaklyAutomatableOn ResK AllFormulaWords ↔
ClockedSystemWeaklyAutomatableOn clockedDagResCRSystem AllFormulaWords`), weak automatability of
`ResK` on `Ref` formulas is equivalent to BOTH weak automatability of `ResK` on all formulas AND
live `WeaklyAutomatable dagResVerifier` (genuinely non-vacuous!). -/
theorem clocked_aadk25_corollary_9_11 (ResK : ClockedEncodedCRSystem)
    (hRS : ClockedReasonablyStrongSystem ResK)
    (hAtseriasBonet :
      ClockedSystemWeaklyAutomatableOn ResK AllFormulaWords ↔
      ClockedSystemWeaklyAutomatableOn clockedDagResCRSystem AllFormulaWords) :
    (ClockedSystemWeaklyAutomatableOn ResK AllFormulaWords ↔
      ClockedSystemWeaklyAutomatableOn ResK IsRefFormulaWord) ∧
    (ClockedSystemWeaklyAutomatableOn ResK IsRefFormulaWord ↔
      WeaklyAutomatable dagResVerifier) := by
  have h99 := clocked_aadk25_theorem_9_9 hRS
  exact ⟨h99, h99.symm.trans (hAtseriasBonet.trans
    (clockedWeaklyAutomatable_ofCookReckhow_iff dagResVerifier))⟩

end ReanchoredThm98ToCor911

/-! ## Section 5: Verbatim Preservation of Verified Sound AADK '25 Cores & M2 Summary -/

section VerbatimSoundCorePreservation

/-- **Unified M2 Re-Anchored Proof Analysis & Preserved Sound Cores Summary:**
Combines all re-anchored clocked AADK '25 theorems (`Prop 3.6`, `Cor 5.7`, `Prop 5.10`, `Thm 8.2`,
`Thm 9.8`, `Thm 9.9`, `Thm 9.10`, `Cor 9.11`) with the verbatim verified sound AADK '25
combinatorial and bounded-arithmetic cores:
- `Thm 4.6` cubic `FPAP_Res[500 n^3]` dichotomy (`aadk25_theorem_4_6_fpap_res_cubic`);
- Exact `(VC-3)/(VC-4)` disambiguation (`vc3_vc4_exact_structure`);
- Constructive Jeřábek contraposition (`aadk25_res_closed_under_pseudoNeg_contraposition`);
- Uniform Pudlák upper bound (`aadk25_theorem_7_4_pudlak_uniform_res`);
- Appendix A Bernoulli exponential bound (`aadk25_appendix_a_bernoulli_exp`);
- `Thm 6.8` `PV₁ ⊢ AM` Resolution lower-bound bridge (`aadk25_theorem_6_8_pv1_proves_am`);
- `Thm 9.12` `AC⁰_d`-Frege nested `Ref(Ref(PHP_n))` lower bound
  (`aadk25_theorem_9_12_ac0_frege_nested_ref_php_lb`);
- `Thm 9.13` propositional unprovability (`aadk25_theorem_9_13_propositional_unprovability`);
- `Thm 9.15` (`T ⊇ S¹₂`) & `Cor 9.16` (`T ⊇ Q`) unconditional bounded-arithmetic unprovability! -/
theorem m2_aadk25_reanchored_and_preserved_summary :
    -- (1) Re-anchored clocked `Prop 3.6`, `Cor 5.7`, `Prop 5.10` (genuine `coNP ⊆ NP` + `P = NP`), `Thm 8.2`:
    ((∀ {S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
        ClockedPAPDecider S sFn → ClockedRefAutoOnSAT S sFn →
        SATCertificate.InP SATCertificate.satWord ∧
        PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord) ∧
      (∀ {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
        ClockedAgnosticResLowerBoundGen EF sFn → S.Simulates EF → ClockedPAPDecider S sFn →
        PNP.ClockedAlternationCore.InBM_NP coSatWordBin ∧
        SATCertificate.InNP OptimalProofSystems.coSatWord) ∧
      (∀ {EF S : ClockedEncodedCRSystem} {sFn : Nat → Nat},
        ClockedAgnosticResLowerBoundGen EF sFn → S.PSimulates EF → ClockedPAPDecider S sFn →
        SATCertificate.InP SATCertificate.satWord ∧
        PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord) ∧
      (∀ {EF : ClockedEncodedCRSystem} (W : ClockedEFExtractionWitness EF),
        ClockedRefAutoOnSAT EF W.sFn →
        SATCertificate.InP SATCertificate.satWord ∧
        PNP.ClockedAlternationCore.InBM_P SATCertificate.satWord)) ∧
    -- (2) Re-anchored unbounded `Thm 9.8`, `Thm 9.9`, `Thm 9.10`, & `Cor 9.11`:
    ((∀ {S : ClockedEncodedCRSystem}, ClockedReasonablyStrongSystem S →
        (ClockedSystemAutomatableOn S AllFormulaWords ↔
          ClockedSystemAutomatableOn S IsRefFormulaWord) ∧
        (ClockedSystemWeaklyAutomatableOn S AllFormulaWords ↔
          ClockedSystemWeaklyAutomatableOn S IsRefFormulaWord)) ∧
      (ClockedSystemAutomatableOn clockedDagResCRSystem AllFormulaWords →
        SATCertificate.InP SATCertificate.satWord) ∧
      (ClockedSystemWeaklyAutomatableOn clockedDagResCRSystem AllFormulaWords ↔
        WeaklyAutomatable dagResVerifier)) ∧
    -- (3) Verbatim sound combinatorial & bounded-arithmetic cores
    -- (`Thm 4.6`, `VC`, `Pudlák`, `PV₁`, `AC⁰`-Frege, `Thm 9.15`, `Cor 9.16`):
    ((∀ {n s : Nat}, 1 ≤ n → 500 * n ^ 3 ≤ s →
        ∀ (F : CNF n) (π : DAGResProof (aadkRefCNF F s)),
          (π.size < 2 ^ n → ∃ α : Assignment n, CNF.eval F α = true) ∧
          (CNF.Unsatisfiable F → 2 ^ n ≤ π.size)) ∧
      (∀ n k : Nat,
        (∀ c ∈ vcClauses3 n k, c.length = 2 ∧
          ∃ (i : Fin n) (j j' : Fin k), j ≠ j' ∧
            c = [⟨vcVarP i j, false⟩, ⟨vcVarP i j', false⟩]) ∧
        (∀ c ∈ vcClauses4 n k, c.length = 4 ∧
          ∃ (j : Fin k) (i i' : Fin n), i ≠ i' ∧
            c = [⟨vcVarV i, false⟩, ⟨vcVarV i', false⟩,
                 ⟨vcVarP i j, false⟩, ⟨vcVarP i' j, false⟩])) ∧
      ClosedUnderPseudoNegContraposition dagResAbstractSystem ∧
      (∀ {n : Nat} (F : CNF n) (s : Nat),
        (∀ α : Assignment n, CNF.eval F α = true →
          ∃ π : DAGResProof (aadkRefCNF F s), π.size ≤ pudlakSizeBound n F.length s) ∧
        (∀ g : Depth2FanIn2Gate, g.fanIn ≤ 2) ∧
        (∀ cA ∈ F, ∃ π : DAGResProof (satChainCNF cA), π.size ≤ 12 * n + 8)) ∧
      (∀ {a b q : Nat}, 1 ≤ q → a ≤ b → b ≤ a * q → ∀ t : Nat,
        (b - a) ^ (q * t) * 2 ^ t ≤ b ^ (q * t)) ∧
      (∀ {n s : Nat}, 1 ≤ n → 500 * n ^ 2 ≤ s →
        ∀ {F : CNF n}, CNF.Unsatisfiable F →
          ∀ π : DAGResProof (aadkRefCNF F s),
            s / (500 * n ^ 2) < PNP.PV1BoundedArithmetic.bitLen π.size ∧
            2 ^ (s / (500 * n ^ 2)) ≤ π.size) ∧
      (∀ (d : Nat) (B : DepthDFregeBridge d) (k C : Nat), ∃ n : Nat, 2 ≤ n ∧
        ∀ {q p : Nat}, pudlakSizeBound ((n + 1) * n) (phpCNF n).length q ≤ p →
          ∀ (π_d : B.sys.Proof),
            B.sys.provesUnsat (.plain (aadkRefCNF (aadkRefCNF (phpCNF n) q) p)) π_d →
            ∃ (pExt : B.sys.Proof) (π_php : AC0FregeRefutation (phpCNF n) (d + 1)),
              C * (n + 2) ^ k < π_php.symbolSize ∧
              π_php.symbolSize ≤ B.cSub * (n + B.sys.proofSize pExt + 1) ^ B.kSub) ∧
      (∀ W : StrongTheoryS12Model,
        W.theory.Satisfies W.stdModel W.lbSentence ∧ W.theory.Independent W.lbSentence) ∧
      (∀ L : RobinsonQTheoryLift,
        L.s12Ext.theory.Satisfies L.s12Ext.stdModel L.s12Ext.lbSentence ∧
        ¬ L.baseT.Provable L.baseLbSentence)) :=
  ⟨⟨fun D A => clocked_aadk25_prop_3_6 D A,
    fun G hSim D => clocked_aadk25_prop_5_10.2.2.1 G hSim D,
    fun G hPSim D => clocked_aadk25_corollary_5_7 G hPSim D,
    fun W A => (clocked_aadk25_theorem_8_2 W A).2⟩,
   ⟨fun hRS => ⟨clocked_aadk25_theorem_9_8 hRS, clocked_aadk25_theorem_9_9 hRS⟩,
    clocked_aadk25_theorem_9_10.1,
    clocked_aadk25_theorem_9_10.2.1⟩,
   ⟨fun hn hs F π => aadk25_theorem_4_6_fpap_res_cubic hn hs F π,
    fun n k => vc3_vc4_exact_structure n k,
    aadk25_res_closed_under_pseudoNeg_contraposition,
    fun F s => aadk25_theorem_7_4_pudlak_uniform_res F s,
    fun hq hab hbq t => aadk25_appendix_a_bernoulli_exp hq hab hbq t,
    aadk25_theorem_6_8_pv1_proves_am.2.1,
    fun d B => (aadk25_theorem_9_12_ac0_frege_nested_ref_php_lb d B).2.2,
    fun W => ⟨(aadk25_theorem_9_15_s12_extension_unprovability W).2.2.1,
              (aadk25_theorem_9_15_s12_extension_unprovability W).2.2.2⟩,
    fun L => ⟨(aadk25_corollary_9_16_robinson_q_unprovability L).2.1,
              (aadk25_corollary_9_16_robinson_q_unprovability L).2.2.1⟩⟩⟩

end VerbatimSoundCorePreservation

end PNP.ClockedAADK25ProofAnalysisReanchor
