/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovCircuitLowerBoundFormulaCore
import PNP.RazborovUnprovabilityBarrier
import PNP.ProofComplexityGenerators
import PNP.NaturalProofsBarrier

/-!
# Razborov (1995) Engine: PRG-to-Unprovability and `KPT` Student-Breaking

This module formalizes the core PRG-to-unprovability and `KPT` Student-breaking engine of
Alexander A. Razborov, *"Unprovability of Lower Bounds on Circuit Size in Certain Fragments of
Bounded Arithmetic"* (*Izvestiya: Mathematics* **59**(1):205–227, 1995,
`doi:10.1070/IM1995v059n01ABEH000009`).

## Main Contents

1. **Section 1 — Strong Pseudorandom Generators (`SmallCircuitPRG`, `HasStrongPRG`) & GGM / NW Links:**
   - Defines `SmallCircuitPRG S`, a family of stretching generators outputting `2 ^ n`-bit truth
     tables all computed by pure well-formed `n`-input circuits of at most `S n` gates, proving
     `SmallCircuitPRG.output_in_ttGenRange` (`range(G_n) ⊆ range(TT_{n, S n})`) and
     `SmallCircuitPRG.output_not_circuitLB`.
   - Defines `prgHits`, `prgDistinguishGap`, `DistinguishesPRG`, `PRGSecureFor`, and the explicit
     cryptographic hypothesis `HasStrongPRG S invDenom 𝒟` (plus `HasStrongBitSizePRG` over
     `NaturalProofsBarrier.PRFEnsemble`, with `hasStrongBitSizePRG_of_prfSecure` and a direct
     bridge to `ProofComplexityGenerators.nwCircuit`).

2. **Section 2 — `KPT` / Herbrand `k`-Query Counting & Student-Breaking Engine:**
   - Defines the `k`-query candidate-input refuter test `kptCandidateRefuterTest n C xs T`
     ("does truth table `T` disagree with circuit `C` on at least one candidate `x ∈ xs`?") and
     compiles it directly into a `TTFormula (2 ^ n)` of size `≤ 3 * xs.length + 1`
     (`kptCandidateRefuterFormula`).
   - Proves exact zero false positives on `C` (`kptCandidateRefuterTest_false_on_circuit`),
     exact acceptance of the target `f` for any `HerbrandCircuitLBWitness` or `KPTCircuitLBStudent`,
     and the **exact bijective uniform counting law**
     (`kptCandidateRefuterTest_exact_survivor_count`): for any `d` distinct `n`-bit queries `xs`,
     `2 ^ d * survivors = 2 ^ (2 ^ n)`, yielding acceptance density `1 - 2 ^ (-d)` (and `≥ 1 / 2`
     whenever `1 ≤ d`).
   - Proves the **generator-breaking theorems** (`useful_and_large_breaks_smallCircuitPRG`,
     `uniform_kpt_student_breaks_prg`, `splitBA_circuitLB_breaks_smallCircuitPRG`,
     `splitBA_bitSizeLB_breaks_prfEnsemble`): any useful large property, truth-table-uniform
     `KPT`/Herbrand refuter family, or dense split bounded-arithmetic proof of `CircuitLB` yields a
     zero-false-positive distinguisher breaking every `SmallCircuitPRG` / `PRFEnsemble`.

3. **Section 3 — Razborov's Main Conditional Unprovability Theorem:**
   - Proves `splitBA_cannot_prove_circuitLB_under_strong_prg` and
     `splitBA_cannot_prove_bitSizeLB_under_prf` (conditional unprovability in split bounded
     arithmetic under `HasStrongPRG` / `PRFSecure`).
   - Proves `ba_hierarchy_cannot_prove_natural_lb_under_prf` across `PV₁`, `S¹₂`, `IS¹₂`,
     `S¹₂(Π₁ᵇ)`, `T¹₂`, and `S²₂`.
   - Proves `sat_not_in_ppoly_refuter_and_split_barrier` (connecting `satCircuitLBForm` KPT
     Student extraction in `S¹₂(Π₁ᵇ)`, `FP^{NP}` refuter extraction in `S²₂`, and split
     bounded-arithmetic unprovability of `SAT ∉ P/poly` under `HasStrongPRG`), bundled in
     `razborov_1995_main_unprovability_theorem`.

## Scope Note

Every unprovability theorem for general circuit lower bounds is explicitly parameterized by
cryptographic pseudorandomness hypotheses (`HasStrongPRG`, `HasStrongBitSizePRG`, `PRFSecure`, or
`DemiSecurePRF`), matching the conditional nature of Razborov (1995). For `SAT ∉ P/poly`, the
unconditional witnessing theorems extract `PV₁` KPT Students (`S¹₂(Π₁ᵇ)`) and `FP^{NP}` refuters
(`S²₂`), while the PRG-based unprovability theorems apply to split bounded-arithmetic derivations
with dense feasible interpolants and to truth-table lower bounds with large feasible premises.
`P` versus `NP` is not resolved here.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Razborov95Unprovability

open PNP.ConstructiveKarpLipton (Word wordsOfLen wordsOfLen_length wordsOfLen_nodup
  mem_wordsOfLen_iff wordIndex evalPure evalTable circuitTable circuitTable_length
  map_evalTable_eq_of_length)
open PNP.RangeAvoidanceAndNktAsymmetry (IsPureCircuit MultiOutputCircuit evalMulti
  evalMulti_length IsStretchingGenerator universalTTGen universalTTGen_outputs_length)
open PNP.ProofComplexityGenerators (HardTruthTable nwCircuit nwGen_circuit_size_poly
  nwCircuit_stretching_tau)
open PNP.NaturalProofsBarrier (allTruthTables allTruthTables_length allTruthTables_nodup
  mem_allTruthTables_iff TruthTableProperty UsefulAgainstBitSize LargeDensity uniformHits
  ConstructiveProperty PRFEnsemble prfHits prfDistinguishGap DistinguishesPRFWithInvAdvantage
  PRFSecure useful_and_large_distinguishes_prf_with_zero_false_positives)
open PNP.PV1BoundedArithmetic (PV1Func evalPV1Pure)
open PNP.BussS12Witnessing (S12Proof IS12Proof BussForm IsSigma0b IsSigma1b pairNat fstNat sndNat)
open PNP.BoundedArithmeticCollapseCore (S22Proof T12Proof)
open PNP.BoundedArithmeticCollapseKPT (S12KPTProof runKPTStudentRec IsHonestCoNPTeacher)
open PNP.BoundedArithmeticCollapseWitnessing (FPNPFunc evalFPNP oracleQueriesOPV1 queryPolyOPV1)
open PNP.RazborovUnprovability (CodePRF DemiSecurePRF IsSigma0bTableTest IsSigma1bTableTest
  tableLBForm tableSigma0bProp tableSigma1bProp CodeSimulation satCircuitLBForm satCircuitLBExBound
  satCircuitLBAllBound satCircuitLBMatrix NPCircuitError verFn
  s12_sat_circuit_lb_extracts_kpt_student_refuter s22_circuit_lb_extracts_fpNP_refuter
  pv1_s12_cannot_prove_circuit_lb_under_prf s22_cannot_prove_circuit_lb_under_subexp_prf
  s22_cannot_prove_natural_lb_under_secure_prf_ensemble)

/-! ## Section 1: Strong Pseudorandom Generators (`SmallCircuitPRG`, `HasStrongPRG`) -/

/-- **Small-circuit pseudorandom generator family (`SmallCircuitPRG S`):** for each slice `n`,
maps each seed `z : Fin (seedCount n)` to a pure well-formed `n`-input Boolean circuit of at most
`S n` gates whose `2 ^ n`-bit truth table is the generator output. -/
structure SmallCircuitPRG (S : Nat → Nat) where
  -- Number of seeds at slice `n`.
  seedCount : Nat → Nat
  -- At least one seed exists at every slice.
  seedCount_pos : ∀ n, 1 ≤ seedCount n
  -- Circuit computing the output truth table for seed `z` on slice `n`.
  circ : (n : Nat) → Fin (seedCount n) → PNP.OracleCircuit.Circuit
  -- Every generated circuit is pure (no oracle gates).
  isPure : ∀ n z, IsPureCircuit (circ n z)
  -- Every generated circuit is well-formed.
  wellFormed : ∀ n z, (circ n z).WellFormed
  -- Every generated circuit takes `n` input variables.
  varCount_eq : ∀ n z, (circ n z).varCount = n
  -- Every generated circuit has at most `S n` gates.
  gates_le : ∀ n z, (circ n z).gates.length ≤ S n

/-- The `2 ^ n`-bit truth table output by `G` on slice `n` and seed `z`. -/
def SmallCircuitPRG.output {S : Nat → Nat} (G : SmallCircuitPRG S) (n : Nat)
    (z : Fin (G.seedCount n)) : Word :=
  circuitTable n (G.circ n z)

/-- Every output of `SmallCircuitPRG` has length `2 ^ n`. -/
@[simp] theorem SmallCircuitPRG.output_length {S : Nat → Nat} (G : SmallCircuitPRG S) (n : Nat)
    (z : Fin (G.seedCount n)) : (G.output n z).length = 2 ^ n :=
  circuitTable_length n (G.circ n z)

/-- No output of `SmallCircuitPRG S` satisfies `CircuitLB n (S n)`. -/
theorem SmallCircuitPRG.output_not_circuitLB {S : Nat → Nat} (G : SmallCircuitPRG S) (n : Nat)
    (z : Fin (G.seedCount n)) : ¬ CircuitLB n (S n) (G.output n z) := by
  intro hlb
  have hhard := (circuitLB_iff_hardTruthTable n (S n) (G.output n z)).mp hlb |>.2
  exact hhard ⟨G.circ n z, G.isPure n z, G.wellFormed n z, G.varCount_eq n z, G.gates_le n z, rfl⟩

/-- **Range containment `range(G_n) ⊆ range(TT_{n, S n})`:** when `1 ≤ S n`, every output truth
table of a `SmallCircuitPRG S` lies in `InTTGenRange n (S n)`. -/
theorem SmallCircuitPRG.output_in_ttGenRange {S : Nat → Nat} (G : SmallCircuitPRG S) (n : Nat)
    (hs : 1 ≤ S n) (z : Fin (G.seedCount n)) : InTTGenRange n (S n) (G.output n z) := by
  by_contra hnot
  exact G.output_not_circuitLB n z
    ((circuitLB_iff_not_in_ttGenRange n (S n) hs (G.output n z)).mpr ⟨G.output_length n z, hnot⟩)

/-- Exact count of seeds of `G` accepted by truth-table distinguisher `D` at slice `n`. -/
def prgHits {S : Nat → Nat} (G : SmallCircuitPRG S) (D : TruthTableProperty) (n : Nat) : Nat :=
  ((List.finRange (G.seedCount n)).filter fun z => D n (G.output n z)).length

/-- Cross-multiplied distinguishing gap `|uniformHits * seedCount - prgHits * 2^(2^n)|`. -/
def prgDistinguishGap {S : Nat → Nat} (G : SmallCircuitPRG S) (D : TruthTableProperty)
    (n : Nat) : Nat :=
  let U := 2 ^ (2 ^ n)
  let s := G.seedCount n
  let u := uniformHits D n
  let g := prgHits G D n
  if u * s ≥ g * U then u * s - g * U else g * U - u * s

/-- Distinguisher `D` achieves distinguishing advantage `≥ 1 / invDenom n` against `G` at slice `n`. -/
def DistinguishesPRG {S : Nat → Nat} (G : SmallCircuitPRG S) (D : TruthTableProperty)
    (invDenom : Nat → Nat) (n : Nat) : Prop :=
  G.seedCount n * 2 ^ (2 ^ n) ≤ invDenom n * prgDistinguishGap G D n

/-- `G` is pseudorandom against distinguisher class `𝒟` at inverse advantage `invDenom`: no
`D ∈ 𝒟` distinguishes `G` from uniform truth tables on all sufficiently large slices. -/
def PRGSecureFor {S : Nat → Nat} (G : SmallCircuitPRG S) (invDenom : Nat → Nat)
    (𝒟 : TruthTableProperty → Prop) : Prop :=
  ∀ D : TruthTableProperty, 𝒟 D → ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRG G D invDenom n

/-- **Clean conditional cryptographic assumption (`HasStrongPRG`):** there exists a small-circuit
pseudorandom generator `G : SmallCircuitPRG S` secure against all distinguishers in `𝒟` at
advantage threshold `1 / invDenom n`. -/
def HasStrongPRG (S invDenom : Nat → Nat) (𝒟 : TruthTableProperty → Prop) : Prop :=
  ∃ G : SmallCircuitPRG S, PRGSecureFor G invDenom 𝒟

/-- **Bit-size strong PRG / PRF assumption (`HasStrongBitSizePRG`):** there exists a bit-size-`S`
`PRFEnsemble` secure against every distinguisher in `𝒟` at advantage threshold `1 / invDenom n`. -/
def HasStrongBitSizePRG (S invDenom : Nat → Nat) (𝒟 : TruthTableProperty → Prop) : Prop :=
  ∃ F : PRFEnsemble S, ∀ D : TruthTableProperty, 𝒟 D →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n

/-- Any `PRFSecure` ensemble satisfies `HasStrongBitSizePRG S invDenom ConstructiveProperty`. -/
theorem hasStrongBitSizePRG_of_prfSecure {S invDenom : Nat → Nat} (F : PRFEnsemble S)
    (hSec : PRFSecure F invDenom) : HasStrongBitSizePRG S invDenom ConstructiveProperty := by
  refine ⟨F, fun D ⟨p, c, k, hCons⟩ ⟨n₀, hn₀⟩ => ?_⟩
  apply hSec p c k
  refine ⟨n₀, fun n hn => ?_⟩
  have hdist := hn₀ n hn
  have huni : uniformHits (PNP.NaturalProofsBarrier.evalMachineProp p c k) n = uniformHits D n := by
    unfold uniformHits PNP.NaturalProofsBarrier.evalMachineProp
    congr 1
    refine List.filter_congr fun T hT => ?_
    rw [hCons n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
  have hprf : prfHits F (PNP.NaturalProofsBarrier.evalMachineProp p c k) n = prfHits F D n := by
    unfold prfHits PNP.NaturalProofsBarrier.evalMachineProp
    congr 1
    refine List.filter_congr fun s _ => ?_
    rw [hCons n _ (circuitTable_length n (F.fn n s))]; rfl
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hdist ⊢
  dsimp only at hdist ⊢
  rwa [huni, hprf]

/-- **GGM / PRF-to-`SmallCircuitPRG` bridge:** any pure `PRFEnsemble S_bit` whose circuits have
at most `S_gate n` gates defines a `SmallCircuitPRG S_gate` with identical hit counts and
distinguishing predicates. -/
def smallCircuitPRGOfPRF {S_bit S_gate : Nat → Nat} (F : PRFEnsemble S_bit)
    (hpure : ∀ n z, IsPureCircuit (F.fn n z))
    (hgates : ∀ n z, (F.fn n z).gates.length ≤ S_gate n) : SmallCircuitPRG S_gate where
  seedCount := F.seedCount
  seedCount_pos := F.seedCount_pos
  circ := F.fn
  isPure := hpure
  wellFormed := F.wellFormed
  varCount_eq := F.varCount_eq
  gates_le := hgates

/-- `smallCircuitPRGOfPRF` preserves hit counts and distinguishing advantage verbatim. -/
theorem smallCircuitPRGOfPRF_distinguishes_iff {S_bit S_gate invDenom : Nat → Nat}
    (F : PRFEnsemble S_bit) (hpure : ∀ n z, IsPureCircuit (F.fn n z))
    (hgates : ∀ n z, (F.fn n z).gates.length ≤ S_gate n)
    (D : TruthTableProperty) (n : Nat) :
    DistinguishesPRG (smallCircuitPRGOfPRF F hpure hgates) D invDenom n ↔
      DistinguishesPRFWithInvAdvantage F D invDenom n :=
  Iff.rfl

/-- **Nisan–Wigderson stretching circuit bridge:** for any design `S : Fin m → Finset (Fin d)`
with `d < m` and base circuit `C`, `nwCircuit ℓ S C` is a stretching generator of gate count
`m * C.gates.length` admitting a non-image `τ`-tautology. -/
theorem nw_generator_stretching_bridge {m d : Nat} (ℓ : Nat) (S : Fin m → Finset (Fin d))
    (C : PNP.OracleCircuit.Circuit) (hdm : d < m) :
    IsStretchingGenerator (nwCircuit ℓ S C) ∧
      (nwCircuit ℓ S C).gates.length = m * C.gates.length ∧
      ∃ b : Word, b.length = m ∧
        PNP.ProofComplexityGenerators.FregeTautology
          (PNP.ProofComplexityGenerators.tauFormula (nwCircuit ℓ S C) b) :=
  ⟨(nwCircuit_stretching_tau ℓ S C hdm).1, (nwGen_circuit_size_poly ℓ S C).2.2,
    (nwCircuit_stretching_tau ℓ S C hdm).2⟩

/-! ## Section 2: `KPT` / Herbrand `k`-Query Counting and Student-Breaking Engine -/

/-- **`k`-query candidate-input refuter test:** given a circuit `C` and a list `xs` of candidate
inputs (e.g., from a `k`-round KPT Student or Herbrand witness), checks whether truth table `T`
disagrees with `C` on at least one `n`-bit input `x ∈ xs`. -/
def kptCandidateRefuterTest (n : Nat) (C : PNP.OracleCircuit.Circuit) (xs : List Word)
    (T : Word) : Bool :=
  xs.any (fun x => decide (x.length = n ∧ evalPure C x ≠ evalTable n T x))

/-- Helper: `wordIndex n x < 2 ^ n` for every `n`-bit word `x`. -/
private theorem wordIndex_lt_two_pow {n : Nat} {x : Word} (hx : x.length = n) :
    wordIndex n x < 2 ^ n := by
  let ws := wordsOfLen n
  have hmem : x ∈ ws := (mem_wordsOfLen_iff n x).mpr hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hpos : ∀ (ls : List Word), ls.Nodup → ∀ (i : Nat) (hi : i < ls.length),
      PNP.ConstructiveKarpLipton.wordPos ls (ls[i]'hi) = i := by
    intro ls
    induction ls with
    | nil => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons a tl ih =>
        intro hnd i hi
        obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
        cases i with
        | zero => simp [PNP.ConstructiveKarpLipton.wordPos]
        | succ k =>
            have hk : k < tl.length := Nat.lt_of_succ_lt_succ hi
            have hne : tl[k]'hk ≠ a := fun h => ha_not (h ▸ List.getElem_mem hk)
            simp only [List.getElem_cons_succ, PNP.ConstructiveKarpLipton.wordPos, hne, ↓reduceIte,
              ih htl_nd k hk]
  have heq : wordIndex n (ws[j]'hj) = j := hpos ws (wordsOfLen_nodup n) j hj
  rw [heq]
  simpa [ws, wordsOfLen_length] using hj

/-- Helper: `wordIndex n` is injective on `n`-bit words. -/
private theorem wordIndex_injective {n : Nat} {x y : Word} (hx : x.length = n) (hy : y.length = n)
    (heq : wordIndex n x = wordIndex n y) : x = y := by
  have hpos : ∀ (ws : List Word), ws.Nodup → ∀ a ∈ ws, ∀ b ∈ ws,
      PNP.ConstructiveKarpLipton.wordPos ws a = PNP.ConstructiveKarpLipton.wordPos ws b → a = b := by
    intro ws
    induction ws with
    | nil => intro _ _ ha; cases ha
    | cons w tl ih =>
        intro hnd a ha b hb hwp
        obtain ⟨hw_not, htl_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp ha with rfl | hatl <;> rcases List.mem_cons.mp hb with rfl | hbtl
        · rfl
        · have hne : b ≠ a := fun h => hw_not (h ▸ hbtl)
          simp [PNP.ConstructiveKarpLipton.wordPos, hne] at hwp
        · have hne : a ≠ b := fun h => hw_not (h ▸ hatl)
          simp [PNP.ConstructiveKarpLipton.wordPos, hne] at hwp
        · have hna : a ≠ w := fun h => hw_not (h ▸ hatl)
          have hnb : b ≠ w := fun h => hw_not (h ▸ hbtl)
          simp only [PNP.ConstructiveKarpLipton.wordPos, hna, hnb, ↓reduceIte] at hwp
          exact ih htl_nd a hatl b hbtl (Nat.succ.inj hwp)
  exact hpos (wordsOfLen n) (wordsOfLen_nodup n) x ((mem_wordsOfLen_iff n x).mpr hx)
    y ((mem_wordsOfLen_iff n y).mpr hy) heq

/-- Helper: `evalTable n (circuitTable n C) x = evalPure C x` for every `n`-bit word `x`. -/
theorem evalTable_circuitTable {n : Nat} (C : PNP.OracleCircuit.Circuit) {x : Word}
    (hx : x.length = n) : evalTable n (circuitTable n C) x = evalPure C x := by
  have hmap : (wordsOfLen n).map (evalTable n (circuitTable n C)) =
      (wordsOfLen n).map (evalPure C) := map_evalTable_eq_of_length (circuitTable_length n C)
  have hmem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hget := congrArg (fun l => l[j]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.some.injEq] at hget
  exact hget

/-- **Zero false positives on `C`:** `kptCandidateRefuterTest n C xs` always rejects `C`'s own
truth table `circuitTable n C`. -/
theorem kptCandidateRefuterTest_false_on_circuit (n : Nat) (C : PNP.OracleCircuit.Circuit)
    (xs : List Word) : kptCandidateRefuterTest n C xs (circuitTable n C) = false := by
  unfold kptCandidateRefuterTest
  rw [List.any_eq_false]
  intro x _
  by_cases hx : x.length = n
  · simp [hx, evalTable_circuitTable C hx]
  · simp [hx]

/-- Any `HerbrandCircuitLBWitness n s k f` causes `kptCandidateRefuterTest` to accept `f` against
every small pure well-formed circuit `C`. -/
theorem kptCandidateRefuterTest_true_of_herbrand {n s k : Nat} {f : Word}
    (H : HerbrandCircuitLBWitness n s k f) (C : PNP.OracleCircuit.Circuit)
    (hpure : IsPureCircuit C) (hwf : C.WellFormed) (hvar : C.varCount = n)
    (hsize : C.gates.length ≤ s) :
    kptCandidateRefuterTest n C (H.candidates C) f = true := by
  obtain ⟨x, hx, hne⟩ := H.catches C hpure hwf hvar hsize
  unfold kptCandidateRefuterTest
  exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true ⟨H.cand_len C x hx, hne⟩⟩

/-- Any `KPTCircuitLBStudent n s f` causes `kptCandidateRefuterTest` on its trace against any
Teacher `T` to accept `f` against every small pure well-formed circuit `C`. -/
theorem kptCandidateRefuterTest_true_of_kpt {n s : Nat} {f : Word}
    (St : KPTCircuitLBStudent n s f) (C : PNP.OracleCircuit.Circuit)
    (hpure : IsPureCircuit C) (hwf : C.WellFormed) (hvar : C.varCount = n)
    (hsize : C.gates.length ≤ s) (T : List Word → Word → Word) :
    kptCandidateRefuterTest n C (kptCircuitTrace St.move T C St.rounds).1 f = true := by
  obtain ⟨x, hx, hne⟩ := St.wins C hpure hwf hvar hsize T
  unfold kptCandidateRefuterTest
  exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true
    ⟨mem_kptCircuitTrace_len St.move St.move_len T C St.rounds x hx, hne⟩⟩

/-- Compile a `k`-query candidate refuter test into an explicit `TTFormula (2 ^ n)` over the
truth-table bits. -/
def kptCandidateRefuterFormula (n : Nat) (C : PNP.OracleCircuit.Circuit) :
    List Word → TTFormula (2 ^ n)
  | [] => .ttFalse
  | x :: rest =>
      if hx : x.length = n then
        let idx : Fin (2 ^ n) := ⟨wordIndex n x, wordIndex_lt_two_pow hx⟩
        let litF : TTFormula (2 ^ n) := if evalPure C x then .ttNeg (.ttBit idx) else .ttBit idx
        .ttOr litF (kptCandidateRefuterFormula n C rest)
      else
        kptCandidateRefuterFormula n C rest

/-- `kptCandidateRefuterFormula` has size at most `3 * xs.length + 1`. -/
theorem kptCandidateRefuterFormula_size_le (n : Nat) (C : PNP.OracleCircuit.Circuit) :
    ∀ xs : List Word, (kptCandidateRefuterFormula n C xs).size ≤ 3 * xs.length + 1
  | [] => Nat.le_refl 1
  | x :: rest => by
      have ih := kptCandidateRefuterFormula_size_le n C rest
      simp only [kptCandidateRefuterFormula]
      split_ifs <;> simp only [TTFormula.size, List.length_cons] <;> omega

/-- `kptCandidateRefuterFormula` evaluates identically to `kptCandidateRefuterTest`. -/
theorem kptCandidateRefuterFormula_eval (n : Nat) (C : PNP.OracleCircuit.Circuit) (T : Word) :
    ∀ xs : List Word,
      (kptCandidateRefuterFormula n C xs).eval T = kptCandidateRefuterTest n C xs T
  | [] => rfl
  | x :: rest => by
      have ih := kptCandidateRefuterFormula_eval n C T rest
      by_cases hx : x.length = n
      · cases hcx : evalPure C x <;>
          cases htx : PNP.OracleCircuit.lookup T (wordIndex n x) <;>
          simp [kptCandidateRefuterFormula, kptCandidateRefuterTest, TTFormula.eval, evalTable,
            hx, hcx, htx, ih]
      · simp [kptCandidateRefuterFormula, kptCandidateRefuterTest, hx, ih]

/-- Flip bit `i` of a Boolean word `T`. -/
private def flipBitAt (T : Word) (i : Nat) : Word :=
  T.set i (!(PNP.OracleCircuit.lookup T i))

private theorem flipBitAt_length (T : Word) (i : Nat) : (flipBitAt T i).length = T.length :=
  List.length_set

private theorem lookup_flipBitAt_self {T : Word} {i : Nat} (hi : i < T.length) :
    PNP.OracleCircuit.lookup (flipBitAt T i) i = !(PNP.OracleCircuit.lookup T i) := by
  simp only [flipBitAt, PNP.OracleCircuit.lookup, List.getElem?_set_self hi, Option.getD_some]

private theorem lookup_flipBitAt_ne (T : Word) {i j : Nat} (hne : i ≠ j) :
    PNP.OracleCircuit.lookup (flipBitAt T i) j = PNP.OracleCircuit.lookup T j := by
  simp only [flipBitAt, PNP.OracleCircuit.lookup, List.getElem?_set_ne hne]

private theorem flipBitAt_involutive {T : Word} {i : Nat} (hi : i < T.length) :
    flipBitAt (flipBitAt T i) i = T := by
  let T' := flipBitAt (flipBitAt T i) i
  refine List.ext_getElem (by simp [T', flipBitAt_length]) fun j hj1 hj2 => ?_
  have hj1' : j < T'.length := hj1
  have h1 : T'[j]'hj1' = PNP.OracleCircuit.lookup T' j := by
    simp [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hj1']
  have h2 : T[j]'hj2 = PNP.OracleCircuit.lookup T j := by
    simp [PNP.OracleCircuit.lookup, List.getElem?_eq_getElem hj2]
  change T'[j]'hj1' = T[j]'hj2
  rw [h1, h2]
  by_cases hji : i = j
  · subst hji
    have hi' : i < (flipBitAt T i).length := by rw [flipBitAt_length]; exact hi
    simp only [T', lookup_flipBitAt_self hi', lookup_flipBitAt_self hi, Bool.not_not]
  · simp only [T', lookup_flipBitAt_ne _ hji]

/-- Helper: an involution `φ` on a nodup list `U` mapping `p`-elements to `q`-elements and vice
versa implies `|U.filter p| = |U.filter q|`. -/
private theorem filter_length_eq_of_involution {α : Type} [DecidableEq α]
    (U : List α) (hnd : U.Nodup) (φ : α → α) (p q : α → Bool)
    (hmem : ∀ x ∈ U, φ x ∈ U)
    (hinv : ∀ x ∈ U, φ (φ x) = x)
    (hpq : ∀ x ∈ U, p x = true → q (φ x) = true)
    (hqp : ∀ x ∈ U, q x = true → p (φ x) = true) :
    (U.filter p).length = (U.filter q).length := by
  have hsub_le : ∀ (A B : List α), A.Nodup → (∀ a ∈ A, a ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a tl ih =>
        intro B hndA hsub
        obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hndA
        have haB : a ∈ B := hsub a List.mem_cons_self
        have htl_sub : ∀ x ∈ tl, x ∈ B.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
            (hsub x (List.mem_cons_of_mem a hx))
        have hle := ih (B.erase a) htl_nd htl_sub
        have herase : (B.erase a).length + 1 = B.length := by
          rw [List.length_erase_of_mem haB]
          have hpos : 0 < B.length := List.length_pos_of_mem haB
          omega
        simp only [List.length_cons]
        omega
  have h1 : ((U.filter p).map φ).Nodup := by
    refine (hnd.filter p).map_on fun x hx y hy hxy => ?_
    have hxU := (List.mem_filter.mp hx).1
    have hyU := (List.mem_filter.mp hy).1
    have := congrArg φ hxy
    rwa [hinv x hxU, hinv y hyU] at this
  have hle1 : (U.filter p).length ≤ (U.filter q).length := by
    rw [← List.length_map (f := φ)]
    refine hsub_le ((U.filter p).map φ) (U.filter q) h1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hxU, hpx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hmem x hxU, hpq x hxU hpx⟩
  have h2 : ((U.filter q).map φ).Nodup := by
    refine (hnd.filter q).map_on fun x hx y hy hxy => ?_
    have hxU := (List.mem_filter.mp hx).1
    have hyU := (List.mem_filter.mp hy).1
    have := congrArg φ hxy
    rwa [hinv x hxU, hinv y hyU] at this
  have hle2 : (U.filter q).length ≤ (U.filter p).length := by
    rw [← List.length_map (f := φ)]
    refine hsub_le ((U.filter q).map φ) (U.filter p) h2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hxU, hqx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hmem x hxU, hqp x hxU hqx⟩
  exact Nat.le_antisymm hle1 hle2

/-- Helper: splitting a list filter by a Boolean predicate preserves total count. -/
private theorem filter_length_split {α : Type} (p r : α → Bool) :
    ∀ xs : List α,
      (xs.filter (fun x => p x && r x)).length +
        (xs.filter (fun x => p x && !r x)).length =
      (xs.filter p).length
  | [] => rfl
  | x :: xs => by
      have ih := filter_length_split p r xs
      cases hp : p x <;> cases hr : r x <;>
        simp [List.filter_cons, hp, hr] <;> omega

/-- **Exact bijective uniform survivor count for `k`-query KPT / Herbrand refuters:**
for any `d` distinct `n`-bit inputs `xs`, the number of truth tables `T ∈ allTruthTables n`
that *survive* (i.e., agree with `C` on all `x ∈ xs`, giving `kptCandidateRefuterTest = false`)
satisfies `2 ^ xs.length * survivors = 2 ^ (2 ^ n)`. -/
theorem kptCandidateRefuterTest_exact_survivor_count (n : Nat) (C : PNP.OracleCircuit.Circuit) :
    ∀ xs : List Word, xs.Nodup → (∀ x ∈ xs, x.length = n) →
      2 ^ xs.length *
        ((allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C xs T)).length =
      2 ^ (2 ^ n)
  | [], _, _ => by
      have hall : (allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C [] T) =
          allTruthTables n := List.filter_eq_self.mpr fun _ _ => rfl
      simp [hall, allTruthTables_length]
  | x :: xs, hnd, hlen => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_len : x.length = n := hlen x List.mem_cons_self
      have hxs_len : ∀ y ∈ xs, y.length = n := fun y hy => hlen y (List.mem_cons_of_mem x hy)
      have ih := kptCandidateRefuterTest_exact_survivor_count n C xs hxs_nd hxs_len
      let p : Word → Bool := fun T => !kptCandidateRefuterTest n C xs T
      let r : Word → Bool := fun T => decide (evalPure C x = evalTable n T x)
      have hcons_eq :
          (allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C (x :: xs) T) =
            (allTruthTables n).filter (fun T => p T && r T) := by
        refine List.filter_congr fun T _ => ?_
        simp only [p, r, kptCandidateRefuterTest, List.any_cons, Bool.not_or, hx_len, true_and]
        cases hdec : decide (evalPure C x = evalTable n T x) with
        | true =>
            have heq := of_decide_eq_true hdec
            simp [heq]
        | false =>
            have hne : evalPure C x ≠ evalTable n T x := by
              intro h; simp [h] at hdec
            simp [hne]
      let idx := wordIndex n x
      have hidx_lt : idx < 2 ^ n := wordIndex_lt_two_pow hx_len
      have hflip_eval_self : ∀ T : Word, T.length = 2 ^ n →
          evalTable n (flipBitAt T idx) x = !(evalTable n T x) := by
        intro T hT
        simp only [evalTable, hx_len, ↓reduceIte]
        exact lookup_flipBitAt_self (by rw [hT]; exact hidx_lt)
      have hflip_eval_other : ∀ T : Word, ∀ y ∈ xs,
          evalTable n (flipBitAt T idx) y = evalTable n T y := by
        intro T y hy
        have hy_len : y.length = n := hxs_len y hy
        have hne_idx : idx ≠ wordIndex n y := fun heq =>
          hx_not ((wordIndex_injective hx_len hy_len heq) ▸ hy)
        simp only [evalTable, hy_len, ↓reduceIte]
        exact lookup_flipBitAt_ne T hne_idx
      have hflip_p : ∀ T : Word, p (flipBitAt T idx) = p T := by
        intro T
        simp only [p, kptCandidateRefuterTest]
        congr 1
        refine Bool.eq_iff_iff.mpr ?_
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨y, hy, h⟩
          exact ⟨y, hy, by rwa [hflip_eval_other T y hy] at h⟩
        · rintro ⟨y, hy, h⟩
          exact ⟨y, hy, by rwa [hflip_eval_other T y hy]⟩
      have hbij :
          ((allTruthTables n).filter (fun T => p T && r T)).length =
            ((allTruthTables n).filter (fun T => p T && !r T)).length := by
        refine filter_length_eq_of_involution (allTruthTables n) (allTruthTables_nodup n)
          (fun T => flipBitAt T idx) (fun T => p T && r T) (fun T => p T && !r T) ?_ ?_ ?_ ?_
        · intro T hT
          rw [mem_allTruthTables_iff] at hT ⊢
          rw [flipBitAt_length, hT]
        · intro T hT
          have hTlen := (mem_allTruthTables_iff n T).mp hT
          exact flipBitAt_involutive (by rw [hTlen]; exact hidx_lt)
        · intro T hT hpr
          have hTlen := (mem_allTruthTables_iff n T).mp hT
          simp only [Bool.and_eq_true, Bool.not_eq_true', hflip_p T] at hpr ⊢
          refine ⟨hpr.1, ?_⟩
          simp only [r, decide_eq_true_eq, decide_eq_false_iff_not] at hpr ⊢
          rw [hflip_eval_self T hTlen, ← hpr.2]
          cases evalPure C x <;> decide
        · intro T hT hpr
          have hTlen := (mem_allTruthTables_iff n T).mp hT
          simp only [Bool.and_eq_true, Bool.not_eq_true', hflip_p T] at hpr ⊢
          refine ⟨hpr.1, ?_⟩
          simp only [r, decide_eq_true_eq, decide_eq_false_iff_not] at hpr ⊢
          rw [hflip_eval_self T hTlen]
          cases hcx : evalPure C x <;> cases htx : evalTable n T x <;> simp_all
      have hsplit := filter_length_split p r (allTruthTables n)
      rw [hcons_eq, List.length_cons, Nat.pow_succ]
      have h2 : 2 * ((allTruthTables n).filter (fun T => p T && r T)).length =
          ((allTruthTables n).filter p).length := by omega
      calc
        2 ^ xs.length * 2 * ((allTruthTables n).filter (fun T => p T && r T)).length
            = 2 ^ xs.length * (2 * ((allTruthTables n).filter (fun T => p T && r T)).length) :=
              Nat.mul_assoc _ _ _
        _ = 2 ^ xs.length * ((allTruthTables n).filter p).length := by rw [h2]
        _ = 2 ^ (2 ^ n) := ih

/-- **Quantitative acceptance count for `k`-query KPT / Herbrand refuters:** for `d` distinct
`n`-bit candidate queries `xs`, if `d ≥ 1` then `kptCandidateRefuterTest n C xs` accepts at
least half of all `2 ^ (2 ^ n)` truth tables (`2 * hits ≥ 2 ^ (2 ^ n)`). -/
theorem kptCandidateRefuterTest_density_half (n : Nat) (C : PNP.OracleCircuit.Circuit)
    (xs : List Word) (hnd : xs.Nodup) (hlen : ∀ x ∈ xs, x.length = n) (hne : 1 ≤ xs.length) :
    2 ^ (2 ^ n) ≤
      2 * ((allTruthTables n).filter (kptCandidateRefuterTest n C xs)).length := by
  have hsurv := kptCandidateRefuterTest_exact_survivor_count n C xs hnd hlen
  have hsplit :
      ((allTruthTables n).filter (kptCandidateRefuterTest n C xs)).length +
        ((allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C xs T)).length =
      2 ^ (2 ^ n) := by
    have hs := filter_length_split (fun _ : Word => true) (kptCandidateRefuterTest n C xs)
      (allTruthTables n)
    simp only [Bool.true_and] at hs
    have htr : (allTruthTables n).filter (fun _ => true) = allTruthTables n :=
      List.filter_eq_self.mpr fun _ _ => rfl
    rw [htr, allTruthTables_length] at hs
    exact hs
  have h2le : 2 ≤ 2 ^ xs.length := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ xs.length := Nat.pow_le_pow_right (by omega) hne
  have hmul : 2 * ((allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C xs T)).length ≤
      2 ^ (2 ^ n) := by
    calc
      2 * ((allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C xs T)).length
          ≤ 2 ^ xs.length *
              ((allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C xs T)).length :=
            Nat.mul_le_mul_right _ h2le
      _ = 2 ^ (2 ^ n) := hsurv
  omega

/-- Helper: filtering a list by an identically-false predicate yields `[]`. -/
private theorem filter_nil_of_all_false {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hx => by
      have h0 : p x = false := hx x List.mem_cons_self
      simp [List.filter_cons, h0,
        filter_nil_of_all_false p xs (fun y hy => hx y (List.mem_cons_of_mem x hy))]

/-- **Core Generator-Breaking Theorem (`useful_and_large_breaks_smallCircuitPRG`):** any
truth-table property `D` that rejects `InTTGenRange n (S n)` for all `n ≥ n₀` (with `1 ≤ S n`)
and satisfies `LargeDensity D invDenom` achieves `prgHits G D n = 0` and distinguishing advantage
`≥ 1 / invDenom n` against every `SmallCircuitPRG S`. -/
theorem useful_and_large_breaks_smallCircuitPRG {S invDenom : Nat → Nat}
    (G : SmallCircuitPRG S) {D : TruthTableProperty}
    (hS : ∀ n, 1 ≤ S n)
    (hRej : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, InTTGenRange n (S n) f → D n f = false)
    (hLarge : LargeDensity D invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      prgHits G D n = 0 ∧
      2 ^ (2 ^ n) ≤ invDenom n * uniformHits D n ∧
      DistinguishesPRG G D invDenom n := by
  obtain ⟨n₀, hn₀⟩ := hRej
  refine ⟨n₀, fun n hn => ?_⟩
  have hfz : prgHits G D n = 0 := by
    unfold prgHits
    rw [filter_nil_of_all_false _ (List.finRange (G.seedCount n)) fun z _ =>
      hn₀ n hn (G.output n z) (G.output_in_ttGenRange n (hS n) z)]
    rfl
  have hld : 2 ^ (2 ^ n) ≤ invDenom n * uniformHits D n := hLarge n
  refine ⟨hfz, hld, ?_⟩
  unfold DistinguishesPRG prgDistinguishGap
  dsimp only
  simp only [hfz, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_right (G.seedCount n) hld
  rw [Nat.mul_comm (2 ^ 2 ^ n), Nat.mul_assoc] at hmul
  exact hmul

/-- **KPT Student-Breaking Engine (`uniform_kpt_student_breaks_prg`):** if a truth-table property
`D` certifies the existence of a winning `KPTCircuitLBStudent n (S n) f` for every `2 ^ n`-bit
truth table `f` accepted by `D`, and `D` satisfies `LargeDensity D invDenom`, then `D` breaks
every `SmallCircuitPRG S` with zero false positives and advantage `≥ 1 / invDenom n`. -/
theorem uniform_kpt_student_breaks_prg {S invDenom : Nat → Nat}
    (G : SmallCircuitPRG S) (hS : ∀ n, 1 ≤ S n) {D : TruthTableProperty}
    (hKPT : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, f.length = 2 ^ n → D n f = true →
      Nonempty (KPTCircuitLBStudent n (S n) f))
    (hLarge : LargeDensity D invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      prgHits G D n = 0 ∧ DistinguishesPRG G D invDenom n := by
  obtain ⟨n₀, hn₀⟩ := hKPT
  have hRej : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, InTTGenRange n (S n) f → D n f = false := by
    refine ⟨n₀, fun n hn f hin => ?_⟩
    cases hD : D n f with
    | false => rfl
    | true =>
        obtain ⟨desc, _, rfl⟩ := hin
        have hlen : (evalMulti (universalTTGen n (S n)) desc).length = 2 ^ n := by
          rw [evalMulti_length, universalTTGen_outputs_length]
        obtain ⟨St⟩ := hn₀ n hn _ hlen hD
        have hlb : CircuitLB n (S n) (evalMulti (universalTTGen n (S n)) desc) :=
          St.to_circuitLB hlen
        have hnot := (circuitLB_iff_not_in_ttGenRange n (S n) (hS n) _).mp hlb |>.2
        exact absurd ⟨desc, by assumption, rfl⟩ hnot
  obtain ⟨m₀, hm₀⟩ := useful_and_large_breaks_smallCircuitPRG G hS hRej hLarge
  exact ⟨m₀, fun n hn => ⟨(hm₀ n hn).1, (hm₀ n hn).2.2⟩⟩

/-- **Split Bounded-Arithmetic PRG-Breaking Engine (`splitBA_circuitLB_breaks_smallCircuitPRG`):**
any family of split bounded-arithmetic proofs `π n : SplitCircuitLBProof n (S n) (A n)` (`1 ≤ S n`)
whose left premise `A n` holds on at least `2 ^ (2 ^ n) / invDenom n` truth tables extracts an
explicit Boolean formula family `I n : TTFormula (2 ^ n)` of size `≤ (π n).size` that breaks
every `SmallCircuitPRG S` with zero false positives and distinguishing advantage
`≥ 1 / invDenom n`. -/
theorem splitBA_circuitLB_breaks_smallCircuitPRG {S invDenom : Nat → Nat}
    (G : SmallCircuitPRG S) (hS : ∀ n, 1 ≤ S n)
    (A : (n : Nat) → SideForm (2 ^ n))
    (π : (n : Nat) → SplitCircuitLBProof n (S n) (A n))
    (hLarge : LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom) :
    let I := fun n => extractInterpolant (π n)
    (∀ n, (I n).size ≤ (π n).size) ∧
      ∀ n : Nat, prgHits G (ttFormulaFamilyProp I) n = 0 ∧
        DistinguishesPRG G (ttFormulaFamilyProp I) invDenom n := by
  intro I
  have hRej : ∀ n : Nat, ∀ f : Word, InTTGenRange n (S n) f →
      ttFormulaFamilyProp I n f = false :=
    fun n f hin => (splitBA_circuitLB_extracts_useful_interpolant (π n)).2.2 f hin
  obtain ⟨n₀, hn₀⟩ := useful_and_large_breaks_smallCircuitPRG G hS ⟨0, fun n _ => hRej n⟩ hLarge
  refine ⟨fun n => extractInterpolant_size_le (π n), fun n => ?_⟩
  have hfz : prgHits G (ttFormulaFamilyProp I) n = 0 := by
    unfold prgHits
    rw [filter_nil_of_all_false _ (List.finRange (G.seedCount n)) fun z _ =>
      hRej n (G.output n z) (G.output_in_ttGenRange n (hS n) z)]
    rfl
  refine ⟨hfz, ?_⟩
  unfold DistinguishesPRG prgDistinguishGap
  dsimp only
  simp only [hfz, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_right (G.seedCount n) (hLarge n)
  rw [Nat.mul_comm (2 ^ 2 ^ n), Nat.mul_assoc] at hmul
  exact hmul

/-- **Split Bounded-Arithmetic PRF-Breaking Engine (`splitBA_bitSizeLB_breaks_prfEnsemble`):**
any family of `SplitBitSizeLBProof n (S n) (A n)` whose extracted interpolant family is large
achieves zero false positives and advantage `≥ 1 / invDenom n` against every `PRFEnsemble S`. -/
theorem splitBA_bitSizeLB_breaks_prfEnsemble {S invDenom : Nat → Nat}
    (F : PRFEnsemble S) (A : (n : Nat) → SideForm (2 ^ n))
    (π : (n : Nat) → SplitBitSizeLBProof n (S n) (A n))
    (hLarge : LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom) :
    let I := fun n => extractInterpolant (π n)
    (∀ n, (I n).size ≤ (π n).size) ∧
      ∃ n₀ : Nat, ∀ n ≥ n₀,
        prfHits F (ttFormulaFamilyProp I) n = 0 ∧
        DistinguishesPRFWithInvAdvantage F (ttFormulaFamilyProp I) invDenom n := by
  intro I
  have hExt := splitBA_bitSizeLB_extracts_useful_property S A π
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F hExt.2.2 hLarge
  exact ⟨hExt.1, n₀, fun n hn => ⟨(hn₀ n hn).1, (hn₀ n hn).2.2⟩⟩

/-! ## Section 3: Razborov's Main Conditional Unprovability Theorem -/

/-- **Unprovability in Split Bounded Arithmetic under `HasStrongPRG`:**
assuming `HasStrongPRG S invDenom 𝒟` (with `1 ≤ S n`), there exists NO family of split
bounded-arithmetic circuit lower-bound proofs `π n : SplitCircuitLBProof n (S n) (A n)` whose
extracted interpolant family lies in `𝒟` and satisfies `LargeDensity ... invDenom`. -/
theorem splitBA_cannot_prove_circuitLB_under_strong_prg {S invDenom : Nat → Nat}
    {𝒟 : TruthTableProperty → Prop} (hS : ∀ n, 1 ≤ S n)
    (hPRG : HasStrongPRG S invDenom 𝒟)
    (A : (n : Nat) → SideForm (2 ^ n)) :
    ¬ ∃ π : (n : Nat) → SplitCircuitLBProof n (S n) (A n),
        𝒟 (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) ∧
        LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom := by
  obtain ⟨G, hSec⟩ := hPRG
  rintro ⟨π, hInD, hLarge⟩
  have hbrk := (splitBA_circuitLB_breaks_smallCircuitPRG G hS A π hLarge).2
  exact hSec _ hInD ⟨0, fun n _ => (hbrk n).2⟩

/-- **Unprovability of `KPT`-witnessed large circuit lower bounds under `HasStrongPRG`:**
under `HasStrongPRG S invDenom 𝒟` (`1 ≤ S n`), no property `D ∈ 𝒟` of density `≥ 1 / invDenom n`
can uniformly certify `KPTCircuitLBStudent n (S n) f` for all sufficiently large `n`. -/
theorem kpt_student_circuitLB_unprovable_under_strong_prg {S invDenom : Nat → Nat}
    {𝒟 : TruthTableProperty → Prop} (hS : ∀ n, 1 ≤ S n)
    (hPRG : HasStrongPRG S invDenom 𝒟)
    (D : TruthTableProperty) (hInD : 𝒟 D) (hLarge : LargeDensity D invDenom) :
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, f.length = 2 ^ n → D n f = true →
        Nonempty (KPTCircuitLBStudent n (S n) f) := by
  obtain ⟨G, hSec⟩ := hPRG
  intro hKPT
  obtain ⟨n₀, hn₀⟩ := uniform_kpt_student_breaks_prg G hS hKPT hLarge
  exact hSec D hInD ⟨n₀, fun n hn => (hn₀ n hn).2⟩

/-- **Unprovability in Split Bounded Arithmetic under `HasStrongBitSizePRG`:**
assuming `HasStrongBitSizePRG S invDenom 𝒟`, no family of `SplitBitSizeLBProof n (S n) (A n)`
can extract a large interpolant in `𝒟`. -/
theorem splitBA_cannot_prove_bitSizeLB_under_prf {S invDenom : Nat → Nat}
    {𝒟 : TruthTableProperty → Prop}
    (hPRG : HasStrongBitSizePRG S invDenom 𝒟)
    (A : (n : Nat) → SideForm (2 ^ n)) :
    ¬ ∃ π : (n : Nat) → SplitBitSizeLBProof n (S n) (A n),
        𝒟 (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) ∧
        LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom := by
  obtain ⟨F, hSec⟩ := hPRG
  rintro ⟨π, hInD, hLarge⟩
  obtain ⟨_, n₀, hn₀⟩ := splitBA_bitSizeLB_breaks_prfEnsemble F A π hLarge
  exact hSec _ hInD ⟨n₀, fun n hn => (hn₀ n hn).2⟩

/-- **Bounded-arithmetic hierarchy unprovability (`PV₁`, `S¹₂`, `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, `S²₂`):**
under demi-secure pseudorandom function families against `Σ⁰_b` (respectively `Σ¹_b`) truth-table
tests, none of `S¹₂` (hence `PV₁`), `IS¹₂`, `S¹₂(Π₁ᵇ)`, `T¹₂`, or `S²₂` proves `tableLBForm`
from any large `Σ⁰_b` (respectively `Σ¹_b`) premise. -/
theorem ba_hierarchy_cannot_prove_natural_lb_under_prf (sizeBd : PV1Func false 1)
    (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N))) (invDenom : Nat → Nat) :
    (DemiSecurePRF F IsSigma0bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma0b premise = true →
        LargeDensity (tableSigma0bProp premise) invDenom →
        ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
        ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
        ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ S22Proof [] [tableLBForm premise sizeBd]) ∧
    (DemiSecurePRF F IsSigma1bTableTest invDenom →
      ∀ premise : BussForm 1, IsSigma1b premise = true →
        LargeDensity (tableSigma1bProp premise) invDenom →
        ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
        ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
        ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
        ¬ S22Proof [] [tableLBForm premise sizeBd]) :=
  ⟨fun hSec premise h0 hL => pv1_s12_cannot_prove_circuit_lb_under_prf premise sizeBd h0 F hSec hL,
   fun hSec premise h1 hL =>
     s22_cannot_prove_circuit_lb_under_subexp_prf premise sizeBd h1 F hSec hL⟩

/-- **`SAT ∉ P/poly` refuter extraction and conditional unprovability barrier:**
1. Any `S¹₂(Π₁ᵇ)` proof of `satCircuitLBForm ver witBd sizeBd` extracts a constant-round `PV₁`
   KPT Student refuter computed by a polynomial-time clocked `BinaryMachine`.
2. Any `S²₂` proof of `satCircuitLBForm ver witBd sizeBd` extracts a polynomial-query `FP^{NP}`
   refuter catching genuine errors on the `NP` language.
3. Under `HasStrongPRG S invDenom 𝒟` (`1 ≤ S n`), no split bounded-arithmetic proof deriving
   `CircuitLB` (including any split formalization of `SAT ∉ P/poly`) can admit a dense interpolant
   in `𝒟`.
4. Under a `PRFSecure` circuit ensemble and `CodeSimulation`, `S²₂` cannot prove `tableLBForm`
   from any large constructive `Σ⁰_b` hardness premise. -/
theorem sat_not_in_ppoly_refuter_and_split_barrier :
    (∀ {ver : PV1Func false 2} {witBd sizeBd : PV1Func false 1},
      S12KPTProof [] [satCircuitLBForm ver witBd sizeBd] →
      ∃ (K : Nat) (stepFn : PV1Func false 2) (g : List Bool → List Bool),
        1 ≤ K ∧
        PNP.HeytingFPBinaryBridge.BMPolyTimeFn g ∧
        ∀ (N C : Nat), C ≤ evalPV1Pure sizeBd (fun _ => N) →
          ∀ T : List (Nat × Nat) → Nat → Nat,
            IsHonestCoNPTeacher (satCircuitLBExBound witBd) (satCircuitLBAllBound witBd)
              (satCircuitLBMatrix ver witBd sizeBd) (pairNat N C) T →
            (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
              (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).2.length < K ∧
            fstNat (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
              (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).1 ≤ N ∧
            NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
              (fstNat (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
                (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).1)
              (sndNat (runKPTStudentRec stepFn (satCircuitLBAllBound witBd)
                (satCircuitLBMatrix ver witBd sizeBd) T (pairNat N C) K []).1)) ∧
    (∀ {ver : PV1Func false 2} {witBd sizeBd : PV1Func false 1},
      S22Proof [] [satCircuitLBForm ver witBd sizeBd] →
      ∃ M : FPNPFunc,
        (∀ N C : Nat, C ≤ evalPV1Pure sizeBd (fun _ => N) →
          fstNat (evalFPNP M (pairNat N C)) ≤ N ∧
          NPCircuitError (verFn ver) (evalPV1Pure witBd (fun _ => N)) C
            (fstNat (evalFPNP M (pairNat N C))) (sndNat (evalFPNP M (pairNat N C)))) ∧
        (∀ u : Nat, oracleQueriesOPV1 M (fun _ => u) ≤
          (queryPolyOPV1 M).eval (PNP.PV1BoundedArithmetic.bitLen u))) ∧
    (∀ {S invDenom : Nat → Nat} {𝒟 : TruthTableProperty → Prop},
      (∀ n, 1 ≤ S n) → HasStrongPRG S invDenom 𝒟 →
      ∀ A : (n : Nat) → SideForm (2 ^ n),
        ¬ ∃ π : (n : Nat) → SplitCircuitLBProof n (S n) (A n),
          𝒟 (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) ∧
          LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom) ∧
    (∀ (premise : BussForm 1) (sizeBd : PV1Func false 1) (S invDenom : Nat → Nat),
      IsSigma0b premise = true →
      CodeSimulation S (fun N => evalPV1Pure sizeBd (fun _ => N)) →
      ∀ F : PRFEnsemble S, PRFSecure F invDenom →
        ConstructiveProperty (tableSigma0bProp premise) →
        LargeDensity (tableSigma0bProp premise) invDenom →
        ¬ S22Proof [] [tableLBForm premise sizeBd]) :=
  ⟨fun π => by
     obtain ⟨K, stepFn, g, hK, hbm, _, hwin⟩ :=
       s12_sat_circuit_lb_extracts_kpt_student_refuter π
     exact ⟨K, stepFn, g, hK, hbm, hwin⟩,
   fun π => s22_circuit_lb_extracts_fpNP_refuter π,
   fun hS hPRG A => splitBA_cannot_prove_circuitLB_under_strong_prg hS hPRG A,
   fun premise sizeBd _ _ h0 hsim F hSec hCons hLarge =>
     s22_cannot_prove_natural_lb_under_secure_prf_ensemble premise sizeBd h0 hsim F hSec hCons
       hLarge⟩

/-- **Razborov's (1995) Main Conditional Unprovability Theorem (Bundled):**
combines the four pillars of the PRG-to-unprovability engine:
1. Quantitative `k`-query KPT/Herbrand refuter exact survivor count (`2 ^ d * survivors = 2 ^ (2^n)`);
2. Split bounded-arithmetic unprovability under `HasStrongPRG`;
3. `KPT`-witnessed large circuit-LB unprovability under `HasStrongPRG`;
4. `PV₁` / `S¹₂` / `S¹₂(Π₁ᵇ)` / `T¹₂` / `S²₂` unprovability and `SAT ∉ P/poly` refuter/split
   barriers under `HasStrongPRG` / `PRFSecure` / `DemiSecurePRF`. -/
theorem razborov_1995_main_unprovability_theorem :
    (∀ (n : Nat) (C : PNP.OracleCircuit.Circuit) (xs : List Word),
      xs.Nodup → (∀ x ∈ xs, x.length = n) →
      2 ^ xs.length *
        ((allTruthTables n).filter (fun T => !kptCandidateRefuterTest n C xs T)).length =
      2 ^ (2 ^ n)) ∧
    (∀ {S invDenom : Nat → Nat} {𝒟 : TruthTableProperty → Prop},
      (∀ n, 1 ≤ S n) → HasStrongPRG S invDenom 𝒟 →
      ∀ A : (n : Nat) → SideForm (2 ^ n),
        ¬ ∃ π : (n : Nat) → SplitCircuitLBProof n (S n) (A n),
          𝒟 (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) ∧
          LargeDensity (ttFormulaFamilyProp (fun n => extractInterpolant (π n))) invDenom) ∧
    (∀ {S invDenom : Nat → Nat} {𝒟 : TruthTableProperty → Prop},
      (∀ n, 1 ≤ S n) → HasStrongPRG S invDenom 𝒟 →
      ∀ D : TruthTableProperty, 𝒟 D → LargeDensity D invDenom →
        ¬ ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ f : Word, f.length = 2 ^ n → D n f = true →
          Nonempty (KPTCircuitLBStudent n (S n) f)) ∧
    (∀ (sizeBd : PV1Func false 1) (F : CodePRF (fun N => evalPV1Pure sizeBd (fun _ => N)))
      (invDenom : Nat → Nat),
      (DemiSecurePRF F IsSigma0bTableTest invDenom →
        ∀ premise : BussForm 1, IsSigma0b premise = true →
          LargeDensity (tableSigma0bProp premise) invDenom →
          ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
          ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
          ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
          ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
          ¬ S22Proof [] [tableLBForm premise sizeBd]) ∧
      (DemiSecurePRF F IsSigma1bTableTest invDenom →
        ∀ premise : BussForm 1, IsSigma1b premise = true →
          LargeDensity (tableSigma1bProp premise) invDenom →
          ¬ S12Proof [] [tableLBForm premise sizeBd] ∧
          ¬ IS12Proof [] (tableLBForm premise sizeBd) ∧
          ¬ S12KPTProof [] [tableLBForm premise sizeBd] ∧
          ¬ T12Proof [] [tableLBForm premise sizeBd] ∧
          ¬ S22Proof [] [tableLBForm premise sizeBd])) ∧
    (type_of% sat_not_in_ppoly_refuter_and_split_barrier) :=
  ⟨kptCandidateRefuterTest_exact_survivor_count,
   fun hS hPRG A => splitBA_cannot_prove_circuitLB_under_strong_prg hS hPRG A,
   fun hS hPRG D hInD hLarge =>
     kpt_student_circuitLB_unprovable_under_strong_prg hS hPRG D hInD hLarge,
   ba_hierarchy_cannot_prove_natural_lb_under_prf,
   sat_not_in_ppoly_refuter_and_split_barrier⟩

end PNP.Razborov95Unprovability
