/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL05SharpnessAndWitnessTheorem
import PNP.NaturalProofsBarrier
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Fortnow–Lutz (2005) Prediction and Dimension — Unified Atlas and Five Public `PNP` Bridges

This capstone atlas unites our three-module formalization of Lance Fortnow and Jack H. Lutz
(2005), *"Prediction and Dimension"*, *Journal of Computer and System Sciences*
**70**(4):570–589 (`doi:10.1016/j.jcss.2004.10.007`; preliminary version in *19th STACS '02*,
LNCS 2285, pp. 380–395, 2002, `doi:10.1007/3-540-45435-7_26`) across
`FL05SGaleAndLogLossPredictorCore`, `FL05ResourceDimensionAndCompEquivCore`, and
`FL05SharpnessAndWitnessTheorem`, with five live public `PNP` repository bridges:

1. **Bridge 1 (`PNP.NaturalProofsBarrier`):**
   Connects the unconditional dimension-to-measure bridge (`dim_Δ(X) < 1 → μ_Δ(X) = 0`) and
   the `μ_p = 0 ∧ dim_p = 1/2` contrast with Razborov–Rudich natural proofs
   (`razborov_rudich_natural_proofs_barrier`) and `firstHardTable` anti-largeness evasion
   (`firstHardTable_useful_yet_anti_large`, `firstHardTable_anti_large_against_quasipoly`).
2. **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
   Embeds `ClassP` inside `InPPoly` via `inP_implies_inPPoly`, places `diagonalHardLang`
   outside `ClassP` via `diagonalHardLang_not_inPPoly`, and unites `dim_p(P) = dim_p(SPARSE) = 0`
   with witness-circuit Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **Bridge 3 (`PNP.FiniteAutomata`):**
   Compiles every finite-state `DFA Bool Q` (`[Fintype Q]`) into a linear-time
   `BinaryMachine.Program` (`|x| + 1` steps), proving `ClassREGULAR ⊆ ClassP`,
   `dim_p(ClassREGULAR) = 0`, and `HasMeasureZero .p ClassREGULAR`, covering every
   `FiniteAutomata.decideWord words` (also in `ClassSPARSE`) and every
   `FiniteAutomata.diagonal_language_regular` language.
4. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
   Connects the exact dimension separation `dim_p(P) = 0 < dim_p(E) = 1`, `dim_{p_2}(EXP) = 1`,
   and `dim_Δ = predRate_Δ` with Chandra–Kozen–Stockmeyer's `ALOGSPACE = P`, `APSPACE = EXPTIME`,
   and `Σ_k ⊆ APTIME ⊆ PSPACE` path-replay simulations (`alogspace_p_simulations`,
   `apspace_exptime_simulations`, `sigma_in_dspace`).
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
   Unites the complete Fortnow–Lutz (2005) duality, class dimensions, and sharpness results
   with the choice-free constructive separations (active-variable SAT equivalence and
   `¬InPPoly diagonalHardLang`) and `four_barrier_and_escape_route_synthesis`, isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and
   the unified atlas theorem.
-/

namespace PNP.PredictionAndDimensionFortnowLutz05Atlas

open PNP.FL05SGaleAndLogLossPredictorCore
open PNP.FL05ResourceDimensionAndCompEquivCore
open PNP.FL05SharpnessAndWitnessTheorem
open PNP.BinaryMachine
open PNP.SATCertificate

/-! ## Bridge 1: `PNP.NaturalProofsBarrier` -/

/-- **Bridge 1 (`fl05_bridge_natural_proofs`):**
Unites the Fortnow–Lutz dimension-to-measure bridge (`dim_Δ(X) < 1 → μ_Δ(X) = 0`) and the
measure-zero positive-dimension witness `HalfDensitySet` (`μ_p = 0 ∧ dim_p = 1/2`) with
Razborov–Rudich natural-proofs hardness and `firstHardTable` anti-largeness evasion. -/
theorem fl05_bridge_natural_proofs :
    (∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X < 1 → HasMeasureZero Δ X) ∧
    (HasMeasureZero .p HalfDensitySet ∧ dim .p HalfDensitySet = 1 / 2) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      ∀ invDenom : Nat → Nat,
        (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ PNP.NaturalProofsBarrier.LargeDensity
              (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom) :=
  ⟨fl05_dim_lt_one_implies_measure_zero,
   ⟨fl05_measure_zero_positive_dim_contrast.1, fl05_measure_zero_positive_dim_contrast.2.1⟩,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS⟩

/-! ## Bridge 2: `PNP.ConstructiveKarpLipton` -/

/-- Every characteristic sequence in `ClassP` corresponds to a language in `InPPoly`. -/
theorem fl05_classP_subset_inPPoly :
    ClassP ⊆ { S : BitSeq | PNP.ConstructiveKarpLipton.InPPoly (langOfSeq S) } :=
  fun _ hS => PNP.ConstructiveKarpLipton.inP_implies_inPPoly hS

/-- `ConstructiveKarpLipton.diagonalHardLang` does not belong to `ClassP`. -/
theorem fl05_diagonalHardLang_not_in_classP :
    charSeq PNP.ConstructiveKarpLipton.diagonalHardLang ∉ ClassP := by
  intro hmem
  have hpp : PNP.ConstructiveKarpLipton.InPPoly
      (langOfSeq (charSeq PNP.ConstructiveKarpLipton.diagonalHardLang)) :=
    fl05_classP_subset_inPPoly hmem
  rw [langOfSeq_charSeq] at hpp
  exact PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly hpp

/-- **Bridge 2 (`fl05_bridge_constructive_karp_lipton`):**
Connects `dim_p(P) = dim_p(SPARSE) = 0`, `ClassP ⊆ InPPoly`, and `diagonalHardLang ∉ ClassP`
with `ConstructiveKarpLipton.diagonalHardLang_not_inPPoly` and witness-circuit Karp–Lipton
collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem fl05_bridge_constructive_karp_lipton :
    dim .p ClassP = 0 ∧
    dim .p ClassSPARSE = 0 ∧
    ClassP ⊆ { S : BitSeq | PNP.ConstructiveKarpLipton.InPPoly (langOfSeq S) } ∧
    charSeq PNP.ConstructiveKarpLipton.diagonalHardLang ∉ ClassP ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : BinStr) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fl05_p_dim_zero,
   fl05_sparse_dim_zero,
   fl05_classP_subset_inPPoly,
   fl05_diagonalHardLang_not_in_classP,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Bridge 3: `PNP.FiniteAutomata` (`REGULAR ⊆ P`, `dim_p(REGULAR) = 0`) -/

/-- Single transition-table row of the compiled `BinaryMachine.Program` for state `q : Fin k`:
- on blank (`0`): writes `some (accF q)` (`5` for `true`, `4` for `false`) and jumps to halt state `k + 1` or `k`,
- on `some false` (`1`): moves right (`2`) into state `δ q false`,
- on `some true` (`2`): moves right (`2`) into state `δ q true`. -/
def dfaRow (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool) (q : Fin k) :
    List BinaryMachine.Instruction :=
  [(if accF q then k + 1 else k, if accF q then 5 else 4),
   ((δ q false).val, 2),
   ((δ q true).val, 2)]

/-- Linear-time `BinaryMachine.Program` of `k + 2` states compiling any `k`-state binary DFA. -/
def dfaProg (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool) : BinaryMachine.Program :=
  (List.finRange k).map (dfaRow k δ accF) ++
    [[(k, 0), (k, 0), (k, 0)], [(k + 1, 0), (k + 1, 0), (k + 1, 0)]]

/-- Length of `dfaProg k δ accF` is `k + 2`. -/
theorem dfaProg_length (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool) :
    (dfaProg k δ accF).length = k + 2 := by
  simp [dfaProg]

/-- Row lookup in `dfaProg k δ accF` at active state `q : Fin k`. -/
theorem dfaProg_getElem_fin (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool)
    (q : Fin k) :
    GetElem?.getElem? (dfaProg k δ accF) q.val = some (dfaRow k δ accF q) := by
  unfold dfaProg
  have hlt : q.val < ((List.finRange k).map (dfaRow k δ accF)).length := by
    simp [q.isLt]
  rw [List.getElem?_append_left hlt, List.getElem?_map]
  have hfin : GetElem?.getElem? (List.finRange k) q.val = some q := by
    rw [List.getElem?_eq_getElem (by simp [q.isLt])]
    simp
  rw [hfin]
  rfl

/-- Row lookup in `dfaProg k δ accF` at the false-halting state `k`. -/
theorem dfaProg_getElem_haltFalse (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool) :
    GetElem?.getElem? (dfaProg k δ accF) k = some [(k, 0), (k, 0), (k, 0)] := by
  unfold dfaProg
  have hlen : ((List.finRange k).map (dfaRow k δ accF)).length = k := by simp
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- Row lookup in `dfaProg k δ accF` at the true-halting state `k + 1`. -/
theorem dfaProg_getElem_haltTrue (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool) :
    GetElem?.getElem? (dfaProg k δ accF) (k + 1) = some [(k + 1, 0), (k + 1, 0), (k + 1, 0)] := by
  unfold dfaProg
  have hlen : ((List.finRange k).map (dfaRow k δ accF)).length = k := by simp
  rw [List.getElem?_append_right (by omega), hlen]
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub]
  rfl

/-- Exact `Encodable.encode` values on `BinaryMachine.Symbol = Option Bool`. -/
theorem encode_symbol_values :
    Encodable.encode (none : BinaryMachine.Symbol) = 0 ∧
    Encodable.encode (some false : BinaryMachine.Symbol) = 1 ∧
    Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by
  decide

/-- Scanning `rest` from state `q` advances `dfaProg` in `rest.length` steps to state
`rest.foldl δ q` with blank head and empty right tape. -/
theorem dfaProg_scan (k : Nat) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool)
    (rest : BinStr) (q : Fin k) (leftTape : List BinaryMachine.Symbol) :
    ∃ leftFinal : List BinaryMachine.Symbol,
      (BinaryMachine.boundedRun (dfaProg k δ accF) rest.length
        (q.val, leftTape, (rest.map some).head?.getD none, (rest.map some).tail)).1 =
        ((rest.foldl δ q).val, leftFinal, none, []) := by
  induction rest generalizing q leftTape with
  | nil =>
      exact ⟨leftTape, rfl⟩
  | cons b bs ih =>
      have hstep1 : BinaryMachine.step (dfaProg k δ accF)
          (q.val, leftTape, some b, bs.map some) =
          some ((δ q b).val, some b :: leftTape,
            (bs.map some).head?.getD none, (bs.map some).tail) := by
        unfold BinaryMachine.step BinaryMachine.lookup
        rw [dfaProg_getElem_fin]
        have hlt : (δ q b).val < (dfaProg k δ accF).length := by
          rw [dfaProg_length]; exact Nat.lt_trans (δ q b).isLt (by omega)
        cases b
        · simp only [Option.bind_some, encode_symbol_values.2.1, dfaRow]
          simp [hlt, BinaryMachine.action, BinaryMachine.right]
        · simp only [Option.bind_some, encode_symbol_values.2.2, dfaRow]
          simp [hlt, BinaryMachine.action, BinaryMachine.right]
      have hrun1 : (BinaryMachine.boundedRun (dfaProg k δ accF) (bs.length + 1)
          (q.val, leftTape, some b, bs.map some)).1 =
          (BinaryMachine.boundedRun (dfaProg k δ accF) bs.length
            ((δ q b).val, some b :: leftTape,
              (bs.map some).head?.getD none, (bs.map some).tail)).1 := by
        have hadd := bm_boundedRun_add (dfaProg k δ accF)
          (q.val, leftTape, some b, bs.map some) 1 bs.length
        rw [Nat.add_comm] at hadd
        rw [hadd]
        have h1 : (BinaryMachine.boundedRun (dfaProg k δ accF) 1
            (q.val, leftTape, some b, bs.map some)).1 =
            ((δ q b).val, some b :: leftTape,
              (bs.map some).head?.getD none, (bs.map some).tail) := by
          rw [BinaryMachine.boundedRun_succ]
          unfold BinaryMachine.tick
          change (match BinaryMachine.step (dfaProg k δ accF)
              (q.val, leftTape, some b, bs.map some) with
            | none => ((q.val, leftTape, some b, bs.map some), 0)
            | some c => (c, 1)).1 = _
          rw [hstep1]
        rw [h1]
      simpa only [List.length_cons, List.map_cons, List.head?_cons, Option.getD_some,
        List.tail_cons, List.foldl_cons, hrun1] using ih (δ q b) (some b :: leftTape)

/-- Exact evaluation of `dfaProg k δ accF` on any input word `x` in `x.length + 1` steps. -/
theorem dfaProg_evaluate (k : Nat) (hk : 0 < k) (δ : Fin k → Bool → Fin k) (accF : Fin k → Bool)
    (x : BinStr) :
    BinaryMachine.evaluate (dfaProg k δ accF) x (x.length + 1) =
      some (accF (x.foldl δ ⟨0, hk⟩)) := by
  unfold BinaryMachine.evaluate BinaryMachine.initial
  obtain ⟨leftFinal, hscan⟩ := dfaProg_scan k δ accF x ⟨0, hk⟩ []
  set qf : Fin k := x.foldl δ ⟨0, hk⟩
  have hstep_fin : BinaryMachine.step (dfaProg k δ accF) (qf.val, leftFinal, none, []) =
      some (if accF qf then k + 1 else k, leftFinal, some (accF qf), []) := by
    unfold BinaryMachine.step BinaryMachine.lookup
    rw [dfaProg_getElem_fin]
    simp only [Option.bind_some, encode_symbol_values.1, dfaRow]
    cases hacc : accF qf
    · have hlt : k < (dfaProg k δ accF).length := by rw [dfaProg_length]; omega
      simp [hlt, BinaryMachine.action, BinaryMachine.write]
    · have hlt : k + 1 < (dfaProg k δ accF).length := by rw [dfaProg_length]; omega
      simp [hlt, BinaryMachine.action, BinaryMachine.write]
  have hfinal_cfg : (BinaryMachine.boundedRun (dfaProg k δ accF) (x.length + 1)
      (0, [], (x.map some).head?.getD none, (x.map some).tail)).1 =
      (if accF qf then k + 1 else k, leftFinal, some (accF qf), []) := by
    rw [BinaryMachine.boundedRun_succ]
    unfold BinaryMachine.tick
    rw [hscan, hstep_fin]
  rw [hfinal_cfg]
  unfold BinaryMachine.haltOutput BinaryMachine.lookup
  cases hacc : accF qf
  · simp only [Bool.false_eq_true, ite_false, encode_symbol_values.2.1]
    change (GetElem?.getElem? (dfaProg k δ accF) k |>.bind fun row => row[1]?).bind
        (fun ins => if ins.2 = 0 then some false else none) = some false
    rw [dfaProg_getElem_haltFalse]
    rfl
  · simp only [ite_true, encode_symbol_values.2.2]
    change (GetElem?.getElem? (dfaProg k δ accF) (k + 1) |>.bind fun row => row[2]?).bind
        (fun ins => if ins.2 = 0 then some true else none) = some true
    rw [dfaProg_getElem_haltTrue]
    rfl

/-- Characteristic-sequence set of all regular binary languages (`Language.IsRegular`). -/
def ClassREGULAR : Set BitSeq :=
  { S : BitSeq | Language.IsRegular ({ w : BinStr | langOfSeq S w = true } : Language Bool) }

/-- **Every Regular Language Lies in `SATCertificate.InP` (`regular_in_satInP`):**
Compiles any Mathlib finite-state `DFA Bool Q` (`[Fintype Q]`) into a linear-time
`BinaryMachine.Program` deciding its language in `|x| + 1` steps. -/
theorem regular_in_satInP {L : BinStr → Bool}
    (hreg : Language.IsRegular ({ w : BinStr | L w = true } : Language Bool)) :
    SATCertificate.InP L := by
  classical
  rcases hreg with ⟨Q, hFin, M, hM⟩
  let _ : Fintype Q := hFin
  let _ : DecidableEq Q := Classical.decEq Q
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  set k := Fintype.card Q
  let e0 : Q ≃ Fin k := Fintype.equivFin Q
  let e : Q ≃ Fin k := e0.trans (Equiv.swap ⟨0, hpos⟩ (e0 M.start))
  have he_start : e M.start = ⟨0, hpos⟩ := by
    simp [e]
  let δ : Fin k → Bool → Fin k := fun q b => e (M.step (e.symm q) b)
  let accF : Fin k → Bool := fun q => decide (e.symm q ∈ M.accept)
  have hfold : ∀ (w : BinStr) (s : Q), w.foldl δ (e s) = e (M.evalFrom s w) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons b bs ih =>
        intro s
        simp only [List.foldl_cons, DFA.evalFrom_cons]
        have hstep : δ (e s) b = e (M.step s b) := by simp [δ]
        rw [hstep, ih (M.step s b)]
  refine ⟨dfaProg k δ accF, 1, 1, fun x => ?_⟩
  have h1 : 1 * (x.length + 1) ^ 1 = x.length + 1 := by ring
  rw [h1, dfaProg_evaluate k hpos δ accF x]
  congr 1
  rw [← he_start, hfold x M.start]
  have hmem : e.symm (e (M.evalFrom M.start x)) ∈ M.accept ↔ L x = true := by
    rw [Equiv.symm_apply_apply]
    change x ∈ M.accepts ↔ x ∈ ({ w : BinStr | L w = true } : Language Bool)
    rw [hM]
    exact Iff.rfl
  change decide (e.symm (e (M.evalFrom M.start x)) ∈ M.accept) = L x
  cases hLx : L x
  · rw [decide_eq_false_iff_not]
    intro h
    have ht := hmem.mp h
    rw [hLx] at ht
    cases ht
  · rw [decide_eq_true_iff]
    exact hmem.mpr hLx

/-- Every finite-list compiled DFA language `FiniteAutomata.decideWord words` is sparse. -/
theorem decideWord_isSparse (words : List BinStr) :
    IsSparse (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨words.length, 0, fun m => ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one]
  have hnodup : ((allWords m).filter (PNP.FiniteAutomata.decideWord words)).Nodup :=
    (allWords_nodup m).filter _
  have hsub : ∀ w ∈ (allWords m).filter (PNP.FiniteAutomata.decideWord words), w ∈ words := by
    intro w hw
    exact (PNP.FiniteAutomata.decideWord_iff words w).mp (List.mem_filter.mp hw).2
  have hcard : ((allWords m).filter (PNP.FiniteAutomata.decideWord words)).toFinset.card ≤
      words.toFinset.card :=
    Finset.card_le_card fun w hw => List.mem_toFinset.mpr (hsub w (List.mem_toFinset.mp hw))
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  exact le_trans hcard (List.toFinset_card_le words)

/-- **Bridge 3 (`fl05_bridge_finite_automata`):**
Places every regular language inside `ClassP`, proving `dim_p(REGULAR) = 0` and
`HasMeasureZero .p ClassREGULAR`, and specializing directly to `FiniteAutomata.decideWord`
(in `ClassREGULAR ∩ ClassP ∩ ClassSPARSE`) and `FiniteAutomata.diagonal_language_regular`. -/
theorem fl05_bridge_finite_automata :
    ClassREGULAR ⊆ ClassP ∧
    dim .p ClassREGULAR = 0 ∧
    HasMeasureZero .p ClassREGULAR ∧
    (∀ words : List BinStr,
      charSeq (PNP.FiniteAutomata.decideWord words) ∈ ClassREGULAR ∧
      charSeq (PNP.FiniteAutomata.decideWord words) ∈ ClassP ∧
      charSeq (PNP.FiniteAutomata.decideWord words) ∈ ClassSPARSE ∧
      dim .p {charSeq (PNP.FiniteAutomata.decideWord words)} = 0) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      charSeq (PNP.FiniteDiagonal.language run p) ∈ ClassREGULAR ∧
      charSeq (PNP.FiniteDiagonal.language run p) ∈ ClassP ∧
      dim .p {charSeq (PNP.FiniteDiagonal.language run p)} = 0) := by
  have hsub : ClassREGULAR ⊆ ClassP := fun S hS => regular_in_satInP hS
  have hdim : dim .p ClassREGULAR = 0 :=
    le_antisymm (le_trans (dim_mono .p hsub) (le_of_eq fl05_p_dim_zero))
      (dim_bounds .p ClassREGULAR).1
  have hmz : HasMeasureZero .p ClassREGULAR :=
    fl05_dim_lt_one_implies_measure_zero .p ClassREGULAR (by linarith)
  refine ⟨hsub, hdim, hmz, fun words => ?_, fun run p => ?_⟩
  · have hreg : charSeq (PNP.FiniteAutomata.decideWord words) ∈ ClassREGULAR := by
      change Language.IsRegular
        ({ w : BinStr | langOfSeq (charSeq (PNP.FiniteAutomata.decideWord words)) w = true } :
          Language Bool)
      rw [langOfSeq_charSeq]
      have heq : ({ w : BinStr | PNP.FiniteAutomata.decideWord words w = true } : Language Bool) =
          { w | w ∈ words } := by
        ext w
        exact PNP.FiniteAutomata.decideWord_iff words w
      rw [heq]
      exact PNP.FiniteAutomata.list_language_regular words
    have hP : charSeq (PNP.FiniteAutomata.decideWord words) ∈ ClassP := hsub hreg
    have hSp : charSeq (PNP.FiniteAutomata.decideWord words) ∈ ClassSPARSE := by
      change IsSparse (langOfSeq (charSeq (PNP.FiniteAutomata.decideWord words)))
      rw [langOfSeq_charSeq]
      exact decideWord_isSparse words
    have hdim1 : dim .p {charSeq (PNP.FiniteAutomata.decideWord words)} = 0 :=
      le_antisymm (le_trans (dim_mono .p (Set.singleton_subset_iff.mpr hP)) (le_of_eq fl05_p_dim_zero))
        (dim_bounds .p _).1
    exact ⟨hreg, hP, hSp, hdim1⟩
  · have hreg : charSeq (PNP.FiniteDiagonal.language run p) ∈ ClassREGULAR := by
      change Language.IsRegular
        ({ w : BinStr | langOfSeq (charSeq (PNP.FiniteDiagonal.language run p)) w = true } :
          Language Bool)
      rw [langOfSeq_charSeq]
      exact PNP.FiniteAutomata.diagonal_language_regular run p
    have hP : charSeq (PNP.FiniteDiagonal.language run p) ∈ ClassP := hsub hreg
    have hdim1 : dim .p {charSeq (PNP.FiniteDiagonal.language run p)} = 0 :=
      le_antisymm (le_trans (dim_mono .p (Set.singleton_subset_iff.mpr hP)) (le_of_eq fl05_p_dim_zero))
        (dim_bounds .p _).1
    exact ⟨hreg, hP, hdim1⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`fl05_bridge_cks_aptime_pspace`):**
Connects Fortnow–Lutz's strict dimension separation `dim_p(P) = 0 < dim_p(E) = 1`,
`dim_{p_2}(EXP) = 1`, resource antitone chain `dim_pspace ≤ dim_{p_2} ≤ dim_p`, and
prediction-dimension duality with Chandra–Kozen–Stockmeyer's `ALOGSPACE = P`,
`APSPACE = EXPTIME`, and `Σ_k ⊆ APTIME ⊆ PSPACE` quantifier-block path-replay theorem. -/
theorem fl05_bridge_cks_aptime_pspace :
    (dim .p ClassP = 0 ∧ dim .p ClassE = 1 ∧ dim .p2 ClassEXP = 1 ∧
      ClassP ⊆ ClassE ∧ ClassE ⊆ ClassEXP) ∧
    (∀ X : Set BitSeq, dim .pspace X ≤ dim .p2 X ∧ dim .p2 X ≤ dim .p X) ∧
    (∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X = predRate Δ X) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨⟨fl05_p_dim_zero, fl05_exp_dim_one.1, fl05_exp_dim_one.2.1,
    classP_subset_classE_subset_classEXP.1, classP_subset_classE_subset_classEXP.2⟩,
   dim_resource_antitone,
   fl05_resource_dimension_eq_prediction,
   PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` and Unified Atlas -/

/-- **Bridge 5 (`fl05_bridge_grand_barrier_synthesis`):**
Unites the core Fortnow–Lutz (2005) theorems with the choice-free constructive separations
(`satActiveVars = sat` and `¬InPPoly diagonalHardLang` from
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) and the
`Peano`-consistent four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated here and
in the unified atlas below. -/
theorem fl05_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Fortnow–Lutz (2005) duality, stability, class dimensions, and `μ = 0 ∧ dim = 1/2` sharpness:
    ((∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X = predRate Δ X) ∧
      (∀ (Δ : ResourceClass) (X Y : Set BitSeq), dim Δ (X ∪ Y) = max (dim Δ X) (dim Δ Y)) ∧
      dim .p ClassP = 0 ∧ dim .p ClassSPARSE = 0 ∧
      dim .p ClassE = 1 ∧ dim .p2 ClassEXP = 1 ∧
      HasMeasureZero .p HalfDensitySet ∧ dim .p HalfDensitySet = 1 / 2) ∧
    -- (2) Choice-free constructive separations from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier synthesis (relativization, natural proofs, indirect diag., Williams frontier):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fl05_resource_dimension_eq_prediction, fl05_dim_union_max,
      fl05_p_dim_zero, fl05_sparse_dim_zero,
      fl05_exp_dim_one.1, fl05_exp_dim_one.2.1,
      fl05_measure_zero_positive_dim_contrast.1, fl05_measure_zero_positive_dim_contrast.2.1⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨h4.1.1.1, h4.1.1.2.2.2.2.2.2⟩, h4.2.1.1, h4.2.2.2.1⟩⟩

/-- **Unified Fortnow–Lutz (2005) Prediction and Dimension Atlas
(`fortnow_lutz_2005_prediction_and_dimension_atlas`):**
Master theorem packaging:
1. Exact `s`-gale ↔ log-loss predictor bijection (`fl05_gale_predictor_duality`), scaling
   identity (`fl05_sgale_martingale_scaling_identity`), and exact Kraft conservation
   (`likelihood_sum_level`);
2. Main Fortnow–Lutz equivalence `dim_Δ(X) = predRate_Δ(X)` (`fl05_resource_dimension_eq_prediction`),
   finite stability `dim_Δ(X ∪ Y) = max`, and `dim_Δ(X) < 1 → μ_Δ(X) = 0`;
3. Exact complexity-class dimensions: `dim_p(REGULAR) = dim_p(P) = dim_p(SPARSE) = 0`,
   `dim_p(E) = 1`, `dim_{p_2}(EXP) = 1`, `¬ μ_p(E) = 0`, `¬ μ_{p_2}(EXP) = 0`;
4. Quantitative sharpness contrasts: `μ_p(X_{1/2}) = 0 ∧ dim_p(X_{1/2}) = 1/2`, exact Bayesian
   mixture `log₂ k` overhead vs. naive averaging failure, and `uniformPredictor` rate-`1`
   saturation;
5. All five executable `decide` witnesses;
6. All five live public `PNP` repository bridges (`NaturalProofsBarrier`,
   `ConstructiveKarpLipton`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis`). -/
theorem fortnow_lutz_2005_prediction_and_dimension_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Exact `s`-gale ↔ log-loss predictor duality, scaling, and Kraft conservation:
    ((∀ {r c₀ : ℚ}, 0 < r → 0 < c₀ →
        (∀ d : RGale, IsPosRGale r d → d [] = c₀ →
          IsValidPredictor (predictorOfPosRGale r d) ∧
            rgaleOfPredictor r c₀ (predictorOfPosRGale r d) = d) ∧
        (∀ π : Predictor, IsValidPredictor π →
          IsPosRGale r (rgaleOfPredictor r c₀ π) ∧
            rgaleOfPredictor r c₀ π [] = c₀ ∧
            predictorOfPosRGale r (rgaleOfPredictor r c₀ π) = π)) ∧
      (∀ (π : Predictor) (n : Nat), ((allWords n).map (likelihood π)).sum = 1)) ∧
    -- (2) Main resource-bounded dimension = prediction rate theorem, stability, and measure bridge:
    ((∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X = predRate Δ X) ∧
      (∀ (Δ : ResourceClass) (X Y : Set BitSeq), dim Δ (X ∪ Y) = max (dim Δ X) (dim Δ Y)) ∧
      (∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X < 1 → HasMeasureZero Δ X)) ∧
    -- (3) Complexity-class dimensions (`REGULAR`, `P`, `SPARSE`, `E`, `EXP`):
    (dim .p ClassREGULAR = 0 ∧ dim .p ClassP = 0 ∧ dim .p ClassSPARSE = 0 ∧
      dim .p ClassE = 1 ∧ dim .p2 ClassEXP = 1 ∧
      ¬ HasMeasureZero .p ClassE ∧ ¬ HasMeasureZero .p2 ClassEXP) ∧
    -- (4) Sharpness contrasts (`μ = 0 ∧ dim = 1/2`, mixture overhead, rate-1 saturation):
    ((HasMeasureZero .p HalfDensitySet ∧ dim .p HalfDensitySet = 1 / 2 ∧
        predRate .p HalfDensitySet = 1 / 2 ∧ dim .p (HalfDensitySet ∩ ClassE) = 1 / 2) ∧
      (∀ M : ℚ, ∃ n : Nat,
        M * likelihood (naiveAvgPredictor witnessPredA witnessPredB) (List.replicate n false) <
          likelihood witnessPredA (List.replicate n false)) ∧
      (∀ (Δ : ResourceClass) (X : Set BitSeq), dim Δ X ≤ 1 ∧ predRate Δ X ≤ 1)) ∧
    -- (5) Five `decide`-verified finite witnesses + exact `ℚ` soundness bridge:
    (((allWords 3).all (fun w =>
        QFrac.eqB (witnessMart3F w)
          (QFrac.mul (QFrac.mul (witnessMart3F []) (QFrac.pow ⟨2, 1⟩ w.length))
            (likelihoodF (predictorOfPosRGaleF ⟨2, 1⟩ witnessMart3F) w))) = true) ∧
      QFrac.eqB (QFrac.sumList ((allWords 3).map witnessRGale32F))
        (QFrac.mul (QFrac.pow ⟨3, 2⟩ 3) (witnessRGale32F [])) = true ∧
      ((allWords 3).all (fun w =>
        QFrac.leB
          (QFrac.mul ⟨1, 2⟩ (QFrac.maxF (likelihoodF witnessPredAF w) (likelihoodF witnessPredBF w)))
          (likelihoodF (mixPredictorF witnessPredAF witnessPredBF) w)) = true) ∧
      ((allWords 0 ++ allWords 1 ++ allWords 2).all (fun w =>
        QFrac.leB (witnessRGale32F (w ++ [advBitF witnessRGale32F w]))
          (QFrac.mul ⟨3, 4⟩ (witnessRGale32F w)) &&
        QFrac.ltB (witnessRGale32F (w ++ [advBitF witnessRGale32F w]))
          (witnessRGale32F w)) = true) ∧
      likelihood (naiveAvgPredictor witnessPredA witnessPredB) [false, false, false] <
        (1 / 2 : ℚ) * likelihood witnessPredA [false, false, false]) ∧
    -- (6) Live public `PNP` bridges (Natural Proofs, Karp–Lipton, FiniteAutomata, CKS, GrandBarrier):
    (charSeq PNP.ConstructiveKarpLipton.diagonalHardLang ∉ ClassP ∧
      ClassREGULAR ⊆ ClassP ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hgb := fl05_bridge_grand_barrier_synthesis
  exact ⟨⟨fun hr hc => fl05_gale_predictor_duality hr hc, likelihood_sum_level⟩,
    ⟨fl05_resource_dimension_eq_prediction, fl05_dim_union_max, fl05_dim_lt_one_implies_measure_zero⟩,
    ⟨fl05_bridge_finite_automata.2.1, fl05_p_dim_zero, fl05_sparse_dim_zero,
      fl05_exp_dim_one.1, fl05_exp_dim_one.2.1, fl05_exp_dim_one.2.2.1, fl05_exp_dim_one.2.2.2⟩,
    ⟨fl05_measure_zero_positive_dim_contrast, fl05_naive_avg_predictor_fails_dominance,
      fl05_uniform_predictor_rate_one.2.2⟩,
    ⟨fl05_witness_martingale_predictor_bijection_3bit.1,
      fl05_witness_rgale_conservation_3bit.1,
      fl05_witness_mixture_dominance_3bit,
      fl05_witness_adversary_step_3bit,
      fl05_witness_naive_avg_fails_3bit_rat⟩,
    ⟨fl05_diagonalHardLang_not_in_classP,
      fl05_bridge_finite_automata.1,
      hgb.2.2.2.1,
      hgb.2.2.1.2⟩⟩

end PNP.PredictionAndDimensionFortnowLutz05Atlas
