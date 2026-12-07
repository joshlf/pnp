/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sel82SharpnessAndWitnessTheorem
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Selman (1982) Positive Reducibilities — Live Bridges & Unified Atlas

Packages the complete formalization of Alan L. Selman (1982), *"Analogues of semirecursive sets and
effective reducibilities to the study of NP complexity"*, *Information and Control* **52**(1):36–51,
together with five live bridges into the repository's public complexity-theoretic infrastructure:

1. `PNP.SelfReduciblePSPACE` — self-reducible `TQBF` (`qbfWord`), local testing, collapsing oracles,
   and Selman's `P`-selective `≤_{pos-formula}^p = ≤_m^p` collapse and `NP` downward closure;
2. `PNP.FiniteAutomata` — compiler-produced DFAs for finite word lists placed directly inside
   `InP`, `IsPSelective`, `InNP ∩ InCoNP`, and shown closed downward under all reducibilities up to
   `≤_T^p`;
3. `PNP.ComputablePeanoProof` — primitive-recursive Peano proof verification (`checkProofPeanoNat`),
   its `P`-selective left cut (`peanoProofLeftCut`), and `NP` downward closure under `≤_pos^p`;
4. `PNP.CKSAPTimeEqPSPACETheorem` — `APTIME` complement closure and `qbfATM`–`qbfWord` agreement
   contrasted against `NP` downward closure under `≤_pos^p` and the `≤_pos^p = ≤_T^p ↔ NP = co-NP`
   polarity threshold;
5. `PNP.GrandBarrierSynthesis` — uniting Selman's positive-reducibility and sharpness results with
   choice-free constructive separations and the four-barrier synthesis (`Consistent Peano` isolated
   strictly to this bridge and the unified atlas).
-/

namespace PNP.Sel82

open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Structural `P` Closure Helpers (`InP` → `IsPSelective`, `P` Downward Closure) -/

/-- Every language `B ∈ P` is `P`-selective: decide `B u` in polynomial time and return `u` if
`B u = true`, else `v`. -/
theorem inP_imp_isPSelective {B : Lang} (hB : InP B) : IsPSelective B := by
  rcases hB with ⟨f, hf, hDec⟩
  let sel : Word → Word → Word := fun u v => if wordToBool (f u) then u else v
  refine ⟨sel, ?_, ?_⟩
  · have hF : PolyFn (fun w => f (fstWord w)) := polyFn_comp hf (polyFn_fst polyFn_id)
    exact polyFn_of_eq (polyFn_ite hF (polyFn_fst polyFn_id) (polyFn_snd polyFn_id))
      (fun _ => by simp [sel])
  · intro u v
    constructor
    · dsimp only [sel]; split_ifs <;> simp
    · intro hOr
      dsimp only [sel]
      cases hu : B u with
      | true => simp [hDec u, hu]
      | false =>
          rcases hOr with h1 | h2
          · rw [hu] at h1; cases h1
          · simp [hDec u, hu, h2]

private theorem closedAt_inlineOracleAt_const {qBody : OracleProg} (hclQ : closedAt 1 qBody = true) :
    ∀ (d : Nat) (p : OracleProg), closedAt d p = true →
      closedAt d (inlineOracleAt (fun _ => qBody) d p) = true := by
  intro d p hp
  induction p generalizing d with
  | var _ | const _ => exact hp
  | unary _ _ ih => exact ih d hp
  | binary _ _ _ ih₁ ih₂ =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ih₁ d hp.1, ih₂ d hp.2]
  | ite _ _ _ ihc iht ihf =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihc d hp.1.1, iht d hp.1.2, ihf d hp.2]
  | letE _ _ ihv ihb =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihv d hp.1, ihb (d + 1) hp.2]
  | loopBits _ _ _ ihx ihi ihs =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihx d hp.1.1, ihi d hp.1.2, ihs (d + 2) hp.2]
  | oracleQuery _ ih =>
      simp only [closedAt] at hp
      simp [inlineOracleAt, closedAt, ih d hp, closedAt_mono (by omega : 1 ≤ d + 1) qBody hclQ]
  | simProg _ _ _ _ ihc iha iht ihb =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihc d hp.1.1.1, iha d hp.1.1.2, iht d hp.1.2, ihb d hp.2]

private theorem evalProg_ite_bool {O : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {f s : Nat} {qs : List Word} (h : evalProg O p env f = some (out, s, qs)) :
    evalProg O (.ite p (.const [true]) (.const [false])) env (f + 4) =
      some ([wordToBool out], s + 3, qs) := by
  have hs := evalProg_steps_le h
  have h1 := evalProg_fuel_mono (f₂ := f + 3) (by omega) h
  have hbr : ∀ b : Bool, evalProg O (.const [b]) env (f + 3 - s) = some ([b], 2, []) := by
    intro b
    have hp : f + 3 - s = (f + 2 - s) + 1 := by omega
    rw [hp, evalProg]
    simp [show 2 ≤ f + 2 - s + 1 by omega]
  change evalProg O (.ite p (.const [true]) (.const [false])) env ((f + 3) + 1) = _
  rw [evalProg]
  cases hb : wordToBool out with
  | true => simp [h1, hb, hbr true, show s + 2 + 1 ≤ f + 3 + 1 by omega]
  | false => simp [h1, hb, hbr false, show s + 2 + 1 ≤ f + 3 + 1 by omega]

/-- `P` is closed downward under polynomial-time Turing reducibility (`≤_T^p`), and hence under
every polynomial-time reducibility in the Selman lattice (`≤_m^p`, `≤_d^p`, `≤_c^p`,
`≤_{pos-formula}^p`, `≤_{pos-tt}^p`, `≤_pos^p`, `≤_tt^p`, `≤_T^p`). -/
theorem inP_closed_downward_under_turing {A B : Lang} (hRed : PolyTuringRed A B) (hB : InP B) :
    InP A := by
  rcases hRed with ⟨p₁, c₁, hcl₁, hHalt₁, hDec₁⟩
  rcases hB with ⟨fB, ⟨p₂, c₂, hof₂, hcl₂, hev₂⟩, hDecB⟩
  let qBody : OracleProg := .ite p₂ (.const [true]) (.const [false])
  have hofQ : oracleFree qBody = true := by simp [qBody, oracleFree, hof₂]
  have hclQ : closedAt 1 qBody = true := by simp [qBody, closedAt, hcl₂]
  let pComp : OracleProg := inlineOracleAt (fun _ => qBody) 1 p₁
  have hofComp : oracleFree pComp = true := oracleFree_inlineOracleAt (fun _ => hofQ) 1 p₁
  have hclComp : closedAt 1 pComp = true := closedAt_inlineOracleAt_const hclQ 1 p₁ hcl₁
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 1 c₁
  obtain ⟨cBq1, hcBq1⟩ := polyBound_comp_le c₂ cQmax
  obtain ⟨cBq, hcBq⟩ := polyBound_add_le cBq1 6
  obtain ⟨cTot, hcTot⟩ := polyBound_mul_le c₁ cBq
  let fA : Word → Word := fun x =>
    match evalProg emptyOracle pComp [x] (polyBound cTot x.length) with
    | some (out, _, _) => out
    | none => []
  have hEval : ∀ x : Word, ∃ out s,
      evalProg emptyOracle pComp [x] (polyBound cTot x.length) = some (out, s, []) ∧
      wordToBool out = A x := by
    intro x
    obtain ⟨out, s₁, qs₁, hev₁⟩ := hHalt₁ B x
    have hs₁ := evalProg_steps_le hev₁
    have hqMax : ∀ q ∈ qs₁, q.length ≤ polyBound cQmax x.length := by
      intro q hq
      have hql := evalProg_query_length_le hev₁ hq
      simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hql
      have := le_polyBound_one x.length
      have := hcQmax x.length
      omega
    have hQ : ∀ q : Word, q.length ≤ polyBound cQmax x.length →
        ∃ sq qsq, sq ≤ polyBound cBq1 x.length + 4 ∧
          evalProg emptyOracle qBody [q] (polyBound cBq1 x.length + 4) = some ([B q], sq, qsq) := by
      intro q hq
      obtain ⟨s₂, hevQ⟩ := hev₂ q
      have hs₂ := evalProg_steps_le hevQ
      have hmono : polyBound c₂ q.length ≤ polyBound cBq1 x.length :=
        (polyBound_mono_n c₂ hq).trans (hcBq1 x.length)
      have hevQ' := evalProg_fuel_mono hmono hevQ
      have hite := evalProg_ite_bool hevQ'
      rw [hDecB q] at hite
      exact ⟨s₂ + 3, [], by omega, hite⟩
    obtain ⟨s', qs', hs', hevC⟩ := evalProg_inlineOracle hclQ hQ hcl₁ hev₁ hqMax
    have hqs' : qs' = [] := evalProg_oracleFree_queries _ emptyOracle pComp [x] out s' qs' hofComp hevC
    subst hqs'
    have hBqLe : polyBound cBq1 x.length + 4 + 2 ≤ polyBound cBq x.length := by
      have := hcBq x.length
      have h6 : 6 ≤ polyBound 6 x.length := by simp [polyBound]
      omega
    have hFuel : s₁ * (polyBound cBq1 x.length + 4 + 2) ≤ polyBound cTot x.length := by
      have hmul : s₁ * (polyBound cBq1 x.length + 4 + 2) ≤
          polyBound c₁ x.length * polyBound cBq x.length := Nat.mul_le_mul hs₁ hBqLe
      exact hmul.trans (hcTot x.length)
    exact ⟨out, s', evalProg_fuel_mono hFuel hevC, hDec₁ x out s₁ qs₁ hev₁⟩
  refine ⟨fA, ⟨pComp, cTot, hofComp, hclComp, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨out, s, hev, _⟩ := hEval x
    refine ⟨s, ?_⟩
    simp [fA, hev]
  · obtain ⟨out, _, hev, hDec⟩ := hEval x
    simp [fA, hev, hDec]

/-- Every finite word list compiled by `PNP.FiniteAutomata.decideWord` is decidable in `InP`
via `tableOracle` membership (`polyFn_tableOracle_mem`). -/
theorem inP_finiteAutomata_decideWord (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  let enc : Word := encodeWordList words
  refine ⟨fun x => [tableOracle enc x], ?_, fun x => ?_⟩
  · exact polyFn_of_eq (polyFn_comp polyFn_tableOracle_mem (polyFn_pair (polyFn_const enc) polyFn_id))
      (fun _ => by simp)
  · simp only [wordToBool_singleton]
    apply Bool.eq_iff_iff.mpr
    simp only [enc, tableOracle, decodeWordList_encodeWordList, List.any_eq_true, beq_iff_eq,
      PNP.FiniteAutomata.decideWord_iff]
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-! ## Section 2: Five Live Public `PNP` Bridges -/

/-- **Bridge 1 (`PNP.SelfReduciblePSPACE`):** Connects self-reducible `TQBF` (`qbfWord`), its local
self-reduction test (`passesQBFLocalTests_iff_correct`), and non-uniform collapsing oracles
(`bstarQBF_collapsing`, `no_uniform_qbf_collapsing_solver`) with Selman's `P`-selective
`≤_{pos-formula}^p = ≤_m^p` collapse and `NP` downward closure under `≤_pos^p`. -/
theorem sel82_bridge_self_reducible_pspace :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (IsPSelective PNP.SelfReduciblePSPACE.qbfWord →
      ∀ A : Lang,
        PolyPosFormulaRed A PNP.SelfReduciblePSPACE.qbfWord ↔
          PolyManyOneRed A PNP.SelfReduciblePSPACE.qbfWord) ∧
    (IsPSelective PNP.SelfReduciblePSPACE.qbfWord →
      PolyManyOneRed (compLang PNP.SelfReduciblePSPACE.qbfWord) PNP.SelfReduciblePSPACE.qbfWord →
        InP PNP.SelfReduciblePSPACE.qbfWord) ∧
    (InNP PNP.SelfReduciblePSPACE.qbfWord →
      ∀ A : Lang, PolyPosTuringRed A PNP.SelfReduciblePSPACE.qbfWord → InNP A) :=
  ⟨PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
   fun hSel _ => sel82_pos_formula_pselective_to_m hSel,
   fun hSel hM => sel82_pselective_self_compl_m_imp_inP hSel hM,
   fun hNP _ hRed => sel82_np_closed_downward_under_pos_turing hRed hNP⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):** Places every compiler-produced finite-word DFA
(`PNP.FiniteAutomata.decideWord words`) inside `Language.IsRegular`, `InP`, `IsPSelective`,
`InNP ∩ InCoNP`, and `InE`, showing it is closed downward under all Selman reducibilities up to
`≤_T^p` and satisfies the `≤_{pos-formula}^p = ≤_m^p` collapse. -/
theorem sel82_bridge_finite_automata (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    (∀ x : Word, PNP.FiniteAutomata.decideWord words x = true ↔ x ∈ words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    IsPSelective (PNP.FiniteAutomata.decideWord words) ∧
    InNP (PNP.FiniteAutomata.decideWord words) ∧
    InCoNP (PNP.FiniteAutomata.decideWord words) ∧
    InE (PNP.FiniteAutomata.decideWord words) ∧
    (∀ A : Lang, PolyTuringRed A (PNP.FiniteAutomata.decideWord words) → InP A) ∧
    (∀ A : Lang, PolyPosTuringRed A (PNP.FiniteAutomata.decideWord words) → InP A ∧ InNP A) ∧
    (∀ A : Lang,
      PolyPosFormulaRed A (PNP.FiniteAutomata.decideWord words) ↔
        PolyManyOneRed A (PNP.FiniteAutomata.decideWord words)) := by
  have hP : InP (PNP.FiniteAutomata.decideWord words) := inP_finiteAutomata_decideWord words
  have hSel : IsPSelective (PNP.FiniteAutomata.decideWord words) := inP_imp_isPSelective hP
  have hNP : InNP (PNP.FiniteAutomata.decideWord words) := inP_subset_inNP hP
  have hCoNP : InCoNP (PNP.FiniteAutomata.decideWord words) := inP_subset_inCoNP hP
  have hE : InE (PNP.FiniteAutomata.decideWord words) := inP_subset_inE hP
  exact ⟨PNP.FiniteAutomata.list_language_regular words,
    PNP.FiniteAutomata.decideWord_iff words, hP, hSel, hNP, hCoNP, hE,
    fun _ hT => inP_closed_downward_under_turing hT hP,
    fun _ hPos => ⟨inP_closed_downward_under_turing (polyPosTuringRed_imp_turing hPos) hP,
      sel82_np_closed_downward_under_pos_turing hPos hNP⟩,
    fun _ => sel82_pos_formula_pselective_to_m hSel⟩

/-- Characteristic stream of the primitive-recursive Peano proof checker indexed by `Nat.unpair`. -/
def peanoProofAlpha (i : Nat) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat i.unpair.1 i.unpair.2

/-- Left cut of the Peano proof-checker stream, automatically `P`-selective via `minLex`. -/
def peanoProofLeftCut : Lang := leftCut peanoProofAlpha

/-- Word-encoded Peano proof verification language `(d, φ) ↦ Proof Peano d φ`. -/
def peanoProofLang (w : Word) : Bool :=
  PNP.ComputablePeanoProof.checkProofPeanoNat (wordToNat (fstWord w)) (wordToNat (sndWord w))

/-- **Bridge 3 (`PNP.ComputablePeanoProof`):** Connects the primitive-recursive Peano proof checker
(`checkProofPeanoNat`, `primrecRel_proof_peano`, `checkProofPeanoNat_thirteen_iff`) with Selman's
`P`-selective left-cut collapse on `peanoProofLeftCut` and `NP` downward closure under `≤_pos^p`. -/
theorem sel82_bridge_computable_peano_proof :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ d φ : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecRel
      (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) FFL.FirstOrder.Arithmetic.Peano) ∧
    (∀ m : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔ PNP.FiniteObstruction.badCode m) ∧
    IsPSelective peanoProofLeftCut ∧
    (∀ A : Lang, PolyPosFormulaRed A peanoProofLeftCut ↔ PolyManyOneRed A peanoProofLeftCut) ∧
    (PolyManyOneRed (compLang peanoProofLeftCut) peanoProofLeftCut → InP peanoProofLeftCut) ∧
    (∀ A : Lang, PolyPosTuringRed A peanoProofLang → InNP peanoProofLang → InNP A) ∧
    (∀ A : Lang, PolyPosTuringRed A peanoProofLeftCut → InNP peanoProofLeftCut → InNP A) := by
  have hSel : IsPSelective peanoProofLeftCut := isPSelective_leftCut peanoProofAlpha
  exact ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
    hSel,
    fun _ => sel82_pos_formula_pselective_to_m hSel,
    fun hM => sel82_pselective_self_compl_m_imp_inP hSel hM,
    fun _ hRed hNP => sel82_np_closed_downward_under_pos_turing hRed hNP,
    fun _ hRed hNP => sel82_np_closed_downward_under_pos_turing hRed hNP⟩

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects `qbfATM` evaluation with `qbfWord`,
`APTIME` complement closure, and `PSPACE ⊆ NPSPACE` (`aptime_pspace_simulations`, `qbf_in_dspace`),
contrasting symmetric alternating-time complementation against `NP` downward closure under `≤_pos^p`,
the `NP = co-NP ↔ ≤_pos^p = ≤_T^p` threshold on `NP`-complete sets, and the unconditional `E`-level
separation `diagPosSepᶜ ≤_T^p diagPosSep` with `diagPosSepᶜ ≰_pos^p diagPosSep`. -/
theorem sel82_bridge_cks_aptime_pspace :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
          ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls PNP.CKSAPTimeEqPSPACETheorem.qbfATM
          ⟨qs, f⟩ qs.length [] t' q → q.length ≤ qs.length ∧ ∀ i ∈ q, i < 2) ∧
    (∀ {A B : Lang}, PolyPosTuringRed A B → InNP B → InNP A) ∧
    (∀ {A B : Lang}, PolyTuringRed A B → InNP B → InCoNP B → InNP A) ∧
    (∀ {K : Lang}, IsNPComplete K →
      ((∀ L : Lang, InNP L ↔ InCoNP L) ↔
        (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K))) ∧
    (InE diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
      ¬ PolyPosTuringRed (compLang diagPosSep) diagPosSep) :=
  ⟨fun qs f => by
      rw [PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
        PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF],
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace,
   fun hRed hB => sel82_np_closed_downward_under_pos_turing hRed hB,
   fun hRed hB hCoB => sel82_turing_red_np_inter_conp_in_np hRed hB hCoB,
   fun hK => (sel82_pos_eq_turing_on_np_iff_np_eq_conp hK).1.trans
     (sel82_pos_eq_turing_on_np_iff_np_eq_conp hK).2.1,
   ⟨diagPosSep_inE, compLang_polyTuringRed_self diagPosSep, diagPosSep_compl_not_posTuring⟩⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`, `Consistent Peano` isolated):** Unites Selman's
positive-reducibility, `P`-selective collapse, and `E`-separation master theorem with the
choice-free active-variable SAT equivalence, constructive Shannon `P/poly` lower bound
(`diagonalHardLang`), and the four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem sel82_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {A B : Lang}, PolyPosTuringRed A B → InNP B → InNP A) ∧
      (∀ {K : Lang}, IsNPComplete K →
        ((∀ L : Lang, InNP L ↔ InCoNP L) ↔
          (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K))) ∧
      (∀ {A B : Lang}, IsPSelective B → (PolyPosFormulaRed A B ↔ PolyManyOneRed A B))) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ q : Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hChoiceFree := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hFour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hRed hB => sel82_np_closed_downward_under_pos_turing hRed hB,
      fun hK => (sel82_pos_eq_turing_on_np_iff_np_eq_conp hK).1.trans
        (sel82_pos_eq_turing_on_np_iff_np_eq_conp hK).2.1,
      fun hSel => sel82_pos_formula_pselective_to_m hSel⟩,
    hChoiceFree.1, hChoiceFree.2.1,
    ⟨hFour.1.1.1, hFour.1.1.2.1, hFour.1.1.2.2.2.2.2.1, hFour.1.1.2.2.2.2.2.2⟩,
    hFour.2.1.1, hFour.2.2.2.2.2.2⟩

/-! ## Section 3: Unified Selman (1982) Positive-Reducibilities Atlas -/

/-- **Unified Selman (1982) Positive Reducibilities Atlas:**
Combines:
1. All flagship results and sharpness boundaries (`sel82_positive_reducibilities_and_sharpness_master`),
2. All four kernel `decide`-checked concrete witnesses (`sel82_witness_monotone_formula_collapse`,
   `sel82_witness_dualSel_exact_and`, `sel82_witness_monotone_oracle_soundness`,
   `sel82_witness_nonmonotone_not_failure`),
3. All five live public `PNP` bridges (`SelfReduciblePSPACE`, `FiniteAutomata`,
   `ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`, with
   `Consistent Peano` isolated strictly here and in Bridge 5). -/
theorem positive_reducibilities_selman82_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {A B : Lang}, PolyPosTuringRed A B → InNP B → InNP A) ∧
      (∀ {A B : Lang}, PolyPosTuringRed A B → InCoNP B → InCoNP A) ∧
      (∀ {A B : Lang}, PolyTuringRed A B → InNP B → InCoNP B → InNP A) ∧
      (∀ {K : Lang}, IsNPComplete K →
        ((∀ L : Lang, InNP L ↔ InCoNP L) ↔
          (∀ A : Lang, PolyTuringRed A K → PolyPosTuringRed A K))) ∧
      ((∀ A B : Lang, InNP B → PolyTuringRed A B → PolyPosTuringRed A B) →
        (∀ L : Lang, InNP L ↔ InCoNP L))) ∧
    ((∀ {A B : Lang}, IsPSelective B → (PolyPosFormulaRed A B ↔ PolyManyOneRed A B)) ∧
      (∀ {B : Lang}, IsPSelective B → PolyManyOneRed (compLang B) B → InP B)) ∧
    ((InE diagLeftCut ∧ IsPSelective diagLeftCut ∧ ¬ InP diagLeftCut ∧
        PolyTuringRed (compLang diagLeftCut) diagLeftCut ∧
        ¬ PolyPosFormulaRed (compLang diagLeftCut) diagLeftCut ∧
        ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut) ∧
      (InE diagPosSep ∧ PolyTuringRed (compLang diagPosSep) diagPosSep ∧
        ¬ PolyPosTuringRed (compLang diagPosSep) diagPosSep) ∧
      (InE diagDisjA ∧ InE diagDisjB ∧ ¬ IsPSelective diagDisjB ∧
        PolyDisjRed diagDisjA diagDisjB ∧ ¬ PolyManyOneRed diagDisjA diagDisjB ∧
        PolyConjRed (compLang diagDisjA) (compLang diagDisjB) ∧
        ¬ PolyManyOneRed (compLang diagDisjA) (compLang diagDisjB))) ∧
    (((∀ A B : Lang, PolyOneTTRed A B → InNP B → InNP A) ↔ (∀ L : Lang, InNP L ↔ InCoNP L)) ∧
      (IsPSelective diagLeftCut ∧ PolyOneTTRed (compLang diagLeftCut) diagLeftCut ∧
        ¬ PolyManyOneRed (compLang diagLeftCut) diagLeftCut) ∧
      ((IsPSelective emptyOracle ∧ PolyConjRed (fun _ => true) emptyOracle ∧
          ¬ PolyManyOneRed (fun _ => true) emptyOracle) ∧
        (IsPSelective (fun _ => true) ∧ PolyDisjRed emptyOracle (fun _ => true) ∧
          ¬ PolyManyOneRed emptyOracle (fun _ => true)))) ∧
    ((∀ words : List Word,
        InP (PNP.FiniteAutomata.decideWord words) ∧
        IsPSelective (PNP.FiniteAutomata.decideWord words) ∧
        ∀ A : Lang, PolyTuringRed A (PNP.FiniteAutomata.decideWord words) → InP A) ∧
      IsPSelective peanoProofLeftCut ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hM := sel82_positive_reducibilities_and_sharpness_master
  have hB3 := sel82_bridge_computable_peano_proof
  have hB4 := sel82_bridge_cks_aptime_pspace
  have hB5 := sel82_bridge_grand_barrier_synthesis
  exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
    ⟨fun words =>
        let h2 := sel82_bridge_finite_automata words
        ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.2.2.2.1⟩,
      hB3.2.2.2.2.1, hB4.1, hB5.2.2.1, hB5.2.2.2.2.2⟩⟩

end PNP.Sel82
