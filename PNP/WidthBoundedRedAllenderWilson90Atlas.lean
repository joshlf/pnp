/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AW90WidthBoundedOracleCircuitCore
import PNP.AW90WidthReductionAndBinarySearchCore
import PNP.AW90SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Allender–Wilson (1990) Width-Bounded Reducibility Atlas and Cross-Module Bridges

This atlas unites our complete formalization of **Eric Allender and Christopher B. Wilson (1990)**,
*"Width-bounded reducibility and binary search over complexity classes"*, *Proceedings of the Fifth
Annual IEEE Structure in Complexity Theory Conference (SCT '90)*, pp. 122–129
(`doi:10.1109/sct.1990.113961`), with five live modules from the repository:

1. **Bridge 1 (`aw90_bridge_finite_automata`, `PNP.FiniteAutomata`):**
   Constructs an explicit query-free deterministic logspace program `finiteListLogSpaceProg`
   embedding every compiled finite-word DFA (`PNP.FiniteAutomata.decideWord`) and finite-support
   diagonal language (`PNP.FiniteDiagonal.language`) into `InL ⊆ InLRST A = AC^0(A)_{O(log n)} =
   NC^1(A)_{O(log n)}`.
2. **Bridge 2 (`aw90_bridge_constructive_karp_lipton`, `PNP.ConstructiveKarpLipton`):**
   Connects the exact binary-search characterization `InWidthDepthRedNP = P^{NP[O(log n)]} =
   P_{||}^{NP}` and the relativized adaptive width separation with the unconditional circuit lower
   bound `¬InPPoly diagonalHardLang`, `¬SATCertificate.InP diagonalHardLang`, and the constructive
   Karp–Lipton `Π₂ ↔ Σ₂` collapse under `InPPoly SATCertificate.satWord`.
3. **Bridge 3 (`aw90_bridge_self_reducible_pspace`, `PNP.SelfReduciblePSPACE`):**
   Pairs the `O(log n)`-query binary-search characterization and width-restricted adaptive
   separation with the self-reducible `QBF`-collapsing oracle `bstarQBF` and the non-existence of
   any uniform polynomial-time solver across `QBF`-collapsing oracles.
4. **Bridge 4 (`aw90_bridge_cks_aptime_pspace`, `PNP.CKSAPTimeEqPSPACETheorem`):**
   Pairs the width-bounded `RST` equivalence `L_{RST}^A = AC^0(A)_{O(log n)} = NC^1(A)_{O(log n)}`
   and full-width `RST` breakage with the Chandra–Kozen–Stockmeyer `ALOGSPACE = P` and
   `APSPACE = EXPTIME` two-way simulations, logarithmic alternating circuit evaluation
   (`cvp_space_bound`), and deterministic-space alternation evaluation (`sigma_in_dspace`).
5. **Bridge 5 (`aw90_bridge_grand_barrier_synthesis`, `PNP.GrandBarrierSynthesis`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
   and the unified atlas `aw90_width_bounded_reducibility_atlas`, uniting all three Allender–Wilson
   flagship theorems, all three sharpness contrasts, all five executable `decide` witnesses, the
   constructive choice-free separation core, and the four-barrier synthesis.
-/

set_option autoImplicit false

namespace PNP.AW90

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (`REG ⊆ L ⊆ L_{RST}^A`) -/

/-- Exact bit-by-bit suffix matcher `LocalExpr`: evaluates to `true` iff input `x` matches `w`
starting at bit position `offset`. -/
def matchWordBits : Word → Nat → LocalExpr
  | [], _ => .const true
  | b :: bs, offset =>
      let bitExpr : LocalExpr :=
        if b then .inBit (.const offset) else .not (.inBit (.const offset))
      .and bitExpr (matchWordBits bs (offset + 1))

/-- Semantic specification of `matchWordBits`. -/
theorem matchWordBits_eval (w x : Word) (offset st p : Nat) (ans : Bool) :
    (matchWordBits w offset).eval x st ans p = true ↔
      ∀ i < w.length, x.getD (offset + i) false = w.getD i false := by
  induction w generalizing offset with
  | nil =>
    simp [matchWordBits, LocalExpr.eval]
  | cons b bs ih =>
    simp only [matchWordBits, LocalExpr.eval, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hb, hbs⟩ i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getD_cons_zero]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, LocalExpr.eval, NatExpr.eval,
            Bool.not_eq_true'] at hb
          exact hb
        | true =>
          simp only [↓reduceIte, LocalExpr.eval, NatExpr.eval] at hb
          exact hb
      | succ i' =>
        simp only [List.length_cons] at hi
        have hlt : i' < bs.length := Nat.lt_of_succ_lt_succ hi
        have hstep := hbs i' hlt
        rw [show offset + (i' + 1) = (offset + 1) + i' by omega]
        simpa [List.getD_cons_succ] using hstep
    · intro hall
      refine ⟨?_, fun i hi => ?_⟩
      · have h0 := hall 0 (by simp)
        simp only [Nat.add_zero, List.getD_cons_zero] at h0
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, LocalExpr.eval, NatExpr.eval,
            Bool.not_eq_true']
          exact h0
        | true =>
          simp only [↓reduceIte, LocalExpr.eval, NatExpr.eval]
          exact h0
      · have h1 := hall (i + 1) (by simp [hi])
        rw [show offset + (i + 1) = (offset + 1) + i by omega] at h1
        simpa [List.getD_cons_succ] using h1

/-- Exact word-equality predicate `LocalExpr` for a fixed word `w`. -/
def matchWordExpr (w : Word) : LocalExpr :=
  .and (.eq .inLen (.const w.length)) (matchWordBits w 0)

/-- `matchWordExpr w` evaluates to `decide (x = w)`. -/
theorem matchWordExpr_eval (w x : Word) (st p : Nat) (ans : Bool) :
    (matchWordExpr w).eval x st ans p = decide (x = w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [matchWordExpr, LocalExpr.eval, Bool.and_eq_true, decide_eq_true_eq, matchWordBits_eval]
  simp only [NatExpr.eval]
  constructor
  · rintro ⟨hlen, hbits⟩
    apply List.ext_getElem hlen
    intro i hx hw
    have hb := hbits i hw
    simp only [Nat.zero_add] at hb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw] at hb
    exact hb
  · rintro rfl
    exact ⟨rfl, fun i _ => by simp⟩

/-- Exact finite-list membership predicate `LocalExpr` for `ws : List Word`. -/
def matchWordsExpr : List Word → LocalExpr
  | [] => .const false
  | w :: ws => .or (matchWordExpr w) (matchWordsExpr ws)

/-- `matchWordsExpr ws` evaluates to `decide (x ∈ ws)`. -/
theorem matchWordsExpr_eval (ws : List Word) (x : Word) (st p : Nat) (ans : Bool) :
    (matchWordsExpr ws).eval x st ans p = decide (x ∈ ws) := by
  induction ws with
  | nil => simp [matchWordsExpr, LocalExpr.eval]
  | cons w ws ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [matchWordsExpr, LocalExpr.eval, Bool.or_eq_true, matchWordExpr_eval, ih,
      decide_eq_true_eq, List.mem_cons]

/-- Zero-step, query-free deterministic logspace machine deciding membership in `words`. -/
def finiteListLogSpaceProg (words : List Word) : LogSpaceOracleProg where
  widthBound := LogBound.const 0
  stepBound := PolyBound.const 0
  initState := 0
  queryLen := .const 0
  askQuery := .const false
  queryBit := .const false
  nextStateBit := .const false
  acceptProg := matchWordsExpr words

/-- Every compiled finite-word DFA language (`PNP.FiniteAutomata.decideWord words`) belongs to
deterministic logspace `InL`. -/
theorem finiteList_inL (words : List Word) :
    InL (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨finiteListLogSpaceProg words, rfl, fun x => ?_⟩
  unfold LogSpaceOracleProg.eval
  simp only [finiteListLogSpaceProg, PolyBound.const, PolyBound.eval, zero_mul,
    LogSpaceOracleProg.runSteps, matchWordsExpr_eval]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- Every finite-support diagonal language (`PNP.FiniteDiagonal.language run p`) belongs to
deterministic logspace `InL`. -/
theorem diagonal_language_inL (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    InL (PNP.FiniteDiagonal.language run p) := by
  let words := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
  obtain ⟨M, hask, hM⟩ := finiteList_inL words
  refine ⟨M, hask, fun x => ?_⟩
  rw [hM x]
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  exact (PNP.FiniteDiagonal.language_support run p x).symm

/-- **Live Bridge 1 (`PNP.FiniteAutomata`):**
Every explicit finite-word DFA language and every finite-support diagonal language is regular,
belongs to deterministic logspace `InL`, and embeds directly into `L_{RST}^A = AC^0(A)_{O(log n)}
= NC^1(A)_{O(log n)}` for every oracle `A`. -/
theorem aw90_bridge_finite_automata (A : Lang) :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InL (PNP.FiniteAutomata.decideWord words) ∧
      InLRST A (PNP.FiniteAutomata.decideWord words) ∧
      InAC0LogWidth A (PNP.FiniteAutomata.decideWord words) ∧
      InNC1LogWidth A (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool) ∧
      InL (PNP.FiniteDiagonal.language run p) ∧
      InLRST A (PNP.FiniteDiagonal.language run p) ∧
      InAC0LogWidth A (PNP.FiniteDiagonal.language run p) ∧
      InNC1LogWidth A (PNP.FiniteDiagonal.language run p)) ∧
    (∀ L : Lang,
      (InLRST A L ↔ InAC0LogWidth A L) ∧ (InAC0LogWidth A L ↔ InNC1LogWidth A L)) := by
  refine ⟨fun words => ?_, fun run p => ?_, fun L => aw90_width_bounded_red_equiv_rst A L⟩
  · have hL := finiteList_inL words
    have hRST := inL_subset_inLRST hL A
    have hEq := aw90_width_bounded_red_equiv_rst A (PNP.FiniteAutomata.decideWord words)
    exact ⟨PNP.FiniteAutomata.list_language_regular words, hL, hRST,
      hEq.1.mp hRST, hEq.2.mp (hEq.1.mp hRST)⟩
  · have hL := diagonal_language_inL run p
    have hRST := inL_subset_inLRST hL A
    have hEq := aw90_width_bounded_red_equiv_rst A (PNP.FiniteDiagonal.language run p)
    exact ⟨PNP.FiniteAutomata.diagonal_language_regular run p, hL, hRST,
      hEq.1.mp hRST, hEq.2.mp (hEq.1.mp hRST)⟩

/-! ## Section 2: Bridge 2 — `PNP.ConstructiveKarpLipton` -/

/-- **Live Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Unites the Allender–Wilson `O(log n)` binary-search characterization
(`InWidthDepthRedNP = P^{NP[O(log n)]} = P_{||}^{NP}`) and the relativized adaptive width
separation with the constructive non-uniform circuit lower bound `diagonalHardLang ∉ P/poly`,
`diagonalHardLang ∉ P`, and the constructive witness-circuit Karp–Lipton collapse
(`SAT ∈ P/poly → Π₂ ↔ Σ₂`). -/
theorem aw90_bridge_constructive_karp_lipton :
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    ¬PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    (∀ L : Lang, (InWidthDepthRedNP L ↔ InPNPLog L) ∧ (InPNPLog L ↔ InPParNP L)) ∧
    (let A := aw90WidthOracle
     let L := adaptiveChain A
     InPWith A L ∧ ¬InPWithLog A L ∧ ¬InPParWith A L ∧ ¬InWidthDepthRed A L) := by
  have hsep := aw90_width_log_vs_poly_separation
  exact ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2,
    aw90_binary_search_width_depth_char,
    hsep.1, hsep.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2.2⟩

/-! ## Section 3: Bridge 3 — `PNP.SelfReduciblePSPACE` -/

/-- **Live Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Connects Allender–Wilson binary-search and width-bounded oracle reductions with self-reducible
`QBF` collapsing oracles (`bstarQBF_collapsing`) and the impossibility of any single uniform
polynomial-time oracle machine solving `OracleQBF.Sat A` across all `QBFCollapsingOracle A`. -/
theorem aw90_bridge_self_reducible_pspace :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    (∀ L : Lang, (InWidthDepthRedNP L ↔ InPNPLog L) ∧ (InPNPLog L ↔ InPParNP L)) ∧
    (let A := aw90WidthOracle
     let L := adaptiveChain A
     InPWith A L ∧ ¬InLRST A L ∧ ¬InAC0LogWidth A L ∧
       ¬InPWithLog A L ∧ ¬InWidthDepthRed A L) := by
  have hsep := aw90_width_log_vs_poly_separation
  exact ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    aw90_binary_search_width_depth_char,
    hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` -/

section Bridge4

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore PNP.CKSAPTimeEqPSPACETheorem

/-- **Live Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects the Allender–Wilson width-bounded `RST` equivalence
(`L_{RST}^A = AC^0(A)_{O(log n)} = NC^1(A)_{O(log n)}`) and full-width `RST` breakage with the
Chandra–Kozen–Stockmeyer `ALOGSPACE = P` and `APSPACE = EXPTIME` simulations, the logarithmic
alternating circuit-value space bound (`cvp_space_bound`), and deterministic-space alternation
simulation (`sigma_in_dspace`). -/
theorem aw90_bridge_cks_aptime_pspace :
    ((∀ L, ALOGSPACE L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
        (L x = true ↔ M.init ∈ labels (M.toATM x)
            (cfgSet x.length (c * Nat.log 2 x.length + c))
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
        (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
          Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
            ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
        fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
      (∀ L, PTIME1 L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
        (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
        (L x = true ↔
          (tableauATM (M.tableau (inputCfg q₀ blank sym x))
              (Finset.univ : Finset (Γ × Option Q)).toList
              ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
            (2 * T x.length + 1) (.root (T x.length)) = true) ∧
        (tableauATM (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
          (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length)))) ∧
    (∀ (gs : List Gate), WellFormed gs → ∀ (g₀ : ℕ) (b₀ : Bool),
      (cvpATM gs).SpaceBound (fun c => Nat.size c.1 + 1) (Nat.size g₀ + 1) (g₀, b₀)) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) ∧
        ∀ t' q, Calls (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
          q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ A L : Lang,
      (InLRST A L ↔ InAC0LogWidth A L) ∧ (InAC0LogWidth A L ↔ InNC1LogWidth A L)) ∧
    ((∃ F : AC0Width (fun n => n + 1),
        F.constLayerDepth = 0 ∧
        ∀ x : Word, (F.circuit x.length).eval aw90WidthOracle x =
          adaptiveChain aw90WidthOracle x) ∧
      ¬InLRST aw90WidthOracle (adaptiveChain aw90WidthOracle)) := by
  have hfull := aw90_full_width_breaks_rst
  exact ⟨alogspace_p_simulations,
    fun gs hwf g₀ b₀ => cvp_space_bound gs hwf g₀ b₀,
    sigma_in_dspace,
    aw90_width_bounded_red_equiv_rst,
    hfull.1, hfull.2.1⟩

end Bridge4

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) and Unified Allender–Wilson (1990) Atlas -/

section Bridge5AndAtlas

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Live Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and
the unified atlas, uniting all three Allender–Wilson (1990) flagship theorems and all three
sharpness contrasts with the constructive choice-free circuit lower-bound core and the
four-barrier synthesis from `PNP.GrandBarrierSynthesis`. -/
theorem aw90_bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
    -- (1) Allender–Wilson (1990) three flagship theorems:
    ((∀ A L : Lang,
        (InLRST A L ↔ InAC0LogWidth A L) ∧ (InAC0LogWidth A L ↔ InNC1LogWidth A L)) ∧
      (∀ L : Lang,
        (InWidthDepthRedNP L ↔ InPNPLog L) ∧ (InPNPLog L ↔ InPParNP L)) ∧
      (let A := aw90WidthOracle
       let L := adaptiveChain A
       InPWith A L ∧ ¬InLRST A L ∧ ¬InAC0LogWidth A L ∧ ¬InNC1LogWidth A L ∧
         ¬InAC0ConstWidth A L ∧ ¬InPWithLog A L ∧ ¬InPWithConst A L ∧
         ¬InPParWith A L ∧ ¬InWidthDepthRed A L)) ∧
    -- (2) Allender–Wilson (1990) three sharpness contrasts:
    ((∃ F : AC0Width (fun n => n + 1),
        F.constLayerDepth = 0 ∧
        ∀ x : Word, (F.circuit x.length).eval aw90WidthOracle x =
          adaptiveChain aw90WidthOracle x) ∧
      ((∀ L : Lang, InPNP L → InWidthDepthRedNP L) → (∀ L : Lang, InPNP L ↔ InPNPLog L)) ∧
      (∀ A L : Lang, InAC0LogWidthZeroOracle A L ↔ InL L)) ∧
    -- (3) Constructive choice-free separation core (`GrandBarrierSynthesis`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
      (∀ c k : Nat, ∀ N₀ : Nat,
        let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))) ∧
    -- (4) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
        ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
        (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
          PNP.CircuitClosureOracle.bstar q) ∧
        (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
        (∃ p₁ p₂ : PNP.BinaryMachine.Program,
          (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
            PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
              PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
          (∀ (x : Word) (m T : Nat),
            PNP.SATCertificate.compileTableauWord p₁ x m T ≠
              PNP.SATCertificate.compileTableauWord p₂ x m T))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
          PNP.NaturalProofsBarrier.PRFSecure F invDenom →
          ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
            ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
              PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
              PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
        (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize
            (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n →
            PNP.NaturalProofsBarrier.uniformHits
              (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
      ((∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
          20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
            (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
          200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
        (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
          ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
        PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      ((∀ {B S D_bound T_fast : Nat → Nat},
          PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
            False) ∧
        (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
          PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
            (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
            (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
        (∀ n S : Nat, S + 1 ≤ 2 ^ n →
          PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
            (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
        (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
          PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨aw90_width_bounded_red_equiv_rst,
      aw90_binary_search_width_depth_char,
      aw90_width_log_vs_poly_separation⟩,
    ⟨aw90_full_width_breaks_rst.1,
      aw90_binary_search_to_parallel_collapse.2.2.1,
      aw90_zero_width_equals_unrelativized.2.1⟩,
    ⟨hcore.1, hcore.2.1, fun c k => (hcore.2.2.1 c k).2, fun c k => (hcore.2.2.2 c k).2⟩,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

/-- **Unified Allender–Wilson (1990) Width-Bounded Reducibility Atlas
(`aw90_width_bounded_reducibility_atlas`):**
Master capstone combining:
1. All three Allender–Wilson (1990) flagship theorems (`L_{RST}^A = AC^0(A)_{O(log n)} =
   NC^1(A)_{O(log n)}`, `InWidthDepthRedNP = P^{NP[O(log n)]} = P_{||}^{NP}`, and the relativized
   log-width vs polynomial-width adaptive separation);
2. All three sharpness contrasts (full-width `RST` failure, binary-search-to-parallel collapse,
   and zero-width oracle erasure);
3. All five executable `decide` witnesses (3-step binary search vs 7-query census, 3-state `RST`
   determinism, 4-input threshold oracle gate, 3-bit log-vs-full-width witness, and zero-width
   erasure);
4. All five live cross-module bridges (`FiniteAutomata`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem aw90_width_bounded_reducibility_atlas [Entailment.Consistent Peano] :
    -- (1) Three Allender–Wilson (1990) flagship theorems:
    ((∀ A L : Lang,
        (InLRST A L ↔ InAC0LogWidth A L) ∧ (InAC0LogWidth A L ↔ InNC1LogWidth A L)) ∧
      (∀ L : Lang,
        (InWidthDepthRedNP L ↔ InPNPLog L) ∧ (InPNPLog L ↔ InPParNP L)) ∧
      (let A := aw90WidthOracle
       let L := adaptiveChain A
       InPWith A L ∧ ¬InLRST A L ∧ ¬InAC0LogWidth A L ∧ ¬InNC1LogWidth A L ∧
         ¬InAC0ConstWidth A L ∧ ¬InPWithLog A L ∧ ¬InPWithConst A L ∧
         ¬InPParWith A L ∧ ¬InWidthDepthRed A L)) ∧
    -- (2) Three sharpness contrasts:
    ((∃ F : AC0Width (fun n => n + 1),
        F.constLayerDepth = 0 ∧
        ∀ x : Word, (F.circuit x.length).eval aw90WidthOracle x =
          adaptiveChain aw90WidthOracle x) ∧
      ((∀ L : Lang, InPNP L → InWidthDepthRedNP L) → (∀ L : Lang, InPNP L ↔ InPNPLog L)) ∧
      ((∀ A L : Lang, InAC0LogWidthZeroOracle A L ↔ InL L) ∧
        ¬∃ c : OracleCircuitW, c.maxOracleWidth = 0 ∧ ∀ A : Lang, c.eval A [] = A [])) ∧
    -- (3) Five executable `decide` witnesses:
    ((binSearchLo witnessThreshold5 0 8 3 = 5 ∧
        binSearchTrace witnessThreshold5 0 8 3 = [(4, true), (6, false), (5, true)]) ∧
      (rstWitnessProg.askQuery.isQueryIndependent = true ∧
        rstWitnessProg.eval rstOracleA1 [true, false, true] = true ∧
        rstWitnessProg.eval rstOracleA3 [true, false, true] = false) ∧
      (thresholdOracleGate4.maxOracleWidth = 4 ∧
        thresholdOracleGate4.circuitDepth = 2 ∧
        thresholdOracleGate4.eval thresh2Oracle [true, false, true, false] = true) ∧
      ((fullWidthChainCircuit 3).eval witnessChainOracle3 [false, false, false] = true ∧
        logWidthCircuit3.eval witnessChainOracle3 [false, false, false] = false) ∧
      (zeroWidthCircuitWitness.maxOracleWidth = 0 ∧
        zeroWidthCircuitWitness.eraseZeroOracles.oracleDepth = 0)) ∧
    -- (4) Five live public `PNP` cross-module bridges:
    ((∀ (A : Lang) (words : List Word),
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InL (PNP.FiniteAutomata.decideWord words) ∧
        InAC0LogWidth A (PNP.FiniteAutomata.decideWord words)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ¬PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
        ¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
          ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
            PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
            (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
        PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs → ∀ (g₀ : ℕ) (b₀ : Bool),
          (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).SpaceBound
            (fun c => Nat.size c.1 + 1) (Nat.size g₀ + 1) (g₀, b₀)) ∧
      (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
          (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
        Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hb1 := aw90_bridge_finite_automata
  have hb2 := aw90_bridge_constructive_karp_lipton
  have hb3 := aw90_bridge_self_reducible_pspace
  have hb4 := aw90_bridge_cks_aptime_pspace
  have hb5 := aw90_bridge_grand_barrier_synthesis
  have hw1 := aw90_witness_binary_search_3step_vs_7census
  have hw2 := aw90_witness_rst_3state_determinism
  have hw3 := aw90_witness_circuit_width_depth_4input
  have hw4 := aw90_witness_width_log_vs_full_3bit
  have hw5 := aw90_witness_zero_width_erasure
  exact ⟨hb5.1,
    ⟨hb5.2.1.1, hb5.2.1.2.1, hb5.2.1.2.2, aw90_zero_width_equals_unrelativized.2.2⟩,
    ⟨⟨hw1.2.2.1, hw1.2.2.2.1⟩,
      ⟨hw2.1, hw2.2.2.2.2.1, hw2.2.2.2.2.2.2⟩,
      ⟨hw3.1, hw3.2.1, hw3.2.2.2.2.1⟩,
      ⟨hw4.2.1, hw4.2.2.2.2.2.2⟩,
      ⟨hw5.1, hw5.2.1⟩⟩,
    ⟨fun A words => let h := (hb1 A).1 words; ⟨h.1, h.2.1, h.2.2.2.1⟩,
      ⟨hb2.1, hb2.2.1⟩,
      ⟨hb3.1, hb3.2.1⟩,
      hb4.2.1,
      ⟨hb5.2.2.2.1.1.1, hb5.2.2.2.1.1.2.2.2.2.2.2⟩⟩⟩

end Bridge5AndAtlas

end PNP.AW90
