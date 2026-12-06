/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RS81SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified Rackoff–Seiferas (1981) Nondeterministic Limitations Atlas

This module is the fourth and capstone file formalizing:

> Charles W. Rackoff and Joel I. Seiferas,
> *"Limitations on Separating Nondeterministic Complexity Classes"*,
> *SIAM Journal on Computing* **10**(4):742–745 (November 1981), `doi:10.1137/0210057`,

together with five live public `PNP` bridges:

1. **Bridge 1 (`rs81_bridge_finite_automata`):**
   Compiles every finite-state `DFA Bool (Fin m)` into `NOracleProg.dfaProg` and every finite word
   list `PNP.FiniteAutomata.decideWord words` into `finiteWordListProg words`, proving
   unconditionally that both lie in `InDTIMERel A (fun n => n + 1) ⊆ InNTIMERel A (fun n => n + 1)`
   for every oracle `A`, and pairs this with `PNP.FiniteAutomata.list_language_regular` and
   `PNP.FiniteAutomata.diagonal_language_regular`.
2. **Bridge 2 (`rs81_bridge_constructive_karp_lipton`):**
   Connects Rackoff–Seiferas relativized `NTIME` collapse and the `SFM78` relativizing separation
   boundary with `PNP.ConstructiveKarpLipton.inP_implies_inPPoly`, choice-free Shannon non-uniform
   separation (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton
   `Π₂ ↔ Σ₂` collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **Bridge 3 (`rs81_bridge_self_reducible_pspace`):**
   Connects Rackoff–Seiferas oracle-encoding collapse and query-length sharpness with
   `PNP.SelfReduciblePSPACE.OracleQBFClosure.bstarQBF_collapsing`, `testOracleQBF_sat`, and the
   uniform oracle-solver refutation `no_uniform_qbf_collapsing_solver`.
4. **Bridge 4 (`rs81_bridge_cks_aptime_pspace`):**
   Connects Rackoff–Seiferas's space-vs-time oracle-tape asymmetry
   (`rs81_space_vs_time_relativization_remark`) with Chandra–Kozen–Stockmeyer (1981)'s
   `APTIME = PSPACE`, `ALOGSPACE = P`, and `APSPACE = EXPTIME` simulations
   (`aptime_pspace_simulations`, `alogspace_p_simulations`, `apspace_exptime_simulations`).
5. **Bridge 5 (`rs81_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
   Unites Rackoff–Seiferas tight relativized collapse, the `SFM78` translational separation
   boundary, and query-length sharpness with the active-variable SAT and Shannon non-uniform
   conjuncts of `unconditional_constructive_separations_choice_free` and
   `four_barrier_and_escape_route_synthesis` from `PNP.GrandBarrierSynthesis`.

**Scope & Assumption Boundary.** The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
premise is isolated strictly to Bridge 5 (`rs81_bridge_grand_barrier_synthesis`) and the unified
atlas theorem `nondet_limits_rackoff_seiferas81_atlas`. All core Rackoff–Seiferas (1981) theorems,
sharpness contrasts, executable `decide` witnesses, and Bridges 1–4 are completely unconditional
and independent of Peano consistency. Open unrelativized separations (`P ≠ NP`, `L ≠ NL`, and
whether non-relativizing techniques can tighten `NTIME(t₁)` vs. `NTIME(t₂)` below the
`t₁(n + 1) = o(t₂(n))` threshold) remain open and are neither claimed nor assumed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.NondetLimitsRackoffSeiferas81Atlas

open PNP.RS81

/-! ## Section 1: Bridge 1 — Concrete `FiniteAutomata` Compilation into `DTIME^A(O(n)) ⊆ NTIME^A(O(n))` -/

/-- Upper bound on word lengths occurring in a finite word list `words`. -/
def maxWordLen (words : List Word) : ℕ :=
  words.foldl (fun acc w => max acc w.length) 0

/-- Every word `w ∈ words` satisfies `w.length ≤ maxWordLen words`. -/
theorem length_le_maxWordLen {words : List Word} {w : Word} (hw : w ∈ words) :
    w.length ≤ maxWordLen words := by
  have hgen : ∀ (ws : List Word) (init : ℕ),
      (∀ u ∈ ws, u.length ≤ ws.foldl (fun acc x => max acc x.length) init) ∧
      init ≤ ws.foldl (fun acc x => max acc x.length) init := by
    intro ws
    induction ws with
    | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
    | cons u us ih =>
      intro init
      obtain ⟨hus, hinit⟩ := ih (max init u.length)
      refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) hinit⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_max_right _ _) hinit
      · exact hus x hx'
  exact (hgen words 0).1 w hw

/-- Deterministic `NOracleProg` deciding `PNP.FiniteAutomata.decideWord words` in linear time
`O(|x| + 1)` with zero oracle queries. -/
def finiteWordListProg (words : List Word) : NOracleProg :=
  let cutoff := maxWordLen words + 1
  .patchFinite cutoff (buildFiniteTable (PNP.FiniteAutomata.decideWord words) cutoff) (.constB false)

/-- `finiteWordListProg words` is structurally deterministic. -/
theorem isDetProg_finiteWordListProg (words : List Word) :
    IsDetProg (finiteWordListProg words) := trivial

/-- For every oracle `A` and every finite word list `words`, `PNP.FiniteAutomata.decideWord words`
lies in `InDTIMERel A (fun n => n + 1)` (and hence `InNTIMERel A (fun n => n + 1)`). -/
theorem finiteAutomata_decideWord_inDTIMERel (A : Oracle) (words : List Word) :
    InDTIMERel A (fun n => n + 1) (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨finiteWordListProg words, 2, by omega, isDetProg_finiteWordListProg words, fun x => ?_⟩
  let fuel := 2 * (x.length + 1) + 2
  have hfuel_ne : fuel ≠ 0 := by dsimp only [fuel]; omega
  have hoh : x.length + 1 < fuel := by dsimp only [fuel]; omega
  change (evalNO A (finiteWordListProg words) x [] fuel).1 =
    some (PNP.FiniteAutomata.decideWord words x)
  unfold evalNO
  simp only [finiteWordListProg, hfuel_ne, hoh, ↓reduceDIte]
  by_cases hlt : x.length < maxWordLen words + 1
  · simp only [hlt, ↓reduceIte]
    have hlk := lookupTable_buildFiniteTable (PNP.FiniteAutomata.decideWord words)
      (maxWordLen words + 1) (le_of_lt hlt)
    simp [hlk]
  · simp only [hlt, ↓reduceIte]
    have hsub_ne : fuel - (x.length + 1) ≠ 0 := by dsimp only [fuel]; omega
    unfold evalNO
    simp only [hsub_ne, ↓reduceDIte]
    have hnotmem : x ∉ words := by
      intro hmem
      have hle := length_le_maxWordLen hmem
      omega
    have hfalse : PNP.FiniteAutomata.decideWord words x = false := by
      cases h : PNP.FiniteAutomata.decideWord words x
      · rfl
      · exact False.elim (hnotmem ((PNP.FiniteAutomata.decideWord_iff words x).mp h))
    rw [hfalse]

/-- Compile any concrete `DFA Bool (Fin m)` (`m ≥ 1`) with start state `0` into `NOracleProg.dfaProg`. -/
noncomputable def compileFinDFA {m : ℕ} (M : DFA Bool (Fin m)) : NOracleProg :=
  let trans0 := (List.finRange m).map (fun s => (M.step s false).val)
  let trans1 := (List.finRange m).map (fun s => (M.step s true).val)
  let acc := (List.finRange m).map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _))
  .dfaProg m trans0 trans1 acc

/-- Exact state-evolution correspondence for `compileFinDFA M`. -/
theorem runDFATable_compileFinDFA {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m))
    (hstart : M.start = ⟨0, hm⟩) (x : Word) :
    runDFATable m
      ((List.finRange m).map (fun s => (M.step s false).val))
      ((List.finRange m).map (fun s => (M.step s true).val))
      ((List.finRange m).map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _))) x =
      @decide (x ∈ M.accepts) (Classical.propDecidable _) := by
  let fr := List.finRange m
  let t0 := fr.map (fun s => (M.step s false).val)
  let t1 := fr.map (fun s => (M.step s true).val)
  let acc := fr.map (fun s => @decide (s ∈ M.accept) (Classical.propDecidable _))
  have hfin_get (s : Fin m) : fr[s.val]? = some s := by
    have hlt : s.val < fr.length := by simp [fr, s.isLt]
    rw [List.getElem?_eq_getElem hlt]
    simp [fr]
  have hfold : ∀ (w : Word) (s : Fin m),
      w.foldl (fun st b => (if b then t1 else t0).getD st 0 % m) s.val = (M.evalFrom s w).val := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons b bs ih =>
      intro s
      simp only [List.foldl_cons, DFA.evalFrom_cons]
      have hstep : ((if b then t1 else t0).getD s.val 0) % m = (M.step s b).val := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, t0, List.getD_eq_getElem?_getD,
            List.getElem?_map, hfin_get s, Option.map_some, Option.getD_some]
          exact Nat.mod_eq_of_lt (M.step s false).isLt
        · simp only [↓reduceIte, t1, List.getD_eq_getElem?_getD, List.getElem?_map,
            hfin_get s, Option.map_some, Option.getD_some]
          exact Nat.mod_eq_of_lt (M.step s true).isLt
      rw [hstep]
      exact ih (M.step s b)
  have hm_ne : m ≠ 0 := by omega
  unfold runDFATable
  simp only [hm_ne, ↓reduceIte]
  have hfin := hfold x ⟨0, hm⟩
  change acc.getD (x.foldl (fun st b => (if b then t1 else t0).getD st 0 % m) 0) false = _
  rw [hfin]
  have heval : M.evalFrom ⟨0, hm⟩ x = M.eval x := by rw [← hstart]; rfl
  rw [heval]
  simp only [acc, List.getD_eq_getElem?_getD, List.getElem?_map, hfin_get (M.eval x),
    Option.map_some, Option.getD_some]
  exact Bool.eq_iff_iff.mpr (by simp [DFA.mem_accepts])

/-- Every `DFA Bool (Fin m)` (`m ≥ 1`, start state `0`) compiles directly into
`InDTIMERel A (fun n => n + 1)` for every oracle `A`. -/
theorem finDFA_inDTIMERel (A : Oracle) {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m))
    (hstart : M.start = ⟨0, hm⟩) :
    InDTIMERel A (fun n => n + 1)
      (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _)) := by
  refine ⟨compileFinDFA M, 1, le_refl 1, trivial, fun x => ?_⟩
  unfold evalNO
  have hne : 1 * (x.length + 1) + 1 ≠ 0 := by omega
  have hle : x.length + 1 ≤ 1 * (x.length + 1) + 1 := by omega
  simp only [compileFinDFA, hne, hle, ↓reduceDIte, ↓reduceIte]
  exact congrArg some (runDFATable_compileFinDFA hm M hstart x)

/-- **Bridge 1 (`rs81_bridge_finite_automata`):**
Places every finite-word DFA (`PNP.FiniteAutomata.decideWord words`) and every `Fin m` DFA inside
base `InDTIMERel A (n + 1) ⊆ InNTIMERel A (n + 1)` for every oracle `A`, paired with
`list_language_regular` and `diagonal_language_regular`. -/
theorem rs81_bridge_finite_automata :
    (∀ (A : Oracle) (words : List Word),
      InDTIMERel A (fun n => n + 1) (PNP.FiniteAutomata.decideWord words) ∧
      InNTIMERel A (fun n => n + 1) (PNP.FiniteAutomata.decideWord words)) ∧
    (∀ (A : Oracle) {m : ℕ} (hm : 0 < m) (M : DFA Bool (Fin m)),
      M.start = ⟨0, hm⟩ →
      InDTIMERel A (fun n => n + 1)
        (fun x => @decide (x ∈ M.accepts) (Classical.propDecidable _))) ∧
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : _root_.Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        _root_.Language Bool)) :=
  ⟨fun A words =>
      ⟨finiteAutomata_decideWord_inDTIMERel A words,
       inDTIMERel_subset_inNTIMERel (finiteAutomata_decideWord_inDTIMERel A words)⟩,
   fun A {_} hm M hs => finDFA_inDTIMERel A hm M hs,
   fun words => PNP.FiniteAutomata.list_language_regular words,
   fun run p => PNP.FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 2: Bridge 2 — Constructive Karp–Lipton & Non-Uniform Circuit Lower Bounds -/

/-- **Bridge 2 (`rs81_bridge_constructive_karp_lipton`):**
Pairs Rackoff–Seiferas relativized `NTIME` collapse and the `SFM78` relativizing polynomial
hierarchy with `PNP.ConstructiveKarpLipton`'s `P ⊆ P/poly` (`inP_implies_inPPoly`), choice-free
Shannon separation (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton
`Π₂ ↔ Σ₂` collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem rs81_bridge_constructive_karp_lipton :
    ((∃ A : Oracle, ∀ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
        InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) ∧
      (∀ (A : Oracle) (k : ℕ), 1 ≤ k →
        ∃ L : Language,
          InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L ∧
          ¬ InNTIMERel A (fun n => (n + 2) ^ k) L)) ∧
    ((∀ {L : Word → Bool}, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
        ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
          PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List PNP.OracleCircuit.Circuit,
              Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : ℕ) (hm : m < Cs.length),
                (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => PNP.OracleCircuit.lookup
                    (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                      (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true)) :=
  ⟨⟨rs81_double_exp_supergap_collapse.2.2,
    fun A k hk => (rs81_relativized_poly_ntime_hierarchy A k hk).2⟩,
   ⟨fun h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
    PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
    fun h => PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 h⟩⟩

/-! ## Section 3: Bridge 3 — Self-Reducible `PSPACE` & `QBF`-Collapsing Oracles -/

/-- **Bridge 3 (`rs81_bridge_self_reducible_pspace`):**
Unites Rackoff–Seiferas oracle-encoding collapse and query-length sharpness with
`PNP.SelfReduciblePSPACE`'s `QBF`-collapsing oracle `bstarQBF` (`bstarQBF_collapsing`),
`testOracleQBF_sat`, and the unconditional non-uniformity barrier
`no_uniform_qbf_collapsing_solver`. -/
theorem rs81_bridge_self_reducible_pspace :
    ((∃ A : Oracle, ∀ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
        InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) ∧
      (∀ B : ℕ → ℕ, (∃ n : ℕ, B n < n) →
        ¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
          ∀ A : Oracle, QueryBoundedNProg A p B (oracleMemLang A) t)) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (∀ (A : Word → Bool) (n : ℕ),
        PNP.SelfReduciblePSPACE.OracleQBF.Sat A
          (PNP.SelfReduciblePSPACE.encodeOracleQBF
            (PNP.SelfReduciblePSPACE.testOracleQBF n)) ↔
          PNP.FreshBlock.BlockTrue A n) ∧
      ¬ ∃ e : ℕ, ∀ A : Word → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : ℕ, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨rs81_double_exp_supergap_collapse.2.2, rs81_query_length_needed_for_collapse.2.1⟩,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.testOracleQBF_sat,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-! ## Section 4: Bridge 4 — Chandra–Kozen–Stockmeyer `APTIME = PSPACE` & Space-vs-Time Asymmetry -/

/-- **Bridge 4 (`rs81_bridge_cks_aptime_pspace`):**
Pairs Rackoff–Seiferas's space-vs-time oracle-tape asymmetry
(`rs81_space_vs_time_relativization_remark`) with Chandra–Kozen–Stockmeyer (1981)'s alternating
time-vs-space identities (`aptime_pspace_simulations`, `alogspace_p_simulations`,
`apspace_exptime_simulations`) from `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem rs81_bridge_cks_aptime_pspace :
    (RS81Addressable (fun n => 2 ^ (4 * 2 ^ n)) ∧
      (∀ c n : ℕ, 2 ^ (c + 4) ≤ n → (wordsUpTo (c * Nat.log 2 (n + 2))).length < 2 ^ n) ∧
      (∀ fam : Word → SpaceReachProblem,
        ∃ A : Oracle, InDTIMERel A (fun n => n + 1) (spaceFamilyLang fam))) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE (fun x => !L x)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.APSPACE (fun x => !L x))) :=
  ⟨⟨rs81_space_vs_time_relativization_remark.1,
    fun c n hn => (rs81_space_vs_time_relativization_remark.2.1 c n hn).1,
    rs81_space_vs_time_relativization_remark.2.2.1⟩,
   ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.alogspace_compl h,
    fun _ h => PNP.CKSAPTimeEqPSPACETheorem.apspace_compl h⟩⟩

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis (Peano Consistency Isolated) -/

/-- **Bridge 5 (`rs81_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
Unites Rackoff–Seiferas tight relativized collapse, the `SFM78` translational separation
dichotomy, and query-length sharpness with:
- Active-variable SAT equivalence and choice-free Shannon non-uniform lower bound (the first two
  conjuncts of `unconditional_constructive_separations_choice_free`), and
- The four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization vs.
  white-box non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect
  diagonalization quartic ceiling, and Williams/meta-complexity polarity).

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` premise enters strictly via
`four_barrier_and_escape_route_synthesis`. -/
theorem rs81_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∃ A : Oracle, ∀ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
        InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) ∧
      (∀ (A : Oracle) (k : ℕ), 1 ≤ k →
        ∃ L : Language,
          InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L ∧
          ¬ InNTIMERel A (fun n => (n + 2) ^ k) L) ∧
      (∀ B : ℕ → ℕ, (∃ n : ℕ, B n < n) →
        ¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
          ∀ A : Oracle, QueryBoundedNProg A p B (oracleMemLang A) t)) ∧
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨rs81_double_exp_supergap_collapse.2.2,
      fun A k hk => (rs81_relativized_poly_ntime_hierarchy A k hk).2,
      rs81_query_length_needed_for_collapse.2.1⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

/-! ## Section 6: Unified Rackoff–Seiferas (1981) Nondeterministic Limitations Atlas -/

/-- **Unified Rackoff–Seiferas (1981) Nondeterministic Limitations Atlas
(`nondet_limits_rackoff_seiferas81_atlas`):**
Master capstone combining the full formalization of Charles W. Rackoff and Joel I. Seiferas,
*"Limitations on Separating Nondeterministic Complexity Classes"*, *SIAM Journal on Computing*
**10**(4):742–745 (November 1981, `doi:10.1137/0210057`):
1. **Flagship Theorem 1 (`rs81_oracle_collapses_tight_ntime`):**
   Sub-translational full `NTIME^A` collapse (`t₂(n) = o(t₁(n + 1))`), super-exponential gap
   equality `∃ A, NTIME^A(2^(6 · 2^n)) = NTIME^A(2^(4 · 2^n))`, exact `+ 1` translational shift
   and fixed-factor collapse for `2^n` and `(n + 2)^2`, and constant-factor invariance.
2. **Flagship Theorem 2 (`rs81_translational_vs_collapse_dichotomy`):**
   Razor-sharp dichotomy inside the same `NOracleProg` model separating `t₁(n + 1) = o(t₂(n))`
   (universal relativized separation across all oracles `A`) from `t₂(n) = o(t₁(n + 1))`
   (relativized collapse under `∃ A`), refuting any relativizing tightening of `SFM78`.
3. **Flagship Theorem 3 (`rs81_space_vs_time_relativization_remark`):**
   Space-vs-time oracle-tape asymmetry contrasting `NTIME^A(t)` witness-block capacity against
   the `O(log n)` query-space pigeonhole obstruction and unbounded-oracle-tape `L`/`NL` collapse.
4. **Sharpness Contrasts & Five Executable `decide` Witnesses (`RS81SharpnessAndWitnessTheorem`):**
   Query-length sharpness (`|q| ≥ |x| + Ω(log M)`), exact `+ 1` razor edge across polynomial,
   exponential, and double-exponential bounds, fixed-empty-oracle speedup contrast, and all five
   kernel-checked `decide` witnesses.
5. **Five Live Public `PNP` Bridges:**
   `FiniteAutomata`, `ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`,
   and `GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly here). -/
theorem nondet_limits_rackoff_seiferas81_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 — Tight Relativized `NTIME^A` Collapse:
    ((∃ A : Oracle, ∀ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ↔
        InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L) ∧
      (∀ c : ℕ, 1 ≤ c →
        ∃ A : Oracle, ∀ L : Language,
          InNTIMERelExact A (fun n => c * 2 ^ (n + 1)) L →
          InNTIMERel A (fun n => 2 ^ n) L) ∧
      (∀ c : ℕ, 1 ≤ c →
        ∃ A : Oracle, ∀ L : Language,
          InNTIMERelExact A (fun n => c * (n + 3) ^ 2) L →
          InNTIMERel A (fun n => (n + 2) ^ 2) L)) ∧
    -- (2) Flagship Theorem 2 — Razor-Sharp Relativization Dichotomy:
    ((∀ (A : Oracle) (k : ℕ), 1 ≤ k →
        ∃ L : Language,
          InNTIMERel A (fun n => (n + 2) ^ (k + 1)) L ∧
          ¬ InNTIMERel A (fun n => (n + 2) ^ k) L) ∧
      ¬ (∀ A : Oracle, ∃ L : Language,
        InNTIMERel A (fun n => 2 ^ (6 * 2 ^ n)) L ∧
        ¬ InNTIMERel A (fun n => 2 ^ (4 * 2 ^ n)) L)) ∧
    -- (3) Flagship Theorem 3 — Space-vs-Time Oracle-Tape Asymmetry:
    ((∀ c n : ℕ, 2 ^ (c + 4) ≤ n → (wordsUpTo (c * Nat.log 2 (n + 2))).length < 2 ^ n) ∧
      (∀ fam : Word → SpaceReachProblem,
        ∃ A : Oracle, InDTIMERel A (fun n => n + 1) (spaceFamilyLang fam))) ∧
    -- (4) Sharpness Contrasts & Five Executable `decide` Witnesses:
    ((∀ B : ℕ → ℕ, (∃ n : ℕ, B n < n) →
        ¬ ∃ (p : NOracleProg) (t : ℕ → ℕ),
          ∀ A : Oracle, QueryBoundedNProg A p B (oracleMemLang A) t) ∧
      (¬ TranslationalLittleO (fun n => 2 ^ n) (fun n => 2 ^ (n + 1))) ∧
      (¬ ∃ c : ℕ, ∀ n : ℕ, 2 ^ (6 * 2 ^ n) ≤ c * 2 ^ (4 * 2 ^ n) + c) ∧
      ((∀ e₁ e₂ x₁ x₂ : Fin 4,
          encodeInst e₁.val (bits2 x₁) = encodeInst e₂.val (bits2 x₂) → e₁ = e₂ ∧ x₁ = x₂) ∧
        ((wordsOfLen 2).all (fun x => finWitnessOracle x == finCollapseSimCheck x) = true) ∧
        (2 ^ (4 * 2 ^ 1) < 2 ^ (6 * 2 ^ 1) ∧ 2 ^ (6 * 2 ^ 1) < 2 ^ (4 * 2 ^ 2)) ∧
        (∀ a b c d : Fin 2, ∃ i j : Fin 4,
          i ≠ j ∧ [a, b, c, d].getD i.val 0 = [a, b, c, d].getD j.val 0) ∧
        (∀ e : Fin 2, ∀ x : Fin 4,
          (witnessBlock (fun _ => 7) e.val (bits2 x)).all (fun q => q.length == 7) = true))) ∧
    -- (5) Five Live Public `PNP` Bridges:
    ((∀ (A : Oracle) (words : List Word),
        InDTIMERel A (fun n => n + 1) (PNP.FiniteAutomata.decideWord words)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (¬ PNP.OracleCounterexample.RelativizedQ1)) := by
  have hf1 := rs81_oracle_collapses_tight_ntime
  have hf2 := rs81_translational_vs_collapse_dichotomy
  have hf3 := rs81_space_vs_time_relativization_remark
  have hb1 := rs81_bridge_finite_automata
  have hb2 := rs81_bridge_constructive_karp_lipton
  have hb3 := rs81_bridge_self_reducible_pspace
  have hb4 := rs81_bridge_cks_aptime_pspace
  have hb5 := rs81_bridge_grand_barrier_synthesis
  exact ⟨⟨hf1.2.1,
      fun c hc => let ⟨A, h1, _⟩ := hf1.2.2.1 c hc; ⟨A, h1⟩,
      hf1.2.2.2.1⟩,
    ⟨fun A k hk => (hf2.1 A k hk).2, hf2.2.2.2⟩,
    ⟨fun c n hn => (hf3.2.1 c n hn).1, hf3.2.2.1⟩,
    ⟨rs81_query_length_needed_for_collapse.2.1,
      rs81_exact_plus_one_threshold.2.1.1,
      rs81_empty_oracle_permits_tight_speedup.2.1,
      ⟨rs81_witness_encodeInst_inj_and_len.1,
       rs81_witness_finite_collapse_sim,
       rs81_witness_plus_one_threshold.2.2,
       rs81_witness_query_truncation_collision.2,
       rs81_witness_block_disjoint_and_capacity.1⟩⟩,
    ⟨fun A words => (hb1.1 A words).1,
      hb2.2.2.1,
      hb3.2.1,
      hb4.2.2.1,
      hb5.2.2.1.2.1⟩⟩

end PNP.NondetLimitsRackoffSeiferas81Atlas
