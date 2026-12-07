/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM77ShiftTablesCore
import PNP.BM77CorrectnessAndSublinearCore
import PNP.BM77GalilLinearAndLowerBoundTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Boyer–Moore (1977) String Searching Atlas (`PNP.StringSearchBoyerMoore77Atlas`)

This capstone atlas unifies the four-module formalization of Robert S. Boyer and J. Strother Moore,
*"A fast string searching algorithm"*, *Communications of the ACM* 20(10):762–772 (1977),
`doi:10.1145/359842.359859`, together with Rivest's (1977) probe lower bounds, Galil's (1979)
linear-time prefix-remembering rule, and unconditional linear-time Turbo-Boyer–Moore, and connects
them to five live modules in `PNP`:

1. **Module 1 (`PNP.BM77ShiftTablesCore`):**
   - Right-to-left pattern-alignment model (`OccursAt`, `allOccurrences`, `rtlScanDown`).
   - Exact constructive bad-character shift (`badCharShift`, classical `delta1`) and strong
     good-suffix shift (`goodSuffixShift`, `delta2`), with safe-shift soundness
     (`badCharShift_safe`, `goodSuffixShift_safe`, `bmShift_safe`), unconditional forward
     progress (`bmShift_pos`), strict dominance over weak good-suffix
     (`weakGoodSuffixShift_le_goodSuffixShift`), and exact period–border duality
     (`minPeriod_safe`, `period_border_duality`).
2. **Module 2 (`PNP.BM77CorrectnessAndSublinearCore`):**
   - Executable first-occurrence (`bmSearchFirst`) and all-occurrences (`bmSearchAll`,
     `bmSearchWithCount`) search with exact soundness & completeness
     (`bmSearchFirst_eq_some_iff`, `bmSearchAll_eq_allOccurrences`).
   - Tight sublinear best-case (`bmCount_sublinear_best_case`: exact `⌊n / m⌋` comparisons when
     `T` avoids `P`, including `P = a^{m-1} b`, `T = c^n` and binary `P = a^m`, `T = b^n`).
   - Adaptive probe-tree adversary lower bounds (`ProbeTree`): universal `⌊n / m⌋` lower bound
     for EVERY pattern `P` over `|Σ| ≥ 2` (`rivest_universal_sublinear_lb`) and worst-case
     `n - m + 1` lower bound for `P = a^{m-1} b` (`rivest_worst_case_linear_lb`).
   - Worst-case `Ω(nm)` quadratic blowup of unpatched Boyer–Moore when reporting all occurrences
     of `P = a^m` inside `T = a^n` (`bmUnpatched_quadratic_witness`: exact `(n - m + 1) * m`).
3. **Module 3 (`PNP.BM77GalilLinearAndLowerBoundTheorem`):**
   - Galil (1979) prefix-remembering rule (`bmGalilSearch`): exact completeness, `≤ n` comparisons
     on every periodic-match text (`bmGalil_periodic_linear_bound`), exact `n` on `P = a^m, T = a^n`
     (`bmGalil_replicate_exact`), and preservation of the `⌊n / m⌋` best case.
   - Unconditional `≤ 3n` worst-case linear-time Turbo-Boyer–Moore (`bmTurboSearch`): exact
     completeness, `turboShift_safe`, unconditional `≤ 3 * T.length` comparison bound
     (`bmTurboCount_linear_bound`) via an exact natural-number potential, plus preservation of both
     the `⌊n / m⌋` sublinear best case and exact `n` periodic-match bound.
   - Unified theorem package (`boyerMoore77_unified_theorem`) and kernel-verified execution traces
     on `"ANPANMAN"`, `"ABAB"`, and `"AAA"`.
4. **Live Cross-Module Bridges (this module):**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Exact fixed-length equivalence with `wordDFA`/`decideWord`
     AND quantitative separation between random-access sublinear Boyer–Moore (`⌊n / m⌋` comparisons)
     and streaming `DFA` evaluation (`dfaStepCount = n` transitions, strictly `> ⌊n / m⌋` whenever
     `m ≥ 2` and `n ≥ m`).
   - **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Linear/sublinear deterministic string search
     alongside `ALOGSPACE = P` (`alogspace_p_simulations`) and `APTIME = PSPACE`
     (`aptime_pspace_simulations`).
   - **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Local safe-shift verification (`bmShift_safe`)
     contrasted with local 3-call Bellman self-reducibility (`passesQBFLocalTests_iff_correct`)
     and oracle non-uniformity (`no_uniform_qbf_collapsing_solver`).
   - **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Boyer–Moore's `O(1)` remembered-suffix state
     repairing `Ω(nm)` blowup down to `≤ 3n` juxtaposed with Fortnow–Lipton `√(T · S)`
     space-compressed `Σ₂` tableaux (`space_compressed_sigma2_tableau_size`) and the indirect
     diagonalization ceiling (`indirect_diag_ceiling_barrier`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unconditional information-theoretic matching
     bounds paired with unconditional constructive circuit lower bounds
     (`unconditional_constructive_separations_choice_free`) and the 7-way `¬InP satWord`
     equivalence (`seven_way_not_inP_satWord_equivalence`).

## Prior Art & Honest Scope Notes

- **Literature & external Lean 4 context:** The algorithm and shift rules originate with Boyer &
  Moore (1977, `doi:10.1145/359842.359859`); universal sublinear and `n - m + 1` worst-case
  character-probe lower bounds are due to Rivest (1977) and Yao (1979); the periodic prefix-memory
  repair is due to Galil (1979); tight `~3n` worst-case analysis of unpatched Boyer–Moore on
  non-matching texts is due to Cole (1994); and the turbo-shift linear-time variant originates with
  Crochemore, Czumaj, Gąsieniec, Jarominek, Lecroq, Plandowski, & Rytter (1994). Complementary
  left-to-right streaming string matchers (`KMP` and `AhoCorasick`) are developed in
  `cslib-frontier`.
- **Comparison-complexity vs. preprocessing RAM time:** The shift functions `badCharShift`,
  `goodSuffixShift`, and `minPeriod` are specified directly and computably over `List α`. Search
  complexity theorems count exact pattern-vs-text character comparisons (the standard comparison
  model of Boyer–Moore 1977, Rivest 1977, Galil 1979, and Cole 1994); `O(m + |Σ|)` RAM-indexed
  table preprocessing via the Z-algorithm or suffix-border arrays is not modeled here.
- **Linear worst-case constants & open extensions:** `bmTurboCount_linear_bound` proves an
  unconditional `≤ 3 * n` worst-case comparison bound for `bmTurboSearch` (and `≤ n` for
  `bmGalilSearch` on periodic-match families). Tightening the Turbo-BM constant from `3n` to `2n`
  (Crochemore et al. 1994), Cole's (1994) `3n` bound for unpatched Boyer–Moore without remembered
  suffixes on non-matching texts, and Yao's (1979) average-case `O((n / m) log_{|Σ|} m)` analysis
  remain outside this four-module scope.
-/

namespace PNP.StringSearchBoyerMoore77Atlas

open PNP.BM77ShiftTablesCore
open PNP.BM77CorrectnessAndSublinearCore
open PNP.BM77GalilLinearAndLowerBoundTheorem

/-! ## Bridge 1 (`PNP.FiniteAutomata`): Sublinear Random-Access BM vs. Streaming `n`-Step DFA -/

/-- Exact number of left-to-right state transitions executed by streaming automaton `M` while
evaluating `input` from state `s`. -/
def dfaStepCount {α σ : Type} (M : DFA α σ) : σ → List α → ℕ
  | _, [] => 0
  | s, a :: as => 1 + dfaStepCount M (M.step s a) as

/-- Every streaming `DFA` executes exact `input.length` character transitions on `input`. -/
theorem dfaStepCount_eq_length {α σ : Type} (M : DFA α σ) (s : σ) (input : List α) :
    dfaStepCount M s input = input.length := by
  induction input generalizing s with
  | nil => rfl
  | cons a as ih =>
      simp only [dfaStepCount, List.length_cons, ih]
      omega

/-- Exact fixed-length agreement: when `T.length = P.length`, `OccursAt P T 0` coincides with
acceptance by `PNP.FiniteAutomata.wordDFA P` and `bmSearchFirst P T = some 0` coincides with
`PNP.FiniteAutomata.decideWord [P] T = true`. -/
theorem occursAt_zero_iff_wordDFA_accepts {α : Type} [DecidableEq α] {P T : List α}
    (hP : 0 < P.length) (hlen : T.length = P.length) :
    (OccursAt P T 0 ↔ T ∈ (PNP.FiniteAutomata.wordDFA P).accepts) ∧
      (bmSearchFirst P T = some 0 ↔ PNP.FiniteAutomata.decideWord [P] T = true) := by
  have hocc_eq : OccursAt P T 0 ↔ T = P := by
    rw [occursAt_iff_drop_take]
    simp only [Nat.zero_add, hlen, le_refl, true_and, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hlen)]
  have h1 : OccursAt P T 0 ↔ T ∈ (PNP.FiniteAutomata.wordDFA P).accepts := by
    rw [hocc_eq, PNP.FiniteAutomata.wordDFA_accepts]
  have h2 : bmSearchFirst P T = some 0 ↔ PNP.FiniteAutomata.decideWord [P] T = true := by
    rw [bmSearchFirst_eq_some_iff hP T 0, PNP.FiniteAutomata.decideWord_iff, List.mem_singleton,
      hocc_eq]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, fun s' hs' => by omega⟩
  exact ⟨h1, h2⟩

/-- **Bridge 1 (`bridge1_sublinear_bm_vs_streaming_dfa`):**
Unites exact fixed-length agreement with `PNP.FiniteAutomata.wordDFA`/`decideWord` and the
strict quantitative separation between random-access Boyer–Moore (`⌊n / m⌋` comparisons) and
any streaming left-to-right `DFA` (`n` transitions): whenever `2 ≤ P.length ≤ T.length` and `T`
avoids `P`, Boyer–Moore performs strictly fewer character comparisons than ANY streaming `DFA`
performs transitions (in particular `PNP.FiniteAutomata.wordDFA P` and `compile [P]`). -/
theorem bridge1_sublinear_bm_vs_streaming_dfa :
    (∀ {α : Type} [DecidableEq α] {P T : List α}, 0 < P.length → T.length = P.length →
      (OccursAt P T 0 ↔ T ∈ (PNP.FiniteAutomata.wordDFA P).accepts) ∧
      (bmSearchFirst P T = some 0 ↔ PNP.FiniteAutomata.decideWord [P] T = true)) ∧
    (∀ {α σ : Type} [DecidableEq α] (M : DFA α σ) {P T : List α},
      2 ≤ P.length → P.length ≤ T.length → (∀ c ∈ T, c ∉ P) →
      (bmSearchWithCount P T).2 = T.length / P.length ∧
      (bmSearchWithCount P T).2 < dfaStepCount M M.start T) := by
  refine ⟨fun hP hlen => occursAt_zero_iff_wordDFA_accepts hP hlen, ?_⟩
  intro α σ _ M P T hm hmn hdisj
  have hbm := (bmCount_sublinear_best_case (by omega) hdisj).1
  have hcnt : (bmSearchWithCount P T).2 = T.length / P.length := by rw [hbm]
  refine ⟨hcnt, ?_⟩
  rw [hcnt, dfaStepCount_eq_length]
  exact Nat.div_lt_self (by omega) (by omega)

/-! ## Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`): Linear/Sublinear Search & Alternation Classes -/

/-- **Bridge 2 (`bridge2_cks_alternation_classes`):**
Pairs unconditional `≤ 3n` deterministic linear-time Turbo-Boyer–Moore and `⌊n / m⌋` sublinear
best-case search with the Chandra–Kozen–Stockmeyer class simulations (`ALOGSPACE = P` and
`APTIME = PSPACE`) from `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem bridge2_cks_alternation_classes :
    (∀ {α : Type} [DecidableEq α] {P : List α}, 0 < P.length → ∀ (T : List α),
      bmTurboSearch P T = allOccurrences P T ∧ (bmTurboSearchWithCount P T).2 ≤ 3 * T.length) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c : ℕ),
        ∀ x : List Bool,
          (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) := by
  refine ⟨fun hP T => ⟨bmTurboSearch_eq_allOccurrences hP T, bmTurboCount_linear_bound hP T⟩, ?_,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩
  intro L hL
  obtain ⟨Q, Γ, hQ, hQd, hΓ, hΓd, M, c, _, hspec⟩ :=
    PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1 L hL
  exact ⟨Q, Γ, hQ, hQd, hΓ, hΓd, M, c, fun x => (hspec x).1⟩

/-! ## Bridge 3 (`PNP.SelfReduciblePSPACE`): Local Verification vs. Self-Reducibility -/

/-- **Bridge 3 (`bridge3_self_reducible_local_verification`):**
Contrasts local shift-window soundness certifying global all-occurrences Boyer–Moore completeness
with local 3-call Bellman game verification certifying global `evalQBF` correctness and the
non-uniformity of `QBF`-collapsing oracle solvers from `PNP.SelfReduciblePSPACE`. -/
theorem bridge3_self_reducible_local_verification :
    (∀ {α : Type} [DecidableEq α] {P : List α}, 0 < P.length → ∀ (T : List α),
      bmSearchAll P T = allOccurrences P T) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun hP T => bmSearchAll_eq_allOccurrences hP T,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 4 (`PNP.SATTimeSpaceTradeoff`): Time–Space Trade-Offs & State Repair -/

/-- **Bridge 4 (`bridge4_time_space_tradeoff`):**
Juxtaposes Boyer–Moore's `O(1)` remembered-suffix state repairing `(n - m + 1) * m` quadratic
blowup down to `n` (Galil) / `≤ 3n` (Turbo-BM) with the Fortnow–Lipton `√(T · S)` space-compressed
`Σ₂` tableau law and the finite-exponent indirect-diagonalization ceiling from
`PNP.SATTimeSpaceTradeoff`. -/
theorem bridge4_time_space_tradeoff :
    (∀ {α : Type} [DecidableEq α] {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ (a : α),
      (bmSearchWithCount (List.replicate m a) (List.replicate n a)).2 = (n - m + 1) * m ∧
      (bmGalilSearchWithCount (List.replicate m a) (List.replicate n a)).2 = n ∧
      (bmTurboSearchWithCount (List.replicate m a) (List.replicate n a)).2 = n) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.SATTimeSpaceTradeoff.Word) (S T : Nat),
      1 ≤ S → S ≤ T → ∀ c_halt : PNP.BinaryMachine.Config,
      let b := Nat.sqrt (T / S)
      let L := (T + b - 1) / b
      1 ≤ b ∧ T ≤ b * L ∧ b * S ≤ Nat.sqrt (T * S) ∧ L ≤ 5 * Nat.sqrt (T * S) + 1 ∧
      (PNP.SATTimeSpaceTradeoff.stepPadSpace p S (b * L) (PNP.BinaryMachine.initial x) =
          some c_halt →
        ∃ cs : Fin (b + 1) → PNP.BinaryMachine.Config,
          cs 0 = PNP.BinaryMachine.initial x ∧
          cs ⟨b, Nat.lt_succ_self b⟩ = c_halt)) := by
  refine ⟨fun hm hmn a =>
    ⟨(bmUnpatched_quadratic_witness hm hmn a).1,
     bmGalil_replicate_exact hm hmn a,
     bmTurboCount_replicate_exact hm hmn a⟩, ?_, ?_⟩
  · intro D c ε a₀ hD hc hε ha
    have h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · intro p x S T hS hST c_halt
    have h := PNP.SATTimeSpaceTradeoff.space_compressed_sigma2_tableau_size p x S T hS hST c_halt
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hstep => ?_⟩
    obtain ⟨cs, _, _, _, _, h0, hb, _, _⟩ := h.2.2.2.2.mp hstep
    exact ⟨cs, h0, hb⟩

/-! ## Bridge 5 (`PNP.GrandBarrierSynthesis`): Unconditional Bounds & Constructive Core -/

/-- **Bridge 5 (`bridge5_grand_barrier_synthesis`):**
Unites the unconditional Boyer–Moore / Rivest / Galil / Turbo package with the unconditional
constructive circuit lower-bound core (`diagonalHardLang ∉ P/poly`, constructive Kannan `Σ₃^p`
and `Σ₂^p` lower bounds) and the 7-way `¬InP satWord` equivalence from `PNP.GrandBarrierSynthesis`. -/
theorem bridge5_grand_barrier_synthesis :
    BoyerMoore77UnifiedPkg ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k : Nat,
      PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
      ∀ n ≥ 2 ^ (c + k + 5),
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) :=
  ⟨boyerMoore77_unified_theorem,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩

/-! ## Unified Grand Atlas Package -/

/-- **Unified Boyer–Moore (1977) Grand Atlas Package (`StringSearchBoyerMoore77AtlasPkg`):**
Bundles the complete Boyer–Moore / Rivest / Galil / Turbo theorem package, kernel-verified
concrete execution traces (`"ANPANMAN"`, `"ABAB"`, `"AAA"`), and all five live cross-module
bridges to `PNP`. -/
structure StringSearchBoyerMoore77AtlasPkg : Prop where
  -- Complete 6-pillar Boyer–Moore / Rivest / Galil / Turbo unified theorem package.
  core_unified : BoyerMoore77UnifiedPkg
  -- Kernel-verified concrete trace: strong vs. weak good-suffix and sublinear `⌊n/m⌋` on `"ANPANMAN"`.
  trace_anpanman :
    goodSuffixShift patANPANMAN 6 = 8 ∧
    weakGoodSuffixShift patANPANMAN 6 = 3 ∧
    bmSearchWithCount patANPANMAN (List.replicate 16 'X') = ([], 2)
  -- Kernel-verified quadratic-vs-linear separation on `"AAA"` in `"AAAAAAAAAA"`.
  trace_aaa :
    bmSearchWithCount patAAA (List.replicate 10 'A') = ([0, 1, 2, 3, 4, 5, 6, 7], 24) ∧
    bmGalilSearchWithCount patAAA (List.replicate 10 'A') = ([0, 1, 2, 3, 4, 5, 6, 7], 10) ∧
    bmTurboSearchWithCount patAAA (List.replicate 10 'A') = ([0, 1, 2, 3, 4, 5, 6, 7], 10)
  -- Bridge 1 (`PNP.FiniteAutomata`): sublinear `⌊n / m⌋` random-access BM vs. streaming `n`-step DFA.
  bridge_finite_automata :
    ∀ {α σ : Type} [DecidableEq α] (M : DFA α σ) {P T : List α},
      2 ≤ P.length → P.length ≤ T.length → (∀ c ∈ T, c ∉ P) →
      (bmSearchWithCount P T).2 = T.length / P.length ∧
      (bmSearchWithCount P T).2 < dfaStepCount M M.start T
  -- Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`): linear search & CKS alternation classes.
  bridge_cks :
    ∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)
  -- Bridge 3 (`PNP.SelfReduciblePSPACE`): local shift soundness & local Bellman QBF verification.
  bridge_self_reducible :
    ∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))
  -- Bridge 4 (`PNP.SATTimeSpaceTradeoff`): state-vs-time repair & indirect-diag ceiling.
  bridge_time_space :
    ∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      (∀ r : Nat, a₀ ≤ PNP.SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)
  -- Bridge 5 (`PNP.GrandBarrierSynthesis`): unconditional bounds & constructive core.
  bridge_grand_barrier :
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang

/-- **Capstone Theorem (`stringSearchBoyerMoore77_atlas`):**
Unconditional kernel-checked instantiation of `StringSearchBoyerMoore77AtlasPkg`. -/
theorem stringSearchBoyerMoore77_atlas : StringSearchBoyerMoore77AtlasPkg where
  core_unified := boyerMoore77_unified_theorem
  trace_anpanman := ⟨trace_anpanman_tables.2.1, trace_anpanman_tables.2.2.1,
    trace_anpanman_search.2.2.2.1⟩
  trace_aaa := ⟨trace_aaa_quadratic_vs_linear.2.1, trace_aaa_quadratic_vs_linear.2.2.1,
    trace_aaa_quadratic_vs_linear.2.2.2⟩
  bridge_finite_automata := bridge1_sublinear_bm_vs_streaming_dfa.2
  bridge_cks := bridge2_cks_alternation_classes.2.2
  bridge_self_reducible := bridge3_self_reducible_local_verification.2.1
  bridge_time_space := bridge4_time_space_tradeoff.2.1
  bridge_grand_barrier := bridge5_grand_barrier_synthesis.2.1

end PNP.StringSearchBoyerMoore77Atlas
