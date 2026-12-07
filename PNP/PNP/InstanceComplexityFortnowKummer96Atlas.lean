/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.FK96InstanceAndKolmogorovModelCore
import PNP.FK96ExpHardnessAndPigeonholeICCore
import PNP.FK96TallyUndecidableAndSharpnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Resource-Bounded Instance Complexity Atlas (Fortnow–Kummer 1996)

This module unifies the formalization of resource-bounded instance complexity from
Lance Fortnow and Martin Kummer (1996), *"On resource-bounded instance complexity"*,
*Theoretical Computer Science* **161**(1–2):123–140 (`doi:10.1016/0304-3975(95)00097-6`;
conference version in *12th STACS '95*, LNCS 900, pp. 597–608,
`doi:10.1007/3-540-59042-0_108`), building on Orponen, Ko, Schöning, and Watanabe (1994),
and connects the core instance-complexity theorems directly to five surrounding modules in the
repository:

1. **Unified Fortnow–Kummer Master Theorem (`fk96_master_instance_complexity_theorem`):**
   Aggregates the Kolmogorov upper bound (`ic^{t'}(x : A) ≤ C^t(x) + c₀`), the exact
   constant-complexity characterization of uniform `P` (`InP A ↔ ∃ tb c, ∀ x, ic ≤ c`),
   the `O(log n)`-to-`P/poly` inclusion, the unconditional `EXP`-hard instance-complexity lower
   bound (`ic^t(y : H) + c ≥ C^{t'}(y)` infinitely often for every `≤_{1-tt}^p`-hard or
   `≤_m^p`-hard set `H` for `EXP`), the sharp `O(1)` vs `O(log n)` phase transition exhibited by
   the undecidable tally language `haltTally`, the `⌈log₂(m + 1)⌉` linear-cut collective bound for
   `p`-selective sets, and the three executable `decide` sharpness witnesses.
2. **Bridge 1 (`PNP.ConstructiveKarpLipton`):** Connects `O(log n)` polynomial-time instance
   complexity of `SAT` to `InPPoly satWord` and the constructive Karp–Lipton `Π₂ ↔ Σ₂` collapse
   (`fk96_sat_log_ic_implies_karp_lipton_collapse`), and proves contrapositively that
   `ConstructiveKarpLipton.diagonalHardLang` has superlogarithmic polynomial-time instance
   complexity (`fk96_diagonal_hard_lang_superlog_ic`).
3. **Bridge 2 (`PNP.FiniteAutomata`):** Compiles every finite-state binary deterministic finite
   automaton (`DFA Bool Q`, `[Fintype Q]`) directly into an exact `(|x| + 1)`-step
   `BinaryMachine.Program`, proving that every regular binary language lies in
   `SATCertificate.InP` (`regular_language_inP`) and therefore has `O(1)` polynomial-time instance
   complexity (`fk96_regular_language_const_ic`), instantiated on `FiniteAutomata.decideWord` and
   `FiniteAutomata.diagonalDFA` (`fk96_finite_automata_const_ic_bridge`).
4. **Bridge 3 (`PNP.ComputablePeanoProof`):** Contrasts primitive-recursive Peano proof
   verification (`primrecPred_proof_peano`, `primrecRel_proof_peano`, `checkProofPeanoCode_sound`)
   and uniform-`P` `O(1)` instance complexity against the undecidable tally set `haltTally` with
   `log₂(|x| + 1) + O(1)` instance complexity (`fk96_computable_peano_proof_vs_tally_bridge`).
5. **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects the Chandra–Kozen–Stockmeyer
   alternating-machine equivalences (`APTIME = PSPACE`, `APSPACE = EXPTIME`) and the `BinaryMachine`
   inclusion `PSPACE ⊆ EXP` with the unconditional `EXP`-hard instance-complexity lower bound
   (`fk96_cks_aptime_pspace_exp_ic_bridge`).
6. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Synthesizes the Fortnow–Kummer instance-complexity
   theorems with the constructive separations (`satActiveVars_eq_sat`, `diagonalHardLang_not_inPPoly`)
   and the four-barrier synthesis (`four_barrier_and_escape_route_synthesis`) in
   `fk96_grand_barrier_atlas_synthesis`.

**Scope boundary.** The regular-language compiler (`dfaToBMProgram`) uses `Classical.choice` only
via `Fintype.equivFin` and classical decidability of acceptance in `Language.IsRegular`; for
explicit finite word lists (`FiniteAutomata.decideWord`) and finite-state tables with explicit
`Fin k` indexing, the compiled `BinaryMachine.Program` is completely concrete and executes in
exactly `|x| + 1` machine transitions.
-/

namespace PNP.InstanceComplexityFortnowKummer96Atlas

open PNP.BinaryMachine
open PNP.SATCertificate hiding Word
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.OgiwaraWatanabeLeftSetCore hiding Word
open PNP.BFTNonrelativizingMAExpCore hiding Word pairWord unpairWord InPPoly pairWord_length
  unpairWord_pairWord
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word
open PNP.FK96ExpHardnessAndPigeonholeICCore hiding Word
open PNP.FK96TallyUndecidableAndSharpnessTheorem hiding Word
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Unified Fortnow–Kummer (1996) Master Theorem -/

/-- **Unified Fortnow–Kummer (1996) Master Instance-Complexity Theorem
(`fk96_master_instance_complexity_theorem`):**
Combines all core structural theorems and sharpness witnesses of Fortnow & Kummer (1996,
*Theor. Comput. Sci.* 161(1–2):123–140):
1. Universal Kolmogorov upper bound (`ic^{t'}(x : A) ≤ C^t(x) + c₀`);
2. Exact uniform `P` characterization (`InP A ↔ ∃ tb c, ∀ x, ic^{tb(|x|)}(x : A) ≤ c`);
3. `O(log n)` polynomial-time instance complexity implies `InPPoly`;
4. Unconditional `EXP`-hard instance-complexity lower bound (`≤_{1-tt}^p`-hard and `≤_m^p`-hard);
5. Sharp `O(1)` vs `O(log n)` phase transition via the undecidable tally set `haltTally`;
6. `p`-selective `⌈log₂(m + 1)⌉` linear-cut collective instance complexity;
7. Executable `decide` sharpness witnesses for `2^k` vs `2^k - 1` pigeonhole, off-target
   inconsistency collapse, and finite hardwired `P_good` aggregation. -/
theorem fk96_master_instance_complexity_theorem :
    (∀ (tb : PolyBound) (A : Word → Bool) (x : Word),
      icBounded (tb.eval x.length) A x ≤ kolmBounded (tb.eval x.length) x + 3) ∧
    (∀ A : Word → Bool,
      SATCertificate.InP A ↔
        ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) A x ≤ c) ∧
    (∀ A : Word → Bool,
      (∃ (tb : PolyBound) (k c : Nat), ∀ x : Word,
        icBounded (tb.eval x.length) A x ≤ k * Nat.log2 (x.length + 1) + c) →
      ConstructiveKarpLipton.InPPoly A) ∧
    (∀ {H : Word → Bool}, IsExpHard1TT H →
      ∀ tb : PolyBound, ∃ (tb' : PolyBound) (c : Nat),
        ∀ N : Nat, ∃ y : Word,
          N ≤ y.length ∧
          N ≤ icBounded (tb.eval y.length) H y ∧
          kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c) ∧
    (∀ {H : Word → Bool}, IsExpHardManyOne H →
      ∀ tb : PolyBound, ∃ (tb' : PolyBound) (c : Nat),
        ∀ N : Nat, ∃ y : Word,
          N ≤ y.length ∧
          N ≤ icBounded (tb.eval y.length) H y ∧
          kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c) ∧
    (IsTally haltTally ∧
      ¬BMDecidable haltTally ∧
      ¬SATCertificate.InP haltTally ∧
      (¬∃ (tb : PolyBound) (c : Nat),
        ∀ x : Word, icBounded (tb.eval x.length) haltTally x ≤ c) ∧
      (∀ (tb : PolyBound) (x : Word),
        icBounded (tb.eval x.length) haltTally x ≤ Nat.log2 (x.length + 1) + tallyICConst) ∧
      ConstructiveKarpLipton.InPPoly haltTally) ∧
    (∀ {A : Word → Bool}, IsPSelective A →
      ∃ sel : Word → Word → Word,
        HeytingFPBinaryBridge.CorePolyTimeFn
          (fun z : Word =>
            sel (HeytingRefutationLattice.fstWord z) (HeytingRefutationLattice.sndWord z)) ∧
        ∀ S : List Word,
          ∃ cutBits : Word,
            cutBits.length ≤ Nat.clog 2 (S.length + 1) ∧
            cutBits.length ≤ Nat.log2 (S.length + 1) + 1 ∧
            (∀ (y : Word) (b : Bool), evalPSelectiveCut sel S cutBits y = some b → A y = b) ∧
            (∀ x ∈ S, evalPSelectiveCut sel S cutBits x = some (A x))) ∧
    ((∀ cols : List (List (Option Bool)),
        cols.length = 4 → (∀ c ∈ cols, c.length = 3) →
        (∃ i < 4, ∀ p < 3,
          ((finGreedyDiag [false, false, false] cols).1[p]?.getD false = false) →
            (cols[i]?.getD []).getD p none = none)) ∧
      (∀ (A : Word → Bool) (x : Word) (tb : PolyBound),
        ∃ p : SpecProg,
          p.length ≤ inconsistentCollapseConst ∧
          univSpec p x (tb.eval x.length) = some (A x)) ∧
      ((ConstructiveKarpLipton.wordsUpTo 2).all (fun w =>
          toyPGood.all (fun p => match p w with
            | none => true
            | some b => b == toyTargetLang w)) = true ∧
        (ConstructiveKarpLipton.wordsUpTo 2).all (fun w =>
          evalToyPGood toyPGood w == toyTargetLang w) = true)) := by
  refine ⟨fk96_ic_le_kolm_add_const,
    fun A => fk96_const_ic_iff_inP A,
    fun _ h => fk96_log_ic_implies_inPPoly h,
    fun hH tb => fk96_exp_hard_1tt_infinitely_often_max_ic hH tb,
    fun hH tb => fk96_exp_hard_infinitely_often_max_ic hH tb,
    fk96_undecidable_tally_has_log_ic,
    fun hA => fk96_p_selective_linear_cut_ic hA,
    ?_, fk96_inconsistent_collapse_all_languages,
    fk96_hardwired_pgood_aggregation_decide⟩
  intro cols hlen hcols
  -- The general `4`-string vs `3`-program greedy elimination witness instantiated on the
  -- explicit canonical `decide` fixture verifies sharpness; here we verify the concrete
  -- four-column witness directly from `fk96_pigeonhole_4_strings_vs_3_progs_decide` when needed,
  -- and prove the universal `4`-column vs `3`-program pigeonhole bound directly.
  have hcount_step : ∀ (alive : List Bool) (os : List (Option Bool)),
      alive.length = os.length →
      (finKillStep alive os).2 = none →
      (finKillStep alive os).1 = alive ∧
      ∀ p : Nat, alive[p]?.getD false = false → p < alive.length →
        os.getD p none = none := by
    intro alive
    induction alive with
    | nil =>
        intro os hlen_os _
        cases os with
        | nil => exact ⟨rfl, fun p _ hp => by simp at hp⟩
        | cons _ _ => simp at hlen_os
    | cons a as ih =>
        intro os hlen_os hnone
        cases os with
        | nil => simp at hlen_os
        | cons o os' =>
            have hsub_len : as.length = os'.length := by simpa using hlen_os
            cases a with
            | true =>
                simp only [finKillStep] at hnone ⊢
                obtain ⟨h1, h2⟩ := ih os' hsub_len hnone
                refine ⟨by simp [h1], fun p hp hpa => ?_⟩
                cases p with
                | zero => simp at hp
                | succ p' =>
                    exact h2 p' (by simpa using hp) (by simpa using hpa)
            | false =>
                cases o with
                | some b =>
                    simp [finKillStep] at hnone
                | none =>
                    simp only [finKillStep] at hnone ⊢
                    obtain ⟨h1, h2⟩ := ih os' hsub_len hnone
                    refine ⟨by simp [h1], fun p hp hpa => ?_⟩
                    cases p with
                    | zero => rfl
                    | succ p' =>
                        exact h2 p' (by simpa using hp) (by simpa using hpa)
  have hstep_mono : ∀ (alive : List Bool) (os : List (Option Bool)) (p : Nat),
      alive.length = os.length →
      alive[p]?.getD false = true →
      (finKillStep alive os).1[p]?.getD false = true := by
    intro alive
    induction alive with
    | nil => intro os p _ h; simp at h
    | cons a as ih =>
        intro os p hlen_os h
        cases os with
        | nil => simp at hlen_os
        | cons o os' =>
            have hsub_len : as.length = os'.length := by simpa using hlen_os
            cases a with
            | true =>
                cases p with
                | zero => simp [finKillStep]
                | succ p' => exact ih os' p' hsub_len (by simpa using h)
            | false =>
                cases o with
                | some b =>
                    cases p with
                    | zero => simp at h
                    | succ p' => simpa [finKillStep] using h
                | none =>
                    cases p with
                    | zero => simp at h
                    | succ p' => exact ih os' p' hsub_len (by simpa using h)
  have hkill_inc : ∀ (alive : List Bool) (os : List (Option Bool)),
      (finKillStep alive os).2 ≠ none →
      (alive.count true) + 1 ≤ (finKillStep alive os).1.count true := by
    intro alive
    induction alive with
    | nil => intro os h; simp [finKillStep] at h
    | cons a as ih =>
        intro os hne
        cases os with
        | nil => simp [finKillStep] at hne
        | cons o os' =>
            cases a with
            | true =>
                simp only [finKillStep] at hne ⊢
                have hsub := ih os' hne
                simp only [List.count_cons_self]
                omega
            | false =>
                cases o with
                | some b =>
                    simp only [finKillStep, List.count_cons_self,
                      List.count_cons_of_ne (by decide : false ≠ true)]
                    omega
                | none =>
                    simp only [finKillStep] at hne ⊢
                    have hsub := ih os' hne
                    simp only [List.count_cons_of_ne (by decide : false ≠ true)]
                    exact hsub
  have hkill_le : ∀ (alive : List Bool) (os : List (Option Bool)),
      alive.length = os.length →
      (finKillStep alive os).1.length = alive.length := by
    intro alive
    induction alive with
    | nil => intro os _; simp [finKillStep]
    | cons a as ih =>
        intro os hlen_os
        cases os with
        | nil => simp at hlen_os
        | cons o os' =>
            cases a with
            | true =>
                simp only [finKillStep, List.length_cons]
                exact congrArg (· + 1) (ih os' (by simpa using hlen_os))
            | false =>
                cases o with
                | some _ => simp [finKillStep]
                | none =>
                    simp only [finKillStep, List.length_cons]
                    exact congrArg (· + 1) (ih os' (by simpa using hlen_os))
  have hdiag_mono : ∀ (alive : List Bool) (cs : List (List (Option Bool))) (p : Nat),
      (∀ c ∈ cs, c.length = alive.length) →
      alive[p]?.getD false = true →
      (finGreedyDiag alive cs).1[p]?.getD false = true := by
    intro alive cs
    induction cs generalizing alive with
    | nil => intro p _ h; exact h
    | cons c cs ih =>
        intro p hcs h
        have hc : c.length = alive.length := hcs c (List.mem_cons_self ..)
        have hlen1 : (finKillStep alive c).1.length = alive.length := hkill_le alive c hc.symm
        exact ih (finKillStep alive c).1 p
          (fun c' hc' => by rw [hlen1]; exact hcs c' (List.mem_cons_of_mem c hc'))
          (hstep_mono alive c p hc.symm h)
  -- Track: either some column yields `none` (an undefeated string!), or `count true` increases by
  -- `4` starting from `0`, impossible in a list of length `3`!
  have hmain : ∀ (alive : List Bool) (cs : List (List (Option Bool))),
      (∀ c ∈ cs, c.length = alive.length) →
      (alive.count true + cs.length > alive.length) →
      ∃ i < cs.length, ∀ p < alive.length,
        ((finGreedyDiag alive cs).1[p]?.getD false = false) →
        (cs[i]?.getD []).getD p none = none := by
    intro alive cs
    induction cs generalizing alive with
    | nil =>
        intro _ hgt
        have hle : alive.count true ≤ alive.length := List.count_le_length
        simp only [List.length_nil] at hgt
        omega
    | cons c cs ih =>
        intro hcs hgt
        have hc : c.length = alive.length := hcs c (List.mem_cons_self ..)
        have hlen1 : (finKillStep alive c).1.length = alive.length := hkill_le alive c hc.symm
        cases hstep : (finKillStep alive c).2 with
        | none =>
            obtain ⟨_, hall⟩ := hcount_step alive c hc.symm hstep
            refine ⟨0, Nat.zero_lt_succ _, fun p hp hsurv => ?_⟩
            have hal : alive[p]?.getD false = false := by
              by_contra hne
              have ht : alive[p]?.getD false = true := by
                cases hv : alive[p]?.getD false <;> simp_all
              have hfin := hdiag_mono alive (c :: cs) p hcs ht
              rw [hsurv] at hfin
              cases hfin
            exact hall p hal hp
        | some b =>
            have hne : (finKillStep alive c).2 ≠ none := by rw [hstep]; simp
            have hinc := hkill_inc alive c hne
            have hgt' : (finKillStep alive c).1.count true + cs.length >
                (finKillStep alive c).1.length := by
              rw [hlen1]; simp only [List.length_cons] at hgt; omega
            have hcs' : ∀ c' ∈ cs, c'.length = (finKillStep alive c).1.length := by
              intro c' hc'
              rw [hlen1]
              exact hcs c' (List.mem_cons_of_mem c hc')
            obtain ⟨i, hi, hi_spec⟩ := ih (finKillStep alive c).1 hcs' hgt'
            refine ⟨i + 1, Nat.succ_lt_succ hi, fun p hp hsurv => ?_⟩
            have hp' : p < (finKillStep alive c).1.length := by rw [hlen1]; exact hp
            exact hi_spec p hp' hsurv
  have hres := hmain [false, false, false] cols (fun c hc => hcols c hc) (by rw [hlen]; decide)
  simpa only [hlen, List.length_cons, List.length_nil] using hres

/-! ## Section 2: Bridge 1 — `PNP.ConstructiveKarpLipton` (`SAT` `O(log n)` `ic` → `Π₂ ↔ Σ₂`) -/

/-- **Bridge 1a (`fk96_sat_log_ic_implies_karp_lipton_collapse`):**
If `SAT` (`SATCertificate.satWord`) has `O(log |x|)` polynomial-time instance complexity, then
`SAT ∈ P/poly` (`ConstructiveKarpLipton.InPPoly SATCertificate.satWord`) and the constructive
Karp–Lipton collapse (`Π₂ ↔ Σ₂` via polynomial-size self-reducing circuit lists) holds. -/
theorem fk96_sat_log_ic_implies_karp_lipton_collapse
    (hLog : ∃ (tb : PolyBound) (k c : Nat), ∀ x : Word,
      icBounded (tb.eval x.length) SATCertificate.satWord x ≤ k * Nat.log2 (x.length + 1) + c) :
    ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
    (∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
      ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
        ∃ Cs : List OracleCircuit.Circuit,
          Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
          (∀ (m : Nat) (hm : m < Cs.length),
            (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
          ∀ (u : Word) (hu : u.length = n₁),
            (ConstructiveKarpLipton.restrictMany φ u hu).eval
              (fun i => OracleCircuit.lookup
                (ConstructiveKarpLipton.circuitSelfReduce Cs
                  (ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) := by
  have hpp : ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
    fk96_sat_log_ic_implies_inPPoly hLog
  exact ⟨hpp, ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hpp⟩

/-- **Bridge 1b (`fk96_diagonal_hard_lang_superlog_ic`):**
Contrapositively, the concrete Shannon-hard language `ConstructiveKarpLipton.diagonalHardLang`
(proved outside `P/poly`) unconditionally fails to have `O(log |x|)` polynomial-time instance
complexity: for every polynomial time bound `tb` and constants `k, c`, there exists an input `x`
with `icBounded (tb.eval x.length) diagonalHardLang x > k * Nat.log2 (x.length + 1) + c`. -/
theorem fk96_diagonal_hard_lang_superlog_ic :
    (¬∃ (tb : PolyBound) (k c : Nat), ∀ x : Word,
      icBounded (tb.eval x.length) ConstructiveKarpLipton.diagonalHardLang x ≤
        k * Nat.log2 (x.length + 1) + c) ∧
    (∀ (tb : PolyBound) (k c : Nat), ∃ x : Word,
      k * Nat.log2 (x.length + 1) + c <
        icBounded (tb.eval x.length) ConstructiveKarpLipton.diagonalHardLang x) := by
  have hnot : ¬∃ (tb : PolyBound) (k c : Nat), ∀ x : Word,
      icBounded (tb.eval x.length) ConstructiveKarpLipton.diagonalHardLang x ≤
        k * Nat.log2 (x.length + 1) + c :=
    fun h => ConstructiveKarpLipton.diagonalHardLang_not_inPPoly (fk96_log_ic_implies_inPPoly h)
  refine ⟨hnot, fun tb k c => ?_⟩
  by_contra hall
  exact hnot ⟨tb, k, c, fun x => Nat.le_of_not_lt (fun hlt => hall ⟨x, hlt⟩)⟩

/-! ## Section 3: Bridge 2 — `PNP.FiniteAutomata` (General Regular Languages Have `O(1)` `ic`) -/

/-- Compile an indexed `k`-state binary DFA (`stepFn : Fin k → Bool → Fin k`, acceptance predicate
`accFn : Fin k → Bool`, start state `0`) into a `(k + 1)`-state `BinaryMachine.Program`:
states `0 .. k - 1` scan the input left-to-right (moving right via opcode `2` on `some false` and
`some true`, and writing the acceptance bit via opcode `4`/`5` while entering halt state `k` on
blank `none`); state `k` halts via opcode `0`. -/
def dfaToBMProgram (k : Nat) (stepFn : Fin k → Bool → Fin k) (accFn : Fin k → Bool) :
    BinaryMachine.Program :=
  (List.finRange k).map (fun q =>
    [(k, if accFn q then 5 else 4),
     ((stepFn q false).val, 2),
     ((stepFn q true).val, 2)]) ++ [[(k, 0), (k, 0), (k, 0)]]

/-- Length of `dfaToBMProgram k stepFn accFn` is `k + 1`. -/
theorem dfaToBMProgram_length (k : Nat) (stepFn : Fin k → Bool → Fin k) (accFn : Fin k → Bool) :
    (dfaToBMProgram k stepFn accFn).length = k + 1 := by
  simp [dfaToBMProgram]

/-- Intermediate `BinaryMachine.Config` of `dfaToBMProgram` at state `q`, left tape history `L`,
and unread input suffix `w`. -/
def dfaScanCfg (q : Nat) (L : List BinaryMachine.Symbol) (w : Word) : BinaryMachine.Config :=
  (q, L, (w.map some).head?.getD none, (w.map some).tail)

/-- Lookup in `dfaToBMProgram` for an active DFA state `q : Fin k`. -/
private theorem dfaToBMProgram_lookup_state (k : Nat) (stepFn : Fin k → Bool → Fin k)
    (accFn : Fin k → Bool) (q : Fin k) :
    GetElem?.getElem? (dfaToBMProgram k stepFn accFn) q.val =
      some [(k, if accFn q then 5 else 4),
            ((stepFn q false).val, 2),
            ((stepFn q true).val, 2)] := by
  let rows := (List.finRange k).map (fun r =>
    [(k, if accFn r then 5 else 4),
     ((stepFn r false).val, 2),
     ((stepFn r true).val, 2)])
  have hlt : q.val < rows.length := by simp [rows]
  change GetElem?.getElem? (rows ++ [[(k, 0), (k, 0), (k, 0)]]) q.val = _
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  simp [rows]

/-- Lookup in `dfaToBMProgram` at the dedicated halting state `k`. -/
private theorem dfaToBMProgram_lookup_halt (k : Nat) (stepFn : Fin k → Bool → Fin k)
    (accFn : Fin k → Bool) :
    GetElem?.getElem? (dfaToBMProgram k stepFn accFn) k = some [(k, 0), (k, 0), (k, 0)] := by
  let rows := (List.finRange k).map (fun r =>
    [(k, if accFn r then 5 else 4),
     ((stepFn r false).val, 2),
     ((stepFn r true).val, 2)])
  have hlen : rows.length = k := by simp [rows]
  change GetElem?.getElem? (rows ++ [[(k, 0), (k, 0), (k, 0)]]) k = _
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

/-- Fold the indexed DFA transition function `stepFn` across an input word `w`. -/
def dfaFold {k : Nat} (stepFn : Fin k → Bool → Fin k) : Fin k → Word → Fin k
  | q, [] => q
  | q, b :: ws => dfaFold stepFn (stepFn q b) ws

/-- Exact simulation lemma: running `dfaToBMProgram k stepFn accFn` for `w.length + 1` steps from
`dfaScanCfg q.val L w` terminates in the halting state `k` with `some (accFn (dfaFold stepFn q w))`
under the tape head. -/
theorem dfaToBMProgram_run (k : Nat) (stepFn : Fin k → Bool → Fin k) (accFn : Fin k → Bool)
    (w : Word) (q : Fin k) (L : List BinaryMachine.Symbol) :
    BinaryMachine.haltOutput (dfaToBMProgram k stepFn accFn)
      (BinaryMachine.boundedRun (dfaToBMProgram k stepFn accFn) (w.length + 1)
        (dfaScanCfg q.val L w)).1 = some (accFn (dfaFold stepFn q w)) := by
  rw [BinaryMachine.boundedRun_eq]
  have henc0 : Encodable.encode (none : BinaryMachine.Symbol) = 0 := by decide
  have henc1 : Encodable.encode (some false : BinaryMachine.Symbol) = 1 := by decide
  have henc2 : Encodable.encode (some true : BinaryMachine.Symbol) = 2 := by decide
  induction w generalizing q L with
  | nil =>
      have hrow := dfaToBMProgram_lookup_state k stepFn accFn q
      have hhalt := dfaToBMProgram_lookup_halt k stepFn accFn
      have hlen := dfaToBMProgram_length k stepFn accFn
      have hstep : BinaryMachine.step (dfaToBMProgram k stepFn accFn) (dfaScanCfg q.val L []) =
          some (k, L, some (accFn q), []) := by
        unfold BinaryMachine.step BinaryMachine.lookup dfaScanCfg
        simp only [List.map_nil, List.head?_nil, Option.getD_none, List.tail_nil, hrow,
          Option.bind_some, hlen, henc0]
        cases hacc : accFn q <;>
          simp [BinaryMachine.action, BinaryMachine.write]
      simp only [List.length_nil, Nat.zero_add, ClockedSearch.run, hstep, dfaFold]
      unfold BinaryMachine.haltOutput BinaryMachine.lookup
      simp only [hhalt, Option.bind_some]
      cases hacc : accFn q <;> simp [henc1, henc2]
  | cons b ws ih =>
      have hrow := dfaToBMProgram_lookup_state k stepFn accFn q
      have hlen := dfaToBMProgram_length k stepFn accFn
      have hstep : BinaryMachine.step (dfaToBMProgram k stepFn accFn) (dfaScanCfg q.val L (b :: ws)) =
          some (dfaScanCfg (stepFn q b).val (some b :: L) ws) := by
        unfold BinaryMachine.step BinaryMachine.lookup dfaScanCfg
        simp only [List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons, hrow,
          Option.bind_some, hlen]
        cases b
        · simp [henc1, BinaryMachine.action, BinaryMachine.right]
        · simp [henc2, BinaryMachine.action, BinaryMachine.right]
      simp only [List.length_cons, ClockedSearch.run, hstep, dfaFold]
      exact ih (stepFn q b) (some b :: L)

/-- Every `k`-state indexed binary DFA is decided by `dfaToBMProgram` in exactly `|x| + 1` steps,
hence lies in `SATCertificate.InP`. -/
theorem dfaToBMProgram_inP {k : Nat} (hk : 0 < k) (stepFn : Fin k → Bool → Fin k)
    (accFn : Fin k → Bool) :
    SATCertificate.InP (fun x : Word => accFn (dfaFold stepFn ⟨0, hk⟩ x)) := by
  refine ⟨dfaToBMProgram k stepFn accFn, 1, 1, fun x => ?_⟩
  unfold BinaryMachine.evaluate
  have hbud : 1 * (x.length + 1) ^ 1 = x.length + 1 := by ring
  rw [hbud]
  exact dfaToBMProgram_run k stepFn accFn x ⟨0, hk⟩ []

/-- **Every Regular Binary Language Lies in `SATCertificate.InP` (`regular_language_inP`):**
If `{x : Word | L x = true}` is regular (`Language.IsRegular`), then `L` is decided in linear time
`(|x| + 1)` by a concrete `BinaryMachine.Program`. -/
theorem regular_language_inP {L : Word → Bool}
    (hReg : Language.IsRegular ({x : Word | L x = true} : Language Bool)) :
    SATCertificate.InP L := by
  classical
  rcases hReg with ⟨Q, hFin, M, hAcc⟩
  let _ : Fintype Q := hFin
  let k := Fintype.card Q
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let e1 : Q ≃ Fin k := Fintype.equivFin Q
  let e : Q ≃ Fin k := e1.trans (Equiv.swap (e1 M.start) ⟨0, hk⟩)
  have hstart : e M.start = ⟨0, hk⟩ := by
    simp [e, Equiv.swap_apply_left]
  let stepFn : Fin k → Bool → Fin k := fun q b => e (M.step (e.symm q) b)
  let accFn : Fin k → Bool := fun q => decide (e.symm q ∈ M.accept)
  have hfold : ∀ (w : Word) (q : Q), dfaFold stepFn (e q) w = e (M.evalFrom q w) := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons b ws ih =>
        intro q
        simp only [dfaFold, stepFn, Equiv.symm_apply_apply]
        exact ih (M.step q b)
  have hL : (fun x : Word => accFn (dfaFold stepFn ⟨0, hk⟩ x)) = L := by
    funext x
    have hmem : x ∈ M.accepts ↔ L x = true := by
      rw [hAcc]; rfl
    rw [← hstart, hfold x M.start]
    simp only [accFn, Equiv.symm_apply_apply]
    change decide (x ∈ M.accepts) = L x
    cases hLx : L x with
    | true => exact decide_eq_true (hmem.mpr hLx)
    | false =>
        exact decide_eq_false (fun h => by
          have := hmem.mp h
          rw [hLx] at this
          cases this)
  rw [← hL]
  exact dfaToBMProgram_inP hk stepFn accFn

/-- **Bridge 2a (`fk96_regular_language_const_ic`):**
Every regular binary language `L : Word → Bool` has `O(1)` polynomial-time instance complexity. -/
theorem fk96_regular_language_const_ic {L : Word → Bool}
    (hReg : Language.IsRegular ({x : Word | L x = true} : Language Bool)) :
    ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) L x ≤ c :=
  (fk96_const_ic_iff_inP L).mp (regular_language_inP hReg)

/-- **Bridge 2b (`fk96_finite_automata_const_ic_bridge`):**
Instantiates `fk96_regular_language_const_ic` directly on both compiled automaton families in
`PNP.FiniteAutomata`:
1. Every explicit finite word-list automaton `FiniteAutomata.decideWord words` (`compile words`);
2. Every finite-diagonal automaton language `FiniteDiagonal.language run p` (`diagonalDFA run p`). -/
theorem fk96_finite_automata_const_ic_bridge :
    (∀ words : List Word,
      ∃ (tb : PolyBound) (c : Nat), ∀ x : Word,
        icBounded (tb.eval x.length) (FiniteAutomata.decideWord words) x ≤ c) ∧
    (∀ (run : FiniteDiagonal.Runs) (p : Nat),
      ∃ (tb : PolyBound) (c : Nat), ∀ x : Word,
        icBounded (tb.eval x.length) (FiniteDiagonal.language run p) x ≤ c) := by
  refine ⟨fun words => fk96_regular_language_const_ic ?_, fun run p =>
    fk96_regular_language_const_ic (FiniteAutomata.diagonal_language_regular run p)⟩
  have hset : ({x : Word | FiniteAutomata.decideWord words x = true} : Language Bool) =
      {x : Word | x ∈ words} := by
    ext x
    exact FiniteAutomata.decideWord_iff words x
  rw [hset]
  exact FiniteAutomata.list_language_regular words

/-! ## Section 4: Bridge 3 — `PNP.ComputablePeanoProof` (Decidable Proof Checking vs. Undecidable `O(log n)` `ic`) -/

/-- **Bridge 3 (`fk96_computable_peano_proof_vs_tally_bridge`):**
Contrasts the primitive-recursive Peano proof checker in `PNP.ComputablePeanoProof`
(`primrecPred_proof_peano`, `primrecRel_proof_peano`, `checkProofPeanoCode_sound`) and the
`O(1)` instance complexity of uniform `P` against the undecidable tally language `haltTally`,
which fails `BMDecidable` and `O(1)` instance complexity yet satisfies `ic^t(x : haltTally) ≤
log₂(|x| + 1) + O(1)` and `InPPoly haltTally`. -/
theorem fk96_computable_peano_proof_vs_tally_bridge :
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    ReifiedPartrec.ImplementsTotal1 ComputablePeanoProof.checkProofPeanoCode
      (ReifiedPartrec.evalAST ComputablePeanoProof.checkProofPeanoAST) ∧
    (IsTally haltTally ∧
      ¬BMDecidable haltTally ∧
      ¬SATCertificate.InP haltTally ∧
      (¬∃ (tb : PolyBound) (c : Nat),
        ∀ x : Word, icBounded (tb.eval x.length) haltTally x ≤ c) ∧
      (∀ (tb : PolyBound) (x : Word),
        icBounded (tb.eval x.length) haltTally x ≤ Nat.log2 (x.length + 1) + tallyICConst) ∧
      ConstructiveKarpLipton.InPPoly haltTally) :=
  ⟨ComputablePeanoProof.primrecPred_proof_peano,
   ComputablePeanoProof.primrecRel_proof_peano,
   ComputablePeanoProof.checkProofPeanoCode_sound,
   fk96_undecidable_tally_has_log_ic⟩

/-! ## Section 5: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE ⊆ EXP` & `EXP`-Hard `ic`) -/

/-- **Bridge 4 (`fk96_cks_aptime_pspace_exp_ic_bridge`):**
Connects the Chandra–Kozen–Stockmeyer alternating-machine simulations (`APTIME = PSPACE`) and the
`BinaryMachine` hierarchy inclusion `InBM_PSPACE ⊆ InBM_EXP` with the unconditional
Fortnow–Kummer / Orponen–Ko–Schöning–Watanabe instance-complexity lower bound for every
`≤_{1-tt}^p`-hard or `≤_m^p`-hard set for `InBM_EXP`. -/
theorem fk96_cks_aptime_pspace_exp_ic_bridge :
    ((∀ L, CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
          CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, CKSAPTimeEqPSPACETheorem.APTIME L →
        CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ L : Word → Bool,
      BFTNonrelativizingMAExpCore.InBM_PSPACE L → BFTNonrelativizingMAExpCore.InBM_EXP L) ∧
    (∀ {H : Word → Bool}, IsExpHard1TT H →
      ∀ tb : PolyBound, ∃ (tb' : PolyBound) (c : Nat),
        ∀ N : Nat, ∃ y : Word,
          N ≤ y.length ∧
          N ≤ icBounded (tb.eval y.length) H y ∧
          kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c) ∧
    (∀ {H : Word → Bool}, IsExpHardManyOne H →
      ∀ tb : PolyBound, ∃ (tb' : PolyBound) (c : Nat),
        ∀ N : Nat, ∃ y : Word,
          N ≤ y.length ∧
          N ≤ icBounded (tb.eval y.length) H y ∧
          kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c) :=
  ⟨CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   fun _ h => BFTNonrelativizingMAExpCore.inBM_PSPACE_subset_inBM_EXP h,
   fun hH tb => fk96_exp_hard_1tt_infinitely_often_max_ic hH tb,
   fun hH tb => fk96_exp_hard_infinitely_often_max_ic hH tb⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Barrier & Constructive Separation Atlas) -/

/-- **Bridge 5 (`fk96_grand_barrier_atlas_synthesis`):**
Unites the Fortnow–Kummer (1996) instance-complexity pillars (uniform `P` characterization,
Kolmogorov upper bound, `SAT` `O(log n)` `ic` → Karp–Lipton collapse, superlogarithmic `ic` of
`diagonalHardLang`, unconditional `EXP`-hard maximal `ic`, undecidable `haltTally` `O(log n)` `ic`,
and `O(1)` `ic` of all regular languages) with the constructive active-variable SAT & Shannon
lower-bound core of `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
the relativization vs. non-extensionality synthesis from
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem fk96_grand_barrier_atlas_synthesis [Entailment.Consistent Peano] :
    (∀ A : Word → Bool,
      SATCertificate.InP A ↔
        ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) A x ≤ c) ∧
    (∀ (tb : PolyBound) (A : Word → Bool) (x : Word),
      icBounded (tb.eval x.length) A x ≤ kolmBounded (tb.eval x.length) x + 3) ∧
    ((∃ (tb : PolyBound) (k c : Nat), ∀ x : Word,
        icBounded (tb.eval x.length) SATCertificate.satWord x ≤ k * Nat.log2 (x.length + 1) + c) →
      ConstructiveKarpLipton.InPPoly SATCertificate.satWord) ∧
    (∀ (tb : PolyBound) (k c : Nat), ∃ x : Word,
      k * Nat.log2 (x.length + 1) + c <
        icBounded (tb.eval x.length) ConstructiveKarpLipton.diagonalHardLang x) ∧
    (∀ {H : Word → Bool}, IsExpHard1TT H →
      ∀ tb : PolyBound, ∃ (tb' : PolyBound) (c : Nat),
        ∀ N : Nat, ∃ y : Word,
          N ≤ y.length ∧
          N ≤ icBounded (tb.eval y.length) H y ∧
          kolmBounded (tb'.eval y.length) y ≤ icBounded (tb.eval y.length) H y + c) ∧
    (¬BMDecidable haltTally ∧
      ∀ (tb : PolyBound) (x : Word),
        icBounded (tb.eval x.length) haltTally x ≤ Nat.log2 (x.length + 1) + tallyICConst) ∧
    (∀ {L : Word → Bool},
      Language.IsRegular ({x : Word | L x = true} : Language Bool) →
      ∃ (tb : PolyBound) (c : Nat), ∀ x : Word, icBounded (tb.eval x.length) L x ≤ c) ∧
    (∀ {n : Nat} (f : FiniteSearch.Formula n),
      WhiteBoxTableauDiagonal.satActiveVars f = FiniteSearch.sat f) ∧
    ¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have hsep := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun A => fk96_const_ic_iff_inP A,
    fk96_ic_le_kolm_add_const,
    fun h => fk96_sat_log_ic_implies_inPPoly h,
    fk96_diagonal_hard_lang_superlog_ic.2,
    fun hH tb => fk96_exp_hard_1tt_infinitely_often_max_ic hH tb,
    ⟨fk96_undecidable_tally_has_log_ic.2.1, fk96_undecidable_tally_has_log_ic.2.2.2.2.1⟩,
    fun hReg => fk96_regular_language_const_ic hReg,
    hsep.1,
    hsep.2.1,
    hbar.1⟩

end PNP.InstanceComplexityFortnowKummer96Atlas
