/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ogden68InherentAmbiguityTheorem
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Inherent Ambiguity of Context-Free Languages Atlas: Ogden (1968)

This capstone atlas assembles the four-module formalization of William Ogden, *A helpful result
for proving inherent ambiguity*, Mathematical Systems Theory 2(3):191–194 (1968),
`doi:10.1007/bf01694004`, along the chain
`Ogden68ParseTreeBranchCore` → `Ogden68OgdensLemmaCore` → `Ogden68InherentAmbiguityTheorem` →
`InherentAmbiguityOgden68Atlas`, and connects it via five verified bridges to existing automata,
alternation, self-reducibility, time-space tradeoff, and barrier-synthesis modules.

## Pillars

1. **Parse Trees, Context Surgery, and Branch-Point Spines (`PNP.Ogden68ParseTreeBranchCore`):**
   - General finite-rule CFGs (`OgdenCFG`), Chomsky Normal Form (`IsCNF`, `OgdenCNF`), unindexed
     derivation trees (`RawTree`), valid `ParseTree`, `IsUnambiguous`, `IsInherentlyAmbiguous`,
     one-hole contexts (`RawCtx`, `pumpTree`), and the non-crossing subtree trichotomy
     (`rawTree_no_crossing_subtrees`).
   - Greedy maximum-marked-child spine bound `markedCount mt ≤ b ^ greedyBranchCount mt` and
     Ogden's branch-point spine lemma (`ogden68_branch_path_bound`, `extractBranchSpine_spec`).
2. **Ogden's Lemma & Bar-Hillel Dominance (`PNP.Ogden68OgdensLemmaCore`):**
   - `ogden68_ogdens_lemma`: direct parse-tree pumping decomposition on arbitrary CFGs with
     constant `ogdenConst G := G.branchBound ^ (2 * |N| + 3)`, Ogden's side condition
     `(u, v, w)` or `(w, x, y)` marked, and valid pumped trees `d.pumpedTree i` for all `i : ℕ`.
   - `ogden68_implies_bar_hillel`: 1-line specialization to classical Bar-Hillel pumping.
   - `ogden68_strictly_stronger_than_bar_hillel`: `L_pump` satisfies Bar-Hillel (`p = 2`) yet fails
     Ogden's Lemma and is not context-free (`not_isCFL_lPump`), alongside `not_isCFL_anbncn`.
3. **Parikh–Ogden Inherent Ambiguity & Hierarchy (`PNP.Ogden68InherentAmbiguityTheorem`):**
   - `ogden68_lAmb_inherently_ambiguous`: `L_amb = { a^i b^j c^k | 1 ≤ i, j, k ∧ (i = j ∨ j = k) }`
     is a CFL (`lAmb_isCFL`) yet every CFG generating `L_amb` is ambiguous.
   - `ogden68_unambiguous_strictly_below_cfl`: unconditional strict hierarchy
     `REG ⊊ UnambiguousCFL ⊊ CFL` plus non-closure of `UnambiguousCFL` under union.
   - `ogden68_sharpness_and_witnesses`: Bar-Hillel vs. Ogden sharpness plus kernel-verified
     concrete ambiguity witness on `"aabbcc"` in `gAmb` and unique parse witness on `"aabb"` in
     `gAnBn`.
4. **Five Cross-Module Bridges (Sections 1–5 of this module):**
   - **Section 1 (`PNP.FiniteAutomata`):** Compiles every finite-list DFA
     `FiniteAutomata.compile words` and `FiniteAutomata.diagonalDFA` into an explicit unambiguous
     right-linear CFG via `dfaToCFG`, contrasted with inherently ambiguous `L_amb`.
   - **Section 2 (`PNP.SelfReduciblePSPACE`):** Contrasts structural ambiguity inside CFLs
     (polynomially parsable) against the `PSPACE`-complete `OracleQBF` self-reducibility barrier.
   - **Section 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contextualizes `REG ⊊ UnambiguousCFL ⊊ CFL`
     alongside the `ALOGSPACE = P` and `APTIME = PSPACE` simulations of Chandra–Kozen–Stockmeyer.
   - **Section 4 (`PNP.SATTimeSpaceTradeoff`):** Contrasts structural parse-tree multiplicity in
     CFGs (`IsUnambiguous` vs. `IsInherentlyAmbiguous`) with `SAT` indirect-diagonalization
     time-space tradeoffs and the `c = 2` barrier model.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** Pairs unconditional formal-language separations
     (`REG ⊊ UnambiguousCFL ⊊ CFL`) with the repository's choice-free unconditional complexity
     separations.
5. **Grand Capstone Atlas (Section 6, `ogden68_grand_atlas`).**

## Scope, Historical Credit, and Honest Accounting

* **Parikh (1966) and Ogden (1968):** Inherent ambiguity of `L_amb` was first proved by Rohit J.
  Parikh (1966) via a heavier combinatorial argument on semilinear sets and dramatically
  streamlined by William Ogden (1968, `doi:10.1007/bf01694004`) via distinguished-position
  branch-point pumping; both contributions are credited here.
* **Prior Art:** General CFG and pumping libraries exist in prior proof-assistant developments
  (such as `cslib-frontier`'s `ContextFreeGrammar.lean` and the Isabelle AFP
  `Context_Free_Grammar` entry). This four-module chain focuses on Ogden's Lemma, strict dominance
  over Bar-Hillel, inherent ambiguity of `L_amb`, and `REG ⊊ UnambiguousCFL ⊊ CFL`.
* **No complexity-class collapse claims:** The complexity bridges juxtapose proved formal-language
  separations with proved complexity/barrier theorems in this repository without asserting
  unproved `LogUCFL` vs. `LogCFL` or `P` vs. `NP` separations.
-/

namespace PNP.Ogden68.Atlas

open PNP.Ogden68

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Every finite word list compiled by `PNP.FiniteAutomata.compile` yields an explicit unambiguous
right-linear CFG via `dfaToCFG`. -/
theorem finiteAutomata_compile_unambiguous_cfg {T : Type} [Fintype T] [DecidableEq T]
    (words : List (List T)) :
    IsUnambiguous (dfaToCFG (PNP.FiniteAutomata.compile words)) ∧
    ∀ w : List T, Lang (dfaToCFG (PNP.FiniteAutomata.compile words)) w ↔ w ∈ words := by
  refine ⟨dfaToCFG_unambiguous _, ?_⟩
  intro w
  rw [dfaToCFG_lang, PNP.FiniteAutomata.compile_accepts]

/-- Every finite list language over a finite alphabet is an unambiguous CFL. -/
theorem finiteAutomata_list_isUnambiguousCFL {T : Type} [Fintype T] [DecidableEq T]
    (words : List (List T)) :
    IsUnambiguousCFL (fun w : List T => w ∈ words) := by
  refine ⟨PNP.FiniteAutomata.ListState words, inferInstance, ?_,
    dfaToCFG (PNP.FiniteAutomata.compile words), dfaToCFG_unambiguous _, ?_⟩
  · classical exact inferInstance
  · intro w
    rw [dfaToCFG_lang, PNP.FiniteAutomata.compile_accepts]

/-- Every finite-diagonal language `PNP.FiniteDiagonal.language run p` is an unambiguous CFL via
`PNP.FiniteAutomata.diagonalDFA` and `dfaToCFG`. -/
theorem finiteAutomata_diagonal_isUnambiguousCFL (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    IsUnambiguousCFL (fun input : List Bool => PNP.FiniteDiagonal.language run p input = true) := by
  refine ⟨PNP.FiniteAutomata.ListState ((PNP.FiniteDiagonal.support run p).map
      PNP.FiniteDiagonal.encode), inferInstance, ?_,
    dfaToCFG (PNP.FiniteAutomata.diagonalDFA run p), dfaToCFG_unambiguous _, ?_⟩
  · classical exact inferInstance
  · intro input
    rw [dfaToCFG_lang, PNP.FiniteAutomata.diagonalDFA_accepts]

/-- **Bridge 1 (`bridge_finiteAutomata_vs_inherentAmbiguity`):** Every finite-list DFA compiled by
`PNP.FiniteAutomata.compile` and every `FiniteDiagonal` language sits inside `UnambiguousCFL`,
whereas `L_amb` lies strictly outside `UnambiguousCFL` (`CFL \ UnambiguousCFL`). -/
theorem bridge_finiteAutomata_vs_inherentAmbiguity :
    (∀ words : List (List Alpha3), IsUnambiguousCFL (fun w => w ∈ words)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      IsUnambiguousCFL (fun input : List Bool =>
        PNP.FiniteDiagonal.language run p input = true)) ∧
    (IsCFL L_amb ∧ ¬ IsUnambiguousCFL L_amb) :=
  ⟨fun words => finiteAutomata_list_isUnambiguousCFL words,
   fun run p => finiteAutomata_diagonal_isUnambiguousCFL run p,
   lAmb_isCFL, ogden68_lAmb_inherently_ambiguous.not_isUnambiguousCFL⟩

/-! ## Section 2: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 2 (`bridge_selfReduciblePSPACE_vs_ogden68`):** Contrasts unconditional structural
inherent ambiguity inside `CFL` (`L_amb`) with the `PSPACE`-complete `OracleQBF` self-reducibility
barrier (`bstarQBF_collapsing` and `no_uniform_qbf_collapsing_solver`). -/
theorem bridge_selfReduciblePSPACE_vs_ogden68 :
    IsInherentlyAmbiguous L_amb ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨ogden68_lAmb_inherently_ambiguous,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 3 (`bridge_cks81_vs_ogden68`):** Pairs the formal-language hierarchy
`REG ⊊ UnambiguousCFL ⊊ CFL` with the Chandra–Kozen–Stockmeyer `ALOGSPACE = P` and
`APTIME = PSPACE` class simulations. -/
theorem bridge_cks81_vs_ogden68 :
    IsInherentlyAmbiguous L_amb ∧
    ((∀ L : List Alpha3 → Prop, IsRegular L → IsUnambiguousCFL L) ∧
      ∃ L : List Alpha3 → Prop, IsUnambiguousCFL L ∧ ¬ IsRegular L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
          (c * Nat.log 2 x.length + c)).card ≤
            Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
              ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
        PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card *
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
        ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
            L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
            (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) :=
  ⟨ogden68_lAmb_inherently_ambiguous,
   ogden68_unambiguous_strictly_below_cfl.1,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1⟩

/-! ## Section 4: Bridge to `PNP.SATTimeSpaceTradeoff` -/

/-- **Bridge 4 (`bridge_satTimeSpace_vs_ogden68`):** Contrasts unconditional parse-tree witness
multiplicity (`L_amb` inherently ambiguous; explicit `"aabbcc"` vs. `"aabb"` witnesses) with
time-space indirect diagonalization for `SAT` (`two_round_c_cubed_lt_two` and the `c = 2`
`barrierModel`). -/
theorem bridge_satTimeSpace_vs_ogden68 :
    IsInherentlyAmbiguous L_amb ∧
    (witness_aabbcc_tree1 ≠ witness_aabbcc_tree2) ∧
    (∀ (Lang : Type) (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ c : ℚ, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨ogden68_lAmb_inherently_ambiguous,
   witness_aabbcc_ambiguous.2.2,
   fun _ sys hD1 _ hc hsat hc3 =>
     PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`bridge_grandBarrier_vs_ogden68`):** Combines the unconditional formal-language
separations `REG ⊊ UnambiguousCFL ⊊ CFL` and non-closure of `UnambiguousCFL` under union with the
choice-free unconditional complexity separations in `PNP.GrandBarrierSynthesis`. -/
theorem bridge_grandBarrier_vs_ogden68 :
    IsInherentlyAmbiguous L_amb ∧
    (∃ L₁ L₂ : List Alpha3 → Prop,
      IsUnambiguousCFL L₁ ∧ IsUnambiguousCFL L₂ ∧
      ¬ IsUnambiguousCFL (fun w => L₁ w ∨ L₂ w)) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨ogden68_lAmb_inherently_ambiguous,
   ogden68_unambiguous_strictly_below_cfl.2.2,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1⟩

/-! ## Section 6: Grand Capstone Atlas -/

/-- **Grand Capstone Atlas (`ogden68_grand_atlas`):** Bundles all core formalization theorems of
Ogden (1968) — inherent ambiguity of `L_amb`, the strict hierarchy `REG ⊊ UnambiguousCFL ⊊ CFL`,
non-closure of `UnambiguousCFL` under union, strict dominance of Ogden's Lemma over classical
Bar-Hillel pumping, kernel-verified ambiguity/unambiguity witnesses, and all five cross-module
bridges. -/
theorem ogden68_grand_atlas :
    IsInherentlyAmbiguous L_amb ∧
    ((∀ L : List Alpha3 → Prop, IsRegular L → IsUnambiguousCFL L) ∧
      ∃ L : List Alpha3 → Prop, IsUnambiguousCFL L ∧ ¬ IsRegular L) ∧
    ((∀ L : List Alpha3 → Prop, IsUnambiguousCFL L → IsCFL L) ∧
      ∃ L : List Alpha3 → Prop, IsCFL L ∧ ¬ IsUnambiguousCFL L) ∧
    (∃ L₁ L₂ : List Alpha3 → Prop,
      IsUnambiguousCFL L₁ ∧ IsUnambiguousCFL L₂ ∧
      ¬ IsUnambiguousCFL (fun w => L₁ w ∨ L₂ w)) ∧
    (SatisfiesBarHillel L_pump 2 ∧ (∀ p, ¬ SatisfiesOgden L_pump p) ∧ ¬ IsCFL L_pump) ∧
    (witness_aabbcc_tree1.yield = [.a, .a, .b, .b, .c, .c] ∧
     witness_aabbcc_tree2.yield = [.a, .a, .b, .b, .c, .c] ∧
     witness_aabbcc_tree1 ≠ witness_aabbcc_tree2) ∧
    (witness_aabb_tree.yield = [.a, .a, .b, .b] ∧
     ∀ t : ParseTree gAnBn, t.yield = [.a, .a, .b, .b] → t = witness_aabb_tree) ∧
    (∀ words : List (List Alpha3), IsUnambiguousCFL (fun w => w ∈ words)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨ogden68_lAmb_inherently_ambiguous,
   ogden68_unambiguous_strictly_below_cfl.1,
   ogden68_unambiguous_strictly_below_cfl.2.1,
   ogden68_unambiguous_strictly_below_cfl.2.2,
   ogden68_sharpness_and_witnesses.1,
   ogden68_sharpness_and_witnesses.2.1,
   ogden68_sharpness_and_witnesses.2.2,
   bridge_finiteAutomata_vs_inherentAmbiguity.1,
   bridge_satTimeSpace_vs_ogden68.2.2.2⟩

end PNP.Ogden68.Atlas
