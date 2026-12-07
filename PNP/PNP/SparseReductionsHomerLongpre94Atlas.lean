/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HL94UnifiedCollapseAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Homer–Longpré (1994) Sparse-Reduction Atlas and Repository Bridges

This atlas module packages the complete formalization of Steven Homer & Luc Longpré (1994),
*"On reductions of `NP` sets to sparse sets"*, *Journal of Computer and System Sciences*
**48**(2):324–336 (`doi:10.1016/s0022-0000(05)80006-6`; conference version: *6th IEEE Structure
in Complexity Theory Conference (SCT '91)*, pp. 79–88, `doi:10.1109/sct.1991.160246`), together
with five live structural bridges to verified public `PNP` modules:

1. **Unified Atlas (`Section 1`):**
   - `hl94_sparse_reductions_complete_atlas`: single theorem packaging:
     - `SAT ≤_{k-tt}^p SPARSE ⇒ P = NP` (all fixed `k`), Mahaney `≤_m^p`, `≤_{k-d}^p`, and
       constant-`k` adaptive Turing `≤_{k-T}^p`;
     - `SAT ≤_c^p SPARSE ⇒ P = NP`, `UNSAT ≤_c^p SPARSE ⇒ P = NP`, and
       `SAT ≤_d^p co-SPARSE ⇒ P = NP`;
     - `InPLogAdvice cnfSatLang ⇒ P = NP`, `SAT ≤_{O(log n)-T, obl}^p TALLY ⇒ P = NP`,
       `ReducesLogT c → ReducesTT`, and the quasipolynomial `2^{O(log² n)}` elimination
       threshold `hl94_logTT_quasipoly_bound`;
     - all three sharpness/obstruction theorems (`hl94_two_B_plus_one_pigeonhole_tight`,
       `hl94_unbounded_disj_sparse_cut_obstruction`, and
       `hl94_sparsity_necessity_sat_self_reduces`).

2. **Live Repository Bridges (`Section 2`):**
   - **Finite Automata (`PNP.FiniteAutomata`):** every explicit finite binary word list
     `words : List Word` yields a language `decideWord words` that is simultaneously regular
     (`list_language_regular`), sparse (`isSparse_of_finite_support`), and trivially
     `≤_m^p`-reducible to the 1-sparse tally singleton `{[true]}` (`hl94_finite_automata_sparse_bridge`).
   - **Computable Peano Proof Checking (`PNP.ComputablePeanoProof`):** pairs primitive-recursive
     Peano proof verification (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`) with
     the Homer–Longpré sparse-collapse suite (`hl94_peano_proof_bridge`).
   - **Alternation & CKS Simulations (`PNP.CKSAPTimeEqPSPACETheorem`):** pairs the two-way
     `ALOGSPACE = P` (`alogspace_p_simulations`) and `APSPACE = EXPTIME`
     (`apspace_exptime_simulations`) theorems with the Homer–Longpré `P = NP` collapse theorems,
     keeping the Turing-machine `PTIME1`/`ALOGSPACE` classes explicitly distinct from the
     `WordProg` `InP` class (`hl94_cks_alternation_bridge`).
   - **Self-Reducible PSPACE (`PNP.SelfReduciblePSPACE`):** contrasts the uniform polynomial-time
     lexicographic `Left(φ, w)` self-reducibility driving Homer–Longpré's `SAT` collapse against
     the non-uniformity of QBF-collapsing oracles (`bstarQBF_collapsing` and
     `no_uniform_qbf_collapsing_solver`) (`hl94_self_reducible_pspace_bridge`).
   - **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):** connects the Homer–Longpré
     sparse-reduction collapse framework with the seven-way `¬ InP satWord` equivalence
     (`seven_way_not_inP_satWord_equivalence`) and the four-barrier synthesis
     (`four_barrier_and_escape_route_synthesis`) (`hl94_grand_barrier_bridge`).

## Honest Scope Notes

- Each bridge preserves exact model boundaries: `PNP.HL94.InP` / `PNP.HL94.InNP` are defined over
  polynomial-time `WordProg`s, whereas `PNP.CKSAPTimeEqPSPACETheorem.PTIME1` uses single-tape
  deterministic Turing machines and `SATCertificate.InP` uses `BinaryMachine` programs. No cross-model
  equivalence is asserted beyond what is formally proved.
-/

namespace PNP.HL94.Atlas

open PNP.HL94
open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PNP.OracleTapeMachine (evalCode)

/-! ## Section 1: Complete Homer–Longpré (1994) Sparse-Reduction Atlas -/

/-- **Unified Homer–Longpré (1994) Sparse-Reduction Atlas:**
packages every collapse theorem, adaptive/log-query compilation, quasipolynomial threshold,
and sharpness/obstruction witness proved across the Homer–Longpré suite into a single
kernel-checked statement. -/
theorem hl94_sparse_reductions_complete_atlas :
    -- (1) Bounded truth-table, Mahaney many-one, bounded disjunctive, and bounded adaptive Turing:
    ((∀ (k : Nat) (S : Lang), IsSparse S → ReducesBTT k cnfSatLang S →
        ∀ L : Lang, InNP L → InP L) ∧
      (∀ S : Lang, IsSparse S → ReducesM cnfSatLang S →
        ∀ L : Lang, InNP L → InP L) ∧
      (∀ (k : Nat) (S : Lang), IsSparse S → ReducesBoundedDisj k cnfSatLang S →
        ∀ L : Lang, InNP L → InP L) ∧
      (∀ (k : Nat) (S : Lang), IsSparse S → ReducesBoundedT k cnfSatLang S →
        ∀ L : Lang, InNP L → InP L)) ∧
    -- (2) Unbounded conjunctive (`SAT ≤_c^p SPARSE`, `UNSAT ≤_c^p SPARSE`) and co-sparse disjunctive:
    ((∀ S : Lang, IsSparse S → ReducesConj cnfSatLang S → ∀ L : Lang, InNP L → InP L) ∧
      (∀ S : Lang, IsSparse S → ReducesConj unsatLang S → ∀ L : Lang, InNP L → InP L) ∧
      (∀ S : Lang, IsCoSparse S → ReducesDisj cnfSatLang S → ∀ L : Lang, InNP L → InP L)) ∧
    -- (3) Log-advice, length-oblivious `O(log n)`-T tally, general `O(log n)`-T → tt, and `2^{O(log² n)}`:
    ((InPLogAdvice cnfSatLang → ∀ L : Lang, InNP L → InP L) ∧
      (∀ (c : Nat) (T : Lang), IsTally T → ReducesLogTOblivious c cnfSatLang T →
        ∀ L : Lang, InNP L → InP L) ∧
      (∀ (c : Nat) (L S : Lang), ReducesLogT c L S → ReducesTT L S) ∧
      (∀ C d c : Nat, ∃ A : Nat, ∀ n B : Nat, B ≤ C * (n + 1) ^ d →
        mReq (c * (Nat.log 2 n + 1)) B ≤ 2 ^ (A * (Nat.log 2 n + 1) ^ 2))) ∧
    -- (4) Sharpness and structural obstructions:
    ((∀ B : Nat,
        let queries : List Word := (List.range (2 * B)).map unary
        let tts : List Word := List.replicate B [true, false] ++ List.replicate B [false, true]
        ∃ (S_lo S_hi : Lang),
          (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S_lo q = true) → xs.length ≤ B) ∧
          (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S_hi q = true) → xs.length ≤ B) ∧
          (∀ i, i < 2 * B → evalTT 1 (tts.getD i []) [S_lo (queries.getD i [])] = false) ∧
          (∀ i, i < 2 * B → evalTT 1 (tts.getD i []) [S_hi (queries.getD i [])] = true)) ∧
      (∀ M : Nat,
        let queryFamily : Nat → List Word := fun i =>
          (List.range (M - i)).map fun j => unary (i + j)
        ∀ cut ≤ M, ∃ S : Lang,
          IsTally S ∧
          (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S q = true) → xs.length ≤ 1) ∧
          ∀ i < M, (queryFamily i).any S = decide (i < cut)) ∧
      (ReducesM cnfSatLang cnfSatLang ∧ ReducesBTT 1 cnfSatLang cnfSatLang ∧
        ReducesConj cnfSatLang cnfSatLang ∧ ReducesDisj cnfSatLang cnfSatLang)) :=
  let hconj := hl94_conj_and_dual_disj_sparse_collapse_P_eq_NP
  let hlog := hl94_logT_oblivious_tally_collapse_P_eq_NP
  ⟨⟨hl94_btt_sparse_collapse_P_eq_NP,
    hl94_mahaney_many_one_sparse_collapse_P_eq_NP,
    hl94_bounded_disj_sparse_collapse_P_eq_NP,
    hl94_boundedT_sparse_collapse_P_eq_NP⟩,
   ⟨hconj.1, hconj.2.1, hconj.2.2.1⟩,
   ⟨hlog.1, hlog.2.1, hlog.2.2.2.1, hlog.2.2.2.2⟩,
   ⟨hl94_two_B_plus_one_pigeonhole_tight,
    hl94_unbounded_disj_sparse_cut_obstruction,
    hl94_sparsity_necessity_sat_self_reduces⟩⟩

/-! ## Section 2: Bridges to Public Repository Modules -/

/-- The canonical 1-sparse tally singleton language `{[true]}` (`w ↦ decide (w = [true])`). -/
def singletonTallyLang : Lang := fun w => decide (w = [true])

/-- `singletonTallyLang` is a tally (and hence sparse) language. -/
theorem singletonTallyLang_isTally : IsTally singletonTallyLang := by
  intro w hw
  have heq : w = [true] := of_decide_eq_true hw
  rw [heq]; rfl

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
every finite binary word list `words : List Word` yields a compiled DFA language
`PNP.FiniteAutomata.decideWord words` that is simultaneously:
1. regular (`PNP.FiniteAutomata.list_language_regular`),
2. sparse (`IsSparse`),
3. in `InP` and `≤_m^p`-reducible to the 1-sparse tally singleton `singletonTallyLang`. -/
theorem hl94_finite_automata_sparse_bridge (words : List Word) :
    Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
    IsSparse (PNP.FiniteAutomata.decideWord words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    ReducesM (PNP.FiniteAutomata.decideWord words) singletonTallyLang := by
  have hreg : Language.IsRegular ({input | input ∈ words} : Language Bool) :=
    PNP.FiniteAutomata.list_language_regular words
  have hsp : IsSparse (PNP.FiniteAutomata.decideWord words) :=
    isSparse_of_finite_support words (fun w hw => (PNP.FiniteAutomata.decideWord_iff words w).mp hw)
  let memP : WordProg := listMemberProg words
  obtain ⟨Tm, hTm⟩ := memP.exists_clock
  have hmem_acc : ∀ w : Word, memP.accepts w = PNP.FiniteAutomata.decideWord words w := by
    intro w
    apply Bool.eq_iff_iff.mpr
    rw [PNP.FiniteAutomata.decideWord_iff]
    simp [memP, accepts_listMemberProg]
  have hinP : InP (PNP.FiniteAutomata.decideWord words) :=
    ⟨memP, Tm, fun w => (hTm w).1, hmem_acc⟩
  let redP : WordProg := .ite memP (.const [true]) (.const [])
  obtain ⟨Tr, hTr⟩ := redP.exists_clock
  have hred : ReducesM (PNP.FiniteAutomata.decideWord words) singletonTallyLang := by
    refine ⟨redP, Tr, fun w => (hTr w).1, fun w => ?_⟩
    have hacc := hmem_acc w
    simp only [WordProg.accepts] at hacc
    simp only [redP, WordProg.eval, singletonTallyLang, hacc]
    cases PNP.FiniteAutomata.decideWord words w <;> decide
  exact ⟨hreg, hsp, hinP, hred⟩

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):**
connects the primitive-recursive Peano proof checker (`checkProofPeanoNat`,
`primrecPred_proof_peano`) with the Homer–Longpré sparse-reduction collapse theorems,
highlighting that any sparse-reducible `NP` witness search collapses directly to `InP`
alongside total primitive-recursive proof checking in `Peano`. -/
theorem hl94_peano_proof_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Proof Peano p.1 p.2) ∧
    (∀ (k : Nat) (S : Lang), IsSparse S → ReducesBTT k cnfSatLang S →
      ∀ L : Lang, InNP L → InP L) ∧
    (∀ S : Lang, IsSparse S → ReducesConj cnfSatLang S →
      ∀ L : Lang, InNP L → InP L) :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   hl94_btt_sparse_collapse_P_eq_NP,
   hl94_conj_and_dual_disj_sparse_collapse_P_eq_NP.1⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
pairs the Chandra–Kozen–Stockmeyer `ALOGSPACE = P` (`alogspace_p_simulations`) and
`APSPACE = EXPTIME` (`apspace_exptime_simulations`) two-way Turing/ATM simulations with the
Homer–Longpré sparse-reduction `P = NP` collapse theorems (keeping single-tape TM `PTIME1` and
`WordProg` `InP` cleanly separated). -/
theorem hl94_cks_alternation_bridge :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
          (_ : DecidableEq Γ) (M : TapeATM Q Γ) (c b : ℕ),
          ∀ x : List Bool,
            (L x = true ↔ M.init ∈ labels (M.toATM x)
                (cfgSet x.length (c * Nat.log 2 x.length + c))
                (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
            (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
              Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
                ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
            fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
              (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
                (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APSPACE L →
        ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
          (_ : DecidableEq Γ) (M : TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ),
          PNP.CKSAPTimeEqPSPACETheorem.PolyBounded S ∧
          ∀ x : List Bool,
            (L x = true ↔ M.init ∈ labels (M.toATM x) (cfgSet x.length (S x.length))
                (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
            (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
              Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
            fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
              (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
                (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1))) ∧
    ((∀ (k : Nat) (S : Lang), IsSparse S → ReducesBTT k cnfSatLang S →
        ∀ L : Lang, InNP L → InP L) ∧
      (∀ (c : Nat) (T : Lang), IsTally T → ReducesLogTOblivious c cnfSatLang T →
        ∀ L : Lang, InNP L → InP L)) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
    PNP.CKSAPTimeEqPSPACETheorem.apspace_exptime_simulations.1⟩,
   ⟨hl94_btt_sparse_collapse_P_eq_NP,
    hl94_logT_oblivious_tally_collapse_P_eq_NP.2.1⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
contrasts the uniform polynomial-time lexicographic `Left(φ, w)` self-reducibility of `cnfSatLang`
(which drives Homer–Longpré's uniform `P = NP` collapses under sparse reductions) with the
non-uniformity of QBF-collapsing oracles (`bstarQBF_collapsing` vs.
`no_uniform_qbf_collapsing_solver`). -/
theorem hl94_self_reducible_pspace_bridge :
    (ReducesM (leftSatLang false) cnfSatLang ∧
      ReducesM (leftSatLang true) cnfSatLang ∧
      (∀ (k : Nat) (S : Lang), IsSparse S → ReducesBTT k cnfSatLang S → InP cnfSatLang)) ∧
    (PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      ¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨leftSatLang_reducesM_cnfSatLang false,
    leftSatLang_reducesM_cnfSatLang true,
    hl94_btt_sparse_implies_sat_inP⟩,
   ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
connects the Homer–Longpré sparse-reduction collapse suite with the repository's grand barrier
synthesis:
- the seven-way equivalence of `¬ SATCertificate.InP SATCertificate.satWord`
  (`seven_way_not_inP_satWord_equivalence`), and
- the relativization/non-extensionality, natural-proofs, indirect-diagonalization, and Williams
  barrier synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem hl94_grand_barrier_bridge [Entailment.Consistent Peano] :
    -- (1) Seven-way `¬ InP satWord` equivalence (head and tail links from `GrandBarrierSynthesis`):
    (((¬SATCertificate.InP SATCertificate.satWord) ↔
        (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.CodedClockedFamily.run w xs ≠ some (SATCertificate.satWord xs)) ↔
        (∀ w N₀ : Nat, ∃ xs : Word, N₀ ≤ xs.length ∧
          PNP.UniformSATRefuter.hasLocalDefect w xs = true))) ∧
    -- (2) Relativization counterexample & Razborov–Rudich barrier (from `four_barrier_and_escape_route_synthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    -- (3) Homer–Longpré sparse-reduction collapses & unbounded disjunctive cut obstruction:
    ((∀ (k : Nat) (S : Lang), IsSparse S → ReducesBTT k cnfSatLang S →
        ∀ L : Lang, InNP L → InP L) ∧
      (∀ S : Lang, IsSparse S → ReducesConj cnfSatLang S → ∀ L : Lang, InNP L → InP L) ∧
      (∀ S : Lang, IsCoSparse S → ReducesDisj cnfSatLang S → ∀ L : Lang, InNP L → InP L) ∧
      (∀ M : Nat,
        let queryFamily : Nat → List Word := fun i =>
          (List.range (M - i)).map fun j => unary (i + j)
        ∀ cut ≤ M, ∃ S : Lang,
          IsTally S ∧
          (∀ xs : List Word, xs.Nodup → (∀ q ∈ xs, S q = true) → xs.length ≤ 1) ∧
          ∀ i < M, (queryFamily i).any S = decide (i < cut)))) :=
  let h7 := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  let h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  let hconj := hl94_conj_and_dual_disj_sparse_collapse_P_eq_NP
  ⟨⟨h7.1, h7.2.2.2.2.2⟩,
   ⟨⟨h4.1.1.1, h4.2.1.1⟩,
    ⟨hl94_btt_sparse_collapse_P_eq_NP, hconj.1, hconj.2.2.1,
     hl94_unbounded_disj_sparse_cut_obstruction⟩⟩⟩

end PNP.HL94.Atlas
