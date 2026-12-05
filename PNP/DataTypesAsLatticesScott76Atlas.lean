/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.Scott76FixedPointAndRetractTheorem
import PNP.Scott76GraphModelLambdaCore
import PNP.Scott76PomegaLatticeCore
import PNP.SelfReduciblePSPACE

/-!
# Scott (1976) *Data Types as Lattices* (`Pω` Graph Model) Atlas

This atlas unifies the 4-module mechanization of Dana S. Scott, *Data Types as Lattices*,
*SIAM Journal on Computing* 5(3):522–587 (September 1976), `doi:10.1137/0205037`, together with
five cross-module bridges to published modules in this repository covering computable
Gödel coding and Peano proof checking (`PNP.ComputablePeanoProof`), finite-support DFA
compilation (`PNP.FiniteAutomata`), bottom-up alternating fixed-point evaluation
(`PNP.CKSAPTimeEqPSPACETheorem`), collapsing-oracle self-reducibility
(`PNP.SelfReduciblePSPACE`), and the complexity barrier landscape
(`PNP.GrandBarrierSynthesis`).

## Prior-Art Credit

This formalization builds on Dana Scott's 1972 inverse-limit construction `D_∞` and 1976
power-set graph model `Pω` (`doi:10.1137/0205037`), Gordon Plotkin's related graph model `T^ω`
(1972/1978), David Park and Christopher Wadsworth's `Y = fix` approximation theory, Mathlib's
`Order.CompleteLattice` / `Order.Directed` / `Order.GaloisConnection`, and the broader tradition
of domain-theory formalizations in HOLCF/Isabelle, Coq, and Lean.

## 4-Module Architecture

1. **`PNP.Scott76PomegaLatticeCore`**:
   Power-set complete lattice `Pω = Set ℕ`, computable Cantor pairing `pair`/`unpair`
   (`pair_unpair`, `unpair_pair`, `left_le_pair`), computable `O(log n)` binary finite-subset
   Gödel enumeration `finSetOf`/`codeOfFinset` (`finSetOf_codeOfFinset`, `codeOfFinset_finSetOf`,
   `lt_code_of_pair_mem_finSet`, `finSet_compact`), Scott continuity (`ScottCont`, `ScottCont2`,
   `scottCont_iff_directed_sup`), graph encoding `graph` & application `pApp`, and Flagship
   Theorem 1 (`scott76_graph_retraction_theorem`: `[Pω →_cont Pω] ◁ Pω` as a Scott-continuous
   retract and Galois coinsertion).
2. **`PNP.Scott76GraphModelLambdaCore`**:
   Untyped `λ`-calculus (`LamTerm` with de Bruijn indices, parallel renaming `ren`,
   capture-avoiding parallel substitution `psubst`, `subst0`, `BetaStep`, `BetaConv`),
   denotational semantics `denote` in `Pω`, coordinatewise continuity (`denote_scottCont_coord`),
   semantic substitution (`denote_psubst`, `denote_subst0`), and Flagship Theorem 2
   (`scott76_lambda_soundness_and_eta_sharpness`: full `β`-soundness, Rule `ξ`, consistency
   `K ≠ KI`, Church-numeral injectivity, `Ω = ∅`, explicit non-extensionality witness
   `etaCounterexample = {pair 0 0}` refuting unrestricted `η`, and restricted `η` on all
   `λ`-abstractions).
3. **`PNP.Scott76FixedPointAndRetractTheorem`**:
   Kleene–Tarski least fixed point `fixPomega f = ⋃ n, f^[n] ∅` and its Scott continuity,
   Flagship Theorem 3 (`scott76_Y_eq_fix`: `pApp (denoteList [] lamY) (graph f) = fixPomega f`
   and `denote ρ lamY = fixGraph`), data types as retracts and closure operators (`IsRetract`,
   `IsClosure`, `funRetract` closure and exact range characterization, `boolRetract`,
   `natRetract`, `prodRetract`, `sumRetract`, directed-supremum closure of retracts, recursive
   domain solution `recNatFunDomain = Nat + (recNatFunDomain → recNatFunDomain)`, and Scott's
   universal closure retract `universalClosureRetract`), plus kernel-verified concrete witnesses.
4. **`PNP.DataTypesAsLatticesScott76Atlas`** (this module):
   Aggregates the three Scott (1976) pillars and five cross-module bridges to
   `PNP.ComputablePeanoProof`, `PNP.FiniteAutomata`, `PNP.CKSAPTimeEqPSPACETheorem`,
   `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`.

## Honest Scope

- **Non-extensional graph model vs. `D_∞`:** `Pω` is proved to be a **non-extensional** model
  of the untyped `λ`-calculus (`η` fails on non-upward-closed sets such as `{pair 0 0}`, while
  holding on every `λ`-abstraction). Constructing an extensional `η`-model requires Scott's 1972
  inverse-limit construction `D_∞` or passing to an extensional retract, which is outside the
  scope of this 4-module mechanization.
- **Classical `Set ℕ` vs. constructive coding:** `Pω = Set ℕ` uses classical set membership
  within Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`), while the underlying
  Cantor pairing (`pair`/`unpair`) and binary finite-subset enumeration
  (`finSetOf`/`codeOfFinset`) are constructive and computable.
- **Scope boundary with Scott (1976) §§6–7:** Enumeration reducibility, recursively enumerable
  elements of `Pω`, and the `LAM`/`ENUM` computability hierarchy of Scott (1976) Sections 6–7 are
  outside the scope of this mechanization.
-/

namespace PNP.DataTypesAsLatticesScott76Atlas

open PNP.Scott76PomegaLatticeCore
open PNP.Scott76GraphModelLambdaCore
open PNP.Scott76FixedPointAndRetractTheorem

/-! ## Section 1: The Three Scott (1976) Pillars -/

/-- **Pillar 1 (`scott76_pomega_retraction_pillar`):**
Computable Cantor pairing and finite-subset Gödel coding, equivalence of finitary Scott
continuity with directed-join preservation, and the continuous-function retraction
`[Pω →_cont Pω] ◁ Pω` (`scott76_graph_retraction_theorem`). -/
theorem scott76_pomega_retraction_pillar :
    (∀ k : ℕ, pair (unpair k).1 (unpair k).2 = k) ∧
    (∀ n m : ℕ, unpair (pair n m) = (n, m)) ∧
    (∀ F : Finset ℕ, finSetOf (codeOfFinset F) = F) ∧
    (∀ n : ℕ, codeOfFinset (finSetOf n) = n) ∧
    (∀ f : Pomega → Pomega,
      ScottCont f ↔ ∀ D : Set Pomega, IsDirectedSet D → f (⋃₀ D) = ⋃ x ∈ D, f x) ∧
    (∀ f : Pomega → Pomega, ScottCont f → ∀ x : Pomega, pApp (graph f) x = f x) ∧
    (∀ u : Pomega, ScottCont (pApp u)) ∧
    (∀ u : Pomega, u ⊆ graph (pApp u)) ∧
    GaloisConnection pAppHom graphHom :=
  ⟨pair_unpair,
   unpair_pair,
   finSetOf_codeOfFinset,
   codeOfFinset_finSetOf,
   scott76_graph_retraction_theorem.1,
   scott76_graph_retraction_theorem.2.1,
   scott76_graph_retraction_theorem.2.2.1,
   scott76_graph_retraction_theorem.2.2.2.1,
   scott76_graph_retraction_theorem.2.2.2.2.2.1⟩

/-- **Pillar 2 (`scott76_lambda_model_and_eta_pillar`):**
Soundness of full `β`-conversion and Rule `ξ` in `Pω`, non-triviality/consistency (`K ≠ KI`,
Church-numeral injectivity, `Ω = ∅`), failure of unrestricted `η` (`etaCounterexample`), and
restricted `η`-soundness on all `λ`-abstractions. -/
theorem scott76_lambda_model_and_eta_pillar :
    (∀ {t₁ t₂ : LamTerm}, BetaConv t₁ t₂ → ∀ ρ : Env, denote ρ t₁ = denote ρ t₂) ∧
    (∀ {t₁ t₂ : LamTerm} {ρ : Env},
      (∀ d : Pomega, denote (consEnv d ρ) t₁ = denote (consEnv d ρ) t₂) →
        denote ρ (.lam t₁) = denote ρ (.lam t₂)) ∧
    (¬ BetaConv lamK lamKI) ∧
    (∀ {m n : ℕ}, m ≠ n → ¬ BetaConv (churchNum m) (churchNum n)) ∧
    (∀ ρ : Env, denote ρ lamOmega = ∅) ∧
    (pApp etaCounterexample = pApp (graph (pApp etaCounterexample)) ∧
      etaCounterexample ≠ graph (pApp etaCounterexample) ∧
      denote (consEnv etaCounterexample emptyEnv) (etaExpand (.var 0)) ≠
        denote (consEnv etaCounterexample emptyEnv) (.var 0)) ∧
    (∀ (ρ : Env) (t : LamTerm), denote ρ (etaExpand (.lam t)) = denote ρ (.lam t)) :=
  ⟨fun h ρ => denote_betaConv h ρ,
   fun h => denote_xi h,
   betaConv_not_K_KI,
   fun h => betaConv_not_churchNum_of_ne h,
   denote_lamOmega,
   scott76_lambda_soundness_and_eta_sharpness.2.2.2.2.2.2.2.1,
   denote_etaExpand_lam⟩

/-- **Pillar 3 (`scott76_fixed_point_and_retract_pillar`):**
The Scott–Park–Wadsworth `Y = fix` theorem (`pApp (denoteList [] lamY) (graph f) = fixPomega f`),
function-space retract closure and exact range characterization, Boolean/flat-Nat/product/sum
retracts, the recursive domain solution `recNatFunDomain = Nat + (recNatFunDomain → recNatFunDomain)`,
the universal closure retract `universalClosureRetract`, and concrete kernel witnesses. -/
theorem scott76_fixed_point_and_retract_pillar :
    (∀ {f : Pomega → Pomega}, ScottCont f →
      f (fixPomega f) = fixPomega f ∧
      (∀ x, f x = x → fixPomega f ⊆ x) ∧
      pApp (denoteList [] lamY) (graph f) = fixPomega f) ∧
    (∀ {a b : Pomega}, IsRetract a → IsRetract b →
      IsRetract (funRetract a b) ∧
      ∀ u : Pomega, u ∈ retractRange (funRetract a b) ↔
        u = graph (pApp u) ∧
          (∀ y : Pomega, pApp u y ∈ retractRange b ∧ pApp u (pApp a y) = pApp u y)) ∧
    (IsRetract boolRetract ∧ IsClosure natRetract) ∧
    (IsRetract recNatFunDomain ∧
      recNatFunDomain = sumRetract natRetract (funRetract recNatFunDomain recNatFunDomain)) ∧
    (IsRetract universalClosureRetract ∧
      ∀ a : Pomega, a ∈ retractRange universalClosureRetract ↔
        IsClosure a ∧ a = graph (pApp a)) ∧
    (pair 0 0 = 0 ∧ pair 1 0 = 1 ∧ unpair 4 = (1, 1) ∧ finSetOf 13 = {0, 2, 3}) :=
  ⟨scott76_fixed_point_and_retract_summary.1,
   fun ha hb => ⟨isRetract_funRetract ha hb, mem_retractRange_funRetract_iff ha hb⟩,
   ⟨isRetract_boolRetract, isClosure_natRetract⟩,
   ⟨recNatFunDomain_isRetract, recNatFunDomain_unfold⟩,
   universalClosureRetract_spec,
   ⟨concrete_pair_witnesses.1, concrete_pair_witnesses.2.1,
    concrete_pair_witnesses.2.2.2.2.2.2.2.2.2.1,
    concrete_finSet_witnesses.2.2.2.2.1⟩⟩

/-! ## Section 2: Cross-Module Atlas Bridges -/

/-- Helper embedding: any predicate `P : ℕ → Prop` yields a Scott-continuous step operator
`predStep P x = { k | P k } ∪ x` in `Pω` whose exact least fixed point (and `Y`-image) equals
the extension `{ k | P k }`. -/
def predStep (P : ℕ → Prop) (x : Pomega) : Pomega :=
  { k | P k } ∪ x

/-- `predStep P` is Scott-continuous on `Pω`. -/
theorem scottCont_predStep (P : ℕ → Prop) : ScottCont (predStep P) :=
  scottCont_union (scottCont_const { k | P k }) scottCont_id

/-- Curry's `Y` applied to `graph (predStep P)` recovers `{ k | P k }` as the least fixed point. -/
theorem pApp_Y_predStep (P : ℕ → Prop) :
    pApp (denoteList [] lamY) (graph (predStep P)) = { k | P k } := by
  rw [scott76_Y_eq_fix (scottCont_predStep P)]
  apply Set.Subset.antisymm
  · apply fixPomega_le_of_prefix (scottCont_mono (scottCont_predStep P))
    simp [predStep]
  · have h1 := iterate_empty_subset_fixPomega (predStep P) 1
    simpa [predStep] using h1

/-- **Bridge 1 (`scott76_bridge_computable_peano_proof`):**
Connects Scott's computable Gödel coding and `Y = fix` least fixed-point realization of arithmetic
predicates in `Pω` (`pApp_Y_predStep PNP.FiniteObstruction.badCode`) with
`PNP.ComputablePeanoProof`'s primitive-recursive Peano proof relation (`primrecRel_proof_peano`),
primitive-recursive `badCode` predicate (`primrecPred_badCode`), and AST-compiler soundness
(`conditionalCodeAST_sound`, `substNumeralAST_sound`). -/
theorem scott76_bridge_computable_peano_proof :
    pApp (denoteList [] lamY) (graph (predStep PNP.FiniteObstruction.badCode)) =
      { k | PNP.FiniteObstruction.badCode k } ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      (PNP.ReifiedPartrec.compileAST PNP.ComputablePeanoProof.conditionalCodeAST)
      PNP.ComputablePeanoProof.conditionalCodeNat ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      (PNP.ReifiedPartrec.compileAST PNP.ComputablePeanoProof.substNumeralAST)
      (PNP.ReifiedPartrec.evalAST PNP.ComputablePeanoProof.substNumeralAST) :=
  ⟨pApp_Y_predStep PNP.FiniteObstruction.badCode,
   PNP.ComputablePeanoProof.primrecRel_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   PNP.ComputablePeanoProof.conditionalCodeAST_sound,
   PNP.ComputablePeanoProof.substNumeralAST_sound⟩

/-- Computable prefix-free binary coding `wordCode : List Bool → ℕ` mapping bitstrings injectively
into `ℕ` (`[] ↦ 1`, `b :: bs ↦ 2 * wordCode bs + (if b then 1 else 0)`). -/
def wordCode : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * wordCode bs + (if b then 1 else 0)

/-- `wordCode w` is always strictly positive (`1 ≤ wordCode w`). -/
theorem wordCode_pos (w : List Bool) : 1 ≤ wordCode w := by
  induction w with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [wordCode]
    cases b <;> omega

/-- `wordCode` is injective on `List Bool`. -/
theorem wordCode_injective : Function.Injective wordCode := by
  intro w₁ w₂ h
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons b bs =>
      have hpos := wordCode_pos bs
      simp only [wordCode] at h
      cases b <;> omega
  | cons b₁ bs₁ ih =>
    cases w₂ with
    | nil =>
      have hpos := wordCode_pos bs₁
      simp only [wordCode] at h
      cases b₁ <;> omega
    | cons b₂ bs₂ =>
      simp only [wordCode] at h
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp at h <;> first | rfl | omega
      subst hb
      have htail : wordCode bs₁ = wordCode bs₂ := by
        cases b₁ <;> simp at h <;> omega
      rw [ih htail]

/-- Every finite word list's compiled DFA language (`PNP.FiniteAutomata.compile words`) embeds as
a compact finite basis element `finSet (codeOfFinset ...)` in Scott's `Pω`. -/
theorem finiteAutomata_language_is_compact_pomega (words : List (List Bool)) :
    ∃ n : ℕ, ∀ w : List Bool,
      w ∈ (PNP.FiniteAutomata.compile words).accepts ↔ wordCode w ∈ finSet n := by
  classical
  refine ⟨codeOfFinset (words.map wordCode).toFinset, fun w => ?_⟩
  rw [PNP.FiniteAutomata.compile_accepts, finSet_codeOfFinset]
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · intro hw
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w', hw', heq⟩
    rwa [← wordCode_injective heq]

/-- **Bridge 2 (`scott76_bridge_finite_automata`):**
Connects Scott's algebraic-lattice compactness (`finSet_compact`) and exact finite-subset Gödel
encoding (`finSetOf_codeOfFinset`) with `PNP.FiniteAutomata`'s compiled finite-list DFAs:
every finite word list yields both a compiled regular language (`list_language_regular`,
`decideWord_iff`) and a compact basis element `e_n ∈ Pω`
(`finiteAutomata_language_is_compact_pomega`), alongside `diagonal_language_regular`. -/
theorem scott76_bridge_finite_automata :
    (∀ words : List (List Bool),
      ∃ n : ℕ, ∀ w : List Bool,
        w ∈ (PNP.FiniteAutomata.compile words).accepts ↔ wordCode w ∈ finSet n) ∧
    (∀ {D : Set Pomega}, IsDirectedSet D → ∀ n : ℕ, finSet n ⊆ ⋃₀ D →
      ∃ x ∈ D, finSet n ⊆ x) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ words : List (List Bool),
      Language.IsRegular ({input | input ∈ words} : Language Bool)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} :
        Language Bool)) :=
  ⟨finiteAutomata_language_is_compact_pomega,
   fun hD n hn => finSet_compact hD n hn,
   PNP.FiniteAutomata.decideWord_iff,
   PNP.FiniteAutomata.list_language_regular,
   PNP.FiniteAutomata.diagonal_language_regular⟩

/-- **Bridge 3 (`scott76_bridge_cks_alternation_fixpoint`):**
Unifies Scott's transfinite-free Kleene–Tarski least fixed point `fixPomega f = ⋃ n, f^[n] ∅`
and Curry's `Y = fix` theorem (`scott76_Y_eq_fix`) with `PNP.CKSAPTimeEqPSPACETheorem`'s
bottom-up monotone fixed-point evaluation for `ALOGSPACE = P` (`alogspace_p_simulations`) and
`APSPACE = EXPTIME` (`apspace_exptime_simulations`), plus `CVP ∈ ALOGSPACE` (`cvpATM_eval`):
finite-configuration alternating acceptance is a bounded-stage specialization of bottom-up
least fixed-point iteration from `∅`. -/
theorem scott76_bridge_cks_alternation_fixpoint :
    (∀ {f : Pomega → Pomega}, ScottCont f →
      f (fixPomega f) = fixPomega f ∧
      (∀ x, f x = x → fixPomega f ⊆ x) ∧
      pApp (denoteList [] lamY) (graph f) = fixPomega f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
        (_ : DecidableEq Γ) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ),
        ∀ x : List Bool,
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
              (c * Nat.log 2 x.length + c)).card *
            (b + 1)) ∧
    (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs →
      ∀ (g : ℕ), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, b) =
          (PNP.CKSAPTimeEqPSPACETheorem.cval gs g == b)) :=
  ⟨scott76_fixed_point_and_retract_summary.1,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval⟩

/-- **Bridge 4 (`scott76_bridge_self_reducible_pspace`):**
Contrasts Scott's uniform internalized fixed-point combinator (`denote ρ lamY = fixGraph`,
solving both arbitrary Scott-continuous recursion and the reflexive domain equation
`recNatFunDomain = Nat + (recNatFunDomain → recNatFunDomain)`) with
`PNP.SelfReduciblePSPACE`'s `QBFCollapsingOracle bstarQBF` and unconditional refutation of any
single uniform oracle machine deciding `TQBF^A` across all collapsing oracles
(`no_uniform_qbf_collapsing_solver`). -/
theorem scott76_bridge_self_reducible_pspace :
    (∀ ρ : Env, denote ρ lamY = fixGraph) ∧
    (IsRetract recNatFunDomain ∧
      recNatFunDomain = sumRetract natRetract (funRetract recNatFunDomain recNatFunDomain)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : PNP.OracleCircuit.Word → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : PNP.OracleCircuit.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨denote_lamY_eq_fixGraph,
   ⟨recNatFunDomain_isRetract, recNatFunDomain_unfold⟩,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-- **Bridge 5 (`scott76_bridge_grand_barrier_synthesis`):**
Pairs Scott's universal closure retract (`universalClosureRetract_spec`) and non-extensionality
sharpness (`etaCounterexample ≠ graph (pApp etaCounterexample)`) in classical `Pω` alongside
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (the
`Classical.choice`-free circuit lower bounds `B1a`, `B2.T`, `B4.C`), highlighting the explicit
constructive-coding vs. classical-lattice boundary. -/
theorem scott76_bridge_grand_barrier_synthesis :
    (pApp etaCounterexample = pApp (graph (pApp etaCounterexample)) ∧
      etaCounterexample ≠ graph (pApp etaCounterexample)) ∧
    (IsRetract universalClosureRetract ∧
      ∀ a : Pomega, a ∈ retractRange universalClosureRetract ↔
        IsClosure a ∧ a = graph (pApp a)) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k : Nat,
        PNP.KannanTheorem.InPolySigma3 (PNP.KannanTheorem.kannanHardLang c k) ∧
        ∀ n ≥ 2 ^ (c + k + 5),
          ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨pApp_graph_pApp_etaCounterexample.symm, etaCounterexample_ne_graph_pApp⟩,
   universalClosureRetract_spec,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.2.1⟩⟩

/-! ## Section 3: Master Atlas -/

/-- **Scott (1976) Master Atlas (`scott76_data_types_as_lattices_atlas`):**
Single-entry summary uniting Scott's `Pω` continuous-function retraction `[Pω →_cont Pω] ◁ Pω`,
sound untyped `λ`-calculus semantics & `η`-failure sharpness, the Scott–Park–Wadsworth `Y = fix`
least fixed-point theorem, data-type retracts & recursive domain equations, and all five
cross-module bridges into the `PNP` repository. -/
theorem scott76_data_types_as_lattices_atlas :
    (∀ f : Pomega → Pomega, ScottCont f → ∀ x : Pomega, pApp (graph f) x = f x) ∧
    GaloisConnection pAppHom graphHom ∧
    (∀ {t₁ t₂ : LamTerm}, BetaConv t₁ t₂ → ∀ ρ : Env, denote ρ t₁ = denote ρ t₂) ∧
    (¬ BetaConv lamK lamKI) ∧
    (etaCounterexample ≠ graph (pApp etaCounterexample)) ∧
    (∀ {f : Pomega → Pomega}, ScottCont f →
      pApp (denoteList [] lamY) (graph f) = fixPomega f) ∧
    (IsRetract recNatFunDomain ∧
      recNatFunDomain = sumRetract natRetract (funRetract recNatFunDomain recNatFunDomain)) ∧
    (IsRetract universalClosureRetract ∧
      ∀ a : Pomega, a ∈ retractRange universalClosureRetract ↔
        IsClosure a ∧ a = graph (pApp a)) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    (∀ words : List (List Bool),
      ∃ n : ℕ, ∀ w : List Bool,
        w ∈ (PNP.FiniteAutomata.compile words).accepts ↔ wordCode w ∈ finSet n) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨fun _ hf x => pApp_graph hf x,
   galoisConnection_pAppHom_graphHom,
   fun h ρ => denote_betaConv h ρ,
   betaConv_not_K_KI,
   etaCounterexample_ne_graph_pApp,
   fun hf => scott76_Y_eq_fix hf,
   ⟨recNatFunDomain_isRetract, recNatFunDomain_unfold⟩,
   universalClosureRetract_spec,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   finiteAutomata_language_is_compact_pomega,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.DataTypesAsLatticesScott76Atlas
