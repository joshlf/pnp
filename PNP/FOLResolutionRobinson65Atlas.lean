/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Robinson65UnificationLiftingCore
import PNP.Robinson65HerbrandCompletenessCore
import PNP.Robinson65ResolutionTheorem
import PNP.DAGResolutionWidthSize
import PNP.PigeonholeTreeResolution
import PNP.ComputablePeanoProof
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# First-Order Resolution Principle, Unification MGU, & Herbrand's Theorem (Robinson 1965 Atlas)

This capstone atlas synthesizes the complete four-module formalization of J. A. Robinson,
*"A Machine-Oriented Logic Based on the Resolution Principle"*, *Journal of the ACM*
**12**(1):23–41 (January 1965), `doi:10.1145/321250.321253`, building on J. Herbrand (1930),
and establishes five live cross-module bridges across the repository:

1. **First-Order Syntax, Robinson Unification MGU, & Lifting Lemma
   (`PNP.Robinson65UnificationLiftingCore`):**
   - First-order terms `FOTerm`, atoms `FOAtom`, literals `FOLit`, clauses `FOClause`, clause sets
     `CNFSet`, general substitutions `FOSubst`, finite substitution maps `SubstMap`, and
     standardize-apart variable renamings (`renameClause`, `renameLeft`, `renameRight`).
   - Computable Robinson unification with occurs-check (`foUnifyEqs`, `foUnify`, `foUnifyAtom`,
     simultaneous `foUnifySet` and `foUnifyAtomList`, plus kernel-reducible fuel mirrors
     `foUnifyFuel` / `foUnifyAtomFuel`) proving **Soundness, Completeness, Idempotence, and
     Strong Most General Unifier (`robinson65_unification_mgu`, `robinson65_unifySet_mgu`)**.
   - Binary factoring (`FOFactor`, `FOFactorStar`), binary resolution (`FOBinaryResolvent`),
     Robinson's simultaneous multi-literal subset resolution (`FORobinsonSubsetResolvent`), and
     **Flagship Lemma 1: Robinson's Lifting Lemma (`robinson65_lifting_lemma`,
     `robinson65_lifting_lemma_disjoint`, `robinson65_subset_lifting_lemma`)**.
2. **First-Order Semantics, Ground Resolution Completeness, & Herbrand's Theorem
   (`PNP.Robinson65HerbrandCompletenessCore`):**
   - Tarskian `FOStruct` semantics, substitution evaluation, rule soundness (`foFactor_sound`,
     `foBinaryResolvent_sound`), ground syntax (`GroundTerm`, `GroundAtom`, `GroundLit`,
     `GroundClause`), and bidirectional Herbrand model bridges (`herbrandModel`, `herbrandOfModel`).
   - Constructive **Ground Propositional Resolution Refutation Completeness
     (`ground_resolution_complete`)** via induction on distinct ground atoms.
   - Countable Herbrand base enumeration (`encodeGroundAtom_injective`, `enumAtom`), binary
     semantic-tree Kőnig compactness (`herbrand_compactness`), and **Herbrand's Theorem for
     Clausal FOL (`robinson65_herbrand_theorem`)**.
3. **First-Order Resolution Completeness, Sharpness, & Concrete Traces
   (`PNP.Robinson65ResolutionTheorem`):**
   - **Flagship Theorem 1 (`robinson65_sound_and_complete`,
     `robinson65_subset_sound_and_complete`):** A set `S` of first-order clauses is first-order
     unsatisfiable iff `[]` is derivable from `S` by first-order resolution + factoring (and
     equivalently by Robinson's single simultaneous subset resolution rule).
   - **Flagship Theorem 2 (`factoring_indispensable_for_binary_resolution`,
     `resolution_refutation_complete_yet_deductively_incomplete`):** Sharpness proofs showing
     (a) factoring is strictly indispensable for binary resolution on
     `{ {P(x), P(y)}, {¬P(u), ¬P(v)} }`, and (b) resolution is refutation-complete yet not
     deductively complete (`{P(a)} ⊨ P(a) ∨ Q(b)` is underivable).
   - **Kernel-Verified Concrete Traces (`robinson65_concrete_traces`):** Verified MGU computation,
     occurs-check rejection (`f(x)` vs `x`), Aristotelian syllogism refutation, Barber paradox
     refutation (exercising factoring), and factoring-necessity refutation.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.DAGResolutionWidthSize`):** Compiles propositional `CNF n` faithfully into
     nullary-predicate first-order / ground clauses (`propCNFToGround`, `propCNFToFO`,
     `propCNF_unsat_iff_foResRefutes`), pairing Robinson's 1965 refutation completeness on
     `gridTseitinCNF m hm` directly against the unconditional `2^Ω(√N)` general DAG Resolution
     size lower bound (`gridTseitin_dag_resolution_lower_bound`, `dagRes_not_polyBounded`) and
     its `O(N)` `ParityExtendedResProof` separation (`gridTseitin_parity_refutation_linear`).
   - **Bridge 2 (`PNP.PigeonholeTreeResolution`):** Certifies via Robinson's completeness that
     every `phpCNF n` admits ground and first-order resolution refutations, while contrasting
     this directly against the unconditional `≥ 2^n` Tree-Resolution and DPLL lower bounds
     (`php_tree_resolution_exp_lower_bound`, `php_dpll_exp_lower_bound`,
     `treeRes_dpll_equivalence`).
   - **Bridge 3 (`PNP.ComputablePeanoProof`):** Pairs Robinson's refutation-complete first-order
     calculus and computable MGU unification with primitive-recursive proof verification for
     Peano Arithmetic (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`,
     `checkProofBlueprint_eval_nat`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs local-to-global certification in first-order
     clausal logic (Herbrand finite-ground reduction + lifting) with downward self-reduction
     certification for prenex `TQBF` (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting all Robinson (1965)
     theorems with the repository's constructive complexity core (`robinson_1965_grand_atlas_synthesis`)
     and four-barrier synthesis (`robinson_1965_four_barrier_bridge`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** First-order unification, Herbrand's Theorem, and first-order
  resolution completeness have landmark prior mechanizations across proof assistants — notably
  Anders Schlichtkrull's Isabelle/HOL Archive of Formal Proofs entries `FOL_Seq_Calc1` and
  `Resolution_FOL` (2016–2018), alongside propositional resolution proof-complexity lower bounds
  already formalized in this repository in `PNP.DAGResolutionWidthSize` and
  `PNP.PigeonholeTreeResolution`. The present four-module development provides a self-contained
  Lean 4 formalization of Robinson (1965)'s unification MGU, Lifting Lemma with factoring,
  Herbrand's Theorem, first-order resolution soundness and completeness (for both binary
  resolution + factoring and simultaneous multi-literal subset resolution), and factoring /
  deductive-incompleteness sharpness, bridged directly to the repository's propositional
  resolution lower bounds and complexity modules.
- **Scope Notes:**
  - Input formulas are assumed to be in universally quantified clausal normal form (CNF);
    prenexing, Skolemization of existential quantifiers, and equational paramodulation /
    superposition are outside the scope of this formalization.
  - `foUnifyEqs` implements structural Robinson / Martelli–Montanari unification over explicit
    terms rather than linear-time DAG-sharing unification (Paterson–Wegman / Martelli–Montanari).
  - All four modules verify strictly within Lean's standard classical axiom set
    `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, kernel-checked proofs);
    `foUnifyEqs`, `foUnifyFuel`, `foUnifyAtomFuel`, `foUnifySet`, and `foUnifyAtomList` are
    computable, and the ground-to-propositional semantic bridge (`groundResDerives_sound`,
    `propCNF_unsat_iff_groundUnsat`) sits in `[propext, Quot.sound]`.

## References

- J. Herbrand, *Recherches sur la théorie de la démonstration*, PhD thesis, Université de Paris,
  1930.
- J. A. Robinson, *A machine-oriented logic based on the resolution principle*, *Journal of the
  ACM* **12**(1):23–41, January 1965, `doi:10.1145/321250.321253`.
- A. Schlichtkrull, *Formalization of the Resolution Calculus for First-Order Logic*, *Journal of
  Automated Reasoning* **61**(1–4):455–484, 2018 (Isabelle AFP `Resolution_FOL` / `FOL_Seq_Calc1`).
- E. Ben-Sasson and A. Wigderson, *Short proofs are narrow — resolution made simple*, *Journal of
  the ACM* **48**(2):149–169, 2001.
- P. Pudlák and R. Impagliazzo, *A lower bound for DLL algorithms for k-SAT*, SODA 2000.
-/

namespace PNP.FOLResolutionRobinson65Atlas

open PNP.Robinson65UnificationLiftingCore
open PNP.Robinson65HerbrandCompletenessCore
open PNP.Robinson65ResolutionTheorem
open PNP.PigeonholeTreeResolution (Lit Clause CNF phpCNF phpCNF_unsat TreeResTree DPLLTree
  emptyAssign treeRes_dpll_equivalence php_dpll_exp_lower_bound
  php_tree_resolution_exp_lower_bound)
open PNP.DAGResolutionWidthSize (DAGResProof gridTseitinCNF gridTseitin_unsat
  gridTseitin_dag_width_lower_bound gridTseitin_dag_resolution_lower_bound
  dagRes_not_polyBounded ParityExtendedResProof gridTseitin_parity_refutation_linear
  checkDAGResProof)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  checkProofBlueprint checkProofBlueprint_eval_nat primrecRel_proof_peano)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Propositional `CNF n` Embedding into Ground & First-Order Clausal Logic -/

/-- Compile a propositional literal `l : Lit n` into a nullary-predicate ground literal
`⟨l.sign, ⟨l.var.val, []⟩⟩`. -/
def propLitToGround {n : Nat} (l : Lit n) : GroundLit :=
  ⟨l.sign, ⟨l.var.val, []⟩⟩

/-- Compile a propositional clause `c : Clause n` into a `GroundClause`. -/
def propClauseToGround {n : Nat} (c : Clause n) : GroundClause :=
  c.map propLitToGround

/-- Compile a propositional `CNF n` into a finite list of `GroundClause`s. -/
def propCNFToGround {n : Nat} (cnf : CNF n) : List GroundClause :=
  cnf.map propClauseToGround

/-- Compile a propositional `CNF n` into a first-order `CNFSet` of ground clauses. -/
def propCNFToFO {n : Nat} (cnf : CNF n) : CNFSet :=
  fun C => C ∈ (propCNFToGround cnf).map GroundClause.toFOClause

/-- Extract a propositional assignment `Fin n → Bool` from any Herbrand interpretation `H`. -/
def assignOfHerbrand (n : Nat) (H : HerbrandInterp) : PNP.FiniteSearch.Assignment n :=
  fun v => H ⟨v.val, []⟩

/-- Lift a propositional assignment `a : Fin n → Bool` to a Herbrand interpretation. -/
def herbrandOfAssign {n : Nat} (a : PNP.FiniteSearch.Assignment n) : HerbrandInterp :=
  fun A => if h : A.pred < n then a ⟨A.pred, h⟩ else false

/-- Clause evaluation under `H` on `propClauseToGround c` equals propositional `c.eval`. -/
theorem propClauseToGround_eval {n : Nat} (H : HerbrandInterp) (c : Clause n) :
    GroundClause.eval H (propClauseToGround c) = c.eval (assignOfHerbrand n H) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [propClauseToGround, List.map_cons, GroundClause.eval, List.any_cons,
      PNP.PigeonholeTreeResolution.Clause.eval_cons]
    have hlit : (propLitToGround l).eval H = l.eval (assignOfHerbrand n H) := rfl
    rw [hlit]
    exact congrArg (fun b => l.eval (assignOfHerbrand n H) || b) ih

/-- CNF evaluation under `H` on `propCNFToGround cnf` equals propositional `cnf.eval`. -/
theorem propCNFToGround_eval {n : Nat} (H : HerbrandInterp) (cnf : CNF n) :
    GroundCNF.eval H (propCNFToGround cnf) = cnf.eval (assignOfHerbrand n H) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
    simp only [propCNFToGround, List.map_cons, GroundCNF.eval, List.all_cons,
      PNP.PigeonholeTreeResolution.CNF.eval]
    rw [propClauseToGround_eval]
    exact congrArg (fun b => c.eval (assignOfHerbrand n H) && b) ih

/-- `assignOfHerbrand n (herbrandOfAssign a) = a`. -/
theorem assignOfHerbrand_herbrandOfAssign {n : Nat} (a : PNP.FiniteSearch.Assignment n) :
    assignOfHerbrand n (herbrandOfAssign a) = a := by
  funext v
  simp [assignOfHerbrand, herbrandOfAssign, v.isLt]

/-- A propositional `CNF n` is unsatisfiable iff its compiled `propCNFToGround cnf` is
Herbrand-unsatisfiable (`GroundUnsat`). -/
theorem propCNF_unsat_iff_groundUnsat {n : Nat} (cnf : CNF n) :
    cnf.Unsatisfiable ↔ GroundUnsat (propCNFToGround cnf) := by
  constructor
  · intro hunsat H
    rw [propCNFToGround_eval]
    exact hunsat (assignOfHerbrand n H)
  · intro hgunsat a
    have h := hgunsat (herbrandOfAssign a)
    rw [propCNFToGround_eval, assignOfHerbrand_herbrandOfAssign] at h
    exact h

/-- Helper: grounding any embedded ground clause `C'.toFOClause` returns `C'` verbatim. -/
theorem groundClause_toFOClause_self (gσ : GroundSubst) (C' : GroundClause) :
    groundClause gσ (GroundClause.toFOClause C') = C' := by
  have hterm : ∀ t : GroundTerm, groundTerm gσ t.toFOTerm = t := by
    intro t
    induction t using GroundTerm.rec (motive_2 := fun args =>
        groundTerm.groundTermList gσ (GroundTerm.toFOTerm.toFOTermList args) = args) with
    | app f args ih => simp only [GroundTerm.toFOTerm, groundTerm, ih]
    | nil => rfl
    | cons hd tl ihHd ihTl =>
      simp only [GroundTerm.toFOTerm.toFOTermList, groundTerm.groundTermList, ihHd, ihTl]
  have hlit : ∀ l : GroundLit, groundLit gσ l.toFOLit = l := by
    intro l
    cases l with
    | mk pos a =>
      cases a with
      | mk p args =>
        simp only [GroundLit.toFOLit, GroundAtom.toFOAtom, groundLit, groundAtom, List.map_map,
          GroundLit.mk.injEq, GroundAtom.mk.injEq, true_and]
        have hmap : args.map (groundTerm gσ ∘ GroundTerm.toFOTerm) = args := by
          simpa [Function.comp_def, List.map_id'] using List.map_congr_left (fun t _ => hterm t)
        exact hmap
  simp only [groundClause, GroundClause.toFOClause, List.map_map]
  simpa [Function.comp_def, List.map_id'] using List.map_congr_left (fun l _ => hlit l)

/-- Exact equivalence bridging propositional CNF unsatisfiability (`PNP.PigeonholeTreeResolution`)
to both ground resolution (`GroundResDerives`) and Robinson's first-order resolution
(`FOResRefutes`). -/
theorem propCNF_unsat_iff_foResRefutes {n : Nat} (cnf : CNF n) :
    cnf.Unsatisfiable ↔
      GroundResDerives (propCNFToGround cnf) [] ∧ FOResRefutes (propCNFToFO cnf) := by
  constructor
  · intro hunsat
    have hgunsat : GroundUnsat (propCNFToGround cnf) :=
      (propCNF_unsat_iff_groundUnsat cnf).mp hunsat
    have hground : GroundResDerives (propCNFToGround cnf) [] :=
      ground_resolution_complete (propCNFToGround cnf) hgunsat
    have hinst : ∀ C' ∈ propCNFToGround cnf, IsGroundInstanceOfSet (propCNFToFO cnf) C' := by
      intro C' hC'
      refine ⟨GroundClause.toFOClause C', List.mem_map.mpr ⟨C', hC', rfl⟩,
              (fun _ => GroundTerm.app 0 []), ?_⟩
      exact (groundClause_toFOClause_self _ C').symm
    have hfoUnsat : UnsatClauseSet (propCNFToFO cnf) :=
      (robinson65_herbrand_theorem (propCNFToFO cnf)).mpr ⟨propCNFToGround cnf, hinst, hgunsat⟩
    exact ⟨hground, (robinson65_sound_and_complete (propCNFToFO cnf)).mpr hfoUnsat⟩
  · rintro ⟨hground, _⟩
    apply (propCNF_unsat_iff_groundUnsat cnf).mpr
    intro H
    cases hev : GroundCNF.eval H (propCNFToGround cnf)
    · rfl
    · exfalso
      have hnil := groundResDerives_sound hground H hev
      simp [GroundClause.eval] at hnil

/-! ## Section 2: Bridge 1 — `PNP.DAGResolutionWidthSize` (Completeness vs. `2^Ω(√N)` DAG Lower Bound) -/

/-- **Bridge 1 (`bridge_dag_resolution_completeness_vs_tseitin_lower_bound`):**
Directly connects Robinson (1965)'s resolution completeness with the repository's general DAG
Resolution proof-complexity lower bounds (`PNP.DAGResolutionWidthSize`):
1. Every `gridTseitinCNF m hm` (`m ≥ 2`) admits both a ground resolution refutation and a
   first-order resolution refutation (`GroundResDerives`, `FOResRefutes`);
2. Yet every general `DAGResProof` of `gridTseitinCNF m hm` requires width `≥ m ^ 3 / 9` and
   exponential size `≥ 2 ^ (m ^ 2 / 4096) = 2 ^ Ω(√N)`, so general DAG Resolution is not
   polynomially bounded (`dagRes_not_polyBounded`);
3. Whereas `ParityExtendedResProof` refutes `gridTseitinCNF m hm` in linear `≤ 2 * m ^ 4 + 1`
   steps (`gridTseitin_parity_refutation_linear`). -/
theorem bridge_dag_resolution_completeness_vs_tseitin_lower_bound :
    (∀ (m : Nat) (hm : 2 ≤ m),
      GroundResDerives (propCNFToGround (gridTseitinCNF m hm)) [] ∧
      FOResRefutes (propCNFToFO (gridTseitinCNF m hm))) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      m ^ 3 / 9 ≤ π.width ∧ 2 ^ (m ^ 2 / 4096) ≤ π.size) ∧
    (∀ c k : Nat, ∃ (m : Nat) (hm : 2 ≤ m) (x : List Bool),
      x = PNP.SATCertificate.encodeFormula (gridTseitinCNF m hm).toFormula ∧
      PNP.OptimalProofSystems.unSatWord x = true ∧
      ∀ pf : List Bool, checkDAGResProof x pf = true → c * (x.length + 1) ^ k < pf.length) ∧
    (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ π : ParityExtendedResProof (gridTseitinCNF m hm), π.size ≤ 2 * m ^ 4 + 1) :=
  ⟨fun m hm => (propCNF_unsat_iff_foResRefutes (gridTseitinCNF m hm)).mp (gridTseitin_unsat m hm).1,
   fun m hm π => ⟨gridTseitin_dag_width_lower_bound m hm π,
                  gridTseitin_dag_resolution_lower_bound m hm π⟩,
   dagRes_not_polyBounded,
   gridTseitin_parity_refutation_linear⟩

/-! ## Section 3: Bridge 2 — `PNP.PigeonholeTreeResolution` (Completeness vs. `2^n` PHP Lower Bound) -/

/-- **Bridge 2 (`bridge_pigeonhole_tree_resolution_completeness_vs_lower_bound`):**
Directly connects Robinson (1965)'s resolution completeness with the repository's exponential
`PHP(n + 1, n)` Tree-Resolution / DPLL lower bounds (`PNP.PigeonholeTreeResolution`):
1. Every `phpCNF n` admits both a ground resolution refutation and a first-order resolution
   refutation (`propCNF_unsat_iff_foResRefutes`);
2. Yet every Tree-Like Resolution refutation of `phpCNF n` requires `≥ 2 ^ n` leaves and size
   `≥ 2 ^ n` (`php_tree_resolution_exp_lower_bound`), and every DPLL refutation requires `≥ 2 ^ n`
   leaves (`php_dpll_exp_lower_bound`). -/
theorem bridge_pigeonhole_tree_resolution_completeness_vs_lower_bound :
    (∀ n : Nat,
      GroundResDerives (propCNFToGround (phpCNF n)) [] ∧
      FOResRefutes (propCNFToFO (phpCNF n))) ∧
    (∀ (n : Nat) (t : TreeResTree ((n + 1) * n)),
      t.isValid (phpCNF n) = true → t.rootClause = [] →
      2 ^ n ≤ t.leaves ∧ 2 ^ (n / 2) ≤ t.leaves ∧ 2 ^ n ≤ t.size) ∧
    (∀ (n : Nat) (d : DPLLTree ((n + 1) * n)),
      d.isValid (phpCNF n) (emptyAssign ((n + 1) * n)) = true →
      2 ^ n ≤ d.leaves ∧ 2 ^ (n / 2) ≤ d.leaves) :=
  ⟨fun n => (propCNF_unsat_iff_foResRefutes (phpCNF n)).mp (phpCNF_unsat n),
   php_tree_resolution_exp_lower_bound,
   php_dpll_exp_lower_bound⟩

/-! ## Section 4: Bridge 3 — `PNP.ComputablePeanoProof` (First-Order Resolution vs. PA Proof Checking) -/

/-- **Bridge 3 (`bridge_computable_peano_vs_robinson65_resolution`):**
Pairs Robinson (1965)'s first-order clausal refutation completeness and computable unification MGU
(`robinson65_sound_and_complete`, `robinson65_unification_mgu`) with primitive-recursive proof
verification in Peano Arithmetic (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`,
`checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_vs_robinson65_resolution :
    (∀ S : CNFSet, FOResRefutes S ↔ UnsatClauseSet S) ∧
    (∀ s t : FOTerm,
      ((∃ σ, foUnify s t = some σ) ↔ (∃ τ : FOSubst, applySubst τ s = applySubst τ t)) ∧
      (∀ σ, foUnify s t = some σ →
        IsMGU σ.toFn s t ∧ IsIdempotent σ.toFn ∧
        ∀ τ : FOSubst, applySubst τ s = applySubst τ t →
          ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u)) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨robinson65_sound_and_complete,
   robinson65_unification_mgu,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 5: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local-to-Global Reduction Contrast) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_herbrand_local_to_global`):**
Contrasts two fundamental local-to-global reductions in automated logic and complexity theory:
1. In Robinson (1965) / Herbrand (1930), global first-order unsatisfiability reduces to a finite
   unsatisfiable ground slice (`robinson65_herbrand_theorem`), and each local ground resolution
   step lifts back to first-order resolution + factoring (`robinson65_lifting_lemma`);
2. In `PSPACE`-complete `TQBF` self-reducibility (`PNP.SelfReduciblePSPACE`), passing all local
   3-call Bellman downward self-reduction tests (`qbfLocalTest`) certifies global correctness
   (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_herbrand_local_to_global :
    (∀ S : CNFSet,
      UnsatClauseSet S ↔
        ∃ S₀ : List GroundClause,
          (∀ C' ∈ S₀, IsGroundInstanceOfSet S C') ∧ GroundUnsat S₀) ∧
    (∀ (C₁ C₂ : FOClause) (σ₁ σ₂ : FOSubst) (A : FOAtom),
      ⟨true, A⟩ ∈ applySubstClause σ₁ C₁ →
      ⟨false, A⟩ ∈ applySubstClause σ₂ C₂ →
      ∃ R : FOClause,
        FOResolventWithFactoring C₁ C₂ R ∧
        ListEquiv (applySubstClause (combineSubst σ₁ σ₂) R)
          ((applySubstClause σ₁ C₁).filter (fun l => l != ⟨true, A⟩) ++
           (applySubstClause σ₂ C₂).filter (fun l => l != ⟨false, A⟩))) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨robinson65_herbrand_theorem,
   robinson65_lifting_lemma,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`robinson_1965_grand_atlas_synthesis`):**
Unites every flagship result of the Robinson (1965) formalization — unification MGU and
simultaneous multi-term unification, Robinson's Lifting Lemma, ground propositional resolution
completeness, Herbrand's Theorem, first-order soundness and refutation completeness (both
binary resolution + factoring and simultaneous subset resolution), factoring-indispensability
and deductive-incompleteness sharpness, concrete traces, and the propositional lower-bound
bridge — with the repository's constructive complexity core (`diagonalHardLang ∉ P/poly`). -/
theorem robinson_1965_grand_atlas_synthesis :
    -- (1) Robinson Unification MGU & Simultaneous Multi-Term Unification:
    ((∀ s t : FOTerm,
        ((∃ σ, foUnify s t = some σ) ↔ (∃ τ : FOSubst, applySubst τ s = applySubst τ t)) ∧
        (∀ σ, foUnify s t = some σ →
          IsMGU σ.toFn s t ∧ IsIdempotent σ.toFn ∧
          ∀ τ : FOSubst, applySubst τ s = applySubst τ t →
            ∀ u : FOTerm, applySubst τ (applySubst σ.toFn u) = applySubst τ u)) ∧
      (∀ ts : List FOTerm,
        ((∃ σ, foUnifySet ts = some σ) ↔
          (∃ τ : FOSubst, ∀ s ∈ ts, ∀ t ∈ ts, applySubst τ s = applySubst τ t)))) ∧
    -- (2) Lifting Lemma, Ground Completeness, & Herbrand's Theorem:
    ((∀ (C₁ C₂ : FOClause) (σ₁ σ₂ : FOSubst) (A : FOAtom),
        ⟨true, A⟩ ∈ applySubstClause σ₁ C₁ →
        ⟨false, A⟩ ∈ applySubstClause σ₂ C₂ →
        ∃ R : FOClause,
          FOResolventWithFactoring C₁ C₂ R ∧
          ListEquiv (applySubstClause (combineSubst σ₁ σ₂) R)
            ((applySubstClause σ₁ C₁).filter (fun l => l != ⟨true, A⟩) ++
             (applySubstClause σ₂ C₂).filter (fun l => l != ⟨false, A⟩))) ∧
      (∀ S₀ : List GroundClause, GroundUnsat S₀ → GroundResDerives S₀ []) ∧
      (∀ S : CNFSet, UnsatClauseSet S ↔
        ∃ S₀ : List GroundClause,
          (∀ C' ∈ S₀, IsGroundInstanceOfSet S C') ∧ GroundUnsat S₀)) ∧
    -- (3) First-Order Resolution Completeness (Binary + Factoring & Simultaneous Subset):
    ((∀ S : CNFSet, FOResRefutes S ↔ UnsatClauseSet S) ∧
      (∀ S : CNFSet, FORobinsonSubsetRefutes S ↔ UnsatClauseSet S)) ∧
    -- (4) Sharpness & Concrete Verification Traces:
    ((UnsatClauseSet factorWitnessCNF ∧
        ¬ PureBinaryResDerives factorWitnessCNF [] ∧
        FOResRefutes factorWitnessCNF) ∧
      (∃ (S : CNFSet) (C : FOClause), EntailsClause S C ∧ ¬ FOResDerives S C) ∧
      (foUnify sampleTermL sampleTermR = some sampleMGU ∧
        foUnify (.var 0) (.app 1 [.var 0]) = none ∧
        FOResRefutes syllogismCNF ∧
        FOResRefutes barberParadoxCNF)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨robinson65_unification_mgu, fun ts => (robinson65_unifySet_mgu ts).1⟩,
   ⟨robinson65_lifting_lemma, ground_resolution_complete, robinson65_herbrand_theorem⟩,
   ⟨robinson65_sound_and_complete, robinson65_subset_sound_and_complete⟩,
   ⟨factoring_indispensable_for_binary_resolution,
    resolution_refutation_complete_yet_deductively_incomplete.2,
    ⟨sample_unify_mgu_rfl, occurs_check_reject_rfl, syllogism_refuted, barber_paradox_refuted⟩⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`robinson_1965_four_barrier_bridge`):**
Pairs Robinson (1965)'s refutation completeness and factoring sharpness with the full
four-barrier complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem robinson_1965_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ S : CNFSet, FOResRefutes S ↔ UnsatClauseSet S) ∧
    (UnsatClauseSet factorWitnessCNF ∧ ¬ PureBinaryResDerives factorWitnessCNF []) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨robinson65_sound_and_complete,
   ⟨factorWitnessCNF_unsat, factorWitnessCNF_no_pureBinary_refutation⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.FOLResolutionRobinson65Atlas
