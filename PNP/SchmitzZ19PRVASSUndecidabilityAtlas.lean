/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmitzZ19PRVASSModelCore
import PNP.SchmitzZ19WeakMonotoneRelationsCore
import PNP.SchmitzZ19MinskyToPRVASSTheorem

/-!
# Schmitz–Zetzsche (RP 2019) One-Dimensional Pushdown VASS with Resets: Master Atlas

Top-level zero-Mathlib atlas packaging the complete formalization of Sylvain Schmitz and
Georg Zetzsche, *"Coverability Is Undecidable in One-Dimensional Pushdown Vector Addition
Systems with Resets"* (*13th International Conference on Reachability Problems (RP 2019)*,
LNCS 11674, pp. 193–201, `doi:10.1007/978-3-030-30806-3_15`, full version
`arXiv:1906.07069v1`, including Appendix A).

## Packaged Suites

1. **`PRVASSModelSuite` (`SchmitzZ19PRVASSModelCore`):**
   Stack-counter semantics for `Γ ∪ Γ̄ ∪ {+, -, r}`, equivalence between head-as-top and
   right-append stack conventions (`execSeq_reverse_iff`), iterated loop characterizations,
   reachability monotonicity, and first-exit phase decomposition.
2. **`WeakMonotoneAndGadgetsSuite` (`SchmitzZ19WeakMonotoneRelationsCore`):**
   Appendix A Lemma 3 and Proposition 2 (`R₁ ⋯ R_ℓ = R₁^→ ⋯ R_ℓ^→ ∩ R₁^← ⋯ R_ℓ^←`, including
   `ℓ = 0`), strict monotonicity of `R_{m_f}`, `R_{d_f}`, and `R_{t_f}`, Gödel encoding
   `2^c0 * 3^c1` and counter-draining word, and Equations `(1)` and `(2)` for all six Figure 1
   gadgets `M_f, M̄_f, D_f, D̄_f, T_f, T̄_f` (`f ∈ {2, 3}`).
3. **`UndecidabilityReductionSuite` (`SchmitzZ19MinskyToPRVASSTheorem`):**
   Clamped Minsky-to-NFA bridge with two-state counter drainer, well-formed `9`-symbol
   1-PRVASS compilation, exact bidirectional coverability equivalence, primitive-recursive
   computability of the compiler, and Theorem 1 (`¬ ComputablePred OneDimPRVASSCoverable` and
   `¬ REPred OneDimPRVASSCoverableᶜ`).
4. **`BoundaryAndNecessitySuite`:**
   Explicit witnesses certifying the necessity of strict monotonicity (refuting weak
   monotonicity and `f = 0`), the necessity of the final `reset` instruction (`r`) at every
   gadget exit, and the two-state counter drainer on machines halting with non-zero counters.
-/

set_option autoImplicit false

namespace PNP.SchmitzZ19PRVASSUndecidabilityAtlas

open PNP.SchmitzZ19PRVASSModelCore
open PNP.SchmitzZ19WeakMonotoneRelationsCore
open PNP.SchmitzZ19MinskyToPRVASSTheorem
open PNP.Minsky61

/-! ## Section 1: Packaged Verification Suites -/

/-- Suite 1: 1-PRVASS operational semantics, stack-direction equivalence, and structural
reachability lemmas. -/
structure PRVASSModelSuite : Prop where
  -- Exact equivalence between head-as-top (`execSeq`) and right-append (`execSeqRight`)
  -- stack conventions under `List.reverse`.
  stack_reverse_equiv :
    ∀ {Γ : Type} [DecidableEq Γ] (u : List (PRVASSInstr Γ)) (w w' : List Γ) (n n' : Nat),
      execSeq u (w.reverse, n) = some (w'.reverse, n') ↔
        execSeqRight u (w, n) = some (w', n')
  -- Exact characterization of iterated pop-and-increment instructions `z̄^p +^c`.
  pop_inc_spec :
    ∀ {Γ : Type} [DecidableEq Γ] (z : Γ) (p c : Nat) (w w' : List Γ) (n n' : Nat),
      execSeq (List.replicate p (.pop z) ++ List.replicate c .inc) (w, n) = some (w', n') ↔
        w = List.replicate p z ++ w' ∧ n' = n + c
  -- Exact characterization of decrement-and-push actions `- z`.
  dec_push_spec :
    ∀ {Γ : Type} [DecidableEq Γ] (z : Γ) (w w' : List Γ) (n n' : Nat),
      execSeq ([.dec, .push z] : List (PRVASSInstr Γ)) (w, n) = some (w', n') ↔
        n = n' + 1 ∧ w' = z :: w
  -- Reachability is monotone under inclusion of action lists.
  reach_mono :
    ∀ {V₁ V₂ : OneDimPRVASS}, (∀ a ∈ V₁.actions, a ∈ V₂.actions) →
      ∀ {c₁ c₂ : PRVASSConfig Nat Nat}, PRVASSReach V₁ c₁ c₂ → PRVASSReach V₂ c₁ c₂
  -- First-exit decomposition for step-counted runs leaving a state region `P`.
  first_exit :
    ∀ {V : OneDimPRVASS} {P : Nat → Prop} {k : Nat} {c₁ c₂ : PRVASSConfig Nat Nat},
      PRVASSReachN V k c₁ c₂ → P c₁.state → ¬ P c₂.state →
      ∃ k₁ k₂ c_in c_out,
        k₁ + 1 + k₂ = k ∧ PRVASSReachIn V P k₁ c₁ c_in ∧ PRVASSStep V c_in c_out ∧
        P c_in.state ∧ ¬ P c_out.state ∧ PRVASSReachN V k₂ c_out c₂

/-- Certificate for `PRVASSModelSuite`. -/
theorem prvassModelSuite_cert : PRVASSModelSuite where
  stack_reverse_equiv := execSeq_reverse_iff
  pop_inc_spec := execSeq_replicate_pop_inc_iff
  dec_push_spec := execSeq_dec_push_iff
  reach_mono := fun hsub _ _ h => prvassReach_mono hsub h
  first_exit := prvassReachN_first_exit

/-- Suite 2: Lemma 3, Proposition 2, Gödel encoding, and Figure 1 gadget Equations `(1)` and
`(2)`. -/
structure WeakMonotoneAndGadgetsSuite : Prop where
  -- Appendix A Lemma 3 for arbitrary finite sequences of strictly monotone relations.
  lemma3 :
    ∀ {Rs : List NatRel}, (∀ R ∈ Rs, StrictlyMonotone R) →
      ∀ {m n m' n' : Nat},
        relCompList (Rs.map weakFwd) m n → relCompList (Rs.map weakBwd) m' n' →
        (n' ≤ n → m' ≤ m) ∧ (n' < n → m' < m)
  -- Section 3.1 / Appendix A Proposition 2 (`R₁ ⋯ R_ℓ = R₁^→ ⋯ R_ℓ^→ ∩ R₁^← ⋯ R_ℓ^←`),
  -- including the empty-sequence `ℓ = 0` case.
  proposition2 :
    ∀ {Rs : List NatRel}, (∀ R ∈ Rs, StrictlyMonotone R) → ∀ m n : Nat,
      relCompList Rs m n ↔
        relCompList (Rs.map weakFwd) m n ∧ relCompList (Rs.map weakBwd) m n
  -- Strict monotonicity of multiplication (`f ≥ 1`), division (`f ≥ 1`), divisibility tests,
  -- and all six operations in `Δ`.
  arith_strict_monotone :
    (∀ f : Nat, 1 ≤ f → StrictlyMonotone (relMul f)) ∧
    (∀ f : Nat, 1 ≤ f → StrictlyMonotone (relDiv f)) ∧
    (∀ f : Nat, StrictlyMonotone (relTest f)) ∧
    (∀ x : DeltaOp, StrictlyMonotone (relOfOp x))
  -- Proposition 2 specialized to arbitrary operation words `u : List DeltaOp`.
  proposition2_words :
    ∀ (u : List DeltaOp) (m n : Nat),
      relCompList (u.map relOfOp) m n ↔
        relCompList (u.map (fun x => weakFwd (relOfOp x))) m n ∧
        relCompList (u.map (fun x => weakBwd (relOfOp x))) m n
  -- Gödel encoding injectivity and exact counter-draining word reducing `2^c0 * 3^c1` to `1`.
  godel_and_drainer :
    (∀ {a b a' b' : Nat}, godel2 a b = godel2 a' b' → a = a' ∧ b = b') ∧
    (∀ c0 c1 : Nat, relCompList ((drainWord c0 c1).map relOfOp) (godel2 c0 c1) 1)
  -- Equation `(1)`: exact specification of all forward Figure 1 gadgets `M_f`, `D_f`, `T_f`.
  figure1_eq1 :
    ∀ (x : DeltaOp) (u v : List DeltaOp) (m n : Nat),
      PRVASSReach (fwdGadgetSys x) ⟨0, mkStack u m, 0⟩ ⟨2, mkStack v n, 0⟩ ↔
        v = u ++ [x] ∧ weakFwd (relOfOp x) m n
  -- Equation `(2)`: exact specification of all backward Figure 1 gadgets `M̄_f`, `D̄_f`, `T̄_f`.
  figure1_eq2 :
    ∀ (x : DeltaOp) (u v : List DeltaOp) (m n : Nat),
      PRVASSReach (bwdGadgetSys x) ⟨0, mkStack u m, 0⟩ ⟨2, mkStack v n, 0⟩ ↔
        u = v ++ [x] ∧ weakBwd (relOfOp x) n m

/-- Certificate for `WeakMonotoneAndGadgetsSuite`. -/
theorem weakMonotoneAndGadgetsSuite_cert : WeakMonotoneAndGadgetsSuite where
  lemma3 := lemma3_weak_comparison
  proposition2 := proposition2_weak_sandwich
  arith_strict_monotone :=
    ⟨fun _ hf => strictlyMonotone_relMul hf, fun _ hf => strictlyMonotone_relDiv hf,
     strictlyMonotone_relTest, strictlyMonotone_relOfOp⟩
  proposition2_words := proposition2_deltaWord
  godel_and_drainer := ⟨godel2_injective, relCompList_drainWord_godel2⟩
  figure1_eq1 := fwdGadgetSys_eq1
  figure1_eq2 := bwdGadgetSys_eq2

/-- Suite 3: Full Minsky-to-1-PRVASS reduction, primitive-recursive compilation, and
Theorem 1 (undecidability of 1-PRVASS coverability). -/
structure UndecidabilityReductionSuite : Prop where
  -- Exact equivalence between `Minsky2CM` halting from `(0, 0, 0)` and acceptance by the
  -- clamped-plus-drainer NFA `A(M)`.
  minsky_iff_nfa :
    ∀ M : Minsky2CM,
      M ∈ TwoCounterHalting ↔
        ∃ u, MinskyNFARun M 0 u (M.prog.length + 2) ∧ relCompList (u.map relOfOp) 1 1
  -- Every compiled 1-PRVASS instance is well-formed over `9` stack symbols.
  compiled_wellFormed :
    ∀ M : Minsky2CM,
      (compileMinskyToPRVASS M).WellFormed ∧ (compileMinskyToPRVASS M).sys.numSymbols = 9
  -- Exact bidirectional coverability equivalence between `TwoCounterHalting` and
  -- `OneDimPRVASSCoverable`.
  coverable_iff :
    ∀ M : Minsky2CM, M ∈ TwoCounterHalting ↔ compileMinskyToPRVASS M ∈ OneDimPRVASSCoverable
  -- Primitive-recursive computability of the reduction `compileMinskyToPRVASS`.
  compiler_primrec : Primrec compileMinskyToPRVASS
  -- Theorem 1 (Schmitz and Zetzsche, 2019): 1-PRVASS coverability is undecidable and its
  -- complement is not recursively enumerable.
  theorem1_undecidable :
    ¬ ComputablePred OneDimPRVASSCoverable ∧ ¬ REPred OneDimPRVASSCoverableᶜ

/-- Certificate for `UndecidabilityReductionSuite`. -/
theorem undecidabilityReductionSuite_cert : UndecidabilityReductionSuite where
  minsky_iff_nfa := minskyHaltsFrom_iff_nfa
  compiled_wellFormed := fun M => ⟨compileMinskyToPRVASS_wellFormed M, rfl⟩
  coverable_iff := compileMinskyToPRVASS_coverable_iff
  compiler_primrec := primrec_compileMinskyToPRVASS
  theorem1_undecidable := schmitzZ19_oneDimPRVASSCoverable_undecidable

/-- Suite 4: Necessity and boundary witnesses for strict monotonicity, `f ≥ 1`, counter resets,
and the two-state counter drainer. -/
structure BoundaryAndNecessitySuite : Prop where
  -- Weak (non-strict) monotonicity is insufficient for Proposition 2.
  weak_monotone_insufficient :
    WeaklyMonotone counterexRelA ∧ WeaklyMonotone counterexRelB ∧
      relCompList ([counterexRelA, counterexRelB].map weakFwd) 0 0 ∧
      relCompList ([counterexRelA, counterexRelB].map weakBwd) 0 0 ∧
      ¬ relCompList [counterexRelA, counterexRelB] 0 0
  -- Factor `f = 0` fails strict monotonicity for `relMul`.
  zero_factor_not_strict_monotone : ¬ StrictlyMonotone (relMul 0)
  -- Omitting the final `reset` leaks counter `2` from `M_2` into `D_3` and falsely simulates
  -- division of `2` by `3`, whereas with `reset` `D_3` blocks at `(mkStack u 2, 0)`.
  reset_required :
    ∀ u : List DeltaOp,
      (PRVASSReach ⟨3, 9,
        [(0, [.pop symA, .inc, .inc], 0),
         (0, [.pop symHash, .push (symOp (.mul .two)), .push symHash], 1),
         (1, [.dec, .push symA], 1),
         (1, [], 2)]⟩
        ⟨0, mkStack [] 1, 0⟩ ⟨2, mkStack [.mul .two] 0, 2⟩) ∧
      (PRVASSReach (fwdGadgetSys (.div .three))
        ⟨0, mkStack [.mul .two] 0, 2⟩ ⟨2, mkStack [.mul .two, .div .three] 1, 0⟩) ∧
      (∀ w k, ¬ PRVASSReach (fwdGadgetSys (.div .three)) ⟨0, mkStack u 2, 0⟩ ⟨2, w, k⟩)
  -- Two-state counter-drainer witness on `[.inc 0 1, .halt]`, halting at `(1, 0)`.
  drainer_witness :
    let M : Minsky2CM := ⟨[.inc 0 1, .halt]⟩
    M ∈ TwoCounterHalting ∧
      compileMinskyToPRVASS M ∈ OneDimPRVASSCoverable ∧
      ¬ relMul 2 1 1

/-- Certificate for `BoundaryAndNecessitySuite`. -/
theorem boundaryAndNecessitySuite_cert : BoundaryAndNecessitySuite where
  weak_monotone_insufficient := counterexample_weak_monotone_breaks_proposition2
  zero_factor_not_strict_monotone := not_strictlyMonotone_relMul_zero
  reset_required := reset_necessity_counterexample
  drainer_witness := drainer_witness_nonzero_halt

/-! ## Section 2: Master Atlas Theorem and Direct Headline Exports -/

/-- Master bundled certificate combining all four suites of the Schmitz–Zetzsche (2019)
formalization. -/
structure SchmitzZ19PRVASSUndecidabilityMaster : Prop where
  -- 1-PRVASS transition semantics and reachability suite.
  model : PRVASSModelSuite
  -- Lemma 3, Proposition 2, Gödel encoding, and Figure 1 gadgets suite.
  weakMonotoneAndGadgets : WeakMonotoneAndGadgetsSuite
  -- Minsky-to-1-PRVASS reduction and Theorem 1 undecidability suite.
  undecidability : UndecidabilityReductionSuite
  -- Necessity and boundary counterexamples suite.
  boundaryAndNecessity : BoundaryAndNecessitySuite

/-- **Master Atlas Certificate (`schmitzZ19_prvass_undecidability_atlas`):** certifies all
results of Schmitz and Zetzsche (RP 2019 / `arXiv:1906.07069v1`), including Appendix A. -/
theorem schmitzZ19_prvass_undecidability_atlas : SchmitzZ19PRVASSUndecidabilityMaster where
  model := prvassModelSuite_cert
  weakMonotoneAndGadgets := weakMonotoneAndGadgetsSuite_cert
  undecidability := undecidabilityReductionSuite_cert
  boundaryAndNecessity := boundaryAndNecessitySuite_cert

/-- Direct headline export of **Theorem 1** (Schmitz and Zetzsche, RP 2019): coverability in
one-dimensional pushdown VASS with resets is undecidable. -/
theorem theorem1_oneDimPRVASSCoverable_undecidable :
    ¬ ComputablePred OneDimPRVASSCoverable :=
  schmitzZ19_oneDimPRVASSCoverable_undecidable.1

/-- Direct headline export of **Proposition 2** (Schmitz and Zetzsche, RP 2019, Appendix A). -/
theorem proposition2_strict_monotone_sandwich {Rs : List NatRel}
    (hRs : ∀ R ∈ Rs, StrictlyMonotone R) (m n : Nat) :
    relCompList Rs m n ↔
      relCompList (Rs.map weakFwd) m n ∧ relCompList (Rs.map weakBwd) m n :=
  proposition2_weak_sandwich hRs m n

/-- Direct headline export of **Lemma 3** (Schmitz and Zetzsche, RP 2019, Appendix A). -/
theorem lemma3_strict_monotone_comparison {Rs : List NatRel}
    (hRs : ∀ R ∈ Rs, StrictlyMonotone R) {m n m' n' : Nat}
    (hfwd : relCompList (Rs.map weakFwd) m n) (hbwd : relCompList (Rs.map weakBwd) m' n') :
    (n' ≤ n → m' ≤ m) ∧ (n' < n → m' < m) :=
  lemma3_weak_comparison hRs hfwd hbwd

/-- Direct headline export of Figure 1 gadget Equations `(1)` and `(2)` for all `x ∈ Δ`. -/
theorem figure1_gadgets_eq1_eq2 (x : DeltaOp) (u v : List DeltaOp) (m n : Nat) :
    (PRVASSReach (fwdGadgetSys x) ⟨0, mkStack u m, 0⟩ ⟨2, mkStack v n, 0⟩ ↔
      v = u ++ [x] ∧ weakFwd (relOfOp x) m n) ∧
    (PRVASSReach (bwdGadgetSys x) ⟨0, mkStack u m, 0⟩ ⟨2, mkStack v n, 0⟩ ↔
      u = v ++ [x] ∧ weakBwd (relOfOp x) n m) :=
  ⟨fwdGadgetSys_eq1 x u v m n, bwdGadgetSys_eq2 x u v m n⟩

end PNP.SchmitzZ19PRVASSUndecidabilityAtlas
