/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.WF94RefStoreAndSyntaxCore
import PNP.WF94ProgressPreservationCore
import PNP.WF94ValueRestrictionAndSoundnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Syntactic Type Soundness for ML with Mutable References (Wright & Felleisen 1994 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Andrew K. Wright and
Matthias Felleisen, *"A Syntactic Approach to Type Soundness"*, *Information and Computation*
**115**(1):38–94 (November 1994), `doi:10.1006/inco.1994.1093`, together with Landin's-knot
non-termination under mutable references, concrete runtime-crash sharpness showing the
unsoundness of unrestricted polymorphic `let`, kernel-verified execution traces, and five live
cross-module bridges across the repository:

1. **Syntax, Store Typings, Evaluation Contexts & Operational Semantics
   (`PNP.WF94RefStoreAndSyntaxCore`):**
   - Call-by-value polymorphic ML with mutable reference cells (`Ty`, `TyScheme`, `Ctx`,
     `StoreTy`, `Expr`, `seqE`), distinguishing closed runtime values `IsVal` (`loc ℓ` IS a
     value; `ref v` is NOT a value) from Value-Restriction syntactic values `IsSyntacticVal`.
   - Complete de Bruijn type-shifting/substitution and term-renaming/substitution algebras,
     monotonic store-typing extension (`StoreTyExt`), and parametric well-typed stores
     (`StoreWellTypedBy`).
   - Felleisen-style evaluation contexts (`EvalCtx`, `EvalCtx.Valid`, `EvalCtx.plug`,
     `EvalCtx.comp`), head reductions (`HeadStep`), evaluation-context semantics (`StepCtx`),
     and structural small-step semantics (`Step`), proved **exactly equivalent**
     (`step_iff_stepCtx`).
   - **Unique Evaluation-Context Decomposition** (`unique_evalCtx_decomp`), **Determinism**
     (`step_deterministic`), **Wright–Felleisen Configuration Trichotomy**
     (`wf94_config_trichotomy`, `isStuck_iff_isFaulty`), and a structurally recursive
     computable stepper (`stepDetExpr`, `stepDet?`, `evalFuel`, `evalSteps?`) proved sound and
     complete against `Step`.
2. **Value-Restricted Typing, Replacement, Progress & Preservation
   (`PNP.WF94ProgressPreservationCore`):**
   - Value-Restricted typing judgment `HasType Γ st e τ` generalizing type variables in
     `letVal` solely when `IsSyntacticVal e₁`, while binding effectful expressions via
     monomorphic `letMono`, paired with `StoreWellTyped st μ`.
   - Store-typing weakening (`hasType_store_ext`), context renaming/weakening (`hasType_ren`,
     `hasType_weaken`), parallel type substitution (`hasType_tySubst`, `hasType_inst`),
     polymorphic value substitution (`hasType_subst`, `hasType_subst0`), canonical forms, and
     the **Wright–Felleisen Replacement Lemma** (`evalCtx_typing_decomp`).
   - **Flagship Theorem 1**: **Progress** (`wf94_progress`) and **Subject Reduction /
     Preservation** (`wf94_preservation_ctx`, `wf94_preservation`) under monotonic
     store-typing extensions `StoreTyExt st st'`.
3. **Multi-Step Soundness, Landin's Knot & Value-Restriction Sharpness
   (`PNP.WF94ValueRestrictionAndSoundnessTheorem`):**
   - **Flagship Theorem 2 (`wf94_preservation_star`, `wf94_type_soundness`,
     `wf94_type_soundness_full`):** *"Well-typed programs cannot go wrong"* — every reachable
     configuration from a closed well-typed state is well-typed under an extended store typing,
     free of stuck and faulty states, and satisfies canonical forms upon reaching a value.
   - **Landin's Knot (`landinKnot`):** Well-typed even in purely monomorphic STLC+Ref
     (`hasMonoType_landinKnot`, `hasType_landinKnot`), yet enters an exact 2-step reduction
     cycle (`landinLoop_two_step_cycle`), proving **Strong and Weak Normalization FAIL** with
     mutable references (`landinKnot_not_sn`, `landinKnot_diverges`) while Type Soundness
     continues to hold (`landinKnot_never_stuck`).
   - **Flagship Theorem 3 (`unrestricted_let_unsound`):** Dropping `IsSyntacticVal` in
     `HasTypeUnrestricted` admits Wright & Felleisen's classic polymorphic reference
     counterexample (`wf94Counterexample`, plus `wf94SuccBoolCounterexample`), which reduces in
     finitely many steps to a stuck runtime type crash (`if 0 then false else true`,
     `succ true`) yet is cleanly rejected at every type by Value-Restricted `HasType`.
   - **Kernel-Verified Concrete Traces (`wf94_kernel_verified_traces`):** Eight `decide`/`rfl`
     witnesses covering polymorphic value instantiation, cell allocation/mutation/dereference,
     Landin's knot cycling, and both unrestricted-`let` crashes.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Constructs an explicit monomorphically well-typed
     heap-allocation family `allocChain n` creating stores of arbitrary length `n`, compiles
     bounded power-of-two unary heap-size witnesses into exact DFAs via
     `FiniteAutomata.compile` / `decideWord`, and proves the unbounded language
     `heapPowTwoLang = { 1^{2^k} | k ∈ ℕ }` realized by `allocChain (2 ^ k)` is **non-regular**
     (`heapPowTwoLang_not_regular`, `bridge_finite_automata_wf94_heap`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano arithmetic
     proof checking (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`,
     `primrecRel_proof_peano`) with Wright–Felleisen Progress, Preservation, Type Soundness,
     and the Landin's-knot non-termination boundary contrasting total `PR` verification against
     stateful general recursion (`bridge_peano_proof_checker_vs_wf94`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM.eval`) into closed well-typed
     heap-backed ML+Ref programs `encodeRefBool`, proving exact small-step evaluation to
     `.boolLit (evalQBF qs f)` alongside `APTIME = PSPACE` simulations
     (`bridge_cks_alternation_vs_wf94`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects Value-Restriction sharpness
     (`wf94Counterexample_*`, `unrestricted_let_unsound`), operational equivalence
     (`step_iff_stepCtx`), and unique context decomposition (`unique_evalCtx_decomp`) with
     `PSPACE`-complete `TQBF` local-test self-reducibility (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`) (`bridge_self_reducible_pspace_vs_wf94`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Wright & Felleisen (1994)
     syntactic soundness, Landin's-knot non-termination, and Value-Restriction sharpness suite
     with the repository's unconditional constructive separations and consistency-conditional
     four-barrier synthesis (`wright_felleisen_1994_grand_atlas_synthesis`,
     `wright_felleisen_1994_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Disclosures

- **Historical Lineage:** Hindley–Milner type inference and `let`-polymorphism were introduced
  by Milner (1978); the unsoundness interaction with mutable reference cells was analyzed via
  imperative type variables by Tofte (1990), resolved syntactically via Progress + Preservation
  and the Value Restriction by Wright and Felleisen (1994, `doi:10.1006/inco.1994.1093`) and
  Wright (1995), and later refined by Garrigue's relaxed value restriction (2004). Landin's
  knot for encoding recursion via mutable state is due to Peter Landin (1964). Standard
  textbook presentations appear in Pierce (*Types and Programming Languages*).
- **Existing Formalizations:** Small-step Progress + Preservation for STLC and ML with mutable
  references, store typings, and the Value Restriction have been formalized previously in
  Coq/Rocq (*Software Foundations* and POPLmark-adjacent developments), Isabelle/HOL, and Lean.
- **Honest Scope Notes:**
  1. Our typing relation `HasType` formalizes the core call-by-value polymorphic ML+References
     calculus with syntactic Value Restriction (`IsSyntacticVal`) and monotonic store typings.
     Other language extensions treated in Wright & Felleisen (1994) — notably exceptions
     (`raise`/`handle`), first-class continuations (`callcc`), Tofte's imperative type
     variables, and Garrigue's covariance-based relaxed value restriction — are outside the
     scope of this four-module development.
  2. Our Landin's-knot proof establishes failure of strong and weak normalization (`¬ SNConfig`
     and `¬ Terminates`) for monomorphic STLC+Ref via a concrete 2-step cycle; full
     Turing-completeness (simulating arbitrary partial recursive functions in STLC+Ref) is
     historical context rather than a theorem formalized here.

## References

- A. K. Wright and M. Felleisen, *A Syntactic Approach to Type Soundness*, *Information and
  Computation* **115**(1):38–94, November 1994, `doi:10.1006/inco.1994.1093`.
- A. K. Wright, *Simple Imperative Polymorphism*, *LISP and Symbolic Computation*
  **8**(4):343–355, 1995.
- R. Milner, *A theory of type polymorphism in programming*, *Journal of Computer and System
  Sciences* **17**(3):348–375, 1978.
- M. Tofte, *Type inference for polymorphic references*, *Information and Computation*
  **89**(1):1–34, 1990.
- B. C. Pierce, *Types and Programming Languages*, MIT Press, 2002.
-/

namespace PNP.SyntacticTypeSoundnessWF94Atlas

open PNP.WF94RefStoreAndSyntaxCore
open PNP.WF94ProgressPreservationCore
open PNP.WF94ValueRestrictionAndSoundnessTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  primrecPred_proof_peano primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Unbounded Heap Growth & Non-Regularity) -/

/-- Closed ML+Ref program `allocChain n` that allocates `n` distinct mutable `Nat` cells in
sequence and returns `()`. -/
def allocChain : Nat → Expr
  | 0 => .unitLit
  | n + 1 => seqE (.ref (.natLit n)) (allocChain n)

/-- `allocChain n` is closed and well-typed at `Unit` even in monomorphic STLC+Ref. -/
theorem hasMonoType_allocChain (n : Nat) : HasMonoType [] [] (allocChain n) .unit := by
  induction n with
  | zero => exact .unitLit
  | succ k ih =>
    unfold allocChain seqE
    apply HasMonoType.letMono (τ₁ := .ref .nat) (.ref (.natLit k))
    have hren : ∀ (Γ : List Ty) (st : StoreTy) (e : Expr) (τ σ : Ty),
        HasMonoType Γ st e τ → HasMonoType (σ :: Γ) st (renExpr Nat.succ e) τ := by
      intro Γ st e τ σ ht
      have hgen : ∀ {Γ₁ Γ₂ : List Ty} {st : StoreTy} {ξ : Nat → Nat} {e : Expr} {τ : Ty},
          HasMonoType Γ₁ st e τ →
          (∀ x τ', Γ₁[x]? = some τ' → Γ₂[ξ x]? = some τ') →
          HasMonoType Γ₂ st (renExpr ξ e) τ := by
        intro Γ₁ Γ₂ st ξ e τ ht hξ
        induction ht generalizing Γ₂ ξ with
        | var hx => exact .var (hξ _ _ hx)
        | unitLit => exact .unitLit
        | boolLit b => exact .boolLit b
        | natLit m => exact .natLit m
        | succ _ ih' => exact .succ (ih' hξ)
        | lam _ ih' =>
          refine .lam (ih' (fun x τ' hx => ?_))
          cases x with
          | zero => exact hx
          | succ m => exact hξ m τ' hx
        | app _ _ ih₁ ih₂ => exact .app (ih₁ hξ) (ih₂ hξ)
        | ifE _ _ _ ihc iht ihf => exact .ifE (ihc hξ) (iht hξ) (ihf hξ)
        | ref _ ih' => exact .ref (ih' hξ)
        | deref _ ih' => exact .deref (ih' hξ)
        | assign _ _ ih₁ ih₂ => exact .assign (ih₁ hξ) (ih₂ hξ)
        | loc hℓ => exact .loc hℓ
        | letMono _ _ ih₁ ih₂ =>
          refine .letMono (ih₁ hξ) (ih₂ (fun x τ' hx => ?_))
          cases x with
          | zero => exact hx
          | succ m => exact hξ m τ' hx
      exact hgen ht (fun _ _ hx => hx)
    exact hren [] [] (allocChain k) .unit (.ref .nat) ih

/-- `allocChain n` is well-typed at `Unit` under Value-Restricted `HasType`. -/
theorem hasType_allocChain (n : Nat) : HasType [] [] (allocChain n) .unit :=
  hasMonoType_implies_hasType (hasMonoType_allocChain n)

/-- Executing `(allocChain n, μ)` terminates at `.unitLit` while strictly growing the store
length by `n` newly allocated cells. -/
theorem allocChain_grows_store (n : Nat) (μ : Store) :
    ∃ μ' : Store, StepStar (allocChain n, μ) (.unitLit, μ') ∧ μ'.length = μ.length + n := by
  induction n generalizing μ with
  | zero => exact ⟨μ, .refl _, by omega⟩
  | succ k ih =>
    have hs1 : Step (allocChain (k + 1), μ)
        (.letE (.loc μ.length) (renExpr Nat.succ (allocChain k)), μ ++ [.natLit k]) :=
      .letCong (.head (.refAlloc rfl))
    have hs2 : Step (.letE (.loc μ.length) (renExpr Nat.succ (allocChain k)), μ ++ [.natLit k])
        (allocChain k, μ ++ [.natLit k]) := by
      have h := Step.head (.letBeta (v := .loc μ.length) (e₂ := renExpr Nat.succ (allocChain k))
        (μ := μ ++ [.natLit k]) rfl)
      simpa [subst0_ren_succ] using h
    obtain ⟨μ', hrest, hlen⟩ := ih (μ ++ [.natLit k])
    refine ⟨μ', .step hs1 (.step hs2 hrest), ?_⟩
    simp only [List.length_append, List.length_singleton] at hlen
    omega

/-- Unary language of power-of-two heap-allocation sizes `{ 1^{2^k} | k ∈ ℕ }` realized by
running `allocChain (2 ^ k)` from the empty heap. -/
def heapPowTwoLang : Language Bool :=
  { w | ∃ k : Nat, w = List.replicate (2 ^ k) true }

-- Helper: `n < 2 ^ n` for all `n : Nat`.
private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- The unbounded power-of-two heap-size language `heapPowTwoLang` realized by `allocChain (2 ^ k)`
is **non-regular**: no finite-state `DFA Bool Q` accepts it. -/
theorem heapPowTwoLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = heapPowTwoLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val true)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hord : ∃ a b : Nat, a < b ∧ b ≤ q ∧
      D.eval (List.replicate a true) = D.eval (List.replicate b true) := by
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ⟨i.val, j.val, hlt, Nat.lt_succ_iff.mp j.isLt, hfeq⟩
    · exact absurd (Fin.ext heq) hij
    · exact ⟨j.val, i.val, hgt, Nat.lt_succ_iff.mp i.isLt, hfeq.symm⟩
  obtain ⟨a, b, hab, hbq, heval_ab⟩ := hord
  let p := b - a
  have hp_pos : 1 ≤ p := by omega
  have hp_le_q : p ≤ q := by omega
  let k := q + 1
  have hq_lt_pow : q < 2 ^ k := by
    have h1 : k < 2 ^ k := nat_lt_two_pow k
    omega
  have ha_le : a ≤ 2 ^ k := by omega
  have hw_mem : List.replicate (2 ^ k) true ∈ D.accepts := by
    rw [hacc]
    exact ⟨k, rfl⟩
  have hsplit1 : List.replicate (2 ^ k) true =
      List.replicate a true ++ List.replicate (2 ^ k - a) true := by
    rw [← List.replicate_add, Nat.add_sub_of_le ha_le]
  have hsplit2 : List.replicate (2 ^ k + p) true =
      List.replicate b true ++ List.replicate (2 ^ k - a) true := by
    rw [← List.replicate_add]
    congr 1
    omega
  have heval_eq :
      D.eval (List.replicate (2 ^ k + p) true) = D.eval (List.replicate (2 ^ k) true) := by
    rw [hsplit2, hsplit1]
    change D.evalFrom D.start (List.replicate b true ++ List.replicate (2 ^ k - a) true) =
      D.evalFrom D.start (List.replicate a true ++ List.replicate (2 ^ k - a) true)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (D.eval (List.replicate b true)) _ =
      D.evalFrom (D.eval (List.replicate a true)) _
    rw [heval_ab]
  have hpump_mem : List.replicate (2 ^ k + p) true ∈ D.accepts := by
    change D.eval (List.replicate (2 ^ k + p) true) ∈ D.accept
    rw [heval_eq]
    exact hw_mem
  rw [hacc] at hpump_mem
  rcases hpump_mem with ⟨m, hm⟩
  have hlen := congrArg List.length hm
  simp only [List.length_replicate] at hlen
  have hkm : k + 1 ≤ m := by
    by_contra hlt
    have hle : m ≤ k := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  have hpow_ge : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 0 < 2) hkm
  rw [Nat.pow_succ] at hpow_ge
  omega

/-- Finite list of unary power-of-two heap-allocation witnesses `[1^{2^0}, ..., 1^{2^{N-1}}]`. -/
def heapGrowthWitnesses (N : Nat) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate (2 ^ k) true)

/-- **Bridge 1 (`bridge_finite_automata_wf94_heap`):**
Unites exact finite-automaton compilation of bounded heap-size witnesses via
`FiniteAutomata.compile` / `decideWord`, type-safe unbounded heap allocation via
`allocChain (2 ^ k)`, and non-regularity of the unbounded heap-size language
`heapPowTwoLang`. -/
theorem bridge_finite_automata_wf94_heap (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (heapGrowthWitnesses N)).accepts ↔ input ∈ heapGrowthWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (heapGrowthWitnesses N) input = true ↔ input ∈ heapGrowthWitnesses N) ∧
    (∀ k : Nat, HasType [] [] (allocChain (2 ^ k)) .unit ∧
      ∃ μ' : Store, StepStar (allocChain (2 ^ k), []) (.unitLit, μ') ∧ μ'.length = 2 ^ k) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = heapPowTwoLang) :=
  ⟨compile_accepts (heapGrowthWitnesses N),
   decideWord_iff (heapGrowthWitnesses N),
   fun k => ⟨hasType_allocChain (2 ^ k), by
     obtain ⟨μ', hs, hlen⟩ := allocChain_grows_store (2 ^ k) []
     exact ⟨μ', hs, by simpa using hlen⟩⟩,
   heapPowTwoLang_not_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Total `PR` Checking vs. Stateful Soundness) -/

/-- **Bridge 2 (`bridge_peano_proof_checker_vs_wf94`):**
Pairs primitive-recursive Peano arithmetic proof checking (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`) with Wright–Felleisen Progress,
Preservation, Multi-Step Type Soundness, and Landin's-knot non-termination — contrasting total
primitive-recursive proof verification against well-typed stateful non-termination that
nevertheless excludes all runtime type faults. -/
theorem bridge_peano_proof_checker_vs_wf94 :
    (∀ {st e μ τ}, HasType [] st e τ → StoreWellTyped st μ →
      IsVal e ∨ ∃ e' μ', Step (e, μ) (e', μ')) ∧
    (∀ {st e e' μ μ' τ}, HasType [] st e τ → StoreWellTyped st μ → Step (e, μ) (e', μ') →
      ∃ st', StoreTyExt st st' ∧ HasType [] st' e' τ ∧ StoreWellTyped st' μ') ∧
    (∀ {st e e' μ μ' τ}, HasType [] st e τ → StoreWellTyped st μ → StepStar (e, μ) (e', μ') →
      ¬ IsStuck e' μ') ∧
    (HasMonoType [] [] landinKnot .unit ∧ ¬ SNConfig (landinKnot, []) ∧
      ¬ Terminates (landinKnot, []) ∧
      ∀ e' μ', StepStar (landinKnot, []) (e', μ') → ¬ IsStuck e' μ') ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨fun ht hwt => wf94_progress ht hwt,
   fun ht hwt hs => wf94_preservation ht hwt hs,
   fun ht hwt hs => wf94_type_soundness ht hwt hs,
   ⟨hasMonoType_landinKnot, landinKnot_not_sn, landinKnot_diverges,
    fun _ _ hs => landinKnot_never_stuck hs⟩,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Heap-Backed Booleans & `APTIME = PSPACE`) -/

/-- Heap-backed ML+Ref encoding of a Boolean value `b`: allocates a fresh cell holding `b`
and dereferences it (`let r = ref b in !r`). -/
def encodeRefBool (b : Bool) : Expr :=
  .letE (.ref (.boolLit b)) (.deref (.var 0))

/-- `encodeRefBool b` is closed and well-typed at `Bool` under Value-Restricted `HasType`. -/
theorem hasType_encodeRefBool (b : Bool) : HasType [] [] (encodeRefBool b) .bool := by
  unfold encodeRefBool
  apply HasType.letMono (τ₁ := .ref .bool) (.ref (.boolLit b))
  apply HasType.deref
  have h := HasType.var (Γ := [TyScheme.mono (.ref .bool)]) (st := [])
    (x := 0) (sc := TyScheme.mono (.ref .bool)) (ts := []) rfl rfl
  simpa [instScheme_mono] using h

/-- Operational faithfulness of `encodeRefBool b`: in exactly 3 small steps, it allocates
location `0` with `b`, binds `loc 0`, and dereferences it to `.boolLit b`. -/
theorem encodeRefBool_eval (b : Bool) :
    StepStar (encodeRefBool b, []) (.boolLit b, [.boolLit b]) := by
  have hs1 : Step (encodeRefBool b, [])
      (.letE (.loc 0) (.deref (.var 0)), [.boolLit b]) :=
    .letCong (.head (.refAlloc rfl))
  have hs2 : Step (.letE (.loc 0) (.deref (.var 0)), [.boolLit b])
      (.deref (.loc 0), [.boolLit b]) :=
    .head (.letBeta rfl)
  have hs3 : Step (.deref (.loc 0), [.boolLit b]) (.boolLit b, [.boolLit b]) :=
    .head (.derefLoc rfl)
  exact .step hs1 (.step hs2 (.step hs3 (.refl _)))

/-- **Bridge 3 (`bridge_cks_alternation_vs_wf94`):**
Faithfully embeds Boolean answers of the Chandra–Kozen–Stockmeyer alternating `QBF` machine
(`qbfATM.eval`) into closed well-typed ML+Ref heap-allocating programs (`encodeRefBool`),
proving type safety and exact evaluation to `.boolLit (evalQBF qs f)` alongside
`APTIME = PSPACE` simulations (`aptime_pspace_simulations`). -/
theorem bridge_cks_alternation_vs_wf94 :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      HasType [] [] (encodeRefBool (qbfATM.eval qs.length ⟨qs, f⟩)) .bool ∧
      StepStar (encodeRefBool (qbfATM.eval qs.length ⟨qs, f⟩), [])
        (.boolLit (evalQBF qs f), [.boolLit (evalQBF qs f)]) ∧
      ∀ e' μ', StepStar (encodeRefBool (qbfATM.eval qs.length ⟨qs, f⟩), []) (e', μ') →
        ¬ IsStuck e' μ') ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f => by
      refine ⟨hasType_encodeRefBool _, ?_, fun _ _ hs =>
        wf94_soundness_closed_empty (hasType_encodeRefBool _) hs⟩
      rw [qbfATM_eval qs f]
      exact encodeRefBool_eval (evalQBF qs f),
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Value-Restriction Sharpness vs. `TQBF`) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_wf94`):**
Unites Wright–Felleisen's evaluation-context equivalence (`step_iff_stepCtx`), unique context
decomposition (`unique_evalCtx_decomp`), configuration trichotomy (`wf94_config_trichotomy`),
and Value-Restriction sharpness (`unrestricted_let_unsound`,
`wf94Counterexample_rejected_by_value_restriction`) with `PSPACE`-complete `TQBF` local-test
self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_wf94 :
    (∀ c c' : Config, Step c c' ↔ StepCtx c c') ∧
    (∀ {E₁ E₂ : EvalCtx} {r₁ r₂ : Expr} {μ : Store} {c₁ c₂ : Config},
      E₁.Valid → E₂.Valid →
      HeadStep (r₁, μ) c₁ → HeadStep (r₂, μ) c₂ →
      E₁.plug r₁ = E₂.plug r₂ → E₁ = E₂ ∧ r₁ = r₂) ∧
    (HasTypeUnrestricted [] [] wf94Counterexample .nat ∧
      StepStar (wf94Counterexample, []) (wf94StuckExpr, [wf94NotFn]) ∧
      IsStuck wf94StuckExpr [wf94NotFn] ∧
      ∀ τ : Ty, ¬ HasType [] [] wf94Counterexample τ) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨step_iff_stepCtx,
   fun hE₁ hE₂ hr₁ hr₂ heq => unique_evalCtx_decomp hE₁ hE₂ hr₁ hr₂ heq,
   ⟨wf94Counterexample_unrestricted_typed,
    wf94Counterexample_reaches_stuck.1,
    wf94Counterexample_reaches_stuck.2.1,
    wf94Counterexample_rejected_by_value_restriction⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`wright_felleisen_1994_grand_atlas_synthesis`):**
Unites all flagship theorems of the Wright & Felleisen (1994) syntactic type-soundness
formalization — evaluation-context operational equivalence, unique context decomposition,
Progress, Subject Reduction / Preservation with monotonic store typings, multi-step Type
Soundness, Landin's-knot non-termination in monomorphic STLC+Ref, unrestricted-`let`
runtime-crash counterexample & Value-Restriction sharpness, kernel-verified `decide` traces,
and non-regularity of power-of-two heap-allocation sizes — with the repository's unconditional
constructive complexity separation. -/
theorem wright_felleisen_1994_grand_atlas_synthesis :
    -- (1) Evaluation-context operational semantics equivalence & determinism:
    ((∀ c c' : Config, Step c c' ↔ StepCtx c c') ∧
      (∀ {c c₁ c₂ : Config}, Step c c₁ → Step c c₂ → c₁ = c₂)) ∧
    -- (2) Flagship Theorem 1: Progress and Preservation with Monotonic Store Typings:
    ((∀ {st e μ τ}, HasType [] st e τ → StoreWellTyped st μ →
        IsVal e ∨ ∃ e' μ', Step (e, μ) (e', μ')) ∧
      (∀ {st e e' μ μ' τ}, HasType [] st e τ → StoreWellTyped st μ → Step (e, μ) (e', μ') →
        ∃ st', StoreTyExt st st' ∧ HasType [] st' e' τ ∧ StoreWellTyped st' μ')) ∧
    -- (3) Flagship Theorem 2: Multi-Step Type Soundness & Landin's-Knot Non-Termination:
    ((∀ {st e e' μ μ' τ}, HasType [] st e τ → StoreWellTyped st μ → StepStar (e, μ) (e', μ') →
        ¬ IsStuck e' μ') ∧
      (HasMonoType [] [] landinKnot .unit ∧ ¬ SNConfig (landinKnot, []) ∧
        ¬ Terminates (landinKnot, []))) ∧
    -- (4) Flagship Theorem 3: Unrestricted-`let` Unsoundness, Value-Restriction Sharpness,
    --     Kernel-Verified Traces, and Non-Regular Heap Growth:
    ((HasTypeUnrestricted [] [] wf94Counterexample .nat ∧
        StepStar (wf94Counterexample, []) (wf94StuckExpr, [wf94NotFn]) ∧
        IsStuck wf94StuckExpr [wf94NotFn] ∧
        ∀ τ : Ty, ¬ HasType [] [] wf94Counterexample τ) ∧
      (evalFuel 20 (polyRefClient, []) = (.natLit 1, [.natLit 1]) ∧
        evalSteps? 2 (landinLoopExpr, landinLoopStore) = some (landinLoopExpr, landinLoopStore) ∧
        evalFuel 10 (wf94Counterexample, []) = (wf94StuckExpr, [wf94NotFn])) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = heapPowTwoLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive separation:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨step_iff_stepCtx, fun h₁ h₂ => step_deterministic h₁ h₂⟩,
   ⟨fun ht hwt => wf94_progress ht hwt,
    fun ht hwt hs => wf94_preservation ht hwt hs⟩,
   ⟨fun ht hwt hs => wf94_type_soundness ht hwt hs,
    ⟨hasMonoType_landinKnot, landinKnot_not_sn, landinKnot_diverges⟩⟩,
   ⟨⟨wf94Counterexample_unrestricted_typed,
     wf94Counterexample_reaches_stuck.1,
     wf94Counterexample_reaches_stuck.2.1,
     wf94Counterexample_rejected_by_value_restriction⟩,
    ⟨trace_polyRefClient, trace_landinLoop_cycle, trace_wf94Counterexample_crash.1⟩,
    heapPowTwoLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`wright_felleisen_1994_four_barrier_bridge`):**
Pairs Wright–Felleisen syntactic type soundness, Landin's-knot non-termination, and
unrestricted-`let` unsoundness with the repository's consistency-conditional four-barrier
synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem wright_felleisen_1994_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {st e e' μ μ' τ}, HasType [] st e τ → StoreWellTyped st μ → StepStar (e, μ) (e', μ') →
      ¬ IsStuck e' μ') ∧
    (HasMonoType [] [] landinKnot .unit ∧ ¬ SNConfig (landinKnot, [])) ∧
    (∃ e τ e' μ', HasTypeUnrestricted [] [] e τ ∧ StepStar (e, []) (e', μ') ∧
      IsStuck e' μ' ∧ ∀ τ', ¬ HasType [] [] e τ') ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨fun ht hwt hs => wf94_type_soundness ht hwt hs,
   ⟨hasMonoType_landinKnot, landinKnot_not_sn⟩,
   unrestricted_let_unsound,
   four_barrier_and_escape_route_synthesis.1.1.1⟩

end PNP.SyntacticTypeSoundnessWF94Atlas
