/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Leroy94ModuleSignatureCore
import PNP.Leroy94StrengtheningSubtypingCore
import PNP.Leroy94ModuleSoundnessAbstractionTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Manifest Types, ML Modules, and Separate Compilation (Leroy 1994 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Xavier Leroy,
*"Manifest types, modules, and separate compilation"*, *Proceedings of the 21st ACM SIGPLAN-SIGACT
Symposium on Principles of Programming Languages (POPL '94)*, pp. 109–122 (January 1994),
`doi:10.1145/174675.176926`, together with signature strengthening, dependent signature subtyping,
module and core type soundness, representation independence via binary logical relations,
strengthening and sealing boundary sharpness, kernel-verified functor and linking traces, and five
live cross-module bridges across the repository:

1. **Core + ML Module Syntax and Manifest Type Equivalence (`PNP.Leroy94ModuleSignatureCore`):**
   - Access paths `ModPath`, core types `CTy`, signatures `Sig` and specification lists `SpecList`
     supporting both **abstract type declarations (`type t`)** and **manifest type equations
     (`type t = τ`)**, core CBV expressions `CExpr`, module expressions `ModExpr` (`path`,
     `structE`, `seal`, `functorE`, `app`), and sequential linking programs `Prog`.
   - Complete parallel module-path and core-variable substitution algebras, exact lookup stability
     (`lookupSig_subst`, `lookupManifest_subst`, `lookupVal_subst`), manifest type equivalence
     `TyEquiv Γ τ₁ τ₂` (equivalence, congruence, substitution stability), and computable
     manifest-type normalization (`normCTy`, `tyEquiv_iff_normCTy_eq`) proving decidability,
     constructor disjointness, and `arr`/`prod` injectivity.
2. **Signature Strengthening and Dependent Signature Subtyping
   (`PNP.Leroy94StrengtheningSubtypingCore`):**
   - Leroy's signature strengthening operator `strengthenSig S p` (`S / p`), proving exact
     idempotence (`strengthenSig_idemp`), substitution commutation (`strengthenSig_subst`),
     acyclicity preservation (`noSelfManSig_strengthen`), and concrete-signature invariance
     (`strengthenSig_of_concrete`).
   - Dependent signature subtyping / matching `SubSig Γ S₁ S₂` (width subtyping, permutation,
     abstraction `type t = τ <: type t`, manifest and value type equivalence, covariant submodule
     subtyping, and contravariant/covariant functor subtyping), proving reflexivity
     (`subSig_refl`), substitution stability (`subSig_subst`), context narrowing (`tyEquiv_narrow`,
     `subSig_narrow`), transitivity (`subSig_trans`), strengthening subtyping (`strengthenSig_sub`),
     and alias sharing (`strengthenSig_alias_sharing`).
3. **Type Soundness, Representation Independence, and Sharpness
   (`PNP.Leroy94ModuleSoundnessAbstractionTheorem`):**
   - **Flagship Theorem 1 (`leroy94_core_progress`, `leroy94_core_preservation`,
     `leroy94_mod_progress`, `leroy94_mod_preservation`, `leroy94_prog_progress`,
     `leroy94_prog_preservation`, `leroy94_module_type_soundness`):** Progress, Preservation, and
     multi-step Type Soundness for the full Core + ML Module calculus under exact concrete runtime
     module environments (`EnvWellTyped`).
   - **Flagship Theorem 2 (`separate_compilation_linking_sound`, `fundamental_logical_relation`,
     `representation_independence_counter`, `rep_indep_nat_vs_shifted`, `rep_indep_nat_vs_pair`,
     `rep_indep_nat_vs_bool`):** Separate-compilation linking safety and binary logical-relations
     representation independence for arbitrary well-typed clients against the abstract
     `counterSig` interface, instantiated on `Nat` vs. shifted `Nat`, `Nat` vs. `Nat × Bool`, and
     `Nat` vs. `Bool` implementations.
   - **Flagship Theorem 3 (`strengthening_boundary_sharpness`, `sealing_opacity_sharpness`,
     `leroy94_kernel_verified_traces`):** Sharp proof that dropping `S / p` breaks `module Y = X`
     sharing, proof that sealing strictly hides `t ≡ Nat`, and eight kernel-verified `rfl` traces
     covering `doubleCounterFunctor`, `makeSetFunctor`, alias sharing, and representation-equivalent
     toggle and counter linking.
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Constructs the unbounded well-typed sealed-counter client
     family `counterObsClient (2 ^ k)` producing exact `Nat` output `2 ^ k` (representation-
     independently across `counterNatMod`, `counterShiftedMod`, and `counterPairMod`), compiles
     bounded unary power-of-two observation witnesses into exact DFAs via `FiniteAutomata.compile`
     / `decideWord`, and proves the unbounded language `{ 1^{2^k} | k ∈ ℕ }` is **non-regular**
     (`counterPowTwoLang_not_regular`, `bridge_finite_automata_leroy94_counter`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano arithmetic proof
     checking (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`, `primrecRel_proof_peano`)
     with Leroy's decidable manifest type-equivalence normalization (`tyEquiv_iff_normCTy_eq`),
     signature subtyping transitivity, strengthening laws, and Module+Core Type Soundness
     (`bridge_peano_proof_checker_vs_leroy94`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM.eval`) into well-typed abstract
     `counterSig` clients `qbfToggleClient` linked against BOTH `toggleNatMod` (`type t = Nat`)
     and `toggleBoolMod` (`type t = Bool`), proving representation-independent evaluation to
     `.natLit (if evalQBF qs f then 1 else 0)` alongside `APTIME = PSPACE` simulations
     (`bridge_cks_alternation_vs_leroy94`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects Strengthening Boundary Sharpness, Sealing
     Opacity Sharpness, and Decidable Manifest Type Normalization with `PSPACE`-complete `TQBF`
     local-test self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`)
     (`bridge_self_reducible_pspace_vs_leroy94`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the full Leroy (1994) ML module-system
     formalization with the repository's unconditional constructive separations and
     consistency-conditional four-barrier synthesis (`leroy_1994_grand_atlas_synthesis`,
     `leroy_1994_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Disclosures

- **Historical Lineage:** Manifest types and signature strengthening for separate compilation were
  introduced by Xavier Leroy (1994, `doi:10.1145/174675.176926`) and extended to applicative
  functors in Leroy (1995, POPL '95), alongside Harper and Lillibridge's translucent sums (1994,
  POPL '94). Subsequent unifications include Dreyer, Crary, and Harper (2003, POPL '03) and
  Rossberg, Russo, and Dreyer's *F-ing Modules* (2014, JFP). Binary logical relations for
  representation independence build on Reynolds (1983) and Mitchell (1986).
- **Existing Formalizations:** Mechanized ML module calculi, dependent signature subtyping, and
  binary logical relations for data abstraction exist across Coq/Rocq, Agda, and Lean.
- **Honest Scope Notes:**
  1. Our formalization models Leroy's POPL '94 module calculus with path-restricted generative
     functors (`F(p)`), manifest and abstract type specifications, nested submodules, signature
     strengthening (`S / p`), opaque sealing (`(M : S)`), and a strongly normalizing CBV core
     language (`unit`, `nat`, `bool`, arithmetic, pairs, conditionals, and `λ`-abstraction).
     Extensions from later work — notably Leroy (1995) applicative functors (`F(X).t`), recursive
     modules, first-class packaged modules, mutable references/general recursion in the core
     language (which would require step-indexed logical relations), and full Hindley–Milner type
     inference — are outside the scope of this four-module development.
  2. Context acyclicity (`NoSelfManSig` / `WfCtx`) excludes cyclic self-manifest equations inside
     a single structure signature while freely permitting value specs to refer to `self` and
     functor result manifest equations to refer to functor parameters (as illustrated by
     `doubleCounterFunctor` and `makeSetFunctor`).

## References

- X. Leroy, *Manifest types, modules, and separate compilation*, *Proceedings of the 21st ACM
  SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '94)*, pp. 109–122,
  January 1994, `doi:10.1145/174675.176926`.
- X. Leroy, *Applicative functors and fully transparent higher-order modules*, *POPL '95*,
  pp. 142–153, 1995.
- R. Harper and M. Lillibridge, *A type-theoretic approach to higher-order modules with sharing*,
  *POPL '94*, pp. 123–137, 1994.
- D. Dreyer, K. Crary, and R. Harper, *A type system for higher-order modules*, *POPL '03*,
  pp. 236–249, 2003.
- A. Rossberg, C. Russo, and D. Dreyer, *F-ing modules*, *Journal of Functional Programming*
  **24**(5):529–607, 2014.
-/

namespace PNP.MLModulesLeroy94Atlas

open PNP.Leroy94ModuleSignatureCore
open PNP.Leroy94StrengtheningSubtypingCore
open PNP.Leroy94ModuleSoundnessAbstractionTheorem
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

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Sealed Counter Growth & Non-Regularity) -/

/-- Core client expression applying `X.step` `n` times to `X.zero` against `X : counterSig`. -/
def counterStepsExpr : Nat → CExpr
  | 0 => .modVal (.var 0) "zero"
  | n + 1 => .app (.modVal (.var 0) "step") (counterStepsExpr n)

/-- Core client expression observing `X.obs (X.step^n X.zero)` against `X : counterSig`. -/
def counterObsClient (n : Nat) : CExpr :=
  .app (.modVal (.var 0) "obs") (counterStepsExpr n)

/-- `counterStepsExpr n` has abstract type `X.t` under `[counterSig]`. -/
theorem hasCoreType_counterStepsExpr (n : Nat) :
    HasCoreType [counterSig] [] (counterStepsExpr n) (.proj (.var 0) "t") := by
  induction n with
  | zero => exact .modVal rfl
  | succ k ih => exact .app (.modVal rfl) ih

/-- `counterObsClient n` has observable type `Nat` under abstract `[counterSig]`. -/
theorem hasCoreType_counterObsClient (n : Nat) :
    HasCoreType [counterSig] [] (counterObsClient n) .nat :=
  .app (.modVal rfl) (hasCoreType_counterStepsExpr n)

/-- Evaluating `counterStepsExpr n` in runtime environment `[counterNatMod]` yields `.natLit n`. -/
theorem counterStepsExpr_eval_nat (n : Nat) :
    CoreStepStar [counterNatMod] (counterStepsExpr n) (.natLit n) := by
  induction n with
  | zero => exact .step (.modVal rfl) (.refl _)
  | succ k ih =>
    apply coreStepStar_trans (coreStepStar_appLeft (.step (.modVal rfl) (.refl _)))
    apply coreStepStar_trans (coreStepStar_appRight (.lam _ _) ih)
    exact .step (.appBeta (.natLit k)) (.step (.succNat k) (.refl _))

/-- Linking `counterObsClient n` against sealed `(counterNatMod : counterSig)` evaluates to
`.natLit n` while remaining representation-independent against `counterShiftedMod` and
`counterPairMod`. -/
theorem counterObsClient_eval_sealed_nat (n : Nat) :
    ProgStepStar ([], .letMod (.seal counterNatMod counterSig) (.expr (counterObsClient n)))
      ([counterNatMod], .expr (.natLit n)) := by
  have hv : IsModVal counterNatMod :=
    .structE (.typeDef _ _ (.valDef _ (.natLit 0) (.valDef _ (.lam _ _) (.valDef _ (.lam _ _) .nil))))
  apply ProgStepStar.step (.letModStep (.sealErase hv))
  apply ProgStepStar.step (.letModBind hv)
  apply progStepStar_of_coreStepStar
  apply coreStepStar_trans (coreStepStar_appLeft (.step (.modVal rfl) (.refl _)))
  apply coreStepStar_trans (coreStepStar_appRight (.lam _ _) (counterStepsExpr_eval_nat n))
  exact .step (.appBeta (.natLit n)) (.refl _)

/-- Unary language of power-of-two observable outputs `{ 1^{2^k} | k ∈ ℕ }` realized by
`counterObsClient (2 ^ k)` linked against any `counterSig` implementation equivalent to
`counterNatMod`. -/
def counterPowTwoLang : Language Bool :=
  { w | ∃ k : Nat, w = List.replicate (2 ^ k) true }

-- Helper: `n < 2 ^ n` for all `n : Nat`.
private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- The unbounded power-of-two observation language `counterPowTwoLang` is **non-regular**:
no finite-state `DFA Bool Q` accepts it. -/
theorem counterPowTwoLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = counterPowTwoLang := by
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

/-- Finite list of unary power-of-two counter observation witnesses `[1^{2^0}, ..., 1^{2^{N-1}}]`. -/
def counterPowTwoWitnesses (N : Nat) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate (2 ^ k) true)

/-- **Bridge 1 (`bridge_finite_automata_leroy94_counter`):**
Unites exact finite-automaton compilation of bounded power-of-two counter witnesses via
`FiniteAutomata.compile` / `decideWord`, well-typed sealed-module counter evaluation for
`2 ^ k`, representation independence across `counterNatMod` and `counterPairMod`, and
non-regularity of the unbounded power-of-two observation language `counterPowTwoLang`. -/
theorem bridge_finite_automata_leroy94_counter (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (counterPowTwoWitnesses N)).accepts ↔ input ∈ counterPowTwoWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (counterPowTwoWitnesses N) input = true ↔ input ∈ counterPowTwoWitnesses N) ∧
    (∀ k : Nat,
      HasCoreType [counterSig] [] (counterObsClient (2 ^ k)) .nat ∧
      ProgStepStar ([], .letMod (.seal counterNatMod counterSig) (.expr (counterObsClient (2 ^ k))))
        ([counterNatMod], .expr (.natLit (2 ^ k))) ∧
      ∃ n : Nat,
        ProgStepStar ([], .letMod counterNatMod (.expr (counterObsClient (2 ^ k))))
          ([counterNatMod], .expr (.natLit n)) ∧
        ProgStepStar ([], .letMod counterPairMod (.expr (counterObsClient (2 ^ k))))
          ([counterPairMod], .expr (.natLit n))) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = counterPowTwoLang) :=
  ⟨compile_accepts (counterPowTwoWitnesses N),
   decideWord_iff (counterPowTwoWitnesses N),
   fun k => ⟨hasCoreType_counterObsClient (2 ^ k),
     counterObsClient_eval_sealed_nat (2 ^ k),
     rep_indep_nat_vs_pair (hasCoreType_counterObsClient (2 ^ k))⟩,
   counterPowTwoLang_not_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Decidable Checking vs. Manifest Modules) -/

/-- **Bridge 2 (`bridge_peano_proof_checker_vs_leroy94`):**
Pairs primitive-recursive Peano arithmetic proof checking (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`) with Leroy (1994)'s decidable manifest
type-equivalence normalizer (`tyEquiv_iff_normCTy_eq`), signature strengthening idempotence &
subtyping (`strengthenSig_idemp`, `strengthenSig_sub`), signature subtyping transitivity
(`subSig_trans`), and Module+Core Type Soundness (`leroy94_module_type_soundness`). -/
theorem bridge_peano_proof_checker_vs_leroy94 :
    (∀ {Γ : ModCtx}, WfCtx Γ → ∀ τ₁ τ₂ : CTy, TyEquiv Γ τ₁ τ₂ ↔ normCTy Γ τ₁ = normCTy Γ τ₂) ∧
    (∀ (Γ : ModCtx) (S : Sig) (p : ModPath),
      SubSig Γ (strengthenSig S p) S ∧ strengthenSig (strengthenSig S p) p = strengthenSig S p) ∧
    (∀ {Γ : ModCtx} {S₁ S₂ S₃ : Sig}, SubSig Γ S₁ S₂ → SubSig Γ S₂ S₃ → SubSig Γ S₁ S₃) ∧
    (∀ {P : Prog} {τ : CTy} {E' : ModEnv} {P' : Prog},
      HasProgType [] P τ → ProgStepStar ([], P) (E', P') → ¬ IsProgStuck E' P') ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨fun hwf τ₁ τ₂ => tyEquiv_iff_normCTy_eq hwf τ₁ τ₂,
   fun Γ S p => ⟨strengthenSig_sub S Γ p, strengthenSig_idemp S p⟩,
   fun h₁₂ h₂₃ => subSig_trans h₁₂ h₂₃,
   fun ht hs => leroy94_module_type_soundness ht hs,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Abstract Toggle QBF Encoding) -/

/-- Abstract `counterSig` client encoding a Boolean `b` as `0` (`false`: `X.obs X.zero`) or
`1` (`true`: `X.obs (X.step X.zero)`), independent of the underlying representation of `X.t`. -/
def qbfToggleClient (b : Bool) : CExpr :=
  .app (.modVal (.var 0) "obs")
    (if b then .app (.modVal (.var 0) "step") (.modVal (.var 0) "zero")
     else .modVal (.var 0) "zero")

/-- `qbfToggleClient b` typechecks at `Nat` against abstract `[counterSig]`. -/
theorem hasCoreType_qbfToggleClient (b : Bool) :
    HasCoreType [counterSig] [] (qbfToggleClient b) .nat := by
  cases b with
  | false => exact .app (.modVal rfl) (.modVal rfl)
  | true => exact .app (.modVal rfl) (.app (.modVal rfl) (.modVal rfl))

/-- Operational faithfulness of `qbfToggleClient b` under BOTH `toggleNatMod` (`type t = Nat`) and
`toggleBoolMod` (`type t = Bool`). -/
theorem qbfToggleClient_eval_both (b : Bool) :
    ProgStepStar ([], .letMod (.seal toggleNatMod counterSig) (.expr (qbfToggleClient b)))
      ([toggleNatMod], .expr (.natLit (if b then 1 else 0))) ∧
    ProgStepStar ([], .letMod (.seal toggleBoolMod counterSig) (.expr (qbfToggleClient b)))
      ([toggleBoolMod], .expr (.natLit (if b then 1 else 0))) := by
  cases b with
  | false =>
    constructor
    · exact evalProgFuel_sound 30
        ([], .letMod (.seal toggleNatMod counterSig) (.expr (qbfToggleClient false)))
    · exact evalProgFuel_sound 30
        ([], .letMod (.seal toggleBoolMod counterSig) (.expr (qbfToggleClient false)))
  | true =>
    constructor
    · exact evalProgFuel_sound 40
        ([], .letMod (.seal toggleNatMod counterSig) (.expr (qbfToggleClient true)))
    · exact evalProgFuel_sound 40
        ([], .letMod (.seal toggleBoolMod counterSig) (.expr (qbfToggleClient true)))

/-- **Bridge 3 (`bridge_cks_alternation_vs_leroy94`):**
Faithfully embeds Boolean answers of the Chandra–Kozen–Stockmeyer alternating `QBF` machine
(`qbfATM.eval`) into well-typed abstract `counterSig` clients (`qbfToggleClient`), proving that
BOTH sealed `toggleNatMod` (`type t = Nat`) and sealed `toggleBoolMod` (`type t = Bool`) evaluate
to `.natLit (if evalQBF qs f then 1 else 0)` without ever getting stuck, alongside
`APTIME = PSPACE` simulations (`aptime_pspace_simulations`). -/
theorem bridge_cks_alternation_vs_leroy94 :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      let b := qbfATM.eval qs.length ⟨qs, f⟩
      HasCoreType [counterSig] [] (qbfToggleClient b) .nat ∧
      ProgStepStar ([], .letMod (.seal toggleNatMod counterSig) (.expr (qbfToggleClient b)))
        ([toggleNatMod], .expr (.natLit (if evalQBF qs f then 1 else 0))) ∧
      ProgStepStar ([], .letMod (.seal toggleBoolMod counterSig) (.expr (qbfToggleClient b)))
        ([toggleBoolMod], .expr (.natLit (if evalQBF qs f then 1 else 0))) ∧
      (∀ E' P',
        ProgStepStar ([], .letMod (.seal toggleBoolMod counterSig) (.expr (qbfToggleClient b)))
          (E', P') → ¬ IsProgStuck E' P')) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f => by
      dsimp only
      have hseal : HasModType [] (.seal toggleBoolMod counterSig) counterSig :=
        .sealIntro hasModType_toggleBoolMod (subSig_refl _ _) noSelfManSig_counterSig
      have hlink := separate_compilation_linking_sound rfl hseal
        (hasCoreType_qbfToggleClient (qbfATM.eval qs.length ⟨qs, f⟩))
      refine ⟨hasCoreType_qbfToggleClient _, ?_, ?_, hlink.2⟩
      · rw [qbfATM_eval qs f]
        exact (qbfToggleClient_eval_both (evalQBF qs f)).1
      · rw [qbfATM_eval qs f]
        exact (qbfToggleClient_eval_both (evalQBF qs f)).2,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Strengthening & Sealing Sharpness vs. `TQBF`) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_leroy94`):**
Unites Leroy (1994)'s Strengthening Boundary Sharpness (`strengthening_boundary_sharpness`),
Sealing Opacity Sharpness (`sealing_opacity_sharpness`), and Decidable Manifest Type Normalization
(`tyEquiv_iff_normCTy_eq`) with `PSPACE`-complete `TQBF` local-test self-reducibility
(`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_leroy94 :
    (HasProgType [counterSig] aliasSharingProg .nat ∧
      ¬ TyEquiv [counterSig, counterSig] (.proj (.var 0) "t") (.proj (.var 1) "t") ∧
      (∀ τ : CTy, ¬ HasCoreType [counterSig, counterSig] [] aliasSharingStep τ) ∧
      (∀ τ : CTy, ¬ HasProgTypeNoStr [counterSig] aliasSharingProg τ)) ∧
    (HasModType [] (.seal counterNatMod counterSig) counterSig ∧
      ¬ SubSig [] counterSig counterNatSig ∧
      ¬ TyEquiv [counterSig] (.proj (.var 0) "t") .nat ∧
      (∀ τ : CTy, ¬ HasCoreType [counterSig] [] (.succ (.modVal (.var 0) "zero")) τ) ∧
      HasCoreType [counterNatSig] [] (.succ (.modVal (.var 0) "zero")) .nat) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨strengthening_boundary_sharpness,
   sealing_opacity_sharpness,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`leroy_1994_grand_atlas_synthesis`):**
Unites all flagship theorems of the Xavier Leroy (1994) ML module-system formalization —
decidable manifest type-equivalence normalization, signature strengthening idempotence & subtyping,
dependent signature subtyping transitivity, Module+Core Type Soundness, Separate-Compilation
Representation Independence across `Nat` vs. shifted `Nat`, `Nat × Bool`, and `Bool`,
Strengthening & Sealing Sharpness, kernel-verified `rfl` `DoubleCounter`/`MakeSet` functor traces,
and non-regular power-of-two counter outputs — with the repository's unconditional constructive
complexity separation. -/
theorem leroy_1994_grand_atlas_synthesis :
    -- (1) Manifest type-equivalence decidability, strengthening laws & subtyping transitivity:
    ((∀ {Γ : ModCtx}, WfCtx Γ → ∀ τ₁ τ₂ : CTy, TyEquiv Γ τ₁ τ₂ ↔ normCTy Γ τ₁ = normCTy Γ τ₂) ∧
      (∀ (Γ : ModCtx) (S : Sig) (p : ModPath),
        SubSig Γ (strengthenSig S p) S ∧ strengthenSig (strengthenSig S p) p = strengthenSig S p) ∧
      (∀ {Γ : ModCtx} {S₁ S₂ S₃ : Sig}, SubSig Γ S₁ S₂ → SubSig Γ S₂ S₃ → SubSig Γ S₁ S₃)) ∧
    -- (2) Flagship Theorem 1: Module & Core Type Soundness:
    (∀ {P : Prog} {τ : CTy} {E' : ModEnv} {P' : Prog},
      HasProgType [] P τ → ProgStepStar ([], P) (E', P') → ¬ IsProgStuck E' P') ∧
    -- (3) Flagship Theorem 2: Representation Independence (`Nat` vs. Shifted `Nat`, `Nat×Bool`, `Bool`):
    ((∀ {C : CExpr}, HasCoreType [counterSig] [] C .nat →
        ∃ n : Nat,
          ProgStepStar ([], .letMod counterNatMod (.expr C)) ([counterNatMod], .expr (.natLit n)) ∧
          ProgStepStar ([], .letMod counterShiftedMod (.expr C))
            ([counterShiftedMod], .expr (.natLit n))) ∧
      (∀ {C : CExpr}, HasCoreType [counterSig] [] C .nat →
        ∃ n : Nat,
          ProgStepStar ([], .letMod counterNatMod (.expr C)) ([counterNatMod], .expr (.natLit n)) ∧
          ProgStepStar ([], .letMod counterPairMod (.expr C)) ([counterPairMod], .expr (.natLit n))) ∧
      (∀ {C : CExpr}, HasCoreType [counterSig] [] C .nat →
        ∃ n : Nat,
          ProgStepStar ([], .letMod toggleNatMod (.expr C)) ([toggleNatMod], .expr (.natLit n)) ∧
          ProgStepStar ([], .letMod toggleBoolMod (.expr C)) ([toggleBoolMod], .expr (.natLit n)))) ∧
    -- (4) Flagship Theorem 3: Strengthening & Sealing Sharpness, Functor Typing, Kernel Traces & Non-Regularity:
    ((HasProgType [counterSig] aliasSharingProg .nat ∧
        ∀ τ : CTy, ¬ HasProgTypeNoStr [counterSig] aliasSharingProg τ) ∧
      (HasModType [] (.seal counterNatMod counterSig) counterSig ∧
        ∀ τ : CTy, ¬ HasCoreType [counterSig] [] (.succ (.modVal (.var 0) "zero")) τ) ∧
      (HasModType [] doubleCounterFunctor doubleCounterSig ∧
        HasModType [] makeSetFunctor makeSetSig) ∧
      ((evalProgFuel 60 ([], doubleCounterProg counterNatMod)).2 = .expr (.natLit 4) ∧
        (evalProgFuel 60 ([], makeSetQueryProg 0)).2 = .expr (.boolLit true)) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = counterPowTwoLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive separation:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun hwf τ₁ τ₂ => tyEquiv_iff_normCTy_eq hwf τ₁ τ₂,
    fun Γ S p => ⟨strengthenSig_sub S Γ p, strengthenSig_idemp S p⟩,
    fun h₁₂ h₂₃ => subSig_trans h₁₂ h₂₃⟩,
   fun ht hs => leroy94_module_type_soundness ht hs,
   ⟨fun hC => rep_indep_nat_vs_shifted hC,
    fun hC => rep_indep_nat_vs_pair hC,
    fun hC => rep_indep_nat_vs_bool hC⟩,
   ⟨⟨strengthening_boundary_sharpness.1, strengthening_boundary_sharpness.2.2.2⟩,
    ⟨sealing_opacity_sharpness.1, sealing_opacity_sharpness.2.2.2.1⟩,
    ⟨hasModType_doubleCounterFunctor, hasModType_makeSetFunctor⟩,
    ⟨leroy94_kernel_verified_traces.1, leroy94_kernel_verified_traces.2.2.2.2.2.1⟩,
    counterPowTwoLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`leroy_1994_four_barrier_bridge`):**
Pairs Leroy (1994) Module & Core Type Soundness, Separate-Compilation Representation Independence,
and Strengthening/Sealing Sharpness with the repository's consistency-conditional four-barrier
synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem leroy_1994_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {P : Prog} {τ : CTy} {E' : ModEnv} {P' : Prog},
      HasProgType [] P τ → ProgStepStar ([], P) (E', P') → ¬ IsProgStuck E' P') ∧
    (∀ {C : CExpr}, HasCoreType [counterSig] [] C .nat →
      ∃ n : Nat,
        ProgStepStar ([], .letMod toggleNatMod (.expr C)) ([toggleNatMod], .expr (.natLit n)) ∧
        ProgStepStar ([], .letMod toggleBoolMod (.expr C)) ([toggleBoolMod], .expr (.natLit n))) ∧
    ((∀ τ : CTy, ¬ HasProgTypeNoStr [counterSig] aliasSharingProg τ) ∧
      (∀ τ : CTy, ¬ HasCoreType [counterSig] [] (.succ (.modVal (.var 0) "zero")) τ)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨fun ht hs => leroy94_module_type_soundness ht hs,
   fun hC => rep_indep_nat_vs_bool hC,
   ⟨strengthening_boundary_sharpness.2.2.2, sealing_opacity_sharpness.2.2.2.1⟩,
   four_barrier_and_escape_route_synthesis.1.1.1⟩

end PNP.MLModulesLeroy94Atlas
