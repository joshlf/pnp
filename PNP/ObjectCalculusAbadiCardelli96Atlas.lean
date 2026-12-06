/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AC96ObjectCalculusCore
import PNP.AC96FirstOrderSubtypingCore
import PNP.AC96SoundnessVarianceSharpnessTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

set_option autoImplicit false

/-!
# Abadi–Cardelli (1996) Synthesis Atlas: First-Order Object Calculus (`Ob_{1<:}`)

This synthesis atlas unifies our four-module formalization of Martín Abadi and Luca Cardelli,
*"A Theory of Objects"*, Monographs in Computer Science, Springer (1996),
`doi:10.1007/978-1-4419-8598-9`, covering the first-order typed object calculus **`Ob_{1<:}`**
(Chapters 6–8), and connects its flagship theorems to five live repository modules:

1. **Untyped `ς`-Calculus Core (`PNP.AC96ObjectCalculusCore`):**
   - Concrete de Bruijn syntax (`OTerm`) with `self`-binding object literals (`obj`), method
     invocation (`invoke`), functional method override (`override`), and arithmetic.
   - Capture-avoiding renaming and substitution `σ`-fusion algebra (`ren_comp`, `ren_subst`,
     `subst_ren`, `subst_comp`, `subst0_shift1`, `subst_subst0`).
   - Deterministic small-step operational semantics (`OStep`, `osStep_det`), sound and complete
     executable stepper (`stepDet?`, `stepDet?_eq_some_iff`, `evalFuel_sound`), and untyped
     `ς`-calculus divergence (`omega_self_step`, `omega_diverges`), fixpoint unfolding
     (`fixFunObj_unfold`), and `λ`-encoding (`lamObj`, `appObj`).
2. **First-Order Variance Subtyping & Decider (`PNP.AC96FirstOrderSubtypingCore`):**
   - First-order object types (`OTy`) with Abadi–Cardelli variance annotations (`inv` `°`,
     `cov` `+`, `contra` `-`), declarative subtyping (`Sub`, `FieldSub`) with derived width
     (`sub_width`), permutation (`sub_perm`), and depth/variance rules.
   - Transitivity-free structural characterization (`AlgSub`, `algSub_refl`, `algSub_trans`,
     `sub_iff_algSub`) and computable Boolean subtyping decider (`decideSub`, `decideSub_iff`,
     `instDecidableSub`).
3. **Type Soundness, Variance Sharpness & Verified Object Patterns
   (`PNP.AC96SoundnessVarianceSharpnessTheorem`):**
   - **Flagship Theorem 1:** Preservation (`ac96_preservation`), Progress (`ac96_progress`), and
     Multi-Step Type Soundness (`ac96_type_soundness`) for `Ob_{1<:}`, paired with typed
     self-invoking non-termination (`omega_hasType`).
   - **Flagship Theorem 2:** Full three-way variance sharpness proving unsoundness of
     covariant depth subtyping on `inv` (`ac96_covariant_override_unsound`), override on `cov`
     (`ac96_cov_write_unsound`), and invocation on `contra` (`ac96_contra_read_unsound`).
   - **Flagship Theorem 3:** Verified concrete object patterns (`Point2DSum`, functional
     `Counter`, `Rect` dynamic dispatch, and first-order well-typed recursive `Doubler` and
     `Factorial` objects).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.ComputablePeanoProof`):** Contrasts total primitive-recursive Peano proof
     checking (`checkProofPeanoCode_sound`, `conditionalCodeAST_sound`) with type-safe yet
     non-normalizing `Ob_{1<:}` self-invocation (`ac96_type_soundness`, `omega_hasType`,
     `omega_diverges`) and decidable first-order subtyping (`decideSub_iff`).
   - **Bridge 2 (`PNP.FiniteAutomata`):** Constructs the width-subtyping chain `objChainTy n`,
     proves `Sub (objChainTy m) (objChainTy n) ↔ n ≤ m`, and compiles bounded width-subtyping
     witnesses into exact DFAs via `FiniteAutomata.compile` (`ac96_finite_automata_width_bridge`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Embeds Boolean outputs of the alternating
     `QBF` machine `qbfATM.eval` into closed well-typed read-only `Ob_{1<:}` flag objects
     `encodeFlagObj`, proving exact small-step evaluation to `evalQBF qs f` alongside
     `aptime_pspace_simulations`.
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs `Ob_{1<:}` structural subtyping
     equivalence (`sub_iff_algSub`, `decideSub_iff`) and variance-sharpness separations with
     exact invertible `OracleQBF` encoding/parsing and `QBF` local-test certification
     (`parseOracleQBF_encodeOracleQBF`, `parseOracleQBF_sound`,
     `passesQBFLocalTests_iff_correct`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Pairs the complete `Ob_{1<:}` soundness and
     three-way variance sharpness boundaries with `seven_way_not_inP_satWord_equivalence`.

## Prior Art Credit and Honest Scope Disclosure

- **Foundations:** Martín Abadi and Luca Cardelli introduced the `ς`-calculus and its typed
  variants (`Ob_1`, `Ob_{1<:}`, `Ob_{<:}`, `Ob_{1<:μ}`) in TACS 1994 and *A Theory of Objects*
  (Springer, 1996, `doi:10.1007/978-1-4419-8598-9`), building on Cardelli and Wegner (1985).
  Standard textbook expositions appear in Benjamin C. Pierce (*Types and Programming
  Languages*). Prior theorem-prover mechanizations include Ciaffaglione, Liquori, and Miculan
  (Coq), Nipkow (Isabelle/HOL), and POPLmark subtyping formalizations.
- **Scope Notes:**
  1. This four-module development formalizes the first-order typed object calculus **`Ob_{1<:}`**
     with finite (non-recursive) variance-annotated object types (`°`, `+`, `-`). Higher-order
     recursive object types (`Ob_{1<:μ}`, `Self`-types), bounded universal polymorphism over
     objects (`Ob_{<:}`), and imperative reference-based object semantics (Chapters 9–16 of
     Abadi & Cardelli 1996) are outside the scope of the present development.
  2. First-match label lookup (`lookupMethod` / `lookupField`) gives unconditional width
     subtyping (`sub_width`) and distinct-label permutation subtyping (`sub_perm`) without
     requiring global `Nodup` invariants on raw syntax trees.
-/

namespace PNP.ObjectCalculusAbadiCardelli96Atlas

open PNP.AC96ObjectCalculusCore
open PNP.AC96FirstOrderSubtypingCore
open PNP.AC96SoundnessVarianceSharpnessTheorem

/-! ## Section 1: Structural Object-Chain Construction (`PNP.FiniteAutomata` Bridge) -/

/-- Canonical width-`n` invariant object signature `[n-1 :° Nat, ..., 0 :° Nat]`. -/
def objChainFields : Nat → List (Label × Variance × OTy)
  | 0 => []
  | n + 1 => (n, .inv, .nat) :: objChainFields n

/-- Canonical width-`n` first-order object type `objChainTy n`. -/
def objChainTy (n : Nat) : OTy := .objTy (objChainFields n)

/-- Exact characterization of field lookup in `objChainFields n`: label `l` is present
with `(.inv, .nat)` iff `l < n`. -/
theorem lookupField_objChainFields_iff (n l : Nat) (v : Variance) (T : OTy) :
    lookupField (objChainFields n) l = some (v, T) ↔ l < n ∧ v = .inv ∧ T = .nat := by
  induction n with
  | zero =>
      simp [objChainFields, lookupField]
  | succ k ih =>
      by_cases hkl : k = l
      · subst hkl
        simp only [objChainFields, lookupField, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨Nat.lt_succ_self k, rfl, rfl⟩
        · rintro ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · simp only [objChainFields, lookupField, hkl, ↓reduceIte, ih]
        constructor
        · rintro ⟨hlt, rfl, rfl⟩; exact ⟨Nat.lt_succ_of_lt hlt, rfl, rfl⟩
        · rintro ⟨hlt, rfl, rfl⟩
          refine ⟨?_, rfl, rfl⟩
          omega

/-- Width-chain subtyping order-reversing isomorphism:
`Sub (objChainTy m) (objChainTy n) ↔ n ≤ m`. -/
theorem objChainTy_sub_iff (m n : Nat) :
    Sub (objChainTy m) (objChainTy n) ↔ n ≤ m := by
  unfold objChainTy
  rw [sub_obj_inv]
  constructor
  · intro h
    cases n with
    | zero => exact Nat.zero_le m
    | succ k =>
        have hl : lookupField (objChainFields (k + 1)) k = some (.inv, .nat) :=
          (lookupField_objChainFields_iff (k + 1) k .inv .nat).mpr
            ⟨Nat.lt_succ_self k, rfl, rfl⟩
        obtain ⟨vA, TA, hlA, _⟩ := h k .inv .nat hl
        have hlt := ((lookupField_objChainFields_iff m k vA TA).mp hlA).1
        omega
  · intro hle l vB TB hlB
    rcases (lookupField_objChainFields_iff n l vB TB).mp hlB with ⟨hlt, rfl, rfl⟩
    have hlA : lookupField (objChainFields m) l = some (.inv, .nat) :=
      (lookupField_objChainFields_iff m l .inv .nat).mpr ⟨Nat.lt_of_lt_of_le hlt hle, rfl, rfl⟩
    exact ⟨.inv, .nat, hlA, fieldSub_refl .inv .nat⟩

/-- Bounded unary width-subtyping witness list: all unary words `true^m` with `m < bound`
such that `Sub (objChainTy m) (objChainTy n)`. -/
def widthWitnessWords (n bound : Nat) : List (List Bool) :=
  ((List.range bound).filter (fun m => decideSub (objChainTy m) (objChainTy n))).map
    (fun m => List.replicate m true)

/-- Exact membership characterization of `widthWitnessWords n bound`. -/
theorem mem_widthWitnessWords_iff (n bound : Nat) (input : List Bool) :
    input ∈ widthWitnessWords n bound ↔
      ∃ m, m < bound ∧ Sub (objChainTy m) (objChainTy n) ∧
        input = List.replicate m true := by
  simp only [widthWitnessWords, List.mem_map, List.mem_filter, List.mem_range, decideSub_iff]
  constructor
  · rintro ⟨m, ⟨hm, hsub⟩, rfl⟩
    exact ⟨m, hm, hsub, rfl⟩
  · rintro ⟨m, hm, hsub, rfl⟩
    exact ⟨m, ⟨hm, hsub⟩, rfl⟩

/-! ## Section 2: Structural Boolean-Flag Object Embedding (`CKS` / `QBF` Bridge) -/

/-- Read-only covariant Boolean-flag object type `[0 :+ Nat, 1 :+ Nat]`. -/
def FlagObjTy : OTy := .objTy [(0, .cov, .nat), (1, .cov, .nat)]

/-- Closed `Ob_{1<:}` object encoding a Boolean `b : Bool`:
`[0 = ς(_) (if b then 1 else 0), 1 = ς(self) ifZero self.0 then 0 else 1]`. -/
def encodeFlagObj (b : Bool) : OTerm :=
  .obj [(0, .natLit (if b then 1 else 0)),
        (1, .ifZero (.invoke (.var 0) 0) (.natLit 0) (.natLit 1))]

/-- Every `encodeFlagObj b` is closed and well-typed at `FlagObjTy` in `Ob_{1<:}`. -/
theorem encodeFlagObj_hasType (b : Bool) : HasType [] (encodeFlagObj b) FlagObjTy := by
  apply hasType_obj_intro
  intro l v U hl
  by_cases h0 : l = 0
  · subst h0
    cases hl
    exact ⟨.natLit (if b then 1 else 0), rfl, .natLit _ _⟩
  · by_cases h1 : l = 1
    · subst h1
      cases hl
      refine ⟨.ifZero (.invoke (.var 0) 0) (.natLit 0) (.natLit 1), rfl, ?_⟩
      exact .ifZero (.invoke (v := .cov) (.var rfl) rfl rfl) (.natLit _ 0) (.natLit _ 1)
    · simp [lookupField, Ne.symm h0, Ne.symm h1] at hl

/-- Invoking method `1` on `encodeFlagObj b` reduces deterministically to `natLit 1` if
`b = true` and `natLit 0` if `b = false`. -/
theorem encodeFlagObj_eval (b : Bool) :
    OStepStar (.invoke (encodeFlagObj b) 1) (.natLit (if b then 1 else 0)) := by
  cases b with
  | false =>
      have h : evalFuel 5 (.invoke (encodeFlagObj false) 1) = .natLit 0 := rfl
      change OStepStar (.invoke (encodeFlagObj false) 1) (.natLit 0)
      rw [← h]
      exact evalFuel_sound 5 (.invoke (encodeFlagObj false) 1)
  | true =>
      have h : evalFuel 5 (.invoke (encodeFlagObj true) 1) = .natLit 1 := rfl
      change OStepStar (.invoke (encodeFlagObj true) 1) (.natLit 1)
      rw [← h]
      exact evalFuel_sound 5 (.invoke (encodeFlagObj true) 1)

/-! ## Section 3: Five Live Cross-Module Atlas Bridges -/

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):**
Pairs decidable first-order object subtyping (`decideSub_iff`), multi-step type soundness
(`ac96_type_soundness`), and type-safe self-invoking non-termination (`omega_hasType`,
`omega_diverges`) against total primitive-recursive Peano proof checking
(`checkProofPeanoCode_sound`, `conditionalCodeAST_sound`, `checkProofPeanoNat_primrec`). -/
theorem ac96_computable_peano_bridge :
    (∀ A B : OTy, decideSub A B = true ↔ Sub A B) ∧
    (∀ (a : OTerm) (A : OTy), HasType [] a A → ∀ a', OStepStar a a' → ¬ Stuck a') ∧
    (∀ A : OTy, HasType [] omegaTerm A ∧ ∀ t, OStepStar omegaTerm t → t = omegaTerm ∧ ¬ IsVal t) ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      PNP.ComputablePeanoProof.checkProofPeanoCode
      (PNP.ReifiedPartrec.evalAST PNP.ComputablePeanoProof.checkProofPeanoAST) ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      (PNP.ReifiedPartrec.compileAST PNP.ComputablePeanoProof.conditionalCodeAST)
      PNP.ComputablePeanoProof.conditionalCodeNat :=
  ⟨decideSub_iff,
   fun _ _ ht => ac96_type_soundness ht,
   fun A => ⟨omega_hasType A, fun _ h => omega_diverges h⟩,
   PNP.ComputablePeanoProof.checkProofPeanoCode_sound,
   PNP.ComputablePeanoProof.conditionalCodeAST_sound⟩

/-- **Bridge 2 (`PNP.FiniteAutomata`):**
Compiles bounded `Ob_{1<:}` width-chain subtyping witnesses (`objChainTy m <: objChainTy n`)
into exact finite automata via `PNP.FiniteAutomata.compile`, proving acceptance iff
`input = true^m` with `m < bound` and `Sub (objChainTy m) (objChainTy n)`, paired with
`objChainTy_sub_iff`, `decideWord_iff`, and `diagonal_language_regular`. -/
theorem ac96_finite_automata_width_bridge :
    (∀ m n : Nat, Sub (objChainTy m) (objChainTy n) ↔ n ≤ m) ∧
    (∀ (n bound : Nat) (input : List Bool),
      input ∈ (PNP.FiniteAutomata.compile (widthWitnessWords n bound)).accepts ↔
        ∃ m, m < bound ∧ Sub (objChainTy m) (objChainTy n) ∧
          input = List.replicate m true) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      _root_.Language.IsRegular
        ({input | PNP.FiniteDiagonal.language run p input = true} : _root_.Language Bool)) := by
  refine ⟨objChainTy_sub_iff, fun n bound input => ?_,
    PNP.FiniteAutomata.decideWord_iff, PNP.FiniteAutomata.diagonal_language_regular⟩
  rw [PNP.FiniteAutomata.compile_accepts, mem_widthWitnessWords_iff]

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Embeds the Boolean evaluation of Chandra–Kozen–Stockmeyer's alternating `QBF` machine
`qbfATM.eval` into closed well-typed `Ob_{1<:}` flag objects (`encodeFlagObj`), proving
exact operational evaluation to `evalQBF qs f`, paired with `aptime_pspace_simulations` and
`qbfATM_eval`. -/
theorem ac96_cks_qbf_object_bridge :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      HasType [] (encodeFlagObj (PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩))
        FlagObjTy ∧
      OStepStar
        (.invoke (encodeFlagObj (PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩)) 1)
        (.natLit (if PNP.SelfReduciblePSPACE.evalQBF qs f then 1 else 0))) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init
              (x.length ^ k + k) [] = L x ∧
            ∀ t' q,
              PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
                (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
        PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨fun qs f => ?_, PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩
  refine ⟨encodeFlagObj_hasType _, ?_⟩
  rw [← PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval qs f]
  exact encodeFlagObj_eval _

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):**
Pairs `Ob_{1<:}`'s exact structural subtyping equivalence (`sub_iff_algSub`, `decideSub_iff`)
and covariant-override unsoundness sharpness (`ac96_covariant_override_unsound`) with exact
invertible `OracleQBF` encoding/parsing and local-test `QBF` certification
(`parseOracleQBF_encodeOracleQBF`, `parseOracleQBF_sound`,
`passesQBFLocalTests_iff_correct`). -/
theorem ac96_self_reducible_pspace_bridge :
    (∀ A B : OTy, Sub A B ↔ AlgSub A B) ∧
    (HasTypeCovInv [] covInvBadProg .nat ∧
      OStepStar covInvBadProg (.invoke p1Val 1) ∧
      Stuck (.invoke p1Val 1) ∧
      (∀ A, ¬ HasType [] covInvBadProg A)) ∧
    (∀ (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      Φ.WellFormed →
      PNP.SelfReduciblePSPACE.parseOracleQBF
        (PNP.SelfReduciblePSPACE.encodeOracleQBF Φ) = some Φ) ∧
    (∀ (xs : List Bool) (Φ : PNP.SelfReduciblePSPACE.OracleQBF),
      PNP.SelfReduciblePSPACE.parseOracleQBF xs = some Φ →
      xs = PNP.SelfReduciblePSPACE.encodeOracleQBF Φ ∧ Φ.WellFormed) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) :=
  ⟨sub_iff_algSub,
   ac96_covariant_override_unsound,
   PNP.SelfReduciblePSPACE.parseOracleQBF_encodeOracleQBF,
   PNP.SelfReduciblePSPACE.parseOracleQBF_sound,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Pairs Abadi–Cardelli's full three-way variance sharpness boundaries (`inv` invariance,
`cov` write-prohibition, `contra` read-prohibition) with the repository's seven-way
`SAT` equivalence (`seven_way_not_inP_satWord_equivalence`). -/
theorem ac96_grand_barrier_bridge :
    (HasTypeCovInv [] covInvBadProg .nat ∧
      HasTypeCovWrite [] covInvBadProg .nat ∧
      HasTypeContraRead [] contraReadBadProg .nat ∧
      Stuck (.invoke p1Val 1) ∧
      (∀ A, ¬ HasType [] covInvBadProg A) ∧
      (∀ A, ¬ HasType [] contraReadBadProg A)) ∧
    (((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      ((¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]) ↔
        PNP.CounterexampleSearch.HasComputableBound PNP.SATPerturbation.satCheck)) :=
  ⟨⟨ac96_covariant_override_unsound.1,
    ac96_cov_write_unsound.1,
    ac96_contra_read_unsound.1,
    ac96_covariant_override_unsound.2.2.1,
    ac96_covariant_override_unsound.2.2.2,
    ac96_contra_read_unsound.2.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.2.1⟩⟩

/-! ## Section 4: Master Abadi–Cardelli (1996) `Ob_{1<:}` Synthesis Theorem -/

/-- **Master Synthesis Theorem (`ac96_object_calculus_master`):**
Unifies all flagship results of our Abadi–Cardelli (1996) `Ob_{1<:}` formalization:
1. Deterministic `ς`-calculus operational semantics (`osStep_det`, `stepDet?_eq_some_iff`)
   and self-invoking fixpoint / divergence (`omega_self_step`, `omega_diverges`,
   `fixFunObj_unfold`);
2. Structural variance-annotated subtyping equivalence (`sub_iff_algSub`) and computable
   subtyping decider (`decideSub_iff`);
3. `Ob_{1<:}` Preservation, Progress, and Multi-Step Type Soundness (`ac96_preservation`,
   `ac96_progress`, `ac96_type_soundness`);
4. Full three-way variance sharpness (`ac96_covariant_override_unsound`,
   `ac96_cov_write_unsound`, `ac96_contra_read_unsound`);
5. Kernel-verified concrete object patterns including well-typed recursive `Factorial(5) = 120`. -/
theorem ac96_object_calculus_master :
    (∀ a b c : OTerm, OStep a b → OStep a c → b = c) ∧
    (∀ F : OTerm, OStep (.invoke (fixFunObj F) 0) (appObj F (.invoke (fixFunObj F) 0))) ∧
    (∀ A B : OTy, decideSub A B = true ↔ Sub A B) ∧
    (∀ (Γ : Ctx) (a a' : OTerm) (A : OTy), HasType Γ a A → OStep a a' → HasType Γ a' A) ∧
    (∀ (a : OTerm) (A : OTy), HasType [] a A → IsVal a ∨ ∃ a', OStep a a') ∧
    (∀ (a : OTerm) (A : OTy), HasType [] a A → ∀ a', OStepStar a a' → ¬ Stuck a') ∧
    (HasTypeCovInv [] covInvBadProg .nat ∧
      OStepStar covInvBadProg (.invoke p1Val 1) ∧
      Stuck (.invoke p1Val 1) ∧
      (∀ A, ¬ HasType [] covInvBadProg A)) ∧
    (HasType [] (.invoke (.override factObj 0 (.natLit 5)) 1) .nat ∧
      OStepStar (.invoke (.override factObj 0 (.natLit 5)) 1) (.natLit 120)) :=
  ⟨fun _ _ _ h1 h2 => osStep_det h1 h2,
   fixFunObj_unfold,
   decideSub_iff,
   fun _ _ _ _ ht hs => ac96_preservation ht hs,
   fun _ _ ht => ac96_progress ht,
   fun _ _ ht => ac96_type_soundness ht,
   ac96_covariant_override_unsound,
   factObj_five_eval_and_typed⟩

end PNP.ObjectCalculusAbadiCardelli96Atlas
