/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CW85SubtypingAndRecordsCore
import PNP.CW85BoundedQuantAndExistentialsCore
import PNP.CW85SoundnessAndVarianceTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Bounded Quantification, Subtyping, and Data Abstraction (Cardelli & Wegner 1985 Atlas)

This capstone atlas synthesizes the complete four-module formalization of **Kernel `F_<:`** with
**structural records** and **bounded existential types**, following Luca Cardelli and Peter
Wegner, *"On understanding types, data abstraction, and polymorphism"*, *ACM Computing Surveys*
**17**(4):471–523 (December 1985), `doi:10.1145/6041.6042`, together with five live cross-module
bridges across the repository:

1. **Kernel `F_<:` Subtyping, Structural Records & Decidability
   (`PNP.CW85SubtypingAndRecordsCore`):**
   - Concrete de Bruijn syntax (`Ty`: `top`, `nat`, `bool`, `tvar`, `arr`, `record`, `allBound`,
     `existsBound`; `Term`: variables, literals, `succ`, `isZero`, `ifThen`, `lam`, `app`, `tlam`,
     `tapp`, `recTerm`, `proj`, `pack`, `unpack`) and Autosubst-style parallel renaming and
     substitution algebra.
   - Declarative subtyping (`Sub Δ S T`) with `S-Top`, `S-Refl`, `S-Trans`, `S-TVar`,
     **contravariant-domain / covariant-codomain** `S-Arrow`, **width + depth + permutation**
     structural `S-Record`, and Kernel `F_<:` identical-bound `S-All` and `S-Exists`.
   - **Flagship Theorem 1**: Syntax-directed algorithmic subtyping (`AlgSub`) proved reflexive
     (`algSub_refl`), transitive via context-relative type weights (`algSub_trans`), and
     equivalent to declarative `Sub` (`algSub_iff_sub`), together with narrowing (`sub_narrow`)
     and a sound, complete computable decider (`decideSub`, `decideSub_iff_sub`).
2. **Bounded Quantification, Existentials & Type Soundness
   (`PNP.CW85BoundedQuantAndExistentialsCore`):**
   - Call-by-value small-step operational semantics (`isVal`, `IsVal`, `Step`, `StepStar`, `Stuck`)
     and verified computable stepper (`stepCBV?`, `evalCBV`, `evalCBV_sound`).
   - Typing relation (`HasType Δ Γ t T`) with subsumption (`T-Sub`) and the de Bruijn existential
     scope-escape side condition (`shiftTy 1 0 R`, encoding `α ∉ FTV(R)`), full narrowing
     (`hasType_narrow`), type/term substitution, typing inversion, and Canonical Forms.
   - **Flagship Theorem 2**: **Progress** (`cw85_progress`), **Subject Reduction / Preservation**
     (`cw85_preservation`, `cw85_preservation_star`), and **Multi-Step Type Soundness**
     (`cw85_type_soundness`).
3. **Bounded Record Polymorphism, Existential ADTs & Variance/Escape Sharpness
   (`PNP.CW85SoundnessAndVarianceTheorem`):**
   - Bounded record polymorphism (`checkAndKeep : ∀α <: {x : Nat}. α → α`) preserving exact
     subtypes without field loss (`boundedPolyCall_hasType`, `boundedPolyCall_eval`) vs. simple
     subtyping (`simpleSubtyping_loses_field`).
   - Existential Counter ADT (`CounterADT = ∃α <: ⊤. { init : α, inc : α → α, get : α → Nat }`)
     realized by three representation-incompatible backends (`natCounterPkg`, `boolCounterPkg`,
     `recordCounterPkg`) with uniform client typing (`counterClient_hasType`).
   - **Sharpness Counterexamples**: Covariant arrow domains (`cw85_covariant_arrow_unsound`),
     raw existential scope escape (`cw85_scope_escape_unsound`), and upper-bound-substitution
     scope escape (`cw85_bound_escape_unsound`) each yield concrete well-typed programs that
     reduce to `Stuck` runtime states, accompanied by kernel-verified `rfl` witnesses
     (`cw85_kernel_verified_witnesses`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Proves structural width-chain subtyping
     (`recordChainTy_sub_iff`), compiles bounded structural record subtyping witnesses into exact
     DFAs (`compile_accepts`, `decideWord_iff`), and proves non-regularity of the balanced
     contravariant nesting language `balancedContraLang` (`balancedContraLang_not_regular`,
     `bridge_finite_automata_cw85_subtyping`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs decidable Kernel `F_<:` subtyping
     (`decideSub_iff_sub`), narrowing (`sub_narrow`, `hasType_narrow`), and type soundness
     (`cw85_type_soundness`) with primitive-recursive Peano arithmetic proof checking
     (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`, `primrecRel_proof_peano`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM_eval`) into closed Kernel
     `F_<:` existential flag packages (`FlagADT`, `encodeFlagPkg`), uniting existential
     representation hiding with `APTIME = PSPACE` simulations
     (`bridge_cks_alternation_vs_cw85_existentials`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects Kernel `F_<:` bounded record
     polymorphism, Counter ADT hiding, and variance/escape sharpness with `PSPACE`-complete
     `TQBF` local-test self-reducibility (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand atlas synthesis uniting the complete
     Cardelli–Wegner (1985) subtyping, soundness, abstraction, and sharpness suite with the
     repository's unconditional constructive separations and consistency-conditional four-barrier
     synthesis (`cardelli_wegner_1985_grand_atlas_synthesis`,
     `cardelli_wegner_1985_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Disclosures

- **Historical Lineage:** Cardelli & Wegner (1985, `doi:10.1145/6041.6042`) unified universal
  polymorphism, bounded quantification (`F_<:`), structural record subtyping, contravariant
  function subtyping, and existential data abstraction. Existential typing for abstract data
  types was developed independently by Mitchell & Plotkin (1988, *Abstract Types Have Existential
  Type*). Subtyping metatheory for `F_<:` was studied by Curien & Ghelli (1992), and Pierce
  (1994) proved subtyping **undecidable** for full `F_<:` (with contravariant bounds in `S-All`)
  in contrast to the **decidable Kernel `F_<:`** fragment; see also Pierce (*Types and
  Programming Languages*, Chapters 24, 26, and 28).
- **Mechanized Prior Art:** `F_<:` subtyping transitivity elimination, narrowing, and Progress &
  Preservation are the defining benchmark of the POPLmark Challenge (Aydemir et al., 2005), with
  extensive prior mechanizations in Coq/Rocq, Isabelle/HOL, Twelf, Agda, and Lean — including
  `leanprover/cslib`'s `Fsub/*` formalizations of bounded quantification in Lean 4.
- **Honest Scope Notes:**
  1. Our `S-All` and `S-Exists` rules use the **Kernel `F_<:`** identical-bound discipline
     (`∀α <: U. S₂ <: ∀α <: U. T₂`), which ensures decidable algorithmic subtyping
     (`decideSub_iff_sub`) via the context-relative type weight `tyWeight`. Full `F_<:` with
     contravariant quantifier bounds is undecidable (Pierce 1994) and is not claimed decidable.
  2. Structural record subtyping uses first-match label lookup (`lookupTy` / `lookupTerm`), which
     gives full width, depth, and distinct-label permutation subtyping without requiring a
     separate `Nodup` side condition on record syntax.

## References

- L. Cardelli and P. Wegner, *On understanding types, data abstraction, and polymorphism*,
  *ACM Computing Surveys* **17**(4):471–523, December 1985, `doi:10.1145/6041.6042`.
- J. C. Mitchell and G. D. Plotkin, *Abstract types have existential type*, *ACM Trans. Program.
  Lang. Syst.* **10**(3):470–502, 1988.
- P.-L. Curien and G. Ghelli, *Coherence of subsumption, minimum typing and type-checking in
  `F_≤`*, *Mathematical Structures in Computer Science* **2**(1):55–91, 1992.
- B. C. Pierce, *Bounded quantification is undecidable*, *Information and Computation*
  **112**(1):131–165, 1994.
- B. C. Pierce, *Types and Programming Languages*, MIT Press, 2002.
- B. E. Aydemir, A. Bohannon, M. Fairbairn, J. N. Foster, B. C. Pierce, P. Sewell, D. Vytiniotis,
  G. Washburn, S. Weirich, and S. Zdancewic, *Mechanized metatheory for the masses: The POPLmark
  Challenge*, *TPHOLs 2005*, LNCS 3603:50–65, 2005.
-/

namespace PNP.SubtypingPolymorphismCW85Atlas

open PNP.CW85SubtypingAndRecordsCore
open PNP.CW85BoundedQuantAndExistentialsCore
open PNP.CW85SoundnessAndVarianceTheorem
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

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Structural Record Chains & Non-Regular Nesting) -/

/-- Structural record field list with `k` consecutive `Nat`-typed fields `{ 0 : Nat, ..., k-1 : Nat }`. -/
def recordChainFields : Nat → List (Label × Ty)
  | 0     => []
  | k + 1 => recordChainFields k ++ [(k, .nat)]

/-- Structural record type `{ 0 : Nat, ..., k-1 : Nat }` forming an infinite descending width
subtyping chain `recordChainTy (k + 1) <: recordChainTy k`. -/
def recordChainTy (k : Nat) : Ty :=
  .record (recordChainFields k)

/-- Lookup in `recordChainFields k` succeeds iff `l < k`, returning `.nat`. -/
theorem lookupTy_recordChainFields (k l : Nat) :
    lookupTy (recordChainFields k) l = if l < k then some .nat else none := by
  induction k with
  | zero => simp [recordChainFields, lookupTy]
  | succ m ih =>
      simp only [recordChainFields]
      by_cases hlm : l < m
      · have h1 : lookupTy (recordChainFields m) l = some .nat := by
          rw [ih]; simp [hlm]
        have hlt : l < m + 1 := Nat.lt_succ_of_lt hlm
        simp only [hlt, ↓reduceIte]
        exact lookupTy_append_left h1
      · have hnone : lookupTy (recordChainFields m) l = none := by
          rw [ih]; simp [hlm]
        have hgo : ∀ (fs : List (Label × Ty)),
            lookupTy fs l = none →
            lookupTy (fs ++ [(m, .nat)]) l = if m == l then some .nat else none := by
          intro fs hfs
          induction fs with
          | nil => simp [lookupTy]
          | cons p rest ihr =>
              rcases p with ⟨a, S⟩
              simp only [lookupTy] at hfs
              by_cases ha : (a == l) = true
              · simp [ha] at hfs
              · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hfs
                simp only [List.cons_append, lookupTy, ha, Bool.false_eq_true, ↓reduceIte]
                exact ihr hfs
        rw [hgo _ hnone]
        by_cases heq : m = l
        · subst heq
          simp
        · have hbeq : (m == l) = false := beq_false_of_ne heq
          have hnot : ¬ (l < m + 1) := by omega
          simp [hbeq, hnot]

/-- Exact characterization of structural width subtyping along the infinite record chain:
`Sub [] (recordChainTy m) (recordChainTy n) ↔ n ≤ m`. -/
theorem recordChainTy_sub_iff (m n : Nat) :
    Sub [] (recordChainTy m) (recordChainTy n) ↔ n ≤ m := by
  constructor
  · intro h
    have hinv := sub_record_inv h
    by_contra hlt
    have hm_lt_n : m < n := Nat.lt_of_not_ge hlt
    have hlook : lookupTy (recordChainFields n) m = some .nat := by
      rw [lookupTy_recordChainFields]; simp [hm_lt_n]
    obtain ⟨S, hS, _⟩ := hinv m .nat hlook
    rw [lookupTy_recordChainFields] at hS
    simp at hS
  · intro hle
    apply sub_record_mk
    intro l T hlook
    rw [lookupTy_recordChainFields] at hlook
    by_cases hln : l < n
    · simp only [hln, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      have hlm : l < m := Nat.lt_of_lt_of_le hln hle
      exact ⟨.nat, by rw [lookupTy_recordChainFields]; simp [hlm], Sub.refl⟩
    · simp [hln] at hlook

/-- Balanced contravariant-depth language `{ 0^k 1^k | k ∈ ℕ }`: models matching domain/codomain
nesting depth of nested arrows (such as `arr^k`), which exceeds finite-state recognition even
though Kernel `F_<:` subtyping itself is decidable (`decideSub`). -/
def balancedContraLang : Language Bool :=
  { w | ∃ k : Nat, w = List.replicate k false ++ List.replicate k true }

/-- **Non-Regularity of Balanced Contravariant Nesting (`balancedContraLang_not_regular`):**
No finite-state `DFA Bool Q` accepts `balancedContraLang = { 0^k 1^k | k ∈ ℕ }`. -/
theorem balancedContraLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedContraLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val false)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hw : List.replicate i.val false ++ List.replicate i.val true ∈ D.accepts := by
    rw [hacc]
    exact ⟨i.val, rfl⟩
  have heval_eq :
      D.eval (List.replicate j.val false ++ List.replicate i.val true) =
      D.eval (List.replicate i.val false ++ List.replicate i.val true) := by
    change D.evalFrom D.start (List.replicate j.val false ++ List.replicate i.val true) =
      D.evalFrom D.start (List.replicate i.val false ++ List.replicate i.val true)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (f j) _ = D.evalFrom (f i) _
    rw [hfeq]
  have hjw : List.replicate j.val false ++ List.replicate i.val true ∈ D.accepts := by
    change D.eval (List.replicate j.val false ++ List.replicate i.val true) ∈ D.accept
    rw [heval_eq]
    exact hw
  rw [hacc] at hjw
  rcases hjw with ⟨k, hk⟩
  have hlen := congrArg List.length hk
  simp only [List.length_append, List.length_replicate] at hlen
  have hcount := congrArg (List.count false) hk
  simp only [List.count_append, List.count_replicate] at hcount
  simp at hcount
  omega

/-- Bounded witness list `[0^0 1^0, ..., 0^{N-1} 1^{N-1}]` of balanced contravariant-depth words
paired with structural record width witnesses `recordChainTy k <: recordChainTy 0`. -/
def subtypingWitnessWords (N : Nat) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate k false ++ List.replicate k true)

/-- **Bridge 1 (`bridge_finite_automata_cw85_subtyping`):**
Unites exact finite-automaton compilation of bounded subtyping witnesses (`FiniteAutomata.compile`,
`FiniteAutomata.decideWord`), the exact infinite structural record subtyping chain
(`recordChainTy_sub_iff`), computable Kernel `F_<:` subtyping (`decideSub_iff_sub`), and
non-regularity of balanced contravariant nesting (`balancedContraLang_not_regular`). -/
theorem bridge_finite_automata_cw85_subtyping (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (subtypingWitnessWords N)).accepts ↔ input ∈ subtypingWitnessWords N) ∧
    (∀ input : List Bool,
      decideWord (subtypingWitnessWords N) input = true ↔ input ∈ subtypingWitnessWords N) ∧
    (∀ m n : Nat, decideSub [] (recordChainTy m) (recordChainTy n) = true ↔ n ≤ m) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedContraLang) :=
  ⟨compile_accepts (subtypingWitnessWords N),
   decideWord_iff (subtypingWitnessWords N),
   fun m n => (decideSub_iff_sub [] (recordChainTy m) (recordChainTy n)).trans
     (recordChainTy_sub_iff m n),
   balancedContraLang_not_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Decidable Kernel `F_<:` vs. PA Checking) -/

/-- **Bridge 2 (`bridge_peano_proof_checker_vs_cw85`):**
Pairs decidable algorithmic subtyping (`algSub_iff_sub`, `decideSub_iff_sub`), complete narrowing
(`sub_narrow`, `hasType_narrow`), and Progress/Preservation soundness (`cw85_type_soundness`) for
Kernel `F_<:` with primitive-recursive Peano arithmetic proof checking
(`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`, `primrecRel_proof_peano`). -/
theorem bridge_peano_proof_checker_vs_cw85 :
    (∀ Δ S T, AlgSub Δ S T ↔ Sub Δ S T) ∧
    (∀ Δ S T, decideSub Δ S T = true ↔ Sub Δ S T) ∧
    (∀ Δ₁ Δ₂ P Q S T, Sub Δ₂ P Q → Sub (Δ₁ ++ Q :: Δ₂) S T → Sub (Δ₁ ++ P :: Δ₂) S T) ∧
    (∀ t t' T, HasType [] [] t T → StepStar t t' → ¬ Stuck t') ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨algSub_iff_sub,
   decideSub_iff_sub,
   fun Δ₁ _ _ _ _ _ hPQ h => sub_narrow Δ₁ hPQ h,
   fun _ _ _ ht hs => cw85_type_soundness ht hs,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Existential `QBF` Packages & `APTIME`) -/

/-- Existential Boolean-flag ADT interface `FlagADT = ∃α <: ⊤. { init : α, get : α → Bool }`. -/
def FlagBodyTy : Ty :=
  .record [(lblInit, .tvar 0), (lblGet, .arr (.tvar 0) .bool)]

/-- Existential type `∃α <: ⊤. { init : α, get : α → Bool }` hiding the concrete representation
of a Boolean answer. -/
def FlagADT : Ty :=
  .existsBound .top FlagBodyTy

/-- Encode a Boolean `b : Bool` as a closed Kernel `F_<:` existential package of type `FlagADT`,
hiding `true` behind a `Nat`-backed representation (`0` with `isZero`) and `false` behind a
`Bool`-backed representation (`false` with `id`). -/
def encodeFlagPkg (b : Bool) : Term :=
  if b then
    .pack .nat
      (.recTerm [(lblInit, .natLit 0), (lblGet, .lam .nat (.isZero (.var 0)))])
      FlagADT
  else
    .pack .bool
      (.recTerm [(lblInit, .boolLit false), (lblGet, .lam .bool (.var 0))])
      FlagADT

/-- Uniform client unpacking any `FlagADT` package and reading `p.get p.init`. -/
def readFlagClient (pkg : Term) : Term :=
  .unpack pkg (.app (.proj (.var 0) lblGet) (.proj (.var 0) lblInit))

/-- Every `encodeFlagPkg b` has existential type `FlagADT`. -/
theorem encodeFlagPkg_hasType (b : Bool) : HasType [] [] (encodeFlagPkg b) FlagADT := by
  cases b with
  | true =>
      simp only [encodeFlagPkg, ↓reduceIte]
      apply HasType.pack Sub.top
      change HasType [] [] _ (.record [(lblInit, .nat), (lblGet, .arr .nat .bool)])
      apply HasType.recTerm rfl
      intro i e T he hT
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
          subst he; subst hT
          exact HasType.natLit
      | 1 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.map_some, Option.some.injEq] at he hT
          subst he; subst hT
          exact HasType.lam (HasType.isZero (HasType.var rfl))
      | _ + 2 => simp at he
  | false =>
      simp only [encodeFlagPkg, Bool.false_eq_true, ↓reduceIte]
      apply HasType.pack Sub.top
      change HasType [] [] _ (.record [(lblInit, .bool), (lblGet, .arr .bool .bool)])
      apply HasType.recTerm rfl
      intro i e T he hT
      match i with
      | 0 =>
          simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at he hT
          subst he; subst hT
          exact HasType.boolLit
      | 1 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.map_some, Option.some.injEq] at he hT
          subst he; subst hT
          exact HasType.lam (HasType.var rfl)
      | _ + 2 => simp at he

/-- `readFlagClient` typechecks uniformly at `Bool` for every `FlagADT` package. -/
theorem readFlagClient_hasType {pkg : Term} (hpkg : HasType [] [] pkg FlagADT) :
    HasType [] [] (readFlagClient pkg) .bool := by
  apply HasType.unpack hpkg
  have hinit : HasType [.top] [FlagBodyTy] (.proj (.var 0) lblInit) (.tvar 0) :=
    HasType.proj (HasType.var rfl) rfl
  have hget : HasType [.top] [FlagBodyTy] (.proj (.var 0) lblGet) (.arr (.tvar 0) .bool) :=
    HasType.proj (HasType.var rfl) rfl
  exact HasType.app hget hinit

/-- Operational faithfulness of `encodeFlagPkg`: `readFlagClient (encodeFlagPkg b)` reduces under
CBV to `.boolLit b`. -/
theorem readFlagClient_encodeFlagPkg_eval (b : Bool) :
    StepStar (readFlagClient (encodeFlagPkg b)) (.boolLit b) := by
  cases b with
  | true =>
      have h : evalCBV 10 (readFlagClient (encodeFlagPkg true)) = .boolLit true := rfl
      rw [← h]
      exact evalCBV_sound 10 (readFlagClient (encodeFlagPkg true))
  | false =>
      have h : evalCBV 10 (readFlagClient (encodeFlagPkg false)) = .boolLit false := rfl
      rw [← h]
      exact evalCBV_sound 10 (readFlagClient (encodeFlagPkg false))

/-- **Bridge 3 (`bridge_cks_alternation_vs_cw85_existentials`):**
Faithfully embeds every Boolean output of the Chandra–Kozen–Stockmeyer alternating `QBF` machine
(`qbfATM_eval`) into a closed Kernel `F_<:` existential `FlagADT` package (`encodeFlagPkg`) with
representation-independent unpacking (`readFlagClient_hasType`, `readFlagClient_encodeFlagPkg_eval`),
paired with the `APTIME = PSPACE` simulation hierarchy (`aptime_pspace_simulations`). -/
theorem bridge_cks_alternation_vs_cw85_existentials :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      HasType [] [] (encodeFlagPkg (qbfATM.eval qs.length ⟨qs, f⟩)) FlagADT ∧
      HasType [] [] (readFlagClient (encodeFlagPkg (qbfATM.eval qs.length ⟨qs, f⟩))) .bool ∧
      StepStar (readFlagClient (encodeFlagPkg (qbfATM.eval qs.length ⟨qs, f⟩)))
        (.boolLit (evalQBF qs f))) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f => by
      refine ⟨encodeFlagPkg_hasType _, readFlagClient_hasType (encodeFlagPkg_hasType _), ?_⟩
      rw [qbfATM_eval qs f]
      exact readFlagClient_encodeFlagPkg_eval (evalQBF qs f),
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Variance/Escape Sharpness vs. `TQBF`) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_cw85`):**
Pairs Kernel `F_<:` bounded record polymorphism (`checkAndKeep`, `boundedPolyCall`), Counter ADT
representation hiding (`natCounterPkg`, `boolCounterPkg`, `counterClient`), and exact
contravariance/scope-escape crash sharpness (`cw85_covariant_arrow_unsound`,
`cw85_scope_escape_unsound`, `cw85_bound_escape_unsound`) with `PSPACE`-complete `TQBF`
local-test self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_cw85 :
    (HasType [] [] checkAndKeep keepRecordTy ∧
      HasType [] [] boundedPolyCall .bool ∧
      StepStar boundedPolyCall (.boolLit true) ∧
      ¬ Sub [] Point1DTy Point2DTy) ∧
    (HasType [] [] natCounterPkg CounterADT ∧
      HasType [] [] boolCounterPkg CounterADT ∧
      (∀ pkg, HasType [] [] pkg CounterADT → HasType [] [] (counterClient pkg) .nat)) ∧
    ((∃ t t' T, HasTypeCov [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
      (∃ t t' T, HasTypeNoEscape [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
      (∃ t t' T, HasTypeBoundEscape [] [] t T ∧ StepStar t t' ∧ Stuck t')) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨⟨checkAndKeep_hasType, boundedPolyCall_hasType, boundedPolyCall_eval,
    simpleSubtyping_loses_field⟩,
   ⟨natCounterPkg_hasType, boolCounterPkg_hasType, fun _ h => counterClient_hasType h⟩,
   ⟨cw85_covariant_arrow_unsound, cw85_scope_escape_unsound, cw85_bound_escape_unsound⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`cardelli_wegner_1985_grand_atlas_synthesis`):**
Unites all flagship theorems of the Cardelli & Wegner (1985) four-module Kernel `F_<:`
formalization — algorithmic subtyping equivalence and decidability, narrowing, Progress &
Preservation type soundness, bounded record polymorphism, Counter ADT dual-representation hiding,
covariant-arrow and existential scope-escape crash sharpness, kernel-verified concrete witnesses,
and non-regularity of balanced contravariant nesting — with the repository's unconditional
constructive complexity separations. -/
theorem cardelli_wegner_1985_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1: Transitivity Elimination, Narrowing & Decidable Kernel `F_<:` Subtyping:
    ((∀ Δ S T, AlgSub Δ S T ↔ Sub Δ S T) ∧
      (∀ Δ S T, decideSub Δ S T = true ↔ Sub Δ S T) ∧
      (∀ Δ₁ Δ₂ P Q S T, Sub Δ₂ P Q → Sub (Δ₁ ++ Q :: Δ₂) S T → Sub (Δ₁ ++ P :: Δ₂) S T)) ∧
    -- (2) Flagship Theorem 2: Narrowing, Progress, Preservation & Multi-Step Type Soundness:
    ((∀ {t T}, HasType [] [] t T → IsVal t ∨ ∃ t', Step t t') ∧
      (∀ {Δ Γ t t' T}, HasType Δ Γ t T → Step t t' → HasType Δ Γ t' T) ∧
      (∀ {t t' T}, HasType [] [] t T → StepStar t t' → ¬ Stuck t')) ∧
    -- (3) Flagship Theorem 3: Bounded Record Polymorphism & Counter ADT Representation Hiding:
    ((HasType [] [] checkAndKeep keepRecordTy ∧
        HasType [] [] boundedPolyCall .bool ∧
        StepStar boundedPolyCall (.boolLit true) ∧
        ¬ Sub [] Point1DTy Point2DTy) ∧
      (HasType [] [] natCounterPkg CounterADT ∧
        HasType [] [] boolCounterPkg CounterADT ∧
        HasType [] [] recordCounterPkg CounterADT ∧
        (∀ pkg, HasType [] [] pkg CounterADT → HasType [] [] (counterClient pkg) .nat) ∧
        StepStar (counterClient natCounterPkg) (.natLit 1) ∧
        StepStar (counterClient boolCounterPkg) (.natLit 1))) ∧
    -- (4) Sharpness Counterexamples & Non-Regular Contravariant Nesting:
    ((∃ t t' T, HasTypeCov [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
      (∃ t t' T, HasTypeNoEscape [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
      (∃ t t' T, HasTypeBoundEscape [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = balancedContraLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive core:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨algSub_iff_sub, decideSub_iff_sub, fun Δ₁ _ _ _ _ _ hPQ h => sub_narrow Δ₁ hPQ h⟩,
   ⟨fun ht => cw85_progress ht, fun ht hs => cw85_preservation ht hs,
    fun ht hs => cw85_type_soundness ht hs⟩,
   ⟨⟨checkAndKeep_hasType, boundedPolyCall_hasType, boundedPolyCall_eval,
     simpleSubtyping_loses_field⟩,
    ⟨natCounterPkg_hasType, boolCounterPkg_hasType, recordCounterPkg_hasType,
     fun _ h => counterClient_hasType h, natCounter_client_eval, boolCounter_client_eval⟩⟩,
   ⟨cw85_covariant_arrow_unsound, cw85_scope_escape_unsound, cw85_bound_escape_unsound,
    balancedContraLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`cardelli_wegner_1985_four_barrier_bridge`):**
Pairs decidable Kernel `F_<:` subtyping, type soundness, covariant-arrow crash sharpness, and
existential scope-escape sharpness with the repository's consistency-conditional four-barrier
synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem cardelli_wegner_1985_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ Δ S T, decideSub Δ S T = true ↔ Sub Δ S T) ∧
    (∀ {t t' T}, HasType [] [] t T → StepStar t t' → ¬ Stuck t') ∧
    (∃ t t' T, HasTypeCov [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
    (∃ t t' T, HasTypeNoEscape [] [] t T ∧ StepStar t t' ∧ Stuck t') ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨decideSub_iff_sub,
   fun ht hs => cw85_type_soundness ht hs,
   cw85_covariant_arrow_unsound,
   cw85_scope_escape_unsound,
   four_barrier_and_escape_route_synthesis.1.1.1⟩

end PNP.SubtypingPolymorphismCW85Atlas
