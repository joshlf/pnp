/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rogers58AcceptableNumberingCore
import PNP.Rogers58PaddingAndTranslationCore
import PNP.Rogers58IsomorphismTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Rogers (`1958`) Acceptable Programming Systems & Isomorphism Atlas

Unified capstone atlas synthesizing the formalization of Hartley Rogers Jr., *"Gödel numberings
of partial recursive functions"*, *Journal of Symbolic Logic* 23(3):331–341 (1958)
(`doi:10.2307/2964292`), and bridging it to five live repository modules:

1. **Acceptable Numbering Core (`PNP.Rogers58AcceptableNumberingCore`):**
   - `Numbering`, `HasUniversalEval`, `CoversPartrec`, `HasSmn`, `Translatable`,
     `InjTranslatable`, `BiTranslatable`, `InjBiTranslatable`, `NumIso`, and
     `AcceptableNumbering`.
   - `stdNum_acceptable`: Mathlib's canonical `Nat.Partrec.Code` numbering is acceptable.
   - `rogers58_acceptable_iff_biTranslatable_std` and
     `rogers58_acceptable_iff_universal_computable`: Rogers' universal translation
     characterizations.
2. **Padding Lemma, Injective Translation Upgrade, & Invariance
   (`PNP.Rogers58PaddingAndTranslationCore`):**
   - Parametric and non-parametric Kleene Second Recursion Theorem and Rogers' Fixed-Point
     Theorem inside arbitrary acceptable numberings.
   - Flagship Lemma 1 (`rogers58_padding_lemma`, `rogers58_padding_infinitely_many_indices`):
     constructive strictly-increasing padding function in every acceptable programming system.
   - Flagship Lemma 2 (`rogers58_translatable_to_strictMono_translation`,
     `rogers58_translatable_to_injTranslatable`): upgrading any computable translation into an
     acceptable numbering to a strictly increasing (injective) computable translation.
   - Representation-invariance of Rice's Theorem (`rogers58_rice_theorem`,
     `rogers58_rice_index_set`) and halting undecidability (`rogers58_halting_undecidable`,
     `rogers58_diag_halting_undecidable`) across all acceptable numberings.
3. **Rogers' Isomorphism Theorem & Sharpness (`PNP.Rogers58IsomorphismTheorem`):**
   - Explicit kernel-executable bounded-fuel back-and-forth bijection (`stageList`, `csbMap`,
     `csbInv`, `effective_cantor_schroeder_bernstein`).
   - Flagship Theorem 1 (`rogers58_isomorphism_theorem`,
     `rogers58_isomorphism_theorem_bijective`, `rogers58_acceptable_iff_numIso_std`): any two
     acceptable programming systems are recursively isomorphic.
   - Flagship Theorem 2 (`rogers58_sharpness_and_separations`): explicit non-acceptable
     witnesses (`nonCompNum`, `constNum`, `noSmnNum`, `uniquePartrecNum`) demonstrating
     indispensability of every axiom, strict separation of `BiTranslatable` from `NumIso`
     (`singleConstNum` vs. `dup0ConstNum` vs. `infPad0ConstNum`), and kernel-verified concrete
     witnesses (`concrete_stdCodePad_strictMono_witness`, `concrete_csb_backAndForth_witness`).
4. **Five Live Cross-Module Bridges (this module):**
   - **`PNP.ComputablePeanoProof`:** Proves the `Peano` proof-checker evaluator
     `peanoProofCheckPart` and proof-search semidecider `peanoProvableSearchPart` are partial
     computable, hence represented with infinitely many indices in every acceptable numbering
     `φ`, with undecidable exact-index fibers by Rice's theorem in `φ` and isomorphic index
     correspondence across any two acceptable systems `φ, ψ`.
   - **`PNP.FiniteAutomata`:** Shows every compiled finite regular language indicator
     `compiledDFAPart words` has infinitely many indices in every acceptable numbering `φ` with
     undecidable index fiber, while contrasting finite-multiplicity computable numberings
     (`singleConstNum` vs. `dup0ConstNum`) against acceptable systems.
   - **`PNP.SelfReduciblePSPACE`:** Encodes `SelfReduciblePSPACE.qbfWord` (`TQBF`) as a unary
     partial computable function `qbfPartEval` that is represented with infinitely many indices
     and undecidable index fiber in every acceptable numbering `φ`, highlighting the contrast
     between Rogers' representation-invariance of computability and the encoding sensitivity of
     polynomial-time complexity.
   - **`PNP.CKSAPTimeEqPSPACETheorem`:** Pairs Rogers' unbounded computable isomorphism
     (`rogers58_isomorphism_theorem`) and padding (`rogers58_padding_lemma`) with
     Chandra–Kozen–Stockmeyer's resource-bounded `APTIME = PSPACE` simulations (`qbfATM_eval`,
     `aptime_pspace_simulations`).
   - **`PNP.GrandBarrierSynthesis`:** Grand capstone uniting Rogers (1958) with the five live
     bridges and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.

## Honest Prior-Art & Scope Disclosures

- **Prior art credited:**
  - Hartley Rogers Jr., *"Gödel numberings of partial recursive functions"*, *J. Symbolic Logic*
    23(3):331–341 (1958), `doi:10.2307/2964292` (acceptable programming systems, padding,
    injective translation upgrade, and recursive isomorphism).
  - Mathlib's `Nat.Partrec.Code` formalization (Mario Carneiro, *Formalizing computability
    theory via partial recursive functions*, 2019), providing the canonical numbering `stdNum`,
    `Code.curry`, and universal `Code.eval_part` used as our reference system.
  - John Myhill (1955) for the effective Cantor–Schröder–Bernstein back-and-forth isomorphism
    method; Henry Gordon Rice (1953) for Rice's theorem; and Richard M. Friedberg (1958) for
    the existence of a *computable* one-one numbering of all partial recursive functions.
- **Scope boundary on `uniquePartrecNum` vs. Friedberg (1958):** Our witness `uniquePartrecNum`
  uses classical minimization over `stdNum` to prove that a one-one numbering of all unary
  partial computable functions violates Rogers' Padding Lemma and cannot be acceptable.
  Friedberg's 1958 finite-injury priority theorem — showing that a *computable* (`Partrec₂`)
  one-one numbering of all partial computable functions exists — is outside the scope of this
  formalization.
- **Computability invariance vs. polynomial-time complexity:** Rogers' isomorphism theorem
  yields an *unbounded* computable bijection between any two acceptable programming systems.
  Unlike computability, polynomial-time and polynomial-space complexity classes (`P`, `NP`,
  `PSPACE`) depend sensitively on machine models and input/program encodings; this atlas makes
  no claim toward resolving unrelativized `P vs NP` or polynomial-time isomorphism conjectures.
-/

namespace PNP.AcceptableNumberingsRogers58Atlas

open Denumerable Encodable
open PNP.Rogers58
open FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Bridge 1: `PNP.ComputablePeanoProof` — Peano Proof Checking in Every Acceptable System -/

/-- Unary partial computable evaluator encoding `ComputablePeanoProof.checkProofPeanoNat` on
paired inputs `(d, φ)`: returns `1` if `d` is a valid `Peano` proof of formula code `φ`, and
`0` otherwise. -/
def peanoProofCheckPart : ℕ →. ℕ :=
  fun p =>
    Part.some
      (if PNP.ComputablePeanoProof.checkProofPeanoNat p.unpair.1 p.unpair.2 then 1 else 0)

/-- Partial computable semidecider for `Peano` provability: on formula code `φ`, searches for
the least `d` satisfying `checkProofPeanoNat d φ`. -/
def peanoProvableSearchPart : ℕ →. ℕ :=
  fun φ =>
    let p : ℕ →. Bool := fun d => Part.some (PNP.ComputablePeanoProof.checkProofPeanoNat d φ)
    Nat.rfind p

/-- `peanoProofCheckPart` is partial computable via `ComputablePeanoProof.checkProofPeanoNat_primrec`. -/
theorem peanoProofCheckPart_partrec : Partrec peanoProofCheckPart := by
  have hcheck : Computable (fun p : ℕ =>
      PNP.ComputablePeanoProof.checkProofPeanoNat p.unpair.1 p.unpair.2) :=
    (PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)).to_comp
  have hval : Computable (fun p : ℕ =>
      if PNP.ComputablePeanoProof.checkProofPeanoNat p.unpair.1 p.unpair.2 then 1 else 0) := by
    refine (Computable.cond hcheck (Computable.const 1) (Computable.const 0)).of_eq fun p => ?_
    cases PNP.ComputablePeanoProof.checkProofPeanoNat p.unpair.1 p.unpair.2 <;> rfl
  exact hval.partrec

/-- `peanoProvableSearchPart` is partial computable, and its domain is exact `Peano`
provability. -/
theorem peanoProvableSearchPart_partrec_and_dom :
    Partrec peanoProvableSearchPart ∧
    ∀ φ : ℕ, (peanoProvableSearchPart φ).Dom ↔ ∃ d : ℕ, Proof (V := ℕ) Peano d φ := by
  have hcheck : Computable₂ (fun φ d : ℕ => PNP.ComputablePeanoProof.checkProofPeanoNat d φ) :=
    (PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp Primrec.snd Primrec.fst).to_comp
  refine ⟨Partrec.rfind hcheck.partrec₂, fun φ => ?_⟩
  let p : ℕ →. Bool := fun d => Part.some (PNP.ComputablePeanoProof.checkProofPeanoNat d φ)
  change (Nat.rfind p).Dom ↔ ∃ d : ℕ, Proof (V := ℕ) Peano d φ
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨d, hd, _⟩
    exact ⟨d, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp
      (Part.mem_some_iff.mp hd).symm⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, Part.mem_some_iff.mpr
      ((PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hd).symm,
      fun _ => trivial⟩

/-- **Bridge 1 (`rogers58_peano_proof_invariance_bridge`):**
In every acceptable programming system `φ`, both the primitive-recursive `Peano` proof checker
`peanoProofCheckPart` and the provability semidecider `peanoProvableSearchPart` have infinitely
many indices (by Rogers' Padding Lemma), their exact-index fibers are undecidable (by Rice's
theorem in `φ`), and any two acceptable systems `φ, ψ` have a computable bijection matching
their `Peano`-checker indices identically. -/
theorem rogers58_peano_proof_invariance_bridge {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hψ : AcceptableNumbering ψ) :
    {e : ℕ | φ e = peanoProofCheckPart}.Infinite ∧
    {e : ℕ | φ e = peanoProvableSearchPart}.Infinite ∧
    ¬ ComputablePred (fun e => φ e = peanoProofCheckPart) ∧
    ∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧
      ∀ e : ℕ, φ e = peanoProofCheckPart ↔ ψ (h e) = peanoProofCheckPart := by
  have hinf1 := rogers58_every_partrec_has_infinitely_many_indices hφ peanoProofCheckPart_partrec
  have hinf2 :=
    rogers58_every_partrec_has_infinitely_many_indices hφ peanoProvableSearchPart_partrec_and_dom.1
  have hnotdec : ¬ ComputablePred (fun e => φ e = peanoProofCheckPart) := by
    intro hdec
    have hnone : Partrec (fun _ : ℕ => (Part.none : Part ℕ)) := Partrec.none
    have heq : (fun _ : ℕ => (Part.none : Part ℕ)) = peanoProofCheckPart :=
      rogers58_rice_theorem hφ {f | f = peanoProofCheckPart} hdec
        peanoProofCheckPart_partrec hnone rfl
    have h0 := congrFun heq 0
    have hdom : (Part.none : Part ℕ).Dom := by
      rw [h0]
      exact Part.some_dom _
    exact Part.not_none_dom hdom
  rcases rogers58_isomorphism_theorem_bijective hφ hψ with ⟨h, hh, hbij, hsem⟩
  refine ⟨hinf1, hinf2, hnotdec, h, hh, hbij, fun e => ?_⟩
  rw [hsem e]

/-! ## Bridge 2: `PNP.FiniteAutomata` — Compiled Regular Languages & Multiplicity Separation -/

/-- Unary partial computable indicator for the natural-number coded regular language accepted by
`FiniteAutomata.compile words`: returns `1` when `n` encodes a word accepted by `compile words`
and `0` otherwise. -/
noncomputable def compiledDFAPart (words : List (List Bool)) : ℕ →. ℕ :=
  fun n =>
    Part.some
      (@ite _ (∃ w : List Bool, decode₂ (List Bool) n = some w ∧
          w ∈ (PNP.FiniteAutomata.compile words).accepts) (Classical.propDecidable _) 1 0)

/-- The existence condition in `compiledDFAPart words` is equivalent to membership in
`words.map encode`. -/
theorem compiledDFAPart_cond_iff (words : List (List Bool)) (n : ℕ) :
    (∃ w : List Bool, decode₂ (List Bool) n = some w ∧
      w ∈ (PNP.FiniteAutomata.compile words).accepts) ↔ n ∈ words.map encode := by
  constructor
  · rintro ⟨w, hdec, hacc⟩
    have hw : w ∈ words := (PNP.FiniteAutomata.compile_accepts words w).mp hacc
    exact List.mem_map.mpr ⟨w, hw, Encodable.mem_decode₂.mp hdec⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨w, hw, rfl⟩
    exact ⟨w, Encodable.decode₂_encode w, (PNP.FiniteAutomata.compile_accepts words w).mpr hw⟩

/-- Membership in a fixed finite list `L : List ℕ` is a computable Boolean function. -/
theorem computable_mem_fixed_list : ∀ L : List ℕ, Computable (fun n : ℕ => decide (n ∈ L))
  | [] => (Computable.const false).of_eq fun _ => by simp
  | a :: rest => by
    have heq : Computable (fun n : ℕ => decide (n = a)) :=
      ((Primrec.eq (α := ℕ)).computablePred.decide.comp
        (Computable.id.pair (Computable.const a))).of_eq fun _ => rfl
    have hrest := computable_mem_fixed_list rest
    refine (Primrec.or.to_comp.comp heq hrest).of_eq fun n => ?_
    by_cases h1 : n = a <;> by_cases h2 : n ∈ rest <;> simp [h1, h2]

/-- Every compiled finite-language DFA indicator `compiledDFAPart words` is partial computable. -/
theorem compiledDFAPart_partrec (words : List (List Bool)) : Partrec (compiledDFAPart words) := by
  have hmem := computable_mem_fixed_list (words.map encode)
  have hval : Computable (fun n : ℕ => if n ∈ words.map encode then 1 else 0) := by
    refine (Computable.cond hmem (Computable.const 1) (Computable.const 0)).of_eq fun n => ?_
    by_cases h : n ∈ words.map encode <;> simp [h]
  refine hval.partrec.of_eq fun n => ?_
  change Part.some (if n ∈ words.map encode then 1 else 0) = compiledDFAPart words n
  dsimp only [compiledDFAPart]
  by_cases h : n ∈ words.map encode
  · have h' := (compiledDFAPart_cond_iff words n).mpr h
    simp [h, h']
  · have h' : ¬ ∃ w : List Bool, decode₂ (List Bool) n = some w ∧
        w ∈ (PNP.FiniteAutomata.compile words).accepts :=
      fun hc => h ((compiledDFAPart_cond_iff words n).mp hc)
    simp [h, h']

/-- **Bridge 2 (`rogers58_finiteAutomata_bridge`):**
Every regular language compiled by `FiniteAutomata.compile words` is accepted by a regular DFA
(`Language.IsRegular`) and admits infinitely many indices in every acceptable programming system
`φ` (with undecidable exact-index fiber), contrasting full acceptable systems (where all
acceptable systems collapse to one `NumIso` class) against finite-multiplicity computable
numberings (`singleConstNum` vs. `dup0ConstNum`, which are `BiTranslatable` yet not `NumIso`). -/
theorem rogers58_finiteAutomata_bridge {φ : Numbering} (hφ : AcceptableNumbering φ)
    (words : List (List Bool)) :
    Language.IsRegular (PNP.FiniteAutomata.compile words).accepts ∧
    {e : ℕ | φ e = compiledDFAPart words}.Infinite ∧
    ¬ ComputablePred (fun e => φ e = compiledDFAPart words) ∧
    (BiTranslatable singleConstNum dup0ConstNum ∧ ¬ NumIso singleConstNum dup0ConstNum) := by
  have hreg : Language.IsRegular (PNP.FiniteAutomata.compile words).accepts := by
    have heq : (PNP.FiniteAutomata.compile words).accepts = {w | w ∈ words} := by
      ext w
      exact PNP.FiniteAutomata.compile_accepts words w
    rw [heq]
    exact PNP.FiniteAutomata.list_language_regular words
  have hpart := compiledDFAPart_partrec words
  have hinf := rogers58_every_partrec_has_infinitely_many_indices hφ hpart
  have hnotdec : ¬ ComputablePred (fun e => φ e = compiledDFAPart words) := by
    intro hdec
    have heq : (fun _ : ℕ => (Part.none : Part ℕ)) = compiledDFAPart words :=
      rogers58_rice_theorem hφ {f | f = compiledDFAPart words} hdec hpart Partrec.none rfl
    have hdom : (Part.none : Part ℕ).Dom := by
      rw [congrFun heq 0]
      exact Part.some_dom _
    exact Part.not_none_dom hdom
  exact ⟨hreg, hinf, hnotdec, rogers58_sharpness_and_separations.2.2.2.2.1⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — `TQBF` Invariance vs. Encoding-Sensitive Complexity -/

/-- Unary partial computable evaluator for the `PSPACE`-complete language
`SelfReduciblePSPACE.qbfWord` (`TQBF`) on natural-number coded bitstrings. -/
def qbfPartEval : ℕ →. ℕ :=
  fun n =>
    Part.some
      (if ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false then
        1
      else
        0)

/-- `qbfPartEval` is partial computable via `SelfReduciblePSPACE.qbfWord_primrec`. -/
theorem qbfPartEval_partrec : Partrec qbfPartEval := by
  have hdec : Computable (fun n : ℕ => decode (α := List Bool) n) := Computable.decode
  have hmap : Computable (fun n : ℕ =>
      (decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord) :=
    Computable.option_map hdec
      (PNP.SelfReduciblePSPACE.qbfWord_primrec.to_comp.comp Computable.snd).to₂
  have hbool : Computable (fun n : ℕ =>
      ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false) :=
    Computable.option_getD hmap (Computable.const false)
  have hval : Computable (fun n : ℕ =>
      if ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false then
        1
      else
        0) := by
    refine (Computable.cond hbool (Computable.const 1) (Computable.const 0)).of_eq fun n => ?_
    cases ((decode (α := List Bool) n).map PNP.SelfReduciblePSPACE.qbfWord).getD false <;> rfl
  exact hval.partrec

/-- **Bridge 3 (`rogers58_tqbf_pspace_bridge`):**
In every acceptable programming system `φ`, the `PSPACE`-complete `TQBF` evaluator `qbfPartEval`
is represented by infinitely many programs (`rogers58_padding_lemma`), recognizing `qbfPartEval`
programs is undecidable (`rogers58_rice_theorem`), and any two acceptable systems `φ, ψ` have
a recursive isomorphism preserving `qbfPartEval` programs. Whereas computability is completely
invariant across all acceptable Gödel numberings, polynomial-time and polynomial-space
complexity bounds depend sensitively on machine models and encoding overhead. -/
theorem rogers58_tqbf_pspace_bridge {φ ψ : Numbering}
    (hφ : AcceptableNumbering φ) (hψ : AcceptableNumbering ψ) :
    Partrec qbfPartEval ∧
    {e : ℕ | φ e = qbfPartEval}.Infinite ∧
    ¬ ComputablePred (fun e => φ e = qbfPartEval) ∧
    ∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧
      ∀ e : ℕ, φ e = qbfPartEval ↔ ψ (h e) = qbfPartEval := by
  have hinf := rogers58_every_partrec_has_infinitely_many_indices hφ qbfPartEval_partrec
  have hnotdec : ¬ ComputablePred (fun e => φ e = qbfPartEval) := by
    intro hdec
    have heq : (fun _ : ℕ => (Part.none : Part ℕ)) = qbfPartEval :=
      rogers58_rice_theorem hφ {f | f = qbfPartEval} hdec qbfPartEval_partrec Partrec.none rfl
    have hdom : (Part.none : Part ℕ).Dom := by
      rw [congrFun heq 0]
      exact Part.some_dom _
    exact Part.not_none_dom hdom
  rcases rogers58_isomorphism_theorem_bijective hφ hψ with ⟨h, hh, hbij, hsem⟩
  exact ⟨qbfPartEval_partrec, hinf, hnotdec, h, hh, hbij, fun e => by rw [hsem e]⟩

/-! ## Bridge 4: `PNP.CKSAPTimeEqPSPACETheorem` — Unbounded `NumIso` vs. Resource-Bounded `APTIME = PSPACE` -/

/-- **Bridge 4 (`rogers58_vs_cks_aptime_pspace_bridge`):**
Pairs Rogers' unconditional recursive isomorphism and padding theorem across all acceptable
programming systems (`rogers58_isomorphism_theorem`, `rogers58_padding_lemma`) with
Chandra–Kozen–Stockmeyer's alternating-time/space simulation theorems
(`CKSAPTimeEqPSPACETheorem.qbfATM_eval`, `aptime_pspace_simulations`), contrasting unbounded
computable equivalence against explicit polynomial time/space simulation bounds. -/
theorem rogers58_vs_cks_aptime_pspace_bridge :
    (∀ {φ ψ : Numbering}, AcceptableNumbering φ → AcceptableNumbering ψ → NumIso φ ψ) ∧
    (∀ {φ : Numbering}, AcceptableNumbering φ →
      ∃ pad : ℕ → ℕ → ℕ, Computable₂ pad ∧ (∀ e, StrictMono (pad e)) ∧
        ∀ e k, φ (pad e k) = φ e) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) := by
  refine ⟨fun hφ hψ => rogers58_isomorphism_theorem hφ hψ, fun hφ => ?_,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1⟩
  rcases rogers58_padding_lemma hφ with ⟨pad, hcomp, hmono, _, hsem⟩
  exact ⟨pad, hcomp, hmono, hsem⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas Capstone -/

/-- **Bridge 5 (`acceptable_numberings_rogers58_grand_atlas`):**
Grand capstone uniting Rogers' (1958) universal acceptable-numbering characterization, Padding
Lemma, injective translation upgrade, Kleene's Second Recursion Theorem and Rice's Theorem in
arbitrary acceptable numberings, Rogers' Isomorphism Theorem, the non-acceptable sharpness
separations, and all five live repository bridges including
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem acceptable_numberings_rogers58_grand_atlas :
    -- (1) Universal characterization of acceptable programming systems
    (AcceptableNumbering stdNum ∧
      ∀ φ : Numbering,
        (AcceptableNumbering φ ↔ BiTranslatable φ stdNum) ∧
        (AcceptableNumbering φ ↔
          HasUniversalEval φ ∧ ∀ ψ : Numbering, HasUniversalEval ψ → Translatable ψ φ) ∧
        (AcceptableNumbering φ ↔ NumIso φ stdNum)) ∧
    -- (2) Flagship Lemma 1 & 2: Padding Lemma & Injective Translation Upgrade
    ((∀ {φ : Numbering}, AcceptableNumbering φ →
        ∃ pad : ℕ → ℕ → ℕ, Computable₂ pad ∧ (∀ e, StrictMono (pad e)) ∧
          (∀ e k, e + k ≤ pad e k) ∧ ∀ e k, φ (pad e k) = φ e) ∧
      (∀ {φ ψ : Numbering}, Translatable φ ψ → AcceptableNumbering ψ → InjTranslatable φ ψ)) ∧
    -- (3) Flagship Theorem 1: Rogers' Isomorphism Theorem (1958)
    (∀ {φ ψ : Numbering}, AcceptableNumbering φ → AcceptableNumbering ψ →
      ∃ h : ℕ → ℕ, Computable h ∧ Function.Bijective h ∧ ∀ e : ℕ, φ e = ψ (h e)) ∧
    -- (4) Representation-invariance of Kleene's Second Recursion Theorem & Rice's Theorem
    ((∀ {φ : Numbering}, AcceptableNumbering φ →
        ∀ {F : ℕ → ℕ →. ℕ}, Partrec₂ F → ∃ e : ℕ, φ e = F e) ∧
      (∀ {φ : Numbering}, AcceptableNumbering φ →
        ∀ A : Set ℕ, (∀ e₁ e₂, φ e₁ = φ e₂ → (e₁ ∈ A ↔ e₂ ∈ A)) →
          (ComputablePred (fun e => e ∈ A) ↔ A = ∅ ∨ A = Set.univ))) ∧
    -- (5) Flagship Theorem 2: Sharpness & Non-Acceptable Separations + Concrete Witnesses
    ((¬ AcceptableNumbering nonCompNum ∧ ¬ AcceptableNumbering constNum ∧
        ¬ AcceptableNumbering noSmnNum ∧ ¬ AcceptableNumbering uniquePartrecNum) ∧
      (BiTranslatable singleConstNum dup0ConstNum ∧ ¬ NumIso singleConstNum dup0ConstNum) ∧
      (BiTranslatable dup0ConstNum infPad0ConstNum ∧ ¬ NumIso dup0ConstNum infPad0ConstNum)) ∧
    -- (6) Live Peano, FiniteAutomata, TQBF/CKS, and GrandBarrierSynthesis Bridges
    ({e : ℕ | stdNum e = peanoProofCheckPart}.Infinite ∧
      {e : ℕ | stdNum e = compiledDFAPart [[]]}.Infinite ∧
      {e : ℕ | stdNum e = qbfPartEval}.Infinite ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨⟨stdNum_acceptable, fun φ =>
      ⟨rogers58_acceptable_iff_biTranslatable_std φ,
       rogers58_acceptable_iff_universal_computable φ,
       rogers58_acceptable_iff_numIso_std φ⟩⟩,
    ⟨fun hφ => rogers58_padding_lemma hφ,
     fun ht hψ => rogers58_translatable_to_injTranslatable ht hψ⟩,
    fun hφ hψ => rogers58_isomorphism_theorem_bijective hφ hψ,
    ⟨fun hφ _ hF => rogers58_kleene_recursion_theorem hφ hF,
     fun hφ A hext => rogers58_rice_index_set hφ A hext⟩,
    ⟨⟨nonCompNum_not_acceptable, constNum_not_acceptable,
      noSmnNum_not_acceptable, uniquePartrecNum_not_acceptable⟩,
     rogers58_sharpness_and_separations.2.2.2.2.1,
     rogers58_sharpness_and_separations.2.2.2.2.2.1⟩,
    ⟨(rogers58_peano_proof_invariance_bridge stdNum_acceptable stdNum_acceptable).1,
     (rogers58_finiteAutomata_bridge stdNum_acceptable [[]]).2.1,
     (rogers58_tqbf_pspace_bridge stdNum_acceptable stdNum_acceptable).2.1,
     PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

end PNP.AcceptableNumberingsRogers58Atlas
