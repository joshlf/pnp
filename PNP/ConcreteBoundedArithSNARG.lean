/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ExtendedFregeTFNPWitnessing
import PNP.NaturalProofsBarrier
import PNP.CoNPQuestionsAndKPT

/-!
# Concrete Peano / `IΣ₁` Instantiation of Unprovable-EF ↔ SNARG Barriers and Krajíček `DD_EF` Student–Teacher Witnessing

This module instantiates the abstract bounded-arithmetic SNARG equivalence of
`PNP.ParallelKtAndWeakProofBarrier` (`succinct_argument_iff_unprovable_ef_bounds`) on concrete
first-order arithmetic (`Peano` and `𝗜𝚺₁`) and concrete syntactic Extended Frege (`EFDeriv` /
`EFProof` / `efRefutationVerifier` from `PNP.ExtendedFregeTFNPWitnessing`), and connects bounded-round
Student–Teacher counterexample extraction (`PNP.CoNPQuestionsAndKPT`) to Extended Frege proof
reflection and disjunction-splitting (`DD_EF`).

## Main Contributions

1. **Concrete `Peano` and `IΣ₁` Encodings of Unsatisfiability and Proof-Length Lower Bounds:**
   - Defines `wordHasOnePred : 𝚺ᴬ₁.Semisentence 1`, `peanoUnsatSentence`, and
     `peanoNoShortProofSentence`, proving exact standard-model (`Nat`) characterizations and
     `Σ₁`-completeness refutations whenever a short refutation proof exists.
   - Also constructs `codedNoShortProofSentence` using `OptimalProofSystems.candidateAcceptsAt` for
     universally quantified arithmetic reflection over clocked `BinaryMachine` verifiers.

2. **Concrete `peanoEFTheory` and `isigma1EFTheory` (`BoundedArithmeticTheory`):**
   - Discharges every field of `ParallelKtAndWeakProofBarrier.BoundedArithmeticTheory` with genuine
     kernel proofs (zero unproved assumption fields) grounded in `FFL.FirstOrder.Arithmetic.Peano`,
     `FFL.FirstOrder.Arithmetic.ISigma1` (`𝗜𝚺₁`), and `ComputablePeanoProof.checkProofPeanoNat`.
   - Proves `concrete_peano_ef_succinct_argument_iff_unprovable_bounds` (with no abstract theory
     parameter) alongside `IΣ₁`, `⟨EF, WRP⟩`, and disjoint-NP-pair (`DisjointNPVerifierPair`)
     specializations, plus explicit `Bootstrapping.Proof Peano` (`checkProofPeanoNat`) characterizations.
   - Couples this concrete equivalence with `OptimalProofSystems.certified_enumerator_optimal_for_certified`,
     `OptimalProofSystems.consistency_switched_verifier_unprovable_soundness`, and
     `NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger`.

3. **Jan Krajíček (`arXiv:2506.20221v5`, *LMCS* 2026) Disjunction-Splitting `DD_EF` & Student–Teacher Bridge:**
   - Defines `EFDisjunctionCNF` (a `K`-branch conjunction refuted in syntactic `EF`) and proves
     `efDisjunction_sound`, choice-free `K`-round Student–Teacher extraction
     (`kpt_ef_disjunction_splitting_extraction`), and `BoundedSigma1Formula` circuit witnessing via
     `ef_tfnp_witnessing_characterization`.
   - Connects `CoNPQuestionsAndKPT.boundedKPTController` (via an explicit `PrimrecAST` Peano-reflection
     checker `paNegCheckAST`) and `efRefutationVerifier` to `NP ≠ coNP`
     (`coSat_finite_cover_implies_inNP_coSatWord`) and `peanoEFTheory` lower-bound unprovability
     (`kpt_ef_reflection_snarg_dichotomy`).
-/



namespace PNP.ConcreteBoundedArithSNARG

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ReifiedPartrec
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ExtendedFregeTFNPWitnessing
open PNP.OptimalProofSystems
open PNP.ComputablePeanoProof
open PNP.NaturalProofsBarrier
open PNP.CoNPQuestionsAndKPT

/-! ## Section 1: Concrete `Peano` / `IΣ₁` Arithmetic Predicates for `UNSAT` and Proof-Length Lower Bounds -/

/-- `𝚺ᴬ₁` predicate on encoded binary words asserting that `w` is a valid binary word
containing at least one `1` (`true`) bit. -/
def wordHasOnePred : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “w. !PNP.WordNormalization.wordDef.val w ∧
    ∃ l, !PNP.WordNormalization.lengthDef.val l w ∧
    ∃ j < l, !znthDef 1 w j”

private lemma word_encodeWordNat (xs : TTWord) :
    PNP.WordNormalization.Word (V := Nat) (PNP.HFSWordTable.encodeWordNat xs) := by
  refine ⟨?_, ?_⟩
  · rw [PNP.HFSWordTable.encodeWordNat_eq]
    exact PNP.ArithmeticCoding.encodeWord_sequence xs
  · intro i hi
    rw [PNP.HFSWordTable.encodeWordNat_eq, PNP.ArithmeticCoding.encodeWord_length] at hi
    have hi' : i < xs.length := by simpa using hi
    rw [PNP.HFSWordTable.znth_encodeWordNat xs hi']
    cases xs[i] <;> decide

private lemma length_encodeWordNat (xs : TTWord) :
    (lh (PNP.HFSWordTable.encodeWordNat xs : Nat) : Nat) = xs.length := by
  rw [PNP.HFSWordTable.encodeWordNat_eq, PNP.ArithmeticCoding.encodeWord_length]
  simp

private lemma znth_encodeWordNat_eq_one_iff (xs : TTWord) {j : Nat} (hj : j < xs.length) :
    (znth (PNP.HFSWordTable.encodeWordNat xs : Nat) j : Nat) = 1 ↔ xs[j] = true := by
  rw [PNP.HFSWordTable.znth_encodeWordNat xs hj]
  cases xs[j] <;> decide

/-- Standard-model characterization of `wordHasOnePred`: holds on `encodeWordNat bs` iff `true ∈ bs`. -/
theorem wordHasOnePred_nat_iff (bs : TTWord) :
    wordHasOnePred.val.Evalb (M := Nat) ![PNP.HFSWordTable.encodeWordNat bs] ↔ true ∈ bs := by
  simp only [wordHasOnePred]
  simp [word_encodeWordNat, length_encodeWordNat]
  constructor
  · rintro ⟨j, hj, hbit⟩
    have htrue : bs[j] = true := (znth_encodeWordNat_eq_one_iff bs hj).mp hbit.symm
    exact htrue ▸ List.getElem_mem hj
  · intro hmem
    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨j, hj, ((znth_encodeWordNat_eq_one_iff bs hj).mpr hbj).symm⟩

/-- Every word enumerated by `allWordsUpTo b` has length at most `b`. -/
theorem length_le_of_mem_allWordsUpTo :
    ∀ {b : Nat} {w : TTWord}, w ∈ allWordsUpTo b → w.length ≤ b := by
  intro b
  induction b with
  | zero =>
      intro w hw
      simp only [allWordsUpTo, List.mem_singleton] at hw
      subst hw
      exact Nat.le_refl 0
  | succ b ih =>
      intro w hw
      simp only [allWordsUpTo, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hw
      rcases hw with rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih hu)
      · exact Nat.succ_le_succ (ih hu)

/-- Finite Boolean evaluation vector of `S.accepts x pf` over all candidate proofs `pf` of length `≤ b`. -/
def acceptTable (S : RefutationVerifier) (x : TTWord) (b : Nat) : TTWord :=
  (allWordsUpTo b).map (fun pf => S.accepts x pf)

/-- `true ∈ acceptTable S x b` holds if and only if `S` accepts some proof of `x` of length `≤ b`. -/
theorem mem_true_acceptTable_iff (S : RefutationVerifier) (x : TTWord) (b : Nat) :
    true ∈ acceptTable S x b ↔ ∃ pf : TTWord, pf.length ≤ b ∧ S.accepts x pf = true := by
  simp only [acceptTable, List.mem_map]
  constructor
  · rintro ⟨pf, hpf, hacc⟩
    exact ⟨pf, length_le_of_mem_allWordsUpTo hpf, hacc⟩
  · rintro ⟨pf, hlen, hacc⟩
    exact ⟨pf, mem_allWordsUpTo_of_length_le hlen, hacc⟩

/-- Concrete first-order arithmetic sentence asserting that `x` encodes a valid unsatisfiable
propositional formula (`decodeFormula x` succeeds and `satWordDef` fails on `encodeWordNat x`). -/
def peanoUnsatSentence (x : TTWord) : ArithmeticSentence :=
  if (SATCertificate.decodeFormula x).isSome then
    ∼(SATCertificate.satWordDef/[(↑(PNP.HFSWordTable.encodeWordNat x) : ClosedTerm ℒₒᵣ)])
  else ⊥

/-- Concrete `𝚷ᴬ₁` first-order arithmetic sentence asserting that no candidate proof `pf` of
length `≤ b` is accepted by `S` on input `x` (encoded via `wordHasOnePred` over `acceptTable S x b`). -/
def peanoNoShortProofSentence (S : RefutationVerifier) (x : TTWord) (b : Nat) : ArithmeticSentence :=
  ∼(wordHasOnePred.val/[(↑(PNP.HFSWordTable.encodeWordNat (acceptTable S x b)) : ClosedTerm ℒₒᵣ)])

private lemma isigma1_not_satWord_of_false {x : TTWord} (h : SATCertificate.satWord x = false) :
    𝗜𝚺₁ ⊢ ∼(SATCertificate.satWordDef/[(↑(PNP.HFSWordTable.encodeWordNat x) : ClosedTerm ℒₒᵣ)]) := by
  -- First prove the positive `𝚺ᴬ₁` refutation predicate `satWordNeg`, then convert via `satWordNeg_eval`.
  have hneg : 𝗜𝚺₁ ⊢ SATCertificate.satWordNeg.val/[(↑(PNP.HFSWordTable.encodeWordNat x) : ClosedTerm ℒₒᵣ)] := by
    apply sigma_one_completeness (by simp)
    have hf : ¬SATCertificate.satWordDef.Evalb (M := Nat) ![PNP.HFSWordTable.encodeWordNat x] := by
      rw [SATCertificate.satWordDef_encodeWordNat]
      simp [h]
    simpa [models_iff, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.constant_eq_singleton, numeral_eq_natCast] using
      (SATCertificate.satWordNeg_eval (V := Nat) (PNP.HFSWordTable.encodeWordNat x)).mpr hf
  apply complete.{0} 𝗜𝚺₁ _
  intro M _ _
  have hs := Theory.Proof.sound hneg (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff] at hs ⊢
  exact hs

private lemma unSatWord_of_prov_peanoUnsatSentence {T : ArithmeticTheory} [Nat↓[ℒₒᵣ] ⊧* T]
    {x : TTWord} (h : T ⊢ peanoUnsatSentence x) : unSatWord x = true := by
  have hnat := Theory.Proof.sound h (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* T)
  dsimp only [peanoUnsatSentence] at hnat
  cases hd : (SATCertificate.decodeFormula x).isSome <;> rw [hd] at hnat
  · simp at hnat
  · simp [models_iff] at hnat
    simp [unSatWord, hd, hnat]

/-- `𝗜𝚺₁` proves `peanoUnsatSentence x` if and only if `unSatWord x = true`. -/
theorem isigma1_unsatSentence_iff_unSatWord (x : TTWord) :
    (𝗜𝚺₁ ⊢ peanoUnsatSentence x) ↔ unSatWord x = true := by
  refine ⟨unSatWord_of_prov_peanoUnsatSentence, fun hx => ?_⟩
  simp only [unSatWord, Bool.and_eq_true, Bool.not_eq_true'] at hx
  dsimp only [peanoUnsatSentence]
  simp only [hx.1, ↓reduceIte]
  exact isigma1_not_satWord_of_false hx.2

/-- `Peano` proves `peanoUnsatSentence x` if and only if `unSatWord x = true`. -/
theorem peano_unsatSentence_iff_unSatWord (x : TTWord) :
    (Peano ⊢ peanoUnsatSentence x) ↔ unSatWord x = true :=
  ⟨unSatWord_of_prov_peanoUnsatSentence,
    fun hx => Entailment.WeakerThan.pbl ((isigma1_unsatSentence_iff_unSatWord x).mpr hx)⟩

/-- Whenever `BoundedProofLang S B x` holds, `wordHasOnePred` holds on `acceptTable S x (B x.length)`,
so `𝗜𝚺₁` proves the negation of `peanoNoShortProofSentence S x (B x.length)`. -/
theorem isigma1_refutes_noShortProofSentence {S : RefutationVerifier} {B : Nat → Nat} {x : TTWord}
    (hB : BoundedProofLang S B x) :
    𝗜𝚺₁ ⊢ ∼(peanoNoShortProofSentence S x (B x.length)) := by
  have hmem : true ∈ acceptTable S x (B x.length) := (mem_true_acceptTable_iff S x (B x.length)).mpr hB
  have h1 : 𝗜𝚺₁ ⊢ wordHasOnePred.val/[(↑(PNP.HFSWordTable.encodeWordNat (acceptTable S x (B x.length))) : ClosedTerm ℒₒᵣ)] := by
    apply sigma_one_completeness (by simp)
    simpa [models_iff, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
      Matrix.constant_eq_singleton, numeral_eq_natCast] using
      (wordHasOnePred_nat_iff (acceptTable S x (B x.length))).mpr hmem
  exact Entailment.mdp Entailment.dni h1

/-- Whenever `BoundedProofLang S B x` holds, `Peano` proves the negation of
`peanoNoShortProofSentence S x (B x.length)`. -/
theorem peano_refutes_noShortProofSentence {S : RefutationVerifier} {B : Nat → Nat} {x : TTWord}
    (hB : BoundedProofLang S B x) :
    Peano ⊢ ∼(peanoNoShortProofSentence S x (B x.length)) :=
  Entailment.WeakerThan.pbl (isigma1_refutes_noShortProofSentence hB)

private lemma noShortProof_unprovable_of_boundedProof {T : ArithmeticTheory} [Nat↓[ℒₒᵣ] ⊧* T]
    {S : RefutationVerifier} {B : Nat → Nat} {x : TTWord} (hB : BoundedProofLang S B x) :
    ¬ (T ⊢ peanoNoShortProofSentence S x (B x.length)) := by
  intro hp
  have hnat := Theory.Proof.sound hp (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* T)
  have htrue := (wordHasOnePred_nat_iff (acceptTable S x (B x.length))).mpr
    ((mem_true_acceptTable_iff S x (B x.length)).mpr hB)
  simp [peanoNoShortProofSentence, models_iff] at hnat
  exact hnat htrue

/-- Soundness in `Nat` blocks `𝗜𝚺₁` from proving `peanoNoShortProofSentence S x (B x.length)`
whenever a short `S`-refutation of `x` exists (`BoundedProofLang S B x`). -/
theorem isigma1_noShortProof_unprovable_of_boundedProof {S : RefutationVerifier} {B : Nat → Nat}
    {x : TTWord} (hB : BoundedProofLang S B x) :
    ¬ (𝗜𝚺₁ ⊢ peanoNoShortProofSentence S x (B x.length)) :=
  noShortProof_unprovable_of_boundedProof hB

/-- Soundness in `Nat` blocks `Peano` from proving `peanoNoShortProofSentence S x (B x.length)`
whenever a short `S`-refutation of `x` exists (`BoundedProofLang S B x`). -/
theorem peano_noShortProof_unprovable_of_boundedProof {S : RefutationVerifier} {B : Nat → Nat}
    {x : TTWord} (hB : BoundedProofLang S B x) :
    ¬ (Peano ⊢ peanoNoShortProofSentence S x (B x.length)) :=
  noShortProof_unprovable_of_boundedProof hB

/-- Computable `ComputablePeanoProof.checkProofPeanoNat` reflection: if `BoundedProofLang S B x`
holds, then no proof code `d : Nat` validates `peanoNoShortProofSentence S x (B x.length)` in `Peano`. -/
theorem checkProofPeanoNat_noShortProof_false {S : RefutationVerifier} {B : Nat → Nat}
    {x : TTWord} (hB : BoundedProofLang S B x) (d : Nat) :
    checkProofPeanoNat d (⌜peanoNoShortProofSentence S x (B x.length)⌝ : Nat) = false := by
  rw [checkProofPeanoNat_eq_false_iff]
  intro hd
  exact peano_noShortProof_unprovable_of_boundedProof hB (provable_iff_provable.mp ⟨d, hd⟩)

/-- Universally quantified arithmetic lower-bound sentence for an indexed clocked verifier
`candidateAcceptsAt e`: asserts that no valid binary proof word `pf` of length `≤ b` is accepted
with `x` by machine `e`. -/
def codedNoShortProofSentence (e : Nat) (x : TTWord) (b : Nat) : ArithmeticSentence :=
  “∀ pf, !PNP.WordNormalization.wordDef.val pf →
    ∀ l, !PNP.WordNormalization.lengthDef.val l pf → l ≤ !!(b : Nat) →
    ¬!(candidateAcceptsAt e) !!(PNP.HFSWordTable.encodeWordNat x) pf”

/-- Whenever coded machine `e` accepts `pairProof x pf` for some `pf` of length `≤ b`,
`codedNoShortProofSentence e x b` is false in `Nat` and therefore unprovable in both `𝗜𝚺₁` and `Peano`. -/
theorem codedNoShortProofSentence_unprovable_of_short_run {e : Nat} {x pf : TTWord} {b : Nat}
    (hlen : pf.length ≤ b) (hrun : PNP.CodedClockedFamily.run e (pairProof x pf) = some true) :
    ¬ (𝗜𝚺₁ ⊢ codedNoShortProofSentence e x b) ∧
    ¬ (Peano ⊢ codedNoShortProofSentence e x b) := by
  have hfalse : ¬ (Nat↓[ℒₒᵣ] ⊧ codedNoShortProofSentence e x b) := by
    intro hsat
    simp [codedNoShortProofSentence, models_iff] at hsat
    have hw := word_encodeWordNat pf
    have hl := length_encodeWordNat pf
    exact hsat (PNP.HFSWordTable.encodeWordNat pf) hw
      (by rw [WordNormalization.length, PNP.WordNormalization.norm_of_word hw, hl]; exact hlen)
      ((candidateAcceptsAt_eval_nat e x pf).mpr hrun)
  exact ⟨fun hp => hfalse (Theory.Proof.sound hp (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)),
    fun hp => hfalse (Theory.Proof.sound hp (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* Peano))⟩

/-- Specialization of `codedNoShortProofSentence_unprovable_of_short_run` to any clocked
`UncertifiedCandidateVerifier` `V`: any short proof `pf` accepted by `V` yields unprovability of
`codedNoShortProofSentence` at machine index `index (encode V.prog) V.c V.k` in both `𝗜𝚺₁` and
`Peano`. -/
theorem uncertifiedVerifier_short_proof_refutes_coded (V : UncertifiedCandidateVerifier)
    {x pf : TTWord} {b : Nat} (hb : pf.length ≤ b) (hacc : V.accepts x pf = true) :
    ¬ (𝗜𝚺₁ ⊢ codedNoShortProofSentence
      (PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k) x b) ∧
    ¬ (Peano ⊢ codedNoShortProofSentence
      (PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k) x b) := by
  have hev : BinaryMachine.evaluate V.prog (pairProof x pf)
      (V.c * ((pairProof x pf).length + 1) ^ V.k) = some true :=
    (V.accepts_eq_true_iff x pf).mp hacc
  have hrun : PNP.CodedClockedFamily.run
      (PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k) (pairProof x pf) =
      some true := by
    rw [PNP.CodedClockedFamily.run_index, BinaryMachine.evalCode_encode]
    exact hev
  exact codedNoShortProofSentence_unprovable_of_short_run hb hrun

/-! ## Section 2: Concrete `peanoEFTheory` & `isigma1EFTheory` Instantiations + SNARG Equivalence -/

/-- Concrete `BoundedArithmeticTheory` grounded in `FFL.FirstOrder.Arithmetic.Peano`,
discharging every field with genuine kernel proofs (zero unproved assumption fields). -/
def peanoEFTheory : BoundedArithmeticTheory where
  Sent := ArithmeticSentence
  Provable := fun σ => Peano ⊢ σ
  Consistent := Entailment.Consistent Peano
  unsatClaim := peanoUnsatSentence
  noShortProofClaim := peanoNoShortProofSentence
  eq_transfer := fun _ _ _ _ hxy hp => hxy ▸ hp

/-- Concrete `BoundedArithmeticTheory` grounded in `FFL.FirstOrder.Arithmetic.ISigma1` (`𝗜𝚺₁`),
discharging every field with genuine kernel proofs (zero unproved assumption fields). -/
def isigma1EFTheory : BoundedArithmeticTheory where
  Sent := ArithmeticSentence
  Provable := fun σ => 𝗜𝚺₁ ⊢ σ
  Consistent := Entailment.Consistent 𝗜𝚺₁
  unsatClaim := peanoUnsatSentence
  noShortProofClaim := peanoNoShortProofSentence
  eq_transfer := fun _ _ _ _ hxy hp => hxy ▸ hp

/-- Every refutation verifier `S` satisfies the `BoundedArithmeticTheory` soundness obligation for
`peanoEFTheory`. -/
theorem peanoEFTheory_soundness (S : RefutationVerifier) (B : Nat → Nat) (x : TTWord)
    (hB : BoundedProofLang S B x) :
    ¬ peanoEFTheory.Provable (peanoEFTheory.noShortProofClaim S x (B x.length)) :=
  peano_noShortProof_unprovable_of_boundedProof hB

/-- Concrete Extended Frege (`efRefutationVerifier`) soundness obligation for `peanoEFTheory`. -/
theorem peanoEFTheory_ef_soundness (B : Nat → Nat) (x : TTWord)
    (hB : BoundedProofLang efRefutationVerifier B x) :
    ¬ peanoEFTheory.Provable (peanoEFTheory.noShortProofClaim efRefutationVerifier x (B x.length)) :=
  peanoEFTheory_soundness efRefutationVerifier B x hB

/-- Every refutation verifier `S` satisfies the `BoundedArithmeticTheory` soundness obligation for
`isigma1EFTheory`. -/
theorem isigma1EFTheory_soundness (S : RefutationVerifier) (B : Nat → Nat) (x : TTWord)
    (hB : BoundedProofLang S B x) :
    ¬ isigma1EFTheory.Provable (isigma1EFTheory.noShortProofClaim S x (B x.length)) :=
  isigma1_noShortProof_unprovable_of_boundedProof hB

/-- **Concrete Peano + Extended Frege SNARG Equivalence (`concrete_peano_ef_succinct_argument_iff_unprovable_bounds`):**
Instantiates `succinct_argument_iff_unprovable_ef_bounds` directly on `peanoEFTheory` (`Peano`) and
concrete syntactic Extended Frege (`efRefutationVerifier`), with ZERO abstract theory parameter:
`Peano` cannot simultaneously certify `G.inst k` is unsatisfiable and has no `EF` refutation of
length `≤ B |G.inst k|` if and only if `generatorSuccinctArg efRefutationVerifier B G` is
computationally sound against all `Peano`-provable adversaries. -/
theorem concrete_peano_ef_succinct_argument_iff_unprovable_bounds
    (B : Nat → Nat) (G : TautologyGenerator) :
    TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B ↔
      SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G) :=
  succinct_argument_iff_unprovable_ef_bounds
    peanoEFTheory efRefutationVerifier B G (peanoEFTheory_ef_soundness B)

/-- Resource-bounded `Peano` provability predicate: `(none, σ)` denotes unrestricted `Peano ⊢ σ`,
whereas `(some budget, σ)` requires an explicit `Bootstrapping.Proof Peano` code `d ≤ budget`
accepted by `ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoBoundedProvable : Option Nat × ArithmeticSentence → Prop
  | (none, σ) => Peano ⊢ σ
  | (some budget, σ) => ∃ d ≤ budget, checkProofPeanoNat d (⌜σ⌝ : Nat) = true

/-- Resource-bounded `BoundedArithmeticTheory` grounded in `Peano` and `ComputablePeanoProof`:
`unsatClaim x` uses `Peano ⊢ peanoUnsatSentence x`, while `noShortProofClaim S x b` requires
a `Peano` proof code `d ≤ proofBudget x.length b` verified by `checkProofPeanoNat`. -/
def peanoBoundedEFTheory (proofBudget : Nat → Nat → Nat) : BoundedArithmeticTheory where
  Sent := Option Nat × ArithmeticSentence
  Provable := peanoBoundedProvable
  Consistent := Entailment.Consistent Peano
  unsatClaim := fun x => (none, peanoUnsatSentence x)
  noShortProofClaim := fun S x b => (some (proofBudget x.length b), peanoNoShortProofSentence S x b)
  eq_transfer := fun _ _ _ _ hxy hp => by subst hxy; exact hp

/-- Soundness obligation for `peanoBoundedEFTheory`: no verifier `S` with a short proof of `x`
can have a `checkProofPeanoNat`-certified lower-bound proof within `proofBudget x.length (B x.length)`. -/
theorem peanoBoundedEFTheory_soundness (proofBudget : Nat → Nat → Nat)
    (S : RefutationVerifier) (B : Nat → Nat) (x : TTWord)
    (hB : BoundedProofLang S B x) :
    ¬ (peanoBoundedEFTheory proofBudget).Provable
      ((peanoBoundedEFTheory proofBudget).noShortProofClaim S x (B x.length)) := by
  rintro ⟨d, _, hd⟩
  have hf := checkProofPeanoNat_noShortProof_false hB d
  rw [hf] at hd
  cases hd

/-- **Resource-Bounded `Peano` + Extended Frege SNARG Equivalence
(`concrete_peano_bounded_ef_succinct_argument_iff_unprovable_bounds`):**
Instantiates `succinct_argument_iff_unprovable_ef_bounds` on `peanoBoundedEFTheory proofBudget` and
`efRefutationVerifier`: `Peano` cannot prove an `EF` size-`> B` lower bound on `G.inst k` with
proof code `d ≤ proofBudget |G.inst k| (B |G.inst k|)` if and only if
`generatorSuccinctArg efRefutationVerifier B G` is computationally sound against all
resource-bounded `Peano`-provable adversaries. -/
theorem concrete_peano_bounded_ef_succinct_argument_iff_unprovable_bounds
    (proofBudget : Nat → Nat → Nat) (B : Nat → Nat) (G : TautologyGenerator) :
    TheoryCannotCertifyHardTautologies (peanoBoundedEFTheory proofBudget) efRefutationVerifier G B ↔
      SoundAgainstTProvableAdversaries (peanoBoundedEFTheory proofBudget) efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G) :=
  succinct_argument_iff_unprovable_ef_bounds
    (peanoBoundedEFTheory proofBudget) efRefutationVerifier B G
    (peanoBoundedEFTheory_soundness proofBudget efRefutationVerifier B)

/-- **`IΣ₁` + Extended Frege SNARG Equivalence:**
Exact `𝗜𝚺₁` instantiation of `succinct_argument_iff_unprovable_ef_bounds` on `isigma1EFTheory` and
`efRefutationVerifier`. -/
theorem concrete_isigma1_ef_succinct_argument_iff_unprovable_bounds
    (B : Nat → Nat) (G : TautologyGenerator) :
    TheoryCannotCertifyHardTautologies isigma1EFTheory efRefutationVerifier G B ↔
      SoundAgainstTProvableAdversaries isigma1EFTheory efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G) :=
  succinct_argument_iff_unprovable_ef_bounds
    isigma1EFTheory efRefutationVerifier B G (isigma1EFTheory_soundness efRefutationVerifier B)

/-- Because `Peano` proves `peanoUnsatSentence (G.inst k)` for every tautology generator `G` and
index `k`, `TheoryCannotCertifyHardTautologies peanoEFTheory S G B` holds if and only if `Peano`
cannot prove `peanoNoShortProofSentence S (G.inst k) (B (G.inst k).length)` for any `k`. -/
theorem peano_cannotCertify_iff_unprovable_noShortProof
    (S : RefutationVerifier) (B : Nat → Nat) (G : TautologyGenerator) :
    TheoryCannotCertifyHardTautologies peanoEFTheory S G B ↔
      ∀ k : Nat, ¬ (Peano ⊢ peanoNoShortProofSentence S (G.inst k) (B (G.inst k).length)) := by
  constructor
  · intro hU k hlb
    exact hU k ⟨(peano_unsatSentence_iff_unSatWord (G.inst k)).mpr (G.inst_unsat k), hlb⟩
  · intro hnlb k ⟨_, hlb⟩
    exact hnlb k hlb

/-- Computable `Bootstrapping.Proof Peano` (`checkProofPeanoNat`) characterization of SNARG soundness:
`generatorSuccinctArg efRefutationVerifier B G` is sound against all `Peano`-provable adversaries
if and only if no `(k, d)` yields a valid `checkProofPeanoNat` certificate for
`peanoNoShortProofSentence efRefutationVerifier (G.inst k) (B (G.inst k).length)`. -/
theorem peano_ef_snarg_iff_computable_proof_check
    (B : Nat → Nat) (G : TautologyGenerator) :
    SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G) ↔
      ∀ k d : Nat,
        checkProofPeanoNat d
          (⌜peanoNoShortProofSentence efRefutationVerifier (G.inst k) (B (G.inst k).length)⌝ : Nat) =
          false := by
  rw [← concrete_peano_ef_succinct_argument_iff_unprovable_bounds B G,
    peano_cannotCertify_iff_unprovable_noShortProof efRefutationVerifier B G]
  constructor
  · intro h k d
    rw [checkProofPeanoNat_eq_false_iff]
    intro hd
    exact h k (provable_iff_provable.mp ⟨d, hd⟩)
  · intro h k hp
    obtain ⟨d, hd⟩ := provable_iff_provable.mpr hp
    have hf := h k d
    rw [checkProofPeanoNat_eq_false_iff] at hf
    exact hf hd

/-- Any concrete syntactic `EFDeriv [formulaToFrege f] .falsum` of encoded length `≤ B |encodeFormula f|`
is accepted by `efRefutationVerifier`, refutes `peanoNoShortProofSentence` in both `IΣ₁` and `Peano`,
and rules out `Peano` certification of the lower bound. -/
theorem efDeriv_witness_breaks_peano_lower_bound {n : Nat} (f : Formula n)
    (π : EFDeriv [formulaToFrege f] .falsum) (B : Nat → Nat)
    (hLen : (encodeEFDerivWord π).length ≤ B (SATCertificate.encodeFormula f).length) :
    BoundedProofLang efRefutationVerifier B (SATCertificate.encodeFormula f) ∧
    (𝗜𝚺₁ ⊢ ∼(peanoNoShortProofSentence efRefutationVerifier
      (SATCertificate.encodeFormula f) (B (SATCertificate.encodeFormula f).length))) ∧
    (Peano ⊢ ∼(peanoNoShortProofSentence efRefutationVerifier
      (SATCertificate.encodeFormula f) (B (SATCertificate.encodeFormula f).length))) ∧
    ¬ (Peano ⊢ peanoNoShortProofSentence efRefutationVerifier
      (SATCertificate.encodeFormula f) (B (SATCertificate.encodeFormula f).length)) := by
  have hB : BoundedProofLang efRefutationVerifier B (SATCertificate.encodeFormula f) :=
    ⟨encodeEFDerivWord π, hLen, efDeriv_accepted_by_efRefutationVerifier f π⟩
  exact ⟨hB, isigma1_refutes_noShortProofSentence hB,
    peano_refutes_noShortProofSentence hB, peano_noShortProof_unprovable_of_boundedProof hB⟩

/-- CNF specialization: any syntactic `EFProof cnf` lifts via `efProof_to_formulaDeriv` into an
accepted `efRefutationVerifier` proof witness that refutes `peanoNoShortProofSentence` in `Peano`. -/
theorem efProof_cnf_witness_breaks_peano_lower_bound {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) (B : Nat → Nat)
    (hLen : (encodeEFDerivWord (efProof_to_formulaDeriv π)).length ≤
      B (SATCertificate.encodeFormula cnf.toFormula).length) :
    BoundedProofLang efRefutationVerifier B (SATCertificate.encodeFormula cnf.toFormula) ∧
    (Peano ⊢ ∼(peanoNoShortProofSentence efRefutationVerifier
      (SATCertificate.encodeFormula cnf.toFormula)
      (B (SATCertificate.encodeFormula cnf.toFormula).length))) ∧
    ¬ (Peano ⊢ peanoNoShortProofSentence efRefutationVerifier
      (SATCertificate.encodeFormula cnf.toFormula)
      (B (SATCertificate.encodeFormula cnf.toFormula).length)) := by
  have h := efDeriv_witness_breaks_peano_lower_bound cnf.toFormula (efProof_to_formulaDeriv π) B hLen
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Concrete instantiations of `peanoEFTheory` SNARG equivalences across `⟨EF, WRP⟩`
(`efTFNPRefutationVerifier wrpCircuitTFNP` on `wrpTautologyGen`), any `DisjointNPVerifierPair`
(`disjointPairTautologyGen P`), `weakPhpTautologyGen`, and `gridTseitinTautologyGen`. -/
theorem concrete_peano_ef_tfnp_wrp_and_disjoint_pair_snargs :
    (∀ (B : Nat → Nat),
      TheoryCannotCertifyHardTautologies peanoEFTheory
          (efTFNPRefutationVerifier wrpCircuitTFNP) wrpTautologyGen B ↔
        SoundAgainstTProvableAdversaries peanoEFTheory
          (efTFNPRefutationVerifier wrpCircuitTFNP) B
          (generatorSuccinctArg (efTFNPRefutationVerifier wrpCircuitTFNP) B wrpTautologyGen)) ∧
    (∀ (P : BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair) (B : Nat → Nat),
      TheoryCannotCertifyHardTautologies peanoEFTheory
          efRefutationVerifier (disjointPairTautologyGen P) B ↔
        SoundAgainstTProvableAdversaries peanoEFTheory
          efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B (disjointPairTautologyGen P))) ∧
    (∀ (offset : Nat) (B : Nat → Nat),
      TheoryCannotCertifyHardTautologies peanoEFTheory
          efRefutationVerifier (weakPhpTautologyGen offset) B ↔
        SoundAgainstTProvableAdversaries peanoEFTheory
          efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B (weakPhpTautologyGen offset))) ∧
    (∀ (B : Nat → Nat),
      TheoryCannotCertifyHardTautologies peanoEFTheory
          efRefutationVerifier gridTseitinTautologyGen B ↔
        SoundAgainstTProvableAdversaries peanoEFTheory
          efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B gridTseitinTautologyGen)) := by
  refine ⟨fun B => ?_, fun P B => ?_, fun offset B => ?_, fun B => ?_⟩
  · exact succinct_argument_iff_unprovable_ef_bounds
      peanoEFTheory (efTFNPRefutationVerifier wrpCircuitTFNP) B wrpTautologyGen
      (peanoEFTheory_soundness _ B)
  · exact concrete_peano_ef_succinct_argument_iff_unprovable_bounds B (disjointPairTautologyGen P)
  · exact concrete_peano_ef_succinct_argument_iff_unprovable_bounds B (weakPhpTautologyGen offset)
  · exact concrete_peano_ef_succinct_argument_iff_unprovable_bounds B gridTseitinTautologyGen

/-- Coupling of concrete `Peano` + `EF` SNARG equivalence with `OptimalProofSystems` certified
universality and Gödel-II soundness unprovability (`switchedSoundnessSentence` and
`switchedNonCollapsePiSentence`). -/
theorem peano_ef_reflection_and_certified_optimality [Entailment.Consistent Peano] :
    (∀ (B : Nat → Nat) (G : TautologyGenerator),
      TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B ↔
        SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B G)) ∧
    (∀ (vPred : ArithmeticSemisentence 2),
      PeanoSoundCert vPred →
      ∀ V : UncertifiedCandidateVerifier,
      (Peano ⊢ “∀ x pf, !candidateAcceptsPred.val
        !!(PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k) x pf → !vPred x pf”) →
      ∃ d e : Nat,
        e = PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k ∧
        evalAST checkProofPeanoAST
          (Nat.pair d (substNumeralNat (⌜universalSoundTemplate⌝ : Nat) e)) = 1 ∧
        ∀ x pf : TTWord, V.accepts x pf = true →
          ∃ pf' : TTWord, certifiedUniversalAccepts x pf' = true ∧
            pf'.length = pf.length + d + e + 2) ∧
    (Peano ⊬ switchedSoundnessSentence) ∧
    (Peano ⊬ switchedNonCollapsePiSentence) :=
  ⟨concrete_peano_ef_succinct_argument_iff_unprovable_bounds,
   certified_enumerator_optimal_for_certified,
   consistency_switched_verifier_unprovable_soundness,
   pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩

/-! ## Section 3: Krajíček Disjunction-Splitting `DD_EF` & Student–Teacher Witnessing Bridge -/

/-- A `K`-branch Extended Frege disjunction-splitting instance: `K` CNF formulas `branches i`
over `n` shared variables whose conjunction `(List.finRange K).flatMap branches` admits a
syntactic Extended Frege refutation (`EFProof`). -/
structure EFDisjunctionCNF (K n : Nat) where
  branches : Fin K → CNF n
  refutation : EFProof ((List.finRange K).flatMap branches)

/-- Soundness of `EFDisjunctionCNF`: under every assignment `a : Assignment n`, at least one
branch `i : Fin K` is falsified (`(D.branches i).eval a = false`). -/
theorem efDisjunction_sound {K n : Nat} (D : EFDisjunctionCNF K n) (a : Assignment n) :
    ∃ i : Fin K, (D.branches i).eval a = false := by
  have hunsat : CNF.Unsatisfiable ((List.finRange K).flatMap D.branches) := ef_sound D.refutation
  have ha := hunsat a
  by_contra hnone
  have hall : ∀ i : Fin K, (D.branches i).eval a = true := fun i => by
    cases hbi : (D.branches i).eval a
    · exact False.elim (hnone ⟨i, hbi⟩)
    · rfl
  have hcomb : CNF.eval ((List.finRange K).flatMap D.branches) a = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨i, _, hci⟩
    exact (CNF.eval_eq_true_iff (D.branches i) a).mp (hall i) c hci
  rw [hcomb] at ha
  cases ha

/-- Every `EFDisjunctionCNF` compiles to a concrete accepted proof word in `efRefutationVerifier`. -/
theorem efDisjunction_accepted_by_efVerifier {K n : Nat} (D : EFDisjunctionCNF K n) :
    efRefutationVerifier.accepts
      (SATCertificate.encodeFormula (CNF.toFormula ((List.finRange K).flatMap D.branches)))
      (encodeEFDerivWord (efProof_to_formulaDeriv D.refutation)) = true :=
  efDeriv_accepted_by_efRefutationVerifier
    (CNF.toFormula ((List.finRange K).flatMap D.branches))
    (efProof_to_formulaDeriv D.refutation)

/-- Disjunction-splitting witnessing for `BoundedSigma1Formula n K` (`ef_tfnp_witnessing_characterization`
at `botCircuitTFNP`): any `EFProof` refuting `witnessFailureCNF φ` establishes `φ.Holds` and
extracts a polynomial-size `WitnessesSigma1ViaEFTFNP` witnessing circuit. -/
theorem efDisjunction_sigma1_witnessing {n K : Nat} (φ : BoundedSigma1Formula n K)
    (π : EFProof (witnessFailureCNF φ)) :
    φ.Holds ∧ Nonempty (WitnessesSigma1ViaEFTFNP botCircuitTFNP φ) := by
  have hHold : φ.Holds := (witnessFailureCNF_unsat_iff φ).mp (ef_sound π)
  obtain ⟨π', _⟩ := ef_tfnp_p_simulates_ef botCircuitTFNP π
  have hWit : Nonempty (WitnessesSigma1ViaEFTFNP botCircuitTFNP φ) :=
    (ef_tfnp_witnessing_characterization botCircuitTFNP φ).1.mpr ⟨π'⟩
  exact ⟨hHold, hWit⟩

/-- Variable-disjoint `EFDisjunctionCNF` Student–Teacher splitting (`DD_EF`): whenever the `K`
branches of `D` are semantically independent (`∀ g : Fin K → Assignment n, ∃ a, ∀ i, ...`),
at least one branch `D.branches i₀` is unsatisfiable and `kptStudent` isolates an unsatisfiable
branch against every adaptive Teacher `T : KPTTeacher K (Assignment n)` in `< K` queries. -/
theorem efDisjunction_disjoint_kpt_extraction {K n : Nat} (D : EFDisjunctionCNF K n)
    (hIndep : ∀ g : Fin K → Assignment n, ∃ a : Assignment n,
      ∀ i : Fin K, (D.branches i).eval a = (D.branches i).eval (g i)) :
    (∃ i₀ : Fin K, (D.branches i₀).Unsatisfiable) ∧
    (∀ T : KPTTeacher K (Assignment n),
      ∃ (i : Fin K) (tr : KPTTranscript K (Assignment n)),
        kptStudent (fun (_ : Unit) j a => !(D.branches j).eval a) () T = some (i, tr) ∧
        tr.length < K ∧
        (D.branches i).eval (T tr i) = false) := by
  have hcover : ∀ g : Fin K → Assignment n, ∃ i : Fin K, (D.branches i).eval (g i) = false := by
    intro g
    obtain ⟨a, ha⟩ := hIndep g
    obtain ⟨i, hi⟩ := efDisjunction_sound D a
    exact ⟨i, (ha i).symm.trans hi⟩
  have hrect : ∃ i₀ : Fin K, ∀ a : Assignment n, (D.branches i₀).eval a = false :=
    (FiniteCover.rectangle_iff (fun i a => (D.branches i).eval a = false)).mp hcover
  obtain ⟨i₀, hi₀⟩ := hrect
  have hex : ∃ i : Fin K, ∀ y : Assignment n, (!(D.branches i).eval y) = true :=
    ⟨i₀, fun y => by rw [hi₀ y]; rfl⟩
  refine ⟨⟨i₀, hi₀⟩, fun T => ?_⟩
  obtain ⟨i, tr, hres, _, hlen, hok⟩ :=
    kpt_bounded_student_teacher_extraction (fun (_ : Unit) j a => !(D.branches j).eval a) () hex T
  exact ⟨i, tr, hres, hlen, by simpa using hok⟩

/-- Choice-free `≤ K`-round Student–Teacher extraction on any `K`-branch `EF` disjunction or
witnessing relation (`kpt_bounded_student_teacher_extraction` + `kpt_finite_cover_of_bounded_choice`):
against every adaptive Teacher `T`, `kptStudent` succeeds in strictly fewer than `K` queries. -/
theorem kpt_ef_disjunction_splitting_extraction {α β : Type*} {K : Nat}
    (R : α → Fin K → β → Bool) (x : α)
    (hex : ∃ i : Fin K, ∀ y : β, R x i y = true) :
    (∀ T : KPTTeacher K β,
      ∃ (i : Fin K) (tr : KPTTranscript K β),
        kptStudent R x T = some (i, tr) ∧
        i ∈ kptRunCandidates R x T ∧
        tr.length < K ∧
        R x i (T tr i) = true) ∧
    (∀ g : Fin K → β, ∃ i ∈ List.finRange K, R x i (g i) = true) :=
  ⟨kpt_bounded_student_teacher_extraction R x hex,
   (kpt_finite_cover_of_bounded_choice R x hex).2⟩

/-- Concrete `PrimrecAST` table lookup returning `(vals[evalAST tag n]?).getD 0`. -/
def tableLookupAST (tag : PrimrecAST) (vals : List Nat) : PrimrecAST :=
  dispatchTagAST tag (vals.map constAST)

/-- Correctness of `tableLookupAST` on every natural number input. -/
theorem evalAST_tableLookupAST (tag : PrimrecAST) (vals : List Nat) (n : Nat) :
    evalAST (tableLookupAST tag vals) n = (vals[evalAST tag n]?).getD 0 := by
  rw [tableLookupAST, evalAST_dispatchTagAST, List.getElem?_map]
  cases vals[evalAST tag n]? <;> simp

private lemma evalAST_checkProofPeanoAST_eq_zero_iff (d φ : Nat) :
    evalAST checkProofPeanoAST (Nat.pair d φ) = 0 ↔ checkProofPeanoNat d φ = false := by
  classical
  rw [evalAST_checkProofPeanoAST, checkProofPeanoNat_eq_false_iff]
  by_cases hp : Proof (V := Nat) Peano d φ <;> simp [hp]

/-- Concrete `PrimrecAST` checker for `K`-branch `Peano`-reflection Student–Teacher games
indexed by an explicit list of negated sentence codes `negCodes : List Nat`:
on `Nat.pair w d`, returns `1` iff `w < K` and `d` is NOT a `Peano` proof of `negCodes[w]`. -/
def paNegCheckListAST (K : Nat) (negCodes : List Nat) : PrimrecAST :=
  and2AST (lt2AST .left (constAST K))
    (eq2AST (.comp checkProofPeanoAST (.pair .right (tableLookupAST .left negCodes))) .zero)

/-- Exact characterization of `paNegCheckListAST K negCodes` on `(w, d)`. -/
theorem evalAST_paNegCheckListAST (K : Nat) (negCodes : List Nat) (w d : Nat) :
    evalAST (paNegCheckListAST K negCodes) (Nat.pair w d) ≠ 0 ↔
      w < K ∧ checkProofPeanoNat d ((negCodes[w]?).getD 0) = false := by
  unfold paNegCheckListAST and2AST lt2AST eq2AST
  rw [evalAST_comp, evalAST_andBoolAST, evalAST_pair, evalAST_comp, evalAST_ltAST,
    evalAST_pair, evalAST_left, evalAST_constAST, evalAST_comp, evalAST_eqAST,
    evalAST_pair, evalAST_comp, evalAST_pair, evalAST_right, evalAST_tableLookupAST,
    evalAST_left, evalAST_zero]
  simp only [Nat.unpair_pair, evalAST_checkProofPeanoAST_eq_zero_iff]
  by_cases hw : w < K <;> by_cases hc : checkProofPeanoNat d ((negCodes[w]?).getD 0) = false <;>
    simp [hw, hc]

/-- Concrete `PrimrecAST` checker for `K`-branch `Peano`-reflection Student–Teacher games:
on `Nat.pair w d`, returns `1` iff `w < K` and `d` is NOT a `Peano` proof of `∼(candSents w)`. -/
noncomputable def paNegCheckAST {K : Nat} (candSents : Fin K → ArithmeticSentence) : PrimrecAST :=
  paNegCheckListAST K ((List.finRange K).map (fun i => (⌜∼(candSents i)⌝ : Nat)))

/-- Exact characterization of `paNegCheckAST candSents` on `(w, d)`: nonzero iff `w < K` and
`checkProofPeanoNat d ⌜∼(candSents ⟨w, hw⟩)⌝ = false`. -/
theorem evalAST_paNegCheckAST {K : Nat} (candSents : Fin K → ArithmeticSentence) (w d : Nat) :
    evalAST (paNegCheckAST candSents) (Nat.pair w d) ≠ 0 ↔
      ∃ hw : w < K, checkProofPeanoNat d (⌜∼(candSents ⟨w, hw⟩)⌝ : Nat) = false := by
  dsimp only [paNegCheckAST]
  rw [evalAST_paNegCheckListAST]
  let negCodes : List Nat := (List.finRange K).map (fun i => (⌜∼(candSents i)⌝ : Nat))
  change (w < K ∧ checkProofPeanoNat d ((negCodes[w]?).getD 0) = false) ↔ _
  have hget : ∀ hw : w < K, (negCodes[w]?).getD 0 = (⌜∼(candSents ⟨w, hw⟩)⌝ : Nat) := fun hw => by
    have hw' : w < negCodes.length := by simp only [negCodes, List.length_map, List.length_finRange]; exact hw
    simp only [List.getElem?_eq_getElem hw', Option.getD_some, negCodes, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  exact ⟨fun ⟨hw, hcf⟩ => ⟨hw, by rwa [hget hw] at hcf⟩, fun ⟨hw, hcf⟩ => ⟨hw, by rwa [hget hw]⟩⟩

/-- Concrete `KreiselNCI.OracleController` realizing the `K`-round `KPT` Student–Teacher protocol
against `Peano` refutations of `candSents : Fin K → ArithmeticSentence`. -/
noncomputable def efReflectionKPTController {K : Nat} (candSents : Fin K → ArithmeticSentence) :
    KreiselNCI.OracleController :=
  boundedKPTController K (paNegCheckAST candSents)

/-- Verified execution of `efReflectionKPTController candSents`: halts in `≤ K + 1` steps for
every challenger `g : Nat → Nat`, and whenever at least one branch `w₀ : Fin K` satisfies
`Peano ⊬ ∼(candSents w₀)`, extracts a winning branch `w < K` not refuted by `Peano` proof code
`g w`. -/
theorem efReflectionKPTController_run {K : Nat} (hK : 0 < K)
    (candSents : Fin K → ArithmeticSentence) (g : Nat → Nat) :
    ∃ w : Nat, w < K ∧
      (w, 0) ∈ (efReflectionKPTController candSents).runFuel g (K + 1) ∧
      (w, 0) ∈ (efReflectionKPTController candSents).run g ∧
      ((∃ w₀ : Fin K, ¬ (Peano ⊢ ∼(candSents w₀))) →
        ∃ hw : w < K, checkProofPeanoNat (g w) (⌜∼(candSents ⟨w, hw⟩)⌝ : Nat) = false) := by
  obtain ⟨w, hw_lt, hfuel, hrun, hwin⟩ := boundedKPTController_run K (paNegCheckAST candSents) hK g
  refine ⟨w, hw_lt, hfuel, hrun, fun ⟨w₀, hnp⟩ => ?_⟩
  have hex : ∃ w₁ < K, ∀ y : Nat, evalAST (paNegCheckAST candSents) (Nat.pair w₁ y) ≠ 0 := by
    refine ⟨w₀.val, w₀.isLt, fun d => ?_⟩
    rw [evalAST_paNegCheckAST]
    refine ⟨w₀.isLt, ?_⟩
    rw [checkProofPeanoNat_eq_false_iff]
    intro hd
    exact hnp (provable_iff_provable.mp ⟨d, hd⟩)
  exact (evalAST_paNegCheckAST candSents w (g w)).mp (hwin hex)

/-- **Student–Teacher Proof-System Cover vs. `NP ≠ coNP` (`kpt_ef_student_teacher_vs_coNP`):**
1. If `K > 0` candidate polynomial-time proof-system indices `candidates : Fin K → Nat` admit a
   `K`-round `boundedKPTController` cover over all `K`-tuples of challenge formulas, then
   `coSat` is in `NP` (`SATCertificate.InNP (fun x => !SATCertificate.satWord x)`).
2. Contrapositively, assuming `NP ≠ coNP` (`¬ SATCertificate.InNP (fun x => !SATCertificate.satWord x)`),
   every candidate proof-system index `w` fails on an explicit counterexample formula `xs`, and
   no finite `K`-tuple of candidate `UNSAT` / `EF` proof systems can form a `boundedKPTController`
   cover. -/
theorem kpt_ef_student_teacher_vs_coNP :
    (∀ {K : Nat}, 0 < K → ∀ (candidates : Fin K → Nat) (rChkAST : PrimrecAST),
      (∀ (i : Fin K) (x : TTWord), evalAST rChkAST (Nat.pair i.val (PNP.HFSWordTable.encodeWordNat x)) ≠ 0 →
        ((!SATCertificate.satWord x) = true ↔
          ∃ ws : BinaryMachine.Word,
            ws.length = coWitCoeff (candidates i) * (x.length + 1) ^ coWitExp (candidates i) ∧
            BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg (candidates i))) (x ++ ws)
              (coTimeCoeff (candidates i) * (x.length + 1) ^ coTimeExp (candidates i)) = some true)) →
      (∃ w₀ < K, ∀ y : Nat, evalAST rChkAST (Nat.pair w₀ y) ≠ 0) →
      SATCertificate.InNP (fun x => !SATCertificate.satWord x)) ∧
    (¬ SATCertificate.InNP (fun x => !SATCertificate.satWord x) →
      (∀ w : Nat, ∃ xs : TTWord,
        ¬((!SATCertificate.satWord xs) = true ↔
          ∃ ws : BinaryMachine.Word,
            ws.length = coWitCoeff w * (xs.length + 1) ^ coWitExp w ∧
            BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg w)) (xs ++ ws)
              (coTimeCoeff w * (xs.length + 1) ^ coTimeExp w) = some true)) ∧
      (∀ {K : Nat} (candidates : Fin K → Nat),
        ¬ (∀ xs : Fin K → TTWord, ∃ i : Fin K,
          ((!SATCertificate.satWord (xs i)) = true ↔
            ∃ ws : BinaryMachine.Word,
              ws.length = coWitCoeff (candidates i) * ((xs i).length + 1) ^ coWitExp (candidates i) ∧
              BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg (candidates i)))
                (xs i ++ ws)
                (coTimeCoeff (candidates i) * ((xs i).length + 1) ^ coTimeExp (candidates i)) =
                some true)))) := by
  refine ⟨fun {K} hK candidates rChkAST hSound hex => ?_, fun hnot => ?_⟩
  · apply coSat_finite_cover_implies_inNP_coSatWord candidates
    intro xs
    have hrect := boundedKPTController_rectangle K rChkAST hK hex
      (fun i => PNP.HFSWordTable.encodeWordNat (xs i))
    obtain ⟨i, hi⟩ := hrect
    exact ⟨i, hSound i (xs i) hi⟩
  · exact ⟨coSat_counterexample_refuter_of_not_coNP hnot,
      fun candidates hcov => hnot (coSat_finite_cover_implies_inNP_coSatWord candidates hcov)⟩

/-- **Student–Teacher Extraction on `EF` Proof Reflection & Unprovable `EF` Size Bounds
(`kpt_ef_reflection_snarg_dichotomy`):**
Given `K > 0`, a size bound `B : Nat → Nat`, a generator `G : TautologyGenerator`, and any
`K` candidate indices `ks : Fin K → Nat`, let
`candSents i := peanoNoShortProofSentence efRefutationVerifier (G.inst (ks i)) (B (G.inst (ks i)).length)`.
Then:
1. **Unconditional Extraction for Hard Slices:** If at least one `G.inst (ks i₀)` has no `EF`
   refutation of length `≤ B |G.inst (ks i₀)|`, then `efReflectionKPTController candSents`
   succeeds in `≤ K + 1` steps against every challenger `g : Nat → Nat`, extracting a branch `w < K`
   whose lower-bound claim is not refuted by `Peano` proof `g w`.
2. **Provable-Lower-Bound vs. SNARG-Soundness Dichotomy:**
   - If `Peano` cannot certify `EF` size-`> B` bounds on `G`
     (`TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B`), then
     `generatorSuccinctArg efRefutationVerifier B G` is sound against ALL `Peano`-provable
     adversaries (and no `Peano`-provable `kptStudent` can exhibit a `Peano`-certified lower bound).
   - Conversely, if `Peano` certifies `candSents i₀` for some `i₀ : Fin K` (under
     `[Entailment.Consistent Peano]`), then BOTH `generatorSuccinctArg efRefutationVerifier B G`
     is broken by an explicit `TProvableRefutationAdversary` AND `efReflectionKPTController candSents`
     succeeds in `≤ K + 1` steps against every `Peano`-refutation challenger! -/
theorem kpt_ef_reflection_snarg_dichotomy
    {K : Nat} (hK : 0 < K) (B : Nat → Nat) (G : TautologyGenerator) (ks : Fin K → Nat) :
    let candSents : Fin K → ArithmeticSentence := fun i =>
      peanoNoShortProofSentence efRefutationVerifier (G.inst (ks i)) (B (G.inst (ks i)).length)
    ((∃ i₀ : Fin K, ¬ BoundedProofLang efRefutationVerifier B (G.inst (ks i₀))) →
      ∀ g : Nat → Nat, ∃ w : Nat, w < K ∧
        (w, 0) ∈ (efReflectionKPTController candSents).runFuel g (K + 1) ∧
        ∃ hw : w < K, checkProofPeanoNat (g w) (⌜∼(candSents ⟨w, hw⟩)⌝ : Nat) = false) ∧
    (TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B →
      SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G)) ∧
    ((∃ i₀ : Fin K, Peano ⊢ candSents i₀) →
      ¬ TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B ∧
      ¬ SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G) ∧
      (∀ g : Nat → Nat, ∃ w : Nat, w < K ∧
        (w, 0) ∈ (efReflectionKPTController candSents).runFuel g (K + 1) ∧
        ∃ hw : w < K, checkProofPeanoNat (g w) (⌜∼(candSents ⟨w, hw⟩)⌝ : Nat) = false)) := by
  dsimp only
  set candSents : Fin K → ArithmeticSentence := fun i =>
    peanoNoShortProofSentence efRefutationVerifier (G.inst (ks i)) (B (G.inst (ks i)).length)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i₀, hNoShort⟩ g
    have hnot : ¬ (Peano ⊢ ∼(candSents i₀)) := by
      intro hneg
      have hnat := Theory.Proof.sound hneg (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* Peano)
      dsimp only [candSents, peanoNoShortProofSentence] at hnat
      simp [models_iff] at hnat
      -- In `Nat`, `∼(∼wordHasOnePred)` means `wordHasOnePred`, which yields a short proof!
      have hmem : true ∈ acceptTable efRefutationVerifier (G.inst (ks i₀))
          (B (G.inst (ks i₀)).length) :=
        (wordHasOnePred_nat_iff _).mp hnat
      exact hNoShort ((mem_true_acceptTable_iff _ _ _).mp hmem)
    obtain ⟨w, hw, hfuel, _, hwin⟩ := efReflectionKPTController_run hK candSents g
    exact ⟨w, hw, hfuel, hwin ⟨i₀, hnot⟩⟩
  · intro hUnprov
    exact (concrete_peano_ef_succinct_argument_iff_unprovable_bounds B G).mp hUnprov
  · rintro ⟨i₀, hProv⟩
    have hNotUnprov : ¬ TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B := by
      intro hU
      exact hU (ks i₀)
        ⟨(peano_unsatSentence_iff_unSatWord (G.inst (ks i₀))).mpr (G.inst_unsat (ks i₀)), hProv⟩
    have hBreak : ¬ SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
        (generatorSuccinctArg efRefutationVerifier B G) := by
      intro hS
      exact hNotUnprov ((concrete_peano_ef_succinct_argument_iff_unprovable_bounds B G).mpr hS)
    have hNotRef : ¬ (Peano ⊢ ∼(candSents i₀)) := fun hneg =>
      absurd (Theory.Proof.sound hProv (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* Peano))
        (by simpa only [models_iff, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq] using
          Theory.Proof.sound hneg (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* Peano))
    refine ⟨hNotUnprov, hBreak, fun g => ?_⟩
    obtain ⟨w, hw, hfuel, _, hwin⟩ := efReflectionKPTController_run hK candSents g
    exact ⟨w, hw, hfuel, hwin ⟨i₀, hNotRef⟩⟩

/-- Unbounded-horizon contrast (`kpt_unbounded_defeats_any_fixed_round_bound`): without an *a-priori*
bound `K` on the number of disjunction branches or Student queries, every fixed `B`-round adaptive
`InteractiveStudent` is defeated by an explicit decidable relation `R` with `∃ w, ∀ y, R w y = true`. -/
theorem kpt_ef_unbounded_horizon_contrast [Entailment.Consistent Peano] (K : Nat) :
    (∀ (R : Unit → Fin K → Nat → Bool),
      (∃ i : Fin K, ∀ y : Nat, R () i y = true) →
      ∀ T : KPTTeacher K Nat, ∃ i tr, kptStudent R () T = some (i, tr) ∧
        tr.length < K ∧ R () i (T tr i) = true) ∧
    (∀ (S : InteractiveStudent) (B : Nat),
      ∃ (R : Nat → Nat → Bool) (T : KreiselNCI.Transcript → Nat → Nat),
        (∃ w : Nat, ∀ y : Nat, R w y = true) ∧
        runInteractiveStudent S R T B [] = none) ∧
    (Peano ⊬ PNP.FiniteObstruction.rangeBound K) :=
  ⟨(kpt_finite_bound_essential K).1,
   (kpt_finite_bound_essential K).2.1,
   (kpt_finite_bound_essential K).2.2.2.2⟩

/-! ## Section 4: Unified Concrete `Peano` / `IΣ₁` + `EF` SNARG & `DD_EF` Student–Teacher Synthesis -/

/-- Unified synthesis theorem combining:
1. Concrete `peanoEFTheory` (`Peano`) and `isigma1EFTheory` (`𝗜𝚺₁`) SNARG ↔ unprovable-`EF`-bounds
   biconditionals (`concrete_peano_ef_succinct_argument_iff_unprovable_bounds`,
   `concrete_isigma1_ef_succinct_argument_iff_unprovable_bounds`) and `Bootstrapping.Proof Peano`
   (`checkProofPeanoNat`) reflection (`peano_ef_snarg_iff_computable_proof_check`).
2. Concrete syntactic `EFDeriv` / `EFProof` witness breaking (`efDeriv_witness_breaks_peano_lower_bound`)
   and `⟨EF, WRP⟩` / `DisjointNPVerifierPair` specializations.
3. Certified universal proof enumeration (`certified_enumerator_optimal_for_certified`) paired with
   Gödel-II soundness unprovability (`switchedSoundnessSentence`, `switchedNonCollapsePiSentence`).
4. Krajíček Disjunction-Splitting `DD_EF` (`efDisjunction_sound`, `efDisjunction_sigma1_witnessing`),
   bounded-round Student–Teacher extraction (`kpt_ef_disjunction_splitting_extraction`), the
   `NP ≠ coNP` cover obstruction (`kpt_ef_student_teacher_vs_coNP`), and `EF` reflection SNARG
   dichotomy (`kpt_ef_reflection_snarg_dichotomy`). -/
theorem concrete_peano_ef_snarg_and_dd_kpt_synthesis [Entailment.Consistent Peano] :
    (∀ (B : Nat → Nat) (G : TautologyGenerator),
      TheoryCannotCertifyHardTautologies peanoEFTheory efRefutationVerifier G B ↔
        SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B G)) ∧
    (∀ (proofBudget : Nat → Nat → Nat) (B : Nat → Nat) (G : TautologyGenerator),
      TheoryCannotCertifyHardTautologies (peanoBoundedEFTheory proofBudget) efRefutationVerifier G B ↔
        SoundAgainstTProvableAdversaries (peanoBoundedEFTheory proofBudget) efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B G)) ∧
    (∀ (B : Nat → Nat) (G : TautologyGenerator),
      TheoryCannotCertifyHardTautologies isigma1EFTheory efRefutationVerifier G B ↔
        SoundAgainstTProvableAdversaries isigma1EFTheory efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B G)) ∧
    (∀ (B : Nat → Nat) (G : TautologyGenerator),
      SoundAgainstTProvableAdversaries peanoEFTheory efRefutationVerifier B
          (generatorSuccinctArg efRefutationVerifier B G) ↔
        ∀ k d : Nat,
          checkProofPeanoNat d
            (⌜peanoNoShortProofSentence efRefutationVerifier (G.inst k) (B (G.inst k).length)⌝ : Nat) =
            false) ∧
    (∀ {n : Nat} (f : Formula n) (π : EFDeriv [formulaToFrege f] .falsum) (B : Nat → Nat),
      (encodeEFDerivWord π).length ≤ B (SATCertificate.encodeFormula f).length →
      ¬ (Peano ⊢ peanoNoShortProofSentence efRefutationVerifier
        (SATCertificate.encodeFormula f) (B (SATCertificate.encodeFormula f).length))) ∧
    (Peano ⊬ switchedSoundnessSentence ∧ Peano ⊬ switchedNonCollapsePiSentence) ∧
    (∀ {K n : Nat} (D : EFDisjunctionCNF K n) (a : Assignment n),
      ∃ i : Fin K, (D.branches i).eval a = false) ∧
    (∀ {n K : Nat} (φ : BoundedSigma1Formula n K),
      EFProof (witnessFailureCNF φ) →
      φ.Holds ∧ Nonempty (WitnessesSigma1ViaEFTFNP botCircuitTFNP φ)) ∧
    (¬ SATCertificate.InNP (fun x => !SATCertificate.satWord x) →
      ∀ {K : Nat} (candidates : Fin K → Nat),
        ¬ (∀ xs : Fin K → TTWord, ∃ i : Fin K,
          ((!SATCertificate.satWord (xs i)) = true ↔
            ∃ ws : BinaryMachine.Word,
              ws.length = coWitCoeff (candidates i) * ((xs i).length + 1) ^ coWitExp (candidates i) ∧
              BinaryMachine.evaluate (BinaryMachine.decodeProgram (coProg (candidates i)))
                (xs i ++ ws)
                (coTimeCoeff (candidates i) * ((xs i).length + 1) ^ coTimeExp (candidates i)) =
                some true))) :=
  ⟨concrete_peano_ef_succinct_argument_iff_unprovable_bounds,
   concrete_peano_bounded_ef_succinct_argument_iff_unprovable_bounds,
   concrete_isigma1_ef_succinct_argument_iff_unprovable_bounds,
   peano_ef_snarg_iff_computable_proof_check,
   fun f π B hLen => (efDeriv_witness_breaks_peano_lower_bound f π B hLen).2.2.2,
   ⟨consistency_switched_verifier_unprovable_soundness,
    pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩,
   fun D a => efDisjunction_sound D a,
   fun φ π => efDisjunction_sigma1_witnessing φ π,
   fun hnot {K} candidates => (kpt_ef_student_teacher_vs_coNP.2 hnot).2 (K := K) candidates⟩

end PNP.ConcreteBoundedArithSNARG
