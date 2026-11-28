import PNP.ComputablePeanoProof
import PNP.NumericValidation
import PNP.StandardRoot
import PNP.HANegativeTranslation
import PNP.BoundedTranslation
import PNP.NumericSearchTotalizer

/-!
# Goal-Generalized Numerical Heyting Validation and Proof-Code Translations (`PNP.NumericHeytingTranslation`)

This module builds a primitive-recursive proof checker for `StandardRoot.Heyting`
over arbitrary target sentence codes and constructs validated partial-recursive
proof-code translators between `Peano` and `StandardRoot.Heyting`:

1. **Goal-generalized numerical `Heyting` validator (`validHeytingProof`)**:
   Checks whether a raw certificate code `q : Nat` (`[axiomList, nodeList, resultIndex]`)
   is a valid annotated `LJ` derivation from `StandardRoot.Heyting` axioms
   proving target sentence code `goalCode : Nat`, using multiplicity-based
   `NumericCheckerComputability.contextEq` (avoiding `Multiset.toList`) and
   `NumericValidation.run`. Proves `Primrec₂ validHeytingProof`, all-raw
   soundness, and choice-free 44-case annotation completeness (`encodeHeytingProof`).
2. **Numerical syntax and proof-code wrappers (`Primrec`) & `ProofCoding`**:
   Implements primitive-recursive numeral substitution, universal closure,
   negative/faithful/classical formula translations, existential-introduction
   proof-code wrapping, choice-free `replaceTheoryComp`, and instantiates
   `ProofCoding` with `checkProofPeanoNat`, `validHeytingProof`, and
   `substNumeralNat`.
3. **Validated `Partrec` proof-code converters**:
   Constructs `i08Convert`, `paToHeytingNegMap`, `paToHeytingMap`,
   `paToHeytingCertMap`, and `heytingToPaMap` with explicit malformed-input
   rejection (`Part.none`) and verified termination and soundness on valid
   proof codes.
-/

namespace PNP.NumericHeytingTranslation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.StandardRoot PNP.AnnotatedLJChecker PNP.AnnotatedHeytingChecker
open PNP.NumericIntuitionisticSyntax PNP.NumericAnnotatedChecker
open PNP.NumericCheckerComputability PNP.NumericRuleReconstruction
open PNP.NumericFormulaAxioms PNP.NumericFormulaTemplates PNP.NumericValidation
open PNP.ComputablePeanoProof

open Primrec (fst snd unpair nat_sub nat_natToList list_length list_cons list_append list_getD
  list_getElem? option_some option_map option_getD)
open PNP.ReifiedPartrec (evalAST evalAST_primrec)
open PNP.NumericFormulaOperations (substCode substCode_primrec substCode_encode)
set_option linter.unusedSimpArgs false

private theorem pr_getD {α} [Primcodable α] {f : α → Nat} (hf : Primrec f) (k : Nat) :
    Primrec fun a => (Nat.natToList (f a)).getD k 0 :=
  (list_getD 0).comp (nat_natToList.comp hf) (Primrec.const k)
private theorem pr_cons {α} [Primcodable α] {f : α → Nat} {g : α → List Nat}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a :: g a :=
  list_cons.comp hf hg
private theorem pr_sing {α} [Primcodable α] {f : α → Nat} (hf : Primrec f) :
    Primrec fun a => [f a] := list_cons.comp hf (Primrec.const [])

/-! ## 1. Goal-Generalized Computable `validHeytingProof` (`Primrec₂`) and All-Raw Soundness -/

/-- Typed goal-free certificate body (`[axioms, nodes, resultIndex]`) paired against an
arbitrary target sentence `E : Sentenceᵢ ℒₒᵣ`. -/
structure HeytingCertificate where
  axioms : List AxiomTag
  nodes : List (Node ℒₒᵣ)
  resultIndex : Nat

namespace HeytingCertificate

/-- Multiset of `StandardRoot.Heyting` axiom sentences referenced by `c.axioms`. -/
def context (c : HeytingCertificate) : Multiset (Sentenceᵢ ℒₒᵣ) :=
  ↑(c.axioms.map AxiomTag.formula)

/-- Target `LJ` judgment `(c.context, some E)` checked for certificate `c` and sentence `E`. -/
def goal (c : HeytingCertificate) (E : Sentenceᵢ ℒₒᵣ) : Judgment ℒₒᵣ :=
  ((c.context).map Rewriting.emb, some (Rewriting.emb E))

/-- Decidable `AnnotatedLJChecker` validation of certificate `c` against target sentence `E`. -/
def valid (c : HeytingCertificate) (E : Sentenceᵢ ℒₒᵣ) : Bool :=
  AnnotatedLJChecker.valid c.nodes c.resultIndex (c.goal E)

/-- Soundness of `HeytingCertificate.valid`: acceptance implies `StandardRoot.Heyting ⊢ E`. -/
theorem sound (c : HeytingCertificate) (E : Sentenceᵢ ℒₒᵣ) (hv : c.valid E = true) :
    Heyting ⊢ E := by
  obtain ⟨d⟩ := AnnotatedLJChecker.valid_sound c.nodes c.resultIndex (c.goal E) hv
  refine ⟨⟨c.context, ?_, d⟩⟩
  intro A hA
  obtain ⟨tag, _, rfl⟩ := List.mem_map.mp (show A ∈ c.axioms.map AxiomTag.formula from hA)
  exact tag.member

end HeytingCertificate

/-- Concrete primitive-recursive proof-checking and numeral-substitution interface
instantiated with actual `Peano` (`Bootstrapping.Proof Peano`) and `StandardRoot.Heyting` checkers. -/
structure ProofCoding where
  checkPA : Nat → Nat → Bool
  checkHA : Nat → Nat → Bool
  substPA : Nat → Nat → Nat
  substHA : Nat → Nat → Nat
  checkPA_primrec : Primrec₂ checkPA
  checkHA_primrec : Primrec₂ checkHA
  substPA_primrec : Primrec₂ substPA
  substHA_primrec : Primrec₂ substHA
  checkPA_iff : ∀ d φ, checkPA d φ = true ↔ Proof Peano d φ
  checkHA_sound : ∀ E q, checkHA (NumericIntuitionisticSyntax.toNat E) q = true → Heyting ⊢ E
  checkHA_complete : ∀ E, Heyting ⊢ E → ∃ q, checkHA (NumericIntuitionisticSyntax.toNat E) q = true
  substPA_quote : ∀ (A : ArithmeticSemisentence 1) (n : Nat),
    substPA (⌜A⌝ : Nat) n = ⌜(A/[(↑n : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝
  substHA_toNat : ∀ (A : Semisentenceᵢ ℒₒᵣ 1) (n : Nat),
    substHA (NumericIntuitionisticSyntax.toNat A) n =
      NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)])

/-- Executable decoder for `[axioms, nodes, resultIndex]` raw certificate codes. -/
def decodeHeytingCertificate (q : Nat) : Option HeytingCertificate :=
  match Nat.natToList q with
  | [as, ns, r] => do
    return ⟨← parseList decodeAxiom (Nat.natToList as),
      ← parseList decodeNode (Nat.natToList ns), r⟩
  | _ => none

/-- Primitive-recursive well-formedness check for `[axioms, nodes, resultIndex]` codes. -/
def heytingCertificateOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length = 3 ∧
    allOk axiomOk (Nat.natToList (l.getD 0 0)) = true ∧
    allOk nodeOk (Nat.natToList (l.getD 1 0)) = true)

/-- `heytingCertificateOk` is primitive recursive. -/
@[primrec] theorem heytingCertificateOk_primrec : Primrec heytingCertificateOk :=
  ((Primrec.eq.comp (list_length.comp nat_natToList) (Primrec.const 3)).and
    ((Primrec.eq.comp ((primrec_allOk primrec_axiomOk).comp
        (nat_natToList.comp (pr_getD Primrec.id 0))) (Primrec.const true)).and
     (Primrec.eq.comp ((primrec_allOk primrec_nodeOk).comp
        (nat_natToList.comp (pr_getD Primrec.id 1))) (Primrec.const true)))).decide

/-- `heytingCertificateOk q` agrees exactly with `(decodeHeytingCertificate q).isSome`. -/
theorem heytingCertificateOk_eq (q : Nat) :
    heytingCertificateOk q = (decodeHeytingCertificate q).isSome := by
  unfold heytingCertificateOk decodeHeytingCertificate
  rcases Nat.natToList q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · have h1 : allOk axiomOk (Nat.natToList a) = (parseList decodeAxiom (Nat.natToList a)).isSome :=
      (funext axiomOk_eq) ▸ allOk_parseList decodeAxiom (Nat.natToList a)
    have h2 : allOk nodeOk (Nat.natToList b) = (parseList decodeNode (Nat.natToList b)).isSome :=
      (funext nodeOk_eq) ▸ allOk_parseList decodeNode (Nat.natToList b)
    cases ha : parseList decodeAxiom (Nat.natToList a) <;>
      cases hn : parseList decodeNode (Nat.natToList b) <;>
      simp only [h1, h2, ha, hn, List.length_cons, List.length_nil, List.getD_cons_zero,
        List.getD_cons_succ, Option.isSome_none, Option.isSome_some, Option.bind_none,
        Option.bind_some, Option.pure_def, Bind.bind, Pure.pure, Bool.false_eq_true,
        true_and, and_true, and_false, decide_true, decide_false]
  · simp only [List.length_cons, Nat.add_eq_right, Nat.reduceEqDiff, Nat.add_eq_zero_iff,
      and_false, false_and, decide_false, Option.isSome_none]

/-- Field decomposition lemma for any `q` decoded by `decodeHeytingCertificate`. -/
theorem decoded_heyting_fields {q : Nat} {c : HeytingCertificate}
    (hc : decodeHeytingCertificate q = some c) :
    ∃ ax ns, Nat.natToList q = [ax, ns, c.resultIndex] ∧
      parseList decodeAxiom (Nat.natToList ax) = some c.axioms ∧
      parseList decodeNode (Nat.natToList ns) = some c.nodes := by
  unfold decodeHeytingCertificate at hc
  generalize hl : Nat.natToList q = l at hc
  rcases l with _ | ⟨ax, _ | ⟨ns, _ | ⟨r, _ | ⟨extra, l⟩⟩⟩⟩ <;> try cases hc
  dsimp only at hc
  cases hx : parseList decodeAxiom (Nat.natToList ax) <;>
    cases hn : parseList decodeNode (Nat.natToList ns) <;>
    simp only [hx, hn, Option.bind_none, Option.bind_some, Option.pure_def, Bind.bind, Pure.pure,
      Option.some.injEq, reduceCtorEq] at hc
  subst c; exact ⟨ax, ns, rfl, hx, hn⟩

/-- Raw numerical target judgment for sentence code `goalCode` and certificate code `q`. -/
def heytingGoalRaw (goalCode q : Nat) : RawJudgment :=
  (axiomCodes (Nat.natToList ((Nat.natToList q).getD 0 0)),
    some (normalized (ζ := Empty) 0 goalCode - 1))

/-- `heytingGoalRaw` is primitive recursive in `(goalCode, q)`. -/
@[primrec] theorem heytingGoalRaw_primrec : Primrec₂ heytingGoalRaw :=
  (axiomCodes_primrec.comp (nat_natToList.comp (pr_getD snd 0))).pair
    (option_some.comp (nat_sub.comp ((primrec_normalized (ζ := Empty)).comp (Primrec.const 0) fst) (Primrec.const 1)))

/-- Computable primitive-recursive goal-generalized `StandardRoot.Heyting` validator.
Rejects malformed target sentence codes (`sentenceOk 0 goalCode = false`) and malformed
certificate codes (`heytingCertificateOk q = false`) with `false`. -/
def validHeytingProof (goalCode q : Nat) : Bool :=
  if sentenceOk 0 goalCode && heytingCertificateOk q then
    let l := Nat.natToList q
    ((run (Nat.natToList (l.getD 1 0)) (some [])).map fun ks =>
      optionEq ks[l.getD 2 0]? (some (heytingGoalRaw goalCode q))).getD false
  else false

/-- `validHeytingProof` is primitive recursive in `(goalCode, q)`. -/
@[primrec] theorem validHeytingProof_primrec : Primrec₂ validHeytingProof :=
  Primrec.ite
    (Primrec.eq.comp (Primrec.and.comp (primrec_sentenceOk.comp (Primrec.const 0) fst)
      (heytingCertificateOk_primrec.comp snd)) (Primrec.const true))
    (option_getD.comp (option_map
      (run_primrec.comp (nat_natToList.comp (pr_getD snd 1)) (Primrec.const (some [])))
      (optionEq_primrec.comp (list_getElem?.comp snd (pr_getD (snd.comp fst) 2))
        (option_some.comp (heytingGoalRaw_primrec.comp (fst.comp fst) (snd.comp fst)))))
      (Primrec.const false))
    (Primrec.const false)

/-- Representation agreement between raw goal judgment `heytingGoalRaw goalCode q` and typed `c.goal E`. -/
theorem heytingGoalRaw_rep {goalCode q : Nat} {E : Sentenceᵢ ℒₒᵣ} {c : HeytingCertificate}
    (hE : ofNat (ξ := Empty) 0 goalCode = some E)
    (hc : decodeHeytingCertificate q = some c) :
    rawRep (heytingGoalRaw goalCode q) = typedRep (c.goal E) := by
  obtain ⟨ax, ns, hl, hx, _⟩ := decoded_heyting_fields hc
  have hnorm : normalized (ζ := Empty) 0 goalCode - 1 = encode (Rewriting.emb E : Propositionᵢ ℒₒᵣ) := by
    simp only [normalized, hE, encode_some, Nat.succ_sub_one]; exact (formula_encode_emb E).symm
  change ((axiomCodes (Nat.natToList ((Nat.natToList q).getD 0 0)) : Multiset Nat),
    some (normalized (ζ := Empty) 0 goalCode - 1)) = _
  rw [hnorm, hl]
  simp only [List.getD_cons_zero, axiomCodes_correct hx, typedRep, HeytingCertificate.goal,
    HeytingCertificate.context, Multiset.map_coe, List.map_map, Function.comp_def, Option.map_some]; rfl

/-- Exact agreement on all raw `(goalCode, q)` pairs, including malformed inputs. -/
theorem validHeytingProof_eq (goalCode q : Nat) :
    validHeytingProof goalCode q =
      match ofNat (ξ := Empty) 0 goalCode,
          decodeHeytingCertificate q with
      | some E, some c => c.valid E
      | _, _ => false := by
  unfold validHeytingProof
  rw [sentenceOk_eq, heytingCertificateOk_eq]
  cases hE : ofNat (ξ := Empty) 0 goalCode with
  | none => rfl
  | some E =>
    cases hc : decodeHeytingCertificate q with
    | none => rfl
    | some c =>
      obtain ⟨ax, ns, hl, _, hn⟩ := decoded_heyting_fields hc
      have hr := run_rep (ks := some []) (ts := some []) rfl (Nat.natToList ns)
      rw [typedRun_eq, hn, Option.bind_some] at hr
      have hg := heytingGoalRaw_rep hE hc
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, hl,
        List.getD_cons_succ, List.getD_cons_zero]
      cases hk : run (Nat.natToList ns) (some []) <;>
        cases ht : checkFrom c.nodes [] <;>
        simp only [hk, ht, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hr
      · simp only [Option.map_none, Option.getD_none, HeytingCertificate.valid, AnnotatedLJChecker.valid, ht]
      · simp only [Option.map_some, Option.getD_some]
        apply Bool.eq_iff_iff.mpr; rw [optionEq_iff]
        simp only [HeytingCertificate.valid, AnnotatedLJChecker.valid, ht, decide_eq_true_eq]
        rw [Option.map_some, hg, ← List.getElem?_map, hr, List.getElem?_map]
        exact ⟨fun h => Option.map_injective typedRep_injective h, congrArg (Option.map typedRep)⟩

/-- `validHeytingProof` rejects any malformed target sentence code with `false`. -/
@[simp] theorem validHeytingProof_malformed_goal {goalCode q : Nat}
    (h : ofNat (ξ := Empty) 0 goalCode = none) :
    validHeytingProof goalCode q = false := by
  rw [validHeytingProof_eq, h]

/-- `validHeytingProof` rejects any malformed certificate code with `false`. -/
@[simp] theorem validHeytingProof_malformed_cert {goalCode q : Nat}
    (h : decodeHeytingCertificate q = none) :
    validHeytingProof goalCode q = false := by
  rw [validHeytingProof_eq, h]; cases ofNat (ξ := Empty) 0 goalCode <;> rfl

/-- All-raw soundness: any accepted raw `(goalCode, q)` decodes to a genuine `Sentenceᵢ ℒₒᵣ`
together with a valid `HeytingCertificate` proving `StandardRoot.Heyting ⊢ E`. -/
theorem validHeytingProof_sound_raw {goalCode q : Nat}
    (hv : validHeytingProof goalCode q = true) :
    ∃ (E : Sentenceᵢ ℒₒᵣ) (c : HeytingCertificate),
      ofNat (ξ := Empty) 0 goalCode = some E ∧
      decodeHeytingCertificate q = some c ∧ c.valid E = true ∧ Heyting ⊢ E := by
  rw [validHeytingProof_eq] at hv
  cases hE : ofNat (ξ := Empty) 0 goalCode <;>
    cases hc : decodeHeytingCertificate q <;> simp only [hE, hc, reduceCtorEq] at hv
  rename_i E c; exact ⟨E, c, rfl, rfl, hv, c.sound E hv⟩

/-- Soundness of `validHeytingProof` when `goalCode` decodes to `some E`. -/
theorem validHeytingProof_sound_of_decode {goalCode q : Nat} {E : Sentenceᵢ ℒₒᵣ}
    (hE : ofNat (ξ := Empty) 0 goalCode = some E)
    (hv : validHeytingProof goalCode q = true) : Heyting ⊢ E := by
  obtain ⟨_, _, hE', _, _, hp⟩ := validHeytingProof_sound_raw hv
  cases hE.symm.trans hE'; exact hp

/-- Soundness of `validHeytingProof` at canonical code `NumericIntuitionisticSyntax.toNat E`. -/
theorem validHeytingProof_sound {E : Sentenceᵢ ℒₒᵣ} {q : Nat}
    (hv : validHeytingProof (NumericIntuitionisticSyntax.toNat E) q = true) :
    Heyting ⊢ E :=
  validHeytingProof_sound_of_decode (ofNat_toNat E) hv

/-- Certificate code `0` is always rejected by `validHeytingProof`. -/
@[simp] theorem validHeytingProof_zero_rejected (goalCode : Nat) :
    validHeytingProof goalCode 0 = false :=
  validHeytingProof_malformed_cert (by simp [decodeHeytingCertificate, Nat.natToList])

/-! ## 2. Choice-Free List-Context Annotation, `replaceTheoryComp`, and 44-Case Completeness -/

/-- Computable list-representative context encoder (replaces `Multiset.toList`-based `contextCode`). -/
def listContextCode (Γ : List (Propositionᵢ ℒₒᵣ)) : Nat :=
  listCode (Γ.map NumericIntuitionisticSyntax.toNat)

/-- `decodeContext` recovers the multiset of `Γ` from `listContextCode Γ`. -/
@[simp] theorem decodeContext_listContextCode (Γ : List (Propositionᵢ ℒₒᵣ)) :
    decodeContext (listContextCode Γ) = some (Γ : LJ.Sequent ℒₒᵣ) := by
  simp [decodeContext, listContextCode,
    parseList_map _ _ ofNat_toNat]

/-- Choice-free judgment encoder pairing `listContextCode Γ` and `headCode Ξ`. -/
def listJudgmentCode (Γ : List (Propositionᵢ ℒₒᵣ)) (Ξ : LJ.Head ℒₒᵣ) : Nat :=
  listCode [listContextCode Γ, headCode Ξ]

/-- `decodeJudgment` recovers `(↑Γ, Ξ)` from `listJudgmentCode Γ Ξ`. -/
@[simp] theorem decodeJudgment_listJudgmentCode (Γ : List (Propositionᵢ ℒₒᵣ)) (Ξ : LJ.Head ℒₒᵣ) :
    decodeJudgment (listJudgmentCode Γ Ξ) = some ((Γ : LJ.Sequent ℒₒᵣ), Ξ) := by
  simp [decodeJudgment, listJudgmentCode]

/-- Raw node-code builder encoding a claim judgment, rule tag, rule fields, and premise indices. -/
def rawNodeCode (claimCtx : List (Propositionᵢ ℒₒᵣ)) (claimHead : LJ.Head ℒₒᵣ)
    (tag : Nat) (flds refs : List Nat) : Nat :=
  listCode
    [listJudgmentCode claimCtx claimHead,
     node tag flds,
     listCode refs]

private theorem parseList_cons_eq {α} {f : Nat → Option α} {a : Nat} {xs : List Nat} {ys : List α}
    (h : parseList f (a :: xs) = some ys) : ∃ b bs, f a = some b ∧ parseList f xs = some bs ∧ ys = b :: bs := by
  cases hfa : f a <;> cases hfx : parseList f xs <;>
    simp only [parseList, hfa, hfx, Option.bind_none, Option.bind_some, Option.pure_def,
      Bind.bind, Pure.pure, Option.some.injEq, reduceCtorEq] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

private theorem parseList_snoc {α} (f : Nat → Option α) (xs : List Nat) (x : Nat)
    {ys : List α} {y : α} (hxs : parseList f xs = some ys) (hx : f x = some y) :
    parseList f (xs ++ [x]) = some (ys ++ [y]) := by
  induction xs generalizing ys with
  | nil => cases hxs; simp only [List.nil_append, parseList, hx, Option.bind_some, Option.pure_def, Bind.bind, Pure.pure]
  | cons a xs ih =>
    obtain ⟨b, bs, hfa, hfx, rfl⟩ := parseList_cons_eq hxs
    simp only [List.cons_append, parseList, hfa, ih hfx, Option.bind_some, Option.pure_def, Bind.bind, Pure.pure]

private theorem parseList_length {α} {f : Nat → Option α}
    {xs : List Nat} {ys : List α} (h : parseList f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih => obtain ⟨_, _, _, hfx, rfl⟩ := parseList_cons_eq h; exact congrArg Nat.succ (ih hfx)

private theorem parseList_append_inv {α} {f : Nat → Option α}
    {xs₁ xs₂ : List Nat} {ys₁ ys : List α}
    (h₁ : parseList f xs₁ = some ys₁) (h : parseList f (xs₁ ++ xs₂) = some ys) :
    ∃ ys₂, ys = ys₁ ++ ys₂ := by
  induction xs₁ generalizing ys₁ ys with
  | nil => cases h₁; exact ⟨ys, rfl⟩
  | cons a xs₁ ih =>
    obtain ⟨b, bs₁, hfa, hfx₁, rfl⟩ := parseList_cons_eq h₁
    obtain ⟨b', bs, hfa', hfx, rfl⟩ := parseList_cons_eq h
    cases hfa.symm.trans hfa'
    obtain ⟨ys₂, rfl⟩ := ih hfx₁ hfx; exact ⟨ys₂, rfl⟩

private theorem checkFrom_append (ns₁ ns₂ : List (Node ℒₒᵣ)) (known : List (Judgment ℒₒᵣ)) :
    checkFrom (ns₁ ++ ns₂) known = (checkFrom ns₁ known).bind (checkFrom ns₂) := by
  induction ns₁ generalizing known with
  | nil => rfl
  | cons n ns₁ ih => simp only [List.cons_append, checkFrom]; split <;> [exact ih _; rfl]

private theorem checkFrom_length {ns : List (Node ℒₒᵣ)} {known ks : List (Judgment ℒₒᵣ)}
    (h : checkFrom ns known = some ks) : ks.length = known.length + ns.length := by
  induction ns generalizing known with
  | nil => cases h; exact (Nat.add_zero _).symm
  | cons n ns ih =>
    simp only [checkFrom] at h; split at h
    · rw [ih h, List.length_append, List.length_singleton, List.length_cons, Nat.add_assoc, Nat.add_comm 1]
    · cases h

private theorem checkFrom_prefix {ns : List (Node ℒₒᵣ)} {known ks : List (Judgment ℒₒᵣ)}
    (h : checkFrom ns known = some ks) {i : Nat} {j : Judgment ℒₒᵣ} (hi : known[i]? = some j) :
    ks[i]? = some j := by
  induction ns generalizing known with
  | nil => cases h; exact hi
  | cons n ns ih =>
    simp only [checkFrom] at h; split at h
    · exact ih h (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1])
    · cases h

/-- Computable topological annotator across all 18 `LJ.Derivation` rules emitting raw node codes
directly via `LJ.Derivation.traversal` list contexts (zero `Multiset.toList` or `Classical.choice`). -/
def annotateFrom : {Γ : LJ.Sequent ℒₒᵣ} → {Ξ : LJ.Head ℒₒᵣ} →
    List Nat → (Γ ⊢ᴸᴶ¹ Ξ) → List Nat × Nat
  | _, _, acc, .identity R v =>
      let φ : Propositionᵢ ℒₒᵣ := .rel R v
      (acc ++ [rawNodeCode [φ] (some φ) 0 [toNat φ] []], acc.length)
  | _, Ξ, acc, .cut (φ := φ) d₁ d₂ =>
      let s₁ := annotateFrom acc d₁
      let s₂ := annotateFrom s₁.1 d₂
      let lΓ := d₁.traversal.toList; let lΔ := d₂.traversal.remove.toList
      (s₂.1 ++ [rawNodeCode (lΓ ++ lΔ) Ξ 1
        [listContextCode lΓ, listContextCode lΔ, toNat φ, headCode Ξ] [s₁.2, s₂.2]], s₂.1.length)
  | _, Ξ, acc, .contraction (φ := φ) d₁ =>
      let s₁ := annotateFrom acc d₁
      let lΓ := (LJ.Derivation.contraction d₁).traversal.remove.toList
      (s₁.1 ++ [rawNodeCode (lΓ ++ [φ]) Ξ 2 [listContextCode lΓ, toNat φ, headCode Ξ] [s₁.2]], s₁.1.length)
  | _, Ξ, acc, .weakening (φ := φ) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.toList
      (s₁.1 ++ [rawNodeCode (lΓ ++ [φ]) Ξ 3 [listContextCode lΓ, toNat φ, headCode Ξ] [s₁.2]], s₁.1.length)
  | _, _, acc, .weakeningRight (φ := φ) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.toList
      (s₁.1 ++ [rawNodeCode lΓ (some φ) 4 [listContextCode lΓ, toNat φ] [s₁.2]], s₁.1.length)
  | _, _, acc, .verum => (acc ++ [rawNodeCode [] (some ⊤) 5 [] []], acc.length)
  | _, _, acc, .falsum => (acc ++ [rawNodeCode [⊥] none 6 [] []], acc.length)
  | _, _, acc, .positiveImply (φ := φ) (ψ := ψ) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.remove.toList
      (s₁.1 ++ [rawNodeCode lΓ (some (φ 🡒 ψ)) 7 [listContextCode lΓ, toNat φ, toNat ψ] [s₁.2]], s₁.1.length)
  | _, Ξ, acc, .negativeImply (φ := φ) (ψ := ψ) d₁ d₂ =>
      let s₁ := annotateFrom acc d₁
      let s₂ := annotateFrom s₁.1 d₂
      let lΓ := d₁.traversal.toList; let lΔ := d₂.traversal.remove.toList
      (s₂.1 ++ [rawNodeCode (lΓ ++ lΔ ++ [φ 🡒 ψ]) Ξ 8
        [listContextCode lΓ, listContextCode lΔ, toNat φ, toNat ψ, headCode Ξ] [s₁.2, s₂.2]], s₂.1.length)
  | _, _, acc, .positiveAnd (φ := φ) (ψ := ψ) d₁ d₂ =>
      let s₁ := annotateFrom acc d₁
      let s₂ := annotateFrom s₁.1 d₂
      let lΓ := d₁.traversal.toList
      (s₂.1 ++ [rawNodeCode lΓ (some (φ ⋏ ψ)) 9 [listContextCode lΓ, toNat φ, toNat ψ] [s₁.2, s₂.2]], s₂.1.length)
  | _, Ξ, acc, .negativeAnd (φ := φ) (ψ := ψ) d₁ =>
      let s₁ := annotateFrom acc d₁
      let lΓ := (LJ.Derivation.negativeAnd d₁).traversal.remove.toList
      (s₁.1 ++ [rawNodeCode (lΓ ++ [φ ⋏ ψ]) Ξ 10
        [listContextCode lΓ, toNat φ, toNat ψ, headCode Ξ] [s₁.2]], s₁.1.length)
  | _, _, acc, .positiveOrLeft (φ := φ) (ψ := ψ) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.toList
      (s₁.1 ++ [rawNodeCode lΓ (some (φ ⋎ ψ)) 11 [listContextCode lΓ, toNat φ, toNat ψ] [s₁.2]], s₁.1.length)
  | _, _, acc, .positiveOrRight (φ := φ) (ψ := ψ) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.toList
      (s₁.1 ++ [rawNodeCode lΓ (some (φ ⋎ ψ)) 12 [listContextCode lΓ, toNat φ, toNat ψ] [s₁.2]], s₁.1.length)
  | _, Ξ, acc, .negativeOr (φ := φ) (ψ := ψ) d₁ d₂ =>
      let s₁ := annotateFrom acc d₁
      let s₂ := annotateFrom s₁.1 d₂
      let lΓ := d₁.traversal.remove.toList
      (s₂.1 ++ [rawNodeCode (lΓ ++ [φ ⋎ ψ]) Ξ 13
        [listContextCode lΓ, toNat φ, toNat ψ, headCode Ξ] [s₁.2, s₂.2]], s₂.1.length)
  | _, _, acc, .positiveForall (φ := φ) d₁ =>
      let s₁ := annotateFrom acc d₁
      let lΓ := (LJ.Derivation.positiveForall d₁).traversal.toList
      (s₁.1 ++ [rawNodeCode lΓ (some (∀¹ φ)) 14 [listContextCode lΓ, toNat φ] [s₁.2]], s₁.1.length)
  | _, Ξ, acc, .negativeForall (φ := φ) (t := t) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.remove.toList
      (s₁.1 ++ [rawNodeCode (lΓ ++ [∀¹ φ]) Ξ 15
        [listContextCode lΓ, toNat φ, encode t, headCode Ξ] [s₁.2]], s₁.1.length)
  | _, _, acc, .positiveExists (φ := φ) (t := t) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.toList
      (s₁.1 ++ [rawNodeCode lΓ (some (∃¹ φ)) 16 [listContextCode lΓ, toNat φ, encode t] [s₁.2]], s₁.1.length)
  | _, Ξ, acc, .negativeExists (φ := φ) d₁ =>
      let s₁ := annotateFrom acc d₁
      let lΓ := (LJ.Derivation.negativeExists d₁).traversal.remove.toList
      (s₁.1 ++ [rawNodeCode (lΓ ++ [∃¹ φ]) Ξ 17 [listContextCode lΓ, toNat φ, headCode Ξ] [s₁.2]], s₁.1.length)

private def AnnotateRawSpec (acc : List Nat) (res : List Nat × Nat) (j : Judgment ℒₒᵣ) : Prop :=
  ∀ ns ks, parseList decodeNode acc = some ns →
    checkFrom ns [] = some ks →
    ∃ ext ns' ks', res.1 = acc ++ ext ∧
      parseList decodeNode res.1 = some ns' ∧
      checkFrom ns' [] = some ks' ∧
      ks'[res.2]? = some j

private theorem node_ite_zero {α : Type*} (tag : Nat) (flds : List Nat) (a b : α) :
    (if node tag flds = 0 then a else b) = b :=
  ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero _ h).elim

private theorem node_tag (tag : Nat) (flds : List Nat) :
    (node tag flds - 1).unpair.1 = tag := by
  simp [node]

private theorem node_fields (tag : Nat) (flds : List Nat) :
    fields (node tag flds - 1) = flds := by
  simp [node, fields]

private theorem decodeNode_rawNodeCode (claimCtx : List (Propositionᵢ ℒₒᵣ)) (claimHead : LJ.Head ℒₒᵣ)
    (tag : Nat) (flds refs : List Nat) (r : Rule ℒₒᵣ)
    (hr : decodeRule (node tag flds) = some r)
    (hc : ((claimCtx : LJ.Sequent ℒₒᵣ), claimHead) = r.conclusion) :
    decodeNode (rawNodeCode claimCtx claimHead tag flds refs) = some ⟨r.conclusion, r, refs⟩ := by
  simp [rawNodeCode, decodeNode, hr, hc]

private theorem append_raw_node {rawNs : List Nat} {ns : List (Node ℒₒᵣ)}
    {ks : List (Judgment ℒₒᵣ)} (hparse : parseList decodeNode rawNs = some ns)
    (hks : checkFrom ns ([] : List (Judgment ℒₒᵣ)) = some ks)
    (c : Nat) (r : Rule ℒₒᵣ) (refs : List Nat)
    (hd : decodeNode c = some ⟨r.conclusion, r, refs⟩)
    (hrefs : refs.map (fun i => ks[i]?) = r.premises.map some) :
    parseList decodeNode (rawNs ++ [c]) = some (ns ++ [⟨r.conclusion, r, refs⟩]) ∧
    checkFrom (ns ++ [⟨r.conclusion, r, refs⟩]) ([] : List (Judgment ℒₒᵣ)) =
      some (ks ++ [r.conclusion]) ∧
    getElem? (ks ++ [r.conclusion]) rawNs.length = some r.conclusion := by
  have hlen : ks.length = rawNs.length := by
    simpa [parseList_length hparse] using checkFrom_length hks
  have hv : validNode ks ⟨r.conclusion, r, refs⟩ = true := by
    simp [validNode, hrefs]
  refine ⟨parseList_snoc decodeNode rawNs c hparse hd, ?_, by rw [← hlen]; simp⟩
  rw [checkFrom_append, hks]; simp [checkFrom, hv]

private theorem dec_trav {Γ : LJ.Sequent ℒₒᵣ} (t : Multiset.Traversal Γ) :
    decodeContext (listContextCode t.toList) = some Γ := by
  rw [decodeContext_listContextCode, t.coe_toList]

private theorem emitRaw0_spec {acc : List Nat} {c : Nat} (r : Rule ℒₒᵣ) {j : Judgment ℒₒᵣ}
    (hd : decodeNode c = some ⟨r.conclusion, r, []⟩) (hp : r.premises = []) (hc : r.conclusion = j) :
    AnnotateRawSpec acc (acc ++ [c], acc.length) j := fun ns ks hparse hks => by
  obtain ⟨hp', hchk, hget⟩ := append_raw_node hparse hks c r [] hd (by rw [hp]; rfl)
  exact ⟨[c], _, _, rfl, hp', hchk, hc ▸ hget⟩

private theorem emitRaw1_spec {acc : List Nat} {s₁ : List Nat × Nat} {c : Nat} (r : Rule ℒₒᵣ)
    {j₁ j : Judgment ℒₒᵣ} (ih₁ : AnnotateRawSpec acc s₁ j₁)
    (hd : decodeNode c = some ⟨r.conclusion, r, [s₁.2]⟩)
    (hp : r.premises = [j₁]) (hc : r.conclusion = j) :
    AnnotateRawSpec acc (s₁.1 ++ [c], s₁.1.length) j := fun ns ks hparse hks => by
  obtain ⟨ext₁, ns₁, ks₁, he₁, hp₁, hks₁, hg₁⟩ := ih₁ ns ks hparse hks
  obtain ⟨hp', hchk, hget⟩ := append_raw_node hp₁ hks₁ c r [s₁.2] hd
    (by simp only [hp, List.map_cons, List.map_nil, hg₁])
  exact ⟨ext₁ ++ [c], _, _, by dsimp only; rw [he₁, List.append_assoc], hp', hchk, hc ▸ hget⟩

private theorem emitRaw2_spec {acc : List Nat} {s₁ s₂ : List Nat × Nat} {c : Nat} (r : Rule ℒₒᵣ)
    {j₁ j₂ j : Judgment ℒₒᵣ} (ih₁ : AnnotateRawSpec acc s₁ j₁) (ih₂ : AnnotateRawSpec s₁.1 s₂ j₂)
    (hd : decodeNode c = some ⟨r.conclusion, r, [s₁.2, s₂.2]⟩)
    (hp : r.premises = [j₁, j₂]) (hc : r.conclusion = j) :
    AnnotateRawSpec acc (s₂.1 ++ [c], s₂.1.length) j := fun ns ks hparse hks => by
  obtain ⟨ext₁, ns₁, ks₁, he₁, hp₁, hks₁, hg₁⟩ := ih₁ ns ks hparse hks
  obtain ⟨ext₂, ns₂, ks₂, he₂, hp₂, hks₂, hg₂⟩ := ih₂ ns₁ ks₁ hp₁ hks₁
  obtain ⟨nsExt, rfl⟩ := parseList_append_inv hp₁ (he₂ ▸ hp₂)
  have htail : checkFrom nsExt ks₁ = some ks₂ := by
    rw [checkFrom_append, hks₁, Option.bind_some] at hks₂; exact hks₂
  obtain ⟨hp', hchk, hget⟩ := append_raw_node hp₂ hks₂ c r [s₁.2, s₂.2] hd
    (by simp only [hp, List.map_cons, List.map_nil, checkFrom_prefix htail hg₁, hg₂])
  exact ⟨ext₁ ++ ext₂ ++ [c], _, _, by dsimp only; rw [he₂, he₁, List.append_assoc acc, List.append_assoc acc],
    hp', hchk, hc ▸ hget⟩

local macro "er_fin" : tactic =>
  `(tactic| (
    · apply decodeNode_rawNodeCode
      · delta decodeRule; rw [node_ite_zero, node_tag, node_fields]; (conv_lhs => whnf)
        try simp only [dec_trav, ofNat_toNat, decodeHead_code, encodek,
          Option.bind_some, Option.pure_def, Bind.bind, Pure.pure]
      · simp only [Rule.conclusion, ← Multiset.coe_add, Multiset.coe_nil, Multiset.coe_singleton,
          Multiset.Traversal.coe_toList, Multiset.atom_eq_singleton, add_assoc]
    all_goals first | rfl | simp only [Rule.premises, Rule.conclusion, Multiset.atom_eq_singleton,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]))
local macro "er0" r:term:max : tactic => `(tactic| (refine emitRaw0_spec $r ?_ ?_ ?_; er_fin))
local macro "er1" r:term:max h:term:max : tactic => `(tactic| (refine emitRaw1_spec $r $h ?_ ?_ ?_; er_fin))
local macro "er2" r:term:max h1:term:max h2:term:max : tactic => `(tactic| (refine emitRaw2_spec $r $h1 $h2 ?_ ?_ ?_; er_fin))

/-- Soundness and well-formedness specification for the 18-rule choice-free annotator `annotateFrom`. -/
theorem annotateFrom_spec {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ}
    (d : Γ ⊢ᴸᴶ¹ Ξ) (acc : List Nat) :
    AnnotateRawSpec acc (annotateFrom acc d) (Γ, Ξ) := by
  induction d generalizing acc with
  | identity R v => er0 (.identity (.rel R v))
  | @cut φ Γ Δ Ξ _ _ ih₁ ih₂ => er2 (.cut Γ Δ φ Ξ) (ih₁ acc) (ih₂ _)
  | @contraction Γ Ξ φ _ ih₁ => er1 (.contraction Γ φ Ξ) (ih₁ acc)
  | @weakening Γ Ξ φ _ ih₁ => er1 (.weakening Γ φ Ξ) (ih₁ acc)
  | @weakeningRight Γ φ _ ih₁ => er1 (.weakeningRight Γ φ) (ih₁ acc)
  | verum => er0 .verum
  | falsum => er0 .falsum
  | @positiveImply Γ φ ψ _ ih₁ => er1 (.positiveImply Γ φ ψ) (ih₁ acc)
  | @negativeImply Γ Δ Ξ φ ψ _ _ ih₁ ih₂ => er2 (.negativeImply Γ Δ φ ψ Ξ) (ih₁ acc) (ih₂ _)
  | @positiveAnd Γ φ ψ _ _ ih₁ ih₂ => er2 (.positiveAnd Γ φ ψ) (ih₁ acc) (ih₂ _)
  | @negativeAnd Γ Ξ φ ψ _ ih₁ => er1 (.negativeAnd Γ φ ψ Ξ) (ih₁ acc)
  | @positiveOrLeft Γ φ ψ _ ih₁ => er1 (.positiveOrLeft Γ φ ψ) (ih₁ acc)
  | @positiveOrRight Γ φ ψ _ ih₁ => er1 (.positiveOrRight Γ φ ψ) (ih₁ acc)
  | @negativeOr Γ Ξ φ ψ _ _ ih₁ ih₂ => er2 (.negativeOr Γ φ ψ Ξ) (ih₁ acc) (ih₂ _)
  | @positiveForall Γ φ _ ih₁ => er1 (.positiveForall Γ φ) (ih₁ acc)
  | @negativeForall Γ Ξ φ t _ ih₁ => er1 (.negativeForall Γ φ t Ξ) (ih₁ acc)
  | @positiveExists Γ φ t _ ih₁ => er1 (.positiveExists Γ φ t) (ih₁ acc)
  | @negativeExists Γ Ξ φ _ ih₁ => er1 (.negativeExists Γ φ Ξ) (ih₁ acc)

/-- Peel outer `∀¹` (`node 5 [_]`) constructors from an encoded intuitionistic formula. -/
def peelForallCode : Nat → Nat × Nat
  | 0 => (0, 0)
  | d + 1 =>
    if d.unpair.1 == 5 && (fields d).length == 1 then
      let p := peelForallCode (arg d 0)
      (p.1 + 1, p.2)
    else (0, d + 1)
termination_by e => e
decreasing_by exact Nat.lt_succ_of_le (arg_le d 0)

private theorem peelForallCode_closeCode {m : Nat} (hm : peelForallCode m = (0, m)) (n : Nat) :
    peelForallCode (closeCode n m) = (n, m) := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [show closeCode (n + 1) m = node 5 [closeCode n m] from
      Function.iterate_succ_apply' (fun a => node 5 [a]) n m]
    simp only [node, peelForallCode, Nat.unpair_pair, beq_self_eq_true, fields,
      natToList_listCode, List.length_cons, List.length_nil, Bool.and_self, ↓reduceIte,
      arg, List.getD_cons_zero, ih]

private def extractIndBodyCode (m : Nat) : Nat :=
  arg
    (arg (arg (m - 1) 1 - 1) 1 - 1) 0

private theorem peelForallCode_inductionCode {n : Nat} (body : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    peelForallCode (NumericIntuitionisticSyntax.toNat (∀¹* boundedSuccInd body)) =
      (n, inductionBodyCode n (NumericIntuitionisticSyntax.toNat body)) := by
  have heq : NumericIntuitionisticSyntax.toNat (∀¹* boundedSuccInd body) =
      closeCode n (inductionBodyCode n (NumericIntuitionisticSyntax.toNat body)) :=
    (inductionCode_encode body).symm
  rw [heq]
  apply peelForallCode_closeCode
  simp [inductionBodyCode, node, peelForallCode]

private theorem extractIndBodyCode_inductionBodyCode (n e : Nat) :
    extractIndBodyCode (inductionBodyCode n e) = e := by
  simp [extractIndBodyCode, inductionBodyCode, node,
    arg, fields]

/-- Computable 26-base + parameterized-induction tag extractor for `StandardRoot.Heyting`. -/
def findHeytingAxiomTag (E : Sentenceᵢ ℒₒᵣ) : Option AxiomTag :=
  match baseTags.find?
      (fun b => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base b)) ==
        NumericIntuitionisticSyntax.toNat E) with
  | some b => some (.base b)
  | none =>
    let p := peelForallCode (NumericIntuitionisticSyntax.toNat E)
    let e := extractIndBodyCode p.2
    match ofNat (ξ := Empty) (p.1 + 1) e with
    | some body =>
      if NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.induction p.1 body)) ==
          NumericIntuitionisticSyntax.toNat E then
        some (.induction p.1 body)
      else none
    | none => none

/-- Soundness of `findHeytingAxiomTag`: any returned `AxiomTag` denotes the target sentence `E`. -/
theorem findHeytingAxiomTag_sound {E : Sentenceᵢ ℒₒᵣ} {tag : AxiomTag}
    (h : findHeytingAxiomTag E = some tag) : tag.formula = E := by
  unfold findHeytingAxiomTag at h
  cases hf : baseTags.find? (fun b => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base b)) ==
      NumericIntuitionisticSyntax.toNat E) with
  | some b =>
    rw [hf] at h; cases h; have hb := List.find?_some hf; exact encode_injective (eq_of_beq hb)
  | none =>
    rw [hf] at h; dsimp only at h
    split at h <;> [skip; cases h]
    split at h <;> [skip; cases h]
    rename_i _ heq; cases h; exact encode_injective (eq_of_beq heq)

private theorem bt {B : ArithmeticSentence} (i : Nat) (h : baseTags[i]?.map BaseTag.formula = some B) :
    ∃ b ∈ baseTags, b.formula = B := by
  cases hg : baseTags[i]? with
  | none => rw [hg] at h; cases h
  | some b => rw [hg, Option.map_some, Option.some.injEq] at h; exact ⟨b, List.mem_of_getElem? hg, h⟩

private theorem exists_baseTag_of_peanoMinus {B : ArithmeticSentence} :
    B ∈ PeanoMinus → ∃ b ∈ baseTags, b.formula = B
  | .equal _ .refl => bt 0 rfl | .equal _ .symm => bt 1 rfl | .equal _ .trans => bt 2 rfl
  | .equal _ (.funcExt f) => by cases f <;> [exact bt 3 rfl; exact bt 4 rfl; exact bt 5 rfl; exact bt 6 rfl]
  | .equal _ (.relExt r) => by cases r <;> [exact bt 7 rfl; exact bt 8 rfl]
  | .addZero => bt 9 rfl | .addAssoc => bt 10 rfl | .addComm => bt 11 rfl
  | .addEqOfLt => bt 12 rfl | .zeroLe => bt 13 rfl | .zeroLtOne => bt 14 rfl
  | .oneLeOfZeroLt => bt 15 rfl | .addLtAdd => bt 16 rfl | .mulZero => bt 17 rfl
  | .mulOne => bt 18 rfl | .mulAssoc => bt 19 rfl | .mulComm => bt 20 rfl
  | .mulLtMul => bt 21 rfl | .distr => bt 22 rfl | .ltIrrefl => bt 23 rfl
  | .ltTrans => bt 24 rfl | .ltTri => bt 25 rfl

/-- Completeness of `findHeytingAxiomTag` across all `PeanoMinus` base axioms and parameterized induction axioms of `StandardRoot.Heyting`. -/
theorem findHeytingAxiomTag_complete {E : Sentenceᵢ ℒₒᵣ} (hE : E ∈ Heyting) :
    ∃ tag : AxiomTag, findHeytingAxiomTag E = some tag ∧ tag.formula = E := by
  cases hf : findHeytingAxiomTag E with
  | some tag => exact ⟨tag, rfl, findHeytingAxiomTag_sound hf⟩
  | none =>
    exfalso; unfold findHeytingAxiomTag at hf
    rcases hE with ⟨B, hB, rfl⟩ | ⟨n, body, rfl⟩
    · obtain ⟨b, hb, hbf⟩ := exists_baseTag_of_peanoMinus hB
      cases hfind : baseTags.find? (fun x => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base x)) ==
          NumericIntuitionisticSyntax.toNat (intuitionisticReading B)) with
      | some _ => rw [hfind] at hf; cases hf
      | none =>
        have hnot := (List.find?_eq_none.mp hfind) b hb
        simp only [AxiomTag.formula, hbf, beq_self_eq_true, not_true_eq_false] at hnot
    · cases hfind : baseTags.find? (fun x => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base x)) ==
          NumericIntuitionisticSyntax.toNat (∀¹* boundedSuccInd body)) with
      | some _ => rw [hfind] at hf; cases hf
      | none =>
        rw [hfind] at hf; dsimp only at hf
        rw [peelForallCode_inductionCode body] at hf; dsimp only at hf
        rw [extractIndBodyCode_inductionBodyCode, ofNat_toNat] at hf
        simp only [AxiomTag.formula, beq_self_eq_true, ↓reduceIte, reduceCtorEq] at hf

/-- Computably recover `A : Sentenceᵢ ℒₒᵣ` from `Rewriting.emb A : Propositionᵢ ℒₒᵣ`. -/
def unembedSentence? (P : Propositionᵢ ℒₒᵣ) : Option (Sentenceᵢ ℒₒᵣ) :=
  ofNat (ξ := Empty) 0 (NumericIntuitionisticSyntax.toNat P)

/-- `unembedSentence?` inverts `Rewriting.emb` on closed intuitionistic sentences. -/
@[simp] theorem unembedSentence?_emb (A : Sentenceᵢ ℒₒᵣ) :
    unembedSentence? (Rewriting.emb A) = some A := by
  have he : NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Propositionᵢ ℒₒᵣ) =
      NumericIntuitionisticSyntax.toNat A := formula_encode_emb A
  simp [unembedSentence?, he]

private theorem filterMap_unembedSentence? {l : List (Propositionᵢ ℒₒᵣ)} {M : Multiset (Sentenceᵢ ℒₒᵣ)}
    (hmem : ∀ P ∈ l, P ∈ M.map Rewriting.emb) :
    (l.filterMap unembedSentence?).map Rewriting.emb = l ∧
    ∀ a ∈ l.filterMap unembedSentence?, a ∈ M := by
  induction l with
  | nil => exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | cons P ps ih =>
    obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.mp (hmem P List.mem_cons_self)
    obtain ⟨hmap, hall⟩ := ih fun Q hQ => hmem Q (List.mem_cons_of_mem _ hQ)
    refine ⟨by simp only [List.filterMap_cons, unembedSentence?_emb, List.map_cons, hmap], fun b hb => ?_⟩
    simp only [List.filterMap_cons, unembedSentence?_emb] at hb
    rcases List.mem_cons.mp hb with rfl | hb' <;> [exact hA; exact hall b hb']

/-- Choice-free computable replacement of `PNP.ReadingTranslation.replaceTheory`, using
`d.derivation.traversal.toList` instead of `Multiset.toList`. -/
def replaceTheoryComp {S T : Theoryᵢ ℒₒᵣ} {p : Sentenceᵢ ℒₒᵣ}
    (axiomProof : ∀ a, a ∈ S → T.Proof a) (d : S.Proof p) : T.Proof p :=
  let l := d.derivation.traversal.toList
  let axs := l.filterMap unembedSentence?
  have hin : ∀ P ∈ l, P ∈ d.axioms.map Rewriting.emb := fun P hP => by
    have hm : P ∈ (l : Multiset (Propositionᵢ ℒₒᵣ)) := hP
    rwa [d.derivation.traversal.coe_toList] at hm
  have hspec := filterMap_unembedSentence? hin
  have hctx : d.axioms.map Rewriting.emb = (axs : Multiset (Sentenceᵢ ℒₒᵣ)).map Rewriting.emb := by
    rw [← d.derivation.traversal.coe_toList]
    simpa only [Multiset.map_coe] using
      (congrArg (fun x : List (Propositionᵢ ℒₒᵣ) => (x : Multiset (Propositionᵢ ℒₒᵣ))) hspec.1).symm
  PNP.ReadingTranslation.replaceAxiomList T axs p (d.derivation.cast hctx rfl)
    (fun a ha => axiomProof a (d.axioms_mem a (hspec.2 a ha)))

private theorem filterMap_findHeytingAxiomTag {axs : List (Sentenceᵢ ℒₒᵣ)}
    (hmem : ∀ A ∈ axs, A ∈ Heyting) :
    (axs.filterMap findHeytingAxiomTag).map AxiomTag.formula = axs := by
  induction axs with
  | nil => rfl
  | cons A as ih =>
    obtain ⟨tag, htag, hform⟩ := findHeytingAxiomTag_complete (hmem A List.mem_cons_self)
    simp only [List.filterMap_cons, htag, List.map_cons, hform, ih fun B hB => hmem B (List.mem_cons_of_mem _ hB)]

/-- Computable encoder mapping any `StandardRoot.Heyting.Proof E` to a validated raw
numerical proof code `q : Nat` (zero `Multiset.toList`, zero `Classical.choice`). -/
def encodeHeytingProof {E : Sentenceᵢ ℒₒᵣ} (d : Heyting.Proof E) : Nat :=
  let axs := d.derivation.traversal.toList.filterMap unembedSentence?
  let tags := axs.filterMap findHeytingAxiomTag
  let s := annotateFrom [] d.derivation
  listCode
    [listCode (tags.map axiomCode),
     listCode s.1,
     s.2]

/-- Every `StandardRoot.Heyting.Proof E` encodes via `encodeHeytingProof` to a code accepted by `validHeytingProof`. -/
theorem validHeytingProof_encodeHeytingProof {E : Sentenceᵢ ℒₒᵣ}
    (d : Heyting.Proof E) :
    validHeytingProof (NumericIntuitionisticSyntax.toNat E) (encodeHeytingProof d) = true := by
  obtain ⟨_, ns, ks, _, hparse, hchk, hget⟩ := annotateFrom_spec d.derivation [] [] [] rfl rfl
  let l := d.derivation.traversal.toList
  let axs := l.filterMap unembedSentence?
  let tags := axs.filterMap findHeytingAxiomTag
  let cert : HeytingCertificate := ⟨tags, ns, (annotateFrom [] d.derivation).2⟩
  have hdec : decodeHeytingCertificate (encodeHeytingProof d) = some cert := by
    simp [encodeHeytingProof, decodeHeytingCertificate, cert, axs, tags, l,
      parseList_map _ _ decodeAxiom_code, hparse]
  rw [validHeytingProof_eq]
  rw [show ofNat (ξ := Empty) 0 (NumericIntuitionisticSyntax.toNat E) =
      some E from ofNat_toNat E, hdec]
  have hin : ∀ P ∈ l, P ∈ d.axioms.map Rewriting.emb := fun P hP => by
    have hm : P ∈ (l : Multiset (Propositionᵢ ℒₒᵣ)) := hP
    rwa [d.derivation.traversal.coe_toList] at hm
  obtain ⟨hmap, hmem⟩ := filterMap_unembedSentence? hin
  have htags : tags.map AxiomTag.formula = axs :=
    filterMap_findHeytingAxiomTag fun A hA => d.axioms_mem A (hmem A hA)
  have hctx : cert.context.map (Rewriting.emb : Sentenceᵢ ℒₒᵣ → Propositionᵢ ℒₒᵣ) =
      d.axioms.map (Rewriting.emb : Sentenceᵢ ℒₒᵣ → Propositionᵢ ℒₒᵣ) := by
    dsimp only [HeytingCertificate.context, cert, axs, l] at htags hmap ⊢
    rw [htags, Multiset.map_coe, hmap]
    exact d.derivation.traversal.coe_toList
  simp only [HeytingCertificate.valid, AnnotatedLJChecker.valid, HeytingCertificate.goal,
    cert, hchk, hctx, decide_eq_true_eq]
  exact hget

/-- Full 44-case completeness & soundness equivalence for `validHeytingProof`. -/
theorem heyting_provable_iff_validHeytingProof (E : Sentenceᵢ ℒₒᵣ) :
    Heyting ⊢ E ↔
      ∃ q : Nat, validHeytingProof (NumericIntuitionisticSyntax.toNat E) q = true :=
  ⟨fun ⟨d⟩ => ⟨encodeHeytingProof d, validHeytingProof_encodeHeytingProof d⟩,
   fun ⟨_, hq⟩ => validHeytingProof_sound hq⟩

/-! ## 3. Direct Computable `Primrec` Syntax/Proof Wrappers and `ProofCoding` Instantiation -/

/-- Primitive-recursive code of the numeral term `(↑n : SyntacticTerm ℒₒᵣ)`. -/
def numeralTermCode (n : Nat) : Nat :=
  evalAST numeralCodeAST n

/-- `numeralTermCode` is primitive recursive. -/
@[primrec] theorem numeralTermCode_primrec : Primrec numeralTermCode :=
  evalAST_primrec numeralCodeAST

/-- `numeralTermCode n` equals `Encodable.encode (↑n : SyntacticTerm ℒₒᵣ)`. -/
theorem numeralTermCode_eq_encode (n : Nat) :
    numeralTermCode n = encode ((↑n : SyntacticTerm ℒₒᵣ)) := by
  rw [numeralTermCode, evalAST_numeralCodeAST,
    ← FFL.FirstOrder.Semiterm.quote_eq_encode_standard ((↑n : SyntacticTerm ℒₒᵣ))]
  simp [FFL.FirstOrder.Semiterm.quote_def, Bootstrapping.Arithmetic.typedNumeral]

/-- Validating primitive-recursive numeral substitution on intuitionistic 1-variable matrices:
returns `0` on malformed codes (`ofNat 1 a = none`) and `toNat (A/[↑n])` on valid codes. -/
def substNumeralHeytingNat (a n : Nat) : Nat :=
  let z := normalized (ζ := Empty) 1 a
  if z = 0 then 0 else substCode [numeralTermCode n] (z - 1)

/-- `substNumeralHeytingNat` is primitive recursive in `(a, n)`. -/
@[primrec] theorem substNumeralHeytingNat_primrec : Primrec₂ substNumeralHeytingNat := by
  have hz : Primrec fun p : Nat × Nat => normalized (ζ := Empty) 1 p.1 :=
    (primrec_normalized (ζ := Empty)).comp (Primrec.const 1) fst
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0)
    (substCode_primrec.comp (pr_sing (numeralTermCode_primrec.comp snd))
      (nat_sub.comp hz (Primrec.const 1)))

/-- `substNumeralHeytingNat` returns `0` on malformed 1-variable formula codes. -/
@[simp] theorem substNumeralHeytingNat_malformed {a n : Nat}
    (ha : ofNat (ξ := Empty) 1 a = none) : substNumeralHeytingNat a n = 0 := by
  simp [substNumeralHeytingNat, normalized, ha]

/-- On any code decoding to `some A`, `substNumeralHeytingNat a n` returns `toNat (A/[↑n])`. -/
theorem substNumeralHeytingNat_of_decode {a n : Nat} {A : Semisentenceᵢ ℒₒᵣ 1}
    (ha : ofNat (ξ := Empty) 1 a = some A) :
    substNumeralHeytingNat a n = NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  have hz : normalized (ζ := Empty) 1 a = NumericIntuitionisticSyntax.toNat A + 1 := by
    simp only [normalized, ha, encode_some]; rfl
  rw [substNumeralHeytingNat, hz]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, numeralTermCode_eq_encode]
  have hs := substCode_encode ![(↑n : SyntacticTerm ℒₒᵣ)] (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)
  have hrw : (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)/[(↑n : SyntacticTerm ℒₒᵣ)] =
      Rewriting.emb (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
    simpa using (Rewriting.emb_subst_eq_subst_coe₁ A (↑n : ClosedTerm ℒₒᵣ)).symm
  rw [hrw, formula_encode_emb, formula_encode_emb] at hs
  simpa [List.ofFn_succ, List.ofFn_zero] using hs

/-- `substNumeralHeytingNat (toNat A) n = toNat (A/[↑n])`. -/
@[simp] theorem substNumeralHeytingNat_toNat (A : Semisentenceᵢ ℒₒᵣ 1) (n : Nat) :
    substNumeralHeytingNat (NumericIntuitionisticSyntax.toNat A) n =
      NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)]) :=
  substNumeralHeytingNat_of_decode (ofNat_toNat A)

/-- Validating primitive-recursive universal closure on `Semisentenceᵢ ℒₒᵣ k` codes (`0` if malformed). -/
def closeHeytingNat (k a : Nat) : Nat :=
  let z := normalized (ζ := Empty) k a
  if z = 0 then 0 else closeCode k (z - 1)

/-- `closeHeytingNat` is primitive recursive in `(k, a)`. -/
@[primrec] theorem closeHeytingNat_primrec : Primrec₂ closeHeytingNat := by
  have hz : Primrec₂ (normalized (ζ := Empty)) :=
    primrec_normalized (ζ := Empty)
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0)
    (closeCode_primrec.comp fst (nat_sub.comp hz (Primrec.const 1)))

/-- `closeHeytingNat k (toNat A) = toNat (∀¹* A)` on `k`-variable intuitionistic semisentences. -/
@[simp] theorem closeHeytingNat_toNat {k : Nat} (A : Semisentenceᵢ ℒₒᵣ k) :
    closeHeytingNat k (NumericIntuitionisticSyntax.toNat A) =
      NumericIntuitionisticSyntax.toNat (∀¹* A) := by
  simpa [closeHeytingNat, normalized] using closeCode_encode A

/-- Validating primitive-recursive universal closure on classical `ArithmeticSemisentence k` codes. -/
def closePeanoNat (k φ : Nat) : Nat :=
  let z := classicalEntry (ζ := Empty) k φ
  if z = 0 then 0 else evalAST qqAllsAST (Nat.pair (z - 1) k)

/-- `closePeanoNat` is primitive recursive in `(k, a)`. -/
@[primrec] theorem closePeanoNat_primrec : Primrec₂ closePeanoNat := by
  have hz := primrec_classicalEntry (ζ := Empty)
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0)
    ((evalAST_primrec qqAllsAST).comp (Primrec₂.natPair.comp (nat_sub.comp hz (Primrec.const 1)) fst))

/-- `closePeanoNat k (encode A) = encode (∀¹* A)` on `k`-variable classical arithmetic semisentences. -/
theorem closePeanoNat_encode {k : Nat} (A : ArithmeticSemisentence k) :
    closePeanoNat k (encode A) = encode (∀¹* A) := by
  have hshift (p r : Nat) : (qqAlls (^∀ p) r : Nat) = ^∀ (qqAlls p r : Nat) := by
    induction r with
    | zero => simp
    | succ r ihr => simp [qqAlls_succ, ihr]
  have hall : ∀ {m : Nat} (B : ArithmeticSemisentence m), (qqAlls (encode B) m : Nat) = encode (∀¹* B) := by
    intro m; induction m with
    | zero => intro B; simp
    | succ m ih =>
      intro B; rw [allClosure_succ, ← ih (∀¹ B)]
      have h1 : encode (∀¹ B) = (^∀ (encode B) : Nat) := by
        simp [Semiformula.encode_all, ← Semiformula.encode_eq_toNat, qqAll, nat_pair_eq]
      rw [h1, hshift]; exact qqAlls_succ (encode B) m
  simp [closePeanoNat, classicalEntry, evalAST_qqAllsAST, hall A]

/-- Validating primitive-recursive negative translation `A ↦ Aᴺ` (`0` on malformed codes,
`toNat Aᴺ + 1` on valid classical sentence codes). -/
def negTranslateNat (φ : Nat) : Nat :=
  translateParsed (ζ := Empty) true 0 φ

/-- `negTranslateNat` is primitive recursive. -/
@[primrec] theorem negTranslateNat_primrec : Primrec negTranslateNat :=
  (primrec_translateParsed (ζ := Empty)).comp
    ((Primrec.const true).pair ((Primrec.const 0).pair Primrec.id))

/-- Exact characterization of `negTranslateNat φ` via `Option.map Semiformula.doubleNegation`. -/
theorem negTranslateNat_eq (φ : Nat) :
    negTranslateNat φ =
      encode ((decode φ : Option ArithmeticSentence).map
        (Semiformula.doubleNegation : ArithmeticSentence → Sentenceᵢ ℒₒᵣ)) := by
  have htr : translated (ξ := Empty) (n := 0) true =
      (Semiformula.doubleNegation : ArithmeticSentence → Sentenceᵢ ℒₒᵣ) := rfl
  simpa [negTranslateNat, htr] using
    translateParsed_eq (ζ := Empty) (n := 0) true φ

/-- Validating primitive-recursive faithful reading `A ↦ intuitionisticReading A` (`0` if malformed,
`toNat (intuitionisticReading A) + 1` if valid). -/
def faithfulReadNat (φ : Nat) : Nat :=
  translateParsed (ζ := Empty) false 0 φ

/-- `faithfulReadNat` is primitive recursive. -/
@[primrec] theorem faithfulReadNat_primrec : Primrec faithfulReadNat :=
  (primrec_translateParsed (ζ := Empty)).comp
    ((Primrec.const false).pair ((Primrec.const 0).pair Primrec.id))

/-- Exact characterization of `faithfulReadNat φ` via `Option.map intuitionisticReading`. -/
theorem faithfulReadNat_eq (φ : Nat) :
    faithfulReadNat φ =
      encode ((decode φ : Option ArithmeticSentence).map intuitionisticReading) := by
  have htr : translated (ξ := Empty) (n := 0) false =
      (intuitionisticReading : ArithmeticSentence → Sentenceᵢ ℒₒᵣ) := rfl
  simpa [faithfulReadNat, htr] using
    translateParsed_eq (ζ := Empty) (n := 0) false φ

/-- Primitive-recursive code-level HA-to-PA `classicalReading` on canonical `Semiformulaᵢ` codes. -/
def classicalReadCode : Nat → Nat
  | 0 => 0
  | d + 1 =>
    if d.unpair.1 = 0 then Nat.pair 3 0 + 1
    else if d.unpair.1 = 1 then
      Nat.pair 0 (Nat.pair 2 (Nat.pair (arg d 0)
        (listCode
          [arg d 1, arg d 2]))) + 1
    else if d.unpair.1 = 2 then
      Nat.pair 4 (Nat.pair (classicalReadCode (arg d 0))
        (classicalReadCode (arg d 1))) + 1
    else if d.unpair.1 = 3 then
      Nat.pair 5 (Nat.pair (classicalReadCode (arg d 0))
        (classicalReadCode (arg d 1))) + 1
    else if d.unpair.1 = 4 then
      evalAST impCodeAST
        (Nat.pair (classicalReadCode (arg d 0))
          (classicalReadCode (arg d 1)))
    else if d.unpair.1 = 5 then
      Nat.pair 6 (classicalReadCode (arg d 0)) + 1
    else if d.unpair.1 = 6 then
      Nat.pair 7 (classicalReadCode (arg d 0)) + 1
    else 0
termination_by e => e
decreasing_by all_goals exact Nat.lt_succ_of_le (arg_le d _)

private def classicalReadStep (T : List Nat) : Nat :=
  if T.length = 0 then 0 else
    let d := T.length - 1
    let a0 := T.getD (arg d 0) 0
    let a1 := T.getD (arg d 1) 0
    if d.unpair.1 = 0 then Nat.pair 3 0 + 1
    else if d.unpair.1 = 1 then
      Nat.pair 0 (Nat.pair 2 (Nat.pair (arg d 0)
        (listCode
          [arg d 1, arg d 2]))) + 1
    else if d.unpair.1 = 2 then Nat.pair 4 (Nat.pair a0 a1) + 1
    else if d.unpair.1 = 3 then Nat.pair 5 (Nat.pair a0 a1) + 1
    else if d.unpair.1 = 4 then evalAST impCodeAST (Nat.pair a0 a1)
    else if d.unpair.1 = 5 then Nat.pair 6 a0 + 1
    else if d.unpair.1 = 6 then Nat.pair 7 a0 + 1
    else 0

/-- `classicalReadCode` is primitive recursive. -/
@[primrec] theorem classicalReadCode_primrec : Primrec classicalReadCode := by
  have hd : Primrec fun T : List Nat => T.length - 1 := nat_sub.comp list_length (Primrec.const 1)
  have ht (k : Nat) := Primrec.eq.comp (fst.comp (unpair.comp hd)) (Primrec.const k)
  have harg (k : Nat) := primrec_arg.comp hd (Primrec.const k)
  have ha0 := (list_getD 0).comp Primrec.id (harg 0)
  have hp01 := Primrec₂.natPair.comp ha0 ((list_getD 0).comp Primrec.id (harg 1))
  have hnp (c : Nat) {f : List Nat → Nat} (hf : Primrec f) := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const c) hf)
  have hs : Primrec classicalReadStep :=
    Primrec.ite (Primrec.eq.comp list_length (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (ht 0) (Primrec.const (Nat.pair 3 0 + 1))
        (Primrec.ite (ht 1) (hnp 0 (Primrec₂.natPair.comp (Primrec.const 2)
            (Primrec₂.natPair.comp (harg 0) (primrec_listCode.comp (pr_cons (harg 1) (pr_sing (harg 2)))))))
          (Primrec.ite (ht 2) (hnp 4 hp01)
            (Primrec.ite (ht 3) (hnp 5 hp01)
              (Primrec.ite (ht 4) ((evalAST_primrec impCodeAST).comp hp01)
                (Primrec.ite (ht 5) (hnp 6 ha0)
                  (Primrec.ite (ht 6) (hnp 7 ha0) (Primrec.const 0))))))))
  have htab : ∀ e, classicalReadStep ((List.range e).map classicalReadCode) = classicalReadCode e := by
    intro e; cases e with
    | zero => simp only [List.range_zero, List.map_nil, classicalReadStep, List.length_nil, ↓reduceIte, classicalReadCode]
    | succ d =>
      have hg (k : Nat) : ((List.range (d + 1)).map classicalReadCode).getD (arg d k) 0 = classicalReadCode (arg d k) := by
        simp only [List.getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le (arg_le d k)),
          Option.map_some, Option.getD_some]
      simp only [classicalReadStep, List.length_map, List.length_range, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hg]
      conv_rhs => unfold classicalReadCode
  exact (Primrec.nat_strong_rec (fun (_ : Unit) e => classicalReadCode e)
    (g := fun _ T => some (classicalReadStep T))
    (option_some.comp (hs.comp snd)) (fun _ e => congrArg some (htab e))).comp (Primrec.const ()) Primrec.id

private theorem cr_node (t : Nat) (l : List Nat) :
    classicalReadCode (node t l) =
      if t = 0 then Nat.pair 3 0 + 1
      else if t = 1 then Nat.pair 0 (Nat.pair 2 (Nat.pair (l.getD 0 0) (listCode [l.getD 1 0, l.getD 2 0]))) + 1
      else if t = 2 then Nat.pair 4 (Nat.pair (classicalReadCode (l.getD 0 0)) (classicalReadCode (l.getD 1 0))) + 1
      else if t = 3 then Nat.pair 5 (Nat.pair (classicalReadCode (l.getD 0 0)) (classicalReadCode (l.getD 1 0))) + 1
      else if t = 4 then evalAST impCodeAST (Nat.pair (classicalReadCode (l.getD 0 0)) (classicalReadCode (l.getD 1 0)))
      else if t = 5 then Nat.pair 6 (classicalReadCode (l.getD 0 0)) + 1
      else if t = 6 then Nat.pair 7 (classicalReadCode (l.getD 0 0)) + 1
      else 0 := by
  conv_lhs => unfold node classicalReadCode
  simp only [Nat.unpair_pair, arg, fields, natToList_listCode]

/-- `classicalReadCode (toNat E)` equals `encode (classicalReading E)` on all intuitionistic semisentences. -/
theorem classicalReadCode_toNat {n : Nat} (E : Semisentenceᵢ ℒₒᵣ n) :
    classicalReadCode (NumericIntuitionisticSyntax.toNat E) = encode (classicalReading E) := by
  induction E using Semiformulaᵢ.rec' with
  | hFalsum => change classicalReadCode (node 0 []) = _; rw [cr_node]; exact Semiformula.encode_falsum.symm
  | hRel r v =>
      cases r <;>
        (have hvec : listCode [encode (v 0), encode (v 1)] = Matrix.vecToNat (fun i : Fin 2 => encode (v i)) := by
           simpa [List.ofFn_succ, List.ofFn_zero] using NumericTermOperations.listCode_ofFn (fun i : Fin 2 => encode (v i))
         change classicalReadCode (node 1 [_, encode (v 0), encode (v 1)]) = _; rw [cr_node]
         simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, hvec,
           classicalReading, Semiformula.encode_rel]; rfl)
  | hAnd A B ihA ihB =>
      change classicalReadCode (node 2 [_, _]) = _; rw [cr_node]
      simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, ihA, ihB,
        classicalReading, Semiformula.encode_and, ← Semiformula.encode_eq_toNat]
  | hOr A B ihA ihB =>
      change classicalReadCode (node 3 [_, _]) = _; rw [cr_node]
      simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, ihA, ihB,
        classicalReading, Semiformula.encode_or, ← Semiformula.encode_eq_toNat]
  | hImp A B ihA ihB =>
      change classicalReadCode (node 4 [_, _]) = _; rw [cr_node]
      simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, ihA, ihB,
        evalAST_impCodeAST, classicalReading]
      rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat,
        ← Sentence.quote_eq_encode_nat (σ := classicalReading A 🡒 classicalReading B)]
      simp [Sentence.quote_eq]
  | hAll A ih =>
      change classicalReadCode (node 5 [_]) = _; rw [cr_node]
      simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, ih,
        classicalReading, Semiformula.encode_all, ← Semiformula.encode_eq_toNat]
  | hExs A ih =>
      change classicalReadCode (node 6 [_]) = _; rw [cr_node]
      simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, ih,
        classicalReading, Semiformula.encode_ex, ← Semiformula.encode_eq_toNat]

/-- Validating primitive-recursive HA-to-PA formula translation (`0` on malformed codes,
`encode (classicalReading E) + 1` on valid `Sentenceᵢ ℒₒᵣ` codes). -/
def classicalReadNat (ψ : Nat) : Nat :=
  let z := normalized (ζ := Empty) 0 ψ
  if z = 0 then 0 else classicalReadCode (z - 1) + 1

/-- `classicalReadNat` is primitive recursive. -/
@[primrec] theorem classicalReadNat_primrec : Primrec classicalReadNat := by
  have hz : Primrec fun ψ : Nat => normalized (ζ := Empty) 0 ψ :=
    (primrec_normalized (ζ := Empty)).comp (Primrec.const 0) Primrec.id
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (classicalReadCode_primrec.comp (nat_sub.comp hz (Primrec.const 1))))

/-- Exact characterization of `classicalReadNat ψ` via `Option.map classicalReading`. -/
theorem classicalReadNat_eq (ψ : Nat) :
    classicalReadNat ψ =
      encode ((ofNat (ξ := Empty) 0 ψ).map classicalReading) := by
  cases h : ofNat (ξ := Empty) 0 ψ with
  | none => simp [classicalReadNat, normalized, h]
  | some E => simp [classicalReadNat, normalized, h, classicalReadCode_toNat]

/-- Primitive-recursive numerical existential-introduction wrapper on `validHeytingProof` codes:
appends one `Rule.positiveExists` node on valid proof codes of `A/[↑w]`, and returns `0` otherwise. -/
def existsIntroHeytingNat (a w q : Nat) : Nat :=
  if sentenceOk 1 a && validHeytingProof (substNumeralHeytingNat a w) q then
    let l := Nat.natToList q
    let ax := l.getD 0 0
    let ns := Nat.natToList (l.getD 1 0)
    let rIdx := l.getD 2 0
    let ctxCode := listCode (axiomCodes (Nat.natToList ax))
    let bodyCode := normalized (ζ := Empty) 1 a - 1
    let newNode := listCode
      [listCode
         [ctxCode, node 6 [bodyCode] + 1],
       node 16 [ctxCode, bodyCode, numeralTermCode w],
       listCode [rIdx]]
    listCode
      [ax, listCode (ns ++ [newNode]), ns.length]
  else 0

/-- `existsIntroHeytingNat` is primitive recursive in `(a, w, q)`. -/
theorem existsIntroHeytingNat_primrec :
    Primrec fun p : Nat × Nat × Nat => existsIntroHeytingNat p.1 p.2.1 p.2.2 := by
  have hp1 : Primrec fun p : Nat × Nat × Nat => p.1 := fst
  have hp21 : Primrec fun p : Nat × Nat × Nat => p.2.1 := fst.comp snd
  have hp22 : Primrec fun p : Nat × Nat × Nat => p.2.2 := snd.comp snd
  have hcond := Primrec.eq.comp (Primrec.and.comp (primrec_sentenceOk.comp (Primrec.const 1) hp1)
    (validHeytingProof_primrec.comp (substNumeralHeytingNat_primrec.comp hp1 hp21) hp22)) (Primrec.const true)
  have hbody := nat_sub.comp ((primrec_normalized (ζ := Empty)).comp (Primrec.const 1) hp1) (Primrec.const 1)
  have hax := pr_getD hp22 0
  have hns := nat_natToList.comp (pr_getD hp22 1)
  have hctx := primrec_listCode.comp (axiomCodes_primrec.comp (nat_natToList.comp hax))
  have hnew := primrec_listCode.comp (pr_cons
    (primrec_listCode.comp (pr_cons hctx (pr_sing (Primrec.succ.comp (primrec_node.comp (Primrec.const 6) (pr_sing hbody))))))
    (pr_cons (primrec_node.comp (Primrec.const 16) (pr_cons hctx (pr_cons hbody (pr_sing (numeralTermCode_primrec.comp hp21)))))
      (pr_sing (primrec_listCode.comp (pr_sing (pr_getD hp22 2))))))
  exact Primrec.ite hcond (primrec_listCode.comp (pr_cons hax (pr_cons
    (primrec_listCode.comp (list_append.comp hns (pr_sing hnew))) (pr_sing (list_length.comp hns)))))
    (Primrec.const 0)

/-- Soundness of `existsIntroHeytingNat`: turns a valid `Heyting` proof code of `A/[↑w]` into a valid `Heyting` proof code of `∃¹ A`. -/
theorem existsIntroHeytingNat_sound {A : Semisentenceᵢ ℒₒᵣ 1} {w q : Nat}
    (hv : validHeytingProof (NumericIntuitionisticSyntax.toNat (A/[(↑w : ClosedTerm ℒₒᵣ)])) q = true) :
    validHeytingProof (NumericIntuitionisticSyntax.toNat (∃¹ A))
      (existsIntroHeytingNat (NumericIntuitionisticSyntax.toNat A) w q) = true := by
  have hs1 : sentenceOk 1 (NumericIntuitionisticSyntax.toNat A) = true := by rw [sentenceOk_eq, ofNat_toNat]; rfl
  have hvEq := hv; rw [validHeytingProof_eq, ofNat_toNat] at hvEq
  cases hc : decodeHeytingCertificate q with
  | none => rw [hc] at hvEq; cases hvEq
  | some c =>
    rw [hc] at hvEq; dsimp only [HeytingCertificate.valid, AnnotatedLJChecker.valid] at hvEq
    obtain ⟨ax, nsCode, hl, hax, hns⟩ := decoded_heyting_fields hc
    cases hchk : checkFrom c.nodes ([] : List (Judgment ℒₒᵣ)) with
    | none => rw [hchk] at hvEq; cases hvEq
    | some ks =>
      rw [hchk, decide_eq_true_eq] at hvEq
      let ctxCodes := axiomCodes (Nat.natToList ax)
      have hdecCtx : decodeContext (listCode ctxCodes) = some ((c.context).map Rewriting.emb) := by
        have hlc : listCode ctxCodes = listContextCode (c.axioms.map fun x => Rewriting.emb x.formula) := by
          simp only [ctxCodes, axiomCodes_correct hax, listContextCode, List.map_map, Function.comp_def]; rfl
        rw [hlc, decodeContext_listContextCode, HeytingCertificate.context, Multiset.map_coe, List.map_map]; rfl
      let r : Rule ℒₒᵣ := .positiveExists ((c.context).map Rewriting.emb) (Rewriting.emb A) (↑w : SyntacticTerm ℒₒᵣ)
      have hbody : normalized (ζ := Empty) 1 (NumericIntuitionisticSyntax.toNat A) - 1 =
          NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1) := by
        simp only [normalized, ofNat_toNat, encode_some, Nat.succ_sub_one]; exact (formula_encode_emb A).symm
      have hexs : node 6 [NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)] =
          NumericIntuitionisticSyntax.toNat (Rewriting.emb (∃¹ A) : Propositionᵢ ℒₒᵣ) := by
        simp only [Rewriting.app_exs, Rew.q_emb, NumericIntuitionisticSyntax.toNat]
      let newNodeCode := listCode
        [listCode [listCode ctxCodes, node 6 [normalized (ζ := Empty) 1 (NumericIntuitionisticSyntax.toNat A) - 1] + 1],
         node 16 [listCode ctxCodes, normalized (ζ := Empty) 1 (NumericIntuitionisticSyntax.toNat A) - 1, numeralTermCode w],
         listCode [c.resultIndex]]
      have hdecR : decodeRule (node 16 [listCode ctxCodes,
          NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1), numeralTermCode w]) = some r := by
        delta decodeRule; rw [node_ite_zero, node_tag, node_fields]; (conv_lhs => whnf)
        rw [hdecCtx, ofNat_toNat, numeralTermCode_eq_encode, encodek]; rfl
      have hdecNew : decodeNode newNodeCode = some ⟨r.conclusion, r, [c.resultIndex]⟩ := by
        dsimp only [newNodeCode]; rw [hbody, hexs]; unfold decodeNode; rw [natToList_listCode]
        dsimp only; unfold decodeJudgment; rw [natToList_listCode]; dsimp only; rw [hdecCtx]
        unfold decodeHead; simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ofNat_toNat]
        rw [hdecR, natToList_listCode, Rewriting.app_exs, Rew.q_emb]; rfl
      have hprem : [c.resultIndex].map (fun i => ks[i]?) = r.premises.map some := by
        have hsubEmb : Rewriting.emb (A/[(↑w : ClosedTerm ℒₒᵣ)]) =
            (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)/[(↑w : SyntacticTerm ℒₒᵣ)] := by
          simpa using Rewriting.emb_subst_eq_subst_coe₁ A (↑w : ClosedTerm ℒₒᵣ)
        simp only [List.map_cons, List.map_nil, hvEq, HeytingCertificate.goal, r, Rule.premises, hsubEmb]
      obtain ⟨hpAll, hchkAll, hgetAll⟩ := append_raw_node hns hchk newNodeCode r [c.resultIndex] hdecNew hprem
      have houtEq : existsIntroHeytingNat (NumericIntuitionisticSyntax.toNat A) w q =
          listCode [ax, listCode (Nat.natToList nsCode ++ [newNodeCode]), (Nat.natToList nsCode).length] := by
        simp only [existsIntroHeytingNat, hs1, substNumeralHeytingNat_toNat, hv, Bool.and_self,
          ↓reduceIte, hl, List.getD_cons_zero, List.getD_cons_succ, ctxCodes, newNodeCode]
      have hdecOut : decodeHeytingCertificate (existsIntroHeytingNat (NumericIntuitionisticSyntax.toNat A) w q) =
          some ⟨c.axioms, c.nodes ++ [⟨r.conclusion, r, [c.resultIndex]⟩], (Nat.natToList nsCode).length⟩ := by
        rw [houtEq]; unfold decodeHeytingCertificate; rw [natToList_listCode]; dsimp only
        rw [hax, natToList_listCode, hpAll]; rfl
      rw [validHeytingProof_eq, ofNat_toNat, hdecOut]
      dsimp only [HeytingCertificate.valid, AnnotatedLJChecker.valid]
      rw [hchkAll, decide_eq_true_eq, hgetAll]
      simp only [HeytingCertificate.goal, HeytingCertificate.context, r, Rule.conclusion,
        Rewriting.app_exs, Rew.q_emb, Rewriting.emb]

/-- Primitive-recursive checker & numeral-substitution exports unlocking `ProofCoding`. -/
theorem primrec₂_checkProofPeanoNat : Primrec₂ checkProofPeanoNat := checkProofPeanoNat_primrec
/-- Export alias certifying `Primrec₂ validHeytingProof` for `ProofCoding`. -/
theorem primrec₂_validHeytingProof : Primrec₂ validHeytingProof := validHeytingProof_primrec
/-- Export alias certifying `Primrec₂ substNumeralNat` for `ProofCoding`. -/
theorem primrec₂_substNumeralNat : Primrec₂ substNumeralNat := substNumeralNat_primrec
/-- Export alias certifying `Primrec₂ substNumeralHeytingNat` for `ProofCoding`. -/
theorem primrec₂_substNumeralHeytingNat : Primrec₂ substNumeralHeytingNat := substNumeralHeytingNat_primrec

/-- Concrete `ProofCoding` instance bundling `checkProofPeanoNat`, `validHeytingProof`, and `substNumeralNat`. -/
def actualProofCoding : ProofCoding where
  checkPA := checkProofPeanoNat
  checkHA := validHeytingProof
  substPA := substNumeralNat
  substHA := substNumeralHeytingNat
  checkPA_primrec := primrec₂_checkProofPeanoNat
  checkHA_primrec := primrec₂_validHeytingProof
  substPA_primrec := primrec₂_substNumeralNat
  substHA_primrec := primrec₂_substNumeralHeytingNat
  checkPA_iff := checkProofPeanoNat_iff
  checkHA_sound := fun _ _ h => validHeytingProof_sound h
  checkHA_complete := fun E h => (heyting_provable_iff_validHeytingProof E).mp h
  substPA_quote := substNumeralNat_quote
  substHA_toNat := substNumeralHeytingNat_toNat

/-! ## 4. Validated `Partrec` Proof-Code Translations (PA ↔ HA) -/

/-- Validated PA-to-HA proof converter by bounded-check + enumeration:
validates `checkProofPeanoNat d goalPA = true` (returning `Part.none` if
invalid) and searches via `Nat.rfind` for `q` satisfying
`validHeytingProof goalHA q = true`. -/
def i08Convert (goalPA goalHA : Nat) : Nat →. Nat := fun d =>
  cond (checkProofPeanoNat d goalPA)
    (Nat.rfind fun q => Part.some (validHeytingProof goalHA q))
    Part.none

/-- Uncurried `i08Convert` is partial recursive in `(goalPA, goalHA, d)`. -/
theorem i08Convert_partrec_uncurried :
    Partrec fun p : Nat × Nat × Nat => i08Convert p.1 p.2.1 p.2.2 :=
  Partrec.cond (checkProofPeanoNat_primrec.comp (snd.comp snd) fst).to_comp
    (Partrec.rfind (validHeytingProof_primrec.comp (fst.comp (snd.comp fst)) snd).to_comp) Partrec.none

/-- Curried `i08Convert goalPA goalHA` is partial recursive in `d`. -/
theorem i08Convert_partrec (goalPA goalHA : Nat) : Partrec (i08Convert goalPA goalHA) :=
  Partrec.cond (checkProofPeanoNat_primrec.comp Primrec.id (Primrec.const goalPA)).to_comp
    (Partrec.rfind (validHeytingProof_primrec.comp (Primrec.const goalHA) snd).to_comp) Partrec.none

/-- `i08Convert` rejects invalid PA proof codes with `Part.none`. -/
@[simp] theorem i08Convert_rejected {goalPA goalHA d : Nat}
    (h : checkProofPeanoNat d goalPA = false) :
    i08Convert goalPA goalHA d = Part.none := by
  simp [i08Convert, h]

/-- Any output `q ∈ i08Convert goalPA goalHA d` witnesses both `Proof Peano d goalPA` and `validHeytingProof goalHA q = true`. -/
theorem i08Convert_sound_raw {goalPA goalHA d q : Nat}
    (hq : q ∈ i08Convert goalPA goalHA d) :
    Proof Peano d goalPA ∧ validHeytingProof goalHA q = true := by
  unfold i08Convert at hq
  cases hc : checkProofPeanoNat d goalPA with
  | false => simp [hc] at hq
  | true =>
    rw [hc, Bool.cond_true] at hq
    exact ⟨(checkProofPeanoNat_iff d goalPA).mp hc, by simpa using Nat.rfind_spec hq⟩

/-- Conditional correctness of `i08Convert`: assuming
`(Peano ⊢ E) → (StandardRoot.Heyting ⊢ Eᵢ)`, `i08Convert (⌜E⌝ : Nat) (toNat Eᵢ)`
halts on every valid PA proof code `d` of `E` and outputs a verified `Heyting`
proof code of `Eᵢ`. -/
theorem i08Convert_spec {E : ArithmeticSentence} {Eᵢ : Sentenceᵢ ℒₒᵣ}
    (hbridge : (Peano ⊢ E) → (Heyting ⊢ Eᵢ))
    {d : Nat} (hd : checkProofPeanoNat d (⌜E⌝ : Nat) = true) :
    (i08Convert (⌜E⌝ : Nat) (NumericIntuitionisticSyntax.toNat Eᵢ) d).Dom ∧
    ∀ q ∈ i08Convert (⌜E⌝ : Nat) (NumericIntuitionisticSyntax.toNat Eᵢ) d,
      validHeytingProof (NumericIntuitionisticSyntax.toNat Eᵢ) q = true ∧ Heyting ⊢ Eᵢ := by
  obtain ⟨q₀, hq₀⟩ := (heyting_provable_iff_validHeytingProof Eᵢ).mp
    (hbridge (provable_iff_provable.mp ⟨d, (checkProofPeanoNat_iff _ _).mp hd⟩))
  exact ⟨by simp only [i08Convert, hd, Bool.cond_true, Nat.rfind_dom]; exact ⟨q₀, ⟨trivial, hq₀⟩, fun _ _ => trivial⟩,
    fun _ hq => ⟨(i08Convert_sound_raw hq).2, validHeytingProof_sound (i08Convert_sound_raw hq).2⟩⟩

/-- Canonical PA sentence-proof check: `d` proves `φ` and `φ` is a canonical `ArithmeticSentence` code. -/
def validPeanoSentenceProof (d φ : Nat) : Bool :=
  checkProofPeanoNat d φ && decide (classicalEntry (ζ := Empty) 0 φ = φ + 1)

/-- `validPeanoSentenceProof` is primitive recursive in `(d, φ)`. -/
@[primrec] theorem validPeanoSentenceProof_primrec : Primrec₂ validPeanoSentenceProof :=
  Primrec.and.comp checkProofPeanoNat_primrec
    ((Primrec.eq.comp ((primrec_classicalEntry (ζ := Empty)).comp (Primrec.const 0) snd) (Primrec.succ.comp snd)).decide)

/-- `validPeanoSentenceProof d φ = true` iff `φ = ⌜A⌝` for an `ArithmeticSentence A` proved by `d` in `Peano`. -/
theorem validPeanoSentenceProof_iff (d φ : Nat) :
    validPeanoSentenceProof d φ = true ↔
      ∃ A : ArithmeticSentence, φ = (⌜A⌝ : Nat) ∧ Proof Peano d (⌜A⌝ : Nat) := by
  simp only [validPeanoSentenceProof, Bool.and_eq_true, checkProofPeanoNat_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hc⟩
    cases hd : (decode φ : Option ArithmeticSentence) with
    | none => simp [classicalEntry, hd] at hc
    | some A =>
      simp only [classicalEntry, hd] at hc
      have henc : encode A = φ := Nat.succ.inj hc
      have hq : φ = (⌜A⌝ : Nat) := by rw [← henc, Sentence.quote_eq_encode_nat]
      exact ⟨A, hq, hq ▸ hp⟩
  · rintro ⟨A, rfl, hp⟩
    refine ⟨hp, ?_⟩
    rw [Sentence.quote_eq_encode_nat]
    simp [classicalEntry]

/-- Validated `Partrec` PA-to-HA negative-translation map on raw `p = Nat.pair d φ`:
rejects malformed/invalid inputs with `Part.none`, and on valid `(d, ⌜A⌝)` returns `q`
satisfying `validHeytingProof (toNat Aᴺ) q = true`. -/
def paToHeytingNegMap : Nat →. Nat := fun p =>
  let d := p.unpair.1
  let φ := p.unpair.2
  cond (validPeanoSentenceProof d φ)
    (Nat.rfind fun q => Part.some (validHeytingProof (negTranslateNat φ - 1) q))
    Part.none

private theorem paSearch_partrec {tr : Nat → Nat} (htr : Primrec tr) :
    Partrec (fun p : Nat => cond (validPeanoSentenceProof p.unpair.1 p.unpair.2)
      (Nat.rfind fun q => Part.some (validHeytingProof (tr p.unpair.2 - 1) q)) Part.none) :=
  Partrec.cond
    ((validPeanoSentenceProof_primrec.comp
      (fst.comp unpair) (snd.comp unpair)).to_comp)
    (Partrec.rfind ((validHeytingProof_primrec.comp
      (nat_sub.comp (htr.comp (snd.comp (unpair.comp fst)))
        (Primrec.const 1)) snd).to_comp))
    Partrec.none

private theorem paSearch_sound {tr : Nat → Nat} {F : ArithmeticSentence → Sentenceᵢ ℒₒᵣ}
    (htr : ∀ A, tr (⌜A⌝ : Nat) - 1 = NumericIntuitionisticSyntax.toNat (F A)) {p q : Nat}
    (hq : q ∈ cond (validPeanoSentenceProof p.unpair.1 p.unpair.2)
      (Nat.rfind fun q' => Part.some (validHeytingProof (tr p.unpair.2 - 1) q')) Part.none) :
    ∃ A : ArithmeticSentence, p.unpair.2 = (⌜A⌝ : Nat) ∧
      Proof Peano p.unpair.1 (⌜A⌝ : Nat) ∧
      validHeytingProof (NumericIntuitionisticSyntax.toNat (F A)) q = true ∧
      Heyting ⊢ F A := by
  cases hv : validPeanoSentenceProof p.unpair.1 p.unpair.2 with
  | false => simp [hv] at hq
  | true =>
    obtain ⟨A, hφ, hp⟩ := (validPeanoSentenceProof_iff _ _).mp hv
    rw [hv, Bool.cond_true, hφ, htr A] at hq
    have hrf : validHeytingProof (NumericIntuitionisticSyntax.toNat (F A)) q = true := by
      simpa using Nat.rfind_spec hq
    exact ⟨A, hφ, hp, hrf, validHeytingProof_sound hrf⟩

/-- `paToHeytingNegMap` is partial recursive. -/
theorem paToHeytingNegMap_partrec : Partrec paToHeytingNegMap :=
  paSearch_partrec negTranslateNat_primrec

/-- `paToHeytingNegMap` rejects invalid `(d, φ)` pairs with `Part.none`. -/
@[simp] theorem paToHeytingNegMap_rejected {p : Nat}
    (h : validPeanoSentenceProof p.unpair.1 p.unpair.2 = false) :
    paToHeytingNegMap p = Part.none := by
  simp [paToHeytingNegMap, h]

/-- Exact domain of `paToHeytingNegMap`: halts iff `φ = ⌜A⌝` and `Proof Peano d ⌜A⌝`. -/
theorem paToHeytingNegMap_dom_iff (d φ : Nat) :
    (paToHeytingNegMap (Nat.pair d φ)).Dom ↔
      ∃ A : ArithmeticSentence, φ = (⌜A⌝ : Nat) ∧ Proof Peano d (⌜A⌝ : Nat) := by
  refine ⟨fun hdom => ?_, fun ⟨A, hφ, hp⟩ => ?_⟩
  · cases hv : validPeanoSentenceProof d φ with
    | false => simp [paToHeytingNegMap, hv] at hdom
    | true => exact (validPeanoSentenceProof_iff d φ).mp hv
  · subst hφ
    have hv := (validPeanoSentenceProof_iff d (⌜A⌝ : Nat)).mpr ⟨A, rfl, hp⟩
    obtain ⟨q₀, hq₀⟩ := (heyting_provable_iff_validHeytingProof Aᴺ).mp
      (HANegativeTranslation.pa_to_heyting (provable_iff_provable.mp ⟨d, hp⟩))
    have ht : negTranslateNat (⌜A⌝ : Nat) - 1 = NumericIntuitionisticSyntax.toNat Aᴺ := by
      simp only [Sentence.quote_eq_encode_nat, negTranslateNat_eq, encodek, Option.map_some, encode_some, Nat.succ_sub_one]; rfl
    simp only [paToHeytingNegMap, Nat.unpair_pair, hv, Bool.cond_true, ht, Nat.rfind_dom]
    exact ⟨q₀, ⟨trivial, hq₀⟩, fun _ _ => trivial⟩

/-- Soundness of `paToHeytingNegMap`: every output `q` is a validated `Heyting` proof code of `Aᴺ`. -/
theorem paToHeytingNegMap_sound {p q : Nat} (hq : q ∈ paToHeytingNegMap p) :
    ∃ A : ArithmeticSentence,
      p.unpair.2 = (⌜A⌝ : Nat) ∧
      Proof Peano p.unpair.1 (⌜A⌝ : Nat) ∧
      validHeytingProof (NumericIntuitionisticSyntax.toNat Aᴺ) q = true ∧
      Heyting ⊢ Aᴺ :=
  paSearch_sound (fun A => by simp [Sentence.quote_eq_encode_nat, negTranslateNat_eq]) hq

/-- Validated `Partrec` PA-to-HA faithful-reading converter on raw
`p = Nat.pair d φ`: rejects invalid PA sentence proofs with `Part.none`, and
enumerates `validHeytingProof` for `intuitionisticReading A`. Guaranteed to
halt on every `PrenexBounded` PA theorem. -/
def paToHeytingMap : Nat →. Nat := fun p =>
  let d := p.unpair.1
  let φ := p.unpair.2
  cond (validPeanoSentenceProof d φ)
    (Nat.rfind fun q => Part.some (validHeytingProof (faithfulReadNat φ - 1) q))
    Part.none

/-- `paToHeytingMap` is partial recursive. -/
theorem paToHeytingMap_partrec : Partrec paToHeytingMap :=
  paSearch_partrec faithfulReadNat_primrec

/-- `paToHeytingMap` rejects invalid `(d, φ)` pairs with `Part.none`. -/
@[simp] theorem paToHeytingMap_rejected {p : Nat}
    (h : validPeanoSentenceProof p.unpair.1 p.unpair.2 = false) :
    paToHeytingMap p = Part.none := by
  simp [paToHeytingMap, h]

/-- Soundness of `paToHeytingMap`: every output `q` is a validated `Heyting` proof code of `intuitionisticReading A`. -/
theorem paToHeytingMap_sound_raw {p q : Nat} (hq : q ∈ paToHeytingMap p) :
    ∃ A : ArithmeticSentence,
      p.unpair.2 = (⌜A⌝ : Nat) ∧
      Proof Peano p.unpair.1 (⌜A⌝ : Nat) ∧
      validHeytingProof (NumericIntuitionisticSyntax.toNat (intuitionisticReading A)) q = true ∧
      Heyting ⊢ intuitionisticReading A :=
  paSearch_sound (fun A => by simp [Sentence.quote_eq_encode_nat, faithfulReadNat_eq]) hq

/-- Termination and soundness of `paToHeytingMap` on every `PrenexBounded` PA theorem `A`. -/
theorem paToHeytingMap_prenexBounded {A : ArithmeticSentence}
    (hA : BoundedTranslation.PrenexBounded A) {d : Nat}
    (hd : Proof Peano d (⌜A⌝ : Nat)) :
    (paToHeytingMap (Nat.pair d (⌜A⌝ : Nat))).Dom ∧
    ∀ q ∈ paToHeytingMap (Nat.pair d (⌜A⌝ : Nat)),
      validHeytingProof (NumericIntuitionisticSyntax.toNat (intuitionisticReading A)) q = true ∧
      Heyting ⊢ intuitionisticReading A := by
  have hv := (validPeanoSentenceProof_iff d (⌜A⌝ : Nat)).mpr ⟨A, rfl, hd⟩
  obtain ⟨q₀, hq₀⟩ := (heyting_provable_iff_validHeytingProof (intuitionisticReading A)).mp
    ((BoundedTranslation.reading_provable_iff_pa A hA).mpr (provable_iff_provable.mp ⟨d, hd⟩))
  have hf : faithfulReadNat (⌜A⌝ : Nat) - 1 = NumericIntuitionisticSyntax.toNat (intuitionisticReading A) := by
    simp only [Sentence.quote_eq_encode_nat, faithfulReadNat_eq, encodek, Option.map_some, encode_some, Nat.succ_sub_one]; rfl
  refine ⟨by simp only [paToHeytingMap, Nat.unpair_pair, hv, Bool.cond_true, hf, Nat.rfind_dom]; exact ⟨q₀, ⟨trivial, hq₀⟩, fun _ _ => trivial⟩,
    fun q hq => ?_⟩
  obtain ⟨A', hA', _, hvq, hpq⟩ := paToHeytingMap_sound_raw hq
  rw [Nat.unpair_pair] at hA'
  have : A' = A := encode_injective (by rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, hA'.symm])
  subst this; exact ⟨hvq, hpq⟩

/-- Primitive-recursive input validator for `paToHeytingCertMap`: checks
that `cCode` is a canonical 1-variable classical matrix code and that
`index.unpair.2` proves `substNumeralNat cCode index.unpair.1` in `Peano`. -/
def validPeanoCertInput (cCode index : Nat) : Bool :=
  decide (classicalEntry (ζ := Empty) 1 cCode = cCode + 1) &&
    checkProofPeanoNat index.unpair.2 (substNumeralNat cCode index.unpair.1)

/-- `validPeanoCertInput` is primitive recursive in `(cCode, index)`. -/
@[primrec] theorem validPeanoCertInput_primrec : Primrec₂ validPeanoCertInput :=
  Primrec.and.comp
    ((Primrec.eq.comp ((primrec_classicalEntry (ζ := Empty)).comp (Primrec.const 1) fst) (Primrec.succ.comp fst)).decide)
    (checkProofPeanoNat_primrec.comp (snd.comp (unpair.comp snd))
      (substNumeralNat_primrec.comp fst (fst.comp (unpair.comp snd))))

/-- Validated `Partrec` certificate converter on `Nat.pair cCode (Nat.pair w d)`: rejects invalid inputs with `Part.none`, and on valid PA proof codes of `C/[↑w]` searches for a validated `Heyting` proof code of `intuitionisticReading (C/[↑w])`. -/
def paToHeytingCertMap : Nat →. Nat := fun p =>
  let cCode := p.unpair.1
  let index := p.unpair.2
  cond (validPeanoCertInput cCode index)
    (paToHeytingMap (Nat.pair index.unpair.2 (substNumeralNat cCode index.unpair.1)))
    Part.none

/-- `paToHeytingCertMap` is partial recursive. -/
theorem paToHeytingCertMap_partrec : Partrec paToHeytingCertMap :=
  Partrec.cond (validPeanoCertInput_primrec.comp (fst.comp unpair) (snd.comp unpair)).to_comp
    (paToHeytingMap_partrec.comp (Primrec₂.natPair.comp (snd.comp (unpair.comp (snd.comp unpair)))
      (substNumeralNat_primrec.comp (fst.comp unpair) (fst.comp (unpair.comp (snd.comp unpair))))).to_comp)
    Partrec.none

/-- `paToHeytingCertMap` rejects invalid `(cCode, index)` inputs with `Part.none`. -/
@[simp] theorem paToHeytingCertMap_rejected {p : Nat}
    (h : validPeanoCertInput p.unpair.1 p.unpair.2 = false) :
    paToHeytingCertMap p = Part.none := by
  simp [paToHeytingCertMap, h]

/-- Termination and soundness of `paToHeytingCertMap` on every `PrenexBounded` 1-variable matrix `C`. -/
theorem paToHeytingCertMap_prenexBounded {C : ArithmeticSemisentence 1}
    (hC : BoundedTranslation.PrenexBounded C) {w d : Nat}
    (hd : Proof Peano d ⌜(C/[(↑w : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝) :
    (paToHeytingCertMap (Nat.pair (⌜C⌝ : Nat) (Nat.pair w d))).Dom ∧
    ∀ q ∈ paToHeytingCertMap (Nat.pair (⌜C⌝ : Nat) (Nat.pair w d)),
      validHeytingProof
        (NumericIntuitionisticSyntax.toNat (intuitionisticReading (C/[(↑w : ClosedTerm ℒₒᵣ)]))) q = true ∧
      Heyting ⊢ intuitionisticReading (C/[(↑w : ClosedTerm ℒₒᵣ)]) := by
  have hcanon : decide (classicalEntry (ζ := Empty) 1 (⌜C⌝ : Nat) = (⌜C⌝ : Nat) + 1) = true := by
    rw [decide_eq_true_eq, Sentence.quote_eq_encode_nat]; simp [classicalEntry]
  have hv : validPeanoCertInput (⌜C⌝ : Nat) (Nat.pair w d) = true := by
    simp only [validPeanoCertInput, Nat.unpair_pair, hcanon, substNumeralNat_quote, Bool.true_and, checkProofPeanoNat_iff]
    exact hd
  simpa only [paToHeytingCertMap, Nat.unpair_pair, hv, Bool.cond_true, substNumeralNat_quote] using
    paToHeytingMap_prenexBounded (hC.rew (Rew.subst ![(↑w : ClosedTerm ℒₒᵣ)])) hd

/-- Validated `Partrec` HA-to-PA classical-embedding proof map on `p = Nat.pair goalHA q`:
rejects invalid Heyting proof codes with `Part.none`, and on accepted `(goalHA, q)` searches
via `Nat.rfind` for a `Peano` proof code `d` of `classicalReading E`. -/
def heytingToPaMap : Nat →. Nat := fun p =>
  let goalHA := p.unpair.1
  let q := p.unpair.2
  cond (validHeytingProof goalHA q)
    (Nat.rfind fun d => Part.some (checkProofPeanoNat d (classicalReadNat goalHA - 1)))
    Part.none

/-- `heytingToPaMap` is partial recursive. -/
theorem heytingToPaMap_partrec : Partrec heytingToPaMap :=
  Partrec.cond (validHeytingProof_primrec.comp (fst.comp unpair) (snd.comp unpair)).to_comp
    (Partrec.rfind (checkProofPeanoNat_primrec.comp snd
      (nat_sub.comp (classicalReadNat_primrec.comp (fst.comp (unpair.comp fst))) (Primrec.const 1))).to_comp)
    Partrec.none

/-- `heytingToPaMap` rejects invalid `(goalHA, q)` pairs with `Part.none`. -/
@[simp] theorem heytingToPaMap_rejected {p : Nat}
    (h : validHeytingProof p.unpair.1 p.unpair.2 = false) :
    heytingToPaMap p = Part.none := by
  simp [heytingToPaMap, h]

/-- Exact domain of `heytingToPaMap`: halts iff `validHeytingProof goalHA q = true`. -/
theorem heytingToPaMap_dom_iff (goalHA q : Nat) :
    (heytingToPaMap (Nat.pair goalHA q)).Dom ↔ validHeytingProof goalHA q = true := by
  refine ⟨fun hdom => ?_, fun hv => ?_⟩
  · cases hv : validHeytingProof goalHA q with
    | false => simp [heytingToPaMap, hv] at hdom
    | true => rfl
  · obtain ⟨E, _, hE, _, _, hprovHA⟩ := validHeytingProof_sound_raw hv
    obtain ⟨d₀, hd₀⟩ := provable_iff_provable.mpr (HAClassicalEmbedding.heyting_to_pa hprovHA)
    have hcr : classicalReadNat goalHA - 1 = (⌜classicalReading E⌝ : Nat) := by
      simp only [classicalReadNat_eq, hE, Sentence.quote_eq_encode_nat, Option.map_some, encode_some, Nat.succ_sub_one]
    simp only [heytingToPaMap, Nat.unpair_pair, hv, Bool.cond_true, hcr, Nat.rfind_dom]
    exact ⟨d₀, ⟨trivial, (checkProofPeanoNat_iff _ _).mpr hd₀⟩, fun _ _ => trivial⟩

/-- Soundness of `heytingToPaMap`: every output `d` proves `classicalReading E` in `Peano`. -/
theorem heytingToPaMap_sound {p d : Nat} (hd : d ∈ heytingToPaMap p) :
    ∃ E : Sentenceᵢ ℒₒᵣ,
      ofNat (ξ := Empty) 0 p.unpair.1 = some E ∧
      validHeytingProof p.unpair.1 p.unpair.2 = true ∧
      Proof Peano d (⌜classicalReading E⌝ : Nat) ∧
      Peano ⊢ classicalReading E := by
  cases hv : validHeytingProof p.unpair.1 p.unpair.2 with
  | false => simp [heytingToPaMap, hv] at hd
  | true =>
    obtain ⟨E, _, hE, _, _, hprovHA⟩ := validHeytingProof_sound_raw hv
    have hcr : classicalReadNat p.unpair.1 - 1 = (⌜classicalReading E⌝ : Nat) := by
      simp only [classicalReadNat_eq, hE, Sentence.quote_eq_encode_nat, Option.map_some, encode_some, Nat.succ_sub_one]
    have hm : d ∈ Nat.rfind fun d' => Part.some (checkProofPeanoNat d' (classicalReadNat p.unpair.1 - 1)) := by
      simpa only [heytingToPaMap, hv, Bool.cond_true] using hd
    exact ⟨E, hE, rfl, (checkProofPeanoNat_iff _ _).mp (hcr ▸ (Nat.rfind_spec hm).2),
      HAClassicalEmbedding.heyting_to_pa hprovHA⟩

end PNP.NumericHeytingTranslation
