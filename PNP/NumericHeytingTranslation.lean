import PNP.ComputablePeanoProof
import PNP.NumericValidation
import PNP.StandardRoot
import PNP.HANegativeTranslation
import PNP.BoundedTranslation
import PNP.NumericSearchTotalizer

/-!
# Goal-Generalized Numerical Heyting Validation and Direct Proof-Code Translations (`#50`)

1. **Goal-generalized numerical `Heyting` validator (`validHeytingProof`):**
   Checks whether raw code `q : Nat` (`[axiomList, nodeList, resultIndex]`) is a valid
   annotated `LJ` derivation from `StandardRoot.Heyting` axioms proving target sentence
   code `goalCode : Nat`, using multiplicity-based `NumericCheckerComputability.contextEq`
   (zero `Multiset.toList`) and `NumericValidation.run`. Proves `Primrec₂ validHeytingProof`,
   all-raw soundness, and choice-free 44-case annotation completeness (`encodeHeytingProof`).
2. **Numerical syntax & proof-code wrappers (`Primrec`) and `ProofCoding` instantiation:**
   Primitive-recursive numeral substitution, universal closure, negative/faithful/classical
   formula translations, proof-code combinators, choice-free `replaceTheoryComp`, and
   `ProofCoding` (`Primrec₂ checkProofPeanoNat`, `Primrec₂ validHeytingProof`, `Primrec₂ substNumeralNat`).
3. **Validated `Partrec` proof-code converters (`I.8` & `I.3`):**
   `i08Convert`, `paToHeytingNegMap`, `paToHeytingCertMap`, and `paToHeytingMap` with explicit
   malformed-input rejection and verified termination/soundness on valid proof codes.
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

attribute [local primrec] Primrec.nat_natToList
set_option linter.unusedSimpArgs false

/-! ## 1. Goal-Generalized Computable `validHeytingProof` (`Primrec₂`) and All-Raw Soundness -/

/-- Typed goal-free certificate body (`[axioms, nodes, resultIndex]`) paired against an
arbitrary target sentence `E : Sentenceᵢ ℒₒᵣ`. -/
structure HeytingCertificate where
  axioms : List AxiomTag
  nodes : List (AnnotatedLJChecker.Node ℒₒᵣ)
  resultIndex : Nat

namespace HeytingCertificate

def context (c : HeytingCertificate) : Multiset (Sentenceᵢ ℒₒᵣ) :=
  ↑(c.axioms.map AxiomTag.formula)

def goal (c : HeytingCertificate) (E : Sentenceᵢ ℒₒᵣ) : AnnotatedLJChecker.Judgment ℒₒᵣ :=
  ((c.context).map Rewriting.emb, some (Rewriting.emb E))

def valid (c : HeytingCertificate) (E : Sentenceᵢ ℒₒᵣ) : Bool :=
  AnnotatedLJChecker.valid c.nodes c.resultIndex (c.goal E)

theorem sound (c : HeytingCertificate) (E : Sentenceᵢ ℒₒᵣ) (hv : c.valid E = true) :
    StandardRoot.Heyting ⊢ E := by
  obtain ⟨d⟩ := AnnotatedLJChecker.valid_sound c.nodes c.resultIndex (c.goal E) hv
  refine ⟨⟨c.context, ?_, d⟩⟩
  intro A hA
  obtain ⟨tag, _, rfl⟩ := List.mem_map.mp (show A ∈ c.axioms.map AxiomTag.formula from hA)
  exact tag.member

end HeytingCertificate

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

@[primrec] theorem heytingCertificateOk_primrec : Primrec heytingCertificateOk := by
  have ha := primrec_allOk primrec_axiomOk
  have hn := primrec_allOk primrec_nodeOk
  unfold heytingCertificateOk
  apply PrimrecPred.decide
  primrec

theorem heytingCertificateOk_eq (q : Nat) :
    heytingCertificateOk q = (decodeHeytingCertificate q).isSome := by
  unfold heytingCertificateOk decodeHeytingCertificate
  generalize Nat.natToList q = l
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · have ha : axiomOk = fun x => (decodeAxiom x).isSome := funext axiomOk_eq
    have hn : nodeOk = fun x => (decodeNode x).isSome := funext nodeOk_eq
    cases h1 : parseList decodeAxiom (Nat.natToList a) <;>
      cases h2 : parseList decodeNode (Nat.natToList b) <;>
      simp [ha, hn, allOk_parseList, h1, h2]
  · simp

theorem decoded_heyting_fields {q : Nat} {c : HeytingCertificate}
    (hc : decodeHeytingCertificate q = some c) :
    ∃ ax ns, Nat.natToList q = [ax, ns, c.resultIndex] ∧
      parseList decodeAxiom (Nat.natToList ax) = some c.axioms ∧
      parseList decodeNode (Nat.natToList ns) = some c.nodes := by
  unfold decodeHeytingCertificate at hc
  generalize hl : Nat.natToList q = l at hc
  rcases l with _ | ⟨ax, _ | ⟨ns, _ | ⟨r, _ | ⟨extra, l⟩⟩⟩⟩ <;> try simp at hc
  cases hx : parseList decodeAxiom (Nat.natToList ax) <;>
    cases hn : parseList decodeNode (Nat.natToList ns) <;> simp [hx, hn] at hc
  subst c
  exact ⟨ax, ns, rfl, hx, hn⟩

/-- Raw numerical target judgment for sentence code `goalCode` and certificate code `q`. -/
def heytingGoalRaw (goalCode q : Nat) : RawJudgment :=
  (axiomCodes (Nat.natToList ((Nat.natToList q).getD 0 0)),
    some (NumericIntuitionisticSyntax.normalized (ζ := Empty) 0 goalCode - 1))

@[primrec] theorem heytingGoalRaw_primrec : Primrec₂ heytingGoalRaw := by
  have hn : Primrec fun p : Nat × Nat =>
      NumericIntuitionisticSyntax.normalized (ζ := Empty) 0 p.1 :=
    (primrec_normalized (ζ := Empty)).comp (Primrec.const 0) Primrec.fst
  have ha : Primrec fun p : Nat × Nat =>
      axiomCodes (Nat.natToList ((Nat.natToList p.2).getD 0 0)) := by primrec
  exact ha.pair (Primrec.option_some.comp (Primrec.nat_sub.comp hn (Primrec.const 1)))

/-- Computable primitive-recursive goal-generalized `StandardRoot.Heyting` validator.
Rejects malformed target sentence codes (`sentenceOk 0 goalCode = false`) and malformed
certificate codes (`heytingCertificateOk q = false`) with `false`. -/
def validHeytingProof (goalCode q : Nat) : Bool :=
  if sentenceOk 0 goalCode && heytingCertificateOk q then
    let l := Nat.natToList q
    ((NumericValidation.run (Nat.natToList (l.getD 1 0)) (some [])).map fun ks =>
      NumericValidation.optionEq ks[l.getD 2 0]? (some (heytingGoalRaw goalCode q))).getD false
  else false

@[primrec] theorem validHeytingProof_primrec : Primrec₂ validHeytingProof := by
  have hs : Primrec fun p : Nat × Nat => sentenceOk 0 p.1 :=
    primrec_sentenceOk.comp (Primrec.const 0) Primrec.fst
  have hc : Primrec fun p : Nat × Nat => heytingCertificateOk p.2 :=
    heytingCertificateOk_primrec.comp Primrec.snd
  have hr : Primrec fun p : Nat × Nat =>
      NumericValidation.run (Nat.natToList ((Nat.natToList p.2).getD 1 0)) (some []) :=
    NumericValidation.run_primrec.comp (by primrec) (Primrec.const (some []))
  have hbody : Primrec fun p : (Nat × Nat) × List RawJudgment =>
      NumericValidation.optionEq p.2[(Nat.natToList p.1.2).getD 2 0]?
        (some (heytingGoalRaw p.1.1 p.1.2)) :=
    NumericValidation.optionEq_primrec.comp
      (Primrec.list_getElem?.comp Primrec.snd (by primrec))
      (Primrec.option_some.comp (heytingGoalRaw_primrec.comp
        (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp hs hc) (Primrec.const true))
    (Primrec.option_getD.comp (Primrec.option_map hr hbody) (Primrec.const false))
    (Primrec.const false)

theorem heytingGoalRaw_rep {goalCode q : Nat} {E : Sentenceᵢ ℒₒᵣ} {c : HeytingCertificate}
    (hE : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode = some E)
    (hc : decodeHeytingCertificate q = some c) :
    rawRep (heytingGoalRaw goalCode q) = typedRep (c.goal E) := by
  obtain ⟨ax, ns, hl, hx, _⟩ := decoded_heyting_fields hc
  have hnorm : NumericIntuitionisticSyntax.normalized (ζ := Empty) 0 goalCode - 1 =
      encode (Rewriting.emb E : Propositionᵢ ℒₒᵣ) := by
    simp only [NumericIntuitionisticSyntax.normalized, hE]
    change encode E + 1 - 1 = encode (Rewriting.emb E : Propositionᵢ ℒₒᵣ)
    rw [Nat.add_sub_cancel]
    exact (formula_encode_emb E).symm
  change ((axiomCodes (Nat.natToList ((Nat.natToList q).getD 0 0)) : Multiset Nat),
    some (NumericIntuitionisticSyntax.normalized (ζ := Empty) 0 goalCode - 1)) = _
  rw [hnorm, hl]
  simp only [List.getD_cons_zero, axiomCodes_correct hx]
  simp [typedRep, HeytingCertificate.goal, HeytingCertificate.context, List.map_map, Function.comp_def]

/-- Exact agreement on all raw `(goalCode, q)` pairs, including malformed inputs. -/
theorem validHeytingProof_eq (goalCode q : Nat) :
    validHeytingProof goalCode q =
      match NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode,
          decodeHeytingCertificate q with
      | some E, some c => c.valid E
      | _, _ => false := by
  unfold validHeytingProof
  rw [sentenceOk_eq, heytingCertificateOk_eq]
  cases hE : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode with
  | none => simp
  | some E =>
    cases hc : decodeHeytingCertificate q with
    | none => simp
    | some c =>
      obtain ⟨ax, ns, hl, _, hn⟩ := decoded_heyting_fields hc
      have hr := NumericValidation.run_rep (ks := some []) (ts := some []) rfl (Nat.natToList ns)
      rw [NumericValidation.typedRun_eq, hn] at hr
      simp only [Option.bind_some] at hr
      have hg := heytingGoalRaw_rep hE hc
      have hi : Function.Injective (Option.map typedRep) := Option.map_injective typedRep_injective
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, hl,
        List.getD_cons_succ, List.getD_cons_zero]
      cases hk : NumericValidation.run (Nat.natToList ns) (some []) <;>
        cases ht : AnnotatedLJChecker.checkFrom c.nodes [] <;>
        simp only [hk, ht, Option.map_none, Option.map_some, Option.some.injEq] at hr
      · simp [HeytingCertificate.valid, AnnotatedLJChecker.valid, ht]
      · contradiction
      · contradiction
      · simp only [Option.map_some, Option.getD_some]
        apply Bool.eq_iff_iff.mpr
        rw [NumericValidation.optionEq_iff]
        simp only [HeytingCertificate.valid, AnnotatedLJChecker.valid, ht, decide_eq_true_eq]
        rw [Option.map_some, hg, ← List.getElem?_map, hr, List.getElem?_map]
        exact ⟨fun h => hi (by simpa using h), fun h => by simp [h]⟩

@[simp] theorem validHeytingProof_malformed_goal {goalCode q : Nat}
    (h : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode = none) :
    validHeytingProof goalCode q = false := by
  rw [validHeytingProof_eq, h]

@[simp] theorem validHeytingProof_malformed_cert {goalCode q : Nat}
    (h : decodeHeytingCertificate q = none) :
    validHeytingProof goalCode q = false := by
  rw [validHeytingProof_eq, h]; cases NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode <;> rfl

/-- All-raw soundness: any accepted raw `(goalCode, q)` decodes to a genuine `Sentenceᵢ ℒₒᵣ`
together with a valid `HeytingCertificate` proving `StandardRoot.Heyting ⊢ E`. -/
theorem validHeytingProof_sound_raw {goalCode q : Nat}
    (hv : validHeytingProof goalCode q = true) :
    ∃ (E : Sentenceᵢ ℒₒᵣ) (c : HeytingCertificate),
      NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode = some E ∧
      decodeHeytingCertificate q = some c ∧
      c.valid E = true ∧
      StandardRoot.Heyting ⊢ E := by
  rw [validHeytingProof_eq] at hv
  cases hE : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode <;>
    cases hc : decodeHeytingCertificate q <;> simp [hE, hc] at hv
  rename_i E c
  exact ⟨E, c, rfl, rfl, hv, c.sound E hv⟩

theorem validHeytingProof_sound_of_decode {goalCode q : Nat} {E : Sentenceᵢ ℒₒᵣ}
    (hE : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 goalCode = some E)
    (hv : validHeytingProof goalCode q = true) :
    StandardRoot.Heyting ⊢ E := by
  obtain ⟨E', _, hE', _, _, hp⟩ := validHeytingProof_sound_raw hv
  cases hE.symm.trans hE'
  exact hp

theorem validHeytingProof_sound {E : Sentenceᵢ ℒₒᵣ} {q : Nat}
    (hv : validHeytingProof (NumericIntuitionisticSyntax.toNat E) q = true) :
    StandardRoot.Heyting ⊢ E :=
  validHeytingProof_sound_of_decode (NumericIntuitionisticSyntax.ofNat_toNat E) hv

@[simp] theorem validHeytingProof_zero_rejected (goalCode : Nat) :
    validHeytingProof goalCode 0 = false :=
  validHeytingProof_malformed_cert (by simp [decodeHeytingCertificate, Nat.natToList])

/-! ## 2. Choice-Free List-Context Annotation, `replaceTheoryComp`, and 44-Case Completeness -/

/-- Computable list-representative context encoder (replaces `Multiset.toList`-based `contextCode`). -/
def listContextCode (Γ : List (Propositionᵢ ℒₒᵣ)) : Nat :=
  NumericIntuitionisticSyntax.listCode (Γ.map NumericIntuitionisticSyntax.toNat)

@[simp] theorem decodeContext_listContextCode (Γ : List (Propositionᵢ ℒₒᵣ)) :
    decodeContext (listContextCode Γ) = some (Γ : LJ.Sequent ℒₒᵣ) := by
  simp [decodeContext, listContextCode,
    parseList_map _ _ NumericIntuitionisticSyntax.ofNat_toNat]

def listJudgmentCode (Γ : List (Propositionᵢ ℒₒᵣ)) (Ξ : LJ.Head ℒₒᵣ) : Nat :=
  NumericIntuitionisticSyntax.listCode [listContextCode Γ, headCode Ξ]

@[simp] theorem decodeJudgment_listJudgmentCode (Γ : List (Propositionᵢ ℒₒᵣ)) (Ξ : LJ.Head ℒₒᵣ) :
    decodeJudgment (listJudgmentCode Γ Ξ) = some ((Γ : LJ.Sequent ℒₒᵣ), Ξ) := by
  simp [decodeJudgment, listJudgmentCode]

def rawNodeCode (claimCtx : List (Propositionᵢ ℒₒᵣ)) (claimHead : LJ.Head ℒₒᵣ)
    (tag : Nat) (flds refs : List Nat) : Nat :=
  NumericIntuitionisticSyntax.listCode
    [listJudgmentCode claimCtx claimHead,
     NumericIntuitionisticSyntax.node tag flds,
     NumericIntuitionisticSyntax.listCode refs]

private theorem parseList_snoc {α : Type*} (f : Nat → Option α) (xs : List Nat) (x : Nat)
    {ys : List α} {y : α} (hxs : parseList f xs = some ys) (hx : f x = some y) :
    parseList f (xs ++ [x]) = some (ys ++ [y]) := by
  induction xs generalizing ys with
  | nil =>
    simp only [parseList, Option.some.injEq] at hxs; subst hxs
    simp [parseList, hx]
  | cons a xs ih =>
    cases hfa : f a <;> cases hfx : parseList f xs <;> simp [parseList, hfa, hfx] at hxs
    subst hxs
    simp [parseList, hfa, ih hfx]

private theorem parseList_length {α : Type*} {f : Nat → Option α} :
    ∀ {xs : List Nat} {ys : List α}, parseList f xs = some ys → ys.length = xs.length
  | [], _, h => by simp only [parseList, Option.some.injEq] at h; subst h; rfl
  | a :: xs, _, h => by
      cases hfa : f a <;> cases hfx : parseList f xs <;> simp [parseList, hfa, hfx] at h
      subst h
      simp [parseList_length hfx]

private theorem parseList_append_inv {α : Type*} {f : Nat → Option α} :
    ∀ {xs₁ xs₂ : List Nat} {ys₁ ys : List α},
      parseList f xs₁ = some ys₁ → parseList f (xs₁ ++ xs₂) = some ys →
      ∃ ys₂, ys = ys₁ ++ ys₂
  | [], _, _, ys, h₁, _ => by
      simp only [parseList, Option.some.injEq] at h₁; subst h₁; exact ⟨ys, rfl⟩
  | a :: xs₁, xs₂, _, _, h₁, h => by
      cases hfa : f a <;> cases hfx₁ : parseList f xs₁ <;> simp [parseList, hfa, hfx₁] at h₁
      subst h₁
      cases hfx : parseList f (xs₁ ++ xs₂) <;> simp [List.cons_append, parseList, hfa, hfx] at h
      subst h
      obtain ⟨ys₂, rfl⟩ := parseList_append_inv hfx₁ hfx
      exact ⟨ys₂, rfl⟩

private theorem checkFrom_append :
    ∀ (ns₁ ns₂ : List (AnnotatedLJChecker.Node ℒₒᵣ)) (known : List (Judgment ℒₒᵣ)),
      AnnotatedLJChecker.checkFrom (ns₁ ++ ns₂) known =
        (AnnotatedLJChecker.checkFrom ns₁ known).bind (AnnotatedLJChecker.checkFrom ns₂)
  | [], _, _ => rfl
  | n :: ns₁, ns₂, known => by
      simp only [List.cons_append, AnnotatedLJChecker.checkFrom]
      split <;> [exact checkFrom_append ns₁ ns₂ _; rfl]

private theorem checkFrom_length :
    ∀ {ns : List (AnnotatedLJChecker.Node ℒₒᵣ)} {known ks : List (Judgment ℒₒᵣ)},
      AnnotatedLJChecker.checkFrom ns known = some ks → ks.length = known.length + ns.length
  | [], _, _, h => by cases h; simp
  | _ :: _, known, _, h => by
      simp only [AnnotatedLJChecker.checkFrom] at h
      split at h <;> [skip; simp at h]
      have ih := checkFrom_length h
      simp at ih ⊢; omega

private theorem checkFrom_prefix :
    ∀ {ns : List (AnnotatedLJChecker.Node ℒₒᵣ)} {known ks : List (Judgment ℒₒᵣ)},
      AnnotatedLJChecker.checkFrom ns known = some ks →
      ∀ {i : Nat} {j : Judgment ℒₒᵣ}, known[i]? = some j → ks[i]? = some j
  | [], _, _, h, _, _, hi => by cases h; exact hi
  | _ :: _, known, _, h, i, _, hi => by
      simp only [AnnotatedLJChecker.checkFrom] at h
      split at h <;> [skip; simp at h]
      apply checkFrom_prefix h
      have hlt : i < known.length := (List.getElem?_eq_some_iff.mp hi).1
      rwa [List.getElem?_append_left hlt]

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
        [listContextCode lΓ, toNat φ, Encodable.encode t, headCode Ξ] [s₁.2]], s₁.1.length)
  | _, _, acc, .positiveExists (φ := φ) (t := t) d₁ =>
      let s₁ := annotateFrom acc d₁; let lΓ := d₁.traversal.toList
      (s₁.1 ++ [rawNodeCode lΓ (some (∃¹ φ)) 16 [listContextCode lΓ, toNat φ, Encodable.encode t] [s₁.2]], s₁.1.length)
  | _, Ξ, acc, .negativeExists (φ := φ) d₁ =>
      let s₁ := annotateFrom acc d₁
      let lΓ := (LJ.Derivation.negativeExists d₁).traversal.remove.toList
      (s₁.1 ++ [rawNodeCode (lΓ ++ [∃¹ φ]) Ξ 17 [listContextCode lΓ, toNat φ, headCode Ξ] [s₁.2]], s₁.1.length)

private def AnnotateRawSpec (acc : List Nat) (res : List Nat × Nat) (j : Judgment ℒₒᵣ) : Prop :=
  ∀ ns ks, parseList decodeNode acc = some ns →
    AnnotatedLJChecker.checkFrom ns [] = some ks →
    ∃ ext ns' ks', res.1 = acc ++ ext ∧
      parseList decodeNode res.1 = some ns' ∧
      AnnotatedLJChecker.checkFrom ns' [] = some ks' ∧
      ks'[res.2]? = some j

private theorem node_ite_zero {α : Type*} (tag : Nat) (flds : List Nat) (a b : α) :
    (if NumericIntuitionisticSyntax.node tag flds = 0 then a else b) = b :=
  ite_eq_right_iff.mpr fun h => (Nat.succ_ne_zero _ h).elim

private theorem node_tag (tag : Nat) (flds : List Nat) :
    (NumericIntuitionisticSyntax.node tag flds - 1).unpair.1 = tag := by
  simp [NumericIntuitionisticSyntax.node]

private theorem node_fields (tag : Nat) (flds : List Nat) :
    NumericIntuitionisticSyntax.fields (NumericIntuitionisticSyntax.node tag flds - 1) = flds := by
  simp [NumericIntuitionisticSyntax.node, NumericIntuitionisticSyntax.fields]

private theorem decodeNode_rawNodeCode (claimCtx : List (Propositionᵢ ℒₒᵣ)) (claimHead : LJ.Head ℒₒᵣ)
    (tag : Nat) (flds refs : List Nat) (r : AnnotatedLJChecker.Rule ℒₒᵣ)
    (hr : decodeRule (NumericIntuitionisticSyntax.node tag flds) = some r)
    (hc : ((claimCtx : LJ.Sequent ℒₒᵣ), claimHead) = r.conclusion) :
    decodeNode (rawNodeCode claimCtx claimHead tag flds refs) = some ⟨r.conclusion, r, refs⟩ := by
  simp [rawNodeCode, decodeNode, hr, hc]

private theorem append_raw_node {rawNs : List Nat} {ns : List (AnnotatedLJChecker.Node ℒₒᵣ)}
    {ks : List (Judgment ℒₒᵣ)} (hparse : parseList decodeNode rawNs = some ns)
    (hks : AnnotatedLJChecker.checkFrom ns ([] : List (Judgment ℒₒᵣ)) = some ks)
    (c : Nat) (r : AnnotatedLJChecker.Rule ℒₒᵣ) (refs : List Nat)
    (hd : decodeNode c = some ⟨r.conclusion, r, refs⟩)
    (hrefs : refs.map (fun i => ks[i]?) = r.premises.map some) :
    parseList decodeNode (rawNs ++ [c]) = some (ns ++ [⟨r.conclusion, r, refs⟩]) ∧
    AnnotatedLJChecker.checkFrom (ns ++ [⟨r.conclusion, r, refs⟩]) ([] : List (Judgment ℒₒᵣ)) =
      some (ks ++ [r.conclusion]) ∧
    getElem? (ks ++ [r.conclusion]) rawNs.length = some r.conclusion := by
  have hlen : ks.length = rawNs.length := by
    simpa [parseList_length hparse] using checkFrom_length hks
  have hv : AnnotatedLJChecker.validNode ks ⟨r.conclusion, r, refs⟩ = true := by
    simp [AnnotatedLJChecker.validNode, hrefs]
  refine ⟨parseList_snoc decodeNode rawNs c hparse hd, ?_, by rw [← hlen]; simp⟩
  rw [checkFrom_append, hks]; simp [AnnotatedLJChecker.checkFrom, hv]

private theorem emitRaw0_spec {acc : List Nat} {c : Nat} (r : AnnotatedLJChecker.Rule ℒₒᵣ)
    {j : Judgment ℒₒᵣ}
    (hd : decodeNode c = some ⟨r.conclusion, r, []⟩ := by
      apply decodeNode_rawNodeCode
      · delta decodeRule; rw [node_ite_zero, node_tag, node_fields]; (conv_lhs => whnf); try simp
      · simp [Rule.conclusion])
    (hp : r.premises = [] := by rfl)
    (hc : r.conclusion = j := by rfl) :
    AnnotateRawSpec acc (acc ++ [c], acc.length) j := fun ns ks hparse hks => by
  obtain ⟨hp', hchk, hget⟩ := append_raw_node hparse hks c r [] hd (by simp [hp])
  exact ⟨[c], _, _, rfl, hp', hchk, hc ▸ hget⟩

private theorem emitRaw1_spec {acc : List Nat} {s₁ : List Nat × Nat} {c : Nat}
    (r : AnnotatedLJChecker.Rule ℒₒᵣ) {j₁ j : Judgment ℒₒᵣ}
    (ih₁ : AnnotateRawSpec acc s₁ j₁)
    (hd : decodeNode c = some ⟨r.conclusion, r, [s₁.2]⟩ := by
      apply decodeNode_rawNodeCode
      · delta decodeRule; rw [node_ite_zero, node_tag, node_fields]; (conv_lhs => whnf); simp
      · simp [Rule.conclusion, ← Multiset.coe_add])
    (hp : r.premises = [j₁] := by
      simp [Rule.premises, Multiset.atom_eq_singleton, Multiset.insert_eq_cons, ← Multiset.singleton_add])
    (hc : r.conclusion = j := by simp [Rule.conclusion, Multiset.atom_eq_singleton]) :
    AnnotateRawSpec acc (s₁.1 ++ [c], s₁.1.length) j := fun ns ks hparse hks => by
  obtain ⟨ext₁, ns₁, ks₁, he₁, hp₁, hks₁, hg₁⟩ := ih₁ ns ks hparse hks
  obtain ⟨hp', hchk, hget⟩ := append_raw_node hp₁ hks₁ c r [s₁.2] hd (by simp [hp, hg₁])
  exact ⟨ext₁ ++ [c], _, _, by simp [he₁, List.append_assoc], hp', hchk, hc ▸ hget⟩

private theorem emitRaw2_spec {acc : List Nat} {s₁ s₂ : List Nat × Nat} {c : Nat}
    (r : AnnotatedLJChecker.Rule ℒₒᵣ) {j₁ j₂ j : Judgment ℒₒᵣ}
    (ih₁ : AnnotateRawSpec acc s₁ j₁) (ih₂ : AnnotateRawSpec s₁.1 s₂ j₂)
    (hd : decodeNode c = some ⟨r.conclusion, r, [s₁.2, s₂.2]⟩ := by
      apply decodeNode_rawNodeCode
      · delta decodeRule; rw [node_ite_zero, node_tag, node_fields]; (conv_lhs => whnf); simp
      · simp [Rule.conclusion, ← Multiset.coe_add, add_assoc])
    (hp : r.premises = [j₁, j₂] := by simp [Rule.premises, Multiset.atom_eq_singleton])
    (hc : r.conclusion = j := by simp [Rule.conclusion, Multiset.atom_eq_singleton]) :
    AnnotateRawSpec acc (s₂.1 ++ [c], s₂.1.length) j := fun ns ks hparse hks => by
  obtain ⟨ext₁, ns₁, ks₁, he₁, hp₁, hks₁, hg₁⟩ := ih₁ ns ks hparse hks
  obtain ⟨ext₂, ns₂, ks₂, he₂, hp₂, hks₂, hg₂⟩ := ih₂ ns₁ ks₁ hp₁ hks₁
  obtain ⟨nsExt, rfl⟩ := parseList_append_inv hp₁ (he₂ ▸ hp₂)
  have htail : AnnotatedLJChecker.checkFrom nsExt ks₁ = some ks₂ := by
    rw [checkFrom_append, hks₁, Option.bind_some] at hks₂; exact hks₂
  obtain ⟨hp', hchk, hget⟩ := append_raw_node hp₂ hks₂ c r [s₁.2, s₂.2] hd
    (by simp [hp, checkFrom_prefix htail hg₁, hg₂])
  exact ⟨ext₁ ++ ext₂ ++ [c], _, _, by simp [he₁, he₂, List.append_assoc], hp', hchk, hc ▸ hget⟩

theorem annotateFrom_spec {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ}
    (d : Γ ⊢ᴸᴶ¹ Ξ) (acc : List Nat) :
    AnnotateRawSpec acc (annotateFrom acc d) (Γ, Ξ) := by
  induction d generalizing acc with
  | identity R v => exact emitRaw0_spec (.identity (.rel R v))
  | @cut φ _ _ Ξ d₁ d₂ ih₁ ih₂ =>
      exact emitRaw2_spec (.cut ↑d₁.traversal.toList ↑d₂.traversal.remove.toList φ Ξ) (ih₁ acc) (ih₂ _)
  | @contraction _ Ξ φ d₁ ih₁ =>
      exact emitRaw1_spec (.contraction ↑(LJ.Derivation.contraction d₁).traversal.remove.toList φ Ξ) (ih₁ acc)
  | @weakening _ Ξ φ d₁ ih₁ =>
      exact emitRaw1_spec (.weakening ↑d₁.traversal.toList φ Ξ) (ih₁ acc)
  | @weakeningRight _ φ d₁ ih₁ =>
      exact emitRaw1_spec (.weakeningRight ↑d₁.traversal.toList φ) (ih₁ acc)
  | verum => exact emitRaw0_spec .verum
  | falsum => exact emitRaw0_spec .falsum
  | @positiveImply _ φ ψ d₁ ih₁ =>
      exact emitRaw1_spec (.positiveImply ↑d₁.traversal.remove.toList φ ψ) (ih₁ acc)
  | @negativeImply _ _ Ξ φ ψ d₁ d₂ ih₁ ih₂ =>
      exact emitRaw2_spec (.negativeImply ↑d₁.traversal.toList ↑d₂.traversal.remove.toList φ ψ Ξ) (ih₁ acc) (ih₂ _)
  | @positiveAnd _ φ ψ d₁ d₂ ih₁ ih₂ =>
      exact emitRaw2_spec (.positiveAnd ↑d₁.traversal.toList φ ψ) (ih₁ acc) (ih₂ _)
  | @negativeAnd _ Ξ φ ψ d₁ ih₁ =>
      exact emitRaw1_spec (.negativeAnd ↑(LJ.Derivation.negativeAnd d₁).traversal.remove.toList φ ψ Ξ) (ih₁ acc)
  | @positiveOrLeft _ φ ψ d₁ ih₁ =>
      exact emitRaw1_spec (.positiveOrLeft ↑d₁.traversal.toList φ ψ) (ih₁ acc)
  | @positiveOrRight _ φ ψ d₁ ih₁ =>
      exact emitRaw1_spec (.positiveOrRight ↑d₁.traversal.toList φ ψ) (ih₁ acc)
  | @negativeOr _ Ξ φ ψ d₁ d₂ ih₁ ih₂ =>
      exact emitRaw2_spec (.negativeOr ↑d₁.traversal.remove.toList φ ψ Ξ) (ih₁ acc) (ih₂ _)
  | @positiveForall _ φ d₁ ih₁ =>
      exact emitRaw1_spec (.positiveForall ↑(LJ.Derivation.positiveForall d₁).traversal.toList φ) (ih₁ acc)
  | @negativeForall _ Ξ φ t d₁ ih₁ =>
      exact emitRaw1_spec (.negativeForall ↑d₁.traversal.remove.toList φ t Ξ) (ih₁ acc)
  | @positiveExists _ φ t d₁ ih₁ =>
      exact emitRaw1_spec (.positiveExists ↑d₁.traversal.toList φ t) (ih₁ acc)
  | @negativeExists _ Ξ φ d₁ ih₁ =>
      exact emitRaw1_spec (.negativeExists ↑(LJ.Derivation.negativeExists d₁).traversal.remove.toList φ Ξ) (ih₁ acc)

/-- Peel outer `∀¹` (`node 5 [_]`) constructors from an encoded intuitionistic formula. -/
def peelForallCode : Nat → Nat × Nat
  | 0 => (0, 0)
  | d + 1 =>
    if d.unpair.1 == 5 && (NumericIntuitionisticSyntax.fields d).length == 1 then
      let p := peelForallCode (NumericIntuitionisticSyntax.arg d 0)
      (p.1 + 1, p.2)
    else (0, d + 1)
termination_by e => e
decreasing_by exact Nat.lt_succ_of_le (NumericIntuitionisticSyntax.arg_le d 0)

private theorem peelForallCode_closeCode {m : Nat} (hm : peelForallCode m = (0, m)) :
    ∀ n : Nat, peelForallCode (closeCode n m) = (n, m)
  | 0 => hm
  | n + 1 => by
      have hstep : closeCode (n + 1) m = NumericIntuitionisticSyntax.node 5 [closeCode n m] :=
        Function.iterate_succ_apply' (fun a => NumericIntuitionisticSyntax.node 5 [a]) n m
      rw [hstep]
      simp [NumericIntuitionisticSyntax.node, peelForallCode, NumericIntuitionisticSyntax.fields,
        NumericIntuitionisticSyntax.arg, peelForallCode_closeCode hm n]

private def extractIndBodyCode (m : Nat) : Nat :=
  NumericIntuitionisticSyntax.arg
    (NumericIntuitionisticSyntax.arg (NumericIntuitionisticSyntax.arg (m - 1) 1 - 1) 1 - 1) 0

private theorem peelForallCode_inductionCode {n : Nat} (body : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    peelForallCode (NumericIntuitionisticSyntax.toNat (∀¹* boundedSuccInd body)) =
      (n, inductionBodyCode n (NumericIntuitionisticSyntax.toNat body)) := by
  have heq : NumericIntuitionisticSyntax.toNat (∀¹* boundedSuccInd body) =
      closeCode n (inductionBodyCode n (NumericIntuitionisticSyntax.toNat body)) :=
    (inductionCode_encode body).symm
  rw [heq]
  apply peelForallCode_closeCode
  simp [inductionBodyCode, NumericIntuitionisticSyntax.node, peelForallCode]

private theorem extractIndBodyCode_inductionBodyCode (n e : Nat) :
    extractIndBodyCode (inductionBodyCode n e) = e := by
  simp [extractIndBodyCode, inductionBodyCode, NumericIntuitionisticSyntax.node,
    NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields]

/-- Computable 26-base + parameterized-induction tag extractor for `StandardRoot.Heyting`. -/
def findHeytingAxiomTag (E : Sentenceᵢ ℒₒᵣ) : Option AxiomTag :=
  match NumericFormulaAxioms.baseTags.find?
      (fun b => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base b)) ==
        NumericIntuitionisticSyntax.toNat E) with
  | some b => some (.base b)
  | none =>
    let p := peelForallCode (NumericIntuitionisticSyntax.toNat E)
    let e := extractIndBodyCode p.2
    match NumericIntuitionisticSyntax.ofNat (ξ := Empty) (p.1 + 1) e with
    | some body =>
      if NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.induction p.1 body)) ==
          NumericIntuitionisticSyntax.toNat E then
        some (.induction p.1 body)
      else none
    | none => none

theorem findHeytingAxiomTag_sound {E : Sentenceᵢ ℒₒᵣ} {tag : AxiomTag}
    (h : findHeytingAxiomTag E = some tag) : tag.formula = E := by
  unfold findHeytingAxiomTag at h
  cases hf : NumericFormulaAxioms.baseTags.find?
      (fun b => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base b)) ==
        NumericIntuitionisticSyntax.toNat E) with
  | some b =>
    rw [hf] at h
    injection h with htag; subst htag
    have hb := List.find?_some (p := fun x =>
      NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base x)) ==
        NumericIntuitionisticSyntax.toNat E) hf
    exact Encodable.encode_injective (eq_of_beq hb)
  | none =>
    rw [hf] at h
    dsimp only at h
    split at h <;> [skip; simp at h]
    split at h <;> [skip; simp at h]
    rename_i body heq
    injection h with htag; subst htag
    exact Encodable.encode_injective (eq_of_beq heq)

private theorem mem_baseTags (b : BaseTag) : b ∈ NumericFormulaAxioms.baseTags := by
  cases b with
  | funcExt f => cases f <;> simp [baseTags]
  | relExt r => cases r <;> simp [baseTags]
  | _ => simp [baseTags]

private theorem exists_baseTag_of_peanoMinus {B : ArithmeticSentence} (hB : B ∈ PeanoMinus) :
    ∃ b ∈ NumericFormulaAxioms.baseTags, b.formula = B := by
  refine have ⟨b, hb⟩ : ∃ b : BaseTag, b.formula = B := ?_; ⟨b, mem_baseTags b, hb⟩
  cases hB with
  | equal _ h =>
    cases h with
    | refl => exact ⟨.eqRefl, rfl⟩ | symm => exact ⟨.eqSymm, rfl⟩ | trans => exact ⟨.eqTrans, rfl⟩
    | funcExt f => cases f <;> [exact ⟨.funcExt .zero, rfl⟩; exact ⟨.funcExt .one, rfl⟩;
        exact ⟨.funcExt .add, rfl⟩; exact ⟨.funcExt .mul, rfl⟩]
    | relExt r => cases r <;> [exact ⟨.relExt .eq, rfl⟩; exact ⟨.relExt .lt, rfl⟩]
  | addZero => exact ⟨.addZero, rfl⟩ | addAssoc => exact ⟨.addAssoc, rfl⟩
  | addComm => exact ⟨.addComm, rfl⟩ | addEqOfLt => exact ⟨.addEqOfLt, rfl⟩
  | zeroLe => exact ⟨.zeroLe, rfl⟩ | zeroLtOne => exact ⟨.zeroLtOne, rfl⟩
  | oneLeOfZeroLt => exact ⟨.oneLeOfZeroLt, rfl⟩ | addLtAdd => exact ⟨.addLtAdd, rfl⟩
  | mulZero => exact ⟨.mulZero, rfl⟩ | mulOne => exact ⟨.mulOne, rfl⟩
  | mulAssoc => exact ⟨.mulAssoc, rfl⟩ | mulComm => exact ⟨.mulComm, rfl⟩
  | mulLtMul => exact ⟨.mulLtMul, rfl⟩ | distr => exact ⟨.distr, rfl⟩
  | ltIrrefl => exact ⟨.ltIrrefl, rfl⟩ | ltTrans => exact ⟨.ltTrans, rfl⟩
  | ltTri => exact ⟨.ltTri, rfl⟩

theorem findHeytingAxiomTag_complete {E : Sentenceᵢ ℒₒᵣ} (hE : E ∈ StandardRoot.Heyting) :
    ∃ tag : AxiomTag, findHeytingAxiomTag E = some tag ∧ tag.formula = E := by
  cases hf : findHeytingAxiomTag E with
  | some tag => exact ⟨tag, rfl, findHeytingAxiomTag_sound hf⟩
  | none =>
    exfalso
    unfold findHeytingAxiomTag at hf
    rcases hE with ⟨B, hB, rfl⟩ | ⟨n, body, rfl⟩
    · obtain ⟨b, hb, hbf⟩ := exists_baseTag_of_peanoMinus hB
      cases hfind : NumericFormulaAxioms.baseTags.find?
          (fun x => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base x)) ==
            NumericIntuitionisticSyntax.toNat (intuitionisticReading B)) with
      | some _ => simp [hfind] at hf
      | none =>
        have hnot := (List.find?_eq_none.mp hfind) b hb
        simp [AxiomTag.formula, hbf] at hnot
    · cases hfind : NumericFormulaAxioms.baseTags.find?
          (fun x => NumericIntuitionisticSyntax.toNat (AxiomTag.formula (.base x)) ==
            NumericIntuitionisticSyntax.toNat (∀¹* boundedSuccInd body)) with
      | some _ => simp [hfind] at hf
      | none =>
        rw [hfind] at hf
        dsimp only at hf
        rw [peelForallCode_inductionCode body] at hf
        dsimp only at hf
        rw [extractIndBodyCode_inductionBodyCode, NumericIntuitionisticSyntax.ofNat_toNat] at hf
        simp [AxiomTag.formula] at hf

/-- Computably recover `A : Sentenceᵢ ℒₒᵣ` from `Rewriting.emb A : Propositionᵢ ℒₒᵣ`. -/
def unembedSentence? (P : Propositionᵢ ℒₒᵣ) : Option (Sentenceᵢ ℒₒᵣ) :=
  NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 (NumericIntuitionisticSyntax.toNat P)

@[simp] theorem unembedSentence?_emb (A : Sentenceᵢ ℒₒᵣ) :
    unembedSentence? (Rewriting.emb A) = some A := by
  have he : NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Propositionᵢ ℒₒᵣ) =
      NumericIntuitionisticSyntax.toNat A := formula_encode_emb A
  simp [unembedSentence?, he]

private theorem filterMap_unembedSentence? :
    ∀ {l : List (Propositionᵢ ℒₒᵣ)} {M : Multiset (Sentenceᵢ ℒₒᵣ)},
      (∀ P ∈ l, P ∈ M.map Rewriting.emb) →
      (l.filterMap unembedSentence?).map Rewriting.emb = l ∧
      ∀ a ∈ l.filterMap unembedSentence?, a ∈ M
  | [], _, _ => ⟨rfl, by simp⟩
  | P :: ps, M, hmem => by
      obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.mp (hmem P List.mem_cons_self)
      obtain ⟨hmap, hall⟩ := filterMap_unembedSentence? (M := M)
        fun Q hQ => hmem Q (List.mem_cons_of_mem _ hQ)
      refine ⟨by simp [hmap], ?_⟩
      intro b hb
      simp only [List.filterMap_cons, unembedSentence?_emb] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hA
      · exact hall b hb'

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

private theorem filterMap_findHeytingAxiomTag :
    ∀ {axs : List (Sentenceᵢ ℒₒᵣ)},
      (∀ A ∈ axs, A ∈ StandardRoot.Heyting) →
      (axs.filterMap findHeytingAxiomTag).map AxiomTag.formula = axs
  | [], _ => rfl
  | A :: as, hmem => by
      obtain ⟨tag, htag, hform⟩ := findHeytingAxiomTag_complete (hmem A List.mem_cons_self)
      have ih := filterMap_findHeytingAxiomTag fun B hB => hmem B (List.mem_cons_of_mem _ hB)
      simp [htag, hform, ih]

/-- Computable encoder mapping any `StandardRoot.Heyting.Proof E` to a validated raw
numerical proof code `q : Nat` (zero `Multiset.toList`, zero `Classical.choice`). -/
def encodeHeytingProof {E : Sentenceᵢ ℒₒᵣ} (d : StandardRoot.Heyting.Proof E) : Nat :=
  let axs := d.derivation.traversal.toList.filterMap unembedSentence?
  let tags := axs.filterMap findHeytingAxiomTag
  let s := annotateFrom [] d.derivation
  NumericIntuitionisticSyntax.listCode
    [NumericIntuitionisticSyntax.listCode (tags.map axiomCode),
     NumericIntuitionisticSyntax.listCode s.1,
     s.2]

theorem validHeytingProof_encodeHeytingProof {E : Sentenceᵢ ℒₒᵣ}
    (d : StandardRoot.Heyting.Proof E) :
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
  rw [show NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 (NumericIntuitionisticSyntax.toNat E) =
      some E from NumericIntuitionisticSyntax.ofNat_toNat E, hdec]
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
    StandardRoot.Heyting ⊢ E ↔
      ∃ q : Nat, validHeytingProof (NumericIntuitionisticSyntax.toNat E) q = true :=
  ⟨fun ⟨d⟩ => ⟨encodeHeytingProof d, validHeytingProof_encodeHeytingProof d⟩,
   fun ⟨_, hq⟩ => validHeytingProof_sound hq⟩

/-! ## 3. Direct Computable `Primrec` Syntax/Proof Wrappers and `ProofCoding` Instantiation -/

/-- Primitive-recursive code of the numeral term `(↑n : SyntacticTerm ℒₒᵣ)`. -/
def numeralTermCode (n : Nat) : Nat :=
  PNP.ReifiedPartrec.evalAST numeralCodeAST n

@[primrec] theorem numeralTermCode_primrec : Primrec numeralTermCode :=
  PNP.ReifiedPartrec.evalAST_primrec numeralCodeAST

theorem numeralTermCode_eq_encode (n : Nat) :
    numeralTermCode n = Encodable.encode ((↑n : SyntacticTerm ℒₒᵣ)) := by
  rw [numeralTermCode, evalAST_numeralCodeAST,
    ← FFL.FirstOrder.Semiterm.quote_eq_encode_standard ((↑n : SyntacticTerm ℒₒᵣ))]
  simp [FFL.FirstOrder.Semiterm.quote_def, Bootstrapping.Arithmetic.typedNumeral]

/-- Validating primitive-recursive numeral substitution on intuitionistic 1-variable matrices:
returns `0` on malformed codes (`ofNat 1 a = none`) and `toNat (A/[↑n])` on valid codes. -/
def substNumeralHeytingNat (a n : Nat) : Nat :=
  let z := NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 a
  if z = 0 then 0 else NumericFormulaOperations.substCode [numeralTermCode n] (z - 1)

@[primrec] theorem substNumeralHeytingNat_primrec : Primrec₂ substNumeralHeytingNat := by
  have hz : Primrec fun p : Nat × Nat => NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 p.1 :=
    (primrec_normalized (ζ := Empty)).comp (Primrec.const 1) Primrec.fst
  have hsub : Primrec fun p : Nat × Nat =>
      NumericFormulaOperations.substCode [numeralTermCode p.2]
        (NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 p.1 - 1) :=
    NumericFormulaOperations.substCode_primrec.comp
      (Primrec.list_cons.comp (numeralTermCode_primrec.comp Primrec.snd) (Primrec.const []))
      (Primrec.nat_sub.comp hz (Primrec.const 1))
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0) hsub

@[simp] theorem substNumeralHeytingNat_malformed {a n : Nat}
    (ha : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 1 a = none) :
    substNumeralHeytingNat a n = 0 := by
  simp [substNumeralHeytingNat, NumericIntuitionisticSyntax.normalized, ha]

theorem substNumeralHeytingNat_of_decode {a n : Nat} {A : Semisentenceᵢ ℒₒᵣ 1}
    (ha : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 1 a = some A) :
    substNumeralHeytingNat a n =
      NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  have hz : NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 a =
      NumericIntuitionisticSyntax.toNat A + 1 := by
    simp [NumericIntuitionisticSyntax.normalized, ha]
  rw [substNumeralHeytingNat, hz]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, numeralTermCode_eq_encode]
  have hs := NumericFormulaOperations.substCode_encode ![(↑n : SyntacticTerm ℒₒᵣ)]
    (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)
  have hembA : encode (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1) =
      NumericIntuitionisticSyntax.toNat A := formula_encode_emb A
  have hembSub : encode ((Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)/[(↑n : SyntacticTerm ℒₒᵣ)]) =
      NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
    have hrw : (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)/[(↑n : SyntacticTerm ℒₒᵣ)] =
        Rewriting.emb (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
      simpa using (Rewriting.emb_subst_eq_subst_coe₁ A (↑n : ClosedTerm ℒₒᵣ)).symm
    rw [hrw]
    exact formula_encode_emb _
  simpa [List.ofFn_succ, List.ofFn_zero, hembA, hembSub] using hs

@[simp] theorem substNumeralHeytingNat_toNat (A : Semisentenceᵢ ℒₒᵣ 1) (n : Nat) :
    substNumeralHeytingNat (NumericIntuitionisticSyntax.toNat A) n =
      NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)]) :=
  substNumeralHeytingNat_of_decode (NumericIntuitionisticSyntax.ofNat_toNat A)

/-- Validating primitive-recursive universal closure on `Semisentenceᵢ ℒₒᵣ k` codes (`0` if malformed). -/
def closeHeytingNat (k a : Nat) : Nat :=
  let z := NumericIntuitionisticSyntax.normalized (ζ := Empty) k a
  if z = 0 then 0 else NumericFormulaAxioms.closeCode k (z - 1)

@[primrec] theorem closeHeytingNat_primrec : Primrec₂ closeHeytingNat := by
  have hz : Primrec₂ (NumericIntuitionisticSyntax.normalized (ζ := Empty)) :=
    primrec_normalized (ζ := Empty)
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0)
    (NumericFormulaAxioms.closeCode_primrec.comp Primrec.fst (Primrec.nat_sub.comp hz (Primrec.const 1)))

@[simp] theorem closeHeytingNat_toNat {k : Nat} (A : Semisentenceᵢ ℒₒᵣ k) :
    closeHeytingNat k (NumericIntuitionisticSyntax.toNat A) =
      NumericIntuitionisticSyntax.toNat (∀¹* A) := by
  simpa [closeHeytingNat, NumericIntuitionisticSyntax.normalized] using closeCode_encode A

/-- Validating primitive-recursive universal closure on classical `ArithmeticSemisentence k` codes. -/
def closePeanoNat (k φ : Nat) : Nat :=
  let z := classicalEntry (ζ := Empty) k φ
  if z = 0 then 0 else PNP.ReifiedPartrec.evalAST qqAllsAST (Nat.pair (z - 1) k)

@[primrec] theorem closePeanoNat_primrec : Primrec₂ closePeanoNat := by
  have hz : Primrec₂ (classicalEntry (ζ := Empty)) := primrec_classicalEntry (ζ := Empty)
  have hqq : Primrec fun p : Nat × Nat =>
      PNP.ReifiedPartrec.evalAST qqAllsAST (Nat.pair (classicalEntry (ζ := Empty) p.1 p.2 - 1) p.1) :=
    (PNP.ReifiedPartrec.evalAST_primrec qqAllsAST).comp
      (Primrec₂.natPair.comp (Primrec.nat_sub.comp hz (Primrec.const 1)) Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0) hqq

theorem closePeanoNat_encode {k : Nat} (A : ArithmeticSemisentence k) :
    closePeanoNat k (Encodable.encode A) = Encodable.encode (∀¹* A) := by
  have hshift : ∀ p r : Nat, (qqAlls (^∀ p) r : Nat) = ^∀ (qqAlls p r : Nat) := by
    intro p r
    induction r with
    | zero => simp
    | succ r ihr => simp [show (r + 1 : Nat) = (r : Nat) + 1 from rfl, qqAlls_succ, ihr]
  have hall : ∀ {m : Nat} (B : ArithmeticSemisentence m),
      (qqAlls (Encodable.encode B) m : Nat) = Encodable.encode (∀¹* B) := by
    intro m
    induction m with
    | zero => intro B; simp
    | succ m ih =>
      intro B
      rw [allClosure_succ, ← ih (∀¹ B)]
      have h1 : Encodable.encode (∀¹ B) = (^∀ (Encodable.encode B) : Nat) := by
        simp [Semiformula.encode_all, ← Semiformula.encode_eq_toNat, qqAll, nat_pair_eq]
      rw [h1, hshift]
      exact qqAlls_succ (Encodable.encode B) m
  simp [closePeanoNat, classicalEntry, evalAST_qqAllsAST, hall A]

/-- Validating primitive-recursive negative translation `A ↦ Aᴺ` (`0` on malformed codes,
`toNat Aᴺ + 1` on valid classical sentence codes). -/
def negTranslateNat (φ : Nat) : Nat :=
  NumericFormulaTemplates.translateParsed (ζ := Empty) true 0 φ

@[primrec] theorem negTranslateNat_primrec : Primrec negTranslateNat :=
  (primrec_translateParsed (ζ := Empty)).comp
    ((Primrec.const true).pair ((Primrec.const 0).pair Primrec.id))

theorem negTranslateNat_eq (φ : Nat) :
    negTranslateNat φ =
      Encodable.encode ((decode φ : Option ArithmeticSentence).map
        (Semiformula.doubleNegation : ArithmeticSentence → Sentenceᵢ ℒₒᵣ)) := by
  have htr : NumericFormulaTemplates.translated (ξ := Empty) (n := 0) true =
      (Semiformula.doubleNegation : ArithmeticSentence → Sentenceᵢ ℒₒᵣ) := rfl
  simpa [negTranslateNat, htr] using
    NumericFormulaTemplates.translateParsed_eq (ζ := Empty) (n := 0) true φ

/-- Validating primitive-recursive faithful reading `A ↦ intuitionisticReading A` (`0` if malformed,
`toNat (intuitionisticReading A) + 1` if valid). -/
def faithfulReadNat (φ : Nat) : Nat :=
  NumericFormulaTemplates.translateParsed (ζ := Empty) false 0 φ

@[primrec] theorem faithfulReadNat_primrec : Primrec faithfulReadNat :=
  (primrec_translateParsed (ζ := Empty)).comp
    ((Primrec.const false).pair ((Primrec.const 0).pair Primrec.id))

theorem faithfulReadNat_eq (φ : Nat) :
    faithfulReadNat φ =
      Encodable.encode ((decode φ : Option ArithmeticSentence).map intuitionisticReading) := by
  have htr : NumericFormulaTemplates.translated (ξ := Empty) (n := 0) false =
      (intuitionisticReading : ArithmeticSentence → Sentenceᵢ ℒₒᵣ) := rfl
  simpa [faithfulReadNat, htr] using
    NumericFormulaTemplates.translateParsed_eq (ζ := Empty) (n := 0) false φ

/-- Primitive-recursive code-level HA-to-PA `classicalReading` on canonical `Semiformulaᵢ` codes. -/
def classicalReadCode : Nat → Nat
  | 0 => 0
  | d + 1 =>
    if d.unpair.1 = 0 then Nat.pair 3 0 + 1
    else if d.unpair.1 = 1 then
      Nat.pair 0 (Nat.pair 2 (Nat.pair (NumericIntuitionisticSyntax.arg d 0)
        (NumericIntuitionisticSyntax.listCode
          [NumericIntuitionisticSyntax.arg d 1, NumericIntuitionisticSyntax.arg d 2]))) + 1
    else if d.unpair.1 = 2 then
      Nat.pair 4 (Nat.pair (classicalReadCode (NumericIntuitionisticSyntax.arg d 0))
        (classicalReadCode (NumericIntuitionisticSyntax.arg d 1))) + 1
    else if d.unpair.1 = 3 then
      Nat.pair 5 (Nat.pair (classicalReadCode (NumericIntuitionisticSyntax.arg d 0))
        (classicalReadCode (NumericIntuitionisticSyntax.arg d 1))) + 1
    else if d.unpair.1 = 4 then
      PNP.ReifiedPartrec.evalAST impCodeAST
        (Nat.pair (classicalReadCode (NumericIntuitionisticSyntax.arg d 0))
          (classicalReadCode (NumericIntuitionisticSyntax.arg d 1)))
    else if d.unpair.1 = 5 then
      Nat.pair 6 (classicalReadCode (NumericIntuitionisticSyntax.arg d 0)) + 1
    else if d.unpair.1 = 6 then
      Nat.pair 7 (classicalReadCode (NumericIntuitionisticSyntax.arg d 0)) + 1
    else 0
termination_by e => e
decreasing_by all_goals exact Nat.lt_succ_of_le (NumericIntuitionisticSyntax.arg_le d _)

private def classicalReadStep (T : List Nat) : Nat :=
  if T.length = 0 then 0 else
    let d := T.length - 1
    let a0 := T.getD (NumericIntuitionisticSyntax.arg d 0) 0
    let a1 := T.getD (NumericIntuitionisticSyntax.arg d 1) 0
    if d.unpair.1 = 0 then Nat.pair 3 0 + 1
    else if d.unpair.1 = 1 then
      Nat.pair 0 (Nat.pair 2 (Nat.pair (NumericIntuitionisticSyntax.arg d 0)
        (NumericIntuitionisticSyntax.listCode
          [NumericIntuitionisticSyntax.arg d 1, NumericIntuitionisticSyntax.arg d 2]))) + 1
    else if d.unpair.1 = 2 then Nat.pair 4 (Nat.pair a0 a1) + 1
    else if d.unpair.1 = 3 then Nat.pair 5 (Nat.pair a0 a1) + 1
    else if d.unpair.1 = 4 then PNP.ReifiedPartrec.evalAST impCodeAST (Nat.pair a0 a1)
    else if d.unpair.1 = 5 then Nat.pair 6 a0 + 1
    else if d.unpair.1 = 6 then Nat.pair 7 a0 + 1
    else 0

@[primrec] theorem classicalReadCode_primrec : Primrec classicalReadCode := by
  have himp := PNP.ReifiedPartrec.evalAST_primrec impCodeAST
  have hs : Primrec classicalReadStep := by
    unfold classicalReadStep
    repeat' first | apply Primrec.ite | exact himp.comp (by primrec) | primrec
  have htab : ∀ e, classicalReadStep ((List.range e).map classicalReadCode) = classicalReadCode e := by
    intro e
    cases e with
    | zero => simp [classicalReadStep, classicalReadCode]
    | succ d =>
      have h0 : NumericIntuitionisticSyntax.arg d 0 < d + 1 :=
        Nat.lt_succ_of_le (NumericIntuitionisticSyntax.arg_le d 0)
      have h1 : NumericIntuitionisticSyntax.arg d 1 < d + 1 :=
        Nat.lt_succ_of_le (NumericIntuitionisticSyntax.arg_le d 1)
      have hg0 : ((List.range (d + 1)).map classicalReadCode).getD
          (NumericIntuitionisticSyntax.arg d 0) 0 =
          classicalReadCode (NumericIntuitionisticSyntax.arg d 0) := by
        simp [List.getD, List.getElem?_range h0]
      have hg1 : ((List.range (d + 1)).map classicalReadCode).getD
          (NumericIntuitionisticSyntax.arg d 1) 0 =
          classicalReadCode (NumericIntuitionisticSyntax.arg d 1) := by
        simp [List.getD, List.getElem?_range h1]
      simp only [classicalReadStep, List.length_map, List.length_range, Nat.add_one_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, hg0, hg1]
      conv_rhs => unfold classicalReadCode
  exact (Primrec.nat_strong_rec (fun (_ : Unit) e => classicalReadCode e)
    (g := fun _ T => some (classicalReadStep T))
    (Primrec.option_some.comp (hs.comp Primrec.snd))
    (fun _ e => congrArg some (htab e))).comp (Primrec.const ()) Primrec.id

theorem classicalReadCode_toNat {n : Nat} (E : Semisentenceᵢ ℒₒᵣ n) :
    classicalReadCode (NumericIntuitionisticSyntax.toNat E) =
      Encodable.encode (classicalReading E) := by
  induction E using Semiformulaᵢ.rec' with
  | hFalsum =>
      simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
        classicalReadCode, classicalReading, Semiformula.encode_falsum]
  | hRel r v =>
      cases r <;> {
        have hvec : NumericIntuitionisticSyntax.listCode [encode (v 0), encode (v 1)] =
            Matrix.vecToNat (fun i : Fin 2 => encode (v i)) := by
          simpa [List.ofFn_succ, List.ofFn_zero] using
            NumericTermOperations.listCode_ofFn (fun i : Fin 2 => encode (v i))
        simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
          NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields,
          classicalReadCode, classicalReading, Semiformula.encode_rel, hvec]
        rfl
      }
  | hAnd A B ihA ihB =>
      simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
        NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields,
        classicalReadCode, classicalReading, Semiformula.encode_and,
        ← Semiformula.encode_eq_toNat, ihA, ihB]
  | hOr A B ihA ihB =>
      simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
        NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields,
        classicalReadCode, classicalReading, Semiformula.encode_or,
        ← Semiformula.encode_eq_toNat, ihA, ihB]
  | hImp A B ihA ihB =>
      have himp : Bootstrapping.imp ℒₒᵣ (encode (classicalReading A)) (encode (classicalReading B)) =
          encode (classicalReading A 🡒 classicalReading B) := by
        rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat,
          ← Sentence.quote_eq_encode_nat (σ := classicalReading A 🡒 classicalReading B)]
        simp [Sentence.quote_eq]
      simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
        NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields,
        classicalReadCode, classicalReading, evalAST_impCodeAST, ihA, ihB, himp]
  | hAll A ih =>
      simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
        NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields,
        classicalReadCode, classicalReading, Semiformula.encode_all,
        ← Semiformula.encode_eq_toNat, ih]
  | hExs A ih =>
      simp [NumericIntuitionisticSyntax.toNat, NumericIntuitionisticSyntax.node,
        NumericIntuitionisticSyntax.arg, NumericIntuitionisticSyntax.fields,
        classicalReadCode, classicalReading, Semiformula.encode_ex,
        ← Semiformula.encode_eq_toNat, ih]

/-- Validating primitive-recursive HA-to-PA formula translation (`0` on malformed codes,
`encode (classicalReading E) + 1` on valid `Sentenceᵢ ℒₒᵣ` codes). -/
def classicalReadNat (ψ : Nat) : Nat :=
  let z := NumericIntuitionisticSyntax.normalized (ζ := Empty) 0 ψ
  if z = 0 then 0 else classicalReadCode (z - 1) + 1

@[primrec] theorem classicalReadNat_primrec : Primrec classicalReadNat := by
  have hz : Primrec fun ψ : Nat => NumericIntuitionisticSyntax.normalized (ζ := Empty) 0 ψ :=
    (primrec_normalized (ζ := Empty)).comp (Primrec.const 0) Primrec.id
  exact Primrec.ite (Primrec.eq.comp hz (Primrec.const 0)) (Primrec.const 0)
    (Primrec.succ.comp (classicalReadCode_primrec.comp (Primrec.nat_sub.comp hz (Primrec.const 1))))

theorem classicalReadNat_eq (ψ : Nat) :
    classicalReadNat ψ =
      Encodable.encode ((NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 ψ).map classicalReading) := by
  cases h : NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 ψ with
  | none => simp [classicalReadNat, NumericIntuitionisticSyntax.normalized, h]
  | some E => simp [classicalReadNat, NumericIntuitionisticSyntax.normalized, h, classicalReadCode_toNat]

/-- Primitive-recursive numerical existential-introduction wrapper on `validHeytingProof` codes:
appends one `Rule.positiveExists` node on valid proof codes of `A/[↑w]`, and returns `0` otherwise. -/
def existsIntroHeytingNat (a w q : Nat) : Nat :=
  if sentenceOk 1 a && validHeytingProof (substNumeralHeytingNat a w) q then
    let l := Nat.natToList q
    let ax := l.getD 0 0
    let ns := Nat.natToList (l.getD 1 0)
    let rIdx := l.getD 2 0
    let ctxCode := NumericIntuitionisticSyntax.listCode (axiomCodes (Nat.natToList ax))
    let bodyCode := NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 a - 1
    let newNode := NumericIntuitionisticSyntax.listCode
      [NumericIntuitionisticSyntax.listCode
         [ctxCode, NumericIntuitionisticSyntax.node 6 [bodyCode] + 1],
       NumericIntuitionisticSyntax.node 16 [ctxCode, bodyCode, numeralTermCode w],
       NumericIntuitionisticSyntax.listCode [rIdx]]
    NumericIntuitionisticSyntax.listCode
      [ax, NumericIntuitionisticSyntax.listCode (ns ++ [newNode]), ns.length]
  else 0

theorem existsIntroHeytingNat_primrec :
    Primrec fun p : Nat × Nat × Nat => existsIntroHeytingNat p.1 p.2.1 p.2.2 := by
  have hs : Primrec fun p : Nat × Nat × Nat => sentenceOk 1 p.1 :=
    primrec_sentenceOk.comp (Primrec.const 1) Primrec.fst
  have hsub : Primrec fun p : Nat × Nat × Nat => substNumeralHeytingNat p.1 p.2.1 :=
    substNumeralHeytingNat_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hv : Primrec fun p : Nat × Nat × Nat =>
      validHeytingProof (substNumeralHeytingNat p.1 p.2.1) p.2.2 :=
    validHeytingProof_primrec.comp hsub (Primrec.snd.comp Primrec.snd)
  have hcond : PrimrecPred fun p : Nat × Nat × Nat =>
      (sentenceOk 1 p.1 && validHeytingProof (substNumeralHeytingNat p.1 p.2.1) p.2.2) = true :=
    Primrec.eq.comp (Primrec.and.comp hs hv) (Primrec.const true)
  have hbodyCode : Primrec fun p : Nat × Nat × Nat =>
      NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 p.1 - 1 :=
    Primrec.nat_sub.comp ((primrec_normalized (ζ := Empty)).comp (Primrec.const 1) Primrec.fst)
      (Primrec.const 1)
  have hnum : Primrec fun p : Nat × Nat × Nat => numeralTermCode p.2.1 :=
    numeralTermCode_primrec.comp (Primrec.fst.comp Primrec.snd)
  have hax : Primrec fun p : Nat × Nat × Nat => (Nat.natToList p.2.2).getD 0 0 := by primrec
  have hns : Primrec fun p : Nat × Nat × Nat => Nat.natToList ((Nat.natToList p.2.2).getD 1 0) := by primrec
  have hrIdx : Primrec fun p : Nat × Nat × Nat => (Nat.natToList p.2.2).getD 2 0 := by primrec
  have hctx : Primrec fun p : Nat × Nat × Nat =>
      NumericIntuitionisticSyntax.listCode (axiomCodes (Nat.natToList ((Nat.natToList p.2.2).getD 0 0))) := by
    primrec
  unfold existsIntroHeytingNat
  exact Primrec.ite hcond (by primrec) (Primrec.const 0)

theorem existsIntroHeytingNat_sound {A : Semisentenceᵢ ℒₒᵣ 1} {w q : Nat}
    (hv : validHeytingProof (NumericIntuitionisticSyntax.toNat (A/[(↑w : ClosedTerm ℒₒᵣ)])) q = true) :
    validHeytingProof (NumericIntuitionisticSyntax.toNat (∃¹ A))
      (existsIntroHeytingNat (NumericIntuitionisticSyntax.toNat A) w q) = true := by
  have hs1 : sentenceOk 1 (NumericIntuitionisticSyntax.toNat A) = true := by
    simp [sentenceOk_eq]
  have hsub : substNumeralHeytingNat (NumericIntuitionisticSyntax.toNat A) w =
      NumericIntuitionisticSyntax.toNat (A/[(↑w : ClosedTerm ℒₒᵣ)]) :=
    substNumeralHeytingNat_toNat A w
  have hvEq := hv
  rw [validHeytingProof_eq, NumericIntuitionisticSyntax.ofNat_toNat] at hvEq
  cases hc : decodeHeytingCertificate q with
  | none => simp [hc] at hvEq
  | some c =>
    rw [hc] at hvEq
    dsimp only [HeytingCertificate.valid, AnnotatedLJChecker.valid] at hvEq
    obtain ⟨ax, nsCode, hl, hax, hns⟩ := decoded_heyting_fields hc
    cases hchk : AnnotatedLJChecker.checkFrom c.nodes ([] : List (Judgment ℒₒᵣ)) with
    | none => simp [hchk] at hvEq
    | some ks =>
      rw [hchk, decide_eq_true_eq] at hvEq
      let ctxCodes := axiomCodes (Nat.natToList ax)
      have hctxEq := axiomCodes_correct hax
      have hdecCtx : decodeContext (NumericIntuitionisticSyntax.listCode ctxCodes) =
          some ((c.context).map Rewriting.emb) := by
        have hlc : NumericIntuitionisticSyntax.listCode ctxCodes =
            listContextCode (c.axioms.map (fun x => Rewriting.emb x.formula)) := by
          simp [ctxCodes, hctxEq, listContextCode, NumericIntuitionisticSyntax.toNat,
            List.map_map, Function.comp_def]
        rw [hlc, decodeContext_listContextCode]
        simp [HeytingCertificate.context, Function.comp_def]
      let r : AnnotatedLJChecker.Rule ℒₒᵣ :=
        .positiveExists ((c.context).map Rewriting.emb) (Rewriting.emb A) (↑w : SyntacticTerm ℒₒᵣ)
      have hbody : NumericIntuitionisticSyntax.normalized (ζ := Empty) 1
          (NumericIntuitionisticSyntax.toNat A) - 1 =
          NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1) := by
        simp [NumericIntuitionisticSyntax.normalized]
        exact (formula_encode_emb A).symm
      have hexs : NumericIntuitionisticSyntax.node 6
          [NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)] =
          NumericIntuitionisticSyntax.toNat (Rewriting.emb (∃¹ A) : Propositionᵢ ℒₒᵣ) := by
        simp [Rewriting.app_exs, Rew.q_emb, NumericIntuitionisticSyntax.toNat]
      let newNodeCode := NumericIntuitionisticSyntax.listCode
        [NumericIntuitionisticSyntax.listCode
           [NumericIntuitionisticSyntax.listCode ctxCodes,
            NumericIntuitionisticSyntax.node 6
              [NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 (NumericIntuitionisticSyntax.toNat A) - 1] + 1],
         NumericIntuitionisticSyntax.node 16
           [NumericIntuitionisticSyntax.listCode ctxCodes,
            NumericIntuitionisticSyntax.normalized (ζ := Empty) 1 (NumericIntuitionisticSyntax.toNat A) - 1,
            numeralTermCode w],
         NumericIntuitionisticSyntax.listCode [c.resultIndex]]
      have hdecR : decodeRule (NumericIntuitionisticSyntax.node 16
          [NumericIntuitionisticSyntax.listCode ctxCodes,
           NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1),
           numeralTermCode w]) = some r := by
        delta decodeRule; rw [node_ite_zero, node_tag, node_fields]
        (conv_lhs => whnf); simp [hdecCtx, numeralTermCode_eq_encode, r]
      have hdecNew : decodeNode newNodeCode = some ⟨r.conclusion, r, [c.resultIndex]⟩ := by
        dsimp only [newNodeCode]; rw [hbody, hexs]
        simp [decodeNode, decodeJudgment, decodeHead, hdecCtx, hdecR, r, Rule.conclusion,
          Rewriting.app_exs, Rew.q_emb, Rewriting.emb]
      have hprem : [c.resultIndex].map (fun i => ks[i]?) = r.premises.map some := by
        have hsubEmb : Rewriting.emb (A/[(↑w : ClosedTerm ℒₒᵣ)]) =
            (Rewriting.emb A : Semipropositionᵢ ℒₒᵣ 1)/[(↑w : SyntacticTerm ℒₒᵣ)] := by
          simpa using Rewriting.emb_subst_eq_subst_coe₁ A (↑w : ClosedTerm ℒₒᵣ)
        simp [hvEq, HeytingCertificate.goal, r, Rule.premises, hsubEmb]
      obtain ⟨hpAll, hchkAll, hgetAll⟩ := append_raw_node hns hchk newNodeCode r [c.resultIndex] hdecNew hprem
      have houtEq : existsIntroHeytingNat (NumericIntuitionisticSyntax.toNat A) w q =
          NumericIntuitionisticSyntax.listCode
            [ax, NumericIntuitionisticSyntax.listCode (Nat.natToList nsCode ++ [newNodeCode]),
             (Nat.natToList nsCode).length] := by
        simp [existsIntroHeytingNat, hs1, hsub, hv, hl, ctxCodes, newNodeCode]
      have hdecOut : decodeHeytingCertificate
          (existsIntroHeytingNat (NumericIntuitionisticSyntax.toNat A) w q) =
          some ⟨c.axioms, c.nodes ++ [⟨r.conclusion, r, [c.resultIndex]⟩], (Nat.natToList nsCode).length⟩ := by
        rw [houtEq]
        simp [decodeHeytingCertificate, hax, hpAll]
      rw [validHeytingProof_eq, NumericIntuitionisticSyntax.ofNat_toNat, hdecOut]
      dsimp only [HeytingCertificate.valid, AnnotatedLJChecker.valid]
      rw [hchkAll, decide_eq_true_eq, hgetAll]
      simp [HeytingCertificate.goal, HeytingCertificate.context, r, Rule.conclusion,
        Rewriting.app_exs, Rew.q_emb, Rewriting.emb, Function.comp_def]

/-- Primitive-recursive checker & numeral-substitution exports unlocking `ProofCoding` (`#50`). -/
theorem primrec₂_checkProofPeanoNat : Primrec₂ checkProofPeanoNat := checkProofPeanoNat_primrec
theorem primrec₂_validHeytingProof : Primrec₂ validHeytingProof := validHeytingProof_primrec
theorem primrec₂_substNumeralNat : Primrec₂ substNumeralNat := substNumeralNat_primrec
theorem primrec₂_substNumeralHeytingNat : Primrec₂ substNumeralHeytingNat := substNumeralHeytingNat_primrec

/-- Concrete primitive-recursive proof-checking and numeral-substitution interface (`#50`)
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
  checkPA_iff : ∀ d φ, checkPA d φ = true ↔ Bootstrapping.Proof Peano d φ
  checkHA_sound : ∀ E q, checkHA (NumericIntuitionisticSyntax.toNat E) q = true → StandardRoot.Heyting ⊢ E
  checkHA_complete : ∀ E, StandardRoot.Heyting ⊢ E → ∃ q, checkHA (NumericIntuitionisticSyntax.toNat E) q = true
  substPA_quote : ∀ (A : ArithmeticSemisentence 1) (n : Nat),
    substPA (⌜A⌝ : Nat) n = ⌜(A/[(↑n : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝
  substHA_toNat : ∀ (A : Semisentenceᵢ ℒₒᵣ 1) (n : Nat),
    substHA (NumericIntuitionisticSyntax.toNat A) n =
      NumericIntuitionisticSyntax.toNat (A/[(↑n : ClosedTerm ℒₒᵣ)])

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

/-! ## 4. Validated `Partrec` Proof-Code Translations (`I.8`, `I.3`, Negative & Classical) -/

/-- `I.8` PA-to-HA proof transformation by enumeration (`#50`):
validates `checkProofPeanoNat d goalPA = true` (returning `Part.none` if invalid) and
searches via `Nat.rfind` for `q` satisfying `validHeytingProof goalHA q = true`. -/
def i08Convert (goalPA goalHA : Nat) : Nat →. Nat := fun d =>
  cond (checkProofPeanoNat d goalPA)
    (Nat.rfind fun q => Part.some (validHeytingProof goalHA q))
    Part.none

theorem i08Convert_partrec_uncurried :
    Partrec fun p : Nat × Nat × Nat => i08Convert p.1 p.2.1 p.2.2 := by
  have hc : Computable fun p : Nat × Nat × Nat => checkProofPeanoNat p.2.2 p.1 :=
    (checkProofPeanoNat_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to_comp
  have hs : Partrec fun p : Nat × Nat × Nat =>
      Nat.rfind fun q => Part.some (validHeytingProof p.2.1 q) :=
    Partrec.rfind ((validHeytingProof_primrec.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to_comp)
  exact Partrec.cond hc hs Partrec.none

theorem i08Convert_partrec (goalPA goalHA : Nat) : Partrec (i08Convert goalPA goalHA) :=
  i08Convert_partrec_uncurried.comp
    ((Computable.const goalPA).pair ((Computable.const goalHA).pair Computable.id))

@[simp] theorem i08Convert_rejected {goalPA goalHA d : Nat}
    (h : checkProofPeanoNat d goalPA = false) :
    i08Convert goalPA goalHA d = Part.none := by
  simp [i08Convert, h]

theorem i08Convert_sound_raw {goalPA goalHA d q : Nat}
    (hq : q ∈ i08Convert goalPA goalHA d) :
    Bootstrapping.Proof Peano d goalPA ∧ validHeytingProof goalHA q = true := by
  unfold i08Convert at hq
  cases hc : checkProofPeanoNat d goalPA with
  | false => simp [hc] at hq
  | true =>
    rw [hc, Bool.cond_true] at hq
    exact ⟨(checkProofPeanoNat_iff d goalPA).mp hc, by simpa using Nat.rfind_spec hq⟩

/-- Conditional `I.8` correctness: assuming `(Peano ⊢ E) → (StandardRoot.Heyting ⊢ Eᵢ)`,
`i08Convert (⌜E⌝ : Nat) (toNat Eᵢ)` halts on every valid PA proof code `d` of `E` and
outputs a verified Heyting proof code of `Eᵢ`. -/
theorem i08Convert_spec {E : ArithmeticSentence} {Eᵢ : Sentenceᵢ ℒₒᵣ}
    (hbridge : (Peano ⊢ E) → (StandardRoot.Heyting ⊢ Eᵢ))
    {d : Nat} (hd : checkProofPeanoNat d (⌜E⌝ : Nat) = true) :
    (i08Convert (⌜E⌝ : Nat) (NumericIntuitionisticSyntax.toNat Eᵢ) d).Dom ∧
    ∀ q ∈ i08Convert (⌜E⌝ : Nat) (NumericIntuitionisticSyntax.toNat Eᵢ) d,
      validHeytingProof (NumericIntuitionisticSyntax.toNat Eᵢ) q = true ∧
      StandardRoot.Heyting ⊢ Eᵢ := by
  have hp : Bootstrapping.Proof Peano d (⌜E⌝ : Nat) := (checkProofPeanoNat_iff _ _).mp hd
  have hprovPA : Peano ⊢ E := provable_iff_provable.mp ⟨d, hp⟩
  obtain ⟨q₀, hq₀⟩ := (heyting_provable_iff_validHeytingProof Eᵢ).mp (hbridge hprovPA)
  have hdom : (i08Convert (⌜E⌝ : Nat) (NumericIntuitionisticSyntax.toNat Eᵢ) d).Dom := by
    simp only [i08Convert, hd, Bool.cond_true, Nat.rfind_dom]
    exact ⟨q₀, by simp [hq₀]⟩
  refine ⟨hdom, fun q hq => ?_⟩
  have hv := (i08Convert_sound_raw hq).2
  exact ⟨hv, validHeytingProof_sound hv⟩

/-- Canonical PA sentence-proof check: `d` proves `φ` and `φ` is a canonical `ArithmeticSentence` code. -/
def validPeanoSentenceProof (d φ : Nat) : Bool :=
  checkProofPeanoNat d φ && decide (classicalEntry (ζ := Empty) 0 φ = φ + 1)

@[primrec] theorem validPeanoSentenceProof_primrec : Primrec₂ validPeanoSentenceProof := by
  have h1 := checkProofPeanoNat_primrec
  have h2 : Primrec fun p : Nat × Nat => decide (classicalEntry (ζ := Empty) 0 p.2 = p.2 + 1) :=
    (Primrec.eq.comp ((primrec_classicalEntry (ζ := Empty)).comp (Primrec.const 0) Primrec.snd)
      (Primrec.succ.comp Primrec.snd)).decide
  exact Primrec.and.comp h1 h2

theorem validPeanoSentenceProof_iff (d φ : Nat) :
    validPeanoSentenceProof d φ = true ↔
      ∃ A : ArithmeticSentence, φ = (⌜A⌝ : Nat) ∧ Bootstrapping.Proof Peano d (⌜A⌝ : Nat) := by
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
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)).to_comp)
    (Partrec.rfind ((validHeytingProof_primrec.comp
      (Primrec.nat_sub.comp (htr.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
        (Primrec.const 1)) Primrec.snd).to_comp))
    Partrec.none

private theorem paSearch_sound {tr : Nat → Nat} {F : ArithmeticSentence → Sentenceᵢ ℒₒᵣ}
    (htr : ∀ A, tr (⌜A⌝ : Nat) - 1 = NumericIntuitionisticSyntax.toNat (F A)) {p q : Nat}
    (hq : q ∈ cond (validPeanoSentenceProof p.unpair.1 p.unpair.2)
      (Nat.rfind fun q' => Part.some (validHeytingProof (tr p.unpair.2 - 1) q')) Part.none) :
    ∃ A : ArithmeticSentence, p.unpair.2 = (⌜A⌝ : Nat) ∧
      Bootstrapping.Proof Peano p.unpair.1 (⌜A⌝ : Nat) ∧
      validHeytingProof (NumericIntuitionisticSyntax.toNat (F A)) q = true ∧
      StandardRoot.Heyting ⊢ F A := by
  cases hv : validPeanoSentenceProof p.unpair.1 p.unpair.2 with
  | false => simp [hv] at hq
  | true =>
    obtain ⟨A, hφ, hp⟩ := (validPeanoSentenceProof_iff _ _).mp hv
    rw [hv, Bool.cond_true, hφ, htr A] at hq
    have hrf : validHeytingProof (NumericIntuitionisticSyntax.toNat (F A)) q = true := by
      simpa using Nat.rfind_spec hq
    exact ⟨A, hφ, hp, hrf, validHeytingProof_sound hrf⟩

theorem paToHeytingNegMap_partrec : Partrec paToHeytingNegMap :=
  paSearch_partrec negTranslateNat_primrec

@[simp] theorem paToHeytingNegMap_rejected {p : Nat}
    (h : validPeanoSentenceProof p.unpair.1 p.unpair.2 = false) :
    paToHeytingNegMap p = Part.none := by
  simp [paToHeytingNegMap, h]

theorem paToHeytingNegMap_dom_iff (d φ : Nat) :
    (paToHeytingNegMap (Nat.pair d φ)).Dom ↔
      ∃ A : ArithmeticSentence, φ = (⌜A⌝ : Nat) ∧ Bootstrapping.Proof Peano d (⌜A⌝ : Nat) := by
  constructor
  · intro hdom
    cases hv : validPeanoSentenceProof d φ with
    | false => simp [paToHeytingNegMap, hv] at hdom
    | true => exact (validPeanoSentenceProof_iff d φ).mp hv
  · rintro ⟨A, rfl, hp⟩
    have hv := (validPeanoSentenceProof_iff d (⌜A⌝ : Nat)).mpr ⟨A, rfl, hp⟩
    obtain ⟨q₀, hq₀⟩ := (heyting_provable_iff_validHeytingProof Aᴺ).mp
      (PNP.HANegativeTranslation.pa_to_heyting (provable_iff_provable.mp ⟨d, hp⟩))
    have ht : negTranslateNat (⌜A⌝ : Nat) - 1 = NumericIntuitionisticSyntax.toNat Aᴺ := by
      simp [Sentence.quote_eq_encode_nat, negTranslateNat_eq]
    simp only [paToHeytingNegMap, Nat.unpair_pair, hv, Bool.cond_true, ht, Nat.rfind_dom]
    exact ⟨q₀, by simp [hq₀]⟩

theorem paToHeytingNegMap_sound {p q : Nat} (hq : q ∈ paToHeytingNegMap p) :
    ∃ A : ArithmeticSentence,
      p.unpair.2 = (⌜A⌝ : Nat) ∧
      Bootstrapping.Proof Peano p.unpair.1 (⌜A⌝ : Nat) ∧
      validHeytingProof (NumericIntuitionisticSyntax.toNat Aᴺ) q = true ∧
      StandardRoot.Heyting ⊢ Aᴺ :=
  paSearch_sound (fun A => by simp [Sentence.quote_eq_encode_nat, negTranslateNat_eq]) hq

/-- `I.3` PA-to-HA faithful-reading converter on raw `p = Nat.pair d φ`:
rejects invalid PA sentence proofs with `Part.none`, and enumerates `validHeytingProof`
for `intuitionisticReading A`. Halts on every `PrenexBounded` PA theorem. -/
def paToHeytingMap : Nat →. Nat := fun p =>
  let d := p.unpair.1
  let φ := p.unpair.2
  cond (validPeanoSentenceProof d φ)
    (Nat.rfind fun q => Part.some (validHeytingProof (faithfulReadNat φ - 1) q))
    Part.none

theorem paToHeytingMap_partrec : Partrec paToHeytingMap :=
  paSearch_partrec faithfulReadNat_primrec

@[simp] theorem paToHeytingMap_rejected {p : Nat}
    (h : validPeanoSentenceProof p.unpair.1 p.unpair.2 = false) :
    paToHeytingMap p = Part.none := by
  simp [paToHeytingMap, h]

theorem paToHeytingMap_sound_raw {p q : Nat} (hq : q ∈ paToHeytingMap p) :
    ∃ A : ArithmeticSentence,
      p.unpair.2 = (⌜A⌝ : Nat) ∧
      Bootstrapping.Proof Peano p.unpair.1 (⌜A⌝ : Nat) ∧
      validHeytingProof (NumericIntuitionisticSyntax.toNat (intuitionisticReading A)) q = true ∧
      StandardRoot.Heyting ⊢ intuitionisticReading A :=
  paSearch_sound (fun A => by simp [Sentence.quote_eq_encode_nat, faithfulReadNat_eq]) hq

theorem paToHeytingMap_prenexBounded {A : ArithmeticSentence}
    (hA : PNP.BoundedTranslation.PrenexBounded A) {d : Nat}
    (hd : Bootstrapping.Proof Peano d (⌜A⌝ : Nat)) :
    (paToHeytingMap (Nat.pair d (⌜A⌝ : Nat))).Dom ∧
    ∀ q ∈ paToHeytingMap (Nat.pair d (⌜A⌝ : Nat)),
      validHeytingProof (NumericIntuitionisticSyntax.toNat (intuitionisticReading A)) q = true ∧
      StandardRoot.Heyting ⊢ intuitionisticReading A := by
  have hv : validPeanoSentenceProof d (⌜A⌝ : Nat) = true :=
    (validPeanoSentenceProof_iff d (⌜A⌝ : Nat)).mpr ⟨A, rfl, hd⟩
  have hprovHA : StandardRoot.Heyting ⊢ intuitionisticReading A :=
    (PNP.BoundedTranslation.reading_provable_iff_pa A hA).mpr (provable_iff_provable.mp ⟨d, hd⟩)
  obtain ⟨q₀, hq₀⟩ := (heyting_provable_iff_validHeytingProof (intuitionisticReading A)).mp hprovHA
  have hf : faithfulReadNat (⌜A⌝ : Nat) - 1 =
      NumericIntuitionisticSyntax.toNat (intuitionisticReading A) := by
    rw [Sentence.quote_eq_encode_nat, faithfulReadNat_eq]
    simp
  have hdom : (paToHeytingMap (Nat.pair d (⌜A⌝ : Nat))).Dom := by
    simp only [paToHeytingMap, Nat.unpair_pair, hv, Bool.cond_true, hf, Nat.rfind_dom]
    exact ⟨q₀, by simp [hq₀]⟩
  exact ⟨hdom, fun q hq => by
    obtain ⟨A', hA', _, hvq, hpq⟩ := paToHeytingMap_sound_raw hq
    simp only [Nat.unpair_pair] at hA'
    have heqA : A' = A := by
      apply Encodable.encode_injective
      rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, hA'.symm]
    subst heqA
    exact ⟨hvq, hpq⟩⟩

/-- `I.3` effective certificate conversion (`paToHeytingCertMap`) on `Nat.pair cCode (Nat.pair w d)`:
validates canonical matrix code `cCode = ⌜C⌝` and `checkProofPeanoNat d (substNumeralNat cCode w)`,
producing a validated `Heyting` proof code `q` of `intuitionisticReading (C/[↑w])`. -/
def validPeanoCertInput (cCode index : Nat) : Bool :=
  decide (classicalEntry (ζ := Empty) 1 cCode = cCode + 1) &&
    checkProofPeanoNat index.unpair.2 (substNumeralNat cCode index.unpair.1)

@[primrec] theorem validPeanoCertInput_primrec : Primrec₂ validPeanoCertInput := by
  have h1 : Primrec fun p : Nat × Nat => decide (classicalEntry (ζ := Empty) 1 p.1 = p.1 + 1) :=
    (Primrec.eq.comp ((primrec_classicalEntry (ζ := Empty)).comp (Primrec.const 1) Primrec.fst)
      (Primrec.succ.comp Primrec.fst)).decide
  have h2 : Primrec fun p : Nat × Nat =>
      checkProofPeanoNat p.2.unpair.2 (substNumeralNat p.1 p.2.unpair.1) :=
    checkProofPeanoNat_primrec.comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (substNumeralNat_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  exact Primrec.and.comp h1 h2

def paToHeytingCertMap : Nat →. Nat := fun p =>
  let cCode := p.unpair.1
  let index := p.unpair.2
  cond (validPeanoCertInput cCode index)
    (paToHeytingMap (Nat.pair index.unpair.2 (substNumeralNat cCode index.unpair.1)))
    Part.none

theorem paToHeytingCertMap_partrec : Partrec paToHeytingCertMap := by
  have hc : Computable fun p : Nat => validPeanoCertInput p.unpair.1 p.unpair.2 :=
    (validPeanoCertInput_primrec.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)).to_comp
  have harg : Primrec fun p : Nat =>
      Nat.pair p.unpair.2.unpair.2 (substNumeralNat p.unpair.1 p.unpair.2.unpair.1) :=
    Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (substNumeralNat_primrec.comp
        (Primrec.fst.comp Primrec.unpair)
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  exact Partrec.cond hc (paToHeytingMap_partrec.comp harg.to_comp) Partrec.none

@[simp] theorem paToHeytingCertMap_rejected {p : Nat}
    (h : validPeanoCertInput p.unpair.1 p.unpair.2 = false) :
    paToHeytingCertMap p = Part.none := by
  simp [paToHeytingCertMap, h]

theorem paToHeytingCertMap_prenexBounded {C : ArithmeticSemisentence 1}
    (hC : PNP.BoundedTranslation.PrenexBounded C) {w d : Nat}
    (hd : Bootstrapping.Proof Peano d ⌜(C/[(↑w : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝) :
    (paToHeytingCertMap (Nat.pair (⌜C⌝ : Nat) (Nat.pair w d))).Dom ∧
    ∀ q ∈ paToHeytingCertMap (Nat.pair (⌜C⌝ : Nat) (Nat.pair w d)),
      validHeytingProof
        (NumericIntuitionisticSyntax.toNat (intuitionisticReading (C/[(↑w : ClosedTerm ℒₒᵣ)]))) q = true ∧
      StandardRoot.Heyting ⊢ intuitionisticReading (C/[(↑w : ClosedTerm ℒₒᵣ)]) := by
  have hcanon : decide (classicalEntry (ζ := Empty) 1 (⌜C⌝ : Nat) = (⌜C⌝ : Nat) + 1) = true := by
    rw [decide_eq_true_eq, Sentence.quote_eq_encode_nat]
    simp [classicalEntry]
  have hsub : substNumeralNat (⌜C⌝ : Nat) w =
      ⌜(C/[(↑w : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ :=
    substNumeralNat_quote C w
  have hv : validPeanoCertInput (⌜C⌝ : Nat) (Nat.pair w d) = true := by
    simp only [validPeanoCertInput, Nat.unpair_pair, hcanon, hsub, Bool.true_and,
      checkProofPeanoNat_iff]
    exact hd
  have hInst : PNP.BoundedTranslation.PrenexBounded (C/[(↑w : ClosedTerm ℒₒᵣ)]) :=
    hC.rew (Rew.subst ![(↑w : ClosedTerm ℒₒᵣ)])
  simpa only [paToHeytingCertMap, Nat.unpair_pair, hv, Bool.cond_true, hsub] using
    paToHeytingMap_prenexBounded hInst hd

/-- Validated `Partrec` HA-to-PA classical-embedding proof map on `p = Nat.pair goalHA q`:
rejects invalid Heyting proof codes with `Part.none`, and on accepted `(goalHA, q)` searches
via `Nat.rfind` for a `Peano` proof code `d` of `classicalReading E`. -/
def heytingToPaMap : Nat →. Nat := fun p =>
  let goalHA := p.unpair.1
  let q := p.unpair.2
  cond (validHeytingProof goalHA q)
    (Nat.rfind fun d => Part.some (checkProofPeanoNat d (classicalReadNat goalHA - 1)))
    Part.none

theorem heytingToPaMap_partrec : Partrec heytingToPaMap := by
  have hc : Computable fun p : Nat => validHeytingProof p.unpair.1 p.unpair.2 :=
    (validHeytingProof_primrec.comp
      (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)).to_comp
  have hg : Primrec fun pd : Nat × Nat =>
      checkProofPeanoNat pd.2 (classicalReadNat pd.1.unpair.1 - 1) :=
    checkProofPeanoNat_primrec.comp Primrec.snd
      (Primrec.nat_sub.comp
        (classicalReadNat_primrec.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
        (Primrec.const 1))
  exact Partrec.cond hc (Partrec.rfind hg.to_comp) Partrec.none

@[simp] theorem heytingToPaMap_rejected {p : Nat}
    (h : validHeytingProof p.unpair.1 p.unpair.2 = false) :
    heytingToPaMap p = Part.none := by
  simp [heytingToPaMap, h]

theorem heytingToPaMap_dom_iff (goalHA q : Nat) :
    (heytingToPaMap (Nat.pair goalHA q)).Dom ↔ validHeytingProof goalHA q = true := by
  constructor
  · intro hdom
    cases hv : validHeytingProof goalHA q with
    | false => simp [heytingToPaMap, hv] at hdom
    | true => rfl
  · intro hv
    obtain ⟨E, _, hE, _, _, hprovHA⟩ := validHeytingProof_sound_raw hv
    have hprovPA : Peano ⊢ classicalReading E :=
      PNP.HAClassicalEmbedding.heyting_to_pa hprovHA
    obtain ⟨d₀, hd₀⟩ := provable_iff_provable.mpr hprovPA
    have hcr : classicalReadNat goalHA - 1 = (⌜classicalReading E⌝ : Nat) := by
      rw [classicalReadNat_eq, hE, Sentence.quote_eq_encode_nat]
      simp
    simp only [heytingToPaMap, Nat.unpair_pair, hv, Bool.cond_true, hcr, Nat.rfind_dom]
    exact ⟨d₀, by simp [checkProofPeanoNat_iff, hd₀]⟩

theorem heytingToPaMap_sound {p d : Nat} (hd : d ∈ heytingToPaMap p) :
    ∃ E : Sentenceᵢ ℒₒᵣ,
      NumericIntuitionisticSyntax.ofNat (ξ := Empty) 0 p.unpair.1 = some E ∧
      validHeytingProof p.unpair.1 p.unpair.2 = true ∧
      Bootstrapping.Proof Peano d (⌜classicalReading E⌝ : Nat) ∧
      Peano ⊢ classicalReading E := by
  cases hv : validHeytingProof p.unpair.1 p.unpair.2 with
  | false => simp [heytingToPaMap, hv] at hd
  | true =>
    obtain ⟨E, _, hE, _, _, hprovHA⟩ := validHeytingProof_sound_raw hv
    have hcr : classicalReadNat p.unpair.1 - 1 = (⌜classicalReading E⌝ : Nat) := by
      rw [classicalReadNat_eq, hE, Sentence.quote_eq_encode_nat]
      simp
    have hrf : Bootstrapping.Proof Peano d (⌜classicalReading E⌝ : Nat) := by
      rw [← checkProofPeanoNat_iff, ← hcr]
      have hm : d ∈ Nat.rfind fun d' =>
          Part.some (checkProofPeanoNat d' (classicalReadNat p.unpair.1 - 1)) := by
        simpa [heytingToPaMap, hv] using hd
      simpa using Nat.rfind_spec hm
    exact ⟨E, hE, rfl, hrf, PNP.HAClassicalEmbedding.heyting_to_pa hprovHA⟩

end PNP.NumericHeytingTranslation
