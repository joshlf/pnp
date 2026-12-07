/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dershowitz82TermOrderCore
import PNP.Dershowitz82KruskalAndSimplCore
import PNP.Dershowitz82RPOTerminationTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.AlternationCKS81Atlas
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Orderings for Term-Rewriting Systems (Dershowitz 1982): Atlas

This capstone bundles the formalization of Nachum Dershowitz, *"Orderings for term-rewriting
systems"*, *Theoretical Computer Science* **17**(3):279–301 (March 1982),
`doi:10.1016/0304-3975(82)90026-3`, developed across:

* `PNP.Dershowitz82TermOrderCore` (first-order terms `FTerm F V`, contexts, substitutions,
  one-step rewriting `TRSStep`, strong normalization `SN`, `ReductionOrdering` and the
  Manna–Ness soundness/completeness theorems, `ListEmb`, `HomeoEmb`/`TreeEmb`, and varyadic /
  fixed-arity simplification orderings),
* `PNP.Dershowitz82KruskalAndSimplCore` (Nash-Williams minimal bad sequence theorem, Higman's
  Lemma, Kruskal's Tree Theorem on finite/WQO signatures, **Flagship Theorem 1**: Dershowitz's
  simplification-ordering unconditional well-foundedness theorem, and self-embedding
  obstructions), and
* `PNP.Dershowitz82RPOTerminationTheorem` (`LPO`, pure structural computable `lpoBool` with
  kernel `decide`, Dershowitz's multiset `MPO` as a full varyadic `SimplificationOrdering`,
  **Flagship Theorem 2**: Ackermann and Distributivity/Associativity `SN`, and **Flagship
  Theorem 3**: the self-embedding terminating TRS `f(f(x)) → f(g(f(x)))` sharpness
  counterexample plus concrete `decide` witnesses),

and constructs five genuine structural bridges to published modules of this repository:

1. **Bridge 1 (`PNP.FiniteAutomata`):** Exact equivalence between Higman subsequence embedding
   `ListEmb Eq` on words and Kruskal homeomorphic embedding `TreeEmb` on unary word-trees
   (`wordToTerm_treeEmb_iff`), WQO of every compiled DFA's accepted language
   (`dfa_accepts_subseq_wqo`), and a faithful compilation of ANY DFA `M` (including cyclic
   automata) into a first-order TRS `dfaRules M` oriented strictly by `LPO`
   (`dfaRules_terminates`) whose multi-step normal form agrees with `M.evalFrom` and
   `PNP.FiniteAutomata.compile_accepts`.
2. **Bridge 2 (`PNP.ComputablePeanoProof`):** Faithful finite-signature term encoding of
   `ComputablePeanoProof.CodePat` with Kruskal WQO (`codePat_treeEmb_wqo`), pairing
   primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
   with `LPO` termination of the non-primitive-recursive Ackermann TRS (`ackTRS_terminates`).
3. **Bridge 3 (`PNP.AlternationCKS81Atlas` / `PNP.CKSAlternatingTMCore`):** Compiles any
   finitely-branching TRS into a universal configuration-graph alternating machine
   `trsUnivATM`, proving via `Acc.rec` that strong normalization implies finite-depth universal
   halting and acceptance (`sn_implies_trsUnivATM_halts_and_accepts`), instantiated on
   `ackRules` and paired with `AlternationCKS81Atlas.qbfATM_halts`.
4. **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Faithful finite-signature encoding of
   `PNP.FiniteSearch.Formula n` with Kruskal WQO (`formula_treeEmb_wqo`), and well-foundedness
   of prenex QBF self-reduction (`qbfSelfRedStep_wf`) via `encodeQBF_restrict_length_lt`,
   paired with `passesQBFLocalTests_iff_correct`.
5. **Bridge 5 (`PNP.GrandBarrierSynthesis`):** `LPO`-oriented double-negation elimination TRS
   `dneRules` (`dneTRS_terminates`) reducing `GrandBarrierSynthesis.tautFormula N₀` to `¬⊥` in
   `N₀` steps (`tautFormula_reduces_to_not_falsum`), homeomorphic embedding monotonicity along
   the padding family (`tautFormula_treeEmb_mono`), and active-variable SAT agreement
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1`).

## Prior Art and Honest Scope Disclosure

* **Prior art:** Dershowitz (1982, `doi:10.1016/0304-3975(82)90026-3`), Kruskal (1960),
  Higman (1952), Nash-Williams (1963), Kamin & Lévy (1980), Dershowitz & Manna (1979), Baader
  & Nipkow (1998), and prior mechanizations (`IsaFoR`/CeTA, `CoLoR`, Isabelle AFP
  `Well_Quasi_Orders`, and Mathlib `Mathlib.Data.Multiset.DershowitzManna`).
* **Scope:** This development formalizes first-order term rewriting, Kruskal/Higman WQO via
  Nash-Williams minimal bad sequences (using standard classical choice `[propext,
  Classical.choice, Quot.sound]`), `LPO` (with pure structural computable `lpoBool`), and
  multiset `MPO`. It does not formalize higher-order RPO (`HORPO`), dependency pairs, or
  AC-RPO extensions.
-/

namespace PNP.TermTerminationDershowitz82Atlas

open PNP.Dershowitz82TermOrderCore
open PNP.Dershowitz82KruskalAndSimplCore
open PNP.Dershowitz82RPOTerminationTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Higman/Kruskal Word Embedding & `LPO`-Oriented DFA TRS -/

/-- Unary-tree signature representing finite words over alphabet `α`. -/
inductive WordSym (α : Type) : Type where
  -- Empty-word leaf symbol `nil`.
  | nil : WordSym α
  -- Unary letter constructor `bit a`.
  | bit (a : α) : WordSym α
  deriving DecidableEq, Repr

/-- `WordSym α` is finite whenever `α` is finite. -/
instance {α : Type} [Finite α] : Finite (WordSym α) :=
  Finite.of_equiv (Option α)
    { toFun := fun o => match o with | none => .nil | some a => .bit a
      invFun := fun s => match s with | .nil => none | .bit a => some a
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Encode a word `List α` as a ground unary tree over `WordSym α`. -/
def wordToTerm {α : Type} : List α → FTerm (WordSym α) Empty
  | [] => .app .nil []
  | a :: as => .app (.bit a) [wordToTerm as]

/-- Decode a unary `WordSym α` ground tree back into a word (total inverse on `wordToTerm`). -/
def termToWord {α : Type} : FTerm (WordSym α) Empty → Option (List α)
  | .app .nil [] => some []
  | .app (.bit a) [t] => (termToWord t).map (a :: ·)
  | _ => none

/-- `termToWord` is a left inverse to `wordToTerm`. -/
@[simp] theorem termToWord_wordToTerm {α : Type} (w : List α) :
    termToWord (wordToTerm w) = some w := by
  induction w with
  | nil => rfl
  | cons a as ih => simp [wordToTerm, termToWord, ih]

/-- `wordToTerm` is injective. -/
theorem wordToTerm_injective {α : Type} {u v : List α}
    (h : wordToTerm u = wordToTerm v) : u = v := by
  have h' := congrArg termToWord h
  simp only [termToWord_wordToTerm, Option.some.injEq] at h'
  exact h'

/-- **Exact Higman–Kruskal Word-Embedding Equivalence:**
Homeomorphic embedding on unary word-trees `wordToTerm u ⊴_emb wordToTerm v` coincides
precisely with Higman subsequence embedding `ListEmb Eq u v`. -/
theorem wordToTerm_treeEmb_iff {α : Type} (u v : List α) :
    TreeEmb (WordSym α) Empty (wordToTerm u) (wordToTerm v) ↔ ListEmb (@Eq α) u v := by
  constructor
  · intro h
    induction v generalizing u with
    | nil =>
      cases u with
      | nil => exact .nil
      | cons a as =>
        cases h with
        | sub hmem _ => cases hmem
        | couple hfg _ => cases hfg
    | cons b bs ih =>
      cases u with
      | nil => exact ListEmb.nil_left (b :: bs)
      | cons a as =>
        cases h with
        | sub hmem hsub =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact .skip b (ih (a :: as) hsub)
        | couple hfg hlist =>
          cases hfg
          cases hlist with
          | skip _ hnil =>
            cases hnil
          | cons hhead _ =>
            exact .cons rfl (ih as hhead)
  · intro h
    induction h with
    | nil => exact HomeoEmb.treeEmb_refl _
    | skip b _ ih =>
      exact HomeoEmb.sub (List.mem_cons_self ..) ih
    | cons hab _ ih =>
      subst hab
      exact HomeoEmb.couple rfl (ListEmb.cons ih ListEmb.nil)

/-- Over any finite alphabet `α`, the accepted language of `PNP.FiniteAutomata.compile words`
is well-quasi-ordered under Higman subsequence embedding `ListEmb Eq`. -/
theorem dfa_accepts_subseq_wqo {α : Type} [DecidableEq α] [Finite α]
    (words : List (List α)) :
    IsWQO (fun (u v : {w : List α // w ∈ (PNP.FiniteAutomata.compile words).accepts}) =>
      ListEmb (@Eq α) u.1 v.1) :=
  isWQO_subtype _ (higman_finite_alphabet α)

/-- Signature for compiling any `DFA α Q` into an `LPO`-oriented terminating TRS:
`run(word, state)` steps left-to-right across the input word regardless of state cycles. -/
inductive DFASym (α Q : Type) : Type where
  -- Top-level execution symbol `run(word, state)` (arity 2).
  | run : DFASym α Q
  -- Unary letter symbol `bit a` (arity 1).
  | bit (a : α) : DFASym α Q
  -- State constant `st q` (arity 0).
  | st (q : Q) : DFASym α Q
  -- Empty-word constant `nil` (arity 0).
  | nil : DFASym α Q
  deriving DecidableEq, Repr

/-- Precedence rank for `DFASym`: `nil = 0 < st q = 1 < bit a = 2 < run = 3`. -/
def dfaSymRank {α Q : Type} : DFASym α Q → Nat
  | .nil => 0
  | .st _ => 1
  | .bit _ => 2
  | .run => 3

/-- Strict well-founded precedence `run ≻ bit a ≻ st q ≻ nil` for any `DFA α Q`. -/
def dfaPrec {α Q : Type} : StrictPrec (DFASym α Q) where
  gt f g := dfaSymRank g < dfaSymRank f
  irrefl _ := Nat.lt_irrefl _
  trans h1 h2 := Nat.lt_trans h2 h1

/-- `dfaPrec` is well-founded on `DFASym α Q` for arbitrary (even infinite) `α`, `Q`. -/
theorem dfaPrec_wf {α Q : Type} : WellFounded (flip (@dfaPrec α Q).gt) :=
  Subrelation.wf (r := InvImage (· < ·) dfaSymRank) (fun h => h)
    (InvImage.wf dfaSymRank Nat.lt_wfRel.wf)

/-- Encode a word `List α` as a `DFASym α Q` term with variable type `Unit`. -/
def dfaWordTerm {α Q : Type} : List α → FTerm (DFASym α Q) Unit
  | [] => .app .nil []
  | a :: as => .app (.bit a) [dfaWordTerm as]

/-- Configuration term `run(word, st(q))` for a DFA state `q` and remaining input `w`. -/
def dfaConfigTerm {α Q : Type} (q : Q) (w : List α) : FTerm (DFASym α Q) Unit :=
  .app .run [dfaWordTerm w, .app (.st q) []]

/-- First-order rewrite rule set for a `DFA α Q`:
for every state `q` and symbol `a`, `run(bit(a, x), st(q)) → run(x, st(M.step q a))`. -/
def dfaRules {α Q : Type} (M : DFA α Q) : Rule (DFASym α Q) Unit → Prop :=
  fun r => ∃ q a,
    r = ⟨.app .run [.app (.bit a) [.var ()], .app (.st q) []],
         .app .run [.var (), .app (.st (M.step q a)) []]⟩

/-- Every transition rule of ANY `DFA α Q` (even with arbitrary state cycles!) is strictly
oriented by `LPO dfaPrec.gt`. -/
theorem dfaRules_oriented_lpo {α Q : Type} (M : DFA α Q) :
    ∀ r, dfaRules M r → LPO dfaPrec.gt r.lhs r.rhs := by
  rintro r ⟨q, a, rfl⟩
  rw [LPO_app_app_iff]
  refine Or.inr ⟨?_, Or.inr ⟨rfl, ?_⟩⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact LPO.of_subterm_gt dfaPrec.gt .run _ (List.mem_cons_self ..)
        (LPO.subterm dfaPrec.gt (.bit a) [.var ()] (List.mem_cons_self ..))
    · rw [LPO_app_app_iff]
      refine Or.inr ⟨(fun w hw => nomatch hw), Or.inl ?_⟩
      show dfaSymRank (.st (M.step q a)) < dfaSymRank .run
      simp [dfaSymRank]
  · exact SameLenLex.head (LPO.subterm dfaPrec.gt (.bit a) [.var ()] (List.mem_cons_self ..)) rfl

/-- **Strong Normalization of Compiled DFA Rewriting (`LPO`):**
For EVERY `DFA α Q`, the compiled rewrite system `dfaRules M` is strongly normalizing! -/
theorem dfaRules_terminates {α Q : Type} (M : DFA α Q) : SN (dfaRules M) :=
  manna_ness_termination (lpoReductionOrdering dfaPrec dfaPrec_wf) (dfaRules M)
    (dfaRules_oriented_lpo M)

/-- Exact simulation: `dfaConfigTerm q w` rewrites under `dfaRules M` in `|w|` steps to the
halting configuration `dfaConfigTerm (M.evalFrom q w) []`. -/
theorem dfaRules_simulates_evalFrom {α Q : Type} (M : DFA α Q) (q : Q) (w : List α) :
    Relation.ReflTransGen (TRSStep (dfaRules M))
      (dfaConfigTerm q w) (dfaConfigTerm (M.evalFrom q w) []) := by
  induction w generalizing q with
  | nil => exact Relation.ReflTransGen.refl
  | cons a as ih =>
    have hstep : TRSStep (dfaRules M) (dfaConfigTerm q (a :: as))
        (dfaConfigTerm (M.step q a) as) := by
      have hr : dfaRules M
          ⟨.app .run [.app (.bit a) [.var ()], .app (.st q) []],
           .app .run [.var (), .app (.st (M.step q a)) []]⟩ := ⟨q, a, rfl⟩
      simpa [dfaConfigTerm, dfaWordTerm, applySubst_app] using
        TRSStep.root (R := dfaRules M) hr (fun _ => dfaWordTerm as)
    exact Relation.ReflTransGen.head hstep (ih (M.step q a))

/-- Bridge theorem tying `dfaRules` simulation directly to `PNP.FiniteAutomata.compile` and
`decideWord`. -/
theorem dfa_compile_bridge {α : Type} [DecidableEq α] [Finite α]
    (words : List (List α)) (input : List α) :
    let M := PNP.FiniteAutomata.compile words
    SN (dfaRules M) ∧
    Relation.ReflTransGen (TRSStep (dfaRules M))
      (dfaConfigTerm M.start input) (dfaConfigTerm (M.eval input) []) ∧
    (M.eval input ∈ M.accept ↔ PNP.FiniteAutomata.decideWord words input = true) := by
  refine ⟨dfaRules_terminates _, dfaRules_simulates_evalFrom _ _ _, ?_⟩
  have h1 : (PNP.FiniteAutomata.compile words).eval input ∈
      (PNP.FiniteAutomata.compile words).accept ↔
      input ∈ (PNP.FiniteAutomata.compile words).accepts := Iff.rfl
  rw [h1, PNP.FiniteAutomata.compile_accepts, PNP.FiniteAutomata.decideWord_iff]

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — `CodePat` Kruskal WQO & Beyond-`Primrec` `LPO` -/

/-- Finite 5-symbol signature faithfully encoding `PNP.ComputablePeanoProof.CodePat` (including
unary natural-number literals). -/
inductive CodePatSym : Type where
  -- Unary numeral zero `0`.
  | natZero : CodePatSym
  -- Unary numeral successor `S`.
  | natSucc : CodePatSym
  -- Pattern constructor `CodePat.const`.
  | patConst : CodePatSym
  -- Pattern constructor `CodePat.pair`.
  | patPair : CodePatSym
  -- Pattern constructor `CodePat.succPair`.
  | patSuccPair : CodePatSym
  deriving DecidableEq, Repr

/-- `CodePatSym` is finite (5 symbols). -/
instance : Finite CodePatSym :=
  Finite.of_equiv (Fin 5)
    { toFun := fun i =>
        match i.1 with
        | 0 => .natZero | 1 => .natSucc | 2 => .patConst | 3 => .patPair | _ => .patSuccPair
      invFun := fun s =>
        match s with
        | .natZero => ⟨0, by omega⟩ | .natSucc => ⟨1, by omega⟩
        | .patConst => ⟨2, by omega⟩ | .patPair => ⟨3, by omega⟩
        | .patSuccPair => ⟨4, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
        | _ + 5, hi => omega
      right_inv := fun s => by cases s <;> rfl }

/-- Encode a natural number as a unary ground term over `CodePatSym`. -/
def natToCodePatTerm : Nat → FTerm CodePatSym Empty
  | 0 => .app .natZero []
  | n + 1 => .app .natSucc [natToCodePatTerm n]

/-- `natToCodePatTerm` is injective. -/
theorem natToCodePatTerm_injective : ∀ {m n : Nat},
    natToCodePatTerm m = natToCodePatTerm n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
    simp only [natToCodePatTerm, FTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    exact congrArg Nat.succ (natToCodePatTerm_injective h)

/-- Faithfully encode `PNP.ComputablePeanoProof.CodePat` into ground trees over `CodePatSym`. -/
def codePatToTerm : PNP.ComputablePeanoProof.CodePat → FTerm CodePatSym Empty
  | .const n => .app .patConst [natToCodePatTerm n]
  | .pair a b => .app .patPair [codePatToTerm a, codePatToTerm b]
  | .succPair a b => .app .patSuccPair [codePatToTerm a, codePatToTerm b]

/-- `codePatToTerm` is injective. -/
theorem codePatToTerm_injective : ∀ {p q : PNP.ComputablePeanoProof.CodePat},
    codePatToTerm p = codePatToTerm q → p = q
  | .const m, .const n, h => by
    simp only [codePatToTerm, FTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    exact congrArg _ (natToCodePatTerm_injective h)
  | .pair a₁ b₁, .pair a₂ b₂, h => by
    simp only [codePatToTerm, FTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    exact congrArg₂ _ (codePatToTerm_injective h.1) (codePatToTerm_injective h.2)
  | .succPair a₁ b₁, .succPair a₂ b₂, h => by
    simp only [codePatToTerm, FTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    exact congrArg₂ _ (codePatToTerm_injective h.1) (codePatToTerm_injective h.2)
  | .const _, .pair _ _, h => by cases h
  | .const _, .succPair _ _, h => by cases h
  | .pair _ _, .const _, h => by cases h
  | .pair _ _, .succPair _ _, h => by cases h
  | .succPair _ _, .const _, h => by cases h
  | .succPair _ _, .pair _ _, h => by cases h

/-- **Kruskal WQO on `ComputablePeanoProof.CodePat`:**
Homeomorphic embedding pulled back along `codePatToTerm` is a well-quasi-order on all Peano
derivation-checker syntactic patterns. -/
theorem codePat_treeEmb_wqo :
    IsWQO (fun p q : PNP.ComputablePeanoProof.CodePat =>
      TreeEmb CodePatSym Empty (codePatToTerm p) (codePatToTerm q)) := by
  intro f
  exact kruskal_ground_trees CodePatSym (fun n => codePatToTerm (f n))

/-- Bridge pairing `ComputablePeanoProof`'s primitive-recursive Peano proof checker with
`CodePat` Kruskal WQO and `LPO`-certified termination of the non-primitive-recursive
Ackermann TRS. -/
theorem computablePeanoProof_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    IsWQO (fun p q : PNP.ComputablePeanoProof.CodePat =>
      TreeEmb CodePatSym Empty (codePatToTerm p) (codePatToTerm q)) ∧
    SNList ackRules :=
  ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
   PNP.ComputablePeanoProof.primrecPred_badCode,
   codePat_treeEmb_wqo,
   ackTRS_terminates⟩

/-! ## Bridge 3: `PNP.AlternationCKS81Atlas` — Strong Normalization as Universal `ATM` Halting -/

/-- Compile a finitely-branching term-rewriting step enumerator `nextSteps` into a universal
configuration-graph alternating machine (`PNP.CKSAlternatingTMCore.ATM`): normal forms (no
outgoing steps) accept (`.acc`), while reducible terms branch universally (`.univ`) across
all one-step reducts. -/
def trsUnivATM {F V : Type} (nextSteps : FTerm F V → List (FTerm F V)) :
    PNP.CKSAlternatingTMCore.ATM (FTerm F V) where
  mode t := if (nextSteps t).isEmpty then .acc else .univ
  next t := nextSteps t

/-- Maximum of a list of natural numbers (0 for `[]`). -/
private def listMaxNat : List Nat → Nat
  | [] => 0
  | n :: ns => Nat.max n (listMaxNat ns)

/-- Every member of `ns` is bounded by `listMaxNat ns`. -/
private theorem le_listMaxNat {n : Nat} {ns : List Nat} (hn : n ∈ ns) : n ≤ listMaxNat ns := by
  induction ns with
  | nil => cases hn
  | cons a as ih =>
    cases hn with
    | head => exact Nat.le_max_left _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- **Strong Normalization implies Universal `ATM` Halting and Acceptance (König via `Acc`):**
If `nextSteps` soundly enumerates one-step `TRSStep R` reducts and `R` is strongly normalizing
(`SN R`), then from EVERY term `t`, `trsUnivATM nextSteps` halts within some finite depth `d`
and universally accepts (`eval d t = true`). -/
theorem sn_implies_trsUnivATM_halts_and_accepts {F V : Type}
    {R : Rule F V → Prop} (nextSteps : FTerm F V → List (FTerm F V))
    (hsound : ∀ t t', t' ∈ nextSteps t → TRSStep R t t')
    (hsn : SN R) (t : FTerm F V) :
    ∃ d : Nat, (trsUnivATM nextSteps).HaltsIn d t ∧ (trsUnivATM nextSteps).eval d t = true := by
  have hacc : Acc (flip (TRSStep R)) t := hsn.apply t
  induction hacc with
  | intro x _ ih =>
    cases hnx : nextSteps x with
    | nil =>
      refine ⟨0, ?_, ?_⟩
      · left; simp [trsUnivATM, hnx]
      · simp [PNP.CKSAlternatingTMCore.ATM.eval_zero, trsUnivATM, hnx]
    | cons y ys =>
      -- Every child `z ∈ y :: ys` has a finite halting/accepting depth by `ih`
      have hchild : ∀ z ∈ y :: ys, ∃ d : Nat,
          (trsUnivATM nextSteps).HaltsIn d z ∧ (trsUnivATM nextSteps).eval d z = true :=
        fun z hz => ih z (hsound x z (hnx ▸ hz))
      -- Bound all finitely many children simultaneously
      have hbound : ∀ (zs : List (FTerm F V)),
          (∀ z ∈ zs, ∃ d : Nat,
            (trsUnivATM nextSteps).HaltsIn d z ∧ (trsUnivATM nextSteps).eval d z = true) →
          ∃ D : Nat, ∀ z ∈ zs,
            (trsUnivATM nextSteps).HaltsIn D z ∧ (trsUnivATM nextSteps).eval D z = true := by
        intro zs
        induction zs with
        | nil => intro _; exact ⟨0, fun _ h => nomatch h⟩
        | cons a as ihas =>
          intro hall
          rcases hall a (List.mem_cons_self ..) with ⟨da, haH, haE⟩
          rcases ihas (fun z hz => hall z (List.mem_cons_of_mem _ hz)) with ⟨das, has⟩
          refine ⟨Nat.max da das, fun z hz => ?_⟩
          cases hz with
          | head =>
            exact ⟨(trsUnivATM nextSteps).haltsIn_mono_le (Nat.le_max_left _ _) haH,
              (trsUnivATM nextSteps).eval_mono_le (Nat.le_max_left _ _) haE⟩
          | tail _ hz' =>
            rcases has z hz' with ⟨hzH, hzE⟩
            exact ⟨(trsUnivATM nextSteps).haltsIn_mono_le (Nat.le_max_right _ _) hzH,
              (trsUnivATM nextSteps).eval_mono_le (Nat.le_max_right _ _) hzE⟩
      rcases hbound (y :: ys) hchild with ⟨D, hD⟩
      refine ⟨D + 1, ?_, ?_⟩
      · right; right
        intro z hz
        have hz' : z ∈ y :: ys := by simpa [trsUnivATM, hnx] using hz
        exact (hD z hz').1
      · have hmode : (trsUnivATM nextSteps).mode x = .univ := by simp [trsUnivATM, hnx]
        rw [PNP.CKSAlternatingTMCore.ATM.eval_succ_univ D hmode]
        intro z hz
        have hz' : z ∈ y :: ys := by simpa [trsUnivATM, hnx] using hz
        exact (hD z hz').2

/-- Sound root-redex step enumerator for Ackermann's TRS `ackRules`. -/
def ackRootSteps : FTerm AckSym Nat → List (FTerm AckSym Nat)
  | .app .ack [.app .zero [], y] => [ackSucc y]
  | .app .ack [.app .succ [x], .app .zero []] => [ackApp x (ackSucc ackZero)]
  | .app .ack [.app .succ [x], .app .succ [y]] => [ackApp x (ackApp (ackSucc x) y)]
  | _ => []

/-- Every transition produced by `ackRootSteps` is a valid `TRSStepList ackRules`. -/
theorem ackRootSteps_sound (t t' : FTerm AckSym Nat) (h : t' ∈ ackRootSteps t) :
    TRSStepList ackRules t t' := by
  let r1 : Rule AckSym Nat := ⟨ackApp ackZero (.var 1), ackSucc (.var 1)⟩
  let r2 : Rule AckSym Nat :=
    ⟨ackApp (ackSucc (.var 0)) ackZero, ackApp (.var 0) (ackSucc ackZero)⟩
  let r3 : Rule AckSym Nat :=
    ⟨ackApp (ackSucc (.var 0)) (ackSucc (.var 1)),
      ackApp (.var 0) (ackApp (ackSucc (.var 0)) (.var 1))⟩
  have hr1 : r1 ∈ ackRules := by simp [ackRules, r1]
  have hr2 : r2 ∈ ackRules := by simp [ackRules, r2]
  have hr3 : r3 ∈ ackRules := by simp [ackRules, r3]
  cases t with
  | var _ => simp [ackRootSteps] at h
  | app f args =>
    cases f with
    | zero => simp [ackRootSteps] at h
    | succ => simp [ackRootSteps] at h
    | ack =>
      match args with
      | [.app .zero [], y] =>
        simp only [ackRootSteps, List.mem_singleton] at h
        subst h
        simpa [r1, ackApp, ackZero, ackSucc] using
          TRSStep.root (R := (· ∈ ackRules)) hr1 (fun _ => y)
      | [.app .succ [x], .app .zero []] =>
        simp only [ackRootSteps, List.mem_singleton] at h
        subst h
        simpa [r2, ackApp, ackZero, ackSucc] using
          TRSStep.root (R := (· ∈ ackRules)) hr2 (fun _ => x)
      | [.app .succ [x], .app .succ [y]] =>
        simp only [ackRootSteps, List.mem_singleton] at h
        subst h
        simpa [r3, ackApp, ackSucc] using
          TRSStep.root (R := (· ∈ ackRules)) hr3 (fun n => if n = 0 then x else y)
      | [] => simp [ackRootSteps] at h
      | [_] => simp [ackRootSteps] at h
      | _ :: _ :: _ :: _ => simp [ackRootSteps] at h
      | [.var _, _] => simp [ackRootSteps] at h
      | [.app .ack _, _] => simp [ackRootSteps] at h
      | [.app .zero (_ :: _), _] => simp [ackRootSteps] at h
      | [.app .succ [], _] => simp [ackRootSteps] at h
      | [.app .succ (_ :: _ :: _), _] => simp [ackRootSteps] at h
      | [.app .succ [_], .var _] => simp [ackRootSteps] at h
      | [.app .succ [_], .app .ack _] => simp [ackRootSteps] at h
      | [.app .succ [_], .app .zero (_ :: _)] => simp [ackRootSteps] at h
      | [.app .succ [_], .app .succ []] => simp [ackRootSteps] at h
      | [.app .succ [_], .app .succ (_ :: _ :: _)] => simp [ackRootSteps] at h

/-- Bridge to `PNP.AlternationCKS81Atlas`: `trsUnivATM ackRootSteps` halts and universally
accepts from every Ackermann term (by `ackTRS_terminates`), paired with CKS's total halting
`qbfATM` evaluator (`AlternationCKS81Atlas.qbfATM_halts`). -/
theorem alternationCKS81_bridge :
    (∀ t : FTerm AckSym Nat, ∃ d : Nat,
      (trsUnivATM ackRootSteps).HaltsIn d t ∧ (trsUnivATM ackRootSteps).eval d t = true) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.HaltsIn qs.length ⟨qs, f⟩ ∧
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f) =
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩) :=
  ⟨fun t => sn_implies_trsUnivATM_halts_and_accepts ackRootSteps ackRootSteps_sound
      ackTRS_terminates t,
   fun qs f => ⟨PNP.AlternationCKS81Atlas.qbfATM_halts qs f,
      PNP.AlternationCKS81Atlas.qbfWord_eq_qbfATM qs f⟩⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Propositional `Formula` WQO & QBF Self-Reduction `SN` -/

/-- Finite 3-symbol propositional signature `{⊥, ∧, ¬}` matching `PNP.FiniteSearch.Formula`. -/
inductive PropSym : Type where
  -- Falsum constant `⊥` (arity 0).
  | falsum : PropSym
  -- Binary conjunction `∧` (arity 2).
  | conj : PropSym
  -- Unary negation `¬` (arity 1).
  | neg : PropSym
  deriving DecidableEq, Repr

/-- `PropSym` is finite (3 symbols). -/
instance : Finite PropSym :=
  Finite.of_equiv (Fin 3)
    { toFun := fun i => match i.1 with | 0 => .falsum | 1 => .conj | _ => .neg
      invFun := fun s =>
        match s with
        | .falsum => ⟨0, by omega⟩
        | .conj => ⟨1, by omega⟩
        | .neg => ⟨2, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | _ + 3, hi => omega
      right_inv := fun s => by cases s <;> rfl }

/-- Faithful embedding of `PNP.FiniteSearch.Formula n` into `FTerm PropSym (Fin n)`. -/
def formulaToTerm {n : Nat} : PNP.FiniteSearch.Formula n → FTerm PropSym (Fin n)
  | .var i => .var i
  | .falsum => .app .falsum []
  | .conj f g => .app .conj [formulaToTerm f, formulaToTerm g]
  | .neg f => .app .neg [formulaToTerm f]

/-- `formulaToTerm` is injective on `Formula n`. -/
theorem formulaToTerm_injective {n : Nat} : ∀ {f g : PNP.FiniteSearch.Formula n},
    formulaToTerm f = formulaToTerm g → f = g
  | .var i, .var j, h => by cases h; rfl
  | .falsum, .falsum, _ => rfl
  | .conj f₁ f₂, .conj g₁ g₂, h => by
    simp only [formulaToTerm, FTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    exact congrArg₂ _ (formulaToTerm_injective h.1) (formulaToTerm_injective h.2)
  | .neg f, .neg g, h => by
    simp only [formulaToTerm, FTerm.app.injEq, List.cons.injEq, and_true, true_and] at h
    exact congrArg _ (formulaToTerm_injective h)
  | .var _, .falsum, h => by cases h
  | .var _, .conj _ _, h => by cases h
  | .var _, .neg _, h => by cases h
  | .falsum, .var _, h => by cases h
  | .falsum, .conj _ _, h => by cases h
  | .falsum, .neg _, h => by cases h
  | .conj _ _, .var _, h => by cases h
  | .conj _ _, .falsum, h => by cases h
  | .conj _ _, .neg _, h => by cases h
  | .neg _, .var _, h => by cases h
  | .neg _, .falsum, h => by cases h
  | .neg _, .conj _ _, h => by cases h

/-- **Kruskal WQO on `n`-variable Propositional Formulas:**
For every `n : Nat`, homeomorphic embedding on `Formula n` via `formulaToTerm` is a WQO. -/
theorem formula_treeEmb_wqo (n : Nat) :
    IsWQO (fun f g : PNP.FiniteSearch.Formula n =>
      TreeEmb PropSym (Fin n) (formulaToTerm f) (formulaToTerm g)) := by
  intro seq
  exact kruskal_finite_signature PropSym (Fin n) (fun k => formulaToTerm (seq k))

/-- One-step prenex QBF self-reduction relation: `⟨q :: qs, f⟩ → ⟨qs, f.restrict b⟩`. -/
def qbfSelfRedStep :
    (Σ qs : List Bool, PNP.FiniteSearch.Formula qs.length) →
    (Σ qs : List Bool, PNP.FiniteSearch.Formula qs.length) → Prop
  | ⟨_ :: qs, f⟩, ⟨qs', f'⟩ =>
      ∃ (b : Bool) (h : qs = qs'), h ▸ f.restrict b = f'
  | ⟨[], _⟩, _ => False

/-- **Well-Foundedness of QBF Self-Reduction via `encodeQBF` Shrinkage:**
Using `PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt` as the strict reduction measure,
prenex QBF self-reduction is strongly normalizing (`WellFounded (flip qbfSelfRedStep)`). -/
theorem qbfSelfRedStep_wf : WellFounded (flip qbfSelfRedStep) := by
  let measure : (Σ qs : List Bool, PNP.FiniteSearch.Formula qs.length) → Nat :=
    fun p => (PNP.SelfReduciblePSPACE.encodeQBF p.1 p.2).length
  refine Subrelation.wf (r := InvImage (· < ·) measure) (fun {t s} h => ?_)
    (InvImage.wf measure Nat.lt_wfRel.wf)
  rcases s with ⟨qs, f⟩
  rcases t with ⟨qs', f'⟩
  cases qs with
  | nil => exact False.elim h
  | cons q qs =>
    rcases h with ⟨b, rfl, rfl⟩
    exact PNP.SelfReduciblePSPACE.encodeQBF_restrict_length_lt q qs f b

/-- Bridge to `PNP.SelfReduciblePSPACE`: combines `Formula` Kruskal WQO, well-founded QBF
self-reduction, and the 3-call Bellman local-test equivalence
`passesQBFLocalTests_iff_correct`. -/
theorem selfReduciblePSPACE_bridge :
    (∀ n, IsWQO (fun f g : PNP.FiniteSearch.Formula n =>
      TreeEmb PropSym (Fin n) (formulaToTerm f) (formulaToTerm g))) ∧
    WellFounded (flip qbfSelfRedStep) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) :=
  ⟨formula_treeEmb_wqo, qbfSelfRedStep_wf,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Double-Negation `SN` on `tautFormula` & Synthesis -/

/-- Empty strict precedence on `PropSym` (the subterm property of `LPO` alone suffices to orient
double-negation elimination `¬(¬(x)) → x`). -/
def propEmptyPrec : StrictPrec PropSym where
  gt _ _ := False
  irrefl _ h := h
  trans h _ := h

/-- The empty precedence is trivially well-founded. -/
theorem propEmptyPrec_wf : WellFounded (flip propEmptyPrec.gt) :=
  ⟨fun f => Acc.intro f (fun _ h => False.elim h)⟩

/-- Double-negation elimination rule `¬(¬(x)) → x` over `PropSym` and `Fin 0` (closed formulas). -/
def dneRule {V : Type} (v : V) : Rule PropSym V :=
  ⟨.app .neg [.app .neg [.var v]], .var v⟩

/-- Single-rule double-negation elimination TRS `{ ¬(¬(x)) → x }` over `PropSym` and `Fin 1`. -/
def dneRules : List (Rule PropSym (Fin 1)) := [dneRule ⟨0, Nat.zero_lt_one⟩]

/-- Double-negation elimination is strictly oriented by `LPO propEmptyPrec.gt` purely via the
subterm property! -/
theorem dneRules_oriented_lpo : ∀ r ∈ dneRules, LPO propEmptyPrec.gt r.lhs r.rhs := by
  intro r hr
  simp only [dneRules, List.mem_singleton] at hr
  subst hr
  exact LPO.of_subterm_gt propEmptyPrec.gt .neg _ (List.mem_cons_self ..)
    (LPO.subterm propEmptyPrec.gt .neg _ (List.mem_cons_self ..))

/-- **Strong Normalization of Double-Negation Elimination (`LPO`):** `SNList dneRules`. -/
theorem dneTRS_terminates : SNList dneRules :=
  manna_ness_termination (lpoReductionOrdering propEmptyPrec propEmptyPrec_wf) (· ∈ dneRules)
    dneRules_oriented_lpo

/-- Lift a closed `Formula 0` term into `FTerm PropSym (Fin 1)` via `Empty.elim`. -/
def closedFormulaToTerm (f : PNP.FiniteSearch.Formula 0) : FTerm PropSym (Fin 1) :=
  FTerm.mapVar Fin.elim0 (formulaToTerm f)

/-- `GrandBarrierSynthesis.tautFormula N₀` (`¬^{2N₀ + 1} ⊥`) reduces under the strongly
normalizing double-negation elimination TRS `dneRules` in `N₀` steps to the base tautology
`¬⊥`. -/
theorem tautFormula_reduces_to_not_falsum (N₀ : Nat) :
    Relation.ReflTransGen (TRSStepList dneRules)
      (closedFormulaToTerm (PNP.GrandBarrierSynthesis.tautFormula N₀))
      (.app .neg [.app .falsum []]) := by
  induction N₀ with
  | zero =>
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have hmul : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hstep : TRSStepList dneRules
        (closedFormulaToTerm (PNP.GrandBarrierSynthesis.tautFormula (k + 1)))
        (closedFormulaToTerm (PNP.GrandBarrierSynthesis.tautFormula k)) := by
      unfold PNP.GrandBarrierSynthesis.tautFormula
      rw [hmul, PNP.GrandBarrierSynthesis.iterNeg, PNP.GrandBarrierSynthesis.iterNeg]
      simp only [closedFormulaToTerm, formulaToTerm, FTerm.mapVar, FTerm.mapVar.mapVarList]
      have hr : dneRule ⟨0, Nat.zero_lt_one⟩ ∈ dneRules := List.mem_cons_self ..
      simpa [dneRule, applySubst_app] using
        TRSStep.root (R := (· ∈ dneRules)) hr
          (fun _ => FTerm.mapVar Fin.elim0
            (formulaToTerm (PNP.GrandBarrierSynthesis.iterNeg (2 * k + 1) .falsum)))
    exact Relation.ReflTransGen.head hstep ih

/-- Along the `GrandBarrierSynthesis.tautFormula` padding family, `M ≤ N` implies homeomorphic
embedding `formulaToTerm (tautFormula M) ⊴_emb formulaToTerm (tautFormula N)`. -/
theorem tautFormula_treeEmb_mono {M N : Nat} (hMN : M ≤ N) :
    TreeEmb PropSym (Fin 0)
      (formulaToTerm (PNP.GrandBarrierSynthesis.tautFormula M))
      (formulaToTerm (PNP.GrandBarrierSynthesis.tautFormula N)) := by
  induction hMN with
  | refl => exact HomeoEmb.treeEmb_refl _
  | @step K _ ih =>
    have hmul : 2 * (K + 1) + 1 = (2 * K + 1) + 2 := by omega
    unfold PNP.GrandBarrierSynthesis.tautFormula at ih ⊢
    rw [hmul]
    simp only [PNP.GrandBarrierSynthesis.iterNeg, formulaToTerm]
    exact HomeoEmb.sub (List.mem_cons_self ..) (HomeoEmb.sub (List.mem_cons_self ..) ih)

/-- Bridge to `PNP.GrandBarrierSynthesis`: combines `dneRules` strong normalization on
`tautFormula`, homeomorphic-embedding monotonicity along `tautFormula`, satisfiability
(`sat_tautFormula`), and active-variable SAT agreement
(`unconditional_constructive_separations_choice_free.1`). -/
theorem grandBarrierSynthesis_bridge :
    SNList dneRules ∧
    (∀ N₀, Relation.ReflTransGen (TRSStepList dneRules)
      (closedFormulaToTerm (PNP.GrandBarrierSynthesis.tautFormula N₀))
      (.app .neg [.app .falsum []]) ∧
      PNP.FiniteSearch.sat (PNP.GrandBarrierSynthesis.tautFormula N₀) = true ∧
      PNP.WhiteBoxTableauDiagonal.satActiveVars (PNP.GrandBarrierSynthesis.tautFormula N₀) =
        true) ∧
    (∀ {M N : Nat}, M ≤ N →
      TreeEmb PropSym (Fin 0)
        (formulaToTerm (PNP.GrandBarrierSynthesis.tautFormula M))
        (formulaToTerm (PNP.GrandBarrierSynthesis.tautFormula N))) := by
  refine ⟨dneTRS_terminates, fun N₀ => ?_, fun h => tautFormula_treeEmb_mono h⟩
  have hsat := PNP.GrandBarrierSynthesis.sat_tautFormula N₀
  have hact := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1
    (PNP.GrandBarrierSynthesis.tautFormula N₀)
  exact ⟨tautFormula_reduces_to_not_falsum N₀, hsat, hact.trans hsat⟩

/-! ## Unified Capstone: Dershowitz (1982) Term-Rewriting Termination Atlas -/

/-- **Dershowitz (1982) Complete Atlas:**
Unites all three flagship theorems (Higman/Kruskal & Simplification-Ordering Well-Foundedness;
`LPO`/`MPO` orientation of Ackermann, Distributivity, and Associativity; and the
self-embedding sharpness counterexample `f(f(x)) → f(g(f(x)))` plus kernel `decide` witnesses)
with all five genuine structural cross-module bridges (`FiniteAutomata`,
`ComputablePeanoProof`, `AlternationCKS81Atlas`, `SelfReduciblePSPACE`, and
`GrandBarrierSynthesis`). -/
theorem dershowitz82_atlas :
    -- Flagship 1: Higman, Kruskal, and Dershowitz's Simplification-Ordering Theorem
    (IsWQO (ListEmb (@Eq AckSym)) ∧
     IsWQO (TreeEmb AckSym Empty) ∧
     (∀ ord : SimplificationOrdering AckSym Empty, WellFounded (flip ord.gt))) ∧
    -- Flagship 2: Ackermann, Distributivity, and Distributivity+Associativity `SN`
    (SNList ackRules ∧ SNList distRules ∧ SNList distAssocRules) ∧
    -- Flagship 3: Self-embedding sharpness counterexample & kernel `decide` witnesses
    (SNList selfEmbRules ∧
     TreeEmb SelfEmbSym Nat selfEmbRule.lhs selfEmbRule.rhs ∧
     (∀ ord : SimplificationOrdering SelfEmbSym Nat, ¬ ord.gt selfEmbRule.lhs selfEmbRule.rhs) ∧
     (∀ prec : StrictPrec SelfEmbSym, ¬ LPO prec.gt selfEmbRule.lhs selfEmbRule.rhs) ∧
     (ackRules.all fun r => lpoBool ackPrecB r.lhs r.rhs) = true) ∧
    -- Bridge 1: `FiniteAutomata` Higman–Kruskal equivalence & `LPO`-terminating DFA TRS
    (∀ (words : List (List Bool)) (input : List Bool),
      SN (dfaRules (PNP.FiniteAutomata.compile words)) ∧
      ((PNP.FiniteAutomata.compile words).eval input ∈
          (PNP.FiniteAutomata.compile words).accept ↔
        PNP.FiniteAutomata.decideWord words input = true)) ∧
    -- Bridge 2: `ComputablePeanoProof` `CodePat` Kruskal WQO & `Primrec` vs Ackermann `SN`
    (Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
     IsWQO (fun p q : PNP.ComputablePeanoProof.CodePat =>
       TreeEmb CodePatSym Empty (codePatToTerm p) (codePatToTerm q))) ∧
    -- Bridge 3: `AlternationCKS81Atlas` universal `ATM` halting from `SN`
    (∀ t : FTerm AckSym Nat, ∃ d : Nat,
      (trsUnivATM ackRootSteps).HaltsIn d t ∧ (trsUnivATM ackRootSteps).eval d t = true) ∧
    -- Bridge 4: `SelfReduciblePSPACE` `Formula` Kruskal WQO & QBF self-reduction `SN`
    (WellFounded (flip qbfSelfRedStep) ∧
     ∀ n, IsWQO (fun f g : PNP.FiniteSearch.Formula n =>
       TreeEmb PropSym (Fin n) (formulaToTerm f) (formulaToTerm g))) ∧
    -- Bridge 5: `GrandBarrierSynthesis` `dneRules` `SN` on `tautFormula` & active-var SAT
    (SNList dneRules ∧
     ∀ N₀, Relation.ReflTransGen (TRSStepList dneRules)
       (closedFormulaToTerm (PNP.GrandBarrierSynthesis.tautFormula N₀))
       (.app .neg [.app .falsum []]) ∧
       PNP.WhiteBoxTableauDiagonal.satActiveVars (PNP.GrandBarrierSynthesis.tautFormula N₀) =
         true) :=
  ⟨⟨higman_finite_alphabet AckSym, kruskal_ground_trees AckSym,
     dershowitz_simplification_wf_ground⟩,
   dershowitz82_flagship_theorem2,
   ⟨selfEmbTRS_terminates, selfEmb_rule_embeds, selfEmb_no_simplificationOrdering,
    dershowitz82_flagship_theorem3.2.2.2.2.1, lpo_concrete_decide_witnesses.1⟩,
   fun words input => ⟨(dfa_compile_bridge words input).1, (dfa_compile_bridge words input).2.2⟩,
   ⟨computablePeanoProof_bridge.1, computablePeanoProof_bridge.2.2.1⟩,
   alternationCKS81_bridge.1,
   ⟨selfReduciblePSPACE_bridge.2.1, selfReduciblePSPACE_bridge.1⟩,
   ⟨grandBarrierSynthesis_bridge.1, fun N₀ =>
     ⟨(grandBarrierSynthesis_bridge.2.1 N₀).1, (grandBarrierSynthesis_bridge.2.1 N₀).2.2⟩⟩⟩

end PNP.TermTerminationDershowitz82Atlas
