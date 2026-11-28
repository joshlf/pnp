import PNP.ReifiedPartrec
import PNP.NumericValidation

/-!
# Axiom-Free `PrimrecAST` and `Nat.Partrec.Code` Compilation of the Numeric Proof Validator

Provides a zero-axiom (`Lean.collectAxioms = #[]`) `PrimrecAST` and `Nat.Partrec.Code`
reification of `NumericValidation.validRaw`, `NumericCheckerComputability.certificateOk`,
`modeRaw`, and canonicalized `matrixCodeRaw` (`parsedMatrixCode`).

Architecture:
- **Combinators & strong recursion:** Compact binary AST combinators, multi-way `dispatchAST`,
  and `strongRecFastAST` / `strongRecBinderFastAST` for bottom-up structural recursion.
- **Syntax decoders:** Exact AST reifications of classical `Semiterm`/`Semiformula` decoders
  (`termEntry`, `classicalEntry`) and the intuitionistic `normalized` formula parser.
- **Certificate headers, contexts & rewriting:** ASTs for multiset `contextEq`, certificate
  header validation (`certificateOkAST`), term/formula variable lifting and substitution
  (`descriptorCodeAST`), and classical-to-intuitionistic translation (`targetCodeAST`).
- **HA axioms & LJ DAG checker:** ASTs for the 26 Heyting Arithmetic base axioms, induction
  expansion, single-step LJ rule reconstruction (`reconstructAST`), DAG step folding (`runAST`),
  and the top-level compiled validator `validRawCode : Nat.Partrec.Code`.
-/

namespace PNP.NumericValidatorCode

open PNP.ReifiedPartrec
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.NumericIntuitionisticSyntax hiding listCode natToList_listCode
open PNP.NumericAnnotatedChecker
open PNP.NumericCheckerComputability PNP.NumericRuleReconstruction
open PNP.NumericFormulaAxioms PNP.NumericFormulaTemplates
open PNP.NumericFormulaOperations PNP.AnnotatedHeytingChecker PNP.StandardRoot

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

@[simp high] private theorem evalAST_pair' (a b : PrimrecAST) (n : Nat) :
    evalAST (.pair a b) n = Nat.pair (evalAST a n) (evalAST b n) := Eq.symm rfl
@[simp high] private theorem evalAST_comp' (a b : PrimrecAST) (n : Nat) :
    evalAST (.comp a b) n = evalAST a (evalAST b n) := Eq.symm rfl

@[simp] private theorem toNat_ne_zero (b : Bool) : (b.toNat != 0) = b := by cases b <;> rfl
@[simp] private theorem decide_and_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := Bool.decide_and P Q
@[simp] private theorem decide_eq_true_bool (b : Bool) : decide (b = true) = b := by cases b <;> rfl

/-! ### Pure `PrimrecAST` Combinators, Tag Dispatch, and List/Node Helpers -/

/-- Boolean conjunction (`0`/`1`) combinator on `PrimrecAST`. -/
def and2AST (a b : PrimrecAST) : PrimrecAST := .comp andBoolAST (.pair a b)
/-- Boolean disjunction (`0`/`1`) combinator on `PrimrecAST`. -/
def or2AST (a b : PrimrecAST) : PrimrecAST := .comp orBoolAST (.pair a b)
/-- Equality test (`0`/`1`) combinator on `PrimrecAST`. -/
def eq2AST (a b : PrimrecAST) : PrimrecAST := .comp eqAST (.pair a b)
/-- Strict less-than test (`0`/`1`) combinator on `PrimrecAST`. -/
def lt2AST (a b : PrimrecAST) : PrimrecAST := .comp ltAST (.pair a b)
/-- Addition combinator on `PrimrecAST`. -/
def add2AST (a b : PrimrecAST) : PrimrecAST := .comp addAST (.pair a b)
/-- Truncated subtraction combinator on `PrimrecAST`. -/
def sub2AST (a b : PrimrecAST) : PrimrecAST := .comp subAST (.pair a b)
/-- List indexing (`getD 0`) combinator on `PrimrecAST`. -/
def getD0AST (l i : PrimrecAST) : PrimrecAST := .comp listGetD0AST (.pair l i)
/-- Gödel-coded list cons combinator on `PrimrecAST`. -/
def cons2AST (h t : PrimrecAST) : PrimrecAST := .comp listConsAST (.pair h t)

/-- Evaluation equation for `and2AST`. -/
@[simp] theorem evalAST_and2AST (a b : PrimrecAST) (n : Nat) :
    evalAST (and2AST a b) n = ((evalAST a n != 0) && (evalAST b n != 0)).toNat := by simp [and2AST]
/-- Evaluation equation for `or2AST`. -/
@[simp] theorem evalAST_or2AST (a b : PrimrecAST) (n : Nat) :
    evalAST (or2AST a b) n = ((evalAST a n != 0) || (evalAST b n != 0)).toNat := by simp [or2AST]
/-- Evaluation equation for `eq2AST`. -/
@[simp] theorem evalAST_eq2AST (a b : PrimrecAST) (n : Nat) :
    evalAST (eq2AST a b) n = (decide (evalAST a n = evalAST b n)).toNat := by simp [eq2AST]
/-- Evaluation equation for `lt2AST`. -/
@[simp] theorem evalAST_lt2AST (a b : PrimrecAST) (n : Nat) :
    evalAST (lt2AST a b) n = (decide (evalAST a n < evalAST b n)).toNat := by simp [lt2AST]
/-- Evaluation equation for `add2AST`. -/
@[simp] theorem evalAST_add2AST (a b : PrimrecAST) (n : Nat) :
    evalAST (add2AST a b) n = evalAST a n + evalAST b n := by simp [add2AST]
/-- Evaluation equation for `sub2AST`. -/
@[simp] theorem evalAST_sub2AST (a b : PrimrecAST) (n : Nat) :
    evalAST (sub2AST a b) n = evalAST a n - evalAST b n := by simp [sub2AST]
/-- Evaluation equation for `getD0AST`. -/
@[simp] theorem evalAST_getD0AST (l i : PrimrecAST) (n : Nat) :
    evalAST (getD0AST l i) n = (Nat.natToList (evalAST l n)).getD (evalAST i n) 0 := by simp [getD0AST]
/-- Evaluation equation for `cons2AST`. -/
@[simp] theorem evalAST_cons2AST (h t : PrimrecAST) (n : Nat) :
    evalAST (cons2AST h t) n = Nat.pair (evalAST h n) (evalAST t n) + 1 := by simp [cons2AST]
attribute [irreducible] and2AST or2AST eq2AST lt2AST add2AST sub2AST getD0AST cons2AST

/-- `PrimrecAST` mapping a unary `PrimrecAST` `fAST` over every entry of a Gödel-coded list. -/
def map1AST (fAST : PrimrecAST) : PrimrecAST :=
  .comp (listFoldrAST (cons2AST (.comp fAST (.comp .left .right)) (.comp .right .right)))
    (.pair .zero (.pair idAST .zero))

/-- Evaluation of `map1AST fAST` maps `evalAST fAST` over `Nat.natToList e`. -/
@[simp] theorem evalAST_map1AST (fAST : PrimrecAST) (e : Nat) :
    evalAST (map1AST fAST) e = listCode ((Nat.natToList e).map (evalAST fAST)) := by
  simp only [map1AST, evalAST_comp', evalAST_pair', evalAST_zero, evalAST_idAST,
    evalAST_listFoldrAST, Nat.unpair_pair]
  generalize Nat.natToList e = l
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih]; simp [listCode]
attribute [irreducible] map1AST

private abbrev list1AST (a : PrimrecAST) : PrimrecAST := cons2AST a .zero
private abbrev list2AST (a b : PrimrecAST) : PrimrecAST := cons2AST a (list1AST b)
private abbrev list3AST (a b c : PrimrecAST) : PrimrecAST := cons2AST a (list2AST b c)

@[simp] private theorem syntax_listCode_eq (l : List Nat) :
    PNP.NumericIntuitionisticSyntax.listCode l = PNP.ReifiedPartrec.listCode l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [PNP.NumericIntuitionisticSyntax.listCode, PNP.ReifiedPartrec.listCode, ih]

/-- `PrimrecAST` encoding a tagged AST node `Nat.pair tag flds + 1`. -/
def nodeAST : PrimrecAST := .comp .succ idAST
/-- Evaluation of `nodeAST` on `Nat.pair tag flds` returns `Nat.pair tag flds + 1`. -/
@[simp] theorem evalAST_nodeAST (tag flds : Nat) :
    evalAST nodeAST (Nat.pair tag flds) = Nat.pair tag flds + 1 := by simp [nodeAST]
attribute [irreducible] nodeAST

private abbrev node0AST (tag : Nat) : PrimrecAST := constAST (Nat.pair tag 0 + 1)
private abbrev node1AST (tag a : PrimrecAST) : PrimrecAST := .comp nodeAST (.pair tag (list1AST a))
private abbrev node2AST (tag a b : PrimrecAST) : PrimrecAST := .comp nodeAST (.pair tag (list2AST a b))
private abbrev node3AST (tag a b c : PrimrecAST) : PrimrecAST := .comp nodeAST (.pair tag (list3AST a b c))

/-- `PrimrecAST` concatenating two Gödel-coded lists. -/
def listAppendAST : PrimrecAST := .comp (listFoldrAST (.comp listConsAST .right)) (.pair .zero idAST)
/-- Evaluation of `listAppendAST` matches list concatenation on `Nat.natToList`. -/
@[simp] theorem evalAST_listAppendAST (a b : Nat) :
    evalAST listAppendAST (Nat.pair a b) = listCode (Nat.natToList a ++ Nat.natToList b) := by
  simp only [listAppendAST, evalAST_comp', evalAST_pair', evalAST_zero, evalAST_idAST,
    evalAST_listFoldrAST, evalAST_listConsAST, evalAST_right, Nat.unpair_pair]
  generalize Nat.natToList a = l
  induction l with
  | nil => simp
  | cons x xs ih => simp [listCode, ih]

/-- `PrimrecAST` returning `x + 1` for `some x` or `0` for `none` on list indexing `l[i]?`. -/
def listGetOptAST : PrimrecAST :=
  let d := PrimrecAST.comp listDropAST idAST
  iteAST d (.comp .succ (.comp listHeadAST d)) .zero

/-- Evaluation of `listGetOptAST` encodes `l[i]?` as `0` (`none`) or `enc x + 1` (`some x`). -/
@[simp] theorem evalAST_listGetOptAST {α : Type*} (enc : α → Nat) (l : List α) (i : Nat) :
    evalAST listGetOptAST (Nat.pair (listCode (l.map enc)) i) =
      match l[i]? with | none => 0 | some x => enc x + 1 := by
  simp only [listGetOptAST, evalAST_iteAST, evalAST_comp', evalAST_idAST, evalAST_listDropAST,
    evalAST_succ, evalAST_listHeadAST, evalAST_zero, natToList_listCode]
  by_cases hi : i < l.length
  · have hi' : i < (l.map enc).length := by simpa using hi
    rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi']; simp [listCode]
  · have hi' : (l.map enc).length ≤ i := by simp [Nat.le_of_not_lt hi]
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), List.drop_eq_nil_of_le hi']
    simp [listCode]
attribute [irreducible] listAppendAST listGetOptAST

/-- Offset-indexed multi-way branch combinator dispatching `tagAST` across `bs` starting at index `k`, with fallback `defAST`. -/
def dispatchAST (tagAST : PrimrecAST) : Nat → List PrimrecAST → PrimrecAST → PrimrecAST
  | _, [], defAST => defAST
  | k, b :: bs, defAST => iteAST (eq2AST tagAST (constAST k)) b (dispatchAST tagAST (k + 1) bs defAST)

/-- General evaluation equation for `dispatchAST tagAST k bs defAST`. -/
theorem evalAST_dispatchAST (tagAST : PrimrecAST) (k : Nat) (bs : List PrimrecAST)
    (defAST : PrimrecAST) (x : Nat) :
    evalAST (dispatchAST tagAST k bs defAST) x =
      if evalAST tagAST x < k then evalAST defAST x
      else match bs[evalAST tagAST x - k]? with
        | some b => evalAST b x
        | none => evalAST defAST x := by
  induction bs generalizing k with
  | nil => simp [dispatchAST]
  | cons b bs ih =>
    simp only [dispatchAST, evalAST_iteAST, evalAST_eq2AST, evalAST_constAST]
    by_cases hlt : evalAST tagAST x < k
    · simp [hlt, Nat.ne_of_lt hlt, ih (k + 1), Nat.lt_succ_of_lt hlt]
    · by_cases heq : evalAST tagAST x = k
      · simp [hlt, heq]
      · have hgt : k + 1 ≤ evalAST tagAST x := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
        have hsub : evalAST tagAST x - k = (evalAST tagAST x - (k + 1)) + 1 := by
          rw [Nat.sub_add_eq]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hgt))).symm
        simp [hlt, heq, ih (k + 1), Nat.not_lt_of_ge hgt, hsub]

/-- Zero-based evaluation equation for `dispatchAST tagAST 0 bs defAST`. -/
theorem evalAST_dispatch0AST (tagAST : PrimrecAST) (bs : List PrimrecAST)
    (defAST : PrimrecAST) (x : Nat) :
    evalAST (dispatchAST tagAST 0 bs defAST) x =
      match bs[evalAST tagAST x]? with
      | some b => evalAST b x
      | none => evalAST defAST x := by
  simpa using evalAST_dispatchAST tagAST 0 bs defAST x

/-- Specialized zero-based dispatch equation given `evalAST tagAST x = t`. -/
theorem evalAST_dispatch0_of_eq {tagAST : PrimrecAST} {bs : List PrimrecAST}
    {defAST : PrimrecAST} {x t : Nat} (ht : evalAST tagAST x = t) :
    evalAST (dispatchAST tagAST 0 bs defAST) x =
      match bs[t]? with
      | some b => evalAST b x
      | none => evalAST defAST x := by
  rw [evalAST_dispatch0AST, ht]
attribute [irreducible] dispatchAST

/-- Context-carrying strong recursion AST building a bottom-up history table via `listSnocAST`. -/
def strongRecFastAST (step : PrimrecAST) : PrimrecAST :=
  let table := PrimrecAST.prec .zero (.comp listSnocAST (.pair (.comp .right .right) (.comp step (.pair .left .right))))
  getD0AST (.comp table (.pair .left (.comp .succ .right))) .right

/-- Unfolding equation for `strongRecFastAST` against `List.range n`. -/
theorem evalAST_strongRecFastAST (step : PrimrecAST) (ctx n : Nat) :
    evalAST (strongRecFastAST step) (Nat.pair ctx n) =
      evalAST step (Nat.pair ctx (Nat.pair n
        (listCode ((List.range n).map (fun j => evalAST (strongRecFastAST step) (Nat.pair ctx j)))))) := by
  have hsnoc (f : Nat → Nat) (x m : Nat) : ((List.range m).map f ++ [x]).getD m 0 = x := by
    simp [List.getD_eq_getElem?_getD]
  let table := PrimrecAST.prec .zero (.comp listSnocAST (.pair (.comp .right .right) (.comp step (.pair .left .right))))
  have htab : ∀ m : Nat, evalAST table (Nat.pair ctx m) =
      listCode ((List.range m).map (fun j => evalAST (strongRecFastAST step) (Nat.pair ctx j))) := fun m => by
    induction m with
    | zero => simp [table, listCode]
    | succ m ih =>
      rw [show evalAST table (Nat.pair ctx (m + 1)) = _ from evalAST_prec_succ _ _ ctx m]
      simp only [evalAST_comp', evalAST_listSnocAST, evalAST_pair', evalAST_right, evalAST_left, Nat.unpair_pair]
      have hval : evalAST (strongRecFastAST step) (Nat.pair ctx m) =
          evalAST step (Nat.pair ctx (Nat.pair m (evalAST table (Nat.pair ctx m)))) := by
        simp only [strongRecFastAST, evalAST_comp', evalAST_getD0AST, evalAST_pair', evalAST_left,
          evalAST_succ, evalAST_right, Nat.unpair_pair]
        rw [show evalAST table (Nat.pair ctx (m + 1)) = _ from evalAST_prec_succ _ _ ctx m]
        simp only [evalAST_comp', evalAST_listSnocAST, evalAST_pair', evalAST_right, evalAST_left,
          Nat.unpair_pair, ih, natToList_listCode]
        dsimp only [table] at ih
        rw [ih, natToList_listCode]
        exact hsnoc _ _ m
      rw [← hval, ih, natToList_listCode, List.range_succ, List.map_append, List.map_singleton]
  conv_lhs => unfold strongRecFastAST
  simp only [evalAST_comp', evalAST_getD0AST, evalAST_pair', evalAST_left,
    evalAST_succ, evalAST_right, Nat.unpair_pair]
  rw [show evalAST table (Nat.pair ctx (n + 1)) = _ from evalAST_prec_succ _ _ ctx n]
  simp only [evalAST_comp', evalAST_listSnocAST, evalAST_pair', evalAST_right, evalAST_left,
    Nat.unpair_pair, natToList_listCode]
  have htn := htab n; dsimp only [table] at htn; rw [htn, natToList_listCode]
  exact hsnoc (fun j => evalAST (strongRecFastAST step) (Nat.pair ctx j)) _ n
attribute [irreducible] strongRecFastAST

private theorem eval_rec2 {f step : PrimrecAST} (hf : f = strongRecFastAST step) (ctx n : Nat) :
    evalAST f (Nat.pair ctx n) =
      evalAST step (Nat.pair ctx (Nat.pair n (listCode ((List.range n).map (fun j => evalAST f (Nat.pair ctx j)))))) := by
  subst hf; exact evalAST_strongRecFastAST step ctx n

/-- Binder-aware strong recursion AST updating context via `qParam` when crossing a quantifier binder. -/
def strongRecBinderFastAST (qParam step : PrimrecAST) : PrimrecAST :=
  let initRow := PrimrecAST.comp (.prec .zero (.comp listSnocAST (.pair (.comp .right .right) .zero)))
    (.pair .zero (.comp .succ (.comp .succ .right)))
  let outer := PrimrecAST.left
  let k := PrimrecAST.comp .left .right
  let st := PrimrecAST.comp .right .right
  let qk := PrimrecAST.comp .left st; let rowAcc := PrimrecAST.comp .right st
  let e_in := PrimrecAST.comp .left (.comp .right outer)
  let prev_in := PrimrecAST.comp .right (.comp .right outer)
  let hSame := getD0AST prev_in k
  let hNext := getD0AST prev_in (.comp .succ k)
  let val := PrimrecAST.comp step (.pair qk (.pair e_in (.pair hSame hNext)))
  let innerInit := PrimrecAST.pair (.comp .left .left) .zero
  let innerStep := PrimrecAST.pair (.comp qParam qk)
    (.comp listSnocAST (.pair rowAcc (.comp listSnocAST (.pair hSame val))))
  let bound := sub2AST (.comp .succ (.comp .right .left)) (.comp .left .right)
  let nextRow := PrimrecAST.comp .right (.comp (.prec innerInit innerStep) (.pair idAST bound))
  let finalRow := PrimrecAST.comp (.prec initRow nextRow) (.pair idAST (.comp .succ .right))
  getD0AST (getD0AST finalRow .zero) .right

/-- Evaluation of `strongRecBinderFastAST` matches `binderRec`. -/
theorem evalAST_strongRecBinderFastAST (qParam step : PrimrecAST) (a0 e0 : Nat) :
    evalAST (strongRecBinderFastAST qParam step) (Nat.pair a0 e0) =
      binderRec (evalAST qParam)
        (fun a e hSame hNext => evalAST step (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))) a0 e0 := by
  let q := evalAST qParam
  let stF := fun a e hSame hNext => evalAST step (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))
  let p := Nat.pair a0 e0
  let initRow := PrimrecAST.comp (.prec .zero (.comp listSnocAST (.pair (.comp .right .right) .zero)))
    (.pair .zero (.comp .succ (.comp .succ .right)))
  let outer := PrimrecAST.left
  let k := PrimrecAST.comp .left .right
  let st := PrimrecAST.comp .right .right
  let qk := PrimrecAST.comp .left st; let rowAcc := PrimrecAST.comp .right st
  let e_in := PrimrecAST.comp .left (.comp .right outer)
  let prev_in := PrimrecAST.comp .right (.comp .right outer)
  let hSame := getD0AST prev_in k
  let hNext := getD0AST prev_in (.comp .succ k)
  let val := PrimrecAST.comp step (.pair qk (.pair e_in (.pair hSame hNext)))
  let innerInit := PrimrecAST.pair (.comp .left .left) .zero
  let innerStep := PrimrecAST.pair (.comp qParam qk)
    (.comp listSnocAST (.pair rowAcc (.comp listSnocAST (.pair hSame val))))
  let bound := sub2AST (.comp .succ (.comp .right .left)) (.comp .left .right)
  let nextRow := PrimrecAST.comp .right (.comp (.prec innerInit innerStep) (.pair idAST bound))
  have hzeroList : ∀ m : Nat,
      evalAST (.prec .zero (.comp listSnocAST (.pair (.comp .right .right) .zero))) (Nat.pair 0 m) =
        listCode ((List.range m).map (fun _ => 0)) := fun m => by
    induction m with
    | zero => simp [listCode]
    | succ m ih =>
      rw [evalAST_prec_succ, ih]
      simp [List.range_succ, List.map_append]
  have hsnoc (l : List Nat) (x k : Nat) (h : l.length = k) : (l ++ [x]).getD k 0 = x := by
    subst h; simp [List.getD_eq_getElem?_getD]
  have hrow : ∀ e ≤ e0 + 1, evalAST (.prec initRow nextRow) (Nat.pair p e) =
      listCode ((List.range (e0 + 2 - e)).map (fun j => listCode (binderHist q stF e (q^[j] a0)))) := fun e he => by
    induction e with
    | zero =>
      rw [evalAST_prec_zero, Nat.sub_zero]
      simp only [initRow, p, evalAST_comp', evalAST_pair', evalAST_zero, evalAST_succ, evalAST_right,
        Nat.unpair_pair, hzeroList (e0 + 2), binderHist, listCode]
    | succ e ih =>
      rw [evalAST_prec_succ, ih (Nat.le_of_succ_le he)]
      let prevVal := listCode ((List.range (e0 + 2 - e)).map (fun j => listCode (binderHist q stF e (q^[j] a0))))
      let outerVal := Nat.pair p (Nat.pair e prevVal)
      have hinner : ∀ m ≤ e0 + 1 - e,
          evalAST (.prec innerInit innerStep) (Nat.pair outerVal m) =
            Nat.pair (q^[m] a0)
              (listCode ((List.range m).map (fun j => listCode (binderHist q stF (e + 1) (q^[j] a0))))) := fun m hm => by
        induction m with
        | zero => simp [innerInit, outerVal, p, listCode]
        | succ m ihm =>
          rw [evalAST_prec_succ, ihm (Nat.le_of_succ_le hm)]
          have hm1 : m + 1 < e0 + 2 - e := (Nat.succ_sub (Nat.le_of_succ_le he)).symm ▸ Nat.lt_succ_of_le hm
          have hm0 : m < e0 + 2 - e := Nat.lt_of_succ_lt hm1
          simp only [innerStep, qk, rowAcc, hSame, hNext, val, prev_in, e_in, outer, k, st, outerVal, p,
            evalAST_pair', evalAST_comp', evalAST_left, evalAST_right, evalAST_succ, evalAST_listSnocAST,
            evalAST_getD0AST, Nat.unpair_pair, natToList_listCode]
          dsimp only [prevVal]
          rw [natToList_listCode]
          have hg0 : ((List.range (e0 + 2 - e)).map (fun j => listCode (binderHist q stF e (q^[j] a0)))).getD m 0 =
              listCode (binderHist q stF e (q^[m] a0)) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_range hm0]
          have hg1 : ((List.range (e0 + 2 - e)).map (fun j => listCode (binderHist q stF e (q^[j] a0)))).getD (m + 1) 0 =
              listCode (binderHist q stF e (q (q^[m] a0))) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_range hm1, Function.iterate_succ_apply']
          rw [hg0, hg1, natToList_listCode]
          simp only [Function.iterate_succ_apply', List.range_succ, List.map_append, List.map_singleton,
            binderHist, q, stF]
      simp only [nextRow, bound, evalAST_comp', evalAST_right, evalAST_pair', evalAST_idAST,
        evalAST_sub2AST, evalAST_succ, evalAST_left, Nat.unpair_pair, p]
      change (evalAST (.prec innerInit innerStep) (Nat.pair outerVal (e0 + 1 - e))).unpair.2 = _
      rw [hinner (e0 + 1 - e) (Nat.le_refl _), Nat.unpair_pair, Nat.succ_sub_succ]
  have he1 := hrow (e0 + 1) (Nat.le_refl _)
  rw [Nat.succ_sub_succ, Nat.add_sub_cancel_left] at he1
  unfold strongRecBinderFastAST
  simp only [evalAST_comp', evalAST_getD0AST, evalAST_pair', evalAST_idAST, evalAST_succ,
    evalAST_right, evalAST_zero, Nat.unpair_pair]
  change (Nat.natToList ((Nat.natToList (evalAST (.prec initRow nextRow) (Nat.pair p (e0 + 1)))).getD 0 0)).getD e0 0 = _
  rw [he1, natToList_listCode]
  simp only [List.range_one, List.map, Function.iterate_zero_apply, List.getD_cons_zero,
    natToList_listCode, binderHist]
  exact hsnoc _ _ e0 (by rw [binderHist_eq_map]; simp)
attribute [irreducible] strongRecBinderFastAST

private theorem range_getD {f : Nat → Nat} {n j : Nat} (hj : j < n) :
    ((List.range n).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

/-! ### Classical `Semiterm` and `Semiformula` Decoders (`termEntry`, `classicalEntry`) -/

private theorem lor_func_entry (k e : Nat) :
    encode (decode e : Option ((ℒₒᵣ).Func k)) = if (k = 0 ∨ k = 2) ∧ e < 2 then e + 1 else 0 := by
  match k, e with
  | 0, 0 | 0, 1 | 2, 0 | 2, 1 => rfl
  | 0, _ + 2 | 1, _ | 2, _ + 2 | _ + 3, _ => simp [Encodable.decode]

private theorem lor_rel_entry (k e : Nat) :
    encode (decode e : Option ((ℒₒᵣ).Rel k)) = if k = 2 ∧ e < 2 then e + 1 else 0 := by
  match k, e with
  | 2, 0 | 2, 1 => rfl
  | 0, _ | 1, _ | 2, _ + 2 | _ + 3, _ => simp [Encodable.decode]

/-- `PrimrecAST` implementing `FFL.FirstOrder.Semiterm.stepVec` for decoding coded term argument vectors. -/
def stepVecAST : PrimrecAST :=
  let tCode := PrimrecAST.left
  let j := PrimrecAST.comp .left .right; let acc := PrimrecAST.comp .right .right
  let tj := getD0AST tCode j
  let step := iteAST (and2AST tj acc)
    (.comp .succ (.comp .succ (.pair (.comp predAST tj) (.comp predAST acc)))) .zero
  .comp (listFoldrAST step) (.pair .left (.pair .right (constAST 1)))

/-- Evaluation of `stepVecAST` matches `FFL.FirstOrder.Semiterm.stepVec`. -/
@[simp] theorem evalAST_stepVecAST (T l : List Nat) :
    evalAST stepVecAST (Nat.pair (listCode T) (listCode l)) = FFL.FirstOrder.Semiterm.stepVec T l := by
  simp only [stepVecAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right, evalAST_constAST,
    evalAST_listFoldrAST, Nat.unpair_pair, natToList_listCode]
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, FFL.FirstOrder.Semiterm.stepVec_cons, ih]
    simp only [evalAST_iteAST, evalAST_comp', evalAST_and2AST, evalAST_getD0AST, evalAST_pair',
      evalAST_left, evalAST_right, evalAST_succ, evalAST_predAST, evalAST_zero, Nat.unpair_pair,
      natToList_listCode]
    cases T.getD j 0 <;> cases FFL.FirstOrder.Semiterm.stepVec T l <;> simp
attribute [irreducible] stepVecAST

private def mkTermStepAST (fvarEntryAST : PrimrecAST) : PrimrecAST :=
  let n := PrimrecAST.left
  let e := PrimrecAST.comp .left .right; let hist := PrimrecAST.comp .right .right
  let d := PrimrecAST.comp predAST e
  let tag := PrimrecAST.comp .left d; let rest := PrimrecAST.comp .right d
  let arity := PrimrecAST.comp .left rest; let r2 := PrimrecAST.comp .right rest
  let ef := PrimrecAST.comp .left r2; let ev := PrimrecAST.comp .right r2
  let fv := PrimrecAST.comp fvarEntryAST rest
  let sv := PrimrecAST.comp stepVecAST (.pair hist ev)
  let funcOk := and2AST (or2AST (eq2AST arity .zero) (eq2AST arity (constAST 2))) (lt2AST ef (constAST 2))
  let b0 := iteAST (lt2AST rest n) (.comp .succ (.comp .succ (.pair .zero rest))) .zero
  let b1 := iteAST fv (.comp .succ (.comp .succ (.pair (constAST 1) (.comp predAST fv)))) .zero
  let b2 := iteAST (and2AST (eq2AST (.comp listLenAST ev) arity) (and2AST funcOk sv))
    (.comp .succ (.comp .succ (.pair (constAST 2) (.pair arity (.pair ef (.comp predAST sv)))))) .zero
  iteAST e (dispatchAST tag 0 [b0, b1, b2] .zero) .zero

private theorem evalAST_mkTermStepAST {ξ : Type*} [Primcodable ξ] {fvarEntryAST : PrimrecAST}
    (hfv : ∀ x : Nat, evalAST fvarEntryAST x = encode (decode x : Option ξ))
    (n e : Nat) (T : List Nat) (hT : T.length = e) :
    evalAST (mkTermStepAST fvarEntryAST) (Nat.pair n (Nat.pair e (listCode T))) =
      FFL.FirstOrder.Semiterm.step (L := ℒₒᵣ) (ξ := ξ) n T := by
  subst hT
  unfold mkTermStepAST
  cases hl : T.length with
  | zero => simp [FFL.FirstOrder.Semiterm.step, hl]
  | succ d =>
    have hsv : evalAST stepVecAST (Nat.pair (listCode T) d.unpair.2.unpair.2.unpair.2) =
        FFL.FirstOrder.Semiterm.stepVec T (Nat.natToList d.unpair.2.unpair.2.unpair.2) := by
      conv_lhs => rw [← listCode_natToList d.unpair.2.unpair.2.unpair.2]
      exact evalAST_stepVecAST _ _
    rw [evalAST_iteAST]
    have he : evalAST (.comp .left .right) (Nat.pair n (Nat.pair (d + 1) (listCode T))) = d + 1 := by simp
    rw [he]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evalAST_dispatch0_of_eq (t := d.unpair.1) (by simp)]
    simp only [FFL.FirstOrder.Semiterm.step, hl, FFL.FirstOrder.Semiterm.stepBody]
    rcases htag : d.unpair.1 with _ | _ | _ | k
    · simp only [List.getElem?_cons_zero, ↓reduceIte, evalAST_iteAST, evalAST_comp', evalAST_lt2AST,
        evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ, evalAST_zero,
        Nat.unpair_pair, Nat.add_sub_cancel]
      by_cases hz : d.unpair.2 < n <;> simp [hz]
    · simp only [show ¬ (1 = 0) by omega, List.getElem?_cons_succ, List.getElem?_cons_zero,
        ↓reduceIte, evalAST_iteAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right,
        evalAST_predAST, evalAST_succ, evalAST_constAST, evalAST_zero, Nat.unpair_pair,
        Nat.add_sub_cancel, hfv]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [lor_func_entry]
      simp only [show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte, evalAST_iteAST,
        evalAST_comp', evalAST_and2AST, evalAST_or2AST, evalAST_eq2AST, evalAST_lt2AST,
        evalAST_listLenAST, evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST,
        evalAST_succ, evalAST_constAST, evalAST_zero, Nat.unpair_pair, Nat.add_sub_cancel, hsv]
      by_cases hlen : (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 <;>
        by_cases ha0 : d.unpair.2.unpair.1 = 0 <;>
        by_cases ha2 : d.unpair.2.unpair.1 = 2 <;>
        by_cases he' : d.unpair.2.unpair.2.unpair.1 < 2 <;>
        cases FFL.FirstOrder.Semiterm.stepVec T (Nat.natToList d.unpair.2.unpair.2.unpair.2) <;>
        simp [hlen, ha0, ha2, he']
    · simp [List.getElem?_cons_succ, show ¬ (k + 3 = 0) by omega,
        show ¬ (k + 3 = 1) by omega, show ¬ (k + 3 = 2) by omega]
attribute [irreducible] mkTermStepAST

/-- Parameterized `PrimrecAST` decoding classical `Semiterm` entries given a free-variable decoder `fvarEntryAST`. -/
def mkTermEntryAST (fvarEntryAST : PrimrecAST) : PrimrecAST := strongRecFastAST (mkTermStepAST fvarEntryAST)

private theorem evalAST_mkTermEntryAST {ξ : Type*} [Primcodable ξ] {fvarEntryAST : PrimrecAST}
    (hfv : ∀ x : Nat, evalAST fvarEntryAST x = encode (decode x : Option ξ)) (n e : Nat) :
    evalAST (mkTermEntryAST fvarEntryAST) (Nat.pair n e) = termEntry (ζ := ξ) n e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [eval_rec2 (f := mkTermEntryAST fvarEntryAST) rfl]
    have htab : (List.range e).map (fun j => evalAST (mkTermEntryAST fvarEntryAST) (Nat.pair n j)) =
        FFL.FirstOrder.Semiterm.table (L := ℒₒᵣ) (ξ := ξ) n e :=
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj)
    rw [htab, evalAST_mkTermStepAST hfv n e _ (FFL.FirstOrder.Semiterm.table_length n e),
      FFL.FirstOrder.Semiterm.step_table]
    rfl

/-- Concrete `PrimrecAST` decoding classical `Semiterm` codes with `Nat` free variables. -/
def termEntryNatAST : PrimrecAST := mkTermEntryAST .succ
/-- Concrete `PrimrecAST` decoding classical closed `Semiterm` codes (`Empty` free variables). -/
def termEntryEmptyAST : PrimrecAST := mkTermEntryAST .zero

/-- Evaluation of `termEntryNatAST` matches `termEntry (ζ := Nat)`. -/
@[simp] theorem evalAST_termEntryNatAST (n e : Nat) :
    evalAST termEntryNatAST (Nat.pair n e) = termEntry (ζ := Nat) n e :=
  evalAST_mkTermEntryAST (fun _ => rfl) n e

/-- Evaluation of `termEntryEmptyAST` matches `termEntry (ζ := Empty)`. -/
@[simp] theorem evalAST_termEntryEmptyAST (n e : Nat) :
    evalAST termEntryEmptyAST (Nat.pair n e) = termEntry (ζ := Empty) n e :=
  evalAST_mkTermEntryAST (fun _ => rfl) n e
attribute [irreducible] termEntryNatAST termEntryEmptyAST

/-- `PrimrecAST` implementing `FFL.FirstOrder.Semiformula.stepVecT` for closed term vectors (`ξ := Empty`). -/
def stepVecTEmptyAST : PrimrecAST :=
  let combine := iteAST (and2AST .left .right)
    (.comp .succ (.comp .succ (.pair (.comp predAST .left) (.comp predAST .right)))) .zero
  let step := PrimrecAST.comp combine
    (.pair (.comp termEntryEmptyAST (.pair .left (.comp .left .right))) (.comp .right .right))
  .comp (listFoldrAST step) (.pair .left (.pair .right (constAST 1)))

/-- Evaluation of `stepVecTEmptyAST` matches `FFL.FirstOrder.Semiformula.stepVecT`. -/
@[simp] theorem evalAST_stepVecTEmptyAST (n : Nat) (l : List Nat) :
    evalAST stepVecTEmptyAST (Nat.pair n (listCode l)) =
      FFL.FirstOrder.Semiformula.stepVecT (L := ℒₒᵣ) (ξ := Empty) n l := by
  simp only [stepVecTEmptyAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right,
    evalAST_constAST, evalAST_listFoldrAST, Nat.unpair_pair, natToList_listCode]
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, FFL.FirstOrder.Semiformula.stepVecT_cons, ih]
    simp only [evalAST_iteAST, evalAST_comp', evalAST_and2AST, evalAST_termEntryEmptyAST,
      evalAST_pair', evalAST_left, evalAST_right, evalAST_succ, evalAST_predAST, evalAST_zero,
      Nat.unpair_pair, termEntry]
    cases encode (decode j : Option (Semiterm ℒₒᵣ Empty n)) <;>
      cases FFL.FirstOrder.Semiformula.stepVecT (L := ℒₒᵣ) (ξ := Empty) n l <;> simp
attribute [irreducible] stepVecTEmptyAST

private def classicalInnerAST : PrimrecAST :=
  let d := PrimrecAST.comp .left (.comp .left .left)
  let sv := PrimrecAST.comp .right (.comp .left .left)
  let v0s := PrimrecAST.comp .left (.comp .right .left)
  let v1s := PrimrecAST.comp .right (.comp .right .left)
  let v0n := PrimrecAST.right
  let tag := PrimrecAST.comp .left d; let rest := PrimrecAST.comp .right d
  let arity := PrimrecAST.comp .left rest; let r2 := PrimrecAST.comp .right rest
  let eR := PrimrecAST.comp .left r2; let ev := PrimrecAST.comp .right r2
  let relBranch (tg : Nat) := iteAST
    (and2AST (eq2AST (.comp listLenAST ev) arity)
      (and2AST (and2AST (eq2AST arity (constAST 2)) (lt2AST eR (constAST 2))) sv))
    (.comp .succ (.comp .succ (.pair (constAST tg) (.pair arity (.pair eR (.comp predAST sv)))))) .zero
  let binBranch (tg : Nat) :=
    iteAST (and2AST v0s v1s)
      (.comp .succ (.comp .succ (.pair (constAST tg) (.pair (.comp predAST v0s) (.comp predAST v1s))))) .zero
  let quantBranch (tg : Nat) :=
    iteAST v0n (.comp .succ (.comp .succ (.pair (constAST tg) (.comp predAST v0n)))) .zero
  dispatchAST tag 0
    [relBranch 0, relBranch 1, constAST (Nat.pair 2 0 + 2), constAST (Nat.pair 3 0 + 2),
     binBranch 4, binBranch 5, quantBranch 6, quantBranch 7] .zero

private def classicalStepAST : PrimrecAST :=
  let n := PrimrecAST.left; let rhs := PrimrecAST.right
  let e := PrimrecAST.comp .left rhs; let hh := PrimrecAST.comp .right rhs
  let hSame := PrimrecAST.comp .left hh; let hNext := PrimrecAST.comp .right hh
  let d := PrimrecAST.comp predAST e; let rest := PrimrecAST.comp .right d
  let ev := PrimrecAST.comp .right (.comp .right rest)
  let sv := PrimrecAST.comp stepVecTEmptyAST (.pair n ev)
  let v0s := getD0AST hSame (.comp .left rest); let v1s := getD0AST hSame (.comp .right rest)
  let v0n := getD0AST hNext rest
  iteAST e (.comp classicalInnerAST (.pair (.pair (.pair d sv) (.pair v0s v1s)) v0n)) .zero

private theorem evalAST_classicalStepAST (n e : Nat) (f : Nat → Nat → Nat) :
    evalAST classicalStepAST (Nat.pair n (Nat.pair e
      (Nat.pair (listCode ((List.range e).map (f n))) (listCode ((List.range e).map (f (n + 1))))))) =
      FFL.FirstOrder.Semiformula.step (L := ℒₒᵣ) (ξ := Empty) n e
        ((FFL.FirstOrder.Semiformula.subArgs (n, e)).map (fun b => f b.1 b.2)) := by
  unfold classicalStepAST
  cases e with
  | zero => simp [FFL.FirstOrder.Semiformula.step]
  | succ d =>
    have hd1 : d.unpair.2.unpair.1 < d + 1 :=
      Nat.lt_succ_of_le (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
    have hd2 : d.unpair.2.unpair.2 < d + 1 :=
      Nat.lt_succ_of_le (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
    have hd0 : d.unpair.2 < d + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le _)
    have hsv : evalAST stepVecTEmptyAST (Nat.pair n d.unpair.2.unpair.2.unpair.2) =
        FFL.FirstOrder.Semiformula.stepVecT (L := ℒₒᵣ) (ξ := Empty) n
          (Nat.natToList d.unpair.2.unpair.2.unpair.2) := by
      conv_lhs => rw [← listCode_natToList d.unpair.2.unpair.2.unpair.2]
      exact evalAST_stepVecTEmptyAST _ _
    rw [evalAST_iteAST]
    have he : evalAST (.comp .left .right)
        (Nat.pair n (Nat.pair (d + 1) (Nat.pair (listCode ((List.range (d + 1)).map (f n)))
          (listCode ((List.range (d + 1)).map (f (n + 1))))))) = d + 1 := by simp
    rw [he]; simp only [Nat.succ_ne_zero, ↓reduceIte, evalAST_comp']
    unfold classicalInnerAST
    rw [evalAST_dispatch0_of_eq (t := d.unpair.1) (by simp)]
    rw [FFL.FirstOrder.Semiformula.step, ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel,
      FFL.FirstOrder.Semiformula.stepBody, FFL.FirstOrder.Semiformula.subArgs_succ]
    have hrel (tg len ar eR sv : Nat) :
        (if (decide (len = ar) && (decide (ar = 2) && decide (eR < 2) && (sv != 0))).toNat = 0 then 0
         else Nat.pair tg (Nat.pair ar (Nat.pair eR (sv - 1))) + 1 + 1) =
        (if len = ar ∧ (if ar = 2 ∧ eR < 2 then eR + 1 else 0) ≠ 0 ∧ sv ≠ 0
         then Nat.pair tg (Nat.pair ar (Nat.pair ((if ar = 2 ∧ eR < 2 then eR + 1 else 0) - 1) (sv - 1))) + 2 else 0) := by
      by_cases hl : len = ar <;> by_cases ha : ar = 2 <;> by_cases hr : eR < 2 <;> cases sv <;> simp [hl, ha, hr]
    have hbin (tg a b : Nat) :
        (if (a != 0 && b != 0).toNat = 0 then 0 else Nat.pair tg (Nat.pair (a - 1) (b - 1)) + 1 + 1) =
        (if a = 0 ∨ b = 0 then 0 else Nat.pair tg (Nat.pair (a - 1) (b - 1)) + 2) := by
      cases a <;> cases b <;> rfl
    rcases htag : d.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ | k
    · dsimp only [List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_lt2AST,
        evalAST_listLenAST, evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ,
        evalAST_constAST, evalAST_zero, Nat.unpair_pair, Nat.add_sub_cancel, hsv, toNat_ne_zero, ↓reduceIte]
      rw [lor_rel_entry]; exact hrel 0 _ _ _ _
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_lt2AST,
        evalAST_listLenAST, evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ,
        evalAST_constAST, evalAST_zero, Nat.unpair_pair, Nat.add_sub_cancel, hsv, toNat_ne_zero,
        Nat.reduceEqDiff, ↓reduceIte]
      rw [lor_rel_entry]; exact hrel 1 _ _ _ _
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; simp
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; simp
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_comp', evalAST_and2AST, evalAST_getD0AST, evalAST_pair',
        evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ, evalAST_constAST, evalAST_zero,
        Nat.unpair_pair, Nat.add_sub_cancel, natToList_listCode, range_getD (f := f n) hd1,
        range_getD (f := f n) hd2, Nat.reduceEqDiff, false_or, true_or, ↓reduceIte, List.map,
        List.getD_cons_zero, List.getD_cons_succ]; exact hbin 4 _ _
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_comp', evalAST_and2AST, evalAST_getD0AST, evalAST_pair',
        evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ, evalAST_constAST, evalAST_zero,
        Nat.unpair_pair, Nat.add_sub_cancel, natToList_listCode, range_getD (f := f n) hd1,
        range_getD (f := f n) hd2, Nat.reduceEqDiff, false_or, or_true, ↓reduceIte, List.map,
        List.getD_cons_zero, List.getD_cons_succ]; exact hbin 5 _ _
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_comp', evalAST_getD0AST, evalAST_pair', evalAST_left,
        evalAST_right, evalAST_predAST, evalAST_succ, evalAST_constAST, evalAST_zero, Nat.unpair_pair,
        Nat.add_sub_cancel, natToList_listCode, range_getD (f := f (n + 1)) hd0, Nat.reduceEqDiff,
        false_or, true_or, ↓reduceIte, List.map, List.getD_cons_zero]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_comp', evalAST_getD0AST, evalAST_pair', evalAST_left,
        evalAST_right, evalAST_predAST, evalAST_succ, evalAST_constAST, evalAST_zero, Nat.unpair_pair,
        Nat.add_sub_cancel, natToList_listCode, range_getD (f := f (n + 1)) hd0, Nat.reduceEqDiff,
        false_or, or_true, ↓reduceIte, List.map, List.getD_cons_zero]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_nil]
      simp only [evalAST_zero, Nat.succ_inj, Nat.succ_ne_zero, or_self, ↓reduceIte]
attribute [irreducible] classicalStepAST

/-- `PrimrecAST` decoding classical `Semiformula` codes with `Empty` free variables (`classicalEntry`). -/
def classicalEntryEmptyAST : PrimrecAST := strongRecBinderFastAST .succ classicalStepAST

/-- Evaluation of `classicalEntryEmptyAST` matches `classicalEntry (ζ := Empty)`. -/
@[simp] theorem evalAST_classicalEntryEmptyAST (n0 e0 : Nat) :
    evalAST classicalEntryEmptyAST (Nat.pair n0 e0) = classicalEntry (ζ := Empty) n0 e0 := by
  unfold classicalEntryEmptyAST; rw [evalAST_strongRecBinderFastAST]
  let st := fun a e hSame hNext => evalAST classicalStepAST (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))
  suffices ∀ e n : Nat, binderRec (evalAST .succ) st n e = classicalEntry (ζ := Empty) n e from this e0 n0
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro n; rw [binderRec_eq]
    have hSame : (List.range e).map (binderRec (evalAST .succ) st n) =
        (List.range e).map (classicalEntry (ζ := Empty) n) :=
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj) n
    have hNext : (List.range e).map (binderRec (evalAST .succ) st (evalAST .succ n)) =
        (List.range e).map (classicalEntry (ζ := Empty) (n + 1)) :=
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj) (n + 1)
    dsimp only [st]
    rw [hSame, hNext, evalAST_classicalStepAST n e (classicalEntry (ζ := Empty))]
    exact FFL.FirstOrder.Semiformula.step_correct (L := ℒₒᵣ) (ξ := Empty) n e
attribute [irreducible] classicalEntryEmptyAST

/-! ### Intuitionistic Formula Parser (`normalized`) and Parser-Success Predicates -/

private def normalizedInnerAST : PrimrecAST :=
  let d := PrimrecAST.comp .left (.comp .left (.comp .left .left))
  let flen := PrimrecAST.comp .right (.comp .left (.comp .left .left))
  let t1 := PrimrecAST.comp .left (.comp .right (.comp .left .left))
  let t2 := PrimrecAST.comp .right (.comp .right (.comp .left .left))
  let v0s := PrimrecAST.comp .left (.comp .right .left)
  let v1s := PrimrecAST.comp .right (.comp .right .left)
  let v0n := PrimrecAST.right
  let tag := PrimrecAST.comp .left d; let flds := PrimrecAST.comp .right d
  let a0 := getD0AST flds .zero
  let b0 := iteAST (eq2AST flen .zero) (constAST (node 0 [] + 1)) .zero
  let b1 := iteAST (and2AST (eq2AST flen (constAST 3)) (and2AST (lt2AST a0 (constAST 2)) (and2AST t1 t2)))
    (.comp .succ (node3AST (constAST 1) a0 (.comp predAST t1) (.comp predAST t2))) .zero
  let binB (tg : Nat) :=
    iteAST (and2AST (eq2AST flen (constAST 2)) (and2AST v0s v1s))
      (.comp .succ (node2AST (constAST tg) (.comp predAST v0s) (.comp predAST v1s))) .zero
  let quantB (tg : Nat) :=
    iteAST (and2AST (eq2AST flen (constAST 1)) v0n)
      (.comp .succ (node1AST (constAST tg) (.comp predAST v0n))) .zero
  dispatchAST tag 0 [b0, b1, binB 2, binB 3, binB 4, quantB 5, quantB 6] .zero

private def mkNormalizedStepAST (tEntryAST : PrimrecAST) : PrimrecAST :=
  let n := PrimrecAST.left; let rhs := PrimrecAST.right
  let e := PrimrecAST.comp .left rhs; let hh := PrimrecAST.comp .right rhs
  let hSame := PrimrecAST.comp .left hh; let hNext := PrimrecAST.comp .right hh
  let d := PrimrecAST.comp predAST e; let flds := PrimrecAST.comp .right d
  let flen := PrimrecAST.comp listLenAST flds
  let a0 := getD0AST flds .zero; let a1 := getD0AST flds (constAST 1); let a2 := getD0AST flds (constAST 2)
  let t1 := PrimrecAST.comp tEntryAST (.pair n a1); let t2 := PrimrecAST.comp tEntryAST (.pair n a2)
  let v0s := getD0AST hSame a0; let v1s := getD0AST hSame a1; let v0n := getD0AST hNext a0
  iteAST e (.comp normalizedInnerAST (.pair (.pair (.pair (.pair d flen) (.pair t1 t2)) (.pair v0s v1s)) v0n)) .zero

private theorem evalAST_mkNormalizedStepAST {ζ : Type*} [Primcodable ζ] {tEntryAST : PrimrecAST}
    (ht : ∀ n e : Nat, evalAST tEntryAST (Nat.pair n e) = termEntry (ζ := ζ) n e)
    (n e : Nat) (f : Nat → Nat → Nat) :
    evalAST (mkNormalizedStepAST tEntryAST) (Nat.pair n (Nat.pair e
      (Nat.pair (listCode ((List.range e).map (f n))) (listCode ((List.range e).map (f (n + 1))))))) =
      PNP.NumericIntuitionisticSyntax.step (ζ := ζ) n e
        ((PNP.NumericIntuitionisticSyntax.subArgs (n, e)).map (fun b => f b.1 b.2)) := by
  unfold mkNormalizedStepAST
  cases e with
  | zero => simp [PNP.NumericIntuitionisticSyntax.step]
  | succ d =>
    have ha0 : arg d 0 < d + 1 := Nat.lt_succ_of_le (arg_le d 0)
    have ha1 : arg d 1 < d + 1 := Nat.lt_succ_of_le (arg_le d 1)
    have harg (i : Nat) : (Nat.natToList d.unpair.2).getD i 0 = arg d i := rfl
    have hflen : (Nat.natToList d.unpair.2).length = (fields d).length := rfl
    rw [evalAST_iteAST]
    have he : evalAST (.comp .left .right)
        (Nat.pair n (Nat.pair (d + 1) (Nat.pair (listCode ((List.range (d + 1)).map (f n)))
          (listCode ((List.range (d + 1)).map (f (n + 1))))))) = d + 1 := by simp
    rw [he]; simp only [Nat.succ_ne_zero, ↓reduceIte, evalAST_comp']
    unfold normalizedInnerAST
    rw [evalAST_dispatch0_of_eq (t := d.unpair.1) (by simp)]
    simp only [PNP.NumericIntuitionisticSyntax.step, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      PNP.NumericIntuitionisticSyntax.stepBody, PNP.NumericIntuitionisticSyntax.subArgs]
    have hbinB (tg len a b : Nat) :
        (if (decide (len = 2) && (a != 0 && b != 0)).toNat = 0 then 0
         else Nat.pair tg (Nat.pair (a - 1) (Nat.pair (b - 1) 0 + 1) + 1) + 1 + 1) =
        (if len = 2 ∧ a ≠ 0 ∧ b ≠ 0 then node tg [a - 1, b - 1] + 1 else 0) := by
      by_cases hl : len = 2 <;> cases a <;> cases b <;> simp [hl, node, listCode]
    have hquantB (tg len a : Nat) :
        (if (decide (len = 1) && (a != 0)).toNat = 0 then 0
         else Nat.pair tg (Nat.pair (a - 1) 0 + 1) + 1 + 1) =
        (if len = 1 ∧ a ≠ 0 then node tg [a - 1] + 1 else 0) := by
      by_cases hl : len = 1 <;> cases a <;> simp [hl, node, listCode]
    match htag : d.unpair.1 with
    | 0 =>
      simp only [htag, List.getElem?_cons_zero, evalAST_iteAST, evalAST_comp', evalAST_eq2AST,
        evalAST_listLenAST, evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST,
        evalAST_zero, evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hflen, ↓reduceIte]
      by_cases hl : (fields d).length = 0 <;> simp [hl]
    | 1 =>
      simp only [htag, List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_iteAST, evalAST_comp',
        evalAST_and2AST, evalAST_eq2AST, evalAST_lt2AST, evalAST_listLenAST, evalAST_getD0AST,
        evalAST_nodeAST, evalAST_cons2AST, evalAST_pair', evalAST_left, evalAST_right,
        evalAST_predAST, evalAST_succ, evalAST_constAST, evalAST_zero, Nat.unpair_pair,
        Nat.add_sub_cancel, harg, hflen, ht, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hl : (fields d).length = 3 <;> by_cases hr : arg d 0 < 2 <;>
        cases termEntry (ζ := ζ) n (arg d 1) <;> cases termEntry (ζ := ζ) n (arg d 2) <;>
        simp [hl, hr, node, listCode]
    | 2 | 3 | 4 =>
      simp only [htag, List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_iteAST, evalAST_comp',
        evalAST_and2AST, evalAST_eq2AST, evalAST_listLenAST, evalAST_getD0AST, evalAST_nodeAST,
        evalAST_cons2AST, evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ,
        evalAST_constAST, evalAST_zero, Nat.unpair_pair, Nat.add_sub_cancel, natToList_listCode,
        harg, hflen, range_getD (f := f n) ha0, range_getD (f := f n) ha1, toNat_ne_zero,
        Nat.reduceEqDiff, false_or, true_or, or_true, ↓reduceIte, List.map,
        List.getD_cons_zero, List.getD_cons_succ]
      exact hbinB _ _ _ _
    | 5 | 6 =>
      simp only [htag, List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_iteAST, evalAST_comp',
        evalAST_and2AST, evalAST_eq2AST, evalAST_listLenAST, evalAST_getD0AST, evalAST_nodeAST,
        evalAST_cons2AST, evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ,
        evalAST_constAST, evalAST_zero, Nat.unpair_pair, Nat.add_sub_cancel, natToList_listCode,
        harg, hflen, range_getD (f := f (n + 1)) ha0, toNat_ne_zero, Nat.reduceEqDiff,
        false_or, true_or, or_true, ↓reduceIte, List.map, List.getD_cons_zero]
      exact hquantB _ _ _
    | t + 7 =>
      have h {c} (hc : c < 7) : t + 7 ≠ c := fun he => Nat.not_lt_of_ge (Nat.le_add_left 7 t) (he ▸ hc)
      simp only [htag, List.getElem?_cons_succ, List.getElem?_nil, evalAST_zero,
        h (by decide : 0 < 7), h (by decide : 1 < 7), h (by decide : 2 < 7), h (by decide : 3 < 7),
        h (by decide : 4 < 7), h (by decide : 5 < 7), h (by decide : 6 < 7), or_self, ↓reduceIte]
attribute [irreducible] mkNormalizedStepAST

/-- Parameterized `PrimrecAST` parsing and normalizing intuitionistic formula codes given a term decoder `tEntryAST`. -/
def mkNormalizedAST (tEntryAST : PrimrecAST) : PrimrecAST :=
  strongRecBinderFastAST .succ (mkNormalizedStepAST tEntryAST)

private theorem evalAST_mkNormalizedAST {ζ : Type*} [Primcodable ζ] {tEntryAST : PrimrecAST}
    (ht : ∀ n e : Nat, evalAST tEntryAST (Nat.pair n e) = termEntry (ζ := ζ) n e) (n0 e0 : Nat) :
    evalAST (mkNormalizedAST tEntryAST) (Nat.pair n0 e0) = normalized (ζ := ζ) n0 e0 := by
  unfold mkNormalizedAST; rw [evalAST_strongRecBinderFastAST]
  let st := fun a e hSame hNext =>
    evalAST (mkNormalizedStepAST tEntryAST) (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))
  suffices ∀ e n : Nat, binderRec (evalAST .succ) st n e = normalized (ζ := ζ) n e from this e0 n0
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro n; rw [binderRec_eq]
    have hSame : (List.range e).map (binderRec (evalAST .succ) st n) =
        (List.range e).map (normalized (ζ := ζ) n) :=
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj) n
    have hNext : (List.range e).map (binderRec (evalAST .succ) st (evalAST .succ n)) =
        (List.range e).map (normalized (ζ := ζ) (n + 1)) :=
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj) (n + 1)
    dsimp only [st]
    rw [hSame, hNext, evalAST_mkNormalizedStepAST ht n e (normalized (ζ := ζ))]
    exact PNP.NumericIntuitionisticSyntax.step_correct (ζ := ζ) n e

/-- Concrete `PrimrecAST` normalizing intuitionistic formulas with `Nat` free variables. -/
def normalizedNatAST : PrimrecAST := mkNormalizedAST termEntryNatAST
/-- Concrete `PrimrecAST` normalizing closed intuitionistic formulas (`Empty` free variables). -/
def normalizedEmptyAST : PrimrecAST := mkNormalizedAST termEntryEmptyAST

/-- Evaluation of `normalizedNatAST` matches `normalized (ζ := Nat)`. -/
@[simp] theorem evalAST_normalizedNatAST (n e : Nat) :
    evalAST normalizedNatAST (Nat.pair n e) = normalized (ζ := Nat) n e :=
  evalAST_mkNormalizedAST evalAST_termEntryNatAST n e

/-- Evaluation of `normalizedEmptyAST` matches `normalized (ζ := Empty)`. -/
@[simp] theorem evalAST_normalizedEmptyAST (n e : Nat) :
    evalAST normalizedEmptyAST (Nat.pair n e) = normalized (ζ := Empty) n e :=
  evalAST_mkNormalizedAST evalAST_termEntryEmptyAST n e
attribute [irreducible] normalizedNatAST normalizedEmptyAST

/-! ### Contexts, Parser-Success Predicates, and Certificate Header ASTs -/

/-- `PrimrecAST` counting occurrences of `a` in a Gödel-coded list `l`. -/
def occurrencesAST : PrimrecAST :=
  let a := PrimrecAST.left; let b := PrimrecAST.comp .left .right; let acc := PrimrecAST.comp .right .right
  .comp (listFoldrAST (iteAST (eq2AST a b) (.comp .succ acc) acc)) (.pair .left (.pair .right .zero))

/-- Evaluation of `occurrencesAST` matches `occurrences a l`. -/
@[simp] theorem evalAST_occurrencesAST (a : Nat) (l : List Nat) :
    evalAST occurrencesAST (Nat.pair a (listCode l)) = occurrences a l := by
  simp only [occurrencesAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right, evalAST_zero,
    evalAST_listFoldrAST, Nat.unpair_pair, natToList_listCode, occurrences]
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    by_cases h : a = b <;> simp [h]
attribute [irreducible] occurrencesAST

/-- `PrimrecAST` deciding multiset equality `contextEq l r` of two coded contexts. -/
def contextEqAST : PrimrecAST :=
  let l := PrimrecAST.comp .left .left; let r := PrimrecAST.comp .right .left
  let a := PrimrecAST.comp .left .right; let b := PrimrecAST.comp .right .right
  let step := and2AST (eq2AST (.comp occurrencesAST (.pair a l)) (.comp occurrencesAST (.pair a r))) b
  .comp (listFoldrAST step) (.pair idAST (.pair listAppendAST (constAST 1)))

/-- Evaluation of `contextEqAST` matches `(contextEq l r).toNat`. -/
@[simp] theorem evalAST_contextEqAST (l r : List Nat) :
    evalAST contextEqAST (Nat.pair (listCode l) (listCode r)) = (contextEq l r).toNat := by
  simp only [contextEqAST, evalAST_comp', evalAST_pair', evalAST_idAST, evalAST_listAppendAST,
    evalAST_constAST, evalAST_listFoldrAST, Nat.unpair_pair, natToList_listCode, contextEq]
  generalize l ++ r = u
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp only [evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_occurrencesAST, evalAST_pair',
      evalAST_left, evalAST_right, Nat.unpair_pair]
    by_cases h : occurrences a l = occurrences a r <;> cases List.foldr _ true u <;> simp [h]
attribute [irreducible] contextEqAST

/-- `PrimrecAST` checking that every element of a Gödel-coded list satisfies Boolean AST `fAST`. -/
def allOkAST (fAST : PrimrecAST) : PrimrecAST :=
  .comp (listFoldrAST (and2AST (.comp fAST (.comp .left .right)) (.comp .right .right)))
    (.pair .zero (.pair idAST (constAST 1)))

/-- Evaluation of `allOkAST fAST` matches `(allOk f (Nat.natToList e)).toNat`. -/
theorem evalAST_allOkAST {fAST : PrimrecAST} {f : Nat → Bool}
    (hf : ∀ q, evalAST fAST q = (f q).toNat) (e : Nat) :
    evalAST (allOkAST fAST) e = (allOk f (Nat.natToList e)).toNat := by
  simp only [allOkAST, evalAST_comp', evalAST_pair', evalAST_zero, evalAST_idAST, evalAST_constAST,
    evalAST_listFoldrAST, Nat.unpair_pair, allOk]
  generalize Nat.natToList e = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    simp only [evalAST_comp', evalAST_and2AST, evalAST_left, evalAST_right,
      Nat.unpair_pair, hf]
    cases f q <;> cases List.foldr _ true l <;> simp

/-- `PrimrecAST` checking well-formedness of an intuitionistic formula code (`formulaOk`). -/
def formulaOkAST : PrimrecAST := .comp toBoolAST normalizedNatAST
/-- `PrimrecAST` checking well-formedness of a closed intuitionistic sentence code (`sentenceOk`). -/
def sentenceOkAST : PrimrecAST := .comp toBoolAST normalizedEmptyAST
/-- `PrimrecAST` checking well-formedness of a coded formula context (`contextOk`). -/
def contextOkAST : PrimrecAST := allOkAST (.comp formulaOkAST (.pair .zero idAST))
/-- `PrimrecAST` checking well-formedness of an optional succedent head formula (`headOk`). -/
def headOkAST : PrimrecAST := iteAST idAST (.comp formulaOkAST (.pair .zero predAST)) (constAST 1)
/-- `PrimrecAST` checking well-formedness of a `0`-semiterm code (`termOk`). -/
def termOkAST : PrimrecAST := .comp toBoolAST (.comp termEntryNatAST (.pair .zero idAST))

/-- Evaluation of `formulaOkAST` matches `(formulaOk n e).toNat`. -/
@[simp] theorem evalAST_formulaOkAST (n e : Nat) :
    evalAST formulaOkAST (Nat.pair n e) = (formulaOk n e).toNat := by
  simp only [formulaOkAST, evalAST_comp', evalAST_toBoolAST, evalAST_normalizedNatAST, formulaOk, wellformed]
  cases normalized (ζ := Nat) n e <;> rfl

/-- Evaluation of `sentenceOkAST` matches `(sentenceOk n e).toNat`. -/
@[simp] theorem evalAST_sentenceOkAST (n e : Nat) :
    evalAST sentenceOkAST (Nat.pair n e) = (sentenceOk n e).toNat := by
  simp only [sentenceOkAST, evalAST_comp', evalAST_toBoolAST, evalAST_normalizedEmptyAST, sentenceOk, wellformed]
  cases normalized (ζ := Empty) n e <;> rfl

/-- Evaluation of `contextOkAST` matches `(contextOk q).toNat`. -/
@[simp] theorem evalAST_contextOkAST (q : Nat) :
    evalAST contextOkAST q = (contextOk q).toNat := by
  have hc : contextOk q = allOk (formulaOk 0) (Nat.natToList q) := by
    unfold contextOk parseContext
    rw [← allOk_parseList]
    congr 1; funext x; exact (formulaOk_eq 0 x).symm
  rw [hc, contextOkAST]
  exact evalAST_allOkAST (f := formulaOk 0)
    (fun x => by simp only [evalAST_comp', evalAST_formulaOkAST, evalAST_pair', evalAST_zero, evalAST_idAST]) q

/-- Evaluation of `headOkAST` matches `(headOk q).toNat`. -/
@[simp] theorem evalAST_headOkAST (q : Nat) :
    evalAST headOkAST q = (headOk q).toNat := by
  cases q with
  | zero =>
    have h0 : headOk 0 = true := rfl
    rw [h0]
    simp only [headOkAST, evalAST_iteAST, evalAST_idAST, ↓reduceIte, evalAST_constAST]; rfl
  | succ d =>
    have hd : headOk (d + 1) = formulaOk 0 d := by
      unfold headOk decodeHead; rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel, formulaOk_eq]
      cases ofNat (ξ := Nat) 0 d <;> rfl
    rw [hd]
    simp only [headOkAST, evalAST_iteAST, evalAST_idAST, Nat.succ_ne_zero, ↓reduceIte,
      evalAST_comp', evalAST_pair', evalAST_zero, evalAST_predAST, Nat.add_sub_cancel, evalAST_formulaOkAST]

/-- Evaluation of `termOkAST` matches `(termOk q).toNat`. -/
@[simp] theorem evalAST_termOkAST (q : Nat) :
    evalAST termOkAST q = (termOk q).toNat := by
  have ht : termOk q = decide (termEntry (ζ := Nat) 0 q ≠ 0) := by
    unfold termOk termEntry
    cases (decode q : Option (SyntacticTerm ℒₒᵣ)) <;> rfl
  rw [ht]; simp only [termOkAST, evalAST_comp', evalAST_toBoolAST, evalAST_termEntryNatAST,
    evalAST_pair', evalAST_zero, evalAST_idAST]
  cases termEntry (ζ := Nat) 0 q <;> rfl
attribute [irreducible] allOkAST formulaOkAST sentenceOkAST contextOkAST headOkAST termOkAST

private def ruleOkPackedAST : PrimrecAST :=
  let rest := PrimrecAST.right
  let len := PrimrecAST.comp .left rest
  let ctxs := PrimrecAST.comp .left (.comp .right rest)
  let fs := PrimrecAST.comp .left (.comp .right (.comp .right rest))
  let tmc := PrimrecAST.comp .left (.comp .right (.comp .right (.comp .right rest)))
  let hds := PrimrecAST.comp .right (.comp .right (.comp .right (.comp .right rest)))
  let c0 := getD0AST ctxs .zero; let c1 := getD0AST ctxs (constAST 1)
  let f0a := getD0AST fs .zero; let f0b := getD0AST fs (constAST 1)
  let f0c := getD0AST fs (constAST 2); let f0d := getD0AST fs (constAST 3)
  let f1b := getD0AST fs (constAST 4)
  let hdc := getD0AST hds .zero; let hdd := getD0AST hds (constAST 1); let hde := getD0AST hds (constAST 2)
  let r0 := and2AST (eq2AST len (constAST 1)) f0a
  let r1 := and2AST (eq2AST len (constAST 4)) (and2AST c0 (and2AST c1 (and2AST f0c hdd)))
  let r23 := and2AST (eq2AST len (constAST 3)) (and2AST c0 (and2AST f0b hdc))
  let r4 := and2AST (eq2AST len (constAST 2)) (and2AST c0 f0b)
  let r56 := eq2AST len .zero
  let r791112 := and2AST (eq2AST len (constAST 3)) (and2AST c0 (and2AST f0b f0c))
  let r8 := and2AST (eq2AST len (constAST 5)) (and2AST c0 (and2AST c1 (and2AST f0c (and2AST f0d hde))))
  let r1013 := and2AST (eq2AST len (constAST 4)) (and2AST c0 (and2AST f0b (and2AST f0c hdd)))
  let r14 := and2AST (eq2AST len (constAST 2)) (and2AST c0 f1b)
  let r15 := and2AST (eq2AST len (constAST 4)) (and2AST c0 (and2AST f1b (and2AST tmc hdd)))
  let r16 := and2AST (eq2AST len (constAST 3)) (and2AST c0 (and2AST f1b tmc))
  let r17 := and2AST (eq2AST len (constAST 3)) (and2AST c0 (and2AST f1b hdc))
  dispatchAST .left 0 [r0, r1, r23, r23, r4, r56, r56, r791112, r8, r791112, r1013, r791112, r791112,
    r1013, r14, r15, r16, r17] .zero

private theorem evalAST_ruleOkPackedAST (t len : Nat) (c0 c1 f0a f0b f0c f0d f1b tmc hdc hdd hde : Bool) :
    evalAST ruleOkPackedAST
      (Nat.pair t
        (Nat.pair len
          (Nat.pair (listCode [c0.toNat, c1.toNat])
            (Nat.pair (listCode [f0a.toNat, f0b.toNat, f0c.toNat, f0d.toNat, f1b.toNat])
              (Nat.pair tmc.toNat (listCode [hdc.toNat, hdd.toNat, hde.toNat])))))) =
      (if t = 0 then decide (len = 1 ∧ f0a = true) else
       if t = 1 then decide (len = 4 ∧ c0 = true ∧ c1 = true ∧ f0c = true ∧ hdd = true) else
       if t = 2 ∨ t = 3 then decide (len = 3 ∧ c0 = true ∧ f0b = true ∧ hdc = true) else
       if t = 4 then decide (len = 2 ∧ c0 = true ∧ f0b = true) else
       if t = 5 ∨ t = 6 then decide (len = 0) else
       if t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 12 then decide (len = 3 ∧ c0 = true ∧ f0b = true ∧ f0c = true) else
       if t = 8 then decide (len = 5 ∧ c0 = true ∧ c1 = true ∧ f0c = true ∧ f0d = true ∧ hde = true) else
       if t = 10 ∨ t = 13 then decide (len = 4 ∧ c0 = true ∧ f0b = true ∧ f0c = true ∧ hdd = true) else
       if t = 14 then decide (len = 2 ∧ c0 = true ∧ f1b = true) else
       if t = 15 then decide (len = 4 ∧ c0 = true ∧ f1b = true ∧ tmc = true ∧ hdd = true) else
       if t = 16 then decide (len = 3 ∧ c0 = true ∧ f1b = true ∧ tmc = true) else
       if t = 17 then decide (len = 3 ∧ c0 = true ∧ f1b = true ∧ hdc = true) else false).toNat := by
  unfold ruleOkPackedAST
  rw [evalAST_dispatch0_of_eq (t := t) (by simp only [evalAST_left, Nat.unpair_pair])]
  by_cases ht : t < 18
  · interval_cases t <;>
      (dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero];
       simp only [evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_getD0AST, evalAST_left,
         evalAST_right, evalAST_constAST, evalAST_zero, Nat.unpair_pair, natToList_listCode,
         List.getD_cons_zero, List.getD_cons_succ, toNat_ne_zero,
         decide_and_eq, decide_eq_true_bool, Bool.and_assoc,
         Nat.reduceEqDiff, false_or, true_or, or_false, or_true, ite_true, ite_false])
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), evalAST_zero]
    have hne (c : Nat) (hc : c < 18) : t ≠ c := fun h => ht (h ▸ hc)
    have h2 {a b} (ha : a < 18) (hb : b < 18) : ¬ (t = a ∨ t = b) := by rintro (rfl | rfl) <;> exact ht ‹_›
    have h4 {a b c d} (ha : a < 18) (hb : b < 18) (hc : c < 18) (hd : d < 18) : ¬ (t = a ∨ t = b ∨ t = c ∨ t = d) := by
      rintro (rfl | rfl | rfl | rfl) <;> exact ht ‹_›
    rw [ite_eq_right (hne 0 (by decide)), ite_eq_right (hne 1 (by decide)),
      ite_eq_right (h2 (by decide) (by decide)), ite_eq_right (hne 4 (by decide)),
      ite_eq_right (h2 (by decide) (by decide)), ite_eq_right (h4 (by decide) (by decide) (by decide) (by decide)),
      ite_eq_right (hne 8 (by decide)), ite_eq_right (h2 (by decide) (by decide)),
      ite_eq_right (hne 14 (by decide)), ite_eq_right (hne 15 (by decide)),
      ite_eq_right (hne 16 (by decide)), ite_eq_right (hne 17 (by decide))]
    rfl
attribute [irreducible] ruleOkPackedAST

private def ruleOkArgsAST : PrimrecAST :=
  let d := PrimrecAST.comp predAST idAST
  let t := PrimrecAST.comp .left d; let l := PrimrecAST.comp .right d
  let len := PrimrecAST.comp listLenAST l
  let a := getD0AST l .zero; let b := getD0AST l (constAST 1); let c := getD0AST l (constAST 2)
  let dd := getD0AST l (constAST 3); let e := getD0AST l (constAST 4)
  let ctxs := PrimrecAST.comp (map1AST contextOkAST) (list2AST a b)
  let fInputs := cons2AST (.pair .zero a) (cons2AST (.pair .zero b) (cons2AST (.pair .zero c)
    (cons2AST (.pair .zero dd) (list1AST (.pair (constAST 1) b)))))
  let fs := PrimrecAST.comp (map1AST formulaOkAST) fInputs
  let hds := PrimrecAST.comp (map1AST headOkAST) (list3AST c dd e)
  .pair t (.pair len (.pair ctxs (.pair fs (.pair (.comp termOkAST c) hds))))

private theorem evalAST_ruleOkArgsAST (m : Nat) :
    evalAST ruleOkArgsAST (m + 1) =
      let l := fields m
      let a := l.getD 0 0; let b := l.getD 1 0; let c := l.getD 2 0; let d := l.getD 3 0; let e := l.getD 4 0
      Nat.pair m.unpair.1
        (Nat.pair l.length
          (Nat.pair (listCode [(contextOk a).toNat, (contextOk b).toNat])
            (Nat.pair (listCode [(formulaOk 0 a).toNat, (formulaOk 0 b).toNat, (formulaOk 0 c).toNat,
                (formulaOk 0 d).toNat, (formulaOk 1 b).toNat])
              (Nat.pair (termOk c).toNat
                (listCode [(headOk c).toNat, (headOk d).toNat, (headOk e).toNat]))))) := by
  have hf : Nat.natToList m.unpair.2 = fields m := rfl
  have hl0 : Nat.natToList 0 = [] := by simp [Nat.natToList]
  have hcons (x y : Nat) : Nat.natToList (Nat.pair x y + 1) = x :: Nat.natToList y := by
    simp [Nat.natToList]
  simp only [ruleOkArgsAST, evalAST_pair', evalAST_comp', evalAST_left, evalAST_right, evalAST_predAST,
    evalAST_idAST, evalAST_zero, evalAST_constAST, evalAST_listLenAST, evalAST_getD0AST,
    evalAST_cons2AST, evalAST_map1AST, hcons, hl0, List.map,
    evalAST_formulaOkAST, evalAST_contextOkAST, evalAST_headOkAST, evalAST_termOkAST,
    Nat.add_sub_cancel, hf]
attribute [irreducible] ruleOkArgsAST

/-- `PrimrecAST` checking syntactic validity of an encoded LJ inference rule (`ruleOk`). -/
def ruleOkAST : PrimrecAST := iteAST idAST (.comp ruleOkPackedAST ruleOkArgsAST) .zero

/-- Evaluation of `ruleOkAST` matches `(ruleOk q).toNat`. -/
@[simp] theorem evalAST_ruleOkAST (q : Nat) :
    evalAST ruleOkAST q = (ruleOk q).toNat := by
  cases q with
  | zero =>
    simp only [ruleOkAST, evalAST_iteAST, evalAST_idAST, ↓reduceIte, evalAST_zero, ruleOk]; rfl
  | succ m =>
    rw [ruleOkAST, evalAST_iteAST, evalAST_idAST, ite_eq_right (Nat.succ_ne_zero m),
      evalAST_comp', evalAST_ruleOkArgsAST, evalAST_ruleOkPackedAST]
    simp only [ruleOk, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
attribute [irreducible] ruleOkAST

/-- `PrimrecAST` checking syntactic validity of a coded LJ sequent judgment `(Γ, Ξ)` (`judgmentOk`). -/
def judgmentOkAST : PrimrecAST :=
  and2AST (eq2AST listLenAST (constAST 2))
    (and2AST (.comp contextOkAST (getD0AST idAST .zero)) (.comp headOkAST (getD0AST idAST (constAST 1))))

/-- Evaluation of `judgmentOkAST` matches `(judgmentOk q).toNat`. -/
@[simp] theorem evalAST_judgmentOkAST (q : Nat) :
    evalAST judgmentOkAST q = (judgmentOk q).toNat := by
  dsimp only [judgmentOk]
  simp only [judgmentOkAST, evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_listLenAST,
    evalAST_contextOkAST, evalAST_headOkAST, evalAST_getD0AST, evalAST_idAST,
    evalAST_constAST, evalAST_zero,
    toNat_ne_zero, decide_and_eq, decide_eq_true_bool, Bool.and_assoc]
attribute [irreducible] judgmentOkAST

/-- `PrimrecAST` checking syntactic validity of a coded proof-DAG node (`nodeOk`). -/
def nodeOkAST : PrimrecAST :=
  and2AST (eq2AST listLenAST (constAST 3))
    (and2AST (.comp judgmentOkAST (getD0AST idAST .zero)) (.comp ruleOkAST (getD0AST idAST (constAST 1))))

/-- Evaluation of `nodeOkAST` matches `(nodeOk q).toNat`. -/
@[simp] theorem evalAST_nodeOkAST (q : Nat) :
    evalAST nodeOkAST q = (nodeOk q).toNat := by
  dsimp only [nodeOk]
  simp only [nodeOkAST, evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_listLenAST,
    evalAST_judgmentOkAST, evalAST_ruleOkAST, evalAST_getD0AST, evalAST_idAST,
    evalAST_constAST, evalAST_zero,
    toNat_ne_zero, decide_and_eq, decide_eq_true_bool, Bool.and_assoc]

/-- `PrimrecAST` checking whether a base-axiom index is `< 26` (`baseOk`). -/
def baseOkAST : PrimrecAST := lt2AST idAST (constAST 26)
/-- Evaluation of `baseOkAST` matches `(baseOk q).toNat`. -/
@[simp] theorem evalAST_baseOkAST (q : Nat) : evalAST baseOkAST q = (baseOk q).toNat := by
  simp only [baseOkAST, evalAST_lt2AST, evalAST_idAST, evalAST_constAST, baseOk]
attribute [irreducible] nodeOkAST baseOkAST

/-- `PrimrecAST` checking syntactic validity of a coded HA axiom citation (`axiomOk`). -/
def axiomOkAST : PrimrecAST :=
  let d := PrimrecAST.comp predAST idAST
  let t := PrimrecAST.comp .left d; let l := PrimrecAST.comp .right d
  let len := PrimrecAST.comp listLenAST l
  let a0 := getD0AST l .zero; let a1 := getD0AST l (constAST 1)
  let b0 := and2AST (eq2AST len (constAST 1)) (.comp baseOkAST a0)
  let b1 := and2AST (eq2AST len (constAST 2)) (.comp sentenceOkAST (.pair (.comp .succ a0) a1))
  iteAST idAST (dispatchAST t 0 [b0, b1] .zero) .zero

/-- Evaluation of `axiomOkAST` matches `(axiomOk q).toNat`. -/
@[simp] theorem evalAST_axiomOkAST (q : Nat) :
    evalAST axiomOkAST q = (axiomOk q).toNat := by
  cases q with
  | zero =>
    simp only [axiomOkAST, evalAST_iteAST, evalAST_idAST, ↓reduceIte, evalAST_zero, axiomOk]; rfl
  | succ m =>
    have hf : Nat.natToList m.unpair.2 = fields m := rfl
    unfold axiomOkAST
    rw [evalAST_iteAST, evalAST_idAST]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evalAST_dispatch0_of_eq (t := m.unpair.1)
      (by simp only [evalAST_comp', evalAST_left, evalAST_predAST, evalAST_idAST, Nat.add_sub_cancel])]
    dsimp only [axiomOk]
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    rcases htag : m.unpair.1 with _ | _ | k
    · dsimp only [List.getElem?_cons_zero]
      simp only [evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_listLenAST,
        evalAST_baseOkAST, evalAST_getD0AST, evalAST_right, evalAST_predAST,
        evalAST_idAST, evalAST_constAST, evalAST_zero, Nat.add_sub_cancel, hf,
        toNat_ne_zero, decide_and_eq, decide_eq_true_bool, ↓reduceIte]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_listLenAST,
        evalAST_sentenceOkAST, evalAST_getD0AST, evalAST_pair', evalAST_right, evalAST_predAST,
        evalAST_idAST, evalAST_succ, evalAST_constAST, evalAST_zero, Nat.unpair_pair,
        Nat.add_sub_cancel, hf, toNat_ne_zero, decide_and_eq, decide_eq_true_bool,
        Nat.reduceEqDiff, ↓reduceIte]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_nil]
      simp only [evalAST_zero, show ¬ (k + 1 + 1 = 0) by omega, show ¬ (k + 1 + 1 = 1) by omega,
        ↓reduceIte, Bool.toNat_false]
attribute [irreducible] axiomOkAST

/-- `PrimrecAST` checking structural well-formedness of a 5-field certificate header (`certificateOk`). -/
def certificateOkAST : PrimrecAST :=
  let q0 := getD0AST idAST .zero; let q1 := getD0AST idAST (constAST 1)
  let q2 := getD0AST idAST (constAST 2); let q3 := getD0AST idAST (constAST 3)
  and2AST (eq2AST listLenAST (constAST 5))
    (and2AST (lt2AST q0 (constAST 2))
      (and2AST (.comp toBoolAST (.comp classicalEntryEmptyAST (.pair (constAST 1) q1)))
        (and2AST (.comp (allOkAST axiomOkAST) q2) (.comp (allOkAST nodeOkAST) q3))))

/-- Evaluation of `certificateOkAST` matches `(certificateOk q).toNat`. -/
@[simp] theorem evalAST_certificateOkAST (q : Nat) :
    evalAST certificateOkAST q = (certificateOk q).toNat := by
  have hcls (a : Nat) : (decode a : Option (ArithmeticSemisentence 1)).isSome =
      decide (classicalEntry (ζ := Empty) 1 a ≠ 0) := by
    unfold classicalEntry; cases (decode a : Option (ArithmeticSemisentence 1)) <;> rfl
  have htoBool (x : Nat) : ((if x = 0 then 0 else 1) != 0) = decide (x ≠ 0) := by cases x <;> rfl
  dsimp only [certificateOk]
  rw [hcls]
  simp only [certificateOkAST, evalAST_comp', evalAST_and2AST, evalAST_eq2AST, evalAST_lt2AST,
    evalAST_listLenAST, evalAST_toBoolAST, evalAST_classicalEntryEmptyAST, evalAST_getD0AST,
    evalAST_pair', evalAST_idAST, evalAST_constAST, evalAST_zero,
    evalAST_allOkAST evalAST_axiomOkAST, evalAST_allOkAST evalAST_nodeOkAST,
    toNat_ne_zero, htoBool, decide_and_eq, decide_eq_true_bool, Bool.and_assoc]
attribute [irreducible] certificateOkAST

/-- `PrimrecAST` canonicalizing a raw classical 1-semiformula code (`parsedMatrixCode`). -/
def parsedMatrixCodeAST : PrimrecAST :=
  .comp predAST (.comp classicalEntryEmptyAST (.pair (constAST 1) idAST))

/-- Evaluation of `parsedMatrixCodeAST` matches `parsedMatrixCode a`. -/
@[simp] theorem evalAST_parsedMatrixCodeAST (a : Nat) :
    evalAST parsedMatrixCodeAST a = parsedMatrixCode a := by
  have hp : parsedMatrixCode a = classicalEntry (ζ := Empty) 1 a - 1 := by
    unfold parsedMatrixCode classicalEntry
    cases (decode a : Option (ArithmeticSemisentence 1)) <;> rfl
  rw [hp]
  simp only [parsedMatrixCodeAST, evalAST_comp', evalAST_predAST, evalAST_classicalEntryEmptyAST,
    evalAST_pair', evalAST_constAST, evalAST_idAST]
attribute [irreducible] parsedMatrixCodeAST

/-- `PrimrecAST` extracting the canonicalized matrix code from a valid certificate (`matrixCodeRaw`). -/
def matrixCodeRawAST : PrimrecAST :=
  iteAST certificateOkAST (.comp parsedMatrixCodeAST (getD0AST idAST (constAST 1))) .zero

/-- Evaluation of `matrixCodeRawAST` matches `matrixCodeRaw q`. -/
@[simp] theorem evalAST_matrixCodeRawAST (q : Nat) :
    evalAST matrixCodeRawAST q = matrixCodeRaw q := by
  simp only [matrixCodeRawAST, evalAST_iteAST, evalAST_certificateOkAST, evalAST_comp',
    evalAST_parsedMatrixCodeAST, evalAST_getD0AST, evalAST_idAST,
    evalAST_constAST, evalAST_zero, matrixCodeRaw]
  cases certificateOk q <;> rfl

/-- Evaluation of `matrixCodeRawAST` agrees with `NumericAnnotatedChecker.matrixCode q`. -/
theorem evalAST_matrixCodeRawAST_eq_matrixCode (q : Nat) :
    evalAST matrixCodeRawAST q = PNP.NumericAnnotatedChecker.matrixCode q := by
  rw [evalAST_matrixCodeRawAST, matrixCodeRaw_eq]

/-- `PrimrecAST` extracting the mode field from a valid certificate (`modeRaw`). -/
def modeRawAST : PrimrecAST :=
  iteAST certificateOkAST (getD0AST idAST .zero) .zero

/-- Evaluation of `modeRawAST` matches `modeRaw q`. -/
@[simp] theorem evalAST_modeRawAST (q : Nat) :
    evalAST modeRawAST q = modeRaw q := by
  simp only [modeRawAST, evalAST_iteAST, evalAST_certificateOkAST,
    evalAST_getD0AST, evalAST_idAST, evalAST_zero, modeRaw]
  cases certificateOk q <;> rfl

/-- Evaluation of `modeRawAST` agrees with `NumericAnnotatedChecker.mode q`. -/
theorem evalAST_modeRawAST_eq_mode (q : Nat) :
    evalAST modeRawAST q = PNP.NumericAnnotatedChecker.mode q := by
  rw [evalAST_modeRawAST, modeRaw_eq]
attribute [irreducible] matrixCodeRawAST modeRawAST

/-! ### Term & Formula Rewriting (`NumericTermOperations`, `NumericFormulaOperations`) -/

/-- `PrimrecAST` encoding a bound term variable `NumericTermOperations.boundCode i`. -/
def boundCodeAST : PrimrecAST := .comp .succ (.pair .zero idAST)
/-- `PrimrecAST` encoding a free term variable `NumericTermOperations.freeCode i`. -/
def freeCodeAST : PrimrecAST := .comp .succ (.pair (constAST 1) idAST)

/-- Evaluation of `boundCodeAST` matches `NumericTermOperations.boundCode i`. -/
@[simp] theorem evalAST_boundCodeAST (i : Nat) :
    evalAST boundCodeAST i = NumericTermOperations.boundCode i := by
  simp [boundCodeAST, NumericTermOperations.boundCode]

/-- Evaluation of `freeCodeAST` matches `NumericTermOperations.freeCode i`. -/
@[simp] theorem evalAST_freeCodeAST (i : Nat) :
    evalAST freeCodeAST i = NumericTermOperations.freeCode i := by
  simp [freeCodeAST, NumericTermOperations.freeCode]
attribute [irreducible] boundCodeAST freeCodeAST

private def lookupAllAST : PrimrecAST :=
  .comp (listFoldrAST (cons2AST (getD0AST .left (.comp .left .right)) (.comp .right .right)))
    (.pair .left (.pair .right .zero))

@[simp] private theorem evalAST_lookupAllAST (T : List Nat) (ev : Nat) :
    evalAST lookupAllAST (Nat.pair (listCode T) ev) =
      listCode ((Nat.natToList ev).map (fun a => T.getD a 0)) := by
  simp only [lookupAllAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right, evalAST_zero,
    evalAST_listFoldrAST, Nat.unpair_pair]
  generalize Nat.natToList ev = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ih]
    simp only [evalAST_cons2AST, evalAST_getD0AST, evalAST_comp', evalAST_left, evalAST_right,
      Nat.unpair_pair, natToList_listCode, List.map, listCode]
attribute [irreducible] lookupAllAST

private def mkTermRewriteStepAST (bAST fAST : PrimrecAST) : PrimrecAST :=
  let ctx := PrimrecAST.left
  let e := PrimrecAST.comp .left .right; let hist := PrimrecAST.comp .right .right
  let d := PrimrecAST.comp predAST e
  let tag := PrimrecAST.comp .left d; let rest := PrimrecAST.comp .right d
  let b0 := PrimrecAST.comp bAST (.pair ctx rest)
  let b1 := PrimrecAST.comp fAST (.pair ctx rest)
  let b2 := PrimrecAST.comp .succ (.pair (constAST 2) (.pair (.comp .left rest)
    (.pair (.comp .left (.comp .right rest))
      (.comp lookupAllAST (.pair hist (.comp .right (.comp .right rest)))))))
  iteAST e (dispatchAST tag 0 [b0, b1, b2] .zero) .zero

private theorem evalAST_mkTermRewriteStepAST {bAST fAST : PrimrecAST} {b f : Nat → Nat → Nat}
    (hb : ∀ ctx i, evalAST bAST (Nat.pair ctx i) = b ctx i)
    (hf : ∀ ctx i, evalAST fAST (Nat.pair ctx i) = f ctx i)
    (ctx e : Nat) (T : List Nat) (hT : T.length = e) :
    evalAST (mkTermRewriteStepAST bAST fAST) (Nat.pair ctx (Nat.pair e (listCode T))) =
      NumericTermOperations.step (b ctx) (f ctx) T := by
  subst hT
  unfold mkTermRewriteStepAST
  cases hl : T.length with
  | zero => simp [NumericTermOperations.step, hl]
  | succ d =>
    have hch : Nat.natToList d.unpair.2.unpair.2.unpair.2 = NumericTermOperations.children d := rfl
    rw [evalAST_iteAST]
    have he : evalAST (.comp .left .right) (Nat.pair ctx (Nat.pair (d + 1) (listCode T))) = d + 1 := by simp
    rw [he]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evalAST_dispatch0_of_eq (t := d.unpair.1) (by simp)]
    simp only [NumericTermOperations.step, hl, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases htag : d.unpair.1 with _ | _ | _ | k
    · dsimp only [List.getElem?_cons_zero]
      simp only [evalAST_comp', evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST,
        Nat.unpair_pair, Nat.add_sub_cancel, hb, ↓reduceIte]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_comp', evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST,
        Nat.unpair_pair, Nat.add_sub_cancel, hf, show ¬ (1 = 0) by omega, ↓reduceIte]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_comp', evalAST_succ, evalAST_pair', evalAST_constAST, evalAST_left,
        evalAST_right, evalAST_predAST, evalAST_lookupAllAST, Nat.unpair_pair, Nat.add_sub_cancel,
        hch, syntax_listCode_eq, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega, ↓reduceIte]
    · simp [List.getElem?_cons_succ, show ¬ (k + 3 = 0) by omega,
        show ¬ (k + 3 = 1) by omega, show ¬ (k + 3 = 2) by omega]
attribute [irreducible] mkTermRewriteStepAST

private def mkTermRewriteAST (bAST fAST : PrimrecAST) : PrimrecAST :=
  strongRecFastAST (mkTermRewriteStepAST bAST fAST)

private theorem evalAST_mkTermRewriteAST {bAST fAST : PrimrecAST} {b f : Nat → Nat → Nat}
    (hb : ∀ ctx i, evalAST bAST (Nat.pair ctx i) = b ctx i)
    (hf : ∀ ctx i, evalAST fAST (Nat.pair ctx i) = f ctx i) (ctx e : Nat) :
    evalAST (mkTermRewriteAST bAST fAST) (Nat.pair ctx e) =
      NumericTermOperations.rewriteCode (b ctx) (f ctx) e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [eval_rec2 (f := mkTermRewriteAST bAST fAST) rfl]
    have htab : (List.range e).map (fun j => evalAST (mkTermRewriteAST bAST fAST) (Nat.pair ctx j)) =
        NumericTermOperations.table (b ctx) (f ctx) e :=
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj)
    rw [htab, evalAST_mkTermRewriteStepAST hb hf ctx e _ (NumericTermOperations.table_length _ _ e),
      NumericTermOperations.step_table]

/-- `PrimrecAST` lifting bound variables by 1 in a coded term (`NumericTermOperations.liftCode 1`). -/
def termLift1AST : PrimrecAST :=
  .comp (mkTermRewriteAST (.comp boundCodeAST (.comp .succ .right)) (.comp freeCodeAST .right))
    (.pair .zero idAST)

/-- Evaluation of `termLift1AST` matches `NumericTermOperations.liftCode 1 e`. -/
@[simp] theorem evalAST_termLift1AST (e : Nat) :
    evalAST termLift1AST e = NumericTermOperations.liftCode 1 e := by
  rw [termLift1AST, evalAST_comp', evalAST_pair', evalAST_zero, evalAST_idAST]
  exact evalAST_mkTermRewriteAST (b := fun _ i => NumericTermOperations.boundCode (i + 1))
    (f := fun _ i => NumericTermOperations.freeCode i) (fun _ _ => by simp) (fun _ _ => by simp) 0 e
attribute [irreducible] termLift1AST

/-- Encode a variable-rewriting `Descriptor` as a single `Nat` triple. -/
def encDesc (d : Descriptor) : Nat := Nat.pair (listCode d.1) (Nat.pair (listCode d.2.1) d.2.2)

private def descBoundAST : PrimrecAST := getD0AST (.comp .left .left) .right

private def descFreeAST : PrimrecAST :=
  let d21 := PrimrecAST.comp .left (.comp .right .left)
  let d22 := PrimrecAST.comp .right (.comp .right .left)
  let len := PrimrecAST.comp listLenAST d21
  iteAST (lt2AST .right len) (getD0AST d21 .right)
    (.comp freeCodeAST (add2AST (sub2AST .right len) d22))

@[simp] private theorem evalAST_descBoundAST (d : Descriptor) (i : Nat) :
    evalAST descBoundAST (Nat.pair (encDesc d) i) = bound d i := by
  simp [descBoundAST, encDesc, bound]

@[simp] private theorem evalAST_descFreeAST (d : Descriptor) (i : Nat) :
    evalAST descFreeAST (Nat.pair (encDesc d) i) = free d i := by
  simp only [descFreeAST, encDesc, free, evalAST_iteAST, evalAST_lt2AST, evalAST_getD0AST,
    evalAST_comp', evalAST_freeCodeAST, evalAST_add2AST, evalAST_sub2AST, evalAST_listLenAST,
    evalAST_left, evalAST_right, Nat.unpair_pair, natToList_listCode]
  by_cases h : i < d.2.1.length <;> simp [h]
attribute [irreducible] descBoundAST descFreeAST

/-- `PrimrecAST` rewriting variables in a coded term according to an encoded `Descriptor`. -/
def termRewriteDescAST : PrimrecAST := mkTermRewriteAST descBoundAST descFreeAST

/-- Evaluation of `termRewriteDescAST` matches `NumericTermOperations.rewriteCode (bound d) (free d) e`. -/
@[simp] theorem evalAST_termRewriteDescAST (d : Descriptor) (e : Nat) :
    evalAST termRewriteDescAST (Nat.pair (encDesc d) e) =
      NumericTermOperations.rewriteCode (bound d) (free d) e := by
  let dec : Nat → Descriptor := fun a =>
    (Nat.natToList a.unpair.1, Nat.natToList a.unpair.2.unpair.1, a.unpair.2.unpair.2)
  have henc : ∀ a, encDesc (dec a) = a := fun a => by simp [encDesc, dec]
  have hdec : dec (encDesc d) = d := by
    rcases d with ⟨d1, d21, d22⟩; simp [encDesc, dec]
  have h := evalAST_mkTermRewriteAST (b := fun a => bound (dec a)) (f := fun a => free (dec a))
    (fun a i => by conv_lhs => rw [← henc a]; exact evalAST_descBoundAST (dec a) i)
    (fun a i => by conv_lhs => rw [← henc a]; exact evalAST_descFreeAST (dec a) i) (encDesc d) e
  simpa [termRewriteDescAST, hdec] using h
attribute [irreducible] termRewriteDescAST

private def liftList1AST : PrimrecAST := map1AST termLift1AST
@[simp] private theorem evalAST_liftList1AST (l : List Nat) :
    evalAST liftList1AST (listCode l) = listCode (l.map (NumericTermOperations.liftCode 1)) := by
  simp only [liftList1AST, evalAST_map1AST, natToList_listCode]
  exact congrArg listCode (List.map_congr_left fun x _ => evalAST_termLift1AST x)
attribute [irreducible] liftList1AST

/-- `PrimrecAST` lifting an encoded `Descriptor` under a quantifier binder (`underBinder`). -/
def underBinderAST : PrimrecAST :=
  .pair (cons2AST (constAST (NumericTermOperations.boundCode 0)) (.comp liftList1AST .left))
    (.pair (.comp liftList1AST (.comp .left .right)) (.comp .right .right))

/-- Evaluation of `underBinderAST` matches `encDesc (underBinder d)`. -/
@[simp] theorem evalAST_underBinderAST (d : Descriptor) :
    evalAST underBinderAST (encDesc d) = encDesc (underBinder d) := by
  rcases d with ⟨d1, d21, d22⟩
  simp [underBinderAST, encDesc, underBinder, listCode]
attribute [irreducible] underBinderAST

private def descriptorStepAST : PrimrecAST :=
  let a := PrimrecAST.left; let rhs := PrimrecAST.right
  let e := PrimrecAST.comp .left rhs; let hh := PrimrecAST.comp .right rhs
  let hSame := PrimrecAST.comp .left hh; let hNext := PrimrecAST.comp .right hh
  let d := PrimrecAST.comp predAST e
  let tag := PrimrecAST.comp .left d; let flds := PrimrecAST.comp .right d
  let a0 := getD0AST flds .zero; let a1 := getD0AST flds (constAST 1); let a2 := getD0AST flds (constAST 2)
  let trs := PrimrecAST.comp (listMapAST termRewriteDescAST) (.pair a (list2AST a1 a2))
  let b1 := PrimrecAST.comp nodeAST (.pair (constAST 1) (cons2AST a0 trs))
  let bBin := node2AST tag (getD0AST hSame a0) (getD0AST hSame a1)
  let bQuant := node1AST tag (getD0AST hNext a0)
  iteAST e (dispatchAST tag 0 [constAST (node 0 []), b1, bBin, bBin, bBin, bQuant, bQuant] .zero) .zero

private theorem evalAST_descriptorStepAST (desc : Descriptor) (e : Nat) (f : Descriptor → Nat → Nat) :
    evalAST descriptorStepAST (Nat.pair (encDesc desc) (Nat.pair e
      (Nat.pair (listCode ((List.range e).map (f desc)))
        (listCode ((List.range e).map (f (underBinder desc))))))) =
      NumericFormulaOperations.step bound free (desc, e)
        ((NumericFormulaOperations.children underBinder (desc, e)).map (fun t => f t.1 t.2)) := by
  unfold descriptorStepAST
  cases e with
  | zero => simp [NumericFormulaOperations.step]
  | succ d =>
    have ha0 : arg d 0 < d + 1 := Nat.lt_succ_of_le (arg_le d 0)
    have ha1 : arg d 1 < d + 1 := Nat.lt_succ_of_le (arg_le d 1)
    have harg (i : Nat) : (Nat.natToList d.unpair.2).getD i 0 = arg d i := rfl
    have hl0 : Nat.natToList 0 = [] := by simp [Nat.natToList]
    have hcons (x y : Nat) : Nat.natToList (Nat.pair x y + 1) = x :: Nat.natToList y := by simp [Nat.natToList]
    rw [evalAST_iteAST, show evalAST (.comp .left .right)
      (Nat.pair (encDesc desc) (Nat.pair (d + 1)
        (Nat.pair (listCode ((List.range (d + 1)).map (f desc)))
          (listCode ((List.range (d + 1)).map (f (underBinder desc))))))) = d + 1 by simp]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evalAST_dispatch0_of_eq (t := d.unpair.1) (by simp)]
    simp only [NumericFormulaOperations.step, NumericFormulaOperations.children,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    match htag : d.unpair.1 with
    | 0 => simp [htag]
    | 1 =>
      simp [htag, ← List.getD_eq_getElem?_getD, harg, hl0, hcons,
        evalAST_termRewriteDescAST, node, syntax_listCode_eq, listCode]
    | 2 | 3 | 4 =>
      simp [htag, natToList_listCode, ← List.getD_eq_getElem?_getD, harg,
        range_getD (f := f desc) ha0, range_getD (f := f desc) ha1,
        List.getD_cons_zero, List.getD_cons_succ, node, syntax_listCode_eq, listCode]
    | 5 | 6 =>
      simp [htag, natToList_listCode, ← List.getD_eq_getElem?_getD, harg,
        range_getD (f := f (underBinder desc)) ha0,
        List.getD_cons_zero, node, syntax_listCode_eq, listCode]
    | t + 7 =>
      simp [htag, List.getElem?_cons_succ, show ∀ k < 7, t + 7 ≠ k by omega]
attribute [irreducible] descriptorStepAST

/-- `PrimrecAST` applying a `Descriptor` rewrite recursively across a coded formula (`descriptorCode`). -/
def descriptorCodeAST : PrimrecAST := strongRecBinderFastAST underBinderAST descriptorStepAST

/-- Evaluation of `descriptorCodeAST` matches `descriptorCode d0 e0`. -/
@[simp] theorem evalAST_descriptorCodeAST (d0 : Descriptor) (e0 : Nat) :
    evalAST descriptorCodeAST (Nat.pair (encDesc d0) e0) = descriptorCode d0 e0 := by
  unfold descriptorCodeAST; rw [evalAST_strongRecBinderFastAST]
  let st := fun a e hSame hNext => evalAST descriptorStepAST (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))
  suffices ∀ e (d : Descriptor), binderRec (evalAST underBinderAST) st (encDesc d) e = descriptorCode d e from
    this e0 d0
  intro e; induction e using Nat.strong_induction_on with
  | h e ih =>
    intro d; rw [binderRec_eq, evalAST_underBinderAST,
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj) d,
      List.map_congr_left fun j hj => ih j (List.mem_range.mp hj) (underBinder d)]
    dsimp only [st]
    rw [evalAST_descriptorStepAST d e descriptorCode]
    exact NumericFormulaOperations.step_correct bound free underBinder (d, e)
attribute [irreducible] descriptorCodeAST

/-- `PrimrecAST` generating the coded list `[boundCode 0, ..., boundCode (n-1)]` (`identityBounds n`). -/
def identityBoundsAST : PrimrecAST := .comp (listBuildAST (.comp boundCodeAST .right)) (.pair .zero idAST)

/-- Evaluation of `identityBoundsAST` matches `listCode (identityBounds n)`. -/
@[simp] theorem evalAST_identityBoundsAST (n : Nat) :
    evalAST identityBoundsAST n = listCode (identityBounds n) := by
  simp [identityBoundsAST, identityBounds]
attribute [irreducible] identityBoundsAST

/-- `PrimrecAST` shifting free variables upward by 1 in a coded formula (`shiftFormula`). -/
def shiftFormulaAST : PrimrecAST :=
  .comp descriptorCodeAST (.pair (constAST (Nat.pair 0 (Nat.pair 0 1))) idAST)

/-- `PrimrecAST` opening a quantifier binder with `freeCode 0` (`openFormula`). -/
def openFormulaAST : PrimrecAST :=
  .comp descriptorCodeAST
    (.pair (constAST (Nat.pair (listCode [NumericTermOperations.freeCode 0]) (Nat.pair 0 1))) idAST)

/-- `PrimrecAST` substituting a coded vector of terms for bound variables (`NumericFormulaOperations.substCode`). -/
def substCodeAST : PrimrecAST :=
  .comp descriptorCodeAST (.pair (.pair .left (.pair .zero .zero)) .right)

/-- `PrimrecAST` substituting a single coded term for bound variable `0` (`substFormula`). -/
def substFormulaAST : PrimrecAST := .comp substCodeAST (.pair (list1AST .left) .right)

/-- Evaluation of `shiftFormulaAST` matches `shiftFormula e`. -/
@[simp] theorem evalAST_shiftFormulaAST (e : Nat) :
    evalAST shiftFormulaAST e = shiftFormula e := by
  rw [shiftFormulaAST, evalAST_comp', evalAST_pair', evalAST_constAST, evalAST_idAST,
    show Nat.pair 0 (Nat.pair 0 1) = encDesc (shiftDesc 0 1) by simp [encDesc, shiftDesc, identityBounds, listCode],
    evalAST_descriptorCodeAST]; rfl

/-- Evaluation of `openFormulaAST` matches `openFormula e`. -/
@[simp] theorem evalAST_openFormulaAST (e : Nat) :
    evalAST openFormulaAST e = openFormula e := by
  rw [openFormulaAST, evalAST_comp', evalAST_pair', evalAST_constAST, evalAST_idAST,
    show Nat.pair (listCode [NumericTermOperations.freeCode 0]) (Nat.pair 0 1) = encDesc (openDesc 0) by
      simp [encDesc, openDesc, identityBounds, listCode],
    evalAST_descriptorCodeAST]; rfl

/-- Evaluation of `substCodeAST` matches `NumericFormulaOperations.substCode v e`. -/
@[simp] theorem evalAST_substCodeAST (v : List Nat) (e : Nat) :
    evalAST substCodeAST (Nat.pair (listCode v) e) = NumericFormulaOperations.substCode v e := by
  simp only [substCodeAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right, evalAST_zero,
    Nat.unpair_pair, show Nat.pair (listCode v) (Nat.pair 0 0) = encDesc (substDesc v) by
      simp [encDesc, substDesc, listCode],
    evalAST_descriptorCodeAST, NumericFormulaOperations.substCode]

/-- Evaluation of `substFormulaAST` matches `substFormula t e`. -/
@[simp] theorem evalAST_substFormulaAST (t e : Nat) :
    evalAST substFormulaAST (Nat.pair t e) = substFormula t e := by
  rw [substFormulaAST, evalAST_comp', evalAST_pair', list1AST, evalAST_cons2AST, evalAST_left,
    evalAST_right, evalAST_zero, Nat.unpair_pair,
    show Nat.pair t 0 + 1 = listCode [t] by simp [listCode],
    evalAST_substCodeAST]; rfl
attribute [irreducible] shiftFormulaAST openFormulaAST substCodeAST substFormulaAST

/-- `PrimrecAST` building intuitionistic negation `a → ⊥` (`negCode`). -/
def negCodeAST : PrimrecAST := node2AST (constAST 4) idAST (constAST bottomCode)

/-- Evaluation of `negCodeAST` matches `negCode a`. -/
@[simp] theorem evalAST_negCodeAST (a : Nat) : evalAST negCodeAST a = negCode a := by
  simp [negCodeAST, negCode, node, listCode]
attribute [irreducible] negCodeAST

/-- `PrimrecAST` constructing an atomic intuitionistic relation node from a classical relation payload (`atom`). -/
def atomAST : PrimrecAST :=
  let r2 := PrimrecAST.comp .right (.comp .right idAST)
  let ev := PrimrecAST.comp .right r2
  node3AST (constAST 1) (.comp .left r2) (getD0AST ev .zero) (getD0AST ev (constAST 1))

/-- Evaluation of `atomAST` matches `atom d`. -/
@[simp] theorem evalAST_atomAST (d : Nat) : evalAST atomAST d = atom d := by
  simp [atomAST, atom, node, listCode]
attribute [irreducible] atomAST

private def convertTrueStepAST : PrimrecAST :=
  let e := PrimrecAST.comp .left .right; let hist := PrimrecAST.comp .right .right
  let d := PrimrecAST.comp predAST e
  let tag := PrimrecAST.comp .left d; let rest := PrimrecAST.comp .right d
  let v1 := getD0AST hist (.comp .left rest); let v2 := getD0AST hist (.comp .right rest)
  let v0 := getD0AST hist rest
  let b0 := PrimrecAST.comp negCodeAST (.comp negCodeAST (.comp atomAST d))
  let b1 := PrimrecAST.comp negCodeAST (.comp atomAST d)
  let b4 := node2AST (constAST 2) v1 v2
  let b5 := PrimrecAST.comp negCodeAST (node2AST (constAST 2) (.comp negCodeAST v1) (.comp negCodeAST v2))
  let b6 := node1AST (constAST 5) v0
  let b7 := PrimrecAST.comp negCodeAST (node1AST (constAST 5) (.comp negCodeAST v0))
  iteAST e (dispatchAST tag 0 [b0, b1, constAST (negCode bottomCode), constAST bottomCode, b4, b5, b6, b7] .zero) .zero

private theorem evalAST_convertTrueStepAST (ctx e : Nat) (T : List Nat) (hT : T.length = e) :
    evalAST convertTrueStepAST (Nat.pair ctx (Nat.pair e (listCode T))) =
      NumericFormulaTemplates.step true T := by
  subst hT; unfold convertTrueStepAST
  cases hl : T.length with
  | zero => simp [NumericFormulaTemplates.step, hl]
  | succ d =>
    rw [evalAST_iteAST, show evalAST (.comp .left .right) (Nat.pair ctx (Nat.pair (d + 1) (listCode T))) = d + 1 by simp]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evalAST_dispatch0_of_eq (t := d.unpair.1) (by simp)]
    simp only [NumericFormulaTemplates.step, hl, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    match htag : d.unpair.1 with
    | 0 | 1 | 2 | 3 => simp [htag]
    | 4 | 5 | 6 | 7 => simp [htag, node, listCode]
    | k + 8 => simp [htag, List.getElem?_cons_succ, show ∀ n < 8, k + 8 ≠ n by omega]
attribute [irreducible] convertTrueStepAST

/-- `PrimrecAST` translating a classical formula code to its intuitionistic image (`NumericFormulaTemplates.convert true`). -/
def convertTrueAST : PrimrecAST := .comp (strongRecFastAST convertTrueStepAST) (.pair .zero idAST)

/-- Evaluation of `convertTrueAST` matches `NumericFormulaTemplates.convert true e`. -/
@[simp] theorem evalAST_convertTrueAST (e : Nat) :
    evalAST convertTrueAST e = NumericFormulaTemplates.convert true e := by
  let recAST := strongRecFastAST convertTrueStepAST
  have hrec : ∀ m, evalAST recAST (Nat.pair 0 m) = NumericFormulaTemplates.convert true m := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rw [eval_rec2 (f := recAST) rfl]
      have htab : (List.range m).map (fun j => evalAST recAST (Nat.pair 0 j)) =
          NumericFormulaTemplates.table true m :=
        List.map_congr_left fun j hj => ih j (List.mem_range.mp hj)
      rw [htab, evalAST_convertTrueStepAST 0 m _ (NumericFormulaTemplates.table_length true m),
        NumericFormulaTemplates.step_table]
  simpa [convertTrueAST, recAST] using hrec e
attribute [irreducible] convertTrueAST

private def translateWrapAST : PrimrecAST := iteAST idAST (.comp .succ (.comp convertTrueAST predAST)) .zero
/-- `PrimrecAST` parsing a classical 1-semiformula and translating it to its intuitionistic form (`translateParsed true 1`). -/
def translateParsedTrue1AST : PrimrecAST :=
  .comp translateWrapAST (.comp classicalEntryEmptyAST (.pair (constAST 1) idAST))

/-- Evaluation of `translateParsedTrue1AST` matches `translateParsed (ζ := Empty) true 1 a`. -/
@[simp] theorem evalAST_translateParsedTrue1AST (a : Nat) :
    evalAST translateParsedTrue1AST a = translateParsed (ζ := Empty) true 1 a := by
  have hw (c : Nat) : evalAST translateWrapAST c =
      if c = 0 then 0 else NumericFormulaTemplates.convert true (c - 1) + 1 := by
    simp [translateWrapAST]
  rw [translateParsedTrue1AST, evalAST_comp', hw]
  simp only [evalAST_comp', evalAST_classicalEntryEmptyAST, evalAST_pair', evalAST_constAST,
    evalAST_idAST, translateParsed]
attribute [irreducible] translateWrapAST translateParsedTrue1AST

private def targetCodeInnerAST : PrimrecAST :=
  let e := node1AST (constAST 6) (.comp predAST .right)
  let m0 := PrimrecAST.comp .succ e
  let m1 := PrimrecAST.comp .succ (node2AST (constAST 4) (.comp negCodeAST (.comp negCodeAST e)) e)
  iteAST .right (dispatchAST .left 0 [m0, m1] .zero) .zero

private theorem evalAST_targetCodeInnerAST (mode t : Nat) :
    evalAST targetCodeInnerAST (Nat.pair mode t) =
      if t = 0 then 0 else
        let e := node 6 [t - 1]
        if mode = 0 then e + 1 else if mode = 1 then node 4 [negCode (negCode e), e] + 1 else 0 := by
  unfold targetCodeInnerAST
  rw [evalAST_iteAST, evalAST_right, Nat.unpair_pair]
  cases t with
  | zero => simp
  | succ t' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [evalAST_dispatch0_of_eq (t := mode) (by simp)]
    rcases mode with _ | _ | k
    · dsimp only [List.getElem?_cons_zero]; simp [node, listCode]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]; simp [node, listCode]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_nil]
      simp [show ¬ (k + 2 = 0) by omega, show ¬ (k + 2 = 1) by omega]
attribute [irreducible] targetCodeInnerAST

/-- `PrimrecAST` computing the certificate target formula code for a given `(mode, matrix)` (`targetCode`). -/
def targetCodeAST : PrimrecAST :=
  .comp targetCodeInnerAST (.pair .left (.comp translateParsedTrue1AST .right))

/-- Evaluation of `targetCodeAST` matches `targetCode mode a`. -/
@[simp] theorem evalAST_targetCodeAST (mode a : Nat) :
    evalAST targetCodeAST (Nat.pair mode a) = targetCode mode a := by
  rw [targetCodeAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_comp',
    evalAST_translateParsedTrue1AST, evalAST_right, evalAST_targetCodeInnerAST]
  simp only [Nat.unpair_pair]; rfl
attribute [irreducible] targetCodeAST

/-! ### HA 26 Base Axioms & Induction Expansion (`NumericFormulaAxioms`) -/

private def tBvarAST (z : Nat) : PrimrecAST := constAST (Nat.pair 0 z + 1)
private def tZeroAST : PrimrecAST := constAST (Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1)
private def tOneAST : PrimrecAST := constAST (Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1)
private def tAddAST (a b : PrimrecAST) : PrimrecAST :=
  .comp .succ (.pair (constAST 2) (.pair (constAST 2) (.pair .zero (list2AST a b))))
private def tMulAST (a b : PrimrecAST) : PrimrecAST :=
  .comp .succ (.pair (constAST 2) (.pair (constAST 2) (.pair (constAST 1) (list2AST a b))))
private def iFalsumAST : PrimrecAST := constAST (node 0 [])
private def iEqAST (a b : PrimrecAST) : PrimrecAST := node3AST (constAST 1) .zero a b
private def iLtAST (a b : PrimrecAST) : PrimrecAST := node3AST (constAST 1) (constAST 1) a b
private def iNegAST (p : PrimrecAST) : PrimrecAST := .comp negCodeAST p
private def iNEqAST (a b : PrimrecAST) : PrimrecAST := iNegAST (iEqAST a b)
private def iNLtAST (a b : PrimrecAST) : PrimrecAST := iNegAST (iLtAST a b)
private def iAndAST (p q : PrimrecAST) : PrimrecAST := node2AST (constAST 2) p q
private def iOrAST (p q : PrimrecAST) : PrimrecAST := node2AST (constAST 3) p q
private def iLeAST (a b : PrimrecAST) : PrimrecAST := iOrAST (iEqAST a b) (iLtAST a b)
private def iAllAST (p : PrimrecAST) : PrimrecAST := node1AST (constAST 5) p
private def iExsAST (p : PrimrecAST) : PrimrecAST := node1AST (constAST 6) p
private def iAll2AST (p : PrimrecAST) : PrimrecAST := iAllAST (iAllAST p)
private def iAll3AST (p : PrimrecAST) : PrimrecAST := iAllAST (iAll2AST p)
private def iAll4AST (p : PrimrecAST) : PrimrecAST := iAllAST (iAll3AST p)

@[simp] private theorem evalAST_tBvarAST (z x : Nat) : evalAST (tBvarAST z) x = Nat.pair 0 z + 1 := by simp [tBvarAST]
@[simp] private theorem evalAST_tZeroAST (x : Nat) : evalAST tZeroAST x = Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1 := by simp [tZeroAST]
@[simp] private theorem evalAST_tOneAST (x : Nat) : evalAST tOneAST x = Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1 := by simp [tOneAST]
@[simp] private theorem evalAST_tAddAST (a b : PrimrecAST) (x : Nat) :
    evalAST (tAddAST a b) x = Nat.pair 2 (Nat.pair 2 (Nat.pair 0 (listCode [evalAST a x, evalAST b x]))) + 1 := by
  simp [tAddAST, listCode]
@[simp] private theorem evalAST_tMulAST (a b : PrimrecAST) (x : Nat) :
    evalAST (tMulAST a b) x = Nat.pair 2 (Nat.pair 2 (Nat.pair 1 (listCode [evalAST a x, evalAST b x]))) + 1 := by
  simp [tMulAST, listCode]
@[simp] private theorem evalAST_iFalsumAST (x : Nat) : evalAST iFalsumAST x = node 0 [] := by simp [iFalsumAST]
@[simp] private theorem evalAST_iEqAST (a b : PrimrecAST) (x : Nat) :
    evalAST (iEqAST a b) x = node 1 [0, evalAST a x, evalAST b x] := by simp [iEqAST, node, listCode]
@[simp] private theorem evalAST_iLtAST (a b : PrimrecAST) (x : Nat) :
    evalAST (iLtAST a b) x = node 1 [1, evalAST a x, evalAST b x] := by simp [iLtAST, node, listCode]
@[simp] private theorem evalAST_iNegAST (p : PrimrecAST) (x : Nat) :
    evalAST (iNegAST p) x = negCode (evalAST p x) := by simp [iNegAST]
@[simp] private theorem evalAST_iNEqAST (a b : PrimrecAST) (x : Nat) :
    evalAST (iNEqAST a b) x = negCode (node 1 [0, evalAST a x, evalAST b x]) := by simp [iNEqAST]
@[simp] private theorem evalAST_iNLtAST (a b : PrimrecAST) (x : Nat) :
    evalAST (iNLtAST a b) x = negCode (node 1 [1, evalAST a x, evalAST b x]) := by simp [iNLtAST]
@[simp] private theorem evalAST_iAndAST (p q : PrimrecAST) (x : Nat) :
    evalAST (iAndAST p q) x = node 2 [evalAST p x, evalAST q x] := by simp [iAndAST, node, listCode]
@[simp] private theorem evalAST_iOrAST (p q : PrimrecAST) (x : Nat) :
    evalAST (iOrAST p q) x = node 3 [evalAST p x, evalAST q x] := by simp [iOrAST, node, listCode]
@[simp] private theorem evalAST_iLeAST (a b : PrimrecAST) (x : Nat) :
    evalAST (iLeAST a b) x = node 3 [node 1 [0, evalAST a x, evalAST b x], node 1 [1, evalAST a x, evalAST b x]] := by simp [iLeAST]
@[simp] private theorem evalAST_iAllAST (p : PrimrecAST) (x : Nat) :
    evalAST (iAllAST p) x = node 5 [evalAST p x] := by simp [iAllAST, node, listCode]
@[simp] private theorem evalAST_iExsAST (p : PrimrecAST) (x : Nat) :
    evalAST (iExsAST p) x = node 6 [evalAST p x] := by simp [iExsAST, node, listCode]
@[simp] private theorem evalAST_iAll2AST (p : PrimrecAST) (x : Nat) :
    evalAST (iAll2AST p) x = node 5 [node 5 [evalAST p x]] := by simp [iAll2AST]
@[simp] private theorem evalAST_iAll3AST (p : PrimrecAST) (x : Nat) :
    evalAST (iAll3AST p) x = node 5 [node 5 [node 5 [evalAST p x]]] := by simp [iAll3AST]
@[simp] private theorem evalAST_iAll4AST (p : PrimrecAST) (x : Nat) :
    evalAST (iAll4AST p) x = node 5 [node 5 [node 5 [node 5 [evalAST p x]]]] := by simp [iAll4AST]

private def baseFormulaASTs : List PrimrecAST :=
  let eqPrem2 := iOrAST (iNEqAST (tBvarAST 0) (tBvarAST 2)) (iOrAST (iNEqAST (tBvarAST 1) (tBvarAST 3)) iFalsumAST)
  [ iAllAST (iEqAST (tBvarAST 0) (tBvarAST 0)),
    iAll2AST (iOrAST (iNEqAST (tBvarAST 1) (tBvarAST 0)) (iEqAST (tBvarAST 0) (tBvarAST 1))),
    iAll3AST (iOrAST (iNEqAST (tBvarAST 2) (tBvarAST 1)) (iOrAST (iNEqAST (tBvarAST 1) (tBvarAST 0)) (iEqAST (tBvarAST 2) (tBvarAST 0)))),
    iOrAST iFalsumAST (iEqAST tZeroAST tZeroAST),
    iOrAST iFalsumAST (iEqAST tOneAST tOneAST),
    iAll4AST (iOrAST eqPrem2 (iEqAST (tAddAST (tBvarAST 0) (tBvarAST 1)) (tAddAST (tBvarAST 2) (tBvarAST 3)))),
    iAll4AST (iOrAST eqPrem2 (iEqAST (tMulAST (tBvarAST 0) (tBvarAST 1)) (tMulAST (tBvarAST 2) (tBvarAST 3)))),
    iAll4AST (iOrAST eqPrem2 (iOrAST (iNEqAST (tBvarAST 0) (tBvarAST 1)) (iEqAST (tBvarAST 2) (tBvarAST 3)))),
    iAll4AST (iOrAST eqPrem2 (iOrAST (iNLtAST (tBvarAST 0) (tBvarAST 1)) (iLtAST (tBvarAST 2) (tBvarAST 3)))),
    iAllAST (iEqAST (tAddAST (tBvarAST 0) tZeroAST) (tBvarAST 0)),
    iAll3AST (iEqAST (tAddAST (tAddAST (tBvarAST 2) (tBvarAST 1)) (tBvarAST 0)) (tAddAST (tBvarAST 2) (tAddAST (tBvarAST 1) (tBvarAST 0)))),
    iAll2AST (iEqAST (tAddAST (tBvarAST 1) (tBvarAST 0)) (tAddAST (tBvarAST 0) (tBvarAST 1))),
    iAll2AST (iOrAST (iNLtAST (tBvarAST 1) (tBvarAST 0))
      (iExsAST (iAndAST (iLtAST (tBvarAST 0) (tAddAST (tBvarAST 1) tOneAST)) (iEqAST (tAddAST (tBvarAST 2) (tBvarAST 0)) (tBvarAST 1))))),
    iAllAST (iLeAST tZeroAST (tBvarAST 0)),
    iLtAST tZeroAST tOneAST,
    iAllAST (iOrAST (iNLtAST tZeroAST (tBvarAST 0)) (iLeAST tOneAST (tBvarAST 0))),
    iAll3AST (iOrAST (iNLtAST (tBvarAST 2) (tBvarAST 1)) (iLtAST (tAddAST (tBvarAST 2) (tBvarAST 0)) (tAddAST (tBvarAST 1) (tBvarAST 0)))),
    iAllAST (iEqAST (tMulAST (tBvarAST 0) tZeroAST) tZeroAST),
    iAllAST (iEqAST (tMulAST (tBvarAST 0) tOneAST) (tBvarAST 0)),
    iAll3AST (iEqAST (tMulAST (tMulAST (tBvarAST 2) (tBvarAST 1)) (tBvarAST 0)) (tMulAST (tBvarAST 2) (tMulAST (tBvarAST 1) (tBvarAST 0)))),
    iAll2AST (iEqAST (tMulAST (tBvarAST 1) (tBvarAST 0)) (tMulAST (tBvarAST 0) (tBvarAST 1))),
    iAll3AST (iOrAST (iOrAST (iNLtAST (tBvarAST 2) (tBvarAST 1)) (iNLtAST tZeroAST (tBvarAST 0)))
      (iLtAST (tMulAST (tBvarAST 2) (tBvarAST 0)) (tMulAST (tBvarAST 1) (tBvarAST 0)))),
    iAll3AST (iEqAST (tMulAST (tBvarAST 2) (tAddAST (tBvarAST 1) (tBvarAST 0)))
      (tAddAST (tMulAST (tBvarAST 2) (tBvarAST 1)) (tMulAST (tBvarAST 2) (tBvarAST 0)))),
    iAllAST (iNLtAST (tBvarAST 0) (tBvarAST 0)),
    iAll3AST (iOrAST (iOrAST (iNLtAST (tBvarAST 2) (tBvarAST 1)) (iNLtAST (tBvarAST 1) (tBvarAST 0))) (iLtAST (tBvarAST 2) (tBvarAST 0))),
    iAll2AST (iOrAST (iLtAST (tBvarAST 1) (tBvarAST 0)) (iOrAST (iEqAST (tBvarAST 1) (tBvarAST 0)) (iLtAST (tBvarAST 0) (tBvarAST 1)))) ]

private theorem fin0_eta {α : Type*} (f : Fin 0 → α) : f = ![] := Matrix.empty_eq f
private theorem fin2_eta {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] :=
  funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
private theorem sf_le {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (“!!t ≤ !!u” : ArithmeticSemisentence n) = ((“!!t = !!u”) ⋎ (“!!t < !!u”)) := by
  simp [Semiformula.Operator.LE.def_of_Eq_of_LT]

private theorem funcExt_zero_eq :
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.zero =
      ((⊥ : ArithmeticSentence) ⋎ “!!(Semiterm.func Language.ORing.Func.zero ![]) = !!(Semiterm.func Language.ORing.Func.zero ![])”) := by
  dsimp only [Theory.Eq.funcExt, allClosure, Matrix.conj]
  rw [fin0_eta (fun i => #(Fin.addCast 0 i)), fin0_eta (fun i => #(i.addNat 0))]; rfl
private theorem funcExt_one_eq :
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.one =
      ((⊥ : ArithmeticSentence) ⋎ “!!(Semiterm.func Language.ORing.Func.one ![]) = !!(Semiterm.func Language.ORing.Func.one ![])”) := by
  dsimp only [Theory.Eq.funcExt, allClosure, Matrix.conj]
  rw [fin0_eta (fun i => #(Fin.addCast 0 i)), fin0_eta (fun i => #(i.addNat 0))]; rfl
private theorem funcExt_add_eq :
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.add =
      ∀¹ ∀¹ ∀¹ ∀¹ ((∼“#0 = #2” ⋎ (∼“#1 = #3” ⋎ ⊥)) ⋎ “#0 + #1 = #2 + #3”) := by
  dsimp only [Theory.Eq.funcExt, allClosure, Matrix.conj, Matrix.vecTail]
  rw [fin2_eta (fun i => #(Fin.addCast 2 i)), fin2_eta (fun i => #(i.addNat 2))]; rfl
private theorem funcExt_mul_eq :
    Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.mul =
      ∀¹ ∀¹ ∀¹ ∀¹ ((∼“#0 = #2” ⋎ (∼“#1 = #3” ⋎ ⊥)) ⋎ “#0 * #1 = #2 * #3”) := by
  dsimp only [Theory.Eq.funcExt, allClosure, Matrix.conj, Matrix.vecTail]
  rw [fin2_eta (fun i => #(Fin.addCast 2 i)), fin2_eta (fun i => #(i.addNat 2))]; rfl
private theorem relExt_eq_eq :
    Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.eq =
      ∀¹ ∀¹ ∀¹ ∀¹ ((∼“#0 = #2” ⋎ (∼“#1 = #3” ⋎ ⊥)) ⋎ (∼“#0 = #1” ⋎ “#2 = #3”)) := by
  dsimp only [Theory.Eq.relExt, allClosure, Matrix.conj, Matrix.vecTail]
  rw [fin2_eta (fun i => #(Fin.addCast 2 i)), fin2_eta (fun i => #(i.addNat 2))]; rfl
private theorem relExt_lt_eq :
    Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.lt =
      ∀¹ ∀¹ ∀¹ ∀¹ ((∼“#0 = #2” ⋎ (∼“#1 = #3” ⋎ ⊥)) ⋎ (∼“#0 < #1” ⋎ “#2 < #3”)) := by
  dsimp only [Theory.Eq.relExt, allClosure, Matrix.conj, Matrix.vecTail]
  rw [fin2_eta (fun i => #(Fin.addCast 2 i)), fin2_eta (fun i => #(i.addNat 2))]; rfl

private theorem ir_falsum {n : Nat} :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (⊥ : ArithmeticSemisentence n)) = node 0 [] := rfl
private theorem ir_and {n : Nat} (φ ψ : ArithmeticSemisentence n) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (φ ⋏ ψ)) =
      node 2 [PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading φ), PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading ψ)] := rfl
private theorem ir_or {n : Nat} (φ ψ : ArithmeticSemisentence n) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (φ ⋎ ψ)) =
      node 3 [PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading φ), PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading ψ)] := rfl
private theorem ir_all {n : Nat} (φ : ArithmeticSemisentence (n + 1)) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (∀¹ φ)) =
      node 5 [PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading φ)] := rfl
private theorem ir_exs {n : Nat} (φ : ArithmeticSemisentence (n + 1)) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (∃¹ φ)) =
      node 6 [PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading φ)] := rfl
private theorem ir_eq {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (“!!t = !!u” : ArithmeticSemisentence n)) =
      node 1 [0, encode t, encode u] := rfl
private theorem ir_neq {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (∼“!!t = !!u” : ArithmeticSemisentence n)) =
      negCode (node 1 [0, encode t, encode u]) := rfl
private theorem ir_lt {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (“!!t < !!u” : ArithmeticSemisentence n)) =
      node 1 [1, encode t, encode u] := rfl
private theorem ir_nlt {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    PNP.NumericIntuitionisticSyntax.toNat (intuitionisticReading (∼“!!t < !!u” : ArithmeticSemisentence n)) =
      negCode (node 1 [1, encode t, encode u]) := rfl

private theorem te_bvar {n : Nat} (i : Fin n) :
    encode (#i : ClosedSemiterm ℒₒᵣ n) = Nat.pair 0 i.val + 1 := rfl
private theorem te_zero {n : Nat} :
    encode (‘0’ : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1 := rfl
private theorem te_ozero {n : Nat} :
    encode (Semiterm.func Language.ORing.Func.zero ![] : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1 := rfl
private theorem te_one {n : Nat} :
    encode (‘1’ : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1 := rfl
private theorem te_oone {n : Nat} :
    encode (Semiterm.func Language.ORing.Func.one ![] : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1 := rfl
private theorem te_fone {n : Nat} :
    encode (Semiterm.func Language.One.one ![] : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1 := rfl
private theorem te_add {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    encode (‘!!t + !!u’ : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 2 (Nat.pair 0 (listCode [encode t, encode u]))) + 1 := by
  simp [Semiterm.encode_eq_toNat, Semiterm.toNat, Matrix.vecToNat, listCode]; rfl
private theorem te_fadd {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    encode (Semiterm.func Language.Add.add ![t, u] : ClosedSemiterm ℒₒᵣ n) =
      Nat.pair 2 (Nat.pair 2 (Nat.pair 0 (listCode [encode t, encode u]))) + 1 := te_add t u
private theorem te_mul {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    encode (‘!!t * !!u’ : ClosedSemiterm ℒₒᵣ n) = Nat.pair 2 (Nat.pair 2 (Nat.pair 1 (listCode [encode t, encode u]))) + 1 := by
  simp [Semiterm.encode_eq_toNat, Semiterm.toNat, Matrix.vecToNat, listCode]; rfl
private theorem encode_some_sentence (φ : Sentenceᵢ ℒₒᵣ) :
    encode (some φ) = PNP.NumericIntuitionisticSyntax.toNat φ + 1 := rfl

private theorem baseFormulaASTs_eval (x : Nat) :
    baseFormulaASTs.map (fun e => evalAST e x + 1) = baseEntries := by
  conv_lhs =>
    dsimp only [baseFormulaASTs, List.map]
    simp only [evalAST_iAll4AST, evalAST_iAll3AST, evalAST_iAll2AST, evalAST_iAllAST,
      evalAST_iExsAST, evalAST_iAndAST, evalAST_iOrAST, evalAST_iLeAST, evalAST_iEqAST,
      evalAST_iNEqAST, evalAST_iLtAST, evalAST_iNLtAST, evalAST_iFalsumAST, evalAST_tAddAST,
      evalAST_tMulAST, evalAST_tZeroAST, evalAST_tOneAST, evalAST_tBvarAST]
  conv_rhs =>
    dsimp only [baseEntries, baseTags, List.map, AxiomTag.formula, BaseTag.formula]
    rw [funcExt_zero_eq, funcExt_one_eq, funcExt_add_eq, funcExt_mul_eq, relExt_eq_eq, relExt_lt_eq]
    dsimp only [Theory.Eq.refl, Theory.Eq.symm, Theory.Eq.trans,
      PeanoMinus.Axiom.addZero, PeanoMinus.Axiom.addAssoc, PeanoMinus.Axiom.addComm,
      PeanoMinus.Axiom.addEqOfLt, PeanoMinus.Axiom.zeroLe, PeanoMinus.Axiom.zeroLtOne,
      PeanoMinus.Axiom.oneLeOfZeroLt, PeanoMinus.Axiom.addLtAdd, PeanoMinus.Axiom.mulZero,
      PeanoMinus.Axiom.mulOne, PeanoMinus.Axiom.mulAssoc, PeanoMinus.Axiom.mulComm,
      PeanoMinus.Axiom.mulLtMul, PeanoMinus.Axiom.distr, PeanoMinus.Axiom.ltIrrefl,
      PeanoMinus.Axiom.ltTrans, PeanoMinus.Axiom.ltTri,
      Semiformula.bexsLTSucc, Semiformula.bexsLT, FFL.FirstOrder.bexs]
    simp only [encode_some_sentence, sf_le, Rew.func, Rew.bShift_bvar, fin0_eta, fin2_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      ir_all, ir_exs, ir_and, ir_or, ir_falsum, ir_eq, ir_neq, ir_lt, ir_nlt,
      te_zero, te_ozero, te_one, te_oone, te_fone, te_add, te_fadd, te_mul, te_bvar,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ]
  rfl

/-- `PrimrecAST` dispatching index `q < 26` to the `q`-th HA base axiom code (`baseEntry`). -/
def baseEntryAST : PrimrecAST :=
  dispatchAST idAST 0 (baseFormulaASTs.map (PrimrecAST.comp .succ)) .zero

/-- Evaluation of `baseEntryAST` matches `baseEntry q`. -/
@[simp] theorem evalAST_baseEntryAST (q : Nat) :
    evalAST baseEntryAST q = baseEntry q := by
  rw [baseEntryAST, evalAST_dispatchAST, evalAST_idAST]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, baseEntry, ← baseFormulaASTs_eval q]
  cases h : baseFormulaASTs[q]? with
  | none => simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  | some e => simp [List.getD_eq_getElem?_getD, List.getElem?_map, h]
attribute [irreducible] baseEntryAST

/-- `PrimrecAST` universally closing a coded formula by `n` quantifiers (`closeCode`). -/
def closeCodeAST : PrimrecAST := .comp (qIterAST (node1AST (constAST 5) idAST)) (.pair .right .left)

/-- Evaluation of `closeCodeAST` matches `closeCode n e`. -/
@[simp] theorem evalAST_closeCodeAST (n e : Nat) :
    evalAST closeCodeAST (Nat.pair n e) = closeCode n e := by
  simp only [closeCodeAST, evalAST_comp', evalAST_qIterAST, evalAST_pair', evalAST_right, evalAST_left,
    Nat.unpair_pair, closeCode]
  congr 1; funext a; simp [node, listCode]
attribute [irreducible] closeCodeAST

/-- `PrimrecAST` building the zero-substitution vector `[0, #0, ..., #(n-1)]` (`zeroVector`). -/
def zeroVectorAST : PrimrecAST := cons2AST tZeroAST identityBoundsAST
/-- `PrimrecAST` building the successor-substitution vector `[#0 + 1, #1, ..., #n]` (`successorVector`). -/
def successorVectorAST : PrimrecAST :=
  cons2AST (tAddAST (tBvarAST 0) tOneAST)
    (.comp (listBuildAST (.comp boundCodeAST (.comp .succ .right))) (.pair .zero idAST))

/-- Evaluation of `zeroVectorAST` matches `listCode (zeroVector n)`. -/
@[simp] theorem evalAST_zeroVectorAST (n : Nat) :
    evalAST zeroVectorAST n = listCode (zeroVector n) := by
  have hz : encode (‘0’ : SyntacticTerm ℒₒᵣ) = Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1 := rfl
  simp [zeroVectorAST, zeroVector, hz, listCode]

/-- Evaluation of `successorVectorAST` matches `listCode (successorVector n)`. -/
@[simp] theorem evalAST_successorVectorAST (n : Nat) :
    evalAST successorVectorAST n = listCode (successorVector n) := by
  have hs : encode (‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1) =
      Nat.pair 2 (Nat.pair 2 (Nat.pair 0 (listCode [Nat.pair 0 0 + 1, Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1]))) + 1 := by
    simp [Semiterm.encode_eq_toNat, Semiterm.toNat, Matrix.vecToNat, listCode]; rfl
  simp [successorVectorAST, successorVector, hs, listCode]
attribute [irreducible] zeroVectorAST successorVectorAST

/-- `PrimrecAST` building the unclosed induction formula body for arity `n` and formula `e` (`inductionBodyCode`). -/
def inductionBodyCodeAST : PrimrecAST :=
  let n := PrimrecAST.left; let e := PrimrecAST.right
  let sz := PrimrecAST.comp substCodeAST (.pair (.comp zeroVectorAST n) e)
  let ss := PrimrecAST.comp substCodeAST (.pair (.comp successorVectorAST n) e)
  node2AST (constAST 4) sz (node2AST (constAST 4) (node1AST (constAST 5) (node2AST (constAST 4) e ss)) (node1AST (constAST 5) e))

/-- Evaluation of `inductionBodyCodeAST` matches `inductionBodyCode n e`. -/
@[simp] theorem evalAST_inductionBodyCodeAST (n e : Nat) :
    evalAST inductionBodyCodeAST (Nat.pair n e) = inductionBodyCode n e := by
  simp [inductionBodyCodeAST, inductionBodyCode, node, listCode]
attribute [irreducible] inductionBodyCodeAST

/-- `PrimrecAST` building the universally closed induction axiom (`inductionCode`). -/
def inductionCodeAST : PrimrecAST := .comp closeCodeAST (.pair .left inductionBodyCodeAST)

/-- Evaluation of `inductionCodeAST` matches `inductionCode n e`. -/
@[simp] theorem evalAST_inductionCodeAST (n e : Nat) :
    evalAST inductionCodeAST (Nat.pair n e) = inductionCode n e := by
  simp [inductionCodeAST, inductionCode]
attribute [irreducible] inductionCodeAST

private def inductionEntryInnerAST : PrimrecAST :=
  iteAST .right (.comp .succ (.comp inductionCodeAST (.pair .left (.comp predAST .right)))) .zero

/-- `PrimrecAST` validating and expanding an induction axiom specification `(n, a)` (`inductionEntry`). -/
def inductionEntryAST : PrimrecAST :=
  .comp inductionEntryInnerAST (.pair .left (.comp normalizedEmptyAST (.pair (.comp .succ .left) .right)))

/-- Evaluation of `inductionEntryAST` matches `inductionEntry n a`. -/
@[simp] theorem evalAST_inductionEntryAST (n a : Nat) :
    evalAST inductionEntryAST (Nat.pair n a) = inductionEntry n a := by
  have hi (m z : Nat) : evalAST inductionEntryInnerAST (Nat.pair m z) =
      if z = 0 then 0 else inductionCode m (z - 1) + 1 := by
    simp [inductionEntryInnerAST]
  simp only [inductionEntryAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_succ, evalAST_right,
    Nat.unpair_pair, evalAST_normalizedEmptyAST, hi, inductionEntry]
attribute [irreducible] inductionEntryInnerAST inductionEntryAST

/-- `PrimrecAST` decoding either a base HA axiom or an induction axiom (`axiomEntry`). -/
def axiomEntryAST : PrimrecAST :=
  let d := PrimrecAST.comp predAST idAST
  let t := PrimrecAST.comp .left d; let l := PrimrecAST.comp .right d
  let len := PrimrecAST.comp listLenAST l
  let a0 := getD0AST l .zero; let a1 := getD0AST l (constAST 1)
  let b0 := iteAST (eq2AST len (constAST 1)) (.comp baseEntryAST a0) .zero
  let b1 := iteAST (eq2AST len (constAST 2)) (.comp inductionEntryAST (.pair a0 a1)) .zero
  iteAST idAST (dispatchAST t 0 [b0, b1] .zero) .zero

/-- Evaluation of `axiomEntryAST` matches `axiomEntry q`. -/
@[simp] theorem evalAST_axiomEntryAST (q : Nat) :
    evalAST axiomEntryAST q = axiomEntry q := by
  cases q with
  | zero => simp [axiomEntryAST, axiomEntry]
  | succ m =>
    have hf : Nat.natToList m.unpair.2 = fields m := rfl
    have harg (i : Nat) : (Nat.natToList m.unpair.2).getD i 0 = arg m i := rfl
    unfold axiomEntryAST
    rw [evalAST_iteAST, evalAST_idAST]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [evalAST_dispatch0_of_eq (t := m.unpair.1) (by simp)]
    simp only [axiomEntry, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases htag : m.unpair.1 with _ | _ | k
    · dsimp only [List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_eq2AST, evalAST_comp', evalAST_listLenAST, evalAST_right,
        evalAST_predAST, evalAST_idAST, evalAST_constAST, evalAST_baseEntryAST, evalAST_getD0AST,
        evalAST_zero, Nat.add_sub_cancel, harg, hf, ↓reduceIte]
      by_cases hl : (fields m).length = 1 <;> simp [hl, arg]
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp only [evalAST_iteAST, evalAST_eq2AST, evalAST_comp', evalAST_listLenAST, evalAST_right,
        evalAST_predAST, evalAST_idAST, evalAST_constAST, evalAST_inductionEntryAST, evalAST_pair',
        evalAST_getD0AST, evalAST_zero, Nat.add_sub_cancel, harg, hf, show ¬ (1 = 0) by omega, ↓reduceIte]
      by_cases hl : (fields m).length = 2 <;> simp [hl, arg]
    · simp [List.getElem?_cons_succ, show ¬ (k + 2 = 0) by omega, show ¬ (k + 2 = 1) by omega]
attribute [irreducible] axiomEntryAST

/-- `PrimrecAST` mapping `axiomEntry` across a coded list of axiom citations (`axiomCodes`). -/
def axiomCodesAST : PrimrecAST := map1AST (.comp predAST axiomEntryAST)

/-- Evaluation of `axiomCodesAST` matches `listCode (axiomCodes (Nat.natToList e))`. -/
@[simp] theorem evalAST_axiomCodesAST (e : Nat) :
    evalAST axiomCodesAST e = listCode (axiomCodes (Nat.natToList e)) := by
  simp only [axiomCodesAST, evalAST_map1AST, axiomCodes]
  exact congrArg listCode (List.map_congr_left fun q _ => by simp)
attribute [irreducible] axiomCodesAST

/-! ### LJ Rule Reconstruction, DAG Proof Validator, and `validRawCode` -/

open PNP.NumericValidation

/-- Encode `Option Nat` as `0` (`none`) or `x + 1` (`some x`). -/
def encOptNat : Option Nat → Nat | none => 0 | some x => x + 1
/-- Encode a `RawJudgment` `(Γ, Ξ)` as a single `Nat` pair. -/
def encRawJ (j : RawJudgment) : Nat := Nat.pair (listCode j.1) (encOptNat j.2)
/-- Encode `Option RawJudgment` as `0` (`none`) or `encRawJ j + 1` (`some j`). -/
def encOptJ : Option RawJudgment → Nat | none => 0 | some j => encRawJ j + 1
/-- Encode `RawData` `(premises, conclusion)` as a single `Nat` pair. -/
def encRawD (r : RawData) : Nat := Nat.pair (listCode (r.1.map encRawJ)) (encRawJ r.2)
/-- Encode `Option RawData` as `0` (`none`) or `encRawD r + 1` (`some r`). -/
def encOptD : Option RawData → Nat | none => 0 | some r => encRawD r + 1
/-- Encode a parsed proof-DAG `RawNode` `(claim, ruleData, premiseRefs)` as a `Nat`. -/
def encRawNode (n : RawNode) : Nat := Nat.pair (encRawJ n.1) (Nat.pair (encRawD n.2.1) (listCode n.2.2))
/-- Encode `Option RawNode` as `0` (`none`) or `encRawNode n + 1` (`some n`). -/
def encOptNode : Option RawNode → Nat | none => 0 | some n => encRawNode n + 1
/-- Encode `Option (List RawJudgment)` (the running DAG validation state) as a `Nat`. -/
def encOptKs : Option (List RawJudgment) → Nat | none => 0 | some ks => listCode (ks.map encRawJ) + 1

private theorem encOptNat_inj {a b : Option Nat} : encOptNat a = encOptNat b ↔ a = b := by
  cases a <;> cases b <;> simp [encOptNat]

/-- `PrimrecAST` normalizing a single intuitionistic formula code (`normFormula`). -/
def normFormulaAST : PrimrecAST := .comp predAST normalizedNatAST
/-- `PrimrecAST` normalizing a coded formula context (`normContext`). -/
def normContextAST : PrimrecAST :=
  iteAST contextOkAST (.comp (map1AST (.comp normFormulaAST (.pair .zero idAST))) idAST) .zero
/-- `PrimrecAST` normalizing an optional succedent head formula (`normHead`). -/
def normHeadAST : PrimrecAST := iteAST idAST (.comp normalizedNatAST (.pair .zero predAST)) .zero
/-- `PrimrecAST` normalizing a `0`-semiterm code (`normTerm`). -/
def normTermAST : PrimrecAST := .comp predAST (.comp termEntryNatAST (.pair .zero idAST))

/-- Evaluation of `normFormulaAST` matches `normFormula n q`. -/
@[simp] theorem evalAST_normFormulaAST (n q : Nat) :
    evalAST normFormulaAST (Nat.pair n q) = normFormula n q := by
  simp [normFormulaAST, normFormula]

private theorem normContext_eq_ite (q : Nat) :
    normContext q = if contextOk q then (Nat.natToList q).map (normFormula 0) else [] := by
  unfold normContext normalizedContext contextOk parseContext
  generalize Nat.natToList q = l
  have h : ∀ xs : List Nat, ((parseList (ofNat (ξ := Nat) 0) xs).map (List.map PNP.NumericIntuitionisticSyntax.toNat)).getD [] =
      if (parseList (ofNat (ξ := Nat) 0) xs).isSome then xs.map (normFormula 0) else [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hx : ofNat (ξ := Nat) 0 x with
      | none => simp [parseList, hx]
      | some A =>
        cases hxs : parseList (ofNat (ξ := Nat) 0) xs with
        | none => simp [parseList, hx, hxs]
        | some rest =>
          simp only [hxs, Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some] at ih
          simp [parseList, hx, hxs, normFormula_eq hx, ← ih]
  exact h l

/-- Evaluation of `normContextAST` matches `listCode (normContext q)`. -/
@[simp] theorem evalAST_normContextAST (q : Nat) :
    evalAST normContextAST q = listCode (normContext q) := by
  rw [normContext_eq_ite]
  simp only [normContextAST, evalAST_iteAST, evalAST_contextOkAST, evalAST_comp', evalAST_map1AST,
    evalAST_idAST]
  cases contextOk q with
  | false => simp [listCode]
  | true =>
    simp only [Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte]
    exact congrArg listCode (List.map_congr_left fun x _ => by simp)

/-- Evaluation of `normHeadAST` matches `encOptNat (normHead q)`. -/
@[simp] theorem evalAST_normHeadAST (q : Nat) :
    evalAST normHeadAST q = encOptNat (normHead q) := by
  cases q with
  | zero => simp [normHeadAST, normHead, decodeHead, encOptNat]
  | succ d =>
    simp only [normHeadAST, evalAST_iteAST, evalAST_idAST, Nat.succ_ne_zero, ↓reduceIte,
      evalAST_comp', evalAST_normalizedNatAST, evalAST_pair', evalAST_zero, evalAST_predAST,
      Nat.add_sub_cancel, normHead, decodeHead, Nat.add_one_ne_zero]
    cases hd : ofNat (ξ := Nat) 0 d <;> simp [normalized, hd, encOptNat]

/-- Evaluation of `normTermAST` matches `normTerm q`. -/
@[simp] theorem evalAST_normTermAST (q : Nat) :
    evalAST normTermAST q = normTerm q := by
  simp only [normTermAST, evalAST_comp', evalAST_predAST, evalAST_termEntryNatAST, evalAST_pair',
    evalAST_zero, evalAST_idAST, normTerm, termEntry]
  cases (decode q : Option (SyntacticTerm ℒₒᵣ)) <;> rfl
attribute [irreducible] normFormulaAST normContextAST normHeadAST normTermAST

/-- `PrimrecAST` shifting free variables across every formula in a coded context (`shiftContext`). -/
def shiftContextAST : PrimrecAST := map1AST shiftFormulaAST
/-- Evaluation of `shiftHeadAST` shifts free variables in an optional succedent head formula (`shiftHead`). -/
def shiftHeadAST : PrimrecAST := iteAST idAST (.comp .succ (.comp shiftFormulaAST predAST)) .zero

/-- Evaluation of `shiftContextAST` matches `listCode (shiftContext Γ)`. -/
@[simp] theorem evalAST_shiftContextAST (Γ : List Nat) :
    evalAST shiftContextAST (listCode Γ) = listCode (shiftContext Γ) := by
  simp only [shiftContextAST, evalAST_map1AST, natToList_listCode, shiftContext]
  exact congrArg listCode (List.map_congr_left fun x _ => evalAST_shiftFormulaAST x)

/-- Evaluation of `shiftHeadAST` matches `encOptNat (shiftHead Ξ)`. -/
@[simp] theorem evalAST_shiftHeadAST (Ξ : Option Nat) :
    evalAST shiftHeadAST (encOptNat Ξ) = encOptNat (shiftHead Ξ) := by
  cases Ξ <;> simp [shiftHeadAST, encOptNat, shiftHead]
attribute [irreducible] shiftContextAST shiftHeadAST

/-- `PrimrecAST` checking equality of two encoded `RawJudgment` values up to context multiset equality (`judgmentEq`). -/
def judgmentEqAST : PrimrecAST :=
  and2AST (.comp contextEqAST (.pair (.comp .left .left) (.comp .left .right)))
    (eq2AST (.comp .right .left) (.comp .right .right))

/-- Evaluation of `judgmentEqAST` matches `(judgmentEq a b).toNat`. -/
@[simp] theorem evalAST_judgmentEqAST (a b : RawJudgment) :
    evalAST judgmentEqAST (Nat.pair (encRawJ a) (encRawJ b)) = (judgmentEq a b).toNat := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [judgmentEqAST, encRawJ, evalAST_and2AST, evalAST_comp', evalAST_contextEqAST,
    evalAST_eq2AST, evalAST_pair', evalAST_left, evalAST_right, Nat.unpair_pair,
    toNat_ne_zero, encOptNat_inj, judgmentEq]
attribute [irreducible] judgmentEqAST

/-- `PrimrecAST` validating and normalizing a coded LJ sequent judgment (`normalizeJudgment`). -/
def normalizeJudgmentAST : PrimrecAST :=
  iteAST judgmentOkAST
    (.comp .succ (.pair (.comp normContextAST (getD0AST idAST .zero))
      (.comp normHeadAST (getD0AST idAST (constAST 1)))))
    .zero

/-- Evaluation of `normalizeJudgmentAST` matches `encOptJ (normalizeJudgment q)`. -/
@[simp] theorem evalAST_normalizeJudgmentAST (q : Nat) :
    evalAST normalizeJudgmentAST q = encOptJ (normalizeJudgment q) := by
  simp only [normalizeJudgmentAST, evalAST_iteAST, evalAST_judgmentOkAST, evalAST_comp',
    evalAST_succ, evalAST_pair', evalAST_normContextAST, evalAST_normHeadAST, evalAST_getD0AST,
    evalAST_idAST, evalAST_zero, evalAST_constAST, normalizeJudgment]
  cases judgmentOk q <;> simp [encOptJ, encRawJ]
attribute [irreducible] normalizeJudgmentAST

/-- Binary `PrimrecAST` combinator concatenating two Gödel-coded lists. -/
def append2AST (a b : PrimrecAST) : PrimrecAST := .comp listAppendAST (.pair a b)
/-- Evaluation equation for `append2AST`. -/
@[simp] theorem evalAST_append2AST (a b : PrimrecAST) (x : Nat) :
    evalAST (append2AST a b) x = listCode (Nat.natToList (evalAST a x) ++ Nat.natToList (evalAST b x)) := by
  simp [append2AST]
attribute [irreducible] append2AST

private def bodyPackedAST : PrimrecAST :=
  let r := PrimrecAST.right
  let ctxs := PrimrecAST.comp .left r
  let fs := PrimrecAST.comp .left (.comp .right r)
  let hds := PrimrecAST.comp .right (.comp .right r)
  let ca := getD0AST ctxs .zero; let cb := getD0AST ctxs (constAST 1); let sca := getD0AST ctxs (constAST 2)
  let fa := getD0AST fs .zero; let fb := getD0AST fs (constAST 1); let fc := getD0AST fs (constAST 2)
  let fd := getD0AST fs (constAST 3); let f1b := getD0AST fs (constAST 4)
  let of1b := getD0AST fs (constAST 5); let sf1b := getD0AST fs (constAST 6)
  let hc := getD0AST hds .zero; let hd := getD0AST hds (constAST 1)
  let he := getD0AST hds (constAST 2); let shc := getD0AST hds (constAST 3)
  let someF (x : PrimrecAST) := PrimrecAST.comp .succ x
  let b0 := PrimrecAST.pair .zero (.pair (list1AST fa) (someF fa))
  let b1 := PrimrecAST.pair
    (list2AST (.pair ca (someF fc)) (.pair (append2AST cb (list1AST fc)) hd))
    (.pair (append2AST ca cb) hd)
  let b2 := PrimrecAST.pair
    (list1AST (.pair (append2AST ca (list2AST fb fb)) hc))
    (.pair (append2AST ca (list1AST fb)) hc)
  let b3 := PrimrecAST.pair (list1AST (.pair ca hc)) (.pair (append2AST ca (list1AST fb)) hc)
  let b4 := PrimrecAST.pair (list1AST (.pair ca .zero)) (.pair ca (someF fb))
  let b5 := PrimrecAST.pair .zero (.pair .zero (someF (node2AST (constAST 4) iFalsumAST iFalsumAST)))
  let b6 := PrimrecAST.pair .zero (.pair (list1AST iFalsumAST) .zero)
  let b7 := PrimrecAST.pair
    (list1AST (.pair (append2AST ca (list1AST fb)) (someF fc)))
    (.pair ca (someF (node2AST (constAST 4) fb fc)))
  let b8 := PrimrecAST.pair
    (list2AST (.pair ca (someF fc)) (.pair (append2AST cb (list1AST fd)) he))
    (.pair (append2AST (append2AST ca cb) (list1AST (node2AST (constAST 4) fc fd))) he)
  let b9 := PrimrecAST.pair
    (list2AST (.pair ca (someF fb)) (.pair ca (someF fc)))
    (.pair ca (someF (node2AST (constAST 2) fb fc)))
  let b10 := PrimrecAST.pair
    (list1AST (.pair (append2AST ca (list2AST fb fc)) hd))
    (.pair (append2AST ca (list1AST (node2AST (constAST 2) fb fc))) hd)
  let b11 := PrimrecAST.pair (list1AST (.pair ca (someF fb))) (.pair ca (someF (node2AST (constAST 3) fb fc)))
  let b12 := PrimrecAST.pair (list1AST (.pair ca (someF fc))) (.pair ca (someF (node2AST (constAST 3) fb fc)))
  let b13 := PrimrecAST.pair
    (list2AST (.pair (append2AST ca (list1AST fb)) hd) (.pair (append2AST ca (list1AST fc)) hd))
    (.pair (append2AST ca (list1AST (node2AST (constAST 3) fb fc))) hd)
  let b14 := PrimrecAST.pair (list1AST (.pair sca (someF of1b))) (.pair ca (someF (node1AST (constAST 5) f1b)))
  let b15 := PrimrecAST.pair
    (list1AST (.pair (append2AST ca (list1AST sf1b)) hd))
    (.pair (append2AST ca (list1AST (node1AST (constAST 5) f1b))) hd)
  let b16 := PrimrecAST.pair (list1AST (.pair ca (someF sf1b))) (.pair ca (someF (node1AST (constAST 6) f1b)))
  let b17 := PrimrecAST.pair
    (list1AST (.pair (append2AST sca (list1AST of1b)) shc))
    (.pair (append2AST ca (list1AST (node1AST (constAST 6) f1b))) hc)
  dispatchAST .left 0 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17] .zero

private theorem evalAST_bodyPackedAST (tag : Nat) (ca cb sca : List Nat)
    (fa fb fc fd f1b of1b sf1b : Nat) (hc hd he shc : Option Nat) :
    evalAST bodyPackedAST
      (Nat.pair tag
        (Nat.pair (listCode [listCode ca, listCode cb, listCode sca])
          (Nat.pair (listCode [fa, fb, fc, fd, f1b, of1b, sf1b])
            (listCode [encOptNat hc, encOptNat hd, encOptNat he, encOptNat shc])))) =
      encRawD (
        if tag = 0 then ([], ([fa], some fa)) else
        if tag = 1 then ([(ca, some fc), (cb ++ [fc], hd)], (ca ++ cb, hd)) else
        if tag = 2 then ([(ca ++ [fb, fb], hc)], (ca ++ [fb], hc)) else
        if tag = 3 then ([(ca, hc)], (ca ++ [fb], hc)) else
        if tag = 4 then ([(ca, none)], (ca, some fb)) else
        if tag = 5 then ([], ([], some (node 4 [node 0 [], node 0 []]))) else
        if tag = 6 then ([], ([node 0 []], none)) else
        if tag = 7 then ([(ca ++ [fb], some fc)], (ca, some (node 4 [fb, fc]))) else
        if tag = 8 then ([(ca, some fc), (cb ++ [fd], he)], (ca ++ cb ++ [node 4 [fc, fd]], he)) else
        if tag = 9 then ([(ca, some fb), (ca, some fc)], (ca, some (node 2 [fb, fc]))) else
        if tag = 10 then ([(ca ++ [fb, fc], hd)], (ca ++ [node 2 [fb, fc]], hd)) else
        if tag = 11 then ([(ca, some fb)], (ca, some (node 3 [fb, fc]))) else
        if tag = 12 then ([(ca, some fc)], (ca, some (node 3 [fb, fc]))) else
        if tag = 13 then ([(ca ++ [fb], hd), (ca ++ [fc], hd)], (ca ++ [node 3 [fb, fc]], hd)) else
        if tag = 14 then ([(sca, some of1b)], (ca, some (node 5 [f1b]))) else
        if tag = 15 then ([(ca ++ [sf1b], hd)], (ca ++ [node 5 [f1b]], hd)) else
        if tag = 16 then ([(ca, some sf1b)], (ca, some (node 6 [f1b]))) else
        if tag = 17 then ([(sca ++ [of1b], shc)], (ca ++ [node 6 [f1b]], hc)) else ([], ([], none))) := by
  have hl0 : Nat.natToList 0 = [] := by simp [Nat.natToList]
  have hcons (x y : Nat) : Nat.natToList (Nat.pair x y + 1) = x :: Nat.natToList y := by simp [Nat.natToList]
  unfold bodyPackedAST
  rw [evalAST_dispatch0_of_eq (t := tag) (by simp only [evalAST_left, Nat.unpair_pair])]
  by_cases ht : tag < 18
  · interval_cases tag <;>
      (dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero];
       simp only [evalAST_pair', evalAST_comp', evalAST_succ, evalAST_getD0AST, evalAST_append2AST,
         evalAST_cons2AST, evalAST_nodeAST, evalAST_iFalsumAST,
         evalAST_left, evalAST_right, evalAST_constAST, evalAST_zero,
         Nat.unpair_pair, natToList_listCode, hcons, hl0, List.getD_cons_zero, List.getD_cons_succ,
         Nat.reduceEqDiff, ↓reduceIte, encRawD, encRawJ, encOptNat, List.map,
         node, syntax_listCode_eq, listCode])
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht), evalAST_zero]
    have hne (c : Nat) (hc : c < 18) : tag ≠ c := fun h => ht (h ▸ hc)
    rw [ite_eq_right (hne 0 (by decide)), ite_eq_right (hne 1 (by decide)), ite_eq_right (hne 2 (by decide)),
      ite_eq_right (hne 3 (by decide)), ite_eq_right (hne 4 (by decide)), ite_eq_right (hne 5 (by decide)),
      ite_eq_right (hne 6 (by decide)), ite_eq_right (hne 7 (by decide)), ite_eq_right (hne 8 (by decide)),
      ite_eq_right (hne 9 (by decide)), ite_eq_right (hne 10 (by decide)), ite_eq_right (hne 11 (by decide)),
      ite_eq_right (hne 12 (by decide)), ite_eq_right (hne 13 (by decide)), ite_eq_right (hne 14 (by decide)),
      ite_eq_right (hne 15 (by decide)), ite_eq_right (hne 16 (by decide)), ite_eq_right (hne 17 (by decide))]
    rfl
attribute [irreducible] bodyPackedAST

private def bodyArgsInnerAST : PrimrecAST :=
  let tag := PrimrecAST.left; let r := PrimrecAST.right
  let ctx2 := PrimrecAST.comp .left r
  let fs5 := PrimrecAST.comp .left (.comp .right r)
  let tc := PrimrecAST.comp .left (.comp .right (.comp .right r))
  let hds3 := PrimrecAST.comp .right (.comp .right (.comp .right r))
  let ca := getD0AST ctx2 .zero; let cb := getD0AST ctx2 (constAST 1)
  let ctxs := list3AST ca cb (.comp shiftContextAST ca)
  let f1b := getD0AST fs5 (constAST 4)
  let fs := PrimrecAST.comp listAppendAST (.pair fs5 (list2AST (.comp openFormulaAST f1b) (.comp substFormulaAST (.pair tc f1b))))
  let hc := getD0AST hds3 .zero
  let hds := PrimrecAST.comp listSnocAST (.pair hds3 (.comp shiftHeadAST hc))
  .pair tag (.pair ctxs (.pair fs hds))

private def bodyArgsAST : PrimrecAST :=
  let tag := PrimrecAST.left; let l := PrimrecAST.right
  let a := getD0AST l .zero; let b := getD0AST l (constAST 1); let c := getD0AST l (constAST 2)
  let d := getD0AST l (constAST 3); let e := getD0AST l (constAST 4)
  let ctx2 := PrimrecAST.comp (map1AST normContextAST) (list2AST a b)
  let fInputs := cons2AST (.pair .zero a) (cons2AST (.pair .zero b) (cons2AST (.pair .zero c)
    (cons2AST (.pair .zero d) (list1AST (.pair (constAST 1) b)))))
  let fs5 := PrimrecAST.comp (map1AST normFormulaAST) fInputs
  let hds3 := PrimrecAST.comp (map1AST normHeadAST) (list3AST c d e)
  .comp bodyArgsInnerAST (.pair tag (.pair ctx2 (.pair fs5 (.pair (.comp normTermAST c) hds3))))

private theorem evalAST_bodyArgsAST (tag : Nat) (l : List Nat) :
    evalAST bodyArgsAST (Nat.pair tag (listCode l)) =
      let a := l.getD 0 0; let b := l.getD 1 0; let c := l.getD 2 0; let d := l.getD 3 0; let e := l.getD 4 0
      Nat.pair tag
        (Nat.pair (listCode [listCode (normContext a), listCode (normContext b), listCode (shiftContext (normContext a))])
          (Nat.pair (listCode [normFormula 0 a, normFormula 0 b, normFormula 0 c, normFormula 0 d,
              normFormula 1 b, openFormula (normFormula 1 b), substFormula (normTerm c) (normFormula 1 b)])
            (listCode [encOptNat (normHead c), encOptNat (normHead d), encOptNat (normHead e),
              encOptNat (shiftHead (normHead c))]))) := by
  have hl0 : Nat.natToList 0 = [] := by simp [Nat.natToList]
  have hcons (x y : Nat) : Nat.natToList (Nat.pair x y + 1) = x :: Nat.natToList y := by simp [Nat.natToList]
  simp only [bodyArgsAST, bodyArgsInnerAST, evalAST_comp', evalAST_pair', evalAST_left, evalAST_right,
    evalAST_getD0AST, evalAST_map1AST, evalAST_cons2AST,
    evalAST_listAppendAST, evalAST_listSnocAST, evalAST_zero, evalAST_constAST,
    Nat.unpair_pair, natToList_listCode, hcons, hl0, List.map, List.getD_cons_zero, List.getD_cons_succ,
    evalAST_normContextAST, evalAST_normFormulaAST, evalAST_normHeadAST, evalAST_normTermAST,
    evalAST_shiftContextAST, evalAST_openFormulaAST, evalAST_substFormulaAST, evalAST_shiftHeadAST,
    listCode]
  rfl
attribute [irreducible] bodyArgsInnerAST bodyArgsAST

/-- `PrimrecAST` reconstructing `(premises, conclusion)` for an LJ rule `(tag, args)` (`body`). -/
def bodyAST : PrimrecAST := .comp bodyPackedAST bodyArgsAST

/-- Evaluation of `bodyAST` matches `encRawD (body tag l)`. -/
@[simp] theorem evalAST_bodyAST (tag : Nat) (l : List Nat) :
    evalAST bodyAST (Nat.pair tag (listCode l)) = encRawD (body tag l) := by
  rw [bodyAST, evalAST_comp', evalAST_bodyArgsAST, evalAST_bodyPackedAST]; rfl
attribute [irreducible] bodyAST

/-- `PrimrecAST` validating and reconstructing an encoded LJ rule (`reconstruct`). -/
def reconstructAST : PrimrecAST :=
  let d := PrimrecAST.comp predAST idAST
  iteAST ruleOkAST (.comp .succ (.comp bodyAST (.pair (.comp .left d) (.comp .right d)))) .zero

/-- Evaluation of `reconstructAST` matches `encOptD (reconstruct q)`. -/
@[simp] theorem evalAST_reconstructAST (q : Nat) :
    evalAST reconstructAST q = encOptD (reconstruct q) := by
  have hf (m : Nat) : m.unpair.2 = listCode (fields m) := (listCode_natToList m.unpair.2).symm
  simp only [reconstructAST, evalAST_iteAST, evalAST_ruleOkAST, evalAST_comp', evalAST_succ,
    evalAST_pair', evalAST_left, evalAST_right, evalAST_predAST, evalAST_idAST, evalAST_zero,
    hf, evalAST_bodyAST, reconstruct]
  cases ruleOk q <;> simp [encOptD]
attribute [irreducible] reconstructAST

/-- `PrimrecAST` comparing two encoded `Option RawJudgment` values (`optionEq`). -/
def optionEqAST : PrimrecAST :=
  iteAST .left
    (iteAST .right (.comp judgmentEqAST (.pair (.comp predAST .left) (.comp predAST .right))) .zero)
    (.comp notBoolAST .right)

/-- Evaluation of `optionEqAST` matches `(optionEq a b).toNat`. -/
@[simp] theorem evalAST_optionEqAST (a b : Option RawJudgment) :
    evalAST optionEqAST (Nat.pair (encOptJ a) (encOptJ b)) = (optionEq a b).toNat := by
  cases a <;> cases b <;> simp [optionEqAST, encOptJ, optionEq]
attribute [irreducible] optionEqAST

/-- `PrimrecAST` comparing two lists of encoded `Option RawJudgment` values (`listEq`). -/
def listEqAST : PrimrecAST :=
  let step := PrimrecAST.comp optionEqAST
    (.pair (getD0AST (.comp .left .left) .right) (getD0AST (.comp .right .left) .right))
  and2AST (eq2AST (.comp listLenAST .left) (.comp listLenAST .right))
    (.comp (boundedAllAST step) (.pair idAST (.comp listLenAST .left)))

/-- Evaluation of `listEqAST` matches `(listEq a b).toNat`. -/
@[simp] theorem evalAST_listEqAST (a b : List (Option RawJudgment)) :
    evalAST listEqAST (Nat.pair (listCode (a.map encOptJ)) (listCode (b.map encOptJ))) =
      (listEq a b).toNat := by
  have hget (xs : List (Option RawJudgment)) (i : Nat) :
      (xs.map encOptJ).getD i 0 = encOptJ (xs.getD i none) := by
    by_cases hi : i < xs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), encOptJ]
  simp only [listEqAST, evalAST_and2AST, evalAST_eq2AST, evalAST_comp', evalAST_listLenAST,
    evalAST_left, evalAST_right, evalAST_boundedAllAST, evalAST_pair', evalAST_idAST,
    evalAST_getD0AST, Nat.unpair_pair, natToList_listCode, List.length_map, hget,
    evalAST_optionEqAST, toNat_ne_zero, listEq, decide_and_eq]
  congr 2; apply decide_eq_decide.mpr; refine forall_congr' fun i => imp_congr_right fun _ => ?_
  cases optionEq (a.getD i none) (b.getD i none) <;> simp
attribute [irreducible] listEqAST

private def parseNodeCombineAST : PrimrecAST :=
  let nj := PrimrecAST.left
  let rc := PrimrecAST.comp .left .right
  let refs := PrimrecAST.comp .right .right
  iteAST (and2AST nj rc) (.comp .succ (.pair (.comp predAST nj) (.pair (.comp predAST rc) refs))) .zero

/-- `PrimrecAST` parsing a 3-field coded proof-DAG node (`parseNode`). -/
def parseNodeAST : PrimrecAST :=
  iteAST (eq2AST listLenAST (constAST 3))
    (.comp parseNodeCombineAST
      (.pair (.comp normalizeJudgmentAST (getD0AST idAST .zero))
        (.pair (.comp reconstructAST (getD0AST idAST (constAST 1))) (getD0AST idAST (constAST 2)))))
    .zero

/-- Evaluation of `parseNodeAST` matches `encOptNode (parseNode q)`. -/
@[simp] theorem evalAST_parseNodeAST (q : Nat) :
    evalAST parseNodeAST q = encOptNode (parseNode q) := by
  simp only [parseNodeAST, parseNodeCombineAST, evalAST_iteAST, evalAST_eq2AST, evalAST_listLenAST,
    evalAST_constAST, evalAST_comp', evalAST_pair', evalAST_normalizeJudgmentAST, evalAST_reconstructAST,
    evalAST_getD0AST, evalAST_idAST, evalAST_zero, evalAST_and2AST, evalAST_left, evalAST_right,
    evalAST_succ, evalAST_predAST, Nat.unpair_pair, parseNode]
  by_cases hl : (Nat.natToList q).length = 3
  · simp only [hl, decide_true, Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte]
    cases normalizeJudgment ((Nat.natToList q).getD 0 0) <;>
      cases reconstruct ((Nat.natToList q).getD 1 0) <;>
      simp [encOptJ, encOptD, encOptNode, encRawNode, listCode_natToList]
  · simp [hl, encOptNode]
attribute [irreducible] parseNodeCombineAST parseNodeAST

/-- `PrimrecAST` verifying that a parsed `RawNode`'s conclusion and premise references match `known` (`nodeValid`). -/
def nodeValidAST : PrimrecAST :=
  let known := PrimrecAST.left; let nd := PrimrecAST.right
  let claim := PrimrecAST.comp .left nd
  let rdata := PrimrecAST.comp .left (.comp .right nd)
  let refs := PrimrecAST.comp .right (.comp .right nd)
  let prems := PrimrecAST.comp .left rdata; let concl := PrimrecAST.comp .right rdata
  and2AST (.comp judgmentEqAST (.pair claim concl))
    (.comp listEqAST (.pair (.comp (listMapAST listGetOptAST) (.pair known refs)) (.comp (map1AST .succ) prems)))

/-- Evaluation of `nodeValidAST` matches `(nodeValid ks n).toNat`. -/
@[simp] theorem evalAST_nodeValidAST (ks : List RawJudgment) (n : RawNode) :
    evalAST nodeValidAST (Nat.pair (listCode (ks.map encRawJ)) (encRawNode n)) = (nodeValid ks n).toNat := by
  rcases n with ⟨claim, ⟨prems, concl⟩, refs⟩
  have hevalEq :
      evalAST listEqAST
        (Nat.pair
          (listCode (refs.map fun x => evalAST listGetOptAST (Nat.pair (listCode (ks.map encRawJ)) x)))
          (listCode (List.map (evalAST .succ) (prems.map encRawJ)))) =
        (listEq (refs.map (fun i => ks[i]?)) (prems.map some)).toNat := by
    have h1 : (refs.map fun x => evalAST listGetOptAST (Nat.pair (listCode (ks.map encRawJ)) x)) =
        (refs.map (fun i => ks[i]?)).map encOptJ := by
      rw [List.map_map]; refine List.map_congr_left fun x _ => ?_
      dsimp only [Function.comp_apply]; rw [evalAST_listGetOptAST]; cases ks[x]? <;> rfl
    have h2 : List.map (evalAST .succ) (prems.map encRawJ) = (prems.map some).map encOptJ := by
      rw [List.map_map, List.map_map]; rfl
    rw [h1, h2, evalAST_listEqAST]
  simp only [nodeValidAST, encRawNode, encRawD, evalAST_and2AST, evalAST_comp', evalAST_judgmentEqAST,
    evalAST_pair', evalAST_left, evalAST_right, evalAST_listMapAST, evalAST_map1AST,
    Nat.unpair_pair, natToList_listCode, hevalEq, toNat_ne_zero, nodeValid]
attribute [irreducible] nodeValidAST

private def advanceCombineAST : PrimrecAST :=
  let ks := PrimrecAST.comp predAST .left
  let nd := PrimrecAST.comp predAST .right
  iteAST (and2AST .left .right)
    (iteAST (.comp nodeValidAST (.pair ks nd))
      (.comp .succ (.comp listSnocAST (.pair ks (.comp .left nd))))
      .zero)
    .zero

/-- `PrimrecAST` executing one DAG validation step, appending the new claim if valid (`advance`). -/
def advanceAST : PrimrecAST := .comp advanceCombineAST (.pair .left (.comp parseNodeAST .right))

/-- Evaluation of `advanceAST` matches `encOptKs (advance known q)`. -/
@[simp] theorem evalAST_advanceAST (known : Option (List RawJudgment)) (q : Nat) :
    evalAST advanceAST (Nat.pair (encOptKs known) q) = encOptKs (advance known q) := by
  simp only [advanceAST, advanceCombineAST, evalAST_comp', evalAST_pair', evalAST_left,
    evalAST_parseNodeAST, evalAST_right, evalAST_iteAST, evalAST_and2AST, evalAST_predAST,
    evalAST_succ, evalAST_listSnocAST, Nat.unpair_pair, advance]
  cases known with
  | none => simp [encOptKs]
  | some ks =>
    cases parseNode q with
    | none => simp [encOptKs, encOptNode]
    | some n =>
      rcases n with ⟨claim, rdata, refs⟩
      simp only [encOptKs, encOptNode, Nat.add_one_ne_zero, Bool.toNat_true, Nat.one_ne_zero,
        ↓reduceIte, Nat.add_sub_cancel, evalAST_nodeValidAST, Option.bind_some]
      have hcl : (encRawNode (claim, rdata, refs)).unpair.1 = encRawJ claim := by simp [encRawNode]
      cases nodeValid ks (claim, rdata, refs) <;> simp [encOptKs, hcl]
attribute [irreducible] advanceCombineAST advanceAST

/-- `PrimrecAST` folding `advanceAST` across the list of proof-DAG nodes (`NumericValidation.run`). -/
def runAST : PrimrecAST := .comp (listFoldlAST (.comp advanceAST .right)) (.pair .zero idAST)

/-- Evaluation of `runAST` matches `encOptKs (NumericValidation.run nodes known)`. -/
@[simp] theorem evalAST_runAST (nodes : List Nat) (known : Option (List RawJudgment)) :
    evalAST runAST (Nat.pair (listCode nodes) (encOptKs known)) = encOptKs (NumericValidation.run nodes known) := by
  simp only [runAST, evalAST_comp', evalAST_pair', evalAST_zero, evalAST_idAST, evalAST_listFoldlAST,
    evalAST_right, Nat.unpair_pair, natToList_listCode, NumericValidation.run]
  induction nodes generalizing known with
  | nil => rfl
  | cons q qs ih => simp [List.foldl_cons, ih]
attribute [irreducible] runAST

private def goalWhenOkAST : PrimrecAST :=
  let ax := PrimrecAST.comp axiomCodesAST (getD0AST idAST (constAST 2))
  let tc := PrimrecAST.comp targetCodeAST
    (.pair (getD0AST idAST .zero) (.comp parsedMatrixCodeAST (getD0AST idAST (constAST 1))))
  .pair ax (.comp .succ (.comp predAST tc))

private theorem evalAST_goalWhenOkAST {q : Nat} (hok : certificateOk q = true) :
    evalAST goalWhenOkAST q = encRawJ (goalRaw q) := by
  have hm : (Nat.natToList q).getD 0 0 = mode q := by
    rw [← modeRaw_eq]; simp [modeRaw, hok]
  have ha : parsedMatrixCode ((Nat.natToList q).getD 1 0) = matrixCode q := by
    rw [← matrixCodeRaw_eq]; simp [matrixCodeRaw, hok]
  simp only [goalWhenOkAST, evalAST_pair', evalAST_comp', evalAST_axiomCodesAST, evalAST_getD0AST,
    evalAST_idAST, evalAST_constAST, evalAST_zero, evalAST_succ, evalAST_predAST,
    evalAST_targetCodeAST, evalAST_parsedMatrixCodeAST, hm, ha, goalRaw, encRawJ, encOptNat]
attribute [irreducible] goalWhenOkAST

private def validCheckRunAST : PrimrecAST :=
  let q := PrimrecAST.left; let runOut := PrimrecAST.right
  let ksAt := PrimrecAST.comp listGetOptAST (.pair (.comp predAST runOut) (getD0AST q (constAST 4)))
  iteAST runOut (.comp optionEqAST (.pair ksAt (.comp .succ (.comp goalWhenOkAST q)))) .zero

/-- Top-level `PrimrecAST` checking a complete raw numeric proof certificate (`validRaw`). -/
def validRawAST : PrimrecAST :=
  iteAST certificateOkAST
    (.comp validCheckRunAST (.pair idAST (.comp runAST (.pair (getD0AST idAST (constAST 3)) (constAST 1)))))
    .zero

/-- Evaluation of `validRawAST` matches `(validRaw q).toNat`. -/
@[simp] theorem evalAST_validRawAST (q : Nat) :
    evalAST validRawAST q = (validRaw q).toNat := by
  rw [validRawAST, evalAST_iteAST, evalAST_certificateOkAST, validRaw]
  cases hok : certificateOk q with
  | false => simp
  | true =>
    have hrun : evalAST runAST (Nat.pair ((Nat.natToList q).getD 3 0) 1) =
        encOptKs (NumericValidation.run (nodesRaw q) (some [])) := by
      have hnodes : (Nat.natToList q).getD 3 0 = listCode (nodesRaw q) := (listCode_natToList _).symm
      rw [hnodes]; exact evalAST_runAST (nodesRaw q) (some [])
    simp only [Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte, validCheckRunAST, evalAST_comp',
      evalAST_pair', evalAST_idAST, evalAST_getD0AST, evalAST_constAST, hrun,
      evalAST_iteAST, evalAST_left, evalAST_right, evalAST_predAST, evalAST_succ,
      Nat.unpair_pair, evalAST_goalWhenOkAST hok]
    cases NumericValidation.run (nodesRaw q) (some []) with
    | none => simp [encOptKs]
    | some ks =>
      have hget : evalAST listGetOptAST (Nat.pair (listCode (ks.map encRawJ)) ((Nat.natToList q).getD 4 0)) =
          encOptJ ks[resultRaw q]? := by
        rw [evalAST_listGetOptAST, resultRaw]; cases ks[(Nat.natToList q).getD 4 0]? <;> rfl
      have hsomeGoal : encRawJ (goalRaw q) + 1 = encOptJ (some (goalRaw q)) := rfl
      simp only [encOptKs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hget, hsomeGoal,
        Option.map_some, Option.getD_some]
      exact evalAST_optionEqAST ks[resultRaw q]? (some (goalRaw q))
attribute [irreducible] validCheckRunAST validRawAST

/-- Evaluation of `validRawAST` agrees with `(NumericAnnotatedChecker.valid q).toNat`. -/
theorem evalAST_validRawAST_eq_valid (q : Nat) :
    evalAST validRawAST q = (PNP.NumericAnnotatedChecker.valid q).toNat := by
  rw [evalAST_validRawAST, validRaw_eq]

/-- Compiled `Nat.Partrec.Code` implementing the total numeric proof certificate validator `validRaw`. -/
def validRawCode : Nat.Partrec.Code := compileAST validRawAST

/-- Total soundness of `validRawCode` against `evalAST validRawAST`. -/
theorem validRawCode_sound : ImplementsTotal1 validRawCode (evalAST validRawAST) :=
  compileAST_sound validRawAST
attribute [irreducible] validRawCode

/-- Evaluating `validRawCode` on `q` returns `Part.some (validRaw q).toNat`. -/
@[simp] theorem validRawCode_eval (q : Nat) :
    validRawCode.eval q = Part.some (validRaw q).toNat := by
  rw [validRawCode_sound q, evalAST_validRawAST]

/-- Evaluating `validRawCode` on `q` agrees with `Part.some (NumericAnnotatedChecker.valid q).toNat`. -/
theorem validRawCode_eval_valid (q : Nat) :
    validRawCode.eval q = Part.some (PNP.NumericAnnotatedChecker.valid q).toNat := by
  rw [validRawCode_eval, validRaw_eq]

end PNP.NumericValidatorCode
