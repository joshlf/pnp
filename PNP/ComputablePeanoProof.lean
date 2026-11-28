import PNP.ReifiedPartrec
import PNP.EffectiveWitnessSearch

/-! Tier-1 `PrimrecAST` recognizer for `Foundation`'s Tait/LK2 `Bootstrapping.Proof Peano`
predicate (with zero-duplication `Nat`, `Primrec₂`, `Nat.Partrec.Code`, and computable
`PR.Blueprint 0` exports) plus pure `PrimrecAST` formula-code builders `conditionalCodeAST`
and `substNumeralAST`. -/

namespace PNP.ComputablePeanoProof

open PNP.ReifiedPartrec
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Tag Dispatch, Strong Recursion, and `Nat` Bridges for `Bootstrapping` -/

abbrev and2AST (a b : PrimrecAST) : PrimrecAST := .comp andBoolAST (.pair a b)
abbrev or2AST (a b : PrimrecAST) : PrimrecAST := .comp orBoolAST (.pair a b)
abbrev eq2AST (a b : PrimrecAST) : PrimrecAST := .comp eqAST (.pair a b)
abbrev le2AST (a b : PrimrecAST) : PrimrecAST := .comp leAST (.pair a b)
abbrev lt2AST (a b : PrimrecAST) : PrimrecAST := .comp ltAST (.pair a b)

def dispatchTagAST (tag : PrimrecAST) : List PrimrecAST → PrimrecAST
  | [] => .zero
  | b :: bs => iteAST (eq2AST tag .zero) b (dispatchTagAST (.comp predAST tag) bs)

theorem evalAST_dispatchTagAST (bs : List PrimrecAST) (tag : PrimrecAST) (n : Nat) :
    evalAST (dispatchTagAST tag bs) n =
      match bs[evalAST tag n]? with | some b => evalAST b n | none => 0 := by
  induction bs generalizing tag with
  | nil => simp [dispatchTagAST]
  | cons b bs ih =>
    rw [dispatchTagAST, evalAST_iteAST]
    cases hk : evalAST tag n with
    | zero => simp [hk]
    | succ m =>
      simp only [evalAST_comp, evalAST_eqAST, evalAST_pair, evalAST_zero, Nat.unpair_pair, hk,
        Nat.succ_ne_zero, decide_false, Bool.toNat_false, ↓reduceIte, List.getElem?_cons_succ]
      rw [ih]; simp [hk]
attribute [irreducible] dispatchTagAST

private theorem decide_toNat_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} (h : P ↔ Q) :
    (@decide P dP).toNat = (@decide Q dQ).toNat := by
  cases dP with
  | isTrue hp => cases dQ with | isTrue _ => rfl | isFalse hq => exact absurd (h.mp hp) hq
  | isFalse hp => cases dQ with | isTrue hq => exact absurd (h.mpr hq) hp | isFalse _ => rfl

private theorem zero_eq_decide_toNat {Q : Prop} {dQ : Decidable Q} (h : ¬ Q) :
    0 = (@decide Q dQ).toNat := by
  cases dQ with | isTrue hq => exact absurd hq h | isFalse _ => rfl

private theorem one_eq_decide_toNat {Q : Prop} {dQ : Decidable Q} (h : Q) :
    1 = (@decide Q dQ).toNat := by
  cases dQ with | isTrue _ => rfl | isFalse hq => exact absurd h hq

@[simp] private theorem toNat_decide_ne_zero {P : Prop} [Decidable P] : (decide P).toNat ≠ 0 ↔ P := by
  by_cases h : P <;> simp [h]

@[simp] private theorem toNat_decide_bne_zero {P : Prop} [Decidable P] : ((decide P).toNat != 0) = decide P := by
  by_cases h : P <;> simp [h]

private theorem toNat_ne_zero_iff {P : Prop} {dP : Decidable P} : (@decide P dP).toNat ≠ 0 ↔ P := by
  cases dP with
  | isTrue h => exact ⟨fun _ => h, fun _ => Nat.one_ne_zero⟩
  | isFalse h => exact ⟨fun h0 => absurd rfl h0, fun hp => absurd hp h⟩

private theorem bne_zero_toNat_decide {P : Prop} {dP : Decidable P} :
    (((@decide P dP).toNat != 0)).toNat = (@decide P dP).toNat := by
  cases dP <;> rfl

open Classical in
private theorem toNat_and_eq {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} :
    (((@decide P dP).toNat != 0) && ((@decide Q dQ).toNat != 0)).toNat = (decide (P ∧ Q)).toNat := by
  cases dP with
  | isTrue hp => cases dQ with
    | isTrue hq => exact one_eq_decide_toNat ⟨hp, hq⟩
    | isFalse hq => exact zero_eq_decide_toNat (fun h => hq h.2)
  | isFalse hp => exact zero_eq_decide_toNat (fun h => hp h.1)

open Classical in
private theorem toNat_or_eq {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} :
    (((@decide P dP).toNat != 0) || ((@decide Q dQ).toNat != 0)).toNat = (decide (P ∨ Q)).toNat := by
  cases dP with
  | isTrue hp => exact one_eq_decide_toNat (Or.inl hp)
  | isFalse hp => cases dQ with
    | isTrue hq => exact one_eq_decide_toNat (Or.inr hq)
    | isFalse hq => exact zero_eq_decide_toNat (fun h => h.elim hp hq)

private theorem oring_le_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : V) :
    a ≤ b ↔ a = b ∨ a < b := le_iff_eq_or_lt

private theorem foundation_le_iff_nat_le (a b : Nat) :
    @LE.le Nat instLE_foundation a b ↔ @LE.le Nat instLENat a b :=
  (oring_le_iff (V := Nat) a b).trans
    ⟨fun | Or.inl h => Nat.le_of_eq h | Or.inr h => Nat.le_of_lt h, Nat.eq_or_lt_of_le⟩

private theorem oring_max_eq_right {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V} (h : a = b ∨ a < b) :
    max a b = b := max_eq_right (le_iff_eq_or_lt.mpr h)
private theorem oring_max_eq_left {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V} (h : b = a ∨ b < a) :
    max a b = a := max_eq_left (le_iff_eq_or_lt.mpr h)
private theorem oring_sup_eq_right {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V} (h : a = b ∨ a < b) :
    a ⊔ b = b := sup_of_le_right (le_iff_eq_or_lt.mpr h)
private theorem oring_sup_eq_left {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {a b : V} (h : b = a ∨ b < a) :
    a ⊔ b = a := sup_of_le_left (le_iff_eq_or_lt.mpr h)

private theorem succ_eq_of_unpair {m t r : Nat} (ht : m.unpair.1 = t) (hr : m.unpair.2 = r) :
    m + 1 = Nat.pair t r + 1 :=
  congrArg (· + 1) (by rw [← ht, ← hr, Nat.pair_unpair])

def strongRec1AST (step : PrimrecAST) : PrimrecAST :=
  .comp (strongRecAST (.comp step .right)) (.pair .zero idAST)

theorem evalAST_strongRec1AST (step : PrimrecAST) (n : Nat) :
    evalAST (strongRec1AST step) n =
      evalAST step (Nat.pair n (listCode ((List.range n).map (evalAST (strongRec1AST step))))) := by
  conv_lhs => unfold strongRec1AST
  simp only [evalAST_comp, evalAST_pair, evalAST_zero, evalAST_idAST]
  rw [evalAST_strongRecAST]; simp only [evalAST_comp, evalAST_right, Nat.unpair_pair]
  congr 3; apply List.map_congr_left; intro j _; simp [strongRec1AST]
attribute [irreducible] strongRec1AST

private theorem eval_rec1 {f step : PrimrecAST} (hf : f = strongRec1AST step) (n : Nat) :
    evalAST f n = evalAST step (Nat.pair n (listCode ((List.range n).map (evalAST f)))) := by
  subst hf; exact evalAST_strongRec1AST step n

private theorem eval_rec2 {f step : PrimrecAST} (hf : f = strongRecAST step) (ctx n : Nat) :
    evalAST f (Nat.pair ctx n) =
      evalAST step (Nat.pair ctx (Nat.pair n (listCode ((List.range n).map (fun j => evalAST f (Nat.pair ctx j)))))) := by
  subst hf; exact evalAST_strongRecAST step ctx n

private theorem hist_getD {f : Nat → Nat} {n j : Nat} (hj : j < n) :
    (Nat.natToList (listCode ((List.range n).map f))).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

@[simp] theorem nat_adjoin_eq (x v : Nat) : (x ∷ v : Nat) = Nat.pair x v + 1 := by
  simp [adjoin_def, nat_pair_eq]

@[simp] theorem nat_fstIdx_eq (e : Nat) : (fstIdx e : Nat) = (Nat.natToList e).headD 0 := by
  cases e with
  | zero => simp [fstIdx, PNP.ArithmeticCoding.pi_one_nat, Nat.natToList]
  | succ m =>
    conv_lhs => rw [succ_eq_adjoin (m : Nat), fstIdx_adjoin]
    simp [PNP.ArithmeticCoding.pi_one_nat, Nat.natToList]

@[simp] theorem nat_sndIdx_eq (e : Nat) : (sndIdx e : Nat) = listCode (Nat.natToList e).tail := by
  cases e with
  | zero => simp [sndIdx, PNP.ArithmeticCoding.pi_two_nat, Nat.natToList, listCode]
  | succ m =>
    conv_lhs => rw [succ_eq_adjoin (m : Nat), sndIdx_adjoin]
    simp [PNP.ArithmeticCoding.pi_two_nat, Nat.natToList]

@[simp] theorem nat_nth_eq (v i : Nat) : (v.[i] : Nat) = (Nat.natToList v).getD i 0 := by
  induction i generalizing v with
  | zero => rw [nth_zero, nat_fstIdx_eq]; cases Nat.natToList v <;> rfl
  | succ i ih =>
    rw [show (i + 1 : Nat) = (i : Nat) + 1 from rfl, nth_succ, ih, nat_sndIdx_eq, natToList_listCode]
    cases Nat.natToList v <;> simp

@[simp] theorem nat_len_eq (v : Nat) : (len v : Nat) = (Nat.natToList v).length := by
  induction v using Nat.strong_induction_on with
  | h v ih => cases v with
    | zero => simp [Nat.natToList]
    | succ m =>
      conv_lhs => rw [succ_eq_adjoin (m : Nat), len_adjoin]
      rw [PNP.ArithmeticCoding.pi_two_nat, ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m))]
      simp [Nat.natToList]

@[simp] theorem nat_listMax_eq (v : Nat) : (listMax v : Nat) = (Nat.natToList v).foldr max 0 := by
  induction v using Nat.strong_induction_on with
  | h v ih => cases v with
    | zero => simp [Nat.natToList]
    | succ m =>
      conv_lhs => rw [succ_eq_adjoin (m : Nat), listMax_adjoin]
      rw [PNP.ArithmeticCoding.pi_one_nat, PNP.ArithmeticCoding.pi_two_nat,
        ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m))]
      simp only [Nat.natToList, List.foldr_cons]
      rcases le_total m.unpair.1 ((Nat.natToList m.unpair.2).foldr max 0) with h | h
      · rw [oring_max_eq_right (V := Nat) (by omega), Nat.max_eq_right h]
      · rw [oring_max_eq_left (V := Nat) (by omega), Nat.max_eq_left h]

@[simp] theorem nat_concat_eq (v z : Nat) : (concat v z : Nat) = listCode (Nat.natToList v ++ [z]) := by
  induction v using Nat.strong_induction_on with
  | h v ih => cases v with
    | zero => simp [Nat.natToList, listCode]
    | succ m =>
      conv_lhs => rw [succ_eq_adjoin (m : Nat), concat_adjoin]
      rw [PNP.ArithmeticCoding.pi_one_nat, PNP.ArithmeticCoding.pi_two_nat,
        ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m))]
      simp [Nat.natToList, listCode]

private theorem natToList_mem_lt {e x : Nat} (he : x ∈ Nat.natToList e) : x < e := by
  induction e using Nat.strong_induction_on with
  | h e ih => cases e with
    | zero => simp [Nat.natToList] at he
    | succ m =>
      simp only [Nat.natToList, List.mem_cons] at he
      rcases he with rfl | htl
      · exact Nat.lt_succ_of_le (Nat.unpair_left_le m)
      · exact Nat.lt_trans (ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m)) htl)
          (Nat.lt_succ_of_le (Nat.unpair_right_le m))

private theorem getD_lt_of_lt_len {v i : Nat} (hi : i < (Nat.natToList v).length) :
    (Nat.natToList v).getD i 0 < v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact natToList_mem_lt (List.getElem_mem hi)

open Classical in
private theorem vec_nat_eq (F : Nat → Nat) (FV : Nat → Nat → Nat)
    (hlen : ∀ {k v}, IsUTermVec (V := Nat) ℒₒᵣ k v → len (FV k v) = k)
    (hnth : ∀ {k v i}, IsUTermVec (V := Nat) ℒₒᵣ k v → i < k → (FV k v).[i] = F v.[i])
    (hnot : ∀ {k v}, ¬ IsUTermVec (V := Nat) ℒₒᵣ k v → FV k v = 0) (k v : Nat) :
    FV k v = if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map F) else 0 := by
  by_cases hv : IsUTermVec (V := Nat) ℒₒᵣ k v
  · simp only [hv, ↓reduceIte]
    apply nth_ext (by rw [hlen hv, nat_len_eq, natToList_listCode, List.length_map, ← nat_len_eq, ← hv.lh])
    intro i hi
    have hik : i < k := by rwa [hlen hv] at hi
    have hil : i < (Nat.natToList v).length := by rw [← nat_len_eq, ← hv.lh]; exact hik
    rw [hnth hv hik, nat_nth_eq, nat_nth_eq, natToList_listCode]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]
  · simp [hv, hnot hv]

/-! ### Syntax Constructors, HFS Operations, and Term/Formula Recognizers -/

def fstIdxAST : PrimrecAST := listHeadAST
def sndIdxAST : PrimrecAST := listTailAST
@[simp] theorem evalAST_fstIdxAST (e : Nat) : evalAST fstIdxAST e = (fstIdx e : Nat) := by simp [fstIdxAST]
@[simp] theorem evalAST_sndIdxAST (e : Nat) : evalAST sndIdxAST e = (sndIdx e : Nat) := by simp [sndIdxAST]
attribute [irreducible] fstIdxAST sndIdxAST

def listMaxAST : PrimrecAST := .comp (listFoldrAST (.comp maxAST .right)) (.pair .zero (.pair idAST .zero))
@[simp] theorem evalAST_listMaxAST (v : Nat) : evalAST listMaxAST v = listMax v := by
  simp [listMaxAST, nat_listMax_eq]
attribute [irreducible] listMaxAST

def hfsInsertAST : PrimrecAST :=
  iteAST (eq2AST (.comp bitTestAST (.pair .right .left)) (constAST 1))
    .right (.comp addAST (.pair .right (.comp pow2AST .left)))
@[simp] theorem evalAST_hfsInsertAST (x s : Nat) :
    evalAST hfsInsertAST (Nat.pair x s) = (insert x s : Nat) := by
  simp only [hfsInsertAST, evalAST_iteAST, evalAST_comp, evalAST_eqAST, evalAST_bitTestAST,
    evalAST_pair, evalAST_right, evalAST_left, evalAST_constAST, evalAST_addAST, evalAST_pow2AST,
    Nat.unpair_pair, Bootstrapping.nat_insert_eq, Nat.pow_eq]
  by_cases h : (s / 2 ^ x) % 2 = 1 <;> simp [h]

def hfsSubsetAST : PrimrecAST :=
  .comp (boundedAllAST (or2AST (eq2AST (.comp bitTestAST (.pair (.comp .left .left) .right)) .zero)
    (eq2AST (.comp bitTestAST (.pair (.comp .right .left) .right)) (constAST 1))))
    (.pair idAST .left)

open Classical in
@[simp] theorem evalAST_hfsSubsetAST (s1 s2 : Nat) :
    evalAST hfsSubsetAST (Nat.pair s1 s2) = (decide ((s1 : Nat) ⊆ (s2 : Nat))).toNat := by
  simp only [hfsSubsetAST, evalAST_comp, evalAST_pair, evalAST_idAST, evalAST_left, evalAST_boundedAllAST,
    evalAST_orBoolAST, evalAST_eqAST, evalAST_bitTestAST, evalAST_right, evalAST_zero, evalAST_constAST,
    Nat.unpair_pair, toNat_decide_bne_zero, ← Bool.decide_or, toNat_decide_ne_zero]
  exact decide_toNat_congr ⟨fun h x hx => (bitTest_eq_one_iff_mem s2 x).mp <|
      (h x (lt_of_mem hx)).resolve_left (by rw [(bitTest_eq_one_iff_mem s1 x).mpr hx]; decide),
    fun h i _ => by
      by_cases hm : (s1 / Nat.pow 2 i) % 2 = 1
      · exact Or.inr ((bitTest_eq_one_iff_mem s2 i).mpr (h ((bitTest_eq_one_iff_mem s1 i).mp hm)))
      · exact Or.inl (by omega)⟩
attribute [irreducible] hfsInsertAST hfsSubsetAST

def qqBvarAST : PrimrecAST := .comp .succ (.pair .zero idAST)
def qqFvarAST : PrimrecAST := .comp .succ (.pair (constAST 1) idAST)
def qqFuncAST : PrimrecAST := .comp .succ (.pair (constAST 2) idAST)
def qqRelAST : PrimrecAST := .comp .succ (.pair .zero idAST)
def qqNRelAST : PrimrecAST := .comp .succ (.pair (constAST 1) idAST)
def qqVerumAST : PrimrecAST := constAST (Nat.pair 2 0 + 1)
def qqFalsumAST : PrimrecAST := constAST (Nat.pair 3 0 + 1)
def qqAndAST : PrimrecAST := .comp .succ (.pair (constAST 4) idAST)
def qqOrAST : PrimrecAST := .comp .succ (.pair (constAST 5) idAST)
def qqAllAST : PrimrecAST := .comp .succ (.pair (constAST 6) idAST)
def qqExsAST : PrimrecAST := .comp .succ (.pair (constAST 7) idAST)

@[simp] theorem evalAST_qqBvarAST (z : Nat) : evalAST qqBvarAST z = (^#z : Nat) := by simp [qqBvarAST, qqBvar, nat_pair_eq]
@[simp] theorem evalAST_qqFvarAST (x : Nat) : evalAST qqFvarAST x = (^&x : Nat) := by simp [qqFvarAST, qqFvar, nat_pair_eq]
@[simp] theorem evalAST_qqFuncAST (k f v : Nat) :
    evalAST qqFuncAST (Nat.pair k (Nat.pair f v)) = (^func k f v : Nat) := by simp [qqFuncAST, qqFunc, nat_pair_eq]
@[simp] theorem evalAST_qqRelAST (k r v : Nat) :
    evalAST qqRelAST (Nat.pair k (Nat.pair r v)) = (^rel k r v : Nat) := by simp [qqRelAST, qqRel, nat_pair_eq]
@[simp] theorem evalAST_qqNRelAST (k r v : Nat) :
    evalAST qqNRelAST (Nat.pair k (Nat.pair r v)) = (^nrel k r v : Nat) := by simp [qqNRelAST, qqNRel, nat_pair_eq]
@[simp] theorem evalAST_qqVerumAST (n : Nat) : evalAST qqVerumAST n = (^⊤ : Nat) := by simp [qqVerumAST, qqVerum, nat_pair_eq]
@[simp] theorem evalAST_qqFalsumAST (n : Nat) : evalAST qqFalsumAST n = (^⊥ : Nat) := by simp [qqFalsumAST, qqFalsum, nat_pair_eq]
@[simp] theorem evalAST_qqAndAST (p q : Nat) : evalAST qqAndAST (Nat.pair p q) = (p ^⋏ q : Nat) := by simp [qqAndAST, qqAnd, nat_pair_eq]
@[simp] theorem evalAST_qqOrAST (p q : Nat) : evalAST qqOrAST (Nat.pair p q) = (p ^⋎ q : Nat) := by simp [qqOrAST, qqOr, nat_pair_eq]
@[simp] theorem evalAST_qqAllAST (p : Nat) : evalAST qqAllAST p = (^∀ p : Nat) := by simp [qqAllAST, qqAll, nat_pair_eq]
@[simp] theorem evalAST_qqExsAST (p : Nat) : evalAST qqExsAST p = (^∃ p : Nat) := by simp [qqExsAST, qqExs, nat_pair_eq]
attribute [irreducible] qqBvarAST qqFvarAST qqFuncAST qqRelAST qqNRelAST qqVerumAST qqFalsumAST qqAndAST qqOrAST qqAllAST qqExsAST

def qqAllsAST : PrimrecAST := .prec idAST (.comp qqAllAST (.comp .right .right))
@[simp] theorem evalAST_qqAllsAST (p k : Nat) : evalAST qqAllsAST (Nat.pair p k) = (qqAlls p k : Nat) := by
  induction k with
  | zero => simp [qqAllsAST]
  | succ k ih =>
    rw [qqAllsAST, evalAST_prec_succ]; simp only [evalAST_comp, evalAST_qqAllAST, evalAST_right, Nat.unpair_pair]
    change (^∀ (evalAST qqAllsAST (Nat.pair p k)) : Nat) = _; rw [ih]; simp [qqAlls_succ]

def fvarVecAST : PrimrecAST := .comp (listBuildAST (.comp qqFvarAST .right)) (.pair .zero idAST)
@[simp] theorem evalAST_fvarVecAST (m : Nat) : evalAST fvarVecAST m = (fvarVec m : Nat) := by
  simp only [fvarVecAST, evalAST_comp, evalAST_pair, evalAST_zero, evalAST_idAST, evalAST_listBuildAST,
    evalAST_qqFvarAST, evalAST_right, Nat.unpair_pair]
  induction m with
  | zero => simp [listCode]
  | succ k ih =>
    rw [show (k + 1 : Nat) = (k : Nat) + 1 from rfl, fvarVec_succ, nat_concat_eq, ← ih,
      natToList_listCode, List.range_succ, List.map_append, List.map_singleton]
attribute [irreducible] qqAllsAST fvarVecAST

def isLORFuncAST : PrimrecAST :=
  and2AST (or2AST (eq2AST .left .zero) (eq2AST .left (constAST 2))) (lt2AST .right (constAST 2))

open Classical in
@[simp] theorem evalAST_isLORFuncAST (k f : Nat) :
    evalAST isLORFuncAST (Nat.pair k f) = (decide ((ℒₒᵣ).IsFunc (k : Nat) (f : Nat))).toNat := by
  simp only [isLORFuncAST, evalAST_comp, evalAST_andBoolAST, evalAST_orBoolAST, evalAST_eqAST, evalAST_ltAST,
    evalAST_pair, evalAST_left, evalAST_right, evalAST_zero, evalAST_constAST, Nat.unpair_pair, isFunc_iff_LOR]
  rw [show (⌜(Language.Zero.zero : (ℒₒᵣ).Func 0)⌝ : Nat) = 0 from rfl,
      show (⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝ : Nat) = 1 from rfl,
      show (⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝ : Nat) = 0 from rfl,
      show (⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ : Nat) = 1 from rfl]
  rcases k with _ | _ | _ | k <;> rcases f with _ | _ | f <;> simp

def isLORRelAST : PrimrecAST := and2AST (eq2AST .left (constAST 2)) (lt2AST .right (constAST 2))

open Classical in
@[simp] theorem evalAST_isLORRelAST (k r : Nat) :
    evalAST isLORRelAST (Nat.pair k r) = (decide ((ℒₒᵣ).IsRel (k : Nat) (r : Nat))).toNat := by
  simp only [isLORRelAST, evalAST_comp, evalAST_andBoolAST, evalAST_eqAST, evalAST_ltAST,
    evalAST_pair, evalAST_left, evalAST_right, evalAST_constAST, Nat.unpair_pair, isRel_iff_LOR]
  rw [show (⌜(Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝ : Nat) = 0 from rfl,
      show (⌜(Language.LT.lt : (ℒₒᵣ).Rel 2)⌝ : Nat) = 1 from rfl]
  rcases k with _ | _ | _ | k <;> rcases r with _ | _ | r <;> simp
attribute [irreducible] isLORFuncAST isLORRelAST

/-! ### Parameterized Term Recognizers and Term Recursion (`O(1)` Kernel Unfolding) -/

def mkIsUTermAST (fnChk : PrimrecAST) : PrimrecAST :=
  let t := PrimrecAST.left; let hist := PrimrecAST.right
  let u := PrimrecAST.comp predAST t; let tag := PrimrecAST.comp .left u; let rest := PrimrecAST.comp .right u
  let k := PrimrecAST.comp .left rest; let fv := PrimrecAST.comp .right rest
  let f := PrimrecAST.comp .left fv; let v := PrimrecAST.comp .right fv
  let allRec := PrimrecAST.comp (boundedAllAST (.comp listGetD0AST (.pair (.comp .left .left)
    (.comp listGetD0AST (.pair (.comp .right .left) .right))))) (.pair (.pair hist v) k)
  strongRec1AST (iteAST t (dispatchTagAST tag
    [ constAST 1, constAST 1,
      and2AST (.comp fnChk (.pair k f)) (and2AST (eq2AST k (.comp listLenAST v)) allRec) ]) .zero)

open Classical in
theorem evalAST_mkIsUTermAST (fnChk : PrimrecAST)
    (hfn : ∀ k f, evalAST fnChk (Nat.pair k f) = (decide ((ℒₒᵣ).IsFunc (k : Nat) (f : Nat))).toNat) (t : Nat) :
    evalAST (mkIsUTermAST fnChk) t = (decide (IsUTerm (V := Nat) ℒₒᵣ t)).toNat := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [eval_rec1 (f := mkIsUTermAST fnChk) rfl, evalAST_iteAST]
    cases t with
    | zero =>
      simp only [evalAST_left, Nat.unpair_pair, ↓reduceIte, evalAST_zero]
      exact zero_eq_decide_toNat (by rw [IsUTerm.case_iff]; simp [qqBvar, qqFvar, qqFunc])
    | succ m =>
      simp only [evalAST_left, Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, evalAST_dispatchTagAST,
        evalAST_comp, evalAST_predAST, Nat.add_sub_cancel]
      rcases htag : m.unpair.1 with _ | _ | _ | tag
      · have hm : m + 1 = (^#(m.unpair.2 : Nat) : Nat) := by
          rw [qqBvar, nat_pair_eq]; exact succ_eq_of_unpair (by omega) rfl
        rw [hm]; simp
      · have hm : m + 1 = (^&(m.unpair.2 : Nat) : Nat) := by
          rw [qqFvar, nat_pair_eq]; exact succ_eq_of_unpair (by omega) rfl
        rw [hm]; simp
      · let k := m.unpair.2.unpair.1; let f := m.unpair.2.unpair.2.unpair.1; let v := m.unpair.2.unpair.2.unpair.2
        have hm : m + 1 = (^func k f v : Nat) := by
          rw [qqFunc, nat_pair_eq, nat_pair_eq, nat_pair_eq]
          exact succ_eq_of_unpair (by omega) (by simp [k, f, v])
        have hvlt : v < m + 1 := by
          have := Nat.unpair_right_le m.unpair.2.unpair.2
          have := Nat.unpair_right_le m.unpair.2; have := Nat.unpair_right_le m; omega
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
          hfn, evalAST_eqAST, evalAST_listLenAST, evalAST_boundedAllAST, evalAST_listGetD0AST,
          evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST, Nat.unpair_pair, Nat.add_sub_cancel,
          toNat_and_eq]
        rw [hm, IsUTerm.func_iff]; apply decide_toNat_congr
        simp only [IsUTermVec, nat_len_eq, nat_nth_eq]
        refine ⟨fun ⟨hkf, hkl, hall⟩ => ⟨hkf, hkl, fun i hi => ?_⟩,
          fun ⟨hkf, hkl, hall⟩ => ⟨hkf, hkl, fun i hi => ?_⟩⟩
        · have hilt : (Nat.natToList v).getD i 0 < m + 1 := Nat.lt_trans (getD_lt_of_lt_len (hkl ▸ hi)) hvlt
          have hi' := hall i hi; rwa [hist_getD (hm ▸ hilt), ih _ hilt, toNat_ne_zero_iff] at hi'
        · have hilt : (Nat.natToList v).getD i 0 < m + 1 := Nat.lt_trans (getD_lt_of_lt_len (hkl ▸ hi)) hvlt
          rw [hist_getD (hm ▸ hilt), ih _ hilt, toNat_ne_zero_iff]; exact hall i hi
      · simp only [List.getElem?_cons_succ, List.getElem?_nil]
        exact zero_eq_decide_toNat (by
          rw [IsUTerm.case_iff]; rintro (⟨z, h⟩ | ⟨x, h⟩ | ⟨k, f, v, _, _, h⟩) <;>
            (have h1 := congrArg (fun n => (n - 1).unpair.1) h; simp [qqBvar, qqFvar, qqFunc, nat_pair_eq, htag] at h1))

def isUTermAST : PrimrecAST := mkIsUTermAST isLORFuncAST
open Classical in
@[simp] theorem evalAST_isUTermAST (t : Nat) :
    evalAST isUTermAST t = (decide (IsUTerm (V := Nat) ℒₒᵣ t)).toNat :=
  evalAST_mkIsUTermAST isLORFuncAST evalAST_isLORFuncAST t
attribute [irreducible] mkIsUTermAST isUTermAST

def mkIsUTermVecAST (uAST : PrimrecAST) : PrimrecAST :=
  and2AST (eq2AST .left (.comp listLenAST .right))
    (.comp (boundedAllAST (.comp uAST (.comp listGetD0AST (.pair .left .right)))) (.pair .right .left))

open Classical in
theorem evalAST_mkIsUTermVecAST (uAST : PrimrecAST)
    (hu : ∀ t, evalAST uAST t = (decide (IsUTerm (V := Nat) ℒₒᵣ t)).toNat) (k v : Nat) :
    evalAST (mkIsUTermVecAST uAST) (Nat.pair k v) = (decide (IsUTermVec (V := Nat) ℒₒᵣ k v)).toNat := by
  simp only [mkIsUTermVecAST, evalAST_comp, evalAST_andBoolAST, evalAST_eqAST, evalAST_listLenAST,
    evalAST_boundedAllAST, hu, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right,
    Nat.unpair_pair, toNat_and_eq, toNat_ne_zero_iff]
  exact decide_toNat_congr (by simp [IsUTermVec])

def isUTermVecAST : PrimrecAST := mkIsUTermVecAST isUTermAST
open Classical in
@[simp] theorem evalAST_isUTermVecAST (k v : Nat) :
    evalAST isUTermVecAST (Nat.pair k v) = (decide (IsUTermVec (V := Nat) ℒₒᵣ k v)).toNat :=
  evalAST_mkIsUTermVecAST isUTermAST evalAST_isUTermAST k v
attribute [irreducible] mkIsUTermVecAST isUTermVecAST

def termRecAST (uAST bvarC fvarC funcC : PrimrecAST) : PrimrecAST :=
  let ctx := PrimrecAST.left; let th := PrimrecAST.right
  let t := PrimrecAST.comp .left th; let hist := PrimrecAST.comp .right th
  let u := PrimrecAST.comp predAST t; let tag := PrimrecAST.comp .left u; let rest := PrimrecAST.comp .right u
  let k := PrimrecAST.comp .left rest; let fv := PrimrecAST.comp .right rest
  let mapped := PrimrecAST.comp (listMapAST (.comp listGetD0AST (.pair .left .right))) (.pair hist (.comp .right fv))
  strongRecAST (iteAST (.comp uAST t) (dispatchTagAST tag
    [ .comp bvarC (.pair ctx rest), .comp fvarC (.pair ctx rest),
      .comp funcC (.pair ctx (.pair k (.pair (.comp .left fv) mapped))) ]) .zero)

open Classical in
theorem evalAST_termRecAST (F : Nat → Nat → Nat) (uAST bvarC fvarC funcC : PrimrecAST)
    (hu : ∀ t, evalAST uAST t = (decide (IsUTerm (V := Nat) ℒₒᵣ t)).toNat) (ctx : Nat)
    (hnot : ∀ t : Nat, ¬ IsUTerm (V := Nat) ℒₒᵣ t → F ctx t = 0)
    (hb : ∀ z : Nat, evalAST bvarC (Nat.pair ctx z) = F ctx (^#z))
    (hf : ∀ x : Nat, evalAST fvarC (Nat.pair ctx x) = F ctx (^&x))
    (hfn : ∀ k f v : Nat, (ℒₒᵣ).IsFunc k f → IsUTermVec (V := Nat) ℒₒᵣ k v →
      evalAST funcC (Nat.pair ctx (Nat.pair k (Nat.pair f (listCode ((Nat.natToList v).map (F ctx)))))) =
        F ctx (^func k f v))
    (t : Nat) :
    evalAST (termRecAST uAST bvarC fvarC funcC) (Nat.pair ctx t) = F ctx t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [eval_rec2 (f := termRecAST uAST bvarC fvarC funcC) rfl, evalAST_iteAST]
    by_cases ht : IsUTerm (V := Nat) ℒₒᵣ t
    · simp only [evalAST_comp, hu, evalAST_left, evalAST_right, Nat.unpair_pair,
        ht, decide_true, Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte, evalAST_dispatchTagAST, evalAST_predAST]
      rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hkf, hv, rfl⟩
      · rw [show ((^#z : Nat) - 1) = Nat.pair 0 z by simp [qqBvar, nat_pair_eq]]
        simp only [Nat.unpair_pair, List.getElem?_cons_zero, evalAST_comp, evalAST_pair, evalAST_left, evalAST_right,
          evalAST_predAST, show ((^#z : Nat) - 1) = Nat.pair 0 z by simp [qqBvar, nat_pair_eq], hb]
      · rw [show ((^&x : Nat) - 1) = Nat.pair 1 x by simp [qqFvar, nat_pair_eq]]
        simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_pair,
          evalAST_left, evalAST_right, evalAST_predAST, show ((^&x : Nat) - 1) = Nat.pair 1 x by simp [qqFvar, nat_pair_eq], hf]
      · have hq : ((^func k f v : Nat) - 1) = Nat.pair 2 (Nat.pair k (Nat.pair f v)) := by simp [qqFunc, nat_pair_eq]
        have hmap : (Nat.natToList v).map (fun x =>
            (Nat.natToList (listCode ((List.range (^func k f v : Nat)).map
              (fun j => evalAST (termRecAST uAST bvarC fvarC funcC) (Nat.pair ctx j))))).getD x 0) =
            (Nat.natToList v).map (F ctx) :=
          List.map_congr_left fun x hx => by
            have hlt : x < (^func k f v : Nat) := Nat.lt_trans (natToList_mem_lt hx) (terms_lt_qqFunc k f v)
            rw [hist_getD (f := fun j => evalAST (termRecAST uAST bvarC fvarC funcC) (Nat.pair ctx j)) hlt, ih x hlt]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp,
          evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST, evalAST_listMapAST, evalAST_listGetD0AST,
          hq, hmap]
        exact hfn k f v hkf hv
    · simp only [evalAST_comp, hu, evalAST_left, evalAST_right, Nat.unpair_pair,
        ht, decide_false, Bool.toNat_false, ↓reduceIte, evalAST_zero]
      exact (hnot t ht).symm

def termRec0AST (uAST bvarC fvarC funcC : PrimrecAST) : PrimrecAST :=
  .comp (termRecAST uAST bvarC fvarC funcC) (.pair .zero idAST)

open Classical in
theorem evalAST_termRec0AST (F : Nat → Nat) (uAST bvarC fvarC funcC : PrimrecAST)
    (hu : ∀ t, evalAST uAST t = (decide (IsUTerm (V := Nat) ℒₒᵣ t)).toNat)
    (hnot : ∀ t, ¬ IsUTerm (V := Nat) ℒₒᵣ t → F t = 0)
    (hb : ∀ z, evalAST bvarC (Nat.pair 0 z) = F (^#z))
    (hf : ∀ x, evalAST fvarC (Nat.pair 0 x) = F (^&x))
    (hfn : ∀ k f v, (ℒₒᵣ).IsFunc k f → IsUTermVec (V := Nat) ℒₒᵣ k v →
      evalAST funcC (Nat.pair 0 (Nat.pair k (Nat.pair f (listCode ((Nat.natToList v).map F))))) = F (^func k f v))
    (t : Nat) :
    evalAST (termRec0AST uAST bvarC fvarC funcC) t = F t := by
  simp only [termRec0AST, evalAST_comp, evalAST_pair, evalAST_zero, evalAST_idAST]
  exact evalAST_termRecAST (fun _ => F) uAST bvarC fvarC funcC hu 0 hnot hb hf hfn t
attribute [irreducible] termRecAST termRec0AST

def mapUTermVec1AST (utv fAST : PrimrecAST) : PrimrecAST :=
  iteAST utv (.comp (listMapAST (.comp fAST .right)) (.pair .zero .right)) .zero

open Classical in
theorem evalAST_mapUTermVec1AST (F : Nat → Nat) (FV : Nat → Nat → Nat) (utv fAST : PrimrecAST)
    (hutv : ∀ k v, evalAST utv (Nat.pair k v) = (decide (IsUTermVec (V := Nat) ℒₒᵣ k v)).toNat)
    (hf : ∀ t, evalAST fAST t = F t)
    (hvec : ∀ k v, FV k v = if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map F) else 0)
    (k v : Nat) :
    evalAST (mapUTermVec1AST utv fAST) (Nat.pair k v) = FV k v := by
  rw [mapUTermVec1AST, evalAST_iteAST, hutv, hvec]
  by_cases hv : IsUTermVec (V := Nat) ℒₒᵣ k v <;> simp [hv, hf]

def mapUTermVec2AST (utv fAST : PrimrecAST) : PrimrecAST :=
  iteAST (.comp utv (.pair .left (.comp .right .right)))
    (.comp (listMapAST fAST) (.pair (.comp .left .right) (.comp .right .right))) .zero

open Classical in
theorem evalAST_mapUTermVec2AST (F : Nat → Nat → Nat) (FV : Nat → Nat → Nat → Nat) (utv fAST : PrimrecAST)
    (hutv : ∀ k v, evalAST utv (Nat.pair k v) = (decide (IsUTermVec (V := Nat) ℒₒᵣ k v)).toNat)
    (hf : ∀ w t, evalAST fAST (Nat.pair w t) = F w t)
    (hvec : ∀ k w v, FV k w v = if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map (F w)) else 0)
    (k w v : Nat) :
    evalAST (mapUTermVec2AST utv fAST) (Nat.pair k (Nat.pair w v)) = FV k w v := by
  rw [mapUTermVec2AST, evalAST_iteAST]; simp only [evalAST_comp, evalAST_pair, evalAST_left, evalAST_right,
    Nat.unpair_pair, hutv, hvec]
  by_cases hv : IsUTermVec (V := Nat) ℒₒᵣ k v <;> simp [hv, hf]
attribute [irreducible] mapUTermVec1AST mapUTermVec2AST

open Classical in
private theorem termBVVec_nat_eq (k v : Nat) :
    (termBVVec ℒₒᵣ k v : Nat) =
      if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map (termBV (V := Nat) ℒₒᵣ)) else 0 :=
  vec_nat_eq (termBV (V := Nat) ℒₒᵣ) (termBVVec (V := Nat) ℒₒᵣ) len_termBVVec (fun hv hi => nth_termBVVec hv hi)
    (fun h => IsUTerm.BV.construction.resultVec_of_not ℒₒᵣ ![] h) k v

def termBVAST : PrimrecAST :=
  termRec0AST isUTermAST (.comp .succ .right) .zero (.comp listMaxAST (.comp .right (.comp .right .right)))
open Classical in
@[simp] theorem evalAST_termBVAST (t : Nat) : evalAST termBVAST t = (termBV ℒₒᵣ t : Nat) :=
  evalAST_termRec0AST (termBV (V := Nat) ℒₒᵣ) isUTermAST _ _ _ evalAST_isUTermAST
    (fun _ h => IsUTerm.BV.construction.result_prop_not ℒₒᵣ ![] h)
    (fun _ => by simp) (fun _ => by simp)
    (fun k f v hkf hv => by
      simp only [evalAST_comp, evalAST_listMaxAST, evalAST_right, Nat.unpair_pair, termBV_func hkf hv]
      congr 1; simpa [hv] using (termBVVec_nat_eq k v).symm) t

def termBVVecAST : PrimrecAST := mapUTermVec1AST isUTermVecAST termBVAST
open Classical in
@[simp] theorem evalAST_termBVVecAST (k v : Nat) :
    evalAST termBVVecAST (Nat.pair k v) = (termBVVec ℒₒᵣ k v : Nat) :=
  evalAST_mapUTermVec1AST _ _ isUTermVecAST termBVAST evalAST_isUTermVecAST evalAST_termBVAST termBVVec_nat_eq k v

def mkIsSemitermAST (uAST bvT : PrimrecAST) : PrimrecAST :=
  and2AST (.comp uAST .right) (le2AST (.comp bvT .right) .left)
open Classical in
theorem evalAST_mkIsSemitermAST (uAST bvT : PrimrecAST)
    (hu : ∀ t, evalAST uAST t = (decide (IsUTerm (V := Nat) ℒₒᵣ t)).toNat)
    (hbv : ∀ t, evalAST bvT t = (termBV ℒₒᵣ t : Nat)) (n t : Nat) :
    evalAST (mkIsSemitermAST uAST bvT) (Nat.pair n t) = (decide (IsSemiterm (V := Nat) ℒₒᵣ n t)).toNat := by
  simp only [mkIsSemitermAST, evalAST_comp, evalAST_andBoolAST, hu, evalAST_leAST, hbv,
    evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair, toNat_and_eq]
  exact decide_toNat_congr (by simp [IsSemiterm.def, foundation_le_iff_nat_le])

def isSemitermAST : PrimrecAST := mkIsSemitermAST isUTermAST termBVAST
open Classical in
@[simp] theorem evalAST_isSemitermAST (n t : Nat) :
    evalAST isSemitermAST (Nat.pair n t) = (decide (IsSemiterm (V := Nat) ℒₒᵣ n t)).toNat :=
  evalAST_mkIsSemitermAST isUTermAST termBVAST evalAST_isUTermAST evalAST_termBVAST n t

open Classical in
private theorem termShiftVec_nat_eq (k v : Nat) :
    (termShiftVec ℒₒᵣ k v : Nat) =
      if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map (termShift (V := Nat) ℒₒᵣ)) else 0 :=
  vec_nat_eq (termShift (V := Nat) ℒₒᵣ) (termShiftVec (V := Nat) ℒₒᵣ) len_termShiftVec (fun hv hi => nth_termShiftVec hv hi)
    (fun h => TermShift.construction.resultVec_of_not ℒₒᵣ ![] h) k v

def termShiftAST : PrimrecAST :=
  termRec0AST isUTermAST (.comp qqBvarAST .right) (.comp qqFvarAST (.comp .succ .right)) (.comp qqFuncAST .right)
open Classical in
@[simp] theorem evalAST_termShiftAST (t : Nat) : evalAST termShiftAST t = (termShift ℒₒᵣ t : Nat) :=
  evalAST_termRec0AST (termShift (V := Nat) ℒₒᵣ) isUTermAST _ _ _ evalAST_isUTermAST
    (fun _ h => TermShift.construction.result_prop_not ℒₒᵣ ![] h)
    (fun _ => by simp) (fun _ => by simp)
    (fun k f v hkf hv => by
      simp only [evalAST_comp, evalAST_qqFuncAST, evalAST_right, Nat.unpair_pair, termShift_func hkf hv]
      congr 1; simpa [hv] using (termShiftVec_nat_eq k v).symm) t

def termShiftVecAST : PrimrecAST := mapUTermVec1AST isUTermVecAST termShiftAST
open Classical in
@[simp] theorem evalAST_termShiftVecAST (k v : Nat) :
    evalAST termShiftVecAST (Nat.pair k v) = (termShiftVec ℒₒᵣ k v : Nat) :=
  evalAST_mapUTermVec1AST _ _ isUTermVecAST termShiftAST evalAST_isUTermVecAST evalAST_termShiftAST termShiftVec_nat_eq k v

open Classical in
private theorem termBShiftVec_nat_eq (k v : Nat) :
    (termBShiftVec ℒₒᵣ k v : Nat) =
      if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map (termBShift (V := Nat) ℒₒᵣ)) else 0 :=
  vec_nat_eq (termBShift (V := Nat) ℒₒᵣ) (termBShiftVec (V := Nat) ℒₒᵣ) len_termBShiftVec (fun hv hi => nth_termBShiftVec hv hi)
    (fun h => TermBShift.construction.resultVec_of_not ℒₒᵣ ![] h) k v

def termBShiftAST : PrimrecAST :=
  termRec0AST isUTermAST (.comp qqBvarAST (.comp .succ .right)) (.comp qqFvarAST .right) (.comp qqFuncAST .right)
open Classical in
@[simp] theorem evalAST_termBShiftAST (t : Nat) : evalAST termBShiftAST t = (termBShift ℒₒᵣ t : Nat) :=
  evalAST_termRec0AST (termBShift (V := Nat) ℒₒᵣ) isUTermAST _ _ _ evalAST_isUTermAST
    (fun _ h => TermBShift.construction.result_prop_not ℒₒᵣ ![] h)
    (fun _ => by simp) (fun _ => by simp)
    (fun k f v hkf hv => by
      simp only [evalAST_comp, evalAST_qqFuncAST, evalAST_right, Nat.unpair_pair, termBShift_func hkf hv]
      congr 1; simpa [hv] using (termBShiftVec_nat_eq k v).symm) t

def termBShiftVecAST : PrimrecAST := mapUTermVec1AST isUTermVecAST termBShiftAST
open Classical in
@[simp] theorem evalAST_termBShiftVecAST (k v : Nat) :
    evalAST termBShiftVecAST (Nat.pair k v) = (termBShiftVec ℒₒᵣ k v : Nat) :=
  evalAST_mapUTermVec1AST _ _ isUTermVecAST termBShiftAST evalAST_isUTermVecAST evalAST_termBShiftAST termBShiftVec_nat_eq k v

def mkQVecAST (bvarC bshV : PrimrecAST) : PrimrecAST :=
  .comp listConsAST (.pair (.comp bvarC .zero) (.comp bshV (.pair listLenAST idAST)))
theorem evalAST_mkQVecAST (bvarC bshV : PrimrecAST)
    (hb : ∀ z, evalAST bvarC z = (^#z : Nat))
    (hbs : ∀ k v, evalAST bshV (Nat.pair k v) = (termBShiftVec ℒₒᵣ k v : Nat)) (w : Nat) :
    evalAST (mkQVecAST bvarC bshV) w = (qVec ℒₒᵣ w : Nat) := by
  simp [mkQVecAST, hb, hbs, qVec]

def qVecAST : PrimrecAST := mkQVecAST qqBvarAST termBShiftVecAST
@[simp] theorem evalAST_qVecAST (w : Nat) : evalAST qVecAST w = (qVec ℒₒᵣ w : Nat) :=
  evalAST_mkQVecAST qqBvarAST termBShiftVecAST evalAST_qqBvarAST evalAST_termBShiftVecAST w

open Classical in
private theorem termSubstVec_nat_eq (k w v : Nat) :
    (termSubstVec ℒₒᵣ k w v : Nat) =
      if IsUTermVec (V := Nat) ℒₒᵣ k v then listCode ((Nat.natToList v).map (termSubst (V := Nat) ℒₒᵣ w)) else 0 :=
  vec_nat_eq (termSubst (V := Nat) ℒₒᵣ w) (fun k' v' => termSubstVec (V := Nat) ℒₒᵣ k' w v')
    len_termSubstVec (fun hv hi => nth_termSubstVec hv hi) (fun h => TermSubst.construction.resultVec_of_not ℒₒᵣ ![w] h) k v

def termSubstAST : PrimrecAST := termRecAST isUTermAST listGetD0AST (.comp qqFvarAST .right) (.comp qqFuncAST .right)
open Classical in
@[simp] theorem evalAST_termSubstAST (w t : Nat) :
    evalAST termSubstAST (Nat.pair w t) = (termSubst ℒₒᵣ w t : Nat) :=
  evalAST_termRecAST (termSubst (V := Nat) ℒₒᵣ) isUTermAST _ _ _ evalAST_isUTermAST w
    (fun _ h => TermSubst.construction.result_prop_not ℒₒᵣ ![w] h)
    (fun _ => by simp) (fun _ => by simp)
    (fun k f v hkf hv => by
      simp only [evalAST_comp, evalAST_qqFuncAST, evalAST_right, Nat.unpair_pair, termSubst_func hkf hv]
      congr 1; simpa [hv] using (termSubstVec_nat_eq k w v).symm) t

def termSubstVecAST : PrimrecAST := mapUTermVec2AST isUTermVecAST termSubstAST
open Classical in
@[simp] theorem evalAST_termSubstVecAST (k w v : Nat) :
    evalAST termSubstVecAST (Nat.pair k (Nat.pair w v)) = (termSubstVec ℒₒᵣ k w v : Nat) :=
  evalAST_mapUTermVec2AST _ _ isUTermVecAST termSubstAST evalAST_isUTermVecAST evalAST_termSubstAST termSubstVec_nat_eq k w v
attribute [irreducible] mkIsSemitermAST mkQVecAST termBVAST termBVVecAST isSemitermAST
  termShiftAST termShiftVecAST termBShiftAST termBShiftVecAST qVecAST termSubstAST termSubstVecAST

/-! ### Parameterized Formula Recognizers and Formula Transformations (`O(1)` Kernel Unfolding) -/

def mkIsUFormulaAST (relChk utv : PrimrecAST) : PrimrecAST :=
  let p := PrimrecAST.left; let hist := PrimrecAST.right
  let u := PrimrecAST.comp predAST p; let tag := PrimrecAST.comp .left u; let rest := PrimrecAST.comp .right u
  let k := PrimrecAST.comp .left rest; let rv := PrimrecAST.comp .right rest
  let rChk := and2AST (.comp relChk (.pair k (.comp .left rv))) (.comp utv (.pair k (.comp .right rv)))
  let zeroChk := eq2AST rest .zero
  let recAt (q : PrimrecAST) := PrimrecAST.comp listGetD0AST (.pair hist q)
  let binChk := and2AST (recAt (.comp .left rest)) (recAt (.comp .right rest))
  let unChk := recAt rest
  strongRec1AST (iteAST p (dispatchTagAST tag [rChk, rChk, zeroChk, zeroChk, binChk, binChk, unChk, unChk]) .zero)

open Classical in
theorem evalAST_mkIsUFormulaAST (relChk utv : PrimrecAST)
    (hrel : ∀ k r, evalAST relChk (Nat.pair k r) = (decide ((ℒₒᵣ).IsRel (k : Nat) (r : Nat))).toNat)
    (hutv : ∀ k v, evalAST utv (Nat.pair k v) = (decide (IsUTermVec (V := Nat) ℒₒᵣ k v)).toNat)
    (p : Nat) :
    evalAST (mkIsUFormulaAST relChk utv) p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [eval_rec1 (f := mkIsUFormulaAST relChk utv) rfl, evalAST_iteAST]
    cases p with
    | zero =>
      simp only [evalAST_left, Nat.unpair_pair, ↓reduceIte, evalAST_zero]
      exact zero_eq_decide_toNat (by
        rw [IsUFormula.case_iff]; simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs])
    | succ m =>
      simp only [evalAST_left, Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, evalAST_dispatchTagAST,
        evalAST_comp, evalAST_predAST, Nat.add_sub_cancel]
      have hrest : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
      have hp1 : m.unpair.2.unpair.1 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) hrest
      have hp2 : m.unpair.2.unpair.2 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) hrest
      rcases htag : m.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ | tag
      · have hm : m + 1 = (^rel m.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.2 : Nat) := by
          rw [qqRel, nat_pair_eq, nat_pair_eq, nat_pair_eq]; exact succ_eq_of_unpair (by omega) (by simp)
        simp only [List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST, hrel, hutv,
          evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST, Nat.unpair_pair, Nat.add_sub_cancel, toNat_and_eq]
        rw [hm]; exact decide_toNat_congr (by simp)
      · have hm : m + 1 = (^nrel m.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.1 m.unpair.2.unpair.2.unpair.2 : Nat) := by
          rw [qqNRel, nat_pair_eq, nat_pair_eq, nat_pair_eq]; exact succ_eq_of_unpair (by omega) (by simp)
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST, hrel, hutv,
          evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST, Nat.unpair_pair, Nat.add_sub_cancel, toNat_and_eq]
        rw [hm]; exact decide_toNat_congr (by simp)
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_eqAST, evalAST_pair,
          evalAST_right, evalAST_predAST, evalAST_zero, evalAST_left, Nat.unpair_pair, Nat.add_sub_cancel]
        by_cases hr0 : m.unpair.2 = 0
        · have hm : m + 1 = (^⊤ : Nat) := by rw [qqVerum, nat_pair_eq]; exact succ_eq_of_unpair (by omega) hr0
          rw [hm]; simp [hr0]
        · exact decide_toNat_congr ⟨fun h => absurd h hr0, fun h => by
            rw [IsUFormula.case_iff] at h
            rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
            all_goals (have h1 := congrArg (fun n => (n - 1).unpair.1) h; simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs, nat_pair_eq, htag] at h1)
            · have h2 := congrArg (fun n => (n - 1).unpair.2) h; simp [qqVerum, nat_pair_eq, hr0] at h2⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_eqAST, evalAST_pair,
          evalAST_right, evalAST_predAST, evalAST_zero, evalAST_left, Nat.unpair_pair, Nat.add_sub_cancel]
        by_cases hr0 : m.unpair.2 = 0
        · have hm : m + 1 = (^⊥ : Nat) := by rw [qqFalsum, nat_pair_eq]; exact succ_eq_of_unpair (by omega) hr0
          rw [hm]; simp [hr0]
        · exact decide_toNat_congr ⟨fun h => absurd h hr0, fun h => by
            rw [IsUFormula.case_iff] at h
            rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
            all_goals (have h1 := congrArg (fun n => (n - 1).unpair.1) h; simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs, nat_pair_eq, htag] at h1)
            · have h2 := congrArg (fun n => (n - 1).unpair.2) h; simp [qqFalsum, nat_pair_eq, hr0] at h2⟩
      · have hm : m + 1 = ((m.unpair.2.unpair.1 : Nat) ^⋏ (m.unpair.2.unpair.2 : Nat)) := by
          rw [qqAnd, nat_pair_eq, nat_pair_eq]; exact succ_eq_of_unpair (by omega) (by simp)
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
          evalAST_listGetD0AST, evalAST_pair, evalAST_right, evalAST_left, evalAST_predAST,
          Nat.unpair_pair, Nat.add_sub_cancel, hist_getD hp1, hist_getD hp2, ih _ hp1, ih _ hp2, toNat_and_eq]
        rw [hm]; exact decide_toNat_congr (by simp)
      · have hm : m + 1 = ((m.unpair.2.unpair.1 : Nat) ^⋎ (m.unpair.2.unpair.2 : Nat)) := by
          rw [qqOr, nat_pair_eq, nat_pair_eq]; exact succ_eq_of_unpair (by omega) (by simp)
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
          evalAST_listGetD0AST, evalAST_pair, evalAST_right, evalAST_left, evalAST_predAST,
          Nat.unpair_pair, Nat.add_sub_cancel, hist_getD hp1, hist_getD hp2, ih _ hp1, ih _ hp2, toNat_and_eq]
        rw [hm]; exact decide_toNat_congr (by simp)
      · have hm : m + 1 = (^∀ (m.unpair.2 : Nat) : Nat) := by
          rw [qqAll, nat_pair_eq]; exact succ_eq_of_unpair (by omega) rfl
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_listGetD0AST,
          evalAST_pair, evalAST_right, evalAST_left, evalAST_predAST, Nat.unpair_pair, Nat.add_sub_cancel,
          hist_getD hrest, ih _ hrest]
        rw [hm]; exact decide_toNat_congr (by simp)
      · have hm : m + 1 = (^∃ (m.unpair.2 : Nat) : Nat) := by
          rw [qqExs, nat_pair_eq]; exact succ_eq_of_unpair (by omega) rfl
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_listGetD0AST,
          evalAST_pair, evalAST_right, evalAST_left, evalAST_predAST, Nat.unpair_pair, Nat.add_sub_cancel,
          hist_getD hrest, ih _ hrest]
        rw [hm]; exact decide_toNat_congr (by simp)
      · simp only [List.getElem?_cons_succ, List.getElem?_nil]
        exact zero_eq_decide_toNat (by
          rw [IsUFormula.case_iff]; rintro (⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h |
            ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
            (have h1 := congrArg (fun n => (n - 1).unpair.1) h; simp [qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs, nat_pair_eq, htag] at h1))

def isUFormulaAST : PrimrecAST := mkIsUFormulaAST isLORRelAST isUTermVecAST
open Classical in
@[simp] theorem evalAST_isUFormulaAST (p : Nat) :
    evalAST isUFormulaAST p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat :=
  evalAST_mkIsUFormulaAST isLORRelAST isUTermVecAST evalAST_isLORRelAST evalAST_isUTermVecAST p
attribute [irreducible] mkIsUFormulaAST isUFormulaAST

def uformulaRec1AST (uf relC nrelC verV falV andC orC allC exsC : PrimrecAST) : PrimrecAST :=
  let p := PrimrecAST.left; let hist := PrimrecAST.right
  let u := PrimrecAST.comp predAST p; let tag := PrimrecAST.comp .left u; let rest := PrimrecAST.comp .right u
  let recAt (q : PrimrecAST) := PrimrecAST.comp listGetD0AST (.pair hist q)
  strongRec1AST (iteAST (.comp uf p) (dispatchTagAST tag
    [ .comp relC rest, .comp nrelC rest, verV, falV,
      .comp andC (.pair (recAt (.comp .left rest)) (recAt (.comp .right rest))),
      .comp orC (.pair (recAt (.comp .left rest)) (recAt (.comp .right rest))),
      .comp allC (recAt rest), .comp exsC (recAt rest) ]) .zero)

open Classical in
theorem evalAST_uformulaRec1AST (F : Nat → Nat)
    (uf relC nrelC verV falV andC orC allC exsC : PrimrecAST)
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat)
    (hnot : ∀ p, ¬ IsUFormula (V := Nat) ℒₒᵣ p → F p = 0)
    (hrel : ∀ k r v, (ℒₒᵣ).IsRel k r → IsUTermVec (V := Nat) ℒₒᵣ k v →
      evalAST relC (Nat.pair k (Nat.pair r v)) = F (^rel k r v))
    (hnrel : ∀ k r v, (ℒₒᵣ).IsRel k r → IsUTermVec (V := Nat) ℒₒᵣ k v →
      evalAST nrelC (Nat.pair k (Nat.pair r v)) = F (^nrel k r v))
    (hver : ∀ n, evalAST verV n = F (^⊤)) (hfal : ∀ n, evalAST falV n = F (^⊥))
    (hand : ∀ p1 p2, IsUFormula (V := Nat) ℒₒᵣ p1 → IsUFormula (V := Nat) ℒₒᵣ p2 →
      evalAST andC (Nat.pair (F p1) (F p2)) = F (p1 ^⋏ p2))
    (hor : ∀ p1 p2, IsUFormula (V := Nat) ℒₒᵣ p1 → IsUFormula (V := Nat) ℒₒᵣ p2 →
      evalAST orC (Nat.pair (F p1) (F p2)) = F (p1 ^⋎ p2))
    (hall : ∀ p1, IsUFormula (V := Nat) ℒₒᵣ p1 → evalAST allC (F p1) = F (^∀ p1))
    (hexs : ∀ p1, IsUFormula (V := Nat) ℒₒᵣ p1 → evalAST exsC (F p1) = F (^∃ p1))
    (p : Nat) :
    evalAST (uformulaRec1AST uf relC nrelC verV falV andC orC allC exsC) p = F p := by
  let recAST := uformulaRec1AST uf relC nrelC verV falV andC orC allC exsC
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [eval_rec1 (f := recAST) rfl, evalAST_iteAST]
    by_cases hp : IsUFormula (V := Nat) ℒₒᵣ p
    · simp only [evalAST_comp, huf, evalAST_left, Nat.unpair_pair, hp, decide_true,
        Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte, evalAST_dispatchTagAST, evalAST_predAST]
      rcases hp.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
            ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩
      · have hq : ((^rel k r v : Nat) - 1) = Nat.pair 0 (Nat.pair k (Nat.pair r v)) := by simp [qqRel, nat_pair_eq]
        rw [hq]; simp [hq, hrel k r v hr hv]
      · have hq : ((^nrel k r v : Nat) - 1) = Nat.pair 1 (Nat.pair k (Nat.pair r v)) := by simp [qqNRel, nat_pair_eq]
        rw [hq]; simp [hq, hnrel k r v hr hv]
      · have hq : ((^⊤ : Nat) - 1) = Nat.pair 2 0 := by simp [qqVerum, nat_pair_eq]
        rw [hq]; simp [hver]
      · have hq : ((^⊥ : Nat) - 1) = Nat.pair 3 0 := by simp [qqFalsum, nat_pair_eq]
        rw [hq]; simp [hfal]
      · have h1 : p1 < (p1 ^⋏ p2 : Nat) := lt_K!_left p1 p2
        have h2 : p2 < (p1 ^⋏ p2 : Nat) := lt_K!_right p1 p2
        have hq : ((p1 ^⋏ p2 : Nat) - 1) = Nat.pair 4 (Nat.pair p1 p2) := by simp [qqAnd, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
          hq, hist_getD (f := evalAST recAST) h1, hist_getD (f := evalAST recAST) h2]
        rw [ih p1 h1, ih p2 h2, hand p1 p2 hp1 hp2]
      · have h1 : p1 < (p1 ^⋎ p2 : Nat) := lt_or_left p1 p2
        have h2 : p2 < (p1 ^⋎ p2 : Nat) := lt_or_right p1 p2
        have hq : ((p1 ^⋎ p2 : Nat) - 1) = Nat.pair 5 (Nat.pair p1 p2) := by simp [qqOr, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
          hq, hist_getD (f := evalAST recAST) h1, hist_getD (f := evalAST recAST) h2]
        rw [ih p1 h1, ih p2 h2, hor p1 p2 hp1 hp2]
      · have h1 : p1 < (^∀ p1 : Nat) := lt_forall p1
        have hq : ((^∀ p1 : Nat) - 1) = Nat.pair 6 p1 := by simp [qqAll, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
          hq, hist_getD (f := evalAST recAST) h1]
        rw [ih p1 h1, hall p1 hp1]
      · have h1 : p1 < (^∃ p1 : Nat) := lt_exists p1
        have hq : ((^∃ p1 : Nat) - 1) = Nat.pair 7 p1 := by simp [qqExs, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
          hq, hist_getD (f := evalAST recAST) h1]
        rw [ih p1 h1, hexs p1 hp1]
    · simp only [evalAST_comp, huf, evalAST_left, Nat.unpair_pair, hp, decide_false,
        Bool.toNat_false, ↓reduceIte, evalAST_zero]
      exact (hnot p hp).symm
attribute [irreducible] uformulaRec1AST

def mkBvAST (uf lmax tbvV : PrimrecAST) : PrimrecAST :=
  let relBV := PrimrecAST.comp lmax (.comp tbvV (.pair .left (.comp .right .right)))
  uformulaRec1AST uf relBV relBV .zero .zero maxAST maxAST predAST predAST

open Classical in
theorem evalAST_mkBvAST (uf lmax tbvV : PrimrecAST)
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat)
    (hlm : ∀ v, evalAST lmax v = listMax v)
    (htbv : ∀ k v, evalAST tbvV (Nat.pair k v) = (termBVVec ℒₒᵣ k v : Nat)) (p : Nat) :
    evalAST (mkBvAST uf lmax tbvV) p = (bv ℒₒᵣ p : Nat) :=
  evalAST_uformulaRec1AST (bv (V := Nat) ℒₒᵣ) uf _ _ _ _ _ _ _ _ huf
    (fun _ h => bv_eq_of_not_isUFormula h)
    (fun k r v hr hv => by simp only [evalAST_comp, hlm, htbv, evalAST_pair, evalAST_left, evalAST_right,
      Nat.unpair_pair, bv_rel hr hv])
    (fun k r v hr hv => by simp only [evalAST_comp, hlm, htbv, evalAST_pair, evalAST_left, evalAST_right,
      Nat.unpair_pair, bv_nrel hr hv])
    (fun _ => by simp) (fun _ => by simp)
    (fun p1 p2 hp1 hp2 => by
      simp only [evalAST_maxAST, Nat.unpair_pair, bv_and hp1 hp2]
      rcases le_total (bv (V := Nat) ℒₒᵣ p1) (bv (V := Nat) ℒₒᵣ p2) with h | h
      · rw [Nat.max_eq_right h, oring_sup_eq_right (V := Nat) (by omega)]
      · rw [Nat.max_eq_left h, oring_sup_eq_left (V := Nat) (by omega)])
    (fun p1 p2 hp1 hp2 => by
      simp only [evalAST_maxAST, Nat.unpair_pair, bv_or hp1 hp2]
      rcases le_total (bv (V := Nat) ℒₒᵣ p1) (bv (V := Nat) ℒₒᵣ p2) with h | h
      · rw [Nat.max_eq_right h, oring_sup_eq_right (V := Nat) (by omega)]
      · rw [Nat.max_eq_left h, oring_sup_eq_left (V := Nat) (by omega)])
    (fun p1 hp1 => by
      simp only [evalAST_predAST, bv_all hp1]
      rcases h : (bv (V := Nat) ℒₒᵣ p1 : Nat) with _ | k
      · simp
      · rw [show (k + 1 : Nat) = (k : Nat) + 1 from rfl]; simp)
    (fun p1 hp1 => by
      simp only [evalAST_predAST, bv_ex hp1]
      rcases h : (bv (V := Nat) ℒₒᵣ p1 : Nat) with _ | k
      · simp
      · rw [show (k + 1 : Nat) = (k : Nat) + 1 from rfl]; simp) p

def bvAST : PrimrecAST := mkBvAST isUFormulaAST listMaxAST termBVVecAST
@[simp] theorem evalAST_bvAST (p : Nat) : evalAST bvAST p = (bv ℒₒᵣ p : Nat) :=
  evalAST_mkBvAST isUFormulaAST listMaxAST termBVVecAST evalAST_isUFormulaAST evalAST_listMaxAST evalAST_termBVVecAST p

def mkIsSemiformulaAST (uf bvF : PrimrecAST) : PrimrecAST :=
  and2AST (.comp uf .right) (le2AST (.comp bvF .right) .left)
open Classical in
theorem evalAST_mkIsSemiformulaAST (uf bvF : PrimrecAST)
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat)
    (hbv : ∀ p, evalAST bvF p = (bv ℒₒᵣ p : Nat)) (n p : Nat) :
    evalAST (mkIsSemiformulaAST uf bvF) (Nat.pair n p) = (decide (IsSemiformula (V := Nat) ℒₒᵣ n p)).toNat := by
  simp only [mkIsSemiformulaAST, evalAST_comp, evalAST_andBoolAST, huf, evalAST_leAST, hbv,
    evalAST_pair, evalAST_right, evalAST_left, Nat.unpair_pair, toNat_and_eq]
  exact decide_toNat_congr (by simp [isSemiformula_iff, foundation_le_iff_nat_le])

def isSemiformulaAST : PrimrecAST := mkIsSemiformulaAST isUFormulaAST bvAST
open Classical in
@[simp] theorem evalAST_isSemiformulaAST (n p : Nat) :
    evalAST isSemiformulaAST (Nat.pair n p) = (decide (IsSemiformula (V := Nat) ℒₒᵣ n p)).toNat :=
  evalAST_mkIsSemiformulaAST isUFormulaAST bvAST evalAST_isUFormulaAST evalAST_bvAST n p

def mkIsFormulaSetAST (bit sf : PrimrecAST) : PrimrecAST :=
  .comp (boundedAllAST (or2AST (eq2AST bit .zero) (.comp sf (.pair .zero .right)))) (.pair idAST idAST)
open Classical in
theorem evalAST_mkIsFormulaSetAST (bit sf : PrimrecAST)
    (hbit : ∀ n, evalAST bit n = (n.unpair.1 / Nat.pow 2 n.unpair.2) % 2)
    (hsf : ∀ n p, evalAST sf (Nat.pair n p) = (decide (IsSemiformula (V := Nat) ℒₒᵣ n p)).toNat) (s : Nat) :
    evalAST (mkIsFormulaSetAST bit sf) s = (decide (IsFormulaSet (V := Nat) ℒₒᵣ s)).toNat := by
  simp only [mkIsFormulaSetAST, evalAST_comp, evalAST_pair, evalAST_idAST, evalAST_boundedAllAST,
    evalAST_orBoolAST, evalAST_eqAST, hbit, evalAST_zero, hsf, evalAST_right, Nat.unpair_pair,
    toNat_or_eq, toNat_ne_zero_iff]
  exact decide_toNat_congr ⟨fun h p hp =>
      (h p (lt_of_mem hp)).resolve_left (by rw [(bitTest_eq_one_iff_mem s p).mpr hp]; decide),
    fun h p _ => by
      by_cases hm : (s / Nat.pow 2 p) % 2 = 1
      · exact Or.inr (h p ((bitTest_eq_one_iff_mem s p).mp hm))
      · exact Or.inl (by omega)⟩

def isFormulaSetAST : PrimrecAST := mkIsFormulaSetAST bitTestAST isSemiformulaAST
open Classical in
@[simp] theorem evalAST_isFormulaSetAST (s : Nat) :
    evalAST isFormulaSetAST s = (decide (IsFormulaSet (V := Nat) ℒₒᵣ s)).toNat :=
  evalAST_mkIsFormulaSetAST bitTestAST isSemiformulaAST evalAST_bitTestAST evalAST_isSemiformulaAST s

def mkNegCodeAST (uf : PrimrecAST) : PrimrecAST :=
  uformulaRec1AST uf qqNRelAST qqRelAST qqFalsumAST qqVerumAST qqOrAST qqAndAST qqExsAST qqAllAST
open Classical in
theorem evalAST_mkNegCodeAST (uf : PrimrecAST)
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat) (p : Nat) :
    evalAST (mkNegCodeAST uf) p = (Bootstrapping.neg ℒₒᵣ p : Nat) :=
  evalAST_uformulaRec1AST (Bootstrapping.neg (V := Nat) ℒₒᵣ) uf _ _ _ _ _ _ _ _ huf
    (fun _ h => neg_not_uformula h)
    (fun k r v hr hv => by simp [hr, hv]) (fun k r v hr hv => by simp [hr, hv])
    (fun _ => by simp) (fun _ => by simp)
    (fun p1 p2 hp1 hp2 => by simp [hp1, hp2]) (fun p1 p2 hp1 hp2 => by simp [hp1, hp2])
    (fun p1 hp1 => by simp [hp1]) (fun p1 hp1 => by simp [hp1]) p

def negCodeAST : PrimrecAST := mkNegCodeAST isUFormulaAST
@[simp] theorem evalAST_negCodeAST (p : Nat) : evalAST negCodeAST p = (Bootstrapping.neg ℒₒᵣ p : Nat) :=
  evalAST_mkNegCodeAST isUFormulaAST evalAST_isUFormulaAST p

def mkImpCodeAST (orC negC : PrimrecAST) : PrimrecAST := .comp orC (.pair (.comp negC .left) .right)
theorem evalAST_mkImpCodeAST (orC negC : PrimrecAST)
    (hor : ∀ p q, evalAST orC (Nat.pair p q) = (p ^⋎ q : Nat))
    (hneg : ∀ p, evalAST negC p = (Bootstrapping.neg ℒₒᵣ p : Nat)) (p q : Nat) :
    evalAST (mkImpCodeAST orC negC) (Nat.pair p q) = (Bootstrapping.imp ℒₒᵣ p q : Nat) := by
  simp [mkImpCodeAST, hor, hneg, Bootstrapping.imp]

def impCodeAST : PrimrecAST := mkImpCodeAST qqOrAST negCodeAST
@[simp] theorem evalAST_impCodeAST (p q : Nat) :
    evalAST impCodeAST (Nat.pair p q) = (Bootstrapping.imp ℒₒᵣ p q : Nat) :=
  evalAST_mkImpCodeAST qqOrAST negCodeAST evalAST_qqOrAST evalAST_negCodeAST p q

def mkShiftCodeAST (uf tshV : PrimrecAST) : PrimrecAST :=
  let shRel (ctor : PrimrecAST) := PrimrecAST.comp ctor (.pair .left (.pair (.comp .left .right)
    (.comp tshV (.pair .left (.comp .right .right)))))
  uformulaRec1AST uf (shRel qqRelAST) (shRel qqNRelAST) qqVerumAST qqFalsumAST qqAndAST qqOrAST qqAllAST qqExsAST
open Classical in
theorem evalAST_mkShiftCodeAST (uf tshV : PrimrecAST)
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat)
    (htsh : ∀ k v, evalAST tshV (Nat.pair k v) = (termShiftVec ℒₒᵣ k v : Nat)) (p : Nat) :
    evalAST (mkShiftCodeAST uf tshV) p = (Bootstrapping.shift ℒₒᵣ p : Nat) :=
  evalAST_uformulaRec1AST (Bootstrapping.shift (V := Nat) ℒₒᵣ) uf _ _ _ _ _ _ _ _ huf
    (fun _ h => shift_not_uformula h)
    (fun k r v hr hv => by simp [htsh, hr, hv]) (fun k r v hr hv => by simp [htsh, hr, hv])
    (fun _ => by simp) (fun _ => by simp)
    (fun p1 p2 hp1 hp2 => by simp [hp1, hp2]) (fun p1 p2 hp1 hp2 => by simp [hp1, hp2])
    (fun p1 hp1 => by simp [hp1]) (fun p1 hp1 => by simp [hp1]) p

def shiftCodeAST : PrimrecAST := mkShiftCodeAST isUFormulaAST termShiftVecAST
@[simp] theorem evalAST_shiftCodeAST (p : Nat) : evalAST shiftCodeAST p = (Bootstrapping.shift ℒₒᵣ p : Nat) :=
  evalAST_mkShiftCodeAST isUFormulaAST termShiftVecAST evalAST_isUFormulaAST evalAST_termShiftVecAST p

def mkSetShiftCodeAST (bit ins sh : PrimrecAST) : PrimrecAST :=
  let x := PrimrecAST.comp .left .right; let ih := PrimrecAST.comp .right .right
  .comp (.prec .zero (iteAST (eq2AST (.comp bit (.pair .left x)) (constAST 1))
    (.comp ins (.pair (.comp sh x) ih)) ih)) (.pair idAST idAST)

theorem evalAST_mkSetShiftCodeAST (bit ins sh : PrimrecAST)
    (hbit : ∀ n, evalAST bit n = (n.unpair.1 / Nat.pow 2 n.unpair.2) % 2)
    (hins : ∀ x s, evalAST ins (Nat.pair x s) = (insert x s : Nat))
    (hsh : ∀ p, evalAST sh p = (Bootstrapping.shift ℒₒᵣ p : Nat)) (s : Nat) :
    evalAST (mkSetShiftCodeAST bit ins sh) s = (Bootstrapping.setShift ℒₒᵣ s : Nat) := by
  let step := iteAST (eq2AST (.comp bit (.pair .left (.comp .left .right))) (constAST 1))
    (.comp ins (.pair (.comp sh (.comp .left .right)) (.comp .right .right))) (.comp .right .right)
  have hmem : ∀ m y : Nat, y ∈ evalAST (.prec .zero step) (Nat.pair s m) ↔
      ∃ x < m, x ∈ s ∧ y = Bootstrapping.shift ℒₒᵣ x := fun m => by
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y; rw [evalAST_prec_succ]; dsimp only [step] at ih ⊢
      simp only [evalAST_iteAST, evalAST_comp, evalAST_eqAST, hbit, evalAST_pair,
        evalAST_left, evalAST_right, evalAST_constAST, hins, hsh, Nat.unpair_pair]
      by_cases hm : (s / Nat.pow 2 m) % 2 = 1
      · have hms : m ∈ s := (bitTest_eq_one_iff_mem s m).mp hm
        simp only [hm, decide_true, Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte, mem_bitInsert_iff, ih]
        exact ⟨fun | Or.inl hy => ⟨m, by omega, hms, by simpa [_root_.eq_comm] using hy⟩ | Or.inr ⟨x, hx, hxs, hy⟩ => ⟨x, by omega, hxs, hy⟩,
          fun ⟨x, hx, hxs, hy⟩ => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl; exact Or.inr ⟨x, hlt, hxs, hy⟩; exact Or.inl (by simpa [_root_.eq_comm] using hy)⟩
      · have hmns : m ∉ s := mt (bitTest_eq_one_iff_mem s m).mpr hm
        simp only [hm, decide_false, Bool.toNat_false, ↓reduceIte, ih]
        exact ⟨fun ⟨x, hx, hxs, hy⟩ => ⟨x, by omega, hxs, hy⟩,
          fun ⟨x, hx, hxs, hy⟩ => ⟨x, by rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl; exact h; exact absurd hxs hmns, hxs, hy⟩⟩
  simp only [mkSetShiftCodeAST, evalAST_comp, evalAST_pair, evalAST_idAST]
  apply mem_ext; intro y; rw [hmem s y, mem_setShift_iff]
  exact ⟨fun ⟨x, _, hxs, hy⟩ => ⟨x, hxs, hy⟩, fun ⟨x, hxs, hy⟩ => ⟨x, lt_of_mem hxs, hxs, hy⟩⟩

def setShiftCodeAST : PrimrecAST := mkSetShiftCodeAST bitTestAST hfsInsertAST shiftCodeAST
@[simp] theorem evalAST_setShiftCodeAST (s : Nat) :
    evalAST setShiftCodeAST s = (Bootstrapping.setShift ℒₒᵣ s : Nat) :=
  evalAST_mkSetShiftCodeAST bitTestAST hfsInsertAST shiftCodeAST evalAST_bitTestAST evalAST_hfsInsertAST evalAST_shiftCodeAST s
attribute [irreducible] mkBvAST mkIsSemiformulaAST mkIsFormulaSetAST mkNegCodeAST mkImpCodeAST
  mkShiftCodeAST mkSetShiftCodeAST bvAST isSemiformulaAST isFormulaSetAST negCodeAST impCodeAST
  shiftCodeAST setShiftCodeAST

def mkSubstStepAST (uf tsubV : PrimrecAST) : PrimrecAST :=
  let w := PrimrecAST.left; let eh := PrimrecAST.right
  let p := PrimrecAST.comp .left eh; let hh := PrimrecAST.comp .right eh
  let hSame := PrimrecAST.comp .left hh; let hNext := PrimrecAST.comp .right hh
  let u := PrimrecAST.comp predAST p; let tag := PrimrecAST.comp .left u; let rest := PrimrecAST.comp .right u
  let subRel (ctor : PrimrecAST) := PrimrecAST.comp ctor (.pair (.comp .left rest)
    (.pair (.comp .left (.comp .right rest))
      (.comp tsubV (.pair (.comp .left rest) (.pair w (.comp .right (.comp .right rest)))))))
  let sameAt (q : PrimrecAST) := PrimrecAST.comp listGetD0AST (.pair hSame q)
  let nextAt (q : PrimrecAST) := PrimrecAST.comp listGetD0AST (.pair hNext q)
  iteAST (.comp uf p) (dispatchTagAST tag
    [ subRel qqRelAST, subRel qqNRelAST, qqVerumAST, qqFalsumAST,
      .comp qqAndAST (.pair (sameAt (.comp .left rest)) (sameAt (.comp .right rest))),
      .comp qqOrAST (.pair (sameAt (.comp .left rest)) (sameAt (.comp .right rest))),
      .comp qqAllAST (nextAt rest), .comp qqExsAST (nextAt rest) ]) .zero

def mkSubstCodeAST (qv uf tsubV : PrimrecAST) : PrimrecAST :=
  strongRecBinderAST qv (mkSubstStepAST uf tsubV)

open Classical in
theorem evalAST_mkSubstCodeAST (qv uf tsubV : PrimrecAST)
    (hqv : ∀ w, evalAST qv w = (qVec ℒₒᵣ w : Nat))
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat)
    (htsub : ∀ k w v, evalAST tsubV (Nat.pair k (Nat.pair w v)) = (termSubstVec ℒₒᵣ k w v : Nat))
    (w p : Nat) :
    evalAST (mkSubstCodeAST qv uf tsubV) (Nat.pair w p) = (Bootstrapping.subst ℒₒᵣ w p : Nat) := by
  unfold mkSubstCodeAST; rw [evalAST_strongRecBinderAST]
  let st := fun a e hSame hNext => evalAST (mkSubstStepAST uf tsubV) (Nat.pair a (Nat.pair e (Nat.pair hSame hNext)))
  have hst : ∀ a e hSame hNext, st a e hSame hNext =
      evalAST (let w := PrimrecAST.left; let eh := PrimrecAST.right
        let p := PrimrecAST.comp .left eh; let hh := PrimrecAST.comp .right eh
        let hSame := PrimrecAST.comp .left hh; let hNext := PrimrecAST.comp .right hh
        let u := PrimrecAST.comp predAST p; let tag := PrimrecAST.comp .left u; let rest := PrimrecAST.comp .right u
        let subRel (ctor : PrimrecAST) := PrimrecAST.comp ctor (.pair (.comp .left rest)
          (.pair (.comp .left (.comp .right rest))
            (.comp tsubV (.pair (.comp .left rest) (.pair w (.comp .right (.comp .right rest)))))))
        let sameAt (q : PrimrecAST) := PrimrecAST.comp listGetD0AST (.pair hSame q)
        let nextAt (q : PrimrecAST) := PrimrecAST.comp listGetD0AST (.pair hNext q)
        iteAST (.comp uf p) (dispatchTagAST tag
          [ subRel qqRelAST, subRel qqNRelAST, qqVerumAST, qqFalsumAST,
            .comp qqAndAST (.pair (sameAt (.comp .left rest)) (sameAt (.comp .right rest))),
            .comp qqOrAST (.pair (sameAt (.comp .left rest)) (sameAt (.comp .right rest))),
            .comp qqAllAST (nextAt rest), .comp qqExsAST (nextAt rest) ]) .zero)
        (Nat.pair a (Nat.pair e (Nat.pair hSame hNext))) := fun _ _ _ _ => rfl
  change binderRec (evalAST qv) st w p = _
  induction p using Nat.strong_induction_on generalizing w with
  | h p ih =>
    rw [binderRec_eq, hst, evalAST_iteAST]
    by_cases hp : IsUFormula (V := Nat) ℒₒᵣ p
    · simp only [evalAST_comp, huf, evalAST_left, evalAST_right, Nat.unpair_pair,
        hp, decide_true, Bool.toNat_true, Nat.one_ne_zero, ↓reduceIte, evalAST_dispatchTagAST, evalAST_predAST]
      rcases hp.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
            ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩
      · have hq : ((^rel k r v : Nat) - 1) = Nat.pair 0 (Nat.pair k (Nat.pair r v)) := by simp [qqRel, nat_pair_eq]
        rw [hq]; simp [hq, htsub, hr, hv]
      · have hq : ((^nrel k r v : Nat) - 1) = Nat.pair 1 (Nat.pair k (Nat.pair r v)) := by simp [qqNRel, nat_pair_eq]
        rw [hq]; simp [hq, htsub, hr, hv]
      · have hq : ((^⊤ : Nat) - 1) = Nat.pair 2 0 := by simp [qqVerum, nat_pair_eq]
        rw [hq]; simp
      · have hq : ((^⊥ : Nat) - 1) = Nat.pair 3 0 := by simp [qqFalsum, nat_pair_eq]
        rw [hq]; simp
      · have h1 : p1 < (p1 ^⋏ p2 : Nat) := lt_K!_left p1 p2
        have h2 : p2 < (p1 ^⋏ p2 : Nat) := lt_K!_right p1 p2
        have hq : ((p1 ^⋏ p2 : Nat) - 1) = Nat.pair 4 (Nat.pair p1 p2) := by simp [qqAnd, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_qqAndAST, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right,
          evalAST_predAST, hq, hist_getD (f := binderRec (evalAST qv) st w) h1,
          hist_getD (f := binderRec (evalAST qv) st w) h2, ih p1 h1 w, ih p2 h2 w]
        simp [hp1, hp2]
      · have h1 : p1 < (p1 ^⋎ p2 : Nat) := lt_or_left p1 p2
        have h2 : p2 < (p1 ^⋎ p2 : Nat) := lt_or_right p1 p2
        have hq : ((p1 ^⋎ p2 : Nat) - 1) = Nat.pair 5 (Nat.pair p1 p2) := by simp [qqOr, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_qqOrAST, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right,
          evalAST_predAST, hq, hist_getD (f := binderRec (evalAST qv) st w) h1,
          hist_getD (f := binderRec (evalAST qv) st w) h2, ih p1 h1 w, ih p2 h2 w]
        simp [hp1, hp2]
      · have h1 : p1 < (^∀ p1 : Nat) := lt_forall p1
        have hq : ((^∀ p1 : Nat) - 1) = Nat.pair 6 p1 := by simp [qqAll, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_qqAllAST, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right,
          evalAST_predAST, hq, hist_getD (f := binderRec (evalAST qv) st (evalAST qv w)) h1]
        rw [hqv, ih p1 h1 (qVec ℒₒᵣ w)]; simp [hp1]
      · have h1 : p1 < (^∃ p1 : Nat) := lt_exists p1
        have hq : ((^∃ p1 : Nat) - 1) = Nat.pair 7 p1 := by simp [qqExs, nat_pair_eq]
        rw [hq]; simp only [Nat.unpair_pair, List.getElem?_cons_succ, List.getElem?_cons_zero,
          evalAST_comp, evalAST_qqExsAST, evalAST_listGetD0AST, evalAST_pair, evalAST_left, evalAST_right,
          evalAST_predAST, hq, hist_getD (f := binderRec (evalAST qv) st (evalAST qv w)) h1]
        rw [hqv, ih p1 h1 (qVec ℒₒᵣ w)]; simp [hp1]
    · simp only [evalAST_comp, huf, evalAST_left, evalAST_right, Nat.unpair_pair, hp, decide_false,
        Bool.toNat_false, ↓reduceIte, evalAST_zero]
      exact (substs_not_uformula hp).symm

def substCodeAST : PrimrecAST := mkSubstCodeAST qVecAST isUFormulaAST termSubstVecAST
@[simp] theorem evalAST_substCodeAST (w p : Nat) :
    evalAST substCodeAST (Nat.pair w p) = (Bootstrapping.subst ℒₒᵣ w p : Nat) :=
  evalAST_mkSubstCodeAST qVecAST isUFormulaAST termSubstVecAST evalAST_qVecAST evalAST_isUFormulaAST evalAST_termSubstVecAST w p
attribute [irreducible] mkSubstStepAST mkSubstCodeAST substCodeAST

def mkSubsts1CodeAST (sub : PrimrecAST) : PrimrecAST :=
  .comp sub (.pair (.comp listConsAST (.pair .left .zero)) .right)
theorem evalAST_mkSubsts1CodeAST (sub : PrimrecAST)
    (hsub : ∀ w p, evalAST sub (Nat.pair w p) = (Bootstrapping.subst ℒₒᵣ w p : Nat)) (t p : Nat) :
    evalAST (mkSubsts1CodeAST sub) (Nat.pair t p) = (Bootstrapping.substs1 ℒₒᵣ t p : Nat) := by
  simp [mkSubsts1CodeAST, hsub, Bootstrapping.substs1]

def substs1CodeAST : PrimrecAST := mkSubsts1CodeAST substCodeAST
@[simp] theorem evalAST_substs1CodeAST (t p : Nat) :
    evalAST substs1CodeAST (Nat.pair t p) = (Bootstrapping.substs1 ℒₒᵣ t p : Nat) :=
  evalAST_mkSubsts1CodeAST substCodeAST evalAST_substCodeAST t p

def mkFreeCodeAST (sub1 fv sh : PrimrecAST) : PrimrecAST := .comp sub1 (.pair (.comp fv .zero) sh)
theorem evalAST_mkFreeCodeAST (sub1 fv sh : PrimrecAST)
    (hs1 : ∀ t p, evalAST sub1 (Nat.pair t p) = (Bootstrapping.substs1 ℒₒᵣ t p : Nat))
    (hfv : ∀ x, evalAST fv x = (^&x : Nat))
    (hsh : ∀ p, evalAST sh p = (Bootstrapping.shift ℒₒᵣ p : Nat)) (p : Nat) :
    evalAST (mkFreeCodeAST sub1 fv sh) p = (Bootstrapping.free ℒₒᵣ p : Nat) := by
  simp [mkFreeCodeAST, hs1, hfv, hsh, Bootstrapping.free]

def freeCodeAST : PrimrecAST := mkFreeCodeAST substs1CodeAST qqFvarAST shiftCodeAST
@[simp] theorem evalAST_freeCodeAST (p : Nat) :
    evalAST freeCodeAST p = (Bootstrapping.free ℒₒᵣ p : Nat) :=
  evalAST_mkFreeCodeAST substs1CodeAST qqFvarAST shiftCodeAST evalAST_substs1CodeAST evalAST_qqFvarAST evalAST_shiftCodeAST p

def qqZeroAST : PrimrecAST := .comp qqFuncAST (.pair .zero (.pair .zero .zero))
def qqOneAST : PrimrecAST := .comp qqFuncAST (.pair .zero (.pair (constAST 1) .zero))
def qqAddAST : PrimrecAST := .comp qqFuncAST (.pair (constAST 2) (.pair .zero
  (.comp listConsAST (.pair .left (.comp listConsAST (.pair .right .zero))))))
@[simp] theorem evalAST_qqZeroAST (n : Nat) : evalAST qqZeroAST n = (𝟎 : Nat) := by
  simp [qqZeroAST, Bootstrapping.Arithmetic.zero, qqFuncN_eq_qqFunc]; rfl
@[simp] theorem evalAST_qqOneAST (n : Nat) : evalAST qqOneAST n = (𝟏 : Nat) := by
  simp [qqOneAST, Bootstrapping.Arithmetic.one, qqFuncN_eq_qqFunc]; rfl
@[simp] theorem evalAST_qqAddAST (x y : Nat) : evalAST qqAddAST (Nat.pair x y) = (x ^+ y : Nat) := by
  simp [qqAddAST, qqAdd]; rfl
attribute [irreducible] mkSubsts1CodeAST mkFreeCodeAST substs1CodeAST freeCodeAST qqZeroAST qqOneAST qqAddAST

def numeralCodeAST : PrimrecAST :=
  iteAST idAST (.comp (.prec qqOneAST (.comp qqAddAST (.pair (.comp .right .right) qqOneAST))) (.pair .zero predAST)) qqZeroAST
@[simp] theorem evalAST_numeralCodeAST (x : Nat) :
    evalAST numeralCodeAST x = (Bootstrapping.Arithmetic.numeral x : Nat) := by
  have haux : ∀ k : Nat,
      evalAST (.prec qqOneAST (.comp qqAddAST (.pair (.comp .right .right) qqOneAST))) (Nat.pair 0 k) =
        (Bootstrapping.Arithmetic.Numeral.numeralAux k : Nat) := fun k => by
    induction k with | zero => simp | succ k ih => rw [evalAST_prec_succ, ih]; simp
  cases x with | zero => simp [numeralCodeAST] | succ k => simp [numeralCodeAST, Bootstrapping.Arithmetic.numeral, haux k]
attribute [irreducible] numeralCodeAST

/-! ### Structural `O(|φ|)` Axiom Recognizers (`9` `𝗘𝗤` + `17` `PeanoMinus` + `InductionScheme`) -/

inductive CodePat : Type
  | const : Nat → CodePat
  | pair : CodePat → CodePat → CodePat
  | succPair : CodePat → CodePat → CodePat

def CodePat.val : CodePat → Nat
  | .const k => k | .pair a b => Nat.pair a.val b.val | .succPair a b => Nat.pair a.val b.val + 1

def matchPatAST : CodePat → PrimrecAST
  | .const k => eq2AST idAST (constAST k)
  | .pair a b => and2AST (.comp (matchPatAST a) .left) (.comp (matchPatAST b) .right)
  | .succPair a b =>
    iteAST idAST (.comp (and2AST (.comp (matchPatAST a) .left) (.comp (matchPatAST b) .right)) predAST) .zero

open Classical in
@[simp] theorem evalAST_matchPatAST (P : CodePat) (x : Nat) :
    evalAST (matchPatAST P) x = (decide (x = P.val)).toNat := by
  induction P generalizing x with
  | const k =>
    simp only [matchPatAST, evalAST_comp, evalAST_eqAST, evalAST_pair, evalAST_idAST, evalAST_constAST,
      Nat.unpair_pair, CodePat.val]
    exact decide_toNat_congr Iff.rfl
  | pair a b iha ihb =>
    simp only [matchPatAST, evalAST_comp, evalAST_andBoolAST, evalAST_pair, evalAST_left, evalAST_right,
      Nat.unpair_pair, iha, ihb, CodePat.val, toNat_and_eq]
    exact decide_toNat_congr ⟨fun ⟨h1, h2⟩ => by rw [← h1, ← h2, Nat.pair_unpair], fun h => by subst h; simp⟩
  | succPair a b iha ihb =>
    cases x with
    | zero =>
      rw [matchPatAST, evalAST_iteAST]
      simp only [evalAST_idAST, ↓reduceIte, evalAST_zero]
      exact zero_eq_decide_toNat (by simp [CodePat.val])
    | succ m =>
      simp only [matchPatAST, evalAST_iteAST, evalAST_idAST, Nat.succ_ne_zero, ↓reduceIte, evalAST_comp,
        evalAST_andBoolAST, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST, Nat.add_sub_cancel,
        Nat.unpair_pair, iha, ihb, CodePat.val, toNat_and_eq]
      exact decide_toNat_congr ⟨fun ⟨h1, h2⟩ => congrArg (· + 1) (by rw [← h1, ← h2, Nat.pair_unpair]),
        fun h => by have hm := Nat.succ.inj h; subst hm; simp⟩

def matchAnyPatAST : List CodePat → PrimrecAST
  | [] => .zero | p :: ps => or2AST (matchPatAST p) (matchAnyPatAST ps)

open Classical in
@[simp] theorem evalAST_matchAnyPatAST (ps : List CodePat) (x : Nat) :
    evalAST (matchAnyPatAST ps) x = (decide (∃ P ∈ ps, x = P.val)).toNat := by
  induction ps with
  | nil =>
    rw [matchAnyPatAST, evalAST_zero]
    exact zero_eq_decide_toNat (by simp)
  | cons hd tl ih =>
    simp only [matchAnyPatAST, evalAST_comp, evalAST_orBoolAST, evalAST_pair, evalAST_matchPatAST, ih,
      Nat.unpair_pair, toNat_or_eq]
    exact decide_toNat_congr (by simp [exists_eq_or_imp])
attribute [irreducible] matchPatAST matchAnyPatAST

def pNil : CodePat := .const 0
def pVec2 (a b : CodePat) : CodePat := .succPair a (.succPair b pNil)
def pBvar (z : Nat) : CodePat := .succPair (.const 0) (.const z)
def pFunc (k f : Nat) (v : CodePat) : CodePat := .succPair (.const 2) (.pair (.const k) (.pair (.const f) v))
def pZero : CodePat := pFunc 0 0 pNil
def pOne : CodePat := pFunc 0 1 pNil
def pAdd (a b : CodePat) : CodePat := pFunc 2 0 (pVec2 a b)
def pMul (a b : CodePat) : CodePat := pFunc 2 1 (pVec2 a b)
def pRel (k r : Nat) (v : CodePat) : CodePat := .succPair (.const 0) (.pair (.const k) (.pair (.const r) v))
def pNRel (k r : Nat) (v : CodePat) : CodePat := .succPair (.const 1) (.pair (.const k) (.pair (.const r) v))
def pFalsum : CodePat := .succPair (.const 3) (.const 0)
def pAnd (p q : CodePat) : CodePat := .succPair (.const 4) (.pair p q)
def pOr (p q : CodePat) : CodePat := .succPair (.const 5) (.pair p q)
def pAll (p : CodePat) : CodePat := .succPair (.const 6) p
def pExs (p : CodePat) : CodePat := .succPair (.const 7) p
def pEq (a b : CodePat) : CodePat := pRel 2 0 (pVec2 a b)
def pNEq (a b : CodePat) : CodePat := pNRel 2 0 (pVec2 a b)
def pLt (a b : CodePat) : CodePat := pRel 2 1 (pVec2 a b)
def pNLt (a b : CodePat) : CodePat := pNRel 2 1 (pVec2 a b)
def pLe (a b : CodePat) : CodePat := pOr (pEq a b) (pLt a b)
def pAll2 (p : CodePat) : CodePat := pAll (pAll p)
def pAll3 (p : CodePat) : CodePat := pAll (pAll (pAll p))
def pAll4 (p : CodePat) : CodePat := pAll (pAll (pAll (pAll p)))

@[simp] private theorem pBvar_val (z : Nat) : (pBvar z).val = (^#z : Nat) := by simp [pBvar, CodePat.val, qqBvar, nat_pair_eq]
@[simp] private theorem pZero_val : pZero.val = (𝟎 : Nat) := by simp [pZero, pFunc, pNil, CodePat.val, Bootstrapping.Arithmetic.zero, qqFuncN]; rfl
@[simp] private theorem pOne_val : pOne.val = (𝟏 : Nat) := by simp [pOne, pFunc, pNil, CodePat.val, Bootstrapping.Arithmetic.one, qqFuncN]; rfl
@[simp] private theorem pAdd_val (a b : CodePat) : (pAdd a b).val = (a.val ^+ b.val : Nat) := by simp [pAdd, pFunc, pVec2, pNil, CodePat.val, qqAdd, qqFunc, nat_pair_eq]; rfl
@[simp] private theorem pMul_val (a b : CodePat) : (pMul a b).val = (a.val ^* b.val : Nat) := by simp [pMul, pFunc, pVec2, pNil, CodePat.val, qqMul, qqFunc, nat_pair_eq]; rfl
@[simp] private theorem pFalsum_val : pFalsum.val = (^⊥ : Nat) := by simp [pFalsum, CodePat.val, qqFalsum, nat_pair_eq]
@[simp] private theorem pAnd_val (p q : CodePat) : (pAnd p q).val = (p.val ^⋏ q.val : Nat) := by simp [pAnd, CodePat.val, qqAnd, nat_pair_eq]
@[simp] private theorem pOr_val (p q : CodePat) : (pOr p q).val = (p.val ^⋎ q.val : Nat) := by simp [pOr, CodePat.val, qqOr, nat_pair_eq]
@[simp] private theorem pAll_val (p : CodePat) : (pAll p).val = (^∀ p.val : Nat) := by simp [pAll, CodePat.val, qqAll, nat_pair_eq]
@[simp] private theorem pExs_val (p : CodePat) : (pExs p).val = (^∃ p.val : Nat) := by simp [pExs, CodePat.val, qqExs, nat_pair_eq]
@[simp] private theorem pEq_val (a b : CodePat) : (pEq a b).val = (a.val ^= b.val : Nat) := by simp [pEq, pRel, pVec2, pNil, CodePat.val, qqEQ, qqRel, nat_pair_eq]; rfl
@[simp] private theorem pNEq_val (a b : CodePat) : (pNEq a b).val = (a.val ^≠ b.val : Nat) := by simp [pNEq, pNRel, pVec2, pNil, CodePat.val, qqNEQ, qqNRel, nat_pair_eq]; rfl
@[simp] private theorem pLt_val (a b : CodePat) : (pLt a b).val = (a.val ^< b.val : Nat) := by simp [pLt, pRel, pVec2, pNil, CodePat.val, qqLT, qqRel, nat_pair_eq]; rfl
@[simp] private theorem pNLt_val (a b : CodePat) : (pNLt a b).val = (a.val ^≮ b.val : Nat) := by simp [pNLt, pNRel, pVec2, pNil, CodePat.val, qqNLT, qqNRel, nat_pair_eq]; rfl
@[simp] private theorem pLe_val (a b : CodePat) : (pLe a b).val = ((a.val ^= b.val) ^⋎ (a.val ^< b.val) : Nat) := by simp [pLe]
@[simp] private theorem pAll2_val (p : CodePat) : (pAll2 p).val = (^∀ (^∀ p.val) : Nat) := by simp [pAll2]
@[simp] private theorem pAll3_val (p : CodePat) : (pAll3 p).val = (^∀ (^∀ (^∀ p.val)) : Nat) := by simp [pAll3]
@[simp] private theorem pAll4_val (p : CodePat) : (pAll4 p).val = (^∀ (^∀ (^∀ (^∀ p.val))) : Nat) := by simp [pAll4]

def eqAxiomPats : List CodePat :=
  let eqPrem2 := pOr (pNEq (pBvar 0) (pBvar 2)) (pOr (pNEq (pBvar 1) (pBvar 3)) pFalsum)
  [ pAll (pEq (pBvar 0) (pBvar 0)),
    pAll2 (pOr (pNEq (pBvar 1) (pBvar 0)) (pEq (pBvar 0) (pBvar 1))),
    pAll3 (pOr (pNEq (pBvar 2) (pBvar 1)) (pOr (pNEq (pBvar 1) (pBvar 0)) (pEq (pBvar 2) (pBvar 0)))),
    pOr pFalsum (pEq pZero pZero), pOr pFalsum (pEq pOne pOne),
    pAll4 (pOr eqPrem2 (pEq (pAdd (pBvar 0) (pBvar 1)) (pAdd (pBvar 2) (pBvar 3)))),
    pAll4 (pOr eqPrem2 (pEq (pMul (pBvar 0) (pBvar 1)) (pMul (pBvar 2) (pBvar 3)))),
    pAll4 (pOr eqPrem2 (pOr (pNEq (pBvar 0) (pBvar 1)) (pEq (pBvar 2) (pBvar 3)))),
    pAll4 (pOr eqPrem2 (pOr (pNLt (pBvar 0) (pBvar 1)) (pLt (pBvar 2) (pBvar 3)))) ]

def peanoMinusOnlyPats : List CodePat :=
  [ pAll (pEq (pAdd (pBvar 0) pZero) (pBvar 0)),
    pAll3 (pEq (pAdd (pAdd (pBvar 2) (pBvar 1)) (pBvar 0)) (pAdd (pBvar 2) (pAdd (pBvar 1) (pBvar 0)))),
    pAll2 (pEq (pAdd (pBvar 1) (pBvar 0)) (pAdd (pBvar 0) (pBvar 1))),
    pAll2 (pOr (pNLt (pBvar 1) (pBvar 0))
      (pExs (pAnd (pLt (pBvar 0) (pAdd (pBvar 1) pOne)) (pEq (pAdd (pBvar 2) (pBvar 0)) (pBvar 1))))),
    pAll (pLe pZero (pBvar 0)), pLt pZero pOne, pAll (pOr (pNLt pZero (pBvar 0)) (pLe pOne (pBvar 0))),
    pAll3 (pOr (pNLt (pBvar 2) (pBvar 1)) (pLt (pAdd (pBvar 2) (pBvar 0)) (pAdd (pBvar 1) (pBvar 0)))),
    pAll (pEq (pMul (pBvar 0) pZero) pZero), pAll (pEq (pMul (pBvar 0) pOne) (pBvar 0)),
    pAll3 (pEq (pMul (pMul (pBvar 2) (pBvar 1)) (pBvar 0)) (pMul (pBvar 2) (pMul (pBvar 1) (pBvar 0)))),
    pAll2 (pEq (pMul (pBvar 1) (pBvar 0)) (pMul (pBvar 0) (pBvar 1))),
    pAll3 (pOr (pOr (pNLt (pBvar 2) (pBvar 1)) (pNLt pZero (pBvar 0)))
      (pLt (pMul (pBvar 2) (pBvar 0)) (pMul (pBvar 1) (pBvar 0)))),
    pAll3 (pEq (pMul (pBvar 2) (pAdd (pBvar 1) (pBvar 0)))
      (pAdd (pMul (pBvar 2) (pBvar 1)) (pMul (pBvar 2) (pBvar 0)))),
    pAll (pNLt (pBvar 0) (pBvar 0)),
    pAll3 (pOr (pOr (pNLt (pBvar 2) (pBvar 1)) (pNLt (pBvar 1) (pBvar 0))) (pLt (pBvar 2) (pBvar 0))),
    pAll2 (pOr (pLt (pBvar 1) (pBvar 0)) (pOr (pEq (pBvar 1) (pBvar 0)) (pLt (pBvar 0) (pBvar 1)))) ]

private theorem addCast0_eq : (fun i : Fin 0 => (#(i.addCast 0) : ClosedSemiterm ℒₒᵣ 0)) = ![] :=
  funext fun i => i.elim0
private theorem addNat0_eq : (fun i : Fin 0 => (#(i.addNat 0) : ClosedSemiterm ℒₒᵣ 0)) = ![] :=
  funext fun i => i.elim0
private theorem addCast2_eq : (fun i : Fin 2 => (#(i.addCast 2) : ClosedSemiterm ℒₒᵣ (2 + 2))) = ![#0, #1] :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
private theorem addNat2_eq : (fun i : Fin 2 => (#(i.addNat 2) : ClosedSemiterm ℒₒᵣ (2 + 2))) = ![#2, #3] :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem sf_imp {n : Nat} (φ ψ : ArithmeticSemisentence n) : (φ 🡒 ψ) = (∼φ ⋎ ψ) := rfl
private theorem sf_neg_top {n : Nat} : (∼(⊤ : ArithmeticSemisentence n)) = ⊥ := rfl
private theorem sf_neg_and {n : Nat} (φ ψ : ArithmeticSemisentence n) : ∼(φ ⋏ ψ) = (∼φ ⋎ ∼ψ) := rfl
private theorem sf_neg_rel {n k : Nat} (r : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n) :
    ∼(FirstOrder.Semiformula.rel r v) = FirstOrder.Semiformula.nrel r v := rfl

private theorem cquote_bvar0 {n : Nat} : (⌜(#(0 : Fin (n + 1)) : ClosedSemiterm ℒₒᵣ (n + 1))⌝ : Nat) = ^#0 := rfl
private theorem cquote_bvar1 {n : Nat} : (⌜(#(1 : Fin (n + 2)) : ClosedSemiterm ℒₒᵣ (n + 2))⌝ : Nat) = ^#1 := rfl
private theorem cquote_bvar2 {n : Nat} : (⌜(#(2 : Fin (n + 3)) : ClosedSemiterm ℒₒᵣ (n + 3))⌝ : Nat) = ^#2 := rfl
private theorem cquote_bvar3 {n : Nat} : (⌜(#(3 : Fin (n + 4)) : ClosedSemiterm ℒₒᵣ (n + 4))⌝ : Nat) = ^#3 := rfl
private theorem cquote_zero {n : Nat} : (⌜(‘0’ : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = 𝟎 := by
  simp [Semiterm.empty_quote_eq]
private theorem cquote_one {n : Nat} : (⌜(‘1’ : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = 𝟏 := by
  simp [Semiterm.empty_quote_eq]
private theorem cquote_fzero {n : Nat} :
    (⌜(FirstOrder.Semiterm.func Language.Zero.zero ![] : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = 𝟎 := cquote_zero
private theorem cquote_fone {n : Nat} :
    (⌜(FirstOrder.Semiterm.func Language.One.one ![] : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = 𝟏 := cquote_one
private theorem cquote_add {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(‘!!t + !!u’ : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = ⌜t⌝ ^+ ⌜u⌝ := rfl
private theorem cquote_mul {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(‘!!t * !!u’ : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = ⌜t⌝ ^* ⌜u⌝ := rfl
private theorem cquote_fadd {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(FirstOrder.Semiterm.func Language.Add.add ![t, u] : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = ⌜t⌝ ^+ ⌜u⌝ := rfl
private theorem cquote_fmul {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(FirstOrder.Semiterm.func Language.Mul.mul ![t, u] : ClosedSemiterm ℒₒᵣ n)⌝ : Nat) = ⌜t⌝ ^* ⌜u⌝ := rfl
private theorem cq_eq {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(“!!t = !!u” : ArithmeticSemisentence n)⌝ : Nat) = ⌜t⌝ ^= ⌜u⌝ := rfl
private theorem cq_neq {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(∼“!!t = !!u” : ArithmeticSemisentence n)⌝ : Nat) = ⌜t⌝ ^≠ ⌜u⌝ := rfl
private theorem cq_lt {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(“!!t < !!u” : ArithmeticSemisentence n)⌝ : Nat) = ⌜t⌝ ^< ⌜u⌝ := rfl
private theorem cq_nlt {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(∼“!!t < !!u” : ArithmeticSemisentence n)⌝ : Nat) = ⌜t⌝ ^≮ ⌜u⌝ := rfl
private theorem cq_le {n : Nat} (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(“!!t ≤ !!u” : ArithmeticSemisentence n)⌝ : Nat) = ((⌜t⌝ ^= ⌜u⌝) ^⋎ (⌜t⌝ ^< ⌜u⌝)) := by
  simp [Semiformula.Operator.LE.def_of_Eq_of_LT, cq_eq, cq_lt]

private theorem conj2_quote :
    (⌜(∼Matrix.conj fun i : Fin 2 => (“#(i.addCast 2) = #(i.addNat 2)” : ArithmeticSemisentence (2 + 2)))⌝ : Nat) =
      ((^#0 ^≠ ^#2) ^⋎ ((^#1 ^≠ ^#3) ^⋎ ^⊥)) := by
  have h : (Matrix.conj fun i : Fin 2 => (“#(i.addCast 2) = #(i.addNat 2)” : ArithmeticSemisentence (2 + 2))) =
      (“#0 = #2” ⋏ (“#1 = #3” ⋏ ⊤)) := rfl
  rw [h, sf_neg_and, sf_neg_and, sf_neg_top, Sentence.quote_or, Sentence.quote_or, Sentence.quote_falsum,
    cq_neq, cq_neq, cquote_bvar0, cquote_bvar1, cquote_bvar2, cquote_bvar3]

private theorem termBShift_bvar0_add_one :
    Bootstrapping.termBShift ℒₒᵣ ((^#(0 : Nat) : Nat) ^+ (𝟏 : Nat)) = ((^#(1 : Nat) : Nat) ^+ (𝟏 : Nat)) := by
  have h0 : ((^#(0 : Nat) : Nat) ^+ (𝟏 : Nat)) = (⌜(‘#0 + 1’ : ClosedSemiterm ℒₒᵣ 1)⌝ : Nat) := by
    rw [cquote_add, cquote_bvar0, cquote_one]
  rw [h0, ← Semiterm.empty_quote_bShift]
  simp [cquote_add, cquote_one]

theorem eqAxiomPats_iff (p : Nat) :
    (∃ P ∈ eqAxiomPats, p = P.val) ↔ ∃ σ ∈ (𝗘𝗤 ℒₒᵣ : ArithmeticTheory), p = (⌜σ⌝ : Nat) := by
  have hquote : eqAxiomPats.map CodePat.val =
      [ (⌜Theory.Eq.refl ℒₒᵣ⌝ : Nat), (⌜Theory.Eq.symm ℒₒᵣ⌝ : Nat), (⌜Theory.Eq.trans ℒₒᵣ⌝ : Nat),
        (⌜Theory.Eq.funcExt (L := ℒₒᵣ) (Language.Zero.zero : (ℒₒᵣ).Func 0)⌝ : Nat),
        (⌜Theory.Eq.funcExt (L := ℒₒᵣ) (Language.One.one : (ℒₒᵣ).Func 0)⌝ : Nat),
        (⌜Theory.Eq.funcExt (L := ℒₒᵣ) (Language.Add.add : (ℒₒᵣ).Func 2)⌝ : Nat),
        (⌜Theory.Eq.funcExt (L := ℒₒᵣ) (Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ : Nat),
        (⌜Theory.Eq.relExt (L := ℒₒᵣ) (Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝ : Nat),
        (⌜Theory.Eq.relExt (L := ℒₒᵣ) (Language.LT.lt : (ℒₒᵣ).Rel 2)⌝ : Nat) ] := by
    conv_lhs =>
      dsimp only [eqAxiomPats, List.map]
      simp only [pAll4_val, pAll3_val, pAll2_val, pAll_val, pOr_val, pEq_val, pNEq_val, pLt_val, pNLt_val,
        pAdd_val, pMul_val, pZero_val, pOne_val, pFalsum_val, pBvar_val]
    conv_rhs =>
      dsimp only [Theory.Eq.refl, Theory.Eq.symm, Theory.Eq.trans, Theory.Eq.funcExt, Theory.Eq.relExt, allClosure]
      simp only [Matrix.conj_nil, addCast0_eq, addNat0_eq, addCast2_eq, addNat2_eq,
        sf_imp, sf_neg_top, cq_eq, cq_neq, cq_lt, cq_nlt, sf_neg_rel,
        Sentence.quote_all, Sentence.quote_or, Sentence.quote_falsum, conj2_quote,
        Sentence.quote_equals, Sentence.quote_notEquals, Sentence.quote_lessThan, Sentence.quote_notLessThan,
        cquote_fzero, cquote_fone, cquote_fadd, cquote_fmul,
        cquote_bvar0, cquote_bvar1, cquote_bvar2, cquote_bvar3]
  have hmem : (∃ P ∈ eqAxiomPats, p = P.val) ↔ p ∈ eqAxiomPats.map CodePat.val := by simp [_root_.eq_comm]
  rw [hmem, hquote]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, Theory.eqAxiom.refl, rfl⟩
    · exact ⟨_, Theory.eqAxiom.symm, rfl⟩
    · exact ⟨_, Theory.eqAxiom.trans, rfl⟩
    all_goals first | exact ⟨_, Theory.eqAxiom.funcExt _, rfl⟩ | exact ⟨_, Theory.eqAxiom.relExt _, rfl⟩
  · rintro ⟨_, hσ, rfl⟩
    cases hσ with
    | refl | symm | trans => simp
    | @funcExt k f => match k, f with
      | 0, Language.ORing.Func.zero | 0, Language.ORing.Func.one
      | 2, Language.ORing.Func.add | 2, Language.ORing.Func.mul => simp [Language.Zero.zero, Language.One.one, Language.Add.add, Language.Mul.mul]
    | @relExt k r => match k, r with
      | 2, Language.ORing.Rel.eq | 2, Language.ORing.Rel.lt => simp [Language.Eq.eq, Language.LT.lt]

theorem peanoMinusOnlyPats_iff (p : Nat) :
    (∃ P ∈ peanoMinusOnlyPats, p = P.val) ↔
      p ∈ ([ PeanoMinus.Axiom.addZero, PeanoMinus.Axiom.addAssoc, PeanoMinus.Axiom.addComm,
        PeanoMinus.Axiom.addEqOfLt, PeanoMinus.Axiom.zeroLe, PeanoMinus.Axiom.zeroLtOne,
        PeanoMinus.Axiom.oneLeOfZeroLt, PeanoMinus.Axiom.addLtAdd, PeanoMinus.Axiom.mulZero,
        PeanoMinus.Axiom.mulOne, PeanoMinus.Axiom.mulAssoc, PeanoMinus.Axiom.mulComm,
        PeanoMinus.Axiom.mulLtMul, PeanoMinus.Axiom.distr, PeanoMinus.Axiom.ltIrrefl,
        PeanoMinus.Axiom.ltTrans, PeanoMinus.Axiom.ltTri ].map (fun σ : ArithmeticSentence => (⌜σ⌝ : Nat))) := by
  have hquote : peanoMinusOnlyPats.map CodePat.val =
      [ PeanoMinus.Axiom.addZero, PeanoMinus.Axiom.addAssoc, PeanoMinus.Axiom.addComm,
        PeanoMinus.Axiom.addEqOfLt, PeanoMinus.Axiom.zeroLe, PeanoMinus.Axiom.zeroLtOne,
        PeanoMinus.Axiom.oneLeOfZeroLt, PeanoMinus.Axiom.addLtAdd, PeanoMinus.Axiom.mulZero,
        PeanoMinus.Axiom.mulOne, PeanoMinus.Axiom.mulAssoc, PeanoMinus.Axiom.mulComm,
        PeanoMinus.Axiom.mulLtMul, PeanoMinus.Axiom.distr, PeanoMinus.Axiom.ltIrrefl,
        PeanoMinus.Axiom.ltTrans, PeanoMinus.Axiom.ltTri ].map (fun σ : ArithmeticSentence => (⌜σ⌝ : Nat)) := by
    conv_lhs =>
      dsimp only [peanoMinusOnlyPats, List.map]
      simp only [pAll3_val, pAll2_val, pAll_val, pExs_val, pAnd_val, pOr_val, pLe_val,
        pEq_val, pNEq_val, pLt_val, pNLt_val, pAdd_val, pMul_val, pZero_val, pOne_val, pBvar_val]
    conv_rhs =>
      dsimp only [List.map, PeanoMinus.Axiom.addZero, PeanoMinus.Axiom.addAssoc, PeanoMinus.Axiom.addComm,
        PeanoMinus.Axiom.addEqOfLt, PeanoMinus.Axiom.zeroLe, PeanoMinus.Axiom.zeroLtOne,
        PeanoMinus.Axiom.oneLeOfZeroLt, PeanoMinus.Axiom.addLtAdd, PeanoMinus.Axiom.mulZero,
        PeanoMinus.Axiom.mulOne, PeanoMinus.Axiom.mulAssoc, PeanoMinus.Axiom.mulComm,
        PeanoMinus.Axiom.mulLtMul, PeanoMinus.Axiom.distr, PeanoMinus.Axiom.ltIrrefl,
        PeanoMinus.Axiom.ltTrans, PeanoMinus.Axiom.ltTri,
        Semiformula.bexsLTSucc, Semiformula.bexsLT, FFL.FirstOrder.bexs]
      simp only [sf_imp, sf_neg_and, cq_le, cq_eq, cq_neq, cq_lt, cq_nlt,
        Sentence.quote_all, Sentence.quote_ex, Sentence.quote_and, Sentence.quote_or,
        Semiterm.empty_quote_bShift, cquote_zero, cquote_one, cquote_add, cquote_mul,
        cquote_bvar0, cquote_bvar1, cquote_bvar2, termBShift_bvar0_add_one]
  rw [← hquote]; simp [_root_.eq_comm]

private theorem mem_ofList_delta1_nat :
    ∀ (l : List ArithmeticSentence) (p : Nat),
      Nat ⊧/![p] (Theory.Δ₁.ofList l).ch.val ↔ ∃ σ ∈ l, p = (⌜σ⌝ : Nat)
  | [], p => by
    change Nat ⊧/![p] (⊥ : Semisentence ℒₒᵣ 1) ↔ _
    simp
  | φ :: tl, p => by
    change Nat ⊧/![p] ((Theory.Δ₁.singleton φ).ch ⋎ (Theory.Δ₁.ofList tl).ch).val ↔ _
    simp only [Bounding.HierarchySymbol.Semiformula.val_or,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq]
    have hs : Nat ⊧/![p] (Theory.Δ₁.singleton φ).ch.val ↔ p = (⌜φ⌝ : Nat) := by
      simp [Sentence.quote_eq_encode_nat]
    have htl := mem_ofList_delta1_nat tl p
    change (Nat ⊧/![p] (Theory.Δ₁.singleton φ).ch.val ∨ Nat ⊧/![p] (Theory.Δ₁.ofList tl).ch.val) ↔ _
    rw [hs, htl]; simp [List.mem_cons, exists_eq_or_imp]

def isEqAxiomAST : PrimrecAST := matchAnyPatAST eqAxiomPats
open Classical in
@[simp] theorem evalAST_isEqAxiomAST (p : Nat) :
    evalAST isEqAxiomAST p = (decide (∃ σ ∈ (𝗘𝗤 ℒₒᵣ : ArithmeticTheory), p = (⌜σ⌝ : Nat))).toNat :=
  (evalAST_matchAnyPatAST eqAxiomPats p).trans (decide_toNat_congr (eqAxiomPats_iff p))

def mkOrPredAST (a b : PrimrecAST) : PrimrecAST := or2AST a b
open Classical in
theorem evalAST_mkOrPredAST {P Q R : Nat → Prop} {dP : ∀ p, Decidable (P p)} {dQ : ∀ p, Decidable (Q p)}
    (a b : PrimrecAST)
    (ha : ∀ p, evalAST a p = (@decide (P p) (dP p)).toNat)
    (hb : ∀ p, evalAST b p = (@decide (Q p) (dQ p)).toNat)
    (hiff : ∀ p, R p ↔ P p ∨ Q p) (p : Nat) :
    evalAST (mkOrPredAST a b) p = (decide (R p)).toNat := by
  simp only [mkOrPredAST, evalAST_comp, evalAST_orBoolAST, evalAST_pair, ha, hb, Nat.unpair_pair, toNat_or_eq]
  exact decide_toNat_congr (hiff p).symm

def peanoMinusOnlyAST : PrimrecAST := matchAnyPatAST peanoMinusOnlyPats
open Classical in
theorem evalAST_peanoMinusOnlyAST (p : Nat) :
    evalAST peanoMinusOnlyAST p = (decide (∃ P ∈ peanoMinusOnlyPats, p = P.val)).toNat :=
  evalAST_matchAnyPatAST peanoMinusOnlyPats p
def isPeanoMinusAxiomAST : PrimrecAST := mkOrPredAST isEqAxiomAST peanoMinusOnlyAST

open Classical in
@[simp] theorem evalAST_isPeanoMinusAxiomAST (p : Nat) :
    evalAST isPeanoMinusAxiomAST p = (decide (p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := Nat))).toNat := by
  refine evalAST_mkOrPredAST isEqAxiomAST peanoMinusOnlyAST evalAST_isEqAxiomAST
    evalAST_peanoMinusOnlyAST (fun q => ?_) p
  have hmem : q ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := Nat) ↔ ∃ σ ∈ 𝗣𝗔⁻, q = (⌜σ⌝ : Nat) := by
    change Nat ⊧/![q] (Theory.Δ₁.ofList PeanoMinus.finite.toFinset.toList).ch.val ↔ _
    rw [mem_ofList_delta1_nat]; simp
  rw [hmem, peanoMinusOnlyPats_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    cases hσ
    case equal => exact Or.inl ⟨σ, by assumption, rfl⟩
    all_goals exact Or.inr (List.mem_map.mpr ⟨_, by simp only [List.mem_cons, true_or, or_true], rfl⟩)
  · rintro (⟨σ, hσ, rfl⟩ | hp)
    · exact ⟨σ, .equal σ hσ, rfl⟩
    · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, hσ, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.addZero, .addAssoc, .addComm, .addEqOfLt, .zeroLe, .zeroLtOne, .oneLeOfZeroLt,
        .addLtAdd, .mulZero, .mulOne, .mulAssoc, .mulComm, .mulLtMul, .distr, .ltIrrefl, .ltTrans, .ltTri]
attribute [irreducible] mkOrPredAST isEqAxiomAST peanoMinusOnlyAST isPeanoMinusAxiomAST

def mkIndBodyValAST (sub1 zC addC bvC oneC impC allC : PrimrecAST) : PrimrecAST :=
  let s0 := PrimrecAST.comp sub1 (.pair zC idAST)
  let s1 := PrimrecAST.comp sub1 (.pair (.comp addC (.pair (.comp bvC .zero) oneC)) idAST)
  .comp impC (.pair s0 (.comp impC (.pair (.comp allC (.comp impC (.pair idAST s1))) allC)))

theorem evalAST_mkIndBodyValAST (sub1 zC addC bvC oneC impC allC : PrimrecAST)
    (hs1 : ∀ t p, evalAST sub1 (Nat.pair t p) = (Bootstrapping.substs1 ℒₒᵣ t p : Nat))
    (hz : ∀ n, evalAST zC n = (𝟎 : Nat)) (hadd : ∀ x y, evalAST addC (Nat.pair x y) = (x ^+ y : Nat))
    (hbv : ∀ z, evalAST bvC z = (^#z : Nat)) (hone : ∀ n, evalAST oneC n = (𝟏 : Nat))
    (himp : ∀ p q, evalAST impC (Nat.pair p q) = (Bootstrapping.imp ℒₒᵣ p q : Nat))
    (hall : ∀ p, evalAST allC p = (^∀ p : Nat)) (k : Nat) :
    evalAST (mkIndBodyValAST sub1 zC addC bvC oneC impC allC) k = (indBodyVal k : Nat) := by
  have hc0 : (substCode (‘0’ : ArithmeticSemiterm Nat 0) : Nat) = (?[(𝟎 : Nat)] : Nat) := by
    rw [substCode_eq]; simp [Bootstrapping.Arithmetic.zero, qqFuncN_eq_qqFunc]
  have hc1 : (substCode (‘#0 + 1’ : ArithmeticSemiterm Nat 1) : Nat) = (?[((^#(0 : Nat) : Nat) ^+ (𝟏 : Nat))] : Nat) := by
    rw [substCode_eq]; simp [Bootstrapping.Arithmetic.one, qqFuncN_eq_qqFunc]
  simp [mkIndBodyValAST, hs1, hz, hadd, hbv, hone, himp, hall, indBodyVal, Bootstrapping.substs1, hc0, hc1]

def indBodyValAST : PrimrecAST :=
  mkIndBodyValAST substs1CodeAST qqZeroAST qqAddAST qqBvarAST qqOneAST impCodeAST qqAllAST
@[simp] theorem evalAST_indBodyValAST (k : Nat) : evalAST indBodyValAST k = (indBodyVal k : Nat) :=
  evalAST_mkIndBodyValAST substs1CodeAST qqZeroAST qqAddAST qqBvarAST qqOneAST impCodeAST qqAllAST
    evalAST_substs1CodeAST evalAST_qqZeroAST evalAST_qqAddAST evalAST_qqBvarAST evalAST_qqOneAST
    evalAST_impCodeAST evalAST_qqAllAST k
attribute [irreducible] mkIndBodyValAST indBodyValAST

def mkIsInductionAxiomAST (sub fv sf indB alls uf sh bvF : PrimrecAST) : PrimrecAST :=
  let p := PrimrecAST.comp .left .left; let m := PrimrecAST.comp .right .left; let b := PrimrecAST.right
  let s := PrimrecAST.comp sub (.pair (.comp fv m) b)
  let checkK := PrimrecAST.comp (boundedExsAST (and2AST (.comp sf (.pair (constAST 1) .right))
    (eq2AST .left (.comp indB .right)))) (.pair s (.comp .succ s))
  let checkB := PrimrecAST.comp (boundedExsAST (and2AST (eq2AST p (.comp alls (.pair b m)))
    (and2AST (.comp uf b) (and2AST (eq2AST (.comp sh b) b)
      (and2AST (eq2AST (.comp bvF b) m) checkK))))) (.pair idAST (.comp .succ .left))
  .comp (boundedExsAST checkB) (.pair idAST (.comp .succ idAST))

open Classical in
theorem evalAST_mkIsInductionAxiomAST (sub fv sf indB alls uf sh bvF : PrimrecAST)
    (hsub : ∀ w p, evalAST sub (Nat.pair w p) = (Bootstrapping.subst ℒₒᵣ w p : Nat))
    (hfv : ∀ m, evalAST fv m = (fvarVec m : Nat))
    (hsf : ∀ n p, evalAST sf (Nat.pair n p) = (decide (IsSemiformula (V := Nat) ℒₒᵣ n p)).toNat)
    (hindB : ∀ k, evalAST indB k = (indBodyVal k : Nat))
    (halls : ∀ p k, evalAST alls (Nat.pair p k) = (qqAlls p k : Nat))
    (huf : ∀ p, evalAST uf p = (decide (IsUFormula (V := Nat) ℒₒᵣ p)).toNat)
    (hsh : ∀ p, evalAST sh p = (Bootstrapping.shift ℒₒᵣ p : Nat))
    (hbv : ∀ p, evalAST bvF p = (bv ℒₒᵣ p : Nat)) (p : Nat) :
    evalAST (mkIsInductionAxiomAST sub fv sf indB alls uf sh bvF) p =
      (decide (InductionR (V := Nat) (fun _ => True) p)).toNat := by
  simp only [mkIsInductionAxiomAST, evalAST_comp, evalAST_pair, evalAST_idAST, evalAST_succ,
    evalAST_boundedExsAST, evalAST_andBoolAST, evalAST_eqAST, evalAST_left, evalAST_right,
    halls, huf, hsh, hbv, hsub, hfv, hsf, evalAST_constAST, hindB, Nat.unpair_pair,
    toNat_and_eq, toNat_ne_zero_iff]
  apply decide_toNat_congr
  simp only [InductionR, foundation_le_iff_nat_le]
  exact ⟨fun ⟨m, hm, b, hb, hpq, hu, hs, hb', K, hK, hKsf, hKind⟩ =>
      ⟨m, Nat.le_of_lt_succ hm, b, Nat.le_of_lt_succ hb, hpq, hu, hs, hb', K, Nat.le_of_lt_succ hK, hKsf, trivial, hKind⟩,
    fun ⟨m, hm, b, hb, hpq, hu, hs, hb', K, hK, hKsf, _, hKind⟩ =>
      ⟨m, Nat.lt_succ_of_le hm, b, Nat.lt_succ_of_le hb, hpq, hu, hs, hb', K, Nat.lt_succ_of_le hK, hKsf, hKind⟩⟩

def isInductionAxiomAST : PrimrecAST :=
  mkIsInductionAxiomAST substCodeAST fvarVecAST isSemiformulaAST indBodyValAST qqAllsAST
    isUFormulaAST shiftCodeAST bvAST
open Classical in
@[simp] theorem evalAST_isInductionAxiomAST (p : Nat) :
    evalAST isInductionAxiomAST p = (decide (InductionR (V := Nat) (fun _ => True) p)).toNat :=
  evalAST_mkIsInductionAxiomAST substCodeAST fvarVecAST isSemiformulaAST indBodyValAST qqAllsAST
    isUFormulaAST shiftCodeAST bvAST evalAST_substCodeAST evalAST_fvarVecAST evalAST_isSemiformulaAST
    evalAST_indBodyValAST evalAST_qqAllsAST evalAST_isUFormulaAST evalAST_shiftCodeAST evalAST_bvAST p

def isPeanoAxiomAST : PrimrecAST := mkOrPredAST isPeanoMinusAxiomAST isInductionAxiomAST
open Classical in
@[simp] theorem evalAST_isPeanoAxiomAST (p : Nat) :
    evalAST isPeanoAxiomAST p = (decide (p ∈ Peano.Δ₁Class (V := Nat))).toNat :=
  evalAST_mkOrPredAST isPeanoMinusAxiomAST isInductionAxiomAST evalAST_isPeanoMinusAxiomAST
    evalAST_isInductionAxiomAST (fun _ => Peano.mem_Δ₁Class_iff) p
attribute [irreducible] mkIsInductionAxiomAST isInductionAxiomAST isPeanoAxiomAST

def mkCheckDerivationAST
    (fset ins fst bit neg ver andC orC allC exsC free setSh sTerm sub1 subSet axmChk : PrimrecAST) : PrimrecAST :=
  let d := PrimrecAST.left; let hist := PrimrecAST.right
  let u := PrimrecAST.comp predAST d; let s := PrimrecAST.comp .left u; let r := PrimrecAST.comp .right u
  let tag := PrimrecAST.comp .left r; let a := PrimrecAST.comp .right r
  let memS (x : PrimrecAST) := eq2AST (.comp bit (.pair s x)) (constAST 1)
  let derivOf (dp seq : PrimrecAST) := and2AST (eq2AST (.comp fst dp) seq) (.comp listGetD0AST (.pair hist dp))
  let insS (x seq : PrimrecAST) := PrimrecAST.comp ins (.pair x seq)
  let a1 := PrimrecAST.comp .left a; let a2 := PrimrecAST.comp .right a
  let a21 := PrimrecAST.comp .left a2; let a22 := PrimrecAST.comp .right a2
  strongRec1AST (iteAST d (and2AST (.comp fset s) (dispatchTagAST tag
    [ and2AST (memS a) (memS (.comp neg a)),
      and2AST (eq2AST a .zero) (memS ver),
      and2AST (memS (.comp andC (.pair a1 a21)))
        (and2AST (derivOf (.comp .left a22) (insS a1 s)) (derivOf (.comp .right a22) (insS a21 s))),
      and2AST (memS (.comp orC (.pair a1 a21))) (derivOf a22 (insS a1 (insS a21 s))),
      and2AST (memS (.comp allC a1)) (derivOf a2 (insS (.comp free a1) (.comp setSh s))),
      and2AST (memS (.comp exsC a1))
        (and2AST (.comp sTerm (.pair .zero a21)) (derivOf a22 (insS (.comp sub1 (.pair a21 a1)) s))),
      and2AST (.comp subSet (.pair (.comp fst a) s)) (.comp listGetD0AST (.pair hist a)),
      and2AST (eq2AST s (.comp setSh (.comp fst a))) (.comp listGetD0AST (.pair hist a)),
      and2AST (derivOf a21 (insS a1 s)) (derivOf a22 (insS (.comp neg a1) s)),
      and2AST (memS a) (.comp axmChk a) ])) .zero)

def derivRuleProp (T : ArithmeticTheory) [T.Δ₁] (s tag a : Nat) : Prop :=
  match tag with
  | 0 => a ∈ s ∧ Bootstrapping.neg ℒₒᵣ a ∈ s
  | 1 => 0 = a ∧ (^⊤ : Nat) ∈ s
  | 2 => ∃ p q dp dq, Nat.pair p (Nat.pair q (Nat.pair dp dq)) = a ∧ (p ^⋏ q : Nat) ∈ s ∧
      DerivationOf (V := Nat) T dp (insert p s) ∧ DerivationOf (V := Nat) T dq (insert q s)
  | 3 => ∃ p q dpq, Nat.pair p (Nat.pair q dpq) = a ∧ (p ^⋎ q : Nat) ∈ s ∧
      DerivationOf (V := Nat) T dpq (insert p (insert q s))
  | 4 => ∃ p dp, Nat.pair p dp = a ∧ (^∀ p : Nat) ∈ s ∧
      DerivationOf (V := Nat) T dp (insert (Bootstrapping.free ℒₒᵣ p) (Bootstrapping.setShift ℒₒᵣ s))
  | 5 => ∃ p t dp, Nat.pair p (Nat.pair t dp) = a ∧ (^∃ p : Nat) ∈ s ∧ IsTerm (V := Nat) ℒₒᵣ t ∧
      DerivationOf (V := Nat) T dp (insert (Bootstrapping.substs1 ℒₒᵣ t p) s)
  | 6 => fstIdx a ⊆ s ∧ Bootstrapping.Derivation (V := Nat) T a
  | 7 => s = Bootstrapping.setShift ℒₒᵣ (fstIdx a) ∧ Bootstrapping.Derivation (V := Nat) T a
  | 8 => ∃ p d1 d2, Nat.pair p (Nat.pair d1 d2) = a ∧
      DerivationOf (V := Nat) T d1 (insert p s) ∧ DerivationOf (V := Nat) T d2 (insert (Bootstrapping.neg ℒₒᵣ p) s)
  | 9 => a ∈ s ∧ a ∈ T.Δ₁Class (V := Nat)
  | _ => False

theorem derivation_succ_iff {T : ArithmeticTheory} [T.Δ₁] (s tag a : Nat) :
    Bootstrapping.Derivation (V := Nat) T (Nat.pair s (Nat.pair tag a) + 1) ↔
      IsFormulaSet (V := Nat) ℒₒᵣ s ∧ derivRuleProp T s tag a := by
  have hinj : ∀ s' t' a' : Nat, Nat.pair s (Nat.pair tag a) + 1 = Nat.pair s' (Nat.pair t' a') + 1 ↔
      s' = s ∧ tag = t' ∧ a' = a := fun s' t' a' =>
    ⟨fun h => by
      have h1 := congrArg Nat.unpair (Nat.succ.inj h); simp only [Nat.unpair_pair] at h1
      have h2 := congrArg Nat.unpair (congrArg Prod.snd h1); simp only [Nat.unpair_pair] at h2
      exact ⟨(congrArg Prod.fst h1).symm, congrArg Prod.fst h2, (congrArg Prod.snd h2).symm⟩,
     fun ⟨hs, ht, ha⟩ => by subst hs ht ha; rfl⟩
  rw [Derivation.case_iff, show (fstIdx (Nat.pair s (Nat.pair tag a) + 1 : Nat) : Nat) = s by simp [Nat.natToList]]
  refine and_congr_right fun _ => ?_
  simp only [axL, verumIntro, andIntro, orIntro, allIntro, exsIntro, wkRule, shiftRule, cutRule, axm,
    nat_pair_eq, hinj]
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [derivRuleProp]
  | k + 10 => simp [derivRuleProp, show ∀ n : Nat, k + 10 ≠ n → ¬ (k + 10 = n) from fun _ h => h]

private theorem one_bne_zero_and (x : Nat) : ((1 != 0) && (x != 0)) = (x != 0) := rfl
private theorem false_bne_zero_and (x : Nat) : ((0 != 0) && (x != 0)) = false := rfl

open Classical in
theorem evalAST_mkCheckDerivationAST {T : ArithmeticTheory} [T.Δ₁]
    (fset ins fst bit neg ver andC orC allC exsC free setSh sTerm sub1 subSet axmChk : PrimrecAST)
    (hfset : ∀ s, evalAST fset s = (decide (IsFormulaSet (V := Nat) ℒₒᵣ s)).toNat)
    (hins : ∀ x s, evalAST ins (Nat.pair x s) = (insert x s : Nat))
    (hfst : ∀ d, evalAST fst d = (fstIdx d : Nat))
    (hbit : ∀ n, evalAST bit n = (n.unpair.1 / Nat.pow 2 n.unpair.2) % 2)
    (hneg : ∀ p, evalAST neg p = (Bootstrapping.neg ℒₒᵣ p : Nat))
    (hver : ∀ n, evalAST ver n = (^⊤ : Nat))
    (hand : ∀ p q, evalAST andC (Nat.pair p q) = (p ^⋏ q : Nat))
    (hor : ∀ p q, evalAST orC (Nat.pair p q) = (p ^⋎ q : Nat))
    (hall : ∀ p, evalAST allC p = (^∀ p : Nat))
    (hexs : ∀ p, evalAST exsC p = (^∃ p : Nat))
    (hfree : ∀ p, evalAST free p = (Bootstrapping.free ℒₒᵣ p : Nat))
    (hsetSh : ∀ s, evalAST setSh s = (Bootstrapping.setShift ℒₒᵣ s : Nat))
    (hsTerm : ∀ n t, evalAST sTerm (Nat.pair n t) = (decide (IsSemiterm (V := Nat) ℒₒᵣ n t)).toNat)
    (hsub1 : ∀ t p, evalAST sub1 (Nat.pair t p) = (Bootstrapping.substs1 ℒₒᵣ t p : Nat))
    (hsubSet : ∀ s1 s2, evalAST subSet (Nat.pair s1 s2) = (decide ((s1 : Nat) ⊆ (s2 : Nat))).toNat)
    (haxm : ∀ p, evalAST axmChk p = (decide (p ∈ T.Δ₁Class (V := Nat))).toNat)
    (d : Nat) :
    evalAST (mkCheckDerivationAST fset ins fst bit neg ver andC orC allC exsC free setSh sTerm sub1 subSet axmChk) d =
      (decide (Bootstrapping.Derivation (V := Nat) T d)).toNat := by
  let recAST := mkCheckDerivationAST fset ins fst bit neg ver andC orC allC exsC free setSh sTerm sub1 subSet axmChk
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [eval_rec1 (f := recAST) rfl, evalAST_iteAST]
    cases d with
    | zero =>
      simp only [evalAST_left, Nat.unpair_pair, ↓reduceIte, evalAST_zero]
      exact zero_eq_decide_toNat (by
        rw [Derivation.case_iff]; rintro ⟨_, h⟩
        rcases h with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
          ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;>
          simp [axL, verumIntro, andIntro, orIntro, allIntro, exsIntro, wkRule, shiftRule, cutRule, axm] at h)
    | succ m =>
      have hrhs : Bootstrapping.Derivation (V := Nat) T (m + 1) ↔
          IsFormulaSet (V := Nat) ℒₒᵣ m.unpair.1 ∧ derivRuleProp T m.unpair.1 m.unpair.2.unpair.1 m.unpair.2.unpair.2 := by
        conv_lhs => rw [show m + 1 = Nat.pair m.unpair.1 (Nat.pair m.unpair.2.unpair.1 m.unpair.2.unpair.2) + 1 by simp]
        exact derivation_succ_iff _ _ _
      simp only [evalAST_left, Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, evalAST_comp,
        evalAST_andBoolAST, evalAST_pair, hfset, evalAST_predAST, Nat.add_sub_cancel]
      by_cases hfs : IsFormulaSet (V := Nat) ℒₒᵣ m.unpair.1
      · simp only [hfs, decide_true, Bool.toNat_true, one_bne_zero_and,
          evalAST_dispatchTagAST, evalAST_comp, evalAST_left, evalAST_right, evalAST_predAST,
          Nat.unpair_pair, Nat.add_sub_cancel]
        have ha : m.unpair.2.unpair.2 < m + 1 :=
          Nat.lt_of_le_of_lt (Nat.unpair_right_le _) (Nat.lt_succ_of_le (Nat.unpair_right_le m))
        have ha2 : m.unpair.2.unpair.2.unpair.2 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) ha
        have ha21 : m.unpair.2.unpair.2.unpair.2.unpair.1 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) ha2
        have ha22 : m.unpair.2.unpair.2.unpair.2.unpair.2 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) ha2
        have ha221 : m.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_left_le _) ha22
        have ha222 : m.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 < m + 1 := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) ha22
        have hget (x : Nat) (hx : x < m + 1) :
            evalAST listGetD0AST (Nat.pair (listCode ((List.range (m + 1)).map (evalAST recAST))) x) =
              (decide (Bootstrapping.Derivation (V := Nat) T x)).toNat := by
          rw [evalAST_listGetD0AST, hist_getD (f := evalAST recAST) hx, ih x hx]
        have hmem_simp : ∀ u x : Nat, decide ((u / Nat.pow 2 x) % 2 = 1) = decide (x ∈ u) := fun u x =>
          decide_eq_decide.mpr (bitTest_eq_one_iff_mem u x)
        rcases htag : m.unpair.2.unpair.1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
        · conv_lhs => simp only [List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST, evalAST_eqAST,
            hbit, hneg, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST, evalAST_constAST,
            Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp, toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp [hfs, derivRuleProp]
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hbit, hver, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            evalAST_zero, evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp,
            toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp [hfs, derivRuleProp, _root_.eq_comm]
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hbit, hand, hfst, hins, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp, hget _ ha221, hget _ ha222,
            toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp only [hfs, true_and, derivRuleProp, DerivationOf]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨_, _, _, _, by simp, h1, h2, h3⟩,
            fun ⟨_, _, _, _, haeq, h1, h2, h3⟩ => by rw [← haeq]; simpa only [Nat.unpair_pair] using ⟨h1, h2, h3⟩⟩
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hbit, hor, hfst, hins, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp, hget _ ha22,
            toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp only [hfs, true_and, derivRuleProp, DerivationOf]
          exact ⟨fun ⟨h1, h2⟩ => ⟨_, _, _, by simp, h1, h2⟩,
            fun ⟨_, _, _, haeq, h1, h2⟩ => by rw [← haeq]; simpa only [Nat.unpair_pair] using ⟨h1, h2⟩⟩
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hbit, hall, hfst, hins, hfree, hsetSh, evalAST_pair, evalAST_left, evalAST_right,
            evalAST_predAST, evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp, hget _ ha2,
            toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp only [hfs, true_and, derivRuleProp, DerivationOf]
          exact ⟨fun ⟨h1, h2⟩ => ⟨_, _, by simp, h1, h2⟩,
            fun ⟨_, _, haeq, h1, h2⟩ => by rw [← haeq]; simpa only [Nat.unpair_pair] using ⟨h1, h2⟩⟩
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hbit, hexs, hsTerm, hfst, hins, hsub1, evalAST_pair, evalAST_left, evalAST_right,
            evalAST_predAST, evalAST_zero, evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp,
            hget _ ha22, toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp only [hfs, true_and, derivRuleProp, DerivationOf, IsTerm]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨_, _, _, by simp, h1, h2, h3⟩,
            fun ⟨_, _, _, haeq, h1, h2, h3⟩ => by rw [← haeq]; simpa only [Nat.unpair_pair] using ⟨h1, h2, h3⟩⟩
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            hsubSet, hfst, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            Nat.unpair_pair, Nat.add_sub_cancel, hget _ ha, toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp [hfs, derivRuleProp]
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hsetSh, hfst, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            Nat.unpair_pair, Nat.add_sub_cancel, hget _ ha, toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp [hfs, derivRuleProp]
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hfst, hins, hneg, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            Nat.unpair_pair, Nat.add_sub_cancel, hget _ ha21, hget _ ha22, toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp only [hfs, true_and, derivRuleProp, DerivationOf]
          exact ⟨fun ⟨h1, h2⟩ => ⟨_, _, _, by simp, h1, h2⟩,
            fun ⟨_, _, _, haeq, h1, h2⟩ => by rw [← haeq]; simpa only [Nat.unpair_pair] using ⟨h1, h2⟩⟩
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalAST_comp, evalAST_andBoolAST,
            evalAST_eqAST, hbit, haxm, evalAST_pair, evalAST_left, evalAST_right, evalAST_predAST,
            evalAST_constAST, Nat.unpair_pair, Nat.add_sub_cancel, hmem_simp, toNat_and_eq, bne_zero_toNat_decide]
          apply decide_toNat_congr; rw [hrhs, htag]; simp [hfs, derivRuleProp]
        · conv_lhs => simp only [List.getElem?_cons_succ, List.getElem?_nil, bne_self_eq_false, Bool.toNat_false]
          exact zero_eq_decide_toNat (by rw [hrhs, htag]; simp [derivRuleProp])
      · simp only [hfs, decide_false, Bool.toNat_false, false_bne_zero_and, Bool.toNat_false]
        exact zero_eq_decide_toNat (fun h => hfs (hrhs.mp h).1)

def checkDerivationPeanoAST : PrimrecAST :=
  mkCheckDerivationAST isFormulaSetAST hfsInsertAST fstIdxAST bitTestAST negCodeAST qqVerumAST
    qqAndAST qqOrAST qqAllAST qqExsAST freeCodeAST setShiftCodeAST isSemitermAST substs1CodeAST
    hfsSubsetAST isPeanoAxiomAST

open Classical in
@[simp] theorem evalAST_checkDerivationPeanoAST (d : Nat) :
    evalAST checkDerivationPeanoAST d = (decide (Bootstrapping.Derivation (V := Nat) Peano d)).toNat :=
  evalAST_mkCheckDerivationAST (T := Peano) isFormulaSetAST hfsInsertAST fstIdxAST bitTestAST negCodeAST qqVerumAST
    qqAndAST qqOrAST qqAllAST qqExsAST freeCodeAST setShiftCodeAST isSemitermAST substs1CodeAST
    hfsSubsetAST isPeanoAxiomAST evalAST_isFormulaSetAST evalAST_hfsInsertAST evalAST_fstIdxAST
    evalAST_bitTestAST evalAST_negCodeAST evalAST_qqVerumAST evalAST_qqAndAST evalAST_qqOrAST
    evalAST_qqAllAST evalAST_qqExsAST evalAST_freeCodeAST evalAST_setShiftCodeAST evalAST_isSemitermAST
    evalAST_substs1CodeAST evalAST_hfsSubsetAST evalAST_isPeanoAxiomAST d
attribute [irreducible] mkCheckDerivationAST checkDerivationPeanoAST

def mkCheckProofAST (deriv : PrimrecAST) : PrimrecAST :=
  iteAST .left (and2AST (eq2AST (.comp .left (.comp predAST .left)) (.comp pow2AST .right))
    (.comp deriv .left)) .zero

open Classical in
theorem evalAST_mkCheckProofAST {T : ArithmeticTheory} [T.Δ₁] (deriv : PrimrecAST)
    (hderiv : ∀ d, evalAST deriv d = (decide (Bootstrapping.Derivation (V := Nat) T d)).toNat) (d φ : Nat) :
    evalAST (mkCheckProofAST deriv) (Nat.pair d φ) = (decide (Bootstrapping.Proof (V := Nat) T d φ)).toNat := by
  have hsing : ({φ} : Nat) = Nat.pow 2 φ := by
    rw [singleton_eq_insert, emptyset_def, Bootstrapping.nat_insert_eq, Nat.zero_div, Nat.zero_mod]
    simp [Nat.pow_eq]
  unfold mkCheckProofAST
  cases d with
  | zero =>
    simp only [evalAST_iteAST, evalAST_left, Nat.unpair_pair, ↓reduceIte, evalAST_zero]
    exact zero_eq_decide_toNat (by
      rintro ⟨h, _⟩; rw [hsing] at h
      have hp : 0 < 2 ^ φ := Nat.pow_pos (by omega)
      simp [fstIdx, PNP.ArithmeticCoding.pi_one_nat, Nat.pow_eq] at h; omega)
  | succ m =>
    simp only [evalAST_iteAST, evalAST_pair, evalAST_left, evalAST_right, evalAST_comp, evalAST_andBoolAST,
      evalAST_eqAST, evalAST_predAST, evalAST_pow2AST, hderiv, Nat.unpair_pair, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel, toNat_and_eq]
    exact decide_toNat_congr (by simp [Bootstrapping.Proof, Bootstrapping.DerivationOf, hsing,
      show (fstIdx (m + 1 : Nat) : Nat) = m.unpair.1 by simp [Nat.natToList]])

def checkProofPeanoAST : PrimrecAST := mkCheckProofAST checkDerivationPeanoAST

open Classical in
@[simp] theorem evalAST_checkProofPeanoAST (d φ : Nat) :
    evalAST checkProofPeanoAST (Nat.pair d φ) = (decide (Bootstrapping.Proof (V := Nat) Peano d φ)).toNat :=
  evalAST_mkCheckProofAST (T := Peano) checkDerivationPeanoAST evalAST_checkDerivationPeanoAST d φ

def checkProofPeanoNat (d φ : Nat) : Bool := evalAST checkProofPeanoAST (Nat.pair d φ) == 1

theorem checkProofPeanoNat_primrec : Primrec₂ checkProofPeanoNat :=
  Primrec.beq.comp ((evalAST_primrec checkProofPeanoAST).comp₂ Primrec₂.natPair) (Primrec.const 1)

def checkProofPeanoCode : Nat.Partrec.Code := compileAST checkProofPeanoAST

theorem checkProofPeanoCode_sound : ImplementsTotal1 checkProofPeanoCode (evalAST checkProofPeanoAST) :=
  compileAST_sound checkProofPeanoAST

open Classical in
theorem checkProofPeanoCode_eval (d φ : Nat) :
    checkProofPeanoCode.eval (Nat.pair d φ) = Part.some (checkProofPeanoNat d φ).toNat := by
  rw [checkProofPeanoCode_sound, checkProofPeanoNat, evalAST_checkProofPeanoAST]
  by_cases hp : Bootstrapping.Proof (V := Nat) Peano d φ <;> simp [hp]

def checkProofBlueprint : FFL.FirstOrder.Arithmetic.PR.Blueprint 0 := toBlueprint checkProofPeanoAST
attribute [irreducible] mkCheckProofAST checkProofPeanoAST

open Classical in
@[simp] theorem checkProofPeanoNat_iff (d φ : Nat) :
    checkProofPeanoNat d φ = true ↔ FFL.FirstOrder.Arithmetic.Bootstrapping.Proof Peano d φ := by
  by_cases hp : Bootstrapping.Proof (V := Nat) Peano d φ <;>
    simp [checkProofPeanoNat, evalAST_checkProofPeanoAST, hp]

@[simp] theorem checkProofPeanoNat_eq_false_iff (d φ : Nat) :
    checkProofPeanoNat d φ = false ↔ ¬ FFL.FirstOrder.Arithmetic.Bootstrapping.Proof Peano d φ := by
  rw [← Bool.not_eq_true, checkProofPeanoNat_iff]
/-! ### Pure `PrimrecAST` Formula Code Builders for `#58` (`conditionalCodeAST`, `substNumeralAST`) & Bridges -/

def mkConditionalCodeAST (impC exsC : PrimrecAST) : PrimrecAST := .comp impC (.pair exsC idAST)
theorem evalAST_mkConditionalCodeAST (impC exsC : PrimrecAST)
    (himp : ∀ p q, evalAST impC (Nat.pair p q) = (Bootstrapping.imp ℒₒᵣ p q : Nat))
    (hexs : ∀ p, evalAST exsC p = (^∃ p : Nat)) (a : Nat) :
    evalAST (mkConditionalCodeAST impC exsC) a = Bootstrapping.imp ℒₒᵣ (qqExs a) a := by
  simp [mkConditionalCodeAST, himp, hexs]

def conditionalCodeAST : PrimrecAST := mkConditionalCodeAST impCodeAST qqExsAST
def conditionalCodeNat : Nat → Nat := evalAST conditionalCodeAST

theorem conditionalCodeNat_primrec : Primrec conditionalCodeNat := evalAST_primrec conditionalCodeAST

@[simp] theorem conditionalCodeNat_eq (a : Nat) :
    conditionalCodeNat a = Bootstrapping.imp ℒₒᵣ (qqExs a) a :=
  evalAST_mkConditionalCodeAST impCodeAST qqExsAST evalAST_impCodeAST evalAST_qqExsAST a
attribute [irreducible] mkConditionalCodeAST conditionalCodeAST

theorem conditionalCodeNat_encode (A : ArithmeticSemisentence 1) :
    conditionalCodeNat (Encodable.encode A) = (⌜PNP.EffectiveWitnessSearch.conditionalMatrix A⌝ : Nat) := by
  have h : ∀ B C : ArithmeticSemisentence 1, (⌜B 🡒 C⌝ : Nat) = Bootstrapping.imp ℒₒᵣ ⌜B⌝ ⌜C⌝ :=
    fun B C => by simp [Sentence.quote_eq]
  have h1 : ∀ {k : Nat} (hm : 1 ≤ k + 1),
      (A/[#(0 : Fin (k + 1))] : ArithmeticSemisentence (k + 1)) = Rew.castLE hm ▹ A :=
    fun hm => congrArg (· ▹ A) (by
      ext i
      · have hi := Fin.fin_one_eq_zero i
        subst hi
        simp
      · exact i.elim)
  have hce : PNP.EffectiveWitnessSearch.conditionalMatrix A = (Rew.castLE (by decide : 0 ≤ 1) ▹ (∃¹ A)) 🡒 A := by
    unfold PNP.EffectiveWitnessSearch.conditionalMatrix
    rw [h1 (by decide : 1 ≤ 1 + 1), h1 (by decide : 1 ≤ 0 + 1)]
    simp only [Rewriting.app_exs, Rew.q_castLE, Rew.castLe_eq_id, ReflectiveRewriting.id_app]
  have hq : (⌜(Rew.castLE (by decide : 0 ≤ 1) ▹ (∃¹ A) : ArithmeticSemisentence 1)⌝ : Nat) = ⌜∃¹ A⌝ := by
    have he : (Rew.emb : Rew ℒₒᵣ Empty 1 Nat 1).comp (Rew.castLE (by decide : 0 ≤ 1)) =
        (Rew.castLE (by decide : 0 ≤ 1)).comp (Rew.emb : Rew ℒₒᵣ Empty 0 Nat 0) := by
      ext i
      · exact i.elim0
      · exact i.elim
    simp only [Sentence.quote_def, Rewriting.emb, ← TransitiveRewriting.comp_app, he]
    rw [TransitiveRewriting.comp_app]; exact Semiformula.quote_castLE _ _
  rw [hce, h, hq, Sentence.quote_ex, Sentence.quote_eq_encode_nat, conditionalCodeNat_eq]

def mkSubstNumeralAST (sub1 numC : PrimrecAST) : PrimrecAST :=
  .comp sub1 (.pair (.comp numC .right) .left)
theorem evalAST_mkSubstNumeralAST (sub1 numC : PrimrecAST)
    (hs1 : ∀ t p, evalAST sub1 (Nat.pair t p) = (Bootstrapping.substs1 ℒₒᵣ t p : Nat))
    (hnum : ∀ x, evalAST numC x = (Bootstrapping.Arithmetic.numeral x : Nat)) (a n : Nat) :
    evalAST (mkSubstNumeralAST sub1 numC) (Nat.pair a n) = Bootstrapping.Arithmetic.substNumeral a n := by
  simp [mkSubstNumeralAST, hs1, hnum, Bootstrapping.Arithmetic.substNumeral, Bootstrapping.substs1]

def substNumeralAST : PrimrecAST := mkSubstNumeralAST substs1CodeAST numeralCodeAST
def substNumeralNat (a n : Nat) : Nat := evalAST substNumeralAST (Nat.pair a n)

theorem substNumeralNat_primrec : Primrec₂ substNumeralNat :=
  (evalAST_primrec substNumeralAST).comp₂ Primrec₂.natPair

@[simp] theorem substNumeralNat_eq (a n : Nat) :
    substNumeralNat a n = Bootstrapping.Arithmetic.substNumeral a n :=
  evalAST_mkSubstNumeralAST substs1CodeAST numeralCodeAST evalAST_substs1CodeAST evalAST_numeralCodeAST a n
attribute [irreducible] mkSubstNumeralAST substNumeralAST

theorem substNumeralNat_quote (A : ArithmeticSemisentence 1) (n : Nat) :
    substNumeralNat (⌜A⌝ : Nat) n = ⌜(A/[(↑n : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  rw [substNumeralNat_eq, PNP.EffectiveWitnessSearch.numeral_substitution_code]

theorem substNumeralNat_encode (A : ArithmeticSemisentence 1) (n : Nat) :
    substNumeralNat (Encodable.encode A) n = ⌜(A/[(↑n : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  rw [← Sentence.quote_eq_encode_nat, substNumeralNat_quote]

@[simp] theorem checkProofPeanoNat_candidate_iff (formula index : Nat) :
    checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1) = true ↔
      PNP.EffectiveWitnessSearch.Candidate formula index := by
  rw [checkProofPeanoNat_iff, substNumeralNat_eq]; rfl

@[simp] theorem checkProofPeanoNat_badCode_iff (m : Nat) :
    checkProofPeanoNat m (evalAST qqFalsumAST 0) = true ↔ PNP.FiniteObstruction.badCode m := by
  rw [checkProofPeanoNat_iff, evalAST_qqFalsumAST]; rfl

theorem quote_falsum_eq_thirteen : (⌜(⊥ : ArithmeticSentence)⌝ : Nat) = 13 := by
  rw [Sentence.quote_falsum]; simp [qqFalsum, nat_pair_eq]; rfl

@[simp] theorem checkProofPeanoNat_thirteen_iff (m : Nat) :
    checkProofPeanoNat m 13 = true ↔ PNP.FiniteObstruction.badCode m := by
  rw [checkProofPeanoNat_iff, PNP.FiniteObstruction.badCode, quote_falsum_eq_thirteen]

theorem conditionalCodeNat_quote (A : ArithmeticSemisentence 1) :
    conditionalCodeNat (⌜A⌝ : Nat) = (⌜PNP.EffectiveWitnessSearch.conditionalMatrix A⌝ : Nat) := by
  rw [Sentence.quote_eq_encode_nat, conditionalCodeNat_encode]

theorem conditionalCodeAST_sound : ImplementsTotal1 (compileAST conditionalCodeAST) conditionalCodeNat :=
  compileAST_sound conditionalCodeAST

theorem substNumeralAST_sound : ImplementsTotal1 (compileAST substNumeralAST) (evalAST substNumeralAST) :=
  compileAST_sound substNumeralAST

open Classical in
theorem checkProofBlueprint_eval_nat (d φ : Nat) :
    checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof Peano d φ := by
  rw [checkProofBlueprint, toBlueprint_resultDef_eval_nat, nat_pair_eq, evalAST_checkProofPeanoAST]
  by_cases hp : Bootstrapping.Proof (V := Nat) Peano d φ <;> simp [hp]

private theorem bool_eq_decide {b : Bool} {P : Prop} {dP : Decidable P} (h : b = true ↔ P) :
    b = @decide P dP := by
  cases b with
  | true => exact (decide_eq_true (h.mp rfl)).symm
  | false => exact (decide_eq_false (mt h.mpr Bool.noConfusion)).symm

open Classical in
theorem primrecPred_proof_peano :
    PrimrecPred (fun p : Nat × Nat => FFL.FirstOrder.Arithmetic.Bootstrapping.Proof Peano p.1 p.2) :=
  ⟨inferInstance, (checkProofPeanoNat_primrec.comp Primrec.fst Primrec.snd).of_eq fun ⟨d, φ⟩ =>
    bool_eq_decide (checkProofPeanoNat_iff d φ)⟩

theorem primrecRel_proof_peano :
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat) Peano) :=
  primrecPred_proof_peano

open Classical in
theorem primrecPred_candidate :
    PrimrecPred (fun p : Nat × Nat => PNP.EffectiveWitnessSearch.Candidate p.1 p.2) :=
  ⟨inferInstance,
    (checkProofPeanoNat_primrec.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (substNumeralNat_primrec.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).of_eq
      fun ⟨formula, index⟩ => bool_eq_decide (checkProofPeanoNat_candidate_iff formula index)⟩

open Classical in
theorem primrecPred_badCode : PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨inferInstance,
    (checkProofPeanoNat_primrec.comp Primrec.id (Primrec.const 13)).of_eq
      fun m => bool_eq_decide (checkProofPeanoNat_thirteen_iff m)⟩

end PNP.ComputablePeanoProof
