/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BaeldeLS18TenseOrdinalSyntaxCore
import PNP.BaeldeLS18HypersequentRulesAndSoundnessCore
import PNP.BaeldeLS18CompletenessAndCoNPCore

/-!
# Bounded and Exact Ordinal Completeness (`Prop 4.2` & `Prop 4.4`)

Formalization of Section 4 ordinal bounds and exact ordinal characterization for David Baelde,
Anthony Lick, and Sylvain Schmitz, *"A Hypersequent Calculus with Clusters for Tense Logic
over Ordinals"*, *FSTTCS 2018*, LIPIcs Vol. 122, pp. 15:1-15:19
(`doi:10.4230/LIPIcs.FSTTCS.2018.15`).

## Contents

1. **Order-Type Bounds, Periodic Failure Model, and Proposition 4.2 (`HK_t L_l.3 + (ord_alpha)`):**
   - Order-type monotonicity across all 13 rules (`applyRule_oType_le`) and embedding bound
     (`oType_le_of_embedding_frameLeOrd2`).
   - Explicit `Ord2Frame (oType H)` failure counter-model (`prop_3_13_ord2Frame_counterModel`),
     bounded soundness/validity (`derivable_bounded_sound`, `derivable_bounded_valid`), and
     bounded completeness (`prop_4_2_bounded_complete`, `prop_4_2_bounded_iff`).
2. **Order-Type Collapse and Proposition 4.4 (Exact Ordinal Validity `< w^2`):**
   - Every `WellOrderFrame` bounded by `bound : Ord2` is order-isomorphic to some `Ord2Below b`
     with `b <= bound` (`frameLeOrd2_iso_exists`).
   - Exact characterization `ValidAtOrd2 (k, m) phi` via `IsExactOrdTemplate k m phi`
     (`prop_4_4_exact_ord_iff`).
-/

set_option autoImplicit false

namespace PNP.BaeldeLS18

/-! ## Section 1: Order-Type Bounds, `Ord2Frame` Failure Model, and Proposition 4.2 -/

/-- Empty sequent used as padding in Proposition 4.4 hypersequent templates. -/
def emptySeq : Sequent := Sequent.mk [] [] []

private def cellHead_m4 : Cell -> Sequent | .seq s => s | .cluster h _ => h
private theorem cellHead_getElem_m4 (c : Cell) : c.seqs[0]? = some (cellHead_m4 c) := by cases c <;> rfl
private theorem lt_len_of_entryAt_m4 {H : Hypersequent} {j : Nat} {e : Prod Nat (Prod Bool Sequent)}
    (he : entryAt H j = some e) : j < len H := ((List.getElem?_eq_some_iff).mp he).1
private theorem entryAt_of_lt_len_m4 {H : Hypersequent} {j : Nat} (hj : j < len H) :
    Exists fun e => entryAt H j = some e := by
  unfold len flatEntries at hj; unfold entryAt flatEntries
  cases h : (flatEntriesAux 0 H)[j]? with
  | none => exact False.elim (Nat.not_le_of_lt hj (List.getElem?_eq_none_iff.mp h))
  | some e => exact Exists.intro e rfl
private theorem seqAt_lt_len_m4 {H : Hypersequent} {i : Nat} {s : Sequent} (h : seqAt H i = some s) :
    i < len H := by
  unfold seqAt at h
  cases he : entryAt H i with | none => rw [he] at h; cases h | some _ => exact lt_len_of_entryAt_m4 he
private theorem seg_down_le_m4 {alpha : Type} {F : WellOrderFrame alpha} (s : InitSeg F) {a b : alpha}
    (hle : F.le a b) (hb : s.mem b) : s.mem a :=
  hle.elim (fun h => s.down h hb) (fun e => Eq.subst e.symm hb)
private theorem ord2Add_zero_left (a : Ord2) : ord2Add (0, 0) a = a := by
  cases a with | mk x _ => cases x <;> simp [ord2Add]
private theorem ord2Add_zero_right (a : Ord2) : ord2Add a (0, 0) = a := by cases a; simp [ord2Add]
private theorem ord2Zero_le : forall a : Ord2, ord2Le (0, 0) a
  | (0, 0) => Or.inr rfl
  | (x + 1, _) => Or.inl (Or.inl (Nat.zero_lt_succ x))
  | (0, y + 1) => Or.inl (Or.inr (And.intro rfl (Nat.zero_lt_succ y)))

/-- Order type `o(H)` is preserved by `mapSeqAt`. -/
theorem oType_mapSeqAt (H : Hypersequent) (pos : Nat) (f : Sequent -> Sequent) :
    oType (mapSeqAt H pos f) = oType H := by
  induction H generalizing pos with | nil => rfl | cons c cs ih =>
    unfold mapSeqAt; dsimp only; cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue h =>
      rw [ite_eq_left h]; have ho : oTypeCell (mapCellAt pos f c) = oTypeCell c := by cases c <;> cases pos <;> rfl
      simp [oType, ho]
    | isFalse h => rw [ite_eq_right h]; simp [oType, ih]

/-- Inserting a cell cannot decrease `oType`. -/
theorem oType_le_insertCellAt (H : Hypersequent) (cIdx : Nat) (newCell : Cell) :
    ord2Le (oType H) (oType (insertCellAt H cIdx newCell)) := by
  unfold insertCellAt; conv => lhs; rw [(List.take_append_drop cIdx H).symm]
  rw [oType_append, List.append_assoc, oType_append, oType_append]; apply ord2Le_add_right_mono; simp only [oType]
  have hc0 : ord2Add (oTypeCell newCell) (0, 0) = oTypeCell newCell := by cases newCell <;> rfl
  rw [hc0]; cases hp : oType (H.drop cIdx) with | mk fst _ =>
    unfold ord2Add; dsimp only; cases (inferInstance : Decidable (fst = 0)) with
    | isTrue hz =>
      subst hz; rw [ite_eq_left rfl]; cases newCell with
      | seq _ => simp only [oTypeCell]
                 exact Or.inl (Or.inr (And.intro rfl (Nat.lt_add_of_pos_left (Nat.zero_lt_succ 0))))
      | cluster _ _ => simp only [oTypeCell]; exact Or.inl (Or.inl (Nat.zero_lt_succ 0))
    | isFalse hnz =>
      rw [ite_eq_right hnz]; cases newCell with
      | seq _ => simp only [oTypeCell, Nat.zero_add]; exact ord2Le_refl _
      | cluster _ _ => simp only [oTypeCell]; exact Or.inl (Or.inl (Nat.lt_add_of_pos_left (Nat.zero_lt_succ 0)))

/-- Order type `o(H)` is preserved by `appendClusterAt`. -/
theorem oType_appendClusterAt (H : Hypersequent) (cIdx : Nat) (newS : Sequent) :
    oType (appendClusterAt H cIdx newS) = oType H := by
  induction H generalizing cIdx with | nil => rfl | cons c cs ih =>
    cases cIdx with
    | zero => cases c <;> simp [appendClusterAt, oType, oTypeCell]
    | succ _ => simp [appendClusterAt, oType, ih]

/-- Order-type monotonicity across `globRPremises`. -/
theorem globRPremises_oType_le (H : Hypersequent) (cIdx : Nat) (c : Cell) (phi : TenseFormula) :
    forall p, MemL p (globRPremises H cIdx c phi) -> ord2Le (oType H) (oType p) := by
  intro p hp; unfold globRPremises at hp; dsimp only at hp
  have hbase : forall q, MemL q (if c.isCluster then
        [insertCellAt H (cIdx + 1) (.seq (Sequent.mk [] [phi] [phi])),
         insertCellAt H (cIdx + 1) (.cluster (Sequent.mk [] [phi] [phi]) []),
         appendClusterAt H cIdx (Sequent.mk [] [phi] [phi])]
      else [insertCellAt H (cIdx + 1) (.seq (Sequent.mk [] [phi] [phi])),
            insertCellAt H (cIdx + 1) (.cluster (Sequent.mk [] [phi] [phi]) [])]) -> ord2Le (oType H) (oType q) := by
    intro q hq; cases hb : c.isCluster <;> (try rw [hb, ite_eq_left rfl] at hq) <;>
      (try rw [hb, ite_eq_right Bool.false_ne_true] at hq)
    all_goals simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq; first
      | (rcases hq with rfl | rfl <;> exact oType_le_insertCellAt _ _ _)
      | (rcases hq with rfl | rfl | rfl; exact oType_le_insertCellAt _ _ _; exact oType_le_insertCellAt _ _ _
         rw [oType_appendClusterAt]; exact ord2Le_refl _)
  cases hN : H[cIdx + 1]? with
  | none => rw [hN] at hp; exact hbase p hp
  | some cn =>
    rw [hN] at hp; cases List.mem_append.mp hp with | inl hb => exact hbase p hb | inr ht =>
      cases hcn : cn.isCluster with
      | false => rw [hcn, ite_eq_right Bool.false_ne_true] at ht
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                 rcases ht with rfl | rfl <;> (rw [oType_mapSeqAt]; exact ord2Le_refl _)
      | true => rw [hcn, ite_eq_left rfl] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                subst ht; rw [oType_mapSeqAt]; exact ord2Le_refl _

/-- Order-type monotonicity across `histRPremises`. -/
theorem histRPremises_oType_le (H : Hypersequent) (cIdx : Nat) (phi : TenseFormula) :
    forall p, MemL p (histRPremises H cIdx phi) -> ord2Le (oType H) (oType p) := by
  intro p hp; unfold histRPremises at hp; cases cIdx with
  | zero =>
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact oType_le_insertCellAt _ _ _
  | succ k => dsimp only at hp; cases hk : H[k]? with
    | none => rw [hk] at hp; dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
              subst hp; exact oType_le_insertCellAt _ _ _
    | some cp =>
      rw [hk] at hp; dsimp only at hp; cases hcp : cp.isCluster with
      | false =>
        rw [hcp, ite_eq_right Bool.false_ne_true] at hp
        simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        . exact oType_le_insertCellAt _ _ _
        . rw [oType_mapSeqAt]; exact ord2Le_refl _
        . rw [oType_mapSeqAt]; exact ord2Le_refl _
      | true =>
        rw [hcp, ite_eq_left rfl] at hp
        simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        . exact oType_le_insertCellAt _ _ _
        . rw [oType_mapSeqAt]; exact ord2Le_refl _

/-- Order type `o(H)` is monotone across every rule premise of `HK_t L_l.3`. -/
theorem applyRule_oType_le {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (h : applyRule H r = some ps) : forall p, MemL p ps -> ord2Le (oType H) (oType p) := by
  intro p hp; cases r <;> simp only [applyRule] at h <;> repeat (split at h) <;> try cases h
  all_goals first
    | (simp [MemL] at hp; done)
    | (simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
       subst hp; rw [oType_mapSeqAt]; exact ord2Le_refl _)
    | (simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl <;> (rw [oType_mapSeqAt]; exact ord2Le_refl _))
    | exact globRPremises_oType_le _ _ _ _ p hp | exact histRPremises_oType_le _ _ _ p hp

private theorem ord2_limit_bump {alpha : Type} {F : WellOrderFrame alpha} {f : alpha -> Ord2}
    (hf : forall a b, F.lt a b -> ord2Lt (f a) (f b)) {s : InitSeg F} (hlim : segIsLimit F s)
    {x0 : alpha} (hx0 : s.mem x0) {pk : Nat} (hpk : pk <= (f x0).1) (B : Ord2)
    (hUp : forall z, s.mem z -> ord2Lt (f z) B) : pk + 1 <= B.1 := by
  cases (inferInstance : Decidable (pk + 1 <= B.1)) with | isTrue h => exact h | isFalse hno =>
    have hBle : B.1 <= pk := Nat.le_of_not_lt hno
    have hchain : forall n : Nat, Exists fun x => s.mem x /\ F.le x0 x /\ (f x0).2 + n <= (f x).2 := by
      intro n; induction n with
      | zero => exact Exists.intro x0 (And.intro hx0 (And.intro (F.le_refl x0) (Nat.le_refl _)))
      | succ m ih =>
        cases ih with | intro xm hxm => cases hlim.2 xm hxm.1 with | intro xn hxn =>
        have le_pk : forall y, F.le x0 y -> ord2Lt (f y) B -> (f y).1 = pk := fun y hy hB =>
          Nat.le_antisymm (Nat.le_trans (match hB with | .inl h => Nat.le_of_lt h | .inr h => Nat.le_of_eq h.1) hBle)
            (match hy with | .inr e => (by rw [<- e]; exact hpk) | .inl h => match hf x0 y h with
              | .inl h1 => Nat.le_trans hpk (Nat.le_of_lt h1) | .inr h1 => (by rw [<- h1.1]; exact hpk))
        have hsnd : (f xm).2 < (f xn).2 := match hf xm xn hxn.2 with
          | .inl h => False.elim (Nat.lt_irrefl _ (by
              rw [le_pk xm hxm.2.1 (hUp xm hxm.1), le_pk xn (F.le_trans hxm.2.1 (Or.inl hxn.2)) (hUp xn hxn.1)] at h
              exact h))
          | .inr h => h.2
        exact Exists.intro xn (And.intro hxn.1 (And.intro (F.le_trans hxm.2.1 (Or.inl hxn.2))
          (Nat.le_trans (Nat.succ_le_succ hxm.2.2) (Nat.succ_le_of_lt hsnd))))
    cases hchain (B.2 + 1) with | intro xb hxb =>
    have hfb_ge : pk <= (f xb).1 := match hxb.2.1 with
      | .inr e => (by rw [<- e]; exact hpk)
      | .inl h => match hf x0 xb h with
        | .inl h1 => Nat.le_trans hpk (Nat.le_of_lt h1) | .inr h1 => (by rw [<- h1.1]; exact hpk)
    cases hUp xb hxb.1 with
    | inl h1 => exact False.elim (Nat.not_lt_of_le (Nat.le_trans hBle hfb_ge) h1)
    | inr h2 => exact False.elim (Nat.not_lt_of_le (Nat.le_trans
        (Nat.le_trans (Nat.le_succ B.2) (Nat.le_add_left (B.2 + 1) _)) hxb.2.2) h2.2)

/-- Bounded ordinal embedding implies `oType H <= bound` (Proposition 4.2 order-type bound). -/
theorem oType_le_of_embedding_frameLeOrd2 {alpha : Type} {F : WellOrderFrame alpha} {bound : Ord2}
    {H : Hypersequent} (hwf : WellFormed H) (hbound : FrameLeOrd2 F bound) (E : Embedding H F) :
    ord2Le (oType H) bound := by
  cases hbound with | intro f hf =>
  have hInv : forall k, k <= H.length -> match k with
      | 0 => True
      | m + 1 => ord2Le (oType (H.take (m + 1))) bound /\
        forall w, Not ((E.mu (cellStart H m)).mem w) -> ord2Le (oType (H.take (m + 1))) (f w) := by
    intro k hk; induction k with | zero => trivial | succ m ih =>
      have hmLen : m < H.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk
      have hCell := List.getElem?_eq_getElem hmLen; let c := H[m]
      have htake : H.take (m + 1) = H.take m ++ [c] := bls18_take_succ_eq_append hCell
      have hcHead := entryAt_cellStart_add hCell (cellHead_getElem_m4 c); rw [Nat.add_zero] at hcHead
      have hLenM : cellStart H m < len H := lt_len_of_entryAt_m4 hcHead
      have hPrev : Exists fun pk => Exists fun pm => oType (H.take m) = (pk, pm) /\
          ((m = 0 -> pk = 0 /\ pm = 0) /\
            (forall m0 x, m = m0 + 1 -> Not ((E.mu (cellStart H m0)).mem x) -> ord2Le (pk, pm) (f x))) := by
        cases hm : m with
        | zero => exact Exists.intro 0 (Exists.intro 0 (And.intro (by simp [oType])
            (And.intro (fun _ => And.intro rfl rfl) (fun _ _ he _ => by cases he))))
        | succ m0 =>
          have hih := ih (Nat.le_of_lt hmLen); rw [hm] at hih
          cases hOt : oType (H.take (m0 + 1)) with | mk pk pm =>
          exact Exists.intro pk (Exists.intro pm (And.intro rfl (And.intro (fun hz => by cases hz)
            (fun m0' x he hnx => by cases he; rw [<- hOt]; exact hih.2 x hnx))))
      cases hPrev with | intro pk hpk => cases hpk with | intro pm hpm =>
      have hOtStep : oType (H.take (m + 1)) = ord2Add (pk, pm) (oTypeCell c) := by
        rw [htake, oType_append, hpm.1, oType, oType, ord2Add_zero_right]
      have hStrictPrev : forall m0, m = m0 + 1 -> StrictRelPos H (cellStart H m0) (cellStart H m) := by
        intro m0 hm
        have hm0Lt : m0 < H.length := Nat.lt_trans (Nat.lt_succ_self m0) (by change m0 + 1 < _; rw [<- hm]; exact hmLen)
        have hP := entryAt_cellStart_add (List.getElem?_eq_getElem hm0Lt) (cellHead_getElem_m4 H[m0])
        rw [Nat.add_zero] at hP; unfold StrictRelPos strictRelPosBool; rw [hP, hcHead]; simp [hm]
      have hStep : forall B : Ord2, (forall z, (E.mu (cellStart H m)).mem z -> ord2Lt (f z) B) ->
          ord2Le (ord2Add (pk, pm) (oTypeCell c)) B := by
        intro B hB
        have hPrevElt : Exists fun x0 => (E.mu (cellStart H m)).mem x0 /\ ord2Le (pk, pm) (f x0) := by
          cases hm : m with
          | zero =>
            cases E.nonempty (cellStart H 0) (by rw [<- hm]; exact hLenM) with | intro x0 hx0 =>
            have h00 := hpm.2.1 hm; rw [h00.1, h00.2]; exact Exists.intro x0 (And.intro hx0 (ord2Zero_le (f x0)))
          | succ m0 =>
            cases E.mono_strict _ _ (hStrictPrev m0 hm) with | intro x0 hx0 =>
            exact Exists.intro x0 (And.intro (by rw [<- hm]; exact hx0.1) (hpm.2.2 m0 x0 hm hx0.2))
        cases hcC : c with
        | seq _ =>
          change ord2Le (pk, pm + 1) B
          have hsucc : segIsSucc F (E.mu (cellStart H m)) :=
            match seg_cases F (E.mu (cellStart H m)) (E.nonempty _ hLenM) with
            | .inl hs => hs
            | .inr hl => False.elim (by
                have hct := (E.cluster_iff_limit _ hLenM).mpr hl
                have his : H[m].isCluster = false := by change c.isCluster = false; rw [hcC]; rfl
                unfold isClusterAt at hct; rw [hcHead, his] at hct; cases hct)
          cases hsucc with | intro theta htheta =>
          have hltB := hB theta (by rw [htheta]; exact F.le_refl theta)
          have hleTheta : ord2Le (pk, pm) (f theta) := by
            cases hm : m with
            | zero => have h00 := hpm.2.1 hm; rw [h00.1, h00.2]; exact ord2Zero_le (f theta)
            | succ m0 =>
              cases E.mono_strict _ _ (hStrictPrev m0 hm) with | intro x hx =>
              exact hpm.2.2 m0 theta hm (fun hmt => hx.2 (seg_down_le_m4 (E.mu (cellStart H m0))
                (by rw [htheta] at hx; exact hx.1) hmt))
          cases hleTheta.elim (fun h => ord2Lt_trans h hltB) (fun e => by rw [e]; exact hltB) with
          | inl h1 => exact Or.inl (Or.inl h1)
          | inr h2 => cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h2.2) with
            | inl hs => exact Or.inl (Or.inr (And.intro h2.1 hs))
            | inr he => cases B; exact Or.inr (Prod.ext h2.1 he)
        | cluster _ _ =>
          change ord2Le (pk + 1, 0) B
          have hlim : segIsLimit F (E.mu (cellStart H m)) := (E.cluster_iff_limit _ hLenM).mp (by
            have his : H[m].isCluster = true := by change c.isCluster = true; rw [hcC]; rfl
            unfold isClusterAt; rw [hcHead, his]; rfl)
          cases hPrevElt with | intro x0 hx0 =>
          cases Nat.lt_or_eq_of_le (ord2_limit_bump hf.2 hlim hx0.1 (ord2Le_fst hx0.2) B hB) with
          | inl hlt => exact Or.inl (Or.inl hlt)
          | inr heq => cases B with | mk _ bb => cases bb with
            | zero => exact Or.inr (Prod.ext heq rfl)
            | succ bm => exact Or.inl (Or.inr (And.intro heq (Nat.zero_lt_succ bm)))
      exact And.intro (by rw [hOtStep]; exact hStep bound (fun z _ => hf.1 z)) (fun w hnw => by
        rw [hOtStep]; exact hStep (f w) (fun z hz => hf.2 z w (match F.lt_trich z w with
          | .inl h => h | .inr (.inl e) => False.elim (hnw (Eq.subst e hz))
          | .inr (.inr h) => False.elim (hnw ((E.mu (cellStart H m)).down h hz)))))
  cases hH : H with
  | nil => exact False.elim (hwf.nonempty hH)
  | cons c cs =>
    have h1 := (hInv (cs.length + 1) (by rw [hH]; exact Nat.le_refl _)).1
    have htake : List.take (cs.length + 1) H = H := by
      have : (c :: cs).length = cs.length + 1 := rfl; rw [hH.symm] at this; rw [this.symm, List.take_length]
    rw [htake, hH] at h1; exact h1

/-- Bounded ordinal soundness (Proposition 4.2): `(HK_t L_l.3 + (ord_bound))`-derivable
well-formed hypersequents have no counter-model of order type `<= bound`. -/
theorem derivable_bounded_sound {alpha : Type} {bound : Ord2} {M : Model alpha} {H : Hypersequent}
    (hwf : WellFormed H) (hle : FrameLeOrd2 M.frame bound) (hDer : Derivable (some bound) H)
    (E : Embedding H M.frame) : Not (IsCounterModelOf M H E) := by
  have aux : forall b H', Derivable b H' -> b = some bound -> WellFormed H' ->
      forall E' : Embedding H' M.frame, Not (IsCounterModelOf M H' E') := by
    intro b H' hd; induction hd with
    | @ord_close _ _ hb hOrd =>
      intro hs hwf0 E0 _; rw [hs] at hb; cases hb
      cases oType_le_of_embedding_frameLeOrd2 hwf0 hle E0 with
      | inl hlt => exact ord2Lt_irrefl _ (ord2Lt_trans hOrd hlt)
      | inr heq => exact ord2Lt_irrefl _ (Eq.subst heq hOrd)
    | step r hApp _ ih =>
      intro hs hwf' E' hcm
      cases applyRule_sound hwf' hApp hcm with | intro p hp =>
      cases hp.2 with | intro E'' hE'' =>
      exact ih p hp.1 hs (applyRule_preserves_wellFormed hwf' hApp p hp.1) E'' hE''
  exact aux (some bound) H hDer rfl hwf E

/-- Bounded ordinal validity of every `(HK_t L_l.3 + (ord_bound))`-derivable hypersequent
(Proposition 4.2 soundness). -/
theorem derivable_bounded_valid {bound : Ord2} {H : Hypersequent}
    (hwf : WellFormed H) (hDer : Derivable (some bound) H) : ValidBelowOrd2 bound H :=
  fun _ E hle hann => Classical.byContradiction (fun hnm =>
    derivable_bounded_sound hwf hle hDer E ((not_isModel_iff_isCounterModel hann).mp hnm))

private def cellOrd (H : Hypersequent) (cIdx : Nat) : Ord2 := oType (H.take cIdx)
private theorem cellOrd_succ {H : Hypersequent} {cIdx : Nat} {c : Cell} (hc : H[cIdx]? = some c) :
    cellOrd H (cIdx + 1) = ord2Add (cellOrd H cIdx) (oTypeCell c) := by
  unfold cellOrd; rw [bls18_take_succ_eq_append hc, oType_append, oType, oType, ord2Add_zero_right]
private theorem cellOrd_lt_succ {H : Hypersequent} {cIdx : Nat} {c : Cell} (hc : H[cIdx]? = some c) :
    ord2Lt (cellOrd H cIdx) (cellOrd H (cIdx + 1)) := by
  rw [cellOrd_succ hc]; cases cellOrd H cIdx; cases c <;> simp [oTypeCell, ord2Add, ord2Lt]
private theorem cellOrd_mono {H : Hypersequent} {i j : Nat} (hij : i <= j) (hj : j <= H.length) :
    ord2Le (cellOrd H i) (cellOrd H j) := by
  induction j generalizing i with
  | zero => have hi : i = 0 := Nat.eq_zero_of_le_zero hij; subst hi; exact ord2Le_refl _
  | succ k ih => cases Nat.lt_or_eq_of_le hij with
    | inr e => subst e; exact ord2Le_refl _
    | inl hlt =>
      have hk : k < H.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hj
      exact ord2Le_trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hk))
        (Or.inl (cellOrd_lt_succ (List.getElem?_eq_getElem hk)))
private theorem cellOrd_strict_mono {H : Hypersequent} {i j : Nat} (hij : i < j) (hj : j <= H.length) :
    ord2Lt (cellOrd H i) (cellOrd H j) := by
  have hi : i < H.length := Nat.lt_of_lt_of_le hij hj
  have h1 := cellOrd_lt_succ (List.getElem?_eq_getElem hi)
  exact (cellOrd_mono (Nat.succ_le_of_lt hij) hj).elim (ord2Lt_trans h1) (fun e => Eq.subst e h1)

private def findCellAux : Nat -> Ord2 -> Hypersequent -> Ord2 -> Nat
  | cIdx, _, [], _ => cIdx
  | cIdx, acc, c :: cs, w =>
    if ord2LtBool w (ord2Add acc (oTypeCell c)) then cIdx else findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w
private def findCell (H : Hypersequent) (w : Ord2) : Nat := findCellAux 0 (0, 0) H w
private theorem findCellAux_spec : forall (xs : Hypersequent) (cIdx : Nat) (acc w : Ord2),
    ord2Le acc w -> ord2Lt w (ord2Add acc (oType xs)) -> cIdx <= findCellAux cIdx acc xs w /\
      Exists fun c => xs[findCellAux cIdx acc xs w - cIdx]? = some c /\
        ord2Le (ord2Add acc (oType (xs.take (findCellAux cIdx acc xs w - cIdx)))) w /\
        ord2Lt w (ord2Add acc (oType (xs.take (findCellAux cIdx acc xs w - cIdx + 1)))) := by
  intro xs; induction xs with
  | nil => intro _ acc w hle hlt; rw [oType, ord2Add_zero_right] at hlt
           exact False.elim (ord2Lt_irrefl acc
             (hle.elim (fun h => ord2Lt_trans h hlt) (fun e => Eq.subst (motive := fun z => ord2Lt z acc) e.symm hlt)))
  | cons c cs ih =>
    intro cIdx acc w hle hlt; unfold findCellAux; cases hb : ord2LtBool w (ord2Add acc (oTypeCell c)) with
    | true => rw [ite_eq_left rfl, Nat.sub_self]; exact And.intro (Nat.le_refl _) (Exists.intro c (And.intro rfl
        (And.intro (by rw [List.take_zero, oType, ord2Add_zero_right]; exact hle)
          (by rw [List.take_succ_cons, List.take_zero, oType, oType, ord2Add_zero_right]; exact ord2LtBool_iff.mp hb))))
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have hNextLe : ord2Le (ord2Add acc (oTypeCell c)) w := match ord2Lt_trich (ord2Add acc (oTypeCell c)) w with
        | .inl h => Or.inl h | .inr (.inl e) => Or.inr e
        | .inr (.inr h) => False.elim (by rw [ord2LtBool_iff.mpr h] at hb; cases hb)
      cases ih (cIdx + 1) (ord2Add acc (oTypeCell c)) w hNextLe (by rw [ord2Add_assoc]; exact hlt) with
      | intro hge hc => cases hc with | intro c' hc =>
      have hd : findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w - cIdx =
          (findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w - (cIdx + 1)) + 1 := by
        have hSub : findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w - (cIdx + 1) + 1 =
            findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w - cIdx := by
          rw [<- Nat.sub_sub]
          exact Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 cIdx)) hge))
        exact hSub.symm
      have hw1 : ord2Le (ord2Add acc (oType ((c :: cs).take
          (findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w - cIdx)))) w := by
        rw [hd, List.take_succ_cons, show c :: cs.take _ = [c] ++ cs.take _ from rfl,
          oType_append, oType, oType, ord2Add_zero_right, <- ord2Add_assoc]; exact hc.2.1
      have hw2 : ord2Lt w (ord2Add acc (oType ((c :: cs).take
          (findCellAux (cIdx + 1) (ord2Add acc (oTypeCell c)) cs w - cIdx + 1)))) := by
        rw [hd, List.take_succ_cons, show c :: cs.take _ = [c] ++ cs.take _ from rfl,
          oType_append, oType, oType, ord2Add_zero_right, <- ord2Add_assoc]; exact hc.2.2
      exact And.intro (Nat.le_trans (Nat.le_succ cIdx) hge) (Exists.intro c'
        (And.intro (by change (c :: cs)[_]? = _; rw [hd]; exact hc.1) (And.intro hw1 hw2)))
private theorem findCell_spec {H : Hypersequent} {w : Ord2} (hw : ord2Lt w (oType H)) : Exists fun c =>
    H[findCell H w]? = some c /\ ord2Le (cellOrd H (findCell H w)) w /\ ord2Lt w (cellOrd H (findCell H w + 1)) := by
  have h := findCellAux_spec H 0 (0, 0) w (ord2Zero_le w) (by rw [ord2Add_zero_left]; exact hw)
  rw [Nat.sub_zero, ord2Add_zero_left, ord2Add_zero_left] at h; exact h.2
private theorem findCell_lt_iff {H : Hypersequent} {w : Ord2} (hw : ord2Lt w (oType H))
    {k : Nat} (hk : k <= H.length) : findCell H w < k <-> ord2Lt w (cellOrd H k) := by
  cases findCell_spec hw with | intro _ hc =>
  have hLtLen : findCell H w < H.length := ((List.getElem?_eq_some_iff).mp hc.1).1
  exact Iff.intro
    (fun hfk => (cellOrd_mono (Nat.succ_le_of_lt hfk) hk).elim (ord2Lt_trans hc.2.2) (fun e => Eq.subst e hc.2.2))
    (fun hwk => match Nat.lt_or_ge (findCell H w) k with
      | .inl h => h
      | .inr hge => False.elim (ord2Lt_irrefl (cellOrd H k)
          ((ord2Le_trans (cellOrd_mono hge (Nat.le_of_lt hLtLen)) hc.2.1).elim
            (fun h => ord2Lt_trans h hwk) (fun e => by subst e; exact hwk))))
private theorem findCell_mono {H : Hypersequent} {w1 w2 : Ord2}
    (hw1 : ord2Lt w1 (oType H)) (hw2 : ord2Lt w2 (oType H)) (h12 : ord2Lt w1 w2) : findCell H w1 <= findCell H w2 := by
  cases findCell_spec hw1 with | intro _ hc1 => cases findCell_spec hw2 with | intro _ hc2 =>
  have h1Len : findCell H w1 <= H.length := Nat.le_of_lt ((List.getElem?_eq_some_iff).mp hc1.1).1
  match Nat.lt_or_ge (findCell H w2) (findCell H w1) with
  | .inr hle => exact hle
  | .inl hgt =>
    have hw2c := (cellOrd_mono (Nat.succ_le_of_lt hgt) h1Len).elim (ord2Lt_trans hc2.2.2) (fun e => Eq.subst e hc2.2.2)
    exact False.elim (ord2Lt_irrefl _ (ord2Lt_trans h12 (hc1.2.1.elim (ord2Lt_trans hw2c) (fun e => Eq.subst e hw2c))))
private def posAt4 (H : Hypersequent) (w : Ord2) : Nat := let cIdx := findCell H w; match H[cIdx]? with
  | none => 0 | some (.seq _) => cellStart H cIdx
  | some (.cluster _ t) => cellStart H cIdx + (w.2 - (cellOrd H cIdx).2) % (t.length + 1)
private theorem posAt4_entry {H : Hypersequent} {w : Ord2} (hw : ord2Lt w (oType H)) :
    Exists fun c => Exists fun off => Exists fun s => H[findCell H w]? = some c /\ c.seqs[off]? = some s /\
      posAt4 H w = cellStart H (findCell H w) + off /\
      entryAt H (posAt4 H w) = some (findCell H w, c.isCluster, s) /\
      seqAt H (posAt4 H w) = some s /\ posAt4 H w < len H := by
  cases findCell_spec hw with | intro c hc => cases hcC : c with
  | seq s =>
    have hc' : H[findCell H w]? = some (.seq s) := by rw [<- hcC]; exact hc.1
    have hp : posAt4 H w = cellStart H (findCell H w) + 0 := by unfold posAt4; dsimp; rw [hc']
    have he := entryAt_cellStart_add hc' (offset := 0) (s := s) rfl; rw [<- hp] at he
    exact Exists.intro (.seq s) (Exists.intro 0 (Exists.intro s (And.intro hc' (And.intro rfl (And.intro hp
      (And.intro he (And.intro (by unfold seqAt; rw [he]; rfl) (lt_len_of_entryAt_m4 he))))))))
  | cluster h t =>
    have hc' : H[findCell H w]? = some (.cluster h t) := by rw [<- hcC]; exact hc.1
    let off := (w.2 - (cellOrd H (findCell H w)).2) % (t.length + 1)
    have hoffLt : off < (Cell.cluster h t).seqs.length := Nat.mod_lt _ (Nat.zero_lt_succ t.length)
    cases hget : (Cell.cluster h t).seqs[off]? with
    | none => exact False.elim (Nat.not_le_of_lt hoffLt (List.getElem?_eq_none_iff.mp hget))
    | some s =>
      have hp : posAt4 H w = cellStart H (findCell H w) + off := by unfold posAt4; dsimp; rw [hc']
      have he := entryAt_cellStart_add hc' hget; rw [<- hp] at he
      exact Exists.intro (.cluster h t) (Exists.intro off (Exists.intro s (And.intro hc' (And.intro hget
        (And.intro hp (And.intro he (And.intro (by unfold seqAt; rw [he]; rfl) (lt_len_of_entryAt_m4 he))))))))
private theorem posAt4_mono {H : Hypersequent} {w1 w2 : Ord2} (hw1 : ord2Lt w1 (oType H))
    (hw2 : ord2Lt w2 (oType H)) (h12 : ord2Lt w1 w2) : RelPos H (posAt4 H w1) (posAt4 H w2) := by
  cases posAt4_entry hw1 with | intro c1 h1 => cases h1 with | intro _ h1 => cases h1 with | intro _ h1 =>
  cases posAt4_entry hw2 with | intro c2 h2 => cases h2 with | intro _ h2 => cases h2 with | intro _ h2 =>
  cases Nat.lt_or_eq_of_le (findCell_mono hw1 hw2 h12) with
  | inl hlt => unfold RelPos relPosBool; rw [h1.2.2.2.1, h2.2.2.2.1]; dsimp; rw [decide_eq_true hlt, Bool.true_or]
  | inr heq =>
    have hcl1 : c1.isCluster = true := by
      cases findCell_spec hw1 with | intro c1' hc1 => cases findCell_spec hw2 with | intro c2' hc2 =>
      have hceq : c1' = c1 := by rw [h1.1] at hc1; cases hc1.1; rfl
      cases hc1C : c1 with | cluster _ _ => rfl | seq s1 =>
        exfalso; rw [cellOrd_succ hc1.1, hceq, hc1C] at hc1
        have hc2s : c2' = .seq s1 := by rw [<- heq, h1.1, hc1C] at hc2; cases hc2.1; rfl
        rw [cellOrd_succ hc2.1, hc2s, <- heq] at hc2
        have eq1 : forall x acc, ord2Le acc x -> ord2Lt x (ord2Add acc (oTypeCell (.seq s1))) -> x = acc := by
          intro x acc hle hlt; cases acc with | mk ak am =>
          have hlt' : ord2Lt x (ak, am + 1) := by simpa [oTypeCell, ord2Add] using hlt
          cases hle with | inr e => exact e.symm | inl hl => exfalso; cases hlt' with
            | inl h =>
              exact hl.elim (fun h1 => Nat.lt_irrefl _ (Nat.lt_trans h1 h))
                (fun h2 => Nat.lt_irrefl _ (Eq.subst h2.1 h))
            | inr h =>
              exact hl.elim (fun h1 => Nat.lt_irrefl _ (Eq.subst h.1 h1))
                (fun h2 => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h2.2) h.2))
        rw [eq1 w1 _ hc1.2.1 hc1.2.2, eq1 w2 _ hc2.2.1 hc2.2.2] at h12; exact ord2Lt_irrefl _ h12
    unfold RelPos relPosBool; rw [h1.2.2.2.1, h2.2.2.2.1]; dsimp; rw [heq, beq_self_eq_true, hcl1]; simp

private theorem exists_cell_offset_of_seqAt_m4 {H : Hypersequent} {pos : Nat} {s : Sequent}
    (h : seqAt H pos = some s) : Exists fun cIdx => Exists fun offset => Exists fun c =>
      H[cIdx]? = some c /\ c.seqs[offset]? = some s /\ pos = cellStart H cIdx + offset := by
  induction H generalizing pos with
  | nil => simp [seqAt, entryAt, flatEntries, flatEntriesAux] at h
  | cons c cs ih => cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue hp =>
      have hget : c.seqs[pos]? = some s := by
        unfold seqAt entryAt flatEntries flatEntriesAux at h
        rw [List.getElem?_append_left (by simp [hp]), List.getElem?_map] at h
        cases hg : c.seqs[pos]? with | none => rw [hg] at h; cases h | some _ => rw [hg] at h; simp at h; subst h; rfl
      exact Exists.intro 0 (Exists.intro pos (Exists.intro c (And.intro rfl (And.intro hget (Nat.zero_add pos).symm))))
    | isFalse hp =>
        have heTail : entryAt (c :: cs) pos =
            (entryAt cs (pos - c.seqs.length)).map (fun e => (e.1 + 1, e.2.1, e.2.2)) := by
          unfold entryAt flatEntries; simp only [flatEntriesAux]
          rw [List.getElem?_append_right (by simp; exact Nat.le_of_not_lt hp), List.length_map]
          exact flatEntriesAux_cell_shift 0 1 (pos - c.seqs.length) cs
        have hs' : seqAt cs (pos - c.seqs.length) = some s := by
          unfold seqAt at h |-; rw [heTail] at h
          cases he : entryAt cs (pos - c.seqs.length) with
          | none => rw [he] at h; cases h | some _ => rw [he] at h; exact h
        cases ih hs' with | intro cIdx ih1 => cases ih1 with | intro offset ih2 => cases ih2 with | intro c' hc =>
        have hcs : cellStart (c :: cs) (cIdx + 1) = c.seqs.length + cellStart cs cIdx := by
          rw [cellStart_eq_len_take, List.take_succ_cons, cellStart_eq_len_take]
          unfold len flatEntries; simp only [flatEntriesAux, List.length_append, List.length_map]
          rw [length_flatEntriesAux_indep 1 0]
        exact Exists.intro (cIdx + 1) (Exists.intro offset (Exists.intro c' (And.intro hc.1 (And.intro hc.2.1
          (by rw [hcs, Nat.add_assoc, <- hc.2.2]; exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hp)).symm)))))

private theorem posAt4_witness_above {H : Hypersequent} {w : Ord2} {i : Nat}
    (hw : ord2Lt w (oType H)) (hi : i < len H) (hrel : RelPos H (posAt4 H w) i) :
    Exists fun w' : Ord2 => ord2Lt w w' /\ ord2Lt w' (oType H) /\ posAt4 H w' = i := by
  cases entryAt_of_lt_len_m4 hi with | intro ei hei =>
  have hsi : seqAt H i = some ei.2.2 := by unfold seqAt; rw [hei]; rfl
  cases exists_cell_offset_of_seqAt_m4 hsi with | intro _ hco =>
  cases hco with | intro offI hco => cases hco with | intro cI hc =>
  have hciEq := congrArg Prod.fst (Option.some.inj
    ((entryAt_cellStart_add hc.1 hc.2.1).symm.trans (by rw [<- hc.2.2]; exact hei)))
  subst hciEq; cases posAt4_entry hw with | intro cW hwE =>
  cases hwE with | intro _ hwE => cases hwE with | intro _ hwE =>
  have hciLen : ei.1 < H.length := ((List.getElem?_eq_some_iff).mp hc.1).1
  have hrel' : findCell H w < ei.1 \/ (findCell H w = ei.1 /\ cW.isCluster = true) := by
    unfold RelPos relPosBool at hrel; rw [hwE.2.2.2.1, hei] at hrel; dsimp at hrel
    cases Bool.or_eq_true_iff.mp hrel with
    | inl h => exact Or.inl (of_decide_eq_true h)
    | inr h => have hb := Bool.and_eq_true_iff.mp h; exact Or.inr (And.intro (beq_iff_eq.mp hb.1) hb.2)
  have hcellI_le : ord2Le (cellOrd H (ei.1 + 1)) (oType H) := by
    have ht := cellOrd_mono (Nat.succ_le_of_lt hciLen) (Nat.le_refl H.length)
    unfold cellOrd at ht; rw [List.take_length] at ht; exact ht
  have hfind_range : forall w', ord2Le (cellOrd H ei.1) w' -> ord2Lt w' (cellOrd H (ei.1 + 1)) ->
      ord2Lt w' (oType H) /\ findCell H w' = ei.1 := by
    intro w' hge hlt; have hw'Lt := hcellI_le.elim (ord2Lt_trans hlt) (fun e => Eq.subst e hlt)
    have hle1 := (findCell_lt_iff hw'Lt (Nat.succ_le_of_lt hciLen)).mpr hlt
    have hge1 : Not (findCell H w' < ei.1) := fun hbad => ord2Lt_irrefl (cellOrd H ei.1)
      (hge.elim (fun h => ord2Lt_trans h ((findCell_lt_iff hw'Lt (Nat.le_of_lt hciLen)).mp hbad))
        (fun e => Eq.subst (motive := fun z => ord2Lt z (cellOrd H ei.1)) e.symm
          ((findCell_lt_iff hw'Lt (Nat.le_of_lt hciLen)).mp hbad)))
    exact And.intro hw'Lt (Nat.le_antisymm (Nat.le_of_lt_succ hle1) (Nat.le_of_not_lt hge1))
  cases hcIC : cI with
  | seq sI =>
    have hfwLt : findCell H w < ei.1 := match hrel' with
      | .inl hlt => hlt | .inr hp => False.elim (by
          have heq := hp.1; have hcl := hp.2
          have hceq : cW = .seq sI := by rw [<- heq, hwE.1] at hc; cases hc.1; exact hcIC
          rw [hceq] at hcl; cases hcl)
    have hfr := hfind_range (cellOrd H ei.1) (ord2Le_refl _) (cellOrd_lt_succ hc.1)
    have hoff0 : offI = 0 := by
      have h1 := ((List.getElem?_eq_some_iff).mp hc.2.1).1; rw [hcIC] at h1; simp [Cell.seqs] at h1; exact h1
    have hp : posAt4 H (cellOrd H ei.1) = i := by
      unfold posAt4; dsimp; rw [hfr.2, hc.1, hcIC]; dsimp; rw [hc.2.2, hoff0, Nat.add_zero]
    exact Exists.intro (cellOrd H ei.1) (And.intro ((findCell_lt_iff hw (Nat.le_of_lt hciLen)).mp hfwLt)
      (And.intro hfr.1 hp))
  | cluster hI tI =>
    have hcI' : H[ei.1]? = some (.cluster hI tI) := by rw [<- hcIC]; exact hc.1
    have hoffLt : offI < tI.length + 1 := by
      have h1 := ((List.getElem?_eq_some_iff).mp hc.2.1).1; rw [hcIC] at h1; exact h1
    let acc := cellOrd H ei.1; let L := tI.length + 1; let w' : Ord2 := (acc.1, acc.2 + (w.2 + 1) * L + offI)
    have hpos : 0 < (w.2 + 1) * L + offI :=
      Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ w.2) (Nat.zero_lt_succ tI.length)) (Nat.le_add_right _ offI)
    have hleAccW' : ord2Le acc w' := Or.inl (Or.inr (And.intro rfl
      (by change acc.2 < acc.2 + (w.2 + 1) * L + offI; rw [Nat.add_assoc]; exact Nat.lt_add_of_pos_right hpos)))
    have hfr := hfind_range w' hleAccW' (by rw [cellOrd_succ hcI']; simp [oTypeCell, ord2Add, acc, w', ord2Lt])
    have hw2_lt : w.2 < acc.2 + (w.2 + 1) * L + offI := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self w.2)
      (Nat.le_trans (Nat.le_mul_of_pos_right (w.2 + 1) (Nat.zero_lt_succ tI.length)) (Nat.le_add_left _ acc.2)))
      (Nat.le_add_right _ _)
    have hltWW' : ord2Lt w w' := match hrel' with
      | .inl hlt => hleAccW'.elim (ord2Lt_trans ((findCell_lt_iff hw (Nat.le_of_lt hciLen)).mp hlt))
          (fun e => Eq.subst e ((findCell_lt_iff hw (Nat.le_of_lt hciLen)).mp hlt))
      | .inr hp => by
        have heq := hp.1
        cases findCell_spec hw with | intro _ hfs =>
        have h1 := hfs.2.1; have h2 := hfs.2.2; rw [heq] at h1 h2; rw [cellOrd_succ hcI'] at h2
        have h2' : ord2Lt w (acc.1 + 1, 0) := by simpa [acc, oTypeCell, ord2Add] using h2
        have hlt1 : w.1 <= acc.1 := match h2' with
          | .inl ha => Nat.le_of_lt_succ ha | .inr ha => False.elim (Nat.not_lt_zero _ ha.2)
        exact Or.inr (And.intro (Nat.le_antisymm hlt1 (ord2Le_fst h1 : acc.1 <= w.1)) hw2_lt)
    have hposEq : posAt4 H w' = i := by
      unfold posAt4; dsimp; rw [hfr.2, hcI']; dsimp
      have hsub : w'.2 - (cellOrd H ei.1).2 = (w.2 + 1) * L + offI := by
        change (acc.2 + (w.2 + 1) * L + offI) - acc.2 = _; rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      rw [hsub, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hoffLt, hc.2.2]
    exact Exists.intro w' (And.intro hltWW' (And.intro hfr.1 hposEq))

private theorem posAt4_lt_cellOrd_iff {H : Hypersequent} {w : Ord2} {i : Nat}
    (hw : ord2Lt w (oType H)) (hi : i < len H) :
    ord2Lt w (cellOrd H (((entryAt H i).getD (0, false, emptySeq)).1 + 1)) <->
      RelPos H (posAt4 H w) i \/ posAt4 H w = i := by
  cases entryAt_of_lt_len_m4 hi with | intro ei hei =>
  have hsi : seqAt H i = some ei.2.2 := by unfold seqAt; rw [hei]; rfl
  cases exists_cell_offset_of_seqAt_m4 hsi with | intro _ hco =>
  cases hco with | intro offI hco => cases hco with | intro cI hc =>
  have hciEq := congrArg Prod.fst (Option.some.inj
    ((entryAt_cellStart_add hc.1 hc.2.1).symm.trans (by rw [<- hc.2.2]; exact hei)))
  subst hciEq; rw [hei]; simp only [Option.getD_some]
  rw [<- findCell_lt_iff hw (Nat.succ_le_of_lt ((List.getElem?_eq_some_iff).mp hc.1).1)]
  cases posAt4_entry hw with | intro cW hwE =>
  cases hwE with | intro offW hwE => cases hwE with | intro _ hwE =>
  refine Iff.intro (fun hle => by cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hle) with
    | inl hlt =>
      refine Or.inl ?_; unfold RelPos relPosBool; rw [hwE.2.2.2.1, hei]; dsimp; rw [decide_eq_true hlt, Bool.true_or]
    | inr heq => cases hcIC : cI with
      | cluster _ _ =>
        have hclW : cW.isCluster = true := by
          have : cW = cI := by rw [<- heq, hwE.1] at hc; cases hc.1; rfl
          rw [this, hcIC]; rfl
        refine Or.inl ?_; unfold RelPos relPosBool; rw [hwE.2.2.2.1, hei]; dsimp; rw [heq, beq_self_eq_true, hclW]; simp
      | seq sI =>
        refine Or.inr ?_
        have hoffI : offI = 0 := by
          have h1 := ((List.getElem?_eq_some_iff).mp hc.2.1).1; rw [hcIC] at h1; simp [Cell.seqs] at h1; exact h1
        have hcw : cW = .seq sI := by rw [<- heq, hwE.1] at hc; cases hc.1; exact hcIC
        have hoffW : offW = 0 := by
          have h1 := ((List.getElem?_eq_some_iff).mp hwE.2.1).1; rw [hcw] at h1; simp [Cell.seqs] at h1; exact h1
        rw [hwE.2.2.1, heq, hoffW, hc.2.2, hoffI])
    (fun hor => by cases hor with
      | inl hrel =>
        unfold RelPos relPosBool at hrel; rw [hwE.2.2.2.1, hei] at hrel; dsimp at hrel
        cases Bool.or_eq_true_iff.mp hrel with
        | inl hlt => exact Nat.lt_succ_of_lt (of_decide_eq_true hlt)
        | inr hcl => rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcl).1]; exact Nat.lt_succ_self _
      | inr heq => rw [<- heq, hwE.2.2.2.1] at hei; cases hei; exact Nat.lt_succ_self _)

private def ord2Seg4 (bound b : Ord2) : InitSeg (Ord2Frame bound) where
  mem := fun w => ord2Lt w.1 b; down := fun hab hbw => ord2Lt_trans hab hbw

private theorem ord2Seg4_nonempty {bound b : Ord2} (hb : ord2Lt (0, 0) b) (hle : ord2Le b bound) :
    segNonempty (ord2Seg4 bound b) :=
  Exists.intro (Subtype.mk (0, 0) (hle.elim (ord2Lt_trans hb) (fun e => Eq.subst e hb))) hb

private theorem ord2Seg4_limit_iff {bound b : Ord2} (hb : ord2Lt (0, 0) b) (hle : ord2Le b bound) :
    b.2 = 0 <-> segIsLimit (Ord2Frame bound) (ord2Seg4 bound b) := by
  refine Iff.intro (fun hz => And.intro (ord2Seg4_nonempty hb hle) (fun x hx => ?_)) (fun hlim => ?_)
  . cases b with | mk bk _ => dsimp at hz; subst hz; cases bk with
    | zero => cases hb with | inl h => exact absurd h (Nat.lt_irrefl _) | inr h => exact absurd h.2 (Nat.lt_irrefl _)
    | succ k =>
      have hlt : ord2Lt (k, x.1.2 + 1) (k + 1, 0) := Or.inl (Nat.lt_succ_self k)
      refine Exists.intro (Subtype.mk (k, x.1.2 + 1) (hle.elim (ord2Lt_trans hlt) (fun e => Eq.subst e hlt)))
        (And.intro hlt ?_)
      cases hx with
      | inl h1 => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with
        | inl h => exact Or.inl h | inr e => exact Or.inr (And.intro e (Nat.lt_succ_self _))
      | inr h2 => exact absurd h2.2 (Nat.not_lt_zero _)
  . cases hbm : b.2 with | zero => rfl | succ m =>
    have hlt : ord2Lt (b.1, m) b := by
      cases b; dsimp at hbm; subst hbm; exact Or.inr (And.intro rfl (Nat.lt_succ_self m))
    cases hlim.2 (Subtype.mk (b.1, m) (hle.elim (ord2Lt_trans hlt) (fun e => Eq.subst e hlt))) hlt with
    | intro y hy =>
    have heq : y.1.1 = b.1 := Nat.le_antisymm (ord2Le_fst (Or.inl hy.1))
      (match hy.2 with | .inl h => Nat.le_of_lt h | .inr h => Nat.le_of_eq h.1)
    have hy2' : m < y.1.2 := match hy.2 with
      | .inl h => absurd (by rw [heq] at h; exact h) (Nat.lt_irrefl _) | .inr h => h.2
    have hby : y.1.2 < m + 1 := match hy.1 with
      | .inl h => absurd (by rw [heq] at h; exact h) (Nat.lt_irrefl _) | .inr h => Eq.subst hbm h.2
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hy2') hby))

private def muOrd4 (H : Hypersequent) (i : Nat) : Ord2 :=
  match entryAt H i with | none => (0, 0) | some ei => cellOrd H (ei.1 + 1)

private theorem muOrd4_spec {H : Hypersequent} {i : Nat} (hi : i < len H) :
    ord2Lt (0, 0) (muOrd4 H i) /\ ord2Le (muOrd4 H i) (oType H) /\ (isClusterAt H i = true <-> (muOrd4 H i).2 = 0) := by
  cases entryAt_of_lt_len_m4 hi with | intro ei hei =>
  have hsi : seqAt H i = some ei.2.2 := by unfold seqAt; rw [hei]; rfl
  cases exists_cell_offset_of_seqAt_m4 hsi with | intro _ hco =>
  cases hco with | intro _ hco => cases hco with | intro c hc =>
  have hcEq := Option.some.inj ((entryAt_cellStart_add hc.1 hc.2.1).symm.trans (by rw [<- hc.2.2]; exact hei))
  have hciEq := congrArg Prod.fst hcEq; have hclEq : c.isCluster = ei.2.1 := congrArg (fun x => x.2.1) hcEq
  subst hciEq; have hciLen : ei.1 < H.length := ((List.getElem?_eq_some_iff).mp hc.1).1
  have hmu : muOrd4 H i = cellOrd H (ei.1 + 1) := by unfold muOrd4; rw [hei]
  rw [hmu]
  have hpos := (cellOrd_mono (Nat.zero_le ei.1) (Nat.le_of_lt hciLen)).elim
    (fun x => ord2Lt_trans x (cellOrd_lt_succ hc.1))
    (fun e => by have hlt := cellOrd_lt_succ hc.1; rw [<- e] at hlt; exact hlt)
  have hle : ord2Le (cellOrd H (ei.1 + 1)) (oType H) := by
    have ht := cellOrd_mono (Nat.succ_le_of_lt hciLen) (Nat.le_refl H.length)
    unfold cellOrd at ht; rw [List.take_length] at ht; exact ht
  have hcl : isClusterAt H i = true <-> (cellOrd H (ei.1 + 1)).2 = 0 := by
    simp only [isClusterAt, hei, Option.map_some, Option.getD_some]; rw [<- hclEq, cellOrd_succ hc.1]; cases c with
    | seq _ => simp only [Cell.isCluster, oTypeCell, ord2Add]
               exact Iff.intro (fun h => by cases h) (fun h => by cases h0 : (cellOrd H ei.1).1 <;> simp [h0] at h)
    | cluster _ _ => simp only [Cell.isCluster, oTypeCell, ord2Add]
                     exact Iff.intro (fun _ => by cases (cellOrd H ei.1).1 <;> simp) (fun _ => trivial)
  exact And.intro hpos (And.intro hle hcl)

private def failureEmbedding4 (H : Hypersequent) : Embedding H (Ord2Frame (oType H)) where
  mu := fun i => ord2Seg4 (oType H) (muOrd4 H i)
  nonempty := fun i hi => ord2Seg4_nonempty (muOrd4_spec hi).1 (muOrd4_spec hi).2.1
  mono_strict := fun i j hij => by
    unfold StrictRelPos strictRelPosBool at hij
    cases hei : entryAt H i with | none => rw [hei] at hij; cases hij | some ei =>
    cases hej : entryAt H j with | none => rw [hei, hej] at hij; cases hij | some ej =>
    rw [hei, hej] at hij
    have hjm : ej.1 + 1 <= H.length := by
      have hsj : seqAt H j = some ej.2.2 := by unfold seqAt; rw [hej]; rfl
      cases exists_cell_offset_of_seqAt_m4 hsj with | intro _ hco =>
      cases hco with | intro _ hco => cases hco with | intro _ hc =>
      have hejEq := congrArg Prod.fst (Option.some.inj
        ((entryAt_cellStart_add hc.1 hc.2.1).symm.trans (by rw [<- hc.2.2]; exact hej)))
      rw [<- hejEq]; exact ((List.getElem?_eq_some_iff).mp hc.1).1
    have hlt := cellOrd_strict_mono (Nat.succ_lt_succ (of_decide_eq_true hij)) hjm
    have hm1 : muOrd4 H i = cellOrd H (ei.1 + 1) := by unfold muOrd4; rw [hei]
    have hm2 : muOrd4 H j = cellOrd H (ej.1 + 1) := by unfold muOrd4; rw [hej]
    rw [<- hm1, <- hm2] at hlt
    exact Exists.intro (Subtype.mk (muOrd4 H i)
      ((muOrd4_spec (lt_len_of_entryAt_m4 hej)).2.1.elim (ord2Lt_trans hlt) (fun e => Eq.subst e hlt)))
      (And.intro hlt (ord2Lt_irrefl _))
  eq_cluster := fun i j hij => by
    unfold SameClusterPos sameClusterPosBool at hij
    cases hei : entryAt H i with | none => rw [hei] at hij; cases hij | some ei =>
    cases hej : entryAt H j with | none => rw [hei, hej] at hij; cases hij | some ej =>
    rw [hei, hej] at hij
    have hm : muOrd4 H i = muOrd4 H j := by
      unfold muOrd4; rw [hei, hej]; dsimp; rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hij).1]
    simp only [ord2Seg4, hm]
  cluster_iff_limit := fun i hi => by
    rw [(muOrd4_spec hi).2.2]; exact ord2Seg4_limit_iff (muOrd4_spec hi).1 (muOrd4_spec hi).2.1

private def failureModel4 (H : Hypersequent) : Model (Ord2Below (oType H)) where
  frame := Ord2Frame (oType H)
  val := fun p w => match seqAt H (posAt4 H w.1) with | some s => s.lhs.contains (.var p) | none => false

private theorem failure_globR_hasAnn4 {H : Hypersequent} (hfail : IsFailureHypersequent H)
    {cIdx offset : Nat} {c : Cell} {s : Sequent} {phi : TenseFormula}
    (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s) (hm : MemL (.glob phi) s.rhs) :
    hasAnnotation H phi := by
  have aux : forall (d cIdx offset : Nat) (c : Cell) (s : Sequent), H.length - cIdx = d ->
      H[cIdx]? = some c -> c.seqs[offset]? = some s -> MemL (.glob phi) s.rhs -> hasAnnotation H phi := by
    intro d; induction d using Nat.lt_wfRel.wf.induction with | h d ih =>
    intro cIdx offset c s hd hc hs hm
    cases Classical.em (hasAnnotation H phi) with | inl ha => exact ha | inr hna =>
    have hnb : hasAnnotationBool H phi = false := by
      cases hb : hasAnnotationBool H phi with
      | false => rfl | true => exact False.elim (hna (hasAnnotationBool_iff.mp hb))
    have hApp : applyRule H (.globR cIdx offset phi) = some (globRPremises H cIdx c phi) := by
      simp only [applyRule, hc, hs, List.contains_iff_mem.mpr hm, hnb, Bool.not_false, Bool.and_self, ite_true]
    cases hfail (.globR cIdx offset phi) (globRPremises H cIdx c phi) hApp with | intro p hp =>
    have hp1 := hp.1; have hp2 := hp.2
    unfold globRPremises at hp1; dsimp only at hp1
    have hNotBase : forall q, MemL q (if c.isCluster then
          [insertCellAt H (cIdx + 1) (.seq (Sequent.mk [] [phi] [phi])),
           insertCellAt H (cIdx + 1) (.cluster (Sequent.mk [] [phi] [phi]) []),
           appendClusterAt H cIdx (Sequent.mk [] [phi] [phi])]
        else [insertCellAt H (cIdx + 1) (.seq (Sequent.mk [] [phi] [phi])),
              insertCellAt H (cIdx + 1) (.cluster (Sequent.mk [] [phi] [phi]) [])]) -> Not (HyperSetEq H q) := by
      intro q hq; cases hcC : c with
      | seq sc =>
        have hf : (Cell.seq sc).isCluster = false := rfl
        rw [hcC, hf, ite_eq_right Bool.false_ne_true] at hq
        simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact not_hyperSetEq_insertCellAt _ _ _
      | cluster h t =>
        have ht' : (Cell.cluster h t).isCluster = true := rfl
        rw [hcC, ht', ite_eq_left rfl] at hq; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        . exact not_hyperSetEq_insertCellAt _ _ _
        . exact not_hyperSetEq_insertCellAt _ _ _
        . exact not_hyperSetEq_appendClusterAt _ (by rw [<- hcC]; exact hc)
    cases hN : H[cIdx + 1]? with
    | none => rw [hN] at hp1; exact False.elim (hNotBase p hp1 hp2)
    | some cn =>
      rw [hN] at hp1; dsimp at hp1; cases List.mem_append.mp hp1 with
      | inl hb => exact False.elim (hNotBase p hb hp2)
      | inr ht =>
        let nextPos := cellStart H (cIdx + 1); let sN := cellHead_m4 cn; have hcn0 := cellHead_getElem_m4 cn
        have hSeqN : seqAt H nextPos = some sN := by
          have hsa := seqAt_cellStart_add hN hcn0; rw [Nat.add_zero] at hsa; exact hsa
        have hp4_case : p = mapSeqAt H nextPos (addRhs (.glob phi)) -> hasAnnotation H phi := fun heq => by
          rw [heq] at hp2
          have hG := ((seqSetEqBool_iff.mp
            (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqN hp2)).2.1 (.glob phi)).mpr (List.mem_cons_self ..)
          have hlt : H.length - (cIdx + 1) < d := Eq.subst hd (Nat.sub_lt_sub_left
            (Nat.lt_trans (Nat.lt_succ_self cIdx) ((List.getElem?_eq_some_iff).mp hN).1) (Nat.lt_succ_self cIdx))
          exact ih (H.length - (cIdx + 1)) hlt (cIdx + 1) 0 cn sN rfl hN hcn0 hG
        cases hcn : cn.isCluster with
        | true => rw [hcn, ite_eq_left rfl] at ht
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; exact hp4_case ht
        | false =>
          rw [hcn, ite_eq_right Bool.false_ne_true] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht with | inl e => exact hp4_case e | inr e =>
            rw [e] at hp2; exact False.elim (hna (Exists.intro nextPos (Exists.intro sN (And.intro hSeqN
              (((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqN hp2)).2.2 phi).mpr
                (List.mem_cons_self ..))))))
  exact aux (H.length - cIdx) cIdx offset c s rfl hc hs hm

private theorem same_cell_relPos_or_eq {H : Hypersequent} {i j : Nat} {ei ej : Prod Nat (Prod Bool Sequent)}
    {si sj : Sequent} (hei : entryAt H i = some ei) (hej : entryAt H j = some ej)
    (hsi : seqAt H i = some si) (hsj : seqAt H j = some sj) (heq : ei.1 = ej.1) :
    RelPos H j i \/ (ej.2.1 = false /\ j = i) := by
  cases hcl : ej.2.1 with
  | true =>
    refine Or.inl (sameClusterPos_iff_relPos_symm.mp ?_).1
    unfold SameClusterPos sameClusterPosBool; rw [hej, hei]; simp [heq, hcl]
  | false =>
    refine Or.inr (And.intro rfl ?_)
    cases exists_cell_offset_of_seqAt_m4 hsj with | intro c1 h1' =>
    cases h1' with | intro o1 h1' => cases h1' with | intro cl1 h1' =>
    cases exists_cell_offset_of_seqAt_m4 hsi with | intro c2 h2' =>
    cases h2' with | intro o2 h2' => cases h2' with | intro cl2 h2' =>
    have hc1 := congrArg Prod.fst (Option.some.inj
      ((entryAt_cellStart_add h1'.1 h1'.2.1).symm.trans (by rw [<- h1'.2.2]; exact hej)))
    have hc2 := congrArg Prod.fst (Option.some.inj
      ((entryAt_cellStart_add h2'.1 h2'.2.1).symm.trans (by rw [<- h2'.2.2]; exact hei)))
    rw [<- hc1, <- hc2] at heq; subst heq; have hclEq : cl1 = cl2 := by rw [h1'.1] at h2'; cases h2'.1; rfl
    rw [hclEq] at h1'; cases hc2' : cl2 with
    | cluster _ _ =>
      rw [hc2'] at h1'; have hbad := congrArg (fun x => x.2.1)
        (Option.some.inj ((entryAt_cellStart_add h1'.1 h1'.2.1).symm.trans (by rw [<- h1'.2.2]; exact hej)))
      rw [hcl] at hbad; cases hbad
    | seq _ =>
      have ho1 : o1 = 0 := by
        have x := ((List.getElem?_eq_some_iff).mp h1'.2.1).1; rw [hc2'] at x; simp [Cell.seqs] at x; exact x
      have ho2 : o2 = 0 := by
        have x := ((List.getElem?_eq_some_iff).mp h2'.2.1).1; rw [hc2'] at x; simp [Cell.seqs] at x; exact x
      rw [h1'.2.2, h2'.2.2, ho1, ho2]

private theorem failure_truth_lemma4 {H : Hypersequent} (hwf : WellFormed H)
    (hfail : IsFailureHypersequent H) (psi : TenseFormula) :
    forall w : Ord2Below (oType H), forall s, seqAt H (posAt4 H w.1) = some s ->
      (MemL psi s.lhs -> eval (failureModel4 H) w psi) /\ (MemL psi s.rhs -> Not (eval (failureModel4 H) w psi)) := by
  have fail_map : forall {r : RuleId} {pos : Nat} {f : Sequent -> Sequent} {s : Sequent},
      seqAt H pos = some s -> applyRule H r = some [mapSeqAt H pos f] -> seqSetEqBool s (f s) = true := by
    intro r pos f s hseq hApp; cases hfail r _ hApp with | intro p hp =>
    have hp1 := hp.1; have hp2 := hp.2
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1; rw [hp1] at hp2
    exact seqSetEqBool_of_hyperSetEq_mapSeqAt hseq hp2
  have fail_lhs_mem : forall {r : RuleId} {pos : Nat} {f : Sequent -> Sequent} {s : Sequent} {chi : TenseFormula},
      seqAt H pos = some s -> applyRule H r = some [mapSeqAt H pos f] -> MemL chi (f s).lhs -> MemL chi s.lhs :=
    fun hs hApp hm => ((seqSetEqBool_iff.mp (fail_map hs hApp)).1 _).mpr hm
  have fail_rhs_mem : forall {r : RuleId} {pos : Nat} {f : Sequent -> Sequent} {s : Sequent} {chi : TenseFormula},
      seqAt H pos = some s -> applyRule H r = some [mapSeqAt H pos f] -> MemL chi (f s).rhs -> MemL chi s.rhs :=
    fun hs hApp hm => ((seqSetEqBool_iff.mp (fail_map hs hApp)).2.1 _).mpr hm
  have rel_refl_cl : forall {p : Nat}, RelPos H p p -> isClusterAt H p = true := fun {p} hr =>
    Classical.byContradiction fun hnc => relPos_nonrefl_of_not_cluster
      (by cases hb : isClusterAt H p with | false => rfl | true => exact False.elim (hnc hb)) hr
  induction psi with
  | bot =>
    intro w s hs; refine And.intro (fun hbot => False.elim ?_) (fun _ h => h)
    cases hfail (.bot (posAt4 H w.1)) []
      (by simp only [applyRule, hs, List.contains_iff_mem.mpr hbot, ite_true]) with
    | intro _ hp => cases hp.1
  | var p =>
    intro w s hs
    refine And.intro (fun hp => by simp only [eval, failureModel4, hs, List.contains_iff_mem.mpr hp])
      (fun hpr hev => ?_)
    simp only [eval, failureModel4, hs] at hev
    cases hfail (.ax (posAt4 H w.1) (.var p)) []
      (by simp only [applyRule, hs, hev, List.contains_iff_mem.mpr hpr, Bool.and_self, ite_true]) with
    | intro _ hp => cases hp.1
  | imp a b iha ihb =>
    intro w s hs; refine And.intro (fun hab ha => ?_) (fun hab h => ?_)
    . cases hfail (.impL (posAt4 H w.1) a b)
          [mapSeqAt H (posAt4 H w.1) (addRhs a), mapSeqAt H (posAt4 H w.1) (addLhs b)]
          (by simp only [applyRule, hs, List.contains_iff_mem.mpr hab, ite_true]) with | intro p hp =>
      have hp1 := hp.1; have hp2 := hp.2
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1
      cases hp1 with
      | inl e => rw [e] at hp2; exact False.elim ((iha w s hs).2 (((seqSetEqBool_iff.mp
          (seqSetEqBool_of_hyperSetEq_mapSeqAt hs hp2)).2.1 a).mpr (List.mem_cons_self ..)) ha)
      | inr e => rw [e] at hp2; exact (ihb w s hs).1 (((seqSetEqBool_iff.mp
          (seqSetEqBool_of_hyperSetEq_mapSeqAt hs hp2)).1 b).mpr (List.mem_cons_self ..))
    . have hApp : applyRule H (.impR (posAt4 H w.1) a b) =
          some [mapSeqAt H (posAt4 H w.1) (fun q => addRhs b (addLhs a q))] := by
        simp only [applyRule, hs, List.contains_iff_mem.mpr hab, ite_true]
      exact (ihb w s hs).2 (fail_rhs_mem hs hApp (List.mem_cons_self ..))
        (h ((iha w s hs).1 (fail_lhs_mem hs hApp (List.mem_cons_self ..))))
  | glob phi ih =>
    intro w s hs; refine And.intro (fun hG v hv => ?_) (fun hG hev => ?_)
    . have hrel := posAt4_mono w.2 v.2 hv; cases posAt4_entry v.2 with | intro _ hvE =>
      cases hvE with | intro _ hvE => cases hvE with | intro sv hvE =>
      have hsv := hvE.2.2.2.2.1; have hvp := hvE.2.2.2.2.2
      exact (ih v sv hsv).1 (match (inferInstance : Decidable (posAt4 H w.1 = posAt4 H v.1)) with
        | .isTrue heq => by
          have hcl : isClusterAt H (posAt4 H w.1) = true := rel_refl_cl (by rw [<- heq] at hrel; exact hrel)
          have hevs : sv = s := by rw [<- heq, hs] at hsv; cases hsv; rfl
          rw [hevs]; exact fail_lhs_mem hs (by simp [applyRule, hcl, hs, hG] :
            applyRule H (.globClL (posAt4 H w.1) phi) = some [mapSeqAt H (posAt4 H w.1) (addLhs phi)])
            (List.mem_cons_self ..)
        | .isFalse hne => fail_lhs_mem hsv (by
            have hrelB : relPosBool H (posAt4 H w.1) (posAt4 H v.1) = true := hrel
            simp only [applyRule, bne_iff_ne.mpr hne, hrelB, Bool.and_self, ite_true, hs, decide_eq_true hvp,
              List.contains_iff_mem.mpr hG] :
            applyRule H (.globL (posAt4 H w.1) (posAt4 H v.1) phi) =
              some [mapSeqAt H (posAt4 H v.1) (fun q => addLhs phi (addLhs (.glob phi) q))])
            (List.mem_cons_self ..))
    . cases posAt4_entry w.2 with | intro _ hwE => cases hwE with | intro _ hwE => cases hwE with | intro sw hwE =>
      have hswEq : sw = s := by rw [hwE.2.2.2.2.1] at hs; cases hs; rfl
      rw [hswEq] at hwE
      cases failure_globR_hasAnn4 hfail hwE.1 hwE.2.1 hG with | intro iAnn ha2 =>
      cases ha2 with | intro sAnn ha2 =>
      have hiAnnLt := seqAt_lt_len_m4 ha2.1; have hphiR := hwf.ann_in_rhs iAnn sAnn ha2.1 phi ha2.2
      have hrel : RelPos H (posAt4 H w.1) iAnn := by
        cases entryAt_of_lt_len_m4 (seqAt_lt_len_m4 hs) with | intro ep hep =>
        cases entryAt_of_lt_len_m4 hiAnnLt with | intro ea hea =>
        cases Nat.lt_trichotomy ea.1 ep.1 with
        | inl hlt =>
          have hst : strictRelPosBool H iAnn (posAt4 H w.1) = true := by
            unfold strictRelPosBool; rw [hea, hep]; exact decide_eq_true hlt
          cases hfail (.annG iAnn (posAt4 H w.1) phi) [] (by simp [applyRule, hst, ha2.1, hs, ha2.2, hG]) with
          | intro _ hp => cases hp.1
        | inr hr => cases hr with
          | inl heq => cases same_cell_relPos_or_eq hea hep ha2.1 hs heq with
            | inl h => exact h | inr h =>
              have heqi : iAnn = posAt4 H w.1 := h.2.symm
              have hnc : isClusterAt H iAnn = false := by unfold isClusterAt; rw [heqi, hep]; exact h.1
              have hse : sAnn = s := by rw [heqi, hs] at ha2; cases ha2.1; rfl
              have hG' : MemL (.glob phi) sAnn.rhs := by rw [hse]; exact hG
              cases hfail (.annGCl iAnn phi) [] (by simp [applyRule, hnc, ha2.1, ha2.2, hG']) with
              | intro _ hp => cases hp.1
          | inr hgt => exact (strictRelPos_iff_relPos_not_symm.mp
              (by unfold StrictRelPos strictRelPosBool; rw [hep, hea]; exact decide_eq_true hgt)).1
      cases posAt4_witness_above w.2 hiAnnLt hrel with | intro w' hw' =>
      exact (ih (Subtype.mk w' hw'.2.1) sAnn (by rw [hw'.2.2]; exact ha2.1)).2 hphiR
        (hev (Subtype.mk w' hw'.2.1) hw'.1)
  | hist phi ih =>
    have hist_rhs : forall (cIdx offset : Nat) (c : Cell) (s : Sequent) (w : Ord2Below (oType H)),
        H[cIdx]? = some c -> c.seqs[offset]? = some s -> posAt4 H w.1 = cellStart H cIdx + offset ->
        MemL (.hist phi) s.rhs -> Not (eval (failureModel4 H) w (.hist phi)) := by
      intro cIdx; induction cIdx using Nat.lt_wfRel.wf.induction with | h cIdx ihC =>
      intro offset c s w hc hs hpos hm hev
      cases hfail (.histR cIdx offset phi) (histRPremises H cIdx phi)
          (by simp only [applyRule, hc, hs, List.contains_iff_mem.mpr hm, ite_true]) with | intro p hp =>
      have hp1 := hp.1; have hp2 := hp.2
      unfold histRPremises at hp1; cases cIdx with
      | zero => dsimp at hp1; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1
                rw [hp1] at hp2; exact not_hyperSetEq_insertCellAt _ _ _ hp2
      | succ k => dsimp at hp1; cases hk : H[k]? with
        | none => rw [hk] at hp1; dsimp at hp1; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1
                  rw [hp1] at hp2; exact not_hyperSetEq_insertCellAt _ _ _ hp2
        | some cp =>
          rw [hk] at hp1; dsimp at hp1
          let prevPos := cellStart H k; let sP := cellHead_m4 cp; have hcp0 := cellHead_getElem_m4 cp
          have hSeqP := seqAt_cellStart_add hk hcp0; rw [Nat.add_zero] at hSeqP
          let wp := cellOrd H k; have hkLt : k < H.length := ((List.getElem?_eq_some_iff).mp hk).1
          have hwpLt : ord2Lt wp (oType H) := by
            have ht := cellOrd_strict_mono hkLt (Nat.le_refl H.length); unfold cellOrd at ht
            rw [List.take_length] at ht; exact ht
          have hwpFind : findCell H wp = k := Nat.le_antisymm
            (Nat.le_of_lt_succ ((findCell_lt_iff hwpLt (Nat.succ_le_of_lt hkLt)).mpr (cellOrd_lt_succ hk)))
            (Nat.le_of_not_lt (fun hbad => ord2Lt_irrefl _ ((findCell_lt_iff hwpLt (Nat.le_of_lt hkLt)).mp hbad)))
          have hwpPos : posAt4 H wp = prevPos := by
            unfold posAt4; dsimp; rw [hwpFind, hk]
            cases cp with | seq _ => rfl | cluster _ _ => simp [wp, prevPos]
          have hwp_lt : ord2Lt wp w.1 := by
            cases findCell_spec w.2 with | intro _ hcW =>
            have hcW2 := hcW.2.1
            have hcWI : findCell H w.1 = k + 1 := by
              cases posAt4_entry w.2 with | intro _ hwE =>
              cases hwE with | intro _ hwE => cases hwE with | intro _ hwE =>
              have h1 := entryAt_cellStart_add hc hs; have h2 := hwE.2.2.2.1; rw [hpos] at h2
              exact (congrArg Prod.fst (Option.some.inj (h1.symm.trans h2))).symm
            rw [hcWI] at hcW2
            exact hcW2.elim (ord2Lt_trans (cellOrd_lt_succ hk)) (fun e => Eq.subst e (cellOrd_lt_succ hk))
          have hp2_case : p = mapSeqAt H prevPos (addRhs (.hist phi)) -> False := fun heq => by
            rw [heq] at hp2
            exact ihC k (Nat.lt_succ_self k) 0 cp sP (Subtype.mk wp hwpLt) hk hcp0 (by rw [hwpPos, Nat.add_zero])
              (((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqP hp2)).2.1 (.hist phi)).mpr
                (List.mem_cons_self ..)) (fun v hv => hev v (ord2Lt_trans hv hwp_lt))
          cases hcp : cp.isCluster with
          | true => rw [hcp, ite_eq_left rfl] at hp1; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1
                    cases hp1 with
                    | inl e => rw [e] at hp2; exact not_hyperSetEq_insertCellAt _ _ _ hp2 | inr e => exact hp2_case e
          | false => rw [hcp, ite_eq_right Bool.false_ne_true] at hp1
                     simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1
                     rcases hp1 with e | e | e
                     . rw [e] at hp2; exact not_hyperSetEq_insertCellAt _ _ _ hp2
                     . exact hp2_case e
                     . rw [e] at hp2
                       exact (ih (Subtype.mk wp hwpLt) _ (by rw [hwpPos]; exact hSeqP)).2 (((seqSetEqBool_iff.mp
                         (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqP hp2)).2.1 phi).mpr (List.mem_cons_self ..))
                         (hev (Subtype.mk wp hwpLt) hwp_lt)
    intro w s hs; refine And.intro (fun hH v hv => ?_) (fun hH => ?_)
    . have hrel := posAt4_mono v.2 w.2 hv
      cases posAt4_entry v.2 with | intro _ hvE => cases hvE with | intro _ hvE => cases hvE with | intro sv hvE =>
      have hsv := hvE.2.2.2.2.1; have hvp := hvE.2.2.2.2.2
      exact (ih v sv hsv).1 (match (inferInstance : Decidable (posAt4 H v.1 = posAt4 H w.1)) with
        | .isTrue heq => by
          have hcl : isClusterAt H (posAt4 H w.1) = true := rel_refl_cl (by rw [heq] at hrel; exact hrel)
          have hevs : sv = s := by rw [heq, hs] at hsv; cases hsv; rfl
          rw [hevs]; exact fail_lhs_mem hs (by simp [applyRule, hcl, hs, hH] :
            applyRule H (.histClL (posAt4 H w.1) phi) = some [mapSeqAt H (posAt4 H w.1) (addLhs phi)])
            (List.mem_cons_self ..)
        | .isFalse hne => fail_lhs_mem hsv (by
            have hrelB : relPosBool H (posAt4 H v.1) (posAt4 H w.1) = true := hrel
            simp only [applyRule, bne_iff_ne.mpr hne, hrelB, Bool.and_self, ite_true, hs, decide_eq_true hvp,
              List.contains_iff_mem.mpr hH] :
            applyRule H (.histL (posAt4 H v.1) (posAt4 H w.1) phi) =
              some [mapSeqAt H (posAt4 H v.1) (fun q => addLhs phi (addLhs (.hist phi) q))])
            (List.mem_cons_self ..))
    . cases posAt4_entry w.2 with | intro _ hwE =>
      cases hwE with | intro offset hwE => cases hwE with | intro sw hwE =>
      have hswEq : sw = s := by rw [hwE.2.2.2.2.1] at hs; cases hs; rfl
      rw [hswEq] at hwE; exact hist_rhs (findCell H w.1) offset _ s w hwE.1 hwE.2.1 hwE.2.2.1 hH

/-- Canonical periodic counter-model on `Ord2Frame (oType H)` for any well-formed failure hypersequent
(Proposition 3.13 sharpened for bounded ordinal completeness). -/
theorem prop_3_13_ord2Frame_counterModel {H : Hypersequent} (hwf : WellFormed H) (hfail : IsFailureHypersequent H) :
    Exists fun val : Nat -> Ord2Below (oType H) -> Prop =>
      let M : Model (Ord2Below (oType H)) := { frame := Ord2Frame (oType H), val := val }
      Exists fun E : Embedding H M.frame => IsCounterModelOf M H E := by
  let M := failureModel4 H; let E := failureEmbedding4 H
  refine Exists.intro M.val (Exists.intro E (And.intro (fun i s phi hi hseq ha w hnw => ?_)
    (fun i s hi hseq beta hbeta => ?_)))
  . change ord2Lt w.1 (muOrd4 H i); cases entryAt_of_lt_len_m4 hi with | intro ei hei =>
    have hmu : muOrd4 H i = cellOrd H (ei.1 + 1) := by unfold muOrd4; rw [hei]
    rw [hmu]; have hiff := posAt4_lt_cellOrd_iff w.2 hi; rw [hei] at hiff
    simp only [Option.getD_some] at hiff; rw [hiff]
    cases posAt4_entry w.2 with | intro _ hwE => cases hwE with | intro _ hwE => cases hwE with | intro sw hwE =>
    have hsj := hwE.2.2.2.2.1
    cases entryAt_of_lt_len_m4 hwE.2.2.2.2.2 with | intro ej hej => cases Nat.lt_trichotomy ei.1 ej.1 with
    | inl hlt =>
      have hst : strictRelPosBool H i (posAt4 H w.1) = true := by
        unfold strictRelPosBool; rw [hei, hej]; exact decide_eq_true hlt
      cases hfail (.annGBar i (posAt4 H w.1) phi) _ (by simp [applyRule, hst, hseq, hwE.2.2.2.2.2, ha] :
          applyRule H (.annGBar i (posAt4 H w.1) phi) = some [mapSeqAt H (posAt4 H w.1) (addLhs phi)]) with
      | intro p hp =>
      have hp1 := hp.1; have hp2 := hp.2
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp1; rw [hp1] at hp2
      exact False.elim (hnw ((failure_truth_lemma4 hwf hfail phi w sw hsj).1
        (((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hsj hp2)).1 phi).mpr (List.mem_cons_self ..))))
    | inr hr => cases hr with
      | inl heq =>
        cases same_cell_relPos_or_eq hei hej hseq hsj heq with | inl h => exact Or.inl h | inr h => exact Or.inr h.2
      | inr hgt => exact Or.inl (strictRelPos_iff_relPos_not_symm.mp
          (by unfold StrictRelPos strictRelPosBool; rw [hej, hei]; exact decide_eq_true hgt)).1
  . change ord2Lt beta.1 (muOrd4 H i) at hbeta; cases entryAt_of_lt_len_m4 hi with | intro ei hei =>
    have hmu : muOrd4 H i = cellOrd H (ei.1 + 1) := by unfold muOrd4; rw [hei]
    rw [hmu] at hbeta; have hiff := posAt4_lt_cellOrd_iff beta.2 hi; rw [hei] at hiff
    simp only [Option.getD_some] at hiff; rw [hiff] at hbeta
    have hex : Exists fun w => ord2Le beta.1 w /\ ord2Lt w (oType H) /\ posAt4 H w = i := match hbeta with
      | .inl hrel => by
        cases posAt4_witness_above beta.2 hi hrel with | intro w' hw' =>
        exact Exists.intro w' (And.intro (Or.inl hw'.1) hw'.2)
      | .inr heq => Exists.intro beta.1 (And.intro (Or.inr rfl) (And.intro beta.2 heq))
    cases hex with | intro w hw =>
    have hsw : seqAt H (posAt4 H w) = some s := by rw [hw.2.2]; exact hseq
    have hiffW := posAt4_lt_cellOrd_iff hw.2.1 hi; rw [hei] at hiffW; simp only [Option.getD_some] at hiffW
    refine Exists.intro (Subtype.mk w hw.2.1) (And.intro (hw.1.elim Or.inl (fun e => Or.inr (Subtype.ext e)))
      (And.intro (by change ord2Lt w (muOrd4 H i); rw [hmu]; exact hiffW.mpr (Or.inr hw.2.2)) (fun hsat => ?_)))
    cases hsat (fun phi hp => (failure_truth_lemma4 hwf hfail phi (Subtype.mk w hw.2.1) s hsw).1 hp) with
    | intro psi hpsi =>
    exact (failure_truth_lemma4 hwf hfail psi (Subtype.mk w hw.2.1) s hsw).2 hpsi.1 hpsi.2

/-- Embedding of `Ord2Frame b` into `Ord2Frame bound` whenever `b <= bound`. -/
theorem ord2Frame_le_of_ord2Le {b bound : Ord2} (hle : ord2Le b bound) : FrameLeOrd2 (Ord2Frame b) bound :=
  Exists.intro Subtype.val (And.intro (fun a => hle.elim (ord2Lt_trans a.2) (fun e => by rw [<- e]; exact a.2))
    (fun _ _ h => h))

private inductive SearchBranchPrefix (H0 : Hypersequent) : Hypersequent -> Nat -> Prop where
  | base : SearchBranchPrefix H0 H0 0
  | step {H p : Hypersequent} {n : Nat} {r : RuleId} {ps : List Hypersequent} :
      SearchBranchPrefix H0 H n -> chooseRule H = some (r, ps) -> MemL p ps -> SearchBranchPrefix H0 p (n + 1)

private theorem searchBranchPrefix_extend {H0 H : Hypersequent} {n : Nat} (hp : SearchBranchPrefix H0 H n) :
    forall rest, SearchBranch H rest -> Exists fun br => SearchBranch H0 br /\ br.length = n + rest.length := by
  induction hp with
  | base => intro rest hbr; exact Exists.intro rest (And.intro hbr (Nat.zero_add _).symm)
  | step _ hCh hMem ih =>
    intro rest hbr
    cases ih (_ :: rest) (SearchBranch.step _ _ _ _ rest hCh hMem hbr) with | intro br hbr =>
    exact Exists.intro br (And.intro hbr.1 (by rw [hbr.2, List.length_cons, Nat.add_assoc, Nat.add_comm 1]))

private theorem searchBranchPrefix_le_bound {H0 H : Hypersequent} {n : Nat}
    (hwf0 : WellFormed H0) (hp : SearchBranchPrefix H0 H n) : n <= branchBound H0 := by
  cases searchBranchPrefix_extend hp [] (SearchBranch.done H) with | intro br hbr =>
  have hle := lemma_3_14_small_branch hwf0 hbr.1; rw [hbr.2, List.length_nil, Nat.add_zero] at hle; exact hle

private theorem validBelowOrd2_premises {bound : Ord2} {H : Hypersequent} (hv : ValidBelowOrd2 bound H)
    {r : RuleId} {ps : List Hypersequent} (hApp : applyRule H r = some ps) :
    forall p, MemL p ps -> ValidBelowOrd2 bound p := by
  intro p hp _ M Ep hle hann; cases Classical.em (IsModelOf M p Ep) with | inl hm => exact hm | inr hnm =>
    cases applyRule_invertible hApp hp ((not_isModel_iff_isCounterModel hann).mp hnm) with | intro E0 hcm0 =>
    exact False.elim (isCounterModel_not_isModel hcm0 (hv M E0 hle hcm0.1))

private theorem ord2Le_of_ltBool_false {a b : Ord2} (h : ord2LtBool b a = false) : ord2Le a b :=
  match ord2Lt_trich a b with
  | .inl hl => Or.inl hl | .inr (.inl e) => Or.inr e
  | .inr (.inr hl) => False.elim (by rw [ord2LtBool_iff.mpr hl] at h; cases h)

private theorem completeness_leaf_contra {bound : Ord2} {H : Hypersequent} (hwf : WellFormed H)
    (hv : ValidBelowOrd2 bound H) (hOrd : ord2LtBool bound (oType H) = false) (hCh : chooseRule H = none) : False := by
  cases prop_3_13_ord2Frame_counterModel hwf (chooseRule_none_isFailure hCh) with | intro val hCM =>
  cases hCM with | intro E hcm =>
  exact isCounterModel_not_isModel hcm (hv { frame := Ord2Frame (oType H), val := val } E
    (ord2Frame_le_of_ord2Le (ord2Le_of_ltBool_false hOrd)) hcm.1)

private theorem completeness_bounded_aux {bound : Ord2} {H0 : Hypersequent} (hwf0 : WellFormed H0) :
    forall fuel H n, WellFormed H -> SearchBranchPrefix H0 H n ->
      branchBound H0 - n <= fuel -> ValidBelowOrd2 bound H -> Derivable (some bound) H := by
  intro fuel; induction fuel with
  | zero => intro H n hwf hp hfuel hv; cases hOrd : ord2LtBool bound (oType H) with
    | true => exact Derivable.ord_close rfl (ord2LtBool_iff.mp hOrd)
    | false => cases hCh : chooseRule H with
      | none => exact False.elim (completeness_leaf_contra hwf hv hOrd hCh)
      | some rp => cases rp with | mk r ps => cases ps with
        | nil => exact Derivable.step r (chooseRule_some_spec hCh).1 (fun _ hm => by cases hm)
        | cons _ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le
            (Nat.lt_succ_self n) (searchBranchPrefix_le_bound hwf0 (SearchBranchPrefix.step hp hCh
              (List.mem_cons_self ..))))) hfuel))
  | succ k ih => intro H n hwf hp hfuel hv; cases hOrd : ord2LtBool bound (oType H) with
    | true => exact Derivable.ord_close rfl (ord2LtBool_iff.mp hOrd)
    | false => cases hCh : chooseRule H with
      | none => exact False.elim (completeness_leaf_contra hwf hv hOrd hCh)
      | some rp => cases rp with | mk r ps =>
          have hspec := chooseRule_some_spec hCh
          refine Derivable.step r hspec.1 (fun p hmem => ?_)
          have hp' := SearchBranchPrefix.step hp hCh hmem
          have hltB := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (searchBranchPrefix_le_bound hwf0 hp')
          have hsub : branchBound H0 - (n + 1) <= k := by
            have hsubEq : branchBound H0 - n = (branchBound H0 - (n + 1)) + 1 := by
              rw [Nat.sub_succ]; exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hltB)).symm
            rw [hsubEq] at hfuel; exact Nat.le_of_succ_le_succ hfuel
          exact ih p (n + 1) (applyRule_preserves_wellFormed hwf hspec.1 p hmem) hp' hsub
            (validBelowOrd2_premises hv hspec.1 p hmem)

/-- Bounded ordinal completeness (Proposition 4.2): every well-formed hypersequent valid on all
frames of order type `<= bound` is derivable in `HK_t L_l.3 + (ord_bound)`. -/
theorem prop_4_2_bounded_complete {bound : Ord2} {H : Hypersequent}
    (hwf : WellFormed H) (hv : ValidBelowOrd2 bound H) : Derivable (some bound) H :=
  completeness_bounded_aux hwf (branchBound H) H 0 hwf SearchBranchPrefix.base
    (by rw [Nat.sub_zero]; exact Nat.le_refl _) hv

/-- Exact equivalence for Proposition 4.2: derivability in `HK_t L_l.3 + (ord_bound)` coincides
with validity across all frames of order type `<= bound`. -/
theorem prop_4_2_bounded_iff {bound : Ord2} {H : Hypersequent} (hwf : WellFormed H) :
    Derivable (some bound) H <-> ValidBelowOrd2 bound H :=
  Iff.intro (derivable_bounded_valid hwf) (prop_4_2_bounded_complete hwf)

/-- Well-formedness of a singleton unannotated formula sequent `|- phi`. -/
theorem wellFormed_singleton_seq (phi : TenseFormula) :
    WellFormed [Cell.seq (Sequent.mk [] [phi] [])] where
  nonempty := by intro h; cases h
  ann_in_rhs := fun i _ hs _ hm => by cases i with
    | zero => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs; subst hs; cases hm
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs; cases hs
  unique_pos := fun i1 _ _ _ _ hs1 _ ha1 _ => by cases i1 with
    | zero => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs1; subst hs1; cases ha1
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs1; cases hs1
  nodup_ann := fun i _ hs => by cases i with
    | zero => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs; subst hs; exact trivial
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs; cases hs

/-- Single-formula equivalence for Proposition 4.2 over ordinals `<= bound`. -/
theorem prop_4_2_formula_bounded_iff (bound : Ord2) (phi : TenseFormula) :
    Derivable (some bound) [Cell.seq (Sequent.mk [] [phi] [])] <->
      ValidBelowOrd2 bound [Cell.seq (Sequent.mk [] [phi] [])] :=
  prop_4_2_bounded_iff (wellFormed_singleton_seq phi)

/-! ## Section 2: Order-Type Collapse and Proposition 4.4 -/

/-- Maximum element of a nonempty bounded predicate over `Nat`. -/
theorem nat_max_of_bounded (P : Nat -> Prop) (ub : Nat)
    (hne : Exists fun n => P n) (hub : forall n, P n -> n <= ub) :
    Exists fun m => P m /\ forall n, P n -> n <= m := by
  induction ub generalizing P with
  | zero => cases hne with | intro n hn =>
    have h0 : n = 0 := Nat.eq_zero_of_le_zero (hub n hn); subst h0
    exact Exists.intro 0 (And.intro hn (fun k hk => hub k hk))
  | succ k ih => cases Classical.em (P (k + 1)) with
    | inl hp => exact Exists.intro (k + 1) (And.intro hp hub)
    | inr hnp => refine ih P hne (fun n hn => (Nat.lt_or_eq_of_le (hub n hn)).elim
        Nat.le_of_lt_succ (fun heq => False.elim (hnp (Eq.subst heq hn))))

private theorem exists_ord2Sup (Q : Ord2 -> Prop) (B : Ord2) (hB : forall r, Q r -> ord2Lt r B) :
    Exists fun s : Ord2 => (forall r, Q r -> ord2Lt r s) /\
      (forall U : Ord2, (forall r, Q r -> ord2Lt r U) -> ord2Le s U) /\
      (forall y : Ord2, ord2Lt y s -> Exists fun r => Q r /\ ord2Le y r) := by
  cases Classical.em (Exists fun r => Q r) with
  | inr hne => exact Exists.intro (0, 0) (And.intro (fun r hr => False.elim (hne (Exists.intro r hr)))
      (And.intro (fun _ _ => ord2Zero_le _) (fun y hy => match hy with
        | .inl h => False.elim (Nat.not_lt_zero _ h) | .inr h => False.elim (Nat.not_lt_zero _ h.2))))
  | inl hne =>
    have hneK : Exists fun k => Exists fun m => Q (k, m) := by
      cases hne with | intro r hr => exact Exists.intro r.1 (Exists.intro r.2 hr)
    cases nat_max_of_bounded (fun k => Exists fun m => Q (k, m)) B.1 hneK
      (fun k hk => by cases hk with | intro m hm =>
        exact match hB (k, m) hm with | .inl h => Nat.le_of_lt h | .inr h => Nat.le_of_eq h.1) with
    | intro kMax hkMaxP =>
    have hk1 := hkMaxP.1; have hk2 := hkMaxP.2
    have hkMax : forall r, Q r -> r.1 <= kMax := fun r hr => hk2 r.1 (Exists.intro r.2 hr)
    cases Classical.em (Exists fun u => forall m, Q (kMax, m) -> m <= u) with
    | inl hub =>
      cases hub with | intro u hu =>
      cases nat_max_of_bounded (fun m => Q (kMax, m)) u hk1 hu with | intro mMax hmMax =>
      have hm1 := hmMax.1; have hm2 := hmMax.2
      refine Exists.intro (kMax, mMax + 1) (And.intro ?_ (And.intro ?_ ?_))
      . intro r hr; cases Nat.lt_or_eq_of_le (hkMax r hr) with
        | inl h => exact Or.inl h
        | inr e => exact Or.inr (And.intro e (Nat.lt_succ_of_le (hm2 r.2 (by cases r; dsimp at e; subst e; exact hr))))
      . intro U hU; cases hU (kMax, mMax) hm1 with
        | inl h => exact Or.inl (Or.inl h)
        | inr h => cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h.2) with
          | inl hs => exact Or.inl (Or.inr (And.intro h.1 hs)) | inr he => cases U; exact Or.inr (Prod.ext h.1 he)
      . intro y hy; refine Exists.intro (kMax, mMax) (And.intro hm1 ?_); cases hy with
        | inl h => exact Or.inl (Or.inl h)
        | inr h => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h.2) with
          | inl hlt => exact Or.inl (Or.inr (And.intro h.1 hlt)) | inr he => cases y; exact Or.inr (Prod.ext h.1 he)
    | inr hub =>
      refine Exists.intro (kMax + 1, 0)
        (And.intro (fun r hr => Or.inl (Nat.lt_succ_of_le (hkMax r hr))) (And.intro ?_ ?_))
      . intro U hU; cases hk1 with | intro m0 hm0 =>
        have hkLe : kMax <= U.1 := match hU (kMax, m0) hm0 with | .inl h => Nat.le_of_lt h | .inr h => Nat.le_of_eq h.1
        have hkLt : kMax < U.1 := (Nat.lt_or_eq_of_le hkLe).elim id (fun e => False.elim (hub (Exists.intro U.2
          (fun m hm => match hU (kMax, m) hm with
            | .inl h => False.elim (Nat.lt_irrefl _ (by rw [<- e] at h; exact h)) | .inr h2 => Nat.le_of_lt h2.2))))
        cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hkLt) with
        | inl h => exact Or.inl (Or.inl h)
        | inr e => cases U with | mk _ ub => cases ub with
          | zero => exact Or.inr (Prod.ext e rfl) | succ bm => exact Or.inl (Or.inr (And.intro e (Nat.zero_lt_succ bm)))
      . intro y hy; have hyLe : y.1 <= kMax := match hy with
          | .inl h => Nat.le_of_lt_succ h | .inr h => False.elim (Nat.not_lt_zero _ h.2)
        cases Nat.lt_or_eq_of_le hyLe with
        | inl h => cases hk1 with | intro m0 hm0 => exact Exists.intro (kMax, m0) (And.intro hm0 (Or.inl (Or.inl h)))
        | inr e =>
          have hExM : Exists fun m => Q (kMax, m) /\ y.2 < m :=
            match Classical.em (Exists fun m => Q (kMax, m) /\ y.2 < m) with
            | .inl h => h | .inr hno => False.elim (hub (Exists.intro y.2 (fun m hm =>
                match Nat.lt_trichotomy y.2 m with
              | .inl hlt => False.elim (hno (Exists.intro m (And.intro hm hlt)))
              | .inr (.inl eq) => Nat.le_of_eq eq.symm | .inr (.inr hgt) => Nat.le_of_lt hgt)))
          cases hExM with | intro m hmP =>
          exact Exists.intro (kMax, m) (And.intro hmP.1 (Or.inl (Or.inr (And.intro e hmP.2))))

private noncomputable def ord2Sup (Q : Ord2 -> Prop) (B : Ord2) (hB : forall r, Q r -> ord2Lt r B) : Ord2 :=
  Classical.choose (exists_ord2Sup Q B hB)

private theorem ord2Sup_props (Q : Ord2 -> Prop) (B : Ord2) (hB : forall r, Q r -> ord2Lt r B) :
    (forall r, Q r -> ord2Lt r (ord2Sup Q B hB)) /\
    (forall U : Ord2, (forall r, Q r -> ord2Lt r U) -> ord2Le (ord2Sup Q B hB) U) /\
    (forall y : Ord2, ord2Lt y (ord2Sup Q B hB) -> Exists fun r => Q r /\ ord2Le y r) :=
  Classical.choose_spec (exists_ord2Sup Q B hB)

private noncomputable def rankSub {alpha : Type} (F : WellOrderFrame alpha) {f : alpha -> Ord2}
    (hfM : forall a b, F.lt a b -> ord2Lt (f a) (f b)) (a : alpha) : { r : Ord2 // ord2Le r (f a) } :=
  F.wf.fix (C := fun a => { r : Ord2 // ord2Le r (f a) }) (fun a rec =>
    let Q : Ord2 -> Prop := fun r => Exists fun x => Exists fun hx : F.lt x a => r = (rec x hx).1
    have hBound : forall r, Q r -> ord2Lt r (f a) := fun r hr => by
      cases hr with | intro x hx => cases hx with | intro hxa hrEq =>
      rw [hrEq]
      exact (rec x hxa).2.elim (fun hl => ord2Lt_trans hl (hfM x a hxa)) (fun he => by rw [he]; exact hfM x a hxa)
    Subtype.mk (ord2Sup Q (f a) hBound) ((ord2Sup_props Q (f a) hBound).2.1 (f a) hBound)) a

private theorem rankSub_unfold {alpha : Type} (F : WellOrderFrame alpha) {f : alpha -> Ord2}
    (hfM : forall a b, F.lt a b -> ord2Lt (f a) (f b)) (a : alpha) :
    (rankSub F hfM a).1 = ord2Sup (fun r => Exists fun x => Exists fun _ : F.lt x a => r = (rankSub F hfM x).1)
      (f a) (fun r hr => by
        cases hr with | intro x hx => cases hx with | intro hxa hrEq =>
        rw [hrEq]; exact (rankSub F hfM x).2.elim (fun hl => ord2Lt_trans hl (hfM x a hxa))
          (fun he => by rw [he]; exact hfM x a hxa)) := by
  conv => lhs; unfold rankSub; rw [WellFounded.fix_eq]
  rfl

/-- Collapse theorem: every well-ordered frame bounded by `bound : Ord2` is order-isomorphic
to `Ord2Frame b` for some `b <= bound`. -/
theorem frameLeOrd2_iso_exists {alpha : Type} (F : WellOrderFrame alpha) (bound : Ord2)
    (hle : FrameLeOrd2 F bound) : Exists fun b : Ord2 => ord2Le b bound /\ FrameIsoOrd2 F b := by
  cases hle with | intro f hf =>
  have hf1 := hf.1; have hf2 := hf.2
  let rank : alpha -> Ord2 := fun a => (rankSub F hf2 a).1
  have hRankLtB : forall a, ord2Lt (rank a) bound := fun a => by
    dsimp only [rank]
    exact (rankSub F hf2 a).2.elim (fun hl => ord2Lt_trans hl (hf1 a)) (fun he => by rw [he]; exact hf1 a)
  have hRankMono : forall a b, F.lt a b -> ord2Lt (rank a) (rank b) := fun a b hab => by
    change ord2Lt (rankSub F hf2 a).1 (rankSub F hf2 b).1; rw [rankSub_unfold F hf2 b]
    exact (ord2Sup_props _ _ _).1 _ (Exists.intro a (Exists.intro hab rfl))
  let Qtop : Ord2 -> Prop := fun r => Exists fun a => r = rank a
  have hQtopB : forall r, Qtop r -> ord2Lt r bound := fun r hr => by
    cases hr with | intro a ha => rw [ha]; exact hRankLtB a
  let b := ord2Sup Qtop bound hQtopB
  have hSurj : forall y : Ord2Below b, Exists fun a => rank a = y.1 := fun y => by
    cases (ord2Sup_props Qtop bound hQtopB).2.2 y.1 y.2 with | intro r0 hr0 =>
    cases hr0.1 with | intro a ha =>
    have h2 : ord2Le y.1 (rank a) := by rw [<- ha]; exact hr0.2
    cases F.wf_min (fun a => ord2Le y.1 (rank a)) (Exists.intro a h2) with | intro a0 ha0 =>
    cases ha0.1 with
    | inr heq => exact Exists.intro a0 heq.symm
    | inl hlt =>
      exfalso; change ord2Lt y.1 (rankSub F hf2 a0).1 at hlt; rw [rankSub_unfold F hf2 a0] at hlt
      cases (ord2Sup_props _ _ _).2.2 y.1 hlt with | intro r1 hr1 =>
      cases hr1.1 with | intro x hx => cases hx with | intro hxa hrEq =>
      have hr2 : ord2Le y.1 (rank x) := by dsimp only [rank]; rw [<- hrEq]; exact hr1.2
      exact ha0.2 x hxa hr2
  let toOrd : alpha -> Ord2Below b := fun a =>
    Subtype.mk (rank a) ((ord2Sup_props Qtop bound hQtopB).1 _ (Exists.intro a rfl))
  let fromOrd : Ord2Below b -> alpha := fun y => Classical.choose (hSurj y)
  have hRight : forall y, toOrd (fromOrd y) = y := fun y => Subtype.ext (Classical.choose_spec (hSurj y))
  have hOrder : forall a1 a2, F.lt a1 a2 <-> ord2Lt (toOrd a1).1 (toOrd a2).1 := fun a1 a2 =>
    Iff.intro (hRankMono a1 a2) (fun hlt => match F.lt_trich a1 a2 with
      | .inl h => h | .inr (.inl e) => False.elim (ord2Lt_irrefl _ (by rw [e] at hlt; exact hlt))
      | .inr (.inr h) => False.elim (ord2Lt_irrefl _ (ord2Lt_trans hlt (hRankMono a2 a1 h))))
  have hLeft : forall a, fromOrd (toOrd a) = a := fun a => by
    have heq : (toOrd (fromOrd (toOrd a))).1 = (toOrd a).1 := congrArg Subtype.val (hRight (toOrd a))
    match F.lt_trich (fromOrd (toOrd a)) a with
    | .inl h => have h1 := hRankMono _ _ h; change ord2Lt (toOrd (fromOrd (toOrd a))).1 (toOrd a).1 at h1
                rw [heq] at h1; exact False.elim (ord2Lt_irrefl _ h1)
    | .inr (.inl e) => exact e
    | .inr (.inr h) => have h1 := hRankMono _ _ h; change ord2Lt (toOrd a).1 (toOrd (fromOrd (toOrd a))).1 at h1
                       rw [heq] at h1; exact False.elim (ord2Lt_irrefl _ h1)
  exact Exists.intro b (And.intro ((ord2Sup_props Qtop bound hQtopB).2.1 bound hQtopB)
    (Exists.intro toOrd (Exists.intro fromOrd (And.intro hLeft (And.intro hRight hOrder)))))

/-- If a bounded frame embeds a well-formed hypersequent with `oType H = bound`, then the frame
is order-isomorphic to `Ord2Frame bound`. -/
theorem frameIsoOrd2_of_embedding_eq_oType {alpha : Type} {F : WellOrderFrame alpha}
    {H : Hypersequent} {bound : Ord2} (hwf : WellFormed H) (hle : FrameLeOrd2 F bound)
    (E : Embedding H F) (ho : oType H = bound) : FrameIsoOrd2 F bound := by
  cases frameLeOrd2_iso_exists F bound hle with | intro b hb =>
  have hb1 := hb.1; cases hb.2 with | intro toOrd h2 => cases h2 with | intro fromOrd h2 =>
  have hleB : FrameLeOrd2 F b :=
    Exists.intro (fun a => (toOrd a).1) (And.intro (fun a => (toOrd a).2) (fun x y hxy => (h2.2.2 x y).mp hxy))
  have hGe : ord2Le bound b := by rw [<- ho]; exact oType_le_of_embedding_frameLeOrd2 hwf hleB E
  have hEq : b = bound := match hb1 with
    | .inl h1 => match hGe with
      | .inl h2 => False.elim (ord2Lt_irrefl _ (ord2Lt_trans h1 h2))
      | .inr h2 => False.elim (ord2Lt_irrefl _ (Eq.subst h2 h1))
    | .inr h1 => h1
  subst hEq; exact Exists.intro toOrd (Exists.intro fromOrd h2)

/-- Empty singleton cell `|-` for Proposition 4.4. -/
def emptySeqCell : Cell := .seq emptySeq

/-- Empty cluster `{|-}` for Proposition 4.4. -/
def emptyClusterCell : Cell := .cluster emptySeq []

/-- Exact template predicate for Proposition 4.4 over `w * k + m`: either
`{|-}^k1 ; |- phi ; {|-}^(k2 + 1) ; (|-)^m` (`k1 + k2 + 1 = k`) or
`{|-}^k ; (|-)^m1 ; |- phi ; (|-)^m2` (`m1 + m2 + 1 = m`). -/
def IsExactOrdTemplate (k m : Nat) (phi : TenseFormula) (H : Hypersequent) : Prop :=
  let sPhi := Cell.seq (Sequent.mk [] [phi] [])
  (Exists fun k1 => Exists fun k2 => k1 + 1 + k2 = k /\
    H = List.replicate k1 emptyClusterCell ++ [sPhi] ++
      List.replicate (k2 + 1) emptyClusterCell ++ List.replicate m emptySeqCell) \/
  (Exists fun m1 => Exists fun m2 => m1 + 1 + m2 = m /\
    H = List.replicate k emptyClusterCell ++ List.replicate m1 emptySeqCell ++
      [sPhi] ++ List.replicate m2 emptySeqCell)

private theorem oType_replicate_cluster (n : Nat) : oType (List.replicate n emptyClusterCell) = (n, 0) := by
  induction n with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, show emptyClusterCell :: List.replicate k emptyClusterCell =
      [emptyClusterCell] ++ List.replicate k emptyClusterCell from rfl, oType_append, ih]
    simp [oType, oTypeCell, emptyClusterCell, ord2Add, Nat.add_comm]

private theorem oType_replicate_seq (n : Nat) : oType (List.replicate n emptySeqCell) = (0, n) := by
  induction n with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, show emptySeqCell :: List.replicate k emptySeqCell =
      [emptySeqCell] ++ List.replicate k emptySeqCell from rfl, oType_append, ih]
    simp [oType, oTypeCell, emptySeqCell, ord2Add, Nat.add_comm]

private theorem oType_exactOrdTemplate {k m : Nat} {phi : TenseFormula} {H : Hypersequent}
    (ht : IsExactOrdTemplate k m phi H) : oType H = (k, m) := by
  cases ht with
  | inl hkCase =>
    cases hkCase with | intro k1 hkP => cases hkP with | intro k2 hkP =>
    have hk := hkP.1; rw [hkP.2]
    rw [oType_append, oType_append, oType_append, oType_replicate_cluster, oType_replicate_cluster,
      oType_replicate_seq, show oType [Cell.seq (Sequent.mk [] [phi] [])] = (0, 1) from rfl]
    have h2 : ord2Add (k2 + 1, 0) (0, m) = (k2 + 1, m) := by simp [ord2Add]
    have h3 : ord2Add (0, 1) (k2 + 1, m) = (k2 + 1, m) := by simp [ord2Add]
    have h4 : ord2Add (k1, 0) (k2 + 1, m) = (k, m) := by
      have hkEq : k1 + (k2 + 1) = k := by rw [<- hk, Nat.add_assoc, Nat.add_comm 1 k2]
      cases k1 <;> simp [ord2Add, hkEq]
    rw [ord2Add_assoc (k1, 0), ord2Add_assoc (k1, 0), ord2Add_assoc (0, 1), h2, h3, h4]
  | inr hmCase =>
    cases hmCase with | intro m1 hmP => cases hmP with | intro m2 hmP =>
    have hm := hmP.1; rw [hmP.2]
    rw [oType_append, oType_append, oType_append, oType_replicate_cluster, oType_replicate_seq,
      oType_replicate_seq, show oType [Cell.seq (Sequent.mk [] [phi] [])] = (0, 1) from rfl]
    have h1 : ord2Add (0, m1) (0, 1) = (0, m1 + 1) := by simp [ord2Add]
    have h2 : ord2Add (0, m1 + 1) (0, m2) = (0, m1 + 1 + m2) := by simp [ord2Add]
    rw [ord2Add_assoc, ord2Add_assoc, <- ord2Add_assoc (0, m1), h1, h2, hm]
    cases k <;> simp [ord2Add]

private theorem wellFormed_exactOrdTemplate {k m : Nat} {phi : TenseFormula} {H : Hypersequent}
    (ht : IsExactOrdTemplate k m phi H) : WellFormed H := by
  have hAnnEmpty : forall c, MemL c H -> forall s, MemL s c.seqs -> s.ann = [] := by
    intro c hc s hs
    cases ht with
    | inl hkCase =>
      cases hkCase with | intro _ hkP => cases hkP with | intro _ hkP =>
      rw [hkP.2] at hc
      simp only [MemL, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((h | h) | h) | h <;>
        first | (rw [List.eq_of_mem_replicate h] at hs
                 simp [emptyClusterCell, emptySeqCell, Cell.seqs, emptySeq] at hs; subst hs; rfl)
              | (subst h; simp [Cell.seqs] at hs; subst hs; rfl)
    | inr hmCase =>
      cases hmCase with | intro _ hmP => cases hmP with | intro _ hmP =>
      rw [hmP.2] at hc
      simp only [MemL, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((h | h) | h) | h <;>
        first | (rw [List.eq_of_mem_replicate h] at hs
                 simp [emptyClusterCell, emptySeqCell, Cell.seqs, emptySeq] at hs; subst hs; rfl)
              | (subst h; simp [Cell.seqs] at hs; subst hs; rfl)
  have hne : Not (H = []) := by
    cases ht with
    | inl hkCase =>
      cases hkCase with | intro _ hkP => cases hkP with | intro _ hkP =>
      intro heq; have hEq' := hkP.2; rw [heq] at hEq'
      exact absurd (Eq.subst hEq'.symm (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton_self _)))) : MemL (Cell.seq (Sequent.mk [] [phi] [])) [])
        (by intro h; cases h)
    | inr hmCase =>
      cases hmCase with | intro _ hmP => cases hmP with | intro _ hmP =>
      intro heq; have hEq' := hmP.2; rw [heq] at hEq'
      exact absurd (Eq.subst hEq'.symm (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))) : MemL (Cell.seq (Sequent.mk [] [phi] [])) []) (by intro h; cases h)
  have hSeqAnn : forall i s, seqAt H i = some s -> s.ann = [] := fun i s hseq => by
    simp only [seqAt, entryAt, flatEntries, Option.map_eq_some_iff] at hseq
    cases hseq with | intro e he =>
    cases mem_seqs_of_flatEntriesAux he.1 with | intro c hc =>
    rw [he.2.symm]; exact hAnnEmpty c hc.1 e.2.2 hc.2.1
  exact { nonempty := hne
          ann_in_rhs := fun i s hseq _ hpsi => False.elim (by rw [hSeqAnn i s hseq] at hpsi; cases hpsi)
          unique_pos := fun i _ s1 _ _ hs1 _ ha1 _ => False.elim (by rw [hSeqAnn i s1 hs1] at ha1; cases ha1)
          nodup_ann := fun i s hseq => by rw [hSeqAnn i s hseq]; trivial }

private theorem seqAt_exactOrd_one_seqs (H : Hypersequent) (h1 : forall c, MemL c H -> c.seqs.length = 1) (i : Nat) :
    seqAt H i = (H[i]?).map cellHead_m4 /\ isClusterAt H i = (H[i]?.map Cell.isCluster).getD false /\
    forall e, entryAt H i = some e -> e.1 = i := by
  have aux : forall (c0 : Nat) (xs : Hypersequent) (j : Nat), (forall c, MemL c xs -> c.seqs.length = 1) ->
      (flatEntriesAux c0 xs)[j]? = (xs[j]?).map (fun c => (c0 + j, c.isCluster, cellHead_m4 c)) := by
    intro c0 xs; induction xs generalizing c0 with
    | nil => intro _ _; simp [flatEntriesAux]
    | cons c cs ih =>
      intro j hc; have hlen1 := hc c (List.mem_cons_self ..)
      have hhead : c.seqs.map (fun s => (c0, c.isCluster, s)) = [(c0, c.isCluster, cellHead_m4 c)] := by
        cases c with | seq _ => rfl | cluster _ t => cases t with | nil => rfl | cons _ _ => simp [Cell.seqs] at hlen1
      cases j with
      | zero => simp [flatEntriesAux, hhead]
      | succ k =>
        simp only [flatEntriesAux, hhead, List.cons_append, List.nil_append, List.getElem?_cons_succ]
        rw [ih (c0 + 1) k (fun d hd => hc d (List.mem_cons_of_mem _ hd))]
        cases cs[k]? <;> simp [Nat.add_assoc, Nat.add_comm 1 k]
  have hf := aux 0 H i h1
  refine And.intro (by unfold seqAt entryAt flatEntries; rw [hf]; cases H[i]? <;> simp)
    (And.intro (by unfold isClusterAt entryAt flatEntries; rw [hf]; cases H[i]? <;> simp) (fun e he => by
      unfold entryAt flatEntries at he; rw [hf] at he
      cases hi : H[i]? with | none => rw [hi] at he; cases he | some c => rw [hi] at he; simp at he; rw [<- he]))

private def ordSpecSeg (k m : Nat) : Sum Ord2 Ord2 -> InitSeg (Ord2Frame (k, m))
  | .inl b => ord2Seg4 (k, m) b
  | .inr x =>
    if hx : ord2Lt x (k, m) then segSuccOf (Ord2Frame (k, m)) (Subtype.mk x hx) else ord2Seg4 (k, m) (k, m)

private theorem ordSpecSeg_nonempty {k m : Nat} : forall u : Sum Ord2 Ord2,
    (match u with | .inl b => ord2Lt (0, 0) b /\ ord2Le b (k, m) | .inr x => ord2Lt x (k, m)) ->
    segNonempty (ordSpecSeg k m u) := by
  intro u hu; cases u with
  | inl b => exact ord2Seg4_nonempty hu.1 hu.2
  | inr x => dsimp [ordSpecSeg]; rw [dite_eq_left hu]; exact Exists.intro (Subtype.mk x hu) (Or.inr rfl)

private theorem ordSpecSeg_limit_iff {k m : Nat} : forall u : Sum Ord2 Ord2,
    (match u with | .inl b => ord2Lt (0, 0) b /\ ord2Le b (k, m) /\ b.2 = 0 | .inr x => ord2Lt x (k, m)) ->
    ((match u with | .inl _ => true | .inr _ => false) = true <->
      segIsLimit (Ord2Frame (k, m)) (ordSpecSeg k m u)) := by
  intro u hu; cases u with
  | inl b => exact Iff.intro (fun _ => (ord2Seg4_limit_iff hu.1 hu.2.1).mp hu.2.2) (fun _ => rfl)
  | inr x =>
    dsimp [ordSpecSeg]; rw [dite_eq_left hu]
    exact Iff.intro (fun h => by cases h)
      (fun h => False.elim (not_segIsLimit_of_segIsSucc (Exists.intro (Subtype.mk x hu) rfl) h))

private theorem ordSpecSeg_lt {k m : Nat} : forall u v : Sum Ord2 Ord2,
    (match u, v with
     | .inl a, .inl b => ord2Lt a b /\ ord2Le b (k, m) /\ b.2 = 0
     | .inl b, .inr w => ord2Le b w /\ ord2Lt w (k, m)
     | .inr w, .inl b => ord2Lt w b /\ ord2Le b (k, m) /\ b.2 = 0
     | .inr w1, .inr w2 => ord2Lt w1 w2 /\ ord2Lt w2 (k, m)) ->
    segLt (ordSpecSeg k m u) (ordSpecSeg k m v) := by
  intro u v huv; cases u with
  | inl a => cases v with
    | inl b =>
      exact Exists.intro (Subtype.mk a (huv.2.1.elim (ord2Lt_trans huv.1) (fun e => Eq.subst e huv.1)))
        (And.intro huv.1 (ord2Lt_irrefl a))
    | inr w =>
      dsimp [ordSpecSeg]; rw [dite_eq_left huv.2]
      exact Exists.intro (Subtype.mk w huv.2) (And.intro (Or.inr rfl)
        (fun hlt => huv.1.elim (fun h => ord2Lt_irrefl _ (ord2Lt_trans h hlt))
          (fun e => ord2Lt_irrefl _ (by change ord2Lt w a at hlt; rw [e] at hlt; exact hlt))))
  | inr w => cases v with
    | inl b =>
      dsimp [ordSpecSeg]
      have hw : ord2Lt w (k, m) := huv.2.1.elim (ord2Lt_trans huv.1) (fun e => Eq.subst e huv.1)
      rw [dite_eq_left hw]
      have h1 : w.1 < b.1 := match huv.1 with
        | .inl h => h | .inr h => False.elim (Nat.not_lt_zero _ (Eq.subst huv.2.2 h.2))
      have hnext : ord2Lt (w.1, w.2 + 1) b := Or.inl h1
      have hnextB : ord2Lt (w.1, w.2 + 1) (k, m) := huv.2.1.elim (ord2Lt_trans hnext) (fun e => Eq.subst e hnext)
      refine Exists.intro (Subtype.mk (w.1, w.2 + 1) hnextB) (And.intro hnext (fun hle2 => match hle2 with
        | .inl (.inl h') => Nat.lt_irrefl _ h'
        | .inl (.inr h') => Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_succ_self w.2) h'.2)
        | .inr he => False.elim (Nat.ne_of_gt (Nat.lt_succ_self w.2)
            (congrArg (fun z : Ord2Below (k, m) => z.1.2) he))))
    | inr w2 =>
      dsimp [ordSpecSeg]; have hw1 : ord2Lt w (k, m) := ord2Lt_trans huv.1 huv.2
      rw [dite_eq_left hw1, dite_eq_left huv.2]
      exact (segLt_segSuccOf_iff (Ord2Frame (k, m)) (Subtype.mk w hw1) (Subtype.mk w2 huv.2)).mpr huv.1

private abbrev ordSpecKey : Sum Ord2 Ord2 -> Prod Nat (Prod Nat Nat)
  | .inl (a, b) => (a, b, 0) | .inr (a, b) => (a, b, 1)

private abbrev keyLt (x y : Prod Nat (Prod Nat Nat)) : Prop :=
  x.1 < y.1 \/ (x.1 = y.1 /\ (x.2.1 < y.2.1 \/ (x.2.1 = y.2.1 /\ x.2.2 < y.2.2)))

private theorem ordSpecSeg_lt_of_key {k m : Nat} {u v : Sum Ord2 Ord2}
    (hv : match v with | .inl b => ord2Le b (k, m) /\ b.2 = 0 | .inr x => ord2Lt x (k, m))
    (hk : keyLt (ordSpecKey u) (ordSpecKey v)) :
    segLt (ordSpecSeg k m u) (ordSpecSeg k m v) := by
  refine ordSpecSeg_lt u v ?_
  cases u with
  | inl ua => cases ua with | mk ua ub => cases v with
    | inl va => cases va with | mk va vb =>
      rcases hk with h1 | h1; exact And.intro (Or.inl h1) hv
      rcases h1.2 with h2 | h2; exact And.intro (Or.inr (And.intro h1.1 h2)) hv
      exact False.elim (Nat.lt_irrefl _ h2.2)
    | inr va => cases va with | mk va vb =>
      rcases hk with h1 | h1; exact And.intro (Or.inl (Or.inl h1)) hv
      rcases h1.2 with h2 | h2; exact And.intro (Or.inl (Or.inr (And.intro h1.1 h2))) hv
      exact And.intro (Or.inr (Prod.ext h1.1 h2.1)) hv
  | inr ua => cases ua with | mk ua ub => cases v with
    | inl va => cases va with | mk va vb =>
      rcases hk with h1 | h1; exact And.intro (Or.inl h1) hv
      rcases h1.2 with h2 | h2; exact And.intro (Or.inr (And.intro h1.1 h2)) hv
      exact False.elim (Nat.not_lt_zero _ h2.2)
    | inr va => cases va with | mk va vb =>
      rcases hk with h1 | h1; exact And.intro (Or.inl h1) hv
      rcases h1.2 with h2 | h2; exact And.intro (Or.inr (And.intro h1.1 h2)) hv
      exact False.elim (Nat.lt_irrefl _ h2.2)

private theorem getElem?_rep_app {alpha : Type} (n : Nat) (x : alpha) (ys : List alpha) (i : Nat) :
    (List.replicate n x ++ ys)[i]? = if i < n then some x else ys[i - n]? := by
  rw [List.getElem?_append, List.length_replicate, List.getElem?_replicate]
  cases (inferInstance : Decidable (i < n)) with | isTrue h => simp [h] | isFalse h => simp [h]

private theorem prop44_eval_iso {alpha : Type} (M : Model alpha) {k m : Nat}
    (toOrd : alpha -> Ord2Below (k, m)) (fromOrd : Ord2Below (k, m) -> alpha)
    (hRight : forall b, toOrd (fromOrd b) = b)
    (hOrder : forall a b, M.frame.lt a b <-> ord2Lt (toOrd a).1 (toOrd b).1) :
    let M' : Model (Ord2Below (k, m)) := { frame := Ord2Frame (k, m), val := fun p x => M.val p (fromOrd x) }
    forall psi b, eval M (fromOrd b) psi <-> eval M' b psi := by
  intro M' psi
  have hFrom : forall v, fromOrd (toOrd v) = v := fun v => match M.frame.lt_trich (fromOrd (toOrd v)) v with
    | .inl hl => False.elim (ord2Lt_irrefl _ (by have h := (hOrder _ _).mp hl; rw [hRight] at h; exact h))
    | .inr (.inl e) => e
    | .inr (.inr hl) => False.elim (ord2Lt_irrefl _ (by have h := (hOrder _ _).mp hl; rw [hRight] at h; exact h))
  induction psi with
  | bot => intro _; exact Iff.rfl
  | var _ => intro _; exact Iff.rfl
  | imp a b iha ihb =>
    intro x; exact Iff.intro (fun h ha => (ihb x).mp (h ((iha x).mpr ha)))
      (fun h ha => (ihb x).mpr (h ((iha x).mp ha)))
  | glob a ih =>
    intro x; refine Iff.intro
      (fun h y hy => (ih y).mp (h (fromOrd y) (by rw [hOrder, hRight, hRight]; exact hy)))
      (fun h v hv => by
        have hlt : ord2Lt x.1 (toOrd v).1 := by have ht := (hOrder (fromOrd x) v).mp hv; rw [hRight x] at ht; exact ht
        rw [<- hFrom v]; exact (ih (toOrd v)).mpr (h (toOrd v) hlt))
  | hist a ih =>
    intro x; refine Iff.intro
      (fun h y hy => (ih y).mp (h (fromOrd y) (by rw [hOrder, hRight, hRight]; exact hy)))
      (fun h v hv => by
        have hlt : ord2Lt (toOrd v).1 x.1 := by have ht := (hOrder v (fromOrd x)).mp hv; rw [hRight x] at ht; exact ht
        rw [<- hFrom v]; exact (ih (toOrd v)).mpr (h (toOrd v) hlt))

private theorem prop44_mkCM {k m nCells phiPos : Nat} {phi : TenseFormula}
    {H : Hypersequent} (muFn : Nat -> InitSeg (Ord2Frame (k, m))) {val : Nat -> Ord2Below (k, m) -> Prop}
    {w0 : Ord2Below (k, m)} (hAll : forall H', IsExactOrdTemplate k m phi H' -> Derivable (some (k, m)) H')
    (hnw : Not (eval { frame := Ord2Frame (k, m), val := val } w0 phi))
    (hLen1 : forall c, MemL c H -> c.seqs.length = 1) (hHlen : H.length = nCells) (_ : phiPos < nCells)
    (hSeqs : forall i, i < nCells -> forall s, seqAt H i = some s ->
      (i = phiPos -> s = Sequent.mk [] [phi] []) /\ (Not (i = phiPos) -> s = emptySeq))
    (hne : forall i, i < nCells -> segNonempty (muFn i))
    (hmono : forall i j, i < j -> j < nCells -> segLt (muFn i) (muFn j))
    (hlim : forall i, i < nCells -> ((H[i]?.map Cell.isCluster).getD false = true <->
      segIsLimit (Ord2Frame (k, m)) (muFn i)))
    (hphiMu : muFn phiPos = segSuccOf (Ord2Frame (k, m)) w0) (ht : IsExactOrdTemplate k m phi H) : False := by
  let M' : Model (Ord2Below (k, m)) := { frame := Ord2Frame (k, m), val := val }
  have hlenEq : len H = nCells := by
    have aux : forall (c0 : Nat) (xs : Hypersequent), (forall c, MemL c xs -> c.seqs.length = 1) ->
        (flatEntriesAux c0 xs).length = xs.length := by
      intro c0 xs; induction xs generalizing c0 with | nil => intro _; rfl | cons c cs ih =>
        intro hc; simp [flatEntriesAux, hc c (List.mem_cons_self ..),
          ih (c0 + 1) (fun d hd => hc d (List.mem_cons_of_mem _ hd)), Nat.add_comm 1 cs.length]
    unfold len flatEntries; rw [aux 0 H hLen1, hHlen]
  have hSeqInfo := seqAt_exactOrd_one_seqs H hLen1
  let E : Embedding H M'.frame := {
    mu := muFn, nonempty := fun i hi => hne i (Eq.subst hlenEq hi)
    mono_strict := fun i j hij => by
      unfold StrictRelPos strictRelPosBool at hij
      cases hei : entryAt H i with | none => rw [hei] at hij; cases hij | some ei =>
      cases hej : entryAt H j with | none => rw [hei, hej] at hij; cases hij | some ej =>
      rw [hei, hej] at hij; have hlt := of_decide_eq_true hij
      rw [(hSeqInfo i).2.2 ei hei, (hSeqInfo j).2.2 ej hej] at hlt
      exact hmono i j hlt (Eq.subst hlenEq (lt_len_of_entryAt_m4 hej))
    eq_cluster := fun i j hij => by
      unfold SameClusterPos sameClusterPosBool at hij
      cases hei : entryAt H i with | none => rw [hei] at hij; cases hij | some ei =>
      cases hej : entryAt H j with | none => rw [hei, hej] at hij; cases hij | some ej =>
      rw [hei, hej] at hij; have heq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hij).1
      rw [(hSeqInfo i).2.2 ei hei, (hSeqInfo j).2.2 ej hej] at heq; subst heq; rfl
    cluster_iff_limit := fun i hi => by rw [(hSeqInfo i).2.1]; exact hlim i (Eq.subst hlenEq hi) }
  refine derivable_bounded_sound (M := M') (wellFormed_exactOrdTemplate ht)
    (ord2Frame_le_of_ord2Le (ord2Le_refl (k, m))) (hAll H ht) E
    (And.intro (fun i s x hi hseq hx => by
      rw [hlenEq] at hi; cases (inferInstance : Decidable (i = phiPos)) with
      | isTrue he => rw [(hSeqs i hi s hseq).1 he] at hx; cases hx
      | isFalse hn => rw [(hSeqs i hi s hseq).2 hn] at hx; cases hx) (fun i s hi hseq beta hbeta => by
      rw [hlenEq] at hi; cases (inferInstance : Decidable (i = phiPos)) with
      | isTrue he =>
        have hsEq := (hSeqs i hi s hseq).1 he; subst hsEq
        refine Exists.intro w0 (And.intro (by change (muFn i).mem beta at hbeta; rw [he, hphiMu] at hbeta; exact hbeta)
          (And.intro (by change (muFn i).mem w0; rw [he, hphiMu]; exact M'.frame.le_refl w0) (fun hsat => ?_)))
        cases hsat (fun _ hm => by cases hm) with | intro _ hpsi =>
        simp only [MemL, List.mem_singleton] at hpsi; exact hnw (Eq.subst hpsi.1 hpsi.2)
      | isFalse hn =>
        have hsEq := (hSeqs i hi s hseq).2 hn; subst hsEq
        exact Exists.intro beta (And.intro (M'.frame.le_refl beta) (And.intro hbeta
          (fun hs => by cases hs (fun _ hm => by cases hm) with | intro _ h => cases h.1)))))

private theorem ite_cong_m4 {P : Prop} [Decidable P] {alpha : Type} {a b a' b' : alpha}
    (h1 : P -> a = a') (h2 : Not P -> b = b') : (if P then a else b) = (if P then a' else b') := by
  cases (inferInstance : Decidable P) with
  | isTrue h => rw [ite_eq_left h, ite_eq_left h]; exact h1 h
  | isFalse h => rw [ite_eq_right h, ite_eq_right h]; exact h2 h

private theorem ite_rhs_m4 {P : Prop} [Decidable P] {alpha : Type} {c a b : alpha}
    (h1 : P -> c = a) (h2 : Not P -> c = b) : c = if P then a else b := by
  cases (inferInstance : Decidable P) with
  | isTrue h => rw [ite_eq_left h]; exact h1 h | isFalse h => rw [ite_eq_right h]; exact h2 h

private theorem keyLt_trans {a b c : Prod Nat (Prod Nat Nat)} (h1 : keyLt a b) (h2 : keyLt b c) : keyLt a c := by
  cases h1 with
  | inl ha1 => cases h2 with
    | inl hb1 => exact Or.inl (Nat.lt_trans ha1 hb1)
    | inr hb => exact Or.inl (Eq.subst hb.1 ha1)
  | inr ha => cases h2 with
    | inl hb1 => exact Or.inl (by rw [ha.1]; exact hb1)
    | inr hb =>
      cases ha.2 with
      | inl ha2 => cases hb.2 with
        | inl hb2 => exact Or.inr (And.intro (ha.1.trans hb.1) (Or.inl (Nat.lt_trans ha2 hb2)))
        | inr hb2 => exact Or.inr (And.intro (ha.1.trans hb.1) (Or.inl (Eq.subst hb2.1 ha2)))
      | inr ha2 => cases hb.2 with
        | inl hb2 => exact Or.inr (And.intro (ha.1.trans hb.1) (Or.inl (by rw [ha2.1]; exact hb2)))
        | inr hb2 =>
          exact Or.inr (And.intro (ha.1.trans hb.1) (Or.inr (And.intro (ha2.1.trans hb2.1) (Nat.lt_trans ha2.2 hb2.2))))

private theorem keyLt_of_succ_mono (f : Nat -> Prod Nat (Prod Nat Nat)) (ub : Nat)
    (hstep : forall t, t + 1 < ub -> keyLt (f t) (f (t + 1))) {i j : Nat} (hij : i < j) (hj : j < ub) :
    keyLt (f i) (f j) := by
  induction j with
  | zero => cases hij
  | succ k ih => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with
    | inl hlt => exact keyLt_trans (ih hlt (Nat.lt_trans (Nat.lt_succ_self k) hj)) (hstep k hj)
    | inr heq => rw [heq]; exact hstep k hj

/-- Exact ordinal characterization (Baelde-Lick-Schmitz 2018, Proposition 4.4):
`phi` is valid on all structures of exact order type `w * k + m` iff `HK_t L_l.3 + (ord_{k,m})`
proves every `IsExactOrdTemplate k m phi` hypersequent. -/
theorem prop_4_4_exact_ord_iff (k m : Nat) (phi : TenseFormula) :
    ValidAtOrd2 (k, m) phi <-> forall H, IsExactOrdTemplate k m phi H -> Derivable (some (k, m)) H := by
  refine Iff.intro ?_ ?_
  . intro hAt H ht; have hwf := wellFormed_exactOrdTemplate ht; have ho := oType_exactOrdTemplate ht
    refine prop_4_2_bounded_complete hwf (fun {alpha} M E hle hann => ?_)
    have hIso := frameIsoOrd2_of_embedding_eq_oType hwf hle E ho
    have hmem : MemL (.seq (Sequent.mk [] [phi] [])) H := by
      cases ht with
      | inl hkCase =>
        cases hkCase with | intro _ hkP => cases hkP with | intro _ hkP =>
        rw [hkP.2]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_singleton_self _)))
      | inr hmCase =>
        cases hmCase with | intro _ hmP => cases hmP with | intro _ hmP =>
        rw [hmP.2]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    cases exists_pos_of_mem_cell_aux (c0 := 0) hmem (List.mem_cons_self ..) with | intro i hi =>
    cases hi with | intro _ hget =>
    have hi1 : i < len H := ((List.getElem?_eq_some_iff).mp hget).1
    cases E.nonempty i hi1 with | intro beta hbeta =>
    exact And.intro hann (Exists.intro i (Exists.intro (Sequent.mk [] [phi] []) (And.intro hi1
      (And.intro (by simp only [seqAt, entryAt, flatEntries, hget]; rfl) (Exists.intro beta (And.intro hbeta
        (fun gamma _ _ _ => Exists.intro phi (And.intro (List.mem_cons_self ..) (hAt M hIso gamma)))))))))
  . intro hAll alpha M hIso w
    cases hIso with | intro toOrd h2 => cases h2 with | intro fromOrd h2 =>
    let M' : Model (Ord2Below (k, m)) := { frame := Ord2Frame (k, m), val := fun p x => M.val p (fromOrd x) }
    have hEval := prop44_eval_iso M toOrd fromOrd h2.2.1 h2.2.2 phi (toOrd w)
    rw [h2.1 w] at hEval; apply Classical.byContradiction; intro hnw
    have hnw' : Not (eval M' (toOrd w) phi) := fun h => hnw (hEval.mpr h)
    cases hto : (toOrd w).1 with | mk wk wm =>
    have hltkm : ord2Lt (wk, wm) (k, m) := by rw [<- hto]; exact (toOrd w).2
    cases hltkm with
    | inl hwk =>
      let k2 := k - wk - 1
      have hk1 : wk + 1 + k2 = k := by dsimp [k2]; rw [Nat.sub_sub, Nat.add_sub_of_le (Nat.succ_le_of_lt hwk)]
      let sPhi := Cell.seq (Sequent.mk [] [phi] []); let H := List.replicate wk emptyClusterCell ++ [sPhi] ++
        List.replicate (k2 + 1) emptyClusterCell ++ List.replicate m emptySeqCell
      have ht : IsExactOrdTemplate k m phi H := Or.inl (Exists.intro wk (Exists.intro k2 (And.intro hk1 rfl)))
      have hLen1 : forall c, MemL c H -> c.seqs.length = 1 := fun c hc => by
        simp only [H, MemL, List.mem_append, List.mem_singleton] at hc
        rcases hc with ((h | h) | h) | h <;> first | (rw [List.eq_of_mem_replicate h]; rfl) | (rw [h]; rfl)
      have hHlen : H.length = k + 1 + m := by
        simp only [H, List.length_append, List.length_replicate, List.length_singleton]
        rw [<- Nat.add_assoc (wk + 1) k2 1, hk1]
      have hSum : k2 + 1 + (wk + 1) = k + 1 := by rw [Nat.add_right_comm k2 1 (wk + 1), Nat.add_comm k2 (wk + 1), hk1]
      have hGet : forall i, i < k + 1 + m -> H[i]? = if i < wk then some emptyClusterCell else
          if i = wk then some sPhi else if i <= k then some emptyClusterCell else some emptySeqCell := by
        intro i hi; simp only [H, List.append_assoc, getElem?_rep_app]; refine ite_cong_m4 (fun _ => rfl)
          (fun h1 => ite_rhs_m4 (fun h2 => by rw [h2, Nat.sub_self]; rfl) (fun h2 => ?_))
        have hle1 : wk + 1 <= i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun e => h2 e.symm))
        rw [show i - wk = (i - (wk + 1)) + 1 by rw [<- Nat.sub_sub, Nat.sub_add_cancel
            (Nat.le_sub_of_add_le (by rw [Nat.add_comm 1 wk]; exact hle1))],
          List.cons_append, List.nil_append, List.getElem?_cons_succ, getElem?_rep_app]
        exact ite_rhs_m4
          (fun h3 => ite_eq_left ((Nat.sub_lt_iff_lt_add hle1).mpr (by rw [hSum]; exact Nat.lt_succ_of_le h3)))
          (fun h3 => by
            rw [ite_eq_right (fun hb => h3 (Nat.le_of_lt_succ
              (by have := (Nat.sub_lt_iff_lt_add hle1).mp hb; rw [hSum] at this; exact this))),
              List.getElem?_replicate, ite_eq_left (by
                rw [Nat.sub_sub, Nat.add_comm (wk + 1) (k2 + 1), hSum]
                exact Nat.sub_lt_left_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_not_ge h3)) hi)])
      let sp1 : Nat -> Sum Ord2 Ord2 := fun i => if i < wk then .inl (i + 1, 0) else
        if i = wk then .inr (wk, wm) else if i <= k then .inl (i, 0) else .inr (k, i - (k + 1))
      have hsp1_lt : forall i, i < k + 1 + m -> match sp1 i with
          | .inl b => ord2Lt (0, 0) b /\ ord2Le b (k, m) /\ b.2 = 0 | .inr x => ord2Lt x (k, m) := by
        intro i hi; dsimp [sp1]; cases (inferInstance : Decidable (i < wk)) with
        | isTrue h1 =>
          rw [ite_eq_left h1]
          exact And.intro (Or.inl (Nat.zero_lt_succ i))
            (And.intro (Or.inl (Or.inl (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h1) hwk))) rfl)
        | isFalse h1 =>
          rw [ite_eq_right h1]; cases (inferInstance : Decidable (i = wk)) with
          | isTrue h2 => rw [ite_eq_left h2]; exact Or.inl hwk
          | isFalse h2 =>
            rw [ite_eq_right h2]; cases (inferInstance : Decidable (i <= k)) with
            | isTrue h3 =>
              rw [ite_eq_left h3]
              exact And.intro (Or.inl (Nat.lt_of_le_of_lt (Nat.zero_le wk)
                (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun e => h2 e.symm))))
                (And.intro ((Nat.lt_or_eq_of_le h3).elim (fun h => Or.inl (Or.inl h)) (fun e => by
                  rw [e]; exact match m with
                    | 0 => Or.inr rfl | _ + 1 => Or.inl (Or.inr (And.intro rfl (Nat.zero_lt_succ _))))) rfl)
            | isFalse h3 =>
              rw [ite_eq_right h3]
              exact Or.inr (And.intro rfl (Nat.sub_lt_left_of_lt_add (Nat.succ_le_of_lt (Nat.lt_of_not_ge h3)) hi))
      refine prop44_mkCM (fun i => ordSpecSeg k m (sp1 i)) hAll hnw' hLen1 hHlen
        (Nat.lt_trans hwk (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ m))) ?_ ?_ ?_ ?_ ?_ ht
      . intro i hi s hseq; rw [(seqAt_exactOrd_one_seqs H hLen1 i).1, hGet i hi] at hseq
        refine And.intro
          (fun heq => by
            subst heq; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl] at hseq; cases hseq; rfl)
          (fun hne => by cases (inferInstance : Decidable (i < wk)) with
            | isTrue h1 => rw [ite_eq_left h1] at hseq; cases hseq; rfl
            | isFalse h1 =>
              rw [ite_eq_right h1, ite_eq_right hne] at hseq; cases (inferInstance : Decidable (i <= k)) with
              | isTrue h3 => rw [ite_eq_left h3] at hseq; cases hseq; rfl
              | isFalse h3 => rw [ite_eq_right h3] at hseq; cases hseq; rfl)
      . intro i hi; refine ordSpecSeg_nonempty (sp1 i) ?_
        have h := hsp1_lt i hi; cases hsp : sp1 i <;>
          (rw [hsp] at h; first | exact And.intro h.1 h.2.1 | exact h)
      . intro i j hij hj; refine ordSpecSeg_lt_of_key (by
          have h := hsp1_lt j hj; cases hsp : sp1 j <;> (rw [hsp] at h; first | exact h.2 | exact h))
          (keyLt_of_succ_mono (fun t => ordSpecKey (sp1 t)) (k + 1 + m) (fun t _ => by
            dsimp [sp1]; cases Nat.lt_trichotomy t wk with
            | inl ht1 => rw [ite_eq_left ht1]; cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht1) with
              | inl ht2 => rw [ite_eq_left ht2]; exact Or.inl (Nat.lt_succ_self _)
              | inr ht2 =>
                rw [ite_eq_right (by rw [<- Nat.succ_eq_add_one, ht2]; exact Nat.lt_irrefl _), ite_eq_left ht2]
                exact match wm with
                  | 0 => Or.inr (And.intro ht2 (Or.inr (And.intro rfl Nat.zero_lt_one)))
                  | _ + 1 => Or.inr (And.intro ht2 (Or.inl (Nat.zero_lt_succ _)))
            | inr hrt =>
              have hnt :=
                Nat.not_lt_of_ge (Nat.le_succ_of_le (hrt.elim (fun e => Nat.le_of_eq e.symm) Nat.le_of_lt))
              have hne := Nat.ne_of_gt (Nat.lt_of_le_of_lt
                (hrt.elim (fun e => Nat.le_of_eq e.symm) Nat.le_of_lt) (Nat.lt_succ_self t))
              rw [ite_eq_right hnt, ite_eq_right hne]; cases hrt with
              | inl he =>
                rw [ite_eq_right (by rw [he]; exact Nat.lt_irrefl _), ite_eq_left he,
                  ite_eq_left (by rw [he]; exact hwk)]
                dsimp only [ordSpecKey]
                exact Or.inl (by rw [he]; exact Nat.lt_succ_self wk)
              | inr hg =>
                rw [ite_eq_right (Nat.not_lt_of_gt hg), ite_eq_right (Nat.ne_of_gt hg)]
                cases Nat.lt_trichotomy t k with
                | inl hk1 => rw [ite_eq_left (Nat.le_of_lt hk1), ite_eq_left (Nat.succ_le_of_lt hk1)]
                             exact Or.inl (Nat.lt_succ_self t)
                | inr hrk => cases hrk with
                  | inl ek =>
                    rw [ite_eq_left (Nat.le_of_eq ek),
                      ite_eq_right (Nat.not_le_of_gt (by rw [ek]; exact Nat.lt_succ_self k)), ek, Nat.sub_self]
                    exact Or.inr (And.intro rfl (Or.inr (And.intro rfl Nat.zero_lt_one)))
                  | inr hk2 =>
                    rw [ite_eq_right (Nat.not_le_of_gt hk2),
                      ite_eq_right (Nat.not_le_of_gt (Nat.lt_trans hk2 (Nat.lt_succ_self t))), Nat.succ_sub hk2]
                    exact Or.inr (And.intro rfl (Or.inl (Nat.lt_succ_self _)))) hij hj)
      . intro i hi; rw [<- ordSpecSeg_limit_iff (sp1 i) (hsp1_lt i hi), hGet i hi]; dsimp [sp1]
        cases (inferInstance : Decidable (i < wk)) with
        | isTrue h1 => rw [ite_eq_left h1, ite_eq_left h1]; exact Iff.rfl
        | isFalse h1 => rw [ite_eq_right h1, ite_eq_right h1]; cases (inferInstance : Decidable (i = wk)) with
          | isTrue h2 => rw [ite_eq_left h2, ite_eq_left h2]; exact Iff.rfl
          | isFalse h2 => rw [ite_eq_right h2, ite_eq_right h2]; cases (inferInstance : Decidable (i <= k)) with
            | isTrue h3 => rw [ite_eq_left h3, ite_eq_left h3]; exact Iff.rfl
            | isFalse h3 => rw [ite_eq_right h3, ite_eq_right h3]; exact Iff.rfl
      . have hspw : sp1 wk = .inr (wk, wm) := by dsimp [sp1]; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        rw [hspw]; dsimp [ordSpecSeg]; rw [dite_eq_left (show ord2Lt (wk, wm) (k, m) from Or.inl hwk)]
        exact congrArg (segSuccOf (Ord2Frame (k, m))) (Subtype.ext hto.symm)
    | inr hwm =>
      have hwkEq : wk = k := hwm.1; have hwmLt : wm < m := hwm.2; subst wk; let m2 := m - wm - 1
      have hm1 : wm + 1 + m2 = m := by dsimp [m2]; rw [Nat.sub_sub, Nat.add_sub_of_le (Nat.succ_le_of_lt hwmLt)]
      let sPhi := Cell.seq (Sequent.mk [] [phi] []); let H := List.replicate k emptyClusterCell ++
        List.replicate wm emptySeqCell ++ [sPhi] ++ List.replicate m2 emptySeqCell
      have ht : IsExactOrdTemplate k m phi H := Or.inr (Exists.intro wm (Exists.intro m2 (And.intro hm1 rfl)))
      have hLen1 : forall c, MemL c H -> c.seqs.length = 1 := fun c hc => by
        simp only [H, MemL, List.mem_append, List.mem_singleton] at hc
        rcases hc with ((h | h) | h) | h <;> first | (rw [List.eq_of_mem_replicate h]; rfl) | (rw [h]; rfl)
      have hHlen : H.length = k + m := by
        simp only [H, List.length_append, List.length_replicate, List.length_singleton]
        rw [Nat.add_assoc k wm, Nat.add_assoc k (wm + 1), hm1]
      have hGet : forall i, i < k + m -> H[i]? =
          if i < k then some emptyClusterCell else if i = k + wm then some sPhi else some emptySeqCell := by
        intro i hi; simp only [H, List.append_assoc, getElem?_rep_app]; refine ite_cong_m4 (fun _ => rfl) (fun h1 => ?_)
        have hleK : k <= i := Nat.le_of_not_lt h1
        cases (inferInstance : Decidable (i - k < wm)) with
        | isTrue h2 => rw [ite_eq_left h2, ite_eq_right (Nat.ne_of_lt
            (by rw [Nat.add_comm]; exact (Nat.sub_lt_iff_lt_add hleK).mp h2))]
        | isFalse h2 =>
          rw [ite_eq_right h2]; have hleKW : k + wm <= i := Nat.add_le_of_le_sub' hleK (Nat.le_of_not_lt h2)
          refine ite_rhs_m4 (fun h3 => by rw [h3, Nat.add_sub_cancel_left, Nat.sub_self]; rfl) (fun h3 => ?_)
          have hltKW : k + wm < i := Nat.lt_of_le_of_ne hleKW (fun e => h3 e.symm)
          have hsubM : i - (k + wm + 1) < m2 := by
            have hEq : k + m - (k + wm + 1) = m2 := by
              rw [<- hm1, <- Nat.add_assoc k (wm + 1) m2, <- Nat.add_assoc k wm 1, Nat.add_sub_cancel_left]
            rw [<- hEq]; exact Nat.sub_lt_sub_right (Nat.succ_le_of_lt hltKW) hi
          have hs2 : i - k - wm = (i - (k + wm + 1)) + 1 := by
            rw [Nat.sub_sub i k wm, <- Nat.sub_sub i (k + wm) 1, Nat.sub_add_cancel
              (Nat.le_sub_of_add_le (by rw [Nat.add_comm 1 (k + wm)]; exact Nat.succ_le_of_lt hltKW))]
          rw [hs2, List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_replicate, ite_eq_left hsubM]
      let sp2 : Nat -> Sum Ord2 Ord2 := fun i => if i < k then .inl (i + 1, 0) else .inr (k, i - k)
      have hsp2_lt : forall i, i < k + m -> match sp2 i with
          | .inl b => ord2Lt (0, 0) b /\ ord2Le b (k, m) /\ b.2 = 0 | .inr x => ord2Lt x (k, m) := by
        intro i hi; dsimp [sp2]; cases (inferInstance : Decidable (i < k)) with
        | isTrue h1 =>
          rw [ite_eq_left h1]
          exact And.intro (Or.inl (Nat.zero_lt_succ i))
            (And.intro ((Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h1)).elim (fun h => Or.inl (Or.inl h)) (fun e => by
              rw [<- Nat.succ_eq_add_one, e]; exact match m with
                | 0 => Or.inr rfl | _ + 1 => Or.inl (Or.inr (And.intro rfl (Nat.zero_lt_succ _))))) rfl)
        | isFalse h1 =>
          rw [ite_eq_right h1]; exact Or.inr (And.intro rfl (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) hi))
      refine prop44_mkCM (fun i => ordSpecSeg k m (sp2 i)) hAll hnw' hLen1 hHlen
        (Nat.add_lt_add_left hwmLt k) ?_ ?_ ?_ ?_ ?_ ht
      . intro i hi s hseq; rw [(seqAt_exactOrd_one_seqs H hLen1 i).1, hGet i hi] at hseq
        refine And.intro (fun heq => by
            subst heq; rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right k wm)), ite_eq_left rfl] at hseq
            cases hseq; rfl)
          (fun hne => by cases (inferInstance : Decidable (i < k)) with
            | isTrue h1 => rw [ite_eq_left h1] at hseq; cases hseq; rfl
            | isFalse h1 => rw [ite_eq_right h1, ite_eq_right hne] at hseq; cases hseq; rfl)
      . intro i hi; refine ordSpecSeg_nonempty (sp2 i) ?_
        have h := hsp2_lt i hi; cases hsp : sp2 i <;>
          (rw [hsp] at h; first | exact And.intro h.1 h.2.1 | exact h)
      . intro i j hij hj; refine ordSpecSeg_lt_of_key (by
          have h := hsp2_lt j hj; cases hsp : sp2 j <;> (rw [hsp] at h; first | exact h.2 | exact h))
          (keyLt_of_succ_mono (fun t => ordSpecKey (sp2 t)) (k + m) (fun t _ => by
            dsimp [sp2]; cases Nat.lt_trichotomy t k with
            | inl ht1 => rw [ite_eq_left ht1]; cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt ht1) with
              | inl ht2 => rw [ite_eq_left ht2]; exact Or.inl (Nat.lt_succ_self _)
              | inr ht2 =>
                have ht2' : t + 1 = k := ht2
                rw [ite_eq_right (by rw [ht2']; exact Nat.lt_irrefl _), ht2', Nat.sub_self]
                exact Or.inr (And.intro rfl (Or.inr (And.intro rfl Nat.zero_lt_one)))
            | inr hrt =>
              have hnt1 := Nat.not_lt_of_ge (hrt.elim (fun e => Nat.le_of_eq e.symm) Nat.le_of_lt)
              have hnt2 := Nat.not_lt_of_ge (Nat.le_succ_of_le (hrt.elim (fun e => Nat.le_of_eq e.symm) Nat.le_of_lt))
              rw [ite_eq_right hnt1, ite_eq_right hnt2,
                Nat.succ_sub (hrt.elim (fun e => Nat.le_of_eq e.symm) Nat.le_of_lt)]
              exact Or.inr (And.intro rfl (Or.inl (Nat.lt_succ_self _)))) hij hj)
      . intro i hi; rw [<- ordSpecSeg_limit_iff (sp2 i) (hsp2_lt i hi), hGet i hi]; dsimp [sp2]
        cases (inferInstance : Decidable (i < k)) with
        | isTrue h1 => rw [ite_eq_left h1, ite_eq_left h1]; exact Iff.rfl
        | isFalse h1 => rw [ite_eq_right h1, ite_eq_right h1]; cases (inferInstance : Decidable (i = k + wm)) with
          | isTrue h2 => rw [ite_eq_left h2]; exact Iff.rfl | isFalse h2 => rw [ite_eq_right h2]; exact Iff.rfl
      . have hspw : sp2 (k + wm) = .inr (k, wm) := by
          dsimp [sp2]; rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right k wm)), Nat.add_sub_cancel_left]
        rw [hspw]; dsimp [ordSpecSeg]
        rw [dite_eq_left (show ord2Lt (k, wm) (k, m) from Or.inr (And.intro rfl hwmLt))]
        exact congrArg (segSuccOf (Ord2Frame (k, m))) (Subtype.ext hto.symm)

end PNP.BaeldeLS18
