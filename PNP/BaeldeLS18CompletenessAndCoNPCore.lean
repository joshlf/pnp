/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaeldeLS18HypersequentRulesAndSoundnessCore
/-!
# Completeness, Counter-Model Extraction, and coNP Proof Search for `HK_t L_l.3`
Completeness, invertibility, small-branch termination, periodic counter-model extraction, and the
certified `coNP` refutation-branch decision procedure for David Baelde, Anthony Lick, and Sylvain
Schmitz, *"A Hypersequent Calculus with Clusters for Tense Logic over Ordinals"*, *FSTTCS 2018*,
LIPIcs Vol. 122, pp. 15:1-15:19 (`doi:10.4230/LIPIcs.FSTTCS.2018.15`).
## Contents
1. **Premise Bounds, Subformula Closure, and Invertibility (`Prop. 3.11`):**
   - Premise branching bound `<= 5`, `SubformulaClosed` preservation across all 13 rules, and
     uniform counter-model invertibility `applyRule_invertible`.
2. **Hypersequent Set-Equality, Failure Leaves, and Deterministic Proof Search:**
   - Exact characterization of `HyperSetEq` under `mapSeqAt`, `insertCellAt`, and
     `appendClusterAt`; computable `chooseRule` and `chooseRule_none_isFailure`.
3. **Periodic Counter-Model Extraction (`Prop. 3.13`):**
   - Constructive periodic well-order model on `Ord2Below (oType H)` for any well-formed failure
     hypersequent, handling `(globR)` right-annotation walk and `(histR)` RHS witness induction.
4. **Small Branch Property (`Lemma 3.14`), Completeness (`Thm. 3.15`), and `coNP` (`Prop. 3.16`):**
   - Quadratic potential bounding every partial-proof branch by `2 * (|H0| + len H0 + 1) * |H0|`,
     completeness `Valid H -> Derivable none H`, computable `verifyRefutationBranch`, and `Prop. 4.1`.
-/
set_option autoImplicit false
namespace PNP.BaeldeLS18
/-! ## Section 1: Premise Bounds, Subformula Preservation, and Invertibility (Prop. 3.11) -/

/-- Length bound `<= 5` for `globRPremises`. -/
theorem globRPremises_len_le_five (H : Hypersequent) (cIdx : Nat) (c : Cell) (phi : TenseFormula) :
    (globRPremises H cIdx c phi).length <= 5 := by
  unfold globRPremises; dsimp only
  cases c.isCluster <;> (first | rw [ite_eq_left rfl] | rw [ite_eq_right Bool.false_ne_true]) <;>
    cases H[cIdx + 1]? with
  | none => simp only [List.length_cons, List.length_nil]; decide
  | some cn =>
    dsimp only; cases cn.isCluster <;> (first | rw [ite_eq_left rfl] | rw [ite_eq_right Bool.false_ne_true]) <;>
      (simp only [List.length_append, List.length_cons, List.length_nil]; decide)

/-- Length bound `<= 3` for `histRPremises`. -/
theorem histRPremises_len_le_three (H : Hypersequent) (cIdx : Nat) (phi : TenseFormula) :
    (histRPremises H cIdx phi).length <= 3 := by
  unfold histRPremises; cases cIdx with
  | zero => dsimp only; simp only [List.length_cons, List.length_nil]; decide
  | succ k =>
    dsimp only; cases H[k]? with
    | none => dsimp only; simp only [List.length_cons, List.length_nil]; decide
    | some cp => dsimp only; split <;> (simp only [List.length_append, List.length_cons, List.length_nil]; decide)

/-- Every rule instance in `HK_t L_l.3` generates at most 5 premises. -/
theorem applyRule_premises_len_le_five {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (h : applyRule H r = some ps) : ps.length <= 5 := by
  cases r <;> simp only [applyRule] at h <;> repeat (split at h) <;> try cases h
  all_goals (try simp only [List.length_cons, List.length_nil])
  all_goals first
    | decide
    | exact globRPremises_len_le_five _ _ _ _
    | exact Nat.le_trans (histRPremises_len_le_three _ _ _) (by decide)
private theorem lt_len_of_entryAt_m3 {H : Hypersequent} {j : Nat} {e : Prod Nat (Prod Bool Sequent)}
    (he : entryAt H j = some e) : j < len H :=
  ((List.getElem?_eq_some_iff).mp he).1
private theorem seqAt_lt_len {H : Hypersequent} {i : Nat} {s : Sequent}
    (h : seqAt H i = some s) : i < len H := by
  unfold seqAt at h
  cases he : entryAt H i with | none => rw [he] at h; cases h | some _ => exact lt_len_of_entryAt_m3 he
private theorem entryAt_of_lt_len_m3 {H : Hypersequent} {j : Nat} (hj : j < len H) :
    Exists fun e => entryAt H j = some e := by
  cases h : (flatEntriesAux 0 H)[j]? with
  | none => exact False.elim (Nat.not_le_of_lt hj (List.getElem?_eq_none_iff.mp h))
  | some e => exact Exists.intro e (by simp only [entryAt, flatEntries]; exact h)

/-- Predicate stating that a formula list `U` is closed under immediate subformulas. -/
def SubformulaClosed (U : List TenseFormula) : Prop :=
  (forall a b, MemL (.imp a b) U -> MemL a U /\ MemL b U) /\
  (forall a, MemL (.glob a) U -> MemL a U) /\
  (forall a, MemL (.hist a) U -> MemL a U)

/-- `subformulasH H` is always duplicate-free. -/
theorem noDup_subformulasH (H : Hypersequent) : NoDup (subformulasH H) :=
  noDup_dedupList _

/-- `subformulasH H` is closed under immediate subformulas. -/
theorem subformulaClosed_subformulasH (H : Hypersequent) : SubformulaClosed (subformulasH H) := by
  have hmem : forall x y, MemL x (subformulasH H) -> MemL y (TenseFormula.rawSubformulas x) ->
      MemL y (subformulasH H) := by
    intro x y hx hy; rw [subformulasH, mem_dedupList] at hx |-; simp only [MemL, List.mem_flatMap] at hx |-
    cases hx with | intro psi hpsi =>
      exact Exists.intro psi (And.intro hpsi.1 (TenseFormula.rawSubformulas_trans hpsi.2 hy))
  refine And.intro (fun a b hab => (And.intro ?_ ?_)) (And.intro (fun a ha => ?_) (fun a ha => ?_))
  . exact hmem (.imp a b) a hab (by simp [MemL, TenseFormula.rawSubformulas, TenseFormula.self_mem_rawSubformulas])
  . exact hmem (.imp a b) b hab (by simp [MemL, TenseFormula.rawSubformulas, TenseFormula.self_mem_rawSubformulas])
  . exact hmem (.glob a) a ha (by simp [MemL, TenseFormula.rawSubformulas, TenseFormula.self_mem_rawSubformulas])
  . exact hmem (.hist a) a ha (by simp [MemL, TenseFormula.rawSubformulas, TenseFormula.self_mem_rawSubformulas])
private theorem allFormulasIn_mapSeqAt {U : List TenseFormula} {H : Hypersequent}
    (hIn : AllFormulasIn U H) (pos : Nat) (f : Sequent -> Sequent)
    (hf : forall s, seqAt H pos = some s ->
      (forall phi, MemL phi (f s).lhs -> MemL phi U) /\
      (forall phi, MemL phi (f s).rhs -> MemL phi U) /\
      (forall phi, MemL phi (f s).ann -> MemL (.glob phi) U)) :
    AllFormulasIn U (mapSeqAt H pos f) := by
  intro i s hseq; rw [seqAt_mapSeqAt] at hseq
  cases horig : seqAt H i with
  | none => rw [horig] at hseq; cases hseq
  | some s0 =>
    rw [horig] at hseq; simp only [Option.map_some, Option.some.injEq] at hseq
    cases (inferInstance : Decidable (i = pos)) with
    | isTrue hip => rw [ite_eq_left hip] at hseq; subst hip hseq; exact hf s0 horig
    | isFalse hip => rw [ite_eq_right hip] at hseq; subst hseq; exact hIn i s0 horig
private theorem allFormulasIn_splice {U : List TenseFormula} {H H' : Hypersequent}
    (hIn : AllFormulasIn U H) (k : Nat) (newS : Sequent)
    (hseq : forall j, seqAt H' j = if j < k then seqAt H j else if j = k then some newS else seqAt H (j - 1))
    (hnew : (forall phi, MemL phi newS.lhs -> MemL phi U) /\
      (forall phi, MemL phi newS.rhs -> MemL phi U) /\
      (forall phi, MemL phi newS.ann -> MemL (.glob phi) U)) :
    AllFormulasIn U H' := by
  intro j s hj; rw [hseq j] at hj
  cases (inferInstance : Decidable (j < k)) with
  | isTrue hlt => rw [ite_eq_left hlt] at hj; exact hIn j s hj
  | isFalse hlt =>
    rw [ite_eq_right hlt] at hj
    cases (inferInstance : Decidable (j = k)) with
    | isTrue he => rw [ite_eq_left he] at hj; cases hj; exact hnew
    | isFalse hn => rw [ite_eq_right hn] at hj; exact hIn (j - 1) s hj
private theorem applyRule_bot_elim {H : Hypersequent} {i : Nat} {ps : List Hypersequent}
    (h : applyRule H (.bot i) = some ps) : Exists fun si => seqAt H i = some si /\ MemL .bot si.lhs /\ ps = [] := by
  simp only [applyRule] at h
  cases hsi : seqAt H i with
  | none => rw [hsi] at h; cases h
  | some si => simp [hsi] at h; exact Exists.intro si (And.intro rfl (And.intro h.1 h.2))
private theorem applyRule_ax_elim {H : Hypersequent} {i : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.ax i phi) = some ps) :
    Exists fun si => seqAt H i = some si /\ MemL phi si.lhs /\ MemL phi si.rhs /\ ps = [] := by
  simp only [applyRule] at h
  cases hsi : seqAt H i with
  | none => rw [hsi] at h; cases h
  | some si => simp [hsi] at h; exact Exists.intro si (And.intro rfl (And.intro h.1.1 (And.intro h.1.2 h.2)))
private theorem applyRule_annG_elim {H : Hypersequent} {i j : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.annG i j phi) = some ps) :
    Exists fun si => Exists fun sj => seqAt H i = some si /\ seqAt H j = some sj /\
      MemL phi si.ann /\ MemL (.glob phi) sj.rhs /\ ps = [] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsi : seqAt H i <;> cases hsj : seqAt H j <;> simp [hsi, hsj] at h
  exact Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro rfl (And.intro h.1.1 (And.intro h.1.2 h.2)))))
private theorem applyRule_annGCl_elim {H : Hypersequent} {i : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.annGCl i phi) = some ps) :
    Exists fun si => seqAt H i = some si /\ MemL phi si.ann /\ MemL (.glob phi) si.rhs /\ ps = [] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsi : seqAt H i <;> simp [hsi] at h
  exact Exists.intro _ (And.intro rfl (And.intro h.1.1 (And.intro h.1.2 h.2)))
private theorem applyRule_impL_elim {H : Hypersequent} {i : Nat} {a b : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.impL i a b) = some ps) :
    Exists fun si => seqAt H i = some si /\ MemL (.imp a b) si.lhs /\
      ps = [mapSeqAt H i (addRhs a), mapSeqAt H i (addLhs b)] := by
  simp only [applyRule] at h
  cases hsi : seqAt H i with
  | none => rw [hsi] at h; cases h
  | some si => simp [hsi] at h; exact Exists.intro si (And.intro rfl (And.intro h.1 h.2.symm))
private theorem applyRule_impR_elim {H : Hypersequent} {i : Nat} {a b : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.impR i a b) = some ps) :
    Exists fun si => seqAt H i = some si /\ MemL (.imp a b) si.rhs /\
      ps = [mapSeqAt H i (fun q => addRhs b (addLhs a q))] := by
  simp only [applyRule] at h
  cases hsi : seqAt H i with
  | none => rw [hsi] at h; cases h
  | some si => simp [hsi] at h; exact Exists.intro si (And.intro rfl (And.intro h.1 h.2.symm))
private theorem applyRule_globL_elim {H : Hypersequent} {i j : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.globL i j phi) = some ps) :
    Exists fun si => seqAt H i = some si /\ j < len H /\ MemL (.glob phi) si.lhs /\
      ps = [mapSeqAt H j (fun q => addLhs phi (addLhs (.glob phi) q))] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsi : seqAt H i <;> simp [hsi] at h
  exact Exists.intro _ (And.intro rfl (And.intro h.1.1 (And.intro h.1.2 h.2.symm)))
private theorem applyRule_globClL_elim {H : Hypersequent} {i : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.globClL i phi) = some ps) :
    Exists fun si => seqAt H i = some si /\ MemL (.glob phi) si.lhs /\ ps = [mapSeqAt H i (addLhs phi)] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsi : seqAt H i <;> simp [hsi] at h; exact (Exists.intro _ (And.intro rfl (And.intro h.1 h.2.symm)))
private theorem applyRule_histL_elim {H : Hypersequent} {i j : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.histL i j phi) = some ps) :
    Exists fun sj => seqAt H j = some sj /\ i < len H /\ MemL (.hist phi) sj.lhs /\
      ps = [mapSeqAt H i (fun q => addLhs phi (addLhs (.hist phi) q))] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsj : seqAt H j <;> simp [hsj] at h
  exact Exists.intro _ (And.intro rfl (And.intro h.1.1 (And.intro h.1.2 h.2.symm)))
private theorem applyRule_histClL_elim {H : Hypersequent} {i : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.histClL i phi) = some ps) :
    Exists fun si => seqAt H i = some si /\ MemL (.hist phi) si.lhs /\ ps = [mapSeqAt H i (addLhs phi)] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsi : seqAt H i <;> simp [hsi] at h; exact (Exists.intro _ (And.intro rfl (And.intro h.1 h.2.symm)))
private theorem applyRule_annGBar_elim {H : Hypersequent} {i j : Nat} {phi : TenseFormula} {ps : List Hypersequent}
    (h : applyRule H (.annGBar i j phi) = some ps) :
    Exists fun si => seqAt H i = some si /\ j < len H /\ MemL phi si.ann /\
      ps = [mapSeqAt H j (addLhs phi)] := by
  simp only [applyRule] at h; split at h <;> try cases h
  cases hsi : seqAt H i <;> simp [hsi] at h
  exact Exists.intro _ (And.intro rfl (And.intro h.1.1 (And.intro h.1.2 h.2.symm)))

/-- Every rule of `HK_t L_l.3` preserves `AllFormulasIn U` whenever `SubformulaClosed U`. -/
theorem applyRule_preserves_allFormulasIn {U : List TenseFormula} (hU : SubformulaClosed U)
    {H : Hypersequent} (hIn : AllFormulasIn U H) {r : RuleId} {ps : List Hypersequent}
    (hApp : applyRule H r = some ps) : forall p, MemL p ps -> AllFormulasIn U p := by
  intro p hp
  have hmap : forall pos (f : Sequent -> Sequent),
      (forall s, seqAt H pos = some s ->
        (forall phi, MemL phi (f s).lhs -> MemL phi s.lhs \/ MemL phi U) /\
        (forall phi, MemL phi (f s).rhs -> MemL phi s.rhs \/ MemL phi U) /\
        (forall phi, MemL phi (f s).ann -> MemL phi s.ann \/ MemL (.glob phi) U)) ->
      AllFormulasIn U (mapSeqAt H pos f) := fun pos f hf =>
    allFormulasIn_mapSeqAt hIn pos f (fun s hs =>
      let hi := hIn pos s hs; let hf' := hf s hs
      (And.intro (fun x hm => (hf'.1 x hm).elim (hi.1 x) id)
        (And.intro (fun x hm => (hf'.2.1 x hm).elim (hi.2.1 x) id) (fun x hm => (hf'.2.2 x hm).elim (hi.2.2 x) id))))
  have hcons : forall x (xs : List TenseFormula), MemL x U ->
      forall y, MemL y (x :: xs) -> MemL y xs \/ MemL y U := fun _ _ hx _ hy =>
    (List.mem_cons.mp hy).elim (fun e => Or.inr (by rw [e]; exact hx)) Or.inl
  have haddL : forall pos x, MemL x U -> AllFormulasIn U (mapSeqAt H pos (addLhs x)) :=
    fun pos x hx => hmap pos (addLhs x)
      (fun _ _ => And.intro (hcons _ _ hx) (And.intro (fun _ h => Or.inl h) (fun _ h => Or.inl h)))
  have haddR : forall pos x, MemL x U -> AllFormulasIn U (mapSeqAt H pos (addRhs x)) :=
    fun pos x hx => hmap pos (addRhs x)
      (fun _ _ => And.intro (fun _ h => Or.inl h) (And.intro (hcons _ _ hx) (fun _ h => Or.inl h)))
  cases r with
  | globR cIdx offset phi =>
    cases globR_some_elim hApp with | intro c hc => cases hc with | intro s hs =>
    have hps := hs.2.2.2.2; subst hps
    have hcLt : cIdx + 1 <= H.length := ((List.getElem?_eq_some_iff).mp hs.1).1
    have hG := (hIn (cellStart H cIdx + offset) s (seqAt_cellStart_add hs.1 hs.2.1)).2.1 (.glob phi) hs.2.2.1
    have hphi := hU.2.1 phi hG; let newS := Sequent.mk [] [phi] [phi]
    have hnew : (forall x, MemL x newS.lhs -> MemL x U) /\ (forall x, MemL x newS.rhs -> MemL x U) /\
        (forall x, MemL x newS.ann -> MemL (.glob x) U) :=
      And.intro (fun _ hx => by cases hx)
        (And.intro (fun x hx => by simp only [newS, MemL, List.mem_singleton] at hx; subst hx; exact hphi)
          (fun x hx => by simp only [newS, MemL, List.mem_singleton] at hx; subst hx; exact hG))
    have hins : forall cell : Cell, cell.seqs = [newS] -> AllFormulasIn U (insertCellAt H (cIdx + 1) cell) :=
      fun _ hsq => allFormulasIn_splice hIn (cellStart H (cIdx + 1)) newS (seqAt_insertCellAt hcLt hsq) hnew
    have hbase : forall q, MemL q (if c.isCluster then
          [insertCellAt H (cIdx + 1) (.seq newS), insertCellAt H (cIdx + 1) (.cluster newS []),
           appendClusterAt H cIdx newS]
        else [insertCellAt H (cIdx + 1) (.seq newS), insertCellAt H (cIdx + 1) (.cluster newS [])]) ->
        AllFormulasIn U q := by
      intro q hq; cases c with
      | seq _ =>
        simp only [Cell.isCluster, Bool.false_eq_true, ite_false, MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases hq with | inl e => subst e; exact hins _ rfl | inr e => subst e; exact hins _ rfl
      | cluster _ _ =>
        simp only [Cell.isCluster, ite_true, MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        . exact hins _ rfl
        . exact hins _ rfl
        . exact allFormulasIn_splice hIn (cellStart H (cIdx + 1)) newS (seqAt_appendClusterAt newS hs.1) hnew
    unfold globRPremises at hp; dsimp only at hp
    cases hN : H[cIdx + 1]? with
    | none => rw [hN] at hp; exact hbase p hp
    | some cn =>
      rw [hN] at hp; dsimp only at hp
      cases List.mem_append.mp hp with
      | inl hb => exact hbase p hb
      | inr ht =>
        have hp4 := haddR (cellStart H (cIdx + 1)) (.glob phi) hG
        cases hcn : cn.isCluster with
        | true =>
          rw [hcn, ite_eq_left rfl] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          subst ht; exact hp4
        | false =>
          rw [hcn, ite_eq_right Bool.false_ne_true] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht with | inl e => subst e; exact hp4 | inr e =>
            subst e; exact hmap (cellStart H (cIdx + 1)) (fun q => addAnn phi (addRhs phi q)) (fun _ _ =>
              And.intro (fun _ hx => Or.inl hx) (And.intro (hcons _ _ hphi)
                (fun x hx => (List.mem_cons.mp hx).elim (fun e => Or.inr (by rw [e]; exact hG)) Or.inl)))
  | histR cIdx offset phi =>
    cases histR_some_elim hApp with | intro c hc => cases hc with | intro s hs =>
    have hps := hs.2.2.2; subst hps
    have hcLt : cIdx <= H.length := Nat.le_of_lt ((List.getElem?_eq_some_iff).mp hs.1).1
    have hH := (hIn (cellStart H cIdx + offset) s (seqAt_cellStart_add hs.1 hs.2.1)).2.1 (.hist phi) hs.2.2.1
    have hphi := hU.2.2 phi hH
    let newS := Sequent.mk [.hist phi] [phi] []
    have hnew : (forall x, MemL x newS.lhs -> MemL x U) /\ (forall x, MemL x newS.rhs -> MemL x U) /\
        (forall x, MemL x newS.ann -> MemL (.glob x) U) :=
      And.intro (fun x hx => by simp only [newS, MemL, List.mem_singleton] at hx; subst hx; exact hH)
        (And.intro (fun x hx => by simp only [newS, MemL, List.mem_singleton] at hx; subst hx; exact hphi)
          (fun _ hx => by cases hx))
    have hp1 : forall i, i <= H.length -> AllFormulasIn U (insertCellAt H i (.seq newS)) := fun i hi =>
      allFormulasIn_splice hIn (cellStart H i) newS (seqAt_insertCellAt hi rfl) hnew
    unfold histRPremises at hp; cases cIdx with
    | zero =>
      dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact hp1 0 (Nat.zero_le _)
    | succ k =>
      dsimp only at hp; cases hk : H[k]? with
      | none =>
        rw [hk] at hp; dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp; exact hp1 (k + 1) hcLt
      | some cp =>
        rw [hk] at hp; dsimp only at hp
        have hp2 := haddR (cellStart H k) (.hist phi) hH
        have hp3 := hmap (cellStart H k) (fun q => addRhs phi (addLhs (.hist phi) q)) (fun _ _ =>
          (And.intro (hcons _ _ hH) (And.intro (hcons _ _ hphi) (fun _ hx => Or.inl hx))))
        cases hcp : cp.isCluster with
        | true =>
          rw [hcp, ite_eq_left rfl] at hp
          simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          cases hp with | inl e => subst e; exact hp1 (k + 1) hcLt | inr e => subst e; exact hp2
        | false =>
          rw [hcp, ite_eq_right Bool.false_ne_true] at hp
          simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          . exact hp1 (k + 1) hcLt
          . exact hp2
          . exact hp3
  | bot i => cases applyRule_bot_elim hApp with | intro _ hs => rw [hs.2.2] at hp; cases hp
  | ax i phi => cases applyRule_ax_elim hApp with | intro _ hs => rw [hs.2.2.2] at hp; cases hp
  | annG i j phi =>
    cases applyRule_annG_elim hApp with | intro _ h1 => cases h1 with | intro _ hs => rw [hs.2.2.2.2] at hp; cases hp
  | annGCl i phi => cases applyRule_annGCl_elim hApp with | intro _ hs => rw [hs.2.2.2] at hp; cases hp
  | impL i a b =>
    cases applyRule_impL_elim hApp with | intro si hs =>
    have hab := hU.1 a b ((hIn i si hs.1).1 (.imp a b) hs.2.1); rw [hs.2.2] at hp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hp with | inl e => subst e; exact haddR i a hab.1 | inr e => subst e; exact haddL i b hab.2
  | impR i a b =>
    cases applyRule_impR_elim hApp with | intro si hs =>
    have hab := hU.1 a b ((hIn i si hs.1).2.1 (.imp a b) hs.2.1); rw [hs.2.2] at hp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact hmap i (fun q => addRhs b (addLhs a q))
      (fun _ _ => And.intro (hcons _ _ hab.1) (And.intro (hcons _ _ hab.2) (fun _ h => Or.inl h)))
  | globL i j phi =>
    cases applyRule_globL_elim hApp with | intro si hs =>
    have hG := (hIn i si hs.1).1 (.glob phi) hs.2.2.1; rw [hs.2.2.2] at hp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact hmap j (fun q => addLhs phi (addLhs (.glob phi) q)) (fun _ _ =>
      (And.intro (fun x hx => (List.mem_cons.mp hx).elim (fun e => Or.inr (by rw [e]; exact hU.2.1 phi hG))
        (hcons _ _ hG x)) (And.intro (fun _ h => Or.inl h) (fun _ h => Or.inl h))))
  | globClL i phi =>
    cases applyRule_globClL_elim hApp with | intro si hs =>
    rw [hs.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact haddL i phi (hU.2.1 phi ((hIn i si hs.1).1 (.glob phi) hs.2.1))
  | histL i j phi =>
    cases applyRule_histL_elim hApp with | intro sj hs =>
    have hH := (hIn j sj hs.1).1 (.hist phi) hs.2.2.1; rw [hs.2.2.2] at hp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact hmap i (fun q => addLhs phi (addLhs (.hist phi) q)) (fun _ _ =>
      (And.intro (fun x hx => (List.mem_cons.mp hx).elim (fun e => Or.inr (by rw [e]; exact hU.2.2 phi hH))
        (hcons _ _ hH x)) (And.intro (fun _ h => Or.inl h) (fun _ h => Or.inl h))))
  | histClL i phi =>
    cases applyRule_histClL_elim hApp with | intro si hs =>
    rw [hs.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact haddL i phi (hU.2.2 phi ((hIn i si hs.1).1 (.hist phi) hs.2.1))
  | annGBar i j phi =>
    cases applyRule_annGBar_elim hApp with | intro si hs =>
    rw [hs.2.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact haddL j phi (hU.2.1 phi ((hIn i si hs.1).2.2 phi hs.2.2.1))
private def unmapSeqAtEmbedding {alpha : Type} {F : WellOrderFrame alpha} {H : Hypersequent}
    (pos : Nat) (f : Sequent -> Sequent) (E' : Embedding (mapSeqAt H pos f) F) : Embedding H F where
  mu := E'.mu
  nonempty := fun i hi => by rw [<- len_mapSeqAt H pos f] at hi; exact E'.nonempty i hi
  mono_strict := fun i j hij => E'.mono_strict i j ((relPos_mapSeqAt H pos i j f).2.1.mpr hij)
  eq_cluster := fun i j hij => E'.eq_cluster i j ((relPos_mapSeqAt H pos i j f).2.2.mpr hij)
  cluster_iff_limit := fun i hi => by
    rw [<- isClusterAt_mapSeqAt H pos i f]; rw [<- len_mapSeqAt H pos f] at hi; exact E'.cluster_iff_limit i hi
private theorem isCounterModel_unmapSeqAt {alpha : Type} {M : Model alpha} {H : Hypersequent}
    (pos : Nat) (f : Sequent -> Sequent)
    (hmono : forall s, seqAt H pos = some s ->
      (forall x, MemL x s.lhs -> MemL x (f s).lhs) /\
      (forall x, MemL x s.rhs -> MemL x (f s).rhs) /\
      (forall x, MemL x s.ann -> MemL x (f s).ann))
    (E' : Embedding (mapSeqAt H pos f) M.frame) (hcm' : IsCounterModelOf M (mapSeqAt H pos f) E') :
    IsCounterModelOf M H (unmapSeqAtEmbedding pos f E') := by
  have hmem : forall i s, seqAt H i = some s -> Exists fun s' =>
      i < len (mapSeqAt H pos f) /\ seqAt (mapSeqAt H pos f) i = some s' /\
      (forall x, MemL x s.lhs -> MemL x s'.lhs) /\ (forall x, MemL x s.rhs -> MemL x s'.rhs) /\
      (forall x, MemL x s.ann -> MemL x s'.ann) := by
    intro i s hseq; have hlt : i < len (mapSeqAt H pos f) := by rw [len_mapSeqAt]; exact seqAt_lt_len hseq
    rw [seqAt_mapSeqAt, hseq]
    cases (inferInstance : Decidable (i = pos)) with
    | isTrue hip =>
      simp only [Option.map_some]; rw [ite_eq_left hip]
      exact Exists.intro (f s) (And.intro hlt (And.intro rfl (hmono s (by rw [<- hip]; exact hseq))))
    | isFalse hip =>
      simp only [Option.map_some]; rw [ite_eq_right hip]
      exact Exists.intro s
        (And.intro hlt (And.intro rfl (And.intro (fun _ h => h) (And.intro (fun _ h => h) (fun _ h => h)))))
  refine And.intro ?_ ?_
  . intro i s phi _ hseq ha w hnw
    cases hmem i s hseq with | intro s' hs' => exact hcm'.1 i s' phi hs'.1 hs'.2.1 (hs'.2.2.2.2 phi ha) w hnw
  . intro i s _ hseq beta hbeta
    cases hmem i s hseq with | intro s' hs' =>
    cases hcm'.2 i s' hs'.1 hs'.2.1 beta hbeta with | intro w hw =>
    exact Exists.intro w (And.intro hw.1 (And.intro hw.2.1 (fun hsat => hw.2.2 (fun hl =>
      match hsat (fun phi hp => hl phi (hs'.2.2.1 phi hp)) with
      | Exists.intro psi hpsi => (Exists.intro psi (And.intro (hs'.2.2.2.1 psi hpsi.1) hpsi.2))))))
private theorem entryAt_splice_shift {H H' : Hypersequent} {k delta newC : Nat}
    {newIsCl : Bool} {newS : Sequent}
    (hEntry : forall j, entryAt H' j =
      if j < k then entryAt H j
      else if j = k then some (newC, newIsCl, newS)
      else (entryAt H (j - 1)).map (fun e => (e.1 + delta, e.2.1, e.2.2)))
    {a : Nat} {ea : Prod Nat (Prod Bool Sequent)} (ha : entryAt H a = some ea) :
    Exists fun ea' => entryAt H' (if a < k then a else a + 1) = some ea' /\
      ea'.1 = (if a < k then ea.1 else ea.1 + delta) /\ ea'.2.1 = ea.2.1 /\ ea'.2.2 = ea.2.2 := by
  cases (inferInstance : Decidable (a < k)) with
  | isTrue hak =>
    have h := hEntry a; rw [ite_eq_left hak, ha] at h
    exact Exists.intro ea
      (And.intro (by rw [ite_eq_left hak]; exact h) (And.intro (by rw [ite_eq_left hak]) (And.intro rfl rfl)))
  | isFalse hak =>
    have h := hEntry (a + 1)
    rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_trans (Nat.le_of_not_lt hak) (Nat.le_succ a))),
      ite_eq_right (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_of_not_lt hak) (Nat.lt_succ_self a))),
      show (a + 1) - 1 = a from rfl, ha] at h
    exact Exists.intro (ea.1 + delta, ea.2.1, ea.2.2)
      (And.intro (by rw [ite_eq_right hak]; exact h) (And.intro (by rw [ite_eq_right hak]) (And.intro rfl rfl)))
private def unsplitEmbedding {alpha : Type} {F : WellOrderFrame alpha} {H H' : Hypersequent}
    (k thresh delta newC : Nat) (newIsCl : Bool) (newS : Sequent)
    (hEntry : forall j, entryAt H' j =
      if j < k then entryAt H j
      else if j = k then some (newC, newIsCl, newS)
      else (entryAt H (j - 1)).map (fun e => (e.1 + delta, e.2.1, e.2.2)))
    (hOrigLt : forall j e, entryAt H j = some e -> (j < k <-> e.1 < thresh))
    (E' : Embedding H' F) : Embedding H F where
  mu := fun i => E'.mu (if i < k then i else i + 1)
  nonempty := fun i hi => by
    cases entryAt_of_lt_len_m3 hi with | intro _ he =>
    cases entryAt_splice_shift hEntry he with | intro _ he' => exact E'.nonempty _ (lt_len_of_entryAt_m3 he'.1)
  mono_strict := fun i j hij => by
    unfold StrictRelPos strictRelPosBool at hij
    cases hei : entryAt H i with | none => rw [hei] at hij; cases hij | some ei =>
    cases hej : entryAt H j with | none => rw [hei, hej] at hij; cases hij | some ej =>
    rw [hei, hej] at hij; simp only [decide_eq_true_eq] at hij
    cases entryAt_splice_shift hEntry hei with | intro ei' hei' =>
    cases entryAt_splice_shift hEntry hej with | intro ej' hej' =>
    refine E'.mono_strict _ _ ?_
    unfold StrictRelPos strictRelPosBool; rw [hei'.1, hej'.1]; dsimp only
    rw [hei'.2.1, hej'.2.1]; simp only [decide_eq_true_eq]
    cases (inferInstance : Decidable (i < k)) with
    | isTrue hik =>
      rw [ite_eq_left hik]; cases (inferInstance : Decidable (j < k)) with
      | isTrue hjk => rw [ite_eq_left hjk]; exact hij
      | isFalse hjk => rw [ite_eq_right hjk]; exact Nat.lt_of_lt_of_le hij (Nat.le_add_right _ _)
    | isFalse hik =>
      rw [ite_eq_right hik]
      have hthI : thresh <= ei.1 := Nat.le_of_not_lt (fun h => hik ((hOrigLt i ei hei).mpr h))
      cases (inferInstance : Decidable (j < k)) with
      | isTrue hjk =>
        exact False.elim (Nat.lt_irrefl _
          (Nat.lt_trans (Nat.lt_of_le_of_lt hthI hij) ((hOrigLt j ej hej).mp hjk)))
      | isFalse hjk => rw [ite_eq_right hjk]; exact Nat.add_lt_add_right hij delta
  eq_cluster := fun i j hij => by
    unfold SameClusterPos sameClusterPosBool at hij
    cases hei : entryAt H i with | none => rw [hei] at hij; cases hij | some ei =>
    cases hej : entryAt H j with | none => rw [hei, hej] at hij; cases hij | some ej =>
    rw [hei, hej] at hij; simp only [Bool.and_eq_true, beq_iff_eq] at hij
    cases entryAt_splice_shift hEntry hei with | intro ei' hei' =>
    cases entryAt_splice_shift hEntry hej with | intro ej' hej' =>
    refine E'.eq_cluster _ _ ?_
    unfold SameClusterPos sameClusterPosBool; rw [hei'.1, hej'.1]; dsimp only
    rw [hei'.2.1, hej'.2.1, hei'.2.2.1]; simp only [Bool.and_eq_true, beq_iff_eq]
    have hlt_eq : (i < k) <-> (j < k) := by rw [hOrigLt i ei hei, hOrigLt j ej hej, hij.1]
    cases (inferInstance : Decidable (i < k)) with
    | isTrue hik => rw [ite_eq_left hik, ite_eq_left (hlt_eq.mp hik)]; exact hij
    | isFalse hik =>
      rw [ite_eq_right hik, ite_eq_right (fun h => hik (hlt_eq.mpr h))]
      exact And.intro (congrArg (. + delta) hij.1) hij.2
  cluster_iff_limit := fun i hi => by
    cases entryAt_of_lt_len_m3 hi with | intro _ he =>
    cases entryAt_splice_shift hEntry he with | intro _ he' =>
    have hcl := E'.cluster_iff_limit (if i < k then i else i + 1) (lt_len_of_entryAt_m3 he'.1)
    have hclEq : isClusterAt H' (if i < k then i else i + 1) = isClusterAt H i := by
      unfold isClusterAt; rw [he'.1, he]; simp only [Option.map_some, Option.getD_some]; exact he'.2.2.1
    rw [hclEq] at hcl; exact hcl
private theorem isCounterModel_unsplit {alpha : Type} {M : Model alpha} {H H' : Hypersequent}
    (k thresh delta newC : Nat) (newIsCl : Bool) (newS : Sequent)
    (hEntry : forall j, entryAt H' j =
      if j < k then entryAt H j
      else if j = k then some (newC, newIsCl, newS)
      else (entryAt H (j - 1)).map (fun e => (e.1 + delta, e.2.1, e.2.2)))
    (hOrigLt : forall j e, entryAt H j = some e -> (j < k <-> e.1 < thresh))
    (E' : Embedding H' M.frame) (hcm' : IsCounterModelOf M H' E') :
    IsCounterModelOf M H (unsplitEmbedding k thresh delta newC newIsCl newS hEntry hOrigLt E') := by
  have hshift : forall i s, seqAt H i = some s ->
      Exists fun _ : (if i < k then i else i + 1) < len H' =>
        seqAt H' (if i < k then i else i + 1) = some s := fun i s hseq => by
    unfold seqAt at hseq
    cases he : entryAt H i with
    | none => rw [he] at hseq; cases hseq
    | some _ =>
      rw [he] at hseq; cases hseq
      cases entryAt_splice_shift hEntry he with | intro _ he' =>
      refine Exists.intro (lt_len_of_entryAt_m3 he'.1) ?_
      unfold seqAt; rw [he'.1]; simp only [Option.map_some]; rw [he'.2.2.2]
  refine And.intro ?_ ?_
  . intro i s phi _ hseq ha w hnw
    cases hshift i s hseq with | intro hlt hs' => exact hcm'.1 _ s phi hlt hs' ha w hnw
  . intro i s _ hseq beta hbeta
    cases hshift i s hseq with | intro hlt hs' => exact hcm'.2 _ s hlt hs' beta hbeta
private theorem flatEntriesAux_fst_ge_m3 (c0 idx : Nat) (xs : Hypersequent)
    {ex : Prod Nat (Prod Bool Sequent)} (hex : (flatEntriesAux c0 xs)[idx]? = some ex) : c0 <= ex.1 := by
  induction xs generalizing c0 idx with
  | nil => simp [flatEntriesAux] at hex
  | cons c cs ih =>
    simp only [flatEntriesAux, List.getElem?_append] at hex
    cases (inferInstance : Decidable (idx < (c.seqs.map fun s => (c0, c.isCluster, s)).length)) with
    | isTrue h =>
      rw [ite_eq_left h] at hex; simp only [List.getElem?_map, Option.map_eq_some_iff] at hex
      cases hex with | intro _ hs => rw [hs.2.symm]; exact Nat.le_refl _
    | isFalse h => rw [ite_eq_right h] at hex; exact Nat.le_trans (Nat.le_succ _) (ih (c0 + 1) _ hex)
private theorem entryAt_lt_cellStart_iff_m3 {H : Hypersequent} {cIdx j : Nat}
    {e : Prod Nat (Prod Bool Sequent)} (he : entryAt H j = some e) :
    j < cellStart H cIdx <-> e.1 < cIdx := by
  have aux : forall (c0 k : Nat) (xs : Hypersequent) (idx : Nat) (ex : Prod Nat (Prod Bool Sequent)),
      (flatEntriesAux c0 xs)[idx]? = some ex -> (idx < len (xs.take k) <-> ex.1 < c0 + k) := by
    intro c0 k xs idx ex hex
    induction xs generalizing c0 k idx with
    | nil => simp [flatEntriesAux] at hex
    | cons c cs ih =>
      cases k with
      | zero =>
        simp only [len, flatEntries, List.take_zero, flatEntriesAux, List.length_nil, Nat.add_zero]
        have hge := flatEntriesAux_fst_ge_m3 c0 idx (c :: cs) hex
        exact Iff.intro (fun h => False.elim (Nat.not_lt_zero _ h))
               (fun h => False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hge h)))
      | succ m =>
        simp only [len, flatEntries, List.take_succ_cons, flatEntriesAux,
          List.length_append, List.length_map] at hex |-
        have hln := length_flatEntriesAux_indep 1 0 (cs.take m)
        have hMapLen : (c.seqs.map (fun s => (c0, c.isCluster, s))).length = c.seqs.length := by simp
        rw [List.getElem?_append] at hex
        cases (inferInstance : Decidable (idx < c.seqs.length)) with
        | isTrue hidx =>
          rw [ite_eq_left (by rw [hMapLen]; exact hidx)] at hex
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hex
          cases hex with | intro _ hs =>
          have heq : ex.1 = c0 := by rw [hs.2.symm]
          rw [heq]; refine Iff.intro (fun _ => Nat.lt_add_of_pos_right (Nat.zero_lt_succ m))
            (fun _ => Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _))
        | isFalse hidx =>
          rw [ite_eq_right (by rw [hMapLen]; exact hidx)] at hex; rw [hMapLen] at hex
          have hsub := ih (c0 + 1) m (idx - c.seqs.length) hex
          rw [Nat.add_right_comm] at hsub; rw [hln]
          have h1 : idx < c.seqs.length + len (cs.take m) <-> idx - c.seqs.length < len (cs.take m) :=
            Iff.intro (fun h => Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hidx) h) (fun h => by
              have hle : c.seqs.length <= idx := Nat.le_of_not_lt hidx
              rw [<- Nat.add_sub_cancel' hle]; exact Nat.add_lt_add_left h _)
          exact h1.trans hsub
  rw [cellStart_eq_len_take]; have h := aux 0 cIdx H j e he; rw [Nat.zero_add] at h; exact h

/-- Invertibility of all rules of `HK_t L_l.3` (Proposition 3.11): any counter-model of a
premise pulls back to a counter-model of the conclusion. -/
theorem applyRule_invertible {alpha : Type} {M : Model alpha} {H : Hypersequent}
    {r : RuleId} {ps : List Hypersequent} (hApp : applyRule H r = some ps)
    {p : Hypersequent} (hp : MemL p ps)
    {E' : Embedding p M.frame} (hcm' : IsCounterModelOf M p E') :
    Exists fun E : Embedding H M.frame => IsCounterModelOf M H E := by
  have unmap_add : forall pos (f : Sequent -> Sequent), p = mapSeqAt H pos f ->
      (forall s, seqAt H pos = some s ->
        (forall x, MemL x s.lhs -> MemL x (f s).lhs) /\
        (forall x, MemL x s.rhs -> MemL x (f s).rhs) /\
        (forall x, MemL x s.ann -> MemL x (f s).ann)) ->
      Exists fun E : Embedding H M.frame => IsCounterModelOf M H E := fun pos f heq hf => by
    subst heq; exact (Exists.intro (unmapSeqAtEmbedding pos f E') (isCounterModel_unmapSeqAt pos f hf E' hcm'))
  have mono_L : forall (a : TenseFormula) s,
      (forall x, MemL x s.lhs -> MemL x (addLhs a s).lhs) /\
      (forall x, MemL x s.rhs -> MemL x (addLhs a s).rhs) /\
      (forall x, MemL x s.ann -> MemL x (addLhs a s).ann) := fun _ _ =>
    (And.intro (fun _ h => List.mem_cons_of_mem _ h) (And.intro (fun _ h => h) (fun _ h => h)))
  have mono_R : forall (a : TenseFormula) s,
      (forall x, MemL x s.lhs -> MemL x (addRhs a s).lhs) /\
      (forall x, MemL x s.rhs -> MemL x (addRhs a s).rhs) /\
      (forall x, MemL x s.ann -> MemL x (addRhs a s).ann) := fun _ _ =>
    (And.intro (fun _ h => h) (And.intro (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)))
  cases r with
  | globR cIdx offset phi =>
    cases globR_some_elim hApp with | intro c hc => cases hc with | intro s hs =>
    have hps := hs.2.2.2.2; subst hps
    have hcLt : cIdx + 1 <= H.length := ((List.getElem?_eq_some_iff).mp hs.1).1
    let newS := Sequent.mk [] [phi] [phi]
    have hbase : forall q, MemL q (if c.isCluster then
          [insertCellAt H (cIdx + 1) (.seq newS), insertCellAt H (cIdx + 1) (.cluster newS []),
           appendClusterAt H cIdx newS]
        else [insertCellAt H (cIdx + 1) (.seq newS),
              insertCellAt H (cIdx + 1) (.cluster newS [])]) ->
        p = q -> Exists fun E : Embedding H M.frame => IsCounterModelOf M H E := by
      intro q hq heq; subst heq; cases c with
      | seq sc =>
        have hcf : Not ((Cell.seq sc).isCluster = true) := Bool.false_ne_true
        rw [ite_eq_right hcf] at hq; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases hq with
        | inl e => subst e; exact Exists.intro _ (
            isCounterModel_unsplit (cellStart H (cIdx + 1)) (cIdx + 1) 1 (cIdx + 1)
            false newS (entryAt_insertCellAt hcLt rfl) (fun _ _ he => entryAt_lt_cellStart_iff_m3 he) E' hcm')
        | inr e => subst e; exact Exists.intro _ (
            isCounterModel_unsplit (cellStart H (cIdx + 1)) (cIdx + 1) 1 (cIdx + 1)
            true newS (entryAt_insertCellAt hcLt rfl) (fun _ _ he => entryAt_lt_cellStart_iff_m3 he) E' hcm')
      | cluster h t =>
        have hct : (Cell.cluster h t).isCluster = true := rfl
        rw [ite_eq_left hct] at hq; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        . exact (Exists.intro _ (isCounterModel_unsplit (cellStart H (cIdx + 1)) (cIdx + 1) 1 (cIdx + 1) false newS
            (entryAt_insertCellAt hcLt rfl) (fun _ _ he => entryAt_lt_cellStart_iff_m3 he) E' hcm'))
        . exact (Exists.intro _ (isCounterModel_unsplit (cellStart H (cIdx + 1)) (cIdx + 1) 1 (cIdx + 1) true newS
            (entryAt_insertCellAt hcLt rfl) (fun _ _ he => entryAt_lt_cellStart_iff_m3 he) E' hcm'))
        . exact (Exists.intro _ (isCounterModel_unsplit (cellStart H (cIdx + 1)) (cIdx + 1) 0 cIdx true newS
            (fun j => by
              have h := entryAt_appendClusterAt newS hs.1 j
              cases (inferInstance : Decidable (j < cellStart H (cIdx + 1))) with
              | isTrue ht => rw [ite_eq_left ht] at h |-; exact h
              | isFalse hf =>
                rw [ite_eq_right hf] at h |-
                cases (inferInstance : Decidable (j = cellStart H (cIdx + 1))) with
                | isTrue he => rw [ite_eq_left he] at h |-; exact h
                | isFalse hne =>
                  rw [ite_eq_right hne] at h |-; rw [h]
                  cases entryAt H (j - 1) <;> rfl)
            (fun _ _ he => entryAt_lt_cellStart_iff_m3 he) E' hcm'))
    unfold globRPremises at hp; dsimp only at hp
    cases hN : H[cIdx + 1]? with
    | none => rw [hN] at hp; exact hbase p hp rfl
    | some cn =>
      rw [hN] at hp; dsimp only at hp
      cases List.mem_append.mp hp with
      | inl hb => exact hbase p hb rfl
      | inr ht =>
        have hp4 : p = mapSeqAt H (cellStart H (cIdx + 1)) (addRhs (.glob phi)) -> _ :=
          fun heq => unmap_add _ _ heq (fun _ _ => mono_R (.glob phi) _)
        cases hcn : cn.isCluster with
        | true =>
          rw [hcn, ite_eq_left rfl] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; exact hp4 ht
        | false =>
          rw [hcn, ite_eq_right Bool.false_ne_true] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht with | inl e => exact hp4 e | inr e => exact unmap_add _ _ e (fun _ _ =>
            (And.intro (fun _ h => h) (And.intro (fun _ h => List.mem_cons_of_mem _ h)
              (fun _ h => List.mem_cons_of_mem _ h))))
  | histR cIdx offset phi =>
    cases histR_some_elim hApp with | intro c hc => cases hc with | intro s hs =>
    have hps := hs.2.2.2; subst hps
    have hcLt : cIdx <= H.length := Nat.le_of_lt ((List.getElem?_eq_some_iff).mp hs.1).1
    let newS := Sequent.mk [.hist phi] [phi] []
    have hp1 : p = insertCellAt H cIdx (.seq newS) ->
        Exists fun E : Embedding H M.frame => IsCounterModelOf M H E := fun heq => by
      subst heq; exact (Exists.intro _ (isCounterModel_unsplit (cellStart H cIdx) cIdx 1 cIdx false newS
        (entryAt_insertCellAt hcLt rfl) (fun _ _ he => entryAt_lt_cellStart_iff_m3 he) E' hcm'))
    unfold histRPremises at hp; cases cIdx with
    | zero => dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp1 hp
    | succ k =>
      dsimp only at hp; cases hk : H[k]? with
      | none =>
        rw [hk] at hp; dsimp only at hp
        simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hp1 hp
      | some cp =>
        rw [hk] at hp; dsimp only at hp; cases hcp : cp.isCluster with
        | true =>
          rw [hcp, ite_eq_left rfl] at hp
          simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          cases hp with | inl e => exact hp1 e | inr e => exact unmap_add _ _ e (fun _ _ => mono_R (.hist phi) _)
        | false =>
          rw [hcp, ite_eq_right Bool.false_ne_true] at hp
          simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with e | e | e
          . exact hp1 e
          . exact unmap_add _ _ e (fun _ _ => mono_R (.hist phi) _)
          . exact unmap_add _ _ e (fun _ _ =>
              (And.intro (fun _ h => List.mem_cons_of_mem _ h)
                (And.intro (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))))
  | bot i => cases applyRule_bot_elim hApp with | intro _ hs => rw [hs.2.2] at hp; cases hp
  | ax i _ => cases applyRule_ax_elim hApp with | intro _ hs => rw [hs.2.2.2] at hp; cases hp
  | annG i j _ =>
    cases applyRule_annG_elim hApp with | intro _ h1 => cases h1 with | intro _ hs => rw [hs.2.2.2.2] at hp; cases hp
  | annGCl i _ => cases applyRule_annGCl_elim hApp with | intro _ hs => rw [hs.2.2.2] at hp; cases hp
  | impL _ a b =>
    simp only [applyRule] at hApp; repeat (split at hApp) <;> try cases hApp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hp with
    | inl e => exact unmap_add _ _ e (fun _ _ => mono_R a _)
    | inr e => exact unmap_add _ _ e (fun _ _ => mono_L b _)
  | impR _ a b =>
    simp only [applyRule] at hApp; repeat (split at hApp) <;> try cases hApp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact unmap_add _ _ hp (fun _ _ =>
      (And.intro (fun _ h => List.mem_cons_of_mem _ h)
        (And.intro (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h))))
  | globL _ _ phi | histL _ _ phi =>
    simp only [applyRule] at hApp; repeat (split at hApp) <;> try cases hApp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact unmap_add _ _ hp (fun _ _ =>
      (And.intro (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        (And.intro (fun _ h => h) (fun _ h => h))))
  | globClL _ phi | histClL _ phi | annGBar _ _ phi =>
    simp only [applyRule] at hApp; repeat (split at hApp) <;> try cases hApp
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact unmap_add _ _ hp (fun _ _ => mono_L phi _)

/-- Validity transfers downward from a conclusion to every premise of an applicable rule. -/
theorem applyRule_valid_premises {H : Hypersequent} (hv : Valid H)
    {r : RuleId} {ps : List Hypersequent} (hApp : applyRule H r = some ps) :
    forall p, MemL p ps -> Valid p := fun p hp =>
  @Classical.byContradiction (Valid p) (fun hnv => by
    cases (not_valid_iff_hasCounterModel p).mp hnv with | intro alpha h1 =>
    cases h1 with | intro M h2 => cases h2 with | intro E' hcm' =>
    cases applyRule_invertible hApp hp hcm' with | intro E hcm =>
    exact (not_valid_iff_hasCounterModel H).mpr (Exists.intro alpha (Exists.intro M (Exists.intro E hcm))) hv)
/-! ## Section 2: Hypersequent Set-Equality, Failure Leaves, and Proof Search -/

/-- Exact iff characterization of `seqSetEqBool`. -/
theorem seqSetEqBool_iff {s1 s2 : Sequent} :
    seqSetEqBool s1 s2 = true <->
      (forall x, (MemL x s1.lhs <-> MemL x s2.lhs)) /\
      (forall x, (MemL x s1.rhs <-> MemL x s2.rhs)) /\
      (forall x, (MemL x s1.ann <-> MemL x s2.ann)) := by
  simp only [seqSetEqBool, Bool.and_eq_true, listSetEq_iff]
  exact Iff.intro (fun h => And.intro h.1.1 (And.intro h.1.2 h.2)) (fun h => And.intro (And.intro h.1 h.2.1) h.2.2)
private theorem seqSetEqBool_of_cellSetEqBool_mapCellAt {c : Cell} {pos : Nat} {f : Sequent -> Sequent}
    {s : Sequent} (hs : c.seqs[pos]? = some s)
    (heq : cellSetEqBool c (mapCellAt pos f c) = true) :
    seqSetEqBool s (f s) = true := by
  cases c with
  | seq s0 => cases pos with
    | zero => simp only [Cell.seqs, List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs; exact heq
    | succ _ => simp [Cell.seqs] at hs
  | cluster h t => cases pos with
    | zero =>
      simp only [Cell.seqs, List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
      simp only [mapCellAt, cellSetEqBool, Bool.and_eq_true] at heq; exact heq.1.1
    | succ k =>
      simp only [Cell.seqs, List.getElem?_cons_succ] at hs
      simp only [mapCellAt, cellSetEqBool, Bool.and_eq_true, List.all_eq_true] at heq
      have hzip : forall (l : List Sequent) (idx : Nat) (sq : Sequent), l[idx]? = some sq ->
          (forall p, Membership.mem (List.zip l (mapSeqListAt idx f l)) p -> seqSetEqBool p.1 p.2 = true) ->
          seqSetEqBool sq (f sq) = true := by
        intro l; induction l with
        | nil => intro _ _ hget _; simp at hget
        | cons x xs ih =>
          intro idx sq hget hall; cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            exact hall (x, f x) (List.mem_cons_self ..)
          | succ m =>
            simp only [List.getElem?_cons_succ] at hget
            exact ih m sq hget (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      exact hzip t k s hs heq.2
private theorem seqAt_cons_head_seq {c : Cell} {cs : Hypersequent} {pos : Nat} {s : Sequent}
    (hlt : pos < c.seqs.length) (hs : seqAt (c :: cs) pos = some s) : c.seqs[pos]? = some s := by
  unfold seqAt entryAt flatEntries flatEntriesAux at hs
  rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map, Option.map_map] at hs
  cases hget : c.seqs[pos]? with | none => rw [hget] at hs; cases hs | some _ => rw [hget] at hs; cases hs; rfl
private theorem seqAt_cons_tail_seq {c : Cell} {cs : Hypersequent} {pos : Nat} {s : Sequent}
    (hle : Not (pos < c.seqs.length)) (hs : seqAt (c :: cs) pos = some s) :
    seqAt cs (pos - c.seqs.length) = some s := by
  unfold seqAt entryAt flatEntries at hs |-; simp only [flatEntriesAux] at hs
  have hlen : (c.seqs.map (fun q => (0, c.isCluster, q))).length = c.seqs.length := by simp
  rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_of_not_lt hle), hlen] at hs
  have hsh := flatEntriesAux_cell_shift 0 1 (pos - c.seqs.length) cs; rw [Nat.zero_add] at hsh; rw [hsh] at hs
  cases hcs : (flatEntriesAux 0 cs)[pos - c.seqs.length]? with
  | none => rw [hcs] at hs; cases hs
  | some _ => rw [hcs] at hs; cases hs; rfl

/-- If `HyperSetEq H (mapSeqAt H pos f)` and `seqAt H pos = some s`, then `seqSetEqBool s (f s) = true`. -/
theorem seqSetEqBool_of_hyperSetEq_mapSeqAt {H : Hypersequent} {pos : Nat} {f : Sequent -> Sequent}
    {s : Sequent} (hs : seqAt H pos = some s) (heq : HyperSetEq H (mapSeqAt H pos f)) :
    seqSetEqBool s (f s) = true := by
  induction H generalizing pos with
  | nil => simp [seqAt, entryAt, flatEntries, flatEntriesAux] at hs
  | cons c cs ih =>
    unfold HyperSetEq mapSeqAt at heq; dsimp only at heq
    cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue hlt =>
      rw [ite_eq_left hlt] at heq; simp only [hyperSetEqBool, Bool.and_eq_true] at heq
      exact seqSetEqBool_of_cellSetEqBool_mapCellAt (seqAt_cons_head_seq hlt hs) heq.1
    | isFalse hlt =>
      rw [ite_eq_right hlt] at heq; simp only [hyperSetEqBool, Bool.and_eq_true] at heq
      exact ih (seqAt_cons_tail_seq hlt hs) heq.2

/-- Conversely, if `seqAt H pos = some s` and `seqSetEqBool s (f s) = true`, then `HyperSetEq H (mapSeqAt H pos f)`. -/
theorem hyperSetEq_mapSeqAt_of_seqSetEq {H : Hypersequent} {pos : Nat} {f : Sequent -> Sequent}
    {s : Sequent} (hs : seqAt H pos = some s) (heq : seqSetEqBool s (f s) = true) :
    HyperSetEq H (mapSeqAt H pos f) := by
  induction H generalizing pos with
  | nil => simp [seqAt, entryAt, flatEntries, flatEntriesAux] at hs
  | cons c cs ih =>
    unfold HyperSetEq mapSeqAt; dsimp only
    cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue hlt =>
      rw [ite_eq_left hlt]; simp only [hyperSetEqBool, Bool.and_eq_true]
      have hs' := seqAt_cons_head_seq hlt hs
      refine And.intro ?_ (hyperSetEq_refl cs)
      cases c with
      | seq _ => cases pos with
        | zero => simp only [Cell.seqs, List.getElem?_cons_zero, Option.some.injEq] at hs'; subst hs'; exact heq
        | succ _ => simp [Cell.seqs] at hs'
      | cluster h t => cases pos with
        | zero =>
          simp only [Cell.seqs, List.getElem?_cons_zero, Option.some.injEq] at hs'; subst hs'
          simp only [mapCellAt, cellSetEqBool, Bool.and_eq_true, beq_self_eq_true, and_true]
          have hcl := cellSetEqBool_refl (.cluster h t); simp only [cellSetEqBool, Bool.and_eq_true] at hcl
          exact And.intro heq hcl.2
        | succ k =>
          simp only [Cell.seqs, List.getElem?_cons_succ] at hs'
          have hlen : forall (l : List Sequent) (idx : Nat), (mapSeqListAt idx f l).length = l.length :=
            fun l => by
              induction l with
              | nil => intro idx; cases idx <;> rfl
              | cons _ _ ihl => intro idx; cases idx with
                | zero => rfl
                | succ m => simp only [mapSeqListAt, List.length_cons, ihl m]
          have hltEq : t.length == (mapSeqListAt k f t).length := beq_iff_eq.mpr (hlen t k).symm
          simp only [mapCellAt, cellSetEqBool, Bool.and_eq_true, List.all_eq_true, hltEq,
            seqSetEqBool_refl, true_and]
          have hz : forall (l : List Sequent) (idx : Nat) (sq : Sequent), l[idx]? = some sq ->
              seqSetEqBool sq (f sq) = true ->
              forall p, Membership.mem (List.zip l (mapSeqListAt idx f l)) p -> seqSetEqBool p.1 p.2 = true := by
            intro l; induction l with
            | nil => intro _ _ _ _ _ hp; cases hp
            | cons x xs ihl =>
              intro idx sq hget hsq p hp; cases idx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                cases List.mem_cons.mp hp with
                | inl e => rw [e]; exact hsq
                | inr hm =>
                  have hz2 := cellSetEqBool_refl (.cluster x xs)
                  simp only [cellSetEqBool, Bool.and_eq_true, List.all_eq_true] at hz2; exact hz2.2 p hm
              | succ m =>
                simp only [List.getElem?_cons_succ] at hget
                cases List.mem_cons.mp hp with
                | inl e => rw [e]; exact seqSetEqBool_refl x
                | inr hm => exact ihl m sq hget hsq p hm
          exact hz t k s hs' heq
    | isFalse hlt =>
      rw [ite_eq_right hlt]; simp only [hyperSetEqBool, Bool.and_eq_true]
      exact And.intro (cellSetEqBool_refl c) (ih (seqAt_cons_tail_seq hlt hs))
private theorem length_eq_of_hyperSetEq {H1 H2 : Hypersequent} (heq : HyperSetEq H1 H2) :
    H1.length = H2.length := by
  unfold HyperSetEq at heq; induction H1 generalizing H2 with
  | nil => cases H2 <;> simp [hyperSetEqBool] at heq |-
  | cons _ _ ih =>
    cases H2 with | nil => simp [hyperSetEqBool] at heq | cons _ _ =>
    simp only [hyperSetEqBool, Bool.and_eq_true] at heq; simp [List.length_cons, ih heq.2]

/-- `insertCellAt` never yields a set-equivalent hypersequent. -/
theorem not_hyperSetEq_insertCellAt (H : Hypersequent) (cIdx : Nat) (newCell : Cell) :
    Not (HyperSetEq H (insertCellAt H cIdx newCell)) := by
  intro heq; have hlen := length_eq_of_hyperSetEq heq; unfold insertCellAt at hlen
  simp only [List.length_append, List.length_singleton] at hlen
  have hsum : (H.take cIdx).length + (H.drop cIdx).length = H.length := by
    rw [<- List.length_append, List.take_append_drop]
  have hplus : (H.take cIdx).length + 1 + (H.drop cIdx).length = H.length + 1 := by
    rw [Nat.add_assoc, Nat.add_comm 1 (H.drop cIdx).length, <- Nat.add_assoc, hsum]
  rw [hplus] at hlen; exact Nat.ne_of_lt (Nat.lt_succ_self H.length) hlen

/-- `appendClusterAt` never yields a set-equivalent hypersequent. -/
theorem not_hyperSetEq_appendClusterAt {H : Hypersequent} {cIdx : Nat} {h : Sequent} {t : List Sequent}
    (newS : Sequent) (hc : H[cIdx]? = some (.cluster h t)) :
    Not (HyperSetEq H (appendClusterAt H cIdx newS)) := by
  intro heq; unfold HyperSetEq at heq; induction H generalizing cIdx with
  | nil => simp at hc
  | cons _ _ ih => cases cIdx with
    | zero =>
      simp at hc; subst hc; simp only [appendClusterAt, hyperSetEqBool, cellSetEqBool, Bool.and_eq_true] at heq
      have hlen : t.length = (t ++ [newS]).length := beq_iff_eq.mp heq.1.1.2
      simp only [List.length_append, List.length_singleton] at hlen
      exact Nat.ne_of_lt (Nat.lt_succ_self t.length) hlen
    | succ _ =>
      simp only [List.getElem?_cons_succ] at hc
      simp only [appendClusterAt, hyperSetEqBool, Bool.and_eq_true] at heq; exact ih hc heq.2

/-- A failure hypersequent (Definition 3.12) cannot apply any rule without repeating itself. -/
def IsFailureHypersequent (H : Hypersequent) : Prop :=
  forall r ps, applyRule H r = some ps -> Exists fun p => MemL p ps /\ HyperSetEq H p

/-- All 0-premise candidate rules for `H`. -/
def zeroCandidateRules (H : Hypersequent) : List RuleId :=
  let posList := List.range (len H)
  posList.flatMap fun i => match seqAt H i with
    | none => []
    | some si =>
      [RuleId.bot i] ++ (si.lhs.map fun phi => RuleId.ax i phi) ++
      (si.ann.flatMap fun phi => (RuleId.annGCl i phi) :: posList.map fun j => RuleId.annG i j phi)

/-- All `(H L)` and `({H L})` candidate rules for `H`. -/
def histCandidateRules (H : Hypersequent) : List RuleId :=
  let posList := List.range (len H)
  posList.flatMap fun idx => match seqAt H idx with
    | none => []
    | some s => s.lhs.flatMap fun f => match f with
      | .hist phi => RuleId.histClL idx phi :: posList.map fun i => RuleId.histL i idx phi
      | _ => []

/-- All remaining candidate rules (`impL`, `impR`, `globL`, `globClL`, `annGBar`, `globR`, `histR`). -/
def otherCandidateRules (H : Hypersequent) : List RuleId :=
  let posList := List.range (len H)
  let posRules := posList.flatMap fun i => match seqAt H i with
    | none => []
    | some si =>
      (si.lhs.flatMap fun f => match f with
        | .imp a b => [RuleId.impL i a b]
        | .glob phi => RuleId.globClL i phi :: posList.map fun j => RuleId.globL i j phi
        | _ => []) ++
      (si.rhs.flatMap fun f => match f with | .imp a b => [RuleId.impR i a b] | _ => []) ++
      (si.ann.flatMap fun phi => posList.map fun j => RuleId.annGBar i j phi)
  let cellRules := (List.range H.length).flatMap fun cIdx => match H[cIdx]? with
    | none => []
    | some c => (List.range c.seqs.length).flatMap fun offset => match c.seqs[offset]? with
      | none => []
      | some s => s.rhs.flatMap fun f => match f with
        | .glob phi => [RuleId.globR cIdx offset phi]
        | .hist phi => [RuleId.histR cIdx offset phi]
        | _ => []
  posRules ++ cellRules

/-- Check whether every premise in `ps` differs from `H` up to `HyperSetEq`. -/
def isNonRedundantBool (H : Hypersequent) (ps : List Hypersequent) : Bool :=
  ps.all fun p => !(hyperSetEqBool H p)

/-- Apply rule `r` to `H` only when all premises are non-redundant. -/
def applyNonRedundant (H : Hypersequent) (r : RuleId) : Option (Prod RuleId (List Hypersequent)) :=
  match applyRule H r with
  | some ps => if isNonRedundantBool H ps then some (r, ps) else none
  | none => none

/-- Check whether an `(ax)` rule applies to `H`. -/
def hasAxRule (H : Hypersequent) : Bool :=
  (zeroCandidateRules H).any fun r => match r with | .ax _ _ => (applyRule H r).isSome | _ => false

/-- Check whether any 0-premise rule applies to `H`. -/
def hasZeroPremiseRule (H : Hypersequent) : Bool :=
  (zeroCandidateRules H).any fun r => (applyRule H r).isSome

/-- Check whether `r` is a non-redundant 1-premise rule whose premise satisfies `(ax)`. -/
def isImmHistStepBool (H : Hypersequent) (r : RuleId) : Bool :=
  match applyRule H r with
  | some [p] => !(hyperSetEqBool H p) && hasAxRule p
  | _ => false

/-- Deterministic rule selector prioritizing 0-premise closures, immediate `(H L) -> (ax)`
steps, and any remaining non-redundant rule. -/
def chooseRule (H : Hypersequent) : Option (Prod RuleId (List Hypersequent)) :=
  match (zeroCandidateRules H).findSome? (applyNonRedundant H) with
  | some res => some res
  | none =>
    match (histCandidateRules H).findSome? (fun r =>
        if isImmHistStepBool H r then applyNonRedundant H r else none) with
    | some res => some res
    | none => (histCandidateRules H ++ otherCandidateRules H).findSome? (applyNonRedundant H)
private theorem findSome?_eq_none_iff {alpha beta : Type} {xs : List alpha} {f : alpha -> Option beta} :
    xs.findSome? f = none <-> forall x, MemL x xs -> f x = none := by
  induction xs with
  | nil => exact Iff.intro (fun _ _ hm => by cases hm) (fun _ => rfl)
  | cons a _ ih =>
    unfold List.findSome?; cases ha : f a with
    | none =>
      exact Iff.intro (fun h x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e]; exact ha) (ih.mp h x))
             (fun h => ih.mpr (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    | some _ =>
      exact Iff.intro (fun h => by cases h)
             (fun h => by have := h a (List.mem_cons_self ..); rw [ha] at this; cases this)
private theorem findSome?_eq_some_spec {alpha beta : Type} {xs : List alpha} {f : alpha -> Option beta}
    {b : beta} (h : xs.findSome? f = some b) : Exists fun x => MemL x xs /\ f x = some b := by
  induction xs with
  | nil => simp [List.findSome?] at h
  | cons a _ ih =>
    unfold List.findSome? at h; cases ha : f a with
    | none => rw [ha] at h; cases ih h with
      | intro x hx => exact Exists.intro x (And.intro (List.mem_cons_of_mem _ hx.1) hx.2)
    | some _ => rw [ha] at h; cases h; exact (Exists.intro a (And.intro (List.mem_cons_self ..) ha))
private theorem zeroCandidateRule_premises_nil {H : Hypersequent} {rz : RuleId} {psz : List Hypersequent}
    (hrz : MemL rz (zeroCandidateRules H)) (hap : applyRule H rz = some psz) : psz = [] := by
  simp only [zeroCandidateRules, MemL, List.mem_flatMap, List.mem_range] at hrz
  cases hrz with | intro i hi =>
  cases hsi : seqAt H i with | none => rw [hsi] at hi; cases hi.2 | some si =>
  rw [hsi] at hi
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  cases hi.2 with
  | inl h => cases h with
    | inl h => rw [h] at hap; simp only [applyRule, hsi] at hap; split at hap <;> cases hap; rfl
    | inr h => cases h with | intro _ h1 =>
      rw [<- h1.2] at hap; simp only [applyRule, hsi] at hap; split at hap <;> cases hap; rfl
  | inr h => cases h with | intro _ h1 => cases h1.2 with
    | inl h => rw [h] at hap; simp only [applyRule, hsi] at hap; (repeat (split at hap)) <;> cases hap; all_goals rfl
    | inr h => cases h with | intro _ h2 =>
      rw [<- h2.2] at hap; simp only [applyRule, hsi] at hap; (repeat (split at hap)) <;> cases hap; all_goals rfl

/-- Specification of `chooseRule H = some (r, ps)`. -/
theorem chooseRule_some_spec {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (h : chooseRule H = some (r, ps)) :
    applyRule H r = some ps /\ (forall p, MemL p ps -> Not (HyperSetEq H p)) /\
    (hasZeroPremiseRule H = true -> ps = []) := by
  have appNonRed : forall r0, applyNonRedundant H r0 = some (r, ps) ->
      r0 = r /\ applyRule H r = some ps /\ (forall p, MemL p ps -> Not (HyperSetEq H p)) := by
    intro r0 hr0; unfold applyNonRedundant at hr0
    cases ha : applyRule H r0 with | none => rw [ha] at hr0; cases hr0 | some ps0 =>
    rw [ha] at hr0; dsimp only at hr0
    cases hnr : isNonRedundantBool H ps0 with
    | false => rw [hnr, ite_eq_right Bool.false_ne_true] at hr0; cases hr0
    | true =>
      rw [hnr, ite_eq_left rfl] at hr0; cases hr0
      refine And.intro rfl (And.intro ha (fun p hp hEq => ?_))
      have hall := List.all_eq_true.mp hnr p hp
      unfold HyperSetEq at hEq; rw [hEq] at hall; cases hall
  unfold chooseRule at h
  cases h0 : (zeroCandidateRules H).findSome? (applyNonRedundant H) with
  | some _ =>
    rw [h0] at h; cases h; cases findSome?_eq_some_spec h0 with | intro rz hrz =>
    have hs := appNonRed rz hrz.2
    exact And.intro hs.2.1 (And.intro hs.2.2
      (fun _ => zeroCandidateRule_premises_nil hrz.1 (by rw [hs.1]; exact hs.2.1)))
  | none =>
    rw [h0] at h
    have hno0 : hasZeroPremiseRule H = false := by
      unfold hasZeroPremiseRule
      cases hAny : (zeroCandidateRules H).any (fun rz => (applyRule H rz).isSome) with
      | false => rfl
      | true =>
        cases List.any_eq_true.mp hAny with | intro rz hrz =>
        cases ha : applyRule H rz with | none => rw [ha] at hrz; cases hrz.2 | some psz =>
        have hnil := zeroCandidateRule_premises_nil hrz.1 ha; subst hnil
        have hnr : applyNonRedundant H rz = some (rz, []) := by simp [applyNonRedundant, ha, isNonRedundantBool]
        have hnone := findSome?_eq_none_iff.mp h0 rz hrz.1; rw [hnr] at hnone; cases hnone
    cases h1 : (histCandidateRules H).findSome? (fun r =>
        if isImmHistStepBool H r then applyNonRedundant H r else none) with
    | some _ =>
      rw [h1] at h; cases h; cases findSome?_eq_some_spec h1 with | intro rh hrh =>
      have himm := hrh.2
      cases hc : isImmHistStepBool H rh with
      | false => rw [hc, ite_eq_right Bool.false_ne_true] at himm; cases himm
      | true =>
        rw [hc, ite_eq_left rfl] at himm; have hs := appNonRed rh himm
        exact And.intro hs.2.1 (And.intro hs.2.2 (fun hz => by rw [hz] at hno0; cases hno0))
    | none =>
      rw [h1] at h; cases findSome?_eq_some_spec h with | intro ro hro =>
      have hs := appNonRed ro hro.2
      exact And.intro hs.2.1 (And.intro hs.2.2 (fun hz => by rw [hz] at hno0; cases hno0))

/-- If `chooseRule H = some (r, ps)` expands a child (`ps != []`), then any immediate
`(H L)` closure candidate forces `MemL r (histCandidateRules H)` and `isImmHistStepBool H r = true`. -/
theorem chooseRule_immHist_spec {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (h : chooseRule H = some (r, ps)) (hne : Not (ps = []))
    (hex : Exists fun rh => MemL rh (histCandidateRules H) /\ isImmHistStepBool H rh = true) :
    MemL r (histCandidateRules H) /\ isImmHistStepBool H r = true := by
  unfold chooseRule at h
  cases h0 : (zeroCandidateRules H).findSome? (applyNonRedundant H) with
  | some _ =>
    rw [h0] at h; cases h; cases findSome?_eq_some_spec h0 with | intro rz hrz =>
    unfold applyNonRedundant at hrz
    cases ha : applyRule H rz with
    | none => rw [ha] at hrz; cases hrz.2
    | some _ =>
      rw [ha] at hrz; dsimp only at hrz; split at hrz <;> cases hrz.2
      exact False.elim (hne (zeroCandidateRule_premises_nil hrz.1 ha))
  | none =>
    rw [h0] at h
    cases h1 : (histCandidateRules H).findSome? (fun r =>
        if isImmHistStepBool H r then applyNonRedundant H r else none) with
    | some _ =>
      rw [h1] at h; cases h; cases findSome?_eq_some_spec h1 with | intro rh hrh =>
      have himm := hrh.2
      cases hc : isImmHistStepBool H rh with
      | false => rw [hc, ite_eq_right Bool.false_ne_true] at himm; cases himm
      | true =>
        rw [hc, ite_eq_left rfl] at himm; unfold applyNonRedundant at himm
        cases ha : applyRule H rh with | none => rw [ha] at himm; cases himm | some _ =>
        rw [ha] at himm; dsimp only at himm; split at himm <;> cases himm; exact (And.intro hrh.1 hc)
    | none =>
      cases hex with | intro rh hrh =>
      have hnone := findSome?_eq_none_iff.mp h1 rh hrh.1
      rw [hrh.2, ite_eq_left rfl] at hnone
      have himm := hrh.2; unfold isImmHistStepBool at himm; unfold applyNonRedundant at hnone
      cases ha : applyRule H rh with
      | none => rw [ha] at himm; cases himm
      | some ps0 =>
        rw [ha] at himm hnone; cases ps0 with
        | nil => cases himm
        | cons p tail => cases tail with
          | cons _ _ => cases himm
          | nil =>
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at himm
            have hnr : isNonRedundantBool H [p] = true := by simp [isNonRedundantBool, himm.1]
            simp only [hnr, ite_true] at hnone; cases hnone
private theorem applyRule_mem_zeroOrOther {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (ha : applyRule H r = some ps) :
    MemL r (zeroCandidateRules H) \/ MemL r (histCandidateRules H ++ otherCandidateRules H) := by
  have hz : forall i si, seqAt H i = some si ->
      (r = .bot i \/ (Exists fun phi => MemL phi si.lhs /\ r = .ax i phi) \/
        (Exists fun phi => MemL phi si.ann /\ (r = .annGCl i phi \/
          Exists fun j => j < len H /\ r = .annG i j phi))) ->
      MemL r (zeroCandidateRules H) := by
    intro i si hsi hdisj; simp only [zeroCandidateRules, MemL, List.mem_flatMap, List.mem_range]
    refine Exists.intro i (And.intro (seqAt_lt_len hsi) ?_)
    rw [hsi]; simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_range]
    cases hdisj with
    | inl h => subst h; exact Or.inl (Or.inl (Or.inl rfl))
    | inr h => cases h with
      | inl h1 => cases h1 with | intro phi hp =>
        rw [hp.2]; exact Or.inl (Or.inr (Exists.intro phi (And.intro hp.1 rfl)))
      | inr h1 => cases h1 with | intro phi ha1 => cases ha1.2 with
        | inl h2 => rw [h2]; exact Or.inr (Exists.intro phi (And.intro ha1.1 (Or.inl rfl)))
        | inr h2 => cases h2 with | intro j hj =>
          rw [hj.2]; exact Or.inr (Exists.intro phi (And.intro ha1.1 (Or.inr (Exists.intro j (And.intro hj.1 rfl)))))
  cases r with
  | bot i => cases applyRule_bot_elim ha with | intro si hs => exact Or.inl (hz i si hs.1 (Or.inl rfl))
  | ax i phi =>
    cases applyRule_ax_elim ha with | intro si hs =>
      exact Or.inl (hz i si hs.1 (Or.inr (Or.inl (Exists.intro phi (And.intro hs.2.1 rfl)))))
  | annG i j phi =>
    cases applyRule_annG_elim ha with | intro si h1 => cases h1 with | intro sj hs =>
    exact Or.inl (hz i si hs.1 (Or.inr (Or.inr (Exists.intro phi
      (And.intro hs.2.2.1 (Or.inr (Exists.intro j (And.intro (seqAt_lt_len hs.2.1) rfl))))))))
  | annGCl i phi =>
    cases applyRule_annGCl_elim ha with | intro si hs =>
    exact Or.inl (hz i si hs.1 (Or.inr (Or.inr (Exists.intro phi (And.intro hs.2.1 (Or.inl rfl))))))
  | histL i j phi =>
    cases applyRule_histL_elim ha with | intro sj hs =>
    refine Or.inr (List.mem_append.mpr (Or.inl ?_))
    simp only [histCandidateRules, List.mem_flatMap, List.mem_range]
    refine (Exists.intro j (And.intro (seqAt_lt_len hs.1) ?_)); rw [hs.1]; simp only [List.mem_flatMap]
    refine Exists.intro (.hist phi) (And.intro hs.2.2.1 ?_); dsimp only
    simp only [List.mem_cons, List.mem_map, List.mem_range]; exact Or.inr (Exists.intro i (And.intro hs.2.1 rfl))
  | histClL i phi =>
    cases applyRule_histClL_elim ha with | intro si hs =>
    refine Or.inr (List.mem_append.mpr (Or.inl ?_))
    simp only [histCandidateRules, List.mem_flatMap, List.mem_range]
    refine (Exists.intro i (And.intro (seqAt_lt_len hs.1) ?_)); rw [hs.1]; simp only [List.mem_flatMap]
    exact Exists.intro (.hist phi) (And.intro hs.2.1 (List.mem_cons_self ..))
  | impL i a b =>
    cases applyRule_impL_elim ha with | intro si hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Exists.intro i (And.intro (seqAt_lt_len hs.1) ?_))
    rw [hs.1]; simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Exists.intro (.imp a b) (And.intro hs.2.1 (List.mem_cons_self ..))))
  | impR i a b =>
    cases applyRule_impR_elim ha with | intro si hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Exists.intro i (And.intro (seqAt_lt_len hs.1) ?_))
    rw [hs.1]; simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr (Exists.intro (.imp a b) (And.intro hs.2.1 (List.mem_cons_self ..))))
  | globL i j phi =>
    cases applyRule_globL_elim ha with | intro si hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Exists.intro i (And.intro (seqAt_lt_len hs.1) ?_))
    rw [hs.1]; simp only [List.mem_append, List.mem_flatMap]
    refine Or.inl (Or.inl (Exists.intro (.glob phi) (And.intro hs.2.2.1 ?_)))
    dsimp only; simp only [List.mem_cons, List.mem_map, List.mem_range]
    exact Or.inr (Exists.intro j (And.intro hs.2.1 rfl))
  | globClL i phi =>
    cases applyRule_globClL_elim ha with | intro si hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Exists.intro i (And.intro (seqAt_lt_len hs.1) ?_))
    rw [hs.1]; simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Exists.intro (.glob phi) (And.intro hs.2.1 (List.mem_cons_self ..))))
  | annGBar i j phi =>
    cases applyRule_annGBar_elim ha with | intro si hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inl (Exists.intro i (And.intro (seqAt_lt_len hs.1) ?_)); rw [hs.1]
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    exact Or.inr (Exists.intro phi (And.intro hs.2.2.1 (Exists.intro j (And.intro hs.2.1 rfl))))
  | globR cIdx offset phi =>
    cases globR_some_elim ha with | intro c hc => cases hc with | intro s hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inr (Exists.intro cIdx (And.intro (((List.getElem?_eq_some_iff).mp hs.1).1) ?_))
    rw [hs.1]; dsimp only; simp only [List.mem_flatMap, List.mem_range]
    refine Exists.intro offset (And.intro (((List.getElem?_eq_some_iff).mp hs.2.1).1) ?_)
    rw [hs.2.1]; simp only [List.mem_flatMap]
    exact Exists.intro (.glob phi) (And.intro hs.2.2.1 (List.mem_cons_self ..))
  | histR cIdx offset phi =>
    cases histR_some_elim ha with | intro c hc => cases hc with | intro s hs =>
    refine Or.inr (List.mem_append.mpr (Or.inr ?_))
    simp only [otherCandidateRules, List.mem_append, List.mem_flatMap, List.mem_range]
    refine Or.inr (Exists.intro cIdx (And.intro (((List.getElem?_eq_some_iff).mp hs.1).1) ?_))
    rw [hs.1]; dsimp only; simp only [List.mem_flatMap, List.mem_range]
    refine Exists.intro offset (And.intro (((List.getElem?_eq_some_iff).mp hs.2.1).1) ?_)
    rw [hs.2.1]; simp only [List.mem_flatMap]
    exact Exists.intro (.hist phi) (And.intro hs.2.2.1 (List.mem_cons_self ..))

/-- When `chooseRule H = none`, `H` is a failure hypersequent (no non-redundant rule applies). -/
theorem chooseRule_none_isFailure {H : Hypersequent} (h : chooseRule H = none) :
    IsFailureHypersequent H := by
  unfold chooseRule at h
  cases h0 : (zeroCandidateRules H).findSome? (applyNonRedundant H) with
  | some _ => rw [h0] at h; cases h
  | none =>
    rw [h0] at h
    cases h1 : (histCandidateRules H).findSome? (fun r =>
        if isImmHistStepBool H r then applyNonRedundant H r else none) with
    | some _ => rw [h1] at h; cases h
    | none =>
      rw [h1] at h
      have hn0 := findSome?_eq_none_iff.mp h0; have hn2 := findSome?_eq_none_iff.mp h
      intro r ps ha
      have hnr : applyNonRedundant H r = none := (applyRule_mem_zeroOrOther ha).elim (hn0 r) (hn2 r)
      unfold applyNonRedundant at hnr; rw [ha] at hnr; dsimp only at hnr
      cases hc : isNonRedundantBool H ps with
      | true => rw [hc, ite_eq_left rfl] at hnr; cases hnr
      | false =>
        unfold isNonRedundantBool at hc
        have hall : Not ((ps.all fun p => !(hyperSetEqBool H p)) = true) := by rw [hc]; exact Bool.false_ne_true
        exact Classical.byContradiction fun hn => hall (List.all_eq_true.mpr (fun p hp =>
          Classical.byContradiction fun hne => by
            cases hb : hyperSetEqBool H p with
            | true => exact hn (Exists.intro p (And.intro hp hb))
            | false => exact hne (by simp [hb])))
/-! ## Section 3: Periodic Counter-Model Extraction (Proposition 3.13) -/

/-- Ordinal endpoint `mu(i) < omega^2` assigned to position `i` of `H`. -/
def muOrd : Hypersequent -> Nat -> Ord2
  | [], _ => (0, 0)
  | .seq _ :: _, 0 => (0, 1)
  | .seq _ :: cs, i + 1 => ord2Add (0, 1) (muOrd cs i)
  | .cluster h t :: cs, i =>
    if i < (h :: t).length then (1, 0) else ord2Add (1, 0) (muOrd cs (i - (h :: t).length))

/-- Surjective periodic world-to-position map `pos : o(H) -> dom(H)`. -/
def findPosAux : Hypersequent -> Ord2 -> Nat
  | [], _ => 0
  | .seq _ :: _, (0, 0) => 0
  | .seq _ :: cs, (0, m + 1) => findPosAux cs (0, m) + 1
  | .seq _ :: cs, (k + 1, m) => findPosAux cs (k + 1, m) + 1
  | .cluster h t :: _, (0, m) => m % (h :: t).length
  | .cluster h t :: cs, (k + 1, m) => (h :: t).length + findPosAux cs (k, m)
private def shiftSeqOrd : Ord2 -> Ord2
  | (0, 0) => (0, 0)
  | (0, m + 1) => (0, m)
  | (k + 1, m) => (k + 1, m)
private def unshiftSeqOrd : Ord2 -> Ord2
  | (0, m) => (0, m + 1)
  | (k + 1, m) => (k + 1, m)
private theorem ord2Add_seq_eq (x : Ord2) : ord2Add (0, 1) x = unshiftSeqOrd x := by
  cases x with | mk a _ => cases a with
  | zero => simp [ord2Add, unshiftSeqOrd, Nat.add_comm]
  | succ _ => simp [ord2Add, unshiftSeqOrd]
private theorem shiftSeqOrd_unshift (x : Ord2) : shiftSeqOrd (unshiftSeqOrd x) = x := by
  cases x with | mk a _ => cases a <;> rfl
private theorem unshiftSeqOrd_ne_zero (x : Ord2) : Not (unshiftSeqOrd x = (0, 0)) := by
  cases x with | mk a _ => cases a <;> intro e <;> cases e
private theorem ord2Add_cluster (b : Ord2) : ord2Add (1, 0) b = (b.1 + 1, b.2) := by
  unfold ord2Add; cases b.1 with
  | zero => rw [ite_eq_left rfl]; simp
  | succ k => rw [ite_eq_right (Nat.succ_ne_zero k)]; simp [Nat.add_comm]
private theorem oType_seq_cons (s : Sequent) (cs : Hypersequent) :
    oType (.seq s :: cs) = unshiftSeqOrd (oType cs) := by
  simp only [oType, oTypeCell]; exact ord2Add_seq_eq _
private theorem oType_cluster_cons (h : Sequent) (t : List Sequent) (cs : Hypersequent) :
    oType (.cluster h t :: cs) = ((oType cs).1 + 1, (oType cs).2) := by
  simp only [oType, oTypeCell]; exact ord2Add_cluster _
private theorem ord2Lt_succ_fst_iff (k a m b : Nat) :
    ord2Lt (k + 1, m) (a + 1, b) <-> ord2Lt (k, m) (a, b) := by
  simp only [ord2Lt, Nat.succ_lt_succ_iff, Nat.succ.injEq]
private theorem ord2Lt_unshift_iff {w a : Ord2} (hw : Not (w = (0, 0))) :
    ord2Lt w (unshiftSeqOrd a) <-> ord2Lt (shiftSeqOrd w) a := by
  cases w with | mk wk wm => cases a with | mk ak am => cases wk with
  | zero => cases wm with
    | zero => exact False.elim (hw rfl)
    | succ m => cases ak with
      | zero => simp [shiftSeqOrd, unshiftSeqOrd, ord2Lt, Nat.succ_lt_succ_iff]
      | succ _ => simp [shiftSeqOrd, unshiftSeqOrd, ord2Lt, Nat.zero_lt_succ]
  | succ _ => cases ak with
    | zero =>
      exact Iff.intro
        (fun h => False.elim (by cases h with | inl h1 => exact Nat.not_lt_zero _ h1 | inr h2 => cases h2.1))
             (fun h => False.elim (by cases h with | inl h1 => exact Nat.not_lt_zero _ h1 | inr h2 => cases h2.1))
    | succ _ => simp [shiftSeqOrd, unshiftSeqOrd, ord2Lt]
private theorem ord2Lt_unshift_mono {a b : Ord2} (h : ord2Lt a b) :
    ord2Lt (unshiftSeqOrd a) (unshiftSeqOrd b) :=
  (ord2Lt_unshift_iff (unshiftSeqOrd_ne_zero a)).mpr (by rw [shiftSeqOrd_unshift]; exact h)
private theorem ord2Le_unshift_mono {a b : Ord2} (h : ord2Le a b) :
    ord2Le (unshiftSeqOrd a) (unshiftSeqOrd b) :=
  h.elim (fun h1 => Or.inl (ord2Lt_unshift_mono h1)) (fun e => Or.inr (congrArg unshiftSeqOrd e))
private theorem shiftSeqOrd_mono {w1 w2 : Ord2} (h1 : Not (w1 = (0, 0))) (h2 : Not (w2 = (0, 0)))
    (hlt : ord2Lt w1 w2) : ord2Lt (shiftSeqOrd w1) (shiftSeqOrd w2) := by
  cases w1 with | mk k1 m1 => cases w2 with | mk k2 m2 => cases k1 with
  | zero => cases m1 with
    | zero => exact False.elim (h1 rfl)
    | succ _ => cases k2 with
      | zero => cases m2 with
        | zero => exact False.elim (h2 rfl)
        | succ _ =>
          simp only [ord2Lt, Nat.lt_irrefl, false_or, true_and] at hlt
          exact Or.inr (And.intro rfl (Nat.lt_of_succ_lt_succ hlt))
      | succ b2 => exact Or.inl (Nat.zero_lt_succ b2)
  | succ _ => cases k2 with
    | zero => cases hlt with | inl h => exact absurd h (Nat.not_lt_zero _) | inr h => cases h.1
    | succ _ => exact hlt
private theorem findPosAux_seq_shift {s : Sequent} {cs : Hypersequent} {w : Ord2} (hw : Not (w = (0, 0))) :
    findPosAux (.seq s :: cs) w = findPosAux cs (shiftSeqOrd w) + 1 := by
  cases w with | mk wk wm => cases wk with
  | zero => cases wm with | zero => exact False.elim (hw rfl) | succ _ => rfl
  | succ _ => rfl
private theorem len_cons_m3 (c : Cell) (cs : Hypersequent) :
    len (c :: cs) = c.seqs.length + len cs := by
  unfold len flatEntries; simp only [flatEntriesAux, List.length_append, List.length_map]
  rw [length_flatEntriesAux_indep 1 0 cs]
private theorem len_seq_cons (s : Sequent) (cs : Hypersequent) :
    len (.seq s :: cs) = len cs + 1 := by
  rw [len_cons_m3, Nat.add_comm]; rfl
private theorem entryAt_cons_head {c : Cell} {cs : Hypersequent} {p : Nat} (hp : p < c.seqs.length) :
    entryAt (c :: cs) p = (c.seqs[p]?).map (fun s => (0, c.isCluster, s)) := by
  unfold entryAt flatEntries; simp only [flatEntriesAux]
  rw [List.getElem?_append_left (by simp [hp]), List.getElem?_map]
private theorem entryAt_cons_tail (c : Cell) (cs : Hypersequent) (i : Nat) :
    entryAt (c :: cs) (c.seqs.length + i) = (entryAt cs i).map (fun e => (e.1 + 1, e.2.1, e.2.2)) := by
  unfold entryAt flatEntries; simp only [flatEntriesAux]
  have hlen : (c.seqs.map fun s => (0, c.isCluster, s)).length = c.seqs.length := by simp
  rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _), hlen, Nat.add_sub_cancel_left]
  have hsh := flatEntriesAux_cell_shift 0 1 i cs; rw [Nat.zero_add] at hsh; exact hsh
private theorem entryAt_seq_tail (s : Sequent) (cs : Hypersequent) (i : Nat) :
    entryAt (.seq s :: cs) (i + 1) = (entryAt cs i).map (fun e => (e.1 + 1, e.2.1, e.2.2)) := by
  rw [Nat.add_comm i 1]; exact entryAt_cons_tail (.seq s) cs i
private theorem relPos_cons_tail (c : Cell) (cs : Hypersequent) (i j : Nat) :
    RelPos (c :: cs) (c.seqs.length + i) (c.seqs.length + j) <-> RelPos cs i j := by
  unfold RelPos relPosBool; rw [entryAt_cons_tail, entryAt_cons_tail]
  cases entryAt cs i <;> cases entryAt cs j <;> simp
private theorem relPos_seq_tail (s : Sequent) (cs : Hypersequent) (i j : Nat) :
    RelPos (.seq s :: cs) (i + 1) (j + 1) <-> RelPos cs i j := by
  rw [Nat.add_comm i 1, Nat.add_comm j 1]; exact relPos_cons_tail (.seq s) cs i j
private theorem strictRelPos_cons_head_tail {c : Cell} {cs : Hypersequent} {a b : Nat}
    (ha : a < c.seqs.length) (hb : b < len cs) : StrictRelPos (c :: cs) a (c.seqs.length + b) := by
  unfold StrictRelPos strictRelPosBool; rw [entryAt_cons_head ha, entryAt_cons_tail]
  cases hget : c.seqs[a]? with
  | none => exact False.elim (Nat.not_le_of_lt ha (List.getElem?_eq_none_iff.mp hget))
  | some _ => cases hbe : entryAt cs b with
    | none => exact False.elim (Nat.not_le_of_lt hb (List.getElem?_eq_none_iff.mp hbe))
    | some _ => simp [Nat.zero_lt_succ]
private theorem sameClusterPos_cluster_head {h : Sequent} {t : List Sequent} {cs : Hypersequent}
    {a b : Nat} (ha : a < (h :: t).length) (hb : b < (h :: t).length) :
    SameClusterPos (.cluster h t :: cs) a b := by
  unfold SameClusterPos sameClusterPosBool; rw [entryAt_cons_head ha, entryAt_cons_head hb]
  cases h1 : (h :: t)[a]? with
  | none => exact False.elim (Nat.not_le_of_lt ha (List.getElem?_eq_none_iff.mp h1))
  | some _ => cases h2 : (h :: t)[b]? with
    | none => exact False.elim (Nat.not_le_of_lt hb (List.getElem?_eq_none_iff.mp h2))
    | some _ => dsimp only [Cell.seqs, Cell.isCluster] at *; rw [h1, h2]; simp
private theorem relPos_trans_m3 {H : Hypersequent} {i j k : Nat}
    (hij : RelPos H i j) (hjk : RelPos H j k) : RelPos H i k := by
  unfold RelPos relPosBool at hij hjk |-
  cases hei : entryAt H i <;> cases hej : entryAt H j <;> cases hek : entryAt H k <;>
    simp [hei, hej, hek] at hij hjk |-
  rename_i ei ej ek
  cases hij with
  | inl h1 => cases hjk with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 => exact Or.inl (by rw [<- h2.1]; exact h1)
  | inr h1 => cases hjk with
    | inl h2 => exact Or.inl (by rw [h1.1]; exact h2)
    | inr h2 => exact Or.inr (And.intro (h1.1.trans h2.1) h1.2)
private theorem findPosAux_lt_len (H : Hypersequent) (w : Ord2) (hw : ord2Lt w (oType H)) :
    findPosAux H w < len H := by
  induction H generalizing w with
  | nil => cases hw with | inl h => exact absurd h (Nat.not_lt_zero _) | inr h => exact absurd h.2 (Nat.not_lt_zero _)
  | cons c cs ih => cases c with
    | seq s =>
      rw [len_seq_cons]; cases w with | mk wk wm => cases wk with
      | zero => cases wm with
        | zero => exact Nat.zero_lt_succ _
        | succ _ =>
          rw [oType_seq_cons] at hw
          exact Nat.succ_lt_succ (ih _ ((ord2Lt_unshift_iff (by intro e; cases e)).mp hw))
      | succ _ =>
        rw [oType_seq_cons] at hw
        exact Nat.succ_lt_succ (ih _ ((ord2Lt_unshift_iff (by intro e; cases e)).mp hw))
    | cluster h t =>
      rw [len_cons_m3]; dsimp only [Cell.seqs]; cases w with | mk wk wm => cases wk with
      | zero => exact Nat.lt_of_lt_of_le (Nat.mod_lt wm (Nat.zero_lt_succ t.length)) (Nat.le_add_right _ _)
      | succ k => rw [oType_cluster_cons, ord2Lt_succ_fst_iff] at hw; exact Nat.add_lt_add_left (ih (k, wm) hw) _
private theorem muOrd_bounds (H : Hypersequent) (i : Nat) (hi : i < len H) :
    ord2Lt (0, 0) (muOrd H i) /\ ord2Le (muOrd H i) (oType H) := by
  induction H generalizing i with
  | nil => simp [len, flatEntries, flatEntriesAux] at hi
  | cons c cs ih => cases c with
    | seq s =>
      rw [len_seq_cons] at hi; cases i with
      | zero =>
        simp only [muOrd, oType_seq_cons]
        refine And.intro (Or.inr (And.intro rfl (Nat.zero_lt_succ 0))) ?_
        rw [show (0, 1) = unshiftSeqOrd (0, 0) from rfl]
        exact ord2Le_unshift_mono (by
          cases oType cs with | mk a b => cases a with
          | zero => cases b with
            | zero => exact Or.inr rfl | succ _ => exact Or.inl (Or.inr (And.intro rfl (Nat.zero_lt_succ _)))
          | succ _ => exact Or.inl (Or.inl (Nat.zero_lt_succ _)))
      | succ k =>
        have hk := ih k (Nat.lt_of_succ_lt_succ hi)
        simp only [muOrd, ord2Add_seq_eq, oType_seq_cons]
        have hpos : ord2Lt (0, 0) (unshiftSeqOrd (muOrd cs k)) := by
          cases muOrd cs k with | mk a b => cases a with
          | zero => exact Or.inr (And.intro rfl (Nat.zero_lt_succ b))
          | succ _ => exact Or.inl (Nat.zero_lt_succ _)
        exact And.intro hpos (ord2Le_unshift_mono hk.2)
    | cluster h t =>
      rw [len_cons_m3] at hi; dsimp only [Cell.seqs] at hi
      cases (inferInstance : Decidable (i < (h :: t).length)) with
      | isTrue hlt =>
        simp only [muOrd, ite_eq_left hlt, oType_cluster_cons]
        refine And.intro (Or.inl (Nat.zero_lt_succ 0)) ?_
        cases h1 : (oType cs).1 with
        | zero => cases h2 : (oType cs).2 with
          | zero => exact Or.inr rfl
          | succ _ => exact Or.inl (Or.inr (And.intro ((Nat.zero_add 1).symm) (Nat.zero_lt_succ _)))
        | succ _ => exact Or.inl (Or.inl (Nat.lt_add_of_pos_left (Nat.zero_lt_succ _)))
      | isFalse hge =>
        simp only [muOrd, ite_eq_right hge, ord2Add_cluster, oType_cluster_cons]
        have hk := ih (i - (h :: t).length) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) hi)
        refine And.intro (Or.inl (Nat.zero_lt_succ _)) ?_
        cases hk.2 with
        | inl h1 => cases h1 with
          | inl h2 => exact Or.inl (Or.inl (Nat.succ_lt_succ h2))
          | inr h2 => exact Or.inl (Or.inr (And.intro (congrArg Nat.succ h2.1) h2.2))
        | inr e => rw [e]; exact Or.inr rfl
private theorem muOrd_snd_zero_iff (H : Hypersequent) (i : Nat) (hi : i < len H) :
    isClusterAt H i = true <-> (muOrd H i).2 = 0 := by
  induction H generalizing i with
  | nil => simp [len, flatEntries, flatEntriesAux] at hi
  | cons c cs ih => cases c with
    | seq s =>
      rw [len_seq_cons] at hi; cases i with
      | zero => simp [isClusterAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster, muOrd]
      | succ k =>
        have hk := ih k (Nat.lt_of_succ_lt_succ hi)
        have hcl : isClusterAt (.seq s :: cs) (k + 1) = isClusterAt cs k := by
          unfold isClusterAt; rw [entryAt_seq_tail]; cases entryAt cs k <;> rfl
        rw [hcl, hk]; simp only [muOrd, ord2Add_seq_eq]
        cases hmk : muOrd cs k with | mk a b => cases a with
        | zero =>
          simp only [unshiftSeqOrd]
          have hnz : Not (b = 0) := by
            have hb := (muOrd_bounds cs k (Nat.lt_of_succ_lt_succ hi)).1
            rw [hmk] at hb
            exact Nat.ne_of_gt (by cases hb with | inl h1 => exact absurd h1 (Nat.lt_irrefl _) | inr h2 => exact h2.2)
          exact Iff.intro (fun h => False.elim (hnz h)) (fun h => False.elim (Nat.succ_ne_zero b h))
        | succ _ => simp [unshiftSeqOrd]
    | cluster h t =>
      rw [len_cons_m3] at hi; dsimp only [Cell.seqs] at hi
      cases (inferInstance : Decidable (i < (h :: t).length)) with
      | isTrue hiL =>
        have hcl : isClusterAt (.cluster h t :: cs) i = true := by
          unfold isClusterAt; rw [entryAt_cons_head hiL]
          cases hget : (h :: t)[i]? with
          | none => exact False.elim (Nat.not_le_of_lt hiL (List.getElem?_eq_none_iff.mp hget))
          | some _ => rw [show (Cell.cluster h t).seqs[i]? = (h :: t)[i]? from rfl, hget]; rfl
        simp only [hcl, muOrd, ite_eq_left hiL]
      | isFalse hiL =>
        have hcl : isClusterAt (.cluster h t :: cs) i = isClusterAt cs (i - (h :: t).length) := by
          unfold isClusterAt
          have hi_eq : i = (Cell.cluster h t).seqs.length + (i - (h :: t).length) :=
            (Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)).symm
          conv => lhs; rw [hi_eq, entryAt_cons_tail]
          cases entryAt cs (i - (h :: t).length) <;> rfl
        rw [hcl, ih _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiL) hi)]
        simp only [muOrd, ite_eq_right hiL, ord2Add_cluster]
private theorem findPosAux_mono (H : Hypersequent) (w1 w2 : Ord2)
    (h12 : ord2Lt w1 w2) (hw2 : ord2Lt w2 (oType H)) :
    RelPos H (findPosAux H w1) (findPosAux H w2) := by
  induction H generalizing w1 w2 with
  | nil =>
    simp only [oType] at hw2
    cases hw2 with | inl h => exact absurd h (Nat.not_lt_zero _) | inr h => exact absurd h.2 (Nat.not_lt_zero _)
  | cons c cs ih => cases c with
    | seq s =>
      have hw1 := ord2Lt_trans h12 hw2
      cases (inferInstance : Decidable (w1 = (0, 0))) with
      | isTrue hz =>
        subst hz
        have hw2ne : Not (w2 = (0, 0)) := fun e => ord2Lt_irrefl _ (by rw [e] at h12; exact h12)
        rw [show findPosAux (.seq s :: cs) (0, 0) = 0 from rfl, findPosAux_seq_shift hw2ne]
        have h2lt := findPosAux_lt_len cs (shiftSeqOrd w2)
          ((ord2Lt_unshift_iff hw2ne).mp (by rw [oType_seq_cons] at hw2; exact hw2))
        rw [Nat.add_comm]
        exact (strictRelPos_iff_relPos_not_symm.mp
          (strictRelPos_cons_head_tail (c := .seq s) (cs := cs) (Nat.zero_lt_succ 0) h2lt)).1
      | isFalse hw1ne =>
        have hw2ne : Not (w2 = (0, 0)) := fun e => by
          subst e; cases h12 with
          | inl h => exact absurd h (Nat.not_lt_zero _)
          | inr h => exact absurd h.2 (Nat.not_lt_zero _)
        rw [findPosAux_seq_shift hw1ne, findPosAux_seq_shift hw2ne]
        have h2lt := (ord2Lt_unshift_iff hw2ne).mp (by rw [oType_seq_cons] at hw2; exact hw2)
        exact (relPos_seq_tail s cs _ _).mpr (ih _ _ (shiftSeqOrd_mono hw1ne hw2ne h12) h2lt)
    | cluster h t => cases w1 with | mk k1 m1 => cases w2 with | mk k2 m2 => cases k1 with
      | zero => cases k2 with
        | zero =>
          simp only [findPosAux]; exact (sameClusterPos_iff_relPos_symm.mp (sameClusterPos_cluster_head
            (Nat.mod_lt m1 (Nat.zero_lt_succ t.length)) (Nat.mod_lt m2 (Nat.zero_lt_succ t.length)))).1
        | succ k2' =>
          simp only [findPosAux]; rw [oType_cluster_cons, ord2Lt_succ_fst_iff] at hw2
          exact (strictRelPos_iff_relPos_not_symm.mp (strictRelPos_cons_head_tail (c := .cluster h t) (cs := cs)
            (Nat.mod_lt m1 (Nat.zero_lt_succ t.length)) (findPosAux_lt_len cs (k2', m2) hw2))).1
      | succ _ => cases k2 with
        | zero => cases h12 with | inl h1 => exact absurd h1 (Nat.not_lt_zero _) | inr h2 => cases h2.1
        | succ _ =>
          simp only [findPosAux]; rw [oType_cluster_cons, ord2Lt_succ_fst_iff] at hw2
          rw [ord2Lt_succ_fst_iff] at h12; exact (relPos_cons_tail (.cluster h t) cs _ _).mpr (ih _ _ h12 hw2)
private theorem findPosAux_lt_muOrd_iff (H : Hypersequent) (w : Ord2) (i : Nat)
    (hw : ord2Lt w (oType H)) (hi : i < len H) :
    ord2Lt w (muOrd H i) <-> RelPos H (findPosAux H w) i \/ findPosAux H w = i := by
  induction H generalizing w i with
  | nil => simp [len, flatEntries, flatEntriesAux] at hi
  | cons c cs ih => cases c with
    | seq s =>
      rw [len_seq_cons] at hi
      cases (inferInstance : Decidable (w = (0, 0))) with
      | isTrue hz =>
        subst hz; rw [show findPosAux (.seq s :: cs) (0, 0) = 0 from rfl]
        refine Iff.intro (fun _ => ?_) (fun _ => (muOrd_bounds (.seq s :: cs) i (by rw [len_seq_cons]; exact hi)).1)
        cases i with
        | zero => exact Or.inr rfl
        | succ k =>
          rw [Nat.add_comm k 1]
          exact Or.inl (strictRelPos_iff_relPos_not_symm.mp (strictRelPos_cons_head_tail
            (c := .seq s) (cs := cs) (Nat.zero_lt_succ 0) (Nat.lt_of_succ_lt_succ hi))).1
      | isFalse hwne =>
        rw [findPosAux_seq_shift hwne]; cases i with
        | zero =>
          simp only [muOrd]
          have hnotLt : Not (ord2Lt w (0, 1)) := fun hlt => by
            cases w with | mk wk wm => cases wk with
            | zero => cases wm with | zero => exact hwne rfl | succ _ =>
              cases hlt with
              | inl h1 => exact absurd h1 (Nat.lt_irrefl _)
              | inr h2 => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h2.2)
            | succ _ => cases hlt with | inl h1 => exact absurd h1 (Nat.not_lt_zero _) | inr h2 => cases h2.1
          refine Iff.intro (fun h => False.elim (hnotLt h)) (fun hr => ?_)
          cases hr with
          | inl hrel =>
            unfold RelPos relPosBool at hrel; rw [entryAt_seq_tail, entryAt_cons_head (Nat.zero_lt_succ 0)] at hrel
            dsimp only [Cell.seqs, Cell.isCluster] at hrel
            cases hce : entryAt cs (findPosAux cs (shiftSeqOrd w)) <;>
              simp [hce, Nat.not_lt_zero] at hrel
          | inr heq => cases heq
        | succ k =>
          have hkLen := Nat.lt_of_succ_lt_succ hi
          have hw' := (ord2Lt_unshift_iff hwne).mp (by rw [oType_seq_cons] at hw; exact hw)
          simp only [muOrd, ord2Add_seq_eq]; rw [ord2Lt_unshift_iff hwne, ih _ _ hw' hkLen, relPos_seq_tail s cs]
          exact Iff.intro (fun h => h.elim Or.inl (fun e => Or.inr (congrArg (. + 1) e)))
                 (fun h => h.elim Or.inl (fun e => Or.inr (Nat.succ.inj e)))
    | cluster h t =>
      rw [len_cons_m3] at hi; dsimp only [Cell.seqs] at hi
      cases w with | mk wk wm => cases wk with
      | zero =>
        simp only [findPosAux]
        have hmL := Nat.mod_lt wm (Nat.zero_lt_succ t.length)
        have hltMu : ord2Lt (0, wm) (muOrd (.cluster h t :: cs) i) := by
          cases hmi : (muOrd (.cluster h t :: cs) i).1 with
          | zero => cases (inferInstance : Decidable (i < (h :: t).length)) with
            | isTrue hiL => simp only [muOrd, ite_eq_left hiL] at hmi; cases hmi
            | isFalse hiL => simp only [muOrd, ite_eq_right hiL, ord2Add_cluster] at hmi; cases hmi
          | succ _ => exact Or.inl (by rw [hmi]; exact Nat.zero_lt_succ _)
        refine Iff.intro (fun _ => ?_) (fun _ => hltMu)
        cases (inferInstance : Decidable (i < (h :: t).length)) with
        | isTrue hiL => exact Or.inl (sameClusterPos_iff_relPos_symm.mp (sameClusterPos_cluster_head hmL hiL)).1
        | isFalse hiL =>
          have hst := (strictRelPos_iff_relPos_not_symm.mp
            (strictRelPos_cons_head_tail (c := .cluster h t) (cs := cs) hmL
              (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiL) hi))).1
          dsimp only [Cell.seqs] at hst; rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)] at hst; exact Or.inl hst
      | succ k =>
        simp only [findPosAux]; rw [oType_cluster_cons, ord2Lt_succ_fst_iff] at hw
        cases (inferInstance : Decidable (i < (h :: t).length)) with
        | isTrue hiL =>
          simp only [muOrd, ite_eq_left hiL]
          refine Iff.intro (fun hlt => False.elim (by
            cases hlt with
            | inl h1 => exact Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h1)
            | inr h2 => exact Nat.not_lt_zero wm h2.2))
            (fun hr => False.elim (by cases hr with
            | inl hrel =>
              unfold RelPos relPosBool at hrel
              rw [show (h :: t).length = (Cell.cluster h t).seqs.length from rfl,
                entryAt_cons_tail, entryAt_cons_head hiL] at hrel
              dsimp only [Cell.seqs, Cell.isCluster] at hrel
              cases h1 : entryAt cs (findPosAux cs (k, wm)) <;> cases h2 : (h :: t)[i]? <;>
                simp [h1, h2, Nat.not_lt_zero] at hrel
            | inr heq => exact Nat.not_le_of_lt hiL (by
                rw [<- heq]; exact Nat.le_add_right (h :: t).length (findPosAux cs (k, wm)))))
        | isFalse hiL =>
          have hiSub := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiL) hi
          simp only [muOrd, ite_eq_right hiL, ord2Add_cluster, ord2Lt_succ_fst_iff]
          rw [ih (k, wm) (i - (h :: t).length) hw hiSub]
          have hi_eq : (Cell.cluster h t).seqs.length + (i - (h :: t).length) = i :=
            Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)
          have hrel := relPos_cons_tail (.cluster h t) cs (findPosAux cs (k, wm)) (i - (h :: t).length)
          rw [hi_eq] at hrel; dsimp only [Cell.seqs] at hrel hi_eq; rw [hrel]
          exact Iff.intro (fun h => h.elim Or.inl (fun e => Or.inr (by rw [e]; exact hi_eq)))
                 (fun h => h.elim Or.inl (fun e => Or.inr (by rw [<- e]; exact (Nat.add_sub_cancel_left _ _).symm)))
private theorem findPosAux_witness_exists (H : Hypersequent) (i : Nat) (hi : i < len H) :
    Exists fun w => ord2Lt w (oType H) /\ findPosAux H w = i := by
  induction H generalizing i with
  | nil => simp [len, flatEntries, flatEntriesAux] at hi
  | cons c cs ih => cases c with
    | seq s =>
      rw [len_seq_cons] at hi; cases i with
      | zero =>
        refine (Exists.intro (0, 0) (And.intro ?_ rfl)); cases hcs : oType cs with | mk ak _ =>
        simp only [oType_seq_cons, hcs]; cases ak with
        | zero => exact Or.inr (And.intro rfl (Nat.zero_lt_succ _))
        | succ _ => exact Or.inl (Nat.zero_lt_succ _)
      | succ k =>
        cases ih k (Nat.lt_of_succ_lt_succ hi) with | intro wcs hw =>
        refine Exists.intro (unshiftSeqOrd wcs) (And.intro ?_ ?_)
        . rw [oType_seq_cons, ord2Lt_unshift_iff (unshiftSeqOrd_ne_zero _), shiftSeqOrd_unshift]; exact hw.1
        . rw [findPosAux_seq_shift (unshiftSeqOrd_ne_zero _), shiftSeqOrd_unshift, hw.2]
    | cluster h t =>
      rw [len_cons_m3] at hi; dsimp only [Cell.seqs] at hi
      cases (inferInstance : Decidable (i < (h :: t).length)) with
      | isTrue hiL =>
        refine Exists.intro (0, i) (And.intro ?_ ?_)
        . rw [oType_cluster_cons]; exact Or.inl (Nat.zero_lt_succ _)
        . simp only [findPosAux]; exact Nat.mod_eq_of_lt hiL
      | isFalse hiL =>
        cases ih (i - (h :: t).length) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiL) hi) with | intro wcs hw =>
        refine Exists.intro (wcs.1 + 1, wcs.2) (And.intro ?_ ?_)
        . rw [oType_cluster_cons, ord2Lt_succ_fst_iff]; exact hw.1
        . simp only [findPosAux, hw.2]; exact Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)
private theorem muOrd_strict_mono (H : Hypersequent) (i j : Nat) (hij : StrictRelPos H i j) :
    ord2Lt (muOrd H i) (muOrd H j) := by
  have hlt : i < len H /\ j < len H /\ i != j := by
    unfold StrictRelPos strictRelPosBool at hij
    cases hei : entryAt H i <;> cases hej : entryAt H j <;> simp [hei, hej] at hij
    exact And.intro (lt_len_of_entryAt_m3 hei) (And.intro (lt_len_of_entryAt_m3 hej)
      (bne_iff_ne.mpr (fun e => by subst e; rw [hei] at hej; cases hej; exact Nat.lt_irrefl _ hij)))
  cases findPosAux_witness_exists H j hlt.2.1 with | intro wj hwj =>
  have hwj_lt : ord2Lt wj (muOrd H j) := (findPosAux_lt_muOrd_iff H wj j hwj.1 hlt.2.1).mpr (Or.inr hwj.2)
  have hle : ord2Le (muOrd H i) wj := by
    cases ord2Lt_trich (muOrd H i) wj with
    | inl h => exact Or.inl h
    | inr hr => cases hr with
      | inl e => exact Or.inr e
      | inr hwji =>
        have hdis := (findPosAux_lt_muOrd_iff H wj i hwj.1 hlt.1).mp hwji
        rw [hwj.2] at hdis
        cases hdis with
        | inl hr => exact False.elim ((strictRelPos_iff_relPos_not_symm.mp hij).2 hr)
        | inr he => exact False.elim ((bne_iff_ne.mp hlt.2.2) he.symm)
  cases hle with
  | inl h => exact ord2Lt_trans h hwj_lt
  | inr e => rw [e]; exact hwj_lt
private theorem muOrd_eq_cluster (H : Hypersequent) (i j : Nat) (hij : SameClusterPos H i j) :
    muOrd H i = muOrd H j := by
  have hlt : i < len H /\ j < len H := by
    unfold SameClusterPos sameClusterPosBool at hij
    cases hei : entryAt H i <;> cases hej : entryAt H j <;> simp [hei, hej] at hij
    exact And.intro (lt_len_of_entryAt_m3 hei) (lt_len_of_entryAt_m3 hej)
  have hsym := sameClusterPos_iff_relPos_symm.mp hij
  have heqv : forall w, ord2Lt w (oType H) -> (ord2Lt w (muOrd H i) <-> ord2Lt w (muOrd H j)) := fun w hw => by
    rw [findPosAux_lt_muOrd_iff H w i hw hlt.1, findPosAux_lt_muOrd_iff H w j hw hlt.2]
    exact Iff.intro (fun h => Or.inl (h.elim (fun r => relPos_trans_m3 r hsym.1) (fun e => by rw [e]; exact hsym.1)))
           (fun h => Or.inl (h.elim (fun r => relPos_trans_m3 r hsym.2) (fun e => by rw [e]; exact hsym.2)))
  cases ord2Lt_trich (muOrd H i) (muOrd H j) with
  | inl hij' =>
    have hltO : ord2Lt (muOrd H i) (oType H) :=
      (muOrd_bounds H j hlt.2).2.elim (ord2Lt_trans hij') (fun e => by rw [<- e]; exact hij')
    exact False.elim (ord2Lt_irrefl _ ((heqv (muOrd H i) hltO).mpr hij'))
  | inr hr => cases hr with
    | inl e => exact e
    | inr hji' =>
      have hltO : ord2Lt (muOrd H j) (oType H) :=
        (muOrd_bounds H i hlt.1).2.elim (ord2Lt_trans hji') (fun e => by rw [<- e]; exact hji')
      exact False.elim (ord2Lt_irrefl _ ((heqv (muOrd H j) hltO).mp hji'))
private theorem findPosAux_witness_above (H : Hypersequent) (w : Ord2) (i : Nat)
    (hw : ord2Lt w (oType H)) (hi : i < len H) (hrel : RelPos H (findPosAux H w) i) :
    Exists fun w' => ord2Lt w w' /\ ord2Lt w' (oType H) /\ findPosAux H w' = i := by
  induction H generalizing w i with
  | nil => simp [len, flatEntries, flatEntriesAux] at hi
  | cons c cs ih => cases c with
    | seq s =>
      rw [len_seq_cons] at hi
      have hne0 : Not (i = 0) := fun e => by
        subst e; cases (inferInstance : Decidable (w = (0, 0))) with
        | isTrue hz =>
          subst hz; exact relPos_nonrefl_of_not_cluster
            (by simp [findPosAux, isClusterAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster]) hrel
        | isFalse hwne =>
          rw [findPosAux_seq_shift hwne] at hrel; unfold RelPos relPosBool at hrel
          rw [entryAt_seq_tail, entryAt_cons_head (Nat.zero_lt_succ 0)] at hrel
          dsimp only [Cell.seqs, Cell.isCluster] at hrel
          cases hce : entryAt cs (findPosAux cs (shiftSeqOrd w)) <;>
            simp [hce, Nat.not_lt_zero] at hrel
      cases i with | zero => exact False.elim (hne0 rfl) | succ k =>
      have hkLen := Nat.lt_of_succ_lt_succ hi
      cases (inferInstance : Decidable (w = (0, 0))) with
      | isTrue hz =>
        subst hz; cases findPosAux_witness_exists cs k hkLen with | intro wcs hwcs =>
        refine Exists.intro (unshiftSeqOrd wcs) (And.intro ?_ (And.intro ?_ ?_))
        . cases wcs with | mk a _ => cases a with
          | zero => exact Or.inr (And.intro rfl (Nat.zero_lt_succ _)) | succ _ => exact Or.inl (Nat.zero_lt_succ _)
        . rw [oType_seq_cons, ord2Lt_unshift_iff (unshiftSeqOrd_ne_zero _), shiftSeqOrd_unshift]; exact hwcs.1
        . rw [findPosAux_seq_shift (unshiftSeqOrd_ne_zero _), shiftSeqOrd_unshift, hwcs.2]
      | isFalse hwne =>
        rw [findPosAux_seq_shift hwne] at hrel
        have hrel' := (relPos_seq_tail s cs (findPosAux cs (shiftSeqOrd w)) k).mp hrel
        have hw' := (ord2Lt_unshift_iff hwne).mp (by rw [oType_seq_cons] at hw; exact hw)
        cases ih (shiftSeqOrd w) k hw' hkLen hrel' with | intro wcs hwcs =>
        refine Exists.intro (unshiftSeqOrd wcs) (And.intro ?_ (And.intro ?_ ?_))
        . cases w with | mk a b => cases wcs with | mk c d => cases a with
          | zero => cases b with | zero => exact False.elim (hwne rfl) | succ _ => cases c with
            | zero => exact Or.inr (And.intro rfl (Nat.succ_lt_succ
                (by cases hwcs.1 with | inl h => exact absurd h (Nat.lt_irrefl _) | inr h => exact h.2)))
            | succ _ => exact Or.inl (Nat.zero_lt_succ _)
          | succ _ => cases c with
            | zero => cases hwcs.1 with | inl h => exact absurd h (Nat.not_lt_zero _) | inr h => cases h.1
            | succ _ => exact hwcs.1
        . rw [oType_seq_cons, ord2Lt_unshift_iff (unshiftSeqOrd_ne_zero _), shiftSeqOrd_unshift]; exact hwcs.2.1
        . rw [findPosAux_seq_shift (unshiftSeqOrd_ne_zero _), shiftSeqOrd_unshift, hwcs.2.2]
    | cluster h t =>
      rw [len_cons_m3] at hi; dsimp only [Cell.seqs] at hi
      cases w with | mk wk wm => cases wk with
      | zero => cases (inferInstance : Decidable (i < (h :: t).length)) with
        | isTrue hiL =>
          let L := (h :: t).length; let m' := (wm / L + 1) * L + i
          have hm_lt : wm < m' := by
            have hdiv : wm = L * (wm / L) + wm % L := (Nat.div_add_mod wm L).symm
            have h1 : wm < L * (wm / L) + L := by
              conv => lhs; rw [hdiv]
              exact Nat.add_lt_add_left (Nat.mod_lt wm (Nat.zero_lt_succ t.length)) _
            have h2 : L * (wm / L) + L = (wm / L + 1) * L := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
            exact Nat.lt_of_lt_of_le (by rw [<- h2]; exact h1) (Nat.le_add_right _ _)
          refine Exists.intro (0, m') (And.intro (Or.inr (And.intro rfl hm_lt)) (And.intro ?_ ?_))
          . rw [oType_cluster_cons]; exact Or.inl (Nat.zero_lt_succ _)
          . simp only [findPosAux, m']
            rw [Nat.add_comm ((wm / L + 1) * L) i, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiL]
        | isFalse hiL =>
          cases findPosAux_witness_exists cs (i - (h :: t).length)
              (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiL) hi) with | intro wcs hwcs =>
          refine Exists.intro (wcs.1 + 1, wcs.2) (And.intro (Or.inl (Nat.zero_lt_succ _)) (And.intro ?_ ?_))
          . rw [oType_cluster_cons, ord2Lt_succ_fst_iff]; exact hwcs.1
          . simp only [findPosAux, hwcs.2]; exact Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)
      | succ k =>
        have hiL : Not (i < (h :: t).length) := fun hilt => by
          simp only [findPosAux] at hrel; unfold RelPos relPosBool at hrel
          rw [show (h :: t).length = (Cell.cluster h t).seqs.length from rfl,
            entryAt_cons_tail, entryAt_cons_head hilt] at hrel
          dsimp only [Cell.seqs, Cell.isCluster] at hrel
          cases h1 : entryAt cs (findPosAux cs (k, wm)) <;> cases h2 : (h :: t)[i]? <;>
            simp [h1, h2, Nat.not_lt_zero] at hrel
        rw [findPosAux] at hrel
        have hrel' : RelPos cs (findPosAux cs (k, wm)) (i - (h :: t).length) := by
          have hi_eq : (Cell.cluster h t).seqs.length + (i - (h :: t).length) = i :=
            Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)
          have hr := relPos_cons_tail (.cluster h t) cs (findPosAux cs (k, wm)) (i - (h :: t).length)
          rw [hi_eq] at hr; exact hr.mp hrel
        rw [oType_cluster_cons, ord2Lt_succ_fst_iff] at hw
        cases ih (k, wm) (i - (h :: t).length) hw
            (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hiL) hi) hrel' with | intro wcs hwcs =>
        refine Exists.intro (wcs.1 + 1, wcs.2) (And.intro ?_ (And.intro ?_ ?_))
        . rw [ord2Lt_succ_fst_iff]; exact hwcs.1
        . rw [oType_cluster_cons, ord2Lt_succ_fst_iff]; exact hwcs.2.1
        . simp only [findPosAux, hwcs.2.2]; exact Nat.add_sub_cancel' (Nat.le_of_not_lt hiL)
private def ord2Seg (bound b : Ord2) : InitSeg (Ord2Frame bound) where
  mem := fun w => ord2Lt w.1 b
  down := fun hab hbw => ord2Lt_trans hab hbw
private theorem ord2Seg_nonempty {bound b : Ord2} (hb : ord2Lt (0, 0) b) (hle : ord2Le b bound) :
    segNonempty (ord2Seg bound b) :=
  (Exists.intro (Subtype.mk (0, 0) (hle.elim (ord2Lt_trans hb) (fun e => by rw [<- e]; exact hb))) hb)
private theorem ord2Seg_limit_iff {bound b : Ord2} (hb : ord2Lt (0, 0) b) (hle : ord2Le b bound) :
    b.2 = 0 <-> segIsLimit (Ord2Frame bound) (ord2Seg bound b) := by
  refine Iff.intro ?_ ?_
  . intro hz; refine (And.intro (ord2Seg_nonempty hb hle) (fun x hx => ?_))
    cases b with | mk bk bm => dsimp only at hz; subst hz; cases bk with
    | zero => cases hb with | inl h => exact absurd h (Nat.lt_irrefl _) | inr h => exact absurd h.2 (Nat.lt_irrefl _)
    | succ k =>
      have hlt : ord2Lt (k, x.1.2 + 1) (k + 1, 0) := Or.inl (Nat.lt_succ_self k)
      refine Exists.intro (Subtype.mk (k, x.1.2 + 1)
        (hle.elim (ord2Lt_trans hlt) (fun e => Eq.mp (congrArg (ord2Lt (k, x.1.2 + 1)) e) hlt))) (And.intro hlt ?_)
      cases hx with
      | inl h1 => cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with
        | inl h => exact Or.inl h | inr e => exact Or.inr (And.intro e (Nat.lt_succ_self _))
      | inr h2 => exact absurd h2.2 (Nat.not_lt_zero _)
  . intro hlim; cases hbm : b.2 with | zero => rfl | succ m =>
    have hlt : ord2Lt (b.1, m) b := by
      cases b with | mk bk bm => dsimp only at hbm; subst hbm; exact Or.inr (And.intro rfl (Nat.lt_succ_self m))
    cases hlim.2 (Subtype.mk (b.1, m)
        (hle.elim (ord2Lt_trans hlt) (fun e => by rw [<- e]; exact hlt))) hlt with | intro y hy =>
    have heq : y.1.1 = b.1 := Nat.le_antisymm (ord2Le_fst (Or.inl hy.1))
      (by cases hy.2 with | inl h => exact Nat.le_of_lt h | inr h => exact Nat.le_of_eq h.1)
    have hy2 : m < y.1.2 := by
      cases hy.2 with | inl h => exact absurd (by rw [heq] at h; exact h) (Nat.lt_irrefl _) | inr h => exact h.2
    have hby : y.1.2 < m + 1 := by
      cases hy.1 with
      | inl h => exact absurd (by rw [heq] at h; exact h) (Nat.lt_irrefl _)
      | inr h => exact by rw [<- hbm]; exact h.2
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hy2) hby))
private def failureEmbedding (H : Hypersequent) : Embedding H (Ord2Frame (oType H)) where
  mu := fun i => ord2Seg (oType H) (muOrd H i)
  nonempty := fun i hi => ord2Seg_nonempty (muOrd_bounds H i hi).1 (muOrd_bounds H i hi).2
  mono_strict := fun i j hij => by
    have hlt := muOrd_strict_mono H i j hij
    have hj_len : j < len H := by
      unfold StrictRelPos strictRelPosBool at hij
      cases hei : entryAt H i <;> cases hej : entryAt H j <;> simp [hei, hej] at hij
      exact lt_len_of_entryAt_m3 hej
    have hmem : ord2Lt (muOrd H i) (oType H) :=
      (muOrd_bounds H j hj_len).2.elim (ord2Lt_trans hlt) (fun e => by rw [<- e]; exact hlt)
    exact Exists.intro (Subtype.mk (muOrd H i) hmem) (And.intro hlt (ord2Lt_irrefl _))
  eq_cluster := fun i j hij => by have heq := muOrd_eq_cluster H i j hij; simp only [ord2Seg, heq]
  cluster_iff_limit := fun i hi => by
    rw [muOrd_snd_zero_iff H i hi]; exact ord2Seg_limit_iff (muOrd_bounds H i hi).1 (muOrd_bounds H i hi).2
private def failureModel (H : Hypersequent) : Model (Ord2Below (oType H)) where
  frame := Ord2Frame (oType H)
  val := fun p w => match seqAt H (findPosAux H w.1) with | some s => s.lhs.contains (.var p) | none => false
private theorem strictRelPos_findPosAux_lt {H : Hypersequent} {w1 w2 : Ord2}
    (hw1 : ord2Lt w1 (oType H)) (_hw2 : ord2Lt w2 (oType H))
    (hst : StrictRelPos H (findPosAux H w1) (findPosAux H w2)) : ord2Lt w1 w2 := by
  cases ord2Lt_trich w1 w2 with
  | inl h => exact h
  | inr hr => cases hr with
    | inl e =>
      rw [e] at hst
      exact False.elim ((strictRelPos_iff_relPos_not_symm.mp hst).2 (strictRelPos_iff_relPos_not_symm.mp hst).1)
    | inr h => exact False.elim ((strictRelPos_iff_relPos_not_symm.mp hst).2 (findPosAux_mono H w2 w1 h hw1))
private theorem exists_cell_offset_of_seqAt {H : Hypersequent} {pos : Nat} {s : Sequent}
    (h : seqAt H pos = some s) : Exists fun cIdx => Exists fun offset => Exists fun c =>
      H[cIdx]? = some c /\ c.seqs[offset]? = some s /\ pos = cellStart H cIdx + offset := by
  induction H generalizing pos with
  | nil => simp [seqAt, entryAt, flatEntries, flatEntriesAux] at h
  | cons c cs ih => cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue hp =>
      have hs' : c.seqs[pos]? = some s := by
        rw [seqAt, entryAt_cons_head hp] at h; cases hget : c.seqs[pos]? <;> simp [hget] at h; subst h; rfl
      exact Exists.intro 0 (Exists.intro pos (Exists.intro c (And.intro rfl (And.intro hs' (Nat.zero_add pos).symm))))
    | isFalse hp =>
      have hs' : seqAt cs (pos - c.seqs.length) = some s := by
        unfold seqAt at h |-
        rw [show pos = c.seqs.length + (pos - c.seqs.length) from (Nat.add_sub_cancel' (Nat.le_of_not_lt hp)).symm,
          entryAt_cons_tail] at h
        cases he : entryAt cs (pos - c.seqs.length) with
        | none => rw [he] at h; cases h | some _ => rw [he] at h; exact h
      cases ih hs' with | intro cIdx hc => cases hc with | intro offset ho => cases ho with | intro c' hc' =>
      have hcs : cellStart (c :: cs) (cIdx + 1) = c.seqs.length + cellStart cs cIdx := by
        rw [cellStart_eq_len_take, List.take_succ_cons, len_cons_m3, <- cellStart_eq_len_take]
      exact Exists.intro (cIdx + 1) (Exists.intro offset (Exists.intro c' (And.intro hc'.1 (And.intro hc'.2.1
        (by rw [hcs, Nat.add_assoc, <- hc'.2.2]; exact (Nat.add_sub_cancel' (Nat.le_of_not_lt hp)).symm)))))
private theorem entryAt_same_noncluster_eq {H : Hypersequent} {i j : Nat}
    {ei ej : Prod Nat (Prod Bool Sequent)}
    (hi : entryAt H i = some ei) (hj : entryAt H j = some ej)
    (heq : ei.1 = ej.1) (hncl : ei.2.1 = false) : i = j := by
  have aux : forall (c0 a b : Nat) (xs : Hypersequent) {ea eb : Prod Nat (Prod Bool Sequent)},
      (flatEntriesAux c0 xs)[a]? = some ea -> (flatEntriesAux c0 xs)[b]? = some eb ->
      ea.1 = eb.1 -> ea.2.1 = false -> a = b := by
    intro c0 a b xs ea eb ha hb hab hfa; induction xs generalizing c0 a b with
    | nil => simp [flatEntriesAux] at ha
    | cons c cs ih =>
      simp only [flatEntriesAux, List.getElem?_append] at ha hb
      have hlen : (c.seqs.map fun s => (c0, c.isCluster, s)).length = c.seqs.length := by simp
      cases (inferInstance : Decidable (a < c.seqs.length)) with
      | isTrue haL =>
        rw [ite_eq_left (by rw [hlen]; exact haL)] at ha
        simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
        cases ha with | intro _ hsa =>
        have eaf : ea.1 = c0 := by rw [hsa.2.symm]
        have eac : ea.2.1 = c.isCluster := by rw [hsa.2.symm]
        cases (inferInstance : Decidable (b < c.seqs.length)) with
        | isTrue hbL =>
          rw [ite_eq_left (by rw [hlen]; exact hbL)] at hb; rw [eac] at hfa
          cases c with
          | cluster _ _ => cases hfa
          | seq _ => simp only [Cell.seqs, List.length_singleton] at haL hbL
                     exact (Nat.lt_one_iff.mp haL).trans (Nat.lt_one_iff.mp hbL).symm
        | isFalse hbL =>
          rw [ite_eq_right (by rw [hlen]; exact hbL)] at hb
          have hge := flatEntriesAux_fst_ge_m3 (c0 + 1) _ cs hb; rw [<- hab, eaf] at hge
          exact False.elim (Nat.not_lt_of_le hge (Nat.lt_succ_self c0))
      | isFalse haL =>
        rw [ite_eq_right (by rw [hlen]; exact haL)] at ha; cases (inferInstance : Decidable (b < c.seqs.length)) with
        | isTrue hbL =>
          rw [ite_eq_left (by rw [hlen]; exact hbL)] at hb
          simp only [List.getElem?_map, Option.map_eq_some_iff] at hb
          cases hb with | intro _ hsb =>
          have hge := flatEntriesAux_fst_ge_m3 (c0 + 1) _ cs ha; rw [hab, hsb.2.symm] at hge
          exact False.elim (Nat.not_lt_of_le hge (Nat.lt_succ_self c0))
        | isFalse hbL =>
          rw [ite_eq_right (by rw [hlen]; exact hbL)] at hb
          have h1 : (c.seqs.map fun s => (c0, c.isCluster, s)).length <= a := by rw [hlen]; exact Nat.le_of_not_lt haL
          have h2 : (c.seqs.map fun s => (c0, c.isCluster, s)).length <= b := by rw [hlen]; exact Nat.le_of_not_lt hbL
          rw [(Nat.sub_add_cancel h1).symm, (Nat.sub_add_cancel h2).symm, ih (c0 + 1) _ _ ha hb]
  exact aux 0 i j H hi hj heq hncl
private theorem failure_globR_hasAnn {H : Hypersequent} (hfail : IsFailureHypersequent H)
    {cIdx offset : Nat} {c : Cell} {s : Sequent} {phi : TenseFormula}
    (hc : H[cIdx]? = some c) (hs : c.seqs[offset]? = some s) (hm : MemL (.glob phi) s.rhs) :
    hasAnnotation H phi := by
  have aux : forall (d cIdx offset : Nat) (c : Cell) (s : Sequent),
      H.length - cIdx = d -> H[cIdx]? = some c -> c.seqs[offset]? = some s ->
      MemL (.glob phi) s.rhs -> hasAnnotation H phi := by
    intro d; induction d using Nat.lt_wfRel.wf.induction with | h d ih =>
    intro cIdx offset c s hd hc hs hm
    cases Classical.em (hasAnnotation H phi) with | inl ha => exact ha | inr hna =>
    have hnb : hasAnnotationBool H phi = false := by
      cases hb : hasAnnotationBool H phi with
      | false => rfl
      | true => exact False.elim (hna (hasAnnotationBool_iff.mp hb))
    have hApp : applyRule H (.globR cIdx offset phi) = some (globRPremises H cIdx c phi) := by
      simp only [applyRule, hc, hs, List.contains_iff_mem.mpr hm, hnb, Bool.not_false, Bool.and_self, ite_true]
    cases hfail (.globR cIdx offset phi) (globRPremises H cIdx c phi) hApp with | intro p hp =>
    unfold globRPremises at hp; dsimp only at hp
    have hNotBase : forall q, MemL q (if c.isCluster then
          [insertCellAt H (cIdx + 1) (.seq (Sequent.mk [] [phi] [phi])),
           insertCellAt H (cIdx + 1) (.cluster (Sequent.mk [] [phi] [phi]) []),
           appendClusterAt H cIdx (Sequent.mk [] [phi] [phi])]
        else [insertCellAt H (cIdx + 1) (.seq (Sequent.mk [] [phi] [phi])),
              insertCellAt H (cIdx + 1) (.cluster (Sequent.mk [] [phi] [phi]) [])]) ->
        Not (HyperSetEq H q) := by
      intro q hq; cases hcC : c with
      | seq sc =>
        rw [hcC] at hq; have hcf : Not ((Cell.seq sc).isCluster = true) := Bool.false_ne_true
        rw [ite_eq_right hcf] at hq; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases hq with
        | inl e => subst e; exact not_hyperSetEq_insertCellAt _ _ _
        | inr e => subst e; exact not_hyperSetEq_insertCellAt _ _ _
      | cluster h t =>
        rw [hcC] at hq; have hct : (Cell.cluster h t).isCluster = true := rfl
        rw [ite_eq_left hct] at hq; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        . exact not_hyperSetEq_insertCellAt _ _ _
        . exact not_hyperSetEq_insertCellAt _ _ _
        . exact not_hyperSetEq_appendClusterAt _ (by rw [<- hcC]; exact hc)
    cases hN : H[cIdx + 1]? with
    | none => rw [hN] at hp; exact False.elim (hNotBase p hp.1 hp.2)
    | some cn =>
      rw [hN] at hp; dsimp only at hp; cases List.mem_append.mp hp.1 with
      | inl hb => exact False.elim (hNotBase p hb hp.2)
      | inr ht =>
        let nextPos := cellStart H (cIdx + 1)
        let sN := match cn with | .seq s0 => s0 | .cluster h0 _ => h0
        have hcn0 : cn.seqs[0]? = some sN := by cases cn <;> rfl
        have hSeqN : seqAt H nextPos = some sN := by
          have hsa := seqAt_cellStart_add hN hcn0; rw [Nat.add_zero] at hsa; exact hsa
        have hp4_case : p = mapSeqAt H nextPos (addRhs (.glob phi)) -> hasAnnotation H phi := fun heq => by
          rw [heq] at hp
          have hG := ((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqN hp.2)).2.1
            (.glob phi)).mpr (List.mem_cons_self ..)
          have hlt : H.length - (cIdx + 1) < d := by
            rw [<- hd]; exact Nat.sub_lt_sub_left
              (Nat.lt_trans (Nat.lt_succ_self cIdx) ((List.getElem?_eq_some_iff).mp hN).1)
              (Nat.lt_succ_self cIdx)
          exact ih (H.length - (cIdx + 1)) hlt (cIdx + 1) 0 cn sN rfl hN hcn0 hG
        cases hcn : cn.isCluster with
        | true =>
          rw [hcn, ite_eq_left rfl] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; exact hp4_case ht
        | false =>
          rw [hcn, ite_eq_right Bool.false_ne_true] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht with | inl e => exact hp4_case e | inr e =>
            rw [e] at hp
            have haN := ((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqN hp.2)).2.2 phi).mpr
              (List.mem_cons_self ..)
            exact False.elim (hna (Exists.intro nextPos (Exists.intro sN (And.intro hSeqN haN))))
  exact aux (H.length - cIdx) cIdx offset c s rfl hc hs hm
private theorem failure_truth_lemma {H : Hypersequent} (hwf : WellFormed H)
    (hfail : IsFailureHypersequent H) (psi : TenseFormula) :
    forall w : Ord2Below (oType H), forall s, seqAt H (findPosAux H w.1) = some s ->
      (MemL psi s.lhs -> eval (failureModel H) w psi) /\
      (MemL psi s.rhs -> Not (eval (failureModel H) w psi)) := by
  have fail_map : forall {r : RuleId} {pos : Nat} {f : Sequent -> Sequent} {s : Sequent},
      seqAt H pos = some s -> applyRule H r = some [mapSeqAt H pos f] -> seqSetEqBool s (f s) = true := by
    intro r pos f s hseq hApp
    cases hfail r _ hApp with | intro p hp =>
    simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp.1] at hp; exact seqSetEqBool_of_hyperSetEq_mapSeqAt hseq hp.2
  induction psi with
  | bot =>
    intro w s hs; refine And.intro (fun hbot => False.elim ?_) (fun _ h => h)
    have hApp : applyRule H (.bot (findPosAux H w.1)) = some [] := by
      simp only [applyRule, hs, List.contains_iff_mem.mpr hbot, ite_true]
    cases hfail (.bot _) [] hApp with | intro _ hp => cases hp.1
  | var p =>
    intro w s hs; refine And.intro (fun hp => ?_) (fun hpr hev => ?_)
    . simp only [eval, failureModel, hs, List.contains_iff_mem.mpr hp]
    . simp only [eval, failureModel, hs] at hev
      have hApp : applyRule H (.ax (findPosAux H w.1) (.var p)) = some [] := by
        simp only [applyRule, hs, hev, List.contains_iff_mem.mpr hpr, Bool.and_self, ite_true]
      cases hfail (.ax _ _) [] hApp with | intro _ hp => cases hp.1
  | imp a b iha ihb =>
    intro w s hs; refine And.intro (fun hab ha => ?_) (fun hab h => ?_)
    . have hApp : applyRule H (.impL (findPosAux H w.1) a b) =
          some [mapSeqAt H (findPosAux H w.1) (addRhs a), mapSeqAt H (findPosAux H w.1) (addLhs b)] := by
        simp only [applyRule, hs, List.contains_iff_mem.mpr hab, ite_true]
      cases hfail (.impL _ a b) _ hApp with | intro p hp =>
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; cases hp.1 with
      | inl e =>
        rw [e] at hp
        exact False.elim ((iha w s hs).2
          (((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hs hp.2)).2.1 a).mpr (List.mem_cons_self ..)) ha)
      | inr e =>
        rw [e] at hp
        exact (ihb w s hs).1
          (((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hs hp.2)).1 b).mpr (List.mem_cons_self ..))
    . have hApp : applyRule H (.impR (findPosAux H w.1) a b) =
          some [mapSeqAt H (findPosAux H w.1) (fun q => addRhs b (addLhs a q))] := by
        simp only [applyRule, hs, List.contains_iff_mem.mpr hab, ite_true]
      have hsq := seqSetEqBool_iff.mp (fail_map hs hApp)
      exact (ihb w s hs).2 ((hsq.2.1 b).mpr (List.mem_cons_self ..))
        (h ((iha w s hs).1 ((hsq.1 a).mpr (List.mem_cons_self ..))))
  | glob phi ih =>
    intro w s hs; refine And.intro (fun hG v hv => ?_) (fun hG hev => ?_)
    . have hrel := findPosAux_mono H w.1 v.1 hv v.2; have hvp := findPosAux_lt_len H v.1 v.2
      cases entryAt_of_lt_len_m3 hvp with | intro ev hev =>
      have hsv : seqAt H (findPosAux H v.1) = some ev.2.2 := by unfold seqAt; rw [hev]; rfl
      have hphiL : MemL phi ev.2.2.lhs := by
        cases (inferInstance : Decidable (findPosAux H w.1 = findPosAux H v.1)) with
        | isTrue heq =>
          have hcl : isClusterAt H (findPosAux H v.1) = true := Classical.byContradiction fun hnc =>
            relPos_nonrefl_of_not_cluster
              (by cases hb : isClusterAt H (findPosAux H v.1) with | false => rfl | true => exact False.elim (hnc hb))
              (by rw [heq] at hrel; exact hrel)
          rw [<- heq] at hcl
          have hApp : applyRule H (.globClL (findPosAux H w.1) phi) =
              some [mapSeqAt H (findPosAux H w.1) (addLhs phi)] := by
            simp [applyRule, hcl, hs, hG]
          have hm0 := ((seqSetEqBool_iff.mp (fail_map hs hApp)).1 phi).mpr (List.mem_cons_self ..)
          have hevs : ev.2.2 = s := by rw [<- heq, hs] at hsv; cases hsv; rfl
          rw [hevs]; exact hm0
        | isFalse hne =>
          have hrelB : relPosBool H (findPosAux H w.1) (findPosAux H v.1) = true := hrel
          have hApp : applyRule H (.globL (findPosAux H w.1) (findPosAux H v.1) phi) =
              some [mapSeqAt H (findPosAux H v.1) (fun q => addLhs phi (addLhs (.glob phi) q))] := by
            simp only [applyRule, bne_iff_ne.mpr hne, hrelB, Bool.and_self, ite_true, hs,
              decide_eq_true hvp, List.contains_iff_mem.mpr hG]
          exact ((seqSetEqBool_iff.mp (fail_map hsv hApp)).1 phi).mpr (List.mem_cons_self ..)
      exact (ih v ev.2.2 hsv).1 hphiL
    . cases exists_cell_offset_of_seqAt hs with | intro cIdx hc =>
      cases hc with | intro offset ho => cases ho with | intro c hc' =>
      cases failure_globR_hasAnn hfail hc'.1 hc'.2.1 hG with | intro iAnn ha1 => cases ha1 with | intro sAnn ha2 =>
      have hiAnnLt := seqAt_lt_len ha2.1; have hphiR := hwf.ann_in_rhs iAnn sAnn ha2.1 phi ha2.2
      have hrel : RelPos H (findPosAux H w.1) iAnn := by
        have hpa : Exists fun ep => Exists fun ea =>
            entryAt H (findPosAux H w.1) = some ep /\ entryAt H iAnn = some ea := by
          have hs1 := hs; have ha1 := ha2.1; unfold seqAt at hs1 ha1
          cases hep : entryAt H (findPosAux H w.1) with | none => rw [hep] at hs1; cases hs1 | some ep =>
          cases hea : entryAt H iAnn with
          | none => rw [hea] at ha1; cases ha1 | some ea => exact Exists.intro ep (Exists.intro ea (And.intro rfl rfl))
        cases hpa with | intro ep hp1 => cases hp1 with | intro ea hp2 =>
        have hep := hp2.1; have hea := hp2.2
        cases Nat.lt_trichotomy ea.1 ep.1 with
        | inl hlt =>
          have hst : strictRelPosBool H iAnn (findPosAux H w.1) = true := by
            unfold strictRelPosBool; rw [hea, hep]; exact decide_eq_true hlt
          have hApp : applyRule H (.annG iAnn (findPosAux H w.1) phi) = some [] := by
            simp [applyRule, hst, ha2.1, hs, ha2.2, hG]
          cases hfail (.annG iAnn _ phi) [] hApp with | intro _ hp => cases hp.1
        | inr hr => cases hr with
          | inl heq => cases hcl : ep.2.1 with
            | true =>
              refine (sameClusterPos_iff_relPos_symm.mp ?_).1
              unfold SameClusterPos sameClusterPosBool; rw [hep, hea]; simp [heq.symm, hcl]
            | false =>
              have heqi := entryAt_same_noncluster_eq hea hep heq
                (by rw [flatEntriesAux_same_cell_cluster hea hep heq, hcl])
              have hsw : seqAt H iAnn = some s := by rw [heqi]; exact hs
              have hnc : isClusterAt H iAnn = false := by unfold isClusterAt; rw [heqi, hep]; exact hcl
              have hse : sAnn = s := by rw [hsw] at ha2; cases ha2.1; rfl
              have hApp : applyRule H (.annGCl iAnn phi) = some [] := by
                simp [applyRule, hnc, ha2.1, ha2.2, (by rw [hse]; exact hG : MemL (.glob phi) sAnn.rhs)]
              cases hfail (.annGCl iAnn phi) [] hApp with | intro _ hp => cases hp.1
          | inr hgt =>
            exact (strictRelPos_iff_relPos_not_symm.mp
              (by unfold StrictRelPos strictRelPosBool; rw [hep, hea]; exact decide_eq_true hgt)).1
      cases findPosAux_witness_above H w.1 iAnn w.2 hiAnnLt hrel with | intro w' hw' =>
      have hs' : seqAt H (findPosAux H w') = some sAnn := by rw [hw'.2.2]; exact ha2.1
      exact (ih (Subtype.mk w' hw'.2.1) sAnn hs').2 hphiR (hev (Subtype.mk w' hw'.2.1) hw'.1)
  | hist phi ih =>
    have hist_rhs : forall (cIdx offset : Nat) (c : Cell) (s : Sequent) (w : Ord2Below (oType H)),
        H[cIdx]? = some c -> c.seqs[offset]? = some s ->
        findPosAux H w.1 = cellStart H cIdx + offset ->
        MemL (.hist phi) s.rhs -> Not (eval (failureModel H) w (.hist phi)) := by
      intro cIdx; induction cIdx using Nat.lt_wfRel.wf.induction with | h cIdx ihC =>
      intro offset c s w hc hs hpos hm hev
      have hApp : applyRule H (.histR cIdx offset phi) = some (histRPremises H cIdx phi) := by
        simp only [applyRule, hc, hs, List.contains_iff_mem.mpr hm, ite_true]
      cases hfail (.histR cIdx offset phi) _ hApp with | intro p hp =>
      unfold histRPremises at hp; cases cIdx with
      | zero =>
        dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp.1] at hp; exact not_hyperSetEq_insertCellAt _ _ _ hp.2
      | succ k => dsimp only at hp; cases hk : H[k]? with
        | none =>
          rw [hk] at hp; dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rw [hp.1] at hp; exact not_hyperSetEq_insertCellAt _ _ _ hp.2
        | some cp =>
          rw [hk] at hp; dsimp only at hp; let prevPos := cellStart H k
          let sP := match cp with | .seq s0 => s0 | .cluster h0 _ => h0
          have hcp0 : cp.seqs[0]? = some sP := by cases cp <;> rfl
          have hSeqP := seqAt_cellStart_add hk hcp0; rw [Nat.add_zero] at hSeqP
          cases findPosAux_witness_exists H prevPos (seqAt_lt_len hSeqP) with | intro wp hwp =>
          have hwp_lt : ord2Lt wp w.1 := by
            refine strictRelPos_findPosAux_lt hwp.1 w.2 ?_; rw [hwp.2, hpos]
            have hep := entryAt_cellStart_add hk hcp0; rw [Nat.add_zero] at hep
            have hec := entryAt_cellStart_add hc hs
            unfold StrictRelPos strictRelPosBool; rw [hep, hec]; exact decide_eq_true (Nat.lt_succ_self k)
          have hSeqWp : seqAt H (findPosAux H wp) = some sP := by rw [hwp.2]; exact hSeqP
          have hp2_case : p = mapSeqAt H prevPos (addRhs (.hist phi)) -> False := fun heq => by
            rw [heq] at hp
            have hHR := ((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqP hp.2)).2.1
              (.hist phi)).mpr (List.mem_cons_self ..)
            exact ihC k (Nat.lt_succ_self k) 0 cp sP (Subtype.mk wp hwp.1) hk hcp0 (by rw [hwp.2, Nat.add_zero]) hHR
              (fun v hv => hev v (ord2Lt_trans hv hwp_lt))
          cases hcp : cp.isCluster with
          | true =>
            rw [hcp, ite_eq_left rfl] at hp
            simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
            cases hp.1 with
            | inl e => rw [e] at hp; exact not_hyperSetEq_insertCellAt _ _ _ hp.2
            | inr e => exact hp2_case e
          | false =>
            rw [hcp, ite_eq_right Bool.false_ne_true] at hp
            simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp.1 with e | e | e
            . rw [e] at hp; exact not_hyperSetEq_insertCellAt _ _ _ hp.2
            . exact hp2_case e
            . rw [e] at hp
              have hphiR := ((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hSeqP hp.2)).2.1 phi).mpr
                (List.mem_cons_self ..)
              exact (ih (Subtype.mk wp hwp.1) _ hSeqWp).2 hphiR (hev (Subtype.mk wp hwp.1) hwp_lt)
    intro w s hs; refine And.intro (fun hH v hv => ?_) (fun hH => ?_)
    . have hrel := findPosAux_mono H v.1 w.1 hv w.2; have hvp := findPosAux_lt_len H v.1 v.2
      cases entryAt_of_lt_len_m3 hvp with | intro ev hev =>
      have hsv : seqAt H (findPosAux H v.1) = some ev.2.2 := by unfold seqAt; rw [hev]; rfl
      have hphiL : MemL phi ev.2.2.lhs := by
        cases (inferInstance : Decidable (findPosAux H v.1 = findPosAux H w.1)) with
        | isTrue heq =>
          have hcl : isClusterAt H (findPosAux H w.1) = true := Classical.byContradiction fun hnc =>
            relPos_nonrefl_of_not_cluster
              (by cases hb : isClusterAt H (findPosAux H w.1) with | false => rfl | true => exact False.elim (hnc hb))
              (by rw [heq] at hrel; exact hrel)
          have hApp : applyRule H (.histClL (findPosAux H w.1) phi) =
              some [mapSeqAt H (findPosAux H w.1) (addLhs phi)] := by
            simp [applyRule, hcl, hs, hH]
          have hm0 := ((seqSetEqBool_iff.mp (fail_map hs hApp)).1 phi).mpr (List.mem_cons_self ..)
          have hevs : ev.2.2 = s := by rw [heq, hs] at hsv; cases hsv; rfl
          rw [hevs]; exact hm0
        | isFalse hne =>
          have hrelB : relPosBool H (findPosAux H v.1) (findPosAux H w.1) = true := hrel
          have hApp : applyRule H (.histL (findPosAux H v.1) (findPosAux H w.1) phi) =
              some [mapSeqAt H (findPosAux H v.1) (fun q => addLhs phi (addLhs (.hist phi) q))] := by
            simp only [applyRule, bne_iff_ne.mpr hne, hrelB, Bool.and_self, ite_true, hs,
              decide_eq_true hvp, List.contains_iff_mem.mpr hH]
          exact ((seqSetEqBool_iff.mp (fail_map hsv hApp)).1 phi).mpr (List.mem_cons_self ..)
      exact (ih v ev.2.2 hsv).1 hphiL
    . cases exists_cell_offset_of_seqAt hs with | intro cIdx hc =>
      cases hc with | intro offset ho => cases ho with | intro c hc' =>
      exact hist_rhs cIdx offset c s w hc'.1 hc'.2.1 hc'.2.2 hH

/-- Periodic counter-model extraction (Proposition 3.13): every well-formed failure
hypersequent admits a counter-model over `Ord2Frame (oType H)`. -/
theorem prop_3_13_failure_has_ord2_counterModel {H : Hypersequent} (hwf : WellFormed H)
    (hfail : IsFailureHypersequent H) :
    Exists fun M : Model (Ord2Below (oType H)) =>
      Exists fun E : Embedding H M.frame => IsCounterModelOf M H E := by
  let M := failureModel H; let E := failureEmbedding H
  refine Exists.intro M (Exists.intro E (And.intro ?_ ?_))
  . intro i s phi hi hseq ha w hnw
    change ord2Lt w.1 (muOrd H i); rw [findPosAux_lt_muOrd_iff H w.1 i w.2 hi]
    let j := findPosAux H w.1; have hjLt := findPosAux_lt_len H w.1 w.2
    cases entryAt_of_lt_len_m3 hi with | intro ei hei =>
    cases entryAt_of_lt_len_m3 hjLt with | intro ej hej =>
    have hsj : seqAt H j = some ej.2.2 := by unfold seqAt; rw [hej]; rfl
    cases Nat.lt_trichotomy ei.1 ej.1 with
    | inl hlt =>
      have hst : strictRelPosBool H i j = true := by unfold strictRelPosBool; rw [hei, hej]; exact decide_eq_true hlt
      have hjLt' : j < len H := hjLt
      have hApp : applyRule H (.annGBar i j phi) = some [mapSeqAt H j (addLhs phi)] := by
        simp [applyRule, hst, hseq, hjLt', ha]
      cases hfail (.annGBar i j phi) _ hApp with | intro p hp =>
      simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp.1] at hp
      have hphiL := ((seqSetEqBool_iff.mp (seqSetEqBool_of_hyperSetEq_mapSeqAt hsj hp.2)).1 phi).mpr
        (List.mem_cons_self ..)
      exact False.elim (hnw ((failure_truth_lemma hwf hfail phi w ej.2.2 hsj).1 hphiL))
    | inr hr => cases hr with
      | inl heq => cases hcl : ej.2.1 with
        | true =>
          refine Or.inl (sameClusterPos_iff_relPos_symm.mp ?_).1
          unfold SameClusterPos sameClusterPosBool; rw [hej, hei]; simp [heq, hcl]
        | false => exact Or.inr (entryAt_same_noncluster_eq hej hei heq.symm hcl)
      | inr hgt =>
        exact Or.inl (strictRelPos_iff_relPos_not_symm.mp
          (by unfold StrictRelPos strictRelPosBool; rw [hej, hei]; exact decide_eq_true hgt)).1
  . intro i s hi hseq beta hbeta
    change ord2Lt beta.1 (muOrd H i) at hbeta; rw [findPosAux_lt_muOrd_iff H beta.1 i beta.2 hi] at hbeta
    have hex : Exists fun w => ord2Le beta.1 w /\ ord2Lt w (oType H) /\ findPosAux H w = i := by
      cases hbeta with
      | inl hrel =>
        cases findPosAux_witness_above H beta.1 i beta.2 hi hrel with | intro w' hw' =>
        exact Exists.intro w' (And.intro (Or.inl hw'.1) hw'.2)
      | inr heq => exact Exists.intro beta.1 (And.intro (Or.inr rfl) (And.intro beta.2 heq))
    cases hex with | intro w hw =>
    have hsw : seqAt H (findPosAux H w) = some s := by rw [hw.2.2]; exact hseq
    refine Exists.intro (Subtype.mk w hw.2.1) (And.intro ?_ (And.intro ?_ ?_))
    . exact hw.1.elim Or.inl (fun e => Or.inr (Subtype.ext e))
    . change ord2Lt w (muOrd H i); rw [findPosAux_lt_muOrd_iff H w i hw.2.1 hi, hw.2.2]; exact Or.inr rfl
    . intro hsat
      cases hsat (fun phi hp => (failure_truth_lemma hwf hfail phi (Subtype.mk w hw.2.1) s hsw).1 hp) with
      | intro psi hpsi => exact (failure_truth_lemma hwf hfail psi (Subtype.mk w hw.2.1) s hsw).2 hpsi.1 hpsi.2
/-! ## Section 4: Small Branch (Lemma 3.14), Completeness (Thm. 3.15), coNP (Prop. 3.16), and Prop. 4.1 -/
private theorem countP_le_len {alpha : Type} (p : alpha -> Bool) (xs : List alpha) :
    xs.countP p <= xs.length := by
  induction xs with
  | nil => rw [List.countP_nil]; exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.countP_cons, List.length_cons]
    cases hp : p x with
    | false => rw [ite_eq_right Bool.false_ne_true]; exact Nat.le_succ_of_le ih
    | true => rw [ite_eq_left rfl]; exact Nat.succ_le_succ ih
private theorem countP_mono {alpha : Type} {p q : alpha -> Bool} (xs : List alpha)
    (h : forall x, MemL x xs -> p x = true -> q x = true) : xs.countP p <= xs.countP q := by
  induction xs with
  | nil => rw [List.countP_nil, List.countP_nil]; exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.countP_cons, List.countP_cons]
    cases hp : p x with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases hq : q x with
      | false => rw [ite_eq_right Bool.false_ne_true]; exact ih'
      | true => rw [ite_eq_left rfl]; exact Nat.le_succ_of_le ih'
    | true => rw [ite_eq_left rfl, h x (List.mem_cons_self ..) hp, ite_eq_left rfl]; exact Nat.succ_le_succ ih'
private theorem countP_lt_of_witness {alpha : Type} {p q : alpha -> Bool} (xs : List alpha)
    (h : forall x, MemL x xs -> p x = true -> q x = true) {w : alpha}
    (hw : MemL w xs) (hp : p w = false) (hq : q w = true) : xs.countP p < xs.countP q := by
  induction xs with
  | nil => cases hw
  | cons x xs ih =>
    have hsub : forall y, MemL y xs -> p y = true -> q y = true := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.countP_cons, List.countP_cons]
    cases List.mem_cons.mp hw with
    | inl e =>
      subst e; rw [hp, hq, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
      exact Nat.lt_succ_of_le (countP_mono xs hsub)
    | inr hmem =>
      have ih' := ih hsub hmem
      cases hpx : p x with
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases hqx : q x with
        | false => rw [ite_eq_right Bool.false_ne_true]; exact ih'
        | true => rw [ite_eq_left rfl]; exact Nat.lt_succ_of_le (Nat.le_of_lt ih')
      | true => rw [ite_eq_left rfl, h x (List.mem_cons_self ..) hpx, ite_eq_left rfl]; exact Nat.succ_lt_succ ih'
private theorem len_ge_two_of_ne {alpha : Type} {x y : alpha} {xs : List alpha}
    (hx : MemL x xs) (hy : MemL y xs) (hne : Not (x = y)) : 2 <= xs.length := by
  induction xs with
  | nil => cases hx
  | cons a t ih =>
    cases List.mem_cons.mp hx with
    | inl ex =>
      subst ex; cases List.mem_cons.mp hy with
      | inl ey => exact False.elim (hne ey.symm)
      | inr hyt =>
        cases t with | nil => cases hyt | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    | inr hxt =>
      cases List.mem_cons.mp hy with
      | inl ey =>
        subst ey; cases t with
        | nil => cases hxt | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      | inr hyt => exact Nat.le_trans (ih hxt hyt) (Nat.le_succ _)
private theorem ne_glob_self (phi : TenseFormula) : Not (phi = .glob phi) := by
  intro h; have hs := congrArg sizeOf h; simp at hs
private theorem ne_hist_self (phi : TenseFormula) : Not (phi = .hist phi) := by
  intro h; have hs := congrArg sizeOf h; simp at hs
private theorem mem_of_getElem?_m3 {alpha : Type} {xs : List alpha} {i : Nat} {a : alpha}
    (h : xs[i]? = some a) : MemL a xs :=
  List.mem_iff_getElem?.mpr (Exists.intro i h)
private theorem mapSeqAt_of_seqAt_none {H : Hypersequent} {pos : Nat} {f : Sequent -> Sequent}
    (h : seqAt H pos = none) : mapSeqAt H pos f = H := by
  induction H generalizing pos with
  | nil => rfl
  | cons c cs ih =>
    unfold mapSeqAt; dsimp only; cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue hlt =>
      unfold seqAt at h; rw [entryAt_cons_head hlt] at h
      have hn : c.seqs[pos]? = none := by cases hg : c.seqs[pos]? <;> simp [hg] at h |-
      exact False.elim (Nat.not_le_of_lt hlt (List.getElem?_eq_none_iff.mp hn))
    | isFalse hlt =>
      rw [ite_eq_right hlt]
      have ht : seqAt cs (pos - c.seqs.length) = none := by
        have hadd : pos = c.seqs.length + (pos - c.seqs.length) := (Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)).symm
        unfold seqAt at h |-; rw [hadd, entryAt_cons_tail] at h
        cases he : entryAt cs (pos - c.seqs.length) <;> simp [he] at h |-
      rw [ih ht]
private def seqPairs (U : List TenseFormula) (s : Sequent) : Nat :=
  U.countP (fun phi => s.lhs.contains phi) + U.countP (fun phi => s.rhs.contains phi)
private def seqListPairs (U : List TenseFormula) : List Sequent -> Nat
  | [] => 0
  | s :: ss => seqPairs U s + seqListPairs U ss
private def pairs (U : List TenseFormula) : Hypersequent -> Nat
  | [] => 0
  | c :: cs => seqListPairs U c.seqs + pairs U cs
private theorem seqPairs_le (U : List TenseFormula) (s : Sequent) : seqPairs U s <= 2 * U.length := by
  unfold seqPairs; rw [Nat.two_mul]; exact Nat.add_le_add (countP_le_len _ U) (countP_le_len _ U)
private theorem seqListPairs_le (U : List TenseFormula) (ss : List Sequent) :
    seqListPairs U ss <= 2 * U.length * ss.length := by
  induction ss with
  | nil => simp [seqListPairs]
  | cons s ss ih =>
    simp only [seqListPairs, List.length_cons, Nat.mul_succ]; rw [Nat.add_comm (2 * U.length * ss.length)]
    exact Nat.add_le_add (seqPairs_le U s) ih
private theorem pairs_le_bound (U : List TenseFormula) (H : Hypersequent) :
    pairs U H <= 2 * U.length * len H := by
  induction H with
  | nil => simp [pairs, len, flatEntries, flatEntriesAux]
  | cons c cs ih =>
    simp only [pairs]; rw [len_cons_m3, Nat.mul_add]; exact Nat.add_le_add (seqListPairs_le U c.seqs) ih
private theorem pairs_append (U : List TenseFormula) (H1 H2 : Hypersequent) :
    pairs U (H1 ++ H2) = pairs U H1 + pairs U H2 := by
  induction H1 with | nil => simp [pairs] | cons c cs ih => simp only [List.cons_append, pairs, ih, Nat.add_assoc]
private theorem pairs_insertCellAt (U : List TenseFormula) (H : Hypersequent) (k : Nat) (c : Cell) :
    pairs U (insertCellAt H k c) = pairs U H + seqListPairs U c.seqs := by
  unfold insertCellAt; rw [pairs_append, pairs_append]; simp only [pairs, Nat.add_zero]
  have heq : pairs U (H.take k) + pairs U (H.drop k) = pairs U H := by
    rw [<- pairs_append, List.take_append_drop]
  rw [Nat.add_right_comm, heq]
private theorem seqListPairs_append (U : List TenseFormula) (a b : List Sequent) :
    seqListPairs U (a ++ b) = seqListPairs U a + seqListPairs U b := by
  induction a with
  | nil => simp [seqListPairs]
  | cons x xs ih => simp only [List.cons_append, seqListPairs, ih, Nat.add_assoc]
private theorem nat_swap3 (a b c : Nat) : a + b + c = c + b + a := by
  rw [Nat.add_comm a b, Nat.add_right_comm b a c, Nat.add_comm b c]
private theorem pairs_appendClusterAt (U : List TenseFormula) (H : Hypersequent) (k : Nat) (s : Sequent)
    (c : Cell) (hc : H[k]? = some c) (hcl : c.isCluster = true) :
    pairs U (appendClusterAt H k s) = pairs U H + seqPairs U s := by
  induction H generalizing k with
  | nil => simp at hc
  | cons hd tl ih => cases k with
    | zero =>
      simp at hc; subst hc; cases hd with
      | seq _ => simp [Cell.isCluster] at hcl
      | cluster h t =>
        simp only [appendClusterAt, pairs, Cell.seqs, seqListPairs_append, seqListPairs, Nat.add_zero]
        rw [<- Nat.add_assoc (seqPairs U h),
          Nat.add_right_comm (seqPairs U h + seqListPairs U t) (seqPairs U s) (pairs U tl)]
    | succ k' => simp at hc; simp only [appendClusterAt, pairs, ih k' hc, Nat.add_assoc]
private theorem seqListPairs_mapSeqListAt (U : List TenseFormula) (idx : Nat) (f : Sequent -> Sequent)
    (ss : List Sequent) (s : Sequent) (hs : ss[idx]? = some s) :
    seqListPairs U (mapSeqListAt idx f ss) + seqPairs U s = seqListPairs U ss + seqPairs U (f s) := by
  induction ss generalizing idx with
  | nil => simp at hs
  | cons hd tl ih => cases idx with
    | zero =>
      simp at hs; subst hs; simp only [mapSeqListAt, seqListPairs]; exact nat_swap3 _ _ _
    | succ k => simp at hs; simp only [mapSeqListAt, seqListPairs, Nat.add_assoc, ih k hs]
private theorem pairs_mapSeqAt_add (U : List TenseFormula) (H : Hypersequent) (pos : Nat)
    (f : Sequent -> Sequent) (s : Sequent) (hs : seqAt H pos = some s) :
    pairs U (mapSeqAt H pos f) + seqPairs U s = pairs U H + seqPairs U (f s) := by
  induction H generalizing pos with
  | nil => simp [seqAt, entryAt, flatEntries, flatEntriesAux] at hs
  | cons c cs ih =>
    unfold mapSeqAt; dsimp only
    cases (inferInstance : Decidable (pos < c.seqs.length)) with
    | isTrue hp =>
      rw [ite_eq_left hp]
      have hs' : c.seqs[pos]? = some s := by
        unfold seqAt at hs; rw [entryAt_cons_head hp] at hs
        cases hg : c.seqs[pos]? <;> simp [hg] at hs; subst hs; rfl
      cases c with
      | seq sc =>
        simp only [Cell.seqs] at hp hs'; have hp0 : pos = 0 := Nat.lt_one_iff.mp hp; subst hp0
        simp at hs'; subst hs'; simp only [mapCellAt, pairs, Cell.seqs, seqListPairs, Nat.add_zero]
        exact nat_swap3 _ _ _
      | cluster h t =>
        have hm := seqListPairs_mapSeqListAt U pos f (h :: t) s hs'
        cases pos with
        | zero =>
          simp only [mapCellAt, mapSeqListAt, pairs, Cell.seqs] at hm |-
          rw [Nat.add_right_comm _ (pairs U cs) (seqPairs U s), hm,
            Nat.add_right_comm _ (pairs U cs) (seqPairs U (f s))]
        | succ p' =>
          simp only [mapCellAt, mapSeqListAt, pairs, Cell.seqs] at hm |-
          rw [Nat.add_right_comm _ (pairs U cs) (seqPairs U s), hm,
            Nat.add_right_comm _ (pairs U cs) (seqPairs U (f s))]
    | isFalse hp =>
      rw [ite_eq_right hp]; simp only [pairs, Nat.add_assoc, ih (pos - c.seqs.length) (seqAt_cons_tail_seq hp hs)]
private theorem seqPairs_le_of_sub (U : List TenseFormula) {s1 s2 : Sequent}
    (hL : forall x, MemL x s1.lhs -> MemL x s2.lhs)
    (hR : forall x, MemL x s1.rhs -> MemL x s2.rhs) : seqPairs U s1 <= seqPairs U s2 :=
  Nat.add_le_add
    (countP_mono U fun x _ h => List.contains_iff_mem.mpr (hL x (List.contains_iff_mem.mp h)))
    (countP_mono U fun x _ h => List.contains_iff_mem.mpr (hR x (List.contains_iff_mem.mp h)))
private theorem not_memList_of_all_contains_false {xs ys : List TenseFormula}
    (h : xs.all (fun x => ys.contains x) = false) :
    Exists fun w => MemL w xs /\ Not (MemL w ys) := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    cases h with
    | inl hc =>
      exact Exists.intro a (And.intro (List.mem_cons_self ..)
        (fun hm => by rw [List.contains_iff_mem.mpr hm] at hc; cases hc))
    | inr ht =>
      cases ih ht with | intro w hw => exact Exists.intro w (And.intro (List.mem_cons_of_mem _ hw.1) hw.2)
private theorem seqPairs_lt_of_not_seqSetEq {U : List TenseFormula} {s s' : Sequent}
    (hL : forall x, MemL x s.lhs -> MemL x s'.lhs)
    (hR : forall x, MemL x s.rhs -> MemL x s'.rhs)
    (hAnn : s'.ann = s.ann)
    (hInL : forall x, MemL x s'.lhs -> MemL x U)
    (hInR : forall x, MemL x s'.rhs -> MemL x U)
    (hne : seqSetEqBool s s' = false) : seqPairs U s < seqPairs U s' := by
  have cL := countP_mono U fun x _ h => List.contains_iff_mem.mpr (hL x (List.contains_iff_mem.mp h))
  have cR := countP_mono U fun x _ h => List.contains_iff_mem.mpr (hR x (List.contains_iff_mem.mp h))
  unfold seqSetEqBool listSetEq listSubset at hne
  have h12 : s.lhs.all (fun x => s'.lhs.contains x) = true :=
    List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr (hL x hx))
  have h34 : s.rhs.all (fun x => s'.rhs.contains x) = true :=
    List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr (hR x hx))
  have h56 : s.ann.all (fun x => s'.ann.contains x) = true /\
      s'.ann.all (fun x => s.ann.contains x) = true := by
    rw [hAnn]; exact And.intro (List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx))
      (List.all_eq_true.mpr (fun x hx => List.contains_iff_mem.mpr hx))
  rw [h12, h34, h56.1, h56.2] at hne
  simp only [Bool.true_and, Bool.and_true, Bool.and_eq_false_iff] at hne; unfold seqPairs
  cases hne with
  | inl hf =>
    cases not_memList_of_all_contains_false hf with | intro w hw =>
    have hwF : s.lhs.contains w = false := by
      cases hb : s.lhs.contains w with
      | false => rfl | true => exact False.elim (hw.2 (List.contains_iff_mem.mp hb))
    exact Nat.add_lt_add_of_lt_of_le
      (countP_lt_of_witness U (fun x _ h => List.contains_iff_mem.mpr (hL x (List.contains_iff_mem.mp h)))
        (hInL w hw.1) hwF (List.contains_iff_mem.mpr hw.1)) cR
  | inr hf =>
    cases not_memList_of_all_contains_false hf with | intro w hw =>
    have hwF : s.rhs.contains w = false := by
      cases hb : s.rhs.contains w with
      | false => rfl | true => exact False.elim (hw.2 (List.contains_iff_mem.mp hb))
    exact Nat.add_lt_add_of_le_of_lt cL
      (countP_lt_of_witness U (fun x _ h => List.contains_iff_mem.mpr (hR x (List.contains_iff_mem.mp h)))
        (hInR w hw.1) hwF (List.contains_iff_mem.mpr hw.1))
private def hasHistWitnessBool (H : Hypersequent) (phi : TenseFormula) : Bool :=
  H.any fun c => c.seqs.any fun s => s.lhs.contains (.hist phi) && s.rhs.contains phi
private def hasHistWitness (H : Hypersequent) (phi : TenseFormula) : Prop :=
  Exists fun i => Exists fun s => seqAt H i = some s /\ MemL (.hist phi) s.lhs /\ MemL phi s.rhs
private theorem hasHistWitnessBool_iff {H : Hypersequent} {phi : TenseFormula} :
    hasHistWitnessBool H phi = true <-> hasHistWitness H phi := by
  unfold hasHistWitnessBool hasHistWitness
  refine Iff.intro ?_ ?_
  . intro h
    cases List.any_eq_true.mp h with | intro c hc =>
    cases List.any_eq_true.mp hc.2 with | intro s hs =>
    cases List.mem_iff_getElem?.mp hc.1 with | intro cIdx hcIdx =>
    cases List.mem_iff_getElem?.mp hs.1 with | intro off hoff =>
    have hb := Bool.and_eq_true_iff.mp hs.2
    exact Exists.intro (cellStart H cIdx + off) (Exists.intro s
      (And.intro (seqAt_cellStart_add hcIdx hoff)
        (And.intro (List.contains_iff_mem.mp hb.1) (List.contains_iff_mem.mp hb.2))))
  . intro h
    cases h with | intro i hi => cases hi with | intro s hs =>
    cases exists_cell_offset_of_seqAt hs.1 with | intro cIdx h1 => cases h1 with | intro off h2 =>
    cases h2 with | intro c hc =>
    apply List.any_eq_true.mpr; refine Exists.intro c (And.intro (mem_of_getElem?_m3 hc.1) ?_)
    apply List.any_eq_true.mpr; refine Exists.intro s (And.intro (mem_of_getElem?_m3 hc.2.1) ?_)
    exact Bool.and_eq_true_iff.mpr (And.intro (List.contains_iff_mem.mpr hs.2.1) (List.contains_iff_mem.mpr hs.2.2))
private def modalMissingBool (H : Hypersequent) : TenseFormula -> Bool
  | .glob phi => !(hasAnnotationBool H phi)
  | .hist phi => !(hasHistWitnessBool H phi)
  | _ => false
private def remModalCount (U : List TenseFormula) (H : Hypersequent) : Nat :=
  U.countP (modalMissingBool H)
private theorem remModalCount_le_len (U : List TenseFormula) (H : Hypersequent) :
    remModalCount U H <= U.length := countP_le_len _ U
private theorem remModalCount_eq_zero_of_len_le_one (U : List TenseFormula) (hU : SubformulaClosed U)
    (hlen : U.length <= 1) (H : Hypersequent) : remModalCount U H = 0 := by
  unfold remModalCount
  have hz : forall psi, MemL psi U -> modalMissingBool H psi = false := by
    intro psi hpsi; cases psi with
    | var _ | bot | imp _ _ => rfl
    | glob phi =>
      exact False.elim (Nat.not_le_of_lt (len_ge_two_of_ne (hU.2.1 phi hpsi) hpsi (ne_glob_self phi)) hlen)
    | hist phi =>
      exact False.elim (Nat.not_le_of_lt (len_ge_two_of_ne (hU.2.2 phi hpsi) hpsi (ne_hist_self phi)) hlen)
  cases U with
  | nil => rw [List.countP_nil]
  | cons a t =>
    rw [List.countP_cons, hz a (List.mem_cons_self ..), ite_eq_right Bool.false_ne_true]
    cases t with | nil => rw [List.countP_nil] | cons _ _ => simp at hlen
private theorem hasAnnotation_of_seqAt {H : Hypersequent} {pos : Nat} {s : Sequent} {phi : TenseFormula}
    (hs : seqAt H pos = some s) (ha : MemL phi s.ann) : hasAnnotation H phi :=
  Exists.intro pos (Exists.intro s (And.intro hs ha))
private theorem seqAt_insertCellAt_preserves {H : Hypersequent} (k : Nat) (newC : Cell)
    {pos : Nat} {s : Sequent} (hs : seqAt H pos = some s) :
    Exists fun pos' => seqAt (insertCellAt H k newC) pos' = some s := by
  cases exists_cell_offset_of_seqAt hs with | intro cIdx h1 => cases h1 with | intro off h2 =>
  cases h2 with | intro c hc =>
  have hm0 := mem_of_getElem?_m3 hc.1
  rw [<- List.take_append_drop k H] at hm0
  have hmem : MemL c (insertCellAt H k newC) := by
    unfold insertCellAt
    cases List.mem_append.mp hm0 with
    | inl ht => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht)))
    | inr hd => exact List.mem_append.mpr (Or.inr hd)
  cases List.mem_iff_getElem?.mp hmem with | intro c' hc' =>
  exact Exists.intro (cellStart (insertCellAt H k newC) c' + off) (seqAt_cellStart_add hc' hc.2.1)
private theorem seqAt_appendClusterAt_preserves {H : Hypersequent} (k : Nat) (newS : Sequent)
    {pos : Nat} {s : Sequent} (hs : seqAt H pos = some s) :
    Exists fun pos' => seqAt (appendClusterAt H k newS) pos' = some s := by
  cases exists_cell_offset_of_seqAt hs with | intro cIdx h1 => cases h1 with | intro off h2 =>
  cases h2 with | intro c hc =>
  have ex : Exists fun cIdx' : Nat => Exists fun c' : Cell =>
      (appendClusterAt H k newS)[cIdx']? = some c' /\ c'.seqs[off]? = some s := by
    have hc1 := hc.1; have ho1 := hc.2.1; clear hc hs
    induction H generalizing cIdx k with
    | nil => simp at hc1
    | cons hd tl ih => cases cIdx with
      | zero =>
        simp at hc1; subst hc1; cases k with
        | zero => cases hd with
          | seq _ => exact Exists.intro 0 (Exists.intro _ (And.intro rfl ho1))
          | cluster ha' ta' =>
            have hget : (ha' :: (ta' ++ [newS]))[off]? = some s := by
              dsimp only [Cell.seqs] at ho1 |-; cases off with
              | zero => exact ho1
              | succ o =>
                simp at ho1 |-
                rw [List.getElem?_append_left ((List.getElem?_eq_some_iff).mp ho1).1]; exact ho1
            exact Exists.intro 0 (Exists.intro (.cluster ha' (ta' ++ [newS])) (And.intro rfl hget))
        | succ _ => exact Exists.intro 0 (Exists.intro _ (And.intro rfl ho1))
      | succ c' =>
        simp at hc1; cases k with
        | zero => cases hd <;> exact Exists.intro (c' + 1) (Exists.intro c (And.intro hc1 ho1))
        | succ k' => cases ih k' c' hc1 with | intro ci hi => exact Exists.intro (ci + 1) hi
  cases ex with | intro cIdx' h' => cases h' with | intro c' hc' =>
  exact Exists.intro (cellStart (appendClusterAt H k newS) cIdx' + off) (seqAt_cellStart_add hc'.1 hc'.2)
private theorem hasAnnotation_insertCellAt (H : Hypersequent) (k : Nat) (newC : Cell) (phi : TenseFormula)
    (ha : hasAnnotation H phi) : hasAnnotation (insertCellAt H k newC) phi := by
  cases ha with | intro _ h => cases h with | intro s hs =>
  cases seqAt_insertCellAt_preserves k newC hs.1 with | intro pos' hp' =>
  exact hasAnnotation_of_seqAt hp' hs.2
private theorem hasAnnotation_appendClusterAt (H : Hypersequent) (k : Nat) (newS : Sequent) (phi : TenseFormula)
    (ha : hasAnnotation H phi) : hasAnnotation (appendClusterAt H k newS) phi := by
  cases ha with | intro _ h => cases h with | intro s hs =>
  cases seqAt_appendClusterAt_preserves k newS hs.1 with | intro pos' hp' =>
  exact hasAnnotation_of_seqAt hp' hs.2
private theorem hasAnnotation_mapSeqAt {H : Hypersequent} (pos : Nat) (f : Sequent -> Sequent)
    {phi : TenseFormula} (hf : forall q, seqAt H pos = some q -> forall x, MemL x q.ann -> MemL x (f q).ann)
    (ha : hasAnnotation H phi) : hasAnnotation (mapSeqAt H pos f) phi := by
  cases ha with | intro i hi => cases hi with | intro s hs =>
  cases (inferInstance : Decidable (i = pos)) with
  | isTrue e =>
    have hsq : seqAt H pos = some s := by rw [<- e]; exact hs.1
    exact hasAnnotation_of_seqAt
      (by rw [seqAt_mapSeqAt, hs.1]; simp only [Option.map_some, ite_eq_left e]) (hf s hsq phi hs.2)
  | isFalse ne => exact (hasAnnotation_of_seqAt
      (by rw [seqAt_mapSeqAt, hs.1]; simp only [Option.map_some, ite_eq_right ne]) hs.2)
private theorem hasHistWitness_insertCellAt (H : Hypersequent) (k : Nat) (newC : Cell) (phi : TenseFormula)
    (hw : hasHistWitness H phi) : hasHistWitness (insertCellAt H k newC) phi := by
  cases hw with | intro _ h => cases h with | intro s hs =>
  cases seqAt_insertCellAt_preserves k newC hs.1 with | intro pos' hp' =>
  exact Exists.intro pos' (Exists.intro s (And.intro hp' hs.2))
private theorem hasHistWitness_appendClusterAt (H : Hypersequent) (k : Nat) (newS : Sequent) (phi : TenseFormula)
    (hw : hasHistWitness H phi) : hasHistWitness (appendClusterAt H k newS) phi := by
  cases hw with | intro _ h => cases h with | intro s hs =>
  cases seqAt_appendClusterAt_preserves k newS hs.1 with | intro pos' hp' =>
  exact Exists.intro pos' (Exists.intro s (And.intro hp' hs.2))
private theorem len_append (H1 H2 : Hypersequent) : len (H1 ++ H2) = len H1 + len H2 := by
  induction H1 with
  | nil => simp [len, flatEntries, flatEntriesAux]
  | cons c cs ih => simp only [List.cons_append]; rw [len_cons_m3, len_cons_m3, ih, Nat.add_assoc]
private theorem len_insertCellAt (H : Hypersequent) (k : Nat) (c : Cell) :
    len (insertCellAt H k c) = len H + c.seqs.length := by
  unfold insertCellAt; rw [len_append, len_append, len_cons_m3]
  have hnil : len ([] : Hypersequent) = 0 := rfl
  rw [hnil]
  have hlen : len (H.take k) + len (H.drop k) = len H := by rw [<- len_append, List.take_append_drop]
  rw [Nat.add_zero, Nat.add_right_comm, hlen]
private theorem len_appendClusterAt (H : Hypersequent) (k : Nat) (s : Sequent) (c : Cell)
    (hc : H[k]? = some c) (hcl : c.isCluster = true) : len (appendClusterAt H k s) = len H + 1 := by
  induction H generalizing k with
  | nil => simp at hc
  | cons hd tl ih => cases k with
    | zero =>
      simp at hc; subst hc; cases hd with
      | seq _ => simp [Cell.isCluster] at hcl
      | cluster h t =>
        rw [appendClusterAt, len_cons_m3, len_cons_m3]; dsimp only [Cell.seqs]
        simp only [List.length_cons, List.length_append, List.length_nil]; rw [Nat.add_right_comm]
    | succ k' => simp at hc; rw [appendClusterAt, len_cons_m3, len_cons_m3, ih k' hc, Nat.add_assoc]
private inductive RuleStepShape (H p : Hypersequent) : Prop where
  | mapMono (pos : Nat) (f : Sequent -> Sequent) : p = mapSeqAt H pos f ->
      (forall s, seqAt H pos = some s ->
        (forall x, MemL x s.lhs -> MemL x (f s).lhs) /\
        (forall x, MemL x s.rhs -> MemL x (f s).rhs) /\ (f s).ann = s.ann) ->
      RuleStepShape H p
  | globAnn (cIdx off : Nat) (c : Cell) (s : Sequent) (phi : TenseFormula) :
      H[cIdx]? = some c -> c.seqs[off]? = some s -> MemL (.glob phi) s.rhs ->
      Not (hasAnnotation H phi) -> hasAnnotation p phi ->
      len p <= len H + 1 ->
      (forall x, hasAnnotationBool H x = true -> hasAnnotationBool p x = true) ->
      (forall x, hasHistWitnessBool H x = true -> hasHistWitnessBool p x = true) ->
      (forall U, pairs U H <= pairs U p) ->
      RuleStepShape H p
  | histNew (cIdx off : Nat) (c : Cell) (s : Sequent) (phi : TenseFormula) :
      H[cIdx]? = some c -> c.seqs[off]? = some s -> MemL (.hist phi) s.rhs ->
      p = insertCellAt H cIdx (.seq (Sequent.mk [.hist phi] [phi] [])) ->
      RuleStepShape H p
private theorem applyRule_shape {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
    (hApp : applyRule H r = some ps) {p : Hypersequent} (hp : MemL p ps) : RuleStepShape H p := by
  have mkAnn : forall (cI off : Nat) (c : Cell) (s : Sequent) (phi : TenseFormula) (q : Hypersequent),
      H[cI]? = some c -> c.seqs[off]? = some s ->
      MemL (.glob phi) s.rhs -> Not (hasAnnotation H phi) -> hasAnnotation q phi -> len q <= len H + 1 ->
      (forall x, hasAnnotationBool H x = true -> hasAnnotationBool q x = true) ->
      (forall x, hasHistWitnessBool H x = true -> hasHistWitnessBool q x = true) ->
      (forall U, pairs U H <= pairs U q) -> RuleStepShape H q := fun cI off c s phi q hc ho hG hna hq hl ha hb hp' =>
    RuleStepShape.globAnn cI off c s phi hc ho hG hna hq hl ha hb hp'
  have hwMap : forall pos f x,
      (forall q, seqAt H pos = some q -> (forall y, MemL y q.lhs -> MemL y (f q).lhs) /\
        (forall y, MemL y q.rhs -> MemL y (f q).rhs)) ->
      hasHistWitnessBool H x = true -> hasHistWitnessBool (mapSeqAt H pos f) x = true := by
    intro pos f x hf hx; apply hasHistWitnessBool_iff.mpr
    cases hasHistWitnessBool_iff.mp hx with | intro i hi => cases hi with | intro q hq =>
    cases (inferInstance : Decidable (i = pos)) with
    | isTrue e =>
      have hsq : seqAt H pos = some q := by rw [<- e]; exact hq.1
      refine Exists.intro i (Exists.intro (f q) (And.intro ?_
        (And.intro ((hf q hsq).1 _ hq.2.1) ((hf q hsq).2 _ hq.2.2))))
      rw [seqAt_mapSeqAt, hq.1]; simp only [Option.map_some, ite_eq_left e]
    | isFalse ne =>
      refine Exists.intro i (Exists.intro q (And.intro ?_ hq.2))
      rw [seqAt_mapSeqAt, hq.1]; simp only [Option.map_some, ite_eq_right ne]
  cases r with
  | bot _ => cases applyRule_bot_elim hApp with | intro _ h => rw [h.2.2] at hp; cases hp
  | ax _ _ => cases applyRule_ax_elim hApp with | intro _ h => rw [h.2.2.2] at hp; cases hp
  | annG _ _ _ => cases applyRule_annG_elim hApp with
    | intro _ h1 => cases h1 with | intro _ h => rw [h.2.2.2.2] at hp; cases hp
  | annGCl _ _ => cases applyRule_annGCl_elim hApp with | intro _ h => rw [h.2.2.2] at hp; cases hp
  | impL i _ _ =>
    cases applyRule_impL_elim hApp with | intro _ h =>
    rw [h.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    cases hp with
    | inl e => exact RuleStepShape.mapMono i _ e (fun _ _ => And.intro (fun _ hm => hm)
        (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
    | inr e => exact RuleStepShape.mapMono i _ e (fun _ _ => And.intro (fun _ hm => List.mem_cons_of_mem _ hm)
        (And.intro (fun _ hm => hm) rfl))
  | impR i _ _ =>
    cases applyRule_impR_elim hApp with | intro _ h =>
    rw [h.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact RuleStepShape.mapMono i _ hp (fun _ _ => And.intro (fun _ hm => List.mem_cons_of_mem _ hm)
      (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
  | globL _ j _ =>
    cases applyRule_globL_elim hApp with | intro _ h =>
    rw [h.2.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact RuleStepShape.mapMono j _ hp (fun _ _ => And.intro
      (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (And.intro (fun _ hm => hm) rfl))
  | globClL i _ =>
    cases applyRule_globClL_elim hApp with | intro _ h =>
    rw [h.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact RuleStepShape.mapMono i _ hp (fun _ _ => And.intro (fun _ hm => List.mem_cons_of_mem _ hm)
      (And.intro (fun _ hm => hm) rfl))
  | histL i _ _ =>
    cases applyRule_histL_elim hApp with | intro _ h =>
    rw [h.2.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact RuleStepShape.mapMono i _ hp (fun _ _ => And.intro
      (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) (And.intro (fun _ hm => hm) rfl))
  | histClL i _ =>
    cases applyRule_histClL_elim hApp with | intro _ h =>
    rw [h.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact RuleStepShape.mapMono i _ hp (fun _ _ => And.intro (fun _ hm => List.mem_cons_of_mem _ hm)
      (And.intro (fun _ hm => hm) rfl))
  | annGBar _ j _ =>
    cases applyRule_annGBar_elim hApp with | intro _ h =>
    rw [h.2.2.2] at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact RuleStepShape.mapMono j _ hp (fun _ _ => And.intro (fun _ hm => List.mem_cons_of_mem _ hm)
      (And.intro (fun _ hm => hm) rfl))
  | globR cI off phi =>
    cases globR_some_elim hApp with | intro cg hc => cases hc with | intro sg hsg =>
    rw [hsg.2.2.2.2] at hp; unfold globRPremises at hp; dsimp only at hp
    let newS := Sequent.mk [] [phi] [phi]
    have hbase : forall q, MemL q (if cg.isCluster then
          [insertCellAt H (cI + 1) (.seq newS), insertCellAt H (cI + 1) (.cluster newS []),
           appendClusterAt H cI newS]
        else [insertCellAt H (cI + 1) (.seq newS), insertCellAt H (cI + 1) (.cluster newS [])]) ->
        RuleStepShape H q := by
      intro q hq; have hhc : cI + 1 <= H.length := ((List.getElem?_eq_some_iff).mp hsg.1).1
      have hins : forall cell : Cell, cell.seqs = [newS] ->
          RuleStepShape H (insertCellAt H (cI + 1) cell) := fun cell hsq =>
        mkAnn cI off cg sg phi _ hsg.1 hsg.2.1 hsg.2.2.1 hsg.2.2.2.1
          (hasAnnotation_of_seqAt (pos := cellStart H (cI + 1)) (by
            rw [(seqAt_insertCellAt hhc hsq) (cellStart H (cI + 1)),
              ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]) (List.mem_cons_self ..))
          (by rw [len_insertCellAt, hsq]; exact Nat.le_refl _)
          (fun x hx => hasAnnotationBool_iff.mpr (hasAnnotation_insertCellAt H _ _ x (hasAnnotationBool_iff.mp hx)))
          (fun x hx => hasHistWitnessBool_iff.mpr (hasHistWitness_insertCellAt H _ _ x (hasHistWitnessBool_iff.mp hx)))
          (fun U => by rw [pairs_insertCellAt]; exact Nat.le_add_right _ _)
      have hsg1 := hsg.1; cases cg with
      | seq _ =>
        simp only [Cell.isCluster, Bool.false_eq_true, ite_false, MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        cases hq with | inl e => subst e; exact hins _ rfl | inr e => subst e; exact hins _ rfl
      | cluster h0 t0 =>
        simp only [Cell.isCluster, ite_true, MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        . exact hins _ rfl
        . exact hins _ rfl
        . exact mkAnn cI off (.cluster h0 t0) sg phi _ hsg1 hsg.2.1 hsg.2.2.1 hsg.2.2.2.1
            (hasAnnotation_of_seqAt (pos := cellStart H (cI + 1)) (by
              rw [seqAt_appendClusterAt newS hsg1 (cellStart H (cI + 1)),
                ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]) (List.mem_cons_self ..))
            (by rw [len_appendClusterAt H cI newS (.cluster h0 t0) hsg1 rfl]; exact Nat.le_refl _)
            (fun x hx => hasAnnotationBool_iff.mpr
              (hasAnnotation_appendClusterAt H _ _ x (hasAnnotationBool_iff.mp hx)))
            (fun x hx => hasHistWitnessBool_iff.mpr
              (hasHistWitness_appendClusterAt H _ _ x (hasHistWitnessBool_iff.mp hx)))
            (fun U => by
              rw [pairs_appendClusterAt U H cI _ (.cluster h0 t0) hsg1 rfl]; exact Nat.le_add_right _ _)
    cases hN : H[cI + 1]? with
    | none => rw [hN] at hp; exact hbase p hp
    | some cn =>
      rw [hN] at hp; dsimp only at hp; cases List.mem_append.mp hp with
      | inl hb => exact hbase p hb
      | inr ht => cases hcn : cn.isCluster with
        | true =>
          rw [hcn, ite_eq_left rfl] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          exact RuleStepShape.mapMono _ _ ht (fun _ _ => And.intro (fun _ hm => hm)
            (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
        | false =>
          rw [hcn, ite_eq_right Bool.false_ne_true] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          cases ht with
          | inl e => exact RuleStepShape.mapMono _ _ e (fun _ _ => And.intro (fun _ hm => hm)
              (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
          | inr e =>
            have hSeqP : Exists fun q0 => seqAt H (cellStart H (cI + 1)) = some q0 := by
              cases cn with
              | seq s0 =>
                have hs := seqAt_cellStart_add hN (c := .seq s0) (offset := 0) rfl
                rw [Nat.add_zero] at hs; exact Exists.intro s0 hs
              | cluster h0 _ =>
                have hs := seqAt_cellStart_add hN (c := .cluster h0 _) (offset := 0) rfl
                rw [Nat.add_zero] at hs; exact Exists.intro h0 hs
            cases hSeqP with | intro q0 hq0 =>
            refine mkAnn cI off cg sg phi p hsg.1 hsg.2.1 hsg.2.2.1 hsg.2.2.2.1 ?_ ?_ ?_ ?_ ?_
            . refine hasAnnotation_of_seqAt (pos := cellStart H (cI + 1))
                (s := addAnn phi (addRhs phi q0)) ?_ (List.mem_cons_self ..)
              rw [e, seqAt_mapSeqAt, hq0]; simp only [Option.map_some, ite_true]
            . rw [e, len_mapSeqAt]; exact Nat.le_succ _
            . intro x hx; apply hasAnnotationBool_iff.mpr; rw [e]
              exact hasAnnotation_mapSeqAt _ _
                (fun _ _ _ hm => List.mem_cons_of_mem _ hm) (hasAnnotationBool_iff.mp hx)
            . intro x hx; rw [e]
              exact hwMap _ _ x (fun _ _ => And.intro (fun _ hm => hm) (fun _ hm => List.mem_cons_of_mem _ hm)) hx
            . intro U; rw [e]
              cases hsq : seqAt H (cellStart H (cI + 1)) with
              | none => rw [hsq] at hq0; cases hq0
              | some q =>
                have hadd := pairs_mapSeqAt_add U H (cellStart H (cI + 1)) (fun r => addAnn phi (addRhs phi r)) q hsq
                have hle := Nat.add_le_add_left (seqPairs_le_of_sub U (s1 := q)
                  (s2 := addAnn phi (addRhs phi q)) (fun _ hm => hm)
                  (fun _ hm => List.mem_cons_of_mem _ hm)) (pairs U H)
                rw [<- hadd] at hle; exact Nat.le_of_add_le_add_right hle
  | histR cI off phi =>
    cases histR_some_elim hApp with | intro cg hc => cases hc with | intro sg hsg =>
    rw [hsg.2.2.2] at hp; unfold histRPremises at hp
    have hb1 : p = insertCellAt H cI (.seq (Sequent.mk [.hist phi] [phi] [])) -> RuleStepShape H p := fun e =>
      RuleStepShape.histNew cI off cg sg phi hsg.1 hsg.2.1 hsg.2.2.1 e
    cases cI with
    | zero => dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; exact hb1 hp
    | succ k => dsimp only at hp; cases hk : H[k]? with
      | none =>
        rw [hk] at hp; dsimp only at hp; simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
        exact hb1 hp
      | some cp =>
        rw [hk] at hp; dsimp only at hp; cases hcp : cp.isCluster with
        | true =>
          rw [hcp, ite_eq_left rfl] at hp
          simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          cases hp with
          | inl e => exact hb1 e
          | inr e => exact RuleStepShape.mapMono _ _ e (fun _ _ => And.intro (fun _ hm => hm)
              (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
        | false =>
          rw [hcp, ite_eq_right Bool.false_ne_true] at hp
          simp only [List.cons_append, List.nil_append, MemL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with e | e | e
          . exact hb1 e
          . exact RuleStepShape.mapMono _ _ e (fun _ _ => And.intro (fun _ hm => hm)
              (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
          . exact RuleStepShape.mapMono _ _ e (fun _ _ => And.intro (fun _ hm => List.mem_cons_of_mem _ hm)
              (And.intro (fun _ hm => List.mem_cons_of_mem _ hm) rfl))
private theorem mapSeqAt_pairs_le (U : List TenseFormula) (H : Hypersequent) (pos : Nat) (f : Sequent -> Sequent)
    (hf : forall s, seqAt H pos = some s ->
      (forall x, MemL x s.lhs -> MemL x (f s).lhs) /\ (forall x, MemL x s.rhs -> MemL x (f s).rhs)) :
    pairs U H <= pairs U (mapSeqAt H pos f) := by
  cases hseq : seqAt H pos with
  | none => rw [mapSeqAt_of_seqAt_none hseq]; exact Nat.le_refl _
  | some s =>
    have hadd := pairs_mapSeqAt_add U H pos f s hseq
    have hle := Nat.add_le_add_left (seqPairs_le_of_sub U (hf s hseq).1 (hf s hseq).2) (pairs U H)
    rw [<- hadd] at hle; exact Nat.le_of_add_le_add_right hle
private theorem shape_preserves_hasAnnBool {H p : Hypersequent} (hs : RuleStepShape H p) (x : TenseFormula) :
    hasAnnotationBool H x = true -> hasAnnotationBool p x = true := by
  intro hx; cases hs with
  | mapMono pos f heq hf =>
    subst heq; apply hasAnnotationBool_iff.mpr
    exact hasAnnotation_mapSeqAt pos f (fun q hq y hy => by rw [(hf q hq).2.2]; exact hy) (hasAnnotationBool_iff.mp hx)
  | globAnn _ _ _ _ _ _ _ _ _ _ _ hAnn _ _ => exact hAnn x hx
  | histNew _ _ _ _ _ _ _ _ heq =>
    subst heq; exact hasAnnotationBool_iff.mpr (hasAnnotation_insertCellAt H _ _ x (hasAnnotationBool_iff.mp hx))
private theorem shape_preserves_hasHistWitnessBool {H p : Hypersequent} (hs : RuleStepShape H p)
    (x : TenseFormula) : hasHistWitnessBool H x = true -> hasHistWitnessBool p x = true := by
  intro hx; cases hs with
  | mapMono pos f heq hf =>
    subst heq; apply hasHistWitnessBool_iff.mpr
    cases hasHistWitnessBool_iff.mp hx with | intro i hi => cases hi with | intro q hq =>
    cases (inferInstance : Decidable (i = pos)) with
    | isTrue e =>
      have hsq : seqAt H pos = some q := by rw [<- e]; exact hq.1
      refine Exists.intro i (Exists.intro (f q) (And.intro ?_
        (And.intro ((hf q hsq).1 _ hq.2.1) ((hf q hsq).2.1 _ hq.2.2))))
      rw [seqAt_mapSeqAt, hq.1]; simp only [Option.map_some, ite_eq_left e]
    | isFalse ne =>
      refine Exists.intro i (Exists.intro q (And.intro ?_ hq.2))
      rw [seqAt_mapSeqAt, hq.1]; simp only [Option.map_some, ite_eq_right ne]
  | globAnn _ _ _ _ _ _ _ _ _ _ _ _ hWit _ => exact hWit x hx
  | histNew _ _ _ _ _ _ _ _ heq =>
    subst heq; exact hasHistWitnessBool_iff.mpr (hasHistWitness_insertCellAt H _ _ x (hasHistWitnessBool_iff.mp hx))
private theorem shape_remModalCount_le {U : List TenseFormula} {H p : Hypersequent} (hs : RuleStepShape H p) :
    remModalCount U p <= remModalCount U H := by
  refine countP_mono U fun psi _ h => ?_
  cases psi with
  | var _ | bot | imp _ _ => cases h
  | glob x =>
    simp only [modalMissingBool, Bool.not_eq_true'] at h |-
    cases ha : hasAnnotationBool H x with
    | false => rfl | true => rw [shape_preserves_hasAnnBool hs x ha] at h; cases h
  | hist x =>
    simp only [modalMissingBool, Bool.not_eq_true'] at h |-
    cases hw : hasHistWitnessBool H x with
    | false => rfl | true => rw [shape_preserves_hasHistWitnessBool hs x hw] at h; cases h
private theorem shape_pairs_le (U : List TenseFormula) {H p : Hypersequent} (hs : RuleStepShape H p) :
    pairs U H <= pairs U p := by
  cases hs with
  | mapMono pos f heq hf =>
    subst heq; exact mapSeqAt_pairs_le U H pos f (fun s hs => And.intro (hf s hs).1 (hf s hs).2.1)
  | globAnn _ _ _ _ _ _ _ _ _ _ _ _ _ hp => exact hp U
  | histNew _ _ _ _ _ _ _ _ heq => subst heq; rw [pairs_insertCellAt]; exact Nat.le_add_right _ _
private theorem hasZeroPremiseRule_of_hasAxRule {H : Hypersequent} (h : hasAxRule H = true) :
    hasZeroPremiseRule H = true := by
  unfold hasAxRule at h; unfold hasZeroPremiseRule
  cases List.any_eq_true.mp h with | intro r hr =>
  apply List.any_eq_true.mpr; refine Exists.intro r (And.intro hr.1 ?_); cases r <;> simp at hr; exact hr.2
private theorem hasAxRule_of_seqAt {H : Hypersequent} {pos : Nat} {s : Sequent} {phi : TenseFormula}
    (hs : seqAt H pos = some s) (hL : MemL phi s.lhs) (hR : MemL phi s.rhs) : hasAxRule H = true := by
  unfold hasAxRule; apply List.any_eq_true.mpr; refine Exists.intro (.ax pos phi) (And.intro ?_ ?_)
  . simp only [zeroCandidateRules, List.mem_flatMap, List.mem_range]
    refine Exists.intro pos (And.intro (seqAt_lt_len hs) ?_); rw [hs]
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap]
    exact Or.inl (Or.inr (Exists.intro phi (And.intro hL rfl)))
  . simp only [applyRule, hs, List.contains_iff_mem.mpr hL, List.contains_iff_mem.mpr hR, Bool.and_self, ite_true]; rfl
private theorem immHist_of_histR_branch1 {H : Hypersequent} {cIdx : Nat}
    {phi : TenseFormula} (hcLt : cIdx <= H.length) (hw : hasHistWitnessBool H phi = true) :
    let p := insertCellAt H cIdx (.seq (Sequent.mk [.hist phi] [phi] []))
    hasZeroPremiseRule p = true \/
      Exists fun rh => MemL rh (histCandidateRules p) /\ isImmHistStepBool p rh = true := by
  intro p; let newS := Sequent.mk [.hist phi] [phi] []
  let posNew := cellStart H cIdx
  have hpNew : seqAt p posNew = some newS := by
    rw [(seqAt_insertCellAt (newCell := .seq newS) hcLt rfl) posNew, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  have heNew : entryAt p posNew = some (cIdx, false, newS) := by
    rw [(entryAt_insertCellAt (newCell := .seq newS) hcLt rfl) posNew,
      ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; rfl
  cases hasHistWitnessBool_iff.mp hw with | intro posW hW => cases hW with | intro sW hsW =>
  have heW0 : Exists fun eW => entryAt H posW = some eW /\ eW.2.2 = sW := by
    have hseq := hsW.1; unfold seqAt at hseq
    cases he : entryAt H posW with | none => rw [he] at hseq; cases hseq | some eW =>
    rw [he] at hseq; simp only [Option.map_some] at hseq; cases hseq; exact Exists.intro eW (And.intro rfl rfl)
  cases heW0 with | intro eW heW =>
  have hmk : forall (i j : Nat) (si sj : Sequent), i != j -> relPosBool p i j = true ->
      seqAt p i = some si -> seqAt p j = some sj ->
      MemL (.hist phi) sj.lhs -> MemL phi si.rhs ->
      (Not (MemL phi si.lhs) -> Exists fun rh => MemL rh (histCandidateRules p) /\ isImmHistStepBool p rh = true) ->
      hasZeroPremiseRule p = true \/
        Exists fun rh => MemL rh (histCandidateRules p) /\ isImmHistStepBool p rh = true := by
    intro i j si sj hne hrel hsi hsj hjL hiR hmk2
    cases hSL : si.lhs.contains phi with
    | true => exact Or.inl (hasZeroPremiseRule_of_hasAxRule (hasAxRule_of_seqAt hsi (List.contains_iff_mem.mp hSL) hiR))
    | false => exact Or.inr (hmk2 (fun hm => by rw [List.contains_iff_mem.mpr hm] at hSL; cases hSL))
  have hImm : forall (i j : Nat) (si sj : Sequent), Not (i = j) -> relPosBool p i j = true ->
      seqAt p i = some si -> seqAt p j = some sj ->
      MemL (.hist phi) sj.lhs -> MemL phi si.rhs -> Not (MemL phi si.lhs) ->
      Exists fun rh => MemL rh (histCandidateRules p) /\ isImmHistStepBool p rh = true := by
    intro i j si sj hne hrel hsi hsj hjL hiR hno
    refine Exists.intro (.histL i j phi) (And.intro ?_ ?_)
    . simp only [histCandidateRules, List.mem_flatMap, List.mem_range]
      refine Exists.intro j (And.intro (seqAt_lt_len hsj) ?_); rw [hsj]; dsimp only
      simp only [List.mem_flatMap]; refine Exists.intro (.hist phi) (And.intro hjL ?_)
      simp only [List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr (Exists.intro i (And.intro (seqAt_lt_len hsi) rfl))
    . have hApp : applyRule p (.histL i j phi) =
          some [mapSeqAt p i (fun q => addLhs phi (addLhs (.hist phi) q))] := by
        simp only [applyRule, bne_iff_ne.mpr hne, hrel, hsj, decide_eq_true (seqAt_lt_len hsi),
          List.contains_iff_mem.mpr hjL, Bool.and_self, ite_true]
      unfold isImmHistStepBool; rw [hApp]; apply Bool.and_eq_true_iff.mpr; refine And.intro ?_ ?_
      . cases hEq : hyperSetEqBool p (mapSeqAt p i (fun q => addLhs phi (addLhs (.hist phi) q))) with
        | false => rfl
        | true =>
          have hseq := seqSetEqBool_of_hyperSetEq_mapSeqAt hsi hEq
          have hm := ((seqSetEqBool_iff.mp hseq).1 phi).mpr (List.mem_cons_self ..)
          exact False.elim (hno hm)
      . have hps' : seqAt (mapSeqAt p i (fun q => addLhs phi (addLhs (.hist phi) q))) i =
            some (addLhs phi (addLhs (.hist phi) si)) := by
          rw [seqAt_mapSeqAt, hsi]; simp only [Option.map_some, ite_true]
        exact hasAxRule_of_seqAt hps' (List.mem_cons_self ..) hiR
  cases (inferInstance : Decidable (posW < posNew)) with
  | isTrue hlt =>
    have hcLtW : eW.1 < cIdx := (entryAt_lt_cellStart_iff_m3 heW.1).mp hlt
    have heWp : entryAt p posW = some eW := by
      rw [(entryAt_insertCellAt (newCell := .seq newS) hcLt rfl) posW, ite_eq_left hlt, heW.1]
    have hpWp : seqAt p posW = some sW := by unfold seqAt; rw [heWp]; simp only [Option.map_some, heW.2]
    have hrel : relPosBool p posW posNew = true := by
      unfold relPosBool; rw [heWp, heNew]; simp [hcLtW]
    exact hmk posW posNew sW newS (bne_iff_ne.mpr (Nat.ne_of_lt hlt)) hrel hpWp hpNew
      (List.mem_cons_self ..) hsW.2.2
      (hImm posW posNew sW newS (Nat.ne_of_lt hlt) hrel hpWp hpNew (List.mem_cons_self ..) hsW.2.2)
  | isFalse hge =>
    have hleC : cIdx <= eW.1 := Nat.le_of_not_lt (fun hlt => hge ((entryAt_lt_cellStart_iff_m3 heW.1).mpr hlt))
    let posW' := posW + 1
    have hgt : posNew < posW' := Nat.lt_succ_of_le (Nat.le_of_not_lt hge)
    have hne : Not (posNew = posW') := Nat.ne_of_lt hgt
    have heWp : entryAt p posW' = some (eW.1 + 1, eW.2.1, eW.2.2) := by
      rw [(entryAt_insertCellAt (newCell := .seq newS) hcLt rfl) posW',
        ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hgt)), ite_eq_right (Nat.ne_of_gt hgt)]
      simp only [posW', Nat.add_sub_cancel, heW.1, Option.map_some]
    have hpWp : seqAt p posW' = some sW := by unfold seqAt; rw [heWp]; simp only [Option.map_some, heW.2]
    have hrel : relPosBool p posNew posW' = true := by
      unfold relPosBool; rw [heNew, heWp]; simp [Nat.lt_succ_of_le hleC]
    exact hmk posNew posW' newS sW (bne_iff_ne.mpr hne) hrel hpNew hpWp
      hsW.2.1 (List.mem_cons_self ..) (hImm posNew posW' newS sW hne hrel hpNew hpWp hsW.2.1 (List.mem_cons_self ..))
private structure BranchState where
  H : Hypersequent
  extraBit : Bool
  pAnn : Bool

/-- Upper bound `2 * (subformulaCount H0 + len H0 + 1) * subformulaCount H0` on search-branch
length (Baelde-Lick-Schmitz 2018, Lemma 3.14). -/
def branchBound (H0 : Hypersequent) : Nat :=
  2 * (subformulaCount H0 + len H0 + 1) * subformulaCount H0
private def BranchInv (H0 : Hypersequent) (st : BranchState) : Prop :=
  WellFormed st.H /\ AllFormulasIn (subformulasH H0) st.H /\
    if st.extraBit then
      len st.H + remModalCount (subformulasH H0) st.H <= len H0 + subformulaCount H0
    else
      (hasZeroPremiseRule st.H = true \/
        Exists fun rh => MemL rh (histCandidateRules st.H) /\ isImmHistStepBool st.H rh = true) /\
      (st.pAnn = false -> hasZeroPremiseRule st.H = true)
private def potential (H0 : Hypersequent) (st : BranchState) : Nat :=
  let N := subformulaCount H0
  let U := subformulasH H0
  (2 * N * (N + len H0) - pairs U st.H) + remModalCount U st.H +
    (if N <= 1 then 0 else if st.extraBit then 2 else if st.pAnn then 1 else 0)
private theorem potential_le_bound (H0 : Hypersequent) (st : BranchState) :
    potential H0 st <= branchBound H0 := by
  unfold potential branchBound; dsimp only
  let N := subformulaCount H0; let U := subformulasH H0
  cases (inferInstance : Decidable (N <= 1)) with
  | isTrue h1 =>
    rw [ite_eq_left h1, remModalCount_eq_zero_of_len_le_one U (subformulaClosed_subformulasH H0) h1 st.H,
      Nat.add_zero, Nat.add_zero]
    have hmul : 2 * N * (N + len H0) <= 2 * (N + len H0 + 1) * N := by
      rw [Nat.mul_assoc 2 N _, Nat.mul_comm N (N + len H0), <- Nat.mul_assoc 2 _ N]
      exact Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 (Nat.le_succ _))
    exact Nat.le_trans (Nat.sub_le _ _) hmul
  | isFalse h1 =>
    rw [ite_eq_right h1]; have h2 : 2 <= N := Nat.lt_of_not_le h1
    have hbon : (if st.extraBit then 2 else if st.pAnn then 1 else 0) <= 2 := by
      cases st.extraBit <;> (try cases st.pAnn) <;> decide
    have hsum : remModalCount U st.H + (if st.extraBit then 2 else if st.pAnn then 1 else 0) <= 2 * N := by
      rw [Nat.two_mul]; exact Nat.add_le_add (remModalCount_le_len U st.H) (Nat.le_trans hbon h2)
    have htot := Nat.add_le_add (Nat.sub_le (2 * N * (N + len H0)) (pairs U st.H)) hsum
    rw [<- Nat.add_assoc] at htot
    have hmul : 2 * N * (N + len H0) + 2 * N = 2 * (N + len H0 + 1) * N := by
      rw [Nat.mul_assoc 2 N (N + len H0), Nat.mul_comm N (N + len H0), <- Nat.mul_assoc 2 (N + len H0) N,
        <- Nat.add_mul (2 * (N + len H0)) 2 N, <- Nat.mul_succ 2 (N + len H0)]
    rw [hmul] at htot; exact htot
private theorem len_ge_two_of_hist_in_U {U : List TenseFormula} (hU : SubformulaClosed U) {phi : TenseFormula}
    (hm : MemL (.hist phi) U) : 2 <= U.length :=
  len_ge_two_of_ne (hU.2.2 phi hm) hm (ne_hist_self phi)
private theorem histCandidate_mem_U {U : List TenseFormula} {H : Hypersequent} (hIn : AllFormulasIn U H)
    {r : RuleId} (hr : MemL r (histCandidateRules H)) : Exists fun phi => MemL (.hist phi) U := by
  simp only [histCandidateRules, MemL, List.mem_flatMap, List.mem_range] at hr
  cases hr with | intro idx h1 => cases hseq : seqAt H idx with
  | none => rw [hseq] at h1; cases h1.2
  | some s =>
    rw [hseq] at h1; have h12 := h1.2; simp only [List.mem_flatMap] at h12
    cases h12 with | intro f hf => cases f with
    | hist phi => exact Exists.intro phi ((hIn idx s hseq).1 (.hist phi) hf.1)
    | var _ | bot | imp _ _ | glob _ => cases hf.2
private theorem branchStep_decreases {H0 : Hypersequent} {st : BranchState} (hInv : BranchInv H0 st)
    {r : RuleId} {ps : List Hypersequent} (hCh : chooseRule st.H = some (r, ps))
    {p : Hypersequent} (hp : MemL p ps) :
    Exists fun st' : BranchState => st'.H = p /\ BranchInv H0 st' /\ potential H0 st' < potential H0 st := by
  have hspec := chooseRule_some_spec hCh; have hApp := hspec.1; have hNR := hspec.2.1 p hp
  have hwf' := applyRule_preserves_wellFormed hInv.1 hApp p hp; have hU := subformulaClosed_subformulasH H0
  have hIn' := applyRule_preserves_allFormulasIn hU hInv.2.1 hApp p hp
  have hpsNe : Not (ps = []) := fun hnil => by rw [hnil] at hp; cases hp
  have hNo0 : hasZeroPremiseRule st.H = false := by
    cases h0 : hasZeroPremiseRule st.H with | false => rfl | true => exact False.elim (hpsNe (hspec.2.2 h0))
  have hShape := applyRule_shape hApp hp
  have hPairsLe := shape_pairs_le (subformulasH H0) hShape
  have hRemLe := shape_remModalCount_le (U := subformulasH H0) hShape
  cases hex : st.extraBit with
  | false =>
    have hInvF := hInv.2.2; rw [hex] at hInvF
    have hEx : Exists fun rh => MemL rh (histCandidateRules st.H) /\ isImmHistStepBool st.H rh = true := by
      cases hInvF.1 with | inl h0 => rw [h0] at hNo0; cases hNo0 | inr h => exact h
    have hpAnnT : st.pAnn = true := by
      cases hpa : st.pAnn with | true => rfl | false => rw [hInvF.2 hpa] at hNo0; cases hNo0
    have himm := chooseRule_immHist_spec hCh hpsNe hEx
    have h2N : Not (subformulaCount H0 <= 1) := by
      cases histCandidate_mem_U hInv.2.1 himm.1 with | intro phi hphi =>
      exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.le_refl 2) (len_ge_two_of_hist_in_U hU hphi))
    have hAx : hasZeroPremiseRule p = true := by
      have hi := himm.2; unfold isImmHistStepBool at hi; rw [hApp] at hi
      cases ps with
      | nil => cases hi
      | cons _ qt => cases qt with
        | cons _ _ => cases hi
        | nil =>
          simp only [MemL, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          simp only [Bool.and_eq_true] at hi; exact hasZeroPremiseRule_of_hasAxRule hi.2
    refine Exists.intro (BranchState.mk p false false) (And.intro rfl (And.intro ?_ ?_))
    . exact And.intro hwf' (And.intro hIn' (And.intro (Or.inl hAx) (fun _ => hAx)))
    . unfold potential; dsimp only; rw [hex, hpAnnT, ite_eq_right h2N, ite_eq_right h2N]
      exact Nat.add_lt_add_of_le_of_lt
        (Nat.add_le_add (Nat.sub_le_sub_left hPairsLe _) hRemLe) (Nat.lt_succ_self 0)
  | true =>
    have hInvT := hInv.2.2; rw [hex] at hInvT; simp only [ite_true] at hInvT
    have hModalStep : forall w, MemL w (subformulasH H0) -> modalMissingBool st.H w = true ->
        modalMissingBool p w = false -> len p <= len st.H + 1 ->
        Exists fun st' : BranchState => st'.H = p /\ BranchInv H0 st' /\ potential H0 st' < potential H0 st := by
      intro w hwU hwT hwF hlen1
      have hRemLt : remModalCount (subformulasH H0) p < remModalCount (subformulasH H0) st.H := by
        refine countP_lt_of_witness (subformulasH H0) (fun x _ hx => ?_) hwU hwF hwT
        cases x with
        | var _ | bot | imp _ _ => cases hx
        | glob phi =>
          simp only [modalMissingBool, Bool.not_eq_true'] at hx |-
          cases ha : hasAnnotationBool st.H phi with
          | false => rfl | true => rw [shape_preserves_hasAnnBool hShape phi ha] at hx; cases hx
        | hist phi =>
          simp only [modalMissingBool, Bool.not_eq_true'] at hx |-
          cases hw : hasHistWitnessBool st.H phi with
          | false => rfl | true => rw [shape_preserves_hasHistWitnessBool hShape phi hw] at hx; cases hx
      refine Exists.intro (BranchState.mk p true false) (And.intro rfl (And.intro ?_ ?_))
      . refine And.intro hwf' (And.intro hIn' ?_); dsimp only
        have hsum : (len p + remModalCount (subformulasH H0) p) + 1 <=
            (len st.H + remModalCount (subformulasH H0) st.H) + 1 := by
          rw [Nat.add_assoc (len p), Nat.add_right_comm (len st.H) _ 1]; exact Nat.add_le_add hlen1 hRemLt
        exact Nat.le_trans (Nat.le_of_succ_le_succ hsum) hInvT
      . unfold potential; dsimp only; rw [hex]
        exact Nat.add_lt_add_of_lt_of_le
          (Nat.add_lt_add_of_le_of_lt (Nat.sub_le_sub_left hPairsLe _) hRemLt) (Nat.le_refl _)
    cases hShape with
    | mapMono pos f heq hf =>
      have hlenEq : len p = len st.H := by rw [heq, len_mapSeqAt]
      have hlenB : len p <= len H0 + subformulaCount H0 := by
        rw [hlenEq]; exact Nat.le_trans (Nat.le_add_right _ _) hInvT
      have hposSome : Exists fun s => seqAt st.H pos = some s := by
        cases hseq : seqAt st.H pos with
        | some s => exact Exists.intro s rfl
        | none => rw [mapSeqAt_of_seqAt_none hseq] at heq; subst heq; exact False.elim (hNR (hyperSetEq_refl st.H))
      cases hposSome with | intro s hs =>
      have hns : seqSetEqBool s (f s) = false := by
        cases hsqb : seqSetEqBool s (f s) with
        | false => rfl
        | true => exact False.elim (hNR (by rw [heq]; exact hyperSetEq_mapSeqAt_of_seqSetEq hs hsqb))
      have hs' : seqAt p pos = some (f s) := by
        rw [heq, seqAt_mapSeqAt, hs]; simp only [Option.map_some, ite_true]
      have hltPairs : pairs (subformulasH H0) st.H < pairs (subformulasH H0) p := by
        have hltS := seqPairs_lt_of_not_seqSetEq (hf s hs).1 (hf s hs).2.1 (hf s hs).2.2
          (hIn' pos (f s) hs').1 (hIn' pos (f s) hs').2.1 hns
        have hadd := pairs_mapSeqAt_add (subformulasH H0) st.H pos f s hs
        rw [<- heq] at hadd; have hlt2 := Nat.add_lt_add_left hltS (pairs (subformulasH H0) st.H)
        rw [<- hadd] at hlt2; exact Nat.lt_of_add_lt_add_right hlt2
      have hPBound : pairs (subformulasH H0) p <=
          2 * subformulaCount H0 * (subformulaCount H0 + len H0) :=
        Nat.le_trans (pairs_le_bound (subformulasH H0) p) (Nat.mul_le_mul_left _ (by rw [Nat.add_comm]; exact hlenB))
      refine Exists.intro (BranchState.mk p true false) (And.intro rfl (And.intro ?_ ?_))
      . exact And.intro hwf' (And.intro hIn'
          (by dsimp only; rw [hlenEq]; exact Nat.le_trans (Nat.add_le_add_left hRemLe _) hInvT))
      . unfold potential; dsimp only; rw [hex]
        exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
          (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hltPairs hPBound) hltPairs) hRemLe) (Nat.le_refl _)
    | globAnn cI off c s phi hc ho hG hna haP hlen1 _ _ _ =>
      have hGU := (hInv.2.1 (cellStart st.H cI + off) s (seqAt_cellStart_add hc ho)).2.1 (.glob phi) hG
      have hhaF : hasAnnotationBool st.H phi = false := by
        cases hb : hasAnnotationBool st.H phi with
        | false => rfl | true => exact False.elim (hna (hasAnnotationBool_iff.mp hb))
      exact hModalStep (.glob phi) hGU (by simp only [modalMissingBool, hhaF]; rfl)
        (by simp only [modalMissingBool, hasAnnotationBool_iff.mpr haP]; rfl) hlen1
    | histNew cI off c s phi hc ho hH heq =>
      have hHU := (hInv.2.1 (cellStart st.H cI + off) s (seqAt_cellStart_add hc ho)).2.1 (.hist phi) hH
      have hcLt : cI <= st.H.length := Nat.le_of_lt ((List.getElem?_eq_some_iff).mp hc).1
      cases hWit : hasHistWitnessBool st.H phi with
      | false =>
        have hwP : hasHistWitnessBool p phi = true := by
          apply hasHistWitnessBool_iff.mpr
          have hseqN : seqAt p (cellStart st.H cI) = some (Sequent.mk [.hist phi] [phi] []) := by
            rw [heq, (seqAt_insertCellAt (newCell := .seq _) hcLt rfl) (cellStart st.H cI),
              ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
          exact Exists.intro (cellStart st.H cI) (Exists.intro (Sequent.mk [.hist phi] [phi] [])
            (And.intro hseqN (And.intro (List.mem_cons_self ..) (List.mem_cons_self ..))))
        exact hModalStep (.hist phi) hHU (by simp only [modalMissingBool, hWit]; rfl)
          (by simp only [modalMissingBool, hwP]; rfl)
          (by rw [heq, len_insertCellAt]; exact Nat.le_refl _)
      | true =>
        have h2N : Not (subformulaCount H0 <= 1) :=
          Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.le_refl 2) (len_ge_two_of_hist_in_U hU hHU))
        refine Exists.intro (BranchState.mk p false true) (And.intro rfl (And.intro ?_ ?_))
        . refine And.intro hwf' (And.intro hIn' (And.intro ?_ (fun h => by cases h)))
          rw [heq]; exact immHist_of_histR_branch1 hcLt hWit
        . unfold potential; dsimp only; rw [hex, ite_eq_right h2N, ite_eq_right h2N]
          exact (Nat.add_lt_add_of_le_of_lt
            (Nat.add_le_add (Nat.sub_le_sub_left hPairsLe _) hRemLe) (Nat.lt_succ_self 1))

/-- A finite search branch generated by `chooseRule`. -/
inductive SearchBranch : Hypersequent -> List Hypersequent -> Prop where
  | done (H : Hypersequent) : SearchBranch H []
  | step (H : Hypersequent) (r : RuleId) (ps : List Hypersequent) (p : Hypersequent)
      (rest : List Hypersequent) :
      chooseRule H = some (r, ps) -> MemL p ps -> SearchBranch p rest -> SearchBranch H (p :: rest)
private theorem searchBranch_len_le {H0 : Hypersequent} {st : BranchState} (hInv : BranchInv H0 st)
    {fuel : Nat} (hf : potential H0 st <= fuel) {br : List Hypersequent} (hbr : SearchBranch st.H br) :
    br.length <= fuel := by
  induction br generalizing st fuel with
  | nil => exact Nat.zero_le _
  | cons p rest ih =>
    cases hbr with | step _ r ps _ _ hCh hp hrest =>
    cases branchStep_decreases hInv hCh hp with | intro st' hst' =>
    have hlt := Nat.lt_of_lt_of_le hst'.2.2 hf
    have hf' : 1 <= fuel := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hInv' : BranchInv H0 st' := hst'.2.1
    have hrest' : SearchBranch st'.H rest := by rw [hst'.1]; exact hrest
    simp only [List.length_cons]
    exact Nat.le_trans (Nat.succ_le_succ (ih hInv' (Nat.le_pred_of_lt hlt) hrest'))
      (Nat.succ_pred_eq_of_pos hf' |> Nat.le_of_eq)

/-- Small-branch property (Baelde-Lick-Schmitz 2018, Lemma 3.14): every `chooseRule` search branch
starting from a well-formed hypersequent `H0` has length at most `branchBound H0`. -/
theorem lemma_3_14_small_branch {H0 : Hypersequent} (hwf : WellFormed H0)
    {br : List Hypersequent} (hbr : SearchBranch H0 br) : br.length <= branchBound H0 := by
  let st0 : BranchState := BranchState.mk H0 true false
  have hInv : BranchInv H0 st0 :=
    And.intro hwf (And.intro (self_allFormulasIn_subformulasH H0)
      (by dsimp only [st0]; exact Nat.add_le_add_left (remModalCount_le_len (subformulasH H0) H0) _))
  exact searchBranch_len_le hInv (potential_le_bound H0 st0) hbr
private theorem completeness_leaf {H : Hypersequent} (hwf : WellFormed H)
    (hCh : chooseRule H = none) (hv : Valid H) : Derivable none H := by
  cases prop_3_13_failure_has_ord2_counterModel hwf (chooseRule_none_isFailure hCh) with
  | intro M h1 => cases h1 with | intro E hcm =>
  exact False.elim ((not_valid_iff_hasCounterModel H).mpr
    (Exists.intro _ (Exists.intro M (Exists.intro E hcm))) hv)
private theorem completeness_aux {H0 : Hypersequent} {fuel : Nat} :
    forall st : BranchState, BranchInv H0 st -> potential H0 st <= fuel -> Valid st.H -> Derivable none st.H := by
  induction fuel with
  | zero =>
    intro st hInv h0 hv; cases hCh : chooseRule st.H with
    | none => exact completeness_leaf hInv.1 hCh hv
    | some rp => cases rp with | mk r ps => cases ps with
      | nil => exact Derivable.step r (chooseRule_some_spec hCh).1 (fun _ hm => by cases hm)
      | cons p _ =>
        cases branchStep_decreases hInv hCh (List.mem_cons_self ..) with | intro st' hst' =>
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hst'.2.2 h0))
  | succ k ih =>
    intro st hInv hk hv; cases hCh : chooseRule st.H with
    | none => exact completeness_leaf hInv.1 hCh hv
    | some rp =>
      cases rp with | mk r ps =>
      have hspec := chooseRule_some_spec hCh
      refine Derivable.step r hspec.1 (fun p hp => ?_)
      cases branchStep_decreases hInv hCh hp with | intro st' hst' =>
      have hv' : Valid p := applyRule_valid_premises hv hspec.1 p hp
      rw [<- hst'.1] at hv' |-; exact ih st' hst'.2.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hst'.2.2 hk)) hv'

/-- Completeness of `HK_t L_l.3` (Baelde-Lick-Schmitz 2018, Theorem 3.15): every valid
well-formed hypersequent is derivable without a history bound. -/
theorem theorem_3_15_completeness {H : Hypersequent} (hwf : WellFormed H) (hv : Valid H) :
    Derivable none H := by
  let st0 : BranchState := BranchState.mk H true false
  have hInv : BranchInv H st0 :=
    And.intro hwf (And.intro (self_allFormulasIn_subformulasH H)
      (by dsimp only [st0]; exact Nat.add_le_add_left (remModalCount_le_len (subformulasH H) H) _))
  exact completeness_aux st0 hInv (potential_le_bound H st0) hv
private theorem wellFormed_singleton (phi : TenseFormula) :
    WellFormed [Cell.seq (Sequent.mk [] [phi] [])] where
  nonempty := by intro h; cases h
  ann_in_rhs := fun i _ hs _ hmem => by
    cases i with
    | zero => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs; subst hs; cases hmem
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs; cases hs
  unique_pos := fun i1 _ _ _ _ hs1 _ ha1 _ => by
    cases i1 with
    | zero => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs1; subst hs1; cases ha1
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs1; cases hs1
  nodup_ann := fun i _ hs => by
    cases i with
    | zero => simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hs; subst hs; exact trivial
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs; cases hs

/-- Single-formula completeness of `HK_t L_l.3` (Theorem 3.15): any formula valid on all
well-ordered Kripke frames is derivable as `|- phi`. -/
theorem theorem_3_15_formula_completeness {phi : TenseFormula} (hv : FormulaValid phi) :
    Derivable none [Cell.seq (Sequent.mk [] [phi] [])] :=
  theorem_3_15_completeness (wellFormed_singleton phi) ((formulaValid_iff_valid_singleton phi).mp hv)

/-- Fuel-bounded checker verifying a `Fin 5` premise-index path reaches a failure leaf. -/
def verifyRefutationBranchAux : Nat -> Hypersequent -> List (Fin 5) -> Bool
  | 0, H, [] => (chooseRule H).isNone
  | 0, _, _ :: _ => false
  | _ + 1, H, [] => (chooseRule H).isNone
  | fuel + 1, H, idx :: rest =>
    match chooseRule H with
    | none => false
    | some (_, ps) => match ps[idx.1]? with | none => false | some p => verifyRefutationBranchAux fuel p rest

/-- Computable `coNP` refutation-branch certificate verifier for `H` (Proposition 3.16). -/
def verifyRefutationBranch (H : Hypersequent) (witness : List (Fin 5)) : Bool :=
  verifyRefutationBranchAux (branchBound H) H witness
private theorem verify_leaf_sound {H : Hypersequent} (hwf : WellFormed H)
    (hver : (chooseRule H).isNone = true) : Not (Valid H) := by
  intro hv; cases hCh : chooseRule H with
  | some _ => rw [hCh] at hver; cases hver
  | none =>
    cases prop_3_13_failure_has_ord2_counterModel hwf (chooseRule_none_isFailure hCh) with
    | intro M h1 => cases h1 with | intro E hcm =>
    exact (not_valid_iff_hasCounterModel H).mpr (Exists.intro _ (Exists.intro M (Exists.intro E hcm))) hv
private theorem verifyRefutationBranchAux_sound :
    forall fuel H witness, WellFormed H -> verifyRefutationBranchAux fuel H witness = true -> Not (Valid H) := by
  intro fuel; induction fuel with
  | zero =>
    intro H witness hwf hver hv; cases witness with
    | cons _ _ => simp [verifyRefutationBranchAux] at hver
    | nil => exact verify_leaf_sound hwf hver hv
  | succ k ih =>
    intro H witness hwf hver hv; cases witness with
    | nil => exact verify_leaf_sound hwf hver hv
    | cons idx rest =>
      simp only [verifyRefutationBranchAux] at hver
      cases hCh : chooseRule H with
      | none => rw [hCh] at hver; cases hver
      | some rp =>
        rw [hCh] at hver; dsimp only at hver
        cases hpGet : rp.2[idx.1]? with
        | none => rw [hpGet] at hver; cases hver
        | some p =>
          rw [hpGet] at hver; have hApp := (chooseRule_some_spec hCh).1
          have hpMem : MemL p rp.2 := mem_of_getElem?_m3 hpGet
          exact ih p rest (applyRule_preserves_wellFormed hwf hApp p hpMem) hver
            (applyRule_valid_premises hv hApp p hpMem)

/-- Soundness of `verifyRefutationBranch` (Proposition 3.16): an accepted branch witnesses invalidity. -/
theorem verifyRefutationBranch_sound {H : Hypersequent} {witness : List (Fin 5)} (hwf : WellFormed H)
    (hver : verifyRefutationBranch H witness = true) : Not (Valid H) :=
  verifyRefutationBranchAux_sound (branchBound H) H witness hwf hver
private theorem not_valid_premise_of_not_valid {H : Hypersequent} (hwf : WellFormed H)
    {r : RuleId} {ps : List Hypersequent} (hApp : applyRule H r = some ps) (hnv : Not (Valid H)) :
    Exists fun p => MemL p ps /\ Not (Valid p) := by
  cases (not_valid_iff_hasCounterModel H).mp hnv with | intro alpha h1 =>
  cases h1 with | intro M h2 => cases h2 with | intro E hcm =>
  cases applyRule_sound hwf hApp hcm with | intro p hp => cases hp.2 with | intro Ep hEp =>
  exact Exists.intro p (And.intro hp.1 (fun hv =>
    (not_valid_iff_hasCounterModel p).mpr (Exists.intro alpha (Exists.intro M (Exists.intro Ep hEp))) hv))
private theorem mem_getElem_fin5 {ps : List Hypersequent} (hlen : ps.length <= 5) {p : Hypersequent}
    (hp : MemL p ps) : Exists fun idx : Fin 5 => ps[idx.1]? = some p := by
  cases List.mem_iff_getElem?.mp hp with | intro k hk =>
  exact Exists.intro (Fin.mk k (Nat.lt_of_lt_of_le ((List.getElem?_eq_some_iff).mp hk).1 hlen)) hk
private theorem extraBit_true_of_choose_none {H0 : Hypersequent} {st : BranchState}
    (hInv : BranchInv H0 st) (hCh : chooseRule st.H = none) : st.extraBit = true := by
  cases hex : st.extraBit with
  | true => rfl
  | false =>
    have hInvF := hInv.2.2; rw [hex] at hInvF
    cases hInvF.1 with
    | inl h0r =>
      unfold hasZeroPremiseRule at h0r; cases List.any_eq_true.mp h0r with | intro rz hrz =>
      cases ha : applyRule st.H rz with
      | none => rw [ha] at hrz; cases hrz.2
      | some psz =>
        have hnil := zeroCandidateRule_premises_nil hrz.1 ha; subst hnil
        have hnr : applyNonRedundant st.H rz = some (rz, []) := by simp [applyNonRedundant, ha, isNonRedundantBool]
        have hch' : chooseRule st.H = none := hCh; unfold chooseRule at hch'
        cases hz0 : (zeroCandidateRules st.H).findSome? (applyNonRedundant st.H) with
        | some _ => rw [hz0] at hch'; cases hch'
        | none => rw [findSome?_eq_none_iff.mp hz0 rz hrz.1] at hnr; cases hnr
    | inr hImm =>
      cases hImm with | intro rh hrh =>
      have hi := hrh.2; unfold isImmHistStepBool at hi
      cases ha : applyRule st.H rh with
      | none => rw [ha] at hi; cases hi
      | some psz =>
        rw [ha] at hi; cases psz with | nil => cases hi | cons p0 qt => cases qt with
        | cons _ _ => cases hi
        | nil =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
          have hnr : applyNonRedundant st.H rh = some (rh, [p0]) := by
            simp [applyNonRedundant, ha, isNonRedundantBool, hi.1]
          have hch' : chooseRule st.H = none := hCh; unfold chooseRule at hch'
          cases hz0 : (zeroCandidateRules st.H).findSome? (applyNonRedundant st.H) with
          | some _ => rw [hz0] at hch'; cases hch'
          | none =>
            rw [hz0] at hch'; cases hz1 : (histCandidateRules st.H).findSome? (fun r =>
                if isImmHistStepBool st.H r then applyNonRedundant st.H r else none) with
            | some _ => rw [hz1] at hch'; cases hch'
            | none =>
              have hfn := findSome?_eq_none_iff.mp hz1 rh hrh.1
              rw [hrh.2, ite_eq_left rfl, hnr] at hfn; cases hfn
private theorem verify_and_failure_aux {H0 : Hypersequent} :
    forall fuel st, BranchInv H0 st -> potential H0 st <= fuel -> Not (Valid st.H) ->
      Exists fun witness : List (Fin 5) =>
        witness.length <= fuel /\ verifyRefutationBranchAux fuel st.H witness = true /\
        Exists fun Hf => WellFormed Hf /\ IsFailureHypersequent Hf /\
          len Hf <= len H0 + subformulaCount H0 /\
          (forall {alpha : Type} {M : Model alpha} {E : Embedding Hf M.frame},
            IsCounterModelOf M Hf E -> Exists fun E0 : Embedding st.H M.frame => IsCounterModelOf M st.H E0) := by
  intro fuel; induction fuel with
  | zero =>
    intro st hInv h0 hnv; cases hCh : chooseRule st.H with
    | some rp =>
      cases not_valid_premise_of_not_valid hInv.1 (chooseRule_some_spec hCh).1 hnv with | intro p hp =>
      cases branchStep_decreases hInv hCh hp.1 with | intro st' hst' =>
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hst'.2.2 h0))
    | none =>
      have hInvT := hInv.2.2; rw [extraBit_true_of_choose_none hInv hCh] at hInvT
      exact Exists.intro [] (And.intro (Nat.zero_le 0) (And.intro (by simp [verifyRefutationBranchAux, hCh])
        (Exists.intro st.H (And.intro hInv.1 (And.intro (chooseRule_none_isFailure hCh)
          (And.intro (Nat.le_trans (Nat.le_add_right _ _) hInvT) (fun {_ _ E} hcm => Exists.intro E hcm)))))))
  | succ k ih =>
    intro st hInv hk hnv; cases hCh : chooseRule st.H with
    | none =>
      have hInvT := hInv.2.2; rw [extraBit_true_of_choose_none hInv hCh] at hInvT
      exact Exists.intro [] (And.intro (Nat.zero_le _) (And.intro (by simp [verifyRefutationBranchAux, hCh])
        (Exists.intro st.H (And.intro hInv.1 (And.intro (chooseRule_none_isFailure hCh)
          (And.intro (Nat.le_trans (Nat.le_add_right _ _) hInvT) (fun {_ _ E} hcm => Exists.intro E hcm)))))))
    | some rp =>
      have hApp := (chooseRule_some_spec hCh).1
      cases not_valid_premise_of_not_valid hInv.1 hApp hnv with | intro p hp =>
      cases mem_getElem_fin5 (applyRule_premises_len_le_five hApp) hp.1 with | intro idx hidx =>
      cases branchStep_decreases hInv hCh hp.1 with | intro st' hst' =>
      have hnv' : Not (Valid st'.H) := by rw [hst'.1]; exact hp.2
      cases ih st' hst'.2.1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hst'.2.2 hk)) hnv' with | intro rest hrest =>
      refine Exists.intro (idx :: rest) (And.intro (Nat.succ_le_succ hrest.1) (And.intro ?_ ?_))
      . simp only [verifyRefutationBranchAux, hCh]; rw [hidx, <- hst'.1]; exact hrest.2.1
      . cases hrest.2.2 with | intro Hf hHf =>
        refine Exists.intro Hf (And.intro hHf.1 (And.intro hHf.2.1 (And.intro hHf.2.2.1 ?_)))
        intro alpha M E hcm
        cases hHf.2.2.2 hcm with | intro Ep hEp =>
        have hEp' : Exists fun Ep' : Embedding p M.frame => IsCounterModelOf M p Ep' := by
          cases hst'.1; exact Exists.intro Ep hEp
        cases hEp' with | intro Ep' hEp'' => exact applyRule_invertible hApp hp.1 hEp''

/-- Completeness of `verifyRefutationBranch` (Proposition 3.16): any invalid well-formed
hypersequent has a validatable refutation branch of length at most `branchBound H`. -/
theorem verifyRefutationBranch_complete {H : Hypersequent} (hwf : WellFormed H) (hnv : Not (Valid H)) :
    Exists fun witness : List (Fin 5) =>
      witness.length <= branchBound H /\ verifyRefutationBranch H witness = true := by
  let st0 : BranchState := BranchState.mk H true false
  have hInv : BranchInv H st0 :=
    And.intro hwf (And.intro (self_allFormulasIn_subformulasH H)
      (by dsimp only [st0]; exact Nat.add_le_add_left (remModalCount_le_len (subformulasH H) H) _))
  cases verify_and_failure_aux (branchBound H) st0 hInv (potential_le_bound H st0) hnv with | intro w hw =>
  exact Exists.intro w (And.intro hw.1 hw.2.1)

/-- `coNP` characterization of hypersequent non-validity (Proposition 3.16). -/
theorem prop_3_16_conp_iff {H : Hypersequent} (hwf : WellFormed H) :
    Not (Valid H) <-> Exists fun witness : List (Fin 5) =>
      witness.length <= branchBound H /\ verifyRefutationBranch H witness = true :=
  Iff.intro (verifyRefutationBranch_complete hwf)
    (fun hw => by cases hw with | intro _ h => exact verifyRefutationBranch_sound hwf h.2)

/-- `coNP` characterization of single-formula non-validity (Proposition 3.16). -/
theorem prop_3_16_formula_conp_iff (phi : TenseFormula) :
    Not (FormulaValid phi) <-> Exists fun witness : List (Fin 5) =>
      witness.length <= branchBound [Cell.seq (Sequent.mk [] [phi] [])] /\
      verifyRefutationBranch [Cell.seq (Sequent.mk [] [phi] [])] witness = true :=
  (not_congr (formulaValid_iff_valid_singleton phi)).trans (prop_3_16_conp_iff (wellFormed_singleton phi))
private theorem oType_le_len (H : Hypersequent) : ord2Le (oType H) (len H, 0) := by
  induction H with
  | nil => exact Or.inr rfl
  | cons c cs ih => cases c with
    | seq s =>
      rw [oType_seq_cons, len_seq_cons]
      cases ho : oType cs with | mk ak am =>
      rw [ho] at ih; cases ak with
      | zero => simp only [unshiftSeqOrd]; exact Or.inl (Or.inl (Nat.zero_lt_succ _))
      | succ a' =>
        simp only [unshiftSeqOrd]
        have hle : a' + 1 <= len cs := by
          cases ih with
          | inl hl => cases hl with | inl hlt => exact Nat.le_of_lt hlt | inr he => exact Nat.le_of_eq he.1
          | inr hr => exact Nat.le_of_eq (Prod.mk.inj hr).1
        exact Or.inl (Or.inl (Nat.lt_succ_of_le hle))
    | cluster h t =>
      rw [oType_cluster_cons, len_cons_m3]; dsimp only [Cell.seqs]
      cases h0 : oType cs with | mk ak am =>
      rw [h0] at ih; cases ih with
      | inl hl => cases hl with
        | inl hlt =>
          exact Or.inl (Or.inl (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt)
            (Nat.lt_add_of_pos_left (Nat.zero_lt_succ t.length))))
        | inr he => exact False.elim (Nat.not_lt_zero _ he.2)
      | inr hr =>
        have hak := (Prod.mk.inj hr).1; have ham := (Prod.mk.inj hr).2
        rw [hak, ham]; cases t with
        | nil => simp only [List.length_singleton]; rw [Nat.add_comm 1 (len cs)]; exact Or.inr rfl
        | cons _ _ =>
          simp only [List.length_cons]
          exact Or.inl (Or.inl (by
            rw [Nat.add_comm _ (len cs)]; exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (len cs)))

/-- Small-model property for hypersequents (Baelde-Lick-Schmitz 2018, Proposition 4.1):
any invalid well-formed hypersequent `H0` has a counter-model of order type `< omega * (|H0| + len H0 + 1)`. -/
theorem prop_4_1_small_model_property {H0 : Hypersequent} (hwf : WellFormed H0) (hnv : Not (Valid H0)) :
    Exists fun bound : Ord2 => ord2Lt bound (subformulaCount H0 + len H0 + 1, 0) /\
      Exists fun M : Model (Ord2Below bound) => Exists fun E : Embedding H0 M.frame =>
        IsCounterModelOf M H0 E := by
  let st0 : BranchState := BranchState.mk H0 true false
  have hInv : BranchInv H0 st0 :=
    And.intro hwf (And.intro (self_allFormulasIn_subformulasH H0)
      (by dsimp only [st0]; exact Nat.add_le_add_left (remModalCount_le_len (subformulasH H0) H0) _))
  cases verify_and_failure_aux (branchBound H0) st0 hInv (potential_le_bound H0 st0) hnv with | intro _ hw =>
  cases hw.2.2 with | intro Hf hHf =>
  cases prop_3_13_failure_has_ord2_counterModel hHf.1 hHf.2.1 with | intro M hM => cases hM with | intro Ef hcmf =>
  cases hHf.2.2.2 hcmf with | intro E0 hcm0 =>
  have hLt : ord2Lt (oType Hf) (subformulaCount H0 + len H0 + 1, 0) := by
    have h1 := oType_le_len Hf
    have h2 : ord2Lt (len Hf, 0) (subformulaCount H0 + len H0 + 1, 0) :=
      Or.inl (Nat.lt_succ_of_le (by rw [Nat.add_comm (subformulaCount H0) _]; exact hHf.2.2.1))
    exact h1.elim (fun hl => ord2Lt_trans hl h2) (fun hr => by rw [hr]; exact h2)
  exact Exists.intro (oType Hf) (And.intro hLt (Exists.intro M (Exists.intro E0 hcm0)))

/-- Single-formula small-model property (Proposition 4.1): any invalid formula `phi` has a
counter-model of order type `< omega * (subformulaSize phi + 2)`. -/
theorem prop_4_1_formula_small_model {phi : TenseFormula} (hnv : Not (FormulaValid phi)) :
    Exists fun bound : Ord2 => ord2Lt bound (subformulaSize phi + 2, 0) /\
      Exists fun M : Model (Ord2Below bound) => Exists fun w : Ord2Below bound => Not (eval M w phi) := by
  let H0 : Hypersequent := [Cell.seq (Sequent.mk [] [phi] [])]
  have hnvH : Not (Valid H0) := fun hv => hnv ((formulaValid_iff_valid_singleton phi).mpr hv)
  cases prop_4_1_small_model_property (wellFormed_singleton phi) hnvH with | intro bound hb =>
  cases hb.2 with | intro M hM => cases hM with | intro E hcm =>
  have hSub : subformulaCount H0 <= subformulaSize phi := by
    refine noDup_length_le_of_subset (noDup_subformulasH H0) fun x hx => ?_
    unfold subformulasH hyperFormulas at hx; rw [mem_dedupList] at hx
    simp only [H0, seqFormulas, List.flatMap_cons, List.flatMap_nil, Cell.seqs, List.map_nil,
      List.append_nil, List.nil_append] at hx
    unfold subformulas; rw [mem_dedupList]; exact hx
  have hlen0 : len H0 = 1 := by simp [H0, len, flatEntries, flatEntriesAux, Cell.seqs]
  have hltB : ord2Lt bound (subformulaSize phi + 2, 0) := by
    have hle : ord2Le (subformulaCount H0 + len H0 + 1, 0) (subformulaSize phi + 2, 0) := by
      rw [hlen0]; cases Nat.eq_or_lt_of_le (Nat.add_le_add_right hSub 2) with
      | inl e => exact Or.inr (congrArg (fun n => (n, 0)) e) | inr l => exact Or.inl (Or.inl l)
    exact hle.elim (ord2Lt_trans hb.1) (fun hr => by rw [<- hr]; exact hb.1)
  cases E.nonempty 0 (by rw [hlen0]; exact Nat.zero_lt_succ 0) with | intro beta hbeta =>
  cases hcm.2 0 (Sequent.mk [] [phi] []) (by rw [hlen0]; exact Nat.zero_lt_succ 0)
      (by simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs]) beta hbeta with | intro gamma hg =>
  refine Exists.intro bound (And.intro hltB (Exists.intro M (Exists.intro gamma ?_)))
  have hsat : satSequent M gamma (Sequent.mk [] [phi] []) -> False := hg.2.2
  intro hev; exact hsat (fun _ => Exists.intro phi (And.intro (List.mem_cons_self ..) hev))
end PNP.BaeldeLS18
