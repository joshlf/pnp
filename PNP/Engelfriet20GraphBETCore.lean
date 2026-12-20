/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20MainBETCore

/-!
# Closure Properties and Graph/String BET Theorems (`Engelfriet20GraphBETCore`)

Self-contained zero-Mathlib, zero-black-box formalization of Sections 2.5, 2.6, and 6 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Sections 2.5-2.6 (`S`-Automaton Characterization and Trio/Reset Closures):**
   - Lemma 2.5 (`lem2_5_srecognizable_iff`) via `sAutToNFA`, union closure (`srecognizable_union`),
     intersection with regular languages (`srecognizable_inter_reg`), homomorphism/inverse
     homomorphism under `HasIdentity` (`srecognizable_hom`, `srecognizable_invHom`), and Lemma 2.6
     concatenation and Kleene star closures under `HasReset` (`lem2_6_reset_concat`,
     `lem2_6_reset_star`).
2. **Section 6 (`MSOL(S, A)` BET Theorems and Boolean Algebra):**
   - Formula translations `regToMSOS` (`lem6_1_reg_to_msos`) and `msosToReg` (`lem6_2_msos_to_reg`),
     graph BET (`thm6_3_graph_bet`), string BET (`thm6_4_string_bet`, `thm6_4_iso_storage_bet`),
     and Boolean algebra closure (`cor6_5_boolean_algebra`).
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v

/-! ## Section 1: Lemma 2.5 and Closure Properties of `S-REC` (Sections 2.5-2.6) -/

/-- `DecidableEq` instance for dependent pairs `(a : alpha) x beta a`. -/
instance instDecEqSigma {alpha : Type} {beta : alpha -> Type}
    [DecidableEq alpha] [forall a, DecidableEq (beta a)] :
    DecidableEq (_root_.Sigma beta) := by
  intro p1 p2
  cases p1 with | mk a1 b1 => cases p2 with | mk a2 b2 =>
    by_cases ha : a1 = a2
    . subst ha
      by_cases hb : b1 = b2
      . subst hb; exact isTrue rfl
      . exact isFalse (fun h => hb (eq_of_heq (_root_.Sigma.mk.inj h).2))
    . exact isFalse (fun h => ha (_root_.Sigma.mk.inj h).1)

private theorem muE_nil {A : Type} : muE ([] : List (Option A)) = [] := rfl
private theorem muE_cons_none {A : Type} (xs : List (Option A)) : muE (none :: xs) = muE xs := rfl
private theorem muE_cons_some {A : Type} (a : A) (xs : List (Option A)) :
    muE (some a :: xs) = a :: muE xs := rfl

private theorem muE_append {A : Type} (xs ys : List (Option A)) :
    muE (xs ++ ys) = muE xs ++ muE ys := by
  induction xs with
  | nil => rfl
  | cons x _ ih => cases x with
    | none => rw [List.cons_append, muE_cons_none, muE_cons_none, ih]
    | some a => rw [List.cons_append, muE_cons_some, muE_cons_some, ih, List.cons_append]

private theorem list_drop_succ {alpha : Type} :
    forall (xs : List alpha) (k : Nat) (hk : k < xs.length),
      xs.drop k = xs[k]'hk :: xs.drop (k + 1)
  | [], _, hk => nomatch hk
  | _ :: _, 0, _ => rfl
  | _ :: rest, k + 1, hk => list_drop_succ rest k (Nat.lt_of_succ_lt_succ hk)

/-- Convert an `SAutomaton Theta A Q` into a `FinNFA (Prod (Option A) Theta) Q` (Lemma 2.5). -/
def sAutToNFA {Theta A Q : Type} (aut : SAutomaton Theta A Q) :
    FinNFA (Prod (Option A) Theta) Q where
  init := aut.init; accept := aut.accept; trans q p q' := aut.trans q p.1 p.2 q'

/-- Convert a `FinNFA (Prod (Option A) Theta) Q` back into an `SAutomaton Theta A Q` (Lemma 2.5). -/
def nfaToSAut {Theta A Q : Type} (nfa : FinNFA (Prod (Option A) Theta) Q) :
    SAutomaton Theta A Q where
  init := nfa.init; accept := nfa.accept; trans q a t q' := nfa.trans q (a, t) q'

private theorem sAutSteps_iff_nfaPath_beh {Cfg : Type u} {Theta A Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) :
    forall (trace : List (Prod (Option A) Theta)) (q0 qF : Q) (c0 : Cfg),
      (exists cF : Cfg, SAutSteps S aut q0 c0 trace qF cF) <->
        NFAPath (sAutToNFA aut) q0 trace qF /\ BehaviourChain S c0 (trace.map Prod.snd)
  | [], q0, qF, c0 => by
      simp only [SAutSteps, NFAPath, List.map_nil, BehaviourChain, and_true]; constructor
      . intro h; cases h with | intro _ h0 => exact h0.1
      . intro hq; exact Exists.intro c0 (And.intro hq rfl)
  | (a, t) :: rest, q0, qF, c0 => by
      simp only [SAutSteps, NFAPath, List.map_cons, BehaviourChain, sAutToNFA]; constructor
      . intro h; cases h with | intro cF h0 => cases h0 with | intro qMid h1 =>
          cases h1 with | intro cMid hm =>
            have ih := (sAutSteps_iff_nfaPath_beh S aut rest qMid qF cMid).mp (Exists.intro cF hm.2.2)
            exact And.intro (Exists.intro qMid (And.intro hm.1 ih.1)) (Exists.intro cMid (And.intro hm.2.1 ih.2))
      . intro h; cases h.1 with | intro qMid hpa => cases h.2 with | intro cMid hbe =>
          cases (sAutSteps_iff_nfaPath_beh S aut rest qMid qF cMid).mpr (And.intro hpa.2 hbe.2) with
          | intro cF hrest =>
              exact Exists.intro cF (Exists.intro qMid (Exists.intro cMid (And.intro hpa.1 (And.intro hbe.1 hrest))))

/-- Equivalence between `RegRunLang aut` and `NFAAccepts (sAutToNFA aut)`. -/
theorem regRunLang_iff_nfaAccepts {Theta A Q : Type} (aut : SAutomaton Theta A Q)
    (trace : List (Prod (Option A) Theta)) :
    RegRunLang aut trace <-> NFAAccepts (sAutToNFA aut) trace := by
  constructor
  . intro h; cases h with | intro qs hqs =>
      refine Exists.intro (qs (Fin.mk 0 (Nat.zero_lt_succ trace.length)))
        (Exists.intro (qs (Fin.mk trace.length (Nat.lt_succ_self trace.length)))
          (And.intro hqs.1 (And.intro hqs.2.1 ?_)))
      exact (nfaPath_iff_seq (sAutToNFA aut) trace _ _).mpr
        (Exists.intro qs (And.intro rfl (And.intro rfl hqs.2.2)))
  . intro h; cases h with | intro q0 h0 => cases h0 with | intro qF hf =>
      cases (nfaPath_iff_seq (sAutToNFA aut) trace q0 qF).mp hf.2.2 with | intro qs hqs =>
        refine Exists.intro qs (And.intro ?_ (And.intro ?_ hqs.2.2))
        . rw [hqs.1]; exact hf.1
        . rw [hqs.2.1]; exact hf.2.1

/-- Lemma 2.5: a language `L` over `A` is `S`-recognizable iff it is the `mu_e`-projection of
valid `S`-behaviors intersected with a regular language over `Option A x Theta`. -/
theorem lem2_5_srecognizable_iff {Cfg : Type u} {Theta A : Type}
    (S : StorageType Cfg Theta) (L : List A -> Prop) :
    SRecognizable S L <->
      exists R : List (Prod (Option A) Theta) -> Prop,
        RegLang (Prod (Option A) Theta) R /\
        forall w : List A, L w <->
          exists trace : List (Prod (Option A) Theta),
            muE (trace.map Prod.fst) = w /\ Behaviour S (trace.map Prod.snd) /\ R trace := by
  constructor
  . intro h; cases h with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
      cases hQ with | intro aut hL =>
        refine Exists.intro (NFAAccepts (sAutToNFA aut))
          (And.intro (Exists.intro Q (Exists.intro hfq (Exists.intro hdq
            (Exists.intro (sAutToNFA aut) (fun _ => Iff.rfl))))) (fun w => ?_))
        rw [hL w]; constructor
        . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
            cases h1 with | intro cF h2 => cases h2 with | intro trace ht =>
              have hpb := (sAutSteps_iff_nfaPath_beh S aut trace q0 qF S.c_in).mp (Exists.intro cF ht.2.2.2)
              exact Exists.intro trace (And.intro ht.2.2.1 (And.intro hpb.2
                (Exists.intro q0 (Exists.intro qF (And.intro ht.1 (And.intro ht.2.1 hpb.1))))))
        . intro hr; cases hr with | intro trace ht => cases ht.2.2 with | intro q0 h0 =>
            cases h0 with | intro qF hf =>
              cases (sAutSteps_iff_nfaPath_beh S aut trace q0 qF S.c_in).mpr (And.intro hf.2.2 ht.2.1) with
              | intro cF hst =>
                  exact Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro trace
                    (And.intro hf.1 (And.intro hf.2.1 (And.intro ht.1 hst))))))
  . intro h; cases h with | intro R hR => cases hR.1 with | intro Q hQ => cases hQ with | intro hfq hQ =>
      cases hQ with | intro hdq hQ => cases hQ with | intro nfa hnfa =>
        let aut : SAutomaton Theta A Q := nfaToSAut nfa
        refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut (fun w => ?_))))
        rw [hR.2 w]; constructor
        . intro hw; cases hw with | intro trace ht =>
            cases (hnfa trace).mp ht.2.2 with | intro q0 h0 => cases h0 with | intro qF hf =>
              have heq : sAutToNFA aut = nfa := rfl
              rw [<- heq] at hf
              cases (sAutSteps_iff_nfaPath_beh S aut trace q0 qF S.c_in).mpr (And.intro hf.2.2 ht.2.1) with
              | intro cF hst =>
                  exact Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro trace
                    (And.intro hf.1 (And.intro hf.2.1 (And.intro ht.1 hst))))))
        . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
            cases h1 with | intro cF h2 => cases h2 with | intro trace ht =>
              have hpb := (sAutSteps_iff_nfaPath_beh S aut trace q0 qF S.c_in).mp (Exists.intro cF ht.2.2.2)
              exact Exists.intro trace (And.intro ht.2.2.1 (And.intro hpb.2
                ((hnfa trace).mpr (Exists.intro q0 (Exists.intro qF
                  (And.intro ht.1 (And.intro ht.2.1 (show NFAPath nfa q0 trace qF from hpb.1))))))))

private theorem sAutSteps_append {Cfg : Type u} {Theta : Type v} {A Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) :
    forall (t1 t2 : List (Prod (Option A) Theta)) (q0 qF : Q) (c0 cF : Cfg),
      SAutSteps S aut q0 c0 (t1 ++ t2) qF cF <->
        exists qMid cMid, SAutSteps S aut q0 c0 t1 qMid cMid /\ SAutSteps S aut qMid cMid t2 qF cF
  | [], t2, q0, qF, c0, cF => by
      simp only [List.nil_append, SAutSteps]; constructor
      . intro h; exact Exists.intro q0 (Exists.intro c0 (And.intro (And.intro rfl rfl) h))
      . intro h; cases h with | intro _ h1 => cases h1 with | intro _ hm => rw [hm.1.1, hm.1.2]; exact hm.2
  | (_, _) :: rest, t2, q0, qF, c0, cF => by
      simp only [List.cons_append, SAutSteps]; constructor
      . intro h; cases h with | intro q1 h1 => cases h1 with | intro c1 hm =>
          cases (sAutSteps_append S aut rest t2 q1 qF c1 cF).mp hm.2.2 with | intro qMid hq =>
            cases hq with | intro cMid hr =>
              exact Exists.intro qMid (Exists.intro cMid
                (And.intro (Exists.intro q1 (Exists.intro c1 (And.intro hm.1 (And.intro hm.2.1 hr.1)))) hr.2))
      . intro h; cases h with | intro qMid hq => cases hq with | intro cMid hr =>
          cases hr.1 with | intro q1 h1 => cases h1 with | intro c1 hm =>
            exact Exists.intro q1 (Exists.intro c1 (And.intro hm.1 (And.intro hm.2.1
              ((sAutSteps_append S aut rest t2 q1 qF c1 cF).mpr
                (Exists.intro qMid (Exists.intro cMid (And.intro hm.2.2 hr.2)))))))

private theorem sAutSteps_split_muE {Cfg : Type u} {Theta : Type v} {A Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) :
    forall (trace : List (Prod (Option A) Theta)) (u v : List A) (q0 qF : Q) (c0 cF : Cfg),
      muE (trace.map Prod.fst) = u ++ v ->
      SAutSteps S aut q0 c0 trace qF cF ->
      exists (t1 t2 : List (Prod (Option A) Theta)) (qMid : Q) (cMid : Cfg),
        trace = t1 ++ t2 /\ muE (t1.map Prod.fst) = u /\ muE (t2.map Prod.fst) = v /\
        SAutSteps S aut q0 c0 t1 qMid cMid /\ SAutSteps S aut qMid cMid t2 qF cF
  | [], u, v, _, qF, _, cF, hmu, hst => by
      rw [List.map_nil, muE_nil] at hmu
      have huv := List.append_eq_nil_iff.mp hmu.symm
      rw [huv.1, huv.2, hst.1, hst.2]
      exact Exists.intro [] (Exists.intro [] (Exists.intro qF (Exists.intro cF
        (And.intro rfl (And.intro rfl (And.intro rfl (And.intro (And.intro rfl rfl) (And.intro rfl rfl))))))))
  | (none, t) :: rest, u, v, q0, qF, c0, cF, hmu, hst => by
      rw [List.map_cons, muE_cons_none] at hmu
      cases hst with | intro q1 h1 => cases h1 with | intro c1 hm =>
        cases u with
        | nil =>
            exact Exists.intro [] (Exists.intro ((none, t) :: rest) (Exists.intro q0 (Exists.intro c0
              (And.intro rfl (And.intro rfl (And.intro (by rw [List.map_cons, muE_cons_none]; exact hmu)
                (And.intro (And.intro rfl rfl)
                  (Exists.intro q1 (Exists.intro c1 (And.intro hm.1 (And.intro hm.2.1 hm.2.2)))))))))))
        | cons a u' =>
            cases sAutSteps_split_muE S aut rest (a :: u') v q1 qF c1 cF hmu hm.2.2 with
            | intro t1 h1 => cases h1 with | intro t2 h2 => cases h2 with | intro qMid h3 =>
                cases h3 with | intro cMid h4 =>
                  exact Exists.intro ((none, t) :: t1) (Exists.intro t2 (Exists.intro qMid (Exists.intro cMid
                    (And.intro (congrArg (List.cons _) h4.1)
                      (And.intro (by rw [List.map_cons, muE_cons_none]; exact h4.2.1) (And.intro h4.2.2.1
                        (And.intro (Exists.intro q1 (Exists.intro c1 (And.intro hm.1 (And.intro hm.2.1 h4.2.2.2.1))))
                          h4.2.2.2.2)))))))
  | (some a, t) :: rest, u, v, q0, qF, c0, cF, hmu, hst => by
      rw [List.map_cons, muE_cons_some] at hmu
      cases hst with | intro q1 h1 => cases h1 with | intro c1 hm =>
        cases u with
        | nil =>
            simp only [List.nil_append] at hmu
            exact Exists.intro [] (Exists.intro ((some a, t) :: rest) (Exists.intro q0 (Exists.intro c0
              (And.intro rfl (And.intro rfl (And.intro (by rw [List.map_cons, muE_cons_some]; exact hmu)
                (And.intro (And.intro rfl rfl)
                  (Exists.intro q1 (Exists.intro c1 (And.intro hm.1 (And.intro hm.2.1 hm.2.2)))))))))))
        | cons b u' =>
            simp only [List.cons_append, List.cons.injEq] at hmu; cases hmu.1
            cases sAutSteps_split_muE S aut rest u' v q1 qF c1 cF hmu.2 hm.2.2 with
            | intro t1 h1 => cases h1 with | intro t2 h2 => cases h2 with | intro qMid h3 =>
                cases h3 with | intro cMid h4 =>
                  exact Exists.intro ((some a, t) :: t1) (Exists.intro t2 (Exists.intro qMid (Exists.intro cMid
                    (And.intro (congrArg (List.cons _) h4.1)
                      (And.intro (by rw [List.map_cons, muE_cons_some, h4.2.1]) (And.intro h4.2.2.1
                        (And.intro (Exists.intro q1 (Exists.intro c1 (And.intro hm.1 (And.intro hm.2.1 h4.2.2.2.1))))
                          h4.2.2.2.2)))))))

/-- Disjoint-sum `S`-automaton recognizing the union of two `S`-automaton languages. -/
def sAutUnion {Theta : Type v} {A Q1 Q2 : Type}
    (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2) :
    SAutomaton Theta A (Sum Q1 Q2) where
  init q := match q with | Sum.inl q1 => a1.init q1 | Sum.inr q2 => a2.init q2
  accept q := match q with | Sum.inl q1 => a1.accept q1 | Sum.inr q2 => a2.accept q2
  trans q al t q' := match q, q' with
    | Sum.inl q1, Sum.inl q1' => a1.trans q1 al t q1'
    | Sum.inr q2, Sum.inr q2' => a2.trans q2 al t q2'
    | _, _ => False

private theorem sAutSteps_union_inl {Cfg : Type u} {Theta : Type v} {A Q1 Q2 : Type}
    (S : StorageType Cfg Theta) (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2) :
    forall (trace : List (Prod (Option A) Theta)) (q1 : Q1) (q' : Sum Q1 Q2) (c c' : Cfg),
      SAutSteps S (sAutUnion a1 a2) (Sum.inl q1) c trace q' c' <->
        exists q1' : Q1, q' = Sum.inl q1' /\ SAutSteps S a1 q1 c trace q1' c'
  | [], q1, _, c, _ => by
      simp only [SAutSteps]; constructor
      . intro h; exact Exists.intro q1 (And.intro h.1.symm (And.intro rfl h.2))
      . intro h; cases h with | intro _ h0 => rw [h0.1, h0.2.1, h0.2.2]; exact And.intro rfl rfl
  | (_, _) :: rest, _, q', _, c' => by
      simp only [SAutSteps]; constructor
      . intro h; cases h with | intro qMid h0 => cases h0 with | intro cMid hm => cases qMid with
          | inl qm =>
              cases (sAutSteps_union_inl S a1 a2 rest qm q' cMid c').mp hm.2.2 with | intro q1' h1 =>
                exact Exists.intro q1' (And.intro h1.1
                  (Exists.intro qm (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 h1.2)))))
          | inr _ => exact False.elim hm.1
      . intro h; cases h with | intro q1' h0 => cases h0.2 with | intro qm h1 => cases h1 with | intro cMid hm =>
          exact Exists.intro (Sum.inl qm) (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1
            ((sAutSteps_union_inl S a1 a2 rest qm q' cMid c').mpr (Exists.intro q1' (And.intro h0.1 hm.2.2))))))

private theorem sAutSteps_union_inr {Cfg : Type u} {Theta : Type v} {A Q1 Q2 : Type}
    (S : StorageType Cfg Theta) (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2) :
    forall (trace : List (Prod (Option A) Theta)) (q2 : Q2) (q' : Sum Q1 Q2) (c c' : Cfg),
      SAutSteps S (sAutUnion a1 a2) (Sum.inr q2) c trace q' c' <->
        exists q2' : Q2, q' = Sum.inr q2' /\ SAutSteps S a2 q2 c trace q2' c'
  | [], q2, _, c, _ => by
      simp only [SAutSteps]; constructor
      . intro h; exact Exists.intro q2 (And.intro h.1.symm (And.intro rfl h.2))
      . intro h; cases h with | intro _ h0 => rw [h0.1, h0.2.1, h0.2.2]; exact And.intro rfl rfl
  | (_, _) :: rest, _, q', _, c' => by
      simp only [SAutSteps]; constructor
      . intro h; cases h with | intro qMid h0 => cases h0 with | intro cMid hm => cases qMid with
          | inl _ => exact False.elim hm.1
          | inr qm =>
              cases (sAutSteps_union_inr S a1 a2 rest qm q' cMid c').mp hm.2.2 with | intro q2' h1 =>
                exact Exists.intro q2' (And.intro h1.1
                  (Exists.intro qm (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 h1.2)))))
      . intro h; cases h with | intro q2' h0 => cases h0.2 with | intro qm h1 => cases h1 with | intro cMid hm =>
          exact Exists.intro (Sum.inr qm) (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1
            ((sAutSteps_union_inr S a1 a2 rest qm q' cMid c').mpr (Exists.intro q2' (And.intro h0.1 hm.2.2))))))

/-- Union closure of `S`-recognizable languages (Section 2.6, unconditional on `S`). -/
theorem srecognizable_union {Cfg : Type u} {Theta : Type v} {A : Type}
    (S : StorageType Cfg Theta) {L1 L2 : List A -> Prop}
    (h1 : SRecognizable S L1) (h2 : SRecognizable S L2) :
    SRecognizable S (fun w => L1 w \/ L2 w) := by
  cases h1 with | intro Q1 hQ1 => cases hQ1 with | intro _ hQ1 => cases hQ1 with | intro _ hQ1 =>
    cases hQ1 with | intro a1 hL1 =>
      cases h2 with | intro Q2 hQ2 => cases hQ2 with | intro _ hQ2 => cases hQ2 with | intro _ hQ2 =>
        cases hQ2 with | intro a2 hL2 =>
          refine Exists.intro (Sum Q1 Q2) (Exists.intro inferInstance (Exists.intro inferInstance
            (Exists.intro (sAutUnion a1 a2) (fun w => ?_))))
          dsimp only; rw [hL1 w, hL2 w]; constructor
          . intro hw; cases hw with
            | inl ha => cases ha with | intro q0 h0 => cases h0 with | intro qF h3 =>
                cases h3 with | intro cF h4 => cases h4 with | intro trace ht =>
                  exact Exists.intro (Sum.inl q0) (Exists.intro (Sum.inl qF) (Exists.intro cF (Exists.intro trace
                    (And.intro ht.1 (And.intro ht.2.1 (And.intro ht.2.2.1
                      ((sAutSteps_union_inl S a1 a2 trace q0 (Sum.inl qF) S.c_in cF).mpr
                        (Exists.intro qF (And.intro rfl ht.2.2.2)))))))))
            | inr ha => cases ha with | intro q0 h0 => cases h0 with | intro qF h3 =>
                cases h3 with | intro cF h4 => cases h4 with | intro trace ht =>
                  exact Exists.intro (Sum.inr q0) (Exists.intro (Sum.inr qF) (Exists.intro cF (Exists.intro trace
                    (And.intro ht.1 (And.intro ht.2.1 (And.intro ht.2.2.1
                      ((sAutSteps_union_inr S a1 a2 trace q0 (Sum.inr qF) S.c_in cF).mpr
                        (Exists.intro qF (And.intro rfl ht.2.2.2)))))))))
          . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h3 =>
              cases h3 with | intro cF h4 => cases h4 with | intro trace ht => cases q0 with
                | inl q0' =>
                    cases (sAutSteps_union_inl S a1 a2 trace q0' qF S.c_in cF).mp ht.2.2.2 with | intro qF' hqF =>
                      have hacc := ht.2.1; rw [hqF.1] at hacc
                      exact Or.inl (Exists.intro q0' (Exists.intro qF' (Exists.intro cF (Exists.intro trace
                        (And.intro ht.1 (And.intro hacc (And.intro ht.2.2.1 hqF.2)))))))
                | inr q0' =>
                    cases (sAutSteps_union_inr S a1 a2 trace q0' qF S.c_in cF).mp ht.2.2.2 with | intro qF' hqF =>
                      have hacc := ht.2.1; rw [hqF.1] at hacc
                      exact Or.inr (Exists.intro q0' (Exists.intro qF' (Exists.intro cF (Exists.intro trace
                        (And.intro ht.1 (And.intro hacc (And.intro ht.2.2.1 hqF.2)))))))

/-- Intersection of an `S`-automaton with a `FinDFA` over `A`. -/
def sAutInterDFA {Theta : Type v} {A Q QD : Type}
    (aut : SAutomaton Theta A Q) (dfa : FinDFA A QD) : SAutomaton Theta A (Prod Q QD) where
  init p := aut.init p.1 /\ p.2 = dfa.init
  accept p := aut.accept p.1 /\ dfa.accept p.2 = true
  trans p al t p' := aut.trans p.1 al t p'.1 /\
    match al with | none => p'.2 = p.2 | some a => p'.2 = dfa.step p.2 a

private theorem sAutSteps_interDFA {Cfg : Type u} {Theta : Type v} {A Q QD : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (dfa : FinDFA A QD) :
    forall (trace : List (Prod (Option A) Theta)) (q q' : Q) (qd qd' : QD) (c c' : Cfg),
      SAutSteps S (sAutInterDFA aut dfa) (q, qd) c trace (q', qd') c' <->
        SAutSteps S aut q c trace q' c' /\ DFARun dfa qd (muE (trace.map Prod.fst)) = qd'
  | [], _, _, _, _, _, _ => by
      simp only [SAutSteps, List.map_nil, muE_nil, DFARun, Prod.mk.injEq]; constructor
      . intro h; exact And.intro (And.intro h.1.1 h.2) h.1.2
      . intro h; exact And.intro (And.intro h.1.1 h.2) h.1.2
  | (al, t) :: rest, q, q', qd, qd', c, c' => by
      simp only [SAutSteps, sAutInterDFA]; cases al with
      | none =>
          rw [List.map_cons, muE_cons_none]; constructor
          . intro h; cases h with | intro pMid h0 => cases h0 with | intro cMid hm =>
              have ih := (sAutSteps_interDFA S aut dfa rest pMid.1 q' pMid.2 qd' cMid c').mp hm.2.2
              rw [hm.1.2] at ih
              exact And.intro (Exists.intro pMid.1 (Exists.intro cMid (And.intro hm.1.1 (And.intro hm.2.1 ih.1)))) ih.2
          . intro h; cases h.1 with | intro qMid h0 => cases h0 with | intro cMid hm =>
              exact Exists.intro (qMid, qd) (Exists.intro cMid (And.intro (And.intro hm.1 rfl) (And.intro hm.2.1
                ((sAutSteps_interDFA S aut dfa rest qMid q' qd qd' cMid c').mpr (And.intro hm.2.2 h.2)))))
      | some a =>
          rw [List.map_cons, muE_cons_some, DFARun]; constructor
          . intro h; cases h with | intro pMid h0 => cases h0 with | intro cMid hm =>
              have ih := (sAutSteps_interDFA S aut dfa rest pMid.1 q' pMid.2 qd' cMid c').mp hm.2.2
              rw [hm.1.2] at ih
              exact And.intro (Exists.intro pMid.1 (Exists.intro cMid (And.intro hm.1.1 (And.intro hm.2.1 ih.1)))) ih.2
          . intro h; cases h.1 with | intro qMid h0 => cases h0 with | intro cMid hm =>
              exact Exists.intro (qMid, dfa.step qd a) (Exists.intro cMid
                (And.intro (And.intro hm.1 rfl) (And.intro hm.2.1
                  ((sAutSteps_interDFA S aut dfa rest qMid q' (dfa.step qd a) qd' cMid c').mpr
                    (And.intro hm.2.2 h.2)))))

/-- Intersection closure of `S`-recognizable languages with regular languages (unconditional). -/
theorem srecognizable_inter_reg {Cfg : Type u} {Theta : Type v} {A : Type}
    (S : StorageType Cfg Theta) {L R : List A -> Prop}
    (hL : SRecognizable S L) (hR : RegLang A R) :
    SRecognizable S (fun w => L w /\ R w) := by
  cases hL with | intro Q hQ => cases hQ with | intro _ hQ => cases hQ with | intro _ hQ =>
    cases hQ with | intro aut hA =>
      cases hR with | intro QR hQR => cases hQR with | intro _ hQR => cases hQR with | intro _ hQR =>
        cases hQR with | intro nfa hnfa =>
          let dfa := subsetDFA nfa
          refine Exists.intro (Prod Q (BoolVec (FinAlpha.univ : List QR).length))
            (Exists.intro inferInstance (Exists.intro inferInstance
              (Exists.intro (sAutInterDFA aut dfa) (fun w => ?_))))
          dsimp only; rw [hA w, hnfa w, <- dfaAccepts_subsetDFA_iff nfa w]; constructor
          . intro hw; cases hw.1 with | intro q0 h0 => cases h0 with | intro qF h1 =>
              cases h1 with | intro cF h2 => cases h2 with | intro trace ht =>
                refine Exists.intro (q0, dfa.init) (Exists.intro (qF, DFARun dfa dfa.init w)
                  (Exists.intro cF (Exists.intro trace (And.intro (And.intro ht.1 rfl)
                    (And.intro (And.intro ht.2.1 hw.2) (And.intro ht.2.2.1 ?_))))))
                exact (sAutSteps_interDFA S aut dfa trace q0 qF dfa.init _ S.c_in cF).mpr
                  (And.intro ht.2.2.2 (congrArg (DFARun dfa dfa.init) ht.2.2.1))
          . intro ha; cases ha with | intro p0 h0 => cases h0 with | intro pF h1 =>
              cases h1 with | intro cF h2 => cases h2 with | intro trace ht =>
                have hst := (sAutSteps_interDFA S aut dfa trace p0.1 pF.1 p0.2 pF.2 S.c_in cF).mp ht.2.2.2
                have hrun : DFARun dfa dfa.init w = pF.2 := by rw [<- ht.2.2.1, <- ht.1.2]; exact hst.2
                refine And.intro (Exists.intro p0.1 (Exists.intro pF.1 (Exists.intro cF
                  (Exists.intro trace (And.intro ht.1.1 (And.intro ht.2.1.1 (And.intro ht.2.2.1 hst.1))))))) ?_
                unfold DFAAccepts; rw [hrun]; exact ht.2.1.2

/-- Inverse letter-to-letter homomorphism closure of `S`-recognizability (unconditional). -/
theorem srecognizable_invHom_letter {Cfg : Type u} {Theta : Type v} {A B : Type}
    (S : StorageType Cfg Theta) (f : B -> A) {L : List A -> Prop}
    (hL : SRecognizable S L) :
    SRecognizable S (fun w : List B => L (w.map f)) := by
  cases hL with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
    cases hQ with | intro aut hA =>
      let aut' : SAutomaton Theta B Q :=
        { init := aut.init, accept := aut.accept, trans := fun q al t q' => aut.trans q (al.map f) t q' }
      have hst_iff : forall (trace : List (Prod (Option B) Theta)) (q q' : Q) (c c' : Cfg),
          SAutSteps S aut' q c trace q' c' <->
            SAutSteps S aut q c (trace.map (fun p => (p.1.map f, p.2))) q' c' := by
        intro trace; induction trace with
        | nil => intro _ _ _ _; rfl
        | cons _ _ ih =>
            intro _ _ _ _; simp only [List.map_cons, SAutSteps]; constructor
            . intro h; cases h with | intro qMid h0 => cases h0 with | intro cMid hm =>
                exact Exists.intro qMid (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 ((ih _ _ _ _).mp hm.2.2))))
            . intro h; cases h with | intro qMid h0 => cases h0 with | intro cMid hm =>
                exact Exists.intro qMid (Exists.intro cMid
                  (And.intro hm.1 (And.intro hm.2.1 ((ih _ _ _ _).mpr hm.2.2))))
      have hmu_map : forall (xs : List (Option B)), muE (xs.map (Option.map f)) = (muE xs).map f := by
        intro xs; induction xs with
        | nil => rfl
        | cons x _ ih => cases x with
          | none => rw [List.map_cons, Option.map_none, muE_cons_none, muE_cons_none, ih]
          | some b => rw [List.map_cons, Option.map_some, muE_cons_some, muE_cons_some, List.map_cons, ih]
      refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut' (fun w => ?_))))
      dsimp only; rw [hA (w.map f)]; constructor
      . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
          cases h1 with | intro cF h2 => cases h2 with | intro trace ht =>
            have htr : exists traceB : List (Prod (Option B) Theta),
                muE (traceB.map Prod.fst) = w /\
                traceB.map (fun p => (p.1.map f, p.2)) = trace := by
              have hw : muE (trace.map Prod.fst) = w.map f := ht.2.2.1
              clear hst_iff ht
              induction trace generalizing w with
              | nil =>
                  rw [List.map_nil, muE_nil] at hw
                  cases w with
                  | nil => exact Exists.intro [] (And.intro rfl rfl)
                  | cons _ _ => simp at hw
              | cons p _ ih => cases p with | mk al t => cases al with
                | none =>
                    rw [List.map_cons, muE_cons_none] at hw
                    cases ih w hw with | intro tb htb =>
                      exact Exists.intro ((none, t) :: tb)
                        (And.intro (by rw [List.map_cons, muE_cons_none]; exact htb.1) (by simp [htb.2]))
                | some a =>
                    rw [List.map_cons, muE_cons_some] at hw; cases w with
                    | nil => simp at hw
                    | cons b w' =>
                        simp only [List.map_cons, List.cons.injEq] at hw
                        cases ih w' hw.2 with | intro tb htb =>
                          exact Exists.intro ((some b, t) :: tb)
                            (And.intro (by rw [List.map_cons, muE_cons_some, htb.1]) (by simp [hw.1, htb.2]))
            cases htr with | intro traceB htb =>
              refine Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro traceB
                (And.intro ht.1 (And.intro ht.2.1 (And.intro htb.1 ?_))))))
              rw [hst_iff, htb.2]; exact ht.2.2.2
      . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
          cases h1 with | intro cF h2 => cases h2 with | intro traceB ht =>
            refine Exists.intro q0 (Exists.intro qF (Exists.intro cF
              (Exists.intro (traceB.map (fun p => (p.1.map f, p.2)))
                (And.intro ht.1 (And.intro ht.2.1 (And.intro ?_ ((hst_iff traceB q0 qF S.c_in cF).mp ht.2.2.2)))))))
            have hmf : (traceB.map (fun p => (p.1.map f, p.2))).map Prod.fst =
                (traceB.map Prod.fst).map (Option.map f) := by
              rw [List.map_map, List.map_map]; rfl
            rw [hmf, hmu_map, ht.2.2.1]

/-- A storage type `S` has an identity instruction if some `idTheta` fixes every configuration. -/
def HasIdentity {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) : Prop :=
  exists idTheta : Theta, forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2

/-- State space for inverse homomorphism simulation of `h : B -> List A`. -/
abbrev InvHomState {A : Type} (Q B : Type) (h : B -> List A) : Type :=
  Sum Q (Prod Q (_root_.Sigma (fun b : B => Fin ((h b).length + 1))))

/-- `S`-automaton recognizing `h^{-1}(L(aut))` using identity instruction `idTheta`. -/
def sAutInvHom {Theta : Type v} {A B Q : Type} (aut : SAutomaton Theta A Q)
    (idTheta : Theta) (h : B -> List A) :
    SAutomaton Theta B (InvHomState Q B h) where
  init st := match st with | Sum.inl q => aut.init q | Sum.inr _ => False
  accept st := match st with | Sum.inl q => aut.accept q | Sum.inr _ => False
  trans st al t st' := match st, al, st' with
    | Sum.inl q, none, Sum.inl q' => aut.trans q none t q'
    | Sum.inl q, some b, Sum.inr (q', Sigma.mk b' k) => q' = q /\ b' = b /\ k.val = 0 /\ t = idTheta
    | Sum.inr (q, Sigma.mk b k), none, Sum.inr (q', Sigma.mk b' k') =>
        b' = b /\ ((k'.val = k.val /\ aut.trans q none t q') \/
         (exists hk : k.val < (h b).length, k'.val = k.val + 1 /\ aut.trans q (some ((h b)[k.val]'hk)) t q'))
    | Sum.inr (q, Sigma.mk b k), none, Sum.inl q' => q' = q /\ k.val = (h b).length /\ t = idTheta
    | _, _, _ => False

private def invHomRem {Q A B : Type} (h : B -> List A) : InvHomState Q B h -> List A
  | Sum.inl _ => []
  | Sum.inr (_, Sigma.mk b k) => (h b).drop k.val

private def invHomBaseQ {Q A B : Type} {h : B -> List A} : InvHomState Q B h -> Q
  | Sum.inl q => q | Sum.inr (q, _) => q

private theorem sAutInvHom_sound_steps {Cfg : Type u} {Theta : Type v} {A B Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (idTheta : Theta)
    (hid : forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2) (h : B -> List A) :
    forall (trB : List (Prod (Option B) Theta)) (st1 st2 : InvHomState Q B h) (c1 c2 : Cfg),
      SAutSteps S (sAutInvHom aut idTheta h) st1 c1 trB st2 c2 ->
      exists trA : List (Prod (Option A) Theta),
        SAutSteps S aut (invHomBaseQ st1) c1 trA (invHomBaseQ st2) c2 /\
        invHomRem h st1 ++ (muE (trB.map Prod.fst)).flatMap h =
          muE (trA.map Prod.fst) ++ invHomRem h st2
  | [], st1, st2, c1, c2, hst => by
      rw [hst.1, hst.2]; exact Exists.intro [] (And.intro (And.intro rfl rfl) (by simp [muE_nil]))
  | (al, t) :: rest, st1, st2, c1, c2, hst => by
      cases hst with | intro stMid h0 => cases h0 with | intro cMid hm =>
        cases sAutInvHom_sound_steps S aut idTheta hid h rest stMid st2 cMid c2 hm.2.2 with
        | intro trRest htrRest =>
            have hstep : exists trStep : List (Prod (Option A) Theta),
                SAutSteps S aut (invHomBaseQ st1) c1 trStep (invHomBaseQ stMid) cMid /\
                invHomRem h st1 ++ (muE [al]).flatMap h =
                  muE (trStep.map Prod.fst) ++ invHomRem h stMid := by
              have htr := hm.1
              cases st1 with
              | inl q1 => cases al with
                | none => cases stMid with
                  | inl qm => exact Exists.intro [(none, t)] (And.intro
                      (Exists.intro qm (Exists.intro cMid (And.intro htr (And.intro hm.2.1 (And.intro rfl rfl)))))
                      (by simp [invHomRem, muE_cons_none, muE_nil]))
                  | inr _ => exact False.elim htr
                | some b => cases stMid with
                  | inl _ => exact False.elim htr
                  | inr p => cases p with | mk qm sb => cases sb with | mk b' k' =>
                      dsimp only [sAutInvHom] at htr
                      have hq := htr.1; have hb := htr.2.1; have hk0 := htr.2.2.1; have ht := htr.2.2.2
                      subst hq; subst hb; subst ht
                      have hceq : c1 = cMid := (hid c1 cMid).mp hm.2.1; subst hceq
                      exact Exists.intro [] (And.intro (And.intro rfl rfl)
                        (by simp [invHomRem, muE_cons_some, muE_nil, hk0]))
              | inr p1 => cases p1 with | mk q1 sb1 => cases sb1 with | mk b1 k1 => cases al with
                | some _ => exact False.elim htr
                | none => cases stMid with
                  | inl qm =>
                      dsimp only [sAutInvHom] at htr
                      have hq := htr.1; have hkl := htr.2.1; have ht := htr.2.2
                      subst hq; subst ht
                      have hceq : c1 = cMid := (hid c1 cMid).mp hm.2.1; subst hceq
                      exact Exists.intro [] (And.intro (And.intro rfl rfl)
                        (by simp [invHomRem, muE_cons_none, muE_nil, hkl]))
                  | inr pMid => cases pMid with | mk qm sb => cases sb with | mk b' k' =>
                      dsimp only [sAutInvHom] at htr
                      have hbe : b' = b1 := htr.1
                      cases htr.2 with
                      | inl hstay =>
                          exact Exists.intro [(none, t)] (And.intro
                            (Exists.intro qm (Exists.intro cMid
                              (And.intro hstay.2 (And.intro hm.2.1 (And.intro rfl rfl)))))
                            (by simp [invHomRem, muE_cons_none, muE_nil, hstay.1, hbe]))
                      | inr hadv => cases hadv with | intro hk hadv' =>
                          refine Exists.intro [(some ((h b1)[k1.val]'hk), t)] (And.intro
                            (Exists.intro qm (Exists.intro cMid
                              (And.intro hadv'.2 (And.intro hm.2.1 (And.intro rfl rfl))))) ?_)
                          simp only [invHomRem, muE_cons_none, muE_nil, List.flatMap_nil, List.append_nil,
                            List.map_cons, muE_cons_some, hadv'.1, hbe]
                          exact list_drop_succ (h b1) k1.val hk
            cases hstep with | intro trStep hts =>
              refine Exists.intro (trStep ++ trRest) (And.intro
                ((sAutSteps_append S aut trStep trRest (invHomBaseQ st1) (invHomBaseQ st2) c1 c2).mpr
                  (Exists.intro (invHomBaseQ stMid) (Exists.intro cMid (And.intro hts.1 htrRest.1)))) ?_)
              have hmuB : muE (((al, t) :: rest).map Prod.fst) = muE [al] ++ muE (rest.map Prod.fst) := by
                rw [List.map_cons, <- List.singleton_append, muE_append]
              have hmuA : muE ((trStep ++ trRest).map Prod.fst) =
                  muE (trStep.map Prod.fst) ++ muE (trRest.map Prod.fst) := by
                rw [List.map_append]; exact muE_append _ _
              rw [hmuB, List.flatMap_append, <- List.append_assoc, hts.2, List.append_assoc, htrRest.2,
                <- List.append_assoc, <- hmuA]

private theorem sAutInvHom_comp_word {Cfg : Type u} {Theta : Type v} {A B Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (idTheta : Theta)
    (hid : forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2) (h : B -> List A) (b : B) :
    forall (trA : List (Prod (Option A) Theta)) (q q' : Q) (c c' : Cfg) (k : Nat) (hk : k <= (h b).length),
      muE (trA.map Prod.fst) = (h b).drop k -> SAutSteps S aut q c trA q' c' ->
      exists trB : List (Prod (Option B) Theta), muE (trB.map Prod.fst) = [] /\
        SAutSteps S (sAutInvHom aut idTheta h)
          (Sum.inr (q, Sigma.mk b (Fin.mk k (Nat.lt_succ_of_le hk)))) c trB
          (Sum.inr (q', Sigma.mk b (Fin.mk (h b).length (Nat.lt_succ_self _)))) c'
  | [], _, _, _, _, k, hk, hmu, hst => by
      rw [hst.1, hst.2]; rw [List.map_nil, muE_nil] at hmu
      have hkeq : k = (h b).length := by have hlen := congrArg List.length hmu; simp at hlen; omega
      subst hkeq; exact Exists.intro [] (And.intro rfl (And.intro rfl rfl))
  | (none, t) :: rest, q, q', c, c', k, hk, hmu, hst => by
      rw [List.map_cons, muE_cons_none] at hmu
      cases hst with | intro qMid h0 => cases h0 with | intro cMid hm =>
        cases sAutInvHom_comp_word S aut idTheta hid h b rest qMid q' cMid c' k hk hmu hm.2.2 with | intro trRest htr =>
          refine Exists.intro ((none, t) :: trRest)
            (And.intro (by rw [List.map_cons, muE_cons_none]; exact htr.1)
              (Exists.intro (Sum.inr (qMid, Sigma.mk b (Fin.mk k (Nat.lt_succ_of_le hk))))
                (Exists.intro cMid (And.intro (And.intro rfl (Or.inl (And.intro rfl hm.1)))
                  (And.intro hm.2.1 htr.2)))))
  | (some a, t) :: rest, q, q', c, c', k, hk, hmu, hst => by
      rw [List.map_cons, muE_cons_some] at hmu
      cases hst with | intro qMid h0 => cases h0 with | intro cMid hm =>
        have hlt : k < (h b).length := by have hlen := congrArg List.length hmu; simp at hlen; omega
        rw [list_drop_succ (h b) k hlt] at hmu; simp only [List.cons.injEq] at hmu
        have ha : (h b)[k]'hlt = a := hmu.1.symm; subst ha
        cases sAutInvHom_comp_word S aut idTheta hid h b rest qMid q' cMid c' (k + 1) hlt hmu.2 hm.2.2 with
        | intro trRest htr =>
            refine Exists.intro ((none, t) :: trRest)
              (And.intro (by rw [List.map_cons, muE_cons_none]; exact htr.1)
                (Exists.intro (Sum.inr (qMid, Sigma.mk b (Fin.mk (k + 1) (Nat.succ_lt_succ hlt))))
                  (Exists.intro cMid (And.intro (And.intro rfl (Or.inr (Exists.intro hlt (And.intro rfl hm.1))))
                    (And.intro hm.2.1 htr.2)))))

private theorem sAutInvHom_comp_steps {Cfg : Type u} {Theta : Type v} {A B Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (idTheta : Theta)
    (hid : forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2) (h : B -> List A) :
    forall (w : List B) (trA : List (Prod (Option A) Theta)) (q q' : Q) (c c' : Cfg),
      muE (trA.map Prod.fst) = w.flatMap h -> SAutSteps S aut q c trA q' c' ->
      exists trB : List (Prod (Option B) Theta), muE (trB.map Prod.fst) = w /\
        SAutSteps S (sAutInvHom aut idTheta h) (Sum.inl q) c trB (Sum.inl q') c'
  | [], [], _, _, _, _, _, hst => by rw [hst.1, hst.2]; exact Exists.intro [] (And.intro rfl (And.intro rfl rfl))
  | [], (none, t) :: rest, q, q', c, c', hmu, hst => by
      rw [List.map_cons, muE_cons_none] at hmu
      cases hst with | intro qMid h0 => cases h0 with | intro cMid hm =>
        cases sAutInvHom_comp_steps S aut idTheta hid h [] rest qMid q' cMid c' hmu hm.2.2 with | intro trRest htr =>
          exact Exists.intro ((none, t) :: trRest) (And.intro (by rw [List.map_cons, muE_cons_none]; exact htr.1)
            (Exists.intro (Sum.inl qMid) (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 htr.2)))))
  | [], (some _, _) :: _, _, _, _, _, hmu, _ => by rw [List.flatMap_nil, List.map_cons, muE_cons_some] at hmu; cases hmu
  | b :: w', trA, q, q', c, c', hmu, hst => by
      rw [List.flatMap_cons] at hmu
      cases sAutSteps_split_muE S aut trA (h b) (w'.flatMap h) q q' c c' hmu hst with
      | intro t1 h0 => cases h0 with | intro t2 h1 => cases h1 with | intro qMid h2 => cases h2 with | intro cMid hm =>
        cases sAutInvHom_comp_word S aut idTheta hid h b t1 q qMid c cMid 0 (Nat.zero_le _)
          (by simpa using hm.2.1) hm.2.2.2.1 with | intro trWord htw =>
          cases sAutInvHom_comp_steps S aut idTheta hid h w' t2 qMid q' cMid c' hm.2.2.1 hm.2.2.2.2 with
          | intro trTail htt =>
              let trB := (some b, idTheta) :: (trWord ++ [(none, idTheta)] ++ trTail)
              refine Exists.intro trB (And.intro ?_ ?_)
              . simp only [trB, List.map_cons, muE_cons_some, List.map_append, muE_append,
                  muE_cons_none]; rw [htw.1, htt.1]; rfl
              . refine Exists.intro (Sum.inr (q, Sigma.mk b (Fin.mk 0 (Nat.zero_lt_succ _))))
                  (Exists.intro c (And.intro (And.intro rfl (And.intro rfl (And.intro rfl rfl)))
                    (And.intro ((hid c c).mpr rfl) ?_)))
                refine (sAutSteps_append S (sAutInvHom aut idTheta h)
                  (trWord ++ [(none, idTheta)]) trTail _ (Sum.inl q') c c').mpr
                  (Exists.intro (Sum.inl qMid) (Exists.intro cMid (And.intro ?_ htt.2)))
                refine (sAutSteps_append S (sAutInvHom aut idTheta h)
                  trWord [(none, idTheta)] _ (Sum.inl qMid) c cMid).mpr
                  (Exists.intro (Sum.inr (qMid, Sigma.mk b (Fin.mk (h b).length (Nat.lt_succ_self _))))
                    (Exists.intro cMid (And.intro htw.2 (Exists.intro (Sum.inl qMid) (Exists.intro cMid
                      (And.intro (And.intro rfl (And.intro rfl rfl))
                        (And.intro ((hid cMid cMid).mpr rfl) (And.intro rfl rfl))))))))

/-- Inverse homomorphism closure of `S`-recognizability when `S` has an identity instruction. -/
theorem srecognizable_invHom {Cfg : Type u} {Theta : Type v} {A B : Type}
    [FinAlpha B] [DecidableEq B] (S : StorageType Cfg Theta)
    (hid : HasIdentity S) (h : B -> List A) {L : List A -> Prop}
    (hL : SRecognizable S L) :
    SRecognizable S (fun w : List B => L (w.flatMap h)) := by
  cases hid with | intro idTheta hid_spec =>
    cases hL with | intro Q hQ => cases hQ with | intro _ hQ => cases hQ with | intro _ hQ =>
      cases hQ with | intro aut hA =>
        refine Exists.intro (InvHomState Q B h) (Exists.intro inferInstance (Exists.intro inferInstance
          (Exists.intro (sAutInvHom aut idTheta h) (fun w => ?_))))
        dsimp only; rw [hA (w.flatMap h)]; constructor
        . intro ha; cases ha with | intro q0 h0 => cases h0 with | intro qF h1 =>
            cases h1 with | intro cF h2 => cases h2 with | intro trA ht =>
              cases sAutInvHom_comp_steps S aut idTheta hid_spec h w trA q0 qF S.c_in cF ht.2.2.1 ht.2.2.2 with
              | intro trB htb => exact Exists.intro (Sum.inl q0) (Exists.intro (Sum.inl qF) (Exists.intro cF
                  (Exists.intro trB (And.intro ht.1 (And.intro ht.2.1 (And.intro htb.1 htb.2))))))
        . intro ha; cases ha with | intro st0 h0 => cases h0 with | intro stF h1 =>
            cases h1 with | intro cF h2 => cases h2 with | intro trB ht => cases st0 with
              | inr _ => exact False.elim ht.1
              | inl q0 => cases stF with
                | inr _ => exact False.elim ht.2.1
                | inl qF =>
                    cases sAutInvHom_sound_steps S aut idTheta hid_spec h trB
                      (Sum.inl q0) (Sum.inl qF) S.c_in cF ht.2.2.2 with | intro trA hta =>
                      have hmuA : muE (trA.map Prod.fst) = w.flatMap h := by
                        have heq := hta.2; simp only [invHomRem, List.nil_append, List.append_nil, ht.2.2.1] at heq
                        exact heq.symm
                      exact Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro trA
                        (And.intro ht.1 (And.intro ht.2.1 (And.intro hmuA hta.1))))))

/-- State space for homomorphism simulation of `h : A -> List B`. -/
abbrev HomState {B : Type} (Q A : Type) (h : A -> List B) : Type :=
  Sum Q (Prod Q (_root_.Sigma (fun a : A => Fin ((h a).length + 1))))

/-- `S`-automaton recognizing `h(L(aut))` using identity instruction `idTheta`. -/
def sAutHom {Theta : Type v} {A B Q : Type} (aut : SAutomaton Theta A Q)
    (idTheta : Theta) (h : A -> List B) :
    SAutomaton Theta B (HomState Q A h) where
  init st := match st with | Sum.inl q => aut.init q | Sum.inr _ => False
  accept st := match st with | Sum.inl q => aut.accept q | Sum.inr _ => False
  trans st bl t st' := match st, bl, st' with
    | Sum.inl q, none, Sum.inl q' => aut.trans q none t q'
    | Sum.inl q, none, Sum.inr (q', Sigma.mk a k) => k.val = 0 /\ aut.trans q (some a) t q'
    | Sum.inr (q, Sigma.mk a k), some b, Sum.inr (q', Sigma.mk a' k') =>
        q' = q /\ a' = a /\ t = idTheta /\
        exists hk : k.val < (h a).length, k'.val = k.val + 1 /\ b = (h a)[k.val]'hk
    | Sum.inr (q, Sigma.mk a k), none, Sum.inl q' => q' = q /\ k.val = (h a).length /\ t = idTheta
    | _, _, _ => False

private def homEmit {Q A B : Type} (h : A -> List B) : HomState Q A h -> List B
  | Sum.inl _ => [] | Sum.inr (_, Sigma.mk a k) => (h a).drop k.val

private def homBaseQ {Q A B : Type} {h : A -> List B} : HomState Q A h -> Q
  | Sum.inl q => q | Sum.inr (q, _) => q

private theorem sAutHom_sound_steps {Cfg : Type u} {Theta : Type v} {A B Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (idTheta : Theta)
    (hid : forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2) (h : A -> List B) :
    forall (trB : List (Prod (Option B) Theta)) (st1 st2 : HomState Q A h) (c1 c2 : Cfg),
      SAutSteps S (sAutHom aut idTheta h) st1 c1 trB st2 c2 ->
      exists trA : List (Prod (Option A) Theta),
        SAutSteps S aut (homBaseQ st1) c1 trA (homBaseQ st2) c2 /\
        homEmit h st1 ++ (muE (trA.map Prod.fst)).flatMap h = muE (trB.map Prod.fst) ++ homEmit h st2
  | [], _, _, _, _, hst => by
      rw [hst.1, hst.2]; exact Exists.intro [] (And.intro (And.intro rfl rfl) (by simp [muE_nil]))
  | (bl, t) :: rest, st1, st2, c1, c2, hst => by
      cases hst with | intro stMid h0 => cases h0 with | intro cMid hm =>
        cases sAutHom_sound_steps S aut idTheta hid h rest stMid st2 cMid c2 hm.2.2 with | intro trRest htrRest =>
          have hstep : exists trStep : List (Prod (Option A) Theta),
              SAutSteps S aut (homBaseQ st1) c1 trStep (homBaseQ stMid) cMid /\
              homEmit h st1 ++ (muE (trStep.map Prod.fst)).flatMap h = muE [bl] ++ homEmit h stMid := by
            have htr := hm.1
            cases st1 with
            | inl q1 => cases bl with
              | some _ => exact False.elim htr
              | none => cases stMid with
                | inl qm => exact Exists.intro [(none, t)] (And.intro
                    (Exists.intro qm (Exists.intro cMid (And.intro htr (And.intro hm.2.1 (And.intro rfl rfl)))))
                    (by simp [homEmit, muE_cons_none, muE_nil]))
                | inr p => cases p with | mk qm sa => cases sa with | mk a k =>
                    exact Exists.intro [(some a, t)] (And.intro
                      (Exists.intro qm (Exists.intro cMid (And.intro htr.2 (And.intro hm.2.1 (And.intro rfl rfl)))))
                      (by simp [homEmit, muE_cons_none, muE_cons_some, muE_nil, htr.1]))
            | inr p1 => cases p1 with | mk q1 sa1 => cases sa1 with | mk a1 k1 => cases bl with
              | none => cases stMid with
                | inr _ => exact False.elim htr
                | inl qm =>
                    dsimp only [sAutHom] at htr
                    have hq := htr.1; have hkl := htr.2.1; have ht := htr.2.2
                    subst hq; subst ht
                    have hceq : c1 = cMid := (hid c1 cMid).mp hm.2.1; subst hceq
                    exact Exists.intro [] (And.intro (And.intro rfl rfl)
                      (by simp [homEmit, muE_cons_none, muE_nil, hkl]))
              | some b => cases stMid with
                | inl _ => exact False.elim htr
                | inr pMid => cases pMid with | mk qm sa => cases sa with | mk a' k' =>
                    dsimp only [sAutHom] at htr
                    have hq := htr.1; have ha := htr.2.1; have ht := htr.2.2.1
                    have hk := htr.2.2.2.1; have hks := htr.2.2.2.2
                    subst hq; subst ht
                    have hceq : c1 = cMid := (hid c1 cMid).mp hm.2.1; subst hceq
                    refine Exists.intro [] (And.intro (And.intro rfl rfl) ?_)
                    simp only [homEmit, muE_cons_some, muE_nil, List.map_nil, List.flatMap_nil,
                      List.append_nil, List.singleton_append, ha, hks.1, hks.2]
                    exact list_drop_succ (h a1) k1.val hk
          cases hstep with | intro trStep hts =>
            refine Exists.intro (trStep ++ trRest) (And.intro
              ((sAutSteps_append S aut trStep trRest (homBaseQ st1) (homBaseQ st2) c1 c2).mpr
                (Exists.intro (homBaseQ stMid) (Exists.intro cMid (And.intro hts.1 htrRest.1)))) ?_)
            have hmuB : muE (((bl, t) :: rest).map Prod.fst) = muE [bl] ++ muE (rest.map Prod.fst) := by
              rw [List.map_cons, <- List.singleton_append, muE_append]
            have hmuA : muE ((trStep ++ trRest).map Prod.fst) =
                muE (trStep.map Prod.fst) ++ muE (trRest.map Prod.fst) := by
              rw [List.map_append]; exact muE_append _ _
            rw [hmuB, hmuA, List.flatMap_append, <- List.append_assoc, hts.2, List.append_assoc, htrRest.2,
              <- List.append_assoc]

private theorem sAutHom_emit_word {Cfg : Type u} {Theta : Type v} {A B Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (idTheta : Theta)
    (hid : forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2) (h : A -> List B)
    (q : Q) (c : Cfg) (a : A) :
    forall (d k : Nat) (hk : k <= (h a).length), (h a).length - k = d ->
      exists trW : List (Prod (Option B) Theta), muE (trW.map Prod.fst) = (h a).drop k /\
        SAutSteps S (sAutHom aut idTheta h)
          (Sum.inr (q, Sigma.mk a (Fin.mk k (Nat.lt_succ_of_le hk)))) c trW (Sum.inl q) c
  | 0, k, hk, hd => by
      have hkeq : k = (h a).length := by omega
      subst hkeq
      exact Exists.intro [(none, idTheta)] (And.intro (by simp [muE_cons_none, muE_nil])
        (Exists.intro (Sum.inl q) (Exists.intro c (And.intro (And.intro rfl (And.intro rfl rfl))
          (And.intro ((hid c c).mpr rfl) (And.intro rfl rfl))))))
  | d + 1, k, hk, hd => by
      have hlt : k < (h a).length := by omega
      cases sAutHom_emit_word S aut idTheta hid h q c a d (k + 1) hlt (by omega) with | intro trRest htr =>
        refine Exists.intro ((some ((h a)[k]'hlt), idTheta) :: trRest) (And.intro ?_ ?_)
        . rw [List.map_cons, muE_cons_some, htr.1]; exact (list_drop_succ (h a) k hlt).symm
        . exact Exists.intro (Sum.inr (q, Sigma.mk a (Fin.mk (k + 1) (Nat.succ_lt_succ hlt))))
            (Exists.intro c (And.intro (And.intro rfl (And.intro rfl (And.intro rfl
              (Exists.intro hlt (And.intro rfl rfl))))) (And.intro ((hid c c).mpr rfl) htr.2)))

private theorem sAutHom_comp_steps {Cfg : Type u} {Theta : Type v} {A B Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (idTheta : Theta)
    (hid : forall c1 c2 : Cfg, S.m idTheta c1 c2 <-> c1 = c2) (h : A -> List B) :
    forall (trA : List (Prod (Option A) Theta)) (q q' : Q) (c c' : Cfg),
      SAutSteps S aut q c trA q' c' ->
      exists trB : List (Prod (Option B) Theta), muE (trB.map Prod.fst) = (muE (trA.map Prod.fst)).flatMap h /\
        SAutSteps S (sAutHom aut idTheta h) (Sum.inl q) c trB (Sum.inl q') c'
  | [], _, _, _, _, hst => by rw [hst.1, hst.2]; exact Exists.intro [] (And.intro rfl (And.intro rfl rfl))
  | (none, t) :: rest, q, q', c, c', hst => by
      cases hst with | intro qMid h0 => cases h0 with | intro cMid hm =>
        cases sAutHom_comp_steps S aut idTheta hid h rest qMid q' cMid c' hm.2.2 with | intro trRest htr =>
          exact Exists.intro ((none, t) :: trRest)
            (And.intro (by rw [List.map_cons, muE_cons_none, List.map_cons, muE_cons_none]; exact htr.1)
              (Exists.intro (Sum.inl qMid) (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 htr.2)))))
  | (some a, t) :: rest, q, q', c, c', hst => by
      cases hst with | intro qMid h0 => cases h0 with | intro cMid hm =>
        cases sAutHom_emit_word S aut idTheta hid h qMid cMid a (h a).length 0 (Nat.zero_le _) (Nat.sub_zero _) with
        | intro trWord htw =>
            cases sAutHom_comp_steps S aut idTheta hid h rest qMid q' cMid c' hm.2.2 with | intro trRest htr =>
              let trB := (none, t) :: (trWord ++ trRest)
              refine Exists.intro trB (And.intro ?_ ?_)
              . simp only [trB, List.map_cons, muE_cons_none, List.map_append, muE_append,
                  muE_cons_some, List.flatMap_cons]; rw [htw.1, htr.1, List.drop_zero]
              . exact Exists.intro (Sum.inr (qMid, Sigma.mk a (Fin.mk 0 (Nat.zero_lt_succ _))))
                  (Exists.intro cMid (And.intro (And.intro rfl hm.1) (And.intro hm.2.1
                    ((sAutSteps_append S (sAutHom aut idTheta h) trWord trRest _ (Sum.inl q') cMid c').mpr
                      (Exists.intro (Sum.inl qMid) (Exists.intro cMid (And.intro htw.2 htr.2)))))))

/-- Homomorphism image closure of `S`-recognizability when `S` has an identity instruction. -/
theorem srecognizable_hom {Cfg : Type u} {Theta : Type v} {A B : Type}
    [FinAlpha A] [DecidableEq A] (S : StorageType Cfg Theta)
    (hid : HasIdentity S) (h : A -> List B) {L : List A -> Prop}
    (hL : SRecognizable S L) :
    SRecognizable S (fun w : List B => exists u : List A, L u /\ u.flatMap h = w) := by
  cases hid with | intro idTheta hid_spec =>
    cases hL with | intro Q hQ => cases hQ with | intro _ hQ => cases hQ with | intro _ hQ =>
      cases hQ with | intro aut hA =>
        refine Exists.intro (HomState Q A h) (Exists.intro inferInstance (Exists.intro inferInstance
          (Exists.intro (sAutHom aut idTheta h) (fun w => ?_))))
        dsimp only; constructor
        . intro hw; cases hw with | intro u hu =>
            rw [hA u] at hu
            cases hu.1 with | intro q0 h0 => cases h0 with | intro qF h1 =>
              cases h1 with | intro cF h2 => cases h2 with | intro trA ht =>
                cases sAutHom_comp_steps S aut idTheta hid_spec h trA q0 qF S.c_in cF ht.2.2.2 with | intro trB htb =>
                  refine Exists.intro (Sum.inl q0) (Exists.intro (Sum.inl qF) (Exists.intro cF
                    (Exists.intro trB (And.intro ht.1 (And.intro ht.2.1 (And.intro ?_ htb.2))))))
                  rw [htb.1, ht.2.2.1, hu.2]
        . intro ha; cases ha with | intro st0 h0 => cases h0 with | intro stF h1 =>
            cases h1 with | intro cF h2 => cases h2 with | intro trB ht => cases st0 with
              | inr _ => exact False.elim ht.1
              | inl q0 => cases stF with
                | inr _ => exact False.elim ht.2.1
                | inl qF =>
                    cases sAutHom_sound_steps S aut idTheta hid_spec h trB
                      (Sum.inl q0) (Sum.inl qF) S.c_in cF ht.2.2.2 with | intro trA hta =>
                      have hu : L (muE (trA.map Prod.fst)) := (hA _).mpr
                        (Exists.intro q0 (Exists.intro qF (Exists.intro cF (Exists.intro trA
                          (And.intro ht.1 (And.intro ht.2.1 (And.intro rfl hta.1)))))))
                      have heq := hta.2
                      simp only [homEmit, List.nil_append, List.append_nil, ht.2.2.1] at heq
                      exact Exists.intro (muE (trA.map Prod.fst)) (And.intro hu heq)

/-- A storage type `S` has a reset instruction if some `chi` maps every configuration
precisely to `S.c_in` (Section 2.6). -/
def HasReset {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) : Prop :=
  exists chi : Theta, (forall c : Cfg, S.m chi c S.c_in) /\ (forall c c' : Cfg, S.m chi c c' -> c' = S.c_in)

/-- Lemma 2.6 observation: splitting a behavior around a reset instruction `chi`. -/
theorem behaviour_reset_iff {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta)
    {chi : Theta} (hchi1 : forall c : Cfg, S.m chi c S.c_in)
    (hchi2 : forall c c' : Cfg, S.m chi c c' -> c' = S.c_in)
    (b1 b2 : List Theta) :
    Behaviour S (b1 ++ chi :: b2) <-> Behaviour S b1 /\ Behaviour S b2 := by
  unfold Behaviour
  have hsub : forall (r : List Theta) (c0 : Cfg),
      BehaviourChain S c0 (r ++ chi :: b2) -> BehaviourChain S c0 r /\ BehaviourChain S S.c_in b2 := by
    intro r; induction r with
    | nil =>
        intro c0 hr; simp only [List.nil_append, BehaviourChain] at hr
        cases hr with | intro c' hc => rw [hchi2 c0 c' hc.1] at hc; exact And.intro True.intro hc.2
    | cons _ _ ih =>
        intro c0 hr; cases hr with | intro cMid hx =>
          have hx' := ih cMid hx.2; exact And.intro (Exists.intro cMid (And.intro hx.1 hx'.1)) hx'.2
  have hadd : forall (r : List Theta) (c0 : Cfg),
      BehaviourChain S c0 r -> BehaviourChain S S.c_in b2 -> BehaviourChain S c0 (r ++ chi :: b2) := by
    intro r; induction r with
    | nil => intro c0 _ hb2; exact Exists.intro S.c_in (And.intro (hchi1 c0) hb2)
    | cons _ _ ih =>
        intro c0 hr hb2; cases hr with | intro cMid hx =>
          exact Exists.intro cMid (And.intro hx.1 (ih cMid hx.2 hb2))
  constructor
  . intro h; exact hsub b1 S.c_in h
  . intro h; exact hadd b1 S.c_in h.1 h.2

/-- Concatenation of two string languages. -/
def ConcatLang {A : Type} (L1 L2 : List A -> Prop) (w : List A) : Prop :=
  exists u v : List A, L1 u /\ L2 v /\ w = u ++ v

/-- Kleene star of a string language. -/
inductive KleeneStar {A : Type} (L : List A -> Prop) : List A -> Prop where
  | nil : KleeneStar L []
  | cons : forall u v : List A, L u -> KleeneStar L v -> KleeneStar L (u ++ v)

/-- `S`-automaton for `ConcatLang` using reset instruction `chi`. -/
def sAutConcat {Theta : Type v} {A Q1 Q2 : Type}
    (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2) (chi : Theta) :
    SAutomaton Theta A (Sum Q1 Q2) where
  init st := match st with | Sum.inl q1 => a1.init q1 | Sum.inr _ => False
  accept st := match st with | Sum.inl _ => False | Sum.inr q2 => a2.accept q2
  trans st al t st' := match st, al, st' with
    | Sum.inl q1, al, Sum.inl q1' => a1.trans q1 al t q1'
    | Sum.inl q1, none, Sum.inr q2 => a1.accept q1 /\ a2.init q2 /\ t = chi
    | Sum.inr q2, al, Sum.inr q2' => a2.trans q2 al t q2'
    | _, _, _ => False

private theorem sAutSteps_concat_inr {Cfg : Type u} {Theta : Type v} {A Q1 Q2 : Type}
    (S : StorageType Cfg Theta) (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2) (chi : Theta) :
    forall (trace : List (Prod (Option A) Theta)) (q2 : Q2) (st' : Sum Q1 Q2) (c c' : Cfg),
      SAutSteps S (sAutConcat a1 a2 chi) (Sum.inr q2) c trace st' c' <->
        exists q2' : Q2, st' = Sum.inr q2' /\ SAutSteps S a2 q2 c trace q2' c'
  | [], q2, _, _, _ => by
      simp only [SAutSteps]; constructor
      . intro h; exact Exists.intro q2 (And.intro h.1.symm (And.intro rfl h.2))
      . intro h; cases h with | intro _ hm => rw [hm.1, hm.2.1, hm.2.2]; exact And.intro rfl rfl
  | (_, _) :: rest, _, st', _, c' => by
      simp only [SAutSteps]; constructor
      . intro h; cases h with | intro stMid h0 => cases h0 with | intro cMid hm => cases stMid with
          | inl _ => exact False.elim hm.1
          | inr qm => cases (sAutSteps_concat_inr S a1 a2 chi rest qm st' cMid c').mp hm.2.2 with | intro q2' hq =>
              exact Exists.intro q2' (And.intro hq.1
                (Exists.intro qm (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 hq.2)))))
      . intro h; cases h with | intro q2' hq => cases hq.2 with | intro qm h0 => cases h0 with | intro cMid hm =>
          exact Exists.intro (Sum.inr qm) (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1
            ((sAutSteps_concat_inr S a1 a2 chi rest qm st' cMid c').mpr (Exists.intro q2' (And.intro hq.1 hm.2.2))))))

private theorem sAutSteps_concat_inl {Cfg : Type u} {Theta : Type v} {A Q1 Q2 : Type}
    (S : StorageType Cfg Theta) (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2)
    (chi : Theta) (hchi : forall c c' : Cfg, S.m chi c c' -> c' = S.c_in) :
    forall (trace : List (Prod (Option A) Theta)) (q1 : Q1) (q2F : Q2) (c cF : Cfg),
      SAutSteps S (sAutConcat a1 a2 chi) (Sum.inl q1) c trace (Sum.inr q2F) cF ->
      exists t1 t2 : List (Prod (Option A) Theta), exists (q1F : Q1) (q2I : Q2) (c1 : Cfg),
        trace = t1 ++ [(none, chi)] ++ t2 /\ a1.accept q1F /\ a2.init q2I /\
        SAutSteps S a1 q1 c t1 q1F c1 /\ SAutSteps S a2 q2I S.c_in t2 q2F cF
  | [], _, _, _, _, h => by cases h.1
  | (al, t) :: rest, q1, q2F, c, cF, h => by
      cases h with | intro stMid h0 => cases h0 with | intro cMid hm => cases stMid with
        | inl qm =>
            cases sAutSteps_concat_inl S a1 a2 chi hchi rest qm q2F cMid cF hm.2.2 with
            | intro t1 h0 => cases h0 with | intro t2 h1 => cases h1 with | intro q1F h2 =>
                cases h2 with | intro q2I h3 => cases h3 with | intro c1 h4 =>
                  exact Exists.intro ((al, t) :: t1) (Exists.intro t2 (Exists.intro q1F (Exists.intro q2I
                    (Exists.intro c1 (And.intro (by simp [h4.1]) (And.intro h4.2.1 (And.intro h4.2.2.1
                      (And.intro (Exists.intro qm (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 h4.2.2.2.1))))
                        h4.2.2.2.2))))))))
        | inr q2I => cases al with
          | some _ => exact False.elim hm.1
          | none =>
              have htr := hm.1; dsimp only [sAutConcat] at htr; have ht := htr.2.2
              have hceq : cMid = S.c_in := by
                have hm2 := hm.2.1; rw [ht] at hm2; exact hchi c cMid hm2
              subst hceq
              cases (sAutSteps_concat_inr S a1 a2 chi rest q2I (Sum.inr q2F) S.c_in cF).mp hm.2.2 with
              | intro q2F' hq =>
                  cases Sum.inr.inj hq.1
                  exact Exists.intro [] (Exists.intro rest (Exists.intro q1 (Exists.intro q2I
                    (Exists.intro c (And.intro (by rw [ht]; rfl) (And.intro htr.1 (And.intro htr.2.1
                      (And.intro (And.intro rfl rfl) hq.2))))))))

private theorem sAutSteps_concat_lift1 {Cfg : Type u} {Theta : Type v} {A Q1 Q2 : Type}
    (S : StorageType Cfg Theta) (a1 : SAutomaton Theta A Q1) (a2 : SAutomaton Theta A Q2) (chi : Theta) :
    forall (trace : List (Prod (Option A) Theta)) (q1 q1' : Q1) (c c' : Cfg),
      SAutSteps S a1 q1 c trace q1' c' ->
      SAutSteps S (sAutConcat a1 a2 chi) (Sum.inl q1) c trace (Sum.inl q1') c'
  | [], _, _, _, _, h => And.intro (congrArg Sum.inl h.1) h.2
  | (_, _) :: rest, _, q1', _, c', h =>
      Exists.intro (Sum.inl h.choose) (Exists.intro h.choose_spec.choose
        (And.intro h.choose_spec.choose_spec.1 (And.intro h.choose_spec.choose_spec.2.1
          (sAutSteps_concat_lift1 S a1 a2 chi rest _ q1' _ c' h.choose_spec.choose_spec.2.2))))

/-- Lemma 2.6(1): if `S` has a reset instruction, `S-REC` is closed under concatenation. -/
theorem lem2_6_reset_concat {Cfg : Type u} {Theta : Type v} {A : Type}
    (S : StorageType Cfg Theta) (hres : HasReset S) {L1 L2 : List A -> Prop}
    (h1 : SRecognizable S L1) (h2 : SRecognizable S L2) :
    SRecognizable S (ConcatLang L1 L2) := by
  cases hres with | intro chi hchi =>
    cases h1 with | intro Q1 hQ1 => cases hQ1 with | intro _ hQ1 => cases hQ1 with | intro _ hQ1 =>
      cases hQ1 with | intro a1 hL1 =>
        cases h2 with | intro Q2 hQ2 => cases hQ2 with | intro _ hQ2 => cases hQ2 with | intro _ hQ2 =>
          cases hQ2 with | intro a2 hL2 =>
            refine Exists.intro (Sum Q1 Q2) (Exists.intro inferInstance (Exists.intro inferInstance
              (Exists.intro (sAutConcat a1 a2 chi) (fun w => ?_))))
            constructor
            . intro hw; cases hw with | intro u hu => cases hu with | intro v hv =>
                cases (hL1 u).mp hv.1 with | intro q1I h0 => cases h0 with | intro q1F h1 =>
                  cases h1 with | intro c1F h2 => cases h2 with | intro t1 ht1 =>
                    cases (hL2 v).mp hv.2.1 with | intro q2I h3 => cases h3 with | intro q2F h4 =>
                      cases h4 with | intro c2F h5 => cases h5 with | intro t2 ht2 =>
                        refine Exists.intro (Sum.inl q1I) (Exists.intro (Sum.inr q2F) (Exists.intro c2F
                          (Exists.intro (t1 ++ [(none, chi)] ++ t2)
                            (And.intro ht1.1 (And.intro ht2.2.1 (And.intro ?_ ?_))))))
                        . simp only [List.map_append, muE_append, List.map_singleton, muE_cons_none, muE_nil]
                          rw [ht1.2.2.1, ht2.2.2.1, List.append_nil, hv.2.2]
                        . rw [List.append_assoc]
                          refine (sAutSteps_append S (sAutConcat a1 a2 chi) t1 ([(none, chi)] ++ t2)
                              (Sum.inl q1I) (Sum.inr q2F) S.c_in c2F).mpr
                            (Exists.intro (Sum.inl q1F) (Exists.intro c1F
                              (And.intro (sAutSteps_concat_lift1 S a1 a2 chi t1 q1I q1F S.c_in c1F ht1.2.2.2) ?_)))
                          exact Exists.intro (Sum.inr q2I) (Exists.intro S.c_in
                            (And.intro (And.intro ht1.2.1 (And.intro ht2.1 rfl)) (And.intro (hchi.1 c1F)
                              ((sAutSteps_concat_inr S a1 a2 chi t2 q2I (Sum.inr q2F) S.c_in c2F).mpr
                                (Exists.intro q2F (And.intro rfl ht2.2.2.2))))))
            . intro ha; cases ha with | intro st0 h0 => cases h0 with | intro stF h1 =>
                cases h1 with | intro cF h2 => cases h2 with | intro trace ht => cases st0 with
                  | inr _ => exact False.elim ht.1
                  | inl q1I => cases stF with
                    | inl _ => exact False.elim ht.2.1
                    | inr q2F =>
                        cases sAutSteps_concat_inl S a1 a2 chi hchi.2 trace q1I q2F S.c_in cF ht.2.2.2 with
                        | intro t1 h0 => cases h0 with | intro t2 h1 => cases h1 with | intro q1F h2 =>
                            cases h2 with | intro q2I h3 => cases h3 with | intro c1F h4 =>
                              refine Exists.intro (muE (t1.map Prod.fst))
                                (Exists.intro (muE (t2.map Prod.fst)) (And.intro ?_ (And.intro ?_ ?_)))
                              . exact (hL1 _).mpr (Exists.intro q1I (Exists.intro q1F (Exists.intro c1F
                                  (Exists.intro t1 (And.intro ht.1 (And.intro h4.2.1 (And.intro rfl h4.2.2.2.1)))))))
                              . exact (hL2 _).mpr (Exists.intro q2I (Exists.intro q2F (Exists.intro cF
                                  (Exists.intro t2 (And.intro h4.2.2.1
                                    (And.intro ht.2.1 (And.intro rfl h4.2.2.2.2)))))))
                              . rw [<- ht.2.2.1, h4.1]
                                simp only [List.map_append, muE_append, List.map_singleton,
                                  muE_cons_none, muE_nil, List.append_nil]

/-- `S`-automaton for `KleeneStar` using reset instruction `chi`. -/
def sAutStar {Theta : Type v} {A Q : Type} (aut : SAutomaton Theta A Q) (chi : Theta) :
    SAutomaton Theta A (Option Q) where
  init st := st = none
  accept st := st = none
  trans st al t st' := match st, al, st' with
    | none, none, some q0 => aut.init q0 /\ t = chi
    | some q, al, some q' => aut.trans q al t q'
    | some qF, none, none => aut.accept qF /\ t = chi
    | _, _, _ => False

private theorem sAutSteps_star_lift {Cfg : Type u} {Theta : Type v} {A Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (chi : Theta) :
    forall (trace : List (Prod (Option A) Theta)) (q q' : Q) (c c' : Cfg),
      SAutSteps S aut q c trace q' c' -> SAutSteps S (sAutStar aut chi) (some q) c trace (some q') c'
  | [], _, _, _, _, h => And.intro (congrArg some h.1) h.2
  | (_, _) :: rest, _, q', _, c', h =>
      Exists.intro (some h.choose) (Exists.intro h.choose_spec.choose
        (And.intro h.choose_spec.choose_spec.1 (And.intro h.choose_spec.choose_spec.2.1
          (sAutSteps_star_lift S aut chi rest _ q' _ c' h.choose_spec.choose_spec.2.2))))

private theorem sAutSteps_star_some_sound {Cfg : Type u} {Theta : Type v} {A Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (chi : Theta)
    (hchi : forall c c' : Cfg, S.m chi c c' -> c' = S.c_in) :
    forall (trace : List (Prod (Option A) Theta)) (q : Q) (c cF : Cfg),
      SAutSteps S (sAutStar aut chi) (some q) c trace none cF ->
      exists t1 t2 : List (Prod (Option A) Theta), exists (qF : Q) (cMid : Cfg),
        trace = t1 ++ [(none, chi)] ++ t2 /\ aut.accept qF /\
        SAutSteps S aut q c t1 qF cMid /\ SAutSteps S (sAutStar aut chi) none S.c_in t2 none cF
  | [], _, _, _, h => by cases h.1
  | (al, t) :: rest, q, c, cF, h => by
      cases h with | intro stMid h0 => cases h0 with | intro cMid hm => cases stMid with
        | none => cases al with
          | some _ => exact False.elim hm.1
          | none =>
              have htr := hm.1; dsimp only [sAutStar] at htr; have ht := htr.2
              have hceq : cMid = S.c_in := by
                have hm2 := hm.2.1; rw [ht] at hm2; exact hchi c cMid hm2
              subst hceq
              exact Exists.intro [] (Exists.intro rest (Exists.intro q (Exists.intro c
                (And.intro (by rw [ht]; rfl) (And.intro htr.1 (And.intro (And.intro rfl rfl) hm.2.2))))))
        | some qm =>
            cases sAutSteps_star_some_sound S aut chi hchi rest qm cMid cF hm.2.2 with
            | intro t1 h0 => cases h0 with | intro t2 h1 => cases h1 with | intro qF h2 =>
                cases h2 with | intro c1 h3 =>
                  exact Exists.intro ((al, t) :: t1) (Exists.intro t2 (Exists.intro qF (Exists.intro c1
                    (And.intro (by simp [h3.1]) (And.intro h3.2.1 (And.intro
                      (Exists.intro qm (Exists.intro cMid (And.intro hm.1 (And.intro hm.2.1 h3.2.2.1))))
                      h3.2.2.2))))))

private theorem sAutSteps_star_none_sound {Cfg : Type u} {Theta : Type v} {A Q : Type}
    (S : StorageType Cfg Theta) (aut : SAutomaton Theta A Q) (chi : Theta)
    (hchi : forall c c' : Cfg, S.m chi c c' -> c' = S.c_in) :
    forall (n : Nat) (trace : List (Prod (Option A) Theta)) (c cF : Cfg),
      trace.length <= n -> SAutSteps S (sAutStar aut chi) none c trace none cF ->
      KleeneStar (SAutomaton.lang S aut) (muE (trace.map Prod.fst))
  | _, [], _, _, _, _ => by rw [List.map_nil, muE_nil]; exact KleeneStar.nil
  | 0, _ :: _, _, _, hlen, _ => by simp at hlen
  | n + 1, (al, t) :: rest, c, cF, hlen, hst => by
      cases hst with | intro stMid h0 => cases h0 with | intro cMid hm => cases al with
        | some _ => cases stMid <;> exact False.elim hm.1
        | none => cases stMid with
          | none => exact False.elim hm.1
          | some q0 =>
              have htr := hm.1; dsimp only [sAutStar] at htr; have ht := htr.2
              have hceq : cMid = S.c_in := by
                have hm2 := hm.2.1; rw [ht] at hm2; exact hchi c cMid hm2
              subst hceq
              cases sAutSteps_star_some_sound S aut chi hchi rest q0 S.c_in cF hm.2.2 with
              | intro t1 h1 => cases h1 with | intro t2 h2 => cases h2 with | intro qF h3 =>
                  cases h3 with | intro c1 h4 =>
                    have hlen2 : t2.length <= n := by
                      have hrl : rest.length <= n := Nat.le_of_succ_le_succ hlen; rw [h4.1] at hrl
                      simp only [List.length_append, List.length_cons, List.length_nil] at hrl; omega
                    have hk2 := sAutSteps_star_none_sound S aut chi hchi n t2 S.c_in cF hlen2 h4.2.2.2
                    have hl1 : aut.lang S (muE (t1.map Prod.fst)) :=
                      Exists.intro q0 (Exists.intro qF (Exists.intro c1 (Exists.intro t1
                        (And.intro htr.1 (And.intro h4.2.1 (And.intro rfl h4.2.2.1))))))
                    have hmu : muE (((none, t) :: rest).map Prod.fst) =
                        muE (t1.map Prod.fst) ++ muE (t2.map Prod.fst) := by
                      rw [List.map_cons, muE_cons_none, h4.1, List.map_append, List.map_append,
                        muE_append, muE_append, List.map_singleton, muE_cons_none, muE_nil, List.append_nil]
                    rw [hmu]; exact KleeneStar.cons _ _ hl1 hk2

/-- Lemma 2.6(2): if `S` has a reset instruction, `S-REC` is closed under Kleene star. -/
theorem lem2_6_reset_star {Cfg : Type u} {Theta : Type v} {A : Type}
    (S : StorageType Cfg Theta) (hres : HasReset S) {L : List A -> Prop}
    (hL : SRecognizable S L) :
    SRecognizable S (KleeneStar L) := by
  cases hres with | intro chi hchi =>
    cases hL with | intro Q hQ => cases hQ with | intro _ hQ => cases hQ with | intro _ hQ =>
      cases hQ with | intro aut hA =>
        refine Exists.intro (Option Q) (Exists.intro inferInstance (Exists.intro inferInstance
          (Exists.intro (sAutStar aut chi) (fun w => ?_))))
        constructor
        . intro hw; induction hw with
          | nil => exact Exists.intro none (Exists.intro none (Exists.intro S.c_in (Exists.intro []
              (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))))
          | cons u v hu _ ih =>
              cases (hA u).mp hu with | intro q0 h0 => cases h0 with | intro qF h1 =>
                cases h1 with | intro c1 h2 => cases h2 with | intro t1 ht1 =>
                  cases ih with | intro st0 h3 => cases h3 with | intro stF h4 =>
                    cases h4 with | intro c2 h5 => cases h5 with | intro t2 ht2 =>
                      have hst0 := ht2.1; have hstF := ht2.2.1; dsimp only [sAutStar] at hst0 hstF
                      subst hst0; subst hstF
                      let tr := (none, chi) :: (t1 ++ ([(none, chi)] ++ t2))
                      refine Exists.intro none (Exists.intro none (Exists.intro c2 (Exists.intro tr
                        (And.intro rfl (And.intro rfl (And.intro ?_ ?_))))))
                      . simp only [tr, List.map_cons, muE_cons_none, List.map_append,
                          muE_append, List.map_nil, muE_nil]; rw [ht1.2.2.1, ht2.2.2.1]; simp
                      . refine Exists.intro (some q0) (Exists.intro S.c_in
                          (And.intro (And.intro ht1.1 rfl) (And.intro (hchi.1 S.c_in) ?_)))
                        refine (sAutSteps_append S (sAutStar aut chi) t1 ([(none, chi)] ++ t2)
                            (some q0) none S.c_in c2).mpr
                          (Exists.intro (some qF) (Exists.intro c1
                            (And.intro (sAutSteps_star_lift S aut chi t1 q0 qF S.c_in c1 ht1.2.2.2) ?_)))
                        exact Exists.intro none (Exists.intro S.c_in
                          (And.intro (And.intro ht1.2.1 rfl) (And.intro (hchi.1 c1) ht2.2.2.2)))
        . intro ha; cases ha with | intro st0 h0 => cases h0 with | intro stF h1 =>
            cases h1 with | intro cF h2 => cases h2 with | intro trace ht =>
              have hst0 := ht.1; have hstF := ht.2.1; dsimp only [sAutStar] at hst0 hstF
              subst hst0; subst hstF; rw [<- ht.2.2.1]
              have hk := sAutSteps_star_none_sound S aut chi hchi.2 trace.length trace S.c_in cF
                (Nat.le_refl _) ht.2.2.2
              have hsub : forall x : List A, KleeneStar (SAutomaton.lang S aut) x -> KleeneStar L x := by
                intro x hx; induction hx with
                | nil => exact KleeneStar.nil
                | cons u v hu _ ih => exact KleeneStar.cons u v ((hA u).mpr hu) ih
              exact hsub _ hk

/-! ## Section 2: BET Theorems for `MSOL(S, A)` and Boolean Closure (Section 6) -/

/-- Coincidence lemma for `MSOL(S, A)`: `evalMSOS` depends only on free variables. -/
theorem evalMSOS_congr_free {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g) :
    forall (phi : MSOSSFormula S A) {rho1 rho2 : Valuation g},
      (forall x, Membership.mem (FreeFS phi) x -> rho1.fn x = rho2.fn x) ->
      (forall X, Membership.mem (FreeSS phi) X -> forall u, rho1.fs X u <-> rho2.fs X u) ->
      (evalMSOS g d rho1 phi <-> evalMSOS g d rho2 phi)
  | .edge _ x y, _, _, hf, _ => by
      have hx := hf x List.mem_cons_self; have hy := hf y (List.mem_cons_of_mem x List.mem_cons_self)
      simp only [evalMSOS, hx, hy]
  | .memComp x X, _, _, hf, hs => by
      have hx := hf x List.mem_cons_self; have hX := hs X List.mem_cons_self
      simp only [evalMSOS, hx]; exact exists_congr (fun y => and_congr (hX y) Iff.rfl)
  | .next _ x y, _, _, hf, _ => by
      have hx := hf x List.mem_cons_self; have hy := hf y (List.mem_cons_of_mem x List.mem_cons_self)
      simp only [evalMSOS, hx, hy]
  | .neg phi, _, _, hf, hs => not_congr (evalMSOS_congr_free d phi hf hs)
  | .disj phi psi, _, _, hf, hs =>
      or_congr (evalMSOS_congr_free d phi (fun x hx => hf x (List.mem_append_left _ hx))
          (fun X hX => hs X (List.mem_append_left _ hX)))
        (evalMSOS_congr_free d psi (fun x hx => hf x (List.mem_append_right _ hx))
          (fun X hX => hs X (List.mem_append_right _ hX)))
  | .exNode x phi, _, _, hf, hs => by
      simp only [evalMSOS]; refine exists_congr (fun u => evalMSOS_congr_free d phi ?_ hs)
      intro z hz; simp only [Valuation.updN]; by_cases hzx : z = x
      . simp [hzx]
      . simp only [hzx, ite_false]; exact hf z (List.mem_filter.mpr (And.intro hz (by simp [hzx])))
  | .exSet X phi, _, _, hf, hs => by
      simp only [evalMSOS]; refine exists_congr (fun U => evalMSOS_congr_free d phi hf ?_)
      intro Z hZ u; simp only [Valuation.updS]; by_cases hZX : Z = X
      . simp [hZX]
      . simp only [hZX, ite_false]; exact hs Z (List.mem_filter.mpr (And.intro hZ (by simp [hZX]))) u

/-- Closed `MSOL(S, A)` formulas evaluate identically under every valuation. -/
theorem evalClosedMSOS_iff {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g)
    {phi : MSOSSFormula S A} (hcl : ClosedMSOS phi) (rho : Valuation g) :
    evalMSOS g d rho phi <-> evalClosedMSOS phi g d :=
  evalMSOS_congr_free d phi
    (fun x hx => by rw [hcl.1] at hx; exact nomatch hx)
    (fun X hX => by rw [hcl.2] at hX; exact nomatch hX)

private def pairOfConsec_iso_decomp {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d1 d2 : StringLikeDecomp S A g)
    (huniq : forall u : g.V, (d1.comp u).val = (d2.comp u).val)
    (i : Fin d1.n) (i' : Fin d2.n) (hi : i.val = i'.val) :
    GraphIso (pairOfConsec d1 i) (pairOfConsec d2 i') where
  toFun u := Subtype.mk u.1 (by
    cases u.2 with
    | inl h1 => exact Or.inl (by rw [<- hi, <- huniq]; exact h1)
    | inr h2 => exact Or.inr (by rw [<- hi, <- huniq]; exact h2))
  invFun v := Subtype.mk v.1 (by
    cases v.2 with
    | inl h1 => exact Or.inl (by rw [hi, huniq]; exact h1)
    | inr h2 => exact Or.inr (by rw [hi, huniq]; exact h2))
  left_inv _ := rfl; right_inv _ := rfl; map_edge _ _ _ := Iff.rfl; map_label _ := rfl

/-- `evalMSOS` does not depend on the choice of `StringLikeDecomp` for `g`. -/
theorem evalClosedMSOS_unique_decomp {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d1 d2 : StringLikeDecomp S A g) :
    forall (phi : MSOSSFormula S A) (rho : Valuation g),
      evalMSOS g d1 rho phi <-> evalMSOS g d2 rho phi := by
  have huniq := stringLike_decomp_unique d1 d2
  intro phi; induction phi with
  | edge _ _ _ => intro _; exact Iff.rfl
  | memComp x X =>
      intro rho; simp only [evalMSOS]
      exact exists_congr (fun y => and_congr Iff.rfl (Iff.intro
        (fun heq => Fin.ext ((huniq.2.2 _).symm.trans ((congrArg Fin.val heq).trans (huniq.2.2 y))))
        (fun heq => Fin.ext ((huniq.2.2 _).trans ((congrArg Fin.val heq).trans (huniq.2.2 y).symm)))))
  | next t x y =>
      intro rho; simp only [evalMSOS]; constructor
      . intro h; cases h with | intro i hi =>
          let i' : Fin d2.n := Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt huniq.1)
          refine Exists.intro i' (And.intro ((huniq.2.2 _).symm.trans hi.1)
            (And.intro ((huniq.2.2 _).symm.trans hi.2.1) ?_))
          exact (graphIso_evalClosed_iff (pairOfConsec_iso_decomp d1 d2 huniq.2.2 i i' rfl)
            (S.inst_closed t)).mp hi.2.2
      . intro h; cases h with | intro i' hi =>
          let i : Fin d1.n := Fin.mk i'.val (Nat.lt_of_lt_of_eq i'.isLt huniq.1.symm)
          refine Exists.intro i (And.intro ((huniq.2.2 _).trans hi.1)
            (And.intro ((huniq.2.2 _).trans hi.2.1) ?_))
          exact (graphIso_evalClosed_iff (pairOfConsec_iso_decomp d2 d1 (fun u => (huniq.2.2 u).symm) i' i rfl)
            (S.inst_closed t)).mp hi.2.2
  | neg _ ih => intro rho; exact not_congr (ih rho)
  | disj _ _ ih1 ih2 => intro rho; exact or_congr (ih1 rho) (ih2 rho)
  | exNode x _ ih => intro rho; exact exists_congr (fun u => ih (rho.updN x u))
  | exSet X _ ih => intro rho; exact exists_congr (fun U => ih (rho.updS X U))

/-- Closed tautology formula in `MSOL(S, A)`. -/
def trueMSOS {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) : MSOSSFormula S A :=
  .neg (.exNode 0 (.edge none 0 0))

/-- Closed contradiction formula in `MSOL(S, A)`. -/
def falseMSOS {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) : MSOSSFormula S A :=
  .exNode 0 (.edge none 0 0)

/-- `trueMSOS` is closed. -/
theorem closed_trueMSOS {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) :
    ClosedMSOS (trueMSOS S A) := by simp [ClosedMSOS, trueMSOS, FreeFS, FreeSS]

/-- `falseMSOS` is closed. -/
theorem closed_falseMSOS {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) :
    ClosedMSOS (falseMSOS S A) := by simp [ClosedMSOS, falseMSOS, FreeFS, FreeSS]

/-- Semantic evaluation of `trueMSOS`. -/
@[simp]
theorem evalMSOS_trueMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g) (rho : Valuation g) :
    evalMSOS g d rho (trueMSOS S A) <-> True := by
  simp only [trueMSOS, evalMSOS, iff_true]; intro h; cases h with | intro u hu => exact g.loopless u _ hu

/-- Semantic evaluation of `falseMSOS`. -/
@[simp]
theorem evalMSOS_falseMSOS {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g) (rho : Valuation g) :
    evalMSOS g d rho (falseMSOS S A) <-> False := by
  simp only [falseMSOS, evalMSOS, iff_false]; intro h; cases h with | intro u hu => exact g.loopless u _ hu

/-- Semantic evaluation of `conjMSOS`. -/
@[simp]
theorem evalMSOS_conj {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g) (rho : Valuation g)
    (phi psi : MSOSSFormula S A) :
    evalMSOS g d rho (conjMSOS phi psi) <-> (evalMSOS g d rho phi /\ evalMSOS g d rho psi) := by
  simp only [conjMSOS, evalMSOS, not_or]; constructor
  . intro h; exact And.intro (Classical.not_not.mp h.1) (Classical.not_not.mp h.2)
  . intro h; exact And.intro (fun hn => hn h.1) (fun hn => hn h.2)

/-- Closedness preservation for `conjMSOS` in `MSOL(S, A)`. -/
theorem closedMSOS_conj {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {phi psi : MSOSSFormula S A} (h1 : ClosedMSOS phi) (h2 : ClosedMSOS psi) :
    ClosedMSOS (conjMSOS phi psi) := by simp [ClosedMSOS, conjMSOS, FreeFS, FreeSS, h1.1, h1.2, h2.1, h2.2]

/-- Closedness preservation for `disj` in `MSOL(S, A)`. -/
theorem closedMSOS_disj {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {phi psi : MSOSSFormula S A} (h1 : ClosedMSOS phi) (h2 : ClosedMSOS psi) :
    ClosedMSOS (.disj phi psi) := by simp [ClosedMSOS, FreeFS, FreeSS, h1.1, h1.2, h2.1, h2.2]

/-- Translation from `MSOL({*}, Ae x Theta)` to `MSOL(S, A)` (Lemma 6.1). -/
def regToMSOS {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) :
    MSOFormula Unit (Prod (Option A) S.Theta) -> MSOSSFormula S A
  | .lab () _ => trueMSOS S A
  | .edge (a, t) x y => conjMSOS (.edge a x y) (.next t x y)
  | .mem x X => .memComp x X
  | .neg phi => .neg (regToMSOS S A phi)
  | .disj phi psi => .disj (regToMSOS S A phi) (regToMSOS S A psi)
  | .exNode x phi => .exNode x (regToMSOS S A phi)
  | .exSet X phi => .exSet X (regToMSOS S A phi)

private theorem freeF_regToMSOS_sub {Sigma Gamma A : Type} (S : MSOStorageType Sigma Gamma) :
    forall (phi : MSOFormula Unit (Prod (Option A) S.Theta)) (z : FVar),
      Membership.mem (FreeFS (regToMSOS S A phi)) z -> Membership.mem (FreeF phi) z
  | .lab () _, _, h => by simp [regToMSOS, trueMSOS, FreeFS] at h
  | .edge (_, _) _ _, _, h => by
      simp only [regToMSOS, conjMSOS, FreeFS, List.mem_append] at h
      cases h with
      | inl h1 => exact h1
      | inr h2 => exact h2
  | .mem _ _, _, h => h
  | .neg phi, z, h => freeF_regToMSOS_sub S phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeF_regToMSOS_sub S phi z h1)
      | inr h2 => exact List.mem_append_right _ (freeF_regToMSOS_sub S psi z h2)
  | .exNode _ phi, z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeF_regToMSOS_sub S phi z hm.1) hm.2)
  | .exSet _ phi, z, h => freeF_regToMSOS_sub S phi z h

private theorem freeS_regToMSOS_sub {Sigma Gamma A : Type} (S : MSOStorageType Sigma Gamma) :
    forall (phi : MSOFormula Unit (Prod (Option A) S.Theta)) (Z : SVar),
      Membership.mem (FreeSS (regToMSOS S A phi)) Z -> Membership.mem (FreeS phi) Z
  | .lab () _, _, h => by simp [regToMSOS, trueMSOS, FreeSS] at h
  | .edge (_, _) _ _, _, h => by simp [regToMSOS, conjMSOS, FreeSS] at h
  | .mem _ _, _, h => h
  | .neg phi, Z, h => freeS_regToMSOS_sub S phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeS_regToMSOS_sub S phi Z h1)
      | inr h2 => exact List.mem_append_right _ (freeS_regToMSOS_sub S psi Z h2)
  | .exNode _ phi, Z, h => freeS_regToMSOS_sub S phi Z h
  | .exSet _ phi, Z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeS_regToMSOS_sub S phi Z hm.1) hm.2)

/-- `regToMSOS` preserves closedness. -/
theorem closed_regToMSOS {Sigma Gamma A : Type} (S : MSOStorageType Sigma Gamma)
    {phi : MSOFormula Unit (Prod (Option A) S.Theta)} (hcl : Closed phi) :
    ClosedMSOS (regToMSOS S A phi) := by
  constructor
  . apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have := freeF_regToMSOS_sub S phi z hz; rw [hcl.1] at this; exact nomatch this
  . apply List.eq_nil_iff_forall_not_mem.mpr; intro Z hZ
    have := freeS_regToMSOS_sub S phi Z hZ; rw [hcl.2] at this; exact nomatch this

private noncomputable def behTraceWord {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (bs : List S.Theta) (hlen : bs.length = d.n) :
    List (Prod (Option A) S.Theta) :=
  (List.finRange d.n).map (fun i =>
    (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
     bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)))

private theorem behTraceWord_length {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (bs : List S.Theta) (hlen : bs.length = d.n) :
    (behTraceWord d bs hlen).length = d.n := by simp [behTraceWord]

private def ValRel {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g)
    (bs : List S.Theta) (hlen : bs.length = d.n)
    (rho : Valuation (edGr (behTraceWord d bs hlen))) (rho' : Valuation g) : Prop :=
  (forall x, (d.comp (rho'.fn x)).val = (rho.fn x).val) /\
  (forall X (i : Fin (d.n + 1)),
    (exists u : g.V, rho'.fs X u /\ (d.comp u).val = i.val) <->
      rho.fs X (Fin.mk i.val (by rw [behTraceWord_length]; exact i.isLt)))

private theorem valRel_updN {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} {d : StringLikeDecomp S A g}
    {bs : List S.Theta} {hlen : bs.length = d.n}
    {rho : Valuation (edGr (behTraceWord d bs hlen))} {rho' : Valuation g}
    (hv : ValRel d bs hlen rho rho') (x : FVar) (k : (edGr (behTraceWord d bs hlen)).V)
    (u : g.V) (hu : (d.comp u).val = k.val) :
    ValRel d bs hlen (rho.updN x k) (rho'.updN x u) := by
  refine And.intro (fun z => ?_) hv.2; simp only [Valuation.updN]
  by_cases hz : z = x
  . subst hz; simp [hu]
  . simp [hz, hv.1 z]

private theorem valRel_updS_fwd {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} {d : StringLikeDecomp S A g}
    {bs : List S.Theta} {hlen : bs.length = d.n}
    {rho : Valuation (edGr (behTraceWord d bs hlen))} {rho' : Valuation g}
    (hv : ValRel d bs hlen rho rho') (X : SVar)
    (U : (edGr (behTraceWord d bs hlen)).V -> Prop) :
    ValRel d bs hlen (rho.updS X U)
      (rho'.updS X (fun u => U (Fin.mk (d.comp u).val
        (Nat.lt_of_lt_of_eq (d.comp u).isLt (congrArg Nat.succ (behTraceWord_length d bs hlen).symm))))) := by
  refine And.intro hv.1 (fun Z i => ?_); simp only [Valuation.updS]; by_cases hZ : Z = X
  . subst hZ; simp only [ite_true]
    have hfin : forall u : g.V, (d.comp u).val = i.val ->
        Fin.mk (d.comp u).val
          (Nat.lt_of_lt_of_eq (d.comp u).isLt (congrArg Nat.succ (behTraceWord_length d bs hlen).symm)) =
        Fin.mk i.val (by rw [behTraceWord_length]; exact i.isLt) := fun _ heq => Fin.ext heq
    constructor
    . intro h; cases h with | intro u hu => exact Eq.mp (congrArg U (hfin u hu.2)) hu.1
    . intro hUi; cases d.comp_nonempty i with | intro u hu =>
        exact Exists.intro u (And.intro (Eq.mpr (congrArg U (hfin u (congrArg Fin.val hu))) hUi) (congrArg Fin.val hu))
  . simp only [hZ, ite_false]; exact hv.2 Z i

private theorem valRel_updS_bwd {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} {d : StringLikeDecomp S A g}
    {bs : List S.Theta} {hlen : bs.length = d.n}
    {rho : Valuation (edGr (behTraceWord d bs hlen))} {rho' : Valuation g}
    (hv : ValRel d bs hlen rho rho') (X : SVar) (U' : g.V -> Prop) :
    ValRel d bs hlen
      (rho.updS X (fun k => exists u : g.V, U' u /\ (d.comp u).val = k.val)) (rho'.updS X U') := by
  refine And.intro hv.1 (fun Z i => ?_); simp only [Valuation.updS]
  by_cases hZ : Z = X
  . subst hZ; simp only [ite_true]
  . simp only [hZ, ite_false]; exact hv.2 Z i

private theorem valRel_default {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (Sum Gamma (Option A))} (d : StringLikeDecomp S A g)
    (bs : List S.Theta) (hlen : bs.length = d.n) :
    let u0 := Classical.choose (d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)))
    ValRel d bs hlen
      { fn := fun _ => Fin.mk 0 (Nat.zero_lt_succ (behTraceWord d bs hlen).length), fs := fun _ _ => False }
      { fn := fun _ => u0, fs := fun _ _ => False } := by
  intro u0
  exact And.intro (fun _ => congrArg Fin.val
    (Classical.choose_spec (d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n))))) (fun _ _ => by simp)

private theorem lem6_1_eval_iff {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma) {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (bs : List S.Theta) (hbeh : BehavioursOnGraph S g d bs) :
    forall (phi : MSOFormula Unit (Prod (Option A) S.Theta))
      (rho : Valuation (edGr (behTraceWord d bs hbeh.1))) (rho' : Valuation g),
      ValRel d bs hbeh.1 rho rho' ->
      (eval (edGr (behTraceWord d bs hbeh.1)) rho phi <-> evalMSOS g d rho' (regToMSOS S A phi))
  | .lab () _, _, _, _ => by simp only [eval, regToMSOS, evalMSOS_trueMSOS]
  | .edge (a, t) x y, rho, rho', hv => by
      letI := S.decTheta
      simp only [eval, edGr, FinGraph.stringGraph, regToMSOS, evalMSOS_conj, evalMSOS]
      have hlen : (behTraceWord d bs hbeh.1).length = d.n := behTraceWord_length d bs hbeh.1
      constructor
      . intro hed; cases hed with | intro hlt h0 => cases h0 with | intro hxy heq =>
          have hlt_n : (d.comp (rho'.fn x)).val < d.n := by rw [hv.1 x]; exact Nat.lt_of_lt_of_eq hlt hlen
          have hyx : (d.comp (rho'.fn y)).val = (d.comp (rho'.fn x)).val + 1 := by rw [hv.1 x, hv.1 y]; exact hxy
          have hget : (behTraceWord d bs hbeh.1)[(rho.fn x).val]'hlt =
              (d.tr[(d.comp (rho'.fn x)).val]'(Nat.lt_of_lt_of_eq hlt_n d.tr_len.symm),
               bs[(d.comp (rho'.fn x)).val]'(Nat.lt_of_lt_of_eq hlt_n hbeh.1.symm)) := by
            simp only [behTraceWord, List.getElem_map, List.getElem_finRange]; congr 1 <;> simp [hv.1 x]
          rw [hget, Prod.mk.injEq] at heq
          refine And.intro ((d.ae_bridge (rho'.fn x) a (rho'.fn y)).mpr (Exists.intro hyx heq.1.symm))
            (Exists.intro (Fin.mk (d.comp (rho'.fn x)).val hlt_n) (And.intro rfl (And.intro hyx ?_)))
          rw [<- heq.2]; exact hbeh.2 (Fin.mk (d.comp (rho'.fn x)).val hlt_n)
      . intro hm; cases hm.2 with | intro i hi =>
          have hae' := (d.ae_bridge (rho'.fn x) a (rho'.fn y)).mp hm.1
          have hlt : (rho.fn x).val < (behTraceWord d bs hbeh.1).length :=
            Nat.lt_of_lt_of_eq (by rw [<- hv.1 x, hi.1]; exact i.isLt) hlen.symm
          have hxy : (rho.fn y).val = (rho.fn x).val + 1 := by rw [<- hv.1 x, <- hv.1 y]; exact hae'.1
          have ht_eq : bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm) = t :=
            Classical.byContradiction (fun hne =>
              S.inst_exclusive _ _ (pairOfConsec d i) (bne_iff_ne.mpr hne) (hbeh.2 i) hi.2.2)
          refine Exists.intro hlt (And.intro hxy ?_)
          simp only [behTraceWord, List.getElem_map, List.getElem_finRange]; rw [Prod.mk.injEq]; constructor
          . simp only [(hv.1 x).symm]; exact hae'.2.symm
          . simp only [(hv.1 x).symm.trans hi.1]; exact ht_eq
  | .mem x X, rho, rho', hv => by
      simp only [eval, regToMSOS, evalMSOS]
      let i : Fin (d.n + 1) := d.comp (rho'.fn x)
      have hrho : rho.fn x = Fin.mk i.val (by rw [behTraceWord_length]; exact i.isLt) := Fin.ext (hv.1 x).symm
      rw [hrho, <- hv.2 X i]
      exact exists_congr (fun u => and_congr Iff.rfl
        (Iff.intro (fun h => Fin.ext h.symm) (fun h => (congrArg Fin.val h).symm)))
  | .neg phi, rho, rho', hv => not_congr (lem6_1_eval_iff S d bs hbeh phi rho rho' hv)
  | .disj phi psi, rho, rho', hv =>
      or_congr (lem6_1_eval_iff S d bs hbeh phi rho rho' hv) (lem6_1_eval_iff S d bs hbeh psi rho rho' hv)
  | .exNode x phi, rho, rho', hv => by
      simp only [eval, regToMSOS, evalMSOS]; constructor
      . intro h; cases h with | intro k hk =>
          cases d.comp_nonempty (Fin.mk k.val
            (Nat.lt_of_lt_of_eq k.isLt (congrArg Nat.succ (behTraceWord_length d bs hbeh.1)))) with
          | intro u hu => exact Exists.intro u ((lem6_1_eval_iff S d bs hbeh phi (rho.updN x k) (rho'.updN x u)
              (valRel_updN hv x k u (congrArg Fin.val hu))).mp hk)
      . intro h; cases h with | intro u hu =>
          let k : (edGr (behTraceWord d bs hbeh.1)).V :=
            Fin.mk (d.comp u).val (by rw [behTraceWord_length]; exact (d.comp u).isLt)
          exact Exists.intro k ((lem6_1_eval_iff S d bs hbeh phi (rho.updN x k) (rho'.updN x u)
            (valRel_updN hv x k u rfl)).mpr hu)
  | .exSet X phi, rho, rho', hv => by
      simp only [eval, regToMSOS, evalMSOS]; constructor
      . intro h; cases h with | intro U hU =>
          exact Exists.intro _ ((lem6_1_eval_iff S d bs hbeh phi (rho.updS X U) _ (valRel_updS_fwd hv X U)).mp hU)
      . intro h; cases h with | intro U' hU' =>
          exact Exists.intro _ ((lem6_1_eval_iff S d bs hbeh phi _ (rho'.updS X U') (valRel_updS_bwd hv X U')).mpr hU')

/-- Lemma 6.1: every closed `MSOL({*}, Ae x Theta)` formula translates to an equivalent
closed `MSOL(S, A)` formula on string-like graphs with valid `S`-behaviors. -/
theorem lem6_1_reg_to_msos {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma) (phi : MSOFormula Unit (Prod (Option A) S.Theta))
    (hcl : Closed phi)
    (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g)
    (bs : List S.Theta) (hbeh : BehavioursOnGraph S g d bs) :
    evalClosed phi (edGr ((List.finRange d.n).map (fun i =>
      (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
       bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm))))) <->
      evalClosedMSOS (regToMSOS S A phi) g d := by
  let w := behTraceWord d bs hbeh.1
  let rho : Valuation (edGr w) := { fn := fun _ => Fin.mk 0 (Nat.zero_lt_succ w.length), fs := fun _ _ => False }
  let rho' : Valuation g :=
    { fn := fun _ => Classical.choose (d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n))), fs := fun _ _ => False }
  have hev := lem6_1_eval_iff S d bs hbeh phi rho rho' (valRel_default d bs hbeh.1)
  rw [eval_closed_iff hcl rho, evalClosedMSOS_iff d (closed_regToMSOS S hcl) rho'] at hev
  exact hev

/-- Translation from `MSOL(S, A)` to `MSOL({*}, Ae x Theta)` (Lemma 6.2). -/
def msosToReg {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A] :
    MSOSSFormula S A -> MSOFormula Unit (Prod (Option A) S.Theta)
  | .edge a x y => letI := S.finTheta; bigOr (FinAlpha.univ : List S.Theta) (fun t => .edge (a, t) x y)
  | .memComp x X => .mem x X
  | .next t x y => bigOr (FinAlpha.univ : List (Option A)) (fun a => .edge (a, t) x y)
  | .neg phi => .neg (msosToReg S A phi)
  | .disj phi psi => .disj (msosToReg S A phi) (msosToReg S A psi)
  | .exNode x phi => .exNode x (msosToReg S A phi)
  | .exSet X phi => .exSet X (msosToReg S A phi)

private theorem freeF_bigOr_edge_sub {Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> Gamma) (x y z : FVar) :
    Membership.mem (FreeF (bigOr (Sigma := Unit) xs (fun a => .edge (f a) x y))) z ->
      z = x \/ z = y := by
  induction xs with
  | nil => intro hz; simp [bigOr, msoFalse, msoTrue, FreeF] at hz
  | cons _ _ ih =>
      intro hz; simp only [bigOr, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl hxy => cases hxy with | inl hx => exact Or.inl hx | inr hy => exact Or.inr hy
      | inr hr => exact ih hr

private theorem freeF_msosToReg_sub {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma) :
    forall (phi : MSOSSFormula S A) (z : FVar),
      Membership.mem (FreeF (msosToReg S A phi)) z -> Membership.mem (FreeFS phi) z
  | .edge _ x y, z, h => by
      letI := S.finTheta; dsimp only [msosToReg] at h
      cases freeF_bigOr_edge_sub FinAlpha.univ _ x y z h with
      | inl hx => subst hx; exact List.mem_cons_self
      | inr hy => subst hy; exact List.mem_cons_of_mem x (List.mem_singleton.mpr rfl)
  | .memComp _ _, _, h => h
  | .next _ x y, z, h => by
      dsimp only [msosToReg] at h
      cases freeF_bigOr_edge_sub FinAlpha.univ _ x y z h with
      | inl hx => subst hx; exact List.mem_cons_self
      | inr hy => subst hy; exact List.mem_cons_of_mem x (List.mem_singleton.mpr rfl)
  | .neg phi, z, h => freeF_msosToReg_sub S phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeF_msosToReg_sub S phi z h1)
      | inr h2 => exact List.mem_append_right _ (freeF_msosToReg_sub S psi z h2)
  | .exNode _ phi, z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeF_msosToReg_sub S phi z hm.1) hm.2)
  | .exSet _ phi, z, h => freeF_msosToReg_sub S phi z h

private theorem freeS_msosToReg_sub {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma) :
    forall (phi : MSOSSFormula S A) (Z : SVar),
      Membership.mem (FreeS (msosToReg S A phi)) Z -> Membership.mem (FreeSS phi) Z
  | .edge _ _ _, _, h => by
      letI := S.finTheta; dsimp only [msosToReg] at h; rw [freeS_bigOr_empty (fun _ => rfl)] at h; exact nomatch h
  | .memComp _ _, _, h => h
  | .next _ _ _, _, h => by
      dsimp only [msosToReg] at h; rw [freeS_bigOr_empty (fun _ => rfl)] at h; exact nomatch h
  | .neg phi, Z, h => freeS_msosToReg_sub S phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeS_msosToReg_sub S phi Z h1)
      | inr h2 => exact List.mem_append_right _ (freeS_msosToReg_sub S psi Z h2)
  | .exNode _ phi, Z, h => freeS_msosToReg_sub S phi Z h
  | .exSet _ phi, Z, h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr (And.intro (freeS_msosToReg_sub S phi Z hm.1) hm.2)

/-- `msosToReg` preserves closedness. -/
theorem closed_msosToReg {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
    {phi : MSOSSFormula S A} (hcl : ClosedMSOS phi) :
    Closed (msosToReg S A phi) := by
  constructor
  . apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have := freeF_msosToReg_sub S phi z hz; rw [hcl.1] at this; exact nomatch this
  . apply List.eq_nil_iff_forall_not_mem.mpr; intro Z hZ
    have := freeS_msosToReg_sub S phi Z hZ; rw [hcl.2] at this; exact nomatch this

private theorem lem6_2_eval_iff {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (bs : List S.Theta) (hbeh : BehavioursOnGraph S g d bs) :
    forall (phi : MSOSSFormula S A)
      (rho : Valuation (edGr (behTraceWord d bs hbeh.1))) (rho' : Valuation g),
      ValRel d bs hbeh.1 rho rho' ->
      (evalMSOS g d rho' phi <-> eval (edGr (behTraceWord d bs hbeh.1)) rho (msosToReg S A phi))
  | .edge a x y, rho, rho', hv => by
      letI := S.finTheta
      dsimp only [evalMSOS, msosToReg]; rw [eval_bigOr]
      have hlen : (behTraceWord d bs hbeh.1).length = d.n := behTraceWord_length d bs hbeh.1
      constructor
      . intro hae
        have hae' := (d.ae_bridge (rho'.fn x) a (rho'.fn y)).mp hae
        have hxy_n := hae'.1
        have hlt_n : (d.comp (rho'.fn x)).val < d.n := by have hy_lt := (d.comp (rho'.fn y)).isLt; omega
        have hlt : (rho.fn x).val < (behTraceWord d bs hbeh.1).length :=
          Nat.lt_of_lt_of_eq (by rw [<- hv.1 x]; exact hlt_n) hlen.symm
        let t := bs[(d.comp (rho'.fn x)).val]'(Nat.lt_of_lt_of_eq hlt_n hbeh.1.symm)
        refine Exists.intro t (And.intro (FinAlpha.mem_univ t)
          (Exists.intro hlt (And.intro (by rw [<- hv.1 x, <- hv.1 y]; exact hae'.1) ?_)))
        simp only [behTraceWord, List.getElem_map, List.getElem_finRange]; rw [Prod.mk.injEq]; constructor
        . simp [<- hv.1 x, hae'.2]
        . simp [<- hv.1 x, t]
      . intro hex; cases hex with | intro t ht => cases ht.2 with | intro hlt h0 => cases h0 with | intro hxy heq =>
          have hyx : (d.comp (rho'.fn y)).val = (d.comp (rho'.fn x)).val + 1 := by
            rw [hv.1 x, hv.1 y]; exact hxy
          have hlt_n : (d.comp (rho'.fn x)).val < d.n := by rw [hv.1 x]; exact Nat.lt_of_lt_of_eq hlt hlen
          have hget : (behTraceWord d bs hbeh.1)[(rho.fn x).val]'hlt =
              (d.tr[(d.comp (rho'.fn x)).val]'(Nat.lt_of_lt_of_eq hlt_n d.tr_len.symm),
               bs[(d.comp (rho'.fn x)).val]'(Nat.lt_of_lt_of_eq hlt_n hbeh.1.symm)) := by
            simp only [behTraceWord, List.getElem_map, List.getElem_finRange]; congr 1 <;> simp [hv.1 x]
          rw [hget, Prod.mk.injEq] at heq
          exact (d.ae_bridge (rho'.fn x) a (rho'.fn y)).mpr (Exists.intro hyx heq.1.symm)
  | .memComp x X, rho, rho', hv => by
      simp only [evalMSOS, msosToReg, eval]
      let i : Fin (d.n + 1) := d.comp (rho'.fn x)
      have hrho : rho.fn x = Fin.mk i.val (by rw [behTraceWord_length]; exact i.isLt) := Fin.ext (hv.1 x).symm
      rw [hrho, <- hv.2 X i]
      exact exists_congr (fun u => and_congr Iff.rfl
        (Iff.intro (fun h => (congrArg Fin.val h).symm) (fun h => Fin.ext h.symm)))
  | .next t x y, rho, rho', hv => by
      letI := S.decTheta
      dsimp only [evalMSOS, msosToReg]; rw [eval_bigOr]
      have hlen : (behTraceWord d bs hbeh.1).length = d.n := behTraceWord_length d bs hbeh.1
      constructor
      . intro hex; cases hex with | intro i hi =>
          have hlt : (rho.fn x).val < (behTraceWord d bs hbeh.1).length :=
            Nat.lt_of_lt_of_eq (by rw [<- hv.1 x, hi.1]; exact i.isLt) hlen.symm
          let a := d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm)
          have ht_eq : bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm) = t :=
            Classical.byContradiction (fun hne =>
              S.inst_exclusive _ _ (pairOfConsec d i) (bne_iff_ne.mpr hne) (hbeh.2 i) hi.2.2)
          refine Exists.intro a (And.intro (FinAlpha.mem_univ a)
            (Exists.intro hlt (And.intro (by rw [<- hv.1 x, <- hv.1 y, hi.1, hi.2.1]) ?_)))
          simp only [behTraceWord, List.getElem_map, List.getElem_finRange]; rw [Prod.mk.injEq]; constructor
          . simp [<- hv.1 x, hi.1, a]
          . simp [<- hv.1 x, hi.1, ht_eq]
      . intro hex; cases hex with | intro a ha => cases ha.2 with | intro hlt h0 => cases h0 with | intro hxy heq =>
          have hlt_n : (d.comp (rho'.fn x)).val < d.n := by rw [hv.1 x]; exact Nat.lt_of_lt_of_eq hlt hlen
          let i : Fin d.n := Fin.mk (d.comp (rho'.fn x)).val hlt_n
          have hget : (behTraceWord d bs hbeh.1)[(rho.fn x).val]'hlt =
              (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
               bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm)) := by
            simp only [behTraceWord, List.getElem_map, List.getElem_finRange, i]; congr 1 <;> simp [hv.1 x]
          rw [hget, Prod.mk.injEq] at heq
          refine Exists.intro i (And.intro rfl (And.intro (by rw [hv.1 x, hv.1 y]; exact hxy) ?_))
          rw [<- heq.2]; exact hbeh.2 i
  | .neg phi, rho, rho', hv => not_congr (lem6_2_eval_iff S d bs hbeh phi rho rho' hv)
  | .disj phi psi, rho, rho', hv =>
      or_congr (lem6_2_eval_iff S d bs hbeh phi rho rho' hv) (lem6_2_eval_iff S d bs hbeh psi rho rho' hv)
  | .exNode x phi, rho, rho', hv => by
      simp only [evalMSOS, msosToReg, eval]; constructor
      . intro h; cases h with | intro u hu =>
          let k : (edGr (behTraceWord d bs hbeh.1)).V :=
            Fin.mk (d.comp u).val (by rw [behTraceWord_length]; exact (d.comp u).isLt)
          exact Exists.intro k ((lem6_2_eval_iff S d bs hbeh phi (rho.updN x k) (rho'.updN x u)
            (valRel_updN hv x k u rfl)).mp hu)
      . intro h; cases h with | intro k hk =>
          cases d.comp_nonempty (Fin.mk k.val
            (Nat.lt_of_lt_of_eq k.isLt (congrArg Nat.succ (behTraceWord_length d bs hbeh.1)))) with
          | intro u hu => exact Exists.intro u ((lem6_2_eval_iff S d bs hbeh phi (rho.updN x k) (rho'.updN x u)
              (valRel_updN hv x k u (congrArg Fin.val hu))).mpr hk)
  | .exSet X phi, rho, rho', hv => by
      simp only [evalMSOS, msosToReg, eval]; constructor
      . intro h; cases h with | intro U' hU' =>
          exact Exists.intro _ ((lem6_2_eval_iff S d bs hbeh phi _ (rho'.updS X U') (valRel_updS_bwd hv X U')).mp hU')
      . intro h; cases h with | intro U hU =>
          exact Exists.intro _ ((lem6_2_eval_iff S d bs hbeh phi (rho.updS X U) _ (valRel_updS_fwd hv X U)).mpr hU)

/-- Lemma 6.2: every closed `MSOL(S, A)` formula translates to an equivalent
closed `MSOL({*}, Ae x Theta)` formula on string-like graphs with valid `S`-behaviors. -/
theorem lem6_2_msos_to_reg {Sigma Gamma A : Type} [FinAlpha A]
    (S : MSOStorageType Sigma Gamma) (phi : MSOSSFormula S A) (hcl : ClosedMSOS phi)
    (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g)
    (bs : List S.Theta) (hbeh : BehavioursOnGraph S g d bs) :
    evalClosedMSOS phi g d <->
      evalClosed (msosToReg S A phi) (edGr ((List.finRange d.n).map (fun i =>
        (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
         bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm))))) := by
  let w := behTraceWord d bs hbeh.1
  let rho : Valuation (edGr w) := { fn := fun _ => Fin.mk 0 (Nat.zero_lt_succ w.length), fs := fun _ _ => False }
  let rho' : Valuation g :=
    { fn := fun _ => Classical.choose (d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n))), fs := fun _ _ => False }
  have hev := lem6_2_eval_iff S d bs hbeh phi rho rho' (valRel_default d bs hbeh.1)
  rw [evalClosedMSOS_iff d hcl rho', eval_closed_iff (closed_msosToReg S hcl) rho] at hev
  exact hev

/-- Definability of a graph language `L <= G[S, A]` in `MSOL(S, A)` (Section 5/6). -/
def MSODefinableGraph {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A]
    (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop) : Prop :=
  exists phi : MSOSSFormula S A, ClosedMSOS phi /\
    forall g : FinGraph Sigma (Sum Gamma (Option A)),
      L g <-> exists d : StringLikeDecomp S A g,
        evalClosedMSOS (behFormula S A) g d /\ evalClosedMSOS phi g d

/-- Theorem 6.3: a graph language `L <= G[S, A]` is `S`-recognizable iff it is `MSOL(S, A)`-definable. -/
theorem thm6_3_graph_bet {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
    (S : MSOStorageType Sigma Gamma) (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop) :
    SRecognizableGraph S L <-> MSODefinableGraph S A L := by
  letI := S.finTheta; letI := S.decTheta; constructor
  . intro hrec
    cases (lem4_2_graph_recognizable S L).mp hrec with | intro Q hQ =>
      cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ => cases hQ with | intro aut hL =>
        have hreg : RegLang (Prod (Option A) S.Theta) (RegRunLang aut) :=
          Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro (sAutToNFA aut)
            (fun w => regRunLang_iff_nfaAccepts aut w))))
        cases (prop2_2_bet_strings (RegRunLang aut)).mp hreg with | intro psi hpsi_ex =>
          refine Exists.intro (regToMSOS S A psi) (And.intro (closed_regToMSOS S hpsi_ex.1) (fun g => ?_))
          rw [hL g]; constructor
          . intro h; cases h with | intro d h0 => cases h0 with | intro bs h1 =>
              have hev_psi : evalClosed psi (edGr (behTraceWord d bs h1.1.1)) :=
                (hpsi_ex.2 (edGr (behTraceWord d bs h1.1.1))).mpr
                  (Exists.intro (behTraceWord d bs h1.1.1) (And.intro h1.2.2 (Nonempty.intro (GraphIso.refl _))))
              exact Exists.intro d (And.intro ((obs5_1_beh_iff S g d).mpr (Exists.intro bs h1.1))
                ((lem6_1_reg_to_msos S psi hpsi_ex.1 g d bs h1.1).mp hev_psi))
          . intro h; cases h with | intro d hd =>
              cases (obs5_1_beh_iff S g d).mp hd.1 with | intro bs hbeh =>
                have hev_psi := (lem6_1_reg_to_msos S psi hpsi_ex.1 g d bs hbeh).mpr hd.2
                cases (hpsi_ex.2 (edGr (behTraceWord d bs hbeh.1))).mp hev_psi with | intro w' hw' =>
                  have hweq : behTraceWord d bs hbeh.1 = w' := (edGr_iso_iff _ w').mp hw'.2
                  rw [<- hweq] at hw'
                  exact Exists.intro d (Exists.intro bs (And.intro hbeh (Exists.intro hbeh.1 hw'.1)))
  . intro hdef; cases hdef with | intro phi hphi =>
      cases msoToRegLang (msosToReg S A phi) (closed_msosToReg S hphi.1) with | intro Q hQ =>
        cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ => cases hQ with | intro nfa hnfa =>
          let aut : SAutomaton S.Theta A Q := nfaToSAut nfa
          refine (lem4_2_graph_recognizable S L).mpr
            (Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut (fun g => ?_)))))
          rw [hphi.2 g]; constructor
          . intro h; cases h with | intro d hd =>
              cases (obs5_1_beh_iff S g d).mp hd.1 with | intro bs hbeh =>
                have hev := (lem6_2_msos_to_reg S phi hphi.1 g d bs hbeh).mp hd.2
                have heq : sAutToNFA aut = nfa := rfl
                have hrun : RegRunLang aut (behTraceWord d bs hbeh.1) := by
                  rw [regRunLang_iff_nfaAccepts, heq]; exact (hnfa _).mp hev
                exact Exists.intro d (Exists.intro bs (And.intro hbeh (Exists.intro hbeh.1 hrun)))
          . intro h; cases h with | intro d h0 => cases h0 with | intro bs h1 =>
              have heq : sAutToNFA aut = nfa := rfl
              have hacc : NFAAccepts nfa (behTraceWord d bs h1.1.1) := by
                rw [<- heq, <- regRunLang_iff_nfaAccepts]; exact h1.2.2
              have hev := (hnfa (behTraceWord d bs h1.1.1)).mpr hacc
              exact Exists.intro d (And.intro ((obs5_1_beh_iff S g d).mpr (Exists.intro bs h1.1))
                ((lem6_2_msos_to_reg S phi hphi.1 g d bs h1.1).mpr hev))

/-- Corollary of Theorem 6.3 and Observation 5.3: every `S`-recognizable graph language is
definable by a closed standard graph formula in `MSOL(Sigma, Gamma (+) Ae)`. -/
theorem srecognizableGraph_mso_definable {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
    (S : MSOStorageType Sigma Gamma) (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop) :
    SRecognizableGraph S L ->
      exists psi : MSOFormula Sigma (Sum Gamma (Option A)),
        Closed psi /\ forall g, L g <-> evalClosed psi g := by
  intro hrec
  cases (thm6_3_graph_bet S L).mp hrec with | intro phi hphi =>
    cases obs5_3_definable S phi hphi.1 with | intro psi hpsi =>
      refine Exists.intro psi (And.intro hpsi.1 (fun g => ?_)); rw [hphi.2 g, hpsi.2 g]

/-- Definability of a string language `L <= A*` in `MSOL(S, A)` (Section 5/6). -/
def MSODefinableString {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A]
    (L : List A -> Prop) : Prop :=
  exists phi : MSOSSFormula S A, ClosedMSOS phi /\
    forall w : List A, L w <->
      exists (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g),
        muE d.tr = w /\ evalClosedMSOS (behFormula S A) g d /\ evalClosedMSOS phi g d

/-- Theorem 6.4: a string language `L <= A*` is `S`-recognizable iff it is `MSOL(S, A)`-definable. -/
theorem thm6_4_string_bet {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
    (S : MSOStorageType Sigma Gamma) (L : List A -> Prop) :
    SRecognizable S.toStorageType L <-> MSODefinableString S A L := by
  constructor
  . intro hrec
    cases hrec with | intro Q hQ => cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ =>
      cases hQ with | intro aut hA =>
        have hgl_rec : SRecognizableGraph S (GL S aut) :=
          Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut (fun _ => Iff.rfl))))
        cases (thm6_3_graph_bet S (GL S aut)).mp hgl_rec with | intro phi hphi =>
          refine Exists.intro phi (And.intro hphi.1 (fun w => ?_))
          rw [hA w, (lem4_4_lang_eq S aut w)]; constructor
          . intro h; cases h with | intro g hg => cases hg.1 with | intro d0 hmu0 =>
              cases (hphi.2 g).mp hg.2 with | intro d hbeh =>
                have htr := (stringLike_decomp_unique d d0).2.1
                exact Exists.intro g (Exists.intro d (And.intro (by rw [htr]; exact hmu0) hbeh))
          . intro h; cases h with | intro g hg => cases hg with | intro d hd =>
              exact Exists.intro g (And.intro (Exists.intro d hd.1) ((hphi.2 g).mpr (Exists.intro d hd.2)))
  . intro hdef; cases hdef with | intro phi hphi =>
      let G : FinGraph Sigma (Sum Gamma (Option A)) -> Prop :=
        fun g => exists d : StringLikeDecomp S A g, evalClosedMSOS (behFormula S A) g d /\ evalClosedMSOS phi g d
      have hG_def : MSODefinableGraph S A G := Exists.intro phi (And.intro hphi.1 (fun _ => Iff.rfl))
      cases (thm6_3_graph_bet S G).mpr hG_def with | intro Q hQ =>
        cases hQ with | intro hfq hQ => cases hQ with | intro hdq hQ => cases hQ with | intro aut hG =>
          refine Exists.intro Q (Exists.intro hfq (Exists.intro hdq (Exists.intro aut (fun w => ?_))))
          change L w <-> aut.lang S.toStorageType w
          rw [hphi.2 w, lem4_4_lang_eq S aut w]; constructor
          . intro h; cases h with | intro g hg => cases hg with | intro d hd =>
              exact Exists.intro g (And.intro (Exists.intro d hd.1) ((hG g).mp (Exists.intro d hd.2)))
          . intro h; cases h with | intro g hg => cases hg.1 with | intro d0 hmu0 =>
              cases (hG g).mpr hg.2 with | intro d hd =>
                have htr := (stringLike_decomp_unique d d0).2.1
                exact Exists.intro g (Exists.intro d (And.intro (by rw [htr]; exact hmu0) hd))

/-- Theorem 6.4 lifted to any MSO-expressible storage type isomorphic to `M.toStorageType`. -/
theorem thm6_4_iso_storage_bet {Cfg : Type u} {Theta : Type v} {Sigma Gamma A : Type}
    [FinAlpha A] [DecidableEq A]
    (S : StorageType Cfg Theta) (M : MSOStorageType Sigma Gamma)
    (iso : StorageIso S M.toStorageType) (L : List A -> Prop) :
    SRecognizable S L <-> MSODefinableString M A L :=
  (language_equiv_of_iso iso L).trans (thm6_4_string_bet M L)

/-- Universe of string-like graphs over `S, A` admitting a valid `S`-behavior. -/
def ValidBehGraph {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A]
    (g : FinGraph Sigma (Sum Gamma (Option A))) : Prop :=
  exists d : StringLikeDecomp S A g, evalClosedMSOS (behFormula S A) g d

/-- Corollary 6.5: the class of `S`-recognizable graph languages over `S, A` forms a
Boolean algebra inside `ValidBehGraph S A` (top, bottom, union, intersection, complement). -/
theorem cor6_5_boolean_algebra {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
    (S : MSOStorageType Sigma Gamma) :
    SRecognizableGraph S (ValidBehGraph S A) /\
    SRecognizableGraph S (fun _ : FinGraph Sigma (Sum Gamma (Option A)) => False) /\
    (forall L1 L2 : FinGraph Sigma (Sum Gamma (Option A)) -> Prop,
      SRecognizableGraph S L1 -> SRecognizableGraph S L2 ->
      SRecognizableGraph S (fun g => L1 g \/ L2 g)) /\
    (forall L1 L2 : FinGraph Sigma (Sum Gamma (Option A)) -> Prop,
      SRecognizableGraph S L1 -> SRecognizableGraph S L2 ->
      SRecognizableGraph S (fun g => L1 g /\ L2 g)) /\
    (forall L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop,
      SRecognizableGraph S L ->
      SRecognizableGraph S (fun g => ValidBehGraph S A g /\ Not (L g))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  . refine (thm6_3_graph_bet S _).mpr (Exists.intro (trueMSOS S A) (And.intro (closed_trueMSOS S A) (fun g => ?_)))
    constructor
    . intro h; cases h with | intro d hd => exact Exists.intro d (And.intro hd ((evalMSOS_trueMSOS d _).mpr True.intro))
    . intro h; cases h with | intro d hd => exact Exists.intro d hd.1
  . refine (thm6_3_graph_bet S _).mpr (Exists.intro (falseMSOS S A) (And.intro (closed_falseMSOS S A) (fun g => ?_)))
    constructor
    . intro h; exact False.elim h
    . intro h; cases h with | intro d hd => exact (evalMSOS_falseMSOS d _).mp hd.2
  . intro L1 L2 h1 h2
    cases (thm6_3_graph_bet S L1).mp h1 with | intro phi1 hp1 =>
      cases (thm6_3_graph_bet S L2).mp h2 with | intro phi2 hp2 =>
        refine (thm6_3_graph_bet S _).mpr (Exists.intro (.disj phi1 phi2)
          (And.intro (closedMSOS_disj hp1.1 hp2.1) (fun g => ?_)))
        dsimp only; rw [hp1.2 g, hp2.2 g]; constructor
        . intro h; cases h with
          | inl h1' => cases h1' with | intro d hd => exact Exists.intro d (And.intro hd.1 (Or.inl hd.2))
          | inr h2' => cases h2' with | intro d hd => exact Exists.intro d (And.intro hd.1 (Or.inr hd.2))
        . intro h; cases h with | intro d hd => cases hd.2 with
          | inl p1 => exact Or.inl (Exists.intro d (And.intro hd.1 p1))
          | inr p2 => exact Or.inr (Exists.intro d (And.intro hd.1 p2))
  . intro L1 L2 h1 h2
    cases (thm6_3_graph_bet S L1).mp h1 with | intro phi1 hp1 =>
      cases (thm6_3_graph_bet S L2).mp h2 with | intro phi2 hp2 =>
        refine (thm6_3_graph_bet S _).mpr (Exists.intro (conjMSOS phi1 phi2)
          (And.intro (closedMSOS_conj hp1.1 hp2.1) (fun g => ?_)))
        dsimp only; rw [hp1.2 g, hp2.2 g]; constructor
        . intro h; cases h.1 with | intro d1 hd1 => cases h.2 with | intro d2 hd2 =>
            refine Exists.intro d1 (And.intro hd1.1 ((evalMSOS_conj d1 _ phi1 phi2).mpr
              (And.intro hd1.2 ((evalClosedMSOS_unique_decomp d2 d1 phi2 _).mp hd2.2))))
        . intro h; cases h with | intro d hd =>
            have hc := (evalMSOS_conj d _ phi1 phi2).mp hd.2
            exact And.intro (Exists.intro d (And.intro hd.1 hc.1)) (Exists.intro d (And.intro hd.1 hc.2))
  . intro L hL
    cases (thm6_3_graph_bet S L).mp hL with | intro phi hp =>
      refine (thm6_3_graph_bet S _).mpr (Exists.intro (.neg phi) (And.intro hp.1 (fun g => ?_)))
      dsimp only; rw [hp.2 g]; constructor
      . intro h; cases h.1 with | intro d hd =>
          refine Exists.intro d (And.intro hd (fun hn => h.2 (Exists.intro d (And.intro hd hn))))
      . intro h; cases h with | intro d hd =>
          refine And.intro (Exists.intro d hd.1) (fun hex => ?_)
          cases hex with | intro d' hd' => exact hd.2 ((evalClosedMSOS_unique_decomp d' d phi _).mp hd'.2)

end PNP.Engelfriet20
