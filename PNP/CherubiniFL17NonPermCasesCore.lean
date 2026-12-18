/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CherubiniFL17NonPermLowCore

/-!
# Proper 3-Compressible `(3, 3)`, `(3, 4)`, and `(4, 4)`-Automata (Cherubini, Frigeri, and Liu 2017)

Pure-Lean (`ml = 0`, `R = 0`) formalization of Propositions 19, 22, and 25 (with Lemmas 15--18, 20--21,
and 23--24) of:
- Alessandra Cherubini, Achille Frigeri, and Zuhua Liu,
  *"Composing short 3-compressing words on a 2-letter alphabet"*,
  *DMTCS* Vol. 19:1, Article 17 (2017), `doi:10.23638/dmtcs-19-1-17`, `arXiv:1406.1413`.

## Contents

1. **Proposition 19 (`(3, 3)`-Automata):**
   - Sound Corollary 17 formulation (`{xab, xa^2b, xa^3b}` in Case 2), `Prop19Cond`, `prop19_words`
     (10-word witness family), and `prop19_iff`.
2. **Proposition 22 (`(3, 4)`-Automata) and Sound Sublanguage `InLSound`:**
   - `repeatWord`, Fig. 35 sound sublanguage `InLSound` (`(a+b)* b^2 (ab)* a^3 b (b + ab(ba)* b)`),
     published DMTCS regex `InLPaper` (retained as negative control for the counterexample atlas),
     `Prop22Cond`, `prop22_words`, and `prop22_iff`.
3. **Proposition 25 (`(4, 4)`-Automata):**
   - `Prop25Cond`, `prop25_words` (`b^2a^2`, `b^2ab^2`, `a^2b^2`, `a^2ba^2`), and `prop25_iff`.
-/

set_option autoImplicit false

namespace PNP.CherubiniFL17

/-! ## Section 1: Proposition 19 (`(3, 3)`-Automata) -/

/-- Exact characterization predicate of Proposition 19 (with Corollary 17 sound Case 2). -/
def Prop19Cond (A : BinSemiAut) (s1 s2 x y : A.Q) : Prop :=
  (x = s2 /\ Not (y = s1) /\
    (Not (LMem (A.step (A.step s1 symB) symA) [s2, y] /\
          LMem (A.step (A.step (A.step s1 symB) symB) symA) [s2, y] /\
          LMem (A.step (A.step (A.step (A.step s1 symB) symB) symB) symA) [s2, y]) \/
     Not (OrbSub (fun q => A.step q symA) (MSing (A.step (A.step s1 symB) symA)) (MPair s2 y)))) \/
  (y = s1 /\ Not (x = s2) /\
    (Not (LMem (A.step (A.step x symA) symB) [s1, s2] /\
          LMem (A.step (A.step (A.step x symA) symA) symB) [s1, s2] /\
          LMem (A.step (A.step (A.step (A.step x symA) symA) symA) symB) [s1, s2]) \/
     Not (OrbSub (fun q => A.step q symB) (MSing (A.step (A.step x symA) symB)) (MPair s1 s2)))) \/
  (Not (LMem x [s1, s2]) /\ Not (y = s1) /\
    LMem (A.step s1 symB) [s1, s2] /\ LMem (A.step x symA) [x, y] /\
    (Not (OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2)) \/
     Not (OrbSub (fun q => A.step q symA) (MSing x) (MPair x y))))

/-- Helper: in Case 1 (`x = s2, y != s1`), every length `<= 3` word has deficiency `< 3`. -/
private theorem prop19_case1_short (A : BinSemiAut) {s1 s2 y : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType3 (fun q => A.step q symB) s2 y)
    (hy1 : Not (y = s1)) :
    forall w : BinWord, w.length <= 3 -> A.deficiency w < 3 := by
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MSing s1) \/ PredEq P (MSing s2))
    (fun P => PredEq P (MSing s1) \/ PredEq P (MSing s2) \/ PredEq P (MPair s2 (A.step s1 symB)))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t3_empty ha)
    . exact Or.inr (mStep_t3_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (Or.inl rfl)))
    . exact Or.inr (Or.inr (predEq_trans (predEq_mStep A h symB)
        (mStep_t3_sing_out hb ha.1 (Ne.symm hy1))))
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (Or.inr rfl)))
    . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s2)
  . intro P hP
    rcases hP with h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s2)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s2 (A.step s1 symB))
  . intro P c hP
    rcases hP with h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_sing ha s1)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s1)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_sing ha s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s2)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_pair_hit ha (Or.inl (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))

/-- Helper for Proposition 19 Case 1 (`x = s2, y != s1`): positive witness words and properness. -/
private theorem prop19_case1_pos (A : BinSemiAut) {s1 s2 y : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType3 (fun q => A.step q symB) s2 y)
    (hy1 : Not (y = s1))
    (hc : Not (LMem (A.step (A.step s1 symB) symA) [s2, y] /\
               LMem (A.step (A.step (A.step s1 symB) symB) symA) [s2, y] /\
               LMem (A.step (A.step (A.step (A.step s1 symB) symB) symB) symA) [s2, y]) \/
          Not (OrbSub (fun q => A.step q symA) (MSing (A.step (A.step s1 symB) symA)) (MPair s2 y))) :
    IsProper3Compressible A /\
      (3 <= A.deficiency [symA, symB, symA, symB] \/
       3 <= A.deficiency [symA, symB, symB, symA, symB] \/
       3 <= A.deficiency [symA, symB, symB, symB, symA, symB] \/
       3 <= A.deficiency [symA, symB, symA, symA, symB] \/
       3 <= A.deficiency [symA, symB, symA, symA, symA, symB]) := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s1) := mStep_t3_empty ha
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair s2 (A.step s1 symB)) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_t3_sing_out hb ha.1 (Ne.symm hy1))
  have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair s2 (A.step (A.step s1 symB) symB)) :=
    mRun_snoc_step A [symA, symB] symB hm_ab
      (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm (hb.2.2.1 s1)))
  have hm_abbb : PredEq (mRun A MEmpty [symA, symB, symB, symB])
      (MPair s2 (A.step (A.step (A.step s1 symB) symB) symB)) :=
    mRun_snoc_step A [symA, symB, symB] symB hm_abb
      (mStep_t3_pair_hit_left hb (Or.inl rfl) (Ne.symm (hb.2.2.1 _)))
  have hm_aba : PredEq (mRun A MEmpty [symA, symB, symA]) (MPair s1 (A.step (A.step s1 symB) symA)) :=
    mRun_snoc_step A [symA, symB] symA hm_ab
      (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm (hb.2.2.1 s1)))
  have hm_abba : PredEq (mRun A MEmpty [symA, symB, symB, symA])
      (MPair s1 (A.step (A.step (A.step s1 symB) symB) symA)) :=
    mRun_snoc_step A [symA, symB, symB] symA hm_abb
      (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm (hb.2.2.1 _)))
  have hm_abbba : PredEq (mRun A MEmpty [symA, symB, symB, symB, symA])
      (MPair s1 (A.step (A.step (A.step (A.step s1 symB) symB) symB) symA)) :=
    mRun_snoc_step A [symA, symB, symB, symB] symA hm_abbb
      (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm (hb.2.2.1 _)))
  have hit_b : forall w : BinWord, forall q : A.Q,
      PredEq (mRun A MEmpty w) (MPair s1 q) -> Not (q = s1) -> Not (LMem q [s2, y]) ->
      3 <= A.deficiency (w ++ [symB]) := by
    intro w q hw hq1 hqout
    have hq2 : Not (q = s2) := fun e => hqout (by rw [e]; exact List.mem_cons_self)
    have hqy : Not (q = y) := fun e => hqout (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    exact deficiency_ge_3_of_step A w symB hw (mStep_t3_pair_out hb (Ne.symm hq1) ha.1 (Ne.symm hy1) hq2 hqy)
  have hwit : 3 <= A.deficiency [symA, symB, symA, symB] \/
      3 <= A.deficiency [symA, symB, symB, symA, symB] \/
      3 <= A.deficiency [symA, symB, symB, symB, symA, symB] \/
      3 <= A.deficiency [symA, symB, symA, symA, symB] \/
      3 <= A.deficiency [symA, symB, symA, symA, symA, symB] := by
    rcases hc with h3 | horb
    . by_cases h1 : LMem (A.step (A.step s1 symB) symA) [s2, y]
      . by_cases h2 : LMem (A.step (A.step (A.step s1 symB) symB) symA) [s2, y]
        . have h3' : Not (LMem (A.step (A.step (A.step (A.step s1 symB) symB) symB) symA) [s2, y]) :=
            fun h3'' => h3 (And.intro h1 (And.intro h2 h3''))
          exact Or.inr (Or.inr (Or.inl (hit_b _ _ hm_abbba (ha.2.2.1 _) h3')))
        . exact Or.inr (Or.inl (hit_b _ _ hm_abba (ha.2.2.1 _) h2))
      . exact Or.inl (hit_b _ _ hm_aba (ha.2.2.1 _) h1)
    . by_cases h1 : LMem (A.step (A.step s1 symB) symA) [s2, y]
      . have hm_abaa : PredEq (mRun A MEmpty [symA, symB, symA, symA])
            (MPair s1 (A.step (A.step (A.step s1 symB) symA) symA)) :=
          mRun_snoc_step A [symA, symB, symA] symA hm_aba
            (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 _)))
        by_cases h2 : LMem (A.step (A.step (A.step s1 symB) symA) symA) [s2, y]
        . have hm_abaaa : PredEq (mRun A MEmpty [symA, symB, symA, symA, symA])
              (MPair s1 (A.step (A.step (A.step (A.step s1 symB) symA) symA) symA)) :=
            mRun_snoc_step A [symA, symB, symA, symA] symA hm_abaa
              (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 _)))
          by_cases h3 : LMem (A.step (A.step (A.step (A.step s1 symB) symA) symA) symA) [s2, y]
          . exfalso; refine horb (fun q hq => ?_)
            let t1 := A.step (A.step s1 symB) symA
            let t2 := A.step t1 symA
            by_cases ht12 : t2 = t1
            . have hsub : OrbSub (fun r => A.step r symA) (MSing t1) (MSing t1) :=
                orbSub_of_closed (fun _ hs => hs) (fun r hr => by rw [hr]; exact ht12)
              have hqt : q = t1 := hsub q hq
              rw [hqt]; exact mem2_cases h1
            . have hsub : OrbSub (fun r => A.step r symA) (MSing t1) (MPair t1 t2) :=
                orbSub_of_closed (fun _ hs => Or.inl hs) (fun r hr => by
                  rcases hr with rfl | rfl
                  . exact Or.inr rfl
                  . rcases mem2_cases h1 with e1 | e1 <;> rcases mem2_cases h2 with e2 | e2
                    . exact False.elim (ht12 (e2.trans e1.symm))
                    . rcases mem2_cases h3 with e3 | e3
                      . exact Or.inl (e3.trans e1.symm)
                      . exact Or.inr (e3.trans e2.symm)
                    . rcases mem2_cases h3 with e3 | e3
                      . exact Or.inr (e3.trans e2.symm)
                      . exact Or.inl (e3.trans e1.symm)
                    . exact False.elim (ht12 (e2.trans e1.symm)))
              rcases hsub q hq with rfl | rfl
              . exact mem2_cases h1
              . exact mem2_cases h2
          . exact Or.inr (Or.inr (Or.inr (Or.inr (hit_b _ _ hm_abaaa (ha.2.2.1 _) h3))))
        . exact Or.inr (Or.inr (Or.inr (Or.inl (hit_b _ _ hm_abaa (ha.2.2.1 _) h2))))
      . exact Or.inl (hit_b _ _ hm_aba (ha.2.2.1 _) h1)
  have hcomp : IsKCompressible A 3 := by
    rcases hwit with h | h | h | h | h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
    . exact is3Comp_of_word A _ (by decide) h
  exact And.intro (And.intro hcomp (prop19_case1_short A ha hb hy1)) hwit

/-- Helper for Proposition 19 Case 1 (`x = s2, y != s1`): negative direction (Lemma 16). -/
private theorem prop19_case1_neg (A : BinSemiAut) {s1 s2 y : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType3 (fun q => A.step q symB) s2 y)
    (hy1 : Not (y = s1))
    (h1 : LMem (A.step (A.step s1 symB) symA) [s2, y])
    (h2 : LMem (A.step (A.step (A.step s1 symB) symB) symA) [s2, y])
    (h3 : LMem (A.step (A.step (A.step (A.step s1 symB) symB) symB) symA) [s2, y])
    (horb : OrbSub (fun q => A.step q symA) (MSing (A.step (A.step s1 symB) symA)) (MPair s2 y)) :
    Not (IsKCompressible A 3) := by
  classical
  have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
  have hb2y : A.step s2 symB = A.step y symB := hb.2.1
  by_cases hb1 : A.step s1 symB = s1
  . have h1a : A.step s1 symA = s2 \/ A.step s1 symA = y := by
      have hm := mem2_cases h1; rw [hb1] at hm; exact hm
    rcases h1a with ha1_2 | ha1_y
    . refine not_3comp_of_list_inv A [MEmpty, MSing s1, MSing s2, MPair s1 s2]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_
      . intro P hP c
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . cases c
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
          . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_empty hb))
        . cases c
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (predEq_trans (mStep_t3_sing_out hb ha.1 (Ne.symm hy1))
                (predEq_trans (predEq_mPair_right hb1) (predEq_mPair_comm s2 s1))))
        . cases c
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
          . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
        . cases c
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha1_2)))
          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_right hb (Or.inl rfl) ha.1)
                (predEq_trans (predEq_mPair_right hb1) (predEq_mPair_comm s2 s1))))
      . intro P hP
        rcases mem4_cases hP with rfl | rfl | rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
        . exact hasCardLe2_mSing A s2
        . exact hasCardLe2_mPair A s1 s2
    . have hay : A.step y symA = s2 \/ A.step y symA = y := by
        have hr := horb _ (inOrbSet_step (inOrbSet_of_mem rfl))
        rw [hb1, ha1_y] at hr; exact hr
      refine not_3comp_of_list_inv A [MEmpty, MSing s1, MSing s2, MPair s1 s2, MPair s1 y]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_
      . intro P hP c
        rcases List.mem_cons.mp hP with rfl | h'1
        . cases c
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
          . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_empty hb))
        . rcases List.mem_cons.mp h'1 with rfl | h'2
          . cases c
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                (predEq_trans (mStep_t3_sing_out hb ha.1 (Ne.symm hy1))
                  (predEq_trans (predEq_mPair_right hb1) (predEq_mPair_comm s2 s1))))
          . rcases List.mem_cons.mp h'2 with rfl | h'3
            . cases c
              . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
              . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
            . rcases List.mem_cons.mp h'3 with rfl | h'4
              . cases c
                . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha1_y)))
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_hit_right hb (Or.inl rfl) ha.1)
                      (predEq_trans (predEq_mPair_right hb1) (predEq_mPair_comm s2 s1))))
              . rcases List.mem_singleton.mp h'4 with rfl
                cases c
                . rcases hay with hy2 | hyy
                  . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hy1))
                        (predEq_mPair_right hy2)))
                  . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hy1))
                        (predEq_mPair_right hyy)))
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_hit_right hb (Or.inr rfl) (Ne.symm hy1))
                      (predEq_trans (predEq_mPair_right hb1) (predEq_mPair_comm s2 s1))))
      . intro P hP
        rcases List.mem_cons.mp hP with rfl | h'1; exact hasCardLe2_mEmpty A s1
        rcases List.mem_cons.mp h'1 with rfl | h'2; exact hasCardLe2_mSing A s1
        rcases List.mem_cons.mp h'2 with rfl | h'3; exact hasCardLe2_mSing A s2
        rcases List.mem_cons.mp h'3 with rfl | h'4; exact hasCardLe2_mPair A s1 s2
        rcases List.mem_singleton.mp h'4 with rfl; exact hasCardLe2_mPair A s1 y
  . have ha_inj_of_b : forall u v : A.Q,
        A.step (A.step u symB) symA = A.step (A.step v symB) symA ->
        A.step u symB = A.step v symB := by
      intro u v heq
      by_cases huv : A.step u symB = A.step v symB
      . exact huv
      . have hp := t3_inj_ne ha heq huv
        rcases mem2_cases hp.1 with h' | h'
        . rcases mem2_cases hp.2 with h'' | h''
          . exact False.elim (huv (h'.trans h''.symm))
          . exact False.elim (hb.2.2.1 v h'')
        . exact False.elim (hb.2.2.1 u h')
    have hb1_ne_b2 : Not (A.step s1 symB = A.step (A.step s1 symB) symB) := by
      intro heq
      have hp := t3_inj_ne hb heq (Ne.symm hb1)
      rcases mem2_cases hp.1 with h' | h'
      . exact ha.1 h'
      . exact hy1 h'.symm
    have h12_ne : Not (A.step (A.step s1 symB) symA = A.step (A.step (A.step s1 symB) symB) symA) :=
      fun heq => hb1_ne_b2 (ha_inj_of_b s1 (A.step s1 symB) heq)
    have h23_ne : Not (A.step (A.step (A.step s1 symB) symB) symA =
        A.step (A.step (A.step (A.step s1 symB) symB) symB) symA) := by
      intro heq
      have hb23 := ha_inj_of_b (A.step s1 symB) (A.step (A.step s1 symB) symB) heq
      have hp := t3_inj_ne hb hb23 hb1_ne_b2
      rcases mem2_cases hp.1 with h' | h'
      . exact hb.2.2.1 s1 h'
      . rcases mem2_cases hp.2 with h'' | h''
        . exact hb.2.2.1 _ h''
        . exact hb1_ne_b2 (h'.trans h''.symm)
    have h13_eq : A.step (A.step s1 symB) symA =
        A.step (A.step (A.step (A.step s1 symB) symB) symB) symA := by
      rcases mem2_cases h1 with e1 | e1 <;> rcases mem2_cases h2 with e2 | e2 <;>
        rcases mem2_cases h3 with e3 | e3
      . exact False.elim (h12_ne (e1.trans e2.symm))
      . exact False.elim (h12_ne (e1.trans e2.symm))
      . exact e1.trans e3.symm
      . exact False.elim (h23_ne (e2.trans e3.symm))
      . exact False.elim (h23_ne (e2.trans e3.symm))
      . exact e1.trans e3.symm
      . exact False.elim (h12_ne (e1.trans e2.symm))
      . exact False.elim (h12_ne (e1.trans e2.symm))
    have hb2_eq_s1 : A.step (A.step s1 symB) symB = s1 := by
      have hb13 := ha_inj_of_b s1 (A.step (A.step s1 symB) symB) h13_eq
      by_cases he : s1 = A.step (A.step s1 symB) symB
      . exact he.symm
      . have hp := t3_inj_ne hb hb13 he
        rcases mem2_cases hp.1 with h' | h'
        . exact False.elim (ha.1 h')
        . exact False.elim (hy1 h'.symm)
    have hb1_ne2 : Not (A.step s1 symB = s2) := hb.2.2.1 s1
    have hinv_common : A.step s1 symB = y -> A.step y symB = s1 ->
        (A.step s1 symA = s2 \/ A.step s1 symA = y) ->
        (A.step y symA = s2 \/ A.step y symA = y) ->
        Not (IsKCompressible A 3) := by
      intro hb1y hby1 ha1_2y hay_2y
      have hb2_1 : A.step s2 symB = s1 := hb2y.trans hby1
      refine not_3comp_of_list_inv A
        [MEmpty, MSing s1, MSing s2, MPair s2 y, MPair s1 s2, MPair s1 y]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_
      . intro P hP c
        rcases List.mem_cons.mp hP with rfl | h'1
        . cases c
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
          . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_empty hb))
        . rcases List.mem_cons.mp h'1 with rfl | h'2
          . cases c
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
            . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                (predEq_trans (mStep_t3_sing_out hb ha.1 (Ne.symm hy1)) (predEq_mPair_right hb1y)))
          . rcases List.mem_cons.mp h'2 with rfl | h'3
            . cases c
              . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
              . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
            . rcases List.mem_cons.mp h'3 with rfl | h'4
              . cases c
                . rcases hay_2y with hay2 | hayy
                  . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) hb.1)
                        (predEq_mPair_right hay2)))
                  . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) hb.1)
                        (predEq_mPair_right hayy)))
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_xy hb)
                      (predEq_trans (predEq_mPair_right hb2_1) (predEq_mPair_comm s2 s1))))
              . rcases List.mem_cons.mp h'4 with rfl | h'5
                . cases c
                  . rcases ha1_2y with ha12' | ha1y'
                    . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                        (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha12')))
                    . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                        (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha1y')))
                  . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_right hb (Or.inl rfl) ha.1)
                        (predEq_mPair_right hb1y)))
                . rcases List.mem_singleton.mp h'5 with rfl
                  cases c
                  . rcases hay_2y with hay2 | hayy
                    . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                        (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hy1))
                          (predEq_mPair_right hay2)))
                    . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                        (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hy1))
                          (predEq_mPair_right hayy)))
                  . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                      (predEq_trans (mStep_t3_pair_hit_right hb (Or.inr rfl) (Ne.symm hy1))
                        (predEq_mPair_right hb1y)))
      . intro P hP
        rcases List.mem_cons.mp hP with rfl | h'1; exact hasCardLe2_mEmpty A s1
        rcases List.mem_cons.mp h'1 with rfl | h'2; exact hasCardLe2_mSing A s1
        rcases List.mem_cons.mp h'2 with rfl | h'3; exact hasCardLe2_mSing A s2
        rcases List.mem_cons.mp h'3 with rfl | h'4; exact hasCardLe2_mPair A s2 y
        rcases List.mem_cons.mp h'4 with rfl | h'5; exact hasCardLe2_mPair A s1 s2
        rcases List.mem_singleton.mp h'5 with rfl; exact hasCardLe2_mPair A s1 y
    rcases mem2_cases h1 with h1_2 | h1_y
    . have h2_y : A.step s1 symA = y := by
        rcases mem2_cases h2 with e2 | e2
        . exact False.elim (h12_ne (h1_2.trans e2.symm))
        . rw [hb2_eq_s1] at e2; exact e2
      have hay_2 : A.step y symA = s2 := by
        have hr := horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
        rw [h1_2, <- ha12, h2_y] at hr
        rcases hr with e | e
        . exact e
        . exfalso
          have hp := t3_inj_ne ha (e.trans h2_y.symm) hy1
          rcases mem2_cases hp.1 with hy1' | hy2'
          . exact hy1 hy1'
          . exact hb.1 hy2'.symm
      have hb1_y : A.step s1 symB = y := by
        by_cases he : A.step s1 symB = y
        . exact he
        . have hp := t3_inj_ne ha (h1_2.trans hay_2.symm) he
          rcases mem2_cases hp.1 with h' | h'
          . exact False.elim (hb1 h')
          . exact False.elim (hb1_ne2 h')
      have hby1 : A.step y symB = s1 := (congrArg (fun q => A.step q symB) hb1_y).symm.trans hb2_eq_s1
      exact hinv_common hb1_y hby1 (Or.inr h2_y) (Or.inl hay_2)
    . have h2_2 : A.step s1 symA = s2 := by
        rcases mem2_cases h2 with e2 | e2
        . rw [hb2_eq_s1] at e2; exact e2
        . exact False.elim (h12_ne (h1_y.trans e2.symm))
      have hay_y : A.step y symA = y := by
        have hr := horb _ (inOrbSet_step (inOrbSet_of_mem rfl))
        rw [h1_y] at hr
        rcases hr with e | e
        . exfalso
          have hp := t3_inj_ne ha (e.trans h2_2.symm) hy1
          rcases mem2_cases hp.1 with hy1' | hy2'
          . exact hy1 hy1'
          . exact hb.1 hy2'.symm
        . exact e
      have hb1_y : A.step s1 symB = y := by
        by_cases he : A.step s1 symB = y
        . exact he
        . have hp := t3_inj_ne ha (h1_y.trans hay_y.symm) he
          rcases mem2_cases hp.1 with h' | h'
          . exact False.elim (hb1 h')
          . exact False.elim (hb1_ne2 h')
      have hby1 : A.step y symB = s1 := (congrArg (fun q => A.step q symB) hb1_y).symm.trans hb2_eq_s1
      exact hinv_common hb1_y hby1 (Or.inl h2_2) (Or.inr hay_y)

/-- Helper for Proposition 19 Case 3 (`x notin [s1, s2], y != s1`). -/
private theorem prop19_case3 (A : BinSemiAut) {s1 s2 x y : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType3 (fun q => A.step q symB) x y)
    (hxout : Not (LMem x [s1, s2])) (hy1 : Not (y = s1)) :
    (IsProper3Compressible A <->
      LMem (A.step s1 symB) [s1, s2] /\ LMem (A.step x symA) [x, y] /\
      (Not (OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2)) \/
       Not (OrbSub (fun q => A.step q symA) (MSing x) (MPair x y)))) /\
    (LMem (A.step s1 symB) [s1, s2] /\ LMem (A.step x symA) [x, y] /\
      (Not (OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2)) \/
       Not (OrbSub (fun q => A.step q symA) (MSing x) (MPair x y))) ->
      3 <= A.deficiency [symB, symA, symB, symB, symA] \/
      3 <= A.deficiency [symA, symB, symA, symA, symB]) := by
  classical
  have hx1 : Not (x = s1) := fun e => hxout (by rw [e]; exact List.mem_cons_self)
  have hx2 : Not (x = s2) := fun e => hxout (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s1) := mStep_t3_empty ha
  have hm_b : PredEq (mRun A MEmpty [symB]) (MSing x) := mStep_t3_empty hb
  have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair x (A.step s1 symB)) :=
    mRun_snoc_step A [symA] symB hm_a (mStep_t3_sing_out hb (Ne.symm hx1) (Ne.symm hy1))
  have hm_ba : PredEq (mRun A MEmpty [symB, symA]) (MPair s1 (A.step x symA)) :=
    mRun_snoc_step A [symB] symA hm_b (mStep_t3_sing_out ha hx1 hx2)
  have hwit_fn : LMem (A.step s1 symB) [s1, s2] /\ LMem (A.step x symA) [x, y] /\
      (Not (OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2)) \/
       Not (OrbSub (fun q => A.step q symA) (MSing x) (MPair x y))) ->
      3 <= A.deficiency [symB, symA, symB, symB, symA] \/
      3 <= A.deficiency [symA, symB, symA, symA, symB] := by
    intro hc
    rcases hc.2.2 with hnb | hna
    . have hb1_2 : A.step s1 symB = s2 := by
        rcases mem2_cases hc.1 with h | h
        . refine False.elim (hnb (fun q hq => ?_))
          have hsub : OrbSub (fun r => A.step r symB) (MSing s1) (MSing s1) :=
            orbSub_of_closed (fun _ hs => hs) (fun r hr => by rw [hr]; exact h)
          exact Or.inl (hsub q hq)
        . exact h
      have hb2_out : Not (A.step s2 symB = s1) /\ Not (A.step s2 symB = s2) :=
        And.intro
          (fun h => hnb (orbSub_of_closed (fun _ hs => Or.inl hs) (fun q hq => by
            rcases hq with rfl | rfl; exact Or.inr hb1_2; exact Or.inl h)))
          (fun h => hnb (orbSub_of_closed (fun _ hs => Or.inl hs) (fun q hq => by
            rcases hq with rfl | rfl; exact Or.inr hb1_2; exact Or.inr h)))
      have hm_ab' : PredEq (mRun A MEmpty [symA, symB]) (MPair x s2) :=
        predEq_trans hm_ab (predEq_mPair_right hb1_2)
      have hm_abb : PredEq (mRun A MEmpty [symA, symB, symB]) (MPair x (A.step s2 symB)) :=
        mRun_snoc_step A [symA, symB] symB hm_ab' (mStep_t3_pair_hit_left hb (Or.inl rfl) hx2)
      have hdf4 : 3 <= A.deficiency [symA, symB, symB, symA] :=
        deficiency_ge_3_of_step A [symA, symB, symB] symA hm_abb
          (mStep_t3_pair_out ha (Ne.symm (hb.2.2.1 s2)) hx1 hx2 hb2_out.1 hb2_out.2)
      exact Or.inl (Nat.le_trans hdf4 (A.deficiency_le_append_right [symB] [symA, symB, symB, symA]))
    . have ha_xy : A.step x symA = y := by
        rcases mem2_cases hc.2.1 with h | h
        . refine False.elim (hna (fun q hq => ?_))
          have hsub : OrbSub (fun r => A.step r symA) (MSing x) (MSing x) :=
            orbSub_of_closed (fun _ hs => hs) (fun r hr => by rw [hr]; exact h)
          exact Or.inl (hsub q hq)
        . exact h
      have hay_out : Not (A.step y symA = x) /\ Not (A.step y symA = y) :=
        And.intro
          (fun h => hna (orbSub_of_closed (fun _ hs => Or.inl hs) (fun q hq => by
            rcases hq with rfl | rfl; exact Or.inr ha_xy; exact Or.inl h)))
          (fun h => hna (orbSub_of_closed (fun _ hs => Or.inl hs) (fun q hq => by
            rcases hq with rfl | rfl; exact Or.inr ha_xy; exact Or.inr h)))
      have hm_ba' : PredEq (mRun A MEmpty [symB, symA]) (MPair s1 y) :=
        predEq_trans hm_ba (predEq_mPair_right ha_xy)
      have hm_baa : PredEq (mRun A MEmpty [symB, symA, symA]) (MPair s1 (A.step y symA)) :=
        mRun_snoc_step A [symB, symA] symA hm_ba' (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hy1))
      have hdf4 : 3 <= A.deficiency [symB, symA, symA, symB] :=
        deficiency_ge_3_of_step A [symB, symA, symA] symB hm_baa
          (mStep_t3_pair_out hb (Ne.symm (ha.2.2.1 y)) (Ne.symm hx1) (Ne.symm hy1) hay_out.1 hay_out.2)
      exact Or.inr (Nat.le_trans hdf4 (A.deficiency_le_append_right [symA] [symB, symA, symA, symB]))
  refine And.intro (Iff.intro (fun hp => ?_) (fun hc => ?_)) hwit_fn
  . have hb1 : LMem (A.step s1 symB) [s1, s2] := by
      by_cases h : LMem (A.step s1 symB) [s1, s2]
      . exact h
      . have h1 : Not (A.step s1 symB = s1) := fun e => h (by rw [e]; exact List.mem_cons_self)
        have h2 : Not (A.step s1 symB = s2) := fun e => h (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (not_proper_of_short A [symA, symB, symA] (by decide)
          (deficiency_ge_3_of_step A [symA, symB] symA hm_ab
            (mStep_t3_pair_out ha (Ne.symm (hb.2.2.1 s1)) hx1 hx2 h1 h2)) hp)
    have hax : LMem (A.step x symA) [x, y] := by
      by_cases h : LMem (A.step x symA) [x, y]
      . exact h
      . have h1 : Not (A.step x symA = x) := fun e => h (by rw [e]; exact List.mem_cons_self)
        have h2 : Not (A.step x symA = y) := fun e => h (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (not_proper_of_short A [symB, symA, symB] (by decide)
          (deficiency_ge_3_of_step A [symB, symA] symB hm_ba
            (mStep_t3_pair_out hb (Ne.symm (ha.2.2.1 x)) (Ne.symm hx1) (Ne.symm hy1) h1 h2)) hp)
    refine And.intro hb1 (And.intro hax ?_)
    by_cases hnb : Not (OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2))
    . exact Or.inl hnb
    . by_cases hna : Not (OrbSub (fun q => A.step q symA) (MSing x) (MPair x y))
      . exact Or.inr hna
      . exfalso
        have horb_b : OrbSub (fun q => A.step q symB) (MSing s1) (MPair s1 s2) :=
          Classical.byContradiction (fun hn => hnb hn)
        have horb_a : OrbSub (fun q => A.step q symA) (MSing x) (MPair x y) :=
          Classical.byContradiction (fun hn => hna hn)
        have hstep_b1 : A.step s1 symB = s1 \/ A.step s1 symB = s2 := mem2_cases hb1
        have hstep_ax : A.step x symA = x \/ A.step x symA = y := mem2_cases hax
        have hinv : forall P : A.Q -> Prop,
            LMem P [MEmpty, MSing s1, MSing x, MPair s1 x, MPair s2 x, MPair s1 y] ->
            (P = MPair s2 x -> A.step s1 symB = s2) ->
            (P = MPair s1 y -> A.step x symA = y) -> True := fun _ _ _ _ => trivial
        -- Directly restrict invariant list to the actually reachable pairs:
        have hb2_cond : A.step s1 symB = s2 -> A.step s2 symB = s1 \/ A.step s2 symB = s2 := fun e => by
          have hr := horb_b _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
          rw [e] at hr; exact hr
        have hay_cond : A.step x symA = y -> A.step y symA = x \/ A.step y symA = y := fun e => by
          have hr := horb_a _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
          rw [e] at hr; exact hr
        refine not_proper_of_not_3comp A (not_3compressible_of_missing_invariant A
          (fun Q => PredEq Q MEmpty \/ PredEq Q (MSing s1) \/ PredEq Q (MSing x) \/
            PredEq Q (MPair s1 x) \/
            (A.step s1 symB = s2 /\ PredEq Q (MPair s2 x)) \/
            (A.step x symA = y /\ PredEq Q (MPair s1 y)))
          (Or.inl (predEq_refl _)) ?_ ?_) hp
        . intro Q c hQ
          have step_s1x_a : PredEq (mStep A (MPair s1 x) symA) (MPair s1 (A.step x symA)) :=
            mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hx1)
          have step_s1x_b : PredEq (mStep A (MPair s1 x) symB) (MPair x (A.step s1 symB)) :=
            mStep_t3_pair_hit_right hb (Or.inl rfl) (Ne.symm hx1)
          have ret_ax : forall R : A.Q -> Prop, PredEq R (MPair s1 (A.step x symA)) ->
              PredEq R MEmpty \/ PredEq R (MSing s1) \/ PredEq R (MSing x) \/
              PredEq R (MPair s1 x) \/ (A.step s1 symB = s2 /\ PredEq R (MPair s2 x)) \/
              (A.step x symA = y /\ PredEq R (MPair s1 y)) := fun R hR => by
            rcases hstep_ax with h | h
            . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hR (predEq_mPair_right h)))))
            . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro h (predEq_trans hR (predEq_mPair_right h)))))))
          have ret_b1 : forall R : A.Q -> Prop, PredEq R (MPair x (A.step s1 symB)) ->
              PredEq R MEmpty \/ PredEq R (MSing s1) \/ PredEq R (MSing x) \/
              PredEq R (MPair s1 x) \/ (A.step s1 symB = s2 /\ PredEq R (MPair s2 x)) \/
              (A.step x symA = y /\ PredEq R (MPair s1 y)) := fun R hR => by
            rcases hstep_b1 with h | h
            . exact Or.inr (Or.inr (Or.inr (Or.inl
                (predEq_trans hR (predEq_trans (predEq_mPair_right h) (predEq_mPair_comm x s1))))))
            . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro h
                (predEq_trans hR (predEq_trans (predEq_mPair_right h) (predEq_mPair_comm x s2))))))))
          rcases hQ with h | h | h | h | h | h <;> cases c
          . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_empty ha)))
          . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_empty hb))))
          . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (Or.inl rfl))))
          . exact ret_b1 _ (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_out hb (Ne.symm hx1) (Ne.symm hy1)))
          . exact ret_ax _ (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_out ha hx1 hx2))
          . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl)))))
          . exact ret_ax _ (predEq_trans (predEq_mStep A h symA) step_s1x_a)
          . exact ret_b1 _ (predEq_trans (predEq_mStep A h symB) step_s1x_b)
          . exact ret_ax _ (predEq_trans (predEq_mStep A h.2 symA)
              (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hx2)))
          . have hstep := predEq_trans (predEq_mStep A h.2 symB)
              (mStep_t3_pair_hit_right hb (Or.inl rfl) (Ne.symm hx2))
            rcases hb2_cond h.1 with hb2_1 | hb2_2
            . exact Or.inr (Or.inr (Or.inr (Or.inl
                (predEq_trans hstep (predEq_trans (predEq_mPair_right hb2_1) (predEq_mPair_comm x s1))))))
            . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro h.1
                (predEq_trans hstep (predEq_trans (predEq_mPair_right hb2_2) (predEq_mPair_comm x s2))))))))
          . have hstep := predEq_trans (predEq_mStep A h.2 symA)
              (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hy1))
            rcases hay_cond h.1 with hay_x | hay_y
            . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans hstep (predEq_mPair_right hay_x)))))
            . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro h.1
                (predEq_trans hstep (predEq_mPair_right hay_y)))))))
          . exact ret_b1 _ (predEq_trans (predEq_mStep A h.2 symB)
              (mStep_t3_pair_hit_right hb (Or.inr rfl) (Ne.symm hy1)))
        . intro Q hQ
          rcases hQ with h | h | h | h | h | h
          . exact hasCardLe2_of_predEq A h (hasCardLe2_mEmpty A s1)
          . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
          . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A x)
          . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 x)
          . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A s2 x)
          . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A s1 y)
  . have hw := hwit_fn hc
    have hcomp : IsKCompressible A 3 :=
      hw.elim (is3Comp_of_word A _ (by decide)) (is3Comp_of_word A _ (by decide))
    refine And.intro hcomp (short_lt_3_of_step2 A s1
      (fun P => PredEq P (MSing s1) \/ PredEq P (MSing x))
      (fun P => PredEq P (MSing s1) \/ PredEq P (MSing x) \/
        PredEq P (MPair x (A.step s1 symB)) \/ PredEq P (MPair s1 (A.step x symA)))
      ?_ ?_ ?_ ?_ ?_)
    . intro c; cases c
      . exact Or.inl (mStep_t3_empty ha)
      . exact Or.inr (mStep_t3_empty hb)
    . intro P c hP
      rcases hP with h | h <;> cases c
      . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (Or.inl rfl)))
      . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB)
          (mStep_t3_sing_out hb (Ne.symm hx1) (Ne.symm hy1)))))
      . exact Or.inr (Or.inr (Or.inr (predEq_trans (predEq_mStep A h symA)
          (mStep_t3_sing_out ha hx1 hx2))))
      . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t3_sing_in hb (Or.inl rfl))))
    . intro P hP
      rcases hP with h | h
      . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
      . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A x)
    . intro P hP
      rcases hP with h | h | h | h
      . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
      . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A x)
      . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A x (A.step s1 symB))
      . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 (A.step x symA))
    . intro P c hP
      rcases hP with h | h | h | h <;> cases c
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_sing ha s1)
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb s1)
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_sing ha x)
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_sing hb x)
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_pair_hit ha (Or.inr hc.1))
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inl (by simp)))
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_pair_hit ha (Or.inl (by simp)))
      . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t3_pair_hit hb (Or.inr hc.2.1))

/-- Proposition 19 witnesses: under `Prop19Cond`, one of the 10 words 3-compresses `A`. -/
theorem prop19_words (A : BinSemiAut) {s1 s2 x y : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType3 (fun q => A.step q symB) x y)
    (hc : Prop19Cond A s1 s2 x y) :
    3 <= A.deficiency [symA, symB, symA, symB] \/
    3 <= A.deficiency [symA, symB, symB, symA, symB] \/
    3 <= A.deficiency [symA, symB, symB, symB, symA, symB] \/
    3 <= A.deficiency [symA, symB, symA, symA, symB] \/
    3 <= A.deficiency [symA, symB, symA, symA, symA, symB] \/
    3 <= A.deficiency [symB, symA, symB, symA] \/
    3 <= A.deficiency [symB, symA, symA, symB, symA] \/
    3 <= A.deficiency [symB, symA, symA, symA, symB, symA] \/
    3 <= A.deficiency [symB, symA, symB, symB, symA] \/
    3 <= A.deficiency [symB, symA, symB, symB, symB, symA] := by
  rcases hc with h1 | h2 | h3
  . have hx := h1.1; subst x
    rcases (prop19_case1_pos A ha hb h1.2.1 h1.2.2).2 with w | w | w | w | w
    . exact Or.inl w
    . exact Or.inr (Or.inl w)
    . exact Or.inr (Or.inr (Or.inl w))
    . exact Or.inr (Or.inr (Or.inr (Or.inl w)))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
  . have hy := h2.1; subst y
    have hdual := (prop19_case1_pos (dualAut A) hb ha (Ne.symm h2.2.1) h2.2.2).2
    have hdw : forall v : BinWord, dualWord (dualWord v) = v := by
      intro v
      induction v with
      | nil => rfl
      | cons c t ih =>
        simp only [dualWord, List.map_cons, dualSym, Bool.not_not]
        exact congrArg (List.cons c) ih
    have htr : forall u : BinWord, 3 <= (dualAut A).deficiency u -> 3 <= A.deficiency (dualWord u) := by
      intro u hu
      have hd := dualAut_deficiency A (dualWord u)
      rw [hdw u] at hd
      rw [<- hd]
      exact hu
    rcases hdual with w | w | w | w | w
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htr _ w))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htr _ w)))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htr _ w))))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (htr _ w)))))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (htr _ w)))))))))
  . rcases (prop19_case3 A ha hb h3.1 h3.2.1).2 h3.2.2 with w | w
    . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inl w)))

/-- Proposition 19: exact characterization of proper 3-compressible `(3, 3)`-automata. -/
theorem prop19_iff (A : BinSemiAut) {s1 s2 x y : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType3 (fun q => A.step q symB) x y) :
    IsProper3Compressible A <-> Prop19Cond A s1 s2 x y := by
  classical
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . by_cases hx1 : x = s1
    . subst x
      exfalso
      refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s1]
        (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
      . intro P hP c
        rcases mem2_cases hP with rfl | rfl <;> cases c
        . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
        . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty hb))
        . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
        . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
      . intro P hP
        rcases mem2_cases hP with rfl | rfl
        . exact hasCardLe2_mEmpty A s1
        . exact hasCardLe2_mSing A s1
    . by_cases hx2 : x = s2
      . subst x
        by_cases hy1 : y = s1
        . subst y
          exfalso
          refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s1, MSing s2]
            (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
          . intro P hP c
            rcases mem3_cases hP with rfl | rfl | rfl <;> cases c
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
            . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_empty hb))
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
            . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inr rfl)))
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
            . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t3_sing_in hb (Or.inl rfl)))
          . intro P hP
            rcases mem3_cases hP with rfl | rfl | rfl
            . exact hasCardLe2_mEmpty A s1
            . exact hasCardLe2_mSing A s1
            . exact hasCardLe2_mSing A s2
        . refine Or.inl (And.intro rfl (And.intro hy1 ?_))
          by_cases h3 : LMem (A.step (A.step s1 symB) symA) [s2, y] /\
              LMem (A.step (A.step (A.step s1 symB) symB) symA) [s2, y] /\
              LMem (A.step (A.step (A.step (A.step s1 symB) symB) symB) symA) [s2, y]
          . refine Or.inr (fun horb => ?_)
            exact prop19_case1_neg A ha hb hy1 h3.1 h3.2.1 h3.2.2 horb hp.1
          . exact Or.inl h3
      . by_cases hy1 : y = s1
        . subst y
          refine Or.inr (Or.inl (And.intro rfl (And.intro hx2 ?_)))
          by_cases h3 : LMem (A.step (A.step x symA) symB) [s1, s2] /\
              LMem (A.step (A.step (A.step x symA) symA) symB) [s1, s2] /\
              LMem (A.step (A.step (A.step (A.step x symA) symA) symA) symB) [s1, s2]
          . refine Or.inr (fun horb => ?_)
            have hdp := dualAut_isProper3Compressible A hp
            exact prop19_case1_neg (dualAut A) hb ha (Ne.symm hx2) h3.1 h3.2.1 h3.2.2 horb hdp.1
          . exact Or.inl h3
        . have hxout : Not (LMem x [s1, s2]) := by
            intro hm; rcases mem2_cases hm with h | h; exact hx1 h; exact hx2 h
          exact Or.inr (Or.inr (And.intro hxout (And.intro hy1
            ((prop19_case3 A ha hb hxout hy1).1.mp hp))))
  . rcases hc with h1 | h2 | h3
    . have hx := h1.1; subst x
      exact (prop19_case1_pos A ha hb h1.2.1 h1.2.2).1
    . have hy := h2.1; subst y
      have hdp := (prop19_case1_pos (dualAut A) hb ha (Ne.symm h2.2.1) h2.2.2).1
      have hdd : dualAut (dualAut A) = A := by
        cases A with | mk Q step =>
          simp only [dualAut, dualSym, Bool.not_not]
      have hp2 := dualAut_isProper3Compressible (dualAut A) hdp
      rw [hdd] at hp2
      exact hp2
    . exact (prop19_case3 A ha hb h3.1 h3.2.1).1.mpr h3.2.2

/-! ## Section 2: Proposition 22 (`(3, 4)`-Automata) and Sound Sublanguage `InLSound` -/

/-- Concatenate `k` copies of a binary word `u`. -/
def repeatWord (u : BinWord) : Nat -> BinWord
  | 0 => []
  | k + 1 => u ++ repeatWord u k

/-- Sound sublanguage `L_sound = (a+b)* b^2 (ab)* a^3 b (b + ab(ba)* b)` from Fig. 35. -/
def InLSound (w : BinWord) : Prop :=
  Exists fun pref : BinWord => Exists fun k : Nat =>
    w = pref ++ [symB, symB] ++ repeatWord [symA, symB] k ++ [symA, symA, symA, symB, symB] \/
    Exists fun m : Nat =>
      w = pref ++ [symB, symB] ++ repeatWord [symA, symB] k ++
        [symA, symA, symA, symB, symA, symB] ++ repeatWord [symB, symA] m ++ [symB]

/-- Published DMTCS p.28 regex `L_paper = b (a^+ b)^* (ba)^+ a (ba)^* ab (b + ab^2)` (negative control). -/
def InLPaper (w : BinWord) : Prop :=
  Exists fun mid : List Nat => Exists fun j : Nat => Exists fun k : Nat =>
    let abPart := mid.foldr (fun r acc => repeatWord [symA] (r + 1) ++ [symB] ++ acc) []
    let core := [symB] ++ abPart ++ repeatWord [symB, symA] (j + 1) ++ [symA] ++
      repeatWord [symB, symA] k ++ [symA, symB]
    w = core ++ [symB] \/ w = core ++ [symA, symB, symB]

/-- Lemma 20 properness guard for a `(3, 4)`-automaton (`a = [s1, s2]\s1`, `b = [x, y]\z`). -/
def Lemma20Cond (A : BinSemiAut) (s1 s2 x y z : A.Q) : Prop :=
  (LMem x [s1, s2] \/ LMem z [s1, s2]) /\
  (LMem z [s1, s2] \/ LMem s1 [x, y] \/ LMem (A.step z symA) [x, y]) /\
  (LMem s1 [x, y] \/ LMem (A.step s1 symB) [x, y]) /\
  (LMem s1 [x, y] \/ LMem z [s1, s2] \/ LMem (A.step s1 symB) [s1, s2])

/-- Exact characterization predicate of Proposition 22 for a `(3, 4)`-automaton. -/
def Prop22Cond (A : BinSemiAut) (s1 s2 x y z : A.Q) : Prop :=
  Lemma20Cond A s1 s2 x y z /\
  (z = s1 -> Not (OrbSub (fun q => A.step q symA) (MSing x) (MPair x y))) /\
  (z = s2 ->
    (x = s1 ->
      Not (OrbSub (fun q => A.step q symA) (MSing s2) (MPair s2 y)) \/
      Not (LMem (A.step (A.step s2 symA) symB) [s1, y])) /\
    (y = s1 ->
      Not (SetPairEq (A.step s2 symA) (A.step x symA) s2 x) \/
      Not (SetPairEq (A.step (A.step s2 symA) symB) (A.step (A.step x symA) symB) s1 x)) /\
    (Not (LMem s1 [x, y]) -> Not (SetPairEq (A.step x symA) (A.step y symA) x y))) /\
  (Not (LMem z [s1, s2]) ->
    (x = s1 /\ Not (y = s2) -> Not (A.step z symA = z)) /\
    (SetPairEq x y s1 s2 ->
      Not (OrbSub (fun q => A.step q symA) (MSing z) (MPair z (A.step z symA))) \/
      Not (LMem (A.step (A.step z symA) symB) [s1, s2])))

/-- Lemma 20 necessity: every proper 3-compressible `(3, 4)`-automaton satisfies `Lemma20Cond`. -/
private theorem prop22_l20 (A : BinSemiAut) {s1 s2 x y z : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hp : IsProper3Compressible A) :
    Lemma20Cond A s1 s2 x y z := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s1) := mStep_t3_empty ha
  have hm_b : PredEq (mRun A MEmpty [symB]) (MSing z) := mStep_t4_empty hb
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair z x) :=
    mRun_snoc_step A [symB] symB hm_b
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
        (predEq_mPair_right hb.2.2.2.2.1))
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . by_cases h : LMem x [s1, s2] \/ LMem z [s1, s2]
    . exact h
    . have hx1 : Not (x = s1) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have hx2 : Not (x = s2) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hz1 : Not (z = s1) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_self))
      have hz2 : Not (z = s2) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim (not_proper_of_short A [symB, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symB, symB] symA hm_bb
          (mStep_t3_pair_out ha (Ne.symm hb.2.1) hz1 hz2 hx1 hx2)) hp)
  . by_cases h : LMem z [s1, s2] \/ LMem s1 [x, y] \/ LMem (A.step z symA) [x, y]
    . exact h
    . have hz1 : Not (z = s1) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have hz2 : Not (z = s2) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have h1x : Not (s1 = x) := fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_self)))
      have h1y : Not (s1 = y) :=
        fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hazx : Not (A.step z symA = x) := fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_self)))
      have hazy : Not (A.step z symA = y) :=
        fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hm_ba : PredEq (mRun A MEmpty [symB, symA]) (MPair s1 (A.step z symA)) :=
        mRun_snoc_step A [symB] symA hm_b (mStep_t3_sing_out ha hz1 hz2)
      exact False.elim (not_proper_of_short A [symB, symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symB, symA] symB hm_ba
          (mStep_t4_pair_out hb (Ne.symm (ha.2.2.1 z)) h1x h1y hazx hazy)) hp)
  . by_cases h : LMem s1 [x, y] \/ LMem (A.step s1 symB) [x, y]
    . exact h
    . have h1x : Not (s1 = x) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have h1y : Not (s1 = y) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hb1x : Not (A.step s1 symB = x) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_self))
      have hb1y : Not (A.step s1 symB = y) :=
        fun e => h (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair z (A.step s1 symB)) :=
        mRun_snoc_step A [symA] symB hm_a (mStep_t4_sing_out hb h1x h1y)
      exact False.elim (not_proper_of_short A [symA, symB, symB] (by decide)
        (deficiency_ge_3_of_step A [symA, symB] symB hm_ab
          (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 s1))
            (Ne.symm hb.2.1) (Ne.symm hb.2.2.1) hb1x hb1y)) hp)
  . by_cases h : LMem s1 [x, y] \/ LMem z [s1, s2] \/ LMem (A.step s1 symB) [s1, s2]
    . exact h
    . have h1x : Not (s1 = x) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have h1y : Not (s1 = y) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hz1 : Not (z = s1) := fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_self)))
      have hz2 : Not (z = s2) :=
        fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hb11 : Not (A.step s1 symB = s1) := fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_self)))
      have hb12 : Not (A.step s1 symB = s2) :=
        fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair z (A.step s1 symB)) :=
        mRun_snoc_step A [symA] symB hm_a (mStep_t4_sing_out hb h1x h1y)
      exact False.elim (not_proper_of_short A [symA, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symA, symB] symA hm_ab
          (mStep_t3_pair_out ha (Ne.symm (hb.2.2.2.2.2.1 s1)) hz1 hz2 hb11 hb12)) hp)

/-- Lemma 20 sufficiency for properness: `Lemma20Cond` implies every word of length `<= 3` has `df < 3`. -/
private theorem type3_type4_short_lt3 (A : BinSemiAut) {s1 s2 x y z : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hl : Lemma20Cond A s1 s2 x y z) :
    forall w : BinWord, w.length <= 3 -> A.deficiency w < 3 := by
  classical
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MSing s1) \/ PredEq P (MSing z))
    (fun P => PredEq P (MSing s1) \/ PredEq P (MSing z) \/ PredEq P (MPair z x) \/
      (Not (LMem s1 [x, y]) /\ PredEq P (MPair z (A.step s1 symB))) \/
      (Not (LMem z [s1, s2]) /\ PredEq P (MPair s1 (A.step z symA))))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t3_empty ha)
    . exact Or.inr (mStep_t4_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (Or.inl rfl)))
    . by_cases h1 : LMem s1 [x, y]
      . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t4_sing_in hb (mem2_cases h1))))
      . have h1x : Not (s1 = x) := fun e => h1 (by rw [e]; exact List.mem_cons_self)
        have h1y : Not (s1 = y) := fun e => h1 (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro h1
          (predEq_trans (predEq_mStep A h symB) (mStep_t4_sing_out hb h1x h1y))))))
    . by_cases hz : LMem z [s1, s2]
      . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (mem2_cases hz)))
      . have hz1 : Not (z = s1) := fun e => hz (by rw [e]; exact List.mem_cons_self)
        have hz2 : Not (z = s2) := fun e => hz (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro hz
          (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_out ha hz1 hz2))))))
    . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB)
        (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
          (predEq_mPair_right hb.2.2.2.2.1)))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A z)
  . intro P hP
    rcases hP with h | h | h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A z)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A z x)
    . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A z (A.step s1 symB))
    . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A s1 (A.step z symA))
  . intro P c hP
    rcases hP with h | h | h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_sing ha s1)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t4_sing hb s1)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t3_sing ha z)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t4_sing hb z)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA)
        (hasCardLe2_t3_pair_hit ha (hl.1.elim Or.inr Or.inl))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB)
        (hasCardLe2_t4_pair_hit hb (Or.inr (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symA)
        (hasCardLe2_t3_pair_hit ha (hl.2.2.2.elim (fun hm => False.elim (h.1 hm)) id))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symB)
        (hasCardLe2_t4_pair_hit hb (Or.inr (hl.2.2.1.elim (fun hm => False.elim (h.1 hm)) id)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symA)
        (hasCardLe2_t3_pair_hit ha (Or.inl (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symB)
        (hasCardLe2_t4_pair_hit hb (hl.2.1.elim (fun hm => False.elim (h.1 hm)) id))

/-- Soundness of Fig. 35 sublanguage `InLSound` for Proposition 22 case `2.b.iii`. -/
theorem prop22_2biii_lSound (A : BinSemiAut) {s1 s2 x : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType4 (fun q => A.step q symB) x s1 s2)
    (h2ab : A.step (A.step s2 symA) symB = s1)
    (hxab : A.step (A.step x symA) symB = x)
    (hneq : Not (SetPairEq (A.step s2 symA) (A.step x symA) s2 x))
    (w : BinWord) (hw : InLSound w) :
    3 <= A.deficiency w := by
  have hax : A.step x symA = s2 := t4_eq_z_of_eq_x hb hxab
  have ha2_ne_x : Not (A.step s2 symA = x) := fun e => hneq (Or.inr (And.intro e hax))
  have ha2_ne_s2 : Not (A.step s2 symA = s2) := fun e => by
    have h1 := (congrArg (fun q => A.step q symB) e).symm.trans h2ab
    exact hb.1 (hb.2.2.2.2.1.symm.trans h1)
  have ha2_ne_s1 : Not (A.step s2 symA = s1) := ha.2.2.1 s2
  have hx_ne_s1 : Not (x = s1) := hb.1
  have hx_ne_s2 : Not (x = s2) := hb.2.1
  have ha22_ne_s1 : Not (A.step (A.step s2 symA) symA = s1) := ha.2.2.1 _
  have ha22_ne_s2 : Not (A.step (A.step s2 symA) symA = s2) := by
    intro e
    have hp := t3_inj_ne ha (e.trans hax.symm) ha2_ne_x
    rcases mem2_cases hp.1 with h | h; exact ha2_ne_s1 h; exact ha2_ne_s2 h
  have ha22_ne_a2 : Not (A.step (A.step s2 symA) symA = A.step s2 symA) := by
    intro e
    have hp := t3_inj_ne ha e ha2_ne_s2
    rcases mem2_cases hp.1 with h | h; exact ha2_ne_s1 h; exact ha2_ne_s2 h
  let p := A.step (A.step (A.step s2 symA) symA) symB
  have hp_ne_s2 : Not (p = s2) := hb.2.2.2.2.2.1 _
  have hp_ne_x : Not (p = x) := fun e => ha22_ne_s2 (t4_eq_z_of_eq_x hb e)
  have hp_ne_s1 : Not (p = s1) := by
    intro e
    have hp := t4_inj_ne hb (e.trans h2ab.symm) ha22_ne_a2
    rcases mem2_cases hp.2 with h | h; exact ha2_ne_x h; exact ha2_ne_s1 h
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair s2 x) :=
    mRun_snoc_step A [symB] symB (mStep_t4_empty hb)
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hx_ne_s2) (Ne.symm ha.1)) (predEq_mPair_right hb.2.2.2.2.1))
  have hloop : forall k : Nat, PredEq (mRun A MEmpty ([symB, symB] ++ repeatWord [symA, symB] k)) (MPair s2 x) := by
    intro k
    induction k with
    | zero => simpa [repeatWord] using hm_bb
    | succ k ih =>
      have heq : [symB, symB] ++ repeatWord [symA, symB] (k + 1) =
          (([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA]) ++ [symB] := by
        have hrep : forall n : Nat, repeatWord [symA, symB] (n + 1) =
            repeatWord [symA, symB] n ++ [symA, symB] := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            change [symA, symB] ++ repeatWord [symA, symB] (n + 1) =
              ([symA, symB] ++ repeatWord [symA, symB] n) ++ [symA, symB]
            rw [ihn, List.append_assoc]
        rw [hrep k]; simp [List.append_assoc]
      rw [heq]
      have h1 : PredEq (mRun A MEmpty (([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA])) (MPair s1 s2) :=
        mRun_snoc_step A _ symA ih
          (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hx_ne_s2)) (predEq_mPair_right hax))
      exact mRun_snoc_step A _ symB h1
        (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.1) (predEq_mPair_right hb.2.2.2.2.1))
  have hbase : forall k : Nat,
      PredEq (mRun A MEmpty (([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA, symA, symA, symB]))
        (MPair s2 p) := by
    intro k
    have h1 := mRun_snoc_step A _ symA (hloop k)
      (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hx_ne_s2)) (predEq_mPair_right hax))
    have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
    have h2 := mRun_snoc_step A _ symA h1
      (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha12))
    have h3 := mRun_snoc_step A _ symA h2
      (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm ha2_ne_s1))
    have h4 := mRun_snoc_step A _ symB h3
      (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm ha22_ne_s1))
    simpa [List.append_assoc] using h4
  match hw with
  | Exists.intro pref (Exists.intro k hbr) =>
    rcases hbr with hshort | hlong
    . rw [hshort]
      have hcore : 3 <= A.deficiency
          ((([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA, symA, symA, symB]) ++ [symB]) :=
        deficiency_ge_3_of_step A _ symB (hbase k)
          (mStep_t4_pair_out hb (Ne.symm hp_ne_s2) (Ne.symm hx_ne_s2) (Ne.symm ha.1) hp_ne_x hp_ne_s1)
      have hrew : pref ++ [symB, symB] ++ repeatWord [symA, symB] k ++ [symA, symA, symA, symB, symB] =
          pref ++ ((([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA, symA, symA, symB]) ++ [symB]) := by
        simp [List.append_assoc]
      rw [hrew]
      exact Nat.le_trans hcore (A.deficiency_le_append_right pref _)
    . match hlong with
      | Exists.intro m hm =>
        rw [hm]
        have hap_ne_s1 : Not (A.step p symA = s1) := ha.2.2.1 p
        have hbap_ne_s2 : Not (A.step (A.step p symA) symB = s2) := hb.2.2.2.2.2.1 _
        have hbap_ne_x : Not (A.step (A.step p symA) symB = x) := by
          intro e
          have hap2 := t4_eq_z_of_eq_x hb e
          have hp' := t3_inj_ne ha (hap2.trans hax.symm) hp_ne_x
          rcases mem2_cases hp'.1 with h | h; exact hp_ne_s1 h; exact hp_ne_s2 h
        have hbap_ne_s1 : Not (A.step (A.step p symA) symB = s1) := by
          intro e
          by_cases hpa : A.step p symA = A.step s2 symA
          . have hp' := t3_inj_ne ha hpa hp_ne_s2
            rcases mem2_cases hp'.1 with h | h; exact hp_ne_s1 h; exact hp_ne_s2 h
          . have hp' := t4_inj_ne hb (e.trans h2ab.symm) hpa
            rcases mem2_cases hp'.2 with h | h; exact ha2_ne_x h; exact ha2_ne_s1 h
        have h5 := mRun_snoc_step A _ symA (hbase k)
          (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hp_ne_s2))
        have h6 := mRun_snoc_step A _ symB h5
          (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm hap_ne_s1))
        have hcore : 3 <= A.deficiency
            ((((([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA, symA, symA, symB]) ++
              [symA]) ++ [symB]) ++ [symB]) :=
          deficiency_ge_3_of_step A _ symB h6
            (mStep_t4_pair_out hb (Ne.symm hbap_ne_s2)
              (Ne.symm hx_ne_s2) (Ne.symm ha.1) hbap_ne_x hbap_ne_s1)
        have htail : Exists fun rest : BinWord =>
            repeatWord [symB, symA] m ++ [symB] = [symB] ++ rest := by
          cases m with
          | zero => exact Exists.intro [] rfl
          | succ m' =>
            exact Exists.intro ([symA] ++ repeatWord [symB, symA] m' ++ [symB])
              (by simp [repeatWord])
        match htail with
        | Exists.intro rest hrest =>
          have hrew : pref ++ [symB, symB] ++ repeatWord [symA, symB] k ++
              [symA, symA, symA, symB, symA, symB] ++ repeatWord [symB, symA] m ++ [symB] =
              pref ++ (((((([symB, symB] ++ repeatWord [symA, symB] k) ++ [symA, symA, symA, symB]) ++
                [symA]) ++ [symB]) ++ [symB]) ++ rest) := by
            rw [List.append_assoc (pref ++ [symB, symB] ++ repeatWord [symA, symB] k ++
              [symA, symA, symA, symB, symA, symB]), hrest]
            simp [List.append_assoc]
          rw [hrew]
          exact Nat.le_trans hcore
            (Nat.le_trans (A.deficiency_le_append_left _ rest) (A.deficiency_le_append_right pref _))

/-- Proposition 22 witnesses: under `Prop22Cond`, for any `w` with `InLSound w`, one of
`b^2ab^2`, `b^2a^2b^2`, `b^2abab^2`, or `w` 3-compresses `A`. -/
theorem prop22_words (A : BinSemiAut) {s1 s2 x y z : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hc : Prop22Cond A s1 s2 x y z)
    (w : BinWord) (hw : InLSound w) :
    3 <= A.deficiency [symB, symB, symA, symB, symB] \/
    3 <= A.deficiency [symB, symB, symA, symA, symB, symB] \/
    3 <= A.deficiency [symB, symB, symA, symB, symA, symB, symB] \/
    3 <= A.deficiency w := by
  classical
  have hl := hc.1
  have hm_b : PredEq (mRun A MEmpty [symB]) (MSing z) := mStep_t4_empty hb
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair z x) :=
    mRun_snoc_step A [symB] symB hm_b
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
        (predEq_mPair_right hb.2.2.2.2.1))
  by_cases hz1 : z = s1
  . subst z
    have hno := hc.2.1 rfl
    have hax_nex : Not (A.step x symA = x) := fun e => hno (fun q hq => by
      have hs : OrbSub (fun r => A.step r symA) (MSing x) (MSing x) :=
        orbSub_of_closed (fun _ h => h) (fun r hr => by rw [hr]; exact e)
      exact Or.inl (hs q hq))
    have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s1 (A.step x symA)) :=
      mRun_snoc_step A [symB, symB] symA hm_bb (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.2.1))
    by_cases hax_y : A.step x symA = y
    . have haax_out : Not (A.step (A.step x symA) symA = x) /\ Not (A.step (A.step x symA) symA = y) :=
        And.intro
          (fun e => hno (orbSub_of_closed (fun _ h => Or.inl h) (fun r hr => by
            rcases hr with rfl | rfl; exact Or.inr hax_y; exact Or.inl (by rw [<- hax_y]; exact e))))
          (fun e => hno (orbSub_of_closed (fun _ h => Or.inl h) (fun r hr => by
            rcases hr with rfl | rfl; exact Or.inr hax_y
            exact Or.inr ((congrArg (fun q => A.step q symA) hax_y).symm.trans e))))
      have hm_bbaa : PredEq (mRun A MEmpty [symB, symB, symA, symA]) (MPair s1 (A.step (A.step x symA) symA)) :=
        mRun_snoc_step A [symB, symB, symA] symA hm_bba
          (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 x)))
      have h4 : 3 <= A.deficiency [symB, symB, symA, symA, symB] :=
        deficiency_ge_3_of_step A [symB, symB, symA, symA] symB hm_bbaa
          (mStep_t4_pair_out hb (Ne.symm (ha.2.2.1 _)) (Ne.symm hb.2.1) (Ne.symm hb.2.2.1)
            haax_out.1 haax_out.2)
      exact Or.inr (Or.inl (Nat.le_trans h4 (A.deficiency_le_append_left [symB, symB, symA, symA, symB] [symB])))
    . have h4 : 3 <= A.deficiency [symB, symB, symA, symB] :=
        deficiency_ge_3_of_step A [symB, symB, symA] symB hm_bba
          (mStep_t4_pair_out hb (Ne.symm (ha.2.2.1 x)) (Ne.symm hb.2.1) (Ne.symm hb.2.2.1) hax_nex hax_y)
      exact Or.inl (Nat.le_trans h4 (A.deficiency_le_append_left [symB, symB, symA, symB] [symB]))
  . by_cases hz2 : z = s2
    . subst z
      have hc2 := hc.2.2.1 rfl
      by_cases hx1 : x = s1
      . subst x
        have hc2a := hc2.1 rfl
        have ha2_ne2 : Not (A.step s2 symA = s2) := by
          intro e
          rcases hc2a with hno | hnb
          . refine hno (fun q hq => ?_)
            have hs : OrbSub (fun r => A.step r symA) (MSing s2) (MSing s2) :=
              orbSub_of_closed (fun _ h => h) (fun r hr => by rw [hr]; exact e)
            exact Or.inl (hs q hq)
          . have hb21 : A.step s2 symB = s1 := hb.2.2.2.2.1
            exact hnb (by rw [e, hb21]; exact List.mem_cons_self)
        have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
        have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s1 (A.step s2 symA)) :=
          mRun_snoc_step A [symB, symB] symA hm_bb
            (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
              (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha12)))
        have hm_bbab : PredEq (mRun A MEmpty [symB, symB, symA, symB])
            (MPair s2 (A.step (A.step s2 symA) symB)) :=
          mRun_snoc_step A [symB, symB, symA] symB hm_bba
            (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm (ha.2.2.1 s2)))
        have h2ab_ne1 : Not (A.step (A.step s2 symA) symB = s1) := fun e => ha2_ne2 (t4_eq_z_of_eq_x hb e)
        by_cases h2ab_y : A.step (A.step s2 symA) symB = y
        . have hno : Not (OrbSub (fun q => A.step q symA) (MSing s2) (MPair s2 y)) :=
            hc2a.elim id (fun hnb => False.elim (hnb (by rw [h2ab_y]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
          by_cases ha22 : A.step (A.step s2 symA) symA = s2
          . have h2a_ney : Not (A.step s2 symA = y) := fun hy => hno (orbSub_of_closed (fun _ h => Or.inl h)
              (fun r hr => by rcases hr with rfl | rfl; exact Or.inr hy; exact Or.inl (by rw [<- hy]; exact ha22)))
            have hay_ne_a2 : Not (A.step y symA = A.step s2 symA) := by
              intro e
              have hp := t3_inj_ne ha e hb.2.2.1
              rcases mem2_cases hp.1 with h | h; exact hb.1 h.symm; exact hb.2.2.1 h
            have hbay_ne1 : Not (A.step (A.step y symA) symB = s1) := by
              intro e
              have hay2 : A.step y symA = s2 := t4_eq_z_of_eq_x hb e
              have hp := t3_inj_ne ha (hay2.trans ha22.symm) (Ne.symm h2a_ney)
              rcases mem2_cases hp.1 with h | h; exact hb.1 h.symm; exact hb.2.2.1 h
            have hbay_ney : Not (A.step (A.step y symA) symB = y) := by
              intro e
              have hp := t4_inj_ne hb (e.trans h2ab_y.symm) hay_ne_a2
              rcases mem2_cases hp.2 with h | h; exact ha.2.2.1 s2 h; exact h2a_ney h
            have hm_bbab' : PredEq (mRun A MEmpty [symB, symB, symA, symB]) (MPair s2 y) :=
              predEq_trans hm_bbab (predEq_mPair_right h2ab_y)
            have hm_bbaba : PredEq (mRun A MEmpty [symB, symB, symA, symB, symA]) (MPair s1 (A.step y symA)) :=
              mRun_snoc_step A _ symA hm_bbab' (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
            have hm_bbabab : PredEq (mRun A MEmpty [symB, symB, symA, symB, symA, symB])
                (MPair s2 (A.step (A.step y symA) symB)) :=
              mRun_snoc_step A _ symB hm_bbaba (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm (ha.2.2.1 y)))
            exact Or.inr (Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_bbabab
              (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _))
                (Ne.symm ha.1) (Ne.symm hb.2.2.1) hbay_ne1 hbay_ney))))
          . have h2a_ne_a2 : Not (A.step (A.step s2 symA) symA = A.step s2 symA) := by
              intro e
              have hp := t3_inj_ne ha e ha2_ne2
              rcases mem2_cases hp.1 with h | h; exact ha.2.2.1 s2 h; exact ha2_ne2 h
            have h2aab_out : Not (A.step (A.step (A.step s2 symA) symA) symB = s1) /\
                Not (A.step (A.step (A.step s2 symA) symA) symB = y) := by
              refine And.intro (fun e => ha22 (t4_eq_z_of_eq_x hb e)) (fun e => ?_)
              have hp := t4_inj_ne hb (e.trans h2ab_y.symm) h2a_ne_a2
              rcases mem2_cases hp.1 with h | h
              . exact ha.2.2.1 _ h
              . rcases mem2_cases hp.2 with h' | h'
                . exact ha.2.2.1 _ h'
                . exact h2a_ne_a2 (h.trans h'.symm)
            have hm_bbaa : PredEq (mRun A MEmpty [symB, symB, symA, symA])
                (MPair s1 (A.step (A.step s2 symA) symA)) :=
              mRun_snoc_step A [symB, symB, symA] symA hm_bba
                (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 s2)))
            have hm_bbaab : PredEq (mRun A MEmpty [symB, symB, symA, symA, symB])
                (MPair s2 (A.step (A.step (A.step s2 symA) symA) symB)) :=
              mRun_snoc_step A [symB, symB, symA, symA] symB hm_bbaa
                (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm (ha.2.2.1 _)))
            exact Or.inr (Or.inl (deficiency_ge_3_of_step A [symB, symB, symA, symA, symB] symB hm_bbaab
              (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) (Ne.symm ha.1) (Ne.symm hb.2.2.1)
                h2aab_out.1 h2aab_out.2)))
        . exact Or.inl (deficiency_ge_3_of_step A [symB, symB, symA, symB] symB hm_bbab
            (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) (Ne.symm ha.1) (Ne.symm hb.2.2.1)
              h2ab_ne1 h2ab_y))
      . by_cases hy1 : y = s1
        . subst y
          have hc2b := hc2.2.1 rfl
          have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s1 (A.step x symA)) :=
            mRun_snoc_step A [symB, symB] symA hm_bb
              (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
          have hm_bbab : PredEq (mRun A MEmpty [symB, symB, symA, symB])
              (MPair s2 (A.step (A.step x symA) symB)) :=
            mRun_snoc_step A [symB, symB, symA] symB hm_bba
              (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm (ha.2.2.1 x)))
          by_cases hspb : SetPairEq (A.step (A.step s2 symA) symB) (A.step (A.step x symA) symB) s1 x
          . have hnea : Not (SetPairEq (A.step s2 symA) (A.step x symA) s2 x) :=
              hc2b.elim id (fun hn => False.elim (hn hspb))
            rcases hspb with h21 | h2x
            . exact Or.inr (Or.inr (Or.inr (prop22_2biii_lSound A ha hb h21.1 h21.2 hnea w hw)))
            . have ha2_2 : A.step s2 symA = s2 := t4_eq_z_of_eq_x hb h2x.1
              have hax_nex : Not (A.step x symA = x) := fun e => hnea (Or.inl (And.intro ha2_2 e))
              have hax_ne2 : Not (A.step x symA = s2) := fun e => by
                have h1 := (congrArg (fun q => A.step q symB) e).symm.trans h2x.2
                exact hb.1 (hb.2.2.2.2.1.symm.trans h1)
              have hm_bbaa : PredEq (mRun A MEmpty [symB, symB, symA, symA])
                  (MPair s1 (A.step (A.step x symA) symA)) :=
                mRun_snoc_step A [symB, symB, symA] symA hm_bba
                  (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 x)))
              have hm_bbaab : PredEq (mRun A MEmpty [symB, symB, symA, symA, symB])
                  (MPair s2 (A.step (A.step (A.step x symA) symA) symB)) :=
                mRun_snoc_step A [symB, symB, symA, symA] symB hm_bbaa
                  (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm (ha.2.2.1 _)))
              have hxa2b_nex : Not (A.step (A.step (A.step x symA) symA) symB = x) := by
                intro e
                have h1 := t4_eq_z_of_eq_x hb e
                have hp := t3_inj_ne ha (h1.trans ha2_2.symm) hax_ne2
                rcases mem2_cases hp.1 with h | h; exact ha.2.2.1 x h; exact hax_ne2 h
              have hxa2b_ne1 : Not (A.step (A.step (A.step x symA) symA) symB = s1) := by
                intro e
                by_cases hxa2 : A.step (A.step x symA) symA = A.step x symA
                . have hp := t3_inj_ne ha hxa2 hax_nex
                  rcases mem2_cases hp.1 with h | h; exact ha.2.2.1 x h; exact hax_ne2 h
                . have hp := t4_inj_ne hb (e.trans h2x.2.symm) hxa2
                  rcases mem2_cases hp.2 with h | h; exact hax_nex h; exact ha.2.2.1 x h
              exact Or.inr (Or.inl (deficiency_ge_3_of_step A [symB, symB, symA, symA, symB] symB hm_bbaab
                (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _))
                  (Ne.symm hb.2.1) (Ne.symm ha.1) hxa2b_nex hxa2b_ne1)))
          . by_cases hxab1 : A.step (A.step x symA) symB = s1
            . have h2ab_nex : Not (A.step (A.step s2 symA) symB = x) := fun e => hspb (Or.inr (And.intro e hxab1))
              have h2ab_ne1 : Not (A.step (A.step s2 symA) symB = s1) := by
                intro e
                have h2ax_ne : Not (A.step s2 symA = A.step x symA) := by
                  intro h'
                  have hp := t3_inj_ne ha h' (Ne.symm hb.2.1)
                  rcases mem2_cases hp.2 with h'' | h''; exact hb.1 h''; exact hb.2.1 h''
                have hp := t4_inj_ne hb (e.trans hxab1.symm) h2ax_ne
                rcases mem2_cases hp.1 with h' | h'
                . rcases mem2_cases hp.2 with h'' | h''
                  . exact h2ax_ne (h'.trans h''.symm)
                  . exact ha.2.2.1 x h''
                . exact ha.2.2.1 s2 h'
              have hm_bbab' : PredEq (mRun A MEmpty [symB, symB, symA, symB]) (MPair s2 s1) :=
                predEq_trans hm_bbab (predEq_mPair_right hxab1)
              have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
              have hm_bbaba : PredEq (mRun A MEmpty [symB, symB, symA, symB, symA])
                  (MPair s1 (A.step s2 symA)) :=
                mRun_snoc_step A [symB, symB, symA, symB] symA hm_bbab'
                  (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                    (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha12)))
              have hm_bbabab : PredEq (mRun A MEmpty [symB, symB, symA, symB, symA, symB])
                  (MPair s2 (A.step (A.step s2 symA) symB)) :=
                mRun_snoc_step A [symB, symB, symA, symB, symA] symB hm_bbaba
                  (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm (ha.2.2.1 s2)))
              exact Or.inr (Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_bbabab
                (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _))
                  (Ne.symm hb.2.1) (Ne.symm ha.1) h2ab_nex h2ab_ne1))))
            . by_cases hxabx : A.step (A.step x symA) symB = x
              . have hax2 : A.step x symA = s2 := t4_eq_z_of_eq_x hb hxabx
                have h2ab_ne1 : Not (A.step (A.step s2 symA) symB = s1) := fun e => hspb (Or.inl (And.intro e hxabx))
                have h2ab_nex : Not (A.step (A.step s2 symA) symB = x) := by
                  intro e
                  have h22 := t4_eq_z_of_eq_x hb e
                  have hp := t3_inj_ne ha (h22.trans hax2.symm) (Ne.symm hb.2.1)
                  rcases mem2_cases hp.2 with h' | h'; exact hb.1 h'; exact hb.2.1 h'
                have hm_bba' : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s1 s2) :=
                  predEq_trans hm_bba (predEq_mPair_right hax2)
                have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
                have hm_bbaa : PredEq (mRun A MEmpty [symB, symB, symA, symA])
                    (MPair s1 (A.step s2 symA)) :=
                  mRun_snoc_step A [symB, symB, symA] symA hm_bba'
                    (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right ha12))
                have hm_bbaab : PredEq (mRun A MEmpty [symB, symB, symA, symA, symB])
                    (MPair s2 (A.step (A.step s2 symA) symB)) :=
                  mRun_snoc_step A [symB, symB, symA, symA] symB hm_bbaa
                    (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm (ha.2.2.1 s2)))
                exact Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_bbaab
                  (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _))
                    (Ne.symm hb.2.1) (Ne.symm ha.1) h2ab_nex h2ab_ne1)))
              . exact Or.inl (deficiency_ge_3_of_step A [symB, symB, symA, symB] symB hm_bbab
                  (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _))
                    (Ne.symm hb.2.1) (Ne.symm ha.1) hxabx hxab1))
        . have h1out : Not (LMem s1 [x, y]) := by
            intro hm; rcases mem2_cases hm with h | h; exact hx1 h.symm; exact hy1 h.symm
          have hneq := hc2.2.2 h1out
          have hb1_y : A.step s1 symB = y := by
            rcases hl.2.2.1 with h | h
            . exact False.elim (h1out h)
            . rcases mem2_cases h with e | e
              . exact False.elim (ha.1 (t4_eq_z_of_eq_x hb e))
              . exact e
          have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s1 (A.step x symA)) :=
            mRun_snoc_step A [symB, symB] symA hm_bb
              (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
          by_cases hax_in : A.step x symA = x \/ A.step x symA = y
          . have hay_out : Not (A.step y symA = x) /\ Not (A.step y symA = y) := by
              have hax_ne_ay : Not (A.step x symA = A.step y symA) := by
                intro e
                have hp := t3_inj_ne ha e hb.1
                rcases mem2_cases hp.1 with h | h; exact hx1 h; exact hb.2.1 h
              rcases hax_in with h | h
              . exact And.intro (fun e => hax_ne_ay (h.trans e.symm)) (fun e => hneq (Or.inl (And.intro h e)))
              . exact And.intro (fun e => hneq (Or.inr (And.intro h e))) (fun e => hax_ne_ay (h.trans e.symm))
            have hm_bbab : PredEq (mRun A MEmpty [symB, symB, symA, symB]) (MPair s2 y) :=
              mRun_snoc_step A [symB, symB, symA] symB hm_bba
                (predEq_trans (mStep_t4_pair_hit_right hb hax_in (Ne.symm (ha.2.2.1 x)))
                  (predEq_mPair_right hb1_y))
            have hm_bbaba : PredEq (mRun A MEmpty [symB, symB, symA, symB, symA])
                (MPair s1 (A.step y symA)) :=
              mRun_snoc_step A [symB, symB, symA, symB] symA hm_bbab
                (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
            have h6 : 3 <= A.deficiency [symB, symB, symA, symB, symA, symB] :=
              deficiency_ge_3_of_step A _ symB hm_bbaba
                (mStep_t4_pair_out hb (Ne.symm (ha.2.2.1 y)) (Ne.symm hx1) (Ne.symm hy1)
                  hay_out.1 hay_out.2)
            exact Or.inr (Or.inr (Or.inl (Nat.le_trans h6 (A.deficiency_le_append_left _ [symB]))))
          . have hax_x : Not (A.step x symA = x) := fun e => hax_in (Or.inl e)
            have hax_y : Not (A.step x symA = y) := fun e => hax_in (Or.inr e)
            have h4 : 3 <= A.deficiency [symB, symB, symA, symB] :=
              deficiency_ge_3_of_step A [symB, symB, symA] symB hm_bba
                (mStep_t4_pair_out hb (Ne.symm (ha.2.2.1 x)) (Ne.symm hx1) (Ne.symm hy1) hax_x hax_y)
            exact Or.inl (Nat.le_trans h4 (A.deficiency_le_append_left [symB, symB, symA, symB] [symB]))
    . have hzout : Not (LMem z [s1, s2]) := by
        intro hm; rcases mem2_cases hm with h | h; exact hz1 h; exact hz2 h
      have hc3 := hc.2.2.2 hzout
      have hx12 : x = s1 \/ x = s2 := by
        rcases hl.1 with hx | hz
        . exact mem2_cases hx
        . exact False.elim (hzout hz)
      have hm_ba : PredEq (mRun A MEmpty [symB, symA]) (MPair s1 (A.step z symA)) :=
        mRun_snoc_step A [symB] symA hm_b (mStep_t3_sing_out ha hz1 hz2)
      rcases hx12 with hx1 | hx2
      . subst x
        by_cases hy2 : y = s2
        . subst y
          have hc3b := hc3.2 (Or.inl (And.intro rfl rfl))
          have hm_bab : PredEq (mRun A MEmpty [symB, symA, symB])
              (MPair z (A.step (A.step z symA) symB)) :=
            mRun_snoc_step A [symB, symA] symB hm_ba
              (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm (ha.2.2.1 z)))
          by_cases hzab : LMem (A.step (A.step z symA) symB) [s1, s2]
          . have hno := hc3b.elim id (fun hn => False.elim (hn hzab))
            have haz_nez : Not (A.step z symA = z) := fun e => hno (fun q hq => by
              have hs : OrbSub (fun r => A.step r symA) (MSing z) (MSing z) :=
                orbSub_of_closed (fun _ h => h) (fun r hr => by rw [hr]; exact e)
              exact Or.inl (hs q hq))
            have haaz_nez : Not (A.step (A.step z symA) symA = z) /\
                Not (A.step (A.step z symA) symA = A.step z symA) :=
              And.intro
                (fun e => hno (orbSub_of_closed (fun _ h => Or.inl h) (fun r hr => by
                  rcases hr with rfl | rfl; exact Or.inr rfl; exact Or.inl e)))
                (fun e => hno (orbSub_of_closed (fun _ h => Or.inl h) (fun r hr => by
                  rcases hr with rfl | rfl; exact Or.inr rfl; exact Or.inr e)))
            have hzab_2 : A.step (A.step z symA) symB = s2 := by
              rcases mem2_cases hzab with e | e
              . exact False.elim (haz_nez (t4_eq_z_of_eq_x hb e))
              . exact e
            have hzaab_ne1 : Not (A.step (A.step (A.step z symA) symA) symB = s1) :=
              fun e => haaz_nez.1 (t4_eq_z_of_eq_x hb e)
            have hzaab_ne2 : Not (A.step (A.step (A.step z symA) symA) symB = s2) := by
              intro e
              have hp := t4_inj_ne hb (e.trans hzab_2.symm) haaz_nez.2
              rcases mem2_cases hp.1 with h | h
              . exact ha.2.2.1 _ h
              . rcases mem2_cases hp.2 with h' | h'
                . exact ha.2.2.1 _ h'
                . exact haaz_nez.2 (h.trans h'.symm)
            have hm_baa : PredEq (mRun A MEmpty [symB, symA, symA])
                (MPair s1 (A.step (A.step z symA) symA)) :=
              mRun_snoc_step A [symB, symA] symA hm_ba
                (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 z)))
            have hm_baab : PredEq (mRun A MEmpty [symB, symA, symA, symB])
                (MPair z (A.step (A.step (A.step z symA) symA) symB)) :=
              mRun_snoc_step A [symB, symA, symA] symB hm_baa
                (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm (ha.2.2.1 _)))
            have h5 : 3 <= A.deficiency [symB, symA, symA, symB, symB] :=
              deficiency_ge_3_of_step A _ symB hm_baab
                (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) hz1 hz2 hzaab_ne1 hzaab_ne2)
            exact Or.inr (Or.inl (Nat.le_trans h5 (A.deficiency_le_append_right [symB] _)))
          . have h1 : Not (A.step (A.step z symA) symB = s1) := fun e => hzab (by rw [e]; exact List.mem_cons_self)
            have h2 : Not (A.step (A.step z symA) symB = s2) :=
              fun e => hzab (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            have h4 : 3 <= A.deficiency [symB, symA, symB, symB] :=
              deficiency_ge_3_of_step A _ symB hm_bab
                (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) hz1 hz2 h1 h2)
            exact Or.inl (Nat.le_trans h4 (A.deficiency_le_append_right [symB] _))
        . have haz_nez : Not (A.step z symA = z) := hc3.1 (And.intro rfl hy2)
          have hm_bab : PredEq (mRun A MEmpty [symB, symA, symB])
              (MPair z (A.step (A.step z symA) symB)) :=
            mRun_snoc_step A [symB, symA] symB hm_ba
              (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm (ha.2.2.1 z)))
          have hzab_ne1 : Not (A.step (A.step z symA) symB = s1) := fun e => haz_nez (t4_eq_z_of_eq_x hb e)
          by_cases hzab_y : A.step (A.step z symA) symB = y
          . have hm_bab' : PredEq (mRun A MEmpty [symB, symA, symB]) (MPair z y) :=
              predEq_trans hm_bab (predEq_mPair_right hzab_y)
            have h4 : 3 <= A.deficiency [symB, symA, symB, symA] :=
              deficiency_ge_3_of_step A _ symA hm_bab'
                (mStep_t3_pair_out ha (Ne.symm hb.2.2.1) hz1 hz2 (Ne.symm hb.1) hy2)
            have hfac : IsFactor [symB, symA, symB, symA] [symB, symB, symA, symB, symA, symB, symB] :=
              Exists.intro [symB] (Exists.intro [symB, symB] rfl)
            exact Or.inr (Or.inr (Or.inl (Nat.le_trans h4 (A.deficiency_le_of_factor hfac))))
          . have h4 : 3 <= A.deficiency [symB, symA, symB, symB] :=
              deficiency_ge_3_of_step A _ symB hm_bab
                (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) hz1 (Ne.symm hb.2.2.1) hzab_ne1 hzab_y)
            exact Or.inl (Nat.le_trans h4 (A.deficiency_le_append_right [symB] _))
      . subst x
        have hy1 : y = s1 := by
          by_cases h : y = s1
          . exact h
          . exfalso
            have h1out : Not (LMem s1 [s2, y]) := by
              intro hm; rcases mem2_cases hm with e | e; exact ha.1 e; exact h e.symm
            have hb1_in : LMem (A.step s1 symB) [s2, y] := hl.2.2.1.elim (fun hm => False.elim (h1out hm)) id
            have hb1_12 : LMem (A.step s1 symB) [s1, s2] :=
              hl.2.2.2.elim (fun hm => False.elim (h1out hm)) (fun h' => h'.elim (fun hz => False.elim (hzout hz)) id)
            rcases mem2_cases hb1_12 with e | e
            . rcases mem2_cases hb1_in with e' | e'
              . exact ha.1 (e.symm.trans e')
              . exact h (e'.symm.trans e)
            . exact hz1 (t4_eq_z_of_eq_x hb e).symm
        subst y
        have hc3b := hc3.2 (Or.inr (And.intro rfl rfl))
        have hm_bab : PredEq (mRun A MEmpty [symB, symA, symB])
            (MPair z (A.step (A.step z symA) symB)) :=
          mRun_snoc_step A [symB, symA] symB hm_ba
            (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm (ha.2.2.1 z)))
        by_cases hzab : LMem (A.step (A.step z symA) symB) [s1, s2]
        . have hno := hc3b.elim id (fun hn => False.elim (hn hzab))
          have haz_nez : Not (A.step z symA = z) := fun e => hno (fun q hq => by
            have hs : OrbSub (fun r => A.step r symA) (MSing z) (MSing z) :=
              orbSub_of_closed (fun _ h => h) (fun r hr => by rw [hr]; exact e)
            exact Or.inl (hs q hq))
          have haaz_nez : Not (A.step (A.step z symA) symA = z) /\
              Not (A.step (A.step z symA) symA = A.step z symA) :=
            And.intro
              (fun e => hno (orbSub_of_closed (fun _ h => Or.inl h) (fun r hr => by
                rcases hr with rfl | rfl; exact Or.inr rfl; exact Or.inl e)))
              (fun e => hno (orbSub_of_closed (fun _ h => Or.inl h) (fun r hr => by
                rcases hr with rfl | rfl; exact Or.inr rfl; exact Or.inr e)))
          have hzab_1 : A.step (A.step z symA) symB = s1 := by
            rcases mem2_cases hzab with e | e
            . exact e
            . exact False.elim (haz_nez (t4_eq_z_of_eq_x hb e))
          have hzaab_ne2 : Not (A.step (A.step (A.step z symA) symA) symB = s2) :=
            fun e => haaz_nez.1 (t4_eq_z_of_eq_x hb e)
          have hzaab_ne1 : Not (A.step (A.step (A.step z symA) symA) symB = s1) := by
            intro e
            have hp := t4_inj_ne hb (e.trans hzab_1.symm) haaz_nez.2
            rcases mem2_cases hp.1 with h | h
            . rcases mem2_cases hp.2 with h' | h'
              . exact haaz_nez.2 (h.trans h'.symm)
              . exact ha.2.2.1 _ h'
            . exact ha.2.2.1 _ h
          have hm_baa : PredEq (mRun A MEmpty [symB, symA, symA])
              (MPair s1 (A.step (A.step z symA) symA)) :=
            mRun_snoc_step A [symB, symA] symA hm_ba
              (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 z)))
          have hm_baab : PredEq (mRun A MEmpty [symB, symA, symA, symB])
              (MPair z (A.step (A.step (A.step z symA) symA) symB)) :=
            mRun_snoc_step A [symB, symA, symA] symB hm_baa
              (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm (ha.2.2.1 _)))
          have h5 : 3 <= A.deficiency [symB, symA, symA, symB, symB] :=
            deficiency_ge_3_of_step A _ symB hm_baab
              (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) hz2 hz1 hzaab_ne2 hzaab_ne1)
          exact Or.inr (Or.inl (Nat.le_trans h5 (A.deficiency_le_append_right [symB] _)))
        . have h1 : Not (A.step (A.step z symA) symB = s1) := fun e => hzab (by rw [e]; exact List.mem_cons_self)
          have h2 : Not (A.step (A.step z symA) symB = s2) :=
            fun e => hzab (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have h4 : 3 <= A.deficiency [symB, symA, symB, symB] :=
            deficiency_ge_3_of_step A _ symB hm_bab
              (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 _)) hz2 hz1 h2 h1)
          exact Or.inl (Nat.le_trans h4 (A.deficiency_le_append_right [symB] _))

/-- Proposition 22: exact characterization of proper 3-compressible `(3, 4)`-automata. -/
theorem prop22_iff (A : BinSemiAut) {s1 s2 x y z : A.Q}
    (ha : IsType3 (fun q => A.step q symA) s1 s2)
    (hb : IsType4 (fun q => A.step q symB) x y z) :
    IsProper3Compressible A <-> Prop22Cond A s1 s2 x y z := by
  classical
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . have hl := prop22_l20 A ha hb hp
    refine And.intro hl (And.intro ?_ (And.intro ?_ ?_))
    . intro hz1 horb; subst z
      have hax : A.step x symA = x \/ A.step x symA = y := horb _ (inOrbSet_step (inOrbSet_of_mem rfl))
      have hay_of : A.step x symA = y -> A.step y symA = x \/ A.step y symA = y := fun e => by
        have hr := horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
        rw [e] at hr; exact hr
      refine not_proper_of_not_3comp A (not_3compressible_of_missing_invariant A
        (fun Q => PredEq Q MEmpty \/ PredEq Q (MSing s1) \/ PredEq Q (MPair s1 x) \/
          (A.step x symA = y /\ PredEq Q (MPair s1 y)))
        (Or.inl (predEq_refl _)) ?_ ?_) hp
      . intro Q c hQ
        rcases hQ with h | h | h | h <;> cases c
        . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_empty ha)))
        . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t4_empty hb)))
        . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t3_sing_in ha (Or.inl rfl))))
        . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB)
            (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
              (predEq_mPair_right hb.2.2.2.2.1)))))
        . have hstep := predEq_trans (predEq_mStep A h symA)
            (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.2.1))
          rcases hax with e | e
          . exact Or.inr (Or.inr (Or.inl (predEq_trans hstep (predEq_mPair_right e))))
          . exact Or.inr (Or.inr (Or.inr (And.intro e (predEq_trans hstep (predEq_mPair_right e)))))
        . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB)
            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm hb.2.1))
              (predEq_mPair_right hb.2.2.2.2.1)))))
        . have hstep := predEq_trans (predEq_mStep A h.2 symA)
            (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.2.2.1))
          rcases hay_of h.1 with e | e
          . exact Or.inr (Or.inr (Or.inl (predEq_trans hstep (predEq_mPair_right e))))
          . exact Or.inr (Or.inr (Or.inr (And.intro h.1 (predEq_trans hstep (predEq_mPair_right e)))))
        . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h.2 symB)
            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm hb.2.2.1))
              (predEq_mPair_right hb.2.2.2.2.1)))))
      . intro Q hQ
        rcases hQ with h | h | h | h
        . exact hasCardLe2_of_predEq A h (hasCardLe2_mEmpty A s1)
        . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s1)
        . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s1 x)
        . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A s1 y)
    . intro hz2; subst z
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro hx1; subst x
        by_cases hno : Not (OrbSub (fun q => A.step q symA) (MSing s2) (MPair s2 y))
        . exact Or.inl hno
        . by_cases hnb : Not (LMem (A.step (A.step s2 symA) symB) [s1, y])
          . exact Or.inr hnb
          . exfalso
            have horb : OrbSub (fun q => A.step q symA) (MSing s2) (MPair s2 y) :=
              Classical.byContradiction (fun hn => hno hn)
            have hb2a : LMem (A.step (A.step s2 symA) symB) [s1, y] :=
              Classical.byContradiction (fun hn => hnb hn)
            have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
            have ha2 : A.step s2 symA = s2 \/ A.step s2 symA = y := horb _ (inOrbSet_step (inOrbSet_of_mem rfl))
            rcases ha2 with ha2_2 | ha2_y
            . refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
                [MEmpty, MSing s1, MSing s2, MPair s1 s2]
                (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
              . intro P hP c
                rcases mem4_cases hP with rfl | rfl | rfl | rfl <;> cases c
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inl rfl)))
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.1) (Ne.symm hb.2.2.1))
                      (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right (ha12.trans ha2_2))))
                . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                    (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.1)
                      (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
              . intro P hP
                rcases mem4_cases hP with rfl | rfl | rfl | rfl
                . exact hasCardLe2_mEmpty A s1
                . exact hasCardLe2_mSing A s1
                . exact hasCardLe2_mSing A s2
                . exact hasCardLe2_mPair A s1 s2
            . have hay : A.step y symA = s2 \/ A.step y symA = y := by
                have hr := horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
                rw [ha2_y] at hr; exact hr
              have hby_y : A.step y symB = y := by
                rw [ha2_y] at hb2a
                rcases mem2_cases hb2a with e | e
                . exact False.elim (hb.2.2.1 (t4_eq_z_of_eq_x hb e))
                . exact e
              have hb1_y : A.step s1 symB = y := hb.2.2.2.1.trans hby_y
              refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
                [MEmpty, MSing s1, MSing s2, MPair s1 s2, MPair s1 y, MPair s2 y]
                (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
              . intro P hP c
                rcases List.mem_cons.mp hP with rfl | h1
                . cases c
                  . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
                  . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
                . rcases List.mem_cons.mp h1 with rfl | h2
                  . cases c
                    . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
                    . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inl rfl)))
                  . rcases List.mem_cons.mp h2 with rfl | h3
                    . cases c
                      . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
                      . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                          (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.1) (Ne.symm hb.2.2.1))
                            (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
                    . rcases List.mem_cons.mp h3 with rfl | h4
                      . cases c
                        . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right (ha12.trans ha2_y))))
                        . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.1)
                              (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
                      . rcases List.mem_cons.mp h4 with rfl | h5
                        . cases c
                          . rcases hay with e | e
                            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                                (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) hb.1) (predEq_mPair_right e)))
                            . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                                (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) hb.1) (predEq_mPair_right e)))
                          . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_xy hb) (predEq_mPair_right hb1_y)))
                        . rcases List.mem_singleton.mp h5 with rfl
                          cases c
                          . rcases hay with e | e
                            . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                                (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
                                  (predEq_mPair_right e)))
                            . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                                (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
                                  (predEq_mPair_right e)))
                          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm hb.2.2.1))
                                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s2 s1))))
              . intro P hP
                rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
                rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s1
                rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A s2
                rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 s2
                rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s1 y
                rcases List.mem_singleton.mp h5 with rfl; exact hasCardLe2_mPair A s2 y
      . intro hy1; subst y
        by_cases hna : Not (SetPairEq (A.step s2 symA) (A.step x symA) s2 x)
        . exact Or.inl hna
        . by_cases hnb : Not (SetPairEq (A.step (A.step s2 symA) symB) (A.step (A.step x symA) symB) s1 x)
          . exact Or.inr hnb
          . exfalso
            have hspa : SetPairEq (A.step s2 symA) (A.step x symA) s2 x :=
              Classical.byContradiction (fun hn => hna hn)
            have hspb : SetPairEq (A.step (A.step s2 symA) symB) (A.step (A.step x symA) symB) s1 x :=
              Classical.byContradiction (fun hn => hnb hn)
            have hbx1 : A.step x symB = s1 := by
              have hb2x : A.step s2 symB = x := hb.2.2.2.2.1
              rcases hspa with h | h <;> rcases hspb with h' | h'
              . exfalso; rw [h.1, hb2x] at h'; exact hb.1 h'.1
              . rw [h.2] at h'; exact h'.2
              . rw [h.1] at h'; exact h'.1
              . exfalso; rw [h.2, hb2x] at h'; exact hb.1 h'.2
            have ha12 : A.step s1 symA = A.step s2 symA := ha.2.1
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s1, MSing s2, MPair s2 x, MPair s1 x, MPair s1 s2]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases List.mem_cons.mp hP with rfl | h1
              . cases c
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
              . rcases List.mem_cons.mp h1 with rfl | h2
                . cases c
                  . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
                  . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inr rfl)))
                . rcases List.mem_cons.mp h2 with rfl | h3
                  . cases c
                    . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
                    . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm ha.1))
                          (predEq_mPair_right hb.2.2.2.2.1)))
                  . rcases List.mem_cons.mp h3 with rfl | h4
                    . cases c
                      . rcases hspa with h | h
                        . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
                              (predEq_mPair_right h.2)))
                        . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
                              (predEq_mPair_right h.2)))
                      . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm hb.2.1))
                            (predEq_mPair_right hb.2.2.2.2.1)))
                    . rcases List.mem_cons.mp h4 with rfl | h5
                      . cases c
                        . rcases hspa with h | h
                          . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                              (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.1))
                                (predEq_mPair_right h.2)))
                          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                              (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.1))
                                (predEq_mPair_right h.2)))
                        . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                            (predEq_trans (predEq_mStep A (predEq_mPair_comm s1 x) symB)
                              (predEq_trans (mStep_t4_pair_xy hb)
                                (predEq_trans (predEq_mPair_right hbx1) (predEq_mPair_comm s2 s1)))))
                      . rcases List.mem_singleton.mp h5 with rfl
                        cases c
                        . rcases hspa with h | h
                          . exact Exists.intro (MPair s1 s2) (And.intro (by simp)
                              (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right (ha12.trans h.1))))
                          . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                              (predEq_trans (mStep_t3_pair_xy ha) (predEq_mPair_right (ha12.trans h.1))))
                        . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.1)
                              (predEq_mPair_right hb.2.2.2.2.1)))
            . intro P hP
              rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
              rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s1
              rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A s2
              rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s2 x
              rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s1 x
              rcases List.mem_singleton.mp h5 with rfl; exact hasCardLe2_mPair A s1 s2
      . intro h1out hsp
        have h1x : Not (s1 = x) := fun e => h1out (by rw [e]; exact List.mem_cons_self)
        have h1y : Not (s1 = y) := fun e => h1out (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hb1_y : A.step s1 symB = y := by
          rcases hl.2.2.1 with h | h
          . exact False.elim (h1out h)
          . rcases mem2_cases h with e | e
            . exact False.elim (ha.1 (t4_eq_z_of_eq_x hb e))
            . exact e
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
          [MEmpty, MSing s1, MSing s2, MPair s2 y, MPair s2 x, MPair s1 y, MPair s1 x]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
        . intro P hP c
          rcases List.mem_cons.mp hP with rfl | h1
          . cases c
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
            . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
          . rcases List.mem_cons.mp h1 with rfl | h2
            . cases c
              . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
              . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out hb h1x h1y) (predEq_mPair_right hb1_y)))
            . rcases List.mem_cons.mp h2 with rfl | h3
              . cases c
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inr rfl)))
                . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                    (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
                      (predEq_mPair_right hb.2.2.2.2.1)))
              . rcases List.mem_cons.mp h3 with rfl | h4
                . cases c
                  . rcases hsp with h | h
                    . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                        (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
                          (predEq_mPair_right h.2)))
                    . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                        (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
                          (predEq_mPair_right h.2)))
                  . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                      (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm hb.2.2.1))
                        (predEq_mPair_right hb.2.2.2.2.1)))
                . rcases List.mem_cons.mp h4 with rfl | h5
                  . cases c
                    . rcases hsp with h | h
                      . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                          (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
                            (predEq_mPair_right h.1)))
                      . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                          (predEq_trans (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
                            (predEq_mPair_right h.1)))
                    . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                        (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm hb.2.1))
                          (predEq_mPair_right hb.2.2.2.2.1)))
                  . rcases List.mem_cons.mp h5 with rfl | h6
                    . cases c
                      . rcases hsp with h | h
                        . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) h1y) (predEq_mPair_right h.2)))
                        . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) h1y) (predEq_mPair_right h.2)))
                      . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) h1y)
                            (predEq_mPair_right hb1_y)))
                    . rcases List.mem_singleton.mp h6 with rfl
                      cases c
                      . rcases hsp with h | h
                        . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) h1x) (predEq_mPair_right h.1)))
                        . exact Exists.intro (MPair s1 y) (And.intro (by simp)
                            (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) h1x) (predEq_mPair_right h.1)))
                      . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) h1x)
                            (predEq_mPair_right hb1_y)))
        . intro P hP
          rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
          rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s1
          rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A s2
          rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s2 y
          rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s2 x
          rcases List.mem_cons.mp h5 with rfl | h6; exact hasCardLe2_mPair A s1 y
          rcases List.mem_singleton.mp h6 with rfl; exact hasCardLe2_mPair A s1 x
    . intro hzout
      have hz1 : Not (z = s1) := fun e => hzout (by rw [e]; exact List.mem_cons_self)
      have hz2 : Not (z = s2) := fun e => hzout (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      refine And.intro ?_ ?_
      . intro hxy haz
        have hx1 := hxy.1; subst x
        refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
          [MEmpty, MSing s1, MSing z, MPair s1 z]
          (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
        . intro P hP c
          rcases mem4_cases hP with rfl | rfl | rfl | rfl <;> cases c
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
          . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_empty hb))
          . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
          . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inl rfl)))
          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
              (predEq_trans (mStep_t3_sing_out ha hz1 hz2) (predEq_mPair_right haz)))
          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
              (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s1))))
          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
              (predEq_trans (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hz1)) (predEq_mPair_right haz)))
          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
              (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm hz1))
                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s1))))
        . intro P hP
          rcases mem4_cases hP with rfl | rfl | rfl | rfl
          . exact hasCardLe2_mEmpty A s1
          . exact hasCardLe2_mSing A s1
          . exact hasCardLe2_mSing A z
          . exact hasCardLe2_mPair A s1 z
      . intro hsp
        by_cases hno : Not (OrbSub (fun q => A.step q symA) (MSing z) (MPair z (A.step z symA)))
        . exact Or.inl hno
        . by_cases hnb : Not (LMem (A.step (A.step z symA) symB) [s1, s2])
          . exact Or.inr hnb
          . exfalso
            have horb : OrbSub (fun q => A.step q symA) (MSing z) (MPair z (A.step z symA)) :=
              Classical.byContradiction (fun hn => hno hn)
            have hzab : LMem (A.step (A.step z symA) symB) [s1, s2] :=
              Classical.byContradiction (fun hn => hnb hn)
            have haaz : A.step (A.step z symA) symA = z \/ A.step (A.step z symA) symA = A.step z symA :=
              horb _ (inOrbSet_step (inOrbSet_step (inOrbSet_of_mem rfl)))
            have h1in : s1 = x \/ s1 = y := by
              rcases hsp with h | h; exact Or.inl h.1.symm; exact Or.inr h.2.symm
            have h2in : s2 = x \/ s2 = y := by
              rcases hsp with h | h; exact Or.inr h.2.symm; exact Or.inl h.1.symm
            have hx12 : x = s1 \/ x = s2 := by
              rcases hsp with h | h; exact Or.inl h.1; exact Or.inr h.1
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s1, MSing z, MPair s1 z, MPair s2 z, MPair s1 (A.step z symA)]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              have ret_zx : forall R : A.Q -> Prop, PredEq R (MPair z x) ->
                  Exists fun P' => LMem P'
                    [MEmpty, MSing s1, MSing z, MPair s1 z, MPair s2 z, MPair s1 (A.step z symA)] /\
                    PredEq R P' := fun R hR => by
                rcases hx12 with e | e
                . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                    (predEq_trans hR (predEq_trans (predEq_mPair_right e) (predEq_mPair_comm z s1))))
                . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                    (predEq_trans hR (predEq_trans (predEq_mPair_right e) (predEq_mPair_comm z s2))))
              rcases List.mem_cons.mp hP with rfl | h1
              . cases c
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_empty ha))
                . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_empty hb))
              . rcases List.mem_cons.mp h1 with rfl | h2
                . cases c
                  . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t3_sing_in ha (Or.inl rfl)))
                  . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_sing_in hb h1in))
                . rcases List.mem_cons.mp h2 with rfl | h3
                  . cases c
                    . exact Exists.intro (MPair s1 (A.step z symA)) (And.intro (by simp)
                        (mStep_t3_sing_out ha hz1 hz2))
                    . exact ret_zx _ (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
                        (predEq_mPair_right hb.2.2.2.2.1))
                  . rcases List.mem_cons.mp h3 with rfl | h4
                    . cases c
                      . exact Exists.intro (MPair s1 (A.step z symA)) (And.intro (by simp)
                          (mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm hz1)))
                      . exact ret_zx _ (predEq_trans (mStep_t4_pair_hit_left hb h1in (Ne.symm hz1))
                          (predEq_mPair_right hb.2.2.2.2.1))
                    . rcases List.mem_cons.mp h4 with rfl | h5
                      . cases c
                        . exact Exists.intro (MPair s1 (A.step z symA)) (And.intro (by simp)
                            (mStep_t3_pair_hit_left ha (Or.inr rfl) (Ne.symm hz2)))
                        . exact ret_zx _ (predEq_trans (mStep_t4_pair_hit_left hb h2in (Ne.symm hz2))
                            (predEq_mPair_right hb.2.2.2.2.1))
                      . rcases List.mem_singleton.mp h5 with rfl
                        cases c
                        . have hstep := mStep_t3_pair_hit_left ha (Or.inl rfl) (Ne.symm (ha.2.2.1 z))
                          rcases haaz with e | e
                          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                              (predEq_trans hstep (predEq_mPair_right e)))
                          . exact Exists.intro (MPair s1 (A.step z symA)) (And.intro (by simp)
                              (predEq_trans hstep (predEq_mPair_right e)))
                        . have hstep := mStep_t4_pair_hit_left hb h1in (Ne.symm (ha.2.2.1 z))
                          rcases mem2_cases hzab with e | e
                          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                              (predEq_trans hstep (predEq_trans (predEq_mPair_right e) (predEq_mPair_comm z s1))))
                          . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                              (predEq_trans hstep (predEq_trans (predEq_mPair_right e) (predEq_mPair_comm z s2))))
            . intro P hP
              rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
              rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s1
              rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A z
              rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 z
              rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s2 z
              rcases List.mem_singleton.mp h5 with rfl; exact hasCardLe2_mPair A s1 (A.step z symA)
  . have hw_in : InLSound [symB, symB, symA, symA, symA, symB, symB] :=
      Exists.intro [] (Exists.intro 0 (Or.inl rfl))
    have hw := prop22_words A ha hb hc _ hw_in
    have hcomp : IsKCompressible A 3 := by
      rcases hw with h | h | h | h
      . exact is3Comp_of_word A _ (by decide) h
      . exact is3Comp_of_word A _ (by decide) h
      . exact is3Comp_of_word A _ (by decide) h
      . exact is3Comp_of_word A _ (by decide) h
    exact And.intro hcomp (type3_type4_short_lt3 A ha hb hc.1)

/-! ## Section 3: Proposition 25 (`(4, 4)`-Automata) -/

/-- Lemma 23 properness guard for a `(4, 4)`-automaton (`a = [s1, s2]\s3`, `b = [x, y]\z`). -/
def Lemma23Cond (A : BinSemiAut) (s1 s2 s3 x y z : A.Q) : Prop :=
  (LMem x [s1, s2] \/ LMem z [s1, s2]) /\
  (LMem z [s1, s2] \/ LMem s3 [x, y] \/ LMem (A.step z symA) [x, y]) /\
  (LMem s3 [x, y] \/ LMem (A.step s3 symB) [x, y]) /\
  (LMem s1 [x, y] \/ LMem s3 [x, y]) /\
  (LMem s3 [x, y] \/ LMem z [s1, s2] \/ LMem (A.step s3 symB) [s1, s2]) /\
  (LMem z [s1, s2] \/ LMem (A.step z symA) [s1, s2])

/-- Exact characterization predicate of Proposition 25 for a `(4, 4)`-automaton. -/
def Prop25Cond (A : BinSemiAut) (s1 s2 s3 x y z : A.Q) : Prop :=
  Lemma23Cond A s1 s2 s3 x y z /\
  (z = s1 -> y = s3 /\ (Not (A.step x symA = s2) \/ Not (A.step s2 symB = s3))) /\
  (z = s2 -> Not (LMem s3 [x, y]) -> LMem s1 [x, y] /\ LMem (A.step s3 symB) [x, y]) /\
  (z = s2 ->
    (y = s3 -> Not (A.step x symA = s2) \/ Not (A.step s1 symB = s3)) /\
    (x = s3 -> Not (A.step y symA = s2) \/ Not (A.step s1 symB = y))) /\
  (Not (LMem z [s1, s2]) -> y = s3)

/-- Lemma 23 necessity: every proper 3-compressible `(4, 4)`-automaton satisfies `Lemma23Cond`. -/
private theorem prop25_l23 (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hp : IsProper3Compressible A) :
    Lemma23Cond A s1 s2 s3 x y z := by
  classical
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s3) := mStep_t4_empty ha
  have hm_b : PredEq (mRun A MEmpty [symB]) (MSing z) := mStep_t4_empty hb
  have hm_aa : PredEq (mRun A MEmpty [symA, symA]) (MPair s3 s1) :=
    mRun_snoc_step A [symA] symA hm_a
      (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
        (predEq_mPair_right ha.2.2.2.2.1))
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair z x) :=
    mRun_snoc_step A [symB] symB hm_b
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
        (predEq_mPair_right hb.2.2.2.2.1))
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  . by_cases h : LMem x [s1, s2] \/ LMem z [s1, s2]
    . exact h
    . have hx1 : Not (x = s1) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have hx2 : Not (x = s2) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hz1 : Not (z = s1) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_self))
      have hz2 : Not (z = s2) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim (not_proper_of_short A [symB, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symB, symB] symA hm_bb
          (mStep_t4_pair_out ha (Ne.symm hb.2.1) hz1 hz2 hx1 hx2)) hp)
  . by_cases h : LMem z [s1, s2] \/ LMem s3 [x, y] \/ LMem (A.step z symA) [x, y]
    . exact h
    . have hz1 : Not (z = s1) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have hz2 : Not (z = s2) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have h3x : Not (s3 = x) := fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_self)))
      have h3y : Not (s3 = y) :=
        fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hazx : Not (A.step z symA = x) := fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_self)))
      have hazy : Not (A.step z symA = y) :=
        fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hm_ba : PredEq (mRun A MEmpty [symB, symA]) (MPair s3 (A.step z symA)) :=
        mRun_snoc_step A [symB] symA hm_b (mStep_t4_sing_out ha hz1 hz2)
      exact False.elim (not_proper_of_short A [symB, symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symB, symA] symB hm_ba
          (mStep_t4_pair_out hb (Ne.symm (ha.2.2.2.2.2.1 z)) h3x h3y hazx hazy)) hp)
  . by_cases h : LMem s3 [x, y] \/ LMem (A.step s3 symB) [x, y]
    . exact h
    . have h3x : Not (s3 = x) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have h3y : Not (s3 = y) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hb3x : Not (A.step s3 symB = x) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_self))
      have hb3y : Not (A.step s3 symB = y) :=
        fun e => h (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair z (A.step s3 symB)) :=
        mRun_snoc_step A [symA] symB hm_a (mStep_t4_sing_out hb h3x h3y)
      exact False.elim (not_proper_of_short A [symA, symB, symB] (by decide)
        (deficiency_ge_3_of_step A [symA, symB] symB hm_ab
          (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 s3))
            (Ne.symm hb.2.1) (Ne.symm hb.2.2.1) hb3x hb3y)) hp)
  . by_cases h : LMem s1 [x, y] \/ LMem s3 [x, y]
    . exact h
    . have h1x : Not (s1 = x) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have h1y : Not (s1 = y) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have h3x : Not (s3 = x) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_self))
      have h3y : Not (s3 = y) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim (not_proper_of_short A [symA, symA, symB] (by decide)
        (deficiency_ge_3_of_step A [symA, symA] symB hm_aa
          (mStep_t4_pair_out hb (Ne.symm ha.2.1) h3x h3y h1x h1y)) hp)
  . by_cases h : LMem s3 [x, y] \/ LMem z [s1, s2] \/ LMem (A.step s3 symB) [s1, s2]
    . exact h
    . have h3x : Not (s3 = x) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have h3y : Not (s3 = y) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hz1 : Not (z = s1) := fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_self)))
      have hz2 : Not (z = s2) :=
        fun e => h (Or.inr (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hb31 : Not (A.step s3 symB = s1) := fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_self)))
      have hb32 : Not (A.step s3 symB = s2) :=
        fun e => h (Or.inr (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
      have hm_ab : PredEq (mRun A MEmpty [symA, symB]) (MPair z (A.step s3 symB)) :=
        mRun_snoc_step A [symA] symB hm_a (mStep_t4_sing_out hb h3x h3y)
      exact False.elim (not_proper_of_short A [symA, symB, symA] (by decide)
        (deficiency_ge_3_of_step A [symA, symB] symA hm_ab
          (mStep_t4_pair_out ha (Ne.symm (hb.2.2.2.2.2.1 s3)) hz1 hz2 hb31 hb32)) hp)
  . by_cases h : LMem z [s1, s2] \/ LMem (A.step z symA) [s1, s2]
    . exact h
    . have hz1 : Not (z = s1) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_self))
      have hz2 : Not (z = s2) := fun e => h (Or.inl (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have haz1 : Not (A.step z symA = s1) := fun e => h (Or.inr (by rw [e]; exact List.mem_cons_self))
      have haz2 : Not (A.step z symA = s2) :=
        fun e => h (Or.inr (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      have hm_ba : PredEq (mRun A MEmpty [symB, symA]) (MPair s3 (A.step z symA)) :=
        mRun_snoc_step A [symB] symA hm_b (mStep_t4_sing_out ha hz1 hz2)
      exact False.elim (not_proper_of_short A [symB, symA, symA] (by decide)
        (deficiency_ge_3_of_step A [symB, symA] symA hm_ba
          (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 z))
            (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) haz1 haz2)) hp)

/-- Lemma 23 sufficiency for properness: `Lemma23Cond` implies every word of length `<= 3` has `df < 3`. -/
private theorem type4_type4_short_lt3 (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hl : Lemma23Cond A s1 s2 s3 x y z) :
    forall w : BinWord, w.length <= 3 -> A.deficiency w < 3 := by
  classical
  refine short_lt_3_of_step2 A s1
    (fun P => PredEq P (MSing s3) \/ PredEq P (MSing z))
    (fun P => PredEq P (MSing s3) \/ PredEq P (MSing z) \/
      PredEq P (MPair s3 s1) \/ PredEq P (MPair z x) \/
      (Not (LMem s3 [x, y]) /\ PredEq P (MPair z (A.step s3 symB))) \/
      (Not (LMem z [s1, s2]) /\ PredEq P (MPair s3 (A.step z symA))))
    ?_ ?_ ?_ ?_ ?_
  . intro c; cases c
    . exact Or.inl (mStep_t4_empty ha)
    . exact Or.inr (mStep_t4_empty hb)
  . intro P c hP
    rcases hP with h | h <;> cases c
    . exact Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symA)
        (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
          (predEq_mPair_right ha.2.2.2.2.1)))))
    . by_cases h3 : LMem s3 [x, y]
      . exact Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB) (mStep_t4_sing_in hb (mem2_cases h3))))
      . have h3x : Not (s3 = x) := fun e => h3 (by rw [e]; exact List.mem_cons_self)
        have h3y : Not (s3 = y) := fun e => h3 (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro h3
          (predEq_trans (predEq_mStep A h symB) (mStep_t4_sing_out hb h3x h3y)))))))
    . by_cases hz : LMem z [s1, s2]
      . exact Or.inl (predEq_trans (predEq_mStep A h symA) (mStep_t4_sing_in ha (mem2_cases hz)))
      . have hz1 : Not (z = s1) := fun e => hz (by rw [e]; exact List.mem_cons_self)
        have hz2 : Not (z = s2) := fun e => hz (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hz
          (predEq_trans (predEq_mStep A h symA) (mStep_t4_sing_out ha hz1 hz2)))))))
    . exact Or.inr (Or.inr (Or.inr (Or.inl (predEq_trans (predEq_mStep A h symB)
        (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
          (predEq_mPair_right hb.2.2.2.2.1))))))
  . intro P hP
    rcases hP with h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A z)
  . intro P hP
    rcases hP with h | h | h | h | h | h
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A s3)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mSing A z)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A s3 s1)
    . exact hasCardLe2_of_predEq A h (hasCardLe2_mPair A z x)
    . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A z (A.step s3 symB))
    . exact hasCardLe2_of_predEq A h.2 (hasCardLe2_mPair A s3 (A.step z symA))
  . intro P c hP
    rcases hP with h | h | h | h | h | h <;> cases c
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t4_sing ha s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t4_sing hb s3)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t4_sing ha z)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t4_sing hb z)
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA) (hasCardLe2_t4_pair_hit ha (Or.inr (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB)
        (hasCardLe2_t4_pair_hit hb (hl.2.2.2.1.elim Or.inr Or.inl))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symA)
        (hasCardLe2_t4_pair_hit ha (hl.1.elim Or.inr Or.inl))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h symB) (hasCardLe2_t4_pair_hit hb (Or.inr (by simp)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symA)
        (hasCardLe2_t4_pair_hit ha (hl.2.2.2.2.1.elim (fun hm => False.elim (h.1 hm)) id))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symB)
        (hasCardLe2_t4_pair_hit hb (Or.inr (hl.2.2.1.elim (fun hm => False.elim (h.1 hm)) id)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symA)
        (hasCardLe2_t4_pair_hit ha (Or.inr (hl.2.2.2.2.2.elim (fun hm => False.elim (h.1 hm)) id)))
    . exact hasCardLe2_of_predEq A (predEq_mStep A h.2 symB)
        (hasCardLe2_t4_pair_hit hb (hl.2.1.elim (fun hm => False.elim (h.1 hm)) id))

/-- Proposition 25 witnesses: under `Prop25Cond`, one of `b^2a^2`, `b^2ab^2`, `a^2b^2`, or `a^2ba^2`
3-compresses `A`. -/
theorem prop25_words (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType4 (fun q => A.step q symB) x y z)
    (hc : Prop25Cond A s1 s2 s3 x y z) :
    3 <= A.deficiency [symB, symB, symA, symA] \/
    3 <= A.deficiency [symB, symB, symA, symB, symB] \/
    3 <= A.deficiency [symA, symA, symB, symB] \/
    3 <= A.deficiency [symA, symA, symB, symA, symA] := by
  classical
  have hl := hc.1
  have hm_a : PredEq (mRun A MEmpty [symA]) (MSing s3) := mStep_t4_empty ha
  have hm_b : PredEq (mRun A MEmpty [symB]) (MSing z) := mStep_t4_empty hb
  have hm_aa : PredEq (mRun A MEmpty [symA, symA]) (MPair s3 s1) :=
    mRun_snoc_step A [symA] symA hm_a
      (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
        (predEq_mPair_right ha.2.2.2.2.1))
  have hm_bb : PredEq (mRun A MEmpty [symB, symB]) (MPair z x) :=
    mRun_snoc_step A [symB] symB hm_b
      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
        (predEq_mPair_right hb.2.2.2.2.1))
  by_cases hz1 : z = s1
  . subst z
    have h1 := hc.2.1 rfl
    have hy3 := h1.1; subst y
    have hax_ne1 : Not (A.step x symA = s1) := fun e => hb.1 (t4_eq_z_of_eq_x ha e)
    have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s3 (A.step x symA)) :=
      mRun_snoc_step A [symB, symB] symA hm_bb (mStep_t4_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.2.1))
    by_cases hax2 : A.step x symA = s2
    . have hb2_ne3 : Not (A.step s2 symB = s3) := h1.2.elim (fun hn => False.elim (hn hax2)) id
      have hb2_nex : Not (A.step s2 symB = x) := fun e => ha.1 (t4_eq_z_of_eq_x hb e).symm
      have hm_bba' : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s3 s2) :=
        predEq_trans hm_bba (predEq_mPair_right hax2)
      have hm_bbab : PredEq (mRun A MEmpty [symB, symB, symA, symB]) (MPair s1 (A.step s2 symB)) :=
        mRun_snoc_step A [symB, symB, symA] symB hm_bba'
          (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm ha.2.2.1))
      exact Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_bbab
        (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 s2))
          (Ne.symm hb.2.1) ha.2.1 hb2_nex hb2_ne3)))
    . exact Or.inl (deficiency_ge_3_of_step A _ symA hm_bba
        (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 x))
          (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) hax_ne1 hax2))
  . by_cases hz2 : z = s2
    . subst z
      by_cases h3in : LMem s3 [x, y]
      . rcases mem2_cases h3in with h3x | h3y
        . have hx3 := h3x.symm; subst x
          have h3b := (hc.2.2.2.1 rfl).2 rfl
          have hay_ne1 : Not (A.step y symA = s1) := fun e => hb.1 (t4_eq_z_of_eq_x ha e).symm
          have hm_aab : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 (A.step s1 symB)) :=
            mRun_snoc_step A [symA, symA] symB hm_aa
              (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm ha.2.1))
          have hb1_ne3 : Not (A.step s1 symB = s3) := fun e => ha.1 (t4_eq_z_of_eq_x hb e)
          by_cases hb1_y : A.step s1 symB = y
          . have hay_ne2 : Not (A.step y symA = s2) := h3b.elim id (fun hn => False.elim (hn hb1_y))
            have hm_aab' : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 y) :=
              predEq_trans hm_aab (predEq_mPair_right hb1_y)
            have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step y symA)) :=
              mRun_snoc_step A [symA, symA, symB] symA hm_aab'
                (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
            exact Or.inr (Or.inr (Or.inr (deficiency_ge_3_of_step A _ symA hm_aaba
              (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 y))
                (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) hay_ne1 hay_ne2))))
          . exact Or.inr (Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_aab
              (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 s1))
                ha.2.2.1 (Ne.symm hb.2.2.1) hb1_ne3 hb1_y))))
        . have hy3 := h3y.symm; subst y
          have h3a := (hc.2.2.2.1 rfl).1 rfl
          have hax_ne1 : Not (A.step x symA = s1) := fun e => hb.1 (t4_eq_z_of_eq_x ha e)
          have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s3 (A.step x symA)) :=
            mRun_snoc_step A [symB, symB] symA hm_bb
              (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
          by_cases hax2 : A.step x symA = s2
          . have hb1_ne3 : Not (A.step s1 symB = s3) := h3a.elim (fun hn => False.elim (hn hax2)) id
            have hb1_nex : Not (A.step s1 symB = x) := fun e => ha.1 (t4_eq_z_of_eq_x hb e)
            have hm_aab : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 (A.step s1 symB)) :=
              mRun_snoc_step A [symA, symA] symB hm_aa
                (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm ha.2.1))
            exact Or.inr (Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_aab
              (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 s1))
                (Ne.symm hb.2.1) ha.2.2.1 hb1_nex hb1_ne3))))
          . exact Or.inl (deficiency_ge_3_of_step A _ symA hm_bba
              (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 x))
                (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) hax_ne1 hax2))
      . have h2 := hc.2.2.1 rfl h3in
        have ha2_ne1 : Not (A.step s2 symA = s1) := fun e => ha.2.2.1 (t4_eq_z_of_eq_x ha e)
        rcases mem2_cases h2.1 with h1x | h1y
        . have hx1 := h1x.symm; subst x
          have h3_ney : Not (s3 = y) := fun e => h3in (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have ha12 : A.step s1 symA = A.step s2 symA := ha.2.2.2.1
          have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s3 (A.step s2 symA)) :=
            mRun_snoc_step A [symB, symB] symA hm_bb
              (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                (predEq_trans (mStep_t4_pair_xy ha) (predEq_mPair_right ha12)))
          by_cases ha2_2 : A.step s2 symA = s2
          . have hm_bba' : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s3 s2) :=
              predEq_trans hm_bba (predEq_mPair_right ha2_2)
            have h4 : 3 <= A.deficiency [symB, symB, symA, symB] :=
              deficiency_ge_3_of_step A _ symB hm_bba'
                (mStep_t4_pair_out hb (Ne.symm ha.2.2.1) (Ne.symm ha.2.1) h3_ney
                  (Ne.symm ha.1) (Ne.symm hb.2.2.1))
            exact Or.inr (Or.inl (Nat.le_trans h4 (A.deficiency_le_append_left [symB, symB, symA, symB] [symB])))
          . exact Or.inl (deficiency_ge_3_of_step A _ symA hm_bba
              (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 s2))
                (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) ha2_ne1 ha2_2))
        . have hy1 := h1y.symm; subst y
          have hx_ne3 : Not (x = s3) := fun e => h3in (by rw [e]; exact List.mem_cons_self)
          have hb3_1 : A.step s3 symB = s1 := by
            rcases mem2_cases h2.2 with e | e
            . exact False.elim (ha.2.2.1 (t4_eq_z_of_eq_x hb e).symm)
            . exact e
          by_cases ha2_2 : A.step s2 symA = s2
          . have hax_ne1 : Not (A.step x symA = s1) := fun e => hx_ne3 (t4_eq_z_of_eq_x ha e)
            have hax_ne2 : Not (A.step x symA = s2) := by
              intro e
              have hp := t4_inj_ne ha (e.trans ha2_2.symm) hb.2.1
              rcases mem2_cases hp.1 with h | h; exact hb.1 h; exact hb.2.1 h
            have hm_bba : PredEq (mRun A MEmpty [symB, symB, symA]) (MPair s3 (A.step x symA)) :=
              mRun_snoc_step A [symB, symB] symA hm_bb
                (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
            exact Or.inl (deficiency_ge_3_of_step A _ symA hm_bba
              (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 x))
                (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) hax_ne1 hax_ne2))
          . have hm_aab : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair s2 s1) :=
              mRun_snoc_step A [symA, symA] symB hm_aa
                (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm ha.2.1))
                  (predEq_mPair_right hb3_1))
            have ha12 : A.step s1 symA = A.step s2 symA := ha.2.2.2.1
            have hm_aaba : PredEq (mRun A MEmpty [symA, symA, symB, symA]) (MPair s3 (A.step s2 symA)) :=
              mRun_snoc_step A [symA, symA, symB] symA hm_aab
                (predEq_trans (predEq_mStep A (predEq_mPair_comm s2 s1) symA)
                  (predEq_trans (mStep_t4_pair_xy ha) (predEq_mPair_right ha12)))
            exact Or.inr (Or.inr (Or.inr (deficiency_ge_3_of_step A _ symA hm_aaba
              (mStep_t4_pair_out ha (Ne.symm (ha.2.2.2.2.2.1 s2))
                (Ne.symm ha.2.1) (Ne.symm ha.2.2.1) ha2_ne1 ha2_2))))
    . have hzout : Not (LMem z [s1, s2]) := by
        intro hm; rcases mem2_cases hm with e | e; exact hz1 e; exact hz2 e
      have hy3 := hc.2.2.2.2 hzout; subst y
      have hx12 : x = s1 \/ x = s2 := mem2_cases (hl.1.elim id (fun hm => False.elim (hzout hm)))
      rcases hx12 with hx1 | hx2
      . subst x
        have hb3_ne1 : Not (A.step s3 symB = s1) := fun e => hb.2.2.1 (t4_eq_z_of_eq_x hb e)
        have hm_aab : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair z (A.step s3 symB)) :=
          mRun_snoc_step A [symA, symA] symB hm_aa
            (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm ha.2.1))
        by_cases hb3_2 : A.step s3 symB = s2
        . have hm_aab' : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair z s2) :=
            predEq_trans hm_aab (predEq_mPair_right hb3_2)
          exact Or.inr (Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_aab'
            (mStep_t4_pair_out hb hz2 hz1 (Ne.symm hb.2.2.1) (Ne.symm ha.1) ha.2.2.1))))
        . have h4 : 3 <= A.deficiency [symA, symA, symB, symA] :=
            deficiency_ge_3_of_step A _ symA hm_aab
              (mStep_t4_pair_out ha (Ne.symm (hb.2.2.2.2.2.1 s3)) hz1 hz2 hb3_ne1 hb3_2)
          exact Or.inr (Or.inr (Or.inr (Nat.le_trans h4 (A.deficiency_le_append_left [symA, symA, symB, symA] [symA]))))
      . subst x
        have hb1_ne2 : Not (A.step s1 symB = s2) := fun e => hz1 (t4_eq_z_of_eq_x hb e).symm
        have hm_aab : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair z (A.step s1 symB)) :=
          mRun_snoc_step A [symA, symA] symB hm_aa
            (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm ha.2.1))
        by_cases hb1_3 : A.step s1 symB = s3
        . have hm_aab' : PredEq (mRun A MEmpty [symA, symA, symB]) (MPair z s3) :=
            predEq_trans hm_aab (predEq_mPair_right hb1_3)
          have h4 : 3 <= A.deficiency [symA, symA, symB, symA] :=
            deficiency_ge_3_of_step A _ symA hm_aab'
              (mStep_t4_pair_out ha (Ne.symm hb.2.2.1) hz1 hz2 (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
          exact Or.inr (Or.inr (Or.inr (Nat.le_trans h4 (A.deficiency_le_append_left [symA, symA, symB, symA] [symA]))))
        . exact Or.inr (Or.inr (Or.inl (deficiency_ge_3_of_step A _ symB hm_aab
            (mStep_t4_pair_out hb (Ne.symm (hb.2.2.2.2.2.1 s1)) hz2 (Ne.symm hb.2.2.1) hb1_ne2 hb1_3))))

/-- Proposition 25: exact characterization of proper 3-compressible `(4, 4)`-automata. -/
theorem prop25_iff (A : BinSemiAut) {s1 s2 s3 x y z : A.Q}
    (ha : IsType4 (fun q => A.step q symA) s1 s2 s3)
    (hb : IsType4 (fun q => A.step q symB) x y z) :
    IsProper3Compressible A <-> Prop25Cond A s1 s2 s3 x y z := by
  classical
  refine Iff.intro (fun hp => ?_) (fun hc => ?_)
  . have hl := prop25_l23 A ha hb hp
    refine And.intro hl (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    . intro hz1; subst z
      have hy3 : y = s3 := by
        by_cases h : y = s3
        . exact h
        . exfalso
          have hx3 : x = s3 := by
            rcases hl.2.2.2.1 with h1 | h3
            . rcases mem2_cases h1 with e | e
              . exact False.elim (hb.2.1 e.symm)
              . exact False.elim (hb.2.2.1 e.symm)
            . rcases mem2_cases h3 with e | e
              . exact e.symm
              . exact False.elim (h e.symm)
          subst x
          refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
            [MEmpty, MSing s3, MSing s1, MPair s1 s3]
            (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
          . intro P hP c
            rcases mem4_cases hP with rfl | rfl | rfl | rfl <;> cases c
            . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_empty hb))
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                  (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
            . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inl rfl)))
            . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_sing_in ha (Or.inl rfl)))
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) (Ne.symm hb.2.2.1))
                  (predEq_mPair_right hb.2.2.2.2.1)))
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                  (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
            . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.2.1)
                  (predEq_mPair_right hb.2.2.2.2.1)))
          . intro P hP
            rcases mem4_cases hP with rfl | rfl | rfl | rfl
            . exact hasCardLe2_mEmpty A s1
            . exact hasCardLe2_mSing A s3
            . exact hasCardLe2_mSing A s1
            . exact hasCardLe2_mPair A s1 s3
      subst y
      refine And.intro rfl ?_
      by_cases hax2 : A.step x symA = s2
      . by_cases hb23 : A.step s2 symB = s3
        . exfalso
          refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
            [MEmpty, MSing s3, MSing s1, MPair s1 s3, MPair s1 x, MPair s2 s3]
            (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
          . intro P hP c
            rcases List.mem_cons.mp hP with rfl | h1
            . cases c
              . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
              . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_empty hb))
            . rcases List.mem_cons.mp h1 with rfl | h2
              . cases c
                . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                    (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                      (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                . exact Exists.intro (MSing s1) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inr rfl)))
              . rcases List.mem_cons.mp h2 with rfl | h3
                . cases c
                  . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_sing_in ha (Or.inl rfl)))
                  . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) ha.2.1)
                        (predEq_mPair_right hb.2.2.2.2.1)))
                . rcases List.mem_cons.mp h3 with rfl | h4
                  . cases c
                    . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                        (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                          (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                    . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                        (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.2.1)
                          (predEq_mPair_right hb.2.2.2.2.1)))
                  . rcases List.mem_cons.mp h4 with rfl | h5
                    . cases c
                      . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) (Ne.symm hb.2.1))
                            (predEq_trans (predEq_mPair_right hax2) (predEq_mPair_comm s3 s2))))
                      . exact Exists.intro (MPair s1 x) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm hb.2.1))
                            (predEq_mPair_right hb.2.2.2.2.1)))
                    . rcases List.mem_singleton.mp h5 with rfl
                      cases c
                      . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) ha.2.2.1)
                            (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                      . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.2.2.1)
                            (predEq_mPair_right hb23)))
          . intro P hP
            rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
            rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
            rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A s1
            rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 s3
            rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s1 x
            rcases List.mem_singleton.mp h5 with rfl; exact hasCardLe2_mPair A s2 s3
        . exact Or.inr hb23
      . exact Or.inl hax2
    . intro hz2 h3out
      exact And.intro (hl.2.2.2.1.elim id (fun h => False.elim (h3out h)))
        (hl.2.2.1.elim (fun h => False.elim (h3out h)) id)
    . intro hz2; subst z
      refine And.intro ?_ ?_
      . intro hy3; subst y
        by_cases hax2 : A.step x symA = s2
        . by_cases hb13 : A.step s1 symB = s3
          . exfalso
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s3, MSing s2, MPair s1 s3, MPair s2 x, MPair s2 s3]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases List.mem_cons.mp hP with rfl | h1
              . cases c
                . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
              . rcases List.mem_cons.mp h1 with rfl | h2
                . cases c
                  . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                        (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                  . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inr rfl)))
                . rcases List.mem_cons.mp h2 with rfl | h3
                  . cases c
                    . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_sing_in ha (Or.inr rfl)))
                    . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out hb (Ne.symm hb.2.1) ha.2.2.1)
                          (predEq_mPair_right hb.2.2.2.2.1)))
                  . rcases List.mem_cons.mp h3 with rfl | h4
                    . cases c
                      . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                            (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                      . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.2.1)
                            (predEq_mPair_right hb13)))
                    . rcases List.mem_cons.mp h4 with rfl | h5
                      . cases c
                        . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.1))
                              (predEq_trans (predEq_mPair_right hax2) (predEq_mPair_comm s3 s2))))
                        . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) (Ne.symm hb.2.1))
                              (predEq_mPair_right hb.2.2.2.2.1)))
                      . rcases List.mem_singleton.mp h5 with rfl
                        cases c
                        . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) ha.2.2.1)
                              (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                        . exact Exists.intro (MPair s2 x) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) ha.2.2.1)
                              (predEq_mPair_right hb.2.2.2.2.1)))
            . intro P hP
              rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
              rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
              rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A s2
              rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 s3
              rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s2 x
              rcases List.mem_singleton.mp h5 with rfl; exact hasCardLe2_mPair A s2 s3
          . exact Or.inr hb13
        . exact Or.inl hax2
      . intro hx3; subst x
        by_cases hay2 : A.step y symA = s2
        . by_cases hb1y : A.step s1 symB = y
          . exfalso
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s3, MSing s2, MPair s1 s3, MPair s2 s3, MPair s2 y]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases List.mem_cons.mp hP with rfl | h1
              . cases c
                . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
                . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_empty hb))
              . rcases List.mem_cons.mp h1 with rfl | h2
                . cases c
                  . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                        (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                  . exact Exists.intro (MSing s2) (And.intro (by simp) (mStep_t4_sing_in hb (Or.inl rfl)))
                . rcases List.mem_cons.mp h2 with rfl | h3
                  . cases c
                    . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_sing_in ha (Or.inr rfl)))
                    . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out hb ha.2.2.1 (Ne.symm hb.2.2.1))
                          (predEq_mPair_right hb.2.2.2.2.1)))
                  . rcases List.mem_cons.mp h3 with rfl | h4
                    . cases c
                      . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                            (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                      . exact Exists.intro (MPair s2 y) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.2.1)
                            (predEq_mPair_right hb1y)))
                    . rcases List.mem_cons.mp h4 with rfl | h5
                      . cases c
                        . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) ha.2.2.1)
                              (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                        . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inl rfl) ha.2.2.1)
                              (predEq_mPair_right hb.2.2.2.2.1)))
                      . rcases List.mem_singleton.mp h5 with rfl
                        cases c
                        . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hb.2.2.1))
                              (predEq_trans (predEq_mPair_right hay2) (predEq_mPair_comm s3 s2))))
                        . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_right hb (Or.inr rfl) (Ne.symm hb.2.2.1))
                              (predEq_mPair_right hb.2.2.2.2.1)))
            . intro P hP
              rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
              rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
              rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A s2
              rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 s3
              rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s2 s3
              rcases List.mem_singleton.mp h5 with rfl; exact hasCardLe2_mPair A s2 y
          . exact Or.inr hb1y
        . exact Or.inl hay2
    . intro hzout
      by_cases hy3 : y = s3
      . exact hy3
      . exfalso
        have hz1 : Not (z = s1) := fun e => hzout (by rw [e]; exact List.mem_cons_self)
        have hz2 : Not (z = s2) := fun e => hzout (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hx12 : x = s1 \/ x = s2 := mem2_cases (hl.1.elim id (fun hm => False.elim (hzout hm)))
        have haz12 : A.step z symA = s1 \/ A.step z symA = s2 :=
          mem2_cases (hl.2.2.2.2.2.elim (fun hm => False.elim (hzout hm)) id)
        rcases haz12 with haz1 | haz2
        . have hz3 : z = s3 := t4_eq_z_of_eq_x ha haz1
          subst z
          rcases hx12 with hx1 | hx2
          . subst x
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A [MEmpty, MSing s3, MPair s1 s3]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases mem3_cases hP with rfl | rfl | rfl <;> cases c
              . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
              . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty hb))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                    (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.2.1) (Ne.symm hb.2.2.1))
                    (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                    (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.1)
                    (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
            . intro P hP
              rcases mem3_cases hP with rfl | rfl | rfl
              . exact hasCardLe2_mEmpty A s1
              . exact hasCardLe2_mSing A s3
              . exact hasCardLe2_mPair A s1 s3
          . subst x
            have hy1 : y = s1 := by
              rcases hl.2.2.2.1 with h1 | h3
              . rcases mem2_cases h1 with e | e
                . exact False.elim (ha.1 e)
                . exact e.symm
              . rcases mem2_cases h3 with e | e
                . exact False.elim (ha.2.2.1 e.symm)
                . exact False.elim (hy3 e.symm)
            subst y
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s3, MPair s1 s3, MPair s2 s3]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases mem4_cases hP with rfl | rfl | rfl | rfl <;> cases c
              . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
              . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty hb))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                    (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
              . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.2.2.1) (Ne.symm ha.2.1))
                    (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s3 s2))))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                    (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
              . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.2.1)
                    (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s3 s2))))
              . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) ha.2.2.1)
                    (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
              . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                  (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.2.1)
                    (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm s3 s2))))
            . intro P hP
              rcases mem4_cases hP with rfl | rfl | rfl | rfl
              . exact hasCardLe2_mEmpty A s1
              . exact hasCardLe2_mSing A s3
              . exact hasCardLe2_mPair A s1 s3
              . exact hasCardLe2_mPair A s2 s3
        . have hz_ne3 : Not (z = s3) := fun e => by
            have h1 := (congrArg (fun q => A.step q symA) e).symm.trans haz2
            exact ha.1 (ha.2.2.2.2.1.symm.trans h1)
          rcases hx12 with hx1 | hx2
          . subst x
            have hy2 : y = s2 := by
              rcases hl.2.1 with h | h | h
              . exact False.elim (hzout h)
              . rcases mem2_cases h with e | e
                . exact False.elim (ha.2.1 e.symm)
                . exact False.elim (hy3 e.symm)
              . rw [haz2] at h
                rcases mem2_cases h with e | e
                . exact False.elim (ha.1 e.symm)
                . exact e.symm
            subst y
            have hb32 : A.step s3 symB = s2 := by
              rcases hl.2.2.1 with h | h
              . rcases mem2_cases h with e | e
                . exact False.elim (ha.2.1 e.symm)
                . exact False.elim (ha.2.2.1 e.symm)
              . rcases mem2_cases h with e | e
                . exact False.elim (hz_ne3 (t4_eq_z_of_eq_x hb e).symm)
                . exact e
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s3, MSing z, MPair s1 s3, MPair s2 s3, MPair s2 z, MPair s1 z]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases List.mem_cons.mp hP with rfl | h1
              . cases c
                . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
                . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_empty hb))
              . rcases List.mem_cons.mp h1 with rfl | h2
                . cases c
                  . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                        (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                  . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                        (predEq_trans (predEq_mPair_right hb32) (predEq_mPair_comm z s2))))
                . rcases List.mem_cons.mp h2 with rfl | h3
                  . cases c
                    . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out ha hz1 hz2)
                          (predEq_trans (predEq_mPair_right haz2) (predEq_mPair_comm s3 s2))))
                    . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out hb hz1 hz2)
                          (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s1))))
                  . rcases List.mem_cons.mp h3 with rfl | h4
                    . cases c
                      . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                            (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                      . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.1)
                            (predEq_trans (predEq_mPair_right hb32) (predEq_mPair_comm z s2))))
                    . rcases List.mem_cons.mp h4 with rfl | h5
                      . cases c
                        . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) ha.2.2.1)
                              (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                        . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.2.2.1)
                              (predEq_trans (predEq_mPair_right hb32) (predEq_mPair_comm z s2))))
                      . rcases List.mem_cons.mp h5 with rfl | h6
                        . cases c
                          . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hz2))
                                (predEq_trans (predEq_mPair_right haz2) (predEq_mPair_comm s3 s2))))
                          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm hz2))
                                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s1))))
                        . rcases List.mem_singleton.mp h6 with rfl
                          cases c
                          . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) (Ne.symm hz1))
                                (predEq_trans (predEq_mPair_right haz2) (predEq_mPair_comm s3 s2))))
                          . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm hz1))
                                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s1))))
            . intro P hP
              rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
              rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
              rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A z
              rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 s3
              rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s2 s3
              rcases List.mem_cons.mp h5 with rfl | h6; exact hasCardLe2_mPair A s2 z
              rcases List.mem_singleton.mp h6 with rfl; exact hasCardLe2_mPair A s1 z
          . subst x
            have hy1 : y = s1 := by
              rcases hl.2.2.2.1 with h1 | h3
              . rcases mem2_cases h1 with e | e
                . exact False.elim (ha.1 e)
                . exact e.symm
              . rcases mem2_cases h3 with e | e
                . exact False.elim (ha.2.2.1 e.symm)
                . exact False.elim (hy3 e.symm)
            subst y
            have hb31 : A.step s3 symB = s1 := by
              rcases hl.2.2.1 with h | h
              . rcases mem2_cases h with e | e
                . exact False.elim (ha.2.2.1 e.symm)
                . exact False.elim (ha.2.1 e.symm)
              . rcases mem2_cases h with e | e
                . exact False.elim (hz_ne3 (t4_eq_z_of_eq_x hb e).symm)
                . exact e
            refine not_proper_of_not_3comp A (not_3comp_of_list_inv A
              [MEmpty, MSing s3, MSing z, MPair s1 s3, MPair s2 s3, MPair s1 z, MPair s2 z]
              (Exists.intro MEmpty (And.intro (by simp) (predEq_refl _))) ?_ ?_) hp
            . intro P hP c
              rcases List.mem_cons.mp hP with rfl | h1
              . cases c
                . exact Exists.intro (MSing s3) (And.intro (by simp) (mStep_t4_empty ha))
                . exact Exists.intro (MSing z) (And.intro (by simp) (mStep_t4_empty hb))
              . rcases List.mem_cons.mp h1 with rfl | h2
                . cases c
                  . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out ha (Ne.symm ha.2.1) (Ne.symm ha.2.2.1))
                        (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                  . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                      (predEq_trans (mStep_t4_sing_out hb (Ne.symm ha.2.2.1) (Ne.symm ha.2.1))
                        (predEq_trans (predEq_mPair_right hb31) (predEq_mPair_comm z s1))))
                . rcases List.mem_cons.mp h2 with rfl | h3
                  . cases c
                    . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out ha hz1 hz2)
                          (predEq_trans (predEq_mPair_right haz2) (predEq_mPair_comm s3 s2))))
                    . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                        (predEq_trans (mStep_t4_sing_out hb hz2 hz1)
                          (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s2))))
                  . rcases List.mem_cons.mp h3 with rfl | h4
                    . cases c
                      . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) ha.2.1)
                            (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                      . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                          (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) ha.2.1)
                            (predEq_trans (predEq_mPair_right hb31) (predEq_mPair_comm z s1))))
                    . rcases List.mem_cons.mp h4 with rfl | h5
                      . cases c
                        . exact Exists.intro (MPair s1 s3) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) ha.2.2.1)
                              (predEq_trans (predEq_mPair_right ha.2.2.2.2.1) (predEq_mPair_comm s3 s1))))
                        . exact Exists.intro (MPair s1 z) (And.intro (by simp)
                            (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) ha.2.2.1)
                              (predEq_trans (predEq_mPair_right hb31) (predEq_mPair_comm z s1))))
                      . rcases List.mem_cons.mp h5 with rfl | h6
                        . cases c
                          . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left ha (Or.inl rfl) (Ne.symm hz1))
                                (predEq_trans (predEq_mPair_right haz2) (predEq_mPair_comm s3 s2))))
                          . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left hb (Or.inr rfl) (Ne.symm hz1))
                                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s2))))
                        . rcases List.mem_singleton.mp h6 with rfl
                          cases c
                          . exact Exists.intro (MPair s2 s3) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left ha (Or.inr rfl) (Ne.symm hz2))
                                (predEq_trans (predEq_mPair_right haz2) (predEq_mPair_comm s3 s2))))
                          . exact Exists.intro (MPair s2 z) (And.intro (by simp)
                              (predEq_trans (mStep_t4_pair_hit_left hb (Or.inl rfl) (Ne.symm hz2))
                                (predEq_trans (predEq_mPair_right hb.2.2.2.2.1) (predEq_mPair_comm z s2))))
            . intro P hP
              rcases List.mem_cons.mp hP with rfl | h1; exact hasCardLe2_mEmpty A s1
              rcases List.mem_cons.mp h1 with rfl | h2; exact hasCardLe2_mSing A s3
              rcases List.mem_cons.mp h2 with rfl | h3; exact hasCardLe2_mSing A z
              rcases List.mem_cons.mp h3 with rfl | h4; exact hasCardLe2_mPair A s1 s3
              rcases List.mem_cons.mp h4 with rfl | h5; exact hasCardLe2_mPair A s2 s3
              rcases List.mem_cons.mp h5 with rfl | h6; exact hasCardLe2_mPair A s1 z
              rcases List.mem_singleton.mp h6 with rfl; exact hasCardLe2_mPair A s2 z
  . have hw := prop25_words A ha hb hc
    have hcomp : IsKCompressible A 3 := by
      rcases hw with h | h | h | h
      . exact is3Comp_of_word A _ (by decide) h
      . exact is3Comp_of_word A _ (by decide) h
      . exact is3Comp_of_word A _ (by decide) h
      . exact is3Comp_of_word A _ (by decide) h
    exact And.intro hcomp (type4_type4_short_lt3 A ha hb hc.1)

end PNP.CherubiniFL17
