/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MasopustT08GrammarsAndKurodaCore
import PNP.MasopustT08PSCToCSGCore
import PNP.MasopustT08LeftmostCompletenessCore
import PNP.MasopustT08LeftmostSimulationCore
import PNP.MasopustT08LMToNCGCore

set_option autoImplicit false

/-!
# Masopust and Techet (2008) Scattered Context Equivalence Atlas

This module combines the Kuroda normal form bridge, the leftmost propagating
scattered context simulation, and the direct noncontracting simulation into the
headline equivalence theorems of Masopust and Techet (2008):
- `masopustT08_lemma1_kuroda_nf`: `CSG`, `NCG`, and `KNF` generate the same
  family of languages.
- `masopustT08_theorem1_psc_lm_eq_cs`: propagating scattered context grammars
  under leftmost derivation (`langLM`) characterize the context-sensitive
  languages.
- `masopustT08_corollary1_psc_rm_eq_cs`: propagating scattered context grammars
  under rightmost derivation (`langRM`) characterize the context-sensitive
  languages.

It also provides kernel-checked finite witnesses and negative controls for
singleton and multi-symbol Kuroda rules, repeated-symbol cursor navigation,
minimal alphabet boundary (`n = |N_1| = 1`), non-adjacent `AB` deadlocks under
rule `5(c)`, premature `6(c)` unwrapping deadlocks, and leftmost vs unordered
separation, unified in `MasopustT08Atlas` and `masopustT08_master_atlas`.
-/

namespace PNP.MasopustT08

open PNP.Huet80AbstractRewritingCore

section HeadlineEquivalences

private theorem pscRule_reverse_reverse {N T : Type} (r : PSCRule N T) :
    r.reverse.reverse = r := by
  have hmap_rev : forall xs : List (List (GSym N T)),
      (xs.map List.reverse).map List.reverse = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.reverse_reverse, ih]
  cases r with
  | mk lhs rhs =>
    unfold PSCRule.reverse
    dsimp only
    rw [List.reverse_reverse, List.map_reverse, List.reverse_reverse, hmap_rev rhs]

/-- Double reversal on a scattered context grammar returns the original grammar. -/
theorem revPSCG_revPSCG {N T : Type} (P : PSCG N T) :
    revPSCG (revPSCG P) = P := by
  have hrules : forall rs : List (PSCRule N T),
      (rs.map PSCRule.reverse).map PSCRule.reverse = rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, pscRule_reverse_reverse, ih]
  cases P with
  | mk start rules =>
    unfold revPSCG
    dsimp only
    rw [hrules rules]

/-- Language class predicate for grammars with strictly context-sensitive rules. -/
def LangGeneratedByCSG {T : Type} [DecidableEq T] (L : List T -> Prop) : Prop :=
  Exists fun N : Type => Exists fun _ : DecidableEq N => Exists fun G : Grammar N T =>
    G.IsCSG /\ forall w, G.Lang w <-> L w

/-- Language class predicate for noncontracting grammars. -/
def LangGeneratedByNCG {T : Type} [DecidableEq T] (L : List T -> Prop) : Prop :=
  Exists fun N : Type => Exists fun _ : DecidableEq N => Exists fun G : Grammar N T =>
    G.IsNCG /\ forall w, G.Lang w <-> L w

/-- Language class predicate for Kuroda normal form grammars. -/
def LangGeneratedByKNF {T : Type} [DecidableEq T] (L : List T -> Prop) : Prop :=
  Exists fun N : Type => Exists fun _ : DecidableEq N => Exists fun K : KNFGrammar N T =>
    K.toGrammar.IsKNF /\ forall w, K.toGrammar.Lang w <-> L w

/-- Language class predicate for propagating scattered context grammars under leftmost steps. -/
def LangGeneratedByPSCLM {T : Type} [DecidableEq T] (L : List T -> Prop) : Prop :=
  Exists fun N : Type => Exists fun _ : DecidableEq N => Exists fun P : PSCG N T =>
    P.IsPropagating /\ forall w, P.langLM w <-> L w

/-- Language class predicate for propagating scattered context grammars under rightmost steps. -/
def LangGeneratedByPSCRM {T : Type} [DecidableEq T] (L : List T -> Prop) : Prop :=
  Exists fun N : Type => Exists fun _ : DecidableEq N => Exists fun P : PSCG N T =>
    P.IsPropagating /\ forall w, P.langRM w <-> L w

/-- Every context-sensitive grammar converts into a language-equivalent Kuroda normal form grammar. -/
theorem masopustT08_csg_to_knf {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : Grammar N T} (hcs : G.IsCSG) :
    (ncgToKNF G).toGrammar.IsKNF /\ forall w, (ncgToKNF G).toGrammar.Lang w <-> G.Lang w :=
  And.intro (ncgToKNF G).isKNF (ncgToKNF_lang (csg_isNCG hcs))

/-- Every noncontracting grammar converts into a language-equivalent context-sensitive grammar. -/
theorem masopustT08_ncg_to_csg {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : Grammar N T} (hnc : G.IsNCG) :
    (knfToCSG (ncgToKNF G)).IsCSG /\ forall w, (knfToCSG (ncgToKNF G)).Lang w <-> G.Lang w :=
  And.intro (knfToCSG_isCSG (ncgToKNF G))
    (fun w => Iff.trans (knfToCSG_lang (ncgToKNF G) w) (ncgToKNF_lang hnc w))

/-- Every Kuroda normal form grammar converts into a language-equivalent context-sensitive grammar. -/
theorem masopustT08_knf_to_csg {N T : Type} [DecidableEq N]
    (K : KNFGrammar N T) :
    (knfToCSG K).IsCSG /\ forall w, (knfToCSG K).Lang w <-> K.toGrammar.Lang w :=
  And.intro (knfToCSG_isCSG K) (knfToCSG_lang K)

/-- Lemma 1 (Kuroda 1964): CSG, NCG, and KNF define the same language family. -/
theorem masopustT08_lemma1_kuroda_nf {T : Type} [DecidableEq T] (L : List T -> Prop) :
    (LangGeneratedByCSG L <-> LangGeneratedByNCG L) /\
      (LangGeneratedByNCG L <-> LangGeneratedByKNF L) := by
  have hCS_NC : LangGeneratedByCSG L -> LangGeneratedByNCG L := by
    intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro G h3 =>
    exact Exists.intro N (Exists.intro instN (Exists.intro G (And.intro (csg_isNCG h3.1) h3.2)))
  have hNC_KNF : LangGeneratedByNCG L -> LangGeneratedByKNF L := by
    intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro G h3 =>
    let _ := instN
    exact Exists.intro (B2NT (BinNT (IsoNT N T)))
      (Exists.intro inferInstance (Exists.intro (ncgToKNF G)
        (And.intro (ncgToKNF G).isKNF
          (fun w => Iff.trans (ncgToKNF_lang h3.1 w) (h3.2 w)))))
  have hKNF_CS : LangGeneratedByKNF L -> LangGeneratedByCSG L := by
    intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro K h3 =>
    let _ := instN
    exact Exists.intro (CSym N)
      (Exists.intro inferInstance (Exists.intro (knfToCSG K)
        (And.intro (knfToCSG_isCSG K)
          (fun w => Iff.trans (knfToCSG_lang K w) (h3.2 w)))))
  exact And.intro
    (Iff.intro hCS_NC (fun h => hKNF_CS (hNC_KNF h)))
    (Iff.intro hNC_KNF (fun h => hCS_NC (hKNF_CS h)))

/-- Forward conversion from a CSG (or NCG) to a leftmost propagating scattered context grammar. -/
theorem masopustT08_cs_to_psc_lm {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : Grammar N T} (hcs : G.IsCSG) :
    (masopustPSCG (ncgToKNF G)).IsPropagating /\
      forall w, (masopustPSCG (ncgToKNF G)).langLM w <-> G.Lang w :=
  And.intro (masopustPSCG_isPropagating (ncgToKNF G))
    (fun w => Iff.trans (masopustPSCG_lang (ncgToKNF G) w) (ncgToKNF_lang (csg_isNCG hcs) w))

/-- Backward conversion from a leftmost propagating scattered context grammar to a CSG. -/
theorem masopustT08_psc_lm_to_cs {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} (hprop : P.IsPropagating) :
    (pscgLMToCSG P).IsCSG /\ forall w, (pscgLMToCSG P).Lang w <-> P.langLM w :=
  And.intro (pscgLMToCSG_isCSG P) (pscgLMToCSG_lang hprop)

/-- Theorem 1 (Masopust and Techet 2008): `L(PSC, lm) = L(CS)`. -/
theorem masopustT08_theorem1_psc_lm_eq_cs {T : Type} [DecidableEq T] (L : List T -> Prop) :
    LangGeneratedByCSG L <-> LangGeneratedByPSCLM L := by
  constructor
  . intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro G h3 =>
    let _ := instN
    have hconv := masopustT08_cs_to_psc_lm h3.1
    exact Exists.intro (BarNT (B2NT (BinNT (IsoNT N T))) T)
      (Exists.intro inferInstance (Exists.intro (masopustPSCG (ncgToKNF G))
        (And.intro hconv.1 (fun w => Iff.trans (hconv.2 w) (h3.2 w)))))
  . intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro P h3 =>
    let _ := instN
    have hconv := masopustT08_psc_lm_to_cs h3.1
    exact Exists.intro (CSym (B2NT (BinNT (IsoNT (NCGNT N T) T))))
      (Exists.intro inferInstance (Exists.intro (pscgLMToCSG P)
        (And.intro hconv.1 (fun w => Iff.trans (hconv.2 w) (h3.2 w)))))

/-- Forward conversion from a CSG to a rightmost propagating scattered context grammar. -/
theorem masopustT08_cs_to_psc_rm {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : Grammar N T} (hcs : G.IsCSG) :
    (revPSCG (masopustPSCG (ncgToKNF (revGrammar G)))).IsPropagating /\
      forall w, (revPSCG (masopustPSCG (ncgToKNF (revGrammar G)))).langRM w <-> G.Lang w := by
  have hprop : (revPSCG (masopustPSCG (ncgToKNF (revGrammar G)))).IsPropagating :=
    revPSCG_isPropagating (masopustPSCG_isPropagating (ncgToKNF (revGrammar G)))
  refine And.intro hprop (fun w => ?_)
  have h1 := revPSCG_langRM (masopustPSCG (ncgToKNF (revGrammar G))) w
  have h2 := masopustPSCG_lang (ncgToKNF (revGrammar G)) w.reverse
  have h3 := ncgToKNF_lang (csg_isNCG (revGrammar_isCSG hcs)) w.reverse
  have h4 := revGrammar_lang G w.reverse
  have h5 : revLang G.Lang w.reverse = G.Lang w := by
    unfold revLang
    rw [List.reverse_reverse]
  rw [h5] at h4
  exact Iff.trans h1 (Iff.trans h2 (Iff.trans h3 h4))

/-- Backward conversion from a rightmost propagating scattered context grammar to a CSG. -/
theorem masopustT08_psc_rm_to_cs {N T : Type} [DecidableEq N] [DecidableEq T]
    {P : PSCG N T} (hprop : P.IsPropagating) :
    (revGrammar (pscgLMToCSG (revPSCG P))).IsCSG /\
      forall w, (revGrammar (pscgLMToCSG (revPSCG P))).Lang w <-> P.langRM w := by
  have hcs : (revGrammar (pscgLMToCSG (revPSCG P))).IsCSG :=
    revGrammar_isCSG (pscgLMToCSG_isCSG (revPSCG P))
  refine And.intro hcs (fun w => ?_)
  have h1 := revGrammar_lang (pscgLMToCSG (revPSCG P)) w
  have h2 := pscgLMToCSG_lang (revPSCG_isPropagating hprop) w.reverse
  have h3 := revPSCG_langRM (revPSCG P) w
  have hrev : revPSCG (revPSCG P) = P := revPSCG_revPSCG P
  rw [hrev] at h3
  exact Iff.trans h1 (Iff.trans h2 h3.symm)

/-- Corollary 1 (Masopust and Techet 2008): `L(PSC, rm) = L(CS)`. -/
theorem masopustT08_corollary1_psc_rm_eq_cs {T : Type} [DecidableEq T] (L : List T -> Prop) :
    LangGeneratedByCSG L <-> LangGeneratedByPSCRM L := by
  constructor
  . intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro G h3 =>
    let _ := instN
    have hconv := masopustT08_cs_to_psc_rm h3.1
    exact Exists.intro (BarNT (B2NT (BinNT (IsoNT N T))) T)
      (Exists.intro inferInstance (Exists.intro (revPSCG (masopustPSCG (ncgToKNF (revGrammar G))))
        (And.intro hconv.1 (fun w => Iff.trans (hconv.2 w) (h3.2 w)))))
  . intro h
    cases h with | intro N h1 => cases h1 with | intro instN h2 => cases h2 with | intro P h3 =>
    let _ := instN
    have hconv := masopustT08_psc_rm_to_cs h3.1
    exact Exists.intro (CSym (B2NT (BinNT (IsoNT (NCGNT N T) T))))
      (Exists.intro inferInstance (Exists.intro (revGrammar (pscgLMToCSG (revPSCG P)))
        (And.intro hconv.1 (fun w => Iff.trans (hconv.2 w) (h3.2 w)))))

end HeadlineEquivalences

section ConcreteControls

private theorem memL_append_left {alpha : Type} {x : alpha} {xs ys : List alpha}
    (h : MemL x xs) : MemL x (xs ++ ys) :=
  List.mem_append_left ys h

private theorem memL_append_right {alpha : Type} {x : alpha} (xs : List alpha) {ys : List alpha}
    (h : MemL x ys) : MemL x (xs ++ ys) :=
  List.mem_append_right xs h

private theorem notMemL_nil {alpha : Type} (x : alpha) : NotMemL x [] :=
  fun hm => by cases hm

private theorem notMemL_singleton_ne {alpha : Type} {x y : alpha} (hne : Ne x y) : NotMemL x [y] :=
  fun hm => by cases hm with | head => exact hne rfl | tail _ hm' => cases hm'

private theorem gram_step_rule {N T : Type} (G : Grammar N T) (r : GRule N T)
    (hr : MemL r G.rules) (u v : List (GSym N T)) :
    G.Step (u ++ r.lhs ++ v) (u ++ r.rhs ++ v) :=
  Exists.intro r (Exists.intro u (Exists.intro v (And.intro hr (And.intro rfl rfl))))

private theorem knf_term_mem {N T : Type} {G : KNFGrammar N T} {A : N} {a : T}
    (hr : MemL (KRule.term A a) G.rules) :
    MemL ({ lhs := [GSym.nt A], rhs := [GSym.tm a] } : GRule N T) G.toGrammar.rules :=
  List.mem_map.mpr (Exists.intro (KRule.term A a) (And.intro hr rfl))

private theorem knf_split_mem {N T : Type} {G : KNFGrammar N T} {A B C : N}
    (hr : MemL (KRule.split A B C) G.rules) :
    MemL ({ lhs := [GSym.nt A], rhs := [GSym.nt B, GSym.nt C] } : GRule N T) G.toGrammar.rules :=
  List.mem_map.mpr (Exists.intro (KRule.split A B C) (And.intro hr rfl))

private theorem knf_binary_mem {N T : Type} {G : KNFGrammar N T} {A B C D : N}
    (hr : MemL (KRule.binary A B C D) G.rules) :
    MemL ({ lhs := [GSym.nt A, GSym.nt B], rhs := [GSym.nt C, GSym.nt D] } : GRule N T) G.toGrammar.rules :=
  List.mem_map.mpr (Exists.intro (KRule.binary A B C D) (And.intro hr rfl))

/-- Minimal 1-symbol KNF grammar generating `{[()]}` via a single `A -> a` rule. -/
def kOneSym : KNFGrammar Unit Unit :=
  { start := (), rules := [KRule.term () ()] }

/-- Direct rule `1(a)` step inside `masopustPSCG kOneSym` for the singleton word `[()]`. -/
theorem kOneSym_lm_rule1a :
    (masopustPSCG kOneSym).lmStep [GSym.nt BarNT.start] [GSym.tm ()] := by
  let r : PSCRule (BarNT Unit Unit) Unit := { lhs := [BarNT.start], rhs := [[GSym.tm ()]] }
  have hr1 : MemL r (masopustRules1 kOneSym) := by
    unfold masopustRules1 kOneSym
    exact List.mem_cons_self ..
  have hr : MemL r (masopustPSCG kOneSym).rules := by
    unfold masopustPSCG
    exact memL_append_left (memL_append_left (memL_append_left (memL_append_left (memL_append_left hr1))))
  have hap := PSCRule.applies_lm_1 (N := BarNT Unit Unit) (T := Unit)
    (A := BarNT.start) (x := [GSym.tm ()]) (u1 := []) (u2 := [])
    (fun hm => by cases hm)
  simp only [List.nil_append, List.append_nil] at hap
  exact Exists.intro r (And.intro hr hap)

/-- Exact characterization of `L(kOneSym) = {[()]}`. -/
theorem kOneSym_lang_iff (w : List Unit) :
    kOneSym.toGrammar.Lang w <-> w = [()] := by
  constructor
  . intro hw
    have hinv : forall s, kOneSym.toGrammar.Derives [GSym.nt ()] s ->
        s = [GSym.nt ()] \/ s = [GSym.tm ()] := by
      intro s hs
      induction hs with
      | refl => exact Or.inl rfl
      | tail _ hstep ih =>
        cases hstep with | intro r hr1 => cases hr1 with | intro u h1 =>
        cases h1 with | intro v h2 =>
        have hr := h2.1; have hu := h2.2.1; have hv := h2.2.2
        have hr_eq : r = { lhs := [GSym.nt ()], rhs := [GSym.tm ()] } := by
          unfold KNFGrammar.toGrammar kOneSym KRule.toGRule at hr
          exact List.mem_singleton.mp hr
        rw [hr_eq] at hu hv
        cases ih with
        | inl hstart =>
          rw [hstart] at hu
          cases u with
          | nil =>
            cases v with
            | nil => rw [hv]; exact Or.inr rfl
            | cons _ _ => cases hu
          | cons _ _ =>
            exact False.elim (notMemL_nil (GSym.nt ())
              (by rw [(List.cons.inj hu).2]; exact memL_append_left (memL_append_right _ (List.mem_cons_self ..))))
        | inr hdone =>
          rw [hdone] at hu
          cases u with
          | nil => cases hu
          | cons _ us =>
            cases us with
            | nil => cases hu
            | cons _ _ =>
            exact False.elim (notMemL_nil (GSym.nt ())
              (by rw [(List.cons.inj hu).2]; exact memL_append_left (memL_append_right _ (List.mem_cons_self ..))))
    cases hinv (w.map GSym.tm) hw with
    | inl hbad =>
      have hn : Ne (w.map GSym.tm) [GSym.nt ()] := by
        cases w with | nil => intro h; cases h | cons _ _ => intro h; cases h
      exact absurd hbad hn
    | inr hok =>
      cases w with
      | nil => cases hok
      | cons x xs =>
        cases xs with
        | nil => cases x; rfl
        | cons _ _ => cases hok
  . intro heq
    subst heq
    exact (knf_singleton_mem_iff kOneSym ()).mpr (List.mem_cons_self ..)

/-- End-to-end witness for `kOneSym`: `masopustPSCG kOneSym` and `pscgLMToCSG` accept `[()]` and reject `[(), ()]`. -/
theorem kOneSym_end_to_end :
    (masopustPSCG kOneSym).langLM [()] /\
      (pscgLMToCSG (masopustPSCG kOneSym)).Lang [()] /\
      Not ((masopustPSCG kOneSym).langLM [(), ()]) := by
  have hk : kOneSym.toGrammar.Lang [()] := (kOneSym_lang_iff [()]).mpr rfl
  have hpsc : (masopustPSCG kOneSym).langLM [()] := (masopustPSCG_lang kOneSym [()]).mpr hk
  have hcsg : (pscgLMToCSG (masopustPSCG kOneSym)).Lang [()] :=
    (pscgLMToCSG_lang (masopustPSCG_isPropagating kOneSym) [()]).mpr hpsc
  have hno : Not ((masopustPSCG kOneSym).langLM [(), ()]) := fun h => by
    have hk2 := (masopustPSCG_lang kOneSym [(), ()]).mp h
    have heq := (kOneSym_lang_iff [(), ()]).mp hk2
    cases heq
  exact And.intro hpsc (And.intro hcsg hno)

/-- Minimal length-2 KNF witness generating `[0, 1]` and no 1-symbol words. -/
def kTwoSym : KNFGrammar (Fin 3) (Fin 2) :=
  { start := 0, rules := [KRule.split 0 1 2, KRule.term 1 0, KRule.term 2 1] }

/-- Length-2 concrete execution across KNF, `masopustPSCG`, `pscgLMToNCG`, and `pscgLMToCSG`. -/
theorem kTwoSym_witness_and_singleton_control :
    kTwoSym.toGrammar.Lang [0, 1] /\
      (masopustPSCG kTwoSym).langLM [0, 1] /\
      (pscgLMToNCG (masopustPSCG kTwoSym)).Lang [0, 1] /\
      (pscgLMToCSG (masopustPSCG kTwoSym)).Lang [0, 1] /\
      Not (kTwoSym.toGrammar.Lang [0]) /\
      Not ((masopustPSCG kTwoSym).langLM [0]) := by
  have s1 : kTwoSym.toGrammar.Step [GSym.nt 0] [GSym.nt 1, GSym.nt 2] :=
    gram_step_rule kTwoSym.toGrammar _ (knf_split_mem (List.mem_cons_self ..)) [] []
  have s2 : kTwoSym.toGrammar.Step [GSym.nt 1, GSym.nt 2] [GSym.tm 0, GSym.nt 2] :=
    gram_step_rule kTwoSym.toGrammar _
      (knf_term_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) [] [GSym.nt 2]
  have s3 : kTwoSym.toGrammar.Step [GSym.tm 0, GSym.nt 2] [GSym.tm 0, GSym.tm 1] :=
    gram_step_rule kTwoSym.toGrammar _
      (knf_term_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      [GSym.tm 0] []
  have hk : kTwoSym.toGrammar.Lang [0, 1] := RedStar.head s1 (RedStar.head s2 (RedStar.single s3))
  have hpsc : (masopustPSCG kTwoSym).langLM [0, 1] := (masopustPSCG_lang kTwoSym [0, 1]).mpr hk
  have hncg : (pscgLMToNCG (masopustPSCG kTwoSym)).Lang [0, 1] :=
    (pscgLMToNCG_lang (masopustPSCG_isPropagating kTwoSym) [0, 1]).mpr hpsc
  have hcsg : (pscgLMToCSG (masopustPSCG kTwoSym)).Lang [0, 1] :=
    (pscgLMToCSG_lang (masopustPSCG_isPropagating kTwoSym) [0, 1]).mpr hpsc
  have hno_k : Not (kTwoSym.toGrammar.Lang [0]) := fun h => by
    have hm := (knf_singleton_mem_iff kTwoSym 0).mp h
    cases hm with
    | tail _ hm1 => cases hm1 with | tail _ hm2 => cases hm2 with | tail _ hm3 => cases hm3
  have hno_p : Not ((masopustPSCG kTwoSym).langLM [0]) :=
    fun h => hno_k ((masopustPSCG_lang kTwoSym [0]).mp h)
  exact And.intro hk (And.intro hpsc (And.intro hncg (And.intro hcsg (And.intro hno_k hno_p))))

/-- KNF grammar with repeated nonterminal `2` (`S -> 2 1`, `1 -> 2 3`, `2 3 -> 4 5`, terminals `0, 1, 2`). -/
def kRepeat : KNFGrammar (Fin 6) (Fin 3) :=
  { start := 0,
    rules := [KRule.split 0 2 1, KRule.split 1 2 3, KRule.binary 2 3 4 5,
      KRule.term 2 0, KRule.term 4 1, KRule.term 5 2] }

/-- Control variant of `kRepeat` without the binary rule `2 3 -> 4 5`. -/
def kRepeatNoBin : KNFGrammar (Fin 6) (Fin 3) :=
  { start := 0,
    rules := [KRule.split 0 2 1, KRule.split 1 2 3, KRule.term 2 0, KRule.term 4 1, KRule.term 5 2] }

private theorem mem_masopustRules2_fwd {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {a b : GSym N T} (ha : MemL a G.toGrammar.usedV) (hb : MemL b G.toGrammar.usedV) :
    MemL { lhs := [BarNT.m0_1 a, BarNT.n1 (alphaSym b)], rhs := [[alphaG a], [GSym.nt (BarNT.m0_1 b)]] }
      (masopustPSCG G).rules := by
  have hr2 : MemL { lhs := [BarNT.m0_1 a, BarNT.n1 (alphaSym b)], rhs := [[alphaG a], [GSym.nt (BarNT.m0_1 b)]] }
      (masopustRules2 G) := by
    unfold masopustRules2
    refine mem_flatMap_iff.mpr (Exists.intro a (And.intro ha ?_))
    refine memL_append_left (memL_append_left (memL_append_left ?_))
    exact List.mem_map.mpr (Exists.intro b (And.intro hb rfl))
  unfold masopustPSCG
  exact memL_append_left (memL_append_left (memL_append_left (memL_append_left
    (memL_append_right (masopustRules1 G) hr2))))

private theorem mem_masopustRules2_bwd {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {a b : GSym N T} (ha : MemL a G.toGrammar.usedV) (hb : MemL b G.toGrammar.usedV) :
    MemL { lhs := [BarNT.n1 (alphaSym a), BarNT.m0_1 b], rhs := [[GSym.nt (BarNT.m0_1 a)], [alphaG b]] }
      (masopustPSCG G).rules := by
  have hr2 : MemL { lhs := [BarNT.n1 (alphaSym a), BarNT.m0_1 b], rhs := [[GSym.nt (BarNT.m0_1 a)], [alphaG b]] }
      (masopustRules2 G) := by
    unfold masopustRules2
    refine mem_flatMap_iff.mpr (Exists.intro a (And.intro ha ?_))
    refine memL_append_left (memL_append_left (memL_append_right _ ?_))
    exact List.mem_map.mpr (Exists.intro b (And.intro hb rfl))
  unfold masopustPSCG
  exact memL_append_left (memL_append_left (memL_append_left (memL_append_left
    (memL_append_right (masopustRules1 G) hr2))))

private theorem mem_masopustRules2_pair {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {a b c : GSym N T}
    (ha : MemL a G.toGrammar.usedV) (hb : MemL b G.toGrammar.usedV) (hc : MemL c G.toGrammar.usedV) :
    MemL { lhs := [BarNT.m0_1 a, BarNT.pair3 b c], rhs := [[alphaG a], [GSym.nt (BarNT.m0_2 b c)]] }
      (masopustPSCG G).rules := by
  have hr2 : MemL { lhs := [BarNT.m0_1 a, BarNT.pair3 b c], rhs := [[alphaG a], [GSym.nt (BarNT.m0_2 b c)]] }
      (masopustRules2 G) := by
    unfold masopustRules2
    refine mem_flatMap_iff.mpr (Exists.intro a (And.intro ha ?_))
    refine memL_append_left (memL_append_right _ ?_)
    refine mem_flatMap_iff.mpr (Exists.intro b (And.intro hb ?_))
    exact List.mem_map.mpr (Exists.intro c (And.intro hc rfl))
  unfold masopustPSCG
  exact memL_append_left (memL_append_left (memL_append_left (memL_append_left
    (memL_append_right (masopustRules1 G) hr2))))

/-- Repeated-symbol `2(c)+2(d)+2(a)` cursor navigation, `lm_reach_pen` + `lm_sim_binary`, and control. -/
theorem kRepeat_cursor_and_derivation :
    let u0 : List (GSym (BarNT (Fin 6) (Fin 3)) (Fin 3)) :=
      [GSym.nt (BarNT.m0_1 (GSym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
    let u1 : List (GSym (BarNT (Fin 6) (Fin 3)) (Fin 3)) :=
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_1 (GSym.nt 2)), GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
    let u2 : List (GSym (BarNT (Fin 6) (Fin 3)) (Fin 3)) :=
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_2 (GSym.nt 2) (GSym.nt 3))]
    (masopustPSCG kRepeat).lmStep u0 u1 /\
      (masopustPSCG kRepeat).lmStep u1 u2 /\
      (masopustPSCG kRepeat).lmStep u1 u0 /\
      (forall s, EncConfig kRepeat [GSym.nt 2, GSym.nt 2, GSym.nt 3] s ->
        RedStar (masopustPSCG kRepeat).lmStep s (encPen [GSym.nt 2] (GSym.nt 2) (GSym.nt 3))) /\
      (masopustPSCG kRepeat).langLM [0, 1, 2] /\
      (pscgLMToCSG (masopustPSCG kRepeat)).Lang [0, 1, 2] /\
      Not ((masopustPSCG kRepeatNoBin).langLM [0, 1, 2]) := by
  have hv2 : MemL (GSym.nt (2 : Fin 6) : GSym (Fin 6) (Fin 3)) kRepeat.toGrammar.usedV := by decide
  have hv3 : MemL (GSym.nt (3 : Fin 6) : GSym (Fin 6) (Fin 3)) kRepeat.toGrammar.usedV := by decide
  have hf := mem_masopustRules2_fwd kRepeat hv2 hv2
  have hb := mem_masopustRules2_bwd kRepeat hv2 hv2
  have hp := mem_masopustRules2_pair kRepeat hv2 hv2 hv3
  have h2c : (masopustPSCG kRepeat).lmStep
      [GSym.nt (BarNT.m0_1 (GSym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)),
        GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_1 (GSym.nt 2)),
        GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))] :=
    Exists.intro _ (And.intro hf (PSCRule.applies_lm_2 (u1 := []) (u2 := [])
      (u3 := [GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))])
      (fun hm => by cases hm) (fun hm => by cases hm)))
  have h2a : (masopustPSCG kRepeat).lmStep
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_1 (GSym.nt 2)),
        GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)),
        GSym.nt (BarNT.m0_2 (GSym.nt 2) (GSym.nt 3))] :=
    Exists.intro _ (And.intro hp (PSCRule.applies_lm_2 (u1 := [GSym.nt (BarNT.n1 (N1Sym.nt 2))])
      (u2 := []) (u3 := [])
      (notMemL_singleton_ne (fun h => by cases h)) (fun hm => by cases hm)))
  have h2d : (masopustPSCG kRepeat).lmStep
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_1 (GSym.nt 2)),
        GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
      [GSym.nt (BarNT.m0_1 (GSym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)),
        GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))] :=
    Exists.intro _ (And.intro hb (PSCRule.applies_lm_2 (u1 := []) (u2 := [])
      (u3 := [GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))])
      (fun hm => by cases hm) (fun hm => by cases hm)))
  have hreach : forall s, EncConfig kRepeat [GSym.nt 2, GSym.nt 2, GSym.nt 3] s ->
      RedStar (masopustPSCG kRepeat).lmStep s (encPen [GSym.nt 2] (GSym.nt 2) (GSym.nt 3)) :=
    fun s hs => lm_reach_pen (pre := [GSym.nt 2]) (x := GSym.nt 2) (y := GSym.nt 3) hs
  have s1 : kRepeat.toGrammar.Step [GSym.nt 0] [GSym.nt 2, GSym.nt 1] :=
    gram_step_rule kRepeat.toGrammar _ (knf_split_mem (List.mem_cons_self ..)) [] []
  have s2 : kRepeat.toGrammar.Step [GSym.nt 2, GSym.nt 1] [GSym.nt 2, GSym.nt 2, GSym.nt 3] :=
    gram_step_rule kRepeat.toGrammar _
      (knf_split_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))) [GSym.nt 2] []
  have s3 : kRepeat.toGrammar.Step [GSym.nt 2, GSym.nt 2, GSym.nt 3] [GSym.nt 2, GSym.nt 4, GSym.nt 5] :=
    gram_step_rule kRepeat.toGrammar _
      (knf_binary_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      [GSym.nt 2] []
  have s4 : kRepeat.toGrammar.Step [GSym.nt 2, GSym.nt 4, GSym.nt 5] [GSym.tm 0, GSym.nt 4, GSym.nt 5] :=
    gram_step_rule kRepeat.toGrammar _
      (knf_term_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
      [] [GSym.nt 4, GSym.nt 5]
  have s5 : kRepeat.toGrammar.Step [GSym.tm 0, GSym.nt 4, GSym.nt 5] [GSym.tm 0, GSym.tm 1, GSym.nt 5] :=
    gram_step_rule kRepeat.toGrammar _
      (knf_term_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
      [GSym.tm 0] [GSym.nt 5]
  have s6 : kRepeat.toGrammar.Step [GSym.tm 0, GSym.tm 1, GSym.nt 5] [GSym.tm 0, GSym.tm 1, GSym.tm 2] :=
    gram_step_rule kRepeat.toGrammar _
      (knf_term_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
      [GSym.tm 0, GSym.tm 1] []
  have hk : kRepeat.toGrammar.Lang [0, 1, 2] :=
    RedStar.head s1 (RedStar.head s2 (RedStar.head s3 (RedStar.head s4 (RedStar.head s5 (RedStar.single s6)))))
  have hpsc : (masopustPSCG kRepeat).langLM [0, 1, 2] := (masopustPSCG_lang kRepeat [0, 1, 2]).mpr hk
  have hcsg : (pscgLMToCSG (masopustPSCG kRepeat)).Lang [0, 1, 2] :=
    (pscgLMToCSG_lang (masopustPSCG_isPropagating kRepeat) [0, 1, 2]).mpr hpsc
  have hnobin : Not ((masopustPSCG kRepeatNoBin).langLM [0, 1, 2]) := by
    intro h
    have hk_nb := (masopustPSCG_lang kRepeatNoBin [0, 1, 2]).mp h
    have hinv : forall u, kRepeatNoBin.toGrammar.Derives [GSym.nt 0] u ->
        NotMemL (GSym.nt 4) u /\ NotMemL (GSym.tm 1) u := by
      intro u hu
      induction hu with
      | refl =>
        exact And.intro (fun hm => by cases hm with | tail _ hm' => cases hm')
          (fun hm => by cases hm with | tail _ hm' => cases hm')
      | tail _ hstep ih =>
        cases hstep with | intro r hr1 => cases hr1 with | intro l h1 =>
        cases h1 with | intro m h2 =>
        have hr := h2.1; have hl := h2.2.1; have hm := h2.2.2
        have hrule : NotMemL (GSym.nt 4) r.rhs /\ NotMemL (GSym.tm 1) r.rhs := by
          unfold KNFGrammar.toGrammar kRepeatNoBin KRule.toGRule at hr
          rcases List.mem_cons.mp hr with rfl | hr1
          . exact And.intro
              (fun h => by cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
              (fun h => by cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
          . rcases List.mem_cons.mp hr1 with rfl | hr2
            . exact And.intro
                (fun h => by cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
                (fun h => by cases h with | tail _ h1 => cases h1 with | tail _ h2 => cases h2)
            . rcases List.mem_cons.mp hr2 with rfl | hr3
              . exact And.intro
                  (fun h => by cases h with | tail _ h1 => cases h1)
                  (fun h => by cases h with | tail _ h1 => cases h1)
              . rcases List.mem_cons.mp hr3 with rfl | hr4
                . have h4 : MemL (GSym.nt (4 : Fin 6) : GSym (Fin 6) (Fin 3)) (l ++ [GSym.nt 4] ++ m) :=
                    memL_append_left (memL_append_right l (List.mem_cons_self ..))
                  have hl' : _ = l ++ [GSym.nt 4] ++ m := hl
                  rw [<- hl'] at h4
                  exact False.elim (ih.1 h4)
                . have hr4' := List.mem_singleton.mp hr4
                  rw [hr4']
                  exact And.intro
                    (fun h => by cases h with | tail _ h1 => cases h1)
                    (fun h => by cases h with | tail _ h1 => cases h1)
        refine And.intro (fun h => ?_) (fun h => ?_)
        . rw [hm] at h
          cases List.mem_append.mp h with
          | inl hlm =>
            cases List.mem_append.mp hlm with
            | inl hll => exact ih.1 (by rw [hl]; exact memL_append_left (memL_append_left hll))
            | inr hrr => exact hrule.1 hrr
          | inr hmm => exact ih.1 (by rw [hl]; exact memL_append_right _ hmm)
        . rw [hm] at h
          cases List.mem_append.mp h with
          | inl hlm =>
            cases List.mem_append.mp hlm with
            | inl hll => exact ih.2 (by rw [hl]; exact memL_append_left (memL_append_left hll))
            | inr hrr => exact hrule.2 hrr
          | inr hmm => exact ih.2 (by rw [hl]; exact memL_append_right _ hmm)
    have htm1 : MemL (GSym.tm (1 : Fin 3) : GSym (Fin 6) (Fin 3)) (List.map GSym.tm [0, 1, 2]) :=
      List.mem_cons_of_mem _ (List.mem_cons_self ..)
    exact (hinv _ hk_nb).2 htm1
  exact And.intro h2c (And.intro h2a (And.intro h2d (And.intro hreach
    (And.intro hpsc (And.intro hcsg hnobin)))))

/-- Empty-rule singleton KNF grammar witnessing the minimal `n = |N_1| = 1` alphabet boundary. -/
def kEmpty : KNFGrammar Unit Unit :=
  { start := (), rules := [] }

/-- Minimal alphabet boundary (`n = |N_1| = 1`) and general positivity `1 <= (kUsedN1 G).length`. -/
theorem boundary_n1_minimal :
    (kUsedN1 kEmpty).length = 1 /\
      (masopustPSCG kEmpty).IsPropagating /\
      (forall w, Not ((masopustPSCG kEmpty).langLM w)) /\
      (forall {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T), 1 <= (kUsedN1 G).length) := by
  have hlen : (kUsedN1 kEmpty).length = 1 := rfl
  have hprop : (masopustPSCG kEmpty).IsPropagating := masopustPSCG_isPropagating kEmpty
  have hempty : forall w, Not ((masopustPSCG kEmpty).langLM w) := by
    intro w hw
    have hk := (masopustPSCG_lang kEmpty w).mp hw
    have hinv : forall u, kEmpty.toGrammar.Derives [GSym.nt ()] u -> u = [GSym.nt ()] := by
      intro u hu
      induction hu with
      | refl => rfl
      | tail _ hstep _ =>
        cases hstep with | intro r hr1 => cases hr1 with | intro l h1 => cases h1 with | intro m h2 =>
        have hr := h2.1
        unfold KNFGrammar.toGrammar kEmpty at hr
        cases hr
    have heq := hinv _ hk
    cases w with
    | nil => cases heq
    | cons _ _ => cases heq
  exact And.intro hlen (And.intro hprop (And.intro hempty (fun G => kUsedN1_pos G)))

/-- Small binary-rule KNF grammar used to witness non-adjacent `AB` deadlocks under rule `5(c)`. -/
def kBinZ : KNFGrammar (Fin 3) (Fin 1) :=
  { start := 0, rules := [KRule.binary 1 2 0 0, KRule.term 0 0] }

private theorem mem_masopustRules5_base {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {A B C D : N} (hr : MemL (KRule.binary A B C D) G.rules) :
    MemL ({ lhs := [BarNT.m0_1 (GSym.nt A), BarNT.n1 (N1Sym.nt B), BarNT.endX],
            rhs := [[GSym.nt (BarNT.m5 A M5Stage.p1 0)], [GSym.nt (BarNT.prime B)],
              [GSym.nt (BarNT.n1 (n1At G 0))]] } : PSCRule (BarNT N T) T)
      (masopustPSCG G).rules := by
  let rule : PSCRule (BarNT N T) T :=
    { lhs := [BarNT.m0_1 (GSym.nt A), BarNT.n1 (N1Sym.nt B), BarNT.endX],
      rhs := [[GSym.nt (BarNT.m5 A M5Stage.p1 0)], [GSym.nt (BarNT.prime B)],
        [GSym.nt (BarNT.n1 (n1At G 0))]] }
  have hr5 : MemL rule (masopustRules5 G) := by
    unfold masopustRules5
    refine mem_flatMap_iff.mpr (Exists.intro (KRule.binary A B C D) (And.intro hr ?_))
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  unfold masopustPSCG
  exact memL_append_left (memL_append_right _ hr5)

private theorem mem_masopustRules5_hat {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {A B C D : N} (hr : MemL (KRule.binary A B C D) G.rules)
    {i : Nat} (hi : i < (kUsedN1 G).length) :
    MemL ({ lhs := [BarNT.m5 A M5Stage.p1 i, BarNT.n1 (n1At G i)],
            rhs := [[GSym.nt (BarNT.m5 A M5Stage.p2 i)], [GSym.nt (BarNT.hat (n1At G i))]] } :
        PSCRule (BarNT N T) T)
      (masopustPSCG G).rules := by
  let rule : PSCRule (BarNT N T) T :=
    { lhs := [BarNT.m5 A M5Stage.p1 i, BarNT.n1 (n1At G i)],
      rhs := [[GSym.nt (BarNT.m5 A M5Stage.p2 i)], [GSym.nt (BarNT.hat (n1At G i))]] }
  have hr5 : MemL rule (masopustRules5 G) := by
    unfold masopustRules5
    refine mem_flatMap_iff.mpr (Exists.intro (KRule.binary A B C D) (And.intro hr ?_))
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    refine memL_append_left (memL_append_left (memL_append_left (memL_append_left (memL_append_right _ ?_))))
    exact List.mem_map.mpr (Exists.intro i (And.intro (List.mem_range.mpr hi) rfl))
  unfold masopustPSCG
  exact memL_append_left (memL_append_right _ hr5)

private theorem mem_masopustRules5_adv {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) {A B C D : N} (hr : MemL (KRule.binary A B C D) G.rules)
    {j : Nat} (hj : j < (kUsedN1 G).length - 1) {E : BarNT N T} (hE : MemL E (kUsedN34 G)) :
    MemL ({ lhs := [BarNT.m5 A M5Stage.p3 j, E, BarNT.n1 (n1At G j)],
            rhs := [[GSym.nt (BarNT.m5 A M5Stage.p1 (j + 1))], [GSym.nt E],
              [GSym.nt (BarNT.n1 (n1At G (j + 1)))]] } : PSCRule (BarNT N T) T)
      (masopustPSCG G).rules := by
  let rule : PSCRule (BarNT N T) T :=
    { lhs := [BarNT.m5 A M5Stage.p3 j, E, BarNT.n1 (n1At G j)],
      rhs := [[GSym.nt (BarNT.m5 A M5Stage.p1 (j + 1))], [GSym.nt E],
        [GSym.nt (BarNT.n1 (n1At G (j + 1)))]] }
  have hr5 : MemL rule (masopustRules5 G) := by
    unfold masopustRules5
    refine mem_flatMap_iff.mpr (Exists.intro (KRule.binary A B C D) (And.intro hr ?_))
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    refine memL_append_left (memL_append_left (memL_append_right _ ?_))
    refine mem_flatMap_iff.mpr (Exists.intro j (And.intro (List.mem_range.mpr hj) ?_))
    exact List.mem_map.mpr (Exists.intro E (And.intro hE rfl))
  unfold masopustPSCG
  exact memL_append_left (memL_append_right _ hr5)

private theorem dead_hat_before_sep_single {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : KNFGrammar N T) (A B_s : N) (idx : Nat) (x : N1Sym N T) (sep : BarNT N T)
    (hsep : sep = BarNT.prime B_s \/ Exists fun a => sep = BarNT.pair4p B_s a)
    (tail : List (GSym (BarNT N T) T))
    (htail : forall s : BarNT N T, (forall y, s = BarNT.n1 y -> False) ->
      (forall a b, s = BarNT.pair3 a b -> False) -> (s = BarNT.endX -> False) -> NotMemL (GSym.nt s) tail) :
    IsNormalForm (masopustPSCG G).lmStep
      ([GSym.nt (BarNT.m5 A M5Stage.p2 idx), GSym.nt (BarNT.hat x), GSym.nt sep] ++ tail) := by
  simpa only [List.nil_append, List.append_assoc, List.cons_append] using
    dead_of_hat_before_sep (G := G) (pre := []) (mid1a := []) (mid1b := []) (tail := tail)
      (A := A) (B_s := B_s) (idx := idx) (x := x) (sep := sep)
      (fun _ _ => notMemL_nil _) (fun _ _ => notMemL_nil _) (fun _ _ => notMemL_nil _) hsep htail

/-- Non-adjacent `AB` deadlocks under `5(c)` for both `Z in V - T` and `bar(a) in bar(T)`, plus 2-step reachability. -/
theorem nonadjacent_5c_deadlocks :
    let u_nt0 : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m0_1 (GSym.nt 1)), GSym.nt (BarNT.n1 (N1Sym.nt 1)),
        GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt BarNT.endX]
    let u_ntd : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 1)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))]
    let E : BarNT (Fin 3) (Fin 1) := BarNT.pair3 (GSym.nt 0) (GSym.nt 0)
    let u_bar0 : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m5 1 M5Stage.p3 2), GSym.nt (BarNT.n1 (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt E, GSym.nt (BarNT.n1 (N1Sym.nt 0))]
    let u_bard : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt E, GSym.nt (BarNT.n1 (N1Sym.bar 0))]
    RedStar (masopustPSCG kBinZ).lmStep u_nt0 u_ntd /\
      IsNormalForm (masopustPSCG kBinZ).lmStep u_ntd /\
      RedStar (masopustPSCG kBinZ).lmStep u_bar0 u_bard /\
      IsNormalForm (masopustPSCG kBinZ).lmStep u_bard /\
      IsNormalForm (masopustPSCG kBinZ).lmStep
        [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 0)),
          GSym.nt (BarNT.pair4p 2 (GSym.tm 0))] /\
      IsNormalForm (masopustPSCG kBinZ).lmStep
        [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
          GSym.nt (BarNT.pair4p 2 (GSym.tm 0))] := by
  have hbin : MemL (KRule.binary (1 : Fin 3) 2 0 0) kBinZ.rules := List.mem_cons_self ..
  have hn0 : n1At kBinZ 0 = N1Sym.nt 1 := rfl
  have hn2 : n1At kBinZ 2 = N1Sym.nt 0 := rfl
  have hn3 : n1At kBinZ 3 = N1Sym.bar 0 := rfl
  have hlt0 : 0 < (kUsedN1 kBinZ).length := by decide
  have hlt2 : 2 < (kUsedN1 kBinZ).length - 1 := by decide
  have hlt3 : 3 < (kUsedN1 kBinZ).length := by decide
  have hE : MemL (BarNT.pair3 (GSym.nt (0 : Fin 3)) (GSym.nt 0) : BarNT (Fin 3) (Fin 1)) (kUsedN34 kBinZ) := by
    decide
  have hr_base := mem_masopustRules5_base kBinZ hbin
  have hr_hat0 := mem_masopustRules5_hat kBinZ hbin hlt0
  have hr_adv2 := mem_masopustRules5_adv kBinZ hbin hlt2 hE
  have hr_hat3 := mem_masopustRules5_hat kBinZ hbin hlt3
  rw [hn0] at hr_base hr_hat0
  rw [hn2, hn3] at hr_adv2
  rw [hn3] at hr_hat3
  have hs1_nt : (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m0_1 (GSym.nt 1)), GSym.nt (BarNT.n1 (N1Sym.nt 1)),
        GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt BarNT.endX]
      [GSym.nt (BarNT.m5 1 M5Stage.p1 0), GSym.nt (BarNT.n1 (N1Sym.nt 1)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))] := by
    have hap := PSCRule.applies_lm_3 (N := BarNT (Fin 3) (Fin 1)) (T := Fin 1)
      (u1 := []) (u2 := [GSym.nt (BarNT.n1 (N1Sym.nt 1))]) (u3 := []) (u4 := [])
      (A1 := BarNT.m0_1 (GSym.nt 1)) (A2 := BarNT.n1 (N1Sym.nt 2)) (A3 := BarNT.endX)
      (x1 := [GSym.nt (BarNT.m5 1 M5Stage.p1 0)]) (x2 := [GSym.nt (BarNT.prime 2)])
      (x3 := [GSym.nt (BarNT.n1 (N1Sym.nt 1))])
      (notMemL_nil _) (notMemL_singleton_ne (fun h => by cases h)) (notMemL_nil _)
    exact Exists.intro _ (And.intro hr_base hap)
  have hs2_nt : (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p1 0), GSym.nt (BarNT.n1 (N1Sym.nt 1)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))]
      [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 1)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))] := by
    have hap := PSCRule.applies_lm_2 (N := BarNT (Fin 3) (Fin 1)) (T := Fin 1) (u1 := []) (u2 := [])
      (u3 := [GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))])
      (A1 := BarNT.m5 1 M5Stage.p1 0) (A2 := BarNT.n1 (N1Sym.nt 1))
      (x1 := [GSym.nt (BarNT.m5 1 M5Stage.p2 0)]) (x2 := [GSym.nt (BarNT.hat (N1Sym.nt 1))])
      (notMemL_nil _) (notMemL_nil _)
    exact Exists.intro _ (And.intro hr_hat0 hap)
  have hdead_nt : IsNormalForm (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 1)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))] :=
    dead_hat_before_sep_single kBinZ 1 2 0 (N1Sym.nt 1) (BarNT.prime 2) (Or.inl rfl)
      [GSym.nt (BarNT.n1 (N1Sym.nt 1))] (fun s hn1 _ _ hm => by
        cases hm with
        | head => exact hn1 (N1Sym.nt 1) rfl
        | tail _ hm' => cases hm')
  have hs1_bar : (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p3 2), GSym.nt (BarNT.n1 (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)),
        GSym.nt (BarNT.n1 (N1Sym.nt 0))]
      [GSym.nt (BarNT.m5 1 M5Stage.p1 3), GSym.nt (BarNT.n1 (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)),
        GSym.nt (BarNT.n1 (N1Sym.bar 0))] := by
    have hap := PSCRule.applies_lm_3 (N := BarNT (Fin 3) (Fin 1)) (T := Fin 1)
      (u1 := []) (u2 := [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.nt (BarNT.prime 2)]) (u3 := []) (u4 := [])
      (A1 := BarNT.m5 1 M5Stage.p3 2) (A2 := BarNT.pair3 (GSym.nt 0) (GSym.nt 0)) (A3 := BarNT.n1 (N1Sym.nt 0))
      (x1 := [GSym.nt (BarNT.m5 1 M5Stage.p1 3)]) (x2 := [GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0))])
      (x3 := [GSym.nt (BarNT.n1 (N1Sym.bar 0))])
      (notMemL_nil _)
      (fun hm => by cases hm with | tail _ hm' => cases hm' with | tail _ hm'' => cases hm'')
      (notMemL_nil _)
    exact Exists.intro _ (And.intro hr_adv2 hap)
  have hs2_bar : (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p1 3), GSym.nt (BarNT.n1 (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)),
        GSym.nt (BarNT.n1 (N1Sym.bar 0))]
      [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)),
        GSym.nt (BarNT.n1 (N1Sym.bar 0))] := by
    have hap := PSCRule.applies_lm_2 (N := BarNT (Fin 3) (Fin 1)) (T := Fin 1) (u1 := []) (u2 := [])
      (u3 := [GSym.nt (BarNT.prime 2), GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)),
        GSym.nt (BarNT.n1 (N1Sym.bar 0))])
      (A1 := BarNT.m5 1 M5Stage.p1 3) (A2 := BarNT.n1 (N1Sym.bar 0))
      (x1 := [GSym.nt (BarNT.m5 1 M5Stage.p2 3)]) (x2 := [GSym.nt (BarNT.hat (N1Sym.bar 0))])
      (notMemL_nil _) (notMemL_nil _)
    exact Exists.intro _ (And.intro hr_hat3 hap)
  have hdead_bar : IsNormalForm (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)),
        GSym.nt (BarNT.n1 (N1Sym.bar 0))] :=
    dead_hat_before_sep_single kBinZ 1 2 3 (N1Sym.bar 0) (BarNT.prime 2) (Or.inl rfl)
      [GSym.nt (BarNT.pair3 (GSym.nt 0) (GSym.nt 0)), GSym.nt (BarNT.n1 (N1Sym.bar 0))]
      (fun s hn1 hp3 _ hm => by
        cases hm with
        | head => exact hp3 _ _ rfl
        | tail _ hm' => cases hm' with | head => exact hn1 _ rfl | tail _ hm'' => cases hm'')
  have hdead_p4_nt : IsNormalForm (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 0)),
        GSym.nt (BarNT.pair4p 2 (GSym.tm 0))] :=
    dead_hat_before_sep_single kBinZ 1 2 0 (N1Sym.nt 0) (BarNT.pair4p 2 (GSym.tm 0))
      (Or.inr (Exists.intro (GSym.tm 0) rfl)) [] (fun _ _ _ _ => notMemL_nil _)
  have hdead_p4_bar : IsNormalForm (masopustPSCG kBinZ).lmStep
      [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
        GSym.nt (BarNT.pair4p 2 (GSym.tm 0))] :=
    dead_hat_before_sep_single kBinZ 1 2 3 (N1Sym.bar 0) (BarNT.pair4p 2 (GSym.tm 0))
      (Or.inr (Exists.intro (GSym.tm 0) rfl)) [] (fun _ _ _ _ => notMemL_nil _)
  exact And.intro (RedStar.head hs1_nt (RedStar.single hs2_nt))
    (And.intro hdead_nt (And.intro (RedStar.head hs1_bar (RedStar.single hs2_bar))
      (And.intro hdead_bar (And.intro hdead_p4_nt hdead_p4_bar))))

/-- Premature Phase-6 `endX` consumption leaves `n1 (bar 0)` permanently deadlocked (`dead_of_no_markers`). -/
theorem premature_6c_deadlock :
    let u0 : List (GSym (BarNT (Fin 3) (Fin 2)) (Fin 2)) :=
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.nt (BarNT.m4 0 1), GSym.nt BarNT.endX]
    let u_dead : List (GSym (BarNT (Fin 3) (Fin 2)) (Fin 2)) :=
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.tm 0, GSym.tm 1]
    (masopustPSCG kTwoSym).lmStep u0 u_dead /\
      IsNormalForm (masopustPSCG kTwoSym).lmStep u_dead := by
  have ht0 : MemL (0 : Fin 2) kTwoSym.toGrammar.usedTerms := by decide
  have ht1 : MemL (1 : Fin 2) kTwoSym.toGrammar.usedTerms := by decide
  let r6 : PSCRule (BarNT (Fin 3) (Fin 2)) (Fin 2) :=
    { lhs := [BarNT.m4 (0 : Fin 2) 1, BarNT.endX], rhs := [[GSym.tm 0], [GSym.tm 1]] }
  have hr6 : MemL r6 (masopustRules6 kTwoSym) := by
    unfold masopustRules6
    refine mem_flatMap_iff.mpr (Exists.intro (0 : Fin 2) (And.intro ht0 ?_))
    refine mem_flatMap_iff.mpr (Exists.intro (1 : Fin 2) (And.intro ht1 ?_))
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hr : MemL r6 (masopustPSCG kTwoSym).rules := by
    unfold masopustPSCG
    exact memL_append_right _ hr6
  have hstep : (masopustPSCG kTwoSym).lmStep
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.nt (BarNT.m4 0 1), GSym.nt BarNT.endX]
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.tm 0, GSym.tm 1] := by
    have hap := PSCRule.applies_lm_2 (N := BarNT (Fin 3) (Fin 2)) (T := Fin 2)
      (u1 := [GSym.nt (BarNT.n1 (N1Sym.bar 0))]) (u2 := []) (u3 := [])
      (A1 := BarNT.m4 0 1) (A2 := BarNT.endX) (x1 := [GSym.tm 0]) (x2 := [GSym.tm 1])
      (notMemL_singleton_ne (fun h => by cases h)) (notMemL_nil _)
    exact Exists.intro _ (And.intro hr hap)
  have hdead : IsNormalForm (masopustPSCG kTwoSym).lmStep
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.tm 0, GSym.tm 1] :=
    dead_of_no_markers (G := kTwoSym)
      (fun hm => by
        cases hm with | tail _ hm1 => cases hm1 with | tail _ hm2 => cases hm2 with | tail _ hm3 => cases hm3)
      (fun _ hm => by
        cases hm with | tail _ hm1 => cases hm1 with | tail _ hm2 => cases hm2 with | tail _ hm3 => cases hm3)
      (fun _ _ hm => by
        cases hm with | tail _ hm1 => cases hm1 with | tail _ hm2 => cases hm2 with | tail _ hm3 => cases hm3)
      (fun _ _ _ hm => by
        cases hm with | tail _ hm1 => cases hm1 with | tail _ hm2 => cases hm2 with | tail _ hm3 => cases hm3)
      (fun _ _ hm => by
        cases hm with | tail _ hm1 => cases hm1 with | tail _ hm2 => cases hm2 with | tail _ hm3 => cases hm3)
  exact And.intro hstep hdead

/-- Propagating SCG separating unordered derivations (`langFree`) from strict leftmost derivations (`langLM`). -/
def sepPSCG : PSCG (Fin 4) (Fin 2) :=
  { start := 0,
    rules := [
      { lhs := [0], rhs := [[GSym.nt 1, GSym.nt 1, GSym.nt 2]] },
      { lhs := [1, 2], rhs := [[GSym.nt 3], [GSym.tm 1]] },
      { lhs := [1, 3], rhs := [[GSym.tm 0], [GSym.tm 0]] }
    ] }

private theorem interleave_one {alpha : Type} (g0 g1 a0 : List alpha) :
    interleave [g0, g1] [a0] = g0 ++ a0 ++ g1 := by
  simp only [interleave]

private theorem interleave_two {alpha : Type} (g0 g1 g2 a0 a1 : List alpha) :
    interleave [g0, g1, g2] [a0, a1] = g0 ++ a0 ++ g1 ++ a1 ++ g2 := by
  simp only [interleave, List.append_assoc]

/-- Strict leftmost vs unordered separation: `sepPSCG` accepts `[0, 0, 1]` under `langFree` with empty `langLM`. -/
theorem sepPSCG_separation :
    sepPSCG.IsPropagating /\
      sepPSCG.langFree [0, 0, 1] /\
      (forall w, Not (sepPSCG.langLM w)) /\
      (forall w, Not ((pscgLMToCSG sepPSCG).Lang w)) := by
  have hprop : sepPSCG.IsPropagating := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    . exact And.intro (fun h => by cases h) (And.intro rfl (fun x hx => by
        cases List.mem_singleton.mp hx with | refl => intro h; cases h))
    . rcases List.mem_cons.mp hr1 with rfl | hr2
      . exact And.intro (fun h => by cases h) (And.intro rfl (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          . intro h; cases h
          . rw [List.mem_singleton.mp hx1]; intro h; cases h))
      . rw [List.mem_singleton.mp hr2]
        exact And.intro (fun h => by cases h) (And.intro rfl (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          . intro h; cases h
          . rw [List.mem_singleton.mp hx1]; intro h; cases h))
  have hf1 : sepPSCG.freeStep [GSym.nt 0] [GSym.nt 1, GSym.nt 1, GSym.nt 2] := by
    have hap : PSCRule.Applies .free
        ({ lhs := [0], rhs := [[GSym.nt 1, GSym.nt 1, GSym.nt 2]] } : PSCRule (Fin 4) (Fin 2))
        [GSym.nt 0] [GSym.nt 1, GSym.nt 1, GSym.nt 2] := by
      refine And.intro rfl (Exists.intro [[], []] (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
      exact And.intro (fun h => by cases h) (fun h => by cases h)
    exact Exists.intro _ (And.intro (List.mem_cons_self ..) hap)
  have hf2 : sepPSCG.freeStep [GSym.nt 1, GSym.nt 1, GSym.nt 2]
      [GSym.nt 1, GSym.nt 3, GSym.tm 1] := by
    have hap : PSCRule.Applies .free
        ({ lhs := [1, 2], rhs := [[GSym.nt 3], [GSym.tm 1]] } : PSCRule (Fin 4) (Fin 2))
        [GSym.nt 1, GSym.nt 1, GSym.nt 2] [GSym.nt 1, GSym.nt 3, GSym.tm 1] := by
      refine And.intro rfl (Exists.intro [[GSym.nt 1], [], []]
        (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
      exact And.intro (fun h => by cases h) (fun h => by cases h)
    exact Exists.intro _ (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hap)
  have hf3 : sepPSCG.freeStep [GSym.nt 1, GSym.nt 3, GSym.tm 1] [GSym.tm 0, GSym.tm 0, GSym.tm 1] := by
    have hap : PSCRule.Applies .free
        ({ lhs := [1, 3], rhs := [[GSym.tm 0], [GSym.tm 0]] } : PSCRule (Fin 4) (Fin 2))
        [GSym.nt 1, GSym.nt 3, GSym.tm 1] [GSym.tm 0, GSym.tm 0, GSym.tm 1] := by
      refine And.intro rfl (Exists.intro [[], [], [GSym.tm 1]]
        (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
      exact And.intro (fun h => by cases h) (fun h => by cases h)
    exact Exists.intro _ (And.intro (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hap)
  have hfree : sepPSCG.langFree [0, 0, 1] := RedStar.head hf1 (RedStar.head hf2 (RedStar.single hf3))
  have hinv : forall u : List (GSym (Fin 4) (Fin 2)), RedStar sepPSCG.lmStep [GSym.nt 0] u ->
      u = [GSym.nt 0] \/ u = [GSym.nt 1, GSym.nt 1, GSym.nt 2] \/ u = [GSym.nt 3, GSym.nt 1, GSym.tm 1] := by
    intro u hu
    induction hu with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      cases hstep with | intro r hr1 =>
      have hr := hr1.1
      have hap := hr1.2
      cases hap with | intro _ h1 =>
      cases h1 with | intro gaps h2 =>
      have hglen := h2.1
      have hu_eq := h2.2.1
      have hv_eq := h2.2.2.1
      have hlm := h2.2.2.2.1 rfl
      rcases List.mem_cons.mp hr with rfl | hr_tail
      . cases gaps with
        | nil => cases hglen
        | cons g0 gs1 =>
          cases gs1 with
          | nil => cases hglen
          | cons g1 gs2 =>
            cases gs2 with
            | cons _ _ => cases hglen
            | nil =>
              rw [List.map_cons, List.map_nil, interleave_one] at hu_eq
              rw [interleave_one] at hv_eq
              have hm0 : MemL (GSym.nt (0 : Fin 4)) (g0 ++ [GSym.nt 0] ++ g1) :=
                memL_append_left (memL_append_right _ (List.mem_cons_self ..))
              rw [<- hu_eq] at hm0
              rcases ih with rfl | rfl | rfl
              . cases g0 with
                | cons _ _ =>
                  simp only [List.cons_append, List.cons.injEq] at hu_eq
                  exact False.elim (notMemL_nil (GSym.nt (0 : Fin 4))
                    (by rw [hu_eq.2]; exact memL_append_left (memL_append_right _ (List.mem_cons_self ..))))
                | nil =>
                  cases g1 with
                  | cons _ _ => simp only [List.nil_append, List.cons_append] at hu_eq; cases hu_eq
                  | nil => rw [hv_eq]; exact Or.inr (Or.inl rfl)
              . cases hm0 with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3
              . cases hm0 with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3
      . rcases List.mem_cons.mp hr_tail with rfl | hr_tail2
        . cases gaps with
          | nil => cases hglen
          | cons g0 gs1 =>
            cases gs1 with
            | nil => cases hglen
            | cons g1 gs2 =>
              cases gs2 with
              | nil => cases hglen
              | cons g2 gs3 =>
                cases gs3 with
                | cons _ _ => cases hglen
                | nil =>
                  rw [List.map_cons, List.map_cons, List.map_nil, interleave_two] at hu_eq
                  rw [interleave_two] at hv_eq
                  have hno1 : NotMemL (GSym.nt (1 : Fin 4)) g0 :=
                    hlm 0 (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 2)
                  have hm2 : MemL (GSym.nt (2 : Fin 4)) (g0 ++ [GSym.nt 1] ++ g1 ++ [GSym.nt 2] ++ g2) :=
                    memL_append_left (memL_append_right _ (List.mem_cons_self ..))
                  rw [<- hu_eq] at hm2
                  rcases ih with rfl | rfl | rfl
                  . cases hm2 with | tail _ h1 => cases h1
                  . cases g0 with
                    | cons a0 gs0 =>
                      simp only [List.cons_append, List.cons.injEq] at hu_eq
                      exact False.elim (hno1 (by rw [hu_eq.1]; exact List.mem_cons_self ..))
                    | nil =>
                      simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu_eq
                      cases g1 with
                      | nil => cases hu_eq.2
                      | cons b0 bs0 =>
                        simp only [List.cons_append, List.cons.injEq] at hu_eq
                        cases bs0 with
                        | cons c0 cs0 =>
                          simp only [List.cons_append, List.cons.injEq] at hu_eq
                          exact False.elim (notMemL_nil (GSym.nt (2 : Fin 4))
                            (by rw [hu_eq.2.2.2]; exact memL_append_left (memL_append_right _ (List.mem_cons_self ..))))
                        | nil =>
                          cases g2 with
                          | cons _ _ =>
                            simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu_eq
                            cases hu_eq.2.2.2
                          | nil =>
                            rw [hv_eq, <- hu_eq.2.1]
                            exact Or.inr (Or.inr rfl)
                  . cases hm2 with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3
        . cases List.mem_singleton.mp hr_tail2
          cases gaps with
          | nil => cases hglen
          | cons g0 gs1 =>
            cases gs1 with
            | nil => cases hglen
            | cons g1 gs2 =>
              cases gs2 with
              | nil => cases hglen
              | cons g2 gs3 =>
                cases gs3 with
                | cons _ _ => cases hglen
                | nil =>
                  rw [List.map_cons, List.map_cons, List.map_nil, interleave_two] at hu_eq
                  have hm3 : MemL (GSym.nt (3 : Fin 4)) (g0 ++ [GSym.nt 1] ++ g1 ++ [GSym.nt 3] ++ g2) :=
                    memL_append_left (memL_append_right _ (List.mem_cons_self ..))
                  rw [<- hu_eq] at hm3
                  rcases ih with rfl | rfl | rfl
                  . cases hm3 with | tail _ h1 => cases h1
                  . cases hm3 with | tail _ h1 => cases h1 with | tail _ h2 => cases h2 with | tail _ h3 => cases h3
                  . cases g0 with
                    | nil => simp only [List.nil_append, List.cons_append] at hu_eq; cases hu_eq
                    | cons a0 gs0 =>
                      simp only [List.cons_append, List.cons.injEq] at hu_eq
                      cases gs0 with
                      | cons _ _ =>
                        simp only [List.cons_append, List.cons.injEq] at hu_eq
                        exact False.elim (hlm 0 (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 2)
                          (List.mem_cons_of_mem _ (by rw [<- hu_eq.2.1]; exact List.mem_cons_self ..)))
                      | nil =>
                        have hu' := hu_eq.2
                        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu'
                        cases g1 with
                        | nil =>
                          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu'
                          cases hu'.2.1
                        | cons _ _ =>
                          simp only [List.cons_append, List.cons.injEq] at hu'
                          exact False.elim (notMemL_nil (GSym.nt (3 : Fin 4))
                            (by rw [hu'.2.2]; exact memL_append_left (memL_append_right _ (List.mem_cons_self ..))))
  have hlm_empty : forall w, Not (sepPSCG.langLM w) := by
    intro w hw
    rcases hinv (w.map GSym.tm) hw with h0 | h1 | h2
    . cases w with | nil => cases h0 | cons _ _ => cases h0
    . cases w with | nil => cases h1 | cons _ _ => cases h1
    . cases w with | nil => cases h2 | cons _ _ => cases h2
  have hcsg_empty : forall w, Not ((pscgLMToCSG sepPSCG).Lang w) :=
    fun w hw => hlm_empty w ((pscgLMToCSG_lang hprop w).mp hw)
  exact And.intro hprop (And.intro hfree (And.intro hlm_empty hcsg_empty))

end ConcreteControls

section MasterAtlas

/-- Complete formalized atlas for Masopust and Techet (2008): Lemma 1, Theorem 1, Corollary 1,
and all kernel-checked boundary, cursor, deadlock, and separation controls. -/
structure MasopustT08Atlas : Prop where
  -- Lemma 1 (Kuroda 1964): CSG, NCG, and KNF define the same language family.
  lemma1_kuroda : forall {T : Type} [DecidableEq T] (L : List T -> Prop),
    (LangGeneratedByCSG L <-> LangGeneratedByNCG L) /\ (LangGeneratedByNCG L <-> LangGeneratedByKNF L)
  -- Theorem 1 (Masopust and Techet 2008): L(PSC, lm) = L(CS).
  theorem1_lm : forall {T : Type} [DecidableEq T] (L : List T -> Prop),
    LangGeneratedByCSG L <-> LangGeneratedByPSCLM L
  -- Corollary 1 (Masopust and Techet 2008): L(PSC, rm) = L(CS).
  corollary1_rm : forall {T : Type} [DecidableEq T] (L : List T -> Prop),
    LangGeneratedByCSG L <-> LangGeneratedByPSCRM L
  -- Double reversal on scattered context grammars is the identity.
  rev_pscg_involutive : forall {N T : Type} (P : PSCG N T), revPSCG (revPSCG P) = P
  -- Concrete 1(a) rule firing for kOneSym.
  ctrl_rule1a_step : (masopustPSCG kOneSym).lmStep [GSym.nt BarNT.start] [GSym.tm ()]
  -- Singleton KNF end-to-end execution and length-2 rejection.
  ctrl_oneSym_e2e :
    (masopustPSCG kOneSym).langLM [()] /\
      (pscgLMToCSG (masopustPSCG kOneSym)).Lang [()] /\
      Not ((masopustPSCG kOneSym).langLM [(), ()])
  -- Multi-symbol witness and singleton exclusion across KNF, PSCG, NCG, and CSG.
  ctrl_twoSym_witness :
    kTwoSym.toGrammar.Lang [0, 1] /\
      (masopustPSCG kTwoSym).langLM [0, 1] /\
      (pscgLMToNCG (masopustPSCG kTwoSym)).Lang [0, 1] /\
      (pscgLMToCSG (masopustPSCG kTwoSym)).Lang [0, 1] /\
      Not (kTwoSym.toGrammar.Lang [0]) /\
      Not ((masopustPSCG kTwoSym).langLM [0])
  -- Repeated-symbol 2(c)+2(d)+2(a) cursor walk, lm_reach_pen reachability, and non-binary control.
  ctrl_repeat_cursor :
    let u0 : List (GSym (BarNT (Fin 6) (Fin 3)) (Fin 3)) :=
      [GSym.nt (BarNT.m0_1 (GSym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
    let u1 : List (GSym (BarNT (Fin 6) (Fin 3)) (Fin 3)) :=
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_1 (GSym.nt 2)), GSym.nt (BarNT.pair3 (GSym.nt 2) (GSym.nt 3))]
    let u2 : List (GSym (BarNT (Fin 6) (Fin 3)) (Fin 3)) :=
      [GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt (BarNT.m0_2 (GSym.nt 2) (GSym.nt 3))]
    (masopustPSCG kRepeat).lmStep u0 u1 /\
      (masopustPSCG kRepeat).lmStep u1 u2 /\
      (masopustPSCG kRepeat).lmStep u1 u0 /\
      (forall s, EncConfig kRepeat [GSym.nt 2, GSym.nt 2, GSym.nt 3] s ->
        RedStar (masopustPSCG kRepeat).lmStep s (encPen [GSym.nt 2] (GSym.nt 2) (GSym.nt 3))) /\
      (masopustPSCG kRepeat).langLM [0, 1, 2] /\
      (pscgLMToCSG (masopustPSCG kRepeat)).Lang [0, 1, 2] /\
      Not ((masopustPSCG kRepeatNoBin).langLM [0, 1, 2])
  -- Minimal alphabet boundary n = |N_1| = 1 and general 1 <= (kUsedN1 G).length.
  ctrl_n1_minimal :
    (kUsedN1 kEmpty).length = 1 /\
      (masopustPSCG kEmpty).IsPropagating /\
      (forall w, Not ((masopustPSCG kEmpty).langLM w)) /\
      (forall {N T : Type} [DecidableEq N] [DecidableEq T] (G : KNFGrammar N T), 1 <= (kUsedN1 G).length)
  -- Non-adjacent AB deadlocks via 5(c) for both Z in V - T and bar(a) in bar(T).
  ctrl_nonadj_5c_deadlocks :
    let u_nt0 : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m0_1 (GSym.nt 1)), GSym.nt (BarNT.n1 (N1Sym.nt 1)),
        GSym.nt (BarNT.n1 (N1Sym.nt 2)), GSym.nt BarNT.endX]
    let u_ntd : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 1)),
        GSym.nt (BarNT.prime 2), GSym.nt (BarNT.n1 (N1Sym.nt 1))]
    let E : BarNT (Fin 3) (Fin 1) := BarNT.pair3 (GSym.nt 0) (GSym.nt 0)
    let u_bar0 : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m5 1 M5Stage.p3 2), GSym.nt (BarNT.n1 (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt E, GSym.nt (BarNT.n1 (N1Sym.nt 0))]
    let u_bard : List (GSym (BarNT (Fin 3) (Fin 1)) (Fin 1)) :=
      [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
        GSym.nt (BarNT.prime 2), GSym.nt E, GSym.nt (BarNT.n1 (N1Sym.bar 0))]
    RedStar (masopustPSCG kBinZ).lmStep u_nt0 u_ntd /\
      IsNormalForm (masopustPSCG kBinZ).lmStep u_ntd /\
      RedStar (masopustPSCG kBinZ).lmStep u_bar0 u_bard /\
      IsNormalForm (masopustPSCG kBinZ).lmStep u_bard /\
      IsNormalForm (masopustPSCG kBinZ).lmStep
        [GSym.nt (BarNT.m5 1 M5Stage.p2 0), GSym.nt (BarNT.hat (N1Sym.nt 0)),
          GSym.nt (BarNT.pair4p 2 (GSym.tm 0))] /\
      IsNormalForm (masopustPSCG kBinZ).lmStep
        [GSym.nt (BarNT.m5 1 M5Stage.p2 3), GSym.nt (BarNT.hat (N1Sym.bar 0)),
          GSym.nt (BarNT.pair4p 2 (GSym.tm 0))]
  -- Premature 6(b) marker consumption leaving an unescaped bar(0) deadlock.
  ctrl_premature_6c_deadlock :
    let u0 : List (GSym (BarNT (Fin 3) (Fin 2)) (Fin 2)) :=
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.nt (BarNT.m4 0 1), GSym.nt BarNT.endX]
    let u_dead : List (GSym (BarNT (Fin 3) (Fin 2)) (Fin 2)) :=
      [GSym.nt (BarNT.n1 (N1Sym.bar 0)), GSym.tm 0, GSym.tm 1]
    (masopustPSCG kTwoSym).lmStep u0 u_dead /\
      IsNormalForm (masopustPSCG kTwoSym).lmStep u_dead
  -- Strict leftmost vs unordered separation for propagating scattered context grammars.
  ctrl_sep_free_vs_lm :
    sepPSCG.IsPropagating /\
      sepPSCG.langFree [0, 0, 1] /\
      (forall w, Not (sepPSCG.langLM w)) /\
      (forall w, Not ((pscgLMToCSG sepPSCG).Lang w))

/-- Master atlas witness bundling all Masopust and Techet (2008) equivalences and controls. -/
theorem masopustT08_master_atlas : MasopustT08Atlas :=
  { lemma1_kuroda := fun L => masopustT08_lemma1_kuroda_nf L,
    theorem1_lm := fun L => masopustT08_theorem1_psc_lm_eq_cs L,
    corollary1_rm := fun L => masopustT08_corollary1_psc_rm_eq_cs L,
    rev_pscg_involutive := fun P => revPSCG_revPSCG P,
    ctrl_rule1a_step := kOneSym_lm_rule1a,
    ctrl_oneSym_e2e := kOneSym_end_to_end,
    ctrl_twoSym_witness := kTwoSym_witness_and_singleton_control,
    ctrl_repeat_cursor := kRepeat_cursor_and_derivation,
    ctrl_n1_minimal := boundary_n1_minimal,
    ctrl_nonadj_5c_deadlocks := nonadjacent_5c_deadlocks,
    ctrl_premature_6c_deadlock := premature_6c_deadlock,
    ctrl_sep_free_vs_lm := sepPSCG_separation }

end MasterAtlas

end PNP.MasopustT08

