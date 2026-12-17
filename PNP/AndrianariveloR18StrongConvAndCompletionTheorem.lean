/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AndrianariveloR18UnifAndCritPairCore

/-!
# Andrianarivelo and Rety (2018): Strong Convergence, Automata Decidability, and Completion

Zero-Mathlib formalization of Sections 3–5 (prefix-language rewriting, **Theorem 24**,
**Theorem 28**, **Examples 25, 30, 31**, and extended Knuth–Bendix completion **Lemmas 32–33**
and **Corollary 34**) of Nirina Andrianarivelo and Pierre Rety, *"Confluence of
Prefix-Constrained Rewrite Systems"*, *3rd FSCD 2018*, LIPIcs Vol. 108, Article 6, pp. 6:1–6:15
(`doi:10.4230/LIPIcs.FSCD.2018.6`).

## Main Components

1. **Prefix-Language Rewriting and Strong Convergence (`Def 18`, `Lemmas 19–23`, `Thm 24`, `Ex 25`):**
   - Prefix-language step `PStepLang` (**Definition 18**), context-preservation (**Lemma 19**),
     **Corollaries 20–21**, `StronglyConvergentCP` (**Definition 22**), direct proof of **Lemma 23**
     via inductive **Lemma 19**, **Theorem 24** (`WCR` and `Convergent` under `Noetherian`), and
     **Example 25** (`WCR` without strong convergence).
2. **Automata-Backed Decidability (`DPCTRS`, `computeS12`, Repaired `Theorem 28`):**
   - Deterministic complete DFA rule representation (`DPRule`, `DPCTRS`), reachable product state
     set `S_{1,2}` (`computeS12`), repaired two-clause **Theorem 28**, computable `checkPrefixPreservingB`,
     and explicit DFA counterexample exposing the literal `Thm 28` non-left-linear erasing bug.
3. **Extended Knuth–Bendix Completion (`Examples 30–31`, `Orient`..`Delete`, `Lemmas 32–33`, `Cor 34`):**
   - `PEq`, `PEqStep`, and inference steps (`CompletionStep`) with explicit rule well-formedness
     guard on `Orient` (and concrete `Deduce` counterexample `f(a, y) -> c`, `a -> b`),
     **Lemma 32** (soundness across all 4 rules via direct `t_mid` bridge), **Lemma 33**
     (completeness), **Corollary 34** (fair completion yields `Convergent`), and computable
     `StepFinder (PStep R)` bridging to `Huet80.decideConvOfConvergent_eq_true_iff`.
-/

set_option autoImplicit false

namespace PNP.AndrianariveloR18

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17

/-! ## Section 1: Prefix-Language Rewriting and Strong Convergence (`Def 18`, `Thm 24`, `Ex 25`) -/

/-- **Definition 18 (Prefix-Language Labeled Step, p. 6:8):**
`s ,->^{L0}_{[p, rl, sigma]} t` holds when `L0 ++ path(s, p) <= rl.lang`, `s|_p = sigma(l)`,
and `t = s[sigma(r)]_p`. -/
def PStepLangAt {F : Type} (R : PCTRS F) (L0 : List (Dir F) -> Prop)
    (p : Pos) (rl : PRule F) (sigma : Nat -> Term F) (s t : Term F) : Prop :=
  rl ∈ R /\ s.subterm? p = some (rl.lhs.subst sigma) /\
  (forall u, L0 u -> rl.lang (u ++ termPath s p)) /\
  t = s.replace p (rl.rhs.subst sigma)

/-- Unlabeled prefix-language rewrite relation `,->_R^{L0}` as an `ARS (Term F)`. -/
def PStepLang {F : Type} (R : PCTRS F) (L0 : List (Dir F) -> Prop) : ARS (Term F) :=
  fun s t => Exists fun p => Exists fun rl => Exists fun sigma => PStepLangAt R L0 p rl sigma s t

/-- **Remark (p. 6:8):** `,->_R^{{eps}}` coincides with ordinary pCTRS rewriting `,->_R`. -/
theorem pStepAt_iff_pStepLangAt_eps {F : Type} {R : PCTRS F} {p : Pos} {rl : PRule F}
    {sigma : Nat -> Term F} {s t : Term F} :
    PStepAt R p rl sigma s t <-> PStepLangAt R (fun u => u = []) p rl sigma s t := by
  constructor
  · rintro ⟨hrl, hsub, hlang, rfl⟩
    exact ⟨hrl, hsub, fun u hu => by subst hu; simpa using hlang, rfl⟩
  · rintro ⟨hrl, hsub, hlang, rfl⟩
    exact ⟨hrl, hsub, by simpa using hlang [] rfl, rfl⟩

/-- Unlabeled equivalence `,->_R <-> ,->_R^{{eps}}` (p. 6:8). -/
theorem pStep_iff_pStepLang_eps {F : Type} {R : PCTRS F} {s t : Term F} :
    PStep R s t <-> PStepLang R (fun u => u = []) s t := by
  constructor
  · rintro ⟨p, rl, sg, h⟩; exact ⟨p, rl, sg, pStepAt_iff_pStepLangAt_eps.mp h⟩
  · rintro ⟨p, rl, sg, h⟩; exact ⟨p, rl, sg, pStepAt_iff_pStepLangAt_eps.mpr h⟩

/-- **Lemma 19 (Prefix-Language Context Lifting, p. 6:8):**
If `s ,->^{L0}_{[p, rl, sigma]} t`, then for every context `(t0, p0)` with `path(t0, p0) in L0`,
`t0[s]_{p0} ,->_{[p0 ++ p, rl, sigma]} t0[t]_{p0}`. -/
theorem lemma19_pStepLang_context {F : Type} {R : PCTRS F} {L0 : List (Dir F) -> Prop}
    {p : Pos} {rl : PRule F} {sigma : Nat -> Term F} {s t : Term F}
    (h : PStepLangAt R L0 p rl sigma s t) {t0 sub : Term F} {p0 : Pos}
    (hsub0 : t0.subterm? p0 = some sub) (hlang0 : L0 (termPath t0 p0)) :
    PStepAt R (p0 ++ p) rl sigma (t0.replace p0 s) (t0.replace p0 t) := by
  rcases h with ⟨hrl, hsub, hlang, rfl⟩
  have hsub_s : (t0.replace p0 s).subterm? p0 = some s := Term.subterm?_replace_same s hsub0
  refine ⟨hrl, ?_, ?_, ?_⟩
  · rw [Term.subterm?_append, hsub_s]; exact hsub
  · rw [termPath_append p hsub_s, termPath_replace_self s hsub0]; exact hlang _ hlang0
  · exact (Term.replace_replace_below (t := t0) (p := p0) (r := p) s (rl.rhs.subst sigma) hsub0).symm

/-- Inductive `RedStar` lifting of **Lemma 19** universally quantified over contexts `(t0, p0)`. -/
theorem lemma19_redStar_context {F : Type} {R : PCTRS F} {L0 : List (Dir F) -> Prop}
    {s1 s2 : Term F} (hrs : RedStar (PStepLang R L0) s1 s2) :
    forall (t0 sub : Term F) (p0 : Pos), t0.subterm? p0 = some sub -> L0 (termPath t0 p0) ->
      RedStar (PStep R) (t0.replace p0 s1) (t0.replace p0 s2) := by
  induction hrs with
  | refl => intro _ _ _ _ _; exact RedStar.refl _
  | tail _ hstep ih =>
    intro t0 sub p0 hsub0 hlang0
    rcases hstep with ⟨p, rl, sigma, h⟩
    exact RedStar.tail (ih t0 sub p0 hsub0 hlang0)
      ⟨p0 ++ p, rl, sigma, lemma19_pStepLang_context h hsub0 hlang0⟩

/-- **Corollary 20 (Nonempty Prefix-Language Derivation Lifting, p. 6:8):**
If `L0` is nonempty and `s1 ,->*_{L0} s2`, there exists a witnessing context `(t0, p0)` such that
`t0[s1]_{p0} ,->* t0[s2]_{p0}`. -/
theorem corollary20_redStar_context {F : Type} {R : PCTRS F} {L0 : List (Dir F) -> Prop}
    (hne : Exists fun u => L0 u) {s1 s2 : Term F} (hrs : RedStar (PStepLang R L0) s1 s2) :
    Exists fun t0 : Term F => Exists fun p0 : Pos =>
      (Exists fun sub => t0.subterm? p0 = some sub) /\
      RedStar (PStep R) (t0.replace p0 s1) (t0.replace p0 s2) := by
  rcases hne with ⟨u, hu⟩; let tp := buildContextForPath u (.var 0)
  have hspec := buildContextForPath_spec u (.var 0)
  exact ⟨tp.1, tp.2, ⟨.var 0, hspec.1⟩,
    lemma19_redStar_context hrs tp.1 (.var 0) tp.2 hspec.1 (by rw [hspec.2]; exact hu)⟩

/-- **Corollary 21 (Termination Preservation for Nonempty Prefix Languages, p. 6:8):**
If `L0` is nonempty and `PStep R` is Noetherian, then `PStepLang R L0` is also Noetherian. -/
theorem corollary21_noetherian_pStepLang {F : Type} {R : PCTRS F} {L0 : List (Dir F) -> Prop}
    (hne : Exists fun u => L0 u) (hnoeth : Noetherian (PStep R)) : Noetherian (PStepLang R L0) := by
  rcases hne with ⟨u, hu⟩; let tp := buildContextForPath u (.var 0)
  have hspec := buildContextForPath_spec u (.var 0)
  refine Subrelation.wf (r := InvImage (fun y x => PStep R x y) (fun s => tp.1.replace tp.2 s))
    ?_ (InvImage.wf (fun s => tp.1.replace tp.2 s) hnoeth)
  intro y x ⟨p, rl, sigma, h⟩
  exact ⟨tp.2 ++ p, rl, sigma, lemma19_pStepLang_context h hspec.1 (by rw [hspec.2]; exact hu)⟩

/-- **Definition 22 (Strongly Convergent Critical Pair, p. 6:8):**
A critical pair `cp` is strongly convergent if `cp.lhs` and `cp.rhs` are joinable under
`,->_R^{cp.lang}`. -/
def StronglyConvergentCP {F : Type} (R : PCTRS F) (cp : CriticalPair F) : Prop :=
  Joinable (PStepLang R cp.lang) cp.lhs cp.rhs

/-- **Lemma 23 (Strong Convergence Implies Convergence, p. 6:8, direct Lemma 19 proof):**
Every strongly convergent critical pair is convergent over all contexts `(t0, p0)` matching
`cp.lang`. -/
theorem lemma23_stronglyConvergent_implies_convergent {F : Type} {R : PCTRS F} {cp : CriticalPair F}
    (hstr : StronglyConvergentCP R cp) : ConvergentCP R cp := by
  rcases hstr with ⟨w, hw1, hw2⟩
  intro t0 p0 sub hsub0 hlang0
  exact ⟨t0.replace p0 w, lemma19_redStar_context hw1 t0 sub p0 hsub0 hlang0,
    lemma19_redStar_context hw2 t0 sub p0 hsub0 hlang0⟩

/-- **Theorem 24 (Local Confluence via Strong Convergence, p. 6:8):**
If `R` is well-formed and prefix-preserving and every critical pair of `R` is strongly
convergent, then `PStep R` is locally confluent (`WCR`). -/
theorem thm24_wcr_of_stronglyConvergentCP {F : Type} [DecidableEq F] {R : PCTRS F}
    (hwf : R.WellFormed) (hpp : PrefixPreserving R)
    (hstr : forall cp, IsCriticalPair R cp -> StronglyConvergentCP R cp) :
    WCR (PStep R) :=
  (thm17_wcr_iff_convergentCP hwf hpp).mpr
    (fun cp hcp => lemma23_stronglyConvergent_implies_convergent (hstr cp hcp))

/-- **Theorem 24 + Newman's Lemma (p. 6:8):**
If a well-formed prefix-preserving pCTRS `R` is terminating and every critical pair is strongly
convergent, then `PStep R` is confluent and convergent. -/
theorem thm24_convergent_of_noetherian_stronglyConvergentCP {F : Type} [DecidableEq F] {R : PCTRS F}
    (hwf : R.WellFormed) (hpp : PrefixPreserving R) (hnoeth : Noetherian (PStep R))
    (hstr : forall cp, IsCriticalPair R cp -> StronglyConvergentCP R cp) :
    Convergent (PStep R) :=
  ⟨hnoeth, huet80_newman_lemma hnoeth (thm24_wcr_of_stronglyConvergentCP hwf hpp hstr)⟩

private def ex25Ar : Ex1Sym -> Nat | .f => 1 | .h => 1 | _ => 0
private def ex25F (x : Term Ex1Sym) : Term Ex1Sym := .app .f [x]
private def ex25H (x : Term Ex1Sym) : Term Ex1Sym := .app .h [x]
private def ex25A : Term Ex1Sym := .app .a []
private def ex25B : Term Ex1Sym := .app .b []
private def ex25C : Term Ex1Sym := .app .c []

private theorem ex25_ranked_unary {t s : Term Ex1Sym} {i : Nat} {p : Pos}
    (hr : IsRanked ex25Ar t) (hsub : t.subterm? (i :: p) = some s) :
    Exists fun f0 => Exists fun u =>
      t = .app f0 [u] /\ (f0 = .f \/ f0 = .h) /\ IsRanked ex25Ar u /\ i = 0 /\ u.subterm? p = some s /\
      termPath t (i :: p) = Dir.mk f0 0 :: termPath u p := by
  cases t with
  | var _ => simp [Term.subterm?] at hsub
  | app f0 args =>
    simp only [IsRanked] at hr; cases args with
    | nil => simp [Term.subterm?] at hsub
    | cons u us =>
      have hlen : (u :: us).length = ex25Ar f0 := hr.1
      have hfh : f0 = .f \/ f0 = .h := by
        cases f0 with | f => exact Or.inl rfl | h => exact Or.inr rfl | _ => simp [ex25Ar] at hlen
      have hnil : us = [] := by
        cases us with | nil => rfl | cons _ _ => rcases hfh with rfl | rfl <;> simp [ex25Ar] at hlen
      subst hnil; cases i with
      | succ _ => simp [Term.subterm?] at hsub
      | zero => exact ⟨f0, u, rfl, hfh, hr.2 u (List.mem_cons_self ..), rfl, by simpa [Term.subterm?] using hsub, rfl⟩

/-- **Example 25 (p. 6:8):**
`R = { {<h, 0>} : f(a) -> c, {<h, 0>.<f, 0>} : a -> b, {eps} : h(f(b)) -> h(c) }` is
well-formed, prefix-preserving, and locally confluent on all ranked terms, yet its critical pair
`(c, f(b), {[<h, 0>]})` is NOT strongly convergent (`c` and `f(b)` are irreducible under
`,->_R^{{<h, 0>}}`). -/
theorem example25_wcr_not_stronglyConvergent :
    let r1 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .h 0]) (ex25F ex25A) ex25C
    let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .h 0, Dir.mk .f 0]) ex25A ex25B
    let r3 : PRule Ex1Sym := PRule.mk (fun w => w = []) (ex25H (ex25F ex25B)) (ex25H ex25C)
    let R : PCTRS Ex1Sym := [r1, r2, r3]
    let cp : CriticalPair Ex1Sym := CriticalPair.mk ex25C (ex25F ex25B) (fun w => w = [Dir.mk .h 0])
    R.WellFormed /\ PrefixPreserving R /\ IsCriticalPair R cp /\
    Not (StronglyConvergentCP R cp) /\
    (forall s t1 t2 : Term Ex1Sym, IsRanked ex25Ar s -> PStep R s t1 -> PStep R s t2 -> Joinable (PStep R) t1 t2) := by
  intro r1 r2 r3 R cp
  have hwf : R.WellFormed := fun rl hrl => by
    rcases List.mem_cons.mp hrl with rfl | h1
    · exact ⟨rfl, fun _ hx => by simp [r1, ex25C, Term.vars, Term.varsList] at hx⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨rfl, fun _ hx => by simp [r2, ex25B, Term.vars, Term.varsList] at hx⟩
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨rfl, fun _ hx => by simp [r3, ex25H, ex25C, Term.vars, Term.varsList] at hx⟩
  have hpp : PrefixPreserving R := by
    have hno : forall rl, rl ∈ R -> forall x, x ∈ rl.lhs.vars -> False := fun rl hrl x hx => by
      rcases List.mem_cons.mp hrl with rfl | h1
      · simp [r1, ex25F, ex25A, Term.vars, Term.varsList] at hx
      · rcases List.mem_cons.mp h1 with rfl | h2
        · simp [r2, ex25A, Term.vars, Term.varsList] at hx
        · simp only [List.mem_singleton] at h2; subst h2
          simp [r3, ex25H, ex25F, ex25B, Term.vars, Term.varsList] at hx
    exact ⟨fun rl1 h1 _ _ _ hx => False.elim (hno rl1 h1 _ hx),
      fun rl1 h1 _ _ _ hx => False.elim (hno rl1 h1 _ hx)⟩
  have hcp : IsCriticalPair R cp := by
    rcases unifyPair_complete (s := ex25A)
        (t := (renameRuleDisjoint r2 (termVarBound r1.lhs)).lhs) (theta := idSubst) rfl with
      ⟨sigma, hunif, _hmgu⟩
    have hsig_c : ex25C.subst sigma = ex25C := by simp [ex25C, Term.subst, Term.substList]
    have hr2_rhs : (renameRuleDisjoint r2 (termVarBound r1.lhs)).rhs = ex25B := by
      simp [renameRuleDisjoint, r2, termShiftVars, ex25B, Term.subst, Term.substList]
    refine ⟨r1, r2, [0], sigma, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
      ex25A, rfl, rfl, (fun ⟨h, _⟩ => by cases h), hunif, ⟨[Dir.mk .h 0], rfl, rfl⟩,
      by simp [cp, r1, hsig_c],
      by dsimp only [cp, r1]; rw [hr2_rhs]; simp [ex25F, ex25A, ex25B, Term.replace, Term.subst, Term.substList],
      fun u => ⟨fun hu => ⟨hu, by subst hu; rfl⟩, fun ⟨hu, _⟩ => hu⟩⟩
  have hnotstr : Not (StronglyConvergentCP R cp) := by
    rintro ⟨z, hz1, hz2⟩
    have hnf_of : forall t, (forall p sg, t.subterm? p = some (r1.lhs.subst sg) -> p = [] -> False) ->
        (forall p sg, t.subterm? p = some (r2.lhs.subst sg) -> termPath t p = [Dir.mk .f 0] -> False) ->
        IsNormalForm (PStepLang R cp.lang) t := by
      intro t h1 h2 w ⟨p, rl, sg, hrl, hsub, hlang, _⟩
      have hu := hlang [Dir.mk .h 0] rfl
      have hl := termPath_length_eq hsub
      rcases List.mem_cons.mp hrl with rfl | hr1
      · simp only [r1, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hu
        exact h1 p sg hsub (List.eq_nil_of_length_eq_zero (by rw [hu] at hl; simpa using hl.symm))
      · rcases List.mem_cons.mp hr1 with rfl | hr2
        · simp only [r2, List.cons_append, List.nil_append, List.cons.injEq, true_and] at hu
          exact h2 p sg hsub hu
        · simp only [List.mem_singleton] at hr2; subst hr2; cases hu
    have hzc := (hnf_of ex25C (fun p _ hs hp => by subst hp; cases hs)
      (fun p _ hs hl => by
        cases p with | nil => cases hl | cons _ _ => simp [Term.subterm?, ex25C] at hs)).redStar_eq hz1
    have hzfb := (hnf_of (ex25F ex25B) (fun p _ hs hp => by subst hp; cases hs)
      (fun p _ hs hl => by
        cases p with
        | nil => cases hl
        | cons i p' =>
          have hp' : p' = [] := List.eq_nil_of_length_eq_zero (by
            have hln := termPath_length_eq hs; rw [hl] at hln; simpa using hln)
          subst hp'; cases i with
          | zero => cases hs | succ _ => simp [Term.subterm?, ex25F] at hs)).redStar_eq hz2
    rw [← hzc] at hzfb; cases hzfb
  have hwcr : forall s t1 t2 : Term Ex1Sym, IsRanked ex25Ar s ->
      PStep R s t1 -> PStep R s t2 -> Joinable (PStep R) t1 t2 := by
    intro s t1 t2 hrank ⟨p1, rl1, sg1, h1⟩ ⟨p2, rl2, sg2, h2⟩
    have hcases : forall {s' p rl sg}, PStepAt R p rl sg s s' ->
        (s = ex25H (ex25F ex25A) /\ s' = ex25H ex25C) \/
        (s = ex25H (ex25F ex25A) /\ s' = ex25H (ex25F ex25B)) \/
        (s = ex25H (ex25F ex25B) /\ s' = ex25H ex25C) := by
      intro s' p rl sg ⟨hrl, hsub, hlang, hrep⟩; subst hrep; have hlen := termPath_length_eq hsub
      rcases List.mem_cons.mp hrl with rfl | hrl1
      · cases p with
        | nil => cases hlang
        | cons _ p' => cases p' with
          | cons _ _ => dsimp only [r1] at hlang; rw [hlang] at hlen; simp at hlen
          | nil =>
            rcases ex25_ranked_unary hrank hsub with ⟨f0, u0, rfl, _, _, rfl, hs1, hp0⟩
            dsimp only [r1] at hlang; rw [hp0] at hlang; cases hlang
            simp [Term.subterm?] at hs1; subst hs1; exact Or.inl ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp hrl1 with rfl | hrl2
        · cases p with | nil => cases hlang | cons _ p' => cases p' with
          | nil => dsimp only [r2] at hlang; rw [hlang] at hlen; cases hlen
          | cons _ p'' => cases p'' with
            | cons _ _ => dsimp only [r2] at hlang; rw [hlang] at hlen; simp at hlen
            | nil =>
              rcases ex25_ranked_unary hrank hsub with ⟨f0, u0, rfl, _, hru, rfl, hs1, hp0⟩
              rcases ex25_ranked_unary hru hs1 with ⟨f1, u1, rfl, _, _, rfl, hs2, hp1⟩
              dsimp only [r2] at hlang; rw [hp0, hp1] at hlang; cases hlang
              simp [Term.subterm?] at hs2; subst hs2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · simp only [List.mem_singleton] at hrl2; subst hrl2
          have hp : p = [] := by
            cases p with | nil => rfl | cons _ _ => dsimp only [r3] at hlang; rw [hlang] at hlen; simp at hlen
          subst hp; cases hsub; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases hcases h1 with ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ | ⟨ht1, rfl⟩ <;>
      rcases hcases h2 with ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ | ⟨ht2, rfl⟩ <;> (try (rw [ht1] at ht2; cases ht2))
    · exact Joinable.refl _
    · exact ⟨ex25H ex25C, RedStar.refl _, RedStar.single ⟨[], r3, idSubst, by simp [R], rfl, rfl, rfl⟩⟩
    · exact ⟨ex25H ex25C, RedStar.single ⟨[], r3, idSubst, by simp [R], rfl, rfl, rfl⟩, RedStar.refl _⟩
    · exact Joinable.refl _
    · exact Joinable.refl _
  exact ⟨hwf, hpp, hcp, hnotstr, hwcr⟩

/-! ## Section 2: DFA-Backed `DPCTRS`, `computeS12`, and Repaired `Theorem 28` -/

/-- A DFA-backed prefix-constrained rewrite rule `(dfa, allQ, hAll, lhs, rhs)` (Section 4). -/
structure DPRule (F Q : Type) : Type where
  -- Deterministic complete DFA recognizing the allowed prefix language.
  dfa : DFA (Dir F) Q
  -- Complete finite state list covering `Q`.
  allQ : List Q
  -- Exhaustiveness proof for `allQ`.
  hAll : forall q, q ∈ allQ
  -- Left-hand side pattern `l`.
  lhs : Term F
  -- Right-hand side pattern `r`.
  rhs : Term F

/-- Embeds a `DPRule` into a `PRule` restricted to words over the finite alphabet `alphaList`. -/
def DPRule.toPRule {F Q : Type} (alphaList : List (Dir F)) (r : DPRule F Q) : PRule F :=
  PRule.mk (fun w => (forall d, d ∈ w -> d ∈ alphaList) /\ r.dfa.lang w) r.lhs r.rhs

/-- Translates a list of DFA-backed rules into a `PCTRS F` over alphabet `alphaList`. -/
def DPCTRS.toPCTRS {F Q : Type} (alphaList : List (Dir F)) (R : List (DPRule F Q)) : PCTRS F :=
  R.map (DPRule.toPRule alphaList)

/-- Every direction occurring along any valid path of term `t` lies in `alphaList`. -/
def DirectionsIn {F : Type} (alphaList : List (Dir F)) (t : Term F) : Prop :=
  forall p s, t.subterm? p = some s -> forall d, d ∈ termPath t p -> d ∈ alphaList

/-- Computable `S_{1,2}` set of states in `A2` reachable in parallel with accepting states of `A1`
over `alphaList*` (Theorem 28, p. 6:10). -/
def computeS12 {F Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (A1 : DFA (Dir F) Q1) (A2 : DFA (Dir F) Q2)
    (allQ1 : List Q1) (allQ2 : List Q2) (alphaList : List (Dir F)) : List Q2 :=
  ((A1.inter A2).reachableStates (prodStateList allQ1 allQ2) alphaList).filterMap
    (fun pq => if A1.accept pq.1 then some pq.2 else none)

/-- Soundness and completeness of `computeS12` with respect to `A1` and `A2` (Theorem 28, p. 6:10). -/
theorem mem_computeS12_iff {F Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (A1 : DFA (Dir F) Q1) (A2 : DFA (Dir F) Q2)
    (allQ1 : List Q1) (allQ2 : List Q2) (alphaList : List (Dir F))
    (h1 : forall q1, q1 ∈ allQ1) (h2 : forall q2, q2 ∈ allQ2) (q2 : Q2) :
    q2 ∈ computeS12 A1 A2 allQ1 allQ2 alphaList <->
      Exists fun u : List (Dir F) =>
        (forall d, d ∈ u -> d ∈ alphaList) /\ A1.lang u /\ A2.run A2.init u = q2 := by
  simp only [computeS12, List.mem_filterMap]; constructor
  · rintro ⟨⟨q1, q2'⟩, hreach, hif⟩
    by_cases hacc : A1.accept q1 = true
    · rw [ite_of_true hacc, Option.some.injEq] at hif; cases hif
      rcases (A1.inter A2).mem_reachableStates_sound (prodStateList allQ1 allQ2) alphaList hreach with
        ⟨u, hu, hrun⟩
      rw [DFA.run_inter] at hrun
      have hrun1 : A1.run A1.init u = q1 := (Prod.ext_iff.mp hrun).1
      have hrun2 : A2.run A2.init u = q2' := (Prod.ext_iff.mp hrun).2
      exact ⟨u, hu, by simp only [DFA.lang, DFA.langFrom, hrun1]; exact hacc, hrun2⟩
    · rw [ite_of_false hacc] at hif; cases hif
  · rintro ⟨u, hu, hlang1, hrun2⟩
    have hreach := (A1.inter A2).mem_reachableStates_complete (prodStateList allQ1 allQ2) alphaList
      (mem_prodStateList_of_covers h1 h2) hu
    change (A1.inter A2).run (A1.init, A2.init) u ∈
      (A1.inter A2).reachableStates (prodStateList allQ1 allQ2) alphaList at hreach
    rw [DFA.run_inter, hrun2] at hreach
    refine ⟨(A1.run A1.init u, q2), hreach, ?_⟩
    have hacc : A1.accept (A1.run A1.init u) = true := hlang1
    rw [ite_of_true hacc]

/-- Computable two-clause **Definition 8 / Theorem 28** check for a pair of DFA rules `(rl1, rl2)`:
1. Left-homogeneity over `l1` variable positions `p, p'`,
2. RHS preservation from `l1` position `p` to `r1` position `p''`. -/
def checkPairPrefixPreservingB {F Q1 Q2 : Type} [DecidableEq Q1] [DecidableEq Q2]
    (rl1 : DPRule F Q1) (rl2 : DPRule F Q2) (alphaList : List (Dir F)) : Bool :=
  let s12 := computeS12 rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList
  let leftClause := rl1.lhs.vars.all fun x =>
    (termVarPositions rl1.lhs x).all fun p =>
      (termVarPositions rl1.lhs x).all fun p' =>
        s12.all fun q =>
          DFA.isEqB ((rl2.dfa.withInit q).leftQuot (termPath rl1.lhs p))
            ((rl2.dfa.withInit q).leftQuot (termPath rl1.lhs p')) rl2.allQ rl2.allQ alphaList
  let rhsClause := rl1.lhs.vars.all fun x =>
    (termVarPositions rl1.lhs x).all fun p =>
      (termVarPositions rl1.rhs x).all fun p'' =>
        s12.all fun q =>
          DFA.isSubsetB ((rl2.dfa.withInit q).leftQuot (termPath rl1.lhs p))
            ((rl2.dfa.withInit q).leftQuot (termPath rl1.rhs p'')) rl2.allQ rl2.allQ alphaList
  leftClause && rhsClause

/-- Computable system-wide **Theorem 28** decision procedure for `PrefixPreserving`. -/
def checkPrefixPreservingB {F Q : Type} [DecidableEq Q]
    (R : List (DPRule F Q)) (alphaList : List (Dir F)) : Bool :=
  R.all fun rl1 => R.all fun rl2 => checkPairPrefixPreservingB rl1 rl2 alphaList

/-- Literal single-nested `Theorem 28` check (quantifying `p''` outside the conjunction),
retained solely to witness the non-left-linear erasing bug. -/
def checkPrefixPreservingLiteralB {F Q : Type} [DecidableEq Q]
    (R : List (DPRule F Q)) (alphaList : List (Dir F)) : Bool :=
  R.all fun rl1 => R.all fun rl2 =>
    let s12 := computeS12 rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList
    rl1.lhs.vars.all fun x =>
      (termVarPositions rl1.lhs x).all fun p =>
        (termVarPositions rl1.lhs x).all fun p' =>
          (termVarPositions rl1.rhs x).all fun p'' =>
            s12.all fun q =>
              DFA.isEqB ((rl2.dfa.withInit q).leftQuot (termPath rl1.lhs p))
                ((rl2.dfa.withInit q).leftQuot (termPath rl1.lhs p')) rl2.allQ rl2.allQ alphaList &&
              DFA.isSubsetB ((rl2.dfa.withInit q).leftQuot (termPath rl1.lhs p))
                ((rl2.dfa.withInit q).leftQuot (termPath rl1.rhs p'')) rl2.allQ rl2.allQ alphaList

private theorem leftQuot_withInit_lang_iff {F Q : Type} (A : DFA (Dir F) Q)
    (u path w : List (Dir F)) :
    ((A.withInit (A.run A.init u)).leftQuot path).lang w <-> A.lang (u ++ path ++ w) := by
  rw [lemma27_leftQuot, leftQuotLang, DFA.lang_withInit]
  simp only [DFA.langFrom, DFA.lang, DFA.run_append, List.append_assoc]

private theorem all_alpha_append3 {alpha : Type} {alphaList u m w : List alpha}
    (hu : forall d, d ∈ u -> d ∈ alphaList) (hm : forall d, d ∈ m -> d ∈ alphaList)
    (hw : forall d, d ∈ w -> d ∈ alphaList) : forall d, d ∈ u ++ m ++ w -> d ∈ alphaList := by
  intro d hd
  rcases List.mem_append.mp hd with hum | hdw
  · rcases List.mem_append.mp hum with hdu | hdm
    · exact hu d hdu
    · exact hm d hdm
  · exact hw d hdw

private theorem all_alpha_split3 {alpha : Type} {alphaList u m w : List alpha}
    (h : forall d, d ∈ u ++ m ++ w -> d ∈ alphaList) :
    (forall d, d ∈ u -> d ∈ alphaList) /\ (forall d, d ∈ w -> d ∈ alphaList) :=
  ⟨fun d hd => h d (List.mem_append_left _ (List.mem_append_left _ hd)),
   fun d hd => h d (List.mem_append_right _ hd)⟩

/-- **Repaired Theorem 28 (Automata Decidability of `PrefixPreserving`, p. 6:10–6:11):**
Given direction coverage over `alphaList`, a DFA-backed system `R` is `PrefixPreserving` iff
`checkPrefixPreservingB R alphaList = true`. -/
theorem thm28_prefixPreserving_iff_dfa {F Q : Type} [DecidableEq Q]
    (R : List (DPRule F Q)) (alphaList : List (Dir F))
    (hdir : forall rl, rl ∈ R -> DirectionsIn alphaList rl.lhs /\ DirectionsIn alphaList rl.rhs) :
    PrefixPreserving (DPCTRS.toPCTRS alphaList R) <-> checkPrefixPreservingB R alphaList = true := by
  simp only [PrefixPreserving, checkPrefixPreservingB, checkPairPrefixPreservingB, DPCTRS.toPCTRS,
    List.all_eq_true, Bool.and_eq_true, List.mem_map]
  constructor
  · rintro ⟨hpp1, hpp2⟩
    refine fun rl1 h1 rl2 h2 => ⟨?_, ?_⟩
    · intro x hx p hp p' hp' q hq
      rw [mem_termVarPositions_iff] at hp hp'
      rcases (mem_computeS12_iff rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList rl1.hAll rl2.hAll q).mp hq with
        ⟨u, hu_a, hu_l, rfl⟩
      rw [dfa_isEqB_eq_true_iff _ _ _ _ alphaList rl2.hAll rl2.hAll]
      intro w hw
      rw [leftQuot_withInit_lang_iff, leftQuot_withInit_lang_iff]
      have hpa := (hdir rl1 h1).1 p (.var x) hp
      have hp'a := (hdir rl1 h1).1 p' (.var x) hp'
      constructor
      · intro hl
        have hres := hpp1 (rl1.toPRule alphaList) ⟨rl1, h1, rfl⟩ (rl2.toPRule alphaList) ⟨rl2, h2, rfl⟩
          x hx p p' hp hp' u w ⟨hu_a, hu_l⟩ ⟨all_alpha_append3 hu_a hpa hw, hl⟩
        exact hres.2
      · intro hl
        have hres := hpp1 (rl1.toPRule alphaList) ⟨rl1, h1, rfl⟩ (rl2.toPRule alphaList) ⟨rl2, h2, rfl⟩
          x hx p' p hp' hp u w ⟨hu_a, hu_l⟩ ⟨all_alpha_append3 hu_a hp'a hw, hl⟩
        exact hres.2
    · intro x hx p hp p'' hp'' q hq
      rw [mem_termVarPositions_iff] at hp hp''
      rcases (mem_computeS12_iff rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList rl1.hAll rl2.hAll q).mp hq with
        ⟨u, hu_a, hu_l, rfl⟩
      rw [dfa_isSubsetB_eq_true_iff _ _ _ _ alphaList rl2.hAll rl2.hAll]
      intro w hw hl
      rw [leftQuot_withInit_lang_iff] at hl ⊢
      have hpa := (hdir rl1 h1).1 p (.var x) hp
      have hres := hpp2 (rl1.toPRule alphaList) ⟨rl1, h1, rfl⟩ (rl2.toPRule alphaList) ⟨rl2, h2, rfl⟩
        x hx p p'' hp hp'' u w ⟨hu_a, hu_l⟩ ⟨all_alpha_append3 hu_a hpa hw, hl⟩
      exact hres.2
  · intro hcheck; refine ⟨?_, ?_⟩
    · rintro _ ⟨rl1, h1, rfl⟩ _ ⟨rl2, h2, rfl⟩ x hx p p' hp hp' u w ⟨hu_a, hu_l⟩ ⟨h2a, h2l⟩
      have hq : rl2.dfa.run rl2.dfa.init u ∈ computeS12 rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList :=
        (mem_computeS12_iff rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList rl1.hAll rl2.hAll _).mpr
          ⟨u, hu_a, hu_l, rfl⟩
      have heqB := (hcheck rl1 h1 rl2 h2).1 x hx p ((mem_termVarPositions_iff ..).mpr hp)
        p' ((mem_termVarPositions_iff ..).mpr hp') _ hq
      rw [dfa_isEqB_eq_true_iff _ _ _ _ alphaList rl2.hAll rl2.hAll] at heqB
      rcases all_alpha_split3 h2a with ⟨_, hw_a⟩
      have hp'a := (hdir rl1 h1).1 p' (.var x) hp'
      have hmem := (heqB w hw_a).mp ((leftQuot_withInit_lang_iff rl2.dfa u _ w).mpr h2l)
      exact ⟨all_alpha_append3 hu_a hp'a hw_a, (leftQuot_withInit_lang_iff rl2.dfa u _ w).mp hmem⟩
    · rintro _ ⟨rl1, h1, rfl⟩ _ ⟨rl2, h2, rfl⟩ x hx p p'' hp hp'' u w ⟨hu_a, hu_l⟩ ⟨h2a, h2l⟩
      have hq : rl2.dfa.run rl2.dfa.init u ∈ computeS12 rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList :=
        (mem_computeS12_iff rl1.dfa rl2.dfa rl1.allQ rl2.allQ alphaList rl1.hAll rl2.hAll _).mpr
          ⟨u, hu_a, hu_l, rfl⟩
      have hsubB := (hcheck rl1 h1 rl2 h2).2 x hx p ((mem_termVarPositions_iff ..).mpr hp)
        p'' ((mem_termVarPositions_iff ..).mpr hp'') _ hq
      rw [dfa_isSubsetB_eq_true_iff _ _ _ _ alphaList rl2.hAll rl2.hAll] at hsubB
      rcases all_alpha_split3 h2a with ⟨_, hw_a⟩
      have hp''a := (hdir rl1 h1).2 p'' (.var x) hp''
      have hmem := hsubB w hw_a ((leftQuot_withInit_lang_iff rl2.dfa u _ w).mpr h2l)
      exact ⟨all_alpha_append3 hu_a hp''a hw_a, (leftQuot_withInit_lang_iff rl2.dfa u _ w).mp hmem⟩

private theorem directionsIn_of_decide {F : Type} [DecidableEq F] (alphaList : List (Dir F)) (t : Term F)
    (h : ((termPositions t).all fun p => (termPath t p).all (fun d => decide (d ∈ alphaList))) = true) :
    DirectionsIn alphaList t := by
  intro p s hs d hd
  have hp := (List.all_eq_true.mp h) p ((mem_termPositions_iff t p).mpr ⟨s, hs⟩)
  exact of_decide_eq_true ((List.all_eq_true.mp hp) d hd)

private def dfaF0 : DFA (Dir Ex1Sym) (Fin 3) :=
  ⟨0, fun q => q == 1, fun q d => if q == 0 && d == Dir.mk .f 0 then 1 else 2⟩

private def dfaEps3 : DFA (Dir Ex1Sym) (Fin 3) :=
  ⟨0, fun q => q == 0, fun _ _ => 1⟩

/-- **DFA Counterexample Exposing Literal `Theorem 28` Bug (`[AR18-E1/E2]`):**
For `R = { {eps} : f(x, x) -> c, {<f, 0>} : a -> b }`, `checkPrefixPreservingLiteralB` returns
`true` vacuously because `Pos(c, x) = empty`, whereas repaired `checkPrefixPreservingB` returns
`false` and `DPCTRS.toPCTRS alphaList R` fails `PrefixPreserving`. -/
theorem thm28_literal_erasing_counterexample :
    let alphaList : List (Dir Ex1Sym) := [Dir.mk .f 0, Dir.mk .f 1]
    let allQ3 : List (Fin 3) := [0, 1, 2]
    let hAll3 : forall q : Fin 3, q ∈ allQ3 := fun q => by
      rcases q with ⟨val, _⟩; match val with
      | 0 => simp [allQ3] | 1 => simp [allQ3] | 2 => simp [allQ3]
    let d1 : DPRule Ex1Sym (Fin 3) := ⟨dfaEps3, allQ3, hAll3, .app .f [.var 0, .var 0], ex25C⟩
    let d2 : DPRule Ex1Sym (Fin 3) := ⟨dfaF0, allQ3, hAll3, ex25A, ex25B⟩
    let R : List (DPRule Ex1Sym (Fin 3)) := [d1, d2]
    checkPrefixPreservingLiteralB R alphaList = true /\
    checkPrefixPreservingB R alphaList = false /\
    Not (PrefixPreserving (DPCTRS.toPCTRS alphaList R)) := by
  intro alphaList allQ3 hAll3 d1 d2 R
  have hlit : checkPrefixPreservingLiteralB R alphaList = true := by decide
  have hrep : checkPrefixPreservingB R alphaList = false := by decide
  have hdir : forall rl, rl ∈ R -> DirectionsIn alphaList rl.lhs /\ DirectionsIn alphaList rl.rhs := by
    intro rl hrl; rcases List.mem_cons.mp hrl with rfl | hrl'
    · exact ⟨directionsIn_of_decide alphaList _ (by decide), directionsIn_of_decide alphaList _ (by decide)⟩
    · simp only [List.mem_singleton] at hrl'; subst hrl'
      exact ⟨directionsIn_of_decide alphaList _ (by decide), directionsIn_of_decide alphaList _ (by decide)⟩
  refine ⟨hlit, hrep, fun hpp => ?_⟩
  rw [(thm28_prefixPreserving_iff_dfa R alphaList hdir).mp hpp] at hrep; cases hrep

/-! ## Section 3: Examples 30–31 and Extended Knuth–Bendix Completion (`Lemmas 32–33`, `Cor 34`) -/

/-- Function symbols for **Example 30** (p. 6:12): `f, g, a, b, c, d`. -/
inductive Ex30Sym : Type where
  | f : Ex30Sym | g : Ex30Sym | a : Ex30Sym | b : Ex30Sym | c : Ex30Sym | d : Ex30Sym
  deriving DecidableEq, Repr

private def ex30Meas'' : Term Ex30Sym -> Nat
  | .app .g [_, .app .c []] => 2
  | .app .f (.app .a [] :: _) => 1
  | _ => 0

private def ex30F (x : Term Ex30Sym) : Term Ex30Sym := .app .f [x]
private def ex30G (x y : Term Ex30Sym) : Term Ex30Sym := .app .g [x, y]
private def ex30A : Term Ex30Sym := .app .a []
private def ex30B : Term Ex30Sym := .app .b []
private def ex30C : Term Ex30Sym := .app .c []
private def ex30D : Term Ex30Sym := .app .d []

/-- **Example 30 (p. 6:12):**
Extending `{ {eps} : f(x) -> g(x, c), {<f, 0>} : a -> b }` by adding `<g, 0>` repairs
`PrefixPreserving` yet breaks `=R` (`g(a, d) =_{R'} g(b, d)` while `g(a, d) !=_R g(b, d)`),
whereas reversing the first rule to `{eps} : g(x, c) -> f(x)` produces a prefix-preserving,
terminating, confluent pCTRS `R''` preserving `=R` identically. -/
theorem example30_extending_lang_breaks_conv_reversing_preserves :
    let r1 : PRule Ex30Sym := PRule.mk (fun w => w = []) (ex30F (.var 0)) (ex30G (.var 0) ex30C)
    let r2 : PRule Ex30Sym := PRule.mk (fun w => w = [Dir.mk .f 0]) ex30A ex30B
    let r2' : PRule Ex30Sym :=
      PRule.mk (fun w => w = [Dir.mk .f 0] \/ w = [Dir.mk .g 0]) ex30A ex30B
    let r1'' : PRule Ex30Sym := PRule.mk (fun w => w = []) (ex30G (.var 0) ex30C) (ex30F (.var 0))
    let R : PCTRS Ex30Sym := [r1, r2]
    let R' : PCTRS Ex30Sym := [r1, r2']
    let R'' : PCTRS Ex30Sym := [r1'', r2]
    Not (PrefixPreserving R) /\ PrefixPreserving R' /\
    Conv (PStep R') (ex30G ex30A ex30D) (ex30G ex30B ex30D) /\
    Not (Conv (PStep R) (ex30G ex30A ex30D) (ex30G ex30B ex30D)) /\
    PrefixPreserving R'' /\ Noetherian (PStep R'') /\ Convergent (PStep R'') /\
    (forall s t, Conv (PStep R'') s t <-> Conv (PStep R) s t) := by
  intro r1 r2 r2' r1'' R R' R''
  have hnotpp : Not (PrefixPreserving R) := fun hpp => by
    have h := hpp.2 r1 (List.mem_cons_self ..) r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      0 (List.mem_cons_self ..) [0] [0] rfl rfl [] [] rfl rfl
    cases h
  have only0_f : forall {p v}, (ex30F (.var 0)).subterm? p = some (.var v) -> p = [0] := fun {p _} hp => by
    cases p with | nil => cases hp | cons i p' => cases i with
      | zero => cases p' with | nil => rfl | cons _ _ => simp [ex30F, Term.subterm?] at hp
      | succ _ => simp [ex30F, Term.subterm?] at hp
  have only0_g : forall {p v}, (ex30G (.var 0) ex30C).subterm? p = some (.var v) -> p = [0] := fun {p _} hp => by
    cases p with | nil => cases hp | cons i p' => cases i with
      | zero => cases p' with | nil => rfl | cons _ _ => simp [ex30G, Term.subterm?] at hp
      | succ j => cases j with
        | zero => cases p' with | nil => cases hp | cons _ _ => simp [ex30G, ex30C, Term.subterm?] at hp
        | succ _ => simp [ex30G, Term.subterm?] at hp
  have hpp' : PrefixPreserving R' := by
    refine ⟨?_, ?_⟩
    · intro rl1 h1 _ _ _ _ p p' hp hp' _ _ _ h2u
      rcases List.mem_cons.mp h1 with rfl | h1'
      · have hp0 := only0_f hp; have hp'0 := only0_f hp'; subst hp0; subst hp'0; exact h2u
      · simp only [List.mem_singleton] at h1'; subst h1'
        cases p with | nil => cases hp | cons _ _ => simp [r2', ex30A, Term.subterm?] at hp
    · intro rl1 h1 rl2 h2 _ _ p p'' hp hp'' _ _ hu h2u
      rcases List.mem_cons.mp h1 with rfl | h1'
      · have hp0 := only0_f hp; have hp''0 := only0_g hp''; subst hp0; subst hp''0; dsimp only [r1] at hu; subst hu
        rcases List.mem_cons.mp h2 with rfl | h2'
        · simp [r1, ex30F, termPath] at h2u
        · simp only [List.mem_singleton] at h2'; subst h2'
          simp only [List.nil_append, r2', r1, ex30F, ex30G, termPath] at h2u ⊢
          rcases h2u with h | h <;> cases h; exact Or.inr rfl
      · simp only [List.mem_singleton] at h1'; subst h1'
        cases p with | nil => cases hp | cons _ _ => simp [r2', ex30A, Term.subterm?] at hp
  have hconvR' : Conv (PStep R') (ex30G ex30A ex30D) (ex30G ex30B ex30D) :=
    Conv.of_red ⟨[0], r2', idSubst, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, Or.inr rfl, rfl⟩
  have hnconvR : Not (Conv (PStep R) (ex30G ex30A ex30D) (ex30G ex30B ex30D)) := by
    have hstep_inv : forall u v, PStep R u v -> (u = ex30G ex30A ex30D <-> v = ex30G ex30A ex30D) := by
      rintro u v ⟨p, rl, sg, hrl, hsub, hlang, rfl⟩
      rcases List.mem_cons.mp hrl with rfl | h1
      · have hp : p = [] := List.eq_nil_of_length_eq_zero (by
          have hl := termPath_length_eq hsub; have he : termPath u p = [] := hlang; rw [he] at hl; simpa using hl.symm)
        subst hp; cases hsub; refine ⟨(fun h => by cases h), fun h => ?_⟩
        simp [r1, ex30G, ex30C, ex30D, Term.replace, Term.subst, Term.substList] at h
      · simp only [List.mem_singleton] at h1; subst h1; cases p with | nil => cases hlang | cons i _ =>
        refine ⟨fun hu => ?_, fun hv => ?_⟩
        · subst hu; dsimp only [r2, ex30G, termPath] at hlang
          cases hi : ([ex30A, ex30D] : List (Term Ex30Sym))[i]? <;> simp [hi] at hlang
        · cases u with | var _ => simp [Term.replace, ex30G] at hv | app fu us =>
          have hfu : fu = .g := by
            dsimp only [ex30G] at hv; cases hiu : us[i]? <;> simp [Term.replace, hiu] at hv <;> exact hv.1
          subst hfu; simp only [termPath] at hlang; cases hiu : us[i]? <;> simp [r2, hiu] at hlang
    have hconv_inv : forall u v, Conv (PStep R) u v -> (u = ex30G ex30A ex30D <-> v = ex30G ex30A ex30D) :=
      fun u v hc => by induction hc with | refl => exact Iff.rfl | tail _ hs ih =>
        rw [ih]; exact hs.elim (hstep_inv _ _) (fun h => (hstep_inv _ _ h).symm)
    intro hc; cases (hconv_inv _ _ hc).mp rfl
  have hpp'' : PrefixPreserving R'' := by
    refine ⟨?_, ?_⟩
    · intro rl1 h1 _ _ _ _ p p' hp hp' _ _ _ h2u
      rcases List.mem_cons.mp h1 with rfl | h1'
      · have hp0 := only0_g hp; have hp'0 := only0_g hp'; subst hp0; subst hp'0; exact h2u
      · simp only [List.mem_singleton] at h1'; subst h1'
        cases p with | nil => cases hp | cons _ _ => simp [r2, ex30A, Term.subterm?] at hp
    · intro rl1 h1 rl2 h2 _ _ p p'' hp hp'' _ _ hu h2u
      rcases List.mem_cons.mp h1 with rfl | h1'
      · have hp0 := only0_g hp; have hp''0 := only0_f hp''; subst hp0; subst hp''0; dsimp only [r1''] at hu; subst hu
        rcases List.mem_cons.mp h2 with rfl | h2'
        · simp [r1'', ex30G, termPath] at h2u
        · simp only [List.mem_singleton] at h2'; subst h2'
          simp only [List.nil_append, r2, r1'', ex30G, termPath] at h2u; cases h2u
      · simp only [List.mem_singleton] at h1'; subst h1'
        cases p with | nil => cases hp | cons _ _ => simp [r2, ex30A, Term.subterm?] at hp
  have hwf'' : R''.WellFormed := fun rl hrl => by
    rcases List.mem_cons.mp hrl with rfl | h1
    · exact ⟨rfl, fun x hx => by simpa [r1'', ex30F, ex30G, ex30C, Term.vars, Term.varsList] using hx⟩
    · simp only [List.mem_singleton] at h1; subst h1
      exact ⟨rfl, fun _ hx => by simp [r2, ex30B, Term.vars, Term.varsList] at hx⟩
  have hnoeth'' : Noetherian (PStep R'') := by
    apply noetherian_of_measure ex30Meas''
    intro s t ⟨p, rl, sg, hrl, hsub, hlang, hrep⟩; subst hrep
    rcases List.mem_cons.mp hrl with rfl | h1
    · have hp : p = [] := List.eq_nil_of_length_eq_zero (by
        have hl := termPath_length_eq hsub; have he : termPath s p = [] := hlang; rw [he] at hl; simpa using hl.symm)
      subst hp; cases hsub; dsimp only [r1'', ex30G, ex30F, ex30C]
      simp only [Term.replace, Term.subst, Term.substList, ex30Meas'']
      cases sg 0 with | var _ => simp | app fs as => cases fs <;> (try cases as) <;> simp
    · simp only [List.mem_singleton] at h1; subst h1
      cases p with | nil => cases hlang | cons i p' =>
        have hp' : p' = [] := List.eq_nil_of_length_eq_zero (by
          have hln := termPath_length_eq hsub; rw [hlang] at hln; simpa using hln)
        subst hp'; cases s with | var _ => simp [Term.subterm?] at hsub | app sf args =>
          simp only [r2, termPath] at hlang
          cases i with
          | zero => cases args with | nil => simp at hlang | cons _ _ =>
            simp only [List.getElem?_cons_zero, List.cons.injEq] at hlang
            have hsf := (Dir.mk.inj hlang.1).1; subst hsf
            simp only [Term.subterm?, List.getElem?_cons_zero, r2, ex30A, Term.subst, Term.substList] at hsub
            cases hsub; simp [Term.replace, r2, ex30B, Term.subst, Term.substList, ex30Meas'']
          | succ j => cases hi : args[j + 1]? <;> simp [hi] at hlang
  have hnocp'' : forall cp, Not (IsCriticalPair R'' cp) := by
    rintro cp ⟨rl1, rl2, v, sigma, hrl1, hrl2, l1v, hv, hnv, hnt, hsig, _⟩
    have hun := unifyPair_sound hsig
    have hv_nil : v = [] := by
      rcases List.mem_cons.mp hrl1 with rfl | h1
      · cases v with | nil => rfl | cons i v' => cases i with
        | zero => cases v' with | nil => cases hv; cases hnv | cons _ _ => simp [r1'', ex30G, Term.subterm?] at hv
        | succ j => cases j with
          | zero => cases v' with
            | nil => dsimp only [r1'', ex30G, ex30C] at hv; cases hv
                     exact (List.mem_cons.mp hrl2).elim (fun h0 => by subst h0; cases hun)
                       (fun h2 => by simp only [List.mem_singleton] at h2; subst h2; cases hun)
            | cons _ _ => simp [r1'', ex30G, ex30C, Term.subterm?] at hv
          | succ _ => simp [r1'', ex30G, Term.subterm?] at hv
      · simp only [List.mem_singleton] at h1; subst h1
        cases v with | nil => rfl | cons _ _ => simp [r2, ex30A, Term.subterm?] at hv
    subst hv_nil; cases hv
    rcases List.mem_cons.mp hrl1 with rfl | h1 <;> (try (simp only [List.mem_singleton] at h1; subst h1)) <;>
      rcases List.mem_cons.mp hrl2 with rfl | h2 <;> (try (simp only [List.mem_singleton] at h2; subst h2))
    · exact hnt ⟨rfl, rfl, rfl⟩
    · cases hun
    · cases hun
    · exact hnt ⟨rfl, rfl, rfl⟩
  have hconv'' : Convergent (PStep R'') := ⟨hnoeth'', huet80_newman_lemma hnoeth''
    ((thm17_wcr_iff_convergentCP hwf'' hpp'').mpr fun cp hcp => False.elim (hnocp'' cp hcp))⟩
  have hsymm_eq : forall s t, RedSymm (PStep R'') s t <-> RedSymm (PStep R) s t := by
    have h12 : forall a b, PStep R'' a b -> RedSymm (PStep R) a b := by
      rintro a b ⟨p, rl, sg, hrl, hsub, hlang, rfl⟩
      rcases List.mem_cons.mp hrl with rfl | hr2
      · exact Or.inr ⟨p, r1, sg, List.mem_cons_self .., Term.subterm?_replace_same _ hsub,
          by rw [termPath_replace_self _ hsub]; exact hlang,
          by rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub]⟩
      · simp only [List.mem_singleton] at hr2; subst hr2
        exact Or.inl ⟨p, r2, sg, List.mem_cons_of_mem _ (List.mem_cons_self ..), hsub, hlang, rfl⟩
    have h21 : forall a b, PStep R a b -> RedSymm (PStep R'') a b := by
      rintro a b ⟨p, rl, sg, hrl, hsub, hlang, rfl⟩
      rcases List.mem_cons.mp hrl with rfl | hr2
      · exact Or.inr ⟨p, r1'', sg, List.mem_cons_self .., Term.subterm?_replace_same _ hsub,
          by rw [termPath_replace_self _ hsub]; exact hlang,
          by rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub]⟩
      · simp only [List.mem_singleton] at hr2; subst hr2
        exact Or.inl ⟨p, r2, sg, List.mem_cons_of_mem _ (List.mem_cons_self ..), hsub, hlang, rfl⟩
    exact fun s t => ⟨fun h => h.elim (h12 s t) (fun h' => (h12 t s h').symm),
      fun h => h.elim (h21 s t) (fun h' => (h21 t s h').symm)⟩
  have hconv_eq : forall s t, Conv (PStep R'') s t <-> Conv (PStep R) s t := fun s t =>
    ⟨RedStar.mono (fun a b h => (hsymm_eq a b).mp h), RedStar.mono (fun a b h => (hsymm_eq a b).mpr h)⟩
  exact ⟨hnotpp, hpp', hconvR', hnconvR, hpp'', hnoeth'', hconv'', hconv_eq⟩

/-- Function symbols for **Example 31** (p. 6:12): `i, j, f, g, h`. -/
inductive Ex31Sym : Type where
  | i : Ex31Sym | j : Ex31Sym | f : Ex31Sym | g : Ex31Sym | h : Ex31Sym
  deriving DecidableEq, Repr

/-- **Example 31 (p. 6:12):**
Splitting `{ {<i, 0>, <j, 0>} : f(x) -> g(x), {<i, 0>} : g(x) -> h(x) }` by context yields
`{ {<i, 0>} : f(x) -> h(x), {<j, 0>} : f(x) -> g(x), {<i, 0>} : g(x) -> h(x) }` with identical
conversion closure `=_{R'} <-> =_{R''}`. -/
theorem example31_interreduction_context_split :
    let dI := Dir.mk Ex31Sym.i 0; let dJ := Dir.mk Ex31Sym.j 0
    let fX := Term.app Ex31Sym.f [.var 0]; let gX := Term.app Ex31Sym.g [.var 0]
    let hX := Term.app Ex31Sym.h [.var 0]
    let r1' : PRule Ex31Sym := PRule.mk (fun w => w = [dI] \/ w = [dJ]) fX gX
    let r2' : PRule Ex31Sym := PRule.mk (fun w => w = [dI]) gX hX
    let r1'' : PRule Ex31Sym := PRule.mk (fun w => w = [dI]) fX hX
    let r2'' : PRule Ex31Sym := PRule.mk (fun w => w = [dJ]) fX gX
    forall s t, Conv (PStep [r1', r2']) s t <-> Conv (PStep [r1'', r2'', r2']) s t := by
  intro dI dJ fX gX hX r1' r2' r1'' r2''
  have h12 : forall s t, PStep [r1', r2'] s t -> Conv (PStep [r1'', r2'', r2']) s t := by
    rintro s t ⟨p, rl, sg, hrl, hsub, hlang, rfl⟩
    rcases List.mem_cons.mp hrl with rfl | hrl'
    · rcases hlang with hi | hj
      · have hs1 : PStep [r1'', r2'', r2'] s (s.replace p (hX.subst sg)) :=
          ⟨p, r1'', sg, List.mem_cons_self .., hsub, hi, rfl⟩
        have hs2 : PStep [r1'', r2'', r2'] (s.replace p (gX.subst sg)) (s.replace p (hX.subst sg)) :=
          ⟨p, r2', sg, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
            Term.subterm?_replace_same _ hsub, by rw [termPath_replace_self _ hsub]; exact hi,
            (Term.replace_replace_same _ _ hsub).symm⟩
        exact Conv.trans (Conv.of_red hs1) (Conv.of_red_symm hs2)
      · exact Conv.of_red ⟨p, r2'', sg, List.mem_cons_of_mem _ (List.mem_cons_self ..), hsub, hj, rfl⟩
    · simp only [List.mem_singleton] at hrl'; subst hrl'
      exact Conv.of_red ⟨p, r2', sg, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        hsub, hlang, rfl⟩
  have h21 : forall s t, PStep [r1'', r2'', r2'] s t -> Conv (PStep [r1', r2']) s t := by
    rintro s t ⟨p, rl, sg, hrl, hsub, hlang, rfl⟩
    rcases List.mem_cons.mp hrl with rfl | h1
    · have hs1 : PStep [r1', r2'] s (s.replace p (gX.subst sg)) :=
        ⟨p, r1', sg, List.mem_cons_self .., hsub, Or.inl hlang, rfl⟩
      have hs2 : PStep [r1', r2'] (s.replace p (gX.subst sg)) (s.replace p (hX.subst sg)) :=
        ⟨p, r2', sg, List.mem_cons_of_mem _ (List.mem_cons_self ..),
          Term.subterm?_replace_same _ hsub, by rw [termPath_replace_self _ hsub]; exact hlang,
          (Term.replace_replace_same _ _ hsub).symm⟩
      exact Conv.trans (Conv.of_red hs1) (Conv.of_red hs2)
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Conv.of_red ⟨p, r1', sg, List.mem_cons_self .., hsub, Or.inr hlang, rfl⟩
      · simp only [List.mem_singleton] at h2; subst h2
        exact Conv.of_red ⟨p, r2', sg, List.mem_cons_of_mem _ (List.mem_cons_self ..), hsub, hlang, rfl⟩
  have lift : forall {A B : ARS (Term Ex31Sym)},
      (forall s t, A s t -> Conv B s t) -> forall s t, Conv A s t -> Conv B s t := fun hstep s t hc => by
    induction hc with | refl => exact Conv.refl _ | tail _ hs ih =>
      exact hs.elim (fun hf => ih.trans (hstep _ _ hf)) (fun hb => ih.trans (Conv.symm (hstep _ _ hb)))
  exact fun s t => ⟨lift h12 s t, lift h21 s t⟩

/-! ## Section 4: Extended Knuth–Bendix Completion (`Orient`–`Delete`, `Lemmas 32–33`, `Cor 34`) -/

/-- A prefix-constrained equation `L : p = q` (Section 5, p. 6:12). -/
structure PEq (F : Type) : Type where
  -- Prefix constraint language `L subset Dir(F)*`.
  lang : List (Dir F) -> Prop
  -- Left-hand term `p`.
  lhs : Term F
  -- Right-hand term `q`.
  rhs : Term F

/-- One-step symmetric replacement at position `pos` using equation `eq in P`. -/
def PEqStepAt {F : Type} (P : List (PEq F)) (pos : Pos) (eq : PEq F) (sigma : Nat -> Term F)
    (s t : Term F) : Prop :=
  eq ∈ P /\ eq.lang (termPath s pos) /\
  ((s.subterm? pos = some (eq.lhs.subst sigma) /\ t = s.replace pos (eq.rhs.subst sigma)) \/
   (s.subterm? pos = some (eq.rhs.subst sigma) /\ t = s.replace pos (eq.lhs.subst sigma)))

/-- One-step combined equational/rewrite relation `=_{P cup R}^1`. -/
def PRStep {F : Type} (P : List (PEq F)) (R : PCTRS F) : ARS (Term F) :=
  fun s t => (Exists fun pos => Exists fun eq => Exists fun sigma => PEqStepAt P pos eq sigma s t) \/
             PStep R s t \/ PStep R t s

/-- Conversion closure `=_{P cup R}` under equations `P` and pCTRS rules `R` (p. 6:13). -/
abbrev PRConv {F : Type} (P : List (PEq F)) (R : PCTRS F) : ARS (Term F) :=
  RedStar (PRStep P R)

/-- `PStepLangAt` is stable under substitution instantiation. -/
theorem pStepLangAt_subst {F : Type} {R : PCTRS F} {L0 : List (Dir F) -> Prop}
    {p : Pos} {rl : PRule F} {sigma tau : Nat -> Term F} {s t : Term F}
    (h : PStepLangAt R L0 p rl sigma s t) :
    PStepLangAt R L0 p rl (compSubst tau sigma) (s.subst tau) (t.subst tau) := by
  rcases h with ⟨hrl, hsub, hlang, rfl⟩
  exact ⟨hrl, by rw [Term.subterm?_subst tau hsub, ← termSubst_compSubst],
    fun u hu => by rw [termPath_subst tau hsub]; exact hlang u hu,
    by rw [termReplace_subst_of_subterm? tau _ hsub, ← termSubst_compSubst]⟩

private theorem pEqStepAt_symm {F : Type} {P : List (PEq F)} {pos : Pos} {eq : PEq F}
    {sigma : Nat -> Term F} {s t : Term F} (h : PEqStepAt P pos eq sigma s t) :
    PEqStepAt P pos eq sigma t s := by
  rcases h with ⟨heq, hlang, ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩⟩
  · refine ⟨heq, by rw [termPath_replace_self _ hsub]; exact hlang, Or.inr
      ⟨Term.subterm?_replace_same _ hsub, by rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub]⟩⟩
  · refine ⟨heq, by rw [termPath_replace_self _ hsub]; exact hlang, Or.inl
      ⟨Term.subterm?_replace_same _ hsub, by rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub]⟩⟩

/-- `PRStep` is symmetric. -/
theorem prStep_symm {F : Type} {P : List (PEq F)} {R : PCTRS F} {s t : Term F}
    (h : PRStep P R s t) : PRStep P R t s := by
  rcases h with ⟨pos, eq, sg, he⟩ | hs | hs
  · exact Or.inl ⟨pos, eq, sg, pEqStepAt_symm he⟩
  · exact Or.inr (Or.inr hs)
  · exact Or.inr (Or.inl hs)

/-- `PRConv` is symmetric. -/
theorem prConv_symm {F : Type} {P : List (PEq F)} {R : PCTRS F} {s t : Term F}
    (h : PRConv P R s t) : PRConv P R t s := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hs ih => exact RedStar.trans (RedStar.single (prStep_symm hs)) ih

/-- Exact equivalence between `Conv (PStep R)` and `PRConv [] R`. -/
theorem conv_pStep_iff_prConv_nil {F : Type} {R : PCTRS F} {s t : Term F} :
    Conv (PStep R) s t <-> PRConv [] R s t := by
  constructor
  · exact RedStar.mono fun _ _ h => Or.inr h
  · exact RedStar.mono fun _ _ h => by
      rcases h with ⟨_, _, _, hmem, _⟩ | hs | hs
      · cases hmem
      · exact Or.inl hs
      · exact Or.inr hs

private theorem prConv_of_conv_pStep {F : Type} {P : List (PEq F)} {R : PCTRS F} {s t : Term F}
    (h : Conv (PStep R) s t) : PRConv P R s t :=
  RedStar.mono (fun _ _ hr => Or.inr hr) h

/-- Extended Knuth–Bendix completion inference step `(P, R) |- (P', R')` (Section 5, p. 6:13),
including the explicit rule well-formedness guard on `Orient` (`[P2-F3-1]`). -/
inductive CompletionStep {F : Type} [DecidableEq F] :
    List (PEq F) -> PCTRS F -> List (PEq F) -> PCTRS F -> Prop where
  | orient {P1 P2 : List (PEq F)} {e : PEq F} {R : PCTRS F} {rl : PRule F} :
      (rl = PRule.mk e.lang e.lhs e.rhs \/ rl = PRule.mk e.lang e.rhs e.lhs) ->
      rl.WellFormed -> PrefixPreserving (rl :: R) -> Noetherian (PStep (rl :: R)) ->
      CompletionStep (P1 ++ e :: P2) R (P1 ++ P2) (rl :: R)
  | deduce {P : List (PEq F)} {R : PCTRS F} {cp : CriticalPair F} :
      IsCriticalPair R cp ->
      CompletionStep P R (PEq.mk cp.lang cp.lhs cp.rhs :: P) R
  | simplifyLeft {P1 P2 : List (PEq F)} {L : List (Dir F) -> Prop} {p p' q : Term F} {R : PCTRS F} :
      PStepLang R L p p' ->
      CompletionStep (P1 ++ PEq.mk L p q :: P2) R (P1 ++ PEq.mk L p' q :: P2) R
  | simplifyRight {P1 P2 : List (PEq F)} {L : List (Dir F) -> Prop} {p q q' : Term F} {R : PCTRS F} :
      PStepLang R L q q' ->
      CompletionStep (P1 ++ PEq.mk L p q :: P2) R (P1 ++ PEq.mk L p q' :: P2) R
  | delete {P1 P2 : List (PEq F)} {L : List (Dir F) -> Prop} {p : Term F} {R : PCTRS F} :
      CompletionStep (P1 ++ PEq.mk L p p :: P2) R (P1 ++ P2) R

/-- **`[P2-F3-1]` Extra-Variable RHS Guard Witness on `Orient`:**
`Deduce` on `{ {eps} : f(a, y) -> c, {eps} : a -> b }` emits the critical pair `{eps} : c = f(b, y)`,
where orienting `c -> f(b, y)` is prefix-preserving and terminating yet violates `PRule.WellFormed`
(`y in Var(f(b, y))` while `y not in Var(c)`). -/
theorem orient_wf_guard_counterexample :
    let eps : List (Dir Ex1Sym) -> Prop := fun w => w = []
    let f0L : List (Dir Ex1Sym) -> Prop := fun w => w = [Dir.mk .f 0]
    let rl1 : PRule Ex1Sym := PRule.mk eps (.app .f [.app .a [], .var 0]) ex25C
    let rl2 : PRule Ex1Sym := PRule.mk f0L ex25A ex25B
    let R : PCTRS Ex1Sym := [rl1, rl2]
    let cp : CriticalPair Ex1Sym := CriticalPair.mk ex25C (.app .f [ex25B, .var 0]) eps
    let badRule : PRule Ex1Sym := PRule.mk eps ex25C (.app .f [ex25B, .var 0])
    IsCriticalPair R cp /\ PrefixPreserving (badRule :: R) /\
    Noetherian (PStep (badRule :: R)) /\ Not badRule.WellFormed := by
  intro eps f0L rl1 rl2 R cp badRule
  rcases unifyPair_complete (s := ex25A)
      (t := (renameRuleDisjoint rl2 (termVarBound rl1.lhs)).lhs) (theta := idSubst) rfl with ⟨sigma, hunif, hmgu⟩
  have hcp : IsCriticalPair R cp := by
    have hsig_c : ex25C.subst sigma = ex25C := by simp [ex25C, Term.subst, Term.substList]
    have hsig0 : sigma 0 = .var 0 := by
      have h0 := hmgu 0; dsimp only [idSubst, compSubst] at h0
      cases hs : sigma 0 with
      | var _ => simp only [hs, Term.subst] at h0; cases h0; rfl
      | app _ _ => simp [hs, Term.subst] at h0
    have hr2_rhs : (renameRuleDisjoint rl2 (termVarBound rl1.lhs)).rhs = ex25B := by
      simp [renameRuleDisjoint, rl2, termShiftVars, ex25B, Term.subst, Term.substList]
    refine ⟨rl1, rl2, [0], sigma, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
      ex25A, rfl, rfl, (fun ⟨h, _⟩ => by cases h), hunif, ⟨[], rfl, rfl⟩,
      by simp [cp, rl1, hsig_c], ?_, fun u => ⟨fun hu => ⟨hu, by subst hu; rfl⟩, fun ⟨hu, _⟩ => hu⟩⟩
    dsimp only [cp, rl1]; rw [hr2_rhs]; simp [ex25B, Term.replace, Term.subst, Term.substList, hsig0]
  have hpp : PrefixPreserving (badRule :: R) := by
    have hno : forall rlA, rlA ∈ badRule :: R -> forall rlB, rlB ∈ badRule :: R ->
        forall x, x ∈ rlA.lhs.vars -> forall p, rlA.lhs.subterm? p = some (.var x) ->
        forall u w : List (Dir Ex1Sym), rlA.lang u -> rlB.lang (u ++ termPath rlA.lhs p ++ w) -> False := by
      intro rlA hA rlB hB x hx p hp u w hu h2u
      rcases List.mem_cons.mp hA with rfl | hA1
      · simp [badRule, ex25C, Term.vars, Term.varsList] at hx
      · rcases List.mem_cons.mp hA1 with rfl | hA2
        · have hp1 : p = [1] := by cases p with | nil => cases hp | cons i p' => cases i with
            | zero => cases p' with | nil => cases hp | cons _ _ => simp [rl1, Term.subterm?] at hp
            | succ j => cases j with
              | zero => cases p' with | nil => rfl | cons _ _ => simp [rl1, Term.subterm?] at hp
              | succ _ => simp [rl1, Term.subterm?] at hp
          subst hp1; dsimp only [rl1, eps] at hu; subst hu
          rcases List.mem_cons.mp hB with rfl | hB1
          · simp [badRule, eps, rl1, termPath] at h2u
          · rcases List.mem_cons.mp hB1 with rfl | hB2
            · simp [rl1, eps, termPath] at h2u
            · simp only [List.mem_singleton] at hB2; subst hB2; simp [rl2, f0L, rl1, termPath] at h2u
        · simp only [List.mem_singleton] at hA2; subst hA2; simp [rl2, ex25A, Term.vars, Term.varsList] at hx
    exact ⟨fun _ hA _ hB x hx p _ hp _ u w hu h2u => False.elim (hno _ hA _ hB x hx p hp u w hu h2u),
      fun _ hA _ hB x hx p _ hp _ u w hu h2u => False.elim (hno _ hA _ hB x hx p hp u w hu h2u)⟩
  have p_nil : forall {t : Term Ex1Sym} {p s}, t.subterm? p = some s -> termPath t p = [] -> p = [] :=
    fun hs he => List.eq_nil_of_length_eq_zero (by have hl := termPath_length_eq hs; rw [he] at hl; simpa using hl.symm)
  have hnoeth : Noetherian (PStep (badRule :: R)) := by
    let badMeas : Term Ex1Sym -> Nat | .app .f (.app .a [] :: _) => 2 | .app .c [] => 1 | _ => 0
    apply noetherian_of_measure badMeas
    intro s t ⟨p, rl, sg, hrl, hsub, hlang, hrep⟩; subst hrep
    rcases List.mem_cons.mp hrl with rfl | hrl1
    · have hp := p_nil hsub hlang; subst hp; cases hsub
      simp [badRule, ex25C, ex25B, Term.replace, Term.subst, Term.substList, badMeas]
    · rcases List.mem_cons.mp hrl1 with rfl | hrl2
      · have hp := p_nil hsub hlang; subst hp; cases hsub
        simp [rl1, ex25C, Term.replace, Term.subst, Term.substList, badMeas]
      · simp only [List.mem_singleton] at hrl2; subst hrl2
        cases p with | nil => cases hlang | cons i p' =>
          have hp' : p' = [] := List.eq_nil_of_length_eq_zero (by
            have hln := termPath_length_eq hsub; rw [hlang] at hln; simpa using hln)
          subst hp'; cases s with | var _ => simp [Term.subterm?] at hsub | app sf args =>
            simp only [rl2, f0L, termPath] at hlang; cases i with
            | zero => cases args with | nil => simp at hlang | cons _ _ =>
              simp only [List.getElem?_cons_zero, List.cons.injEq] at hlang
              have hsf := (Dir.mk.inj hlang.1).1; subst hsf
              simp only [Term.subterm?, List.getElem?_cons_zero, rl2, ex25A, Term.subst, Term.substList] at hsub
              cases hsub; simp [Term.replace, rl2, ex25B, Term.subst, Term.substList, badMeas]
            | succ j => cases hi : args[j + 1]? <;> simp [hi] at hlang
  exact ⟨hcp, hpp, hnoeth, fun hwf => by
    have h := hwf.2 0 (by simp [badRule, ex25B, Term.vars, Term.varsList]); cases h⟩

private theorem prConv_iff_of_step_embed {F : Type} {P P' : List (PEq F)} {R R' : PCTRS F}
    (h12 : forall a b, PRStep P R a b -> PRConv P' R' a b)
    (h21 : forall a b, PRStep P' R' a b -> PRConv P R a b) :
    forall s t, PRConv P R s t <-> PRConv P' R' s t :=
  fun _ _ => ⟨fun h => (RedStar.mono h12 h).flatten, fun h => (RedStar.mono h21 h).flatten⟩

private theorem pEqStepAt_append_elim {F : Type} {P1 P2 : List (PEq F)} {e : PEq F}
    {pos : Pos} {eq : PEq F} {sigma : Nat -> Term F} {a b : Term F}
    (h : PEqStepAt (P1 ++ e :: P2) pos eq sigma a b) :
    PEqStepAt (P1 ++ P2) pos eq sigma a b \/ eq = e := by
  rcases h with ⟨hmem, hlang, hbody⟩
  rcases List.mem_append.mp hmem with h1 | h2
  · exact Or.inl ⟨List.mem_append_left P2 h1, hlang, hbody⟩
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact Or.inr rfl
    · exact Or.inl ⟨List.mem_append_right P1 h2', hlang, hbody⟩

private theorem pEqStepAt_append_intro {F : Type} {P1 P2 : List (PEq F)} {e : PEq F}
    {pos : Pos} {eq : PEq F} {sigma : Nat -> Term F} {a b : Term F}
    (h : PEqStepAt (P1 ++ P2) pos eq sigma a b) :
    PEqStepAt (P1 ++ e :: P2) pos eq sigma a b :=
  ⟨(List.mem_append.mp h.1).elim (List.mem_append_left _)
    (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2)), h.2⟩

private theorem simplify_peq_step_of_conv {F : Type} {P : List (PEq F)} {R : PCTRS F}
    {L : List (Dir F) -> Prop} {p0 p1 q : Term F}
    (hc : forall {pos : Pos} {sigma : Nat -> Term F} {a u : Term F},
      a.subterm? pos = some u -> L (termPath a pos) ->
      Conv (PStep R) (a.replace pos (p0.subst sigma)) (a.replace pos (p1.subst sigma)))
    {pos : Pos} {sigma : Nat -> Term F} {a b : Term F}
    (heq : PEqStepAt [PEq.mk L p0 q] pos (PEq.mk L p0 q) sigma a b) :
    PRConv (PEq.mk L p1 q :: P) R a b := by
  rcases heq with ⟨_, hlang, ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩⟩
  · have hps := prConv_of_conv_pStep (P := PEq.mk L p1 q :: P) (hc (sigma := sigma) hsub hlang)
    rw [Term.replace_self hsub] at hps
    exact hps.trans (RedStar.single (Or.inl ⟨pos, PEq.mk L p1 q, sigma, List.mem_cons_self ..,
      by rw [termPath_replace_self _ hsub]; exact hlang,
      Or.inl ⟨Term.subterm?_replace_same _ hsub, (Term.replace_replace_same _ _ hsub).symm⟩⟩))
  · have h1 : PRConv (PEq.mk L p1 q :: P) R a (a.replace pos (p1.subst sigma)) :=
      RedStar.single (Or.inl ⟨pos, PEq.mk L p1 q, sigma, List.mem_cons_self .., hlang, Or.inr ⟨hsub, rfl⟩⟩)
    exact h1.trans (prConv_of_conv_pStep (hc (sigma := sigma) hsub hlang).symm)

private theorem simplify_peq_conv {F : Type} {R : PCTRS F} {L : List (Dir F) -> Prop}
    {p p' : Term F} (hstep : PStepLang R L p p') {pos : Pos} {sigma : Nat -> Term F} {a u : Term F}
    (hsub : a.subterm? pos = some u) (hlang : L (termPath a pos)) :
    Conv (PStep R) (a.replace pos (p.subst sigma)) (a.replace pos (p'.subst sigma)) := by
  rcases hstep with ⟨v, rl0, theta, hrl0⟩
  have hs := lemma19_pStepLang_context (pStepLangAt_subst (tau := sigma) hrl0)
    (Term.subterm?_replace_same (p.subst sigma) hsub) (by rw [termPath_replace_self _ hsub]; exact hlang)
  rw [Term.replace_replace_same (p.subst sigma) (p.subst sigma) hsub,
    Term.replace_replace_same (p.subst sigma) (p'.subst sigma) hsub] at hs
  exact Conv.of_red ⟨pos ++ v, rl0, compSubst sigma theta, hs⟩

private theorem deduce_forward_bridge {F : Type} [DecidableEq F] {R : PCTRS F}
    {rl1 rl2 : PRule F} {v : Pos} {sigma : Nat -> Term F} {cp : CriticalPair F}
    (hcp : IsCriticalPairFrom R rl1 rl2 v sigma cp) {pos : Pos} {theta : Nat -> Term F} {t0 : Term F}
    (hsub : t0.subterm? pos = some (cp.lhs.subst theta)) (hlang : cp.lang (termPath t0 pos)) :
    Conv (PStep R) t0 (t0.replace pos (cp.rhs.subst theta)) := by
  rcases hcp with ⟨hrl1, hrl2, l1v, hv, _, _, hsig, _, hcpl, hcpr, hcplang⟩
  let off := termVarBound rl1.lhs; let rl2' := renameRuleDisjoint rl2 off
  let tMid := t0.replace pos ((rl1.lhs.subst sigma).subst theta)
  have hsub_mid : tMid.subterm? pos = some (rl1.lhs.subst (compSubst theta sigma)) := by
    dsimp only [tMid]; rw [Term.subterm?_replace_same _ hsub, termSubst_compSubst]
  have hpath_mid : termPath tMid pos = termPath t0 pos := termPath_replace_self _ hsub
  have hlang_both := (hcplang (termPath t0 pos)).mp hlang
  have hstep1 : PStep R tMid t0 :=
    ⟨pos, rl1, compSubst theta sigma, hrl1, hsub_mid, by rw [hpath_mid]; exact hlang_both.1, by
      dsimp only [tMid]; rw [Term.replace_replace_same _ _ hsub, termSubst_compSubst, ← hcpl, Term.replace_self hsub]⟩
  have hstep2 : PStep R tMid (t0.replace pos (cp.rhs.subst theta)) := by
    let tau : Nat -> Term F := fun x => (sigma (x + off)).subst theta
    have hsub2 : tMid.subterm? (pos ++ v) = some (rl2.lhs.subst tau) := by
      rw [Term.subterm?_append, hsub_mid]; dsimp only [Option.bind]
      rw [Term.subterm?_subst (compSubst theta sigma) hv]
      congr 1; rw [termSubst_compSubst, unifyPair_sound hsig, ← termSubst_compSubst]
      dsimp only [rl2', renameRuleDisjoint, off]; rw [termShiftVars, ← termSubst_compSubst]; rfl
    refine ⟨pos ++ v, rl2, tau, hrl2, hsub2,
      by rw [termPath_append v hsub_mid, hpath_mid, termPath_subst (compSubst theta sigma) hv]; exact hlang_both.2, ?_⟩
    dsimp only [tMid]; rw [Term.replace_replace_below (t := t0) (p := pos) (r := v) _ _ hsub]; congr 1
    rw [hcpr, ← termSubst_compSubst, termReplace_subst_of_subterm? (compSubst theta sigma) _ hv, termSubst_compSubst]
    congr 1; dsimp only [rl2', renameRuleDisjoint, off]; rw [termShiftVars, ← termSubst_compSubst]; rfl
  exact Conv.trans (Conv.of_red_symm hstep1) (Conv.of_red hstep2)

private theorem replace_eq_equiv {F : Type} {P1 P2 : List (PEq F)} {R : PCTRS F} {e e' : PEq F}
    (h12 : forall pos sg a b, PEqStepAt [e] pos e sg a b -> PRConv (e' :: P1 ++ P2) R a b)
    (h21 : forall pos sg a b, PEqStepAt [e'] pos e' sg a b -> PRConv (e :: P1 ++ P2) R a b) :
    forall s t, PRConv (P1 ++ e :: P2) R s t <-> PRConv (P1 ++ e' :: P2) R s t := by
  have liftHead : forall {y : PEq F} {a b : Term F},
      PRConv (y :: P1 ++ P2) R a b -> PRConv (P1 ++ y :: P2) R a b := fun h =>
    RedStar.mono (fun _ _ huv => match huv with
      | Or.inl ⟨pos, eq, sg, he⟩ => Or.inl ⟨pos, eq, sg, (List.mem_cons.mp he.1).elim
          (fun h0 => h0 ▸ ⟨List.mem_append_right P1 (List.mem_cons_self ..), he.2⟩)
          (fun h0 => pEqStepAt_append_intro ⟨h0, he.2⟩)⟩
      | Or.inr hr => Or.inr hr) h
  refine prConv_iff_of_step_embed ?_ ?_
  · rintro a b (⟨pos, eq, sg, he⟩ | hs)
    · exact (pEqStepAt_append_elim he).elim
        (fun h => RedStar.single (Or.inl ⟨pos, eq, sg, pEqStepAt_append_intro h⟩))
        (fun h0 => by subst h0; exact liftHead (h12 pos sg a b ⟨List.mem_cons_self .., he.2⟩))
    · exact RedStar.single (Or.inr hs)
  · rintro a b (⟨pos, eq, sg, he⟩ | hs)
    · exact (pEqStepAt_append_elim he).elim
        (fun h => RedStar.single (Or.inl ⟨pos, eq, sg, pEqStepAt_append_intro h⟩))
        (fun h0 => by subst h0; exact liftHead (h21 pos sg a b ⟨List.mem_cons_self .., he.2⟩))
    · exact RedStar.single (Or.inr hs)

/-- **Lemma 32 (Soundness of Extended Completion, p. 6:13, `[P2-F3-3]`):**
Every inference step `(P, R) |- (P', R')` preserves the conversion closure `PRConv` identically. -/
theorem lemma32_completionStep_sound {F : Type} [DecidableEq F]
    {P P' : List (PEq F)} {R R' : PCTRS F} (h : CompletionStep P R P' R') :
    forall s t, PRConv P R s t <-> PRConv P' R' s t := by
  induction h with
  | @orient P1 P2 e R rl hor _ _ _ =>
    refine prConv_iff_of_step_embed ?_ ?_
    · rintro a b (⟨pos, eq, sg, he⟩ | ⟨p, rl0, sg, hs⟩ | ⟨p, rl0, sg, hs⟩)
      · rcases pEqStepAt_append_elim he with hkeep | rfl
        · exact RedStar.single (Or.inl ⟨pos, eq, sg, hkeep⟩)
        · rcases he with ⟨_, hlang, ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩⟩ <;> rcases hor with rfl | rfl
          · exact RedStar.single (Or.inr (Or.inl ⟨pos, _, sg, List.mem_cons_self .., hsub, hlang, rfl⟩))
          · exact RedStar.single (Or.inr (Or.inr ⟨pos, _, sg, List.mem_cons_self ..,
              Term.subterm?_replace_same _ hsub, by rw [termPath_replace_self _ hsub]; exact hlang,
              by rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub]⟩))
          · exact RedStar.single (Or.inr (Or.inr ⟨pos, _, sg, List.mem_cons_self ..,
              Term.subterm?_replace_same _ hsub, by rw [termPath_replace_self _ hsub]; exact hlang,
              by rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub]⟩))
          · exact RedStar.single (Or.inr (Or.inl ⟨pos, _, sg, List.mem_cons_self .., hsub, hlang, rfl⟩))
      · exact RedStar.single (Or.inr (Or.inl ⟨p, rl0, sg, List.mem_cons_of_mem _ hs.1, hs.2⟩))
      · exact RedStar.single (Or.inr (Or.inr ⟨p, rl0, sg, List.mem_cons_of_mem _ hs.1, hs.2⟩))
    · have ob : forall {p sg a b},
          a.subterm? p = some (rl.lhs.subst sg) /\ rl.lang (termPath a p) /\ b = a.replace p (rl.rhs.subst sg) ->
          PRConv (P1 ++ e :: P2) R a b := fun {p sg a b} ⟨hsub, hlang, hrep⟩ => by
        refine RedStar.single (Or.inl ⟨p, e, sg, List.mem_append_right _ (List.mem_cons_self ..), ?_⟩)
        rcases hor with rfl | rfl
        · exact ⟨hlang, Or.inl ⟨hsub, hrep⟩⟩
        · exact ⟨hlang, Or.inr ⟨hsub, hrep⟩⟩
      rintro a b (⟨pos, eq, sg, he⟩ | ⟨p, rl0, sg, hs⟩ | ⟨p, rl0, sg, hs⟩)
      · exact RedStar.single (Or.inl ⟨pos, eq, sg, pEqStepAt_append_intro he⟩)
      · exact (List.mem_cons.mp hs.1).elim (fun h0 => ob (h0 ▸ hs.2))
          (fun hr => RedStar.single (Or.inr (Or.inl ⟨p, rl0, sg, hr, hs.2⟩)))
      · exact (List.mem_cons.mp hs.1).elim (fun h0 => prConv_symm (ob (h0 ▸ hs.2)))
          (fun hr => RedStar.single (Or.inr (Or.inr ⟨p, rl0, sg, hr, hs.2⟩)))
  | @deduce P R cp hcp =>
    refine prConv_iff_of_step_embed (fun _ _ h0 => h0.elim
      (fun ⟨pos, eq, sg, he⟩ => RedStar.single (Or.inl ⟨pos, eq, sg, List.mem_cons_of_mem _ he.1, he.2⟩))
      (fun hs => RedStar.single (Or.inr hs))) ?_
    rintro a b (⟨pos, eq, sg, he⟩ | hs)
    · rcases List.mem_cons.mp he.1 with rfl | hp
      · rcases hcp with ⟨rl1, rl2, v, sigma, hfrom⟩; rcases he.2.2 with ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩
        · exact prConv_of_conv_pStep (deduce_forward_bridge hfrom hsub he.2.1)
        · have hconv := deduce_forward_bridge hfrom (theta := sg) (Term.subterm?_replace_same _ hsub)
            (by rw [termPath_replace_self _ hsub]; exact he.2.1)
          rw [Term.replace_replace_same _ _ hsub, Term.replace_self hsub] at hconv
          exact prConv_of_conv_pStep (Conv.symm hconv)
      · exact RedStar.single (Or.inl ⟨pos, eq, sg, hp, he.2⟩)
    · exact RedStar.single (Or.inr hs)
  | @simplifyLeft P1 P2 L p p' q R hstep =>
    exact replace_eq_equiv
      (fun _ _ _ _ he => simplify_peq_step_of_conv (simplify_peq_conv hstep) he)
      (fun _ _ _ _ he => simplify_peq_step_of_conv (fun hs hl => Conv.symm (simplify_peq_conv hstep hs hl)) he)
  | @simplifyRight P1 P2 L p q q' R hstep =>
    have swap1 : forall {u : PEq F} {pos sg a b}, PEqStepAt [u] pos u sg a b ->
        PEqStepAt [PEq.mk u.lang u.rhs u.lhs] pos (PEq.mk u.lang u.rhs u.lhs) sg a b :=
      fun h => ⟨List.mem_cons_self .., h.2.1, h.2.2.symm⟩
    have swap2 : forall {u : PEq F} {a b},
        PRConv (u :: P1 ++ P2) R a b -> PRConv (PEq.mk u.lang u.rhs u.lhs :: P1 ++ P2) R a b :=
      fun {u a b} hc => RedStar.mono (fun _ _ hxy => match hxy with
        | Or.inl ⟨pos, eq, sg, he⟩ => Or.inl ((List.mem_cons.mp he.1).elim
            (fun h0 => h0 ▸ ⟨pos, _, sg, List.mem_cons_self .., he.2.1, he.2.2.symm⟩)
            (fun h0 => ⟨pos, eq, sg, List.mem_cons_of_mem _ h0, he.2⟩))
        | Or.inr hr => Or.inr hr) hc
    exact replace_eq_equiv
      (fun _ _ _ _ he => swap2 (simplify_peq_step_of_conv (simplify_peq_conv hstep) (swap1 he)))
      (fun _ _ _ _ he => swap2 (simplify_peq_step_of_conv
        (fun hs hl => Conv.symm (simplify_peq_conv hstep hs hl)) (swap1 he)))
  | @delete P1 P2 L p R =>
    refine prConv_iff_of_step_embed ?_ (fun a b h0 => h0.elim
      (fun ⟨pos, eq, sg, he⟩ => RedStar.single (Or.inl ⟨pos, eq, sg, pEqStepAt_append_intro he⟩))
      (fun hs => RedStar.single (Or.inr hs)))
    rintro a b (⟨pos, eq, sg, he⟩ | hs)
    · rcases pEqStepAt_append_elim he with hkeep | rfl
      · exact RedStar.single (Or.inl ⟨pos, eq, sg, hkeep⟩)
      · rcases he.2.2 with ⟨hsub, rfl⟩ | ⟨hsub, rfl⟩ <;> rw [Term.replace_self hsub] <;> exact RedStar.refl _
    · exact RedStar.single (Or.inr hs)

/-- Multi-step completion derivation `(P0, R0) |-* (Pn, Rn)` (Section 5, p. 6:14). -/
inductive CompletionTrace {F : Type} [DecidableEq F] :
    List (PEq F) -> PCTRS F -> List (PEq F) -> PCTRS F -> Prop where
  | refl (P : List (PEq F)) (R : PCTRS F) : CompletionTrace P R P R
  | step {P0 P1 P2 : List (PEq F)} {R0 R1 R2 : PCTRS F} :
      CompletionStep P0 R0 P1 R1 -> CompletionTrace P1 R1 P2 R2 -> CompletionTrace P0 R0 P2 R2

/-- Concatenation of two `CompletionTrace` derivations. -/
theorem completionTrace_trans {F : Type} [DecidableEq F] {P0 P1 P2 : List (PEq F)} {R0 R1 R2 : PCTRS F}
    (h1 : CompletionTrace P0 R0 P1 R1) (h2 : CompletionTrace P1 R1 P2 R2) : CompletionTrace P0 R0 P2 R2 := by
  induction h1 with | refl => exact h2 | step hs _ ih => exact CompletionTrace.step hs (ih h2)

/-- Soundness along any finite `CompletionTrace`: `=_{P0 cup R0}` equals `=_{Pn cup Rn}`. -/
theorem completionTrace_sound {F : Type} [DecidableEq F]
    {P0 Pn : List (PEq F)} {R0 Rn : PCTRS F} (ht : CompletionTrace P0 R0 Pn Rn) :
    forall s t, PRConv P0 R0 s t <-> PRConv Pn Rn s t := by
  induction ht with
  | refl => intro _ _; exact Iff.rfl
  | step hstep _ ih => intro s t; exact (lemma32_completionStep_sound hstep s t).trans (ih s t)

/-- Monotonicity of rules along any `CompletionTrace` (`R0 subset Rn`). -/
theorem completionTrace_mono_rules {F : Type} [DecidableEq F]
    {P0 Pn : List (PEq F)} {R0 Rn : PCTRS F} (ht : CompletionTrace P0 R0 Pn Rn) :
    forall rl, rl ∈ R0 -> rl ∈ Rn := by
  induction ht with
  | refl => intro _ h; exact h
  | step hstep _ ih =>
    intro rl hrl; apply ih; cases hstep with
    | orient => exact List.mem_cons_of_mem _ hrl
    | deduce => exact hrl | simplifyLeft => exact hrl | simplifyRight => exact hrl | delete => exact hrl

/-- Invariant preservation along `CompletionTrace` (`WellFormed`, `PrefixPreserving`, `Noetherian`). -/
theorem completionTrace_invariants {F : Type} [DecidableEq F]
    {P0 Pn : List (PEq F)} {R0 Rn : PCTRS F} (ht : CompletionTrace P0 R0 Pn Rn)
    (hwf : R0.WellFormed) (hpp : PrefixPreserving R0) (hno : Noetherian (PStep R0)) :
    Rn.WellFormed /\ PrefixPreserving Rn /\ Noetherian (PStep Rn) := by
  induction ht with
  | refl => exact ⟨hwf, hpp, hno⟩
  | @step _ P1 _ _ R1 _ hstep _ ih =>
    have hinv : R1.WellFormed /\ PrefixPreserving R1 /\ Noetherian (PStep R1) := by
      cases hstep with
      | orient _ hwf_rl hpp' hno' =>
        exact ⟨fun r hr => (List.mem_cons.mp hr).elim (fun e => e ▸ hwf_rl) (hwf r), hpp', hno'⟩
      | deduce => exact ⟨hwf, hpp, hno⟩ | simplifyLeft => exact ⟨hwf, hpp, hno⟩
      | simplifyRight => exact ⟨hwf, hpp, hno⟩ | delete => exact ⟨hwf, hpp, hno⟩
    exact ih hinv.1 hinv.2.1 hinv.2.2

/-- **Lemma 33 (Completeness of Extended Completion, p. 6:14):**
If `p ,->*^{L}_{Rn} p'`, `q ,->*^{L}_{Rn} q'`, and either `p' = q'` or `(L : p' -> q') in Rinf`
or `(L : q' -> p') in Rinf`, then the critical pair `(p, q, L)` is strongly convergent in `Rinf`. -/
theorem lemma33_completeness {F : Type} {R Rinf : PCTRS F} {cp : CriticalPair F}
    {p' q' : Term F} (hsub : forall rl, rl ∈ R -> rl ∈ Rinf)
    (hp : RedStar (PStepLang R cp.lang) cp.lhs p') (hq : RedStar (PStepLang R cp.lang) cp.rhs q')
    (hend : p' = q' \/ PRule.mk cp.lang p' q' ∈ Rinf \/ PRule.mk cp.lang q' p' ∈ Rinf) :
    StronglyConvergentCP Rinf cp := by
  have lift : forall {a b}, RedStar (PStepLang R cp.lang) a b -> RedStar (PStepLang Rinf cp.lang) a b :=
    fun h => RedStar.mono (fun _ _ ⟨p, rl, sg, hr, hs, hl, he⟩ => ⟨p, rl, sg, hsub rl hr, hs, hl, he⟩) h
  have hp' := lift hp; have hq' := lift hq
  rcases hend with rfl | hrl | hrl
  · exact ⟨p', hp', hq'⟩
  · exact ⟨q', RedStar.tail hp' ⟨[], PRule.mk cp.lang p' q', idSubst, hrl,
      by simp [Term.subterm?, termSubst_idSubst],
      fun u hu => by simpa [termPath] using hu, by simp [Term.replace, termSubst_idSubst]⟩, hq'⟩
  · exact ⟨p', hp', RedStar.tail hq' ⟨[], PRule.mk cp.lang q' p', idSubst, hrl,
      by simp [Term.subterm?, termSubst_idSubst],
      fun u hu => by simpa [termPath] using hu, by simp [Term.replace, termSubst_idSubst]⟩⟩

private theorem pStepLang_mono_rules {F : Type} {R Rinf : PCTRS F} {L : List (Dir F) -> Prop}
    (hsub : forall rl, rl ∈ R -> rl ∈ Rinf) {a b : Term F} (h : PStepLang R L a b) : PStepLang Rinf L a b :=
  let ⟨p, rl, sg, hr, hs, hl, he⟩ := h; ⟨p, rl, sg, hsub rl hr, hs, hl, he⟩

/-- Any equation present at an intermediate state `(Pi, Ri)` of a trace ending in `Pn = []`
reduces under `PStepLang Rn e.lang` to `p' = q'` or an oriented rule in `Rn`. -/
theorem lemma33_trace_resolves {F : Type} [DecidableEq F]
    {Pi : List (PEq F)} {Ri Rn : PCTRS F} (ht : CompletionTrace Pi Ri [] Rn) :
    forall e, e ∈ Pi -> Exists fun p' => Exists fun q' =>
      RedStar (PStepLang Rn e.lang) e.lhs p' /\ RedStar (PStepLang Rn e.lang) e.rhs q' /\
      (p' = q' \/ PRule.mk e.lang p' q' ∈ Rn \/ PRule.mk e.lang q' p' ∈ Rn) := by
  suffices hgen : forall {Pa Pb : List (PEq F)} {Ra Rb : PCTRS F},
      CompletionTrace Pa Ra Pb Rb -> Pb = [] -> forall e, e ∈ Pa ->
      Exists fun p' => Exists fun q' => RedStar (PStepLang Rb e.lang) e.lhs p' /\
        RedStar (PStepLang Rb e.lang) e.rhs q' /\ (p' = q' \/ PRule.mk e.lang p' q' ∈ Rb \/ PRule.mk e.lang q' p' ∈ Rb)
    from hgen ht rfl
  intro Pa Pb Ra Rb htr; induction htr with
  | refl => intro hnil e he; subst hnil; cases he
  | @step Pa P1 Pb Ra R1 Rb hstep hrest ih =>
    intro hnil e he
    have hsub1 : forall rl, rl ∈ R1 -> rl ∈ Rb := completionTrace_mono_rules hrest
    have hsubA : forall rl, rl ∈ Ra -> rl ∈ Rb := fun rl h => hsub1 rl (by cases hstep with
      | orient => exact List.mem_cons_of_mem _ h
      | deduce => exact h | simplifyLeft => exact h | simplifyRight => exact h | delete => exact h)
    cases hstep with
    | @orient P1a P2a e0 _ rl hor _ _ _ =>
      rcases List.mem_append.mp he with hm1 | hm2
      · exact ih hnil e (List.mem_append_left P2a hm1)
      · rcases List.mem_cons.mp hm2 with rfl | hm2'
        · exact ⟨e.lhs, e.rhs, RedStar.refl _, RedStar.refl _, hor.elim
            (fun h0 => Or.inr (Or.inl (h0 ▸ hsub1 _ (List.mem_cons_self ..))))
            (fun h0 => Or.inr (Or.inr (h0 ▸ hsub1 _ (List.mem_cons_self ..))))⟩
        · exact ih hnil e (List.mem_append_right P1a hm2')
    | deduce _ => exact ih hnil e (List.mem_cons_of_mem _ he)
    | @simplifyLeft P1a P2a L p p' q _ hs =>
      exact (List.mem_append.mp he).elim (fun hm1 => ih hnil e (List.mem_append_left (PEq.mk L p' q :: P2a) hm1))
        (fun hm2 => (List.mem_cons.mp hm2).elim
          (fun h0 => by subst h0; rcases ih hnil _ (List.mem_append_right P1a (List.mem_cons_self ..)) with
            ⟨pa, qa, hpa, hqa, hend⟩; exact ⟨pa, qa, RedStar.head (pStepLang_mono_rules hsubA hs) hpa, hqa, hend⟩)
          (fun hm2' => ih hnil e (List.mem_append_right P1a (List.mem_cons_of_mem _ hm2'))))
    | @simplifyRight P1a P2a L p q q' _ hs =>
      exact (List.mem_append.mp he).elim (fun hm1 => ih hnil e (List.mem_append_left (PEq.mk L p q' :: P2a) hm1))
        (fun hm2 => (List.mem_cons.mp hm2).elim
          (fun h0 => by subst h0; rcases ih hnil _ (List.mem_append_right P1a (List.mem_cons_self ..)) with
            ⟨pa, qa, hpa, hqa, hend⟩; exact ⟨pa, qa, hpa, RedStar.head (pStepLang_mono_rules hsubA hs) hqa, hend⟩)
          (fun hm2' => ih hnil e (List.mem_append_right P1a (List.mem_cons_of_mem _ hm2'))))
    | @delete P1a P2a L p _ =>
      exact (List.mem_append.mp he).elim (fun h1 => ih hnil e (List.mem_append_left P2a h1))
        (fun h2 => (List.mem_cons.mp h2).elim
          (fun h0 => by subst h0; exact ⟨p, p, RedStar.refl _, RedStar.refl _, Or.inl rfl⟩)
          (fun h2' => ih hnil e (List.mem_append_right P1a h2')))

/-- Fairness hypothesis for a completion trace ending in `(Pn = [], Rn)`: every critical pair
of `Rn` was deduced at some intermediate step `(Pi, Ri)`. -/
def FairCompletion {F : Type} [DecidableEq F] (P0 : List (PEq F)) (R0 Rn : PCTRS F) : Prop :=
  forall cp, IsCriticalPair Rn cp ->
    Exists fun Pi => Exists fun Ri =>
      CompletionTrace P0 R0 Pi Ri /\ CompletionTrace Pi Ri [] Rn /\
      PEq.mk cp.lang cp.lhs cp.rhs ∈ Pi

/-- **Corollary 34 (Correctness of Fair Extended Completion, p. 6:14):**
If `(P0, []) |-* ([], Rn)` is a fair completion trace, then `PStep Rn` is convergent (terminating
and confluent via `Theorem 24` and `Huet80.huet80_newman_lemma`) and `=_{P0}` equals `=_{Rn}`. -/
theorem cor34_completion_convergent {F : Type} [DecidableEq F]
    {P0 : List (PEq F)} {Rn : PCTRS F}
    (ht : CompletionTrace P0 [] [] Rn) (hfair : FairCompletion P0 [] Rn) :
    Convergent (PStep Rn) /\ (forall s t, PRConv P0 [] s t <-> Conv (PStep Rn) s t) := by
  have hwf0 : PCTRS.WellFormed ([] : PCTRS F) := fun _ h => False.elim (List.not_mem_nil h)
  have hpp0 : PrefixPreserving ([] : PCTRS F) :=
    ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  have hno0 : Noetherian (PStep ([] : PCTRS F)) := by
    apply noetherian_of_measure (fun _ => 0)
    intro _ _ ⟨_, _, _, hrl, _⟩; cases hrl
  rcases completionTrace_invariants ht hwf0 hpp0 hno0 with ⟨hwf, hpp, hno⟩
  have hstr : forall cp, IsCriticalPair Rn cp -> StronglyConvergentCP Rn cp := by
    intro cp hcp
    rcases hfair cp hcp with ⟨Pi, Ri, _, hrest, hmem⟩
    rcases lemma33_trace_resolves hrest (PEq.mk cp.lang cp.lhs cp.rhs) hmem with
      ⟨p', q', hp', hq', hend⟩
    exact lemma33_completeness (fun _ h => h) hp' hq' hend
  refine ⟨thm24_convergent_of_noetherian_stronglyConvergentCP hwf hpp hno hstr, fun s t => ?_⟩
  exact (completionTrace_sound ht s t).trans conv_pStep_iff_prConv_nil.symm

/-! ## Section 5: Computable `StepFinder` and Decidable Word Problem (`DPCTRS`) -/

/-- Partial binding lookup on an association list. -/
def envLookup {F : Type} : List (Nat × Term F) -> Nat -> Option (Term F)
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envLookup rest x

/-- Substitutions backed by a binding list, defaulting unbound variables to `.var x`. -/
def substOfList {F : Type} (env : List (Nat × Term F)) (x : Nat) : Term F :=
  match envLookup env x with | some v => v | none => .var x

mutual
  /-- First-order term pattern matching under accumulated bindings `env`. -/
  def matchTerm {F : Type} [DecidableEq F] :
      Term F -> Term F -> List (Nat × Term F) -> Option (List (Nat × Term F))
    | .var x, t, env => match envLookup env x with
      | none => some ((x, t) :: env) | some u => if u = t then some env else none
    | .app f ps, .app g ts, env => if f = g then matchTermList ps ts env else none
    | .app _ _, .var _, _ => none

  /-- Argument-list pattern matching extending `matchTerm`. -/
  def matchTermList {F : Type} [DecidableEq F] :
      List (Term F) -> List (Term F) -> List (Nat × Term F) -> Option (List (Nat × Term F))
    | [], [], env => some env
    | p :: ps, t :: ts, env => match matchTerm p t env with
      | some env' => matchTermList ps ts env' | none => none
    | _, _, _ => none
end

private abbrev EnvExtends {F : Type} (e1 e2 : List (Nat × Term F)) : Prop :=
  forall k v, envLookup e1 k = some v -> envLookup e2 k = some v

private abbrev EnvAgree {F : Type} (env : List (Nat × Term F)) (sigma : Nat -> Term F) : Prop :=
  forall k v, envLookup env k = some v -> sigma k = v

mutual
  private theorem matchTerm_sound_aux {F : Type} [DecidableEq F] :
      forall (pat t : Term F) (env env' : List (Nat × Term F)), matchTerm pat t env = some env' ->
        EnvExtends env env' /\ (forall sigma, EnvAgree env' sigma -> pat.subst sigma = t)
    | .var x, t, env, env', h => by
      simp only [matchTerm] at h; cases hl : envLookup env x with
      | none =>
        simp only [hl, Option.some.injEq] at h; subst h; refine ⟨?_, fun sigma hs => hs x t (by simp [envLookup])⟩
        intro k v hk; simp only [envLookup]; by_cases hxk : (x == k) = true
        · rw [← beq_iff_eq.mp hxk] at hk; rw [hk] at hl; cases hl
        · rw [ite_of_false hxk]; exact hk
      | some u =>
        simp only [hl] at h; by_cases hut : u = t
        · rw [ite_of_true hut, Option.some.injEq] at h; subst h
          exact ⟨fun _ _ hk => hk, fun sigma hs => by dsimp only [Term.subst]; rw [hs x u hl, hut]⟩
        · rw [ite_of_false hut] at h; cases h
    | .app _ _, .var _, _, _, h => by cases h
    | .app f ps, .app g ts, env, env', h => by
      simp only [matchTerm] at h; by_cases hfg : f = g
      · rw [ite_of_true hfg] at h; subst hfg; rcases matchTermList_sound_aux ps ts env env' h with ⟨hx, hs⟩
        exact ⟨hx, fun sigma ha => by simp [Term.subst_app, hs sigma ha]⟩
      · rw [ite_of_false hfg] at h; cases h
  private theorem matchTermList_sound_aux {F : Type} [DecidableEq F] :
      forall (ps ts : List (Term F)) (env env' : List (Nat × Term F)), matchTermList ps ts env = some env' ->
        EnvExtends env env' /\ (forall sigma, EnvAgree env' sigma -> ps.map (Term.subst sigma) = ts)
    | [], [], env, env', h => by
      simp only [matchTermList, Option.some.injEq] at h; subst h; exact ⟨fun _ _ hk => hk, fun _ _ => rfl⟩
    | [], _ :: _, _, _, h => by cases h
    | _ :: _, [], _, _, h => by cases h
    | p :: ps, t :: ts, env, env', h => by
      simp only [matchTermList] at h; cases hm : matchTerm p t env with
      | none => simp only [hm] at h; cases h | some env1 =>
        simp only [hm] at h; rcases matchTerm_sound_aux p t env env1 hm with ⟨hx1, hp⟩
        rcases matchTermList_sound_aux ps ts env1 env' h with ⟨hx2, hps⟩
        exact ⟨fun k v hk => hx2 k v (hx1 k v hk),
          fun sigma hs => by simp [hp sigma (fun k v hk => hs k v (hx2 k v hk)), hps sigma hs]⟩
end

/-- Soundness of `matchTerm` from the empty environment using `substOfList`. -/
theorem matchTerm_sound {F : Type} [DecidableEq F] {pat t : Term F} {env : List (Nat × Term F)}
    (h : matchTerm pat t [] = some env) : pat.subst (substOfList env) = t :=
  (matchTerm_sound_aux pat t [] env h).2 (substOfList env) (fun _ _ hk => by simp [substOfList, hk])

mutual
  private theorem matchTerm_complete_aux {F : Type} [DecidableEq F] :
      forall (pat t : Term F) (env : List (Nat × Term F)) (sigma : Nat -> Term F),
        EnvAgree env sigma -> pat.subst sigma = t ->
        Exists fun env' => matchTerm pat t env = some env' /\ EnvAgree env' sigma
    | .var x, t, env, sigma, ha, hsub => by
      dsimp only [Term.subst] at hsub; simp only [matchTerm]; cases hl : envLookup env x with
      | none =>
        refine ⟨(x, t) :: env, rfl, fun k v hk => ?_⟩; simp only [envLookup] at hk
        by_cases hxk : (x == k) = true
        · rw [ite_of_true hxk, Option.some.injEq] at hk; rw [← beq_iff_eq.mp hxk, ← hk, hsub]
        · rw [ite_of_false hxk] at hk; exact ha k v hk
      | some u =>
        have hut : u = t := by rw [← ha x u hl, hsub]
        exact ⟨env, by dsimp only; rw [ite_of_true hut], ha⟩
    | .app _ _, .var _, _, _, _, hsub => by cases hsub
    | .app f ps, .app g ts, env, sigma, ha, hsub => by
      rw [Term.subst_app, Term.app.injEq] at hsub; rcases hsub with ⟨rfl, hts⟩
      rcases matchTermList_complete_aux ps ts env sigma ha hts with ⟨env', hm, ha'⟩
      exact ⟨env', by dsimp only [matchTerm]; rw [ite_of_true rfl]; exact hm, ha'⟩
  private theorem matchTermList_complete_aux {F : Type} [DecidableEq F] :
      forall (ps ts : List (Term F)) (env : List (Nat × Term F)) (sigma : Nat -> Term F),
        EnvAgree env sigma -> ps.map (Term.subst sigma) = ts ->
        Exists fun env' => matchTermList ps ts env = some env' /\ EnvAgree env' sigma
    | [], [], env, _, ha, _ => ⟨env, rfl, ha⟩
    | [], _ :: _, _, _, _, hsub => by cases hsub
    | _ :: _, [], _, _, _, hsub => by cases hsub
    | p :: ps, t :: ts, env, sigma, ha, hsub => by
      simp only [List.map_cons, List.cons.injEq] at hsub
      rcases matchTerm_complete_aux p t env sigma ha hsub.1 with ⟨env1, hm1, ha1⟩
      rcases matchTermList_complete_aux ps ts env1 sigma ha1 hsub.2 with ⟨env', hm2, ha2⟩
      exact ⟨env', by simp only [matchTermList, hm1]; exact hm2, ha2⟩
end

/-- Completeness of `matchTerm`: any substitution instance is matched by `matchTerm _ _ []`. -/
theorem matchTerm_complete {F : Type} [DecidableEq F] {pat t : Term F} {sigma : Nat -> Term F}
    (h : pat.subst sigma = t) : Exists fun env => matchTerm pat t [] = some env :=
  (matchTerm_complete_aux pat t [] sigma (fun _ _ hk => by cases hk) h).imp fun _ hm => hm.1

private theorem findSome?_sound {α β : Type} {P : β -> Prop} :
    forall (xs : List α) (f : α -> Option β),
      (forall a b, a ∈ xs -> f a = some b -> P b) -> forall {b}, xs.findSome? f = some b -> P b
  | [], _, _, _, h => by cases h
  | x :: xs, f, hf, _, h => by
    simp only [List.findSome?] at h; cases hx : f x with
    | some v => rw [hx, Option.some.injEq] at h; subst h; exact hf x v (List.mem_cons_self ..) hx
    | none => rw [hx] at h; exact findSome?_sound xs f (fun a b ha => hf a b (List.mem_cons_of_mem _ ha)) h

private theorem findSome?_complete {α β : Type} :
    forall (xs : List α) (f : α -> Option β), xs.findSome? f = none -> forall a, a ∈ xs -> f a = none
  | [], _, _, _, ha => by cases ha
  | x :: xs, f, h, a, ha => by
    simp only [List.findSome?] at h; cases hx : f x with
    | some _ => rw [hx] at h; cases h
    | none => rw [hx] at h; exact (List.mem_cons.mp ha).elim (fun h0 => h0 ▸ hx) (findSome?_complete xs f h a)

/-- Searches all positions and DFA-backed rules for one valid `DPCTRS` rewrite step. -/
def dpctrsStep? {F Q : Type} [DecidableEq F] (alphaList : List (Dir F))
    (R : List (DPRule F Q)) (t : Term F) : Option (Term F) :=
  (termPositions t).findSome? fun p =>
    match t.subterm? p with
    | none => none
    | some u =>
      let path := termPath t p
      R.findSome? fun r =>
        if path.all (fun d => decide (d ∈ alphaList)) && r.dfa.accept (r.dfa.run r.dfa.init path) then
          match matchTerm r.lhs u [] with
          | some env => some (t.replace p (r.rhs.subst (substOfList env)))
          | none => none
        else none

/-- Constructive `Huet80.StepFinder` for any finite `DPCTRS` with `[DecidableEq F]`. -/
def dpctrsStepFinder {F Q : Type} [DecidableEq F] (alphaList : List (Dir F))
    (R : List (DPRule F Q)) : StepFinder (PStep (DPCTRS.toPCTRS alphaList R)) where
  step := dpctrsStep? alphaList R
  step_sound t t' h := by
    dsimp only [dpctrsStep?] at h; refine findSome?_sound (termPositions t) _ (fun p _ _ htp => ?_) h
    cases hs : t.subterm? p with
    | none => rw [hs] at htp; cases htp
    | some u =>
      rw [hs] at htp; refine findSome?_sound R _ (fun r _ hr hrp => ?_) htp
      by_cases hc : ((termPath t p).all (fun d => decide (d ∈ alphaList)) &&
          r.dfa.accept (r.dfa.run r.dfa.init (termPath t p))) = true
      · rw [ite_of_true hc] at hrp; cases hm : matchTerm r.lhs u [] with
        | none => rw [hm] at hrp; cases hrp | some env =>
          rw [hm, Option.some.injEq] at hrp; subst hrp; rcases (Bool.and_eq_true _ _).mp hc with ⟨ha, hd⟩
          exact ⟨p, r.toPRule alphaList, substOfList env, List.mem_map_of_mem hr,
            by dsimp only [DPRule.toPRule]; rw [hs, matchTerm_sound hm],
            ⟨fun d hdm => of_decide_eq_true ((List.all_eq_true.mp ha) d hdm), hd⟩, rfl⟩
      · rw [ite_of_false hc] at hrp; cases hrp
  step_complete t hnone _ hw := by
    rcases hw with ⟨p, _, sg, hrl, hsub, hlang, _⟩; rcases List.mem_map.mp hrl with ⟨r, hr, rfl⟩
    dsimp only [DPRule.toPRule] at hsub hlang
    have hp := findSome?_complete (termPositions t) _ hnone p ((mem_termPositions_iff t p).mpr ⟨_, hsub⟩)
    dsimp only at hp; rw [hsub] at hp; have hrr := findSome?_complete R _ hp r hr
    have hcond : ((termPath t p).all (fun d => decide (d ∈ alphaList)) &&
        r.dfa.accept (r.dfa.run r.dfa.init (termPath t p))) = true :=
      (Bool.and_eq_true _ _).mpr ⟨List.all_eq_true.mpr fun d hd => decide_eq_true (hlang.1 d hd), hlang.2⟩
    rw [ite_of_true hcond] at hrr
    rcases matchTerm_complete (pat := r.lhs) (t := r.lhs.subst sg) rfl with ⟨env, hm⟩
    rw [hm] at hrr; cases hrr

/-- **Corollary 34 Decidable Word Problem (p. 6:14):**
For any fair completion trace `(P0, []) |-* ([], DPCTRS.toPCTRS alphaList R)`, conversion
`PRConv P0 [] s t` is constructively decidable via `decideConvOfConvergent` and
`dpctrsStepFinder`. -/
theorem cor34_decidable_word_problem {F Q : Type} [DecidableEq F]
    {P0 : List (PEq F)} (alphaList : List (Dir F)) (R : List (DPRule F Q))
    (ht : CompletionTrace P0 [] [] (DPCTRS.toPCTRS alphaList R))
    (hfair : FairCompletion P0 [] (DPCTRS.toPCTRS alphaList R)) (s t : Term F) :
    decideConvOfConvergent (cor34_completion_convergent ht hfair).1
        (dpctrsStepFinder alphaList R) s t = true <-> PRConv P0 [] s t :=
  (decideConvOfConvergent_eq_true_iff (cor34_completion_convergent ht hfair).1
    (dpctrsStepFinder alphaList R) s t).trans ((cor34_completion_convergent ht hfair).2 s t).symm

end PNP.AndrianariveloR18
