/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KikuchiAoto21LPOSufficientCompletenessCore
import PNP.KikuchiAoto21GlobalAndLocalDerivation

/-!
# Kikuchi and Aoto (2021): Many-Sorted Local Sufficient Completeness and Concrete Examples
Zero-Mathlib formalization of Section 5 (sort-partitioned local sufficient completeness) and all
six concrete non-terminating TRS examples (Examples 13, 14, 15, 25, 28/35, and Appendix A
Example 36) from Kentaro Kikuchi and Takahito Aoto, *"Simple Derivation Systems for Proving
Sufficient Completeness of Non-Terminating Term Rewriting Systems"*, *41st FSTTCS 2021*, LIPIcs
Vol. 213, Article 49, pp. 49:1-49:15 (`doi:10.4230/LIPIcs.FSTTCS.2021.49`), together with a
kernel-checked counterexample proving the strict necessity of signature condition S4.

## Contents
1. **Section 1 (Paper Section 5):** `SortPartition` (Definition 26, S1-S4), `LocalSCSort`
   (Definition 27), `DerivStepS`, **Lemma 29**, `SrtP` (Definition 30), **Lemma 31**, `WISS`
   (Definition 32), **Lemma 33**, and **Theorem 34** (citing Lemma 29 instead of Lemma 9).
2. **Section 2:** Reusable derivation, monotonicity, well-sortedness, and non-termination helpers.
3. **Section 3:** Strict S4 necessity counterexample refuting both Lemma 31 and Theorem 34.
4. **Sections 4-7:** All six non-terminating examples (`Ex 13/14` `R1, R2`; `Ex 15/25` `R3, R4`;
   `Ex 28/35` `R5`; `Ex 36` `R6`).
-/

set_option autoImplicit false

namespace PNP.KikuchiAoto21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Sort-Partitioned Local Sufficient Completeness (Paper Section 5) -/
/-- A sort partition `S = S_0 uplus S_1` satisfying Definition 26 conditions S1-S4 for `(Sig, R)`. -/
structure SortPartition (Sig : Signature) (R : TRS Sig) : Type where
  -- Boolean classifier encoding the disjoint partition `S = S_0 uplus S_1` (condition S1).
  isS0 : Sig.SortTy -> Bool
  -- Condition S4: every constructor `g in F_0 cap C` has all argument sorts in `S_0`.
  ctor_S0_args :
    forall g : Sig.Sym, isS0 (Sig.resSort g) = true -> IsCtor Sig R g ->
      forall a : Sig.SortTy, List.Mem a (Sig.argSorts g) -> isS0 a = true
/-- Function symbols `F_0 = {f in F | resSort(f) in S_0}` (Definition 26, condition S2). -/
def InF0 {Sig : Signature} {R : TRS Sig} (sp : SortPartition Sig R) (f : Sig.Sym) : Prop :=
  sp.isS0 (Sig.resSort f) = true
/-- Function symbols `F_1 = {f in F | resSort(f) in S_1}` (Definition 26, condition S2). -/
def InF1 {Sig : Signature} {R : TRS Sig} (sp : SortPartition Sig R) (f : Sig.Sym) : Prop :=
  sp.isS0 (Sig.resSort f) = false
/-- Ground terms `T_0 = {tg in T(F) | sort(tg) in S_0}` (Definition 26, condition S3). -/
def InT0 {Sig : Signature} {R : TRS Sig} (sp : SortPartition Sig R) (tg : Term Sig.SortTy Sig.Sym) : Prop :=
  WellSorted Sig tg /\ IsGround tg /\ sp.isS0 (termSort Sig tg) = true
/-- Ground terms `T_1 = {tg in T(F) | sort(tg) in S_1}` (Definition 26, condition S3). -/
def InT1 {Sig : Signature} {R : TRS Sig} (sp : SortPartition Sig R) (tg : Term Sig.SortTy Sig.Sym) : Prop :=
  WellSorted Sig tg /\ IsGround tg /\ sp.isS0 (termSort Sig tg) = false
/-- Local sufficient completeness on `T_0` with respect to sort partition `sp` (Definition 27). -/
def LocalSCSort (Sig : Signature) (R : TRS Sig) (sp : SortPartition Sig R) : Prop :=
  forall tg, InT0 sp tg -> SC Sig R tg
/-- Expansion-allowed symbols `C U F_1` in the Section 5 derivation system. -/
def ExpandSAllowed (Sig : Signature) (R : TRS Sig) (sp : SortPartition Sig R) (f : Sig.Sym) : Prop :=
  IsCtor Sig R f \/ InF1 sp f
/-- Sort-partitioned one-step derivation relation `Gamma ~~>_S Gamma'` (Section 5). -/
abbrev DerivStepS (Sig : Signature) [DecidableEq Sig.SortTy] (R : TRS Sig)
    (sp : SortPartition Sig R) (prec : Sig.Sym -> Sig.Sym -> Prop) : ARS (GuardedSet Sig) :=
  DerivStepGen Sig R prec (ExpandSAllowed Sig R sp)
/-- **Lemma 29 (Kikuchi and Aoto 2021, Section 5):**
If `Gamma ~~>_S Gamma'` and `VP(Gamma)`, then `VP(Gamma')`. -/
theorem lemma29_vp_preserved {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {Gamma Gamma' : GuardedSet Sig} (hvp : VP Sig Gamma) (hstep : DerivStepS Sig R sp prec Gamma Gamma') :
    VP Sig Gamma' := derivStepGen_preserves_vp hvp hstep
/-- Sort-preservation predicate `SrtP(Gamma)` (Definition 30): for every `t | H in Gamma`,
`sort(t) in S_0` and `sort(u) in S_0` for every `u in H`. -/
def SrtP (Sig : Signature) {R : TRS Sig} (sp : SortPartition Sig R) (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    sp.isS0 (termSort Sig gt.term) = true /\ forall u, List.Mem u gt.guard -> sp.isS0 (termSort Sig u) = true
/-- Initial singleton `[initGuarded Sig h xs]` satisfies `SrtP` whenever `h in F_0`. -/
theorem initGuarded_srtP {Sig : Signature} {R : TRS Sig} {sp : SortPartition Sig R}
    {h : Sig.Sym} (hh : InF0 sp h) (xs : List (Var Sig.SortTy)) : SrtP Sig sp [initGuarded Sig h xs] :=
  fun gt hgt => match (mem_cons_iff gt (initGuarded Sig h xs) []).mp hgt with
  | .inl heq => by
    rw [heq]; refine And.intro hh (fun u hu => match (mem_cons_iff u _ []).mp hu with
      | .inl huq => by rw [huq]; exact hh | .inr hnil => False.elim ((mem_nil_iff u).mp hnil))
  | .inr hnil => False.elim ((mem_nil_iff gt).mp hnil)
/-- **Lemma 31 (Kikuchi and Aoto 2021, Section 5):**
If `Gamma ~~>_S Gamma'`, `WellSortedGamma Gamma`, and `SrtP(Gamma)`, then `SrtP(Gamma')`.
The `Decompose` case relies essentially on condition S4 (`sp.ctor_S0_args`). -/
theorem lemma31_srtP_preserved {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {Gamma Gamma' : GuardedSet Sig} (hws : WellSortedGamma Sig Gamma) (hsrt : SrtP Sig sp Gamma)
    (hstep : DerivStepS Sig R sp prec Gamma Gamma') : SrtP Sig sp Gamma' := by
  cases hstep with
  | decompose pre post f ts H hc =>
    have hm0 : List.Mem ({ term := .app f ts, guard := H } : GuardedTerm Sig)
        (pre ++ { term := .app f ts, guard := H } :: post) :=
      (mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post))
    have hgt_ws := (hws _ hm0).1; have hgt_s := hsrt _ hm0
    intro gt hmem; match mem_append3_cases hmem with
    | .inl hp => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr (.inl hm) => match (mem_map_iff _ gt ts).mp hm with
      | .intro ti hti =>
        rw [<- hti.2]
        have harg : List.Mem (termSort Sig ti) (Sig.argSorts f) := by
          rw [<- (wellSorted_app_iff.mp hgt_ws).1]; exact mem_map_of_mem (termSort Sig) hti.1
        exact And.intro (sp.ctor_S0_args f hgt_s.1 hc (termSort Sig ti) harg) hgt_s.2
    | .inr (.inr hpo) => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
  | expand pre post gt0 x branches _ _ hvalid =>
    have hgt0 := hsrt gt0 ((mem_append_iff gt0 pre (gt0 :: post)).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem; match mem_append3_cases hmem with
    | .inl hp => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr (.inl hm) => match (mem_map_iff (expandGuardedBranch gt0 x) gt branches).mp hm with
      | .intro br hbr =>
        rw [<- hbr.2]; have hv := hvalid br.1 br.2 hbr.1
        have hsub_ws := wellSortedSubst_single (u := .app br.1 (br.2.map Term.var))
          hv.2.1 (wellSorted_app_vars br.1 br.2 hv.2.2.1)
        refine And.intro (by change sp.isS0 (termSort Sig (subst _ gt0.term)) = true
                             rw [termSort_subst hsub_ws]; exact hgt0.1) (fun u hu =>
          match (mem_map_iff _ u gt0.guard).mp hu with
          | .intro u0 hu0 => by rw [<- hu0.2, termSort_subst hsub_ws]; exact hgt0.2 u0 hu0.1)
    | .inr (.inr hpo) => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
  | simplify pre post t s H hrew =>
    have hgt := hsrt { term := t, guard := H } ((mem_append_iff _ pre _).mpr (Or.inr (List.Mem.head post)))
    intro gt hmem; match (mem_append_iff gt pre _).mp hmem with
    | .inl hp => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr hr => match (mem_cons_iff gt _ post).mp hr with
      | .inl heq => rw [heq]; exact And.intro (by rw [<- Step.preserves_sort hrew]; exact hgt.1) hgt.2
      | .inr hpo => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
  | delete pre post t H _ _ _ =>
    intro gt hmem; match (mem_append_iff gt pre post).mp hmem with
    | .inl hp => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inl hp))
    | .inr hpo => exact hsrt gt ((mem_append_iff gt pre _).mpr (Or.inr (List.Mem.tail _ hpo)))
/-- Sort-partitioned well-founded induction schema `WIS_S(Gamma)` (Definition 32, equation WIS 4). -/
def WISS (Sig : Signature) (R : TRS Sig) (sp : SortPartition Sig R)
    (prec : Sig.Sym -> Sig.Sym -> Prop) (Gamma : GuardedSet Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    forall sigma_g : Subst Sig.SortTy Sig.Sym,
      WellSortedSubst Sig sigma_g -> GroundOn (guardedVars gt) sigma_g ->
      (forall u, List.Mem u gt.guard ->
        forall wg, InT0 sp wg -> lpoGt prec (subst sigma_g u) wg -> SC Sig R wg) ->
      SC Sig R (subst sigma_g gt.term)
/-- Equivalence between `WISS` and `WISGen` with term guard `sp.isS0 (termSort Sig wg) = true`. -/
theorem wisS_iff_wisGen {Sig : Signature} {R : TRS Sig} {sp : SortPartition Sig R}
    {prec : Sig.Sym -> Sig.Sym -> Prop} {Gamma : GuardedSet Sig} :
    WISS Sig R sp prec Gamma <->
      WISGen Sig R prec (fun _ => True) (fun t => sp.isS0 (termSort Sig t) = true) Gamma :=
  Iff.intro
    (fun h gt hgt s hws hgr _ hbeta =>
      h gt hgt s hws hgr (fun u hu wg hwg hl => hbeta u hu wg hwg.1 hwg.2.1 hwg.2.2 hl))
    (fun h gt hgt s hws hgr hbeta => h gt hgt s hws hgr (fun v _ => onlySyms_true (s v))
      (fun u hu wg hww hwg hs0 hl => hbeta u hu wg (And.intro hww (And.intro hwg hs0)) hl))
/-- **Lemma 33 (Kikuchi and Aoto 2021, Section 5):**
Under a global precedence (`D > C`), if `Gamma ~~>_S Gamma'`, `WellSortedGamma Gamma`,
`VP(Gamma)`, and `SrtP(Gamma)`, then `WIS_S(Gamma')` implies `WIS_S(Gamma)`. -/
theorem lemma33_wisS_backward {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : GlobalPrec Sig R prec) {Gamma Gamma' : GuardedSet Sig}
    (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma) (hsrt : SrtP Sig sp Gamma)
    (hstep : DerivStepS Sig R sp prec Gamma Gamma') (hwis' : WISS Sig R sp prec Gamma') :
    WISS Sig R sp prec Gamma := by
  refine wisS_iff_wisGen.mpr (wisGen_backward hp (fun _ hc => Or.inl hc) (fun _ _ => trivial)
    hws hvp hstep ?_ ?_ (wisS_iff_wisGen.mp hwis'))
  . intro f _ hnotEA _ _; change sp.isS0 (Sig.resSort f) = true
    cases h : sp.isS0 (Sig.resSort f) with | true => rfl | false => exact False.elim (hnotEA (Or.inr h))
  . intro gt hgt sigma_g hws_s; rw [termSort_subst hws_s]; exact (hsrt gt hgt).1
/-- Multi-step backward preservation of `WISS` along `RedStar (DerivStepS Sig R sp prec)`,
explicitly chaining `lemma29_vp_preserved` and `lemma31_srtP_preserved`. -/
theorem lemma33_wisS_backward_star {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : GlobalPrec Sig R prec) {Gamma Gamma' : GuardedSet Sig}
    (hstar : RedStar (DerivStepS Sig R sp prec) Gamma Gamma')
    (hws : WellSortedGamma Sig Gamma) (hvp : VP Sig Gamma) (hsrt : SrtP Sig sp Gamma)
    (hwis' : WISS Sig R sp prec Gamma') : WISS Sig R sp prec Gamma :=
  RedStar.induction_head
    (P := fun G G' => WellSortedGamma Sig G -> VP Sig G -> SrtP Sig sp G ->
      WISS Sig R sp prec G' -> WISS Sig R sp prec G) (fun _ _ _ _ hw => hw)
    (fun hstep _ ih hwsG hvpG hsrtG hwisG' => lemma33_wisS_backward hp hwsG hvpG hsrtG hstep
      (ih (derivStepGen_preserves_wellSorted hwsG hstep) (lemma29_vp_preserved hvpG hstep)
        (lemma31_srtP_preserved hwsG hsrtG hstep) hwisG')) hstar hws hvp hsrt hwis'
/-- **Theorem 34 (Kikuchi and Aoto 2021, Section 5, with Lemma 29 repair):**
Under a sort partition `sp` satisfying S1-S4 and a global precedence (`D > C`), if
`{h(xs) | {h(xs)}} ~~>_S* {}` for every `h in F_0`, then `R` is locally sufficiently complete
on `T_0`. Explicitly invokes `lemma29_vp_preserved` (fixing the paper's Lemma 9 typo). -/
theorem theorem34_local_sufficient_completeness_sort {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : GlobalPrec Sig R prec)
    (hderiv : forall h : Sig.Sym, InF0 sp h ->
      Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStepS Sig R sp prec) [initGuarded Sig h xs] []) : LocalSCSort Sig R sp := by
  intro tg
  refine WellFounded.induction (C := fun t => InT0 sp t -> SC Sig R t) (lpoGt_wf prec hp.wf) tg ?_
  intro t ih hT0; cases t with
  | var v => exact False.elim (not_isGround_var v hT0.2.1)
  | app h ts => match hderiv h hT0.2.2 with
    | .intro xs (.intro hnd (.intro hxs_sorts hstar)) =>
      have hwis := lemma33_wisS_backward_star hp hstar (initGuarded_wellSorted h xs hxs_sorts)
        (initGuarded_vp h xs) (initGuarded_srtP hT0.2.2 xs) (fun gt hgt => False.elim ((mem_nil_iff gt).mp hgt))
      have hinst := ground_app_as_instance h xs ts hnd hxs_sorts hT0.1 hT0.2.1
      have hsc := hwis (initGuarded Sig h xs) (List.Mem.head []) (overrideVars idSubst xs ts)
        hinst.1 hinst.2.1 (fun u hu wg hwg_t0 hlt => match (mem_cons_iff u _ []).mp hu with
          | .inl huq => by rw [huq, hinst.2.2] at hlt; exact ih wg hlt hwg_t0
          | .inr hnil => False.elim ((mem_nil_iff u).mp hnil))
      simp only [initGuarded] at hsc; rw [hinst.2.2] at hsc; exact hsc
/-- Corollary of Theorem 34 requiring explicit derivations only for defined symbols `h in F_0 cap D`. -/
theorem theorem34_of_defined_S0_derivations {Sig : Signature} [DecidableEq Sig.SortTy]
    {R : TRS Sig} {sp : SortPartition Sig R} {prec : Sig.Sym -> Sig.Sym -> Prop}
    (hp : GlobalPrec Sig R prec)
    (hdef : forall h : Sig.Sym, InF0 sp h -> IsDefined Sig R h ->
      Exists fun xs : List (Var Sig.SortTy) =>
        NoDupList xs /\ xs.map Var.sort = Sig.argSorts h /\
        RedStar (DerivStepS Sig R sp prec) [initGuarded Sig h xs] []) : LocalSCSort Sig R sp :=
  theorem34_local_sufficient_completeness_sort hp (fun h hh => by
    by_cases hc : IsCtor Sig R h
    . exact Exists.intro (freshVarsFor (Sig.argSorts h) 0)
        (And.intro (freshVarsFor_nodup _ 0) (And.intro (freshVarsFor_sorts _ 0) (ctor_derives_empty_gen hc _)))
    . exact hdef h hh (Classical.byContradiction hc))

/-! ## Section 2: Reusable Derivation, Monotonicity, and Non-Termination Combinators -/
/-- Compose two one-hole contexts `c` and `d` so `(c.comp d).fill t = c.fill (d.fill t)`. -/
def Context.comp {S F : Type} : Context S F -> Context S F -> Context S F
  | .hole, d => d | .app f pre c post, d => .app f pre (c.comp d) post
/-- Filling a composed context equals nested filling. -/
theorem Context.comp_fill {S F : Type} (c d : Context S F) (t : Term S F) :
    (c.comp d).fill t = c.fill (d.fill t) := by
  induction c with | hole => rfl | app _ _ _ _ ih => simp only [Context.comp, Context.fill, ih]
/-- Iterated parameter sequence `a0, G a0, G (G a0), ...` for parametric self-embedding. -/
def paramArg {S F : Type} (G : Term S F -> Term S F) (a0 : Term S F) : Nat -> Term S F
  | 0 => a0 | n + 1 => G (paramArg G a0 n)
/-- Iterated composed context sequence `[], C(a0), C(a0) o C(G a0), ...`. -/
def paramCtx {S F : Type} (G : Term S F -> Term S F) (C : Term S F -> Context S F)
    (a0 : Term S F) : Nat -> Context S F
  | 0 => .hole | n + 1 => (paramCtx G C a0 n).comp (C (paramArg G a0 n))
/-- Parametric self-embedding criterion for non-termination: `F a -> C(a)[F(G a)]` refutes termination. -/
theorem not_terminating_of_param_embed {Sig : Signature} {R : TRS Sig}
    (P : Term Sig.SortTy Sig.Sym -> Prop) (F G : Term Sig.SortTy Sig.Sym -> Term Sig.SortTy Sig.Sym)
    (C : Term Sig.SortTy Sig.Sym -> Context Sig.SortTy Sig.Sym) (a0 : Term Sig.SortTy Sig.Sym)
    (ha0 : P a0) (hG : forall a, P a -> P (G a))
    (hstep : forall a, P a -> Step Sig R (F a) ((C a).fill (F (G a)))) : Not (Terminating Sig R) := by
  have hP : forall n, P (paramArg G a0 n) := fun n => by
    induction n with | zero => exact ha0 | succ _ ih => exact hG _ ih
  refine fun hterm => noetherian_no_infinite_seq hterm
    (Exists.intro (fun n => (paramCtx G C a0 n).fill (F (paramArg G a0 n))) (fun n => ?_))
  simp only [paramCtx, paramArg, Context.comp_fill]
  exact Step.context (paramCtx G C a0 n) (hstep (paramArg G a0 n) (hP n))
/-- Fixed-context self-embedding criterion for non-termination: `t0 -> c[t0]` refutes termination. -/
theorem not_terminating_of_embed {Sig : Signature} {R : TRS Sig} (c : Context Sig.SortTy Sig.Sym)
    (t0 : Term Sig.SortTy Sig.Sym) (h0 : Step Sig R t0 (c.fill t0)) : Not (Terminating Sig R) :=
  not_terminating_of_param_embed (fun a => a = t0) (fun a => a) (fun a => a) (fun _ => c)
    t0 rfl (fun _ ha => ha) (fun a ha => by rw [ha]; exact h0)
/-- One-step rewriting is monotone under rule-list inclusion `R1 <= R2`. -/
theorem step_mono_rules {Sig : Signature} {R1 R2 : TRS Sig}
    (hsub : forall rl, List.Mem rl R1 -> List.Mem rl R2) {s t : Term Sig.SortTy Sig.Sym}
    (h : Step Sig R1 s t) : Step Sig R2 s t := by
  induction h with
  | root hrl sigma hws => exact Step.root (hsub _ hrl) sigma hws
  | arg f pre post _ ih => exact Step.arg f pre post ih
/-- Non-termination lifts from any sub-TRS `R1 <= R2` to `R2`. -/
theorem not_terminating_mono_rules {Sig : Signature} {R1 R2 : TRS Sig}
    (hsub : forall rl, List.Mem rl R1 -> List.Mem rl R2) (hnt : Not (Terminating Sig R1)) :
    Not (Terminating Sig R2) := fun hterm => hnt (WellFounded.intro (fun t =>
  WellFounded.induction (C := fun x => Acc (fun y x => Step Sig R1 x y) x) hterm t
    (fun x ih => Acc.intro x (fun y hxy => ih y (step_mono_rules hsub hxy)))))
/-- Generalized derivation steps lift monotonically across rule inclusion and identical constructors/EA. -/
theorem derivStepGen_mono {Sig : Signature} [DecidableEq Sig.SortTy] {R1 R2 : TRS Sig}
    {prec : Sig.Sym -> Sig.Sym -> Prop} {EA1 EA2 : Sig.Sym -> Prop}
    (hsub : forall rl, List.Mem rl R1 -> List.Mem rl R2)
    (hctor : forall f, IsCtor Sig R1 f -> IsCtor Sig R2 f) (hea : forall f, EA1 f <-> EA2 f)
    {G G' : GuardedSet Sig} (h : DerivStepGen Sig R1 prec EA1 G G') : DerivStepGen Sig R2 prec EA2 G G' := by
  cases h with
  | decompose pre post f ts H hc => exact DerivStepGen.decompose pre post f ts H (hctor f hc)
  | expand pre post gt x brs hx hcomp hvalid =>
    exact DerivStepGen.expand pre post gt x brs hx (fun f hf hs => hcomp f ((hea f).mpr hf) hs)
      (fun f xs hbr => And.intro ((hea f).mp (hvalid f xs hbr).1) (hvalid f xs hbr).2)
  | simplify pre post t s H hrew => exact DerivStepGen.simplify pre post t s H (step_mono_rules hsub hrew)
  | delete pre post t H u hu hlt => exact DerivStepGen.delete pre post t H u hu hlt
/-- Multi-step derivations lift monotonically across rule inclusion and identical constructors/EA. -/
theorem derivStarGen_mono {Sig : Signature} [DecidableEq Sig.SortTy] {R1 R2 : TRS Sig}
    {prec : Sig.Sym -> Sig.Sym -> Prop} {EA1 EA2 : Sig.Sym -> Prop}
    (hsub : forall rl, List.Mem rl R1 -> List.Mem rl R2)
    (hctor : forall f, IsCtor Sig R1 f -> IsCtor Sig R2 f) (hea : forall f, EA1 f <-> EA2 f)
    {G G' : GuardedSet Sig} (h : RedStar (DerivStepGen Sig R1 prec EA1) G G') :
    RedStar (DerivStepGen Sig R2 prec EA2) G G' := by
  induction h with
  | refl => exact RedStar.refl _ | tail _ hst ih => exact RedStar.tail ih (derivStepGen_mono hsub hctor hea hst)
/-- `DerivStepGen` is closed under appending an arbitrary trailing guarded set `suf`. -/
theorem derivStepGen_append_right {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig}
    {prec : Sig.Sym -> Sig.Sym -> Prop} {EA : Sig.Sym -> Prop} {G G' : GuardedSet Sig}
    (h : DerivStepGen Sig R prec EA G G') (suf : GuardedSet Sig) :
    DerivStepGen Sig R prec EA (G ++ suf) (G' ++ suf) := by
  cases h with
  | decompose pre post f ts H hc =>
    rw [List.append_assoc, List.cons_append, List.append_assoc]
    exact DerivStepGen.decompose pre (post ++ suf) f ts H hc
  | expand pre post gt x brs hx hcomp hvalid =>
    rw [List.append_assoc, List.cons_append, List.append_assoc]
    exact DerivStepGen.expand pre (post ++ suf) gt x brs hx hcomp hvalid
  | simplify pre post t s H hrew =>
    rw [List.append_assoc, List.cons_append, List.append_assoc, List.cons_append]
    exact DerivStepGen.simplify pre (post ++ suf) t s H hrew
  | delete pre post t H u hu hlt =>
    rw [List.append_assoc, List.cons_append, List.append_assoc]
    exact DerivStepGen.delete pre (post ++ suf) t H u hu hlt
/-- Multi-step `DerivStepGen` is closed under appending a trailing guarded set `suf`. -/
theorem derivStarGen_append_right {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig}
    {prec : Sig.Sym -> Sig.Sym -> Prop} {EA : Sig.Sym -> Prop} {G G' : GuardedSet Sig}
    (h : RedStar (DerivStepGen Sig R prec EA) G G') (suf : GuardedSet Sig) :
    RedStar (DerivStepGen Sig R prec EA) (G ++ suf) (G' ++ suf) := by
  induction h with
  | refl => exact RedStar.refl _ | tail _ hst ih => exact RedStar.tail ih (derivStepGen_append_right hst suf)
/-- Branch-splitting combinator: `[g] ~~>* []` and `rest ~~>* []` imply `(g :: rest) ~~>* []`. -/
theorem dCons {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA : Sig.Sym -> Prop} {g : GuardedTerm Sig} {rest : GuardedSet Sig}
    (hg : RedStar (DerivStepGen Sig R prec EA) [g] [])
    (hrest : RedStar (DerivStepGen Sig R prec EA) rest []) : RedStar (DerivStepGen Sig R prec EA) (g :: rest) [] :=
  RedStar.trans (derivStarGen_append_right hg rest) hrest
/-- Singleton `Simplify` combinator: step `[t | H]` to `[s | H]` via `t -> s`. -/
theorem dSimp {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA : Sig.Sym -> Prop} {t s : Term Sig.SortTy Sig.Sym} {H : List (Term Sig.SortTy Sig.Sym)}
    (hrew : Step Sig R t s) (hrest : RedStar (DerivStepGen Sig R prec EA) [{ term := s, guard := H }] []) :
    RedStar (DerivStepGen Sig R prec EA) [{ term := t, guard := H }] [] :=
  RedStar.head (DerivStepGen.simplify [] [] t s H hrew) hrest
/-- Singleton `Decompose` combinator for nullary constructor constants `f()`. -/
theorem dDecomp0 {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA : Sig.Sym -> Prop} {f : Sig.Sym} {H : List (Term Sig.SortTy Sig.Sym)} (hc : IsCtor Sig R f) :
    RedStar (DerivStepGen Sig R prec EA) [{ term := .app f [], guard := H }] [] :=
  RedStar.single (DerivStepGen.decompose [] [] f [] H hc)
/-- Singleton `Decompose` combinator for unary constructor applications `f(t1)`. -/
theorem dDecomp1 {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA : Sig.Sym -> Prop} {f : Sig.Sym} {t1 : Term Sig.SortTy Sig.Sym} {H : List (Term Sig.SortTy Sig.Sym)}
    (hc : IsCtor Sig R f) (hrest : RedStar (DerivStepGen Sig R prec EA) [{ term := t1, guard := H }] []) :
    RedStar (DerivStepGen Sig R prec EA) [{ term := .app f [t1], guard := H }] [] :=
  RedStar.head (DerivStepGen.decompose [] [] f [t1] H hc) hrest
/-- Singleton `Delete` combinator against a singleton guard `[u]`. -/
theorem dDel0 {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA : Sig.Sym -> Prop} {t u : Term Sig.SortTy Sig.Sym} (hlt : lpoGt prec u t) :
    RedStar (DerivStepGen Sig R prec EA) [{ term := t, guard := [u] }] [] :=
  RedStar.single (DerivStepGen.delete [] [] t [u] u (List.Mem.head []) hlt)
/-- Singleton `Expand` combinator producing `branches.map (expandGuardedBranch gt x)`. -/
theorem dExp {Sig : Signature} [DecidableEq Sig.SortTy] {R : TRS Sig} {prec : Sig.Sym -> Sig.Sym -> Prop}
    {EA : Sig.Sym -> Prop} {gt : GuardedTerm Sig} {x : Var Sig.SortTy} (branches : List (ExpandBranch Sig))
    (hx : List.Mem x (termVars gt.term))
    (hcomp : forall f, EA f -> Sig.resSort f = x.sort -> Exists fun xs => List.Mem (f, xs) branches)
    (hvalid : forall f xs, List.Mem (f, xs) branches -> ExpandBranchValid Sig EA gt x f xs)
    (hrest : RedStar (DerivStepGen Sig R prec EA) (branches.map (expandGuardedBranch gt x)) []) :
    RedStar (DerivStepGen Sig R prec EA) [gt] [] :=
  RedStar.head (by simpa only [List.nil_append, List.append_nil] using
    (DerivStepGen.expand (R := R) (prec := prec) (ExpandAllowed := EA) [] [] gt x branches hx hcomp hvalid)) hrest
/-- Helper instantiating `Step.root` with explicit definitional LHS/RHS equalities. -/
theorem stepRoot {Sig : Signature} {R : TRS Sig} {rl : Rule Sig} (hrl : List.Mem rl R)
    (sigma : Subst Sig.SortTy Sig.Sym) (hws : WellSortedSubst Sig sigma)
    {s t : Term Sig.SortTy Sig.Sym} (hs : subst sigma rl.lhs = s) (ht : subst sigma rl.rhs = t) :
    Step Sig R s t := by rw [<- hs, <- ht]; exact Step.root hrl sigma hws
/-- Rank-induced `GlobalPrec` builder for any `Nat`-valued symbol ranking satisfying `D > C`. -/
theorem globalPrec_of_rank {Sig : Signature} {R : TRS Sig} (rank : Sig.Sym -> Nat)
    (hdc : forall a b, IsDefined Sig R a -> IsCtor Sig R b -> rank b < rank a) :
    GlobalPrec Sig R (fun a b => rank b < rank a) :=
  { irrefl := fun a => Nat.lt_irrefl (rank a), trans := fun _ _ _ h1 h2 => Nat.lt_trans h2 h1
    wf := InvImage.wf rank Nat.lt_wfRel.wf, def_gt_ctor := hdc }
/-- Builder for rewrite rules with ground right-hand side (`termVars rhs = []`). -/
def mkRuleG {Sig : Signature} (lhs rhs : Term Sig.SortTy Sig.Sym) (hnv : Not (IsVar lhs))
    (hl : WellSorted Sig lhs) (hr : WellSorted Sig rhs) (hs : termSort Sig lhs = termSort Sig rhs)
    (hgr : termVars rhs = []) : Rule Sig :=
  { lhs := lhs, rhs := rhs, lhs_nonvar := hnv, lhs_ws := hl, rhs_ws := hr, sort_eq := hs
    vars_subset := fun v hv => by rw [hgr] at hv; exact False.elim ((mem_nil_iff v).mp hv) }
/-- Polymorphic well-sortedness helper for nullary applications. -/
theorem ws0 {Sig : Signature} (f : Sig.Sym) (hf : [] = Sig.argSorts f) : WellSorted Sig (.app f []) :=
  WellSorted.app f [] hf (fun _ m => False.elim ((mem_nil_iff _).mp m))
/-- Polymorphic well-sortedness helper for unary applications. -/
theorem ws1 {Sig : Signature} (f : Sig.Sym) {a : Term Sig.SortTy Sig.Sym}
    (hf : [termSort Sig a] = Sig.argSorts f) (ha : WellSorted Sig a) : WellSorted Sig (.app f [a]) :=
  WellSorted.app f [a] hf (fun u hu => match (mem_cons_iff u a []).mp hu with
    | .inl h => by rw [h]; exact ha | .inr hn => False.elim ((mem_nil_iff u).mp hn))
/-- Polymorphic well-sortedness helper for binary applications. -/
theorem ws2 {Sig : Signature} (f : Sig.Sym) {a b : Term Sig.SortTy Sig.Sym}
    (hf : [termSort Sig a, termSort Sig b] = Sig.argSorts f)
    (ha : WellSorted Sig a) (hb : WellSorted Sig b) : WellSorted Sig (.app f [a, b]) :=
  WellSorted.app f [a, b] hf (fun u hu => match (mem_cons_iff u a [b]).mp hu with
    | .inl h => by rw [h]; exact ha
    | .inr h2 => match (mem_cons_iff u b []).mp h2 with
      | .inl h => by rw [h]; exact hb | .inr hn => False.elim ((mem_nil_iff u).mp hn))
/-- Polymorphic well-sortedness helper for ternary applications. -/
theorem ws3 {Sig : Signature} (f : Sig.Sym) {a b c : Term Sig.SortTy Sig.Sym}
    (hf : [termSort Sig a, termSort Sig b, termSort Sig c] = Sig.argSorts f)
    (ha : WellSorted Sig a) (hb : WellSorted Sig b) (hc : WellSorted Sig c) : WellSorted Sig (.app f [a, b, c]) :=
  WellSorted.app f [a, b, c] hf (fun u hu => match (mem_cons_iff u a [b, c]).mp hu with
    | .inl h => by rw [h]; exact ha
    | .inr h2 => match (mem_cons_iff u b [c]).mp h2 with
      | .inl h => by rw [h]; exact hb
      | .inr h3 => match (mem_cons_iff u c []).mp h3 with
        | .inl h => by rw [h]; exact hc | .inr hn => False.elim ((mem_nil_iff u).mp hn))
/-- Constant well-sorted substitution on any single-sort signature. -/
theorem wsSubU1 {Sig : Signature} (hU : forall a b : Sig.SortTy, a = b) {t0 : Term Sig.SortTy Sig.Sym}
    (ht0 : WellSorted Sig t0) : WellSortedSubst Sig (fun _ => t0) := fun _ => And.intro (hU _ _) ht0
/-- Two-variable well-sorted substitution `0 |-> t0, _ |-> t1` on any single-sort signature. -/
theorem wsSubU2 {Sig : Signature} (hU : forall a b : Sig.SortTy, a = b) {t0 t1 : Term Sig.SortTy Sig.Sym}
    (ht0 : WellSorted Sig t0) (ht1 : WellSorted Sig t1) :
    WellSortedSubst Sig (fun v => match v with | .mk 0 _ => t0 | .mk (_ + 1) _ => t1) := fun v =>
  match v with | .mk 0 _ => And.intro (hU _ _) ht0 | .mk (_ + 1) _ => And.intro (hU _ _) ht1
/-- Three-variable well-sorted substitution `0 |-> t0, 1 |-> t1, _ |-> t2` on any single-sort signature. -/
theorem wsSubU3 {Sig : Signature} (hU : forall a b : Sig.SortTy, a = b) {t0 t1 t2 : Term Sig.SortTy Sig.Sym}
    (ht0 : WellSorted Sig t0) (ht1 : WellSorted Sig t1) (ht2 : WellSorted Sig t2) :
    WellSortedSubst Sig (fun v => match v with | .mk 0 _ => t0 | .mk 1 _ => t1 | .mk (_ + 2) _ => t2) := fun v =>
  match v with
  | .mk 0 _ => And.intro (hU _ _) ht0 | .mk 1 _ => And.intro (hU _ _) ht1 | .mk (_ + 2) _ => And.intro (hU _ _) ht2
/-- `NoDupList` helper for a singleton list. -/
theorem noDup1 {a : Type} (x : a) : NoDupList [x] := NoDupList.cons (fun m => (mem_nil_iff x).mp m) NoDupList.nil
/-- `NoDupList` helper for a pair of distinct elements. -/
theorem noDup2 {a : Type} {x y : a} (hne : Not (x = y)) : NoDupList [x, y] :=
  NoDupList.cons (fun hm => match (mem_cons_iff x y []).mp hm with
    | .inl h => hne h | .inr hn => (mem_nil_iff x).mp hn) (noDup1 y)
/-- `NoDupList` helper for a triple of pairwise distinct elements. -/
theorem noDup3 {a : Type} {x y z : a} (hxy : Not (x = y)) (hxz : Not (x = z)) (hyz : Not (y = z)) :
    NoDupList [x, y, z] :=
  NoDupList.cons (fun hm => match (mem_cons_iff x y [z]).mp hm with
    | .inl h => hxy h
    | .inr hm2 => match (mem_cons_iff x z []).mp hm2 with | .inl h => hxz h | .inr hn => (mem_nil_iff x).mp hn)
    (noDup2 hyz)
/-- Splitting helper for a two-element list `[a, b] = pre ++ u :: post`. -/
theorem list_pair_split {t : Type} {a b u : t} {pre post : List t} (h : [a, b] = pre ++ u :: post) :
    (pre = [] /\ u = a /\ post = [b]) \/ (pre = [a] /\ u = b /\ post = []) := by
  cases pre with
  | nil => simp only [List.nil_append] at h
           exact Or.inl (And.intro rfl (And.intro (List.cons.inj h).1.symm (List.cons.inj h).2.symm))
  | cons p1 rest => cases rest with
    | nil => simp only [List.cons_append, List.nil_append] at h
             have h1 := List.cons.inj h; have h2 := List.cons.inj h1.2
             exact Or.inr (And.intro (by rw [h1.1]) (And.intro h2.1.symm h2.2.symm))
    | cons _ _ => have hlen := congrArg List.length h
                  simp only [List.length_cons, List.length_append, List.length_nil] at hlen; omega
/-- Decidable Boolean list membership helper. -/
def listMemB {a : Type} [DecidableEq a] (x : a) : List a -> Bool
  | [] => false | y :: ys => if x = y then true else listMemB x ys
/-- `listMemB x xs = true` implies `List.Mem x xs`. -/
theorem mem_of_listMemB_true {a : Type} [DecidableEq a] {x : a} {xs : List a}
    (h : listMemB x xs = true) : List.Mem x xs := by
  induction xs with | nil => cases h | cons y ys ih =>
    simp only [listMemB] at h; by_cases hxy : x = y
    . subst hxy; exact List.Mem.head ys
    . simp only [hxy, ite_false] at h; exact List.Mem.tail y (ih h)
/-- `listMemB x xs = false` implies `Not (List.Mem x xs)`. -/
theorem notMem_of_listMemB_false {a : Type} [DecidableEq a] {x : a} {xs : List a}
    (h : listMemB x xs = false) : Not (List.Mem x xs) := by
  induction xs with | nil => intro hm; exact (mem_nil_iff x).mp hm | cons y ys ih =>
    intro hm; simp only [listMemB] at h; by_cases hxy : x = y
    . simp only [hxy, ite_true] at h; cases h
    . simp only [hxy, ite_false] at h
      cases (mem_cons_iff x y ys).mp hm with | inl heq => exact hxy heq | inr htl => exact ih h htl
/-- Boolean list-inclusion check `xs <= ys`. -/
def listSubB {a : Type} [DecidableEq a] : List a -> List a -> Bool
  | [], _ => true | x :: xs, ys => if listMemB x ys then listSubB xs ys else false
/-- `listSubB xs ys = true` implies `forall v, List.Mem v xs -> List.Mem v ys`. -/
theorem subset_of_listSubB {a : Type} [DecidableEq a] {xs ys : List a}
    (h : listSubB xs ys = true) : forall v, List.Mem v xs -> List.Mem v ys := by
  induction xs with | nil => intro v hv; exact False.elim ((mem_nil_iff v).mp hv) | cons x xs ih =>
    intro v hv; simp only [listSubB] at h; cases hx : listMemB x ys with
    | false => simp only [hx, Bool.false_eq_true, ite_false] at h
    | true => simp only [hx, ite_true] at h
              cases (mem_cons_iff v x xs).mp hv with
              | inl heq => subst heq; exact mem_of_listMemB_true hx | inr htl => exact ih h v htl
/-- Nullary `ExpandBranchValid` helper. -/
theorem brValid0 {Sig : Signature} {EA : Sig.Sym -> Prop} {gt : GuardedTerm Sig} {x : Var Sig.SortTy}
    {f : Sig.Sym} (hEA : EA f) (hres : Sig.resSort f = x.sort) (harg : [] = Sig.argSorts f) :
    ExpandBranchValid Sig EA gt x f [] :=
  And.intro hEA (And.intro hres (And.intro harg (And.intro NoDupList.nil
    (fun _ m => False.elim ((mem_nil_iff _).mp m)))))
/-- Unary `ExpandBranchValid` helper. -/
theorem brValid1 {Sig : Signature} {EA : Sig.Sym -> Prop} {gt : GuardedTerm Sig} {x y : Var Sig.SortTy}
    {f : Sig.Sym} (hEA : EA f) (hres : Sig.resSort f = x.sort) (harg : [y.sort] = Sig.argSorts f)
    (hy : Not (List.Mem y (guardedVars gt))) : ExpandBranchValid Sig EA gt x f [y] :=
  And.intro hEA (And.intro hres (And.intro harg (And.intro (noDup1 y) (fun v hv =>
    match (mem_cons_iff v y []).mp hv with
    | .inl heq => by rw [heq]; exact hy | .inr hn => False.elim ((mem_nil_iff v).mp hn)))))

/-! ## Section 3: Strict Necessity of Signature Condition S4 (Counterexample E3) -/
/-- Two-sort carrier `{sN, sL}` for the S4-necessity counterexample (`S_0 = {sN}`, `S_1 = {sL}`). -/
inductive E3Sort : Type where | sN : E3Sort | sL : E3Sort deriving DecidableEq
/-- Three-symbol carrier `{z0, box, fromS}` for the S4-necessity counterexample. -/
inductive E3Sym : Type where | z0 : E3Sym | box : E3Sym | fromS : E3Sym deriving DecidableEq
/-- Signature with `z0 : sN`, `box : sL -> sN` (violating S4), and `fromS : sN -> sL`. -/
def e3Sig : Signature :=
  { SortTy := E3Sort, Sym := E3Sym
    argSorts := fun sym => match sym with | .z0 => [] | .box => [.sL] | .fromS => [.sN]
    resSort := fun sym => match sym with | .z0 => .sN | .box => .sN | .fromS => .sL }
/-- Decidable sort equality instance for `e3Sig`. -/
instance : DecidableEq e3Sig.SortTy := inferInstanceAs (DecidableEq E3Sort)
/-- Sort classifier `S_0 = {sN}`, `S_1 = {sL}` without S4 enforcement. -/
def e3IsS0 : E3Sort -> Bool | .sN => true | .sL => false
/-- Looping rule `fromS(x) -> fromS(x)` making `fromS` defined while `z0` and `box` are constructors. -/
def e3Rule : Rule e3Sig :=
  { lhs := .app .fromS [.var (Var.mk 0 .sN)], rhs := .app .fromS [.var (Var.mk 0 .sN)]
    lhs_nonvar := fun h => h, sort_eq := rfl, vars_subset := fun _ h => h
    lhs_ws := wellSorted_app_vars (Sig := e3Sig) E3Sym.fromS [Var.mk 0 .sN] rfl
    rhs_ws := wellSorted_app_vars (Sig := e3Sig) E3Sym.fromS [Var.mk 0 .sN] rfl }
/-- Single-rule TRS `[fromS(x) -> fromS(x)]` for the S4 counterexample. -/
def e3TRS : TRS e3Sig := [e3Rule]
/-- Rank for `e3TRS`: `fromS > z0, box`. -/
def e3Rank : E3Sym -> Nat | .z0 | .box => 0 | .fromS => 1
/-- Precedence `fromS > z0, box` satisfying full `GlobalPrec` (`D > C`). -/
abbrev e3Prec (a b : E3Sym) : Prop := e3Rank b < e3Rank a
/-- Raw S4-free expansion predicate `C U F_1` on `e3TRS`. -/
def e3ExpandAllowed (f : E3Sym) : Prop := IsCtor e3Sig e3TRS f \/ e3IsS0 (e3Sig.resSort f) = false
/-- Raw S4-free derivation step relation on `e3TRS`. -/
abbrev e3DerivStep : ARS (GuardedSet e3Sig) := DerivStepGen e3Sig e3TRS e3Prec e3ExpandAllowed
/-- Raw `SrtP` predicate for `e3IsS0` without assuming S4. -/
def e3SrtP (Gamma : GuardedSet e3Sig) : Prop :=
  forall gt, List.Mem gt Gamma ->
    e3IsS0 (termSort e3Sig gt.term) = true /\ forall u, List.Mem u gt.guard -> e3IsS0 (termSort e3Sig u) = true
/-- Raw `T_0` membership for `e3IsS0` without assuming S4. -/
def e3InT0 (tg : Term E3Sort E3Sym) : Prop :=
  WellSorted e3Sig tg /\ IsGround tg /\ e3IsS0 (termSort e3Sig tg) = true
/-- **Strict S4 Necessity Counterexample (Refutes Both Lemma 31 and Theorem 34):**
Dropping condition S4 allows constructor `box : sL -> sN` in `F_0 cap C` with `sL in S_1` and
defined looping symbol `fromS : sN -> sL`, refuting both Lemma 31 (`Decompose` breaks `SrtP`)
and Theorem 34 (every `h in F_0` derives `[]`, yet `box(fromS(z0)) in T_0` is not SC). -/
theorem counterexample_KA21_E3_drop_S4_refutes_lemma31_and_theorem34 :
    let y : Var E3Sort := Var.mk 0 .sL
    let G0 : GuardedSet e3Sig := [initGuarded e3Sig .box [y]]
    let G1 : GuardedSet e3Sig := [{ term := .var y, guard := [.app .box [.var y]] }]
    let bad : Term E3Sort E3Sym := .app .box [.app .fromS [.app .z0 []]]
    GlobalPrec e3Sig e3TRS e3Prec /\
    Not (Exists fun sp : SortPartition e3Sig e3TRS => sp.isS0 = e3IsS0) /\
    WellSortedGamma e3Sig G0 /\ e3SrtP G0 /\ e3DerivStep G0 G1 /\ Not (e3SrtP G1) /\
    (forall h : E3Sym, e3IsS0 (e3Sig.resSort h) = true ->
      Exists fun xs : List (Var E3Sort) => NoDupList xs /\ xs.map Var.sort = e3Sig.argSorts h /\
        RedStar e3DerivStep [initGuarded e3Sig h xs] []) /\
    e3InT0 bad /\ Not (SC e3Sig e3TRS bad) /\ Not (forall tg, e3InT0 tg -> SC e3Sig e3TRS tg) := by
  intro y G0 G1 bad
  have hdef_from : IsDefined e3Sig e3TRS .fromS := Exists.intro e3Rule (And.intro (List.Mem.head []) rfl)
  have hc_z0 : IsCtor e3Sig e3TRS .z0 := fun h => match h with
    | .intro rl hrl => match (mem_cons_iff rl e3Rule []).mp hrl.1 with
      | .inl heq => by rw [heq] at hrl; cases hrl.2 | .inr hn => (mem_nil_iff rl).mp hn
  have hc_box : IsCtor e3Sig e3TRS .box := fun h => match h with
    | .intro rl hrl => match (mem_cons_iff rl e3Rule []).mp hrl.1 with
      | .inl heq => by rw [heq] at hrl; cases hrl.2 | .inr hn => (mem_nil_iff rl).mp hn
  have hgp : GlobalPrec e3Sig e3TRS e3Prec := globalPrec_of_rank (Sig := e3Sig) e3Rank (fun f g hf hg => by
    have hff : f = E3Sym.fromS := match hf with
      | .intro rl hrl => match (mem_cons_iff rl e3Rule []).mp hrl.1 with
        | .inl heq => by rw [heq] at hrl; exact (Option.some.inj hrl.2).symm
        | .inr hn => False.elim ((mem_nil_iff rl).mp hn)
    subst hff; cases g with | z0 | box => simp [e3Rank] | fromS => exact False.elim (hg hdef_from))
  have hno_sp : Not (Exists fun sp : SortPartition e3Sig e3TRS => sp.isS0 = e3IsS0) := fun h => by
    match h with
    | .intro sp hsp =>
      have hbad := sp.ctor_S0_args .box (by rw [hsp]; rfl) hc_box .sL (List.Mem.head [])
      rw [hsp] at hbad; cases hbad
  have hws0 : WellSortedGamma e3Sig G0 := initGuarded_wellSorted (Sig := e3Sig) .box [y] rfl
  have hsrt0 : e3SrtP G0 := fun gt hgt => match (mem_cons_iff gt _ []).mp hgt with
    | .inl heq => by rw [heq]; exact And.intro rfl (fun u hu => match (mem_cons_iff u _ []).mp hu with
        | .inl huq => by rw [huq]; rfl | .inr hn => False.elim ((mem_nil_iff u).mp hn))
    | .inr hn => False.elim ((mem_nil_iff gt).mp hn)
  have hstep01 : e3DerivStep G0 G1 := DerivStepGen.decompose (Sig := e3Sig) (R := e3TRS) (prec := e3Prec)
    (ExpandAllowed := e3ExpandAllowed) [] [] E3Sym.box [.var y] [.app E3Sym.box [.var y]] hc_box
  have hnot_srt1 : Not (e3SrtP G1) := fun h => by
    have hbad := (h { term := .var y, guard := [.app .box [.var y]] } (List.Mem.head [])).1; cases hbad
  have hall_f0 : forall h : E3Sym, e3IsS0 (e3Sig.resSort h) = true ->
      Exists fun xs : List (Var E3Sort) => NoDupList xs /\ xs.map Var.sort = e3Sig.argSorts h /\
        RedStar e3DerivStep [initGuarded e3Sig h xs] [] := fun h hh => by
    cases h with
    | z0 => exact Exists.intro [] (And.intro NoDupList.nil (And.intro rfl (ctor_derives_empty_gen hc_z0 [])))
    | box => exact Exists.intro [y] (And.intro (noDup1 y) (And.intro rfl (ctor_derives_empty_gen hc_box [y])))
    | fromS => cases hh
  have hbad_t0 : e3InT0 bad :=
    And.intro (ws1 (Sig := e3Sig) E3Sym.box rfl (ws1 (Sig := e3Sig) E3Sym.fromS rfl (ws0 (Sig := e3Sig) E3Sym.z0 rfl)))
      (And.intro rfl rfl)
  have hnf_z0 : IsNormalForm (Step e3Sig e3TRS) (.app .z0 []) := fun u hu => match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) =>
      match (mem_cons_iff rl e3Rule []).mp hrl with
      | .inl heq => by rw [heq] at hs; cases hs | .inr hn => (mem_nil_iff rl).mp hn
    | .inr (.intro _ (.intro pre (.intro _ (.intro _ (.intro _ (.intro hs _)))))) => by cases pre <;> cases hs
  have hstep_fz0 : forall u, Step e3Sig e3TRS (.app .fromS [.app .z0 []]) u -> u = .app .fromS [.app .z0 []] :=
    fun u hu => match step_cases hu with
      | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs ht))))) =>
        match (mem_cons_iff rl e3Rule []).mp hrl with
        | .inl heq => by rw [heq] at hs ht; exact ht.trans hs.symm | .inr hn => False.elim ((mem_nil_iff rl).mp hn)
      | .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro _ hsub))))))) => by
        have hsp := e2_singleton_split (Term.app.inj hs).2; rw [<- hsp.2.2] at hsub; exact False.elim (hnf_z0 b hsub)
  have hstep_bad : forall u, Step e3Sig e3TRS bad u -> u = bad := fun u hu => match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) =>
      match (mem_cons_iff rl e3Rule []).mp hrl with
      | .inl heq => by rw [heq] at hs; simp only [bad, e3Rule, subst, substList] at hs; cases hs
      | .inr hn => False.elim ((mem_nil_iff rl).mp hn)
    | .inr (.intro f (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro ht hsub))))))) => by
      have hf := (Term.app.inj hs).1; subst hf; have hsp := e2_singleton_split (Term.app.inj hs).2
      rw [hsp.1, hsp.2.1] at ht; rw [<- hsp.2.2] at hsub; rw [ht, hstep_fz0 b hsub]; rfl
  have hstar_bad : forall u, RedStar (Step e3Sig e3TRS) bad u -> u = bad := fun u hu => by
    induction hu with | refl => rfl | tail _ hst ih => rw [ih] at hst; exact hstep_bad _ hst
  have hnot_sc : Not (SC e3Sig e3TRS bad) := fun hsc => match hsc with
    | .intro sg hsg => by
      rw [hstar_bad sg hsg.2.2] at hsg
      exact (onlySyms_app_iff.mp ((onlySyms_app_iff.mp hsg.2.1).2
        (.app .fromS [.app .z0 []]) (List.Mem.head []))).1 hdef_from
  exact And.intro hgp (And.intro hno_sp (And.intro hws0 (And.intro hsrt0 (And.intro hstep01
    (And.intro hnot_srt1 (And.intro hall_f0 (And.intro hbad_t0
      (And.intro hnot_sc (fun hall => hnot_sc (hall bad hbad_t0))))))))))

/-! ## Section 4: Examples 13 and 14 (Boolean TRSs R1 and R2, Figures 2 and 3) -/
/-- Function symbols for Boolean TRSs `R1` and `R2` (Examples 13 and 14). -/
inductive B1Sym : Type where | andB : B1Sym | orB : B1Sym | notB : B1Sym | b0 : B1Sym | b1 : B1Sym deriving DecidableEq
/-- Single-sort signature `S = {B}` for Examples 13 and 14. -/
def b1Sig : Signature :=
  { SortTy := Unit, Sym := B1Sym
    argSorts := fun f => match f with | .andB | .orB => [(), ()] | .notB => [()] | .b0 | .b1 => []
    resSort := fun _ => () }
/-- Decidable sort equality instance for `b1Sig`. -/
instance : DecidableEq b1Sig.SortTy := inferInstanceAs (DecidableEq Unit)
/-- Constant `0` in `b1Sig`. -/
abbrev tB0 : Term Unit B1Sym := .app .b0 []
/-- Constant `1` in `b1Sig`. -/
abbrev tB1 : Term Unit B1Sym := .app .b1 []
/-- Unary `not` application in `b1Sig`. -/
abbrev tNot (t : Term Unit B1Sym) : Term Unit B1Sym := .app .notB [t]
/-- Binary `and` application in `b1Sig`. -/
abbrev tAnd (a b : Term Unit B1Sym) : Term Unit B1Sym := .app .andB [a, b]
/-- Binary `or` application in `b1Sig`. -/
abbrev tOr (a b : Term Unit B1Sym) : Term Unit B1Sym := .app .orB [a, b]
/-- Rule (1) of `R1`: `and(1, x) -> x`. -/
def r1Rule1 : Rule b1Sig :=
  { lhs := tAnd tB1 (.var (uvar 0)), rhs := .var (uvar 0), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws2 (Sig := b1Sig) B1Sym.andB rfl (ws0 (Sig := b1Sig) B1Sym.b1 rfl) (WellSorted.var _)
    rhs_ws := WellSorted.var _, vars_subset := fun _ h => h }
/-- Rule (2) of `R1`/`R2`: `and(0, x) -> 0`. -/
def r1Rule2 : Rule b1Sig :=
  mkRuleG (tAnd tB0 (.var (uvar 0))) tB0 (fun h => h)
    (ws2 (Sig := b1Sig) B1Sym.andB rfl (ws0 (Sig := b1Sig) B1Sym.b0 rfl) (WellSorted.var _))
    (ws0 (Sig := b1Sig) B1Sym.b0 rfl) rfl rfl
/-- Rule (3) of `R1`/`R2`: `or(1, x) -> 1`. -/
def r1Rule3 : Rule b1Sig :=
  mkRuleG (tOr tB1 (.var (uvar 0))) tB1 (fun h => h)
    (ws2 (Sig := b1Sig) B1Sym.orB rfl (ws0 (Sig := b1Sig) B1Sym.b1 rfl) (WellSorted.var _))
    (ws0 (Sig := b1Sig) B1Sym.b1 rfl) rfl rfl
/-- Rule (4) of `R1`/`R2`: `or(0, x) -> x`. -/
def r1Rule4 : Rule b1Sig :=
  { lhs := tOr tB0 (.var (uvar 0)), rhs := .var (uvar 0), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws2 (Sig := b1Sig) B1Sym.orB rfl (ws0 (Sig := b1Sig) B1Sym.b0 rfl) (WellSorted.var _)
    rhs_ws := WellSorted.var _, vars_subset := fun _ h => h }
/-- Rule (5) of `R1`/`R2`: `and(1, x) -> not(not(and(1, x)))`. -/
def r1Rule5 : Rule b1Sig :=
  { lhs := tAnd tB1 (.var (uvar 0)), rhs := tNot (tNot (tAnd tB1 (.var (uvar 0)))), lhs_nonvar := fun h => h
    sort_eq := rfl, lhs_ws := ws2 (Sig := b1Sig) B1Sym.andB rfl (ws0 (Sig := b1Sig) B1Sym.b1 rfl) (WellSorted.var _)
    rhs_ws := ws1 (Sig := b1Sig) B1Sym.notB rfl (ws1 (Sig := b1Sig) B1Sym.notB rfl
      (ws2 (Sig := b1Sig) B1Sym.andB rfl (ws0 (Sig := b1Sig) B1Sym.b1 rfl) (WellSorted.var _)))
    vars_subset := fun _ h => by simpa [termVars, termListVars] using h }
/-- Rule (6) of `R1`/`R2`: `not(1) -> 0`. -/
def r1Rule6 : Rule b1Sig :=
  mkRuleG (tNot tB1) tB0 (fun h => h) (ws1 (Sig := b1Sig) B1Sym.notB rfl (ws0 (Sig := b1Sig) B1Sym.b1 rfl))
    (ws0 (Sig := b1Sig) B1Sym.b0 rfl) rfl rfl
/-- Rule (7) of `R1`/`R2`: `not(0) -> 1`. -/
def r1Rule7 : Rule b1Sig :=
  mkRuleG (tNot tB0) tB1 (fun h => h) (ws1 (Sig := b1Sig) B1Sym.notB rfl (ws0 (Sig := b1Sig) B1Sym.b0 rfl))
    (ws0 (Sig := b1Sig) B1Sym.b1 rfl) rfl rfl
/-- Rule (8) of `R1`/`R2`: `not(and(x, y)) -> or(not(x), not(y))`. -/
def r1Rule8 : Rule b1Sig :=
  { lhs := tNot (tAnd (.var (uvar 0)) (.var (uvar 1)))
    rhs := tOr (tNot (.var (uvar 0))) (tNot (.var (uvar 1))), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws1 (Sig := b1Sig) B1Sym.notB rfl
      (ws2 (Sig := b1Sig) B1Sym.andB rfl (WellSorted.var _) (WellSorted.var _))
    rhs_ws := ws2 (Sig := b1Sig) B1Sym.orB rfl (ws1 (Sig := b1Sig) B1Sym.notB rfl (WellSorted.var _))
      (ws1 (Sig := b1Sig) B1Sym.notB rfl (WellSorted.var _))
    vars_subset := fun _ h => by simpa [termVars, termListVars] using h }
/-- TRS `R2` of Example 14 (obtained from `R1` by omitting rule (1)). -/
def ex14TRS : TRS b1Sig := [r1Rule2, r1Rule3, r1Rule4, r1Rule5, r1Rule6, r1Rule7, r1Rule8]
/-- TRS `R1` of Example 13 (`r1Rule1 :: ex14TRS`). -/
def ex13TRS : TRS b1Sig := r1Rule1 :: ex14TRS
/-- Precedence rank for `R1` and `R2`: `and, or, not > 0, 1`. -/
def b1Rank : B1Sym -> Nat | .b0 | .b1 => 0 | .andB | .orB | .notB => 1
/-- Global precedence `b1Prec a b := b1Rank b < b1Rank a` for Examples 13 and 14. -/
abbrev b1Prec (a b : B1Sym) : Prop := b1Rank b < b1Rank a
/-- Constructors of `R2` are `{b0, b1}`. -/
theorem ex14_isCtor_iff (f : B1Sym) : IsCtor b1Sig ex14TRS f <-> (f = .b0 \/ f = .b1) := by
  have hd_and : IsDefined b1Sig ex14TRS .andB := Exists.intro r1Rule2 (And.intro (by simp [ex14TRS]) rfl)
  have hd_or : IsDefined b1Sig ex14TRS .orB := Exists.intro r1Rule3 (And.intro (by simp [ex14TRS]) rfl)
  have hd_not : IsDefined b1Sig ex14TRS .notB := Exists.intro r1Rule6 (And.intro (by simp [ex14TRS]) rfl)
  constructor
  . intro hc; cases f with
    | b0 => exact Or.inl rfl | b1 => exact Or.inr rfl
    | andB => exact False.elim (hc hd_and) | orB => exact False.elim (hc hd_or) | notB => exact False.elim (hc hd_not)
  . intro h hd; match hd with
    | .intro rl hrl =>
      simp only [ex14TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases h with rfl | rfl <;> rcases hrl.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrl.2
/-- Constructors of `R1` coincide with constructors of `R2` (`{b0, b1}`). -/
theorem ex13_isCtor_iff (f : B1Sym) : IsCtor b1Sig ex13TRS f <-> IsCtor b1Sig ex14TRS f := by
  rw [ex14_isCtor_iff]
  constructor
  . intro hc; exact (ex14_isCtor_iff f).mp (fun hd => hc (match hd with
      | .intro rl hrl => Exists.intro rl (And.intro (List.Mem.tail _ hrl.1) hrl.2)))
  . intro h hd; match hd with
    | .intro rl hrl => cases (mem_cons_iff rl r1Rule1 ex14TRS).mp hrl.1 with
      | inl heq => rw [heq] at hrl; rcases h with rfl | rfl <;> cases hrl.2
      | inr hm => exact (ex14_isCtor_iff f).mpr h (Exists.intro rl (And.intro hm hrl.2))
/-- `b1Prec` is a valid `GlobalPrec` for `R2`. -/
theorem b1Prec_global_ex14 : GlobalPrec b1Sig ex14TRS b1Prec :=
  globalPrec_of_rank (Sig := b1Sig) b1Rank (fun a b hdef hc => by
    have ha : Not (a = B1Sym.b0 \/ a = B1Sym.b1) := fun h => (ex14_isCtor_iff a).mpr h hdef
    cases a with
    | b0 => exact False.elim (ha (Or.inl rfl)) | b1 => exact False.elim (ha (Or.inr rfl))
    | _ => rcases (ex14_isCtor_iff b).mp hc with rfl | rfl <;> simp [b1Rank])
/-- `b1Prec` is a valid `GlobalPrec` for `R1`. -/
theorem b1Prec_global_ex13 : GlobalPrec b1Sig ex13TRS b1Prec :=
  globalPrec_of_rank (Sig := b1Sig) b1Rank (fun a b hdef hc => b1Prec_global_ex14.def_gt_ctor a b
    (Classical.byContradiction (fun hc14 => (ex13_isCtor_iff a).mpr hc14 hdef)) ((ex13_isCtor_iff b).mp hc))
/-- Helper expanding a variable over `{b0, b1}` in `R2`. -/
theorem ex14_expand_bool {gt : GuardedTerm b1Sig} {x : Var Unit} (hx : List.Mem x (termVars gt.term))
    (h0 : RedStar (DerivStep b1Sig ex14TRS b1Prec) [applySubstGuarded (singleSubst x tB0) gt] [])
    (h1 : RedStar (DerivStep b1Sig ex14TRS b1Prec) [applySubstGuarded (singleSubst x tB1) gt] []) :
    RedStar (DerivStep b1Sig ex14TRS b1Prec) [gt] [] := by
  refine dExp [(B1Sym.b0, []), (B1Sym.b1, [])] hx (fun f hf _ => ?_) (fun f xs hbr => ?_)
    (dCons h0 (dCons h1 (RedStar.refl [])))
  . rcases (ex14_isCtor_iff f).mp hf with rfl | rfl
    . exact Exists.intro [] (List.Mem.head _)
    . exact Exists.intro [] (List.Mem.tail _ (List.Mem.head _))
  . simp only [mem_cons_iff, mem_nil_iff, or_false] at hbr
    rcases hbr with h | h <;> (have hf := (Prod.mk.inj h).1; have hxs := (Prod.mk.inj h).2; subst hf; subst hxs)
    . exact brValid0 ((ex14_isCtor_iff .b0).mpr (Or.inl rfl)) rfl rfl
    . exact brValid0 ((ex14_isCtor_iff .b1).mpr (Or.inr rfl)) rfl rfl
/-- Shared Figure 2 derivations for `not` and `or` in `R2` (reused verbatim in `R1`). -/
theorem ex14_not_or_derivs :
    RedStar (DerivStep b1Sig ex14TRS b1Prec) [initGuarded b1Sig .notB [uvar 0]] [] /\
    RedStar (DerivStep b1Sig ex14TRS b1Prec) [initGuarded b1Sig .orB [uvar 0, uvar 1]] [] := by
  have hc0 : IsCtor b1Sig ex14TRS .b0 := (ex14_isCtor_iff .b0).mpr (Or.inl rfl)
  have hc1 : IsCtor b1Sig ex14TRS .b1 := (ex14_isCtor_iff .b1).mpr (Or.inr rfl)
  have hU : forall a b : b1Sig.SortTy, a = b := fun _ _ => rfl
  refine And.intro (ex14_expand_bool (x := uvar 0) (List.Mem.head [])
      (dSimp (stepRoot (rl := r1Rule7) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl) (dDecomp0 hc1))
      (dSimp (stepRoot (rl := r1Rule6) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl) (dDecomp0 hc0)))
    (ex14_expand_bool (x := uvar 0) (List.Mem.head _)
      (dSimp (stepRoot (rl := r1Rule4) (by simp [ex14TRS]) _ (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl)
        (dDel0 (lpoGt_of_mem_arg (List.Mem.tail _ (List.Mem.head [])))))
      (dSimp (stepRoot (rl := r1Rule3) (by simp [ex14TRS]) _ (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl)
        (dDecomp0 hc1)))
/-- **Example 14 (Kikuchi and Aoto 2021, Figure 3):**
`R2 = R1 \ {(1)}` is non-terminating yet globally sufficiently complete via Theorem 12. -/
theorem example14_R2_nonterminating_and_globalSC :
    Not (Terminating b1Sig ex14TRS) /\ GlobalSC b1Sig ex14TRS := by
  have hc0 : IsCtor b1Sig ex14TRS .b0 := (ex14_isCtor_iff .b0).mpr (Or.inl rfl)
  have hc1 : IsCtor b1Sig ex14TRS .b1 := (ex14_isCtor_iff .b1).mpr (Or.inr rfl)
  have hU : forall a b : b1Sig.SortTy, a = b := fun _ _ => rfl
  have hnt : Not (Terminating b1Sig ex14TRS) :=
    not_terminating_of_embed (.app B1Sym.notB [] (.app B1Sym.notB [] .hole []) []) (tAnd tB1 tB0)
      (stepRoot (rl := r1Rule5) (by simp [ex14TRS]) _ (wsSubU1 hU (ws0 (Sig := b1Sig) B1Sym.b0 rfl)) rfl rfl)
  refine And.intro hnt (theorem12_of_defined_derivations b1Prec_global_ex14 (fun h hdef => ?_))
  cases h with
  | b0 => exact False.elim (hc0 hdef) | b1 => exact False.elim (hc1 hdef)
  | notB => exact Exists.intro [uvar 0] (And.intro (noDup1 _) (And.intro rfl ex14_not_or_derivs.1))
  | orB =>
    exact Exists.intro [uvar 0, uvar 1] (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl ex14_not_or_derivs.2))
  | andB =>
    refine Exists.intro [uvar 0, uvar 1] (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl ?_))
    refine ex14_expand_bool (x := uvar 0) (List.Mem.head _)
      (dSimp (stepRoot (rl := r1Rule2) (by simp [ex14TRS]) _ (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl)
        (dDecomp0 hc0)) ?_
    refine dSimp (stepRoot (rl := r1Rule5) (by simp [ex14TRS]) _ (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl) ?_
    refine dSimp (Step.arg (Sig := b1Sig) B1Sym.notB [] [] (stepRoot (rl := r1Rule8) (by simp [ex14TRS]) _
      (wsSubU2 hU (ws0 (Sig := b1Sig) B1Sym.b1 rfl) (WellSorted.var (uvar 1))) rfl rfl)) ?_
    refine dSimp (Step.arg (Sig := b1Sig) B1Sym.notB [] []
      (Step.arg (Sig := b1Sig) B1Sym.orB [] [tNot (.var (uvar 1))]
        (stepRoot (rl := r1Rule6) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl))) ?_
    refine dSimp (Step.arg (Sig := b1Sig) B1Sym.notB [] [] (stepRoot (rl := r1Rule4) (by simp [ex14TRS]) _
      (wsSubU1 hU (ws1 (Sig := b1Sig) B1Sym.notB rfl (WellSorted.var (uvar 1)))) rfl rfl)) ?_
    exact ex14_expand_bool (x := uvar 1) (List.Mem.head [])
      (dSimp (Step.arg (Sig := b1Sig) B1Sym.notB [] []
          (stepRoot (rl := r1Rule7) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl))
        (dSimp (stepRoot (rl := r1Rule6) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl)
          (dDecomp0 hc0)))
      (dSimp (Step.arg (Sig := b1Sig) B1Sym.notB [] []
          (stepRoot (rl := r1Rule6) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl))
        (dSimp (stepRoot (rl := r1Rule7) (by simp [ex14TRS]) idSubst (wellSortedSubst_id b1Sig) rfl rfl)
          (dDecomp0 hc1)))
/-- **Example 13 (Kikuchi and Aoto 2021, Figure 2):**
`R1` (Boolean TRS with rule (1) `and(1, x) -> x` and looping rule (5)) is non-terminating yet
globally sufficiently complete via Theorem 12 (carrying the explicit Figure 2 derivation for `and`). -/
theorem example13_R1_nonterminating_and_globalSC :
    Not (Terminating b1Sig ex13TRS) /\ GlobalSC b1Sig ex13TRS := by
  have hsub : forall rl, List.Mem rl ex14TRS -> List.Mem rl ex13TRS := fun _ hm => List.Mem.tail _ hm
  have hlift : forall G, RedStar (DerivStep b1Sig ex14TRS b1Prec) G [] ->
      RedStar (DerivStep b1Sig ex13TRS b1Prec) G [] := fun _ h =>
    derivStarGen_mono hsub (fun f hf => (ex13_isCtor_iff f).mpr hf) (fun f => (ex13_isCtor_iff f).symm) h
  have hc0 : IsCtor b1Sig ex13TRS .b0 := (ex13_isCtor_iff .b0).mpr ((ex14_isCtor_iff .b0).mpr (Or.inl rfl))
  have hc1 : IsCtor b1Sig ex13TRS .b1 := (ex13_isCtor_iff .b1).mpr ((ex14_isCtor_iff .b1).mpr (Or.inr rfl))
  have hU : forall a b : b1Sig.SortTy, a = b := fun _ _ => rfl
  refine And.intro (not_terminating_mono_rules hsub example14_R2_nonterminating_and_globalSC.1)
    (theorem12_of_defined_derivations b1Prec_global_ex13 (fun h hdef => ?_))
  cases h with
  | b0 => exact False.elim (hc0 hdef) | b1 => exact False.elim (hc1 hdef)
  | notB => exact Exists.intro [uvar 0] (And.intro (noDup1 _) (And.intro rfl (hlift _ ex14_not_or_derivs.1)))
  | orB =>
    exact Exists.intro [uvar 0, uvar 1]
      (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl (hlift _ ex14_not_or_derivs.2)))
  | andB =>
    refine Exists.intro [uvar 0, uvar 1] (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl ?_))
    refine dExp [(B1Sym.b0, []), (B1Sym.b1, [])] (List.Mem.head _) (fun f hf _ => by
      rcases (ex14_isCtor_iff f).mp ((ex13_isCtor_iff f).mp hf) with rfl | rfl
      . exact Exists.intro [] (List.Mem.head _)
      . exact Exists.intro [] (List.Mem.tail _ (List.Mem.head _))) (fun f xs hbr => by
      simp only [mem_cons_iff, mem_nil_iff, or_false] at hbr
      rcases hbr with h | h <;> (have hf := (Prod.mk.inj h).1; have hxs := (Prod.mk.inj h).2; subst hf; subst hxs)
      . exact brValid0 hc0 rfl rfl
      . exact brValid0 hc1 rfl rfl)
      (dCons (dSimp (stepRoot (rl := r1Rule2) (by simp [ex13TRS, ex14TRS]) _
          (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl) (dDecomp0 hc0))
        (dCons (dSimp (stepRoot (rl := r1Rule1) (by simp [ex13TRS]) _
          (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl)
          (dDel0 (lpoGt_of_mem_arg (List.Mem.tail _ (List.Mem.head []))))) (RedStar.refl [])))

/-! ## Section 5: Examples 15 and 25 (Double/Subtraction TRSs R3 and R4, Figure 4) -/
/-- Function symbols for arithmetic TRSs `R3` and `R4` (Examples 15 and 25). -/
inductive N3Sym : Type where | d : N3Sym | if3 : N3Sym | sub : N3Sym | z0 : N3Sym | s : N3Sym deriving DecidableEq
/-- Single-sort signature `S = {N}` for Examples 15 and 25. -/
def n3Sig : Signature :=
  { SortTy := Unit, Sym := N3Sym
    argSorts := fun f => match f with | .z0 => [] | .d | .s => [()] | .sub => [(), ()] | .if3 => [(), (), ()]
    resSort := fun _ => () }
/-- Decidable sort equality instance for `n3Sig`. -/
instance : DecidableEq n3Sig.SortTy := inferInstanceAs (DecidableEq Unit)
/-- Constant `0` in `n3Sig`. -/
abbrev tN0 : Term Unit N3Sym := .app .z0 []
/-- Successor `s(t)` in `n3Sig`. -/
abbrev tS (t : Term Unit N3Sym) : Term Unit N3Sym := .app .s [t]
/-- Double `d(t)` in `n3Sig`. -/
abbrev tD (t : Term Unit N3Sym) : Term Unit N3Sym := .app .d [t]
/-- Subtraction `sub(a, b)` in `n3Sig`. -/
abbrev tSub (a b : Term Unit N3Sym) : Term Unit N3Sym := .app .sub [a, b]
/-- Conditional `if(a, b, c)` in `n3Sig`. -/
abbrev tIf (a b c : Term Unit N3Sym) : Term Unit N3Sym := .app .if3 [a, b, c]
/-- Rule (1) of `R3`/`R4`: `d(x) -> if(x, 0, s(s(d(sub(x, s(0))))))`. -/
def r3Rule1 : Rule n3Sig :=
  { lhs := tD (.var (uvar 0)), rhs := tIf (.var (uvar 0)) tN0 (tS (tS (tD (tSub (.var (uvar 0)) (tS tN0)))))
    lhs_nonvar := fun h => h, sort_eq := rfl, lhs_ws := ws1 (Sig := n3Sig) N3Sym.d rfl (WellSorted.var _)
    rhs_ws := ws3 (Sig := n3Sig) N3Sym.if3 rfl (WellSorted.var _) (ws0 (Sig := n3Sig) N3Sym.z0 rfl)
      (ws1 (Sig := n3Sig) N3Sym.s rfl (ws1 (Sig := n3Sig) N3Sym.s rfl (ws1 (Sig := n3Sig) N3Sym.d rfl
        (ws2 (Sig := n3Sig) N3Sym.sub rfl (WellSorted.var _)
          (ws1 (Sig := n3Sig) N3Sym.s rfl (ws0 (Sig := n3Sig) N3Sym.z0 rfl))))))
    vars_subset := subset_of_listSubB rfl }
/-- Rule (2) of `R3`/`R4`: `if(0, y, z) -> y`. -/
def r3Rule2 : Rule n3Sig :=
  { lhs := tIf tN0 (.var (uvar 1)) (.var (uvar 2)), rhs := .var (uvar 1), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws3 (Sig := n3Sig) N3Sym.if3 rfl (ws0 (Sig := n3Sig) N3Sym.z0 rfl) (WellSorted.var _) (WellSorted.var _)
    rhs_ws := WellSorted.var _, vars_subset := fun _ h => by simpa [termVars, termListVars] using Or.inl h }
/-- Rule (3) of `R3`/`R4`: `if(s(x), y, z) -> z`. -/
def r3Rule3 : Rule n3Sig :=
  { lhs := tIf (tS (.var (uvar 0))) (.var (uvar 1)) (.var (uvar 2)), rhs := .var (uvar 2), lhs_nonvar := fun h => h
    sort_eq := rfl, rhs_ws := WellSorted.var _
    lhs_ws := ws3 (Sig := n3Sig) N3Sym.if3 rfl (ws1 (Sig := n3Sig) N3Sym.s rfl (WellSorted.var _))
      (WellSorted.var _) (WellSorted.var _)
    vars_subset := fun _ h => by simpa [termVars, termListVars] using Or.inr (Or.inr h) }
/-- Rule (4) of `R3`: `sub(0, y) -> 0`. -/
def r3Rule4 : Rule n3Sig :=
  mkRuleG (tSub tN0 (.var (uvar 1))) tN0 (fun h => h)
    (ws2 (Sig := n3Sig) N3Sym.sub rfl (ws0 (Sig := n3Sig) N3Sym.z0 rfl) (WellSorted.var _))
    (ws0 (Sig := n3Sig) N3Sym.z0 rfl) rfl rfl
/-- Rule (5) of `R3`/`R4`: `sub(x, 0) -> x`. -/
def r3Rule5 : Rule n3Sig :=
  { lhs := tSub (.var (uvar 0)) tN0, rhs := .var (uvar 0), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws2 (Sig := n3Sig) N3Sym.sub rfl (WellSorted.var _) (ws0 (Sig := n3Sig) N3Sym.z0 rfl)
    rhs_ws := WellSorted.var _, vars_subset := fun _ h => by simpa [termVars, termListVars] using h }
/-- Rule (6) of `R3`/`R4`: `sub(s(x), s(y)) -> sub(x, y)`. -/
def r3Rule6 : Rule n3Sig :=
  { lhs := tSub (tS (.var (uvar 0))) (tS (.var (uvar 1))), rhs := tSub (.var (uvar 0)) (.var (uvar 1))
    lhs_nonvar := fun h => h, sort_eq := rfl
    rhs_ws := ws2 (Sig := n3Sig) N3Sym.sub rfl (WellSorted.var _) (WellSorted.var _)
    lhs_ws := ws2 (Sig := n3Sig) N3Sym.sub rfl (ws1 (Sig := n3Sig) N3Sym.s rfl (WellSorted.var _))
      (ws1 (Sig := n3Sig) N3Sym.s rfl (WellSorted.var _))
    vars_subset := fun _ h => by simpa [termVars, termListVars] using h }
/-- TRS `R4` of Example 25 (`R3 \ {(4)}`). -/
def ex25TRS : TRS n3Sig := [r3Rule1, r3Rule2, r3Rule3, r3Rule5, r3Rule6]
/-- TRS `R3` of Example 15 (`r3Rule4 :: ex25TRS`). -/
def ex15TRS : TRS n3Sig := r3Rule4 :: ex25TRS
/-- Signature subset `F' = {d, s, 0}` for Example 25. -/
def ex25F' (f : N3Sym) : Prop := f = .d \/ f = .s \/ f = .z0
/-- Precedence rank for `R3` and `R4`: `if3, sub > d > s, 0`. -/
def n3Rank : N3Sym -> Nat | .z0 | .s => 0 | .d => 1 | .if3 | .sub => 2
/-- Precedence `n3Prec a b := n3Rank b < n3Rank a` satisfying `LocalPrec` on `R4` and `GlobalPrec` on `R3`. -/
abbrev n3Prec (a b : N3Sym) : Prop := n3Rank b < n3Rank a
/-- Constructors of `R4` are `{z0, s}`. -/
theorem ex25_isCtor_iff (f : N3Sym) : IsCtor n3Sig ex25TRS f <-> (f = .z0 \/ f = .s) := by
  have hd_d : IsDefined n3Sig ex25TRS .d := Exists.intro r3Rule1 (And.intro (by simp [ex25TRS]) rfl)
  have hd_if : IsDefined n3Sig ex25TRS .if3 := Exists.intro r3Rule2 (And.intro (by simp [ex25TRS]) rfl)
  have hd_sub : IsDefined n3Sig ex25TRS .sub := Exists.intro r3Rule5 (And.intro (by simp [ex25TRS]) rfl)
  constructor
  . intro hc; cases f with
    | z0 => exact Or.inl rfl | s => exact Or.inr rfl
    | d => exact False.elim (hc hd_d) | if3 => exact False.elim (hc hd_if) | sub => exact False.elim (hc hd_sub)
  . intro h hd; match hd with
    | .intro rl hrl =>
      simp only [ex25TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases h with rfl | rfl <;> rcases hrl.1 with rfl | rfl | rfl | rfl | rfl <;> cases hrl.2
/-- Constructors of `R3` coincide with constructors of `R4` (`{z0, s}`). -/
theorem ex15_isCtor_iff (f : N3Sym) : IsCtor n3Sig ex15TRS f <-> IsCtor n3Sig ex25TRS f := by
  rw [ex25_isCtor_iff]
  constructor
  . intro hc; exact (ex25_isCtor_iff f).mp (fun hd => hc (match hd with
      | .intro rl hrl => Exists.intro rl (And.intro (List.Mem.tail _ hrl.1) hrl.2)))
  . intro h hd; match hd with
    | .intro rl hrl => cases (mem_cons_iff rl r3Rule4 ex25TRS).mp hrl.1 with
      | inl heq => rw [heq] at hrl; rcases h with rfl | rfl <;> cases hrl.2
      | inr hm => exact (ex25_isCtor_iff f).mpr h (Exists.intro rl (And.intro hm hrl.2))
/-- `n3Prec` is a valid repaired `LocalPrec` for `R4` and `F' = {d, s, 0}`. -/
theorem n3Prec_local_ex25 : LocalPrec n3Sig ex25TRS ex25F' n3Prec := by
  have hfo : forall f, Not (ex25F' f) -> f = .if3 \/ f = .sub := fun f hnf => by
    cases f with
    | if3 => exact Or.inl rfl | sub => exact Or.inr rfl
    | d => exact False.elim (hnf (Or.inl rfl)) | s => exact False.elim (hnf (Or.inr (Or.inl rfl)))
    | z0 => exact False.elim (hnf (Or.inr (Or.inr rfl)))
  have hfd : forall f', ex25F' f' -> IsDefined n3Sig ex25TRS f' -> f' = .d := fun f' hf' hd => by
    rcases hf' with rfl | rfl | rfl
    . rfl
    . exact False.elim ((ex25_isCtor_iff .s).mpr (Or.inr rfl) hd)
    . exact False.elim ((ex25_isCtor_iff .z0).mpr (Or.inl rfl) hd)
  exact { irrefl := fun a => Nat.lt_irrefl (n3Rank a), trans := fun _ _ _ h1 h2 => Nat.lt_trans h2 h1
          wf := InvImage.wf n3Rank Nat.lt_wfRel.wf
          defOutside_gt_defInside := fun f f' _ hnf hf' hd' => by
            rw [hfd f' hf' hd']; rcases hfo f hnf with rfl | rfl <;> simp [n3Rank]
          defInside_gt_ctor := fun f' g hf' hd' hc => by
            rw [hfd f' hf' hd']; rcases (ex25_isCtor_iff g).mp hc with rfl | rfl <;> simp [n3Rank]
          defOutside_gt_ctor := fun f g _ hnf hc => by
            rcases hfo f hnf with rfl | rfl <;> rcases (ex25_isCtor_iff g).mp hc with rfl | rfl <;> simp [n3Rank] }
/-- `n3Prec` is a valid `GlobalPrec` for `R3`. -/
theorem n3Prec_global_ex15 : GlobalPrec n3Sig ex15TRS n3Prec :=
  globalPrec_of_rank (Sig := n3Sig) n3Rank (fun a b hdef hc => n3Prec_local_ex25.toGlobalPrec.def_gt_ctor a b
    (Classical.byContradiction (fun hc25 => (ex15_isCtor_iff a).mpr hc25 hdef)) ((ex15_isCtor_iff b).mp hc))
/-- Helper expanding a variable over Nat constructors `{z0, s(y)}` with fresh variable `y`. -/
theorem n3_expand_nat {R : TRS n3Sig} (hctor : forall f, IsCtor n3Sig R f <-> (f = .z0 \/ f = .s))
    {gt : GuardedTerm n3Sig} {x y : Var Unit}
    (hx : List.Mem x (termVars gt.term)) (hy : Not (List.Mem y (guardedVars gt)))
    (h0 : RedStar (DerivStep n3Sig R n3Prec) [applySubstGuarded (singleSubst x tN0) gt] [])
    (hs : RedStar (DerivStep n3Sig R n3Prec) [applySubstGuarded (singleSubst x (tS (.var y))) gt] []) :
    RedStar (DerivStep n3Sig R n3Prec) [gt] [] := by
  refine dExp [(N3Sym.z0, []), (N3Sym.s, [y])] hx (fun f hf _ => ?_) (fun f xs hbr => ?_)
    (dCons h0 (dCons hs (RedStar.refl [])))
  . rcases (hctor f).mp hf with rfl | rfl
    . exact Exists.intro [] (List.Mem.head _)
    . exact Exists.intro [y] (List.Mem.tail _ (List.Mem.head _))
  . simp only [mem_cons_iff, mem_nil_iff, or_false] at hbr
    rcases hbr with h | h <;> (have hf := (Prod.mk.inj h).1; have hxs := (Prod.mk.inj h).2; subst hf; subst hxs)
    . exact brValid0 ((hctor .z0).mpr (Or.inl rfl)) rfl rfl
    . exact brValid1 ((hctor .s).mpr (Or.inr rfl)) rfl rfl hy
/-- Shared Figure 4 derivation for `d(x)` in `R4` (never uses rule (4); lifts directly to `R3`). -/
theorem ex25_d_derivation :
    RedStar (DerivStepL n3Sig ex25TRS n3Prec) [initGuarded n3Sig .d [uvar 0]] [] := by
  have hc0 : IsCtor n3Sig ex25TRS .z0 := (ex25_isCtor_iff .z0).mpr (Or.inl rfl)
  have hcs : IsCtor n3Sig ex25TRS .s := (ex25_isCtor_iff .s).mpr (Or.inr rfl)
  have hU : forall a b : n3Sig.SortTy, a = b := fun _ _ => rfl
  have hw0 : WellSorted n3Sig tN0 := ws0 (Sig := n3Sig) N3Sym.z0 rfl
  refine n3_expand_nat ex25_isCtor_iff (x := uvar 0) (y := uvar 1)
    (List.Mem.head []) (notMem_of_listMemB_false rfl) ?_ ?_
  . refine dSimp (stepRoot (rl := r3Rule1) (by simp [ex25TRS]) _ (wsSubU1 hU hw0) rfl rfl) ?_
    exact dSimp (stepRoot (rl := r3Rule2) (by simp [ex25TRS]) _ (wsSubU3 hU hw0 hw0
      (ws1 (Sig := n3Sig) N3Sym.s rfl (ws1 (Sig := n3Sig) N3Sym.s rfl (ws1 (Sig := n3Sig) N3Sym.d rfl
        (ws2 (Sig := n3Sig) N3Sym.sub rfl hw0 (ws1 (Sig := n3Sig) N3Sym.s rfl hw0)))))) rfl rfl) (dDecomp0 hc0)
  . refine dSimp (stepRoot (rl := r3Rule1) (by simp [ex25TRS]) _
      (wsSubU1 hU (ws1 (Sig := n3Sig) N3Sym.s rfl (WellSorted.var (uvar 1)))) rfl rfl) ?_
    refine dSimp (stepRoot (rl := r3Rule3) (by simp [ex25TRS]) _ (wsSubU3 hU (WellSorted.var (uvar 1)) hw0
      (ws1 (Sig := n3Sig) N3Sym.s rfl (ws1 (Sig := n3Sig) N3Sym.s rfl (ws1 (Sig := n3Sig) N3Sym.d rfl
        (ws2 (Sig := n3Sig) N3Sym.sub rfl (ws1 (Sig := n3Sig) N3Sym.s rfl (WellSorted.var (uvar 1)))
          (ws1 (Sig := n3Sig) N3Sym.s rfl hw0)))))) rfl rfl) ?_
    refine dDecomp1 hcs (dDecomp1 hcs ?_)
    refine dSimp (Step.arg (Sig := n3Sig) N3Sym.d [] [] (stepRoot (rl := r3Rule6) (by simp [ex25TRS]) _
      (wsSubU2 hU (WellSorted.var (uvar 1)) hw0) rfl rfl)) ?_
    refine dSimp (Step.arg (Sig := n3Sig) N3Sym.d [] [] (stepRoot (rl := r3Rule5) (by simp [ex25TRS]) _
      (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl)) ?_
    exact dDel0 (lpoGt_app_arg N3Sym.d [] [] (lpoGt_of_mem_arg (List.Mem.head [])))
/-- **Example 25 (Kikuchi and Aoto 2021, Section 4):**
`R4 = R3 \ {(4)}` is non-terminating and NOT globally sufficiently complete (`sub(0, s(0))` is a
non-constructor normal form), yet is locally sufficiently complete on `T({d, s, 0})` via Theorem 24. -/
theorem example25_R4_localSC_not_globalSC :
    Not (Terminating n3Sig ex25TRS) /\ Not (GlobalSC n3Sig ex25TRS) /\ LocalSC n3Sig ex25TRS ex25F' := by
  have hc0 : IsCtor n3Sig ex25TRS .z0 := (ex25_isCtor_iff .z0).mpr (Or.inl rfl)
  have hcs : IsCtor n3Sig ex25TRS .s := (ex25_isCtor_iff .s).mpr (Or.inr rfl)
  have hU : forall a b : n3Sig.SortTy, a = b := fun _ _ => rfl
  have hw0 : WellSorted n3Sig tN0 := ws0 (Sig := n3Sig) N3Sym.z0 rfl
  have hnt : Not (Terminating n3Sig ex25TRS) :=
    not_terminating_of_param_embed (WellSorted n3Sig) tD (fun a => tSub a (tS tN0))
      (fun a => .app N3Sym.if3 [a, tN0] (.app N3Sym.s [] (.app N3Sym.s [] .hole []) []) []) tN0 hw0
      (fun a ha => ws2 (Sig := n3Sig) N3Sym.sub rfl ha (ws1 (Sig := n3Sig) N3Sym.s rfl hw0))
      (fun a ha => stepRoot (rl := r3Rule1) (by simp [ex25TRS]) _ (wsSubU1 hU ha) rfl rfl)
  have hnf0 : IsNormalForm (Step n3Sig ex25TRS) tN0 := fun u hu => match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) => by
      simp only [ex25TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases hrl with rfl | rfl | rfl | rfl | rfl <;> cases hs
    | .inr (.intro _ (.intro pre (.intro _ (.intro _ (.intro _ (.intro hs _)))))) => by cases pre <;> cases hs
  have hnfs0 : IsNormalForm (Step n3Sig ex25TRS) (tS tN0) := fun u hu => match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) => by
      simp only [ex25TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases hrl with rfl | rfl | rfl | rfl | rfl <;> cases hs
    | .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro _ hsub))))))) => by
      have hsp := e2_singleton_split (Term.app.inj hs).2; rw [<- hsp.2.2] at hsub; exact hnf0 b hsub
  have hnf_sub : IsNormalForm (Step n3Sig ex25TRS) (tSub tN0 (tS tN0)) := fun u hu => match step_cases hu with
    | .inl (.intro rl (.intro _ (.intro hrl (.intro _ (.intro hs _))))) => by
      simp only [ex25TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases hrl with rfl | rfl | rfl | rfl | rfl
      . cases hs
      . cases hs
      . cases hs
      . have h2 := (List.cons.inj (Term.app.inj hs).2).2; simp only [subst, substList] at h2; cases h2
      . have h1 := (List.cons.inj (Term.app.inj hs).2).1; simp only [subst, substList] at h1; cases h1
    | .inr (.intro _ (.intro _ (.intro _ (.intro _ (.intro b (.intro hs (.intro _ hsub))))))) =>
      match list_pair_split (Term.app.inj hs).2 with
      | .inl hp => by rw [hp.2.1] at hsub; exact hnf0 b hsub
      | .inr hp => by rw [hp.2.1] at hsub; exact hnfs0 b hsub
  have hnot_gsc : Not (GlobalSC n3Sig ex25TRS) := fun hgsc =>
    match hgsc (tSub tN0 (tS tN0)) (ws2 (Sig := n3Sig) N3Sym.sub rfl hw0 (ws1 (Sig := n3Sig) N3Sym.s rfl hw0)) rfl with
    | .intro sg hsg => by
      rw [<- IsNormalForm.redStar_eq hnf_sub hsg.2.2] at hsg
      exact (onlySyms_app_iff.mp hsg.2.1).1 (Exists.intro r3Rule5 (And.intro (by simp [ex25TRS]) rfl))
  have hloc : LocalSC n3Sig ex25TRS ex25F' :=
    (theorem24_local_sufficient_completeness_sig n3Prec_local_ex25 (fun h hh => by
      rcases hh with rfl | rfl | rfl
      . exact Exists.intro [uvar 0] (And.intro (noDup1 _) (And.intro rfl ex25_d_derivation))
      . exact Exists.intro [uvar 0] (And.intro (noDup1 _) (And.intro rfl (ctor_derives_empty_gen hcs [uvar 0])))
      . exact Exists.intro [] (And.intro NoDupList.nil (And.intro rfl (ctor_derives_empty_gen hc0 []))))).2
  exact And.intro hnt (And.intro hnot_gsc hloc)
/-- **Example 15 (Kikuchi and Aoto 2021, Figure 4):**
`R3` (double/if/sub) is non-terminating yet globally sufficiently complete via Theorem 12. -/
theorem example15_R3_nonterminating_and_globalSC :
    Not (Terminating n3Sig ex15TRS) /\ GlobalSC n3Sig ex15TRS := by
  have hsub : forall rl, List.Mem rl ex25TRS -> List.Mem rl ex15TRS := fun _ hm => List.Mem.tail _ hm
  have hctor_iff : forall f, IsCtor n3Sig ex15TRS f <-> (f = .z0 \/ f = .s) :=
    fun f => (ex15_isCtor_iff f).trans (ex25_isCtor_iff f)
  have hc0 : IsCtor n3Sig ex15TRS .z0 := (hctor_iff .z0).mpr (Or.inl rfl)
  have hcs : IsCtor n3Sig ex15TRS .s := (hctor_iff .s).mpr (Or.inr rfl)
  have hU : forall a b : n3Sig.SortTy, a = b := fun _ _ => rfl
  refine And.intro (not_terminating_mono_rules hsub example25_R4_localSC_not_globalSC.1)
    (theorem12_of_defined_derivations n3Prec_global_ex15 (fun h hdef => ?_))
  cases h with
  | z0 => exact False.elim (hc0 hdef) | s => exact False.elim (hcs hdef)
  | d => exact Exists.intro [uvar 0] (And.intro (noDup1 _) (And.intro rfl
      (derivStarGen_mono hsub (fun f hf => (ex15_isCtor_iff f).mpr hf)
        (fun f => (ex15_isCtor_iff f).symm) ex25_d_derivation)))
  | if3 =>
    refine Exists.intro [uvar 0, uvar 1, uvar 2]
      (And.intro (noDup3 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)) (And.intro rfl ?_))
    exact n3_expand_nat hctor_iff (x := uvar 0) (y := uvar 3) (List.Mem.head _) (notMem_of_listMemB_false rfl)
      (dSimp (stepRoot (rl := r3Rule2) (by simp [ex15TRS, ex25TRS]) _
        (wsSubU3 hU (WellSorted.var (uvar 0)) (WellSorted.var (uvar 1)) (WellSorted.var (uvar 2))) rfl rfl)
        (dDel0 (lpoGt_of_mem_arg (List.Mem.tail _ (List.Mem.head _)))))
      (dSimp (stepRoot (rl := r3Rule3) (by simp [ex15TRS, ex25TRS]) _
        (wsSubU3 hU (WellSorted.var (uvar 3)) (WellSorted.var (uvar 1)) (WellSorted.var (uvar 2))) rfl rfl)
        (dDel0 (lpoGt_of_mem_arg (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head []))))))
  | sub =>
    refine Exists.intro [uvar 0, uvar 1] (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl ?_))
    refine n3_expand_nat hctor_iff (x := uvar 0) (y := uvar 2) (List.Mem.head _) (notMem_of_listMemB_false rfl)
      (dSimp (stepRoot (rl := r3Rule4) (by simp [ex15TRS]) _ (wsSubU1 hU (WellSorted.var (uvar 1))) rfl rfl)
        (dDecomp0 hc0)) ?_
    refine n3_expand_nat hctor_iff (x := uvar 1) (y := uvar 3) (List.Mem.tail _ (List.Mem.head []))
      (notMem_of_listMemB_false rfl)
      (dSimp (stepRoot (rl := r3Rule5) (by simp [ex15TRS, ex25TRS]) _
        (wsSubU1 hU (ws1 (Sig := n3Sig) N3Sym.s rfl (WellSorted.var (uvar 2)))) rfl rfl)
        (dDel0 (lpoGt_of_mem_arg (List.Mem.head _)))) ?_
    refine dSimp (stepRoot (rl := r3Rule6) (by simp [ex15TRS, ex25TRS]) _
      (wsSubU2 hU (WellSorted.var (uvar 2)) (WellSorted.var (uvar 3))) rfl rfl) ?_
    refine dDel0 (lpoGt.lex_gt (pre := []) (post1 := [tS (.var (uvar 3))]) (post2 := [.var (uvar 3)])
      rfl rfl rfl (lpoGt_of_mem_arg (List.Mem.head [])) (fun tj htj => ?_))
    rcases (mem_cons_iff tj _ _).mp htj with rfl | h2
    . exact lpoGt_of_arg_ge (List.Mem.head _) (Or.inr (lpoGt_of_mem_arg (List.Mem.head [])))
    . rcases (mem_cons_iff tj _ _).mp h2 with rfl | hn
      . exact lpoGt_of_arg_ge (List.Mem.tail _ (List.Mem.head [])) (Or.inr (lpoGt_of_mem_arg (List.Mem.head [])))
      . exact False.elim ((mem_nil_iff tj).mp hn)

/-! ## Section 6: Examples 28 and 35 (Many-Sorted Infinite-Stream TRS R5, Figure 5) -/
/-- Two-sort carrier `{sN, sL}` for `R5` (`S_0 = {N}`, `S_1 = {L}`, Examples 28 and 35). -/
inductive R5Sort : Type where | sN : R5Sort | sL : R5Sort deriving DecidableEq
/-- Function symbols for `R5` (Examples 28 and 35). -/
inductive R5Sym : Type where
  | sum : R5Sym | add : R5Sym | fromS : R5Sym | z0 : R5Sym | s : R5Sym | nil : R5Sym | cons : R5Sym
  deriving DecidableEq
/-- Many-sorted signature for `R5` (`sum : N x L -> N`, `add : N x N -> N`, `from : N -> L`). -/
def r5Sig : Signature :=
  { SortTy := R5Sort, Sym := R5Sym
    argSorts := fun f => match f with
      | .z0 | .nil => [] | .s | .fromS => [.sN] | .add => [.sN, .sN] | .sum | .cons => [.sN, .sL]
    resSort := fun f => match f with | .z0 | .s | .add | .sum => .sN | .nil | .cons | .fromS => .sL }
/-- Decidable sort equality instance for `r5Sig`. -/
instance : DecidableEq r5Sig.SortTy := inferInstanceAs (DecidableEq R5Sort)
/-- Variable helper of sort `N` in `r5Sig`. -/
abbrev nvar (k : Nat) : Var R5Sort := Var.mk k .sN
/-- Variable helper of sort `L` in `r5Sig`. -/
abbrev lvar (k : Nat) : Var R5Sort := Var.mk k .sL
/-- Constant `0 : N` in `r5Sig`. -/
abbrev r5Z : Term R5Sort R5Sym := .app .z0 []
/-- Constant `[] : L` in `r5Sig`. -/
abbrev r5Nil : Term R5Sort R5Sym := .app .nil []
/-- Successor `s(t) : N` in `r5Sig`. -/
abbrev r5S (t : Term R5Sort R5Sym) : Term R5Sort R5Sym := .app .s [t]
/-- Stream producer `from(t) : L` in `r5Sig`. -/
abbrev r5From (t : Term R5Sort R5Sym) : Term R5Sort R5Sym := .app .fromS [t]
/-- Addition `+(a, b) : N` in `r5Sig`. -/
abbrev r5Add (a b : Term R5Sort R5Sym) : Term R5Sort R5Sym := .app .add [a, b]
/-- List cons `a :: b : L` in `r5Sig`. -/
abbrev r5Cons (a b : Term R5Sort R5Sym) : Term R5Sort R5Sym := .app .cons [a, b]
/-- Prefix sum `sum(n, xs) : N` in `r5Sig`. -/
abbrev r5Sum (a b : Term R5Sort R5Sym) : Term R5Sort R5Sym := .app .sum [a, b]
/-- Sorted concrete substitution for `R5` rules (`nvar 0 |-> n0`, other `N`-vars `|-> n1`, `L`-vars `|-> l0`). -/
def r5Sub (n0 n1 l0 : Term R5Sort R5Sym) : Subst R5Sort R5Sym :=
  fun v => match v with | .mk _ .sL => l0 | .mk 0 .sN => n0 | .mk (_ + 1) .sN => n1
/-- Well-sortedness proof for `r5Sub`. -/
theorem r5Sub_ws {n0 n1 l0 : Term R5Sort R5Sym}
    (sn0 : termSort r5Sig n0 = .sN) (wn0 : WellSorted r5Sig n0)
    (sn1 : termSort r5Sig n1 = .sN) (wn1 : WellSorted r5Sig n1)
    (sl0 : termSort r5Sig l0 = .sL) (wl0 : WellSorted r5Sig l0) :
    WellSortedSubst r5Sig (r5Sub n0 n1 l0) := fun v =>
  match v with | .mk _ .sL => And.intro sl0 wl0 | .mk 0 .sN => And.intro sn0 wn0 | .mk (_ + 1) .sN => And.intro sn1 wn1
/-- Rule (1) of `R5`: `sum(0, xs) -> 0`. -/
def r5Rule1 : Rule r5Sig :=
  mkRuleG (r5Sum r5Z (.var (lvar 0))) r5Z (fun h => h)
    (ws2 (Sig := r5Sig) R5Sym.sum rfl (ws0 (Sig := r5Sig) R5Sym.z0 rfl) (WellSorted.var _))
    (ws0 (Sig := r5Sig) R5Sym.z0 rfl) rfl rfl
/-- Rule (2) of `R5`: `sum(s(x), []) -> 0`. -/
def r5Rule2 : Rule r5Sig :=
  mkRuleG (r5Sum (r5S (.var (nvar 0))) r5Nil) r5Z (fun h => h)
    (ws2 (Sig := r5Sig) R5Sym.sum rfl (ws1 (Sig := r5Sig) R5Sym.s rfl (WellSorted.var _))
      (ws0 (Sig := r5Sig) R5Sym.nil rfl)) (ws0 (Sig := r5Sig) R5Sym.z0 rfl) rfl rfl
/-- Rule (3) of `R5`: `sum(s(x), y :: ys) -> +(y, sum(x, ys))`. -/
def r5Rule3 : Rule r5Sig :=
  { lhs := r5Sum (r5S (.var (nvar 0))) (r5Cons (.var (nvar 1)) (.var (lvar 2)))
    rhs := r5Add (.var (nvar 1)) (r5Sum (.var (nvar 0)) (.var (lvar 2))), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws2 (Sig := r5Sig) R5Sym.sum rfl (ws1 (Sig := r5Sig) R5Sym.s rfl (WellSorted.var _))
      (ws2 (Sig := r5Sig) R5Sym.cons rfl (WellSorted.var _) (WellSorted.var _))
    rhs_ws := ws2 (Sig := r5Sig) R5Sym.add rfl (WellSorted.var _)
      (ws2 (Sig := r5Sig) R5Sym.sum rfl (WellSorted.var _) (WellSorted.var _))
    vars_subset := subset_of_listSubB rfl }
/-- Rule (4) of `R5`: `+(0, y) -> y`. -/
def r5Rule4 : Rule r5Sig :=
  { lhs := r5Add r5Z (.var (nvar 1)), rhs := .var (nvar 1), lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws2 (Sig := r5Sig) R5Sym.add rfl (ws0 (Sig := r5Sig) R5Sym.z0 rfl) (WellSorted.var _)
    rhs_ws := WellSorted.var _, vars_subset := fun _ h => h }
/-- Rule (5) of `R5`: `+(s(x), y) -> s(+(x, y))`. -/
def r5Rule5 : Rule r5Sig :=
  { lhs := r5Add (r5S (.var (nvar 0))) (.var (nvar 1)), rhs := r5S (r5Add (.var (nvar 0)) (.var (nvar 1)))
    lhs_nonvar := fun h => h, sort_eq := rfl
    lhs_ws := ws2 (Sig := r5Sig) R5Sym.add rfl (ws1 (Sig := r5Sig) R5Sym.s rfl (WellSorted.var _)) (WellSorted.var _)
    rhs_ws := ws1 (Sig := r5Sig) R5Sym.s rfl (ws2 (Sig := r5Sig) R5Sym.add rfl (WellSorted.var _) (WellSorted.var _))
    vars_subset := fun _ h => by simpa [termVars, termListVars] using h }
/-- Rule (6) of `R5`: `from(x) -> x :: from(s(x))`. -/
def r5Rule6 : Rule r5Sig :=
  { lhs := r5From (.var (nvar 0)), rhs := r5Cons (.var (nvar 0)) (r5From (r5S (.var (nvar 0))))
    lhs_nonvar := fun h => h, sort_eq := rfl, lhs_ws := ws1 (Sig := r5Sig) R5Sym.fromS rfl (WellSorted.var _)
    rhs_ws := ws2 (Sig := r5Sig) R5Sym.cons rfl (WellSorted.var _)
      (ws1 (Sig := r5Sig) R5Sym.fromS rfl (ws1 (Sig := r5Sig) R5Sym.s rfl (WellSorted.var _)))
    vars_subset := subset_of_listSubB rfl }
/-- TRS `R5` of Examples 28 and 35. -/
def ex28TRS : TRS r5Sig := [r5Rule1, r5Rule2, r5Rule3, r5Rule4, r5Rule5, r5Rule6]
/-- Precedence rank for `R5` (`sum > + > from > 0, s, ::, []`, Example 35). -/
def r5Rank : R5Sym -> Nat | .z0 | .s | .nil | .cons => 0 | .fromS => 1 | .add => 2 | .sum => 3
/-- Global precedence `r5Prec a b := r5Rank b < r5Rank a` for `R5`. -/
abbrev r5Prec (a b : R5Sym) : Prop := r5Rank b < r5Rank a
/-- Constructors of `R5` are `{z0, s, nil, cons}`. -/
theorem ex28_isCtor_iff (f : R5Sym) :
    IsCtor r5Sig ex28TRS f <-> (f = .z0 \/ f = .s \/ f = .nil \/ f = .cons) := by
  have hd_sum : IsDefined r5Sig ex28TRS .sum := Exists.intro r5Rule1 (And.intro (by simp [ex28TRS]) rfl)
  have hd_add : IsDefined r5Sig ex28TRS .add := Exists.intro r5Rule4 (And.intro (by simp [ex28TRS]) rfl)
  have hd_from : IsDefined r5Sig ex28TRS .fromS := Exists.intro r5Rule6 (And.intro (by simp [ex28TRS]) rfl)
  constructor
  . intro hc; cases f with
    | z0 => exact Or.inl rfl | s => exact Or.inr (Or.inl rfl)
    | nil => exact Or.inr (Or.inr (Or.inl rfl)) | cons => exact Or.inr (Or.inr (Or.inr rfl))
    | sum => exact False.elim (hc hd_sum) | add => exact False.elim (hc hd_add) | fromS => exact False.elim (hc hd_from)
  . intro h hd; match hd with
    | .intro rl hrl =>
      simp only [ex28TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
      rcases h with rfl | rfl | rfl | rfl <;> rcases hrl.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hrl.2
/-- Valid `SortPartition` for `R5` with `S_0 = {N}` and `S_1 = {L}` satisfying S1-S4. -/
def r5SortPartition : SortPartition r5Sig ex28TRS :=
  { isS0 := fun s => match s with | .sN => true | .sL => false
    ctor_S0_args := fun g hg hc a ha => by
      rcases (ex28_isCtor_iff g).mp hc with rfl | rfl | rfl | rfl
      . exact False.elim ((mem_nil_iff a).mp ha)
      . cases (mem_cons_iff a .sN []).mp ha with
        | inl h => rw [h] | inr hn => exact False.elim ((mem_nil_iff a).mp hn)
      . cases hg
      . cases hg }
/-- `r5Prec` is a valid `GlobalPrec` (`D > C`) for `R5`. -/
theorem r5Prec_global : GlobalPrec r5Sig ex28TRS r5Prec :=
  globalPrec_of_rank (Sig := r5Sig) r5Rank (fun a b hdef hc => by
    have ha : a = R5Sym.sum \/ a = R5Sym.add \/ a = R5Sym.fromS := by
      cases a with
      | sum => exact Or.inl rfl | add => exact Or.inr (Or.inl rfl) | fromS => exact Or.inr (Or.inr rfl)
      | z0 => exact False.elim ((ex28_isCtor_iff .z0).mpr (Or.inl rfl) hdef)
      | s => exact False.elim ((ex28_isCtor_iff .s).mpr (Or.inr (Or.inl rfl)) hdef)
      | nil => exact False.elim ((ex28_isCtor_iff .nil).mpr (Or.inr (Or.inr (Or.inl rfl))) hdef)
      | cons => exact False.elim ((ex28_isCtor_iff .cons).mpr (Or.inr (Or.inr (Or.inr rfl))) hdef)
    rcases ha with rfl | rfl | rfl <;> rcases (ex28_isCtor_iff b).mp hc with rfl | rfl | rfl | rfl <;> simp [r5Rank])
/-- Inductive invariant characterizing terms of the form `a_1 :: ... :: a_k :: from(t)`. -/
inductive R5FromTail : Term R5Sort R5Sym -> Prop where
  | fromS (t : Term R5Sort R5Sym) : R5FromTail (r5From t)
  | cons (a b : Term R5Sort R5Sym) : R5FromTail b -> R5FromTail (r5Cons a b)
/-- Every `R5` rewrite step preserves `R5FromTail`. -/
theorem r5FromTail_step {s t : Term R5Sort R5Sym} (hs : R5FromTail s) (hstep : Step r5Sig ex28TRS s t) :
    R5FromTail t := by
  induction hs generalizing t with
  | fromS _ => cases step_cases hstep with
    | inl hroot => match hroot with
      | .intro rl (.intro _ (.intro hrl (.intro _ (.intro h1 h2)))) =>
        simp only [ex28TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
        rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl
        . cases h1
        . cases h1
        . cases h1
        . cases h1
        . cases h1
        . simp only [r5Rule6, subst, substList] at h2; rw [h2]; exact R5FromTail.cons _ _ (R5FromTail.fromS _)
    | inr harg => match harg with
      | .intro f (.intro _ (.intro _ (.intro _ (.intro b (.intro h1 (.intro h2 _)))))) =>
        have hf := (Term.app.inj h1).1; subst hf; have hsp := e2_singleton_split (Term.app.inj h1).2
        rw [hsp.1, hsp.2.1] at h2; rw [h2]; exact R5FromTail.fromS b
  | cons a b hb ih => cases step_cases hstep with
    | inl hroot => match hroot with
      | .intro rl (.intro _ (.intro hrl (.intro _ (.intro h1 _)))) =>
        simp only [ex28TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
        rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h1
    | inr harg => match harg with
      | .intro f (.intro _ (.intro _ (.intro _ (.intro v (.intro h1 (.intro h2 hsub)))))) =>
        have hf := (Term.app.inj h1).1; subst hf
        match list_pair_split (Term.app.inj h1).2 with
        | .inl hp => rw [hp.1, hp.2.2] at h2; rw [h2]; exact R5FromTail.cons v b hb
        | .inr hp => rw [hp.1, hp.2.2] at h2; rw [hp.2.1] at hsub; rw [h2]; exact R5FromTail.cons a v (ih hsub)
/-- No term satisfying `R5FromTail` is a constructor term of `R5`. -/
theorem r5FromTail_not_ctor {t : Term R5Sort R5Sym} (ht : R5FromTail t) :
    Not (IsCtorTerm (IsCtor r5Sig ex28TRS) t) := by
  induction ht with
  | fromS _ => intro hct; exact (onlySyms_app_iff.mp hct).1 (Exists.intro r5Rule6 (And.intro (by simp [ex28TRS]) rfl))
  | cons a b _ ih => intro hct; exact ih ((onlySyms_app_iff.mp hct).2 b (List.Mem.tail a (List.Mem.head [])))
/-- Helper expanding a sort-`N` variable in `DerivStepS` for `R5` over `{z0, s(y)}`. -/
theorem r5_expand_N {gt : GuardedTerm r5Sig} {x y : Var R5Sort} (hxs : x.sort = .sN) (hys : y.sort = .sN)
    (hx : List.Mem x (termVars gt.term)) (hy : Not (List.Mem y (guardedVars gt)))
    (h0 : RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec) [applySubstGuarded (singleSubst x r5Z) gt] [])
    (hs : RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec)
      [applySubstGuarded (singleSubst x (r5S (.var y))) gt] []) :
    RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec) [gt] [] := by
  refine dExp [(R5Sym.z0, []), (R5Sym.s, [y])] hx (fun f hf hsort => ?_) (fun f xs hbr => ?_)
    (dCons h0 (dCons hs (RedStar.refl [])))
  . rw [hxs] at hsort; cases f with
    | z0 => exact Exists.intro [] (List.Mem.head _) | s => exact Exists.intro [y] (List.Mem.tail _ (List.Mem.head _))
    | nil | cons | fromS => cases hsort
    | sum | add => cases hf with
      | inl hc => rcases (ex28_isCtor_iff _).mp hc with h | h | h | h <;> cases h | inr hf1 => cases hf1
  . simp only [mem_cons_iff, mem_nil_iff, or_false] at hbr
    rcases hbr with h | h <;> (have hf := (Prod.mk.inj h).1; have hxs' := (Prod.mk.inj h).2; subst hf; subst hxs')
    . exact brValid0 (Or.inl ((ex28_isCtor_iff .z0).mpr (Or.inl rfl))) hxs.symm rfl
    . exact brValid1 (Or.inl ((ex28_isCtor_iff .s).mpr (Or.inr (Or.inl rfl)))) hxs.symm (by simp [r5Sig, hys]) hy
/-- Helper expanding a sort-`L` variable in `DerivStepS` for `R5` over `C U F_1 = {nil, cons(y, ys), from(z)}`. -/
theorem r5_expand_L {gt : GuardedTerm r5Sig} {x y ys z : Var R5Sort}
    (hxs : x.sort = .sL) (hys : y.sort = .sN) (hyss : ys.sort = .sL) (hzs : z.sort = .sN)
    (hy_ne_ys : Not (y = ys)) (hx : List.Mem x (termVars gt.term))
    (hy : Not (List.Mem y (guardedVars gt))) (hysm : Not (List.Mem ys (guardedVars gt)))
    (hz : Not (List.Mem z (guardedVars gt)))
    (hnil : RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec) [applySubstGuarded (singleSubst x r5Nil) gt] [])
    (hcons : RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec)
      [applySubstGuarded (singleSubst x (r5Cons (.var y) (.var ys))) gt] [])
    (hfrom : RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec)
      [applySubstGuarded (singleSubst x (r5From (.var z))) gt] []) :
    RedStar (DerivStepS r5Sig ex28TRS r5SortPartition r5Prec) [gt] [] := by
  refine dExp [(R5Sym.nil, []), (R5Sym.cons, [y, ys]), (R5Sym.fromS, [z])] hx (fun f _ hsort => ?_)
    (fun f xs hbr => ?_) (dCons hnil (dCons hcons (dCons hfrom (RedStar.refl []))))
  . rw [hxs] at hsort; cases f with
    | nil => exact Exists.intro [] (List.Mem.head _)
    | cons => exact Exists.intro [y, ys] (List.Mem.tail _ (List.Mem.head _))
    | fromS => exact Exists.intro [z] (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | z0 | s | add | sum => cases hsort
  . simp only [mem_cons_iff, mem_nil_iff, or_false] at hbr
    rcases hbr with h | h | h <;> (have hf := (Prod.mk.inj h).1; have hxs' := (Prod.mk.inj h).2; subst hf; subst hxs')
    . exact brValid0 (Or.inl ((ex28_isCtor_iff .nil).mpr (Or.inr (Or.inr (Or.inl rfl))))) hxs.symm rfl
    . refine And.intro (Or.inl ((ex28_isCtor_iff .cons).mpr (Or.inr (Or.inr (Or.inr rfl)))))
        (And.intro hxs.symm (And.intro (by simp [r5Sig, hys, hyss]) (And.intro (noDup2 hy_ne_ys) (fun v hv => ?_))))
      rcases (mem_cons_iff v y [ys]).mp hv with rfl | h2
      . exact hy
      . rcases (mem_cons_iff v ys []).mp h2 with rfl | hn
        . exact hysm
        . exact False.elim ((mem_nil_iff v).mp hn)
    . exact brValid1 (Or.inr rfl) hxs.symm (by simp [r5Sig, hzs]) hz
/-- **Examples 28 and 35 (Kikuchi and Aoto 2021, Section 5, Figure 5):**
The many-sorted infinite-stream TRS `R5` is non-terminating and NOT globally sufficiently complete
(`from(0)` reduces only to `from`-tailed terms), yet is locally sufficiently complete on `T_0`
(`sort = N`) via Theorem 34. -/
theorem examples28_35_R5_sortLocalSC_not_globalSC :
    Not (Terminating r5Sig ex28TRS) /\ Not (GlobalSC r5Sig ex28TRS) /\ LocalSCSort r5Sig ex28TRS r5SortPartition := by
  have hc0 : IsCtor r5Sig ex28TRS .z0 := (ex28_isCtor_iff .z0).mpr (Or.inl rfl)
  have hcs : IsCtor r5Sig ex28TRS .s := (ex28_isCtor_iff .s).mpr (Or.inr (Or.inl rfl))
  have hwZ : WellSorted r5Sig r5Z := ws0 (Sig := r5Sig) R5Sym.z0 rfl
  have hwNil : WellSorted r5Sig r5Nil := ws0 (Sig := r5Sig) R5Sym.nil rfl
  have hnt : Not (Terminating r5Sig ex28TRS) :=
    not_terminating_of_param_embed (fun a => WellSorted r5Sig a /\ termSort r5Sig a = .sN) r5From r5S
      (fun a => .app R5Sym.cons [a] .hole []) r5Z (And.intro hwZ rfl)
      (fun a ha => And.intro (ws1 (Sig := r5Sig) R5Sym.s (by rw [ha.2]; rfl) ha.1) rfl)
      (fun a ha => stepRoot (rl := r5Rule6) (by simp [ex28TRS]) _ (r5Sub_ws ha.2 ha.1 rfl hwZ rfl hwNil) rfl rfl)
  have hnot_gsc : Not (GlobalSC r5Sig ex28TRS) := fun hgsc =>
    match hgsc (r5From r5Z) (ws1 (Sig := r5Sig) R5Sym.fromS rfl hwZ) rfl with
    | .intro sg hsg =>
      have hgo : forall u, RedStar (Step r5Sig ex28TRS) (r5From r5Z) u -> R5FromTail u := fun u hu => by
        induction hu with | refl => exact R5FromTail.fromS r5Z | tail _ hst ih => exact r5FromTail_step ih hst
      r5FromTail_not_ctor (hgo sg hsg.2.2) hsg.2.1
  refine And.intro hnt (And.intro hnot_gsc (theorem34_of_defined_S0_derivations r5Prec_global (fun h hf0 hdef => ?_)))
  cases h with
  | z0 => exact False.elim (hc0 hdef) | s => exact False.elim (hcs hdef) | nil | cons | fromS => cases hf0
  | add =>
    refine Exists.intro [nvar 0, nvar 1] (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl ?_))
    exact r5_expand_N (x := nvar 0) (y := nvar 2) rfl rfl (List.Mem.head _) (notMem_of_listMemB_false rfl)
      (dSimp (stepRoot (rl := r5Rule4) (by simp [ex28TRS]) _
          (r5Sub_ws rfl hwZ rfl (WellSorted.var (nvar 1)) rfl hwNil) rfl rfl)
        (dDel0 (lpoGt_of_mem_arg (List.Mem.tail _ (List.Mem.head [])))))
      (dSimp (stepRoot (rl := r5Rule5) (by simp [ex28TRS]) _
          (r5Sub_ws rfl (WellSorted.var (nvar 2)) rfl (WellSorted.var (nvar 1)) rfl hwNil) rfl rfl)
        (dDecomp1 hcs (dDel0 (lpoGt_app_arg R5Sym.add [] [.var (nvar 1)] (lpoGt_of_mem_arg (List.Mem.head []))))))
  | sum =>
    refine Exists.intro [nvar 0, lvar 1] (And.intro (noDup2 (fun h => by cases h)) (And.intro rfl ?_))
    refine r5_expand_N (x := nvar 0) (y := nvar 2) rfl rfl (List.Mem.head _) (notMem_of_listMemB_false rfl)
      (dSimp (stepRoot (rl := r5Rule1) (by simp [ex28TRS]) _
        (r5Sub_ws rfl hwZ rfl hwZ rfl (WellSorted.var (lvar 1))) rfl rfl) (dDecomp0 hc0)) ?_
    refine r5_expand_L (x := lvar 1) (y := nvar 3) (ys := lvar 4) (z := nvar 5)
      rfl rfl rfl rfl (fun h => by cases h) (List.Mem.tail _ (List.Mem.head []))
      (notMem_of_listMemB_false rfl) (notMem_of_listMemB_false rfl) (notMem_of_listMemB_false rfl)
      (dSimp (stepRoot (rl := r5Rule2) (by simp [ex28TRS]) _
        (r5Sub_ws rfl (WellSorted.var (nvar 2)) rfl hwZ rfl hwNil) rfl rfl) (dDecomp0 hc0)) ?_ ?_
    . refine dSimp (stepRoot (rl := r5Rule3) (by simp [ex28TRS]) _ (r5Sub_ws rfl (WellSorted.var (nvar 2))
        rfl (WellSorted.var (nvar 3)) rfl (WellSorted.var (lvar 4))) rfl rfl) ?_
      refine dDel0 (lpoGt.prec_gt (by simp [r5Rank]) (fun tj htj => ?_))
      rcases (mem_cons_iff tj _ _).mp htj with rfl | h2
      . exact lpoGt.var_mem (mem_of_listMemB_true rfl) (fun h => by cases h)
      . rcases (mem_cons_iff tj _ _).mp h2 with rfl | hn
        . refine lpoGt.lex_gt (pre := []) (post1 := [r5Cons (.var (nvar 3)) (.var (lvar 4))])
            (post2 := [.var (lvar 4)]) rfl rfl rfl (lpoGt_of_mem_arg (List.Mem.head [])) (fun uk huk => ?_)
          rcases (mem_cons_iff uk _ _).mp huk with rfl | h3
          . exact lpoGt.var_mem (mem_of_listMemB_true rfl) (fun h => by cases h)
          . rcases (mem_cons_iff uk _ _).mp h3 with rfl | hn2
            . exact lpoGt.var_mem (mem_of_listMemB_true rfl) (fun h => by cases h)
            . exact False.elim ((mem_nil_iff uk).mp hn2)
        . exact False.elim ((mem_nil_iff tj).mp hn)
    . refine dSimp (Step.arg (Sig := r5Sig) R5Sym.sum [r5S (.var (nvar 2))] []
        (stepRoot (rl := r5Rule6) (by simp [ex28TRS]) _
          (r5Sub_ws rfl (WellSorted.var (nvar 5)) rfl hwZ rfl hwNil) rfl rfl)) ?_
      refine dSimp (stepRoot (rl := r5Rule3) (by simp [ex28TRS]) _
        (r5Sub_ws rfl (WellSorted.var (nvar 2)) rfl (WellSorted.var (nvar 5)) rfl
          (ws1 (Sig := r5Sig) R5Sym.fromS rfl (ws1 (Sig := r5Sig) R5Sym.s rfl (WellSorted.var (nvar 5))))) rfl rfl) ?_
      have hgt_x5 : lpoGt r5Prec (r5Sum (r5S (.var (nvar 2))) (r5From (.var (nvar 5)))) (.var (nvar 5)) :=
        lpoGt.var_mem (mem_of_listMemB_true rfl) (fun h => by cases h)
      refine dDel0 (lpoGt.prec_gt (by simp [r5Rank]) (fun tj htj => ?_))
      rcases (mem_cons_iff tj _ _).mp htj with rfl | h2
      . exact hgt_x5
      . rcases (mem_cons_iff tj _ _).mp h2 with rfl | hn
        . refine lpoGt.lex_gt (pre := []) (post1 := [r5From (.var (nvar 5))])
            (post2 := [r5From (r5S (.var (nvar 5)))]) rfl rfl rfl
            (lpoGt_of_mem_arg (List.Mem.head [])) (fun uk huk => ?_)
          rcases (mem_cons_iff uk _ _).mp huk with rfl | h3
          . exact lpoGt.var_mem (mem_of_listMemB_true rfl) (fun h => by cases h)
          . rcases (mem_cons_iff uk _ _).mp h3 with rfl | hn2
            . refine lpoGt.prec_gt (by simp [r5Rank]) (fun wl hwl => ?_)
              rcases (mem_cons_iff wl _ _).mp hwl with rfl | hn3
              . refine lpoGt.prec_gt (by simp [r5Rank]) (fun z0 hz0 => ?_)
                rcases (mem_cons_iff z0 _ _).mp hz0 with rfl | hn4
                . exact hgt_x5
                . exact False.elim ((mem_nil_iff z0).mp hn4)
              . exact False.elim ((mem_nil_iff wl).mp hn3)
            . exact False.elim ((mem_nil_iff uk).mp hn2)
        . exact False.elim ((mem_nil_iff tj).mp hn)

/-! ## Section 7: Example 36 (Appendix A Non-Terminating TRS R6) -/
/-- Function symbols `{f, a, b, c}` for Appendix A Example 36 (`R6`). -/
inductive R6Sym : Type where | f : R6Sym | a : R6Sym | b : R6Sym | c : R6Sym deriving DecidableEq
/-- Single-sort signature `S = {A}` for Example 36 (`R6`). -/
def r6Sig : Signature :=
  { SortTy := Unit, Sym := R6Sym, argSorts := fun sym => match sym with | .f => [()] | _ => [], resSort := fun _ => () }
/-- Decidable sort equality instance for `r6Sig`. -/
instance : DecidableEq r6Sig.SortTy := inferInstanceAs (DecidableEq Unit)
/-- Constant `a` in `r6Sig`. -/
abbrev r6A : Term Unit R6Sym := .app .a []
/-- Constant `b` in `r6Sig`. -/
abbrev r6B : Term Unit R6Sym := .app .b []
/-- Constant `c` in `r6Sig`. -/
abbrev r6C : Term Unit R6Sym := .app .c []
/-- Unary `f(t)` in `r6Sig`. -/
abbrev r6F (t : Term Unit R6Sym) : Term Unit R6Sym := .app .f [t]
/-- Rule (1) of `R6`: `a -> b`. -/
def r6Rule1 : Rule r6Sig :=
  mkRuleG r6A r6B (fun h => h) (ws0 (Sig := r6Sig) R6Sym.a rfl) (ws0 (Sig := r6Sig) R6Sym.b rfl) rfl rfl
/-- Rule (2) of `R6`: `f(f(b)) -> c`. -/
def r6Rule2 : Rule r6Sig :=
  mkRuleG (r6F (r6F r6B)) r6C (fun h => h)
    (ws1 (Sig := r6Sig) R6Sym.f rfl (ws1 (Sig := r6Sig) R6Sym.f rfl (ws0 (Sig := r6Sig) R6Sym.b rfl)))
    (ws0 (Sig := r6Sig) R6Sym.c rfl) rfl rfl
/-- Rule (3) of `R6`: `b -> f(b)`. -/
def r6Rule3 : Rule r6Sig :=
  mkRuleG r6B (r6F r6B) (fun h => h) (ws0 (Sig := r6Sig) R6Sym.b rfl)
    (ws1 (Sig := r6Sig) R6Sym.f rfl (ws0 (Sig := r6Sig) R6Sym.b rfl)) rfl rfl
/-- Rule (4) of `R6`: `f(c) -> c`. -/
def r6Rule4 : Rule r6Sig :=
  mkRuleG (r6F r6C) r6C (fun h => h) (ws1 (Sig := r6Sig) R6Sym.f rfl (ws0 (Sig := r6Sig) R6Sym.c rfl))
    (ws0 (Sig := r6Sig) R6Sym.c rfl) rfl rfl
/-- TRS `R6` of Appendix A Example 36. -/
def ex36TRS : TRS r6Sig := [r6Rule1, r6Rule2, r6Rule3, r6Rule4]
/-- Precedence rank for `R6`: `f, a, b > c`. -/
def r6Rank : R6Sym -> Nat | .c => 0 | .f | .a | .b => 1
/-- Global precedence `r6Prec x y := r6Rank y < r6Rank x` for `R6`. -/
abbrev r6Prec (x y : R6Sym) : Prop := r6Rank y < r6Rank x
/-- The unique constructor of `R6` is `c`. -/
theorem ex36_isCtor_iff (sym : R6Sym) : IsCtor r6Sig ex36TRS sym <-> sym = .c := by
  have hd_a : IsDefined r6Sig ex36TRS .a := Exists.intro r6Rule1 (And.intro (by simp [ex36TRS]) rfl)
  have hd_f : IsDefined r6Sig ex36TRS .f := Exists.intro r6Rule2 (And.intro (by simp [ex36TRS]) rfl)
  have hd_b : IsDefined r6Sig ex36TRS .b := Exists.intro r6Rule3 (And.intro (by simp [ex36TRS]) rfl)
  constructor
  . intro hc; cases sym with
    | c => rfl | a => exact False.elim (hc hd_a) | f => exact False.elim (hc hd_f) | b => exact False.elim (hc hd_b)
  . intro h hd; subst h; match hd with
    | .intro rl hrl => simp only [ex36TRS, mem_cons_iff, mem_nil_iff, or_false] at hrl
                       rcases hrl.1 with rfl | rfl | rfl | rfl <;> cases hrl.2
/-- `r6Prec` is a valid `GlobalPrec` (`D > C`) for `R6`. -/
theorem r6Prec_global : GlobalPrec r6Sig ex36TRS r6Prec :=
  globalPrec_of_rank (Sig := r6Sig) r6Rank (fun x y hdef hc => by
    have hy := (ex36_isCtor_iff y).mp hc; subst hy
    cases x with | c => exact False.elim ((ex36_isCtor_iff .c).mpr rfl hdef) | _ => simp [r6Rank])
/-- **Example 36 (Kikuchi and Aoto 2021, Appendix A):**
`R6 = {a -> b, f(f(b)) -> c, b -> f(b), f(c) -> c}` is non-terminating (`b -> f(b) -> ...`) yet
globally sufficiently complete via Theorem 12. -/
theorem example36_R6_nonterminating_and_globalSC :
    Not (Terminating r6Sig ex36TRS) /\ GlobalSC r6Sig ex36TRS := by
  have hcc : IsCtor r6Sig ex36TRS .c := (ex36_isCtor_iff .c).mpr rfl
  have hnt : Not (Terminating r6Sig ex36TRS) :=
    not_terminating_of_embed (.app R6Sym.f [] .hole []) r6B
      (stepRoot (rl := r6Rule3) (by simp [ex36TRS]) idSubst (wellSortedSubst_id r6Sig) rfl rfl)
  have hb_to_empty : forall H, RedStar (DerivStep r6Sig ex36TRS r6Prec) [{ term := r6B, guard := H }] [] := fun H =>
    dSimp (stepRoot (rl := r6Rule3) (by simp [ex36TRS]) idSubst (wellSortedSubst_id r6Sig) rfl rfl)
      (dSimp (Step.arg (Sig := r6Sig) R6Sym.f [] []
          (stepRoot (rl := r6Rule3) (by simp [ex36TRS]) idSubst (wellSortedSubst_id r6Sig) rfl rfl))
        (dSimp (stepRoot (rl := r6Rule2) (by simp [ex36TRS]) idSubst (wellSortedSubst_id r6Sig) rfl rfl)
          (dDecomp0 hcc)))
  refine And.intro hnt (theorem12_of_defined_derivations r6Prec_global (fun h hdef => ?_))
  cases h with
  | c => exact False.elim (hcc hdef)
  | b => exact Exists.intro [] (And.intro NoDupList.nil (And.intro rfl (hb_to_empty _)))
  | a => exact Exists.intro [] (And.intro NoDupList.nil (And.intro rfl
      (dSimp (stepRoot (rl := r6Rule1) (by simp [ex36TRS]) idSubst (wellSortedSubst_id r6Sig) rfl rfl)
        (hb_to_empty _))))
  | f =>
    refine Exists.intro [uvar 0] (And.intro (noDup1 _) (And.intro rfl ?_))
    exact dExp [(R6Sym.c, [])] (List.Mem.head [])
      (fun g hg _ => by rw [(ex36_isCtor_iff g).mp hg]; exact Exists.intro [] (List.Mem.head _))
      (fun g xs hbr => by
        simp only [mem_cons_iff, mem_nil_iff, or_false] at hbr
        have hg := (Prod.mk.inj hbr).1; have hxs := (Prod.mk.inj hbr).2; subst hg; subst hxs
        exact brValid0 hcc rfl rfl)
      (dCons (dSimp (stepRoot (rl := r6Rule4) (by simp [ex36TRS]) idSubst (wellSortedSubst_id r6Sig) rfl rfl)
        (dDecomp0 hcc)) (RedStar.refl []))

end PNP.KikuchiAoto21
