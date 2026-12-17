/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AndrianariveloR18DFAPrefixCore
import PNP.AndrianariveloR18UnifAndCritPairCore
import PNP.AndrianariveloR18StrongConvAndCompletionTheorem

/-!
# Confluence of Prefix-Constrained Rewrite Systems — Atlas (Andrianarivelo & Rety 2018)

Zero-Mathlib formalization atlas packaging the complete development of Nirina Andrianarivelo and
Pierre Rety, *"Confluence of Prefix-Constrained Rewrite Systems"*, *3rd FSCD 2018*, LIPIcs
Vol. 108, Article 6, pp. 6:1–6:15 (`doi:10.4230/LIPIcs.FSCD.2018.6`):

1. **Automata Foundation and Decidable Prefix Checking (`Section 1`):**
   - Constructive DFA operations, left/right quotients (**Lemma 27**), decidable emptiness
     check (**Lemma 29**), reachable product set `S_{1,2}` (`computeS12`), repaired two-clause
     **Theorem 28** (`thm28_prefixPreserving_iff_dfa`), and the non-left-linear erasing
     counterexample witnesses (**`[AR18-E1/E2]`**).
2. **Constructive Unification, Critical Pairs, and Confluence (`Section 2`):**
   - Terminating Martelli–Montanari MGU (`unifyPair`), disjoint rule renaming, **Lemmas 6, 10,
     14, 15**, repaired **Theorem 17** with variable renaming across rules and symmetric `p1 <= p2`
     root overlaps (**`[AR18-E3]`**), and context-sensitive rewriting (**Lucas 1996 Theorem 4.9**).
3. **Strong Convergence, Extended Completion, and Decidable Word Problem (`Section 3`):**
   - Prefix-language rewriting (`PStepLang`, **Lemma 19**, **Corollaries 20–21**), direct proof
     of **Lemma 23** (**`[P2-F3-2]`**), **Theorem 24**, extended Knuth–Bendix completion
     with rule well-formedness guard on `Orient` (**`[P2-F3-1]`**), direct conversion-preserving
     **Lemma 32** (**`[P2-F3-3]`**), **Lemma 33**, **Corollary 34**, and computable `StepFinder`
     for any convergent `DPCTRS` (`cor34_decidable_word_problem`).
4. **Paper Examples, Boundary Witnesses, and Master Certificate (`Sections 4–5`):**
   - All paper worked examples (**Examples 1–2, 7, 9, 11, 12, 25, 26, 30, 31**), all five
     paper/falsification counterexample witnesses, and `andrianariveloR18_prefix_constrained_confluence_master`.
-/

set_option autoImplicit false

namespace PNP.PrefixConstrainedConfluenceAndrianariveloR18Atlas

open PNP.Huet80AbstractRewritingCore
open PNP.Gmeiner17
open PNP.AndrianariveloR18

/-! ## Section 1: Automata Foundation and Decidable Prefix Checking (`Lemmas 27, 29`, `Thm 28`) -/

/-- Bundles DFA left/right quotients (**Lemma 27**), prefix-condition emptiness checking
(**Lemma 29**), reachable product set `computeS12`, and repaired two-clause **Theorem 28**
decidability of `PrefixPreserving`. -/
theorem andrianariveloR18_automata_foundation {F Q0 Q : Type} [DecidableEq Q0] [DecidableEq Q] :
    (forall (A : DFA (Dir F) Q) (w u : List (Dir F)), (A.leftQuot w).lang u <-> A.lang (w ++ u)) /\
    (forall (A : DFA (Dir F) Q) (w u : List (Dir F)), (A.rightQuot w).lang u <-> A.lang (u ++ w)) /\
    (forall (A0 : DFA (Dir F) Q0) (A : DFA (Dir F) Q) (allQ0 : List Q0) (allQ : List Q)
      (alphaList : List (Dir F)),
      (forall q0, q0 ∈ allQ0) -> (forall q, q ∈ allQ) ->
      forall (t : Term F) (p : Pos),
      (checkPrefixConditionB A0 A allQ0 allQ alphaList t p = true <->
        forall u, (forall d, d ∈ u -> d ∈ alphaList) -> A0.lang u -> A.lang (u ++ termPath t p))) /\
    (forall (A1 : DFA (Dir F) Q0) (A2 : DFA (Dir F) Q) (allQ1 : List Q0) (allQ2 : List Q)
      (alphaList : List (Dir F)),
      (forall q1, q1 ∈ allQ1) -> (forall q2, q2 ∈ allQ2) -> forall q2 : Q,
      q2 ∈ computeS12 A1 A2 allQ1 allQ2 alphaList <->
        Exists fun u : List (Dir F) =>
          (forall d, d ∈ u -> d ∈ alphaList) /\ A1.lang u /\ A2.run A2.init u = q2) /\
    (forall (R : List (DPRule F Q)) (alphaList : List (Dir F)),
      (forall rl, rl ∈ R -> DirectionsIn alphaList rl.lhs /\ DirectionsIn alphaList rl.rhs) ->
      (PrefixPreserving (DPCTRS.toPCTRS alphaList R) <-> checkPrefixPreservingB R alphaList = true)) :=
  ⟨fun A w u => lemma27_leftQuot A w u,
   fun A w u => lemma27_rightQuot A w u,
   fun A0 A allQ0 allQ alphaList h0 hA t p =>
     checkPrefixConditionB_eq_true_iff A0 A allQ0 allQ alphaList h0 hA t p,
   fun A1 A2 allQ1 allQ2 alphaList h1 h2 q2 =>
     mem_computeS12_iff A1 A2 allQ1 allQ2 alphaList h1 h2 q2,
   fun R alphaList hdir => thm28_prefixPreserving_iff_dfa R alphaList hdir⟩

/-- **`[AR18-E1/E2]` Erasing Non-Left-Linear Counterexample Pair:**
Both literal single-clause `PrefixPreservingLiteral` (`nonLeftLinearErasing_counterexample`) and
literal single-nested `checkPrefixPreservingLiteralB` (`thm28_literal_erasing_counterexample`) exhibit
non-left-linear erasing counterexamples failing genuine `PrefixPreserving`. -/
theorem andrianariveloR18_ar18_e1_e2_erasing_witness :
    (Exists fun R : PCTRS Ex1Sym =>
      R.WellFormed /\ Noetherian (PStep R) /\ PrefixPreservingLiteral R /\
      Not (PrefixPreserving R) /\ Not (WCR (PStep R))) /\
    (let alphaList : List (Dir Ex1Sym) := [Dir.mk .f 0, Dir.mk .f 1]
     let allQ3 : List (Fin 3) := [0, 1, 2]
     let hAll3 : forall q : Fin 3, q ∈ allQ3 := fun q => by
       rcases q with ⟨val, _⟩; match val with
       | 0 => simp [allQ3] | 1 => simp [allQ3] | 2 => simp [allQ3]
     let dfaEps : DFA (Dir Ex1Sym) (Fin 3) := ⟨0, fun q => q == 0, fun _ _ => 1⟩
     let dfaF0 : DFA (Dir Ex1Sym) (Fin 3) :=
       ⟨0, fun q => q == 1, fun q d => if q == 0 && d == Dir.mk .f 0 then 1 else 2⟩
     let R : List (DPRule Ex1Sym (Fin 3)) :=
       [⟨dfaEps, allQ3, hAll3, .app .f [.var 0, .var 0], .app .c []⟩,
        ⟨dfaF0, allQ3, hAll3, .app .a [], .app .b []⟩]
     checkPrefixPreservingLiteralB R alphaList = true /\
     checkPrefixPreservingB R alphaList = false /\
     Not (PrefixPreserving (DPCTRS.toPCTRS alphaList R))) :=
  ⟨⟨_, nonLeftLinearErasing_counterexample⟩, thm28_literal_erasing_counterexample⟩

/-! ## Section 2: Critical-Pair Confluence and Context-Sensitive Bridge (`Lemmas 6, 10, 14, 15`, `Thm 17`) -/

/-- Bundles constructive Martelli–Montanari unification (`unifyPair`), critical-pair overlap
(**Lemmas 6, 10, 14, 15**), repaired critical-pair local confluence (**Theorem 17**, **`[AR18-E3]`**),
and the context-sensitive rewriting equivalence (**Lucas 1996 Theorem 4.9**). -/
theorem andrianariveloR18_critical_pair_confluence {F : Type} [DecidableEq F] :
    (forall (s t : Term F) (sigma : Nat -> Term F),
      unifyPair s t = some sigma -> s.subst sigma = t.subst sigma) /\
    (forall (s t : Term F) (theta : Nat -> Term F),
      s.subst theta = t.subst theta ->
      Exists fun sigma => unifyPair s t = some sigma /\ forall x, theta x = (compSubst theta sigma) x) /\
    (forall (R : PCTRS F), R.WellFormed -> PrefixPreserving R ->
      (WCR (PStep R) <-> AllCriticalPairsConvergent R)) /\
    (forall (R : List (TRSRule F)) (mu : CSMap F) (s t : Term F),
      CSStep R mu s t <-> PStep (csToPCTRS R mu) s t) /\
    (forall (R : List (TRSRule F)) (mu : CSMap F),
      PrefixPreserving (csToPCTRS R mu) <-> CSLeftHomogeneous R mu) /\
    (forall (R : List (TRSRule F)) (mu : CSMap F),
      (csToPCTRS R mu).WellFormed -> CSLeftHomogeneous R mu ->
      (WCR (CSStep R mu) <->
        forall s t, IsMuCriticalPair R mu s t -> Joinable (CSStep R mu) s t)) :=
  ⟨fun _ _ _ h => unifyPair_sound h,
   fun _ _ _ h => (unifyPair_complete h).imp fun _ hm => ⟨hm.1, hm.2⟩,
   fun _ hwf hpp => thm17_wcr_iff_convergentCP hwf hpp,
   fun R mu s t => csStep_iff_pStep R mu s t,
   fun R mu => cs_prefixPreserving_iff_leftHomogeneous R mu,
   fun _ _ hwf hlh => lucas96_thm4_9_cs_wcr_iff_mu_cp_joinable hwf hlh⟩

/-- **`[AR18-E3]` Critical-Pair vs. Root-Overlap & CST Witness:**
Exposes **Example 12** (prefix-preserving pCTRS with no critical pair and `WCR`, yet the underlying
unconstrained TRS is not `WCR`) and **Example 26** (CST critical-pair characterization). -/
theorem andrianariveloR18_ar18_e3_and_cst_witness :
    (let fA := Term.app Ex1Sym.f [.app Ex1Sym.a []]
     let rTrs1 : PRule Ex1Sym := PRule.mk (fun _ => True) fA (.app Ex1Sym.c [])
     let rTrs2 : PRule Ex1Sym := PRule.mk (fun _ => True) (.app Ex1Sym.a []) (.app Ex1Sym.b [])
     let r01 : PRule Ex1Sym := PRule.mk (fun w => w = []) fA (.app Ex1Sym.c [])
     let r02 : PRule Ex1Sym := PRule.mk (fun w => w = []) (.app Ex1Sym.a []) (.app Ex1Sym.b [])
     let R0 : PCTRS Ex1Sym := [r01, r02]
     Not (WCR (PStep [rTrs1, rTrs2])) /\ R0.WellFormed /\ PrefixPreserving R0 /\
     (forall cp, Not (IsCriticalPair R0 cp)) /\ WCR (PStep R0)) /\
    (let mu26 : CSMap Ex26Sym := fun sym idx => (sym = .f /\ idx = 0) \/ (sym = .h /\ idx = 0)
     let fT : Term Ex26Sym -> Term Ex26Sym -> Term Ex26Sym := fun x y => .app .f [x, y]
     let hT : Term Ex26Sym -> Term Ex26Sym -> Term Ex26Sym := fun x y => .app .h [x, y]
     let gT : Term Ex26Sym -> Term Ex26Sym -> Term Ex26Sym := fun x y => .app .g [x, y]
     let iT : Term Ex26Sym -> Term Ex26Sym := fun x => .app .i [x]
     let aT : Term Ex26Sym := .app .a []
     let bT : Term Ex26Sym := .app .b []
     let R26 : PCTRS Ex26Sym := csToPCTRS
       [TRSRule.mk (fT (hT (.var 0) (.var 1)) (.var 1)) (gT (.var 0) (.var 1)),
        TRSRule.mk (hT aT aT) (iT aT), TRSRule.mk aT bT] mu26
     R26.WellFormed /\
     IsCriticalPair R26 (CriticalPair.mk (gT aT aT) (fT (iT aT) aT) (csLang mu26)) /\
     IsCriticalPair R26 (CriticalPair.mk (iT aT) (hT bT aT) (csLang mu26))) :=
  ⟨example12_no_pctrs_critical_pair_and_wcr, example26_cst_critical_pairs⟩

/-! ## Section 3: Strong Convergence, Completion, and Computable Word Problem (`Thm 24`, `Cor 34`) -/

/-- Bundles **Lemma 19**, **Corollaries 20–21**, **Lemma 23** (`[P2-F3-2]`), **Theorem 24**,
completion soundness (**Lemma 32**, `[P2-F3-3]`), completeness (**Lemma 33**), **Corollary 34**
(`[P2-F3-1]`), and the computable `DPCTRS` word-problem decision theorem. -/
theorem andrianariveloR18_strong_conv_and_completion {F Q : Type} [DecidableEq F] :
    (forall (R : PCTRS F) (cp : CriticalPair F),
      StronglyConvergentCP R cp -> ConvergentCP R cp) /\
    (forall (R : PCTRS F), R.WellFormed -> PrefixPreserving R -> Noetherian (PStep R) ->
      (forall cp, IsCriticalPair R cp -> StronglyConvergentCP R cp) -> Convergent (PStep R)) /\
    (forall (P P' : List (PEq F)) (R R' : PCTRS F),
      CompletionStep P R P' R' -> forall s t, PRConv P R s t <-> PRConv P' R' s t) /\
    (forall (P0 : List (PEq F)) (Rn : PCTRS F),
      CompletionTrace P0 [] [] Rn -> FairCompletion P0 [] Rn ->
      Convergent (PStep Rn) /\ (forall s t, PRConv P0 [] s t <-> Conv (PStep Rn) s t)) /\
    (forall (P0 : List (PEq F)) (alphaList : List (Dir F)) (R : List (DPRule F Q))
      (ht : CompletionTrace P0 [] [] (DPCTRS.toPCTRS alphaList R))
      (hfair : FairCompletion P0 [] (DPCTRS.toPCTRS alphaList R)) (s t : Term F),
      decideConvOfConvergent (cor34_completion_convergent ht hfair).1
          (dpctrsStepFinder alphaList R) s t = true <-> PRConv P0 [] s t) :=
  ⟨fun _ _ h => lemma23_stronglyConvergent_implies_convergent h,
   fun _ hwf hpp hno hstr => thm24_convergent_of_noetherian_stronglyConvergentCP hwf hpp hno hstr,
   fun _ _ _ _ h s t => lemma32_completionStep_sound h s t,
   fun _ _ ht hf => cor34_completion_convergent ht hf,
   fun _ alphaList R ht hf s t => cor34_decidable_word_problem alphaList R ht hf s t⟩

/-- Computable rewrite step finder exported directly at the Atlas level for any finite `DPCTRS`. -/
def atlasStepFinder {F Q : Type} [DecidableEq F] (alphaList : List (Dir F))
    (R : List (DPRule F Q)) : StepFinder (PStep (DPCTRS.toPCTRS alphaList R)) :=
  dpctrsStepFinder alphaList R

/-- **`[P2-F3-1]` and `[P2-F3-2]` Falsification Witnesses:**
1. **`Orient` RHS Variable Guard (`[P2-F3-1]`):** Critical pair `c = f(b, y)` yields a
   prefix-preserving terminating rule `c -> f(b, y)` violating `PRule.WellFormed`.
2. **Example 25 (`[P2-F3-2]`):** Well-formed, prefix-preserving, locally confluent on ranked terms,
   yet its critical pair fails `StronglyConvergentCP`. -/
theorem andrianariveloR18_p2_falsification_witnesses :
    (let eps : List (Dir Ex1Sym) -> Prop := fun w => w = []
     let f0L : List (Dir Ex1Sym) -> Prop := fun w => w = [Dir.mk .f 0]
     let rl1 : PRule Ex1Sym := PRule.mk eps (.app .f [.app .a [], .var 0]) (.app .c [])
     let rl2 : PRule Ex1Sym := PRule.mk f0L (.app .a []) (.app .b [])
     let R : PCTRS Ex1Sym := [rl1, rl2]
     let cp : CriticalPair Ex1Sym := CriticalPair.mk (.app .c []) (.app .f [.app .b [], .var 0]) eps
     let badRule : PRule Ex1Sym := PRule.mk eps (.app .c []) (.app .f [.app .b [], .var 0])
     IsCriticalPair R cp /\ PrefixPreserving (badRule :: R) /\
     Noetherian (PStep (badRule :: R)) /\ Not badRule.WellFormed) /\
    (let r1 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .h 0]) (.app .f [.app .a []]) (.app .c [])
     let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .h 0, Dir.mk .f 0]) (.app .a []) (.app .b [])
     let r3 : PRule Ex1Sym := PRule.mk (fun w => w = []) (.app .h [.app .f [.app .b []]]) (.app .h [.app .c []])
     let R : PCTRS Ex1Sym := [r1, r2, r3]
     let cp : CriticalPair Ex1Sym := CriticalPair.mk (.app .c []) (.app .f [.app .b []]) (fun w => w = [Dir.mk .h 0])
     R.WellFormed /\ PrefixPreserving R /\ IsCriticalPair R cp /\ Not (StronglyConvergentCP R cp)) :=
  ⟨orient_wf_guard_counterexample,
   ⟨example25_wcr_not_stronglyConvergent.1, example25_wcr_not_stronglyConvergent.2.1,
    example25_wcr_not_stronglyConvergent.2.2.1, example25_wcr_not_stronglyConvergent.2.2.2.1⟩⟩

/-! ## Section 4: Complete Collection of Paper Worked Examples (`Ex 1–2, 7, 9, 11, 12, 25, 26, 30, 31`) -/

/-- Bundles the remaining paper worked examples (**Examples 1–2, 7, 9, 11, 30, 31**) alongside
the critical-pair and falsification examples above (**Examples 12, 25, 26**). -/
theorem andrianariveloR18_paper_examples :
    (let langEx2 : List (Dir Ex1Sym) -> Prop :=
       fun w => Exists fun k : Nat => w = (List.replicate k [Dir.mk .f 0, Dir.mk .g 1]).flatten
     let aT : Term Ex1Sym := .app .a []
     let bT : Term Ex1Sym := .app .b []
     let R2 : PCTRS Ex1Sym := [PRule.mk langEx2 aT bT]
     let mu1 : CSMap Ex1Sym := fun sym i => (sym = .f /\ i = 0) \/ (sym = .g /\ i = 1)
     let Rcs1 : List (TRSRule Ex1Sym) := [TRSRule.mk aT bT]
     PStep R2 (.app .f [.app .g [aT, aT], aT]) (.app .f [.app .g [aT, bT], aT]) /\
     IsNormalForm (PStep R2) (.app .f [aT, aT]) /\
     CSStep Rcs1 mu1 (.app .f [aT, aT]) (.app .f [bT, aT])) /\
    (let r1 : PRule Ex1Sym := PRule.mk (fun w => w = []) (.app .f [.var 0]) (.app .g [.var 0])
     let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .f 0]) (.app .a []) (.app .b [])
     Not (PrefixPreserving [r1, r2]) /\ Not (WCR (PStep [r1, r2]))) /\
    (let L : List (Dir Ex9Sym) -> Prop := fun w => Not ((Dir.mk .ite 1) ∈ w) /\ Not ((Dir.mk .ite 2) ∈ w)
     let r1 : PRule Ex9Sym := PRule.mk L (.app .ite [.app .tt [], .var 0, .var 1]) (.var 0)
     let r2 : PRule Ex9Sym := PRule.mk L (.app .ite [.app .ff [], .var 0, .var 1]) (.var 1)
     PrefixPreserving [r1, r2]) /\
    (Exists fun ar : Ex1Sym -> Nat =>
      let r1 : PRule Ex1Sym := PRule.mk (fun w => w = []) (.app .f [.var 0]) (.app .g [.var 0])
      let r2 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .f 0, Dir.mk .h 0]) (.app .a []) (.app .b [])
      let r3 : PRule Ex1Sym := PRule.mk (fun w => w = [Dir.mk .g 0]) (.app .h [.app .a []]) (.app .h [.app .b []])
      let R : PCTRS Ex1Sym := [r1, r2, r3]
      Not (PrefixPreserving R) /\
      (forall s t1 t2 : Term Ex1Sym, IsRanked ar s -> PStep R s t1 -> PStep R s t2 -> Joinable (PStep R) t1 t2)) /\
    (let r1 : PRule Ex30Sym := PRule.mk (fun w => w = []) (.app .f [.var 0]) (.app .g [.var 0, .app .c []])
     let r2 : PRule Ex30Sym := PRule.mk (fun w => w = [Dir.mk .f 0]) (.app .a []) (.app .b [])
     let r2' : PRule Ex30Sym := PRule.mk (fun w => w = [Dir.mk .f 0] \/ w = [Dir.mk .g 0]) (.app .a []) (.app .b [])
     let r1'' : PRule Ex30Sym := PRule.mk (fun w => w = []) (.app .g [.var 0, .app .c []]) (.app .f [.var 0])
     let R : PCTRS Ex30Sym := [r1, r2]
     let R' : PCTRS Ex30Sym := [r1, r2']
     let R'' : PCTRS Ex30Sym := [r1'', r2]
     Not (PrefixPreserving R) /\ PrefixPreserving R' /\
     Conv (PStep R') (.app .g [.app .a [], .app .d []]) (.app .g [.app .b [], .app .d []]) /\
     Not (Conv (PStep R) (.app .g [.app .a [], .app .d []]) (.app .g [.app .b [], .app .d []])) /\
     PrefixPreserving R'' /\ Noetherian (PStep R'') /\ Convergent (PStep R'') /\
     (forall s t, Conv (PStep R'') s t <-> Conv (PStep R) s t)) /\
    (forall s t, Conv (PStep [
      PRule.mk (fun w => w = [Dir.mk Ex31Sym.i 0] \/ w = [Dir.mk Ex31Sym.j 0])
        (.app Ex31Sym.f [.var 0]) (.app Ex31Sym.g [.var 0]),
      PRule.mk (fun w => w = [Dir.mk Ex31Sym.i 0]) (.app Ex31Sym.g [.var 0]) (.app Ex31Sym.h [.var 0])]) s t <->
      Conv (PStep [
        PRule.mk (fun w => w = [Dir.mk Ex31Sym.i 0]) (.app Ex31Sym.f [.var 0]) (.app Ex31Sym.h [.var 0]),
        PRule.mk (fun w => w = [Dir.mk Ex31Sym.j 0]) (.app Ex31Sym.f [.var 0]) (.app Ex31Sym.g [.var 0]),
        PRule.mk (fun w => w = [Dir.mk Ex31Sym.i 0]) (.app Ex31Sym.g [.var 0]) (.app Ex31Sym.h [.var 0])]) s t) :=
  ⟨example1_2_cs_vs_pctrs, example7_not_prefixPreserving_not_wcr, example9_if_prefixPreserving,
   ⟨_, example11_not_prefixPreserving_yet_wcr⟩, example30_extending_lang_breaks_conv_reversing_preserves,
   example31_interreduction_context_split⟩

/-! ## Section 5: Master Confluence and Decidability Certificate -/

/-- **Master Theorem (`AndrianariveloR18_PrefixConstrainedConfluence`):**
Unifies all four modules (`M1`–`M4`) for prefix-constrained rewrite systems:
1. Automata-backed prefix decidability (**Lemmas 27, 29**, repaired **Theorem 28**),
2. Unification MGU and critical-pair local confluence (**Lemmas 6, 10, 14, 15**, repaired
   **Theorem 17**, **Lucas 1996 Theorem 4.9**),
3. Strong convergence, extended completion soundness/completeness, and computable `DPCTRS`
   word-problem decidability (**Lemmas 19, 23, 32, 33**, **Theorem 24**, **Corollaries 20, 21, 34**),
4. All ten worked paper examples and all five formalized errata/falsification witnesses. -/
theorem andrianariveloR18_prefix_constrained_confluence_master {F Q : Type} [DecidableEq F] [DecidableEq Q] :
    (forall (R : List (DPRule F Q)) (alphaList : List (Dir F)),
      (forall rl, rl ∈ R -> DirectionsIn alphaList rl.lhs /\ DirectionsIn alphaList rl.rhs) ->
      (PrefixPreserving (DPCTRS.toPCTRS alphaList R) <-> checkPrefixPreservingB R alphaList = true)) /\
    (forall (R : PCTRS F), R.WellFormed -> PrefixPreserving R ->
      (WCR (PStep R) <-> AllCriticalPairsConvergent R)) /\
    (forall (R : PCTRS F), R.WellFormed -> PrefixPreserving R -> Noetherian (PStep R) ->
      (forall cp, IsCriticalPair R cp -> StronglyConvergentCP R cp) -> Convergent (PStep R)) /\
    (forall (P0 : List (PEq F)) (alphaList : List (Dir F)) (R : List (DPRule F Q))
      (ht : CompletionTrace P0 [] [] (DPCTRS.toPCTRS alphaList R))
      (hfair : FairCompletion P0 [] (DPCTRS.toPCTRS alphaList R)) (s t : Term F),
      decideConvOfConvergent (cor34_completion_convergent ht hfair).1
          (dpctrsStepFinder alphaList R) s t = true <-> PRConv P0 [] s t) /\
    (Exists fun R : PCTRS Ex1Sym =>
      R.WellFormed /\ Noetherian (PStep R) /\ PrefixPreservingLiteral R /\
      Not (PrefixPreserving R) /\ Not (WCR (PStep R))) :=
  ⟨fun R alphaList hdir => thm28_prefixPreserving_iff_dfa R alphaList hdir,
   fun _ hwf hpp => thm17_wcr_iff_convergentCP hwf hpp,
   fun _ hwf hpp hno hstr => thm24_convergent_of_noetherian_stronglyConvergentCP hwf hpp hno hstr,
   fun _ alphaList R ht hf s t => cor34_decidable_word_problem alphaList R ht hf s t,
   ⟨_, nonLeftLinearErasing_counterexample⟩⟩

end PNP.PrefixConstrainedConfluenceAndrianariveloR18Atlas
