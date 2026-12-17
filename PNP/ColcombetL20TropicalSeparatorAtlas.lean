/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ColcombetL20TropicalTreeCore
import PNP.ColcombetL20ProjectiveCore
import PNP.ColcombetL20SeparatorTheorem

/-!
# Colcombet–Lombardy (STACS 2020) Tropical Tree Separator Atlas

Top-level entry point for the formalization of Thomas Colcombet and Sylvain Lombardy,
*"Unambiguous Separators for Tropical Tree Automata"*, *STACS 2020*, LIPIcs 154, Art. 32,
pp. 32:1–32:13 (`doi:10.4230/LIPIcs.STACS.2020.32`, `arXiv:1910.02164v1`). Weights range over
an arbitrary Archimedean linearly ordered abelian group (`ℤ`, `ℚ`, `ℝ`, …); no real numbers are
used.

1. **Terms, automata, runs, semantics (`ColcombetL20TropicalTreeCore`)**: the exact count of
   terms of bounded height (`termCount`), gluing of runs along contexts, and the agreement of
   max-plus and min-plus semantics for unambiguous automata.
2. **Sections 3.2–3.3 (`ColcombetL20ProjectiveCore`)**: Lemma 3 (the projective automaton),
   refinement with shift (Definition 4, Facts 6–7, Lemma 8), Lemma 9 with Claim 10 (and a
   counterexample over the non-Archimedean `ℤ ×ₗ ℤ`), and the repaired Lemma 11 and
   Corollary 12.
3. **Section 3.4 and Theorems 1–2 (`ColcombetL20SeparatorTheorem`)**: the computable
   separator `separator A_max A_min`, Lemmas 13–15, Theorem 2 without the equal-support
   assumption, Theorem 1 (Lombardy–Mairesse) for trees, the exact state count, and negative
   controls for the defects of the paper.

Each declaration below restates a result of the three modules under one namespace.
-/

namespace PNP.ColcombetL20Atlas

open PNP.ColcombetL20 PNP.ColcombetL20.TreeAuto

section Generic

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

omit [IsOrderedAddMonoid G] in
/-- **Lemma 3:** for every `P` and term `t`, `A_pro` has a run over `t` to `(Reach(t), P)`,
and two runs with the same second component coincide; `Reach` is computed bottom-up and
`Prod` top-down. -/
theorem lemma3 (M : TreeAuto G A Q) :
    (∀ (t : Term A) (P : Finset Q), Nonempty ((M.proAuto).Run t (M.reach t, P))) ∧
    (∀ (t : Term A) (q₁ q₂ : Finset Q × Finset Q) (r₁ : (M.proAuto).Run t q₁)
      (r₂ : (M.proAuto).Run t q₂), q₁.2 = q₂.2 →
        (⟨q₁, r₁⟩ : Σ q, (M.proAuto).Run t q) = ⟨q₂, r₂⟩) ∧
    (∀ (a : A) (ch : Fin (RankedAlphabet.rank a) → Term A),
      M.reach (.node a ch) = M.reachStep a fun i => M.reach (ch i)) ∧
    (∀ (c : Ctx A) (e : Step A),
      M.prodSet (c ++ [e]) = M.prodStep e.a (fun j => M.reach (e.ch j)) (M.prodSet c) e.i) :=
  ⟨M.lemma3_exists_run, M.lemma3_unique_run, M.reach_node, M.prodSet_snoc⟩

/-- **Facts 6–7 and Lemma 8:** refinement with shift is reflexive, transitive, and a
congruence for the projective transitions. -/
theorem refinement_facts (M : TreeAuto G A Q) (pol : Q → Bool) (hpol : M.PolResp pol) :
    (∀ (P : Finset Q) (s : Term A), M.Refines pol P s s 0) ∧
    (∀ (P : Finset Q) (s t u : Term A) (x y : G), M.Refines pol P s t x →
      M.Refines pol P t u y → M.Refines pol P s u (x + y)) ∧
    (∀ (a : A) (ss ts : Fin (RankedAlphabet.rank a) → Term A) (P : Finset Q)
      (xs : Fin (RankedAlphabet.rank a) → G),
      (∀ i, M.Refines pol (M.prodStep a (fun j => M.reach (ts j)) P i) (ss i) (ts i) (xs i)) →
        M.Refines pol P (.node a ss) (.node a ts) (∑ i, xs i)) :=
  ⟨refines_refl, fun _ _ _ _ _ _ h₁ h₂ => refines_trans h₁ h₂,
    fun _ _ _ _ _ h => M.lemma8_refines_node pol hpol h⟩

/-- **Lemma 9 and Corollary 12** over an Archimedean group: a shift separating max loops
from min loops exists, and every term is refined by a term of height at most
`pumpK Q = 2^|Q| · |Q → Q|`. -/
theorem pumping [IsArchimedeanOrderedAddGroup G] (M : TreeAuto G A Q) (pol : Q → Bool)
    (hpol : M.PolResp pol) (hsep : M.PolSep pol) :
    (∀ (P R : Finset Q), M.IsProductive P → M.IsReachable R → ∀ m : Ctx A, ∃ x : G,
      (∀ p ∈ P, p ∈ R → pol p = true → ∀ w, (p, w) ∈ M.ctxRuns m p → w ≤ x) ∧
      (∀ q ∈ P, q ∈ R → pol q = false → ∀ w, (q, w) ∈ M.ctxRuns m q → x ≤ w)) ∧
    (∀ (P : Finset Q), M.IsProductive P → ∀ s : Term A,
      ∃ (t : Term A) (x : G), t.height ≤ pumpK Q ∧ M.Refines pol P s t x) ∧
    pumpK Q = 2 ^ Fintype.card Q * Fintype.card (Q → Q) :=
  ⟨fun _ _ hP hR m => M.lemma9 pol hpol hsep hP hR m,
    fun _ hP s => M.cor12 pol hpol hsep hP s, pumpK_eq⟩

/-- **Lemmas 13–15** for any representative map (canonical or not): `A_sep` is unambiguous,
its runs refine their input with shift equal to their weight, and it separates. -/
theorem sep_lemmas [DecidableEq A] [LetterEnum A] (M : TreeAuto G A Q) (pol : Q → Bool)
    (k : ℕ) (sr : Finset Q → Term A → Option (Term A × G)) (hsr : M.IsRepMap pol k sr)
    (hpol : M.PolResp pol) (hsep : M.PolSep pol) :
    (M.sepAuto pol k sr).Unambiguous ∧
    (∀ (s : Term A) (q : SepState A Q k) (r : (M.sepAuto pol k sr).Run s q),
      M.Refines pol q.1.1 s q.1.2 r.weight) ∧
    ∀ s : Term A, OptLeBot (M.semMaxPol pol s) ((M.sepAuto pol k sr).semMax s) ∧
      OptLe ((M.sepAuto pol k sr).semMax s) (M.semMinPol pol s) ∧
      (((M.sepAuto pol k sr).semMax s).isSome ↔ (M.semMaxPol pol s).isSome) :=
  ⟨sepAuto_unambiguous hsr, fun _ _ r => lemma14_refines hsr hpol r,
    fun s => lemma15_correct hsr hpol hsep s⟩

/-- The search-based map `srSearch` is a representative map for the bound `pumpK Q`. -/
theorem srSearch_isRepMap [IsArchimedeanOrderedAddGroup G] [LetterEnum A]
    (M : TreeAuto G A Q) (pol : Q → Bool) (hpol : M.PolResp pol) (hsep : M.PolSep pol) :
    M.IsRepMap pol (pumpK Q) (M.srSearch pol (pumpK Q)) :=
  M.srSearch_isRepMap pol hpol hsep

end Generic

section Main

variable {G A Qx Qn : Type} [RankedAlphabet A] [DecidableEq A] [LetterEnum A]
variable [Fintype Qx] [DecidableEq Qx] [Fintype Qn] [DecidableEq Qn]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **Theorem 2 (separation for tropical tree automata):** for `⟦A_max⟧ ≤ ⟦A_min⟧` over an
Archimedean group, the computable automaton `separator A_max A_min` is unambiguous, has the
support of `A_max`, and satisfies `⟦A_max⟧ ≤ ⟦A_sep⟧ ≤ ⟦A_min⟧`. -/
theorem theorem2 [Fintype (Qx ⊕ Qn)] [IsArchimedeanOrderedAddGroup G]
    (Mx : TreeAuto G A Qx) (Mn : TreeAuto G A Qn) (h : ∀ t, OptLe (Mx.semMax t) (Mn.semMin t)) :
    (separator Mx Mn).Unambiguous ∧ ∀ t : Term A,
      OptLeBot (Mx.semMax t) ((separator Mx Mn).semMax t) ∧
      OptLe ((separator Mx Mn).semMax t) (Mn.semMin t) ∧
      (separator Mx Mn).semMax t = (separator Mx Mn).semMin t ∧
      (((separator Mx Mn).semMax t).isSome ↔ (Mx.semMax t).isSome) :=
  theorem2_separator Mx Mn h

/-- **Theorem 2 over `ℤ`.** -/
theorem theorem2_int (Mx : TreeAuto ℤ A Qx) (Mn : TreeAuto ℤ A Qn)
    (h : ∀ t, OptLe (Mx.semMax t) (Mn.semMin t)) :
    ∃ (Qs : Type) (_ : Fintype Qs) (_ : DecidableEq Qs) (As : TreeAuto ℤ A Qs),
      As.Unambiguous ∧ ∀ t : Term A,
        OptLeBot (Mx.semMax t) (As.semMax t) ∧ OptLe (As.semMax t) (Mn.semMin t) ∧
        As.semMax t = As.semMin t ∧ ((As.semMax t).isSome ↔ (Mx.semMax t).isSome) :=
  theorem2_exists Mx Mn h

/-- **Theorem 1 (Lombardy–Mairesse, for trees):** a function computed by both a max-plus and
a min-plus automaton is computed by an unambiguous tropical automaton. -/
theorem theorem1 [IsArchimedeanOrderedAddGroup G] (Mx : TreeAuto G A Qx) (Mn : TreeAuto G A Qn)
    (h : ∀ t, Mx.semMax t = Mn.semMin t) :
    ∃ (Qs : Type) (_ : Fintype Qs) (_ : DecidableEq Qs) (As : TreeAuto G A Qs),
      As.Unambiguous ∧ ∀ t, As.semMax t = Mx.semMax t :=
  theorem1_lombardy_mairesse Mx Mn h

end Main

/-- **Exact counts:** `termCount A k` terms of height at most `k`, and `2^|Q| · termCount A k`
states of `A_sep`. -/
theorem exact_counts {A Q : Type} [RankedAlphabet A] [Fintype A] [DecidableEq A] [LetterEnum A]
    [Fintype Q] [DecidableEq Q] (k : ℕ) :
    (boundedTerms (A := A) k).card = termCount A k ∧
      Fintype.card (SepState A Q k) = 2 ^ Fintype.card Q * termCount A k :=
  ⟨card_boundedTerms k, card_sepState k⟩

/-- **Negative controls for the paper's defects:** (a) Lemma 9 fails over the
non-Archimedean group `ℤ ×ₗ ℤ`; (b) a reachable set need not be productive (Lemma 11);
(c) with `L(A_max) ⊊ L(A_min)` the paper's final weight `⟦A_max⟧(t)` is undefined
(Section 3.4); (d) the term-count bound `a^(c^k)` fails for words and binary trees. -/
theorem negative_controls :
    (¬ ∃ x : LexZZ,
        (∀ p ∈ lexAuto.prodSet [], p ∈ lexAuto.reach leafE → id p = true →
          ∀ w, (p, w) ∈ lexAuto.ctxRuns ctxA p → w ≤ x) ∧
        (∀ q ∈ lexAuto.prodSet [], q ∈ lexAuto.reach leafE → id q = false →
          ∀ w, (q, w) ∈ lexAuto.ctxRuns ctxA q → x ≤ w)) ∧
    (constAuto.IsReachable {false} ∧ ¬ constAuto.IsProductive {false}) ∧
    ((∀ t, OptLe (emptyMax.semMax t) (fullMin.semMin t)) ∧ (∀ t, emptyMax.semMax t = none) ∧
      fullMin.semMin leafC = some 0) ∧
    (2 ^ (1 ^ 2) < termCount UnaryAlpha 2 ∧ 4 ^ (2 ^ 3) < termCount BinAlpha 3) :=
  ⟨lemma9_fails_lex.2.2.2.2.2, ⟨reachable_not_productive.1, reachable_not_productive.2.1⟩,
    paper_final_weight_undefined, ⟨termCount_unary_gt 2 le_rfl, termCount_bin_three.2⟩⟩

end PNP.ColcombetL20Atlas
