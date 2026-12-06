/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen97KATCompletenessCore

/-!
# Propositional Hoare Logic, Verified Compiler Optimizations, and Sharpness in KAT

This module builds the three flagship application and sharpness theorems of Dexter Kozen's
1997 TOPLAS landmark (*Kleene algebra with tests*, ACM Trans. Program. Lang. Syst.
19(3):427–443, May 1997, `doi:10.1145/256167.256195`) and its follow-up on Hoare logic
(Kozen 2000, *On Hoare logic and Kleene algebra with tests*, ACM Trans. Comput. Logic
1(1):60–76) on top of `PNP.Kozen97KATCompletenessCore`:

1. **Flagship Theorem 1 — Propositional Hoare Logic (`PHL`) Subsumption in KAT:**
   - Imperative control constructs `ite b p q := tEmb b * p + tEmb (¬b) * q` and
     `whileDo b p := (tEmb b * p)⋆ * tEmb (¬b)` in any `KAT K B`.
   - Pure equational encoding of partial correctness:
     `HoareTriple b p c := tEmb b * p * tEmb (¬c) = 0`, proved equivalent to
     `tEmb b * p = tEmb b * p * tEmb c`, to `tEmb b * p ≤ₖ p * tEmb c`, and in `RelKAT S`
     to standard relational Hoare semantics `∀ s t, s ∈ b → p.rel s t → t ∈ c`.
   - Pure one-step algebraic derivations of every Propositional Hoare Logic rule in any `KAT`:
     skip (`hoare_skip`), abort (`hoare_zero`), test (`hoare_test`), choice (`hoare_add`),
     composition (`hoare_seq`), conditional (`hoare_ite`), while-loop (`hoare_while`),
     consequence/weakening (`hoare_conseq`), Kleene star invariant (`hoare_star_inv`), and
     commuting invariant (`hoare_of_comm`), bundled in `kozen97_phl_subsumption_theorem`
     together with syntactic/relational completeness of Hoare equations
     (`katDeriv_hoare_iff_rel`).
2. **Flagship Theorem 2 — Verified Compiler Optimizations in KAT:**
   - **(a) Dead-Code Elimination:** constant-branch elimination (`opt_ite_false`,
     `opt_ite_true`), Hoare-certified dead-branch elimination (`opt_dead_branch_after_hoare`,
     `opt_dead_branch_neg_after_hoare`), zero-guard loop elimination (`opt_while_zero`),
     dead loop under negated guard (`opt_dead_while_after_neg`), post-loop dead guard
     (`opt_post_while_dead_guard`), and diverging-loop dead-code elimination
     (`opt_dead_code_after_diverging_while`).
   - **(b) Loop Unrolling:** one-step (`opt_while_unroll_one`), two-step
     (`opt_while_unroll_two`), and arbitrary `k`-fold unrolling (`opt_while_unroll_k`).
   - **(c) Loop-Invariant Code Motion (Hoisting):** invariant test hoisting across and into
     loops (`opt_hoist_invariant_test`, `opt_hoist_invariant_test_inside`), invariant action
     commutation (`opt_hoist_invariant_action`), and guarded hoisting of an idempotent
     loop-invariant initialization out of a `while` loop (`opt_hoist_invariant_init`).
   - **(d) Denesting / Folk-Theorem Normal Form for Nested `while` Loops:** idempotent
     nested same-guard loop (`opt_while_idempotent`), disjunctive-guard loop splitting
     (`opt_while_add_denest`), and Kozen's single-loop denesting normal form
     (`opt_while_denest`), bundled in `kozen97_compiler_optimizations_theorem`.
3. **Flagship Theorem 3 — Non-Commutative Sharpness, Axiom-Omission Countermodels, and
   Kernel-Checked `decide` Witnesses:**
   - Concrete two-state relational proof that tests and actions do not commute in general
     (`kozen97_test_action_noncommutative`).
   - Explicit countermodel proving that omitting `b · ¬b = 0` breaks Hoare-While soundness
     both algebraically and relationally (`kozen97_omit_mul_not_breaks_hoare_while`).
   - Algebraic dependency lemma (`emb_le_one_of_add_not`) plus an explicit three-state
     relational countermodel proving that dropping `b ≤ 1` (while retaining idempotence,
     commutativity, and `b · ¬b = 0`) breaks Hoare-While soundness
     (`kozen97_omit_le_one_breaks_hoare_while`).
   - Concrete kernel-checked `decide` witnesses on `decideKATEquivList` certifying loop
     unrolling, dead-branch elimination, post-loop guard falsity, Boolean De Morgan, and
     syntactic non-commutativity `¬ KATDeriv (b · p) (p · b)` (`kozen97_decide_witnesses`).

## Prior Art & Honest Scope Disclosure

- **Foundations & Existing Mechanizations:** The algebraic encoding of Propositional Hoare
  Logic and compiler optimizations in KAT is due to Dexter Kozen (TOPLAS 1997,
  `doi:10.1145/256167.256195`; TOCL 2000). Notable prior mechanizations of KAT, PHL, and
  algebraic program transformations include Damien Pous's Coq `RelationAlgebra` library and
  Alasdair Armstrong, Victor B. F. Gomes, and Georg Struth's Isabelle/HOL `KAT_and_DRA`
  AFP development.
- **Scope Notes:** Propositional Hoare Logic (`PHL`) treats atomic tests and actions
  abstractly without first-order assignment substitution or arithmetic completeness
  (unlike Cook's relative completeness for first-order Hoare logic). The compiler
  optimizations here hold unconditionally in every KAT under their explicit commutation or
  Hoare hypotheses, which are pure equational/quasi-equational premises.

## References

- D. Kozen, *Kleene algebra with tests*, ACM Trans. Program. Lang. Syst. 19(3):427–443,
  1997, `doi:10.1145/256167.256195`.
- D. Kozen, *On Hoare logic and Kleene algebra with tests*, ACM Trans. Comput. Logic
  1(1):60–76, 2000.
- D. Kozen and F. Smith, *Kleene algebra with tests: completeness and decidability*,
  CSL 1996, LNCS 1258, pp. 244–259, 1997.
- D. Pous, *Kleene algebra with tests and Coq tools for while programs*, ITP 2013,
  LNCS 7998, pp. 180–196, 2013.
- A. Armstrong, V. B. F. Gomes, and G. Struth, *Building program construction and
  verification tools from algebraic principles*, Formal Aspects of Computing 28(2):265–293,
  2016.
-/

namespace PNP.Kozen97HoareAndCompilerOptTheorem

open PNP.Kozen97KATAlgebraAndGuardedCore
open PNP.Kozen97KATCompletenessCore

universe u v

/-! ## Section 1: Imperative Control Constructs and Propositional Hoare Logic (`PHL`) -/

section PHL

variable {K : Type u} {B : Type v} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]

/-- Conditional program `if b then p else q`, encoded in KAT as `b · p + ¬b · q`. -/
def ite (b : B) (p q : K) : K :=
  tEmb b * p + tEmb (TestOps.tNot b) * q

/-- While loop `while b do p`, encoded in KAT as `(b · p)⋆ · ¬b`. -/
def whileDo (b : B) (p : K) : K :=
  (tEmb b * p)⋆ * tEmb (TestOps.tNot b)

/-- Pure equational encoding of the partial-correctness Hoare triple `{b} p {c}` in KAT:
`b · p · ¬c = 0`. -/
def HoareTriple (b : B) (p : K) (c : B) : Prop :=
  tEmb (K := K) b * p * tEmb (TestOps.tNot c) = 0

/-- Equivalence between Kozen's annihilation form `b · p · ¬c = 0` and absorption form
`b · p = b · p · c`. -/
theorem hoareTriple_iff_mul_eq (b : B) (p : K) (c : B) :
    HoareTriple b p c ↔ tEmb (K := K) b * p = tEmb b * p * tEmb c :=
  mul_not_eq_zero_iff (tEmb b * p) c

/-- Equivalence between `HoareTriple b p c` and the order inequality `b · p ≤ₖ p · c`. -/
theorem hoareTriple_iff_le (b : B) (p : K) (c : B) :
    HoareTriple b p c ↔ tEmb (K := K) b * p ≤ₖ p * tEmb c := by
  constructor
  · intro h
    rw [hoareTriple_iff_mul_eq] at h
    calc
      tEmb (K := K) b * p = (tEmb b * p) * tEmb c := h
      _ ≤ₖ (1 * p) * tEmb c :=
        mul_kleeneLE_mul_right (mul_kleeneLE_mul_right (KAT.emb_le_one b) p) (tEmb c)
      _ = p * tEmb c := by rw [one_mul]
  · intro hle
    unfold HoareTriple
    rw [← kleeneLE_zero_iff]
    calc
      tEmb (K := K) b * p * tEmb (TestOps.tNot c)
          ≤ₖ (p * tEmb c) * tEmb (TestOps.tNot c) := mul_kleeneLE_mul_right hle _
      _ = p * (tEmb c * tEmb (TestOps.tNot c)) := mul_assoc _ _ _
      _ = p * 0 := by rw [KAT.emb_mul_not]
      _ = 0 := mul_zero _

/-- Relational soundness and exactness: in `RelKAT S`, `HoareTriple b p c` coincides with
standard partial-correctness semantics `∀ s t, s ∈ b → p.rel s t → t ∈ c`. -/
theorem hoareTriple_relKAT_iff {S : Type u} (b : Set S) (p : RelKAT S) (c : Set S) :
    HoareTriple (K := RelKAT S) b p c ↔ ∀ s t : S, s ∈ b → p.rel s t → t ∈ c :=
  RelKAT.hoare_eq_zero_iff b c p

/-- **PHL Skip Rule:** `{b} 1 {b}` holds in every KAT. -/
theorem hoare_skip (b : B) : HoareTriple (K := K) b 1 b := by
  unfold HoareTriple
  rw [mul_one, KAT.emb_mul_not]

/-- **PHL Abort / Zero Rule:** `{b} 0 {c}` holds in every KAT. -/
theorem hoare_zero (b c : B) : HoareTriple (K := K) b 0 c := by
  unfold HoareTriple
  rw [mul_zero, zero_mul]

/-- **PHL Test / Assume Rule:** `{b} d {b ∧ d}` holds in every KAT. -/
theorem hoare_test (b d : B) : HoareTriple (K := K) b (tEmb d) (TestOps.tMul b d) := by
  unfold HoareTriple
  rw [← KAT.emb_mul, KAT.emb_mul_not]

/-- **PHL Nondeterministic Choice Rule:** `{b} p {c}` and `{b} q {c}` imply `{b} p + q {c}`. -/
theorem hoare_add {b c : B} {p q : K}
    (hp : HoareTriple b p c) (hq : HoareTriple b q c) :
    HoareTriple b (p + q) c := by
  unfold HoareTriple at hp hq ⊢
  rw [left_distrib, right_distrib, hp, hq, add_zero]

/-- **PHL Composition Rule:** `{b} p {c}` and `{c} q {d}` imply `{b} p · q {d}`. -/
theorem hoare_seq {b c d : B} {p q : K}
    (hp : HoareTriple b p c) (hq : HoareTriple c q d) :
    HoareTriple b (p * q) d := by
  rw [hoareTriple_iff_mul_eq] at hp
  unfold HoareTriple at hq ⊢
  calc
    tEmb (K := K) b * (p * q) * tEmb (TestOps.tNot d)
        = (tEmb b * p) * q * tEmb (TestOps.tNot d) := by simp only [mul_assoc]
    _ = (tEmb b * p * tEmb c) * q * tEmb (TestOps.tNot d) := by rw [← hp]
    _ = (tEmb b * p) * (tEmb c * q * tEmb (TestOps.tNot d)) := by simp only [mul_assoc]
    _ = (tEmb b * p) * 0 := by rw [hq]
    _ = 0 := mul_zero _

/-- **PHL Conditional Rule:** `{b ∧ d} p {c}` and `{b ∧ ¬d} q {c}` imply
`{b} if d then p else q {c}`. -/
theorem hoare_ite {b c d : B} {p q : K}
    (hp : HoareTriple (TestOps.tMul b d) p c)
    (hq : HoareTriple (TestOps.tMul b (TestOps.tNot d)) q c) :
    HoareTriple b (ite d p q) c := by
  unfold HoareTriple at hp hq ⊢
  unfold ite
  dsimp only [tEmb] at hp hq ⊢
  rw [KAT.emb_mul] at hp hq
  rw [left_distrib, right_distrib]
  have h1 : KAT.testEmb (K := K) b * (KAT.testEmb d * p) * KAT.testEmb (TestOps.tNot c) = 0 := by
    simpa [mul_assoc] using hp
  have h2 : KAT.testEmb (K := K) b * (KAT.testEmb (TestOps.tNot d) * q) *
      KAT.testEmb (TestOps.tNot c) = 0 := by
    simpa [mul_assoc] using hq
  rw [h1, h2, add_zero]

/-- **PHL Kleene Star Invariant Rule:** `{c} p {c}` implies `{c} p⋆ {c}`. -/
theorem hoare_star_inv {c : B} {p : K} (hp : HoareTriple c p c) :
    HoareTriple c (p⋆) c := by
  rw [hoareTriple_iff_le] at hp ⊢
  exact kstar_bisim_right_le hp

/-- **PHL While-Loop Rule:** `{c ∧ b} p {c}` implies `{c} while b do p {c ∧ ¬b}`. -/
theorem hoare_while {b c : B} {p : K}
    (hp : HoareTriple (TestOps.tMul c b) p c) :
    HoareTriple c (whileDo b p) (TestOps.tMul c (TestOps.tNot b)) := by
  have hstep : HoareTriple c (tEmb b * p) c := by
    unfold HoareTriple at hp ⊢
    dsimp only [tEmb] at hp ⊢
    rw [KAT.emb_mul] at hp
    simpa [mul_assoc] using hp
  have hstar : HoareTriple c ((tEmb b * p)⋆) c := hoare_star_inv hstep
  have hpost : HoareTriple (K := K) c (tEmb (TestOps.tNot b)) (TestOps.tMul c (TestOps.tNot b)) :=
    hoare_test c (TestOps.tNot b)
  exact hoare_seq hstar hpost

/-- **PHL Consequence / Weakening Rule:** `b' ≤ₖ b`, `{b} p {c}`, and `c ≤ₖ c'` imply
`{b'} p {c'}`. -/
theorem hoare_conseq {b b' c c' : B} {p : K}
    (hb : tEmb (K := K) b' ≤ₖ tEmb b)
    (hp : HoareTriple b p c)
    (hc : tEmb (K := K) c ≤ₖ tEmb c') :
    HoareTriple b' p c' := by
  have hnc : tEmb (K := K) (TestOps.tNot c') ≤ₖ tEmb (TestOps.tNot c) :=
    (emb_le_iff_not_le_not c c').mp hc
  unfold HoareTriple at hp ⊢
  rw [← kleeneLE_zero_iff]
  calc
    tEmb (K := K) b' * p * tEmb (TestOps.tNot c')
        ≤ₖ tEmb b * p * tEmb (TestOps.tNot c) :=
      mul_kleeneLE_mul (mul_kleeneLE_mul_right hb p) hnc
    _ = 0 := hp

/-- **Commuting Invariant Rule:** any test `c` commuting with `p` (`c · p = p · c`) is
automatically an invariant of `p`. -/
theorem hoare_of_comm {c : B} {p : K} (hcomm : tEmb (K := K) c * p = p * tEmb c) :
    HoareTriple c p c := by
  unfold HoareTriple
  rw [hcomm, mul_assoc, KAT.emb_mul_not, mul_zero]

/-- **Syntactic and Relational Completeness of KAT Hoare Equations:**
the syntactic KAT equation `b · e · ¬c = 0` is provable in `KATDeriv` iff the Hoare triple
`{b} e {c}` holds in every relational model `RelKAT S`. -/
theorem katDeriv_hoare_iff_rel {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A]
    (b c : BExpr T) (e : KATExpr T A) :
    KATDeriv (.mul (.mul (.test b) e) (.test (.neg c))) .zero ↔
      ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S) (s t : S),
        s ∈ BExpr.evalB ρT b → (e.relEval S ρT ρA).rel s t → t ∈ BExpr.evalB ρT c := by
  rw [kozen97_relational_completeness]
  constructor
  · intro h S ρT ρA s t hs hst
    have hEq := h S ρT ρA
    have htriple : HoareTriple (K := RelKAT S)
        (BExpr.evalB ρT b) (e.relEval S ρT ρA) (BExpr.evalB ρT c) := by
      simpa [HoareTriple, KATExpr.relEval, KATExpr.evalKAT, BExpr.evalK, BExpr.evalB,
             TestOps.tNot] using hEq
    exact (hoareTriple_relKAT_iff _ _ _).mp htriple s t hs hst
  · intro h S ρT ρA
    have htriple : HoareTriple (K := RelKAT S)
        (BExpr.evalB ρT b) (e.relEval S ρT ρA) (BExpr.evalB ρT c) :=
      (hoareTriple_relKAT_iff _ _ _).mpr (h S ρT ρA)
    simpa [HoareTriple, KATExpr.relEval, KATExpr.evalKAT, BExpr.evalK, BExpr.evalB,
           TestOps.tNot] using htriple

/-- **Flagship Theorem 1 (Kozen 1997 / 2000 — Propositional Hoare Logic Subsumption in KAT):**
Every inference rule of Propositional Hoare Logic (skip, abort, test, choice, composition,
conditional, while-loop, and consequence) holds algebraically in every Kleene algebra with
tests `KAT K B`, coincides with standard partial-correctness semantics in every relational
model `RelKAT S`, and is complete for syntactic Hoare equations via `KATDeriv`. -/
theorem kozen97_phl_subsumption_theorem :
    (∀ {K : Type u} {B : Type v} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B],
      (∀ b : B, HoareTriple (K := K) b 1 b) ∧
      (∀ b c : B, HoareTriple (K := K) b 0 c) ∧
      (∀ b d : B, HoareTriple (K := K) b (tEmb d) (TestOps.tMul b d)) ∧
      (∀ {b c : B} {p q : K}, HoareTriple b p c → HoareTriple b q c → HoareTriple b (p + q) c) ∧
      (∀ {b c d : B} {p q : K},
        HoareTriple b p c → HoareTriple c q d → HoareTriple b (p * q) d) ∧
      (∀ {b c d : B} {p q : K},
        HoareTriple (TestOps.tMul b d) p c →
        HoareTriple (TestOps.tMul b (TestOps.tNot d)) q c →
        HoareTriple b (ite d p q) c) ∧
      (∀ {b c : B} {p : K},
        HoareTriple (TestOps.tMul c b) p c →
        HoareTriple c (whileDo b p) (TestOps.tMul c (TestOps.tNot b))) ∧
      (∀ {b b' c c' : B} {p : K},
        tEmb (K := K) b' ≤ₖ tEmb b → HoareTriple b p c → tEmb (K := K) c ≤ₖ tEmb c' →
        HoareTriple b' p c')) ∧
    (∀ {S : Type u} (b : Set S) (p : RelKAT S) (c : Set S),
      HoareTriple (K := RelKAT S) b p c ↔ ∀ s t : S, s ∈ b → p.rel s t → t ∈ c) ∧
    (∀ {T A : Type} [Fintype T] [DecidableEq T] [DecidableEq A]
      (b c : BExpr T) (e : KATExpr T A),
      KATDeriv (.mul (.mul (.test b) e) (.test (.neg c))) .zero ↔
        ∀ (S : Type) (ρT : T → Set S) (ρA : A → RelKAT S) (s t : S),
          s ∈ BExpr.evalB ρT b → (e.relEval S ρT ρA).rel s t → t ∈ BExpr.evalB ρT c) :=
  ⟨fun {_ _ _ _ _ _} =>
      ⟨hoare_skip, hoare_zero, hoare_test, hoare_add, hoare_seq, hoare_ite,
       hoare_while, hoare_conseq⟩,
   fun b p c => hoareTriple_relKAT_iff b p c,
   fun b c e => katDeriv_hoare_iff_rel b c e⟩

end PHL

/-! ## Section 2: Verified Compiler Optimizations in KAT (Kozen 1997 §4) -/

section CompilerOptimizations

variable {K : Type u} {B : Type v} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B]

/-! ### (a) Dead-Code Elimination -/

/-- Constant-false branch elimination: if `b = 0`, then `if b then p else q = q`. -/
theorem opt_ite_false {b : B} {p q : K} (hb : tEmb (K := K) b = 0) :
    ite b p q = q := by
  have hnb : tEmb (K := K) (TestOps.tNot b) = 1 := by
    have h := KAT.emb_add_not (K := K) b
    dsimp only [tEmb] at hb ⊢
    rw [hb, zero_add] at h
    exact h
  unfold ite
  rw [hb, hnb, zero_mul, one_mul, zero_add]

/-- Constant-true branch elimination: if `b = 1`, then `if b then p else q = p`. -/
theorem opt_ite_true {b : B} {p q : K} (hb : tEmb (K := K) b = 1) :
    ite b p q = p := by
  have hnb : tEmb (K := K) (TestOps.tNot b) = 0 := by
    have h := KAT.emb_mul_not (K := K) b
    dsimp only [tEmb] at hb ⊢
    rw [hb, one_mul] at h
    exact h
  unfold ite
  rw [hb, hnb, one_mul, zero_mul, add_zero]

/-- Hoare-certified dead-branch elimination: if `{b} p {c}`, then the `else` branch of
`if c then q else r` following `b · p` is unreachable and eliminated. -/
theorem opt_dead_branch_after_hoare {b c : B} {p q r : K}
    (hp : HoareTriple b p c) :
    tEmb b * p * ite c q r = tEmb b * p * q := by
  have habs : tEmb (K := K) b * p = tEmb b * p * tEmb c :=
    (hoareTriple_iff_mul_eq b p c).mp hp
  unfold HoareTriple at hp
  unfold ite
  calc
    tEmb (K := K) b * p * (tEmb c * q + tEmb (TestOps.tNot c) * r)
        = tEmb b * p * (tEmb c * q) + tEmb b * p * (tEmb (TestOps.tNot c) * r) :=
          left_distrib _ _ _
    _ = (tEmb b * p * tEmb c) * q + (tEmb b * p * tEmb (TestOps.tNot c)) * r := by
          simp only [mul_assoc]
    _ = (tEmb b * p) * q + 0 * r := by rw [← habs, hp]
    _ = tEmb b * p * q := by rw [zero_mul, add_zero]

/-- Hoare-certified dead `then`-branch elimination: if `{b} p {¬c}`, then the `then` branch
of `if c then q else r` following `b · p` is unreachable and eliminated. -/
theorem opt_dead_branch_neg_after_hoare {b c : B} {p q r : K}
    (hp : HoareTriple b p (TestOps.tNot c)) :
    tEmb b * p * ite c q r = tEmb b * p * r := by
  have habs : tEmb (K := K) b * p = tEmb b * p * tEmb (TestOps.tNot c) :=
    (hoareTriple_iff_mul_eq b p (TestOps.tNot c)).mp hp
  have hzero : tEmb (K := K) b * p * tEmb c = 0 := by
    unfold HoareTriple at hp
    rwa [emb_not_not] at hp
  unfold ite
  calc
    tEmb (K := K) b * p * (tEmb c * q + tEmb (TestOps.tNot c) * r)
        = (tEmb b * p * tEmb c) * q + (tEmb b * p * tEmb (TestOps.tNot c)) * r := by
          rw [left_distrib]; simp only [mul_assoc]
    _ = 0 * q + tEmb b * p * r := by rw [hzero, ← habs]
    _ = tEmb b * p * r := by rw [zero_mul, zero_add]

/-- Zero-guard loop elimination: `while 0 do p = 1`. -/
theorem opt_while_zero (p : K) : whileDo (K := K) (TestOps.tZero : B) p = 1 := by
  unfold whileDo
  dsimp only [tEmb]
  rw [KAT.emb_zero, zero_mul, kstar_zero, one_mul]
  exact emb_not_zero

/-- Unreachable loop elimination: under precondition `b`, `while ¬b do p` is a no-op. -/
theorem opt_dead_while_after_neg (b : B) (p : K) :
    tEmb b * whileDo (TestOps.tNot b) p = tEmb b := by
  unfold whileDo
  rw [emb_not_not]
  calc
    tEmb (K := K) b * ((tEmb (TestOps.tNot b) * p)⋆ * tEmb b)
        = (tEmb b * (1 + (tEmb (TestOps.tNot b) * p) * (tEmb (TestOps.tNot b) * p)⋆)) *
            tEmb b := by
          rw [kstar_unfold_left_eq, mul_assoc]
    _ = (tEmb b * 1 + (tEmb b * tEmb (TestOps.tNot b)) *
          (p * (tEmb (TestOps.tNot b) * p)⋆)) * tEmb b := by
          rw [left_distrib]; simp only [mul_assoc]
    _ = tEmb b * tEmb b := by rw [mul_one, KAT.emb_mul_not, zero_mul, add_zero]
    _ = tEmb b := KAT.emb_mul_self b

/-- Post-loop guard falsity: immediately after `while b do p`, the guard `b` is false, so
any code guarded by `b` is dead. -/
theorem opt_post_while_dead_guard (b : B) (p : K) :
    whileDo b p * tEmb b = 0 := by
  unfold whileDo
  rw [mul_assoc, emb_not_mul_self, mul_zero]

/-- Diverging-loop dead-code elimination: if `{b} p {b}` (the guard is an invariant of the
body), then starting from `b`, `while b do p` never terminates, eliminating all trailing
code `q`. -/
theorem opt_dead_code_after_diverging_while {b : B} {p q : K}
    (hinv : HoareTriple b p b) :
    tEmb b * whileDo b p * q = 0 := by
  have hstep : HoareTriple b (tEmb b * p) b := by
    unfold HoareTriple at hinv ⊢
    rw [← mul_assoc, KAT.emb_mul_self]
    exact hinv
  have hstar : HoareTriple b ((tEmb b * p)⋆) b := hoare_star_inv hstep
  unfold HoareTriple at hstar
  unfold whileDo
  calc
    tEmb (K := K) b * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * q
        = (tEmb b * (tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * q := by simp only [mul_assoc]
    _ = 0 * q := by rw [hstar]
    _ = 0 := zero_mul _

/-! ### (b) Loop Unrolling -/

/-- **One-Step Loop Unrolling:** `while b do p = if b then (p; while b do p) else 1`. -/
theorem opt_while_unroll_one (b : B) (p : K) :
    whileDo b p = ite b (p * whileDo b p) 1 := by
  unfold whileDo ite
  calc
    (tEmb (K := K) b * p)⋆ * tEmb (TestOps.tNot b)
        = (1 + (tEmb b * p) * (tEmb b * p)⋆) * tEmb (TestOps.tNot b) := by
          rw [kstar_unfold_left_eq]
    _ = 1 * tEmb (TestOps.tNot b) +
          (tEmb b * p) * (tEmb b * p)⋆ * tEmb (TestOps.tNot b) := right_distrib _ _ _
    _ = tEmb b * (p * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b))) +
          tEmb (TestOps.tNot b) * 1 := by
          rw [one_mul, mul_one, add_comm]; simp only [mul_assoc]

/-- **Two-Step Loop Unrolling:** `while b do p = if b then (p; if b then (p; while b do p) else 1) else 1`. -/
theorem opt_while_unroll_two (b : B) (p : K) :
    whileDo b p = ite b (p * ite b (p * whileDo b p) 1) 1 :=
  (opt_while_unroll_one b p).trans
    (congrArg (fun x => ite b (p * x) 1) (opt_while_unroll_one b p))

/-- `k`-fold syntactic unrolling combinator for `whileDo b p`. -/
def unrollWhile (b : B) (p : K) : ℕ → K
  | 0 => whileDo b p
  | k + 1 => ite b (p * unrollWhile b p k) 1

/-- **Arbitrary `k`-Fold Loop Unrolling:** for every `k : ℕ`, unrolling `while b do p`
`k` times is algebraically equivalent to `while b do p`. -/
theorem opt_while_unroll_k (b : B) (p : K) (k : ℕ) :
    whileDo b p = unrollWhile b p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unrollWhile, ← ih]
    exact opt_while_unroll_one b p

/-! ### (c) Loop-Invariant Code Motion (Hoisting) -/

/-- **Loop-Invariant Test Hoisting:** if test `c` commutes with loop body `p`
(`c · p = p · c`), then `c` commutes with the entire `while b do p` loop. -/
theorem opt_hoist_invariant_test {b c : B} {p : K}
    (hcomm : tEmb (K := K) c * p = p * tEmb c) :
    tEmb c * whileDo b p = whileDo b p * tEmb c := by
  have hbp : tEmb (K := K) c * (tEmb b * p) = (tEmb b * p) * tEmb c := by
    calc
      tEmb (K := K) c * (tEmb b * p)
          = (tEmb c * tEmb b) * p := (mul_assoc _ _ _).symm
      _ = (tEmb b * tEmb c) * p := by rw [KAT.emb_mul_comm]
      _ = tEmb b * (tEmb c * p) := mul_assoc _ _ _
      _ = tEmb b * (p * tEmb c) := by rw [hcomm]
      _ = (tEmb b * p) * tEmb c := (mul_assoc _ _ _).symm
  unfold whileDo
  calc
    tEmb (K := K) c * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b))
        = (tEmb c * (tEmb b * p)⋆) * tEmb (TestOps.tNot b) := (mul_assoc _ _ _).symm
    _ = ((tEmb b * p)⋆ * tEmb c) * tEmb (TestOps.tNot b) := by rw [← kstar_bisim hbp.symm]
    _ = (tEmb b * p)⋆ * (tEmb c * tEmb (TestOps.tNot b)) := mul_assoc _ _ _
    _ = (tEmb b * p)⋆ * (tEmb (TestOps.tNot b) * tEmb c) := by rw [KAT.emb_mul_comm]
    _ = ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * tEmb c := (mul_assoc _ _ _).symm

/-- **Redundant Invariant-Test Elimination inside a Loop:** if `c` commutes with `p`, then
under precondition `c`, re-testing `c` on every iteration of `while b do (c · p)` is
redundant. -/
theorem opt_hoist_invariant_test_inside {b c : B} {p : K}
    (hcomm : tEmb (K := K) c * p = p * tEmb c) :
    tEmb c * whileDo b (tEmb c * p) = tEmb c * whileDo b p := by
  have hstep : (tEmb (K := K) b * p) * tEmb c = tEmb c * (tEmb b * (tEmb c * p)) := by
    calc
      (tEmb (K := K) b * p) * tEmb c
          = tEmb b * (p * tEmb c) := mul_assoc _ _ _
      _ = tEmb b * (tEmb c * p) := by rw [← hcomm]
      _ = tEmb b * ((tEmb c * tEmb c) * p) := by rw [KAT.emb_mul_self]
      _ = (tEmb b * tEmb c) * (tEmb c * p) := by simp only [mul_assoc]
      _ = (tEmb c * tEmb b) * (tEmb c * p) := by rw [KAT.emb_mul_comm]
      _ = tEmb c * (tEmb b * (tEmb c * p)) := by simp only [mul_assoc]
  have hbisim : (tEmb (K := K) b * p)⋆ * tEmb c = tEmb c * (tEmb b * (tEmb c * p))⋆ :=
    kstar_bisim hstep
  unfold whileDo
  calc
    tEmb (K := K) c * ((tEmb b * (tEmb c * p))⋆ * tEmb (TestOps.tNot b))
        = (tEmb c * (tEmb b * (tEmb c * p))⋆) * tEmb (TestOps.tNot b) := (mul_assoc _ _ _).symm
    _ = ((tEmb b * p)⋆ * tEmb c) * tEmb (TestOps.tNot b) := by rw [← hbisim]
    _ = ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * tEmb c := by
          rw [mul_assoc, KAT.emb_mul_comm c (TestOps.tNot b), ← mul_assoc]
    _ = tEmb c * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) :=
          (opt_hoist_invariant_test hcomm).symm

/-- **Loop-Invariant Action Commutation:** if action `u` commutes with both guard `b` and
loop body `p`, then `u` commutes with `while b do p`. -/
theorem opt_hoist_invariant_action {b : B} {u p : K}
    (hb : u * tEmb b = tEmb b * u) (hp : u * p = p * u) :
    u * whileDo b p = whileDo b p * u := by
  have hnb : u * tEmb (TestOps.tNot b) = tEmb (TestOps.tNot b) * u := by
    have hle1 : u * tEmb (TestOps.tNot b) ≤ₖ tEmb (TestOps.tNot b) * u := by
      have h1 : tEmb (K := K) b * (u * tEmb (TestOps.tNot b)) = 0 := by
        rw [← mul_assoc, ← hb, mul_assoc, KAT.emb_mul_not, mul_zero]
      calc
        u * tEmb (TestOps.tNot b)
            = (tEmb b + tEmb (TestOps.tNot b)) * (u * tEmb (TestOps.tNot b)) := by
              rw [KAT.emb_add_not, one_mul]
        _ = tEmb b * (u * tEmb (TestOps.tNot b)) +
              tEmb (TestOps.tNot b) * (u * tEmb (TestOps.tNot b)) := right_distrib _ _ _
        _ = tEmb (TestOps.tNot b) * u * tEmb (TestOps.tNot b) := by
              rw [h1, zero_add, mul_assoc]
        _ ≤ₖ tEmb (TestOps.tNot b) * u * 1 :=
              mul_kleeneLE_mul_left _ (KAT.emb_le_one _)
        _ = tEmb (TestOps.tNot b) * u := mul_one _
    have hle2 : tEmb (TestOps.tNot b) * u ≤ₖ u * tEmb (TestOps.tNot b) := by
      have h2 : (tEmb (TestOps.tNot b) * u) * tEmb b = 0 := by
        rw [mul_assoc, hb, ← mul_assoc, emb_not_mul_self, zero_mul]
      calc
        tEmb (TestOps.tNot b) * u
            = (tEmb (TestOps.tNot b) * u) * (tEmb b + tEmb (TestOps.tNot b)) := by
              rw [KAT.emb_add_not, mul_one]
        _ = (tEmb (TestOps.tNot b) * u) * tEmb b +
              (tEmb (TestOps.tNot b) * u) * tEmb (TestOps.tNot b) := left_distrib _ _ _
        _ = tEmb (TestOps.tNot b) * (u * tEmb (TestOps.tNot b)) := by
              rw [h2, zero_add, mul_assoc]
        _ ≤ₖ 1 * (u * tEmb (TestOps.tNot b)) :=
              mul_kleeneLE_mul_right (KAT.emb_le_one _) _
        _ = u * tEmb (TestOps.tNot b) := one_mul _
    exact kleeneLE_antisymm hle1 hle2
  have hbp : u * (tEmb b * p) = (tEmb b * p) * u := by
    calc
      u * (tEmb b * p) = (u * tEmb b) * p := (mul_assoc _ _ _).symm
      _ = (tEmb b * u) * p := by rw [hb]
      _ = tEmb b * (u * p) := mul_assoc _ _ _
      _ = tEmb b * (p * u) := by rw [hp]
      _ = (tEmb b * p) * u := (mul_assoc _ _ _).symm
  unfold whileDo
  calc
    u * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b))
        = (u * (tEmb b * p)⋆) * tEmb (TestOps.tNot b) := (mul_assoc _ _ _).symm
    _ = ((tEmb b * p)⋆ * u) * tEmb (TestOps.tNot b) := by rw [← kstar_bisim hbp.symm]
    _ = (tEmb b * p)⋆ * (u * tEmb (TestOps.tNot b)) := mul_assoc _ _ _
    _ = (tEmb b * p)⋆ * (tEmb (TestOps.tNot b) * u) := by rw [hnb]
    _ = ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * u := (mul_assoc _ _ _).symm

/-- **Loop-Invariant Code Motion (Guarded Initialization Hoisting):**
If `u` is an idempotent loop-invariant computation (`u · u = u`) commuting with both the
guard `b` and the loop body `p`, then executing `u` on every iteration of
`while b do (u · p)` is equivalent to guarding with `if b` and hoisting `u` before the loop:
`while b do (u · p) = if b then (u · p · while b do p) else 1`. -/
theorem opt_hoist_invariant_init {b : B} {u p : K}
    (hb : u * tEmb b = tEmb b * u) (hp : u * p = p * u) (hidem : u * u = u) :
    whileDo b (u * p) = ite b (u * p * whileDo b p) 1 := by
  have hnb : u * tEmb (TestOps.tNot b) = tEmb (TestOps.tNot b) * u := by
    have h := opt_hoist_invariant_action (b := b) (u := u) (p := (0 : K)) hb (by simp)
    simpa [whileDo, mul_zero, kstar_zero, one_mul] using h
  have hstep : (tEmb (K := K) b * p) * u = u * (tEmb b * (u * p)) := by
    calc
      (tEmb (K := K) b * p) * u
          = tEmb b * (p * u) := mul_assoc _ _ _
      _ = tEmb b * (u * p) := by rw [← hp]
      _ = tEmb b * ((u * u) * p) := by rw [hidem]
      _ = (tEmb b * u) * (u * p) := by simp only [mul_assoc]
      _ = (u * tEmb b) * (u * p) := by rw [← hb]
      _ = u * (tEmb b * (u * p)) := by simp only [mul_assoc]
  have huw : u * whileDo b (u * p) = u * whileDo b p := by
    unfold whileDo
    calc
      u * ((tEmb b * (u * p))⋆ * tEmb (TestOps.tNot b))
          = (u * (tEmb b * (u * p))⋆) * tEmb (TestOps.tNot b) := (mul_assoc _ _ _).symm
      _ = ((tEmb b * p)⋆ * u) * tEmb (TestOps.tNot b) := by rw [← kstar_bisim hstep]
      _ = ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * u := by rw [mul_assoc, hnb, ← mul_assoc]
      _ = u * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) :=
            (opt_hoist_invariant_action hb hp).symm
  calc
    whileDo b (u * p)
        = ite b ((u * p) * whileDo b (u * p)) 1 := opt_while_unroll_one b (u * p)
    _ = ite b (p * (u * whileDo b (u * p))) 1 := by rw [hp, mul_assoc]
    _ = ite b (p * (u * whileDo b p)) 1 := by rw [huw]
    _ = ite b (u * p * whileDo b p) 1 := by rw [← mul_assoc, ← hp]

/-! ### (d) Denesting / Folk-Theorem Normal Form for Nested `while` Loops -/

/-- **Idempotent Nested Same-Guard Loop Elimination:** `while b do (while b do p) = while b do p`. -/
theorem opt_while_idempotent (b : B) (p : K) :
    whileDo b (whileDo b p) = whileDo b p := by
  let x : K := tEmb b * whileDo b p
  have hx2 : x * x = 0 := by
    dsimp only [x]
    calc
      (tEmb (K := K) b * whileDo b p) * (tEmb b * whileDo b p)
          = tEmb b * (whileDo b p * tEmb b) * whileDo b p := by simp only [mul_assoc]
      _ = tEmb b * 0 * whileDo b p := by rw [opt_post_while_dead_guard]
      _ = 0 := by rw [mul_zero, zero_mul]
  have hxstar : x⋆ = 1 + x := by
    refine kleeneLE_antisymm ?_ ?_
    · have hle : 1 + x * (1 + x) ≤ₖ 1 + x := by
        rw [left_distrib, mul_one, hx2, add_zero]
        exact kleeneLE_refl _
      have h := KleeneAlg.star_ind_left x (1 : K) (1 + x) hle
      rwa [mul_one] at h
    · exact add_kleeneLE (one_le_kstar x) (le_kstar x)
  have hstep : tEmb (K := K) b * whileDo b p * tEmb (TestOps.tNot b) =
      tEmb b * p * whileDo b p := by
    unfold whileDo
    calc
      tEmb (K := K) b * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) * tEmb (TestOps.tNot b)
          = tEmb b * (tEmb b * p)⋆ * (tEmb (TestOps.tNot b) * tEmb (TestOps.tNot b)) := by
            simp only [mul_assoc]
      _ = tEmb b * (1 + (tEmb b * p) * (tEmb b * p)⋆) * tEmb (TestOps.tNot b) := by
            rw [KAT.emb_mul_self, kstar_unfold_left_eq]
      _ = (tEmb b * tEmb (TestOps.tNot b)) +
            (tEmb b * tEmb b) * p * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) := by
            rw [left_distrib, mul_one, right_distrib]; simp only [mul_assoc]
      _ = tEmb b * p * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) := by
            rw [KAT.emb_mul_not, zero_add, KAT.emb_mul_self]
  calc
    whileDo b (whileDo b p)
        = x⋆ * tEmb (TestOps.tNot b) := rfl
    _ = (1 + x) * tEmb (TestOps.tNot b) := by rw [hxstar]
    _ = tEmb (TestOps.tNot b) + tEmb b * whileDo b p * tEmb (TestOps.tNot b) := by
          rw [right_distrib, one_mul]
    _ = tEmb (TestOps.tNot b) + tEmb b * p * whileDo b p := by rw [hstep]
    _ = ite b (p * whileDo b p) 1 := by
          unfold ite; rw [mul_one, add_comm, mul_assoc]
    _ = whileDo b p := (opt_while_unroll_one b p).symm

/-- **Disjunctive-Guard Loop Splitting:**
`while (b + c) do p = (while b do p) · (while c do (p · while b do p))`. -/
theorem opt_while_add_denest (b c : B) (p : K) :
    whileDo (TestOps.tAdd b c) p = whileDo b p * whileDo c (p * whileDo b p) := by
  have hbc : tEmb (K := K) (TestOps.tAdd b c) = tEmb b + tEmb (TestOps.tNot b) * tEmb c := by
    dsimp only [tEmb]
    rw [KAT.emb_add]
    calc
      tEmb (K := K) b + tEmb c
          = tEmb b + (tEmb b + tEmb (TestOps.tNot b)) * tEmb c := by rw [KAT.emb_add_not, one_mul]
      _ = (tEmb b + tEmb b * tEmb c) + tEmb (TestOps.tNot b) * tEmb c := by
            rw [right_distrib, add_assoc]
      _ = tEmb b + tEmb (TestOps.tNot b) * tEmb c := by
            have habs : tEmb (K := K) b * tEmb c + tEmb b = tEmb b := emb_mul_le_left b c
            rw [add_comm (tEmb (K := K) b) (tEmb b * tEmb c), habs]
  unfold whileDo
  calc
    (tEmb (K := K) (TestOps.tAdd b c) * p)⋆ * tEmb (TestOps.tNot (TestOps.tAdd b c))
        = (tEmb b * p + tEmb (TestOps.tNot b) * (tEmb c * p))⋆ *
            (tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) := by
          rw [hbc, right_distrib, mul_assoc, emb_not_add]
    _ = ((tEmb b * p)⋆ * ((tEmb (TestOps.tNot b) * (tEmb c * p)) * (tEmb b * p)⋆)⋆) *
          (tEmb (TestOps.tNot b) * tEmb (TestOps.tNot c)) := by
          rw [kstar_denest]
    _ = (tEmb b * p)⋆ * ((tEmb (TestOps.tNot b) * (tEmb c * p * (tEmb b * p)⋆))⋆ *
          tEmb (TestOps.tNot b)) * tEmb (TestOps.tNot c) := by
          simp only [mul_assoc]
    _ = (tEmb b * p)⋆ * (tEmb (TestOps.tNot b) *
          ((tEmb c * p * (tEmb b * p)⋆) * tEmb (TestOps.tNot b))⋆) *
          tEmb (TestOps.tNot c) := by
          rw [kstar_slide]
    _ = ((tEmb b * p)⋆ * tEmb (TestOps.tNot b)) *
          ((tEmb c * (p * ((tEmb b * p)⋆ * tEmb (TestOps.tNot b))))⋆ *
            tEmb (TestOps.tNot c)) := by
          simp only [mul_assoc]

/-- **Kozen's Nested-`while` Denesting / Folk-Theorem Normal Form (Kozen 1997 §4.3):**
Every nested while loop `while b do (p; while c do q)` reduces algebraically to a single
`while`-style star loop guarded by `if b`:
`while b do (p · while c do q) = if b then (p · (c · q + ¬c · b · p)⋆ · ¬c · ¬b) else 1`. -/
theorem opt_while_denest (b c : B) (p q : K) :
    whileDo b (p * whileDo c q) =
      ite b (p * (tEmb c * q + tEmb (TestOps.tNot c) * tEmb b * p)⋆ *
        tEmb (TestOps.tNot c) * tEmb (TestOps.tNot b)) 1 := by
  have hmid :
      (tEmb (K := K) c * q)⋆ * tEmb (TestOps.tNot c) *
        (tEmb b * p * (tEmb c * q)⋆ * tEmb (TestOps.tNot c))⋆ =
      (tEmb c * q + tEmb (TestOps.tNot c) * tEmb b * p)⋆ * tEmb (TestOps.tNot c) := by
    calc
      (tEmb (K := K) c * q)⋆ * tEmb (TestOps.tNot c) *
          (tEmb b * p * (tEmb c * q)⋆ * tEmb (TestOps.tNot c))⋆
          = (tEmb c * q)⋆ *
              (tEmb (TestOps.tNot c) *
                ((tEmb b * p * (tEmb c * q)⋆) * tEmb (TestOps.tNot c))⋆) := by
            simp only [mul_assoc]
      _ = (tEmb c * q)⋆ *
            ((tEmb (TestOps.tNot c) * (tEmb b * p * (tEmb c * q)⋆))⋆ *
              tEmb (TestOps.tNot c)) := by
            rw [← kstar_slide]
      _ = ((tEmb c * q)⋆ * ((tEmb (TestOps.tNot c) * tEmb b * p) * (tEmb c * q)⋆)⋆) *
            tEmb (TestOps.tNot c) := by
            simp only [mul_assoc]
      _ = (tEmb c * q + tEmb (TestOps.tNot c) * tEmb b * p)⋆ * tEmb (TestOps.tNot c) := by
            rw [← kstar_denest]
  calc
    whileDo b (p * whileDo c q)
        = ite b ((p * whileDo c q) * whileDo b (p * whileDo c q)) 1 :=
          opt_while_unroll_one b (p * whileDo c q)
    _ = ite b (p * ((tEmb c * q)⋆ * tEmb (TestOps.tNot c) *
          (tEmb b * p * (tEmb c * q)⋆ * tEmb (TestOps.tNot c))⋆) *
          tEmb (TestOps.tNot b)) 1 := by
          unfold whileDo
          simp only [mul_assoc]
    _ = ite b (p * (tEmb c * q + tEmb (TestOps.tNot c) * tEmb b * p)⋆ *
          tEmb (TestOps.tNot c) * tEmb (TestOps.tNot b)) 1 := by
          rw [hmid]
          simp only [mul_assoc]

/-- **Flagship Theorem 2 (Kozen 1997 §4 — Verified Compiler Optimizations in KAT):**
In every Kleene algebra with tests `KAT K B`, dead-code elimination, arbitrary `k`-fold
loop unrolling, loop-invariant test and initialization hoisting, and nested-`while`
denesting all hold as exact equational identities. -/
theorem kozen97_compiler_optimizations_theorem :
    ∀ {K : Type u} {B : Type v} [Semiring K] [KleeneAlg K] [TestOps B] [KAT K B],
      -- (a) Dead-code elimination
      ((∀ {b c : B} {p q r : K}, HoareTriple b p c → tEmb b * p * ite c q r = tEmb b * p * q) ∧
       (∀ (b : B) (p : K), whileDo b p * tEmb b = 0) ∧
       (∀ {b : B} {p q : K}, HoareTriple b p b → tEmb b * whileDo b p * q = 0)) ∧
      -- (b) Loop unrolling (1-step and k-fold)
      ((∀ (b : B) (p : K), whileDo b p = ite b (p * whileDo b p) 1) ∧
       (∀ (b : B) (p : K) (k : ℕ), whileDo b p = unrollWhile b p k)) ∧
      -- (c) Loop-invariant code motion
      ((∀ {b c : B} {p : K}, tEmb c * p = p * tEmb c → tEmb c * whileDo b p = whileDo b p * tEmb c) ∧
       (∀ {b : B} {u p : K},
         u * tEmb b = tEmb b * u → u * p = p * u → u * u = u →
         whileDo b (u * p) = ite b (u * p * whileDo b p) 1)) ∧
      -- (d) Nested-while denesting & disjunctive guard splitting
      ((∀ (b c : B) (p q : K),
         whileDo b (p * whileDo c q) =
           ite b (p * (tEmb c * q + tEmb (TestOps.tNot c) * tEmb b * p)⋆ *
             tEmb (TestOps.tNot c) * tEmb (TestOps.tNot b)) 1) ∧
       (∀ (b c : B) (p : K),
         whileDo (TestOps.tAdd b c) p = whileDo b p * whileDo c (p * whileDo b p))) :=
  fun {_ _ _ _ _ _} =>
    ⟨⟨opt_dead_branch_after_hoare, opt_post_while_dead_guard,
      opt_dead_code_after_diverging_while⟩,
     ⟨opt_while_unroll_one, opt_while_unroll_k⟩,
     ⟨opt_hoist_invariant_test, opt_hoist_invariant_init⟩,
     ⟨opt_while_denest, opt_while_add_denest⟩⟩

end CompilerOptimizations

/-! ## Section 3: Non-Commutative Sharpness, Axiom Countermodels, and `decide` Witnesses -/

/-- Two-state bit-flip action in `RelKAT Bool`: `(s, t)` iff `t = !s`. -/
def bitFlipRel : RelKAT Bool :=
  ⟨fun s t => t = !s⟩

/-- Singleton predicate `{true}` on `Bool`. -/
def isTruePred : Set Bool :=
  { s | s = true }

/-- **Non-Commutativity of Tests and Actions (`b · p ≠ p · b`):**
In the two-state relational KAT `RelKAT Bool`, `isTruePred · bitFlipRel ≠ bitFlipRel · isTruePred`,
because action `bitFlipRel` modifies the state tested by `isTruePred`. -/
theorem kozen97_test_action_noncommutative :
    tEmb (K := RelKAT Bool) isTruePred * bitFlipRel ≠
      bitFlipRel * tEmb (K := RelKAT Bool) isTruePred := by
  intro heq
  have hmem : (tEmb (K := RelKAT Bool) isTruePred * bitFlipRel).rel true false :=
    ⟨true, ⟨rfl, rfl⟩, rfl⟩
  rw [heq] at hmem
  rcases hmem with ⟨u, hflip, htest⟩
  have h1 : u = false := hflip
  have h2 : false = true := by
    have : u ∈ isTruePred := htest.2
    rw [h1] at this
    exact this
  cases h2

/-- Faulty complement operator on `Set Bool` that satisfies excluded middle (`b ∪ badNot b = univ`),
`badNot univ = ∅`, and `badNot ∅ = univ`, while violating non-contradiction (`b ∩ badNot b = ∅`). -/
def badNot (b : Set Bool) : Set Bool :=
  if b = Set.univ then ∅ else Set.univ

/-- **Axiom-Omission Sharpness 1 — Omitting `b · ¬b = 0` Breaks Hoare-While Soundness:**
Using `badNot` on `RelKAT Bool`, every other KAT axiom (`emb_zero`, `emb_one`, `emb_add`,
`emb_mul`, `emb_le_one`, `emb_mul_self`, `emb_mul_comm`, and excluded middle `b + ¬b = 1`)
holds, yet `HoareTriple` for `while` fails both algebraically and relationally. -/
theorem kozen97_omit_mul_not_breaks_hoare_while :
    -- All remaining test axioms hold, including excluded middle `b + badNot b = 1`
    (∀ b : Set Bool,
      tEmb (K := RelKAT Bool) b ≤ₖ 1 ∧
      tEmb (K := RelKAT Bool) b * tEmb b = tEmb b ∧
      tEmb (K := RelKAT Bool) b + tEmb (badNot b) = 1) ∧
    -- `b · badNot b = 0` fails on `{true}`
    (tEmb (K := RelKAT Bool) isTruePred * tEmb (badNot isTruePred) ≠ 0) ∧
    -- Hoare-While premise holds algebraically, while the Hoare-While conclusion fails
    (∃ (b c : Set Bool) (p : RelKAT Bool),
      tEmb (K := RelKAT Bool) (c ∩ b) * p * tEmb (badNot c) = 0 ∧
      tEmb (K := RelKAT Bool) c * ((tEmb b * p)⋆ * tEmb (badNot b)) *
        tEmb (badNot (c ∩ badNot b)) ≠ 0 ∧
      ∃ s t : Bool, s ∈ c ∧
        ((tEmb (K := RelKAT Bool) b * p)⋆ * tEmb (badNot b)).rel s t ∧ t ∈ b) := by
  have hnot_true : badNot isTruePred = Set.univ := by
    unfold badNot
    have hne : isTruePred ≠ Set.univ := by
      intro h
      have : false ∈ isTruePred := h.symm ▸ Set.mem_univ false
      cases this
    simp only [hne, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine ⟨KAT.emb_le_one b, KAT.emb_mul_self b, ?_⟩
    by_cases h : b = Set.univ
    · subst h
      simp only [badNot, ↓reduceIte]
      change tEmb (K := RelKAT Bool) (TestOps.tOne : Set Bool) +
        tEmb (TestOps.tZero : Set Bool) = 1
      dsimp only [tEmb]
      rw [KAT.emb_one, KAT.emb_zero, add_zero]
    · simp only [badNot, h, ↓reduceIte]
      change tEmb (K := RelKAT Bool) b + tEmb (TestOps.tOne : Set Bool) = 1
      dsimp only [tEmb]
      rw [KAT.emb_one]
      exact KAT.emb_le_one b
  · intro hzero
    have hrel : (tEmb (K := RelKAT Bool) isTruePred * tEmb (badNot isTruePred)).rel true true := by
      rw [hnot_true]
      exact ⟨true, ⟨rfl, rfl⟩, rfl, Set.mem_univ true⟩
    rw [hzero] at hrel
    exact hrel
  · refine ⟨isTruePred, isTruePred, (0 : RelKAT Bool), ?_, ?_, true, true, rfl, ?_, rfl⟩
    · simp [mul_zero, zero_mul]
    · intro hzero
      have hbadc : badNot (isTruePred ∩ badNot isTruePred) = Set.univ := by
        rw [hnot_true, Set.inter_univ, hnot_true]
      have hrel : (tEmb (K := RelKAT Bool) isTruePred *
          ((tEmb isTruePred * (0 : RelKAT Bool))⋆ * tEmb (badNot isTruePred)) *
          tEmb (badNot (isTruePred ∩ badNot isTruePred))).rel true true := by
        rw [hbadc, hnot_true]
        exact ⟨true, ⟨true, ⟨rfl, rfl⟩, ⟨true, Relation.ReflTransGen.refl, rfl, Set.mem_univ true⟩⟩,
               rfl, Set.mem_univ true⟩
      rw [hzero] at hrel
      exact hrel
    · exact ⟨true, Relation.ReflTransGen.refl, rfl, by rw [hnot_true]; exact Set.mem_univ true⟩

/-- Algebraic dependency lemma: in any Kleene algebra, excluded middle `x + y = 1`
automatically entails `x ≤ₖ 1`. Thus testing the omission of `b ≤ 1` necessarily relaxes
`b + ¬b = 1` while preserving idempotence, commutativity, and `b · ¬b = 0`. -/
theorem emb_le_one_of_add_not {K : Type u} [Semiring K] [KleeneAlg K] {x y : K}
    (h : x + y = 1) : x ≤ₖ 1 := by
  change x + 1 = 1
  calc
    x + 1 = x + (x + y) := by rw [h]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = x + y := by rw [KleeneAlg.add_idem]
    _ = 1 := h

/-- Three-state relational countermodel element `c = {(0,1), (1,1)}` violating `c ≤ 1` while
remaining idempotent. -/
def nonSubOneC : RelKAT (Fin 3) :=
  ⟨fun s t => (s = 0 ∨ s = 1) ∧ t = 1⟩

/-- Complement `nc = {(2,2)}` orthogonal to `nonSubOneC`. -/
def nonSubOneNotC : RelKAT (Fin 3) :=
  ⟨fun s t => s = 2 ∧ t = 2⟩

/-- Guard `b = {(0,0), (1,1)}` commuting with `nonSubOneC` and orthogonal to `nonSubOneNotB`. -/
def nonSubOneB : RelKAT (Fin 3) :=
  ⟨fun s t => (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)⟩

/-- Guard complement `nb = {(2,2)}` orthogonal to `nonSubOneB`. -/
def nonSubOneNotB : RelKAT (Fin 3) :=
  ⟨fun s t => s = 2 ∧ t = 2⟩

/-- Loop body `p = {(1,0), (0,2)}` preserving `nonSubOneC` in one step under `c · b`, yet
escaping to state `2` in two iterations of `b · p`. -/
def nonSubOneP : RelKAT (Fin 3) :=
  ⟨fun s t => (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 2)⟩

/-- **Axiom-Omission Sharpness 2 — Omitting `b ≤ 1` Breaks Hoare-While Soundness:**
In the three-state relational Kleene algebra `RelKAT (Fin 3)`, the explicit pseudo-tests
`c = nonSubOneC`, `¬c = nonSubOneNotC`, `b = nonSubOneB`, `¬b = nonSubOneNotB` satisfy
idempotence (`c · c = c`, `b · b = b`), commutativity (`c · b = b · c`), and
non-contradiction (`c · ¬c = 0`, `b · ¬b = 0`), violate `c ≤ₖ 1`, satisfy the Hoare-While
premise `(c · b) · p · ¬c = 0`, and yet violate the Hoare-While conclusion
`c · ((b · p)⋆ · ¬b) · ¬c ≠ 0` (witnessed at `(0, 2)`). -/
theorem kozen97_omit_le_one_breaks_hoare_while :
    (nonSubOneC * nonSubOneC = nonSubOneC) ∧
    (nonSubOneB * nonSubOneB = nonSubOneB) ∧
    (nonSubOneC * nonSubOneB = nonSubOneB * nonSubOneC) ∧
    (nonSubOneC * nonSubOneNotC = 0) ∧
    (nonSubOneB * nonSubOneNotB = 0) ∧
    (¬ (nonSubOneC ≤ₖ (1 : RelKAT (Fin 3)))) ∧
    ((nonSubOneC * nonSubOneB) * nonSubOneP * nonSubOneNotC = 0) ∧
    (nonSubOneC * ((nonSubOneB * nonSubOneP)⋆ * nonSubOneNotB) * nonSubOneNotC ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext s t
    change (∃ u : Fin 3, ((s = 0 ∨ s = 1) ∧ u = 1) ∧ ((u = 0 ∨ u = 1) ∧ t = 1)) ↔
      (s = 0 ∨ s = 1) ∧ t = 1
    constructor
    · rintro ⟨_, ⟨hs, _⟩, ⟨_, ht⟩⟩; exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩; exact ⟨1, ⟨hs, rfl⟩, ⟨Or.inr rfl, ht⟩⟩
  · ext s t
    change (∃ u : Fin 3, ((s = 0 ∧ u = 0) ∨ (s = 1 ∧ u = 1)) ∧
        ((u = 0 ∧ t = 0) ∨ (u = 1 ∧ t = 1))) ↔ (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
    constructor
    · rintro ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨h0, rfl⟩ | ⟨h1, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · cases h1
      · cases h0
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · ext s t
    change (∃ u : Fin 3, ((s = 0 ∨ s = 1) ∧ u = 1) ∧ ((u = 0 ∧ t = 0) ∨ (u = 1 ∧ t = 1))) ↔
      ∃ u : Fin 3, ((s = 0 ∧ u = 0) ∨ (s = 1 ∧ u = 1)) ∧ ((u = 0 ∨ u = 1) ∧ t = 1)
    constructor
    · rintro ⟨u, ⟨hs, rfl⟩, ⟨h, _⟩ | ⟨_, ht⟩⟩
      · cases h
      · subst ht
        rcases hs with rfl | rfl
        · exact ⟨0, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, rfl⟩
        · exact ⟨1, Or.inr ⟨rfl, rfl⟩, Or.inr rfl, rfl⟩
    · rintro ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _, rfl⟩
      · exact ⟨1, ⟨Or.inl rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨1, ⟨Or.inr rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  · ext s t
    change (∃ u : Fin 3, ((s = 0 ∨ s = 1) ∧ u = 1) ∧ (u = 2 ∧ t = 2)) ↔ False
    simp
  · ext s t
    change (∃ u : Fin 3, ((s = 0 ∧ u = 0) ∨ (s = 1 ∧ u = 1)) ∧ (u = 2 ∧ t = 2)) ↔ False
    simp
  · intro hle
    have h01 : (nonSubOneC + (1 : RelKAT (Fin 3))).rel 0 1 := Or.inl ⟨Or.inl rfl, rfl⟩
    rw [hle] at h01
    cases h01
  · ext s t
    change (∃ v : Fin 3, (∃ w : Fin 3, (∃ u : Fin 3, ((s = 0 ∨ s = 1) ∧ u = 1) ∧
        ((u = 0 ∧ w = 0) ∨ (u = 1 ∧ w = 1))) ∧
        ((w = 1 ∧ v = 0) ∨ (w = 0 ∧ v = 2))) ∧ (v = 2 ∧ t = 2)) ↔ False
    refine ⟨?_, False.elim⟩
    rintro ⟨v, ⟨w, ⟨u, ⟨_, rfl⟩, ⟨h0, _⟩ | ⟨_, rfl⟩⟩, hp⟩, hv, _⟩
    · cases h0
    · rcases hp with ⟨_, rfl⟩ | ⟨h0, _⟩
      · cases hv
      · cases h0
  · intro hzero
    have hstep1 : (nonSubOneB * nonSubOneP).rel 1 0 :=
      ⟨1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hstep2 : (nonSubOneB * nonSubOneP).rel 0 2 :=
      ⟨0, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    have hstar : ((nonSubOneB * nonSubOneP)⋆).rel 1 2 :=
      Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)
    have hrel : (nonSubOneC * ((nonSubOneB * nonSubOneP)⋆ * nonSubOneNotB) * nonSubOneNotC).rel
        0 2 :=
      ⟨2, ⟨1, ⟨Or.inl rfl, rfl⟩, ⟨2, hstar, rfl, rfl⟩⟩, rfl, rfl⟩
    rw [hzero] at hrel
    exact hrel

/-! ### Kernel-Checked `decide` Witnesses on `decideKATEquivList` -/

/-- Explicit complete duplicate-free list of atoms over `Fin 1`. -/
def atomsFin1 : List (Atom (Fin 1)) :=
  [fun _ => false, fun _ => true]

/-- Explicit complete list of actions over `Fin 1`. -/
def actsFin1 : List (Fin 1) :=
  [0]

/-- `atomsFin1` has no duplicates. -/
theorem atomsFin1_nodup : atomsFin1.Nodup := by
  simp only [atomsFin1, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
             not_false_eq_true, List.nodup_nil, and_self, and_true]
  intro h
  have := congrFun h 0
  cases this

/-- Every atom over `Fin 1` belongs to `atomsFin1`. -/
theorem mem_atomsFin1 (α : Atom (Fin 1)) : α ∈ atomsFin1 := by
  simp only [atomsFin1, List.mem_cons, List.not_mem_nil, or_false]
  cases h : α 0 with
  | false =>
    left
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, h]
  | true =>
    right
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, h]

/-- Every action in `Fin 1` belongs to `actsFin1`. -/
theorem mem_actsFin1 (p : Fin 1) : p ∈ actsFin1 := by
  have hp : p = 0 := Fin.ext (by omega)
  subst hp
  simp [actsFin1]

/-- Syntactic test `b₀` over `Fin 1`. -/
def synB0 : BExpr (Fin 1) := .var 0

/-- Syntactic action `p₀` over `Fin 1`. -/
def synP0 : KATExpr (Fin 1) (Fin 1) := .act 0

/-- Syntactic `ite` on `KATExpr`. -/
def synIte {T A : Type} (b : BExpr T) (e₁ e₂ : KATExpr T A) : KATExpr T A :=
  .add (.mul (.test b) e₁) (.mul (.test (.neg b)) e₂)

/-- Syntactic `while` on `KATExpr`. -/
def synWhile {T A : Type} (b : BExpr T) (e : KATExpr T A) : KATExpr T A :=
  .mul (.star (.mul (.test b) e)) (.test (.neg b))

/-- Kernel-checked `decide` witness 1: dead-branch elimination
`b₀ · (if b₀ then p₀ else 1) = b₀ · p₀`. -/
theorem decide_witness_dead_branch :
    decideKATEquivList atomsFin1 actsFin1
      (.mul (.test synB0) (synIte synB0 synP0 .one))
      (.mul (.test synB0) synP0) = true := by
  decide

/-- Kernel-checked `decide` witness 2: identical-branch conditional collapse
`if b₀ then p₀ else p₀ = p₀`. -/
theorem decide_witness_ite_same :
    decideKATEquivList atomsFin1 actsFin1
      (synIte synB0 synP0 synP0)
      synP0 = true := by
  decide

/-- Kernel-checked `decide` witness 3: Boolean test non-contradiction and excluded middle
`b₀ · ¬b₀ = 0` and `b₀ + ¬b₀ = 1`. -/
theorem decide_witness_test_boolean :
    decideKATEquivList atomsFin1 actsFin1
      (.mul (.test synB0) (.test (.neg synB0))) .zero = true ∧
    decideKATEquivList atomsFin1 actsFin1
      (.add (.test synB0) (.test (.neg synB0))) .one = true := by
  decide

/-- Kernel-checked `decide` witness 4: syntactic non-commutativity of tests and actions
`decideKATEquivList atomsFin1 actsFin1 (b₀ · p₀) (p₀ · b₀) = false`. -/
theorem decide_witness_noncomm :
    decideKATEquivList atomsFin1 actsFin1
      (.mul (.test synB0) synP0)
      (.mul synP0 (.test synB0)) = false := by
  decide

/-- Kernel-checked `decide` witness 5: finite-automaton Kleene star unfolding and sliding
via `decideKAEquivList`. -/
theorem decide_witness_ka_star_laws :
    decideKAEquivList [(0 : Fin 1)]
      (.star (.sym 0))
      (.add .one (.mul (.sym 0) (.star (.sym 0)))) = true ∧
    decideKAEquivList [(0 : Fin 2), 1]
      (.mul (.star (.mul (.sym 0) (.sym 1))) (.sym 0))
      (.mul (.sym 0) (.star (.mul (.sym 1) (.sym 0)))) = true := by
  decide

/-- **Flagship Theorem 3 (Sharpness, Countermodels, and Kernel-Checked Decision Witnesses):**
Combines:
1. Two-state relational non-commutativity `b · p ≠ p · b`,
2. Axiom-omission countermodels proving both `b · ¬b = 0` and `b ≤ 1` are necessary for
   Hoare-While soundness, and
3. Kernel-checked `decide` witnesses certifying KAT equational derivations (`dead-branch`,
   `ite-same`, Boolean laws, KA star unfolding/sliding) and the syntactic non-derivability
   `¬ KATDeriv (b₀ · p₀) (p₀ · b₀)`, alongside `KATDeriv` for syntactic `while` unrolling. -/
theorem kozen97_sharpness_and_decide_witnesses :
    (tEmb (K := RelKAT Bool) isTruePred * bitFlipRel ≠
      bitFlipRel * tEmb (K := RelKAT Bool) isTruePred) ∧
    (nonSubOneC * nonSubOneB * nonSubOneP * nonSubOneNotC = 0 ∧
     nonSubOneC * ((nonSubOneB * nonSubOneP)⋆ * nonSubOneNotB) * nonSubOneNotC ≠ 0) ∧
    (KATDeriv (.mul (.test synB0) (synIte synB0 synP0 .one))
      (.mul (.test synB0) synP0)) ∧
    (KATDeriv (synIte synB0 synP0 synP0) synP0) ∧
    (KATDeriv (synWhile synB0 synP0)
      (synIte synB0 (.mul synP0 (synWhile synB0 synP0)) .one)) ∧
    (¬ KATDeriv (.mul (.test synB0) synP0) (.mul synP0 (.test synB0))) := by
  refine ⟨kozen97_test_action_noncommutative,
          ⟨kozen97_omit_le_one_breaks_hoare_while.2.2.2.2.2.2.1,
           kozen97_omit_le_one_breaks_hoare_while.2.2.2.2.2.2.2⟩,
          (decideKATEquivList_iff atomsFin1 atomsFin1_nodup mem_atomsFin1
            actsFin1 mem_actsFin1 _ _).mp decide_witness_dead_branch,
          (decideKATEquivList_iff atomsFin1 atomsFin1_nodup mem_atomsFin1
            actsFin1 mem_actsFin1 _ _).mp decide_witness_ite_same,
          ?_, ?_⟩
  · rw [katDeriv_iff_forall_kat]
    intro K B _ _ _ _ σT σA
    simpa [synWhile, synIte, synB0, synP0, KATExpr.evalKAT, BExpr.evalK, BExpr.evalB,
           whileDo, ite, tEmb] using
      opt_while_unroll_one (K := K) (B := B) (σT 0) (σA 0)
  · intro hderiv
    have htrue :=
      (decideKATEquivList_iff atomsFin1 atomsFin1_nodup mem_atomsFin1
        actsFin1 mem_actsFin1 _ _).mpr hderiv
    rw [decide_witness_noncomm] at htrue
    cases htrue

end PNP.Kozen97HoareAndCompilerOptTheorem
