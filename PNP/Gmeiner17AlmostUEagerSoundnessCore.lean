/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gmeiner17DCTRSAndUnravelingCore

/-!
# Gmeiner (2017): Almost-`U`-Eager Soundness Core (`Lemmas 8, 10, 11`)

Zero-Mathlib (`ml = 0`) formalization of Sections 3–4.1 of Karl Gmeiner, *"Confluence of
Conditional Term Rewrite Systems via Transformations"*, *WPTE 2016 / EPTCS* Vol. 235 (2017),
pp. 32–45 (`doi:10.4204/EPTCS.235.3`, `arXiv:1701.00638v1`), over
`PNP.Gmeiner17DCTRSAndUnravelingCore`.

1. Recorded `U_seq(R)` derivations (`UStepRec`, `IsChain`), descendants (`DescChain`), repaired
   strict almost-`U`-eagerness (`IsAlmostUEager`, `IsCleanAlmostUEager`), and innermost definitions.
2. Inline self-contained extraction (`lemma8_extraction`, Lemma 8).
3. Backward-trace (`cleanAlmostUEager_trace_prev_root`), projected slices (`projectSlice_spec`),
   condition extraction (`extract_cond_chain`), repaired piecewise substitution (`piecewiseSubst`),
   strong-induction `Lemma 10`, and `Lemma 11`.
-/

namespace PNP.Gmeiner17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Recorded `U_seq(R)` Derivations, Strategies, and Chain Helpers -/

/-- Every non-empty list splits into an initial prefix and a last element. -/
theorem list_snoc_split {α : Type} : ∀ {xs : List α}, xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => let ⟨i, l, h⟩ := list_snoc_split (xs := b :: rest) (by simp); ⟨a :: i, l, by simp [h]⟩
/-- Reverse (snoc) induction principle on lists. -/
theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ init last, P init → P (init ++ [last])) : ∀ xs, P xs := by
  intro xs; suffices ∀ n (ys : List α), ys.length = n → P ys from this xs.length xs rfl
  intro n; induction n with
  | zero => intro ys hy; cases ys with | nil => exact hnil | cons _ _ => simp at hy
  | succ k ih =>
    intro ys hy; rcases list_snoc_split (xs := ys) (fun h => by simp [h] at hy) with ⟨init, last, rfl⟩
    exact hsnoc init last (ih init (by simp at hy; omega))
/-- A single recorded `U_seq(R)` rewrite step `src →_{pos, lhs → rhs, subst} dst`. -/
structure UStepRec {Sym : Type} (R : CTRS Sym) : Type where
  -- Source term, target term, redex position, rule sides, substitution, and step proofs.
  src : Term (USym Sym)
  dst : Term (USym Sym)
  pos : Pos
  lhs : Term (USym Sym)
  rhs : Term (USym Sym)
  subst : Nat → Term (USym Sym)
  rule_mem : InUseq R lhs rhs
  sub_eq : src.subterm? pos = some (lhs.subst subst)
  dst_eq : dst = src.replace pos (rhs.subst subst)
/-- Every recorded step induces a `UStep R` step. -/
theorem UStepRec.toUStep {Sym : Type} {R : CTRS Sym} (s : UStepRec R) : UStep R s.src s.dst :=
  ⟨s.pos, s.lhs, s.rhs, s.subst, s.rule_mem, s.sub_eq, s.dst_eq⟩
/-- Chaining predicate asserting that `steps` is a valid derivation from `u₀` to `uₙ`. -/
def IsChain {Sym : Type} {R : CTRS Sym} : Term (USym Sym) → Term (USym Sym) → List (UStepRec R) → Prop
  | u₀, uₙ, [] => u₀ = uₙ
  | u₀, uₙ, s :: rest => s.src = u₀ ∧ IsChain s.dst uₙ rest
/-- Concatenation of two chained derivations. -/
theorem isChain_append {Sym : Type} {R : CTRS Sym} {u v w : Term (USym Sym)}
    {xs ys : List (UStepRec R)} (h1 : IsChain u v xs) (h2 : IsChain v w ys) : IsChain u w (xs ++ ys) := by
  induction xs generalizing u with | nil => cases h1; exact h2 | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩
/-- Splitting a concatenated derivation `xs ++ ys` produces the intermediate endpoint. -/
theorem isChain_append_iff {Sym : Type} {R : CTRS Sym} {u w : Term (USym Sym)} {xs ys : List (UStepRec R)} :
    IsChain u w (xs ++ ys) ↔ ∃ v, IsChain u v xs ∧ IsChain v w ys := by
  induction xs generalizing u with
  | nil => exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
  | cons _ _ ih =>
    exact ⟨fun ⟨h, r⟩ => let ⟨v, h1, h2⟩ := ih.mp r; ⟨v, ⟨h, h1⟩, h2⟩, fun ⟨v, ⟨h, h1⟩, h2⟩ => ⟨h, ih.mpr ⟨v, h1, h2⟩⟩⟩
/-- Every chained derivation induces `RedStar (UStep R)`. -/
theorem isChain_toRedStar {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)}
    {steps : List (UStepRec R)} (h : IsChain u v steps) : RedStar (UStep R) u v := by
  induction steps generalizing u with
  | nil => cases h; exact RedStar.refl _ | cons s _ ih => exact RedStar.head (h.1 ▸ s.toUStep) (ih h.2)
/-- Every `RedStar (UStep R)` derivation admits a recorded chain `steps`. -/
theorem exists_isChain_of_redStar {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)}
    (h : RedStar (UStep R) u v) : ∃ steps : List (UStepRec R), IsChain u v steps := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | @tail y z _ hstep ih =>
    rcases ih with ⟨xs, hxs⟩; rcases hstep with ⟨p, l, r, σ, hRule, hp, hv⟩
    let s : UStepRec R := ⟨y, z, p, l, r, σ, hRule, hp, hv⟩
    exact ⟨xs ++ [s], isChain_append hxs ⟨rfl, rfl⟩⟩
/-- Adjacent steps in a chain satisfy `steps[i].dst = steps[i + 1].src`. -/
theorem isChain_adj {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)} :
    ∀ {steps : List (UStepRec R)}, IsChain u v steps →
      ∀ {i : Nat} (h1 : i + 1 < steps.length), (steps[i]'(by omega)).dst = steps[i + 1].src
  | [], _, _, h1 => by simp at h1 | [_], _, _, h1 => by simp at h1
  | _ :: _ :: _, ⟨_, h2, _⟩, 0, _ => h2.symm
  | _ :: _ :: _, ⟨_, hrest⟩, i + 1, h1 => isChain_adj hrest (i := i) (by simp at h1 ⊢; omega)
/-- First step of a non-empty chain starts at `u`. -/
theorem isChain_head_src {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)}
    {steps : List (UStepRec R)} (h : IsChain u v steps) (hne : 0 < steps.length) : steps[0].src = u := by
  cases steps with | nil => simp at hne | cons _ _ => exact h.1
/-- Last step of a non-empty chain ends at `v`. -/
theorem isChain_last_dst {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)} :
    ∀ {steps : List (UStepRec R)}, IsChain u v steps → (hne : 0 < steps.length) →
      (steps[steps.length - 1]'(by omega)).dst = v
  | [], _, hne => by simp at hne | [_], ⟨_, hd⟩, _ => hd
  | _ :: _ :: _, ⟨_, hrest⟩, _ => by simpa [List.length_cons] using isChain_last_dst hrest (by simp)
/-- Prefix `steps.take k` (`k < steps.length`) chains from `u` to `steps[k].src`. -/
theorem isChain_take {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)} :
    ∀ {steps : List (UStepRec R)}, IsChain u v steps → ∀ {k : Nat} (hk : k < steps.length),
      IsChain u steps[k].src (steps.take k)
  | [], _, _, hk => by simp at hk | _ :: _, ⟨hsrc, _⟩, 0, _ => hsrc.symm
  | _ :: _, ⟨hsrc, hrest⟩, k + 1, hk => ⟨hsrc, isChain_take hrest (k := k) (by simp at hk; omega)⟩
/-- Suffix `steps.drop k` (`k < steps.length`) chains from `steps[k].src` to `v`. -/
theorem isChain_drop {Sym : Type} {R : CTRS Sym} {u v : Term (USym Sym)} :
    ∀ {steps : List (UStepRec R)}, IsChain u v steps → ∀ {k : Nat} (hk : k < steps.length),
      IsChain steps[k].src v (steps.drop k)
  | [], _, _, hk => by simp at hk | _ :: _, ⟨_, hrest⟩, 0, _ => ⟨rfl, hrest⟩
  | _ :: _, ⟨_, hrest⟩, k + 1, hk => isChain_drop hrest (k := k) (by simp at hk; omega)
/-- If every step in `steps` occurs at a position parallel to `q`, then `u|_q = v|_q`. -/
theorem isChain_subterm?_of_all_parallel {Sym : Type} {R : CTRS Sym} {q : Pos} :
    ∀ {u v : Term (USym Sym)} {steps : List (UStepRec R)}, IsChain u v steps →
      (∀ s ∈ steps, Pos.Parallel s.pos q) → u.subterm? q = v.subterm? q
  | _, _, [], h, _ => by cases h; rfl
  | u, _, s :: _, ⟨hsrc, hrest⟩, hpar => by
    rw [← show s.dst.subterm? q = u.subterm? q by
      rw [s.dst_eq, Term.subterm?_replace_parallel _ _ (hpar s (List.mem_cons_self ..)), hsrc]]
    exact isChain_subterm?_of_all_parallel hrest fun t ht => hpar t (List.mem_cons_of_mem _ ht)
/-- If every step in `steps` is at or below `p` (`p ≤ s.pos`), then `v = u[v|_p]_p`. -/
theorem isChain_replace_of_all_below {Sym : Type} {R : CTRS Sym} {p : Pos} :
    ∀ {u v : Term (USym Sym)} {steps : List (UStepRec R)}, IsChain u v steps →
      (∀ s ∈ steps, Pos.Prefix p s.pos) →
      ∀ {up vp : Term (USym Sym)}, u.subterm? p = some up → v.subterm? p = some vp → v = u.replace p vp
  | _, _, [], h, _, _, _, hup, hvp => by cases h; rw [hup] at hvp; cases hvp; exact (Term.replace_self hup).symm
  | _, _, s :: _, ⟨hsrc, hrest⟩, hpre, up, vp, hup, hvp => by
    subst hsrc; rcases hpre s (List.mem_cons_self ..) with ⟨r, hr⟩
    have hsdst : s.dst.subterm? p = some (up.replace r (s.rhs.subst s.subst)) := by
      rw [s.dst_eq, hr, Term.subterm?_replace_above, hup]; rfl
    have h1 : s.dst = s.src.replace p (up.replace r (s.rhs.subst s.subst)) := by
      rw [s.dst_eq, hr]
      have hrb := Term.replace_replace_below (t := s.src) (p := p) (r := r) up (s.rhs.subst s.subst) hup
      rw [Term.replace_self hup] at hrb; exact hrb
    rw [isChain_replace_of_all_below hrest (fun t ht => hpre t (List.mem_cons_of_mem _ ht)) hsdst hvp,
        h1, Term.replace_replace_same _ vp hup]
/-- If every step `m < k < b` is strictly below `p`, then `steps[m].dst|_p` and `steps[b].src|_p`
have identical root symbol and argument count. -/
theorem isChain_root_of_strictBelow {Sym : Type} {R : CTRS Sym} {u₀ uₙ : Term (USym Sym)}
    {steps : List (UStepRec R)} (hc : IsChain u₀ uₙ steps) {p : Pos} {f : USym Sym}
    {m b : Nat} (hmb : m < b) (hb : b < steps.length)
    (hmid : ∀ k (hk : k < b), m < k → Pos.StrictPrefix p (steps[k]'(by omega)).pos) :
    ∀ {args : List (Term (USym Sym))},
      (steps[m]'(by omega)).dst.subterm? p = some (.app f args) →
      ∃ args', steps[b].src.subterm? p = some (.app f args') ∧ args'.length = args.length := by
  suffices ∀ (k : Nat) (_hkm : m < k) (_hkb : k ≤ b) {args : List (Term (USym Sym))},
      (steps[m]'(by omega)).dst.subterm? p = some (.app f args) →
      ∃ args', (steps[k]'(by omega)).src.subterm? p = some (.app f args') ∧ args'.length = args.length from
    fun {_} h => this b hmb (Nat.le_refl b) h
  intro k; induction k with
  | zero => intro hkm; omega
  | succ k ih =>
    intro hkm hkb args hm; by_cases heq : k = m
    · subst heq; rw [← isChain_adj hc (by omega)]; exact ⟨args, hm, rfl⟩
    · rcases ih (by omega) (by omega) hm with ⟨args₁, h1, hlen1⟩
      rcases hmid k (by omega) (by omega) with ⟨i, r, hr⟩
      rw [← isChain_adj hc (by omega), (steps[k]'(by omega)).dst_eq, hr]
      rcases Term.subterm?_replace_strictBelow_root h1 with ⟨args₂, hsub2, hlen2⟩
      exact ⟨args₂, hsub2, hlen2.trans hlen1⟩
/-- Repaired Definition 7 (strict almost `U`-eager derivation): for every step `i + 1` and every
`U`-term `u_{i+1}|_q` with `q ≤ p_{i+1}`, we have `q ≤ p_i`, and if `q = p_i` then step `i` is an
introduction or switch step (`steps[i].rhs.isUTerm`), closing the collapsing-rule loophole. -/
def IsAlmostUEager {Sym : Type} {R : CTRS Sym} (steps : List (UStepRec R)) : Prop :=
  ∀ i (h1 : i + 1 < steps.length) (q : Pos) (uq : Term (USym Sym)),
    steps[i + 1].src.subterm? q = some uq → uq.isUTerm → Pos.Prefix q steps[i + 1].pos →
    Pos.Prefix q (steps[i]'(by omega)).pos ∧
    (q = (steps[i]'(by omega)).pos → (steps[i]'(by omega)).rhs.isUTerm)
/-- Strengthened almost-`U`-eager invariant whose first step never rewrites inside an initial
`U`-term; coincides with `IsAlmostUEager` whenever `u₀.isOrig`. -/
def IsCleanAlmostUEager {Sym : Type} {R : CTRS Sym} (steps : List (UStepRec R)) : Prop :=
  IsAlmostUEager steps ∧
  ∀ (h0 : 0 < steps.length) (q : Pos) (uq : Term (USym Sym)),
    steps[0].src.subterm? q = some uq → uq.isUTerm → ¬ Pos.Prefix q steps[0].pos
/-- On an original starting term `u₀`, `IsAlmostUEager` automatically implies `IsCleanAlmostUEager`. -/
theorem isCleanAlmostUEager_of_isOrig {Sym : Type} {R : CTRS Sym} {u₀ uₙ : Term (USym Sym)}
    {steps : List (UStepRec R)} (hc : IsChain u₀ uₙ steps) (horig : u₀.isOrig)
    (heag : IsAlmostUEager steps) : IsCleanAlmostUEager steps :=
  ⟨heag, fun h0 q uq hq huq _ => horig q uq (isChain_head_src hc h0 ▸ hq) huq⟩
/-- Every prefix `steps.take k` of a `IsCleanAlmostUEager` derivation is `IsCleanAlmostUEager`. -/
theorem isCleanAlmostUEager_take {Sym : Type} {R : CTRS Sym} {steps : List (UStepRec R)}
    (h : IsCleanAlmostUEager steps) (k : Nat) : IsCleanAlmostUEager (steps.take k) := by
  refine ⟨fun i h1 q uq hq huq hpre => ?_, fun h0 q uq hq huq => ?_⟩
  · have hl1 : i + 1 < steps.length := by simp [List.length_take] at h1; omega
    simp only [List.getElem_take] at hq hpre ⊢; exact h.1 i hl1 q uq hq huq hpre
  · have hl0 : 0 < steps.length := by simp [List.length_take] at h0; omega
    simp only [List.getElem_take] at hq ⊢; exact h.2 hl0 q uq hq huq
/-- Innermost redex predicate: no proper subterm of `t` is reducible in `U_seq(R)`. -/
def IsInnermostRedex {Sym : Type} (R : CTRS Sym) (t : Term (USym Sym)) : Prop :=
  ∀ i p s, t.subterm? (i :: p) = some s → IsNormalForm (UStep R) s
/-- A recorded step is innermost iff its redex `lhs σ` has no reducible proper subterm. -/
def UStepRec.isInnermost {Sym : Type} {R : CTRS Sym} (s : UStepRec R) : Prop :=
  IsInnermostRedex R (s.lhs.subst s.subst)
/-- A derivation is innermost iff every recorded step is innermost. -/
def IsInnermostDeriv {Sym : Type} {R : CTRS Sym} (steps : List (UStepRec R)) : Prop :=
  ∀ s ∈ steps, s.isInnermost

/-! ## Section 2: Inline Self-Contained Extraction Lemma (`Lemma 8`) -/

/-- Multi-step descendant relation along `steps`: `q'` is a descendant of `q`. -/
def DescChain {Sym : Type} {R : CTRS Sym} : List (UStepRec R) → Pos → Pos → Prop
  | [], q, q' => q = q'
  | s :: rest, q, q' => ∃ q₁, OneStepDesc s.pos s.lhs s.rhs q q₁ ∧ DescChain rest q₁ q'

/-- Concatenating descendant chains. -/
theorem descChain_append {Sym : Type} {R : CTRS Sym} {xs ys : List (UStepRec R)} {q q₁ q₂ : Pos}
    (h1 : DescChain xs q q₁) (h2 : DescChain ys q₁ q₂) : DescChain (xs ++ ys) q q₂ := by
  induction xs generalizing q with
  | nil => cases h1; exact h2
  | cons _ _ ih => rcases h1 with ⟨r, hr, hrest⟩; exact ⟨r, hr, ih hrest⟩

/-- A `U`-term substitution witness matching a concrete argument list `vs`. -/
def matchUSymSubst {Sym : Type} (xs : List Nat) (vs : List (Term (USym Sym))) (x : Nat) : Term (USym Sym) :=
  match xs, vs with
  | [], _ => .var x | _, [] => .var x
  | y :: ys, v :: vs' => if x = y then v else matchUSymSubst ys vs' x

/-- On a duplicate-free list `xs` with `vs.length = xs.length`, `xs.map (matchUSymSubst xs vs) = vs`. -/
theorem map_matchUSymSubst {Sym : Type} :
    ∀ {xs : List Nat} {vs : List (Term (USym Sym))}, NoDup xs → vs.length = xs.length →
      xs.map (matchUSymSubst xs vs) = vs
  | [], [], _, _ => rfl | [], _ :: _, _, h => by simp at h | _ :: _, [], _, h => by simp at h
  | y :: ys, v :: vs, NoDup.cons hny hnd, hlen => by
    simp only [List.map_cons, matchUSymSubst, ↓reduceIte]; congr 1
    rw [show ys.map (fun x => if x = y then v else matchUSymSubst ys vs x) = ys.map (matchUSymSubst ys vs) from
      List.map_congr_left fun x hx => ite_of_false (fun hxy => hny (hxy ▸ hx))]
    exact map_matchUSymSubst hnd (by simp at hlen; exact hlen)

/-- Unpacking a `U`-term instance `(U_i^α(t, X_i)) σ`. -/
theorem subst_usym_args {Sym : Type} (rIdx i : Nat) (t : Term (USym Sym)) (xs : List Nat)
    (σ : Nat → Term (USym Sym)) :
    (Term.app (USym.usym rIdx i) (t :: xs.map Term.var)).subst σ =
      Term.app (USym.usym rIdx i) (t.subst σ :: xs.map σ) := by
  rw [Term.subst_app]; simp only [List.map_cons, List.map_map]
  exact congrArg (Term.app (USym.usym rIdx i)) (congrArg (t.subst σ :: ·) (List.map_congr_left fun _ _ => rfl))

/-- **Lemma 8 (Inline `0`-BB Extraction Lemma, Gmeiner 2017 p. 38):**
In any derivation `u₀ →* uₙ` (`u₀` original) of a DCTRS, any `U`-term
`uₙ|_p = U_i^α(w, (X_i) σEnd)` has an ancestor `u_m|_q = l σ₀` together with extracted `U_seq(R)`
sub-derivations for all earlier conditions, variable bindings, and `s_i σ_i →* w`. -/
theorem lemma8_extraction {Sym : Type} {R : CTRS Sym} (hDCTRS : IsDCTRS R)
    {u₀ : Term (USym Sym)} (horig : u₀.isOrig) :
    ∀ (steps : List (UStepRec R)) {uₙ : Term (USym Sym)} (_hc : IsChain u₀ uₙ steps)
      {p : Pos} {rIdx i : Nat} {α : CRule Sym} {si ti : Term Sym}
      {w : Term (USym Sym)} {σEnd : Nat → Term (USym Sym)},
      R[rIdx]? = some α → α.conds[i]? = some (si, ti) →
      uₙ.subterm? p = some (.app (.usym rIdx i) (w :: (α.varList i).map σEnd)) →
      ∃ (m : Nat) (hm : m < steps.length) (q : Pos) (σs : Nat → Nat → Term (USym Sym)),
        DescChain (steps.drop m) q p ∧
        steps[m].src.subterm? q = some ((embed α.lhs).subst (σs 0)) ∧
        (∀ x ∈ α.varList i, σs (i + 1) x = σEnd x) ∧
        (∀ j < i, ∀ sj tj, α.conds[j]? = some (sj, tj) →
          RedStar (UStep R) ((embed sj).subst (σs j)) ((embed tj).subst (σs (j + 1)))) ∧
        (∀ j ≤ i, ∀ x ∈ α.varList j, RedStar (UStep R) (σs j x) (σs (j + 1) x)) ∧
        RedStar (UStep R) ((embed si).subst (σs i)) w :=
  list_snoc_ind
    (fun hc => fun {p _ _ _ _ _ _ _} _ _ hsub => by cases hc; exact False.elim (horig p _ hsub trivial))
    (fun init last ih {uₙ} hc {p rIdx i α si ti w σEnd} hR hCi hsub => by
      rcases isChain_append_iff.mp hc with ⟨uMid, hinit, hsrc, hdst⟩; cases hdst
      rcases Pos.trichotomy p last.pos with hpre | hstrict | hpar
      · rcases Pos.prefix_iff_eq_or_strict.mp hpre with rfl | ⟨k, r, hr⟩
        · rw [last.dst_eq, Term.subterm?_replace_same _ last.sub_eq] at hsub
          have hcoll : ∀ {x : Nat}, last.rhs = .var x →
              ∃ (m : Nat) (hm : m < (init ++ [last]).length) (q : Pos) (σs : Nat → Nat → Term (USym Sym)),
                DescChain ((init ++ [last]).drop m) q last.pos ∧
                (init ++ [last])[m].src.subterm? q = some ((embed α.lhs).subst (σs 0)) ∧
                (∀ y ∈ α.varList i, σs (i + 1) y = σEnd y) ∧
                (∀ j < i, ∀ sj tj, α.conds[j]? = some (sj, tj) →
                  RedStar (UStep R) ((embed sj).subst (σs j)) ((embed tj).subst (σs (j + 1)))) ∧
                (∀ j ≤ i, ∀ y ∈ α.varList j, RedStar (UStep R) (σs j y) (σs (j + 1) y)) ∧
                RedStar (UStep R) ((embed si).subst (σs i)) w := fun {x} hrhs => by
            rcases Term.exists_pos_of_mem_vars
              (inUseq_vars_subset hDCTRS last.rule_mem x (by rw [hrhs]; exact List.mem_cons_self ..)) with ⟨p₀, hp₀⟩
            have hprev : uMid.subterm? (last.pos ++ p₀) = some (.app (.usym rIdx i) (w :: (α.varList i).map σEnd)) := by
              rw [← hsrc, Term.subterm?_append, last.sub_eq]; simp only [Option.bind_some]
              rw [Term.subterm?_subst _ hp₀]; rw [hrhs] at hsub; exact hsub
            rcases ih hinit hR hCi hprev with ⟨m, hm, q, σs, hdesc, hq, hend, hconds, hvars, hw⟩
            refine ⟨m, by simp; omega, q, σs, ?_, by rw [List.getElem_append_left hm]; exact hq,
              hend, hconds, hvars, hw⟩
            rw [List.drop_append_of_le_length (Nat.le_of_lt hm)]
            exact descChain_append hdesc
              ⟨last.pos, Or.inr ⟨p₀, [], [], x, hp₀, by rw [hrhs]; rfl, by simp, by simp⟩, rfl⟩
          have hRule := last.rule_mem; generalize hlE : last.lhs = l0 at hRule; generalize hrE : last.rhs = r0 at hRule
          cases hRule with
          | @orig _ α' _ _ =>
            cases hrhs : α'.rhs with
            | var x => exact hcoll (hrE.trans (by rw [hrhs, embed, Term.mapSym]))
            | app _ _ => rw [hrE, hrhs, embed, Term.mapSym_app, Term.subst_app] at hsub; cases hsub
          | @elim _ _ α' _ _ _ _ _ =>
            cases hrhs : α'.rhs with
            | var x => exact hcoll (hrE.trans (by rw [hrhs, embed, Term.mapSym]))
            | app _ _ => rw [hrE, hrhs, embed, Term.mapSym_app, Term.subst_app] at hsub; cases hsub
          | @intro _ α' s₀' t₀' hR' hC' =>
            rw [hrE, subst_usym_args] at hsub
            injection hsub with hsub; injection hsub with hf hargs; injection hf with hr hi; subst hr; subst hi
            rw [hR'] at hR; cases hR; rw [hC'] at hCi; cases hCi; injection hargs with hw hmapEnd; subst hw
            refine ⟨init.length, by simp, last.pos, fun _ => last.subst, ?_,
              by rw [List.getElem_append_right (Nat.le_refl _)]; simp [last.sub_eq, hlE],
              fun x hx => by
                rcases List.getElem_of_mem hx with ⟨idx, hlt, rfl⟩; have := congrArg (·[idx]?) hmapEnd
                simp [List.getElem?_map, List.getElem?_eq_getElem hlt] at this; exact this,
              fun _ hj => by omega, fun _ _ _ _ => RedStar.refl _, RedStar.refl _⟩
            rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length]
            exact ⟨last.pos, Or.inl ⟨Or.inl (Pos.prefix_refl _), rfl⟩, rfl⟩
          | @switch rIdx' j α' sj tj sNext tNext hR' hCi' hCn' =>
            rw [hrE, subst_usym_args] at hsub
            injection hsub with hsub; injection hsub with hf hargs; injection hf with hr hi; subst hr; subst hi
            rw [hR'] at hR; injection hR with hα; subst hα; rw [hCn'] at hCi; cases hCi
            injection hargs with hw hmapEnd; subst hw
            have hprev : uMid.subterm? last.pos =
                some (.app (.usym rIdx' j) ((embed tj).subst last.subst :: (α'.varList j).map last.subst)) := by
              rw [← hsrc, last.sub_eq, hlE, subst_usym_args]
            rcases ih hinit hR' hCi' hprev with ⟨m, hm, q, σs, hdesc, hq, hend, hconds, hvars, hw⟩
            let σs' : Nat → Nat → Term (USym Sym) := fun k => if k ≤ j then σs k else last.subst
            refine ⟨m, by simp; omega, q, σs',
              by rw [List.drop_append_of_le_length (Nat.le_of_lt hm)]
                 exact descChain_append hdesc ⟨last.pos, Or.inl ⟨Or.inl (Pos.prefix_refl _), rfl⟩, rfl⟩,
              by rw [List.getElem_append_left hm]; simp only [σs', ite_of_true (Nat.zero_le j)]; exact hq,
              fun x hx => by
                simp only [σs', ite_of_false (show ¬ j + 2 ≤ j by omega)]
                rcases List.getElem_of_mem hx with ⟨idx, hlt, rfl⟩; have := congrArg (·[idx]?) hmapEnd
                simp [List.getElem?_map, List.getElem?_eq_getElem hlt] at this; exact this,
              fun k hk sk tk hCk => by
                by_cases hkj : k < j
                · simp only [σs', ite_of_true (show k ≤ j by omega), ite_of_true (show k + 1 ≤ j by omega)]
                  exact hconds k hkj sk tk hCk
                · have hkEq : k = j := by omega
                  subst k; rw [hCi'] at hCk; cases hCk
                  simp only [σs', ite_of_true (Nat.le_refl j), ite_of_false (show ¬ j + 1 ≤ j by omega)]; exact hw,
              fun k hk x hx => by
                by_cases hkj : k < j
                · simp only [σs', ite_of_true (show k ≤ j by omega), ite_of_true (show k + 1 ≤ j by omega)]
                  exact hvars k (Nat.le_of_lt hkj) x hx
                · by_cases hkeq : k = j
                  · subst k; simp only [σs', ite_of_true (Nat.le_refl j), ite_of_false (show ¬ j + 1 ≤ j by omega)]
                    rw [← hend x hx]; exact hvars j (Nat.le_refl j) x hx
                  · have hkEq : k = j + 1 := by omega
                    subst k; simp only [σs', ite_of_false (show ¬ j + 1 ≤ j by omega),
                      ite_of_false (show ¬ j + 2 ≤ j by omega)]; exact RedStar.refl _,
              by simp only [σs', ite_of_false (show ¬ j + 1 ≤ j by omega)]; exact RedStar.refl _⟩
        · have hup : ∃ w' vs', uMid.subterm? p = some (.app (.usym rIdx i) (w' :: vs')) ∧
              vs'.length = (α.varList i).length ∧
              (k = 0 ∧ UStep R w' w ∧ vs' = (α.varList i).map σEnd ∨
               ∃ (c : Nat) (hltc : c < vs'.length) (hltm : c < ((α.varList i).map σEnd).length),
                 k = c + 1 ∧ w' = w ∧ UStep R vs'[c] ((α.varList i).map σEnd)[c] ∧
                 ∀ d (hd1 : d < vs'.length) (hd2 : d < ((α.varList i).map σEnd).length),
                   d ≠ c → vs'[d] = ((α.varList i).map σEnd)[d]) := by
            rw [last.dst_eq, hr, Term.subterm?_replace_above] at hsub
            cases hu : last.src.subterm? p with
            | none => rw [hu] at hsub; cases hsub
            | some up =>
              rw [hu] at hsub; simp only [Option.map_some, Option.some.injEq] at hsub
              cases up with
              | var _ => simp [Term.replace] at hsub
              | app f args =>
                simp only [Term.replace] at hsub; cases hk : args[k]? with
                | none =>
                  have := last.sub_eq; rw [hr, Term.subterm?_append, hu] at this; simp [Term.subterm?, hk] at this
                | some ak =>
                  rw [hk] at hsub; injection hsub with hf hargs; subst hf
                  cases args with
                  | nil => simp at hk
                  | cons w' vs' =>
                    have hsubk : ak.subterm? r = some (last.lhs.subst last.subst) := by
                      have := last.sub_eq; rw [hr, Term.subterm?_append, hu] at this
                      simp [Term.subterm?, hk] at this; exact this
                    have hstepk : UStep R ak (ak.replace r (last.rhs.subst last.subst)) :=
                      ⟨r, last.lhs, last.rhs, last.subst, last.rule_mem, hsubk, rfl⟩
                    cases k with
                    | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
                      simp only [List.set_cons_zero, List.cons.injEq] at hargs; rcases hargs with ⟨rfl, hvs⟩
                      exact ⟨w', vs', hsrc ▸ hu, by rw [hvs]; simp, Or.inl ⟨rfl, hstepk, hvs⟩⟩
                    | succ c =>
                      simp only [List.getElem?_cons_succ] at hk
                      simp only [List.set_cons_succ, List.cons.injEq] at hargs; rcases hargs with ⟨rfl, hvs⟩
                      have hltc := lt_of_getElem?_eq_some hk
                      have hlen : vs'.length = (α.varList i).length := by
                        have := congrArg List.length hvs; simp at this; exact this
                      refine ⟨w', vs', hsrc ▸ hu, hlen, Or.inr ⟨c, hltc, by simp; omega, rfl, rfl, ?_, ?_⟩⟩
                      · have hce : vs'[c] = ak := Option.some.inj ((List.getElem?_eq_getElem hltc).symm.trans hk)
                        have hne : ((α.varList i).map σEnd)[c]'(by simp; omega) =
                            ak.replace r (last.rhs.subst last.subst) := by
                          have := congrArg (·[c]?) hvs
                          rw [getElem?_set_self_of_some hk, List.getElem?_eq_getElem (by simp; omega)] at this
                          exact (Option.some.inj this).symm
                        rw [hce, hne]; exact hstepk
                      · intro d hd1 hd2 hdc; have := congrArg (·[d]?) hvs
                        rw [List.getElem?_eq_getElem hd2, List.getElem?_set_ne (Ne.symm hdc),
                            List.getElem?_eq_getElem hd1] at this; exact Option.some.inj this
          rcases hup with ⟨w', vs', hprev, hlen, hcase⟩
          let σPrev : Nat → Term (USym Sym) := matchUSymSubst (α.varList i) vs'
          have hprevMap : (α.varList i).map σPrev = vs' := map_matchUSymSubst (CRule.noDup_varList α i) hlen
          rw [← hprevMap] at hprev
          rcases ih hinit hR hCi hprev with ⟨m, hm, q, σs, hdesc, hq, hend, hconds, hvars, hw⟩
          let σs' : Nat → Nat → Term (USym Sym) := fun k => if k ≤ i then σs k else σEnd
          refine ⟨m, by simp; omega, q, σs',
            by rw [List.drop_append_of_le_length (Nat.le_of_lt hm)]
               exact descChain_append hdesc ⟨p, Or.inl ⟨Or.inl ⟨k :: r, hr⟩, rfl⟩, rfl⟩,
            by rw [List.getElem_append_left hm]; simp only [σs', ite_of_true (Nat.zero_le i)]; exact hq,
            fun _ _ => by simp only [σs', ite_of_false (show ¬ i + 1 ≤ i by omega)],
            fun j hj sj tj hCj => by
              simp only [σs', ite_of_true (show j ≤ i by omega), ite_of_true (show j + 1 ≤ i by omega)]
              exact hconds j hj sj tj hCj,
            fun j hj x hx => by
              by_cases hji : j < i
              · simp only [σs', ite_of_true (show j ≤ i by omega), ite_of_true (show j + 1 ≤ i by omega)]
                exact hvars j (Nat.le_of_lt hji) x hx
              · have hjEq : j = i := by omega
                subst hjEq; simp only [σs', ite_of_true (Nat.le_refl j), ite_of_false (show ¬ j + 1 ≤ j by omega)]
                have h1 : RedStar (UStep R) (σs j x) (σPrev x) := hend x hx ▸ hvars j (Nat.le_refl j) x hx
                rcases hcase with ⟨_, _, hvsEq⟩ | ⟨c, hltc, _, _, _, hstepc, hother⟩
                · rcases List.getElem_of_mem hx with ⟨d, hltd, rfl⟩
                  have hd := congrArg (·[d]?) (hprevMap.trans hvsEq)
                  simp [List.getElem?_map, List.getElem?_eq_getElem hltd] at hd; exact hd ▸ h1
                · rcases List.getElem_of_mem hx with ⟨d, hltd, rfl⟩
                  have hd1 : σPrev (α.varList j)[d] = vs'[d]'(by omega) := by
                    have := congrArg (·[d]?) hprevMap
                    rw [List.getElem?_map, List.getElem?_eq_getElem hltd, List.getElem?_eq_getElem (by omega)] at this
                    exact Option.some.inj this
                  have hd2 : ((α.varList j).map σEnd)[d]'(by simp; omega) = σEnd (α.varList j)[d] := by simp
                  by_cases hdc : d = c
                  · subst hdc; rw [hd1] at h1; rw [← hd2]; exact RedStar.tail h1 hstepc
                  · rw [hd1, hother d (by omega) (by simp; omega) hdc, hd2] at h1; exact h1,
            by simp only [σs', ite_of_true (Nat.le_refl i)]
               rcases hcase with ⟨_, hstepw, _⟩ | ⟨_, _, _, _, rfl, _, _⟩
               · exact RedStar.tail hw hstepw
               · exact hw⟩
      · rcases hstrict with ⟨k, r, hr⟩
        have hsubRhs : (last.rhs.subst last.subst).subterm? (k :: r) =
            some (.app (.usym rIdx i) (w :: (α.varList i).map σEnd)) := by
          rw [hr, last.dst_eq, Term.subterm?_append, Term.subterm?_replace_same _ last.sub_eq] at hsub; exact hsub
        rcases Term.subterm?_subst_decompose last.subst last.rhs hsubRhs with
          ⟨s, hs, hnv, hsu⟩ | ⟨q₀, q'', x, hkr, hq₀, hq''⟩
        · have hnotU := inUseq_rhs_no_strict_uTerm last.rule_mem hs
          cases s with
          | var _ => simp [Term.isVar] at hnv
          | app f _ => rw [Term.subst_app] at hsu; injection hsu with hf _; subst hf; exact False.elim (hnotU trivial)
        · rcases Term.exists_pos_of_mem_vars
            (inUseq_vars_subset hDCTRS last.rule_mem x (Term.mem_vars_of_subterm?_var hq₀)) with ⟨p₀, hp₀⟩
          have hprev : uMid.subterm? (last.pos ++ p₀ ++ q'') =
              some (.app (.usym rIdx i) (w :: (α.varList i).map σEnd)) := by
            rw [← hsrc, List.append_assoc, Term.subterm?_append, last.sub_eq]; simp only [Option.bind_some]
            rw [Term.subterm?_append, Term.subterm?_subst _ hp₀]; exact hq''
          rcases ih hinit hR hCi hprev with ⟨m, hm, q, σs, hdesc, hq, hend, hconds, hvars, hw⟩
          refine ⟨m, by simp; omega, q, σs,
            by rw [List.drop_append_of_le_length (Nat.le_of_lt hm)]
               exact descChain_append hdesc
                 ⟨p, Or.inr ⟨p₀, q₀, q'', x, hp₀, hq₀, rfl, by rw [hr, hkr, List.append_assoc]⟩, rfl⟩,
            by rw [List.getElem_append_left hm]; exact hq, hend, hconds, hvars, hw⟩
      · rw [last.dst_eq, Term.subterm?_replace_parallel _ _ (Pos.parallel_symm hpar), hsrc] at hsub
        rcases ih hinit hR hCi hsub with ⟨m, hm, q, σs, hdesc, hq, hend, hconds, hvars, hw⟩
        refine ⟨m, by simp; omega, q, σs,
          by rw [List.drop_append_of_le_length (Nat.le_of_lt hm)]
             exact descChain_append hdesc ⟨p, Or.inl ⟨Or.inr (Pos.parallel_symm hpar), rfl⟩, rfl⟩,
          by rw [List.getElem_append_left hm]; exact hq, hend, hconds, hvars, hw⟩)

/-! ## Section 3: Backward-Trace, Projection, Repaired Piecewise `σ`, `Lemma 10`, and `Lemma 11` -/

/-- Backward-trace lemma for `IsCleanAlmostUEager`: any `U`-term at `q ≤ p_j` in `u_j` was
created at some step `m < j` at `q` by an introduction or switch step with `q ≤ p_k` for all
`m ≤ k ≤ j` and `q < p_k` strictly for all `m < k < j`. -/
theorem cleanAlmostUEager_trace_prev_root {Sym : Type} {R : CTRS Sym}
    {u₀ uₙ : Term (USym Sym)} {steps : List (UStepRec R)}
    (hc : IsChain u₀ uₙ steps) (hclean : IsCleanAlmostUEager steps) :
    ∀ (j : Nat) (hj : j < steps.length) (q : Pos) (rIdx cIdx : Nat) (args : List (Term (USym Sym))),
      steps[j].src.subterm? q = some (.app (.usym rIdx cIdx) args) → Pos.Prefix q steps[j].pos →
      ∃ (m : Nat) (_hm : m < j), steps[m].pos = q ∧ (steps[m]'(by omega)).rhs.isUTerm ∧
        (∀ k (hk : k < j), m < k → Pos.StrictPrefix q (steps[k]'(by omega)).pos) ∧
        (∀ k (hk : k ≤ j), m ≤ k → Pos.Prefix q (steps[k]'(by omega)).pos) := by
  intro j; induction j with
  | zero => intro hj q _ _ _ hq hpre; exact False.elim (hclean.2 hj q _ hq trivial hpre)
  | succ j ih =>
    intro hj q rIdx cIdx args hq hpre
    have ⟨hq_prev, hroot_u⟩ := hclean.1 j hj q _ hq trivial hpre
    have hadj : (steps[j]'(by omega)).dst = steps[j + 1].src := isChain_adj hc hj
    rcases Pos.prefix_iff_eq_or_strict.mp hq_prev with hEq | ⟨k, r, hr⟩
    · refine ⟨j, Nat.lt_succ_self j, hEq.symm, hroot_u hEq, fun _ hk hjk => by omega, fun k hk hjk => ?_⟩
      by_cases hkj : k = j
      · subst hkj; exact hq_prev
      · have hkEq : k = j + 1 := by omega
        subst hkEq; exact hpre
    · rw [← hadj, (steps[j]'(by omega)).dst_eq, hr, Term.subterm?_replace_above] at hq
      cases hsrc : (steps[j]'(by omega)).src.subterm? q with
      | none => rw [hsrc] at hq; cases hq
      | some uq =>
        rw [hsrc] at hq; simp only [Option.map_some, Option.some.injEq] at hq
        cases uq with
        | var _ => simp [Term.replace] at hq
        | app f args' =>
          simp only [Term.replace] at hq
          have hf : f = .usym rIdx cIdx := by
            cases hk : args'[k]? with
            | none => rw [hk] at hq; cases hq; rfl | some _ => rw [hk] at hq; cases hq; rfl
          subst hf; rcases ih (by omega) q rIdx cIdx args' hsrc hq_prev with ⟨m, hm, hmq, hmu, hmid, hall⟩
          refine ⟨m, by omega, hmq, hmu, fun t ht hmt => ?_, fun t ht hmt => ?_⟩
          · by_cases htj : t < j
            · exact hmid t htj hmt
            · have htEq : t = j := by omega
              subst htEq; exact ⟨k, r, hr⟩
          · by_cases htj : t ≤ j
            · exact hall t htj hmt
            · have htEq : t = j + 1 := by omega
              subst htEq; exact hpre
/-- Any `U`-term strictly below `p = steps[m].pos` traces to a creator step `m'` with `m < m' < j`. -/
theorem cleanAlmostUEager_trace_after_root {Sym : Type} {R : CTRS Sym}
    {u₀ uₙ : Term (USym Sym)} {steps : List (UStepRec R)}
    (hc : IsChain u₀ uₙ steps) (hclean : IsCleanAlmostUEager steps)
    {m j : Nat} (_hmj : m < j) (hj : j < steps.length) {p q : Pos} {uq : Term (USym Sym)}
    (hmp : (steps[m]'(by omega)).pos = p) (hstrict : Pos.StrictPrefix p q)
    (hq : steps[j].src.subterm? q = some uq) (huq : uq.isUTerm) (hpre : Pos.Prefix q steps[j].pos) :
    ∃ (m' : Nat) (_hm1 : m < m') (_hm2 : m' < j),
      (steps[m']'(by omega)).pos = q ∧ (steps[m']'(by omega)).rhs.isUTerm ∧
      (∀ k (hk : k < j), m' < k → Pos.StrictPrefix q (steps[k]'(by omega)).pos) ∧
      (∀ k (hk : k ≤ j), m' ≤ k → Pos.Prefix q (steps[k]'(by omega)).pos) := by
  cases uq with
  | var _ => exact False.elim huq
  | app f args =>
    cases f with
    | orig _ => exact False.elim huq
    | usym rIdx cIdx =>
      rcases cleanAlmostUEager_trace_prev_root hc hclean j hj q rIdx cIdx args hq hpre with
        ⟨m', hm'lt, hm'pos, hm'u, hmid, hall⟩
      exact ⟨m', Nat.lt_of_not_ge fun hle => by
        have hpq := hall m (by omega) hle; rw [hmp] at hpq; exact Pos.not_prefix_of_strictPrefix hstrict hpq,
        hm'lt, hm'pos, hm'u, hmid, hall⟩

/-- Projected slice lemma: between `m < b < steps.length` with `steps[m].pos = p` and every
intermediate step `m < k < b` strictly below `p`, projecting onto argument `c` yields a strictly
shorter `IsCleanAlmostUEager` derivation from `steps[m].dst|_{p ++ [c]}` to `steps[b].src|_{p ++ [c]}`. -/
theorem projectSlice_spec {Sym : Type} {R : CTRS Sym} {u₀ uₙ : Term (USym Sym)}
    {steps : List (UStepRec R)} (hc : IsChain u₀ uₙ steps) (hclean : IsCleanAlmostUEager steps)
    {m b : Nat} (hmb : m < b) (hb : b < steps.length) {p : Pos} (c : Nat)
    (hmp : (steps[m]'(by omega)).pos = p)
    (hmid : ∀ k (hk : k < b), m < k → Pos.StrictPrefix p (steps[k]'(by omega)).pos)
    {w₀ w₁ : Term (USym Sym)}
    (hw₀ : (steps[m]'(by omega)).dst.subterm? (p ++ [c]) = some w₀)
    (hw₁ : steps[b].src.subterm? (p ++ [c]) = some w₁) :
    ∃ sub : List (UStepRec R),
      sub.length < steps.length ∧ IsChain w₀ w₁ sub ∧ IsCleanAlmostUEager sub := by
  have hbuild : ∀ (rem k : Nat) (_hklen : k < steps.length), rem = b - k → m < k → k ≤ b →
      ∀ (wk : Term (USym Sym)), steps[k].src.subterm? (p ++ [c]) = some wk →
      ∃ (sub : List (UStepRec R)) (idxs : List Nat) (hlen : sub.length = idxs.length),
        sub.length ≤ rem ∧ IsChain wk w₁ sub ∧
        (∀ t (ht : t < sub.length), k ≤ idxs[t]'(by omega) ∧ idxs[t]'(by omega) < b) ∧
        (∀ t (ht : t < sub.length) (hlt : idxs[t]'(by omega) < steps.length),
          steps[idxs[t]'(by omega)].pos = (p ++ [c]) ++ sub[t].pos ∧
          steps[idxs[t]'(by omega)].src.subterm? (p ++ [c]) = some sub[t].src ∧
          sub[t].rhs = steps[idxs[t]'(by omega)].rhs) ∧
        (∀ t (ht : t + 1 < sub.length),
          idxs[t]'(by omega) < idxs[t + 1]'(by omega) ∧
          ∀ r (hr : r < steps.length), idxs[t]'(by omega) < r → r < idxs[t + 1]'(by omega) →
            ¬ Pos.Prefix (p ++ [c]) steps[r].pos) ∧
        (∀ (h0 : 0 < sub.length) (r : Nat) (hr : r < steps.length), k ≤ r → r < idxs[0]'(by omega) →
          ¬ Pos.Prefix (p ++ [c]) steps[r].pos) := by
    intro rem; induction rem with
    | zero =>
      intro k _ hrem _ hkb wk hwk
      have hkEq : k = b := by omega
      subst hkEq; rw [hw₁] at hwk; cases hwk
      exact ⟨[], [], rfl, Nat.le_refl 0, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ h => by simp at h, fun h => by simp at h⟩
    | succ rem' ih =>
      intro k hklen hrem hkm hkb wk hwk
      have hklt : k < b := by omega
      have hk1len : k + 1 < steps.length := by omega
      rcases hmid k hklt hkm with ⟨c', r', hposk⟩; by_cases hcc' : c' = c
      · subst c'
        have hposk' : steps[k].pos = (p ++ [c]) ++ r' := by simpa [List.append_assoc] using hposk
        have hsub' : wk.subterm? r' = some (steps[k].lhs.subst steps[k].subst) := by
          have hs := steps[k].sub_eq; rw [hposk', Term.subterm?_append, hwk] at hs; exact hs
        let wk' := wk.replace r' (steps[k].rhs.subst steps[k].subst)
        have hwk' : steps[k + 1].src.subterm? (p ++ [c]) = some wk' := by
          rw [← isChain_adj hc hk1len, steps[k].dst_eq, hposk', Term.subterm?_replace_above, hwk]; rfl
        rcases ih (k + 1) hk1len (by omega) (by omega) (by omega) wk' hwk' with
          ⟨sub, idxs, hlen, hsublen, hchain, hbd, hmap, hstrict, hfirst⟩
        let s0 : UStepRec R := ⟨wk, wk', r', steps[k].lhs, steps[k].rhs, steps[k].subst, steps[k].rule_mem, hsub', rfl⟩
        refine ⟨s0 :: sub, k :: idxs, by simp [hlen], by simp; omega, ⟨rfl, hchain⟩, ?_, ?_, ?_,
          fun _ _ _ h1 h2 => by simp at h2; omega⟩
        · intro t ht; cases t with
          | zero => exact ⟨Nat.le_refl k, hklt⟩
          | succ t' =>
            simp only [List.getElem_cons_succ]; have ⟨h1, h2⟩ := hbd t' (by simp at ht; omega); exact ⟨by omega, h2⟩
        · intro t ht hlt; cases t with
          | zero => exact ⟨hposk', hwk, rfl⟩ | succ t' => exact hmap t' (by simp at ht; omega) hlt
        · intro t ht; cases t with
          | zero =>
            have hsub0 : 0 < sub.length := by simp at ht; omega
            have ⟨h1, _⟩ := hbd 0 hsub0
            exact ⟨by simp; omega, fun r hr hr1 hr2 => hfirst hsub0 r hr (by simp at hr1; omega) (by simpa using hr2)⟩
          | succ t' => exact hstrict t' (by simp at ht; omega)
      · have hpc : Pos.Parallel (p ++ [c']) (p ++ [c]) :=
          ⟨fun ⟨_, ht⟩ => by simp [List.append_assoc] at ht; exact hcc' ht.1.symm,
           fun ⟨_, ht⟩ => by simp [List.append_assoc] at ht; exact hcc' ht.1⟩
        have hpar : Pos.Parallel steps[k].pos (p ++ [c]) := by
          rw [hposk]; exact Pos.parallel_of_prefix_left hpc ⟨r', by simp [List.append_assoc]⟩
        have hwk' : steps[k + 1].src.subterm? (p ++ [c]) = some wk := by
          rw [← isChain_adj hc hk1len, steps[k].dst_eq, Term.subterm?_replace_parallel _ _ hpar]; exact hwk
        rcases ih (k + 1) hk1len (by omega) (by omega) (by omega) wk hwk' with
          ⟨sub, idxs, hlen, hsublen, hchain, hbd, hmap, hstrict, hfirst⟩
        refine ⟨sub, idxs, hlen, by omega, hchain,
          fun t ht => let ⟨h1, h2⟩ := hbd t ht; ⟨by omega, h2⟩, hmap, hstrict, ?_⟩
        intro h0 r hr hr1 hr2; by_cases hrk : r = k
        · subst hrk; exact hpar.2
        · exact hfirst h0 r hr (by omega) hr2
  have hm1 : m + 1 < steps.length := by omega
  have hw₀' : steps[m + 1].src.subterm? (p ++ [c]) = some w₀ := by rw [← isChain_adj hc hm1]; exact hw₀
  rcases hbuild (b - (m + 1)) (m + 1) hm1 rfl (Nat.lt_succ_self m) (by omega) w₀ hw₀' with
    ⟨sub, idxs, hlen, hsublen, hchain, hbd, hmap, hstrict, hfirst⟩
  refine ⟨sub, by omega, hchain, ?_, ?_⟩
  · intro t ht q uq hq huq hpre
    have ⟨hk0, hlt0⟩ := hbd t (by omega); have ⟨hk1, hlt1⟩ := hbd (t + 1) ht
    have hidx0lt : idxs[t]'(by omega) < steps.length := by omega
    have hidx1lt : idxs[t + 1]'(by omega) < steps.length := by omega
    have ⟨hpos0, _, hrhs0⟩ := hmap t (by omega) hidx0lt; have ⟨hpos1, hsrc1, _⟩ := hmap (t + 1) ht hidx1lt
    have ⟨hinc, hgap⟩ := hstrict t ht
    have hqfull : (steps[idxs[t + 1]'(by omega)]'hidx1lt).src.subterm? ((p ++ [c]) ++ q) = some uq := by
      rw [Term.subterm?_append, hsrc1]; exact hq
    have hprefull : Pos.Prefix ((p ++ [c]) ++ q) (steps[idxs[t + 1]'(by omega)]'hidx1lt).pos := by
      rw [hpos1]; rcases hpre with ⟨s, hs⟩; exact ⟨s, by rw [hs]; simp [List.append_assoc]⟩
    rcases cleanAlmostUEager_trace_after_root hc hclean (show m < idxs[t + 1]'(by omega) by omega) hidx1lt
      hmp ⟨c, q, by simp [List.append_assoc]⟩ hqfull huq hprefull with ⟨m', hm'1, hm'2, hm'pos, hm'u, hm'mid, hall⟩
    have hm'le : m' ≤ idxs[t]'(by omega) := Nat.le_of_not_gt fun hgt => hgap m' (by omega) hgt hm'2 ⟨q, hm'pos⟩
    have hprevfull := hall (idxs[t]'(by omega)) (by omega) hm'le; rw [hpos0] at hprevfull
    rcases hprevfull with ⟨s, hs⟩; refine ⟨⟨s, by simpa [List.append_assoc] using hs⟩, fun hqeq => ?_⟩
    have hm'eq : m' = idxs[t]'(by omega) := Nat.le_antisymm hm'le (Nat.le_of_not_lt fun hlt => by
      have hst := hm'mid (idxs[t]'(by omega)) hinc hlt
      rw [hpos0, ← hqeq] at hst; exact Pos.not_prefix_of_strictPrefix hst (Pos.prefix_refl _))
    have hstepEq : steps[idxs[t]'(by omega)]'hidx0lt = steps[m']'(by omega) := by congr 1; exact hm'eq.symm
    rw [hrhs0, hstepEq]; exact hm'u
  · intro h0 q uq hq huq hpre
    have ⟨hk0, hlt0⟩ := hbd 0 h0; have hidx0lt : idxs[0]'(by omega) < steps.length := by omega
    have ⟨hpos0, hsrc0, _⟩ := hmap 0 h0 hidx0lt
    have hqfull : (steps[idxs[0]'(by omega)]'hidx0lt).src.subterm? ((p ++ [c]) ++ q) = some uq := by
      rw [Term.subterm?_append, hsrc0]; exact hq
    have hprefull : Pos.Prefix ((p ++ [c]) ++ q) (steps[idxs[0]'(by omega)]'hidx0lt).pos := by
      rw [hpos0]; rcases hpre with ⟨s, hs⟩; exact ⟨s, by rw [hs]; simp [List.append_assoc]⟩
    rcases cleanAlmostUEager_trace_after_root hc hclean (show m < idxs[0]'(by omega) by omega) hidx0lt
      hmp ⟨c, q, by simp [List.append_assoc]⟩ hqfull huq hprefull with ⟨m', hm'1, hm'2, hm'pos, _, _, _⟩
    exact hfirst h0 m' (by omega) (by omega) hm'2 ⟨q, hm'pos⟩

/-- Root-level condition-chain extraction for `IsCleanAlmostUEager`: traces a `U_i^α` term at
`p = steps[b].pos` back to its introduction step `m < b` at `p`, extracting strictly shorter
`IsCleanAlmostUEager` sub-derivations for all conditions and variable bindings. -/
theorem extract_cond_chain {Sym : Type} {R : CTRS Sym} {u₀ uₙ : Term (USym Sym)}
    {steps : List (UStepRec R)} (hc : IsChain u₀ uₙ steps) (hclean : IsCleanAlmostUEager steps)
    {rIdx : Nat} {α : CRule Sym} (hR : R[rIdx]? = some α) {p : Pos} :
    ∀ (cIdx b : Nat) (hb : b < steps.length) (σEnd : Nat → Term (USym Sym)) (sc tc : Term Sym),
      α.conds[cIdx]? = some (sc, tc) → steps[b].pos = p →
      steps[b].src.subterm? p =
        some (.app (.usym rIdx cIdx) ((embed tc).subst σEnd :: (α.varList cIdx).map σEnd)) →
      ∃ (m : Nat) (_hm : m < b) (σs : Nat → Nat → Term (USym Sym)),
        (steps[m]'(by omega)).pos = p ∧
        (steps[m]'(by omega)).src.subterm? p = some ((embed α.lhs).subst (σs 0)) ∧
        (∀ k (hk : k ≤ b), m ≤ k → Pos.Prefix p (steps[k]'(by omega)).pos) ∧
        σs (cIdx + 1) = σEnd ∧
        (∀ j ≤ cIdx, ∀ sj tj, α.conds[j]? = some (sj, tj) →
          ∃ sub : List (UStepRec R), sub.length < steps.length ∧
            IsChain ((embed sj).subst (σs j)) ((embed tj).subst (σs (j + 1))) sub ∧
            IsCleanAlmostUEager sub) ∧
        (∀ j ≤ cIdx, ∀ x ∈ α.varList j,
          ∃ sub : List (UStepRec R), sub.length < steps.length ∧
            IsChain (σs j x) (σs (j + 1) x) sub ∧ IsCleanAlmostUEager sub) := by
  have hstep_root : ∀ (cIdx b : Nat) (hb : b < steps.length) (args : List (Term (USym Sym))),
      steps[b].pos = p → steps[b].src.subterm? p = some (.app (.usym rIdx cIdx) args) →
      ∃ (m : Nat) (_hm : m < b), (steps[m]'(by omega)).pos = p ∧ (steps[m]'(by omega)).rhs.isUTerm ∧
        (∀ k (hk : k < b), m < k → Pos.StrictPrefix p (steps[k]'(by omega)).pos) ∧
        (∀ k (hk : k ≤ b), m ≤ k → Pos.Prefix p (steps[k]'(by omega)).pos) ∧
        (steps[m]'(by omega)).dst.subterm? p =
          some ((steps[m]'(by omega)).rhs.subst (steps[m]'(by omega)).subst) ∧
        (∀ (f : USym Sym) (as : List (Term (USym Sym))),
          (steps[m]'(by omega)).dst.subterm? p = some (.app f as) → f = .usym rIdx cIdx) :=
    fun cIdx b hb args hbp hsub => by
      rcases cleanAlmostUEager_trace_prev_root hc hclean b hb p rIdx cIdx args hsub (hbp ▸ Pos.prefix_refl p) with
        ⟨m, hmb, hmp, hmu, hmid, hall⟩
      refine ⟨m, hmb, hmp, hmu, hmid, hall,
        by rw [(steps[m]'(by omega)).dst_eq, ← hmp, Term.subterm?_replace_same _ (steps[m]'(by omega)).sub_eq],
        fun _ _ hmd => by
          rcases isChain_root_of_strictBelow hc hmb hb hmid hmd with ⟨_, hb', _⟩; rw [hsub] at hb'; cases hb'; rfl⟩
  intro cIdx; induction cIdx with
  | zero =>
    intro b hb σEnd s₀ t₀ hC0 hbp hsub
    rcases hstep_root 0 b hb _ hbp hsub with ⟨m, hmb, hmp, hmu, hmid, hall, hdst_m, hm_dst_root⟩
    have hRule := (steps[m]'(by omega)).rule_mem
    generalize hlE : (steps[m]'(by omega)).lhs = l0 at hRule; generalize hrE : (steps[m]'(by omega)).rhs = r0 at hRule
    cases hRule with
    | orig _ _ => rw [hrE] at hmu; exact False.elim (isOrig_embed _ [] _ rfl hmu)
    | elim _ _ _ => rw [hrE] at hmu; exact False.elim (isOrig_embed _ [] _ rfl hmu)
    | switch _ _ _ => rw [hrE, subst_usym_args] at hdst_m; have := hm_dst_root _ _ hdst_m; cases this
    | @intro rIdx' α' s₀' t₀' hR' hC0' =>
      rw [hrE, subst_usym_args] at hdst_m
      have hf := hm_dst_root _ _ hdst_m; cases hf; rw [hR'] at hR; cases hR; rw [hC0'] at hC0; cases hC0
      refine ⟨m, hmb, fun k => if k = 0 then (steps[m]'(by omega)).subst else σEnd, hmp,
        by simp only [↓reduceIte]; rw [← hmp, (steps[m]'(by omega)).sub_eq, hlE], hall, rfl, ?_, ?_⟩
      · intro j hj sj tj hCj; have : j = 0 := by omega
        subst this; rw [hC0'] at hCj; cases hCj; simp only [ite_of_false (by omega : ¬ 1 = 0), ↓reduceIte]
        exact projectSlice_spec hc hclean hmb hb 0 hmp hmid
          (by rw [Term.subterm?_append, hdst_m]; rfl) (by rw [Term.subterm?_append, hsub]; rfl)
      · intro j hj x hx; have : j = 0 := by omega
        subst this; simp only [ite_of_false (by omega : ¬ 1 = 0), ↓reduceIte]
        rcases List.getElem_of_mem hx with ⟨idx, hlt, rfl⟩
        exact projectSlice_spec hc hclean hmb hb (idx + 1) hmp hmid
          (by rw [Term.subterm?_append, hdst_m]; simp only [Option.bind_some, Term.subterm?, List.getElem?_cons_succ,
                List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl)
          (by rw [Term.subterm?_append, hsub]; simp only [Option.bind_some, Term.subterm?, List.getElem?_cons_succ,
                List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl)
  | succ j ih =>
    intro b hb σEnd sNext tNext hCn hbp hsub
    rcases hstep_root (j + 1) b hb _ hbp hsub with ⟨m₀, hm₀b, hm₀p, hm₀u, hmid, hall, hdst_m₀, hm_dst_root⟩
    have hRule := (steps[m₀]'(by omega)).rule_mem
    generalize hlE : (steps[m₀]'(by omega)).lhs = l0 at hRule; generalize hrE : (steps[m₀]'(by omega)).rhs = r0 at hRule
    cases hRule with
    | orig _ _ => rw [hrE] at hm₀u; exact False.elim (isOrig_embed _ [] _ rfl hm₀u)
    | elim _ _ _ => rw [hrE] at hm₀u; exact False.elim (isOrig_embed _ [] _ rfl hm₀u)
    | intro _ _ => rw [hrE, subst_usym_args] at hdst_m₀; have := hm_dst_root _ _ hdst_m₀; cases this
    | @switch rIdx' j' α' sj' tj' sNext' tNext' hR' hCj' hCn' =>
      rw [hrE, subst_usym_args] at hdst_m₀
      have hf := hm_dst_root _ _ hdst_m₀; cases hf; rw [hR'] at hR; cases hR; rw [hCn'] at hCn; cases hCn
      let σMid := (steps[m₀]'(by omega)).subst
      have hsrc_m₀ : (steps[m₀]'(by omega)).src.subterm? p =
          some (.app (.usym rIdx j) ((embed tj').subst σMid :: (α.varList j).map σMid)) := by
        rw [← hm₀p, (steps[m₀]'(by omega)).sub_eq, hlE, subst_usym_args]
      rcases ih m₀ (by omega) σMid sj' tj' hCj' hm₀p hsrc_m₀ with
        ⟨m, hmm₀, σsPrev, hmp, hsrcm, hallPrev, hEndPrev, hcondsPrev, hvarsPrev⟩
      let σs : Nat → Nat → Term (USym Sym) := fun k => if k ≤ j + 1 then σsPrev k else σEnd
      refine ⟨m, by omega, σs, hmp, by simp only [σs, ite_of_true (Nat.zero_le _)]; exact hsrcm,
        fun k hk hmk => if hkm₀ : k ≤ m₀ then hallPrev k hkm₀ hmk else hall k hk (by omega),
        by simp only [σs, ite_of_false (by omega : ¬ j + 2 ≤ j + 1)], ?_, ?_⟩
      · intro k hk sk tk hCk; by_cases hkj : k ≤ j
        · simp only [σs, ite_of_true (show k ≤ j + 1 by omega), ite_of_true (show k + 1 ≤ j + 1 by omega)]
          exact hcondsPrev k hkj sk tk hCk
        · have : k = j + 1 := by omega
          subst this; rw [hCn'] at hCk; cases hCk
          simp only [σs, ite_of_true (Nat.le_refl _), ite_of_false (by omega : ¬ j + 2 ≤ j + 1), hEndPrev]
          exact projectSlice_spec hc hclean hm₀b hb 0 hm₀p hmid
            (by rw [Term.subterm?_append, hdst_m₀]; rfl) (by rw [Term.subterm?_append, hsub]; rfl)
      · intro k hk x hx; by_cases hkj : k ≤ j
        · simp only [σs, ite_of_true (show k ≤ j + 1 by omega), ite_of_true (show k + 1 ≤ j + 1 by omega)]
          exact hvarsPrev k hkj x hx
        · have : k = j + 1 := by omega
          subst this; simp only [σs, ite_of_true (Nat.le_refl _), ite_of_false (by omega : ¬ j + 2 ≤ j + 1), hEndPrev]
          rcases List.getElem_of_mem hx with ⟨idx, hlt, rfl⟩
          exact projectSlice_spec hc hclean hm₀b hb (idx + 1) hm₀p hmid
            (by rw [Term.subterm?_append, hdst_m₀]; simp only [Option.bind_some, Term.subterm?, List.getElem?_cons_succ,
                  List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl)
            (by rw [Term.subterm?_append, hsub]; simp only [Option.bind_some, Term.subterm?, List.getElem?_cons_succ,
                  List.getElem?_map, List.getElem?_eq_getElem hlt]; rfl)

/-! ### Repaired Piecewise Substitution (`[Gmeiner17-E1]`), `Lemma 10`, and `Lemma 11` -/

/-- Auxiliary lookup scanning condition targets `t_j` from index `j` upward. -/
def piecewiseCondLookup {Sym : Type} (R : CTRS Sym) (σs : Nat → Nat → Term (USym Sym))
    (x : Nat) : List (Term Sym × Term Sym) → Nat → Term Sym
  | [], _ => .var x
  | (_, ti) :: rest, j => if x ∈ ti.vars then tb R (σs (j + 1) x) else piecewiseCondLookup R σs x rest (j + 1)
/-- Repaired piecewise substitution `σ` on pairwise-disjoint `Var(l), Var(t_0), ..., Var(t_{k-1})`
satisfying `l σ = tb(l σ₀)` (`[Gmeiner17-E1]`) and `t_j σ = tb(t_j σ_{j+1})`. -/
def piecewiseSubst {Sym : Type} (R : CTRS Sym) (α : CRule Sym)
    (σs : Nat → Nat → Term (USym Sym)) (x : Nat) : Term Sym :=
  if x ∈ α.lhs.vars then tb R (σs 0 x) else piecewiseCondLookup R σs x α.conds 0
/-- Repaired identity `[Gmeiner17-E1]`: `α.lhs.subst (piecewiseSubst R α σs) = tb R ((embed α.lhs).subst (σs 0))`. -/
theorem piecewiseSubst_lhs {Sym : Type} (R : CTRS Sym) (α : CRule Sym) (σs : Nat → Nat → Term (USym Sym)) :
    α.lhs.subst (piecewiseSubst R α σs) = tb R ((embed α.lhs).subst (σs 0)) := by
  rw [tb_subst_embed]; exact Term.subst_eq_of_agree fun x hx => ite_of_true hx
/-- Auxiliary evaluation of `piecewiseCondLookup` on disjoint condition targets. -/
theorem piecewiseCondLookup_eq {Sym : Type} (R : CTRS Sym) (σs : Nat → Nat → Term (USym Sym)) (x : Nat) :
    ∀ (cs : List (Term Sym × Term Sym)) (base j : Nat) (sj tj : Term Sym),
      cs[j]? = some (sj, tj) → x ∈ tj.vars →
      (∀ k < j, ∀ sk tk, cs[k]? = some (sk, tk) → x ∉ tk.vars) →
      piecewiseCondLookup R σs x cs base = tb R (σs (base + j + 1) x)
  | [], _, _, _, _, hC, _, _ => by simp at hC
  | (_, _) :: _, base, 0, _, _, hC, hx, _ => by
    simp at hC; rcases hC with ⟨rfl, rfl⟩; simp only [piecewiseCondLookup, ite_of_true hx, Nat.add_zero]
  | (s₀, t₀) :: rest, base, j + 1, sj, tj, hC, hx, hdisj => by
    simp only [piecewiseCondLookup, ite_of_false (hdisj 0 (Nat.zero_lt_succ j) s₀ t₀ rfl)]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using piecewiseCondLookup_eq R σs x rest
      (base + 1) j sj tj hC hx (fun k hk sk tk hCk => hdisj (k + 1) (Nat.succ_lt_succ hk) sk tk hCk)
/-- Under right-stability, `piecewiseSubst R α σs` agrees with `tbSubst R (σs (j + 1))` on `t_j.vars`. -/
theorem piecewiseSubst_cond_rhs {Sym : Type} {R : CTRS Sym} {α : CRule Sym}
    (hRS : α.isRightStable R) (σs : Nat → Nat → Term (USym Sym))
    {j : Nat} {sj tj : Term Sym} (hCj : α.conds[j]? = some (sj, tj)) {x : Nat} (hx : x ∈ tj.vars) :
    piecewiseSubst R α σs x = tb R (σs (j + 1) x) := by
  have hnotV : x ∉ α.varList j := (hRS j sj tj hCj).2 x hx
  simp only [piecewiseSubst, ite_of_false (fun h => hnotV (CRule.lhs_vars_subset_varList α j h))]
  simpa using piecewiseCondLookup_eq R σs x α.conds 0 j sj tj hCj hx fun k hk _ _ hCk hxt =>
    hnotV (CRule.varList_mono α (by omega : k + 1 ≤ j) (CRule.cond_rhs_vars_subset_varList_succ α hCk hxt))
/-- Under right-stability and stepwise `tb` reductions on `X_j`, `σ x →*_R tb (σs j x)` for `x ∈ X_j`. -/
theorem piecewiseSubst_redStar_varList {Sym : Type} {R : CTRS Sym} {α : CRule Sym}
    (hRS : α.isRightStable R) (σs : Nat → Nat → Term (USym Sym))
    (hstep : ∀ j < α.conds.length, ∀ x ∈ α.varList j, RedStar (CStep R) (tb R (σs j x)) (tb R (σs (j + 1) x))) :
    ∀ (j : Nat), j ≤ α.conds.length → ∀ x ∈ α.varList j,
      RedStar (CStep R) (piecewiseSubst R α σs x) (tb R (σs j x)) := by
  intro j; induction j with
  | zero => intro _ x hx; rw [piecewiseSubst, ite_of_true (mem_dedup.mp hx)]; exact RedStar.refl _
  | succ j ih =>
    intro hle x hx; cases hCj : α.conds[j]? with
    | none => rw [List.getElem?_eq_getElem (by omega : j < α.conds.length)] at hCj; cases hCj
    | some p =>
      rcases p with ⟨sj, tj⟩; rcases (CRule.mem_varList_succ_iff α hCj).mp hx with hxprev | hxt
      · exact RedStar.trans (ih (by omega) x hxprev) (hstep j (by omega) x hxprev)
      · rw [piecewiseSubst_cond_rhs hRS σs hCj hxt]; exact RedStar.refl _

/-- **Lemma 10 (Technical Key Lemma — Strong-Induction Soundness, Gmeiner 2017 p. 38–39):**
For a right-stable DCTRS `R`, every `IsCleanAlmostUEager` derivation `u₀ →* uₙ` satisfies
`tb R u₀ →*_R tb R uₙ`. -/
theorem lemma10_clean_almostUEager_sound {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) :
    ∀ (n : Nat) {u₀ uₙ : Term (USym Sym)} {steps : List (UStepRec R)},
      steps.length ≤ n → IsChain u₀ uₙ steps → IsCleanAlmostUEager steps →
      RedStar (CStep R) (tb R u₀) (tb R uₙ) := by
  intro n; induction n with
  | zero =>
    intro _ _ steps hlen hc _; cases steps with | nil => cases hc; exact RedStar.refl _ | cons _ _ => simp at hlen
  | succ n ih =>
    intro u₀ uₙ steps hlen hc hclean
    cases hne : steps.length with
    | zero => cases steps with | nil => cases hc; exact RedStar.refl _ | cons _ _ => simp at hne
    | succ len' =>
      rcases list_snoc_split (xs := steps) (fun h => by simp [h] at hne) with ⟨init, last, hsplit⟩
      have hinitLen : init.length = len' := by have := congrArg List.length hsplit; simp at this; omega
      have hinitTake : init = steps.take len' := by rw [hsplit, List.take_left' hinitLen]
      rcases isChain_append_iff.mp (hsplit ▸ hc) with ⟨uMid, hinitChain, hsrcLast, hdstLast⟩; cases hdstLast
      have hpref : RedStar (CStep R) (tb R u₀) (tb R uMid) :=
        ih (by omega) hinitChain (hinitTake ▸ isCleanAlmostUEager_take hclean len')
      have hRule := last.rule_mem; generalize hlE : last.lhs = l0 at hRule; generalize hrE : last.rhs = r0 at hRule
      cases hRule with
      | @orig _ α hR hEmpty =>
        refine RedStar.trans hpref (lemma9_tb_root (u := uMid) (v := last.dst) (p := last.pos)
          (hsrcLast ▸ last.sub_eq) (hsrcLast ▸ last.dst_eq) (RedStar.single ?_))
        rw [hlE, hrE, tb_subst_embed, tb_subst_embed]
        exact cStep_of_conds (List.mem_of_getElem? hR) (p := []) rfl fun _ hc => by
          rw [hEmpty] at hc; exact absurd hc List.not_mem_nil
      | @intro _ α s₀ t₀ hR hC =>
        exact RedStar.trans hpref (lemma9_tb_root (u := uMid) (v := last.dst) (p := last.pos)
          (hsrcLast ▸ last.sub_eq) (hsrcLast ▸ last.dst_eq)
          (by rw [hlE, hrE, tb_intro_eq hR hC last.subst]; exact RedStar.refl _))
      | @switch _ i α si ti sNext _ hR _ _ =>
        exact RedStar.trans hpref (lemma9_tb_root (u := uMid) (v := last.dst) (p := last.pos)
          (hsrcLast ▸ last.sub_eq) (hsrcLast ▸ last.dst_eq)
          (by rw [hlE, hrE, tb_switch_eq (i := i) (ti := ti) (sNext := sNext) hR last.subst]; exact RedStar.refl _))
      | @elim rIdx i α si ti hR hCi hLast =>
        have hlastIdx : len' < steps.length := by omega
        have hgetLast : steps[len'] = last := by
          simpa [hsplit] using show (init ++ [last])[len']'(by simp [hinitLen]) = last by
            rw [List.getElem_append_right (by omega)]; simp [hinitLen]
        have hsubLast : steps[len'].src.subterm? last.pos =
            some (.app (.usym rIdx i) ((embed ti).subst last.subst :: (α.varList i).map last.subst)) := by
          rw [hgetLast, last.sub_eq, hlE, subst_usym_args]
        rcases extract_cond_chain hc hclean hR i len' hlastIdx last.subst si ti hCi (by rw [hgetLast]) hsubLast with
          ⟨m, hmlt, σs, hmp, hsrcm, hallBelow, hEnd, hcondSubs, hvarSubs⟩
        have hαD := hDCTRS α (List.mem_of_getElem? hR); have hαRS := hRS α (List.mem_of_getElem? hR)
        have hvarRed : ∀ j < α.conds.length, ∀ x ∈ α.varList j,
            RedStar (CStep R) (tb R (σs j x)) (tb R (σs (j + 1) x)) := fun j hj x hx =>
          let ⟨_, hsubLen, hsubC, hsubE⟩ := hvarSubs j (by omega) x hx; ih (by omega) hsubC hsubE
        let σ := piecewiseSubst R α σs
        have hcondsSat : ∀ c ∈ α.conds, RedStar (CStep R) (c.1.subst σ) (c.2.subst σ) := fun c hcMem => by
          rcases List.getElem_of_mem hcMem with ⟨j, hjlt, rfl⟩
          have hCj : α.conds[j]? = some (α.conds[j].1, α.conds[j].2) := List.getElem?_eq_getElem hjlt
          have h1 : RedStar (CStep R) (α.conds[j].1.subst σ) (tb R ((embed α.conds[j].1).subst (σs j))) := by
            rw [tb_subst_embed]; exact redStar_cStep_subst fun x hx =>
              piecewiseSubst_redStar_varList hαRS σs hvarRed j (Nat.le_of_lt hjlt) x (hαD.2.1 j _ _ hCj x hx)
          rcases hcondSubs j (by omega) _ _ hCj with ⟨_, hsubLen, hsubC, hsubE⟩
          have h3 : tb R ((embed α.conds[j].2).subst (σs (j + 1))) = α.conds[j].2.subst σ := by
            rw [tb_subst_embed]; exact Term.subst_eq_of_agree fun x hx => (piecewiseSubst_cond_rhs hαRS σs hCj hx).symm
          exact RedStar.trans h1 (h3 ▸ ih (by omega) hsubC hsubE)
        have hblockRoot : RedStar (CStep R)
            (tb R ((embed α.lhs).subst (σs 0))) (tb R ((embed α.rhs).subst last.subst)) := by
          rw [← piecewiseSubst_lhs R α σs]
          refine RedStar.head (cStep_of_conds (List.mem_of_getElem? hR) (p := []) rfl hcondsSat) ?_
          rw [tb_subst_embed, ← hEnd, hLast]
          exact redStar_cStep_subst fun x hx =>
            piecewiseSubst_redStar_varList hαRS σs hvarRed α.conds.length (Nat.le_refl _) x (hαD.2.2 x hx)
        have hallDrop : ∀ s ∈ steps.drop m, Pos.Prefix last.pos s.pos := fun s hs => by
          rcases List.getElem_of_mem hs with ⟨t, ht, rfl⟩; rw [List.getElem_drop]
          exact hallBelow (m + t) (by simp at ht; omega) (Nat.le_add_right m t)
        have hdst_sub : last.dst.subterm? last.pos = some ((embed α.rhs).subst last.subst) := by
          rw [last.dst_eq, Term.subterm?_replace_same _ last.sub_eq, hrE]
        have hrepEq : last.dst = (steps[m]'(by omega)).src.replace last.pos ((embed α.rhs).subst last.subst) :=
          isChain_replace_of_all_below (isChain_drop hc (by omega)) hallDrop hsrcm hdst_sub
        exact RedStar.trans
          (ih (by simp [List.length_take]; omega) (isChain_take hc (by omega)) (isCleanAlmostUEager_take hclean m))
          (hrepEq ▸ tb_replace_redStar _ hsrcm hblockRoot)

/-- **Lemma 11 (Soundness of Almost-`U`-Eager Derivations, Gmeiner 2017 p. 39):**
For a right-stable DCTRS `R`, every almost-`U`-eager derivation `embed u₀ →*_{U_seq(R)} uₙ`
satisfies `u₀ →*_R tb(uₙ)`. -/
theorem lemma11_almostUEager_sound {Sym : Type} {R : CTRS Sym}
    (hDCTRS : IsDCTRS R) (hRS : IsRightStable R) {u₀ : Term Sym} {uₙ : Term (USym Sym)}
    {steps : List (UStepRec R)} (hc : IsChain (embed u₀) uₙ steps) (heag : IsAlmostUEager steps) :
    RedStar (CStep R) u₀ (tb R uₙ) := by
  have h := lemma10_clean_almostUEager_sound hDCTRS hRS steps.length (Nat.le_refl _) hc
    (isCleanAlmostUEager_of_isOrig hc (isOrig_embed u₀) heag)
  rw [tb_embed] at h; exact h

end PNP.Gmeiner17
