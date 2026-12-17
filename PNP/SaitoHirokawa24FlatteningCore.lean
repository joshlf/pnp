/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.SaitoHirokawa24MPOAndDPSimulationCore

/-!
# Saito–Hirokawa (FSCD 2024) Module 3a: Flattening TRS `F(G)` and Flattened MPOs for `R`-Steps

This module builds the zero-Mathlib flattening TRS `F(G)`, convergence via Huet's Newman Lemma,
canonical flattening normal form `flattenNorm`, and the flattened-MPO theory for strict `R`-steps
from Teppei Saito and Nao Hirokawa, *"Simulating Dependency Pairs by Semantic Labeling"*
(*9th International Conference on Formal Structures for Computation and Deduction (FSCD 2024)*,
LIPIcs Vol. 299, Art. 13, pp. 13:1–13:20, `doi:10.4230/LIPIcs.FSCD.2024.13`):

1. **Flattening Signature, Extended Precedence, and Convergent `F(G)` (§5, Definition 26):**
   Compound-extended signature `FlatSym F`, extended precedence `extPrec` with minimal compound
   symbols, minimum ground term `c_0` (`mpoGe_comp0_of_ground`), flattening TRS `flattenTRS` and
   equivalent step relation `FlatStep`, termination via `Huet80.noetherian_of_measure`, local
   confluence `flatStep_wcr`, convergence via **Huet's Newman Lemma**
   (`Huet80.huet80_newman_lemma`), unique normal forms via `Huet80.convergent_normalForm_unique`,
   and computable canonical normal form `flattenNorm` with substitution-distribution and `OnlyG`
   invariants.
2. **Flattened MPOs for `R`-Steps (§6 & Appendix B):** **Lemmas 53–54** (rigid subterm
   preservation), **Lemma 34** (`t ≿_mpo t↓`), **Lemma 32** (closure of `≻_G` under substitutions),
   **Lemma 33** (including the repair for `g ∈ G` where `¬(f ≻ g)` via the compound symbol
   `c_n ∈ F_c`), unified `unwrapComp`/`mkFlat` monotonicity covering **Lemma 35** (including the
   `n = 2, k = 0` singleton collapse repair), **Lemma 36**, **Lemma 42**, and **Theorem 37**.
-/

set_option autoImplicit false

namespace PNP.SaitoHirokawa24FlatteningCore

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.SaitoHirokawa24MPOAndDPSimulationCore

/-! ## Section 1: Flattening Signature, Extended Precedence, and Convergent `F(G)` (§5) -/

/-- Extended signature `F ∪ F_c` adjoining a fresh `k`-ary compound symbol `c_k` for each `k : Nat`. -/
inductive FlatSym (F : Type) : Type where
  | orig : F → FlatSym F
  | comp : Nat → FlatSym F
  deriving DecidableEq

/-- Extended arity on `FlatSym F`: `ar (orig f) = ar f` and `ar (comp k) = k`. -/
def flatArity {F : Type} (ar : F → Nat) : FlatSym F → Nat
  | .orig f => ar f
  | .comp k => k

/-- Flattened symbol subset `G ∪ F_c` on `FlatSym F`. -/
def FlatG {F : Type} (G : F → Prop) : FlatSym F → Prop
  | .orig f => G f
  | .comp _ => True

/-- Embedding `T(F, V) → T(F ∪ F_c, V)`. -/
def liftFlat {F V : Type} : Term F V → Term (FlatSym F) V
  | .var x => .var x
  | .app f ts => .app (.orig f) (ts.map liftFlat)

/-- Simplification equation for `liftFlat` on variables. -/
@[simp] theorem liftFlat_var {F V : Type} (x : V) :
    liftFlat (F := F) (.var x) = .var x := by simp [liftFlat]

/-- Simplification equation for `liftFlat` on applications. -/
@[simp] theorem liftFlat_app {F V : Type} (f : F) (ts : List (Term F V)) :
    liftFlat (.app f ts) = .app (.orig f) (ts.map liftFlat) := by simp [liftFlat]

/-- Lifting contexts from `F` to `FlatSym F`. -/
def liftFlatCtx {F V : Type} : Ctx F V → Ctx (FlatSym F) V
  | .hole => .hole
  | .app f l c r => .app (.orig f) (l.map liftFlat) (liftFlatCtx c) (r.map liftFlat)

/-- `liftFlat` commutes with context filling. -/
theorem liftFlat_fill {F V : Type} (c : Ctx F V) (t : Term F V) :
    liftFlat (c.fill t) = (liftFlatCtx c).fill (liftFlat t) := by
  induction c with
  | hole => rfl
  | app f l c' r ih => simp [Ctx.fill, liftFlatCtx, List.map_append, ih]

/-- `liftFlat` commutes with substitutions. -/
theorem liftFlat_subst {F V : Type} (σ : Subst F V) (t : Term F V) :
    liftFlat (t.subst σ) = (liftFlat t).subst (fun x => liftFlat (σ x)) := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [Term.subst_app, liftFlat_app, List.map_map]
    exact congrArg (Term.app (.orig f)) (List.map_congr_left (fun u hu => ih u hu))

/-- `liftFlat` preserves `varList` verbatim. -/
theorem liftFlat_varList {F V : Type} (t : Term F V) : (liftFlat t).varList = t.varList := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [liftFlat_app, Term.varList_app, List.flatMap_map]
    induction ts with
    | nil => rfl
    | cons u us ihu =>
      simp only [List.flatMap_cons]
      rw [ih u (by simp), ihu (fun v hv => ih v (by simp [hv]))]

/-- `liftFlat` preserves `WellArity`. -/
theorem liftFlat_wellArity {F V : Type} {ar : F → Nat} {t : Term F V} (ht : t.WellArity ar) :
    (liftFlat t).WellArity (flatArity ar) := by
  induction t using Term.ind with
  | hvar x => simp; exact .var x
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      simp only [liftFlat_app]
      refine .app (by simp [flatArity, hlen]) (fun u hu => ?_)
      rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩; exact ih v hv (hts v hv)

/-- `liftFlat` preserves strict subterms. -/
theorem liftFlat_strictSubterm {F V : Type} {s t : Term F V} (h : StrictSubterm s t) :
    StrictSubterm (liftFlat s) (liftFlat t) := by
  rcases h with ⟨c, hne, rfl⟩
  refine ⟨liftFlatCtx c, ?_, liftFlat_fill c t⟩
  cases c with | hole => exact False.elim (hne rfl) | app _ _ _ _ => intro hc; cases hc

/-- Extended precedence pair `(≿', ≻')` on `FlatSym F` adjoining compound symbols as minimal (§5). -/
def extPrec {F : Type} (P : OrderPair F) : OrderPair (FlatSym F) where
  ge := fun x y => match x, y with
    | .orig f, .orig g => P.ge f g
    | _, .comp _ => True
    | .comp _, .orig _ => False
  gt := fun x y => match x, y with
    | .orig f, .orig g => P.gt f g
    | .orig _, .comp _ => True
    | .comp _, _ => False
  ge_refl := fun x => by cases x with | orig f => exact P.ge_refl f | comp _ => trivial
  ge_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;> first | trivial | cases hxy | cases hyz | exact P.ge_trans hxy hyz
  gt_irrefl := fun x hx => by cases x with | orig f => exact P.gt_irrefl f hx | comp _ => exact hx
  gt_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;> first | trivial | cases hxy | cases hyz | exact P.gt_trans hxy hyz
  ge_gt_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;> first | trivial | cases hxy | cases hyz | exact P.ge_gt_trans hxy hyz
  gt_ge_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z <;> first | trivial | cases hxy | cases hyz | exact P.gt_ge_trans hxy hyz

/-- Well-foundedness of `extPrec P` whenever `P` is well-founded (§5). -/
theorem extPrec_wf {F : Type} (P : OrderPair F) (hWF : P.WellFounded) : (extPrec P).WellFounded := by
  have hcomp : ∀ k, Acc (fun y x => (extPrec P).gt x y) (FlatSym.comp k) := fun k =>
    Acc.intro (FlatSym.comp k) (fun _ h => False.elim h)
  have horig : ∀ f, Acc (fun y x => (extPrec P).gt x y) (FlatSym.orig f) := fun f =>
    WellFounded.induction (C := fun f => Acc (fun y x => (extPrec P).gt x y) (FlatSym.orig f)) hWF f
      (fun f ih => Acc.intro (FlatSym.orig f) (fun y hy => by
        cases y with | orig g => exact ih g hy | comp k => exact hcomp k))
  exact ⟨fun x => by cases x with | orig f => exact horig f | comp k => exact hcomp k⟩

/-- Compound constant `c_0` is the minimum ground term under `mpoGe (extPrec P)`. -/
theorem mpoGe_comp0_of_ground {F V : Type} (P : OrderPair F) {t : Term (FlatSym F) V}
    (hg : t.Ground) : mpoGe (extPrec P) t (Term.app (FlatSym.comp 0) []) := by
  cases t with
  | var x => simp [Term.Ground] at hg
  | app f ts =>
    exact Mpo.of_mulRel (by cases f <;> trivial)
      ⟨[], ts, [], .refl _, .refl _, (fun _ h => by cases h), (fun _ h => by cases h),
       (fun h => by cases h)⟩

/-- Helper list `[var offset, ..., var (offset + n - 1)]`. -/
def varTermListFrom {F : Type} (offset n : Nat) : List (Term F Nat) :=
  (List.range n).map (fun i => .var (offset + i))

-- Applying `listSubst (l ++ us ++ r)` to `varTermListFrom` recovers the middle slice `us`.
private theorem map_listSubst_varTermListFrom {F : Type} (l us r : List (Term F Nat)) :
    (varTermListFrom l.length us.length).map (Term.subst (listSubst (l ++ us ++ r))) = us := by
  apply List.ext_getElem
  · simp [varTermListFrom]
  · intro i _ hi2
    have hlt : l.length + i < (l ++ (us ++ r)).length := by simp [List.length_append]; omega
    simp only [varTermListFrom, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Term.subst_var, listSubst, List.getD_eq_getElem?_getD,
      List.append_assoc, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    congr 1; omega

/-- **Definition 26 (Saito–Hirokawa 2024, §5):** The flattening TRS `F(G)` over `F ∪ F_c`. -/
def flattenTRS {F : Type} (ar : F → Nat) (G : F → Prop) : TRS (FlatSym F) Nat := fun rl =>
  (∃ f, G f ∧ rl = ⟨.app (.orig f) (varTermList (ar f)), .app (.comp (ar f)) (varTermList (ar f))⟩) ∨
  rl = ⟨.app (.comp 1) [.var 0], .var 0⟩ ∨
  (∃ k m n, rl = ⟨.app (.comp (k + n + 1))
      (varTermList k ++ .app (.comp m) (varTermListFrom k m) :: varTermListFrom (k + m) n),
      .app (.comp (k + m + n)) (varTermList (k + m + n))⟩)

/-- Structural one-step flattening relation equivalent to `Step (flattenTRS ar G)`. -/
inductive FlatStep {F V : Type} (ar : F → Nat) (G : F → Prop) : ARS (Term (FlatSym F) V) where
  | r1 {f : F} {ts : List (Term (FlatSym F) V)} :
      G f → ts.length = ar f → FlatStep ar G (.app (.orig f) ts) (.app (.comp (ar f)) ts)
  | r2 {u : Term (FlatSym F) V} : FlatStep ar G (.app (.comp 1) [u]) u
  | r3 {l us r : List (Term (FlatSym F) V)} :
      FlatStep ar G
        (.app (.comp (l.length + r.length + 1)) (l ++ .app (.comp us.length) us :: r))
        (.app (.comp (l.length + us.length + r.length)) (l ++ us ++ r))
  | arg {f : FlatSym F} {l r : List (Term (FlatSym F) V)} {s t : Term (FlatSym F) V} :
      FlatStep ar G s t → FlatStep ar G (.app f (l ++ s :: r)) (.app f (l ++ t :: r))

/-- Context closure of `FlatStep`. -/
theorem FlatStep.ctx {F V : Type} {ar : F → Nat} {G : F → Prop} (c : Ctx (FlatSym F) V)
    {s t : Term (FlatSym F) V} (h : FlatStep ar G s t) :
    FlatStep ar G (c.fill s) (c.fill t) := by
  induction c with | hole => exact h | app f l c' r ih => exact .arg ih

/-- Context closure of `RedStar (FlatStep ar G)`. -/
theorem RedStar.flatStep_ctx {F V : Type} {ar : F → Nat} {G : F → Prop} (c : Ctx (FlatSym F) V)
    {s t : Term (FlatSym F) V} (h : RedStar (FlatStep ar G) s t) :
    RedStar (FlatStep ar G) (c.fill s) (c.fill t) := by
  induction h with | refl => exact RedStar.refl _ | tail _ hs ih => exact RedStar.tail ih (hs.ctx c)

/-- Exact equivalence `FlatStep ar G s t ↔ Step (flattenTRS ar G) s t`. -/
theorem flatStep_iff_step_flattenTRS {F : Type} {ar : F → Nat} {G : F → Prop}
    {s t : Term (FlatSym F) Nat} : FlatStep ar G s t ↔ Step (flattenTRS ar G) s t := by
  constructor
  · intro h; induction h with
    | @r1 f ts hgf hlen =>
      exact ⟨_, .hole, listSubst ts, Or.inl ⟨f, hgf, rfl⟩,
        by simp [Ctx.fill, ← hlen, map_subst_varTermList],
        by simp [Ctx.fill, ← hlen, map_subst_varTermList]⟩
    | @r2 u =>
      exact ⟨_, .hole, fun _ => u, Or.inr (Or.inl rfl), by simp [Ctx.fill], by simp [Ctx.fill]⟩
    | @r3 l us r =>
      let σ := listSubst (l ++ us ++ r)
      have h1 : (varTermList l.length).map (Term.subst σ) = l := by
        simpa [σ, varTermList, varTermListFrom, List.append_assoc, Function.comp_def] using
          map_listSubst_varTermListFrom [] l (us ++ r)
      have h2 : (varTermListFrom l.length us.length).map (Term.subst σ) = us :=
        map_listSubst_varTermListFrom l us r
      have h3 : (varTermListFrom (l.length + us.length) r.length).map (Term.subst σ) = r := by
        simpa [σ, List.length_append, List.append_assoc] using
          map_listSubst_varTermListFrom (l ++ us) r []
      have hall : (varTermList (l.length + us.length + r.length)).map (Term.subst σ) = l ++ us ++ r := by
        have hlen : (l ++ us ++ r).length = l.length + us.length + r.length := by
          simp [List.length_append]; omega
        rw [← hlen]; exact map_subst_varTermList (l ++ us ++ r)
      refine ⟨_, .hole, σ, Or.inr (Or.inr ⟨l.length, us.length, r.length, rfl⟩), ?_, ?_⟩
      · simp only [Ctx.fill, Term.subst_app, List.map_append, List.map_cons, h1, h2, h3]
      · simp only [Ctx.fill, Term.subst_app, hall]
    | arg _ ih => exact Step.ctx (.app _ _ .hole _) ih
  · rintro ⟨rl, c, σ, hrl, rfl, rfl⟩
    apply FlatStep.ctx c
    rcases hrl with ⟨f, hgf, rfl⟩ | rfl | ⟨k, m, n, rfl⟩
    · simp only [Term.subst_app]; exact .r1 hgf (by simp [varTermList])
    · simp only [Term.subst_app, List.map_cons, List.map_nil, Term.subst_var]; exact .r2
    · simp only [Term.subst_app, List.map_append, List.map_cons]
      have hl : ((varTermList (F := FlatSym F) k).map (Term.subst σ)).length = k := by
        simp [varTermList]
      have hm : ((varTermListFrom (F := FlatSym F) k m).map (Term.subst σ)).length = m := by
        simp [varTermListFrom]
      have hr : ((varTermListFrom (F := FlatSym F) (k + m) n).map (Term.subst σ)).length = n := by
        simp [varTermListFrom]
      have hcat : (varTermList (F := FlatSym F) (k + m + n)).map (Term.subst σ) =
          (varTermList k).map (Term.subst σ) ++
          (varTermListFrom k m).map (Term.subst σ) ++
          (varTermListFrom (k + m) n).map (Term.subst σ) := by
        apply List.ext_getElem
        · simp [varTermList, varTermListFrom, List.length_append]; omega
        · intro i hi1 _
          simp only [varTermList, varTermListFrom, List.map_map, List.length_map,
            List.length_range] at hi1 ⊢
          by_cases h1 : i < k
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
            simp
          · by_cases h2 : i < k + m
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range,
                Function.comp_apply, Term.subst_var]; congr 1; omega
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_map,
                List.length_range, Function.comp_apply, Term.subst_var]; congr 1; omega
      have hstep := @FlatStep.r3 F Nat ar G
        ((varTermList k).map (Term.subst σ))
        ((varTermListFrom k m).map (Term.subst σ))
        ((varTermListFrom (k + m) n).map (Term.subst σ))
      rw [hcat]; simpa only [hl, hm, hr] using hstep

/-- Number of `G`-symbols occurring in a term over `FlatSym F`. -/
def countG {F V : Type} (G : F → Prop) [DecidablePred G] : Term (FlatSym F) V → Nat
  | .var _ => 0
  | .app (.orig f) ts => (if G f then 1 else 0) + (ts.map (countG G)).sum
  | .app (.comp _) ts => (ts.map (countG G)).sum

/-- Termination measure `|t| + countG G t` strictly decreasing on every `FlatStep`. -/
def flatMeasure {F V : Type} (G : F → Prop) [DecidablePred G] (t : Term (FlatSym F) V) : Nat :=
  t.size + countG G t

/-- Every `FlatStep` strictly decreases `flatMeasure`. -/
theorem flatStep_measure_lt {F V : Type} {ar : F → Nat} (G : F → Prop) [DecidablePred G]
    {s t : Term (FlatSym F) V} (h : FlatStep ar G s t) : flatMeasure G t < flatMeasure G s := by
  induction h with
  | r1 hgf _ => simp [flatMeasure, Term.size, countG, hgf]
  | r2 => simp [flatMeasure, Term.size, countG]
  | r3 => simp [flatMeasure, Term.size, countG, List.map_append, List.sum_append]
  | @arg f l r s' t' _ ih =>
    cases f <;> simp only [flatMeasure, Term.size, countG, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons] at ih ⊢ <;> omega

/-- `FlatStep ar G` is Noetherian (terminating) for every `G` (§5, Definition 26). -/
theorem flatStep_noetherian {F V : Type} (ar : F → Nat) (G : F → Prop) :
    Noetherian (FlatStep (V := V) ar G) := by
  letI : DecidablePred G := fun f => Classical.propDecidable (G f)
  exact noetherian_of_measure (flatMeasure G) (fun _ _ h => flatStep_measure_lt G h)

-- Trichotomy on two list decompositions `l₁ ++ a :: r₁ = l₂ ++ b :: r₂`.
private theorem list_split_eq_cases {α : Type} {l₁ l₂ r₁ r₂ : List α} {a b : α}
    (h : l₁ ++ a :: r₁ = l₂ ++ b :: r₂) :
    (l₁ = l₂ ∧ a = b ∧ r₁ = r₂) ∨
    (∃ mid, l₂ = l₁ ++ a :: mid ∧ r₁ = mid ++ b :: r₂) ∨
    (∃ mid, l₁ = l₂ ++ b :: mid ∧ r₂ = mid ++ a :: r₁) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
    | cons x l₂' => cases h; exact Or.inr (Or.inl ⟨l₂', rfl, rfl⟩)
  | cons x l₁' ih =>
    cases l₂ with
    | nil => cases h; exact Or.inr (Or.inr ⟨l₁', rfl, rfl⟩)
    | cons y l₂' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases ih h' with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨mid, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨mid, rfl, rfl⟩)

-- Helper closing the critical-pair peak between `FlatStep.r3` and `FlatStep.arg`.
private theorem flatStep_r3_arg_join {F V : Type} {ar : F → Nat} {G : F → Prop}
    {l₁ us₁ r₁ l₂ r₂ : List (Term (FlatSym F) V)} {a b : Term (FlatSym F) V}
    (heq : l₁ ++ .app (.comp us₁.length) us₁ :: r₁ = l₂ ++ a :: r₂)
    (hab : FlatStep ar G a b) :
    Joinable (FlatStep ar G)
      (.app (.comp (l₁.length + us₁.length + r₁.length)) (l₁ ++ us₁ ++ r₁))
      (.app (.comp (l₁.length + r₁.length + 1)) (l₂ ++ b :: r₂)) := by
  rcases list_split_eq_cases heq with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
  · generalize hsrc : Term.app (FlatSym.comp us₁.length) us₁ = src at hab
    cases hab with
    | r1 => cases hsrc
    | r2 =>
      injection hsrc with _ hargs; subst hargs
      have hk : l₁.length + 1 + r₁.length = l₁.length + r₁.length + 1 := by omega
      simp only [List.length_singleton, List.append_assoc, List.singleton_append, hk]
      exact Joinable.refl _
    | @r3 lu uin ru =>
      injection hsrc with _ hargs; subst hargs
      refine ⟨.app (.comp (l₁.length + (lu.length + uin.length + ru.length) + r₁.length))
        (l₁ ++ (lu ++ uin ++ ru) ++ r₁), ?_, ?_⟩
      · have hs1 := @FlatStep.r3 F V ar G (l₁ ++ lu) uin (ru ++ r₁)
        simp only [List.length_append, List.length_cons, List.append_assoc] at hs1 ⊢
        have hk1 : l₁.length + (lu.length + (ru.length + 1)) + r₁.length =
            l₁.length + lu.length + (ru.length + r₁.length) + 1 := by omega
        have hk2 : l₁.length + lu.length + uin.length + (ru.length + r₁.length) =
            l₁.length + (lu.length + uin.length + ru.length) + r₁.length := by omega
        rw [hk1, ← hk2]; exact RedStar.single hs1
      · have hs2 := @FlatStep.r3 F V ar G l₁ (lu ++ uin ++ ru) r₁
        simp only [List.length_append] at hs2 ⊢; exact RedStar.single hs2
    | @arg _ lu ru a' b' hab' =>
      injection hsrc with hf_eq hargs; subst hf_eq; subst hargs
      refine ⟨.app (.comp (l₁.length + (lu.length + 1 + ru.length) + r₁.length))
        (l₁ ++ (lu ++ b' :: ru) ++ r₁), ?_, ?_⟩
      · have hs1 := @FlatStep.arg F V ar G
          (.comp (l₁.length + (lu.length + 1 + ru.length) + r₁.length))
          (l₁ ++ lu) (ru ++ r₁) a' b' hab'
        simp only [List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hs1 ⊢
        have hk : l₁.length + (lu.length + (ru.length + 1)) + r₁.length =
            l₁.length + (lu.length + 1 + ru.length) + r₁.length := by omega
        rw [hk]; exact RedStar.single hs1
      · have hs2 := @FlatStep.r3 F V ar G l₁ (lu ++ b' :: ru) r₁
        simp only [List.length_append, List.length_cons] at hs2 ⊢
        have hk : lu.length + (ru.length + 1) = lu.length + 1 + ru.length := by omega
        rw [← hk]; exact RedStar.single hs2
  · refine ⟨.app (.comp (l₁.length + us₁.length + (mid.length + 1 + r₂.length)))
      (l₁ ++ us₁ ++ (mid ++ b :: r₂)), ?_, ?_⟩
    · have hs1 := @FlatStep.arg F V ar G
        (.comp (l₁.length + us₁.length + (mid.length + 1 + r₂.length)))
        (l₁ ++ us₁ ++ mid) r₂ a b hab
      simp only [List.length_append, List.length_cons, List.append_assoc] at hs1 ⊢
      have hk : mid.length + (r₂.length + 1) = mid.length + 1 + r₂.length := by omega
      rw [hk]; exact RedStar.single hs1
    · have hs2 := @FlatStep.r3 F V ar G l₁ us₁ (mid ++ b :: r₂)
      simp only [List.length_append, List.length_cons, List.append_assoc] at hs2 ⊢
      have hk : mid.length + (r₂.length + 1) = mid.length + 1 + r₂.length := by omega
      rw [← hk]; exact RedStar.single hs2
  · refine ⟨.app (.comp ((l₂.length + 1 + mid.length) + us₁.length + r₁.length))
      ((l₂ ++ b :: mid) ++ us₁ ++ r₁), ?_, ?_⟩
    · have hs1 := @FlatStep.arg F V ar G
        (.comp ((l₂.length + 1 + mid.length) + us₁.length + r₁.length))
        l₂ (mid ++ us₁ ++ r₁) a b hab
      simp only [List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hs1 ⊢
      have hk : l₂.length + (mid.length + 1) = l₂.length + 1 + mid.length := by omega
      rw [hk]; exact RedStar.single hs1
    · have hs2 := @FlatStep.r3 F V ar G (l₂ ++ b :: mid) us₁ r₁
      simp only [List.length_append, List.length_cons, List.append_assoc, List.cons_append] at hs2 ⊢
      have hk : l₂.length + (mid.length + 1) = l₂.length + 1 + mid.length := by omega
      rw [← hk]; exact RedStar.single hs2

-- Helper closing the disjoint `FlatStep.r3` vs `FlatStep.r3` peak when `r3` #1 lies left of `r3` #2.
private theorem flatStep_r3_r3_left_join {F V : Type} {ar : F → Nat} {G : F → Prop}
    (l₁ us₁ mid us₂ r₂ : List (Term (FlatSym F) V)) :
    Joinable (FlatStep ar G)
      (.app (.comp (l₁.length + us₁.length + (mid ++ .app (.comp us₂.length) us₂ :: r₂).length))
        (l₁ ++ us₁ ++ (mid ++ .app (.comp us₂.length) us₂ :: r₂)))
      (.app (.comp ((l₁ ++ .app (.comp us₁.length) us₁ :: mid).length + us₂.length + r₂.length))
        ((l₁ ++ .app (.comp us₁.length) us₁ :: mid) ++ us₂ ++ r₂)) := by
  refine ⟨.app (.comp (l₁.length + us₁.length + mid.length + us₂.length + r₂.length))
    (l₁ ++ us₁ ++ mid ++ us₂ ++ r₂), ?_, ?_⟩
  · have hs1 := @FlatStep.r3 F V ar G (l₁ ++ us₁ ++ mid) us₂ r₂
    simp only [List.length_append, List.length_cons, List.append_assoc] at hs1 ⊢
    have hk1 : l₁.length + us₁.length + (mid.length + (r₂.length + 1)) =
        l₁.length + (us₁.length + mid.length) + r₂.length + 1 := by omega
    have hk2 : l₁.length + (us₁.length + mid.length) + us₂.length + r₂.length =
        l₁.length + us₁.length + mid.length + us₂.length + r₂.length := by omega
    rw [hk1, ← hk2]; exact RedStar.single hs1
  · have hs2 := @FlatStep.r3 F V ar G l₁ us₁ (mid ++ us₂ ++ r₂)
    simp only [List.length_append, List.length_cons, List.append_assoc] at hs2 ⊢
    have hk1 : l₁.length + (mid.length + 1) + us₂.length + r₂.length =
        l₁.length + (mid.length + (us₂.length + r₂.length)) + 1 := by omega
    have hk2 : l₁.length + us₁.length + (mid.length + (us₂.length + r₂.length)) =
        l₁.length + us₁.length + mid.length + us₂.length + r₂.length := by omega
    rw [hk1, ← hk2]; exact RedStar.single hs2

/-- Local confluence (`WCR`) of `FlatStep ar G` (§5, Definition 26). -/
theorem flatStep_wcr {F V : Type} (ar : F → Nat) (G : F → Prop) :
    WCR (FlatStep (V := V) ar G) := by
  intro s; induction s using Term.ind with
  | hvar x => intro _ _ h1 _; cases h1
  | happ f ts ih =>
    intro t₁ t₂ h1 h2
    cases h1 with
    | @r1 f₀ _ hgf hlen =>
      cases h2 with
      | r1 _ _ => exact Joinable.refl _
      | @arg _ l r a b hab =>
        exact ⟨.app (.comp (ar f₀)) (l ++ b :: r), RedStar.single (.arg hab),
          RedStar.single (.r1 hgf (by simpa using hlen))⟩
    | r2 =>
      generalize hsrc : Term.app (FlatSym.comp 1) [t₁] = src at h2
      cases h2 with
      | r1 => cases hsrc
      | r2 => injection hsrc with _ hargs; simp at hargs; subst hargs; exact Joinable.refl _
      | @r3 l us r =>
        injection hsrc with _ hargs
        cases l with | cons _ _ => simp at hargs | nil =>
          cases r with | cons _ _ => simp at hargs | nil => simp at hargs; subst hargs; simp; exact Joinable.refl _
      | @arg _ l r a b hab =>
        injection hsrc with hf_eq hargs; subst hf_eq
        cases l with | cons _ _ => simp at hargs | nil =>
          cases r with | cons _ _ => simp at hargs | nil =>
            simp at hargs; subst hargs; exact ⟨b, RedStar.single hab, RedStar.single .r2⟩
    | @r3 l₁ us₁ r₁ =>
      generalize hsrc : Term.app (FlatSym.comp (l₁.length + r₁.length + 1))
        (l₁ ++ .app (.comp us₁.length) us₁ :: r₁) = src at h2
      cases h2 with
      | r1 => cases hsrc
      | r2 =>
        injection hsrc with _ hargs
        cases l₁ with | cons _ _ => simp at hargs | nil =>
          cases r₁ with | cons _ _ => simp at hargs | nil => simp at hargs; subst hargs; simp; exact Joinable.refl _
      | @r3 l₂ us₂ r₂ =>
        injection hsrc with _ heq_args
        rcases list_split_eq_cases heq_args with ⟨rfl, hc, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
        · injection hc with _ hus; subst hus; exact Joinable.refl _
        · exact flatStep_r3_r3_left_join l₁ us₁ mid us₂ r₂
        · exact (flatStep_r3_r3_left_join l₂ us₂ mid us₁ r₁).symm
      | @arg _ l₂ r₂ a b hab =>
        injection hsrc with hf_eq heq_args; subst hf_eq
        exact flatStep_r3_arg_join heq_args hab
    | @arg _ l₁ r₁ a₁ b₁ hab₁ =>
      generalize hsrc : Term.app f (l₁ ++ a₁ :: r₁) = src at h2
      cases h2 with
      | @r1 f₀ _ hgf hlen =>
        injection hsrc with hf_eq hargs; subst hf_eq; rw [← hargs] at hlen ⊢
        exact ⟨.app (.comp (ar f₀)) (l₁ ++ b₁ :: r₁),
          RedStar.single (.r1 hgf (by simpa using hlen)), RedStar.single (.arg hab₁)⟩
      | r2 =>
        injection hsrc with hf_eq hargs; subst hf_eq
        cases l₁ with | cons _ _ => simp at hargs | nil =>
          cases r₁ with | cons _ _ => simp at hargs | nil =>
            simp at hargs; subst hargs; exact ⟨b₁, RedStar.single .r2, RedStar.single hab₁⟩
      | @r3 l₂ us₂ r₂ =>
        injection hsrc with hf_eq hargs; subst hf_eq
        exact (flatStep_r3_arg_join hargs.symm hab₁).symm
      | @arg _ l₂ r₂ a₂ b₂ hab₂ =>
        injection hsrc with hf_eq hargs; subst hf_eq
        rcases list_split_eq_cases hargs with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
        · rcases ih a₁ (by simp) b₁ b₂ hab₁ hab₂ with ⟨w, hw1, hw2⟩
          exact ⟨.app f (l₁ ++ w :: r₁),
            RedStar.flatStep_ctx (.app f l₁ .hole r₁) hw1,
            RedStar.flatStep_ctx (.app f l₁ .hole r₁) hw2⟩
        · refine ⟨.app f (l₁ ++ b₁ :: mid ++ b₂ :: r₂), ?_, ?_⟩
          · simpa [List.append_assoc] using
              RedStar.single (@FlatStep.arg F V ar G f (l₁ ++ b₁ :: mid) r₂ a₂ b₂ hab₂)
          · simpa [List.append_assoc] using
              RedStar.single (@FlatStep.arg F V ar G f l₁ (mid ++ b₂ :: r₂) a₁ b₁ hab₁)
        · refine ⟨.app f (l₂ ++ b₂ :: mid ++ b₁ :: r₁), ?_, ?_⟩
          · simpa [List.append_assoc] using
              RedStar.single (@FlatStep.arg F V ar G f l₂ (mid ++ b₁ :: r₁) a₂ b₂ hab₂)
          · simpa [List.append_assoc] using
              RedStar.single (@FlatStep.arg F V ar G f (l₂ ++ b₂ :: mid) r₁ a₁ b₁ hab₁)

/-- `FlatStep ar G` is convergent (Noetherian and confluent) via **Huet's Newman Lemma** (§5). -/
theorem flatStep_convergent {F V : Type} (ar : F → Nat) (G : F → Prop) :
    Convergent (FlatStep (V := V) ar G) :=
  ⟨flatStep_noetherian ar G, huet80_newman_lemma (flatStep_noetherian ar G) (flatStep_wcr ar G)⟩

/-- `Step (flattenTRS ar G)` is convergent via **Huet's Newman Lemma** (§5, Definition 26). -/
theorem flattenTRS_convergent {F : Type} (ar : F → Nat) (G : F → Prop) :
    Convergent (Step (flattenTRS ar G)) := by
  have hconv := flatStep_convergent (V := Nat) ar G
  refine ⟨Subrelation.wf (fun h => flatStep_iff_step_flattenTRS.mpr h) hconv.1, ?_⟩
  intro x y z hxy hxz
  rcases hconv.2 x y z (RedStar.mono (fun _ _ h => flatStep_iff_step_flattenTRS.mpr h) hxy)
    (RedStar.mono (fun _ _ h => flatStep_iff_step_flattenTRS.mpr h) hxz) with ⟨w, hyw, hzw⟩
  exact ⟨w, RedStar.mono (fun _ _ h => flatStep_iff_step_flattenTRS.mp h) hyw,
    RedStar.mono (fun _ _ h => flatStep_iff_step_flattenTRS.mp h) hzw⟩

/-- Unique normal form existence for `flattenTRS ar G` via `Huet80.convergent_normalForm_unique`. -/
theorem flattenTRS_normalForm_unique {F : Type} (ar : F → Nat) (G : F → Prop)
    (t : Term (FlatSym F) Nat) :
    ∃ nf, HasNormalForm (Step (flattenTRS ar G)) t nf ∧
      ∀ z, HasNormalForm (Step (flattenTRS ar G)) t z → z = nf :=
  convergent_normalForm_unique (flattenTRS_convergent ar G) t

/-- Root-rigidity predicate: `t` is either a variable or `f(ts)` with `f ∈ F \ G` (§6). -/
def IsRootRigid {F V : Type} (G : F → Prop) : Term (FlatSym F) V → Prop
  | .var _ => True
  | .app (.orig f) _ => ¬ G f
  | .app (.comp _) _ => False

/-- Unwrapping top-level compound arguments (`c_k(ts) ↦ ts`, root-rigid `u ↦ [u]`). -/
def unwrapComp {F V : Type} : Term (FlatSym F) V → List (Term (FlatSym F) V)
  | .app (.comp _) ts => ts
  | t => [t]

/-- Packing a list of root-rigid components back into a flattened term (`[u] ↦ u`, else `c_|ws|(ws)`). -/
def mkFlat {F V : Type} : List (Term (FlatSym F) V) → Term (FlatSym F) V
  | [u] => u
  | ws => .app (.comp ws.length) ws

/-- Computable canonical flattening normal form `t↓_G` (§5, Definition 26). -/
def flattenNorm {F V : Type} (G : F → Prop) [DecidablePred G] :
    Term (FlatSym F) V → Term (FlatSym F) V
  | .var x => .var x
  | .app (.orig f) ts =>
      if G f then mkFlat ((ts.map (flattenNorm G)).flatMap unwrapComp)
      else .app (.orig f) (ts.map (flattenNorm G))
  | .app (.comp _) ts => mkFlat ((ts.map (flattenNorm G)).flatMap unwrapComp)

/-- Simplification equation for `flattenNorm` on variables. -/
@[simp] theorem flattenNorm_var {F V : Type} (G : F → Prop) [DecidablePred G] (x : V) :
    flattenNorm G (.var x) = .var x := by simp [flattenNorm]

/-- Simplification equation for `flattenNorm` on `.orig f` with `¬ G f`. -/
theorem flattenNorm_orig_of_not_G {F V : Type} (G : F → Prop) [DecidablePred G] {f : F}
    (h : ¬ G f) (ts : List (Term (FlatSym F) V)) :
    flattenNorm G (.app (.orig f) ts) = .app (.orig f) (ts.map (flattenNorm G)) := by
  simp [flattenNorm, h]

/-- Simplification equation for `flattenNorm` on `.orig f` with `G f`. -/
theorem flattenNorm_orig_of_G {F V : Type} (G : F → Prop) [DecidablePred G] {f : F}
    (h : G f) (ts : List (Term (FlatSym F) V)) :
    flattenNorm G (.app (.orig f) ts) = mkFlat ((ts.map (flattenNorm G)).flatMap unwrapComp) := by
  simp [flattenNorm, h]

/-- Simplification equation for `flattenNorm` on `.comp k`. -/
@[simp] theorem flattenNorm_comp {F V : Type} (G : F → Prop) [DecidablePred G]
    (k : Nat) (ts : List (Term (FlatSym F) V)) :
    flattenNorm G (.app (.comp k) ts) = mkFlat ((ts.map (flattenNorm G)).flatMap unwrapComp) := by
  simp [flattenNorm]

/-- `unwrapComp (mkFlat ws) = ws` whenever every `w ∈ ws` is root-rigid. -/
theorem unwrapComp_mkFlat {F V : Type} {G : F → Prop} {ws : List (Term (FlatSym F) V)}
    (h : ∀ w ∈ ws, IsRootRigid G w) : unwrapComp (mkFlat ws) = ws := by
  cases ws with
  | nil => rfl
  | cons w rest =>
    cases rest with
    | nil =>
      have hw := h w (by simp)
      cases w with
      | var _ => rfl
      | app f _ => cases f with | orig _ => rfl | comp _ => exact False.elim hw
    | cons _ _ => rfl

/-- `mkFlat (unwrapComp u) = u` when `u` is not `c_1(w)` and matches `c_k` arity `k = ts.length`. -/
theorem mkFlat_unwrapComp_of_flat {F V : Type} {u : Term (FlatSym F) V}
    (h : ∀ k ts, u = .app (.comp k) ts → k = ts.length ∧ ts.length ≠ 1) :
    mkFlat (unwrapComp u) = u := by
  cases u with
  | var _ => rfl
  | app f ts =>
    cases f with
    | orig _ => rfl
    | comp k =>
      rcases h k ts rfl with ⟨rfl, hne1⟩
      cases ts with
      | nil => rfl
      | cons w rest =>
        cases rest with
        | nil => exact False.elim (hne1 rfl)
        | cons _ _ => rfl

/-- Structural invariants of `flattenNorm G t`: components are root-rigid, arity-matched, and
non-unary at top compound symbols. -/
theorem flattenNorm_invariants {F V : Type} (G : F → Prop) [DecidablePred G]
    (t : Term (FlatSym F) V) :
    (∀ w ∈ unwrapComp (flattenNorm G t), IsRootRigid G w) ∧
    (∀ k ts, flattenNorm G t = .app (.comp k) ts → k = ts.length ∧ ts.length ≠ 1) := by
  induction t using Term.ind with
  | hvar x =>
    simp only [flattenNorm_var]
    exact ⟨(fun w hw => by cases hw with | head => trivial | tail _ h => cases h),
      (fun _ _ h => by cases h)⟩
  | happ f ts ih =>
    have hmk : ∀ {ws : List (Term (FlatSym F) V)}, (∀ w ∈ ws, IsRootRigid G w) →
        (∀ w ∈ unwrapComp (mkFlat ws), IsRootRigid G w) ∧
        (∀ k us, mkFlat ws = .app (.comp k) us → k = us.length ∧ us.length ≠ 1) := by
      intro ws hws
      refine ⟨fun w hw => hws w (unwrapComp_mkFlat hws ▸ hw), fun k us heq => ?_⟩
      cases ws with
      | nil => cases heq; exact ⟨rfl, by simp⟩
      | cons w rest =>
        cases rest with
        | nil =>
          have hw := hws w (by simp); simp [mkFlat] at heq; subst heq; exact False.elim hw
        | cons _ _ => cases heq; exact ⟨rfl, by simp⟩
    have hws_rigid : ∀ w ∈ (ts.map (flattenNorm G)).flatMap unwrapComp, IsRootRigid G w := by
      intro w hw; rw [List.mem_flatMap] at hw; rcases hw with ⟨u, hu, hwu⟩
      rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩; exact (ih v hv).1 w hwu
    cases f with
    | orig f₀ =>
      by_cases hgf : G f₀
      · rw [flattenNorm_orig_of_G G hgf]; exact hmk hws_rigid
      · rw [flattenNorm_orig_of_not_G G hgf]
        exact ⟨(fun w hw => by cases hw with | head => exact hgf | tail _ h => cases h),
          (fun _ _ h => by cases h)⟩
    | comp k => rw [flattenNorm_comp]; exact hmk hws_rigid

/-- Every element in `(ts.map (flattenNorm G)).flatMap unwrapComp` is root-rigid. -/
theorem flatMap_unwrapComp_flattenNorm_rigid {F V : Type} (G : F → Prop) [DecidablePred G]
    (ts : List (Term (FlatSym F) V)) :
    ∀ w ∈ (ts.map (flattenNorm G)).flatMap unwrapComp, IsRootRigid G w := by
  intro w hw; rw [List.mem_flatMap] at hw; rcases hw with ⟨u, hu, hwu⟩
  rw [List.mem_map] at hu; rcases hu with ⟨v, _, rfl⟩
  exact (flattenNorm_invariants G v).1 w hwu

/-- `mkFlat (unwrapComp (flattenNorm G t)) = flattenNorm G t`. -/
theorem mkFlat_unwrapComp_flattenNorm {F V : Type} (G : F → Prop) [DecidablePred G]
    (t : Term (FlatSym F) V) : mkFlat (unwrapComp (flattenNorm G t)) = flattenNorm G t :=
  mkFlat_unwrapComp_of_flat (flattenNorm_invariants G t).2

/-- `flattenNorm G` preserves `varList` verbatim. -/
theorem flattenNorm_varList {F V : Type} (G : F → Prop) [DecidablePred G]
    (t : Term (FlatSym F) V) :
    (flattenNorm G t).varList = t.varList := by
  have hunwrap : ∀ u : Term (FlatSym F) V, (unwrapComp u).flatMap Term.varList = u.varList := by
    intro u; cases u with
    | var x => simp [unwrapComp]
    | app f ts => cases f <;> simp [unwrapComp]
  have hmk : ∀ ws : List (Term (FlatSym F) V), (mkFlat ws).varList = ws.flatMap Term.varList := by
    intro ws; cases ws with
    | nil => simp [mkFlat]
    | cons w rest => cases rest with | nil => simp [mkFlat] | cons _ _ => simp [mkFlat]
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    have hmap_eq : ts.flatMap (fun u => (flattenNorm G u).varList) = ts.flatMap Term.varList := by
      induction ts with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.flatMap_cons, ih u (by simp), ihu (fun v hv => ih v (by simp [hv]))]
    have hfm : ((ts.map (flattenNorm G)).flatMap unwrapComp).flatMap Term.varList =
        ts.flatMap Term.varList := by
      rw [List.flatMap_assoc, List.flatMap_map]
      have hpoint : (fun a => (unwrapComp (flattenNorm G a)).flatMap Term.varList) =
          (fun a => (flattenNorm G a).varList) := funext (fun a => hunwrap _)
      simpa [Function.comp_def, hpoint] using hmap_eq
    cases f with
    | orig f₀ =>
      by_cases hgf : G f₀
      · rw [flattenNorm_orig_of_G G hgf, hmk, hfm]; simp
      · rw [flattenNorm_orig_of_not_G G hgf]; simp only [Term.varList_app, List.flatMap_map]
        simpa [Function.comp_def] using hmap_eq
    | comp k => rw [flattenNorm_comp, hmk, hfm]; simp

/-- `flattenNorm G` preserves `Ground`. -/
theorem flattenNorm_ground {F V : Type} (G : F → Prop) [DecidablePred G] {t : Term (FlatSym F) V}
    (hg : t.Ground) : (flattenNorm G t).Ground := by
  unfold Term.Ground; rw [flattenNorm_varList]; exact hg

/-- `flattenNorm G` preserves `WellArity (flatArity ar)`. -/
theorem flattenNorm_wellArity {F V : Type} {ar : F → Nat} (G : F → Prop) [DecidablePred G]
    {t : Term (FlatSym F) V} (ht : t.WellArity (flatArity ar)) :
    (flattenNorm G t).WellArity (flatArity ar) := by
  have hmk : ∀ {ws : List (Term (FlatSym F) V)}, (∀ w ∈ ws, w.WellArity (flatArity ar)) →
      (mkFlat ws).WellArity (flatArity ar) := by
    intro ws hws; cases ws with
    | nil => exact .app rfl (fun _ h => by cases h)
    | cons w rest =>
      cases rest with
      | nil => exact hws w (by simp)
      | cons _ _ => exact .app rfl hws
  have hunwrap : ∀ {u : Term (FlatSym F) V}, u.WellArity (flatArity ar) →
      ∀ w ∈ unwrapComp u, w.WellArity (flatArity ar) := by
    intro u hu w hw; cases u with
    | var x => cases hw with | head => exact hu | tail _ h => cases h
    | app f ts =>
      cases f with
      | orig _ => cases hw with | head => exact hu | tail _ h => cases h
      | comp _ => cases hu with | app _ hts => exact hts w hw
  induction t using Term.ind with
  | hvar x => simp; exact .var x
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      have hws : ∀ w ∈ (ts.map (flattenNorm G)).flatMap unwrapComp,
          w.WellArity (flatArity ar) := by
        intro w hw; rw [List.mem_flatMap] at hw; rcases hw with ⟨u, hu, hwu⟩
        rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
        exact hunwrap (ih v hv (hts v hv)) w hwu
      cases f with
      | orig f₀ =>
        by_cases hgf : G f₀
        · rw [flattenNorm_orig_of_G G hgf]; exact hmk hws
        · rw [flattenNorm_orig_of_not_G G hgf]
          refine .app (by simpa [flatArity] using hlen) (fun u hu => ?_)
          rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩; exact ih v hv (hts v hv)
      | comp _ => rw [flattenNorm_comp]; exact hmk hws

/-- `flattenNorm G t` is the unique `FlatStep ar G`-normal form of every well-arity term `t`. -/
theorem flattenNorm_hasNormalForm {F V : Type} {ar : F → Nat} (G : F → Prop) [DecidablePred G]
    {t : Term (FlatSym F) V} (ht : t.WellArity (flatArity ar)) :
    HasNormalForm (FlatStep ar G) t (flattenNorm G t) := by
  have hnf_mk : ∀ {ws : List (Term (FlatSym F) V)},
      (∀ w ∈ ws, IsRootRigid G w ∧ IsNormalForm (FlatStep ar G) w) →
      IsNormalForm (FlatStep ar G) (mkFlat ws) := by
    intro ws hws y hstep
    cases ws with
    | nil =>
      simp only [mkFlat, List.length_nil] at hstep
      generalize hsrc : Term.app (FlatSym.comp 0) ([] : List (Term (FlatSym F) V)) = src at hstep
      cases hstep with
      | r1 => cases hsrc
      | r2 => cases hsrc
      | r3 => cases hsrc
      | @arg _ l _ _ _ _ => injection hsrc with _ h; cases l <;> cases h
    | cons w rest =>
      cases rest with
      | nil => exact (hws w (by simp)).2 y hstep
      | cons w₂ rest' =>
        simp only [mkFlat] at hstep
        generalize hsrc : Term.app (FlatSym.comp (w :: w₂ :: rest').length) (w :: w₂ :: rest') = src at hstep
        cases hstep with
        | r1 => cases hsrc
        | r2 => cases hsrc
        | @r3 l us r =>
          injection hsrc with _ heq
          have hmem : Term.app (.comp us.length) us ∈ w :: w₂ :: rest' := by rw [heq]; simp
          exact (hws _ hmem).1
        | @arg _ l r a b hsub =>
          injection hsrc with _ heq
          have hmem : a ∈ w :: w₂ :: rest' := by rw [heq]; simp
          exact (hws a hmem).2 b hsub
  have hred_args : ∀ (f : FlatSym F) (ts : List (Term (FlatSym F) V)),
      (∀ u ∈ ts, RedStar (FlatStep ar G) u (flattenNorm G u)) →
      RedStar (FlatStep ar G) (.app f ts) (.app f (ts.map (flattenNorm G))) := by
    intro f ts hts
    suffices ∀ (l rest : List (Term (FlatSym F) V)),
        (∀ u ∈ rest, RedStar (FlatStep ar G) u (flattenNorm G u)) →
        RedStar (FlatStep ar G) (.app f (l ++ rest)) (.app f (l ++ rest.map (flattenNorm G))) by
      simpa using this [] ts hts
    intro l rest hr; induction rest generalizing l with
    | nil => exact RedStar.refl _
    | cons u us ihu =>
      have h1 := RedStar.flatStep_ctx (.app f l .hole us) (hr u (by simp))
      simp only [Ctx.fill] at h1
      have h2 := ihu (l ++ [flattenNorm G u]) (fun v hv => hr v (by simp [hv]))
      simp only [List.append_assoc, List.singleton_append] at h2
      exact RedStar.trans h1 h2
  have hred_comp : ∀ (l rest : List (Term (FlatSym F) V)),
      (∀ u ∈ rest, ∀ k us, u = .app (.comp k) us → k = us.length) →
      RedStar (FlatStep ar G)
        (.app (.comp (l.length + rest.length)) (l ++ rest))
        (.app (.comp (l.length + (rest.flatMap unwrapComp).length))
          (l ++ rest.flatMap unwrapComp)) := by
    intro l rest hrest; induction rest generalizing l with
    | nil => exact RedStar.refl _
    | cons u us ihu =>
      have hus : ∀ v ∈ us, ∀ k vs, v = .app (.comp k) vs → k = vs.length :=
        fun v hv => hrest v (by simp [hv])
      have hrigid : ∀ (u' : Term (FlatSym F) V), unwrapComp u' = [u'] →
          RedStar (FlatStep ar G)
            (.app (.comp (l.length + (u' :: us).length)) (l ++ u' :: us))
            (.app (.comp (l.length + ((u' :: us).flatMap unwrapComp).length))
              (l ++ (u' :: us).flatMap unwrapComp)) := by
        intro u' hu'
        have h1 := ihu (l ++ [u']) hus
        simp only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append] at h1
        simp only [List.length_cons, List.flatMap_cons, hu', List.singleton_append]
        have hk1 : l.length + (us.length + 1) = l.length + 1 + us.length := by omega
        have hk2 : l.length + ((us.flatMap unwrapComp).length + 1) =
            l.length + 1 + (us.flatMap unwrapComp).length := by omega
        rw [hk1, hk2]; exact h1
      cases hu : u with
      | var x => exact hrigid (.var x) rfl
      | app g vs =>
        cases g with
        | orig f₀ => exact hrigid (.app (.orig f₀) vs) rfl
        | comp k =>
          have hk : k = vs.length := hrest u (by simp) k vs hu; subst hk
          have hstep : FlatStep ar G
              (.app (.comp (l.length + (us.length + 1))) (l ++ .app (.comp vs.length) vs :: us))
              (.app (.comp (l.length + vs.length + us.length)) (l ++ vs ++ us)) := by
            have heq : l.length + (us.length + 1) = l.length + us.length + 1 := by omega
            rw [heq]; exact .r3
          have hnext := ihu (l ++ vs) hus
          simp only [List.length_append, List.append_assoc, List.length_cons, List.flatMap_cons,
            unwrapComp] at hstep hnext ⊢
          have heq2 : l.length + (vs.length + (us.flatMap unwrapComp).length) =
              l.length + vs.length + (us.flatMap unwrapComp).length := by omega
          rw [heq2]; exact RedStar.head hstep hnext
  have hred_mk : ∀ (ws : List (Term (FlatSym F) V)),
      RedStar (FlatStep ar G) (.app (.comp ws.length) ws) (mkFlat ws) := by
    intro ws; cases ws with
    | nil => exact RedStar.refl _
    | cons w rest =>
      cases rest with | nil => exact RedStar.single .r2 | cons _ _ => exact RedStar.refl _
  induction t using Term.ind with
  | hvar x => simp only [flattenNorm_var]; exact ⟨RedStar.refl _, fun _ h => by cases h⟩
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      have hih : ∀ u ∈ ts, HasNormalForm (FlatStep ar G) u (flattenNorm G u) :=
        fun u hu => ih u hu (hts u hu)
      have hws_nf : ∀ w ∈ (ts.map (flattenNorm G)).flatMap unwrapComp,
          IsRootRigid G w ∧ IsNormalForm (FlatStep ar G) w := by
        intro w hw; rw [List.mem_flatMap] at hw; rcases hw with ⟨u, hu, hwu⟩
        rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
        refine ⟨(flattenNorm_invariants G v).1 w hwu, fun y hy => ?_⟩
        cases hfn : flattenNorm G v with
        | var _ =>
          rw [hfn] at hwu
          cases hwu with | head => exact (hih v hv).2 y (hfn ▸ hy) | tail _ h => cases h
        | app g vs =>
          cases g with
          | orig _ =>
            rw [hfn] at hwu
            cases hwu with | head => exact (hih v hv).2 y (hfn ▸ hy) | tail _ h => cases h
          | comp k =>
            rw [hfn] at hwu; simp only [unwrapComp] at hwu
            rcases List.append_of_mem hwu with ⟨l', r', heq⟩
            exact (hih v hv).2 (.app (.comp k) (l' ++ y :: r')) (by rw [hfn, heq]; exact .arg hy)
      have hcomp_inv : ∀ u ∈ ts.map (flattenNorm G),
          ∀ k vs, u = .app (.comp k) vs → k = vs.length := by
        intro u hu k vs heq; rw [List.mem_map] at hu; rcases hu with ⟨v, _, rfl⟩
        exact ((flattenNorm_invariants G v).2 k vs heq).1
      cases f with
      | orig f₀ =>
        simp only [flatArity] at hlen
        by_cases hgf : G f₀
        · rw [flattenNorm_orig_of_G G hgf]
          have h1 : FlatStep ar G (.app (.orig f₀) ts) (.app (.comp ts.length) ts) := by
            have := @FlatStep.r1 F V ar G f₀ ts hgf hlen; simpa [hlen] using this
          have h2 := hred_args (.comp ts.length) ts (fun u hu => (hih u hu).1)
          have h3 := hred_comp [] (ts.map (flattenNorm G)) hcomp_inv
          simp only [List.length_nil, List.nil_append, Nat.zero_add, List.length_map] at h3
          exact ⟨RedStar.head h1 (RedStar.trans h2 (RedStar.trans h3 (hred_mk _))), hnf_mk hws_nf⟩
        · rw [flattenNorm_orig_of_not_G G hgf]
          refine ⟨hred_args (.orig f₀) ts (fun u hu => (hih u hu).1), fun y hstep => ?_⟩
          generalize hsrc : Term.app (.orig f₀) (ts.map (flattenNorm G)) = src at hstep
          cases hstep with
          | r1 hgf' _ => cases hsrc; exact hgf hgf'
          | r2 => cases hsrc
          | r3 => cases hsrc
          | @arg _ l' r' a' b' hsub =>
            injection hsrc with _ heq
            have ha' : a' ∈ ts.map (flattenNorm G) := by rw [heq]; simp
            rw [List.mem_map] at ha'; rcases ha' with ⟨v, hv, rfl⟩
            exact (hih v hv).2 b' hsub
      | comp k =>
        rw [flattenNorm_comp]
        have hk : ts.length = k := hlen; subst hk
        have h2 := hred_args (.comp ts.length) ts (fun u hu => (hih u hu).1)
        have h3 := hred_comp [] (ts.map (flattenNorm G)) hcomp_inv
        simp only [List.length_nil, List.nil_append, Nat.zero_add, List.length_map] at h3
        exact ⟨RedStar.trans h2 (RedStar.trans h3 (hred_mk _)), hnf_mk hws_nf⟩

-- Unwrapping `flattenNorm G ((flattenNorm G t).subst σ)` expands over `unwrapComp (flattenNorm G t)`.
private theorem unwrapComp_flattenNorm_subst_of_flat {F V : Type} (G : F → Prop) [DecidablePred G]
    (σ : Subst (FlatSym F) V) (t : Term (FlatSym F) V) :
    unwrapComp (flattenNorm G ((flattenNorm G t).subst σ)) =
      (unwrapComp (flattenNorm G t)).flatMap (fun w => unwrapComp (flattenNorm G (w.subst σ))) := by
  have hinv := flattenNorm_invariants G t
  cases hft : flattenNorm G t with
  | var x => simp [unwrapComp]
  | app g vs =>
    cases g with
    | orig g₀ =>
      have hng : ¬ G g₀ := hinv.1 (.app (.orig g₀) vs) (by rw [hft]; simp [unwrapComp])
      simp [unwrapComp, flattenNorm_orig_of_not_G G hng]
    | comp k =>
      rw [Term.subst_app, flattenNorm_comp,
          unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _), List.flatMap_map,
          List.flatMap_map]
      rfl

/-- Substitution distribution under `unwrapComp ∘ flattenNorm`:
`unwrapComp ((tσ)↓) = (unwrapComp (t↓)).flatMap (fun w => unwrapComp ((wσ)↓))`. -/
theorem unwrapComp_flattenNorm_subst {F V : Type} (G : F → Prop) [DecidablePred G]
    (σ : Subst (FlatSym F) V) (t : Term (FlatSym F) V) :
    unwrapComp (flattenNorm G (t.subst σ)) =
      (unwrapComp (flattenNorm G t)).flatMap (fun w => unwrapComp (flattenNorm G (w.subst σ))) := by
  induction t using Term.ind with
  | hvar x => simp [unwrapComp]
  | happ f ts ih =>
    have hfm : ((ts.map (fun u => flattenNorm G (u.subst σ))).flatMap unwrapComp) =
        ((ts.map (flattenNorm G)).flatMap unwrapComp).flatMap
          (fun w => unwrapComp (flattenNorm G (w.subst σ))) := by
      rw [List.flatMap_assoc, List.flatMap_map, List.flatMap_map]
      induction ts with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.flatMap_cons, ih u (by simp), ihu (fun v hv => ih v (by simp [hv]))]
    cases f with
    | orig f₀ =>
      by_cases hgf : G f₀
      · simp only [Term.subst_app, flattenNorm_orig_of_G G hgf]
        rw [unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _),
            unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _), List.map_map]
        simpa [Function.comp_def] using hfm
      · simp only [Term.subst_app, flattenNorm_orig_of_not_G G hgf, unwrapComp,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
        congr 1; congr 1
        refine List.map_congr_left (fun u hu => ?_)
        dsimp only [Function.comp_apply]
        rw [← mkFlat_unwrapComp_flattenNorm G (u.subst σ), ih u hu,
            ← mkFlat_unwrapComp_flattenNorm G ((flattenNorm G u).subst σ),
            unwrapComp_flattenNorm_subst_of_flat G σ u]
    | comp k =>
      simp only [Term.subst_app, flattenNorm_comp]
      rw [unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _),
          unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _), List.map_map]
      simpa [Function.comp_def] using hfm

/-- Left substitution flattening identity: `(tσ)↓ = ((t↓)σ)↓`. -/
theorem flattenNorm_subst_left {F V : Type} (G : F → Prop) [DecidablePred G]
    (σ : Subst (FlatSym F) V) (t : Term (FlatSym F) V) :
    flattenNorm G (t.subst σ) = flattenNorm G ((flattenNorm G t).subst σ) := by
  rw [← mkFlat_unwrapComp_flattenNorm G (t.subst σ),
      ← mkFlat_unwrapComp_flattenNorm G ((flattenNorm G t).subst σ),
      unwrapComp_flattenNorm_subst G σ t,
      unwrapComp_flattenNorm_subst_of_flat G σ t]

/-- Idempotence of `flattenNorm`: `t↓↓ = t↓`. -/
theorem flattenNorm_idemp {F V : Type} (G : F → Prop) [DecidablePred G] (t : Term (FlatSym F) V) :
    flattenNorm G (flattenNorm G t) = flattenNorm G t := by
  simpa [Term.subst_id] using (flattenNorm_subst_left G Term.var t).symm

/-- Predicate that every function symbol in `t` lies in `G ∪ F_c`. -/
def OnlyG {F V : Type} (G : F → Prop) (t : Term (FlatSym F) V) : Prop :=
  ∀ f, t.HasFun f → FlatG G f

/-- For `t ∈ T(G ∪ F_c, V)`, `unwrapComp (t↓) = t.varList.map Term.var`. -/
theorem unwrapComp_flattenNorm_of_onlyG {F V : Type} (G : F → Prop) [DecidablePred G]
    {t : Term (FlatSym F) V} (h : OnlyG G t) :
    unwrapComp (flattenNorm G t) = t.varList.map Term.var := by
  induction t using Term.ind with
  | hvar x => simp [unwrapComp]
  | happ f ts ih =>
    have hts : ∀ u ∈ ts, OnlyG G u := fun u hu g hg => h g (.arg hu hg)
    have hfm : (ts.map (flattenNorm G)).flatMap unwrapComp = (ts.flatMap Term.varList).map Term.var := by
      rw [List.flatMap_map, List.map_flatMap]
      clear h
      induction ts with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.flatMap_cons, ih u (by simp) (hts u (by simp)),
          ihu (fun v hv => ih v (by simp [hv])) (fun v hv => hts v (by simp [hv]))]
    cases f with
    | orig f₀ =>
      have hgf : G f₀ := h (.orig f₀) (.root ts)
      rw [flattenNorm_orig_of_G G hgf, unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _), hfm]
      simp
    | comp k =>
      rw [flattenNorm_comp, unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _), hfm]
      simp

/-- For `t ∈ T(G ∪ F_c, V)`, `(tσ)↓ = mkFlat (t.varList.flatMap (fun x => unwrapComp ((σ x)↓)))`. -/
theorem flattenNorm_subst_of_onlyG {F V : Type} (G : F → Prop) [DecidablePred G]
    (σ : Subst (FlatSym F) V) {t : Term (FlatSym F) V} (h : OnlyG G t) :
    flattenNorm G (t.subst σ) =
      mkFlat (t.varList.flatMap (fun x => unwrapComp (flattenNorm G (σ x)))) := by
  rw [← mkFlat_unwrapComp_flattenNorm G (t.subst σ), unwrapComp_flattenNorm_subst G σ t,
      unwrapComp_flattenNorm_of_onlyG G h, List.flatMap_map]
  simp

/-! ## Section 2: Flattened MPOs for `R`-Steps (§6 & Appendix B) -/

/-- **Lemma 53 (Saito–Hirokawa 2024, Appendix B):** If `root(t) ∈ F \ G`, `s →_{F(G)} s'`, and
`s ▷= t`, then `∃ t'`, `root(t') ∈ F \ G`, `t →^=_{F(G)} t'`, and `s' ▷= t'`. -/
theorem lemma53_flatStep_rigid_subterm {F V : Type} {ar : F → Nat} {G : F → Prop}
    {f : F} (hng : ¬ G f) {s s' : Term (FlatSym F) V} {ts : List (Term (FlatSym F) V)}
    (hstep : FlatStep ar G s s') (hsub : Subterm s (.app (.orig f) ts)) :
    ∃ ts', RedRefl (FlatStep ar G) (.app (.orig f) ts) (.app (.orig f) ts') ∧
      Subterm s' (.app (.orig f) ts') := by
  induction hstep generalizing ts with
  | @r1 g us hgg _ =>
    rcases subterm_iff_eq_or_strict.mp hsub with heq | hst
    · cases heq; exact False.elim (hng hgg)
    · rcases strictSubterm_app_iff.mp hst with ⟨u, hu, hut⟩
      exact ⟨ts, Or.inl rfl, (strictSubterm_app_iff.mpr ⟨u, hu, hut⟩).toSubterm⟩
  | @r2 u =>
    rcases subterm_iff_eq_or_strict.mp hsub with heq | hst
    · cases heq
    · rcases strictSubterm_app_iff.mp hst with ⟨v, hv, hvt⟩
      cases hv with | head => exact ⟨ts, Or.inl rfl, hvt⟩ | tail _ h => cases h
  | @r3 l us r =>
    rcases subterm_iff_eq_or_strict.mp hsub with heq | hst
    · cases heq
    · rcases strictSubterm_app_iff.mp hst with ⟨v, hv, hvt⟩
      rw [List.mem_append, List.mem_cons] at hv
      rcases hv with hvl | rfl | hvr
      · exact ⟨ts, Or.inl rfl, (strictSubterm_app_iff.mpr ⟨v, by simp [hvl], hvt⟩).toSubterm⟩
      · rcases subterm_iff_eq_or_strict.mp hvt with heq | hst2
        · cases heq
        · rcases strictSubterm_app_iff.mp hst2 with ⟨w, hw, hwt⟩
          exact ⟨ts, Or.inl rfl, (strictSubterm_app_iff.mpr ⟨w, by simp [hw], hwt⟩).toSubterm⟩
      · exact ⟨ts, Or.inl rfl, (strictSubterm_app_iff.mpr ⟨v, by simp [hvr], hvt⟩).toSubterm⟩
  | @arg g l r a b hab ih =>
    rcases subterm_iff_eq_or_strict.mp hsub with heq | hst
    · cases heq; exact ⟨l ++ b :: r, Or.inr (.arg hab), Subterm.refl _⟩
    · rcases strictSubterm_app_iff.mp hst with ⟨v, hv, hvt⟩
      rw [List.mem_append, List.mem_cons] at hv
      rcases hv with hvl | rfl | hvr
      · exact ⟨ts, Or.inl rfl, (strictSubterm_app_iff.mpr ⟨v, by simp [hvl], hvt⟩).toSubterm⟩
      · rcases ih hvt with ⟨ts', hred, hsub'⟩
        exact ⟨ts', hred, (strictSubterm_app_iff.mpr ⟨b, by simp, hsub'⟩).toSubterm⟩
      · exact ⟨ts, Or.inl rfl, (strictSubterm_app_iff.mpr ⟨v, by simp [hvr], hvt⟩).toSubterm⟩

-- Every element of `unwrapComp u` is a subterm of `u`.
private theorem subterm_of_mem_unwrapComp {F V : Type} {u w : Term (FlatSym F) V}
    (hw : w ∈ unwrapComp u) : Subterm u w := by
  cases u with
  | var _ => cases hw with | head => exact Subterm.refl _ | tail _ h => cases h
  | app g vs =>
    cases g with
    | orig _ => cases hw with | head => exact Subterm.refl _ | tail _ h => cases h
    | comp _ => exact (strictSubterm_app_iff.mpr ⟨w, hw, Subterm.refl w⟩).toSubterm

/-- **Lemma 54 (Saito–Hirokawa 2024, Appendix B):** If `s ▷= t` and `root(t) ∈ F \ G`, then
`s↓ ▷= t↓`. -/
theorem lemma54_flatten_rigid_subterm {F V : Type} (G : F → Prop) [DecidablePred G]
    {f : F} (hng : ¬ G f) {s : Term (FlatSym F) V} {ts : List (Term (FlatSym F) V)}
    (hsub : Subterm s (.app (.orig f) ts)) :
    Subterm (flattenNorm G s) (flattenNorm G (.app (.orig f) ts)) := by
  have hmem_unwrap : ∀ {u : Term (FlatSym F) V}, Subterm u (.app (.orig f) ts) →
      ∃ w ∈ unwrapComp (flattenNorm G u), Subterm w (flattenNorm G (.app (.orig f) ts)) := by
    intro u hu; induction u using Term.ind with
    | hvar x =>
      rcases subterm_iff_eq_or_strict.mp hu with heq | hst
      · cases heq
      · exact False.elim (not_strictSubterm_var x _ hst)
    | happ g us ih =>
      rcases subterm_iff_eq_or_strict.mp hu with heq | hst
      · cases heq
        exact ⟨flattenNorm G (.app (.orig f) ts),
          by rw [flattenNorm_orig_of_not_G G hng]; simp [unwrapComp], Subterm.refl _⟩
      · rcases strictSubterm_app_iff.mp hst with ⟨v, hv, hvt⟩
        rcases ih v hv hvt with ⟨w, hw, hwt⟩
        cases g with
        | orig g₀ =>
          by_cases hgg : G g₀
          · refine ⟨w, ?_, hwt⟩
            rw [flattenNorm_orig_of_G G hgg,
                unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _)]
            exact List.mem_flatMap.mpr ⟨flattenNorm G v, List.mem_map_of_mem hv, hw⟩
          · refine ⟨flattenNorm G (.app (.orig g₀) us),
              by rw [flattenNorm_orig_of_not_G G hgg]; simp [unwrapComp], ?_⟩
            rw [flattenNorm_orig_of_not_G G hgg]
            exact (strictSubterm_app_iff.mpr ⟨flattenNorm G v, List.mem_map_of_mem hv,
              Subterm.trans (subterm_of_mem_unwrapComp hw) hwt⟩).toSubterm
        | comp k =>
          refine ⟨w, ?_, hwt⟩
          rw [flattenNorm_comp, unwrapComp_mkFlat (flatMap_unwrapComp_flattenNorm_rigid G _)]
          exact List.mem_flatMap.mpr ⟨flattenNorm G v, List.mem_map_of_mem hv, hw⟩
  rcases hmem_unwrap hsub with ⟨w, hw, hwt⟩
  exact Subterm.trans (subterm_of_mem_unwrapComp hw) hwt

/-- **Lemma 34 (Saito–Hirokawa 2024, §6):** `t ≿_mpo t↓` holds for all terms `t`. -/
theorem lemma34_mpoGe_flatten {F V : Type} (P : OrderPair F) (G : F → Prop) [DecidablePred G]
    (t : Term (FlatSym F) V) : mpoGe (extPrec P) t (flattenNorm G t) := by
  have hmul_unwrap : ∀ u : Term (FlatSym F) V, mpoGe (extPrec P) u (flattenNorm G u) →
      MulWeak (mpoGe (extPrec P)) (mpoGt (extPrec P)) [u] (unwrapComp (flattenNorm G u)) := by
    intro u hu
    cases hfu : flattenNorm G u with
    | var _ => rw [hfu] at hu; exact mulWeak_singleton hu
    | app g vs =>
      cases g with
      | orig _ => rw [hfu] at hu; exact mulWeak_singleton hu
      | comp k =>
        rw [hfu] at hu
        exact (mulStrict_singleton_list (fun v hv => by
          simpa using mpo_trans_bool (extPrec P) hu (Mpo.subterm hv (mpo_refl (extPrec P) v)))).toWeak
  induction t using Term.ind with
  | hvar x => simp only [flattenNorm_var]; exact mpo_refl (extPrec P) _
  | happ f ts ih =>
    have hmul_all : MulWeak (mpoGe (extPrec P)) (mpoGt (extPrec P)) ts
        ((ts.map (flattenNorm G)).flatMap unwrapComp) := by
      induction ts with
      | nil => exact mulWeak_refl (fun _ h => by cases h)
      | cons u us ihu =>
        simpa using (hmul_unwrap u (ih u (by simp))).append (ihu (fun v hv => ih v (by simp [hv])))
    have hmk_le : ∀ {g : FlatSym F}, (∀ k, (extPrec P).ge g (.comp k)) →
        mpoGe (extPrec P) (.app g ts) (mkFlat ((ts.map (flattenNorm G)).flatMap unwrapComp)) := by
      intro g hge
      cases hws : (ts.map (flattenNorm G)).flatMap unwrapComp with
      | nil => exact Mpo.of_mulRel (hge 0) (hws ▸ hmul_all)
      | cons w rest =>
        cases rest with
        | nil =>
          have hw_m : w ∈ (ts.map (flattenNorm G)).flatMap unwrapComp := by rw [hws]; simp
          rw [List.mem_flatMap] at hw_m; rcases hw_m with ⟨u', hu', hwu⟩
          rw [List.mem_map] at hu'; rcases hu' with ⟨u, hu, rfl⟩
          exact .subterm hu
            (mpo_trans_bool (extPrec P) (ih u hu) (mpo_of_subterm _ (subterm_of_mem_unwrapComp hwu)))
        | cons w₂ rest' => exact Mpo.of_mulRel (hge _) (hws ▸ hmul_all)
    cases f with
    | orig f₀ =>
      by_cases hgf : G f₀
      · rw [flattenNorm_orig_of_G G hgf]; exact hmk_le (fun _ => trivial)
      · rw [flattenNorm_orig_of_not_G G hgf]
        refine Mpo.of_mulRel (P.ge_refl f₀) ?_
        clear hmul_all hmk_le
        induction ts with
        | nil => exact mulWeak_refl (fun _ h => by cases h)
        | cons u us ihu =>
          simpa using
            (mulWeak_singleton (ih u (by simp))).append (ihu (fun v hv => ih v (by simp [hv])))
    | comp k => rw [flattenNorm_comp]; exact hmk_le (fun _ => trivial)

/-- **Lemma 32 (Saito–Hirokawa 2024, §6):** Closure of `≻_G` under substitutions. -/
theorem lemma32_precGt_subst {F V : Type} (P : OrderPair F) (G : F → Prop)
    (σ : Subst F V) {s t : Term F V} (h : precGt P G s t) :
    precGt P G (s.subst σ) (t.subst σ) := by
  induction t using Term.ind with
  | hvar x =>
    cases h with
    | subterm hnf hsub =>
      simp only [Term.subst_app]; exact .subterm hnf (by simpa [Term.subst_app] using hsub.subst σ)
  | happ g ts ih =>
    cases h with
    | subterm hnf hsub =>
      simp only [Term.subst_app]; exact .subterm hnf (by simpa [Term.subst_app] using hsub.subst σ)
    | prec hnf hfg hts =>
      simp only [Term.subst_app]
      refine .prec hnf hfg (fun u hu => ?_)
      rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
      simpa only [Term.subst_app] using ih v hv (hts v hv)

/-- **Lemma 33 (Saito–Hirokawa 2024, §6 & Appendix B; repaired for `g ∈ G` with `g ≻ f`):**
If `s ≻_G t` over `F ∪ F_c`, then `s↓ ≻_mpo t↓`. When `t = g(t₁,...,tₙ)` with `g ∈ G ∪ F_c`,
the repair applies `mpo.precGt` to the compound symbol `c_n ∈ F_c` (since `f ≻' c_n` holds
unconditionally) and composes with Lemma 34. -/
theorem lemma33_precGt_flatten {F V : Type} (P : OrderPair F) (G : F → Prop) [DecidablePred G]
    {s t : Term (FlatSym F) V} (h : precGt (extPrec P) (FlatG G) s t) :
    mpoGt (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
  induction t using Term.ind with
  | hvar x =>
    cases h with
    | @subterm f ss _ hnf hsub =>
      cases f with
      | comp _ => exact False.elim (hnf trivial)
      | orig f₀ =>
        rw [flattenNorm_orig_of_not_G G hnf, flattenNorm_var]
        have hx : (Term.app (.orig f₀) ss).hasVar x := by
          rcases hsub with ⟨c, hne, heq⟩; clear hne; rw [heq]; clear heq
          induction c with
          | hole => simp [Ctx.fill, Term.hasVar]
          | app _ _ _ _ ihc =>
            simp only [Ctx.fill, Term.hasVar, Term.varList_app, List.flatMap_append,
              List.flatMap_cons, List.mem_append]; exact Or.inr (Or.inl ihc)
        have hx' : (Term.app (.orig f₀) (ss.map (flattenNorm G))).hasVar x := by
          rw [← flattenNorm_orig_of_not_G G hnf]; unfold Term.hasVar; rw [flattenNorm_varList]
          exact hx
        exact mpo_of_strictSubterm (extPrec P) (strictSubterm_var_of_hasVar hx')
  | happ g ts ih =>
    have hmap_idemp : ts.map (flattenNorm G ∘ flattenNorm G) = ts.map (flattenNorm G) :=
      List.map_congr_left (fun v _ => flattenNorm_idemp G v)
    cases h with
    | @subterm f ss _ hnf hsub =>
      cases f with
      | comp _ => exact False.elim (hnf trivial)
      | orig f₀ =>
        have hfl_s : flattenNorm G (.app (.orig f₀) ss) = .app (.orig f₀) (ss.map (flattenNorm G)) :=
          flattenNorm_orig_of_not_G G hnf ss
        by_cases hgg : FlatG G g
        · have hargs : ∀ u ∈ ts.map (flattenNorm G),
              mpoGt (extPrec P) (flattenNorm G (.app (.orig f₀) ss)) u := by
            intro u hu; rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
            have hsub_v : StrictSubterm (.app (.orig f₀) ss) v := by
              rcases strictSubterm_app_iff.mp hsub with ⟨s', hs', hs't⟩
              exact strictSubterm_app_iff.mpr ⟨s', hs',
                Subterm.trans hs't (strictSubterm_app_iff.mpr ⟨v, hv, Subterm.refl v⟩).toSubterm⟩
            exact ih v hv (.subterm hnf hsub_v)
          have hgt_cn : mpoGt (extPrec P) (flattenNorm G (.app (.orig f₀) ss))
              (.app (.comp ts.length) (ts.map (flattenNorm G))) := by
            rw [hfl_s]; exact .precGt trivial (fun u hu => hfl_s ▸ hargs u hu)
          have hfl_eq : flattenNorm G (.app (.comp ts.length) (ts.map (flattenNorm G))) =
              flattenNorm G (.app g ts) := by
            rw [flattenNorm_comp, List.map_map, hmap_idemp]
            cases g with
            | orig g₀ => rw [flattenNorm_orig_of_G G hgg]
            | comp _ => rw [flattenNorm_comp]
          have hle := lemma34_mpoGe_flatten P G (.app (.comp ts.length) (ts.map (flattenNorm G)))
          rw [hfl_eq] at hle
          simpa using mpo_trans_bool (extPrec P) hgt_cn hle
        · cases g with
          | comp _ => exact False.elim (hgg trivial)
          | orig g₀ =>
            rcases strictSubterm_app_iff.mp hsub with ⟨s', hs', hs't⟩
            have hsub_fl := lemma54_flatten_rigid_subterm G hgg hs't
            rw [hfl_s]
            exact mpo_of_strictSubterm (extPrec P)
              (strictSubterm_app_iff.mpr ⟨flattenNorm G s', List.mem_map_of_mem hs', hsub_fl⟩)
    | @prec f _ ss _ hnf hfg hts =>
      cases f with
      | comp _ => exact False.elim (hnf trivial)
      | orig f₀ =>
        have hfl_s := flattenNorm_orig_of_not_G G hnf ss
        have hgt_g : mpoGt (extPrec P) (flattenNorm G (.app (.orig f₀) ss))
            (.app g (ts.map (flattenNorm G))) := by
          rw [hfl_s]
          refine .precGt hfg (fun u hu => ?_)
          rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
          exact hfl_s ▸ ih v hv (hts v hv)
        have hfl_eq : flattenNorm G (.app g (ts.map (flattenNorm G))) = flattenNorm G (.app g ts) := by
          cases g with
          | orig g₀ =>
            by_cases hgg : G g₀
            · simp [flattenNorm_orig_of_G G hgg, List.map_map, hmap_idemp]
            · simp [flattenNorm_orig_of_not_G G hgg, List.map_map, hmap_idemp]
          | comp _ => simp [flattenNorm_comp, List.map_map, hmap_idemp]
        have hle := lemma34_mpoGe_flatten P G (.app g (ts.map (flattenNorm G)))
        rw [hfl_eq] at hle
        simpa using mpo_trans_bool (extPrec P) hgt_g hle

/-- Unwrapping `Mpo (extPrec P)` between flattened terms into `MulRel` on `unwrapComp` lists. -/
theorem unwrapComp_mulRel_of_mpo {F V : Type} (P : OrderPair F) (G : F → Prop) [DecidablePred G]
    {b : Bool} {s t : Term (FlatSym F) V}
    (h : Mpo (extPrec P) b (flattenNorm G s) (flattenNorm G t)) :
    MulRel b (mpoGe (extPrec P)) (mpoGt (extPrec P))
      (unwrapComp (flattenNorm G s)) (unwrapComp (flattenNorm G t)) := by
  have hs_inv := flattenNorm_invariants G s
  cases hfs : flattenNorm G s with
  | var x =>
    rw [hfs] at h
    cases hft : flattenNorm G t with
    | var y =>
      rw [hft] at h; cases h
      exact mulWeak_singleton (mpo_refl (extPrec P) (.var x))
    | app g ts => rw [hft] at h; cases h
  | app f ss =>
    cases f with
    | orig f₀ =>
      rw [hfs] at h
      cases hft : flattenNorm G t with
      | var y =>
        rw [hft] at h; simp only [unwrapComp]
        cases b with | false => exact mulWeak_singleton h | true => exact mulStrict_singleton h
      | app g ts =>
        cases g with
        | orig g₀ =>
          rw [hft] at h; simp only [unwrapComp]
          cases b with | false => exact mulWeak_singleton h | true => exact mulStrict_singleton h
        | comp k =>
          rw [hft] at h; simp only [unwrapComp]
          have hall : ∀ u ∈ ts, mpoGt (extPrec P) (.app (.orig f₀) ss) u := fun u hu => by
            simpa using mpo_trans_bool (extPrec P) h.toWeak (Mpo.subterm hu (mpo_refl (extPrec P) u))
          exact (mulStrict_singleton_list hall).mono (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl)
    | comp m =>
      rw [hfs] at h; simp only [unwrapComp]
      have hm_ne1 : ss.length ≠ 1 := (hs_inv.2 m ss hfs).2
      cases hft : flattenNorm G t with
      | var y =>
        rw [hft] at h
        cases h with
        | @subterm _ _ _ s' _ hs' hs't =>
          rcases perm_cons_of_mem hs' with ⟨ss₁, hperm⟩
          have hne : ss₁ ≠ [] := by
            intro hnil; subst hnil; exact hm_ne1 (by simpa using hperm.length_eq)
          exact ⟨[(s', .var y)], ss₁, [], hperm, .refl _,
            (fun p hp => by cases hp with | head => exact hs't | tail _ hm => cases hm),
            (fun _ hm => by cases hm), (fun _ => hne)⟩
      | app g ts =>
        cases g with
        | orig g₀ =>
          rw [hft] at h
          cases h with
          | @subterm _ _ _ s' _ hs' hs't =>
            rcases perm_cons_of_mem hs' with ⟨ss₁, hperm⟩
            have hne : ss₁ ≠ [] := by
              intro hnil; subst hnil; exact hm_ne1 (by simpa using hperm.length_eq)
            exact ⟨[(s', .app (.orig g₀) ts)], ss₁, [], hperm, .refl _,
              (fun p hp => by cases hp with | head => exact hs't | tail _ hm => cases hm),
              (fun _ hm => by cases hm), (fun _ => hne)⟩
          | precGt hfg _ => exact False.elim hfg
          | mulEq _ _ _ hfg _ _ _ _ _ _ => exact False.elim hfg
        | comp k =>
          rw [hft] at h
          cases h with
          | @subterm _ _ _ s' _ hs' hs't =>
            have hss_ne : ss ≠ [] := by intro hnil; subst hnil; cases hs'
            exact ⟨[], ss, ts, .refl _, .refl _, (fun _ hm => by cases hm),
              (fun u hu => ⟨s', hs',
                by simpa using mpo_trans_bool (extPrec P) hs't (Mpo.subterm hu (mpo_refl _ _))⟩),
              (fun _ => hss_ne)⟩
          | precGt hfg _ => exact False.elim hfg
          | mulEq ps ds ss' _ hss hts hps hdm hdg hb =>
            exact mulRel_of_mulEq_data hss hts hps hdm hdg hb

/-- Repacking `MulRel` on root-rigid component lists into `Mpo (extPrec P)` on `mkFlat`,
valid whenever the right component list `B` is non-empty (covering Lemma 35 at `n = 2, k = 0`,
Lemma 41, Lemma 42, and Lemma 55 uniformly). -/
theorem mpo_mkFlat_of_mulRel {F V : Type} (P : OrderPair F) {G : F → Prop}
    {b : Bool} {A B : List (Term (FlatSym F) V)}
    (hA : ∀ a ∈ A, IsRootRigid G a) (hBne : B ≠ [])
    (hmul : MulRel b (mpoGe (extPrec P)) (mpoGt (extPrec P)) A B) :
    Mpo (extPrec P) b (mkFlat A) (mkFlat B) := by
  rcases hmul with ⟨ps, xs', ys', hAp, hBp, hps, hdom, hb⟩
  cases A with
  | nil =>
    have hlen := hAp.length_eq; simp at hlen
    have hps_nil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hxs_nil : xs' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hps_nil; subst hxs_nil
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons y _ =>
      have hy : y ∈ ys' := hBp.mem_iff.mp (by simp)
      rcases hdom y hy with ⟨_, hx, _⟩; cases hx
  | cons a restA =>
    cases restA with
    | nil =>
      cases B with
      | nil => exact False.elim (hBne rfl)
      | cons y restB =>
        cases restB with
        | nil =>
          simp only [mkFlat]
          cases ps with
          | nil =>
            have hy : y ∈ ys' := hBp.mem_iff.mp (by simp)
            rcases hdom y hy with ⟨x, hx, hxy⟩
            have hxa : x = a := by simpa using hAp.mem_iff.mpr (by simp [hx])
            subst hxa; exact hxy.of_true
          | cons p ps' =>
            have hlenA := hAp.length_eq; have hlenB := hBp.length_eq
            simp only [List.length_cons, List.length_nil, List.length_append, List.length_map] at hlenA hlenB
            have hps' : ps' = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hxs' : xs' = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hys' : ys' = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hps'; subst hxs'; subst hys'
            have hp1 : p.1 = a := by simpa using hAp.symm.mem_iff.mp (by simp)
            have hp2 : p.2 = y := by simpa using hBp.symm.mem_iff.mp (by simp)
            cases b with
            | true => exact False.elim (hb rfl rfl)
            | false => rw [← hp1, ← hp2]; exact hps p (by simp)
        | cons y₂ restB' =>
          simp only [mkFlat]
          cases ps with
          | nil =>
            have hall : ∀ u ∈ y :: y₂ :: restB', mpoGt (extPrec P) a u := by
              intro u hu; rcases hdom u (hBp.mem_iff.mp hu) with ⟨x, hx, hxu⟩
              have hxa : x = a := by simpa using hAp.mem_iff.mpr (by simp [hx])
              subst hxa; exact hxu
            have ha_rig := hA a (by simp)
            cases a with
            | var x => exact False.elim (by cases hall y (by simp))
            | app f ss =>
              cases f with
              | comp _ => exact False.elim ha_rig
              | orig f₀ => exact .precGt trivial hall
          | cons p ps' =>
            have hlenA := hAp.length_eq
            simp only [List.length_cons, List.length_nil, List.length_append, List.length_map] at hlenA
            have hps' : ps' = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hxs' : xs' = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hps'; subst hxs'
            have hys' : ys' = [] := by
              cases ys' with
              | nil => rfl
              | cons u _ => rcases hdom u (by simp) with ⟨_, hx, _⟩; cases hx
            subst hys'; have hlenB := hBp.length_eq; simp at hlenB
    | cons a₂ restA' =>
      cases B with
      | nil => exact False.elim (hBne rfl)
      | cons y restB =>
        cases restB with
        | nil =>
          simp only [mkFlat]
          have hy_m : y ∈ ps.map Prod.snd ++ ys' := hBp.mem_iff.mp (by simp)
          rw [List.mem_append] at hy_m
          rcases hy_m with hy_ps | hy_ys'
          · rw [List.mem_map] at hy_ps; rcases hy_ps with ⟨p, hp, rfl⟩
            have hp1 : p.1 ∈ a :: a₂ :: restA' :=
              hAp.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
            exact .subterm hp1 (hps p hp)
          · rcases hdom y hy_ys' with ⟨x, hx, hxy⟩
            have hxA : x ∈ a :: a₂ :: restA' := hAp.mem_iff.mpr (List.mem_append_right _ hx)
            exact .subterm hxA hxy.toWeak
        | cons y₂ restB' =>
          simp only [mkFlat]
          exact Mpo.of_mulRel trivial ⟨ps, xs', ys', hAp, hBp, hps, hdom, hb⟩

/-- Unified **Lemma 35** (including the `n = 2, k = 0` singleton collapse repair) and **Lemma 42**
for a single context layer: `Mpo (extPrec P) b s↓ t↓ → Mpo (extPrec P) b C[s]↓ C[t]↓`. -/
theorem lemma35_42_ctx_step_flatten_mpo {F V : Type} (P : OrderPair F) (G : F → Prop)
    [DecidablePred G] (f : FlatSym F) (l r : List (Term (FlatSym F) V)) {b : Bool}
    {s t : Term (FlatSym F) V}
    (h : Mpo (extPrec P) b (flattenNorm G s) (flattenNorm G t)) :
    Mpo (extPrec P) b (flattenNorm G (.app f (l ++ s :: r)))
      (flattenNorm G (.app f (l ++ t :: r))) := by
  have hcomp_case : ∀ (L R : List (Term (FlatSym F) V)),
      (∀ w ∈ L, IsRootRigid G w) → (∀ w ∈ R, IsRootRigid G w) →
      Mpo (extPrec P) b (mkFlat (L ++ unwrapComp (flattenNorm G s) ++ R))
        (mkFlat (L ++ unwrapComp (flattenNorm G t) ++ R)) := by
    intro L R hL hR
    cases hL_eq : L with
    | nil =>
      cases hR_eq : R with
      | nil => simpa [mkFlat_unwrapComp_flattenNorm] using h
      | cons _ _ =>
        refine mpo_mkFlat_of_mulRel P (G := G) (fun w hw => ?_) (by simp)
          (MulRel.append_ctx (mpo_refl (extPrec P)) [] _ (unwrapComp_mulRel_of_mpo P G h))
        rw [List.nil_append, List.mem_append] at hw
        exact hw.elim (fun hw1 => (flattenNorm_invariants G s).1 w hw1)
          (fun hw2 => hR w (hR_eq ▸ hw2))
    | cons _ _ =>
      refine mpo_mkFlat_of_mulRel P (G := G) (fun w hw => ?_) (by simp)
        (MulRel.append_ctx (mpo_refl (extPrec P)) _ R (unwrapComp_mulRel_of_mpo P G h))
      rw [List.mem_append, List.mem_append] at hw
      rcases hw with (hw1 | hw2) | hw3
      · exact hL w (hL_eq ▸ hw1)
      · exact (flattenNorm_invariants G s).1 w hw2
      · exact hR w hw3
  have hL_rig := flatMap_unwrapComp_flattenNorm_rigid G l
  have hR_rig := flatMap_unwrapComp_flattenNorm_rigid G r
  cases f with
  | orig f₀ =>
    by_cases hgf : G f₀
    · simp only [flattenNorm_orig_of_G G hgf, List.map_append, List.map_cons,
        List.flatMap_append, List.flatMap_cons]
      simpa [List.append_assoc] using hcomp_case _ _ hL_rig hR_rig
    · simp only [flattenNorm_orig_of_not_G G hgf, List.map_append, List.map_cons]
      exact mpo_ctx_step (extPrec P) (.orig f₀) _ _ h
  | comp _ =>
    simp only [flattenNorm_comp, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons]
    simpa [List.append_assoc] using hcomp_case _ _ hL_rig hR_rig

/-- **Lemma 36** (`b = true`) and **Lemma 42** (`b = false`) for arbitrary contexts `C`:
`Mpo (extPrec P) b s↓ t↓ → Mpo (extPrec P) b C[s]↓ C[t]↓`. -/
theorem lemma36_42_ctx_flatten_mpo {F V : Type} (P : OrderPair F) (G : F → Prop) [DecidablePred G]
    (c : Ctx (FlatSym F) V) {b : Bool} {s t : Term (FlatSym F) V}
    (h : Mpo (extPrec P) b (flattenNorm G s) (flattenNorm G t)) :
    Mpo (extPrec P) b (flattenNorm G (c.fill s)) (flattenNorm G (c.fill t)) := by
  induction c with
  | hole => exact h
  | app f l c' r ih => exact lemma35_42_ctx_step_flatten_mpo P G f l r ih

/-- **Theorem 37 (Saito–Hirokawa 2024, §6):** If `R ⊆ ≻_G` and `s →_R t`, then `s↓ ≻_mpo t↓`. -/
theorem theorem37_step_R_flatten_mpoGt {F V : Type} (P : OrderPair F) (G : F → Prop)
    [DecidablePred G] {R : TRS (FlatSym F) V} (hR : TRSOrients R (precGt (extPrec P) (FlatG G)))
    {s t : Term (FlatSym F) V} (hstep : Step R s t) :
    mpoGt (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
  rcases hstep with ⟨rl, c, σ, hrl, rfl, rfl⟩
  exact lemma36_42_ctx_flatten_mpo P G c
    (lemma33_precGt_flatten P G (lemma32_precGt_subst (extPrec P) (FlatG G) σ (hR rl hrl)))

end PNP.SaitoHirokawa24FlatteningCore
