/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/
import PNP.LightLinearLogicPhaseB

/-!
# Intuitionistic Light Linear Logic (`LLL2`): Polynomial Bound and `ELL2` Separation

This file completes Phase `0b` (`scrutWcScore0`, `meas0b`, `iterStep0b`, `normalizeDepth0`) and
establishes the two main structural/complexity results for second-order intuitionistic Light Linear
Logic (`LLL2` / `ILAL2`, following Girard 1998, Asperti–Roversi 2002, Yves Lafont 2004, and
Olivier Laurent's Coq `Yalla` style):

1. **Theorem 1 (`lll_poly_normalization_bound`)**: Girard's contraction-rank-independent
   `(2 * termSize t) ^ (2 ^ (boxDepth t + 1))` polynomial normalization bound across arbitrary box
   nesting depth `d`.
2. **Section 2 (`lll_cannot_type_twoPremiseBang` vs `multiPremise_bang_yields_exponential_blowup`)**:
   proves via a two-level linear resource realizability predicate (`Fits`) that `LLL2` cannot
   type `∀ α. !α ⊸ !α ⊸ !(α ⊗ α)`, whereas Elementary Linear Logic (`ELL2`) with multi-premise
   `!`-promotion types it and exhibits constant-depth (`ellBoxDepth ≤ 1`) terms taking `≥ 2^n`
   reduction steps to a normal form of size `≥ 2^n`.
-/

namespace PNP.LightLinearLogic

section Phase0bTail

mutual
  /-- Count of depth-`0` + `caseSum`-branch `weakenBang` / `contractBang` nodes. -/
  def wcAll : LLLTerm → Nat
    | .var _ | .unitVal => 0
    | .letUnit s b | .app s b | .pair s b | .letPair s b => wcAll s + wcAll b
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => wcAll b
    | .caseSum env s u₁ u₂ => wcAllList env + wcAll s + wcAll u₁ + wcAll u₂
    | .lightProm arg? _ => wcAllOpt arg?
    | .paraProm args _ => wcAllList args
    | .weakenBang s b | .contractBang s b => 1 + wcAll s + wcAll b

  /-- Optional subterm version of `wcAll`. -/
  def wcAllOpt : Option LLLTerm → Nat
    | none => 0
    | some t => wcAll t

  /-- List version of `wcAll`. -/
  def wcAllList : List LLLTerm → Nat
    | [] => 0
    | t :: ts => wcAll t + wcAllList ts
end

mutual
  /-- Sum of `wc0 s` over all `weakenBang` / `contractBang` scrutinees `s` outside modal boxes.
  Strictly decreases under all four weakening/contraction commutation steps. -/
  def scrutWcScore0 : LLLTerm → Nat
    | .var _ | .unitVal => 0
    | .letUnit s b | .app s b | .pair s b | .letPair s b => scrutWcScore0 s + scrutWcScore0 b
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => scrutWcScore0 b
    | .caseSum env s u₁ u₂ =>
        scrutWcScore0List env + scrutWcScore0 s + scrutWcScore0 u₁ + scrutWcScore0 u₂
    | .lightProm arg? _ => scrutWcScore0Opt arg?
    | .paraProm args _ => scrutWcScore0List args
    | .weakenBang s b | .contractBang s b => wc0 s + scrutWcScore0 s + scrutWcScore0 b

  /-- Optional subterm version of `scrutWcScore0`. -/
  def scrutWcScore0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => scrutWcScore0 t

  /-- List version of `scrutWcScore0`. -/
  def scrutWcScore0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => scrutWcScore0 t + scrutWcScore0List ts
end

/-- Append distributivity for `scrutWcScore0List`. -/
theorem scrutWcScore0List_append (xs ys : List LLLTerm) :
    scrutWcScore0List (xs ++ ys) = scrutWcScore0List xs + scrutWcScore0List ys := by
  induction xs with
  | nil => simp [scrutWcScore0List]
  | cons t ts ih => simp [scrutWcScore0List, ih, Nat.add_assoc]

/-- Pair superadditivity `a * (a - 1) + b * (b - 1) ≤ (a + b) * (a + b - 1)`. -/
private theorem mul_pred_add_le (a b : Nat) :
    a * (a - 1) + b * (b - 1) ≤ (a + b) * (a + b - 1) := by
  match a, b with
  | 0, _ => simp
  | _ + 1, 0 => simp
  | a + 1, b + 1 =>
      have hsub : (a + 1) + (b + 1) - 1 = a + b + 1 := by omega
      have ha : a + 1 - 1 = a := by omega
      have hb : b + 1 - 1 = b := by omega
      rw [hsub, ha, hb]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have hcomm : b * a = a * b := Nat.mul_comm b a
      omega

mutual
  /-- Bounds relating `wc0`, `wcAll`, `termSize`, and `scrutWcScore0`. -/
  theorem scrutWcScore0_bounds : ∀ t : LLLTerm,
      2 * wcAll t + 1 ≤ termSize t ∧
      wc0 t ≤ wcAll t ∧
      2 * scrutWcScore0 t ≤ wcAll t * (wcAll t - 1)
    | .var _ | .unitVal => by simp [wcAll, wc0, scrutWcScore0, termSize]
    | .letUnit s b | .app s b | .pair s b | .letPair s b => by
        have h1 := scrutWcScore0_bounds s; have h2 := scrutWcScore0_bounds b
        have hp := mul_pred_add_le (wcAll s) (wcAll b)
        simp [wcAll, wc0, scrutWcScore0, termSize]; omega
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => by
        have hb := scrutWcScore0_bounds b
        simp [wcAll, wc0, scrutWcScore0, termSize]; omega
    | .caseSum env s u₁ u₂ => by
        have he := scrutWcScore0List_bounds env
        have hs := scrutWcScore0_bounds s
        have h1 := scrutWcScore0_bounds u₁
        have h2 := scrutWcScore0_bounds u₂
        have hp1 := mul_pred_add_le (wcAllList env) (wcAll s)
        have hp2 := mul_pred_add_le (wcAll u₁) (wcAll u₂)
        have hp := mul_pred_add_le (wcAllList env + wcAll s) (wcAll u₁ + wcAll u₂)
        simp only [wcAll, wc0, scrutWcScore0, termSize]
        have heq : wcAllList env + wcAll s + (wcAll u₁ + wcAll u₂) =
            wcAllList env + wcAll s + wcAll u₁ + wcAll u₂ := by omega
        rw [heq] at hp
        omega
    | .lightProm arg? b₀ => by
        have ha := scrutWcScore0Opt_bounds arg?
        have hb := termSize_pos b₀
        simp [wcAll, wc0, scrutWcScore0, termSize]; omega
    | .paraProm args b₀ => by
        have ha := scrutWcScore0List_bounds args
        have hb := termSize_pos b₀
        simp [wcAll, wc0, scrutWcScore0, termSize]; omega
    | .weakenBang s b | .contractBang s b => by
        have hs := scrutWcScore0_bounds s; have hb := scrutWcScore0_bounds b
        have hp := mul_pred_add_le (wcAll s) (wcAll b)
        have hexp : (1 + wcAll s + wcAll b) * (1 + wcAll s + wcAll b - 1) =
            (wcAll s + wcAll b) + (wcAll s + wcAll b) * (wcAll s + wcAll b) := by
          have hsub : 1 + wcAll s + wcAll b - 1 = wcAll s + wcAll b := by omega
          rw [hsub, Nat.add_assoc 1, Nat.add_mul, Nat.one_mul]
        have hsq : (wcAll s + wcAll b) * (wcAll s + wcAll b - 1) + (wcAll s + wcAll b) ≤
            (wcAll s + wcAll b) * (wcAll s + wcAll b) := by
          cases hsum : wcAll s + wcAll b with
          | zero => simp
          | succ m => rw [Nat.succ_sub_one, Nat.mul_succ]; omega
        simp only [wcAll, wc0, scrutWcScore0, termSize]
        omega

  /-- Optional subterm version of `scrutWcScore0_bounds`. -/
  theorem scrutWcScore0Opt_bounds : ∀ o : Option LLLTerm,
      2 * wcAllOpt o ≤ termSizeOpt o ∧
      wc0Opt o ≤ wcAllOpt o ∧
      2 * scrutWcScore0Opt o ≤ wcAllOpt o * (wcAllOpt o - 1)
    | none => by simp [wcAllOpt, wc0Opt, scrutWcScore0Opt, termSizeOpt]
    | some t => by
        have h := scrutWcScore0_bounds t
        simp only [wcAllOpt, termSizeOpt, wc0Opt, scrutWcScore0Opt]
        exact ⟨by omega, h.2⟩

  /-- List version of `scrutWcScore0_bounds`. -/
  theorem scrutWcScore0List_bounds : ∀ ts : List LLLTerm,
      2 * wcAllList ts ≤ termSizeList ts ∧
      wc0List ts ≤ wcAllList ts ∧
      2 * scrutWcScore0List ts ≤ wcAllList ts * (wcAllList ts - 1)
    | [] => by simp [wcAllList, wc0List, scrutWcScore0List, termSizeList]
    | t :: ts => by
        have h1 := scrutWcScore0_bounds t; have h2 := scrutWcScore0List_bounds ts
        have hp := mul_pred_add_le (wcAll t) (wcAllList ts)
        simp [wcAllList, wc0List, scrutWcScore0List, termSizeList]; omega
end

/-- Quadratic upper bound `8 * scrutWcScore0 t ≤ termSize t * termSize t`. -/
theorem scrutWcScore0_le_quad (t : LLLTerm) :
    8 * scrutWcScore0 t ≤ termSize t * termSize t := by
  have hb := scrutWcScore0_bounds t
  have h1 : wcAll t * (wcAll t - 1) ≤ wcAll t * wcAll t := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
  have h4 : (2 * wcAll t) * (2 * wcAll t) = 4 * (wcAll t * wcAll t) := by
    rw [Nat.mul_assoc 2, Nat.mul_left_comm (wcAll t) 2, ← Nat.mul_assoc]
  have h2 : (2 * wcAll t) * (2 * wcAll t) ≤ termSize t * termSize t := Nat.mul_le_mul (by omega) (by omega)
  omega

mutual
  /-- `scrutWcScore0` is invariant under arbitrary variable renamings. -/
  theorem scrutWcScore0_rename : ∀ (ρ : Nat → Nat) (t : LLLTerm),
      scrutWcScore0 (rename ρ t) = scrutWcScore0 t
    | _, .var _ | _, .unitVal => rfl
    | ρ, .letUnit s b | ρ, .app s b | ρ, .pair s b => by
        simp [rename, scrutWcScore0, scrutWcScore0_rename ρ s, scrutWcScore0_rename ρ b]
    | ρ, .lam _ b | ρ, .inl _ b | ρ, .inr _ b | ρ, .tLam b | ρ, .tApp b _ => scrutWcScore0_rename _ b
    | ρ, .letPair s b => by
        simp [rename, scrutWcScore0, scrutWcScore0_rename ρ s, scrutWcScore0_rename (liftRen 2 ρ) b]
    | ρ, .caseSum env s _ _ => by
        simp [rename, scrutWcScore0, scrutWcScore0List_rename ρ env, scrutWcScore0_rename ρ s]
    | ρ, .lightProm arg? _ => scrutWcScore0Opt_rename ρ arg?
    | ρ, .paraProm args _ => scrutWcScore0List_rename ρ args
    | ρ, .weakenBang s b => by
        simp [rename, scrutWcScore0, (size0_wc0_sbs0_rename ρ s).2.1,
          scrutWcScore0_rename ρ s, scrutWcScore0_rename ρ b]
    | ρ, .contractBang s b => by
        simp [rename, scrutWcScore0, (size0_wc0_sbs0_rename ρ s).2.1,
          scrutWcScore0_rename ρ s, scrutWcScore0_rename (liftRen 2 ρ) b]

  /-- Optional subterm version of `scrutWcScore0_rename`. -/
  theorem scrutWcScore0Opt_rename : ∀ (ρ : Nat → Nat) (o : Option LLLTerm),
      scrutWcScore0Opt (renameOpt ρ o) = scrutWcScore0Opt o
    | _, none => rfl | ρ, some t => scrutWcScore0_rename ρ t

  /-- List version of `scrutWcScore0_rename`. -/
  theorem scrutWcScore0List_rename : ∀ (ρ : Nat → Nat) (ts : List LLLTerm),
      scrutWcScore0List (renameList ρ ts) = scrutWcScore0List ts
    | _, [] => rfl
    | ρ, t :: ts => by
        simp [renameList, scrutWcScore0List, scrutWcScore0_rename ρ t, scrutWcScore0List_rename ρ ts]
end

mutual
  /-- Type substitution leaves `scrutWcScore0` invariant. -/
  theorem scrutWcScore0_tySubstTerm : ∀ (σ : Nat → LLLTy) (t : LLLTerm),
      scrutWcScore0 (tySubstTerm σ t) = scrutWcScore0 t
    | _, .var _ | _, .unitVal => rfl
    | σ, .letUnit s b | σ, .app s b | σ, .pair s b | σ, .letPair s b => by
        simp [tySubstTerm, scrutWcScore0, scrutWcScore0_tySubstTerm σ s, scrutWcScore0_tySubstTerm σ b]
    | σ, .lam _ b | σ, .inl _ b | σ, .inr _ b | σ, .tLam b | σ, .tApp b _ =>
        scrutWcScore0_tySubstTerm _ b
    | σ, .caseSum env s u₁ u₂ => by
        simp [tySubstTerm, scrutWcScore0, scrutWcScore0List_tySubstTerm σ env,
          scrutWcScore0_tySubstTerm σ s, scrutWcScore0_tySubstTerm σ u₁, scrutWcScore0_tySubstTerm σ u₂]
    | σ, .lightProm arg? _ => scrutWcScore0Opt_tySubstTerm σ arg?
    | σ, .paraProm args _ => scrutWcScore0List_tySubstTerm σ args
    | σ, .weakenBang s b | σ, .contractBang s b => by
        have hws := (size0_wc0_sbs0_tySubstTerm σ s).2.1
        simp [tySubstTerm, scrutWcScore0, hws, scrutWcScore0_tySubstTerm σ s, scrutWcScore0_tySubstTerm σ b]

  /-- Optional subterm version of `scrutWcScore0_tySubstTerm`. -/
  theorem scrutWcScore0Opt_tySubstTerm : ∀ (σ : Nat → LLLTy) (o : Option LLLTerm),
      scrutWcScore0Opt (tySubstTermOpt σ o) = scrutWcScore0Opt o
    | _, none => rfl
    | σ, some t => scrutWcScore0_tySubstTerm σ t

  /-- List version of `scrutWcScore0_tySubstTerm`. -/
  theorem scrutWcScore0List_tySubstTerm : ∀ (σ : Nat → LLLTy) (ts : List LLLTerm),
      scrutWcScore0List (tySubstTermList σ ts) = scrutWcScore0List ts
    | _, [] => rfl
    | σ, t :: ts => by
        simp [tySubstTermList, scrutWcScore0List, scrutWcScore0_tySubstTerm σ t,
          scrutWcScore0List_tySubstTerm σ ts]
end

/-- Substitution predicate when every image has `wc0 = 0` and `scrutWcScore0 = 0`. -/
def SubstWcZero (σ : Nat → LLLTerm) : Prop :=
  ∀ x, wc0 (σ x) = 0 ∧ scrutWcScore0 (σ x) = 0

/-- Lifting preserves `SubstWcZero`. -/
theorem substWcZero_lift (k : Nat) {σ : Nat → LLLTerm} (h : SubstWcZero σ) :
    SubstWcZero (liftSubst k σ) := by
  intro x
  simp only [liftSubst]
  by_cases hx : x < k
  · simp [hx, wc0, scrutWcScore0]
  · simp only [hx, ↓reduceIte]
    exact ⟨by rw [(size0_wc0_sbs0_rename (· + k) _).2.1]; exact (h (x - k)).1,
      by rw [scrutWcScore0_rename]; exact (h (x - k)).2⟩

mutual
  /-- Any substitution mapping variables to `wc0 = 0, scrutWcScore0 = 0` terms preserves
  `wc0` and `scrutWcScore0`. -/
  theorem wc0_scrutWcScore0_subst_zero : ∀ (t : LLLTerm) {σ : Nat → LLLTerm},
      SubstWcZero σ → wc0 (subst σ t) = wc0 t ∧ scrutWcScore0 (subst σ t) = scrutWcScore0 t
    | .var x, _, h => h x
    | .unitVal, _, _ => ⟨rfl, rfl⟩
    | .letUnit s b, _, h | .app s b, _, h | .pair s b, _, h | .weakenBang s b, _, h => by
        have hs := wc0_scrutWcScore0_subst_zero s h; have hb := wc0_scrutWcScore0_subst_zero b h
        simp [subst, wc0, scrutWcScore0, hs.1, hs.2, hb.1, hb.2]
    | .lam _ b, _, h => by
        have hb := wc0_scrutWcScore0_subst_zero b (substWcZero_lift 1 h)
        simp [subst, wc0, scrutWcScore0, hb.1, hb.2]
    | .letPair s b, _, h | .contractBang s b, _, h => by
        have hs := wc0_scrutWcScore0_subst_zero s h
        have hb := wc0_scrutWcScore0_subst_zero b (substWcZero_lift 2 h)
        simp [subst, wc0, scrutWcScore0, hs.1, hs.2, hb.1, hb.2]
    | .inl _ v, _, h | .inr _ v, _, h | .tApp v _, _, h => wc0_scrutWcScore0_subst_zero v h
    | .caseSum env s _ _, _, h => by
        have he := wc0_scrutWcScore0List_subst_zero env h; have hs := wc0_scrutWcScore0_subst_zero s h
        simp [subst, wc0, scrutWcScore0, he.1, he.2, hs.1, hs.2]
    | .tLam b, σ, h => wc0_scrutWcScore0_subst_zero b fun x =>
        ⟨by rw [tyShiftTerm, (size0_wc0_sbs0_tySubstTerm _ _).2.1]; exact (h x).1,
         by rw [tyShiftTerm, scrutWcScore0_tySubstTerm]; exact (h x).2⟩
    | .lightProm arg? _, _, h => wc0_scrutWcScore0Opt_subst_zero arg? h
    | .paraProm args _, _, h => wc0_scrutWcScore0List_subst_zero args h

  /-- Optional subterm version of `wc0_scrutWcScore0_subst_zero`. -/
  theorem wc0_scrutWcScore0Opt_subst_zero : ∀ (o : Option LLLTerm) {σ : Nat → LLLTerm},
      SubstWcZero σ → wc0Opt (substOpt σ o) = wc0Opt o ∧
        scrutWcScore0Opt (substOpt σ o) = scrutWcScore0Opt o
    | none, _, _ => ⟨rfl, rfl⟩
    | some t, _, h => wc0_scrutWcScore0_subst_zero t h

  /-- List version of `wc0_scrutWcScore0_subst_zero`. -/
  theorem wc0_scrutWcScore0List_subst_zero : ∀ (ts : List LLLTerm) {σ : Nat → LLLTerm},
      SubstWcZero σ → wc0List (substList σ ts) = wc0List ts ∧
        scrutWcScore0List (substList σ ts) = scrutWcScore0List ts
    | [], _, _ => ⟨rfl, rfl⟩
    | t :: ts, _, h => by
        have h1 := wc0_scrutWcScore0_subst_zero t h
        have h2 := wc0_scrutWcScore0List_subst_zero ts h
        simp [substList, wc0List, scrutWcScore0List, h1.1, h1.2, h2.1, h2.2]
end

/-- Combined Phase `0b` termination measure: `termSize t + spineWeight 0 t + scrutWcScore0 t`. -/
def meas0b (t : LLLTerm) : Nat :=
  termSize t + spineWeight 0 t + scrutWcScore0 t

/-- Algebraic expansion `(3 * a + 2) * (3 * a + 2) = 9 * (a * a) + 12 * a + 4`. -/
private theorem three_mul_two_sq (a : Nat) :
    (3 * a + 2) * (3 * a + 2) = 9 * (a * a) + 12 * a + 4 := by
  have h9 : 3 * a * (3 * a) = 9 * (a * a) := by
    calc 3 * a * (3 * a)
        = 3 * (a * (3 * a)) := Nat.mul_assoc _ _ _
      _ = 3 * (3 * a * a) := by rw [Nat.mul_comm a (3 * a)]
      _ = 3 * (3 * (a * a)) := by rw [Nat.mul_assoc 3 a a]
      _ = (3 * 3) * (a * a) := (Nat.mul_assoc 3 3 _).symm
      _ = 9 * (a * a) := rfl
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, h9]; omega

/-- Quadratic upper bound on `meas0b t` and depth-`0` tightening. -/
theorem meas0b_le_quad (t : LLLTerm) :
    (boxDepth t = 0 → meas0b t ≤ termSize t + termSize t * termSize t / 8) ∧
    meas0b t ≤ termSize t +
      (9 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 +
      termSize t * termSize t / 8 := by
  have hsp := spineWeight_zero_bounds t
  have hsc := scrutWcScore0_le_quad t
  refine ⟨fun hd => ?_, ?_⟩
  · have hz := hsp.1 hd
    simp only [meas0b, hz, Nat.add_zero]; omega
  · have hsp1 : 16 * spineWeight 0 t ≤
        9 * (termSize t * termSize t) + 12 * termSize t + 4 := by
      simpa only [three_mul_two_sq, Nat.mul_assoc] using hsp.2
    have hdiv1 : spineWeight 0 t ≤ (9 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 := by
      clear hsp hsc; omega
    have hdiv2 : scrutWcScore0 t ≤ termSize t * termSize t / 8 := by
      clear hsp hsp1; omega
    simp only [meas0b]; omega

private theorem two_add_mul_left (c m : Nat) : (1 + (c + 1)) * m = 2 * m + m * c := by
  have e : 1 + (c + 1) = 2 + c := by omega
  rw [e, Nat.add_mul, Nat.mul_comm c m]

mutual
  /-- Every `Step0b` transition decreases `(termSize + spineWeight act, scrutWcScore0)`
  lexicographically for every active multiplier `act`, while never increasing `wc0`. -/
  theorem step0b_meas_all : ∀ {t t' : LLLTerm}, Step0 false true t t' →
      wc0 t' ≤ wc0 t ∧
      (∀ act, termSize t' + spineWeight act t' ≤ termSize t + spineWeight act t) ∧
      scrutWcScore0 t' ≤ scrutWcScore0 t ∧
      ((∀ act, termSize t' + spineWeight act t' < termSize t + spineWeight act t) ∨
        scrutWcScore0 t' < scrutWcScore0 t)
    | _, _, .betaWeaken0 b₀ u => by
        have hb := termSize_pos b₀
        refine ⟨by simp [wc0], fun act => by simp [termSize, spineWeight]; omega,
          by simp [scrutWcScore0], Or.inl fun act => by simp [termSize, spineWeight]; omega⟩
    | _, _, .betaWeaken1 s b₀ u => by
        have hb := termSize_pos b₀
        refine ⟨by simp [wc0, wc0Opt], fun act => by simp [termSize, spineWeight, termSizeOpt, spineWeightOpt]; omega,
          by simp [wc0, wc0Opt, scrutWcScore0, scrutWcScore0Opt],
          Or.inl fun act => by simp [termSize, spineWeight, termSizeOpt, spineWeightOpt]; omega⟩
    | _, _, .betaContract0 b₀ u _ h0 h1 _ => by
        rw [substPair_eq_subst]
        let σ := substPairSigma (.lightProm none b₀) (.lightProm none b₀)
        have hws := wc0_scrutWcScore0_subst_zero u (σ := σ) (fun x => by
          rcases x with _ | _ | x <;> simp [σ, substPairSigma, wc0, wc0Opt, scrutWcScore0, scrutWcScore0Opt])
        have hts : termSize (subst σ u) ≤ termSize u + 2 * termSize b₀ := by
          dsimp [σ]; rw [← substPair_eq_subst]
          have hs := termSize_substPair_le (.lightProm none b₀) (.lightProm none b₀) u h0 h1
          simp only [termSize, termSizeOpt] at hs; omega
        have hsp_fn : ∀ act, spineWeight act (subst σ u) ≤
            spineWeight act u + (1 + termSize b₀) *
              (act * (headSpineVar 0 u + headSpineVar 1 u) + varSlots 0 u + varSlots 1 u) := fun act => by
          simpa only [Nat.zero_add] using spineWeight_subst_box_le u (M := 1 + termSize b₀) (lo := 0)
            (f := (· + 2)) (σ := σ)
            ⟨fun j y => by rcases y with _ | _ | y <;> simp [σ, substPairSigma, headSpineVar, headSpineVarOpt],
             fun j y => by rcases y with _ | _ | y <;> simp [σ, substPairSigma, varSlots, varSlotsOpt]⟩
            (fun a x => by
              rcases x with _ | _ | x <;> simp [σ, substPairSigma, spineWeight, spineWeightOpt]
              · rw [Nat.mul_comm (1 + a)]; exact Nat.le_refl _
              · rw [Nat.mul_comm (1 + a)]; exact Nat.le_refl _) act
        dsimp [σ] at hws hts hsp_fn
        refine ⟨by simp [wc0, hws.1], fun act => ?_, by simp [scrutWcScore0, hws.2], Or.inl fun act => ?_⟩
        all_goals
          have hsp := hsp_fn act
          have hre : 1 + (act * (headSpineVar 0 u + headSpineVar 1 u) + 1 + varSlots 0 u + varSlots 1 u) =
              1 + (act * (headSpineVar 0 u + headSpineVar 1 u) + varSlots 0 u + varSlots 1 u + 1) := by omega
          have hexp := two_add_mul_left (act * (headSpineVar 0 u + headSpineVar 1 u) + varSlots 0 u + varSlots 1 u)
            (1 + termSize b₀)
          simp only [termSize, termSizeOpt, spineWeight, spineWeightOpt] at hsp ⊢; rw [← hre] at hexp; omega
    | _, _, .betaContract1 s b₀ u _ h0 h1 _ _ => by
        rw [substContract1_eq_subst]
        let v₀ := LLLTerm.lightProm (some (.var 0)) b₀; let v₁ := LLLTerm.lightProm (some (.var 1)) b₀
        let σ := substContract1Sigma v₀ v₁; let u' := subst σ u
        have hws := wc0_scrutWcScore0_subst_zero u (σ := σ) (fun x => by
          rcases x with _ | _ | x <;>
            simp [σ, v₀, v₁, substContract1Sigma, wc0, wc0Opt, scrutWcScore0, scrutWcScore0Opt])
        have hts : termSize u' ≤ termSize u + 2 * (1 + termSize b₀) := by
          dsimp [u', σ]; rw [← substContract1_eq_subst]
          have hs := termSize_substContract1_le v₀ v₁ u h0 h1
          dsimp [v₀, v₁] at hs ⊢; simp only [termSize, termSizeOpt] at hs; omega
        have hsv : SubstHeadVarLe id σ :=
          ⟨fun j y => by
             rcases y with _ | _ | y <;> simp [σ, v₀, v₁, substContract1Sigma, headSpineVar, headSpineVarOpt],
           fun j y => by rcases y with _ | _ | y <;> simp [σ, v₀, v₁, substContract1Sigma, varSlots, varSlotsOpt]⟩
        have h0s := subst_headSpineVar_varSlots_le u hsv 0
        have h1s := subst_headSpineVar_varSlots_le u hsv 1
        simp only [id_eq] at h0s h1s
        have hsp_fn : ∀ act, spineWeight act u' ≤
            spineWeight act u + (1 + termSize b₀) *
              (act * (headSpineVar 0 u + headSpineVar 1 u) + varSlots 0 u + varSlots 1 u) := fun act => by
          simpa only [Nat.zero_add] using spineWeight_subst_box_le u (M := 1 + termSize b₀) (lo := 0) (f := id)
            hsv (fun a x => by
              rcases x with _ | _ | x <;> simp [σ, v₀, v₁, substContract1Sigma, spineWeight, spineWeightOpt]
              · rw [Nat.mul_comm (1 + a)]; exact Nat.le_refl _
              · rw [Nat.mul_comm (1 + a)]; exact Nat.le_refl _) act
        dsimp [u', σ, v₀, v₁] at hws hts h0s h1s hsp_fn
        refine ⟨by simp [wc0, wc0Opt, hws.1], fun act => ?_,
          by simp [wc0, wc0Opt, scrutWcScore0, scrutWcScore0Opt, hws.2], Or.inl fun act => ?_⟩
        all_goals
          have hsp := hsp_fn act
          have hm := spineWeight_mono_act s
            (a₁ := act * (headSpineVar 0 (subst (substContract1Sigma (.lightProm (some (.var 0)) b₀)
                (.lightProm (some (.var 1)) b₀)) u) +
              headSpineVar 1 (subst (substContract1Sigma (.lightProm (some (.var 0)) b₀)
                (.lightProm (some (.var 1)) b₀)) u)) + 1 +
              varSlots 0 (subst (substContract1Sigma (.lightProm (some (.var 0)) b₀)
                (.lightProm (some (.var 1)) b₀)) u) +
              varSlots 1 (subst (substContract1Sigma (.lightProm (some (.var 0)) b₀)
                (.lightProm (some (.var 1)) b₀)) u))
            (a₂ := act * (headSpineVar 0 u + headSpineVar 1 u) + 1 + varSlots 0 u + varSlots 1 u)
            (by rw [h0s.1, h1s.1]; omega)
          have hexp := two_add_mul_left (act * (headSpineVar 0 u + headSpineVar 1 u) + varSlots 0 u + varSlots 1 u)
            (1 + termSize b₀)
          have hre : 1 + (act * (headSpineVar 0 u + headSpineVar 1 u) + 1 + varSlots 0 u + varSlots 1 u) =
              1 + (act * (headSpineVar 0 u + headSpineVar 1 u) + varSlots 0 u + varSlots 1 u + 1) := by omega
          simp only [termSize, termSizeOpt, spineWeight, spineWeightOpt] at hsp ⊢; rw [← hre] at hexp; omega
    | _, _, .betaLightLight0 b₀ b h0 _ _ => by
        have hts := termSize_substTop_le b₀ b h0; have hb := termSize_pos b₀
        have hmul : ∀ act, (1 + act) * (1 + termSize (substTop b₀ b)) + (1 + act) * 1 ≤
            (1 + act) * (1 + termSize b) + (1 + act) * (1 + termSize b₀) := fun act => by
          rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left (1 + act) (by omega)
        refine ⟨Nat.le_refl 0, fun act => ?_, Nat.le_refl 0, Or.inl fun act => ?_⟩
        all_goals
          have := hmul act; have h1 : 1 ≤ (1 + act) * 1 := by omega
          simp only [termSize, termSizeOpt, spineWeight, spineWeightOpt, Nat.add_zero]; omega
    | _, _, .betaLightLight1 s b₀ b h0 _ _ _ => by
        have hts := termSize_substTop_le b₀ b h0; have hb := termSize_pos b₀
        have hmul : ∀ act, (1 + act) * (1 + termSize (substTop b₀ b)) + (1 + act) * 1 ≤
            (1 + act) * (1 + termSize b) + (1 + act) * (1 + termSize b₀) := fun act => by
          rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left (1 + act) (by omega)
        refine ⟨by simp [wc0, wc0Opt], fun act => ?_, by simp [scrutWcScore0, scrutWcScore0Opt], Or.inl fun act => ?_⟩
        all_goals
          have := hmul act; have h1 : 1 ≤ (1 + act) * 1 := by omega
          simp only [termSize, termSizeOpt, spineWeight, spineWeightOpt]; omega
    | _, _, .betaParaLight0 vs₁ vs₂ b₀ b ho _ => by
        have hts := termSize_substSplice_le vs₁.length 0 b₀ b ho
        have hb := termSize_pos b₀
        refine ⟨by simp [wc0, wc0List_append, wc0List, wc0Opt], fun act => ?_,
          by simp [scrutWcScore0, scrutWcScore0List_append, scrutWcScore0List, scrutWcScore0Opt],
          Or.inl fun act => ?_⟩
        all_goals
          simp only [termSize, termSizeList_append, termSizeList, termSizeOpt, spineWeight,
            spineWeightList_append, spineWeightList, spineWeightOpt]
          omega
    | _, _, .betaParaLight1 vs₁ vs₂ s b₀ b ho _ _ => by
        have hts := termSize_substSplice_le vs₁.length 1 b₀ b ho
        have hb := termSize_pos b₀
        refine ⟨by simp [wc0, wc0List_append, wc0List, wc0Opt], fun act => ?_,
          by simp [scrutWcScore0, scrutWcScore0List_append, scrutWcScore0List, scrutWcScore0Opt],
          Or.inl fun act => ?_⟩
        all_goals
          simp only [termSize, termSizeList_append, termSizeList, termSizeOpt, spineWeight,
            spineWeightList_append, spineWeightList, spineWeightOpt]
          omega
    | _, _, .betaParaPara vs₁ vs₂ innerArgs b₀ b ho _ _ => by
        have hts := termSize_substSplice_le vs₁.length innerArgs.length b₀ b ho
        have hb := termSize_pos b₀
        refine ⟨by simp [wc0, wc0List_append, wc0List], fun act => ?_,
          by simp [scrutWcScore0, scrutWcScore0List_append, scrutWcScore0List],
          Or.inl fun act => ?_⟩
        all_goals
          simp only [termSize, termSizeList_append, termSizeList, spineWeight,
            spineWeightList_append, spineWeightList]
          omega
    | _, _, .commWeakWeak s s₁ u | _, _, .commContWeak s s₁ u => by
        refine ⟨by simp [wc0]; omega, fun act => ?_, ?_, Or.inr ?_⟩
        · simp [termSize, spineWeight]; omega
        all_goals simp [wc0, scrutWcScore0]; omega
    | _, _, .commWeakCont s s₁ u => by
        have hwc := (size0_wc0_sbs0_rename (· + 2) u).2.1
        have hsc := scrutWcScore0_rename (· + 2) u
        have hsp := spineWeight_rename_add 2
        have hh0 := (headSpineVar_rename_add 2 0 u).1 (by omega)
        have hh1 := (headSpineVar_rename_add 2 1 u).1 (by omega)
        have hv0 := (varSlots_rename_add 2 0 u).1 (by omega)
        have hv1 := (varSlots_rename_add 2 1 u).1 (by omega)
        refine ⟨by simp [wc0, hwc]; omega, fun act => ?_, ?_, Or.inr ?_⟩
        · simp [termSize, termSize_rename_all.1, spineWeight, headSpineVar, varSlots,
            hh0, hh1, hv0, hv1, hsp]
          omega
        all_goals simp [wc0, scrutWcScore0, hsc]; omega
    | _, _, .commContCont s s₁ u => by
        have hwc := (size0_wc0_sbs0_rename (liftRen 2 (· + 2)) u).2.1
        have hsc := scrutWcScore0_rename (liftRen 2 (· + 2)) u
        have h0 := headSpineVar_rename_lift2_add2 0 u; have v0 := varSlots_rename_lift2_add2 0 u
        refine ⟨by simp [wc0, hwc]; omega, fun act => ?_, ?_, Or.inr ?_⟩
        · have hact : act * (headSpineVar 0 s₁ * (headSpineVar 0 u + headSpineVar 1 u) +
                headSpineVar 1 s₁ * (headSpineVar 0 u + headSpineVar 1 u)) + 1 +
                (varSlots 0 s₁ + headSpineVar 0 s₁ * (1 + varSlots 0 u + varSlots 1 u)) +
                (varSlots 1 s₁ + headSpineVar 1 s₁ * (1 + varSlots 0 u + varSlots 1 u)) =
              (act * (headSpineVar 0 u + headSpineVar 1 u) + 1 + varSlots 0 u + varSlots 1 u) *
                (headSpineVar 0 s₁ + headSpineVar 1 s₁) + 1 + varSlots 0 s₁ + varSlots 1 s₁ := by
            rw [Nat.mul_comm _ (headSpineVar 0 s₁ + headSpineVar 1 s₁)]
            simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
            rw [Nat.mul_left_comm act (headSpineVar 0 s₁) (headSpineVar 0 u),
              Nat.mul_left_comm act (headSpineVar 0 s₁) (headSpineVar 1 u),
              Nat.mul_left_comm act (headSpineVar 1 s₁) (headSpineVar 0 u),
              Nat.mul_left_comm act (headSpineVar 1 s₁) (headSpineVar 1 u)]; omega
          simp only [termSize, termSize_rename_all.1, spineWeight, headSpineVar, varSlots,
            h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, v0.1, v0.2.1, v0.2.2.1, v0.2.2.2.1, spineWeight_rename_lift2_add2,
            Nat.add_zero]
          rw [hact]; omega
        all_goals simp [wc0, scrutWcScore0, hsc]; omega
    | _, _, .stepLetUnitL h | _, _, .stepLetUnitR h | _, _, .stepLam h | _, _, .stepAppL h
    | _, _, .stepAppR h | _, _, .stepPairL h | _, _, .stepPairR h | _, _, .stepLetPairL h
    | _, _, .stepLetPairR h | _, _, .stepInl h | _, _, .stepInr h | _, _, .stepCaseScrut h
    | _, _, .stepCaseL h | _, _, .stepCaseR h | _, _, .stepTLam h | _, _, .stepTApp h
    | _, _, .stepWeakenScrut h => by
        have ih := step0b_meas_all h
        refine ⟨by simp [wc0]; omega, fun _ => by simp [termSize, spineWeight]; have := ih.2.1 0; omega,
          by simp [scrutWcScore0]; omega, ?_⟩
        rcases ih.2.2.2 with hs | hs
        · exact Or.inl fun _ => by have := hs 0; simp [termSize, spineWeight]; omega
        · exact Or.inr (by simp [scrutWcScore0]; omega)
    | _, _, .stepCaseEnv h | _, _, .stepParaPromArgs h => by
        have ih := step0bList_meas_all h
        refine ⟨by simp [wc0]; omega, fun _ => by simp [termSize, spineWeight]; have := ih.2.1 0; omega,
          by simp [scrutWcScore0]; omega, ?_⟩
        rcases ih.2.2.2 with hs | hs
        · exact Or.inl fun _ => by have := hs 0; simp [termSize, spineWeight]; omega
        · exact Or.inr (by simp [scrutWcScore0]; omega)
    | _, _, .stepLightPromArg h => by
        have ih := step0b_meas_all h
        refine ⟨by simp [wc0, wc0Opt]; omega, fun act => by
            simp [termSize, termSizeOpt, spineWeight, spineWeightOpt]; have := ih.2.1 act; omega,
          by simp [scrutWcScore0, scrutWcScore0Opt]; omega, ?_⟩
        rcases ih.2.2.2 with hs | hs
        · exact Or.inl fun act => by
            have := hs act; simp [termSize, termSizeOpt, spineWeight, spineWeightOpt]; omega
        · exact Or.inr (by simp [scrutWcScore0, scrutWcScore0Opt]; omega)
    | _, _, .stepWeakenBody h => by
        have ih := step0b_meas_all h
        refine ⟨by simp [wc0]; omega, fun act => by
            simp [termSize, spineWeight]; have := ih.2.1 act; omega,
          by simp [scrutWcScore0]; omega, ?_⟩
        rcases ih.2.2.2 with hs | hs
        · exact Or.inl fun act => by have := hs act; simp [termSize, spineWeight]; omega
        · exact Or.inr (by simp [scrutWcScore0]; omega)
    | _, _, .stepContractScrut h => by
        rename_i s s' b
        have ih := step0b_meas_all h
        refine ⟨by simp [wc0]; omega, fun act => by
            simp only [termSize, spineWeight]
            have := ih.2.1 (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b)
            omega,
          by simp [scrutWcScore0]; omega, ?_⟩
        rcases ih.2.2.2 with hs | hs
        · exact Or.inl fun act => by
            have := hs (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b)
            simp only [termSize, spineWeight]; omega
        · exact Or.inr (by simp [scrutWcScore0]; omega)
    | _, _, .stepContractBody h => by
        rename_i s b b'
        have ih := step0b_meas_all h
        have h0 := step0b_preserves_headSpineVar_varSlots_le h 0
        have h1 := step0b_preserves_headSpineVar_varSlots_le h 1
        have hm : ∀ act,
            spineWeight (act * (headSpineVar 0 b' + headSpineVar 1 b') + 1 + varSlots 0 b' + varSlots 1 b') s ≤
            spineWeight (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b) s :=
          fun act => spineWeight_mono_act s (by rw [h0.1, h1.1]; omega)
        refine ⟨by simp [wc0]; omega, fun act => ?_, ?_, ?_⟩
        · have := hm act; have hb := ih.2.1 act; simp only [termSize, spineWeight]; omega
        · simp [scrutWcScore0]; omega
        · rcases ih.2.2.2 with hs | hs
          · exact Or.inl fun act => by have := hm act; have hbs := hs act; simp only [termSize, spineWeight]; omega
          · exact Or.inr (by simp [scrutWcScore0]; omega)

  /-- List version of `step0b_meas_all`. -/
  theorem step0bList_meas_all : ∀ {ts ts' : List LLLTerm}, Step0List false true ts ts' →
      wc0List ts' ≤ wc0List ts ∧
      (∀ act, termSizeList ts' + spineWeightList act ts' ≤
        termSizeList ts + spineWeightList act ts) ∧
      scrutWcScore0List ts' ≤ scrutWcScore0List ts ∧
      ((∀ act, termSizeList ts' + spineWeightList act ts' <
          termSizeList ts + spineWeightList act ts) ∨
        scrutWcScore0List ts' < scrutWcScore0List ts)
    | _, _, .head h | _, _, .tail h => by
        first
        | (have ih := step0b_meas_all h
           refine ⟨by simp [wc0List]; omega,
             fun act => by simp [termSizeList, spineWeightList]; have := ih.2.1 act; omega,
             by simp [scrutWcScore0List]; omega, ?_⟩
           rcases ih.2.2.2 with hs | hs
           · exact Or.inl fun act => by have := hs act; simp [termSizeList, spineWeightList]; omega
           · exact Or.inr (by simp [scrutWcScore0List]; omega))
        | (have ih := step0bList_meas_all h
           refine ⟨by simp [wc0List]; omega,
             fun act => by simp [termSizeList, spineWeightList]; have := ih.2.1 act; omega,
             by simp [scrutWcScore0List]; omega, ?_⟩
           rcases ih.2.2.2 with hs | hs
           · exact Or.inl fun act => by have := hs act; simp [termSizeList, spineWeightList]; omega
           · exact Or.inr (by simp [scrutWcScore0List]; omega))
end

/-- Phase `0b` measure `meas0b` strictly decreases on every `Step0b` step, and `termSize + spineWeight 0`
never increases. -/
theorem step0b_decreases_meas0b {t t' : LLLTerm} (h : Step0b t t') :
    meas0b t' < meas0b t ∧ termSize t' + spineWeight 0 t' ≤ termSize t + spineWeight 0 t := by
  have hm := step0b_meas_all h
  have hts := hm.2.1 0
  have hsc := hm.2.2.1
  refine ⟨?_, hts⟩
  rcases hm.2.2.2 with hs | hs
  · have := hs 0; simp only [meas0b]; omega
  · simp only [meas0b]; omega

/-- Iterative Phase `0b` reduction driver consuming `Step0b` steps up to `gas`. -/
def iterStep0b : Nat → LLLTerm → LLLTerm × Nat
  | 0, t => (t, 0)
  | gas + 1, t =>
      match findStep0? false true t with
      | none => (t, 0)
      | some t' =>
          let rest := iterStep0b gas t'
          (rest.1, rest.2 + 1)

/-- Specification of `iterStep0b`: preserves `NoBetaMulAndElimComm0`, terminates in
`≤ meas0b t` steps, produces a full `StepAt0` normal form, and satisfies
`termSize res.1 ≤ termSize t + spineWeight 0 t`. -/
theorem iterStep0b_spec : ∀ (gas : Nat) (t : LLLTerm),
    meas0b t ≤ gas → NoBetaMulAndElimComm0 t →
    let res := iterStep0b gas t
    LLLSteps t res.2 res.1 ∧
    NormalForm StepAt0 res.1 ∧
    termSize res.1 ≤ termSize t + spineWeight 0 t ∧
    boxDepth res.1 ≤ boxDepth t ∧
    res.2 ≤ meas0b t
  | 0, t, hgas, hno => by
      have hm : 1 ≤ meas0b t := by
        have := termSize_pos t; simp only [meas0b]; omega
      omega
  | gas + 1, t, hgas, hno => by
      cases hf : findStep0? false true t with
      | none =>
          simp only [iterStep0b, hf]
          have hnf0b : NormalForm Step0b t := findStep0?_none hf
          have hnf0 : NormalForm StepAt0 t := fun _ hs => normal_step0b_noBetaMul_to_stepAt0 hnf0b hno hs
          exact ⟨.refl t, hnf0, by omega, Nat.le_refl _, Nat.zero_le _⟩
      | some t' =>
          simp only [iterStep0b, hf]
          have hstep : Step0b t t' := findStep0?_some t hf
          have hdec := step0b_decreases_meas0b hstep
          have hno' := step0b_preserves_noBetaMul hstep hno
          have hbd := lllStep_preserves_boxDepth (step0_to_lllStep hstep)
          have ih := iterStep0b_spec gas t' (by omega) hno'
          refine ⟨.step (step0_to_lllStep hstep) ih.1, ih.2.1,
            by have := ih.2.2.1; have := hdec.2; omega,
            by omega, by have := ih.2.2.2.2; omega⟩

/-- Combined depth-`0` normalization driver (`Phase 0a` followed by `Phase 0b`). -/
def normalizeDepth0 (t : LLLTerm) : LLLTerm × Nat :=
  let r1 := iterStep0a (meas0a t) t
  let r2 := iterStep0b (meas0b r1.1) r1.1
  (r2.1, r1.2 + r2.2)

/-- Arithmetic helper `2 * S + (19 * S^2 + 12 * S + 4) / 16 ≤ 3 * S^2` for `S ≥ 2`. -/
private theorem bound_n0_quadratic {S : Nat} (hS : 2 ≤ S) :
    2 * S + (19 * (S * S) + 12 * S + 4) / 16 ≤ 3 * (S * S) := by
  have hmul : 2 * S ≤ S * S := Nat.mul_le_mul_right S hS
  omega

/-- Arithmetic helper `S + (9 * S^2 + 12 * S + 4) / 16 ≤ 2 * S^2 - 1` for `S ≥ 2`. -/
private theorem bound_t2_size_quadratic {S : Nat} (hS : 2 ≤ S) :
    S + (9 * (S * S) + 12 * S + 4) / 16 ≤ 2 * (S * S) - 1 := by
  have hmul : 2 * S ≤ S * S := Nat.mul_le_mul_right S hS
  have h4 : 4 ≤ S * S := by omega
  omega

/-- Complete specification of `normalizeDepth0` giving both `boxDepth = 0` (`n ≤ (2 * S)^2`)
and positive-depth (`termSize res.1 ≤ 2 * S^2 - 1`, `n ≤ 3 * S^2`) guarantees. -/
theorem normalizeDepth0_spec (t : LLLTerm) :
    let res := normalizeDepth0 t
    LLLSteps t res.2 res.1 ∧
    NormalForm StepAt0 res.1 ∧
    boxDepth res.1 ≤ boxDepth t ∧
    (boxDepth t = 0 → res.2 ≤ (2 * termSize t) * (2 * termSize t)) ∧
    (2 ≤ termSize t → termSize res.1 ≤ 2 * (termSize t * termSize t) - 1 ∧
      res.2 ≤ 3 * (termSize t * termSize t)) := by
  have h1 := iterStep0a_spec (meas0a t) t (Nat.le_refl _)
  let r1 := iterStep0a (meas0a t) t
  have hno : NoBetaMulAndElimComm0 r1.1 := step0a_normal_to_noBetaMul h1.2.2.1
  have h2 := iterStep0b_spec (meas0b r1.1) r1.1 (Nat.le_refl _) hno
  let r2 := iterStep0b (meas0b r1.1) r1.1
  have hs1 : termSize r1.1 ≤ termSize t := h1.2.2.2.1
  have hd1 : boxDepth r1.1 ≤ boxDepth t := h1.2.2.2.2.1
  have hn1 : r1.2 ≤ meas0a t := h1.2.2.2.2.2
  have hs2 : termSize r2.1 ≤ termSize r1.1 + spineWeight 0 r1.1 := h2.2.2.1
  have hd2 : boxDepth r2.1 ≤ boxDepth r1.1 := h2.2.2.2.1
  have hn2 : r2.2 ≤ meas0b r1.1 := h2.2.2.2.2
  have hm0a := meas0a_le_quad t
  have hm0b := meas0b_le_quad r1.1
  have hsp := spineWeight_zero_bounds r1.1
  refine ⟨lllSteps_trans h1.1 h2.1, h2.2.1, Nat.le_trans hd2 hd1, fun hd0 => ?_, fun hS => ?_⟩
  · have hdr1 : boxDepth r1.1 = 0 := by omega
    have hb0 := hm0b.1 hdr1
    have hsq : termSize r1.1 * termSize r1.1 ≤ termSize t * termSize t :=
      Nat.mul_le_mul hs1 hs1
    have hdiv2 : termSize r1.1 * termSize r1.1 / 8 ≤ termSize t * termSize t / 8 :=
      Nat.div_le_div_right hsq
    have h2S : (2 * termSize t) * (2 * termSize t) = 4 * (termSize t * termSize t) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm (termSize t) 2, ← Nat.mul_assoc]
    have hgoal : r1.2 + r2.2 ≤ 4 * (termSize t * termSize t) := by
      rcases Nat.lt_or_ge (termSize t) 2 with hlt | hge
      · have ht1 : termSize t = 1 := by have := termSize_pos t; omega
        have hr1_1 : termSize r1.1 = 1 := by have := termSize_pos r1.1; omega
        rw [ht1] at hm0a
        rw [hr1_1] at hb0
        rw [ht1]
        omega
      · have hmul : 2 * termSize t ≤ termSize t * termSize t := Nat.mul_le_mul_right _ hge
        omega
    change r1.2 + r2.2 ≤ (2 * termSize t) * (2 * termSize t)
    rw [h2S]; exact hgoal
  · have hsq : termSize r1.1 * termSize r1.1 ≤ termSize t * termSize t :=
      Nat.mul_le_mul hs1 hs1
    have hmul9 : 9 * (termSize r1.1 * termSize r1.1) ≤ 9 * (termSize t * termSize t) :=
      Nat.mul_le_mul_left 9 hsq
    have hsp2 : 16 * spineWeight 0 r1.1 ≤
        9 * (termSize r1.1 * termSize r1.1) + 12 * termSize r1.1 + 4 := by
      simpa only [three_mul_two_sq, Nat.mul_assoc] using hsp.2
    have hsp_div : spineWeight 0 r1.1 ≤
        (9 * (termSize r1.1 * termSize r1.1) + 12 * termSize r1.1 + 4) / 16 := by
      clear hsp; omega
    have hdiv1 : (9 * (termSize r1.1 * termSize r1.1) + 12 * termSize r1.1 + 4) / 16 ≤
        (9 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 :=
      Nat.div_le_div_right (by omega)
    have hdiv2 : termSize r1.1 * termSize r1.1 / 8 ≤ termSize t * termSize t / 8 :=
      Nat.div_le_div_right hsq
    have hm0b2 := hm0b.2
    have hcomb : (termSize t * termSize t) / 2 +
        (9 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 +
        (termSize t * termSize t) / 8 ≤
        (19 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 := by omega
    have ht2_le : termSize r2.1 ≤ termSize t +
        (9 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 := by omega
    have hn0_le : r1.2 + r2.2 ≤ 2 * termSize t +
        (19 * (termSize t * termSize t) + 12 * termSize t + 4) / 16 := by omega
    simp only [normalizeDepth0]
    exact ⟨Nat.le_trans ht2_le (bound_t2_size_quadratic hS),
      Nat.le_trans hn0_le (bound_n0_quadratic hS)⟩

end Phase0bTail

/-! ## Section 1: Contraction-Rank-Independent Polynomial Normalization (`(2*S)^{2^{d+1}}`) -/

section PolyBound

/-- Exponentiated sum bound `a ^ m + b ^ m ≤ (a + b) ^ m` for `1 ≤ m`. -/
private theorem pow_add_le_of_pos (a b : Nat) :
    ∀ {m : Nat}, 1 ≤ m → a ^ m + b ^ m ≤ (a + b) ^ m
  | 0, hm => False.elim (Nat.not_succ_le_zero 0 hm)
  | 1, _ => by simp
  | k + 2, _ => by
      have ha : a ^ (k + 1) ≤ (a + b) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_add_right a b) (k + 1)
      have hb : b ^ (k + 1) ≤ (a + b) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_add_left b a) (k + 1)
      have h1 : a ^ (k + 1) * a ≤ (a + b) ^ (k + 1) * a := Nat.mul_le_mul_right a ha
      have h2 : b ^ (k + 1) * b ≤ (a + b) ^ (k + 1) * b := Nat.mul_le_mul_right b hb
      rw [Nat.pow_succ _ (k + 1), Nat.pow_succ _ (k + 1), Nat.pow_succ _ (k + 1), Nat.mul_add]
      omega

/-- Binomial lower bound `a ^ m + m * a ^ (m - 1) * b ≤ (a + b) ^ m` for `1 ≤ m`. -/
private theorem pow_add_linear_lower (a b : Nat) :
    ∀ {m : Nat}, 1 ≤ m → a ^ m + m * a ^ (m - 1) * b ≤ (a + b) ^ m
  | 0, hm => False.elim (Nat.not_succ_le_zero 0 hm)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := pow_add_linear_lower a b (m := k + 1) (Nat.le_add_left 1 k)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hpow : a ^ (k + 1) ≤ (a + b) ^ (k + 1) :=
        Nat.pow_le_pow_left (Nat.le_add_right a b) (k + 1)
      have hm1 : a ^ (k + 1) * a + (k + 1) * a ^ k * b * a ≤ (a + b) ^ (k + 1) * a := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right a ih
      have hm2 : a ^ (k + 1) * b ≤ (a + b) ^ (k + 1) * b := Nat.mul_le_mul_right b hpow
      have hmid : (k + 1) * a ^ k * b * a = (k + 1) * a ^ (k + 1) * b := by
        rw [Nat.mul_right_comm ((k + 1) * a ^ k) b a, Nat.mul_assoc (k + 1) (a ^ k) a,
          ← Nat.pow_succ a k]
      have hadd : (k + 2) * a ^ (k + 1) * b =
          (k + 1) * a ^ (k + 1) * b + a ^ (k + 1) * b := by
        rw [Nat.succ_mul, Nat.add_mul]
      have hsub : k + 2 - 1 = k + 1 := rfl
      rw [hsub, Nat.pow_succ (a + b) (k + 1), Nat.mul_add, Nat.pow_succ a (k + 1), hadd]
      omega

/-- Every term with positive `boxDepth` has `termSize ≥ 2`. -/
private theorem two_le_termSize_of_pos_boxDepth_all :
    (∀ t : LLLTerm, 1 ≤ boxDepth t → 2 ≤ termSize t) ∧
    (∀ o : Option LLLTerm, 1 ≤ boxDepthOpt o → 2 ≤ termSizeOpt o) ∧
    (∀ ts : List LLLTerm, 1 ≤ boxDepthList ts → 2 ≤ termSizeList ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ h; simp [boxDepth] at h
  · intro h; simp [boxDepth] at h
  · intro s b ihs ihb h
    simp only [boxDepth] at h
    have hs := termSize_pos s; have hb := termSize_pos b
    by_cases h1 : 1 ≤ boxDepth s
    · have := ihs h1; simp [termSize]; omega
    · have := ihb (by omega); simp [termSize]; omega
  · intro _ b ihb h; simp only [boxDepth] at h; have := ihb h; simp [termSize]; omega
  · intro f a ihf iha h
    simp only [boxDepth] at h
    have hf := termSize_pos f; have ha := termSize_pos a
    by_cases h1 : 1 ≤ boxDepth f
    · have := ihf h1; simp [termSize]; omega
    · have := iha (by omega); simp [termSize]; omega
  · intro a b iha ihb h
    simp only [boxDepth] at h
    have ha := termSize_pos a; have hb := termSize_pos b
    by_cases h1 : 1 ≤ boxDepth a
    · have := iha h1; simp [termSize]; omega
    · have := ihb (by omega); simp [termSize]; omega
  · intro s b ihs ihb h
    simp only [boxDepth] at h; have hs := termSize_pos s; have hb := termSize_pos b
    by_cases h1 : 1 ≤ boxDepth s
    · have := ihs h1; simp [termSize]; omega
    · have := ihb (by omega); simp [termSize]; omega
  · intro _ v ihv h; simp only [boxDepth] at h; have := ihv h; simp [termSize]; omega
  · intro _ v ihv h; simp only [boxDepth] at h; have := ihv h; simp [termSize]; omega
  · intro env s u₁ u₂ ihe ihs ih1 ih2 h
    simp only [boxDepth] at h; have hs := termSize_pos s; have h1 := termSize_pos u₁; have h2 := termSize_pos u₂
    by_cases he : 1 ≤ boxDepthList env
    · have := ihe he; simp [termSize]; omega
    · by_cases hsc : 1 ≤ boxDepth s
      · have := ihs hsc; simp [termSize]; omega
      · by_cases hu1 : 1 ≤ boxDepth u₁
        · have := ih1 hu1; simp [termSize]; omega
        · have := ih2 (by omega); simp [termSize]; omega
  · intro b ihb h; simp only [boxDepth] at h; have := ihb h; simp [termSize]; omega
  · intro f _ ihf h; simp only [boxDepth] at h; have := ihf h; simp [termSize]; omega
  · intro arg? b _ _ _; have := termSize_pos b; simp [termSize]; omega
  · intro args b _ _ _; have := termSize_pos b; simp [termSize]; omega
  · intro s b ihs ihb h
    simp only [boxDepth] at h; have hs := termSize_pos s; have hb := termSize_pos b
    by_cases h1 : 1 ≤ boxDepth s
    · have := ihs h1; simp [termSize]; omega
    · have := ihb (by omega); simp [termSize]; omega
  · intro s b ihs ihb h
    simp only [boxDepth] at h; have hs := termSize_pos s; have hb := termSize_pos b
    by_cases h1 : 1 ≤ boxDepth s
    · have := ihs h1; simp [termSize]; omega
    · have := ihb (by omega); simp [termSize]; omega
  · intro h; simp [boxDepthOpt] at h
  · intro t iht h; exact iht h
  · intro h; simp [boxDepthList] at h
  · intro t ts iht ihts h
    simp only [boxDepthList] at h; have ht := termSize_pos t
    by_cases h1 : 1 ≤ boxDepth t
    · have := iht h1; simp [termSizeList]; omega
    · have := ihts (by omega); simp [termSizeList]; omega

/-- At `boxDepth t = 0`, every `LLLStep` is already a `StepAt0` reduction. -/
private theorem stepAt0_of_boxDepth_zero_all :
    (∀ {t t' : LLLTerm}, LLLStep t t' → boxDepth t = 0 → StepAt0 t t') ∧
    (∀ {ts ts' : List LLLTerm}, LLLStepList ts ts' → boxDepthList ts = 0 → StepAt0List ts ts') := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b _; exact .betaUnit b rfl
  · intro ty b a h0 _; exact .betaLolli ty b a rfl h0
  · intro a b u h0 h1 _; exact .betaTensor a b u rfl h0 h1
  · intro env ty v u₁ u₂ h0 hi hc _; exact .betaOplusL env ty v u₁ u₂ rfl h0 hi hc
  · intro env ty v u₁ u₂ h0 hi hc _; exact .betaOplusR env ty v u₁ u₂ rfl h0 hi hc
  · intro b ty _; exact .betaForall b ty rfl
  · intro _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro s a b _; exact .commLetUnitWeak s a b rfl
  · intro s a b _; exact .commLetUnitCont s a b rfl
  · intro s f a _; exact .commAppWeak s f a rfl
  · intro s f a _; exact .commAppCont s f a rfl
  · intro s p b _; exact .commLetPairWeak s p b rfl
  · intro s p b _; exact .commLetPairCont s p b rfl
  · intro env s sc u₁ u₂ _; exact .commCaseSumWeak env s sc u₁ u₂ rfl
  · intro env s sc u₁ u₂ _; exact .commCaseSumCont env s sc u₁ u₂ rfl
  · intro s f ty _; exact .commTAppWeak s f ty rfl
  · intro s f ty _; exact .commTAppCont s f ty rfl
  · intro s s₁ u _; exact .commWeakWeak s s₁ u
  · intro s s₁ u _; exact .commWeakCont s s₁ u
  · intro s s₁ u _; exact .commContWeak s s₁ u
  · intro s s₁ u _; exact .commContCont s s₁ u
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetUnitL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetUnitR (ih hd.2)
  · intro _ _ _ _ ih hd; exact .stepLam (ih hd)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepAppL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepAppR (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepPairL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepPairR (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetPairL (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepLetPairR (ih hd.2)
  · intro _ _ _ _ ih hd; exact .stepInl (ih hd)
  · intro _ _ _ _ ih hd; exact .stepInr (ih hd)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseEnv (ih hd.1)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseScrut (ih hd.2.1)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseL (ih hd.2.2.1)
  · intro _ _ _ _ _ _ ih hd
    simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepCaseR (ih hd.2.2.2)
  · intro _ _ _ ih hd; exact .stepTLam (ih hd)
  · intro _ _ _ _ ih hd; exact .stepTApp (ih hd)
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ _ hd; simp [boxDepth] at hd
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepWeakenScrut (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepWeakenBody (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepContractScrut (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepth, Nat.max_eq_zero_iff] at hd; exact .stepContractBody (ih hd.2)
  · intro _ _ _ _ ih hd; simp [boxDepthList, Nat.max_eq_zero_iff] at hd; exact .head (ih hd.1)
  · intro _ _ _ _ ih hd; simp [boxDepthList, Nat.max_eq_zero_iff] at hd; exact .tail (ih hd.2)

/-- Top-level AST constructor discriminator preserved by depth-`1` box normalization. -/
def topKind : LLLTerm → Nat
  | .var _ => 0
  | .unitVal => 1
  | .letUnit _ _ => 2
  | .lam _ _ => 3
  | .app _ _ => 4
  | .pair _ _ => 5
  | .letPair _ _ => 6
  | .inl _ _ => 7
  | .inr _ _ => 8
  | .caseSum _ _ _ _ => 9
  | .tLam _ => 10
  | .tApp _ _ => 11
  | .lightProm none _ => 12
  | .lightProm (some _) _ => 16
  | .paraProm _ _ => 13
  | .weakenBang _ _ => 14
  | .contractBang _ _ => 15

private theorem topKind_eq_1 {s} (h : topKind s = 1) : s = .unitVal := by
  cases s with | unitVal => rfl | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_3 {s} (h : topKind s = 3) : ∃ A b, s = .lam A b := by
  cases s with
  | lam _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_5 {s} (h : topKind s = 5) : ∃ a b, s = .pair a b := by
  cases s with
  | pair _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_7 {s} (h : topKind s = 7) : ∃ A v, s = .inl A v := by
  cases s with
  | inl _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_8 {s} (h : topKind s = 8) : ∃ A v, s = .inr A v := by
  cases s with
  | inr _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_10 {s} (h : topKind s = 10) : ∃ b, s = .tLam b := by
  cases s with
  | tLam _ => exact ⟨_, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_12 {s} (h : topKind s = 12) : ∃ b, s = .lightProm none b := by
  cases s with
  | lightProm o _ => (cases o with | none => exact ⟨_, rfl⟩ | some _ => simp [topKind] at h)
  | _ => simp [topKind] at h
private theorem topKind_eq_14 {s} (h : topKind s = 14) : ∃ a b, s = .weakenBang a b := by
  cases s with
  | weakenBang _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_15 {s} (h : topKind s = 15) : ∃ a b, s = .contractBang a b := by
  cases s with
  | contractBang _ _ => exact ⟨_, _, rfl⟩
  | lightProm o _ => (cases o <;> simp [topKind] at h) | _ => simp [topKind] at h
private theorem topKind_eq_16 {s} (h : topKind s = 16) : ∃ a b, s = .lightProm (some a) b := by
  cases s with
  | lightProm o _ => (cases o with | none => simp [topKind] at h | some _ => exact ⟨_, _, rfl⟩)
  | _ => simp [topKind] at h

/-- Element-wise `topKind` preservation relation for lists of terms. -/
private inductive TopKindList : List LLLTerm → List LLLTerm → Prop where
  | nil : TopKindList [] []
  | cons {x y : LLLTerm} {xs ys : List LLLTerm} :
      topKind y = topKind x → TopKindList xs ys → TopKindList (x :: xs) (y :: ys)

/-- Extract source index and `topKind` equality when a target list splits around `y`. -/
private theorem topKindList_split : ∀ {xs ys : List LLLTerm}, TopKindList xs ys →
    ∀ (vs₁ vs₂ : List LLLTerm) (y : LLLTerm), ys = vs₁ ++ y :: vs₂ →
    ∃ (i : Nat) (hi : i < xs.length), topKind y = topKind (xs[i]'hi)
  | [], [], .nil, vs₁, _, _, h => by cases vs₁ <;> cases h
  | _ :: _, _ :: _, .cons hk _, [], _, y, h => by
      injection h with h1 _; subst h1
      exact ⟨0, Nat.zero_lt_succ _, hk⟩
  | _ :: xs, _ :: ys, .cons _ hrest, _ :: vs₁, vs₂, y, h => by
      injection h with _ h2
      obtain ⟨i, hi, hki⟩ := topKindList_split hrest vs₁ vs₂ y h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, hki⟩

/-- Split a list at valid index `i`. -/
private theorem list_split_at : ∀ (xs : List LLLTerm) (i : Nat) (hi : i < xs.length),
    xs = xs.take i ++ xs[i]'hi :: xs.drop (i + 1)
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
      simp only [List.take, List.drop, List.getElem_cons_succ]
      exact congrArg (x :: ·) (list_split_at xs i (Nat.lt_of_succ_lt_succ hi))

/-- Public linear slot weight for `occCount` bounds on `HasLLLType`. -/
def lllSlotWt : Option (Option LLLTy) → Nat
  | some (some _) => 1
  | _ => 0

private theorem lllSlotWt_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) (x : Nat) :
    lllSlotWt (Γ₁[x]?) + lllSlotWt (Γ₂[x]?) = lllSlotWt (Γ[x]?) := by
  induction hsp generalizing x with
  | nil => simp [lllSlotWt]
  | cons he _ ih => cases x with
    | zero => cases he <;> simp [lllSlotWt]
    | succ n => simpa using ih n

private theorem getElem?_some_lt_pb {α : Type _} :
    ∀ {xs : List α} {i : Nat} {a : α}, xs[i]? = some a → i < xs.length
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (getElem?_some_lt_pb (xs := xs) h)

/-- Transparent choice-free `occCount` linearity + `closedAt` invariant for `HasLLLType`. -/
theorem hasLLLType_occ_closed :
    (∀ {Γ t A}, HasLLLType Γ t A →
      (∀ x, occCount x t ≤ lllSlotWt (Γ[x]?)) ∧ closedAt Γ.length t = true) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As →
      (∀ x, occCountList x ts ≤ lllSlotWt (Γ[x]?)) ∧ closedAtList Γ.length ts = true) := by
  have hsplit : ∀ {Γ₁ Γ₂ Γ : LinCtx} {c₁ c₂ : Nat → Nat}, CtxSplit Γ₁ Γ₂ Γ →
      (∀ x, c₁ x ≤ lllSlotWt (Γ₁[x]?)) → (∀ x, c₂ x ≤ lllSlotWt (Γ₂[x]?)) →
      ∀ x, c₁ x + c₂ x ≤ lllSlotWt (Γ[x]?) := by
    intro Γ₁ Γ₂ Γ c₁ c₂ hsp h1 h2 x
    have := h1 x; have := h2 x; have := lllSlotWt_split hsp x; omega
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi
    refine ⟨fun x => ?_, by simp [closedAt, getElem?_some_lt_pb hi]⟩
    by_cases hx : x = i
    · subst hx; simp [occCount, hi, lllSlotWt]
    · simp [occCount, beq_false_of_ne hx]
  · intro Γ; exact ⟨fun _ => by simp [occCount], rfl⟩
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    exact ⟨hsplit hsp ihs₁ ihb₁, by simp [closedAt, hsp.length_eq.1 ▸ ihs₂, hsp.length_eq.2 ▸ ihb₂]⟩
  · intro Γ A B b _ ⟨ihb₁, ihb₂⟩
    exact ⟨fun x => by simpa [occCount, lllSlotWt] using ihb₁ (x + 1), by simpa [closedAt] using ihb₂⟩
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ⟨ihf₁, ihf₂⟩ ⟨iha₁, iha₂⟩
    exact ⟨hsplit hsp ihf₁ iha₁, by simp [closedAt, hsp.length_eq.1 ▸ ihf₂, hsp.length_eq.2 ▸ iha₂]⟩
  · intro Γ₁ Γ₂ Γ A B a b hsp _ _ ⟨iha₁, iha₂⟩ ⟨ihb₁, ihb₂⟩
    exact ⟨hsplit hsp iha₁ ihb₁, by simp [closedAt, hsp.length_eq.1 ▸ iha₂, hsp.length_eq.2 ▸ ihb₂]⟩
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, by simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs₂, by simpa [hl.2] using ihb₂⟩⟩
    have := ihs₁ x; have hb := ihb₁ (x + 2); simp only [List.getElem?_cons_succ] at hb
    have := lllSlotWt_split hsp x; simp [occCount]; omega
  · intro Γ A B v _ h; exact h
  · intro Γ A B v _ h; exact h
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp _ _ _ _ ⟨ihe₁, ihe₂⟩ ⟨ihs₁, ihs₂⟩ _ _
    exact ⟨fun x => by simpa [occCount, Nat.add_comm] using hsplit hsp ihs₁ ihe₁ x,
      by simp [closedAt, hsp.length_eq.2 ▸ ihe₂, hsp.length_eq.1 ▸ ihs₂]⟩
  · intro Γ A b _ ⟨ihb₁, ihb₂⟩
    refine ⟨fun x => ?_, by simpa [closedAt, ctxTyRename] using ihb₂⟩
    have h := ihb₁ x
    simp only [ctxTyRename, List.getElem?_map, lllSlotWt] at h ⊢
    cases hΓ : Γ[x]? with
    | none => simpa [occCount, hΓ] using h
    | some o => cases o <;> simpa [occCount, hΓ] using h
  · intro Γ A B f _ h; exact h
  · intro Γ A b _ _; exact ⟨fun _ => by simp [occCount, occCountOpt], rfl⟩
  · intro Γ A B s b _ _ ⟨ihs₁, ihs₂⟩ _; exact ⟨ihs₁, ihs₂⟩
  · intro Γ Bs C args b _ _ ⟨iha₁, iha₂⟩ _; exact ⟨iha₁, iha₂⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    exact ⟨hsplit hsp ihs₁ ihb₁, by simp [closedAt, hsp.length_eq.1 ▸ ihs₂, hsp.length_eq.2 ▸ ihb₂]⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp _ _ ⟨ihs₁, ihs₂⟩ ⟨ihb₁, ihb₂⟩
    have hl := hsp.length_eq
    refine ⟨fun x => ?_, by simp only [closedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs₂, by simpa [hl.2] using ihb₂⟩⟩
    have := ihs₁ x; have hb := ihb₁ (x + 2); simp only [List.getElem?_cons_succ] at hb
    have := lllSlotWt_split hsp x; simp [occCount]; omega
  · intro Γ; exact ⟨fun _ => by simp [occCountList], rfl⟩
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ ⟨iht₁, iht₂⟩ ⟨ihts₁, ihts₂⟩
    exact ⟨hsplit hsp iht₁ ihts₁,
      by simp [closedAtList, hsp.length_eq.1 ▸ iht₂, hsp.length_eq.2 ▸ ihts₂]⟩

private theorem lightProm0_inner_wf : ∀ {Γ : LinCtx} {b' : LLLTerm} {T : LLLTy},
    HasLLLType Γ (.lightProm none b') T → closedAt 0 b' = true
  | _, _, _, .lightProm0 hb' => (hasLLLType_occ_closed.1 hb').2

private theorem betaOplus_occ_of_typed {Bs : List LLLTy} {env : List LLLTerm} {A : LLLTy} {u : LLLTerm}
    {C : LLLTy} (hlen : Bs.length = env.length) (hu : HasLLLType (some A :: Bs.map some) u C) :
    occCount 0 u ≤ 1 ∧ (∀ i, i < env.length → occCount (i + 1) u ≤ 1) ∧ closedAt (env.length + 1) u = true := by
  have hc := hasLLLType_occ_closed.1 hu
  refine ⟨by simpa [lllSlotWt] using hc.1 0, ?_, by simpa [hlen] using hc.2⟩
  intro i hi; have hg := List.getElem?_eq_getElem (by simp [hlen, hi] : i < (Bs.map some).length)
  simp only [List.getElem_map] at hg; simpa [hg, lllSlotWt] using hc.1 (i + 1)

private theorem lightProm1_inner_wf : ∀ {Γ : LinCtx} {s' b' : LLLTerm} {T : LLLTy},
    HasLLLType Γ (.lightProm (some s') b') T → occCount 0 b' ≤ 1 ∧ closedAt 1 b' = true
  | _, _, _, _, .lightProm1 _ hb' =>
      let h := hasLLLType_occ_closed.1 hb'
      ⟨by simpa [lllSlotWt] using h.1 0, h.2⟩

private theorem paraProm_inner_wf : ∀ {Γ : LinCtx} {iargs : List LLLTerm} {ib : LLLTerm} {T : LLLTy},
    HasLLLType Γ (.paraProm iargs ib) T →
    (∀ k < iargs.length, occCount k ib ≤ 1) ∧ closedAt iargs.length ib = true
  | _, iargs, _, _, @HasLLLType.paraProm _ Bs _ _ _ hiargs hib => by
      have hlen_i : (List.map (fun p : Bool × LLLTy => some p.2) Bs).length = iargs.length := by
        have hl := hiargs.length_eq; simp only [List.length_map] at hl ⊢; exact hl.symm
      have h := hasLLLType_occ_closed.1 hib
      refine ⟨fun k hk => ?_, by simpa [hlen_i] using h.2⟩
      have hk' : k < (List.map (fun p : Bool × LLLTy => some p.2) Bs).length := by omega
      have ht := h.1 k
      have hget := List.getElem?_eq_getElem hk'
      simp only [List.getElem_map] at hget
      simpa [hget, lllSlotWt] using ht

mutual
  /-- Sum of `(2 * termSize b₀) ^ m` across every top-level depth-`1` `!`/`§` box body `b₀`. -/
  def sumBox1Pow (m : Nat) : LLLTerm → Nat
    | .var _ => 0
    | .unitVal => 0
    | .letUnit s b => sumBox1Pow m s + sumBox1Pow m b
    | .lam _ b => sumBox1Pow m b
    | .app f a => sumBox1Pow m f + sumBox1Pow m a
    | .pair a b => sumBox1Pow m a + sumBox1Pow m b
    | .letPair s b => sumBox1Pow m s + sumBox1Pow m b
    | .inl _ v => sumBox1Pow m v
    | .inr _ v => sumBox1Pow m v
    | .caseSum env s u₁ u₂ =>
        sumBox1PowList m env + sumBox1Pow m s + sumBox1Pow m u₁ + sumBox1Pow m u₂
    | .tLam b => sumBox1Pow m b
    | .tApp f _ => sumBox1Pow m f
    | .lightProm arg? b₀ => sumBox1PowOpt m arg? + (2 * termSize b₀) ^ m
    | .paraProm args b₀ => sumBox1PowList m args + (2 * termSize b₀) ^ m
    | .weakenBang s b => sumBox1Pow m s + sumBox1Pow m b
    | .contractBang s b => sumBox1Pow m s + sumBox1Pow m b

  /-- Optional subterm version of `sumBox1Pow`. -/
  def sumBox1PowOpt (m : Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => sumBox1Pow m t

  /-- List version of `sumBox1Pow`. -/
  def sumBox1PowList (m : Nat) : List LLLTerm → Nat
    | [] => 0
    | t :: ts => sumBox1Pow m t + sumBox1PowList m ts
end

private theorem pow_add_le_of_sum {x y a b c m : Nat} (hm : 1 ≤ m)
    (hx : x ≤ (2 * a) ^ m) (hy : y ≤ (2 * b) ^ m) (hsum : a + b ≤ c) : x + y ≤ (2 * c) ^ m := by
  have hp := pow_add_le_of_pos (2 * a) (2 * b) hm
  have hm2 : (2 * a + 2 * b) ^ m ≤ (2 * c) ^ m := Nat.pow_le_pow_left (by omega) m
  omega

mutual
  /-- Superadditivity bound `sumBox1Pow m t ≤ (2 * termSize t) ^ m` for `1 ≤ m`. -/
  theorem sumBox1Pow_le (m : Nat) (hm : 1 ≤ m) :
      ∀ t : LLLTerm, sumBox1Pow m t ≤ (2 * termSize t) ^ m
    | .var _ | .unitVal => Nat.zero_le _
    | .letUnit s b | .pair s b | .letPair s b =>
        pow_add_le_of_sum hm (sumBox1Pow_le m hm s) (sumBox1Pow_le m hm b) (by simp only [termSize]; omega)
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ =>
        Nat.le_trans (sumBox1Pow_le m hm b) (Nat.pow_le_pow_left (by simp only [termSize]; omega) m)
    | .app f a => pow_add_le_of_sum hm (sumBox1Pow_le m hm f) (sumBox1Pow_le m hm a) (by simp only [termSize]; omega)
    | .caseSum env s u₁ u₂ => by
        have h1 := pow_add_le_of_pos (2 * termSizeList env) (2 * termSize s) hm
        have h2 := pow_add_le_of_pos (2 * termSize u₁) (2 * termSize u₂) hm
        have he := sumBox1PowList_le m hm env; have hs := sumBox1Pow_le m hm s
        have hu1 := sumBox1Pow_le m hm u₁; have hu2 := sumBox1Pow_le m hm u₂
        have hp := pow_add_le_of_pos (2 * termSizeList env + 2 * termSize s) (2 * termSize u₁ + 2 * termSize u₂) hm
        have hm2 : (2 * termSizeList env + 2 * termSize s + (2 * termSize u₁ + 2 * termSize u₂)) ^ m ≤
            (2 * termSize (.caseSum env s u₁ u₂)) ^ m := Nat.pow_le_pow_left (by simp only [termSize]; omega) m
        simp only [sumBox1Pow]; omega
    | .lightProm arg? b₀ =>
        pow_add_le_of_sum hm (sumBox1PowOpt_le m hm arg?) (Nat.le_refl _) (by simp only [termSize]; omega)
    | .paraProm args b₀ =>
        pow_add_le_of_sum hm (sumBox1PowList_le m hm args) (Nat.le_refl _) (by simp only [termSize]; omega)
    | .weakenBang s b =>
        pow_add_le_of_sum hm (sumBox1Pow_le m hm s) (sumBox1Pow_le m hm b) (by simp only [termSize]; omega)
    | .contractBang s b =>
        pow_add_le_of_sum hm (sumBox1Pow_le m hm s) (sumBox1Pow_le m hm b) (by simp only [termSize]; omega)

  /-- Optional subterm version of `sumBox1Pow_le`. -/
  theorem sumBox1PowOpt_le (m : Nat) (hm : 1 ≤ m) :
      ∀ o : Option LLLTerm, sumBox1PowOpt m o ≤ (2 * termSizeOpt o) ^ m
    | none => Nat.zero_le _
    | some t => sumBox1Pow_le m hm t

  /-- List version of `sumBox1Pow_le`. -/
  theorem sumBox1PowList_le (m : Nat) (hm : 1 ≤ m) :
      ∀ ts : List LLLTerm, sumBox1PowList m ts ≤ (2 * termSizeList ts) ^ m
    | [] => Nat.zero_le _
    | t :: ts =>
        pow_add_le_of_sum hm (sumBox1Pow_le m hm t) (sumBox1PowList_le m hm ts)
          (by simp only [termSizeList]; omega)
end

/-- Split an element out of a `HasLLLTypeList` derivation at index `i`. -/
private theorem hasLLLTypeList_getElem :
    ∀ {Γ : LinCtx} {ts : List LLLTerm} {As : List LLLTy} (hts : HasLLLTypeList Γ ts As)
      {i : Nat} (hi : i < ts.length),
      ∃ Γᵢ, HasLLLType Γᵢ (ts[i]'hi) (As[i]'(by rw [← hts.length_eq]; exact hi))
  | _, _ :: _, _ :: _, .cons _ ht _, 0, _ => ⟨_, ht⟩
  | _, _ :: _, _ :: _, .cons _ _ hts, _ + 1, hi =>
      hasLLLTypeList_getElem hts (Nat.lt_of_succ_lt_succ hi)

/-- Extract a `StepAt0` reduction when an element of `paraProm args b₀` is `.lightProm`/`.paraProm`
in a well-typed `paraProm` derivation. -/
private theorem paraProm_stepAt0_of_elem {Γ : LinCtx} {Bs : List (Bool × LLLTy)} {C : LLLTy}
    {args : List LLLTerm} {b₀ : LLLTerm}
    (hargs : HasLLLTypeList Γ args (Bs.map paraOuterTy))
    (hb : HasLLLType (Bs.map (fun p => some p.2)) b₀ C)
    {i : Nat} (hi : i < args.length)
    (hbox : topKind (args[i]'hi) = 12 ∨ topKind (args[i]'hi) = 16 ∨ topKind (args[i]'hi) = 13) :
    ∃ z, StepAt0 (.paraProm args b₀) z := by
  have hlenBs : Bs.length = args.length := by
    have h := hargs.length_eq; simp only [List.length_map] at h; exact h.symm
  have hocc : ∀ k, k < args.length → occCount k b₀ ≤ 1 := by
    intro k hk
    have hk_map : k < (Bs.map (fun p => some p.2)).length := by simp [hlenBs, hk]
    have ht := (hasLLLType_occ_closed.1 hb).1 k
    have hget := List.getElem?_eq_getElem hk_map
    simp only [List.getElem_map] at hget
    simpa [hget, lllSlotWt] using ht
  have htake : args = args.take i ++ args[i]'hi :: args.drop (i + 1) :=
    list_split_at args i hi
  have hlen_take : (args.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  obtain ⟨Γᵢ, hxi⟩ := hasLLLTypeList_getElem hargs hi
  cases hx : args[i]'hi with
  | lightProm o b' =>
      cases o with
      | none =>
          have hcl' : closedAt 0 b' = true := lightProm0_inner_wf (hx ▸ hxi)
          rw [htake, hx]
          exact ⟨_, by
            simpa only [List.append_assoc, List.singleton_append] using
              (Step0.betaParaLight0 (args.take i) (args.drop (i + 1)) b' b₀
                (by rw [hlen_take]; exact hocc i hi) hcl' : StepAt0 _ _)⟩
      | some s' =>
          have hb'_spec := lightProm1_inner_wf (hx ▸ hxi)
          rw [htake, hx]
          exact ⟨_, by
            simpa only [List.append_assoc, List.singleton_append] using
              (Step0.betaParaLight1 (args.take i) (args.drop (i + 1)) s' b' b₀
                (by rw [hlen_take]; exact hocc i hi) hb'_spec.1 hb'_spec.2 : StepAt0 _ _)⟩
  | paraProm iargs ib =>
      have hib_spec := paraProm_inner_wf (hx ▸ hxi)
      rw [htake, hx]
      exact ⟨_, by
        simpa only [List.append_assoc, List.singleton_append] using
          (Step0.betaParaPara (args.take i) (args.drop (i + 1)) iargs ib b₀
            (by rw [hlen_take]; exact hocc i hi) hib_spec.1 hib_spec.2 : StepAt0 _ _)⟩
  | _ => simp [hx, topKind] at hbox

/-- Inductive depth-`1` box normalization step given an inductive bound at box depth `≤ d`. -/
private theorem normalizeBoxes_from_depth0 (d : Nat)
    (ih : ∀ {Γ' : LinCtx} {u : LLLTerm} {B : LLLTy},
      HasLLLType Γ' u B → boxDepth u ≤ d →
      ∃ nf m, LLLSteps u m nf ∧ NormalForm LLLStep nf ∧ m ≤ (2 * termSize u) ^ (2 ^ (d + 1))) :
    (∀ {Γ : LinCtx} {u : LLLTerm} {A : LLLTy},
      HasLLLType Γ u A → NormalForm StepAt0 u → boxDepth u ≤ d + 1 →
      ∃ nf m, LLLSteps u m nf ∧ NormalForm LLLStep nf ∧ topKind nf = topKind u ∧
        m ≤ sumBox1Pow (2 ^ (d + 1)) u) ∧
    (∀ {Γ : LinCtx} {us : List LLLTerm} {As : List LLLTy},
      HasLLLTypeList Γ us As → NormalForm StepAt0List us → boxDepthList us ≤ d + 1 →
      ∃ nfs m, LLLStepsList us m nfs ∧ NormalForm LLLStepList nfs ∧
        TopKindList us nfs ∧
        m ≤ sumBox1PowList (2 ^ (d + 1)) us) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi _ _; exact ⟨.var i, 0, .refl _, (fun z hs => by cases hs), rfl, Nat.zero_le _⟩
  · intro Γ _ _; exact ⟨.unitVal, 0, .refl _, (fun z hs => by cases hs), rfl, Nat.zero_le _⟩
  · intro Γ₁ Γ₂ Γ s b C hsp hs hb ihs ihb hnf hd
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨s', m₁, hr₁, hns', hks, hm₁⟩ := ihs (fun z h => hnf _ (.stepLetUnitL h)) hd.1
    obtain ⟨b', m₂, hr₂, hnb', hkb, hm₂⟩ := ihb (fun z h => hnf _ (.stepLetUnitR h)) hd.2
    refine ⟨.letUnit s' b', m₁ + m₂, lllSteps_trans (lllSteps_letUnitL hr₁) (lllSteps_letUnitR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    cases hstep with
    | betaUnit _ => rcases topKind_eq_1 (by simpa [topKind] using hks.symm) with rfl; exact hnf b (.betaUnit b rfl)
    | commLetUnitWeak s₀ s₁ _ =>
        obtain ⟨a, c, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetUnitWeak a c b rfl)
    | commLetUnitCont s₀ s₁ _ =>
        obtain ⟨a, c, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetUnitCont a c b rfl)
    | stepLetUnitL h => exact hns' _ h
    | stepLetUnitR h => exact hnb' _ h
  · intro Γ A B b hb ihb hnf hd
    simp only [boxDepth] at hd
    obtain ⟨b', m, hr, hnb', _, hm⟩ := ihb (fun z h => hnf _ (.stepLam h)) hd
    exact ⟨.lam A b', m, lllSteps_lam hr, fun z hs => by cases hs with | stepLam h => exact hnb' _ h, rfl, hm⟩
  · intro Γ₁ Γ₂ Γ A B f a hsp hf ha ihf iha hnf hd
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨f', m₁, hr₁, hnf', hkf, hm₁⟩ := ihf (fun z h => hnf _ (.stepAppL h)) hd.1
    obtain ⟨a', m₂, hr₂, hna', _, hm₂⟩ := iha (fun z h => hnf _ (.stepAppR h)) hd.2
    refine ⟨.app f' a', m₁ + m₂, lllSteps_trans (lllSteps_appL hr₁) (lllSteps_appR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    cases hstep with
    | betaLolli _ body _ _ =>
        obtain ⟨ty₀, b₀, rfl⟩ := topKind_eq_3 (by simpa [topKind] using hkf.symm)
        cases hf with | lolliI hb₀ =>
        exact hnf _ (.betaLolli A b₀ a rfl (by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb₀).1 0))
    | commAppWeak s₀ f₀ _ =>
        obtain ⟨s₀, f₀, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commAppWeak s₀ f₀ a rfl)
    | commAppCont s₀ f₀ _ =>
        obtain ⟨s₀, f₀, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commAppCont s₀ f₀ a rfl)
    | stepAppL h => exact hnf' _ h
    | stepAppR h => exact hna' _ h
  · intro Γ₁ Γ₂ Γ A B a b hsp ha hb iha ihb hnf hd
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨a', m₁, hr₁, hna', _, hm₁⟩ := iha (fun z h => hnf _ (.stepPairL h)) hd.1
    obtain ⟨b', m₂, hr₂, hnb', _, hm₂⟩ := ihb (fun z h => hnf _ (.stepPairR h)) hd.2
    refine ⟨.pair a' b', m₁ + m₂, lllSteps_trans (lllSteps_pairL hr₁) (lllSteps_pairR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    cases hstep with | stepPairL h => exact hna' _ h | stepPairR h => exact hnb' _ h
  · intro Γ₁ Γ₂ Γ A B C s b hsp hs hb ihs ihb hnf hd
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨s', m₁, hr₁, hns', hks, hm₁⟩ := ihs (fun z h => hnf _ (.stepLetPairL h)) hd.1
    obtain ⟨b', m₂, hr₂, hnb', _, hm₂⟩ := ihb (fun z h => hnf _ (.stepLetPairR h)) hd.2
    refine ⟨.letPair s' b', m₁ + m₂, lllSteps_trans (lllSteps_letPairL hr₁) (lllSteps_letPairR hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    cases hstep with
    | betaTensor x y _ _ _ =>
        obtain ⟨p₁, p₂, rfl⟩ := topKind_eq_5 (by simpa [topKind] using hks.symm)
        have h0 : occCount 0 b ≤ 1 := by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 0
        have h1 : occCount 1 b ≤ 1 := by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb).1 1
        exact hnf _ (.betaTensor p₁ p₂ b rfl h0 h1)
    | commLetPairWeak s₀ p₀ _ =>
        obtain ⟨s₀, p₀, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetPairWeak s₀ p₀ b rfl)
    | commLetPairCont s₀ p₀ _ =>
        obtain ⟨s₀, p₀, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commLetPairCont s₀ p₀ b rfl)
    | stepLetPairL h => exact hns' _ h
    | stepLetPairR h => exact hnb' _ h
  · intro Γ A B v hv ihv hnf hd
    obtain ⟨v', m, hr, hnv', _, hm⟩ := ihv (fun z h => hnf _ (.stepInl h)) hd
    exact ⟨.inl B v', m, lllSteps_inl hr, fun z hs => by cases hs with | stepInl h => exact hnv' _ h, rfl, hm⟩
  · intro Γ A B v hv ihv hnf hd
    obtain ⟨v', m, hr, hnv', _, hm⟩ := ihv (fun z h => hnf _ (.stepInr h)) hd
    exact ⟨.inr A v', m, lllSteps_inr hr, fun z hs => by cases hs with | stepInr h => exact hnv' _ h, rfl, hm⟩
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp henv hs hu₁ hu₂ ihe ihs ih1 ih2 hnf hd
    have hnfe : NormalForm StepAt0List env := fun z h => hnf _ (.stepCaseEnv h)
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepCaseScrut h)
    have hnf1 : NormalForm StepAt0 u₁ := fun z h => hnf _ (.stepCaseL h)
    have hnf2 : NormalForm StepAt0 u₂ := fun z h => hnf _ (.stepCaseR h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨env', me, hre, hne', _, hme⟩ := ihe hnfe hd.1.1
    obtain ⟨s', ms, hrs, hns', hks, hms⟩ := ihs hnfs hd.1.2
    obtain ⟨u₁', m1, hr1, hn1', _, hm1⟩ := ih1 hnf1 hd.2.1
    obtain ⟨u₂', m2, hr2, hn2', _, hm2⟩ := ih2 hnf2 hd.2.2
    refine ⟨.caseSum env' s' u₁' u₂', me + ms + (m1 + m2),
      lllSteps_trans (lllSteps_trans (lllSteps_caseEnv hre) (lllSteps_caseScrut hrs))
        (lllSteps_trans (lllSteps_caseL hr1) (lllSteps_caseR hr2)),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    have hlenBs : Bs.length = env.length := by
      have h := henv.length_eq; exact h.symm
    cases hstep with
    | betaOplusL _ ty v _ _ _ _ _ =>
        obtain ⟨ty₀, v₀, rfl⟩ := topKind_eq_7 (by simpa [topKind] using hks.symm)
        obtain ⟨h0, hi, hc⟩ := betaOplus_occ_of_typed hlenBs hu₁
        exact hnf _ (.betaOplusL env ty₀ v₀ u₁ u₂ rfl h0 hi hc)
    | betaOplusR _ ty v _ _ _ _ _ =>
        obtain ⟨ty₀, v₀, rfl⟩ := topKind_eq_8 (by simpa [topKind] using hks.symm)
        obtain ⟨h0, hi, hc⟩ := betaOplus_occ_of_typed hlenBs hu₂
        exact hnf _ (.betaOplusR env ty₀ v₀ u₁ u₂ rfl h0 hi hc)
    | commCaseSumWeak _ s₀ sc _ _ =>
        obtain ⟨s₀, sc, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commCaseSumWeak env s₀ sc u₁ u₂ rfl)
    | commCaseSumCont _ s₀ sc _ _ =>
        obtain ⟨s₀, sc, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commCaseSumCont env s₀ sc u₁ u₂ rfl)
    | stepCaseEnv h => exact hne' _ h
    | stepCaseScrut h => exact hns' _ h
    | stepCaseL h => exact hn1' _ h
    | stepCaseR h => exact hn2' _ h
  · intro Γ A b hb ihb hnf hd
    have hnfb : NormalForm StepAt0 b := fun z h => hnf _ (.stepTLam h)
    obtain ⟨b', m, hr, hnb', _, hm⟩ := ihb hnfb hd
    refine ⟨.tLam b', m, lllSteps_tLam hr, fun z hs => ?_, rfl, hm⟩
    cases hs with | stepTLam h => exact hnb' _ h
  · intro Γ A B f hf ihf hnf hd
    have hnff : NormalForm StepAt0 f := fun z h => hnf _ (.stepTApp h)
    obtain ⟨f', m, hr, hnf', hkf, hm⟩ := ihf hnff hd
    refine ⟨.tApp f' B, m, lllSteps_tApp hr, fun z hs => ?_, rfl, hm⟩
    cases hs with
    | betaForall _ _ =>
        obtain ⟨b₀, rfl⟩ := topKind_eq_10 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.betaForall b₀ B rfl)
    | commTAppWeak s₀ f₀ _ =>
        obtain ⟨s₀, f₀, rfl⟩ := topKind_eq_14 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commTAppWeak s₀ f₀ B rfl)
    | commTAppCont s₀ f₀ _ =>
        obtain ⟨s₀, f₀, rfl⟩ := topKind_eq_15 (by simpa [topKind] using hkf.symm)
        exact hnf _ (.commTAppCont s₀ f₀ B rfl)
    | stepTApp h => exact hnf' _ h
  · intro Γ A b hb _ hnf hd
    simp only [boxDepth, boxDepthOpt, Nat.max_le] at hd
    obtain ⟨b', mb, hrb, hnb', hm_b⟩ := ih hb (by omega)
    refine ⟨.lightProm none b', mb, lllSteps_lightPromBody hrb, fun z hs => ?_, rfl,
      by simp [sumBox1Pow, sumBox1PowOpt]; exact hm_b⟩
    cases hs with | stepLightPromBody h => exact hnb' _ h
  · intro Γ A B s b hs hb ihs _ hnf hd
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepLightPromArg h)
    simp only [boxDepth, boxDepthOpt, Nat.max_le] at hd
    obtain ⟨s', ms, hrs, hns', hks, hms⟩ := ihs hnfs hd.1
    obtain ⟨b', mb, hrb, hnb', hm_b⟩ := ih hb (by omega)
    refine ⟨.lightProm (some s') b', ms + mb,
      lllSteps_trans (lllSteps_lightPromArg hrs) (lllSteps_lightPromBody hrb),
      fun z hstep => ?_, rfl, by simp [sumBox1Pow, sumBox1PowOpt]; omega⟩
    cases hstep with
    | betaLightLight0 b₀ _ _ _ _ =>
        obtain ⟨b₀', rfl⟩ := topKind_eq_12 (by simpa [topKind] using hks.symm)
        have hc0' : closedAt 0 b₀' = true := lightProm0_inner_wf hs
        have hb_sp := hasLLLType_occ_closed.1 hb
        exact hnf _ (.betaLightLight0 b₀' b (by simpa [lllSlotWt] using hb_sp.1 0) hb_sp.2 hc0')
    | betaLightLight1 s₀ b₀ _ _ _ _ _ =>
        obtain ⟨s₀', b₀', rfl⟩ := topKind_eq_16 (by simpa [topKind] using hks.symm)
        have hc' := lightProm1_inner_wf hs
        have hb_sp := hasLLLType_occ_closed.1 hb
        exact hnf _ (.betaLightLight1 s₀' b₀' b (by simpa [lllSlotWt] using hb_sp.1 0) hb_sp.2 hc'.1 hc'.2)
    | stepLightPromArg h => exact hns' _ h
    | stepLightPromBody h => exact hnb' _ h
  · intro Γ Bs C args b hargs hb iha _ hnf hd
    have hnfa : NormalForm StepAt0List args := fun z h => hnf _ (.stepParaPromArgs h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨args', ma, hra, hna', hka, hma⟩ := iha hnfa hd.1
    obtain ⟨b', mb, hrb, hnb', hmb⟩ := ih hb (by omega)
    refine ⟨.paraProm args' b', ma + mb,
      lllSteps_trans (lllSteps_paraPromArgs hra) (lllSteps_paraPromBody hrb),
      fun z hstep => ?_, rfl, by simp [sumBox1Pow]; omega⟩
    cases hstep with
    | betaParaLight0 vs₁ vs₂ b₀ _ _ _ =>
        obtain ⟨i, hi, hki⟩ := topKindList_split hka vs₁ vs₂ (.lightProm none b₀) (by simp)
        obtain ⟨z, hz⟩ := paraProm_stepAt0_of_elem hargs hb hi (Or.inl (by simpa [topKind] using hki.symm))
        exact hnf z hz
    | betaParaLight1 vs₁ vs₂ s₀ b₀ _ _ _ _ =>
        obtain ⟨i, hi, hki⟩ := topKindList_split hka vs₁ vs₂ (.lightProm (some s₀) b₀) (by simp)
        obtain ⟨z, hz⟩ := paraProm_stepAt0_of_elem hargs hb hi (Or.inr (Or.inl (by simpa [topKind] using hki.symm)))
        exact hnf z hz
    | betaParaPara vs₁ vs₂ iargs b₀ _ _ _ _ =>
        obtain ⟨i, hi, hki⟩ := topKindList_split hka vs₁ vs₂ (.paraProm iargs b₀) (by simp)
        obtain ⟨z, hz⟩ := paraProm_stepAt0_of_elem hargs hb hi (Or.inr (Or.inr (by simpa [topKind] using hki.symm)))
        exact hnf z hz
    | stepParaPromArgs h => exact hna' _ h
    | stepParaPromBody h => exact hnb' _ h
  · intro Γ₁ Γ₂ Γ A C s b hsp hs hb ihs ihb hnf hd
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepWeakenScrut h)
    have hnfb : NormalForm StepAt0 b := fun z h => hnf _ (.stepWeakenBody h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨s', m₁, hr₁, hns', hks, hm₁⟩ := ihs hnfs hd.1
    obtain ⟨b', m₂, hr₂, hnb', _, hm₂⟩ := ihb hnfb hd.2
    refine ⟨.weakenBang s' b', m₁ + m₂,
      lllSteps_trans (lllSteps_weakenScrut hr₁) (lllSteps_weakenBody hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    cases hstep with
    | betaWeaken0 b₀ _ =>
        obtain ⟨b₀', rfl⟩ := topKind_eq_12 (by simpa [topKind] using hks.symm)
        exact hnf _ (.betaWeaken0 b₀' b)
    | betaWeaken1 s₀ b₀ _ =>
        obtain ⟨s₀', b₀', rfl⟩ := topKind_eq_16 (by simpa [topKind] using hks.symm)
        exact hnf _ (.betaWeaken1 s₀' b₀' b)
    | commWeakWeak s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commWeakWeak s₀' s₁' b)
    | commWeakCont s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commWeakCont s₀' s₁' b)
    | stepWeakenScrut h => exact hns' _ h
    | stepWeakenBody h => exact hnb' _ h
  · intro Γ₁ Γ₂ Γ A C s b hsp hs hb ihs ihb hnf hd
    have hnfs : NormalForm StepAt0 s := fun z h => hnf _ (.stepContractScrut h)
    have hnfb : NormalForm StepAt0 b := fun z h => hnf _ (.stepContractBody h)
    simp only [boxDepth, Nat.max_le] at hd
    obtain ⟨s', m₁, hr₁, hns', hks, hm₁⟩ := ihs hnfs hd.1
    obtain ⟨b', m₂, hr₂, hnb', _, hm₂⟩ := ihb hnfb hd.2
    refine ⟨.contractBang s' b', m₁ + m₂,
      lllSteps_trans (lllSteps_contractScrut hr₁) (lllSteps_contractBody hr₂),
      fun z hstep => ?_, rfl, by simp only [sumBox1Pow]; omega⟩
    have hb_sp := hasLLLType_occ_closed.1 hb
    have h0b : occCount 0 b ≤ 1 := by simpa [lllSlotWt] using hb_sp.1 0
    have h1b : occCount 1 b ≤ 1 := by simpa [lllSlotWt] using hb_sp.1 1
    cases hstep with
    | betaContract0 b₀ _ _ _ _ =>
        obtain ⟨b₀', rfl⟩ := topKind_eq_12 (by simpa [topKind] using hks.symm)
        exact hnf _ (.betaContract0 b₀' b rfl h0b h1b (lightProm0_inner_wf hs))
    | betaContract1 s₀ b₀ _ _ _ _ _ =>
        obtain ⟨s₀', b₀', rfl⟩ := topKind_eq_16 (by simpa [topKind] using hks.symm)
        have hc' := lightProm1_inner_wf hs
        exact hnf _ (.betaContract1 s₀' b₀' b rfl h0b h1b hc'.1 hc'.2)
    | commContWeak s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_14 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commContWeak s₀' s₁' b)
    | commContCont s₀ s₁ _ =>
        obtain ⟨s₀', s₁', rfl⟩ := topKind_eq_15 (by simpa [topKind] using hks.symm)
        exact hnf _ (.commContCont s₀' s₁' b)
    | stepContractScrut h => exact hns' _ h
    | stepContractBody h => exact hnb' _ h
  · intro Γ _ _
    refine ⟨[], 0, .refl [], fun z hs => ?_, .nil, Nat.zero_le _⟩
    cases hs
  · intro Γ₁ Γ₂ Γ t ts A As hsp ht hts iht ihts hnf hd
    have hnft : NormalForm StepAt0 t := fun z h => hnf _ (.head h)
    have hnfs : NormalForm StepAt0List ts := fun z h => hnf _ (.tail h)
    simp only [boxDepthList, Nat.max_le] at hd
    obtain ⟨t', m₁, hr₁, hnt', hkt, hm₁⟩ := iht hnft hd.1
    obtain ⟨ts', m₂, hr₂, hns', hkts, hm₂⟩ := ihts hnfs hd.2
    refine ⟨t' :: ts', m₁ + m₂,
      lllStepsList_trans (lllStepsList_head hr₁) (lllStepsList_tail hr₂),
      fun z hs => ?_, .cons hkt hkts, by simp only [sumBox1PowList]; omega⟩
    cases hs with
    | head h => exact hnt' _ h
    | tail h => exact hns' _ h

/-- Inductive polynomial normalization bound for `boxDepth t ≤ d`:
`n ≤ (2 * termSize t) ^ (2 ^ (d + 1))`. -/
theorem lll_poly_norm_rec : ∀ (d : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
    HasLLLType Γ t A → boxDepth t ≤ d →
    ∃ nf n, LLLSteps t n nf ∧ NormalForm LLLStep nf ∧ n ≤ (2 * termSize t) ^ (2 ^ (d + 1))
  | 0, Γ, t, A, ht, hd => by
      have hd0 : boxDepth t = 0 := Nat.le_zero.mp hd
      have hspec := normalizeDepth0_spec t
      let res := normalizeDepth0 t
      have hnf0 : NormalForm StepAt0 res.1 := hspec.2.1
      have hbd0 : boxDepth res.1 = 0 := Nat.le_zero.mp (Nat.le_trans hspec.2.2.1 hd)
      have hnf : NormalForm LLLStep res.1 := fun z hs =>
        hnf0 z (stepAt0_of_boxDepth_zero_all.1 hs hbd0)
      have hsq : res.2 ≤ (2 * termSize t) ^ (2 ^ (0 + 1)) := by
        simpa [Nat.pow_succ, Nat.pow_two] using hspec.2.2.2.1 hd0
      exact ⟨res.1, res.2, hspec.1, hnf, hsq⟩
  | d + 1, Γ, t, A, ht, hd => by
      by_cases hle : boxDepth t ≤ d
      · obtain ⟨nf, n, hred, hnf, hn⟩ := lll_poly_norm_rec d ht hle
        have hpos : 1 ≤ 2 * termSize t := by have := termSize_pos t; omega
        have hexp : 2 ^ (d + 1) ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact ⟨nf, n, hred, hnf, Nat.le_trans hn (Nat.pow_le_pow_right hpos hexp)⟩
      · have hbd_pos : 1 ≤ boxDepth t := by omega
        have hS : 2 ≤ termSize t := two_le_termSize_of_pos_boxDepth_all.1 t hbd_pos
        have hspec := normalizeDepth0_spec t
        let t₂ := (normalizeDepth0 t).1
        let n₀ := (normalizeDepth0 t).2
        have ht₂ : HasLLLType Γ t₂ A := lllSteps_preserves_typing hspec.1 ht
        have hbd₂ : boxDepth t₂ ≤ d + 1 := Nat.le_trans hspec.2.2.1 hd
        have hq := hspec.2.2.2.2 hS
        have ht2_sz : termSize t₂ ≤ 2 * (termSize t * termSize t) - 1 := hq.1
        have hn0_le : n₀ ≤ 3 * (termSize t * termSize t) := hq.2
        obtain ⟨nf, n₁, hred₁, hnf, _, hn₁⟩ :=
          (normalizeBoxes_from_depth0 d (fun h d0 => lll_poly_norm_rec d h d0)).1 ht₂ hspec.2.1 hbd₂
        let M := 2 ^ (d + 1)
        have hM_pos : 1 ≤ M := Nat.one_le_two_pow
        have hM_ge2 : 2 ≤ M := by
          dsimp [M]; rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := d); omega
        have hs1 : n₁ ≤ (2 * termSize t₂) ^ M := Nat.le_trans hn₁ (sumBox1Pow_le M hM_pos t₂)
        have hs2 : 2 * termSize t₂ ≤ 4 * (termSize t * termSize t) - 2 := by omega
        have hs3 : n₁ ≤ (4 * (termSize t * termSize t) - 2) ^ M :=
          Nat.le_trans hs1 (Nat.pow_le_pow_left hs2 M)
        have hlin : (4 * (termSize t * termSize t) - 2) ^ M +
            M * (4 * (termSize t * termSize t) - 2) ^ (M - 1) * 2 ≤
            (4 * (termSize t * termSize t)) ^ M := by
          have h4_ge : 4 * (termSize t * termSize t) ≥ 2 := by
            have : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS; omega
          have heq : (4 * (termSize t * termSize t) - 2) + 2 = 4 * (termSize t * termSize t) := by
            omega
          simpa [heq] using pow_add_linear_lower (4 * (termSize t * termSize t) - 2) 2 hM_pos
        have htail : 3 * (termSize t * termSize t) ≤
            M * (4 * (termSize t * termSize t) - 2) ^ (M - 1) * 2 := by
          have hp1 : 4 * (termSize t * termSize t) - 2 ≤
              (4 * (termSize t * termSize t) - 2) ^ (M - 1) := by
            have hbase : 1 ≤ 4 * (termSize t * termSize t) - 2 := by
              have : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS; omega
            exact Nat.le_self_pow (by omega) _
          have hm : 2 * (4 * (termSize t * termSize t) - 2) * 2 ≤
              M * (4 * (termSize t * termSize t) - 2) ^ (M - 1) * 2 :=
            Nat.mul_le_mul_right 2 (Nat.mul_le_mul hM_ge2 hp1)
          have h4S : 4 ≤ termSize t * termSize t := Nat.mul_le_mul hS hS
          omega
        have hpow_eq : (4 * (termSize t * termSize t)) ^ M =
            (2 * termSize t) ^ (2 ^ (d + 2)) := by
          have h4 : (2 * termSize t) ^ 2 = 4 * (termSize t * termSize t) := by
            calc (2 * termSize t) ^ 2
                = (2 * termSize t) * (2 * termSize t) := Nat.pow_two _
              _ = 2 * (termSize t * (2 * termSize t)) := Nat.mul_assoc _ _ _
              _ = 2 * (2 * (termSize t * termSize t)) := by rw [Nat.mul_left_comm (termSize t) 2]
              _ = 4 * (termSize t * termSize t) := by rw [← Nat.mul_assoc]
          have h2M : 2 * M = 2 ^ (d + 2) := by
            dsimp [M]; rw [Nat.pow_succ 2 (d + 1), Nat.mul_comm]
          rw [← h4, ← Nat.pow_mul, h2M]
        refine ⟨nf, n₀ + n₁, lllSteps_trans hspec.1 hred₁, hnf, ?_⟩
        rw [← hpow_eq]
        omega

/-- **Theorem 1 (`lll_poly_normalization_bound`, Girard 1998 / Asperti–Roversi 2002):**
Every well-typed `LLL2` term `t` of AST size `S = termSize t` and box depth `d = boxDepth t`
normalizes in at most `(2 * S) ^ (2 ^ (d + 1))` reduction steps, independent of contraction rank. -/
theorem lll_poly_normalization_bound {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) :
    ∃ nf n, LLLSteps t n nf ∧ NormalForm LLLStep nf ∧
      n ≤ (2 * termSize t) ^ (2 ^ (boxDepth t + 1)) :=
  lll_poly_norm_rec (boxDepth t) ht (Nat.le_refl _)

end PolyBound

section ExpSeparation

/-- Polymorphic two-premise `!`-promotion witness type:
`∀ α, !α ⊸ !α ⊸ !(α ⊗ α)`.
Girard (1998) / Asperti–Roversi (2002) prove this type is uninhabited in `LLL2`
(`≤ 1`-premise `!`-promotion) yet inhabited in `ELL2` (multi-premise `!`-promotion). -/
def twoPremiseBangTy : LLLTy :=
  .forallTy (.lolli (.bang (.tvar 0)) (.lolli (.bang (.tvar 0))
    (.bang (.tensor (.tvar 0) (.tvar 0)))))

/-- Context invariant under `!α`-elimination: every entry is either weakened (`none`),
`some (.bang (.tvar 0))`, or `some (.tvar 0)` (introduced by contracting/eliminating `!α`). -/
private def BangOrAlphaCtx : LinCtx → Prop
  | [] => True
  | none :: Γ => BangOrAlphaCtx Γ
  | some (.bang (.tvar 0)) :: Γ => BangOrAlphaCtx Γ
  | some (.tvar 0) :: Γ => BangOrAlphaCtx Γ
  | some _ :: _ => False

private theorem bangOrAlphaCtx_cons_some {A : LLLTy} {Γ : LinCtx}
    (h : BangOrAlphaCtx (some A :: Γ)) :
    (A = .tvar 0 ∨ A = .bang (.tvar 0)) ∧ BangOrAlphaCtx Γ := by
  cases A with
  | tvar k => cases k with
    | zero => exact ⟨Or.inl rfl, h⟩
    | succ _ => exact False.elim h
  | bang B => cases B with
    | tvar k => cases k with
      | zero => exact ⟨Or.inr rfl, h⟩
      | succ _ => exact False.elim h
    | _ => exact False.elim h
  | _ => exact False.elim h

private theorem bangOrAlphaCtx_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    BangOrAlphaCtx Γ → BangOrAlphaCtx Γ₁ ∧ BangOrAlphaCtx Γ₂ := by
  induction hsp with
  | nil => intro h; exact ⟨h, h⟩
  | cons he _ ih =>
      intro h
      cases he with
      | none => exact ih h
      | left _ => rcases bangOrAlphaCtx_cons_some h with ⟨rfl | rfl, hr⟩ <;> exact ih hr
      | right _ => rcases bangOrAlphaCtx_cons_some h with ⟨rfl | rfl, hr⟩ <;> exact ih hr

private theorem bangOrAlphaCtx_lookup {Γ : LinCtx} (hΓ : BangOrAlphaCtx Γ) :
    ∀ {i : Nat} {A : LLLTy}, Γ[i]? = some (some A) → A = .tvar 0 ∨ A = .bang (.tvar 0) := by
  induction Γ with
  | nil => intro i A h; simp at h
  | cons x xs ih =>
      intro i A h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero] at h; injection h with h1; subst h1
          exact (bangOrAlphaCtx_cons_some hΓ).1
      | succ n =>
          simp only [List.getElem?_cons_succ] at h
          have hxs : BangOrAlphaCtx xs := by
            cases x with
            | none => exact hΓ
            | some _ => exact (bangOrAlphaCtx_cons_some hΓ).2
          exact ih hxs h

/-- Canonical head forms of `StepAt0`-normal terms under `BangOrAlphaCtx`. -/
private def BaseShape (Γ : LinCtx) (u : LLLTerm) (T : LLLTy) : Prop :=
  match T with
  | .tvar k => k = 0 ∧ ∃ i, u = .var i ∧ Γ[i]? = some (some (.tvar 0))
  | .one => u = .unitVal
  | .lolli A B => ∃ b, u = .lam A b ∧ HasLLLType (some A :: Γ) b B ∧ NormalForm StepAt0 b
  | .tensor A B =>
      ∃ a b Γ₁ Γ₂, CtxSplit Γ₁ Γ₂ Γ ∧ u = .pair a b ∧
        HasLLLType Γ₁ a A ∧ HasLLLType Γ₂ b B ∧ NormalForm StepAt0 a ∧ NormalForm StepAt0 b
  | .oplus A B => (∃ v, u = .inl B v) ∨ (∃ v, u = .inr A v)
  | .forallTy A =>
      ∃ b, u = .tLam b ∧ HasLLLType (ctxTyRename Nat.succ Γ) b A ∧ NormalForm StepAt0 b
  | .bang A =>
      (A = .tvar 0 ∧ ∃ i, u = .var i) ∨
      (∃ o b, u = .lightProm o b ∧ HasLLLType Γ (.lightProm o b) (.bang A) ∧
        NormalForm StepAt0 (.lightProm o b))
  | .para _ => ∃ args b, u = .paraProm args b

/-- Wrapping a `BaseShape` core inside zero or more structural `!(.tvar 0)`
weakenings/contractions over variables. -/
private inductive CanonWrap : LinCtx → LLLTerm → LLLTy → Prop where
  | base {Γ u T} : BangOrAlphaCtx Γ → BaseShape Γ u T → CanonWrap Γ u T
  | weakenVar {Γ₁ Γ₂ Γ i b T} :
      BangOrAlphaCtx Γ → CtxSplit Γ₁ Γ₂ Γ → Γ₁[i]? = some (some (.bang (.tvar 0))) →
      CanonWrap Γ₂ b T → CanonWrap Γ (.weakenBang (.var i) b) T
  | contractVar {Γ₁ Γ₂ Γ i b T} :
      BangOrAlphaCtx Γ → CtxSplit Γ₁ Γ₂ Γ → Γ₁[i]? = some (some (.bang (.tvar 0))) →
      CanonWrap (some (.bang (.tvar 0)) :: some (.bang (.tvar 0)) :: Γ₂) b T →
      CanonWrap Γ (.contractBang (.var i) b) T

private theorem bangAlpha_nf_wrap :
    (∀ {Γ u T}, HasLLLType Γ u T →
      BangOrAlphaCtx Γ → NormalForm StepAt0 u → CanonWrap Γ u T) ∧
    (∀ {Γ ts As}, HasLLLTypeList Γ ts As → True) := by
  refine HasLLLType.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro Γ i A hi hba _
    rcases bangOrAlphaCtx_lookup hba hi with rfl | rfl
    · exact .base hba ⟨rfl, i, rfl, hi⟩
    · exact .base hba (Or.inl ⟨rfl, i, rfl⟩)
  · intro Γ hba _; exact .base hba rfl
  · intro Γ₁ Γ₂ Γ s b C hsp _ _ ihs _ hba hnf
    cases ihs (bangOrAlphaCtx_split hsp hba).1 (fun z h => hnf _ (.stepLetUnitL h)) with
    | base _ hs => dsimp [BaseShape] at hs; subst hs; exact False.elim (hnf b (.betaUnit b rfl))
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commLetUnitWeak _ _ b rfl))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commLetUnitCont _ _ b rfl))
  · intro Γ A B b hb _ hba hnf
    exact .base hba ⟨b, rfl, hb, fun z h => hnf _ (.stepLam h)⟩
  · intro Γ₁ Γ₂ Γ A B f a hsp _ _ ihf _ hba hnf
    cases ihf (bangOrAlphaCtx_split hsp hba).1 (fun z h => hnf _ (.stepAppL h)) with
    | base _ hf =>
        obtain ⟨b₀, hfeq, hb₀, _⟩ := hf; subst hfeq
        exact False.elim (hnf _ (.betaLolli A b₀ a rfl (by simpa [lllSlotWt] using (hasLLLType_occ_closed.1 hb₀).1 0)))
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commAppWeak _ _ a rfl))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commAppCont _ _ a rfl))
  · intro Γ₁ Γ₂ Γ A B a b hsp ha hb _ _ hba hnf
    exact .base hba ⟨a, b, Γ₁, Γ₂, hsp, rfl, ha, hb,
      fun z h => hnf _ (.stepPairL h), fun z h => hnf _ (.stepPairR h)⟩
  · intro Γ₁ Γ₂ Γ A B C s b hsp _ hb ihs _ hba hnf
    cases ihs (bangOrAlphaCtx_split hsp hba).1 (fun z h => hnf _ (.stepLetPairL h)) with
    | base _ hs =>
        obtain ⟨p₁, p₂, _, _, _, hseq, _⟩ := hs; subst hseq
        have hb_sp := hasLLLType_occ_closed.1 hb
        exact False.elim (hnf _ (.betaTensor p₁ p₂ b rfl (by simpa [lllSlotWt] using hb_sp.1 0)
          (by simpa [lllSlotWt] using hb_sp.1 1)))
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commLetPairWeak _ _ b rfl))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commLetPairCont _ _ b rfl))
  · intro Γ A B v _ _ hba _; exact .base hba (Or.inl ⟨v, rfl⟩)
  · intro Γ A B v _ _ hba _; exact .base hba (Or.inr ⟨v, rfl⟩)
  · intro Γ₁ Γ₂ Γ Bs A B C env s u₁ u₂ hsp he _ hu₁ hu₂ _ ihs _ _ hba hnf
    have hlenBs : Bs.length = env.length := he.length_eq.symm
    cases ihs (bangOrAlphaCtx_split hsp hba).1 (fun z h => hnf _ (.stepCaseScrut h)) with
    | base _ hs =>
        rcases hs with ⟨v₀, hseq⟩ | ⟨v₀, hseq⟩ <;> subst hseq
        · obtain ⟨h0, hi, hc⟩ := betaOplus_occ_of_typed hlenBs hu₁
          exact False.elim (hnf _ (.betaOplusL env B v₀ u₁ u₂ rfl h0 hi hc))
        · obtain ⟨h0, hi, hc⟩ := betaOplus_occ_of_typed hlenBs hu₂
          exact False.elim (hnf _ (.betaOplusR env A v₀ u₁ u₂ rfl h0 hi hc))
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commCaseSumWeak env _ _ u₁ u₂ rfl))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commCaseSumCont env _ _ u₁ u₂ rfl))
  · intro Γ A b hb _ hba hnf
    exact .base hba ⟨b, rfl, hb, fun z h => hnf _ (.stepTLam h)⟩
  · intro Γ A B f _ ihf hba hnf
    cases ihf hba (fun z h => hnf _ (.stepTApp h)) with
    | base _ hf => obtain ⟨b₀, hfeq, _⟩ := hf; subst hfeq; exact False.elim (hnf _ (.betaForall b₀ B rfl))
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commTAppWeak _ _ B rfl))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commTAppCont _ _ B rfl))
  · intro Γ A b hb _ hba hnf; exact .base hba (Or.inr ⟨none, b, rfl, .lightProm0 hb, hnf⟩)
  · intro Γ A B s b hs hb _ _ hba hnf; exact .base hba (Or.inr ⟨some s, b, rfl, .lightProm1 hs hb, hnf⟩)
  · intro Γ Bs C args b _ _ _ _ hba _; exact .base hba ⟨args, b, rfl⟩
  · intro Γ₁ Γ₂ Γ A C s b hsp hs _ ihs ihb hba hnf
    have hspba := bangOrAlphaCtx_split hsp hba
    cases ihs hspba.1 (fun z h => hnf _ (.stepWeakenScrut h)) with
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commWeakWeak _ _ b))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commWeakCont _ _ b))
    | base _ hsh =>
        rcases hsh with ⟨rfl, i, rfl⟩ | ⟨o, b₀, rfl, _, _⟩
        · cases hs with | var hi => exact .weakenVar hba hsp hi (ihb hspba.2 (fun z h => hnf _ (.stepWeakenBody h)))
        · cases o with
          | none => exact False.elim (hnf _ (.betaWeaken0 b₀ b))
          | some s₀ => exact False.elim (hnf _ (.betaWeaken1 s₀ b₀ b))
  · intro Γ₁ Γ₂ Γ A C s b hsp hs hb ihs ihb hba hnf
    have hspba := bangOrAlphaCtx_split hsp hba
    cases ihs hspba.1 (fun z h => hnf _ (.stepContractScrut h)) with
    | weakenVar _ _ _ _ => exact False.elim (hnf _ (.commContWeak _ _ b))
    | contractVar _ _ _ _ => exact False.elim (hnf _ (.commContCont _ _ b))
    | base _ hsh =>
        rcases hsh with ⟨rfl, i, rfl⟩ | ⟨o, b₀, rfl, hlt, _⟩
        · cases hs with
          | var hi =>
              have hba2 : BangOrAlphaCtx (some (.bang (.tvar 0)) :: some (.bang (.tvar 0)) :: Γ₂) := hspba.2
              exact .contractVar hba hsp hi (ihb hba2 (fun z h => hnf _ (.stepContractBody h)))
        · have hb_sp := hasLLLType_occ_closed.1 hb
          have h0b : occCount 0 b ≤ 1 := by simpa [lllSlotWt] using hb_sp.1 0
          have h1b : occCount 1 b ≤ 1 := by simpa [lllSlotWt] using hb_sp.1 1
          cases o with
          | none => exact False.elim (hnf _ (.betaContract0 b₀ b rfl h0b h1b (lightProm0_inner_wf hlt)))
          | some s₀ =>
              have hc1 := lightProm1_inner_wf hlt
              exact False.elim (hnf _ (.betaContract1 s₀ b₀ b rfl h0b h1b hc1.1 hc1.2))
  · intro Γ; trivial
  · intro Γ₁ Γ₂ Γ t ts A As _ _ _ _ _; trivial

/-- Context containing at most weakly/unused entries (`none`), hence zero linear resources. -/
private theorem allNone_split_ell {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    AllNone Γ → AllNone Γ₁ ∧ AllNone Γ₂ := by
  induction hsp with
  | nil => intro h; exact ⟨h, h⟩
  | cons he _ ih =>
      intro h
      cases he with
      | none => exact ih h
      | left _ => exact False.elim h
      | right _ => exact False.elim h

private theorem allNone_getElem?_ell {Γ : LinCtx} (hn : AllNone Γ) :
    ∀ {i : Nat} {A : LLLTy}, Γ[i]? ≠ some (some A) := by
  induction Γ with
  | nil => intro i A h; simp at h
  | cons x xs ih =>
      intro i A h
      cases x with
      | none => cases i with | zero => simp at h | succ n => exact ih hn h
      | some _ => exact False.elim hn

private theorem allNone_no_tvar0 {Γ u} (hw : CanonWrap Γ u (.tvar 0)) (hn : AllNone Γ) : False :=
  match hw with
  | .base _ hsh => by
      obtain ⟨_, i, _, hi⟩ := hsh
      exact allNone_getElem?_ell hn hi
  | .weakenVar _ hsp hi _ => allNone_getElem?_ell (allNone_split_ell hsp hn).1 hi
  | .contractVar _ hsp hi _ => allNone_getElem?_ell (allNone_split_ell hsp hn).1 hi

/-- Context containing only `none` or `some (.tvar 0)` (no `!(.tvar 0)`). -/
private def NoBangCtx : LinCtx → Prop
  | [] => True
  | none :: Γ => NoBangCtx Γ
  | some (.tvar 0) :: Γ => NoBangCtx Γ
  | some _ :: _ => False

private theorem noBangCtx_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    NoBangCtx Γ → NoBangCtx Γ₁ ∧ NoBangCtx Γ₂ := by
  induction hsp with
  | nil => intro h; exact ⟨h, h⟩
  | cons he _ ih =>
      intro h; cases he with
      | none => exact ih h
      | left A | right A => cases A with
        | tvar k => cases k with | zero => exact ih h | succ _ => exact False.elim h
        | _ => exact False.elim h

private theorem noBangCtx_no_bangVar {Γ : LinCtx} (hnb : NoBangCtx Γ) :
    ∀ {i : Nat}, Γ[i]? ≠ some (some (.bang (.tvar 0))) := by
  induction Γ with
  | nil => intro i h; simp at h
  | cons x xs ih =>
      intro i h; cases x with
      | none => cases i with | zero => simp at h | succ n => exact ih hnb h
      | some T => cases T with
        | tvar k => cases k with
          | zero => cases i with | zero => simp at h | succ n => exact ih hnb h
          | succ _ => exact False.elim hnb
        | _ => exact False.elim hnb

private theorem bangAlpha_no_tensor_in_singleton_or_nil {Γ u}
    (hw : CanonWrap Γ u (.tensor (.tvar 0) (.tvar 0)))
    (hsub : Γ = [] ∨ Γ = [some (.tvar 0)]) : False := by
  cases hw with
  | weakenVar _ hsp hi _ =>
      have hnb : NoBangCtx Γ := by rcases hsub with rfl | rfl <;> trivial
      exact noBangCtx_no_bangVar (noBangCtx_split hsp hnb).1 hi
  | contractVar _ hsp hi _ =>
      have hnb : NoBangCtx Γ := by rcases hsub with rfl | rfl <;> trivial
      exact noBangCtx_no_bangVar (noBangCtx_split hsp hnb).1 hi
  | base _ hsh =>
      obtain ⟨a, b, Γ₁, Γ₂, hsp, _, ha, hb, hna, hnb⟩ := hsh
      rcases hsub with rfl | rfl
      · cases hsp
        exact allNone_no_tvar0 (bangAlpha_nf_wrap.1 ha trivial hna) trivial
      · cases hsp with
        | cons he hrest =>
            cases hrest
            cases he with
            | left _ => exact allNone_no_tvar0 (bangAlpha_nf_wrap.1 hb trivial hnb) (by trivial)
            | right _ => exact allNone_no_tvar0 (bangAlpha_nf_wrap.1 ha trivial hna) (by trivial)

private theorem bangAlpha_no_tensor_nf {Γ b₀} (hb₀ : HasLLLType Γ b₀ (.tensor (.tvar 0) (.tvar 0)))
    (hsub : Γ = [] ∨ Γ = [some (.tvar 0)]) : False := by
  have hba : BangOrAlphaCtx Γ := by rcases hsub with rfl | rfl <;> trivial
  obtain ⟨b', _, hbs, hnb', _⟩ := lll_poly_normalization_bound hb₀
  exact bangAlpha_no_tensor_in_singleton_or_nil
    (bangAlpha_nf_wrap.1 (lllSteps_preserves_typing hbs hb₀) hba fun z hs => hnb' z (step0_to_lllStep hs)) hsub

private theorem bangAlpha_peel_bang_box : ∀ (sz : Nat) {Γ s₀ B b₀},
    termSize s₀ ≤ sz →
    BangOrAlphaCtx Γ →
    CanonWrap Γ s₀ (.bang B) →
    HasLLLType [some B] b₀ (.tensor (.tvar 0) (.tvar 0)) →
    False
  | sz, Γ, s₀, B, b₀, hsz, hba, hw, hb₀ =>
      match hw with
      | .weakenVar (b := b) _ hsp _ hrest =>
          have hsz' : termSize b ≤ sz - 1 := by simp only [termSize] at hsz; omega
          bangAlpha_peel_bang_box (sz - 1) hsz' (bangOrAlphaCtx_split hsp hba).2 hrest hb₀
      | .contractVar (Γ₂ := Γ₂) (b := b) _ hsp _ hrest =>
          have hsz' : termSize b ≤ sz - 1 := by simp only [termSize] at hsz; omega
          have hba2 : BangOrAlphaCtx (some (.bang (.tvar 0)) :: some (.bang (.tvar 0)) :: Γ₂) :=
            (bangOrAlphaCtx_split hsp hba).2
          bangAlpha_peel_bang_box (sz - 1) hsz' hba2 hrest hb₀
      | .base _ hsh => by
          rcases hsh with ⟨rfl, _, rfl⟩ | ⟨o, b₁, rfl, hlt, hnf₁⟩
          · exact bangAlpha_no_tensor_nf hb₀ (Or.inr rfl)
          · cases o with
            | none =>
                cases hlt with
                | lightProm0 hb₁ =>
                    let σ : Nat → LLLTerm := fun | 0 => b₁ | n + 1 => .var n
                    exact bangAlpha_no_tensor_nf
                      (HasLLLType.subst_all.1 hb₀ (σ := σ) (.consSome .nil hb₁ .nil)) (Or.inl rfl)
            | some s₁ =>
                cases hlt with
                | lightProm1 hs₁ hb₁ =>
                    let σ : Nat → LLLTerm := fun | 0 => b₁ | n + 1 => .var n
                    have hsub : HasLLLType [some _] (subst σ b₀) (.tensor (.tvar 0) (.tvar 0)) :=
                      HasLLLType.subst_all.1 hb₀ (.consSome (.cons (.left _) .nil) hb₁ .nil)
                    have hnf_s1 : NormalForm StepAt0 s₁ := fun z h => hnf₁ _ (.stepLightPromArg h)
                    have hsz' : termSize s₁ ≤ sz - 1 := by
                      simp only [termSize, termSizeOpt] at hsz; omega
                    exact bangAlpha_peel_bang_box (sz - 1) hsz' hba
                      (bangAlpha_nf_wrap.1 hs₁ hba hnf_s1) hsub

private theorem bangAlpha_no_twoPremiseBody {Γ u}
    (hw : CanonWrap Γ u (.bang (.tensor (.tvar 0) (.tvar 0)))) : False :=
  match hw with
  | .weakenVar _ _ _ hrest => bangAlpha_no_twoPremiseBody hrest
  | .contractVar _ _ _ hrest => bangAlpha_no_twoPremiseBody hrest
  | .base hba hsh => by
      rcases hsh with ⟨h0, _⟩ | ⟨o, b₀, rfl, hlt, hnf₀⟩
      · cases h0
      · cases o with
        | none => cases hlt with | lightProm0 hb₀ => exact bangAlpha_no_tensor_nf hb₀ (Or.inl rfl)
        | some s₀ =>
            cases hlt with
            | lightProm1 hs₀ hb₀ =>
                have hnf_s0 : NormalForm StepAt0 s₀ := fun z h => hnf₀ _ (.stepLightPromArg h)
                exact bangAlpha_peel_bang_box (termSize s₀) (Nat.le_refl _) hba
                  (bangAlpha_nf_wrap.1 hs₀ hba hnf_s0) hb₀

private theorem bangAlpha_peel_lolli {Γ u A B}
    (hw : CanonWrap Γ u (.lolli A B))
    (hbaA : BangOrAlphaCtx [some A]) :
    ∃ Γ' b', BangOrAlphaCtx Γ' ∧ CanonWrap Γ' b' B :=
  match hw with
  | .weakenVar _ _ _ hrest => bangAlpha_peel_lolli hrest hbaA
  | .contractVar _ _ _ hrest => bangAlpha_peel_lolli hrest hbaA
  | .base hba hsh => by
      obtain ⟨b, _, hb, hnfb⟩ := hsh
      have hba_next : BangOrAlphaCtx (some A :: Γ) := by
        cases A with
        | tvar k => cases k with
          | zero => exact hba
          | succ _ => exact False.elim hbaA
        | bang T => cases T with
          | tvar k => cases k with
            | zero => exact hba
            | succ _ => exact False.elim hbaA
          | _ => exact False.elim hbaA
        | _ => exact False.elim hbaA
      exact ⟨some A :: Γ, b, hba_next, bangAlpha_nf_wrap.1 hb hba_next hnfb⟩

/-- **Girard (1998) / Asperti–Roversi (2002) `≤ 1`-premise limitation:**
`twoPremiseBangTy` (`∀ α, !α ⊸ !α ⊸ !(α ⊗ α)`) is uninhabited in `LLL2`. -/
theorem lll_cannot_type_twoPremiseBang :
    ¬ ∃ t : LLLTerm, HasLLLType [] t twoPremiseBangTy := by
  rintro ⟨t, ht⟩
  obtain ⟨nf, _, hsteps, hnf, _⟩ := lll_poly_normalization_bound ht
  have htnf : HasLLLType [] nf twoPremiseBangTy := lllSteps_preserves_typing hsteps ht
  have hnf0 : NormalForm StepAt0 nf := fun z hs => hnf z (step0_to_lllStep hs)
  have hw0 := bangAlpha_nf_wrap.1 htnf trivial hnf0
  cases hw0 with
  | weakenVar _ hsp hi _ =>
      exact allNone_getElem?_ell (allNone_split_ell hsp trivial).1 hi
  | contractVar _ hsp hi _ =>
      exact allNone_getElem?_ell (allNone_split_ell hsp trivial).1 hi
  | base _ hsh =>
      obtain ⟨b₀, _, hb₀, hnf₀⟩ := hsh
      have hb₀' : HasLLLType [] b₀ (.lolli (.bang (.tvar 0))
          (.lolli (.bang (.tvar 0)) (.bang (.tensor (.tvar 0) (.tvar 0))))) := hb₀
      have hw1 := bangAlpha_nf_wrap.1 hb₀' trivial hnf₀
      have hba_bang : BangOrAlphaCtx [some (.bang (.tvar 0))] := trivial
      obtain ⟨Γ₁, b₁, _, hw2⟩ := bangAlpha_peel_lolli hw1 hba_bang
      obtain ⟨Γ₂, b₂, _, hw3⟩ := bangAlpha_peel_lolli hw2 hba_bang
      exact bangAlpha_no_twoPremiseBody hw3

/-- Second-order Elementary Linear / Affine Logic (`ELL2`) AST sharing `LLLTy`,
replacing `LLL2`'s `≤ 1`-premise `!`-promotion with multi-premise `ellBang`. -/
inductive ELLTerm : Type where
  | var : Nat → ELLTerm
  | unitVal : ELLTerm
  | letUnit : ELLTerm → ELLTerm → ELLTerm
  | lam : LLLTy → ELLTerm → ELLTerm
  | app : ELLTerm → ELLTerm → ELLTerm
  | pair : ELLTerm → ELLTerm → ELLTerm
  | letPair : ELLTerm → ELLTerm → ELLTerm
  | inl : LLLTy → ELLTerm → ELLTerm
  | inr : LLLTy → ELLTerm → ELLTerm
  | caseSum : List ELLTerm → ELLTerm → ELLTerm → ELLTerm → ELLTerm
  | tLam : ELLTerm → ELLTerm
  | tApp : ELLTerm → LLLTy → ELLTerm
  | ellBang : List ELLTerm → ELLTerm → ELLTerm
  | weakenBang : ELLTerm → ELLTerm → ELLTerm
  | contractBang : ELLTerm → ELLTerm → ELLTerm
  deriving Repr

mutual
  /-- AST node count of an `ELLTerm`. -/
  def ellTermSize : ELLTerm → Nat
    | .var _ => 1
    | .unitVal => 1
    | .letUnit s b => 1 + ellTermSize s + ellTermSize b
    | .lam _ b => 1 + ellTermSize b
    | .app f a => 1 + ellTermSize f + ellTermSize a
    | .pair a b => 1 + ellTermSize a + ellTermSize b
    | .letPair s b => 1 + ellTermSize s + ellTermSize b
    | .inl _ v => 1 + ellTermSize v
    | .inr _ v => 1 + ellTermSize v
    | .caseSum env s u₁ u₂ =>
        1 + ellTermSizeList env + ellTermSize s + ellTermSize u₁ + ellTermSize u₂
    | .tLam b => 1 + ellTermSize b
    | .tApp f _ => 1 + ellTermSize f
    | .ellBang args b => 1 + ellTermSizeList args + ellTermSize b
    | .weakenBang s b => 1 + ellTermSize s + ellTermSize b
    | .contractBang s b => 1 + ellTermSize s + ellTermSize b

  /-- Sum of `ellTermSize` over a list of `ELLTerm`s. -/
  def ellTermSizeList : List ELLTerm → Nat
    | [] => 0
    | t :: ts => ellTermSize t + ellTermSizeList ts
end

/-- Every `ELLTerm` has `ellTermSize ≥ 1`. -/
theorem ellTermSize_pos : ∀ t : ELLTerm, 1 ≤ ellTermSize t := by
  intro t; cases t <;> simp only [ellTermSize] <;> omega

mutual
  /-- Modal box nesting depth of an `ELLTerm`. -/
  def ellBoxDepth : ELLTerm → Nat
    | .var _ | .unitVal => 0
    | .letUnit s b | .app s b | .pair s b | .letPair s b | .weakenBang s b | .contractBang s b =>
        max (ellBoxDepth s) (ellBoxDepth b)
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => ellBoxDepth b
    | .caseSum env s u₁ u₂ =>
        max (max (ellBoxDepthList env) (ellBoxDepth s)) (max (ellBoxDepth u₁) (ellBoxDepth u₂))
    | .ellBang args b => max (ellBoxDepthList args) (ellBoxDepth b + 1)

  /-- Maximum `ellBoxDepth` across a list of `ELLTerm`s. -/
  def ellBoxDepthList : List ELLTerm → Nat
    | [] => 0
    | t :: ts => max (ellBoxDepth t) (ellBoxDepthList ts)
end

mutual
  /-- Count free occurrences of variable `x` in an `ELLTerm`. -/
  def ellOccCount (x : Nat) : ELLTerm → Nat
    | .var y => if x == y then 1 else 0
    | .unitVal => 0
    | .letUnit s b | .app s b | .pair s b | .weakenBang s b => ellOccCount x s + ellOccCount x b
    | .lam _ b => ellOccCount (x + 1) b
    | .letPair s b | .contractBang s b => ellOccCount x s + ellOccCount (x + 2) b
    | .inl _ v | .inr _ v | .tLam v | .tApp v _ => ellOccCount x v
    | .caseSum env s _ _ => ellOccCountList x env + ellOccCount x s
    | .ellBang args _ => ellOccCountList x args

  /-- Sum of `ellOccCount x` over an `ELLTerm` list. -/
  def ellOccCountList (x : Nat) : List ELLTerm → Nat
    | [] => 0
    | t :: ts => ellOccCount x t + ellOccCountList x ts
end

mutual
  /-- Boolean check that all free variables in an `ELLTerm` lie below `k`. -/
  def ellClosedAt (k : Nat) : ELLTerm → Bool
    | .var y => decide (y < k)
    | .unitVal => true
    | .letUnit s b | .app s b | .pair s b | .weakenBang s b => ellClosedAt k s && ellClosedAt k b
    | .lam _ b => ellClosedAt (k + 1) b
    | .letPair s b | .contractBang s b => ellClosedAt k s && ellClosedAt (k + 2) b
    | .inl _ v | .inr _ v | .tLam v | .tApp v _ => ellClosedAt k v
    | .caseSum env s _ _ => ellClosedAtList k env && ellClosedAt k s
    | .ellBang args _ => ellClosedAtList k args

  /-- List version of `ellClosedAt`. -/
  def ellClosedAtList (k : Nat) : List ELLTerm → Bool
    | [] => true
    | t :: ts => ellClosedAt k t && ellClosedAtList k ts
end

mutual
  /-- De Bruijn renaming on `ELLTerm`. -/
  def ellRename (ρ : Nat → Nat) : ELLTerm → ELLTerm
    | .var x => .var (ρ x)
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (ellRename ρ s) (ellRename ρ b)
    | .lam A b => .lam A (ellRename (liftRen 1 ρ) b)
    | .app f a => .app (ellRename ρ f) (ellRename ρ a)
    | .pair a b => .pair (ellRename ρ a) (ellRename ρ b)
    | .letPair s b => .letPair (ellRename ρ s) (ellRename (liftRen 2 ρ) b)
    | .inl B v => .inl B (ellRename ρ v)
    | .inr A v => .inr A (ellRename ρ v)
    | .caseSum env s u₁ u₂ => .caseSum (ellRenameList ρ env) (ellRename ρ s) u₁ u₂
    | .tLam b => .tLam (ellRename ρ b)
    | .tApp f B => .tApp (ellRename ρ f) B
    | .ellBang args b => .ellBang (ellRenameList ρ args) b
    | .weakenBang s b => .weakenBang (ellRename ρ s) (ellRename ρ b)
    | .contractBang s b => .contractBang (ellRename ρ s) (ellRename (liftRen 2 ρ) b)

  /-- List version of `ellRename`. -/
  def ellRenameList (ρ : Nat → Nat) : List ELLTerm → List ELLTerm
    | [] => []
    | t :: ts => ellRename ρ t :: ellRenameList ρ ts
end

mutual
  /-- Single-variable de Bruijn substitution `t[k := u]` on `ELLTerm` shifting variables `> k` down. -/
  def ellSubst (k : Nat) (u : ELLTerm) : ELLTerm → ELLTerm
    | .var x => if x < k then .var x else if x == k then u else .var (x - 1)
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (ellSubst k u s) (ellSubst k u b)
    | .lam A b => .lam A (ellSubst (k + 1) (ellRename Nat.succ u) b)
    | .app f a => .app (ellSubst k u f) (ellSubst k u a)
    | .pair a b => .pair (ellSubst k u a) (ellSubst k u b)
    | .letPair s b => .letPair (ellSubst k u s) (ellSubst (k + 2) (ellRename (fun n => n + 2) u) b)
    | .inl B v => .inl B (ellSubst k u v)
    | .inr A v => .inr A (ellSubst k u v)
    | .caseSum env s u₁ u₂ => .caseSum (ellSubstList k u env) (ellSubst k u s) u₁ u₂
    | .tLam b => .tLam (ellSubst k u b)
    | .tApp f B => .tApp (ellSubst k u f) B
    | .ellBang args b => .ellBang (ellSubstList k u args) b
    | .weakenBang s b => .weakenBang (ellSubst k u s) (ellSubst k u b)
    | .contractBang s b =>
        .contractBang (ellSubst k u s) (ellSubst (k + 2) (ellRename (fun n => n + 2) u) b)

  /-- List version of `ellSubst`. -/
  def ellSubstList (k : Nat) (u : ELLTerm) : List ELLTerm → List ELLTerm
    | [] => []
    | t :: ts => ellSubst k u t :: ellSubstList k u ts
end

/-- Lift parallel `ELLTerm` substitution under `k` binders. -/
def liftELLSubst (k : Nat) (σ : Nat → ELLTerm) (x : Nat) : ELLTerm :=
  if x < k then .var x else ellRename (· + k) (σ (x - k))

mutual
  /-- Parallel substitution on `ELLTerm`. -/
  def ellPSubst (σ : Nat → ELLTerm) : ELLTerm → ELLTerm
    | .var x => σ x
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (ellPSubst σ s) (ellPSubst σ b)
    | .lam A b => .lam A (ellPSubst (liftELLSubst 1 σ) b)
    | .app f a => .app (ellPSubst σ f) (ellPSubst σ a)
    | .pair a b => .pair (ellPSubst σ a) (ellPSubst σ b)
    | .letPair s b => .letPair (ellPSubst σ s) (ellPSubst (liftELLSubst 2 σ) b)
    | .inl B v => .inl B (ellPSubst σ v)
    | .inr A v => .inr A (ellPSubst σ v)
    | .caseSum env s u₁ u₂ => .caseSum (ellPSubstList σ env) (ellPSubst σ s) u₁ u₂
    | .tLam b => .tLam (ellPSubst σ b)
    | .tApp f B => .tApp (ellPSubst σ f) B
    | .ellBang args b => .ellBang (ellPSubstList σ args) b
    | .weakenBang s b => .weakenBang (ellPSubst σ s) (ellPSubst σ b)
    | .contractBang s b => .contractBang (ellPSubst σ s) (ellPSubst (liftELLSubst 2 σ) b)

  /-- List version of `ellPSubst`. -/
  def ellPSubstList (σ : Nat → ELLTerm) : List ELLTerm → List ELLTerm
    | [] => []
    | t :: ts => ellPSubst σ t :: ellPSubstList σ ts
end

/-- Substitute sum branch payload `v` (index `0`) and captured environment `env`
(indices `1 .. env.length`) into a `caseSum` branch `u`. -/
def ellCaseSubst (v : ELLTerm) (env : List ELLTerm) (u : ELLTerm) : ELLTerm :=
  ellPSubst (fun | 0 => v | i + 1 => (env[i]?).getD (.var i)) u

mutual
  /-- Type substitution inside an `ELLTerm`. -/
  def ellTySubstTerm (σ : Nat → LLLTy) : ELLTerm → ELLTerm
    | .var x => .var x
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (ellTySubstTerm σ s) (ellTySubstTerm σ b)
    | .lam A b => .lam (tySubst σ A) (ellTySubstTerm σ b)
    | .app f a => .app (ellTySubstTerm σ f) (ellTySubstTerm σ a)
    | .pair a b => .pair (ellTySubstTerm σ a) (ellTySubstTerm σ b)
    | .letPair s b => .letPair (ellTySubstTerm σ s) (ellTySubstTerm σ b)
    | .inl B v => .inl (tySubst σ B) (ellTySubstTerm σ v)
    | .inr A v => .inr (tySubst σ A) (ellTySubstTerm σ v)
    | .caseSum env s u₁ u₂ =>
        .caseSum (ellTySubstTermList σ env) (ellTySubstTerm σ s)
          (ellTySubstTerm σ u₁) (ellTySubstTerm σ u₂)
    | .tLam b => .tLam (ellTySubstTerm (liftTySubst σ) b)
    | .tApp f B => .tApp (ellTySubstTerm σ f) (tySubst σ B)
    | .ellBang args b => .ellBang (ellTySubstTermList σ args) (ellTySubstTerm σ b)
    | .weakenBang s b => .weakenBang (ellTySubstTerm σ s) (ellTySubstTerm σ b)
    | .contractBang s b => .contractBang (ellTySubstTerm σ s) (ellTySubstTerm σ b)

  /-- List version of `ellTySubstTerm`. -/
  def ellTySubstTermList (σ : Nat → LLLTy) : List ELLTerm → List ELLTerm
    | [] => []
    | t :: ts => ellTySubstTerm σ t :: ellTySubstTermList σ ts
end

mutual
  /-- Typing judgment `HasELLType Γ t A` for `ELL2` (multi-premise `!`-promotion). -/
  inductive HasELLType : LinCtx → ELLTerm → LLLTy → Prop where
    | var {Γ : LinCtx} {i : Nat} {A : LLLTy} :
        Γ[i]? = some (some A) → HasELLType Γ (.var i) A
    | unitI {Γ : LinCtx} : HasELLType Γ .unitVal .one
    | unitE {Γ₁ Γ₂ Γ : LinCtx} {s b : ELLTerm} {C : LLLTy} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ s .one → HasELLType Γ₂ b C →
        HasELLType Γ (.letUnit s b) C
    | lolliI {Γ : LinCtx} {A B : LLLTy} {b : ELLTerm} :
        HasELLType (some A :: Γ) b B → HasELLType Γ (.lam A b) (.lolli A B)
    | lolliE {Γ₁ Γ₂ Γ : LinCtx} {A B : LLLTy} {f a : ELLTerm} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ f (.lolli A B) → HasELLType Γ₂ a A →
        HasELLType Γ (.app f a) B
    | tensorI {Γ₁ Γ₂ Γ : LinCtx} {A B : LLLTy} {a b : ELLTerm} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ a A → HasELLType Γ₂ b B →
        HasELLType Γ (.pair a b) (.tensor A B)
    | tensorE {Γ₁ Γ₂ Γ : LinCtx} {A B C : LLLTy} {s b : ELLTerm} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ s (.tensor A B) →
        HasELLType (some A :: some B :: Γ₂) b C → HasELLType Γ (.letPair s b) C
    | oplusIL {Γ : LinCtx} {A B : LLLTy} {v : ELLTerm} :
        HasELLType Γ v A → HasELLType Γ (.inl B v) (.oplus A B)
    | oplusIR {Γ : LinCtx} {A B : LLLTy} {v : ELLTerm} :
        HasELLType Γ v B → HasELLType Γ (.inr A v) (.oplus A B)
    | oplusE {Γ₁ Γ₂ Γ : LinCtx} {Bs : List LLLTy} {A B C : LLLTy}
        {env : List ELLTerm} {s u₁ u₂ : ELLTerm} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLTypeList Γ₂ env Bs → HasELLType Γ₁ s (.oplus A B) →
        HasELLType (some A :: Bs.map some) u₁ C → HasELLType (some B :: Bs.map some) u₂ C →
        HasELLType Γ (.caseSum env s u₁ u₂) C
    | forallI {Γ : LinCtx} {A : LLLTy} {b : ELLTerm} :
        HasELLType (ctxTyRename Nat.succ Γ) b A → HasELLType Γ (.tLam b) (.forallTy A)
    | forallE {Γ : LinCtx} {A B : LLLTy} {f : ELLTerm} :
        HasELLType Γ f (.forallTy A) → HasELLType Γ (.tApp f B) (tySubstTop A B)
    | bangI {Γ : LinCtx} {As : List LLLTy} {B : LLLTy} {args : List ELLTerm} {b : ELLTerm} :
        HasELLTypeList Γ args (As.map LLLTy.bang) → HasELLType (As.map some) b B →
        HasELLType Γ (.ellBang args b) (.bang B)
    | weaken {Γ₁ Γ₂ Γ : LinCtx} {A C : LLLTy} {s b : ELLTerm} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ s (.bang A) → HasELLType Γ₂ b C →
        HasELLType Γ (.weakenBang s b) C
    | contract {Γ₁ Γ₂ Γ : LinCtx} {A C : LLLTy} {s b : ELLTerm} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ s (.bang A) →
        HasELLType (some (.bang A) :: some (.bang A) :: Γ₂) b C →
        HasELLType Γ (.contractBang s b) C

  /-- List-wise typing judgment for `ELL2`. -/
  inductive HasELLTypeList : LinCtx → List ELLTerm → List LLLTy → Prop where
    | nil {Γ : LinCtx} : HasELLTypeList Γ [] []
    | cons {Γ₁ Γ₂ Γ : LinCtx} {t : ELLTerm} {ts : List ELLTerm} {A : LLLTy} {As : List LLLTy} :
        CtxSplit Γ₁ Γ₂ Γ → HasELLType Γ₁ t A → HasELLTypeList Γ₂ ts As →
        HasELLTypeList Γ (t :: ts) (A :: As)
end

/-- `ELL2` inhabitant of `twoPremiseBangTy` (`∀ α, !α ⊸ !α ⊸ !(α ⊗ α)`). -/
def ellTwoPremiseBang : ELLTerm :=
  .tLam (.lam (.bang (.tvar 0)) (.lam (.bang (.tvar 0))
    (.ellBang [.var 1, .var 0] (.pair (.var 0) (.var 1)))))

/-- `ellTwoPremiseBang` types at `twoPremiseBangTy` in `ELL2`. -/
theorem ell_types_twoPremiseBang : HasELLType [] ellTwoPremiseBang twoPremiseBangTy := by
  refine .forallI (.lolliI (.lolliI ?_))
  refine .bangI (As := [.tvar 0, .tvar 0]) ?_ ?_
  · refine .cons (.cons (.right (.bang (.tvar 0))) (.cons (.left (.bang (.tvar 0))) .nil))
      (.var rfl) (.cons (.cons (.left (.bang (.tvar 0))) (.cons .none .nil)) (.var rfl) .nil)
  · exact .tensorI (.cons (.left (.tvar 0)) (.cons (.right (.tvar 0)) .nil))
      (.var rfl) (.var rfl)

mutual
  /-- Small-step reduction relation `ELLStep` for `ELL2`. -/
  inductive ELLStep : ELLTerm → ELLTerm → Prop where
    | betaUnit (b : ELLTerm) : ELLStep (.letUnit .unitVal b) b
    | betaLolli (A : LLLTy) (b a : ELLTerm) :
        ellOccCount 0 b ≤ 1 → ELLStep (.app (.lam A b) a) (ellSubst 0 a b)
    | betaTensor (a b body : ELLTerm) :
        ellOccCount 0 body ≤ 1 → ellOccCount 1 body ≤ 1 →
        ELLStep (.letPair (.pair a b) body) (ellSubst 0 a (ellSubst 1 b body))
    | betaOplusL (B : LLLTy) (v u₁ u₂ : ELLTerm) (env : List ELLTerm) :
        ellOccCount 0 u₁ ≤ 1 → (∀ i < env.length, ellOccCount (i + 1) u₁ ≤ 1) →
        ellClosedAt (env.length + 1) u₁ = true →
        ELLStep (.caseSum env (.inl B v) u₁ u₂) (ellCaseSubst v env u₁)
    | betaOplusR (A : LLLTy) (v u₁ u₂ : ELLTerm) (env : List ELLTerm) :
        ellOccCount 0 u₂ ≤ 1 → (∀ i < env.length, ellOccCount (i + 1) u₂ ≤ 1) →
        ellClosedAt (env.length + 1) u₂ = true →
        ELLStep (.caseSum env (.inr A v) u₁ u₂) (ellCaseSubst v env u₂)
    | betaForall (b : ELLTerm) (B : LLLTy) :
        ELLStep (.tApp (.tLam b) B) (ellTySubstTerm (fun | 0 => B | n + 1 => .tvar n) b)
    | betaBang (vs₁ vs₂ : List ELLTerm) (b₀ b : ELLTerm) :
        ellOccCount vs₁.length b ≤ 1 → ellClosedAt 0 b₀ = true →
        ELLStep (.ellBang (vs₁ ++ .ellBang [] b₀ :: vs₂) b)
          (.ellBang (vs₁ ++ vs₂) (ellSubst vs₁.length b₀ b))
    | betaWeaken0 (b₀ c : ELLTerm) : ELLStep (.weakenBang (.ellBang [] b₀) c) c
    | betaContract0 (b₀ c : ELLTerm) :
        ellClosedAt 0 b₀ = true → ellOccCount 0 c ≤ 1 → ellOccCount 1 c ≤ 1 →
        ELLStep (.contractBang (.ellBang [] b₀) c)
          (ellSubst 0 (.ellBang [] b₀) (ellSubst 1 (.ellBang [] b₀) c))
    | stepLetUnitL {s s' b : ELLTerm} : ELLStep s s' → ELLStep (.letUnit s b) (.letUnit s' b)
    | stepLetUnitR {s b b' : ELLTerm} : ELLStep b b' → ELLStep (.letUnit s b) (.letUnit s b')
    | stepLam {A : LLLTy} {b b' : ELLTerm} : ELLStep b b' → ELLStep (.lam A b) (.lam A b')
    | stepAppL {f f' a : ELLTerm} : ELLStep f f' → ELLStep (.app f a) (.app f' a)
    | stepAppR {f a a' : ELLTerm} : ELLStep a a' → ELLStep (.app f a) (.app f a')
    | stepPairL {a a' b : ELLTerm} : ELLStep a a' → ELLStep (.pair a b) (.pair a' b)
    | stepPairR {a b b' : ELLTerm} : ELLStep b b' → ELLStep (.pair a b) (.pair a b')
    | stepLetPairL {s s' b : ELLTerm} : ELLStep s s' → ELLStep (.letPair s b) (.letPair s' b)
    | stepLetPairR {s b b' : ELLTerm} : ELLStep b b' → ELLStep (.letPair s b) (.letPair s b')
    | stepInl {B : LLLTy} {v v' : ELLTerm} : ELLStep v v' → ELLStep (.inl B v) (.inl B v')
    | stepInr {A : LLLTy} {v v' : ELLTerm} : ELLStep v v' → ELLStep (.inr A v) (.inr A v')
    | stepCaseEnv {env env' : List ELLTerm} {s u₁ u₂ : ELLTerm} :
        ELLStepList env env' → ELLStep (.caseSum env s u₁ u₂) (.caseSum env' s u₁ u₂)
    | stepCaseScrut {env : List ELLTerm} {s s' u₁ u₂ : ELLTerm} :
        ELLStep s s' → ELLStep (.caseSum env s u₁ u₂) (.caseSum env s' u₁ u₂)
    | stepCaseL {env : List ELLTerm} {s u₁ u₁' u₂ : ELLTerm} :
        ELLStep u₁ u₁' → ELLStep (.caseSum env s u₁ u₂) (.caseSum env s u₁' u₂)
    | stepCaseR {env : List ELLTerm} {s u₁ u₂ u₂' : ELLTerm} :
        ELLStep u₂ u₂' → ELLStep (.caseSum env s u₁ u₂) (.caseSum env s u₁ u₂')
    | stepTLam {b b' : ELLTerm} : ELLStep b b' → ELLStep (.tLam b) (.tLam b')
    | stepTApp {f f' : ELLTerm} {B : LLLTy} : ELLStep f f' → ELLStep (.tApp f B) (.tApp f' B)
    | stepBangArgs {args args' : List ELLTerm} {b : ELLTerm} :
        ELLStepList args args' → ELLStep (.ellBang args b) (.ellBang args' b)
    | stepBangBody {args : List ELLTerm} {b b' : ELLTerm} :
        ELLStep b b' → ELLStep (.ellBang args b) (.ellBang args b')
    | stepWeakenScrut {s s' b : ELLTerm} :
        ELLStep s s' → ELLStep (.weakenBang s b) (.weakenBang s' b)
    | stepWeakenBody {s b b' : ELLTerm} :
        ELLStep b b' → ELLStep (.weakenBang s b) (.weakenBang s b')
    | stepContractScrut {s s' b : ELLTerm} :
        ELLStep s s' → ELLStep (.contractBang s b) (.contractBang s' b)
    | stepContractBody {s b b' : ELLTerm} :
        ELLStep b b' → ELLStep (.contractBang s b) (.contractBang s b')

  /-- Congruence step on an `ELLTerm` list. -/
  inductive ELLStepList : List ELLTerm → List ELLTerm → Prop where
    | head {t t' : ELLTerm} {ts : List ELLTerm} :
        ELLStep t t' → ELLStepList (t :: ts) (t' :: ts)
    | tail {t : ELLTerm} {ts ts' : List ELLTerm} :
        ELLStepList ts ts' → ELLStepList (t :: ts) (t :: ts')
end

/-- Multi-step reduction trace `ELLSteps t n u` of length `n`. -/
inductive ELLSteps : ELLTerm → Nat → ELLTerm → Prop where
  | refl (t : ELLTerm) : ELLSteps t 0 t
  | step {t u v : ELLTerm} {n : Nat} : ELLStep t u → ELLSteps u n v → ELLSteps t (n + 1) v

/-- Boolean bit sum type `1 ⊕ 1` used by the `ELL2` exponential-blowup witness. -/
def expBitTy : LLLTy := .oplus .one .one

/-- Linear bit transformer type `(1 ⊕ 1) ⊸ (1 ⊕ 1)`. -/
def expFnTy : LLLTy := .lolli expBitTy expBitTy

/-- Base depth-`0` bit transformer adding `1` linear `caseSum` inspection. -/
def ellBaseBody : ELLTerm :=
  .lam expBitTy (.caseSum [] (.var 0) (.inl .one (.var 0)) (.inr .one (.var 0)))

/-- Base `ELL2` box of type `!((1 ⊕ 1) ⊸ (1 ⊕ 1))`. -/
def ellBase : ELLTerm := .ellBang [] ellBaseBody

/-- `ELL2` contraction-and-two-premise-`!` self-composition combinator of type
`!((1 ⊕ 1) ⊸ (1 ⊕ 1)) ⊸ !((1 ⊕ 1) ⊸ (1 ⊕ 1))`. -/
def ellDup : ELLTerm :=
  .lam (.bang expFnTy)
    (.contractBang (.var 0)
      (.ellBang [.var 0, .var 1]
        (.lam expBitTy (.app (.var 1) (.app (.var 2) (.var 0))))))

/-- `ELL2` depth-`1`, size-`O(n)` family producing `2^n`-size bit transformers. -/
def ellExpTerm : Nat → ELLTerm
  | 0 => ellBase
  | n + 1 => .app ellDup (ellExpTerm n)

/-- Closed `ELL2` depth-`1`, size-`O(n)` witness evaluating `ellExpTerm n` on `inl ()`. -/
def ellRunExp (n : Nat) : ELLTerm :=
  .app (.lam (.bang expFnTy) (.ellBang [.var 0] (.app (.var 0) (.inl .one .unitVal))))
    (ellExpTerm n)

/-- Every `ellExpTerm n` has modal box depth `≤ 1`. -/
theorem ellExpTerm_boxDepth : ∀ n : Nat, ellBoxDepth (ellExpTerm n) ≤ 1
  | 0 => by decide
  | n + 1 => by
      have ih := ellExpTerm_boxDepth n
      have hd : ellBoxDepth ellDup ≤ 1 := by decide
      simp only [ellExpTerm, ellBoxDepth]
      omega

/-- Every `ellRunExp n` has modal box depth `≤ 1`. -/
theorem ellRunExp_boxDepth (n : Nat) : ellBoxDepth (ellRunExp n) ≤ 1 := by
  have ih := ellExpTerm_boxDepth n
  simp only [ellRunExp, ellBoxDepth, ellBoxDepthList]
  omega

/-- Every `ellExpTerm n` has linear AST size `≤ 13 * n + 8`. -/
theorem ellExpTerm_termSize : ∀ n : Nat, ellTermSize (ellExpTerm n) ≤ 13 * n + 8
  | 0 => by decide
  | n + 1 => by
      have ih := ellExpTerm_termSize n
      have hs : ellTermSize ellDup = 12 := by decide
      simp only [ellExpTerm, ellTermSize, hs]
      omega

/-- Every `ellRunExp n` has linear AST size `≤ 13 * n + 20`. -/
theorem ellRunExp_termSize (n : Nat) : ellTermSize (ellRunExp n) ≤ 13 * n + 20 := by
  have ih := ellExpTerm_termSize n
  simp only [ellRunExp, ellTermSize, ellTermSizeList]
  omega

/-- Every `ellExpTerm n` is well-typed in empty context at `!((1 ⊕ 1) ⊸ (1 ⊕ 1))`. -/
theorem ellExpTerm_typed : ∀ n : Nat, HasELLType [] (ellExpTerm n) (.bang expFnTy)
  | 0 =>
      .bangI (As := []) .nil
        (.lolliI (.oplusE (.cons (.left expBitTy) .nil) .nil (.var rfl)
          (.oplusIL (.var rfl)) (.oplusIR (.var rfl))))
  | n + 1 => by
      refine .lolliE .nil ?_ (ellExpTerm_typed n)
      refine .lolliI (.contract (.cons (.left (.bang expFnTy)) .nil) (.var rfl) ?_)
      refine .bangI (As := [expFnTy, expFnTy]) ?_ ?_
      · refine .cons (.cons (.left (.bang expFnTy)) (.cons (.right (.bang expFnTy)) (.cons .none .nil)))
          (.var rfl) ?_
        refine .cons (.cons .none (.cons (.left (.bang expFnTy)) (.cons .none .nil))) (.var rfl) .nil
      · refine .lolliI (.lolliE (.cons (.right expBitTy)
          (.cons (.left expFnTy) (.cons (.right expFnTy) .nil))) (.var rfl) ?_)
        exact .lolliE (.cons (.right expBitTy) (.cons .none (.cons (.left expFnTy) .nil)))
          (.var rfl) (.var rfl)

/-- Every `ellRunExp n` is well-typed in empty context at `!(1 ⊕ 1)`. -/
theorem ellRunExp_typed (n : Nat) : HasELLType [] (ellRunExp n) (.bang expBitTy) := by
  refine .lolliE .nil (.lolliI (.bangI (As := [expFnTy])
    (.cons (.cons (.left (.bang expFnTy)) .nil) (.var rfl) .nil) ?_)) (ellExpTerm_typed n)
  exact .lolliE (.cons (.left expFnTy) .nil) (.var rfl) (.oplusIL .unitI)

private theorem ellSteps_trans {t u v : ELLTerm} {m n : Nat}
    (h₁ : ELLSteps t m u) (h₂ : ELLSteps u n v) : ELLSteps t (m + n) v := by
  induction h₁ with
  | refl _ => simp only [Nat.zero_add]; exact h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

private theorem ellSteps_appR {f a a' : ELLTerm} {n : Nat}
    (h : ELLSteps a n a') : ELLSteps (.app f a) n (.app f a') := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (.stepAppR hs) ih

private inductive IsCaseChain : ELLTerm → Prop where
  | var0 : IsCaseChain (.var 0)
  | step {s : ELLTerm} : IsCaseChain s →
      IsCaseChain (.caseSum [] s (.inl .one (.var 0)) (.inr .one (.var 0)))

private theorem isCaseChain_subst0 {u : ELLTerm} (hu : IsCaseChain u) : ∀ {t : ELLTerm}, IsCaseChain t →
    IsCaseChain (ellSubst 0 u t)
  | _, .var0 => hu
  | _, .step h => .step (isCaseChain_subst0 hu h)

private theorem isCaseChain_subst0_var0 : ∀ {t : ELLTerm}, IsCaseChain t → ellSubst 0 (.var 0) t = t
  | _, .var0 => rfl
  | _, .step h => by simp [ellSubst, ellSubstList, isCaseChain_subst0_var0 h]

private theorem isCaseChain_rename : ∀ {t : ELLTerm}, IsCaseChain t → ∀ {ρ : Nat → Nat}, ρ 0 = 0 → ellRename ρ t = t
  | _, .var0, ρ, h => by simp [ellRename, h]
  | _, .step ht, ρ, h => by simp [ellRename, ellRenameList, isCaseChain_rename ht h]

private theorem isCaseChain_occ0 : ∀ {t : ELLTerm}, IsCaseChain t → ellOccCount 0 t = 1
  | _, .var0 => rfl
  | _, .step h => by simp [ellOccCount, ellOccCountList, isCaseChain_occ0 h]

private theorem isCaseChain_occ_succ : ∀ {t : ELLTerm}, IsCaseChain t → ∀ k : Nat, 1 ≤ k → ellOccCount k t = 0
  | _, .var0, k, hk => by simp [ellOccCount, beq_false_of_ne (by omega : k ≠ 0)]
  | _, .step h, k, hk => by simp [ellOccCount, ellOccCountList, isCaseChain_occ_succ h k hk]

private theorem isCaseChain_subst_succ : ∀ {t : ELLTerm}, IsCaseChain t →
    ∀ (u : ELLTerm) (k : Nat), 1 ≤ k → ellSubst k u t = t
  | _, .var0, _, k, hk => by simp [ellSubst, show 0 < k by omega]
  | _, .step h, u, k, hk => by simp [ellSubst, ellSubstList, isCaseChain_subst_succ h u k hk]

private theorem isCaseChain_closedAt1 : ∀ {t : ELLTerm}, IsCaseChain t → ellClosedAt 1 t = true
  | _, .var0 => rfl
  | _, .step h => by simp [ellClosedAt, ellClosedAtList, isCaseChain_closedAt1 h]

private theorem isCaseChain_size_subst0 {u : ELLTerm} (_hu : IsCaseChain u) : ∀ {t : ELLTerm}, IsCaseChain t →
    ellTermSize (ellSubst 0 u t) + 1 = ellTermSize t + ellTermSize u
  | _, .var0 => by simp [ellSubst, ellTermSize]; omega
  | _, .step h => by
      have ih := isCaseChain_size_subst0 _hu h
      simp only [ellSubst, ellSubstList, ellTermSize, ellTermSizeList] at ih ⊢; omega

private theorem isCaseChain_nf : ∀ {t : ELLTerm}, IsCaseChain t → NormalForm ELLStep t
  | _, .var0, _, hs => by cases hs
  | _, .step hs₀, _, hstep => by
      cases hstep with
      | betaOplusL _ _ _ _ _ _ _ _ | betaOplusR _ _ _ _ _ _ _ _ => cases hs₀
      | stepCaseEnv he => cases he
      | stepCaseScrut h => exact isCaseChain_nf hs₀ _ h
      | stepCaseL h => cases h with | stepInl h' => cases h'
      | stepCaseR h => cases h with | stepInr h' => cases h'

private def iterCaseBody : Nat → ELLTerm
  | 0 => .caseSum [] (.var 0) (.inl .one (.var 0)) (.inr .one (.var 0))
  | k + 1 => ellSubst 0 (iterCaseBody k) (iterCaseBody k)

private theorem iterCaseBody_chain : ∀ k : Nat, IsCaseChain (iterCaseBody k)
  | 0 => .step .var0
  | k + 1 => isCaseChain_subst0 (iterCaseBody_chain k) (iterCaseBody_chain k)

private theorem iterCaseBody_size : ∀ k : Nat, 5 * 2 ^ k + 1 ≤ ellTermSize (iterCaseBody k)
  | 0 => by decide
  | k + 1 => by
      have ih := iterCaseBody_size k
      have hs : ellTermSize (iterCaseBody (k + 1)) + 1 =
          ellTermSize (iterCaseBody k) + ellTermSize (iterCaseBody k) :=
        isCaseChain_size_subst0 (iterCaseBody_chain k) (iterCaseBody_chain k)
      rw [Nat.pow_succ]; omega

private theorem ellExpTerm_reduces :
    ∀ n : Nat, ∃ k : Nat, ELLSteps (ellExpTerm n) k (.ellBang [] (.lam expBitTy (iterCaseBody n)))
  | 0 => ⟨0, .refl _⟩
  | n + 1 => by
      obtain ⟨k, hk⟩ := ellExpTerm_reduces n
      let body := iterCaseBody n; let fn := ELLTerm.lam expBitTy body; let box := ELLTerm.ellBang [] fn
      have hc : ellClosedAt 0 fn = true := by
        simpa [fn, ellClosedAt] using isCaseChain_closedAt1 (iterCaseBody_chain n)
      have hocc : ellOccCount 0 body ≤ 1 := by
        dsimp [body]; rw [isCaseChain_occ0 (iterCaseBody_chain n)]; decide
      have hb0 : ellSubst 0 (.var 0) body = body := isCaseChain_subst0_var0 (iterCaseBody_chain n)
      have hr : ellRename Nat.succ fn = fn := by
        simp only [fn, ellRename]
        exact congrArg (ELLTerm.lam expBitTy) (isCaseChain_rename (iterCaseBody_chain n) rfl)
      have hsub_fn : ellSubst 1 fn fn = fn := by
        simp only [fn, ellSubst]; rw [hr]
        exact congrArg (ELLTerm.lam expBitTy) (isCaseChain_subst_succ (iterCaseBody_chain n) fn 2 (by decide))
      have hoccb : ellOccCount ([] : List ELLTerm).length (.lam expBitTy (.app (.var 1) (.app fn (.var 0)))) ≤ 1 := by
        have hocc_fn : ellOccCount 1 fn = 0 := by
          simp only [fn, ellOccCount]; exact isCaseChain_occ_succ (iterCaseBody_chain n) 2 (by decide)
        simp only [List.length_nil, ellOccCount, hocc_fn]; decide
      have s3 : ELLStep
          (.contractBang box (.ellBang [.var 0, .var 1] (.lam expBitTy (.app (.var 1) (.app (.var 2) (.var 0))))))
          (.ellBang [box, box] (.lam expBitTy (.app (.var 1) (.app (.var 2) (.var 0))))) :=
        .betaContract0 fn _ hc (by decide) (by decide)
      have hoccb1 : ellOccCount ([box] : List ELLTerm).length
          (.lam expBitTy (.app (.var 1) (.app (.var 2) (.var 0)))) ≤ 1 := by
        simp only [List.length_singleton]; decide
      have s4 : ELLStep (.ellBang [box, box] (.lam expBitTy (.app (.var 1) (.app (.var 2) (.var 0)))))
          (.ellBang [box] (.lam expBitTy (.app (.var 1) (.app fn (.var 0))))) := by
        simpa [ellSubst, ellSubstList, hr] using ELLStep.betaBang [box] [] fn
          (.lam expBitTy (.app (.var 1) (.app (.var 2) (.var 0)))) hoccb1 hc
      have s5 : ELLStep (.ellBang [box] (.lam expBitTy (.app (.var 1) (.app fn (.var 0)))))
          (.ellBang [] (.lam expBitTy (.app fn (.app fn (.var 0))))) := by
        simpa [ellSubst, hr, hsub_fn] using ELLStep.betaBang [] [] fn
          (.lam expBitTy (.app (.var 1) (.app fn (.var 0)))) hoccb hc
      exact ⟨k + 6, ellSteps_trans (ellSteps_appR hk)
        (.step (.betaLolli (.bang expFnTy) _ box (by decide))
        (.step s3 (.step s4 (.step s5
        (.step (.stepBangBody (.stepLam (.stepAppR
            (by simpa [hb0] using ELLStep.betaLolli expBitTy body (.var 0) hocc))))
        (.step (.stepBangBody (.stepLam (.betaLolli expBitTy body body hocc))) (.refl _)))))))⟩

/-- `ellExpTerm n` (box depth `≤ 1`, size `O(n)`) normalizes in `ELL2` to a term of size `≥ 2^n`. -/
theorem ellExpTerm_normal_size_blowup (n : Nat) :
    ∃ nf k, ELLSteps (ellExpTerm n) k nf ∧ NormalForm ELLStep nf ∧ 2 ^ n ≤ ellTermSize nf := by
  obtain ⟨k, hk⟩ := ellExpTerm_reduces n
  refine ⟨.ellBang [] (.lam expBitTy (iterCaseBody n)), k, hk, ?_, ?_⟩
  · intro z hs
    generalize hterm : ELLTerm.ellBang [] (.lam expBitTy (iterCaseBody n)) = t at hs
    cases hs with
    | betaBang vs₁ _ _ _ _ _ => cases vs₁ <;> simp at hterm
    | stepBangArgs h => injection hterm with h1 _; subst h1; cases h
    | stepBangBody h =>
        injection hterm with _ h2; subst h2
        cases h with | stepLam h' => exact isCaseChain_nf (iterCaseBody_chain n) _ h'
    | _ => cases hterm
  · have := iterCaseBody_size n
    simp only [ellTermSize, ellTermSizeList]
    omega

private theorem ellSteps_caseScrut {s s' : ELLTerm} {m : Nat} (h : ELLSteps s m s') :
    ELLSteps (.caseSum [] s (.inl .one (.var 0)) (.inr .one (.var 0))) m
      (.caseSum [] s' (.inl .one (.var 0)) (.inr .one (.var 0))) := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.stepCaseScrut hs) ih

private theorem ellSteps_bangBody {b b' : ELLTerm} {m : Nat} (h : ELLSteps b m b') :
    ELLSteps (.ellBang [] b) m (.ellBang [] b') := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.stepBangBody hs) ih

private theorem isCaseChain_eval : ∀ {c : ELLTerm}, IsCaseChain c →
    ∃ m, ELLSteps (ellSubst 0 (.inl .one .unitVal) c) m (.inl .one .unitVal)
  | _, .var0 => ⟨0, .refl _⟩
  | _, .step hs => by
      obtain ⟨m, hm⟩ := isCaseChain_eval hs
      exact ⟨m + 1, ellSteps_trans (ellSteps_caseScrut hm)
        (.step (.betaOplusL .one .unitVal (.inl .one (.var 0)) (.inr .one (.var 0)) []
          (by decide) (fun _ h => by cases h) rfl) (.refl _))⟩

/-- Every `ellRunExp n` normalizes to `.ellBang [] (.inl .one .unitVal)` in `ELL2`. -/
theorem ellRunExp_reaches_normalForm (n : Nat) :
    ∃ nf m, ELLSteps (ellRunExp n) m nf ∧ NormalForm ELLStep nf := by
  obtain ⟨k, hk⟩ := ellExpTerm_reduces n
  obtain ⟨m', hm'⟩ := isCaseChain_eval (iterCaseBody_chain n)
  let fn := ELLTerm.lam expBitTy (iterCaseBody n)
  let box := ELLTerm.ellBang [] fn
  have hc : ellClosedAt 0 fn = true := by
    simpa [fn, ellClosedAt] using isCaseChain_closedAt1 (iterCaseBody_chain n)
  have hocc : ellOccCount 0 (iterCaseBody n) ≤ 1 := by
    rw [isCaseChain_occ0 (iterCaseBody_chain n)]; decide
  have s1 : ELLSteps (ellRunExp n) k
      (.app (.lam (.bang expFnTy) (.ellBang [.var 0] (.app (.var 0) (.inl .one .unitVal)))) box) :=
    ellSteps_appR hk
  have s2 : ELLStep (.app (.lam (.bang expFnTy) (.ellBang [.var 0] (.app (.var 0) (.inl .one .unitVal)))) box)
      (.ellBang [box] (.app (.var 0) (.inl .one .unitVal))) :=
    .betaLolli (.bang expFnTy) _ box (by decide)
  have s3 : ELLStep (.ellBang [box] (.app (.var 0) (.inl .one .unitVal)))
      (.ellBang [] (.app fn (.inl .one .unitVal))) := by
    simpa [ellSubst] using ELLStep.betaBang [] [] fn (.app (.var 0) (.inl .one .unitVal)) (by decide) hc
  have s4 : ELLStep (.ellBang [] (.app fn (.inl .one .unitVal)))
      (.ellBang [] (ellSubst 0 (.inl .one .unitVal) (iterCaseBody n))) :=
    .stepBangBody (.betaLolli expBitTy (iterCaseBody n) (.inl .one .unitVal) hocc)
  refine ⟨.ellBang [] (.inl .one .unitVal), k + (m' + 3),
    ellSteps_trans s1 (.step s2 (.step s3 (.step s4 (ellSteps_bangBody hm')))), ?_⟩
  intro z hs
  generalize ht : ELLTerm.ellBang [] (.inl .one .unitVal) = t at hs
  cases hs with
  | betaBang vs₁ _ _ _ _ _ => cases vs₁ <;> simp at ht
  | stepBangArgs h => injection ht with h1 _; subst h1; cases h
  | stepBangBody h =>
      injection ht with _ h2; subst h2
      cases h with | stepInl h' => cases h'
  | _ => cases ht

end ExpSeparation

end PNP.LightLinearLogic
