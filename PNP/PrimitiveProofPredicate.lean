import PNP.ComputablePeanoProof
import PNP.ConstructivePrenex
import PNP.ArithmeticCertificateNormalForm
import PNP.ArithmeticFaithfulStability
import PNP.WordCertificates

/-! Uniform `Peano` equivalence between `ComputablePeanoProof.checkProofBlueprint` and
`Foundation`'s `(Bootstrapping.proof Peano)`, same-language `Primrec` membership for the
unchanged original `leastProof` switch (`#56` Target 1), and choice-free constructive
`𝚷ᴬ₁` certificate normalization with symbolic Gödel codes (`#58` Criterion 1). -/

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PrimitiveProofPredicate

open PNP.ReifiedPartrec PNP.ComputablePeanoProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### Part 1: Internal `𝗜𝚺₁` Model Evaluation of `PrimrecAST` Combinators and Syntax -/

section ModelEval

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def evalV (e : PrimrecAST) (u : V) : V :=
  (toBlueprint_construction e V).result ![] u

instance evalV_defined (e : PrimrecAST) :
    𝚺ᴬ₁-Function₁[V] (evalV e) via (toBlueprint e).resultDef :=
  toBlueprint_defined e

instance evalV_definable_sigma (e : PrimrecAST) : 𝚺ᴬ₁-Function₁[V] (evalV e) :=
  (evalV_defined e).to_definable

instance evalV_definable_delta (e : PrimrecAST) : 𝚫ᴬ₁-Function₁[V] (evalV e) :=
  (evalV_defined e).graph_delta.to_definable

instance evalV_definable' (e : PrimrecAST) (Γ : Polarity) (m : Nat) :
    Γᴬ_[m + 1]-Function₁[V] (evalV e) :=
  (evalV_definable_delta e).of_deltaOne

@[simp] theorem evalV_resultDef (e : PrimrecAST) (z u : V) :
    (toBlueprint e).resultDef.val.Evalb ![z, u] ↔ z = evalV e u :=
  toBlueprint_resultDef_eval e z u

@[simp] theorem evalV_zero (u : V) : evalV .zero u = 0 := toBlueprint_result_zero_ast u
@[simp] theorem evalV_succ (u : V) : evalV .succ u = u + 1 := toBlueprint_result_succ_ast u
@[simp] theorem evalV_left (u : V) : evalV .left u = π₁ u := toBlueprint_result_left_ast u
@[simp] theorem evalV_right (u : V) : evalV .right u = π₂ u := toBlueprint_result_right_ast u
@[simp] theorem evalV_pair (a b : PrimrecAST) (u : V) :
    evalV (.pair a b) u = ⟪evalV a u, evalV b u⟫ := toBlueprint_result_pair_ast a b u
@[simp] theorem evalV_comp (a b : PrimrecAST) (u : V) :
    evalV (.comp a b) u = evalV a (evalV b u) := toBlueprint_result_comp_ast a b u
@[simp] theorem evalV_prec_zero (f g : PrimrecAST) (a : V) :
    evalV (.prec f g) ⟪a, 0⟫ = evalV f a := toBlueprint_result_prec_zero_ast f g a
@[simp] theorem evalV_prec_succ (f g : PrimrecAST) (a m : V) :
    evalV (.prec f g) ⟪a, m + 1⟫ = evalV g ⟪a, ⟪m, evalV (.prec f g) ⟪a, m⟫⟫⟫ :=
  toBlueprint_result_prec_succ_ast f g a m

private theorem add_one_ne_zero (x : V) : x + 1 ≠ 0 := fun h => Nth.zero_ne_add_one x h.symm
private theorem one_ne_zero_V : (1 : V) ≠ 0 := zero_ne_one.symm
private theorem pair_zero_zero : (⟪(0 : V), (0 : V)⟫ : V) = 0 := by simp [pair]

open Classical in
private theorem ite_congr_prop {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {α : Type*} (h : P ↔ Q) (a b : α) :
    (@ite α P dP a b) = (@ite α Q dQ a b) := by
  cases dP with
  | isTrue hp => cases dQ with | isTrue _ => rfl | isFalse hnq => exact absurd (h.mp hp) hnq
  | isFalse hnp => cases dQ with | isTrue hq => exact absurd (h.mpr hq) hnp | isFalse _ => rfl

open Classical in
private theorem ite_one_zero_ne_zero {P : Prop} {dP : Decidable P} :
    (@ite V P dP 1 0) ≠ 0 ↔ P := by
  cases dP with
  | isTrue h => simp [h, one_ne_zero_V]
  | isFalse h => simp [h]

open Classical in
private theorem ite_one_zero_eq_zero {P : Prop} {dP : Decidable P} :
    (@ite V P dP 1 0) = 0 ↔ ¬ P := by
  cases dP with
  | isTrue h => simp [h, one_ne_zero_V]
  | isFalse h => simp [h]

open Classical in
private theorem ite_one_zero_eq_one {P : Prop} {dP : Decidable P} :
    (@ite V P dP 1 0) = 1 ↔ P := by
  cases dP with
  | isTrue h => simp [h]
  | isFalse h => simp [h, zero_ne_one]

private theorem nat_pair_cast (a b : Nat) : ((Nat.pair a b : Nat) : V) = ⟪(a : V), (b : V)⟫ := by
  simpa [nat_pair_eq] using DefinedFunction.sigmaZero_absolute_func V
    (pair_defined (V := Nat)) (pair_defined (V := V)) ![a, b]

private theorem pair_cast (a b : Nat) : ((⟪a, b⟫ : Nat) : V) = ⟪(a : V), (b : V)⟫ := by
  rw [nat_pair_eq, nat_pair_cast]

@[simp] theorem evalV_idAST (n : V) : evalV idAST n = n := by
  rw [idAST.eq_def]; simp

@[simp] theorem evalV_constAST (k : Nat) (n : V) : evalV (constAST k) n = (k : V) := by
  induction k with
  | zero => rw [constAST.eq_def]; simp
  | succ k ih => rw [constAST.eq_def]; simp [ih]

@[simp] theorem evalV_iteAST (c t f : PrimrecAST) (n : V) :
    evalV (iteAST c t f) n = if evalV c n = 0 then evalV f n else evalV t n := by
  rw [iteAST.eq_def]
  rcases zero_or_succ (evalV c n) with h0 | ⟨m, hm⟩
  · simp [h0]
  · simp [hm, add_one_ne_zero]

@[simp] theorem evalV_predAST (n : V) : evalV predAST n = n - 1 := by
  rw [predAST.eq_def]
  rcases zero_or_succ n with rfl | ⟨m, rfl⟩ <;> simp

private theorem evalV_addAST_pair (a b : V) : evalV addAST ⟪a, b⟫ = a + b := by
  induction b using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [addAST.eq_def]; simp
  | succ b ih =>
    rw [addAST.eq_def, evalV_prec_succ, ← addAST.eq_def]
    simp [ih, add_assoc]

@[simp] theorem evalV_addAST (n : V) : evalV addAST n = π₁ n + π₂ n := by
  conv_lhs => rw [← pair_unpair n]
  exact evalV_addAST_pair (π₁ n) (π₂ n)

private theorem evalV_subAST_pair (a b : V) : evalV subAST ⟪a, b⟫ = a - b := by
  induction b using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [subAST.eq_def]; simp
  | succ b ih =>
    rw [subAST.eq_def, evalV_prec_succ, ← subAST.eq_def]
    simp [ih, Arithmetic.sub_sub]

@[simp] theorem evalV_subAST (n : V) : evalV subAST n = π₁ n - π₂ n := by
  conv_lhs => rw [← pair_unpair n]
  exact evalV_subAST_pair (π₁ n) (π₂ n)

private theorem evalV_mulAST_pair (a b : V) : evalV mulAST ⟪a, b⟫ = a * b := by
  induction b using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [mulAST.eq_def]; simp
  | succ b ih =>
    rw [mulAST.eq_def, evalV_prec_succ, ← mulAST.eq_def]
    simp [ih, mul_add, mul_one]

@[simp] theorem evalV_mulAST (n : V) : evalV mulAST n = π₁ n * π₂ n := by
  conv_lhs => rw [← pair_unpair n]
  exact evalV_mulAST_pair (π₁ n) (π₂ n)

@[simp] theorem evalV_pow2AST (n : V) : evalV pow2AST n = Exp.exp n := by
  rw [pow2AST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_zero, evalV_idAST]
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ n ih => rw [evalV_prec_succ, ih]; simp [exp_succ, two_mul]

@[simp] theorem evalV_notBoolAST (n : V) : evalV notBoolAST n = if n = 0 then 1 else 0 := by
  rw [notBoolAST.eq_def]; simp

@[simp] theorem evalV_toBoolAST (n : V) : evalV toBoolAST n = if n = 0 then 0 else 1 := by
  rw [toBoolAST.eq_def]; by_cases h : n = 0 <;> simp [h]

open Classical in
@[simp] theorem evalV_andBoolAST (n : V) :
    evalV andBoolAST n = if π₁ n ≠ 0 ∧ π₂ n ≠ 0 then 1 else 0 := by
  rw [andBoolAST.eq_def]
  by_cases h1 : π₁ n = 0 <;> by_cases h2 : π₂ n = 0 <;> simp [h1, h2]

open Classical in
@[simp] theorem evalV_orBoolAST (n : V) :
    evalV orBoolAST n = if π₁ n ≠ 0 ∨ π₂ n ≠ 0 then 1 else 0 := by
  rw [orBoolAST.eq_def]
  by_cases h1 : π₁ n = 0 <;> by_cases h2 : π₂ n = 0 <;> simp [h1, h2]

open Classical in
@[simp] theorem evalV_leAST (n : V) : evalV leAST n = if π₁ n ≤ π₂ n then 1 else 0 := by
  rw [leAST.eq_def]; simp [sub_eq_zero_iff_le]

open Classical in
@[simp] theorem evalV_ltAST (n : V) : evalV ltAST n = if π₁ n < π₂ n then 1 else 0 := by
  rw [ltAST.eq_def]; simp [succ_le_iff_lt]

open Classical in
@[simp] theorem evalV_eqAST (n : V) : evalV eqAST n = if π₁ n = π₂ n then 1 else 0 := by
  rw [eqAST.eq_def]
  simp only [evalV_comp, evalV_andBoolAST, evalV_pair, evalV_leAST, evalV_right, evalV_left,
    pi₁_pair, pi₂_pair]
  apply ite_congr_prop _ 1 0
  by_cases h1 : π₁ n ≤ π₂ n <;> by_cases h2 : π₂ n ≤ π₁ n
  · exact ⟨fun _ => le_antisymm h1 h2, fun _ => ⟨by simp [h1, one_ne_zero_V], by simp [h2, one_ne_zero_V]⟩⟩
  · exact ⟨fun h => absurd h.2 (by simp [h2]), fun heq => absurd (le_of_eq heq.symm) h2⟩
  · exact ⟨fun h => absurd h.1 (by simp [h1]), fun heq => absurd (le_of_eq heq) h1⟩
  · exact ⟨fun h => absurd h.1 (by simp [h1]), fun heq => absurd (le_of_eq heq) h1⟩

@[simp] theorem evalV_maxAST (n : V) : evalV maxAST n = max (π₁ n) (π₂ n) := by
  rw [maxAST.eq_def]
  simp only [evalV_iteAST, evalV_ltAST, evalV_right, evalV_left]
  rcases lt_or_ge (π₁ n) (π₂ n) with h | h
  · have hite : (if (if π₁ n < π₂ n then (1 : V) else 0) = 0 then π₁ n else π₂ n) = π₂ n := by
      simp [h, one_ne_zero_V]
    rw [hite, max_eq_right (le_of_lt h)]
  · have hite : (if (if π₁ n < π₂ n then (1 : V) else 0) = 0 then π₁ n else π₂ n) = π₁ n := by
      simp [not_lt_of_ge h]
    rw [hite, max_eq_left h]

private theorem evalV_divModAST_aux (b a : V) : evalV divModAST ⟪a, b⟫ = ⟪a / b, a % b⟫ := by
  rw [divModAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_right, evalV_left, pi₁_pair, pi₂_pair]
  induction a using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp [pair_zero_zero]
  | succ a ih =>
    rw [evalV_prec_succ, ih]
    simp only [evalV_iteAST, evalV_comp, evalV_eqAST, evalV_pair, evalV_succ, evalV_right,
      evalV_left, evalV_zero, pi₁_pair, pi₂_pair]
    rcases eq_zero_or_pos b with rfl | hb
    · simp [add_one_ne_zero]
    · have hlt := mod_lt a hb
      have hdm := div_add_mod a b
      by_cases heq : a % b + 1 = b
      · simp only [heq, ↓reduceIte, one_ne_zero_V]
        have ha1 : a + 1 = b * (a / b + 1) := by
          calc a + 1 = b * (a / b) + (a % b + 1) := by rw [← add_assoc, hdm]
            _ = b * (a / b + 1) := by rw [heq, mul_add, mul_one]
        rw [ha1, div_mul_right _ hb, mod_mul_self_right]
      · simp only [heq, ↓reduceIte]
        have hlt' : a % b + 1 < b := lt_of_le_of_ne (succ_le_iff_lt.mpr hlt) heq
        have ha1 : a + 1 = b * (a / b) + (a % b + 1) := by rw [← add_assoc, hdm]
        rw [ha1, div_mul_add_self' _ _ hb, div_eq_zero_of_lt b hlt', add_zero,
          mod_mul_add' _ _ hb, mod_eq_self_of_lt hlt']

@[simp] theorem evalV_divAST (n : V) : evalV divAST n = π₁ n / π₂ n := by
  rw [divAST.eq_def]
  conv_lhs => rw [← pair_unpair n]
  simpa using congrArg pi₁ (evalV_divModAST_aux (π₂ n) (π₁ n))

@[simp] theorem evalV_modAST (n : V) : evalV modAST n = π₁ n % π₂ n := by
  rw [modAST.eq_def]
  conv_lhs => rw [← pair_unpair n]
  simpa using congrArg pi₂ (evalV_divModAST_aux (π₂ n) (π₁ n))

open Classical in
@[simp] theorem evalV_bitTestAST (n : V) : evalV bitTestAST n = if π₂ n ∈ π₁ n then 1 else 0 := by
  rw [bitTestAST.eq_def]
  simp only [evalV_comp, evalV_modAST, evalV_pair, evalV_divAST, evalV_left, evalV_pow2AST,
    evalV_right, evalV_constAST, pi₁_pair, pi₂_pair, Nat.cast_ofNat]
  by_cases hm : π₂ n ∈ π₁ n
  · simp [hm, LenBit.iff_rem.mp hm]
  · simp [hm, not_lenbit_iff_rem.mp hm]

open Classical in
@[simp] theorem evalV_andBoolAST_pair (a b : V) :
    evalV andBoolAST ⟪a, b⟫ = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 :=
  (evalV_andBoolAST ⟪a, b⟫).trans (ite_congr_prop (by simp) 1 0)

open Classical in
@[simp] theorem evalV_orBoolAST_pair (a b : V) :
    evalV orBoolAST ⟪a, b⟫ = if a ≠ 0 ∨ b ≠ 0 then 1 else 0 :=
  (evalV_orBoolAST ⟪a, b⟫).trans (ite_congr_prop (by simp) 1 0)

open Classical in
@[simp] theorem evalV_leAST_pair (a b : V) :
    evalV leAST ⟪a, b⟫ = if a ≤ b then 1 else 0 :=
  (evalV_leAST ⟪a, b⟫).trans (ite_congr_prop (by simp) 1 0)

open Classical in
@[simp] theorem evalV_ltAST_pair (a b : V) :
    evalV ltAST ⟪a, b⟫ = if a < b then 1 else 0 :=
  (evalV_ltAST ⟪a, b⟫).trans (ite_congr_prop (by simp) 1 0)

open Classical in
@[simp] theorem evalV_eqAST_pair (a b : V) :
    evalV eqAST ⟪a, b⟫ = if a = b then 1 else 0 :=
  (evalV_eqAST ⟪a, b⟫).trans (ite_congr_prop (by simp) 1 0)

open Classical in
@[simp] theorem evalV_bitTestAST_pair (a b : V) :
    evalV bitTestAST ⟪a, b⟫ = if b ∈ a then 1 else 0 :=
  (evalV_bitTestAST ⟪a, b⟫).trans (ite_congr_prop (by simp) 1 0)

open Classical in
@[simp] theorem evalV_boundedAllAST (pred : PrimrecAST) (ctx bound : V) :
    evalV (boundedAllAST pred) ⟪ctx, bound⟫ =
      if ∀ i < bound, evalV pred ⟪ctx, i⟫ ≠ 0 then 1 else 0 := by
  have hind : ∀ b : V,
      (evalV (boundedAllAST pred) ⟪ctx, b⟫ = 1 ∧ ∀ i < b, evalV pred ⟪ctx, i⟫ ≠ 0) ∨
      (evalV (boundedAllAST pred) ⟪ctx, b⟫ = 0 ∧ ∃ i < b, evalV pred ⟪ctx, i⟫ = 0) := by
    intro b; induction b using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => left; rw [boundedAllAST.eq_def]; simp
    | succ m ih =>
      have hstep : evalV (boundedAllAST pred) ⟪ctx, m + 1⟫ =
          if evalV (boundedAllAST pred) ⟪ctx, m⟫ ≠ 0 ∧ evalV pred ⟪ctx, m⟫ ≠ 0 then 1 else 0 := by
        rw [boundedAllAST.eq_def, evalV_prec_succ, ← boundedAllAST.eq_def]; simp
      rw [hstep]
      rcases ih with ⟨h1, hall⟩ | ⟨h0, i, hi, hp0⟩
      · by_cases hm : evalV pred ⟪ctx, m⟫ = 0
        · right; exact ⟨by simp [hm], m, by simp, hm⟩
        · left; refine ⟨by simp [h1, hm, one_ne_zero_V], fun i hi => ?_⟩
          rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
          · exact hall i hlt
          · exact hm
      · right; exact ⟨by simp [h0], i, lt_trans hi (by simp), hp0⟩
  rcases hind bound with ⟨h1, hall⟩ | ⟨h0, i, hi, hp0⟩
  · rw [h1]; exact (ite_congr_prop (P := True) ⟨fun _ => hall, fun _ => trivial⟩ 1 0)
  · have hnhall : ¬ ∀ j < bound, evalV pred ⟪ctx, j⟫ ≠ 0 := fun hall => hall i hi hp0
    rw [h0]; exact (ite_congr_prop (P := False) ⟨False.elim, fun hall => hnhall hall⟩ 1 0)

open Classical in
@[simp] theorem evalV_boundedExsAST (pred : PrimrecAST) (ctx bound : V) :
    evalV (boundedExsAST pred) ⟪ctx, bound⟫ =
      if ∃ i < bound, evalV pred ⟪ctx, i⟫ ≠ 0 then 1 else 0 := by
  rw [boundedExsAST.eq_def]
  simp only [evalV_comp, evalV_notBoolAST, evalV_boundedAllAST]
  by_cases hex : ∃ i < bound, evalV pred ⟪ctx, i⟫ ≠ 0
  · have hnot : ¬ ∀ i < bound, (if evalV pred ⟪ctx, i⟫ = 0 then (1 : V) else 0) ≠ 0 := by
      intro hall; obtain ⟨i, hi, hp⟩ := hex; exact hall i hi (by simp [hp])
    simp [hex, hnot]
  · have hall : ∀ i < bound, (if evalV pred ⟪ctx, i⟫ = 0 then (1 : V) else 0) ≠ 0 := by
      intro i hi; have h0 : evalV pred ⟪ctx, i⟫ = 0 := by by_contra h; exact hex ⟨i, hi, h⟩
      simp [h0, one_ne_zero_V]
    simp [hex, hall, one_ne_zero_V]

private theorem evalV_findLtAST_succ (pred : PrimrecAST) (ctx m : V) :
    evalV (findLtAST pred) ⟪ctx, m + 1⟫ =
      if evalV (findLtAST pred) ⟪ctx, m⟫ < m then evalV (findLtAST pred) ⟪ctx, m⟫
      else if evalV pred ⟪ctx, m⟫ = 0 then m + 1 else m := by
  rw [findLtAST.eq_def, evalV_prec_succ, ← findLtAST.eq_def]
  simp only [evalV_iteAST, evalV_comp, evalV_ltAST, evalV_pair, evalV_right, evalV_left,
    evalV_succ, pi₁_pair, pi₂_pair]
  by_cases hlt : evalV (findLtAST pred) ⟪ctx, m⟫ < m <;> simp [hlt, one_ne_zero_V]

private theorem evalV_findLtAST_spec (pred : PrimrecAST) (ctx bound : V) :
    (evalV (findLtAST pred) ⟪ctx, bound⟫ = bound ∧ ∀ i < bound, evalV pred ⟪ctx, i⟫ = 0) ∨
    (evalV (findLtAST pred) ⟪ctx, bound⟫ < bound ∧
      evalV pred ⟪ctx, evalV (findLtAST pred) ⟪ctx, bound⟫⟫ ≠ 0 ∧
      ∀ j < evalV (findLtAST pred) ⟪ctx, bound⟫, evalV pred ⟪ctx, j⟫ = 0) := by
  induction bound using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => left; rw [findLtAST.eq_def]; simp
  | succ m ih =>
    rw [evalV_findLtAST_succ]
    rcases ih with ⟨heq, hall⟩ | ⟨hlt, hp, hmin⟩
    · simp only [heq, _root_.lt_irrefl, ↓reduceIte]
      by_cases hpm : evalV pred ⟪ctx, m⟫ = 0
      · left; refine ⟨by simp [hpm], fun i hi => ?_⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
        · exact hall i h
        · exact hpm
      · right; simp only [hpm, ↓reduceIte]; exact ⟨by simp, hpm, hall⟩
    · right; simp only [hlt, ↓reduceIte]; exact ⟨lt_trans hlt (by simp), hp, hmin⟩

@[simp] theorem evalV_listConsAST (hd tl : V) : evalV listConsAST ⟪hd, tl⟫ = hd ∷ tl := by
  rw [listConsAST.eq_def]; simp [adjoin_def]

@[simp] theorem evalV_listHeadAST (e : V) : evalV listHeadAST e = fstIdx e := by
  rw [listHeadAST.eq_def]
  rcases zero_or_succ e with rfl | ⟨m, rfl⟩
  · simp [fstIdx, pi₁_zero]
  · simp only [evalV_iteAST, evalV_idAST, add_one_ne_zero, ↓reduceIte, evalV_comp, evalV_left,
      evalV_predAST, add_tsub_cancel_right]
    rw [succ_eq_adjoin m, fstIdx_adjoin]

@[simp] theorem evalV_listTailAST (e : V) : evalV listTailAST e = sndIdx e := by
  rw [listTailAST.eq_def]
  rcases zero_or_succ e with rfl | ⟨m, rfl⟩
  · simp [sndIdx, pi₂_zero]
  · simp only [evalV_iteAST, evalV_idAST, add_one_ne_zero, ↓reduceIte, evalV_comp, evalV_right,
      evalV_predAST, add_tsub_cancel_right]
    rw [succ_eq_adjoin m, sndIdx_adjoin]

private theorem evalV_listDropAST_succ (e i : V) :
    evalV listDropAST ⟪e, i + 1⟫ = sndIdx (evalV listDropAST ⟪e, i⟫) := by
  rw [listDropAST.eq_def, evalV_prec_succ, ← listDropAST.eq_def]; simp

private theorem evalV_listDropAST_sndIdx (e i : V) :
    evalV listDropAST ⟪sndIdx e, i⟫ = sndIdx (evalV listDropAST ⟪e, i⟫) := by
  induction i using ISigma1.pi1_succ_induction generalizing e with
  | hP => definability
  | zero => rw [listDropAST.eq_def]; simp
  | succ i ih => rw [evalV_listDropAST_succ, evalV_listDropAST_succ, ih]

private theorem fstIdx_evalV_listDropAST (e i : V) :
    fstIdx (evalV listDropAST ⟪e, i⟫) = e.[i] := by
  induction i using ISigma1.pi1_succ_induction generalizing e with
  | hP => definability
  | zero => rw [listDropAST.eq_def]; simp [nth_zero]
  | succ i ih => rw [evalV_listDropAST_succ, ← evalV_listDropAST_sndIdx, ih, nth_succ]

private theorem len_sndIdx (v : V) : len (sndIdx v) = len v - 1 := by
  rcases nil_or_adjoin v with rfl | ⟨x, w, rfl⟩
  · simp [sndIdx, pi₂_zero]
  · simp

private theorem len_evalV_listDropAST (e i : V) :
    len (evalV listDropAST ⟪e, i⟫) = len e - i := by
  induction i using ISigma1.pi1_succ_induction generalizing e with
  | hP => definability
  | zero => rw [listDropAST.eq_def]; simp
  | succ i ih => rw [evalV_listDropAST_succ, len_sndIdx, ih, Arithmetic.sub_sub]

@[simp] theorem evalV_listGetD0AST (e i : V) : evalV listGetD0AST ⟪e, i⟫ = e.[i] := by
  rw [listGetD0AST.eq_def]; simp [fstIdx_evalV_listDropAST]

@[simp] theorem evalV_listLenAST (e : V) : evalV listLenAST e = len e := by
  rw [listLenAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_idAST, evalV_succ]
  have hzero : ∀ i : V, evalV (.comp notBoolAST listDropAST) ⟪e, i⟫ ≠ 0 ↔ len e ≤ i := fun i => by
    simp only [evalV_comp, evalV_notBoolAST]
    have hl : evalV listDropAST ⟪e, i⟫ = 0 ↔ len e ≤ i := by
      rw [← len_zero_iff_eq_nil, len_evalV_listDropAST, sub_eq_zero_iff_le]
    by_cases h : len e ≤ i <;> simp [hl, h, one_ne_zero_V]
  rcases evalV_findLtAST_spec (.comp notBoolAST listDropAST) e (e + 1) with ⟨_, hall⟩ | ⟨_, hp, hmin⟩
  · exfalso
    have hle : len e < e + 1 := lt_succ_iff_le.mpr (len_le e)
    exact (hzero (len e)).mpr (le_refl _) (hall (len e) hle)
  · apply le_antisymm
    · by_contra hgt
      exact (hzero (len e)).mpr (le_refl _) (hmin (len e) (lt_of_not_ge hgt))
    · exact (hzero _).mp hp

private theorem evalV_listRevAST_spec (e : V) :
    len (evalV listRevAST e) = len e ∧
      ∀ j < len e, (evalV listRevAST e).[j] = e.[len e - (j + 1)] := by
  rw [listRevAST.eq_def, listFoldlAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_zero, evalV_idAST, evalV_left, evalV_right,
    evalV_listLenAST, pi₁_pair, pi₂_pair]
  let p := ⟪(0 : V), ⟪e, 0⟫⟫
  let st := PrimrecAST.comp (.comp listConsAST (.pair (.comp .right .right) (.comp .left .right)))
    (.pair (.comp .left .left) (.pair (.comp .right .right)
      (.comp listGetD0AST (.pair (.comp .left (.comp .right .left)) (.comp .left .right)))))
  let loop := PrimrecAST.prec (.comp .right .right) st
  have hrec : ∀ m : V, len (evalV loop ⟪p, m⟫) = m ∧
      ∀ j < m, (evalV loop ⟪p, m⟫).[j] = e.[m - (j + 1)] := by
    intro m; induction m using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => dsimp only [loop, p]; simp
    | succ m ih =>
      have hs : evalV loop ⟪p, m + 1⟫ = e.[m] ∷ evalV loop ⟪p, m⟫ := by
        dsimp only [loop, st, p]
        rw [evalV_prec_succ]; simp
      rw [hs]; refine ⟨by simp [ih.1], fun j hj => ?_⟩
      rcases zero_or_succ j with rfl | ⟨j, rfl⟩
      · simp
      · have hjm : j < m := by simpa using hj
        rw [nth_adjoin_succ, ih.2 j hjm]
        congr 1; simpa [add_assoc, one_add_one_eq_two] using (add_sub_add m (j + 1) 1).symm
  exact hrec (len e)

@[simp] theorem evalV_listSnocAST (e x : V) : evalV listSnocAST ⟪e, x⟫ = concat e x := by
  rw [listSnocAST.eq_def]
  simp only [evalV_comp, evalV_listConsAST, evalV_pair, evalV_right, evalV_left, pi₁_pair, pi₂_pair]
  have hr1 := evalV_listRevAST_spec e
  let r := x ∷ evalV listRevAST e
  have hr2 := evalV_listRevAST_spec r
  have hlr : len r = len e + 1 := by simp [r, hr1.1]
  apply nth_ext (by rw [hr2.1, hlr, len_concat])
  intro i hi
  rw [hr2.1, hlr] at hi
  rw [hr2.2 i (by rwa [hlr]), hlr]
  have hsub : len e + 1 - (i + 1) = len e - i := add_sub_add (len e) i 1
  rw [hsub]
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
  · rw [concat_nth_lt e x hlt]
    have hpos : 0 < len e - i := pos_sub_iff_lt.mpr hlt
    obtain ⟨k, hk⟩ := zero_or_succ (len e - i) |>.resolve_left (ne_of_gt hpos)
    have hkl : k < len e := lt_of_lt_of_le (lt_add_one k) (hk ▸ sub_le_self (len e) i)
    dsimp only [r]; rw [hk, nth_adjoin_succ, hr1.2 k hkl]
    congr 1
    have h1 : i + (k + 1) = len e := by rw [← hk, add_tsub_self_of_le (le_of_lt hlt)]
    exact sub_remove_left (by rw [← h1, add_comm])
  · simp [r]

@[simp] theorem evalV_listMaxAST (v : V) : evalV listMaxAST v = listMax v := by
  rw [listMaxAST.eq_def, listFoldrAST.eq_def, listFoldlAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_zero, evalV_idAST, evalV_left, evalV_right,
    evalV_listLenAST, pi₁_pair, pi₂_pair]
  let rev := evalV listRevAST v
  have hrev := evalV_listRevAST_spec v
  let p := ⟪(0 : V), ⟪rev, 0⟫⟫
  let st := PrimrecAST.comp (.comp (.comp maxAST .right) (.pair .left (.pair (.comp .right .right) (.comp .left .right))))
    (.pair (.comp .left .left) (.pair (.comp .right .right)
      (.comp listGetD0AST (.pair (.comp .left (.comp .right .left)) (.comp .left .right)))))
  let loop := PrimrecAST.prec (.comp .right .right) st
  have hrec : ∀ m : V, m ≤ len v →
      evalV loop ⟪p, m⟫ ≤ listMax v ∧ ∀ j < m, rev.[j] ≤ evalV loop ⟪p, m⟫ := by
    intro m; induction m using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => intro _; dsimp only [loop, p]; simp
    | succ m ih =>
      intro hm
      have hlt : m < len v := succ_le_iff_lt.mp hm
      obtain ⟨hle, hall⟩ := ih (le_of_lt hlt)
      have hs : evalV loop ⟪p, m + 1⟫ = max rev.[m] (evalV loop ⟪p, m⟫) := by
        dsimp only [loop, st, p]; rw [evalV_prec_succ]; simp
      rw [hs]
      have hrm : rev.[m] ≤ listMax v := by
        rw [hrev.2 m hlt]
        exact nth_le_listMax (Arithmetic.tsub_lt_iff_left (succ_le_iff_lt.mpr hlt) |>.mpr (by simp))
      refine ⟨max_le hrm hle, fun j hj => ?_⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj' | rfl
      · exact le_trans (hall j hj') (le_max_right _ _)
      · exact le_max_left _ _
  rw [hrev.1]
  obtain ⟨hle, hall⟩ := hrec (len v) (le_refl _)
  refine le_antisymm hle (listMaxss_le fun i hi => ?_)
  have hle1 : i + 1 ≤ len v := succ_le_iff_lt.mpr hi
  have hj : len v - (i + 1) < len v := Arithmetic.tsub_lt_iff_left hle1 |>.mpr (by simp)
  have heqi : len v - (len v - (i + 1) + 1) = i := by
    apply sub_remove_left
    symm
    calc i + (len v - (i + 1) + 1) = (i + 1) + (len v - (i + 1)) := by ring
      _ = len v := add_tsub_self_of_le hle1
  have hmem := hall (len v - (i + 1)) hj
  rwa [hrev.2 _ hj, heqi] at hmem

theorem evalV_listBuildAST_spec (elem : PrimrecAST) (ctx n : V) :
    len (evalV (listBuildAST elem) ⟪ctx, n⟫) = n ∧
      ∀ i < n, (evalV (listBuildAST elem) ⟪ctx, n⟫).[i] = evalV elem ⟪ctx, i⟫ := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [listBuildAST.eq_def]; simp
  | succ m ih =>
    have hs : evalV (listBuildAST elem) ⟪ctx, m + 1⟫ =
        concat (evalV (listBuildAST elem) ⟪ctx, m⟫) (evalV elem ⟪ctx, m⟫) := by
      rw [listBuildAST.eq_def, evalV_prec_succ, ← listBuildAST.eq_def]; simp
    rw [hs]; refine ⟨by simp [ih.1], fun i hi => ?_⟩
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
    · rw [concat_nth_lt _ _ (by rwa [ih.1]), ih.2 i hlt]
    · rw [concat_nth_len' _ _ ih.1]

theorem evalV_listMapAST_spec (elem : PrimrecAST) (ctx e : V) :
    len (evalV (listMapAST elem) ⟪ctx, e⟫) = len e ∧
      ∀ i < len e, (evalV (listMapAST elem) ⟪ctx, e⟫).[i] = evalV elem ⟪ctx, e.[i]⟫ := by
  rw [listMapAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_idAST, evalV_listLenAST, evalV_right, pi₂_pair]
  have hb := evalV_listBuildAST_spec
    (.comp elem (.pair (.comp .left .left) (.comp listGetD0AST (.pair (.comp .right .left) .right))))
    ⟪ctx, e⟫ (len e)
  exact ⟨hb.1, fun i hi => by simpa using hb.2 i hi⟩

theorem evalV_strongTableAST_spec (step : PrimrecAST) (ctx n : V) :
    len (evalV (strongTableAST step) ⟪ctx, n⟫) = n ∧
      ∀ j < n, (evalV (strongTableAST step) ⟪ctx, n⟫).[j] = evalV (strongRecAST step) ⟪ctx, j⟫ := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [strongTableAST.eq_def]; simp
  | succ m ih =>
    have hs : evalV (strongTableAST step) ⟪ctx, m + 1⟫ =
        concat (evalV (strongTableAST step) ⟪ctx, m⟫) (evalV (strongRecAST step) ⟪ctx, m⟫) := by
      rw [strongTableAST.eq_def, evalV_prec_succ, ← strongTableAST.eq_def, strongRecAST.eq_def]; simp
    rw [hs]; refine ⟨by simp [ih.1], fun j hj => ?_⟩
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hlt | rfl
    · rw [concat_nth_lt _ _ (by rwa [ih.1]), ih.2 j hlt]
    · rw [concat_nth_len' _ _ ih.1]

theorem evalV_strongRecAST_eq (step : PrimrecAST) (ctx n : V) :
    evalV (strongRecAST step) ⟪ctx, n⟫ =
      evalV step ⟪ctx, ⟪n, evalV (strongTableAST step) ⟪ctx, n⟫⟫⟫ := by
  conv_lhs => rw [strongRecAST.eq_def]
  simp

theorem evalV_strongRecAST_eq' (step : PrimrecAST) (ctx n : V) :
    ∃ tab : V, len tab = n ∧
      (∀ j < n, tab.[j] = evalV (strongRecAST step) ⟪ctx, j⟫) ∧
      evalV (strongRecAST step) ⟪ctx, n⟫ = evalV step ⟪ctx, ⟪n, tab⟫⟫ :=
  ⟨_, (evalV_strongTableAST_spec step ctx n).1, (evalV_strongTableAST_spec step ctx n).2,
    evalV_strongRecAST_eq step ctx n⟩

theorem evalV_strongRec1AST_eq (step : PrimrecAST) (n : V) :
    ∃ hist : V, len hist = n ∧
      (∀ j < n, hist.[j] = evalV (strongRec1AST step) j) ∧
      evalV (strongRec1AST step) n = evalV step ⟪n, hist⟫ := by
  refine ⟨evalV (strongTableAST (.comp step .right)) ⟪0, n⟫,
    (evalV_strongTableAST_spec (.comp step .right) 0 n).1, ?_, ?_⟩
  · intro j hj
    have h := (evalV_strongTableAST_spec (.comp step .right) 0 n).2 j hj
    rw [h, strongRec1AST.eq_def]; simp
  · conv_lhs => rw [strongRec1AST.eq_def]
    simp only [evalV_comp, evalV_pair, evalV_zero, evalV_idAST]
    rw [evalV_strongRecAST_eq]; simp

/-! ### Part 1b: Syntax Recognizers, Transformations, and `checkProofPeanoAST` in `V` -/

theorem evalV_dispatchTagAST_nat (bs : List PrimrecAST) (tag : PrimrecAST) (n : V)
    (k : Nat) (hk : evalV tag n = (k : V)) :
    evalV (dispatchTagAST tag bs) n = match bs[k]? with | some b => evalV b n | none => 0 := by
  induction bs generalizing tag k with
  | nil => rw [dispatchTagAST.eq_def]; simp
  | cons b bs ih =>
    rw [dispatchTagAST.eq_def]
    simp only [evalV_iteAST, evalV_comp, evalV_eqAST, evalV_pair, evalV_zero, pi₁_pair, pi₂_pair, hk]
    cases k with
    | zero => simp [one_ne_zero_V]
    | succ m =>
      have hne : ((m + 1 : Nat) : V) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [hne, ↓reduceIte, List.getElem?_cons_succ]
      exact ih (.comp predAST tag) m (by simp [hk])

theorem evalV_dispatchTagAST_ge (bs : List PrimrecAST) (tag : PrimrecAST) (n : V)
    (hge : (bs.length : V) ≤ evalV tag n) :
    evalV (dispatchTagAST tag bs) n = 0 := by
  induction bs generalizing tag with
  | nil => rw [dispatchTagAST.eq_def]; simp
  | cons b bs ih =>
    rw [dispatchTagAST.eq_def]
    have hpos : (0 : V) < evalV tag n := lt_of_lt_of_le (by simp) hge
    have hne : evalV tag n ≠ 0 := ne_of_gt hpos
    simp only [evalV_iteAST, evalV_comp, evalV_eqAST, evalV_pair, evalV_zero, pi₁_pair, pi₂_pair, hne, ↓reduceIte]
    apply ih (.comp predAST tag)
    simp only [evalV_comp, evalV_predAST]
    exact le_tsub_of_add_le_right (by simpa [Nat.cast_add] using hge)

@[simp] theorem evalV_fstIdxAST (e : V) : evalV fstIdxAST e = fstIdx e := by
  rw [fstIdxAST.eq_def]; simp
@[simp] theorem evalV_sndIdxAST (e : V) : evalV sndIdxAST e = sndIdx e := by
  rw [sndIdxAST.eq_def]; simp

@[simp] theorem evalV_hfsInsertAST (x s : V) : evalV hfsInsertAST ⟪x, s⟫ = insert x s := by
  rw [hfsInsertAST.eq_def]
  simp only [evalV_iteAST, evalV_comp, evalV_eqAST, evalV_bitTestAST, evalV_pair, evalV_right,
    evalV_left, evalV_constAST, evalV_addAST, evalV_pow2AST, pi₁_pair, pi₂_pair, Nat.cast_one]
  by_cases hm : x ∈ s <;> simp [hm, insert_eq, bitInsert, one_ne_zero_V]

open Classical in
@[simp] theorem evalV_hfsSubsetAST (s1 s2 : V) :
    evalV hfsSubsetAST ⟪s1, s2⟫ = if s1 ⊆ s2 then 1 else 0 := by
  rw [hfsSubsetAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_idAST, evalV_left, evalV_boundedAllAST,
    evalV_orBoolAST, evalV_eqAST, evalV_bitTestAST, evalV_right, evalV_zero, evalV_constAST,
    pi₁_pair, pi₂_pair, Nat.cast_one]
  refine ite_congr_prop ⟨fun h x hx => ?_, fun h i _ => ?_⟩ 1 0
  · have hi := h x (lt_of_mem hx)
    by_contra hnx
    simp [hx, hnx, one_ne_zero_V] at hi
  · by_cases hm : i ∈ s1
    · simp [hm, h hm, one_ne_zero_V]
    · simp [hm, one_ne_zero_V]

@[simp] theorem evalV_qqBvarAST (z : V) : evalV qqBvarAST z = ^#z := by rw [qqBvarAST.eq_def]; simp [qqBvar]
@[simp] theorem evalV_qqFvarAST (x : V) : evalV qqFvarAST x = ^&x := by rw [qqFvarAST.eq_def]; simp [qqFvar]
@[simp] theorem evalV_qqFuncAST (k f v : V) : evalV qqFuncAST ⟪k, ⟪f, v⟫⟫ = ^func k f v := by
  rw [qqFuncAST.eq_def]; simp [qqFunc]
@[simp] theorem evalV_qqRelAST (k r v : V) : evalV qqRelAST ⟪k, ⟪r, v⟫⟫ = ^rel k r v := by
  rw [qqRelAST.eq_def]; simp [qqRel]
@[simp] theorem evalV_qqNRelAST (k r v : V) : evalV qqNRelAST ⟪k, ⟪r, v⟫⟫ = ^nrel k r v := by
  rw [qqNRelAST.eq_def]; simp [qqNRel]
@[simp] theorem evalV_qqVerumAST (n : V) : evalV qqVerumAST n = ^⊤ := by
  rw [qqVerumAST.eq_def]; simp [qqVerum, nat_pair_cast]
@[simp] theorem evalV_qqFalsumAST (n : V) : evalV qqFalsumAST n = ^⊥ := by
  rw [qqFalsumAST.eq_def]; simp [qqFalsum, nat_pair_cast]
@[simp] theorem evalV_qqAndAST (p q : V) : evalV qqAndAST ⟪p, q⟫ = p ^⋏ q := by rw [qqAndAST.eq_def]; simp [qqAnd]
@[simp] theorem evalV_qqOrAST (p q : V) : evalV qqOrAST ⟪p, q⟫ = p ^⋎ q := by rw [qqOrAST.eq_def]; simp [qqOr]
@[simp] theorem evalV_qqAllAST (p : V) : evalV qqAllAST p = ^∀ p := by rw [qqAllAST.eq_def]; simp [qqAll]
@[simp] theorem evalV_qqExsAST (p : V) : evalV qqExsAST p = ^∃ p := by rw [qqExsAST.eq_def]; simp [qqExs]

@[simp] theorem evalV_qqAllsAST (p k : V) : evalV qqAllsAST ⟪p, k⟫ = qqAlls p k := by
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => rw [qqAllsAST.eq_def]; simp
  | succ k ih => rw [qqAllsAST.eq_def, evalV_prec_succ, ← qqAllsAST.eq_def]; simp [ih, qqAlls_succ]

@[simp] theorem evalV_fvarVecAST (m : V) : evalV fvarVecAST m = fvarVec m := by
  rw [fvarVecAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_zero, evalV_idAST]
  have hb := evalV_listBuildAST_spec (.comp qqFvarAST .right) 0 m
  apply nth_ext (by rw [hb.1, len_fvarVec])
  intro i hi; rw [hb.1] at hi
  rw [hb.2 i hi, nth_fvarVec m i hi]; simp

open Classical in
@[simp] theorem evalV_isLORFuncAST (k f : V) :
    evalV isLORFuncAST ⟪k, f⟫ = if (ℒₒᵣ).IsFunc k f then 1 else 0 := by
  rw [isLORFuncAST.eq_def]
  simp only [evalV_comp, evalV_andBoolAST, evalV_orBoolAST, evalV_eqAST, evalV_ltAST,
    evalV_pair, evalV_left, evalV_right, evalV_zero, evalV_constAST, pi₁_pair, pi₂_pair,
    Nat.cast_ofNat, ite_one_zero_ne_zero]
  refine ite_congr_prop ?_ 1 0
  have hf2 : f < 2 ↔ f = 0 ∨ f = 1 := by rw [lt_two_iff_le_one, le_one_iff_eq_zero_or_one]
  have hfunc : (ℒₒᵣ).IsFunc k f ↔
      (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1) := by
    simp [Language.IsFunc, Language.isFunc, Language.LORDefinable.func]
  rw [hfunc, hf2]; tauto

open Classical in
@[simp] theorem evalV_isLORRelAST (k r : V) :
    evalV isLORRelAST ⟪k, r⟫ = if (ℒₒᵣ).IsRel k r then 1 else 0 := by
  rw [isLORRelAST.eq_def]
  simp only [evalV_comp, evalV_andBoolAST, evalV_eqAST, evalV_ltAST, evalV_pair, evalV_left,
    evalV_right, evalV_constAST, pi₁_pair, pi₂_pair, Nat.cast_ofNat, ite_one_zero_ne_zero]
  refine ite_congr_prop ?_ 1 0
  have hr2 : r < 2 ↔ r = 0 ∨ r = 1 := by rw [lt_two_iff_le_one, le_one_iff_eq_zero_or_one]
  have hrel : (ℒₒᵣ).IsRel k r ↔ (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) := by
    simp [Language.IsRel, Language.isRel, Language.LORDefinable.rel]
  rw [hrel, hr2]; tauto

open Classical in
@[simp] theorem evalV_isUTermAST (t : V) :
    evalV isUTermAST t = if IsUTerm ℒₒᵣ t then 1 else 0 := by
  have hind : ∀ x : V,
      (evalV isUTermAST x = 1 ∧ IsUTerm ℒₒᵣ x) ∨ (evalV isUTermAST x = 0 ∧ ¬ IsUTerm ℒₒᵣ x) := by
    intro x; induction x using ISigma1.sigma1_order_induction with
    | hP => definability
    | ind t ih =>
      rw [isUTermAST.eq_def, mkIsUTermAST.eq_def]
      obtain ⟨hist, hlen, hget, hrec⟩ := evalV_strongRec1AST_eq _ t
      rw [hrec, evalV_iteAST]
      have hget' : ∀ j < t, hist.[j] = evalV isUTermAST j := fun j hj => by
        rw [hget j hj, ← mkIsUTermAST.eq_def, ← isUTermAST.eq_def]
      rcases zero_or_succ t with rfl | ⟨m, rfl⟩
      · right; simp only [evalV_left, pi₁_pair, ↓reduceIte, evalV_zero, true_and]
        rw [IsUTerm.case_iff]; rintro (⟨z, h⟩ | ⟨x, h⟩ | ⟨k, f, v, _, _, h⟩) <;>
          simp [qqBvar, qqFvar, qqFunc] at h
      · simp only [evalV_left, pi₁_pair, add_one_ne_zero, ↓reduceIte]
        let tag := π₁ m
        rcases lt_or_ge tag (3 : V) with htag | htag
        · have htag' : tag < ORingStructure.numeral 3 := by simpa [numeral_eq_natCast] using htag
          obtain ⟨i, hi⟩ := lt_numeral_iff.mp htag'
          have him : π₁ m = (i.val : V) := by simpa [tag, numeral_eq_natCast] using hi
          rw [evalV_dispatchTagAST_nat _ _ _ i.val (by simp [him])]
          rcases i with ⟨_ | _ | _ | k', hk'⟩
          · have hm : m + 1 = ^#(π₂ m) := by
              rw [qqBvar]; exact congrArg (· + 1) (by conv_lhs => rw [← pair_unpair m, him]; simp)
            left; simp [hm]
          · have hm : m + 1 = ^&(π₂ m) := by
              rw [qqFvar]; exact congrArg (· + 1) (by conv_lhs => rw [← pair_unpair m, him]; simp)
            left; simp [hm]
          · let kv := π₁ (π₂ m); let fv := π₁ (π₂ (π₂ m)); let vv := π₂ (π₂ (π₂ m))
            have hm : m + 1 = ^func kv fv vv := by
              rw [qqFunc]; refine congrArg (· + 1) ?_
              conv_lhs => rw [← pair_unpair m, ← pair_unpair (π₂ m), ← pair_unpair (π₂ (π₂ m))]
              simp [him, kv, fv, vv]
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST,
              evalV_isLORFuncAST, evalV_eqAST, evalV_listLenAST, evalV_boundedAllAST, evalV_listGetD0AST,
              evalV_pair, evalV_left, evalV_right, evalV_predAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
              ite_one_zero_ne_zero]
            rw [hm, IsUTerm.func_iff]
            have hiff : ((ℒₒᵣ).IsFunc kv fv ∧ kv = len vv ∧ ∀ j < kv, hist.[vv.[j]] ≠ 0) ↔
                ((ℒₒᵣ).IsFunc kv fv ∧ IsUTermVec ℒₒᵣ kv vv) := by
              refine ⟨fun ⟨hkf, hkl, hall⟩ => ⟨hkf, hkl, fun j hj => ?_⟩,
                fun ⟨hkf, hkl, hall⟩ => ⟨hkf, hkl, fun j hj => ?_⟩⟩
              · have hlt : vv.[j] < m + 1 := hm ▸ nth_lt_qqFunc_of_lt (hkl ▸ hj)
                rcases ih vv.[j] hlt with ⟨_, hu⟩ | ⟨h0, _⟩
                · exact hu
                · exact absurd (hget' _ hlt ▸ hall j hj) (by simp [h0])
              · have hlt : vv.[j] < m + 1 := hm ▸ nth_lt_qqFunc_of_lt (hkl ▸ hj)
                rcases ih vv.[j] hlt with ⟨h1, _⟩ | ⟨_, hnu⟩
                · rw [hget' _ hlt, h1]; exact one_ne_zero_V
                · exact absurd (hall j hj) hnu
            by_cases hc : (ℒₒᵣ).IsFunc kv fv ∧ IsUTermVec ℒₒᵣ kv vv
            · left; refine ⟨?_, hc⟩
              exact ite_congr_prop (P := (ℒₒᵣ).IsFunc kv fv ∧ kv = len vv ∧ ∀ j < kv, hist.[vv.[j]] ≠ 0)
                (Q := True) ⟨fun _ => trivial, fun _ => hiff.mpr hc⟩ 1 0
            · right; refine ⟨?_, hc⟩
              exact ite_congr_prop (P := (ℒₒᵣ).IsFunc kv fv ∧ kv = len vv ∧ ∀ j < kv, hist.[vv.[j]] ≠ 0)
                (Q := False) ⟨fun h => hc (hiff.mp h), False.elim⟩ 1 0
          · omega
        · rw [evalV_dispatchTagAST_ge _ _ _ (by simpa [tag] using htag)]
          right; refine ⟨rfl, ?_⟩
          dsimp only [tag] at htag
          rw [IsUTerm.case_iff]; rintro (⟨z, h⟩ | ⟨x, h⟩ | ⟨k, f, v, _, _, h⟩) <;>
            (have h1 := congrArg (fun u => π₁ (u - 1)) h;
             simp only [qqBvar, qqFvar, qqFunc, add_tsub_cancel_right, pi₁_pair] at h1;
             have : (3 : V) ≤ _ := h1 ▸ htag; norm_num at this)
  rcases hind t with ⟨h1, hu⟩ | ⟨h0, hnu⟩
  · rw [h1]; exact ite_congr_prop (P := True) ⟨fun _ => hu, fun _ => trivial⟩ 1 0
  · rw [h0]; exact ite_congr_prop (P := False) ⟨False.elim, fun h => hnu h⟩ 1 0

open Classical in
@[simp] theorem evalV_isUTermVecAST (k v : V) :
    evalV isUTermVecAST ⟪k, v⟫ = if IsUTermVec ℒₒᵣ k v then 1 else 0 := by
  rw [isUTermVecAST.eq_def, mkIsUTermVecAST.eq_def]
  simp only [evalV_comp, evalV_andBoolAST, evalV_eqAST, evalV_listLenAST, evalV_boundedAllAST,
    evalV_isUTermAST, evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right, pi₁_pair, pi₂_pair]
  by_cases hkl : k = len v
  · by_cases hall : ∀ i < k, IsUTerm ℒₒᵣ v.[i]
    · have hall' : ∀ i < k, (if IsUTerm ℒₒᵣ v.[i] then (1 : V) else 0) ≠ 0 :=
        fun i hi => by simp [hall i hi, one_ne_zero_V]
      simp [IsUTermVec, hkl, hall, hall', one_ne_zero_V]
    · have hnhall : ¬ ∀ i < k, (if IsUTerm ℒₒᵣ v.[i] then (1 : V) else 0) ≠ 0 :=
        fun h => hall fun i hi => by by_contra hnu; exact h i hi (by simp [hnu])
      simp [IsUTermVec, hkl, hall, hnhall]
  · simp [IsUTermVec, hkl]

theorem evalV_termRecAST (F : V → V → V) (FV : V → V → V → V) (bvarC fvarC funcC : PrimrecAST)
    (ctx : V) (hFdef : 𝚺ᴬ₁-Function₁[V] (F ctx))
    (hnot : ∀ t : V, ¬ IsUTerm ℒₒᵣ t → F ctx t = 0)
    (hvec : ∀ k v : V, IsUTermVec ℒₒᵣ k v → len (FV ctx k v) = k ∧ ∀ i < k, (FV ctx k v).[i] = F ctx v.[i])
    (hb : ∀ z : V, evalV bvarC ⟪ctx, z⟫ = F ctx (^#z))
    (hf : ∀ x : V, evalV fvarC ⟪ctx, x⟫ = F ctx (^&x))
    (hfn : ∀ k f v : V, (ℒₒᵣ).IsFunc k f → IsUTermVec ℒₒᵣ k v →
      evalV funcC ⟪ctx, ⟪k, ⟪f, FV ctx k v⟫⟫⟫ = F ctx (^func k f v))
    (t : V) :
    evalV (termRecAST isUTermAST bvarC fvarC funcC) ⟪ctx, t⟫ = F ctx t := by
  let recAST := termRecAST isUTermAST bvarC fvarC funcC
  have hP : 𝚺ᴬ₁-Predicate[V] (fun x => evalV recAST ⟪ctx, x⟫ = F ctx x) := by definability
  induction t using ISigma1.sigma1_order_induction with
  | hP => exact hP
  | ind t ih =>
    rw [termRecAST.eq_def]
    obtain ⟨tab, _, htab, hrec⟩ := evalV_strongRecAST_eq' _ ctx t
    rw [hrec, evalV_iteAST]
    by_cases ht : IsUTerm ℒₒᵣ t
    · simp only [evalV_comp, evalV_isUTermAST, evalV_left, evalV_right, pi₁_pair, pi₂_pair,
        ht, ↓reduceIte, one_ne_zero_V]
      rcases ht.case with ⟨z, rfl⟩ | ⟨x, rfl⟩ | ⟨k, f, v, hkf, hv, rfl⟩
      · have hq : (^#z : V) - 1 = ⟪0, z⟫ := by simp [qqBvar]
        rw [evalV_dispatchTagAST_nat _ _ _ 0 (by simp [hq])]
        simp [hq, hb]
      · have hq : (^&x : V) - 1 = ⟪1, x⟫ := by simp [qqFvar]
        rw [evalV_dispatchTagAST_nat _ _ _ 1 (by simp [hq])]
        simp [hq, hf]
      · have hq : (^func k f v : V) - 1 = ⟪2, ⟪k, ⟪f, v⟫⟫⟫ := by simp [qqFunc]
        rw [evalV_dispatchTagAST_nat _ _ _ 2 (by simp [hq])]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_pair,
          evalV_left, evalV_right, evalV_predAST, pi₁_pair, pi₂_pair, hq]
        have hmap_eq : evalV (listMapAST (.comp listGetD0AST (.pair .left .right)))
            ⟪tab, v⟫ = FV ctx k v := by
          have hm := evalV_listMapAST_spec (.comp listGetD0AST (.pair .left .right)) tab v
          obtain ⟨hlFV, hnFV⟩ := hvec k v hv
          apply nth_ext' k (hm.1.trans hv.lh.symm) hlFV
          intro i hi
          have hil : i < len v := hv.lh ▸ hi
          have hlt : v.[i] < ^func k f v := nth_lt_qqFunc_of_lt hil
          rw [hm.2 i hil]
          simp only [evalV_comp, evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right, pi₁_pair, pi₂_pair]
          rw [htab _ hlt, ← termRecAST.eq_def, ih _ hlt, hnFV i hi]
        rw [hmap_eq]
        exact hfn k f v hkf hv
    · simp [ht, hnot t ht]

theorem evalV_termRec0AST (F : V → V) (FV : V → V → V) (bvarC fvarC funcC : PrimrecAST)
    (hFdef : 𝚺ᴬ₁-Function₁[V] F)
    (hnot : ∀ t : V, ¬ IsUTerm ℒₒᵣ t → F t = 0)
    (hvec : ∀ k v : V, IsUTermVec ℒₒᵣ k v → len (FV k v) = k ∧ ∀ i < k, (FV k v).[i] = F v.[i])
    (hb : ∀ z : V, evalV bvarC ⟪0, z⟫ = F (^#z))
    (hf : ∀ x : V, evalV fvarC ⟪0, x⟫ = F (^&x))
    (hfn : ∀ k f v : V, (ℒₒᵣ).IsFunc k f → IsUTermVec ℒₒᵣ k v →
      evalV funcC ⟪0, ⟪k, ⟪f, FV k v⟫⟫⟫ = F (^func k f v))
    (t : V) :
    evalV (termRec0AST isUTermAST bvarC fvarC funcC) t = F t := by
  rw [termRec0AST.eq_def]; simp only [evalV_comp, evalV_pair, evalV_zero, evalV_idAST]
  exact evalV_termRecAST (fun _ => F) (fun _ => FV) bvarC fvarC funcC 0 hFdef hnot hvec hb hf hfn t

theorem evalV_mapUTermVec1AST (F : V → V) (FV : V → V → V) (fAST : PrimrecAST)
    (hf : ∀ t : V, evalV fAST t = F t)
    (hnot : ∀ k v : V, ¬ IsUTermVec ℒₒᵣ k v → FV k v = 0)
    (hvec : ∀ k v : V, IsUTermVec ℒₒᵣ k v → len (FV k v) = k ∧ ∀ i < k, (FV k v).[i] = F v.[i])
    (k v : V) :
    evalV (mapUTermVec1AST isUTermVecAST fAST) ⟪k, v⟫ = FV k v := by
  rw [mapUTermVec1AST.eq_def, evalV_iteAST, evalV_isUTermVecAST]
  by_cases hv : IsUTermVec ℒₒᵣ k v
  · simp only [hv, ↓reduceIte, one_ne_zero_V, evalV_comp, evalV_pair, evalV_zero, evalV_right, pi₂_pair]
    have hm := evalV_listMapAST_spec (.comp fAST .right) 0 v
    obtain ⟨hl, hn⟩ := hvec k v hv
    apply nth_ext' k (hm.1.trans hv.lh.symm) hl
    intro i hi; rw [hm.2 i (hv.lh ▸ hi)]; simp [hf, hn i hi]
  · simp [hv, hnot k v hv]

theorem evalV_mapUTermVec2AST (F : V → V → V) (FV : V → V → V → V) (fAST : PrimrecAST)
    (hf : ∀ w t : V, evalV fAST ⟪w, t⟫ = F w t)
    (hnot : ∀ k w v : V, ¬ IsUTermVec ℒₒᵣ k v → FV k w v = 0)
    (hvec : ∀ k w v : V, IsUTermVec ℒₒᵣ k v → len (FV k w v) = k ∧ ∀ i < k, (FV k w v).[i] = F w v.[i])
    (k w v : V) :
    evalV (mapUTermVec2AST isUTermVecAST fAST) ⟪k, ⟪w, v⟫⟫ = FV k w v := by
  rw [mapUTermVec2AST.eq_def, evalV_iteAST]
  simp only [evalV_comp, evalV_isUTermVecAST, evalV_pair, evalV_left, evalV_right, pi₁_pair, pi₂_pair]
  by_cases hv : IsUTermVec ℒₒᵣ k v
  · simp only [hv, ↓reduceIte, one_ne_zero_V]
    have hm := evalV_listMapAST_spec fAST w v
    obtain ⟨hl, hn⟩ := hvec k w v hv
    apply nth_ext' k (hm.1.trans hv.lh.symm) hl
    intro i hi; rw [hm.2 i (hv.lh ▸ hi), hf, hn i hi]
  · simp [hv, hnot k w v hv]

@[simp] theorem evalV_termBVAST (t : V) : evalV termBVAST t = termBV ℒₒᵣ t := by
  rw [termBVAST.eq_def]
  exact evalV_termRec0AST (termBV (V := V) ℒₒᵣ) (termBVVec (V := V) ℒₒᵣ) _ _ _ (by definability)
    (fun _ h => IsUTerm.BV.construction.result_prop_not ℒₒᵣ ![] h)
    (fun _ _ hv => ⟨len_termBVVec hv, fun _ hi => nth_termBVVec hv hi⟩)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ hkf hv => by simp [termBV_func hkf hv]) t

@[simp] theorem evalV_termBVVecAST (k v : V) : evalV termBVVecAST ⟪k, v⟫ = termBVVec ℒₒᵣ k v := by
  rw [termBVVecAST.eq_def]
  exact evalV_mapUTermVec1AST _ _ termBVAST evalV_termBVAST
    (fun _ _ h => IsUTerm.BV.construction.resultVec_of_not ℒₒᵣ ![] h)
    (fun _ _ hv => ⟨len_termBVVec hv, fun _ hi => nth_termBVVec hv hi⟩) k v

open Classical in
@[simp] theorem evalV_isSemitermAST (n t : V) :
    evalV isSemitermAST ⟪n, t⟫ = if IsSemiterm ℒₒᵣ n t then 1 else 0 := by
  rw [isSemitermAST.eq_def, mkIsSemitermAST.eq_def]
  simp only [evalV_comp, evalV_andBoolAST, evalV_isUTermAST, evalV_leAST, evalV_termBVAST,
    evalV_pair, evalV_right, evalV_left, pi₁_pair, pi₂_pair, IsSemiterm.def]
  by_cases hu : IsUTerm ℒₒᵣ t <;> by_cases hle : termBV ℒₒᵣ t ≤ n <;> simp [hu, hle, one_ne_zero_V]

@[simp] theorem evalV_termShiftAST (t : V) : evalV termShiftAST t = termShift ℒₒᵣ t := by
  rw [termShiftAST.eq_def]
  exact evalV_termRec0AST (termShift (V := V) ℒₒᵣ) (termShiftVec (V := V) ℒₒᵣ) _ _ _ (by definability)
    (fun _ h => TermShift.construction.result_prop_not ℒₒᵣ ![] h)
    (fun _ _ hv => ⟨len_termShiftVec hv, fun _ hi => nth_termShiftVec hv hi⟩)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ hkf hv => by simp [termShift_func hkf hv]) t

@[simp] theorem evalV_termShiftVecAST (k v : V) : evalV termShiftVecAST ⟪k, v⟫ = termShiftVec ℒₒᵣ k v := by
  rw [termShiftVecAST.eq_def]
  exact evalV_mapUTermVec1AST _ _ termShiftAST evalV_termShiftAST
    (fun _ _ h => TermShift.construction.resultVec_of_not ℒₒᵣ ![] h)
    (fun _ _ hv => ⟨len_termShiftVec hv, fun _ hi => nth_termShiftVec hv hi⟩) k v

@[simp] theorem evalV_termBShiftAST (t : V) : evalV termBShiftAST t = termBShift ℒₒᵣ t := by
  rw [termBShiftAST.eq_def]
  exact evalV_termRec0AST (termBShift (V := V) ℒₒᵣ) (termBShiftVec (V := V) ℒₒᵣ) _ _ _ (by definability)
    (fun _ h => TermBShift.construction.result_prop_not ℒₒᵣ ![] h)
    (fun _ _ hv => ⟨len_termBShiftVec hv, fun _ hi => nth_termBShiftVec hv hi⟩)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ hkf hv => by simp [termBShift_func hkf hv]) t

@[simp] theorem evalV_termBShiftVecAST (k v : V) : evalV termBShiftVecAST ⟪k, v⟫ = termBShiftVec ℒₒᵣ k v := by
  rw [termBShiftVecAST.eq_def]
  exact evalV_mapUTermVec1AST _ _ termBShiftAST evalV_termBShiftAST
    (fun _ _ h => TermBShift.construction.resultVec_of_not ℒₒᵣ ![] h)
    (fun _ _ hv => ⟨len_termBShiftVec hv, fun _ hi => nth_termBShiftVec hv hi⟩) k v

@[simp] theorem evalV_qVecAST (w : V) : evalV qVecAST w = qVec ℒₒᵣ w := by
  rw [qVecAST.eq_def, mkQVecAST.eq_def]; simp [qVec]

@[simp] theorem evalV_termSubstAST (w t : V) : evalV termSubstAST ⟪w, t⟫ = termSubst ℒₒᵣ w t := by
  rw [termSubstAST.eq_def]
  exact evalV_termRecAST (termSubst (V := V) ℒₒᵣ) (fun w' k' v' => termSubstVec (V := V) ℒₒᵣ k' w' v')
    _ _ _ w (by definability)
    (fun _ h => TermSubst.construction.result_prop_not ℒₒᵣ ![w] h)
    (fun _ _ hv => ⟨len_termSubstVec hv, fun _ hi => nth_termSubstVec hv hi⟩)
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ _ hkf hv => by simp [termSubst_func hkf hv]) t

@[simp] theorem evalV_termSubstVecAST (k w v : V) :
    evalV termSubstVecAST ⟪k, ⟪w, v⟫⟫ = termSubstVec ℒₒᵣ k w v := by
  rw [termSubstVecAST.eq_def]
  exact evalV_mapUTermVec2AST _ _ termSubstAST evalV_termSubstAST
    (fun _ w' _ h => TermSubst.construction.resultVec_of_not ℒₒᵣ ![w'] h)
    (fun _ _ _ hv => ⟨len_termSubstVec hv, fun _ hi => nth_termSubstVec hv hi⟩) k w v

private theorem isUFormula_succ_tag {m : V} (hu : IsUFormula ℒₒᵣ (m + 1)) :
    ∃ k : Fin 8, π₁ m = (k.val : V) ∧ ((k.val = 2 ∨ k.val = 3) → π₂ m = 0) := by
  rcases IsUFormula.case_iff.mp hu with
    ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | h | h | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact ⟨0, by simpa [qqRel] using congrArg pi₁ (add_right_cancel h), by rintro (h | h) <;> cases h⟩
  · exact ⟨1, by simpa [qqNRel] using congrArg pi₁ (add_right_cancel h), by rintro (h | h) <;> cases h⟩
  · have hm := add_right_cancel h
    exact ⟨2, by simpa [qqVerum] using congrArg pi₁ hm, fun _ => by simpa [qqVerum] using congrArg pi₂ hm⟩
  · have hm := add_right_cancel h
    exact ⟨3, by simpa [qqFalsum] using congrArg pi₁ hm, fun _ => by simpa [qqFalsum] using congrArg pi₂ hm⟩
  · exact ⟨4, by simpa [qqAnd] using congrArg pi₁ (add_right_cancel h), by rintro (h | h) <;> cases h⟩
  · exact ⟨5, by simpa [qqOr] using congrArg pi₁ (add_right_cancel h), by rintro (h | h) <;> cases h⟩
  · exact ⟨6, by simpa [qqAll] using congrArg pi₁ (add_right_cancel h), by rintro (h | h) <;> cases h⟩
  · exact ⟨7, by simpa [qqExs] using congrArg pi₁ (add_right_cancel h), by rintro (h | h) <;> cases h⟩

open Classical in
@[simp] theorem evalV_isUFormulaAST (p : V) :
    evalV isUFormulaAST p = if IsUFormula ℒₒᵣ p then 1 else 0 := by
  have hind : ∀ x : V,
      (evalV isUFormulaAST x = 1 ∧ IsUFormula ℒₒᵣ x) ∨ (evalV isUFormulaAST x = 0 ∧ ¬ IsUFormula ℒₒᵣ x) := by
    intro x; induction x using ISigma1.sigma1_order_induction with
    | hP => definability
    | ind p ih =>
      rw [isUFormulaAST.eq_def, mkIsUFormulaAST.eq_def]
      obtain ⟨hist, _, hget, hrec⟩ := evalV_strongRec1AST_eq _ p
      rw [hrec, evalV_iteAST]
      have hget' : ∀ j < p, hist.[j] = evalV isUFormulaAST j := fun j hj => by
        rw [hget j hj, ← mkIsUFormulaAST.eq_def, ← isUFormulaAST.eq_def]
      rcases zero_or_succ p with rfl | ⟨m, rfl⟩
      · exact Or.inr ⟨by simp, IsUFormula.not_zero⟩
      · simp only [evalV_left, pi₁_pair, add_one_ne_zero, ↓reduceIte]
        have hrest : π₂ m < m + 1 := lt_succ_iff_le.mpr (pi₂_le_self m)
        have hp1 : π₁ (π₂ m) < m + 1 := lt_of_le_of_lt (pi₁_le_self (π₂ m)) hrest
        have hp2 : π₂ (π₂ m) < m + 1 := lt_of_le_of_lt (pi₂_le_self (π₂ m)) hrest
        have hleaf (P : Prop) {dP : Decidable P} :
            (@ite V P dP 1 0 = 1 ∧ P) ∨ (@ite V P dP 1 0 = 0 ∧ ¬ P) := by
          by_cases hc : P
          · exact Or.inl ⟨ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => hc⟩ 1 0, hc⟩
          · exact Or.inr ⟨ite_congr_prop (Q := False) ⟨hc, False.elim⟩ 1 0, hc⟩
        have hbin :
            ((if evalV isUFormulaAST (π₁ (π₂ m)) ≠ 0 ∧ evalV isUFormulaAST (π₂ (π₂ m)) ≠ 0 then (1 : V) else 0) = 1 ∧
              (IsUFormula ℒₒᵣ (π₁ (π₂ m)) ∧ IsUFormula ℒₒᵣ (π₂ (π₂ m)))) ∨
            ((if evalV isUFormulaAST (π₁ (π₂ m)) ≠ 0 ∧ evalV isUFormulaAST (π₂ (π₂ m)) ≠ 0 then (1 : V) else 0) = 0 ∧
              ¬ (IsUFormula ℒₒᵣ (π₁ (π₂ m)) ∧ IsUFormula ℒₒᵣ (π₂ (π₂ m)))) := by
          rcases ih _ hp1 with ⟨h1a, hua⟩ | ⟨h0a, hnua⟩ <;>
            rcases ih _ hp2 with ⟨h1b, hub⟩ | ⟨h0b, hnub⟩
          · exact Or.inl ⟨ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨h1a ▸ one_ne_zero_V, h1b ▸ one_ne_zero_V⟩⟩ 1 0, hua, hub⟩
          · exact Or.inr ⟨ite_congr_prop (Q := False) ⟨fun h => h.2 h0b, False.elim⟩ 1 0, fun h => hnub h.2⟩
          · exact Or.inr ⟨ite_congr_prop (Q := False) ⟨fun h => h.1 h0a, False.elim⟩ 1 0, fun h => hnua h.1⟩
          · exact Or.inr ⟨ite_congr_prop (Q := False) ⟨fun h => h.1 h0a, False.elim⟩ 1 0, fun h => hnua h.1⟩
        rcases lt_or_ge (π₁ m) (8 : V) with htag | htag
        · obtain ⟨i, hi⟩ := lt_numeral_iff.mp (show π₁ m < ORingStructure.numeral 8 by simpa [numeral_eq_natCast] using htag)
          have him : π₁ m = (i.val : V) := by simpa [numeral_eq_natCast] using hi
          rw [evalV_dispatchTagAST_nat _ _ _ i.val (by simp [him])]
          rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, hk'⟩
          · have hm : m + 1 = ^rel (π₁ (π₂ m)) (π₁ (π₂ (π₂ m))) (π₂ (π₂ (π₂ m))) := by
              rw [qqRel]; refine congrArg (fun x : V => x + 1) ?_
              conv_lhs => rw [← pair_unpair m, ← pair_unpair (π₂ m), ← pair_unpair (π₂ (π₂ m))]
              simp [him]
            simp only [List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair, evalV_isLORRelAST,
              evalV_isUTermVecAST, evalV_pair, evalV_left, evalV_right, evalV_predAST, pi₁_pair, pi₂_pair,
              add_tsub_cancel_right, ite_one_zero_ne_zero]
            rw [hm, IsUFormula.rel];             exact hleaf _
          · have hm : m + 1 = ^nrel (π₁ (π₂ m)) (π₁ (π₂ (π₂ m))) (π₂ (π₂ (π₂ m))) := by
              rw [qqNRel]; refine congrArg (fun x : V => x + 1) ?_
              conv_lhs => rw [← pair_unpair m, ← pair_unpair (π₂ m), ← pair_unpair (π₂ (π₂ m))]
              simp [him]
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
              evalV_isLORRelAST, evalV_isUTermVecAST, evalV_pair, evalV_left, evalV_right, evalV_predAST,
              pi₁_pair, pi₂_pair, add_tsub_cancel_right, ite_one_zero_ne_zero]
            rw [hm, IsUFormula.nrel];             exact hleaf _
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_eqAST_pair,
              evalV_pair, evalV_left, evalV_right, evalV_predAST, evalV_zero, pi₁_pair, pi₂_pair, add_tsub_cancel_right]
            by_cases hr0 : π₂ m = 0
            · have hm : m + 1 = ^⊤ := by rw [qqVerum]; exact congrArg (fun x : V => x + 1) (by (conv_lhs => rw [← pair_unpair m, him, hr0]); simp)
              exact Or.inl ⟨ite_congr_prop (P := π₂ m = 0) (Q := True) ⟨fun _ => trivial, fun _ => hr0⟩ 1 0, by simp [hm]⟩
            · refine Or.inr ⟨ite_congr_prop (P := π₂ m = 0) (Q := False) ⟨hr0, False.elim⟩ 1 0, fun hu => hr0 ?_⟩
              obtain ⟨k, hm, hz⟩ := isUFormula_succ_tag hu
              exact hz (Or.inl (by exact_mod_cast hm.symm.trans him))
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_eqAST_pair,
              evalV_pair, evalV_left, evalV_right, evalV_predAST, evalV_zero, pi₁_pair, pi₂_pair, add_tsub_cancel_right]
            by_cases hr0 : π₂ m = 0
            · have hm : m + 1 = ^⊥ := by rw [qqFalsum]; exact congrArg (fun x : V => x + 1) (by (conv_lhs => rw [← pair_unpair m, him, hr0]); simp)
              exact Or.inl ⟨ite_congr_prop (P := π₂ m = 0) (Q := True) ⟨fun _ => trivial, fun _ => hr0⟩ 1 0, by simp [hm]⟩
            · refine Or.inr ⟨ite_congr_prop (P := π₂ m = 0) (Q := False) ⟨hr0, False.elim⟩ 1 0, fun hu => hr0 ?_⟩
              obtain ⟨k, hm, hz⟩ := isUFormula_succ_tag hu
              exact hz (Or.inr (by exact_mod_cast hm.symm.trans him))
          · have hm : m + 1 = (π₁ (π₂ m)) ^⋏ (π₂ (π₂ m)) := by
              rw [qqAnd]; refine congrArg (fun x : V => x + 1) (by (conv_lhs => rw [← pair_unpair m, ← pair_unpair (π₂ m)]); simp [him])
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
              evalV_listGetD0AST, evalV_pair, evalV_right, evalV_left, evalV_predAST, pi₁_pair, pi₂_pair,
              add_tsub_cancel_right, hget' _ hp1, hget' _ hp2]
            rw [hm, IsUFormula.and];             exact hbin
          · have hm : m + 1 = (π₁ (π₂ m)) ^⋎ (π₂ (π₂ m)) := by
              rw [qqOr]; refine congrArg (fun x : V => x + 1) (by (conv_lhs => rw [← pair_unpair m, ← pair_unpair (π₂ m)]); simp [him])
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
              evalV_listGetD0AST, evalV_pair, evalV_right, evalV_left, evalV_predAST, pi₁_pair, pi₂_pair,
              add_tsub_cancel_right, hget' _ hp1, hget' _ hp2]
            rw [hm, IsUFormula.or];             exact hbin
          · have hm : m + 1 = ^∀ (π₂ m) := by rw [qqAll]; exact congrArg (fun x : V => x + 1) (by (conv_lhs => rw [← pair_unpair m, him]); simp)
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_listGetD0AST,
              evalV_pair, evalV_right, evalV_left, evalV_predAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
              hget' _ hrest]
            rw [hm, IsUFormula.all];             exact ih _ hrest
          · have hm : m + 1 = ^∃ (π₂ m) := by rw [qqExs]; exact congrArg (fun x : V => x + 1) (by (conv_lhs => rw [← pair_unpair m, him]); simp)
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_listGetD0AST,
              evalV_pair, evalV_right, evalV_left, evalV_predAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
              hget' _ hrest]
            rw [hm, IsUFormula.ex];             exact ih _ hrest
          · omega
        · rw [evalV_dispatchTagAST_ge _ _ _ (by simpa using htag)]
          refine Or.inr ⟨rfl, fun hu => ?_⟩
          obtain ⟨k, hm, _⟩ := isUFormula_succ_tag hu
          exact not_le_of_gt (by exact_mod_cast k.isLt : (k.val : V) < 8) (hm ▸ htag)
  rcases hind p with ⟨h1, hu⟩ | ⟨h0, hnu⟩
  · rw [h1]; exact ite_congr_prop (P := True) ⟨fun _ => hu, fun _ => trivial⟩ 1 0
  · rw [h0]; exact ite_congr_prop (P := False) ⟨False.elim, fun h => hnu h⟩ 1 0
theorem evalV_uformulaRec1AST (F : V → V)
    (relC nrelC verV falV andC orC allC exsC : PrimrecAST)
    (hFdef : 𝚺ᴬ₁-Function₁[V] F)
    (hnot : ∀ p : V, ¬ IsUFormula ℒₒᵣ p → F p = 0)
    (hrel : ∀ k r v : V, (ℒₒᵣ).IsRel k r → IsUTermVec ℒₒᵣ k v → evalV relC ⟪k, ⟪r, v⟫⟫ = F (^rel k r v))
    (hnrel : ∀ k r v : V, (ℒₒᵣ).IsRel k r → IsUTermVec ℒₒᵣ k v → evalV nrelC ⟪k, ⟪r, v⟫⟫ = F (^nrel k r v))
    (hver : ∀ n : V, evalV verV n = F (^⊤)) (hfal : ∀ n : V, evalV falV n = F (^⊥))
    (hand : ∀ p1 p2 : V, IsUFormula ℒₒᵣ p1 → IsUFormula ℒₒᵣ p2 → evalV andC ⟪F p1, F p2⟫ = F (p1 ^⋏ p2))
    (hor : ∀ p1 p2 : V, IsUFormula ℒₒᵣ p1 → IsUFormula ℒₒᵣ p2 → evalV orC ⟪F p1, F p2⟫ = F (p1 ^⋎ p2))
    (hall : ∀ p1 : V, IsUFormula ℒₒᵣ p1 → evalV allC (F p1) = F (^∀ p1))
    (hexs : ∀ p1 : V, IsUFormula ℒₒᵣ p1 → evalV exsC (F p1) = F (^∃ p1))
    (p : V) :
    evalV (uformulaRec1AST isUFormulaAST relC nrelC verV falV andC orC allC exsC) p = F p := by
  let recAST := uformulaRec1AST isUFormulaAST relC nrelC verV falV andC orC allC exsC
  have hP : 𝚺ᴬ₁-Predicate[V] (fun x => evalV recAST x = F x) := by definability
  induction p using ISigma1.sigma1_order_induction with
  | hP => exact hP
  | ind p ih =>
    rw [uformulaRec1AST.eq_def]
    obtain ⟨hist, _, hget, hrec⟩ := evalV_strongRec1AST_eq _ p
    rw [hrec, evalV_iteAST]
    have hget' : ∀ j < p, hist.[j] = F j := fun j hj => by
      rw [hget j hj, ← uformulaRec1AST.eq_def, ih j hj]
    by_cases hp : IsUFormula ℒₒᵣ p
    · simp only [evalV_comp, evalV_isUFormulaAST, evalV_left, pi₁_pair, hp, ↓reduceIte, one_ne_zero_V]
      rcases hp.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
        ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩
      · have hq : (^rel k r v : V) - 1 = ⟪0, ⟪k, ⟪r, v⟫⟫⟫ := by simp [qqRel]
        rw [evalV_dispatchTagAST_nat _ _ _ 0 (by simp [hq])]; simp [hq, hrel k r v hr hv]
      · have hq : (^nrel k r v : V) - 1 = ⟪1, ⟪k, ⟪r, v⟫⟫⟫ := by simp [qqNRel]
        rw [evalV_dispatchTagAST_nat _ _ _ 1 (by simp [hq])]; simp [hq, hnrel k r v hr hv]
      · have hq : (^⊤ : V) - 1 = ⟪2, 0⟫ := by simp [qqVerum]
        rw [evalV_dispatchTagAST_nat _ _ _ 2 (by simp [hq])]; simp [hver]
      · have hq : (^⊥ : V) - 1 = ⟪3, 0⟫ := by simp [qqFalsum]
        rw [evalV_dispatchTagAST_nat _ _ _ 3 (by simp [hq])]; simp [hfal]
      · have h1 : p1 < p1 ^⋏ p2 := lt_K!_left p1 p2
        have h2 : p2 < p1 ^⋏ p2 := lt_K!_right p1 p2
        have hq : (p1 ^⋏ p2 : V) - 1 = ⟪4, ⟪p1, p2⟫⟫ := by simp [qqAnd]
        rw [evalV_dispatchTagAST_nat _ _ _ 4 (by simp [hq])]
        simp [hq, hget' p1 h1, hget' p2 h2, hand p1 p2 hp1 hp2]
      · have h1 : p1 < p1 ^⋎ p2 := lt_or_left p1 p2
        have h2 : p2 < p1 ^⋎ p2 := lt_or_right p1 p2
        have hq : (p1 ^⋎ p2 : V) - 1 = ⟪5, ⟪p1, p2⟫⟫ := by simp [qqOr]
        rw [evalV_dispatchTagAST_nat _ _ _ 5 (by simp [hq])]
        simp [hq, hget' p1 h1, hget' p2 h2, hor p1 p2 hp1 hp2]
      · have h1 : p1 < ^∀ p1 := lt_forall p1
        have hq : (^∀ p1 : V) - 1 = ⟪6, p1⟫ := by simp [qqAll]
        rw [evalV_dispatchTagAST_nat _ _ _ 6 (by simp [hq])]
        simp [hq, hget' p1 h1, hall p1 hp1]
      · have h1 : p1 < ^∃ p1 := lt_exists p1
        have hq : (^∃ p1 : V) - 1 = ⟪7, p1⟫ := by simp [qqExs]
        rw [evalV_dispatchTagAST_nat _ _ _ 7 (by simp [hq])]
        simp [hq, hget' p1 h1, hexs p1 hp1]
    · simp [hp, hnot p hp]

private theorem sup_eq_max_V (a b : V) : a ⊔ b = max a b := rfl

@[simp] theorem evalV_bvAST (p : V) : evalV bvAST p = bv ℒₒᵣ p := by
  rw [bvAST.eq_def, mkBvAST.eq_def]
  exact evalV_uformulaRec1AST (bv (V := V) ℒₒᵣ) _ _ _ _ _ _ _ _ (by definability)
    (fun _ h => bv_eq_of_not_isUFormula h)
    (fun _ _ _ hr hv => by simp [bv_rel hr hv])
    (fun _ _ _ hr hv => by simp [bv_nrel hr hv])
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ hp1 hp2 => by simp [bv_and hp1 hp2, sup_eq_max_V])
    (fun _ _ hp1 hp2 => by simp [bv_or hp1 hp2, sup_eq_max_V])
    (fun _ hp1 => by simp [bv_all hp1])
    (fun _ hp1 => by simp [bv_ex hp1]) p

open Classical in
@[simp] theorem evalV_isSemiformulaAST (n p : V) :
    evalV isSemiformulaAST ⟪n, p⟫ = if IsSemiformula ℒₒᵣ n p then 1 else 0 := by
  rw [isSemiformulaAST.eq_def, mkIsSemiformulaAST.eq_def]
  simp only [evalV_comp, evalV_andBoolAST, evalV_isUFormulaAST, evalV_leAST, evalV_bvAST,
    evalV_pair, evalV_right, evalV_left, pi₁_pair, pi₂_pair, isSemiformula_iff]
  by_cases hu : IsUFormula ℒₒᵣ p <;> by_cases hle : bv ℒₒᵣ p ≤ n <;> simp [hu, hle, one_ne_zero_V]

open Classical in
@[simp] theorem evalV_isFormulaSetAST (s : V) :
    evalV isFormulaSetAST s = if IsFormulaSet ℒₒᵣ s then 1 else 0 := by
  rw [isFormulaSetAST.eq_def, mkIsFormulaSetAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_idAST, evalV_boundedAllAST, evalV_orBoolAST,
    evalV_eqAST, evalV_bitTestAST, evalV_zero, evalV_isSemiformulaAST, evalV_right, pi₁_pair, pi₂_pair,
    ite_one_zero_ne_zero, ite_one_zero_eq_zero]
  refine ite_congr_prop ⟨fun h p hp => ?_, fun h p _ => ?_⟩ 1 0
  · exact (h p (lt_of_mem hp)).resolve_left (not_not.mpr hp)
  · by_cases hm : p ∈ s
    · exact Or.inr (h p hm)
    · exact Or.inl hm

@[simp] theorem evalV_negCodeAST (p : V) : evalV negCodeAST p = Bootstrapping.neg ℒₒᵣ p := by
  rw [negCodeAST.eq_def, mkNegCodeAST.eq_def]
  exact evalV_uformulaRec1AST (Bootstrapping.neg (V := V) ℒₒᵣ) _ _ _ _ _ _ _ _ (by definability)
    (fun _ h => neg_not_uformula h)
    (fun _ _ _ hr hv => by simp [hr, hv]) (fun _ _ _ hr hv => by simp [hr, hv])
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ hp1 hp2 => by simp [hp1, hp2]) (fun _ _ hp1 hp2 => by simp [hp1, hp2])
    (fun _ hp1 => by simp [hp1]) (fun _ hp1 => by simp [hp1]) p

@[simp] theorem evalV_impCodeAST (p q : V) : evalV impCodeAST ⟪p, q⟫ = Bootstrapping.imp ℒₒᵣ p q := by
  rw [impCodeAST.eq_def, mkImpCodeAST.eq_def]; simp [Bootstrapping.imp]

@[simp] theorem evalV_shiftCodeAST (p : V) : evalV shiftCodeAST p = Bootstrapping.shift ℒₒᵣ p := by
  rw [shiftCodeAST.eq_def, mkShiftCodeAST.eq_def]
  exact evalV_uformulaRec1AST (Bootstrapping.shift (V := V) ℒₒᵣ) _ _ _ _ _ _ _ _ (by definability)
    (fun _ h => shift_not_uformula h)
    (fun _ _ _ hr hv => by simp [hr, hv]) (fun _ _ _ hr hv => by simp [hr, hv])
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ hp1 hp2 => by simp [hp1, hp2]) (fun _ _ hp1 hp2 => by simp [hp1, hp2])
    (fun _ hp1 => by simp [hp1]) (fun _ hp1 => by simp [hp1]) p

open Classical in
@[simp] theorem evalV_setShiftCodeAST (s : V) :
    evalV setShiftCodeAST s = Bootstrapping.setShift ℒₒᵣ s := by
  rw [setShiftCodeAST.eq_def, mkSetShiftCodeAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_idAST]
  let step := iteAST (eq2AST (.comp bitTestAST (.pair .left (.comp .left .right))) (constAST 1))
    (.comp hfsInsertAST (.pair (.comp shiftCodeAST (.comp .left .right)) (.comp .right .right))) (.comp .right .right)
  have hmem : ∀ y m : V, y ∈ evalV (.prec .zero step) ⟪s, m⟫ ↔
      ∃ x < m, x ∈ s ∧ y = Bootstrapping.shift ℒₒᵣ x := by
    intro y m; induction m using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => simp
    | succ m ih =>
      rw [evalV_prec_succ]
      have hstep_eval : evalV step ⟪s, ⟪m, evalV (.prec .zero step) ⟪s, m⟫⟫⟫ =
          if m ∈ s then Bootstrapping.shift ℒₒᵣ m ⫽ evalV (.prec .zero step) ⟪s, m⟫
          else evalV (.prec .zero step) ⟪s, m⟫ := by
        dsimp only [step, eq2AST]
        rw [evalV_iteAST]
        by_cases hm : m ∈ s <;> simp [hm, one_ne_zero_V]
      rw [hstep_eval]
      by_cases hm : m ∈ s
      · simp [hm, ih]
        exact ⟨fun | Or.inl hy => ⟨m, by simp, hm, hy⟩ | Or.inr ⟨x, hx, hxs, hy⟩ => ⟨x, lt_trans hx (by simp), hxs, hy⟩,
          fun ⟨x, hx, hxs, hy⟩ => by
            rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with hlt | rfl
            · exact Or.inr ⟨x, hlt, hxs, hy⟩
            · exact Or.inl hy⟩
      · simp [hm, ih]
        exact ⟨fun ⟨x, hx, hxs, hy⟩ => ⟨x, lt_trans hx (by simp), hxs, hy⟩,
          fun ⟨x, hx, hxs, hy⟩ => ⟨x, by
            rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with hlt | rfl
            · exact hlt
            · exact absurd hxs hm, hxs, hy⟩⟩
  apply mem_ext; intro y; rw [hmem y s, mem_setShift_iff]
  exact ⟨fun ⟨x, _, hxs, hy⟩ => ⟨x, hxs, hy⟩, fun ⟨x, hxs, hy⟩ => ⟨x, lt_of_mem hxs, hxs, hy⟩⟩

private theorem evalV_mkSubstStepAST (w e hSame hNext : V)
    (hsame : ∀ j < e, hSame.[j] = Bootstrapping.subst ℒₒᵣ w j)
    (hnext : ∀ j < e, hNext.[j] = Bootstrapping.subst ℒₒᵣ (qVec ℒₒᵣ w) j) :
    evalV (mkSubstStepAST isUFormulaAST termSubstVecAST) ⟪w, ⟪e, ⟪hSame, hNext⟫⟫⟫ =
      Bootstrapping.subst ℒₒᵣ w e := by
  rw [mkSubstStepAST.eq_def, evalV_iteAST]
  by_cases hp : IsUFormula ℒₒᵣ e
  · simp only [evalV_comp, evalV_isUFormulaAST, evalV_left, evalV_right, pi₁_pair, pi₂_pair,
      hp, ↓reduceIte, one_ne_zero_V]
    rcases hp.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
      ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, p2, hp1, hp2, rfl⟩ | ⟨p1, hp1, rfl⟩ | ⟨p1, hp1, rfl⟩
    · have hq : (^rel k r v : V) - 1 = ⟪0, ⟪k, ⟪r, v⟫⟫⟫ := by simp [qqRel]
      rw [evalV_dispatchTagAST_nat _ _ _ 0 (by simp [hq])]; simp [hq, hr, hv]
    · have hq : (^nrel k r v : V) - 1 = ⟪1, ⟪k, ⟪r, v⟫⟫⟫ := by simp [qqNRel]
      rw [evalV_dispatchTagAST_nat _ _ _ 1 (by simp [hq])]; simp [hq, hr, hv]
    · have hq : (^⊤ : V) - 1 = ⟪2, 0⟫ := by simp [qqVerum]
      rw [evalV_dispatchTagAST_nat _ _ _ 2 (by simp [hq])]; simp
    · have hq : (^⊥ : V) - 1 = ⟪3, 0⟫ := by simp [qqFalsum]
      rw [evalV_dispatchTagAST_nat _ _ _ 3 (by simp [hq])]; simp
    · have h1 : p1 < p1 ^⋏ p2 := lt_K!_left p1 p2
      have h2 : p2 < p1 ^⋏ p2 := lt_K!_right p1 p2
      have hq : (p1 ^⋏ p2 : V) - 1 = ⟪4, ⟪p1, p2⟫⟫ := by simp [qqAnd]
      rw [evalV_dispatchTagAST_nat _ _ _ 4 (by simp [hq])]
      simp [hq, hsame p1 h1, hsame p2 h2, hp1, hp2]
    · have h1 : p1 < p1 ^⋎ p2 := lt_or_left p1 p2
      have h2 : p2 < p1 ^⋎ p2 := lt_or_right p1 p2
      have hq : (p1 ^⋎ p2 : V) - 1 = ⟪5, ⟪p1, p2⟫⟫ := by simp [qqOr]
      rw [evalV_dispatchTagAST_nat _ _ _ 5 (by simp [hq])]
      simp [hq, hsame p1 h1, hsame p2 h2, hp1, hp2]
    · have h1 : p1 < ^∀ p1 := lt_forall p1
      have hq : (^∀ p1 : V) - 1 = ⟪6, p1⟫ := by simp [qqAll]
      rw [evalV_dispatchTagAST_nat _ _ _ 6 (by simp [hq])]
      simp [hq, hnext p1 h1, hp1]
    · have h1 : p1 < ^∃ p1 := lt_exists p1
      have hq : (^∃ p1 : V) - 1 = ⟪7, p1⟫ := by simp [qqExs]
      rw [evalV_dispatchTagAST_nat _ _ _ 7 (by simp [hq])]
      simp [hq, hnext p1 h1, hp1]
  · simp [hp, substs_not_uformula hp]

@[simp] theorem evalV_substCodeAST (w p : V) : evalV substCodeAST ⟪w, p⟫ = Bootstrapping.subst ℒₒᵣ w p := by
  rw [substCodeAST.eq_def, mkSubstCodeAST.eq_def, strongRecBinderAST.eq_def]
  let step := mkSubstStepAST isUFormulaAST termSubstVecAST
  let initRow := PrimrecAST.comp (listBuildAST .zero) (.pair .zero (.comp .succ (.comp .succ .right)))
  let prev_in := PrimrecAST.comp .right (.comp .right .left)
  let hSameA := PrimrecAST.comp listGetD0AST (.pair prev_in .right)
  let hNextA := PrimrecAST.comp listGetD0AST (.pair prev_in (.comp .succ .right))
  let rowElem := PrimrecAST.comp listSnocAST (.pair hSameA
    (.comp step (.pair (.comp (qIterAST qVecAST) (.pair (.comp .left (.comp .left .left)) .right))
      (.pair (.comp .left (.comp .right .left)) (.pair hSameA hNextA)))))
  let nextRow := PrimrecAST.comp (listBuildAST rowElem)
    (.pair idAST (.comp predAST (.comp listLenAST (.comp .right .right))))
  let rowLoop := PrimrecAST.prec initRow nextRow
  have hqiter_zero : evalV (qIterAST qVecAST) ⟪w, 0⟫ = w := by rw [qIterAST.eq_def]; simp
  have hqiter_succ : ∀ k : V, evalV (qIterAST qVecAST) ⟪w, k + 1⟫ =
      qVec ℒₒᵣ (evalV (qIterAST qVecAST) ⟪w, k⟫) := fun k => by
    rw [qIterAST.eq_def, evalV_prec_succ, ← qIterAST.eq_def]; simp
  have hrow : ∀ e : V, e ≤ p →
      len (evalV rowLoop ⟪⟪w, p⟫, e⟫) = p + 2 - e ∧
        ∀ k < p + 2 - e,
          len ((evalV rowLoop ⟪⟪w, p⟫, e⟫).[k]) = e ∧
          ∀ j < e, ((evalV rowLoop ⟪⟪w, p⟫, e⟫).[k]).[j] =
            Bootstrapping.subst ℒₒᵣ (evalV (qIterAST qVecAST) ⟪w, k⟫) j := by
    intro e; induction e using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero =>
      intro _
      dsimp only [rowLoop, initRow]
      rw [evalV_prec_zero]
      simp only [evalV_comp, evalV_pair, evalV_zero, evalV_succ, evalV_right, pi₂_pair,
        add_assoc, one_add_one_eq_two, Arithmetic.sub_zero]
      have hb := evalV_listBuildAST_spec .zero 0 (p + 2)
      refine ⟨hb.1, fun k hk => ?_⟩
      rw [hb.2 k hk]; simp
    | succ e ih =>
      intro hep
      have hel : e ≤ p := le_trans le_self_add hep
      obtain ⟨hlen, hspec⟩ := ih hel
      have hsub_eq : p + 2 - e - 1 = p + 2 - (e + 1) := Arithmetic.sub_sub
      have hnext_eval : evalV rowLoop ⟪⟪w, p⟫, e + 1⟫ =
          evalV (listBuildAST rowElem) ⟪⟪⟪w, p⟫, ⟪e, evalV rowLoop ⟪⟪w, p⟫, e⟫⟫⟫, p + 2 - (e + 1)⟫ := by
        dsimp only [rowLoop, nextRow] at hlen ⊢
        rw [evalV_prec_succ]
        simp [hlen, hsub_eq]
      rw [hnext_eval]
      have hb := evalV_listBuildAST_spec rowElem
        ⟪⟪w, p⟫, ⟪e, evalV rowLoop ⟪⟪w, p⟫, e⟫⟫⟫ (p + 2 - (e + 1))
      refine ⟨hb.1, fun k hk => ?_⟩
      rw [hb.2 k hk]
      have hk0 : k < p + 2 - e :=
        lt_of_lt_of_le (hsub_eq.symm ▸ hk) (sub_le_self _ _)
      have hk1 : k + 1 < p + 2 - e := by
        rcases zero_or_succ (p + 2 - e) with h0 | ⟨u, hu⟩
        · rw [← hsub_eq, h0] at hk; simp at hk
        · rw [← hsub_eq, hu, add_tsub_cancel_right] at hk
          rw [hu]; exact (add_lt_add_iff_right 1).mpr hk
      dsimp only [rowElem, hSameA, hNextA, prev_in]
      simp only [evalV_comp, evalV_listSnocAST, evalV_pair, evalV_listGetD0AST, evalV_left,
        evalV_right, evalV_succ, pi₁_pair, pi₂_pair]
      have hs0 := hspec k hk0
      have hs1 := hspec (k + 1) hk1
      have hval : evalV step ⟪evalV (qIterAST qVecAST) ⟪w, k⟫,
          ⟪e, ⟪(evalV rowLoop ⟪⟪w, p⟫, e⟫).[k], (evalV rowLoop ⟪⟪w, p⟫, e⟫).[k + 1]⟫⟫⟫ =
          Bootstrapping.subst ℒₒᵣ (evalV (qIterAST qVecAST) ⟪w, k⟫) e :=
        evalV_mkSubstStepAST _ e _ _ hs0.2 (fun j hj => by rw [hs1.2 j hj, hqiter_succ])
      rw [hval]
      refine ⟨by simp [hs0.1], fun j hj => ?_⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hlt | rfl
      · rw [concat_nth_lt _ _ (by rwa [hs0.1]), hs0.2 j hlt]
      · rw [concat_nth_len' _ _ hs0.1]
  obtain ⟨_, hspec⟩ := hrow p (le_refl _)
  have hp2 : p + 2 - p = 2 := add_sub_self'
  have hs0 := hspec 0 (by rw [hp2]; norm_num)
  have hs1 := hspec 1 (by rw [hp2]; norm_num)
  have hq1 : evalV (qIterAST qVecAST) ⟪w, 1⟫ = qVec ℒₒᵣ w := by
    simpa [hqiter_zero] using hqiter_succ 0
  simp only [evalV_comp, evalV_pair, evalV_left, evalV_right, evalV_listGetD0AST, evalV_idAST,
    evalV_zero, evalV_constAST, pi₁_pair, pi₂_pair, Nat.cast_one]
  exact evalV_mkSubstStepAST w p _ _
    (fun j hj => by simpa [hqiter_zero] using hs0.2 j hj)
    (fun j hj => by simpa [hq1] using hs1.2 j hj)

@[simp] theorem evalV_substs1CodeAST (t p : V) :
    evalV substs1CodeAST ⟪t, p⟫ = Bootstrapping.substs1 ℒₒᵣ t p := by
  rw [substs1CodeAST.eq_def, mkSubsts1CodeAST.eq_def]; simp [Bootstrapping.substs1]

@[simp] theorem evalV_freeCodeAST (p : V) : evalV freeCodeAST p = Bootstrapping.free ℒₒᵣ p := by
  rw [freeCodeAST.eq_def, mkFreeCodeAST.eq_def]; simp [Bootstrapping.free]

private theorem zeroIndex_eq : zeroIndex = 0 := rfl
private theorem oneIndex_eq : oneIndex = 1 := rfl
private theorem addIndex_eq : addIndex = 0 := rfl

@[simp] theorem evalV_qqZeroAST (n : V) : evalV qqZeroAST n = (𝟎 : V) := by
  rw [qqZeroAST.eq_def]
  simp [Bootstrapping.Arithmetic.zero, qqFunc_absolute, qqFuncN_eq_qqFunc, zeroIndex_eq]

@[simp] theorem evalV_qqOneAST (n : V) : evalV qqOneAST n = (𝟏 : V) := by
  rw [qqOneAST.eq_def]
  simp [Bootstrapping.Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc, oneIndex_eq]

@[simp] theorem evalV_qqAddAST (x y : V) : evalV qqAddAST ⟪x, y⟫ = x ^+ y := by
  rw [qqAddAST.eq_def]
  simp [qqAdd, addIndex_eq]

@[simp] theorem evalV_indBodyValAST (k : V) : evalV indBodyValAST k = indBodyVal k := by
  rw [indBodyValAST.eq_def, mkIndBodyValAST.eq_def]
  have hc0 : ((substCode (‘0’ : ArithmeticSemiterm Nat 0) : Nat) : V) = ?[(𝟎 : V)] := by
    have hnat : (substCode (‘0’ : ArithmeticSemiterm Nat 0) : Nat) = (?[(𝟎 : Nat)] : Nat) := by
      rw [substCode_eq]; simp [Bootstrapping.Arithmetic.zero, qqFuncN_eq_qqFunc]
    rw [hnat, adjoin_absolute]; simp
  have hc1 : ((substCode (‘#0 + 1’ : ArithmeticSemiterm Nat 1) : Nat) : V) = ?[(^#(0 : V)) ^+ (𝟏 : V)] := by
    have hnat : (substCode (‘#0 + 1’ : ArithmeticSemiterm Nat 1) : Nat) = (?[((^#(0 : Nat) : Nat) ^+ (𝟏 : Nat))] : Nat) := by
      rw [substCode_eq]; simp [Bootstrapping.Arithmetic.one, qqFuncN_eq_qqFunc]
    have hcast : (((^#(0 : Nat) : Nat) ^+ (𝟏 : Nat) : Nat) : V) = (^#(0 : V)) ^+ (𝟏 : V) := by
      have hb0 : ((^#(0 : Nat) : Nat) : V) = ^#(0 : V) := by simp [qqBvar, pair_cast]
      have ho1 : ((𝟏 : Nat) : V) = (𝟏 : V) := rfl
      have hadj : ((?[(^#(0 : Nat) : Nat), (𝟏 : Nat)] : Nat) : V) = ?[(^#(0 : V)), (𝟏 : V)] := by
        rw [adjoin_absolute, adjoin_absolute, hb0, ho1]; simp
      calc (((^#(0 : Nat) : Nat) ^+ (𝟏 : Nat) : Nat) : V)
          = ((^func 2 0 ?[(^#(0 : Nat) : Nat), (𝟏 : Nat)] : Nat) : V) := by simp [qqAdd, addIndex_eq]
        _ = ^func ((2 : Nat) : V) ((0 : Nat) : V) (((?[(^#(0 : Nat) : Nat), (𝟏 : Nat)] : Nat) : V)) :=
            qqFunc_absolute 2 0 _
        _ = (^#(0 : V)) ^+ (𝟏 : V) := by
            rw [hadj]; simp [qqAdd, addIndex_eq]
    rw [hnat, adjoin_absolute, hcast]; simp
  simp [indBodyVal, Bootstrapping.substs1, hc0, hc1]

open Classical in
@[simp] theorem evalV_matchPatAST (P : CodePat) (x : V) :
    evalV (matchPatAST P) x = if x = (P.val : V) then 1 else 0 := by
  induction P generalizing x with
  | const k =>
    rw [matchPatAST.eq_def]
    simp only [evalV_comp, evalV_eqAST, evalV_pair, evalV_idAST, evalV_constAST,
      pi₁_pair, pi₂_pair, CodePat.val]
    exact ite_congr_prop Iff.rfl 1 0
  | pair a b iha ihb =>
    rw [matchPatAST.eq_def]
    simp only [evalV_comp, evalV_andBoolAST, evalV_pair, evalV_left, evalV_right,
      pi₁_pair, pi₂_pair, iha, ihb, CodePat.val, nat_pair_cast, ite_one_zero_ne_zero]
    refine ite_congr_prop ⟨fun ⟨h1, h2⟩ => by rw [← h1, ← h2, pair_unpair],
      fun h => ⟨by simp [h], by simp [h]⟩⟩ 1 0
  | succPair a b iha ihb =>
    rw [matchPatAST.eq_def]
    rcases zero_or_succ x with rfl | ⟨m, rfl⟩
    · simp only [evalV_iteAST, evalV_idAST, ↓reduceIte, evalV_zero, CodePat.val,
        Nat.cast_add, Nat.cast_one]
      exact (ite_congr_prop (P := False) ⟨False.elim, fun h => add_one_ne_zero _ h.symm⟩ 1 0)
    · simp only [evalV_iteAST, evalV_idAST, add_one_ne_zero, ↓reduceIte, evalV_comp,
        evalV_andBoolAST, evalV_pair, evalV_left, evalV_right, evalV_predAST, add_tsub_cancel_right,
        pi₁_pair, pi₂_pair, iha, ihb, CodePat.val, Nat.cast_add, Nat.cast_one, nat_pair_cast,
        ite_one_zero_ne_zero]
      refine ite_congr_prop ⟨fun ⟨h1, h2⟩ => congrArg (· + 1) (by rw [← h1, ← h2, pair_unpair]),
        fun h => ?_⟩ 1 0
      have hm : m = ⟪(a.val : V), (b.val : V)⟫ := add_right_cancel h
      exact ⟨by simp [hm], by simp [hm]⟩

open Classical in
@[simp] theorem evalV_matchAnyPatAST (ps : List CodePat) (x : V) :
    evalV (matchAnyPatAST ps) x = if ∃ P ∈ ps, x = (P.val : V) then 1 else 0 := by
  induction ps with
  | nil => rw [matchAnyPatAST.eq_def]; simp
  | cons hd tl ih =>
    rw [matchAnyPatAST.eq_def]
    simp only [evalV_comp, evalV_orBoolAST, evalV_pair, evalV_matchPatAST, ih, pi₁_pair, pi₂_pair]
    by_cases h1 : x = (hd.val : V) <;> by_cases h2 : ∃ P ∈ tl, x = (P.val : V) <;>
      simp [List.mem_cons, exists_eq_or_imp, h1, h2, one_ne_zero_V]

private theorem mem_ofList_delta1_V :
    ∀ (l : List ArithmeticSentence) (p : V),
      V ⊧/![p] (Theory.Δ₁.ofList l).ch.val ↔ ∃ σ ∈ l, p = ((⌜σ⌝ : Nat) : V)
  | [], p => by
    change V ⊧/![p] (⊥ : Semisentence ℒₒᵣ 1) ↔ _
    simp
  | φ :: tl, p => by
    change V ⊧/![p] ((Theory.Δ₁.singleton φ).ch ⋎ (Theory.Δ₁.ofList tl).ch).val ↔ _
    simp only [Bounding.HierarchySymbol.Semiformula.val_or,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq]
    have hs : V ⊧/![p] (Theory.Δ₁.singleton φ).ch.val ↔ p = ((⌜φ⌝ : Nat) : V) := by
      simp [Sentence.quote_eq_encode_nat, numeral_eq_natCast]
    have htl := mem_ofList_delta1_V tl p
    change (V ⊧/![p] (Theory.Δ₁.singleton φ).ch.val ∨ V ⊧/![p] (Theory.Δ₁.ofList tl).ch.val) ↔ _
    rw [hs, htl]; simp [List.mem_cons, exists_eq_or_imp]

open Classical in
@[simp] theorem evalV_isPeanoMinusAxiomAST (p : V) :
    evalV isPeanoMinusAxiomAST p = if p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := V) then 1 else 0 := by
  rw [isPeanoMinusAxiomAST.eq_def, mkOrPredAST.eq_def, isEqAxiomAST.eq_def, peanoMinusOnlyAST.eq_def]
  simp only [evalV_comp, evalV_orBoolAST, evalV_pair, evalV_matchAnyPatAST, pi₁_pair, pi₂_pair]
  have hmemV : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := V) ↔
      ∃ σ ∈ PeanoMinus.finite.toFinset.toList, p = ((⌜σ⌝ : Nat) : V) := by
    change V ⊧/![p] (Theory.Δ₁.ofList PeanoMinus.finite.toFinset.toList).ch.val ↔ _
    exact mem_ofList_delta1_V _ p
  have hiff : ((∃ P ∈ eqAxiomPats, p = (P.val : V)) ∨ (∃ P ∈ peanoMinusOnlyPats, p = (P.val : V))) ↔
      p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := V) := by
    rw [hmemV]
    refine ⟨?_, ?_⟩
    · rintro (⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩)
      · obtain ⟨σ, hσ, hq⟩ := (eqAxiomPats_iff P.val).mp ⟨P, hP, rfl⟩
        exact ⟨σ, Finset.mem_toList.mpr (PeanoMinus.finite.mem_toFinset.mpr (PeanoMinus.equal σ hσ)),
          congrArg Nat.cast hq⟩
      · have hnat : P.val ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := Nat) := by
          have hev := evalAST_isPeanoMinusAxiomAST P.val
          rw [isPeanoMinusAxiomAST.eq_def, mkOrPredAST.eq_def, peanoMinusOnlyAST.eq_def] at hev
          have h1 : evalAST (matchAnyPatAST peanoMinusOnlyPats) P.val = 1 := by
            rw [evalAST_matchAnyPatAST, decide_eq_true ⟨P, hP, rfl⟩]; rfl
          simp only [evalAST_comp, evalAST_orBoolAST, evalAST_pair, h1] at hev
          cases hd : decide (P.val ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := Nat))
          · rw [hd] at hev; simp at hev
          · exact of_decide_eq_true hd
        have hlist : ∃ σ ∈ PeanoMinus.finite.toFinset.toList, P.val = (⌜σ⌝ : Nat) := by
          simpa using (mem_ofList_delta1_V (V := Nat) _ P.val).mp hnat
        obtain ⟨σ, hσ, hq⟩ := hlist
        exact ⟨σ, hσ, congrArg Nat.cast hq⟩
    · rintro ⟨σ, hσ, rfl⟩
      have hnat : (⌜σ⌝ : Nat) ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := Nat) :=
        (mem_ofList_delta1_V (V := Nat) _ (⌜σ⌝ : Nat)).mpr ⟨σ, hσ, by simp⟩
      have hev := evalAST_isPeanoMinusAxiomAST (⌜σ⌝ : Nat)
      rw [decide_eq_true hnat, Bool.toNat_true] at hev
      rw [isPeanoMinusAxiomAST.eq_def, mkOrPredAST.eq_def, isEqAxiomAST.eq_def, peanoMinusOnlyAST.eq_def] at hev
      simp only [evalAST_comp, evalAST_orBoolAST, evalAST_pair, evalAST_matchAnyPatAST, Nat.unpair_pair] at hev
      by_cases h1 : ∃ P ∈ eqAxiomPats, (⌜σ⌝ : Nat) = P.val
      · obtain ⟨P, hP, hq⟩ := h1; exact Or.inl ⟨P, hP, congrArg Nat.cast hq⟩
      · by_cases h2 : ∃ P ∈ peanoMinusOnlyPats, (⌜σ⌝ : Nat) = P.val
        · obtain ⟨P, hP, hq⟩ := h2; exact Or.inr ⟨P, hP, congrArg Nat.cast hq⟩
        · simp [h1, h2] at hev
  apply ite_congr_prop _ 1 0
  rw [← hiff]
  by_cases h1 : ∃ P ∈ eqAxiomPats, p = (P.val : V) <;>
    by_cases h2 : ∃ P ∈ peanoMinusOnlyPats, p = (P.val : V) <;>
    simp [h1, h2, one_ne_zero_V]

open Classical in
@[simp] theorem evalV_isInductionAxiomAST (p : V) :
    evalV isInductionAxiomAST p = if InductionR (fun _ => True) p then 1 else 0 := by
  rw [isInductionAxiomAST.eq_def, mkIsInductionAxiomAST.eq_def]
  simp only [evalV_comp, evalV_pair, evalV_idAST, evalV_succ, evalV_boundedExsAST,
    evalV_andBoolAST, evalV_eqAST, evalV_left, evalV_right, evalV_qqAllsAST, evalV_isUFormulaAST,
    evalV_shiftCodeAST, evalV_bvAST, evalV_substCodeAST, evalV_fvarVecAST, evalV_isSemiformulaAST,
    evalV_constAST, evalV_indBodyValAST, pi₁_pair, pi₂_pair, Nat.cast_one, ite_one_zero_ne_zero]
  refine ite_congr_prop ?_ 1 0
  simp [InductionR, lt_succ_iff_le]

open Classical in
@[simp] theorem evalV_isPeanoAxiomAST (p : V) :
    evalV isPeanoAxiomAST p = if p ∈ Peano.Δ₁Class (V := V) then 1 else 0 := by
  rw [isPeanoAxiomAST.eq_def, mkOrPredAST.eq_def]
  simp only [evalV_comp, evalV_orBoolAST, evalV_pair, evalV_isPeanoMinusAxiomAST,
    evalV_isInductionAxiomAST, pi₁_pair, pi₂_pair, Peano.mem_Δ₁Class_iff]
  by_cases h1 : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class (V := V) <;>
    by_cases h2 : InductionR (fun _ => True) p <;>
    simp [h1, h2, one_ne_zero_V]

/-! ### Part 1c: Internal `𝗜𝚺₁` Soundness & Completeness of `checkDerivationPeanoAST` and `checkProofPeanoAST` -/

private def derivStepV (F : V → V) (s : V) : Nat → V → Prop
  | 0, a => a ∈ s ∧ Bootstrapping.neg ℒₒᵣ a ∈ s
  | 1, a => a = 0 ∧ (^⊤ : V) ∈ s
  | 2, a => ((π₁ a) ^⋏ (π₁ (π₂ a))) ∈ s ∧
      (fstIdx (π₁ (π₂ (π₂ a))) = insert (π₁ a) s ∧ F (π₁ (π₂ (π₂ a))) ≠ 0) ∧
      (fstIdx (π₂ (π₂ (π₂ a))) = insert (π₁ (π₂ a)) s ∧ F (π₂ (π₂ (π₂ a))) ≠ 0)
  | 3, a => ((π₁ a) ^⋎ (π₁ (π₂ a))) ∈ s ∧
      fstIdx (π₂ (π₂ a)) = insert (π₁ a) (insert (π₁ (π₂ a)) s) ∧ F (π₂ (π₂ a)) ≠ 0
  | 4, a => (^∀ (π₁ a)) ∈ s ∧
      fstIdx (π₂ a) = insert (Bootstrapping.free ℒₒᵣ (π₁ a)) (Bootstrapping.setShift ℒₒᵣ s) ∧
      F (π₂ a) ≠ 0
  | 5, a => (^∃ (π₁ a)) ∈ s ∧
      IsSemiterm ℒₒᵣ 0 (π₁ (π₂ a)) ∧
      fstIdx (π₂ (π₂ a)) = insert (Bootstrapping.substs1 ℒₒᵣ (π₁ (π₂ a)) (π₁ a)) s ∧
      F (π₂ (π₂ a)) ≠ 0
  | 6, a => fstIdx a ⊆ s ∧ F a ≠ 0
  | 7, a => s = Bootstrapping.setShift ℒₒᵣ (fstIdx a) ∧ F a ≠ 0
  | 8, a => (fstIdx (π₁ (π₂ a)) = insert (π₁ a) s ∧ F (π₁ (π₂ a)) ≠ 0) ∧
      (fstIdx (π₂ (π₂ a)) = insert (Bootstrapping.neg ℒₒᵣ (π₁ a)) s ∧ F (π₂ (π₂ a)) ≠ 0)
  | 9, a => a ∈ s ∧ a ∈ Peano.Δ₁Class (V := V)
  | _, _ => False

private def checkDerivStepAST : PrimrecAST :=
  let d := PrimrecAST.left; let hist := PrimrecAST.right
  let u := PrimrecAST.comp predAST d; let s := PrimrecAST.comp .left u; let r := PrimrecAST.comp .right u
  let tag := PrimrecAST.comp .left r; let a := PrimrecAST.comp .right r
  let memS (x : PrimrecAST) := eq2AST (.comp bitTestAST (.pair s x)) (constAST 1)
  let derivOf (dp seq : PrimrecAST) := and2AST (eq2AST (.comp fstIdxAST dp) seq) (.comp listGetD0AST (.pair hist dp))
  let insS (x seq : PrimrecAST) := PrimrecAST.comp hfsInsertAST (.pair x seq)
  let a1 := PrimrecAST.comp .left a; let a2 := PrimrecAST.comp .right a
  let a21 := PrimrecAST.comp .left a2; let a22 := PrimrecAST.comp .right a2
  iteAST d (and2AST (.comp isFormulaSetAST s) (dispatchTagAST tag
    [ and2AST (memS a) (memS (.comp negCodeAST a)),
      and2AST (eq2AST a .zero) (memS qqVerumAST),
      and2AST (memS (.comp qqAndAST (.pair a1 a21)))
        (and2AST (derivOf (.comp .left a22) (insS a1 s)) (derivOf (.comp .right a22) (insS a21 s))),
      and2AST (memS (.comp qqOrAST (.pair a1 a21))) (derivOf a22 (insS a1 (insS a21 s))),
      and2AST (memS (.comp qqAllAST a1)) (derivOf a2 (insS (.comp freeCodeAST a1) (.comp setShiftCodeAST s))),
      and2AST (memS (.comp qqExsAST a1))
        (and2AST (.comp isSemitermAST (.pair .zero a21)) (derivOf a22 (insS (.comp substs1CodeAST (.pair a21 a1)) s))),
      and2AST (.comp hfsSubsetAST (.pair (.comp fstIdxAST a) s)) (.comp listGetD0AST (.pair hist a)),
      and2AST (eq2AST s (.comp setShiftCodeAST (.comp fstIdxAST a))) (.comp listGetD0AST (.pair hist a)),
      and2AST (derivOf a21 (insS a1 s)) (derivOf a22 (insS (.comp negCodeAST a1) s)),
      and2AST (memS a) (.comp isPeanoAxiomAST a) ])) .zero

private theorem checkDerivationPeanoAST_eq_strongRec1 :
    checkDerivationPeanoAST = strongRec1AST checkDerivStepAST := by
  rw [checkDerivationPeanoAST.eq_def, mkCheckDerivationAST.eq_def]; rfl

private theorem evalV_checkDerivationPeanoAST_zero :
    evalV checkDerivationPeanoAST (0 : V) = 0 := by
  rw [checkDerivationPeanoAST_eq_strongRec1]
  obtain ⟨hist, _, _, hrec⟩ := evalV_strongRec1AST_eq checkDerivStepAST (0 : V)
  rw [hrec]; dsimp only [checkDerivStepAST]; rw [evalV_iteAST]; simp

private theorem evalV_checkDerivationPeanoAST_ge (m : V) (hge : (10 : V) ≤ π₁ (π₂ m)) :
    evalV checkDerivationPeanoAST (m + 1) = 0 := by
  rw [checkDerivationPeanoAST_eq_strongRec1]
  obtain ⟨hist, _, _, hrec⟩ := evalV_strongRec1AST_eq checkDerivStepAST (m + 1)
  rw [hrec]; dsimp only [checkDerivStepAST]; rw [evalV_iteAST]
  simp only [evalV_left, pi₁_pair, add_one_ne_zero, ↓reduceIte, and2AST,
    evalV_comp, evalV_andBoolAST_pair, evalV_pair]
  rw [evalV_dispatchTagAST_ge _ _ _ (by simpa [add_tsub_cancel_right] using hge)]
  simp

open Classical in
private theorem evalV_checkDerivationPeanoAST_succ_nat (s t a : V) (k : Nat)
    (ht : t = (k : V)) (hk : k < 10) :
    evalV checkDerivationPeanoAST (⟪s, ⟪t, a⟫⟫ + 1) =
      if IsFormulaSet ℒₒᵣ s ∧ derivStepV (evalV checkDerivationPeanoAST) s k a then 1 else 0 := by
  have ha : a < ⟪s, ⟪t, a⟫⟫ + 1 :=
    lt_succ_iff_le.mpr (le_trans (le_pair_right _ _) (le_pair_right _ _))
  have ha2 : π₂ a < ⟪s, ⟪t, a⟫⟫ + 1 := lt_of_le_of_lt (pi₂_le_self a) ha
  have ha21 : π₁ (π₂ a) < ⟪s, ⟪t, a⟫⟫ + 1 := lt_of_le_of_lt (pi₁_le_self _) ha2
  have ha22 : π₂ (π₂ a) < ⟪s, ⟪t, a⟫⟫ + 1 := lt_of_le_of_lt (pi₂_le_self _) ha2
  have ha221 : π₁ (π₂ (π₂ a)) < ⟪s, ⟪t, a⟫⟫ + 1 := lt_of_le_of_lt (pi₁_le_self _) ha22
  have ha222 : π₂ (π₂ (π₂ a)) < ⟪s, ⟪t, a⟫⟫ + 1 := lt_of_le_of_lt (pi₂_le_self _) ha22
  conv_lhs => rw [checkDerivationPeanoAST_eq_strongRec1]
  obtain ⟨hist, _, hget, hrec⟩ := evalV_strongRec1AST_eq checkDerivStepAST (⟪s, ⟪t, a⟫⟫ + 1)
  have hget' : ∀ j < ⟪s, ⟪t, a⟫⟫ + 1, hist.[j] = evalV checkDerivationPeanoAST j := fun j hj => by
    rw [hget j hj, ← checkDerivationPeanoAST_eq_strongRec1]
  rw [hrec]; dsimp only [checkDerivStepAST]; rw [evalV_iteAST]
  simp only [evalV_left, pi₁_pair, add_one_ne_zero, ↓reduceIte, and2AST, eq2AST,
    evalV_comp, evalV_andBoolAST_pair, evalV_pair, evalV_isFormulaSetAST, evalV_predAST,
    add_tsub_cancel_right, pi₂_pair, ite_one_zero_ne_zero]
  rw [evalV_dispatchTagAST_nat _ _ _ k (by simp [ht])]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · simp only [List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair, evalV_eqAST_pair,
      evalV_bitTestAST_pair, evalV_negCodeAST, evalV_pair, evalV_left, evalV_right, evalV_predAST,
      evalV_constAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right, Nat.cast_one,
      ite_one_zero_ne_zero, ite_one_zero_eq_one, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_bitTestAST_pair, evalV_qqVerumAST, evalV_pair, evalV_left, evalV_right,
      evalV_predAST, evalV_zero, evalV_constAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
      Nat.cast_one, ite_one_zero_ne_zero, ite_one_zero_eq_one, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_bitTestAST_pair, evalV_qqAndAST, evalV_fstIdxAST, evalV_hfsInsertAST,
      evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right, evalV_predAST, evalV_constAST,
      pi₁_pair, pi₂_pair, add_tsub_cancel_right, Nat.cast_one, ite_one_zero_ne_zero, ite_one_zero_eq_one,
      hget' _ ha221, hget' _ ha222, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_bitTestAST_pair, evalV_qqOrAST, evalV_fstIdxAST, evalV_hfsInsertAST,
      evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right, evalV_predAST, evalV_constAST,
      pi₁_pair, pi₂_pair, add_tsub_cancel_right, Nat.cast_one, ite_one_zero_ne_zero, ite_one_zero_eq_one,
      hget' _ ha22, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_bitTestAST_pair, evalV_qqAllAST, evalV_fstIdxAST, evalV_hfsInsertAST,
      evalV_freeCodeAST, evalV_setShiftCodeAST, evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right,
      evalV_predAST, evalV_constAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right, Nat.cast_one,
      ite_one_zero_ne_zero, ite_one_zero_eq_one, hget' _ ha2, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_bitTestAST_pair, evalV_qqExsAST, evalV_isSemitermAST, evalV_fstIdxAST,
      evalV_hfsInsertAST, evalV_substs1CodeAST, evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right,
      evalV_predAST, evalV_zero, evalV_constAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
      Nat.cast_one, ite_one_zero_ne_zero, ite_one_zero_eq_one, hget' _ ha22, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_hfsSubsetAST, evalV_fstIdxAST, evalV_listGetD0AST, evalV_pair, evalV_left, evalV_right,
      evalV_predAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right, ite_one_zero_ne_zero,
      hget' _ ha, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_setShiftCodeAST, evalV_fstIdxAST, evalV_listGetD0AST, evalV_pair,
      evalV_left, evalV_right, evalV_predAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
      ite_one_zero_ne_zero, hget' _ ha, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_fstIdxAST, evalV_hfsInsertAST, evalV_negCodeAST, evalV_listGetD0AST,
      evalV_pair, evalV_left, evalV_right, evalV_predAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
      ite_one_zero_ne_zero, hget' _ ha21, hget' _ ha22, derivStepV]
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, evalV_comp, evalV_andBoolAST_pair,
      evalV_eqAST_pair, evalV_bitTestAST_pair, evalV_isPeanoAxiomAST, evalV_pair, evalV_left,
      evalV_right, evalV_predAST, evalV_constAST, pi₁_pair, pi₂_pair, add_tsub_cancel_right,
      Nat.cast_one, ite_one_zero_ne_zero, ite_one_zero_eq_one, derivStepV]
  · omega

theorem evalV_checkDerivationPeanoAST_of_derivation {d : V}
    (hd : Bootstrapping.Derivation Peano d) :
    evalV checkDerivationPeanoAST d = 1 := by
  apply Bootstrapping.Derivation.induction1 𝚺
    (P := fun x : V => evalV checkDerivationPeanoAST x = 1) (by definability) hd
  · intro s hs p hp hn
    rw [Bootstrapping.axL, evalV_checkDerivationPeanoAST_succ_nat s 0 p 0 (by simp) (by decide)]
    exact ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, hp, hn⟩⟩ 1 0
  · intro s hs hv
    rw [Bootstrapping.verumIntro, evalV_checkDerivationPeanoAST_succ_nat s 1 0 1 (by simp) (by decide)]
    exact ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, rfl, hv⟩⟩ 1 0
  · intro s hs p q dp dq hpq hdp hdq ihp ihq
    rw [Bootstrapping.andIntro, evalV_checkDerivationPeanoAST_succ_nat s 2 ⟪p, ⟪q, ⟪dp, dq⟫⟫⟫ 2 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    simp [derivStepV, hpq, hdp.1, hdq.1, ihp, ihq, one_ne_zero_V]
  · intro s hs p q dpq hpq hdpq ih
    rw [Bootstrapping.orIntro, evalV_checkDerivationPeanoAST_succ_nat s 3 ⟪p, ⟪q, dpq⟫⟫ 3 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    simp [derivStepV, hpq, hdpq.1, ih, one_ne_zero_V]
  · intro s hs p dp hp hdp ih
    rw [Bootstrapping.allIntro, evalV_checkDerivationPeanoAST_succ_nat s 4 ⟪p, dp⟫ 4 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    simp [derivStepV, hp, hdp.1, ih, one_ne_zero_V]
  · intro s hs p t dp hp ht hdp ih
    rw [Bootstrapping.exsIntro, evalV_checkDerivationPeanoAST_succ_nat s 5 ⟪p, ⟪t, dp⟫⟫ 5 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    have hst : IsSemiterm ℒₒᵣ 0 t := ht
    simp [derivStepV, hp, hst, hdp.1, ih, one_ne_zero_V]
  · intro s hs dp hsub _ ih
    rw [Bootstrapping.wkRule, evalV_checkDerivationPeanoAST_succ_nat s 6 dp 6 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    simp [derivStepV, hsub, ih, one_ne_zero_V]
  · intro s hs dp hshift _ ih
    rw [Bootstrapping.shiftRule, evalV_checkDerivationPeanoAST_succ_nat s 7 dp 7 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    simp [derivStepV, hshift, ih, one_ne_zero_V]
  · intro s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂
    rw [Bootstrapping.cutRule, evalV_checkDerivationPeanoAST_succ_nat s 8 ⟪p, ⟪d₁, d₂⟫⟫ 8 (by norm_num) (by decide)]
    refine ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, ?_⟩⟩ 1 0
    simp [derivStepV, hd₁.1, hd₂.1, ih₁, ih₂, one_ne_zero_V]
  · intro s hs p hp hax
    rw [Bootstrapping.axm, evalV_checkDerivationPeanoAST_succ_nat s 9 p 9 (by norm_num) (by decide)]
    exact ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => ⟨hs, hp, hax⟩⟩ 1 0

theorem evalV_checkDerivationPeanoAST_zero_or_derivation (d : V) :
    evalV checkDerivationPeanoAST d = 0 ∨ Bootstrapping.Derivation Peano d := by
  induction d using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind d ih =>
    rcases zero_or_succ d with rfl | ⟨m, rfl⟩
    · exact Or.inl evalV_checkDerivationPeanoAST_zero
    · rcases lt_or_ge (π₁ (π₂ m)) (10 : V) with hlt | hge
      · have hlt' : π₁ (π₂ m) < ORingStructure.numeral 10 := by simpa [numeral_eq_natCast] using hlt
        obtain ⟨i, hi⟩ := lt_numeral_iff.mp hlt'
        have him : π₁ (π₂ m) = (i.val : V) := by simpa [numeral_eq_natCast] using hi
        have hm_eq : m + 1 = ⟪π₁ m, ⟪π₁ (π₂ m), π₂ (π₂ m)⟫⟫ + 1 :=
          congrArg (fun x : V => x + 1) (by conv_lhs => rw [← pair_unpair m, ← pair_unpair (π₂ m)])
        have ha : π₂ (π₂ m) < m + 1 :=
          lt_succ_iff_le.mpr (le_trans (pi₂_le_self _) (pi₂_le_self m))
        have ha2 : π₂ (π₂ (π₂ m)) < m + 1 := lt_of_le_of_lt (pi₂_le_self _) ha
        have ha21 : π₁ (π₂ (π₂ (π₂ m))) < m + 1 := lt_of_le_of_lt (pi₁_le_self _) ha2
        have ha22 : π₂ (π₂ (π₂ (π₂ m))) < m + 1 := lt_of_le_of_lt (pi₂_le_self _) ha2
        have ha221 : π₁ (π₂ (π₂ (π₂ (π₂ m)))) < m + 1 := lt_of_le_of_lt (pi₁_le_self _) ha22
        have ha222 : π₂ (π₂ (π₂ (π₂ (π₂ m)))) < m + 1 := lt_of_le_of_lt (pi₂_le_self _) ha22
        by_cases hc : IsFormulaSet ℒₒᵣ (π₁ m) ∧
            derivStepV (evalV checkDerivationPeanoAST) (π₁ m) i.val (π₂ (π₂ m))
        · right
          obtain ⟨hfs, hstep⟩ := hc
          rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k', hk'⟩
          · obtain ⟨h1, h2⟩ := hstep
            have heq : m + 1 = Bootstrapping.axL (π₁ m) (π₂ (π₂ m)) := by
              rw [hm_eq, Bootstrapping.axL, him]; simp
            rw [heq]; exact Bootstrapping.Derivation.axL hfs h1 h2
          · obtain ⟨ha0, hv⟩ := hstep
            have heq : m + 1 = Bootstrapping.verumIntro (π₁ m) := by
              rw [hm_eq, Bootstrapping.verumIntro, him, ha0]; simp
            rw [heq]; exact Bootstrapping.Derivation.verumIntro hfs hv
          · obtain ⟨hpq, ⟨hf1, hne1⟩, ⟨hf2, hne2⟩⟩ := hstep
            have heq : m + 1 = Bootstrapping.andIntro (π₁ m) (π₁ (π₂ (π₂ m)))
                (π₁ (π₂ (π₂ (π₂ m)))) (π₁ (π₂ (π₂ (π₂ (π₂ m))))) (π₂ (π₂ (π₂ (π₂ (π₂ m))))) := by
              rw [hm_eq, Bootstrapping.andIntro, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.andIntro hpq
              ⟨hf1, (ih _ ha221).resolve_left hne1⟩ ⟨hf2, (ih _ ha222).resolve_left hne2⟩
          · obtain ⟨hpq, hf, hne⟩ := hstep
            have heq : m + 1 = Bootstrapping.orIntro (π₁ m) (π₁ (π₂ (π₂ m)))
                (π₁ (π₂ (π₂ (π₂ m)))) (π₂ (π₂ (π₂ (π₂ m)))) := by
              rw [hm_eq, Bootstrapping.orIntro, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.orIntro hpq ⟨hf, (ih _ ha22).resolve_left hne⟩
          · obtain ⟨hp, hf, hne⟩ := hstep
            have heq : m + 1 = Bootstrapping.allIntro (π₁ m) (π₁ (π₂ (π₂ m))) (π₂ (π₂ (π₂ m))) := by
              rw [hm_eq, Bootstrapping.allIntro, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.allIntro hp ⟨hf, (ih _ ha2).resolve_left hne⟩
          · obtain ⟨hp, ht, hf, hne⟩ := hstep
            have heq : m + 1 = Bootstrapping.exsIntro (π₁ m) (π₁ (π₂ (π₂ m)))
                (π₁ (π₂ (π₂ (π₂ m)))) (π₂ (π₂ (π₂ (π₂ m)))) := by
              rw [hm_eq, Bootstrapping.exsIntro, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.exsIntro hp ht ⟨hf, (ih _ ha22).resolve_left hne⟩
          · obtain ⟨hsub, hne⟩ := hstep
            have heq : m + 1 = Bootstrapping.wkRule (π₁ m) (π₂ (π₂ m)) := by
              rw [hm_eq, Bootstrapping.wkRule, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.wkRule hfs hsub ⟨rfl, (ih _ ha).resolve_left hne⟩
          · obtain ⟨hsh, hne⟩ := hstep
            have heq : m + 1 = Bootstrapping.shiftRule (Bootstrapping.setShift ℒₒᵣ (fstIdx (π₂ (π₂ m)))) (π₂ (π₂ m)) := by
              rw [hm_eq, Bootstrapping.shiftRule, him, ← hsh]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.shiftRule ⟨rfl, (ih _ ha).resolve_left hne⟩
          · obtain ⟨⟨hf1, hne1⟩, ⟨hf2, hne2⟩⟩ := hstep
            have heq : m + 1 = Bootstrapping.cutRule (π₁ m) (π₁ (π₂ (π₂ m)))
                (π₁ (π₂ (π₂ (π₂ m)))) (π₂ (π₂ (π₂ (π₂ m)))) := by
              rw [hm_eq, Bootstrapping.cutRule, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.cutRule
              ⟨hf1, (ih _ ha21).resolve_left hne1⟩ ⟨hf2, (ih _ ha22).resolve_left hne2⟩
          · obtain ⟨hp, hax⟩ := hstep
            have heq : m + 1 = Bootstrapping.axm (π₁ m) (π₂ (π₂ m)) := by
              rw [hm_eq, Bootstrapping.axm, him]; norm_num
            rw [heq]
            exact Bootstrapping.Derivation.axm hfs hp hax
          · omega
        · left
          rw [hm_eq, evalV_checkDerivationPeanoAST_succ_nat (π₁ m) (π₁ (π₂ m)) (π₂ (π₂ m)) i.val him i.isLt]
          exact ite_congr_prop (Q := False) ⟨hc, False.elim⟩ 1 0
      · exact Or.inl (evalV_checkDerivationPeanoAST_ge m hge)

open Classical in
@[simp] theorem evalV_checkDerivationPeanoAST (d : V) :
    evalV checkDerivationPeanoAST d = if Bootstrapping.Derivation Peano d then 1 else 0 := by
  by_cases hd : Bootstrapping.Derivation Peano d
  · rw [evalV_checkDerivationPeanoAST_of_derivation hd]
    exact ite_congr_prop (P := True) ⟨fun _ => hd, fun _ => trivial⟩ 1 0
  · rw [(evalV_checkDerivationPeanoAST_zero_or_derivation d).resolve_right hd]
    exact ite_congr_prop (P := False) ⟨False.elim, hd⟩ 1 0

open Classical in
@[simp] theorem evalV_checkProofPeanoAST (d φ : V) :
    evalV checkProofPeanoAST ⟪d, φ⟫ = if Bootstrapping.Proof Peano d φ then 1 else 0 := by
  rw [checkProofPeanoAST.eq_def, mkCheckProofAST.eq_def]
  rcases zero_or_succ d with rfl | ⟨m, rfl⟩
  · simp only [evalV_iteAST, evalV_left, pi₁_pair, ↓reduceIte, evalV_zero]
    refine ite_congr_prop (P := False) ⟨False.elim, fun h => ?_⟩ 1 0
    exact one_ne_zero_V ((evalV_checkDerivationPeanoAST_of_derivation h.2).symm.trans
      evalV_checkDerivationPeanoAST_zero)
  · simp only [evalV_iteAST, evalV_left, pi₁_pair, add_one_ne_zero, ↓reduceIte, and2AST, eq2AST,
      evalV_comp, evalV_andBoolAST_pair, evalV_eqAST_pair, evalV_pair, evalV_right, evalV_predAST,
      evalV_pow2AST, evalV_checkDerivationPeanoAST, pi₂_pair, add_tsub_cancel_right, ite_one_zero_ne_zero]
    have hfst : fstIdx (m + 1) = π₁ m := by rw [succ_eq_adjoin m, fstIdx_adjoin]
    refine ite_congr_prop ?_ 1 0
    rw [Bootstrapping.Proof, Bootstrapping.DerivationOf, hfst, singleton_def]

theorem checkProofBlueprint_eval_iff_proof (d φ : V) :
    checkProofBlueprint.resultDef.val.Evalb ![1, ⟪d, φ⟫] ↔ Bootstrapping.Proof Peano d φ := by
  classical
  rw [checkProofBlueprint, evalV_resultDef, evalV_checkProofPeanoAST]
  by_cases h : Bootstrapping.Proof Peano d φ
  · exact ⟨fun _ => h, fun _ => (ite_congr_prop (Q := True) ⟨fun _ => trivial, fun _ => h⟩ 1 0).symm⟩
  · refine ⟨fun h1 => False.elim ?_, fun hp => absurd hp h⟩
    have h0 : (@ite V (Bootstrapping.Proof Peano d φ) (Classical.propDecidable _) 1 0) = 0 :=
      ite_congr_prop (Q := False) ⟨h, False.elim⟩ 1 0
    exact one_ne_zero_V (h1.trans h0)

open Classical in
theorem quote_falsum_eq_thirteen_V : (⌜(⊥ : ArithmeticSentence)⌝ : V) = 13 := by
  rw [Sentence.quote_falsum]
  simp only [qqFalsum, pair]
  have hnl : ¬ ((3 : V) < 0) := not_lt_of_ge (Arithmetic.zero_le 3)
  rw [ite_congr_prop (Q := False) (dQ := instDecidableFalse) ⟨hnl, False.elim⟩ _ _]
  simp only [↓reduceIte]; norm_num

end ModelEval

/-! ### Part 2: Uniform `Peano` Equivalence, Wave-3 `SlowProgram` Bridges, and Same-Language `Primrec` Switch (`#56` Target 1) -/

/-- Computable `𝚺ᴬ₁` proof formula pairing `d` and `φ` into `checkProofBlueprint.resultDef`. -/
def checkProofSigma : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “d φ. ∃ p, !pairDef p d φ ∧ !checkProofBlueprint.resultDef.val 1 p”

@[simp] theorem checkProofSigma_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d φ : V) :
    checkProofSigma.val.Evalb ![d, φ] ↔ Bootstrapping.Proof Peano d φ := by
  simp [checkProofSigma, checkProofBlueprint_eval_iff_proof]

/-- Uniform `Peano` equivalence between the primitive-recursive proof checker `checkProofBlueprint`
and `Foundation`'s `(Bootstrapping.proof Peano).sigma` across all derivation and formula codes. -/
theorem pa_checkProofBlueprint_iff_proof :
    Peano ⊢ (“∀ d φ, (∃ p, !pairDef.val p d φ ∧ !checkProofBlueprint.resultDef.val 1 p) ↔
      !(Bootstrapping.proof 𝗣𝗔).sigma.val d φ” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, checkProofBlueprint_eval_iff_proof]

theorem pa_checkProofSigma_iff_proof :
    Peano ⊢ ∀¹ ∀¹ (checkProofSigma.val 🡘 (Bootstrapping.proof 𝗣𝗔).sigma.val) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, checkProofSigma_eval]

/-- Semantic equivalence over arbitrary `Peano` models `M` at any `(d, φ)`. -/
theorem checkProofBlueprint_iff_proof_model (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (d φ : M) :
    checkProofBlueprint.resultDef.val.Evalb (M := M) ![1, ⟪d, φ⟫] ↔
      (Bootstrapping.proof 𝗣𝗔).sigma.val.Evalb (M := M) ![d, φ] := by
  rw [checkProofBlueprint_eval_iff_proof]; simp

/-- Semantic equivalence at falsum code `13` over arbitrary `Peano` models `M` (for Wave-3 `SlowProgram`). -/
theorem checkProofBlueprint_thirteen_iff_proof (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (d : M) :
    checkProofBlueprint.resultDef.val.Evalb (M := M) ![1, ⟪d, (13 : M)⟫] ↔
      (Bootstrapping.proof 𝗣𝗔).sigma.val.Evalb (M := M) ![d, (13 : M)] :=
  checkProofBlueprint_iff_proof_model M d 13

/-- Existential contradiction-proof bridge over arbitrary `Peano` models `M` (for Wave-3 `SlowProgram`). -/
theorem exists_checkProofBlueprint_thirteen_iff_someProof (M : Type*) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* Peano] :
    (∃ d : M, checkProofBlueprint.resultDef.val.Evalb (M := M) ![1, ⟪d, (13 : M)⟫]) ↔
      PNP.FiniteObstruction.someProof.Evalb (M := M) ![] := by
  rw [PNP.FiniteObstruction.someProof_eval, quote_falsum_eq_thirteen_V]
  exact exists_congr fun d => checkProofBlueprint_eval_iff_proof d 13

/-- Direct `toBlueprint_construction` nonzero-result bridge matching `ArithmeticRegisterExecution.searchASTProg_halts_iff`. -/
theorem checkProofPeanoAST_result_ne_zero_iff_proof (M : Type*) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* Peano] (d : M) :
    (toBlueprint_construction checkProofPeanoAST M).result ![] ⟪d, ((13 : Nat) : M)⟫ ≠ 0 ↔
      Bootstrapping.Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
  change evalV checkProofPeanoAST ⟪d, ((13 : Nat) : M)⟫ ≠ 0 ↔ _
  have h13 : ((13 : Nat) : M) = (13 : M) := by norm_num
  rw [h13, ← quote_falsum_eq_thirteen_V, evalV_checkProofPeanoAST, ite_one_zero_ne_zero]

theorem exists_checkProofPeanoAST_result_ne_zero_iff_someProof (M : Type*) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* Peano] :
    (∃ d : M, (toBlueprint_construction checkProofPeanoAST M).result ![] ⟪d, ((13 : Nat) : M)⟫ ≠ 0) ↔
      PNP.FiniteObstruction.someProof.Evalb (M := M) ![] := by
  rw [PNP.FiniteObstruction.someProof_eval]
  exact exists_congr (checkProofPeanoAST_result_ne_zero_iff_proof M)

/-- Computable Boolean decider for `PNP.FiniteObstruction.leastProof` on `Nat`. -/
def leastProofBool (p : Nat) : Bool :=
  checkProofPeanoNat p 13 && !(List.range p).any (fun q => checkProofPeanoNat q 13)

@[simp] theorem leastProofBool_iff (p : Nat) :
    leastProofBool p = true ↔ PNP.FiniteObstruction.leastProof.val.Evalb (M := Nat) ![p] := by
  simp [leastProofBool, PNP.FiniteObstruction.leastProof_eval, checkProofPeanoNat_iff,
    quote_falsum_eq_thirteen, Bool.not_eq_true, Bool.eq_false_iff]

theorem leastProofBool_primrec : Primrec leastProofBool := by
  classical
  have hex : PrimrecPred (fun p : Nat => ∃ q < p, PNP.FiniteObstruction.badCode q) :=
    PrimrecPred.exists_lt' Primrec.id (primrecPred_badCode.comp Primrec.snd)
  exact (primrecPred_badCode.and hex.not).decide.of_eq fun p => by
    apply Bool.eq_iff_iff.mpr
    simp [leastProofBool_iff, PNP.FiniteObstruction.leastProof_eval, PNP.FiniteObstruction.badCode]

/-- Computable Boolean decider on `Word` (`List Bool`) for the unchanged original
`leastProof` length-bounded diagonal language. -/
def boundedSwitchedWord (xs : PNP.ClockedDiagonal.Word) : Bool :=
  (List.range (xs.length + 1)).any fun p =>
    leastProofBool p && PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run p xs

theorem boundedSwitchedWord_primrec : Primrec boundedSwitchedWord := by
  classical
  have hr : PrimrecRel (fun (xs : List Bool) (p : Nat) =>
      leastProofBool p = true ∧
        PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run p xs = true) :=
    (Primrec.eq.comp (leastProofBool_primrec.comp Primrec.snd) (Primrec.const true)).and
      (Primrec.eq.comp
        (PNP.CodedClockedFamily.membership_primitive_recursive.comp Primrec.snd Primrec.fst)
        (Primrec.const true))
  have hh := PrimrecPred.exists_lt'
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) hr
  exact hh.decide.of_eq fun xs => by
    apply Bool.eq_iff_iff.mpr
    simp [boundedSwitchedWord]

theorem original_boundedSwitched_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    (PNP.LanguageTransport.boundedSwitched
      (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation)).Evalb ![x] ↔
        ∃ p : V, p ≤ lh x ∧ PNP.FiniteObstruction.leastProof.val.Evalb ![p] ∧
          (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation).Evalb ![p, x] := by
  simp [PNP.LanguageTransport.boundedSwitched, PNP.FiniteObstruction.leastProof,
    Semiformula.Evalb, Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton]

/-- Exact standard-model `Nat` agreement between `boundedSwitchedWord` and the unchanged
original `LanguageTransport.boundedSwitched (DiagonalReduction.diagonalFamily relation)` formula. -/
theorem boundedSwitchedWord_correspondence (xs : PNP.ClockedDiagonal.Word) :
    boundedSwitchedWord xs = true ↔
      (PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation)).Evalb
          ![PNP.ArithmeticCoding.encodeWord (V := Nat) xs] := by
  rw [original_boundedSwitched_eval]
  simp [boundedSwitchedWord, PNP.ArithmeticCoding.encodeWord_length,
    ← leastProofBool_iff, PNP.ArithmeticApplication.family_external,
    Nat.lt_succ_iff, Arithmetic.le_def, Nat.le_iff_lt_or_eq, or_comm]

theorem primrecPred_original_boundedSwitched :
    PrimrecPred (fun xs : PNP.ClockedDiagonal.Word =>
      (PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation)).Evalb
          ![PNP.ArithmeticCoding.encodeWord (V := Nat) xs]) := by
  classical
  refine ⟨inferInstance, boundedSwitchedWord_primrec.of_eq fun xs => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simpa using boundedSwitchedWord_correspondence xs

/-! ### Part 3: Computable `𝚷ᴬ₁` Normalization & Symbolic Formula Codes (`#58` Criterion 1) -/

/-- Computable `𝚺ᴬ₁` contradiction-proof predicate at code `13 = ⌜⊥⌝`. -/
def badCodeSigmaComp : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∃ u, !pairDef u p 13 ∧ !checkProofBlueprint.resultDef.val 1 u”

/-- Computable `𝚷ᴬ₁` contradiction-proof predicate at code `13 = ⌜⊥⌝` (via functionality of `evalV`). -/
def badCodePiComp : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “p. ∀ u, !pairDef u p 13 → ∀ z, !checkProofBlueprint.resultDef.val z u → z = 1”

@[simp] theorem badCodeSigmaComp_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    badCodeSigmaComp.val.Evalb ![p] ↔ Bootstrapping.Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  rw [quote_falsum_eq_thirteen_V]
  have h13 : ORingStructure.numeral 13 = (13 : V) := by rw [numeral_eq_natCast]; norm_num
  simp [badCodeSigmaComp, checkProofBlueprint_eval_iff_proof, h13]

@[simp] theorem badCodePiComp_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    badCodePiComp.val.Evalb ![p] ↔ Bootstrapping.Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  classical
  rw [quote_falsum_eq_thirteen_V]
  have hev : badCodePiComp.val.Evalb ![p] ↔
      ∀ z : V, checkProofBlueprint.resultDef.val.Evalb ![z, ⟪p, (13 : V)⟫] → z = 1 := by
    have h13 : ORingStructure.numeral 13 = (13 : V) := by rw [numeral_eq_natCast]; norm_num
    simp [badCodePiComp, Semiformula.Evalb, h13]
  rw [hev]
  simp only [checkProofBlueprint, evalV_resultDef]
  constructor
  · intro h
    have h1 := (h _ rfl).symm
    exact (checkProofBlueprint_eval_iff_proof p 13).mp (by rw [checkProofBlueprint, evalV_resultDef]; exact h1)
  · intro hp z hz
    have h1 : (1 : V) = evalV checkProofPeanoAST ⟪p, (13 : V)⟫ := by
      simpa [checkProofBlueprint] using (checkProofBlueprint_eval_iff_proof p 13).mpr hp
    exact hz.trans h1.symm

/-- Computable `𝚺ᴬ₁` and `𝚷ᴬ₁` presentations of `PNP.FiniteObstruction.leastProof`. -/
def leastProofSigmaComp : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. !badCodeSigmaComp.val p ∧ ∀ q < p, ¬!badCodePiComp.val q”

def leastProofPiComp : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “p. !badCodePiComp.val p ∧ ∀ q < p, ¬!badCodeSigmaComp.val q”

@[simp] theorem leastProofSigmaComp_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    leastProofSigmaComp.val.Evalb ![p] ↔ PNP.FiniteObstruction.leastProof.val.Evalb ![p] := by
  simp [leastProofSigmaComp, PNP.FiniteObstruction.leastProof_eval]

@[simp] theorem leastProofPiComp_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    leastProofPiComp.val.Evalb ![p] ↔ PNP.FiniteObstruction.leastProof.val.Evalb ![p] := by
  simp [leastProofPiComp, PNP.FiniteObstruction.leastProof_eval]

/-- Computable positive and negative `𝚺ᴬ₁` presentations of the unchanged `boundedSwitched` language. -/
def languagePositiveComp : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ p <⁺ n,
    !leastProofSigmaComp.val p ∧ !PNP.ArithmeticCertificateNormalForm.familyPositive.val p x”

def languageNegativeComp : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ p <⁺ n,
    (¬!leastProofPiComp.val p ∨ !PNP.ArithmeticCertificateNormalForm.familyNegative.val p x)”

@[simp] theorem languagePositiveComp_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    languagePositiveComp.val.Evalb ![x] ↔
      (PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation)).Evalb ![x] := by
  rw [← PNP.ArithmeticCertificateNormalForm.languagePositive_eval]
  simp [languagePositiveComp, PNP.ArithmeticCertificateNormalForm.languagePositive,
    -PNP.ArithmeticCertificateNormalForm.languagePositive_eval,
    PNP.FiniteObstruction.leastProof, Semiformula.Evalb,
    Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton]

@[simp] theorem languageNegativeComp_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    languageNegativeComp.val.Evalb ![x] ↔
      ¬(PNP.LanguageTransport.boundedSwitched
        (PNP.DiagonalReduction.diagonalFamily PNP.ArithmeticEvaluator.relation)).Evalb ![x] := by
  rw [← PNP.ArithmeticCertificateNormalForm.languageNegative_eval]
  simp [languageNegativeComp, PNP.ArithmeticCertificateNormalForm.languageNegative,
    -PNP.ArithmeticCertificateNormalForm.languageNegative_eval,
    PNP.FiniteObstruction.leastProof, Semiformula.Evalb, imp_iff_not_or,
    Semiformula.eval_substs, Rew.q_subst, Function.comp_def,
    Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton]

/-- Computable `𝚷ᴬ₁` presentation of `PNP.ArithmeticSquareConsequences.matrix` (`!Lean.isNoncomputable`). -/
def certificatePiComp : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x, (¬!languagePositiveComp.val x ∨ ¬!PNP.ArithmeticCertificateNormalForm.failureDef.val w x 1) ∧
    (¬!languageNegativeComp.val x ∨ ¬!PNP.ArithmeticCertificateNormalForm.failureDef.val w x 0)”

theorem pa_matrix_iff_certificatePiComp :
    Peano ⊢ ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 certificatePiComp.val) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, certificatePiComp, PNP.ArithmeticSquareConsequences.matrix,
    PNP.LanguageTransport.certificate, Semiformula.eval_substs,
    Matrix.constant_eq_singleton, Matrix.fun_eq_vec_three]
  simp [Semiformula.Evalb, or_iff_not_imp_left, not_not]

/-- Closed computable bounded NNF matrix produced constructively without `Classical.choose`. -/
def normalizedBoundedMatrix : ArithmeticSemisentence 2 :=
  PNP.ConstructivePrenex.collectPi1 certificatePiComp.val

/-- Closed computable Gödel code of `normalizedBoundedMatrix` (symbolic; never `#eval`-unfolded). -/
def normalizedBoundedMatrixCode : Nat :=
  PNP.ConstructivePrenex.quoteSemiformulaNat normalizedBoundedMatrix

/-- Closed computable literal `Π₁` certificate formula `∀¹ normalizedBoundedMatrix`. -/
def normalizedCertificate : ArithmeticSemisentence 1 :=
  ∀¹ normalizedBoundedMatrix

/-- Closed computable Gödel code of `normalizedCertificate` (symbolic; never `#eval`-unfolded). -/
def normalizedCertificateCode : Nat :=
  PNP.ConstructivePrenex.quoteSemiformulaNat normalizedCertificate

theorem normalizedBoundedMatrix_bounded :
    PNP.BoundedTranslation.Bounded normalizedBoundedMatrix :=
  PNP.ConstructivePrenex.collectPi1_bounded certificatePiComp.pi_prop

theorem normalizedBoundedMatrixCode_eq_quote :
    normalizedBoundedMatrixCode = (⌜normalizedBoundedMatrix⌝ : Nat) :=
  PNP.ConstructivePrenex.quoteSemiformulaNat_eq_quote normalizedBoundedMatrix

theorem normalizedCertificate_prenexBounded :
    PNP.BoundedTranslation.PrenexBounded normalizedCertificate :=
  .universal (.matrix normalizedBoundedMatrix_bounded)

theorem normalizedCertificateCode_eq_quote :
    normalizedCertificateCode = (⌜normalizedCertificate⌝ : Nat) :=
  PNP.ConstructivePrenex.quoteSemiformulaNat_eq_quote normalizedCertificate

theorem pa_matrix_iff_normalizedCertificate :
    Peano ⊢ ∀¹ (PNP.ArithmeticSquareConsequences.matrix 🡘 normalizedCertificate) := by
  have hp : Peano ⊢ ∀¹ (certificatePiComp.val 🡘 normalizedCertificate) :=
    PNP.ConstructivePrenex.collectPi1_provable_one certificatePiComp.pi_prop
  apply complete.{0} Peano _
  intro M _ _
  have h₁ := Theory.Proof.sound pa_matrix_iff_certificatePiComp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have h₂ := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at h₁ h₂ ⊢
  intro w
  exact (h₁ w).trans (h₂ w)

/-! ### Faithful `StandardRoot.Heyting` Consequences for `normalizedCertificate` -/

section FaithfulConsequences

open PNP.BoundedTranslation PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure

theorem pa_existential_iff_normalizedCertificate :
    Peano ⊢ (∃¹ PNP.ArithmeticSquareConsequences.matrix) 🡘 ∃¹ normalizedCertificate := by
  apply complete.{0} Peano _
  intro M _ _
  have he := Theory.Proof.sound pa_matrix_iff_normalizedCertificate (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at he ⊢
  exact exists_congr he

theorem pa_instance_iff_normalizedCertificate (w : Nat) :
    Peano ⊢ PNP.ArithmeticSquareConsequences.matrix/[(↑w : ClosedTerm ℒₒᵣ)] 🡘
      normalizedCertificate/[(↑w : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _
  intro M _ _
  have he := Theory.Proof.sound pa_matrix_iff_normalizedCertificate (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at he
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using
    he (ORingStructure.numeral w)

theorem normalized_classical_result [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ normalizedCertificate) ∧
      ∀ w : Nat, Peano ⊬ normalizedCertificate/[(↑w : ClosedTerm ℒₒᵣ)] := by
  refine ⟨(Entailment.iff_of_E pa_existential_iff_normalizedCertificate).mp
    PNP.ArithmeticSquareConsequences.classical_result.1, ?_⟩
  intro w h
  exact PNP.ArithmeticSquareConsequences.classical_result.2 w
    ((Entailment.iff_of_E (pa_instance_iff_normalizedCertificate w)).mpr h)

theorem heyting_normalizedCertificate_erasure :
    Heyting ⊢ ∀¹ (normalizedCertificateᴺ 🡘 intuitionisticReading normalizedCertificate) :=
  heyting_universal_erasure normalizedCertificate normalizedCertificate_prenexBounded

theorem heyting_normalizedExistential_erasure :
    Heyting ⊢ (∃¹ normalizedCertificateᴺ) 🡘 ∃¹ intuitionisticReading normalizedCertificate :=
  PNP.BoundedTranslation.heyting_existential_erasure normalizedCertificate normalizedCertificate_prenexBounded

theorem normalized_faithful_double_negation [Entailment.Consistent Peano] :
    Heyting ⊢ ∼∼(∃¹ intuitionisticReading normalizedCertificate) := by
  have hn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation normalizedCertificate).mp
    normalized_classical_result.1
  have he : H ⊢ ((∃¹ normalizedCertificateᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading normalizedCertificate : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := H) heyting_normalizedExistential_erasure
  have hn' : H ⊢ ∼∼((∃¹ normalizedCertificateᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_neg] using
      OpenTheory.ofTheory (T := H) hn
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_neg] using
    Entailment.mdp (Entailment.CNNNN_of_C (Entailment.C_of_E_mp he)) hn'

theorem normalized_faithful_existential_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ ∃¹ intuitionisticReading normalizedCertificate := by
  intro h
  obtain ⟨w, hw⟩ := (existential_iff_pa_certificate normalizedCertificate normalizedCertificate_prenexBounded).mp h
  exact normalized_classical_result.2 w hw

theorem normalized_faithful_stability_unprovable [Entailment.Consistent Peano] :
    Heyting ⊬ (∼∼(∃¹ intuitionisticReading normalizedCertificate) 🡒
      ∃¹ intuitionisticReading normalizedCertificate) :=
  PNP.ObjectLogic.not_stable normalized_faithful_double_negation normalized_faithful_existential_unprovable

theorem normalized_stability_iff_conditional_certificate :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading normalizedCertificate) 🡒
      ∃¹ intuitionisticReading normalizedCertificate)) ↔
      ∃ w : Nat, Peano ⊢ ((∃¹ normalizedCertificate) 🡒 normalizedCertificate/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate normalizedCertificate normalizedCertificate_prenexBounded

theorem normalized_faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ intuitionisticReading normalizedCertificate)) ∧
    (Heyting ⊬ ∃¹ intuitionisticReading normalizedCertificate) ∧
    (Heyting ⊬ (∼∼(∃¹ intuitionisticReading normalizedCertificate) 🡒
      ∃¹ intuitionisticReading normalizedCertificate)) :=
  ⟨normalized_faithful_double_negation, normalized_faithful_existential_unprovable,
    normalized_faithful_stability_unprovable⟩

end FaithfulConsequences

end PNP.PrimitiveProofPredicate
