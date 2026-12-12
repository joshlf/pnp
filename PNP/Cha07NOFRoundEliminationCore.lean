/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Cha07InfoCompressionCore
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
import PNP.RandomizedQueryAndCommCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty NOF Pointer Jumping, Quasi-Privatisation, and Round Elimination (`Cha07`, Sections 2 & 4)
Formalizes the multiparty Number-on-the-Forehead (NOF) communication model for pointer jumping
(`MPJ_k` and non-Boolean `MPĴ_k`), `BNS92.NOFProtocol` embedding, finite Yao minimax bridge
(`RandomizedQueryAndCommCore.finite_yao_minimax`), generalized quasi-privatisation (`Lemma 10`),
the `[Cha07-E5]` conditional information-cost counterexample and unconditional `myopicIcost` repair,
message elimination and compression (`Lemma 11(1, 2, 3)`), and Boolean, `(k_m, k_c)`-split, and
non-Boolean round elimination (`Lemmas 12 and 13`) of Amit Chakrabarti, *"Lower Bounds for
Multi-Player Pointer Jumping"*, *CCC 2007* (`https://doi.org/10.1109/CCC.2007.14`), full version
ECCC TR07-014 (`https://eccc.weizmann.ac.il/report/2007/014/`).
-/

set_option autoImplicit false

namespace PNP.Cha07NOFRoundEliminationCore

open scoped BigOperators
open PNP.LRT22EntropyAndInfoTheoryCore
open PNP.Cha07InfoCompressionCore
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore (NOFProtocol)

/-! ## Section 1: Pointer Jumping (`MPJ_k` / `MPĴ_k`), `Lemma 6`, and Product-Update Marginals -/

section PointerJumping

/-- Input to `(m + 2)`-player pointer jumping over `[n]` with output alphabet `Alph`: Player `0` holds `i : Fin n`,
Players `1..m` hold layers `Fin m → Fin n → Fin n`, and Player `m + 1` holds `Fin n → Alph`. -/
abbrev MPJInput (m n : ℕ) (Alph : Type) : Type := Fin n × (Fin m → Fin n → Fin n) × (Fin n → Alph)
/-- Follow `m` pointer layers starting from vertex `i : Fin n`. -/
def mpjFollow : ∀ {m n : ℕ}, Fin n → (Fin m → Fin n → Fin n) → Fin n
  | 0, _, i, _ => i
  | _ + 1, _, i, fs => mpjFollow (fs 0 i) (fun t => fs t.succ)
/-- Follow the first `r` pointer layers (`r ≤ m`) starting from vertex `i : Fin n`. -/
def mpjPrefix : ∀ {m n : ℕ} (r : ℕ), r ≤ m → Fin n → (Fin m → Fin n → Fin n) → Fin n
  | _, _, 0, _, i, _ => i
  | 0, _, r + 1, hr, _, _ => absurd hr (Nat.not_succ_le_zero r)
  | _ + 1, _, r + 1, hr, i, fs => mpjPrefix r (Nat.le_of_succ_le_succ hr) (fs 0 i) (fun t => fs t.succ)
/-- Congruence of `mpjPrefix` in the step count `r`. -/
theorem mpjPrefix_congr {m n : ℕ} {r₁ r₂ : ℕ} (h : r₁ = r₂) (h₁ : r₁ ≤ m) (h₂ : r₂ ≤ m)
    (i : Fin n) (fs : Fin m → Fin n → Fin n) : mpjPrefix r₁ h₁ i fs = mpjPrefix r₂ h₂ i fs := by
  subst h; rfl
/-- One-step recurrence for `mpjPrefix`: advancing from `r` to `r + 1` applies layer `r`. -/
theorem mpjPrefix_succ : ∀ {m n : ℕ} (r : ℕ) (hr : r + 1 ≤ m) (i : Fin n) (fs : Fin m → Fin n → Fin n),
    mpjPrefix (r + 1) hr i fs = fs ⟨r, hr⟩ (mpjPrefix r (Nat.le_of_succ_le hr) i fs)
  | 0, _, _, hr, _, _ => absurd hr (Nat.not_succ_le_zero _)
  | _ + 1, _, 0, _, _, _ => by simp [mpjPrefix]
  | _ + 1, _, r + 1, hr, i, fs => mpjPrefix_succ r (Nat.le_of_succ_le_succ hr) (fs 0 i) (fun t => fs t.succ)
/-- `mpjPrefix m le_rfl` coincides with `mpjFollow`. -/
theorem mpjPrefix_full : ∀ {m n : ℕ} (i : Fin n) (fs : Fin m → Fin n → Fin n), mpjPrefix m le_rfl i fs = mpjFollow i fs
  | 0, _, _, _ => rfl
  | _ + 1, _, i, fs => mpjPrefix_full (fs 0 i) (fun t => fs t.succ)
/-- Pointer-jumping evaluation `MPJ_{m+2}(i, f₁..f_m, g) = g(f_m(...f₁(i)...))`. -/
def mpjEval {m n : ℕ} {Alph : Type} (x : MPJInput m n Alph) : Alph := x.2.2 (mpjFollow x.1 x.2.1)
/-- Embed `x' : MPJInput m n Alph` into `MPJInput (m + 1) n Alph` via `(j, G^{j:x'.1}, x'.2)`. -/
def mpjEmbedLayer {m n : ℕ} {Alph : Type} (j : Fin n) (G : Fin n → Fin n)
    (x' : MPJInput m n Alph) : MPJInput (m + 1) n Alph :=
  (j, Fin.cons (Function.update G j x'.1) x'.2.1, x'.2.2)
/-- **`Cha07` `Lemma 6`:** `MPJ_{m+3}(j, G^{j:a}, f₃..f_k) = MPJ_{m+2}(a, f₃..f_k)`. -/
@[simp] theorem mpjEval_embedLayer {m n : ℕ} {Alph : Type} (j : Fin n) (G : Fin n → Fin n) (x' : MPJInput m n Alph) :
    mpjEval (mpjEmbedLayer j G x') = mpjEval x' := by simp [mpjEval, mpjEmbedLayer, mpjFollow]
/-- Prefix vertex after `r + 1` layers of `mpjEmbedLayer j G x'` equals the `r`-layer prefix of `x'`. -/
@[simp] theorem mpjPrefix_embedLayer {m n : ℕ} {Alph : Type} (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (G : Fin n → Fin n) (x' : MPJInput m n Alph) :
    mpjPrefix (r + 1) (Nat.succ_le_succ hr) (mpjEmbedLayer j G x').1 (mpjEmbedLayer j G x').2.1 =
      mpjPrefix r hr x'.1 x'.2.1 := by simp [mpjEmbedLayer, mpjPrefix]
/-- Uniform distribution on `Fin n → α` equals the `n`-fold i.i.d. product of `unifDist α`. -/
theorem unifDist_fun_eq_piDist (n : ℕ) (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    unifDist (Fin n → α) = piDist (fun _ : Fin n => unifDist α) := by
  ext f; simp [unifDist_prob, piDist, Fintype.card_fin]
/-- Overwriting coordinate `j` of an i.i.d. tuple `G ~ ν^n` with an independent draw `a ~ ν` preserves the exact
product distribution `ν^n`. -/
theorem map_update_piDist {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (ν : FinDist α) (j : Fin n) :
    (prodDist ν (piDist (fun _ : Fin n => ν))).map (fun p => Function.update p.2 j p.1) =
      piDist (fun _ : Fin n => ν) := by
  ext F; unfold FinDist.map prodDist piDist; dsimp only; rw [Fintype.sum_prod_type]
  have hinner : ∀ a : α, (∑ G : Fin n → α,
        if Function.update G j a = F then ν.prob a * ∏ i : Fin n, ν.prob (G i) else 0) =
      if a = F j then ∏ i : Fin n, ν.prob (F i) else 0 := fun a => by
    by_cases ha : a = F j
    · subst ha; simp only [↓reduceIte]
      let term : Fin n → α → ℝ := fun i b =>
        if i = j then ν.prob (F j) * ν.prob b else if b = F i then ν.prob (F i) else 0
      have hterm : ∀ G : Fin n → α,
          (if Function.update G j (F j) = F then ν.prob (F j) * ∏ i : Fin n, ν.prob (G i) else 0) =
          ∏ i : Fin n, term i (G i) := fun G => by
        by_cases hup : Function.update G j (F j) = F
        · simp only [hup, ↓reduceIte]
          rw [← Finset.mul_prod_erase Finset.univ (fun i => ν.prob (G i)) (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i => term i (G i)) (Finset.mem_univ j), ← mul_assoc]
          simp only [term, ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun i hi => by
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [hij, show G i = F i by simpa [Function.update, hij] using congrFun hup i]
        · simp only [hup, ↓reduceIte]
          have hex : ∃ i : Fin n, i ≠ j ∧ G i ≠ F i := by
            by_contra hall; push Not at hall; apply hup; funext i
            by_cases hij : i = j <;> [(subst hij; simp); simp [Function.update, hij, hall i hij]]
          obtain ⟨i₀, hi₀j, hi₀ne⟩ := hex
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [term, hi₀j, hi₀ne])).symm
      simp_rw [hterm]; rw [← Fintype.prod_sum term]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j <;> [(subst hij; simp [term, ← Finset.mul_sum, ν.sum_one]); simp [term, hij]]
    · simp only [ha, ↓reduceIte]; exact Finset.sum_eq_zero fun G _ => by
        simp [show Function.update G j a ≠ F from fun heq => ha (by simpa using congrFun heq j)]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- Uniform input distribution `U_{m+2}` on `MPJInput m n Alph`. -/
noncomputable def mpjUnifDist (m n : ℕ) (Alph : Type) [Fintype Alph] [DecidableEq Alph]
    [Nonempty Alph] (hn : 0 < n) : FinDist (MPJInput m n Alph) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; unifDist (MPJInput m n Alph)
/-- Factor `mpjUnifDist m n Alph` as the independent product of its first coordinate and tail. -/
theorem mpjUnifDist_eq_prodDist (m n : ℕ) (Alph : Type) [Fintype Alph] [DecidableEq Alph] [Nonempty Alph] (hn : 0 < n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    mpjUnifDist m n Alph hn = prodDist (unifDist (Fin n)) (unifDist ((Fin m → Fin n → Fin n) × (Fin n → Alph))) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext x; simp [mpjUnifDist, prodDist, unifDist_prob, Fintype.card_prod]; ring
/-- Lift an arbitrary distribution `D` on `MPJInput m n Alph` to `MPJInput (m + 1) n Alph`. -/
noncomputable def mpjLiftDist {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (hn : 0 < n) (D : FinDist (MPJInput m n Alph)) : FinDist (MPJInput (m + 1) n Alph) :=
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
  (prodDist (unifDist (Fin n)) (prodDist D νG)).map (fun t => mpjEmbedLayer t.1 t.2.2 t.2.1)
private theorem map_update_prod_tail {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : FinDist α) (μ : FinDist β) (j : Fin n) :
    let νG := piDist (fun _ : Fin n => ν)
    (prodDist (prodDist ν μ) νG).map (fun t => (Function.update t.2 j t.1.1, t.1.2)) = prodDist νG μ := by
  intro νG; ext ⟨F, tl⟩; unfold FinDist.map prodDist; dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have htl : ∀ tl' : β, (∑ a : α, ∑ G : Fin n → α, if (Function.update G j a, tl') = (F, tl)
        then ν.prob a * μ.prob tl' * νG.prob G else 0) =
      if tl' = tl then μ.prob tl * ∑ a : α, ∑ G : Fin n → α,
        if Function.update G j a = F then ν.prob a * νG.prob G else 0 else 0 := fun tl' => by
    by_cases h : tl' = tl
    · subst h; simp only [↓reduceIte, Prod.mk.injEq, and_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · simp only [h, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun G _ => by
        simp [show (Function.update G j a, tl') ≠ (F, tl) from fun heq => h (congrArg Prod.snd heq)]
  simp_rw [htl, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rw [mul_comm (μ.prob tl)]; congr 1
  have hup := congrArg (fun d : FinDist (Fin n → α) => d.prob F) (map_update_piDist ν j)
  simpa [FinDist.map, prodDist, Fintype.sum_prod_type, νG] using hup
/-- Lifting the uniform distribution `U_{m+2}` yields the exact uniform distribution `U_{m+3}`. -/
theorem mpjLiftDist_unif (m n : ℕ) (Alph : Type) [Fintype Alph] [DecidableEq Alph] [Nonempty Alph] (hn : 0 < n) :
    mpjLiftDist hn (mpjUnifDist m n Alph hn) = mpjUnifDist (m + 1) n Alph hn := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfst : (mpjUnifDist m n Alph hn).map Prod.fst = unifDist (Fin n) := by
    rw [mpjUnifDist_eq_prodDist, map_fst_prodDist]
  let U1 := unifDist (Fin n); let UF := piDist (fun _ : Fin n => U1)
  let UT := unifDist ((Fin m → Fin n → Fin n) × (Fin n → Alph)); let e : MPJInput (m + 1) n Alph ≃
      Fin n × (Fin n → Fin n) × ((Fin m → Fin n → Fin n) × (Fin n → Alph)) :=
    { toFun := fun x => (x.1, x.2.1 0, (fun s => x.2.1 s.succ, x.2.2))
      invFun := fun z => (z.1, Fin.cons z.2.1 z.2.2.1, z.2.2.2)
      left_inv := fun x => Prod.ext rfl (Prod.ext (funext fun t => Fin.cases rfl (fun _ => rfl) t) rfl)
      right_inv := fun _ => by simp }
  have hstep1 : (prodDist U1 (prodDist (mpjUnifDist m n Alph hn) UF)).map
      (fun t => (t.1, Function.update t.2.2 t.1 t.2.1.1, t.2.1.2)) = prodDist U1 (prodDist UF UT) := by
    ext ⟨j₀, F₀, tl₀⟩; rw [show mpjUnifDist m n Alph hn = prodDist U1 UT from mpjUnifDist_eq_prodDist m n Alph hn]
    unfold FinDist.map prodDist; dsimp only; rw [Fintype.sum_prod_type]
    have hj : ∀ j : Fin n, (∑ t : MPJInput m n Alph × (Fin n → Fin n),
          if (j, Function.update t.2 j t.1.1, t.1.2) = (j₀, F₀, tl₀)
          then U1.prob j * (U1.prob t.1.1 * UT.prob t.1.2 * UF.prob t.2) else 0) =
        if j = j₀ then U1.prob j₀ * (UF.prob F₀ * UT.prob tl₀) else 0 := fun j => by
      by_cases hj0 : j = j₀
      · subst hj0; simp only [↓reduceIte, Prod.mk.injEq, true_and]
        have hup := congrArg (fun d : FinDist ((Fin n → Fin n) × ((Fin m → Fin n → Fin n) × (Fin n → Alph))) =>
          d.prob (F₀, tl₀)) (map_update_prod_tail U1 UT j)
        have hpull : (∑ t : MPJInput m n Alph × (Fin n → Fin n),
              if Function.update t.2 j t.1.1 = F₀ ∧ t.1.2 = tl₀
              then U1.prob j * (U1.prob t.1.1 * UT.prob t.1.2 * UF.prob t.2) else 0) =
            U1.prob j * ∑ t : MPJInput m n Alph × (Fin n → Fin n),
              if (Function.update t.2 j t.1.1, t.1.2) = (F₀, tl₀)
              then U1.prob t.1.1 * UT.prob t.1.2 * UF.prob t.2 else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Prod.mk.injEq]; split_ifs <;> ring
        rw [hpull]; unfold FinDist.map prodDist at hup; dsimp only [UF] at hup ⊢
        convert congrArg (U1.prob j * ·) hup
      · simp only [hj0, ↓reduceIte]; exact Finset.sum_eq_zero fun t _ => by
          simp [show (j, Function.update t.2 j t.1.1, t.1.2) ≠ (j₀, F₀, tl₀) from fun h => hj0 (congrArg Prod.fst h)]
    simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold mpjLiftDist; rw [hfst]
  rw [show (fun t : Fin n × MPJInput m n Alph × (Fin n → Fin n) => mpjEmbedLayer t.1 t.2.2 t.2.1) =
    e.symm ∘ (fun t => (t.1, Function.update t.2.2 t.1 t.2.1.1, t.2.1.2)) from rfl, ← map_comp_dist, hstep1]
  ext y; unfold FinDist.map prodDist; dsimp only; rw [Finset.sum_eq_single (e y)]
  · simp only [e.symm_apply_apply, ↓reduceIte, mpjUnifDist, U1, UF, UT, ← unifDist_fun_eq_piDist,
      unifDist_prob, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
      pow_succ, mul_inv]; ring
  · intro z _ hne; simp [show e.symm z ≠ y from fun h => hne (e.symm.injective (by simpa using h))]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end PointerJumping

/-! ## Section 2: One-Way NOF Protocols, Subclasses, `BNS92` Embedding, and Yao Minimax -/

section NOFProtocols

/-- Cast `Fin (2 ^ a)` to `Fin (2 ^ b)` along `a = b` preserving `.val` definitionally. -/
def castFinPow {a b : ℕ} (h : a = b) (v : Fin (2 ^ a)) : Fin (2 ^ b) := ⟨v.val, h ▸ v.isLt⟩
@[simp] private theorem castFinPow_val {a b : ℕ} (h : a = b) (v : Fin (2 ^ a)) : (castFinPow h v).val = v.val := rfl
/-- Replace Player `0`'s message length in `sigTail` with `L`. -/
abbrev cons0Sig {m : ℕ} (L : ℕ) (sigTail : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ :=
  fun q => if q.val = 0 then L else sigTail q
private theorem cons0Sig_zero {m : ℕ} (L : ℕ) (sigTail : Fin (m + 1) → ℕ) : cons0Sig L sigTail 0 = L := rfl
private theorem cons0Sig_of_zero {m : ℕ} (L : ℕ) (sigTail : Fin (m + 1) → ℕ) {q : Fin (m + 1)}
    (hq : q.val = 0) : cons0Sig L sigTail q = L := by simp [cons0Sig, hq]
private theorem cons0Sig_of_ne_zero {m : ℕ} (L : ℕ) (sigTail : Fin (m + 1) → ℕ) {q : Fin (m + 1)}
    (hq : q.val ≠ 0) : cons0Sig L sigTail q = sigTail q := by simp [cons0Sig, hq]
/-- Two `MPJInput m n Alph` instances agree on all foreheads except Player `p`'s forehead. -/
def SameExcept {m n : ℕ} {Alph : Type} (p : Fin (m + 2)) (x y : MPJInput m n Alph) : Prop :=
  if p.val = 0 then x.2.1 = y.2.1 ∧ x.2.2 = y.2.2
  else if p.val ≤ m then x.1 = y.1 ∧ (∀ s : Fin m, s.val + 1 ≠ p.val → x.2.1 s = y.2.1 s) ∧ x.2.2 = y.2.2
  else x.1 = y.1 ∧ x.2.1 = y.2.1
/-- Two `MPJInput m n Alph` instances give Player `p` the same myopic view (`x₀..x_{p-1}, x_{p+1}`). -/
def SameMyopicView {m n : ℕ} {Alph : Type} (p : Fin (m + 2)) (x y : MPJInput m n Alph) : Prop :=
  if p.val = 0 then
    if hm : 0 < m then x.2.1 ⟨0, hm⟩ = y.2.1 ⟨0, hm⟩ else x.2.2 = y.2.2
  else if p.val ≤ m then
    x.1 = y.1 ∧ (∀ s : Fin m, s.val + 1 < p.val → x.2.1 s = y.2.1 s) ∧
      (if hnext : p.val < m then x.2.1 ⟨p.val, hnext⟩ = y.2.1 ⟨p.val, hnext⟩ else x.2.2 = y.2.2)
  else x.1 = y.1 ∧ x.2.1 = y.2.1
/-- Two `MPJInput m n Alph` instances give Player `p` the same conservative view. -/
def SameConservativeView {m n : ℕ} {Alph : Type} (p : Fin (m + 2)) (x y : MPJInput m n Alph) : Prop :=
  if p.val = 0 then x.2.1 = y.2.1 ∧ x.2.2 = y.2.2
  else if hp : p.val ≤ m then
    mpjPrefix (p.val - 1) (by omega) x.1 x.2.1 = mpjPrefix (p.val - 1) (by omega) y.1 y.2.1 ∧
      (∀ s : Fin m, p.val ≤ s.val → x.2.1 s = y.2.1 s) ∧ x.2.2 = y.2.2
  else mpjFollow x.1 x.2.1 = mpjFollow y.1 y.2.1
/-- Prefix transcript of messages sent by Players `0, ..., r - 1`. -/
abbrev PrefixTrans {m : ℕ} (sig : Fin (m + 1) → ℕ) (r : ℕ) : Type := ∀ q : Fin (m + 1), q.val < r → Fin (2 ^ sig q)
/-- Full transcript of messages sent by Players `0, ..., m`. -/
abbrev FullTrans {m : ℕ} (sig : Fin (m + 1) → ℕ) : Type := ∀ q : Fin (m + 1), Fin (2 ^ sig q)
/-- Deterministic `(m + 2)`-party one-way NOF protocol with signature `sig : Fin (m + 1) → ℕ`. -/
structure OneWayNOFDet (m n : ℕ) (Alph : Type) (sig : Fin (m + 1) → ℕ) where
  -- Message function for Player `p : Fin (m + 1)`.
  msg : (p : Fin (m + 1)) → MPJInput m n Alph → PrefixTrans sig p.val → Fin (2 ^ sig p)
  -- Final output function computed by Player `m + 1`.
  out : MPJInput m n Alph → FullTrans sig → Alph
  -- NOF obliviousness for each speaking player `p : Fin (m + 1)`.
  msg_nof : ∀ (p : Fin (m + 1)) x y tr, SameExcept p.castSucc x y → msg p x tr = msg p y tr
  -- NOF obliviousness for the final output player `m + 1`.
  out_nof : ∀ x y tr, SameExcept (Fin.last (m + 1)) x y → out x tr = out y tr
section NOFProtoCore
variable {m n : ℕ} {Alph : Type} {sig : Fin (m + 1) → ℕ}
/-- Total message bits communicated by Players `0..m` in a `OneWayNOFDet` protocol. -/
def OneWayNOFDet.cost (_ : OneWayNOFDet m n Alph sig) : ℕ := ∑ p : Fin (m + 1), sig p
/-- Compute the first `r` messages (`r ≤ m + 1`) of a deterministic one-way NOF protocol. -/
def OneWayNOFDet.trace (P : OneWayNOFDet m n Alph sig) :
    ∀ (r : ℕ), r ≤ m + 1 → MPJInput m n Alph → PrefixTrans sig r
  | 0, _, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | r + 1, hr, x, q, hq =>
      if hlt : q.val < r then P.trace r (Nat.le_of_succ_le hr) x q hlt
      else castFinPow (congrArg sig (Fin.ext (by dsimp only; omega) : (⟨r, hr⟩ : Fin (m + 1)) = q))
        (P.msg ⟨r, hr⟩ x (P.trace r (Nat.le_of_succ_le hr) x))
/-- Player `0`'s message on input `x`. -/
def OneWayNOFDet.msg0 (P : OneWayNOFDet m n Alph sig) (x : MPJInput m n Alph) : Fin (2 ^ sig 0) :=
  P.msg 0 x (fun _ h => absurd h (Nat.not_lt_zero _))
/-- Full transcript produced by `P` on input `x`. -/
def OneWayNOFDet.fullTrace (P : OneWayNOFDet m n Alph sig) (x : MPJInput m n Alph) : FullTrans sig :=
  fun q => P.trace (m + 1) le_rfl x q q.isLt
/-- Deterministic output `P.eval x : Alph`. -/
def OneWayNOFDet.eval (P : OneWayNOFDet m n Alph sig) (x : MPJInput m n Alph) : Alph := P.out x (P.fullTrace x)
/-- Trace of `P` with Player `0`'s message overridden by `m₀ : Fin (2 ^ sig 0)`. -/
def OneWayNOFDet.traceFrom (P : OneWayNOFDet m n Alph sig) (m₀ : Fin (2 ^ sig 0)) :
    ∀ (r : ℕ), 1 ≤ r → r ≤ m + 1 → MPJInput m n Alph → PrefixTrans sig r
  | 0, h1, _, _, _, _ => absurd h1 (by omega)
  | 1, _, _, _, q, hq =>
      castFinPow (congrArg sig (Fin.ext (by simp only [Fin.val_zero]; omega) : (0 : Fin (m + 1)) = q)) m₀
  | r + 2, _, hr, x, q, hq =>
      if hlt : q.val < r + 1 then P.traceFrom m₀ (r + 1) (by omega) (by omega) x q hlt
      else castFinPow (congrArg sig (Fin.ext (by dsimp only; omega) : (⟨r + 1, hr⟩ : Fin (m + 1)) = q))
        (P.msg ⟨r + 1, hr⟩ x (P.traceFrom m₀ (r + 1) (by omega) (by omega) x))
/-- Output of `P` when Player `0`'s message is overridden with `m₀`. -/
def OneWayNOFDet.evalWithMsg0 (P : OneWayNOFDet m n Alph sig) (m₀ : Fin (2 ^ sig 0)) (x : MPJInput m n Alph) : Alph :=
  P.out x (fun q => P.traceFrom m₀ (m + 1) (by omega) le_rfl x q q.isLt)
/-- Overriding Player `0`'s message with `P.msg0 x` recovers `P.eval x` exactly. -/
theorem OneWayNOFDet.evalWithMsg0_msg0 (P : OneWayNOFDet m n Alph sig) (x : MPJInput m n Alph) :
    P.evalWithMsg0 (P.msg0 x) x = P.eval x := by
  have htr : ∀ (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ m + 1), P.traceFrom (P.msg0 x) r h1 hr x = P.trace r hr x := by
    intro r; induction r with
    | zero => intro h1; omega
    | succ k ih => cases k with
      | zero =>
          intro _ _; funext q hq; have hq0 : q = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst hq0; apply Fin.ext
          simp only [OneWayNOFDet.traceFrom, OneWayNOFDet.trace, OneWayNOFDet.msg0, Fin.val_zero,
            Nat.not_lt_zero, ↓reduceDIte, castFinPow_val]
          exact congrArg (fun t => (P.msg 0 x t).val) (by funext _ h; exact absurd h (Nat.not_lt_zero _))
      | succ k =>
          intro _ hr; have ih' := ih (by omega) (by omega); funext q hq
          conv_lhs => unfold OneWayNOFDet.traceFrom
          conv_rhs => unfold OneWayNOFDet.trace
          by_cases hlt : q.val < k + 1
          · simp only [hlt, ↓reduceDIte]; exact congrFun (congrFun ih' q) hlt
          · simp only [hlt, ↓reduceDIte, ih']
  unfold OneWayNOFDet.evalWithMsg0 OneWayNOFDet.eval OneWayNOFDet.fullTrace
  congr 1; funext q; exact congrFun (congrFun (htr (m + 1) (by omega) le_rfl) q) q.isLt
/-- A protocol is **myopic** if every Player `p` depends only on `SameMyopicView p`. -/
def IsMyopic (P : OneWayNOFDet m n Alph sig) : Prop :=
  (∀ (p : Fin (m + 1)) x y tr, SameMyopicView p.castSucc x y → P.msg p x tr = P.msg p y tr) ∧
  (∀ x y tr, SameMyopicView (Fin.last (m + 1)) x y → P.out x tr = P.out y tr)
/-- A protocol is **conservative** if every Player `p` depends only on `SameConservativeView p`. -/
def IsConservative (P : OneWayNOFDet m n Alph sig) : Prop :=
  (∀ (p : Fin (m + 1)) x y tr, SameConservativeView p.castSucc x y → P.msg p x tr = P.msg p y tr) ∧
  (∀ x y tr, SameConservativeView (Fin.last (m + 1)) x y → P.out x tr = P.out y tr)
/-- A protocol is **`(k_m, k_c)`-split** (`k_m + k_c = m + 2`): Players `0..k_m-1` myopic, rest conservative. -/
def IsSplit (km kc : ℕ) (P : OneWayNOFDet m n Alph sig) : Prop :=
  km + kc = m + 2 ∧
  (∀ (p : Fin (m + 1)) x y tr, p.val < km → SameMyopicView p.castSucc x y → P.msg p x tr = P.msg p y tr) ∧
  (∀ (p : Fin (m + 1)) x y tr, km ≤ p.val → SameConservativeView p.castSucc x y → P.msg p x tr = P.msg p y tr) ∧
  (m + 1 < km → ∀ x y tr, SameMyopicView (Fin.last (m + 1)) x y → P.out x tr = P.out y tr) ∧
  (km ≤ m + 1 → ∀ x y tr, SameConservativeView (Fin.last (m + 1)) x y → P.out x tr = P.out y tr)
/-- Purely myopic equals `(m + 2, 0)`-split. -/
theorem isMyopic_iff_isSplit (P : OneWayNOFDet m n Alph sig) : IsMyopic P ↔ IsSplit (m + 2) 0 P :=
  ⟨fun ⟨hm, ho⟩ => ⟨by omega, fun p x y tr _ h => hm p x y tr h, fun _ _ _ _ h => absurd h (by omega),
    fun _ => ho, fun h => absurd h (by omega)⟩,
   fun ⟨_, hm, _, ho, _⟩ => ⟨fun p x y tr h => hm p x y tr (by omega) h, ho (by omega)⟩⟩
/-- Purely conservative equals `(0, m + 2)`-split. -/
theorem isConservative_iff_isSplit (P : OneWayNOFDet m n Alph sig) : IsConservative P ↔ IsSplit 0 (m + 2) P :=
  ⟨fun ⟨hc, ho⟩ => ⟨by omega, fun _ _ _ _ h => absurd h (by omega), fun p x y tr _ h => hc p x y tr h,
    fun h => absurd h (by omega), fun _ => ho⟩,
   fun ⟨_, _, hc, _, ho⟩ => ⟨fun p x y tr h => hc p x y tr (Nat.zero_le _) h, ho (Nat.zero_le _)⟩⟩
end NOFProtoCore
/-- Trivial constant protocol outputting `a₀`, belonging to every subclass. -/
def constNOFDet {m n : ℕ} {Alph : Type} (sig : Fin (m + 1) → ℕ) (a₀ : Alph) : OneWayNOFDet m n Alph sig where
  msg p _ _ := ⟨0, Nat.pow_pos (by omega)⟩; out _ _ := a₀; msg_nof _ _ _ _ _ := rfl; out_nof _ _ _ _ := rfl
/-- `constNOFDet` is myopic. -/
theorem constNOFDet_isMyopic {m n : ℕ} {Alph : Type} (sig : Fin (m + 1) → ℕ) (a₀ : Alph) :
    IsMyopic (constNOFDet (m := m) (n := n) sig a₀) := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
/-- `constNOFDet` is conservative. -/
theorem constNOFDet_isConservative {m n : ℕ} {Alph : Type} (sig : Fin (m + 1) → ℕ) (a₀ : Alph) :
    IsConservative (constNOFDet (m := m) (n := n) sig a₀) := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
/-- `constNOFDet` is `(km, kc)`-split whenever `km + kc = m + 2`. -/
theorem constNOFDet_isSplit {m n : ℕ} {Alph : Type} (sig : Fin (m + 1) → ℕ) (a₀ : Alph)
    {km kc : ℕ} (hsum : km + kc = m + 2) : IsSplit km kc (constNOFDet (m := m) (n := n) sig a₀) :=
  ⟨hsum, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
/-- Uniform per-party input sum type for embedding `OneWayNOFDet` into `BNS92.NOFProtocol`. -/
abbrev MPJPartyInput (n : ℕ) (Alph : Type) : Type := Fin n ⊕ (Fin n → Fin n) ⊕ (Fin n → Alph)
/-- Encode `MPJInput m n Alph` as a `Fin (m + 2)` tuple of `MPJPartyInput` foreheads. -/
def mpjToTuple {m n : ℕ} {Alph : Type} (x : MPJInput m n Alph) : Fin (m + 2) → MPJPartyInput n Alph := fun p =>
  if hp0 : p.val = 0 then Sum.inl x.1
  else if pm : p.val ≤ m then Sum.inr (Sum.inl (x.2.1 ⟨p.val - 1, by omega⟩))
  else Sum.inr (Sum.inr x.2.2)
/-- Decode a `Fin (m + 2)` forehead tuple back to `MPJInput m n Alph`. -/
def tupleToMPJ {m n : ℕ} {Alph : Type} (hn : 0 < n) (a₀ : Alph)
    (u : Fin (m + 2) → MPJPartyInput n Alph) : MPJInput m n Alph :=
  (match u 0 with | Sum.inl i => i | _ => ⟨0, hn⟩, fun t => match u ⟨t.val + 1, by have := t.isLt; omega⟩ with
     | Sum.inr (Sum.inl f) => f | _ => fun _ => ⟨0, hn⟩,
   match u (Fin.last (m + 1)) with | Sum.inr (Sum.inr h) => h | _ => fun _ => a₀)
/-- `tupleToMPJ` is a left inverse to `mpjToTuple`. -/
theorem tupleToMPJ_mpjToTuple {m n : ℕ} {Alph : Type} (hn : 0 < n) (a₀ : Alph)
    (x : MPJInput m n Alph) : tupleToMPJ hn a₀ (mpjToTuple x) = x := by
  refine Prod.ext (by simp [tupleToMPJ, mpjToTuple]) (Prod.ext ?_ (by simp [tupleToMPJ, mpjToTuple]))
  funext t; simp [tupleToMPJ, mpjToTuple]
private theorem sameExcept_tupleToMPJ {m n : ℕ} {Alph : Type} (hn : 0 < n) (a₀ : Alph)
    (p : Fin (m + 2)) {u v : Fin (m + 2) → MPJPartyInput n Alph} (huv : ∀ q : Fin (m + 2), q ≠ p → u q = v q) :
    SameExcept p (tupleToMPJ hn a₀ u) (tupleToMPJ hn a₀ v) := by
  have hval : ∀ {q : Fin (m + 2)}, q.val ≠ p.val → u q = v q := fun h => huv _ (fun heq => h (congrArg Fin.val heq))
  have hp := p.isLt; unfold SameExcept tupleToMPJ; dsimp only; split_ifs with h0 hle
  · exact ⟨funext fun t => by rw [hval (by simp; omega)], by rw [hval (by simp; omega)]⟩
  · exact ⟨by rw [hval (by simp; omega)], fun s hs => by rw [hval (by simp; omega)], by rw [hval (by simp; omega)]⟩
  · exact ⟨by rw [hval (by simp; omega)], funext fun t => by rw [hval (by simp; omega)]⟩
private def embedAux {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (P : OneWayNOFDet m n Bool sig) : (k r : ℕ) → k + r = m + 1 → PrefixTrans sig r →
      NOFProtocol (m + 2) (MPJPartyInput n Bool)
  | 0, r, hkr, tr =>
      let trFull : FullTrans sig := fun q => tr q (by have := q.isLt; omega)
      .send (Fin.last (m + 1)) (fun u => P.out (tupleToMPJ hn false u) trFull)
        (fun u v huv => P.out_nof _ _ trFull (sameExcept_tupleToMPJ hn false (Fin.last (m + 1)) huv))
        (.leaf false) (.leaf true)
  | k + 1, r, hkr, tr =>
      NOFProtocol.sendBits (⟨r, by omega⟩ : Fin (m + 1)).castSucc
        (fun u => (P.msg ⟨r, by omega⟩ (tupleToMPJ hn false u) tr).val)
        (fun u v huv => congrArg Fin.val (P.msg_nof ⟨r, by omega⟩ _ _ tr (sameExcept_tupleToMPJ hn false _ huv)))
        (sig ⟨r, by omega⟩) (fun v => embedAux hn P k (r + 1) (by omega) fun q hq =>
          if hlt : q.val < r then tr q hlt else
            castFinPow (congrArg sig (Fin.ext (by dsimp only; omega) : (⟨r, by omega⟩ : Fin (m + 1)) = q)) v)
/-- Embed any Boolean deterministic `OneWayNOFDet` protocol into `BNS92.NOFProtocol`. -/
def OneWayNOFDet.toBNS92 {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (P : OneWayNOFDet m n Bool sig) : NOFProtocol (m + 2) (MPJPartyInput n Bool) :=
  embedAux hn P (m + 1) 0 (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
private theorem eval_embedAux {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (P : OneWayNOFDet m n Bool sig) : ∀ (k r : ℕ) (hkr : k + r = m + 1) (x : MPJInput m n Bool),
      (embedAux hn P k r hkr (P.trace r (by omega) x)).eval (mpjToTuple x) = P.eval x
  | 0, r, hkr, x => by
      have hrm : r = m + 1 := by omega
      subst hrm; simp only [embedAux, NOFProtocol.eval, tupleToMPJ_mpjToTuple, OneWayNOFDet.eval]
      unfold OneWayNOFDet.fullTrace
      cases h : P.out x (fun q => P.trace (m + 1) le_rfl x q q.isLt) <;> simp
  | k + 1, r, hkr, x => by
      unfold embedAux
      refine (NOFProtocol.eval_sendBits (⟨r, by omega⟩ : Fin (m + 1)).castSucc
        (fun u => (P.msg ⟨r, by omega⟩ (tupleToMPJ hn false u) (P.trace r (by omega) x)).val)
        (fun u v huv => congrArg Fin.val (P.msg_nof ⟨r, by omega⟩ _ _ _ (sameExcept_tupleToMPJ hn false _ huv)))
        (sig ⟨r, by omega⟩) _ (mpjToTuple x)).trans ?_
      simp only [tupleToMPJ_mpjToTuple]
      have hmod : (⟨(P.msg ⟨r, by omega⟩ x (P.trace r (by omega) x)).val % 2 ^ sig ⟨r, by omega⟩,
          Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ : Fin (2 ^ sig ⟨r, by omega⟩)) =
          P.msg ⟨r, by omega⟩ x (P.trace r (by omega) x) :=
        Fin.ext (Nat.mod_eq_of_lt (P.msg ⟨r, by omega⟩ x _).isLt)
      rw [hmod]; exact eval_embedAux hn P k (r + 1) (by omega) x
/-- Exact semantic agreement between `P.toBNS92` and `P.eval` on every `MPJInput`. -/
theorem OneWayNOFDet.eval_toBNS92 {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (P : OneWayNOFDet m n Bool sig) (x : MPJInput m n Bool) : (P.toBNS92 hn).eval (mpjToTuple x) = P.eval x := by
  have h0 : (fun (_ : Fin (m + 1)) (h : _ < 0) => absurd h (Nat.not_lt_zero _)) =
      P.trace 0 (Nat.zero_le _) x := by funext q h; exact absurd h (Nat.not_lt_zero _)
  unfold OneWayNOFDet.toBNS92; rw [h0]; exact eval_embedAux hn P (m + 1) 0 (by omega) x
private theorem cost_embedAux_le {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (P : OneWayNOFDet m n Bool sig) : ∀ (k r : ℕ) (hkr : k + r = m + 1) (tr : PrefixTrans sig r),
      (embedAux hn P k r hkr tr).cost ≤ (∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => r ≤ q.val), sig q) + 1
  | 0, r, hkr, tr => by simp [embedAux, NOFProtocol.cost]
  | k + 1, r, hkr, tr => by
      dsimp only [embedAux]; have hr : r < m + 1 := by omega
      have hsplit : (∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => r ≤ q.val), sig q) =
          sig ⟨r, hr⟩ + ∑ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => r + 1 ≤ q.val), sig q := by
        rw [← Finset.add_sum_erase _ _ (by simp : (⟨r, hr⟩ : Fin (m + 1)) ∈ _)]; congr 1
        refine Finset.sum_congr (by
          ext q; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne, hle⟩ => by have : q.val ≠ r := fun h => hne (Fin.ext h); omega,
            fun hle => ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, by omega⟩⟩)
          (fun _ _ => rfl)
      rw [hsplit, Nat.add_assoc]
      exact NOFProtocol.cost_sendBits_le _ _ _ _ _ _ (fun _ => cost_embedAux_le hn P k (r + 1) (by omega) _)
/-- Communication cost bound for the `BNS92` embedding: `P.toBNS92.cost ≤ P.cost + 1`. -/
theorem OneWayNOFDet.cost_toBNS92_le {m n : ℕ} (hn : 0 < n) {sig : Fin (m + 1) → ℕ}
    (P : OneWayNOFDet m n Bool sig) : (P.toBNS92 hn).cost ≤ P.cost + 1 := by
  simpa [OneWayNOFDet.toBNS92, OneWayNOFDet.cost] using
    cost_embedAux_le hn P (m + 1) 0 (by omega) (fun _ h => absurd h (Nat.not_lt_zero _))
/-- Error indicator `1[a ≠ b] ∈ {0, 1}` in `ℝ`. -/
noncomputable def errInd {Alph : Type} [DecidableEq Alph] (a b : Alph) : ℝ := if a = b then 0 else 1
/-- Distributional error `err(P, D)` of a deterministic protocol `P` under `D`. -/
noncomputable def detErr {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    {sig : Fin (m + 1) → ℕ} (P : OneWayNOFDet m n Alph sig) (D : FinDist (MPJInput m n Alph)) : ℝ :=
  expect D (fun x => errInd (P.eval x) (mpjEval x))
/-- Public-coin randomized one-way NOF protocol restricted to subclass `Class`. -/
abbrev RandNOF (m n : ℕ) (Alph : Type) (sig : Fin (m + 1) → ℕ) (Class : OneWayNOFDet m n Alph sig → Prop) : Type :=
  PNP.RandomizedQueryAndCommCore.FinDist { P : OneWayNOFDet m n Alph sig // Class P }
/-- Expected error of a randomized protocol `R` on a fixed input `x`. -/
noncomputable def randInputErr {m n : ℕ} {Alph : Type} [DecidableEq Alph]
    {sig : Fin (m + 1) → ℕ} {Class : OneWayNOFDet m n Alph sig → Prop}
    (R : RandNOF m n Alph sig Class) (x : MPJInput m n Alph) : ℝ :=
  R.expect (fun P => errInd (P.val.eval x) (mpjEval x))
private theorem range_err_finite {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    {sig : Fin (m + 1) → ℕ} {Class : OneWayNOFDet m n Alph sig → Prop} :
    (Set.range (fun (P : { P : OneWayNOFDet m n Alph sig // Class P })
      (x : MPJInput m n Alph) => errInd (P.val.eval x) (mpjEval x))).Finite := by
  refine (Set.finite_range (fun (b : MPJInput m n Alph → Bool) (x : MPJInput m n Alph) =>
    if b x then (0 : ℝ) else 1)).subset ?_
  rintro _ ⟨P, rfl⟩
  exact ⟨fun x => decide (P.val.eval x = mpjEval x), funext fun x => by
    unfold errInd; by_cases h : P.val.eval x = mpjEval x <;> simp [h]⟩
/-- **Yao's Minimax Principle (Easy Direction).** -/
theorem yao_minimax_easy {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]
    (hn : 0 < n) {sig : Fin (m + 1) → ℕ} {Class : OneWayNOFDet m n Alph sig → Prop}
    [Nonempty { P : OneWayNOFDet m n Alph sig // Class P }] {ε : ℝ}
    (R : RandNOF m n Alph sig Class) (hR : ∀ x, randInputErr R x ≤ ε) (D : FinDist (MPJInput m n Alph)) :
    ∃ P : OneWayNOFDet m n Alph sig, Class P ∧ detErr P D ≤ ε := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨⟨P, hC⟩, hP⟩ := (PNP.RandomizedQueryAndCommCore.finite_yao_minimax
    (fun (P : { P : OneWayNOFDet m n Alph sig // Class P }) x => errInd (P.val.eval x) (mpjEval x))
    range_err_finite ε).mp ⟨R, hR⟩ ⟨D.prob, D.nonneg, D.sum_one⟩
  exact ⟨P, hC, hP⟩
/-- **Yao's Minimax Principle (Hard Direction, used in `Lemma 13`).** -/
theorem yao_minimax_hard {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]
    (hn : 0 < n) {sig : Fin (m + 1) → ℕ} {Class : OneWayNOFDet m n Alph sig → Prop}
    [Nonempty { P : OneWayNOFDet m n Alph sig // Class P }] {ε : ℝ}
    (hD : ∀ D : FinDist (MPJInput m n Alph), ∃ P : OneWayNOFDet m n Alph sig, Class P ∧ detErr P D ≤ ε) :
    ∃ R : RandNOF m n Alph sig Class, ∀ x, randInputErr R x ≤ ε := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; refine (PNP.RandomizedQueryAndCommCore.finite_yao_minimax
    (fun (P : { P : OneWayNOFDet m n Alph sig // Class P }) x => errInd (P.val.eval x) (mpjEval x))
    range_err_finite ε).mpr fun μ => ?_
  obtain ⟨P, hC, hP⟩ := hD ⟨μ.prob, μ.nonneg, μ.sum_one⟩; exact ⟨⟨P, hC⟩, hP⟩

end NOFProtocols

/-! ## Section 3: Quasi-Private Coins, `Lemma 5`, `[Cha07-E5]` Refutation, and `Lemma 10` -/

section QuasiPrivateAndIcost
variable {m n : ℕ} {Alph : Type} [Fintype Alph]
variable {ℓ₀ : ℕ} {sigTail : Fin (m + 1) → ℕ} {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
/-- Quasi-private coin `(m + 3)`-player protocol for `MPJInput m n Alph` (`Cha07` `Definition 1`). -/
structure QuasiPrivNOF (m n : ℕ) (Alph : Type) (ℓ₀ : ℕ) (sigTail : Fin (m + 1) → ℕ)
    (R₁ R₂ : Type) [Fintype R₁] [Fintype R₂] where
  -- Private coin distribution of Player `0`.
  μ₁ : FinDist R₁
  -- Public coin distribution shared by Players `1..m+2`.
  μ₂ : FinDist R₂
  -- Player `0`'s first message function.
  msg0 : MPJInput m n Alph → R₁ → Fin (2 ^ ℓ₀)
  -- Continuation `(m + 2)`-player one-way protocol given public coin `r₂` and first message `m₀`.
  cont : R₂ → Fin (2 ^ ℓ₀) → OneWayNOFDet m n Alph sigTail
/-- Distributional error `err(Q, D)` of a quasi-private coin protocol `Q` under `D`. -/
noncomputable def QuasiPrivNOF.err [DecidableEq Alph] (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (D : FinDist (MPJInput m n Alph)) : ℝ :=
  expect (prodDist D (prodDist Q.μ₁ Q.μ₂)) fun t => errInd ((Q.cont t.2.2 (Q.msg0 t.1 t.2.1)).eval t.1) (mpjEval t.1)
/-- Printed `Cha07` `Definition 2` conditional information cost `I(X₂ : M | X₃..X_k)` (`Lemma 11(1)`). -/
noncomputable def condIcost [DecidableEq Alph] (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (D : FinDist (MPJInput m n Alph)) : ℝ :=
  condMutualInfo (prodDist D Q.μ₁) (fun p => p.1.1) (fun p => Q.msg0 p.1 p.2) (fun p => p.1.2)
/-- Repaired unconditional myopic information cost `I(X₂ : M)` (`[Cha07-E5]`, `Lemma 11(2, 3)` & `Lemma 13`). -/
noncomputable def myopicIcost (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂) (D : FinDist (MPJInput m n Alph)) : ℝ :=
  mutualInfo (prodDist D Q.μ₁) (fun p => p.1.1) (fun p => Q.msg0 p.1 p.2)
private theorem log2_card_fin_two_pow (ℓ : ℕ) : log2 (Fintype.card (Fin (2 ^ ℓ)) : ℝ) = (ℓ : ℝ) := by
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, log2_pow, log2_two, mul_one]
/-- **`Cha07` `Lemma 5` (Conditional Form):** `condIcost Q D ≤ ℓ₀`. -/
theorem cha07_lemma5_condIcost [DecidableEq Alph] (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (D : FinDist (MPJInput m n Alph)) : condIcost Q D ≤ (ℓ₀ : ℝ) :=
  le_trans (condMutualInfo_le_entropy_mid _ _ _ _)
    ((log2_card_fin_two_pow ℓ₀) ▸ entropy_le_log2_fintype_card (prodDist D Q.μ₁) (fun p => Q.msg0 p.1 p.2))
/-- **`Cha07` `Lemma 5` (Unconditional Myopic Form, `[Cha07-E5]`):** `myopicIcost Q D ≤ ℓ₀`. -/
theorem cha07_lemma5_myopicIcost (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂) (D : FinDist (MPJInput m n Alph)) :
    myopicIcost Q D ≤ (ℓ₀ : ℝ) :=
  le_trans (mutualInfo_le_entropy_right _ _ _)
    ((log2_card_fin_two_pow ℓ₀) ▸ entropy_le_log2_fintype_card (prodDist D Q.μ₁) (fun p => Q.msg0 p.1 p.2))
/-- **`[Cha07-E5]` Explicit Counterexample Refuting Printed Conditional `icost` on Correlated Inputs:** `X₂ = X₃ = M ~
Unif(Bool)` has `I(X₂ : M | X₃) = 0`, `I(X₂ : M) = 1`, error `0`, yet every constant `c : Bool` has error `1 / 2 > 0 +
√0`. -/
theorem cha07_e5_cond_icost_refutation :
    let μ : FinDist Bool := unifDist Bool
    condMutualInfo μ id id id = 0 ∧ mutualInfo μ id id = 1 ∧
    expect μ (fun ω => errInd ω ω) = 0 ∧ (∀ c : Bool, expect μ (fun ω => errInd ω c) = 1 / 2) := by
  dsimp only
  refine ⟨?_, ?_, by simp [expect, errInd], fun c => by cases c <;> simp [expect, unifDist_prob, errInd]⟩
  · unfold condMutualInfo
    have h1 := condEntropy_eq_zero_of_det (unifDist Bool) id id ⟨id, fun _ _ => rfl⟩
    have h2 := condEntropy_eq_zero_of_det (unifDist Bool) (fun ω : Bool => (id ω, id ω)) id ⟨Prod.fst, fun _ _ => rfl⟩
    linarith
  · unfold mutualInfo
    have h1 : entropy (unifDist Bool) id = 1 := by
      unfold unifDist; rw [entropy_id_uniform, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, log2_two]
    have h2 := condEntropy_eq_zero_of_det (unifDist Bool) id id ⟨id, fun _ _ => rfl⟩; linarith
private theorem sameExcept_embed_zero {m n : ℕ} {Alph : Type} (j : Fin n) (G G' : Fin n → Fin n)
    {x' y' : MPJInput m n Alph} (hxy : SameExcept 0 x' y') :
    SameExcept ⟨1, by omega⟩ (mpjEmbedLayer j G x') (mpjEmbedLayer j G' y') := by
  unfold SameExcept at hxy ⊢; simp only [Fin.val_zero, ↓reduceIte] at hxy
  simp only [one_ne_zero, ↓reduceIte, show 1 ≤ m + 1 by omega, mpjEmbedLayer]
  refine ⟨trivial, fun s hs => ?_, hxy.2⟩
  cases s using Fin.cases with | zero => exact absurd rfl hs | succ s' => simp [congrFun hxy.1 s']
private theorem sameExcept_embed_succ {m n : ℕ} {Alph : Type} (j : Fin n) (G : Fin n → Fin n)
    (q : Fin (m + 1)) (hq0 : q.val ≠ 0) {x' y' : MPJInput m n Alph} (hxy : SameExcept q.castSucc x' y') :
    x'.1 = y'.1 ∧ SameExcept q.succ.castSucc (mpjEmbedLayer j G x') (mpjEmbedLayer j G y') := by
  have hqm : q.val ≤ m := by omega
  unfold SameExcept at hxy ⊢; simp only [Fin.val_castSucc, hq0, ↓reduceIte, hqm] at hxy
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
    show q.val + 1 ≤ m + 1 by omega, mpjEmbedLayer]
  refine ⟨hxy.1, trivial, fun s hs => ?_, hxy.2.2⟩
  cases s using Fin.cases with
  | zero => simp [hxy.1] | succ s' => simpa using hxy.2.1 s' (by simp at hs ⊢; omega)
private theorem sameConservative_embed_of_except {m n : ℕ} {Alph : Type} (j : Fin n) (G G' : Fin n → Fin n)
    (q : Fin (m + 1)) (hq0 : q.val ≠ 0) {x' y' : MPJInput m n Alph} (hxy : SameExcept q.castSucc x' y') :
    SameConservativeView q.succ.castSucc (mpjEmbedLayer j G x') (mpjEmbedLayer j G' y') := by
  have hqm : q.val ≤ m := by omega
  unfold SameExcept at hxy; simp only [Fin.val_castSucc, hq0, ↓reduceIte, hqm] at hxy
  have hpr : ∀ (r : ℕ) (hr : r ≤ m), r < q.val → mpjPrefix r hr x'.1 x'.2.1 = mpjPrefix r hr y'.1 y'.2.1 := by
    intro r; induction r with
    | zero => intro _ _; simp [mpjPrefix, hxy.1]
    | succ r ih => intro hr hlt; rw [mpjPrefix_succ r hr, mpjPrefix_succ r hr, ih (by omega) (by omega),
                     hxy.2.1 ⟨r, hr⟩ (by simp; omega)]
  unfold SameConservativeView
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, show q.val + 1 ≤ m + 1 by omega, ↓reduceDIte]
  refine ⟨?_, fun s hs => ?_, hxy.2.2⟩
  · rw [mpjPrefix_congr (by omega : q.val + 1 - 1 = q.val - 1 + 1) _ (by omega),
      mpjPrefix_congr (by omega : q.val + 1 - 1 = q.val - 1 + 1) _ (by omega),
      mpjPrefix_embedLayer, mpjPrefix_embedLayer]; exact hpr (q.val - 1) (by omega) (by omega)
  · cases s using Fin.cases with
    | zero => simp at hs | succ s' => simpa [mpjEmbedLayer] using hxy.2.1 s' (by simp at hs ⊢; omega)
/-- Restriction of a deterministic `(km', kc)`-split `(m + 3)`-player protocol `P` (covering both conservative `km' =
0` and split/myopic `km' = km + 1`) to a `(m + 2)`-player protocol. -/
def restrictSplitCont {m n : ℕ} {Alph : Type} {sig : Fin (m + 2) → ℕ}
    (P : OneWayNOFDet (m + 1) n Alph sig) {km' kc : ℕ} (hsplit : IsSplit km' kc P)
    (j : Fin n) (G₀ : Fin n → Fin n) (G_of : Fin n → Fin n → Fin n) (m₀ : Fin (2 ^ sig 0)) :
    OneWayNOFDet m n Alph (fun q => sig q.succ) :=
  let liftTr : ∀ (r : ℕ), PrefixTrans (fun q : Fin (m + 1) => sig q.succ) r → PrefixTrans sig (r + 1) :=
    fun r tr q hq => Fin.cases (motive := fun q => q.val < r + 1 → Fin (2 ^ sig q))
      (fun _ => m₀) (fun q' hq' => tr q' (Nat.lt_of_succ_lt_succ hq')) q hq
  let liftFull : FullTrans (fun q : Fin (m + 1) => sig q.succ) → FullTrans sig :=
    fun tr q => Fin.cases (motive := fun q => Fin (2 ^ sig q)) m₀ tr q
  { msg := fun q x' tr =>
      let G := if q.val = 0 then G₀ else if q.val + 1 < km' then G_of x'.1 else G₀
      P.msg q.succ (mpjEmbedLayer j G x') (liftTr q.val tr)
    out := fun x' tr => P.out (mpjEmbedLayer j (if m + 2 < km' then G_of x'.1 else G₀) x') (liftFull tr)
    msg_nof := fun q x' y' tr hxy => by
      dsimp only; split_ifs with hq0 hqkm
      · have hq : q = 0 := Fin.ext hq0; subst hq
        exact P.msg_nof (Fin.succ 0) _ _ _ (sameExcept_embed_zero j G₀ G₀ hxy)
      · have ⟨hx1, hse⟩ := sameExcept_embed_succ j (G_of x'.1) q hq0 hxy
        rw [← hx1]; exact P.msg_nof q.succ _ _ _ hse
      · exact hsplit.2.2.1 q.succ _ _ _ (by simp; omega) (sameConservative_embed_of_except j G₀ G₀ q hq0 hxy)
    out_nof := fun x' y' tr hxy => by
      unfold SameExcept at hxy
      simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, show ¬(m + 1 ≤ m) by omega] at hxy
      split_ifs with hlt
      · rw [hxy.1]; exact P.out_nof _ _ _ (by unfold SameExcept; simp [mpjEmbedLayer, hxy.1, hxy.2])
      · exact hsplit.2.2.2.2 (by omega) _ _ _
          (by unfold SameConservativeView; simp [mpjEmbedLayer, mpjFollow, hxy.1, hxy.2]) }
/-- `restrictSplitCont` preserves `(km' - 1, min kc (m + 2))`-split structure. -/
theorem restrictSplitCont_isSplit {m n : ℕ} {Alph : Type} {sig : Fin (m + 2) → ℕ}
    (P : OneWayNOFDet (m + 1) n Alph sig) {km' kc : ℕ} (hsplit : IsSplit km' kc P)
    (j : Fin n) (G₀ : Fin n → Fin n) (G_of : Fin n → Fin n → Fin n) (m₀ : Fin (2 ^ sig 0)) :
    IsSplit (km' - 1) (min kc (m + 2)) (restrictSplitCont P hsplit j G₀ G_of m₀) := by
  refine ⟨by have := hsplit.1; omega, fun q x' y' tr hqkm hmyo => ?_,
    fun q x' y' tr hqkm hcons => ?_, fun hlt x' y' tr hmyo => ?_, fun hle x' y' tr hcons => ?_⟩
  · dsimp only [restrictSplitCont]; by_cases hq0 : q.val = 0
    · simp only [hq0, ↓reduceIte]; refine hsplit.2.1 q.succ _ _ _ (by simp; omega) ?_; unfold SameMyopicView at hmyo ⊢
      simp only [Fin.val_castSucc, Fin.val_succ, hq0, Nat.succ_ne_zero, ↓reduceIte,
        show 0 + 1 ≤ m + 1 by omega, mpjEmbedLayer] at hmyo ⊢
      refine ⟨trivial, fun s hs => by simp at hs, ?_⟩
      by_cases hm : 0 < m <;> simp only [hm, ↓reduceDIte] at hmyo
      · simp only [show 0 + 1 < m + 1 by omega, ↓reduceDIte]; simpa [Fin.cons] using hmyo
      · simp only [show ¬(0 + 1 < m + 1) by omega, ↓reduceDIte]; exact hmyo
    · have hqm : q.val ≤ m := by omega
      simp only [hq0, ↓reduceIte, show q.val + 1 < km' by omega]
      unfold SameMyopicView at hmyo; simp only [Fin.val_castSucc, hq0, ↓reduceIte, hqm] at hmyo
      rw [hmyo.1]; refine hsplit.2.1 q.succ _ _ _ (by simp; omega) ?_
      unfold SameMyopicView; simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        show q.val + 1 ≤ m + 1 by omega, mpjEmbedLayer]
      refine ⟨trivial, fun s hs => by cases s using Fin.cases with
        | zero => simp [hmyo.1] | succ s' => simpa using hmyo.2.1 s' (by simp at hs ⊢; omega), ?_⟩
      by_cases hlt' : q.val < m <;> simp only [hlt', ↓reduceDIte] at hmyo
      · simp only [show q.val + 1 < m + 1 by omega, ↓reduceDIte]; simpa [Fin.cons] using hmyo.2.2
      · simp only [show ¬(q.val + 1 < m + 1) by omega, ↓reduceDIte]; exact hmyo.2.2
  · dsimp only [restrictSplitCont]; by_cases hq0 : q.val = 0
    · simp only [hq0, ↓reduceIte]; refine hsplit.2.2.1 q.succ _ _ _ (by simp; omega) ?_
      unfold SameConservativeView at hcons ⊢; simp only [Fin.val_castSucc, hq0, ↓reduceIte] at hcons
      simp only [Fin.val_castSucc, Fin.val_succ, hq0, Nat.succ_ne_zero, ↓reduceIte,
        show 0 + 1 ≤ m + 1 by omega, ↓reduceDIte, mpjEmbedLayer]
      exact ⟨rfl, fun s hs => by cases s using Fin.cases with
        | zero => simp at hs | succ s' => simpa using congrFun hcons.1 s', hcons.2⟩
    · have hqm : q.val ≤ m := by omega
      simp only [hq0, ↓reduceIte, show ¬(q.val + 1 < km') by omega]
      unfold SameConservativeView at hcons; simp only [Fin.val_castSucc, hq0, ↓reduceIte, hqm, ↓reduceDIte] at hcons
      refine hsplit.2.2.1 q.succ _ _ _ (by simp; omega) ?_
      unfold SameConservativeView; simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        show q.val + 1 ≤ m + 1 by omega, ↓reduceDIte]
      refine ⟨?_, fun s hs => by cases s using Fin.cases with
        | zero => simp at hs | succ s' => simpa [mpjEmbedLayer] using hcons.2.1 s' (by simp at hs ⊢; omega), hcons.2.2⟩
      rw [mpjPrefix_congr (by omega : q.val + 1 - 1 = q.val - 1 + 1) _ (by omega),
        mpjPrefix_congr (by omega : q.val + 1 - 1 = q.val - 1 + 1) _ (by omega),
        mpjPrefix_embedLayer, mpjPrefix_embedLayer]; exact hcons.1
  · dsimp only [restrictSplitCont]; simp only [show m + 2 < km' by omega, ↓reduceIte]; unfold SameMyopicView at hmyo
    simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, show ¬(m + 1 ≤ m) by omega] at hmyo
    rw [hmyo.1]; exact hsplit.2.2.2.1 (by omega) _ _ _ (by unfold SameMyopicView; simp [mpjEmbedLayer, hmyo.1, hmyo.2])
  · dsimp only [restrictSplitCont]; simp only [show ¬(m + 2 < km') by omega, ↓reduceIte]
    unfold SameConservativeView at hcons
    simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, show ¬(m + 1 ≤ m) by omega, ↓reduceDIte] at hcons
    exact hsplit.2.2.2.2 (by omega) _ _ _ (by unfold SameConservativeView; simp [mpjEmbedLayer, mpjFollow, hcons])
/-- Exact evaluation identity for `restrictSplitCont`: agrees with `P.evalWithMsg0 m₀`. -/
theorem restrictSplitCont_eval {m n : ℕ} {Alph : Type} {sig : Fin (m + 2) → ℕ}
    (P : OneWayNOFDet (m + 1) n Alph sig) {km' kc : ℕ} (hsplit : IsSplit km' kc P)
    (j : Fin n) (G₀ : Fin n → Fin n) (G_of : Fin n → Fin n → Fin n) (m₀ : Fin (2 ^ sig 0)) (x' : MPJInput m n Alph) :
    (restrictSplitCont P hsplit j G₀ G_of m₀).eval x' = P.evalWithMsg0 m₀ (mpjEmbedLayer j (G_of x'.1) x') := by
  let Q := restrictSplitCont P hsplit j G₀ G_of m₀
  have htr : ∀ (r : ℕ) (hr : r ≤ m + 1) (q : Fin (m + 2)) (hq : q.val < r + 1),
      P.traceFrom m₀ (r + 1) (by omega) (by omega) (mpjEmbedLayer j (G_of x'.1) x') q hq =
        Fin.cases (motive := fun q => q.val < r + 1 → Fin (2 ^ sig q))
          (fun _ => m₀) (fun q' hq' => Q.trace r hr x' q' (Nat.lt_of_succ_lt_succ hq')) q hq := by
    intro r; induction r with
    | zero => intro _ q hq; cases q using Fin.cases with
      | zero => exact Fin.ext (by simp only [OneWayNOFDet.traceFrom, castFinPow_val]; rfl) | succ q' => simp at hq
    | succ k ih =>
        intro hr q hq
        have hlift : P.traceFrom m₀ (k + 1) (by omega) (by omega) (mpjEmbedLayer j (G_of x'.1) x') =
            fun q hq => Fin.cases (motive := fun q => q.val < k + 1 → Fin (2 ^ sig q))
              (fun _ => m₀) (fun q' hq' => Q.trace k (by omega) x' q' (Nat.lt_of_succ_lt_succ hq')) q hq :=
          funext fun q => funext fun hq => ih (by omega) q hq
        cases q using Fin.cases with
        | zero =>
            conv_lhs => unfold OneWayNOFDet.traceFrom
            simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; exact ih (by omega) 0 (Nat.zero_lt_succ k)
        | succ q' =>
            by_cases hlt : q'.val < k
            · conv_lhs => unfold OneWayNOFDet.traceFrom
              simp only [Fin.val_succ, Nat.succ_lt_succ_iff, hlt, ↓reduceDIte, Fin.cases_succ]
              rw [ih (by omega) q'.succ (Nat.succ_lt_succ hlt), Fin.cases_succ]
              conv_rhs => unfold OneWayNOFDet.trace; simp [hlt]
            · have hq'k : q' = ⟨k, hr⟩ := Fin.ext (by simp only [Fin.val_succ] at hq; dsimp only; omega)
              subst hq'k; conv_lhs => unfold OneWayNOFDet.traceFrom
              simp only [Fin.val_succ, lt_self_iff_false, ↓reduceDIte, hlift, Fin.cases_succ]
              conv_rhs => unfold OneWayNOFDet.trace; simp only [lt_self_iff_false, ↓reduceDIte]
              apply Fin.ext; simp only [castFinPow_val]; dsimp only [Q, restrictSplitCont]
              by_cases hk0 : k = 0
              · subst hk0; simp only [↓reduceIte]; exact congrArg Fin.val (P.msg_nof (Fin.succ 0) _ _ _
                  (sameExcept_embed_zero j (G_of x'.1) G₀ (by unfold SameExcept; simp)))
              · by_cases hkkm : k + 1 < km'
                · simp [hk0, hkkm]
                · simp only [hk0, hkkm, ↓reduceIte]
                  exact congrArg Fin.val (hsplit.2.2.1 (Fin.succ ⟨k, hr⟩) _ _ _ (by simp; omega)
                    (sameConservative_embed_of_except j (G_of x'.1) G₀ ⟨k, hr⟩ hk0 (by unfold SameExcept; simp)))
  unfold OneWayNOFDet.eval OneWayNOFDet.evalWithMsg0 OneWayNOFDet.fullTrace
  have hfull : (fun q => P.traceFrom m₀ (m + 2) (by omega) le_rfl (mpjEmbedLayer j (G_of x'.1) x') q q.isLt) =
      fun q => Fin.cases (motive := fun q => Fin (2 ^ sig q)) m₀ (fun q' => Q.trace (m + 1) le_rfl x' q' q'.isLt) q :=
    funext fun q => Fin.cases (htr (m + 1) le_rfl 0 (Nat.zero_lt_succ _))
      (fun q' => htr (m + 1) le_rfl q'.succ (Nat.succ_lt_succ q'.isLt)) q
  rw [hfull]; dsimp only [Q, restrictSplitCont]; split_ifs with hlt
  · rfl
  · exact (hsplit.2.2.2.2 (by omega) _ _ _ (by unfold SameConservativeView; simp [mpjEmbedLayer, mpjFollow])).symm
private theorem finDist_nonempty {α : Type*} [Fintype α] (μ : FinDist α) : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h; have := μ.sum_one; simp [Finset.univ_eq_empty] at this
private theorem condOn_expect_law {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : FinDist α) (M : α → β) (a₀ : α) (L : β → α → ℝ) : (∑ m₀ : β, (ν.map M).prob m₀ *
      expect (if h : 0 < (ν.map M).prob m₀ then ν.condOn M m₀ h else diracDist a₀) (L m₀)) =
    ∑ G : α, ν.prob G * L (M G) G := by
  have hstep : ∀ m₀ : β, (ν.map M).prob m₀ *
      expect (if h : 0 < (ν.map M).prob m₀ then ν.condOn M m₀ h else diracDist a₀) (L m₀) =
      ∑ G : α, if M G = m₀ then ν.prob G * L m₀ G else 0 := fun m₀ => by
    by_cases hm : 0 < (ν.map M).prob m₀
    · simp only [hm, ↓reduceDIte]; unfold expect FinDist.condOn; dsimp only
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ => ?_
      by_cases hG : M G = m₀
      · simp only [hG, ↓reduceIte]; field_simp [hm.ne']
      · simp [hG]
    · have hm0 : (ν.map M).prob m₀ = 0 := le_antisymm (not_lt.mp hm) ((ν.map M).nonneg m₀)
      simp only [hm, ↓reduceDIte]; rw [hm0, zero_mul]; symm; refine Finset.sum_eq_zero fun G _ => ?_
      by_cases hG : M G = m₀
      · have hG0 : ν.prob G = 0 := le_antisymm (hm0 ▸ by
          unfold FinDist.map; dsimp only; have : (if M G = m₀ then ν.prob G else 0) = ν.prob G := by simp [hG]
          rw [← this]; exact Finset.single_le_sum (f := fun G' => if M G' = m₀ then ν.prob G' else 0)
            (fun G' _ => by split_ifs <;> [exact ν.nonneg G'; exact le_rfl]) (Finset.mem_univ G)) (ν.nonneg G)
        simp [hG, hG0]
      · simp [hG]
  simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun G _ => ?_
  have hpt : ∀ m₀, (if M G = m₀ then ν.prob G * L m₀ G else 0) =
      if m₀ = M G then ν.prob G * L (M G) G else 0 := fun m₀ => by
    by_cases h : m₀ = M G <;> [(subst h; simp); simp [h, Ne.symm h]]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
/-- **`Cha07` `Lemma 10` (Generalized Quasi-Privatisation for Myopic & `(km + 1, kc)`-Split Protocols):** Converts the
public-coin simulation of `P` on `mpjEmbedLayer j G x'` into an error-equivalent quasi-private coin protocol whose
continuations are `(km, kc)`-split. -/
theorem cha07_lemma10_quasi_privatise [DecidableEq Alph] [Nonempty Alph] (hn : 0 < n) {sig : Fin (m + 2) → ℕ}
    (P : OneWayNOFDet (m + 1) n Alph sig) {km kc : ℕ} (hsplit : IsSplit (km + 1) kc P)
    (j : Fin n) (νG : FinDist (Fin n → Fin n)) :
    let fs₀ : Fin m → Fin n → Fin n := fun _ _ => ⟨0, hn⟩; let g₀ : Fin n → Alph := fun _ => Classical.arbitrary Alph
    let msg0_a : Fin n → (Fin n → Fin n) → Fin (2 ^ sig 0) := fun a G => P.msg0 (mpjEmbedLayer j G (a, fs₀, g₀))
    ∃ (R₂ : Type) (_ : Fintype R₂) (Q : QuasiPrivNOF m n Alph (sig 0) (fun q => sig q.succ) (Fin n → Fin n) R₂),
      Q.μ₁ = νG ∧ (∀ x' G, Q.msg0 x' G = msg0_a x'.1 G) ∧ (∀ r₂ m₀, IsSplit km kc (Q.cont r₂ m₀)) ∧
      (∀ D : FinDist (MPJInput m n Alph), Q.err D =
        expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1)) := by
  classical
  let G₀ : Fin n → Fin n := fun _ => ⟨0, hn⟩; let msg0_a : Fin n → (Fin n → Fin n) → Fin (2 ^ sig 0) :=
    fun a G => P.msg0 (mpjEmbedLayer j G (a, (fun _ _ => ⟨0, hn⟩), (fun _ => Classical.arbitrary Alph)))
  have hmsg0_eq : ∀ x' G, P.msg0 (mpjEmbedLayer j G x') = msg0_a x'.1 G := fun x' G =>
    hsplit.2.1 0 _ _ _ (Nat.zero_lt_succ km) (by unfold SameMyopicView; simp [mpjEmbedLayer])
  let R₂ : Type := Fin n × Fin (2 ^ sig 0) → (Fin n → Fin n)
  let condG : Fin n × Fin (2 ^ sig 0) → FinDist (Fin n → Fin n) := fun am =>
    if h : 0 < (νG.map (msg0_a am.1)).prob am.2 then νG.condOn (msg0_a am.1) am.2 h else diracDist G₀
  let μ₂ : FinDist R₂ := piDist condG; let Q : QuasiPrivNOF m n Alph (sig 0) (fun q => sig q.succ) (Fin n → Fin n) R₂ :=
    { μ₁ := νG, μ₂ := μ₂, msg0 := fun x' G => msg0_a x'.1 G
      cont := fun r₂ m₀ => restrictSplitCont P hsplit j G₀ (fun a => r₂ (a, m₀)) m₀ }
  have hkc_le : min kc (m + 2) = kc := Nat.min_eq_left (by have := hsplit.1; omega)
  refine ⟨R₂, inferInstance, Q, rfl, fun _ _ => rfl, fun r₂ m₀ => ?_, fun D => ?_⟩
  · simpa [Nat.add_sub_cancel, hkc_le] using restrictSplitCont_isSplit P hsplit j G₀ (fun a => r₂ (a, m₀)) m₀
  unfold QuasiPrivNOF.err expect prodDist; dsimp only [Q]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  let loss : Fin (2 ^ sig 0) → (Fin n → Fin n) → ℝ := fun m₀ G =>
    errInd (P.evalWithMsg0 m₀ (mpjEmbedLayer j G x')) (mpjEval x')
  have hL : (∑ G₁ : Fin n → Fin n, ∑ r₂ : R₂, D.prob x' * (νG.prob G₁ * μ₂.prob r₂) *
        errInd ((restrictSplitCont P hsplit j G₀ (fun a => r₂ (a, msg0_a x'.1 G₁)) (msg0_a x'.1 G₁)).eval x')
          (mpjEval x')) =
      D.prob x' * expect νG (fun G₁ => expect (condG (x'.1, msg0_a x'.1 G₁)) (loss (msg0_a x'.1 G₁))) := by
    unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G₁ _ => ?_
    have h1 : (∑ r₂ : R₂, D.prob x' * (νG.prob G₁ * μ₂.prob r₂) *
          errInd ((restrictSplitCont P hsplit j G₀ (fun a => r₂ (a, msg0_a x'.1 G₁)) (msg0_a x'.1 G₁)).eval x')
            (mpjEval x')) =
        D.prob x' * (νG.prob G₁ * expect μ₂ (fun r₂ => loss (msg0_a x'.1 G₁) (r₂ (x'.1, msg0_a x'.1 G₁)))) := by
      unfold expect; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₂ _ => by rw [restrictSplitCont_eval]; dsimp only [loss]; ring
    rw [h1, ← expect_map μ₂ (fun r₂ : R₂ => r₂ (x'.1, msg0_a x'.1 G₁)) (loss (msg0_a x'.1 G₁)),
      map_eval_piDist condG (x'.1, msg0_a x'.1 G₁)]; rfl
  rw [hL, ← expect_map νG (msg0_a x'.1) (fun m₀ => expect (condG (x'.1, m₀)) (loss m₀))]
  change D.prob x' * ∑ m₀ : Fin (2 ^ sig 0), (νG.map (msg0_a x'.1)).prob m₀ *
    expect (if h : 0 < (νG.map (msg0_a x'.1)).prob m₀ then νG.condOn (msg0_a x'.1) m₀ h else diracDist G₀) (loss m₀) = _
  rw [condOn_expect_law νG (msg0_a x'.1) G₀ loss, Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by dsimp only [loss]; rw [← hmsg0_eq x' G, P.evalWithMsg0_msg0]; ring

end QuasiPrivateAndIcost

/-! ## Section 4: Message Elimination & Compression for Protocols (`Lemma 11(1, 2, 3)`) -/

section Lemma11

private noncomputable def packPairEquiv (a b : ℕ) : Fin (2 ^ a) × Fin (2 ^ b) ≃ Fin (2 ^ (a + b)) :=
  Fintype.equivOfCardEq (by simp [pow_add])
private noncomputable def packVecEquiv (K ℓ : ℕ) : (Fin K → Fin (2 ^ ℓ)) ≃ Fin (2 ^ (K * ℓ)) :=
  Fintype.equivOfCardEq (by simp [← pow_mul, mul_comm])
private theorem errInd_bounds {Alph : Type} [DecidableEq Alph] (a b : Alph) :
    0 ≤ errInd a b ∧ errInd a b ≤ 1 := by unfold errInd; split_ifs <;> norm_num
private noncomputable def reencodeMsg0 {m n : ℕ} {Alph : Type} {ℓ₀ L : ℕ} {sigTail : Fin (m + 1) → ℕ}
    (cont : Fin (2 ^ ℓ₀) → OneWayNOFDet m n Alph sigTail) (enc0 : MPJInput m n Alph → Fin (2 ^ L))
    (dec0 : MPJInput m n Alph → Fin (2 ^ L) → Fin (2 ^ ℓ₀) × Fin (2 ^ sigTail 0))
    (henc : ∀ x y, SameExcept 0 x y → enc0 x = enc0 y)
    (hdec_msg : ∀ (p : Fin (m + 1)), p.val ≠ 0 → ∀ x y v, SameExcept p.castSucc x y → dec0 x v = dec0 y v)
    (hdec_out : ∀ x y v, SameExcept (Fin.last (m + 1)) x y → dec0 x v = dec0 y v) :
    OneWayNOFDet m n Alph (cons0Sig L sigTail) :=
  let unTr : MPJInput m n Alph → ∀ (r : ℕ), 1 ≤ r → PrefixTrans (cons0Sig L sigTail) r →
      Fin (2 ^ ℓ₀) × PrefixTrans sigTail r := fun x r hr tr =>
    let p0 := dec0 x (castFinPow (cons0Sig_zero L sigTail) (tr 0 (by simp only [Fin.val_zero]; omega)))
    (p0.1, fun q hq => if hq0 : q.val = 0 then castFinPow (congrArg sigTail (Fin.ext hq0 : q = 0).symm) p0.2
      else castFinPow (cons0Sig_of_ne_zero L sigTail hq0) (tr q hq))
  let unFull : MPJInput m n Alph → FullTrans (cons0Sig L sigTail) → Fin (2 ^ ℓ₀) × FullTrans sigTail := fun x tr =>
    let p0 := dec0 x (castFinPow (cons0Sig_zero L sigTail) (tr 0))
    (p0.1, fun q => if hq0 : q.val = 0 then castFinPow (congrArg sigTail (Fin.ext hq0 : q = 0).symm) p0.2
      else castFinPow (cons0Sig_of_ne_zero L sigTail hq0) (tr q))
  { msg := fun p x tr =>
      if hp0 : p.val = 0 then castFinPow (cons0Sig_of_zero L sigTail hp0).symm (enc0 x)
      else let u := unTr x p.val (by omega) tr
        castFinPow (cons0Sig_of_ne_zero L sigTail hp0).symm ((cont u.1).msg p x u.2)
    out := fun x tr => let u := unFull x tr; (cont u.1).out x u.2
    msg_nof := fun p x y tr hxy => by
      dsimp only; split_ifs with hp0
      · have hp : p = 0 := Fin.ext hp0; subst hp; exact congrArg _ (henc x y hxy)
      · rw [show unTr x p.val (by omega) tr = unTr y p.val (by omega) tr by
          dsimp only [unTr]; rw [hdec_msg p hp0 x y _ hxy]]; exact congrArg _ ((cont _).msg_nof p x y _ hxy)
    out_nof := fun x y tr hxy => by
      dsimp only; rw [show unFull x tr = unFull y tr by dsimp only [unFull]; rw [hdec_out x y _ hxy]]
      exact (cont _).out_nof x y _ hxy }
private theorem reencodeMsg0_eval {m n : ℕ} {Alph : Type} {ℓ₀ L : ℕ} {sigTail : Fin (m + 1) → ℕ}
    (cont : Fin (2 ^ ℓ₀) → OneWayNOFDet m n Alph sigTail) (sel : MPJInput m n Alph → Fin (2 ^ ℓ₀))
    (enc0 : MPJInput m n Alph → Fin (2 ^ L))
    (dec0 : MPJInput m n Alph → Fin (2 ^ L) → Fin (2 ^ ℓ₀) × Fin (2 ^ sigTail 0))
    (henc : ∀ x y, SameExcept 0 x y → enc0 x = enc0 y)
    (hdec_msg : ∀ (p : Fin (m + 1)), p.val ≠ 0 → ∀ x y v, SameExcept p.castSucc x y → dec0 x v = dec0 y v)
    (hdec_out : ∀ x y v, SameExcept (Fin.last (m + 1)) x y → dec0 x v = dec0 y v)
    (hinv : ∀ x, dec0 x (enc0 x) = (sel x, (cont (sel x)).msg0 x)) (x : MPJInput m n Alph) :
    (reencodeMsg0 cont enc0 dec0 henc hdec_msg hdec_out).eval x = (cont (sel x)).eval x := by
  let P' := reencodeMsg0 cont enc0 dec0 henc hdec_msg hdec_out
  have hmsgPn : ∀ (p : Fin (m + 1)) (hp0 : p.val ≠ 0) tr, (P'.msg p x tr).val =
      let p0 := dec0 x (castFinPow (cons0Sig_zero L sigTail) (tr 0 (by simp only [Fin.val_zero]; omega)))
      ((cont p0.1).msg p x fun q hq =>
        if hq0 : q.val = 0 then castFinPow (congrArg sigTail (Fin.ext hq0 : q = 0).symm) p0.2
        else castFinPow (cons0Sig_of_ne_zero L sigTail hq0) (tr q hq)).val := fun p hp0 tr => by
    dsimp only [P', reencodeMsg0]; simp only [hp0, ↓reduceDIte, castFinPow_val]
  have houtP : ∀ tr, P'.out x tr =
      let p0 := dec0 x (castFinPow (cons0Sig_zero L sigTail) (tr 0))
      (cont p0.1).out x fun q =>
        if hq0 : q.val = 0 then castFinPow (congrArg sigTail (Fin.ext hq0 : q = 0).symm) p0.2
        else castFinPow (cons0Sig_of_ne_zero L sigTail hq0) (tr q) := fun _ => rfl
  have htr0 : castFinPow (cons0Sig_zero L sigTail) (P'.trace 1 (by omega) x 0 (by simp)) = enc0 x := Fin.ext (by
    simp only [OneWayNOFDet.trace, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, castFinPow_val]
    dsimp only [P', reencodeMsg0]; simp only [↓reduceDIte, castFinPow_val])
  have htr : ∀ (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ m + 1),
      (∀ h0, castFinPow (cons0Sig_zero L sigTail) (P'.trace r hr x 0 h0) = enc0 x) ∧
      (∀ (q : Fin (m + 1)) (hq : q.val < r),
        (if hq0 : q.val = 0 then castFinPow (congrArg sigTail (Fin.ext hq0 : q = 0).symm) ((cont (sel x)).msg0 x)
         else castFinPow (cons0Sig_of_ne_zero L sigTail hq0) (P'.trace r hr x q hq)) =
          (cont (sel x)).trace r hr x q hq) := by
    intro r; induction r with
    | zero => intro h1; omega
    | succ k ih => cases k with
      | zero =>
          refine fun _ _ => ⟨fun _ => htr0, fun q hq => ?_⟩
          have hq0 : q = 0 := Fin.ext (by simp only [Fin.val_zero]; omega); subst hq0; apply Fin.ext
          simp only [OneWayNOFDet.trace, OneWayNOFDet.msg0, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, castFinPow_val]
          exact congrArg (fun t => ((cont (sel x)).msg 0 x t).val) (by funext _ h; exact absurd h (Nat.not_lt_zero _))
      | succ k =>
          intro _ hr; have ⟨ih0, ihq⟩ := ih (by omega) (by omega)
          have h0eq : P'.trace (k + 2) hr x 0 (by simp only [Fin.val_zero]; omega) =
              P'.trace (k + 1) (by omega) x 0 (by simp only [Fin.val_zero]; omega) := by
            conv_lhs => unfold OneWayNOFDet.trace; simp
          refine ⟨fun _ => by rw [h0eq]; exact ih0 (by simp only [Fin.val_zero]; omega), fun q hq => ?_⟩
          by_cases hlt : q.val < k + 1
          · have hqeq : P'.trace (k + 2) hr x q hq = P'.trace (k + 1) (by omega) x q hlt := by
              conv_lhs => unfold OneWayNOFDet.trace; simp [hlt]
            conv_rhs => unfold OneWayNOFDet.trace; simp only [hlt, ↓reduceDIte]
            simpa only [hqeq] using ihq q hlt
          · have hqk : q = ⟨k + 1, hr⟩ := Fin.ext (by dsimp only; omega); subst hqk
            simp only [Nat.succ_ne_zero, ↓reduceDIte]
            conv_lhs => unfold OneWayNOFDet.trace; simp only [lt_self_iff_false, ↓reduceDIte]
            conv_rhs => unfold OneWayNOFDet.trace; simp only [lt_self_iff_false, ↓reduceDIte]
            apply Fin.ext; simp only [castFinPow_val]
            rw [hmsgPn ⟨k + 1, hr⟩ (Nat.succ_ne_zero k), ih0 (by simp only [Fin.val_zero]; omega), hinv x]
            dsimp only; rw [show (fun (q : Fin (m + 1)) (hq : q.val < k + 1) =>
                if hq0 : q.val = 0 then castFinPow (congrArg sigTail (Fin.ext hq0 : q = 0).symm) ((cont (sel x)).msg0 x)
                else castFinPow (cons0Sig_of_ne_zero L sigTail hq0) (P'.trace (k + 1) (by omega) x q hq)) =
                (cont (sel x)).trace (k + 1) (by omega) x from funext fun q => funext fun hq => ihq q hq]
  have ⟨hf0, hfq⟩ := htr (m + 1) (by omega) le_rfl
  unfold OneWayNOFDet.eval OneWayNOFDet.fullTrace; rw [houtP, hf0 (by simp only [Fin.val_zero]; omega), hinv x]
  dsimp only; congr 1; funext q; exact hfq q q.isLt
section Lemma11Core
variable {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph]
variable {ℓ₀ : ℕ} {sigTail : Fin (m + 1) → ℕ} {R₁ R₂ : Type} [Fintype R₁] [Fintype R₂]
private noncomputable def myopicCondLoss (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (D : FinDist (MPJInput m n Alph)) (am : Fin n × Fin (2 ^ ℓ₀)) : ℝ :=
  if ha : 0 < (D.map Prod.fst).prob am.1 then
    expect (prodDist (D.condOn Prod.fst am.1 ha) Q.μ₂) fun t => errInd ((Q.cont t.2 am.2).eval t.1) (mpjEval t.1)
  else 0
private theorem myopicCondLoss_bounds (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂) (D : FinDist (MPJInput m n Alph))
    (am : Fin n × Fin (2 ^ ℓ₀)) : 0 ≤ myopicCondLoss Q D am ∧ myopicCondLoss Q D am ≤ 1 := by
  unfold myopicCondLoss; split_ifs with ha
  · exact ⟨Finset.sum_nonneg fun t _ => mul_nonneg ((prodDist _ _).nonneg t) (errInd_bounds _ _).1,
      (expect_const (prodDist (D.condOn Prod.fst am.1 ha) Q.μ₂) 1) ▸ expect_mono _ fun t => (errInd_bounds _ _).2⟩
  · exact ⟨le_rfl, by norm_num⟩
private theorem myopicCondLoss_avg_g (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂) (D : FinDist (MPJInput m n Alph))
    (g : Fin n → Fin (2 ^ ℓ₀)) :
    expect (prodDist D Q.μ₁) (fun p => myopicCondLoss Q D (p.1.1, g p.1.1)) =
      expect Q.μ₂ (fun r₂ => expect D (fun x => errInd ((Q.cont r₂ (g x.1)).eval x) (mpjEval x))) := by
  let x₀ : MPJInput m n Alph := Classical.choice (finDist_nonempty D)
  let L : Fin n → MPJInput m n Alph → ℝ := fun a x =>
    expect Q.μ₂ fun r₂ => errInd ((Q.cont r₂ (g a)).eval x) (mpjEval x)
  have hm : (prodDist D Q.μ₁).map (fun p => p.1.1) = D.map Prod.fst := by
    change (prodDist D Q.μ₁).map (Prod.fst ∘ Prod.fst) = _; rw [← map_comp_dist, map_fst_prodDist]
  rw [← expect_map (prodDist D Q.μ₁) (fun p => p.1.1) (fun a => myopicCondLoss Q D (a, g a)), hm]; unfold expect
  have hterm : ∀ a : Fin n, (D.map Prod.fst).prob a * myopicCondLoss Q D (a, g a) =
      (D.map Prod.fst).prob a *
        expect (if ha : 0 < (D.map Prod.fst).prob a then D.condOn Prod.fst a ha else diracDist x₀) (L a) := fun a => by
    unfold myopicCondLoss; by_cases ha : 0 < (D.map Prod.fst).prob a
    · simp only [ha, ↓reduceDIte]; congr 1; unfold expect prodDist L; dsimp only; conv_lhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_; unfold expect; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₂ _ => by ring
    · have ha0 : (D.map Prod.fst).prob a = 0 := le_antisymm (not_lt.mp ha) ((D.map _).nonneg a)
      simp only [ha, ↓reduceDIte]; rw [ha0, zero_mul, zero_mul]
  simp_rw [hterm]; rw [condOn_expect_law D Prod.fst x₀ L]
  unfold L expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun x _ => by ring
private theorem myopicCondLoss_orig (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (msg0_a : Fin n → R₁ → Fin (2 ^ ℓ₀)) (hmsg0 : ∀ x r₁, Q.msg0 x r₁ = msg0_a x.1 r₁)
    (D : FinDist (MPJInput m n Alph)) :
    expect (prodDist D Q.μ₁) (fun p => myopicCondLoss Q D (p.1.1, Q.msg0 p.1 p.2)) = Q.err D := by
  have h1 : expect (prodDist D Q.μ₁) (fun p => myopicCondLoss Q D (p.1.1, Q.msg0 p.1 p.2)) =
      expect Q.μ₁ (fun r₁ => expect (prodDist D Q.μ₁) (fun p => myopicCondLoss Q D (p.1.1, msg0_a p.1.1 r₁))) := by
    unfold expect prodDist; dsimp only; conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_; conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show (∑ r₁' : R₁, D.prob x * Q.μ₁.prob r₁' * myopicCondLoss Q D (x.1, msg0_a x.1 r₁)) =
        (∑ r₁' : R₁, Q.μ₁.prob r₁') * (D.prob x * myopicCondLoss Q D (x.1, msg0_a x.1 r₁)) from by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, Q.μ₁.sum_one, one_mul, hmsg0 x r₁]; ring
  rw [h1]; simp_rw [fun r₁ => myopicCondLoss_avg_g Q D (fun a => msg0_a a r₁)]
  unfold QuasiPrivNOF.err expect prodDist; dsimp only; conv_rhs => rw [Fintype.sum_prod_type]
  have hL : (∑ r₁ : R₁, Q.μ₁.prob r₁ * ∑ r₂ : R₂, Q.μ₂.prob r₂ *
        ∑ x : MPJInput m n Alph, D.prob x * errInd ((Q.cont r₂ (msg0_a x.1 r₁)).eval x) (mpjEval x)) =
      ∑ x : MPJInput m n Alph, ∑ r₁ : R₁, ∑ r₂ : R₂,
        D.prob x * (Q.μ₁.prob r₁ * Q.μ₂.prob r₂) * errInd ((Q.cont r₂ (msg0_a x.1 r₁)).eval x) (mpjEval x) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_lhs => enter [2, r₂]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by ring
  rw [hL]; refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  dsimp only; simp_rw [hmsg0]
/-- **`Cha07` `Lemma 11(1)` (Product-Distribution Conservative Message Merging).** -/
theorem cha07_lemma11_part1 (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (hcons : ∀ r₂ m₀, IsConservative (Q.cont r₂ m₀)) (D : FinDist (MPJInput m n Alph))
    (hind : IsIndep D Prod.fst Prod.snd) :
    ∃ P' : OneWayNOFDet m n Alph (cons0Sig (ℓ₀ + sigTail 0) sigTail), IsConservative P' ∧
      detErr P' D ≤ Q.err D + Real.sqrt (condIcost Q D) := by
  classical
  let f : Fin n × ((Fin m → Fin n → Fin n) × (Fin n → Alph)) × Fin (2 ^ ℓ₀) → ℝ := fun p =>
    expect Q.μ₂ fun r₂ => errInd ((Q.cont r₂ p.2.2).eval (p.1, p.2.1)) (mpjEval (p.1, p.2.1))
  have hf0 : ∀ p, 0 ≤ f p := fun p => Finset.sum_nonneg fun r₂ _ => mul_nonneg (Q.μ₂.nonneg r₂) (errInd_bounds _ _).1
  have hf1 : ∀ p, f p ≤ 1 := fun p => (expect_const Q.μ₂ 1) ▸ expect_mono Q.μ₂ fun r₂ => (errInd_bounds _ _).2
  have hind' : IsIndep (prodDist D Q.μ₁) (fun p => p.1.1) (fun p => p.1.2) := fun a b => by
    have h1 : (prodDist D Q.μ₁).map (fun p => (p.1.1, p.1.2)) = D := map_fst_prodDist D Q.μ₁
    have h2 : (prodDist D Q.μ₁).map (fun p => p.1.1) = D.map Prod.fst := by
      change (prodDist D Q.μ₁).map (Prod.fst ∘ Prod.fst) = _; rw [← map_comp_dist, map_fst_prodDist]
    have h3 : (prodDist D Q.μ₁).map (fun p => p.1.2) = D.map Prod.snd := by
      change (prodDist D Q.μ₁).map (Prod.snd ∘ Prod.fst) = _; rw [← map_comp_dist, map_fst_prodDist]
    rw [h1, h2, h3]; have hD := hind a b
    rwa [show (fun ω : MPJInput m n Alph => (ω.1, ω.2)) = id from rfl, FinDist.map_id] at hD
  obtain ⟨g, hg⟩ := cha07_lemma8_message_elim (prodDist D Q.μ₁)
    (fun p => p.1.1) (fun p => p.1.2) (fun p => Q.msg0 p.1 p.2) hind' f hf0 hf1
  have hR_eq : expect (prodDist D Q.μ₁) (fun p => f (p.1.1, p.1.2, Q.msg0 p.1 p.2)) = Q.err D := by
    unfold QuasiPrivNOF.err expect prodDist; dsimp only [f]; unfold expect
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_; conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r₁ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r₂ _ => by ring
  have hL_eq : expect (prodDist D Q.μ₁) (fun p => f (p.1.1, p.1.2, g p.1.2)) =
      expect Q.μ₂ (fun r₂ => expect D (fun x => errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x))) := by
    unfold expect prodDist; dsimp only [f]; unfold expect; conv_lhs => rw [Fintype.sum_prod_type]
    have h1 : ∀ x : MPJInput m n Alph, (∑ r₁ : R₁, D.prob x * Q.μ₁.prob r₁ *
          ∑ r₂ : R₂, Q.μ₂.prob r₂ * errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x)) =
        D.prob x * ∑ r₂ : R₂, Q.μ₂.prob r₂ * errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x) := fun x => by
      rw [show (∑ r₁ : R₁, D.prob x * Q.μ₁.prob r₁ *
            ∑ r₂ : R₂, Q.μ₂.prob r₂ * errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x)) =
          (∑ r₁ : R₁, Q.μ₁.prob r₁) * (D.prob x *
            ∑ r₂ : R₂, Q.μ₂.prob r₂ * errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x)) from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, Q.μ₁.sum_one, one_mul]
    rw [Finset.sum_congr rfl fun x _ => h1 x]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun x _ => by ring
  obtain ⟨r₂, hr₂⟩ := exists_le_expect Q.μ₂
    (fun r₂ => expect D (fun x => errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x)))
  have hci_nn : 0 ≤ condIcost Q D := condMutualInfo_nonneg _ _ _ _
  have hsqrt : Real.sqrt ((Real.log 2 / 2) * condIcost Q D) ≤ Real.sqrt (condIcost Q D) :=
    Real.sqrt_le_sqrt (by nlinarith [log_two_lt_one, hci_nn])
  let pe := packPairEquiv ℓ₀ (sigTail 0)
  let enc0 : MPJInput m n Alph → Fin (2 ^ (ℓ₀ + sigTail 0)) := fun x => pe (g x.2, (Q.cont r₂ (g x.2)).msg0 x)
  have henc_nof : ∀ x y, SameExcept 0 x y → enc0 x = enc0 y := fun x y hxy => by
    have h2 : x.2 = y.2 := by
      unfold SameExcept at hxy; simp only [Fin.val_zero, ↓reduceIte] at hxy; exact Prod.ext hxy.1 hxy.2
    exact congrArg pe (Prod.ext (congrArg g h2) (by rw [h2]; exact (Q.cont r₂ (g y.2)).msg_nof 0 x y _ hxy))
  let P' := reencodeMsg0 (Q.cont r₂) enc0 (fun _ v => pe.symm v) henc_nof (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have hP'_cons : IsConservative P' := ⟨fun p x y tr hxy => by
    dsimp only [P', reencodeMsg0]; split_ifs with hp0
    · have hp : p = 0 := Fin.ext hp0; subst hp
      have h2 : x.2 = y.2 := by
        unfold SameConservativeView at hxy
        simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceIte] at hxy; exact Prod.ext hxy.1 hxy.2
      exact congrArg _ (congrArg pe (Prod.ext (congrArg g h2) (by rw [h2]; exact (hcons r₂ (g y.2)).1 0 x y _ hxy)))
    · exact congrArg _ ((hcons r₂ _).1 p x y _ hxy), fun x y tr hxy => (hcons r₂ _).2 x y _ hxy⟩
  have hP'_eval : ∀ x, P'.eval x = (Q.cont r₂ (g x.2)).eval x := fun x =>
    reencodeMsg0_eval (Q.cont r₂) (fun x => g x.2) enc0 (fun _ v => pe.symm v) henc_nof
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun y => pe.symm_apply_apply _) x
  refine ⟨P', hP'_cons, ?_⟩
  rw [show detErr P' D = expect D (fun x => errInd ((Q.cont r₂ (g x.2)).eval x) (mpjEval x)) from
    Finset.sum_congr rfl fun x _ => by dsimp only; rw [hP'_eval x]]
  change _ ≤ _ + Real.sqrt ((Real.log 2 / 2) * condIcost Q D) at hg; linarith
/-- **`Cha07` `Lemma 11(2)` (Arbitrary-Distribution Myopic / Split Message Elimination, `[Cha07-E5]`).** -/
theorem cha07_lemma11_part2 (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (msg0_a : Fin n → R₁ → Fin (2 ^ ℓ₀)) (hmsg0 : ∀ x r₁, Q.msg0 x r₁ = msg0_a x.1 r₁)
    {Class : OneWayNOFDet m n Alph sigTail → Prop} (hClass : ∀ r₂ m₀, Class (Q.cont r₂ m₀))
    (D : FinDist (MPJInput m n Alph)) :
    ∃ P' : OneWayNOFDet m n Alph sigTail, Class P' ∧ detErr P' D ≤ Q.err D + Real.sqrt (myopicIcost Q D) := by
  classical
  obtain ⟨c₀, hc₀⟩ := cha07_lemma8_uncond (prodDist D Q.μ₁) (fun p => p.1.1) (fun p => Q.msg0 p.1 p.2)
    (myopicCondLoss Q D) (fun am => (myopicCondLoss_bounds Q D am).1) (fun am => (myopicCondLoss_bounds Q D am).2)
  rw [myopicCondLoss_orig Q msg0_a hmsg0 D, myopicCondLoss_avg_g Q D (fun _ => c₀)] at hc₀
  obtain ⟨r₂, hr₂⟩ := exists_le_expect Q.μ₂
    (fun r₂ => expect D (fun x => errInd ((Q.cont r₂ c₀).eval x) (mpjEval x)))
  exact ⟨Q.cont r₂ c₀, hClass r₂ c₀, le_trans hr₂ hc₀⟩
/-- **`Cha07` `Lemma 11(3)` (Arbitrary-Distribution Myopic Message Compression, `[Cha07-E1, E5]`).** -/
theorem cha07_lemma11_part3 (hn : 0 < n) (Q : QuasiPrivNOF m n Alph ℓ₀ sigTail R₁ R₂)
    (msg0_a : Fin n → R₁ → Fin (2 ^ ℓ₀)) (hmsg0 : ∀ x r₁, Q.msg0 x r₁ = msg0_a x.1 r₁)
    (hmyo : ∀ r₂ m₀, IsMyopic (Q.cont r₂ m₀)) (D : FinDist (MPJInput m n Alph))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : 4 * myopicIcost Q D ≤ lam) :
    let K : ℕ := Nat.floor ((2 : ℝ) ^ lam)
    ∃ P' : OneWayNOFDet m n Alph (cons0Sig (K * sigTail 0) sigTail), IsMyopic P' ∧
      detErr P' D ≤ Q.err D + 3 * Real.sqrt (myopicIcost Q D / lam) + 3 / lam := by
  classical
  obtain ⟨M₀, g, hgM, hcard, hbound⟩ := cha07_lemma9_compression_three (prodDist D Q.μ₁)
    (fun p => p.1.1) (fun p => Q.msg0 p.1 p.2) (myopicCondLoss Q D)
    (fun am => (myopicCondLoss_bounds Q D am).1) (fun am => (myopicCondLoss_bounds Q D am).2) hlam_pos hlam
  rw [myopicCondLoss_orig Q msg0_a hmsg0 D, myopicCondLoss_avg_g Q D g] at hbound
  obtain ⟨r₂, hr₂⟩ := exists_le_expect Q.μ₂
    (fun r₂ => expect D (fun x => errInd ((Q.cont r₂ (g x.1)).eval x) (mpjEval x)))
  set K : ℕ := Nat.floor ((2 : ℝ) ^ lam); let eM := M₀.equivFin
  let idx : Fin n → Fin K := fun a => ⟨(eM ⟨g a, hgM a⟩).val, lt_of_lt_of_le (eM _).isLt hcard⟩
  let enum : Fin K → Fin (2 ^ ℓ₀) := fun t => if h : t.val < M₀.card then (eM.symm ⟨t.val, h⟩).val else g ⟨0, hn⟩
  have henum_idx : ∀ a : Fin n, enum (idx a) = g a := fun a => by dsimp only [enum, idx]; simp [(eM ⟨g a, hgM a⟩).isLt]
  let pv := packVecEquiv K (sigTail 0); let enc0 : MPJInput m n Alph → Fin (2 ^ (K * sigTail 0)) := fun x =>
    pv (fun t : Fin K => (Q.cont r₂ (enum t)).msg0 x)
  let dec0 : MPJInput m n Alph → Fin (2 ^ (K * sigTail 0)) → Fin (2 ^ ℓ₀) × Fin (2 ^ sigTail 0) :=
    fun x v => (g x.1, pv.symm v (idx x.1))
  have henc_nof : ∀ x y, SameExcept 0 x y → enc0 x = enc0 y := fun x y hxy =>
    congrArg pv (funext fun t => (Q.cont r₂ (enum t)).msg_nof 0 x y _ hxy)
  have hx1_se : ∀ (p : Fin (m + 2)), p.val ≠ 0 → ∀ x y : MPJInput m n Alph, SameExcept p x y → x.1 = y.1 :=
    fun p hp0 x y hxy => by
      unfold SameExcept at hxy; simp only [hp0, ↓reduceIte] at hxy; split_ifs at hxy <;> exact hxy.1
  have hx1_myo : ∀ (p : Fin (m + 2)), p.val ≠ 0 → ∀ x y : MPJInput m n Alph, SameMyopicView p x y → x.1 = y.1 :=
    fun p hp0 x y hxy => by
      unfold SameMyopicView at hxy; simp only [hp0, ↓reduceIte] at hxy; split_ifs at hxy <;> exact hxy.1
  have hdec_msg : ∀ (p : Fin (m + 1)), p.val ≠ 0 → ∀ x y v, SameExcept p.castSucc x y → dec0 x v = dec0 y v :=
    fun p hp0 x y v hxy => by simp [dec0, hx1_se p.castSucc hp0 x y hxy]
  have hdec_out : ∀ x y v, SameExcept (Fin.last (m + 1)) x y → dec0 x v = dec0 y v := fun x y v hxy => by
    simp [dec0, hx1_se (Fin.last (m + 1)) (Nat.succ_ne_zero m) x y hxy]
  let P' := reencodeMsg0 (Q.cont r₂) enc0 dec0 henc_nof hdec_msg hdec_out
  have hP'_myo : IsMyopic P' := ⟨fun p x y tr hxy => by
    dsimp only [P', reencodeMsg0]; split_ifs with hp0
    · have hp : p = 0 := Fin.ext hp0; subst hp
      exact congrArg _ (congrArg pv (funext fun t => (hmyo r₂ (enum t)).1 0 x y _ hxy))
    · have hdeq : dec0 x (castFinPow (cons0Sig_zero (K * sigTail 0) sigTail)
          (tr 0 (by simp only [Fin.val_zero]; omega))) = dec0 y (castFinPow (cons0Sig_zero (K * sigTail 0) sigTail)
          (tr 0 (by simp only [Fin.val_zero]; omega))) := by simp [dec0, hx1_myo p.castSucc hp0 x y hxy]
      simp only [hdeq]; exact congrArg _ ((hmyo r₂ _).1 p x y _ hxy),
    fun x y tr hxy => by
      dsimp only [P', reencodeMsg0]
      have hdeq : dec0 x (castFinPow (cons0Sig_zero (K * sigTail 0) sigTail) (tr 0)) =
          dec0 y (castFinPow (cons0Sig_zero (K * sigTail 0) sigTail) (tr 0)) := by
        simp [dec0, hx1_myo (Fin.last (m + 1)) (Nat.succ_ne_zero m) x y hxy]
      simp only [hdeq]; exact (hmyo r₂ _).2 x y _ hxy⟩
  have hP'_eval : ∀ x, P'.eval x = (Q.cont r₂ (g x.1)).eval x := fun x =>
    reencodeMsg0_eval (Q.cont r₂) (fun x => g x.1) enc0 dec0 henc_nof hdec_msg hdec_out
      (fun y => Prod.ext rfl (by dsimp only [dec0, enc0]; rw [pv.symm_apply_apply]; simp [henum_idx y.1])) x
  refine ⟨P', hP'_myo, ?_⟩
  rw [show detErr P' D = expect D (fun x => errInd ((Q.cont r₂ (g x.1)).eval x) (mpjEval x)) from
    Finset.sum_congr rfl fun x _ => by dsimp only; rw [hP'_eval x]]; exact le_trans hr₂ hbound
end Lemma11Core

end Lemma11

/-! ## Section 5: Round Elimination for Boolean, Split, and Non-Boolean Pointer Jumping (`Lemmas 12 & 13`) -/

section RoundElimination

/-- Finite real Cauchy-Schwarz: `(∑ j : Fin n, a j)² ≤ n · ∑ j : Fin n, (a j)²`. -/
theorem sq_sum_le_card_mul_sum_sq_real {n : ℕ} (a : Fin n → ℝ) :
    (∑ j : Fin n, a j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (a j) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
      2 * ((n : ℝ) * ∑ i : Fin n, (a i) ^ 2 - (∑ i : Fin n, a i) ^ 2) := by
    have hpt : ∀ i j : Fin n, (a i - a j) ^ 2 = (a i) ^ 2 + (a j) ^ 2 - 2 * (a i * a j) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  linarith
/-- Average of square roots is bounded by the square root of the average. -/
theorem avg_sqrt_le_sqrt_avg {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    (∑ j : Fin n, Real.sqrt (a j)) / (n : ℝ) ≤ Real.sqrt ((∑ j : Fin n, a j) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Real.le_sqrt_of_sq_le ?_; rw [div_pow, div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
  have hcs := sq_sum_le_card_mul_sum_sq_real (fun j => Real.sqrt (a j))
  have hsq : ∑ j : Fin n, Real.sqrt (a j) ^ 2 = ∑ j : Fin n, a j := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (ha j)
  rw [hsq] at hcs; nlinarith
private theorem exists_j_err_add_sqrt_le {n : ℕ} (hn : 0 < n) {c ε B : ℝ} (hc : 0 ≤ c)
    (e v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (he : (∑ j : Fin n, e j) / (n : ℝ) ≤ ε) (hsum : ∑ j : Fin n, v j ≤ B) :
    ∃ j : Fin n, e j + c * Real.sqrt (v j) ≤ ε + c * Real.sqrt (B / (n : ℝ)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have havg : expect (unifDist (Fin n)) (fun j => e j + c * Real.sqrt (v j)) ≤
      ε + c * Real.sqrt (B / (n : ℝ)) := by
    rw [expect_add, expect_const_mul]
    have hunif : ∀ g : Fin n → ℝ, expect (unifDist (Fin n)) g = (∑ j : Fin n, g j) / (n : ℝ) := fun g => by
      unfold expect; simp_rw [unifDist_prob, Fintype.card_fin]; rw [← Finset.mul_sum, ← div_eq_inv_mul]
    rw [hunif, hunif]; nlinarith [le_trans (avg_sqrt_le_sqrt_avg hn v hv)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsum hn_pos.le))]
  obtain ⟨j₀, hj₀⟩ := exists_le_expect (unifDist (Fin n)) (fun j => e j + c * Real.sqrt (v j))
  exact ⟨j₀, le_trans hj₀ havg⟩
private theorem liftDist_err_eq_avg {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (hn : 0 < n) {sig : Fin (m + 2) → ℕ} (P : OneWayNOFDet (m + 1) n Alph sig) (D : FinDist (MPJInput m n Alph)) :
    let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
    detErr P (mpjLiftDist hn D) =
      (∑ j : Fin n, expect (prodDist D νG) fun t =>
        errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1)) / (n : ℝ) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
  unfold detErr mpjLiftDist; rw [expect_map]; unfold expect prodDist; dsimp only; rw [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin n, (∑ t : MPJInput m n Alph × (Fin n → Fin n),
        (unifDist (Fin n)).prob j * (D.prob t.1 * νG.prob t.2) *
          errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval (mpjEmbedLayer j t.2 t.1))) =
      (n : ℝ)⁻¹ * expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1) :=
    fun j => by
      unfold expect prodDist; dsimp only; rw [unifDist_prob, Fintype.card_fin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [mpjEval_embedLayer]; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum, ← div_eq_inv_mul]; rfl
private theorem myopicIcost_embed_eq {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]
    (hn : 0 < n) {sig : Fin (m + 2) → ℕ} (P : OneWayNOFDet (m + 1) n Alph sig) {km kc : ℕ}
    (hsplit : IsSplit (km + 1) kc P) (D : FinDist (MPJInput m n Alph)) (j : Fin n) {R₂ : Type} [Fintype R₂]
    (Qj : QuasiPrivNOF m n Alph (sig 0) (fun q => sig q.succ) (Fin n → Fin n) R₂)
    (hμ1 : Qj.μ₁ = piDist (fun _ : Fin n => D.map Prod.fst)) (hmsg : ∀ x' G, Qj.msg0 x' G = P.msg0 (mpjEmbedLayer j G
      (x'.1, (fun _ _ => ⟨0, hn⟩), (fun _ => Classical.arbitrary Alph)))) :
    let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
    let msgF : (Fin n → Fin n) → Fin (2 ^ sig 0) :=
      fun F => P.msg0 (⟨0, hn⟩, Fin.cons F (fun _ _ => ⟨0, hn⟩), fun _ => Classical.arbitrary Alph)
    myopicIcost Qj D = mutualInfo νG (fun F => F j) msgF := by
  let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
  let msgF : (Fin n → Fin n) → Fin (2 ^ sig 0) :=
    fun F => P.msg0 (⟨0, hn⟩, Fin.cons F (fun _ _ => ⟨0, hn⟩), fun _ => Classical.arbitrary Alph)
  unfold myopicIcost; rw [hμ1]; simp_rw [hmsg]
  have hmsg' : ∀ (x' : MPJInput m n Alph) (G : Fin n → Fin n),
      P.msg0 (mpjEmbedLayer j G (x'.1, (fun _ _ => ⟨0, hn⟩), (fun _ => Classical.arbitrary Alph))) =
        msgF (Function.update G j x'.1) := fun x' G =>
    hsplit.2.1 0 _ _ _ (Nat.zero_lt_succ km) (by unfold SameMyopicView; simp [mpjEmbedLayer])
  simp_rw [hmsg']
  let φ : MPJInput m n Alph × (Fin n → Fin n) → (Fin n → Fin n) := fun t => Function.update t.2 j t.1.1
  have hmap : (prodDist D νG).map φ = νG := by
    rw [show φ = (fun p : Fin n × (Fin n → Fin n) => Function.update p.2 j p.1) ∘
        (fun t : MPJInput m n Alph × (Fin n → Fin n) => (t.1.1, t.2)) from rfl, ← map_comp_dist]
    have hfst2 : (prodDist D νG).map (fun t : MPJInput m n Alph × (Fin n → Fin n) => (t.1.1, t.2)) =
        prodDist (D.map Prod.fst) νG := by
      ext ⟨a, G⟩; unfold FinDist.map prodDist; dsimp only; rw [Fintype.sum_prod_type]
      have hinner : ∀ x' : MPJInput m n Alph, (∑ G' : Fin n → Fin n,
            if (x'.1, G') = (a, G) then D.prob x' * νG.prob G' else 0) =
          (if x'.1 = a then D.prob x' else 0) * νG.prob G := fun x' => by
        by_cases hx : x'.1 = a <;> [(subst hx; simp [Prod.mk.injEq]); simp [hx]]
      simp_rw [hinner, ← Finset.sum_mul]
    rw [hfst2]; convert map_update_piDist (D.map Prod.fst) j
  unfold mutualInfo; rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]; unfold entropy
  rw [show (fun t : MPJInput m n Alph × (Fin n → Fin n) => t.1.1) = (fun F => F j) ∘ φ from funext fun t => by simp [φ],
    show (fun t : MPJInput m n Alph × (Fin n → Fin n) => msgF (Function.update t.2 j t.1.1)) = msgF ∘ φ from rfl,
    show (fun ω : MPJInput m n Alph × (Fin n → Fin n) =>
      (ω.1.1, msgF (Function.update ω.2 j ω.1.1))) = (fun F => (F j, msgF F)) ∘ φ from funext fun t => by simp [φ],
    ← map_comp_dist (prodDist D νG) φ (fun F => F j), ← map_comp_dist (prodDist D νG) φ (fun F => (F j, msgF F)),
    ← map_comp_dist (prodDist D νG) φ msgF, hmap]
private theorem sum_mutualInfo_msgF_le {n ℓ : ℕ} (ν : FinDist (Fin n)) (msgF : (Fin n → Fin n) → Fin (2 ^ ℓ)) :
    ∑ j : Fin n, mutualInfo (piDist (fun _ : Fin n => ν)) (fun F => F j) msgF ≤ (ℓ : ℝ) := by
  let νG := piDist (fun _ : Fin n => ν)
  have h1 := sum_mutualInfo_le_of_pi_marginal νG id msgF (fun _ => ν) (by convert FinDist.map_id νG)
  have h2 := mutualInfo_le_entropy_right νG id msgF
  have h3 := entropy_le_log2_fintype_card νG msgF; rw [log2_card_fin_two_pow ℓ] at h3
  have h1' : ∑ j : Fin n, mutualInfo νG (fun F => F j) msgF ≤ mutualInfo νG id msgF := by convert h1; rfl
  linarith
private theorem isIndep_prodDist {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : FinDist α) (ν : FinDist β) : IsIndep (prodDist μ ν) Prod.fst Prod.snd := fun a b => by
  rw [show (fun ω : α × β => (ω.1, ω.2)) = id from rfl, FinDist.map_id, map_fst_prodDist, map_snd_prodDist]; rfl
section RoundElimCore
variable {m n : ℕ} {Alph : Type} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]
/-- **`Cha07` `Lemma 12(1)` (Boolean Conservative Round Elimination):** `detErr P U_{m+3} ≤ ε` yields conservative `Q`
on `MPJ_{m+2}` with merged first message `sig 0 + sig 1` and `detErr Q U_{m+2} ≤ ε + √(sig 0 / n)`. -/
theorem cha07_lemma12_conservative (hn : 0 < n) {sig : Fin (m + 2) → ℕ} (P : OneWayNOFDet (m + 1) n Alph sig)
    (hcons : IsConservative P) {ε : ℝ} (herr : detErr P (mpjUnifDist (m + 1) n Alph hn) ≤ ε) :
    ∃ Q : OneWayNOFDet m n Alph (cons0Sig (sig 0 + sig 1) (fun q => sig q.succ)), IsConservative Q ∧
      detErr Q (mpjUnifDist m n Alph hn) ≤ ε + Real.sqrt ((sig 0 : ℝ) / (n : ℝ)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; let D := mpjUnifDist m n Alph hn
  let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
  have hfst : D.map Prod.fst = unifDist (Fin n) := by dsimp only [D]; rw [mpjUnifDist_eq_prodDist, map_fst_prodDist]
  let G₀ : Fin n → Fin n := fun _ => ⟨0, hn⟩; have hsp0 : IsSplit 0 (m + 3) P := (isConservative_iff_isSplit P).mp hcons
  let P_cons : ∀ (j : Fin n) (m₀ : Fin (2 ^ sig 0)), OneWayNOFDet m n Alph (fun q => sig q.succ) :=
    fun j m₀ => restrictSplitCont P hsp0 j G₀ (fun _ => G₀) m₀
  have hP_cons_is : ∀ j m₀, IsConservative (P_cons j m₀) := fun j m₀ =>
    (isConservative_iff_isSplit _).mpr (by
      have h := restrictSplitCont_isSplit P hsp0 j G₀ (fun _ => G₀) m₀
      rwa [Nat.min_eq_right (by omega : m + 2 ≤ m + 3)] at h)
  have hP_cons_eval : ∀ j G m₀ x', (P_cons j m₀).eval x' = P.evalWithMsg0 m₀ (mpjEmbedLayer j G x') := fun j G m₀ x' =>
    restrictSplitCont_eval P hsp0 j G₀ (fun _ => G) m₀ x'
  let Qj : Fin n → QuasiPrivNOF m n Alph (sig 0) (fun q => sig q.succ) (Fin n → Fin n) Unit :=
    fun j => { μ₁ := νG, μ₂ := diracDist (), msg0 := fun x' G => P.msg0 (mpjEmbedLayer j G x'),
               cont := fun _ m₀ => P_cons j m₀ }
  have herr_avg : (∑ j : Fin n, (Qj j).err D) / (n : ℝ) ≤ ε := by
    have hlift := liftDist_err_eq_avg hn P D; rw [mpjLiftDist_unif m n Alph hn] at hlift
    have heq : ∀ j : Fin n, (Qj j).err D = expect (prodDist D νG) fun t =>
        errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1) := fun j => by
      unfold QuasiPrivNOF.err expect prodDist; dsimp only [Qj, diracDist]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_; conv_lhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun G _ => ?_
      simp only [Fintype.sum_unique, ↓reduceIte, mul_one, hP_cons_eval j G, P.evalWithMsg0_msg0]
    simp_rw [heq]; linarith
  let UT := unifDist ((Fin m → Fin n → Fin n) × (Fin n → Alph)); let μfull := prodDist νG UT
  let msgF : (Fin n → Fin n) × ((Fin m → Fin n → Fin n) × (Fin n → Alph)) → Fin (2 ^ sig 0) :=
    fun p => P.msg0 (⟨0, hn⟩, Fin.cons p.1 p.2.1, p.2.2)
  have hicost_eq : ∀ j : Fin n, condIcost (Qj j) D = condMutualInfo μfull (fun p => p.1 j) msgF Prod.snd := fun j => by
    unfold condIcost; dsimp only [Qj]
    have hmsg : ∀ x' G, P.msg0 (mpjEmbedLayer j G x') = msgF (Function.update G j x'.1, x'.2) :=
      fun x' G => P.msg_nof 0 _ _ _ (by unfold SameExcept; simp [mpjEmbedLayer])
    simp_rw [hmsg]
    let φ : MPJInput m n Alph × (Fin n → Fin n) → (Fin n → Fin n) × ((Fin m → Fin n → Fin n) × (Fin n → Alph)) :=
      fun t => (Function.update t.2 j t.1.1, t.1.2)
    have hmap : (prodDist D νG).map φ = μfull := by
      rw [show D = prodDist (unifDist (Fin n)) UT from mpjUnifDist_eq_prodDist m n Alph hn]
      dsimp only [μfull, νG]; rw [hfst]; convert map_update_prod_tail (unifDist (Fin n)) UT j
    have hpull_ce : ∀ {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
        (X : (Fin n → Fin n) × ((Fin m → Fin n → Fin n) × (Fin n → Alph)) → β)
        (Y : (Fin n → Fin n) × ((Fin m → Fin n → Fin n) × (Fin n → Alph)) → γ),
        condEntropy (prodDist D νG) (X ∘ φ) (Y ∘ φ) = condEntropy μfull X Y := fun X Y => by
      rw [condEntropy_eq_entropy_pair_sub, condEntropy_eq_entropy_pair_sub]; unfold entropy
      have hp : (fun ω => ((X ∘ φ) ω, (Y ∘ φ) ω)) = (fun p => (X p, Y p)) ∘ φ := rfl
      rw [hp, ← map_comp_dist (prodDist D νG) φ (fun p => (X p, Y p)), ← map_comp_dist (prodDist D νG) φ Y, hmap]
    unfold condMutualInfo
    have h1 := hpull_ce (fun p => p.1 j) (fun p => p.2); have h2 := hpull_ce (fun p => p.1 j) (fun p => (msgF p, p.2))
    rw [show (fun t : MPJInput m n Alph × (Fin n → Fin n) => t.1.1) = (fun p => p.1 j) ∘ φ from
        funext fun t => by simp [φ],
      show (fun t : MPJInput m n Alph × (Fin n → Fin n) => (msgF (Function.update t.2 j t.1.1, t.1.2), t.1.2)) =
        (fun p => (msgF p, p.2)) ∘ φ from rfl,
      show (fun t : MPJInput m n Alph × (Fin n → Fin n) => t.1.2) = (fun p => p.2) ∘ φ from rfl, h1, h2]
  have hsum_ic : ∑ j : Fin n, condIcost (Qj j) D ≤ (sig 0 : ℝ) := by
    simp_rw [hicost_eq]
    have hpiF : μfull.map Prod.fst = piDist (fun _ : Fin n => unifDist (Fin n)) := by
      dsimp only [μfull]; rw [map_fst_prodDist]; dsimp only [νG]; rw [hfst]
    have h1 := sum_condMutualInfo_le_of_indep_pi μfull Prod.fst msgF Prod.snd (fun _ => unifDist (Fin n))
      (by convert hpiF) (by convert isIndep_prodDist νG UT)
    have h2 := condMutualInfo_le_entropy_mid μfull Prod.fst msgF Prod.snd
    have h3 := entropy_le_log2_fintype_card μfull msgF; rw [log2_card_fin_two_pow (sig 0)] at h3
    have h1' : ∑ j : Fin n, condMutualInfo μfull (fun p => p.1 j) msgF Prod.snd ≤
        condMutualInfo μfull Prod.fst msgF Prod.snd := by convert h1
    linarith
  obtain ⟨j₀, hj₀⟩ := exists_j_err_add_sqrt_le hn (by norm_num : (0 : ℝ) ≤ 1)
    (fun j => (Qj j).err D) (fun j => condIcost (Qj j) D) (fun j => condMutualInfo_nonneg _ _ _ _) herr_avg hsum_ic
  have hindD : IsIndep D Prod.fst Prod.snd := by
    rw [show D = prodDist (unifDist (Fin n)) UT from mpjUnifDist_eq_prodDist m n Alph hn]; exact isIndep_prodDist _ _
  obtain ⟨Q, hQc, hQe⟩ := cha07_lemma11_part1 (Qj j₀) (fun _ => hP_cons_is j₀) D hindD
  exact ⟨Q, hQc, le_trans hQe (by simpa only [one_mul] using hj₀)⟩
/-- **`Cha07` `Lemma 12(2)` & `Theorem 4` Split Step (`(km + 1, kc)`-Split Round Elimination):** Drops Player `0` from
any deterministic `(km + 1, kc)`-split protocol `P` on `MPJ_{m+3}`. -/
theorem cha07_lemma12_split_step (hn : 0 < n) {sig : Fin (m + 2) → ℕ} (P : OneWayNOFDet (m + 1) n Alph sig)
    {km kc : ℕ} (hsplit : IsSplit (km + 1) kc P) (D : FinDist (MPJInput m n Alph)) {ε : ℝ}
    (herr : detErr P (mpjLiftDist hn D) ≤ ε) : ∃ Q : OneWayNOFDet m n Alph (fun q => sig q.succ), IsSplit km kc Q ∧
      detErr Q D ≤ ε + Real.sqrt ((sig 0 : ℝ) / (n : ℝ)) := by
  let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
  let msgF : (Fin n → Fin n) → Fin (2 ^ sig 0) :=
    fun F => P.msg0 (⟨0, hn⟩, Fin.cons F (fun _ _ => ⟨0, hn⟩), fun _ => Classical.arbitrary Alph)
  have hQ_all : ∀ j : Fin n, ∃ Q : OneWayNOFDet m n Alph (fun q => sig q.succ), IsSplit km kc Q ∧
      detErr Q D ≤ (expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1)) +
        Real.sqrt (mutualInfo νG (fun F => F j) msgF) := fun j => by
    obtain ⟨R₂, hF, Qj, hμ1, hmsg, hsp, herrj⟩ := cha07_lemma10_quasi_privatise hn P hsplit j νG
    obtain ⟨Q, hQs, hQe⟩ := cha07_lemma11_part2 Qj
      (fun a G => P.msg0 (mpjEmbedLayer j G (a, (fun _ _ => ⟨0, hn⟩), (fun _ => Classical.arbitrary Alph))))
      hmsg hsp D
    rw [herrj D, myopicIcost_embed_eq hn P hsplit D j Qj hμ1 hmsg] at hQe; exact ⟨Q, hQs, hQe⟩
  obtain ⟨j₀, hj₀⟩ := exists_j_err_add_sqrt_le hn (c := 1) (ε := ε) (by norm_num)
    (fun j => expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1))
    (fun j => mutualInfo νG (fun F => F j) msgF) (fun j => mutualInfo_nonneg _ _ _)
    (le_trans (liftDist_err_eq_avg hn P D).symm.le herr) (sum_mutualInfo_msgF_le (D.map Prod.fst) msgF)
  obtain ⟨Q, hQs, hQe⟩ := hQ_all j₀; exact ⟨Q, hQs, le_trans hQe (by simpa only [one_mul] using hj₀)⟩
/-- **`Cha07` `Lemma 12(2)` (Boolean Myopic Round Elimination).** -/
theorem cha07_lemma12_myopic (hn : 0 < n) {sig : Fin (m + 2) → ℕ} (P : OneWayNOFDet (m + 1) n Alph sig)
    (hmyo : IsMyopic P) {ε : ℝ} (herr : detErr P (mpjUnifDist (m + 1) n Alph hn) ≤ ε) :
    ∃ Q : OneWayNOFDet m n Alph (fun q => sig q.succ), IsMyopic Q ∧
      detErr Q (mpjUnifDist m n Alph hn) ≤ ε + Real.sqrt ((sig 0 : ℝ) / (n : ℝ)) := by
  obtain ⟨Q, hQs, hQe⟩ := cha07_lemma12_split_step hn P ((isMyopic_iff_isSplit P).mp hmyo)
    (mpjUnifDist m n Alph hn) (ε := ε) (by rw [mpjLiftDist_unif m n Alph hn]; exact herr)
  exact ⟨Q, (isMyopic_iff_isSplit Q).mpr hQs, hQe⟩
/-- **`Cha07` `Lemma 13` (Non-Boolean Myopic Round Elimination via Yao Minimax & Compression):** Eliminates Player `0`
from any randomized myopic protocol `R` on `MPJ_{m+3}` (`λ > 0`), yielding a randomized myopic protocol `R'` with
signature `⟨⌊2^λ⌋ · sig 1, sig 2, ...⟩` and worst-case error `≤ ε + 3 √(sig 0 / (n · λ)) + 3 / λ`. -/
theorem cha07_lemma13_nonbool_round_elim (hn : 0 < n) {sig : Fin (m + 2) → ℕ} (R : RandNOF (m + 1) n Alph sig IsMyopic)
    {ε lam : ℝ} (hR : ∀ x, randInputErr R x ≤ ε) (hlam_pos : 0 < lam) :
    let K : ℕ := Nat.floor ((2 : ℝ) ^ lam)
    ∃ R' : RandNOF m n Alph (cons0Sig (K * sig 1) (fun q => sig q.succ)) IsMyopic, ∀ x',
      randInputErr R' x' ≤ ε + 3 * Real.sqrt ((sig 0 : ℝ) / ((n : ℝ) * lam)) + 3 / lam := by
  classical
  let K : ℕ := Nat.floor ((2 : ℝ) ^ lam); let sig' := cons0Sig (K * sig 1) (fun q : Fin (m + 1) => sig q.succ)
  let _ : Nonempty { P : OneWayNOFDet (m + 1) n Alph sig // IsMyopic P } :=
    ⟨⟨constNOFDet sig (Classical.arbitrary Alph), constNOFDet_isMyopic sig _⟩⟩
  let _ : Nonempty { Q : OneWayNOFDet m n Alph sig' // IsMyopic Q } :=
    ⟨⟨constNOFDet sig' (Classical.arbitrary Alph), constNOFDet_isMyopic sig' _⟩⟩
  refine yao_minimax_hard hn fun D => ?_; obtain ⟨P, hPmyo, hPerr⟩ := yao_minimax_easy hn R hR (mpjLiftDist hn D)
  let νG : FinDist (Fin n → Fin n) := piDist (fun _ : Fin n => D.map Prod.fst)
  let msgF : (Fin n → Fin n) → Fin (2 ^ sig 0) :=
    fun F => P.msg0 (⟨0, hn⟩, Fin.cons F (fun _ _ => ⟨0, hn⟩), fun _ => Classical.arbitrary Alph)
  have hQ_all : ∀ j : Fin n, ∃ Q : OneWayNOFDet m n Alph sig', IsMyopic Q ∧
      detErr Q D ≤ (expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1)) +
        3 * Real.sqrt (mutualInfo νG (fun F => F j) msgF / lam) + 3 / lam := fun j => by
    obtain ⟨R₂, hF, Qj, hμ1, hmsg, hsp, herrj⟩ :=
      cha07_lemma10_quasi_privatise hn P ((isMyopic_iff_isSplit P).mp hPmyo) j νG
    have hic_eq := myopicIcost_embed_eq hn P ((isMyopic_iff_isSplit P).mp hPmyo) D j Qj hμ1 hmsg
    by_cases h4 : 4 * myopicIcost Qj D ≤ lam
    · obtain ⟨Q, hQmyo, hQe⟩ := cha07_lemma11_part3 hn Qj
        (fun a G => P.msg0 (mpjEmbedLayer j G (a, (fun _ _ => ⟨0, hn⟩), (fun _ => Classical.arbitrary Alph))))
        hmsg (fun r₂ m₀ => (isMyopic_iff_isSplit _).mpr (hsp r₂ m₀)) D hlam_pos h4
      rw [herrj D, hic_eq] at hQe; exact ⟨Q, hQmyo, hQe⟩
    · refine ⟨constNOFDet sig' (Classical.arbitrary Alph), constNOFDet_isMyopic sig' _, ?_⟩
      have h1 : detErr (constNOFDet sig' (Classical.arbitrary Alph)) D ≤ 1 :=
        (expect_const D 1) ▸ expect_mono D fun x => (errInd_bounds _ _).2
      have herr_nn : 0 ≤ expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1) :=
        Finset.sum_nonneg fun t _ => mul_nonneg ((prodDist D νG).nonneg t) (errInd_bounds _ _).1
      have hgt : (1 / 4 : ℝ) < mutualInfo νG (fun F => F j) msgF / lam := by
        rw [← hic_eq, div_lt_div_iff₀ (by norm_num) hlam_pos]; linarith
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (mutualInfo νG (fun F => F j) msgF / lam) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)) ▸ Real.sqrt_le_sqrt (by linarith)
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlam_pos.le]
  have hsum_div : ∑ j : Fin n, mutualInfo νG (fun F => F j) msgF / lam ≤ (sig 0 : ℝ) / lam := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (sum_mutualInfo_msgF_le (D.map Prod.fst) msgF) hlam_pos.le
  obtain ⟨j₀, hj₀⟩ := exists_j_err_add_sqrt_le hn (c := 3) (ε := ε) (by norm_num)
    (fun j => expect (prodDist D νG) fun t => errInd (P.eval (mpjEmbedLayer j t.2 t.1)) (mpjEval t.1))
    (fun j => mutualInfo νG (fun F => F j) msgF / lam) (fun j => div_nonneg (mutualInfo_nonneg _ _ _) hlam_pos.le)
    (le_trans (liftDist_err_eq_avg hn P D).symm.le hPerr) hsum_div
  obtain ⟨Q, hQmyo, hQe⟩ := hQ_all j₀
  rw [div_div, mul_comm lam (n : ℝ)] at hj₀; exact ⟨Q, hQmyo, by linarith⟩
end RoundElimCore

end RoundElimination

end PNP.Cha07NOFRoundEliminationCore
