/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CepekChromy20SwitchListCore
import PNP.CepekChromy20OBDDSuccinctnessAndPITheorem

/-!
# Čepek–Chromý (IJCAI 2020) Transformations (`Table 1`), Queries (`Sec 5`), & `slrToOBDD`

Formalizes Sections 4–5 and `CD`-driven OBDD compilation from Section 3 of Ondřej Čepek and
Miloš Chromý, *"Switch-List Representations in a Knowledge Compilation Map"*, *IJCAI-20*,
pp. 1651–1657, `doi:10.24963/ijcai.2020/229`, with zero direct `import Mathlib.*`:

1. **Block-Triple Arithmetic (`Section 0`):** `bitsToNat_insertBit`, `removeVarOrder`, `vecToNat_insertBit`.
2. **Negation & Same-Order `∧C*` / `∨C*` (`Section 1`):** `applySameOrderSLR` (`≤ k₁ + k₂`),
   `andSameOrderListSLR`, `orSameOrderListSLR` (`≤ ∑ k_j`).
3. **Repaired Single-Pass `CD` (`Section 2`):** `condSLR` (`val = true`/`false`, handling `f_1(0..0)`,
   end-of-list flush, and `f_0` symmetry, `switches.length ≤ k`) and `condListSLR`.
4. **Repaired `SFO` & `FO` (`Section 3`):** 7-case `sfoInterval` (`q > r + 1` repair + refutation on
   `[2, 5]`), `consolidateIntervals` (`u ≤ prev.2 + 1`), and potential `Φ(S, L) = |L| + |unprotected_S(L)|`
   giving `≤ 2 · |I_0|` for per-step (`foSLR`) and deferred (`foIntervalsDeferredRaw`) MSB-to-LSB `FO`.
5. **All 8 Section 5 Queries & `slrToOBDD` (`Section 4`):** `CO`, `VA`, `IM`, `CE`, `CT`, `ME`,
   same-order `SE`/`EQ`, `CD`-driven `slrToOBDD` (`O(k n^2)` reduced ROBDD), and cross-order `SE`/`EQ`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CepekChromy20TransformationsAndQueriesCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.CepekChromy20SwitchListCore
open PNP.CepekChromy20OBDDSuccinctnessAndPITheorem

/-! ## Section 0: Block-Triple Bit Arithmetic & Variable Removal Order -/

/-- Lexicographic comparison characterization for radix-`B` pairs `ℓ * B + q`. -/
theorem packPair_le_iff {B ℓ₁ q₁ ℓ₂ q₂ : Nat} (hq₁ : q₁ < B) (hq₂ : q₂ < B) :
    ℓ₁ * B + q₁ ≤ ℓ₂ * B + q₂ ↔ ℓ₁ < ℓ₂ ∨ (ℓ₁ = ℓ₂ ∧ q₁ ≤ q₂) := by
  constructor
  · intro h
    by_cases hlt : ℓ₁ < ℓ₂
    · exact Or.inl hlt
    · by_cases heq : ℓ₁ = ℓ₂
      · exact Or.inr ⟨heq, by subst heq; omega⟩
      · have := Nat.mul_le_mul_right B (show ℓ₂ + 1 ≤ ℓ₁ by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rintro (hlt | ⟨rfl, hq⟩)
    · have := Nat.mul_le_mul_right B (show ℓ₁ + 1 ≤ ℓ₂ by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega

/-- Exact big-endian block-triple decomposition of `bitsToNat (insertBit p val y)`. -/
theorem bitsToNat_insertBit :
    ∀ {n : Nat} (p : Fin (n + 1)) (val : Bool) (y : Fin n → Bool),
      bitsToNat (insertBit p val y) =
        packTriple (n - p.val) (bitsToNat y / 2 ^ (n - p.val)) val (bitsToNat y % 2 ^ (n - p.val))
  | 0, p, val, y => by have : p = 0 := Fin.ext (by omega); subst this; simp [bitsToNat, insertBit, packTriple]
  | m + 1, p, val, y => by
    refine Fin.cases ?_ (fun p' => ?_) p
    · have hy := bitsToNat_lt y; conv_lhs => unfold bitsToNat
      have htail : (fun k : Fin (m + 1) => insertBit 0 val y k.succ) = y := funext fun k => by
        simpa [Fin.succAbove_zero] using insertBit_succAbove (0 : Fin (m + 2)) val y k
      rw [insertBit_self, htail]
      simp only [Fin.val_zero, Nat.sub_zero, packTriple, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy,
        Nat.mul_zero, Nat.zero_add]; cases val <;> simp
    · simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]; conv_lhs => unfold bitsToNat
      have htail : (fun k : Fin (m + 1) => insertBit p'.succ val y k.succ) =
          insertBit p' val (fun k : Fin m => y k.succ) := funext fun k => by
        unfold insertBit; simp only [Fin.val_succ]
        by_cases h1 : k.val < p'.val
        · simp [h1, show k.val + 1 < p'.val + 1 by omega]
        · by_cases h2 : k.val = p'.val
          · simp [h1, h2, show ¬ (k.val + 1 < p'.val + 1) by omega]
          · simp [h1, h2, show ¬ (k.val + 1 < p'.val + 1) by omega,
              show ¬ (k.val + 1 = p'.val + 1) by omega, show k.val + 1 - 1 = k.val - 1 + 1 by omega]
      rw [show insertBit p'.succ val y 0 = y 0 by simp [insertBit], htail,
          bitsToNat_insertBit p' val (fun k : Fin m => y k.succ)]
      conv_rhs => unfold bitsToNat
      set s := m - p'.val; set mt := bitsToNat (fun k : Fin m => y k.succ)
      have hpm : 2 ^ m = 2 ^ p'.val * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
      have hpm1 : 2 ^ (m + 1) = 2 * 2 ^ p'.val * 2 ^ s := by rw [Nat.pow_succ, hpm]; ring
      unfold packTriple; cases y 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [↓reduceIte]
        rw [show (2 ^ m + mt) / 2 ^ s = 2 ^ p'.val + mt / 2 ^ s by
              rw [hpm, Nat.mul_comm (2 ^ p'.val), Nat.mul_add_div (Nat.two_pow_pos s)],
            show (2 ^ m + mt) % 2 ^ s = mt % 2 ^ s by rw [hpm, Nat.mul_comm (2 ^ p'.val), Nat.mul_add_mod],
            hpm1]; ring

/-- Drops coordinate `v : Fin (n + 1)` from any `u ≠ v`, yielding a coordinate in `Fin n`. -/
def dropCoord {n : Nat} (v u : Fin (n + 1)) (h : u ≠ v) : Fin n :=
  if hlt : u.val < v.val then ⟨u.val, by omega⟩
  else ⟨u.val - 1, by have : u.val ≠ v.val := fun e => h (Fin.ext e); omega⟩

/-- `v.succAbove (dropCoord v u h) = u`. -/
@[simp] theorem succAbove_dropCoord {n : Nat} (v u : Fin (n + 1)) (h : u ≠ v) :
    v.succAbove (dropCoord v u h) = u := by
  apply Fin.ext; unfold dropCoord Fin.succAbove; by_cases hlt : u.val < v.val
  · simp only [hlt, ↓reduceDIte, show (⟨u.val, by omega⟩ : Fin n).castSucc < v by
      simp [Fin.lt_def, hlt], ↓reduceIte]; rfl
  · have : u.val ≠ v.val := fun e => h (Fin.ext e)
    simp only [hlt, ↓reduceDIte, show ¬ (⟨u.val - 1, by omega⟩ : Fin n).castSucc < v by
      simp [Fin.lt_def]; omega, ↓reduceIte, Fin.val_succ]; omega

/-- `dropCoord v (v.succAbove w) _ = w`. -/
@[simp] theorem dropCoord_succAbove {n : Nat} (v : Fin (n + 1)) (w : Fin n) (h : v.succAbove w ≠ v) :
    dropCoord v (v.succAbove w) h = w := Fin.succAbove_right_injective (p := v) (succAbove_dropCoord v _ h)

/-- Induced variable permutation on `Fin n` obtained by deleting variable `v` from `π`. -/
def removeVarOrder {n : Nat} (π : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1)) : Equiv.Perm (Fin n) where
  toFun j := dropCoord v (π ((π.symm v).succAbove j)) fun h =>
    Fin.succAbove_ne (π.symm v) j (by simpa using congrArg π.symm h)
  invFun w := dropCoord (π.symm v) (π.symm (v.succAbove w)) fun h =>
    Fin.succAbove_ne v w (by simpa using congrArg π h)
  left_inv j := by
    apply Fin.succAbove_right_injective (p := π.symm v); rw [succAbove_dropCoord]
    apply π.injective; rw [Equiv.apply_symm_apply, succAbove_dropCoord]
  right_inv w := by
    apply Fin.succAbove_right_injective (p := v); rw [succAbove_dropCoord]
    apply π.symm.injective; rw [Equiv.symm_apply_apply, succAbove_dropCoord]

/-- Exact block-triple relation between `vecToNat π (insertBit v val y)` and `vecToNat (removeVarOrder π v) y`. -/
theorem vecToNat_insertBit {n : Nat} (π : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1))
    (val : Bool) (y : Fin n → Bool) :
    let s := n - (π.symm v).val; let m := vecToNat (removeVarOrder π v) y
    vecToNat π (insertBit v val y) = packTriple s (m / 2 ^ s) val (m % 2 ^ s) := by
  have hcomp : (fun k => insertBit v val y (π k)) =
      insertBit (π.symm v) val (fun j => y (removeVarOrder π v j)) := funext fun k => by
    by_cases hk : k = π.symm v
    · subst hk; simp
    · rcases Fin.exists_succAbove_eq hk with ⟨j, rfl⟩
      have hne : π ((π.symm v).succAbove j) ≠ v := fun h =>
        Fin.succAbove_ne (π.symm v) j (by simpa using congrArg π.symm h)
      rw [insertBit_succAbove, (succAbove_dropCoord v (π ((π.symm v).succAbove j)) hne).symm, insertBit_succAbove]; rfl
  unfold vecToNat; rw [hcomp]; exact bitsToNat_insertBit (π.symm v) val _

/-! ## Section 1: Negation (`¬C`) & Unbounded Same-Order `∧C*` / `∨C*` (`Table 1`) -/

/-- Conditionally prepends switch `w` to `l` when `p = true`. -/
def emitIf (p : Bool) (w : Nat) (l : List Nat) : List Nat := if p then w :: l else l

/-- Structurally recursive linear merge of two sorted switch lists under Boolean op `op`. -/
def mergeSwitchesFuel (op : Bool → Bool → Bool) : Nat → Bool → Bool → List Nat → List Nat → List Nat
  | 0, _, _, _, _ => []
  | _ + 1, _, _, [], [] => []
  | k + 1, a, b, w₁ :: r₁, [] => emitIf (op (!a) b != op a b) w₁ (mergeSwitchesFuel op k (!a) b r₁ [])
  | k + 1, a, b, [], w₂ :: r₂ => emitIf (op a (!b) != op a b) w₂ (mergeSwitchesFuel op k a (!b) [] r₂)
  | k + 1, a, b, w₁ :: r₁, w₂ :: r₂ =>
    if w₁ < w₂ then emitIf (op (!a) b != op a b) w₁ (mergeSwitchesFuel op k (!a) b r₁ (w₂ :: r₂))
    else if w₂ < w₁ then emitIf (op a (!b) != op a b) w₂ (mergeSwitchesFuel op k a (!b) (w₁ :: r₁) r₂)
    else emitIf (op (!a) (!b) != op a b) w₁ (mergeSwitchesFuel op k (!a) (!b) r₁ r₂)

/-- Sorted linear merge of two switch lists under any binary Boolean connective `op`. -/
def mergeSwitches (op : Bool → Bool → Bool) (a b : Bool) (sw₁ sw₂ : List Nat) : List Nat :=
  mergeSwitchesFuel op (sw₁.length + sw₂.length) a b sw₁ sw₂

private theorem evalAtIdx_cons_le (f0 : Bool) (w : Nat) (r : List Nat) {m : Nat} (hw : w ≤ m) :
    evalAtIdx f0 (w :: r) m = evalAtIdx (!f0) r m := by
  simp only [evalAtIdx, List.foldl_cons, hw, ↓reduceIte]

private theorem mergeStep_spec (op : Bool → Bool → Bool) {a b a' b' : Bool} {w : Nat}
    {sw₁ sw₂ r₁ r₂ out : List Nat}
    (hsub : ∀ u ∈ out, u ∈ r₁ ∨ u ∈ r₂) (hlen : out.length ≤ r₁.length + r₂.length)
    (hp : out.Pairwise (· < ·))
    (hev : ∀ m, evalAtIdx (op a' b') out m = op (evalAtIdx a' r₁ m) (evalAtIdx b' r₂ m))
    (hw : w ∈ sw₁ ∨ w ∈ sw₂) (hr1 : ∀ u ∈ r₁, u ∈ sw₁) (hr2 : ∀ u ∈ r₂, u ∈ sw₂)
    (hlt1 : ∀ u ∈ r₁, w < u) (hlt2 : ∀ u ∈ r₂, w < u)
    (hge : ∀ m, w ≤ m → evalAtIdx a sw₁ m = evalAtIdx a' r₁ m ∧ evalAtIdx b sw₂ m = evalAtIdx b' r₂ m)
    (hgt : ∀ m, m < w → (∀ u ∈ sw₁, m < u) ∧ (∀ u ∈ sw₂, m < u)) :
    let res := emitIf (op a' b' != op a b) w out
    (∀ u ∈ res, u ∈ sw₁ ∨ u ∈ sw₂) ∧ res.length ≤ r₁.length + r₂.length + 1 ∧
    res.Pairwise (· < ·) ∧ ∀ m, evalAtIdx (op a b) res m = op (evalAtIdx a sw₁ m) (evalAtIdx b sw₂ m) := by
  have hsub' : ∀ u ∈ emitIf (op a' b' != op a b) w out, u ∈ sw₁ ∨ u ∈ sw₂ := fun u hu => by
    have hm : u = w ∨ u ∈ out := by unfold emitIf at hu; split at hu; exacts [List.mem_cons.1 hu, Or.inr hu]
    exact hm.elim (fun e => e ▸ hw) fun h => (hsub u h).elim (fun h1 => Or.inl (hr1 u h1)) (fun h2 => Or.inr (hr2 u h2))
  refine ⟨hsub', ?_, ?_, fun m => ?_⟩
  · cases (op a' b' != op a b) <;> simp [emitIf] <;> omega
  · unfold emitIf; split
    · exact List.pairwise_cons.2 ⟨fun u hu => (hsub u hu).elim (hlt1 u) (hlt2 u), hp⟩
    · exact hp
  · by_cases hwm : w ≤ m
    · have hstep : evalAtIdx (op a b) (emitIf (op a' b' != op a b) w out) m = evalAtIdx (op a' b') out m := by
        unfold emitIf; cases op a b <;> cases op a' b' <;> first | rfl | exact evalAtIdx_cons_le _ w out hwm
      rw [hstep, hev m, (hge m hwm).1, (hge m hwm).2]
    · have hg := hgt m (by omega)
      rw [evalAtIdx_eq_of_all_gt _ _ m fun u hu => (hsub' u hu).elim (hg.1 u) (hg.2 u),
          evalAtIdx_eq_of_all_gt _ _ m hg.1, evalAtIdx_eq_of_all_gt _ _ m hg.2]

private theorem all_gt_cons {m w : Nat} {r : List Nat} (hmw : m < w) (hr : ∀ u ∈ r, w < u) :
    ∀ u ∈ w :: r, m < u :=
  fun u hu => (List.mem_cons.1 hu).elim (fun e => by omega) (fun h => Nat.lt_trans hmw (hr u h))

private theorem mergeSwitchesFuel_spec (op : Bool → Bool → Bool) :
    ∀ (k : Nat) (a b : Bool) (sw₁ sw₂ : List Nat),
      sw₁.length + sw₂.length ≤ k → sw₁.Pairwise (· < ·) → sw₂.Pairwise (· < ·) →
      (∀ w ∈ mergeSwitchesFuel op k a b sw₁ sw₂, w ∈ sw₁ ∨ w ∈ sw₂) ∧
      (mergeSwitchesFuel op k a b sw₁ sw₂).length ≤ sw₁.length + sw₂.length ∧
      (mergeSwitchesFuel op k a b sw₁ sw₂).Pairwise (· < ·) ∧
      ∀ m : Nat, evalAtIdx (op a b) (mergeSwitchesFuel op k a b sw₁ sw₂) m =
        op (evalAtIdx a sw₁ m) (evalAtIdx b sw₂ m)
  | 0, _, _, sw₁, sw₂, hk, _, _ => by
    have h1 : sw₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : sw₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2
    exact ⟨by simp [mergeSwitchesFuel], by simp [mergeSwitchesFuel], List.Pairwise.nil, fun _ => rfl⟩
  | _ + 1, _, _, [], [], _, _, _ =>
    ⟨by simp [mergeSwitchesFuel], by simp [mergeSwitchesFuel], List.Pairwise.nil, fun _ => rfl⟩
  | k + 1, a, b, w₁ :: r₁, [], hk, hp₁, _ => by
    rcases List.pairwise_cons.1 hp₁ with ⟨h₁, hpr₁⟩
    rcases mergeSwitchesFuel_spec op k (!a) b r₁ [] (by simp at hk; omega) hpr₁ List.Pairwise.nil with ⟨hs, hl, hp, he⟩
    have hm := mergeStep_spec op (a := a) (b := b) (a' := !a) (b' := b) (w := w₁) (sw₁ := w₁ :: r₁) (sw₂ := [])
      hs hl hp he (Or.inl List.mem_cons_self) (fun _ => List.mem_cons_of_mem w₁) (fun _ h => h) h₁
      (fun _ h => by simp at h) (fun m hwm => ⟨evalAtIdx_cons_le a w₁ r₁ hwm, rfl⟩)
      (fun m hmw => ⟨all_gt_cons hmw h₁, fun _ h => by simp at h⟩)
    exact ⟨hm.1, by simp only [mergeSwitchesFuel, List.length_cons, List.length_nil] at hm ⊢; omega, hm.2.2.1, hm.2.2.2⟩
  | k + 1, a, b, [], w₂ :: r₂, hk, _, hp₂ => by
    rcases List.pairwise_cons.1 hp₂ with ⟨h₂, hpr₂⟩
    rcases mergeSwitchesFuel_spec op k a (!b) [] r₂ (by simp at hk ⊢; omega) List.Pairwise.nil hpr₂ with
      ⟨hs, hl, hp, he⟩
    have hm := mergeStep_spec op (a := a) (b := b) (a' := a) (b' := !b) (w := w₂) (sw₁ := []) (sw₂ := w₂ :: r₂)
      hs hl hp he (Or.inr List.mem_cons_self) (fun _ h => h) (fun _ => List.mem_cons_of_mem w₂)
      (fun _ h => by simp at h) h₂ (fun m hwm => ⟨rfl, evalAtIdx_cons_le b w₂ r₂ hwm⟩)
      (fun m hmw => ⟨fun _ h => by simp at h, all_gt_cons hmw h₂⟩)
    exact ⟨hm.1, by simp only [mergeSwitchesFuel, List.length_cons, List.length_nil] at hm ⊢; omega, hm.2.2.1, hm.2.2.2⟩
  | k + 1, a, b, w₁ :: r₁, w₂ :: r₂, hk, hp₁, hp₂ => by
    rcases List.pairwise_cons.1 hp₁ with ⟨h₁, hpr₁⟩; rcases List.pairwise_cons.1 hp₂ with ⟨h₂, hpr₂⟩
    by_cases h12 : w₁ < w₂
    · rcases mergeSwitchesFuel_spec op k (!a) b r₁ (w₂ :: r₂) (by simp at hk ⊢; omega) hpr₁ hp₂ with ⟨hs, hl, hp, he⟩
      have hm := mergeStep_spec op (a := a) (b := b) (a' := !a) (b' := b) (w := w₁) (sw₁ := w₁ :: r₁)
        (sw₂ := w₂ :: r₂) hs hl hp he (Or.inl List.mem_cons_self) (fun _ => List.mem_cons_of_mem w₁) (fun _ h => h)
        h₁ (all_gt_cons h12 h₂) (fun m hwm => ⟨evalAtIdx_cons_le a w₁ r₁ hwm, rfl⟩)
        (fun m hmw => ⟨all_gt_cons hmw h₁, all_gt_cons (Nat.lt_trans hmw h12) h₂⟩)
      simp only [mergeSwitchesFuel, h12, ↓reduceIte]
      exact ⟨hm.1, by have := hm.2.1; simp only [List.length_cons] at this ⊢; omega, hm.2.2.1, hm.2.2.2⟩
    · by_cases h21 : w₂ < w₁
      · rcases mergeSwitchesFuel_spec op k a (!b) (w₁ :: r₁) r₂ (by simp at hk ⊢; omega) hp₁ hpr₂ with ⟨hs, hl, hp, he⟩
        have hm := mergeStep_spec op (a := a) (b := b) (a' := a) (b' := !b) (w := w₂) (sw₁ := w₁ :: r₁)
          (sw₂ := w₂ :: r₂) hs hl hp he (Or.inr List.mem_cons_self) (fun _ h => h) (fun _ => List.mem_cons_of_mem w₂)
          (all_gt_cons h21 h₁) h₂ (fun m hwm => ⟨rfl, evalAtIdx_cons_le b w₂ r₂ hwm⟩)
          (fun m hmw => ⟨all_gt_cons (Nat.lt_trans hmw h21) h₁, all_gt_cons hmw h₂⟩)
        simp only [mergeSwitchesFuel, h12, h21, ↓reduceIte]
        exact ⟨hm.1, by have := hm.2.1; simp only [List.length_cons] at this ⊢; omega, hm.2.2.1, hm.2.2.2⟩
      · have heq : w₁ = w₂ := by omega
        subst heq
        rcases mergeSwitchesFuel_spec op k (!a) (!b) r₁ r₂ (by simp at hk; omega) hpr₁ hpr₂ with ⟨hs, hl, hp, he⟩
        have hm := mergeStep_spec op (a := a) (b := b) (a' := !a) (b' := !b) (w := w₁) (sw₁ := w₁ :: r₁)
          (sw₂ := w₁ :: r₂) hs hl hp he (Or.inl List.mem_cons_self) (fun _ => List.mem_cons_of_mem w₁)
          (fun _ => List.mem_cons_of_mem w₁) h₁ h₂
          (fun m hwm => ⟨evalAtIdx_cons_le a w₁ r₁ hwm, evalAtIdx_cons_le b w₁ r₂ hwm⟩)
          (fun m hmw => ⟨all_gt_cons hmw h₁, all_gt_cons hmw h₂⟩)
        simp only [mergeSwitchesFuel, Nat.lt_irrefl, ↓reduceIte]
        exact ⟨hm.1, by have := hm.2.1; simp only [List.length_cons]; omega, hm.2.2.1, hm.2.2.2⟩

/-- Binary same-order SLR synthesis for any Boolean connective `op` (`O(k₁ + k₂)`). -/
def applySameOrderSLR {n : Nat} (op : Bool → Bool → Bool) (s₁ s₂ : SwitchListRep n) : SwitchListRep n :=
  ⟨s₁.order, op s₁.f0 s₂.f0, mergeSwitches op s₁.f0 s₂.f0 s₁.switches s₂.switches⟩

/-- Exact specification of `applySameOrderSLR`: validity, semantics, and `≤ k₁ + k₂` switches. -/
theorem applySameOrderSLR_spec {n : Nat} (op : Bool → Bool → Bool)
    {s₁ s₂ : SwitchListRep n} (h₁ : s₁.Valid) (h₂ : s₂.Valid) (hord : s₁.order = s₂.order) :
    (applySameOrderSLR op s₁ s₂).Valid ∧ (applySameOrderSLR op s₁ s₂).order = s₁.order ∧
    (applySameOrderSLR op s₁ s₂).switches.length ≤ s₁.switches.length + s₂.switches.length ∧
    (∀ x, evalSLR (applySameOrderSLR op s₁ s₂) x = op (evalSLR s₁ x) (evalSLR s₂ x)) := by
  rcases mergeSwitchesFuel_spec op _ s₁.f0 s₂.f0 s₁.switches s₂.switches (Nat.le_refl _) h₁.1 h₂.1
    with ⟨hsub, hlen, hp, hev⟩
  exact ⟨⟨hp, fun w hw => (hsub w hw).elim (h₁.2 w) (h₂.2 w)⟩, rfl, hlen,
    fun x => by unfold evalSLR applySameOrderSLR mergeSwitches; rw [hev, ← hord]⟩

/-- Same-order binary conjunction `∧C*` on SLRs. -/
def andSameOrderSLR {n : Nat} (s₁ s₂ : SwitchListRep n) : SwitchListRep n := applySameOrderSLR (· && ·) s₁ s₂

/-- Same-order binary disjunction `∨C*` on SLRs. -/
def orSameOrderSLR {n : Nat} (s₁ s₂ : SwitchListRep n) : SwitchListRep n := applySameOrderSLR (· || ·) s₁ s₂

/-- Unbounded same-order conjunction `∧C*` (`Table 1`) over a list of SLRs sharing order `π`. -/
def andSameOrderListSLR {n : Nat} (π : Equiv.Perm (Fin n)) (ss : List (SwitchListRep n)) : SwitchListRep n :=
  ss.foldr andSameOrderSLR ⟨π, true, []⟩

/-- Unbounded same-order disjunction `∨C*` (`Table 1`) over a list of SLRs sharing order `π`. -/
def orSameOrderListSLR {n : Nat} (π : Equiv.Perm (Fin n)) (ss : List (SwitchListRep n)) : SwitchListRep n :=
  ss.foldr orSameOrderSLR ⟨π, false, []⟩

private theorem foldSameOrderList_spec {n : Nat} (op : Bool → Bool → Bool) (init : Bool)
    (π : Equiv.Perm (Fin n)) :
    ∀ (ss : List (SwitchListRep n)), (∀ s ∈ ss, s.Valid ∧ s.order = π) →
      let out := ss.foldr (applySameOrderSLR op) ⟨π, init, []⟩
      out.Valid ∧ out.order = π ∧ out.switches.length ≤ (ss.map fun s => s.switches.length).sum ∧
      ∀ x, evalSLR out x = ss.foldr (fun s acc => op (evalSLR s x) acc) init
  | [], _ => ⟨⟨List.Pairwise.nil, by simp⟩, rfl, by simp, fun _ => by simp [evalSLR, evalAtIdx]⟩
  | s :: rest, hss => by
    have hs := hss s List.mem_cons_self
    have ih := foldSameOrderList_spec op init π rest fun t ht => hss t (List.mem_cons_of_mem s ht)
    have hsp := applySameOrderSLR_spec op hs.1 ih.1 (hs.2.trans ih.2.1.symm)
    exact ⟨hsp.1, hsp.2.1.trans hs.2,
      by simp only [List.foldr_cons, List.map_cons, List.sum_cons]
         have := hsp.2.2.1; have := ih.2.2.1; omega,
      fun x => by simp only [List.foldr_cons]; rw [hsp.2.2.2 x, ih.2.2.2 x]⟩

/-- Exact specification of unbounded same-order conjunction `andSameOrderListSLR` (`≤ ∑ k_j`). -/
theorem andSameOrderListSLR_spec {n : Nat} (π : Equiv.Perm (Fin n)) (ss : List (SwitchListRep n))
    (hss : ∀ s ∈ ss, s.Valid ∧ s.order = π) :
    (andSameOrderListSLR π ss).Valid ∧ (andSameOrderListSLR π ss).order = π ∧
    (andSameOrderListSLR π ss).switches.length ≤ (ss.map fun s => s.switches.length).sum ∧
    (∀ x, evalSLR (andSameOrderListSLR π ss) x = ss.all fun s => evalSLR s x) := by
  have h := foldSameOrderList_spec (· && ·) true π ss hss
  refine ⟨h.1, h.2.1, h.2.2.1, fun x => (h.2.2.2 x).trans ?_⟩
  clear h hss; induction ss with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons, List.all_cons, ih]

/-- Exact specification of unbounded same-order disjunction `orSameOrderListSLR` (`≤ ∑ k_j`). -/
theorem orSameOrderListSLR_spec {n : Nat} (π : Equiv.Perm (Fin n)) (ss : List (SwitchListRep n))
    (hss : ∀ s ∈ ss, s.Valid ∧ s.order = π) :
    (orSameOrderListSLR π ss).Valid ∧ (orSameOrderListSLR π ss).order = π ∧
    (orSameOrderListSLR π ss).switches.length ≤ (ss.map fun s => s.switches.length).sum ∧
    (∀ x, evalSLR (orSameOrderListSLR π ss) x = ss.any fun s => evalSLR s x) := by
  have h := foldSameOrderList_spec (· || ·) false π ss hss
  refine ⟨h.1, h.2.1, h.2.2.1, fun x => (h.2.2.2 x).trans ?_⟩
  clear h hss; induction ss with | nil => rfl | cons _ _ ih => simp only [List.foldr_cons, List.any_cons, ih]

/-! ## Section 2: Repaired Single-Pass Conditioning `CD` (`Table 1`) -/

/-- Monotone target-index map projecting each switch `w` in `n + 1` variables to the conditioned
index it toggles in `n` variables (suffix width `S`, conditioned value `val`). -/
def condTarget (S : Nat) (val : Bool) (w : Nat) : Nat :=
  let blk := w / 2 ^ S; let ℓ := blk / 2; let b := blk % 2 == 1; let q := w % 2 ^ S
  if val then (if b then ℓ * 2 ^ S + q else ℓ * 2 ^ S)
  else (if b then (ℓ + 1) * 2 ^ S else ℓ * 2 ^ S + q)

/-- Exact Galois connection: `w ≤ packTriple S (m / 2^S) val (m % 2^S) ↔ condTarget S val w ≤ m`. -/
theorem le_packTriple_iff_condTarget_le (S : Nat) (val : Bool) (w m : Nat) :
    w ≤ packTriple S (m / 2 ^ S) val (m % 2 ^ S) ↔ condTarget S val w ≤ m := by
  set B := 2 ^ S; have hB : 0 < B := Nat.two_pow_pos S
  set blk := w / B; set ℓw := blk / 2; set bw := blk % 2; set qw := w % B; set ℓm := m / B; set qm := m % B
  have hw_eq : w = (2 * ℓw + bw) * B + qw := by
    rw [Nat.div_add_mod blk 2, Nat.mul_comm _ B, Nat.div_add_mod]
  have hm_eq : m = ℓm * B + qm := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m B).symm
  have hqw : qw < B := Nat.mod_lt w hB; have hqm : qm < B := Nat.mod_lt m hB
  have hbw : bw = 0 ∨ bw = 1 := by omega
  unfold packTriple condTarget; dsimp only
  change w ≤ (2 * ℓm + if val then 1 else 0) * B + qm ↔
    (if val then if (bw == 1) then ℓw * B + qw else ℓw * B
     else if (bw == 1) then (ℓw + 1) * B else ℓw * B + qw) ≤ m
  rw [hw_eq, hm_eq, packPair_le_iff hqw hqm]
  cases val <;> rcases hbw with h0 | h1
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.zero_ne_one, Nat.add_zero]
    rw [packPair_le_iff hqw hqm]; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_zero]
    rw [show (ℓw + 1) * B = (ℓw + 1) * B + 0 by simp, packPair_le_iff hB hqm]; omega
  · simp only [h0, ↓reduceIte, beq_iff_eq, Nat.zero_ne_one, Nat.add_zero]
    rw [show ℓw * B = ℓw * B + 0 by simp, packPair_le_iff hB hqm]; omega
  · simp only [h1, ↓reduceIte, beq_self_eq_true]; rw [packPair_le_iff hqw hqm]; omega

/-- `condTarget S val` is monotone on `Nat`. -/
theorem condTarget_mono (S : Nat) (val : Bool) {w₁ w₂ : Nat} (h : w₁ ≤ w₂) :
    condTarget S val w₁ ≤ condTarget S val w₂ :=
  (le_packTriple_iff_condTarget_le S val w₁ _).1
    (Nat.le_trans h ((le_packTriple_iff_condTarget_le S val w₂ _).2 (Nat.le_refl _)))

/-- Evaluating `sw` at `packTriple S (m / 2^S) val (m % 2^S)` equals evaluating
`sw.map (condTarget S val)` at `m`. -/
theorem evalAtIdx_packTriple_eq_map (S : Nat) (val : Bool) (f0 : Bool) (sw : List Nat) (m : Nat) :
    evalAtIdx f0 sw (packTriple S (m / 2 ^ S) val (m % 2 ^ S)) =
      evalAtIdx f0 (sw.map (condTarget S val)) m := by
  induction sw generalizing f0 with
  | nil => rfl
  | cons w rest ih =>
    change evalAtIdx (if w ≤ packTriple S (m / 2 ^ S) val (m % 2 ^ S) then !f0 else f0) rest _ =
      evalAtIdx (if condTarget S val w ≤ m then !f0 else f0) (rest.map (condTarget S val)) m
    simp only [le_packTriple_iff_condTarget_le]; exact ih _

/-- Single-pass parity cancellation over a monotone target list: merges adjacent duplicate
targets, folds target `0` into `f0`, drops targets `≥ bound`, and flushes any final odd-parity
pending target `< bound`. -/
def cancelPairwise (bound : Nat) (f0 : Bool) (pending : Option Nat) : List Nat → Bool × List Nat
  | [] => match pending with
    | none => (f0, [])
    | some p => if p = 0 then (!f0, []) else if p < bound then (f0, [p]) else (f0, [])
  | t :: rest => match pending with
    | none => cancelPairwise bound f0 (some t) rest
    | some p =>
      if t = p then cancelPairwise bound f0 none rest
      else if p = 0 then cancelPairwise bound (!f0) (some t) rest
      else if p < bound then let res := cancelPairwise bound f0 (some t) rest; (res.1, p :: res.2)
      else cancelPairwise bound f0 (some t) rest

/-- Exact specification of `cancelPairwise`: strict sortedness, `[1, bound)` range, strict lower
bound propagation, length bound, and exact evaluation on `[0, bound)`. -/
theorem cancelPairwise_spec (bound : Nat) :
    ∀ (ts : List Nat) (f0 : Bool) (pending : Option Nat),
      ts.Pairwise (· ≤ ·) → (∀ p, pending = some p → ∀ t ∈ ts, p ≤ t) →
      let res := cancelPairwise bound f0 pending ts
      res.2.Pairwise (· < ·) ∧ (∀ w ∈ res.2, 1 ≤ w ∧ w < bound) ∧
      (∀ b, (∀ t ∈ ts, b < t) → (∀ p, pending = some p → b < p) → ∀ w ∈ res.2, b < w) ∧
      res.2.length ≤ ts.length + (if pending.isSome then 1 else 0) ∧
      (∀ m, m < bound → evalAtIdx res.1 res.2 m =
        evalAtIdx (match pending with | none => f0 | some p => if p ≤ m then !f0 else f0) ts m)
  | [], f0, none, _, _ =>
    ⟨List.Pairwise.nil, by simp [cancelPairwise], by simp [cancelPairwise], by simp [cancelPairwise], fun _ _ => rfl⟩
  | [], f0, some p, _, _ => by
    unfold cancelPairwise
    by_cases hp0 : p = 0
    · subst hp0; exact ⟨List.Pairwise.nil, by simp, by simp, by simp, fun _ _ => by simp [evalAtIdx]⟩
    · by_cases hpb : p < bound
      · simp only [hp0, hpb, ↓reduceIte]
        exact ⟨by simp, fun w hw => by simp at hw; subst hw; omega,
          fun _ _ hbp w hw => by simp at hw; subst hw; exact hbp w rfl, by simp, fun _ _ => by simp [evalAtIdx]⟩
      · simp only [hp0, hpb, ↓reduceIte]
        exact ⟨List.Pairwise.nil, by simp, by simp, by simp, fun m hm => by simp [evalAtIdx, show ¬ p ≤ m by omega]⟩
  | t :: rest, f0, none, hpair, _ => by
    rcases List.pairwise_cons.1 hpair with ⟨ht, hprest⟩
    have ih := cancelPairwise_spec bound rest f0 (some t) hprest fun _ hp u hu => by
      injection hp with h; subst h; exact ht u hu
    exact ⟨ih.1, ih.2.1, fun b hbt _ w hw => ih.2.2.1 b (fun u hu => hbt u (List.mem_cons_of_mem t hu))
        (fun _ hp => by injection hp with h; subst h; exact hbt t List.mem_cons_self) w hw,
      by simp only [cancelPairwise, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_cons]
         have := ih.2.2.2.1; simp at this; omega,
      fun m hm => by simpa [cancelPairwise, evalAtIdx] using ih.2.2.2.2 m hm⟩
  | t :: rest, f0, some p, hpair, hple => by
    rcases List.pairwise_cons.1 hpair with ⟨ht, hprest⟩
    have hpt : p ≤ t := hple p rfl t List.mem_cons_self; unfold cancelPairwise
    by_cases htp : t = p
    · subst htp; simp only [↓reduceIte]
      have ih := cancelPairwise_spec bound rest f0 none hprest fun _ hp => by cases hp
      exact ⟨ih.1, ih.2.1, fun b hbt _ w hw => ih.2.2.1 b (fun u hu => hbt u (List.mem_cons_of_mem t hu))
          (fun _ hp => by cases hp) w hw,
        by simp only [Option.isSome_some, ↓reduceIte, List.length_cons]; have := ih.2.2.2.1; simp at this; omega,
        fun m hm => by
          rw [ih.2.2.2.2 m hm]; change evalAtIdx f0 rest m = evalAtIdx _ rest m
          by_cases htm : t ≤ m <;> simp [htm]⟩
    · have hplt : p < t := by omega
      by_cases hp0 : p = 0
      · subst hp0; simp only [htp, ↓reduceIte]
        have ih := cancelPairwise_spec bound rest (!f0) (some t) hprest fun _ hp u hu => by
          injection hp with h; subst h; exact ht u hu
        exact ⟨ih.1, ih.2.1, fun _ _ hbp _ _ => absurd (hbp 0 rfl) (by omega),
          by simp only [Option.isSome_some, ↓reduceIte, List.length_cons]; have := ih.2.2.2.1; simp at this; omega,
          fun m hm => by rw [ih.2.2.2.2 m hm]; change evalAtIdx _ rest m = evalAtIdx _ rest m; simp⟩
      · have ih := cancelPairwise_spec bound rest f0 (some t) hprest fun _ hp u hu => by
          injection hp with h; subst h; exact ht u hu
        by_cases hpb : p < bound
        · simp only [htp, hp0, hpb, ↓reduceIte]
          refine ⟨List.pairwise_cons.2 ⟨fun w hw => ih.2.2.1 p (fun u hu => Nat.lt_of_lt_of_le hplt (ht u hu))
              (fun _ hq => by injection hq with h; subst h; exact hplt) w hw, ih.1⟩,
            fun w hw => (List.mem_cons.1 hw).elim (fun h => by subst h; exact ⟨by omega, hpb⟩) (ih.2.1 w),
            fun b hbt hbp w hw => (List.mem_cons.1 hw).elim (fun h => by subst h; exact hbp w rfl)
              (ih.2.2.1 b (fun u hu => hbt u (List.mem_cons_of_mem t hu))
                (fun _ hq => by injection hq with h; subst h; exact hbt t List.mem_cons_self) w),
            by simp only [List.length_cons, Option.isSome_some, ↓reduceIte]; have := ih.2.2.2.1; simp at this; omega,
            fun m hm => ?_⟩
          by_cases hpm : p ≤ m
          · rw [evalAtIdx_cons_le _ p _ hpm, evalAtIdx_not, ih.2.2.2.2 m hm]
            change (!evalAtIdx (if t ≤ m then !f0 else f0) rest m) = evalAtIdx _ rest m
            rw [← evalAtIdx_not]; by_cases htm : t ≤ m <;> simp [hpm, htm]
          · change evalAtIdx (if p ≤ m then !(cancelPairwise bound f0 (some t) rest).1
              else (cancelPairwise bound f0 (some t) rest).1) _ m = evalAtIdx _ rest m
            simp only [hpm, ↓reduceIte]; exact ih.2.2.2.2 m hm
        · simp only [htp, hp0, hpb, ↓reduceIte]
          exact ⟨ih.1, ih.2.1, fun b hbt _ w hw => ih.2.2.1 b (fun u hu => hbt u (List.mem_cons_of_mem t hu))
              (fun _ hq => by injection hq with h; subst h; exact hbt t List.mem_cons_self) w hw,
            by simp only [Option.isSome_some, ↓reduceIte, List.length_cons]; have := ih.2.2.2.1; simp at this; omega,
            fun m hm => by rw [ih.2.2.2.2 m hm]; change evalAtIdx _ rest m = evalAtIdx _ rest m
                           simp [show ¬ p ≤ m by omega]⟩

/-- Repaired single-pass conditioning `CD` (`n + 1 → n` variables) handling both `val = true`
(`f_1`, including `f_1(0..0)` and end-of-switch-list flush) and `val = false` (`f_0` symmetry). -/
def condSLR {n : Nat} (s : SwitchListRep (n + 1)) (v : Fin (n + 1)) (val : Bool) :
    SwitchListRep n :=
  let S := n - (s.order.symm v).val
  let res := cancelPairwise (2 ^ n) s.f0 none (s.switches.map (condTarget S val))
  ⟨removeVarOrder s.order v, res.1, res.2⟩

/-- Exact specification of `condSLR`: validity, non-increasing switch count, and exact semantics
`evalSLR (condSLR s v val) y = evalSLR s (insertBit v val y)`. -/
theorem condSLR_spec {n : Nat} {s : SwitchListRep (n + 1)} (hs : s.Valid)
    (v : Fin (n + 1)) (val : Bool) :
    (condSLR s v val).Valid ∧ (condSLR s v val).switches.length ≤ s.switches.length ∧
    (∀ y : Fin n → Bool, evalSLR (condSLR s v val) y = evalSLR s (insertBit v val y)) := by
  set S := n - (s.order.symm v).val
  have hmono : (s.switches.map (condTarget S val)).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (hs.1.imp fun h => condTarget_mono S val (Nat.le_of_lt h))
  have hcp := cancelPairwise_spec (2 ^ n) (s.switches.map (condTarget S val)) s.f0 none hmono
    fun _ hp => by cases hp
  refine ⟨⟨hcp.1, hcp.2.1⟩, by simpa [condSLR] using hcp.2.2.2.1, fun y => ?_⟩
  unfold evalSLR condSLR; dsimp only
  rw [hcp.2.2.2.2 (vecToNat (removeVarOrder s.order v) y) (vecToNat_lt _ _),
      vecToNat_insertBit s.order v val y, evalAtIdx_packTriple_eq_map]

/-- Multi-variable conditioning `condListSLR` on an arbitrary list of literals `L : List (Lit n)`. -/
def condListSLR : {n : Nat} → SwitchListRep n → List (Lit n) → Option (Σ m : Nat, SwitchListRep m)
  | _, s, [] => some ⟨_, s⟩
  | 0, _, (v, _) :: _ => Fin.elim0 v
  | _ + 1, s, (v, val) :: rest =>
    if (v, !val) ∈ rest then none
    else condListSLR (condSLR s v val) (rest.filterMap fun l =>
      if h : l.1 = v then none else some (dropCoord v l.1 h, l.2))

private theorem evalTerm_dropFilter {m : Nat} (v : Fin (m + 1)) (val : Bool)
    (rest : List (Lit (m + 1))) (hnc : (v, !val) ∉ rest) (y : Fin m → Bool) :
    evalTerm (rest.filterMap fun l =>
        if h : l.1 = v then none else some (dropCoord v l.1 h, l.2)) y =
      evalTerm rest (insertBit v val y) := by
  induction rest with
  | nil => rfl
  | cons l ls ih =>
    have hnc_ls : (v, !val) ∉ ls := fun h => hnc (List.mem_cons_of_mem l h)
    rcases l with ⟨u, p⟩
    by_cases huv : u = v
    · subst huv
      have hp : p = val := by by_contra hne; cases p <;> cases val <;> simp_all
      rw [hp]; simp only [List.filterMap_cons, ↓reduceDIte, evalTerm, List.all_cons, evalLit, insertBit_self]
      rw [show (if val then val else !val) = true by cases val <;> rfl, Bool.true_and]; exact ih hnc_ls
    · simp only [List.filterMap_cons, huv, ↓reduceDIte, evalTerm, List.all_cons, evalLit]
      have hbit : insertBit v val y u = y (dropCoord v u huv) := by
        conv_lhs => rw [← succAbove_dropCoord v u huv]; exact insertBit_succAbove v val y _
      rw [hbit]; exact congrArg (fun b => (if p then _ else !_) && b) (ih hnc_ls)

/-- Exact specification of multi-variable conditioning `condListSLR`. -/
theorem condListSLR_spec :
    ∀ {n : Nat} {s : SwitchListRep n} (_hs : s.Valid) (L : List (Lit n)),
      match condListSLR s L with
      | none => ∀ x, evalTerm L x = false
      | some ⟨_, s'⟩ =>
        s'.Valid ∧ s'.switches.length ≤ s.switches.length ∧
        ((∀ y, evalSLR s' y = true) ↔ (∀ x, evalTerm L x = true → evalSLR s x = true)) ∧
        ((∃ y, evalSLR s' y = true) ↔ (∃ x, evalTerm L x = true ∧ evalSLR s x = true))
  | n, s, hs, [] => by
    have hcl : condListSLR s [] = some ⟨n, s⟩ := by cases n <;> rfl
    rw [hcl]; exact ⟨hs, Nat.le_refl _, ⟨fun h x _ => h x, fun h x => h x rfl⟩,
      ⟨fun ⟨y, hy⟩ => ⟨y, rfl, hy⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩⟩
  | 0, _, _, (v, _) :: _ => Fin.elim0 v
  | m + 1, s, hs, (v, val) :: rest => by
    unfold condListSLR
    by_cases hcon : (v, !val) ∈ rest
    · simp only [hcon, ↓reduceIte]; intro x; unfold evalTerm; rw [List.all_cons, Bool.and_eq_false_iff]
      by_cases hx : evalLit (v, val) x = false
      · exact Or.inl hx
      · right; rw [List.all_eq_false]; refine ⟨(v, !val), hcon, ?_⟩
        cases val <;> cases hxv : x v <;> simp [evalLit, hxv] at hx ⊢
    · simp only [hcon, ↓reduceIte]
      set rest' : List (Lit m) := rest.filterMap fun l =>
        if h : l.1 = v then none else some (dropCoord v l.1 h, l.2)
      have hcd := condSLR_spec hs v val; have ih := condListSLR_spec hcd.1 rest'
      have hterm_ins : ∀ y, evalTerm ((v, val) :: rest) (insertBit v val y) = evalTerm rest' y := fun y => by
        change (evalLit (v, val) (insertBit v val y) && evalTerm rest (insertBit v val y)) = _
        rw [show evalLit (v, val) (insertBit v val y) = true by cases val <;> simp [evalLit],
            Bool.true_and, evalTerm_dropFilter v val rest hcon]
      have hterm_split : ∀ x, evalTerm ((v, val) :: rest) x = true →
          x = insertBit v val (x ∘ v.succAbove) ∧ evalTerm rest' (x ∘ v.succAbove) = true := fun x htx => by
        unfold evalTerm at htx; rw [List.all_cons, Bool.and_eq_true] at htx
        have hxv : x v = val := by cases val <;> cases h : x v <;> simp [evalLit, h] at htx ⊢
        have hx_eq : x = insertBit v val (x ∘ v.succAbove) := by rw [← hxv, insertBit_self_comp_succAbove]
        exact ⟨hx_eq, by rw [evalTerm_dropFilter v val rest hcon, ← hx_eq]; exact htx.2⟩
      cases hres : condListSLR (condSLR s v val) rest' with
      | none =>
        rw [hres] at ih; intro x
        cases htx : evalTerm ((v, val) :: rest) x
        · rfl
        · have h1 := (hterm_split x htx).2; rw [ih (x ∘ v.succAbove)] at h1; cases h1
      | some p =>
        rcases p with ⟨k, s'⟩; rw [hres] at ih
        refine ⟨ih.1, Nat.le_trans ih.2.1 hcd.2.1, ?_, ?_⟩
        · rw [ih.2.2.1]
          exact ⟨fun hall x htx => by
              rcases hterm_split x htx with ⟨he, hr⟩; have := hall _ hr; rwa [hcd.2.2, ← he] at this,
            fun hall y hty => by rw [hcd.2.2]; exact hall (insertBit v val y) (by rwa [hterm_ins])⟩
        · rw [ih.2.2.2]
          exact ⟨fun ⟨y, hty, hsy⟩ => ⟨insertBit v val y, by rwa [hterm_ins], by rwa [← hcd.2.2]⟩,
            fun ⟨x, htx, hsx⟩ => by rcases hterm_split x htx with ⟨he, hr⟩; exact ⟨_, hr, by rwa [hcd.2.2, ← he]⟩⟩

/-- Concrete `decide` witness verifying all three repaired `CD` edge cases: `f_1(0..0)` from
`B_0^0`, end-of-switch-list flush in `B_ℓ^0` (`ℓ > 0`), and `f_0` symmetry (`B_{ℓ-1}^1` & skip). -/
theorem cd_repairs_witness :
    let s1 : SwitchListRep 3 := ⟨Equiv.refl (Fin 3), false, [1, 4]⟩
    let s0 : SwitchListRep 3 := ⟨Equiv.refl (Fin 3), false, [3, 7]⟩
    (condSLR s1 1 true).f0 = true ∧ (condSLR s1 1 true).switches = [2] ∧
    (condSLR s0 1 false).f0 = false ∧ (condSLR s0 1 false).switches = [2] := by
  decide

/-! ## Section 3: Repaired `SFO` & `FO` with Potential Function `Φ` (`Table 1`) -/

/-- Repaired 7-case `(a)–(g)` interval projection for forgetting a single variable at suffix
width `S`, using the repaired splitting criterion `q_a > q_b + 1` in Case `(b)`. -/
def sfoInterval (S : Nat) (iv : Nat × Nat) : List (Nat × Nat) :=
  let B := 2 ^ S
  let ℓa := iv.1 / (2 * B); let ba := (iv.1 / B) % 2 == 1; let qa := iv.1 % B
  let ℓb := iv.2 / (2 * B); let bb := (iv.2 / B) % 2 == 1; let qb := iv.2 % B
  if !ba then if ℓa = ℓb then if !bb then [(ℓa * B + qa, ℓa * B + qb)]
      else if qa > qb + 1 then [(ℓa * B, ℓa * B + qb), (ℓa * B + qa, ℓa * B + (B - 1))]
      else [(ℓa * B, ℓa * B + (B - 1))]
    else if !bb then [(ℓa * B, ℓb * B + qb)] else [(ℓa * B, ℓb * B + (B - 1))]
  else if ℓa = ℓb then [(ℓa * B + qa, ℓa * B + qb)]
    else if !bb then [(ℓa * B + qa, ℓb * B + qb)] else [(ℓa * B + qa, ℓb * B + (B - 1))]

/-- **Refutation of the Published `FO` Splitting Criterion `q > r`:** At `n = 4, i = 2`
(`S = 2, B = 4`), `[2, 5]` has `q = 2 > 1 = r`, yet `[(0, 1), (2, 3)]` merges to `[(0, 3)]`. -/
theorem refute_published_fo_split_criterion :
    let iv := (2, 5); let pubOut : List (Nat × Nat) := [(0, 1), (2, 3)]
    (iv.1 % 4 > iv.2 % 4) ∧ (¬ pubOut.Pairwise (fun p q => p.2 + 1 < q.1)) ∧ sfoInterval 2 iv = [(0, 3)] ∧
    (∀ m : Fin 8, evalIntervalsAt pubOut m.val = evalIntervalsAt (sfoInterval 2 iv) m.val) := by decide

private theorem sfo_one_check {B M u₁ u₂ v₁ v₂ : Nat} (hu : u₂ < B) (hv : v₂ < B) (hvM : v₁ < M)
    (hord : u₁ < v₁ ∨ (u₁ = v₁ ∧ u₂ ≤ v₂)) {P : Nat → Nat → Prop} [∀ x y, Decidable (P x y)]
    (hiff : ∀ ℓm qm, qm < B →
      (((u₁ < ℓm ∨ (u₁ = ℓm ∧ u₂ ≤ qm)) ∧ (ℓm < v₁ ∨ (ℓm = v₁ ∧ qm ≤ v₂))) ↔ P ℓm qm)) :
    (∀ iv ∈ [(u₁ * B + u₂, v₁ * B + v₂)], iv.1 ≤ iv.2 ∧ iv.2 < M * B) ∧
    (∀ m, m < M * B → evalIntervalsAt [(u₁ * B + u₂, v₁ * B + v₂)] m = decide (P (m / B) (m % B))) := by
  have hB : 0 < B := by omega
  have hmul : (v₁ + 1) * B ≤ M * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hvM)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  refine ⟨fun iv hiv => by simp at hiv; subst hiv; exact ⟨(packPair_le_iff hu hv).2 hord, by omega⟩, fun m _ => ?_⟩
  have hqm : m % B < B := Nat.mod_lt m hB
  have hm_eq : m = (m / B) * B + m % B := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m B).symm
  simp only [evalIntervalsAt, List.any_cons, List.any_nil, Bool.or_false]
  apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; conv_lhs => rw [hm_eq]
  rw [packPair_le_iff hu hqm, packPair_le_iff hqm hv]; exact hiff (m / B) (m % B) hqm

/-- Exact semantics and bounds of `sfoInterval S (a, b)`. -/
theorem sfoInterval_spec (S M : Nat) {a b : Nat} (hab : a ≤ b) (hb : b < 2 * M * 2 ^ S) :
    (∀ iv ∈ sfoInterval S (a, b), iv.1 ≤ iv.2 ∧ iv.2 < M * 2 ^ S) ∧
    (∀ m : Nat, m < M * 2 ^ S →
      evalIntervalsAt (sfoInterval S (a, b)) m =
        (decide (a ≤ packTriple S (m / 2 ^ S) false (m % 2 ^ S) ∧
                 packTriple S (m / 2 ^ S) false (m % 2 ^ S) ≤ b) ||
         decide (a ≤ packTriple S (m / 2 ^ S) true (m % 2 ^ S) ∧
                 packTriple S (m / 2 ^ S) true (m % 2 ^ S) ≤ b))) := by
  set B := 2 ^ S; have hB : 0 < B := Nat.two_pow_pos S; have hB1 : B - 1 < B := by omega
  set ℓa := a / (2 * B); set ba := (a / B) % 2; set qa := a % B
  set ℓb := b / (2 * B); set bb := (b / B) % 2; set qb := b % B
  have hqa : qa < B := Nat.mod_lt a hB; have hqb : qb < B := Nat.mod_lt b hB
  have hba : ba = 0 ∨ ba = 1 := by omega
  have hbb : bb = 0 ∨ bb = 1 := by omega
  have hdecomp : ∀ x, x = (2 * (x / (2 * B)) + (x / B) % 2) * B + x % B := fun x => by
    have h2 : x / B / 2 = x / (2 * B) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm B 2]
    rw [← h2, Nat.div_add_mod (x / B) 2, Nat.mul_comm _ B, Nat.div_add_mod]
  have ha_eq : a = (2 * ℓa + ba) * B + qa := hdecomp a
  have hb_eq : b = (2 * ℓb + bb) * B + qb := hdecomp b
  have hab_lex : 2 * ℓa + ba < 2 * ℓb + bb ∨ (2 * ℓa + ba = 2 * ℓb + bb ∧ qa ≤ qb) := by
    rw [ha_eq, hb_eq] at hab; exact (packPair_le_iff hqa hqb).1 hab
  have hℓb_lt : ℓb < M := by
    have := Nat.mul_le_mul_right B (show 2 * ℓb ≤ 2 * ℓb + bb by omega)
    have : 2 * ℓb < 2 * M := Nat.lt_of_mul_lt_mul_right (by omega : (2 * ℓb) * B < (2 * M) * B); omega
  let P : Nat → Nat → Prop := fun ℓm qm =>
    ((2 * ℓa + ba < 2 * ℓm ∨ (2 * ℓa + ba = 2 * ℓm ∧ qa ≤ qm)) ∧
     (2 * ℓm < 2 * ℓb + bb ∨ (2 * ℓm = 2 * ℓb + bb ∧ qm ≤ qb))) ∨
    ((2 * ℓa + ba < 2 * ℓm + 1 ∨ (2 * ℓa + ba = 2 * ℓm + 1 ∧ qa ≤ qm)) ∧
     (2 * ℓm + 1 < 2 * ℓb + bb ∨ (2 * ℓm + 1 = 2 * ℓb + bb ∧ qm ≤ qb)))
  have hsem : ∀ m : Nat,
      (decide (a ≤ packTriple S (m / B) false (m % B) ∧ packTriple S (m / B) false (m % B) ≤ b) ||
       decide (a ≤ packTriple S (m / B) true (m % B) ∧ packTriple S (m / B) true (m % B) ≤ b)) =
      decide (P (m / B) (m % B)) := fun m => by
    have hqm : m % B < B := Nat.mod_lt m hB; apply Bool.eq_iff_iff.2
    simp only [P, Bool.or_eq_true, decide_eq_true_eq, packTriple, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [ha_eq, hb_eq, packPair_le_iff hqa hqm, packPair_le_iff hqm hqb,
        packPair_le_iff hqa hqm, packPair_le_iff hqm hqb]
  suffices h : (∀ iv ∈ sfoInterval S (a, b), iv.1 ≤ iv.2 ∧ iv.2 < M * B) ∧
      (∀ m, m < M * B → evalIntervalsAt (sfoInterval S (a, b)) m = decide (P (m / B) (m % B))) by
    exact ⟨h.1, fun m hm => (h.2 m hm).trans (hsem m).symm⟩
  have hout : sfoInterval S (a, b) = if !(ba == 1) then
      if ℓa = ℓb then if !(bb == 1) then [(ℓa * B + qa, ℓa * B + qb)]
        else if qa > qb + 1 then [(ℓa * B, ℓa * B + qb), (ℓa * B + qa, ℓa * B + (B - 1))]
        else [(ℓa * B, ℓa * B + (B - 1))]
      else if !(bb == 1) then [(ℓa * B, ℓb * B + qb)] else [(ℓa * B, ℓb * B + (B - 1))]
    else if ℓa = ℓb then [(ℓa * B + qa, ℓa * B + qb)]
      else if !(bb == 1) then [(ℓa * B + qa, ℓb * B + qb)] else [(ℓa * B + qa, ℓb * B + (B - 1))] := rfl
  rw [hout]; have h01 : (0 == 1) = false := rfl; have h11 : (1 == 1) = true := rfl
  have h0z : ∀ x, x * B = x * B + 0 := fun _ => (Nat.add_zero _).symm
  let one {u₁ u₂ v₂ : Nat} (hu : u₂ < B) (hv : v₂ < B) (ho : u₁ < ℓb ∨ (u₁ = ℓb ∧ u₂ ≤ v₂))
      (hi : ∀ ℓm qm, qm < B → (((u₁ < ℓm ∨ (u₁ = ℓm ∧ u₂ ≤ qm)) ∧ (ℓm < ℓb ∨ (ℓm = ℓb ∧ qm ≤ v₂))) ↔ P ℓm qm)) :=
    sfo_one_check (M := M) hu hv hℓb_lt ho hi
  rcases hba with hba0 | hba1 <;> rcases hbb with hbb0 | hbb1
  · simp only [hba0, hbb0, h01, Bool.not_false, ↓reduceIte]; by_cases heq : ℓa = ℓb
    · simp only [heq, ↓reduceIte]; exact one hqa hqb (Or.inr ⟨rfl, by omega⟩) (fun _ _ _ => by dsimp [P]; omega)
    · simp only [heq, ↓reduceIte]; rw [h0z ℓa]; exact one hB hqb (Or.inl (by omega)) (fun _ _ _ => by dsimp [P]; omega)
  · simp only [hba0, hbb1, h01, h11, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    by_cases heq : ℓa = ℓb
    · simp only [heq, ↓reduceIte]; by_cases hsp : qa > qb + 1
      · simp only [hsp, ↓reduceIte]
        have hmul := Nat.mul_le_mul_right B (show ℓb + 1 ≤ M by omega); rw [Nat.add_mul, Nat.one_mul] at hmul
        refine ⟨fun iv hiv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hiv
            rcases hiv with rfl | rfl <;> exact ⟨by omega, by omega⟩, fun m _ => ?_⟩
        have hqm : m % B < B := Nat.mod_lt m hB
        have hm_eq : m = (m / B) * B + m % B := by rw [Nat.mul_comm]; exact (Nat.div_add_mod m B).symm
        simp only [evalIntervalsAt, List.any_cons, List.any_nil, Bool.or_false]
        apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, P]
        have h0 : (ℓb * B ≤ m) = (ℓb * B + 0 ≤ m) := by simp
        conv_lhs => rw [h0, hm_eq]
        rw [packPair_le_iff hB hqm, packPair_le_iff hqm hqb, packPair_le_iff hqa hqm, packPair_le_iff hqm hB1]; omega
      · simp only [hsp, ↓reduceIte]; rw [h0z ℓb]
        exact one hB hB1 (Or.inr ⟨rfl, by omega⟩) (fun _ _ _ => by dsimp [P]; omega)
    · simp only [heq, ↓reduceIte]; rw [h0z ℓa]; exact one hB hB1 (Or.inl (by omega)) (fun _ _ _ => by dsimp [P]; omega)
  · have hne : ℓa ≠ ℓb := by omega
    simp only [hba1, hbb0, h01, h11, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, hne]
    exact one hqa hqb (Or.inl (by omega)) (fun _ _ _ => by dsimp [P]; omega)
  · simp only [hba1, hbb1, h11, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; by_cases heq : ℓa = ℓb
    · simp only [heq, ↓reduceIte]; exact one hqa hqb (Or.inr ⟨rfl, by omega⟩) (fun _ _ _ => by dsimp [P]; omega)
    · simp only [heq, ↓reduceIte]; exact one hqa hB1 (Or.inl (by omega)) (fun _ _ _ => by dsimp [P]; omega)

/-- Inserts an interval into a start-sorted list of intervals (`a₁ ≤ a₂`). -/
def insertInterval (iv : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertInterval iv t

/-- Sorts a list of intervals by non-decreasing left endpoint. -/
def sortIntervals : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | h :: t => insertInterval h (sortIntervals t)

/-- Sweep-merges a start-sorted list of intervals, uniting overlapping AND adjacent intervals (`u ≤ prev.2 + 1`). -/
def mergeSortedIntervals : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | iv :: rest =>
    let rec go (cur : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
      | [] => [cur]
      | nxt :: t => if nxt.1 ≤ cur.2 + 1 then go (cur.1, max cur.2 nxt.2) t else cur :: go nxt t
    go iv rest

/-- Canonical interval consolidation: sorts and merges overlapping or adjacent intervals (`u ≤ prev.2 + 1`). -/
def consolidateIntervals (L : List (Nat × Nat)) : List (Nat × Nat) := mergeSortedIntervals (sortIntervals L)

/-- Protection predicate at suffix width `S`: `a % 2^S = 0 ∨ b % 2^S = 2^S - 1`. -/
def protectedAt (S : Nat) (iv : Nat × Nat) : Bool := decide (iv.1 % 2 ^ S = 0 ∨ iv.2 % 2 ^ S = 2 ^ S - 1)

/-- Potential contribution of one interval at suffix width `S`: `1` if protected, `2` otherwise. -/
def ivPot (S : Nat) (iv : Nat × Nat) : Nat := if protectedAt S iv then 1 else 2

/-- Potential function `Φ(S, L) = |L| + |unprotected_S(L)|`. -/
def potentialPhi (S : Nat) (L : List (Nat × Nat)) : Nat := L.length + (L.filter fun iv => !protectedAt S iv).length

/-- `potentialPhi S L = (L.map (ivPot S)).sum`. -/
theorem potentialPhi_eq_sum (S : Nat) :
    ∀ L : List (Nat × Nat), potentialPhi S L = (L.map (ivPot S)).sum
  | [] => rfl
  | iv :: rest => by
    have ih := potentialPhi_eq_sum S rest
    unfold potentialPhi ivPot at ih ⊢; cases h : protectedAt S iv <;> simp [h] at ih ⊢ <;> omega

/-- `L.length ≤ potentialPhi S L ≤ 2 * L.length`. -/
theorem length_le_potentialPhi_le_two (S : Nat) (L : List (Nat × Nat)) :
    L.length ≤ potentialPhi S L ∧ potentialPhi S L ≤ 2 * L.length := by
  unfold potentialPhi; have := List.length_filter_le (fun iv => !protectedAt S iv) L; omega

private theorem potentialPhi_cons (S : Nat) (iv : Nat × Nat) (L : List (Nat × Nat)) :
    potentialPhi S (iv :: L) = ivPot S iv + potentialPhi S L := by
  rw [potentialPhi_eq_sum, List.map_cons, List.sum_cons, ← potentialPhi_eq_sum]

/-- Monotonicity of `protectedAt` under decreasing suffix width `S₂ ≤ S₁`. -/
theorem protectedAt_mono {S₁ S₂ : Nat} (hle : S₂ ≤ S₁) (iv : Nat × Nat)
    (hp : protectedAt S₁ iv = true) : protectedAt S₂ iv = true := by
  unfold protectedAt at hp ⊢; rw [decide_eq_true_eq] at hp ⊢
  rcases Nat.pow_dvd_pow 2 hle with ⟨k, hk⟩; have hpos2 : 0 < 2 ^ S₂ := Nat.two_pow_pos S₂
  rcases hp with h0 | h1
  · exact Or.inl (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨k, hk⟩ (Nat.dvd_of_mod_eq_zero h0)))
  · right
    have hdvd : 2 ^ S₁ ∣ iv.2 + 1 := ⟨iv.2 / 2 ^ S₁ + 1, by
      have := Nat.div_add_mod iv.2 (2 ^ S₁); have := Nat.two_pow_pos S₁; rw [Nat.mul_add, Nat.mul_one]; omega⟩
    rcases Nat.dvd_trans ⟨k, hk⟩ hdvd with ⟨q, hq⟩
    have hq1 : 2 ^ S₂ * q = 2 ^ S₂ * (q - 1) + 2 ^ S₂ := by
      cases q with | zero => simp at hq | succ _ => simp [Nat.mul_add]
    rw [show iv.2 = 2 ^ S₂ * (q - 1) + (2 ^ S₂ - 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- `potentialPhi` is non-increasing as suffix width decreases (`S₂ ≤ S₁`). -/
theorem potentialPhi_mono_width {S₁ S₂ : Nat} (hle : S₂ ≤ S₁) (L : List (Nat × Nat)) :
    potentialPhi S₂ L ≤ potentialPhi S₁ L := by
  induction L with
  | nil => simp [potentialPhi]
  | cons iv rest ih =>
    rw [potentialPhi_cons, potentialPhi_cons]
    have : ivPot S₂ iv ≤ ivPot S₁ iv := by
      unfold ivPot; cases hp : protectedAt S₁ iv
      · cases protectedAt S₂ iv <;> simp
      · rw [protectedAt_mono hle iv hp]
    omega

/-- `sfoInterval S` does not increase single-interval potential `ivPot S`. -/
theorem potentialPhi_sfoInterval_le (S : Nat) (iv : Nat × Nat) :
    potentialPhi S (sfoInterval S iv) ≤ ivPot S iv := by
  rw [potentialPhi_eq_sum]; set B := 2 ^ S; have hB : 0 < B := Nat.two_pow_pos S
  have hmodq : ∀ ℓ q : Nat, q < B → (ℓ * B + q) % B = q := fun _ _ hq => by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have h1 : ∀ p, ([p].map (ivPot S)).sum = ivPot S p := fun _ => by simp
  have hle1 : ∀ p, ivPot S p = 1 → ([p].map (ivPot S)).sum ≤ ivPot S iv := fun p hp => by
    rw [h1, hp]; unfold ivPot; split <;> omega
  have hprot0 : ∀ ℓ u, ivPot S (ℓ * B, u) = 1 := fun _ _ => by unfold ivPot protectedAt; simp [B, Nat.mul_mod_left]
  have hprot1 : ∀ u ℓ, ivPot S (u, ℓ * B + (B - 1)) = 1 := fun _ ℓ => by
    unfold ivPot protectedAt; simp [B, hmodq ℓ (B - 1) (by omega)]
  have hqa : iv.1 % B < B := Nat.mod_lt iv.1 hB; have hqb : iv.2 % B < B := Nat.mod_lt iv.2 hB
  unfold sfoInterval; dsimp only
  split
  · split
    · split
      · rw [h1]; unfold ivPot protectedAt; rw [hmodq _ _ hqa, hmodq _ _ hqb]
      · split
        · rename_i hsp; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          rw [hprot0, hprot1]
          have : protectedAt S iv = false := by unfold protectedAt; rw [decide_eq_false_iff_not]; omega
          simp [ivPot, this]
        · exact hle1 _ (hprot0 _ _)
    · split <;> exact hle1 _ (hprot0 _ _)
  · split
    · rw [h1]; unfold ivPot protectedAt; rw [hmodq _ _ hqa, hmodq _ _ hqb]
    · split
      · rw [h1]; unfold ivPot protectedAt; rw [hmodq _ _ hqa, hmodq _ _ hqb]
      · exact hle1 _ (hprot1 _ _)

/-- `L.flatMap (sfoInterval S)` does not increase `potentialPhi S`. -/
theorem potentialPhi_flatMap_sfoInterval_le (S : Nat) :
    ∀ L : List (Nat × Nat), potentialPhi S (L.flatMap (sfoInterval S)) ≤ potentialPhi S L
  | [] => by simp [potentialPhi]
  | iv :: rest => by
    rw [List.flatMap_cons, potentialPhi_eq_sum, List.map_append, List.sum_append,
        ← potentialPhi_eq_sum, ← potentialPhi_eq_sum, potentialPhi_cons]
    have := potentialPhi_sfoInterval_le S iv; have := potentialPhi_flatMap_sfoInterval_le S rest; omega

private theorem insertInterval_spec (iv : Nat × Nat) :
    ∀ L : List (Nat × Nat), L.Pairwise (fun p q => p.1 ≤ q.1) →
      (insertInterval iv L).Pairwise (fun p q => p.1 ≤ q.1) ∧
      (∀ x, x ∈ insertInterval iv L ↔ x = iv ∨ x ∈ L) ∧
      (insertInterval iv L).length = L.length + 1 ∧
      ∀ S, potentialPhi S (insertInterval iv L) = ivPot S iv + potentialPhi S L
  | [], _ => ⟨by simp [insertInterval], by simp [insertInterval], by simp [insertInterval],
      fun S => by rw [insertInterval, potentialPhi_cons]⟩
  | h :: t, hp => by
    rcases List.pairwise_cons.1 hp with ⟨hh, hpt⟩; unfold insertInterval
    by_cases hle : iv.1 ≤ h.1
    · simp only [hle, ↓reduceIte]
      exact ⟨List.pairwise_cons.2 ⟨fun x hx => (List.mem_cons.1 hx).elim
          (fun e => by subst e; exact hle) (fun ht => Nat.le_trans hle (hh x ht)), hp⟩,
        fun _ => by simp, by simp, fun S => potentialPhi_cons S iv (h :: t)⟩
    · simp only [hle, ↓reduceIte]; have ih := insertInterval_spec iv t hpt
      exact ⟨List.pairwise_cons.2 ⟨fun x hx => ((ih.2.1 x).1 hx).elim (fun e => by subst e; omega) (hh x), ih.1⟩,
        fun _ => by simp [ih.2.1, or_left_comm], by simp [ih.2.2.1],
        fun S => by rw [potentialPhi_cons, ih.2.2.2 S, potentialPhi_cons]; omega⟩

private theorem sortIntervals_spec :
    ∀ L : List (Nat × Nat),
      (sortIntervals L).Pairwise (fun p q => p.1 ≤ q.1) ∧ (∀ x, x ∈ sortIntervals L ↔ x ∈ L) ∧
      (sortIntervals L).length = L.length ∧ ∀ S, potentialPhi S (sortIntervals L) = potentialPhi S L
  | [] => ⟨List.Pairwise.nil, by simp [sortIntervals], rfl, fun _ => rfl⟩
  | h :: t => by
    have ih := sortIntervals_spec t; have hins := insertInterval_spec h (sortIntervals t) ih.1
    exact ⟨hins.1, fun _ => by simp [sortIntervals, hins.2.1, ih.2.1],
      by simp [sortIntervals, hins.2.2.1, ih.2.2.1],
      fun S => by unfold sortIntervals; rw [hins.2.2.2 S, ih.2.2.2 S, potentialPhi_cons]⟩

private theorem mergeSortedIntervals_go_spec :
    ∀ (rest : List (Nat × Nat)) (cur : Nat × Nat),
      let out := mergeSortedIntervals.go cur rest
      out.length ≤ rest.length + 1 ∧
      (∀ S, potentialPhi S out ≤ ivPot S cur + potentialPhi S rest) ∧
      ∀ bound, cur.1 ≤ cur.2 ∧ cur.2 < bound → (∀ iv ∈ rest, iv.1 ≤ iv.2 ∧ iv.2 < bound) →
        (cur :: rest).Pairwise (fun p q => p.1 ≤ q.1) →
        (∀ iv ∈ out, iv.1 ≤ iv.2 ∧ iv.2 < bound) ∧ out.Pairwise (fun p q => p.2 + 1 < q.1) ∧
        (∀ iv ∈ out, cur.1 ≤ iv.1) ∧
        (∀ m, evalIntervalsAt out m = (decide (cur.1 ≤ m ∧ m ≤ cur.2) || evalIntervalsAt rest m))
  | [], cur =>
    ⟨by simp [mergeSortedIntervals.go],
      fun S => by rw [mergeSortedIntervals.go, potentialPhi_cons],
      fun _ hcur _ _ =>
        ⟨fun iv hiv => by simp [mergeSortedIntervals.go] at hiv; subst hiv; exact hcur,
          by simp [mergeSortedIntervals.go],
          fun iv hiv => by simp [mergeSortedIntervals.go] at hiv; subst hiv; exact Nat.le_refl _,
          fun _ => by simp [mergeSortedIntervals.go, evalIntervalsAt]⟩⟩
  | nxt :: t, cur => by
    unfold mergeSortedIntervals.go
    by_cases hmerge : nxt.1 ≤ cur.2 + 1
    · simp only [hmerge, ↓reduceIte]; have ih := mergeSortedIntervals_go_spec t (cur.1, max cur.2 nxt.2)
      refine ⟨by have := ih.1; simp only [List.length_cons]; omega, fun S => ?_, fun bound hcur hbd hp => ?_⟩
      · have := ih.2.1 S; have : ivPot S (cur.1, max cur.2 nxt.2) ≤ 2 := by unfold ivPot; split <;> omega
        have : 1 ≤ ivPot S cur := by unfold ivPot; split <;> omega
        have : 1 ≤ ivPot S nxt := by unfold ivPot; split <;> omega
        rw [potentialPhi_cons]; omega
      · rcases List.pairwise_cons.1 hp with ⟨hcur_le, hprest⟩; rcases List.pairwise_cons.1 hprest with ⟨_, hpt⟩
        have hnxt := hbd nxt List.mem_cons_self; have hcur_nxt : cur.1 ≤ nxt.1 := hcur_le nxt List.mem_cons_self
        have hv := ih.2.2 bound ⟨by omega, by omega⟩ (fun iv hiv => hbd iv (List.mem_cons_of_mem nxt hiv))
          (List.pairwise_cons.2 ⟨fun x hx => hcur_le x (List.mem_cons_of_mem nxt hx), hpt⟩)
        exact ⟨hv.1, hv.2.1, hv.2.2.1, fun m => by
          rw [hv.2.2.2 m]; simp only [evalIntervalsAt, List.any_cons]
          cases t.any (fun iv => decide (iv.1 ≤ m ∧ m ≤ iv.2))
          · simp only [Bool.or_false]; apply Bool.eq_iff_iff.2
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          · simp only [Bool.or_true]⟩
    · simp only [hmerge, ↓reduceIte]; have ih := mergeSortedIntervals_go_spec t nxt
      refine ⟨by have := ih.1; simp only [List.length_cons]; omega, fun S => ?_, fun bound hcur hbd hp => ?_⟩
      · have := ih.2.1 S; rw [potentialPhi_cons, potentialPhi_cons]; omega
      · rcases List.pairwise_cons.1 hp with ⟨hcur_le, hprest⟩
        have hnxt := hbd nxt List.mem_cons_self; have hcur_nxt : cur.1 ≤ nxt.1 := hcur_le nxt List.mem_cons_self
        have hv := ih.2.2 bound hnxt (fun iv hiv => hbd iv (List.mem_cons_of_mem nxt hiv)) hprest
        exact ⟨fun iv hiv => (List.mem_cons.1 hiv).elim (fun e => by subst e; exact hcur) (hv.1 iv),
          List.pairwise_cons.2 ⟨fun iv hiv => by have := hv.2.2.1 iv hiv; omega, hv.2.1⟩,
          fun iv hiv => (List.mem_cons.1 hiv).elim (fun e => by subst e; exact Nat.le_refl _)
            (fun hr => Nat.le_trans hcur_nxt (hv.2.2.1 iv hr)),
          fun m => by
            simp only [evalIntervalsAt, List.any_cons]; have := hv.2.2.2 m
            simp only [evalIntervalsAt, List.any_cons] at this; rw [this]⟩

/-- Unconditional length and potential non-increase for `consolidateIntervals`. -/
theorem consolidateIntervals_len_phi_le (L : List (Nat × Nat)) :
    (consolidateIntervals L).length ≤ L.length ∧
    ∀ S, potentialPhi S (consolidateIntervals L) ≤ potentialPhi S L := by
  have hs := sortIntervals_spec L; unfold consolidateIntervals
  cases hL : sortIntervals L with
  | nil => exact ⟨by simp [mergeSortedIntervals], fun _ => by simp [mergeSortedIntervals, potentialPhi]⟩
  | cons cur rest =>
    have hgo := mergeSortedIntervals_go_spec rest cur
    have hlen : rest.length + 1 = L.length := by rw [← hs.2.2.1, hL]; simp
    exact ⟨by have := hgo.1; simp only [mergeSortedIntervals]; omega,
      fun S => by rw [← hs.2.2.2 S, hL, potentialPhi_cons]; exact hgo.2.1 S⟩

/-- Exact specification of `consolidateIntervals`: canonical validity, length/potential bounds,
and exact evaluation preservation. -/
theorem consolidateIntervals_spec (bound : Nat) (L : List (Nat × Nat))
    (hbd : ∀ iv ∈ L, iv.1 ≤ iv.2 ∧ iv.2 < bound) :
    (∀ iv ∈ consolidateIntervals L, iv.1 ≤ iv.2 ∧ iv.2 < bound) ∧
    (consolidateIntervals L).Pairwise (fun p q => p.2 + 1 < q.1) ∧
    (consolidateIntervals L).length ≤ L.length ∧
    (∀ S, potentialPhi S (consolidateIntervals L) ≤ potentialPhi S L) ∧
    (∀ m, evalIntervalsAt (consolidateIntervals L) m = evalIntervalsAt L m) := by
  have hs := sortIntervals_spec L; have hlp := consolidateIntervals_len_phi_le L
  have hev_sort : ∀ m, evalIntervalsAt (sortIntervals L) m = evalIntervalsAt L m := fun m => by
    apply Bool.eq_iff_iff.2; simp only [evalIntervalsAt, List.any_eq_true]
    exact ⟨fun ⟨iv, hiv, h⟩ => ⟨iv, (hs.2.1 iv).1 hiv, h⟩, fun ⟨iv, hiv, h⟩ => ⟨iv, (hs.2.1 iv).2 hiv, h⟩⟩
  unfold consolidateIntervals at hlp ⊢
  cases hL : sortIntervals L with
  | nil =>
    exact ⟨by simp [mergeSortedIntervals], by simp [mergeSortedIntervals], by rw [hL] at hlp; exact hlp.1,
      by rw [hL] at hlp; exact hlp.2, fun m => by rw [← hev_sort m, hL]; rfl⟩
  | cons cur rest =>
    rw [hL] at hlp
    have hbd' : ∀ iv ∈ cur :: rest, iv.1 ≤ iv.2 ∧ iv.2 < bound := fun iv hiv =>
      hbd iv ((hs.2.1 iv).1 (by rw [hL]; exact hiv))
    have hv := (mergeSortedIntervals_go_spec rest cur).2.2 bound (hbd' cur List.mem_cons_self)
      (fun iv hiv => hbd' iv (List.mem_cons_of_mem cur hiv)) (by rw [← hL]; exact hs.1)
    exact ⟨hv.1, hv.2.1, hlp.1, hlp.2, fun m => by rw [← hev_sort m, hL]; exact hv.2.2.2 m⟩

/-- Single-variable existential forgetting `SFO` (`Table 1`): projects `n + 1 → n` variables. -/
def sfoSLR {n : Nat} (s : SwitchListRep (n + 1)) (v : Fin (n + 1)) : SwitchListRep n :=
  let S := n - (s.order.symm v).val
  irToSLR ⟨removeVarOrder s.order v,
    consolidateIntervals ((slrToIR s).intervals.flatMap (sfoInterval S))⟩

/-- Exact specification of `sfoSLR`: validity, potential non-increase, `≤ 2 * |I_0|` intervals,
and exact `∃ x_v` semantics. -/
theorem sfoSLR_spec {n : Nat} {s : SwitchListRep (n + 1)} (hs : s.Valid) (v : Fin (n + 1)) :
    let S := n - (s.order.symm v).val
    (sfoSLR s v).Valid ∧
    potentialPhi S (slrToIR (sfoSLR s v)).intervals ≤ potentialPhi S (slrToIR s).intervals ∧
    (slrToIR (sfoSLR s v)).intervals.length ≤ 2 * (slrToIR s).intervals.length ∧
    (∀ y : Fin n → Bool,
      evalSLR (sfoSLR s v) y = (evalSLR s (insertBit v false y) || evalSLR s (insertBit v true y))) := by
  set S := n - (s.order.symm v).val; set M := 2 ^ (s.order.symm v).val
  have hpow : M * 2 ^ S = 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 * M * 2 ^ S = 2 ^ (n + 1) := by rw [Nat.mul_assoc, hpow, Nat.pow_succ]; ring
  have hir := slrToIR_valid hs
  have hfm_bd : ∀ iv ∈ (slrToIR s).intervals.flatMap (sfoInterval S), iv.1 ≤ iv.2 ∧ iv.2 < 2 ^ n := fun iv hiv => by
    rcases List.mem_flatMap.1 hiv with ⟨p, hp, hivp⟩; have hpbd := hir.1 p hp
    have hsp := (sfoInterval_spec S M hpbd.1 (by rw [hpow2]; exact hpbd.2)).1 iv hivp; rwa [hpow] at hsp
  have hcons := consolidateIntervals_spec (2 ^ n) _ hfm_bd
  let ir' : IntervalRep n :=
    ⟨removeVarOrder s.order v, consolidateIntervals ((slrToIR s).intervals.flatMap (sfoInterval S))⟩
  have hir' : ir'.Valid := ⟨hcons.1, hcons.2.1⟩
  have hpot : potentialPhi S (slrToIR (sfoSLR s v)).intervals ≤ potentialPhi S (slrToIR s).intervals := by
    change potentialPhi S (slrToIR (irToSLR ir')).intervals ≤ _; rw [slrToIR_irToSLR hir']
    exact Nat.le_trans (hcons.2.2.2.1 S) (potentialPhi_flatMap_sfoInterval_le S (slrToIR s).intervals)
  have hlen := Nat.le_trans (length_le_potentialPhi_le_two S _).1
    (Nat.le_trans hpot (length_le_potentialPhi_le_two S _).2)
  refine ⟨irToSLR_valid hir', hpot, hlen, fun y => ?_⟩
  change evalSLR (irToSLR ir') y = _; rw [evalSLR_irToSLR hir' y]; unfold evalIR; dsimp only [ir']
  rw [hcons.2.2.2.2]; set m := vecToNat (removeVarOrder s.order v) y
  have hm : m < M * 2 ^ S := by rw [hpow]; exact vecToNat_lt _ _
  rw [← evalIR_slrToIR hs (insertBit v false y), ← evalIR_slrToIR hs (insertBit v true y)]
  unfold evalIR; change _ = (evalIntervalsAt _ (vecToNat s.order _) || evalIntervalsAt _ (vecToNat s.order _))
  rw [vecToNat_insertBit s.order v false y, vecToNat_insertBit s.order v true y]
  apply Bool.eq_iff_iff.2; simp only [evalIntervalsAt, List.any_flatMap, List.any_eq_true, Bool.or_eq_true]
  have hsp_of : ∀ iv ∈ (slrToIR s).intervals, evalIntervalsAt (sfoInterval S iv) m = _ := fun iv hiv =>
    (sfoInterval_spec S M (hir.1 iv hiv).1 (by rw [hpow2]; exact (hir.1 iv hiv).2)).2 m hm
  exact ⟨fun ⟨iv, hiv, h⟩ => by
      have h' : evalIntervalsAt (sfoInterval S iv) m = true := List.any_eq_true.2 h
      rw [hsp_of iv hiv, Bool.or_eq_true] at h'
      exact h'.elim (fun h0 => Or.inl ⟨iv, hiv, h0⟩) (fun h1 => Or.inr ⟨iv, hiv, h1⟩),
    fun h => by
      rcases h with ⟨iv, hiv, h0⟩ | ⟨iv, hiv, h1⟩
      · have hs' := hsp_of iv hiv; unfold evalIntervalsAt at hs'
        exact ⟨iv, hiv, List.any_eq_true.1 (by rw [hs', h0]; rfl)⟩
      · have hs' := hsp_of iv hiv; unfold evalIntervalsAt at hs'
        exact ⟨iv, hiv, List.any_eq_true.1 (by rw [hs', h1, Bool.or_true])⟩⟩

/-- Deferred-consolidation interval sequence for MSB-to-LSB `FO` over decreasing suffix widths. -/
def foIntervalsDeferredRaw (widths : List Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  widths.foldl (fun acc S => acc.flatMap (sfoInterval S)) L

/-- Per-step-consolidation interval sequence for MSB-to-LSB `FO` over decreasing suffix widths. -/
def foIntervalsPerStep (widths : List Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  widths.foldl (fun acc S => consolidateIntervals (acc.flatMap (sfoInterval S))) L

/-- Both per-step and deferred MSB-to-LSB interval forgetting preserve `potentialPhi` and yield
at most `2 * L.length` intervals whenever `widths` is non-increasing (`widths.Pairwise (· ≥ ·)`). -/
theorem foIntervals_potential_and_two_m_bound (widths : List Nat) (L : List (Nat × Nat))
    (hpw : widths.Pairwise (· ≥ ·)) :
    (foIntervalsPerStep widths L).length ≤ 2 * L.length ∧
    (consolidateIntervals (foIntervalsDeferredRaw widths L)).length ≤ 2 * L.length := by
  have hfold : ∀ (step : List (Nat × Nat) → Nat → List (Nat × Nat)),
      (∀ S acc, potentialPhi S (step acc S) ≤ potentialPhi S acc) →
      ∀ (ws : List Nat) (S_top : Nat) (acc : List (Nat × Nat)),
      ws.Pairwise (· ≥ ·) → (∀ S ∈ ws, S ≤ S_top) → (ws.foldl step acc).length ≤ potentialPhi S_top acc := by
    intro step hstep ws; induction ws with
    | nil => intro S_top acc _ _; exact (length_le_potentialPhi_le_two S_top acc).1
    | cons S rest ih =>
      intro S_top acc hp hle; rcases List.pairwise_cons.1 hp with ⟨hS, hprest⟩
      simpa using Nat.le_trans (ih S (step acc S) hprest hS)
        (Nat.le_trans (hstep S acc) (potentialPhi_mono_width (hle S List.mem_cons_self) acc))
  cases widths with
  | nil => have := (consolidateIntervals_len_phi_le L).1; simp [foIntervalsPerStep, foIntervalsDeferredRaw]; omega
  | cons S rest =>
    have hle : ∀ u ∈ S :: rest, u ≤ S := fun u hu =>
      (List.mem_cons.1 hu).elim (fun e => by subst e; exact Nat.le_refl _) ((List.pairwise_cons.1 hpw).1 u)
    have h1 := hfold (fun acc s => consolidateIntervals (acc.flatMap (sfoInterval s)))
      (fun s acc => Nat.le_trans ((consolidateIntervals_len_phi_le _).2 s) (potentialPhi_flatMap_sfoInterval_le s acc))
      (S :: rest) S L hpw hle
    have h2 := hfold (fun acc s => acc.flatMap (sfoInterval s))
      (fun s acc => potentialPhi_flatMap_sfoInterval_le s acc) (S :: rest) S L hpw hle
    have h3 := (consolidateIntervals_len_phi_le (foIntervalsDeferredRaw (S :: rest) L)).1
    have h4 := (length_le_potentialPhi_le_two S L).2
    exact ⟨by simpa [foIntervalsPerStep] using Nat.le_trans h1 h4,
      by simpa [foIntervalsDeferredRaw] using Nat.le_trans h3 (Nat.le_trans h2 h4)⟩

/-- Result of subset forgetting `foSLR`: remaining dimension `rem`, valid SLR `rep`, and
coordinate embedding `keep : Fin rem → Fin n` onto the unforgotten variables. -/
structure FOResult (n : Nat) where
  rem : Nat
  rep : SwitchListRep rem
  keep : Fin rem → Fin n

/-- Picks the most significant (minimum-rank) variable in `V : Finset (Fin n)` under `π`. -/
def minRankVar {n : Nat} (π : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (hV : V.Nonempty) : Fin n :=
  π ((V.image π.symm).min' (hV.image _))

/-- `minRankVar π V hV` belongs to `V` and minimizes `(π.symm ·).val` over `V`. -/
theorem minRankVar_spec {n : Nat} (π : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (hV : V.Nonempty) :
    minRankVar π V hV ∈ V ∧ ∀ u ∈ V, (π.symm (minRankVar π V hV)).val ≤ (π.symm u).val := by
  classical
  rcases Finset.mem_image.1 (Finset.min'_mem (V.image π.symm) (hV.image _)) with ⟨w, hw, hw_eq⟩
  refine ⟨by unfold minRankVar; rw [← hw_eq]; simpa using hw, fun u hu => ?_⟩
  unfold minRankVar; rw [Equiv.symm_apply_apply]
  exact Finset.min'_le (V.image π.symm) (π.symm u) (Finset.mem_image.2 ⟨u, hu, rfl⟩)

/-- Subset forgetting `FO` (`Table 1`): forgets every variable in `V : Finset (Fin n)` in
MSB-to-LSB order via iterated `sfoSLR`. -/
def foSLR : {n : Nat} → SwitchListRep n → Finset (Fin n) → FOResult n
  | 0, s, _ => ⟨0, s, id⟩
  | m + 1, s, V =>
    if hV : V.Nonempty then
      let v := minRankVar s.order V hV
      let sub := foSLR (sfoSLR s v) (Finset.univ.filter fun j : Fin m => v.succAbove j ∈ V)
      ⟨sub.rem, sub.rep, fun k => v.succAbove (sub.keep k)⟩
    else ⟨m + 1, s, id⟩

private theorem foSLR_aux :
    ∀ {n : Nat} (s : SwitchListRep n) (_hs : s.Valid) (V : Finset (Fin n)) (S_top : Nat),
      (∀ u ∈ V, n - 1 - (s.order.symm u).val ≤ S_top) →
      let res := foSLR s V
      res.rep.Valid ∧ res.rem + V.card = n ∧
      (slrToIR res.rep).intervals.length ≤ potentialPhi S_top (slrToIR s).intervals ∧
      (∀ x : Fin n → Bool,
        evalSLR res.rep (x ∘ res.keep) = true ↔ ∃ α : Fin n → Bool, evalSLR s (patchOn V α x) = true)
  | 0, s, hs, V, S_top, _ => by
    have hV0 : V = ∅ := Finset.eq_empty_of_isEmpty V; subst hV0
    refine ⟨hs, by simp [foSLR], (length_le_potentialPhi_le_two S_top _).1, fun x => ?_⟩
    have hp : ∀ α, patchOn ∅ α x = x := fun _ => funext fun i => Fin.elim0 i
    exact ⟨fun h => ⟨x, by simpa [foSLR, hp] using h⟩, fun ⟨α, hα⟩ => by simpa [foSLR, hp] using hα⟩
  | m + 1, s, hs, V, S_top, htop => by
    classical
    by_cases hV : V.Nonempty
    · have hfo_eq : foSLR s V =
          let v := minRankVar s.order V hV
          let sub := foSLR (sfoSLR s v) (Finset.univ.filter fun j : Fin m => v.succAbove j ∈ V)
          ⟨sub.rem, sub.rep, fun k => v.succAbove (sub.keep k)⟩ := by
        conv_lhs => unfold foSLR; simp only [hV, ↓reduceDIte]
      rw [hfo_eq]; dsimp only
      set v := minRankVar s.order V hV; have hv_sp := minRankVar_spec s.order V hV
      set S := m - (s.order.symm v).val; have hS_le : S ≤ S_top := htop v hv_sp.1
      set V' : Finset (Fin m) := Finset.univ.filter fun j => v.succAbove j ∈ V
      have hV'_img : V'.image v.succAbove = V.erase v := by
        ext u; simp only [V', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨j, hj, h⟩ => by rw [← h]; exact ⟨Fin.succAbove_ne v j, hj⟩,
          fun ⟨hne, hu⟩ => by rcases Fin.exists_succAbove_eq hne with ⟨j, rfl⟩; exact ⟨j, hu, rfl⟩⟩
      have hV'_card : V'.card + 1 = V.card := by
        have h1 := Finset.card_image_of_injective V' (Fin.succAbove_right_injective (p := v))
        rw [hV'_img, Finset.card_erase_of_mem hv_sp.1] at h1; have := Finset.Nonempty.card_pos hV; omega
      have hsfo := sfoSLR_spec hs v
      have htop' : ∀ j ∈ V', m - 1 - ((sfoSLR s v).order.symm j).val ≤ S := fun j hj => by
        have hrank_ge : (s.order.symm v).val ≤ (s.order.symm (v.succAbove j)).val :=
          hv_sp.2 _ (Finset.mem_filter.1 hj).2
        have hne_fin : s.order.symm (v.succAbove j) ≠ s.order.symm v := fun h =>
          Fin.succAbove_ne v j (by simpa using congrArg s.order h)
        have hne_val : (s.order.symm (v.succAbove j)).val ≠ (s.order.symm v).val := fun h => hne_fin (Fin.ext h)
        have hord : ((sfoSLR s v).order.symm j).val = (s.order.symm (v.succAbove j)).val - 1 := by
          change (dropCoord (s.order.symm v) (s.order.symm (v.succAbove j)) hne_fin).val = _
          unfold dropCoord; simp [show ¬ ((s.order.symm (v.succAbove j)).val < (s.order.symm v).val) by omega]
        rw [hord]; omega
      have ih := foSLR_aux (sfoSLR s v) hsfo.1 V' S htop'
      have hpot_step := Nat.le_trans hsfo.2.1 (potentialPhi_mono_width hS_le (slrToIR s).intervals)
      refine ⟨ih.1, by have := ih.2.1; omega, Nat.le_trans ih.2.2.1 hpot_step, fun x => ?_⟩
      change evalSLR (foSLR (sfoSLR s v) V').rep ((x ∘ v.succAbove) ∘ (foSLR (sfoSLR s v) V').keep) = true ↔ _
      rw [ih.2.2.2 (x ∘ v.succAbove)]
      have hpatch : ∀ b β, insertBit v b (patchOn V' β (x ∘ v.succAbove)) = patchOn V (insertBit v b β) x :=
        fun b β => funext fun u => by
          by_cases huv : u = v
          · subst huv; have hv_mem : v ∈ V := hv_sp.1; simp [patchOn, hv_mem]
          · rcases Fin.exists_succAbove_eq huv with ⟨j, rfl⟩; simp [patchOn, V']
      constructor
      · rintro ⟨β, hβ⟩; rw [hsfo.2.2.2, Bool.or_eq_true] at hβ
        exact hβ.elim (fun h0 => ⟨insertBit v false β, by rwa [← hpatch]⟩)
          (fun h1 => ⟨insertBit v true β, by rwa [← hpatch]⟩)
      · rintro ⟨α, hα⟩; refine ⟨α ∘ v.succAbove, ?_⟩; rw [hsfo.2.2.2, Bool.or_eq_true]
        have heq : patchOn V α x = insertBit v (α v) (patchOn V' (α ∘ v.succAbove) (x ∘ v.succAbove)) := by
          rw [hpatch, insertBit_self_comp_succAbove]
        rw [heq] at hα; cases hαv : α v <;> rw [hαv] at hα; exacts [Or.inl hα, Or.inr hα]
    · have hfo_eq : foSLR s V = ⟨m + 1, s, id⟩ := by conv_lhs => unfold foSLR; simp only [hV, ↓reduceDIte]
      have hV0 : V = ∅ := Finset.not_nonempty_iff_eq_empty.1 hV; subst hV0; rw [hfo_eq]
      refine ⟨hs, by simp, (length_le_potentialPhi_le_two S_top _).1, fun x => ?_⟩
      have hp : ∀ α, patchOn ∅ α x = x := fun _ => funext fun _ => by simp [patchOn]
      exact ⟨fun h => ⟨x, by rwa [hp]⟩, fun ⟨α, hα⟩ => by rwa [hp] at hα⟩

/-- Exact specification of MSB-to-LSB subset forgetting `foSLR`: validity, exact `∃ V` semantics,
at most `2 * |I_0|` intervals, and at most `2 * k + 4` switches. -/
theorem foSLR_spec {n : Nat} {s : SwitchListRep n} (hs : s.Valid) (V : Finset (Fin n)) :
    let res := foSLR s V
    res.rep.Valid ∧ res.rem + V.card = n ∧
    (slrToIR res.rep).intervals.length ≤ 2 * (slrToIR s).intervals.length ∧
    res.rep.switches.length ≤ 2 * s.switches.length + 4 ∧
    (∀ x : Fin n → Bool,
      evalSLR res.rep (x ∘ res.keep) = true ↔ ∃ α : Fin n → Bool, evalSLR s (patchOn V α x) = true) := by
  have h := foSLR_aux s hs V n fun _ _ => by omega
  have hivs := Nat.le_trans h.2.2.1 (length_le_potentialPhi_le_two n (slrToIR s).intervals).2
  have hsw : (foSLR s V).rep.switches.length ≤ 2 * s.switches.length + 4 := by
    have h1 := irToSLR_length_le (slrToIR (foSLR s V).rep); rw [irToSLR_slrToIR h.1] at h1
    have h2 := slrToIR_length_le s; omega
  exact ⟨h.1, h.2.1, hivs, hsw, h.2.2.2⟩

/-! ## Section 4: All 8 Section 5 Queries (`CO`, `VA`, `IM`, `CE`, `CT`, `ME`, `SE`, `EQ`) & `slrToOBDD` -/

/-- Constant-time Consistency query (`CO`): true iff `f0 = true` or `switches` is non-empty. -/
def coSLR {n : Nat} (s : SwitchListRep n) : Bool := s.f0 || !s.switches.isEmpty

/-- `coSLR s = true` iff `evalSLR s` has at least one model. -/
theorem coSLR_iff {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    coSLR s = true ↔ ∃ x : Fin n → Bool, evalSLR s x = true := by
  unfold coSLR; cases hf0 : s.f0
  · cases hsw : s.switches with
    | nil => simp [evalSLR, hf0, hsw, evalAtIdx]
    | cons w rest =>
      simp only [Bool.false_or, List.isEmpty_cons, Bool.not_false, true_iff]
      refine ⟨natToVec s.order w, ?_⟩; unfold evalSLR
      rw [vecToNat_natToVec s.order (hs.2 w (by rw [hsw]; exact List.mem_cons_self)).2, hf0, hsw,
          evalAtIdx_cons_le false w rest (Nat.le_refl w)]
      exact evalAtIdx_eq_of_all_gt true rest w (List.pairwise_cons.1 (by rw [← hsw]; exact hs.1)).1
  · simp only [Bool.true_or, true_iff]; refine ⟨natToVec s.order 0, ?_⟩
    unfold evalSLR; rw [vecToNat_natToVec s.order (Nat.two_pow_pos n), hf0]
    exact evalAtIdx_eq_of_all_gt true s.switches 0 fun w hw => (hs.2 w hw).1

/-- Constant-time Validity query (`VA`): true iff `f0 = true` and `switches` is empty. -/
def vaSLR {n : Nat} (s : SwitchListRep n) : Bool := s.f0 && s.switches.isEmpty

/-- `vaSLR s = true` iff `evalSLR s` is a tautology. -/
theorem vaSLR_iff {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    vaSLR s = true ↔ ∀ x : Fin n → Bool, evalSLR s x = true := by
  have hco := coSLR_iff (negSLR_valid hs)
  have heq : vaSLR s = !coSLR (negSLR s) := by unfold vaSLR coSLR negSLR; cases s.f0 <;> cases s.switches <;> rfl
  rw [heq, Bool.not_eq_true']; constructor
  · intro hf x; by_contra hne
    have htr := hco.2 ⟨x, by rw [evalSLR_negSLR, Bool.eq_false_iff.2 hne]; rfl⟩; rw [hf] at htr; cases htr
  · intro hall; cases hc : coSLR (negSLR s)
    · rfl
    · rcases hco.1 hc with ⟨x, hx⟩; rw [evalSLR_negSLR, hall x] at hx; cases hx

/-- Implicant check (`IM`, `O(kn)`): conditions `s` on term `t` via `CD` and checks `VA`. -/
def imSLR {n : Nat} (s : SwitchListRep n) (t : Term n) : Bool :=
  match condListSLR s t with | none => true | some ⟨_, s'⟩ => vaSLR s'

/-- `imSLR s t = true` iff every model of term `t` is a model of `s`. -/
theorem imSLR_iff {n : Nat} {s : SwitchListRep n} (hs : s.Valid) (t : Term n) :
    imSLR s t = true ↔ ∀ x : Fin n → Bool, evalTerm t x = true → evalSLR s x = true := by
  have hsp := condListSLR_spec hs t; unfold imSLR
  cases hres : condListSLR s t with
  | none => rw [hres] at hsp; exact ⟨fun _ x htx => (by rw [hsp x] at htx; cases htx), fun _ => rfl⟩
  | some p => rcases p with ⟨_, s'⟩; rw [hres] at hsp; exact (vaSLR_iff hsp.1).trans hsp.2.2.1

/-- Clausal entailment (`CE`, `O(kn)`): conditions `s` on `flipLits c` via `CD` and checks `¬CO`. -/
def ceSLR {n : Nat} (s : SwitchListRep n) (c : Clause n) : Bool :=
  match condListSLR s (flipLits c) with | none => true | some ⟨_, s'⟩ => !coSLR s'

/-- `ceSLR s c = true` iff every model of `s` satisfies clause `c`. -/
theorem ceSLR_iff {n : Nat} {s : SwitchListRep n} (hs : s.Valid) (c : Clause n) :
    ceSLR s c = true ↔ ∀ x : Fin n → Bool, evalSLR s x = true → evalClause c x = true := by
  have hsp := condListSLR_spec hs (flipLits c); unfold ceSLR
  cases hres : condListSLR s (flipLits c) with
  | none =>
    rw [hres] at hsp; refine ⟨fun _ x _ => ?_, fun _ => rfl⟩
    have h1 := hsp x; rw [evalTerm_flipLits] at h1; cases hc : evalClause c x <;> simp [hc] at h1 ⊢
  | some p =>
    rcases p with ⟨_, s'⟩; rw [hres] at hsp
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, coSLR_iff hsp.1, hsp.2.2.2]
    exact ⟨fun hno x hsx => (by
        by_contra hne; exact hno ⟨x, by rw [evalTerm_flipLits, Bool.eq_false_iff.2 hne]; rfl, hsx⟩),
      fun hall ⟨x, htx, hsx⟩ => by rw [evalTerm_flipLits, hall x hsx] at htx; cases htx⟩

/-- Model counting (`CT`, `O(k)` subtractions) summing `b + 1 - a` over intervals. -/
def ctIntervals (ivs : List (Nat × Nat)) : Nat := (ivs.map fun iv => iv.2 + 1 - iv.1).sum

/-- Model count query `CT` for a `SwitchListRep n`. -/
def ctSLR {n : Nat} (s : SwitchListRep n) : Nat := ctIntervals (slrToIR s).intervals

/-- Enumerates all indices in closed interval `[iv.1, iv.2]`. -/
def enumInterval (iv : Nat × Nat) : List Nat := (List.range (iv.2 + 1 - iv.1)).map fun k => iv.1 + k

/-- Model enumeration (`ME`, output-linear) producing a `Nodup` list of all models of `s`. -/
def meSLR {n : Nat} (s : SwitchListRep n) : List (Fin n → Bool) :=
  ((slrToIR s).intervals.flatMap enumInterval).map (natToVec s.order)

private theorem flatMap_enumInterval_spec :
    ∀ (ivs : List (Nat × Nat)), (∀ iv ∈ ivs, iv.1 ≤ iv.2) →
      ivs.Pairwise (fun p q => p.2 + 1 < q.1) →
      (ivs.flatMap enumInterval).Pairwise (· < ·) ∧ (ivs.flatMap enumInterval).length = ctIntervals ivs ∧
      ∀ m : Nat, m ∈ ivs.flatMap enumInterval ↔ evalIntervalsAt ivs m = true
  | [], _, _ => ⟨List.Pairwise.nil, rfl, fun _ => by simp [evalIntervalsAt]⟩
  | (a, b) :: rest, hle, hpair => by
    rcases List.pairwise_cons.1 hpair with ⟨hab_rest, hpr⟩; have hab := hle (a, b) List.mem_cons_self
    have ih := flatMap_enumInterval_spec rest (fun iv hiv => hle iv (List.mem_cons_of_mem _ hiv)) hpr
    have hmem : ∀ m, m ∈ enumInterval (a, b) ↔ a ≤ m ∧ m ≤ b := fun m => by
      simp only [enumInterval, List.mem_map, List.mem_range]
      exact ⟨fun ⟨k, hk, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨m - a, by omega, by omega⟩⟩
    refine ⟨List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by omega), ih.1,
        fun u hu v hv => by
          have := (hmem u).1 hu; have hv' := (ih.2.2 v).1 hv
          simp only [evalIntervalsAt, List.any_eq_true, decide_eq_true_eq] at hv'
          rcases hv' with ⟨q, hq, _⟩; have := hab_rest q hq; omega⟩,
      by simp only [List.flatMap_cons, List.length_append, enumInterval, List.length_map, List.length_range,
           ctIntervals, List.map_cons, List.sum_cons]; have := ih.2.1; unfold ctIntervals at this; omega,
      fun m => by
        simp only [List.flatMap_cons, List.mem_append, evalIntervalsAt, List.any_cons,
          Bool.or_eq_true, decide_eq_true_eq]
        rw [hmem, ih.2.2]; rfl⟩

/-- Exact specification of `meSLR` (`ME`): `Nodup`, exact model membership, and length = `ctSLR`. -/
theorem meSLR_spec {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    (meSLR s).Nodup ∧ (∀ x : Fin n → Bool, x ∈ meSLR s ↔ evalSLR s x = true) ∧ (meSLR s).length = ctSLR s := by
  have hir := slrToIR_valid hs
  have hfm := flatMap_enumInterval_spec (slrToIR s).intervals (fun iv hiv => (hir.1 iv hiv).1) hir.2
  have hlt : ∀ m ∈ (slrToIR s).intervals.flatMap enumInterval, m < 2 ^ n := fun m hm => by
    have hev := (hfm.2.2 m).1 hm; simp only [evalIntervalsAt, List.any_eq_true, decide_eq_true_eq] at hev
    rcases hev with ⟨iv, hiv, _, hle⟩; have := (hir.1 iv hiv).2; omega
  have hnd : (meSLR s).Nodup := List.Nodup.map_on (fun m₁ hm₁ m₂ hm₂ heq => by
    have h1 := congrArg (vecToNat s.order) heq
    rwa [vecToNat_natToVec s.order (hlt m₁ hm₁), vecToNat_natToVec s.order (hlt m₂ hm₂)] at h1) hfm.1.nodup
  refine ⟨hnd, fun x => ?_, by simp [meSLR, ctSLR, hfm.2.1]⟩
  unfold meSLR; rw [List.mem_map]
  exact ⟨fun ⟨m, hm, hx⟩ => by
      rw [← hx, ← evalIR_slrToIR hs (natToVec s.order m)]; unfold evalIR
      simp only [slrToIR, vecToNat_natToVec s.order (hlt m hm)]; exact (hfm.2.2 m).1 hm,
    fun hx => ⟨vecToNat s.order x, (hfm.2.2 _).2 (by have := evalIR_slrToIR hs x; rwa [hx] at this),
      natToVec_vecToNat s.order x⟩⟩

/-- Exact specification of `ctSLR` (`CT`): equals the exact cardinality of models of `evalSLR s`. -/
theorem ctSLR_eq_card {n : Nat} {s : SwitchListRep n} (hs : s.Valid) :
    ctSLR s = (Finset.univ.filter fun x : Fin n → Bool => evalSLR s x = true).card := by
  classical
  have hme := meSLR_spec hs
  have hset : (meSLR s).toFinset = Finset.univ.filter fun x : Fin n → Bool => evalSLR s x = true := by
    ext x; simp [hme.2.1 x]
  rw [← hme.2.2, ← List.toFinset_card_of_nodup hme.1, hset]

/-- Linear-time same-order Sentential Entailment (`SE`, `O(k₁ + k₂)`) via `¬C`, `∨C*`, and `VA`. -/
def seSameOrderSLR {n : Nat} (s₁ s₂ : SwitchListRep n) : Bool := vaSLR (orSameOrderSLR (negSLR s₁) s₂)

/-- `seSameOrderSLR s₁ s₂ = true` iff `evalSLR s₁ ⊨ evalSLR s₂` (for same-order valid SLRs). -/
theorem seSameOrderSLR_iff {n : Nat} {s₁ s₂ : SwitchListRep n} (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hord : s₁.order = s₂.order) :
    seSameOrderSLR s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = true → evalSLR s₂ x = true := by
  have hor := applySameOrderSLR_spec (· || ·) (negSLR_valid h₁) h₂ hord
  unfold seSameOrderSLR orSameOrderSLR; rw [vaSLR_iff hor.1]
  refine ⟨fun hall x h1 => by have hx := hall x; rw [hor.2.2.2 x, evalSLR_negSLR, h1] at hx; simpa using hx,
    fun himp x => by rw [hor.2.2.2 x, evalSLR_negSLR]; cases h1 : evalSLR s₁ x; exacts [rfl, by simp [himp x h1]]⟩

/-- Linear-time same-order Equivalence (`EQ`, `O(k₁ + k₂)`) by canonical syntax comparison. -/
def eqSameOrderSLR {n : Nat} (s₁ s₂ : SwitchListRep n) : Bool :=
  (s₁.f0 == s₂.f0) && (s₁.switches == s₂.switches)

/-- `eqSameOrderSLR s₁ s₂ = true` iff `evalSLR s₁ = evalSLR s₂` (for same-order valid SLRs). -/
theorem eqSameOrderSLR_iff {n : Nat} {s₁ s₂ : SwitchListRep n} (h₁ : s₁.Valid) (h₂ : s₂.Valid)
    (hord : s₁.order = s₂.order) :
    eqSameOrderSLR s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = evalSLR s₂ x := by
  unfold eqSameOrderSLR; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← slr_canonicity h₁ h₂ hord]

/-- Reads the `m`-bit suffix of `x : Fin n → Bool` starting at rank `n - m` under `π`. -/
def suffixOf {n : Nat} (π : Equiv.Perm (Fin n)) (m : Nat) (hm : m ≤ n) (x : Fin n → Bool) :
    Fin m → Bool := fun j => x (π ⟨n - m + j.val, by omega⟩)

/-- `CD`-driven recursive OBDD builder: branches on variable `π (n - m)` via `condSLR cur 0`. -/
def compileSLRCD {n : Nat} (π : Equiv.Perm (Fin n)) :
    (m : Nat) → m ≤ n → SwitchListRep m → List (BDDNode n) → List (BDDNode n) × Nat
  | 0, _, cur, t => (t ++ [.sink cur.f0], t.length)
  | m + 1, hm, cur, t =>
    let (t₁, lo) := compileSLRCD π m (by omega) (condSLR cur 0 false) t
    let (t₂, hi) := compileSLRCD π m (by omega) (condSLR cur 0 true) t₁
    (t₂ ++ [.branch (π ⟨n - (m + 1), by omega⟩) lo hi], t₂.length)

/-- Constructive `CD`-driven reduced ROBDD compiler `slrToOBDD`: compiles via `condSLR`
(`compileSLRCD`) and reduces canonically via `Bryant86OBDDCore.reduceOBDD` (`O(k n^2)` ROBDD). -/
def slrToOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (s : SwitchListRep n) : OBDD n :=
  let res := compileSLRCD π n (Nat.le_refl n) ⟨s.order.trans π.symm, s.f0, s.switches⟩ []
  reduceOBDD π ⟨res.1, res.2⟩

private theorem appendNode_wo {n : Nat} {π : Equiv.Perm (Fin n)} {t : List (BDDNode n)}
    (hwo : WellOrderedNodes π t) (nd : BDDNode n)
    (hnd : ∀ v l r, nd = .branch v l r → l < t.length ∧ r < t.length ∧
      (π.symm v).val < idxRank π t l ∧ (π.symm v).val < idxRank π t r) :
    WellOrderedNodes π (t ++ [nd]) := fun w hw var l r hget => by
  by_cases hw' : w < t.length
  · rw [List.getElem_append_left hw'] at hget; rcases hwo w hw' var l r hget with ⟨hl, hr, _, _⟩
    exact ⟨by simp; omega, by simp; omega,
      by rwa [idxRank_append_of_lt π t [nd] hl], by rwa [idxRank_append_of_lt π t [nd] hr]⟩
  · have hweq : w = t.length := by simp at hw; omega
    subst hweq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton] at hget
    rcases hnd var l r hget with ⟨hl, hr, _, _⟩
    exact ⟨by simp; omega, by simp; omega,
      by rwa [idxRank_append_of_lt π t [nd] hl], by rwa [idxRank_append_of_lt π t [nd] hr]⟩

private theorem compileSLRCD_spec {n : Nat} (π : Equiv.Perm (Fin n)) :
    ∀ (m : Nat) (hm : m ≤ n) (cur : SwitchListRep m) (t : List (BDDNode n)),
      cur.Valid → WellOrderedNodes π t →
      let res := compileSLRCD π m hm cur t
      (∃ ext, res.1 = t ++ ext) ∧ res.2 < res.1.length ∧ WellOrderedNodes π res.1 ∧
      idxRank π res.1 res.2 = n - m ∧ ∀ x, evalNode res.1 res.2 x = evalSLR cur (suffixOf π m hm x)
  | 0, hm, cur, t, hcur, hwo => by
    have hsw0 : cur.switches = [] := by
      cases hsw : cur.switches with
      | nil => rfl
      | cons w _ => have := hcur.2 w (by rw [hsw]; exact List.mem_cons_self); simp at this; omega
    exact ⟨⟨[.sink cur.f0], rfl⟩, by simp [compileSLRCD], appendNode_wo hwo (.sink cur.f0) (fun _ _ _ h => by cases h),
      by simp only [compileSLRCD]; rw [idxRank_getElem π _ t.length (by simp)]; simp [nodeRank],
      fun x => by
        simp only [compileSLRCD]; rw [evalNode_sink _ t.length cur.f0 (by simp)]
        simp [evalSLR, hsw0, evalAtIdx]⟩
  | m' + 1, hm, cur, t, hcur, hwo => by
    have hlt : n - (m' + 1) < n := by omega
    set v := π ⟨n - (m' + 1), hlt⟩; have hvrank : (π.symm v).val = n - (m' + 1) := by simp [v]
    have hcd0 := condSLR_spec hcur 0 false; have hcd1 := condSLR_spec hcur 0 true
    have hrec1 := compileSLRCD_spec π m' (by omega) (condSLR cur 0 false) t hcd0.1 hwo
    rcases hr1 : compileSLRCD π m' (by omega) (condSLR cur 0 false) t with ⟨t₁, lo⟩
    rw [hr1] at hrec1; dsimp only at hrec1; rcases hrec1 with ⟨⟨ext₁, hext₁⟩, hlo_lt, hwo₁, hrank_lo, hev_lo⟩
    have hrec2 := compileSLRCD_spec π m' (by omega) (condSLR cur 0 true) t₁ hcd1.1 hwo₁
    rcases hr2 : compileSLRCD π m' (by omega) (condSLR cur 0 true) t₁ with ⟨t₂, hi⟩
    rw [hr2] at hrec2; dsimp only at hrec2; rcases hrec2 with ⟨⟨ext₂, hext₂⟩, hhi_lt, hwo₂, hrank_hi, hev_hi⟩
    have hlo_lt2 : lo < t₂.length := by rw [hext₂, List.length_append]; omega
    have hrank_lo2 : idxRank π t₂ lo = n - m' := by rw [hext₂, idxRank_append_of_lt π t₁ ext₂ hlo_lt, hrank_lo]
    let nd : BDDNode n := .branch v lo hi
    have hwo_res := appendNode_wo hwo₂ nd fun var l r h => by
      injection h with hv' hl' hr'; subst hv'; subst hl'; subst hr'
      exact ⟨hlo_lt2, hhi_lt, by rw [hrank_lo2, hvrank]; omega, by rw [hrank_hi, hvrank]; omega⟩
    simp only [compileSLRCD, hr1, hr2]
    refine ⟨⟨ext₁ ++ ext₂ ++ [nd], by simp [nd, v, hext₂, hext₁, List.append_assoc]⟩, by simp, hwo_res,
      by rw [idxRank_getElem π _ t₂.length (by simp)]; simp [nd, nodeRank, hvrank], fun x => ?_⟩
    rw [evalNode_branch hwo_res (by simp [nd] : (t₂ ++ [nd])[t₂.length]? = some (.branch v lo hi))]
    have hsuf : insertBit (0 : Fin (m' + 1)) (x v) (suffixOf π m' (by omega) x) = suffixOf π (m' + 1) hm x :=
      funext fun j => Fin.cases (by simp [suffixOf, v]) (fun j' => by
        rw [show j'.succ = (0 : Fin (m' + 1)).succAbove j' by simp, insertBit_succAbove]
        unfold suffixOf; congr 2; apply Fin.ext; simp; omega) j
    cases hxv : x v
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalNode_append [nd] hwo₂ hlo_lt2 x, hext₂, evalNode_append ext₂ hwo₁ hlo_lt x,
          hev_lo x, hcd0.2.2, ← hxv, hsuf]
    · simp only [↓reduceIte]; rw [evalNode_append [nd] hwo₂ hhi_lt x, hev_hi x, hcd1.2.2, ← hxv, hsuf]

/-- Exact specification of `CD`-driven `slrToOBDD`: reduced ROBDD (`IsReduced π`), exact semantics,
and quadratic `≤ 2 + n^2 · k + n` reduced node count. -/
theorem slrToOBDD_spec {n : Nat} {s : SwitchListRep n} (hs : s.Valid) (π : Equiv.Perm (Fin n)) :
    IsReduced π (slrToOBDD π s) ∧ (∀ x, evalOBDD (slrToOBDD π s) x = evalSLR s x) ∧
    (slrToOBDD π s).size ≤ 2 + n * n * s.switches.length + n := by
  let init : SwitchListRep n := ⟨s.order.trans π.symm, s.f0, s.switches⟩
  have hrec := compileSLRCD_spec π n (Nat.le_refl n) init [] hs fun _ hu => by simp at hu
  rcases hrun : compileSLRCD π n (Nat.le_refl n) init [] with ⟨t, root⟩; rw [hrun] at hrec; dsimp only at hrec
  have hwo : WellOrdered π ⟨t, root⟩ := ⟨hrec.2.1, hrec.2.2.1⟩
  have hred : IsReduced π (slrToOBDD π s) := by unfold slrToOBDD; rw [hrun]; exact reduceOBDD_isReduced hwo
  have hev : ∀ x, evalOBDD (slrToOBDD π s) x = evalSLR s x := fun x => by
    unfold slrToOBDD; rw [hrun]; dsimp only; rw [reduceOBDD_eval hwo x]
    change evalNode t root x = _; rw [hrec.2.2.2.2 x]; unfold evalSLR init vecToNat suffixOf; simp
  have hcan := slr_robdd_size_bound hs π
  exact ⟨hred, hev, by
    rw [robdd_size_eq_of_eval_eq hred hcan.1 (funext fun x => (hev x).trans (hcan.2.1 x).symm)]; exact hcan.2.2⟩

private theorem bddApply_slr_tautology_iff {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    {s₁ s₂ : SwitchListRep n} (h₁ : s₁.Valid) (h₂ : s₂.Valid) :
    decide ((bddApply op π (slrToOBDD π s₁) (slrToOBDD π s₂)).nodes = [.sink true] ∧
            (bddApply op π (slrToOBDD π s₁) (slrToOBDD π s₂)).root = 0) = true ↔
      ∀ x : Fin n → Bool, op (evalSLR s₁ x) (evalSLR s₂ x) = true := by
  have h1 := slrToOBDD_spec h₁ π; have h2 := slrToOBDD_spec h₂ π
  let G₁ := slrToOBDD π s₁; let G₂ := slrToOBDD π s₂
  have hev := bddApply_eval op π G₁ G₂ h1.1.wellOrdered h2.1.wellOrdered
  rw [decide_eq_true_eq, ← robdd_tautology_iff (bddApply_isReduced op π G₁ G₂ h1.1.wellOrdered h2.1.wellOrdered)]
  exact ⟨fun hall x => by have hx := hall x; rwa [hev x, h1.2.1 x, h2.2.1 x] at hx,
    fun hall x => by rw [hev x, h1.2.1 x, h2.2.1 x]; exact hall x⟩

/-- Cross-order Sentential Entailment (`SE`, `Sec 5`) for arbitrary-order SLRs `s₁, s₂`. -/
def seSLR {n : Nat} (π : Equiv.Perm (Fin n)) (s₁ s₂ : SwitchListRep n) : Bool :=
  let G := bddApply (fun a b => !a || b) π (slrToOBDD π s₁) (slrToOBDD π s₂)
  decide (G.nodes = [.sink true] ∧ G.root = 0)

/-- Exact specification of cross-order Sentential Entailment `seSLR`. -/
theorem seSLR_iff {n : Nat} (π : Equiv.Perm (Fin n)) {s₁ s₂ : SwitchListRep n} (h₁ : s₁.Valid) (h₂ : s₂.Valid) :
    seSLR π s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = true → evalSLR s₂ x = true := by
  unfold seSLR; dsimp only; rw [bddApply_slr_tautology_iff (fun a b => !a || b) π h₁ h₂]
  exact ⟨fun h x hx => (by have := h x; rw [hx] at this; simpa using this),
    fun h x => by cases hx : evalSLR s₁ x; exacts [rfl, by simp [h x hx]]⟩

/-- Cross-order Equivalence (`EQ`, `Sec 5`) for arbitrary-order SLRs `s₁, s₂`. -/
def eqSLR {n : Nat} (π : Equiv.Perm (Fin n)) (s₁ s₂ : SwitchListRep n) : Bool :=
  let G := bddApply (· == ·) π (slrToOBDD π s₁) (slrToOBDD π s₂)
  decide (G.nodes = [.sink true] ∧ G.root = 0)

/-- Exact specification of cross-order Equivalence `eqSLR`. -/
theorem eqSLR_iff {n : Nat} (π : Equiv.Perm (Fin n)) {s₁ s₂ : SwitchListRep n} (h₁ : s₁.Valid) (h₂ : s₂.Valid) :
    eqSLR π s₁ s₂ = true ↔ ∀ x : Fin n → Bool, evalSLR s₁ x = evalSLR s₂ x := by
  unfold eqSLR; dsimp only; rw [bddApply_slr_tautology_iff (· == ·) π h₁ h₂]
  exact ⟨fun h x => beq_iff_eq.1 (h x), fun h x => beq_iff_eq.2 (h x)⟩

/-- Concrete witness verifying all 8 queries (`CO`, `VA`, `IM`, `CE`, `CT`, `ME`, same-order
`SE`/`EQ`, and cross-order `SE`/`EQ`) on two differently ordered SLRs computing `x_0 ∨ x_1`. -/
theorem queries_and_cross_order_witness :
    let πswap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let s1 : SwitchListRep 2 := ⟨Equiv.refl (Fin 2), false, [1]⟩
    let s2 : SwitchListRep 2 := ⟨πswap, false, [1]⟩
    coSLR s1 = true ∧ vaSLR s1 = false ∧ imSLR s1 [(0, true)] = true ∧
    ceSLR s1 [(0, true), (1, true)] = true ∧ ctSLR s1 = 3 ∧ (meSLR s1).length = 3 ∧
    seSameOrderSLR s1 s1 = true ∧ eqSameOrderSLR s1 s1 = true ∧
    seSLR (Equiv.refl (Fin 2)) s1 s2 = true ∧ eqSLR (Equiv.refl (Fin 2)) s1 s2 = true := by
  let s1 : SwitchListRep 2 := ⟨Equiv.refl (Fin 2), false, [1]⟩
  let s2 : SwitchListRep 2 := ⟨Equiv.swap 0 1, false, [1]⟩
  have h1 : s1.Valid := ⟨by decide, fun w hw => by simp [s1] at hw; subst hw; decide⟩
  have h2 : s2.Valid := ⟨by decide, fun w hw => by simp [s2] at hw; subst hw; decide⟩
  have heq : ∀ x : Fin 2 → Bool, evalSLR s1 x = evalSLR s2 x := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (seSLR_iff (Equiv.refl (Fin 2)) h1 h2).2 fun x hx => (heq x).symm.trans hx,
    (eqSLR_iff (Equiv.refl (Fin 2)) h1 h2).2 heq⟩

end PNP.CepekChromy20TransformationsAndQueriesCore
