/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore

/-!
# b-Branchings, Sparsity Matroid Circuits, Strong Components, and LP Weak Duality

This module establishes the foundational graph-theoretic and linear-programming definitions for
Naonori Kakimura, Naoyuki Kamiyama, and Kenjiro Takazawa, *"The b-branching problem in digraphs"*
(*43rd MFCS 2018*, LIPIcs Vol. 117, Art. 12; full version `arXiv:1802.02381v1`; *Discrete Applied
Mathematics* 283 (2020)):

1. **Finite Subset Bitmasks & Exact Summation Infrastructure (`Section 1`):**
   - Bitmask encoding `Mask n := Fin (2 ^ n)` of subsets of `Fin n`, with membership `memMask`,
     extensionality `maskExt`, constructive subset encoding `ofPred`, and `nonemptyMask`.
   - `Nat`, `Int`, and `Rat` finite-list summations bridged to
     `PNP.Kamiyama10QuasiAdditiveLPDualityCore.ratListSum`, including swap, splitting, single-term
     collapse, and injective reindexing.
2. **Finite Multidigraphs, `M_in`, `M_sp`, and `b`-Branchings (`Section 2`):**
   - Indexed multidigraphs `Digraph n` natively supporting parallel arcs and self-loops.
   - Positive capacities `PosCap n b`, indegree `dIn`, cut indegree `cutIn`, induced arc count
     `inducedCount`, the fundamental identity `cutIn + inducedCount = sum_{v in X} dIn v`, and
     the two matroid independence families `IsInIndep` (`(1)`) and `IsSparsityIndep` (`(2)`).
3. **Strong Components & Lemma 6 (`Section 3`):**
   - Step-bounded directed reachability `Reach`, strong components `IsStrongComponent`, and the
     cut characterization of strong components.
   - Full proof of **Lemma 6** (`lemma6_inIndep_not_sp_iff` and `lemma6_circuit_and_props`): an
     independent set `F` of `M_in` fails `M_sp` iff `(V, F)` has a strong component `X` with
     `|F[X]| = b(X)`, and every such `F[X]` is a circuit of `M_sp` with `cutIn D F X = 0` and
     saturated vertex indegrees `dIn D F v = b v` for all `v in X`.
   - Constructive minimum-cardinality tight strong-component finder `findTightStrongComponent`.
4. **Primal/Dual Rational Linear Programs `(19)-(26)` & Weak Duality (`Section 4`):**
   - Rational primal LP `PrimalFeasible` (`(20)-(22)`), dual LP `DualFeasible` (`(24)-(26)`),
     embedding `bBranching_to_primalFeasible`, algebraic weak duality `bBranching_weak_duality`,
     and zero-gap optimality `optimality_of_zero_gap`.
-/

set_option autoImplicit false

namespace PNP.KakimuraKT18

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: Finite Subset Bitmasks and Exact Summation Infrastructure -/

/-- Bitmask representation of a vertex subset `X <= Fin n` as an element of `Fin (2 ^ n)`. -/
abbrev Mask (n : Nat) : Type := Fin (2 ^ n)

/-- Membership test for vertex `v : Fin n` in bitmask `S : Mask n`. -/
def memMask {n : Nat} (S : Mask n) (v : Fin n) : Bool :=
  S.val.testBit v.val

/-- The empty subset bitmask `0 : Mask n`. -/
def emptyMask (n : Nat) : Mask n :=
  ⟨0, Nat.two_pow_pos n⟩

/-- Membership in `emptyMask n` is always `false`. -/
@[simp] theorem memMask_empty {n : Nat} (v : Fin n) : memMask (emptyMask n) v = false := by
  simp [memMask, emptyMask]

/-- Nonemptiness test on a bitmask `S : Mask n`. -/
def nonemptyMask {n : Nat} (S : Mask n) : Bool :=
  S.val != 0

/-- Bitmask extensionality: two masks with identical membership on all `v : Fin n` are equal. -/
theorem maskExt {n : Nat} {S T : Mask n} (h : ∀ v : Fin n, memMask S v = memMask T v) : S = T := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h ⟨k, hk⟩
  · have hltS : S.val < 2 ^ k := Nat.lt_of_lt_of_le S.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hltT : T.val < 2 ^ k := Nat.lt_of_lt_of_le T.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hltS, Nat.testBit_lt_two_pow hltT]

/-- `S = emptyMask n` iff every vertex `v : Fin n` has `memMask S v = false`. -/
theorem eq_emptyMask_iff {n : Nat} (S : Mask n) :
    S = emptyMask n ↔ ∀ v : Fin n, memMask S v = false := by
  constructor
  · intro h v; subst h; exact memMask_empty v
  · intro h; exact maskExt fun v => by rw [h v, memMask_empty]

/-- `nonemptyMask S = true` iff there exists a vertex `v : Fin n` with `memMask S v = true`. -/
theorem nonemptyMask_iff {n : Nat} (S : Mask n) :
    nonemptyMask S = true ↔ ∃ v : Fin n, memMask S v = true := by
  constructor
  · intro hne
    have hnz : S.val ≠ 0 := by simpa [nonemptyMask] using hne
    have hne_emp : S ≠ emptyMask n := fun h => hnz (congrArg Fin.val h)
    by_cases hex : ∃ v : Fin n, memMask S v = true
    · exact hex
    · exfalso
      apply hne_emp
      rw [eq_emptyMask_iff]
      intro v
      cases hv : memMask S v with
      | false => rfl
      | true => exact False.elim (hex ⟨v, hv⟩)
  · intro ⟨v, hv⟩
    simp only [nonemptyMask, bne_iff_ne, ne_eq]
    intro h0
    have hS : S = emptyMask n := Fin.ext h0
    rw [hS, memMask_empty] at hv
    cases hv

/-- `nonemptyMask (emptyMask n) = false`. -/
@[simp] theorem nonemptyMask_empty (n : Nat) : nonemptyMask (emptyMask n) = false := by
  simp [nonemptyMask, emptyMask]

private def buildMaskVal : (k : Nat) → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, P => buildMaskVal k P + if P k then 2 ^ k else 0

private theorem buildMaskVal_lt (k : Nat) (P : Nat → Bool) : buildMaskVal k P < 2 ^ k := by
  induction k with
  | zero => simp [buildMaskVal]
  | succ k ih =>
      unfold buildMaskVal
      rw [Nat.pow_succ]
      cases P k <;> simp <;> omega

private theorem testBit_add_two_pow {a k i : Nat} (hlt : a < 2 ^ k) :
    (a + 2 ^ k).testBit i = if i = k then true else a.testBit i := by
  by_cases hik : i < k
  · have hne : i ≠ k := by omega
    simp only [hne, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← Nat.pow_add]; congr 1; omega
    have hq : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [hpow, hq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mul_mod_self_left]
  · by_cases heq : i = k
    · subst heq
      simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
      rfl
    · have hne : i ≠ k := heq
      have hki : k + 1 ≤ i := by omega
      have hpow1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hki
      have hlt1 : a + 2 ^ k < 2 ^ i := by
        have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega
      have hlt2 : a < 2 ^ i := by omega
      simp only [hne, ↓reduceIte, Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem testBit_buildMaskVal (k : Nat) (P : Nat → Bool) (i : Nat) :
    (buildMaskVal k P).testBit i = if i < k then P i else false := by
  induction k with
  | zero => simp [buildMaskVal]
  | succ k ih =>
      unfold buildMaskVal
      have hlt : buildMaskVal k P < 2 ^ k := buildMaskVal_lt k P
      cases hPk : P k with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
          by_cases hik : i < k
          · have hik1 : i < k + 1 := by omega
            simp [hik, hik1]
          · by_cases heq : i = k
            · subst heq; simp [hPk]
            · have hnot : ¬ (i < k + 1) := by omega
              simp [hik, hnot]
      | true =>
          simp only [↓reduceIte, testBit_add_two_pow hlt, ih]
          by_cases heq : i = k
          · subst heq; simp [hPk]
          · by_cases hik : i < k
            · have hik1 : i < k + 1 := by omega
              simp [heq, hik, hik1]
            · have hnot : ¬ (i < k + 1) := by omega
              simp [heq, hik, hnot]

/-- Constructive bitmask encoding of a boolean vertex predicate `P : Fin n -> Bool`. -/
def ofPred {n : Nat} (P : Fin n → Bool) : Mask n :=
  ⟨buildMaskVal n (fun i => if h : i < n then P ⟨i, h⟩ else false),
   buildMaskVal_lt n _⟩

/-- `memMask (ofPred P) v = P v` for every vertex `v : Fin n`. -/
@[simp] theorem memMask_ofPred {n : Nat} (P : Fin n → Bool) (v : Fin n) :
    memMask (ofPred P) v = P v := by
  unfold memMask ofPred
  rw [testBit_buildMaskVal]
  simp [v.isLt]

/-- Round-trip identity `ofPred (memMask S) = S`. -/
@[simp] theorem ofPred_memMask {n : Nat} (S : Mask n) : ofPred (memMask S) = S :=
  maskExt fun v => memMask_ofPred (memMask S) v

/-- Sum of a `Nat`-valued function over a list. -/
def natListSum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + natListSum l f

/-- `natListSum` on the empty list is `0`. -/
@[simp] theorem natListSum_nil {α : Type} (f : α → Nat) : natListSum [] f = 0 := rfl

/-- `natListSum` on a cons cell splits off the head. -/
@[simp] theorem natListSum_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    natListSum (a :: l) f = f a + natListSum l f := rfl

/-- `natListSum` distributes over list append. -/
theorem natListSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natListSum (l₁ ++ l₂) f = natListSum l₁ f + natListSum l₂ f := by
  induction l₁ with | nil => simp | cons a l₁ ih => simp [ih, Nat.add_assoc]

/-- Pointwise agreement on list members implies equal `natListSum`. -/
theorem natListSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : natListSum l f = natListSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [natListSum_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- `natListSum` of the constant zero function is `0`. -/
theorem natListSum_zero {α : Type} (l : List α) : natListSum l (fun _ => 0) = 0 := by
  induction l with | nil => rfl | cons _ l ih => simp [ih]

/-- `natListSum` vanishes when every list element maps to `0`. -/
theorem natListSum_eq_zero_of_forall {α : Type} {l : List α} {f : α → Nat}
    (h : ∀ x ∈ l, f x = 0) : natListSum l f = 0 := by
  rw [natListSum_congr h, natListSum_zero]

/-- `natListSum` is additive in the summand function. -/
theorem natListSum_add {α : Type} (l : List α) (f g : α → Nat) :
    natListSum l (fun x => f x + g x) = natListSum l f + natListSum l g := by
  induction l with | nil => rfl | cons a l ih => simp only [natListSum_cons, ih]; omega

/-- Pointwise `<=` on list members implies `natListSum l f <= natListSum l g`. -/
theorem natListSum_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : natListSum l f ≤ natListSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
      have := h a List.mem_cons_self; have := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [natListSum_cons]; omega

/-- A constant factor on the left pulls out of `natListSum`. -/
theorem natListSum_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    c * natListSum l f = natListSum l (fun x => c * f x) := by
  induction l with | nil => simp | cons a l ih => simp [Nat.mul_add, ih]

/-- Order of nested `natListSum`s commutes. -/
theorem natListSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    natListSum l₁ (fun a => natListSum l₂ (fun b => f a b)) =
      natListSum l₂ (fun b => natListSum l₁ (fun a => f a b)) := by
  induction l₁ with | nil => simp [natListSum_zero] | cons a l₁ ih => simp only [natListSum_cons, ih, ← natListSum_add]

/-- On a `Nodup` list, isolating a single member `a in l` splits `natListSum`. -/
theorem natListSum_split_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Nat) {a : α} (ha : a ∈ l) :
    natListSum l f = f a + natListSum l (fun x => if x = a then 0 else f x) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      simp only [natListSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have htail : natListSum l (fun y => if y = x then 0 else f y) = natListSum l f :=
          natListSum_congr fun y hy => by
            have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
            simp [hyx]
        simp [htail]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hrec := ih hnd.2 hal
        simp only [hxa, ↓reduceIte]
        omega

/-- On a `Nodup` list, if `f` vanishes away from `a in l`, then `natListSum l f = f a`. -/
theorem natListSum_eq_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Nat} (hf : ∀ x ∈ l, x ≠ a → f x = 0) :
    natListSum l f = f a := by
  rw [natListSum_split_mem hnd f ha]
  have hz : natListSum l (fun x => if x = a then 0 else f x) = 0 :=
    natListSum_eq_zero_of_forall fun x hx => by
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, hf x hx hxa]
  omega

/-- Single-term lower bound: `a in l` implies `f a <= natListSum l f`. -/
theorem le_natListSum_of_mem {α : Type} {l : List α} {a : α} (ha : a ∈ l) (f : α → Nat) :
    f a ≤ natListSum l f := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rcases List.mem_cons.mp ha with rfl | hl
      · simp only [natListSum_cons]; omega
      · have h := ih hl; simp only [natListSum_cons]; omega

/-- Strict inequality on `natListSum` when pointwise `<=` holds and one member is strictly smaller. -/
theorem natListSum_lt_of_le_of_lt {α : Type} [DecidableEq α] {l : List α} {f g : α → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) {a : α} (ha : a ∈ l) (hlt : f a < g a) :
    natListSum l f < natListSum l g := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rcases List.mem_cons.mp ha with rfl | hl
      · have htail := natListSum_le (fun y hy => hle y (List.mem_cons_of_mem a hy))
        simp only [natListSum_cons]; omega
      · have hhead := hle x List.mem_cons_self
        have htail := ih (fun y hy => hle y (List.mem_cons_of_mem x hy)) hl
        simp only [natListSum_cons]; omega

/-- Pigeonhole witness on `natListSum`: if `natListSum l f < natListSum l g`, some `a in l` has `f a < g a`. -/
theorem exists_lt_of_natListSum_lt {α : Type} {l : List α} {f g : α → Nat}
    (hlt : natListSum l f < natListSum l g) : ∃ a ∈ l, f a < g a := by
  induction l with
  | nil => simp at hlt
  | cons x l ih =>
      simp only [natListSum_cons] at hlt
      by_cases hx : f x < g x
      · exact ⟨x, List.mem_cons_self, hx⟩
      · have htl : natListSum l f < natListSum l g := by omega
        obtain ⟨a, ha, hal⟩ := ih htl
        exact ⟨a, List.mem_cons_of_mem x ha, hal⟩

/-- Injective reindexing upper bound for `natListSum` on `Nodup` lists. -/
theorem natListSum_le_of_inj {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hnd₁ : l₁.Nodup)
    (φ : α → β) (f : α → Nat) (g : β → Nat)
    (hmem : ∀ a ∈ l₁, f a > 0 → φ a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, f a₁ > 0 → f a₂ > 0 → φ a₁ = φ a₂ → a₁ = a₂)
    (hle : ∀ a ∈ l₁, f a > 0 → f a ≤ g (φ a)) :
    natListSum l₁ f ≤ natListSum l₂ g := by
  induction l₁ generalizing g with
  | nil => simp
  | cons a l₁ ih =>
      rw [List.nodup_cons] at hnd₁
      simp only [natListSum_cons]
      by_cases hfa : f a = 0
      · rw [hfa, Nat.zero_add]
        exact ih hnd₁.2 g
          (fun x hx hfx => hmem x (List.mem_cons_of_mem a hx) hfx)
          (fun x₁ hx₁ x₂ hx₂ hf₁ hf₂ heq =>
            hinj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂) hf₁ hf₂ heq)
          (fun x hx hfx => hle x (List.mem_cons_of_mem a hx) hfx)
      · have hpos : f a > 0 := by omega
        have hφa : φ a ∈ l₂ := hmem a List.mem_cons_self hpos
        have hle_a : f a ≤ g (φ a) := hle a List.mem_cons_self hpos
        let g' : β → Nat := fun b => if b = φ a then 0 else g b
        have hrec : natListSum l₁ f ≤ natListSum l₂ g' := by
          apply ih hnd₁.2 g'
          · intro x hx hfx; exact hmem x (List.mem_cons_of_mem a hx) hfx
          · intro x₁ hx₁ x₂ hx₂ hf₁ hf₂ heq
            exact hinj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂) hf₁ hf₂ heq
          · intro x hx hfx
            have hne : φ x ≠ φ a := by
              intro heq
              have hxa := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hfx hpos heq
              exact hnd₁.1 (hxa ▸ hx)
            simp only [g', hne, ↓reduceIte]
            exact hle x (List.mem_cons_of_mem a hx) hfx
        have hsplit : g (φ a) + natListSum l₂ (fun b => if b = φ a then 0 else g b) ≤ natListSum l₂ g := by
          clear ih hrec hle_a hmem hinj hle hnd₁ hpos hfa
          induction l₂ with
          | nil => cases hφa
          | cons b l₂ ih₂ =>
              simp only [natListSum_cons]
              by_cases hba : b = φ a
              · subst hba
                have htl : natListSum l₂ (fun y => if y = φ a then 0 else g y) ≤ natListSum l₂ g :=
                  natListSum_le fun y _ => by split <;> omega
                simp only [↓reduceIte]; omega
              · have hm : φ a ∈ l₂ := (List.mem_cons.mp hφa).resolve_left (Ne.symm hba)
                have htl := ih₂ hm
                simp only [hba, ↓reduceIte]; omega
        change natListSum l₁ f ≤ natListSum l₂ (fun b => if b = φ a then 0 else g b) at hrec
        omega

/-- Sum of an `Int`-valued function over a list. -/
def intListSum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + intListSum l f

/-- `intListSum` on the empty list is `0`. -/
@[simp] theorem intListSum_nil {α : Type} (f : α → Int) : intListSum [] f = 0 := rfl

/-- `intListSum` on a cons cell splits off the head. -/
@[simp] theorem intListSum_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    intListSum (a :: l) f = f a + intListSum l f := rfl

/-- Pointwise agreement on list members implies equal `intListSum`. -/
theorem intListSum_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : intListSum l f = intListSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [intListSum_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

/-- `intListSum` of the constant zero function is `0`. -/
theorem intListSum_zero {α : Type} (l : List α) : intListSum l (fun _ => 0) = 0 := by
  induction l with | nil => rfl | cons _ l ih => simp [ih]

/-- `intListSum` vanishes when every list element maps to `0`. -/
theorem intListSum_eq_zero_of_forall {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, f x = 0) : intListSum l f = 0 := by
  rw [intListSum_congr h, intListSum_zero]

/-- `intListSum` is additive in the summand function. -/
theorem intListSum_add {α : Type} (l : List α) (f g : α → Int) :
    intListSum l (fun x => f x + g x) = intListSum l f + intListSum l g := by
  induction l with | nil => rfl | cons a l ih => simp only [intListSum_cons, ih]; omega

/-- `intListSum` preserves subtraction in the summand function. -/
theorem intListSum_sub {α : Type} (l : List α) (f g : α → Int) :
    intListSum l (fun x => f x - g x) = intListSum l f - intListSum l g := by
  induction l with | nil => rfl | cons a l ih => simp only [intListSum_cons, ih]; omega

/-- Pointwise `<=` on list members implies `intListSum l f <= intListSum l g`. -/
theorem intListSum_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : intListSum l f ≤ intListSum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
      have := h a List.mem_cons_self; have := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [intListSum_cons]; omega

/-- Nonnegativity on all members implies `0 <= intListSum l f`. -/
theorem intListSum_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ intListSum l f := by
  rw [← intListSum_zero l]; exact intListSum_le h

/-- A constant factor on the left pulls out of `intListSum`. -/
theorem intListSum_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    c * intListSum l f = intListSum l (fun x => c * f x) := by
  induction l with | nil => simp | cons a l ih => simp [Int.mul_add, ih]

/-- A constant factor on the right pulls out of `intListSum`. -/
theorem intListSum_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    intListSum l f * c = intListSum l (fun x => f x * c) := by
  induction l with | nil => simp | cons a l ih => simp [Int.add_mul, ih]

/-- Order of nested `intListSum`s commutes. -/
theorem intListSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    intListSum l₁ (fun a => intListSum l₂ (fun b => f a b)) =
      intListSum l₂ (fun b => intListSum l₁ (fun a => f a b)) := by
  induction l₁ with | nil => simp [intListSum_zero] | cons a l₁ ih => simp only [intListSum_cons, ih, ← intListSum_add]

/-- On a `Nodup` list, isolating `a in l` splits `intListSum`. -/
theorem intListSum_split_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → Int) {a : α} (ha : a ∈ l) :
    intListSum l f = f a + intListSum l (fun x => if x = a then 0 else f x) := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
      rw [List.nodup_cons] at hnd
      simp only [intListSum_cons]
      by_cases hxa : x = a
      · subst hxa
        have htail : intListSum l (fun y => if y = x then 0 else f y) = intListSum l f :=
          intListSum_congr fun y hy => by
            have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
            simp [hyx]
        simp [htail]
      · have hal : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hrec := ih hnd.2 hal
        simp only [hxa, ↓reduceIte]
        omega

/-- On a `Nodup` list, if `f` vanishes away from `a in l`, then `intListSum l f = f a`. -/
theorem intListSum_eq_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hf : ∀ x ∈ l, x ≠ a → f x = 0) :
    intListSum l f = f a := by
  rw [intListSum_split_mem hnd f ha]
  have hz : intListSum l (fun x => if x = a then 0 else f x) = 0 :=
    intListSum_eq_zero_of_forall fun x hx => by
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, hf x hx hxa]
  omega

/-- Casting `natListSum` to `Int` equals `intListSum` of cast terms. -/
theorem intListSum_natCast {α : Type} (l : List α) (f : α → Nat) :
    ((natListSum l f : Nat) : Int) = intListSum l (fun x => ((f x : Nat) : Int)) := by
  induction l with | nil => rfl | cons a l ih => simp only [natListSum_cons, intListSum_cons, Int.natCast_add, ih]

/-- Casting `natListSum` to `Rat` equals `ratListSum` of cast terms. -/
theorem ratListSum_natCast_local {α : Type} (l : List α) (f : α → Nat) :
    ((natListSum l f : Nat) : Rat) = ratListSum l (fun x => ((f x : Nat) : Rat)) := by
  induction l with | nil => rfl | cons a l ih => simp only [natListSum_cons, ratListSum_cons, Rat.natCast_add, ih]

/-- Casting `intListSum` to `Rat` equals `ratListSum` of cast terms. -/
theorem ratListSum_intCast {α : Type} (l : List α) (f : α → Int) :
    ((intListSum l f : Int) : Rat) = ratListSum l (fun x => ((f x : Int) : Rat)) := by
  induction l with | nil => rfl | cons a l ih => simp only [intListSum_cons, ratListSum_cons, Rat.intCast_add, ih]

/-- Bijective reindexing equality for `intListSum` across `Nodup` lists when `g` vanishes outside `φ(l₁)`. -/
theorem intListSum_reindex_inj {α β : Type} [DecidableEq β]
    {l₁ : List α} {l₂ : List β} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (φ : α → β) (f : α → Int) (g : β → Int)
    (hmem : ∀ a ∈ l₁, φ a ∈ l₂)
    (hinj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, φ a₁ = φ a₂ → a₁ = a₂)
    (heq : ∀ a ∈ l₁, f a = g (φ a))
    (hout : ∀ b ∈ l₂, (∀ a ∈ l₁, φ a ≠ b) → g b = 0) :
    intListSum l₁ f = intListSum l₂ g := by
  induction l₁ generalizing g with
  | nil =>
      symm
      exact intListSum_eq_zero_of_forall fun b hb => hout b hb (fun _ ha => nomatch ha)
  | cons a l₁ ih =>
      rw [List.nodup_cons] at hnd₁
      simp only [intListSum_cons]
      have hφa : φ a ∈ l₂ := hmem a List.mem_cons_self
      rw [intListSum_split_mem hnd₂ g hφa]
      rw [heq a List.mem_cons_self]
      congr 1
      apply ih hnd₁.2 (fun b => if b = φ a then 0 else g b)
      · intro x hx; exact hmem x (List.mem_cons_of_mem a hx)
      · intro x₁ hx₁ x₂ hx₂ h
        exact hinj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂) h
      · intro x hx
        have hne : φ x ≠ φ a := by
          intro h
          have hxa := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self h
          exact hnd₁.1 (hxa ▸ hx)
        simp only [hne, ↓reduceIte]
        exact heq x (List.mem_cons_of_mem a hx)
      · intro b hb hnot
        by_cases hba : b = φ a
        · simp [hba]
        · simp only [hba, ↓reduceIte]
          apply hout b hb
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxl
          · exact Ne.symm hba
          · exact hnot x hxl

/-! ## Section 2: Finite Multidigraphs, `M_in`, `M_sp`, and `b`-Branchings -/

/-- A finite multidigraph `D = (V, A)` on vertex set `Fin n` with `m` indexed arcs
`a : Fin m` having tail `src a` and head `dst a`. Parallel arcs and self-loops are supported. -/
structure Digraph (n : Nat) where
  -- Number of directed arcs in `D`.
  m : Nat
  -- Initial vertex (tail) of each arc `a : Fin m`.
  src : Fin m → Fin n
  -- Terminal vertex (head) of each arc `a : Fin m`.
  dst : Fin m → Fin n

/-- Positivity condition `b in Z_{++}^V`: every vertex `v : Fin n` has `b v >= 1`. -/
def PosCap (n : Nat) (b : Fin n → Nat) : Prop :=
  ∀ v : Fin n, 1 ≤ b v

/-- Capacity sum `b(X) = sum_{v in X} b(v)` for a vertex subset `X : Fin n -> Bool`. -/
def capSum {n : Nat} (b : Fin n → Nat) (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange n) (fun v => if X v then b v else 0)

/-- Cardinality `|X|` of a boolean vertex predicate `X : Fin n -> Bool`. -/
def vertCard {n : Nat} (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange n) (fun v => if X v then 1 else 0)

/-- If `b` is positive and `X` is nonempty, then `1 <= capSum b X`. -/
theorem capSum_pos_of_nonempty {n : Nat} {b : Fin n → Nat} (hb : PosCap n b)
    {X : Fin n → Bool} {v : Fin n} (hv : X v = true) : 1 ≤ capSum b X := by
  have h1 : (if X v then b v else 0) ≤ capSum b X :=
    le_natListSum_of_mem (List.mem_finRange v) (fun w => if X w then b w else 0)
  have h2 := hb v
  simp only [hv, ↓reduceIte] at h1
  omega

/-- Monotonicity of `capSum` under subset inclusion. -/
theorem capSum_mono {n : Nat} (b : Fin n → Nat) {X Y : Fin n → Bool}
    (hsub : ∀ v, X v = true → Y v = true) : capSum b X ≤ capSum b Y := by
  apply natListSum_le
  intro v _
  cases hXv : X v with
  | false => simp
  | true => simp [hsub v hXv]

/-- Modularity of `capSum`: `b(X) + b(Y) = b(X U Y) + b(X cap Y)`. -/
theorem capSum_modular {n : Nat} (b : Fin n → Nat) (X Y : Fin n → Bool) :
    capSum b X + capSum b Y =
      capSum b (fun v => X v || Y v) + capSum b (fun v => X v && Y v) := by
  unfold capSum
  rw [← natListSum_add, ← natListSum_add]
  apply natListSum_congr
  intro v _
  cases hX : X v <;> cases hY : Y v <;> simp [hX, hY]

/-- `capSum` splits additively across any partition `(X, Y)` of `X U Y` when `X` and `Y` are disjoint. -/
theorem capSum_disjoint_union {n : Nat} (b : Fin n → Nat) {X Y : Fin n → Bool}
    (hdisj : ∀ v, !(X v && Y v) = true) :
    capSum b (fun v => X v || Y v) = capSum b X + capSum b Y := by
  have hm := capSum_modular b X Y
  have hz : capSum b (fun v => X v && Y v) = 0 := by
    apply natListSum_eq_zero_of_forall
    intro v _
    have h := hdisj v
    cases hX : X v <;> cases hY : Y v <;> simp [hX, hY] at h ⊢
  omega

/-- Indegree `d_F^-(v)` of vertex `v` in arc subset `F : Fin D.m -> Bool`. -/
def dIn {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (v : Fin n) : Nat :=
  natListSum (List.finRange D.m) (fun a => if F a && (D.dst a == v) then 1 else 0)

/-- Cut indegree `d_F^-(X)` of vertex subset `X`: number of arcs in `F` from `V \ X` to `X`. -/
def cutIn {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange D.m) (fun a => if F a && !X (D.src a) && X (D.dst a) then 1 else 0)

/-- Induced arc count `|F[X]|`: number of arcs in `F` with both endpoints in `X`. -/
def inducedCount {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (X : Fin n → Bool) : Nat :=
  natListSum (List.finRange D.m) (fun a => if F a && X (D.src a) && X (D.dst a) then 1 else 0)

/-- Arc-subset cardinality `|F|`. -/
def arcCard {m : Nat} (F : Fin m → Bool) : Nat :=
  natListSum (List.finRange m) (fun a => if F a then 1 else 0)

/-- Induced arc subset `F[X] : Fin D.m -> Bool`. -/
def inducedSub {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (X : Fin n → Bool) : Fin D.m → Bool :=
  fun a => F a && X (D.src a) && X (D.dst a)

/-- `arcCard (inducedSub D F X) = inducedCount D F X`. -/
theorem arcCard_inducedSub {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (X : Fin n → Bool) :
    arcCard (inducedSub D F X) = inducedCount D F X := rfl

/-- Fundamental identity: `d_F^-(X) + |F[X]| = sum_{v in X} d_F^-(v)`. -/
theorem cutIn_add_inducedCount {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (X : Fin n → Bool) :
    cutIn D F X + inducedCount D F X =
      natListSum (List.finRange n) (fun v => if X v then dIn D F v else 0) := by
  unfold cutIn inducedCount dIn
  rw [← natListSum_add]
  have hrhs : natListSum (List.finRange n)
      (fun v => if X v then natListSum (List.finRange D.m)
        (fun a => if F a && (D.dst a == v) then 1 else 0) else 0) =
      natListSum (List.finRange n) (fun v => natListSum (List.finRange D.m)
        (fun a => if X v && F a && (D.dst a == v) then 1 else 0)) := by
    apply natListSum_congr
    intro v _
    cases hXv : X v with
    | false => simp [natListSum_zero]
    | true => simp
  rw [hrhs, natListSum_swap]
  apply natListSum_congr
  intro a _
  have hsingle : natListSum (List.finRange n)
      (fun v => if X v && F a && (D.dst a == v) then 1 else 0) =
      (if X (D.dst a) && F a then 1 else 0) := by
    rw [natListSum_eq_single (List.nodup_finRange n) (List.mem_finRange (D.dst a))]
    · simp
    · intro v _ hne
      have hbeq : (D.dst a == v) = false := beq_false_of_ne (Ne.symm hne)
      simp [hbeq]
  rw [hsingle]
  cases F a <;> cases X (D.src a) <;> cases X (D.dst a) <;> rfl

/-- Sum of vertex indegrees over all `v : Fin n` equals `arcCard F`. -/
theorem sum_dIn_eq_arcCard {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) :
    natListSum (List.finRange n) (fun v => dIn D F v) = arcCard F := by
  have h := cutIn_add_inducedCount D F (fun _ => true)
  have hcut : cutIn D F (fun _ => true) = 0 :=
    natListSum_eq_zero_of_forall fun a _ => by simp
  have hind : inducedCount D F (fun _ => true) = arcCard F :=
    natListSum_congr fun a _ => by cases F a <;> rfl
  simp only [↓reduceIte] at h
  omega

/-- Monotonicity of `inducedCount` in the arc subset `F`. -/
theorem inducedCount_mono_arc {n : Nat} (D : Digraph n) {F₁ F₂ : Fin D.m → Bool}
    (hsub : ∀ a, F₁ a = true → F₂ a = true) (X : Fin n → Bool) :
    inducedCount D F₁ X ≤ inducedCount D F₂ X := by
  apply natListSum_le
  intro a _
  cases h1 : F₁ a with
  | false => simp
  | true => simp [hsub a h1]

/-- Monotonicity of `dIn` in the arc subset `F`. -/
theorem dIn_mono_arc {n : Nat} (D : Digraph n) {F₁ F₂ : Fin D.m → Bool}
    (hsub : ∀ a, F₁ a = true → F₂ a = true) (v : Fin n) :
    dIn D F₁ v ≤ dIn D F₂ v := by
  apply natListSum_le
  intro a _
  cases h1 : F₁ a with
  | false => simp
  | true => simp [hsub a h1]

/-- Removing one arc `a0` from `F` decreases `inducedCount D F X` by `1` iff `a0 in F[X]`. -/
theorem inducedCount_erase {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (a0 : Fin D.m)
    (X : Fin n → Bool) :
    inducedCount D (fun e => if e = a0 then false else F e) X +
      (if F a0 && X (D.src a0) && X (D.dst a0) then 1 else 0) = inducedCount D F X := by
  unfold inducedCount
  rw [natListSum_split_mem (List.nodup_finRange D.m)
    (fun a => if F a && X (D.src a) && X (D.dst a) then 1 else 0) (List.mem_finRange a0)]
  rw [Nat.add_comm]
  congr 1
  apply natListSum_congr
  intro a _
  by_cases ha : a = a0 <;> simp [ha]

/-- Indegree-matroid independence `I_in` (Eq. `(1)`): `d_F^-(v) <= b(v)` for all `v : Fin n`. -/
def IsInIndep {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool) : Prop :=
  ∀ v : Fin n, dIn D F v ≤ b v

/-- Sparsity-matroid independence `I_sp` (Eq. `(2)`): `|F[X]| <= b(X) - 1` for all nonempty `X <= V`. -/
def IsSparsityIndep {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool) : Prop :=
  ∀ X : Fin n → Bool, (∃ v : Fin n, X v = true) → inducedCount D F X + 1 ≤ capSum b X

/-- A `b`-branching is a common independent set `F in I_in cap I_sp`. -/
def IsBBranching {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool) : Prop :=
  IsInIndep D b F ∧ IsSparsityIndep D b F

/-- Circuit of the sparsity matroid `M_sp`: dependent, yet removing any single arc restores `I_sp`. -/
def IsSparsityCircuit {n : Nat} (D : Digraph n) (b : Fin n → Nat) (C : Fin D.m → Bool) : Prop :=
  ¬ IsSparsityIndep D b C ∧
    ∀ a : Fin D.m, C a = true → IsSparsityIndep D b (fun e => if e = a then false else C e)

/-- The empty arc set is always a `b`-branching when `b` is positive. -/
theorem empty_isBBranching {n : Nat} (D : Digraph n) {b : Fin n → Nat} (hb : PosCap n b) :
    IsBBranching D b (fun _ => false) := by
  refine ⟨fun v => ?_, fun X ⟨v, hv⟩ => ?_⟩
  · have h0 : dIn D (fun _ => false) v = 0 := natListSum_eq_zero_of_forall fun _ _ => by simp
    omega
  · have h0 : inducedCount D (fun _ => false) X = 0 :=
      natListSum_eq_zero_of_forall fun _ _ => by simp
    have hpos := capSum_pos_of_nonempty hb hv
    omega

/-- Downward closure of `IsInIndep`. -/
theorem isInIndep_subset {n : Nat} {D : Digraph n} {b : Fin n → Nat} {F₁ F₂ : Fin D.m → Bool}
    (hsub : ∀ a, F₁ a = true → F₂ a = true) (h2 : IsInIndep D b F₂) : IsInIndep D b F₁ :=
  fun v => Nat.le_trans (dIn_mono_arc D hsub v) (h2 v)

/-- Downward closure of `IsSparsityIndep`. -/
theorem isSparsityIndep_subset {n : Nat} {D : Digraph n} {b : Fin n → Nat} {F₁ F₂ : Fin D.m → Bool}
    (hsub : ∀ a, F₁ a = true → F₂ a = true) (h2 : IsSparsityIndep D b F₂) : IsSparsityIndep D b F₁ :=
  fun X hne => Nat.le_trans (Nat.add_le_add_right (inducedCount_mono_arc D hsub X) 1) (h2 X hne)

/-- Downward closure of `IsBBranching`. -/
theorem isBBranching_subset {n : Nat} {D : Digraph n} {b : Fin n → Nat} {F₁ F₂ : Fin D.m → Bool}
    (hsub : ∀ a, F₁ a = true → F₂ a = true) (h2 : IsBBranching D b F₂) : IsBBranching D b F₁ :=
  ⟨isInIndep_subset hsub h2.1, isSparsityIndep_subset hsub h2.2⟩

/-- Upper bound `(11)` from `IsInIndep`: `|F[Y]| <= sum_{v in Y} d_F^-(v) <= b(Y)`. -/
theorem inducedCount_le_capSum_of_inIndep {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    {F : Fin D.m → Bool} (hin : IsInIndep D b F) (Y : Fin n → Bool) :
    inducedCount D F Y ≤ capSum b Y := by
  have hid := cutIn_add_inducedCount D F Y
  have hle : natListSum (List.finRange n) (fun v => if Y v then dIn D F v else 0) ≤ capSum b Y := by
    apply natListSum_le
    intro v _
    cases Y v <;> simp [hin v]
  omega

/-! ## Section 3: Directed Reachability, Strong Components, and Lemma 6 -/

/-- Bounded-length directed reachability in `(V, F)`. -/
inductive ReachSteps {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) : Nat → Fin n → Fin n → Prop
  -- Zero-step reflexivity `u ->* u`.
  | refl (u : Fin n) : ReachSteps D F 0 u u
  -- One directed arc `(w, v) in F` extending a `k`-step path `u ->* w`.
  | step {k : Nat} {u w v : Fin n} (h : ReachSteps D F k u w)
      (a : Fin D.m) (hF : F a = true) (hsrc : D.src a = w) (hdst : D.dst a = v) :
      ReachSteps D F (k + 1) u v

/-- Directed reachability `u ->* v` in `(V, F)`. -/
def Reach {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (u v : Fin n) : Prop :=
  ∃ k : Nat, ReachSteps D F k u v

/-- `Reach` is reflexive. -/
theorem reach_refl {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (u : Fin n) : Reach D F u u :=
  ⟨0, ReachSteps.refl u⟩

/-- `Reach` is transitive. -/
theorem reach_trans {n : Nat} {D : Digraph n} {F : Fin D.m → Bool} {u w v : Fin n}
    (h1 : Reach D F u w) (h2 : Reach D F w v) : Reach D F u v := by
  obtain ⟨k₂, p₂⟩ := h2
  induction p₂ with
  | refl _ => exact h1
  | step _ a hF hsrc hdst ih =>
      obtain ⟨k, p⟩ := ih h1
      exact ⟨k + 1, ReachSteps.step p a hF hsrc hdst⟩

/-- Computable `k`-step reachability table in `(V, F)` from source `u`. -/
def reachStepSet {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (u : Fin n) : Nat → (Fin n → Bool)
  | 0 => fun x => x == u
  | k + 1 =>
      let prev := reachStepSet D F u k
      fun x => prev x || (List.finRange D.m).any (fun a => F a && prev (D.src a) && (D.dst a == x))

/-- Soundness of `reachStepSet`: every vertex marked `true` is `Reach`-reachable from `u`. -/
theorem reach_of_reachStepSet {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (u : Fin n) :
    ∀ k v, reachStepSet D F u k v = true → Reach D F u v := by
  intro k
  induction k with
  | zero =>
      intro v hv
      have hvu : v = u := by simpa [reachStepSet] using hv
      subst hvu; exact reach_refl D F v
  | succ k ih =>
      intro v hv
      simp only [reachStepSet, Bool.or_eq_true, List.any_eq_true] at hv
      rcases hv with hprev | ⟨a, _, ha⟩
      · exact ih v hprev
      · simp only [Bool.and_eq_true, beq_iff_eq] at ha
        obtain ⟨⟨hFa, hsrc⟩, hdst⟩ := ha
        obtain ⟨len, plen⟩ := ih (D.src a) hsrc
        exact ⟨len + 1, ReachSteps.step plen a hFa rfl hdst⟩

/-- Monotonicity of `reachStepSet` in step count `k`. -/
theorem reachStepSet_mono {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (u : Fin n)
    (k : Nat) (v : Fin n) (h : reachStepSet D F u k v = true) :
    reachStepSet D F u (k + 1) v = true := by
  simp only [reachStepSet, Bool.or_eq_true]
  exact Or.inl h

/-- Monotonicity of `vertCard` under subset inclusion. -/
theorem vertCard_mono {n : Nat} {X Y : Fin n → Bool} (h : ∀ v, X v = true → Y v = true) :
    vertCard X ≤ vertCard Y := by
  apply natListSum_le
  intro v _
  cases hX : X v with
  | false => simp
  | true => simp [h v hX]

/-- Strict increase of `vertCard` when `X <= Y` and some vertex is in `Y \ X`. -/
theorem vertCard_lt_of_ssubset {n : Nat} {X Y : Fin n → Bool}
    (hsub : ∀ v, X v = true → Y v = true) {w : Fin n} (hXw : X w = false) (hYw : Y w = true) :
    vertCard X < vertCard Y := by
  apply natListSum_lt_of_le_of_lt (a := w)
  · intro v _
    cases hXv : X v with
    | false => simp
    | true => simp [hsub v hXv]
  · exact List.mem_finRange w
  · simp [hXw, hYw]

/-- `vertCard X <= n` for every `X : Fin n -> Bool`. -/
theorem vertCard_le_n {n : Nat} (X : Fin n → Bool) : vertCard X ≤ n := by
  have h1 : vertCard X ≤ natListSum (List.finRange n) (fun _ => 1) :=
    natListSum_le fun v _ => by cases X v <;> simp
  have h2 : natListSum (List.finRange n) (fun _ => 1) = n := by
    have hlen : ∀ (l : List (Fin n)), natListSum l (fun _ => 1) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ l ih => simp [ih]; omega
    rw [hlen, List.length_finRange]
  omega

private theorem reachStepSet_fixpoint_exists {n : Nat} (D : Digraph n) (F : Fin D.m → Bool)
    (u : Fin n) :
    ∀ k, (∀ j, j < k → vertCard (reachStepSet D F u j) < vertCard (reachStepSet D F u (j + 1))) →
      k + 1 ≤ vertCard (reachStepSet D F u k) := by
  intro k
  induction k with
  | zero =>
      intro _
      have h1 : (if reachStepSet D F u 0 u then 1 else 0) ≤ vertCard (reachStepSet D F u 0) :=
        le_natListSum_of_mem (List.mem_finRange u) (fun x => if reachStepSet D F u 0 x then 1 else 0)
      simp [reachStepSet] at h1
      exact h1
  | succ k ih =>
      intro hstrict
      have hprev := ih (fun j hj => hstrict j (by omega))
      have hstep := hstrict k (by omega)
      omega

private theorem reachStepSet_closed_find {n : Nat} (D : Digraph n) (F : Fin D.m → Bool)
    (u : Fin n) : ∀ k, ¬ (∀ j, j < k →
      vertCard (reachStepSet D F u j) < vertCard (reachStepSet D F u (j + 1))) →
    ∃ j, j < k ∧ ¬ (vertCard (reachStepSet D F u j) < vertCard (reachStepSet D F u (j + 1)))
  | 0, h => False.elim (h fun _ hj => by omega)
  | k + 1, h =>
      if hk : vertCard (reachStepSet D F u k) < vertCard (reachStepSet D F u (k + 1)) then
        have hprev : ¬ (∀ j, j < k →
            vertCard (reachStepSet D F u j) < vertCard (reachStepSet D F u (j + 1))) := fun hp =>
          h fun j hj =>
            if hjk : j < k then hp j hjk
            else by
              have hjk' : j = k := by omega
              subst hjk'
              exact hk
        let ⟨j, hjk, hj⟩ := reachStepSet_closed_find D F u k hprev
        ⟨j, by omega, hj⟩
      else ⟨k, by omega, hk⟩

/-- After `n` iterations, `reachStepSet D F u n` is closed under outgoing arcs in `F`. -/
theorem reachStepSet_closed {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (u : Fin n)
    (a : Fin D.m) (hF : F a = true) (hsrc : reachStepSet D F u n (D.src a) = true) :
    reachStepSet D F u n (D.dst a) = true := by
  have hex : ∃ j, j < n ∧
      ¬ (vertCard (reachStepSet D F u j) < vertCard (reachStepSet D F u (j + 1))) := by
    by_cases hall : ∀ j, j < n → vertCard (reachStepSet D F u j) < vertCard (reachStepSet D F u (j + 1))
    · have := reachStepSet_fixpoint_exists D F u n hall; have := vertCard_le_n (reachStepSet D F u n); omega
    · exact reachStepSet_closed_find D F u n hall
  obtain ⟨j, hjn, hnotlt⟩ := hex
  have heq_step : ∀ v, reachStepSet D F u (j + 1) v = reachStepSet D F u j v := fun v => by
    cases hvj : reachStepSet D F u j v with
    | true => exact reachStepSet_mono D F u j v hvj
    | false =>
        cases hvj1 : reachStepSet D F u (j + 1) v with
        | false => rfl
        | true => exact False.elim (hnotlt (vertCard_lt_of_ssubset (reachStepSet_mono D F u j) hvj hvj1))
  have hstab : ∀ d v, reachStepSet D F u (j + d) v = reachStepSet D F u j v := by
    intro d
    induction d with
    | zero => intro v; rfl
    | succ d ih =>
        intro v
        have hstep : reachStepSet D F u (j + d + 1) v = reachStepSet D F u (j + 1) v := by
          simp only [reachStepSet, ih v]; congr 1
          induction (List.finRange D.m) with
          | nil => rfl
          | cons e l ihl => simp [ih (D.src e), ihl]
        rw [← Nat.add_assoc, hstep, heq_step v]
  have hdn : j + (n - j) = n := by omega
  have hsrc_j : reachStepSet D F u j (D.src a) = true := by
    have hs := hstab (n - j) (D.src a); rw [hdn] at hs; rwa [← hs]
  have hdst_j1 : reachStepSet D F u (j + 1) (D.dst a) = true := by
    simp only [reachStepSet, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨a, List.mem_finRange a, by simp [hF, hsrc_j]⟩
  have hd := hstab (n - j) (D.dst a)
  rw [hdn] at hd; rw [hd, ← heq_step (D.dst a)]; exact hdst_j1

/-- A strong component `X` of `(V, F)`: nonempty, strongly connected, and maximal. -/
def IsStrongComponent {n : Nat} (D : Digraph n) (F : Fin D.m → Bool) (X : Fin n → Bool) : Prop :=
  (∃ v : Fin n, X v = true) ∧
  (∀ u v : Fin n, X u = true → X v = true → Reach D F u v) ∧
  (∀ u v : Fin n, X u = true → Reach D F u v → Reach D F v u → X v = true)

/-- If `cutIn D F X = 0`, no arc in `F` enters `X` from outside `X`. -/
theorem no_arc_entering_of_cutIn_zero {n : Nat} {D : Digraph n} {F : Fin D.m → Bool}
    {X : Fin n → Bool} (hcut : cutIn D F X = 0) (a : Fin D.m)
    (hF : F a = true) (hdst : X (D.dst a) = true) : X (D.src a) = true := by
  have hle : (if F a && !X (D.src a) && X (D.dst a) then 1 else 0) ≤ cutIn D F X :=
    le_natListSum_of_mem (List.mem_finRange a)
      (fun e => if F e && !X (D.src e) && X (D.dst e) then 1 else 0)
  cases hsrc : X (D.src a) with
  | true => rfl
  | false => simp [hF, hsrc, hdst] at hle; omega

/-- If `cutIn D F X = 0`, any directed path in `(V, F)` ending in `X` starts in `X`. -/
theorem reach_back_closed_of_cutIn_zero {n : Nat} {D : Digraph n} {F : Fin D.m → Bool}
    {X : Fin n → Bool} (hcut : cutIn D F X = 0) {u v : Fin n}
    (hreach : Reach D F u v) (hv : X v = true) : X u = true := by
  obtain ⟨k, p⟩ := hreach
  induction p with
  | refl _ => exact hv
  | step _ a hF hsrc hdst ih =>
      have hw : X (D.src a) = true := no_arc_entering_of_cutIn_zero hcut a hF (hdst ▸ hv)
      exact ih (hsrc ▸ hw)

/-- Cut characterization of strong components (used in Lemma 6 lines `(13)` and `(15)`):
if `X` is nonempty, `d_F^-(X) = 0`, and `d_F^-(X') >= 1` for every nonempty proper `X' < X`,
then `X` is a strong component of `(V, F)`. -/
theorem isStrongComponent_of_cutIn {n : Nat} {D : Digraph n} {F : Fin D.m → Bool}
    {X : Fin n → Bool} (hne : ∃ v : Fin n, X v = true)
    (hcut0 : cutIn D F X = 0)
    (hcut_prop : ∀ X' : Fin n → Bool, (∃ v, X' v = true) →
      (∀ v, X' v = true → X v = true) →
      (∃ v, X v = true ∧ X' v = false) → 1 ≤ cutIn D F X') :
    IsStrongComponent D F X := by
  refine ⟨hne, ?_, ?_⟩
  · intro u v hu hv
    let R := reachStepSet D F u n
    have hRu : R u = true := by
      have h0 : reachStepSet D F u 0 u = true := by simp [reachStepSet]
      have hmono : ∀ k, reachStepSet D F u k u = true := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih => exact reachStepSet_mono D F u k u ih
      exact hmono n
    let X' : Fin n → Bool := fun w => X w && !R w
    have hX'_cut0 : cutIn D F X' = 0 := by
      apply natListSum_eq_zero_of_forall
      intro a _
      cases hFa : F a with
      | false => simp
      | true =>
          cases hdst : X' (D.dst a) with
          | false => simp
          | true =>
              simp only [X', Bool.and_eq_true, Bool.not_eq_true'] at hdst
              have hsrcX : X (D.src a) = true :=
                no_arc_entering_of_cutIn_zero hcut0 a hFa hdst.1
              cases hsrcR : R (D.src a) with
              | false => simp [X', hsrcX, hsrcR]
              | true =>
                  have hdstR : R (D.dst a) = true :=
                    reachStepSet_closed D F u a hFa hsrcR
                  rw [hdst.2] at hdstR; cases hdstR
    have hRv : R v = true := by
      cases hRv_case : R v with
      | true => rfl
      | false =>
          exfalso
          have hge1 : 1 ≤ cutIn D F X' := by
            apply hcut_prop X'
            · exact ⟨v, by simp [X', hv, hRv_case]⟩
            · intro w hw; simp only [X', Bool.and_eq_true] at hw; exact hw.1
            · exact ⟨u, hu, by simp [X', hRu]⟩
          omega
    exact reach_of_reachStepSet D F u n v hRv
  · intro u v hu _ hvu
    exact reach_back_closed_of_cutIn_zero hcut0 hvu hu

/-- Any nonempty subset `X` of `(V, F)` with `|F[X]| = b(X)` under `F in I_in` has `cutIn D F X = 0`
and saturated indegree `dIn D F v = b v` for all `v in X`. -/
theorem tight_set_cutIn_zero_and_sat {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    {F : Fin D.m → Bool} (hin : IsInIndep D b F) {X : Fin n → Bool}
    (htight : inducedCount D F X = capSum b X) :
    cutIn D F X = 0 ∧ ∀ v : Fin n, X v = true → dIn D F v = b v := by
  have hid := cutIn_add_inducedCount D F X
  have hle : natListSum (List.finRange n) (fun v => if X v then dIn D F v else 0) ≤ capSum b X := by
    apply natListSum_le
    intro v _
    cases X v <;> simp [hin v]
  have hcut : cutIn D F X = 0 := by omega
  have hsum_eq : natListSum (List.finRange n) (fun v => if X v then dIn D F v else 0) = capSum b X := by
    omega
  refine ⟨hcut, fun v hv => ?_⟩
  by_cases heq : dIn D F v = b v
  · exact heq
  · exfalso
    have hlt_v : dIn D F v < b v := by have := hin v; omega
    have hlt_sum : natListSum (List.finRange n) (fun w => if X w then dIn D F w else 0) < capSum b X := by
      apply natListSum_lt_of_le_of_lt (a := v)
      · intro w _; cases X w <;> simp [hin w]
      · exact List.mem_finRange v
      · simp [hv, hlt_v]
    omega

private theorem exists_of_not_forall_fin {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (h : ¬ ∀ v : Fin n, P v) : ∃ v : Fin n, ¬ P v := by
  have haux : ∀ l : List (Fin n), (¬ ∀ v ∈ l, P v) → ∃ v ∈ l, ¬ P v := by
    intro l
    induction l with
    | nil => intro h0; exact False.elim (h0 fun _ hv => nomatch hv)
    | cons x l ih =>
        intro h0
        by_cases hx : P x
        · obtain ⟨v, hv, hnv⟩ := ih fun hl => h0 fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hwl
            · exact hx
            · exact hl w hwl
          exact ⟨v, List.mem_cons_of_mem x hv, hnv⟩
        · exact ⟨x, List.mem_cons_self, hx⟩
  obtain ⟨v, _, hnv⟩ := haux (List.finRange n) fun hl => h fun v => hl v (List.mem_finRange v)
  exact ⟨v, hnv⟩

private theorem bool_and3_idem (p q r : Bool) : (p && q && r && q && r) = (p && q && r) := by
  cases p <;> cases q <;> cases r <;> rfl

/-- **Lemma 6 (Strong-Component Circuit Properties):** Every strong component `X` of `(V, F)`
with `F in I_in` and `|F[X]| = b(X)` satisfies `cutIn D F X = 0`, `dIn D F v = b v` for all `v in X`,
strict sparsity on every proper nonempty `X' < X`, and `F[X]` is a circuit of `M_sp`. -/
theorem lemma6_circuit_and_props {n : Nat} {D : Digraph n} {b : Fin n → Nat} (hb : PosCap n b)
    {F : Fin D.m → Bool} (hin : IsInIndep D b F) {X : Fin n → Bool}
    (hsc : IsStrongComponent D F X) (htight : inducedCount D F X = capSum b X) :
    cutIn D F X = 0 ∧
    (∀ v : Fin n, X v = true → dIn D F v = b v) ∧
    (∀ X' : Fin n → Bool, (∃ v, X' v = true) → (∀ v, X' v = true → X v = true) →
      (∃ v, X v = true ∧ X' v = false) → inducedCount D F X' + 1 ≤ capSum b X') ∧
    IsSparsityCircuit D b (inducedSub D F X) := by
  obtain ⟨hcut0, hsat⟩ := tight_set_cutIn_zero_and_sat hin htight
  have hprop : ∀ X' : Fin n → Bool, (∃ v, X' v = true) → (∀ v, X' v = true → X v = true) →
      (∃ v, X v = true ∧ X' v = false) → inducedCount D F X' + 1 ≤ capSum b X' := by
    intro X' ⟨v', hv'⟩ hsub ⟨u, huX, huX'⟩
    have hle := inducedCount_le_capSum_of_inIndep hin X'
    by_cases heq : inducedCount D F X' = capSum b X'
    · exfalso
      have hcut' := (tight_set_cutIn_zero_and_sat hin heq).1
      have hreach : Reach D F u v' := hsc.2.1 u v' huX (hsub v' hv')
      have hu_in : X' u = true := reach_back_closed_of_cutIn_zero hcut' hreach hv'
      rw [huX'] at hu_in; cases hu_in
    · omega
  have hind_sub : inducedCount D (inducedSub D F X) X = inducedCount D F X :=
    natListSum_congr fun a _ => by simp only [inducedSub, bool_and3_idem]
  refine ⟨hcut0, hsat, hprop, fun hsp => by have := hsp X hsc.1; omega, ?_⟩
  intro a ha Y ⟨y, hy⟩
  let F' := fun e => if e = a then false else inducedSub D F X e
  let YX : Fin n → Bool := fun v => Y v && X v
  have hY_eq : inducedCount D F' Y = inducedCount D F' YX := by
    apply natListSum_congr
    intro e _
    by_cases he : e = a
    · simp [F', he]
    · simp only [F', he, ↓reduceIte, inducedSub, YX]
      cases F e <;> cases X (D.src e) <;> cases X (D.dst e) <;>
        cases Y (D.src e) <;> cases Y (D.dst e) <;> rfl
  rw [hY_eq]
  by_cases hYX_ne : ∃ v, YX v = true
  · by_cases hXsubY : ∀ v, X v = true → Y v = true
    · have hYX_eq_X : ∀ v, YX v = X v := fun v => by
        cases hXv : X v with
        | false => simp [YX, hXv]
        | true => simp [YX, hXv, hXsubY v hXv]
      have hcap_le : capSum b X ≤ capSum b Y := capSum_mono b hXsubY
      have hind_YX : inducedCount D F' YX = inducedCount D F' X :=
        natListSum_congr fun e _ => by simp [hYX_eq_X]
      have her := inducedCount_erase D (inducedSub D F X) a X
      have ha_split : F a = true ∧ X (D.src a) = true ∧ X (D.dst a) = true := by
        simp only [inducedSub, Bool.and_eq_true] at ha; exact ⟨ha.1.1, ha.1.2, ha.2⟩
      have ha_in : (inducedSub D F X a && X (D.src a) && X (D.dst a)) = true := by
        simp [ha, ha_split.2.1, ha_split.2.2]
      rw [ha_in] at her; simp only [↓reduceIte] at her
      change inducedCount D F' X + 1 = inducedCount D (inducedSub D F X) X at her
      omega
    · obtain ⟨v, hnv⟩ := exists_of_not_forall_fin (P := fun v => X v = true → Y v = true) hXsubY
      have hXv : X v = true := by
        cases hv : X v with
        | true => rfl
        | false => exact False.elim (hnv fun h => by rw [hv] at h; cases h)
      have hYv : Y v = false := by
        cases hv : Y v with
        | false => rfl
        | true => exact False.elim (hnv fun _ => hv)
      have hsub_X : ∀ w, YX w = true → X w = true := fun w hw => by
        simp only [YX, Bool.and_eq_true] at hw; exact hw.2
      have hsub_Y : ∀ w, YX w = true → Y w = true := fun w hw => by
        simp only [YX, Bool.and_eq_true] at hw; exact hw.1
      have hF'_sub : ∀ e, F' e = true → F e = true := fun e he => by
        simp only [F'] at he; split at he
        · cases he
        · simp only [inducedSub, Bool.and_eq_true] at he; exact he.1.1
      have h1 := inducedCount_mono_arc D hF'_sub YX
      have h2 := hprop YX hYX_ne hsub_X ⟨v, hXv, by simp [YX, hXv, hYv]⟩
      have h3 := capSum_mono b hsub_Y
      omega
  · have hz : inducedCount D F' YX = 0 :=
      natListSum_eq_zero_of_forall fun e _ => by
        cases h1 : YX (D.src e) with
        | false => simp
        | true => exact False.elim (hYX_ne ⟨D.src e, h1⟩)
    have hpos := capSum_pos_of_nonempty hb hy
    omega

/-- Constructive search for a minimum-cardinality nonempty mask `S` violating `|F[S]| < b(S)`. -/
def findMinTightAux {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool) :
    List (Mask n) → Option (Mask n) → Option (Mask n)
  | [], best => best
  | S :: rest, best =>
      if nonemptyMask S && (capSum b (memMask S) ≤ inducedCount D F (memMask S)) then
        let best' :=
          match best with
          | none => some S
          | some B => if vertCard (memMask S) < vertCard (memMask B) then some S else some B
        findMinTightAux D b F rest best'
      else
        findMinTightAux D b F rest best

/-- Constructive finder returning a strong component `X` with `|F[X]| = b(X)` whenever `F in I_in \ I_sp`. -/
def findTightStrongComponent {n : Nat} (D : Digraph n) (b : Fin n → Nat) (F : Fin D.m → Bool) :
    Option (Mask n) :=
  findMinTightAux D b F (List.finRange (2 ^ n)) none

private theorem findMinTightAux_some_ne_none {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (F : Fin D.m → Bool) (r : List (Mask n)) (B : Mask n) :
    findMinTightAux D b F r (some B) ≠ none := by
  induction r generalizing B with
  | nil => intro h; cases h
  | cons X r ihr =>
      unfold findMinTightAux
      split
      · dsimp only
        split
        · exact ihr X
        · exact ihr B
      · exact ihr B

private theorem findMinTightAux_none {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (F : Fin D.m → Bool) (l : List (Mask n)) :
    findMinTightAux D b F l none = none →
      ∀ S ∈ l, nonemptyMask S = true → inducedCount D F (memMask S) + 1 ≤ capSum b (memMask S) := by
  induction l with
  | nil => intro _ _ h; cases h
  | cons S rest ih =>
      intro hres T hT hne
      unfold findMinTightAux at hres
      cases hcond : (nonemptyMask S && decide (capSum b (memMask S) ≤ inducedCount D F (memMask S))) with
      | true =>
          rw [hcond] at hres; simp only [↓reduceIte] at hres
          exact False.elim (findMinTightAux_some_ne_none D b F rest S hres)
      | false =>
          rw [hcond] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
          rcases List.mem_cons.mp hT with rfl | hTr
          · simp only [hne, Bool.true_and, decide_eq_false_iff_not] at hcond; omega
          · exact ih hres T hTr hne

private theorem findMinTightAux_some {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (F : Fin D.m → Bool) (l : List (Mask n)) (best : Option (Mask n)) (R : Mask n)
    (hbest : ∀ B, best = some B →
      nonemptyMask B = true ∧ capSum b (memMask B) ≤ inducedCount D F (memMask B))
    (hres : findMinTightAux D b F l best = some R) :
    nonemptyMask R = true ∧ capSum b (memMask R) ≤ inducedCount D F (memMask R) ∧
    (∀ B, best = some B → vertCard (memMask R) ≤ vertCard (memMask B)) ∧
    (∀ S ∈ l, nonemptyMask S = true → capSum b (memMask S) ≤ inducedCount D F (memMask S) →
      vertCard (memMask R) ≤ vertCard (memMask S)) := by
  induction l generalizing best with
  | nil =>
      simp only [findMinTightAux] at hres
      obtain ⟨hne, hle⟩ := hbest R hres
      refine ⟨hne, hle, fun B hB => ?_, fun _ h => nomatch h⟩
      rw [hB] at hres; injection hres with hEq; subst hEq; exact Nat.le_refl _
  | cons S rest ih =>
      unfold findMinTightAux at hres
      cases hcond : (nonemptyMask S && decide (capSum b (memMask S) ≤ inducedCount D F (memMask S))) with
      | true =>
          have hc : nonemptyMask S = true ∧ capSum b (memMask S) ≤ inducedCount D F (memMask S) := by
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hcond
          rw [hcond] at hres; simp only [↓reduceIte] at hres
          cases best with
          | none =>
              obtain ⟨h1, h2, h3, h4⟩ := ih (some S) (fun _ hB => by injection hB with h; subst h; exact hc) hres
              refine ⟨h1, h2, (fun _ h => nomatch h), fun T hT hTne hTle => ?_⟩
              rcases List.mem_cons.mp hT with rfl | hTr
              · exact h3 T rfl
              · exact h4 T hTr hTne hTle
          | some B =>
              by_cases hlt : vertCard (memMask S) < vertCard (memMask B)
              · simp only [hlt, ↓reduceIte] at hres
                obtain ⟨h1, h2, h3, h4⟩ := ih (some S) (fun _ hB => by injection hB with h; subst h; exact hc) hres
                refine ⟨h1, h2, fun _ hB => by injection hB with hEq; subst hEq; have := h3 S rfl; omega,
                  fun T hT hTne hTle => ?_⟩
                rcases List.mem_cons.mp hT with rfl | hTr
                · exact h3 T rfl
                · exact h4 T hTr hTne hTle
              · simp only [hlt, ↓reduceIte] at hres
                obtain ⟨h1, h2, h3, h4⟩ := ih (some B) hbest hres
                refine ⟨h1, h2, h3, fun T hT hTne hTle => ?_⟩
                rcases List.mem_cons.mp hT with rfl | hTr
                · have := h3 B rfl; omega
                · exact h4 T hTr hTne hTle
      | false =>
          rw [hcond] at hres; simp only [Bool.false_eq_true, ↓reduceIte] at hres
          obtain ⟨h1, h2, h3, h4⟩ := ih best hbest hres
          refine ⟨h1, h2, h3, fun T hT hTne hTle => ?_⟩
          rcases List.mem_cons.mp hT with rfl | hTr
          · simp only [hTne, Bool.true_and, decide_eq_false_iff_not] at hcond; exact False.elim (hcond hTle)
          · exact h4 T hTr hTne hTle

/-- Specification of `findTightStrongComponent`: returning `none` certifies `IsSparsityIndep D b F`. -/
theorem findTightStrongComponent_none {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    {F : Fin D.m → Bool} (h : findTightStrongComponent D b F = none) :
    IsSparsityIndep D b F := by
  intro X ⟨v, hv⟩
  let S := ofPred X
  have hne : nonemptyMask S = true := (nonemptyMask_iff S).mpr ⟨v, by simp [S, hv]⟩
  have hres := findMinTightAux_none D b F (List.finRange (2 ^ n)) h S (List.mem_finRange S) hne
  have heq : memMask S = X := funext fun w => memMask_ofPred X w
  rwa [heq] at hres

/-- Specification of `findTightStrongComponent`: returning `some S` under `F in I_in` certifies
that `memMask S` is a strong component of `(V, F)` with `|F[S]| = b(S)` and `F[S]` a circuit of `M_sp`. -/
theorem findTightStrongComponent_some {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    (hb : PosCap n b) {F : Fin D.m → Bool} (hin : IsInIndep D b F) {S : Mask n}
    (h : findTightStrongComponent D b F = some S) :
    IsStrongComponent D F (memMask S) ∧
    inducedCount D F (memMask S) = capSum b (memMask S) ∧
    IsSparsityCircuit D b (inducedSub D F (memMask S)) := by
  obtain ⟨hneS, hge, _, hmin⟩ :=
    findMinTightAux_some D b F (List.finRange (2 ^ n)) none S (fun _ h => nomatch h) h
  have hle := inducedCount_le_capSum_of_inIndep hin (memMask S)
  have htight : inducedCount D F (memMask S) = capSum b (memMask S) := by omega
  obtain ⟨hcut0, hsat⟩ := tight_set_cutIn_zero_and_sat hin htight
  have hsc : IsStrongComponent D F (memMask S) := by
    apply isStrongComponent_of_cutIn ((nonemptyMask_iff S).mp hneS) hcut0
    intro X' ⟨v', hv'⟩ hsub ⟨w, hwS, hwX'⟩
    have hlt_card : vertCard X' < vertCard (memMask S) := vertCard_lt_of_ssubset hsub hwX' hwS
    let S' := ofPred X'
    have hneS' : nonemptyMask S' = true := (nonemptyMask_iff S').mpr ⟨v', by simp [S', hv']⟩
    have hmem_eq : memMask S' = X' := funext fun z => memMask_ofPred X' z
    have hlt_ind : inducedCount D F X' < capSum b X' := by
      by_cases hge' : capSum b X' ≤ inducedCount D F X'
      · exfalso
        have hmin' := hmin S' (List.mem_finRange S') hneS' (by rwa [hmem_eq])
        rw [hmem_eq] at hmin'
        omega
      · omega
    have hid := cutIn_add_inducedCount D F X'
    have hsum_eq : natListSum (List.finRange n) (fun v => if X' v then dIn D F v else 0) =
        capSum b X' := by
      apply natListSum_congr
      intro v _
      cases hXv : X' v with
      | false => simp
      | true => simp [hsat v (hsub v hXv)]
    omega
  have hcirc := (lemma6_circuit_and_props hb hin hsc htight).2.2.2
  exact ⟨hsc, htight, hcirc⟩

/-- **Lemma 6 (Kakimura-Kamiyama-Takazawa 2018):** An independent set `F` of `M_in` fails `M_sp`
if and only if `(V, F)` has a strong component `X` with `|F[X]| = b(X)`. -/
theorem lemma6_inIndep_not_sp_iff {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    (hb : PosCap n b) {F : Fin D.m → Bool} (hin : IsInIndep D b F) :
    ¬ IsSparsityIndep D b F ↔
      ∃ X : Fin n → Bool, IsStrongComponent D F X ∧ inducedCount D F X = capSum b X := by
  constructor
  · intro hnot
    cases hfind : findTightStrongComponent D b F with
    | none => exact False.elim (hnot (findTightStrongComponent_none hfind))
    | some S =>
        obtain ⟨hsc, htight, _⟩ := findTightStrongComponent_some hb hin hfind
        exact ⟨memMask S, hsc, htight⟩
  · intro ⟨X, hsc, htight⟩ hsp
    have h := hsp X hsc.1
    omega

/-! ## Section 4: Primal and Dual Rational LPs `(19)-(26)` and Weak Duality -/

/-- Characteristic vector `chi_F : Fin m -> Rat` of an arc subset `F`. -/
def charVec {m : Nat} (F : Fin m → Bool) : Fin m → Rat :=
  fun a => if F a then 1 else 0

/-- Primal LP feasibility `(20)-(22)` defining the `b`-branching polytope `P_b(D, b)` over `Rat`. -/
structure PrimalFeasible {n : Nat} (D : Digraph n) (b : Fin n → Nat) (x : Fin D.m → Rat) : Prop where
  -- Nonnegativity `0 <= x(a)` (`(22)`).
  x_nonneg : ∀ a : Fin D.m, 0 ≤ x a
  -- Unit upper bound `x(a) <= 1` (`(22)`).
  x_le_one : ∀ a : Fin D.m, x a ≤ 1
  -- Vertex indegree inequality `x(delta^-(v)) <= b(v)` (`(20)`).
  in_bound : ∀ v : Fin n,
    ratListSum (List.finRange D.m) (fun a => if D.dst a == v then x a else 0) ≤ (b v : Rat)
  -- Sparsity inequality `x(A[X]) <= b(X) - 1` for every nonempty `X <= V` (`(21)`).
  sp_bound : ∀ S : Mask n, nonemptyMask S = true →
    ratListSum (List.finRange D.m)
      (fun a => if memMask S (D.src a) && memMask S (D.dst a) then x a else 0) ≤
      ((capSum b (memMask S) : Nat) : Rat) - 1

/-- Primal LP objective `sum_{a in A} w(a) * x(a)` (`(19)`). -/
def primalObj {n : Nat} (D : Digraph n) (w x : Fin D.m → Rat) : Rat :=
  ratListSum (List.finRange D.m) (fun a => w a * x a)

/-- Dual LP feasibility `(24)-(26)` with vertex duals `pv`, subset duals `pS`, and arc duals `q`. -/
structure DualFeasible {n : Nat} (D : Digraph n) (w : Fin D.m → Rat)
    (pv : Fin n → Rat) (pS : Mask n → Rat) (q : Fin D.m → Rat) : Prop where
  -- Nonnegativity of vertex duals `p(v) >= 0`.
  pv_nonneg : ∀ v : Fin n, 0 ≤ pv v
  -- Nonnegativity of set duals `p(X) >= 0` (`(25)`).
  pS_nonneg : ∀ S : Mask n, 0 ≤ pS S
  -- Normalization `p(emptyset) = 0` so set sums range over nonempty `X <= V`.
  pS_empty : pS (emptyMask n) = 0
  -- Nonnegativity of arc duals `q(a) >= 0` (`(26)`).
  q_nonneg : ∀ a : Fin D.m, 0 ≤ q a
  -- Dual covering constraint `p(dst a) + sum_{X : a in A[X]} p(X) + q(a) >= w(a)` (`(24)`).
  arc_cov : ∀ a : Fin D.m,
    w a ≤ pv (D.dst a) +
      ratListSum (List.finRange (2 ^ n))
        (fun S => if memMask S (D.src a) && memMask S (D.dst a) then pS S else 0) + q a

/-- Dual LP objective `sum_v b(v) p(v) + sum_{X != emptyset} (b(X) - 1) p(X) + sum_a q(a)` (`(23)`). -/
def dualObj {n : Nat} (D : Digraph n) (b : Fin n → Nat)
    (pv : Fin n → Rat) (pS : Mask n → Rat) (q : Fin D.m → Rat) : Rat :=
  ratListSum (List.finRange n) (fun v => (b v : Rat) * pv v) +
  ratListSum (List.finRange (2 ^ n))
    (fun S => if nonemptyMask S then (((capSum b (memMask S) : Nat) : Rat) - 1) * pS S else 0) +
  ratListSum (List.finRange D.m) q

/-- Helper for adding two `Rat` inequalities. -/
theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

/-- Every `b`-branching characteristic vector `charVec F` is primal LP feasible (`(20)-(22)`). -/
theorem bBranching_to_primalFeasible {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    {F : Fin D.m → Bool} (hB : IsBBranching D b F) :
    PrimalFeasible D b (charVec F) := by
  refine ⟨fun a => ?_, fun a => ?_, fun v => ?_, fun S hne => ?_⟩
  · cases hFa : F a <;> simp only [charVec, hFa] <;> decide
  · cases hFa : F a <;> simp only [charVec, hFa] <;> decide
  · have hcast : ((dIn D F v : Nat) : Rat) ≤ ((b v : Nat) : Rat) := Rat.natCast_le_natCast.mpr (hB.1 v)
    have heq : ratListSum (List.finRange D.m) (fun a => if D.dst a == v then charVec F a else 0) =
        ((dIn D F v : Nat) : Rat) := by
      rw [dIn, ratListSum_natCast_local]
      exact ratListSum_congr fun a _ => by
        cases hFa : F a <;> cases hdv : (D.dst a == v) <;> simp [charVec, hFa]
    rw [heq]; exact hcast
  · have hcast : ((inducedCount D F (memMask S) + 1 : Nat) : Rat) ≤
        ((capSum b (memMask S) : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (hB.2 (memMask S) ((nonemptyMask_iff S).mp hne))
    have hsub : ((inducedCount D F (memMask S) : Nat) : Rat) ≤
        ((capSum b (memMask S) : Nat) : Rat) - 1 := by
      rw [Rat.natCast_add] at hcast
      simpa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] using
        Rat.add_le_add_right (c := (-1 : Rat)).mpr hcast
    have heq : ratListSum (List.finRange D.m)
        (fun a => if memMask S (D.src a) && memMask S (D.dst a) then charVec F a else 0) =
        ((inducedCount D F (memMask S) : Nat) : Rat) := by
      rw [inducedCount, ratListSum_natCast_local]
      exact ratListSum_congr fun a _ => by
        cases hFa : F a <;> cases memMask S (D.src a) <;> cases memMask S (D.dst a) <;>
          simp [charVec, hFa]
    rw [heq]; exact hsub

/-- **Algebraic Weak Duality (`(19)-(22) <= (23)-(26)`):** Every primal-feasible `x` and
dual-feasible `(pv, pS, q)` satisfy `primalObj D w x <= dualObj D b pv pS q`. -/
theorem bBranching_weak_duality {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    {w x : Fin D.m → Rat} {pv : Fin n → Rat} {pS : Mask n → Rat} {q : Fin D.m → Rat}
    (hp : PrimalFeasible D b x) (hd : DualFeasible D w pv pS q) :
    primalObj D w x ≤ dualObj D b pv pS q := by
  have hstep1 : primalObj D w x ≤
      ratListSum (List.finRange D.m) (fun a => pv (D.dst a) * x a) +
      ratListSum (List.finRange D.m) (fun a =>
        ratListSum (List.finRange (2 ^ n))
          (fun S => if memMask S (D.src a) && memMask S (D.dst a) then pS S else 0) * x a) +
      ratListSum (List.finRange D.m) (fun a => q a * x a) := by
    unfold primalObj
    rw [← ratListSum_add, ← ratListSum_add]
    apply ratListSum_le_ratListSum
    intro a _
    have hcov := Rat.mul_le_mul_of_nonneg_right (hd.arc_cov a) (hp.x_nonneg a)
    simpa [Rat.add_mul] using hcov
  have hterm1 : ratListSum (List.finRange D.m) (fun a => pv (D.dst a) * x a) ≤
      ratListSum (List.finRange n) (fun v => (b v : Rat) * pv v) := by
    have ha : ratListSum (List.finRange D.m) (fun a => pv (D.dst a) * x a) =
        ratListSum (List.finRange D.m) (fun a =>
          ratListSum (List.finRange n) (fun v => if D.dst a == v then x a * pv v else 0)) :=
      ratListSum_congr fun a _ => by
        rw [ratListSum_eq_single (List.nodup_finRange n) (List.mem_finRange (D.dst a))]
        · simp [Rat.mul_comm]
        · intro v _ hne; simp [beq_false_of_ne (Ne.symm hne)]
    rw [ha, ratListSum_swap]
    have hrew : ratListSum (List.finRange n) (fun v =>
          ratListSum (List.finRange D.m) (fun a => if D.dst a == v then x a * pv v else 0)) =
        ratListSum (List.finRange n) (fun v =>
          ratListSum (List.finRange D.m) (fun a => if D.dst a == v then x a else 0) * pv v) :=
      ratListSum_congr fun v _ => by
        rw [ratListSum_mul_right]
        exact ratListSum_congr fun a _ => by cases (D.dst a == v) <;> simp [Rat.zero_mul]
    rw [hrew]
    exact ratListSum_le_ratListSum fun v _ => Rat.mul_le_mul_of_nonneg_right (hp.in_bound v) (hd.pv_nonneg v)
  have hterm2 : ratListSum (List.finRange D.m) (fun a =>
        ratListSum (List.finRange (2 ^ n))
          (fun S => if memMask S (D.src a) && memMask S (D.dst a) then pS S else 0) * x a) ≤
      ratListSum (List.finRange (2 ^ n))
        (fun S => if nonemptyMask S then (((capSum b (memMask S) : Nat) : Rat) - 1) * pS S else 0) := by
    have ha : ratListSum (List.finRange D.m) (fun a =>
          ratListSum (List.finRange (2 ^ n))
            (fun S => if memMask S (D.src a) && memMask S (D.dst a) then pS S else 0) * x a) =
        ratListSum (List.finRange D.m) (fun a =>
          ratListSum (List.finRange (2 ^ n))
            (fun S => if memMask S (D.src a) && memMask S (D.dst a) then x a * pS S else 0)) :=
      ratListSum_congr fun a _ => by
        rw [ratListSum_mul_right]
        exact ratListSum_congr fun S _ => by
          cases memMask S (D.src a) <;> cases memMask S (D.dst a) <;> simp [Rat.mul_comm]
    rw [ha, ratListSum_swap]
    have hrew : ratListSum (List.finRange (2 ^ n)) (fun S =>
          ratListSum (List.finRange D.m)
            (fun a => if memMask S (D.src a) && memMask S (D.dst a) then x a * pS S else 0)) =
        ratListSum (List.finRange (2 ^ n)) (fun S =>
          ratListSum (List.finRange D.m)
            (fun a => if memMask S (D.src a) && memMask S (D.dst a) then x a else 0) * pS S) :=
      ratListSum_congr fun S _ => by
        rw [ratListSum_mul_right]
        exact ratListSum_congr fun a _ => by
          cases memMask S (D.src a) <;> cases memMask S (D.dst a) <;> simp [Rat.zero_mul]
    rw [hrew]
    apply ratListSum_le_ratListSum
    intro S _
    cases hne : nonemptyMask S with
    | false =>
        have hS0 : S = emptyMask n := (eq_emptyMask_iff S).mpr fun v => by
          cases hv : memMask S v with
          | false => rfl
          | true => have h1 := (nonemptyMask_iff S).mpr ⟨v, hv⟩; rw [hne] at h1; cases h1
        rw [hS0, hd.pS_empty, Rat.mul_zero]; exact Rat.le_refl
    | true =>
        simp only [↓reduceIte]
        exact Rat.mul_le_mul_of_nonneg_right (hp.sp_bound S hne) (hd.pS_nonneg S)
  have hterm3 : ratListSum (List.finRange D.m) (fun a => q a * x a) ≤
      ratListSum (List.finRange D.m) q :=
    ratListSum_le_ratListSum fun a _ => by
      simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hp.x_le_one a) (hd.q_nonneg a)
  exact Rat.le_trans hstep1 (rat_add_le_add (rat_add_le_add hterm1 hterm2) hterm3)

/-- Zero duality gap certifies simultaneous primal and dual optimality over `Rat`. -/
theorem optimality_of_zero_gap {n : Nat} {D : Digraph n} {b : Fin n → Nat}
    {w x : Fin D.m → Rat} {pv : Fin n → Rat} {pS : Mask n → Rat} {q : Fin D.m → Rat}
    (hp : PrimalFeasible D b x) (hd : DualFeasible D w pv pS q)
    (hgap : primalObj D w x = dualObj D b pv pS q) :
    (∀ x', PrimalFeasible D b x' → primalObj D w x' ≤ primalObj D w x) ∧
    (∀ pv' pS' q', DualFeasible D w pv' pS' q' →
      dualObj D b pv pS q ≤ dualObj D b pv' pS' q') :=
  ⟨fun _ hp' => hgap ▸ bBranching_weak_duality hp' hd,
   fun _ _ _ hd' => hgap ▸ bBranching_weak_duality hp hd'⟩

end PNP.KakimuraKT18
