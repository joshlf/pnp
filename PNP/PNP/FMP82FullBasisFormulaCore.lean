/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Full Dyadic Basis `B_2` Boolean Formulas, Restrictions, and Symmetric Functions

This module defines the foundational objects for the Fischer–Meyer–Paterson (1982)
`Ω(n log n)` lower bound on Boolean formula length over the full dyadic basis `B_2`
(all 16 binary Boolean operations, including `xor` and `xnor`):

1. **Full-Basis `B_2` Formulas (`B2Form n`):** Constants, variables `Fin n`, and arbitrary
   binary Boolean gates `op : Bool → Bool → Bool`, together with variable-leaf length
   `leafSize`, total leaf count `totalLeaves`, gate count `gateCount`, per-variable
   occurrence count `occCount`, and exact occurrence-sum identity
   `sum_occCount_eq_leafSize`.
2. **Exhaustive 16-Gate Classification (`B2GateClass`):** Every binary Boolean gate
   `op : Bool → Bool → Bool` is classified constructively into one of five families:
   constant (2 gates), left-unary (2), right-unary (2), linear/parity (`xor`/`xnor`, 2),
   and AND-type (`(a ⊕ p) ∧ (b ⊕ q) ⊕ r`, 8 gates).
3. **Partial Restrictions & Eccentricity (`Restriction n`):** Partial Boolean assignments
   `Fin n → Option Bool`, free/fixed counts, eccentricity `ecc = ones - zeros`,
   signed central restrictions `IsCentral sign ρ` (`ecc ∈ {0, ±1}`), simplifying formula
   restriction `restrictB2`, and affine predicates `IsAffineOn`.
4. **Symmetric Boolean Functions (`SymBoolFn`):** Weight-based spectra `Fin (n + 1) → Bool`,
   canonical families (`majSpectrum`, `thSpectrum`, `modSpectrum`, `paritySpectrum`),
   the exact period-2 / affine characterization (`sym_isAffine_iff_period2`), and the
   exact linear `B_2` formula complexity `L_{B2}^*(PARITY_n) = n` (`parity_exact_b2_size`).

## References

- M. J. Fischer, A. R. Meyer, and M. S. Paterson, *$\Omega(n \log n)$ Lower Bounds on
  Length of Boolean Formulas*, SIAM J. Comput. 11(3):416–427 (1982),
  `doi:10.1137/0211033` (preliminary version: 7th ACM STOC '75, pp. 37–44,
  `doi:10.1145/800116.803751`).
-/

namespace PNP.FMP82FullBasisFormulaCore

/-! ## Section 1: Finite Index Summation Helpers -/

/-- Sum of a `Nat`-valued function over all indices `i : Fin n`. -/
def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem list_foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

/-- Sum of a `Nat`-valued function over a list, defined via `foldl`. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc a => acc + f a) 0

/-- `listSum` over the empty list is `0`. -/
@[simp] theorem listSum_nil {α : Type} (f : α → Nat) : listSum [] f = 0 := rfl

/-- `listSum` splits off the head element of a nonempty list. -/
@[simp] theorem listSum_cons {α : Type} (a : α) (l : List α) (f : α → Nat) :
    listSum (a :: l) f = f a + listSum l f := by
  simp only [listSum, List.foldl_cons, Nat.zero_add]
  exact list_foldl_add_shift l f (f a)

/-- `listSum` distributes over list append. -/
theorem listSum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    listSum (l₁ ++ l₂) f = listSum l₁ f + listSum l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [ih, Nat.add_assoc]

/-- Pointwise equality implies equal `listSum`. -/
theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listSum_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- Pointwise inequality implies `listSum` inequality. -/
theorem listSum_le_listSum {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : listSum l f ≤ listSum l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    simp only [listSum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- `listSum` of pointwise sums equals the sum of `listSum`s. -/
theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun a => f a + g a) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [listSum_cons, ih]; omega

/-- Constant left scalar pulls out of `listSum`. -/
theorem listSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun a => c * f a) = c * listSum l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [listSum_cons, ih, Nat.mul_add]

/-- Constant right scalar pulls out of `listSum`. -/
theorem listSum_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    listSum l (fun a => f a * c) = listSum l f * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [listSum_cons, ih, Nat.add_mul]

/-- `listSum` of the zero function is `0`. -/
@[simp] theorem listSum_zero {α : Type} (l : List α) : listSum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `listSum` of the constant `1` function equals list length. -/
@[simp] theorem listSum_ones {α : Type} (l : List α) : listSum l (fun _ => 1) = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih, Nat.add_comm]

/-- `listSum` of an indicator over a duplicate-free list containing `x` equals `1`. -/
theorem listSum_indicator_of_mem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x : α} (hx : x ∈ l) : listSum l (fun a => if a = x then 1 else 0) = 1 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    simp only [listSum_cons]
    by_cases hax : a = x
    · subst hax
      have hzero : listSum l (fun b => if b = a then 1 else 0) = 0 := by
        rw [listSum_congr (g := fun _ => 0)]
        · exact listSum_zero l
        · intro b hb
          have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
          simp [hba]
      simp [hzero]
    · have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      simp [hax, ih hnd.2 hxl]

/-- `listSum` splits cleanly by a Boolean predicate `p`. -/
theorem listSum_split_pred {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    listSum l f =
      listSum l (fun a => if p a then f a else 0) +
      listSum l (fun a => if p a then 0 else f a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listSum_cons]
    cases hp : p a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `finSum` equals `listSum (List.finRange n)`. -/
theorem finSum_eq_listSum {n : Nat} (f : Fin n → Nat) :
    finSum f = listSum (List.finRange n) f := rfl

/-- Pointwise equality implies equal `finSum`. -/
theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  listSum_congr (fun i _ => h i)

/-- Pointwise inequality implies `finSum` inequality. -/
theorem finSum_le_finSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  listSum_le_listSum (fun i _ => h i)

/-- `finSum` distributes over pointwise addition. -/
theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  listSum_add (List.finRange n) f g

/-- Constant left scalar pulls out of `finSum`. -/
theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    finSum (fun i => c * f i) = c * finSum f :=
  listSum_mul_left (List.finRange n) c f

/-- Constant right scalar pulls out of `finSum`. -/
theorem finSum_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    finSum (fun i => f i * c) = finSum f * c :=
  listSum_mul_right (List.finRange n) f c

/-- `finSum` of the zero function is `0`. -/
@[simp] theorem finSum_zero {n : Nat} : finSum (n := n) (fun _ => 0) = 0 :=
  listSum_zero (List.finRange n)

/-- `finSum` of the constant `1` function is `n`. -/
@[simp] theorem finSum_ones {n : Nat} : finSum (n := n) (fun _ => 1) = n := by
  rw [finSum_eq_listSum, listSum_ones, List.length_finRange]

/-- `finSum` of a single-index indicator `fun j => if j = i then 1 else 0` is `1`. -/
@[simp] theorem finSum_indicator {n : Nat} (i : Fin n) :
    finSum (fun j : Fin n => if j = i then 1 else 0) = 1 :=
  listSum_indicator_of_mem (List.nodup_finRange n) (List.mem_finRange i)

/-- `finSum` splits cleanly by a Boolean predicate `p`. -/
theorem finSum_split_pred {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) :
    finSum f =
      finSum (fun i => if p i then f i else 0) +
      finSum (fun i => if p i then 0 else f i) :=
  listSum_split_pred (List.finRange n) p f

/-- Single term is bounded by the full `finSum`. -/
theorem le_finSum {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ finSum f := by
  have h1 : finSum (fun j : Fin n => if j = i then f i else 0) ≤ finSum f :=
    finSum_le_finSum fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  have h2 : finSum (fun j : Fin n => if j = i then f i else 0) = f i := by
    have heq : (fun j : Fin n => if j = i then f i else 0) =
        (fun j : Fin n => f i * (if j = i then 1 else 0)) := by
      funext j; by_cases hji : j = i <;> simp [hji]
    rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
  omega

/-- Sum of `Bool → Nat` indicator counts over `Fin n`. -/
def finCount {n : Nat} (p : Fin n → Bool) : Nat :=
  finSum (fun i => if p i then 1 else 0)

/-- `finCount` is at most `n`. -/
theorem finCount_le {n : Nat} (p : Fin n → Bool) : finCount p ≤ n := by
  have h : finCount p ≤ finSum (n := n) (fun _ => 1) :=
    finSum_le_finSum fun i => by cases p i <;> decide
  simpa using h

/-- `finCount` splits `n` into `p` and `!p`. -/
theorem finCount_add_compl {n : Nat} (p : Fin n → Bool) :
    finCount p + finCount (fun i => !p i) = n := by
  have h := finSum_split_pred p (fun _ : Fin n => 1)
  rw [finSum_ones] at h
  have h2 : finSum (fun i : Fin n => if p i then 0 else 1) = finCount (fun i => !p i) :=
    finSum_congr fun i => by cases hp : p i <;> simp [hp]
  rw [← h2]; exact h.symm

/-- `finCount p = 0` iff `p i = false` for every `i`. -/
theorem finCount_eq_zero_iff {n : Nat} (p : Fin n → Bool) :
    finCount p = 0 ↔ ∀ i, p i = false := by
  constructor
  · intro h i
    have hi : (if p i then 1 else 0) ≤ finCount p := le_finSum (fun j => if p j then 1 else 0) i
    rw [h] at hi
    cases hpi : p i
    · rfl
    · simp [hpi] at hi
  · intro h
    rw [finCount, finSum_congr (g := fun _ => 0)]
    · exact finSum_zero
    · intro i; simp [h i]

/-- If `finCount p ≥ 1`, there exists an index `i` with `p i = true`. -/
theorem exists_of_finCount_pos {n : Nat} (p : Fin n → Bool) (h : 0 < finCount p) :
    ∃ i : Fin n, p i = true := by
  have hne : ¬ (∀ i, p i = false) := fun hall => by
    have hz := (finCount_eq_zero_iff p).mpr hall
    omega
  -- Constructive search over `List.finRange n`
  suffices ∀ (l : List (Fin n)), (∀ i ∈ l, p i = false) ∨ ∃ i ∈ l, p i = true by
    rcases this (List.finRange n) with hall | ⟨i, _, hpi⟩
    · exact False.elim (hne fun i => hall i (List.mem_finRange i))
    · exact ⟨i, hpi⟩
  intro l
  induction l with
  | nil => exact Or.inl (fun _ hm => False.elim (List.not_mem_nil hm))
  | cons a l ih =>
    cases hpa : p a
    · rcases ih with hall | ⟨i, hi, hpi⟩
      · exact Or.inl fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hjl
          · exact hpa
          · exact hall j hjl
      · exact Or.inr ⟨i, List.mem_cons_of_mem a hi, hpi⟩
    · exact Or.inr ⟨a, List.mem_cons_self, hpa⟩

/-- If `p i = true`, then `finCount p ≥ 1`. -/
theorem finCount_pos_of_mem {n : Nat} (p : Fin n → Bool) {i : Fin n} (hi : p i = true) :
    0 < finCount p := by
  have h := le_finSum (fun j => if p j then 1 else 0) i
  simp [hi] at h
  exact h

/-- `finCount` monotonicity. -/
theorem finCount_le_finCount {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) : finCount p ≤ finCount q :=
  finSum_le_finSum fun i => by
    cases hp : p i
    · simp
    · simp [h i hp]

/-- Modifying a single coordinate from `false` to `true` increases `finCount` by `1`. -/
theorem finCount_update_true {n : Nat} (p : Fin n → Bool) (i : Fin n) (hi : p i = false) :
    finCount (fun j => if j = i then true else p j) = finCount p + 1 := by
  have h1 : finSum (fun j => if (if j = i then true else p j) then 1 else 0) =
      finSum (fun j => (if p j then 1 else 0) + (if j = i then 1 else 0)) :=
    finSum_congr fun j => by
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
  rw [finCount, h1, finSum_add, finSum_indicator]; rfl

/-- Modifying a single coordinate from `true` to `false` decreases `finCount` by `1`. -/
theorem finCount_update_false {n : Nat} (p : Fin n → Bool) (i : Fin n) (hi : p i = true) :
    finCount (fun j => if j = i then false else p j) + 1 = finCount p := by
  have h1 := finCount_update_true (fun j => if j = i then false else p j) i (by simp)
  have h2 : (fun j => if j = i then true else if j = i then false else p j) = p := by
    funext j; by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  rw [h2] at h1
  exact h1.symm

/-! ## Section 2: Full Dyadic Basis `B_2` Formulas -/

/-- A Boolean formula over the full dyadic basis `B_2` (all 16 binary Boolean gates)
with `n` input variables `Fin n`. -/
inductive B2Form (n : Nat) : Type
  | const (b : Bool) : B2Form n
  | var (i : Fin n) : B2Form n
  | gate (op : Bool → Bool → Bool) (l r : B2Form n) : B2Form n

namespace B2Form

/-- Evaluate a `B2Form n` on an assignment `x : Fin n → Bool`. -/
def eval {n : Nat} : B2Form n → (Fin n → Bool) → Bool
  | .const b, _ => b
  | .var i, x => x i
  | .gate op l r, x => op (eval l x) (eval r x)

/-- Formula length `L_{B2}(φ)`: the number of variable leaf occurrences in `φ`. -/
def leafSize {n : Nat} : B2Form n → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate _ l r => leafSize l + leafSize r

/-- Total leaf count (counting both constant leaves and variable leaves). -/
def totalLeaves {n : Nat} : B2Form n → Nat
  | .const _ => 1
  | .var _ => 1
  | .gate _ l r => totalLeaves l + totalLeaves r

/-- Number of binary gates in `φ`. -/
def gateCount {n : Nat} : B2Form n → Nat
  | .const _ => 0
  | .var _ => 0
  | .gate _ l r => 1 + gateCount l + gateCount r

/-- Number of occurrences of variable `i : Fin n` as a leaf in `φ`. -/
def occCount {n : Nat} : B2Form n → Fin n → Nat
  | .const _, _ => 0
  | .var j, i => if j = i then 1 else 0
  | .gate _ l r, i => occCount l i + occCount r i

/-- Variable leaf size is bounded above by total leaf count. -/
theorem leafSize_le_totalLeaves {n : Nat} (φ : B2Form n) :
    φ.leafSize ≤ φ.totalLeaves := by
  induction φ with
  | const _ => exact Nat.zero_le 1
  | var _ => exact Nat.le_refl 1
  | gate _ _ _ ihl ihr => exact Nat.add_le_add ihl ihr

/-- Total leaf count equals `gateCount + 1`. -/
theorem totalLeaves_eq_gateCount_succ {n : Nat} (φ : B2Form n) :
    φ.totalLeaves = φ.gateCount + 1 := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | gate _ _ _ ihl ihr => simp only [totalLeaves, gateCount]; omega

/-- Variable leaf size equals the sum of occurrence counts across all `n` variables. -/
theorem sum_occCount_eq_leafSize {n : Nat} (φ : B2Form n) :
    finSum (fun i => φ.occCount i) = φ.leafSize := by
  induction φ with
  | const _ => simp [occCount, leafSize]
  | var j =>
    simp only [occCount, leafSize]
    have heq : (fun i : Fin n => if j = i then 1 else 0) =
        (fun i : Fin n => if i = j then 1 else 0) := by
      funext i; by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h; simp [h, h']
    rw [heq, finSum_indicator]
  | gate _ l r ihl ihr =>
    simp only [occCount, leafSize, finSum_add, ihl, ihr]

/-- Every individual variable's occurrence count is at most `leafSize`. -/
theorem occCount_le_leafSize {n : Nat} (φ : B2Form n) (i : Fin n) :
    φ.occCount i ≤ φ.leafSize := by
  rw [← sum_occCount_eq_leafSize]
  exact le_finSum (fun j => φ.occCount j) i

/-- If `occCount φ i = 0`, then `φ.eval` does not depend on coordinate `i`. -/
theorem eval_eq_of_occCount_zero {n : Nat} (φ : B2Form n) {x y : Fin n → Bool}
    (h : ∀ j, φ.occCount j ≠ 0 → x j = y j) : φ.eval x = φ.eval y := by
  induction φ with
  | const _ => rfl
  | var j =>
    apply h j
    simp [occCount]
  | gate op l r ihl ihr =>
    simp only [eval]
    rw [ihl (fun j hj => h j (by simp only [occCount]; omega)),
        ihr (fun j hj => h j (by simp only [occCount]; omega))]

/-- Pointwise negation of a `B2Form` without increasing `leafSize`. -/
def neg {n : Nat} : B2Form n → B2Form n
  | .const b => .const (!b)
  | .var i => .gate (fun a _ => !a) (.var i) (.const false)
  | .gate op l r => .gate (fun a b => !(op a b)) l r

/-- `neg` negates `eval`. -/
@[simp] theorem eval_neg {n : Nat} (φ : B2Form n) (x : Fin n → Bool) :
    φ.neg.eval x = !φ.eval x := by
  cases φ <;> rfl

/-- `neg` preserves `leafSize`. -/
@[simp] theorem leafSize_neg {n : Nat} (φ : B2Form n) : φ.neg.leafSize = φ.leafSize := by
  cases φ <;> simp [neg, leafSize]

/-- Flipping every input variable in a `B2Form` via `op'` (preserves `leafSize`). -/
def flipInputs {n : Nat} : B2Form n → B2Form n
  | .const b => .const b
  | .var i => .gate (fun a _ => !a) (.var i) (.const false)
  | .gate op l r => .gate op (flipInputs l) (flipInputs r)

/-- `flipInputs` evaluates `φ` on the bitwise-negated input. -/
@[simp] theorem eval_flipInputs {n : Nat} (φ : B2Form n) (x : Fin n → Bool) :
    φ.flipInputs.eval x = φ.eval (fun i => !x i) := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | gate op l r ihl ihr => simp [flipInputs, eval, ihl, ihr]

/-- `flipInputs` preserves `leafSize`. -/
@[simp] theorem leafSize_flipInputs {n : Nat} (φ : B2Form n) :
    φ.flipInputs.leafSize = φ.leafSize := by
  induction φ with
  | const _ => rfl
  | var _ => simp [flipInputs, leafSize]
  | gate _ _ _ ihl ihr => simp [flipInputs, leafSize, ihl, ihr]

end B2Form

/-- Predicate asserting that `f : (Fin n → Bool) → Bool` has a `B_2` formula of leaf size
at most `s`. -/
def HasB2FormulaSizeLe {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ φ : B2Form n, φ.eval = f ∧ φ.leafSize ≤ s

/-- Predicate asserting that `s` is the exact minimum `B_2` formula leaf size `L_{B2}^*(f)`. -/
def IsMinB2FormulaSize {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  HasB2FormulaSizeLe f s ∧ ∀ φ : B2Form n, φ.eval = f → s ≤ φ.leafSize

/-! ## Section 3: Exhaustive 16-Gate Classification of `B_2` -/

/-- Structural classification of an arbitrary binary Boolean operation `Bool → Bool → Bool`
into its five Fischer–Meyer–Paterson normal forms (2 constant, 2 left-unary, 2 right-unary,
2 affine/parity, and 8 AND-type non-linear gates). -/
inductive B2GateClass : Type
  | constGate (c : Bool)
  | leftUnary (flip : Bool)
  | rightUnary (flip : Bool)
  | xorGate (flip : Bool)
  | andType (p q r : Bool)
  deriving DecidableEq, Repr

/-- Semantics of a `B2GateClass`. -/
def B2GateClass.eval : B2GateClass → Bool → Bool → Bool
  | .constGate c, _, _ => c
  | .leftUnary flip, a, _ => xor a flip
  | .rightUnary flip, _, b => xor b flip
  | .xorGate flip, a, b => xor (xor a b) flip
  | .andType p q r, a, b => xor ((xor a p) && (xor b q)) r

/-- Constructively classify any `op : Bool → Bool → Bool` by its 4-bit truth table. -/
def classifyB2Op (op : Bool → Bool → Bool) : B2GateClass :=
  match op false false, op false true, op true false, op true true with
  | false, false, false, false => .constGate false
  | true,  true,  true,  true  => .constGate true
  | false, false, true,  true  => .leftUnary false
  | true,  true,  false, false => .leftUnary true
  | false, true,  false, true  => .rightUnary false
  | true,  false, true,  false => .rightUnary true
  | false, true,  true,  false => .xorGate false
  | true,  false, false, true  => .xorGate true
  | false, false, false, true  => .andType false false false
  | true,  true,  true,  false => .andType false false true
  | false, false, true,  false => .andType false true  false
  | true,  true,  false, true  => .andType false true  true
  | false, true,  false, false => .andType true  false false
  | true,  false, true,  true  => .andType true  false true
  | true,  false, false, false => .andType true  true  false
  | false, true,  true,  true  => .andType true  true  true

/-- `classifyB2Op` reproduces `op` pointwise on all four Boolean input pairs. -/
theorem classifyB2Op_spec (op : Bool → Bool → Bool) (a b : Bool) :
    (classifyB2Op op).eval a b = op a b := by
  unfold classifyB2Op
  cases h00 : op false false <;> cases h01 : op false true <;>
  cases h10 : op true false <;> cases h11 : op true true <;>
  cases a <;> cases b <;> simp [B2GateClass.eval, h00, h01, h10, h11]

/-- For an AND-type gate `(a ⊕ p) ∧ (b ⊕ q) ⊕ r`, setting `a = p` kills `b` to constant `r`. -/
theorem andType_kill_left (p q r b : Bool) :
    (B2GateClass.andType p q r).eval p b = r := by
  cases p <;> cases q <;> cases r <;> cases b <;> rfl

/-- For an AND-type gate `(a ⊕ p) ∧ (b ⊕ q) ⊕ r`, setting `a = !p` reduces to `b ⊕ (q ⊕ r)`. -/
theorem andType_nonkill_left (p q r b : Bool) :
    (B2GateClass.andType p q r).eval (!p) b = xor b (xor q r) := by
  cases p <;> cases q <;> cases r <;> cases b <;> rfl

/-- For an AND-type gate `(a ⊕ p) ∧ (b ⊕ q) ⊕ r`, setting `b = q` kills `a` to constant `r`. -/
theorem andType_kill_right (p q r a : Bool) :
    (B2GateClass.andType p q r).eval a q = r := by
  cases p <;> cases q <;> cases r <;> cases a <;> rfl

/-- For an AND-type gate `(a ⊕ p) ∧ (b ⊕ q) ⊕ r`, setting `b = !q` reduces to `a ⊕ (p ⊕ r)`. -/
theorem andType_nonkill_right (p q r a : Bool) :
    (B2GateClass.andType p q r).eval a (!q) = xor a (xor p r) := by
  cases p <;> cases q <;> cases r <;> cases a <;> rfl

/-! ## Section 4: Partial Restrictions, Eccentricity, and Simplifying `restrictB2` -/

/-- A partial Boolean restriction on `n` variables (`none` = free, `some b` = fixed to `b`). -/
abbrev Restriction (n : Nat) := Fin n → Option Bool

namespace Restriction

/-- The empty restriction leaving all `n` variables free. -/
def empty (n : Nat) : Restriction n := fun _ => none

/-- Predicate testing whether variable `i` is free under `ρ`. -/
def isFree {n : Nat} (ρ : Restriction n) (i : Fin n) : Bool :=
  (ρ i).isNone

/-- Predicate testing whether variable `i` is fixed to `b` under `ρ`. -/
def isFixedTo {n : Nat} (ρ : Restriction n) (b : Bool) (i : Fin n) : Bool :=
  ρ i == some b

/-- Number of free variables under `ρ`. -/
def freeCount {n : Nat} (ρ : Restriction n) : Nat :=
  finCount (isFree ρ)

/-- Number of variables fixed to `true` (`1`) under `ρ`. -/
def onesCount {n : Nat} (ρ : Restriction n) : Nat :=
  finCount (isFixedTo ρ true)

/-- Number of variables fixed to `false` (`0`) under `ρ`. -/
def zerosCount {n : Nat} (ρ : Restriction n) : Nat :=
  finCount (isFixedTo ρ false)

/-- Eccentricity `ecc(ρ) = |ρ⁻¹(1)| - |ρ⁻¹(0)| ∈ ℤ` (Fischer–Meyer–Paterson 1982). -/
def ecc {n : Nat} (ρ : Restriction n) : Int :=
  (onesCount ρ : Int) - (zerosCount ρ : Int)

/-- Signed central restriction: `ecc(ρ) ∈ {0, +1}` when `sign = true`, or
`ecc(ρ) ∈ {-1, 0}` when `sign = false`. Standard FMP centrality is `IsCentral true ρ`. -/
def IsCentral {n : Nat} (sign : Bool) (ρ : Restriction n) : Prop :=
  ecc ρ = 0 ∨ ecc ρ = if sign then 1 else -1

/-- `ρ'` extends `ρ` if every variable fixed by `ρ` keeps the same value in `ρ'`. -/
def Extends {n : Nat} (ρ' ρ : Restriction n) : Prop :=
  ∀ i b, ρ i = some b → ρ' i = some b

/-- Total assignment `x` is consistent with partial restriction `ρ`. -/
def Matches {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

/-- Apply `ρ` to a total assignment `x`, overriding fixed coordinates. -/
def apply {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => match ρ i with
    | none => x i
    | some b => b

/-- Fix coordinate `i` to `b` in restriction `ρ`. -/
def set {n : Nat} (ρ : Restriction n) (i : Fin n) (b : Bool) : Restriction n :=
  fun j => if j = i then some b else ρ j

/-- `apply ρ x` always matches `ρ`. -/
theorem matches_apply {n : Nat} (ρ : Restriction n) (x : Fin n → Bool) :
    Matches ρ (apply ρ x) := by
  intro i b hi
  simp [apply, hi]

/-- If `x` matches `ρ`, then `apply ρ x = x`. -/
theorem apply_eq_of_matches {n : Nat} {ρ : Restriction n} {x : Fin n → Bool}
    (h : Matches ρ x) : apply ρ x = x := by
  funext i
  simp only [apply]
  cases hρ : ρ i with
  | none => rfl
  | some b => exact (h i b hρ).symm

/-- `freeCount + onesCount + zerosCount = n`. -/
theorem free_ones_zeros_sum {n : Nat} (ρ : Restriction n) :
    freeCount ρ + onesCount ρ + zerosCount ρ = n := by
  have h1 : finSum (fun i =>
      (if isFree ρ i then 1 else 0) +
      (if isFixedTo ρ true i then 1 else 0) +
      (if isFixedTo ρ false i then 1 else 0)) = n := by
    rw [finSum_congr (g := fun _ => 1)]
    · exact finSum_ones
    · intro i
      cases hρ : ρ i with
      | none => simp [isFree, isFixedTo, hρ]
      | some b => cases b <;> simp [isFree, isFixedTo, hρ]
  rw [finSum_add, finSum_add] at h1
  exact h1

/-- The empty restriction has `freeCount = n`, `onesCount = 0`, `zerosCount = 0`, `ecc = 0`. -/
@[simp] theorem empty_freeCount (n : Nat) : freeCount (empty n) = n := by
  simp [freeCount, finCount, isFree, empty]

/-- The empty restriction has `onesCount = 0`. -/
@[simp] theorem empty_onesCount (n : Nat) : onesCount (empty n) = 0 := by
  simp [onesCount, finCount, isFixedTo, empty]

/-- The empty restriction has `zerosCount = 0`. -/
@[simp] theorem empty_zerosCount (n : Nat) : zerosCount (empty n) = 0 := by
  simp [zerosCount, finCount, isFixedTo, empty]

/-- The empty restriction has eccentricity `0`. -/
@[simp] theorem empty_ecc (n : Nat) : ecc (empty n) = 0 := by
  simp [ecc]

/-- The empty restriction is central for both signs. -/
theorem empty_isCentral (n : Nat) (sign : Bool) : IsCentral sign (empty n) :=
  Or.inl (empty_ecc n)

/-- Reflexivity of `Extends`. -/
theorem extends_refl {n : Nat} (ρ : Restriction n) : Extends ρ ρ :=
  fun _ _ h => h

/-- Transitivity of `Extends`. -/
theorem extends_trans {n : Nat} {ρ₂ ρ₁ ρ₀ : Restriction n}
    (h₂ : Extends ρ₂ ρ₁) (h₁ : Extends ρ₁ ρ₀) : Extends ρ₂ ρ₀ :=
  fun i b h => h₂ i b (h₁ i b h)

/-- Every restriction extends `empty`. -/
theorem extends_empty {n : Nat} (ρ : Restriction n) : Extends ρ (empty n) :=
  fun _ _ h => by simp [empty] at h

/-- If `ρ'` extends `ρ`, every assignment matching `ρ'` also matches `ρ`. -/
theorem matches_of_extends {n : Nat} {ρ' ρ : Restriction n} {x : Fin n → Bool}
    (hext : Extends ρ' ρ) (hx : Matches ρ' x) : Matches ρ x :=
  fun i b h => hx i b (hext i b h)

/-- If `ρ'` extends `ρ`, then every variable free in `ρ'` is also free in `ρ`. -/
theorem isFree_of_extends {n : Nat} {ρ' ρ : Restriction n} (hext : Extends ρ' ρ)
    {i : Fin n} (hfree : isFree ρ' i = true) : isFree ρ i = true := by
  simp only [isFree, Option.isNone_iff_eq_none] at hfree ⊢
  cases hρ : ρ i with
  | none => rfl
  | some b =>
    have h' := hext i b hρ
    rw [hfree] at h'
    cases h'

/-- Setting a free variable `i` extends `ρ`. -/
theorem extends_set {n : Nat} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    Extends (set ρ i b) ρ := by
  intro j c hj
  simp only [set]
  by_cases hji : j = i
  · subst hji; rw [hi] at hj; cases hj
  · simp [hji, hj]

/-- Setting a free variable `i` to `true` increases `onesCount` by `1` and keeps `zerosCount`. -/
theorem set_true_counts {n : Nat} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none) :
    onesCount (set ρ i true) = onesCount ρ + 1 ∧
    zerosCount (set ρ i true) = zerosCount ρ ∧
    freeCount (set ρ i true) + 1 = freeCount ρ := by
  refine ⟨?_, ?_, ?_⟩
  · have h : isFixedTo (set ρ i true) true =
        (fun j => if j = i then true else isFixedTo ρ true j) := by
      funext j; by_cases hji : j = i <;> simp [isFixedTo, set, hji]
    rw [onesCount, h]
    exact finCount_update_true _ i (by simp [isFixedTo, hi])
  · have h : isFixedTo (set ρ i true) false = isFixedTo ρ false := by
      funext j; by_cases hji : j = i
      · subst hji; simp [isFixedTo, set, hi]
      · simp [isFixedTo, set, hji]
    rw [zerosCount, h]; rfl
  · have h : isFree (set ρ i true) = (fun j => if j = i then false else isFree ρ j) := by
      funext j; by_cases hji : j = i <;> simp [isFree, set, hji]
    rw [freeCount, h]
    exact finCount_update_false _ i (by simp [isFree, hi])

/-- Setting a free variable `i` to `false` keeps `onesCount` and increases `zerosCount` by `1`. -/
theorem set_false_counts {n : Nat} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none) :
    onesCount (set ρ i false) = onesCount ρ ∧
    zerosCount (set ρ i false) = zerosCount ρ + 1 ∧
    freeCount (set ρ i false) + 1 = freeCount ρ := by
  refine ⟨?_, ?_, ?_⟩
  · have h : isFixedTo (set ρ i false) true = isFixedTo ρ true := by
      funext j; by_cases hji : j = i
      · subst hji; simp [isFixedTo, set, hi]
      · simp [isFixedTo, set, hji]
    rw [onesCount, h]; rfl
  · have h : isFixedTo (set ρ i false) false =
        (fun j => if j = i then true else isFixedTo ρ false j) := by
      funext j; by_cases hji : j = i <;> simp [isFixedTo, set, hji]
    rw [zerosCount, h]
    exact finCount_update_true _ i (by simp [isFixedTo, hi])
  · have h : isFree (set ρ i false) = (fun j => if j = i then false else isFree ρ j) := by
      funext j; by_cases hji : j = i <;> simp [isFree, set, hji]
    rw [freeCount, h]
    exact finCount_update_false _ i (by simp [isFree, hi])

/-- Setting a free variable `i` to `b` shifts eccentricity by `+1` (for `true`) or `-1` (`false`). -/
theorem ecc_set {n : Nat} {ρ : Restriction n} {i : Fin n} (hi : ρ i = none) (b : Bool) :
    ecc (set ρ i b) = ecc ρ + if b then 1 else -1 := by
  cases b
  · have ⟨h1, h2, _⟩ := set_false_counts hi
    simp only [ecc, h1, h2, Bool.false_eq_true, ↓reduceIte]; omega
  · have ⟨h1, h2, _⟩ := set_true_counts hi
    simp only [ecc, h1, h2, ↓reduceIte]; omega

end Restriction

/-- Simplifying smart gate constructor that collapses constant children. -/
def mkGateSimp {n : Nat} (op : Bool → Bool → Bool) : B2Form n → B2Form n → B2Form n
  | .const a, .const b => .const (op a b)
  | .const a, r =>
    if op a false = op a true then .const (op a false)
    else if op a true then r
    else r.neg
  | l, .const b =>
    if op false b = op true b then .const (op false b)
    else if op true b then l
    else l.neg
  | l, r => .gate op l r

private theorem eval_unary_simp {n : Nat} (u : Bool → Bool) (f : B2Form n) (x : Fin n → Bool) :
    (if u false = u true then B2Form.const (u false)
     else if u true then f
     else f.neg).eval x = u (f.eval x) := by
  cases h0 : u false <;> cases h1 : u true <;> cases hv : f.eval x <;>
    simp [B2Form.eval, hv, h0, h1]

/-- Semantics of `mkGateSimp` equals `op (eval l x) (eval r x)`. -/
theorem eval_mkGateSimp {n : Nat} (op : Bool → Bool → Bool) (l r : B2Form n)
    (x : Fin n → Bool) :
    (mkGateSimp op l r).eval x = op (l.eval x) (r.eval x) := by
  cases l with
  | const a =>
    cases r with
    | const b => rfl
    | var j => exact eval_unary_simp (op a) (.var j) x
    | gate op2 l2 r2 => exact eval_unary_simp (op a) (.gate op2 l2 r2) x
  | var i =>
    cases r with
    | const b => exact eval_unary_simp (fun a => op a b) (.var i) x
    | var _ => rfl
    | gate _ _ _ => rfl
  | gate op1 l1 r1 =>
    cases r with
    | const b => exact eval_unary_simp (fun a => op a b) (.gate op1 l1 r1) x
    | var _ => rfl
    | gate _ _ _ => rfl

private theorem leafSize_unary_simp_le {n : Nat} (u : Bool → Bool) (f : B2Form n) :
    (if u false = u true then B2Form.const (u false)
     else if u true then f
     else f.neg).leafSize ≤ f.leafSize := by
  cases h0 : u false <;> cases h1 : u true <;> simp [B2Form.leafSize, B2Form.leafSize_neg]

private theorem occCount_unary_simp_le {n : Nat} (u : Bool → Bool) (f : B2Form n) (i : Fin n) :
    (if u false = u true then B2Form.const (u false)
     else if u true then f
     else f.neg).occCount i ≤ f.occCount i := by
  have hneg : f.neg.occCount i = f.occCount i := by
    cases f <;> simp [B2Form.neg, B2Form.occCount]
  cases h0 : u false <;> cases h1 : u true <;> simp [B2Form.occCount, hneg]

/-- `mkGateSimp` never increases `leafSize`. -/
theorem leafSize_mkGateSimp_le {n : Nat} (op : Bool → Bool → Bool) (l r : B2Form n) :
    (mkGateSimp op l r).leafSize ≤ l.leafSize + r.leafSize := by
  cases l with
  | const a =>
    cases r with
    | const _ => exact Nat.zero_le _
    | var j => simpa [mkGateSimp, B2Form.leafSize] using leafSize_unary_simp_le (op a) (.var j)
    | gate op2 l2 r2 =>
      simpa [mkGateSimp, B2Form.leafSize] using leafSize_unary_simp_le (op a) (.gate op2 l2 r2)
  | var i =>
    cases r with
    | const b =>
      simpa [mkGateSimp, B2Form.leafSize] using leafSize_unary_simp_le (fun a => op a b) (.var i)
    | var _ => exact Nat.le_refl _
    | gate _ _ _ => exact Nat.le_refl _
  | gate op1 l1 r1 =>
    cases r with
    | const b =>
      simpa [mkGateSimp, B2Form.leafSize] using
        leafSize_unary_simp_le (fun a => op a b) (.gate op1 l1 r1)
    | var _ => exact Nat.le_refl _
    | gate _ _ _ => exact Nat.le_refl _

/-- `mkGateSimp` never increases `occCount` for any variable `i`. -/
theorem occCount_mkGateSimp_le {n : Nat} (op : Bool → Bool → Bool) (l r : B2Form n)
    (i : Fin n) : (mkGateSimp op l r).occCount i ≤ l.occCount i + r.occCount i := by
  cases l with
  | const a =>
    cases r with
    | const _ => exact Nat.zero_le _
    | var j =>
      simpa [mkGateSimp, B2Form.occCount] using occCount_unary_simp_le (op a) (.var j) i
    | gate op2 l2 r2 =>
      simpa [mkGateSimp, B2Form.occCount] using occCount_unary_simp_le (op a) (.gate op2 l2 r2) i
  | var j =>
    cases r with
    | const b =>
      simpa [mkGateSimp, B2Form.occCount] using occCount_unary_simp_le (fun a => op a b) (.var j) i
    | var _ => exact Nat.le_refl _
    | gate _ _ _ => exact Nat.le_refl _
  | gate op1 l1 r1 =>
    cases r with
    | const b =>
      simpa [mkGateSimp, B2Form.occCount] using
        occCount_unary_simp_le (fun a => op a b) (.gate op1 l1 r1) i
    | var _ => exact Nat.le_refl _
    | gate _ _ _ => exact Nat.le_refl _

/-- Restrict a `B2Form n` by partial assignment `ρ`, collapsing constant subformulas. -/
def restrictB2 {n : Nat} : B2Form n → Restriction n → B2Form n
  | .const b, _ => .const b
  | .var i, ρ => match ρ i with
    | none => .var i
    | some b => .const b
  | .gate op l r, ρ => mkGateSimp op (restrictB2 l ρ) (restrictB2 r ρ)

/-- `restrictB2` is semantically exact: `(restrictB2 φ ρ).eval x = φ.eval (ρ.apply x)`. -/
theorem eval_restrictB2 {n : Nat} (φ : B2Form n) (ρ : Restriction n) (x : Fin n → Bool) :
    (restrictB2 φ ρ).eval x = φ.eval (ρ.apply x) := by
  induction φ with
  | const _ => rfl
  | var i =>
    simp only [restrictB2, B2Form.eval, Restriction.apply]
    cases ρ i <;> rfl
  | gate op l r ihl ihr =>
    simp only [restrictB2, B2Form.eval, eval_mkGateSimp, ihl, ihr]

/-- `restrictB2` never increases `leafSize`. -/
theorem leafSize_restrictB2_le {n : Nat} (φ : B2Form n) (ρ : Restriction n) :
    (restrictB2 φ ρ).leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | var i =>
    simp only [restrictB2, B2Form.leafSize]
    cases ρ i <;> simp [B2Form.leafSize]
  | gate op l r ihl ihr =>
    exact Nat.le_trans (leafSize_mkGateSimp_le op _ _) (Nat.add_le_add ihl ihr)

/-- `restrictB2` never increases `occCount` of any variable. -/
theorem occCount_restrictB2_le {n : Nat} (φ : B2Form n) (ρ : Restriction n) (i : Fin n) :
    (restrictB2 φ ρ).occCount i ≤ φ.occCount i := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | var j =>
    simp only [restrictB2, B2Form.occCount]
    cases ρ j <;> simp [B2Form.occCount]
  | gate op l r ihl ihr =>
    exact Nat.le_trans (occCount_mkGateSimp_le op _ _ i) (Nat.add_le_add ihl ihr)

/-- Any variable fixed by `ρ` has `0` occurrences in `restrictB2 φ ρ`. -/
theorem occCount_restrictB2_of_fixed {n : Nat} (φ : B2Form n) {ρ : Restriction n}
    {i : Fin n} {b : Bool} (hi : ρ i = some b) :
    (restrictB2 φ ρ).occCount i = 0 := by
  induction φ with
  | const _ => rfl
  | var j =>
    simp only [restrictB2]
    by_cases hji : j = i
    · subst hji; simp [hi, B2Form.occCount]
    · cases ρ j <;> simp [B2Form.occCount, hji]
  | gate op l r ihl ihr =>
    simp only [restrictB2]
    have h := occCount_mkGateSimp_le op (restrictB2 l ρ) (restrictB2 r ρ) i
    omega

/-! ## Section 5: Affine Boolean Functions Under Restrictions -/

/-- XOR of the coordinates of `x : Fin n → Bool` selected by mask `mask : Fin n → Bool`. -/
def xorMask {n : Nat} (mask : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => if mask i then xor acc (x i) else acc) false

private theorem list_foldl_xor_shift {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc a => xor acc (f a)) init =
      xor init (l.foldl (fun acc a => xor acc (f a)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

/-- Helper list-XOR over a list of elements. -/
def listXor {α : Type} (l : List α) (f : α → Bool) : Bool :=
  l.foldl (fun acc a => xor acc (f a)) false

/-- `listXor` over `[]` is `false`. -/
@[simp] theorem listXor_nil {α : Type} (f : α → Bool) : listXor [] f = false := rfl

/-- `listXor` over `a :: l` XORs `f a` with `listXor l f`. -/
@[simp] theorem listXor_cons {α : Type} (a : α) (l : List α) (f : α → Bool) :
    listXor (a :: l) f = xor (f a) (listXor l f) := by
  simp only [listXor, List.foldl_cons, Bool.false_xor]
  exact list_foldl_xor_shift l f (f a)

/-- Pointwise equality implies equal `listXor`. -/
theorem listXor_congr {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : listXor l f = listXor l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listXor_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- `listXor` distributes over pointwise `xor`. -/
theorem listXor_xor {α : Type} (l : List α) (f g : α → Bool) :
    listXor l (fun a => xor (f a) (g a)) = xor (listXor l f) (listXor l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listXor_cons, ih]
    cases f a <;> cases g a <;> cases listXor l f <;> cases listXor l g <;> rfl

/-- `listXor` of `fun _ => false` is `false`. -/
@[simp] theorem listXor_false {α : Type} (l : List α) : listXor l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `xorMask` equals `listXor (List.finRange n) (fun i => mask i && x i)`. -/
theorem xorMask_eq_listXor {n : Nat} (mask x : Fin n → Bool) :
    xorMask mask x = listXor (List.finRange n) (fun i => mask i && x i) := by
  unfold xorMask listXor
  suffices ∀ (l : List (Fin n)) (init : Bool),
      l.foldl (fun acc i => if mask i then xor acc (x i) else acc) init =
      l.foldl (fun acc i => xor acc (mask i && x i)) init from this _ false
  intro l init
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    cases mask a <;> simp [ih]

/-- `xorMask` of the pointwise XOR of two masks equals the XOR of their `xorMask`s. -/
theorem xorMask_xor_mask {n : Nat} (m₁ m₂ x : Fin n → Bool) :
    xorMask (fun i => xor (m₁ i) (m₂ i)) x = xor (xorMask m₁ x) (xorMask m₂ x) := by
  rw [xorMask_eq_listXor, xorMask_eq_listXor, xorMask_eq_listXor, ← listXor_xor]
  apply listXor_congr
  intro i _
  cases m₁ i <;> cases m₂ i <;> cases x i <;> rfl

/-- `xorMask` with the all-`false` mask is `false`. -/
@[simp] theorem xorMask_false_mask {n : Nat} (x : Fin n → Bool) :
    xorMask (fun _ => false) x = false := by
  rw [xorMask_eq_listXor]
  simp

/-- Flipping a single coordinate `i` of `x` flips `xorMask mask x` iff `mask i = true`. -/
theorem xorMask_flip_coord {n : Nat} (mask x : Fin n → Bool) (i : Fin n) :
    xorMask mask (fun j => if j = i then !x j else x j) = xor (xorMask mask x) (mask i) := by
  rw [xorMask_eq_listXor, xorMask_eq_listXor]
  have hdiff : ∀ (l : List (Fin n)), l.Nodup →
      listXor l (fun j => mask j && (if j = i then !x j else x j)) =
        xor (listXor l (fun j => mask j && x j)) (if i ∈ l then mask i else false) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hnd
      simp only [listXor_cons, List.mem_cons]
      by_cases hai : a = i
      · subst a
        have hnot : i ∉ l := hnd.1
        rw [ih hnd.2]
        simp only [hnot, ↓reduceIte, Bool.xor_false, true_or]
        cases mask i <;> cases x i <;> cases listXor l (fun j => mask j && x j) <;> rfl
      · have hia : i ≠ a := Ne.symm hai
        rw [ih hnd.2]
        simp only [hai, hia, false_or, ↓reduceIte]
        cases mask a <;> cases x a <;> cases listXor l (fun j => mask j && x j) <;>
          cases (if i ∈ l then mask i else false) <;> rfl
  have hres := hdiff (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using hres

/-- A Boolean function `f : (Fin n → Bool) → Bool` is **affine under restriction `ρ`**
if on all assignments matching `ρ`, `f x = c ⊕ ⨁_{i ∈ mask} x_i` for some constant `c`
and subset `mask` of the free variables of `ρ`. -/
def IsAffineOn {n : Nat} (f : (Fin n → Bool) → Bool) (ρ : Restriction n) : Prop :=
  ∃ (c : Bool) (mask : Fin n → Bool),
    (∀ i, mask i = true → ρ.isFree i = true) ∧
    (∀ x, ρ.Matches x → f x = xor c (xorMask mask x))

/-- Every constant function is affine under any restriction `ρ`. -/
theorem isAffineOn_const {n : Nat} (c : Bool) (ρ : Restriction n) :
    IsAffineOn (fun _ : Fin n → Bool => c) ρ :=
  ⟨c, fun _ => false, fun _ h => Bool.noConfusion h, fun _ _ => by simp⟩

/-- Every single coordinate projection `fun x => x i` is affine under any restriction `ρ`. -/
theorem isAffineOn_var {n : Nat} (i : Fin n) (ρ : Restriction n) :
    IsAffineOn (fun x : Fin n → Bool => x i) ρ := by
  cases hρ : ρ i with
  | some b =>
    exact ⟨b, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => by simp [hx i b hρ]⟩
  | none =>
    refine ⟨false, fun j => if j = i then true else false, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp [Restriction.isFree, hρ]
      · simp [hji] at hj
    · intro x _
      dsimp only
      rw [Bool.false_xor, xorMask_eq_listXor]
      suffices ∀ (l : List (Fin n)), l.Nodup →
          listXor l (fun j => (if j = i then true else false) && x j) =
            if i ∈ l then x i else false by
        have hres := this (List.finRange n) (List.nodup_finRange n)
        simpa [List.mem_finRange] using hres.symm
      intro l hnd
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        simp only [listXor_cons, List.mem_cons]
        by_cases hai : a = i
        · subst a
          rw [ih hnd.2]
          simp [hnd.1]
        · have hia : i ≠ a := Ne.symm hai
          rw [ih hnd.2]
          simp [hai, hia]

/-- Affineness is preserved under restriction extensions. -/
theorem isAffineOn_of_extends {n : Nat} {f : (Fin n → Bool) → Bool}
    {ρ ρ' : Restriction n} (hext : ρ'.Extends ρ) (haff : IsAffineOn f ρ) :
    IsAffineOn f ρ' := by
  rcases haff with ⟨c, mask, hfree, heval⟩
  let mask' : Fin n → Bool := fun i => mask i && ρ'.isFree i
  let fixedVal : Fin n → Bool := fun i =>
    match ρ' i with
    | some b => b
    | none => false
  let c' : Bool := xor c (xorMask (fun i => mask i && !(ρ'.isFree i)) fixedVal)
  refine ⟨c', mask', ?_, ?_⟩
  · intro i hi
    simp only [mask', Bool.and_eq_true] at hi
    exact hi.2
  · intro x hx
    rw [heval x (Restriction.matches_of_extends hext hx)]
    have hsplit : mask = fun i => xor (mask i && ρ'.isFree i) (mask i && !(ρ'.isFree i)) := by
      funext i; cases mask i <;> cases ρ'.isFree i <;> rfl
    have hfixed : xorMask (fun i => mask i && !(ρ'.isFree i)) x =
        xorMask (fun i => mask i && !(ρ'.isFree i)) fixedVal := by
      rw [xorMask_eq_listXor, xorMask_eq_listXor]
      apply listXor_congr
      intro i _
      cases hρ' : ρ' i with
      | none => simp [Restriction.isFree, hρ']
      | some b =>
        have hxi := hx i b hρ'
        simp [fixedVal, hρ', hxi]
    have hxm : xorMask mask x =
        xor (xorMask mask' x) (xorMask (fun i => mask i && !(ρ'.isFree i)) fixedVal) := by
      rw [← hfixed, ← xorMask_xor_mask]
      exact congrArg (fun m => xorMask m x) hsplit
    rw [hxm]
    simp only [c']
    cases c <;> cases xorMask mask' x <;>
      cases xorMask (fun i => mask i && !ρ'.isFree i) fixedVal <;> rfl

/-- Affineness is closed under `xor` with a constant (including negation). -/
theorem isAffineOn_xor_const {n : Nat} {f : (Fin n → Bool) → Bool} {ρ : Restriction n}
    (haff : IsAffineOn f ρ) (d : Bool) :
    IsAffineOn (fun x => xor (f x) d) ρ := by
  rcases haff with ⟨c, mask, hfree, heval⟩
  refine ⟨xor c d, mask, hfree, fun x hx => ?_⟩
  dsimp only
  rw [heval x hx]
  cases c <;> cases d <;> cases xorMask mask x <;> rfl

/-- Affineness is closed under pointwise `xor` (and `xnor`) of two affine functions. -/
theorem isAffineOn_xor {n : Nat} {f g : (Fin n → Bool) → Bool} {ρ : Restriction n}
    (hf : IsAffineOn f ρ) (hg : IsAffineOn g ρ) (flip : Bool) :
    IsAffineOn (fun x => xor (xor (f x) (g x)) flip) ρ := by
  rcases hf with ⟨c₁, m₁, hfree₁, heval₁⟩
  rcases hg with ⟨c₂, m₂, hfree₂, heval₂⟩
  refine ⟨xor (xor c₁ c₂) flip, fun i => xor (m₁ i) (m₂ i), ?_, ?_⟩
  · intro i hi
    cases hm₁ : m₁ i <;> cases hm₂ : m₂ i <;> simp [hm₁, hm₂] at hi
    · exact hfree₂ i hm₂
    · exact hfree₁ i hm₁
  · intro x hx
    dsimp only
    rw [heval₁ x hx, heval₂ x hx, xorMask_xor_mask]
    cases c₁ <;> cases c₂ <;> cases flip <;>
      cases xorMask m₁ x <;> cases xorMask m₂ x <;> rfl

/-- Every Boolean function on a restriction with at most `1` free variable is affine. -/
theorem isAffineOn_of_freeCount_le_one {n : Nat} (f : (Fin n → Bool) → Bool)
    {ρ : Restriction n} (hfree : ρ.freeCount ≤ 1) : IsAffineOn f ρ := by
  by_cases hz : ρ.freeCount = 0
  · have hall : ∀ i, ρ.isFree i = false := (finCount_eq_zero_iff _).mp hz
    let x₀ : Fin n → Bool := ρ.apply (fun _ => false)
    refine ⟨f x₀, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
    have hxeq : x = x₀ := by
      funext i
      have hni := hall i
      simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hni
      rcases hni with ⟨b, hb⟩
      rw [hx i b hb]
      simp [x₀, Restriction.apply, hb]
    simp [hxeq]
  · have hpos : 0 < ρ.freeCount := by omega
    rcases exists_of_finCount_pos ρ.isFree hpos with ⟨v, hv⟩
    have hvnone : ρ v = none := Option.isNone_iff_eq_none.mp hv
    have hother : ∀ j, j ≠ v → ρ.isFree j = false := by
      intro j hjv
      cases hfj : ρ.isFree j
      · rfl
      · exfalso
        have hle : finCount (fun k => if k = v || k = j then true else false) ≤ ρ.freeCount := by
          apply finCount_le_finCount
          intro k hk
          by_cases hkv : k = v
          · subst hkv; exact hv
          · by_cases hkj : k = j
            · subst hkj; exact hfj
            · simp [hkv, hkj] at hk
        have h2 : finCount (fun k => if k = v || k = j then true else false) = 2 := by
          have hstep := finCount_update_true (fun k => if k = j then true else false) v
            (by simp [Ne.symm hjv])
          have heq : (fun k => if k = v then true else if k = j then true else false) =
              (fun k => if k = v || k = j then true else false) := by
            funext k; by_cases hkv : k = v <;> by_cases hkj : k = j <;> simp [hkv, hkj]
          rw [heq] at hstep
          have h1 : finCount (fun k : Fin n => if k = j then true else false) = 1 := by
            simp [finCount]
          omega
        omega
    let x0 : Fin n → Bool := ρ.apply (fun _ => false)
    let x1 : Fin n → Bool := ρ.apply (fun _ => true)
    have hchar : ∀ x, ρ.Matches x → x = (if x v then x1 else x0) := by
      intro x hx
      funext j
      by_cases hjv : j = v
      · subst hjv
        cases hxv : x j <;> simp [x0, x1, Restriction.apply, hvnone]
      · have hnj := hother j hjv
        simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hnj
        rcases hnj with ⟨b, hb⟩
        cases hxv : x v <;> simp [x0, x1, Restriction.apply, hb, hx j b hb]
    by_cases hconst : f x0 = f x1
    · refine ⟨f x0, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
      rw [hchar x hx]
      cases x v <;> simp [hconst]
    · have hvar := isAffineOn_var v ρ
      have hflip : ∀ x, ρ.Matches x → f x = xor (x v) (f x0) := by
        intro x hx
        have hfx : f x = f (if x v then x1 else x0) := congrArg f (hchar x hx)
        rw [hfx]
        cases hxv : x v
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        · simp only [↓reduceIte, Bool.true_xor]
          cases h0 : f x0 <;> cases h1 : f x1
          · exact False.elim (hconst (h0.trans h1.symm))
          · rfl
          · rfl
          · exact False.elim (hconst (h0.trans h1.symm))
      rcases isAffineOn_xor_const hvar (f x0) with ⟨c, mask, hmf, hme⟩
      exact ⟨c, mask, hmf, fun x hx => (hflip x hx).trans (hme x hx)⟩

/-! ## Section 6: Symmetric Boolean Functions, Period-2 Classification, and `PARITY` -/

/-- Hamming weight of a Boolean input vector `x : Fin n → Bool`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  finCount x

/-- Hamming weight is at most `n`. -/
theorem hammingWeight_le {n : Nat} (x : Fin n → Bool) : hammingWeight x ≤ n :=
  finCount_le x

/-- Evaluate a symmetric Boolean function given by its spectrum `σ : Fin (n + 1) → Bool`. -/
def evalSym {n : Nat} (σ : Fin (n + 1) → Bool) (x : Fin n → Bool) : Bool :=
  σ ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩

/-- Majority spectrum `MAJ_n`: `true` iff `2 * w ≥ n` (exact majority for odd `n`,
`w ≥ n / 2` for even `n`; e.g., `MAJ_3` is `w ≥ 2`). -/
def majSpectrum (n : Nat) : Fin (n + 1) → Bool :=
  fun w => decide (n ≤ 2 * w.val)

/-- Majority Boolean function `MAJ_n`. -/
def majFn (n : Nat) : (Fin n → Bool) → Bool :=
  evalSym (majSpectrum n)

/-- Threshold spectrum `Th_k^n`: `true` iff `w ≥ k`. -/
def thSpectrum (n k : Nat) : Fin (n + 1) → Bool :=
  fun w => decide (k ≤ w.val)

/-- Threshold Boolean function `Th_k^n`. -/
def thFn (n k : Nat) : (Fin n → Bool) → Bool :=
  evalSym (thSpectrum n k)

/-- Modular spectrum `MOD_m^n`: `true` iff `w % m = 0`. -/
def modSpectrum (n m : Nat) : Fin (n + 1) → Bool :=
  fun w => decide (w.val % m = 0)

/-- Modular Boolean function `MOD_m^n`. -/
def modFn (n m : Nat) : (Fin n → Bool) → Bool :=
  evalSym (modSpectrum n m)

/-- Parity spectrum `PARITY_n`: `true` iff `w % 2 = 1`. -/
def paritySpectrum (n : Nat) : Fin (n + 1) → Bool :=
  fun w => decide (w.val % 2 = 1)

/-- Parity Boolean function `PARITY_n`. -/
def parityFn (n : Nat) : (Fin n → Bool) → Bool :=
  evalSym (paritySpectrum n)

/-- Period-2 predicate on a symmetric spectrum `σ : Fin (n + 1) → Bool`:
`σ(w + 2) = σ(w)` for all `w` with `w + 2 ≤ n`. -/
def IsPeriod2 {n : Nat} (σ : Fin (n + 1) → Bool) : Prop :=
  ∀ (w : Nat) (hw : w + 2 ≤ n),
    σ ⟨w, by omega⟩ = σ ⟨w + 2, by omega⟩

/-- Construct an input vector `prefixOnes n w` whose first `w` coordinates are `true`
and the rest are `false`. -/
def prefixOnes (n w : Nat) : Fin n → Bool :=
  fun i => decide (i.val < w)

/-- The Hamming weight of `prefixOnes n w` is `min w n`. -/
theorem hammingWeight_prefixOnes (n w : Nat) (hw : w ≤ n) :
    hammingWeight (prefixOnes n w) = w := by
  induction w with
  | zero =>
    rw [hammingWeight, finCount_eq_zero_iff]
    intro i; simp [prefixOnes]
  | succ w ih =>
    have hlt : w < n := by omega
    have hstep := finCount_update_true (prefixOnes n w) ⟨w, hlt⟩ (by simp [prefixOnes])
    have heq : (fun j : Fin n => if j = ⟨w, hlt⟩ then true else prefixOnes n w j) =
        prefixOnes n (w + 1) := by
      funext j
      by_cases hj : j = ⟨w, hlt⟩
      · subst hj; simp [prefixOnes]
      · have hne : j.val ≠ w := fun h => hj (Fin.ext h)
        simp only [hj, ↓reduceIte, prefixOnes]
        by_cases hlt' : j.val < w <;> simp [hlt', Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, hne]
    rw [hammingWeight, ← heq, hstep, ← hammingWeight, ih (by omega)]

/-- `xorMask (fun _ => true) x` equals `parityFn n x`. -/
theorem xorMask_all_eq_parity {n : Nat} (x : Fin n → Bool) :
    xorMask (fun _ => true) x = parityFn n x := by
  suffices ∀ (k : Nat) (y : Fin n → Bool), hammingWeight y = k →
      xorMask (fun _ => true) y = decide (k % 2 = 1) by
    exact this (hammingWeight x) x rfl
  intro k
  induction k with
  | zero =>
    intro y hy
    have hall : ∀ i, y i = false := (finCount_eq_zero_iff y).mp hy
    have hzero : xorMask (fun _ => true) y = false := by
      rw [xorMask_eq_listXor]
      rw [listXor_congr (g := fun _ => false)]
      · exact listXor_false _
      · intro i _; simp [hall i]
    simp [hzero]
  | succ k ih =>
    intro y hy
    rcases exists_of_finCount_pos y (by rw [← hammingWeight, hy]; omega) with ⟨i, hi⟩
    let y' : Fin n → Bool := fun j => if j = i then false else y j
    have hy'w : hammingWeight y' = k := by
      have hdec := finCount_update_false y i hi
      change hammingWeight y' + 1 = hammingWeight y at hdec
      omega
    have hyflip : y = fun j => if j = i then !y' j else y' j := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [y', hi]
      · simp [y', hji]
    have hxm : xorMask (fun _ => true) y = xor (xorMask (fun _ => true) y') true := by
      rw [← xorMask_flip_coord (fun _ => true) y' i]
      exact congrArg (xorMask (fun _ => true)) hyflip
    rw [hxm, ih y' hy'w]
    have hmod : (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
    cases hk : decide (k % 2 = 1) <;> simp_all

/-- Flipping `i` from `false` to `true` increases `hammingWeight` by `1`. -/
theorem hammingWeight_set_true {n : Nat} (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    hammingWeight (fun j => if j = i then true else x j) = hammingWeight x + 1 :=
  finCount_update_true x i hi

/-- **FMP Period-2 / Affine Classification Theorem:** A symmetric Boolean function on `n`
variables is affine (under `Restriction.empty`) iff its spectrum has period `2`
(i.e. `0`, `1`, `PARITY`, or `¬PARITY`). -/
theorem sym_isAffine_iff_period2 {n : Nat} (σ : Fin (n + 1) → Bool) :
    IsAffineOn (evalSym σ) (Restriction.empty n) ↔ IsPeriod2 σ := by
  constructor
  · intro ⟨c, mask, _, heval⟩ w hw
    let x0 : Fin n → Bool := prefixOnes n w
    have hlt1 : w < n := by omega
    have hlt2 : w + 1 < n := by omega
    let i1 : Fin n := ⟨w, hlt1⟩
    let i2 : Fin n := ⟨w + 1, hlt2⟩
    let x1 : Fin n → Bool := fun j => if j = i1 then !x0 j else x0 j
    let x2 : Fin n → Bool := fun j => if j = i2 then !x0 j else x0 j
    let x12 : Fin n → Bool := fun j => if j = i2 then !x1 j else x1 j
    have hx0w : hammingWeight x0 = w := hammingWeight_prefixOnes n w (by omega)
    have hxi1 : x0 i1 = false := by simp [x0, i1, prefixOnes]
    have hxi2 : x0 i2 = false := by simp [x0, i2, prefixOnes]
    have hx1i2 : x1 i2 = false := by
      have hne : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
      simp [x1, hne, hxi2]
    have hx1w : hammingWeight x1 = w + 1 := by
      have heq : x1 = fun j => if j = i1 then true else x0 j := by
        funext j; by_cases h : j = i1
        · subst h; simp [x1, hxi1]
        · simp [x1, h]
      rw [heq, hammingWeight_set_true x0 i1 hxi1, hx0w]
    have hx2w : hammingWeight x2 = w + 1 := by
      have heq : x2 = fun j => if j = i2 then true else x0 j := by
        funext j; by_cases h : j = i2
        · subst h; simp [x2, hxi2]
        · simp [x2, h]
      rw [heq, hammingWeight_set_true x0 i2 hxi2, hx0w]
    have hx12w : hammingWeight x12 = w + 2 := by
      have heq : x12 = fun j => if j = i2 then true else x1 j := by
        funext j; by_cases h : j = i2
        · subst h; simp [x12, hx1i2]
        · simp [x12, h]
      rw [heq, hammingWeight_set_true x1 i2 hx1i2, hx1w]
    have hm : ∀ x, (Restriction.empty n).Matches x := fun _ _ _ h => by simp [Restriction.empty] at h
    have e0 := heval x0 (hm x0)
    have e1 := heval x1 (hm x1)
    have e2 := heval x2 (hm x2)
    have e12 := heval x12 (hm x12)
    simp only [evalSym, hx0w, hx1w, hx2w, hx12w] at e0 e1 e2 e12
    have f1 : xorMask mask x1 = xor (xorMask mask x0) (mask i1) := xorMask_flip_coord mask x0 i1
    have f2 : xorMask mask x2 = xor (xorMask mask x0) (mask i2) := xorMask_flip_coord mask x0 i2
    have f12 : xorMask mask x12 = xor (xorMask mask x1) (mask i2) := xorMask_flip_coord mask x1 i2
    rw [f1] at e1
    rw [f2] at e2
    rw [f12, f1] at e12
    have hmi : mask i1 = mask i2 := by
      have h12 : xor c (xor (xorMask mask x0) (mask i1)) =
          xor c (xor (xorMask mask x0) (mask i2)) := e1.symm.trans e2
      cases hc : c <;> cases hxm : xorMask mask x0 <;>
        cases hm1 : mask i1 <;> cases hm2 : mask i2 <;> simp_all
    rw [e0, e12, hmi]
    cases c <;> cases xorMask mask x0 <;> cases mask i2 <;> rfl
  · intro hper
    cases n with
    | zero =>
      refine ⟨σ ⟨0, by omega⟩, fun _ => false, fun _ h => Bool.noConfusion h, fun x _ => ?_⟩
      have hw : hammingWeight x = 0 := Nat.le_zero.mp (hammingWeight_le x)
      simp [evalSym, hw]
    | succ m =>
      have hstep : ∀ k (hk : k ≤ m + 1),
          σ ⟨k, by omega⟩ = if k % 2 = 0 then σ ⟨0, by omega⟩ else σ ⟨1, by omega⟩ := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            rw [← hper k hk, ih k (by omega) (by omega)]
            have hmod : (k + 2) % 2 = k % 2 := by omega
            simp [hmod]
      by_cases h01 : σ ⟨0, by omega⟩ = σ ⟨1, by omega⟩
      · refine ⟨σ ⟨0, by omega⟩, fun _ => false, fun _ h => Bool.noConfusion h, fun x _ => ?_⟩
        simp only [evalSym, hstep (hammingWeight x) (hammingWeight_le x), xorMask_false_mask,
          Bool.xor_false]
        by_cases hmod : hammingWeight x % 2 = 0
        · simp [hmod]
        · simp only [hmod, ↓reduceIte]; exact h01.symm
      · refine ⟨σ ⟨0, by omega⟩, fun _ => true, fun _ _ => rfl, fun x _ => ?_⟩
        rw [xorMask_all_eq_parity, evalSym, parityFn, evalSym, paritySpectrum,
          hstep (hammingWeight x) (hammingWeight_le x)]
        have hrem : hammingWeight x % 2 = 0 ∨ hammingWeight x % 2 = 1 := by omega
        rcases hrem with h0 | h1
        · simp [h0]
        · simp only [h1, Nat.one_ne_zero, ↓reduceIte, decide_true]
          cases ha : σ ⟨0, by omega⟩ <;> cases hb : σ ⟨1, by omega⟩ <;> simp_all

/-! ## Section 7: Exact Linear `B_2` Formulas for `PARITY`, `AND`, and `OR` -/

/-- Explicit fold of a binary gate `op` over a list of `Fin n` indices with base `init`. -/
def foldB2Gate {n : Nat} (op : Bool → Bool → Bool) (init : Bool) : List (Fin n) → B2Form n
  | [] => .const init
  | [i] => .var i
  | i :: j :: rest => .gate op (.var i) (foldB2Gate op init (j :: rest))

/-- Exact `leafSize` of `foldB2Gate` equals the length of the index list. -/
theorem leafSize_foldB2Gate {n : Nat} (op : Bool → Bool → Bool) (init : Bool)
    (l : List (Fin n)) : (foldB2Gate op init l).leafSize = l.length := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: j :: rest =>
    simp only [foldB2Gate, B2Form.leafSize, List.length_cons]
    have ih := leafSize_foldB2Gate op init (j :: rest)
    simp only [List.length_cons] at ih
    omega

/-- Explicit linear-size `B_2` formula computing `PARITY_n` with exactly `n` variable leaves. -/
def parityB2Form (n : Nat) : B2Form n :=
  foldB2Gate xor false (List.finRange n)

/-- `parityB2Form n` has exact variable-leaf size `n`. -/
theorem leafSize_parityB2Form (n : Nat) : (parityB2Form n).leafSize = n := by
  rw [parityB2Form, leafSize_foldB2Gate, List.length_finRange]

private theorem eval_foldB2Gate_xor {n : Nat} (l : List (Fin n)) (x : Fin n → Bool) :
    (foldB2Gate xor false l).eval x = listXor l x := by
  match l with
  | [] => rfl
  | [i] => simp [foldB2Gate, B2Form.eval]
  | i :: j :: rest =>
    rw [foldB2Gate, B2Form.eval, listXor_cons, eval_foldB2Gate_xor (j :: rest) x]
    rfl

/-- `parityB2Form n` computes `parityFn n` on every input. -/
theorem eval_parityB2Form (n : Nat) : (parityB2Form n).eval = parityFn n := by
  funext x
  rw [parityB2Form, eval_foldB2Gate_xor, ← xorMask_all_eq_parity, xorMask_eq_listXor]
  apply listXor_congr
  intro i _; simp

/-- Every `B_2` formula computing `PARITY_n` must use every variable at least once. -/
theorem occCount_ge_one_of_parity {n : Nat} {φ : B2Form n} (hφ : φ.eval = parityFn n)
    (i : Fin n) : 1 ≤ φ.occCount i := by
  cases Nat.eq_zero_or_pos (φ.occCount i) with
  | inr hpos => exact hpos
  | inl hzero =>
    exfalso
    let x : Fin n → Bool := fun _ => false
    let y : Fin n → Bool := fun j => if j = i then true else false
    have heq : φ.eval x = φ.eval y := by
      apply B2Form.eval_eq_of_occCount_zero
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hzero)
      simp [x, y, hji]
    rw [hφ] at heq
    have hxw : hammingWeight x = 0 := by simp [hammingWeight, finCount, x]
    have hyw : hammingWeight y = 1 := by
      have h := hammingWeight_set_true x i rfl
      rw [hxw] at h
      exact h
    simp [parityFn, evalSym, paritySpectrum, hxw, hyw] at heq

/-- **Exact Linear `B_2` Formula Complexity of `PARITY_n`:**
`L_{B2}^*(PARITY_n) = n` for every `n : Nat`. -/
theorem parity_exact_b2_size (n : Nat) : IsMinB2FormulaSize (parityFn n) n := by
  refine ⟨⟨parityB2Form n, eval_parityB2Form n, Nat.le_of_eq (leafSize_parityB2Form n)⟩, ?_⟩
  intro φ hφ
  rw [← B2Form.sum_occCount_eq_leafSize]
  have h := finSum_le_finSum (f := fun _ : Fin n => 1) (g := fun i => φ.occCount i)
    (fun i => occCount_ge_one_of_parity hφ i)
  simpa using h

/-- Explicit `n`-leaf `B_2` formula computing `OR_n` (`Th_1^n`). -/
def orB2Form (n : Nat) : B2Form n :=
  foldB2Gate or false (List.finRange n)

/-- `orB2Form n` has exact variable-leaf size `n`. -/
theorem leafSize_orB2Form (n : Nat) : (orB2Form n).leafSize = n := by
  rw [orB2Form, leafSize_foldB2Gate, List.length_finRange]

private theorem eval_foldB2Gate_or {n : Nat} (l : List (Fin n)) (x : Fin n → Bool) :
    (foldB2Gate or false l).eval x = l.any x := by
  match l with
  | [] => rfl
  | [i] => simp [foldB2Gate, B2Form.eval]
  | i :: j :: rest =>
    rw [foldB2Gate, B2Form.eval, List.any_cons, eval_foldB2Gate_or (j :: rest) x]
    rfl

/-- `orB2Form n` computes `Th_1^n` (`hammingWeight x ≥ 1`). -/
theorem eval_orB2Form (n : Nat) : (orB2Form n).eval = thFn n 1 := by
  funext x
  rw [orB2Form, eval_foldB2Gate_or, thFn, evalSym, thSpectrum]
  cases h : (List.finRange n).any x
  · have hall : ∀ i, x i = false := fun i => by
      have hni := List.any_eq_false.mp h i (List.mem_finRange i)
      cases hxi : x i <;> simp_all
    have hw : hammingWeight x = 0 := (finCount_eq_zero_iff x).mpr hall
    simp [hw]
  · rcases List.any_eq_true.mp h with ⟨i, _, hxi⟩
    have hpos : 0 < hammingWeight x := finCount_pos_of_mem x hxi
    simp [show 1 ≤ hammingWeight x by omega]

/-- Explicit `n`-leaf `B_2` formula computing `AND_n` (`Th_n^n`). -/
def andB2Form (n : Nat) : B2Form n :=
  foldB2Gate and true (List.finRange n)

/-- `andB2Form n` has exact variable-leaf size `n`. -/
theorem leafSize_andB2Form (n : Nat) : (andB2Form n).leafSize = n := by
  rw [andB2Form, leafSize_foldB2Gate, List.length_finRange]

private theorem eval_foldB2Gate_and {n : Nat} (l : List (Fin n)) (x : Fin n → Bool) :
    (foldB2Gate and true l).eval x = l.all x := by
  match l with
  | [] => rfl
  | [i] => simp [foldB2Gate, B2Form.eval]
  | i :: j :: rest =>
    rw [foldB2Gate, B2Form.eval, List.all_cons, eval_foldB2Gate_and (j :: rest) x]
    rfl

/-- `andB2Form n` computes `Th_n^n` (`hammingWeight x ≥ n`). -/
theorem eval_andB2Form (n : Nat) : (andB2Form n).eval = thFn n n := by
  funext x
  rw [andB2Form, eval_foldB2Gate_and, thFn, evalSym, thSpectrum]
  cases h : (List.finRange n).all x
  · have hne : ¬ (∀ i, x i = true) := fun hall => by
      have ht : (List.finRange n).all x = true :=
        List.all_eq_true.mpr (fun i _ => hall i)
      rw [ht] at h; cases h
    have hcomp : 0 < finCount (fun i => !x i) := by
      cases Nat.eq_zero_or_pos (finCount (fun i => !x i)) with
      | inr hpos => exact hpos
      | inl h0 =>
        exfalso
        have hall := (finCount_eq_zero_iff _).mp h0
        exact hne fun i => by cases hxi : x i <;> simp_all
    have hsum := finCount_add_compl x
    have hlt : hammingWeight x < n := by change finCount x < n; omega
    simp [Nat.not_le.mpr hlt]
  · have hall : ∀ i, x i = true := fun i => List.all_eq_true.mp h i (List.mem_finRange i)
    have h0 : finCount (fun i => !x i) = 0 :=
      (finCount_eq_zero_iff _).mpr (fun i => by simp [hall i])
    have hsum := finCount_add_compl x
    have heq : hammingWeight x = n := by change finCount x = n; omega
    simp [heq]

end PNP.FMP82FullBasisFormulaCore
