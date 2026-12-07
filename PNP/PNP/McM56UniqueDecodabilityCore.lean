/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Length Codes, Prefix-Freeness, Unique Decodability, and Kraft's Inequality

This module develops the foundational theory of finite variable-length codes over a `D`-ary
channel alphabet (`D = |Γ| > 0`), preparing the algebraic and combinatorial infrastructure for
Brockway McMillan's 1956 theorem (*Two inequalities implied by unique decipherability*,
IRE Trans. Inform. Theory 2(4):115–116, `doi:10.1109/tit.1956.1056818`).

## Main Definitions and Theorems

1. **Codebooks and message encoding (`CodeBook`, `encodeWord`):**
   A `CodeBook S Γ` assigns a channel word `c.encode a : List Γ` to each source symbol `a : S`,
   extended homomorphically to messages by concatenation `encodeWord c xs := xs.flatMap c.encode`.
2. **Code classes (`IsNonSingular`, `IsPrefixFree`, `IsSuffixFree`, `IsUniquelyDecodable`):**
   - `IsPrefixFree.isUniquelyDecodable`: every prefix-free (instantaneous) code is uniquely
     decodable.
   - `IsSuffixFree.isUniquelyDecodable`: every suffix-free code is uniquely decodable (via word
     reversal).
   - `suffixCode01_ud_not_prefix`: strict separation between unique decodability and
     prefix-freeness witnessed by the binary suffix-free code `{"0", "01"}`.
3. **Kraft's Inequality and Constructive Converse (`kraft_ineq_prefix_free`,
   `kraft_prefix_code_exists`, `kraft_iff_prefix_code_exists`):**
   - Exact integer-scaled equivalence `kraft_sum_le_one_iff_nat_scaled`:
     `∑ a, (1 / D : ℚ) ^ (ℓ a) ≤ 1 ↔ ∑ a, D ^ (L - ℓ a) ≤ D ^ L` for any `L ≥ max ℓ`.
   - Forward direction (`kraft_ineq_prefix_free`): every `D`-ary prefix-free code satisfies
     `∑ a, (1 / D : ℚ) ^ (c.encode a).length ≤ 1`, proved by counting disjoint length-`L`
     extensions inside `Fin L → Γ`.
   - Constructive converse (`kraft_prefix_code_exists`): given positive target lengths `ℓ` with
     `∑ a, (1 / D : ℚ) ^ (ℓ a) ≤ 1`, sorting symbols by non-decreasing length and assigning
     aligned big-endian base-`D` prefixes yields a `D`-ary prefix-free code with exact lengths `ℓ`.
-/

namespace PNP
namespace McM56UniqueDecodabilityCore

/-! ## Section 1: Codebooks, Message Encoding, and Basic Code Properties -/

/-- A variable-length codebook assigning a channel codeword in `List Γ` to each source symbol
in `S`. -/
structure CodeBook (S Γ : Type) where
  -- Maps each source symbol to its channel codeword.
  encode : S → List Γ

/-- Encodes a sequence of source symbols by concatenating their codewords. -/
def encodeWord {S Γ : Type} (c : CodeBook S Γ) (xs : List S) : List Γ :=
  xs.flatMap c.encode

/-- Encoding the empty message yields the empty channel string. -/
@[simp] theorem encodeWord_nil {S Γ : Type} (c : CodeBook S Γ) :
    encodeWord c [] = [] := rfl

/-- Encoding `a :: xs` prepends `c.encode a` to `encodeWord c xs`. -/
@[simp] theorem encodeWord_cons {S Γ : Type} (c : CodeBook S Γ) (a : S) (xs : List S) :
    encodeWord c (a :: xs) = c.encode a ++ encodeWord c xs := rfl

/-- Encoding is a monoid homomorphism from `List S` to `List Γ`. -/
@[simp] theorem encodeWord_append {S Γ : Type} (c : CodeBook S Γ) (xs ys : List S) :
    encodeWord c (xs ++ ys) = encodeWord c xs ++ encodeWord c ys := by
  simp [encodeWord, List.flatMap_append]

/-- The length of an encoded message is the sum of the lengths of its codewords. -/
theorem encodeWord_length {S Γ : Type} (c : CodeBook S Γ) (xs : List S) :
    (encodeWord c xs).length = (xs.map fun a => (c.encode a).length).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

/-- A codebook is non-singular if distinct source symbols receive distinct codewords. -/
def IsNonSingular {S Γ : Type} (c : CodeBook S Γ) : Prop :=
  Function.Injective c.encode

/-- A codebook is uniquely decodable if message encoding `encodeWord c` is injective on all
finite symbol sequences. -/
def IsUniquelyDecodable {S Γ : Type} (c : CodeBook S Γ) : Prop :=
  Function.Injective (encodeWord c)

/-- A codebook is prefix-free (instantaneous) if every codeword is nonempty and no codeword is
a prefix of another distinct symbol's codeword. -/
def IsPrefixFree {S Γ : Type} (c : CodeBook S Γ) : Prop :=
  (∀ a : S, c.encode a ≠ []) ∧ ∀ a b : S, c.encode a <+: c.encode b → a = b

/-- A codebook is suffix-free if every codeword is nonempty and no codeword is a suffix of
another distinct symbol's codeword. -/
def IsSuffixFree {S Γ : Type} (c : CodeBook S Γ) : Prop :=
  (∀ a : S, c.encode a ≠ []) ∧ ∀ a b : S, c.encode a <:+ c.encode b → a = b

/-- Reversing every codeword of a codebook yields the dual codebook. -/
def revCodeBook {S Γ : Type} (c : CodeBook S Γ) : CodeBook S Γ where
  encode a := (c.encode a).reverse

/-- Reversing an encoded message equals encoding the reversed message with `revCodeBook c`. -/
theorem encodeWord_reverse {S Γ : Type} (c : CodeBook S Γ) (xs : List S) :
    (encodeWord c xs).reverse = encodeWord (revCodeBook c) xs.reverse := by
  induction xs with
  | nil => simp [revCodeBook]
  | cons a xs ih => simp [revCodeBook, ih]

/-- Every codeword in a uniquely decodable codebook is nonempty. -/
theorem IsUniquelyDecodable.nonempty_codeword {S Γ : Type} {c : CodeBook S Γ}
    (h : IsUniquelyDecodable c) (a : S) : c.encode a ≠ [] := by
  intro ha
  have heq : encodeWord c [a] = encodeWord c [] := by simp [ha]
  have hnil : [a] = ([] : List S) := h heq
  exact List.cons_ne_nil a [] hnil

/-- Every uniquely decodable codebook is non-singular. -/
theorem IsUniquelyDecodable.isNonSingular {S Γ : Type} {c : CodeBook S Γ}
    (h : IsUniquelyDecodable c) : IsNonSingular c := by
  intro a b hab
  have heq : encodeWord c [a] = encodeWord c [b] := by simp [hab]
  exact List.cons.inj (h heq) |>.1

/-- Two prefixes of the same list are prefix-comparable. -/
private theorem prefix_or_prefix_of_append_eq {α : Type} {u v x y : List α}
    (h : u ++ x = v ++ y) : u <+: v ∨ v <+: u := by
  rcases List.append_eq_append_iff.mp h with ⟨r, hr, _⟩ | ⟨r, hr, _⟩
  · exact Or.inl ⟨r, hr.symm⟩
  · exact Or.inr ⟨r, hr.symm⟩

/-- Every prefix-free codebook is uniquely decodable. -/
theorem IsPrefixFree.isUniquelyDecodable {S Γ : Type} {c : CodeBook S Γ}
    (hpf : IsPrefixFree c) : IsUniquelyDecodable c := by
  intro xs
  induction xs with
  | nil =>
    intro ys hy
    cases ys with
    | nil => rfl
    | cons b ys =>
      have hne : c.encode b ≠ [] := hpf.1 b
      simp only [encodeWord_nil, encodeWord_cons, List.nil_eq, List.append_eq_nil_iff] at hy
      exact absurd hy.1 hne
  | cons a xs ih =>
    intro ys hy
    cases ys with
    | nil =>
      have hne : c.encode a ≠ [] := hpf.1 a
      simp only [encodeWord_cons, encodeWord_nil, List.append_eq_nil_iff] at hy
      exact absurd hy.1 hne
    | cons b ys =>
      simp only [encodeWord_cons] at hy
      have hab : a = b := by
        rcases prefix_or_prefix_of_append_eq hy with h1 | h2
        · exact hpf.2 a b h1
        · exact (hpf.2 b a h2).symm
      subst hab
      have htail : encodeWord c xs = encodeWord c ys := List.append_cancel_left hy
      rw [ih htail]

/-- A codebook is suffix-free iff its codeword-reversed dual is prefix-free. -/
theorem isSuffixFree_iff_rev_isPrefixFree {S Γ : Type} (c : CodeBook S Γ) :
    IsSuffixFree c ↔ IsPrefixFree (revCodeBook c) := by
  constructor
  · rintro ⟨hne, hsuf⟩
    refine ⟨fun a h => hne a (List.reverse_eq_nil_iff.mp h), fun a b hpre => ?_⟩
    apply hsuf a b
    rwa [← List.reverse_prefix]
  · rintro ⟨hne, hpre⟩
    refine ⟨fun a h => hne a (by simp [revCodeBook, h]), fun a b hsuf => ?_⟩
    apply hpre a b
    exact List.reverse_prefix.mpr hsuf

/-- Every suffix-free codebook is uniquely decodable. -/
theorem IsSuffixFree.isUniquelyDecodable {S Γ : Type} {c : CodeBook S Γ}
    (hsf : IsSuffixFree c) : IsUniquelyDecodable c := by
  have hrev : IsUniquelyDecodable (revCodeBook c) :=
    ((isSuffixFree_iff_rev_isPrefixFree c).mp hsf).isUniquelyDecodable
  intro xs ys hxy
  have hrev_eq : encodeWord (revCodeBook c) xs.reverse = encodeWord (revCodeBook c) ys.reverse := by
    rw [← encodeWord_reverse, ← encodeWord_reverse, hxy]
  exact List.reverse_injective (hrev hrev_eq)

/-- Concrete binary suffix-free code `{"0", "01"}` separating unique decodability from
prefix-freeness. -/
def suffixCode01 : CodeBook (Fin 2) Bool where
  encode
    | ⟨0, _⟩ => [false]
    | ⟨1, _⟩ => [false, true]

/-- `suffixCode01` (`{"0", "01"}`) is suffix-free. -/
theorem suffixCode01_isSuffixFree : IsSuffixFree suffixCode01 := by
  refine ⟨fun a => by fin_cases a <;> simp [suffixCode01], fun a b h => ?_⟩
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso; rcases h with ⟨l, hl⟩
    have hlast := congrArg List.getLast? hl
    simp [suffixCode01] at hlast
  · exfalso; rcases h with ⟨l, hl⟩
    have hlen := congrArg List.length hl
    simp [suffixCode01] at hlen
  · rfl

/-- Strict separation: `suffixCode01` (`{"0", "01"}`) is uniquely decodable yet NOT prefix-free. -/
theorem suffixCode01_ud_not_prefix :
    IsUniquelyDecodable suffixCode01 ∧ ¬ IsPrefixFree suffixCode01 := by
  refine ⟨suffixCode01_isSuffixFree.isUniquelyDecodable, fun hpf => ?_⟩
  have hpre : suffixCode01.encode 0 <+: suffixCode01.encode 1 := ⟨[true], rfl⟩
  have h01 : (0 : Fin 2) = 1 := hpf.2 0 1 hpre
  exact absurd h01 (by decide)

/-! ## Section 2: Kraft Sum and Integer-Scaled Equivalence -/

/-- The rational Kraft sum `∑ a, (1 / D : ℚ) ^ (ℓ a)` for a length assignment `ℓ : S → ℕ`. -/
def kraftSumLen {S : Type} [Fintype S] (D : ℕ) (ℓ : S → ℕ) : ℚ :=
  ∑ a : S, (1 / (D : ℚ)) ^ (ℓ a)

/-- The rational Kraft sum `∑ a, (1 / |Γ| : ℚ) ^ (c.encode a).length` of a codebook `c`. -/
def kraftSum {S Γ : Type} [Fintype S] [Fintype Γ] (c : CodeBook S Γ) : ℚ :=
  kraftSumLen (Fintype.card Γ) (fun a => (c.encode a).length)

/-- Multiplying the rational Kraft sum by `D ^ L` produces the exact natural-number sum
`∑ a, D ^ (L - ℓ a)` whenever `L` upper-bounds all lengths `ℓ a`. -/
theorem kraftSumLen_mul_pow {S : Type} [Fintype S] {D L : ℕ} (hD : 0 < D) (ℓ : S → ℕ)
    (hL : ∀ a : S, ℓ a ≤ L) :
    kraftSumLen D ℓ * (D : ℚ) ^ L = ((∑ a : S, D ^ (L - ℓ a) : ℕ) : ℚ) := by
  unfold kraftSumLen
  rw [Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  have hsplit : L = ℓ a + (L - ℓ a) := (Nat.add_sub_cancel' (hL a)).symm
  conv_lhs => rw [hsplit, pow_add]
  rw [one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hDq), one_mul, Nat.cast_pow]

/-- Exact integer-scaled form of Kraft's inequality: for `0 < D` and `∀ a, ℓ a ≤ L`,
`∑ a, (1 / D : ℚ) ^ (ℓ a) ≤ 1 ↔ ∑ a, D ^ (L - ℓ a) ≤ D ^ L`. -/
theorem kraft_sum_le_one_iff_nat_scaled {S : Type} [Fintype S] {D L : ℕ} (hD : 0 < D)
    (ℓ : S → ℕ) (hL : ∀ a : S, ℓ a ≤ L) :
    kraftSumLen D ℓ ≤ 1 ↔ ∑ a : S, D ^ (L - ℓ a) ≤ D ^ L := by
  have hDL_pos : (0 : ℚ) < (D : ℚ) ^ L := by positivity
  constructor
  · intro h
    have hmul : kraftSumLen D ℓ * (D : ℚ) ^ L ≤ 1 * (D : ℚ) ^ L :=
      mul_le_mul_of_nonneg_right h hDL_pos.le
    rw [kraftSumLen_mul_pow hD ℓ hL, one_mul, ← Nat.cast_pow] at hmul
    exact Nat.cast_le.mp hmul
  · intro h
    have hmul : kraftSumLen D ℓ * (D : ℚ) ^ L ≤ 1 * (D : ℚ) ^ L := by
      rw [kraftSumLen_mul_pow hD ℓ hL, one_mul, ← Nat.cast_pow]
      exact Nat.cast_le.mpr h
    exact le_of_mul_le_mul_right hmul hDL_pos

/-! ## Section 3: Forward Kraft's Inequality for Prefix-Free Codes -/

/-- The finset of length-`L` channel strings (`Fin L → Γ`) whose list representation starts with
prefix `u`. -/
private def extSet {Γ : Type} [Fintype Γ] [DecidableEq Γ] (L : ℕ) (u : List Γ) :
    Finset (Fin L → Γ) :=
  Finset.univ.filter fun w => u <+: List.ofFn w

/-- Counting extensions: if `u.length ≤ L`, then `u` has exactly `|Γ| ^ (L - u.length)`
extensions to length-`L` strings `Fin L → Γ`. -/
private theorem card_extSet {Γ : Type} [Fintype Γ] [DecidableEq Γ] (L : ℕ) (u : List Γ)
    (hu : u.length ≤ L) :
    (extSet L u).card = (Fintype.card Γ) ^ (L - u.length) := by
  let f : (Fin (L - u.length) → Γ) → (Fin L → Γ) := fun tail i =>
    if h : i.1 < u.length then u[i.1]'h
    else tail ⟨i.1 - u.length, by omega⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ hEq
    funext j
    have hi : u.length + j.1 < L := by omega
    have hnot : ¬ (u.length + j.1 < u.length) := by omega
    have h1 := congrFun hEq ⟨u.length + j.1, hi⟩
    simp only [f, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at h1
    exact h1
  have hEqSet : extSet L u = Finset.univ.image f := by
    ext w
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨rest, hrest⟩
      refine ⟨fun j => w ⟨u.length + j.1, by omega⟩, ?_⟩
      funext i
      by_cases hi : i.1 < u.length
      · simp only [f, hi, ↓reduceDIte]
        have hlen : i.1 < (List.ofFn w).length := by simp [i.2]
        have hidx : (u ++ rest)[i.1]'(by rw [hrest]; exact hlen) = (List.ofFn w)[i.1]'hlen := by
          congr 1
        rw [List.getElem_append_left hi] at hidx
        simpa [List.getElem_ofFn] using hidx
      · simp only [f, hi, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp
        omega
    · rintro ⟨tail, rfl⟩
      refine ⟨List.ofFn tail, ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i h₁ h₂
        simp only [List.getElem_ofFn, f]
        by_cases hi : i < u.length
        · rw [List.getElem_append_left hi]
          simp [hi]
        · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
          simp [hi, List.getElem_ofFn]
  rw [hEqSet, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- Integer-scaled Kraft inequality for every `D`-ary prefix-free code:
`∑ a, |Γ| ^ (L - |c.encode a|) ≤ |Γ| ^ L` for any `L` bounding all codeword lengths. -/
theorem kraft_nat_ineq_prefix_free {S Γ : Type} [Fintype S] [Fintype Γ]
    (c : CodeBook S Γ) (hpf : IsPrefixFree c) (L : ℕ)
    (hL : ∀ a : S, (c.encode a).length ≤ L) :
    ∑ a : S, (Fintype.card Γ) ^ (L - (c.encode a).length) ≤ (Fintype.card Γ) ^ L := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset S) (fun a => extSet L (c.encode a)) := by
    intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hwa hwb
    simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at hwa hwb
    rcases hwa with ⟨ra, hra⟩
    rcases hwb with ⟨rb, hrb⟩
    have heq : c.encode a ++ ra = c.encode b ++ rb := hra.trans hrb.symm
    rcases prefix_or_prefix_of_append_eq heq with h1 | h2
    · exact hab (hpf.2 a b h1)
    · exact hab (hpf.2 b a h2).symm
  calc
    ∑ a : S, (Fintype.card Γ) ^ (L - (c.encode a).length)
      = ∑ a : S, (extSet L (c.encode a)).card := by
          refine Finset.sum_congr rfl fun a _ => (card_extSet L (c.encode a) (hL a)).symm
    _ = (Finset.univ.biUnion fun a : S => extSet L (c.encode a)).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin L → Γ)).card := Finset.card_le_univ _
    _ = (Fintype.card Γ) ^ L := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- **Kraft's Inequality for Prefix-Free Codes (`kraft_ineq_prefix_free`):**
Every `D`-ary prefix-free code over a nonempty channel alphabet `Γ` satisfies
`∑ a, (1 / |Γ| : ℚ) ^ (c.encode a).length ≤ 1`. -/
theorem kraft_ineq_prefix_free {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (c : CodeBook S Γ) (hpf : IsPrefixFree c) :
    kraftSum c ≤ 1 := by
  let L : ℕ := Finset.univ.sup fun a : S => (c.encode a).length
  have hL : ∀ a : S, (c.encode a).length ≤ L := fun a =>
    Finset.le_sup (f := fun a : S => (c.encode a).length) (Finset.mem_univ a)
  exact (kraft_sum_le_one_iff_nat_scaled hΓ _ hL).mpr (kraft_nat_ineq_prefix_free c hpf L hL)

/-! ## Section 4: Constructive Converse of Kraft's Inequality -/

/-- Big-endian (MSB-first) base-`D` representation of `n` in exact length `len` over `Fin D`. -/
private def baseDWord (D : ℕ) (hD : 0 < D) : ℕ → ℕ → List (Fin D)
  | 0, _ => []
  | len + 1, n => baseDWord D hD len (n / D) ++ [⟨n % D, Nat.mod_lt n hD⟩]

/-- `baseDWord D hD len n` has exact length `len`. -/
private theorem baseDWord_length (D : ℕ) (hD : 0 < D) (len n : ℕ) :
    (baseDWord D hD len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [baseDWord, ih]

/-- Base-`D` value of a big-endian word over `Fin D`. -/
private def baseDVal (D : ℕ) : List (Fin D) → ℕ
  | [] => 0
  | d :: ds => d.1 * D ^ ds.length + baseDVal D ds

/-- Appending two big-endian base-`D` words scales the left value by `D ^ right.length`. -/
private theorem baseDVal_append (D : ℕ) (u v : List (Fin D)) :
    baseDVal D (u ++ v) = baseDVal D u * D ^ v.length + baseDVal D v := by
  induction u with
  | nil => simp [baseDVal]
  | cons d ds ih =>
    simp only [List.cons_append, baseDVal, List.length_append, pow_add, ih]
    ring

/-- The base-`D` value of any word `v` is strictly less than `D ^ v.length` (for `0 < D`). -/
private theorem baseDVal_lt (D : ℕ) (_hD : 0 < D) (v : List (Fin D)) :
    baseDVal D v < D ^ v.length := by
  induction v with
  | nil => simp [baseDVal]
  | cons d ds ih =>
    simp only [baseDVal, List.length_cons, pow_succ]
    have hd : d.1 + 1 ≤ D := d.2
    calc
      d.1 * D ^ ds.length + baseDVal D ds
        < d.1 * D ^ ds.length + D ^ ds.length := Nat.add_lt_add_left ih _
      _ = (d.1 + 1) * D ^ ds.length := by ring
      _ ≤ D * D ^ ds.length := Nat.mul_le_mul_right _ hd
      _ = D ^ ds.length * D := mul_comm _ _

/-- `baseDVal` recovers `n` from `baseDWord D hD len n` whenever `n < D ^ len`. -/
private theorem baseDVal_baseDWord (D : ℕ) (hD : 0 < D) (len n : ℕ) (hn : n < D ^ len) :
    baseDVal D (baseDWord D hD len n) = n := by
  induction len generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n = 0 := by omega
    subst this; rfl
  | succ len ih =>
    have hdiv : n / D < D ^ len := by
      rw [Nat.div_lt_iff_lt_mul hD]
      simpa [pow_succ] using hn
    rw [baseDWord, baseDVal_append, ih (n / D) hdiv]
    simp only [baseDVal, List.length_singleton, List.length_nil, pow_zero, mul_one, add_zero,
      pow_one]
    have h := Nat.div_add_mod n D
    linarith

/-- If `baseDWord D hD len₁ n₁` is a prefix of `baseDWord D hD len₂ n₂` with `n₁ < D ^ len₁`,
`n₂ < D ^ len₂`, and `len₁, len₂ ≤ L`, then `n₂ * D ^ (L - len₂)` lies in the half-open interval
`[n₁ * D ^ (L - len₁), (n₁ + 1) * D ^ (L - len₁))`. -/
private theorem prefix_implies_interval {D L len₁ len₂ n₁ n₂ : ℕ} (hD : 0 < D)
    (h1 : n₁ < D ^ len₁) (h2 : n₂ < D ^ len₂) (hL2 : len₂ ≤ L)
    (hpre : baseDWord D hD len₁ n₁ <+: baseDWord D hD len₂ n₂) :
    n₁ * D ^ (L - len₁) ≤ n₂ * D ^ (L - len₂) ∧
    n₂ * D ^ (L - len₂) < (n₁ + 1) * D ^ (L - len₁) := by
  rcases hpre with ⟨r, hr⟩
  have hlen : len₁ + r.length = len₂ := by
    have := congrArg List.length hr
    simpa [baseDWord_length] using this
  have hval : n₂ = n₁ * D ^ r.length + baseDVal D r := by
    have := congrArg (baseDVal D) hr
    rw [baseDVal_append, baseDVal_baseDWord D hD len₁ n₁ h1,
      baseDVal_baseDWord D hD len₂ n₂ h2] at this
    exact this.symm
  have hsplit : L - len₁ = r.length + (L - len₂) := by omega
  have hrlt : baseDVal D r < D ^ r.length := baseDVal_lt D hD r
  have hDpos : 0 < D ^ (L - len₂) := Nat.pow_pos hD
  rw [hval, hsplit, pow_add]
  constructor
  · calc
      n₁ * (D ^ r.length * D ^ (L - len₂))
        = (n₁ * D ^ r.length) * D ^ (L - len₂) := by ring
      _ ≤ (n₁ * D ^ r.length + baseDVal D r) * D ^ (L - len₂) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      (n₁ * D ^ r.length + baseDVal D r) * D ^ (L - len₂)
        < (n₁ * D ^ r.length + D ^ r.length) * D ^ (L - len₂) :=
          Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hrlt _) hDpos
      _ = (n₁ + 1) * (D ^ r.length * D ^ (L - len₂)) := by ring

/-- Divisibility of a finite sum of natural numbers by a common divisor. -/
private theorem dvd_finset_sum_nat {α : Type} [DecidableEq α] {d : ℕ} {s : Finset α} {f : α → ℕ}
    (h : ∀ x ∈ s, d ∣ f x) : d ∣ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Nat.dvd_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- **Constructive Kraft Converse on Sorted Lengths (`kraft_prefix_code_exists_fin`):**
Given a non-decreasing length sequence `ℓ : Fin m → ℕ` with `∀ i, 1 ≤ ℓ i` and
`∑ i, D ^ (L - ℓ i) ≤ D ^ L`, explicitly constructs a `D`-ary prefix-free codebook over `Fin m`
with exact codeword lengths `ℓ`. -/
private theorem kraft_prefix_code_exists_fin {m D L : ℕ} (hD : 0 < D) (ℓ : Fin m → ℕ)
    (hmono : Monotone ℓ) (hpos : ∀ i, 1 ≤ ℓ i) (hL : ∀ i, ℓ i ≤ L)
    (hkraft : ∑ i : Fin m, D ^ (L - ℓ i) ≤ D ^ L) :
    ∃ c : CodeBook (Fin m) (Fin D), IsPrefixFree c ∧ ∀ i, (c.encode i).length = ℓ i := by
  let pos : Fin m → ℕ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), D ^ (L - ℓ j)
  let step : Fin m → ℕ := fun i => D ^ (L - ℓ i)
  have hstep_pos : ∀ i, 0 < step i := fun i => Nat.pow_pos hD
  have hdvd : ∀ i, step i ∣ pos i := by
    intro i
    apply dvd_finset_sum_nat
    intro j hj
    have hji : j < i := (Finset.mem_filter.mp hj).2
    have hle : ℓ j ≤ ℓ i := hmono hji.le
    exact Nat.pow_dvd_pow D (by omega)
  have hpos_add_le : ∀ i, pos i + step i ≤ D ^ L := by
    intro i
    have hdisj : i ∉ Finset.univ.filter (fun j : Fin m => j < i) := by simp
    have hsub : insert i (Finset.univ.filter (fun j : Fin m => j < i)) ⊆ Finset.univ :=
      Finset.subset_univ _
    calc
      pos i + step i = step i + pos i := Nat.add_comm _ _
      _ = ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin m => j < i)), step j :=
          (Finset.sum_insert hdisj).symm
      _ ≤ ∑ j : Fin m, step j := Finset.sum_le_sum_of_subset hsub
      _ ≤ D ^ L := hkraft
  have hinterval_sep : ∀ {i k : Fin m}, i < k → pos i + step i ≤ pos k := by
    intro i k hik
    have hdisj : i ∉ Finset.univ.filter (fun j : Fin m => j < i) := by simp
    have hsub : insert i (Finset.univ.filter (fun j : Fin m => j < i)) ⊆
        Finset.univ.filter (fun j : Fin m => j < k) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with rfl | hji
      · exact hik
      · exact lt_trans hji hik
    calc
      pos i + step i = step i + pos i := Nat.add_comm _ _
      _ = ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin m => j < i)), step j :=
          (Finset.sum_insert hdisj).symm
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < k), step j :=
          Finset.sum_le_sum_of_subset hsub
  let idx : Fin m → ℕ := fun i => pos i / step i
  have hidx_mul : ∀ i, idx i * step i = pos i := fun i => Nat.div_mul_cancel (hdvd i)
  have hidx_lt : ∀ i, idx i < D ^ (ℓ i) := by
    intro i
    have h1 : idx i * step i < D ^ (ℓ i) * step i := by
      have hsplit : D ^ (ℓ i) * step i = D ^ L := by
        dsimp only [step]
        rw [← pow_add, Nat.add_sub_cancel' (hL i)]
      rw [hidx_mul, hsplit]
      have := hpos_add_le i
      have := hstep_pos i
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  let c : CodeBook (Fin m) (Fin D) := ⟨fun i => baseDWord D hD (ℓ i) (idx i)⟩
  refine ⟨c, ⟨?_, ?_⟩, fun i => baseDWord_length D hD (ℓ i) (idx i)⟩
  · intro i heq
    have hlen := congrArg List.length heq
    rw [baseDWord_length] at hlen
    have := hpos i
    simp only [List.length_nil] at hlen
    omega
  · intro i k hpre
    have ⟨hlo, hhi⟩ := prefix_implies_interval hD (hidx_lt i) (hidx_lt k) (hL k) hpre
    change idx i * step i ≤ idx k * step k at hlo
    change idx k * step k < (idx i + 1) * step i at hhi
    rw [hidx_mul i, hidx_mul k] at hlo
    rw [hidx_mul k] at hhi
    have hhi' : pos k < pos i + step i := by
      have : (idx i + 1) * step i = pos i + step i := by
        rw [Nat.add_mul, one_mul, hidx_mul i]
      rwa [this] at hhi
    rcases lt_trichotomy i k with hik | rfl | hki
    · exact absurd (hinterval_sep hik) (not_le_of_gt hhi')
    · rfl
    · have := hinterval_sep hki
      have := hstep_pos k
      omega

/-- **Constructive Converse of Kraft's Inequality (`kraft_prefix_code_exists`):**
Given any finite source alphabet `S`, nonempty channel alphabet `Γ`, and positive target lengths
`ℓ : S → ℕ` satisfying `∑ a, (1 / |Γ| : ℚ) ^ (ℓ a) ≤ 1`, there exists a `D`-ary prefix-free
codebook `c : CodeBook S Γ` with exact codeword lengths `(c.encode a).length = ℓ a`. -/
theorem kraft_prefix_code_exists {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (ℓ : S → ℕ) (hpos : ∀ a, 1 ≤ ℓ a)
    (hkraft : kraftSumLen (Fintype.card Γ) ℓ ≤ 1) :
    ∃ c : CodeBook S Γ, IsPrefixFree c ∧ ∀ a : S, (c.encode a).length = ℓ a := by
  classical
  let D := Fintype.card Γ
  let m := Fintype.card S
  let L := Finset.univ.sup ℓ
  have hL : ∀ a : S, ℓ a ≤ L := fun a => Finset.le_sup (Finset.mem_univ a)
  have hnat : ∑ a : S, D ^ (L - ℓ a) ≤ D ^ L :=
    (kraft_sum_le_one_iff_nat_scaled hΓ ℓ hL).mp hkraft
  -- Order `S` by non-decreasing `ℓ` via `Tuple.sort` on an enumeration `eS : Fin m ≃ S`.
  let eS : Fin m ≃ S := (Fintype.equivFin S).symm
  let perm := Tuple.sort (ℓ ∘ eS)
  let eOrd : Fin m ≃ S := perm.trans eS
  let ℓ' : Fin m → ℕ := ℓ ∘ eOrd
  have hmono : Monotone ℓ' := Tuple.monotone_sort (ℓ ∘ eS)
  have hpos' : ∀ i : Fin m, 1 ≤ ℓ' i := fun i => hpos (eOrd i)
  have hL' : ∀ i : Fin m, ℓ' i ≤ L := fun i => hL (eOrd i)
  have hnat' : ∑ i : Fin m, D ^ (L - ℓ' i) ≤ D ^ L := by
    have hsum : (∑ i : Fin m, D ^ (L - ℓ' i)) = ∑ a : S, D ^ (L - ℓ a) :=
      Fintype.sum_equiv eOrd _ _ (fun _ => rfl)
    rw [hsum]
    exact hnat
  obtain ⟨cFin, hpfFin, hlenFin⟩ := kraft_prefix_code_exists_fin hΓ ℓ' hmono hpos' hL' hnat'
  let eΓ : Fin D ≃ Γ := (Fintype.equivFin Γ).symm
  let c : CodeBook S Γ := ⟨fun a => (cFin.encode (eOrd.symm a)).map eΓ⟩
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · intro a heq
    have : cFin.encode (eOrd.symm a) = [] := List.map_eq_nil_iff.mp heq
    exact hpfFin.1 (eOrd.symm a) this
  · intro a b hpre
    have hpreFin : cFin.encode (eOrd.symm a) <+: cFin.encode (eOrd.symm b) := by
      rcases hpre with ⟨r, hr⟩
      refine ⟨r.map eΓ.symm, ?_⟩
      apply List.map_injective_iff.mpr eΓ.injective
      simpa [c, List.map_append, List.map_map] using hr
    have heq := hpfFin.2 (eOrd.symm a) (eOrd.symm b) hpreFin
    exact eOrd.symm.injective heq
  · intro a
    simp only [c, List.length_map, hlenFin, ℓ', Function.comp_apply, Equiv.apply_symm_apply]

/-- **Kraft's Characterization Theorem (`kraft_iff_prefix_code_exists`):**
For any finite source alphabet `S`, nonempty channel alphabet `Γ`, and positive length assignment
`ℓ : S → ℕ`, there exists a prefix-free codebook realizing lengths `ℓ` iff the rational Kraft sum
satisfies `∑ a, (1 / |Γ| : ℚ) ^ (ℓ a) ≤ 1`. -/
theorem kraft_iff_prefix_code_exists {S Γ : Type} [Fintype S] [Fintype Γ]
    (hΓ : 0 < Fintype.card Γ) (ℓ : S → ℕ) (hpos : ∀ a, 1 ≤ ℓ a) :
    (∃ c : CodeBook S Γ, IsPrefixFree c ∧ ∀ a : S, (c.encode a).length = ℓ a) ↔
    kraftSumLen (Fintype.card Γ) ℓ ≤ 1 := by
  constructor
  · rintro ⟨c, hpf, hlen⟩
    have hsum : kraftSumLen (Fintype.card Γ) ℓ = kraftSum c := by
      unfold kraftSum kraftSumLen
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [hlen a]
    rw [hsum]
    exact kraft_ineq_prefix_free hΓ c hpf
  · exact kraft_prefix_code_exists hΓ ℓ hpos

end McM56UniqueDecodabilityCore
end PNP
