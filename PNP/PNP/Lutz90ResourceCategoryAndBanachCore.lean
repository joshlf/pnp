/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BinaryMachine
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Lutz (1990) Resource-Bounded Baire Category Theory & Banach–Mazur Games

This module formalizes the resource-bounded Baire category foundation of Jack H. Lutz (1990),
*"Category and Measure in Complexity Classes"*, *SIAM Journal on Computing* **19**(6):1100–1131
(`doi:10.1137/0219076`).

## Contents

1. **Cantor Space & Standard Length-Lexicographical Indexing (Section 1):**
   - Binary words `Word := List Bool`, finite characteristic prefixes `Prefix := List Bool`, and
     Cantor sequences `CantorSeq := Nat → Bool`.
   - Bijective length-ordered indexing `wordToNat`/`natToWord` mapping words of length `n` onto
     the exact contiguous interval `[2^n - 1, 2^(n+1) - 2]`, inducing the canonical language–sequence
     correspondence `charSeq`/`langOfSeq`, prefix extraction `charPrefix`, cylinders `Cylinder w`,
     and strict prefix extension `StrictPrefixExtends w v` (`w ⊊ v`).
   - Effective self-delimiting binary encoding `encodePlay`/`decodePlay` of finite Banach–Mazur
     histories `List Prefix` into `Nat`, with linear bit-size control `(playLastCode i).length ≤ i.size`
     and `π.length ≤ (encodePlay π).size`.
2. **Concrete First-Order Step-and-Space-Counted Computation Model (Section 2):**
   - First-order syntactic expression language `ResExpr` over typed values `Val` (`nat`, `bool`,
     `bits`, `rat`, `pair`) with operational evaluator `evalExpr` returning `(value, timeCost, peakSpace)`,
     including bounded loops (`loop`, `whileLenLe`) where time sums across iterations while peak
     bit-space takes the maximum across iterations, and concrete Turing simulation `tmEval` invoking
     `PNP.BinaryMachine.evalCode`.
   - Explicit clocked resource bounds `ResourceBound` (`p`, `p2`, `pspace`) and complexity classes
     `InE`, `InEXP`, `InESPACE`, `InPSPACESeq`, and `InPSPACEBin`.
3. **Resource-Bounded Baire Category Theory (Section 3):**
   - `Constructor`, `Avoids`, `IsNowhereDense Δ X`, `IsMeager Δ X`, and `IsComeager Δ X`, together
     with downward closure, monotonicity across resource bounds (`p ⊆ p2`, `p ⊆ pspace`), and
     closure of `IsMeager Δ` under finite unions.
4. **Flagship Theorem 1 — Resource-Bounded Baire Category Theorem (Section 4):**
   - Iterative prefix diagonalization `iterConstr` (`w_{k+1} = h_k(w_k)`, halting as soon as
     `|w_k| > m`) compiled into an explicit `ResExpr` program `iterConstrProg`, proving
     `lutz90_baire_category_nonempty` and its immediate corollaries `lutz90_e_not_p_meager`,
     `lutz90_exp_not_p2_meager`, `lutz90_exp_not_p_meager`, `lutz90_espace_not_pspace_meager`,
     and `lutz90_pspace_seq_not_pspace_meager`.
5. **Exact Resource-Bounded Banach–Mazur Game Equivalence (Section 5):**
   - Full history-dependent Banach–Mazur games `G[X]` (`PlayerIIWins`, `HasWinningBMStrategy Δ X`)
     and the exact equivalence `lutz90_banach_mazur_iff_meager` for all `Δ ∈ {p, p2, pspace}`.

## Scope Boundary

- In Lutz's binary-string Cantor space where prefix length `|w| = m` corresponds to input string
  length `n = ⌊log₂(m + 1)⌋`, polynomial-time constructors (`p`) yield `E = DTIME(2^{O(n)})`,
  quasipolynomial-time constructors (`p2`) yield `EXP = DTIME(2^{n^{O(1)}})`, and polynomial-space
  constructors (`pspace`) yield `ESPACE = DSPACE(2^{O(n)})` (equivalently `InPSPACESeq`, polynomial
  space in the sequence index `m`, i.e., `PSPACE` on tally/unary encodings `1^m`). Binary-input
  `PSPACE = DSPACE(poly(n))` is strictly smaller than `ESPACE` and is kept distinct from `ESPACE`.
-/

set_option autoImplicit false

namespace PNP.Lutz90ResourceCategoryAndBanachCore

section ArithHelpers

private theorem max_add_le (a d b : Nat) : max (a + d) b ≤ max a b + d :=
  max_le (Nat.add_le_add_right (le_max_left a b) d)
    (Nat.le_trans (le_max_right a b) (Nat.le_add_right _ d))

private theorem max_add_max_le {ra rb a b d : Nat} (hr : ra ≤ rb + d) :
    max ra (max (a + d) b) + 1 ≤ max rb (max a b) + 1 + d := by
  have h1 : max ra (max (a + d) b) ≤ max rb (max a b) + d :=
    max_le (Nat.le_trans hr (Nat.add_le_add_right (le_max_left _ _) d))
      (Nat.le_trans (max_add_le a d b) (Nat.add_le_add_right (le_max_right _ _) d))
  rw [Nat.add_right_comm]; exact Nat.succ_le_succ h1

private theorem mul_two_add_div_mod (n r : Nat) (hr : r < 2) :
    (2 * n + r) % 2 = r ∧ (2 * n + r) / 2 = n :=
  ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr],
   by rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt hr, Nat.add_zero]⟩

private theorem poly_add_lin_le {c d m a b : Nat} :
    c * (m + 1) ^ d + (a * (m + 1) + b) ≤ (c + a + b) * (m + 1) ^ (d + 1) := by
  have hm := Nat.succ_pos m
  have hp1 := Nat.pow_le_pow_right hm (Nat.le_succ d)
  have hp2 : m + 1 ≤ (m + 1) ^ (d + 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hm (Nat.succ_pos d)
  have hsum : c * (m + 1) ^ d + (a * (m + 1) + b) ≤
      c * (m + 1) ^ (d + 1) + (a * (m + 1) ^ (d + 1) + b * (m + 1) ^ (d + 1)) :=
    Nat.add_le_add (Nat.mul_le_mul_left c hp1)
      (Nat.add_le_add (Nat.mul_le_mul_left a hp2)
        (Nat.le_mul_of_pos_right b (Nat.one_le_pow _ _ hm)))
  conv_rhs at hsum => rw [← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
  exact hsum

private theorem le_two_pow_sum_mul (c a b l : Nat) (hl : 1 ≤ l) :
    2 ^ (c * l) + 2 ^ ((a + b + 1) * l) ≤ 2 ^ ((c + a + b + 3) * l) := by
  have hexp : (c + a + b + 2) * l + 1 ≤ (c + a + b + 3) * l := by
    conv_rhs => rw [show c + a + b + 3 = c + a + b + 2 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hl _
  calc 2 ^ (c * l) + 2 ^ ((a + b + 1) * l)
      ≤ 2 ^ ((c + a + b + 2) * l) + 2 ^ ((c + a + b + 2) * l) := Nat.add_le_add
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right l (by omega)))
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right l (by omega)))
    _ = 2 * 2 ^ ((c + a + b + 2) * l) := (Nat.two_mul _).symm
    _ ≤ 2 ^ ((c + a + b + 3) * l) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right Nat.zero_lt_two hexp

private theorem lin_le_mul_succ (a b m : Nat) : a * (m + 1) + b ≤ (a + b) * (m + 1) := by
  rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right b (Nat.succ_pos m)) _

private theorem exp_mul_add_le_prod (c k x : Nat) : c + k * x ≤ (c + k) * (x + 1) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_comm c (k * x)]
  exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem pspace_to_espace_arith {sp ck x P : Nat}
    (hsp : sp ≤ ck * P + 2 * x + 8) (hx : x ≤ P) (hP : 1 ≤ P) : sp ≤ (ck + 10) * P := by
  have hsum : ck * P + 2 * x + 8 ≤ ck * P + 2 * P + 8 * P :=
    Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hx) _)
      (Nat.le_mul_of_pos_right 8 hP)
  rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_assoc] at hsum; exact Nat.le_trans hsp hsum

private theorem decodePrefixStep_bounds_step {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) :
    a + 1 ≤ c + 2 ∧ b ≤ c + 2 ∧ b < c + 2 :=
  ⟨Nat.le_trans (Nat.succ_le_succ h1) (Nat.le_succ _),
   Nat.le_trans h2 (Nat.le_add_right _ 2),
   Nat.lt_of_le_of_lt h2 (Nat.lt_add_of_pos_right Nat.zero_lt_two)⟩

end ArithHelpers

/-! ## Section 1: Cantor Space, Standard Indexing & Self-Delimiting Play Encoding -/

/-- A finite binary input string over `{false, true}`. -/
abbrev Word := List Bool

/-- A finite binary prefix of a characteristic sequence in `{0, 1}^*`. -/
abbrev Prefix := List Bool

/-- An infinite characteristic sequence in Cantor space `{0, 1}^ω`. -/
abbrev CantorSeq := Nat → Bool

/-- Bijective length-respecting enumeration `Word → Nat`:
`[] ↦ 0`, `false :: w ↦ 2 * wordToNat w + 1`, `true :: w ↦ 2 * wordToNat w + 2`. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Inverse of `wordToNat`, decoding every `n : Nat` to its unique binary word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)
termination_by n => n

/-- `natToWord` is a left inverse to `wordToNat`. -/
@[simp] theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: w => by
    simp [wordToNat, natToWord, Nat.mul_mod_right, Nat.mul_div_right _ Nat.zero_lt_two, natToWord_wordToNat w]
  | true :: w => by
    have h := mul_two_add_div_mod (wordToNat w) 1 Nat.one_lt_two
    simp [wordToNat, natToWord, h.1, h.2, natToWord_wordToNat w]

/-- `wordToNat` is a left inverse to `natToWord`. -/
@[simp] theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp only [natToWord, wordToNat]
    | succ k =>
      have hrec := ih (k / 2) (Nat.lt_succ_of_le (Nat.div_le_self k 2))
      have hd := Nat.div_add_mod k 2
      simp only [natToWord]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [hk, Nat.add_zero] at hd; rw [hk, show (0 == 1) = false by decide, wordToNat, hrec, hd]
      · rw [hk] at hd ⊢; rw [show (1 == 1) = true by decide, wordToNat, hrec]; exact congrArg (· + 1) hd

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun _ _ h => by
  simpa using congrArg natToWord h

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := fun _ _ h => by
  simpa using congrArg wordToNat h

/-- Every word `w` of length `n` maps into the exact slice interval `[2^n - 1, 2^(n+1) - 2]`. -/
theorem wordToNat_bounds : ∀ w : Word,
    2 ^ w.length - 1 ≤ wordToNat w ∧ wordToNat w + 1 < 2 ^ (w.length + 1)
  | [] => ⟨Nat.zero_le _, Nat.one_lt_two⟩
  | b :: w => by
    obtain ⟨hlo, hhi⟩ := wordToNat_bounds w
    have hpow : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    cases b <;> simp only [wordToNat, List.length_cons, Nat.pow_succ] <;> omega

/-- Exact length formula: `(natToWord m).length = Nat.log 2 (m + 1)`. -/
theorem natToWord_length (m : Nat) : (natToWord m).length = Nat.log 2 (m + 1) := by
  obtain ⟨hlo, hhi⟩ := wordToNat_bounds (natToWord m)
  rw [wordToNat_natToWord] at hlo hhi
  have hp : 1 ≤ 2 ^ (natToWord m).length := Nat.one_le_two_pow
  have h1 : 2 ^ (natToWord m).length ≤ m + 1 := by omega
  exact (Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, Nat.succ_ne_zero m⟩)).mpr ⟨h1, hhi⟩ |>.symm

/-- For every `m`, `natToWord m` has length at most `m`. -/
theorem natToWord_length_le (m : Nat) : (natToWord m).length ≤ m := by
  rw [natToWord_length]; exact Nat.lt_succ_iff.mp (Nat.log_lt_self 2 (Nat.succ_ne_zero m))

/-- Starting index of length-`n` words in `CantorSeq`: `2^n - 1`. -/
def sliceStart (n : Nat) : Nat := 2 ^ n - 1

/-- Every index `m` in `[sliceStart n, sliceStart (n + 1))` decodes to a word of length `n`. -/
theorem natToWord_length_of_slice {n m : Nat} (hlo : sliceStart n ≤ m)
    (hhi : m < sliceStart (n + 1)) : (natToWord m).length = n := by
  rw [natToWord_length]; unfold sliceStart at hlo hhi
  have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  exact (Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, Nat.succ_ne_zero m⟩)).mpr ⟨by omega, by omega⟩

/-- Characteristic sequence in `{0, 1}^ω` associated with a binary language `L : Word → Bool`. -/
def charSeq (L : Word → Bool) : CantorSeq := fun m => L (natToWord m)

/-- Binary language `Word → Bool` associated with a Cantor sequence `A : CantorSeq`. -/
def langOfSeq (A : CantorSeq) : Word → Bool := fun x => A (wordToNat x)

/-- Round-trip identity `langOfSeq (charSeq L) = L`. -/
@[simp] theorem langOfSeq_charSeq (L : Word → Bool) : langOfSeq (charSeq L) = L := by
  funext x; simp [langOfSeq, charSeq]

/-- Round-trip identity `charSeq (langOfSeq A) = A`. -/
@[simp] theorem charSeq_langOfSeq (A : CantorSeq) : charSeq (langOfSeq A) = A := by
  funext m; simp [langOfSeq, charSeq]

/-- The finite prefix of length `m` of a Cantor sequence `A`. -/
def charPrefix (A : CantorSeq) (m : Nat) : Prefix :=
  List.ofFn (fun i : Fin m => A i.1)

/-- Length of `charPrefix A m` is `m`. -/
@[simp] theorem charPrefix_length (A : CantorSeq) (m : Nat) : (charPrefix A m).length = m := by
  simp [charPrefix]

/-- Element lookup into `charPrefix A m`. -/
@[simp] theorem charPrefix_getElem (A : CantorSeq) (m i : Nat) (hi : i < (charPrefix A m).length) :
    (charPrefix A m)[i] = A i := by simp [charPrefix]

/-- Extending `charPrefix A m` by one step appends `A m`. -/
theorem charPrefix_succ (A : CantorSeq) (m : Nat) :
    charPrefix A (m + 1) = charPrefix A m ++ [A m] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp only [charPrefix_length] at hi1
    by_cases him : i < m
    · rw [List.getElem_append_left (by simpa using him)]; simp
    · have hieq : i = m := Nat.le_antisymm (Nat.lt_succ_iff.mp hi1) (Nat.le_of_not_lt him)
      subst hieq; rw [List.getElem_append_right (by simp)]; simp

/-- `A` extends finite prefix `w` iff `A i = w[i]` for every `i < w.length`. -/
def Extends (w : Prefix) (A : CantorSeq) : Prop :=
  ∀ i : Nat, (hi : i < w.length) → A i = w[i]

/-- Cylinder set `C_w = { A ∈ {0, 1}^ω | Extends w A }`. -/
def Cylinder (w : Prefix) : Set CantorSeq := { A | Extends w A }

/-- `Extends w A` holds iff `charPrefix A w.length = w`. -/
theorem extends_iff_charPrefix (w : Prefix) (A : CantorSeq) :
    Extends w A ↔ charPrefix A w.length = w := by
  constructor
  · intro h; apply List.ext_getElem; simp
    intro i _ hi2; simp only [charPrefix_getElem]; exact h i hi2
  · intro h i hi
    have h1 : (charPrefix A w.length)[i]'(by simp [hi]) = w[i] := by simp [h]
    simpa using h1

/-- Every sequence `A` extends `charPrefix A m`. -/
theorem extends_charPrefix (A : CantorSeq) (m : Nat) : Extends (charPrefix A m) A :=
  (extends_iff_charPrefix _ _).mpr (by simp)

/-- Every sequence `A` extends the empty prefix `[]`. -/
theorem extends_nil (A : CantorSeq) : Extends [] A := fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Finite prefix extension preorder `w ⊆ v` (`w <+: v`). -/
def PrefixExtends (w v : Prefix) : Prop := w <+: v

/-- Strict finite prefix extension `w ⊊ v` (`w <+: v ∧ w.length < v.length`). -/
def StrictPrefixExtends (w v : Prefix) : Prop := w <+: v ∧ w.length < v.length

/-- Decidable Boolean check for `PrefixExtends u v`. -/
def isPrefixBool : Prefix → Prefix → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: us, b :: vs => (a == b) && isPrefixBool us vs

/-- `isPrefixBool u v = true` iff `PrefixExtends u v`. -/
theorem isPrefixBool_eq_true_iff : ∀ u v : Prefix, isPrefixBool u v = true ↔ PrefixExtends u v
  | [], v => by simp [isPrefixBool, PrefixExtends]
  | a :: us, [] => by simp [isPrefixBool, PrefixExtends]
  | a :: us, b :: vs => by
    simp only [isPrefixBool, Bool.and_eq_true, beq_iff_eq, isPrefixBool_eq_true_iff, PrefixExtends]
    constructor
    · rintro ⟨rfl, ⟨t, rfl⟩⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩; injection ht with h1 h2; exact ⟨h1, ⟨t, h2⟩⟩

/-- Reflexivity of `PrefixExtends`. -/
theorem prefixExtends_refl (w : Prefix) : PrefixExtends w w := ⟨[], List.append_nil w⟩

/-- Transitivity of `PrefixExtends`. -/
theorem prefixExtends_trans {u v w : Prefix} (h1 : PrefixExtends u v) (h2 : PrefixExtends v w) :
    PrefixExtends u w := h1.trans h2

/-- If `u ⊆ v` and `A` extends `v`, then `A` extends `u`. -/
theorem extends_of_prefixExtends {u v : Prefix} {A : CantorSeq}
    (huv : PrefixExtends u v) (hv : Extends v A) : Extends u A := by
  rcases huv with ⟨t, rfl⟩; intro i hi
  have hA := hv i (by rw [List.length_append]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
  rw [List.getElem_append_left hi] at hA; exact hA

private theorem prefixExtends_of_len_le {u v : Prefix} {A : CantorSeq}
    (hu : Extends u A) (hv : Extends v A) (hlen : u.length ≤ v.length) : PrefixExtends u v := by
  refine ⟨v.drop u.length, ?_⟩
  apply List.ext_getElem
  · rw [List.length_append, List.length_drop, Nat.add_sub_cancel' hlen]
  · intro i _ _
    by_cases hi : i < u.length
    · rw [List.getElem_append_left hi]; exact (hu i hi).symm.trans (hv i (Nat.lt_of_lt_of_le hi hlen))
    · have hge := Nat.le_of_not_lt hi
      rw [List.getElem_append_right hge, List.getElem_drop]; simp [Nat.add_sub_cancel' hge]

/-- Two prefixes both extended by the same sequence `A` must be comparable under `PrefixExtends`. -/
theorem prefixExtends_or_of_extends {u v : Prefix} {A : CantorSeq}
    (hu : Extends u A) (hv : Extends v A) : PrefixExtends u v ∨ PrefixExtends v u :=
  (Nat.le_total u.length v.length).elim
    (fun h => Or.inl (prefixExtends_of_len_le hu hv h))
    (fun h => Or.inr (prefixExtends_of_len_le hv hu h))

/-- Transitivity combining `PrefixExtends` and `StrictPrefixExtends`. -/
theorem strictPrefixExtends_of_le_of_lt {u v w : Prefix}
    (h1 : PrefixExtends u v) (h2 : StrictPrefixExtends v w) : StrictPrefixExtends u w :=
  ⟨h1.trans h2.1, Nat.lt_of_le_of_lt h1.length_le h2.2⟩

/-- Transitivity combining `StrictPrefixExtends` and `PrefixExtends`. -/
theorem strictPrefixExtends_of_lt_of_le {u v w : Prefix}
    (h1 : StrictPrefixExtends u v) (h2 : PrefixExtends v w) : StrictPrefixExtends u w :=
  ⟨h1.1.trans h2, Nat.lt_of_lt_of_le h1.2 h2.length_le⟩

/-- Appending a single bit strictly extends `w`. -/
theorem strictPrefixExtends_append_bit (w : Prefix) (b : Bool) :
    StrictPrefixExtends w (w ++ [b]) := ⟨⟨[b], rfl⟩, by simp⟩

/-- Self-delimiting bit encoding of a single prefix: `false ↦ [false, false]`,
`true ↦ [false, true]`, terminated by `[true, false]`. -/
def encodePrefixBits : Prefix → List Bool
  | [] => [true, false]
  | false :: ws => false :: false :: encodePrefixBits ws
  | true :: ws => false :: true :: encodePrefixBits ws

/-- Every encoded prefix has bit-length `2 * w.length + 2`. -/
theorem encodePrefixBits_length : ∀ w : Prefix, (encodePrefixBits w).length = 2 * w.length + 2
  | [] => rfl
  | false :: ws => by simp [encodePrefixBits, encodePrefixBits_length ws]; omega
  | true :: ws => by simp [encodePrefixBits, encodePrefixBits_length ws]; omega

/-- Self-delimiting encoding of a list of prefixes `List Prefix` into a flat bit list. -/
def encodePlayBits : List Prefix → List Bool
  | [] => []
  | w :: ws => encodePrefixBits w ++ encodePlayBits ws

/-- Encoded bit-length of a play is at least twice the number of moves. -/
theorem two_mul_length_le_encodePlayBits :
    ∀ π : List Prefix, 2 * π.length ≤ (encodePlayBits π).length
  | [] => Nat.le_refl 0
  | w :: ws => by
    have hw := encodePrefixBits_length w
    have hws := two_mul_length_le_encodePlayBits ws
    simp only [encodePlayBits, List.length_append, List.length_cons]; omega

/-- Decode one prefix and remaining bit stream from a self-delimiting bit list. -/
def decodePrefixStep : List Bool → Prefix × List Bool
  | false :: false :: rest =>
    let (w, rem) := decodePrefixStep rest
    (false :: w, rem)
  | false :: true :: rest =>
    let (w, rem) := decodePrefixStep rest
    (true :: w, rem)
  | true :: false :: rest => ([], rest)
  | _ => ([], [])

/-- `decodePrefixStep` recovers `w` and the exact suffix `rest` from `encodePrefixBits w ++ rest`. -/
theorem decodePrefixStep_encodePrefixBits (w rest : List Bool) :
    decodePrefixStep (encodePrefixBits w ++ rest) = (w, rest) := by
  induction w with
  | nil => rfl
  | cons b ws ih => cases b <;> simp [encodePrefixBits, decodePrefixStep, ih]

/-- Fuel-bounded decoder from a flat bit list to `List Prefix`. -/
def decodePlayBitsGo : Nat → List Bool → List Prefix
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs =>
    let (w, rem) := decodePrefixStep bs
    w :: decodePlayBitsGo fuel rem

/-- Total decoder from a flat bit list to `List Prefix`. -/
def decodePlayBits (bs : List Bool) : List Prefix := decodePlayBitsGo bs.length bs

/-- Each decoded prefix in `decodePrefixStep bs` has length at most `bs.length` and shrinks
the remaining stream strictly when `bs ≠ []`. -/
theorem decodePrefixStep_bounds : ∀ bs : List Bool,
    (decodePrefixStep bs).1.length ≤ bs.length ∧
    (decodePrefixStep bs).2.length ≤ bs.length ∧
    (bs ≠ [] → (decodePrefixStep bs).2.length < bs.length)
  | [] => ⟨Nat.le_refl 0, Nat.le_refl 0, fun h => absurd rfl h⟩
  | [a] => by cases a <;> exact ⟨Nat.zero_le 1, Nat.zero_le 1, fun _ => Nat.zero_lt_one⟩
  | false :: false :: rest => by
    have ⟨h1, h2, _⟩ := decodePrefixStep_bounds rest
    have hs := decodePrefixStep_bounds_step h1 h2; exact ⟨hs.1, hs.2.1, fun _ => hs.2.2⟩
  | false :: true :: rest => by
    have ⟨h1, h2, _⟩ := decodePrefixStep_bounds rest
    have hs := decodePrefixStep_bounds_step h1 h2; exact ⟨hs.1, hs.2.1, fun _ => hs.2.2⟩
  | true :: false :: _ =>
    ⟨Nat.zero_le _, Nat.le_trans (Nat.le_succ _) (Nat.le_succ _),
     fun _ => Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)⟩
  | true :: true :: _ => ⟨Nat.zero_le _, Nat.zero_le _, fun _ => Nat.zero_lt_succ _⟩

/-- `decodePlayBitsGo` recovers `π` whenever `fuel ≥ (encodePlayBits π).length`. -/
theorem decodePlayBitsGo_encodePlayBits (π : List Prefix) :
    ∀ fuel, (encodePlayBits π).length ≤ fuel → decodePlayBitsGo fuel (encodePlayBits π) = π := by
  induction π with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons w ws ih =>
    intro fuel hfuel
    have hlen_pos : 2 ≤ (encodePrefixBits w).length := by
      rw [encodePrefixBits_length]; exact Nat.le_add_left 2 _
    cases fuel with
    | zero => simp only [encodePlayBits, List.length_append] at hfuel; omega
    | succ f =>
      have hstep_unfold : decodePlayBitsGo (f + 1) (encodePrefixBits w ++ encodePlayBits ws) =
          (decodePrefixStep (encodePrefixBits w ++ encodePlayBits ws)).1 ::
            decodePlayBitsGo f (decodePrefixStep (encodePrefixBits w ++ encodePlayBits ws)).2 := by
        cases hcons : encodePrefixBits w with
        | nil => rw [hcons] at hlen_pos; exact absurd hlen_pos (Nat.not_le_of_gt Nat.zero_lt_two)
        | cons _ _ => rfl
      simp only [encodePlayBits] at hfuel ⊢
      rw [hstep_unfold, decodePrefixStep_encodePrefixBits]
      congr 1; apply ih; simp only [List.length_append] at hfuel; omega

/-- Round-trip law for bit-level play encoding. -/
@[simp] theorem decodePlayBits_encodePlayBits (π : List Prefix) :
    decodePlayBits (encodePlayBits π) = π := decodePlayBitsGo_encodePlayBits π _ (Nat.le_refl _)

/-- Canonical `Nat` encoding of a Banach–Mazur history `π : List Prefix`. -/
def encodePlay (π : List Prefix) : Nat := wordToNat (encodePlayBits π)

/-- Canonical `Nat` decoding of a Banach–Mazur history. -/
def decodePlay (code : Nat) : List Prefix := decodePlayBits (natToWord code)

/-- Round-trip law `decodePlay (encodePlay π) = π`. -/
@[simp] theorem decodePlay_encodePlay (π : List Prefix) : decodePlay (encodePlay π) = π := by
  simp [decodePlay, encodePlay]

/-- Last prefix recorded in a Banach–Mazur history (or `[]` if empty). -/
def playLast (π : List Prefix) : Prefix := π.getLastD []

/-- Last prefix of the play decoded from `code : Nat`. -/
def playLastCode (code : Nat) : Prefix := playLast (decodePlay code)

/-- Number of moves in the play decoded from `code : Nat`. -/
def playLenCode (code : Nat) : Nat := (decodePlay code).length

/-- Every prefix returned by `decodePlayBitsGo fuel bs` has length at most `bs.length`. -/
theorem decodePlayBitsGo_mem_length_le :
    ∀ (fuel : Nat) (bs : List Bool) (w : Prefix), w ∈ decodePlayBitsGo fuel bs → w.length ≤ bs.length
  | 0, _, _, hw => by simp [decodePlayBitsGo] at hw
  | _ + 1, [], _, hw => by simp [decodePlayBitsGo] at hw
  | f + 1, b :: bs, w, hw => by
    simp only [decodePlayBitsGo, List.mem_cons] at hw
    have ⟨h1, h2, _⟩ := decodePrefixStep_bounds (b :: bs)
    rcases hw with rfl | hmem
    · exact h1
    · exact Nat.le_trans (decodePlayBitsGo_mem_length_le f _ w hmem) h2

/-- Number of moves decoded from `bs` is at most `bs.length`. -/
theorem decodePlayBitsGo_length_le :
    ∀ (fuel : Nat) (bs : List Bool), (decodePlayBitsGo fuel bs).length ≤ fuel
  | 0, _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | f + 1, _ :: _ => Nat.succ_le_succ (decodePlayBitsGo_length_le f _)

/-- Helper: `xs.getLastD x` is always a member of `x :: xs`. -/
private theorem getLastD_mem_cons (x : Prefix) : ∀ xs : List Prefix, xs.getLastD x ∈ x :: xs
  | [] => List.mem_singleton_self x
  | y :: ys => by simp only [List.getLastD_cons]; exact List.mem_cons_of_mem x (getLastD_mem_cons y ys)

/-- `playLastCode code` has length at most `Nat.log 2 (code + 1)`. -/
theorem playLastCode_length_le_log (code : Nat) :
    (playLastCode code).length ≤ Nat.log 2 (code + 1) := by
  unfold playLastCode playLast decodePlay decodePlayBits
  rw [← natToWord_length code]
  cases h : decodePlayBitsGo (natToWord code).length (natToWord code) with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    have hmem : List.getLastD (x :: xs) [] ∈
        decodePlayBitsGo (natToWord code).length (natToWord code) := by
      rw [h]; simp only [List.getLastD_cons]; exact getLastD_mem_cons x xs
    exact decodePlayBitsGo_mem_length_le _ _ _ hmem

/-- `playLastCode code` has length at most `code`. -/
theorem playLastCode_length_le (code : Nat) : (playLastCode code).length ≤ code :=
  Nat.le_trans (playLastCode_length_le_log code)
    (Nat.lt_succ_iff.mp (Nat.log_lt_self 2 (Nat.succ_ne_zero code)))

/-- `playLenCode code` is at most `Nat.log 2 (code + 1)`. -/
theorem playLenCode_le_log (code : Nat) : playLenCode code ≤ Nat.log 2 (code + 1) := by
  unfold playLenCode decodePlay decodePlayBits; rw [← natToWord_length code]
  exact decodePlayBitsGo_length_le _ _

/-- Bit-size of `code` dominates `Nat.log 2 (code + 1)`: `Nat.log 2 (code + 1) ≤ code.size`. -/
theorem log_succ_le_size (code : Nat) : Nat.log 2 (code + 1) ≤ code.size := by
  have hlt : code < 2 ^ code.size := Nat.lt_size_self code
  by_cases heq : code + 1 = 2 ^ code.size
  · rw [heq, Nat.log_pow Nat.one_lt_two]
  · have hlt' : code + 1 < 2 ^ code.size := Nat.lt_of_le_of_ne hlt heq
    exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (Nat.succ_ne_zero code)).mpr hlt')

/-- Exact binary bit-width identity `n.size = Nat.log 2 n + 1` for every `n ≠ 0`. -/
theorem size_eq_log_add_one {n : Nat} (hn : n ≠ 0) : n.size = Nat.log 2 n + 1 :=
  Nat.le_antisymm (Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n))
    ((Nat.log_lt_iff_lt_pow Nat.one_lt_two hn).mpr (Nat.lt_size_self n))

/-- Upper bound `n.size ≤ Nat.log 2 n + 1` for every `n : Nat`. -/
theorem size_le_log_add_one (n : Nat) : n.size ≤ Nat.log 2 n + 1 :=
  Nat.size_le.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n)

/-- Every natural number bounds its own binary bit-width: `n.size ≤ n`. -/
theorem nat_size_le_self (n : Nat) : n.size ≤ n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k => exact Nat.le_trans (size_le_log_add_one (k + 1)) (Nat.log_lt_self 2 (Nat.succ_ne_zero k))

/-- Number of moves in `π` is at most `(encodePlay π).size`. -/
theorem length_le_encodePlay_size (π : List Prefix) : π.length ≤ (encodePlay π).size := by
  have hlen : π.length = playLenCode (encodePlay π) := by simp [playLenCode]
  rw [hlen]; exact Nat.le_trans (playLenCode_le_log _) (log_succ_le_size _)

private theorem succ_size_le (m : Nat) : (m + 1).size ≤ m.size + 1 := by
  cases m with
  | zero => exact Nat.le_refl 1
  | succ k =>
    rw [size_eq_log_add_one (Nat.succ_ne_zero (k + 1)), size_eq_log_add_one (Nat.succ_ne_zero k)]
    have h1 : Nat.log 2 (k + 1 + 1) ≤ Nat.log 2 (2 * (k + 1)) :=
      Nat.log_mono_right (by rw [Nat.two_mul]; exact Nat.add_le_add_left (Nat.succ_pos k) _)
    have h2 : Nat.log 2 (2 * (k + 1)) = Nat.log 2 (k + 1) + 1 := by
      rw [Nat.mul_comm, Nat.log_mul_base Nat.one_lt_two (Nat.succ_ne_zero k)]
    exact Nat.succ_le_succ (h1.trans_eq h2)

private theorem wordToNat_size_le (x : Word) : (wordToNat x).size ≤ x.length + 2 := by
  have hbw := (wordToNat_bounds x).2
  cases h0 : wordToNat x with
  | zero => simp
  | succ k =>
    have hne : wordToNat x ≠ 0 := by rw [h0]; exact Nat.succ_ne_zero k
    rw [← h0, size_eq_log_add_one hne]
    have hlog : Nat.log 2 (wordToNat x) < x.length + 1 :=
      (Nat.log_lt_iff_lt_pow Nat.one_lt_two hne).mpr (Nat.lt_of_le_of_lt (Nat.le_succ _) hbw)
    exact Nat.le_trans (Nat.succ_le_of_lt hlog) (Nat.le_succ _)

/-! ## Section 2: Concrete Step-and-Space-Counted Computation Model (`ResExpr`) -/

/-- Typed runtime values for the concrete resource-counted evaluator `ResExpr`. -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | bits (w : Prefix)
  | rat (q : Rat)
  | pair (a b : Val)
  deriving DecidableEq, Repr

namespace Val

/-- Operational bit-size of a runtime value `v`. -/
def bitSize : Val → Nat
  | nat n => n.size + 1
  | bool _ => 1
  | bits w => w.length + 1
  | rat q => q.num.natAbs.size + q.den.size + 2
  | pair a b => a.bitSize + b.bitSize + 1

/-- Every value has strictly positive bit-size. -/
theorem bitSize_pos : ∀ v : Val, 1 ≤ v.bitSize
  | nat _ => Nat.succ_pos _
  | bool _ => Nat.le_refl 1
  | bits _ => Nat.succ_pos _
  | rat _ => Nat.succ_pos _
  | pair _ _ => Nat.succ_pos _

/-- Total bit-size of an evaluation environment `env : List Val`. -/
def envBitSize : List Val → Nat
  | [] => 0
  | v :: vs => v.bitSize + envBitSize vs

/-- Project a `Val` to `Nat` (defaulting to `0` on type mismatch). -/
def asNat : Val → Nat | nat n => n | _ => 0

/-- Project a `Val` to `Bool` (defaulting to `false` on type mismatch). -/
def asBool : Val → Bool | bool b => b | _ => false

/-- Project a `Val` to `Prefix` (defaulting to `[]` on type mismatch). -/
def asBits : Val → Prefix | bits w => w | _ => []

/-- Project a `Val` to `Rat` (defaulting to `0` on type mismatch). -/
def asRat : Val → Rat | rat q => q | _ => 0

/-- First projection of a `Val.pair` (defaulting to `nat 0`). -/
def projFst : Val → Val | pair a _ => a | _ => nat 0

/-- Second projection of a `Val.pair` (defaulting to `nat 0`). -/
def projSnd : Val → Val | pair _ b => b | _ => nat 0

end Val

/-- First-order, countable syntactic expression language with operational time and peak bit-space
semantics. Every expression is a finite syntax tree with zero function fields. -/
inductive ResExpr where
  | var (idx : Nat) | constNat (n : Nat) | constBool (b : Bool)
  | constBits (w : Prefix) | constRat (q : Rat)
  | mkPair (a b : ResExpr) | fst (e : ResExpr) | snd (e : ResExpr)
  | add (a b : ResExpr) | sub (a b : ResExpr) | mul (a b : ResExpr)
  | div (a b : ResExpr) | mod (a b : ResExpr) | log2 (a : ResExpr) | pow (base exp : ResExpr)
  | eqNat (a b : ResExpr) | leNat (a b : ResExpr) | ltNat (a b : ResExpr)
  | unpairFst (a : ResExpr) | unpairSnd (a : ResExpr)
  | notBool (a : ResExpr) | andBool (a b : ResExpr) | orBool (a b : ResExpr) | eqBool (a b : ResExpr)
  | bitsLen (w : ResExpr) | bitAt (w i : ResExpr)
  | appendBit (w b : ResExpr) | appendRep (w n b : ResExpr) | isPrefix (u v : ResExpr)
  | natToWordE (n : ResExpr) | wordToNatE (w : ResExpr)
  | playLastE (code : ResExpr) | playLenE (code : ResExpr)
  | ratDivNat (num den : ResExpr) | ratAdd (a b : ResExpr) | ratLe (a b : ResExpr)
  | tmEval (code input fuel : ResExpr)
  | letIn (rhs body : ResExpr) | ite (cond t e : ResExpr)
  | loop (n init body : ResExpr) | whileLenLe (bound limit init body : ResExpr)
  deriving DecidableEq, Repr

/-- Exact helper for bounded `for`-loop evaluation: sums operational time across iterations and
takes peak bit-space as the maximum across iterations (scratch memory reuse). -/
def iterLoopEval (step : Nat → Val → Val × Nat × Nat) :
    Nat → Nat → Val → Nat → Nat → Val × Nat × Nat
  | 0, _, acc, tAcc, sAcc => (acc, tAcc + 1, max sAcc acc.bitSize)
  | rem + 1, j, acc, tAcc, sAcc =>
    let r := step j acc
    iterLoopEval step rem (j + 1) r.1 (tAcc + r.2.1 + 1) (max sAcc (max r.2.2 r.1.bitSize))

/-- Exact helper for length-bounded `while`-loop evaluation (`|acc| ≤ limit` for at most `bound`
steps): sums time and takes maximum peak bit-space across executed iterations. -/
def iterWhileLenLe (step : Nat → Val → Val × Nat × Nat) (limit : Nat) :
    Nat → Nat → Val → Nat → Nat → Val × Nat × Nat
  | 0, _, acc, tAcc, sAcc => (acc, tAcc + 1, max sAcc acc.bitSize)
  | rem + 1, k, acc, tAcc, sAcc =>
    if acc.asBits.length ≤ limit then
      let r := step k acc
      iterWhileLenLe step limit rem (k + 1) r.1 (tAcc + r.2.1 + 1)
        (max sAcc (max r.2.2 r.1.bitSize))
    else
      (acc, tAcc + 1, max sAcc acc.bitSize)

/-- Exact operational evaluator returning `(value, timeCost, peakSpace)`.
Every operation charges at least `1` step proportional to operand/output bit-sizes and counts
live environment plus intermediate values toward `peakSpace`. -/
def evalExpr : ResExpr → List Val → Val × Nat × Nat
  | .var idx, env =>
    let v := env.getD idx (Val.nat 0)
    (v, v.bitSize + 1, max (Val.envBitSize env) v.bitSize + 1)
  | .constNat n, env =>
    let v := Val.nat n
    (v, v.bitSize + 1, max (Val.envBitSize env) v.bitSize + 1)
  | .constBool b, env => (Val.bool b, 1, max (Val.envBitSize env) 1 + 1)
  | .constBits w, env =>
    let v := Val.bits w
    (v, w.length + 1, max (Val.envBitSize env) v.bitSize + 1)
  | .constRat q, env =>
    let v := Val.rat q
    (v, v.bitSize + 1, max (Val.envBitSize env) v.bitSize + 1)
  | .mkPair a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.pair ra.1 rb.1
    (v, ra.2.1 + rb.2.1 + 1, max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .fst e, env =>
    let r := evalExpr e env; let v := r.1.projFst
    (v, r.2.1 + 1, max r.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .snd e, env =>
    let r := evalExpr e env; let v := r.1.projSnd
    (v, r.2.1 + 1, max r.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .add a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.nat (ra.1.asNat + rb.1.asNat)
    (v, ra.2.1 + rb.2.1 + v.bitSize + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .sub a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.nat (ra.1.asNat - rb.1.asNat)
    (v, ra.2.1 + rb.2.1 + ra.1.bitSize + rb.1.bitSize + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .mul a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.nat (ra.1.asNat * rb.1.asNat)
    (v, ra.2.1 + rb.2.1 + (ra.1.bitSize + rb.1.bitSize) * (ra.1.bitSize + rb.1.bitSize) + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .div a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.nat (ra.1.asNat / rb.1.asNat)
    (v, ra.2.1 + rb.2.1 + (ra.1.bitSize + rb.1.bitSize) * (ra.1.bitSize + rb.1.bitSize) + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .mod a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.nat (ra.1.asNat % rb.1.asNat)
    (v, ra.2.1 + rb.2.1 + (ra.1.bitSize + rb.1.bitSize) * (ra.1.bitSize + rb.1.bitSize) + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .log2 a, env =>
    let ra := evalExpr a env; let v := Val.nat (Nat.log 2 ra.1.asNat)
    (v, ra.2.1 + ra.1.bitSize + 1, max ra.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .pow a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let e := rb.1.asNat
    let v := Val.nat (ra.1.asNat ^ e)
    (v, ra.2.1 + rb.2.1 + (e + 1) * (v.bitSize + 1) + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .eqNat a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.bool (ra.1.asNat == rb.1.asNat)
    (v, ra.2.1 + rb.2.1 + ra.1.bitSize + rb.1.bitSize + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .leNat a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env
    let v := Val.bool (decide (ra.1.asNat ≤ rb.1.asNat))
    (v, ra.2.1 + rb.2.1 + ra.1.bitSize + rb.1.bitSize + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .ltNat a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env
    let v := Val.bool (decide (ra.1.asNat < rb.1.asNat))
    (v, ra.2.1 + rb.2.1 + ra.1.bitSize + rb.1.bitSize + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .unpairFst a, env =>
    let ra := evalExpr a env; let v := Val.nat (Nat.unpair ra.1.asNat).1
    (v, ra.2.1 + ra.1.bitSize * ra.1.bitSize + 1,
      max ra.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .unpairSnd a, env =>
    let ra := evalExpr a env; let v := Val.nat (Nat.unpair ra.1.asNat).2
    (v, ra.2.1 + ra.1.bitSize * ra.1.bitSize + 1,
      max ra.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .notBool a, env =>
    let ra := evalExpr a env
    (Val.bool (!ra.1.asBool), ra.2.1 + 1, max ra.2.2 (max (Val.envBitSize env) 1) + 1)
  | .andBool a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env
    (Val.bool (ra.1.asBool && rb.1.asBool), ra.2.1 + rb.2.1 + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .orBool a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env
    (Val.bool (ra.1.asBool || rb.1.asBool), ra.2.1 + rb.2.1 + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .eqBool a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env
    (Val.bool (ra.1.asBool == rb.1.asBool), ra.2.1 + rb.2.1 + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .bitsLen w, env =>
    let rw := evalExpr w env; let v := Val.nat rw.1.asBits.length
    (v, rw.2.1 + rw.1.asBits.length + 1, max rw.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .bitAt w i, env =>
    let rw := evalExpr w env; let ri := evalExpr i env
    (Val.bool (rw.1.asBits.getD ri.1.asNat false), rw.2.1 + ri.2.1 + rw.1.asBits.length + 1,
      max (max rw.2.2 ri.2.2) (max (Val.envBitSize env) 1) + 1)
  | .appendBit w b, env =>
    let rw := evalExpr w env; let rb := evalExpr b env
    let v := Val.bits (rw.1.asBits ++ [rb.1.asBool])
    (v, rw.2.1 + rb.2.1 + rw.1.asBits.length + 2,
      max (max rw.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .appendRep w n b, env =>
    let rw := evalExpr w env; let rn := evalExpr n env; let rb := evalExpr b env
    let v := Val.bits (rw.1.asBits ++ List.replicate rn.1.asNat rb.1.asBool)
    (v, rw.2.1 + rn.2.1 + rb.2.1 + rw.1.asBits.length + rn.1.asNat + 1,
      max (max rw.2.2 (max rn.2.2 rb.2.2)) (max (Val.envBitSize env) v.bitSize) + 1)
  | .isPrefix u v, env =>
    let ru := evalExpr u env; let rv := evalExpr v env
    (Val.bool (isPrefixBool ru.1.asBits rv.1.asBits),
      ru.2.1 + rv.2.1 + ru.1.asBits.length + rv.1.asBits.length + 1,
      max (max ru.2.2 rv.2.2) (max (Val.envBitSize env) 1) + 1)
  | .natToWordE n, env =>
    let rn := evalExpr n env; let v := Val.bits (natToWord rn.1.asNat)
    (v, rn.2.1 + rn.1.bitSize + 1, max rn.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .wordToNatE w, env =>
    let rw := evalExpr w env; let v := Val.nat (wordToNat rw.1.asBits)
    (v, rw.2.1 + rw.1.asBits.length + 1, max rw.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .playLastE code, env =>
    let rc := evalExpr code env; let v := Val.bits (playLastCode rc.1.asNat)
    (v, rc.2.1 + rc.1.bitSize + 1, max rc.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .playLenE code, env =>
    let rc := evalExpr code env; let v := Val.nat (playLenCode rc.1.asNat)
    (v, rc.2.1 + rc.1.bitSize + 1, max rc.2.2 (max (Val.envBitSize env) v.bitSize) + 1)
  | .ratDivNat num den, env =>
    let rn := evalExpr num env; let rd := evalExpr den env
    let q : Rat := if rd.1.asNat = 0 then 0 else (rn.1.asNat : Rat) / (rd.1.asNat : Rat)
    let v := Val.rat q
    (v, rn.2.1 + rd.2.1 + (rn.1.bitSize + rd.1.bitSize) * (rn.1.bitSize + rd.1.bitSize) + 1,
      max (max rn.2.2 rd.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .ratAdd a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env; let v := Val.rat (ra.1.asRat + rb.1.asRat)
    (v, ra.2.1 + rb.2.1 + (ra.1.bitSize + rb.1.bitSize) * (ra.1.bitSize + rb.1.bitSize) + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) v.bitSize) + 1)
  | .ratLe a b, env =>
    let ra := evalExpr a env; let rb := evalExpr b env
    (Val.bool (decide (ra.1.asRat ≤ rb.1.asRat)),
      ra.2.1 + rb.2.1 + (ra.1.bitSize + rb.1.bitSize) * (ra.1.bitSize + rb.1.bitSize) + 1,
      max (max ra.2.2 rb.2.2) (max (Val.envBitSize env) 1) + 1)
  | .tmEval code input fuel, env =>
    let rc := evalExpr code env; let ri := evalExpr input env; let rf := evalExpr fuel env
    let c := rc.1.asNat; let x := ri.1.asBits; let fl := rf.1.asNat
    let v := match PNP.BinaryMachine.evalCode c x fl with
      | none => Val.pair (Val.bool false) (Val.bool false)
      | some b => Val.pair (Val.bool true) (Val.bool b)
    let simSpace := c.size + x.length + fl + 1
    (v, rc.2.1 + ri.2.1 + rf.2.1 + simSpace * (fl + 1) + 1,
      max (max rc.2.2 (max ri.2.2 rf.2.2)) (max (Val.envBitSize env) (max simSpace v.bitSize)) + 1)
  | .letIn rhs body, env =>
    let rr := evalExpr rhs env; let rb := evalExpr body (rr.1 :: env)
    (rb.1, rr.2.1 + rb.2.1 + 1, max rr.2.2 rb.2.2 + 1)
  | .ite cond t e, env =>
    let rc := evalExpr cond env
    if rc.1.asBool then
      let rt := evalExpr t env; (rt.1, rc.2.1 + rt.2.1 + 1, max rc.2.2 rt.2.2 + 1)
    else
      let re := evalExpr e env; (re.1, rc.2.1 + re.2.1 + 1, max rc.2.2 re.2.2 + 1)
  | .loop n init body, env =>
    let rn := evalExpr n env; let ri := evalExpr init env
    let r := iterLoopEval (fun j acc => evalExpr body (Val.nat j :: acc :: env))
      rn.1.asNat 0 ri.1 (rn.2.1 + ri.2.1 + 1) (max rn.2.2 ri.2.2)
    (r.1, r.2.1, max r.2.2 (Val.envBitSize env) + 1)
  | .whileLenLe bound limit init body, env =>
    let rb := evalExpr bound env; let rl := evalExpr limit env; let ri := evalExpr init env
    let r := iterWhileLenLe (fun k acc => evalExpr body (Val.nat k :: acc :: env))
      rl.1.asNat rb.1.asNat 0 ri.1 (rb.2.1 + rl.2.1 + ri.2.1 + 1)
      (max rb.2.2 (max rl.2.2 ri.2.2))
    (r.1, r.2.1, max r.2.2 (Val.envBitSize env) + 1)

/-- Output value produced by `evalExpr e env`. -/
def evalVal (e : ResExpr) (env : List Val) : Val := (evalExpr e env).1

/-- Operational step count of `evalExpr e env`. -/
def evalTime (e : ResExpr) (env : List Val) : Nat := (evalExpr e env).2.1

/-- Operational peak bit-space of `evalExpr e env`. -/
def evalSpace (e : ResExpr) (env : List Val) : Nat := (evalExpr e env).2.2

/-- Weakening an expression's de Bruijn variable indices by `shift` above cutoff `cut`. -/
def ResExpr.shift (cut shift : Nat) : ResExpr → ResExpr
  | .var idx => if idx < cut then .var idx else .var (idx + shift)
  | .constNat n => .constNat n | .constBool b => .constBool b
  | .constBits w => .constBits w | .constRat q => .constRat q
  | .mkPair a b => .mkPair (a.shift cut shift) (b.shift cut shift)
  | .fst e => .fst (e.shift cut shift) | .snd e => .snd (e.shift cut shift)
  | .add a b => .add (a.shift cut shift) (b.shift cut shift)
  | .sub a b => .sub (a.shift cut shift) (b.shift cut shift)
  | .mul a b => .mul (a.shift cut shift) (b.shift cut shift)
  | .div a b => .div (a.shift cut shift) (b.shift cut shift)
  | .mod a b => .mod (a.shift cut shift) (b.shift cut shift)
  | .log2 a => .log2 (a.shift cut shift)
  | .pow a b => .pow (a.shift cut shift) (b.shift cut shift)
  | .eqNat a b => .eqNat (a.shift cut shift) (b.shift cut shift)
  | .leNat a b => .leNat (a.shift cut shift) (b.shift cut shift)
  | .ltNat a b => .ltNat (a.shift cut shift) (b.shift cut shift)
  | .unpairFst a => .unpairFst (a.shift cut shift)
  | .unpairSnd a => .unpairSnd (a.shift cut shift)
  | .notBool a => .notBool (a.shift cut shift)
  | .andBool a b => .andBool (a.shift cut shift) (b.shift cut shift)
  | .orBool a b => .orBool (a.shift cut shift) (b.shift cut shift)
  | .eqBool a b => .eqBool (a.shift cut shift) (b.shift cut shift)
  | .bitsLen w => .bitsLen (w.shift cut shift)
  | .bitAt w i => .bitAt (w.shift cut shift) (i.shift cut shift)
  | .appendBit w b => .appendBit (w.shift cut shift) (b.shift cut shift)
  | .appendRep w n b => .appendRep (w.shift cut shift) (n.shift cut shift) (b.shift cut shift)
  | .isPrefix u v => .isPrefix (u.shift cut shift) (v.shift cut shift)
  | .natToWordE n => .natToWordE (n.shift cut shift)
  | .wordToNatE w => .wordToNatE (w.shift cut shift)
  | .playLastE c => .playLastE (c.shift cut shift) | .playLenE c => .playLenE (c.shift cut shift)
  | .ratDivNat num den => .ratDivNat (num.shift cut shift) (den.shift cut shift)
  | .ratAdd a b => .ratAdd (a.shift cut shift) (b.shift cut shift)
  | .ratLe a b => .ratLe (a.shift cut shift) (b.shift cut shift)
  | .tmEval c x fl => .tmEval (c.shift cut shift) (x.shift cut shift) (fl.shift cut shift)
  | .letIn rhs body => .letIn (rhs.shift cut shift) (body.shift (cut + 1) shift)
  | .ite cond t e => .ite (cond.shift cut shift) (t.shift cut shift) (e.shift cut shift)
  | .loop n init body => .loop (n.shift cut shift) (init.shift cut shift) (body.shift (cut + 2) shift)
  | .whileLenLe b l init body =>
    .whileLenLe (b.shift cut shift) (l.shift cut shift) (init.shift cut shift)
      (body.shift (cut + 2) shift)

private theorem evalExpr_letIn {rhs body : ResExpr} {env : List Val} :
    evalExpr (.letIn rhs body) env =
      let rr := evalExpr rhs env; let rb := evalExpr body (rr.1 :: env)
      (rb.1, rr.2.1 + rb.2.1 + 1, max rr.2.2 rb.2.2 + 1) := rfl

private theorem evalExpr_ite_true {cond t e : ResExpr} {env : List Val}
    (h : (evalExpr cond env).1.asBool = true) :
    evalExpr (.ite cond t e) env =
      let rc := evalExpr cond env; let rt := evalExpr t env
      (rt.1, rc.2.1 + rt.2.1 + 1, max rc.2.2 rt.2.2 + 1) := by
  simp only [evalExpr, h, ↓reduceIte]

private theorem evalExpr_ite_false {cond t e : ResExpr} {env : List Val}
    (h : (evalExpr cond env).1.asBool = false) :
    evalExpr (.ite cond t e) env =
      let rc := evalExpr cond env; let re := evalExpr e env
      (re.1, rc.2.1 + re.2.1 + 1, max rc.2.2 re.2.2 + 1) := by
  simp only [evalExpr, h, Bool.false_eq_true, ↓reduceIte]

private theorem evalExpr_letIn_ite_true {rhs cond t e : ResExpr} {env : List Val} {v1 : Val}
    (hr : (evalExpr rhs env).1 = v1) (hc : (evalExpr cond (v1 :: env)).1.asBool = true) :
    evalExpr (.letIn rhs (.ite cond t e)) env =
      let rr := evalExpr rhs env; let rc := evalExpr cond (v1 :: env)
      let rt := evalExpr t (v1 :: env)
      (rt.1, rr.2.1 + (rc.2.1 + rt.2.1 + 1) + 1, max rr.2.2 (max rc.2.2 rt.2.2 + 1) + 1) := by
  change (let rr := evalExpr rhs env; let rb := evalExpr (.ite cond t e) (rr.1 :: env)
    (rb.1, rr.2.1 + rb.2.1 + 1, max rr.2.2 rb.2.2 + 1)) = _
  dsimp only; rw [hr, evalExpr_ite_true hc]

private theorem evalExpr_letIn_ite_false {rhs cond t e : ResExpr} {env : List Val} {v1 : Val}
    (hr : (evalExpr rhs env).1 = v1) (hc : (evalExpr cond (v1 :: env)).1.asBool = false) :
    evalExpr (.letIn rhs (.ite cond t e)) env =
      let rr := evalExpr rhs env; let rc := evalExpr cond (v1 :: env)
      let re := evalExpr e (v1 :: env)
      (re.1, rr.2.1 + (rc.2.1 + re.2.1 + 1) + 1, max rr.2.2 (max rc.2.2 re.2.2 + 1) + 1) := by
  change (let rr := evalExpr rhs env; let rb := evalExpr (.ite cond t e) (rr.1 :: env)
    (rb.1, rr.2.1 + rb.2.1 + 1, max rr.2.2 rb.2.2 + 1)) = _
  dsimp only; rw [hr, evalExpr_ite_false hc]

private theorem getD_append_mid (pre mid post : List Val) (idx : Nat) :
    (pre ++ mid ++ post).getD (if idx < pre.length then idx else idx + mid.length) (Val.nat 0) =
      (pre ++ post).getD idx (Val.nat 0) := by
  by_cases h : idx < pre.length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hge := Nat.le_of_not_lt h
    have hge' := Nat.le_trans hge (Nat.le_add_right idx mid.length)
    have hge2 : mid.length ≤ idx + mid.length - pre.length := by omega
    rw [List.append_assoc, List.getElem?_append_right hge', List.getElem?_append_right hge2,
      List.getElem?_append_right hge]
    congr 2; omega

private theorem envBitSize_append (xs ys : List Val) :
    Val.envBitSize (xs ++ ys) = Val.envBitSize xs + Val.envBitSize ys := by
  induction xs with
  | nil => simp [Val.envBitSize]
  | cons _ _ ih => simp [Val.envBitSize, ih, Nat.add_assoc]

private theorem envBitSize_mid (pre mid post : List Val) :
    Val.envBitSize (pre ++ mid ++ post) = Val.envBitSize (pre ++ post) + Val.envBitSize mid := by
  rw [envBitSize_append, envBitSize_append, envBitSize_append,
    Nat.add_right_comm (Val.envBitSize pre) (Val.envBitSize mid) (Val.envBitSize post)]

private abbrev ShEq (r1 r2 : Val × Nat × Nat) (mid : Nat) : Prop :=
  r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧ r1.2.2 ≤ r2.2.2 + mid

private theorem max_le_max_add {a b c d m : Nat} (ha : a ≤ c + m) (hb : b ≤ d + m) :
    max a b ≤ max c d + m :=
  max_le (Nat.le_trans ha (Nat.add_le_add_right (le_max_left _ _) _))
    (Nat.le_trans hb (Nat.add_le_add_right (le_max_right _ _) _))

private theorem max_add_le_pair {a b c d m : Nat} (ha : a ≤ c + m) (hb : b ≤ d + m) :
    max a b + 1 ≤ max c d + 1 + m := by
  rw [Nat.add_right_comm]; exact Nat.succ_le_succ (max_le_max_add ha hb)

private theorem iterLoopEval_shift_bound
    (f g : Nat → Val → Val × Nat × Nat) (Δs : Nat) (hstep : ∀ j acc, ShEq (f j acc) (g j acc) Δs) :
    ∀ rem j acc tAcc s1 s2, s1 ≤ s2 + Δs →
      ShEq (iterLoopEval f rem j acc tAcc s1) (iterLoopEval g rem j acc tAcc s2) Δs
  | 0, _, _, _, _, s2, hs => ⟨rfl, rfl, Nat.le_trans (max_le_max hs (Nat.le_refl _)) (max_add_le s2 Δs _)⟩
  | rem + 1, j, acc, tAcc, s1, s2, hs => by
    obtain ⟨hv, ht, hsp⟩ := hstep j acc
    simp only [iterLoopEval, hv, ht]
    apply iterLoopEval_shift_bound f g Δs hstep rem (j + 1) _ _ _ _
    exact max_le (Nat.le_trans hs (Nat.add_le_add_right (le_max_left _ _) _))
      (Nat.le_trans (max_le_max hsp (Nat.le_refl _))
        (Nat.le_trans (max_add_le _ _ _) (Nat.add_le_add_right (le_max_right _ _) _)))

private theorem iterWhileLenLe_shift_bound
    (f g : Nat → Val → Val × Nat × Nat) (limit Δs : Nat)
    (hstep : ∀ k acc, ShEq (f k acc) (g k acc) Δs) :
    ∀ rem k acc tAcc s1 s2, s1 ≤ s2 + Δs →
      ShEq (iterWhileLenLe f limit rem k acc tAcc s1) (iterWhileLenLe g limit rem k acc tAcc s2) Δs
  | 0, _, _, _, _, s2, hs => ⟨rfl, rfl, Nat.le_trans (max_le_max hs (Nat.le_refl _)) (max_add_le s2 Δs _)⟩
  | rem + 1, k, acc, tAcc, s1, s2, hs => by
    simp only [iterWhileLenLe]; split_ifs
    · obtain ⟨hv, ht, hsp⟩ := hstep k acc; rw [hv, ht]
      apply iterWhileLenLe_shift_bound f g limit Δs hstep rem (k + 1) _ _ _ _
      exact max_le (Nat.le_trans hs (Nat.add_le_add_right (le_max_left _ _) _))
        (Nat.le_trans (max_le_max hsp (Nat.le_refl _))
          (Nat.le_trans (max_add_le _ _ _) (Nat.add_le_add_right (le_max_right _ _) _)))
    · exact ⟨rfl, rfl, Nat.le_trans (max_le_max hs (Nat.le_refl _)) (max_add_le s2 Δs _)⟩

private theorem shift_leaf {v : Val} {t outSz : Nat} (pre mid post : List Val) :
    ShEq (v, t, max (Val.envBitSize (pre ++ mid ++ post)) outSz + 1)
      (v, t, max (Val.envBitSize (pre ++ post)) outSz + 1) (Val.envBitSize mid) := by
  rw [envBitSize_mid]
  exact ⟨rfl, rfl, by dsimp only; rw [Nat.add_right_comm]; exact Nat.add_le_add_right (max_add_le _ _ _) 1⟩

private theorem shift_unary_g {ra rb : Val × Nat × Nat} (pre mid post : List Val)
    (h : ShEq ra rb (Val.envBitSize mid)) (fv : Val → Val) (fc fo : Val → Nat) :
    let mk (r : Val × Nat × Nat) (e : Nat) :=
      (fv r.1, r.2.1 + fc r.1, max r.2.2 (max e (fo r.1)) + 1)
    ShEq (mk ra (Val.envBitSize (pre ++ mid ++ post)))
      (mk rb (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) := by
  rcases h with ⟨h1, h2, h3⟩; dsimp only; rw [h1, h2, envBitSize_mid]; exact ⟨rfl, rfl, max_add_max_le h3⟩

private theorem shift_unary {ra rb : Val × Nat × Nat} (pre mid post : List Val)
    (h : ShEq ra rb (Val.envBitSize mid)) (fv : Val → Val) (fc : Val → Nat) :
    let mk (r : Val × Nat × Nat) (e : Nat) :=
      (fv r.1, r.2.1 + fc r.1, max r.2.2 (max e (fv r.1).bitSize) + 1)
    ShEq (mk ra (Val.envBitSize (pre ++ mid ++ post)))
      (mk rb (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) :=
  shift_unary_g pre mid post h fv fc (fun v => (fv v).bitSize)

private theorem shift_binary_g {ra1 ra2 rb1 rb2 : Val × Nat × Nat} (pre mid post : List Val)
    (ha : ShEq ra1 ra2 (Val.envBitSize mid)) (hb : ShEq rb1 rb2 (Val.envBitSize mid))
    (fv : Val → Val → Val) (fc fo : Val → Val → Nat) :
    let mk (ra rb : Val × Nat × Nat) (e : Nat) :=
      (fv ra.1 rb.1, ra.2.1 + rb.2.1 + fc ra.1 rb.1,
        max (max ra.2.2 rb.2.2) (max e (fo ra.1 rb.1)) + 1)
    ShEq (mk ra1 rb1 (Val.envBitSize (pre ++ mid ++ post)))
      (mk ra2 rb2 (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) := by
  rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
  dsimp only; rw [ha1, ha2, hb1, hb2, envBitSize_mid]
  exact ⟨rfl, rfl, max_add_max_le (max_le (Nat.le_trans ha3 (Nat.add_le_add_right (le_max_left _ _) _))
    (Nat.le_trans hb3 (Nat.add_le_add_right (le_max_right _ _) _)))⟩

private def binCost : Nat → Val → Val → Nat
  | 0, a, b => (a.bitSize + b.bitSize) * (a.bitSize + b.bitSize) + 1
  | 1, a, b => a.bitSize + b.bitSize + 1
  | _, _, _ => 1

private def binOut (m : Nat) (fv : Val → Val → Val) (a b : Val) : Nat :=
  if m = 0 then (fv a b).bitSize else 1

private theorem shift_binary_m {ra1 ra2 rb1 rb2 : Val × Nat × Nat} (pre mid post : List Val)
    (ha : ShEq ra1 ra2 (Val.envBitSize mid)) (hb : ShEq rb1 rb2 (Val.envBitSize mid))
    (m : Nat) (fv : Val → Val → Val) :
    let mk (ra rb : Val × Nat × Nat) (e : Nat) :=
      (fv ra.1 rb.1, ra.2.1 + rb.2.1 + binCost m ra.1 rb.1,
        max (max ra.2.2 rb.2.2) (max e (binOut m fv ra.1 rb.1)) + 1)
    ShEq (mk ra1 rb1 (Val.envBitSize (pre ++ mid ++ post)))
      (mk ra2 rb2 (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) :=
  shift_binary_g pre mid post ha hb fv (binCost m) (binOut m fv)

private theorem shift_binary_l1 {ra1 ra2 rb1 rb2 : Val × Nat × Nat} (pre mid post : List Val)
    (ha : ShEq ra1 ra2 (Val.envBitSize mid)) (hb : ShEq rb1 rb2 (Val.envBitSize mid))
    (fv : Val → Val → Val) (fc : Val → Val → Nat) (k : Nat) (fo : Val → Val → Nat) :
    let mk (ra rb : Val × Nat × Nat) (e : Nat) :=
      (fv ra.1 rb.1, ra.2.1 + rb.2.1 + fc ra.1 rb.1 + k, max (max ra.2.2 rb.2.2) (max e (fo ra.1 rb.1)) + 1)
    ShEq (mk ra1 rb1 (Val.envBitSize (pre ++ mid ++ post)))
      (mk ra2 rb2 (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) := by
  simpa only [Nat.add_assoc] using shift_binary_g pre mid post ha hb fv (fun a b => fc a b + k) fo

private theorem shift_binary_la {ra1 ra2 rb1 rb2 : Val × Nat × Nat} (pre mid post : List Val)
    (ha : ShEq ra1 ra2 (Val.envBitSize mid)) (hb : ShEq rb1 rb2 (Val.envBitSize mid))
    (fv : Val → Val → Val) (fc1 fc2 : Val → Val → Nat) (k : Nat) (fo : Val → Val → Nat) :
    let mk (ra rb : Val × Nat × Nat) (e : Nat) :=
      (fv ra.1 rb.1, ra.2.1 + rb.2.1 + fc1 ra.1 rb.1 + fc2 ra.1 rb.1 + k,
        max (max ra.2.2 rb.2.2) (max e (fo ra.1 rb.1)) + 1)
    ShEq (mk ra1 rb1 (Val.envBitSize (pre ++ mid ++ post)))
      (mk ra2 rb2 (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) := by
  simpa only [Nat.add_assoc] using
    shift_binary_g pre mid post ha hb fv (fun a b => fc1 a b + fc2 a b + k) fo

private theorem shift_ternary_g {ra1 ra2 rb1 rb2 rc1 rc2 : Val × Nat × Nat} (pre mid post : List Val)
    (ha : ShEq ra1 ra2 (Val.envBitSize mid)) (hb : ShEq rb1 rb2 (Val.envBitSize mid))
    (hc : ShEq rc1 rc2 (Val.envBitSize mid))
    (fv : Val → Val → Val → Val) (fc fo : Val → Val → Val → Nat) :
    let mk (ra rb rc : Val × Nat × Nat) (e : Nat) :=
      (fv ra.1 rb.1 rc.1, ra.2.1 + rb.2.1 + rc.2.1 + fc ra.1 rb.1 rc.1,
        max (max ra.2.2 (max rb.2.2 rc.2.2)) (max e (fo ra.1 rb.1 rc.1)) + 1)
    ShEq (mk ra1 rb1 rc1 (Val.envBitSize (pre ++ mid ++ post)))
      (mk ra2 rb2 rc2 (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) := by
  rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩; rcases hc with ⟨hc1, hc2, hc3⟩
  dsimp only; rw [ha1, ha2, hb1, hb2, hc1, hc2, envBitSize_mid]
  exact ⟨rfl, rfl, max_add_max_le (max_le_max_add ha3 (max_le_max_add hb3 hc3))⟩

private theorem shift_ternary_la
    {ra1 ra2 rb1 rb2 rc1 rc2 : Val × Nat × Nat} (pre mid post : List Val)
    (ha : ShEq ra1 ra2 (Val.envBitSize mid)) (hb : ShEq rb1 rb2 (Val.envBitSize mid))
    (hc : ShEq rc1 rc2 (Val.envBitSize mid))
    (fv : Val → Val → Val → Val) (fc1 fc2 fo : Val → Val → Val → Nat) :
    let mk (ra rb rc : Val × Nat × Nat) (e : Nat) :=
      (fv ra.1 rb.1 rc.1, ra.2.1 + rb.2.1 + rc.2.1 + fc1 ra.1 rb.1 rc.1 + fc2 ra.1 rb.1 rc.1 + 1,
        max (max ra.2.2 (max rb.2.2 rc.2.2)) (max e (fo ra.1 rb.1 rc.1)) + 1)
    ShEq (mk ra1 rb1 rc1 (Val.envBitSize (pre ++ mid ++ post)))
      (mk ra2 rb2 rc2 (Val.envBitSize (pre ++ post))) (Val.envBitSize mid) := by
  simpa only [Nat.add_assoc] using
    shift_ternary_g pre mid post ha hb hc fv (fun a b c => fc1 a b c + fc2 a b c + 1) fo

private abbrev bs1 (a _ : Val) := a.bitSize
private abbrev bs2 (_ b : Val) := b.bitSize
private abbrev vn1 (f : Nat → Nat) (v : Val) := Val.nat (f v.asNat)
private abbrev vn2 (f : Nat → Nat → Nat) (a b : Val) := Val.nat (f a.asNat b.asNat)
private abbrev vcmp (f : Nat → Nat → Bool) (a b : Val) := Val.bool (f a.asNat b.asNat)
private abbrev vb2 (f : Bool → Bool → Bool) (a b : Val) := Val.bool (f a.asBool b.asBool)

/-- Evaluating a shifted expression in an extended environment produces the exact same value and
exact same time cost, with peak space increased by at most `Val.envBitSize mid`. -/
theorem evalExpr_shift (e : ResExpr) (pre mid post : List Val) :
    evalVal (e.shift pre.length mid.length) (pre ++ mid ++ post) = evalVal e (pre ++ post) ∧
    evalTime (e.shift pre.length mid.length) (pre ++ mid ++ post) = evalTime e (pre ++ post) ∧
    evalSpace (e.shift pre.length mid.length) (pre ++ mid ++ post) ≤
      evalSpace e (pre ++ post) + Val.envBitSize mid := by
  induction e generalizing pre with
  | var idx =>
    have hget := getD_append_mid pre mid post idx
    have henv := envBitSize_mid pre mid post
    by_cases h : idx < pre.length <;>
    · simp only [ResExpr.shift, h, ↓reduceIte, evalVal, evalTime, evalSpace, evalExpr] at hget ⊢
      rw [hget, henv, Nat.add_right_comm]; exact ⟨rfl, rfl, Nat.succ_le_succ (max_add_le _ _ _)⟩
  | constNat _ | constBool _ | constBits _ | constRat _ => exact shift_leaf pre mid post
  | fst _ ih => exact shift_unary pre mid post (ih pre) Val.projFst (fun _ => 1)
  | snd _ ih => exact shift_unary pre mid post (ih pre) Val.projSnd (fun _ => 1)
  | log2 _ ih => exact shift_unary pre mid post (ih pre) (vn1 (Nat.log 2)) (fun v => v.bitSize + 1)
  | unpairFst _ ih =>
    exact shift_unary pre mid post (ih pre) (vn1 (fun n => (Nat.unpair n).1)) (fun v => v.bitSize * v.bitSize + 1)
  | unpairSnd _ ih =>
    exact shift_unary pre mid post (ih pre) (vn1 (fun n => (Nat.unpair n).2)) (fun v => v.bitSize * v.bitSize + 1)
  | notBool _ ih => exact shift_unary_g pre mid post (ih pre) (fun v => Val.bool (!v.asBool)) (fun _ => 1) (fun _ => 1)
  | bitsLen _ ih =>
    exact shift_unary pre mid post (ih pre) (fun v => Val.nat v.asBits.length) (fun v => v.asBits.length + 1)
  | natToWordE _ ih =>
    exact shift_unary pre mid post (ih pre) (fun v => Val.bits (natToWord v.asNat)) (fun v => v.bitSize + 1)
  | wordToNatE _ ih =>
    exact shift_unary pre mid post (ih pre) (fun v => Val.nat (wordToNat v.asBits)) (fun v => v.asBits.length + 1)
  | playLastE _ ih =>
    exact shift_unary pre mid post (ih pre) (fun v => Val.bits (playLastCode v.asNat)) (fun v => v.bitSize + 1)
  | playLenE _ ih => exact shift_unary pre mid post (ih pre) (vn1 playLenCode) (fun v => v.bitSize + 1)
  | mkPair _ _ iha ihb =>
    exact shift_binary_g pre mid post (iha pre) (ihb pre) Val.pair (fun _ _ => 1) (fun a b => (Val.pair a b).bitSize)
  | add _ _ iha ihb =>
    exact shift_binary_g pre mid post (iha pre) (ihb pre) (vn2 (· + ·))
      (fun a b => (vn2 (· + ·) a b).bitSize + 1) (fun a b => (vn2 (· + ·) a b).bitSize)
  | sub _ _ iha ihb =>
    exact shift_binary_la pre mid post (iha pre) (ihb pre) (vn2 (· - ·))
      bs1 bs2 1 (fun a b => (vn2 (· - ·) a b).bitSize)
  | mul _ _ iha ihb => exact shift_binary_m pre mid post (iha pre) (ihb pre) 0 (vn2 (· * ·))
  | div _ _ iha ihb => exact shift_binary_m pre mid post (iha pre) (ihb pre) 0 (vn2 (· / ·))
  | mod _ _ iha ihb => exact shift_binary_m pre mid post (iha pre) (ihb pre) 0 (vn2 (· % ·))
  | pow _ _ iha ihb =>
    exact shift_binary_g pre mid post (iha pre) (ihb pre) (vn2 (· ^ ·))
      (fun a b => (b.asNat + 1) * ((vn2 (· ^ ·) a b).bitSize + 1) + 1) (fun a b => (vn2 (· ^ ·) a b).bitSize)
  | eqNat _ _ iha ihb =>
    exact shift_binary_la pre mid post (iha pre) (ihb pre) (vcmp (· == ·)) bs1 bs2 1 (fun _ _ => 1)
  | leNat _ _ iha ihb =>
    exact shift_binary_la pre mid post (iha pre) (ihb pre)
      (vcmp (fun a b => decide (a ≤ b))) bs1 bs2 1 (fun _ _ => 1)
  | ltNat _ _ iha ihb =>
    exact shift_binary_la pre mid post (iha pre) (ihb pre)
      (vcmp (fun a b => decide (a < b))) bs1 bs2 1 (fun _ _ => 1)
  | andBool _ _ iha ihb => exact shift_binary_m pre mid post (iha pre) (ihb pre) 2 (vb2 (· && ·))
  | orBool _ _ iha ihb => exact shift_binary_m pre mid post (iha pre) (ihb pre) 2 (vb2 (· || ·))
  | eqBool _ _ iha ihb => exact shift_binary_m pre mid post (iha pre) (ihb pre) 2 (vb2 (· == ·))
  | bitAt _ _ iha ihb =>
    exact shift_binary_l1 pre mid post (iha pre) (ihb pre)
      (fun w i => Val.bool (w.asBits.getD i.asNat false)) (fun w _ => w.asBits.length) 1 (fun _ _ => 1)
  | appendBit _ _ iha ihb =>
    exact shift_binary_l1 pre mid post (iha pre) (ihb pre)
      (fun w b => Val.bits (w.asBits ++ [b.asBool])) (fun w _ => w.asBits.length) 2
      (fun w b => (Val.bits (w.asBits ++ [b.asBool])).bitSize)
  | isPrefix _ _ iha ihb =>
    exact shift_binary_la pre mid post (iha pre) (ihb pre) (fun u v => Val.bool (isPrefixBool u.asBits v.asBits))
      (fun u _ => u.asBits.length) (fun _ v => v.asBits.length) 1 (fun _ _ => 1)
  | ratDivNat _ _ iha ihb =>
    exact shift_binary_m pre mid post (iha pre) (ihb pre) 0
      (fun n d => Val.rat (if d.asNat = 0 then 0 else (n.asNat : Rat) / (d.asNat : Rat)))
  | ratAdd _ _ iha ihb =>
    exact shift_binary_m pre mid post (iha pre) (ihb pre) 0 (fun a b => Val.rat (a.asRat + b.asRat))
  | ratLe _ _ iha ihb =>
    exact shift_binary_g pre mid post (iha pre) (ihb pre)
      (fun a b => Val.bool (decide (a.asRat ≤ b.asRat)))
      (fun a b => (a.bitSize + b.bitSize) * (a.bitSize + b.bitSize) + 1) (fun _ _ => 1)
  | appendRep _ _ _ iha ihb ihc =>
    exact shift_ternary_la pre mid post (iha pre) (ihb pre) (ihc pre)
      (fun w n b => Val.bits (w.asBits ++ List.replicate n.asNat b.asBool))
      (fun w _ _ => w.asBits.length) (fun _ n _ => n.asNat)
      (fun w n b => (Val.bits (w.asBits ++ List.replicate n.asNat b.asBool)).bitSize)
  | tmEval _ _ _ iha ihb ihc =>
    exact shift_ternary_g pre mid post (iha pre) (ihb pre) (ihc pre)
      (fun vc vx vf => match PNP.BinaryMachine.evalCode vc.asNat vx.asBits vf.asNat with
        | none => Val.pair (Val.bool false) (Val.bool false)
        | some b => Val.pair (Val.bool true) (Val.bool b))
      (fun vc vx vf => (vc.asNat.size + vx.asBits.length + vf.asNat + 1) * (vf.asNat + 1) + 1)
      (fun vc vx vf => max (vc.asNat.size + vx.asBits.length + vf.asNat + 1)
        (match PNP.BinaryMachine.evalCode vc.asNat vx.asBits vf.asNat with
        | none => Val.pair (Val.bool false) (Val.bool false)
        | some b => Val.pair (Val.bool true) (Val.bool b)).bitSize)
  | letIn rhs body ihr ihb =>
    obtain ⟨hvr, htr, hsr⟩ := ihr pre
    obtain ⟨hvb, htb, hsb⟩ := by
      simpa only [List.length_cons, List.cons_append] using ihb (evalVal rhs (pre ++ post) :: pre)
    simp only [ResExpr.shift, evalVal, evalTime, evalSpace, evalExpr] at hvr htr hsr hvb htb hsb ⊢
    rw [hvr, htr, hvb, htb]; exact ⟨rfl, rfl, max_add_le_pair hsr hsb⟩
  | ite cond t e ihc iht ihe =>
    obtain ⟨hvc, htc, hsc⟩ := ihc pre; obtain ⟨hvt, htt, hst⟩ := iht pre; obtain ⟨hve, hte, hse⟩ := ihe pre
    simp only [ResExpr.shift, evalVal, evalTime, evalSpace, evalExpr] at hvc htc hsc hvt htt hst hve hte hse ⊢
    rw [hvc, htc]; split_ifs
    · rw [hvt, htt]; exact ⟨rfl, rfl, max_add_le_pair hsc hst⟩
    · rw [hve, hte]; exact ⟨rfl, rfl, max_add_le_pair hsc hse⟩
  | loop n init body ihn ihi ihb =>
    have henv := envBitSize_mid pre mid post
    obtain ⟨hvn, htn, hsn⟩ := ihn pre; obtain ⟨hvi, hti, hsi⟩ := ihi pre
    have hstep := fun (j : Nat) (acc : Val) => by
      simpa only [List.length_cons, List.cons_append, evalVal, evalTime, evalSpace, Nat.add_assoc] using
        ihb (Val.nat j :: acc :: pre)
    simp only [ResExpr.shift, evalVal, evalTime, evalSpace, evalExpr] at hvn htn hsn hvi hti hsi ⊢
    rw [hvn, htn, hvi, hti]
    have hiter := iterLoopEval_shift_bound _ _ (Val.envBitSize mid) hstep
      (evalExpr n (pre ++ post)).1.asNat 0 (evalExpr init (pre ++ post)).1
      ((evalExpr n (pre ++ post)).2.1 + (evalExpr init (pre ++ post)).2.1 + 1) _ _ (max_le_max_add hsn hsi)
    exact ⟨hiter.1, hiter.2.1, by rw [henv]; exact max_add_le_pair hiter.2.2 (Nat.le_refl _)⟩
  | whileLenLe bound limit init body ihb ihl ihi ihbody =>
    have henv := envBitSize_mid pre mid post
    obtain ⟨hvb, htb, hsb⟩ := ihb pre; obtain ⟨hvl, htl, hsl⟩ := ihl pre; obtain ⟨hvi, hti, hsi⟩ := ihi pre
    have hstep := fun (k : Nat) (acc : Val) => by
      simpa only [List.length_cons, List.cons_append, evalVal, evalTime, evalSpace, Nat.add_assoc] using
        ihbody (Val.nat k :: acc :: pre)
    simp only [ResExpr.shift, evalVal, evalTime, evalSpace, evalExpr] at hvb htb hsb hvl htl hsl hvi hti hsi ⊢
    rw [hvb, htb, hvl, htl, hvi, hti]
    have hiter := iterWhileLenLe_shift_bound _ _ (evalExpr limit (pre ++ post)).1.asNat
      (Val.envBitSize mid) hstep (evalExpr bound (pre ++ post)).1.asNat 0 (evalExpr init (pre ++ post)).1
      ((evalExpr bound (pre ++ post)).2.1 + (evalExpr limit (pre ++ post)).2.1 +
        (evalExpr init (pre ++ post)).2.1 + 1) _ _ (max_le_max_add hsb (max_le_max_add hsl hsi))
    exact ⟨hiter.1, hiter.2.1, by rw [henv]; exact max_add_le_pair hiter.2.2 (Nat.le_refl _)⟩

private theorem le_max_bitSize_leaf {a b : Nat} : b ≤ max a b + 1 := Nat.le_succ_of_le (le_max_right a b)
private theorem le_max_bitSize_op {a b c : Nat} : c ≤ max a (max b c) + 1 :=
  Nat.le_succ_of_le (Nat.le_trans (le_max_right b c) (le_max_right a _))
private theorem le_max_bitSize_tm {a b c d : Nat} : d ≤ max a (max b (max c d)) + 1 :=
  Nat.le_succ_of_le (Nat.le_trans (le_max_right c d) (Nat.le_trans (le_max_right b _) (le_max_right a _)))

private theorem iterWhileLenLe_bitSize_le
    (f : Nat → Val → Val × Nat × Nat) (lim rem k : Nat) (acc : Val) (tAcc sAcc : Nat) :
    (iterWhileLenLe f lim rem k acc tAcc sAcc).1.bitSize ≤
      (iterWhileLenLe f lim rem k acc tAcc sAcc).2.2 := by
  induction rem generalizing k acc tAcc sAcc with
  | zero => exact le_max_right sAcc acc.bitSize
  | succ _ ih =>
    simp only [iterWhileLenLe]; split_ifs
    · exact ih (k + 1) _ _ _
    · exact le_max_right _ _

/-- Operational invariant: `evalSpace e env` always bounds `(evalVal e env).bitSize`. -/
theorem evalVal_bitSize_le_evalSpace (e : ResExpr) (env : List Val) :
    (evalVal e env).bitSize ≤ evalSpace e env := by
  have hloop : ∀ (f : Nat → Val → Val × Nat × Nat) (rem j : Nat) (acc : Val) (tAcc sAcc : Nat),
      (iterLoopEval f rem j acc tAcc sAcc).1.bitSize ≤ (iterLoopEval f rem j acc tAcc sAcc).2.2 := by
    intro f rem; induction rem with
    | zero => intro _ acc _ sAcc; exact le_max_right sAcc acc.bitSize
    | succ _ ih => intro j _ _ _; exact ih (j + 1) _ _ _
  cases e with
  | var _ | constNat _ | constBool _ | constBits _ | constRat _ => exact le_max_bitSize_leaf
  | mkPair _ _ | fst _ | snd _ | add _ _ | sub _ _ | mul _ _ | div _ _ | mod _ _
  | log2 _ | pow _ _ | eqNat _ _ | leNat _ _ | ltNat _ _ | unpairFst _ | unpairSnd _
  | notBool _ | andBool _ _ | orBool _ _ | eqBool _ _ | bitsLen _ | bitAt _ _
  | appendBit _ _ | appendRep _ _ _ | isPrefix _ _ | natToWordE _ | wordToNatE _
  | playLastE _ | playLenE _ | ratDivNat _ _ | ratAdd _ _ | ratLe _ _ => exact le_max_bitSize_op
  | tmEval _ _ _ => exact le_max_bitSize_tm
  | letIn rhs body =>
    have h1 := evalVal_bitSize_le_evalSpace body ((evalExpr rhs env).1 :: env)
    simp only [evalVal, evalSpace, evalExpr] at h1 ⊢
    exact Nat.le_succ_of_le (Nat.le_trans h1 (le_max_right _ _))
  | ite cond t e =>
    have ht := evalVal_bitSize_le_evalSpace t env
    have he := evalVal_bitSize_le_evalSpace e env
    simp only [evalVal, evalSpace, evalExpr] at ht he ⊢
    split_ifs
    · exact Nat.le_succ_of_le (Nat.le_trans ht (le_max_right _ _))
    · exact Nat.le_succ_of_le (Nat.le_trans he (le_max_right _ _))
  | loop n init body =>
    have h1 := hloop (fun j acc => evalExpr body (Val.nat j :: acc :: env))
      (evalExpr n env).1.asNat 0 (evalExpr init env).1
      ((evalExpr n env).2.1 + (evalExpr init env).2.1 + 1)
      (max (evalExpr n env).2.2 (evalExpr init env).2.2)
    simp only [evalVal, evalSpace, evalExpr]
    exact Nat.le_succ_of_le (Nat.le_trans h1 (le_max_left _ _))
  | whileLenLe b l init body =>
    have h1 := iterWhileLenLe_bitSize_le (fun k acc => evalExpr body (Val.nat k :: acc :: env))
      (evalExpr l env).1.asNat (evalExpr b env).1.asNat 0 (evalExpr init env).1
      ((evalExpr b env).2.1 + (evalExpr l env).2.1 + (evalExpr init env).2.1 + 1)
      (max (evalExpr b env).2.2 (max (evalExpr l env).2.2 (evalExpr init env).2.2))
    simp only [evalVal, evalSpace, evalExpr]
    exact Nat.le_succ_of_le (Nat.le_trans h1 (le_max_left _ _))

/-! ### Clocked Resource Classes (`p`, `p_2`, `pspace`) and Complexity Classes (`E`, `EXP`, `ESPACE`) -/

/-- The three canonical Lutz (1990) resource bounds on prefix-processing functions:
- `p`: polynomial time and space in input size `m`, `c * (m + 1)^d`;
- `p2`: quasipolynomial time and space in input size `m`, `2^(c * (Nat.log 2 (m + 2) + 1)^d)`;
- `pspace`: polynomial peak bit-space in input size `m`, `c * (m + 1)^d`. -/
inductive ResourceBound where | p | p2 | pspace deriving DecidableEq, Repr

/-- Operational bound predicate specifying whether `(timeCost, peakSpace) = (t, s)` satisfies
resource class `Δ` with parameters `(c, d)` on input size `m`. -/
def ResourceBound.Bounds (Δ : ResourceBound) (c d m t s : Nat) : Prop :=
  match Δ with
  | .p => t ≤ c * (m + 1) ^ d ∧ s ≤ c * (m + 1) ^ d
  | .p2 => t ≤ 2 ^ (c * (Nat.log 2 (m + 2) + 1) ^ d) ∧
           s ≤ 2 ^ (c * (Nat.log 2 (m + 2) + 1) ^ d)
  | .pspace => s ≤ c * (m + 1) ^ d

/-- Elementary log-vs-linear bound: `m + 1 ≤ 2 ^ (Nat.log 2 (m + 2) + 1)`. -/
theorem add_one_le_two_pow_log_succ (m : Nat) : m + 1 ≤ 2 ^ (Nat.log 2 (m + 2) + 1) :=
  Nat.le_of_lt (Nat.lt_of_succ_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (m + 2)))

/-- Every polynomial `c * (m + 1)^d` is dominated by a quasipolynomial
`2 ^ ((c + d) * (Nat.log 2 (m + 2) + 1)^1)`. -/
theorem poly_le_quasipoly (c d m : Nat) :
    c * (m + 1) ^ d ≤ 2 ^ ((c + d) * (Nat.log 2 (m + 2) + 1) ^ 1) := by
  have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hm := add_one_le_two_pow_log_succ m
  have hpow : (m + 1) ^ d ≤ 2 ^ (d * (Nat.log 2 (m + 2) + 1)) := by
    calc (m + 1) ^ d ≤ (2 ^ (Nat.log 2 (m + 2) + 1)) ^ d := Nat.pow_le_pow_left hm d
      _ = 2 ^ ((Nat.log 2 (m + 2) + 1) * d) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (d * (Nat.log 2 (m + 2) + 1)) := by rw [Nat.mul_comm]
  have hc2 : c ≤ 2 ^ (c * (Nat.log 2 (m + 2) + 1)) :=
    Nat.le_trans hc (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_mul_of_pos_right c (Nat.succ_pos _)))
  calc c * (m + 1) ^ d
      ≤ 2 ^ (c * (Nat.log 2 (m + 2) + 1)) * 2 ^ (d * (Nat.log 2 (m + 2) + 1)) := Nat.mul_le_mul hc2 hpow
    _ = 2 ^ (c * (Nat.log 2 (m + 2) + 1) + d * (Nat.log 2 (m + 2) + 1)) := (Nat.pow_add _ _ _).symm
    _ = 2 ^ ((c + d) * (Nat.log 2 (m + 2) + 1) ^ 1) := by rw [Nat.pow_one, Nat.add_mul]

/-- Monotonicity of `ResourceBound.Bounds` in the time and space costs `(t, s)`. -/
theorem ResourceBound.bounds_mono_ts {Δ : ResourceBound} {c d m t t' s s' : Nat}
    (ht : t' ≤ t) (hs : s' ≤ s) (hb : Δ.Bounds c d m t s) : Δ.Bounds c d m t' s' := by
  cases Δ with
  | p => exact ⟨Nat.le_trans ht hb.1, Nat.le_trans hs hb.2⟩
  | p2 => exact ⟨Nat.le_trans ht hb.1, Nat.le_trans hs hb.2⟩
  | pspace => exact Nat.le_trans hs hb

/-- Monotonicity of `ResourceBound.Bounds` in the input-size parameter `m`. -/
theorem ResourceBound.bounds_mono_m {Δ : ResourceBound} {c d m m' t s : Nat}
    (hm : m ≤ m') (hb : Δ.Bounds c d m t s) : Δ.Bounds c d m' t s := by
  cases Δ with
  | p =>
    have hp := Nat.pow_le_pow_left (Nat.succ_le_succ hm) d
    exact ⟨Nat.le_trans hb.1 (Nat.mul_le_mul_left c hp), Nat.le_trans hb.2 (Nat.mul_le_mul_left c hp)⟩
  | p2 =>
    have hlog : Nat.log 2 (m + 2) + 1 ≤ Nat.log 2 (m' + 2) + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hm 2)) 1
    have hp := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlog d))
    exact ⟨Nat.le_trans hb.1 hp, Nat.le_trans hb.2 hp⟩
  | pspace => exact Nat.le_trans hb (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hm) d))

/-- Monotonicity: every `p`-bounded execution is `p2`-bounded. -/
theorem ResourceBound.bounds_p_to_p2 {c d m t s : Nat}
    (hb : ResourceBound.p.Bounds c d m t s) : ResourceBound.p2.Bounds (c + d) 1 m t s := by
  have hdom := poly_le_quasipoly c d m; exact ⟨Nat.le_trans hb.1 hdom, Nat.le_trans hb.2 hdom⟩

/-- Monotonicity: every `p`-bounded execution is `pspace`-bounded. -/
theorem ResourceBound.bounds_p_to_pspace {c d m t s : Nat}
    (hb : ResourceBound.p.Bounds c d m t s) : ResourceBound.pspace.Bounds c d m t s := hb.2

/-- Scaling the input-size parameter from `2 * m + 1` back to `m` preserves `Δ.Bounds` with a
constant-factor inflation `c * 2^d`. -/
theorem ResourceBound.bounds_scale_two {Δ : ResourceBound} {c d m t s : Nat}
    (hb : Δ.Bounds c d (2 * m + 1) t s) : Δ.Bounds (c * 2 ^ d) d m t s := by
  cases Δ with
  | p =>
    have hp : (2 * m + 1 + 1) ^ d = 2 ^ d * (m + 1) ^ d := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.mul_pow]
    exact ⟨Nat.le_trans hb.1 (by rw [hp, Nat.mul_assoc]), Nat.le_trans hb.2 (by rw [hp, Nat.mul_assoc])⟩
  | p2 =>
    have hlog : Nat.log 2 (2 * m + 1 + 2) + 1 ≤ 2 * (Nat.log 2 (m + 2) + 1) := by
      have h2 : Nat.log 2 (2 * m + 1 + 2) ≤ Nat.log 2 (2 * (m + 2)) :=
        Nat.log_mono_right (by omega)
      have h3 : Nat.log 2 (2 * (m + 2)) = Nat.log 2 (m + 2) + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base Nat.one_lt_two (Nat.succ_ne_zero _)]
      omega
    have hp : (Nat.log 2 (2 * m + 1 + 2) + 1) ^ d ≤ 2 ^ d * (Nat.log 2 (m + 2) + 1) ^ d := by
      calc (Nat.log 2 (2 * m + 1 + 2) + 1) ^ d ≤ (2 * (Nat.log 2 (m + 2) + 1)) ^ d :=
            Nat.pow_le_pow_left hlog d
        _ = 2 ^ d * (Nat.log 2 (m + 2) + 1) ^ d := Nat.mul_pow 2 _ d
    have hpow : 2 ^ (c * (Nat.log 2 (2 * m + 1 + 2) + 1) ^ d) ≤
        2 ^ (c * 2 ^ d * (Nat.log 2 (m + 2) + 1) ^ d) := by
      apply Nat.pow_le_pow_right Nat.zero_lt_two; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c hp
    exact ⟨Nat.le_trans hb.1 hpow, Nat.le_trans hb.2 hpow⟩
  | pspace =>
    have hp : (2 * m + 1 + 1) ^ d = 2 ^ d * (m + 1) ^ d := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.mul_pow]
    exact Nat.le_trans hb (by rw [hp, Nat.mul_assoc])

/-- Adding polynomial overhead `a * (m + 1) + b` preserves `Δ.Bounds` with larger constants. -/
theorem ResourceBound.bounds_add_linear (Δ : ResourceBound) (c d a b : Nat) :
    ∃ c' d' : Nat, ∀ m t s dt ds : Nat,
      Δ.Bounds c d m t s → dt ≤ a * (m + 1) + b → ds ≤ a * (m + 1) + b →
      Δ.Bounds c' d' m (t + dt) (s + ds) := by
  cases Δ with
  | p =>
    refine ⟨c + a + b, d + 1, fun m t s dt ds hb hdt hds => ?_⟩
    exact ⟨Nat.le_trans (Nat.add_le_add hb.1 hdt) poly_add_lin_le,
      Nat.le_trans (Nat.add_le_add hb.2 hds) poly_add_lin_le⟩
  | p2 =>
    refine ⟨c + a + b + 3, d + 1, fun m t s dt ds hb hdt hds => ?_⟩
    have hlog_pos : 1 ≤ Nat.log 2 (m + 2) + 1 := Nat.succ_pos _
    have hpow_log := Nat.pow_le_pow_right hlog_pos (Nat.le_succ d)
    have hpow_one : Nat.log 2 (m + 2) + 1 ≤ (Nat.log 2 (m + 2) + 1) ^ (d + 1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hlog_pos (Nat.succ_pos d)
    have hlin_le : a * (m + 1) + b ≤ 2 ^ ((a + b + 1) * (Nat.log 2 (m + 2) + 1) ^ (d + 1)) := by
      have hm := poly_le_quasipoly (a + b) 1 m; simp only [Nat.pow_one] at hm
      have hexp := Nat.mul_le_mul_left (a + b + 1) hpow_one
      exact Nat.le_trans (lin_le_mul_succ a b m) (Nat.le_trans hm (Nat.pow_le_pow_right Nat.zero_lt_two hexp))
    have hsum_pow := le_two_pow_sum_mul c a b ((Nat.log 2 (m + 2) + 1) ^ (d + 1)) (Nat.one_le_pow _ _ hlog_pos)
    have hdom := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left c hpow_log)
    exact ⟨Nat.le_trans (Nat.add_le_add (Nat.le_trans hb.1 hdom) (Nat.le_trans hdt hlin_le)) hsum_pow,
      Nat.le_trans (Nat.add_le_add (Nat.le_trans hb.2 hdom) (Nat.le_trans hds hlin_le)) hsum_pow⟩
  | pspace =>
    refine ⟨c + a + b, d + 1, fun m t s dt ds hb _ hds => ?_⟩
    exact Nat.le_trans (Nat.add_le_add hb hds) poly_add_lin_le

private theorem bounds_mono_cd_left {Δ : ResourceBound} {c1 c2 d1 d2 m t s : Nat}
    (hb : Δ.Bounds c1 d1 m t s) : Δ.Bounds (max c1 c2) (max d1 d2) m t s := by
  have hc := le_max_left c1 c2; have hd := le_max_left d1 d2
  cases Δ with
  | p =>
    have hp := Nat.pow_le_pow_right (Nat.succ_pos m) hd
    exact ⟨Nat.le_trans hb.1 (Nat.mul_le_mul hc hp), Nat.le_trans hb.2 (Nat.mul_le_mul hc hp)⟩
  | p2 =>
    have hp := Nat.pow_le_pow_right (Nat.succ_pos (Nat.log 2 (m + 2))) hd
    have h2 := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul hc hp)
    exact ⟨Nat.le_trans hb.1 h2, Nat.le_trans hb.2 h2⟩
  | pspace => exact Nat.le_trans hb (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos m) hd))

private theorem bounds_mono_cd_right {Δ : ResourceBound} {c1 c2 d1 d2 m t s : Nat}
    (hb : Δ.Bounds c2 d2 m t s) : Δ.Bounds (max c1 c2) (max d1 d2) m t s := by
  rw [max_comm c1 c2, max_comm d1 d2]; exact bounds_mono_cd_left hb

/-- A `Δ`-computable single constructor `h : Prefix → Prefix` realized by a concrete `ResExpr`
receiving `w` at `var 0`, with operational time and peak space bounded via `Δ.Bounds` on `w.length`. -/
def InConstructorClass (Δ : ResourceBound) (h : Prefix → Prefix) : Prop :=
  ∃ (prog : ResExpr) (c d : Nat),
    ∀ w : Prefix,
      evalVal prog [Val.bits w] = Val.bits (h w) ∧
      Δ.Bounds c d w.length (evalTime prog [Val.bits w]) (evalSpace prog [Val.bits w])

/-- A uniform `Δ`-computable family of constructors `h : Nat → Prefix → Prefix` realized by a single
`ResExpr` receiving `(i, w)` at `(var 0, var 1)`, with operational time and peak space bounded via
`Δ.Bounds` on `i + w.length`. -/
def InFamilyClass (Δ : ResourceBound) (h : Nat → Prefix → Prefix) : Prop :=
  ∃ (prog : ResExpr) (c d : Nat),
    ∀ (i : Nat) (w : Prefix),
      evalVal prog [Val.nat i, Val.bits w] = Val.bits (h i w) ∧
      Δ.Bounds c d (i + w.length)
        (evalTime prog [Val.nat i, Val.bits w]) (evalSpace prog [Val.nat i, Val.bits w])

/-- Monotonicity of `InFamilyClass` from `p` to `p2`. -/
theorem inFamilyClass_p_to_p2 {h : Nat → Prefix → Prefix}
    (hh : InFamilyClass .p h) : InFamilyClass .p2 h := by
  rcases hh with ⟨prog, c, d, heval⟩
  exact ⟨prog, c + d, 1, fun i w => ⟨(heval i w).1, ResourceBound.bounds_p_to_p2 (heval i w).2⟩⟩

/-- Monotonicity of `InFamilyClass` from `p` to `pspace`. -/
theorem inFamilyClass_p_to_pspace {h : Nat → Prefix → Prefix}
    (hh : InFamilyClass .p h) : InFamilyClass .pspace h := by
  rcases hh with ⟨prog, c, d, heval⟩
  exact ⟨prog, c, d, fun i w => ⟨(heval i w).1, ResourceBound.bounds_p_to_pspace (heval i w).2⟩⟩

/-- `InE A`: `A` is decided in `E = DTIME(2^{O(n)})` by a concrete `ResExpr` receiving `x` at `var 0`. -/
def InE (A : CantorSeq) : Prop :=
  ∃ (prog : ResExpr) (c k : Nat),
    ∀ x : Word,
      evalVal prog [Val.bits x] = Val.bool (langOfSeq A x) ∧
      evalTime prog [Val.bits x] ≤ c * 2 ^ (k * x.length)

/-- `InEXP A`: `A` is decided in `EXP = DTIME(2^{n^{O(1)}})` by a concrete `ResExpr` receiving `x`. -/
def InEXP (A : CantorSeq) : Prop :=
  ∃ (prog : ResExpr) (c k : Nat),
    ∀ x : Word,
      evalVal prog [Val.bits x] = Val.bool (langOfSeq A x) ∧
      evalTime prog [Val.bits x] ≤ 2 ^ (c * (x.length + 1) ^ k)

/-- `InESPACE A`: `A` is decided in `ESPACE = DSPACE(2^{O(n)})` by a concrete `ResExpr` receiving `x`. -/
def InESPACE (A : CantorSeq) : Prop :=
  ∃ (prog : ResExpr) (c k : Nat),
    ∀ x : Word,
      evalVal prog [Val.bits x] = Val.bool (langOfSeq A x) ∧
      evalSpace prog [Val.bits x] ≤ c * 2 ^ (k * x.length)

/-- `InPSPACESeq A`: `A : Nat → Bool` is decided in polynomial space `c * (m + 1)^k` in the sequence
index `m` (equivalently `PSPACE` on unary/tally encodings `1^m`). -/
def InPSPACESeq (A : CantorSeq) : Prop :=
  ∃ (prog : ResExpr) (c k : Nat),
    ∀ m : Nat,
      evalVal prog [Val.nat m] = Val.bool (A m) ∧
      evalSpace prog [Val.nat m] ≤ c * (m + 1) ^ k

/-- `InPSPACEBin A`: `A` is decided in `PSPACE = DSPACE(poly(n))` on binary words `x : Word` of
length `n = x.length`. -/
def InPSPACEBin (A : CantorSeq) : Prop :=
  ∃ (prog : ResExpr) (c k : Nat),
    ∀ x : Word,
      evalVal prog [Val.bits x] = Val.bool (langOfSeq A x) ∧
      evalSpace prog [Val.bits x] ≤ c * (x.length + 1) ^ k

/-- `E ⊆ EXP` in the concrete `ResExpr` model. -/
theorem inE_subset_inEXP {A : CantorSeq} (hA : InE A) : InEXP A := by
  rcases hA with ⟨prog, c, k, hrun⟩; refine ⟨prog, c + k, 1, fun x => ?_⟩
  obtain ⟨hv, ht⟩ := hrun x; refine ⟨hv, Nat.le_trans ht ?_⟩
  have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  calc c * 2 ^ (k * x.length)
      ≤ 2 ^ c * 2 ^ (k * x.length) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (c + k * x.length) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((c + k) * (x.length + 1) ^ 1) := by
      rw [Nat.pow_one]; exact Nat.pow_le_pow_right Nat.zero_lt_two (exp_mul_add_le_prod c k x.length)

/-- `InPSPACESeq A → InESPACE A`: polynomial space in index `m = wordToNat x < 2^(|x|+1)`
immediately yields `DSPACE(2^{O(|x|)}) = ESPACE`. -/
theorem inPSPACESeq_to_inESPACE {A : CantorSeq} (hA : InPSPACESeq A) : InESPACE A := by
  rcases hA with ⟨prog, c, k, hrun⟩
  let prog' : ResExpr := .letIn (.wordToNatE (.var 0)) (prog.shift 1 1)
  refine ⟨prog', c * 2 ^ k + 10, k + 1, fun x => ?_⟩
  have hsh := evalExpr_shift prog [Val.nat (wordToNat x)] [Val.bits x] []
  simp only [List.length_singleton, List.singleton_append, List.append_nil] at hsh
  obtain ⟨hval, hsp⟩ := hrun (wordToNat x)
  have hbw := (wordToNat_bounds x).2
  have hwn_le : wordToNat x + 1 ≤ 2 * 2 ^ x.length := by
    rw [Nat.pow_succ, Nat.mul_comm] at hbw; exact Nat.le_of_lt hbw
  have hwn_pow : (wordToNat x + 1) ^ k ≤ 2 ^ k * 2 ^ (k * x.length) := by
    calc (wordToNat x + 1) ^ k ≤ (2 * 2 ^ x.length) ^ k := Nat.pow_le_pow_left hwn_le k
      _ = 2 ^ k * (2 ^ x.length) ^ k := Nat.mul_pow 2 _ k
      _ = 2 ^ k * 2 ^ (k * x.length) := by rw [← Nat.pow_mul, Nat.mul_comm x.length k]
  have hsz := wordToNat_size_le x
  have h1 : evalVal prog' [Val.bits x] = Val.bool (langOfSeq A x) := by
    simpa [prog', evalVal, evalExpr, Val.asBits, langOfSeq] using hsh.1.trans hval
  refine ⟨h1, ?_⟩
  have hsp_let : evalSpace prog' [Val.bits x] ≤ c * (wordToNat x + 1) ^ k + 2 * x.length + 8 := by
    have hsp' : evalSpace (prog.shift 1 1) [Val.nat (wordToNat x), Val.bits x] ≤
        evalSpace prog [Val.nat (wordToNat x)] + (x.length + 1) := by
      simpa only [Val.envBitSize, Val.bitSize, Nat.add_zero] using hsh.2.2
    have hlhs : evalSpace prog' [Val.bits x] =
        max (max (max (x.length + 1) (x.length + 1) + 1)
          (max (x.length + 1) ((wordToNat x).size + 1)) + 1)
          (evalSpace (prog.shift 1 1) [Val.nat (wordToNat x), Val.bits x]) + 1 := rfl
    rw [hlhs]
    have : max (x.length + 1) ((wordToNat x).size + 1) ≤ x.length + 3 :=
      max_le (Nat.le_add_right _ 2) (Nat.succ_le_succ hsz)
    have := Nat.le_trans hsp' (Nat.add_le_add_right hsp _); omega
  have h2pow_x : x.length ≤ 2 ^ ((k + 1) * x.length) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_mul_of_pos_left x.length (Nat.succ_pos k)))
  have hsp_bound : c * (wordToNat x + 1) ^ k ≤ c * 2 ^ k * 2 ^ ((k + 1) * x.length) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (Nat.le_trans hwn_pow (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right x.length (Nat.le_succ k)))))
  exact pspace_to_espace_arith
    (Nat.le_trans hsp_let (Nat.add_le_add_right (Nat.add_le_add_right hsp_bound _) 8))
    h2pow_x Nat.one_le_two_pow

/-! ## Section 3: Resource-Bounded Baire Category Theory (`Δ`-Meager & `Δ`-Comeager) -/

/-- A strict finite-extension constructor `h : Prefix → Prefix` (`∀ w, w ⊊ h w`). -/
structure Constructor where
  fn : Prefix → Prefix
  strict_extends : ∀ w : Prefix, StrictPrefixExtends w (fn w)

/-- A constructor `h` avoids a set `X ⊆ {0, 1}^ω` iff for every finite prefix `w`,
the cylinder `C_{h(w)}` is disjoint from `X`. -/
def Avoids (h : Prefix → Prefix) (X : Set CantorSeq) : Prop :=
  ∀ w : Prefix, ∀ A ∈ X, ¬ Extends (h w) A

/-- `X` is `Δ`-nowhere dense iff there is a `Δ`-computable strict constructor `h` avoiding `X`. -/
def IsNowhereDense (Δ : ResourceBound) (X : Set CantorSeq) : Prop :=
  ∃ h : Constructor, InConstructorClass Δ h.fn ∧ Avoids h.fn X

/-- `X` is `Δ`-meager iff there is a uniform `Δ`-computable sequence of strict constructors
`h : Nat → Prefix → Prefix` and a countable cover `X ⊆ ⋃_i X_i` such that each `h i` avoids `X_i`. -/
def IsMeager (Δ : ResourceBound) (X : Set CantorSeq) : Prop :=
  ∃ (h : Nat → Prefix → Prefix) (Xseq : Nat → Set CantorSeq),
    (∀ i w, StrictPrefixExtends w (h i w)) ∧
    InFamilyClass Δ h ∧
    (∀ A ∈ X, ∃ i : Nat, A ∈ Xseq i) ∧
    (∀ i : Nat, Avoids (h i) (Xseq i))

/-- `X` is `Δ`-comeager iff its complement `Xᶜ` is `Δ`-meager. -/
def IsComeager (Δ : ResourceBound) (X : Set CantorSeq) : Prop := IsMeager Δ Xᶜ

/-- Downward closure: every subset of a `Δ`-meager set is `Δ`-meager. -/
theorem isMeager_subset {Δ : ResourceBound} {X Y : Set CantorSeq}
    (hXY : X ⊆ Y) (hY : IsMeager Δ Y) : IsMeager Δ X := by
  rcases hY with ⟨h, Xseq, hstrict, hfam, hcov, havoid⟩
  exact ⟨h, Xseq, hstrict, hfam, fun A hA => hcov A (hXY hA), havoid⟩

/-- Monotonicity of `IsMeager` from `p` to `p2`. -/
theorem isMeager_p_to_p2 {X : Set CantorSeq} (hX : IsMeager .p X) : IsMeager .p2 X := by
  rcases hX with ⟨h, Xseq, hstrict, hfam, hcov, havoid⟩
  exact ⟨h, Xseq, hstrict, inFamilyClass_p_to_p2 hfam, hcov, havoid⟩

/-- Monotonicity of `IsMeager` from `p` to `pspace`. -/
theorem isMeager_p_to_pspace {X : Set CantorSeq} (hX : IsMeager .p X) : IsMeager .pspace X := by
  rcases hX with ⟨h, Xseq, hstrict, hfam, hcov, havoid⟩
  exact ⟨h, Xseq, hstrict, inFamilyClass_p_to_pspace hfam, hcov, havoid⟩

/-- Every `Δ`-nowhere dense set is `Δ`-meager. -/
theorem isNowhereDense_imp_isMeager {Δ : ResourceBound} {X : Set CantorSeq}
    (hX : IsNowhereDense Δ X) : IsMeager Δ X := by
  rcases hX with ⟨h, ⟨prog, c, d, heval⟩, havoid⟩
  let prog' : ResExpr := prog.shift 0 1
  obtain ⟨c', d', hadd⟩ := ResourceBound.bounds_add_linear Δ c d 1 1
  refine ⟨fun _ w => h.fn w, fun _ => X, fun _ w => h.strict_extends w,
    ⟨prog', c', d', fun i w => ?_⟩, fun A hA => ⟨0, hA⟩, fun _ => havoid⟩
  have hsh := evalExpr_shift prog [] [Val.nat i] [Val.bits w]
  simp only [List.length_nil, List.length_singleton, List.nil_append, List.singleton_append,
    Val.envBitSize, Val.bitSize, Nat.add_zero] at hsh
  obtain ⟨hv, hb⟩ := heval w
  have hb_mono := ResourceBound.bounds_mono_m (Nat.le_add_left w.length i) hb
  have hsz_le : i.size + 1 ≤ 1 * (i + w.length + 1) + 1 := by
    rw [Nat.one_mul]; exact Nat.succ_le_succ (Nat.le_trans (nat_size_le_self i)
      (Nat.le_trans (Nat.le_add_right i w.length) (Nat.le_succ _)))
  have hcomb := hadd (i + w.length) (evalTime prog [Val.bits w]) (evalSpace prog [Val.bits w])
    0 (i.size + 1) hb_mono (Nat.zero_le _) hsz_le
  refine ⟨by simpa [prog'] using hsh.1.trans hv, ?_⟩
  have ht_eq : evalTime prog' [Val.nat i, Val.bits w] ≤ evalTime prog [Val.bits w] + 0 := by
    simpa [prog'] using Nat.le_of_eq hsh.2.1
  have hs_le : evalSpace prog' [Val.nat i, Val.bits w] ≤ evalSpace prog [Val.bits w] + (i.size + 1) := by
    simpa [prog'] using hsh.2.2
  exact ResourceBound.bounds_mono_ts ht_eq hs_le hcomb

private theorem nat_size_add4_sq_le (n : Nat) : (n.size + 4) * (n.size + 4) ≤ 10 * n + 33 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h16 : n < 16
    · by_cases h4 : n < 4
      · cases n with
        | zero => decide
        | succ k =>
          have hs : (k + 1).size ≤ 2 := Nat.size_le.mpr h4
          have hm := Nat.mul_le_mul (Nat.add_le_add_right hs 4) (Nat.add_le_add_right hs 4)
          omega
      · have hs : n.size ≤ 4 := Nat.size_le.mpr h16
        have hm := Nat.mul_le_mul (Nat.add_le_add_right hs 4) (Nat.add_le_add_right hs 4)
        omega
    · let m := n / 2
      have hmn : m < n := Nat.div_lt_self (by omega) Nat.one_lt_two
      have him := ih m hmn
      have hsz_step : n.size ≤ m.size + 1 := by
        apply Nat.size_le.mpr; rw [Nat.pow_succ, Nat.mul_comm]
        have hm_lt : m < 2 ^ m.size := Nat.lt_size_self m; omega
      have hsz_self := nat_size_le_self m
      have hsq : (m.size + 5) * (m.size + 5) = (m.size + 4) * (m.size + 4) + (2 * m.size + 9) := by
        rw [show m.size + 5 = m.size + 4 + 1 from rfl, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hmul : (n.size + 4) * (n.size + 4) ≤ (m.size + 5) * (m.size + 5) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega

private theorem isMeager_union_branch_bound
    {Δ : ResourceBound} {cMax dMax c' d' i : Nat} {w : Prefix} {pk prog : ResExpr}
    (hadd : ∀ m t s dt ds : Nat, Δ.Bounds cMax dMax m t s →
      dt ≤ 24 * (m + 1) + 100 → ds ≤ 24 * (m + 1) + 100 → Δ.Bounds c' d' m (t + dt) (s + ds))
    (hmono : Δ.Bounds cMax dMax (i + w.length)
      (evalTime pk [Val.nat (i / 2), Val.bits w]) (evalSpace pk [Val.nat (i / 2), Val.bits w]))
    (ht_le : evalTime prog [Val.nat i, Val.bits w] ≤
      evalTime pk [Val.nat (i / 2), Val.bits w] + (24 * (i + w.length + 1) + 100))
    (hs_le : evalSpace prog [Val.nat i, Val.bits w] ≤
      evalSpace pk [Val.nat (i / 2), Val.bits w] + (24 * (i + w.length + 1) + 100)) :
    Δ.Bounds c' d' (i + w.length)
      (evalTime prog [Val.nat i, Val.bits w]) (evalSpace prog [Val.nat i, Val.bits w]) :=
  ResourceBound.bounds_mono_ts ht_le hs_le
    (hadd (i + w.length) _ _ _ _ hmono (Nat.le_refl _) (Nat.le_refl _))

private theorem isMeager_union_preamble (i : Nat) (w : Prefix) :
    let env0 : List Val := [Val.nat i, Val.bits w]
    let env1 : List Val := [Val.nat (i / 2), Val.nat i, Val.bits w]
    let eDiv : ResExpr := .div (.var 0) (.constNat 2)
    let eMod : ResExpr := .eqNat (.mod (.var 1) (.constNat 2)) (.constNat 0)
    (evalExpr eDiv env0).1 = Val.nat (i / 2) ∧ (evalExpr eDiv env0).2.1 ≤ 11 * i + 45 ∧
    (evalExpr eDiv env0).2.2 ≤ 2 * i + w.length + 12 ∧ (evalExpr eMod env1).1 = Val.bool (i % 2 == 0) ∧
    (evalExpr eMod env1).2.1 ≤ 12 * i + 50 ∧ (evalExpr eMod env1).2.2 ≤ 3 * i + w.length + 16 := by
  have hsz_i := nat_size_le_self i
  have hsz_q : (i / 2).size ≤ i := Nat.le_trans (nat_size_le_self _) (Nat.div_le_self _ _)
  have hsz_2 : (2 : Nat).size = 2 := by decide
  have hsz_0 : (0 : Nat).size = 0 := by decide
  have hsz_mod : (i % 2).size ≤ 1 := by
    rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;> simp [hm]
  have hsz_sq2 : (i.size + 1 + (2 + 1)) * (i.size + 1 + (2 + 1)) ≤ 10 * i + 33 := by
    simpa only [show i.size + 1 + (2 + 1) = i.size + 4 by omega] using nat_size_add4_sq_le i
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · simp only [evalExpr, Val.bitSize, Val.asNat, List.getD_cons_zero, hsz_2]; omega
  · simp only [evalExpr, Val.bitSize, Val.envBitSize, Val.asNat, List.getD_cons_zero, Nat.add_zero, hsz_2]
    omega
  · simp only [evalExpr, Val.bitSize, Val.asNat, List.getD_cons_zero, List.getD_cons_succ, hsz_2, hsz_0]
    omega
  · simp only [evalExpr, Val.bitSize, Val.envBitSize, Val.asNat, List.getD_cons_zero,
      List.getD_cons_succ, Nat.add_zero, hsz_2, hsz_0]; omega

/-- Finite union closure: the union of two `Δ`-meager sets is `Δ`-meager (by interleaving
even and odd indices in a single uniform `ResExpr` program). -/
theorem isMeager_union {Δ : ResourceBound} {X Y : Set CantorSeq}
    (hX : IsMeager Δ X) (hY : IsMeager Δ Y) : IsMeager Δ (X ∪ Y) := by
  rcases hX with ⟨h1, X1, hs1, ⟨p1, c1, d1, he1⟩, hcov1, hav1⟩
  rcases hY with ⟨h2, X2, hs2, ⟨p2, c2, d2, he2⟩, hcov2, hav2⟩
  let h : Nat → Prefix → Prefix := fun i w => if i % 2 = 0 then h1 (i / 2) w else h2 (i / 2) w
  let Z : Nat → Set CantorSeq := fun i => if i % 2 = 0 then X1 (i / 2) else X2 (i / 2)
  let eDiv : ResExpr := .div (.var 0) (.constNat 2)
  let eMod : ResExpr := .eqNat (.mod (.var 1) (.constNat 2)) (.constNat 0)
  let prog : ResExpr := .letIn eDiv (.ite eMod (p1.shift 1 1) (p2.shift 1 1))
  let cMax := max c1 c2; let dMax := max d1 d2
  obtain ⟨c', d', hadd⟩ := ResourceBound.bounds_add_linear Δ cMax dMax 24 100
  refine ⟨h, Z, ?_, ⟨prog, c', d', fun i w => ?_⟩, ?_, ?_⟩
  · intro i w; dsimp only [h]; split_ifs
    · exact hs1 _ _
    · exact hs2 _ _
  · have hsh1 := evalExpr_shift p1 [Val.nat (i / 2)] [Val.nat i] [Val.bits w]
    have hsh2 := evalExpr_shift p2 [Val.nat (i / 2)] [Val.nat i] [Val.bits w]
    simp [Val.envBitSize, Val.bitSize] at hsh1 hsh2
    obtain ⟨hv1, hb1⟩ := he1 (i / 2) w; obtain ⟨hv2, hb2⟩ := he2 (i / 2) w
    have hsz_i := nat_size_le_self i
    have hmono1 := bounds_mono_cd_left (c2 := c2) (d2 := d2)
      (ResourceBound.bounds_mono_m (m' := i + w.length) (by omega) hb1)
    have hmono2 := bounds_mono_cd_right (c1 := c1) (d1 := d1)
      (ResourceBound.bounds_mono_m (m' := i + w.length) (by omega) hb2)
    obtain ⟨hdiv_v, hdiv_t, hdiv_s, hmod_v, hmod_t, hmod_s⟩ := isMeager_union_preamble i w
    let env0 : List Val := [Val.nat i, Val.bits w]
    let env1 : List Val := [Val.nat (i / 2), Val.nat i, Val.bits w]
    by_cases hmod : i % 2 = 0
    · have hcond : (evalExpr eMod env1).1.asBool = true := by
        dsimp only [eMod, env1]; simp [hmod_v, Val.asBool, hmod]
      have hstep_eq := evalExpr_letIn_ite_true hdiv_v hcond (t := p1.shift 1 1) (e := p2.shift 1 1)
      refine ⟨?_, isMeager_union_branch_bound hadd hmono1 ?_ ?_⟩
      · change (evalExpr prog env0).1 = _; rw [hstep_eq]; dsimp only
        simp only [h, hmod, ↓reduceIte]; exact hsh1.1.trans hv1
      · change (evalExpr prog env0).2.1 ≤ _; rw [hstep_eq]
        have ht1 : (evalExpr (p1.shift 1 1) env1).2.1 = evalTime p1 [Val.nat (i / 2), Val.bits w] := hsh1.2.1
        dsimp only [eDiv, eMod, env0, env1] at *; omega
      · change (evalExpr prog env0).2.2 ≤ _; rw [hstep_eq]
        have hs1' : (evalExpr (p1.shift 1 1) env1).2.2 ≤ evalSpace p1 [Val.nat (i / 2), Val.bits w] + (i.size + 1) :=
          hsh1.2.2
        dsimp only [eDiv, eMod, env0, env1] at *; omega
    · have hbeq : (i % 2 == 0) = false := beq_false_of_ne hmod
      have hcond : (evalExpr eMod env1).1.asBool = false := by
        dsimp only [eMod, env1]; simp [hmod_v, Val.asBool, hbeq]
      have hstep_eq := evalExpr_letIn_ite_false hdiv_v hcond (t := p1.shift 1 1) (e := p2.shift 1 1)
      refine ⟨?_, isMeager_union_branch_bound hadd hmono2 ?_ ?_⟩
      · change (evalExpr prog env0).1 = _; rw [hstep_eq]; dsimp only
        simp only [h, hmod, ↓reduceIte]; exact hsh2.1.trans hv2
      · change (evalExpr prog env0).2.1 ≤ _; rw [hstep_eq]
        have ht2 : (evalExpr (p2.shift 1 1) env1).2.1 = evalTime p2 [Val.nat (i / 2), Val.bits w] := hsh2.2.1
        dsimp only [eDiv, eMod, env0, env1] at *; omega
      · change (evalExpr prog env0).2.2 ≤ _; rw [hstep_eq]
        have hs2' : (evalExpr (p2.shift 1 1) env1).2.2 ≤ evalSpace p2 [Val.nat (i / 2), Val.bits w] + (i.size + 1) :=
          hsh2.2.2
        dsimp only [eDiv, eMod, env0, env1] at *; omega
  · rintro A (hA | hA)
    · obtain ⟨i, hi⟩ := hcov1 A hA
      exact ⟨2 * i, by simp [Z, Nat.mul_mod_right, Nat.mul_div_right i Nat.zero_lt_two, hi]⟩
    · obtain ⟨i, hi⟩ := hcov2 A hA
      have hdm := mul_two_add_div_mod i 1 Nat.one_lt_two
      exact ⟨2 * i + 1, by simp [Z, hdm.1, hdm.2, hi]⟩
  · intro i; dsimp only [h, Z]; split_ifs
    · exact hav1 (i / 2)
    · exact hav2 (i / 2)

/-! ## Section 4: Flagship Theorem 1 — Resource-Bounded Baire Category Theorem -/

/-- Iterative diagonal prefix sequence `w_0 = []`, `w_{k+1} = h k w_k`. -/
def diagPrefix (h : Nat → Prefix → Prefix) : Nat → Prefix
  | 0 => []
  | k + 1 => h k (diagPrefix h k)

/-- Each stage strictly extends the previous stage, so `k ≤ (diagPrefix h k).length`. -/
theorem diagPrefix_length_ge (h : Nat → Prefix → Prefix)
    (hstrict : ∀ k w, StrictPrefixExtends w (h k w)) : ∀ k : Nat, k ≤ (diagPrefix h k).length
  | 0 => by have _ := @diagPrefix.eq_def; exact Nat.le_refl 0
  | k + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (diagPrefix_length_ge h hstrict k)
      (hstrict k (diagPrefix h k)).2)

/-- Monotonicity of `diagPrefix` under `PrefixExtends`. -/
theorem diagPrefix_prefixExtends (h : Nat → Prefix → Prefix)
    (hstrict : ∀ k w, StrictPrefixExtends w (h k w)) :
    ∀ {k l : Nat}, k ≤ l → PrefixExtends (diagPrefix h k) (diagPrefix h l)
  | k, l, hkl => by
    induction l, hkl using Nat.le_induction with
    | base => exact prefixExtends_refl _
    | succ m _ ih => exact ih.trans (hstrict m (diagPrefix h m)).1

/-- Limit sequence `A_diag ∈ {0, 1}^ω` of the iterative diagonalization `w_{k+1} = h_k(w_k)`. -/
def diagSeq (h : Nat → Prefix → Prefix) : CantorSeq :=
  fun m => (diagPrefix h (m + 1)).getD m false

/-- `diagPrefix h k` agrees with `diagSeq h` at every bit `i < (diagPrefix h k).length`. -/
theorem diagSeq_extends_diagPrefix (h : Nat → Prefix → Prefix)
    (hstrict : ∀ k w, StrictPrefixExtends w (h k w)) (k : Nat) :
    Extends (diagPrefix h k) (diagSeq h) := by
  intro i hi; unfold diagSeq
  have hlen_i : i < (diagPrefix h (i + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (diagPrefix_length_ge h hstrict (i + 1))
  rw [List.getD_eq_getElem _ _ hlen_i]
  by_cases hle : i + 1 ≤ k
  · obtain ⟨t, ht⟩ := diagPrefix_prefixExtends h hstrict hle
    have hget : (diagPrefix h k)[i] = (diagPrefix h (i + 1) ++ t)[i]'(by rw [ht]; exact hi) := by
      simp [ht]
    rw [hget, List.getElem_append_left hlen_i]
  · obtain ⟨t, ht⟩ := diagPrefix_prefixExtends h hstrict (Nat.le_of_not_ge hle)
    have hget : (diagPrefix h (i + 1))[i] = (diagPrefix h k ++ t)[i]'(by rw [ht]; exact hlen_i) := by
      simp [ht]
    rw [hget, List.getElem_append_left hi]

/-- Early-stopping `ResExpr` program for `diagSeq h` on binary input `x : Word` at `var 0`:
computes `m = wordToNat x`, runs `w_{k+1} = h k w_k` for at most `m + 1` steps while `|w_k| ≤ m`,
and reads bit `m`. -/
def iterConstrProg (hProg : ResExpr) : ResExpr :=
  .letIn (.wordToNatE (.var 0))
    (.bitAt (.whileLenLe (.add (.var 0) (.constNat 1)) (.var 0) (.constBits []) (hProg.shift 2 2))
      (.var 0))

/-- Early-stopping `ResExpr` program for `diagSeq h` directly on sequence index `m : Nat` at `var 0`. -/
def iterConstrSeqProg (hProg : ResExpr) : ResExpr :=
  .bitAt (.whileLenLe (.add (.var 0) (.constNat 1)) (.var 0) (.constBits []) (hProg.shift 2 1))
    (.var 0)

/-- Correctness and exact resource invariant for `iterWhileLenLe` running `h` starting from stage `k`. -/
private theorem iterWhileLenLe_diag_spec
    (h : Nat → Prefix → Prefix)
    (hstrict : ∀ k w, StrictPrefixExtends w (h k w))
    (step : Nat → Val → Val × Nat × Nat) (m Tmax Smax : Nat)
    (hstep : ∀ k w, k ≤ m → w.length ≤ m →
      (step k (Val.bits w)).1 = Val.bits (h k w) ∧ (step k (Val.bits w)).2.1 ≤ Tmax ∧
      (step k (Val.bits w)).2.2 ≤ Smax ∧ (h k w).length + 1 ≤ Smax) :
    ∀ (rem k tAcc sAcc : Nat), k + rem = m + 1 → sAcc ≤ Smax →
      (∃ k' : Nat, k ≤ k' ∧ k' ≤ m + 1 ∧
        (iterWhileLenLe step m rem k (Val.bits (diagPrefix h k)) tAcc sAcc).1 = Val.bits (diagPrefix h k') ∧
        m < (diagPrefix h k').length) ∧
      (iterWhileLenLe step m rem k (Val.bits (diagPrefix h k)) tAcc sAcc).2.1 ≤ tAcc + rem * (Tmax + 1) + 1 ∧
      (iterWhileLenLe step m rem k (Val.bits (diagPrefix h k)) tAcc sAcc).2.2 ≤
        max Smax ((diagPrefix h k).length + 1)
  | 0, k, tAcc, sAcc, hsum, hs => by
    have hk : k = m + 1 := by omega
    have hlen : m < (diagPrefix h k).length := by have := diagPrefix_length_ge h hstrict k; omega
    simp only [iterWhileLenLe, Val.bitSize, Nat.zero_mul, Nat.add_zero]
    exact ⟨⟨k, Nat.le_refl _, by omega, rfl, hlen⟩, Nat.le_refl _, max_le_max hs (Nat.le_refl _)⟩
  | rem + 1, k, tAcc, sAcc, hsum, hs => by
    simp only [iterWhileLenLe, Val.asBits]
    by_cases hle : (diagPrefix h k).length ≤ m
    · simp only [hle, ↓reduceIte]
      have hk_le : k ≤ m := by omega
      obtain ⟨hv, ht, hsp, hout⟩ := hstep k (diagPrefix h k) hk_le hle; rw [hv]
      have hs' : max sAcc (max (step k (Val.bits (diagPrefix h k))).2.2
          (Val.bits (h k (diagPrefix h k))).bitSize) ≤ Smax := by
        simp only [Val.bitSize]; exact max_le hs (max_le hsp hout)
      have hrec := iterWhileLenLe_diag_spec h hstrict step m Tmax Smax hstep rem (k + 1)
        (tAcc + (step k (Val.bits (diagPrefix h k))).2.1 + 1)
        (max sAcc (max (step k (Val.bits (diagPrefix h k))).2.2
          (Val.bits (h k (diagPrefix h k))).bitSize)) (by omega) hs'
      obtain ⟨⟨k', hk1, hk2, hval, hmlt⟩, htime, hspace⟩ := hrec
      dsimp only [diagPrefix] at hval htime hspace
      refine ⟨⟨k', Nat.le_of_succ_le hk1, hk2, hval, hmlt⟩, ?_, ?_⟩
      · have : (rem + 1) * (Tmax + 1) = rem * (Tmax + 1) + (Tmax + 1) := Nat.succ_mul rem _
        omega
      · exact Nat.le_trans hspace (max_le (le_max_left Smax _) (Nat.le_trans hout (le_max_left Smax _)))
    · simp only [hle, ↓reduceIte, Val.bitSize]
      exact ⟨⟨k, Nat.le_refl _, by omega, rfl, Nat.lt_of_not_ge hle⟩,
        by omega, max_le_max hs (Nat.le_refl _)⟩

private theorem iterConstrProg_diag_eval
    (h : Nat → Prefix → Prefix) (hstrict : ∀ i w, StrictPrefixExtends w (h i w))
    (hProg : ResExpr) (x : Word) (Tmax Smax : Nat)
    (hstep : ∀ k w, k ≤ wordToNat x → w.length ≤ wordToNat x →
      (evalExpr (hProg.shift 2 2) [Val.nat k, Val.bits w, Val.nat (wordToNat x), Val.bits x]).1 = Val.bits (h k w) ∧
      (evalExpr (hProg.shift 2 2) [Val.nat k, Val.bits w, Val.nat (wordToNat x), Val.bits x]).2.1 ≤ Tmax ∧
      (evalExpr (hProg.shift 2 2) [Val.nat k, Val.bits w, Val.nat (wordToNat x), Val.bits x]).2.2 ≤ Smax ∧
      (h k w).length + 1 ≤ Smax)
    (hS0 : (wordToNat x).size + x.length + 20 ≤ Smax) :
    evalVal (iterConstrProg hProg) [Val.bits x] = Val.bool (langOfSeq (diagSeq h) x) ∧
    evalTime (iterConstrProg hProg) [Val.bits x] ≤
      (wordToNat x + 1) * (Tmax + 1) + Smax + 6 * (wordToNat x).size + 4 * x.length + 25 := by
  set m := wordToNat x
  let env1 : List Val := [Val.nat m, Val.bits x]
  let t0 : Nat := (evalExpr (.add (.var 0) (.constNat 1)) env1).2.1 +
    (evalExpr (.var 0) env1).2.1 + (evalExpr (.constBits []) env1).2.1 + 1
  let s0 : Nat := max (evalExpr (.add (.var 0) (.constNat 1)) env1).2.2
    (max (evalExpr (.var 0) env1).2.2 (evalExpr (.constBits []) env1).2.2)
  have hsz1 : (1 : Nat).size = 1 := by decide
  have hsz_m1 : (m + 1).size ≤ m.size + 1 := succ_size_le m
  have hs0_le : s0 ≤ Smax := by
    dsimp only [s0, env1]
    simp only [evalExpr, Val.envBitSize, Val.bitSize, Val.asNat, List.getD_cons_zero,
      List.length_nil, Nat.add_zero, hsz1]; omega
  have ht0_le : t0 ≤ 3 * m.size + 12 := by
    dsimp only [t0, env1]
    simp only [evalExpr, Val.bitSize, Val.asNat, List.getD_cons_zero, List.length_nil, hsz1]; omega
  let stepFn := fun k acc => evalExpr (hProg.shift 2 2) [Val.nat k, acc, Val.nat m, Val.bits x]
  have hiter := iterWhileLenLe_diag_spec h hstrict stepFn m Tmax Smax hstep (m + 1) 0 t0 s0 (Nat.zero_add _) hs0_le
  obtain ⟨⟨k', _, _, hval_w, hm_lt⟩, htime_w, hspace_w⟩ := hiter
  dsimp only [diagPrefix, List.length_nil] at hval_w htime_w hspace_w
  let wExpr : ResExpr :=
    .whileLenLe (.add (.var 0) (.constNat 1)) (.var 0) (.constBits []) (hProg.shift 2 2)
  have hwhile_eq : evalExpr wExpr env1 =
      let r := iterWhileLenLe stepFn m (m + 1) 0 (Val.bits []) t0 s0
      (r.1, r.2.1, max r.2.2 (Val.envBitSize env1) + 1) := by
    simp only [wExpr, stepFn, evalExpr, env1, t0, s0, Val.asNat, List.getD_cons_zero]
  have hbit_eq : (diagPrefix h k').getD m false = langOfSeq (diagSeq h) x := by
    rw [List.getD_eq_getElem _ _ hm_lt]; exact (diagSeq_extends_diagPrefix h hstrict k' m hm_lt).symm
  have hval_res : evalVal (iterConstrProg hProg) [Val.bits x] = Val.bool (langOfSeq (diagSeq h) x) := by
    change Val.bool ((evalExpr wExpr env1).1.asBits.getD m false) = _
    rw [hwhile_eq]; dsimp only; rw [hval_w]; simp only [Val.asBits, hbit_eq]
  refine ⟨hval_res, ?_⟩
  have hlen_k' : (diagPrefix h k').length + 1 ≤ max Smax 1 := by
    have h1 := iterWhileLenLe_bitSize_le stepFn m (m + 1) 0 (Val.bits []) t0 s0
    rw [hval_w] at h1; simp only [Val.bitSize] at h1; omega
  change (evalExpr (.wordToNatE (.var 0)) [Val.bits x]).2.1 +
      ((evalExpr wExpr env1).2.1 + (evalExpr (.var 0) env1).2.1 +
        (evalExpr wExpr env1).1.asBits.length + 1) + 1 ≤ _
  rw [hwhile_eq]; dsimp only; rw [hval_w]
  simp only [evalExpr, env1, Val.asBits, Val.bitSize, List.getD_cons_zero]; omega

private theorem iterConstrProg_diag_eval_ts
    (h : Nat → Prefix → Prefix) (hstrict : ∀ i w, StrictPrefixExtends w (h i w))
    (hProg : ResExpr) (x : Word) (Tmax B : Nat)
    (heval : ∀ k w, k ≤ wordToNat x → w.length ≤ wordToNat x →
      evalVal hProg [Val.nat k, Val.bits w] = Val.bits (h k w) ∧
      evalTime hProg [Val.nat k, Val.bits w] ≤ Tmax ∧
      evalSpace hProg [Val.nat k, Val.bits w] ≤ B) :
    let m := wordToNat x
    let Smax := B + (m.size + x.length + 4) + 16
    evalVal (iterConstrProg hProg) [Val.bits x] = Val.bool (langOfSeq (diagSeq h) x) ∧
    evalTime (iterConstrProg hProg) [Val.bits x] ≤ (m + 1) * (Tmax + 1) + Smax + 6 * m.size + 4 * x.length + 25 := by
  set m := wordToNat x
  let Smax := B + (m.size + x.length + 4) + 16
  have hstep : ∀ k w, k ≤ m → w.length ≤ m →
      (evalExpr (hProg.shift 2 2) [Val.nat k, Val.bits w, Val.nat m, Val.bits x]).1 = Val.bits (h k w) ∧
      (evalExpr (hProg.shift 2 2) [Val.nat k, Val.bits w, Val.nat m, Val.bits x]).2.1 ≤ Tmax ∧
      (evalExpr (hProg.shift 2 2) [Val.nat k, Val.bits w, Val.nat m, Val.bits x]).2.2 ≤ Smax ∧
      (h k w).length + 1 ≤ Smax := fun k w hk hw => by
    have hsh := evalExpr_shift hProg [Val.nat k, Val.bits w] [Val.nat m, Val.bits x] []
    simp [Val.envBitSize, Val.bitSize] at hsh
    obtain ⟨hv, ht, hs⟩ := heval k w hk hw
    have hout : (h k w).length + 1 ≤ evalSpace hProg [Val.nat k, Val.bits w] := by
      have h1 := evalVal_bitSize_le_evalSpace hProg [Val.nat k, Val.bits w]; rw [hv] at h1; exact h1
    exact ⟨hsh.1.trans hv, by simpa [evalTime] using hsh.2.1.trans_le ht,
      by change evalSpace (hProg.shift 2 2) _ ≤ Smax; dsimp only [Smax]; have := hsh.2.2; omega,
      by dsimp only [Smax]; omega⟩
  have hS0 : m.size + x.length + 20 ≤ Smax := by
    dsimp only [Smax]; rw [Nat.add_assoc]; exact Nat.le_add_left _ _
  exact iterConstrProg_diag_eval h hstrict hProg x Tmax Smax hstep hS0

/-- Helper: `diagSeq h ∈ E` for every uniform `p`-computable strict constructor family `h`. -/
private theorem diagSeq_inE
    (h : Nat → Prefix → Prefix) (hstrict : ∀ i w, StrictPrefixExtends w (h i w))
    (hProg : ResExpr) (c d : Nat)
    (heval : ∀ i w, evalVal hProg [Val.nat i, Val.bits w] = Val.bits (h i w) ∧
      ResourceBound.p.Bounds c d (i + w.length)
        (evalTime hProg [Val.nat i, Val.bits w]) (evalSpace hProg [Val.nat i, Val.bits w])) :
    InE (diagSeq h) := by
  refine ⟨iterConstrProg hProg, 6 * (c + 2) * 4 ^ d + 80, d + 2, fun x => ?_⟩
  set m := wordToNat x
  have hbw := (wordToNat_bounds x).2
  have hpow_pos : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hm_le : m + 1 ≤ 2 * 2 ^ x.length := by
    rw [Nat.pow_succ, Nat.mul_comm] at hbw; exact Nat.le_of_lt hbw
  have h2m1_le : 2 * m + 1 ≤ 4 * 2 ^ x.length := by omega
  have hsz_m : m.size ≤ x.length + 2 := wordToNat_size_le x
  have hx_le : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
  let Tmax := c * (2 * m + 1) ^ d
  let Smax := Tmax + (m.size + x.length + 4) + 16
  obtain ⟨hval_res, ht_all⟩ := iterConstrProg_diag_eval_ts h hstrict hProg x Tmax Tmax (fun k w hk hw => by
    obtain ⟨hv, hb⟩ := heval k w
    have hbm := ResourceBound.bounds_mono_m (m' := 2 * m) (by omega) hb
    exact ⟨hv, hbm.1, hbm.2⟩)
  refine ⟨hval_res, Nat.le_trans ht_all ?_⟩
  have hpow_d : (2 * m + 1) ^ d ≤ 4 ^ d * 2 ^ (d * x.length) := by
    calc (2 * m + 1) ^ d ≤ (4 * 2 ^ x.length) ^ d := Nat.pow_le_pow_left h2m1_le d
      _ = 4 ^ d * (2 ^ x.length) ^ d := Nat.mul_pow 4 _ d
      _ = 4 ^ d * 2 ^ (d * x.length) := by rw [← Nat.pow_mul, Nat.mul_comm x.length d]
  have hpow_big : 2 ^ ((d + 2) * x.length) = 2 ^ (d * x.length) * 2 ^ x.length * 2 ^ x.length := by
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_mul, Nat.two_mul, Nat.add_assoc]
  have h1_le_d : 1 ≤ 2 ^ (d * x.length) := Nat.one_le_two_pow
  have hTmax_le : Tmax ≤ c * 4 ^ d * 2 ^ (d * x.length) := by
    dsimp only [Tmax]
    calc c * (2 * m + 1) ^ d ≤ c * (4 ^ d * 2 ^ (d * x.length)) := Nat.mul_le_mul_left c hpow_d
      _ = c * 4 ^ d * 2 ^ (d * x.length) := (Nat.mul_assoc _ _ _).symm
  have hmul_le : (m + 1) * (Tmax + 1) ≤ (2 * 2 ^ x.length) * (c * 4 ^ d * 2 ^ (d * x.length) + 1) :=
    Nat.mul_le_mul hm_le (Nat.succ_le_succ hTmax_le)
  set P := 2 ^ (d * x.length) * 2 ^ x.length * 2 ^ x.length
  have hterm1 : (2 * 2 ^ x.length) * (c * 4 ^ d * 2 ^ (d * x.length) + 1) ≤ 2 * (c + 1) * 4 ^ d * P := by
    have hprod1 : c * 4 ^ d * 2 ^ (d * x.length) + 1 ≤ (c + 1) * 4 ^ d * 2 ^ (d * x.length) := by
      have h14 := Nat.mul_pos (Nat.one_le_pow d 4 (Nat.succ_pos 3)) h1_le_d
      rw [Nat.add_mul c 1 (4 ^ d), Nat.one_mul, Nat.add_mul (c * 4 ^ d) (4 ^ d) (2 ^ (d * x.length))]
      exact Nat.add_le_add_left h14 _
    have hprod2 : 2 * 2 ^ x.length * ((c + 1) * 4 ^ d * 2 ^ (d * x.length)) =
        2 * (c + 1) * 4 ^ d * (2 ^ (d * x.length) * 2 ^ x.length) := by ac_rfl
    exact Nat.le_trans (Nat.mul_le_mul_left _ hprod1)
      (hprod2 ▸ Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hpow_pos))
  have hc4 : c * 4 ^ d * 2 ^ (d * x.length) ≤ c * 4 ^ d * P :=
    Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_right _ hpow_pos) (Nat.le_mul_of_pos_right _ hpow_pos))
  have hSmax_tail : Smax + 6 * m.size + 4 * x.length + 25 ≤ c * 4 ^ d * P + 80 * P := by
    have hS1 : Smax ≤ c * 4 ^ d * P + 2 * x.length + 22 := by
      dsimp only [Smax]; have := Nat.le_trans hTmax_le hc4; omega
    have h12 := Nat.mul_le_mul_left 12 (Nat.le_trans hx_le
      (Nat.le_trans (Nat.le_mul_of_pos_left _ h1_le_d) (Nat.le_mul_of_pos_right _ hpow_pos)))
    have h59 := Nat.le_mul_of_pos_right 59 (Nat.mul_pos (Nat.mul_pos h1_le_d hpow_pos) hpow_pos)
    have h80 : 12 * P + 59 * P ≤ 80 * P := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right P (by omega)
    omega
  have h3 : 2 * (c + 1) * 4 ^ d * P + (c * 4 ^ d * P + 80 * P) ≤ (6 * (c + 2) * 4 ^ d + 80) * P := by
    have h4 : 2 * (c + 1) * 4 ^ d * P + c * 4 ^ d * P ≤ 6 * (c + 2) * 4 ^ d * P := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right _ (by omega))
    rw [← Nat.add_assoc, Nat.add_mul]; exact Nat.add_le_add_right h4 _
  rw [hpow_big]
  have htot := Nat.add_le_add (Nat.le_trans hmul_le hterm1) hSmax_tail
  dsimp only [Smax, m] at htot ⊢; simp only [Nat.add_assoc] at htot ⊢
  exact Nat.le_trans htot h3

/-- Helper: `diagSeq h ∈ EXP` for every uniform `p_2`-computable strict constructor family `h`. -/
private theorem diagSeq_inEXP
    (h : Nat → Prefix → Prefix) (hstrict : ∀ i w, StrictPrefixExtends w (h i w))
    (hProg : ResExpr) (c d : Nat)
    (heval : ∀ i w, evalVal hProg [Val.nat i, Val.bits w] = Val.bits (h i w) ∧
      ResourceBound.p2.Bounds c d (i + w.length)
        (evalTime hProg [Val.nat i, Val.bits w]) (evalSpace hProg [Val.nat i, Val.bits w])) :
    InEXP (diagSeq h) := by
  refine ⟨iterConstrProg hProg, c * 4 ^ d + 12, d + 1, fun x => ?_⟩
  set m := wordToNat x
  have hbw := (wordToNat_bounds x).2
  have hpow_pos : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hm_le : m + 1 ≤ 2 * 2 ^ x.length := by
    rw [Nat.pow_succ, Nat.mul_comm] at hbw; exact Nat.le_of_lt hbw
  have hlog_2m : Nat.log 2 (2 * m + 2) + 1 ≤ 4 * (x.length + 1) := by
    have hlt : 2 * m + 2 < 2 ^ (x.length + 3) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    have hlog := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega : 2 * m + 2 ≠ 0)).mpr hlt; omega
  have hsz_m : m.size ≤ x.length + 2 := wordToNat_size_le x
  let E := c * (Nat.log 2 (2 * m + 2) + 1) ^ d
  let Tmax := 2 ^ E; let Smax := Tmax + (m.size + x.length + 4) + 16
  obtain ⟨hval_res, ht_all⟩ := iterConstrProg_diag_eval_ts h hstrict hProg x Tmax Tmax (fun k w hk hw => by
    obtain ⟨hv, hb⟩ := heval k w
    have hbm := ResourceBound.bounds_mono_m (m' := 2 * m) (by omega) hb
    exact ⟨hv, hbm.1, hbm.2⟩)
  refine ⟨hval_res, Nat.le_trans ht_all ?_⟩
  have hE_le : E ≤ c * 4 ^ d * (x.length + 1) ^ (d + 1) := by
    dsimp only [E]
    have h1 : (Nat.log 2 (2 * m + 2) + 1) ^ d ≤ 4 ^ d * (x.length + 1) ^ d := by
      calc (Nat.log 2 (2 * m + 2) + 1) ^ d ≤ (4 * (x.length + 1)) ^ d := Nat.pow_le_pow_left hlog_2m d
        _ = 4 ^ d * (x.length + 1) ^ d := Nat.mul_pow 4 _ d
    have h2 := Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ d)
    calc c * (Nat.log 2 (2 * m + 2) + 1) ^ d ≤ c * (4 ^ d * (x.length + 1) ^ d) := Nat.mul_le_mul_left c h1
      _ = c * 4 ^ d * (x.length + 1) ^ d := (Nat.mul_assoc _ _ _).symm
      _ ≤ c * 4 ^ d * (x.length + 1) ^ (d + 1) := Nat.mul_le_mul_left _ h2
  have hxm : x.length + 1 ≤ (x.length + 1) ^ (d + 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos d)
  have hE_pow : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hmul1 : (m + 1) * (Tmax + 1) ≤ 2 ^ (E + x.length + 3) := by
    have h1 : (m + 1) * (Tmax + 1) ≤ (2 * 2 ^ x.length) * (2 * 2 ^ E) :=
      Nat.mul_le_mul hm_le (by dsimp only [Tmax]; omega)
    have h1' : (2 * 2 ^ x.length) * (2 * 2 ^ E) = 2 ^ (E + x.length + 2) := by
      calc (2 * 2 ^ x.length) * (2 * 2 ^ E) = 2 ^ E * 2 ^ x.length * (2 * 2) := by ac_rfl
        _ = 2 ^ (E + x.length + 2) := by
          rw [show (2 : Nat) * 2 = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.le_trans h1 (h1' ▸ Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ _))
  have htail2 : Smax + 6 * m.size + 4 * x.length + 25 ≤ 2 ^ (E + 1) + 2 ^ (7 * (x.length + 1)) := by
    have h2 : Smax + 6 * m.size + 4 * x.length + 25 ≤ 2 ^ (E + 1) + (12 * x.length + 60) := by
      dsimp only [Smax, Tmax]; rw [Nat.pow_succ]; omega
    have hpow7 : 2 ^ (7 * (x.length + 1)) = 128 * 2 ^ (7 * x.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, show (2 : Nat) ^ 7 = 128 by decide, Nat.mul_comm]
    have hx2 : x.length ≤ 2 ^ (7 * x.length) :=
      Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_mul_of_pos_left x.length (Nat.succ_pos 6)))
    have h12 := Nat.mul_le_mul_left 12 hx2
    have h60 := Nat.le_mul_of_pos_right 60 (Nat.one_le_two_pow : 1 ≤ 2 ^ (7 * x.length))
    have h3 : 12 * x.length + 60 ≤ 2 ^ (7 * (x.length + 1)) := by rw [hpow7]; omega
    exact Nat.le_trans h2 (Nat.add_le_add_left h3 _)
  set B := (c * 4 ^ d + 10) * (x.length + 1) ^ (d + 1)
  have hB_eq : B = c * 4 ^ d * (x.length + 1) ^ (d + 1) + 10 * (x.length + 1) ^ (d + 1) :=
    Nat.add_mul _ 10 _
  have hB2 : B + 2 ≤ (c * 4 ^ d + 12) * (x.length + 1) ^ (d + 1) := by
    have h1 : (c * 4 ^ d + 12) * (x.length + 1) ^ (d + 1) = B + 2 * (x.length + 1) ^ (d + 1) := by
      dsimp only [B]; rw [show c * 4 ^ d + 12 = c * 4 ^ d + 10 + 2 from rfl, Nat.add_mul]
    rw [h1]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) B
  have h4 : 4 * 2 ^ B ≤ 2 ^ ((c * 4 ^ d + 12) * (x.length + 1) ^ (d + 1)) := by
    calc 4 * 2 ^ B = 2 ^ (B + 2) := by rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
      _ ≤ 2 ^ ((c * 4 ^ d + 12) * (x.length + 1) ^ (d + 1)) := Nat.pow_le_pow_right Nat.zero_lt_two hB2
  have h3B : 2 ^ (E + x.length + 3) + (2 ^ (E + 1) + 2 ^ (7 * (x.length + 1))) ≤ 4 * 2 ^ B :=
    Nat.le_trans (Nat.add_le_add
      (Nat.pow_le_pow_right (j := B) Nat.zero_lt_two
        (by have : x.length + 3 ≤ 10 * (x.length + 1) ^ (d + 1) := (by omega); rw [hB_eq]; omega))
      (Nat.add_le_add (Nat.pow_le_pow_right (j := B) Nat.zero_lt_two (by rw [hB_eq]; omega))
        (Nat.pow_le_pow_right (j := B) Nat.zero_lt_two
          (by have := Nat.mul_le_mul_left 7 hxm; rw [hB_eq]; omega)))) (by omega)
  dsimp only [Smax, Tmax, m] at htail2 ⊢; simp only [Nat.add_assoc] at htail2 ⊢
  exact Nat.le_trans (Nat.add_le_add hmul1 htail2) (Nat.le_trans h3B h4)

/-- Helper: `diagSeq h ∈ InPSPACESeq` for every uniform `pspace`-computable strict constructor family. -/
private theorem diagSeq_inPSPACESeq
    (h : Nat → Prefix → Prefix) (hstrict : ∀ i w, StrictPrefixExtends w (h i w))
    (hProg : ResExpr) (c d : Nat)
    (heval : ∀ i w, evalVal hProg [Val.nat i, Val.bits w] = Val.bits (h i w) ∧
      ResourceBound.pspace.Bounds c d (i + w.length)
        (evalTime hProg [Val.nat i, Val.bits w]) (evalSpace hProg [Val.nat i, Val.bits w])) :
    InPSPACESeq (diagSeq h) := by
  refine ⟨iterConstrSeqProg hProg, c * 2 ^ d + 24, d + 1, fun m => ?_⟩
  let Smax := c * (2 * m + 1) ^ d + m.size + 16
  have hstep : ∀ k w, k ≤ m → w.length ≤ m →
      (evalExpr (hProg.shift 2 1) [Val.nat k, Val.bits w, Val.nat m]).1 = Val.bits (h k w) ∧
      (evalExpr (hProg.shift 2 1) [Val.nat k, Val.bits w, Val.nat m]).2.1 ≤
        evalTime hProg [Val.nat k, Val.bits w] ∧
      (evalExpr (hProg.shift 2 1) [Val.nat k, Val.bits w, Val.nat m]).2.2 ≤ Smax ∧
      (h k w).length + 1 ≤ Smax := fun k w hk hw => by
    have hsh := evalExpr_shift hProg [Val.nat k, Val.bits w] [Val.nat m] []
    simp [Val.envBitSize, Val.bitSize] at hsh
    obtain ⟨hv, hb⟩ := heval k w
    have hbm : evalSpace hProg [Val.nat k, Val.bits w] ≤ c * (2 * m + 1) ^ d :=
      ResourceBound.bounds_mono_m (m' := 2 * m) (by omega) hb
    have hout : (h k w).length + 1 ≤ evalSpace hProg [Val.nat k, Val.bits w] := by
      have h1 := evalVal_bitSize_le_evalSpace hProg [Val.nat k, Val.bits w]; rw [hv] at h1; exact h1
    exact ⟨hsh.1.trans hv, by simpa [evalTime] using hsh.2.1.le,
      by change evalSpace (hProg.shift 2 1) _ ≤ Smax; dsimp only [Smax]; have := hsh.2.2; omega,
      by dsimp only [Smax]; omega⟩
  let stepFn := fun k acc => evalExpr (hProg.shift 2 1) [Val.nat k, acc, Val.nat m]
  have hwhile_sp : ∀ (rem k tAcc sAcc : Nat), k + rem = m + 1 → sAcc ≤ Smax →
      (∃ k' : Nat, k ≤ k' ∧ k' ≤ m + 1 ∧
        (iterWhileLenLe stepFn m rem k (Val.bits (diagPrefix h k)) tAcc sAcc).1 = Val.bits (diagPrefix h k') ∧
        m < (diagPrefix h k').length) ∧
      (iterWhileLenLe stepFn m rem k (Val.bits (diagPrefix h k)) tAcc sAcc).2.2 ≤
        max Smax ((diagPrefix h k).length + 1) := by
    intro rem; induction rem with
    | zero =>
      intro k tAcc sAcc hsum hs
      have hlen : m < (diagPrefix h k).length := by have := diagPrefix_length_ge h hstrict k; omega
      simp only [iterWhileLenLe, Val.bitSize]
      exact ⟨⟨k, Nat.le_refl _, by omega, rfl, hlen⟩, max_le_max hs (Nat.le_refl _)⟩
    | succ r ih =>
      intro k tAcc sAcc hsum hs; simp only [iterWhileLenLe, Val.asBits]
      by_cases hle : (diagPrefix h k).length ≤ m
      · simp only [hle, ↓reduceIte]
        obtain ⟨hv, _, hsp, hout⟩ := hstep k (diagPrefix h k) (by omega) hle
        have hv' : (stepFn k (Val.bits (diagPrefix h k))).1 = Val.bits (h k (diagPrefix h k)) := hv
        rw [hv']
        have hs' : max sAcc (max (stepFn k (Val.bits (diagPrefix h k))).2.2
            (Val.bits (h k (diagPrefix h k))).bitSize) ≤ Smax := by
          simp only [Val.bitSize]; exact max_le hs (max_le hsp hout)
        obtain ⟨⟨k', hk1, hk2, hval, hmlt⟩, hspace⟩ := ih (k + 1) _ _ (by omega) hs'
        dsimp only [diagPrefix] at hval hspace
        exact ⟨⟨k', Nat.le_of_succ_le hk1, hk2, hval, hmlt⟩,
          Nat.le_trans hspace (max_le (le_max_left Smax _) (Nat.le_trans hout (le_max_left Smax _)))⟩
      · simp only [hle, ↓reduceIte, Val.bitSize]
        exact ⟨⟨k, Nat.le_refl _, by omega, rfl, Nat.lt_of_not_ge hle⟩, max_le_max hs (Nat.le_refl _)⟩
  have hsz1 : (1 : Nat).size = 1 := by decide
  have hsz_m1 := succ_size_le m
  let envM : List Val := [Val.nat m]
  let t0 : Nat := (evalExpr (.add (.var 0) (.constNat 1)) envM).2.1 +
    (evalExpr (.var 0) envM).2.1 + (evalExpr (.constBits []) envM).2.1 + 1
  let s0 : Nat := max (evalExpr (.add (.var 0) (.constNat 1)) envM).2.2
    (max (evalExpr (.var 0) envM).2.2 (evalExpr (.constBits []) envM).2.2)
  have hs0_le : s0 ≤ Smax := by
    dsimp only [s0, envM, Smax]
    simp only [evalExpr, Val.envBitSize, Val.bitSize, Val.asNat, List.getD_cons_zero,
      List.length_nil, Nat.add_zero, hsz1]; omega
  obtain ⟨⟨k', _, _, hval_w, hm_lt⟩, hspace_w⟩ := hwhile_sp (m + 1) 0 t0 s0 (Nat.zero_add _) hs0_le
  dsimp only [diagPrefix, List.length_nil] at hval_w hspace_w
  let wExpr : ResExpr :=
    .whileLenLe (.add (.var 0) (.constNat 1)) (.var 0) (.constBits []) (hProg.shift 2 1)
  have hwhile_eq : evalExpr wExpr envM =
      let r := iterWhileLenLe stepFn m (m + 1) 0 (Val.bits []) t0 s0
      (r.1, r.2.1, max r.2.2 (Val.envBitSize envM) + 1) := by
    simp only [wExpr, stepFn, evalExpr, envM, t0, s0, Val.asNat, List.getD_cons_zero]
  have hbit_eq : (diagPrefix h k').getD m false = diagSeq h m := by
    rw [List.getD_eq_getElem _ _ hm_lt]; exact (diagSeq_extends_diagPrefix h hstrict k' m hm_lt).symm
  have hval_res : evalVal (iterConstrSeqProg hProg) [Val.nat m] = Val.bool (diagSeq h m) := by
    change Val.bool ((evalExpr wExpr envM).1.asBits.getD m false) = _
    rw [hwhile_eq]; dsimp only; rw [hval_w]; simp only [Val.asBits, hbit_eq]
  refine ⟨hval_res, ?_⟩
  have hsp_all : evalSpace (iterConstrSeqProg hProg) [Val.nat m] ≤ Smax + 4 := by
    change max (max (evalExpr wExpr envM).2.2 (evalExpr (.var 0) envM).2.2)
      (max (Val.envBitSize envM) 1) + 1 ≤ _
    rw [hwhile_eq]; dsimp only
    simp only [evalExpr, envM, Val.envBitSize, Val.bitSize, List.getD_cons_zero, Nat.add_zero]
    dsimp only [Smax] at hspace_w ⊢; omega
  have h2m1_pow : (2 * m + 1) ^ d ≤ 2 ^ d * (m + 1) ^ d := by
    calc (2 * m + 1) ^ d ≤ (2 * (m + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
      _ = 2 ^ d * (m + 1) ^ d := Nat.mul_pow 2 _ d
  have hsz_le := nat_size_le_self m
  have hp_mono := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ d)
  have hm_pow : m + 1 ≤ (m + 1) ^ (d + 1) := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.succ_pos d)
  have h1_pow : 1 ≤ (m + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hterm : c * (2 * m + 1) ^ d ≤ c * 2 ^ d * (m + 1) ^ (d + 1) := by
    calc c * (2 * m + 1) ^ d ≤ c * (2 ^ d * (m + 1) ^ d) := Nat.mul_le_mul_left c h2m1_pow
      _ = c * 2 ^ d * (m + 1) ^ d := (Nat.mul_assoc _ _ _).symm
      _ ≤ c * 2 ^ d * (m + 1) ^ (d + 1) := Nat.mul_le_mul_left _ hp_mono
  have hSmax_le : Smax + 4 ≤ (c * 2 ^ d + 24) * (m + 1) ^ (d + 1) := by
    dsimp only [Smax]; rw [Nat.add_assoc, Nat.add_assoc, Nat.add_mul]
    exact Nat.add_le_add hterm (by omega)
  exact Nat.le_trans hsp_all hSmax_le

/-- **Flagship Theorem 1 (Lutz 1990 Resource-Bounded Baire Category Theorem — Nonempty Complement):**
For every uniform `Δ`-computable constructor family `h` covering `X`, the explicit diagonal sequence
`diagSeq h` avoids every `Xseq i` (hence `diagSeq h ∉ X`), and simultaneously:
- for `Δ = .p`: `InE (diagSeq h)`,
- for `Δ = .p2`: `InEXP (diagSeq h)`,
- for `Δ = .pspace`: `InESPACE (diagSeq h)` and `InPSPACESeq (diagSeq h)`. -/
theorem lutz90_baire_category_nonempty {Δ : ResourceBound} {X : Set CantorSeq} (hX : IsMeager Δ X) :
    ∃ A : CantorSeq, A ∉ X ∧
      (Δ = .p → InE A) ∧ (Δ = .p2 → InEXP A) ∧ (Δ = .pspace → InESPACE A ∧ InPSPACESeq A) := by
  rcases hX with ⟨h, Xseq, hstrict, ⟨hProg, c, d, heval⟩, hcov, havoid⟩
  refine ⟨diagSeq h, ?_, ?_, ?_, ?_⟩
  · intro hmem; obtain ⟨i, hi⟩ := hcov (diagSeq h) hmem
    exact havoid i (diagPrefix h i) (diagSeq h) hi (diagSeq_extends_diagPrefix h hstrict (i + 1))
  · intro hΔ; subst hΔ; exact diagSeq_inE h hstrict hProg c d heval
  · intro hΔ; subst hΔ; exact diagSeq_inEXP h hstrict hProg c d heval
  · intro hΔ; subst hΔ
    have hseq := diagSeq_inPSPACESeq h hstrict hProg c d heval
    exact ⟨inPSPACESeq_to_inESPACE hseq, hseq⟩

/-- **Corollary 1a (`lutz90_e_not_p_meager`):** `E = DTIME(2^{O(n)})` is NOT `p`-meager. -/
theorem lutz90_e_not_p_meager : ¬ IsMeager .p { A : CantorSeq | InE A } := fun hM =>
  let ⟨_, hnot, hE, _, _⟩ := lutz90_baire_category_nonempty hM; hnot (hE rfl)

/-- **Corollary 1b (`lutz90_exp_not_p2_meager`):** `EXP = DTIME(2^{n^{O(1)}})` is NOT `p_2`-meager. -/
theorem lutz90_exp_not_p2_meager : ¬ IsMeager .p2 { A : CantorSeq | InEXP A } := fun hM =>
  let ⟨_, hnot, _, hEXP, _⟩ := lutz90_baire_category_nonempty hM; hnot (hEXP rfl)

/-- **Corollary 1c (`lutz90_exp_not_p_meager`):** `EXP` is NOT `p`-meager (since `E ⊆ EXP`). -/
theorem lutz90_exp_not_p_meager : ¬ IsMeager .p { A : CantorSeq | InEXP A } := fun hM =>
  lutz90_e_not_p_meager (isMeager_subset (fun _ hA => inE_subset_inEXP hA) hM)

/-- **Corollary 1d (`lutz90_espace_not_pspace_meager`):** `ESPACE = DSPACE(2^{O(n)})` is NOT `pspace`-meager. -/
theorem lutz90_espace_not_pspace_meager : ¬ IsMeager .pspace { A : CantorSeq | InESPACE A } := fun hM =>
  let ⟨_, hnot, _, _, hESP⟩ := lutz90_baire_category_nonempty hM; hnot (hESP rfl).1

/-- **Corollary 1e (`lutz90_pspace_seq_not_pspace_meager`):** Sequence-indexed `PSPACE` (`InPSPACESeq`,
equivalently `PSPACE` on unary/tally inputs `1^m`) is NOT `pspace`-meager. -/
theorem lutz90_pspace_seq_not_pspace_meager : ¬ IsMeager .pspace { A : CantorSeq | InPSPACESeq A } :=
  fun hM => let ⟨_, hnot, _, _, hESP⟩ := lutz90_baire_category_nonempty hM; hnot (hESP rfl).2

/-- **Comeager Intersection Nonemptiness:** Every `p`-comeager set intersects `E` (and similarly
for `p2`/`EXP` and `pspace`/`ESPACE`). -/
theorem lutz90_comeager_inter_nonempty {Δ : ResourceBound} {X : Set CantorSeq} (hX : IsComeager Δ X) :
    ∃ A ∈ X,
      (Δ = .p → InE A) ∧ (Δ = .p2 → InEXP A) ∧ (Δ = .pspace → InESPACE A ∧ InPSPACESeq A) := by
  obtain ⟨A, hnot, h1, h2, h3⟩ := lutz90_baire_category_nonempty hX
  exact ⟨A, Classical.not_not.mp hnot, h1, h2, h3⟩

/-- No set can be simultaneously `Δ`-meager and `Δ`-comeager. -/
theorem lutz90_not_meager_and_comeager {Δ : ResourceBound} {X : Set CantorSeq}
    (hM : IsMeager Δ X) (hC : IsComeager Δ X) : False := by
  have huniv : IsMeager Δ Set.univ := by rw [← Set.union_compl_self X]; exact isMeager_union hM hC
  obtain ⟨A, hnot, _, _, _⟩ := lutz90_baire_category_nonempty huniv; exact hnot trivial

/-! ## Section 5: Exact Resource-Bounded Banach–Mazur Game Equivalence -/

/-- A history-dependent Player II strategy in the Banach–Mazur game `G[X]`: given the list of prior
Player II moves `π : List Prefix` and Player I's current move `v : Prefix`, returns a strict
extension `σ π v ⊋ v`. -/
structure BMStrategy where
  move : List Prefix → Prefix → Prefix
  strict_extends : ∀ (π : List Prefix) (v : Prefix), StrictPrefixExtends v (move π v)

/-- `σ` belongs to the resource-bounded strategy class `Δ` iff it is computed by a concrete `ResExpr`
on `[Val.nat i, Val.bits v]` (for every encoded history `i : Nat` representing `decodePlay i`)
within `Δ.Bounds c d (i.size + v.length)`. -/
def InStrategyClass (Δ : ResourceBound) (σ : BMStrategy) : Prop :=
  ∃ (prog : ResExpr) (c d : Nat),
    ∀ (i : Nat) (v : Prefix),
      evalVal prog [Val.nat i, Val.bits v] = Val.bits (σ.move (decodePlay i) v) ∧
      Δ.Bounds c d (i.size + v.length)
        (evalTime prog [Val.nat i, Val.bits v]) (evalSpace prog [Val.nat i, Val.bits v])

/-- A legal infinite play of Player I (`v : Nat → Prefix`) against Player II's strategy `σ`:
Player II's history `hist k` consists of `[w_0, ..., w_{k-1}]`, and each Player I move `v k`
strictly extends `playLast (hist k)` (with `playLast [] = []`). -/
def bmHistory (σ : BMStrategy) (v : Nat → Prefix) : Nat → List Prefix
  | 0 => []
  | k + 1 => bmHistory σ v k ++ [σ.move (bmHistory σ v k) (v k)]

/-- Player II's `k`-th response prefix `w_{k+1} = σ(hist_k, v_k)`. -/
def bmResponse (σ : BMStrategy) (v : Nat → Prefix) (k : Nat) : Prefix :=
  σ.move (bmHistory σ v k) (v k)

/-- `playLast (bmHistory σ v (k + 1)) = bmResponse σ v k`. -/
@[simp] theorem playLast_bmHistory_succ (σ : BMStrategy) (v : Nat → Prefix) (k : Nat) :
    playLast (bmHistory σ v (k + 1)) = bmResponse σ v k := by simp [playLast, bmHistory, bmResponse]

/-- Player I's move sequence `v` is legal against `σ` iff every move `v k` strictly extends the
preceding Player II response `playLast (bmHistory σ v k)`. -/
def LegalPlayI (σ : BMStrategy) (v : Nat → Prefix) : Prop :=
  ∀ k : Nat, StrictPrefixExtends (playLast (bmHistory σ v k)) (v k)

/-- Every legal play against `σ` has strictly increasing response lengths: `2 * k ≤ |playLast (hist k)|`. -/
theorem bmHistory_last_length_ge (σ : BMStrategy) (v : Nat → Prefix) (hleg : LegalPlayI σ v) :
    ∀ k : Nat, k ≤ (playLast (bmHistory σ v k)).length
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := bmHistory_last_length_ge σ v hleg k
    have h1 := (hleg k).2; have h2 := (σ.strict_extends (bmHistory σ v k) (v k)).2
    rw [playLast_bmHistory_succ, bmResponse]
    exact Nat.succ_le_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt ih h1) h2)

/-- Prefix monotonicity along any legal play against `σ`. -/
theorem bmHistory_last_prefixExtends (σ : BMStrategy) (v : Nat → Prefix) (hleg : LegalPlayI σ v) :
    ∀ {k l : Nat}, k ≤ l → PrefixExtends (playLast (bmHistory σ v k)) (playLast (bmHistory σ v l))
  | k, l, hkl => by
    induction l, hkl using Nat.le_induction with
    | base => exact prefixExtends_refl _
    | succ m _ ih =>
      rw [playLast_bmHistory_succ, bmResponse]
      exact ih.trans ((hleg m).1.trans (σ.strict_extends (bmHistory σ v m) (v m)).1)

/-- The unique limit Cantor sequence produced by a legal play `(v, σ)`. -/
def bmOutcome (σ : BMStrategy) (v : Nat → Prefix) : CantorSeq :=
  fun m => (playLast (bmHistory σ v (m + 1))).getD m false

/-- The limit sequence `bmOutcome σ v` extends every Player II prefix `playLast (bmHistory σ v k)`. -/
theorem bmOutcome_extends (σ : BMStrategy) (v : Nat → Prefix) (hleg : LegalPlayI σ v) (k : Nat) :
    Extends (playLast (bmHistory σ v k)) (bmOutcome σ v) := by
  intro i hi; unfold bmOutcome
  have hlen_i : i < (playLast (bmHistory σ v (i + 1))).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (bmHistory_last_length_ge σ v hleg (i + 1))
  rw [List.getD_eq_getElem _ _ hlen_i]
  by_cases hle : i + 1 ≤ k
  · obtain ⟨t, ht⟩ := bmHistory_last_prefixExtends σ v hleg hle
    have hget : (playLast (bmHistory σ v k))[i] =
        (playLast (bmHistory σ v (i + 1)) ++ t)[i]'(by rw [ht]; exact hi) := by
      congr 1; exact ht.symm
    rw [hget, List.getElem_append_left hlen_i]
  · obtain ⟨t, ht⟩ := bmHistory_last_prefixExtends σ v hleg (Nat.le_of_not_ge hle)
    have hget : (playLast (bmHistory σ v (i + 1)))[i] =
        (playLast (bmHistory σ v k) ++ t)[i]'(by rw [ht]; exact hlen_i) := by
      congr 1; exact ht.symm
    rw [hget, List.getElem_append_left hi]

/-- Player II wins the Banach–Mazur game `G[X]` using strategy `σ` iff for every legal Player I
play `v`, the outcome sequence `bmOutcome σ v` lies outside `X`. -/
def PlayerIIWins (σ : BMStrategy) (X : Set CantorSeq) : Prop :=
  ∀ v : Nat → Prefix, LegalPlayI σ v → bmOutcome σ v ∉ X

/-- `X` admits a winning `Δ`-computable Player II strategy in `G[X]`. -/
def HasWinningBMStrategy (Δ : ResourceBound) (X : Set CantorSeq) : Prop :=
  ∃ σ : BMStrategy, InStrategyClass Δ σ ∧ PlayerIIWins σ X

private theorem bm_to_meager_cover (σ : BMStrategy) (X : Set CantorSeq) (hwin : PlayerIIWins σ X)
    (A : CantorSeq) (hA : A ∈ X) :
    ∃ i : Nat, A ∈ { B ∈ X | Extends (playLastCode i) B ∧
      ∀ v : Prefix, StrictPrefixExtends (playLastCode i) v → ¬ Extends (σ.move (decodePlay i) v) B } := by
  by_contra hnot_cov; push Not at hnot_cov
  have hstep_exists : ∀ π : List Prefix, Extends (playLast π) A →
      ∃ v : Prefix, StrictPrefixExtends (playLast π) v ∧ Extends (σ.move π v) A := by
    intro π hExt
    have hnot := hnot_cov (encodePlay π)
    simp only [playLastCode, decodePlay_encodePlay, Set.mem_ofPred_eq, not_and,
      not_forall, Classical.not_not] at hnot
    obtain ⟨v, hv1, hv2⟩ := hnot hA hExt; exact ⟨v, hv1, hv2⟩
  let nextStep : { π : List Prefix // Extends (playLast π) A } →
      Prefix × { π' : List Prefix // Extends (playLast π') A } := fun s =>
    let hEx := hstep_exists s.1 s.2; let v := Classical.choose hEx
    (v, ⟨s.1 ++ [σ.move s.1 v], by
      have : playLast (s.1 ++ [σ.move s.1 v]) = σ.move s.1 v := by simp [playLast]
      rw [this]; exact (Classical.choose_spec hEx).2⟩)
  let state : Nat → { π : List Prefix // Extends (playLast π) A } :=
    Nat.rec ⟨[], extends_nil A⟩ (fun _ s => (nextStep s).2)
  let vPlay : Nat → Prefix := fun k => (nextStep (state k)).1
  have hhist : ∀ k, (state k).1 = bmHistory σ vPlay k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih =>
      change (state n).1 ++ [σ.move (state n).1 (vPlay n)] =
        bmHistory σ vPlay n ++ [σ.move (bmHistory σ vPlay n) (vPlay n)]; rw [ih]
  have hleg : LegalPlayI σ vPlay := fun k => by
    rw [← hhist k]; exact (Classical.choose_spec (hstep_exists (state k).1 (state k).2)).1
  have hout_eq : bmOutcome σ vPlay = A := by
    funext m
    have hlen : m < (playLast (bmHistory σ vPlay (m + 1))).length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (bmHistory_last_length_ge σ vPlay hleg (m + 1))
    have hExtA : Extends (playLast (bmHistory σ vPlay (m + 1))) A := by
      rw [← hhist (m + 1)]; exact (state (m + 1)).2
    exact (bmOutcome_extends σ vPlay hleg (m + 1) m hlen).trans (hExtA m hlen).symm
  exact hwin vPlay hleg (hout_eq.symm ▸ hA)

private theorem bm_to_meager_avoid (σ : BMStrategy) (X : Set CantorSeq) (i : Nat) :
    Avoids (fun w =>
      let u := playLastCode i
      if isPrefixBool u w && decide (u.length < w.length) then σ.move (decodePlay i) w
      else if isPrefixBool w u then σ.move (decodePlay i) (u ++ [false])
      else w ++ [false])
      { A ∈ X | Extends (playLastCode i) A ∧
        ∀ v : Prefix, StrictPrefixExtends (playLastCode i) v → ¬ Extends (σ.move (decodePlay i) v) A } := by
  intro w A hA hExt; rcases hA with ⟨_, hExtU, hAvoidU⟩; dsimp only at hExt
  split_ifs at hExt with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact hAvoidU w ⟨(isPrefixBool_eq_true_iff _ _).mp h1.1, h1.2⟩ hExt
  · exact hAvoidU (playLastCode i ++ [false])
      (strictPrefixExtends_append_bit (playLastCode i) false) hExt
  · have hExtW : Extends w A := extends_of_prefixExtends ⟨[false], rfl⟩ hExt
    rcases prefixExtends_or_of_extends hExtU hExtW with huw | hwu
    · by_cases hlt : (playLastCode i).length < w.length
      · exact h1 (Bool.and_eq_true _ _ |>.mpr
          ⟨(isPrefixBool_eq_true_iff _ _).mpr huw, decide_eq_true hlt⟩)
      · apply h2; rcases huw with ⟨t, ht⟩
        have hlt_eq : (playLastCode i).length + t.length = w.length := by
          have := congrArg List.length ht; simpa using this
        have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst ht_nil; simp at ht; subst ht
        exact (isPrefixBool_eq_true_iff _ _).mpr (prefixExtends_refl _)
    · exact h2 ((isPrefixBool_eq_true_iff _ _).mpr hwu)

private def bmCond1 : ResExpr :=
  .andBool (.isPrefix (.var 0) (.var 2)) (.ltNat (.bitsLen (.var 0)) (.bitsLen (.var 2)))

private def bmCond2 : ResExpr := .isPrefix (.var 2) (.var 0)

private def bmBr2 (σProg : ResExpr) : ResExpr :=
  .letIn (.appendBit (.var 0) (.constBool false)) (.letIn (.var 2) (σProg.shift 2 3))

private def bmBr3 : ResExpr := .appendBit (.var 2) (.constBool false)

private theorem bm_to_meager_preamble (i : Nat) (w : Prefix) :
    let u := playLastCode i; let env1 : List Val := [Val.bits u, Val.nat i, Val.bits w]
    (evalExpr (.playLastE (.var 0)) [Val.nat i, Val.bits w]).2.1 ≤ 2 * i + 6 ∧
    (evalExpr (.playLastE (.var 0)) [Val.nat i, Val.bits w]).2.2 ≤ 2 * i + w.length + 10 ∧
    (evalExpr bmCond1 env1).1 = Val.bool (isPrefixBool u w && decide (u.length < w.length)) ∧
    (evalExpr bmCond1 env1).2.1 ≤ 12 * (i + w.length) + 30 ∧
    (evalExpr bmCond1 env1).2.2 ≤ 4 * (i + w.length) + 20 ∧
    (evalExpr bmCond2 env1).1 = Val.bool (isPrefixBool w u) ∧
    (evalExpr bmCond2 env1).2.1 ≤ 4 * (i + w.length) + 12 ∧
    (evalExpr bmCond2 env1).2.2 ≤ 4 * (i + w.length) + 16 := by
  have hu_len := playLastCode_length_le i; have hsz_i := nat_size_le_self i
  have hsz_ulen := nat_size_le_self (playLastCode i).length; have hsz_wlen := nat_size_le_self w.length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [evalExpr, Val.bitSize, Val.asNat, List.getD_cons_zero]; omega
  · simp only [evalExpr, Val.bitSize, Val.envBitSize, Val.asNat, List.getD_cons_zero, Nat.add_zero]; omega
  · simp [bmCond1, evalExpr, Val.asBits, Val.asNat, Val.asBool]
  · simp only [bmCond1, evalExpr, Val.bitSize, Val.asBits, Val.asNat, Val.asBool,
      List.getD_cons_zero, List.getD_cons_succ]; omega
  · simp only [bmCond1, evalExpr, Val.bitSize, Val.envBitSize, Val.asBits, Val.asNat, Val.asBool,
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]; omega
  · simp [bmCond2, evalExpr, Val.asBits]
  · simp only [bmCond2, evalExpr, Val.bitSize, Val.asBits, List.getD_cons_zero, List.getD_cons_succ]; omega
  · simp only [bmCond2, evalExpr, Val.bitSize, Val.envBitSize, Val.asBits,
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]; omega

private theorem bm_branch_bounds {Δ : ResourceBound} {c d c' d' m t0 s0 t s : Nat}
    (hadd : ∀ m t s dt ds : Nat, Δ.Bounds (c * 2 ^ d) d m t s →
      dt ≤ 32 * (m + 1) + 100 → ds ≤ 32 * (m + 1) + 100 → Δ.Bounds c' d' m (t + dt) (s + ds))
    (hb : Δ.Bounds (c * 2 ^ d) d m t0 s0)
    (ht : t ≤ t0 + (32 * (m + 1) + 100)) (hs : s ≤ s0 + (32 * (m + 1) + 100)) :
    Δ.Bounds c' d' m t s :=
  ResourceBound.bounds_mono_ts ht hs (hadd m t0 s0 _ _ hb (Nat.le_refl _) (Nat.le_refl _))

private theorem bm_to_meager_bound {Δ : ResourceBound} {σ : BMStrategy} {σProg : ResExpr} {c d : Nat}
    (hσ : ∀ (i : Nat) (v : Prefix),
      evalVal σProg [Val.nat i, Val.bits v] = Val.bits (σ.move (decodePlay i) v) ∧
      Δ.Bounds c d (i.size + v.length)
        (evalTime σProg [Val.nat i, Val.bits v]) (evalSpace σProg [Val.nat i, Val.bits v])) :
    ∃ (hProg : ResExpr) (c' d' : Nat), ∀ (i : Nat) (w : Prefix),
      evalVal hProg [Val.nat i, Val.bits w] = Val.bits (
        let u := playLastCode i
        if isPrefixBool u w && decide (u.length < w.length) then σ.move (decodePlay i) w
        else if isPrefixBool w u then σ.move (decodePlay i) (u ++ [false])
        else w ++ [false]) ∧
      Δ.Bounds c' d' (i + w.length)
        (evalTime hProg [Val.nat i, Val.bits w]) (evalSpace hProg [Val.nat i, Val.bits w]) := by
  let hProg : ResExpr :=
    .letIn (.playLastE (.var 0)) (.ite bmCond1 (σProg.shift 0 1) (.ite bmCond2 (bmBr2 σProg) bmBr3))
  obtain ⟨c', d', hadd⟩ := ResourceBound.bounds_add_linear Δ (c * 2 ^ d) d 32 100
  refine ⟨hProg, c', d', fun i w => ?_⟩
  let u := playLastCode i; let env0 : List Val := [Val.nat i, Val.bits w]
  let env1 : List Val := [Val.bits u, Val.nat i, Val.bits w]
  have hu_len := playLastCode_length_le i; have hsz_i := nat_size_le_self i
  obtain ⟨hplay_t, hplay_s, hcond1_v, hcond1_t, hcond1_s, hcond2_v, hcond2_t, hcond2_s⟩ :=
    bm_to_meager_preamble i w
  have hplay_v : (evalExpr (.playLastE (.var 0)) env0).1 = Val.bits u := rfl
  by_cases hcond1 : (isPrefixBool u w && decide (u.length < w.length)) = true
  · have hsh := evalExpr_shift σProg [] [Val.bits u] env0
    simp [Val.envBitSize, Val.bitSize] at hsh
    obtain ⟨hv, hb⟩ := hσ i w
    have hb_scale := ResourceBound.bounds_scale_two
      (ResourceBound.bounds_mono_m (m' := 2 * (i + w.length) + 1) (by omega) hb)
    have hcond : (evalExpr bmCond1 env1).1.asBool = true := by
      dsimp only [env1, u] at *; simp [hcond1_v, Val.asBool, hcond1]
    have hstep_eq := evalExpr_letIn_ite_true hplay_v hcond
      (t := σProg.shift 0 1) (e := .ite bmCond2 (bmBr2 σProg) bmBr3)
    refine ⟨?_, bm_branch_bounds hadd hb_scale
      (by change (evalExpr hProg env0).2.1 ≤ _; rw [hstep_eq]
          have ht : (evalExpr (σProg.shift 0 1) env1).2.1 = evalTime σProg env0 := hsh.2.1
          dsimp only [env0, env1, u] at *; omega)
      (by change (evalExpr hProg env0).2.2 ≤ _; rw [hstep_eq]
          have hs : (evalExpr (σProg.shift 0 1) env1).2.2 ≤ evalSpace σProg env0 + (u.length + 1) := hsh.2.2
          dsimp only [env0, env1, u] at *; omega)⟩
    change (evalExpr hProg env0).1 = _; rw [hstep_eq]; dsimp only
    dsimp only [u] at hcond1 ⊢; simp only [hcond1, ↓reduceIte]; exact hsh.1.trans hv
  · have hcond1_f : (isPrefixBool u w && decide (u.length < w.length)) = false := Bool.eq_false_iff.mpr hcond1
    have hcond1b : (evalExpr bmCond1 env1).1.asBool = false := by
      dsimp only [env1, u] at *; simp [hcond1_v, Val.asBool, hcond1_f]
    by_cases hcond2 : isPrefixBool w u = true
    · have hsh := evalExpr_shift σProg [Val.nat i, Val.bits (u ++ [false])] [Val.bits u, Val.nat i, Val.bits w] []
      simp [Val.envBitSize, Val.bitSize] at hsh
      obtain ⟨hv, hb⟩ := hσ i (u ++ [false])
      have hb_scale := ResourceBound.bounds_scale_two
        (ResourceBound.bounds_mono_m (m' := 2 * (i + w.length) + 1)
          (by dsimp only [u]; simp only [List.length_append, List.length_singleton]; omega) hb)
      let env2 : List Val := [Val.bits (u ++ [false]), Val.bits u, Val.nat i, Val.bits w]
      let env3 : List Val := [Val.nat i, Val.bits (u ++ [false]), Val.bits u, Val.nat i, Val.bits w]
      have hbr2_eq : evalExpr (bmBr2 σProg) env1 =
          let r1 := evalExpr (.appendBit (.var 0) (.constBool false)) env1
          let r2 := evalExpr (.var 2) env2; let r3 := evalExpr (σProg.shift 2 3) env3
          (r3.1, r1.2.1 + (r2.2.1 + r3.2.1 + 1) + 1, max r1.2.2 (max r2.2.2 r3.2.2 + 1) + 1) := by
        have hv1 : (evalExpr (.appendBit (.var 0) (.constBool false)) env1).1 = Val.bits (u ++ [false]) := rfl
        have hv2 : (evalExpr (.var 2) env2).1 = Val.nat i := rfl
        rw [bmBr2, evalExpr_letIn]; dsimp only; rw [hv1, evalExpr_letIn]; dsimp only; rw [hv2]
      have hbr2_t : (evalExpr (bmBr2 σProg) env1).2.1 ≤
          evalTime σProg [Val.nat i, Val.bits (u ++ [false])] + (4 * i + 16) := by
        have ht := hsh.2.1
        have h1 : (evalExpr (.appendBit (.var 0) (.constBool false)) env1).2.1 ≤ 2 * u.length + 6 := by
          simp only [env1, evalExpr, Val.bitSize, Val.asBits, List.getD_cons_zero]; omega
        have h2 : (evalExpr (.var 2) env2).2.1 ≤ i.size + 2 := by
          simp only [env2, evalExpr, Val.bitSize, List.getD_cons_zero, List.getD_cons_succ]; omega
        rw [hbr2_eq]; dsimp only [env1, env2, env3, u] at *; simp only [evalTime] at ht ⊢; omega
      have hbr2_s : (evalExpr (bmBr2 σProg) env1).2.2 ≤
          evalSpace σProg [Val.nat i, Val.bits (u ++ [false])] + (6 * (i + w.length) + 24) := by
        have hs := hsh.2.2
        have h1 : (evalExpr (.appendBit (.var 0) (.constBool false)) env1).2.2 ≤ 3 * i + w.length + 12 := by
          simp only [env1, u, evalExpr, Val.bitSize, Val.envBitSize, Val.asBits,
            List.getD_cons_zero, List.length_append, List.length_singleton, Nat.add_zero]; omega
        have h2 : (evalExpr (.var 2) env2).2.2 ≤ 4 * i + w.length + 14 := by
          simp only [env2, u, evalExpr, Val.bitSize, Val.envBitSize, List.getD_cons_zero,
            List.getD_cons_succ, List.length_append, List.length_singleton, Nat.add_zero]; omega
        rw [hbr2_eq]; dsimp only [env1, env2, env3, u] at *; simp only [evalSpace] at hs ⊢; omega
      have hcond2b : (evalExpr bmCond2 env1).1.asBool = true := by
        dsimp only [env1, u] at *; simp [hcond2_v, Val.asBool, hcond2]
      have hstep_eq : evalExpr hProg env0 =
          let rr := evalExpr (.playLastE (.var 0)) env0; let rc1 := evalExpr bmCond1 env1
          let rc2 := evalExpr bmCond2 env1; let r2 := evalExpr (bmBr2 σProg) env1
          (r2.1, rr.2.1 + (rc1.2.1 + (rc2.2.1 + r2.2.1 + 1) + 1) + 1,
            max rr.2.2 (max rc1.2.2 (max rc2.2.2 r2.2.2 + 1) + 1) + 1) := by
        rw [evalExpr_letIn_ite_false hplay_v hcond1b]; dsimp only; rw [evalExpr_ite_true hcond2b]
      refine ⟨?_, bm_branch_bounds hadd hb_scale
        (by change (evalExpr hProg env0).2.1 ≤ _; rw [hstep_eq]; dsimp only [env0, env1, u] at *; omega)
        (by change (evalExpr hProg env0).2.2 ≤ _; rw [hstep_eq]; dsimp only [env0, env1, u] at *; omega)⟩
      change (evalExpr hProg env0).1 = _; rw [hstep_eq]; dsimp only; rw [hbr2_eq]; dsimp only
      dsimp only [env3, u] at hcond1 hcond2 ⊢; simp only [hcond1, hcond2, ↓reduceIte]; exact hsh.1.trans hv
    · have hcond2_f : isPrefixBool w u = false := Bool.eq_false_iff.mpr hcond2
      have hcond2b : (evalExpr bmCond2 env1).1.asBool = false := by
        dsimp only [env1, u] at *; simp [hcond2_v, Val.asBool, hcond2_f]
      have hbr3_t : (evalExpr bmBr3 env1).2.1 ≤ 2 * w.length + 6 := by
        simp only [bmBr3, env1, evalExpr, Val.bitSize, Val.asBits, Val.asBool,
          List.getD_cons_zero, List.getD_cons_succ]; omega
      have hbr3_s : (evalExpr bmBr3 env1).2.2 ≤ 3 * i + 2 * w.length + 12 := by
        simp only [bmBr3, env1, u, evalExpr, Val.bitSize, Val.envBitSize, Val.asBits, Val.asBool,
          List.getD_cons_zero, List.getD_cons_succ, List.length_append, List.length_singleton,
          Nat.add_zero]; omega
      have hstep_eq : evalExpr hProg env0 =
          let rr := evalExpr (.playLastE (.var 0)) env0; let rc1 := evalExpr bmCond1 env1
          let rc2 := evalExpr bmCond2 env1; let r3 := evalExpr bmBr3 env1
          (r3.1, rr.2.1 + (rc1.2.1 + (rc2.2.1 + r3.2.1 + 1) + 1) + 1,
            max rr.2.2 (max rc1.2.2 (max rc2.2.2 r3.2.2 + 1) + 1) + 1) := by
        rw [evalExpr_letIn_ite_false hplay_v hcond1b]; dsimp only; rw [evalExpr_ite_false hcond2b]
      refine ⟨?_, bm_branch_bounds hadd (t0 := 0) (s0 := 0) (by cases Δ <;> simp [ResourceBound.Bounds])
        (by change (evalExpr hProg env0).2.1 ≤ _; rw [hstep_eq]; dsimp only [env0, env1, u] at *; omega)
        (by change (evalExpr hProg env0).2.2 ≤ _; rw [hstep_eq]; dsimp only [env0, env1, u] at *; omega)⟩
      change (evalExpr hProg env0).1 = _; rw [hstep_eq]; dsimp only
      dsimp only [u] at hcond1 hcond2 ⊢
      simp [bmBr3, env1, evalExpr, Val.asBits, Val.asBool, hcond1, hcond2]

/-- **Exact Resource-Bounded Banach–Mazur Equivalence (Lutz 1990 Theorem 3.12):**
For every resource class `Δ ∈ {p, p2, pspace}` and every set `X ⊆ {0, 1}^ω`,
Player II has a winning `Δ`-strategy in the Banach–Mazur game `G[X]` **if and only if**
`X` is `Δ`-meager. -/
theorem lutz90_banach_mazur_iff_meager (Δ : ResourceBound) (X : Set CantorSeq) :
    HasWinningBMStrategy Δ X ↔ IsMeager Δ X := by
  constructor
  · rintro ⟨σ, ⟨σProg, c, d, hσ⟩, hwin⟩
    let h : Nat → Prefix → Prefix := fun i w =>
      let u := playLastCode i
      if isPrefixBool u w && decide (u.length < w.length) then σ.move (decodePlay i) w
      else if isPrefixBool w u then σ.move (decodePlay i) (u ++ [false])
      else w ++ [false]
    let Xseq : Nat → Set CantorSeq := fun i =>
      { A ∈ X | Extends (playLastCode i) A ∧
        ∀ v : Prefix, StrictPrefixExtends (playLastCode i) v → ¬ Extends (σ.move (decodePlay i) v) A }
    refine ⟨h, Xseq, ?_, bm_to_meager_bound hσ, bm_to_meager_cover σ X hwin, bm_to_meager_avoid σ X⟩
    intro i w; dsimp only [h]; split_ifs with h1 h2
    · exact σ.strict_extends (decodePlay i) w
    · exact strictPrefixExtends_of_le_of_lt (((isPrefixBool_eq_true_iff _ _).mp h2).trans ⟨[false], rfl⟩)
        (σ.strict_extends (decodePlay i) (playLastCode i ++ [false]))
    · exact strictPrefixExtends_append_bit w false
  · rintro ⟨h, Xseq, hstrict, ⟨hProg, c, d, heval⟩, hcov, havoid⟩
    let σ : BMStrategy := ⟨fun π v => h π.length v, fun π v => hstrict π.length v⟩
    let σProg : ResExpr := .letIn (.playLenE (.var 0)) (hProg.shift 1 1)
    obtain ⟨c', d', hadd⟩ := ResourceBound.bounds_add_linear Δ c d 6 20
    refine ⟨σ, ⟨σProg, c', d', fun i v => ?_⟩, ?_⟩
    · have hsh := evalExpr_shift hProg [Val.nat (playLenCode i)] [Val.nat i] [Val.bits v]
      simp only [List.length_singleton, List.cons_append, List.nil_append,
        Val.envBitSize, Val.bitSize, Nat.add_zero] at hsh
      obtain ⟨hv, hb⟩ := heval (playLenCode i) v
      have hplen := Nat.le_trans (playLenCode_le_log i) (log_succ_le_size i)
      have hbm := ResourceBound.bounds_mono_m (m' := i.size + v.length) (Nat.add_le_add_right hplen _) hb
      have hval_eq : evalVal σProg [Val.nat i, Val.bits v] = Val.bits (σ.move (decodePlay i) v) := by
        simp only [σProg, σ, evalVal, evalExpr, Val.asNat, List.getD_cons_zero]; exact hsh.1.trans hv
      refine ⟨hval_eq, ?_⟩
      have ht_le : evalTime σProg [Val.nat i, Val.bits v] ≤
          evalTime hProg [Val.nat (playLenCode i), Val.bits v] + (6 * (i.size + v.length + 1) + 20) := by
        have ht := hsh.2.1
        simp only [σProg, evalTime, evalExpr, Val.asNat, Val.bitSize, List.getD_cons_zero] at ht ⊢; omega
      have hs_le : evalSpace σProg [Val.nat i, Val.bits v] ≤
          evalSpace hProg [Val.nat (playLenCode i), Val.bits v] + (6 * (i.size + v.length + 1) + 20) := by
        have hs := hsh.2.2; have hsz_l := nat_size_le_self (playLenCode i)
        simp only [σProg, evalSpace, evalExpr, Val.asNat, Val.bitSize, Val.envBitSize,
          List.getD_cons_zero, Nat.add_zero] at hs ⊢; omega
      exact ResourceBound.bounds_mono_ts ht_le hs_le
        (hadd (i.size + v.length) _ _ _ _ hbm (Nat.le_refl _) (Nat.le_refl _))
    · intro v hleg hmem; obtain ⟨k, hk⟩ := hcov (bmOutcome σ v) hmem
      have hext : Extends (h k (v k)) (bmOutcome σ v) := by
        have hlen : (bmHistory σ v k).length = k := by
          clear hmem hk; induction k with
          | zero => rfl
          | succ n ih => simp [bmHistory, ih]
        have h1 := bmOutcome_extends σ v hleg (k + 1)
        rw [playLast_bmHistory_succ, bmResponse] at h1; simpa [σ, hlen] using h1
      exact havoid k (v k) (bmOutcome σ v) hk hext

end PNP.Lutz90ResourceCategoryAndBanachCore
