/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lutz (1997) Core: Clocked Oracle Computation, `Δ_2^P`-Martingales, and Extended Lowness

This module establishes the concrete computational, measure-theoretic, and lowness foundations
for Jack H. Lutz, *"Observations on Measure and Lowness for Δ₂^P"*, *Theory of Computing Systems*
**30**(4):429–442, 1997 (`doi:10.1007/s002240000060`; preliminary version in *13th STACS '96*,
LNCS 1046, pp. 87–97, 1996, `doi:10.1007/3-540-60922-9_8`):

1. **Section 1 — Binary Words, Length-Lex Order, Codecs, and Resource Bounds:**
   - Binary words `Word := List Bool`, languages `Lang := Word → Bool`, oracles `Oracle`,
     disjoint oracle join `joinOracle`, length-lexicographic bijection `wordToNat`/`natToWord`,
     characteristic prefixes `charPrefix`, self-delimiting pairing `pairWord`/`unpairWord`,
     uniform length enumeration `wordsOfLen`, and explicit `PolyBound`/`ExpBound` structures.
2. **Section 2 — Concrete Budget-Clocked Oracle Combinator Programs (`LutzProg`):**
   - Countable 9-constructor oracle combinator language `LutzProg` over structured values
     `LutzVal` (supporting booleans, naturals, binary words, exact rationals `ℚ`, pairs, and
     lists) with explicit bit-size accounting `valSize`, partial-oracle evaluation `evalProg`,
     exact query traces `queriesProg`, oracle-free table-driven universal simulation `simTable`,
     injective Cantor-paired encoding `encodeProg`/`decodeProg`, strict budget-consumption and
     output/query-length bounds, oracle-locality congruence, table-lookup soundness and
     completeness, and environment-preserving oracle substitution `substOracle`.
3. **Section 3 — Concrete Clocked Complexity Classes and Canonical `NP`-Complete `satOracle`:**
   - Concrete clocked definitions of `InP`, `InNP`, `InCoNP`, `InDelta2P`, `InSigmaP`, `InPiP`,
     `InPH`, `InE`, `InEXP`, `InPLinear`, `InPLog`, `InPPoly`, `IsSparse`, `IsTally`, and
     `IsCensusSparse`, together with the canonical computable `NP`-complete oracle `satOracle`
     and structural closure theorems (`inP_of_inP_oracle`, `inP_joinOracle_left/right`,
     `inSigmaP_zero_iff`, `inSigmaP_one_iff`, `inSigmaP_mono`).
4. **Section 4 — Pure-`ℚ` Martingales, Kraft Conservation, Ville Inequality, and Measures:**
   - Pure-`ℚ` `Martingale` structure, `Succeeds`, exact Kraft conservation
     (`martingale_kraft_conservation`), stopping-time martingale `stopAt`, exact Ville prefix
     exceedance inequality (`martingale_ville_prefix_bound`), clocked `PTimeMartingale`,
     `Delta2PMartingale`, `P2TimeMartingale`, and `ETimeMartingale`, measures `HasPMeasureZero`,
     `HasDelta2PMeasureZero`, `HasP2MeasureZero`, `HasEMeasureZero`, randomness predicates
     `IsPRandom` and `IsDelta2PRandom`, inclusion chains, and finite-union closure.
5. **Section 5 — Low, Extended Low, and Extended High Hierarchies:**
   - Arbitrary-oracle lowness `IsLowFor`, `LowNP`, `LowDelta2P`, `LowSigmaP`, Schöning's
     Low Hierarchy `InLowHier` (`L_k`), Balcázar–Book–Schöning's Extended Low Hierarchy
     `InEL` (`EL_k`), delta-level extended lowness `InEL2Delta` (`EL_2^Δ`), and the Extended
     High Hierarchy `InEH` (`EH_k`).
-/

set_option autoImplicit false

namespace PNP.Lutz97

section ArithHelpers
private theorem mul_add_div_mod {m x r : ℕ} (hr : r < m) :
    (m * x + r) / m = x ∧ (m * x + r) % m = r :=
  ⟨by rw [Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
private theorem pred_div2_lt {n : ℕ} (hn : n ≠ 0) : (n - 1) / 2 < n :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)
private theorem div_lt_nz {k m : ℕ} (hk : k ≠ 0) (hm : 1 < m) : k / m < k :=
  Nat.div_lt_self (Nat.pos_of_ne_zero hk) hm
private theorem div9_lt {k : ℕ} (hk : k ≠ 0) : k / 9 < k := div_lt_nz hk (by decide)
private theorem unpair_lt_of_lt {a b : ℕ} (h : a < b) :
    (Nat.unpair a).1 < b ∧ (Nat.unpair a).2 < b :=
  ⟨Nat.lt_of_le_of_lt (Nat.unpair_left_le a) h, Nat.lt_of_le_of_lt (Nat.unpair_right_le a) h⟩
private theorem exp_dom_le (c k m : ℕ) (hm : 1 ≤ m) : c + m * k ≤ (c + k + 1) * m := by
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm k m]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right c hm) _) (Nat.le_add_right _ _)
private theorem log2_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ (k + 1)) : Nat.log2 n ≤ k := by
  by_cases hn : n = 0
  · rw [hn]; exact Nat.zero_le k
  · exact Nat.lt_succ_iff.mp (Nat.lt_of_not_ge fun hge =>
      Nat.not_lt_of_ge ((Nat.pow_le_pow_right (Nat.succ_pos 1) hge).trans (Nat.log2_self_le hn)) h)
private theorem min_lt_succ (a b : ℕ) : min a b < b + 1 :=
  Nat.lt_succ_of_le (Nat.min_le_right a b)
private theorem rat_valSize_arith {a b c d e f : ℕ}
    (he : e ≤ max (a + d + 1) (c + b + 1) + 1) (hf : f ≤ b + d + 1) :
    e + f + 2 ≤ 2 * (a + b + 2 + (c + d + 2)) + 6 := by
  rcases le_total (a + d + 1) (c + b + 1) with h | h
  · rw [max_eq_right h] at he; omega
  · rw [max_eq_left h] at he; omega
private theorem simArgs_size_arith {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    d + 5 ≤ a + (b + (d + c + 1) + 1) + 1 := by omega
private theorem rat_add_bud_le {g₁ g₂ L s1 s2 s3 : ℕ}
    (hs1 : s1 ≤ L + 1 + g₁) (hs2 : s2 ≤ L + 1 + g₂) (hs3 : s3 ≤ 2 * (s1 + s2) + 6) :
    g₁ + g₂ + s1 + s2 + 2 + (s3 + 1) + 1 ≤ 6 * (g₁ + g₂ + L) + 20 := by omega
end ArithHelpers

/-! ## Section 1: Binary Words, Length-Lex Order, Codecs, and Resource Bounds -/

/-- Binary strings over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language represented by its Boolean characteristic function `{0,1}* → Bool`. -/
abbrev Lang : Type := Word → Bool

/-- An oracle over binary query strings `{0,1}* → Bool`. -/
abbrev Oracle : Type := Word → Bool

/-- The everywhere-`false` empty oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Disjoint union `A ⊕ B` of two oracles: `false :: x ↦ A x`, `true :: x ↦ B x`. -/
def joinOracle (A B : Oracle) : Oracle
  | [] => false
  | false :: x => A x
  | true :: x => B x

/-- Querying `joinOracle A B` on `false :: x` returns `A x`. -/
@[simp] theorem joinOracle_left (A B : Oracle) (x : Word) :
    joinOracle A B (false :: x) = A x := rfl

/-- Querying `joinOracle A B` on `true :: x` returns `B x`. -/
@[simp] theorem joinOracle_right (A B : Oracle) (x : Word) :
    joinOracle A B (true :: x) = B x := rfl

/-- Standard length-lexicographic bijective base-2 encoding of `{0,1}*` onto `ℕ`:
`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, …. -/
def wordToNat (w : Word) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

/-- `wordToNat [] = 0`. -/
@[simp] theorem wordToNat_nil : wordToNat [] = 0 := rfl

/-- Appending one bit updates `wordToNat` by `2 * wordToNat w + (1 or 2)`. -/
theorem wordToNat_append_singleton (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 2 else 1 := by
  simp [wordToNat, List.foldl_append]

/-- Inverse of `wordToNat`, decoding each `n : ℕ` into its unique length-lexicographic word. -/
def natToWord (n : ℕ) : Word :=
  if _h : n = 0 then []
  else natToWord ((n - 1) / 2) ++ [decide ((n - 1) % 2 = 1)]
termination_by n
decreasing_by exact pred_div2_lt ‹_›

/-- `natToWord 0 = []`. -/
@[simp] theorem natToWord_zero : natToWord 0 = [] := by
  unfold natToWord; rfl

/-- Unfolding equation for `natToWord` on successor natural numbers. -/
theorem natToWord_succ (n : ℕ) :
    natToWord (n + 1) = natToWord (n / 2) ++ [decide (n % 2 = 1)] := by
  conv_lhs => unfold natToWord
  simp

/-- Round-trip law: `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => exact natToWord_zero
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton]
    cases b with
    | false =>
      have hdm := mul_add_div_mod (x := wordToNat w) (r := 0) (m := 2) (by decide)
      rw [Nat.add_zero] at hdm
      simp only [Bool.false_eq_true, ↓reduceIte, natToWord_succ, hdm.1, hdm.2, ih]; rfl
    | true =>
      have hdm := mul_add_div_mod (x := wordToNat w) (r := 1) (m := 2) (by decide)
      simp only [↓reduceIte, natToWord_succ, hdm.1, hdm.2, ih]; rfl

/-- Round-trip law: `wordToNat (natToWord n) = n`. -/
@[simp] theorem wordToNat_natToWord (n : ℕ) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [natToWord_zero]; rfl
    | succ m =>
      rw [natToWord_succ, wordToNat_append_singleton,
        ih (m / 2) (Nat.lt_succ_of_le (Nat.div_le_self m 2))]
      have hd := Nat.div_add_mod m 2
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · rw [hm, Nat.add_zero] at hd; rw [hm]; exact congrArg (· + 1) hd
      · rw [hm] at hd; rw [hm]; exact congrArg (· + 1) hd

/-- Injectivity of `natToWord`. -/
theorem natToWord_injective : Function.Injective natToWord := fun _ _ h => by
  have h' := congrArg wordToNat h; rw [wordToNat_natToWord, wordToNat_natToWord] at h'; exact h'

/-- Injectivity of `wordToNat`. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun _ _ h => by
  have h' := congrArg natToWord h; rw [natToWord_wordToNat, natToWord_wordToNat] at h'; exact h'

/-- Strict upper bound `wordToNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem wordToNat_succ_lt_two_pow_succ (w : Word) : wordToNat w + 1 < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Upper bound `wordToNat w < 2 ^ (w.length + 1)`. -/
theorem wordToNat_lt_two_pow_succ (w : Word) : wordToNat w < 2 ^ (w.length + 1) :=
  Nat.lt_of_succ_lt (wordToNat_succ_lt_two_pow_succ w)

/-- Lower bound `2 ^ w.length - 1 ≤ wordToNat w`. -/
theorem two_pow_sub_one_le_wordToNat (w : Word) : 2 ^ w.length - 1 ≤ wordToNat w := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ,
      Nat.mul_comm _ 2]
    have h2 : 2 * 2 ^ w.length - 2 ≤ 2 * wordToNat w := by
      have := Nat.mul_le_mul_left 2 ih; rwa [Nat.mul_sub_left_distrib, Nat.mul_one] at this
    have h3 : 2 * 2 ^ w.length - 1 ≤ 2 * wordToNat w + 1 := by
      have hge2 : 2 ≤ 2 * 2 ^ w.length := Nat.mul_le_mul_left 2 Nat.one_le_two_pow
      rw [show 2 * 2 ^ w.length - 1 = 2 * 2 ^ w.length - 2 + 1 from Nat.sub_add_comm hge2 (m := 1)]
      exact Nat.add_le_add_right h2 1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact h3
    · exact Nat.le_trans h3 (Nat.le_succ _)

/-- Logarithmic length bound `(natToWord n).length ≤ Nat.log2 (n + 1)`. -/
theorem natToWord_length_le_log2 (n : ℕ) : (natToWord n).length ≤ Nat.log2 (n + 1) := by
  have h1 := two_pow_sub_one_le_wordToNat (natToWord n)
  rw [wordToNat_natToWord] at h1
  have hpow : 2 ^ (natToWord n).length ≤ n + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_two_pow (n := (natToWord n).length))).symm ▸
      Nat.add_le_add_right h1 1
  exact (Nat.le_log2 (Nat.succ_ne_zero n)).mpr hpow

/-- Linear length bound `(natToWord n).length ≤ n`. -/
theorem natToWord_length_le (n : ℕ) : (natToWord n).length ≤ n := by
  have h1 := two_pow_sub_one_le_wordToNat (natToWord n)
  rw [wordToNat_natToWord] at h1
  exact Nat.le_trans (Nat.le_sub_one_of_lt Nat.lt_two_pow_self) h1

/-- Length-`n` characteristic prefix `[A (natToWord 0), …, A (natToWord (n - 1))]` of a language. -/
def charPrefix (A : Lang) : ℕ → Word
  | 0 => []
  | n + 1 => charPrefix A n ++ [A (natToWord n)]

/-- `charPrefix A n` has exact length `n`. -/
@[simp] theorem charPrefix_length (A : Lang) (n : ℕ) : (charPrefix A n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [charPrefix, ih]

/-- Looking up index `i < n` in `charPrefix A n` returns `A (natToWord i)`. -/
theorem charPrefix_getD (A : Lang) {i n : ℕ} (hi : i < n) :
    (charPrefix A n).getD i false = A (natToWord i) := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    simp only [charPrefix]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · have hlen : i < (charPrefix A n).length := (charPrefix_length A n).symm ▸ hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
      exact ih hlt
    · have hle : (charPrefix A i).length ≤ i := Nat.le_of_eq (charPrefix_length A i)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, charPrefix_length,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Taking the first `k ≤ n` bits of `charPrefix A n` recovers `charPrefix A k`. -/
theorem charPrefix_take (A : Lang) {k n : ℕ} (hk : k ≤ n) :
    (charPrefix A n).take k = charPrefix A k := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hk]; rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle := Nat.lt_succ_iff.mp hlt
      rw [charPrefix, List.take_append_of_le_length ((charPrefix_length A n).symm ▸ hle)]
      exact ih hle
    · exact List.take_of_length_le (Nat.le_of_eq (charPrefix_length A (n + 1)))

/-- Self-delimiting unary encoding `1^n 0` of `n : ℕ`. -/
def unary (n : ℕ) : Word := List.replicate n true ++ [false]

/-- Exact bit-length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n + 1 := by simp [unary]

/-- Parses a leading `unary n` prefix, returning `some (n, rest)` or `none`. -/
def parseUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : ℕ) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]; rfl

/-- Soundness of `parseUnary`: any successful parse splits `xs` as `unary n ++ rest`. -/
theorem parseUnary_sound :
    ∀ {xs : Word} {n : ℕ} {rest : Word}, parseUnary xs = some (n, rest) → xs = unary n ++ rest := by
  intro xs
  induction xs with
  | nil => intro _ _ h; cases h
  | cons b bs ih =>
    intro n rest h
    cases b with
    | false =>
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | true =>
      simp only [parseUnary, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨m, r⟩, hm, hp⟩
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      have hih := ih hm
      simp only [unary, List.replicate_succ, List.cons_append] at hih ⊢
      exact congrArg (List.cons true) hih

/-- Self-delimiting pairing of two binary words `x` and `w`. -/
def pairWord (x w : Word) : Word := unary x.length ++ x ++ w

/-- Parses `pairWord x w` back into `some (x, w)`, returning `none` if malformed. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Total first projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def fstWord (xs : Word) : Word := match unpairWord xs with | some p => p.1 | none => []

/-- Total second projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def sndWord (xs : Word) : Word := match unpairWord xs with | some p => p.2 | none => []

/-- Exact bit-length of `pairWord x w`: `2 * |x| + |w| + 1`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp only [pairWord, List.length_append, unary_length]
  rw [Nat.two_mul, Nat.add_right_comm x.length 1, Nat.add_right_comm _ 1]

/-- Round-trip law: `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) : unpairWord (pairWord x w) = some (x, w) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  have hle : x.length ≤ (x ++ w).length := List.length_append ▸ Nat.le_add_right _ _
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]

/-- Exact first projection on `pairWord x w`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by
  rw [fstWord, unpairWord_pairWord]

/-- Exact second projection on `pairWord x w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by
  rw [sndWord, unpairWord_pairWord]

/-- `fstWord xs` is never longer than `xs`. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord unpairWord
  cases hp : parseUnary xs with
  | none => exact Nat.zero_le _
  | some p =>
    rcases p with ⟨n, rest⟩
    by_cases hle : n ≤ rest.length
    · simp only [hle, ↓reduceIte, List.length_take, Nat.min_eq_left hle]
      rw [parseUnary_sound hp, List.length_append, unary_length]
      exact Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte]; exact Nat.zero_le _

/-- `sndWord xs` is never longer than `xs`. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord unpairWord
  cases hp : parseUnary xs with
  | none => exact Nat.zero_le _
  | some p =>
    rcases p with ⟨n, rest⟩
    by_cases hle : n ≤ rest.length
    · simp only [hle, ↓reduceIte, List.length_drop]
      rw [parseUnary_sound hp, List.length_append, unary_length]
      exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
    · simp only [hle, ↓reduceIte]; exact Nat.zero_le _

/-- Exact lexicographic enumeration of all `2 ^ k` binary words of length `k`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).map (false :: ·) ++ (wordsOfLen k).map (true :: ·)

/-- `wordsOfLen k` has exact length `2 ^ k`. -/
@[simp] theorem wordsOfLen_length (k : ℕ) : (wordsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordsOfLen, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ,
      Nat.mul_two]

/-- Membership in `wordsOfLen k` characterizes exact length `k`. -/
theorem mem_wordsOfLen_iff (k : ℕ) (w : Word) : w ∈ wordsOfLen k ↔ w.length = k := by
  induction k generalizing w with
  | zero => cases w <;> simp [wordsOfLen]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b ws => cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen k` has no duplicate words. -/
theorem wordsOfLen_nodup (k : ℕ) : (wordsOfLen k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro u hu v hv heq
    rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
    simp at heq

/-- Suffix expansion of `wordsOfLen (k + 1)`: appending `false` or `true` to `wordsOfLen k`
produces a permutation of `wordsOfLen (k + 1)`. -/
theorem wordsOfLen_succ_perm_append (k : ℕ) :
    List.Perm (wordsOfLen (k + 1))
      ((wordsOfLen k).map (· ++ [false]) ++ (wordsOfLen k).map (· ++ [true])) := by
  refine (List.perm_ext_iff_of_nodup (wordsOfLen_nodup (k + 1)) ?_).mpr ?_
  · rw [List.nodup_append]
    refine ⟨(wordsOfLen_nodup k).map (fun _ _ h => List.append_cancel_right h),
      (wordsOfLen_nodup k).map (fun _ _ h => List.append_cancel_right h), ?_⟩
    intro u hu v hv heq
    rcases List.mem_map.mp hu with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨b, _, rfl⟩
    have hlast := congrArg List.getLast? heq
    simp at hlast
  · intro w
    rw [mem_wordsOfLen_iff, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · intro hlen
      cases w using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton u b =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
        cases b
        · exact Or.inl ⟨u, (mem_wordsOfLen_iff k u).mpr hlen, rfl⟩
        · exact Or.inr ⟨u, (mem_wordsOfLen_iff k u).mpr hlen, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [(mem_wordsOfLen_iff k u).mp hu]
      · simp [(mem_wordsOfLen_iff k u).mp hu]

/-- Explicit polynomial resource bound `eval n = c * (n + 1) ^ k`. -/
structure PolyBound where
  -- Leading multiplicative constant `c`.
  c : ℕ
  -- Polynomial degree exponent `k`.
  k : ℕ
  deriving DecidableEq, Repr

/-- Evaluates `p : PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ := p.c * (n + 1) ^ p.k

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.k)

/-- Pointwise upper bound on the sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.c + q.c, max p.k q.k⟩

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : ℕ) : p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hp : (n + 1) ^ p.k ≤ (n + 1) ^ max p.k q.k := Nat.pow_le_pow_right h1 (le_max_left _ _)
  have hq : (n + 1) ^ q.k ≤ (n + 1) ^ max p.k q.k := Nat.pow_le_pow_right h1 (le_max_right _ _)
  calc
    p.eval n + q.eval n = p.c * (n + 1) ^ p.k + q.c * (n + 1) ^ q.k := rfl
    _ ≤ p.c * (n + 1) ^ max p.k q.k + q.c * (n + 1) ^ max p.k q.k :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)
    _ = (p.add q).eval n := by simp [PolyBound.add, PolyBound.eval, Nat.add_mul]

/-- Exact product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.c * q.c, p.k + q.k⟩

/-- `p.eval n * q.eval n = (p.mul q).eval n`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : ℕ) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  simp only [PolyBound.mul, PolyBound.eval, Nat.pow_add]
  rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ p.k), ← Nat.mul_assoc]

/-- Composition upper bound for `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (q.c + 1) ^ p.k, p.k * q.k⟩

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp (p q : PolyBound) (n : ℕ) : p.eval (q.eval n) ≤ (p.comp q).eval n := by
  have hbase : q.eval n + 1 ≤ (q.c + 1) * (n + 1) ^ q.k := by
    rw [PolyBound.eval, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos n)) _
  calc
    p.eval (q.eval n) = p.c * (q.eval n + 1) ^ p.k := rfl
    _ ≤ p.c * ((q.c + 1) * (n + 1) ^ q.k) ^ p.k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = p.c * (q.c + 1) ^ p.k * ((n + 1) ^ q.k) ^ p.k := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ = (p.comp q).eval n := by
      simp only [PolyBound.comp, PolyBound.eval, ← Nat.pow_mul, Nat.mul_comm q.k p.k]

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : ℕ) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `c * (n + 1)`. -/
def PolyBound.linear (c : ℕ) : PolyBound := ⟨c, 1⟩

/-- Explicit exponential bound `eval n = 2 ^ (c * (n + 1) ^ k)`. -/
structure ExpBound where
  -- Exponent multiplier `c`.
  c : ℕ
  -- Exponent degree `k` (`k = 1` gives `2^{O(n)}` = `E`; arbitrary `k` gives `2^{n^{O(1)}}` = `EXP`).
  k : ℕ
  deriving DecidableEq, Repr

/-- Evaluates `e : ExpBound` at input length `n`. -/
def ExpBound.eval (e : ExpBound) (n : ℕ) : ℕ := 2 ^ (e.c * (n + 1) ^ e.k)

/-- Monotonicity of `ExpBound.eval`. -/
theorem ExpBound.eval_mono (e : ExpBound) {a b : ℕ} (h : a ≤ b) : e.eval a ≤ e.eval b :=
  Nat.pow_le_pow_right (Nat.succ_pos 1)
    (Nat.mul_le_mul_left e.c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) e.k))

/-- Converts a `PolyBound` into a dominating `ExpBound` with exponent degree `1`. -/
def PolyBound.toExpBound (p : PolyBound) : ExpBound := ⟨p.c + p.k + 1, 1⟩

/-- Every polynomial bound is dominated by `p.toExpBound`. -/
theorem PolyBound.eval_le_toExpBound (p : PolyBound) (n : ℕ) :
    p.eval n ≤ p.toExpBound.eval n := by
  have h1 : p.c ≤ 2 ^ p.c := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h3 : (n + 1) ^ p.k ≤ 2 ^ ((n + 1) * p.k) :=
    (Nat.pow_le_pow_left h2 p.k).trans (le_of_eq (Nat.pow_mul 2 (n + 1) p.k).symm)
  calc
    p.eval n = p.c * (n + 1) ^ p.k := rfl
    _ ≤ 2 ^ p.c * 2 ^ ((n + 1) * p.k) := Nat.mul_le_mul h1 h3
    _ = 2 ^ (p.c + (n + 1) * p.k) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((p.c + p.k + 1) * (n + 1) ^ 1) := by
      rw [Nat.pow_one]
      exact Nat.pow_le_pow_right (Nat.succ_pos 1) (exp_dom_le p.c p.k (n + 1) (Nat.succ_pos n))
    _ = p.toExpBound.eval n := rfl

/-! ## Section 2: Concrete Budget-Clocked Oracle Combinator Programs (`LutzProg`) -/

/-- Structured runtime values manipulated by clocked oracle programs `LutzProg`. -/
inductive LutzVal : Type where
  -- Empty unit sentinel.
  | nil : LutzVal
  -- Boolean truth value.
  | bool : Bool → LutzVal
  -- Nonnegative integer.
  | nat : ℕ → LutzVal
  -- Binary word.
  | word : Word → LutzVal
  -- Exact rational number `ℚ`.
  | rat : ℚ → LutzVal
  -- Ordered pair of values.
  | pair : LutzVal → LutzVal → LutzVal
  -- Finite list of values.
  | list : List LutzVal → LutzVal

/-- Explicit encoding of `ℤ` into `ℕ`. -/
def encodeInt : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- Inverse decoding of `ℕ` into `ℤ`. -/
def decodeInt (k : ℕ) : ℤ :=
  if k % 2 = 0 then .ofNat (k / 2) else .negSucc (k / 2)

/-- Round-trip law `decodeInt (encodeInt z) = z`. -/
@[simp] theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat n =>
    have hdm := mul_add_div_mod (x := n) (r := 0) (m := 2) (by decide)
    rw [Nat.add_zero] at hdm
    simp only [encodeInt, decodeInt, hdm.2, ↓reduceIte, hdm.1]
  | negSucc n =>
    have hdm := mul_add_div_mod (x := n) (r := 1) (m := 2) (by decide)
    simp only [encodeInt, decodeInt, hdm.2, hdm.1, one_ne_zero, ↓reduceIte]

/-- Explicit encoding of `ℚ` into `ℕ` via `(encodeInt q.num, q.den)`. -/
def encodeRat (q : ℚ) : ℕ := Nat.pair (encodeInt q.num) q.den

/-- Inverse decoding of `ℕ` into `ℚ`. -/
def decodeRat (k : ℕ) : ℚ :=
  let (a, b) := Nat.unpair k
  (decodeInt a : ℚ) / (b : ℚ)

/-- Round-trip law `decodeRat (encodeRat q) = q`. -/
@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by
  simp only [decodeRat, encodeRat, Nat.unpair_pair, decodeInt_encodeInt]
  exact Rat.num_div_den q

/-- Explicit encoding of `LutzVal` into `ℕ` via tagged Cantor pairing. -/
def encodeVal : LutzVal → ℕ
  | .nil => 0
  | .bool b => 7 * (if b then 1 else 0) + 1
  | .nat n => 7 * n + 2
  | .word w => 7 * wordToNat w + 3
  | .rat q => 7 * encodeRat q + 4
  | .pair a b => 7 * Nat.pair (encodeVal a) (encodeVal b) + 5
  | .list xs => 7 * encodeValList xs + 6
where
  -- Encode a list of `LutzVal`s into `ℕ`.
  encodeValList : List LutzVal → ℕ
    | [] => 0
    | x :: xs => Nat.pair (encodeVal x) (encodeValList xs) + 1

/-- Inverse total decoding of `ℕ` into `LutzVal`. -/
def decodeVal (k : ℕ) : LutzVal :=
  if k = 0 then .nil
  else
    let q := k / 7
    match k % 7 with
    | 1 => .bool (decide (q ≠ 0))
    | 2 => .nat q
    | 3 => .word (natToWord q)
    | 4 => .rat (decodeRat q)
    | 5 => .pair (decodeVal (Nat.unpair q).1) (decodeVal (Nat.unpair q).2)
    | 6 => .list (decodeValList q)
    | _ => .nil
termination_by k
decreasing_by
  · exact (unpair_lt_of_lt (div_lt_nz ‹_› (by decide))).1
  · exact (unpair_lt_of_lt (div_lt_nz ‹_› (by decide))).2
  · exact div_lt_nz ‹_› (by decide)
where
  -- Decode a list of `LutzVal`s from `ℕ`.
  decodeValList (m : ℕ) : List LutzVal :=
    if m = 0 then []
    else decodeVal (Nat.unpair (m - 1)).1 :: decodeValList (Nat.unpair (m - 1)).2
  termination_by m
  decreasing_by
    · exact (unpair_lt_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero ‹_›) Nat.zero_lt_one)).1
    · exact (unpair_lt_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero ‹_›) Nat.zero_lt_one)).2

/-- Round-trip law `decodeVal (encodeVal v) = v`. -/
@[simp] theorem decodeVal_encodeVal (v : LutzVal) : decodeVal (encodeVal v) = v := by
  match v with
  | .nil => unfold decodeVal; rfl
  | .bool b => unfold decodeVal; cases b <;> rfl
  | .nat n =>
    unfold decodeVal
    have hdm := mul_add_div_mod (x := n) (r := 2) (m := 7) (by decide)
    simp only [encodeVal, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2]
  | .word w =>
    unfold decodeVal
    have hdm := mul_add_div_mod (x := wordToNat w) (r := 3) (m := 7) (by decide)
    simp only [encodeVal, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, natToWord_wordToNat]
  | .rat q =>
    unfold decodeVal
    have hdm := mul_add_div_mod (x := encodeRat q) (r := 4) (m := 7) (by decide)
    simp only [encodeVal, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, decodeRat_encodeRat]
  | .pair a b =>
    conv_lhs => unfold decodeVal
    have hdm := mul_add_div_mod (x := Nat.pair (encodeVal a) (encodeVal b)) (r := 5) (m := 7)
      (by decide)
    simp only [encodeVal, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, Nat.unpair_pair]
    rw [decodeVal_encodeVal a, decodeVal_encodeVal b]
  | .list xs =>
    conv_lhs => unfold decodeVal
    have hdm := mul_add_div_mod (x := encodeVal.encodeValList xs) (r := 6) (m := 7) (by decide)
    simp only [encodeVal, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2]
    exact congrArg LutzVal.list (decodeValList_encodeValList xs)
where
  decodeValList_encodeValList : ∀ xs : List LutzVal,
      decodeVal.decodeValList (encodeVal.encodeValList xs) = xs
    | [] => by unfold decodeVal.decodeValList; rfl
    | x :: xs => by
      conv_lhs => unfold decodeVal.decodeValList
      simp only [encodeVal.encodeValList, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Nat.unpair_pair]
      rw [decodeVal_encodeVal x, decodeValList_encodeValList xs]

/-- Decidable equality on `LutzVal` induced by injective `encodeVal`. -/
instance : DecidableEq LutzVal := fun a b =>
  decidable_of_iff (encodeVal a = encodeVal b)
    ⟨fun h => by
      have h' := congrArg decodeVal h
      rw [decodeVal_encodeVal, decodeVal_encodeVal] at h'; exact h',
     congrArg encodeVal⟩

/-- Explicit bit-length / representation size of a `LutzVal` (always `≥ 1`). -/
def valSize : LutzVal → ℕ
  | .nil => 1
  | .bool _ => 1
  | .nat n => Nat.log2 n + 1
  | .word w => w.length + 1
  | .rat q => Nat.log2 q.num.natAbs + Nat.log2 q.den + 2
  | .pair a b => valSize a + valSize b + 1
  | .list xs => valSizeList xs
where
  -- Bit-size of a list of `LutzVal` values.
  valSizeList : List LutzVal → ℕ
    | [] => 1
    | x :: xs => valSize x + valSizeList xs + 1

/-- Every `LutzVal` has bit-size at least `1`. -/
theorem valSize_pos : ∀ v : LutzVal, 1 ≤ valSize v
  | .nil => le_refl 1
  | .bool _ => le_refl 1
  | .nat _ => by simp [valSize]
  | .word _ => by simp [valSize]
  | .rat _ => by simp [valSize]
  | .pair _ _ => by simp [valSize]
  | .list xs => by cases xs <;> simp [valSize, valSize.valSizeList]

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ha) h))).mpr
      ((Nat.log2_self_le ha).trans h)

private theorem log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  apply log2_le_of_lt_two_pow
  calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
        Nat.mul_lt_mul'' Nat.lt_log2_self Nat.lt_log2_self
    _ = 2 ^ (Nat.log2 a + Nat.log2 b + 1 + 1) := by
        rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)

private theorem log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ max (Nat.log2 a) (Nat.log2 b) + 1 := by
  apply log2_le_of_lt_two_pow
  set m := max (Nat.log2 a) (Nat.log2 b) + 1
  have ha : a < 2 ^ m := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.add_le_add_right (le_max_left _ _) 1))
  have hb : b < 2 ^ m := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.add_le_add_right (le_max_right _ _) 1))
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.add_lt_add ha hb

/-- Bit-size bound for rational addition `p + q`. -/
theorem valSize_rat_add (p q : ℚ) :
    valSize (.rat (p + q)) ≤ 2 * (valSize (.rat p) + valSize (.rat q)) + 6 := by
  have hpd : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hpq : ((p + q).num : ℚ) / ((p + q).den : ℚ) =
      ((p.num : ℚ) * (q.den : ℚ) + (q.num : ℚ) * (p.den : ℚ)) / ((p.den : ℚ) * (q.den : ℚ)) := by
    rw [Rat.num_div_den (p + q)]
    conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
    rw [div_add_div _ _ hpd hqd, mul_comm (p.den : ℚ) (q.num : ℚ)]
  have hcross_q : ((p + q).num : ℚ) * ((p.den : ℚ) * (q.den : ℚ)) =
      ((p.num : ℚ) * (q.den : ℚ) + (q.num : ℚ) * (p.den : ℚ)) * ((p + q).den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr (p + q).den_nz) (mul_ne_zero hpd hqd)).mp hpq
  have hcross_z : (p + q).num * (p.den * q.den : ℤ) =
      (p.num * q.den + q.num * p.den) * (p + q).den := by exact_mod_cast hcross_q
  have hcross_n : (p + q).num.natAbs * (p.den * q.den) =
      (p.num * q.den + q.num * p.den).natAbs * (p + q).den := by
    have h := congrArg Int.natAbs hcross_z
    rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Int.natAbs_natCast] at h
  have hden : (p + q).den ≤ p.den * q.den := by
    have hdvd : (p + q).den ∣ (p + q).num.natAbs * (p.den * q.den) :=
      ⟨(p.num * q.den + q.num * p.den).natAbs, by rw [Nat.mul_comm (p + q).den]; exact hcross_n⟩
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero p.den_nz) (Nat.pos_of_ne_zero q.den_nz))
      ((p + q).reduced.symm.dvd_of_dvd_mul_left hdvd)
  have hnum : (p + q).num.natAbs ≤ p.num.natAbs * q.den + q.num.natAbs * p.den := by
    have hd : (p + q).num.natAbs ≤ (p.num * q.den + q.num * p.den).natAbs := by
      by_cases hzero : (p.num * q.den + q.num * p.den).natAbs = 0
      · rw [hzero, Nat.zero_mul] at hcross_n
        rw [(Nat.mul_eq_zero.mp hcross_n).resolve_right (Nat.mul_ne_zero p.den_nz q.den_nz)]
        exact Nat.zero_le _
      · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hzero)
          ((p + q).reduced.dvd_of_dvd_mul_right ⟨p.den * q.den, hcross_n.symm⟩)
    have htri := Int.natAbs_add_le (p.num * q.den) (q.num * p.den)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at htri
    exact Nat.le_trans hd htri
  have hlogN : Nat.log2 (p + q).num.natAbs ≤
      max (Nat.log2 p.num.natAbs + Nat.log2 q.den + 1)
        (Nat.log2 q.num.natAbs + Nat.log2 p.den + 1) + 1 :=
    ((log2_mono hnum).trans (log2_add_le _ _)).trans
      (Nat.add_le_add_right (max_le_max (log2_mul_le _ _) (log2_mul_le _ _)) 1)
  exact rat_valSize_arith hlogN ((log2_mono hden).trans (log2_mul_le _ _))

/-- Elementary non-recursive operations supported by `LutzProg`. -/
inductive LutzPrim : Type where
  -- First pair projection.
  | fst : LutzPrim
  -- Second pair projection.
  | snd : LutzPrim
  -- Boolean negation.
  | boolNot : LutzPrim
  -- Boolean conjunction.
  | boolAnd : LutzPrim
  -- Boolean disjunction.
  | boolOr : LutzPrim
  -- Boolean equality.
  | boolEq : LutzPrim
  -- Natural addition.
  | natAdd : LutzPrim
  -- Truncated natural subtraction.
  | natSub : LutzPrim
  -- Natural multiplication.
  | natMul : LutzPrim
  -- Natural integer division.
  | natDiv : LutzPrim
  -- Natural modulo.
  | natMod : LutzPrim
  -- Power of two `2 ^ k`.
  | natPow2 : LutzPrim
  -- Floor base-2 logarithm `Nat.log2 n`.
  | natLog2 : LutzPrim
  -- Strict natural comparison `a < b`.
  | natLt : LutzPrim
  -- Natural comparison `a ≤ b`.
  | natLe : LutzPrim
  -- Natural equality `a == b`.
  | natEq : LutzPrim
  -- Cantor pairing `Nat.pair a b`.
  | pairNat : LutzPrim
  -- Left Cantor unpairing `(Nat.unpair n).1`.
  | unpairNat1 : LutzPrim
  -- Right Cantor unpairing `(Nat.unpair n).2`.
  | unpairNat2 : LutzPrim
  -- Word length `w.length`.
  | wordLen : LutzPrim
  -- Length-lex encoding `wordToNat w`.
  | wordToNat : LutzPrim
  -- Length-lex decoding `natToWord n`.
  | natToWord : LutzPrim
  -- Prepend bit `b :: w`.
  | wordCons : LutzPrim
  -- Word concatenation `u ++ v`.
  | wordAppend : LutzPrim
  -- Word prefix `w.take k`.
  | wordTake : LutzPrim
  -- Word suffix `w.drop k`.
  | wordDrop : LutzPrim
  -- Bit lookup `w.getD i false`.
  | wordGetBit : LutzPrim
  -- Bit repetition `List.replicate k b`.
  | wordReplicate : LutzPrim
  -- Word equality `u == v`.
  | wordEq : LutzPrim
  -- Self-delimiting pairing `pairWord u v`.
  | pairWordOp : LutzPrim
  -- First projection `fstWord w`.
  | fstWordOp : LutzPrim
  -- Second projection `sndWord w`.
  | sndWordOp : LutzPrim
  -- Check whether `unpairWord w` succeeds.
  | isPairWord : LutzPrim
  -- List prepend `x :: xs`.
  | listCons : LutzPrim
  -- List head (or `.nil`).
  | listHead : LutzPrim
  -- List tail (or `.list []`).
  | listTail : LutzPrim
  -- List emptiness test.
  | listIsNil : LutzPrim
  -- List length `xs.length`.
  | listLen : LutzPrim
  -- List element access `xs.getD i .nil`.
  | listGet : LutzPrim
  -- List membership `decide (x ∈ xs)`.
  | listMem : LutzPrim
  -- List duplicate-freeness `decide xs.Nodup`.
  | listNodup : LutzPrim
  -- Table lookup returning `.pair (.bool found) (.bool ans)`.
  | tableLookup : LutzPrim
  -- Rational addition `p + q`.
  | ratAdd : LutzPrim
  -- Rational subtraction `p - q`.
  | ratSub : LutzPrim
  -- Rational multiplication `p * q`.
  | ratMul : LutzPrim
  -- Rational division `p / q` (returns `0` on `q = 0`).
  | ratDiv : LutzPrim
  -- Rational comparison `p ≤ q`.
  | ratLe : LutzPrim
  -- Strict rational comparison `p < q`.
  | ratLt : LutzPrim
  -- Embed natural as rational `(n : ℚ)`.
  | ratOfNat : LutzPrim
  -- Rational fraction `(a : ℚ) / (b : ℚ)` from `(a, b) : ℕ × ℕ`.
  | ratMk : LutzPrim
  deriving DecidableEq

/-- Lookup a binary word query `q` in a finite association list encoded as `List LutzVal`
entries of the form `.pair (.word q') (.bool b)`. -/
def lookupTable : List LutzVal → Word → Option Bool
  | [], _ => none
  | .pair (.word q') (.bool b) :: rest, q => if q' == q then some b else lookupTable rest q
  | _ :: rest, q => lookupTable rest q

/-- Evaluates an elementary primitive `LutzPrim` on a `LutzVal`. -/
def evalPrim : LutzPrim → LutzVal → LutzVal
  | .fst, .pair a _ => a
  | .snd, .pair _ b => b
  | .boolNot, .bool b => .bool (!b)
  | .boolAnd, .pair (.bool a) (.bool b) => .bool (a && b)
  | .boolOr, .pair (.bool a) (.bool b) => .bool (a || b)
  | .boolEq, .pair (.bool a) (.bool b) => .bool (a == b)
  | .natAdd, .pair (.nat a) (.nat b) => .nat (a + b)
  | .natSub, .pair (.nat a) (.nat b) => .nat (a - b)
  | .natMul, .pair (.nat a) (.nat b) => .nat (a * b)
  | .natDiv, .pair (.nat a) (.nat b) => .nat (a / b)
  | .natMod, .pair (.nat a) (.nat b) => .nat (a % b)
  | .natPow2, .nat k => .nat (2 ^ k)
  | .natLog2, .nat n => .nat (Nat.log2 n)
  | .natLt, .pair (.nat a) (.nat b) => .bool (decide (a < b))
  | .natLe, .pair (.nat a) (.nat b) => .bool (decide (a ≤ b))
  | .natEq, .pair (.nat a) (.nat b) => .bool (decide (a = b))
  | .pairNat, .pair (.nat a) (.nat b) => .nat (Nat.pair a b)
  | .unpairNat1, .nat n => .nat (Nat.unpair n).1
  | .unpairNat2, .nat n => .nat (Nat.unpair n).2
  | .wordLen, .word w => .nat w.length
  | .wordToNat, .word w => .nat (wordToNat w)
  | .natToWord, .nat n => .word (natToWord n)
  | .wordCons, .pair (.bool b) (.word w) => .word (b :: w)
  | .wordAppend, .pair (.word u) (.word v) => .word (u ++ v)
  | .wordTake, .pair (.nat k) (.word w) => .word (w.take k)
  | .wordDrop, .pair (.nat k) (.word w) => .word (w.drop k)
  | .wordGetBit, .pair (.word w) (.nat i) => .bool (w.getD i false)
  | .wordReplicate, .pair (.nat k) (.bool b) => .word (List.replicate k b)
  | .wordEq, .pair (.word u) (.word v) => .bool (u == v)
  | .pairWordOp, .pair (.word u) (.word v) => .word (pairWord u v)
  | .fstWordOp, .word w => .word (fstWord w)
  | .sndWordOp, .word w => .word (sndWord w)
  | .isPairWord, .word w => .bool (unpairWord w).isSome
  | .listCons, .pair x (.list xs) => .list (x :: xs)
  | .listHead, .list (x :: _) => x
  | .listTail, .list (_ :: xs) => .list xs
  | .listTail, .list [] => .list []
  | .listIsNil, .list xs => .bool xs.isEmpty
  | .listLen, .list xs => .nat xs.length
  | .listGet, .pair (.list xs) (.nat i) => xs.getD i .nil
  | .listMem, .pair x (.list xs) => .bool (decide (x ∈ xs))
  | .listNodup, .list xs => .bool (decide xs.Nodup)
  | .tableLookup, .pair (.list tbl) (.word q) =>
    match lookupTable tbl q with
    | some b => .pair (.bool true) (.bool b)
    | none => .pair (.bool false) (.bool false)
  | .ratAdd, .pair (.rat p) (.rat q) => .rat (p + q)
  | .ratSub, .pair (.rat p) (.rat q) => .rat (p - q)
  | .ratMul, .pair (.rat p) (.rat q) => .rat (p * q)
  | .ratDiv, .pair (.rat p) (.rat q) => .rat (if q = 0 then 0 else p / q)
  | .ratLe, .pair (.rat p) (.rat q) => .bool (decide (p ≤ q))
  | .ratLt, .pair (.rat p) (.rat q) => .bool (decide (p < q))
  | .ratOfNat, .nat n => .rat (n : ℚ)
  | .ratMk, .pair (.nat a) (.nat b) => .rat ((a : ℚ) / (b : ℚ))
  | _, _ => .nil

/-- Concrete 9-constructor countable syntax for budget-clocked oracle programs. -/
inductive LutzProg : Type where
  -- Identity `v ↦ v`.
  | id : LutzProg
  -- Constant value `v ↦ c`.
  | constVal : LutzVal → LutzProg
  -- Elementary primitive `v ↦ evalPrim op v`.
  | prim : LutzPrim → LutzProg
  -- Sequential composition `P` then `Q`.
  | comp : LutzProg → LutzProg → LutzProg
  -- Pair construction `(P v, Q v)`.
  | mkPair : LutzProg → LutzProg → LutzProg
  -- Conditional branch `if C v then T v else F v`.
  | ite : LutzProg → LutzProg → LutzProg → LutzProg
  -- Bounded iteration `iter countP stepP`: runs `stepP` `countP v` times on `v`.
  | iter : LutzProg → LutzProg → LutzProg
  -- Atomic oracle membership query on `.word q ↦ O q`.
  | query : LutzProg
  -- Oracle-free table-driven universal simulator on `(code, (tbl, (arg, bud)))`.
  | simTable : LutzProg
  deriving DecidableEq

/-- Syntactic oracle-freeness predicate (`true` iff `P` contains no `.query` node). -/
def isOracleFree : LutzProg → Bool
  | .id => true
  | .constVal _ => true
  | .prim _ => true
  | .comp P Q => isOracleFree P && isOracleFree Q
  | .mkPair P Q => isOracleFree P && isOracleFree Q
  | .ite C T F => isOracleFree C && isOracleFree T && isOracleFree F
  | .iter C S => isOracleFree C && isOracleFree S
  | .query => false
  | .simTable => true

/-- Explicit bijective encoding of `LutzPrim` into `ℕ`. -/
def encodePrim : LutzPrim → ℕ
  | .fst => 0 | .snd => 1 | .boolNot => 2 | .boolAnd => 3 | .boolOr => 4 | .boolEq => 5
  | .natAdd => 6 | .natSub => 7 | .natMul => 8 | .natDiv => 9 | .natMod => 10
  | .natPow2 => 11 | .natLog2 => 12 | .natLt => 13 | .natLe => 14 | .natEq => 15
  | .pairNat => 16 | .unpairNat1 => 17 | .unpairNat2 => 18
  | .wordLen => 19 | .wordToNat => 20 | .natToWord => 21 | .wordCons => 22
  | .wordAppend => 23 | .wordTake => 24 | .wordDrop => 25 | .wordGetBit => 26
  | .wordReplicate => 27 | .wordEq => 28 | .pairWordOp => 29 | .fstWordOp => 30
  | .sndWordOp => 31 | .isPairWord => 32
  | .listCons => 33 | .listHead => 34 | .listTail => 35 | .listIsNil => 36
  | .listLen => 37 | .listGet => 38 | .listMem => 39 | .listNodup => 40 | .tableLookup => 41
  | .ratAdd => 42 | .ratSub => 43 | .ratMul => 44 | .ratDiv => 45
  | .ratLe => 46 | .ratLt => 47 | .ratOfNat => 48 | .ratMk => 49

/-- Inverse decoder of `encodePrim`. -/
def decodePrim : ℕ → LutzPrim
  | 0 => .fst | 1 => .snd | 2 => .boolNot | 3 => .boolAnd | 4 => .boolOr | 5 => .boolEq
  | 6 => .natAdd | 7 => .natSub | 8 => .natMul | 9 => .natDiv | 10 => .natMod
  | 11 => .natPow2 | 12 => .natLog2 | 13 => .natLt | 14 => .natLe | 15 => .natEq
  | 16 => .pairNat | 17 => .unpairNat1 | 18 => .unpairNat2
  | 19 => .wordLen | 20 => .wordToNat | 21 => .natToWord | 22 => .wordCons
  | 23 => .wordAppend | 24 => .wordTake | 25 => .wordDrop | 26 => .wordGetBit
  | 27 => .wordReplicate | 28 => .wordEq | 29 => .pairWordOp | 30 => .fstWordOp
  | 31 => .sndWordOp | 32 => .isPairWord
  | 33 => .listCons | 34 => .listHead | 35 => .listTail | 36 => .listIsNil
  | 37 => .listLen | 38 => .listGet | 39 => .listMem | 40 => .listNodup | 41 => .tableLookup
  | 42 => .ratAdd | 43 => .ratSub | 44 => .ratMul | 45 => .ratDiv
  | 46 => .ratLe | 47 => .ratLt | 48 => .ratOfNat | _ => .ratMk

/-- Round-trip law `decodePrim (encodePrim op) = op`. -/
@[simp] theorem decodePrim_encodePrim (op : LutzPrim) : decodePrim (encodePrim op) = op := by
  cases op <;> rfl

/-- Explicit encoding of `LutzProg` into `ℕ` via tagged Cantor pairing. -/
def encodeProg : LutzProg → ℕ
  | .id => 0
  | .constVal v => 9 * encodeVal v + 1
  | .prim op => 9 * encodePrim op + 2
  | .comp P Q => 9 * Nat.pair (encodeProg P) (encodeProg Q) + 3
  | .mkPair P Q => 9 * Nat.pair (encodeProg P) (encodeProg Q) + 4
  | .ite C T F => 9 * Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F)) + 5
  | .iter C S => 9 * Nat.pair (encodeProg C) (encodeProg S) + 6
  | .query => 7
  | .simTable => 8

/-- Inverse total decoding of `ℕ` into `LutzProg`. -/
def decodeProg (k : ℕ) : LutzProg :=
  if k = 0 then .id
  else
    let q := k / 9
    match k % 9 with
    | 1 => .constVal (decodeVal q)
    | 2 => .prim (decodePrim q)
    | 3 => .comp (decodeProg (Nat.unpair q).1) (decodeProg (Nat.unpair q).2)
    | 4 => .mkPair (decodeProg (Nat.unpair q).1) (decodeProg (Nat.unpair q).2)
    | 5 => .ite (decodeProg (Nat.unpair q).1)
        (decodeProg (Nat.unpair (Nat.unpair q).2).1)
        (decodeProg (Nat.unpair (Nat.unpair q).2).2)
    | 6 => .iter (decodeProg (Nat.unpair q).1) (decodeProg (Nat.unpair q).2)
    | 7 => .query
    | 8 => .simTable
    | _ => .id
termination_by k
decreasing_by
  all_goals with_reducible first
    | exact (unpair_lt_of_lt (div9_lt ‹_›)).1
    | exact (unpair_lt_of_lt (div9_lt ‹_›)).2
    | exact (unpair_lt_of_lt (unpair_lt_of_lt (div9_lt ‹_›)).2).1
    | exact (unpair_lt_of_lt (unpair_lt_of_lt (div9_lt ‹_›)).2).2

/-- Round-trip law `decodeProg (encodeProg P) = P`. -/
@[simp] theorem decodeProg_encodeProg (P : LutzProg) : decodeProg (encodeProg P) = P := by
  induction P with
  | id => unfold decodeProg; rfl
  | query => unfold decodeProg; rfl
  | simTable => unfold decodeProg; rfl
  | constVal v =>
    unfold decodeProg
    have hdm := mul_add_div_mod (x := encodeVal v) (r := 1) (m := 9) (by decide)
    simp only [encodeProg, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, decodeVal_encodeVal]
  | prim op =>
    unfold decodeProg
    have hdm := mul_add_div_mod (x := encodePrim op) (r := 2) (m := 9) (by decide)
    simp only [encodeProg, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, decodePrim_encodePrim]
  | comp P Q ihP ihQ =>
    conv_lhs => unfold decodeProg
    have hdm := mul_add_div_mod (x := Nat.pair (encodeProg P) (encodeProg Q)) (r := 3) (m := 9)
      (by decide)
    simp only [encodeProg, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, Nat.unpair_pair, ihP, ihQ]
  | mkPair P Q ihP ihQ =>
    conv_lhs => unfold decodeProg
    have hdm := mul_add_div_mod (x := Nat.pair (encodeProg P) (encodeProg Q)) (r := 4) (m := 9)
      (by decide)
    simp only [encodeProg, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, Nat.unpair_pair, ihP, ihQ]
  | ite C T F ihC ihT ihF =>
    conv_lhs => unfold decodeProg
    have hdm := mul_add_div_mod
      (x := Nat.pair (encodeProg C) (Nat.pair (encodeProg T) (encodeProg F))) (r := 5) (m := 9)
      (by decide)
    simp only [encodeProg, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, Nat.unpair_pair,
      ihC, ihT, ihF]
  | iter C S ihC ihS =>
    conv_lhs => unfold decodeProg
    have hdm := mul_add_div_mod (x := Nat.pair (encodeProg C) (encodeProg S)) (r := 6) (m := 9)
      (by decide)
    simp only [encodeProg, Nat.succ_ne_zero, ↓reduceIte, hdm.1, hdm.2, Nat.unpair_pair, ihC, ihS]

/-- Outcome of evaluating a `LutzProg` against a partial oracle `O : Word → Option Bool`. -/
inductive EvalRes : Type where
  -- Evaluation completed with value `v`.
  | done : LutzVal → EvalRes
  -- Evaluation paused on an unanswered oracle query `q`.
  | need : Word → EvalRes
  deriving DecidableEq

/-- Lifts a total oracle `A : Oracle` to a partial oracle `Word → Option Bool`. -/
def totalOracle (A : Oracle) : Word → Option Bool := fun q => some (A q)

/-- Extracts `(code, tbl, arg, bud)` from the tuple argument of `.simTable`. -/
def decodeSimArgs : LutzVal → Option (ℕ × List LutzVal × LutzVal × ℕ)
  | .pair (.nat code) (.pair (.list tbl) (.pair av (.nat bud))) => some (code, tbl, av, bud)
  | _ => none

private theorem decodeSimArgs_valSize_lt {v : LutzVal} {code : ℕ} {tbl : List LutzVal}
    {av : LutzVal} {bud : ℕ} (h : decodeSimArgs v = some (code, tbl, av, bud)) :
    valSize av + 5 ≤ valSize v := by
  cases v with
  | pair v1 v2 =>
    cases v1 with
    | nat n1 =>
      cases v2 with
      | pair v3 v4 =>
        cases v3 with
        | list l =>
          cases v4 with
          | pair av' v5 =>
            cases v5 with
            | nat n2 =>
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl, rfl, rfl⟩
              exact simArgs_size_arith (valSize_pos (.nat n1)) (valSize_pos (.list tbl))
                (valSize_pos (.nat bud))
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

mutual
  /-- Budget-clocked operational evaluator for `LutzProg` with partial oracle `O`, returning
  `some (res, remBudget)` on completion/pause or `none` on budget exhaustion or type mismatch. -/
  def evalProg (O : Word → Option Bool) : ℕ → LutzProg → LutzVal → Option (EvalRes × ℕ)
    | 0, _, _ => none
    | g + 1, .id, v => some (.done v, g)
    | g + 1, .constVal c, _ =>
      let cost := valSize c
      if cost ≤ g then some (.done c, g - cost) else none
    | g + 1, .prim op, v =>
      let out := evalPrim op v
      let cost := valSize out
      if cost ≤ g then some (.done out, g - cost) else none
    | g + 1, .comp P Q, v =>
      match evalProg O g P v with
      | none => none
      | some (.need q, g₁) => some (.need q, g₁)
      | some (.done w, g₁) => evalProg O (min g₁ g) Q w
    | g + 1, .mkPair P Q, v =>
      match evalProg O g P v with
      | none => none
      | some (.need q, g₁) => some (.need q, g₁)
      | some (.done a, g₁) =>
        match evalProg O (min g₁ g) Q v with
        | none => none
        | some (.need q, g₂) => some (.need q, g₂)
        | some (.done b, g₂) =>
          let cost := valSize a + valSize b + 1
          if cost ≤ g₂ then some (.done (.pair a b), g₂ - cost) else none
    | g + 1, .ite C T F, v =>
      match evalProg O g C v with
      | none => none
      | some (.need q, g₁) => some (.need q, g₁)
      | some (.done (.bool true), g₁) => evalProg O (min g₁ g) T v
      | some (.done (.bool false), g₁) => evalProg O (min g₁ g) F v
      | some (.done _, _) => none
    | g + 1, .iter countP stepP, v =>
      match evalProg O g countP v with
      | none => none
      | some (.need q, g₁) => some (.need q, g₁)
      | some (.done (.nat n), g₁) => evalIter O (min g₁ g) n stepP v
      | some (.done _, _) => none
    | g + 1, .query, .word q =>
      match O q with
      | some b => some (.done (.bool b), g)
      | none => some (.need q, g)
    | _ + 1, .query, _ => none
    | g + 1, .simTable, v =>
      match decodeSimArgs v with
      | none => none
      | some (code, tbl, av, bud) =>
        if bud + 4 ≤ g then
          let resVal : LutzVal :=
            match evalProg (lookupTable tbl) bud (decodeProg code) av with
            | none => .pair (.nat 0) .nil
            | some (.done out, _) => .pair (.nat 1) out
            | some (.need q, _) => .pair (.nat 2) (.word q)
          some (.done resVal, g - (bud + 4))
        else none
  termination_by g _ _ => g
  decreasing_by
    all_goals with_reducible first
      | exact Nat.lt_succ_self _
      | exact min_lt_succ _ _
      | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ 4) ‹_›)

  /-- Iterates `stepP` `n` times under strictly decreasing budget. -/
  def evalIter (O : Word → Option Bool) : ℕ → ℕ → LutzProg → LutzVal → Option (EvalRes × ℕ)
    | g, 0, _, v => some (.done v, g)
    | 0, _ + 1, _, _ => none
    | g + 1, n + 1, stepP, v =>
      match evalProg O g stepP v with
      | none => none
      | some (.need q, g₁) => some (.need q, g₁)
      | some (.done w, g₁) => evalIter O (min g₁ g) n stepP w
  termination_by g _ _ _ => g
  decreasing_by
    all_goals with_reducible first
      | exact Nat.lt_succ_self _
      | exact min_lt_succ _ _
end

/-- Convenience runner returning the output `LutzVal` against a total oracle `A`. -/
def runVal (A : Oracle) (g : ℕ) (P : LutzProg) (v : LutzVal) : Option LutzVal :=
  match evalProg (totalOracle A) g P v with
  | some (.done out, _) => some out
  | _ => none

/-- Convenience Boolean runner on a binary word input `x`. -/
def runBool (A : Oracle) (g : ℕ) (P : LutzProg) (x : Word) : Option Bool :=
  match runVal A g P (.word x) with
  | some (.bool b) => some b
  | _ => none

/-- Convenience natural runner on a binary word input `x`. -/
def runNat (A : Oracle) (g : ℕ) (P : LutzProg) (x : Word) : Option ℕ :=
  match runVal A g P (.word x) with
  | some (.nat n) => some n
  | _ => none

/-- Convenience word runner on a binary word input `x`. -/
def runWord (A : Oracle) (g : ℕ) (P : LutzProg) (x : Word) : Option Word :=
  match runVal A g P (.word x) with
  | some (.word w) => some w
  | _ => none

/-- Convenience rational runner on a binary word input `x`. -/
def runRat (A : Oracle) (g : ℕ) (P : LutzProg) (x : Word) : Option ℚ :=
  match runVal A g P (.word x) with
  | some (.rat q) => some q
  | _ => none

section EvalHelpers
private theorem some_snd_eq {α β : Type} {a a' : α} {b b' : β}
    (h : some (a, b) = some (a', b')) : b = b' := (Prod.mk.inj (Option.some.inj h)).2
private theorem no_done_eq_need {v : LutzVal} {q : Word} {r₁ r₂ : ℕ}
    (h : some (EvalRes.done v, r₁) = some (EvalRes.need q, r₂)) : False :=
  EvalRes.noConfusion (Prod.mk.inj (Option.some.inj h)).1
private theorem ite_some_eq {p : Prop} [Decidable p] {α : Type} {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p <;> simp only [hp, ↓reduceIte] at h
  · exact ⟨hp, Option.some.inj h⟩
  · cases h
private theorem ite_some_lt_succ {c g₀ r : ℕ} {a b : EvalRes}
    (h : (if c ≤ g₀ then some (a, g₀ - c) else none) = some (b, r)) : r < g₀ + 1 :=
  (Prod.mk.inj (ite_some_eq h).2).2 ▸ Nat.lt_succ_of_le (Nat.sub_le g₀ c)
private theorem ite_some_shift {c g₀ k r : ℕ} {a b : EvalRes}
    (h : (if c ≤ g₀ then some (a, g₀ - c) else none) = some (b, r)) :
    (if c ≤ g₀ + k then some (a, g₀ + k - c) else none) = some (b, r + k) := by
  rcases ite_some_eq h with ⟨hle, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  simp only [Nat.le_trans hle (Nat.le_add_right _ _), ↓reduceIte, Nat.sub_add_comm hle]
private theorem min_eq_left_lt {a b : ℕ} (h : a < b) : min a b = a := Nat.min_eq_left (Nat.le_of_lt h)
private theorem min_add_eq_left_lt {a b : ℕ} (h : a < b) (k : ℕ) : min (a + k) (b + k) = a + k :=
  Nat.min_eq_left (Nat.add_le_add_right (Nat.le_of_lt h) k)
private theorem size_cost_le {c g₂ g₀ v : ℕ} (hle : c ≤ g₂) (hg2 : g₂ ≤ g₀) :
    c ≤ v + (g₀ + 1 - (g₂ - c)) :=
  Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.sub_sub_self hle).symm)
    (Nat.sub_le_sub_right (Nat.le_trans hg2 (Nat.le_succ g₀)) _)) (Nat.le_add_left _ _)
private theorem size_need_le {s v g₀ g1 : ℕ} (h : s ≤ v + (g₀ - g1)) : s ≤ v + (g₀ + 1 - g1) :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_succ g₀) g1) v)
private theorem size_chain_le {s1 s2 v g₀ g1 r : ℕ} (h1 : s1 ≤ v + (g₀ - g1))
    (h2 : s2 ≤ s1 + (g1 - r)) (hg1 : g1 ≤ g₀) (hr : r ≤ g1) : s2 ≤ v + (g₀ + 1 - r) := by
  have h := Nat.le_trans h2 (Nat.add_le_add_right h1 (g1 - r))
  rw [Nat.add_assoc, ← Nat.add_sub_assoc hr, Nat.sub_add_cancel hg1] at h
  exact Nat.le_trans h (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_succ g₀) r) v)
private theorem size_skip_le {s2 v g₀ g1 r : ℕ} (h2 : s2 ≤ v + (g1 - r)) (hg1 : g1 ≤ g₀) :
    s2 ≤ v + (g₀ + 1 - r) :=
  Nat.le_trans h2 (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_trans hg1 (Nat.le_succ g₀)) r) v)
private theorem simTable_res_le {av v s bud rsim g₀ k : ℕ} (hvs : av + 5 ≤ v)
    (hle : bud + 4 ≤ g₀) (hs : s ≤ av + (bud - rsim)) (hk : k ≤ 3) :
    s + k ≤ v + (g₀ + 1 - (g₀ - (bud + 4))) := by
  have hd : g₀ + 1 - (g₀ - (bud + 4)) = bud + 5 := by
    rw [Nat.succ_sub (Nat.sub_le _ _), Nat.sub_sub_self hle]
  rw [hd]; omega
private theorem qbound_fail {qs : List Word} {v g₀ : ℕ} {e : Option (EvalRes × ℕ)}
    (hl : qs.length ≤ g₀) (hm : ∀ q ∈ qs, q.length < v + g₀) (he : e = none) :
    qs.length ≤ g₀ + 1 ∧ (∀ res r, e = some (res, r) → qs.length ≤ g₀ + 1 - r) ∧
    (∀ q ∈ qs, q.length < v + (g₀ + 1)) :=
  ⟨Nat.le_trans hl (Nat.le_succ _), (fun _ _ h => nomatch he.symm.trans h),
   fun q hq => Nat.lt_succ_of_lt (hm q hq)⟩
private theorem qbound_pause {qs : List Word} {v g₀ g1 : ℕ} {r1 : EvalRes} {e : Option (EvalRes × ℕ)}
    (hl : qs.length ≤ g₀) (hr : qs.length ≤ g₀ - g1) (hm : ∀ q ∈ qs, q.length < v + g₀)
    (he : e = some (r1, g1)) :
    qs.length ≤ g₀ + 1 ∧ (∀ res r, e = some (res, r) → qs.length ≤ g₀ + 1 - r) ∧
    (∀ q ∈ qs, q.length < v + (g₀ + 1)) :=
  ⟨Nat.le_trans hl (Nat.le_succ _), fun _ _ h =>
    some_snd_eq (he.symm.trans h) ▸ Nat.le_trans hr (Nat.sub_le_sub_right (Nat.le_succ _) _),
   fun q hq => Nat.lt_succ_of_lt (hm q hq)⟩
private theorem qbound_append {qs1 qs2 : List Word} {v v2 g₀ g1 : ℕ}
    (hr1 : qs1.length ≤ g₀ - g1) (hm1 : ∀ q ∈ qs1, q.length < v + g₀)
    (hl2 : qs2.length ≤ g1) (hm2 : ∀ q ∈ qs2, q.length < v2 + g1)
    (hg1 : g1 ≤ g₀) (hv2 : v2 ≤ v + (g₀ - g1)) :
    (qs1 ++ qs2).length ≤ g₀ + 1 ∧ (∀ q ∈ qs1 ++ qs2, q.length < v + (g₀ + 1)) := by
  refine ⟨by rw [List.length_append]
             exact Nat.le_trans (Nat.add_le_add hr1 hl2)
               (Nat.le_trans (Nat.le_of_eq (Nat.sub_add_cancel hg1)) (Nat.le_succ _)),
          fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact Nat.lt_succ_of_lt (hm1 q hq)
  · have h1 := Nat.lt_of_lt_of_le (hm2 q hq) (Nat.add_le_add_right hv2 g1)
    rw [Nat.add_assoc, Nat.sub_add_cancel hg1] at h1; exact Nat.lt_succ_of_lt h1
private theorem qbound_rem_append {qs1 qs2 : List Word} {g₀ g1 r : ℕ}
    (hr1 : qs1.length ≤ g₀ - g1) (hr2 : qs2.length ≤ g1 - r) (hg1 : g1 ≤ g₀) (hr : r ≤ g1) :
    (qs1 ++ qs2).length ≤ g₀ + 1 - r := by
  rw [List.length_append]
  have h := Nat.add_le_add hr1 hr2
  rw [← Nat.add_sub_assoc hr, Nat.sub_add_cancel hg1] at h
  exact Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ _) _)
private theorem qbound_seq {qs1 qs2 : List Word} {v v2 g₀ g1 : ℕ} {e₁ e₂ : Option (EvalRes × ℕ)}
    (hr1 : qs1.length ≤ g₀ - g1) (hm1 : ∀ q ∈ qs1, q.length < v + g₀)
    (hl2 : qs2.length ≤ g1) (hr2 : ∀ res r, e₂ = some (res, r) → qs2.length ≤ g1 - r)
    (hm2 : ∀ q ∈ qs2, q.length < v2 + g1) (hg1 : g1 ≤ g₀) (hv2 : v2 ≤ v + (g₀ - g1))
    (heq : e₁ = e₂) (hrem : ∀ res r, e₂ = some (res, r) → r ≤ g1) :
    (qs1 ++ qs2).length ≤ g₀ + 1 ∧ (∀ res r, e₁ = some (res, r) → (qs1 ++ qs2).length ≤ g₀ + 1 - r) ∧
    (∀ q ∈ qs1 ++ qs2, q.length < v + (g₀ + 1)) :=
  have ha := qbound_append hr1 hm1 hl2 hm2 hg1 hv2
  ⟨ha.1, fun res r h => qbound_rem_append hr1 (hr2 res r (heq ▸ h)) hg1 (hrem res r (heq ▸ h)), ha.2⟩
end EvalHelpers

private theorem eval_rem_le_mutual :
    ∀ g : ℕ,
      (∀ O P v res r, evalProg O g P v = some (res, r) → r < g) ∧
      (∀ O n S v res r, evalIter O g n S v = some (res, r) → r ≤ g) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    constructor
    · intro O P v res r he
      cases g with
      | zero => simp only [evalProg] at he; cases he
      | succ g₀ =>
        have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
        cases P with
        | id => simp only [evalProg] at he; exact some_snd_eq he ▸ Nat.lt_succ_self g₀
        | constVal _ | prim _ => simp only [evalProg] at he; exact ite_some_lt_succ he
        | query =>
          cases v with
          | word q0 =>
            simp only [evalProg] at he
            cases ho : O q0 <;> (rw [ho] at he; exact some_snd_eq he ▸ Nat.lt_succ_self g₀)
          | _ => simp only [evalProg] at he; cases he
        | simTable =>
          simp only [evalProg] at he
          rcases hd : decodeSimArgs v with _ | ⟨_, _, _, _⟩
          · rw [hd] at he; cases he
          · rw [hd] at he; exact ite_some_lt_succ he
        | comp P Q =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ P v with _ | ⟨w | _, g1⟩ <;> rw [h1] at he
          · cases he
          · exact Nat.lt_trans ((ih _ (min_lt_succ g1 g₀)).1 O Q w res r he) (min_lt_succ g1 g₀)
          · exact some_snd_eq he ▸ Nat.lt_succ_of_lt (ihP O P v _ g1 h1)
        | mkPair P Q =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ P v with _ | ⟨a | _, g1⟩ <;> rw [h1] at he
          · cases he
          · dsimp only at he
            rcases h2 : evalProg O (min g1 g₀) Q v with _ | ⟨b | _, g2⟩ <;> rw [h2] at he
            · cases he
            · dsimp only at he
              exact Nat.lt_trans (ite_some_lt_succ he)
                (Nat.lt_of_le_of_lt ((ih _ (min_lt_succ g1 g₀)).1 O Q v _ g2 h2) (min_lt_succ g1 g₀))
            · exact some_snd_eq he ▸
                Nat.lt_trans ((ih _ (min_lt_succ g1 g₀)).1 O Q v _ g2 h2) (min_lt_succ g1 g₀)
          · exact some_snd_eq he ▸ Nat.lt_succ_of_lt (ihP O P v _ g1 h1)
        | ite C T F =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩ <;> rw [h1] at he
          · cases he
          · cases val with
            | bool b =>
              cases b <;> exact Nat.lt_trans
                ((ih _ (min_lt_succ g1 g₀)).1 O _ v res r he) (min_lt_succ g1 g₀)
            | _ => cases he
          · exact some_snd_eq he ▸ Nat.lt_succ_of_lt (ihP O C v _ g1 h1)
        | iter C S =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩ <;> rw [h1] at he
          · cases he
          · cases val with
            | nat n =>
              exact Nat.lt_of_le_of_lt ((ih _ (min_lt_succ g1 g₀)).2 O n S v res r he)
                (min_lt_succ g1 g₀)
            | _ => cases he
          · exact some_snd_eq he ▸ Nat.lt_succ_of_lt (ihP O C v _ g1 h1)
    · intro O n S v res r he
      cases n with
      | zero => simp only [evalIter] at he; exact Nat.le_of_eq (some_snd_eq he).symm
      | succ n₀ =>
        cases g with
        | zero => simp only [evalIter] at he; cases he
        | succ g₀ =>
          simp only [evalIter] at he
          rcases h1 : evalProg O g₀ S v with _ | ⟨w | _, g1⟩ <;> rw [h1] at he
          · cases he
          · exact Nat.le_of_lt (Nat.lt_of_le_of_lt
              ((ih _ (min_lt_succ g1 g₀)).2 O n₀ S w res r he) (min_lt_succ g1 g₀))
          · exact some_snd_eq he ▸ Nat.le_of_lt (Nat.lt_succ_of_lt ((ih g₀ (Nat.lt_succ_self g₀)).1 O S v _ g1 h1))

/-- Every successful `evalProg` strictly consumes at least `1` unit of budget. -/
theorem evalProg_rem_lt {O g P v res r} (h : evalProg O g P v = some (res, r)) : r < g :=
  (eval_rem_le_mutual g).1 O P v res r h

/-- Every successful `evalIter` never increases the budget. -/
theorem evalIter_rem_le {O g n S v res r} (h : evalIter O g n S v = some (res, r)) : r ≤ g :=
  (eval_rem_le_mutual g).2 O n S v res r h

private theorem eval_shift_mutual :
    ∀ g : ℕ,
      (∀ O P v res r k, evalProg O g P v = some (res, r) →
        evalProg O (g + k) P v = some (res, r + k)) ∧
      (∀ O n S v res r k, evalIter O g n S v = some (res, r) →
        evalIter O (g + k) n S v = some (res, r + k)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    constructor
    · intro O P v res r k he
      cases g with
      | zero => simp only [evalProg] at he; cases he
      | succ g₀ =>
        rw [Nat.succ_add]; have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
        cases P with
        | id => simp only [evalProg] at he ⊢; rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
        | constVal _ | prim _ => simp only [evalProg] at he ⊢; exact ite_some_shift he
        | query =>
          cases v with
          | word q0 =>
            simp only [evalProg] at he ⊢
            cases ho : O q0 <;>
              (simp only [ho] at he ⊢; rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl)
          | _ => simp only [evalProg] at he; cases he
        | simTable =>
          simp only [evalProg] at he ⊢
          rcases hd : decodeSimArgs v with _ | ⟨_, _, _, _⟩
          · simp only [hd] at he; cases he
          · simp only [hd] at he ⊢; exact ite_some_shift he
        | comp P Q =>
          simp only [evalProg] at he ⊢
          rcases h1 : evalProg O g₀ P v with _ | ⟨w | _, g1⟩
          · rw [h1] at he; cases he
          · rw [h1] at he; have hg1 := evalProg_rem_lt h1; rw [ihP O P v _ g1 k h1]
            dsimp only at he ⊢; rw [min_eq_left_lt hg1] at he; rw [min_add_eq_left_lt hg1 k]
            exact (ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q w res r k he
          · rw [h1] at he; rw [ihP O P v _ g1 k h1]
            rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
        | mkPair P Q =>
          simp only [evalProg] at he ⊢
          rcases h1 : evalProg O g₀ P v with _ | ⟨a | _, g1⟩
          · rw [h1] at he; cases he
          · rw [h1] at he; have hg1 := evalProg_rem_lt h1; rw [ihP O P v _ g1 k h1]
            dsimp only at he ⊢; rw [min_eq_left_lt hg1] at he; rw [min_add_eq_left_lt hg1 k]
            rcases h2 : evalProg O g1 Q v with _ | ⟨b | _, g2⟩
            · rw [h2] at he; cases he
            · rw [h2] at he; rw [(ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q v _ g2 k h2]; exact ite_some_shift he
            · rw [h2] at he; rw [(ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q v _ g2 k h2]
              rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
          · rw [h1] at he; rw [ihP O P v _ g1 k h1]
            rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
        | ite C T F =>
          simp only [evalProg] at he ⊢
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩
          · rw [h1] at he; cases he
          · rw [h1] at he; have hg1 := evalProg_rem_lt h1; rw [ihP O C v _ g1 k h1]
            cases val with
            | bool b =>
              cases b <;> (
                dsimp only at he ⊢; rw [min_eq_left_lt hg1] at he; rw [min_add_eq_left_lt hg1 k]
                exact (ih g1 (Nat.lt_succ_of_lt hg1)).1 O _ v res r k he)
            | _ => cases he
          · rw [h1] at he; rw [ihP O C v _ g1 k h1]
            rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
        | iter C S =>
          simp only [evalProg] at he ⊢
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩
          · rw [h1] at he; cases he
          · rw [h1] at he; have hg1 := evalProg_rem_lt h1; rw [ihP O C v _ g1 k h1]
            cases val with
            | nat n =>
              dsimp only at he ⊢; rw [min_eq_left_lt hg1] at he; rw [min_add_eq_left_lt hg1 k]
              exact (ih g1 (Nat.lt_succ_of_lt hg1)).2 O n S v res r k he
            | _ => cases he
          · rw [h1] at he; rw [ihP O C v _ g1 k h1]
            rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
    · intro O n S v res r k he
      cases n with
      | zero => simp only [evalIter] at he ⊢; rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl
      | succ n₀ =>
        cases g with
        | zero => simp only [evalIter] at he; cases he
        | succ g₀ =>
          rw [Nat.succ_add]; simp only [evalIter] at he ⊢
          rcases h1 : evalProg O g₀ S v with _ | ⟨w | _, g1⟩
          · rw [h1] at he; cases he
          · rw [h1] at he; have hg1 := evalProg_rem_lt h1; rw [(ih g₀ (Nat.lt_succ_self g₀)).1 O S v _ g1 k h1]
            dsimp only at he ⊢; rw [min_eq_left_lt hg1] at he; rw [min_add_eq_left_lt hg1 k]
            exact (ih g1 (Nat.lt_succ_of_lt hg1)).2 O n₀ S w res r k he
          · rw [h1] at he; rw [(ih g₀ (Nat.lt_succ_self g₀)).1 O S v _ g1 k h1]
            rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; rfl

/-- Exact budget-slack shift law for `evalProg`. -/
theorem evalProg_shift {O g P v res r} (k : ℕ) (h : evalProg O g P v = some (res, r)) :
    evalProg O (g + k) P v = some (res, r + k) :=
  (eval_shift_mutual g).1 O P v res r k h

/-- Exact budget-slack shift law for `evalIter`. -/
theorem evalIter_shift {O g n S v res r} (k : ℕ) (h : evalIter O g n S v = some (res, r)) :
    evalIter O (g + k) n S v = some (res, r + k) :=
  (eval_shift_mutual g).2 O n S v res r k h

/-- Budget monotonicity for `evalProg`. -/
theorem evalProg_mono {O g₁ g₂ P v res r} (hle : g₁ ≤ g₂)
    (h : evalProg O g₁ P v = some (res, r)) :
    evalProg O g₂ P v = some (res, r + (g₂ - g₁)) := by
  have hs := evalProg_shift (g₂ - g₁) h
  rwa [Nat.add_sub_of_le hle] at hs

private theorem runVal_eq_some {A g P v out} (h : runVal A g P v = some out) :
    ∃ r, evalProg (totalOracle A) g P v = some (.done out, r) := by
  unfold runVal at h
  rcases he : evalProg (totalOracle A) g P v with _ | ⟨val | _, r⟩ <;> rw [he] at h
  · cases h
  · rcases Option.some.inj h with rfl; exact ⟨r, rfl⟩
  · cases h
private theorem runBool_eq_some {A g P x b} (h : runBool A g P x = some b) :
    ∃ r, evalProg (totalOracle A) g P (.word x) = some (.done (.bool b), r) := by
  unfold runBool at h
  rcases hv : runVal A g P (.word x) with _ | v <;> rw [hv] at h
  · cases h
  · cases v with | bool _ => rcases Option.some.inj h with rfl; exact runVal_eq_some hv | _ => cases h
private theorem runRat_eq_some {A g P x q} (h : runRat A g P x = some q) :
    ∃ r, evalProg (totalOracle A) g P (.word x) = some (.done (.rat q), r) := by
  unfold runRat at h
  rcases hv : runVal A g P (.word x) with _ | v <;> rw [hv] at h
  · cases h
  · cases v with | rat _ => rcases Option.some.inj h with rfl; exact runVal_eq_some hv | _ => cases h

/-- Budget monotonicity for `runVal`. -/
theorem runVal_mono {A g₁ g₂ P v out} (hle : g₁ ≤ g₂) (h : runVal A g₁ P v = some out) :
    runVal A g₂ P v = some out := by
  obtain ⟨_, he⟩ := runVal_eq_some h; unfold runVal; rw [evalProg_mono hle he]

/-- Budget monotonicity for `runBool`. -/
theorem runBool_mono {A g₁ g₂ P x b} (hle : g₁ ≤ g₂) (h : runBool A g₁ P x = some b) :
    runBool A g₂ P x = some b := by
  obtain ⟨_, he⟩ := runBool_eq_some h; unfold runBool runVal; rw [evalProg_mono hle he]

/-- Budget monotonicity for `runNat`. -/
theorem runNat_mono {A g₁ g₂ P x n} (hle : g₁ ≤ g₂) (h : runNat A g₁ P x = some n) :
    runNat A g₂ P x = some n := by
  unfold runNat at h ⊢
  cases hv : runVal A g₁ P (.word x) with
  | none => rw [hv] at h; cases h
  | some _ => rw [hv] at h; rwa [runVal_mono hle hv]

/-- Budget monotonicity for `runWord`. -/
theorem runWord_mono {A g₁ g₂ P x w} (hle : g₁ ≤ g₂) (h : runWord A g₁ P x = some w) :
    runWord A g₂ P x = some w := by
  unfold runWord at h ⊢
  cases hv : runVal A g₁ P (.word x) with
  | none => rw [hv] at h; cases h
  | some _ => rw [hv] at h; rwa [runVal_mono hle hv]

/-- Budget monotonicity for `runRat`. -/
theorem runRat_mono {A g₁ g₂ P x q} (hle : g₁ ≤ g₂) (h : runRat A g₁ P x = some q) :
    runRat A g₂ P x = some q := by
  obtain ⟨_, he⟩ := runRat_eq_some h; unfold runRat runVal; rw [evalProg_mono hle he]

/-- Output/query bit-size measure for `EvalRes`. -/
def resSize : EvalRes → ℕ
  | .done w => valSize w
  | .need q => q.length + 1

private theorem eval_size_bound_mutual :
    ∀ g : ℕ,
      (∀ O P v res r, evalProg O g P v = some (res, r) →
        resSize res ≤ valSize v + (g - r)) ∧
      (∀ O n S v res r, evalIter O g n S v = some (res, r) →
        resSize res ≤ valSize v + (g - r)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    constructor
    · intro O P v res r he
      cases g with
      | zero => simp only [evalProg] at he; cases he
      | succ g₀ =>
        have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
        cases P with
        | id =>
          simp only [evalProg] at he
          rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩
          exact Nat.le_add_right _ _
        | constVal _ | prim _ =>
          simp only [evalProg] at he
          rcases ite_some_eq he with ⟨hle, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact size_cost_le hle (Nat.le_refl g₀)
        | query =>
          cases v with
          | word q0 =>
            simp only [evalProg] at he
            cases ho : O q0
            · rw [ho] at he; rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩
              exact Nat.le_add_right _ _
            · rw [ho] at he; rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩
              exact Nat.le_trans (valSize_pos (.word q0)) (Nat.le_add_right _ _)
          | _ => simp only [evalProg] at he; cases he
        | simTable =>
          simp only [evalProg] at he
          cases hd : decodeSimArgs v with
          | none => rw [hd] at he; cases he
          | some t =>
            rcases t with ⟨code, tbl, av, bud⟩; rw [hd] at he
            rcases ite_some_eq he with ⟨hle, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            have hvs := decodeSimArgs_valSize_lt hd
            have hbud : bud < g₀ + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ 4) hle)
            cases hsim : evalProg (lookupTable tbl) bud (decodeProg code) av with
            | none =>
              have h0 : resSize (.done (.pair (.nat 0) .nil)) = 3 := rfl
              rw [h0]
              exact Nat.le_trans (Nat.le_trans (Nat.le_trans (by decide) (Nat.le_add_left 5 _)) hvs)
                (Nat.le_add_right _ _)
            | some ps =>
              rcases ps with ⟨rs, rsim⟩
              have hss := (ih bud hbud).1 (lookupTable tbl) (decodeProg code) av rs rsim hsim
              cases rs with
              | done out =>
                have h1 : resSize (.done (.pair (.nat 1) out)) = valSize out + 2 := by
                  change (Nat.log2 1 + 1) + valSize out + 1 = valSize out + 2
                  have hl1 : Nat.log2 1 = 0 := rfl; rw [hl1, Nat.zero_add, Nat.add_comm 1, Nat.add_assoc]
                rw [h1]; exact simTable_res_le hvs hle hss (by decide)
              | need q =>
                have h2 : resSize (.done (.pair (.nat 2) (.word q))) = (q.length + 1) + 3 := by
                  change (Nat.log2 2 + 1) + (q.length + 1) + 1 = (q.length + 1) + 3
                  have hl2 : Nat.log2 2 = 1 := rfl; rw [hl2, Nat.add_comm 2, Nat.add_assoc]
                rw [h2]; exact simTable_res_le hvs hle hss (Nat.le_refl 3)
        | comp P Q =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ P v with _ | ⟨w | _, g1⟩ <;> rw [h1] at he
          · cases he
          · have hg1 := evalProg_rem_lt h1; dsimp only at he; rw [min_eq_left_lt hg1] at he
            exact size_chain_le (ihP O P v _ g1 h1) ((ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q w res r he)
              (Nat.le_of_lt hg1) (Nat.le_of_lt (evalProg_rem_lt he))
          · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; exact size_need_le (ihP O P v _ g1 h1)
        | mkPair P Q =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ P v with _ | ⟨a | _, g1⟩ <;> rw [h1] at he
          · cases he
          · have hg1 := evalProg_rem_lt h1; dsimp only at he; rw [min_eq_left_lt hg1] at he
            rcases h2 : evalProg O g1 Q v with _ | ⟨b | _, g2⟩ <;> rw [h2] at he
            · cases he
            · rcases ite_some_eq he with ⟨hle, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact size_cost_le hle (Nat.le_of_lt (Nat.lt_trans (evalProg_rem_lt h2) hg1))
            · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩
              exact size_skip_le ((ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q v _ g2 h2) (Nat.le_of_lt hg1)
          · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; exact size_need_le (ihP O P v _ g1 h1)
        | ite C T F =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩ <;> rw [h1] at he
          · cases he
          · have hg1 := evalProg_rem_lt h1
            cases val with
            | bool b =>
              cases b <;> (
                dsimp only at he; rw [min_eq_left_lt hg1] at he
                exact size_skip_le ((ih g1 (Nat.lt_succ_of_lt hg1)).1 O _ v res r he) (Nat.le_of_lt hg1))
            | _ => cases he
          · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; exact size_need_le (ihP O C v _ g1 h1)
        | iter C S =>
          simp only [evalProg] at he
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩ <;> rw [h1] at he
          · cases he
          · have hg1 := evalProg_rem_lt h1
            cases val with
            | nat n =>
              dsimp only at he; rw [min_eq_left_lt hg1] at he
              exact size_skip_le ((ih g1 (Nat.lt_succ_of_lt hg1)).2 O n S v res r he) (Nat.le_of_lt hg1)
            | _ => cases he
          · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; exact size_need_le (ihP O C v _ g1 h1)
    · intro O n S v res r he
      cases n with
      | zero =>
        simp only [evalIter] at he
        rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩; exact Nat.le_add_right _ _
      | succ n₀ =>
        cases g with
        | zero => simp only [evalIter] at he; cases he
        | succ g₀ =>
          simp only [evalIter] at he
          rcases h1 : evalProg O g₀ S v with _ | ⟨w | _, g1⟩ <;> rw [h1] at he
          · cases he
          · have hg1 := evalProg_rem_lt h1; dsimp only at he; rw [min_eq_left_lt hg1] at he
            exact size_chain_le ((ih g₀ (Nat.lt_succ_self g₀)).1 O S v _ g1 h1)
              ((ih g1 (Nat.lt_succ_of_lt hg1)).2 O n₀ S w res r he)
              (Nat.le_of_lt hg1) (evalIter_rem_le he)
          · rcases Prod.mk.inj (Option.some.inj he) with ⟨rfl, rfl⟩
            exact size_need_le ((ih g₀ (Nat.lt_succ_self g₀)).1 O S v _ g1 h1)

/-- Every value output by `evalProg` has bit-size `≤ valSize v + (g - r)`. -/
theorem evalProg_done_size_le {O g P v w r} (h : evalProg O g P v = some (.done w, r)) :
    valSize w ≤ valSize v + (g - r) :=
  (eval_size_bound_mutual g).1 O P v (.done w) r h

/-- Every paused query returned by `evalProg` has length `< valSize v + (g - r)`. -/
theorem evalProg_need_length_lt {O g P v q r} (h : evalProg O g P v = some (.need q, r)) :
    q.length < valSize v + (g - r) :=
  (eval_size_bound_mutual g).1 O P v (.need q) r h

mutual
  /-- Exact chronological list of oracle queries issued during `evalProg O g P v`. -/
  def queriesProg (O : Word → Option Bool) : ℕ → LutzProg → LutzVal → List Word
    | 0, _, _ => []
    | _ + 1, .id, _ => []
    | _ + 1, .constVal _, _ => []
    | _ + 1, .prim _, _ => []
    | _ + 1, .simTable, _ => []
    | _ + 1, .query, .word q => [q]
    | _ + 1, .query, _ => []
    | g + 1, .comp P Q, v =>
      let qs1 := queriesProg O g P v
      match evalProg O g P v with
      | some (.done w, g₁) => qs1 ++ queriesProg O (min g₁ g) Q w
      | _ => qs1
    | g + 1, .mkPair P Q, v =>
      let qs1 := queriesProg O g P v
      match evalProg O g P v with
      | some (.done _, g₁) => qs1 ++ queriesProg O (min g₁ g) Q v
      | _ => qs1
    | g + 1, .ite C T F, v =>
      let qs1 := queriesProg O g C v
      match evalProg O g C v with
      | some (.done (.bool true), g₁) => qs1 ++ queriesProg O (min g₁ g) T v
      | some (.done (.bool false), g₁) => qs1 ++ queriesProg O (min g₁ g) F v
      | _ => qs1
    | g + 1, .iter C S, v =>
      let qs1 := queriesProg O g C v
      match evalProg O g C v with
      | some (.done (.nat n), g₁) => qs1 ++ queriesIter O (min g₁ g) n S v
      | _ => qs1
  termination_by g _ _ => g
  decreasing_by
    all_goals with_reducible first
      | exact Nat.lt_succ_self _
      | exact min_lt_succ _ _

  /-- Exact chronological list of oracle queries issued during `evalIter`. -/
  def queriesIter (O : Word → Option Bool) : ℕ → ℕ → LutzProg → LutzVal → List Word
    | _, 0, _, _ => []
    | 0, _ + 1, _, _ => []
    | g + 1, n + 1, S, v =>
      let qs1 := queriesProg O g S v
      match evalProg O g S v with
      | some (.done w, g₁) => qs1 ++ queriesIter O (min g₁ g) n S w
      | _ => qs1
  termination_by g _ _ _ => g
  decreasing_by
    all_goals with_reducible first
      | exact Nat.lt_succ_self _
      | exact min_lt_succ _ _
end

private theorem queries_bound_mutual :
    ∀ g : ℕ,
      (∀ O P v,
        (queriesProg O g P v).length ≤ g ∧
        (∀ res r, evalProg O g P v = some (res, r) → (queriesProg O g P v).length ≤ g - r) ∧
        (∀ q ∈ queriesProg O g P v, q.length < valSize v + g)) ∧
      (∀ O n S v,
        (queriesIter O g n S v).length ≤ g ∧
        (∀ res r, evalIter O g n S v = some (res, r) → (queriesIter O g n S v).length ≤ g - r) ∧
        (∀ q ∈ queriesIter O g n S v, q.length < valSize v + g)) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    constructor
    · intro O P v
      cases g with
      | zero =>
        exact ⟨by simp only [queriesProg, List.length_nil, Nat.le_refl],
          fun _ _ h => (by simp only [evalProg] at h; cases h),
          fun _ h => (by simp only [queriesProg] at h; cases h)⟩
      | succ g₀ =>
        have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
        cases P with
        | id | constVal _ | prim _ | simTable =>
          exact ⟨by simp only [queriesProg, List.length_nil]; exact Nat.zero_le _,
            fun _ _ _ => (by simp only [queriesProg, List.length_nil]; exact Nat.zero_le _),
            fun _ h => (by simp only [queriesProg] at h; cases h)⟩
        | query =>
          cases v with
          | word q0 =>
            refine ⟨by simp only [queriesProg, List.length_singleton]; exact Nat.succ_le_succ (Nat.zero_le _),
              fun res r he => ?_, fun q hq => ?_⟩
            · simp only [evalProg] at he
              cases ho : O q0 <;>
                (rw [ho] at he; rw [← some_snd_eq he, Nat.add_sub_cancel_left]
                 simp only [queriesProg, List.length_singleton, Nat.le_refl])
            · simp only [queriesProg, List.mem_singleton] at hq; subst hq
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
          | _ =>
            exact ⟨by simp only [queriesProg, List.length_nil]; exact Nat.zero_le _,
              fun _ _ _ => (by simp only [queriesProg, List.length_nil]; exact Nat.zero_le _),
              fun _ h => (by simp only [queriesProg] at h; cases h)⟩
        | comp P Q =>
          simp only [queriesProg]; obtain ⟨hl1, hr1, hm1⟩ := ihP O P v
          rcases h1 : evalProg O g₀ P v with _ | ⟨w | _, g1⟩
          · exact qbound_fail hl1 hm1 (by simp only [evalProg, h1])
          · have hg1 := evalProg_rem_lt h1; dsimp only; rw [min_eq_left_lt hg1]
            obtain ⟨hl2, hr2, hm2⟩ := (ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q w
            exact qbound_seq (hr1 _ g1 h1) hm1 hl2 hr2 hm2 (Nat.le_of_lt hg1) (evalProg_done_size_le h1)
              (by simp only [evalProg, h1, min_eq_left_lt hg1]) (fun _ _ h => Nat.le_of_lt (evalProg_rem_lt h))
          · exact qbound_pause hl1 (hr1 _ g1 h1) hm1 (by simp only [evalProg, h1]; rfl)
        | mkPair P Q =>
          simp only [queriesProg]; obtain ⟨hl1, hr1, hm1⟩ := ihP O P v
          rcases h1 : evalProg O g₀ P v with _ | ⟨a | _, g1⟩
          · exact qbound_fail hl1 hm1 (by simp only [evalProg, h1])
          · have hg1 := evalProg_rem_lt h1; have hq1 := hr1 _ g1 h1; dsimp only; rw [min_eq_left_lt hg1]
            obtain ⟨hl2, hr2, hm2⟩ := (ih g1 (Nat.lt_succ_of_lt hg1)).1 O Q v
            have ha := qbound_append hq1 hm1 hl2 hm2 (Nat.le_of_lt hg1) (Nat.le_add_right _ _)
            refine ⟨ha.1, fun res r he => ?_, ha.2⟩
            simp only [evalProg, h1, min_eq_left_lt hg1] at he
            rcases h2 : evalProg O g1 Q v with _ | ⟨b | _, g2⟩ <;> rw [h2] at he
            · cases he
            · rcases ite_some_eq he with ⟨_, hEq⟩; rw [← (Prod.mk.inj hEq).2]
              exact Nat.le_trans (qbound_rem_append hq1 (hr2 _ g2 h2) (Nat.le_of_lt hg1)
                (Nat.le_of_lt (evalProg_rem_lt h2))) (Nat.sub_le_sub_left (Nat.sub_le _ _) _)
            · exact some_snd_eq he ▸ qbound_rem_append hq1 (hr2 _ g2 h2) (Nat.le_of_lt hg1)
                (Nat.le_of_lt (evalProg_rem_lt h2))
          · exact qbound_pause hl1 (hr1 _ g1 h1) hm1 (by simp only [evalProg, h1]; rfl)
        | ite C T F =>
          simp only [queriesProg]; obtain ⟨hl1, hr1, hm1⟩ := ihP O C v
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩
          · exact qbound_fail hl1 hm1 (by simp only [evalProg, h1])
          · have hg1 := evalProg_rem_lt h1
            cases val with
            | bool b =>
              cases b <;> (
                dsimp only; rw [min_eq_left_lt hg1]
                obtain ⟨hl2, hr2, hm2⟩ := (ih g1 (Nat.lt_succ_of_lt hg1)).1 O _ v
                exact qbound_seq (hr1 _ g1 h1) hm1 hl2 hr2 hm2 (Nat.le_of_lt hg1) (Nat.le_add_right _ _)
                  (by simp only [evalProg, h1, min_eq_left_lt hg1])
                  (fun _ _ h => Nat.le_of_lt (evalProg_rem_lt h)))
            | _ => exact qbound_fail hl1 hm1 (by simp only [evalProg, h1])
          · exact qbound_pause hl1 (hr1 _ g1 h1) hm1 (by simp only [evalProg, h1]; rfl)
        | iter C S =>
          simp only [queriesProg]; obtain ⟨hl1, hr1, hm1⟩ := ihP O C v
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩
          · exact qbound_fail hl1 hm1 (by simp only [evalProg, h1])
          · have hg1 := evalProg_rem_lt h1
            cases val with
            | nat n =>
              dsimp only; rw [min_eq_left_lt hg1]
              obtain ⟨hl2, hr2, hm2⟩ := (ih g1 (Nat.lt_succ_of_lt hg1)).2 O n S v
              exact qbound_seq (hr1 _ g1 h1) hm1 hl2 hr2 hm2 (Nat.le_of_lt hg1) (Nat.le_add_right _ _)
                (by simp only [evalProg, h1, min_eq_left_lt hg1]) (fun _ _ h => evalIter_rem_le h)
            | _ => exact qbound_fail hl1 hm1 (by simp only [evalProg, h1])
          · exact qbound_pause hl1 (hr1 _ g1 h1) hm1 (by simp only [evalProg, h1]; rfl)
    · intro O n S v
      cases n with
      | zero =>
        exact ⟨by simp only [queriesIter, List.length_nil]; exact Nat.zero_le _,
          fun _ _ _ => (by simp only [queriesIter, List.length_nil]; exact Nat.zero_le _),
          fun _ h => (by simp only [queriesIter] at h; cases h)⟩
      | succ n₀ =>
        cases g with
        | zero =>
          exact ⟨by simp only [queriesIter, List.length_nil, Nat.le_refl],
            fun _ _ h => (by simp only [evalIter] at h; cases h),
            fun _ h => (by simp only [queriesIter] at h; cases h)⟩
        | succ g₀ =>
          simp only [queriesIter]; obtain ⟨hl1, hr1, hm1⟩ := (ih g₀ (Nat.lt_succ_self g₀)).1 O S v
          rcases h1 : evalProg O g₀ S v with _ | ⟨w | _, g1⟩
          · exact qbound_fail hl1 hm1 (by simp only [evalIter, h1])
          · have hg1 := evalProg_rem_lt h1; dsimp only; rw [min_eq_left_lt hg1]
            obtain ⟨hl2, hr2, hm2⟩ := (ih g1 (Nat.lt_succ_of_lt hg1)).2 O n₀ S w
            exact qbound_seq (hr1 _ g1 h1) hm1 hl2 hr2 hm2 (Nat.le_of_lt hg1) (evalProg_done_size_le h1)
              (by simp only [evalIter, h1, min_eq_left_lt hg1]) (fun _ _ h => evalIter_rem_le h)
          · exact qbound_pause hl1 (hr1 _ g1 h1) hm1 (by simp only [evalIter, h1]; rfl)

/-- Running `evalProg` with budget `g` makes at most `g` oracle queries. -/
theorem queriesProg_length_le (O : Word → Option Bool) (g : ℕ) (P : LutzProg) (v : LutzVal) :
    (queriesProg O g P v).length ≤ g :=
  (queries_bound_mutual g).1 O P v |>.1

/-- Every oracle query made by `evalProg O g P v` has length `< valSize v + g`. -/
theorem queriesProg_mem_length_lt (O : Word → Option Bool) (g : ℕ) (P : LutzProg) (v : LutzVal)
    {q : Word} (hq : q ∈ queriesProg O g P v) : q.length < valSize v + g :=
  (queries_bound_mutual g).1 O P v |>.2.2 q hq

private theorem eval_and_queries_congr_mutual :
    ∀ g : ℕ,
      (∀ O₁ O₂ P v, (∀ q ∈ queriesProg O₁ g P v, O₁ q = O₂ q) →
        evalProg O₁ g P v = evalProg O₂ g P v ∧
        queriesProg O₁ g P v = queriesProg O₂ g P v) ∧
      (∀ O₁ O₂ n S v, (∀ q ∈ queriesIter O₁ g n S v, O₁ q = O₂ q) →
        evalIter O₁ g n S v = evalIter O₂ g n S v ∧
        queriesIter O₁ g n S v = queriesIter O₂ g n S v) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    constructor
    · intro O₁ O₂ P v hcongr
      cases g with
      | zero => exact ⟨by simp only [evalProg], by simp only [queriesProg]⟩
      | succ g₀ =>
        have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
        cases P with
        | id | constVal _ | prim _ | simTable =>
          exact ⟨by simp only [evalProg], by simp only [queriesProg]⟩
        | query =>
          cases v with
          | word q0 =>
            have hq0 : O₁ q0 = O₂ q0 := hcongr q0 (by simp only [queriesProg, List.mem_singleton])
            exact ⟨by simp only [evalProg, hq0], by simp only [queriesProg]⟩
          | _ => exact ⟨by simp only [evalProg], by simp only [queriesProg]⟩
        | comp P Q =>
          have h1c : ∀ q ∈ queriesProg O₁ g₀ P v, O₁ q = O₂ q := fun q hq => hcongr q (by
            simp only [queriesProg]; rcases evalProg O₁ g₀ P v with _ | ⟨_ | _, _⟩
            · exact hq
            · exact List.mem_append_left _ hq
            · exact hq)
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ P v h1c
          simp only [evalProg, queriesProg, ← he1, ← hq1]
          rcases h1 : evalProg O₁ g₀ P v with _ | ⟨w | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · obtain ⟨he2, hq2⟩ := (ih _ (min_lt_succ g1 g₀)).1 O₁ O₂ Q w fun q hq =>
              hcongr q (by simp only [queriesProg, h1]; exact List.mem_append_right _ hq)
            exact ⟨he2, congrArg (_ ++ ·) hq2⟩
          · exact ⟨rfl, rfl⟩
        | mkPair P Q =>
          have h1c : ∀ q ∈ queriesProg O₁ g₀ P v, O₁ q = O₂ q := fun q hq => hcongr q (by
            simp only [queriesProg]; rcases evalProg O₁ g₀ P v with _ | ⟨_ | _, _⟩
            · exact hq
            · exact List.mem_append_left _ hq
            · exact hq)
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ P v h1c
          simp only [evalProg, queriesProg, ← he1, ← hq1]
          rcases h1 : evalProg O₁ g₀ P v with _ | ⟨_ | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · dsimp only
            obtain ⟨he2, hq2⟩ := (ih _ (min_lt_succ g1 g₀)).1 O₁ O₂ Q v fun q hq =>
              hcongr q (by simp only [queriesProg, h1]; exact List.mem_append_right _ hq)
            rw [he2]; exact ⟨rfl, congrArg (_ ++ ·) hq2⟩
          · exact ⟨rfl, rfl⟩
        | ite C T F =>
          have h1c : ∀ q ∈ queriesProg O₁ g₀ C v, O₁ q = O₂ q := fun q hq => hcongr q (by
            simp only [queriesProg]; rcases evalProg O₁ g₀ C v with _ | ⟨val | _, _⟩
            · exact hq
            · cases val with | bool b => cases b <;> exact List.mem_append_left _ hq | _ => exact hq
            · exact hq)
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ C v h1c
          simp only [evalProg, queriesProg, ← he1, ← hq1]
          rcases h1 : evalProg O₁ g₀ C v with _ | ⟨val | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · cases val with
            | bool b =>
              cases b <;> (
                obtain ⟨he2, hq2⟩ := (ih _ (min_lt_succ g1 g₀)).1 O₁ O₂ _ v fun q hq =>
                  hcongr q (by simp only [queriesProg, h1]; exact List.mem_append_right _ hq)
                exact ⟨he2, congrArg (_ ++ ·) hq2⟩)
            | _ => exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        | iter C S =>
          have h1c : ∀ q ∈ queriesProg O₁ g₀ C v, O₁ q = O₂ q := fun q hq => hcongr q (by
            simp only [queriesProg]; rcases evalProg O₁ g₀ C v with _ | ⟨val | _, _⟩
            · exact hq
            · cases val with | nat _ => exact List.mem_append_left _ hq | _ => exact hq
            · exact hq)
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ C v h1c
          simp only [evalProg, queriesProg, ← he1, ← hq1]
          rcases h1 : evalProg O₁ g₀ C v with _ | ⟨val | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · cases val with
            | nat n =>
              obtain ⟨he2, hq2⟩ := (ih _ (min_lt_succ g1 g₀)).2 O₁ O₂ n S v fun q hq =>
                hcongr q (by simp only [queriesProg, h1]; exact List.mem_append_right _ hq)
              exact ⟨he2, congrArg (_ ++ ·) hq2⟩
            | _ => exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
    · intro O₁ O₂ n S v hcongr
      cases n with
      | zero => exact ⟨by simp only [evalIter], by simp only [queriesIter]⟩
      | succ n₀ =>
        cases g with
        | zero => exact ⟨by simp only [evalIter], by simp only [queriesIter]⟩
        | succ g₀ =>
          have h1c : ∀ q ∈ queriesProg O₁ g₀ S v, O₁ q = O₂ q := fun q hq => hcongr q (by
            simp only [queriesIter]; rcases evalProg O₁ g₀ S v with _ | ⟨_ | _, _⟩
            · exact hq
            · exact List.mem_append_left _ hq
            · exact hq)
          obtain ⟨he1, hq1⟩ := (ih g₀ (Nat.lt_succ_self g₀)).1 O₁ O₂ S v h1c
          simp only [evalIter, queriesIter, ← he1, ← hq1]
          rcases h1 : evalProg O₁ g₀ S v with _ | ⟨w | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · obtain ⟨he2, hq2⟩ := (ih _ (min_lt_succ g1 g₀)).2 O₁ O₂ n₀ S w fun q hq =>
              hcongr q (by simp only [queriesIter, h1]; exact List.mem_append_right _ hq)
            exact ⟨he2, congrArg (_ ++ ·) hq2⟩
          · exact ⟨rfl, rfl⟩

/-- Oracle-agreement locality: if `O₁` and `O₂` agree on all queries made during `evalProg O₁ g P v`,
then both the evaluation result and query trace are identical. -/
theorem evalProg_congr {O₁ O₂ : Word → Option Bool} {g : ℕ} {P : LutzProg} {v : LutzVal}
    (h : ∀ q ∈ queriesProg O₁ g P v, O₁ q = O₂ q) :
    evalProg O₁ g P v = evalProg O₂ g P v ∧ queriesProg O₁ g P v = queriesProg O₂ g P v :=
  (eval_and_queries_congr_mutual g).1 O₁ O₂ P v h

private theorem eval_oracleFree_mutual :
    ∀ g : ℕ,
      (∀ O₁ O₂ P v, isOracleFree P = true →
        evalProg O₁ g P v = evalProg O₂ g P v ∧ queriesProg O₁ g P v = []) ∧
      (∀ O₁ O₂ n S v, isOracleFree S = true →
        evalIter O₁ g n S v = evalIter O₂ g n S v ∧ queriesIter O₁ g n S v = []) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    constructor
    · intro O₁ O₂ P v hfree
      cases g with
      | zero => exact ⟨by simp only [evalProg], by simp only [queriesProg]⟩
      | succ g₀ =>
        have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
        cases P with
        | id | constVal _ | prim _ | simTable =>
          exact ⟨by simp only [evalProg], by simp only [queriesProg]⟩
        | query => cases hfree
        | comp P Q =>
          rcases Bool.and_eq_true _ _ |>.mp hfree with ⟨hf1, hf2⟩
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ P v hf1
          simp only [evalProg, queriesProg, ← he1, hq1, List.nil_append]
          rcases evalProg O₁ g₀ P v with _ | ⟨w | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · exact (ih _ (min_lt_succ g1 g₀)).1 O₁ O₂ Q w hf2
          · exact ⟨rfl, rfl⟩
        | mkPair P Q =>
          rcases Bool.and_eq_true _ _ |>.mp hfree with ⟨hf1, hf2⟩
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ P v hf1
          simp only [evalProg, queriesProg, ← he1, hq1, List.nil_append]
          rcases evalProg O₁ g₀ P v with _ | ⟨_ | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · dsimp only
            obtain ⟨he2, hq2⟩ := (ih _ (min_lt_succ g1 g₀)).1 O₁ O₂ Q v hf2
            rw [he2]; exact ⟨rfl, hq2⟩
          · exact ⟨rfl, rfl⟩
        | ite C T F =>
          rcases Bool.and_eq_true _ _ |>.mp hfree with ⟨hCT, hfF⟩
          rcases Bool.and_eq_true _ _ |>.mp hCT with ⟨hfC, hfT⟩
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ C v hfC
          simp only [evalProg, queriesProg, ← he1, hq1, List.nil_append]
          rcases evalProg O₁ g₀ C v with _ | ⟨val | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · cases val with
            | bool b => cases b <;> exact (ih _ (min_lt_succ g1 g₀)).1 O₁ O₂ _ v (by assumption)
            | _ => exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        | iter C S =>
          rcases Bool.and_eq_true _ _ |>.mp hfree with ⟨hf1, hf2⟩
          obtain ⟨he1, hq1⟩ := ihP O₁ O₂ C v hf1
          simp only [evalProg, queriesProg, ← he1, hq1, List.nil_append]
          rcases evalProg O₁ g₀ C v with _ | ⟨val | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · cases val with
            | nat n => exact (ih _ (min_lt_succ g1 g₀)).2 O₁ O₂ n S v hf2
            | _ => exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
    · intro O₁ O₂ n S v hfree
      cases n with
      | zero => exact ⟨by simp only [evalIter], by simp only [queriesIter]⟩
      | succ n₀ =>
        cases g with
        | zero => exact ⟨by simp only [evalIter], by simp only [queriesIter]⟩
        | succ g₀ =>
          obtain ⟨he1, hq1⟩ := (ih g₀ (Nat.lt_succ_self g₀)).1 O₁ O₂ S v hfree
          simp only [evalIter, queriesIter, ← he1, hq1, List.nil_append]
          rcases evalProg O₁ g₀ S v with _ | ⟨w | _, g1⟩
          · exact ⟨rfl, rfl⟩
          · exact (ih _ (min_lt_succ g1 g₀)).2 O₁ O₂ n₀ S w hfree
          · exact ⟨rfl, rfl⟩

/-- An oracle-free program evaluates identically under every pair of partial oracles `O₁, O₂`. -/
theorem evalProg_oracleFree (O₁ O₂ : Word → Option Bool) (g : ℕ) {P : LutzProg}
    (hfree : isOracleFree P = true) (v : LutzVal) :
    evalProg O₁ g P v = evalProg O₂ g P v :=
  (eval_oracleFree_mutual g).1 O₁ O₂ P v hfree |>.1

/-- Table soundness: if every entry `(q, b)` answered by `tbl` agrees with `A q` and table-driven
evaluation completes with `.done out`, then `evalProg (totalOracle A)` produces the exact same
result and remaining budget. -/
theorem evalProg_table_sound {A : Oracle} {tbl : List LutzVal}
    (htbl : ∀ q b, lookupTable tbl q = some b → A q = b)
    {g : ℕ} {P : LutzProg} {v out : LutzVal} {r : ℕ}
    (h : evalProg (lookupTable tbl) g P v = some (.done out, r)) :
    evalProg (totalOracle A) g P v = some (.done out, r) := by
  have hcongr : ∀ q ∈ queriesProg (lookupTable tbl) g P v,
      lookupTable tbl q = totalOracle A q := by
    intro q hq
    obtain ⟨b, hb⟩ := queries_answered_of_done g (lookupTable tbl) P v out r h q hq
    rw [hb, totalOracle, htbl q b hb]
  rw [← (evalProg_congr hcongr).1]; exact h
where
  queries_answered_of_done :
      ∀ (g : ℕ) (O : Word → Option Bool) (P : LutzProg) (v out : LutzVal) (r : ℕ),
        evalProg O g P v = some (.done out, r) →
        ∀ q ∈ queriesProg O g P v, ∃ b, O q = some b := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      intro O P v out r he q hq
      cases g with
      | zero => simp only [evalProg] at he; cases he
      | succ g₀ =>
        cases P with
        | id | constVal _ | prim _ | simTable => simp only [queriesProg] at hq; cases hq
        | query =>
          cases v with
          | word q0 =>
            simp only [queriesProg, List.mem_singleton] at hq; subst hq
            simp only [evalProg] at he
            cases ho : O q with
            | none => rw [ho] at he; cases he
            | some b => exact ⟨b, rfl⟩
          | _ => simp only [queriesProg] at hq; cases hq
        | comp P Q =>
          simp only [evalProg, queriesProg] at he hq
          rcases h1 : evalProg O g₀ P v with _ | ⟨w | _, g1⟩ <;> rw [h1] at he hq
          · cases he
          · rcases List.mem_append.mp hq with hq | hq
            · exact ih g₀ (Nat.lt_succ_self g₀) O P v w g1 h1 q hq
            · exact ih _ (min_lt_succ g1 g₀) O Q w out r he q hq
          · cases he
        | mkPair P Q =>
          simp only [evalProg, queriesProg] at he hq
          rcases h1 : evalProg O g₀ P v with _ | ⟨a | _, g1⟩ <;> rw [h1] at he hq
          · cases he
          · dsimp only at he
            rcases h2 : evalProg O (min g1 g₀) Q v with _ | ⟨b | _, g2⟩ <;> rw [h2] at he
            · cases he
            · rcases List.mem_append.mp hq with hq | hq
              · exact ih g₀ (Nat.lt_succ_self g₀) O P v a g1 h1 q hq
              · exact ih _ (min_lt_succ g1 g₀) O Q v b g2 h2 q hq
            · cases he
          · cases he
        | ite C T F =>
          simp only [evalProg, queriesProg] at he hq
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩ <;> rw [h1] at he hq
          · cases he
          · cases val with
            | bool b =>
              cases b <;> rcases List.mem_append.mp hq with hq | hq
              · exact ih g₀ (Nat.lt_succ_self g₀) O C v (.bool false) g1 h1 q hq
              · exact ih _ (min_lt_succ g1 g₀) O F v out r he q hq
              · exact ih g₀ (Nat.lt_succ_self g₀) O C v (.bool true) g1 h1 q hq
              · exact ih _ (min_lt_succ g1 g₀) O T v out r he q hq
            | _ => cases he
          · cases he
        | iter C S =>
          simp only [evalProg, queriesProg] at he hq
          rcases h1 : evalProg O g₀ C v with _ | ⟨val | _, g1⟩ <;> rw [h1] at he hq
          · cases he
          · cases val with
            | nat n =>
              rcases List.mem_append.mp hq with hq | hq
              · exact ih g₀ (Nat.lt_succ_self g₀) O C v (.nat n) g1 h1 q hq
              · exact queriesIter_answered ih _ (min_lt_succ g1 g₀) O n S v out r he q hq
            | _ => cases he
          · cases he
  queriesIter_answered {g : ℕ}
      (ih : ∀ m < g, ∀ O P v out r, evalProg O m P v = some (.done out, r) →
        ∀ q ∈ queriesProg O m P v, ∃ b, O q = some b) :
      ∀ (m : ℕ), m < g → ∀ O n S v out r, evalIter O m n S v = some (.done out, r) →
        ∀ q ∈ queriesIter O m n S v, ∃ b, O q = some b := by
    intro m hm O n
    induction n generalizing m with
    | zero => intro S v out r _ q hq; simp only [queriesIter] at hq; cases hq
    | succ n₀ ihn =>
      intro S v out r he q hq
      cases m with
      | zero => simp only [evalIter] at he; cases he
      | succ m₀ =>
        simp only [evalIter, queriesIter] at he hq
        rcases h1 : evalProg O m₀ S v with _ | ⟨w | _, g1⟩ <;> rw [h1] at he hq
        · cases he
        · rcases List.mem_append.mp hq with hq | hq
          · exact ih m₀ (Nat.lt_trans (Nat.lt_succ_self m₀) hm) O S v w g1 h1 q hq
          · exact ihn _ (Nat.lt_trans (min_lt_succ g1 m₀) hm) S w out r he q hq
        · cases he

/-- Table completeness: if `tbl` answers every query issued by `evalProg (totalOracle A) g P v`
with `A q`, then `evalProg (lookupTable tbl) g P v` produces the exact same outcome. -/
theorem evalProg_table_complete {A : Oracle} {tbl : List LutzVal} {g : ℕ} {P : LutzProg}
    {v : LutzVal} (hcov : ∀ q ∈ queriesProg (totalOracle A) g P v, lookupTable tbl q = some (A q)) :
    evalProg (lookupTable tbl) g P v = evalProg (totalOracle A) g P v :=
  ((evalProg_congr (fun q hq => (hcov q hq).symm)).1).symm

/-- Builds a table `List LutzVal` answering a finite list of queries `qs` via oracle `A`. -/
def buildQueryTable (A : Oracle) (qs : List Word) : List LutzVal :=
  qs.map fun q => .pair (.word q) (.bool (A q))

/-- `lookupTable (buildQueryTable A qs) q = some (A q)` whenever `q ∈ qs`. -/
theorem lookupTable_buildQueryTable_of_mem (A : Oracle) :
    ∀ {qs : List Word} {q : Word}, q ∈ qs →
      lookupTable (buildQueryTable A qs) q = some (A q) := by
  intro qs
  induction qs with
  | nil => intro _ h; cases h
  | cons q₀ rest ih =>
    intro q h
    change (if q₀ == q then some (A q₀) else lookupTable (buildQueryTable A rest) q) = some (A q)
    by_cases heq : q₀ = q
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl heq
      · exact ih hmem

/-- Every entry answered by `buildQueryTable A qs` agrees with `A`. -/
theorem lookupTable_buildQueryTable_sound (A : Oracle) :
    ∀ {qs : List Word} {q : Word} {b : Bool},
      lookupTable (buildQueryTable A qs) q = some b → A q = b := by
  intro qs
  induction qs with
  | nil => intro _ _ h; cases h
  | cons q₀ rest ih =>
    intro q b h
    change (if q₀ == q then some (A q₀) else lookupTable (buildQueryTable A rest) q) = some b at h
    by_cases heq : q₀ = q
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at h; exact Option.some.inj h
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h; exact ih h

/-- Under a total oracle `totalOracle A`, `evalProg` never pauses with `.need`. -/
theorem evalProg_total_no_need (A : Oracle) (g : ℕ) (P : LutzProg) (v : LutzVal) (q : Word) (r : ℕ) :
    evalProg (totalOracle A) g P v ≠ some (.need q, r) :=
  (aux g).1 P v q r
where
  aux : ∀ g : ℕ,
      (∀ P v q r, evalProg (totalOracle A) g P v ≠ some (.need q, r)) ∧
      (∀ n S v q r, evalIter (totalOracle A) g n S v ≠ some (.need q, r)) := by
    intro g
    induction g using Nat.strong_induction_on with
    | h g ih =>
      constructor
      · intro P v q r he
        cases g with
        | zero => simp only [evalProg] at he; cases he
        | succ g₀ =>
          have ihP := (ih g₀ (Nat.lt_succ_self g₀)).1
          cases P with
          | id => simp only [evalProg] at he; exact no_done_eq_need he
          | constVal _ | prim _ =>
            simp only [evalProg] at he; exact no_done_eq_need (congrArg some (ite_some_eq he).2)
          | query =>
            cases v with
            | word q0 => simp only [evalProg, totalOracle] at he; exact no_done_eq_need he
            | _ => simp only [evalProg] at he; cases he
          | simTable =>
            simp only [evalProg] at he
            cases hd : decodeSimArgs v with
            | none => rw [hd] at he; cases he
            | some t =>
              rcases t with ⟨_, _, _, _⟩; rw [hd] at he
              exact no_done_eq_need (congrArg some (ite_some_eq he).2)
          | comp P Q =>
            simp only [evalProg] at he
            rcases h1 : evalProg (totalOracle A) g₀ P v with _ | ⟨w | q0, g1⟩ <;> rw [h1] at he
            · cases he
            · exact (ih _ (min_lt_succ g1 g₀)).1 Q w q r he
            · exact ihP P v q0 g1 h1
          | mkPair P Q =>
            simp only [evalProg] at he
            rcases h1 : evalProg (totalOracle A) g₀ P v with _ | ⟨a | q0, g1⟩ <;> rw [h1] at he
            · cases he
            · dsimp only at he
              rcases h2 : evalProg (totalOracle A) (min g1 g₀) Q v with _ | ⟨b | q0, g2⟩ <;> rw [h2] at he
              · cases he
              · dsimp only at he; exact no_done_eq_need (congrArg some (ite_some_eq he).2)
              · exact (ih _ (min_lt_succ g1 g₀)).1 Q v q0 g2 h2
            · exact ihP P v q0 g1 h1
          | ite C T F =>
            simp only [evalProg] at he
            rcases h1 : evalProg (totalOracle A) g₀ C v with _ | ⟨val | q0, g1⟩ <;> rw [h1] at he
            · cases he
            · cases val with
              | bool b => cases b <;> exact (ih _ (min_lt_succ g1 g₀)).1 _ v q r he
              | _ => cases he
            · exact ihP C v q0 g1 h1
          | iter C S =>
            simp only [evalProg] at he
            rcases h1 : evalProg (totalOracle A) g₀ C v with _ | ⟨val | q0, g1⟩ <;> rw [h1] at he
            · cases he
            · cases val with
              | nat n => exact (ih _ (min_lt_succ g1 g₀)).2 n S v q r he
              | _ => cases he
            · exact ihP C v q0 g1 h1
      · intro n S v q r he
        cases n with
        | zero => simp only [evalIter] at he; exact no_done_eq_need he
        | succ n₀ =>
          cases g with
          | zero => simp only [evalIter] at he; cases he
          | succ g₀ =>
            simp only [evalIter] at he
            rcases h1 : evalProg (totalOracle A) g₀ S v with _ | ⟨w | q0, g1⟩ <;> rw [h1] at he
            · cases he
            · exact (ih _ (min_lt_succ g1 g₀)).2 n₀ S w q r he
            · exact (ih g₀ (Nat.lt_succ_self g₀)).1 S v q0 g1 h1

/-- Syntactic oracle substitution: replaces every `.query` node in `P` with `Q`. -/
def substOracle (Q : LutzProg) : LutzProg → LutzProg
  | .id => .id
  | .constVal c => .constVal c
  | .prim op => .prim op
  | .comp P₁ P₂ => .comp (substOracle Q P₁) (substOracle Q P₂)
  | .mkPair P₁ P₂ => .mkPair (substOracle Q P₁) (substOracle Q P₂)
  | .ite C T F => .ite (substOracle Q C) (substOracle Q T) (substOracle Q F)
  | .iter C S => .iter (substOracle Q C) (substOracle Q S)
  | .query => Q
  | .simTable => .simTable

/-- Substituting an oracle-free `Q` yields an oracle-free program. -/
theorem isOracleFree_substOracle {Q : LutzProg} (hQ : isOracleFree Q = true) :
    ∀ P : LutzProg, isOracleFree (substOracle Q P) = true
  | .id => rfl
  | .constVal _ => rfl
  | .prim _ => rfl
  | .comp P₁ P₂ => by
    simp only [substOracle, isOracleFree, isOracleFree_substOracle hQ P₁,
      isOracleFree_substOracle hQ P₂, Bool.and_self]
  | .mkPair P₁ P₂ => by
    simp only [substOracle, isOracleFree, isOracleFree_substOracle hQ P₁,
      isOracleFree_substOracle hQ P₂, Bool.and_self]
  | .ite C T F => by
    simp only [substOracle, isOracleFree, isOracleFree_substOracle hQ C,
      isOracleFree_substOracle hQ T, isOracleFree_substOracle hQ F, Bool.and_self]
  | .iter C S => by
    simp only [substOracle, isOracleFree, isOracleFree_substOracle hQ C,
      isOracleFree_substOracle hQ S, Bool.and_self]
  | .query => hQ
  | .simTable => rfl

/-- Helper specification for `evalIter`: if `stepP` maps `f j` to `f (j + 1)` within budget
`stepBud`, then `evalIter` reaches `f (k + n)` within budget `n * (stepBud + 1)`. -/
theorem evalIter_spec (O : Word → Option Bool) (stepP : LutzProg) (stepBud : ℕ)
    (f : ℕ → LutzVal)
    (hstep : ∀ j, ∃ r, evalProg O stepBud stepP (f j) = some (.done (f (j + 1)), r)) :
    ∀ n k, ∃ r, evalIter O (n * (stepBud + 1)) n stepP (f k) = some (.done (f (k + n)), r) := by
  intro n
  induction n with
  | zero => intro k; exact ⟨0, by simp only [evalIter, Nat.zero_mul, Nat.add_zero]⟩
  | succ n ih =>
    intro k
    have hmul : (n + 1) * (stepBud + 1) = (stepBud + n * (stepBud + 1)) + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm _ (stepBud + 1), Nat.add_right_comm]
    obtain ⟨r1, hr1⟩ := hstep k
    have h1s := evalProg_shift (n * (stepBud + 1)) hr1
    have hmin := min_add_eq_left_lt (evalProg_rem_lt hr1) (n * (stepBud + 1))
    obtain ⟨r2, hr2⟩ := ih (k + 1)
    have h2s := evalIter_shift r1 hr2
    rw [Nat.add_comm _ r1, Nat.add_assoc k 1 n, Nat.add_comm 1 n] at h2s
    refine ⟨r2 + r1, ?_⟩
    rw [hmul]; simp only [evalIter, h1s, hmin, h2s]

/-- Budget bound helper for `.comp`. -/
theorem evalProg_comp_spec {O : Word → Option Bool} {P Q : LutzProg} {v w z : LutzVal}
    {b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 P v = some (.done w, r1))
    (h2 : evalProg O b2 Q w = some (.done z, r2)) :
    ∃ r, evalProg O (b1 + b2 + 1) (.comp P Q) v = some (.done z, r) := by
  have h1s := evalProg_shift b2 h1
  have hmin := min_add_eq_left_lt (evalProg_rem_lt h1) b2
  have h2s := evalProg_shift r1 h2
  rw [Nat.add_comm b2 r1] at h2s
  exact ⟨r2 + r1, by simp only [evalProg, h1s, hmin, h2s]⟩

/-- Budget bound helper for `.mkPair`. -/
theorem evalProg_mkPair_spec {O : Word → Option Bool} {P Q : LutzProg} {v a b : LutzVal}
    {b1 b2 r1 r2 : ℕ}
    (h1 : evalProg O b1 P v = some (.done a, r1))
    (h2 : evalProg O b2 Q v = some (.done b, r2)) :
    ∃ r, evalProg O (b1 + b2 + valSize a + valSize b + 2) (.mkPair P Q) v =
      some (.done (.pair a b), r) := by
  set S := valSize a + valSize b + 1
  have h1s := evalProg_shift (b2 + S) h1
  have hmin := min_add_eq_left_lt (evalProg_rem_lt h1) (b2 + S)
  have h2s := evalProg_shift (r1 + S) h2
  rw [Nat.add_left_comm b2 r1 S] at h2s
  have hle : S ≤ r2 + (r1 + S) := Nat.le_trans (Nat.le_add_left S r1) (Nat.le_add_left _ r2)
  have htop : b1 + b2 + valSize a + valSize b + 2 = (b1 + (b2 + S)) + 1 := by
    simp only [S, Nat.add_assoc]
  refine ⟨r2 + (r1 + S) - S, ?_⟩
  rw [htop]; simp only [evalProg, h1s, hmin, h2s, S] at hle ⊢
  simp only [hle, ↓reduceIte]

/-- Budget bound helper for `.prim`. -/
theorem evalProg_prim_spec (O : Word → Option Bool) (op : LutzPrim) (v : LutzVal) :
    evalProg O (valSize (evalPrim op v) + 1) (.prim op) v = some (.done (evalPrim op v), 0) := by
  simp only [evalProg, Nat.le_refl, ↓reduceIte, Nat.sub_self]

/-- Budget bound helper for `.constVal`. -/
theorem evalProg_constVal_spec (O : Word → Option Bool) (c v : LutzVal) :
    evalProg O (valSize c + 1) (.constVal c) v = some (.done c, 0) := by
  simp only [evalProg, Nat.le_refl, ↓reduceIte, Nat.sub_self]

/-- Budget bound helper for `.id`. -/
theorem evalProg_id_spec (O : Word → Option Bool) (v : LutzVal) :
    evalProg O 1 .id v = some (.done v, 0) := by simp only [evalProg]

/-- Budget bound helper for `.query` against a total oracle `A`. -/
theorem evalProg_query_spec (A : Oracle) (q : Word) :
    evalProg (totalOracle A) 1 .query (.word q) = some (.done (.bool (A q)), 0) := by
  simp only [evalProg, totalOracle]

/-! ## Section 3: Concrete Clocked Complexity Classes and Canonical `satOracle` -/

/-- Relativized polynomial time `P^A`: decided by a clocked `LutzProg` with polynomial budget. -/
def InP (A : Oracle) (L : Lang) : Prop :=
  ∃ (P : LutzProg) (tB : PolyBound),
    ∀ x : Word, runBool A (tB.eval x.length) P x = some (L x)

/-- Relativized nondeterministic polynomial time `NP^A`: decided via a total `P^A` verifier. -/
def InNP (A : Oracle) (L : Lang) : Prop :=
  ∃ (V : LutzProg) (tB wB : PolyBound),
    (∀ z : Word, ∃ b : Bool, runBool A (tB.eval z.length) V z = some b) ∧
    ∀ x : Word,
      L x = true ↔
        ∃ w : Word, w.length ≤ wB.eval x.length ∧
          runBool A (tB.eval (pairWord x w).length) V (pairWord x w) = some true

/-- Relativized co-nondeterministic polynomial time `co-NP^A`. -/
def InCoNP (A : Oracle) (L : Lang) : Prop :=
  InNP A (fun x => !L x)

/-- Relativized `Δ_2^{P, A} = P^{NP^A}`. -/
def InDelta2P (A : Oracle) (L : Lang) : Prop :=
  ∃ B : Oracle, InNP A B ∧ InP B L

/-- Relativized polynomial hierarchy `Σ_k^{P, A}` via alternating polynomial-length quantifiers:
`Σ_0^{P, A} = P^A`, and `Σ_{k+1}^{P, A} = ∃ w (|w| ≤ poly(|x|)), Π_k^{P, A}(⟨x, w⟩)`. -/
def InSigmaP (A : Oracle) : ℕ → Lang → Prop
  | 0, L => InP A L
  | k + 1, L =>
    ∃ (B : Lang) (wB : PolyBound),
      InSigmaP A k (fun z => !B z) ∧
      ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ wB.eval x.length ∧ B (pairWord x w) = true

/-- Relativized `Π_k^{P, A}` = complements of `Σ_k^{P, A}`. -/
def InPiP (A : Oracle) (k : ℕ) (L : Lang) : Prop :=
  InSigmaP A k (fun x => !L x)

/-- Relativized polynomial hierarchy `PH^A = ⋃_k Σ_k^{P, A}`. -/
def InPH (A : Oracle) (L : Lang) : Prop :=
  ∃ k : ℕ, InSigmaP A k L

/-- Relativized linear exponential time `E^A = DTIME^A(2^{O(n)})`. -/
def InE (A : Oracle) (L : Lang) : Prop :=
  ∃ (P : LutzProg) (c : ℕ),
    ∀ x : Word, runBool A (2 ^ (c * (x.length + 1))) P x = some (L x)

/-- Relativized exponential time `EXP^A = DTIME^A(2^{n^{O(1)}})`. -/
def InEXP (A : Oracle) (L : Lang) : Prop :=
  ∃ (P : LutzProg) (eB : ExpBound),
    ∀ x : Word, runBool A (eB.eval x.length) P x = some (L x)

/-- Nonuniform polynomial-time class `P/poly` with polynomial-size advice strings. -/
def InPPoly (L : Lang) : Prop :=
  ∃ (V : LutzProg) (tB aB : PolyBound),
    isOracleFree V = true ∧
    ∀ n : ℕ, ∃ α : Word, α.length ≤ aB.eval n ∧
      ∀ x : Word, x.length = n → runBool emptyOracle (tB.eval n) V (pairWord x α) = some (L x)

/-- Nonuniform linear-advice class `P/linear(c)` with advice length `≤ c * n`. -/
def InPLinear (c : ℕ) (L : Lang) : Prop :=
  ∃ (V : LutzProg) (tB : PolyBound),
    isOracleFree V = true ∧
    ∀ n : ℕ, ∃ α : Word, α.length ≤ c * n ∧
      ∀ x : Word, x.length = n → runBool emptyOracle (tB.eval n) V (pairWord x α) = some (L x)

/-- Nonuniform logarithmic-advice class `P/log` with advice length `≤ c * (log₂ n + 1)`. -/
def InPLog (L : Lang) : Prop :=
  ∃ (c : ℕ) (V : LutzProg) (tB : PolyBound),
    isOracleFree V = true ∧
    ∀ n : ℕ, ∃ α : Word, α.length ≤ c * (Nat.log2 n + 1) ∧
      ∀ x : Word, x.length = n → runBool emptyOracle (tB.eval n) V (pairWord x α) = some (L x)

/-- A language is sparse iff at most polynomially many strings of each length belong to it. -/
def IsSparse (A : Lang) : Prop :=
  ∃ p : PolyBound, ∀ n : ℕ, ((wordsOfLen n).filter A).length ≤ p.eval n

/-- A language is tally iff every accepted string is unary (`1^n`). -/
def IsTally (A : Lang) : Prop :=
  ∀ w : Word, A w = true → w = List.replicate w.length true

/-- Exact cumulative census `|A ∩ {0,1}^{≤ m}|` of language `A` up to length `m`. -/
def census (A : Lang) (m : ℕ) : ℕ :=
  (List.range (m + 1)).foldl (fun acc k => acc + ((wordsOfLen k).filter A).length) 0

/-- Canonical computable `NP`-complete universal bounded-verification oracle `satOracle` (`K_NP`). -/
def satOracle (x : Word) : Bool :=
  match unpairWord x with
  | none => false
  | some (codeW, r1) =>
    match unpairWord r1 with
    | none => false
    | some (argW, r2) =>
      match unpairWord r2 with
      | none => false
      | some (budW, witLenW) =>
        let prog := decodeProg (wordToNat codeW)
        let bud := budW.length
        let wlen := witLenW.length
        (List.range (wlen + 1)).any fun k =>
          (wordsOfLen k).any fun w =>
            match evalProg (lookupTable []) bud prog (.word (pairWord argW w)) with
            | some (.done (.bool true), _) => true
            | _ => false

/-- Exact existential characterization of `satOracle` on well-formed encodings. -/
theorem satOracle_spec (code : ℕ) (arg budW witLenW : Word) :
    satOracle (pairWord (natToWord code) (pairWord arg (pairWord budW witLenW))) = true ↔
      ∃ w : Word, w.length ≤ witLenW.length ∧
        ∃ r, evalProg (lookupTable []) budW.length (decodeProg code) (.word (pairWord arg w)) =
          some (.done (.bool true), r) := by
  simp only [satOracle, unpairWord_pairWord, wordToNat_natToWord, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, w, hw, hmatch⟩
    have hlen : w.length = k := (mem_wordsOfLen_iff k w).mp hw
    cases he : evalProg (lookupTable []) budW.length (decodeProg code) (.word (pairWord arg w)) with
    | none => rw [he] at hmatch; cases hmatch
    | some p =>
      rcases p with ⟨res, r⟩; rw [he] at hmatch
      cases res with
      | need _ => cases hmatch
      | done val =>
        cases val with
        | bool b =>
          cases b
          · cases hmatch
          · exact ⟨w, hlen ▸ Nat.lt_succ_iff.mp hk, r, he⟩
        | _ => cases hmatch
  · rintro ⟨w, hle, r, he⟩
    exact ⟨w.length, Nat.lt_succ_of_le hle, w, (mem_wordsOfLen_iff w.length w).mpr rfl,
      by rw [he]⟩

/-- A sparse language whose cumulative census `|A ∩ {0,1}^{≤ m}|` is computable in `FP^{A ⊕ SAT}`
(covering both `TALLY` and `SPARSE ∩ NP`). -/
def IsCensusSparse (A : Lang) : Prop :=
  IsSparse A ∧
  ∃ (C : LutzProg) (tB : PolyBound),
    ∀ m : ℕ, runNat (joinOracle A satOracle) (tB.eval m) C (List.replicate m true) =
      some (census A m)

/-- Every `P^A` language has its complement in `P^A`. -/
theorem inP_compl {A : Oracle} {L : Lang} (h : InP A L) : InP A (fun x => !L x) := by
  rcases h with ⟨P, tB, hP⟩
  refine ⟨.comp P (.prim .boolNot), tB.add (PolyBound.const 4), fun x => ?_⟩
  obtain ⟨_, he⟩ := runBool_eq_some (hP x)
  have hprim : evalProg (totalOracle A) 2 (.prim .boolNot) (.bool (L x)) =
      some (.done (.bool (!L x)), 0) :=
    evalProg_prim_spec (totalOracle A) .boolNot (.bool (L x))
  obtain ⟨_, hr'⟩ := evalProg_comp_spec he hprim
  have h1 := tB.le_add (PolyBound.const 4) x.length
  have h4 : (PolyBound.const 4).eval x.length = 4 := Nat.mul_one 4
  have hle : tB.eval x.length + 2 + 1 ≤ (tB.add (PolyBound.const 4)).eval x.length := by
    rw [h4] at h1; rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) h1
  unfold runBool runVal; rw [evalProg_mono hle hr']

/-- Every oracle `A` is decidable in `P^A` via a single `.query`. -/
theorem inP_self (A : Oracle) : InP A A :=
  ⟨.query, PolyBound.const 1, fun x => by
    simp only [runBool, runVal, PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one,
      evalProg, totalOracle]⟩

/-- `Σ_0^{P, A}` is identically `P^A`. -/
theorem inSigmaP_zero_iff (A : Oracle) (L : Lang) : InSigmaP A 0 L ↔ InP A L := Iff.rfl

/-- `Π_0^{P, A}` is equivalent to `P^A`. -/
theorem inPiP_zero_iff (A : Oracle) (L : Lang) : InPiP A 0 L ↔ InP A L :=
  ⟨fun h => by simpa [Bool.not_not] using inP_compl h, inP_compl⟩

/-- `Σ_1^{P, A}` is equivalent to `NP^A`. -/
theorem inSigmaP_one_iff (A : Oracle) (L : Lang) : InSigmaP A 1 L ↔ InNP A L := by
  constructor
  · rintro ⟨B, wB, hB, hL⟩
    rcases (inPiP_zero_iff A B).mp hB with ⟨P, tB, hP⟩
    refine ⟨P, tB, wB, fun z => ⟨B z, hP z⟩, fun x => ?_⟩
    rw [hL x]
    constructor <;> rintro ⟨w, hw, hbw⟩ <;> refine ⟨w, hw, ?_⟩
    · rw [hP (pairWord x w), hbw]
    · have := hP (pairWord x w); rw [hbw] at this; exact (Option.some.inj this).symm
  · rintro ⟨V, tB, wB, htot, hL⟩
    let B : Lang := fun z => (runBool A (tB.eval z.length) V z).getD false
    have hBP : InP A B := ⟨V, tB, fun z => by
      obtain ⟨b, hb⟩ := htot z; simp only [B, hb, Option.getD_some]⟩
    refine ⟨B, wB, (inPiP_zero_iff A B).mpr hBP, fun x => ?_⟩
    rw [hL x]
    constructor <;> rintro ⟨w, hw, hbw⟩ <;> refine ⟨w, hw, ?_⟩
    · simp only [B, hbw, Option.getD_some]
    · obtain ⟨b, hb⟩ := htot (pairWord x w)
      simp only [B, hb, Option.getD_some] at hbw; rw [hb, hbw]

/-- `P^A ⊆ NP^A`. -/
theorem inP_subset_inNP {A : Oracle} {L : Lang} (h : InP A L) : InNP A L := by
  rw [← inSigmaP_one_iff]
  rcases h with ⟨P, tB, hP⟩
  let B : Lang := fun z => L (fstWord z)
  have hBP : InP A B := by
    refine ⟨.comp (.prim .fstWordOp) P, tB.add (PolyBound.linear 3), fun z => ?_⟩
    have h1 : evalProg (totalOracle A) ((fstWord z).length + 2) (.prim .fstWordOp) (.word z) =
        some (.done (.word (fstWord z)), 0) :=
      evalProg_prim_spec (totalOracle A) .fstWordOp (.word z)
    have hf := fstWord_length_le z
    obtain ⟨_, he⟩ := runBool_eq_some (hP (fstWord z))
    obtain ⟨_, hr'⟩ := evalProg_comp_spec h1 he
    have ha := tB.le_add (PolyBound.linear 3) z.length
    have hlin : (PolyBound.linear 3).eval z.length = 3 * (z.length + 1) := by
      rw [PolyBound.linear, PolyBound.eval, Nat.pow_one]
    have hbud : (fstWord z).length + 2 + tB.eval (fstWord z).length + 1 ≤
        (tB.add (PolyBound.linear 3)).eval z.length := by
      rw [hlin] at ha
      have h3 : (fstWord z).length + 3 ≤ 3 * (z.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.le_trans hf (Nat.le_mul_of_pos_left _ (Nat.succ_pos 2))) 3
      rw [Nat.add_right_comm _ _ 1, Nat.add_assoc _ 2 1, Nat.add_comm]
      exact Nat.le_trans (Nat.add_le_add (tB.eval_mono hf) h3) ha
    unfold runBool runVal; rw [evalProg_mono hbud hr']
  exact ⟨B, PolyBound.const 0, (inPiP_zero_iff A B).mpr hBP, fun x =>
    ⟨fun hx => ⟨[], Nat.le_refl 0, by simp only [B, fstWord_pairWord, hx]⟩,
     fun ⟨_, _, hw⟩ => by simp only [B, fstWord_pairWord] at hw; exact hw⟩⟩

/-- `P^A ⊆ co-NP^A`. -/
theorem inP_subset_inCoNP {A : Oracle} {L : Lang} (h : InP A L) : InCoNP A L :=
  inP_subset_inNP (inP_compl h)

/-- `NP^A ⊆ Δ_2^{P, A}`. -/
theorem inNP_subset_inDelta2P {A : Oracle} {L : Lang} (h : InNP A L) : InDelta2P A L :=
  ⟨L, h, inP_self L⟩

/-- `co-NP^A ⊆ Δ_2^{P, A}`. -/
theorem inCoNP_subset_inDelta2P {A : Oracle} {L : Lang} (h : InCoNP A L) : InDelta2P A L :=
  ⟨fun x => !L x, h, by simpa [Bool.not_not] using inP_compl (inP_self (fun x => !L x))⟩

/-- `P^A ⊆ Δ_2^{P, A}`. -/
theorem inP_subset_inDelta2P {A : Oracle} {L : Lang} (h : InP A L) : InDelta2P A L :=
  inNP_subset_inDelta2P (inP_subset_inNP h)

/-- Oracle monotonicity for `Σ_k^{P, A}` whenever `P^A ⊆ P^B`. -/
theorem inSigmaP_of_inP_subset {A B : Oracle} (hsub : ∀ L, InP A L → InP B L) :
    ∀ (k : ℕ) (L : Lang), InSigmaP A k L → InSigmaP B k L
  | 0, L, h => hsub L h
  | k + 1, _, ⟨M, wB, hM, hL⟩ => ⟨M, wB, inSigmaP_of_inP_subset hsub k _ hM, hL⟩

/-- Every `P^A` language belongs to `E^A`. -/
theorem inP_subset_inE {A : Oracle} {L : Lang} (h : InP A L) : InE A L := by
  rcases h with ⟨P, tB, hP⟩
  refine ⟨P, tB.c + tB.k + 1, fun x => ?_⟩
  have hle : tB.eval x.length ≤ 2 ^ ((tB.c + tB.k + 1) * (x.length + 1)) := by
    have := tB.eval_le_toExpBound x.length
    rwa [PolyBound.toExpBound, ExpBound.eval, Nat.pow_one] at this
  exact runBool_mono hle (hP x)

/-- Every `E^A` language belongs to `EXP^A`. -/
theorem inE_subset_inEXP {A : Oracle} {L : Lang} (h : InE A L) : InEXP A L := by
  rcases h with ⟨P, c, hP⟩
  exact ⟨P, ⟨c, 1⟩, fun x => by rw [ExpBound.eval, Nat.pow_one]; exact hP x⟩

/-- Every `P/linear(c)` language belongs to `P/poly`. -/
theorem inPLinear_subset_inPPoly {c : ℕ} {L : Lang} (h : InPLinear c L) : InPPoly L := by
  rcases h with ⟨V, tB, hfree, hV⟩
  refine ⟨V, tB, PolyBound.linear c, hfree, fun n => ?_⟩
  obtain ⟨α, hα, hdec⟩ := hV n
  exact ⟨α, Nat.le_trans hα (by
    rw [PolyBound.linear, PolyBound.eval, Nat.pow_one]
    exact Nat.mul_le_mul_left c (Nat.le_succ n)), hdec⟩

/-- Every `P/log` language belongs to `P/poly`. -/
theorem inPLog_subset_inPPoly {L : Lang} (h : InPLog L) : InPPoly L := by
  rcases h with ⟨c, V, tB, hfree, hV⟩
  refine ⟨V, tB, PolyBound.linear c, hfree, fun n => ?_⟩
  obtain ⟨α, hα, hdec⟩ := hV n
  exact ⟨α, Nat.le_trans hα (by
    rw [PolyBound.linear, PolyBound.eval, Nat.pow_one]
    exact Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.log2_le_self n) 1)), hdec⟩

/-- Every tally language is sparse (at most `1` string of each length). -/
theorem isTally_imp_isSparse {A : Lang} (h : IsTally A) : IsSparse A := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  simp only [PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]
  have hsub : (wordsOfLen n).filter A ⊆ [List.replicate n true] := by
    intro w hw
    rcases List.mem_filter.mp hw with ⟨hwm, hwa⟩
    have hlen : w.length = n := (mem_wordsOfLen_iff n w).mp hwm
    have ht := h w hwa
    rw [hlen] at ht
    simp [ht]
  have hnd : ((wordsOfLen n).filter A).Nodup := (wordsOfLen_nodup n).filter _
  exact hnd.length_le_of_subset hsub

/-! ## Section 4: Pure-`ℚ` Martingales, Kraft Conservation, Ville Inequality, and Measures -/

/-- Exact pure-`ℚ` martingale on finite binary prefixes `Word := List Bool`. -/
structure Martingale where
  -- Capital value `d(w) ∈ ℚ` on prefix `w`.
  val : Word → ℚ
  -- Solvency: capital is always nonnegative.
  nonneg : ∀ w : Word, 0 ≤ val w
  -- Fairness: average capital across one-bit extensions equals current capital.
  fair : ∀ w : Word, val (w ++ [false]) + val (w ++ [true]) = 2 * val w

/-- A martingale `d` succeeds on language `A` iff its capital along `charPrefix A n` is unbounded. -/
def Martingale.Succeeds (d : Martingale) (A : Lang) : Prop :=
  ∀ B : ℚ, ∃ n : ℕ, B ≤ d.val (charPrefix A n)

/-- Pointwise sum of two martingales. -/
def Martingale.add (d₁ d₂ : Martingale) : Martingale where
  val w := d₁.val w + d₂.val w
  nonneg w := add_nonneg (d₁.nonneg w) (d₂.nonneg w)
  fair w := by rw [add_add_add_comm, d₁.fair w, d₂.fair w, mul_add]

/-- Nonnegative rational scalar multiple of a martingale. -/
def Martingale.scale (c : ℚ) (hc : 0 ≤ c) (d : Martingale) : Martingale where
  val w := c * d.val w
  nonneg w := mul_nonneg hc (d.nonneg w)
  fair w := by rw [← mul_add, d.fair w, mul_left_comm]

/-- Exact Kraft conservation law for martingales: `∑_{|w| = n} d(w) = 2 ^ n * d([])`. -/
theorem martingale_kraft_conservation (d : Martingale) :
    ∀ n : ℕ, ((wordsOfLen n).map d.val).sum = (2 : ℚ) ^ n * d.val [] := by
  intro n
  induction n with
  | zero => simp only [wordsOfLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, pow_zero, one_mul]
  | succ n ih =>
    have hperm := (wordsOfLen_succ_perm_append n).map d.val
    rw [hperm.sum_eq, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hsum : ∀ l : List Word,
        (l.map (d.val ∘ (· ++ [false]))).sum + (l.map (d.val ∘ (· ++ [true]))).sum =
          2 * (l.map d.val).sum := by
      intro l
      induction l with
      | nil => simp
      | cons w ws ihs =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        rw [add_add_add_comm, d.fair w, ihs, mul_add]
    rw [hsum (wordsOfLen n), ih, pow_succ', mul_assoc]

/-- Stopping-time value function: freezes capital the first time any prefix hits `≥ lam`. -/
def stopAtVal (d : Martingale) (lam : ℚ) : Word → ℚ :=
  fun w => aux [] w
where
  aux (pref : Word) : Word → ℚ
    | [] => d.val pref
    | b :: rest => if lam ≤ d.val pref then d.val pref else aux (pref ++ [b]) rest

private theorem stopAtVal_aux_append (d : Martingale) (lam : ℚ) :
    ∀ (pref u : Word) (b : Bool),
      stopAtVal.aux d lam pref (u ++ [b]) =
        if lam ≤ d.val pref then d.val pref
        else if ∃ k ≤ u.length, lam ≤ d.val (pref ++ u.take k) then
          stopAtVal.aux d lam pref u
        else d.val (pref ++ u ++ [b]) := by
  intro pref u b
  induction u generalizing pref with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.le_zero, exists_eq_left, List.take_nil,
      List.append_nil, stopAtVal.aux]
    by_cases h : lam ≤ d.val pref <;> simp only [h, ↓reduceIte]
  | cons a us ih =>
    simp only [List.cons_append, stopAtVal.aux]
    by_cases hp : lam ≤ d.val pref
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte, ih (pref ++ [a])]
      by_cases hpa : lam ≤ d.val (pref ++ [a])
      · have hex : ∃ k ≤ (a :: us).length, lam ≤ d.val (pref ++ (a :: us).take k) :=
          ⟨1, Nat.succ_le_succ (Nat.zero_le _), hpa⟩
        simp only [hpa, hex, ↓reduceIte]
        cases us with | nil => rfl | cons _ _ => simp only [stopAtVal.aux, hpa, ↓reduceIte]
      · simp only [hpa, ↓reduceIte]
        have heq_ex : (∃ k ≤ us.length, lam ≤ d.val (pref ++ [a] ++ us.take k)) ↔
            (∃ k ≤ (a :: us).length, lam ≤ d.val (pref ++ (a :: us).take k)) := by
          constructor
          · rintro ⟨k, hk, h⟩
            exact ⟨k + 1, Nat.succ_le_succ hk, by rwa [List.append_assoc] at h⟩
          · rintro ⟨k, hk, h⟩
            cases k with
            | zero => rw [List.take_zero, List.append_nil] at h; exact absurd h hp
            | succ k₀ => exact ⟨k₀, Nat.le_of_succ_le_succ hk, by rwa [List.append_assoc]⟩
        by_cases hex : ∃ k ≤ us.length, lam ≤ d.val (pref ++ [a] ++ us.take k)
        · simp only [hex, heq_ex.mp hex, ↓reduceIte]
        · simp only [hex, show ¬ ∃ k ≤ (a :: us).length, lam ≤ d.val (pref ++ (a :: us).take k)
            from fun h => hex (heq_ex.mpr h), ↓reduceIte]
          exact congrArg d.val (by simp only [List.append_assoc, List.cons_append, List.nil_append])

/-- Stopped martingale `stopAt d lam`: freezes capital once a prefix reaches `≥ lam`. -/
def stopAt (d : Martingale) (lam : ℚ) : Martingale where
  val := stopAtVal d lam
  nonneg w := by
    suffices ∀ pref rest, 0 ≤ stopAtVal.aux d lam pref rest from this [] w
    intro pref rest
    induction rest generalizing pref with
    | nil => exact d.nonneg pref
    | cons b bs ih =>
      simp only [stopAtVal.aux]
      by_cases h : lam ≤ d.val pref
      · simp only [h, ↓reduceIte]; exact d.nonneg pref
      · simp only [h, ↓reduceIte]; exact ih (pref ++ [b])
  fair w := by
    simp only [stopAtVal]
    rw [stopAtVal_aux_append d lam [] w false, stopAtVal_aux_append d lam [] w true]
    by_cases h1 : lam ≤ d.val []
    · simp only [h1, ↓reduceIte]
      have : stopAtVal.aux d lam [] w = d.val [] := by
        cases w with | nil => rfl | cons _ _ => simp only [stopAtVal.aux, h1, ↓reduceIte]
      rw [this, two_mul]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ∃ k ≤ w.length, lam ≤ d.val ([] ++ w.take k)
      · simp only [h2, ↓reduceIte, two_mul]
      · simp only [h2, ↓reduceIte]
        have heq : stopAtVal.aux d lam [] w = d.val w := by
          suffices ∀ pref u, (¬ ∃ k ≤ u.length, lam ≤ d.val (pref ++ u.take k)) →
              stopAtVal.aux d lam pref u = d.val (pref ++ u) from this [] w h2
          intro pref u hu
          induction u generalizing pref with
          | nil => rw [stopAtVal.aux, List.append_nil]
          | cons a us ih =>
            have hpref : ¬ lam ≤ d.val pref :=
              fun h => hu ⟨0, Nat.zero_le _, by rwa [List.take_zero, List.append_nil]⟩
            simp only [stopAtVal.aux, hpref, ↓reduceIte]
            have hus : ¬ ∃ k ≤ us.length, lam ≤ d.val (pref ++ [a] ++ us.take k) :=
              fun ⟨k, hk, h⟩ => hu ⟨k + 1, Nat.succ_le_succ hk, by rwa [List.append_assoc] at h⟩
            rw [ih (pref ++ [a]) hus, List.append_assoc, List.singleton_append]
        rw [heq, List.nil_append]; exact d.fair w

/-- If any prefix `w.take k` (`k ≤ w.length`) exceeds `lam`, then `(stopAt d lam).val w ≥ lam`. -/
theorem stopAt_ge_of_prefix (d : Martingale) (lam : ℚ) :
    ∀ (w : Word) (k : ℕ), k ≤ w.length → lam ≤ d.val (w.take k) → lam ≤ (stopAt d lam).val w := by
  intro w k hk hlam
  suffices ∀ pref u k, k ≤ u.length → lam ≤ d.val (pref ++ u.take k) →
      lam ≤ stopAtVal.aux d lam pref u from this [] w k hk hlam
  intro pref u
  induction u generalizing pref with
  | nil => intro k _ h; rwa [List.take_nil, List.append_nil] at h
  | cons a us ih =>
    intro k hk h
    simp only [stopAtVal.aux]
    by_cases hp : lam ≤ d.val pref
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      cases k with
      | zero => rw [List.take_zero, List.append_nil] at h; exact absurd h hp
      | succ k₀ =>
        exact ih (pref ++ [a]) k₀ (Nat.le_of_succ_le_succ hk) (by rwa [List.append_assoc])

/-- Exact Ville prefix exceedance inequality: for every martingale `d`, horizon `n`, and
threshold `lam`, the count of length-`n` strings whose prefix ever reaches `≥ lam` satisfies
`count * lam ≤ 2 ^ n * d([])`. -/
theorem martingale_ville_prefix_bound (d : Martingale) (n : ℕ) (lam : ℚ) :
    (((wordsOfLen n).filter fun w => decide (∃ k ≤ n, lam ≤ d.val (w.take k))).length : ℚ) * lam ≤
      (2 : ℚ) ^ n * d.val [] := by
  have hcons := martingale_kraft_conservation (stopAt d lam) n
  have hinit : (stopAt d lam).val [] = d.val [] := rfl
  rw [hinit] at hcons
  rw [← hcons]
  have hle : ∀ l : List Word, (∀ w ∈ l, w.length = n) →
      ((l.filter fun w => decide (∃ k ≤ n, lam ≤ d.val (w.take k))).length : ℚ) * lam ≤
        (l.map (stopAt d lam).val).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons w ws ih =>
      have hwl : w.length = n := hl w (List.mem_cons_self ..)
      have ih' := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hp : (decide (∃ k ≤ n, lam ≤ d.val (w.take k))) = true
      · simp only [hp, ↓reduceIte]
        rcases of_decide_eq_true hp with ⟨k, hk, hdk⟩
        have hst := stopAt_ge_of_prefix d lam w k (hwl.symm ▸ hk) hdk
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
        exact add_le_add hst ih'
      · simp only [hp]
        exact le_add_of_nonneg_of_le ((stopAt d lam).nonneg w) ih'
  exact hle (wordsOfLen n) (fun w hw => (mem_wordsOfLen_iff n w).mp hw)

/-- Polynomial-time computable martingale (`p`-martingale, oracle-free). -/
structure PTimeMartingale extends Martingale where
  -- Concrete clocked program computing `val w`.
  prog : LutzProg
  -- Polynomial budget bound on prefix length `|w|`.
  bound : PolyBound
  -- Syntactic oracle-freeness witness.
  oracleFree : isOracleFree prog = true
  -- Exact rational computation receipt.
  computes : ∀ w : Word, runRat emptyOracle (bound.eval w.length) prog w = some (val w)

/-- `Δ_2^P = P^{SAT}`-computable martingale. -/
structure Delta2PMartingale extends Martingale where
  -- Concrete clocked `SAT`-oracle program computing `val w`.
  prog : LutzProg
  -- Polynomial budget bound on prefix length `|w|`.
  bound : PolyBound
  -- Exact rational computation receipt with `satOracle`.
  computes : ∀ w : Word, runRat satOracle (bound.eval w.length) prog w = some (val w)

/-- Quasi-polynomial-time (`p_2 = DTIME(2^{(log n)^{O(1)}})`) computable martingale. -/
structure P2TimeMartingale extends Martingale where
  -- Concrete clocked program computing `val w`.
  prog : LutzProg
  -- Exponential-in-log-length budget bound.
  bound : ExpBound
  -- Syntactic oracle-freeness witness.
  oracleFree : isOracleFree prog = true
  -- Exact rational computation receipt.
  computes : ∀ w : Word,
    runRat emptyOracle (bound.eval (Nat.log2 (w.length + 1))) prog w = some (val w)

/-- Exponential-time (`E = DTIME(2^{O(n)})` on prefix length) computable martingale. -/
structure ETimeMartingale extends Martingale where
  -- Concrete clocked program computing `val w`.
  prog : LutzProg
  -- Linear exponent multiplier `c`.
  c : ℕ
  -- Syntactic oracle-freeness witness.
  oracleFree : isOracleFree prog = true
  -- Exact rational computation receipt.
  computes : ∀ w : Word,
    runRat emptyOracle (2 ^ (c * (w.length + 1))) prog w = some (val w)

/-- Class `X` has `p`-measure zero (`μ_p(X) = 0`). -/
def HasPMeasureZero (X : Set Lang) : Prop :=
  ∃ d : PTimeMartingale, ∀ A ∈ X, d.toMartingale.Succeeds A

/-- Class `X` has `Δ_2^P`-measure zero (`μ_{Δ_2^P}(X) = 0`). -/
def HasDelta2PMeasureZero (X : Set Lang) : Prop :=
  ∃ d : Delta2PMartingale, ∀ A ∈ X, d.toMartingale.Succeeds A

/-- Class `X` has `p_2`-measure zero (`μ_{p_2}(X) = 0`). -/
def HasP2MeasureZero (X : Set Lang) : Prop :=
  ∃ d : P2TimeMartingale, ∀ A ∈ X, d.toMartingale.Succeeds A

/-- Class `X` has `E`-measure zero (`μ_E(X) = 0`). -/
def HasEMeasureZero (X : Set Lang) : Prop :=
  ∃ d : ETimeMartingale, ∀ A ∈ X, d.toMartingale.Succeeds A

/-- A language `A` is `p`-random iff no `PTimeMartingale` succeeds on `A`. -/
def IsPRandom (A : Lang) : Prop :=
  ∀ d : PTimeMartingale, ¬ d.toMartingale.Succeeds A

/-- A language `A` is `Δ_2^P`-random iff no `Delta2PMartingale` succeeds on `A`. -/
def IsDelta2PRandom (A : Lang) : Prop :=
  ∀ d : Delta2PMartingale, ¬ d.toMartingale.Succeeds A

/-- Subset monotonicity of `HasPMeasureZero`. -/
theorem hasPMeasureZero_mono {X Y : Set Lang} (hXY : X ⊆ Y) (hY : HasPMeasureZero Y) :
    HasPMeasureZero X :=
  let ⟨d, hd⟩ := hY; ⟨d, fun A hA => hd A (hXY hA)⟩

/-- Subset monotonicity of `HasDelta2PMeasureZero`. -/
theorem hasDelta2PMeasureZero_mono {X Y : Set Lang} (hXY : X ⊆ Y)
    (hY : HasDelta2PMeasureZero Y) : HasDelta2PMeasureZero X :=
  let ⟨d, hd⟩ := hY; ⟨d, fun A hA => hd A (hXY hA)⟩

/-- Subset monotonicity of `HasP2MeasureZero`. -/
theorem hasP2MeasureZero_mono {X Y : Set Lang} (hXY : X ⊆ Y) (hY : HasP2MeasureZero Y) :
    HasP2MeasureZero X :=
  let ⟨d, hd⟩ := hY; ⟨d, fun A hA => hd A (hXY hA)⟩

/-- Subset monotonicity of `HasEMeasureZero`. -/
theorem hasEMeasureZero_mono {X Y : Set Lang} (hXY : X ⊆ Y) (hY : HasEMeasureZero Y) :
    HasEMeasureZero X :=
  let ⟨d, hd⟩ := hY; ⟨d, fun A hA => hd A (hXY hA)⟩

/-- Every `PTimeMartingale` embeds into `Delta2PMartingale`. -/
def PTimeMartingale.toDelta2P (d : PTimeMartingale) : Delta2PMartingale where
  toMartingale := d.toMartingale
  prog := d.prog
  bound := d.bound
  computes w := by
    have h := d.computes w
    unfold runRat runVal at h ⊢
    rwa [evalProg_oracleFree (totalOracle satOracle) (totalOracle emptyOracle) _ d.oracleFree]

/-- `μ_p(X) = 0 → μ_{Δ_2^P}(X) = 0`. -/
theorem hasPMeasureZero_imp_hasDelta2PMeasureZero {X : Set Lang} (h : HasPMeasureZero X) :
    HasDelta2PMeasureZero X :=
  let ⟨d, hd⟩ := h; ⟨d.toDelta2P, hd⟩

/-- Every `Δ_2^P`-random language is `p`-random. -/
theorem isDelta2PRandom_imp_isPRandom {A : Lang} (h : IsDelta2PRandom A) : IsPRandom A :=
  fun d => h d.toDelta2P

private theorem poly_le_p2_bound (p : PolyBound) (n : ℕ) :
    p.eval n ≤ (ExpBound.mk (p.c + p.k + 2) 1).eval (Nat.log2 (n + 1)) := by
  have hn : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
  have hc : p.c ≤ 2 ^ p.c := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : (n + 1) ^ p.k ≤ 2 ^ ((Nat.log2 (n + 1) + 1) * p.k) :=
    (Nat.pow_le_pow_left (Nat.le_of_lt hn) p.k).trans
      (le_of_eq (Nat.pow_mul 2 _ _).symm)
  calc
    p.eval n = p.c * (n + 1) ^ p.k := rfl
    _ ≤ 2 ^ p.c * 2 ^ ((Nat.log2 (n + 1) + 1) * p.k) := Nat.mul_le_mul hc hpow
    _ = 2 ^ (p.c + (Nat.log2 (n + 1) + 1) * p.k) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((p.c + p.k + 2) * (Nat.log2 (n + 1) + 1) ^ 1) := by
      rw [Nat.pow_one]
      exact Nat.pow_le_pow_right (Nat.succ_pos 1)
        (Nat.le_trans (exp_dom_le p.c p.k (Nat.log2 (n + 1) + 1) (Nat.succ_pos _))
          (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    _ = (ExpBound.mk (p.c + p.k + 2) 1).eval (Nat.log2 (n + 1)) := rfl

/-- `μ_p(X) = 0 → μ_{p_2}(X) = 0`. -/
theorem hasPMeasureZero_imp_hasP2MeasureZero {X : Set Lang} (h : HasPMeasureZero X) :
    HasP2MeasureZero X := by
  rcases h with ⟨d, hd⟩
  refine ⟨⟨d.toMartingale, d.prog, ⟨d.bound.c + d.bound.k + 2, 1⟩, d.oracleFree, fun w =>
    runRat_mono (poly_le_p2_bound d.bound w.length) (d.computes w)⟩, hd⟩

/-- `μ_p(X) = 0 → μ_E(X) = 0`. -/
theorem hasPMeasureZero_imp_hasEMeasureZero {X : Set Lang} (h : HasPMeasureZero X) :
    HasEMeasureZero X := by
  rcases h with ⟨d, hd⟩
  refine ⟨⟨d.toMartingale, d.prog, d.bound.c + d.bound.k + 1, d.oracleFree, fun w => ?_⟩, hd⟩
  have hle : d.bound.eval w.length ≤ 2 ^ ((d.bound.c + d.bound.k + 1) * (w.length + 1)) := by
    have := d.bound.eval_le_toExpBound w.length
    rwa [PolyBound.toExpBound, ExpBound.eval, Nat.pow_one] at this
  exact runRat_mono hle (d.computes w)

private theorem runRat_add_prog {A : Oracle} {P₁ P₂ : LutzProg} {g₁ g₂ : ℕ} {w : Word} {q₁ q₂ : ℚ}
    (h1 : runRat A g₁ P₁ w = some q₁) (h2 : runRat A g₂ P₂ w = some q₂) :
    runRat A (6 * (g₁ + g₂ + w.length) + 20) (.comp (.mkPair P₁ P₂) (.prim .ratAdd)) w =
      some (q₁ + q₂) := by
  obtain ⟨_, he1⟩ := runRat_eq_some h1
  obtain ⟨_, he2⟩ := runRat_eq_some h2
  have hs1 : valSize (.rat q₁) ≤ w.length + 1 + g₁ :=
    Nat.le_trans (evalProg_done_size_le he1) (Nat.add_le_add_left (Nat.sub_le _ _) _)
  have hs2 : valSize (.rat q₂) ≤ w.length + 1 + g₂ :=
    Nat.le_trans (evalProg_done_size_le he2) (Nat.add_le_add_left (Nat.sub_le _ _) _)
  obtain ⟨_, hm⟩ := evalProg_mkPair_spec he1 he2
  have hp : evalProg (totalOracle A) (valSize (.rat (q₁ + q₂)) + 1) (.prim .ratAdd)
      (.pair (.rat q₁) (.rat q₂)) = some (.done (.rat (q₁ + q₂)), 0) :=
    evalProg_prim_spec (totalOracle A) .ratAdd (.pair (.rat q₁) (.rat q₂))
  obtain ⟨_, hf⟩ := evalProg_comp_spec hm hp
  unfold runRat runVal
  rw [evalProg_mono (rat_add_bud_le hs1 hs2 (valSize_rat_add q₁ q₂)) hf]

private theorem poly_union_budget_le (p₁ p₂ : PolyBound) (n : ℕ) :
    6 * (p₁.eval n + p₂.eval n + n) + 20 ≤
      (((PolyBound.const 6).mul ((p₁.add p₂).add (PolyBound.linear 1))).add
        (PolyBound.const 20)).eval n := by
  have h1 := p₁.le_add p₂ n
  have h2 := (p₁.add p₂).le_add (PolyBound.linear 1) n
  have h3 := ((PolyBound.const 6).mul ((p₁.add p₂).add (PolyBound.linear 1))).le_add
    (PolyBound.const 20) n
  have hmul := (PolyBound.const 6).eval_mul ((p₁.add p₂).add (PolyBound.linear 1)) n
  have h6 : (PolyBound.const 6).eval n = 6 := Nat.mul_one 6
  have h20 : (PolyBound.const 20).eval n = 20 := Nat.mul_one 20
  have hlin : (PolyBound.linear 1).eval n = n + 1 := by
    rw [PolyBound.linear, PolyBound.eval, Nat.pow_one, Nat.one_mul]
  rw [h6] at hmul; rw [h20, ← hmul] at h3; rw [hlin] at h2
  have hsum : p₁.eval n + p₂.eval n + n ≤ ((p₁.add p₂).add (PolyBound.linear 1)).eval n :=
    Nat.le_trans (Nat.add_le_add h1 (Nat.le_succ n)) h2
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hsum) 20) h3

private theorem martingale_add_succeeds_union {d₁ d₂ : Martingale} {X Y : Set Lang}
    (hd₁ : ∀ A ∈ X, d₁.Succeeds A) (hd₂ : ∀ A ∈ Y, d₂.Succeeds A) :
    ∀ A ∈ X ∪ Y, (d₁.add d₂).Succeeds A := by
  intro A hA B0
  rcases hA with hAX | hAY
  · obtain ⟨n, hn⟩ := hd₁ A hAX B0
    exact ⟨n, le_add_of_le_of_nonneg hn (d₂.nonneg _)⟩
  · obtain ⟨n, hn⟩ := hd₂ A hAY B0
    exact ⟨n, le_add_of_nonneg_of_le (d₁.nonneg _) hn⟩

/-- Finite-union closure of `HasPMeasureZero`. -/
theorem hasPMeasureZero_union {X Y : Set Lang} (hX : HasPMeasureZero X) (hY : HasPMeasureZero Y) :
    HasPMeasureZero (X ∪ Y) := by
  rcases hX with ⟨d₁, hd₁⟩; rcases hY with ⟨d₂, hd₂⟩
  exact ⟨⟨d₁.toMartingale.add d₂.toMartingale, .comp (.mkPair d₁.prog d₂.prog) (.prim .ratAdd),
    ((PolyBound.const 6).mul ((d₁.bound.add d₂.bound).add (PolyBound.linear 1))).add
      (PolyBound.const 20),
    by simp only [isOracleFree, d₁.oracleFree, d₂.oracleFree, Bool.and_self],
    fun w => runRat_mono (poly_union_budget_le d₁.bound d₂.bound w.length)
      (runRat_add_prog (d₁.computes w) (d₂.computes w))⟩,
    martingale_add_succeeds_union hd₁ hd₂⟩

/-- Finite-union closure of `HasDelta2PMeasureZero`. -/
theorem hasDelta2PMeasureZero_union {X Y : Set Lang} (hX : HasDelta2PMeasureZero X)
    (hY : HasDelta2PMeasureZero Y) : HasDelta2PMeasureZero (X ∪ Y) := by
  rcases hX with ⟨d₁, hd₁⟩; rcases hY with ⟨d₂, hd₂⟩
  exact ⟨⟨d₁.toMartingale.add d₂.toMartingale, .comp (.mkPair d₁.prog d₂.prog) (.prim .ratAdd),
    ((PolyBound.const 6).mul ((d₁.bound.add d₂.bound).add (PolyBound.linear 1))).add
      (PolyBound.const 20),
    fun w => runRat_mono (poly_union_budget_le d₁.bound d₂.bound w.length)
      (runRat_add_prog (d₁.computes w) (d₂.computes w))⟩,
    martingale_add_succeeds_union hd₁ hd₂⟩

private theorem exp_union_bud_le (c₁ c₂ n : ℕ) :
    6 * (2 ^ (c₁ * (n + 1)) + 2 ^ (c₂ * (n + 1)) + n) + 20 ≤ 2 ^ ((max c₁ c₂ + 7) * (n + 1)) := by
  set m := max c₁ c₂; set P := 2 ^ ((m + 1) * (n + 1))
  have hm : ∀ k, k ≤ m + 1 → 2 ^ (k * (n + 1)) ≤ P := fun _ hk =>
    Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.mul_le_mul_right _ hk)
  have h1 := hm c₁ (Nat.le_trans (le_max_left _ _) (Nat.le_succ m))
  have h2 := hm c₂ (Nat.le_trans (le_max_right _ _) (Nat.le_succ m))
  have hw : n ≤ P := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_of_lt Nat.lt_two_pow_self))
    (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
  have h64 : 64 * P ≤ 2 ^ ((m + 7) * (n + 1)) := by
    change 2 ^ 6 * 2 ^ ((m + 1) * (n + 1)) ≤ _; rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (Nat.succ_pos 1)
    rw [show m + 7 = 6 + (m + 1) from by omega, Nat.add_mul 6 (m + 1)]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right 6 (Nat.succ_pos _)) _
  have h38 : 6 * (2 ^ (c₁ * (n + 1)) + 2 ^ (c₂ * (n + 1)) + n) + 20 ≤ 64 * P := by
    have hP : 1 ≤ P := Nat.one_le_two_pow; omega
  exact Nat.le_trans h38 h64

/-- Finite-union closure of `HasEMeasureZero`. -/
theorem hasEMeasureZero_union {X Y : Set Lang} (hX : HasEMeasureZero X) (hY : HasEMeasureZero Y) :
    HasEMeasureZero (X ∪ Y) := by
  rcases hX with ⟨d₁, hd₁⟩; rcases hY with ⟨d₂, hd₂⟩
  exact ⟨⟨d₁.toMartingale.add d₂.toMartingale, .comp (.mkPair d₁.prog d₂.prog) (.prim .ratAdd),
    max d₁.c d₂.c + 7, by simp only [isOracleFree, d₁.oracleFree, d₂.oracleFree, Bool.and_self],
    fun w => runRat_mono (exp_union_bud_le d₁.c d₂.c w.length)
      (runRat_add_prog (d₁.computes w) (d₂.computes w))⟩,
    martingale_add_succeeds_union hd₁ hd₂⟩

/-- Constant martingale `d(w) = 1`, used for empty-set measure zero. -/
def constOnePTimeMartingale : PTimeMartingale where
  val _ := 1
  nonneg _ := zero_le_one
  fair _ := (two_mul (1 : ℚ)).symm
  prog := .constVal (.rat 1)
  bound := PolyBound.const 4
  oracleFree := rfl
  computes w := by
    have h := evalProg_constVal_spec (totalOracle emptyOracle) (.rat 1) (.word w)
    have hle : valSize (.rat 1) + 1 ≤ (PolyBound.const 4).eval w.length := by
      simp only [valSize, PolyBound.const, PolyBound.eval, Nat.pow_zero, Nat.mul_one]
      decide
    unfold runRat runVal; rw [evalProg_mono hle h]

/-- The empty class has `p`-measure zero. -/
theorem hasPMeasureZero_empty : HasPMeasureZero ∅ :=
  ⟨constOnePTimeMartingale, fun _ h => False.elim h⟩

/-- The empty class has `Δ_2^P`-measure zero. -/
theorem hasDelta2PMeasureZero_empty : HasDelta2PMeasureZero ∅ :=
  hasPMeasureZero_imp_hasDelta2PMeasureZero hasPMeasureZero_empty

/-! ## Section 5: Low, Extended Low, and Extended High Hierarchies -/

/-- Arbitrary-oracle lowness for a relativized complexity class `Class`: `A` adds no power to `Class`. -/
def IsLowFor (Class : Oracle → Lang → Prop) (A : Oracle) : Prop :=
  ∀ L : Lang, Class A L ↔ Class emptyOracle L

/-- `Low(NP) = {A | NP^A = NP}`. -/
def LowNP (A : Oracle) : Prop := IsLowFor InNP A

/-- `Low(Δ_2^P) = {A | Δ_2^{P, A} = Δ_2^P}`. -/
def LowDelta2P (A : Oracle) : Prop := IsLowFor InDelta2P A

/-- `Low(Σ_k^P) = {A | Σ_k^{P, A} = Σ_k^P}`. -/
def LowSigmaP (k : ℕ) (A : Oracle) : Prop := IsLowFor (fun O => InSigmaP O k) A

/-- Schöning's Low Hierarchy inside `NP`: `L_k = {A ∈ NP | Σ_k^{P, A} = Σ_k^P}`. -/
def InLowHier (k : ℕ) (A : Oracle) : Prop :=
  InNP emptyOracle A ∧ LowSigmaP k A

/-- Balcázar–Book–Schöning Extended Low Hierarchy: `EL_k = {A | Σ_k^{P, A} ⊆ Σ_{k-1}^{P, A ⊕ SAT}}`
(standardly considered for `k ≥ 2`). -/
def InEL (k : ℕ) (A : Oracle) : Prop :=
  ∀ L : Lang, InSigmaP A k L → InSigmaP (joinOracle A satOracle) (k - 1) L

/-- Delta-level extended lowness `EL_2^Δ = {A | Δ_2^{P, A} ⊆ P^{A ⊕ SAT}}`. -/
def InEL2Delta (A : Oracle) : Prop :=
  ∀ L : Lang, InDelta2P A L → InP (joinOracle A satOracle) L

/-- Balcázar–Book–Schöning Extended High Hierarchy: `EH_k = {A | Σ_k^{P, A ⊕ SAT} ⊆ Σ_k^{P, A}}`. -/
def InEH (k : ℕ) (A : Oracle) : Prop :=
  ∀ L : Lang, InSigmaP (joinOracle A satOracle) k L → InSigmaP A k L

end PNP.Lutz97
