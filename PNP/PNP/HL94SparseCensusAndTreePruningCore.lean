/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homer–Longpré (1994): Clocked Word Programs, Sparse Sets, `CNF-SAT`, and Lexicographic Left-Sets

This module establishes the computational model, sparsity definitions, polynomial-time reductions,
and `CNF-SAT` / lexicographic left-set foundation for Steven Homer and Luc Longpré, *"On
reductions of `NP` sets to sparse sets"*, *Journal of Computer and System Sciences*
**48**(2):324–336 (1994), `doi:10.1016/s0022-0000(05)80006-6` (conference version: *6th IEEE
Structure in Complexity Theory Conference*, pp. 79–88, 1991, `doi:10.1109/sct.1991.160246`).

## Main Components

1. **Binary words, pairing, lexicographic ordering, and word lists (Section 1).**
   Binary strings `Word := List Bool`, decision languages `Lang := Word → Bool`, self-delimiting
   pairing `pairWord`/`fstWord`/`sndWord`, unary lengths `unary`, MSB-first natural value
   `toNatMSB`, fixed-length lexicographic orders `lexLt`/`lexLe`/`lexCmp`, and self-delimiting
   word lists `encodeWordList`/`decodeWordList` with linear size bounds.
2. **Polynomial bounds and clocked word-program algebra (Section 2).** Explicit polynomial upper
   bounds `PolyBound` closed under `add`, `mul`, and `comp`, together with a concrete Cobham-style
   syntactic word-and-list program algebra `WordProg`, explicit step-cost function `WordProg.cost`,
   and the universal polynomial clock theorem `WordProg.exists_clock`.
3. **Complexity classes, sparse/tally sets, and polynomial-time reductions (Section 3).**
   Concrete acyclic Boolean circuits `BoolCircuit`, syntactic complexity classes `InP`, `InNP`,
   and `InPLogAdvice`, density predicates `IsSparse`, `IsCoSparse`, and `IsTally` (with
   `isTally_implies_isSparse`), plus reductions `ReducesM`, `ReducesBTT`, `ReducesConj`,
   `ReducesDisj`, `ReducesBoundedDisj`, `ReducesBoundedT`, `ReducesTT`, `ReducesLogT`,
   `ReducesLogTOblivious`, and `ReducesLogTSearch`.
4. **Concrete `CNF-SAT`, Tseitin completeness, and lexicographic left-sets (Section 4).**
   Defines `Lit`, `Clause`, `CNF`, computable satisfiability `CNF.satBool`, unary-indexed encodings
   `encodeCNF`/`decodeCNF`, `cnfSatLang`, explicit `WordProg` evaluator `cnfEvalProg`, Tseitin
   circuit-to-`CNF` compilation proving `inNP_reducesM_cnfSatLang`, and direct polynomial-time
   `CNF` reductions for the monotone lexicographic left-sets `leftSatLang false` (`Left(φ, w)`)
   and `leftSatLang true` (`StrictLeft(φ, w)`).

## Scope Notes

- `WordProg` is a concrete syntactic polynomial-time word-and-list function algebra whose step
  cost charges explicit polynomial costs for every word, list, membership, deduplication,
  `2^{O(log n)}` scaling, and length-clamped iteration primitive. Equivalence with multitape
  Turing machines is not mechanized; complexity classes and reductions are stated natively for
  this clocked system.
- `InNP` is defined via uniform `WordProg`-generated `BoolCircuit` satisfiability, connected to
  `cnfSatLang` via the concrete Tseitin compiler `tseitinProg`.
-/

set_option autoImplicit false

namespace PNP.HL94

/-! ## Section 1: Binary Words, Pairing, Lexicographic Order, and Self-Delimiting Word Lists -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- Reads the Boolean value of a word from its leading bit (`false` on the empty word). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of a singleton word. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- `wordToBool w` coincides with `w.getD 0 false`. -/
@[simp] theorem wordToBool_eq_getD_zero (w : Word) : wordToBool w = w.getD 0 false := by
  cases w with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- The unary word `1^n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- `unary (n + 1)` is `true` consed onto `unary n`. -/
theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

/-- The number of leading `true` bits of a word. -/
def leadOnes (z : Word) : Nat := (z.takeWhile (fun b => b)).length

/-- Leading ones of `unary n ++ false :: rest` equals `n`. -/
@[simp] theorem leadOnes_unary_false (n : Nat) (rest : Word) :
    leadOnes (unary n ++ false :: rest) = n := by
  induction n with
  | zero => simp [leadOnes, unary]
  | succ k ih =>
    rw [unary_succ, List.cons_append]
    simp only [leadOnes, List.takeWhile_cons, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ ih

/-- Self-delimiting pairing: `pairWord a b = 1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- First projection of `pairWord` (total on all words). -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection of `pairWord` (total on all words). -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- The length of `pairWord a b` is `2 * |a| + 1 + |b|`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, unary_length, List.length_cons]
  omega

/-- `fstWord` recovers the first component of `pairWord a b`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_unary_false]
  have h1 : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false]) ++ (a ++ b) := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp), List.take_left]

/-- `sndWord` recovers the second component of `pairWord a b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_unary_false]
  have h1 : unary a.length ++ false :: (a ++ b) = ((unary a.length ++ [false]) ++ a) ++ b := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp; omega)]

/-- `fstWord z` never exceeds `z` in length. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  unfold fstWord
  simp [List.length_take]

/-- `sndWord z` never exceeds `z` in length. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  unfold sndWord
  simp

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {a₁ b₁ a₂ b₂ : Word} (h : pairWord a₁ b₁ = pairWord a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  exact ⟨by simpa using congrArg fstWord h, by simpa using congrArg sndWord h⟩

/-- MSB-first natural value of a binary word (`[] ↦ 0`). -/
def toNatMSB : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + toNatMSB bs

/-- `toNatMSB w` is strictly less than `2 ^ w.length`. -/
theorem toNatMSB_lt_pow (w : Word) : toNatMSB w < 2 ^ w.length := by
  induction w with
  | nil => simp [toNatMSB]
  | cons b bs ih =>
    simp only [toNatMSB, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- `toNatMSB` decomposes cleanly across word concatenation. -/
theorem toNatMSB_append (p q : Word) :
    toNatMSB (p ++ q) = toNatMSB p * 2 ^ q.length + toNatMSB q := by
  induction p with
  | nil => simp [toNatMSB]
  | cons b bs ih =>
    simp only [List.cons_append, toNatMSB, List.length_append, ih, pow_add]
    cases b
    · simp
    · simp; ring

/-- `toNatMSB` of an all-`false` word is `0`. -/
@[simp] theorem toNatMSB_replicate_false (m : Nat) :
    toNatMSB (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, toNatMSB, ih]

/-- `toNatMSB` of an all-`true` word is `2 ^ m - 1`. -/
theorem toNatMSB_replicate_true (m : Nat) :
    toNatMSB (List.replicate m true) + 1 = 2 ^ m := by
  induction m with
  | zero => simp [toNatMSB]
  | succ k ih =>
    simp only [List.replicate_succ, toNatMSB, ↓reduceIte, Nat.one_mul, List.length_replicate,
      pow_succ]
    omega

/-- `toNatMSB` is injective on words of the same length. -/
theorem toNatMSB_inj_of_length_eq {u v : Word} (hlen : u.length = v.length)
    (heq : toNatMSB u = toNatMSB v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [toNatMSB, hlen] at heq
      have ha := toNatMSB_lt_pow as
      have hb := toNatMSB_lt_pow bs
      rw [hlen] at ha
      cases a <;> cases b
      · congr 1; exact ih hlen (by simpa using heq)
      · exfalso; simp at heq; omega
      · exfalso; simp at heq; omega
      · congr 1; exact ih hlen (by simpa using heq)

/-- Strict lexicographic comparison on binary words (`false < true`). -/
def lexLt : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => if a = b then lexLt as bs else (!a && b)

/-- Non-strict lexicographic comparison on equal-length binary words. -/
def lexLe (u v : Word) : Bool := lexLt u v || decide (u = v)

/-- Parameterized lexicographic comparator (`strict = true` for `<`, `false` for `≤`). -/
def lexCmp (strict : Bool) (u v : Word) : Bool :=
  if strict then lexLt u v else lexLe u v

/-- On equal-length words, `lexLt u v = true` iff `toNatMSB u < toNatMSB v`. -/
theorem lexLt_iff_toNatMSB_lt {u v : Word} (hlen : u.length = v.length) :
    lexLt u v = true ↔ toNatMSB u < toNatMSB v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [lexLt, toNatMSB]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [lexLt, toNatMSB, hlen]
      have ha := toNatMSB_lt_pow as
      have hb := toNatMSB_lt_pow bs
      rw [hlen] at ha
      cases a <;> cases b
      · simp [ih hlen]
      · simp; omega
      · simp; omega
      · simp [ih hlen]

/-- On equal-length words, `lexLe u v = true` iff `toNatMSB u ≤ toNatMSB v`. -/
theorem lexLe_iff_toNatMSB_le {u v : Word} (hlen : u.length = v.length) :
    lexLe u v = true ↔ toNatMSB u ≤ toNatMSB v := by
  unfold lexLe
  simp only [Bool.or_eq_true, decide_eq_true_eq, lexLt_iff_toNatMSB_lt hlen]
  constructor
  · rintro (hlt | rfl)
    · exact Nat.le_of_lt hlt
    · exact Nat.le_refl _
  · intro hle
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (toNatMSB_inj_of_length_eq hlen heq)

/-- Prefix left-endpoint padding `p ++ 0^{n - |p|}`. -/
def prefixLo (n : Nat) (p : Word) : Word := p ++ List.replicate (n - p.length) false

/-- Prefix right-endpoint padding `p ++ 1^{n - |p|}`. -/
def prefixHi (n : Nat) (p : Word) : Word := p ++ List.replicate (n - p.length) true

/-- `prefixLo n p` has length `n` whenever `p.length ≤ n`. -/
theorem prefixLo_length {n : Nat} {p : Word} (h : p.length ≤ n) :
    (prefixLo n p).length = n := by
  simp [prefixLo]; omega

/-- `prefixHi n p` has length `n` whenever `p.length ≤ n`. -/
theorem prefixHi_length {n : Nat} {p : Word} (h : p.length ≤ n) :
    (prefixHi n p).length = n := by
  simp [prefixHi]; omega

/-- Exact MSB value of `prefixLo n p`. -/
theorem toNatMSB_prefixLo (n : Nat) (p : Word) :
    toNatMSB (prefixLo n p) = toNatMSB p * 2 ^ (n - p.length) := by
  simp [prefixLo, toNatMSB_append]

/-- Exact MSB value of `prefixHi n p`. -/
theorem toNatMSB_prefixHi_add_one (n : Nat) (p : Word) :
    toNatMSB (prefixHi n p) + 1 = (toNatMSB p + 1) * 2 ^ (n - p.length) := by
  rw [prefixHi, toNatMSB_append, List.length_replicate, Nat.add_mul, Nat.one_mul]
  have h1 := toNatMSB_replicate_true (n - p.length)
  omega

/-- For equal-length prefixes `p₁` and `p₂`, `toNatMSB p₁ < toNatMSB p₂` separates the right
endpoint of `p₁` strictly below the left endpoint of `p₂`. -/
theorem prefixHi_lt_prefixLo {n d : Nat} {p₁ p₂ : Word}
    (h1 : p₁.length = d) (h2 : p₂.length = d) (hlt : toNatMSB p₁ < toNatMSB p₂) :
    toNatMSB (prefixHi n p₁) < toNatMSB (prefixLo n p₂) := by
  have hi := toNatMSB_prefixHi_add_one n p₁
  have lo := toNatMSB_prefixLo n p₂
  rw [h1] at hi
  rw [h2] at lo
  have hmul : (toNatMSB p₁ + 1) * 2 ^ (n - d) ≤ toNatMSB p₂ * 2 ^ (n - d) :=
    Nat.mul_le_mul_right _ hlt
  omega

/-- An `n`-bit word `α` has `p` as its `d`-bit prefix iff `toNatMSB α` lies in
`[toNatMSB (prefixLo n p), toNatMSB (prefixHi n p)]`. -/
theorem take_eq_iff_toNatMSB_mem_prefix {n d : Nat} {α p : Word}
    (hα : α.length = n) (hp : p.length = d) (hd : d ≤ n) :
    α.take d = p ↔
      toNatMSB (prefixLo n p) ≤ toNatMSB α ∧ toNatMSB α ≤ toNatMSB (prefixHi n p) := by
  have hsplit : α = α.take d ++ α.drop d := (List.take_append_drop d α).symm
  have htake_len : (α.take d).length = d := by simp [hα, hd]
  have hdrop_len : (α.drop d).length = n - d := by simp [hα]
  have hval : toNatMSB α = toNatMSB (α.take d) * 2 ^ (n - d) + toNatMSB (α.drop d) := by
    conv_lhs => rw [hsplit]
    rw [toNatMSB_append, hdrop_len]
  have hdrop_lt : toNatMSB (α.drop d) < 2 ^ (n - d) := by
    simpa [hdrop_len] using toNatMSB_lt_pow (α.drop d)
  have hlo := toNatMSB_prefixLo n p
  have hhi := toNatMSB_prefixHi_add_one n p
  rw [hp] at hlo hhi
  constructor
  · intro heq
    rw [heq] at hval
    rw [Nat.add_mul, Nat.one_mul] at hhi
    omega
  · rintro ⟨hge, hle⟩
    have hpow : 0 < 2 ^ (n - d) := Nat.two_pow_pos _
    have hnat : toNatMSB (α.take d) = toNatMSB p := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (toNatMSB (α.take d) + 1) * 2 ^ (n - d) ≤ toNatMSB p * 2 ^ (n - d) :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (toNatMSB p + 1) * 2 ^ (n - d) ≤ toNatMSB (α.take d) * 2 ^ (n - d) :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
    exact toNatMSB_inj_of_length_eq (by omega) hnat

/-- Self-delimiting encoding of a list of binary words into a single binary word. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Total structural decoder inverting `encodeWordList` on all valid list encodings. -/
def decodeWordList : Word → List Word
  | true :: rest =>
    let head := fstWord rest
    let tail := sndWord rest
    head :: decodeWordList tail
  | _ => []
termination_by w => w.length
decreasing_by
  have h := sndWord_length_le rest
  simp only [List.length_cons]
  omega

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (xs : List Word) :
    decodeWordList (encodeWordList xs) = xs := by
  induction xs with
  | nil => simp [encodeWordList, decodeWordList]
  | cons w ws ih =>
    unfold encodeWordList
    rw [decodeWordList]
    simp [fstWord_pairWord, sndWord_pairWord, ih]

/-- Exact length of `encodeWordList []`. -/
@[simp] theorem encodeWordList_nil_length : (encodeWordList []).length = 1 := rfl

/-- Exact length recurrence for `encodeWordList (w :: ws)`. -/
@[simp] theorem encodeWordList_cons_length (w : Word) (ws : List Word) :
    (encodeWordList (w :: ws)).length = 2 * w.length + 2 + (encodeWordList ws).length := by
  simp only [encodeWordList, List.length_cons, pairWord_length]
  omega

/-- Exact length of `encodeWordList (xs ++ ys)` up to the single terminator bit. -/
theorem encodeWordList_append_length (xs ys : List Word) :
    (encodeWordList (xs ++ ys)).length + 1 =
      (encodeWordList xs).length + (encodeWordList ys).length := by
  induction xs with
  | nil => simp; omega
  | cons w ws ih =>
    simp only [List.cons_append, encodeWordList_cons_length]
    omega

/-- Uniform upper bound on `(encodeWordList xs).length` when every element has length `≤ M`. -/
theorem encodeWordList_length_le_of_forall {xs : List Word} {M : Nat}
    (hM : ∀ w ∈ xs, w.length ≤ M) :
    (encodeWordList xs).length ≤ xs.length * (2 * M + 2) + 1 := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length ≤ M := hM w (List.mem_cons_self ..)
    have hws := ih (fun u hu => hM u (List.mem_cons_of_mem w hu))
    simp only [encodeWordList_cons_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Re-encoding `decodeWordList w` has length at most `2 * w.length + 1`. -/
theorem encodeWordList_decodeWordList_length_le (w : Word) :
    (encodeWordList (decodeWordList w)).length ≤ 2 * w.length + 1 := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => simp [decodeWordList]
    | cons b rest =>
      cases b with
      | false => simp [decodeWordList]
      | true =>
        rw [decodeWordList]
        simp only [encodeWordList_cons_length]
        have hlen_cons : rest.length + 1 = n := by simpa using hlen
        set k := leadOnes rest
        have htail_lt : (sndWord rest).length < n := by
          have hs := sndWord_length_le rest
          omega
        have hih := ih (sndWord rest).length htail_lt (sndWord rest) rfl
        have hhead_le_k : (fstWord rest).length ≤ k := by
          unfold fstWord
          exact List.length_take_le _ _
        have htail_eq : (sndWord rest).length = rest.length - (2 * k + 1) := by
          simp [sndWord, k]
        by_cases hcase : 2 * k + 1 ≤ rest.length
        · omega
        · have htail_nil : sndWord rest = [] := by
            apply List.eq_nil_of_length_eq_zero
            omega
          rw [htail_nil]
          simp only [decodeWordList, encodeWordList_nil_length]
          have hhead_le_rest := fstWord_length_le rest
          omega

/-- The number of elements decoded from `w` is at most `w.length`. -/
theorem decodeWordList_length_le (w : Word) : (decodeWordList w).length ≤ w.length := by
  have h1 : 2 * (decodeWordList w).length + 1 ≤ (encodeWordList (decodeWordList w)).length := by
    suffices ∀ xs : List Word, 2 * xs.length + 1 ≤ (encodeWordList xs).length from this _
    intro xs
    induction xs with
    | nil => simp
    | cons u us ih =>
      simp only [encodeWordList_cons_length, List.length_cons]
      omega
  have h2 := encodeWordList_decodeWordList_length_le w
  omega

/-- Every word decoded from `w` has length at most `w.length`. -/
theorem mem_decodeWordList_length_le {w x : Word} (hx : x ∈ decodeWordList w) :
    x.length ≤ w.length := by
  have h1 : ∀ (xs : List Word), x ∈ xs → 2 * x.length + 2 ≤ (encodeWordList xs).length := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons u us ih =>
      intro h
      simp only [encodeWordList_cons_length]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := ih hmem; omega
  have h2 := h1 (decodeWordList w) hx
  have h3 := encodeWordList_decodeWordList_length_le w
  omega

/-- Any sublist of `xs` has `encodeWordList` length at most `(encodeWordList xs).length`. -/
theorem encodeWordList_sublist_length_le {xs ys : List Word} (h : xs.Sublist ys) :
    (encodeWordList xs).length ≤ (encodeWordList ys).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [encodeWordList_cons_length]; omega
  | cons_cons a _ ih => simp only [encodeWordList_cons_length]; omega

/-- Taking a prefix of a word list never increases `encodeWordList` length. -/
theorem encodeWordList_take_length_le (xs : List Word) (k : Nat) :
    (encodeWordList (xs.take k)).length ≤ (encodeWordList xs).length :=
  encodeWordList_sublist_length_le (List.take_sublist k xs)

/-- Dropping a prefix of a word list never increases `encodeWordList` length. -/
theorem encodeWordList_drop_length_le (xs : List Word) (k : Nat) :
    (encodeWordList (xs.drop k)).length ≤ (encodeWordList xs).length :=
  encodeWordList_sublist_length_le (List.drop_sublist k xs)

/-- Filtering a word list never increases `encodeWordList` length. -/
theorem encodeWordList_filter_length_le (p : Word → Bool) (xs : List Word) :
    (encodeWordList (xs.filter p)).length ≤ (encodeWordList xs).length :=
  encodeWordList_sublist_length_le (List.filter_sublist)

/-- Deduplicating a word list never increases `encodeWordList` length. -/
theorem encodeWordList_dedup_length_le (xs : List Word) :
    (encodeWordList xs.dedup).length ≤ (encodeWordList xs).length :=
  encodeWordList_sublist_length_le (List.dedup_sublist xs)

/-- Erasing an index from a word list never increases `encodeWordList` length. -/
theorem encodeWordList_eraseIdx_length_le (xs : List Word) (k : Nat) :
    (encodeWordList (xs.eraseIdx k)).length ≤ (encodeWordList xs).length :=
  encodeWordList_sublist_length_le (List.eraseIdx_sublist xs k)

/-! ## Section 2: Polynomial Bounds and Concrete Clocked `WordProg` Algebra -/

/-- Explicit polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval` in the input length. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of a constant bound. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- Evaluation of the linear bound. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.lin]

/-- The sum bound dominates the sum of evaluations. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- The product bound equals the product of evaluations. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.eval PolyBound.mul
  rw [pow_add]
  ring

/-- The composition bound dominates the composed evaluation. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have h1 : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have h2 : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left h1 p.deg
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := Nat.mul_le_mul_left _ h2
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
      rw [mul_pow, ← pow_mul, mul_assoc]

/-- Concrete Cobham-style syntactic polynomial-time word-and-list program algebra. -/
inductive WordProg : Type where
  -- Identity word map `w ↦ w`.
  | id : WordProg
  -- Constant word map `_ ↦ c`.
  | const : Word → WordProg
  -- Sequential composition `w ↦ p (q w)`.
  | comp : WordProg → WordProg → WordProg
  -- Self-delimiting pairing `w ↦ pairWord (p w) (q w)`.
  | pair : WordProg → WordProg → WordProg
  -- First projection `w ↦ fstWord w`.
  | fst : WordProg
  -- Second projection `w ↦ sndWord w`.
  | snd : WordProg
  -- Conditional branch on `wordToBool (c w)`.
  | ite : WordProg → WordProg → WordProg → WordProg
  -- Word concatenation `w ↦ p w ++ q w`.
  | app : WordProg → WordProg → WordProg
  -- Word equality test `w ↦ [decide (p w = q w)]`.
  | eqW : WordProg → WordProg → WordProg
  -- Strict length comparison `w ↦ [decide ((p w).length < (q w).length)]`.
  | lenLt : WordProg → WordProg → WordProg
  -- Unary length `w ↦ unary (p w).length`.
  | unaryLen : WordProg → WordProg
  -- Zero-filled word `w ↦ List.replicate (p w).length false`.
  | zeroLen : WordProg → WordProg
  -- Truncated unary subtraction `w ↦ unary ((p w).length - (q w).length)`.
  | subLen : WordProg → WordProg → WordProg
  -- Unary product length `w ↦ unary ((p w).length * (q w).length)`.
  | mulLen : WordProg → WordProg → WordProg
  -- Unary logarithmic length `w ↦ unary (Nat.log 2 (p w).length + 1)`.
  | log2Len : WordProg → WordProg
  -- Polynomial-size power of two `w ↦ unary (2 ^ (d * (Nat.log 2 (p w).length + 1) + c0))`.
  | pow2Log : Nat → Nat → WordProg → WordProg
  -- Bit test on unary lengths `w ↦ [Nat.testBit (p w).length (q w).length]`.
  | testBitU : WordProg → WordProg → WordProg
  -- Bit lookup `w ↦ [(p w).getD (q w).length false]`.
  | bitAt : WordProg → WordProg → WordProg
  -- Word prefix `w ↦ (q w).take (p w).length`.
  | takeWord : WordProg → WordProg → WordProg
  -- Word suffix `w ↦ (q w).drop (p w).length`.
  | dropWord : WordProg → WordProg → WordProg
  -- Conses a word onto an encoded word list.
  | consList : WordProg → WordProg → WordProg
  -- Appends two encoded word lists.
  | appendList : WordProg → WordProg → WordProg
  -- Unary length of an encoded word list.
  | lenList : WordProg → WordProg
  -- Takes the first `|p w|` elements of an encoded word list `q w`.
  | takeList : WordProg → WordProg → WordProg
  -- Drops the first `|p w|` elements of an encoded word list `q w`.
  | dropList : WordProg → WordProg → WordProg
  -- Erases the element at index `|p w|` from an encoded word list `q w`.
  | eraseIdxList : WordProg → WordProg → WordProg
  -- Head of an encoded word list (default `[]`).
  | headList : WordProg → WordProg
  -- Element at index `|p w|` of an encoded word list `q w` (default `[]`).
  | nthList : WordProg → WordProg → WordProg
  -- Encoded unary range `[unary 0, ..., unary (|p w| - 1)]`.
  | rangeList : WordProg → WordProg
  -- Membership test `w ↦ [decide (p w ∈ decodeWordList (q w))]`.
  | memList : WordProg → WordProg → WordProg
  -- Deduplicates an encoded word list.
  | dedupList : WordProg → WordProg
  -- Context-passing map over `pairWord ctx listW`: maps `x ↦ body (pairWord ctx x)`.
  | mapList : WordProg → WordProg
  -- Context-passing filter over `pairWord ctx listW` by `wordToBool (pred (pairWord ctx x))`.
  | filterList : WordProg → WordProg
  -- Context-passing flatMap over `pairWord ctx listW`.
  | flatMapList : WordProg → WordProg
  -- Context-passing existential check over `pairWord ctx listW`.
  | anyList : WordProg → WordProg
  -- Length-clamped bounded iteration `iter bound clamp init step`.
  | iter : WordProg → WordProg → WordProg → WordProg → WordProg
  deriving DecidableEq, Repr

/-- Executes `k` length-clamped iterations of `stepFn` with read-only context `orig`. -/
def iterEval (stepFn : Word → Word) (orig : Word) (clampLen : Nat) : Nat → Word → Word
  | 0, acc => acc.take clampLen
  | k + 1, acc =>
    let next := (stepFn (pairWord orig (pairWord (unary k) acc))).take clampLen
    iterEval stepFn orig clampLen k next

/-- The output length of `iterEval` is always bounded by `clampLen`. -/
theorem iterEval_length_le (stepFn : Word → Word) (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (acc : Word), (iterEval stepFn orig clampLen k acc).length ≤ clampLen
  | 0, acc => by simp [iterEval]
  | k + 1, acc => iterEval_length_le stepFn orig clampLen k _

/-- Functional evaluation semantics of `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .id, w => w
  | .const c, _ => c
  | .comp p q, w => p.eval (q.eval w)
  | .pair p q, w => pairWord (p.eval w) (q.eval w)
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .ite c t e, w => if wordToBool (c.eval w) then t.eval w else e.eval w
  | .app p q, w => p.eval w ++ q.eval w
  | .eqW p q, w => [decide (p.eval w = q.eval w)]
  | .lenLt p q, w => [decide ((p.eval w).length < (q.eval w).length)]
  | .unaryLen p, w => unary (p.eval w).length
  | .zeroLen p, w => List.replicate (p.eval w).length false
  | .subLen p q, w => unary ((p.eval w).length - (q.eval w).length)
  | .mulLen p q, w => unary ((p.eval w).length * (q.eval w).length)
  | .log2Len p, w => unary (Nat.log 2 (p.eval w).length + 1)
  | .pow2Log d c0 p, w => unary (2 ^ (d * (Nat.log 2 (p.eval w).length + 1) + c0))
  | .testBitU p q, w => [Nat.testBit (p.eval w).length (q.eval w).length]
  | .bitAt p q, w => [(p.eval w).getD (q.eval w).length false]
  | .takeWord p q, w => (q.eval w).take (p.eval w).length
  | .dropWord p q, w => (q.eval w).drop (p.eval w).length
  | .consList p q, w => encodeWordList (p.eval w :: decodeWordList (q.eval w))
  | .appendList p q, w => encodeWordList (decodeWordList (p.eval w) ++ decodeWordList (q.eval w))
  | .lenList p, w => unary (decodeWordList (p.eval w)).length
  | .takeList p q, w => encodeWordList ((decodeWordList (q.eval w)).take (p.eval w).length)
  | .dropList p q, w => encodeWordList ((decodeWordList (q.eval w)).drop (p.eval w).length)
  | .eraseIdxList p q, w => encodeWordList ((decodeWordList (q.eval w)).eraseIdx (p.eval w).length)
  | .headList p, w => (decodeWordList (p.eval w)).headD []
  | .nthList p q, w => (decodeWordList (q.eval w)).getD (p.eval w).length []
  | .rangeList p, w => encodeWordList ((List.range (p.eval w).length).map unary)
  | .memList p q, w => [decide (p.eval w ∈ decodeWordList (q.eval w))]
  | .dedupList p, w => encodeWordList (decodeWordList (p.eval w)).dedup
  | .mapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.map fun x => body.eval (pairWord ctx x))
  | .filterList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.filter fun x => wordToBool (pred.eval (pairWord ctx x)))
  | .flatMapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.flatMap fun x => decodeWordList (body.eval (pairWord ctx x)))
  | .anyList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      [xs.any fun x => wordToBool (pred.eval (pairWord ctx x))]
  | .iter b c i s, w =>
      iterEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)

/-- Boolean acceptance semantics of a `WordProg`. -/
def WordProg.accepts (p : WordProg) (w : Word) : Bool :=
  wordToBool (p.eval w)

/-- Step-cost loop accumulator for `WordProg.iter`. -/
def iterStepCost (sEval : Word → Word) (sCost : Word → Nat) (orig : Word) (clampLen : Nat) :
    Nat → Word → Nat
  | 0, acc => acc.length + 1
  | k + 1, acc =>
    let inp := pairWord orig (pairWord (unary k) acc)
    let next := (sEval inp).take clampLen
    sCost inp + clampLen + 1 + iterStepCost sEval sCost orig clampLen k next

/-- Explicit polynomial step-cost semantics of `WordProg`. -/
def WordProg.cost : WordProg → Word → Nat
  | .id, w => w.length + 1
  | .const c, _ => c.length + 1
  | .comp p q, w => q.cost w + p.cost (q.eval w) + 1
  | .pair p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + (q.eval w).length + 2
  | .fst, w => w.length + 1
  | .snd, w => w.length + 1
  | .ite c t e, w =>
      c.cost w + (if wordToBool (c.eval w) then t.cost w else e.cost w) + 1
  | .app p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .eqW p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .lenLt p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .unaryLen p, w => p.cost w + (p.eval w).length + 1
  | .zeroLen p, w => p.cost w + (p.eval w).length + 1
  | .subLen p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .mulLen p q, w => p.cost w + q.cost w + (p.eval w).length * (q.eval w).length + 1
  | .log2Len p, w => p.cost w + (p.eval w).length + 2
  | .pow2Log d c0 p, w => p.cost w + 2 ^ (d * (Nat.log 2 (p.eval w).length + 1) + c0) + 1
  | .testBitU p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .bitAt p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .takeWord p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .dropWord p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .consList p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + 2 * (q.eval w).length + 4
  | .appendList p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + 2 * (q.eval w).length + 4
  | .lenList p, w => p.cost w + (p.eval w).length + 1
  | .takeList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .dropList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .eraseIdxList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .headList p, w => p.cost w + (p.eval w).length + 1
  | .nthList p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .rangeList p, w => p.cost w + ((p.eval w).length + 1) * (2 * (p.eval w).length + 2) + 2
  | .memList p q, w =>
      p.cost w + q.cost w + (p.eval w).length * (q.eval w).length + (q.eval w).length + 2
  | .dedupList p, w =>
      p.cost w + (p.eval w).length * (p.eval w).length + 2 * (p.eval w).length + 4
  | .mapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 +
        (xs.map fun x => body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2).sum
  | .filterList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 +
        (xs.map fun x => pred.cost (pairWord ctx x) + 2 * x.length + 2).sum
  | .flatMapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 +
        (xs.map fun x => body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2).sum
  | .anyList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .iter b c i s, w =>
      b.cost w + c.cost w + i.cost w +
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) + 1

/-- Boolean negation combinator on `WordProg`. -/
def WordProg.notB (p : WordProg) : WordProg :=
  WordProg.ite p (.const [false]) (.const [true])

/-- Boolean conjunction combinator on `WordProg`. -/
def WordProg.andB (p q : WordProg) : WordProg :=
  WordProg.ite p q (.const [false])

/-- Boolean disjunction combinator on `WordProg`. -/
def WordProg.orB (p q : WordProg) : WordProg :=
  WordProg.ite p (.const [true]) q

/-- `notB` negates `accepts`. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (w : Word) :
    p.notB.accepts w = !p.accepts w := by
  simp only [WordProg.notB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- `andB` computes the conjunction of `accepts`. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (w : Word) :
    (p.andB q).accepts w = (p.accepts w && q.accepts w) := by
  simp only [WordProg.andB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> simp

/-- `orB` computes the disjunction of `accepts`. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (w : Word) :
    (p.orB q).accepts w = (p.accepts w || q.accepts w) := by
  simp only [WordProg.orB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> simp

/-- Explicit polynomial-time `WordProg` recognizer for membership in a finite list of words. -/
def listMemberProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => (WordProg.eqW .id (.const w)).orB (listMemberProg ws)

/-- `listMemberProg words` accepts `input` iff `input ∈ words`. -/
theorem accepts_listMemberProg :
    ∀ (words : List Word) (input : Word),
      (listMemberProg words).accepts input = decide (input ∈ words)
  | [], input => by simp [listMemberProg, WordProg.accepts, WordProg.eval]
  | w :: ws, input => by
    have ih := accepts_listMemberProg ws input
    simp only [listMemberProg, WordProg.accepts_orB, ih, List.mem_cons]
    have heq : (WordProg.eqW .id (.const w)).accepts input = decide (input = w) := by
      simp [WordProg.accepts, WordProg.eval]
      rfl
    rw [heq]
    by_cases h1 : input = w <;> by_cases h2 : input ∈ ws <;> simp [h1, h2]

/-- Helper bound: `2 ^ (d * (Nat.log 2 m + 1) + c0) ≤ 2 ^ (d + c0) * (m + 1) ^ d`. -/
theorem pow2_log_poly_le (d c0 m : Nat) :
    2 ^ (d * (Nat.log 2 m + 1) + c0) ≤ 2 ^ (d + c0) * (m + 1) ^ d := by
  have h1 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * (m + 1) := by
    cases m with
    | zero => simp
    | succ k =>
      have hlog : 2 ^ Nat.log 2 (k + 1) ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]
      omega
  calc
    2 ^ (d * (Nat.log 2 m + 1) + c0)
        = (2 ^ (Nat.log 2 m + 1)) ^ d * 2 ^ c0 := by rw [pow_add, mul_comm d, pow_mul]
    _ ≤ (2 * (m + 1)) ^ d * 2 ^ c0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 d)
    _ = 2 ^ (d + c0) * (m + 1) ^ d := by rw [mul_pow, pow_add]; ring

private theorem list_sum_map_le {α : Type} (f : α → Nat) (xs : List α) (B : Nat)
    (hB : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

private theorem encodeWordList_flatMap_length_le {α : Type} (g : α → List Word) (xs : List α)
    (B : Nat) (hB : ∀ x ∈ xs, (encodeWordList (g x)).length ≤ B) :
    (encodeWordList (xs.flatMap g)).length ≤ xs.length * B + 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have happ := encodeWordList_append_length (g a) (as.flatMap g)
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

private theorem iterStepCost_le (sEval : Word → Word) (sCost : Word → Nat)
    (orig : Word) (clampLen : Nat) (B : Nat) :
    ∀ (k : Nat) (acc : Word),
      acc.length ≤ clampLen →
      (∀ (j : Nat) (a : Word), j < k → a.length ≤ clampLen →
        sCost (pairWord orig (pairWord (unary j) a)) ≤ B) →
      iterStepCost sEval sCost orig clampLen k acc ≤ k * (B + clampLen + 1) + clampLen + 1
  | 0, acc, hacc, _ => by
    simp only [iterStepCost, Nat.zero_mul, Nat.zero_add]
    omega
  | k + 1, acc, hacc, hB => by
    simp only [iterStepCost]
    have hcur := hB k acc (Nat.lt_succ_self k) hacc
    have hnext_len : ((sEval (pairWord orig (pairWord (unary k) acc))).take clampLen).length ≤
        clampLen := List.length_take_le _ _
    have hih := iterStepCost_le sEval sCost orig clampLen B k _ hnext_len
      (fun j a hj ha => hB j a (Nat.lt_succ_of_lt hj) ha)
    have hmul : (k + 1) * (B + clampLen + 1) = k * (B + clampLen + 1) + (B + clampLen + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem list_getD_length_le (xs : List Word) (i M : Nat)
    (hM : ∀ x ∈ xs, x.length ≤ M) : (xs.getD i []).length ≤ M := by
  induction xs generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simpa using hM a (List.mem_cons_self ..)
    | succ j => exact ih j (fun x hx => hM x (List.mem_cons_of_mem a hx))

/-- Every `WordProg` admits a `PolyBound` simultaneously bounding its step cost and output length
on all input words. -/
theorem WordProg.exists_clock (p : WordProg) :
    ∃ T : PolyBound, ∀ w : Word, p.cost w ≤ T.eval w.length ∧ (p.eval w).length ≤ T.eval w.length := by
  induction p with
  | id =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    simp [WordProg.cost, WordProg.eval]
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp [WordProg.cost, WordProg.eval]
  | comp p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tq.add (Tp.comp Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTq w
    have h2 := hTp (q.eval w)
    have h3 : Tp.eval (q.eval w).length ≤ (Tp.comp Tq).eval w.length :=
      le_trans (Tp.mono h1.2) (Tp.eval_comp_le Tq w.length)
    have hadd1 := Tq.eval_add_le (Tp.comp Tq) w.length
    have hadd2 := (Tq.add (Tp.comp Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at hadd2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | pair p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hsum := Tp.eval_add_le Tq w.length
    have hmul := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have hadd := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at hmul hadd
    simp only [WordProg.cost, WordProg.eval, pairWord_length]
    omega
  | fst =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    have h := fstWord_length_le w
    simp only [WordProg.cost, WordProg.eval, PolyBound.eval_lin]
    omega
  | snd =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    have h := sndWord_length_le w
    simp only [WordProg.cost, WordProg.eval, PolyBound.eval_lin]
    omega
  | ite c t e ihc iht ihe =>
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Tt, hTt⟩ := iht
    obtain ⟨Te, hTe⟩ := ihe
    refine ⟨((Tc.add Tt).add Te).add (PolyBound.const 1), fun w => ?_⟩
    have hc := hTc w
    have ht := hTt w
    have he := hTe w
    have h1 := Tc.eval_add_le Tt w.length
    have h2 := (Tc.add Tt).eval_add_le Te w.length
    have h3 := ((Tc.add Tt).add Te).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h3
    simp only [WordProg.cost, WordProg.eval]
    split <;> omega
  | app p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_append]
    omega
  | eqW p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | lenLt p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | unaryLen p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | zeroLen p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, List.length_replicate]
    omega
  | subLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | mulLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.add Tq).add (Tp.mul Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (Tp.add Tq).eval_add_le (Tp.mul Tq) w.length
    have h3 := ((Tp.add Tq).add (Tp.mul Tq)).eval_add_le (PolyBound.const 1) w.length
    have hmul := Tp.eval_mul Tq w.length
    have hprod : (p.eval w).length * (q.eval w).length ≤ Tp.eval w.length * Tq.eval w.length :=
      Nat.mul_le_mul hp.2 hq.2
    simp only [PolyBound.eval_const] at h3
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | log2Len p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hlog : Nat.log 2 (p.eval w).length ≤ (p.eval w).length := Nat.log_le_self 2 _
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | pow2Log d c0 p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let Ppow : PolyBound := ⟨2 ^ (d + c0), d⟩
    refine ⟨(Tp.add (Ppow.comp Tp)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hpow1 : 2 ^ (d * (Nat.log 2 (p.eval w).length + 1) + c0) ≤
        Ppow.eval (p.eval w).length := by
      simpa [Ppow, PolyBound.eval] using pow2_log_poly_le d c0 (p.eval w).length
    have hpow2 : Ppow.eval (p.eval w).length ≤ (Ppow.comp Tp).eval w.length :=
      le_trans (Ppow.mono hp.2) (Ppow.eval_comp_le Tp w.length)
    have h1 := Tp.eval_add_le (Ppow.comp Tp) w.length
    have h2 := (Tp.add (Ppow.comp Tp)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | testBitU p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | bitAt p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | takeWord p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have htake : ((q.eval w).take (p.eval w).length).length ≤ (q.eval w).length := by
      simp [List.length_take]
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | dropWord p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdrop : ((q.eval w).drop (p.eval w).length).length ≤ (q.eval w).length := by simp
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | consList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 6), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 6) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, encodeWordList_cons_length]
    omega
  | appendList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 6), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdp := encodeWordList_decodeWordList_length_le (p.eval w)
    have hdq := encodeWordList_decodeWordList_length_le (q.eval w)
    have happ := encodeWordList_append_length (decodeWordList (p.eval w)) (decodeWordList (q.eval w))
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 6) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | lenList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hdec := decodeWordList_length_le (p.eval w)
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | takeList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have htake := encodeWordList_take_length_le (decodeWordList (q.eval w)) (p.eval w).length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | dropList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdrop := encodeWordList_drop_length_le (decodeWordList (q.eval w)) (p.eval w).length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | eraseIdxList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have her := encodeWordList_eraseIdx_length_le (decodeWordList (q.eval w)) (p.eval w).length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | headList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hlen : ((decodeWordList (p.eval w)).headD []).length ≤ (p.eval w).length := by
      cases h : decodeWordList (p.eval w) with
      | nil => simp
      | cons a as =>
        simp only [List.headD_cons]
        exact mem_decodeWordList_length_le (by rw [h]; exact List.mem_cons_self ..)
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | nthList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hlen : ((decodeWordList (q.eval w)).getD (p.eval w).length []).length ≤ (q.eval w).length :=
      list_getD_length_le _ _ _ (fun _ hx => mem_decodeWordList_length_le hx)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | rangeList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let Pq : PolyBound := ⟨4, 2⟩
    refine ⟨(Tp.add (Pq.comp Tp)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hlist : (encodeWordList ((List.range (p.eval w).length).map unary)).length ≤
        (p.eval w).length * (2 * (p.eval w).length + 2) + 1 := by
      have hfor : ∀ u ∈ (List.range (p.eval w).length).map unary, u.length ≤ (p.eval w).length := by
        intro u hu
        simp only [List.mem_map, List.mem_range] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        simp only [unary_length]; omega
      have h := encodeWordList_length_le_of_forall hfor
      simpa using h
    have hq1 : ((p.eval w).length + 1) * (2 * (p.eval w).length + 2) ≤
        Pq.eval (p.eval w).length := by
      simp only [Pq, PolyBound.eval]; nlinarith
    have hq2 : Pq.eval (p.eval w).length ≤ (Pq.comp Tp).eval w.length :=
      le_trans (Pq.mono hp.2) (Pq.eval_comp_le Tp w.length)
    have h1 := Tp.eval_add_le (Pq.comp Tp) w.length
    have h2 := (Tp.add (Pq.comp Tp)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2
    simp only [WordProg.cost, WordProg.eval]
    have hle : (p.eval w).length * (2 * (p.eval w).length + 2) ≤
        ((p.eval w).length + 1) * (2 * (p.eval w).length + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  | memList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(((PolyBound.const 2).mul (Tp.add Tq)).add (Tp.mul Tq)).add (PolyBound.const 3), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (Tp.mul Tq) w.length
    have h4 := (((PolyBound.const 2).mul (Tp.add Tq)).add (Tp.mul Tq)).eval_add_le
      (PolyBound.const 3) w.length
    have hmul := Tp.eval_mul Tq w.length
    have hprod : (p.eval w).length * (q.eval w).length ≤ Tp.eval w.length * Tq.eval w.length :=
      Nat.mul_le_mul hp.2 hq.2
    simp only [PolyBound.eval_const] at h2 h4
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | dedupList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨(((PolyBound.const 3).mul Tp).add (Tp.mul Tp)).add (PolyBound.const 6), fun w => ?_⟩
    have hp := hTp w
    have hded := encodeWordList_dedup_length_le (decodeWordList (p.eval w))
    have hdec := encodeWordList_decodeWordList_length_le (p.eval w)
    have h1 := (PolyBound.const 3).eval_mul Tp w.length
    have h2 := ((PolyBound.const 3).mul Tp).eval_add_le (Tp.mul Tp) w.length
    have h3 := (((PolyBound.const 3).mul Tp).add (Tp.mul Tp)).eval_add_le (PolyBound.const 6) w.length
    have hmul := Tp.eval_mul Tp w.length
    have hprod : (p.eval w).length * (p.eval w).length ≤ Tp.eval w.length * Tp.eval w.length :=
      Nat.mul_le_mul hp.2 hp.2
    simp only [PolyBound.eval_const] at h1 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | mapList body ihb =>
    obtain ⟨Tb, hTb⟩ := ihb
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hitem : ∀ x ∈ xs,
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hb := hTb (pairWord ctx x)
      have hpair : (pairWord ctx x).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      have hmono : Tb.eval (pairWord ctx x).length ≤ (Tb.comp L3).eval w.length :=
        le_trans (Tb.mono hpair) (Tb.eval_comp_le L3 w.length)
      have h3 := (PolyBound.const 3).eval_mul (Tb.comp L3) w.length
      have ha := ((PolyBound.const 3).mul (Tb.comp L3)).eval_add_le (PolyBound.const 2) w.length
      simp only [PolyBound.eval_const] at h3 ha
      have hB : ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hlen_out :
        (encodeWordList (xs.map fun x => body.eval (pairWord ctx x))).length ≤
          xs.length * B.eval w.length + 1 := by
      have hfor : ∀ y ∈ xs.map (fun x => body.eval (pairWord ctx x)),
          2 * y.length + 2 ≤ B.eval w.length := by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have := hitem x hx
        omega
      suffices ∀ (ys : List Word), (∀ y ∈ ys, 2 * y.length + 2 ≤ B.eval w.length) →
          (encodeWordList ys).length ≤ ys.length * B.eval w.length + 1 by
        simpa using this _ hfor
      intro ys hys
      induction ys with
      | nil => simp
      | cons a as ihy =>
        simp only [encodeWordList_cons_length, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hys a (List.mem_cons_self ..)
        have h2 := ihy (fun y hy => hys y (List.mem_cons_of_mem a hy))
        omega
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | filterList pred ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := ((Tp.comp L3).add ((PolyBound.const 2).mul PolyBound.lin)).add (PolyBound.const 2)
    refine ⟨(PolyBound.lin.mul B).add (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)),
      fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hitem : ∀ x ∈ xs, pred.cost (pairWord ctx x) + 2 * x.length + 2 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hp := hTp (pairWord ctx x)
      have hpair : (pairWord ctx x).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      have hmono : Tp.eval (pairWord ctx x).length ≤ (Tp.comp L3).eval w.length :=
        le_trans (Tp.mono hpair) (Tp.eval_comp_le L3 w.length)
      have h1 := (Tp.comp L3).eval_add_le ((PolyBound.const 2).mul PolyBound.lin) w.length
      have h2 := ((Tp.comp L3).add ((PolyBound.const 2).mul PolyBound.lin)).eval_add_le
        (PolyBound.const 2) w.length
      have h3 := (PolyBound.const 2).eval_mul PolyBound.lin w.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
      have hB : ((Tp.comp L3).add ((PolyBound.const 2).mul PolyBound.lin)).add (PolyBound.const 2) = B := rfl
      rw [hB] at h2
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hflen := encodeWordList_filter_length_le
      (fun x => wordToBool (pred.eval (pairWord ctx x))) xs
    have hdec : (encodeWordList xs).length ≤ 2 * (sndWord w).length + 1 :=
      encodeWordList_decodeWordList_length_le (sndWord w)
    have hadd1 := (PolyBound.lin.mul B).eval_add_le
      (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 2)) w.length
    have hadd2 := ((PolyBound.const 2).mul PolyBound.lin).eval_add_le (PolyBound.const 2) w.length
    have hmul2 := (PolyBound.const 2).eval_mul PolyBound.lin w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2 hmul2
    exact ⟨by omega, by omega⟩
  | flatMapList body ihb =>
    obtain ⟨Tb, hTb⟩ := ihb
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hitem : ∀ x ∈ xs,
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hb := hTb (pairWord ctx x)
      have hpair : (pairWord ctx x).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      have hmono : Tb.eval (pairWord ctx x).length ≤ (Tb.comp L3).eval w.length :=
        le_trans (Tb.mono hpair) (Tb.eval_comp_le L3 w.length)
      have h3 := (PolyBound.const 3).eval_mul (Tb.comp L3) w.length
      have ha := ((PolyBound.const 3).mul (Tb.comp L3)).eval_add_le (PolyBound.const 2) w.length
      simp only [PolyBound.eval_const] at h3 ha
      have hB : ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hlen_out :
        (encodeWordList (xs.flatMap fun x => decodeWordList (body.eval (pairWord ctx x)))).length ≤
          xs.length * B.eval w.length + 1 := by
      refine encodeWordList_flatMap_length_le _ xs (B.eval w.length) (fun x hx => ?_)
      have hdec := encodeWordList_decodeWordList_length_le (body.eval (pairWord ctx x))
      have hi := hitem x hx
      omega
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | anyList pred ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := (Tp.comp L3).add (PolyBound.const 1)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hitem : ∀ x ∈ xs, pred.cost (pairWord ctx x) + 1 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hp := hTp (pairWord ctx x)
      have hpair : (pairWord ctx x).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      have hmono : Tp.eval (pairWord ctx x).length ≤ (Tp.comp L3).eval w.length :=
        le_trans (Tp.mono hpair) (Tp.eval_comp_le L3 w.length)
      have ha := (Tp.comp L3).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at ha
      have hB : (Tp.comp L3).add (PolyBound.const 1) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | iter b c i s ihb ihc ihi ihs =>
    obtain ⟨Tb, hTb⟩ := ihb
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Ti, hTi⟩ := ihi
    obtain ⟨Ts, hTs⟩ := ihs
    let Lstep : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).add
        ((Tc.add Ti).add (PolyBound.const 4))
    let Bstep : PolyBound := ((Ts.comp Lstep).add Tc).add (PolyBound.const 1)
    let Tloop : PolyBound := (Tb.mul Bstep).add ((Tc.add Ti).add (PolyBound.const 1))
    let Ttotal : PolyBound := (((Tb.add Tc).add Ti).add Tloop).add (PolyBound.const 1)
    refine ⟨Ttotal, fun w => ?_⟩
    have hb := hTb w
    have hc := hTc w
    have hi := hTi w
    have hstep_bound : ∀ (j : Nat) (a : Word), j < (b.eval w).length →
        a.length ≤ max (c.eval w).length (i.eval w).length →
        s.cost (pairWord w (pairWord (unary j) a)) ≤ (Ts.comp Lstep).eval w.length := by
      intro j a hj ha
      have hlen_inp : (pairWord w (pairWord (unary j) a)).length ≤ Lstep.eval w.length := by
        have h1 := ((PolyBound.const 2).mul PolyBound.lin).eval_add_le
          ((PolyBound.const 2).mul Tb) w.length
        have h2 := (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).eval_add_le
          ((Tc.add Ti).add (PolyBound.const 4)) w.length
        have h3 := (Tc.add Ti).eval_add_le (PolyBound.const 4) w.length
        have h3b := Tc.eval_add_le Ti w.length
        have h4 := (PolyBound.const 2).eval_mul PolyBound.lin w.length
        have h5 := (PolyBound.const 2).eval_mul Tb w.length
        simp only [PolyBound.eval_const, PolyBound.eval_lin] at h3 h4 h5
        have hL : (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).add
            ((Tc.add Ti).add (PolyBound.const 4)) = Lstep := rfl
        rw [hL] at h2
        simp only [pairWord_length, unary_length]
        omega
      exact le_trans (hTs _).1 (le_trans (Ts.mono hlen_inp) (Ts.eval_comp_le Lstep w.length))
    have hiter_cost :
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) ≤
          (b.eval w).length * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) +
            (c.eval w).length + (i.eval w).length + 1 := by
      cases hblen : (b.eval w).length with
      | zero =>
        simp only [iterStepCost, Nat.zero_mul, Nat.zero_add]
        omega
      | succ k =>
        simp only [iterStepCost]
        have hcur := hstep_bound k (i.eval w) (by omega) (Nat.le_max_right _ _)
        have hih := iterStepCost_le s.eval s.cost w (c.eval w).length
          ((Ts.comp Lstep).eval w.length) k
          ((s.eval (pairWord w (pairWord (unary k) (i.eval w)))).take (c.eval w).length)
          (List.length_take_le _ _)
          (fun j a hj ha => hstep_bound j a (by omega) (le_trans ha (Nat.le_max_left _ _)))
        have hmul : (k + 1) * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) =
            k * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) +
              ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    have hBstep : (Ts.comp Lstep).eval w.length + (c.eval w).length + 1 ≤ Bstep.eval w.length := by
      have h1 := (Ts.comp Lstep).eval_add_le Tc w.length
      have h2 := ((Ts.comp Lstep).add Tc).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at h2
      have hB : ((Ts.comp Lstep).add Tc).add (PolyBound.const 1) = Bstep := rfl
      rw [hB] at h2
      omega
    have hloop_le :
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) ≤
          Tloop.eval w.length := by
      have hmul : (b.eval w).length * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) ≤
          (Tb.mul Bstep).eval w.length := by
        rw [PolyBound.eval_mul]
        exact Nat.mul_le_mul hb.2 hBstep
      have h1 := (Tb.mul Bstep).eval_add_le ((Tc.add Ti).add (PolyBound.const 1)) w.length
      have h2 := (Tc.add Ti).eval_add_le (PolyBound.const 1) w.length
      have h3 := Tc.eval_add_le Ti w.length
      simp only [PolyBound.eval_const] at h2
      have hTl : (Tb.mul Bstep).add ((Tc.add Ti).add (PolyBound.const 1)) = Tloop := rfl
      rw [hTl] at h1
      omega
    have hlen_out :
        (iterEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)).length ≤
          (c.eval w).length := iterEval_length_le _ _ _ _ _
    have h1 := Tb.eval_add_le Tc w.length
    have h2 := (Tb.add Tc).eval_add_le Ti w.length
    have h3 := ((Tb.add Tc).add Ti).eval_add_le Tloop w.length
    have h4 := (((Tb.add Tc).add Ti).add Tloop).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h4
    have hTt : (((Tb.add Tc).add Ti).add Tloop).add (PolyBound.const 1) = Ttotal := rfl
    rw [hTt] at h4
    simp only [WordProg.cost, WordProg.eval]
    omega

/-! ## Section 3: Complexity Classes, Sparse/Tally Sets, and Reductions -/

/-- A single gate in a concrete acyclic Boolean circuit (`BoolCircuit`). Wire references refer to
indices of earlier gates; out-of-range indices evaluate to `false`. -/
inductive GateOp : Type where
  -- Constant Boolean gate.
  | const : Bool → GateOp
  -- Input variable gate reading assignment bit `idx`.
  | input : Nat → GateOp
  -- Negation of wire `a`.
  | notG : Nat → GateOp
  -- Conjunction of wires `a` and `b`.
  | andG : Nat → Nat → GateOp
  -- Disjunction of wires `a` and `b`.
  | orG : Nat → Nat → GateOp
  deriving DecidableEq, Repr

/-- An acyclic Boolean circuit represented as a topologically ordered list of gates. -/
abbrev BoolCircuit : Type := List GateOp

/-- Evaluates a single `GateOp` given assignment `α` and already-computed wire values `vals`. -/
def GateOp.eval (α : Nat → Bool) (vals : List Bool) : GateOp → Bool
  | .const b => b
  | .input idx => α idx
  | .notG a => !(vals.getD a false)
  | .andG a b => vals.getD a false && vals.getD b false
  | .orG a b => vals.getD a false || vals.getD b false

/-- Computes all wire values of a `BoolCircuit` in topological order under assignment `α`. -/
def BoolCircuit.evalWires (α : Nat → Bool) : BoolCircuit → List Bool
  | [] => []
  | g :: gs =>
    let rec go (acc : List Bool) : List GateOp → List Bool
      | [] => acc
      | h :: hs => go (acc ++ [h.eval α acc]) hs
    go [g.eval α []] gs

/-- Evaluates a `BoolCircuit` under assignment `α` (output is the last gate, or `false` if empty). -/
def BoolCircuit.eval (C : BoolCircuit) (α : Nat → Bool) : Bool :=
  (C.evalWires α).getLastD false

/-- A `BoolCircuit` is satisfiable iff some Boolean assignment makes it evaluate to `true`. -/
def BoolCircuit.sat (C : BoolCircuit) : Prop :=
  ∃ α : Nat → Bool, C.eval α = true

/-- Encodes a `GateOp` as a binary word using unary operand indices. -/
def encodeGate : GateOp → Word
  | .const b => pairWord [false, false, false] [b]
  | .input idx => pairWord [false, false, true] (unary idx)
  | .notG a => pairWord [false, true, false] (unary a)
  | .andG a b => pairWord [false, true, true] (pairWord (unary a) (unary b))
  | .orG a b => pairWord [true, false, false] (pairWord (unary a) (unary b))

/-- Total structural decoder inverting `encodeGate`. -/
def decodeGate (w : Word) : GateOp :=
  let tag := fstWord w
  let body := sndWord w
  if tag = [false, false, false] then .const (wordToBool body)
  else if tag = [false, false, true] then .input body.length
  else if tag = [false, true, false] then .notG body.length
  else if tag = [false, true, true] then .andG (fstWord body).length (sndWord body).length
  else if tag = [true, false, false] then .orG (fstWord body).length (sndWord body).length
  else .const false

/-- `decodeGate` is a left inverse to `encodeGate`. -/
@[simp] theorem decodeGate_encodeGate (g : GateOp) : decodeGate (encodeGate g) = g := by
  cases g with
  | const b => simp [encodeGate, decodeGate]
  | input idx => simp [encodeGate, decodeGate]
  | notG a => simp [encodeGate, decodeGate]
  | andG a b => simp [encodeGate, decodeGate]
  | orG a b => simp [encodeGate, decodeGate]

/-- Encodes a `BoolCircuit` as an encoded word list of encoded gates. -/
def encodeCircuit (C : BoolCircuit) : Word :=
  encodeWordList (C.map encodeGate)

/-- Total structural decoder inverting `encodeCircuit`. -/
def decodeCircuit (w : Word) : BoolCircuit :=
  (decodeWordList w).map decodeGate

/-- `decodeCircuit` is a left inverse to `encodeCircuit`. -/
@[simp] theorem decodeCircuit_encodeCircuit (C : BoolCircuit) :
    decodeCircuit (encodeCircuit C) = C := by
  simp [encodeCircuit, decodeCircuit, List.map_map, Function.comp_def]

/-- Deterministic polynomial time (`P`) via concrete clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (T : PolyBound),
    (∀ w : Word, p.cost w ≤ T.eval w.length) ∧
    (∀ w : Word, p.accepts w = L w)

/-- Nondeterministic polynomial time (`NP`) via polynomial-time `WordProg`-generated Boolean
circuits (uniform circuit satisfiability). -/
def InNP (L : Lang) : Prop :=
  ∃ (gen : WordProg) (T : PolyBound),
    (∀ w : Word, gen.cost w ≤ T.eval w.length) ∧
    (∀ w : Word, L w = true ↔ (decodeCircuit (gen.eval w)).sat)

/-- Polynomial time with logarithmic advice (`P/O(log n)`): for each input length `n`, an advice
word of length at most `c * (Nat.log 2 n + 1)` suffices to decide `L`. -/
def InPLogAdvice (L : Lang) : Prop :=
  ∃ (p : WordProg) (T : PolyBound) (c : Nat) (adv : Nat → Word),
    (∀ z : Word, p.cost z ≤ T.eval z.length) ∧
    (∀ n : Nat, (adv n).length ≤ c * (Nat.log 2 n + 1)) ∧
    (∀ x : Word, p.accepts (pairWord x (adv x.length)) = L x)

/-- Every language in `InP` belongs to `InNP`. -/
theorem inP_implies_inNP {L : Lang} (hL : InP L) : InNP L := by
  obtain ⟨p, _, _, hacc⟩ := hL
  let gen : WordProg :=
    WordProg.ite p (.const (encodeCircuit [.const true])) (.const (encodeCircuit [.const false]))
  obtain ⟨Tg, hTg⟩ := gen.exists_clock
  refine ⟨gen, Tg, fun w => (hTg w).1, fun w => ?_⟩
  simp only [gen, WordProg.eval]
  have hpw : wordToBool (p.eval w) = L w := hacc w
  rw [hpw]
  cases L w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decodeCircuit_encodeCircuit, BoolCircuit.sat,
      BoolCircuit.eval, BoolCircuit.evalWires, BoolCircuit.evalWires.go, GateOp.eval,
      List.getLastD, false_iff, not_exists]
    intro _; simp
  | true =>
    simp only [↓reduceIte, decodeCircuit_encodeCircuit, BoolCircuit.sat,
      BoolCircuit.eval, BoolCircuit.evalWires, BoolCircuit.evalWires.go, GateOp.eval,
      List.getLastD, true_iff]
    exact ⟨fun _ => false, rfl⟩

/-- Finite census set of all words of length `≤ n` accepted by `S`:
every duplicate-free list of length-`≤ n` members of `S` has length at most `p.eval n`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ p : PolyBound, ∀ (n : Nat) (xs : List Word),
    xs.Nodup → (∀ w ∈ xs, w.length ≤ n ∧ S w = true) → xs.length ≤ p.eval n

/-- Co-sparse sets: complements of sparse sets (`IsSparse (fun w => !S w)`). -/
def IsCoSparse (S : Lang) : Prop :=
  IsSparse (fun w => !S w)

/-- Tally sets: languages whose accepted words are all unary (`w = unary w.length`). -/
def IsTally (T : Lang) : Prop :=
  ∀ w : Word, T w = true → w = unary w.length

/-- Every tally set is sparse with linear census bound `n ↦ n + 1`. -/
theorem isTally_implies_isSparse {T : Lang} (hT : IsTally T) : IsSparse T := by
  refine ⟨PolyBound.lin, fun n xs hnd hxs => ?_⟩
  have hsub : xs.toFinset ⊆ (List.range (n + 1)).toFinset.image unary := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨hlen, hTw⟩ := hxs w hw
    rw [Finset.mem_image]
    refine ⟨w.length, ?_, (hT w hTw).symm⟩
    rw [List.mem_toFinset, List.mem_range]
    omega
  have hcard1 : xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have hcard2 : xs.toFinset.card ≤ ((List.range (n + 1)).toFinset.image unary).card :=
    Finset.card_le_card hsub
  have hcard3 : ((List.range (n + 1)).toFinset.image unary).card ≤
      (List.range (n + 1)).toFinset.card := Finset.card_image_le
  have hcard4 : (List.range (n + 1)).toFinset.card ≤ n + 1 := by
    simpa [List.length_range] using List.toFinset_card_le (List.range (n + 1))
  simp only [PolyBound.eval_lin]
  omega

/-- Every finite language (supported on a finite word list) is sparse with constant census bound
`words.length`. -/
theorem isSparse_of_finite_support {S : Lang} (words : List Word)
    (hsupp : ∀ w : Word, S w = true → w ∈ words) : IsSparse S := by
  refine ⟨PolyBound.const words.length, fun _ xs hnd hxs => ?_⟩
  have hsub : xs.toFinset ⊆ words.toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    exact hsupp w (hxs w hw).2
  have h1 : xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : xs.toFinset.card ≤ words.toFinset.card := Finset.card_le_card hsub
  have h3 : words.toFinset.card ≤ words.length := List.toFinset_card_le words
  simp only [PolyBound.eval_const]
  omega

/-- Polynomial-time many-one (Karp) reduction `L₁ ≤_m^p L₂`. -/
def ReducesM (L₁ L₂ : Lang) : Prop :=
  ∃ (f : WordProg) (T : PolyBound),
    (∀ w : Word, f.cost w ≤ T.eval w.length) ∧
    (∀ w : Word, L₁ w = L₂ (f.eval w))

/-- `InP` is closed downward under `ReducesM`. -/
theorem inP_of_reducesM {L₁ L₂ : Lang} (hred : ReducesM L₁ L₂) (hL₂ : InP L₂) : InP L₁ := by
  obtain ⟨f, _, _, hf⟩ := hred
  obtain ⟨p, _, _, hp⟩ := hL₂
  let q : WordProg := WordProg.comp p f
  obtain ⟨Tq, hTq⟩ := q.exists_clock
  refine ⟨q, Tq, fun w => (hTq w).1, fun w => ?_⟩
  simp only [q, WordProg.accepts, WordProg.eval]
  rw [show wordToBool (p.eval (f.eval w)) = L₂ (f.eval w) from hp (f.eval w), ← hf w]

/-- `InNP` is closed downward under `ReducesM`. -/
theorem inNP_of_reducesM {L₁ L₂ : Lang} (hred : ReducesM L₁ L₂) (hL₂ : InNP L₂) : InNP L₁ := by
  obtain ⟨f, _, _, hf⟩ := hred
  obtain ⟨gen, _, _, hgen⟩ := hL₂
  let q : WordProg := WordProg.comp gen f
  obtain ⟨Tq, hTq⟩ := q.exists_clock
  refine ⟨q, Tq, fun w => (hTq w).1, fun w => ?_⟩
  simp only [q, WordProg.eval, hf w]
  exact hgen (f.eval w)

/-- Reflexivity of `ReducesM`. -/
theorem reducesM_refl (L : Lang) : ReducesM L L := by
  obtain ⟨T, hT⟩ := WordProg.id.exists_clock
  exact ⟨.id, T, fun w => (hT w).1, fun _ => rfl⟩

/-- Transitivity of `ReducesM`. -/
theorem reducesM_trans {L₁ L₂ L₃ : Lang} (h12 : ReducesM L₁ L₂) (h23 : ReducesM L₂ L₃) :
    ReducesM L₁ L₃ := by
  obtain ⟨f, _, _, hf⟩ := h12
  obtain ⟨g, _, _, hg⟩ := h23
  let h : WordProg := .comp g f
  obtain ⟨Th, hTh⟩ := h.exists_clock
  refine ⟨h, Th, fun w => (hTh w).1, fun w => ?_⟩
  simp only [h, WordProg.eval, hf w, hg (f.eval w)]

/-- Evaluates a length-`2 ^ k` truth-table word `tt` on an answer list of length `≤ k` by
recursively splitting `tt` into its `false` half (`take (2 ^ k)`) and `true` half (`drop (2 ^ k)`). -/
def evalTT : Nat → Word → List Bool → Bool
  | 0, tt, _ => tt.getD 0 false
  | k + 1, tt, [] => evalTT k (tt.take (2 ^ k)) []
  | k + 1, tt, b :: bs =>
    if b then evalTT k (tt.drop (2 ^ k)) bs
    else evalTT k (tt.take (2 ^ k)) bs

/-- Evaluating `evalTT k tt` on any all-`false` answer list returns `tt.getD 0 false`
(i.e. `wordToBool tt`). -/
theorem evalTT_all_false : ∀ (k : Nat) (tt : Word) (bs : List Bool),
    (∀ b ∈ bs, b = false) → evalTT k tt bs = wordToBool tt
  | 0, tt, _, _ => by simp [evalTT]
  | k + 1, tt, [], _ => by
    simp only [evalTT]
    rw [evalTT_all_false k (tt.take (2 ^ k)) [] (by simp)]
    cases tt with
    | nil => simp
    | cons a as =>
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      cases h2 : 2 ^ k with
      | zero => omega
      | succ m => cases a <;> rfl
  | k + 1, tt, b :: bs, hall => by
    have hb : b = false := hall b (List.mem_cons_self ..)
    subst hb
    simp only [evalTT, Bool.false_eq_true, ↓reduceIte]
    rw [evalTT_all_false k (tt.take (2 ^ k)) bs (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    cases tt with
    | nil => simp
    | cons a as =>
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      cases h2 : 2 ^ k with
      | zero => omega
      | succ m => cases a <;> rfl

/-- Pads or truncates a truth-table word to exact length `2 ^ k`. -/
def padTT (k : Nat) (tt : Word) : Word :=
  tt.take (2 ^ k) ++ List.replicate (2 ^ k - tt.length) false

/-- `padTT k tt` always has exact length `2 ^ k`. -/
@[simp] theorem padTT_length (k : Nat) (tt : Word) : (padTT k tt).length = 2 ^ k := by
  simp only [padTT, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Restricts a length-`2 ^ (k + 1)` truth table `tt` by fixing query coordinate `idx` to `b`,
yielding a length-`2 ^ k` truth table. -/
def restrictAt : Nat → Nat → Bool → Word → Word
  | k, 0, b, tt => if b then tt.drop (2 ^ k) else tt.take (2 ^ k)
  | 0, _ + 1, _, tt => tt.take 1
  | k + 1, idx + 1, b, tt =>
      restrictAt k idx b (tt.take (2 ^ (k + 1))) ++ restrictAt k idx b (tt.drop (2 ^ (k + 1)))

/-- `restrictAt k idx b tt` has exact length `2 ^ k` whenever `tt.length = 2 ^ (k + 1)`. -/
theorem restrictAt_length : ∀ (k idx : Nat) (b : Bool) (tt : Word),
    tt.length = 2 ^ (k + 1) → (restrictAt k idx b tt).length = 2 ^ k
  | k, 0, b, tt, hlen => by
    cases b <;> simp only [restrictAt, ↓reduceIte, Bool.false_eq_true, List.length_drop,
      List.length_take, hlen, pow_succ] <;> omega
  | 0, _ + 1, _, tt, hlen => by
    simp only [restrictAt, List.length_take, hlen]; decide
  | k + 1, idx + 1, b, tt, hlen => by
    simp only [restrictAt, List.length_append]
    have h1 : (tt.take (2 ^ (k + 1))).length = 2 ^ (k + 1) := by
      rw [List.length_take, hlen, pow_succ]; omega
    have h2 : (tt.drop (2 ^ (k + 1))).length = 2 ^ (k + 1) := by
      rw [List.length_drop, hlen, pow_succ]; omega
    rw [restrictAt_length k idx b _ h1, restrictAt_length k idx b _ h2, pow_succ]
    omega

/-- Exact soundness of `restrictAt`: fixing coordinate `idx < k + 1` of `bs` (where
`bs[idx]? = some b`) preserves `evalTT` identically. -/
theorem evalTT_restrictAt : ∀ (k idx : Nat) (b : Bool) (tt : Word) (bs : List Bool),
    tt.length = 2 ^ (k + 1) →
    idx < k + 1 →
    idx < bs.length →
    bs[idx]? = some b →
    evalTT k (restrictAt k idx b tt) (bs.eraseIdx idx) = evalTT (k + 1) tt bs
  | k, 0, b, tt, [], _, _, hlt, _ => by simp at hlt
  | k, 0, b, tt, a :: as, _, _, _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    cases a <;> simp [evalTT, restrictAt]
  | 0, idx + 1, _, _, _, _, hidx, _, _ => by omega
  | k + 1, idx + 1, b, tt, [], _, _, hlt, _ => by simp at hlt
  | k + 1, idx + 1, b, tt, a :: as, hlen, hidx, hlt, hget => by
    simp only [List.length_cons] at hlt
    simp only [List.getElem?_cons_succ] at hget
    have h1 : (tt.take (2 ^ (k + 1))).length = 2 ^ (k + 1) := by
      rw [List.length_take, hlen, pow_succ]; omega
    have h2 : (tt.drop (2 ^ (k + 1))).length = 2 ^ (k + 1) := by
      rw [List.length_drop, hlen, pow_succ]; omega
    have hl1 := restrictAt_length k idx b (tt.take (2 ^ (k + 1))) h1
    simp only [List.eraseIdx_cons_succ, evalTT, restrictAt]
    cases a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      exact evalTT_restrictAt k idx b (tt.take (2 ^ (k + 1))) as h1 (by omega) (by omega) hget
    | true =>
      simp only [↓reduceIte]
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
      exact evalTT_restrictAt k idx b (tt.drop (2 ^ (k + 1))) as h2 (by omega) (by omega) hget


/-- Polynomial-time `k`-bounded truth-table reduction `L ≤_{k-tt}^p S`. -/
def ReducesBTT (k : Nat) (L S : Lang) : Prop :=
  ∃ (qProg ttProg : WordProg) (Tq Tt : PolyBound),
    (∀ w : Word, qProg.cost w ≤ Tq.eval w.length) ∧
    (∀ w : Word, ttProg.cost w ≤ Tt.eval w.length) ∧
    (∀ w : Word, (decodeWordList (qProg.eval w)).length ≤ k) ∧
    (∀ w : Word, evalTT k (padTT k (ttProg.eval w)) ((decodeWordList (qProg.eval w)).map S) = L w)

/-- Polynomial-time unbounded conjunctive truth-table reduction `L ≤_c^p S`. -/
def ReducesConj (L S : Lang) : Prop :=
  ∃ (qProg : WordProg) (Tq : PolyBound),
    (∀ w : Word, qProg.cost w ≤ Tq.eval w.length) ∧
    (∀ w : Word, (decodeWordList (qProg.eval w)).all S = L w)

/-- Polynomial-time unbounded disjunctive truth-table reduction `L ≤_d^p S`. -/
def ReducesDisj (L S : Lang) : Prop :=
  ∃ (qProg : WordProg) (Tq : PolyBound),
    (∀ w : Word, qProg.cost w ≤ Tq.eval w.length) ∧
    (∀ w : Word, (decodeWordList (qProg.eval w)).any S = L w)

/-- Polynomial-time `k`-bounded disjunctive truth-table reduction `L ≤_{k-d}^p S`. -/
def ReducesBoundedDisj (k : Nat) (L S : Lang) : Prop :=
  ∃ (qProg : WordProg) (Tq : PolyBound),
    (∀ w : Word, qProg.cost w ≤ Tq.eval w.length) ∧
    (∀ w : Word, (decodeWordList (qProg.eval w)).length ≤ k) ∧
    (∀ w : Word, (decodeWordList (qProg.eval w)).any S = L w)

/-- General polynomial-time non-adaptive truth-table reduction `L ≤_{tt}^p S`. -/
def ReducesTT (L S : Lang) : Prop :=
  ∃ (qProg evalProg : WordProg) (Tq Te : PolyBound),
    (∀ w : Word, qProg.cost w ≤ Tq.eval w.length) ∧
    (∀ z : Word, evalProg.cost z ≤ Te.eval z.length) ∧
    (∀ w : Word, evalProg.accepts (pairWord w ((decodeWordList (qProg.eval w)).map S)) = L w)

/-- Adaptive oracle transcript execution: makes `d` sequential queries to `S`, appending each
answer bit to `hist`. -/
def runAdaptive (nextQ : Word → Word → Word) (S : Lang) (x : Word) : Nat → Word → Word
  | 0, hist => hist
  | d + 1, hist => runAdaptive nextQ S x d (hist ++ [S (nextQ x hist)])

/-- Length of `runAdaptive nextQ S x d hist` is `hist.length + d`. -/
theorem runAdaptive_length (nextQ : Word → Word → Word) (S : Lang) (x : Word) :
    ∀ (d : Nat) (hist : Word), (runAdaptive nextQ S x d hist).length = hist.length + d
  | 0, _ => by simp [runAdaptive]
  | d + 1, hist => by
    simp only [runAdaptive, runAdaptive_length, List.length_append, List.length_singleton]
    omega

/-- Constant-`k` adaptive polynomial-time Turing reduction `L ≤_{k-T}^p S`. -/
def ReducesBoundedT (k : Nat) (L S : Lang) : Prop :=
  ∃ (nextQProg finalProg : WordProg) (Tn Tf : PolyBound),
    (∀ z : Word, nextQProg.cost z ≤ Tn.eval z.length) ∧
    (∀ z : Word, finalProg.cost z ≤ Tf.eval z.length) ∧
    (∀ x : Word,
      finalProg.accepts
        (pairWord x (runAdaptive (fun a h => nextQProg.eval (pairWord a h)) S x k [])) = L x)

/-- Logarithmic-query adaptive polynomial-time Turing reduction `L ≤_{c log n - T}^p S`
making at most `c * (Nat.log 2 |x| + 1)` adaptive queries to `S`. -/
def ReducesLogT (c : Nat) (L S : Lang) : Prop :=
  ∃ (nextQProg finalProg : WordProg) (Tn Tf : PolyBound),
    (∀ z : Word, nextQProg.cost z ≤ Tn.eval z.length) ∧
    (∀ z : Word, finalProg.cost z ≤ Tf.eval z.length) ∧
    (∀ x : Word,
      finalProg.accepts
        (pairWord x
          (runAdaptive (fun a h => nextQProg.eval (pairWord a h)) S x
            (c * (Nat.log 2 x.length + 1)) [])) = L x)

/-- Length-oblivious logarithmic-query adaptive Turing reduction: each query depends only on
`unary |x|` and the prior oracle answer history, placing `L` in `InPLogAdvice`. -/
def ReducesLogTOblivious (c : Nat) (L S : Lang) : Prop :=
  ∃ (nextQProg finalProg : WordProg) (Tn Tf : PolyBound),
    (∀ z : Word, nextQProg.cost z ≤ Tn.eval z.length) ∧
    (∀ z : Word, finalProg.cost z ≤ Tf.eval z.length) ∧
    (∀ x : Word,
      finalProg.accepts
        (pairWord x
          (runAdaptive (fun a h => nextQProg.eval (pairWord (unary a.length) h)) S x
            (c * (Nat.log 2 x.length + 1)) [])) = L x)

/-- Every length-oblivious `O(log n)`-Turing reduction places `L` into `InPLogAdvice`. -/
theorem reducesLogTOblivious_implies_inPLogAdvice {c : Nat} {L S : Lang}
    (h : ReducesLogTOblivious c L S) : InPLogAdvice L := by
  obtain ⟨nextQProg, finalProg, _, Tf, _, hTf, hacc⟩ := h
  let adv : Nat → Word := fun n =>
    runAdaptive (fun a h => nextQProg.eval (pairWord (unary a.length) h)) S (unary n)
      (c * (Nat.log 2 n + 1)) []
  refine ⟨finalProg, Tf, c, adv, hTf, fun n => ?_, fun x => ?_⟩
  · simp [adv, runAdaptive_length]
  · have hrun : ∀ (d : Nat) (h0 : Word) (a b : Word), a.length = b.length →
        runAdaptive (fun u hist => nextQProg.eval (pairWord (unary u.length) hist)) S a d h0 =
        runAdaptive (fun u hist => nextQProg.eval (pairWord (unary u.length) hist)) S b d h0 := by
      intro d
      induction d with
      | zero => intro _ _ _ _; rfl
      | succ d ih =>
        intro h0 a b hlen
        simp only [runAdaptive, hlen]
        exact ih _ a b hlen
    have heq : adv x.length =
        runAdaptive (fun a h => nextQProg.eval (pairWord (unary a.length) h)) S x
          (c * (Nat.log 2 x.length + 1)) [] :=
      hrun _ [] (unary x.length) x (by simp)
    rw [heq]
    exact hacc x

/-- Pre-composing a `ReducesBTT k` reduction with `ReducesM` preserves `ReducesBTT k`. -/
theorem reducesBTT_comp_reducesM {k : Nat} {L₁ L₂ S : Lang}
    (hm : ReducesM L₁ L₂) (hb : ReducesBTT k L₂ S) : ReducesBTT k L₁ S := by
  obtain ⟨f, _, _, hf⟩ := hm
  obtain ⟨qP, ttP, _, _, _, _, hlen, heval⟩ := hb
  let q' : WordProg := .comp qP f
  let tt' : WordProg := .comp ttP f
  obtain ⟨Tq', hTq'⟩ := q'.exists_clock
  obtain ⟨Tt', hTt'⟩ := tt'.exists_clock
  refine ⟨q', tt', Tq', Tt', fun w => (hTq' w).1, fun w => (hTt' w).1,
    fun w => hlen (f.eval w), fun w => ?_⟩
  simp only [q', tt', WordProg.eval, heval (f.eval w), ← hf w]

/-- Pre-composing a `ReducesConj` reduction with `ReducesM` preserves `ReducesConj`. -/
theorem reducesConj_comp_reducesM {L₁ L₂ S : Lang}
    (hm : ReducesM L₁ L₂) (hc : ReducesConj L₂ S) : ReducesConj L₁ S := by
  obtain ⟨f, _, _, hf⟩ := hm
  obtain ⟨qP, _, _, hq⟩ := hc
  let q' : WordProg := .comp qP f
  obtain ⟨Tq', hTq'⟩ := q'.exists_clock
  refine ⟨q', Tq', fun w => (hTq' w).1, fun w => ?_⟩
  simp only [q', WordProg.eval, hq (f.eval w), ← hf w]

/-- Pre-composing a `ReducesDisj` reduction with `ReducesM` preserves `ReducesDisj`. -/
theorem reducesDisj_comp_reducesM {L₁ L₂ S : Lang}
    (hm : ReducesM L₁ L₂) (hd : ReducesDisj L₂ S) : ReducesDisj L₁ S := by
  obtain ⟨f, _, _, hf⟩ := hm
  obtain ⟨qP, _, _, hq⟩ := hd
  let q' : WordProg := .comp qP f
  obtain ⟨Tq', hTq'⟩ := q'.exists_clock
  refine ⟨q', Tq', fun w => (hTq' w).1, fun w => ?_⟩
  simp only [q', WordProg.eval, hq (f.eval w), ← hf w]

/-- De Morgan duality: `L ≤_d^p S` iff `¬L ≤_c^p ¬S`. -/
theorem reducesDisj_iff_reducesConj_compl (L S : Lang) :
    ReducesDisj L S ↔ ReducesConj (fun w => !L w) (fun w => !S w) := by
  constructor
  · rintro ⟨qP, Tq, hcost, hspec⟩
    refine ⟨qP, Tq, hcost, fun w => ?_⟩
    dsimp only
    rw [← hspec w]
    induction decodeWordList (qP.eval w) with
    | nil => rfl
    | cons a as ih => simp [ih]
  · rintro ⟨qP, Tq, hcost, hspec⟩
    refine ⟨qP, Tq, hcost, fun w => ?_⟩
    have h := congrArg Bool.not (hspec w)
    simp only [Bool.not_not] at h
    rw [← h]
    induction decodeWordList (qP.eval w) with
    | nil => rfl
    | cons a as ih => simp [ih]

/-- Every many-one reduction `L ≤_m^p S` is a `1`-bounded truth-table reduction `L ≤_{1-tt}^p S`. -/
theorem reducesM_implies_reducesBTT_one {L S : Lang} (h : ReducesM L S) : ReducesBTT 1 L S := by
  obtain ⟨f, _, _, hf⟩ := h
  let qP : WordProg := .consList f (.const (encodeWordList []))
  let ttP : WordProg := .const [false, true]
  obtain ⟨Tq, hTq⟩ := qP.exists_clock
  obtain ⟨Tt, hTt⟩ := ttP.exists_clock
  refine ⟨qP, ttP, Tq, Tt, fun w => (hTq w).1, fun w => (hTt w).1, fun w => ?_, fun w => ?_⟩
  · simp [qP, WordProg.eval]
  · simp only [qP, ttP, WordProg.eval, decodeWordList_encodeWordList, List.map_cons, List.map_nil,
      padTT, evalTT]
    cases hS : S (f.eval w) <;> simp [hf w, hS]

/-- Constant-`k` disjunctive truth table of length `2 ^ k`: `false` at index `0`, `true` elsewhere. -/
def disjTT (k : Nat) : Word := false :: List.replicate (2 ^ k - 1) true

/-- `disjTT k` has exact length `2 ^ k`. -/
theorem disjTT_length (k : Nat) : (disjTT k).length = 2 ^ k := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  simp [disjTT]; omega

/-- `evalTT k (disjTT k) bs` computes `bs.any id` whenever `bs.length ≤ k`. -/
theorem evalTT_disjTT : ∀ (k : Nat) (bs : List Bool),
    bs.length ≤ k → evalTT k (disjTT k) bs = bs.any id
  | 0, [], _ => by simp [evalTT, disjTT]
  | 0, _ :: _, hlen => by simp at hlen
  | k + 1, [], _ => by
    have htake : (disjTT (k + 1)).take (2 ^ k) = disjTT k := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      simp only [disjTT]
      cases h2 : 2 ^ k with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel]
        congr 1
        have hle : m ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
        rw [Nat.min_eq_left hle]
    simp only [evalTT, htake]
    exact evalTT_disjTT k [] (Nat.zero_le k)
  | k + 1, b :: bs, hlen => by
    simp only [List.length_cons] at hlen
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have htake : (disjTT (k + 1)).take (2 ^ k) = disjTT k := by
      simp only [disjTT]
      cases h2 : 2 ^ k with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel]
        congr 1
        have hle : m ≤ 2 ^ (k + 1) - 1 := by rw [pow_succ]; omega
        rw [Nat.min_eq_left hle]
    have hdrop : (disjTT (k + 1)).drop (2 ^ k) = List.replicate (2 ^ k) true := by
      simp only [disjTT]
      cases h2 : 2 ^ k with
      | zero => omega
      | succ m =>
        simp only [List.drop_succ_cons, List.drop_replicate]
        congr 1
        rw [pow_succ]; omega
    have hall_true : ∀ (j : Nat) (cs : List Bool),
        evalTT j (List.replicate (2 ^ j) true) cs = true := by
      intro j
      induction j with
      | zero => intro _; simp [evalTT]
      | succ j' ihj =>
        intro cs
        have ht : (List.replicate (2 ^ (j' + 1)) true).take (2 ^ j') = List.replicate (2 ^ j') true := by
          rw [List.take_replicate, Nat.min_eq_left (by rw [pow_succ]; omega)]
        have hd : (List.replicate (2 ^ (j' + 1)) true).drop (2 ^ j') = List.replicate (2 ^ j') true := by
          rw [List.drop_replicate, show 2 ^ (j' + 1) - 2 ^ j' = 2 ^ j' by rw [pow_succ]; omega]
        cases cs with
        | nil => simp only [evalTT, ht]; exact ihj []
        | cons c cs' => cases c <;> simp only [evalTT, ↓reduceIte, Bool.false_eq_true, ht, hd] <;> exact ihj cs'
    cases b with
    | false =>
      simp only [evalTT, Bool.false_eq_true, ↓reduceIte, htake, List.any_cons, id_eq, Bool.false_or]
      exact evalTT_disjTT k bs (by omega)
    | true =>
      simp only [evalTT, ↓reduceIte, hdrop, List.any_cons, id_eq, Bool.true_or]
      exact hall_true k bs

/-- Every `k`-bounded disjunctive reduction `L ≤_{k-d}^p S` is a `k`-bounded truth-table reduction
`L ≤_{k-tt}^p S`. -/
theorem reducesBoundedDisj_implies_reducesBTT {k : Nat} {L S : Lang}
    (h : ReducesBoundedDisj k L S) : ReducesBTT k L S := by
  obtain ⟨qP, Tq, hTq, hlen, hspec⟩ := h
  let ttP : WordProg := .const (disjTT k)
  obtain ⟨Tt, hTt⟩ := ttP.exists_clock
  refine ⟨qP, ttP, Tq, Tt, hTq, fun w => (hTt w).1, hlen, fun w => ?_⟩
  have hpad : padTT k (ttP.eval w) = disjTT k := by
    simp [ttP, WordProg.eval, padTT, disjTT_length]
  rw [hpad, evalTT_disjTT k _ (by simpa using hlen w)]
  have hany : ((decodeWordList (qP.eval w)).map S).any id = (decodeWordList (qP.eval w)).any S := by
    induction decodeWordList (qP.eval w) with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hany, hspec w]

/-- Every `k`-bounded conjunctive reduction is also a `ReducesConj` and `ReducesBTT k`. -/
theorem reducesM_implies_reducesConj {L S : Lang} (h : ReducesM L S) : ReducesConj L S := by
  obtain ⟨f, _, _, hf⟩ := h
  let qP : WordProg := .consList f (.const (encodeWordList []))
  obtain ⟨Tq, hTq⟩ := qP.exists_clock
  refine ⟨qP, Tq, fun w => (hTq w).1, fun w => ?_⟩
  simp [qP, WordProg.eval, hf w]

/-- Every many-one reduction is also a `ReducesDisj` reduction. -/
theorem reducesM_implies_reducesDisj {L S : Lang} (h : ReducesM L S) : ReducesDisj L S := by
  obtain ⟨f, _, _, hf⟩ := h
  let qP : WordProg := .consList f (.const (encodeWordList []))
  obtain ⟨Tq, hTq⟩ := qP.exists_clock
  refine ⟨qP, Tq, fun w => (hTq w).1, fun w => ?_⟩
  simp [qP, WordProg.eval, hf w]

/-! ## Section 4: Concrete `CNF-SAT`, Tseitin Completeness, and Lexicographic Left-Sets -/

/-- A propositional literal consisting of a variable index and polarity (`true` = positive). -/
structure Lit where
  -- Natural-number variable identifier.
  var : Nat
  -- Polarity (`true` for positive literal `x_var`, `false` for negated literal `¬x_var`).
  pos : Bool
  deriving DecidableEq, Repr

/-- A disjunctive clause represented as a list of literals. -/
abbrev Clause : Type := List Lit

/-- A conjunctive normal form formula represented as a list of clauses. -/
abbrev CNF : Type := List Clause

/-- Evaluates a literal under a Boolean assignment `α`. -/
def Lit.eval (α : Nat → Bool) (l : Lit) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Evaluates a clause as the disjunction of its literals under `α`. -/
def Clause.eval (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval α)

/-- Evaluates a `CNF` formula as the conjunction of its clauses under `α`. -/
def CNF.eval (α : Nat → Bool) (φ : CNF) : Bool :=
  φ.all (Clause.eval α)

/-- Satisfiability of a `CNF` formula. -/
def CNF.sat (φ : CNF) : Prop :=
  ∃ α : Nat → Bool, φ.eval α = true

/-- Strict upper bound on all variable indices appearing in a clause. -/
def Clause.varBound : Clause → Nat
  | [] => 0
  | l :: ls => max (l.var + 1) (Clause.varBound ls)

/-- Strict upper bound on all variable indices appearing in a `CNF` formula. -/
def CNF.varBound : CNF → Nat
  | [] => 0
  | c :: cs => max (Clause.varBound c) (CNF.varBound cs)

/-- Every literal in a clause has `var < Clause.varBound c`. -/
theorem Clause.lt_varBound {c : Clause} {l : Lit} (hl : l ∈ c) : l.var < Clause.varBound c := by
  induction c with
  | nil => cases hl
  | cons a as ih =>
    simp only [Clause.varBound]
    rcases List.mem_cons.mp hl with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Every literal in every clause of `φ` has `var < φ.varBound`. -/
theorem CNF.lt_varBound {φ : CNF} {c : Clause} {l : Lit} (hc : c ∈ φ) (hl : l ∈ c) :
    l.var < φ.varBound := by
  induction φ with
  | nil => cases hc
  | cons a as ih =>
    simp only [CNF.varBound]
    rcases List.mem_cons.mp hc with rfl | hmem
    · have := Clause.lt_varBound hl; omega
    · have := ih hmem; omega

/-- Two assignments agreeing on all variables `< φ.varBound` yield identical `CNF.eval`. -/
theorem CNF.eval_congr_lt {φ : CNF} {α β : Nat → Bool}
    (h : ∀ v < φ.varBound, α v = β v) : φ.eval α = φ.eval β := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval, List.all_eq_true, Clause.eval, List.any_eq_true]
  constructor
  · intro hα c hc
    obtain ⟨l, hl, hev⟩ := hα c hc
    refine ⟨l, hl, ?_⟩
    have hv := h l.var (CNF.lt_varBound hc hl)
    simp only [Lit.eval, ← hv]; exact hev
  · intro hβ c hc
    obtain ⟨l, hl, hev⟩ := hβ c hc
    refine ⟨l, hl, ?_⟩
    have hv := h l.var (CNF.lt_varBound hc hl)
    simp only [Lit.eval, hv]; exact hev

/-- Converts a natural number `a` into a length-`n` MSB-first binary word (truncating mod `2 ^ n`). -/
def natToWordMSB : Nat → Nat → Word
  | 0, _ => []
  | n + 1, a => natToWordMSB n (a / 2) ++ [decide (a % 2 = 1)]

/-- `natToWordMSB n a` has exact length `n`. -/
@[simp] theorem natToWordMSB_length (n a : Nat) : (natToWordMSB n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp [natToWordMSB, ih]

/-- `toNatMSB (natToWordMSB n a) = a` whenever `a < 2 ^ n`. -/
theorem toNatMSB_natToWordMSB : ∀ (n a : Nat), a < 2 ^ n → toNatMSB (natToWordMSB n a) = a
  | 0, a, ha => by simp at ha; subst ha; rfl
  | n + 1, a, ha => by
    rw [natToWordMSB, toNatMSB_append]
    have hdiv : a / 2 < 2 ^ n := by rw [pow_succ] at ha; omega
    rw [toNatMSB_natToWordMSB n (a / 2) hdiv]
    simp only [List.length_singleton, pow_one, toNatMSB, List.length_nil, pow_zero, Nat.mul_one,
      Nat.add_zero]
    by_cases hmod : a % 2 = 1 <;> simp [hmod] <;> omega

/-- `natToWordMSB w.length (toNatMSB w) = w`. -/
theorem natToWordMSB_toNatMSB (w : Word) : natToWordMSB w.length (toNatMSB w) = w :=
  toNatMSB_inj_of_length_eq (natToWordMSB_length _ _) (toNatMSB_natToWordMSB _ _ (toNatMSB_lt_pow w))

/-- Evaluates `φ` on a finite assignment word `α` (padding missing coordinates with `false`). -/
def CNF.evalWord (φ : CNF) (α : Word) : Bool :=
  φ.eval (fun i => α.getD i false)

/-- Computable Boolean satisfiability checker for `CNF` formulas by searching `{0, …, 2^n - 1}`. -/
def CNF.satBool (φ : CNF) : Bool :=
  (List.range (2 ^ φ.varBound)).any fun a => φ.evalWord (natToWordMSB φ.varBound a)

/-- `CNF.satBool φ = true` iff `φ.sat`. -/
theorem CNF.satBool_iff_sat (φ : CNF) : φ.satBool = true ↔ φ.sat := by
  simp only [CNF.satBool, List.any_eq_true, List.mem_range, CNF.evalWord, CNF.sat]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨fun i => (natToWordMSB φ.varBound a).getD i false, ha⟩
  · rintro ⟨α, hα⟩
    let w : Word := List.ofFn (fun i : Fin φ.varBound => α i.val)
    have hw_len : w.length = φ.varBound := by simp [w]
    refine ⟨toNatMSB w, hw_len ▸ toNatMSB_lt_pow w, ?_⟩
    have hnw : natToWordMSB φ.varBound (toNatMSB w) = w := by
      rw [← hw_len]; exact natToWordMSB_toNatMSB w
    rw [hnw]
    have hcongr : φ.eval (fun i => w.getD i false) = φ.eval α := by
      apply CNF.eval_congr_lt
      intro v hv
      simp [w, List.getD_eq_getElem?_getD, hv]
    rw [hcongr]
    exact hα

/-- Existence of the lexicographically maximal satisfying assignment word of length `n`
whenever `φ.varBound ≤ n` and `φ.sat`. -/
theorem max_sat_assignment_exists {φ : CNF} {n : Nat} (hb : φ.varBound ≤ n) (hsat : φ.sat) :
    ∃ αStar : Word, αStar.length = n ∧ φ.evalWord αStar = true ∧
      ∀ β : Word, β.length = n → φ.evalWord β = true → toNatMSB β ≤ toNatMSB αStar := by
  have hex : ∃ a < 2 ^ n, φ.evalWord (natToWordMSB n a) = true := by
    obtain ⟨α, hα⟩ := hsat
    let w : Word := List.ofFn (fun i : Fin n => α i.val)
    have hw_len : w.length = n := by simp [w]
    refine ⟨toNatMSB w, hw_len ▸ toNatMSB_lt_pow w, ?_⟩
    have hnw : natToWordMSB n (toNatMSB w) = w := by
      rw [← hw_len]; exact natToWordMSB_toNatMSB w
    rw [hnw, CNF.evalWord]
    have hcongr : φ.eval (fun i => w.getD i false) = φ.eval α := by
      apply CNF.eval_congr_lt
      intro v hv
      have hvn : v < n := Nat.lt_of_lt_of_le hv hb
      simp [w, List.getD_eq_getElem?_getD, hvn]
    rw [hcongr]; exact hα
  let S : Finset Nat := (Finset.range (2 ^ n)).filter fun a => φ.evalWord (natToWordMSB n a) = true
  have hne : S.Nonempty := by
    obtain ⟨a, ha, hev⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hev⟩⟩
  let aMax := S.max' hne
  have hmem := Finset.max'_mem S hne
  have hmem' := Finset.mem_filter.mp hmem
  have ha_lt : aMax < 2 ^ n := Finset.mem_range.mp hmem'.1
  refine ⟨natToWordMSB n aMax, natToWordMSB_length n aMax, hmem'.2, fun β hβ hβsat => ?_⟩
  have hβmem : toNatMSB β ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hβ ▸ toNatMSB_lt_pow β, ?_⟩
    have hnw : natToWordMSB n (toNatMSB β) = β := by
      rw [← hβ]; exact natToWordMSB_toNatMSB β
    simpa [hnw] using hβsat
  have hle : toNatMSB β ≤ aMax := Finset.le_max' S _ hβmem
  rw [toNatMSB_natToWordMSB n aMax ha_lt]
  exact hle

/-- Encodes a literal `l` as `pairWord (unary l.var) [l.pos]`. -/
def encodeLit (l : Lit) : Word := pairWord (unary l.var) [l.pos]

/-- Total structural decoder inverting `encodeLit`. -/
def decodeLit (w : Word) : Lit := ⟨(fstWord w).length, wordToBool (sndWord w)⟩

/-- `decodeLit` is a left inverse to `encodeLit`. -/
@[simp] theorem decodeLit_encodeLit (l : Lit) : decodeLit (encodeLit l) = l := by
  cases l; simp [encodeLit, decodeLit]

/-- Every literal decoded from `w` has `var ≤ w.length`. -/
theorem decodeLit_var_le (w : Word) : (decodeLit w).var ≤ w.length :=
  fstWord_length_le w

/-- Encodes a clause as an encoded word list of encoded literals. -/
def encodeClause (c : Clause) : Word := encodeWordList (c.map encodeLit)

/-- Total structural decoder inverting `encodeClause`. -/
def decodeClause (w : Word) : Clause := (decodeWordList w).map decodeLit

/-- `decodeClause` is a left inverse to `encodeClause`. -/
@[simp] theorem decodeClause_encodeClause (c : Clause) : decodeClause (encodeClause c) = c := by
  simp [encodeClause, decodeClause, List.map_map, Function.comp_def]

/-- Encodes a `CNF` formula as an encoded word list of encoded clauses. -/
def encodeCNF (φ : CNF) : Word := encodeWordList (φ.map encodeClause)

/-- Total structural decoder inverting `encodeCNF`. -/
def decodeCNF (w : Word) : CNF := (decodeWordList w).map decodeClause

/-- `decodeCNF` is a left inverse to `encodeCNF`. -/
@[simp] theorem decodeCNF_encodeCNF (φ : CNF) : decodeCNF (encodeCNF φ) = φ := by
  simp [encodeCNF, decodeCNF, List.map_map, Function.comp_def]

/-- Every `CNF` decoded from `w` has `varBound ≤ w.length + 1`. -/
theorem decodeCNF_varBound_le (w : Word) : (decodeCNF w).varBound ≤ w.length + 1 := by
  suffices ∀ (φ : CNF), (∀ c ∈ φ, ∀ l ∈ c, l.var ≤ w.length) → φ.varBound ≤ w.length + 1 by
    apply this
    intro c hc l hl
    simp only [decodeCNF, List.mem_map] at hc
    obtain ⟨cw, hcw, rfl⟩ := hc
    simp only [decodeClause, List.mem_map] at hl
    obtain ⟨lw, hlw, rfl⟩ := hl
    have h1 := decodeLit_var_le lw
    have h2 := mem_decodeWordList_length_le hlw
    have h3 := mem_decodeWordList_length_le hcw
    omega
  intro φ hφ
  induction φ with
  | nil => simp [CNF.varBound]
  | cons c cs ih =>
    simp only [CNF.varBound]
    have hcs := ih (fun c' hc' => hφ c' (List.mem_cons_of_mem c hc'))
    have hc : Clause.varBound c ≤ w.length + 1 := by
      suffices ∀ (cl : Clause), (∀ l ∈ cl, l.var ≤ w.length) → Clause.varBound cl ≤ w.length + 1 from
        this c (hφ c (List.mem_cons_self ..))
      intro cl hcl
      induction cl with
      | nil => simp [Clause.varBound]
      | cons l ls ihl =>
        simp only [Clause.varBound]
        have h1 := hcl l (List.mem_cons_self ..)
        have h2 := ihl (fun l' hl' => hcl l' (List.mem_cons_of_mem l hl'))
        omega
    omega

/-- The canonical binary `CNF-SAT` decision language. -/
def cnfSatLang (w : Word) : Bool := (decodeCNF w).satBool

/-- The canonical binary `UNSAT` language (`fun w => !cnfSatLang w`). -/
def unsatLang (w : Word) : Bool := !(cnfSatLang w)

/-- `cnfSatLang w = true` iff `(decodeCNF w).sat`. -/
theorem cnfSatLang_iff (w : Word) : cnfSatLang w = true ↔ (decodeCNF w).sat :=
  CNF.satBool_iff_sat (decodeCNF w)

/-- Explicit `WordProg` evaluating `(decodeCNF (fstWord z)).evalWord (sndWord z)`. -/
def cnfEvalProg : WordProg :=
  let litEvalProg : WordProg :=
    let αP : WordProg := .fst
    let litP : WordProg := .snd
    let varP : WordProg := .comp .fst litP
    let posP : WordProg := .comp .snd litP
    let valP : WordProg := WordProg.bitAt αP varP
    WordProg.ite posP valP valP.notB
  let clauseEvalProg : WordProg := WordProg.anyList litEvalProg
  let notClauseEvalProg : WordProg := clauseEvalProg.notB
  WordProg.comp (WordProg.anyList notClauseEvalProg).notB (WordProg.pair .snd .fst)

/-- Exact correctness of `cnfEvalProg`: evaluates `(decodeCNF cnfW).evalWord α`. -/
theorem cnfEvalProg_accepts (cnfW α : Word) :
    cnfEvalProg.accepts (pairWord cnfW α) = (decodeCNF cnfW).evalWord α := by
  let litP : WordProg := WordProg.ite (.comp .snd .snd)
    (WordProg.bitAt .fst (.comp .fst .snd))
    (WordProg.bitAt .fst (.comp .fst .snd)).notB
  have hlit : ∀ litW : Word,
      wordToBool (litP.eval (pairWord α litW)) =
      Lit.eval (fun i => α.getD i false) (decodeLit litW) := by
    intro litW
    simp only [litP, WordProg.eval, WordProg.notB, fstWord_pairWord, sndWord_pairWord, decodeLit,
      Lit.eval]
    rcases Bool.eq_false_or_eq_true (wordToBool (sndWord litW)) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (α.getD (fstWord litW).length false) with h2 | h2 <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, wordToBool_singleton, Bool.not_true,
        Bool.not_false]
  have hcl : ∀ clauseW : Word,
      wordToBool ((WordProg.anyList litP).eval (pairWord α clauseW)) =
      Clause.eval (fun i => α.getD i false) (decodeClause clauseW) := by
    intro clauseW
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton,
      decodeClause, Clause.eval, List.any_map]
    induction decodeWordList clauseW with
    | nil => rfl
    | cons lw lws ih =>
      simp only [List.any_cons, Function.comp_apply, ih]
      congr 1
      exact hlit lw
  have htop : cnfEvalProg.accepts (pairWord cnfW α) =
      !((decodeWordList cnfW).any fun cw =>
        wordToBool ((WordProg.anyList litP).notB.eval (pairWord α cw))) := by
    have hcomp : cnfEvalProg.accepts (pairWord cnfW α) =
        (WordProg.anyList (WordProg.anyList litP).notB).notB.accepts (pairWord α cnfW) := by
      simp [cnfEvalProg, litP, WordProg.accepts, WordProg.eval]
    rw [hcomp, WordProg.accepts_notB]
    simp [WordProg.accepts, WordProg.eval]
  rw [htop]
  simp only [CNF.evalWord, CNF.eval, decodeCNF, List.all_eq_not_any_not, List.any_map]
  congr 1
  induction decodeWordList cnfW with
  | nil => rfl
  | cons cw cws ih =>
    simp only [List.any_cons, Function.comp_apply, ih]
    congr 1
    have h := hcl cw
    have hnot : wordToBool ((WordProg.anyList litP).notB.eval (pairWord α cw)) =
        !(wordToBool ((WordProg.anyList litP).eval (pairWord α cw))) :=
      WordProg.accepts_notB (WordProg.anyList litP) (pairWord α cw)
    rw [hnot, h]

/-- Tseitin clauses encoding wire `wVar` for gate `g` (at index `i` with wire offset `base`). -/
def tseitinGateClauses (base i : Nat) : GateOp → CNF
  | .const true => [[⟨base + i, true⟩]]
  | .const false => [[⟨base + i, false⟩]]
  | .input idx =>
      [[⟨base + i, false⟩, ⟨idx, true⟩], [⟨base + i, true⟩, ⟨idx, false⟩]]
  | .notG a =>
      if a < i then
        [[⟨base + i, false⟩, ⟨base + a, false⟩], [⟨base + i, true⟩, ⟨base + a, true⟩]]
      else
        [[⟨base + i, true⟩]]
  | .andG a b =>
      if a < i ∧ b < i then
        [[⟨base + i, false⟩, ⟨base + a, true⟩],
         [⟨base + i, false⟩, ⟨base + b, true⟩],
         [⟨base + i, true⟩, ⟨base + a, false⟩, ⟨base + b, false⟩]]
      else
        [[⟨base + i, false⟩]]
  | .orG a b =>
      if a < i ∧ b < i then
        [[⟨base + i, true⟩, ⟨base + a, false⟩],
         [⟨base + i, true⟩, ⟨base + b, false⟩],
         [⟨base + i, false⟩, ⟨base + a, true⟩, ⟨base + b, true⟩]]
      else if a < i then
        [[⟨base + i, false⟩, ⟨base + a, true⟩], [⟨base + i, true⟩, ⟨base + a, false⟩]]
      else if b < i then
        [[⟨base + i, false⟩, ⟨base + b, true⟩], [⟨base + i, true⟩, ⟨base + b, false⟩]]
      else
        [[⟨base + i, false⟩]]

/-- Tseitin compilation of a `BoolCircuit` into an equisatisfiable `CNF` formula, placing wire
variables at `base + i` (for any `base` strictly above all input indices of `C`). -/
def tseitinCNF (base : Nat) (C : BoolCircuit) : CNF :=
  match C with
  | [] => [[]]
  | _ =>
      ((List.range C.length).flatMap fun i =>
        tseitinGateClauses base i (C.getD i (.const false))) ++
      [[⟨base + (C.length - 1), true⟩]]

private theorem hl94_evalWires_go_length (α : Nat → Bool) :
    ∀ (acc : List Bool) (gs : List GateOp),
      (BoolCircuit.evalWires.go α acc gs).length = acc.length + gs.length
  | _, [] => by simp [BoolCircuit.evalWires.go]
  | acc, h :: hs => by
    simp only [BoolCircuit.evalWires.go, hl94_evalWires_go_length, List.length_append,
      List.length_cons, List.length_nil]
    omega

private theorem hl94_evalWires_go_getD_prefix (α : Nat → Bool) :
    ∀ (acc : List Bool) (gs : List GateOp) (j : Nat),
      j < acc.length → (BoolCircuit.evalWires.go α acc gs).getD j false = acc.getD j false
  | _, [], _, _ => rfl
  | acc, h :: hs, j, hj => by
    simp only [BoolCircuit.evalWires.go]
    rw [hl94_evalWires_go_getD_prefix α (acc ++ [h.eval α acc]) hs j (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private theorem hl94_evalWires_go_getD_step (α : Nat → Bool) :
    ∀ (acc : List Bool) (gs : List GateOp) (k : Nat),
      k < gs.length →
      (BoolCircuit.evalWires.go α acc gs).getD (acc.length + k) false =
        (gs.getD k (.const false)).eval α
          ((BoolCircuit.evalWires.go α acc gs).take (acc.length + k))
  | _, [], _, hk => by simp at hk
  | acc, h :: hs, 0, _ => by
    simp only [Nat.add_zero, List.getD_cons_zero, BoolCircuit.evalWires.go]
    have h1 := hl94_evalWires_go_getD_prefix α (acc ++ [h.eval α acc]) hs acc.length (by simp)
    rw [h1]
    have h2 : (acc ++ [h.eval α acc]).getD acc.length false = h.eval α acc := by
      simp [List.getD_eq_getElem?_getD]
    rw [h2]
    have htake : (BoolCircuit.evalWires.go α (acc ++ [h.eval α acc]) hs).take acc.length = acc := by
      apply List.ext_getElem
      · rw [List.length_take, hl94_evalWires_go_length]; simp; omega
      · intro j hj1 hj2
        have hjacc : j < acc.length := by rw [List.length_take] at hj1; omega
        have hlen1 : j < (BoolCircuit.evalWires.go α (acc ++ [h.eval α acc]) hs).length := by
          rw [hl94_evalWires_go_length]; simp; omega
        have hget := hl94_evalWires_go_getD_prefix α (acc ++ [h.eval α acc]) hs j (by simp; omega)
        have hget' : (BoolCircuit.evalWires.go α (acc ++ [h.eval α acc]) hs).getD j false =
            acc[j]'hjacc := by
          rw [hget]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjacc, hjacc]
        have hgetL : (BoolCircuit.evalWires.go α (acc ++ [h.eval α acc]) hs)[j]'hlen1 =
            acc[j]'hjacc := by
          simpa [List.getD_eq_getElem?_getD, hlen1] using hget'
        simpa [List.getElem_take] using hgetL
    rw [htake]
  | acc, h :: hs, k + 1, hk => by
    simp only [List.length_cons] at hk
    simp only [BoolCircuit.evalWires.go, List.getD_cons_succ]
    have hidx : acc.length + (k + 1) = (acc ++ [h.eval α acc]).length + k := by simp; omega
    rw [hidx]
    exact hl94_evalWires_go_getD_step α (acc ++ [h.eval α acc]) hs k (by omega)

private theorem hl94_evalWires_length (α : Nat → Bool) (C : BoolCircuit) :
    (C.evalWires α).length = C.length := by
  cases C with
  | nil => rfl
  | cons g gs =>
    simp only [BoolCircuit.evalWires, hl94_evalWires_go_length, List.length_cons, List.length_nil]
    omega

private theorem hl94_evalWires_getD_eq (α : Nat → Bool) (C : BoolCircuit) (i : Nat)
    (hi : i < C.length) :
    (C.evalWires α).getD i false = (C.getD i (.const false)).eval α ((C.evalWires α).take i) := by
  cases C with
  | nil => simp at hi
  | cons g gs =>
    cases i with
    | zero =>
      simp only [BoolCircuit.evalWires, List.getD_cons_zero, List.take_zero]
      have h := hl94_evalWires_go_getD_prefix α [g.eval α []] gs 0 (by simp)
      simpa using h
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [BoolCircuit.evalWires, List.getD_cons_succ]
      have h := hl94_evalWires_go_getD_step α [g.eval α []] gs k (by omega)
      simpa [Nat.add_comm] using h

private theorem getD_take_eq {l : List Bool} {i j : Nat} :
    (l.take i).getD j false = if j < i then l.getD j false else false := by
  by_cases h : j < i
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
  · simp only [h, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp [List.length_take]; omega)]
    rfl

private theorem getLastD_eq_getD_pred : ∀ (l : List Bool), 0 < l.length →
    l.getLastD false = l.getD (l.length - 1) false
  | [], h => by simp at h
  | [_], _ => rfl
  | _ :: b :: bs, _ => by
    have ih := getLastD_eq_getD_pred (b :: bs) (by simp)
    simp only [List.getLastD_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    simpa [List.getD_cons_succ] using ih

/-- Exact equisatisfiability of Tseitin compilation `tseitinCNF base C` when `base` exceeds every
input index in `C`. -/
theorem tseitinCNF_sat_iff {base : Nat} {C : BoolCircuit}
    (hbase : ∀ g ∈ C, ∀ idx, g = .input idx → idx < base) :
    (tseitinCNF base C).sat ↔ C.sat := by
  cases C with
  | nil =>
    simp only [tseitinCNF, CNF.sat, BoolCircuit.sat, BoolCircuit.eval, BoolCircuit.evalWires,
      List.getLastD]
    constructor
    · rintro ⟨α, hα⟩; simp [CNF.eval, Clause.eval] at hα
    · rintro ⟨α, hα⟩; simp at hα
  | cons g0 gs =>
    set C : BoolCircuit := g0 :: gs
    have hCpos : 0 < C.length := by simp [C]
    have htseitin : tseitinCNF base C =
        ((List.range C.length).flatMap fun i =>
          tseitinGateClauses base i (C.getD i (.const false))) ++
        [[⟨base + (C.length - 1), true⟩]] := rfl
    constructor
    · rintro ⟨β, hβ⟩
      rw [htseitin] at hβ
      simp only [CNF.eval, List.all_append, Bool.and_eq_true, List.all_eq_true,
        List.mem_flatMap, List.mem_range] at hβ
      obtain ⟨hgates, hout⟩ := hβ
      have hwire : ∀ i < C.length, β (base + i) = (C.evalWires β).getD i false := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi
          rw [hl94_evalWires_getD_eq β C i hi]
          have hg : ∀ cl ∈ tseitinGateClauses base i (C.getD i (.const false)),
              Clause.eval β cl = true := fun cl hcl => hgates cl ⟨i, hi, hcl⟩
          cases hgi : C.getD i (.const false) with
          | const b =>
            rw [hgi] at hg
            cases b <;> simp [tseitinGateClauses, Clause.eval, Lit.eval, GateOp.eval] at hg ⊢ <;>
              exact hg
          | input idx =>
            rw [hgi] at hg
            simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false,
              forall_eq_or_imp, forall_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
              Lit.eval, ↓reduceIte, Bool.false_eq_true] at hg
            simp only [GateOp.eval]
            cases h1 : β (base + i) <;> cases h2 : β idx <;> simp [h1, h2] at hg ⊢
          | notG a =>
            rw [hgi] at hg
            simp only [GateOp.eval, getD_take_eq]
            by_cases ha : a < i
            · simp only [tseitinGateClauses, ha, ↓reduceIte, List.mem_cons, List.not_mem_nil,
                or_false, forall_eq_or_imp, forall_eq, Clause.eval, List.any_cons, List.any_nil,
                Bool.or_false, Lit.eval, Bool.false_eq_true] at hg
              simp only [ha, ↓reduceIte, ← ih a ha (by omega)]
              cases h1 : β (base + i) <;> cases h2 : β (base + a) <;> simp [h1, h2] at hg ⊢
            · simp only [tseitinGateClauses, ha, ↓reduceIte, List.mem_singleton, forall_eq,
                Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval] at hg
              simp [ha, hg]
          | andG a b =>
            rw [hgi] at hg
            simp only [GateOp.eval, getD_take_eq]
            by_cases ha : a < i <;> by_cases hb : b < i
            · simp only [tseitinGateClauses, ha, hb, and_self, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Clause.eval,
                List.any_cons, List.any_nil, Bool.or_false, Lit.eval, Bool.false_eq_true] at hg
              simp only [ha, hb, ↓reduceIte, ← ih a ha (by omega), ← ih b hb (by omega)]
              cases h1 : β (base + i) <;> cases h2 : β (base + a) <;> cases h3 : β (base + b) <;>
                simp [h1, h2, h3] at hg ⊢
            · simp only [tseitinGateClauses, ha, hb, and_false, ↓reduceIte, List.mem_singleton,
                forall_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                Bool.false_eq_true, Bool.not_eq_true'] at hg
              simp [ha, hb, hg]
            · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_singleton,
                forall_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                Bool.false_eq_true, Bool.not_eq_true'] at hg
              simp [ha, hb, hg]
            · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_singleton,
                forall_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                Bool.false_eq_true, Bool.not_eq_true'] at hg
              simp [ha, hb, hg]
          | orG a b =>
            rw [hgi] at hg
            simp only [GateOp.eval, getD_take_eq]
            by_cases ha : a < i <;> by_cases hb : b < i
            · simp only [tseitinGateClauses, ha, hb, and_self, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Clause.eval,
                List.any_cons, List.any_nil, Bool.or_false, Lit.eval, Bool.false_eq_true] at hg
              simp only [ha, hb, ↓reduceIte, ← ih a ha (by omega), ← ih b hb (by omega)]
              cases h1 : β (base + i) <;> cases h2 : β (base + a) <;> cases h3 : β (base + b) <;>
                simp [h1, h2, h3] at hg ⊢
            · simp only [tseitinGateClauses, ha, hb, and_false, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Clause.eval,
                List.any_cons, List.any_nil, Bool.or_false, Lit.eval, Bool.false_eq_true] at hg
              simp only [ha, hb, ↓reduceIte, ← ih a ha (by omega), Bool.or_false]
              cases h1 : β (base + i) <;> cases h2 : β (base + a) <;> simp [h1, h2] at hg ⊢
            · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Clause.eval,
                List.any_cons, List.any_nil, Bool.or_false, Lit.eval, Bool.false_eq_true] at hg
              simp only [ha, hb, ↓reduceIte, ← ih b hb (by omega), Bool.false_or]
              cases h1 : β (base + i) <;> cases h2 : β (base + b) <;> simp [h1, h2] at hg ⊢
            · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_singleton,
                forall_eq, Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                Bool.false_eq_true, Bool.not_eq_true'] at hg
              simp [ha, hb, hg]
      refine ⟨β, ?_⟩
      simp only [BoolCircuit.eval]
      have hout' : β (base + (C.length - 1)) = true := by
        simpa [Clause.eval, Lit.eval] using
          hout [⟨base + (C.length - 1), true⟩] (List.mem_singleton_self _)
      have hlen := hl94_evalWires_length β C
      rw [getLastD_eq_getD_pred (C.evalWires β) (by omega), hlen, ← hwire (C.length - 1) (by omega),
        hout']
    · rintro ⟨α, hα⟩
      let β : Nat → Bool := fun v =>
        if v < base then α v else (C.evalWires α).getD (v - base) false
      refine ⟨β, ?_⟩
      have hβ_wire : ∀ i : Nat, β (base + i) = (C.evalWires α).getD i false := by
        intro i; simp [β, show ¬(base + i < base) by omega]
      rw [htseitin]
      simp only [CNF.eval, List.all_append, Bool.and_eq_true, List.all_eq_true,
        List.mem_flatMap, List.mem_range]
      refine ⟨?_, ?_⟩
      · rintro cl ⟨i, hi, hcl⟩
        have hget : (C.evalWires α).getD i false =
            (C.getD i (.const false)).eval α ((C.evalWires α).take i) :=
          hl94_evalWires_getD_eq α C i hi
        have hmemC : C.getD i (.const false) ∈ C := by
          simp only [List.getD_eq_getElem?_getD, hi, getElem?_pos, Option.getD_some]
          exact List.getElem_mem hi
        cases hgi : C.getD i (.const false) with
        | const b =>
          rw [hgi] at hcl hget
          cases b with
          | false =>
            simp only [tseitinGateClauses, List.mem_singleton] at hcl
            subst hcl
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              Bool.false_eq_true, ↓reduceIte, hβ_wire, hget, GateOp.eval]; rfl
          | true =>
            simp only [tseitinGateClauses, List.mem_singleton] at hcl
            subst hcl
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              ↓reduceIte, hβ_wire, hget, GateOp.eval]
        | input idx =>
          rw [hgi] at hcl hget hmemC
          have hlt : idx < base := hbase _ hmemC idx rfl
          have hβidx : β idx = α idx := by simp [β, hlt]
          simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with rfl | rfl <;>
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              ↓reduceIte, Bool.false_eq_true, hβ_wire, hβidx, hget, GateOp.eval] <;>
            cases α idx <;> rfl
        | notG a =>
          rw [hgi] at hcl hget
          simp only [GateOp.eval, getD_take_eq] at hget
          by_cases ha : a < i
          · simp only [tseitinGateClauses, ha, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false] at hcl
            simp only [ha, ↓reduceIte] at hget
            rcases hcl with rfl | rfl <;>
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                ↓reduceIte, Bool.false_eq_true, hβ_wire, hget] <;>
              cases (C.evalWires α).getD a false <;> rfl
          · simp only [tseitinGateClauses, ha, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl
            simp only [ha, ↓reduceIte] at hget
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              ↓reduceIte, hβ_wire, hget]; rfl
        | andG a b =>
          rw [hgi] at hcl hget
          simp only [GateOp.eval, getD_take_eq] at hget
          by_cases ha : a < i <;> by_cases hb : b < i
          · simp only [tseitinGateClauses, ha, hb, and_self, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hcl
            simp only [ha, hb, ↓reduceIte] at hget
            rcases hcl with rfl | rfl | rfl <;>
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                ↓reduceIte, Bool.false_eq_true, hβ_wire, hget] <;>
              cases (C.evalWires α).getD a false <;> cases (C.evalWires α).getD b false <;> rfl
          · simp only [tseitinGateClauses, ha, hb, and_false, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl
            simp only [ha, hb, ↓reduceIte, Bool.and_false] at hget
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              Bool.false_eq_true, ↓reduceIte, hβ_wire, hget]; rfl
          · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl
            simp only [ha, hb, ↓reduceIte, Bool.false_and] at hget
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              Bool.false_eq_true, ↓reduceIte, hβ_wire, hget]; rfl
          · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl
            simp only [ha, hb, ↓reduceIte, Bool.false_and] at hget
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              Bool.false_eq_true, ↓reduceIte, hβ_wire, hget]; rfl
        | orG a b =>
          rw [hgi] at hcl hget
          simp only [GateOp.eval, getD_take_eq] at hget
          by_cases ha : a < i <;> by_cases hb : b < i
          · simp only [tseitinGateClauses, ha, hb, and_self, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hcl
            simp only [ha, hb, ↓reduceIte] at hget
            rcases hcl with rfl | rfl | rfl <;>
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                ↓reduceIte, Bool.false_eq_true, hβ_wire, hget] <;>
              cases (C.evalWires α).getD a false <;> cases (C.evalWires α).getD b false <;> rfl
          · simp only [tseitinGateClauses, ha, hb, and_false, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hcl
            simp only [ha, hb, ↓reduceIte, Bool.or_false] at hget
            rcases hcl with rfl | rfl <;>
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                ↓reduceIte, Bool.false_eq_true, hβ_wire, hget] <;>
              cases (C.evalWires α).getD a false <;> rfl
          · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hcl
            simp only [ha, hb, ↓reduceIte, Bool.false_or] at hget
            rcases hcl with rfl | rfl <;>
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
                ↓reduceIte, Bool.false_eq_true, hβ_wire, hget] <;>
              cases (C.evalWires α).getD b false <;> rfl
          · simp only [tseitinGateClauses, ha, hb, false_and, ↓reduceIte, List.mem_singleton] at hcl
            subst hcl
            simp only [ha, hb, ↓reduceIte, Bool.or_false] at hget
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
              Bool.false_eq_true, ↓reduceIte, hβ_wire, hget]; rfl
      · intro cl hcl
        simp only [List.mem_singleton] at hcl
        subst hcl
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, ↓reduceIte,
          hβ_wire]
        have hlen := hl94_evalWires_length α C
        rw [← hlen, ← getLastD_eq_getD_pred (C.evalWires α) (by omega)]
        exact hα

/-- Concrete `WordProg` compiling an encoded `BoolCircuit` word `w` into
`encodeCNF (tseitinCNF (w.length + 1) (decodeCircuit w))`. -/
def tseitinProg : WordProg :=
  let mkLit (vP pP : WordProg) : WordProg := .pair (.unaryLen vP) pP
  let mkClause1 (l1 : WordProg) : WordProg := .consList l1 (.const (encodeWordList []))
  let mkClause2 (l1 l2 : WordProg) : WordProg := .consList l1 (mkClause1 l2)
  let mkClause3 (l1 l2 l3 : WordProg) : WordProg := .consList l1 (mkClause2 l2 l3)
  let mkCNF1 (c1 : WordProg) : WordProg := .consList c1 (.const (encodeWordList []))
  let mkCNF2 (c1 c2 : WordProg) : WordProg := .consList c1 (mkCNF1 c2)
  let mkCNF3 (c1 c2 c3 : WordProg) : WordProg := .consList c1 (mkCNF2 c2 c3)
  -- Context for flatMap: `ctx = w` (original circuit word), item: `iU = unary i`.
  let baseP : WordProg := .app (.unaryLen .fst) (.const [true])
  let iP : WordProg := .snd
  let wiP : WordProg := .app baseP iP
  let gateW : WordProg := .nthList iP .fst
  let tagP : WordProg := .comp .fst gateW
  let bodyP : WordProg := .comp .snd gateW
  let aP : WordProg := .comp .fst bodyP
  let bP : WordProg := .comp .snd bodyP
  let waP : WordProg := .app baseP (.unaryLen aP)
  let wbP : WordProg := .app baseP (.unaryLen bP)
  let wBodyP : WordProg := .app baseP (.unaryLen bodyP)
  let gateClausesProg : WordProg :=
    .ite (.eqW tagP (.const [false, false, false]))
      (.ite bodyP
        (mkCNF1 (mkClause1 (mkLit wiP (.const [true]))))
        (mkCNF1 (mkClause1 (mkLit wiP (.const [false])))))
    (.ite (.eqW tagP (.const [false, false, true]))
      (mkCNF2
        (mkClause2 (mkLit wiP (.const [false])) (mkLit bodyP (.const [true])))
        (mkClause2 (mkLit wiP (.const [true])) (mkLit bodyP (.const [false]))))
    (.ite (.eqW tagP (.const [false, true, false]))
      (.ite (.lenLt bodyP iP)
        (mkCNF2
          (mkClause2 (mkLit wiP (.const [false])) (mkLit wBodyP (.const [false])))
          (mkClause2 (mkLit wiP (.const [true])) (mkLit wBodyP (.const [true]))))
        (mkCNF1 (mkClause1 (mkLit wiP (.const [true])))))
    (.ite (.eqW tagP (.const [false, true, true]))
      (.ite ((WordProg.lenLt aP iP).andB (WordProg.lenLt bP iP))
        (mkCNF3
          (mkClause2 (mkLit wiP (.const [false])) (mkLit waP (.const [true])))
          (mkClause2 (mkLit wiP (.const [false])) (mkLit wbP (.const [true])))
          (mkClause3 (mkLit wiP (.const [true])) (mkLit waP (.const [false]))
            (mkLit wbP (.const [false]))))
        (mkCNF1 (mkClause1 (mkLit wiP (.const [false])))))
    (.ite (.eqW tagP (.const [true, false, false]))
      (.ite ((WordProg.lenLt aP iP).andB (WordProg.lenLt bP iP))
        (mkCNF3
          (mkClause2 (mkLit wiP (.const [true])) (mkLit waP (.const [false])))
          (mkClause2 (mkLit wiP (.const [true])) (mkLit wbP (.const [false])))
          (mkClause3 (mkLit wiP (.const [false])) (mkLit waP (.const [true]))
            (mkLit wbP (.const [true]))))
        (.ite (.lenLt aP iP)
          (mkCNF2
            (mkClause2 (mkLit wiP (.const [false])) (mkLit waP (.const [true])))
            (mkClause2 (mkLit wiP (.const [true])) (mkLit waP (.const [false]))))
          (.ite (.lenLt bP iP)
            (mkCNF2
              (mkClause2 (mkLit wiP (.const [false])) (mkLit wbP (.const [true])))
              (mkClause2 (mkLit wiP (.const [true])) (mkLit wbP (.const [false]))))
            (mkCNF1 (mkClause1 (mkLit wiP (.const [false])))))))
      (mkCNF1 (mkClause1 (mkLit wiP (.const [false]))))))))
  let lenC : WordProg := .lenList .id
  let allGateClauses : WordProg :=
    .comp (.flatMapList gateClausesProg) (.pair .id (.rangeList lenC))
  let outVar : WordProg := .app (.app (.unaryLen .id) (.const [true])) (.subLen lenC (.const [true]))
  let outClause : WordProg := mkCNF1 (mkClause1 (mkLit outVar (.const [true])))
  .ite (.lenLt (.const []) lenC)
    (.appendList allGateClauses outClause)
    (.const (encodeCNF [[]]))

/-- Exact functional correctness of `tseitinProg`: compiles any encoded circuit word `w` into
`encodeCNF (tseitinCNF (w.length + 1) (decodeCircuit w))`. -/
theorem tseitinProg_eval (w : Word) :
    tseitinProg.eval w = encodeCNF (tseitinCNF (w.length + 1) (decodeCircuit w)) := by
  have hget : ∀ i < (decodeWordList w).length,
      decodeGate ((decodeWordList w).getD i []) = (decodeCircuit w).getD i (.const false) := by
    intro i hi
    simp only [decodeCircuit, List.getD_eq_getElem?_getD, List.getElem?_map, hi, getElem?_pos,
      Option.map_some, Option.getD_some]
  cases hC : decodeWordList w with
  | nil =>
    have hdec : decodeCircuit w = [] := by simp [decodeCircuit, hC]
    simp [tseitinProg, WordProg.eval, hC, hdec, tseitinCNF]
  | cons g0 gs =>
    have hdec : decodeCircuit w = decodeGate g0 :: gs.map decodeGate := by
      simp [decodeCircuit, hC]
    simp only [tseitinProg, WordProg.eval, hC, List.length_cons, List.length_nil, unary_length,
      Nat.zero_lt_succ, decide_true, wordToBool_singleton, ↓reduceIte, fstWord_pairWord,
      sndWord_pairWord, decodeWordList_encodeWordList, List.flatMap_map, encodeCNF, tseitinCNF,
      hdec, List.map_append, List.map_flatMap, List.map_cons, List.map_nil]
    congr 1
    congr 1
    · rw [List.length_map]
      apply List.flatMap_congr
      intro i hi
      simp only [List.mem_range] at hi
      have hgi : decodeGate ((g0 :: gs).getD i []) =
          (decodeGate g0 :: gs.map decodeGate).getD i (.const false) := by
        simpa [hC, hdec] using hget i (by rw [hC]; simpa using hi)
      rw [← hgi]
      set gw := (g0 :: gs).getD i []
      simp only [decodeGate]
      have hwi : ((unary w.length ++ [true]) ++ unary i).length = w.length + 1 + i := by
        simp; omega
      have hwa : ((unary w.length ++ [true]) ++ unary (fstWord (sndWord gw)).length).length =
          w.length + 1 + (fstWord (sndWord gw)).length := by simp; omega
      have hwb : ((unary w.length ++ [true]) ++ unary (sndWord (sndWord gw)).length).length =
          w.length + 1 + (sndWord (sndWord gw)).length := by simp; omega
      have hwbod : ((unary w.length ++ [true]) ++ unary (sndWord gw).length).length =
          w.length + 1 + (sndWord gw).length := by simp; omega
      by_cases ht1 : fstWord gw = [false, false, false]
      · simp only [ht1, decide_true, ↓reduceIte]
        cases hwb0 : wordToBool (sndWord gw) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, decodeWordList_encodeWordList,
            tseitinGateClauses, List.map_cons, List.map_nil, encodeClause, encodeLit, hwi]
        | true =>
          simp only [↓reduceIte, decodeWordList_encodeWordList,
            tseitinGateClauses, List.map_cons, List.map_nil, encodeClause, encodeLit, hwi]
      · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases ht2 : fstWord gw = [false, false, true]
        · simp only [ht2, decide_true, ↓reduceIte, decodeWordList_encodeWordList,
            tseitinGateClauses, List.map_cons, List.map_nil, encodeClause, encodeLit, hwi]
        · simp only [ht2, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases ht3 : fstWord gw = [false, true, false]
          · simp only [ht3, decide_true, ↓reduceIte]
            by_cases hlt : (sndWord gw).length < i
            · simp only [hlt, decide_true, ↓reduceIte, decodeWordList_encodeWordList,
                tseitinGateClauses, List.map_cons, List.map_nil, encodeClause, encodeLit,
                hwi, hwbod]
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
                decodeWordList_encodeWordList, tseitinGateClauses, List.map_cons, List.map_nil,
                encodeClause, encodeLit, hwi]
          · simp only [ht3, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases ht4 : fstWord gw = [false, true, true]
            · simp only [ht4, decide_true, ↓reduceIte]
              have hgw : (g0 :: gs)[i]?.getD [] = gw := by
                simp only [gw, List.getD_eq_getElem?_getD]
              by_cases ha : (fstWord (sndWord gw)).length < i <;>
                by_cases hb : (sndWord (sndWord gw)).length < i <;>
                simp [WordProg.andB, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
                  unary_length, hC, hgw, ha, hb, tseitinGateClauses, encodeClause, encodeLit,
                  Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            · simp only [ht4, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases ht5 : fstWord gw = [true, false, false]
              · simp only [ht5, decide_true, ↓reduceIte]
                have hgw : (g0 :: gs)[i]?.getD [] = gw := by
                  simp only [gw, List.getD_eq_getElem?_getD]
                by_cases ha : (fstWord (sndWord gw)).length < i <;>
                  by_cases hb : (sndWord (sndWord gw)).length < i <;>
                  simp [WordProg.andB, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
                    unary_length, hC, hgw, ha, hb, tseitinGateClauses, encodeClause, encodeLit,
                    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              · simp only [ht5, decide_false, Bool.false_eq_true, ↓reduceIte,
                  decodeWordList_encodeWordList, tseitinGateClauses, List.map_cons, List.map_nil,
                  encodeClause, encodeLit, hwi]
    · simp only [encodeClause, encodeLit, unary_length, List.length_append, List.length_singleton,
        List.length_map, List.map_cons, List.map_nil, Nat.add_sub_cancel]

/-- Cook–Levin / Tseitin `NP`-completeness of `cnfSatLang`: every language in `InNP` reduces
via `ReducesM` to `cnfSatLang`. -/
theorem inNP_reducesM_cnfSatLang {L : Lang} (hL : InNP L) : ReducesM L cnfSatLang := by
  obtain ⟨gen, _, _, hgen⟩ := hL
  let f : WordProg := .comp tseitinProg gen
  obtain ⟨Tf, hTf⟩ := f.exists_clock
  refine ⟨f, Tf, fun w => (hTf w).1, fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hgen w]
  simp only [f, WordProg.eval, tseitinProg_eval, cnfSatLang_iff, decodeCNF_encodeCNF]
  have hbase : ∀ g ∈ decodeCircuit (gen.eval w), ∀ idx, g = .input idx →
      idx < (gen.eval w).length + 1 := by
    intro g hg idx hgi
    simp only [decodeCircuit, List.mem_map] at hg
    obtain ⟨gw, hgw, hgdef⟩ := hg
    rw [hgi] at hgdef
    have hgw_len := mem_decodeWordList_length_le hgw
    have hidx_le : idx ≤ gw.length := by
      unfold decodeGate at hgdef
      dsimp only at hgdef
      split_ifs at hgdef
      all_goals cases hgdef
      exact sndWord_length_le gw
    omega
  exact (tseitinCNF_sat_iff hbase).symm

/-- Direct `P = NP` reduction from `cnfSatLang`: if `cnfSatLang ∈ InP`, then every `L ∈ InNP`
lies in `InP`. -/
theorem inP_cnfSatLang_implies_P_eq_NP (hSat : InP cnfSatLang) : ∀ L : Lang, InNP L → InP L :=
  fun _ hL => inP_of_reducesM (inNP_reducesM_cnfSatLang hL) hSat

/-- Monotone lexicographic left-set language `Left(φ, w)` (`strict = false`) and strict
left-set `StrictLeft(φ, w)` (`strict = true`) on paired inputs `pairWord (encodeCNF φ) w`. -/
def leftSatLang (strict : Bool) (z : Word) : Bool :=
  let φ := decodeCNF (fstWord z)
  let w := sndWord z
  (List.range (2 ^ w.length)).any fun a =>
    let α := natToWordMSB w.length a
    decide (φ.varBound ≤ w.length) && lexCmp strict w α && φ.evalWord α

/-- Characterization of `leftSatLang strict (pairWord (encodeCNF φ) w)` in terms of `toNatMSB`. -/
theorem leftSatLang_iff (strict : Bool) (φ : CNF) (w : Word) (hb : φ.varBound ≤ w.length) :
    leftSatLang strict (pairWord (encodeCNF φ) w) = true ↔
      ∃ α : Word, α.length = w.length ∧
        (if strict then toNatMSB w < toNatMSB α else toNatMSB w ≤ toNatMSB α) ∧
        φ.evalWord α = true := by
  simp only [leftSatLang, fstWord_pairWord, sndWord_pairWord, decodeCNF_encodeCNF,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hb, true_and]
  constructor
  · rintro ⟨a, _, hcmp, hev⟩
    refine ⟨natToWordMSB w.length a, natToWordMSB_length _ _, ?_, hev⟩
    have hlen : w.length = (natToWordMSB w.length a).length := (natToWordMSB_length _ _).symm
    cases strict
    · simpa [lexCmp] using (lexLe_iff_toNatMSB_le hlen).mp hcmp
    · simpa [lexCmp] using (lexLt_iff_toNatMSB_lt hlen).mp hcmp
  · rintro ⟨α, hα, hcmp, hev⟩
    refine ⟨toNatMSB α, hα ▸ toNatMSB_lt_pow α, ?_, ?_⟩
    · have hnw : natToWordMSB w.length (toNatMSB α) = α := by
        rw [← hα]; exact natToWordMSB_toNatMSB α
      rw [hnw]
      cases strict
      · simpa [lexCmp] using (lexLe_iff_toNatMSB_le hα.symm).mpr hcmp
      · simpa [lexCmp] using (lexLt_iff_toNatMSB_lt hα.symm).mpr hcmp
    · have hnw : natToWordMSB w.length (toNatMSB α) = α := by
        rw [← hα]; exact natToWordMSB_toNatMSB α
      rwa [hnw]

/-- Direct `O(|w|)`-clause `CNF` encoding of `lexCmp strict w α` using auxiliary variables
`w.length, …, 2 * w.length`. -/
def lexCNF (strict : Bool) (w : Word) : CNF :=
  let n := w.length
  [[⟨n, true⟩], [⟨n + n, !strict⟩]] ++
    (List.range n).flatMap fun i =>
      if w.getD i false then
        [[⟨n + i, false⟩, ⟨i, true⟩], [⟨n + i, false⟩, ⟨n + i + 1, true⟩]]
      else
        [[⟨n + i, false⟩, ⟨i, true⟩, ⟨n + i + 1, true⟩]]

private theorem lexCmp_drop_step (strict : Bool) (w α : Word) (i : Nat)
    (hlen : w.length = α.length) (hi : i < w.length) :
    lexCmp strict (w.drop i) (α.drop i) =
      if w.getD i false then α.getD i false && lexCmp strict (w.drop (i + 1)) (α.drop (i + 1))
      else α.getD i false || lexCmp strict (w.drop (i + 1)) (α.drop (i + 1)) := by
  have hiα : i < α.length := hlen ▸ hi
  have hw : w.drop i = w[i]'hi :: w.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hα : α.drop i = α[i]'hiα :: α.drop (i + 1) := List.drop_eq_getElem_cons hiα
  have hgw : w.getD i false = w[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
  have hgα : α.getD i false = α[i]'hiα := by simp [List.getD_eq_getElem?_getD, hiα]
  rw [hw, hα, hgw, hgα]
  cases strict <;> cases w[i]'hi <;> cases α[i]'hiα <;> simp [lexCmp, lexLe, lexLt]

/-- Exact equisatisfiability of `φ ++ lexCNF strict w` whenever `φ.varBound ≤ w.length`. -/
theorem lexCNF_sat_iff {strict : Bool} {φ : CNF} {w : Word} (hb : φ.varBound ≤ w.length) :
    (φ ++ lexCNF strict w).sat ↔
      ∃ α : Word, α.length = w.length ∧ lexCmp strict w α = true ∧ φ.evalWord α = true := by
  set n := w.length
  constructor
  · rintro ⟨β, hβ⟩
    simp only [CNF.eval, List.all_append, Bool.and_eq_true, lexCNF, List.all_cons, List.all_nil,
      List.all_eq_true, List.mem_flatMap, List.mem_range] at hβ
    obtain ⟨hφβ, ⟨⟨hge0, hgen, _⟩, hsteps⟩⟩ := hβ
    have hge0' : β n = true := by simpa [Clause.eval, Lit.eval] using hge0
    have hgen' : β (n + n) = !strict := by
      cases strict <;> simpa [Clause.eval, Lit.eval] using hgen
    let α : Word := List.ofFn (fun i : Fin n => β i.val)
    have hα_len : α.length = n := by simp [α]
    have hα_get : ∀ i < n, α.getD i false = β i := by
      intro i hi; simp [α, List.getD_eq_getElem?_getD, hi]
    have hdown : ∀ k ≤ n, β (n + (n - k)) = true →
        lexCmp strict (w.drop (n - k)) (α.drop (n - k)) = true := by
      intro k
      induction k with
      | zero =>
        intro _ hbn
        simp only [Nat.sub_zero] at hbn ⊢
        rw [List.drop_of_length_le (Nat.le_refl n), List.drop_of_length_le (by omega)]
        cases strict
        · rfl
        · simp [hgen'] at hbn
      | succ k ih =>
        intro hk hbi
        set i := n - (k + 1)
        have hi : i < n := by omega
        have hi1 : i + 1 = n - k := by omega
        rw [lexCmp_drop_step strict w α i hα_len.symm hi, hi1, hα_get i hi]
        cases hwi : w.getD i false with
        | true =>
          have hc1 := hsteps [⟨w.length + i, false⟩, ⟨i, true⟩]
            ⟨i, hi, by simp only [hwi, ↓reduceIte, List.mem_cons, true_or]⟩
          have hc2 := hsteps [⟨w.length + i, false⟩, ⟨w.length + i + 1, true⟩]
            ⟨i, hi, by simp only [hwi, ↓reduceIte, List.mem_cons, or_true, true_or]⟩
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            Bool.false_eq_true, ↓reduceIte] at hc1 hc2
          have hbi' : β (w.length + i) = true := hbi
          rw [hbi'] at hc1 hc2
          simp only [Bool.not_true, Bool.false_or] at hc1 hc2
          have hih := ih (by omega) (by rw [← hi1, ← Nat.add_assoc]; exact hc2)
          simp [hc1, hih]
        | false =>
          have hc := hsteps [⟨w.length + i, false⟩, ⟨i, true⟩, ⟨w.length + i + 1, true⟩]
            ⟨i, hi, by simp only [hwi, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]⟩
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            Bool.false_eq_true, ↓reduceIte] at hc
          have hbi' : β (w.length + i) = true := hbi
          rw [hbi'] at hc
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hc
          rcases hc with hbit | hnext
          · simp [hbit]
          · have hih := ih (by omega) (by rw [← hi1, ← Nat.add_assoc]; exact hnext)
            simp [hih]
    refine ⟨α, hα_len, ?_, ?_⟩
    · have h0 := hdown n (Nat.le_refl n) (by simpa using hge0')
      simpa using h0
    · rw [CNF.evalWord]
      have hcongr : φ.eval (fun i => α.getD i false) = φ.eval β := by
        apply CNF.eval_congr_lt
        intro v hv
        exact hα_get v (Nat.lt_of_lt_of_le hv hb)
      rw [hcongr]
      simpa [CNF.eval] using hφβ
  · rintro ⟨α, hα_len, hcmp, hφ⟩
    let β : Nat → Bool := fun v =>
      if v < w.length then α.getD v false
      else lexCmp strict (w.drop (v - w.length)) (α.drop (v - w.length))
    refine ⟨β, ?_⟩
    have hβ_lt : ∀ v < w.length, β v = α.getD v false := fun v hv => by simp [β, hv]
    have hβ_ge : ∀ i : Nat, β (w.length + i) = lexCmp strict (w.drop i) (α.drop i) := fun i => by
      simp [β, show ¬(w.length + i < w.length) by omega]
    simp only [CNF.eval, List.all_append, Bool.and_eq_true, lexCNF, List.all_cons, List.all_nil,
      Bool.and_true]
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have hcongr : φ.eval β = φ.eval (fun i => α.getD i false) :=
        CNF.eval_congr_lt fun v hv => hβ_lt v (Nat.lt_of_lt_of_le hv hb)
      exact hcongr.trans hφ
    · have h0 := hβ_ge 0
      simp only [Nat.add_zero, List.drop_zero] at h0
      simpa [Clause.eval, Lit.eval, h0] using hcmp
    · have hdn : w.drop w.length = [] := List.drop_of_length_le (Nat.le_refl w.length)
      have hdα : α.drop w.length = [] := List.drop_of_length_le (by omega)
      cases strict <;>
        simp [Clause.eval, Lit.eval, hβ_ge w.length, hdn, hdα, lexCmp, lexLe, lexLt]
    · simp only [List.all_eq_true, List.mem_flatMap, List.mem_range]
      rintro cl ⟨i, hi, hcl⟩
      have hstep := lexCmp_drop_step strict w α i hα_len.symm hi
      cases hwi : w.getD i false with
      | true =>
        simp only [hwi, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hcl hstep
        rcases hcl with rfl | rfl
        · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            Bool.false_eq_true, ↓reduceIte, hβ_ge i, hβ_lt i hi, hstep]
          cases α.getD i false <;> simp
        · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
            Bool.false_eq_true, ↓reduceIte, hβ_ge i,
            show w.length + i + 1 = w.length + (i + 1) by omega, hβ_ge (i + 1), hstep]
          cases α.getD i false <;> cases lexCmp strict (w.drop (i + 1)) (α.drop (i + 1)) <;> simp
      | false =>
        simp only [hwi, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hcl hstep
        subst hcl
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
          Bool.false_eq_true, ↓reduceIte, hβ_ge i, hβ_lt i hi,
          show w.length + i + 1 = w.length + (i + 1) by omega, hβ_ge (i + 1), hstep]
        cases α.getD i false <;> cases lexCmp strict (w.drop (i + 1)) (α.drop (i + 1)) <;> simp

/-- Explicit `WordProg` reducing `leftSatLang strict` via `ReducesM` to `cnfSatLang`. -/
def leftToCNFProg (strict : Bool) : WordProg :=
  let mkLit (vP pP : WordProg) : WordProg := .pair (.unaryLen vP) pP
  let mkClause1 (l1 : WordProg) : WordProg := .consList l1 (.const (encodeWordList []))
  let mkClause2 (l1 l2 : WordProg) : WordProg := .consList l1 (mkClause1 l2)
  let mkClause3 (l1 l2 l3 : WordProg) : WordProg := .consList l1 (mkClause2 l2 l3)
  let mkCNF1 (c1 : WordProg) : WordProg := .consList c1 (.const (encodeWordList []))
  let mkCNF2 (c1 c2 : WordProg) : WordProg := .consList c1 (mkCNF1 c2)
  -- Check `varBound ≤ |w|`: no literal in `decodeCNF (fstWord z)` has `|w| ≤ l.var`,
  -- i.e. `!anyList (anyList (¬lenLt (fst lit) w))`.
  let litBad : WordProg := (WordProg.lenLt (.comp .fst .snd) .fst).notB
  let clauseBad : WordProg := .anyList litBad
  let anyVarTooBig : WordProg := .anyList clauseBad
  -- Step clauses for index `iP = snd` given context `w = fst`:
  let nP : WordProg := .unaryLen .fst
  let iP : WordProg := .snd
  let niP : WordProg := .app nP iP
  let ni1P : WordProg := .app niP (.const [true])
  let stepClauses : WordProg :=
    .ite (.bitAt .fst iP)
      (mkCNF2
        (mkClause2 (mkLit niP (.const [false])) (mkLit iP (.const [true])))
        (mkClause2 (mkLit niP (.const [false])) (mkLit ni1P (.const [true]))))
      (mkCNF1 (mkClause3 (mkLit niP (.const [false])) (mkLit iP (.const [true]))
        (mkLit ni1P (.const [true]))))
  let wP : WordProg := .snd
  let nTop : WordProg := .unaryLen wP
  let headerClauses : WordProg :=
    mkCNF2
      (mkClause1 (mkLit nTop (.const [true])))
      (mkClause1 (mkLit (.app nTop nTop) (.const [!strict])))
  let bodyClauses : WordProg :=
    .comp (.flatMapList stepClauses) (.pair wP (.rangeList nTop))
  let fullCNF : WordProg := .appendList .fst (.appendList headerClauses bodyClauses)
  .ite (.comp anyVarTooBig (.pair wP .fst))
    (.const (encodeCNF [[]]))
    fullCNF

/-- Direct polynomial-time many-one reduction `leftSatLang strict ≤_m^p cnfSatLang`. -/
theorem leftSatLang_reducesM_cnfSatLang (strict : Bool) :
    ReducesM (leftSatLang strict) cnfSatLang := by
  obtain ⟨T, hT⟩ := (leftToCNFProg strict).exists_clock
  refine ⟨leftToCNFProg strict, T, fun z => (hT z).1, fun z => ?_⟩
  let φ := decodeCNF (fstWord z)
  let w := sndWord z
  let condP : WordProg :=
    WordProg.anyList (WordProg.anyList (WordProg.lenLt (.comp .fst .snd) .fst).notB)
  have hbad : wordToBool (condP.eval (pairWord (sndWord z) (fstWord z))) =
      !(decide (φ.varBound ≤ w.length)) := by
    have hvar : (∀ c ∈ φ, ∀ l ∈ c, l.var < w.length) ↔ φ.varBound ≤ w.length := by
      constructor
      · suffices ∀ (ψ : CNF), (∀ c ∈ ψ, ∀ l ∈ c, l.var < w.length) → ψ.varBound ≤ w.length from
          this φ
        intro ψ hall
        induction ψ with
        | nil => simp [CNF.varBound]
        | cons c cs ih =>
          simp only [CNF.varBound]
          have h1 : Clause.varBound c ≤ w.length := by
            suffices ∀ (cl : Clause), (∀ l ∈ cl, l.var < w.length) → Clause.varBound cl ≤ w.length from
              this c (hall c (List.mem_cons_self ..))
            intro cl hc
            induction cl with
            | nil => simp [Clause.varBound]
            | cons l ls ihl =>
              simp only [Clause.varBound]
              have hl := hc l (List.mem_cons_self ..)
              have hls := ihl (fun l' hl' => hc l' (List.mem_cons_of_mem l hl'))
              omega
          have h2 := ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
          omega
      · intro hle c hc l hl
        exact Nat.lt_of_lt_of_le (CNF.lt_varBound hc hl) hle
    apply Bool.eq_iff_iff.mpr
    simp only [condP, WordProg.eval, WordProg.notB, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← hvar]
    push Not
    constructor
    · rintro ⟨cw, hcw, lw, hlw, hnot⟩
      refine ⟨decodeClause cw, ?_, decodeLit lw, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨cw, hcw, rfl⟩
      · exact List.mem_map.mpr ⟨lw, hlw, rfl⟩
      · by_cases hlt : (fstWord lw).length < (sndWord z).length
        · simp [hlt] at hnot
        · simp only [decodeLit, w]; omega
    · rintro ⟨c, hc, l, hl, hge⟩
      simp only [φ, decodeCNF, List.mem_map] at hc
      obtain ⟨cw, hcw, rfl⟩ := hc
      simp only [decodeClause, List.mem_map] at hl
      obtain ⟨lw, hlw, rfl⟩ := hl
      refine ⟨cw, hcw, lw, hlw, ?_⟩
      have hnot : ¬((fstWord lw).length < (sndWord z).length) := by
        simp only [decodeLit, w] at hge; omega
      simp [hnot]
  have hite : ∀ (c : Bool), wordToBool (condP.eval (pairWord (sndWord z) (fstWord z))) = c →
      decodeCNF ((leftToCNFProg strict).eval z) =
        if c then [[]] else φ ++ lexCNF strict w := by
    intro c hc
    have htop : (leftToCNFProg strict).eval z =
        if wordToBool (condP.eval (pairWord (sndWord z) (fstWord z))) = true then
          encodeCNF [[]]
        else
          encodeWordList (decodeWordList (fstWord z) ++
            encodeWordList [pairWord (unary (sndWord z).length) [true]] ::
            encodeWordList [pairWord (unary ((sndWord z).length + (sndWord z).length)) [!strict]] ::
            (List.range (sndWord z).length).flatMap fun i =>
              if (sndWord z).getD i false then
                [encodeWordList [pairWord (unary ((sndWord z).length + i)) [false],
                    pairWord (unary i) [true]],
                 encodeWordList [pairWord (unary ((sndWord z).length + i)) [false],
                    pairWord (unary ((sndWord z).length + i + 1)) [true]]]
              else
                [encodeWordList [pairWord (unary ((sndWord z).length + i)) [false],
                    pairWord (unary i) [true],
                    pairWord (unary ((sndWord z).length + i + 1)) [true]]]) := by
      unfold leftToCNFProg
      dsimp only
      change (if wordToBool (condP.eval (pairWord (sndWord z) (fstWord z))) = true then _ else _) = _
      split_ifs
      · rfl
      · simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
          unary_length, List.flatMap_map, List.cons_append, List.nil_append, List.length_append,
          List.length_singleton]
        congr 1; congr 1; congr 1; congr 1
        apply List.flatMap_congr
        intro i _
        cases hwi : (sndWord z).getD i false <;> simp
    rw [htop, hc]
    cases c with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, decodeCNF, decodeWordList_encodeWordList,
        List.map_append, List.map_cons, lexCNF, w, φ]
      congr 1
      congr 1
      · simp [decodeClause, decodeLit]
      · congr 1
        · simp [decodeClause, decodeLit]
        · rw [List.map_flatMap]
          apply List.flatMap_congr
          intro i _
          cases hwi : (sndWord z).getD i false <;> simp [decodeClause, decodeLit]
  by_cases hvb : φ.varBound ≤ w.length
  · have hbad_f : wordToBool (condP.eval (pairWord (sndWord z) (fstWord z))) = false := by
      rw [hbad]; simp [hvb]
    have heval : decodeCNF ((leftToCNFProg strict).eval z) = φ ++ lexCNF strict w :=
      hite false hbad_f
    apply Bool.eq_iff_iff.mpr
    rw [cnfSatLang_iff, heval, lexCNF_sat_iff hvb]
    simp only [leftSatLang, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨a, _, ⟨_, hcmp⟩, hev⟩
      exact ⟨natToWordMSB w.length a, natToWordMSB_length _ _, hcmp, hev⟩
    · rintro ⟨α, hα, hcmp, hev⟩
      refine ⟨toNatMSB α, hα ▸ toNatMSB_lt_pow α, ⟨hvb, ?_⟩, ?_⟩
      · have hnw : natToWordMSB w.length (toNatMSB α) = α := by
          rw [← hα]; exact natToWordMSB_toNatMSB α
        simpa [w, hnw] using hcmp
      · have hnw : natToWordMSB w.length (toNatMSB α) = α := by
          rw [← hα]; exact natToWordMSB_toNatMSB α
        simpa [φ, w, hnw] using hev
  · have hbad_t : wordToBool (condP.eval (pairWord (sndWord z) (fstWord z))) = true := by
      rw [hbad]; simp [hvb]
    have hleft_f : leftSatLang strict z = false := by
      simp [leftSatLang, φ, w, hvb]
    have hcnf_f : cnfSatLang ((leftToCNFProg strict).eval z) = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq, cnfSatLang_iff, hite true hbad_t]
      simp only [↓reduceIte, CNF.sat, CNF.eval, Clause.eval, List.all_cons, List.all_nil,
        List.any_nil, Bool.and_true, Bool.false_eq_true, exists_false, not_false_eq_true]
    rw [hleft_f, hcnf_f]

end PNP.HL94
