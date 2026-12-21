/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KarkkainenKN17UpperBoundTheorem

/-!
# Lower-Bound Family `s_k`, Theorem 22, Negative Controls, and Unified Atlas

This module completes the formalization of:
- Juha Karkkainen, Dominik Kempa, Yuto Nakashima, Simon J. Puglisi, and Arseny M. Shur,
  *"On the Size of Lempel-Ziv and Lyndon Factorizations"*,
  *STACS 2017*, LIPIcs Vol. 66, Article 45 (`doi:10.4230/LIPIcs.STACS.2017.45`,
  `arXiv:1611.08898v1`).

## Contents

1. **Binary Alphabet and Block Family `B_0..B_k`, `s_k` (Section 1):**
   - `BinChar` (`a < b`), `AlphabetOrder BinChar`, `aPow`, `lowerBlock`, `lowerPrefix`,
     `lowerWord` (`s_k = B_0 ... B_k a`), and the `b`-delimited run encoding `encodeRuns`.
2. **Exact Lyndon Factorization of `s_k` (Section 2, Eq. (5)):**
   - `lowerLyndonRuns`, `lowerLyndonRuns_spec` (`IsLyndonRuns (lowerWord k) (lowerLyndonRuns k)`),
     and `lowerLyndonRuns_length` (`2 * m_k = k^2 + k + 4`).
3. **Run-Encoded Factor Exclusion and LZ77 Extension (Section 3):**
   - Unified factor-exclusion lemmas (`not_occursIn_aPow_of_all_lt`, `occursIn_b_encodeRuns_aPow`),
     run-pair/triple exclusion on `prefixRunLens (m - 1) ++ blockRunPrefix m j`, and the generic
     prefix-extension theorem `isLZ77No_append`.
4. **Exact Non-Overlapping LZ77 Factorization of `s_k` and Theorem 22 (Section 4, Eq. (6)):**
   - `lowerLZ77`, explicit non-overlapping occurrence of `a b a^{k-1} b a^k b a` at the
     `B_{k-1}/B_k` boundary (`lastStep_occurs_at_block_boundary`), `lowerLZ77_spec` (`k >= 2`),
     and `thm22_lower_bound` (`2 * m_k = k^2 + k + 4`, `2 * z_k = k^2 - k + 8`,
     `m_k - z_k = k - 2`, and pure-`Nat` `Theta(sqrt(z_k))` bounds).
5. **Negative Controls (`NC1..NC4`) and Unified Atlas (Section 5):**
   - `NC1`: empty string `s = []` (`m = 0, z = 0`, strict `m < 2z` fails),
   - `NC2`: small parameters `k = 0, 1` (`2 * z_k != k^2 - k + 8`),
   - `NC3`: concrete witness `s_3` (`m_3 = 8 > 7 = z_3`),
   - `NC4`: self-overlapping LZ77 (`IsLZ77Ov`) on `"abaabaa"` has zero phrase boundaries inside
     tandem associated interval `(4, 7)`, proving non-overlappingness is required for Lemma 11,
   - `KarkkainenKN17Atlas` and `karkkainenKN17_atlas` bundling Theorems 1 and 22 with `NC1..NC4`.
-/

set_option autoImplicit false

namespace PNP.KarkkainenKN17LyndonLZSizeAtlas

open PNP.KarkkainenKN17LyndonLZFoundationsCore
open PNP.KarkkainenKN17DomainsAndGroupsCore
open PNP.KarkkainenKN17UpperBoundTheorem

/-! ## Section 1: Binary Alphabet and Lower-Bound Word Family `B_0..B_k`, `s_k` -/

/-- Binary alphabet `{a, b}` ordered by `a < b`. -/
inductive BinChar where | a | b deriving DecidableEq

/-- Strict linear order instance on `BinChar` with `BinChar.a < BinChar.b`. -/
instance instAlphabetOrderBinChar : AlphabetOrder BinChar where
  ltBool x y := match x, y with | BinChar.a, BinChar.b => true | _, _ => false
  lt_irrefl x := by cases x <;> rfl
  lt_trans x y z h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all
  lt_trichotomy x y := by
    cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- Power `a^n` over `BinChar`. -/
def aPow (n : Nat) : List BinChar := List.replicate n BinChar.a

/-- Length of `aPow n`. -/
theorem aPow_length (n : Nat) : (aPow n).length = n := by simp [aPow]

/-- Additive law `a^{p+q} = a^p ++ a^q`. -/
theorem aPow_add (p q : Nat) : aPow (p + q) = aPow p ++ aPow q := by
  induction p with
  | zero => simp [aPow]
  | succ p ih =>
    unfold aPow at ih |-
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Right-step identity `a^{n+1} = a^n ++ [a]`. -/
theorem aPow_succ_right (n : Nat) : aPow (n + 1) = aPow n ++ [BinChar.a] := by
  simpa [aPow] using aPow_add n 1

/-- Left-step identity `a^{n+1} = a :: a^n`. -/
theorem aPow_succ_left (n : Nat) : aPow (n + 1) = BinChar.a :: aPow n := rfl

/-- Lexicographic comparison between `a^p b u` and `a^q b v` whenever `q < p`. -/
theorem lexLt_aPow_b {p q : Nat} (u v : List BinChar) (h : q < p) :
    lexLt (aPow p ++ BinChar.b :: u) (aPow q ++ BinChar.b :: v) := by
  induction q generalizing p with
  | zero =>
    cases p with
    | zero => omega
    | succ p' => exact Or.inl (show alphaLt BinChar.a BinChar.b from rfl)
  | succ q' ih =>
    cases p with
    | zero => omega
    | succ p' => exact Or.inr (And.intro rfl (ih (by omega)))

/-- Explicit Lyndon factors of block `B_i`: `B_0 = [b]`, and for `i >= 1`,
`a^i b a^1 b, ..., a^i b a^{i-1} b, a^i b` (Eq. (5)). -/
def blockFactors : Nat -> List (List BinChar)
  | 0 => [[BinChar.b]]
  | i + 1 =>
    let m := i + 1
    ((List.range i).map (fun t => aPow m ++ [BinChar.b] ++ aPow (t + 1) ++ [BinChar.b])) ++
      [aPow m ++ [BinChar.b]]

/-- Block `B_i` of the lower-bound family. -/
def lowerBlock (i : Nat) : List BinChar := (blockFactors i).flatten

/-- Concatenation `B_0 ... B_k` of the first `k + 1` blocks. -/
def lowerPrefix : Nat -> List BinChar
  | 0 => lowerBlock 0
  | k + 1 => lowerPrefix k ++ lowerBlock (k + 1)

/-- Lower-bound family word `s_k = B_0 ... B_k a`. -/
def lowerWord (k : Nat) : List BinChar := lowerPrefix k ++ [BinChar.a]

/-- Concrete check of `s_3 = (b)(ab)(a^2baba^2b)(a^3baba^3ba^2ba^3b)(a)`. -/
theorem lowerWord_three_eq :
    lowerWord 3 =
      [BinChar.b, BinChar.a, BinChar.b,
       BinChar.a, BinChar.a, BinChar.b, BinChar.a, BinChar.b, BinChar.a, BinChar.a, BinChar.b,
       BinChar.a, BinChar.a, BinChar.a, BinChar.b, BinChar.a, BinChar.b,
       BinChar.a, BinChar.a, BinChar.a, BinChar.b, BinChar.a, BinChar.a, BinChar.b,
       BinChar.a, BinChar.a, BinChar.a, BinChar.b, BinChar.a] := rfl

/-- Encode a list `L` of `a`-run lengths into `(a^{r_0} b)(a^{r_1} b)...`. -/
def encodeRuns (L : List Nat) : List BinChar :=
  (L.map (fun r => aPow r ++ [BinChar.b])).flatten

/-- `encodeRuns` distributes over list append. -/
theorem encodeRuns_append (L1 L2 : List Nat) :
    encodeRuns (L1 ++ L2) = encodeRuns L1 ++ encodeRuns L2 := by
  simp [encodeRuns]

/-- First `j` pairs `[m, 1, m, 2, ..., m, j]` of `a`-run lengths inside block `B_m`. -/
def blockRunPrefix (m j : Nat) : List Nat :=
  ((List.range j).map (fun t => [m, t + 1])).flatten

/-- Full list of `a`-run lengths in block `B_i`. -/
def blockRunLens : Nat -> List Nat
  | 0 => []
  | i + 1 => blockRunPrefix (i + 1) i ++ [i + 1]

/-- Full list of `a`-run lengths after the initial `b` in `B_0 ... B_k`. -/
def prefixRunLens : Nat -> List Nat
  | 0 => []
  | k + 1 => prefixRunLens k ++ blockRunLens (k + 1)

/-- `encodeRuns (blockRunPrefix m j)` equals the first `j` factors of `B_m`. -/
theorem encodeRuns_blockRunPrefix (m j : Nat) :
    encodeRuns (blockRunPrefix m j) =
      ((List.range j).map (fun t => aPow m ++ [BinChar.b] ++ aPow (t + 1) ++ [BinChar.b])).flatten := by
  induction j with
  | zero => simp [encodeRuns, blockRunPrefix]
  | succ j ih =>
    unfold blockRunPrefix at ih |-
    rw [List.range_succ, List.map_append, List.flatten_append, encodeRuns_append, ih,
      List.map_append, List.flatten_append]
    simp [encodeRuns, List.append_assoc]

/-- `encodeRuns (blockRunLens (i + 1))` equals `lowerBlock (i + 1)`. -/
theorem encodeRuns_blockRunLens_succ (i : Nat) :
    encodeRuns (blockRunLens (i + 1)) = lowerBlock (i + 1) := by
  unfold blockRunLens lowerBlock blockFactors
  rw [encodeRuns_append, encodeRuns_blockRunPrefix, List.flatten_append]
  simp [encodeRuns]

/-- Canonical run-encoded form of `lowerPrefix k`. -/
theorem lowerPrefix_eq_encodeRuns (k : Nat) :
    lowerPrefix k = BinChar.b :: encodeRuns (prefixRunLens k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold lowerPrefix prefixRunLens
    rw [ih, encodeRuns_append, encodeRuns_blockRunLens_succ, List.cons_append]

/-- Canonical run-encoded form of `lowerWord k`. -/
theorem lowerWord_eq_encodeRuns (k : Nat) :
    lowerWord k = BinChar.b :: encodeRuns (prefixRunLens k) ++ aPow 1 := by
  unfold lowerWord
  rw [lowerPrefix_eq_encodeRuns, aPow, List.replicate_one, List.cons_append]

/-! ## Section 2: Exact Lyndon Factorization of `s_k` (Eq. (5)) -/

/-- List of Lyndon factors of `B_0 ... B_k`. -/
def lowerPrefixFactors : Nat -> List (List BinChar)
  | 0 => blockFactors 0
  | k + 1 => lowerPrefixFactors k ++ blockFactors (k + 1)

/-- Full list of Lyndon factor words of `s_k`. -/
def lowerLyndonWords (k : Nat) : List (List BinChar) :=
  lowerPrefixFactors k ++ [[BinChar.a]]

/-- Explicit grouped Lyndon runs of `s_k` (every exponent is `1`). -/
def lowerLyndonRuns (k : Nat) : List (LyndonRun BinChar) :=
  (lowerLyndonWords k).map (fun w => { word := w, exp := 1 })

/-- Every word `a^i b` (`i >= 0`) is a Lyndon word. -/
theorem isLyndon_aPow_b (i : Nat) : IsLyndon (aPow i ++ [BinChar.b]) := by
  refine And.intro (fun h => by have := congrArg List.length h; simp [aPow] at this) ?_
  intro u v hu hv huv
  have hlen := congrArg List.length huv
  rw [List.length_append, List.length_append, aPow_length] at hlen
  have hul : 1 <= u.length := by cases u with | nil => exact False.elim (hu rfl) | cons _ _ => simp
  have hvl : 1 <= v.length := by cases v with | nil => exact False.elim (hv rfl) | cons _ _ => simp
  have hu_le : u.length <= i := by simp at hlen; omega
  have hv_eq : v = (aPow i ++ [BinChar.b]).drop u.length := by
    have h := congrArg (List.drop u.length) huv; rwa [List.drop_left] at h
  have hdrop : (aPow i ++ [BinChar.b]).drop u.length = aPow (i - u.length) ++ [BinChar.b] := by
    rw [List.drop_append_of_le_length (by rw [aPow_length]; exact hu_le)]
    congr 1; simp [aPow]
  rw [hv_eq, hdrop]
  exact lexLt_aPow_b [] [] (by omega)

/-- Every word `a^i b a^r b` with `r < i` is a Lyndon word. -/
theorem isLyndon_aPow_b_aPow_b {i r : Nat} (hri : r < i) :
    IsLyndon (aPow i ++ [BinChar.b] ++ aPow r ++ [BinChar.b]) := by
  have heq : aPow i ++ [BinChar.b] ++ aPow r ++ [BinChar.b] =
      (aPow i ++ [BinChar.b]) ++ (aPow r ++ [BinChar.b]) := by simp [List.append_assoc]
  rw [heq]
  exact isLyndon_append_of_lexLt (isLyndon_aPow_b i) (isLyndon_aPow_b r) (lexLt_aPow_b [] [] hri)

/-- Every word in `blockFactors i` is a Lyndon word. -/
theorem blockFactors_all_lyndon (i : Nat) :
    forall w, Membership.mem (blockFactors i) w -> IsLyndon w := by
  cases i with
  | zero => intro w hw; simp [blockFactors] at hw; subst hw; exact isLyndon_singleton BinChar.b
  | succ i' =>
    intro w hw; unfold blockFactors at hw
    cases List.mem_append.mp hw with
    | inl hmem =>
      cases List.mem_map.mp hmem with
      | intro t ht =>
        have htlt : t < i' := List.mem_range.mp ht.1
        rw [<- ht.2]; exact isLyndon_aPow_b_aPow_b (by omega)
    | inr hmem => simp at hmem; subst hmem; exact isLyndon_aPow_b (i' + 1)

/-- Strictly decreasing predicate on a list of words. -/
def IsStrictDecWords : List (List BinChar) -> Prop
  | [] => True
  | [_] => True
  | w1 :: w2 :: rest => lexLt w2 w1 /\ IsStrictDecWords (w2 :: rest)

/-- Appending two strictly decreasing word lists preserves strict decrease across the boundary. -/
theorem isStrictDecWords_append {xs ys : List (List BinChar)} {xlast yhead : List BinChar}
    (hx : IsStrictDecWords xs) (hy : IsStrictDecWords ys)
    (hlast : xs.getLast? = some xlast) (hhead : ys.head? = some yhead)
    (hcmp : lexLt yhead xlast) : IsStrictDecWords (xs ++ ys) := by
  induction xs with
  | nil => cases hlast
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      cases ys with
      | nil => cases hhead
      | cons y ys' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        exact And.intro hcmp hy
    | cons x2 ws =>
      exact And.intro hx.1 (ih hx.2 (by simpa [List.getLast?_cons_cons] using hlast))

/-- Mapping words to unit-exponent runs converts `IsStrictDecWords` to `IsStrictDecRuns`. -/
theorem isStrictDecRuns_of_words (ws : List (List BinChar)) (h : IsStrictDecWords ws) :
    IsStrictDecRuns (ws.map (fun w => { word := w, exp := 1 })) := by
  induction ws with
  | nil => trivial
  | cons w1 rest ih =>
    cases rest with | nil => trivial | cons w2 ws' => exact And.intro h.1 (ih h.2)

/-- `blockFactors i` is strictly decreasing. -/
theorem blockFactors_strict_dec (i : Nat) : IsStrictDecWords (blockFactors i) := by
  cases i with
  | zero => trivial
  | succ i' =>
    let f : Nat -> List BinChar := fun t => aPow (i' + 1) ++ [BinChar.b] ++ aPow (t + 1) ++ [BinChar.b]
    have haux : forall n, IsStrictDecWords ((List.range n).map f) := by
      intro n
      induction n with
      | zero => trivial
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton]
        cases n with
        | zero => trivial
        | succ n' =>
          have hlast : ((List.range (n' + 1)).map f).getLast? = some (f n') := by
            rw [List.range_succ, List.map_append, List.map_singleton]; simp
          apply isStrictDecWords_append ih (ys := [f (n' + 1)]) trivial hlast rfl
          have h1 : f (n' + 1) = (aPow (i' + 1) ++ [BinChar.b]) ++ (aPow (n' + 2) ++ [BinChar.b]) := by
            dsimp only [f]; simp [List.append_assoc]
          have h2 : f n' = (aPow (i' + 1) ++ [BinChar.b]) ++ (aPow (n' + 1) ++ [BinChar.b]) := by
            dsimp only [f]; simp [List.append_assoc]
          rw [h1, h2]
          exact (lexLt_append_left _ _ _).mpr (lexLt_aPow_b [] [] (by omega))
    unfold blockFactors
    cases i' with
    | zero => trivial
    | succ i'' =>
      have hlast : ((List.range (i'' + 1)).map f).getLast? = some (f i'') := by
        rw [List.range_succ, List.map_append, List.map_singleton]; simp
      apply isStrictDecWords_append (haux (i'' + 1)) (ys := [aPow (i'' + 2) ++ [BinChar.b]])
        trivial hlast rfl
      have hpre : f i'' = (aPow (i'' + 2) ++ [BinChar.b]) ++ (aPow (i'' + 1) ++ [BinChar.b]) := by
        dsimp only [f]; simp [List.append_assoc]
      rw [hpre]
      conv => lhs; rw [<- List.append_nil (aPow (i'' + 2) ++ [BinChar.b])]
      exact (lexLt_append_left _ _ _).mpr (by rw [aPow_succ_left, List.cons_append]; trivial)

/-- Last factor of `blockFactors i` is `a^i b`. -/
theorem blockFactors_getLast (i : Nat) :
    (blockFactors i).getLast? = some (aPow i ++ [BinChar.b]) := by
  cases i with | zero => rfl | succ _ => unfold blockFactors; simp

/-- First factor of `blockFactors (i + 1)` starts with `a^{i + 1} b`. -/
theorem blockFactors_head_succ (i : Nat) :
    exists tail, (blockFactors (i + 1)).head? = some (aPow (i + 1) ++ BinChar.b :: tail) := by
  cases i with
  | zero => exact Exists.intro [] rfl
  | succ i' =>
    dsimp only [blockFactors]
    rw [List.range_succ_eq_map, List.map_cons, List.cons_append, List.head?_cons]
    exact Exists.intro (aPow 1 ++ [BinChar.b]) (by simp [List.append_assoc])

/-- Last factor of `lowerPrefixFactors k` is `a^k b`. -/
theorem lowerPrefixFactors_getLast (k : Nat) :
    (lowerPrefixFactors k).getLast? = some (aPow k ++ [BinChar.b]) := by
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp only [lowerPrefixFactors]
    rw [List.getLast?_append, blockFactors_getLast (k' + 1)]; rfl

/-- `lowerPrefixFactors k` is strictly decreasing. -/
theorem lowerPrefixFactors_strict_dec (k : Nat) : IsStrictDecWords (lowerPrefixFactors k) := by
  induction k with
  | zero => exact blockFactors_strict_dec 0
  | succ k ih =>
    unfold lowerPrefixFactors
    cases blockFactors_head_succ k with
    | intro tail hhead =>
      exact isStrictDecWords_append ih (blockFactors_strict_dec (k + 1))
        (lowerPrefixFactors_getLast k) hhead (lexLt_aPow_b tail [] (by omega))

/-- `lowerLyndonRuns k` is the exact grouped Lyndon factorization of `lowerWord k` (Eq. (5)). -/
theorem lowerLyndonRuns_spec (k : Nat) : IsLyndonRuns (lowerWord k) (lowerLyndonRuns k) := by
  have hflat_pref : (lowerPrefixFactors k).flatten = lowerPrefix k := by
    induction k with
    | zero => rfl
    | succ k ih => unfold lowerPrefixFactors lowerPrefix lowerBlock; rw [List.flatten_append, ih]
  have hflat : flattenRuns (lowerLyndonRuns k) = lowerWord k := by
    have hunit : forall ws : List (List BinChar),
        flattenRuns (ws.map (fun w => { word := w, exp := 1 })) = ws.flatten := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        unfold flattenRuns at ih |-
        simp only [List.map_cons, List.flatten_cons, LyndonRun.expand, repeatWord, List.append_nil]
        exact congrArg (fun x => w ++ x) ih
    unfold lowerLyndonRuns lowerLyndonWords lowerWord
    rw [hunit, List.flatten_append, hflat_pref]; simp
  have hmem : forall r, Membership.mem (lowerLyndonRuns k) r -> IsLyndon r.word /\ 1 <= r.exp := by
    intro r hr
    cases List.mem_map.mp hr with
    | intro w hw =>
      rw [<- hw.2]
      refine And.intro ?_ (Nat.le_refl 1)
      have hall_pref : forall n u, Membership.mem (lowerPrefixFactors n) u -> IsLyndon u := by
        intro n; induction n with
        | zero => exact blockFactors_all_lyndon 0
        | succ n ihn =>
          intro u hu
          cases List.mem_append.mp hu with
          | inl h1 => exact ihn u h1
          | inr h2 => exact blockFactors_all_lyndon (n + 1) u h2
      cases List.mem_append.mp hw.1 with
      | inl h1 => exact hall_pref k w h1
      | inr h2 => simp at h2; subst h2; exact isLyndon_singleton BinChar.a
  have hdec_words : IsStrictDecWords (lowerLyndonWords k) := by
    unfold lowerLyndonWords
    apply isStrictDecWords_append (lowerPrefixFactors_strict_dec k) (ys := [[BinChar.a]])
      trivial (lowerPrefixFactors_getLast k) rfl
    cases k with
    | zero => exact Or.inl rfl
    | succ k' =>
      rw [aPow_succ_left, List.cons_append]
      exact Or.inr (And.intro rfl (by
        cases h : aPow k' ++ [BinChar.b] with
        | nil => have := congrArg List.length h; simp [aPow] at this
        | cons _ _ => trivial))
  exact And.intro hflat (And.intro hmem (isStrictDecRuns_of_words _ hdec_words))

/-- Exact closed form for the Lyndon factorization size `m_k`: `2 * m_k = k^2 + k + 4`. -/
theorem lowerLyndonRuns_length (k : Nat) :
    2 * (lowerLyndonRuns k).length = k * k + k + 4 := by
  have hpref : forall n, 2 * (lowerPrefixFactors n).length = n * n + n + 2 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      unfold lowerPrefixFactors
      rw [List.length_append, show (blockFactors (n + 1)).length = n + 1 by unfold blockFactors; simp]
      have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      omega
  unfold lowerLyndonRuns lowerLyndonWords
  rw [List.length_map, List.length_append, List.length_singleton]
  have hp := hpref k; omega

/-! ## Section 3: Run-Encoded Factor Exclusion and LZ77 Prefix Extension -/

/-- Constructive occurrence of `u` inside `p ++ u ++ q`. -/
theorem occursIn_of_append {alpha : Type} (p u q : List alpha) : OccursIn u (p ++ u ++ q) := by
  refine Exists.intro p.length (And.intro ?_ (slice_middle p u q))
  rw [List.length_append, List.length_append]; omega

/-- Occurrence is preserved when appending a suffix to the haystack. -/
theorem occursIn_append_right {alpha : Type} {u s t : List alpha} (h : OccursIn u s) :
    OccursIn u (s ++ t) := by
  cases h with
  | intro pos hp =>
    refine Exists.intro pos (And.intro (by rw [List.length_append]; have := hp.1; omega) ?_)
    unfold slice
    rw [List.drop_append_of_le_length (by have := hp.1; omega),
      List.take_append_of_le_length (by rw [List.length_drop]; have := hp.1; omega)]
    exact hp.2

/-- If `p ++ u ++ q` occurs in `s`, then `u` occurs in `s`. -/
theorem occursIn_of_sub {alpha : Type} {p u q s : List alpha}
    (h : OccursIn (p ++ u ++ q) s) : OccursIn u s := by
  cases h with | intro pos hp => exact Exists.intro (pos + p.length) (occursAt_of_sub hp)

/-- Occurrence of `u` in `s` yields a split `s = pre ++ u ++ suf`. -/
theorem occursAt_split {alpha : Type} {s u : List alpha} {pos : Nat} (h : OccursAt s u pos) :
    s = s.take pos ++ u ++ s.drop (pos + u.length) := by
  have h1 := List.take_append_drop pos s
  have h2 := List.take_append_drop u.length (s.drop pos)
  have h3 : (s.drop pos).take u.length = u := by
    have hs := h.2; unfold slice at hs; rwa [show pos + u.length - pos = u.length by omega] at hs
  rw [h3, List.drop_drop] at h2; rw [<- h2, <- List.append_assoc] at h1; exact h1.symm

/-- If `q` is a prefix of `p ++ c :: rest` strictly longer than `p`, then `p ++ [c]` is a prefix of `q`. -/
theorem isPrefix_extend_one {alpha : Type} {p q rest : List alpha} {c : alpha}
    (hpre : IsPrefix q (p ++ c :: rest)) (hlen : p.length < q.length) :
    IsPrefix (p ++ [c]) q := by
  cases hpre with
  | intro w hw =>
    have h1 := congrArg (List.take (p.length + 1)) hw
    rw [List.take_append_of_le_length (by omega)] at h1
    have h2 : (p ++ c :: rest).take (p.length + 1) = p ++ [c] := by
      have heq : p ++ c :: rest = (p ++ [c]) ++ rest := by simp [List.append_assoc]
      rw [heq, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [h2] at h1
    have hsp := List.take_append_drop (p.length + 1) q
    rw [h1] at hsp
    exact Exists.intro _ hsp

/-- Number of `BinChar.b` characters in a string. -/
def countB : List BinChar -> Nat
  | [] => 0
  | BinChar.a :: rest => countB rest
  | BinChar.b :: rest => countB rest + 1

/-- `countB` is additive under append and vanishes on `aPow`. -/
theorem countB_append (u v : List BinChar) : countB (u ++ v) = countB u + countB v := by
  induction u with
  | nil => simp [countB]
  | cons c rest ih => cases c <;> simp [countB, ih] <;> omega

/-- `countB (aPow n) = 0`. -/
theorem countB_aPow (n : Nat) : countB (aPow n) = 0 := by
  induction n with | zero => rfl | succ _ ih => exact ih

/-- Splitting a string around `BinChar.b` separates any occurrence of `aPow N`. -/
theorem occursIn_aPow_split_b {N : Nat} {u v : List BinChar}
    (h : OccursIn (aPow N) (u ++ BinChar.b :: v)) :
    OccursIn (aPow N) u \/ OccursIn (aPow N) v := by
  cases h with
  | intro pos hp =>
    by_cases hle : pos + N <= u.length
    . left
      refine Exists.intro pos (And.intro (by rw [aPow_length]; exact hle) ?_)
      have hs := hp.2; unfold slice at hs |-; rw [aPow_length] at hs |-
      rwa [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)] at hs
    . by_cases hgt : u.length < pos
      . right
        refine Exists.intro (pos - (u.length + 1)) (And.intro ?_ ?_)
        . have h1 := hp.1; rw [aPow_length, List.length_append, List.length_cons] at h1
          rw [aPow_length]; omega
        . have hs := hp.2; unfold slice at hs |-; rw [aPow_length] at hs |-
          have hd : (u ++ BinChar.b :: v).drop pos = v.drop (pos - (u.length + 1)) := by
            have heq : u ++ BinChar.b :: v = (u ++ [BinChar.b]) ++ v := by simp [List.append_assoc]
            rw [heq, List.drop_append, List.drop_eq_nil_iff.mpr (by simp; omega)]; simp
          rw [hd] at hs
          rwa [show pos - (u.length + 1) + N - (pos - (u.length + 1)) = pos + N - pos by omega]
      . exfalso
        have hidx : u.length - pos < N := by omega
        have hget1 : (aPow N)[u.length - pos]'(by rw [aPow_length]; exact hidx) = BinChar.a := by
          simp [aPow]
        have hs := congrArg (fun l => l[u.length - pos]?) hp.2
        unfold slice at hs
        rw [List.getElem?_take_of_lt (by rw [aPow_length]; omega), List.getElem?_drop,
          show pos + (u.length - pos) = u.length by omega,
          List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by rw [aPow_length]; exact hidx),
          hget1] at hs
        simp at hs

/-- Lemma R1: `a^N` cannot occur in `b :: encodeRuns L ++ a^m` when `m < N` and all `r in L` satisfy `r < N`. -/
theorem not_occursIn_aPow_of_all_lt {N m : Nat} {L : List Nat}
    (hL : forall r, Membership.mem L r -> r < N) (hm : m < N) :
    Not (OccursIn (aPow N) (BinChar.b :: encodeRuns L ++ aPow m)) := by
  intro hocc
  have h1 : OccursIn (aPow N) (encodeRuns L ++ aPow m) := by
    cases occursIn_aPow_split_b (u := []) (v := encodeRuns L ++ aPow m) hocc with
    | inl hnil => cases hnil with | intro _ hp => have := hp.1; rw [aPow_length] at this; simp at this; omega
    | inr hr => exact hr
  clear hocc
  induction L with
  | nil =>
    simp [encodeRuns] at h1
    cases h1 with | intro _ hp => have := hp.1; rw [aPow_length, aPow_length] at this; omega
  | cons r rest ih =>
    have hr := hL r List.mem_cons_self
    have heq : encodeRuns (r :: rest) ++ aPow m = aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m) := by
      simp [encodeRuns, List.append_assoc]
    rw [heq] at h1
    cases occursIn_aPow_split_b h1 with
    | inl hleft => cases hleft with | intro _ hp => have := hp.1; rw [aPow_length, aPow_length] at this; omega
    | inr hright => exact ih (fun x hx => hL x (List.mem_cons_of_mem r hx)) hright

/-- Prefix matching for `a^x ++ b :: u` against `a^r ++ b :: v` forces `x = r` and `IsPrefix u v`. -/
theorem aPow_b_prefix_eq {x r : Nat} {u v : List BinChar}
    (h : IsPrefix (aPow x ++ BinChar.b :: u) (aPow r ++ BinChar.b :: v)) :
    x = r /\ IsPrefix u v := by
  induction x generalizing r with
  | zero =>
    cases r with
    | zero => cases h with | intro w hw => simp [aPow] at hw; exact And.intro rfl (Exists.intro w hw)
    | succ _ => cases h with | intro _ hw => simp [aPow, List.replicate_succ] at hw
  | succ x' ih =>
    cases r with
    | zero => cases h with | intro _ hw => simp [aPow, List.replicate_succ] at hw
    | succ r' =>
      have h' : IsPrefix (aPow x' ++ BinChar.b :: u) (aPow r' ++ BinChar.b :: v) := by
        cases h with
        | intro w hw =>
          rw [aPow_succ_left, aPow_succ_left, List.cons_append, List.cons_append, List.cons_append] at hw
          injection hw with _ htail; exact Exists.intro w htail
      have hrec := ih h'; exact And.intro (by omega) hrec.2

/-- If `a^y` is a prefix of `a^r ++ b :: v`, then `y <= r`. -/
theorem aPow_prefix_aPow_b_le {y r : Nat} {v : List BinChar}
    (h : IsPrefix (aPow y) (aPow r ++ BinChar.b :: v)) : y <= r := by
  induction y generalizing r with
  | zero => exact Nat.zero_le r
  | succ y' ih =>
    cases r with
    | zero => cases h with | intro _ hw => simp [aPow, List.replicate_succ] at hw
    | succ r' =>
      have h' : IsPrefix (aPow y') (aPow r' ++ BinChar.b :: v) := by
        cases h with
        | intro w hw =>
          rw [aPow_succ_left, aPow_succ_left, List.cons_append, List.cons_append] at hw
          injection hw with _ htail; exact Exists.intro w htail
      have := ih h'; omega

/-- Prefix alignment of `encodeRuns P ++ a^y` against `encodeRuns L ++ a^m`. -/
theorem encodeRuns_prefix_align {P L : List Nat} {y m : Nat}
    (h : IsPrefix (encodeRuns P ++ aPow y) (encodeRuns L ++ aPow m)) :
    exists suf, L = P ++ suf /\
      ((exists r rest, suf = r :: rest /\ y <= r) \/ (suf = [] /\ y <= m)) := by
  induction P generalizing L with
  | nil =>
    refine Exists.intro L (And.intro rfl ?_)
    cases L with
    | nil =>
      right; refine And.intro rfl ?_
      simp [encodeRuns] at h; have := isPrefix_length_le h; rw [aPow_length, aPow_length] at this; exact this
    | cons r rest =>
      left; refine Exists.intro r (Exists.intro rest (And.intro rfl ?_))
      have heq : encodeRuns (r :: rest) ++ aPow m = aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m) := by
        simp [encodeRuns, List.append_assoc]
      have h0 : encodeRuns [] ++ aPow y = aPow y := rfl
      rw [h0, heq] at h; exact aPow_prefix_aPow_b_le h
  | cons x P' ih =>
    cases L with
    | nil =>
      exfalso
      cases h with
      | intro w hw =>
        have hc := congrArg countB hw
        have h1 : encodeRuns (x :: P') ++ aPow y = aPow x ++ BinChar.b :: (encodeRuns P' ++ aPow y) := by
          simp [encodeRuns, List.append_assoc]
        rw [h1] at hc
        simp [encodeRuns, countB, countB_append, countB_aPow] at hc
    | cons r L' =>
      have h1 : encodeRuns (x :: P') ++ aPow y = aPow x ++ BinChar.b :: (encodeRuns P' ++ aPow y) := by
        simp [encodeRuns, List.append_assoc]
      have h2 : encodeRuns (r :: L') ++ aPow m = aPow r ++ BinChar.b :: (encodeRuns L' ++ aPow m) := by
        simp [encodeRuns, List.append_assoc]
      rw [h1, h2] at h
      have hxr := aPow_b_prefix_eq h
      cases ih hxr.2 with
      | intro suf hsuf =>
        exact Exists.intro suf (And.intro (by rw [hxr.1, hsuf.1]; rfl) hsuf.2)

/-- Unified Lemma R2/R3: any occurrence of `b :: encodeRuns P ++ a^y` in `b :: encodeRuns L ++ a^m`
splits `L = pre ++ P ++ suf` with the immediately following run (`suf.head` or trailing `m`) `>= y`. -/
theorem occursIn_b_encodeRuns_aPow {P L : List Nat} {y m : Nat}
    (h : OccursIn (BinChar.b :: encodeRuns P ++ aPow y) (BinChar.b :: encodeRuns L ++ aPow m)) :
    exists pre suf, L = pre ++ P ++ suf /\
      ((exists r rest, suf = r :: rest /\ y <= r) \/ (suf = [] /\ y <= m)) := by
  induction L with
  | nil =>
    cases h with
    | intro pos hp =>
      cases pos with
      | zero =>
        have hpre : IsPrefix (encodeRuns P ++ aPow y) (encodeRuns [] ++ aPow m) := by
          have hsp := occursAt_split hp; simp at hsp
          exact Exists.intro _ (by simpa [List.append_assoc] using hsp.symm)
        cases encodeRuns_prefix_align hpre with
        | intro suf hsuf => exact Exists.intro [] (Exists.intro suf (And.intro hsuf.1 hsuf.2))
      | succ pos' =>
        exfalso; have hs := congrArg (fun l => l[0]?) hp.2; unfold slice at hs
        have hlt : pos' < m := by have := hp.1; simp [encodeRuns, aPow_length] at this; omega
        rw [List.getElem?_take_of_lt (by simp), List.getElem?_drop, Nat.add_zero] at hs
        have hget : (BinChar.b :: encodeRuns [] ++ aPow m)[pos' + 1]? = some BinChar.a := by
          change (aPow m)[pos']? = some BinChar.a; unfold aPow; rw [List.getElem?_replicate]; simp [hlt]
        rw [hget] at hs; cases hs
  | cons r rest ih =>
    cases h with | intro pos hp =>
      have heq0 : encodeRuns (r :: rest) ++ aPow m = aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m) := by
        simp [encodeRuns, List.append_assoc]
      have heq : BinChar.b :: encodeRuns (r :: rest) ++ aPow m =
          BinChar.b :: aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m) := by
        simpa [List.cons_append] using congrArg (fun x => BinChar.b :: x) heq0
      rw [heq] at hp
      cases pos with
      | zero =>
        have hpre : IsPrefix (encodeRuns P ++ aPow y) (encodeRuns (r :: rest) ++ aPow m) := by
          have hsp := occursAt_split hp; simp at hsp
          rw [heq0]; exact Exists.intro _ (by simpa [List.append_assoc] using hsp.symm)
        cases encodeRuns_prefix_align hpre with
        | intro suf hsuf => exact Exists.intro [] (Exists.intro suf (And.intro hsuf.1 hsuf.2))
      | succ pos' =>
        have hge : r + 1 <= pos' + 1 := by
          by_cases hge : r + 1 <= pos' + 1
          . exact hge
          . exfalso; have hlt : pos' < r := by omega
            have hs := congrArg (fun l => l[0]?) hp.2; unfold slice at hs
            rw [List.getElem?_take_of_lt (by simp), List.getElem?_drop, Nat.add_zero] at hs
            have hget : (BinChar.b :: aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m))[pos' + 1]? =
                some BinChar.a := by
              change (aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m))[pos']? = some BinChar.a
              rw [List.getElem?_append_left (by rw [aPow_length]; exact hlt)]
              unfold aPow; rw [List.getElem?_replicate]; simp [hlt]
            rw [hget] at hs; cases hs
        have hsh : OccursAt (BinChar.b :: encodeRuns rest ++ aPow m)
            (BinChar.b :: encodeRuns P ++ aPow y) (pos' + 1 - (r + 1)) := by
          have hlen : (BinChar.b :: aPow r).length = r + 1 := by simp [aPow_length]
          refine And.intro (by have := hp.1; simp [List.length_append, aPow_length] at this |-; omega) ?_
          have hs := hp.2; unfold slice at hs |-
          have hhd : (BinChar.b :: aPow r ++ BinChar.b :: (encodeRuns rest ++ aPow m)).drop (pos' + 1) =
              (BinChar.b :: (encodeRuns rest ++ aPow m)).drop (pos' + 1 - (r + 1)) := by
            change ((BinChar.b :: aPow r) ++ BinChar.b :: (encodeRuns rest ++ aPow m)).drop (pos' + 1) = _
            rw [List.drop_append, List.drop_eq_nil_iff.mpr (by rw [hlen]; exact hge), hlen]; rfl
          rw [hhd] at hs
          simpa [show pos' + 1 - (r + 1) + (BinChar.b :: encodeRuns P ++ aPow y).length - (pos' + 1 - (r + 1)) =
            pos' + 1 + (BinChar.b :: encodeRuns P ++ aPow y).length - (pos' + 1) by omega] using hs
        cases ih (Exists.intro _ hsh) with | intro pre hpre => cases hpre with | intro suf hsuf =>
          exact Exists.intro (r :: pre) (Exists.intro suf (And.intro (by rw [hsuf.1]; rfl) hsuf.2))

/-- Every element of `prefixRunLens d` is at most `d`. -/
theorem prefixRunLens_mem_le {d x : Nat} (hx : Membership.mem (prefixRunLens d) x) : x <= d := by
  have hbr : forall m j y, j <= m -> Membership.mem (blockRunPrefix m j) y -> y <= m := by
    intro m j y hj hy; induction j with
    | zero => cases hy
    | succ j ih =>
      unfold blockRunPrefix at hy
      rw [List.range_succ, List.map_append, List.flatten_append] at hy
      cases List.mem_append.mp hy with
      | inl h1 => exact ih (by omega) h1
      | inr h2 => simp at h2; cases h2 with | inl h => omega | inr h => omega
  induction d with
  | zero => cases hx
  | succ d ih =>
    unfold prefixRunLens at hx
    cases List.mem_append.mp hx with
    | inl h1 => have := ih h1; omega
    | inr h2 =>
      unfold blockRunLens at h2
      cases List.mem_append.mp h2 with
      | inl h3 => exact hbr (d + 1) d x (by omega) h3
      | inr h4 => simp at h4; omega

/-- For `d >= 1`, `prefixRunLens d` ends with `d`. -/
theorem prefixRunLens_ends_with {d : Nat} (hd : 1 <= d) :
    exists init, prefixRunLens d = init ++ [d] := by
  cases d with
  | zero => omega
  | succ d' =>
    exact Exists.intro (prefixRunLens d' ++ blockRunPrefix (d' + 1) d')
      (by dsimp only [prefixRunLens, blockRunLens]; simp [List.append_assoc])

/-- Structural classification of every adjacent pair `[u, v]` with `v >= m` inside
`prefixRunLens (m - 1) ++ blockRunPrefix m j` (`j < m`): either `u < j` or `u = m - 1` and
the pair sits at the `B_{m-1}/B_m` boundary followed immediately by `1`. -/
theorem pair_before_large_in_runPrefix {m : Nat} (hm : 2 <= m) :
    forall j, j < m -> forall pre u v suf,
      prefixRunLens (m - 1) ++ blockRunPrefix m j = pre ++ [u, v] ++ suf ->
      m <= v ->
      u + 1 <= j \/ (u = m - 1 /\ exists rest, suf = 1 :: rest) := by
  intro j
  induction j with
  | zero =>
    intro _ pre u v suf hsplit hv
    simp [blockRunPrefix] at hsplit
    have := prefixRunLens_mem_le (d := m - 1) (x := v) (by rw [hsplit]; simp); omega
  | succ j ih =>
    intro hj pre u v suf hsplit hv
    have hstep : blockRunPrefix m (j + 1) = blockRunPrefix m j ++ [m, j + 1] := by
      unfold blockRunPrefix; rw [List.range_succ, List.map_append, List.flatten_append]; simp
    rw [hstep, <- List.append_assoc] at hsplit
    cases suf with
    | nil =>
      have hlast := congrArg List.getLast? hsplit; simp at hlast; omega
    | cons w rest =>
      cases rest with
      | nil =>
        have h1 : (prefixRunLens (m - 1) ++ blockRunPrefix m j) ++ [m, j + 1] =
            (pre ++ [u]) ++ [v, w] := by simpa [List.append_assoc] using hsplit
        have hl2 := congrArg List.length h1
        have hlen_eq : (prefixRunLens (m - 1) ++ blockRunPrefix m j).length = (pre ++ [u]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hl2 |-; omega
        have hl1 := congrArg (List.take (prefixRunLens (m - 1) ++ blockRunPrefix m j).length) h1
        rw [List.take_left, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)] at hl1
        rw [hl1] at h1
        have h2 := List.append_cancel_left h1
        have hw_eq : w = j + 1 := by injection h2 with _ ht; injection ht with hw _; exact hw.symm
        cases j with
        | zero =>
          simp [blockRunPrefix] at hl1
          cases prefixRunLens_ends_with (d := m - 1) (by omega) with
          | intro init hinit =>
            rw [hinit] at hl1; have hu := congrArg List.getLast? hl1; simp at hu
            right; exact And.intro hu.symm (Exists.intro [] (by rw [hw_eq]))
        | succ j' =>
          have hbr : blockRunPrefix m (j' + 1) = blockRunPrefix m j' ++ [m, j' + 1] := by
            unfold blockRunPrefix; rw [List.range_succ, List.map_append, List.flatten_append]; simp
          rw [hbr] at hl1; have hu := congrArg List.getLast? hl1; simp at hu; left; omega
      | cons w2 rest2 =>
        have hlast2 : exists mid, w :: w2 :: rest2 = mid ++ [m, j + 1] := by
          have hrev := congrArg List.reverse hsplit
          simp only [List.reverse_append] at hrev
          cases hr : (w :: w2 :: rest2).reverse with
          | nil => have := congrArg List.length hr; simp at this
          | cons c1 tail1 =>
            cases tail1 with
            | nil => have := congrArg List.length hr; simp at this
            | cons c2 tail2 =>
              rw [hr] at hrev
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hrev
              injection hrev with hc1 hrev2; injection hrev2 with hc2 _
              have hback := congrArg List.reverse hr; rw [List.reverse_reverse] at hback
              exact Exists.intro tail2.reverse (by rw [hback, <- hc1, <- hc2]; simp [List.append_assoc])
        cases hlast2 with
        | intro mid hmid =>
          rw [hmid] at hsplit
          have hinner : prefixRunLens (m - 1) ++ blockRunPrefix m j = pre ++ [u, v] ++ mid :=
            List.append_cancel_right (by simpa [List.append_assoc] using hsplit)
          cases ih (by omega) pre u v mid hinner hv with
          | inl hle => left; omega
          | inr hb =>
            cases hb.2 with | intro r hr =>
              right; exact And.intro hb.1 (Exists.intro (r ++ [m, j + 1]) (by rw [hmid, hr]; rfl))

/-- Generic prefix-extension theorem for `IsLZ77No`: appending non-empty phrases `Q` to `P`
preserves `IsLZ77No` when `P`'s final phrase cannot extend by `Q.flatten.head` and each phrase in
`Q` is greedy-maximal against `s ++ (Q.take j).flatten`. -/
theorem isLZ77No_append {alpha : Type} {s : List alpha} {P Q : List (List alpha)}
    (hP : IsLZ77No s P) (hPne : Not (P = []))
    (hQne : forall q, Membership.mem Q q -> Not (q = []))
    (hlast_noext : forall c rest, Q.flatten = c :: rest ->
      Not (OccursIn (P[P.length - 1]'(by cases P with | nil => exact False.elim (hPne rfl) | cons _ _ => simp) ++ [c])
        (P.take (P.length - 1)).flatten))
    (hQgreedy : forall j (hj : j < Q.length),
      let pref := s ++ (Q.take j).flatten
      let rem := (Q.drop j).flatten
      let p := Q[j]'hj
      (p.length = 1 /\ Not (OccursIn p pref)) \/
      (OccursIn p pref /\ forall q, IsPrefix q rem -> p.length < q.length -> Not (OccursIn q pref))) :
    IsLZ77No (s ++ Q.flatten) (P ++ Q) := by
  refine And.intro (by rw [List.flatten_append, hP.1]) (And.intro ?_ ?_)
  . intro p hp; cases List.mem_append.mp hp with | inl h1 => exact hP.2.1 p h1 | inr h2 => exact hQne p h2
  . intro t ht
    by_cases htP : t < P.length
    . have htake : ((P ++ Q).take t).flatten = (P.take t).flatten := by
        rw [List.take_append_of_le_length (Nat.le_of_lt htP)]
      have hdrop : ((P ++ Q).drop t).flatten = (P.drop t).flatten ++ Q.flatten := by
        rw [List.drop_append_of_le_length (Nat.le_of_lt htP), List.flatten_append]
      have hget : (P ++ Q)[t]'ht = P[t]'htP := List.getElem_append_left htP
      have hstep := hP.2.2 t htP; dsimp only at hstep |-; rw [htake, hdrop, hget]
      cases hstep with
      | inl hfresh => exact Or.inl hfresh
      | inr hocc =>
        refine Or.inr (And.intro hocc.1 (fun q hqpre hqlen hqocc => ?_))
        by_cases hlt_last : t + 1 < P.length
        . have hdt_split : (P.drop t).flatten = P[t]'htP ++ (P.drop (t + 1)).flatten := by
            rw [<- List.getElem_cons_drop htP, List.flatten_cons]
          have hd1_ne : Not ((P.drop (t + 1)).flatten = []) := by
            rw [<- List.getElem_cons_drop hlt_last, List.flatten_cons]
            intro hnil; exact hP.2.1 _ (List.getElem_mem hlt_last) (List.append_eq_nil_iff.mp hnil).1
          cases hd1 : (P.drop (t + 1)).flatten with
          | nil => exact False.elim (hd1_ne hd1)
          | cons c rest =>
            rw [hdt_split, hd1, List.append_assoc] at hqpre
            have hocc1 : OccursIn (P[t]'htP ++ [c]) (P.take t).flatten := by
              cases hqocc with
              | intro pos hp => exact Exists.intro pos (occursAt_of_prefix hp (isPrefix_extend_one hqpre hqlen))
            have hpre_dt : IsPrefix (P[t]'htP ++ [c]) (P.drop t).flatten := by
              rw [hdt_split, hd1]; exact Exists.intro rest (by simp [List.append_assoc])
            exact hocc.2 (P[t]'htP ++ [c]) hpre_dt (by simp) hocc1
        . have hteq : t = P.length - 1 := by omega
          have hdt_eq : (P.drop t).flatten = P[t]'htP := by
            rw [<- List.getElem_cons_drop htP, List.flatten_cons, List.drop_eq_nil_iff.mpr (by omega)]; simp
          rw [hdt_eq] at hqpre
          cases hQf : Q.flatten with
          | nil => rw [hQf, List.append_nil] at hqpre; have := isPrefix_length_le hqpre; omega
          | cons c rest =>
            rw [hQf] at hqpre
            have hocc1 : OccursIn (P[t]'htP ++ [c]) (P.take t).flatten := by
              cases hqocc with
              | intro pos hp => exact Exists.intro pos (occursAt_of_prefix hp (isPrefix_extend_one hqpre hqlen))
            exact hlast_noext c rest hQf (by subst hteq; exact hocc1)
    . let j := t - P.length; have hj : j < Q.length := by rw [List.length_append] at ht; omega
      have htake : ((P ++ Q).take t).flatten = s ++ (Q.take j).flatten := by
        rw [List.take_append, List.take_of_length_le (by omega), List.flatten_append, hP.1]
      have hdrop : ((P ++ Q).drop t).flatten = (Q.drop j).flatten := by
        rw [List.drop_append, List.drop_eq_nil_iff.mpr (by omega), List.nil_append]
      have hget : (P ++ Q)[t]'ht = Q[j]'hj := List.getElem_append_right (by omega)
      dsimp only; rw [htake, hdrop, hget]; exact hQgreedy j hj

/-! ## Section 4: Non-Overlapping LZ77 Factorization of `s_k` (Eq. (6)) and Theorem 22 -/

/-- First new phrase of `LZ(s_m)` beyond `LZ(s_{m-1})` (`m >= 3`): `a^{m-1} b a b a^{m-1}`. -/
def firstStep (m : Nat) : List BinChar :=
  aPow (m - 1) ++ [BinChar.b, BinChar.a, BinChar.b] ++ aPow (m - 1)

/-- Middle phrase `r` (`2 <= r <= m - 2`) of `LZ(s_m)`: `a b a^r b a^{m-1}`. -/
def midStep (m r : Nat) : List BinChar :=
  [BinChar.a, BinChar.b] ++ aPow r ++ [BinChar.b] ++ aPow (m - 1)

/-- List of all `m - 3` middle phrases of `LZ(s_m)`. -/
def midSteps (m : Nat) : List (List BinChar) :=
  (List.range (m - 3)).map (fun t => midStep m (t + 2))

/-- Final phrase of `LZ(s_m)` (`m >= 3`): `a b a^{m-1} b a^m b a`. -/
def lastStep (m : Nat) : List BinChar :=
  [BinChar.a, BinChar.b] ++ aPow (m - 1) ++ [BinChar.b] ++ aPow m ++ [BinChar.b, BinChar.a]

/-- All `m - 1` new LZ77 phrases appended when stepping from `s_{m-1}` to `s_m` (`m >= 3`). -/
def stepPhrases (m : Nat) : List (List BinChar) :=
  firstStep m :: (midSteps m ++ [lastStep m])

/-- Explicit non-overlapping LZ77 factorization of `s_k` (Eq. (6) for `k >= 2`). -/
def lowerLZ77 : Nat -> List (List BinChar)
  | 0 => [[BinChar.b], [BinChar.a]]
  | 1 => [[BinChar.b], [BinChar.a], [BinChar.b, BinChar.a]]
  | 2 => [[BinChar.b], [BinChar.a], [BinChar.b, BinChar.a],
          [BinChar.a, BinChar.b, BinChar.a], [BinChar.b, BinChar.a, BinChar.a, BinChar.b, BinChar.a]]
  | n + 3 => lowerLZ77 (n + 2) ++ stepPhrases (n + 3)

/-- Prefix flattening identity for the first `q` middle phrases of `stepPhrases m`. -/
theorem prefix_step_flatten {m : Nat} (hm : 3 <= m) :
    forall q,
      [BinChar.a] ++ firstStep m ++ ((List.range q).map (fun t => midStep m (t + 2))).flatten =
      encodeRuns (blockRunPrefix m (q + 1)) ++ aPow (m - 1) := by
  intro q; induction q with
  | zero =>
    unfold firstStep blockRunPrefix encodeRuns
    have ha : [BinChar.a] ++ aPow (m - 1) = aPow m := by
      have h1 : m = (m - 1) + 1 := by omega
      conv => rhs; rw [h1, aPow_succ_left]
      rfl
    simp only [List.range_zero, List.map_nil, List.flatten_nil, List.append_nil]
    rw [<- List.append_assoc, <- List.append_assoc, ha]; simp [aPow, List.append_assoc]
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, <- List.append_assoc, ih]
    have ha : aPow (m - 1) ++ [BinChar.a] = aPow m := by
      have h1 : m = (m - 1) + 1 := by omega
      conv => rhs; rw [h1, aPow_succ_right]
    have hmid : aPow (m - 1) ++ midStep m (q + 2) =
        (aPow m ++ [BinChar.b] ++ aPow (q + 2) ++ [BinChar.b]) ++ aPow (m - 1) := by
      unfold midStep
      have h1 : [BinChar.a, BinChar.b] = [BinChar.a] ++ [BinChar.b] := rfl
      rw [h1]; simp only [<- List.append_assoc]; rw [ha]
    have hbr : encodeRuns (blockRunPrefix m (q + 2)) =
        encodeRuns (blockRunPrefix m (q + 1)) ++
          (aPow m ++ [BinChar.b] ++ aPow (q + 2) ++ [BinChar.b]) := by
      rw [encodeRuns_blockRunPrefix, encodeRuns_blockRunPrefix, List.range_succ,
        List.map_append, List.flatten_append]; simp
    simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
    rw [hmid, hbr]; simp [List.append_assoc]

/-- Complete step flattening identity: `lowerWord (m - 1) ++ (stepPhrases m).flatten = lowerWord m`. -/
theorem stepPhrases_flatten {m : Nat} (hm : 3 <= m) :
    lowerWord (m - 1) ++ (stepPhrases m).flatten = lowerWord m := by
  have hm1 : m = (m - 1) + 1 := by omega
  have h1 : lowerWord (m - 1) ++ (stepPhrases m).flatten =
      lowerPrefix (m - 1) ++ (([BinChar.a] ++ firstStep m ++ (midSteps m).flatten) ++ lastStep m) := by
    unfold lowerWord stepPhrases; simp [List.append_assoc]
  rw [h1]; unfold midSteps; rw [prefix_step_flatten hm (m - 3), show m - 3 + 1 = m - 2 by omega]
  have ha : aPow (m - 1) ++ [BinChar.a] = aPow m := by conv => rhs; rw [hm1, aPow_succ_right]
  have htail : aPow (m - 1) ++ lastStep m =
      (aPow m ++ [BinChar.b] ++ aPow (m - 1) ++ [BinChar.b]) ++ (aPow m ++ [BinChar.b]) ++ [BinChar.a] := by
    unfold lastStep
    have hab : [BinChar.a, BinChar.b] = [BinChar.a] ++ [BinChar.b] := rfl
    have hba : [BinChar.b, BinChar.a] = [BinChar.b] ++ [BinChar.a] := rfl
    rw [hab, hba]; simp only [<- List.append_assoc]; rw [ha]
  rw [List.append_assoc (encodeRuns _), htail]
  have hblk : encodeRuns (blockRunPrefix m (m - 2)) ++
      ((aPow m ++ [BinChar.b] ++ aPow (m - 1) ++ [BinChar.b]) ++ (aPow m ++ [BinChar.b]) ++ [BinChar.a]) =
      lowerBlock m ++ [BinChar.a] := by
    rw [encodeRuns_blockRunPrefix]; conv => rhs; rw [hm1]; dsimp only [lowerBlock, blockFactors]
    rw [show m - 1 = (m - 2) + 1 by omega, List.range_succ, List.map_append,
      List.flatten_append, List.flatten_append]
    simp only [List.map_singleton, List.flatten_singleton, List.append_assoc]
    rw [show m - 2 + 1 + 1 = m by omega, show m - 2 + 1 = m - 1 by omega]
  rw [hblk]
  conv => rhs; unfold lowerWord; rw [hm1]; unfold lowerPrefix; rw [<- hm1]
  simp [List.append_assoc]

/-- Prefix right before `midStep m (q + 2)` (and `lastStep m` at `q = m - 3`). -/
theorem stepPhrases_take_mid {m q : Nat} (hm : 3 <= m) (hq : q <= m - 3) :
    lowerWord (m - 1) ++ ((stepPhrases m).take (q + 1)).flatten =
      BinChar.b :: encodeRuns (prefixRunLens (m - 1) ++ blockRunPrefix m (q + 1)) ++ aPow (m - 1) := by
  have htr : forall a b, a <= b -> (List.range b).take a = List.range a := by
    intro a b hab
    have h1 := @List.range_add a (b - a)
    rw [show a + (b - a) = b by omega] at h1
    rw [h1, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have htake : (stepPhrases m).take (q + 1) =
      firstStep m :: (List.range q).map (fun t => midStep m (t + 2)) := by
    unfold stepPhrases midSteps
    rw [List.take_succ_cons, List.take_append_of_le_length (by simp; omega), <- List.map_take, htr q (m - 3) hq]
  rw [htake, List.flatten_cons]; unfold lowerWord
  rw [lowerPrefix_eq_encodeRuns, encodeRuns_append]
  have hsplit : (BinChar.b :: encodeRuns (prefixRunLens (m - 1))) ++ [BinChar.a] ++
      (firstStep m ++ ((List.range q).map (fun t => midStep m (t + 2))).flatten) =
      (BinChar.b :: encodeRuns (prefixRunLens (m - 1))) ++
        ([BinChar.a] ++ firstStep m ++ ((List.range q).map (fun t => midStep m (t + 2))).flatten) := by
    simp [List.append_assoc]
  rw [hsplit, prefix_step_flatten hm q]; simp [List.append_assoc]

/-- Every phrase in `stepPhrases m` is non-empty. -/
theorem stepPhrases_nonempty (m : Nat) :
    forall p, Membership.mem (stepPhrases m) p -> Not (p = []) := by
  intro p hp; unfold stepPhrases at hp
  cases hp with
  | head => unfold firstStep; intro h; have := congrArg List.length h; simp at this
  | tail _ hmem =>
    cases List.mem_append.mp hmem with
    | inl hmid => cases List.mem_map.mp hmid with | intro _ ht => rw [<- ht.2]; intro h; cases h
    | inr hlast => simp at hlast; subst hlast; intro h; cases h

/-- For `d >= 2` and `1 <= r < d`, the run-length triple `[d, r, d]` is a contiguous sublist of
`blockRunLens d`. -/
theorem blockRunLens_contains_triple {d r : Nat} (hr1 : 1 <= r) (hrd : r < d) :
    exists p q, blockRunLens d = p ++ [d, r, d] ++ q := by
  have hd : d = (d - 1) + 1 := by omega
  have hrange : List.range (d - 1) =
      List.range (r - 1) ++ [r - 1] ++ (List.range (d - 1 - r)).map (fun t => t + r) := by
    have h1 := @List.range_add (r - 1) (d - r)
    rw [show r - 1 + (d - r) = d - 1 by omega, show d - r = (d - 1 - r) + 1 by omega,
      List.range_succ_eq_map] at h1
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero] at h1
    have hmap : List.map (fun x => r - 1 + (x + 1)) (List.range (d - 1 - r)) =
        List.map (fun t => t + r) (List.range (d - 1 - r)) := by
      apply List.map_congr_left; intro x _; omega
    rw [hmap] at h1; simpa [List.append_assoc] using h1
  have hnext : exists suf,
      (((List.range (d - 1 - r)).map (fun t => t + r)).map (fun t => [d, t + 1])).flatten ++ [d] =
        d :: suf := by
    cases hrem : d - 1 - r with
    | zero => exact Exists.intro [] rfl
    | succ r' =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.flatten_cons]
      exact Exists.intro _ rfl
  cases hnext with
  | intro suf hsuf =>
    refine Exists.intro (((List.range (r - 1)).map (fun t => [d, t + 1])).flatten) (Exists.intro suf ?_)
    conv => lhs; rw [hd]; dsimp only [blockRunLens, blockRunPrefix]; rw [<- hd]
    rw [hrange, List.map_append, List.map_append, List.flatten_append, List.flatten_append,
      List.append_assoc, List.append_assoc, hsuf]
    simp only [List.map_singleton, List.flatten_singleton, show r - 1 + 1 = r by omega]
    simp [List.append_assoc]

/-- Constructive occurrence of `firstStep m` (`m >= 3`) inside `lowerWord (m - 1)`. -/
theorem firstStep_occurs {m : Nat} (hm : 3 <= m) :
    OccursIn (firstStep m) (lowerWord (m - 1)) := by
  cases blockRunLens_contains_triple (d := m - 1) (r := 1) (Nat.le_refl 1) (by omega) with
  | intro p hp =>
    cases hp with
    | intro q hq =>
      have hsplit : lowerWord (m - 1) =
          (BinChar.b :: encodeRuns (prefixRunLens (m - 2) ++ p)) ++ firstStep m ++
            ([BinChar.b] ++ encodeRuns q ++ [BinChar.a]) := by
        rw [lowerWord_eq_encodeRuns]
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        conv => lhs; rw [hm1]; unfold prefixRunLens; rw [<- hm1, hq]
        unfold firstStep
        simp [encodeRuns, aPow, List.append_assoc]
      rw [hsplit]; exact occursIn_of_append _ _ _

/-- Constructive occurrence of `midStep m (q + 2)` (`q < m - 3`, `m >= 4`) inside `lowerWord (m - 1)`. -/
theorem midStep_occurs {m q : Nat} (hm : 4 <= m) (hq : q < m - 3) :
    OccursIn (midStep m (q + 2)) (lowerWord (m - 1)) := by
  cases blockRunLens_contains_triple (d := m - 1) (r := q + 2) (by omega) (by omega) with
  | intro p hp =>
    cases hp with
    | intro s hs =>
      have hsplit : lowerWord (m - 1) =
          (BinChar.b :: encodeRuns (prefixRunLens (m - 2) ++ p) ++ aPow (m - 2)) ++ midStep m (q + 2) ++
            ([BinChar.b] ++ encodeRuns s ++ [BinChar.a]) := by
        rw [lowerWord_eq_encodeRuns]
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        have ha : aPow (m - 1) = aPow (m - 2) ++ [BinChar.a] := by conv => lhs; rw [hm1, aPow_succ_right]
        conv => lhs; rw [hm1]; unfold prefixRunLens; rw [<- hm1, hs]
        rw [encodeRuns_append, encodeRuns_append, encodeRuns_append, encodeRuns_append]
        have htri : encodeRuns [m - 1, q + 2, m - 1] =
            aPow (m - 2) ++ midStep m (q + 2) ++ [BinChar.b] := by
          unfold encodeRuns midStep
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
          conv => lhs; arg 1; rw [ha]
          simp [List.append_assoc]
        rw [htri]; simp [aPow, List.append_assoc]
      rw [hsplit]; exact occursIn_of_append _ _ _

/-- Explicit non-overlapping occurrence of the final phrase `lastStep m = a b a^{m-1} b a^m b a`
at the boundary between blocks `B_{m-1}` and `B_m` inside the preceding prefix of `s_m` (`m >= 3`). -/
theorem lastStep_occurs_at_block_boundary {m : Nat} (hm : 3 <= m) :
    OccursIn (lastStep m) (lowerWord (m - 1) ++ ((stepPhrases m).take (m - 2)).flatten) := by
  rw [show m - 2 = (m - 3) + 1 by omega, stepPhrases_take_mid hm (q := m - 3) (Nat.le_refl _),
    show m - 3 + 1 = m - 2 by omega]
  have hBm1 : exists pre, blockRunLens (m - 1) = pre ++ [m - 2, m - 1] := by
    have hm1 : m - 1 = (m - 2) + 1 := by omega
    have hm2 : m - 2 = (m - 3) + 1 := by omega
    refine Exists.intro (((List.range (m - 3)).map (fun t => [m - 1, t + 1])).flatten ++ [m - 1]) ?_
    conv => lhs; rw [hm1]; dsimp only [blockRunLens, blockRunPrefix]
    rw [hm2, List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_singleton, List.flatten_singleton, show m - 3 + 1 = m - 2 by omega,
      show m - 2 + 1 = m - 1 by omega]
    simp [List.append_assoc]
  have hBm : exists suf, blockRunPrefix m (m - 2) = [m, 1] ++ suf := by
    unfold blockRunPrefix
    rw [show m - 2 = (m - 3) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.flatten_cons]
    exact Exists.intro _ rfl
  cases hBm1 with
  | intro pre hpre =>
    cases hBm with
    | intro suf hsuf =>
      have hsplit : BinChar.b :: encodeRuns (prefixRunLens (m - 1) ++ blockRunPrefix m (m - 2)) ++ aPow (m - 1) =
          (BinChar.b :: encodeRuns (prefixRunLens (m - 2) ++ pre) ++ aPow (m - 3)) ++ lastStep m ++
            ([BinChar.b] ++ encodeRuns suf ++ aPow (m - 1)) := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        have ha : aPow (m - 2) = aPow (m - 3) ++ [BinChar.a] := by
          rw [show m - 2 = (m - 3) + 1 by omega, aPow_succ_right]
        conv => lhs; rw [hm1]; unfold prefixRunLens; rw [<- hm1, hpre, hsuf]
        rw [encodeRuns_append, encodeRuns_append, encodeRuns_append, encodeRuns_append, encodeRuns_append]
        have hmid : encodeRuns [m - 2, m - 1] ++ encodeRuns [m, 1] =
            aPow (m - 3) ++ lastStep m ++ [BinChar.b] := by
          unfold encodeRuns lastStep
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
          rw [ha]; simp [aPow, List.append_assoc]
        simp only [List.cons_append, List.append_assoc]
        rw [<- List.append_assoc (encodeRuns [m - 2, m - 1]), hmid]
        simp [List.append_assoc]
      rw [hsplit]; exact occursIn_of_append _ _ _

/-- Base case `k = 2`: `lz77No (lowerWord 2) = lowerLZ77 2`. -/
theorem lowerLZ77_two_eq : lz77No (lowerWord 2) = lowerLZ77 2 := rfl

/-- Base case `k = 2` satisfies `IsLZ77No`. -/
theorem lowerLZ77_two_spec : IsLZ77No (lowerWord 2) (lowerLZ77 2) := by
  rw [<- lowerLZ77_two_eq]; exact lz77No_spec (lowerWord 2)

/-- Exact phrase count of `lowerLZ77 k` for `k >= 2`: `2 * z_k = k^2 - k + 8`. -/
theorem lowerLZ77_length {k : Nat} (hk : 2 <= k) :
    2 * (lowerLZ77 k).length = k * k - k + 8 := by
  have hgen : forall n, 2 * (lowerLZ77 (n + 2)).length = (n + 2) * (n + 2) - (n + 2) + 8 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      unfold lowerLZ77
      have hst : (stepPhrases (n + 3)).length = n + 2 := by unfold stepPhrases midSteps; simp
      rw [List.length_append, hst]
      change 2 * ((lowerLZ77 (n + 2)).length + (n + 2)) = (n + 3) * (n + 3) - (n + 3) + 8
      have hsq1 : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      have hsq2 : (n + 3) * (n + 3) = n * n + 6 * n + 9 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      omega
  rw [show k = (k - 2) + 2 by omega]; exact hgen (k - 2)

/-- Final phrase and preceding prefix of `lowerLZ77 k` for `k >= 3`. -/
theorem lowerLZ77_last_info {k : Nat} (hk : 3 <= k) :
    exists hpos : 0 < (lowerLZ77 k).length,
      (lowerLZ77 k)[(lowerLZ77 k).length - 1]'(by omega) = lastStep k /\
      ((lowerLZ77 k).take ((lowerLZ77 k).length - 1)).flatten =
        BinChar.b :: encodeRuns (prefixRunLens (k - 1) ++ blockRunPrefix k (k - 2)) ++ aPow (k - 1) := by
  have hkeq : k = (k - 3) + 3 := by omega
  have hdef : lowerLZ77 k = lowerLZ77 (k - 1) ++ stepPhrases k := by
    conv => lhs; rw [hkeq]; unfold lowerLZ77
    rw [show k - 3 + 2 = k - 1 by omega, <- hkeq]
  have hflat_prev : (lowerLZ77 (k - 1)).flatten = lowerWord (k - 1) := by
    have hgen : forall n, (lowerLZ77 (n + 2)).flatten = lowerWord (n + 2) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        unfold lowerLZ77; rw [List.flatten_append, ih]; exact stepPhrases_flatten (m := n + 3) (by omega)
    rw [show k - 1 = (k - 3) + 2 by omega]; exact hgen (k - 3)
  have hst_len : (stepPhrases k).length = k - 1 := by unfold stepPhrases midSteps; simp; omega
  have hpos : 0 < (lowerLZ77 k).length := by rw [hdef, List.length_append]; omega
  refine Exists.intro hpos (And.intro ?_ ?_)
  . simp only [hdef, List.length_append]
    rw [List.getElem_append_right (by omega)]
    have hst_eq : stepPhrases k = (firstStep k :: midSteps k) ++ [lastStep k] := rfl
    have hml : (firstStep k :: midSteps k).length = k - 2 := by unfold midSteps; simp; omega
    have hst_len2 : ((firstStep k :: midSteps k) ++ [lastStep k]).length = k - 1 := hst_len
    simp only [hst_eq]
    rw [List.getElem_append_right (by omega)]
    simp
  . rw [hdef, List.length_append]
    have htake : (lowerLZ77 (k - 1) ++ stepPhrases k).take
        ((lowerLZ77 (k - 1)).length + (stepPhrases k).length - 1) =
        lowerLZ77 (k - 1) ++ (stepPhrases k).take (k - 2) := by
      rw [List.take_append, List.take_of_length_le (by omega)]; congr 2; omega
    rw [htake, List.flatten_append, hflat_prev, show k - 2 = (k - 3) + 1 by omega,
      stepPhrases_take_mid hk (q := k - 3) (Nat.le_refl _), show k - 3 + 1 = k - 2 by omega]

/-- Exact non-overlapping LZ77 factorization of `s_k` for all `k >= 2` (Eq. (6)). -/
theorem lowerLZ77_spec {k : Nat} (hk : 2 <= k) : IsLZ77No (lowerWord k) (lowerLZ77 k) := by
  have hgen : forall n, IsLZ77No (lowerWord (n + 2)) (lowerLZ77 (n + 2)) := by
    intro n; induction n with
    | zero => exact lowerLZ77_two_spec
    | succ n ih =>
      let m := n + 3
      have hm : 3 <= m := by omega
      change IsLZ77No (lowerWord m) (lowerLZ77 (n + 2) ++ stepPhrases m)
      rw [<- stepPhrases_flatten hm]
      have hPne : Not (lowerLZ77 (n + 2) = []) := by
        intro h; have hl := lowerLZ77_length (k := n + 2) (by omega); rw [h] at hl; simp at hl
      apply isLZ77No_append ih hPne (stepPhrases_nonempty m)
      . intro c rest hQf
        have hc_eq : c = BinChar.a := by
          unfold stepPhrases firstStep at hQf
          rw [show m - 1 = (m - 2) + 1 by omega, aPow_succ_left] at hQf
          simp only [List.flatten_cons, List.cons_append] at hQf
          injection hQf with hc _; exact hc.symm
        subst hc_eq
        cases n with
        | zero =>
          intro hocc
          have hdec : Not (OccursIn [BinChar.b, BinChar.a, BinChar.a, BinChar.b, BinChar.a, BinChar.a]
              [BinChar.b, BinChar.a, BinChar.b, BinChar.a, BinChar.a, BinChar.b, BinChar.a]) := by decide
          exact hdec hocc
        | succ n' =>
          cases lowerLZ77_last_info (k := n' + 3) (by omega) with | intro _ hinfo =>
            rw [hinfo.1, hinfo.2]; intro hocc
            have hpat : lastStep (n' + 3) ++ [BinChar.a] =
                [BinChar.a] ++ (BinChar.b :: encodeRuns [n' + 2, n' + 3] ++ aPow 2) ++ [] := by
              unfold lastStep encodeRuns; simp [aPow, List.append_assoc]
            rw [hpat] at hocc
            cases occursIn_b_encodeRuns_aPow (occursIn_of_sub hocc) with | intro pre hpre =>
            cases hpre with | intro suf hsuf =>
              cases pair_before_large_in_runPrefix (m := n' + 3) (by omega) (n' + 1) (by omega)
                  pre (n' + 2) (n' + 3) suf hsuf.1 (Nat.le_refl _) with
              | inl _ => omega
              | inr hb =>
                cases hb.2 with | intro r hr =>
                  cases hsuf.2 with
                  | inl hnext =>
                    cases hnext with | intro v hv => cases hv with | intro r2 hr2 =>
                      rw [hr] at hr2; injection hr2.1 with hv1 _; omega
                  | inr hend => rw [hr] at hend; cases hend.1
      . intro j hj
        have hst_len : (stepPhrases m).length = m - 1 := by unfold stepPhrases midSteps; simp; omega
        cases j with
        | zero =>
          right
          simp only [List.take_zero, List.flatten_nil, List.append_nil, List.drop_zero,
            stepPhrases, List.getElem_cons_zero]
          refine And.intro (firstStep_occurs hm) (fun q hqpre hqlen hqocc => ?_)
          have htail_a : exists r, (midSteps m ++ [lastStep m]).flatten = BinChar.a :: r := by
            unfold midSteps
            cases hrem : m - 3 with
            | zero => exact Exists.intro _ rfl
            | succ _ =>
              rw [List.range_succ_eq_map, List.map_cons, List.cons_append, List.flatten_cons]
              exact Exists.intro _ rfl
          cases htail_a with | intro r hr =>
            rw [List.flatten_cons, hr] at hqpre
            have hfa_occ : OccursIn (firstStep m ++ [BinChar.a]) (lowerWord (n + 2)) := by
              cases hqocc with
              | intro pos hp => exact Exists.intro pos (occursAt_of_prefix hp (isPrefix_extend_one hqpre hqlen))
            have hpat : firstStep m ++ [BinChar.a] =
                (aPow (m - 1) ++ [BinChar.b, BinChar.a, BinChar.b]) ++ aPow m ++ [] := by
              unfold firstStep; conv => rhs; rw [show m = (m - 1) + 1 by omega, aPow_succ_right]
              simp [List.append_assoc]
            rw [hpat] at hfa_occ
            have ha_occ := occursIn_of_sub hfa_occ; rw [lowerWord_eq_encodeRuns] at ha_occ
            exact not_occursIn_aPow_of_all_lt (N := m) (m := 1)
              (fun r hr => by have := prefixRunLens_mem_le hr; omega) (by omega) ha_occ
        | succ j' =>
          by_cases hmid : j' < m - 3
          . right
            have hget : (stepPhrases m)[j' + 1]'hj = midStep m (j' + 2) := by
              simp only [stepPhrases, midSteps, List.getElem_cons_succ,
                List.getElem_append_left (show j' < ((List.range (m - 3)).map _).length by simp; omega),
                List.getElem_map, List.getElem_range]
            rw [hget]
            refine And.intro (occursIn_append_right (midStep_occurs (by omega) hmid)) (fun q hqpre hqlen hqocc => ?_)
            have hrem_split : ((stepPhrases m).drop (j' + 1)).flatten =
                midStep m (j' + 2) ++ ((stepPhrases m).drop (j' + 2)).flatten := by
              rw [<- List.getElem_cons_drop hj, List.flatten_cons, hget]
            have hnext_a : exists r, ((stepPhrases m).drop (j' + 2)).flatten = BinChar.a :: r := by
              have hj2 : j' + 2 < (stepPhrases m).length := by omega
              rw [<- List.getElem_cons_drop hj2, List.flatten_cons]
              by_cases hmid2 : j' + 1 < m - 3
              . have hg2 : (stepPhrases m)[j' + 2]'hj2 = midStep m (j' + 3) := by
                  simp only [stepPhrases, midSteps, List.getElem_cons_succ,
                    List.getElem_append_left (show j' + 1 < ((List.range (m - 3)).map _).length by simp; omega),
                    List.getElem_map, List.getElem_range]
                rw [hg2]; exact Exists.intro _ rfl
              . have hg2 : (stepPhrases m)[j' + 2]'hj2 = lastStep m := by
                  simp only [stepPhrases, midSteps, List.getElem_cons_succ,
                    List.getElem_append_right (show ((List.range (m - 3)).map _).length <= j' + 1 by simp; omega)]
                  simp [show j' + 1 - (m - 3) = 0 by omega]
                rw [hg2]; exact Exists.intro _ rfl
            cases hnext_a with | intro r hr =>
              rw [hrem_split, hr] at hqpre
              have hma_occ : OccursIn (midStep m (j' + 2) ++ [BinChar.a])
                  (lowerWord (n + 2) ++ ((stepPhrases m).take (j' + 1)).flatten) := by
                cases hqocc with
                | intro pos hp => exact Exists.intro pos (occursAt_of_prefix hp (isPrefix_extend_one hqpre hqlen))
              rw [show n + 2 = m - 1 by omega, stepPhrases_take_mid hm (by omega)] at hma_occ
              have hpat : midStep m (j' + 2) ++ [BinChar.a] =
                  [BinChar.a] ++ (BinChar.b :: encodeRuns [j' + 2] ++ aPow m) ++ [] := by
                unfold midStep encodeRuns; conv => rhs; rw [show m = (m - 1) + 1 by omega, aPow_succ_right]
                simp [List.append_assoc]
              rw [hpat] at hma_occ
              cases occursIn_b_encodeRuns_aPow (occursIn_of_sub hma_occ) with | intro pre hpre =>
              cases hpre with | intro suf hsuf =>
                cases hsuf.2 with
                | inr _ => omega
                | inl hnext =>
                  cases hnext with | intro v hv => cases hv with | intro rest2 hr2 =>
                    have hsp : prefixRunLens (m - 1) ++ blockRunPrefix m (j' + 1) =
                        pre ++ [j' + 2, v] ++ rest2 := by rw [hsuf.1, hr2.1]; simp [List.append_assoc]
                    cases pair_before_large_in_runPrefix (m := m) (by omega) (j' + 1) (by omega)
                        pre (j' + 2) v rest2 hsp hr2.2 with | inl _ => omega | inr _ => omega
          . right
            have hget : (stepPhrases m)[j' + 1]'hj = lastStep m := by
              simp only [stepPhrases, midSteps, List.getElem_cons_succ,
                List.getElem_append_right (show ((List.range (m - 3)).map _).length <= j' by simp; omega)]
              simp [show j' - (m - 3) = 0 by omega]
            have hdrop_eq : ((stepPhrases m).drop (j' + 1)).flatten = lastStep m := by
              rw [<- List.getElem_cons_drop hj, List.flatten_cons, hget, List.drop_eq_nil_iff.mpr (by omega)]; simp
            rw [hget, hdrop_eq]
            refine And.intro ?_ (fun q hqpre hqlen _ => by have := isPrefix_length_le hqpre; omega)
            rw [show n + 2 = m - 1 by omega, show j' + 1 = m - 2 by omega]
            exact lastStep_occurs_at_block_boundary hm
  rw [show k = (k - 2) + 2 by omega]; exact hgen (k - 2)

/-- Theorem 22 of Karkkainen et al. (STACS 2017): for every `k >= 2`, the binary word
`s_k = B_0 ... B_k a` satisfies `2 * m_k = k^2 + k + 4`, `2 * z_k = k^2 - k + 8`,
`m_k - z_k = k - 2`, and the pure-`Nat` `Theta(sqrt(z_k))` gap bounds. -/
theorem thm22_lower_bound {k : Nat} (hk : 2 <= k)
    {R : List (LyndonRun BinChar)} {P : List (List BinChar)}
    (hR : IsLyndonRuns (lowerWord k) R) (hP : IsLZ77No (lowerWord k) P) :
    R = lowerLyndonRuns k /\ P = lowerLZ77 k /\
    2 * R.length = k * k + k + 4 /\ 2 * P.length = k * k - k + 8 /\
    R.length = P.length + (k - 2) /\
    (R.length - P.length) * (R.length - P.length) <= 2 * P.length /\
    (4 <= k -> 2 * P.length <= 5 * (R.length - P.length) * (R.length - P.length)) := by
  have hReq : R = lowerLyndonRuns k := lyndonRuns_unique hR (lowerLyndonRuns_spec k)
  have hPeq : P = lowerLZ77 k := isLZ77No_unique hP (lowerLZ77_spec hk)
  have hm := lowerLyndonRuns_length k; have hz := lowerLZ77_length hk
  rw [<- hReq] at hm; rw [<- hPeq] at hz
  have hk_le : k <= k * k := by have := Nat.mul_le_mul_left k (show 1 <= k by omega); simpa using this
  have hdiff : R.length = P.length + (k - 2) := by omega
  have hsub : R.length - P.length = k - 2 := by omega
  refine And.intro hReq (And.intro hPeq (And.intro hm (And.intro hz (And.intro hdiff ?_))))
  cases (Exists.intro (k - 2) (by omega) : exists d, k = d + 2) with
  | intro d hd =>
    subst hd; rw [hsub, hz]; simp only [Nat.add_sub_cancel]
    have hsq : (d + 2) * (d + 2) = d * d + 4 * d + 4 := by rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    refine And.intro (by omega) (fun hk4 => ?_)
    have hdd : 2 * d <= d * d := Nat.mul_le_mul_right d (by omega)
    have h4 : 4 <= d * d := by omega
    rw [Nat.mul_assoc]; omega

/-! ## Section 5: Negative Controls (`NC1..NC4`) and Unified Atlas -/

/-- Specification of the greedy self-overlapping LZ77 factorization `s = p_1 ... p_z`,
where each phrase at `pos` copies from any earlier start `q < pos` (permitting self-overlap). -/
def IsLZ77Ov {alpha : Type} (s : List alpha) (P : List (List alpha)) : Prop :=
  P.flatten = s /\
    (forall p, Membership.mem P p -> Not (p = [])) /\
    forall t (ht : t < P.length),
      let pos := (P.take t).flatten.length
      let rem := (P.drop t).flatten
      let p := P[t]'ht
      (p.length = 1 /\ forall q, q < pos -> Not (OccursAt s p q)) \/
      ((exists q, q < pos /\ OccursAt s p q) /\
        forall q_word, IsPrefix q_word rem -> p.length < q_word.length ->
          forall q, q < pos -> Not (OccursAt s q_word q))

/-- Negative Control 1 (`NC1`): on `s = []`, `m = 0` and `z = 0`, so `m <= 2 * z` holds
while strict `m < 2 * z` fails, proving the non-empty guard of Theorem 1 is necessary. -/
theorem nc1_empty_string_strict_fails :
    (lyndonRuns ([] : List BinChar)).length = 0 /\
    (lz77No ([] : List BinChar)).length = 0 /\
    (lyndonRuns ([] : List BinChar)).length <= 2 * (lz77No ([] : List BinChar)).length /\
    Not ((lyndonRuns ([] : List BinChar)).length < 2 * (lz77No ([] : List BinChar)).length) :=
  thm1_empty_witness (alpha := BinChar)

/-- Negative Control 2 (`NC2`): on `k = 0` (`s_0 = ba`) and `k = 1` (`s_1 = baba`), the
`k >= 2` LZ77 formula `2 * z_k = k^2 - k + 8` fails (`z_0 = 2 != 4`, `z_1 = 3 != 4`),
proving the `k >= 2` hypothesis of Theorem 22 is necessary. -/
theorem nc2_small_k_formula_fails :
    (lyndonRuns (lowerWord 0)).length = 2 /\
    (lz77No (lowerWord 0)).length = 2 /\
    Not (2 * (lz77No (lowerWord 0)).length = 0 * 0 - 0 + 8) /\
    (lyndonRuns (lowerWord 1)).length = 3 /\
    (lz77No (lowerWord 1)).length = 3 /\
    Not (2 * (lz77No (lowerWord 1)).length = 1 * 1 - 1 + 8) := by
  have hm0 : (lyndonRuns (lowerWord 0)).length = 2 := by
    rw [lyndonRuns_unique (lyndonRuns_spec (lowerWord 0)) (lowerLyndonRuns_spec 0)]; rfl
  have hm1 : (lyndonRuns (lowerWord 1)).length = 3 := by
    rw [lyndonRuns_unique (lyndonRuns_spec (lowerWord 1)) (lowerLyndonRuns_spec 1)]; rfl
  have hz0 : lz77No (lowerWord 0) = [[BinChar.b], [BinChar.a]] := rfl
  have hz1 : lz77No (lowerWord 1) = [[BinChar.b], [BinChar.a], [BinChar.b, BinChar.a]] := rfl
  rw [hm0, hm1, hz0, hz1]
  exact And.intro rfl (And.intro rfl (And.intro (by decide) (And.intro rfl (And.intro rfl (by decide)))))

/-- Negative Control 3 (`NC3`): on `s_3`, `m_3 = 8 > 7 = z_3`, proving Lyndon factorization
size can strictly exceed non-overlapping LZ77 size. -/
theorem nc3_lyndon_exceeds_lz77_witness :
    (lyndonRuns (lowerWord 3)).length = 8 /\
    (lz77No (lowerWord 3)).length = 7 /\
    (lz77No (lowerWord 3)).length < (lyndonRuns (lowerWord 3)).length /\
    (lyndonRuns (lowerWord 3)).length < 2 * (lz77No (lowerWord 3)).length := by
  have h := thm22_lower_bound (k := 3) (by omega)
    (lyndonRuns_spec (lowerWord 3)) (lz77No_spec (lowerWord 3))
  have hm : (lyndonRuns (lowerWord 3)).length = 8 := by have := h.2.2.1; omega
  have hz : (lz77No (lowerWord 3)).length = 7 := by have := h.2.2.2.1; omega
  omega

/-- Concrete string `"abaabaa"` for Negative Control 4. -/
def nc4Word : List BinChar :=
  [BinChar.a, BinChar.b, BinChar.a, BinChar.a, BinChar.b, BinChar.a, BinChar.a]

/-- Explicit Lyndon runs of `"abaabaa"`: `(ab)^1 (aab)^1 (a)^2`. -/
def nc4Runs : List (LyndonRun BinChar) :=
  [{ word := [BinChar.a, BinChar.b], exp := 1 },
   { word := [BinChar.a, BinChar.a, BinChar.b], exp := 1 },
   { word := [BinChar.a], exp := 2 }]

/-- Explicit self-overlapping LZ77 factorization of `"abaabaa"`: `a | b | a | abaa`. -/
def nc4LZ77Ov : List (List BinChar) :=
  [[BinChar.a], [BinChar.b], [BinChar.a], [BinChar.a, BinChar.b, BinChar.a, BinChar.a]]

/-- Negative Control 4 (`NC4`): on `"abaabaa"`, `(F_1, F_2) = (aab, aa)` forms a tandem domain
whose associated interval is `(4, 7)` (`"baa"`). Non-overlapping LZ77 has a phrase boundary in
`[4, 7)` (Lemma 11), whereas self-overlapping LZ77 `a | b | a | abaa` has zero boundaries in
`[4, 7)`, proving non-overlappingness is required for Lemma 11. -/
theorem nc4_overlapping_lz77_breaks_tandem_boundary :
    IsLyndonRuns nc4Word nc4Runs /\
    IsTandemDomain nc4Word nc4Runs 1 1 /\
    tandemAssocInterval nc4Word nc4Runs 1 1 = (4, 7) /\
    IsLZ77Ov nc4Word nc4LZ77Ov /\
    boundaryCount nc4LZ77Ov 4 7 = 0 /\
    1 <= boundaryCount (lz77No nc4Word) 4 7 := by
  have hR : IsLyndonRuns nc4Word nc4Runs := by
    refine And.intro rfl (And.intro ?_ ?_)
    . intro r hr; simp [nc4Runs] at hr
      cases hr with
      | inl h0 => subst h0; exact And.intro (isLyndon_aPow_b 1) (Nat.le_refl 1)
      | inr h1 =>
        cases h1 with
        | inl h2 => subst h2; exact And.intro (isLyndon_aPow_b 2) (Nat.le_refl 1)
        | inr h3 => subst h3; exact And.intro (isLyndon_singleton BinChar.a) (by decide)
    . exact And.intro (lexLt_aPow_b (p := 2) (q := 1) [] [] (by omega))
        (And.intro (Or.inr (And.intro rfl trivial)) trivial)
  have htan : IsTandemDomain nc4Word nc4Runs 1 1 :=
    And.intro (Nat.le_refl 1) (And.intro (by decide) (by decide))
  have hint : tandemAssocInterval nc4Word nc4Runs 1 1 = (4, 7) := by decide
  have hov : IsLZ77Ov nc4Word nc4LZ77Ov := by
    refine And.intro rfl (And.intro ?_ ?_)
    . intro p hp; simp [nc4LZ77Ov] at hp; rcases hp with rfl | rfl | rfl | rfl <;> intro h <;> cases h
    . intro t ht; have ht4 : t < 4 := ht
      cases t with
      | zero => left; exact And.intro rfl (fun q hq => by simp [nc4LZ77Ov] at hq)
      | succ t1 =>
        cases t1 with
        | zero =>
          left; refine And.intro rfl (fun q hq hocc => ?_)
          have hq0 : q = 0 := by simp [nc4LZ77Ov] at hq; omega
          subst hq0; exact (by decide : Not (OccursAt nc4Word [BinChar.b] 0)) hocc
        | succ t2 =>
          cases t2 with
          | zero =>
            right
            have hp2 : nc4LZ77Ov[2]'ht = [BinChar.a] := rfl
            have hpos2 : (nc4LZ77Ov.take 2).flatten.length = 2 := rfl
            have hrem2 : (nc4LZ77Ov.drop 2).flatten =
                [BinChar.a] ++ BinChar.a :: [BinChar.b, BinChar.a, BinChar.a] := rfl
            rw [hp2, hpos2, hrem2]
            refine And.intro (Exists.intro 0 (And.intro (by omega) (by decide))) (fun qw hpre hlen q hq hocc => ?_)
            have haa := occursAt_of_prefix hocc (isPrefix_extend_one hpre hlen)
            cases (show q = 0 \/ q = 1 by omega) with
            | inl h0 => subst h0; exact (by decide : Not (OccursAt nc4Word [BinChar.a, BinChar.a] 0)) haa
            | inr h1 => subst h1; exact (by decide : Not (OccursAt nc4Word [BinChar.a, BinChar.a] 1)) haa
          | succ t3 =>
            cases t3 with
            | zero =>
              right
              have hp3 : nc4LZ77Ov[3]'ht = [BinChar.a, BinChar.b, BinChar.a, BinChar.a] := rfl
              have hpos3 : (nc4LZ77Ov.take 3).flatten.length = 3 := rfl
              have hrem3 : (nc4LZ77Ov.drop 3).flatten = [BinChar.a, BinChar.b, BinChar.a, BinChar.a] := rfl
              rw [hp3, hpos3, hrem3]
              refine And.intro (Exists.intro 0 (And.intro (by omega) (by decide))) ?_
              intro qw hpre hlen _ _; have := isPrefix_length_le hpre; omega
            | succ _ => omega
  have hbc_ov : boundaryCount nc4LZ77Ov 4 7 = 0 := by decide
  have hbc_no : 1 <= boundaryCount (lz77No nc4Word) 4 7 := by
    have h11 := lemma11_tandem_boundary hR (lz77No_spec nc4Word) htan; rwa [hint] at h11
  exact And.intro hR (And.intro htan (And.intro hint (And.intro hov (And.intro hbc_ov hbc_no))))

/-- Unified atlas bundling Theorems 1 and 22 with all four negative controls (`NC1..NC4`)
for Karkkainen et al. (STACS 2017). -/
structure KarkkainenKN17Atlas : Prop where
  -- Theorem 1 (non-empty): `m < 2 * z` for every non-empty string over any ordered alphabet.
  thm1_nonempty : forall {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
      {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)},
      Not (s = []) -> IsLyndonRuns s R -> IsLZ77No s P -> R.length < 2 * P.length
  -- Theorem 1 (universal): `m <= 2 * z` for every string (including empty).
  thm1_all : forall {alpha : Type} [AlphabetOrder alpha] [DecidableEq alpha]
      {s : List alpha} {R : List (LyndonRun alpha)} {P : List (List alpha)},
      IsLyndonRuns s R -> IsLZ77No s P -> R.length <= 2 * P.length
  -- Theorem 22: binary lower-bound family `s_k` (`k >= 2`) with exact `m_k`, `z_k`, and `Theta(sqrt(z_k))` gap.
  thm22_family : forall (k : Nat), 2 <= k ->
      forall (R : List (LyndonRun BinChar)) (P : List (List BinChar)),
        IsLyndonRuns (lowerWord k) R -> IsLZ77No (lowerWord k) P ->
        2 * R.length = k * k + k + 4 /\ 2 * P.length = k * k - k + 8 /\
        R.length = P.length + (k - 2) /\
        (R.length - P.length) * (R.length - P.length) <= 2 * P.length /\
        (4 <= k -> 2 * P.length <= 5 * (R.length - P.length) * (R.length - P.length))
  -- Explicit non-overlapping `B_{k-1}/B_k` boundary occurrence of the final LZ77 phrase (`k >= 3`).
  thm22_final_phrase_boundary : forall k, 3 <= k ->
      OccursIn (lastStep k) (lowerWord (k - 1) ++ ((stepPhrases k).take (k - 2)).flatten)
  -- NC1: empty string `s = []` breaks strict `m < 2 * z`.
  nc1_empty : (lyndonRuns ([] : List BinChar)).length = 0 /\ (lz77No ([] : List BinChar)).length = 0 /\
      Not ((lyndonRuns ([] : List BinChar)).length < 2 * (lz77No ([] : List BinChar)).length)
  -- NC2: `k = 0, 1` violate the `k >= 2` LZ77 size formula.
  nc2_small_k : Not (2 * (lz77No (lowerWord 0)).length = 0 * 0 - 0 + 8) /\
      Not (2 * (lz77No (lowerWord 1)).length = 1 * 1 - 1 + 8)
  -- NC3: `s_3` achieves `m_3 = 8 > 7 = z_3`.
  nc3_exceeds : (lyndonRuns (lowerWord 3)).length = 8 /\ (lz77No (lowerWord 3)).length = 7 /\
      (lz77No (lowerWord 3)).length < (lyndonRuns (lowerWord 3)).length
  -- NC4: self-overlapping LZ77 breaks Lemma 11 on `"abaabaa"` tandem `(4, 7)`.
  nc4_overlap : IsLyndonRuns nc4Word nc4Runs /\ IsTandemDomain nc4Word nc4Runs 1 1 /\
      tandemAssocInterval nc4Word nc4Runs 1 1 = (4, 7) /\ IsLZ77Ov nc4Word nc4LZ77Ov /\
      boundaryCount nc4LZ77Ov 4 7 = 0 /\ 1 <= boundaryCount (lz77No nc4Word) 4 7

/-- Master unified atlas theorem for Karkkainen et al. (STACS 2017): Theorems 1 and 22
together with all four boundary/necessity negative controls `NC1..NC4`. -/
theorem karkkainenKN17_atlas : KarkkainenKN17Atlas :=
  { thm1_nonempty := fun hne hR hP => thm1_upper_bound_nonempty hne hR hP
    thm1_all := fun hR hP => thm1_upper_bound_all hR hP
    thm22_family := fun _ hk _ _ hR hP =>
      let h := thm22_lower_bound hk hR hP
      And.intro h.2.2.1 (And.intro h.2.2.2.1 (And.intro h.2.2.2.2.1 h.2.2.2.2.2))
    thm22_final_phrase_boundary := fun _ hk => lastStep_occurs_at_block_boundary hk
    nc1_empty := let h := nc1_empty_string_strict_fails; And.intro h.1 (And.intro h.2.1 h.2.2.2)
    nc2_small_k := let h := nc2_small_k_formula_fails; And.intro h.2.2.1 h.2.2.2.2.2
    nc3_exceeds := let h := nc3_lyndon_exceeds_lz77_witness; And.intro h.1 (And.intro h.2.1 h.2.2.1)
    nc4_overlap := nc4_overlapping_lz77_breaks_tandem_boundary }

end PNP.KarkkainenKN17LyndonLZSizeAtlas
