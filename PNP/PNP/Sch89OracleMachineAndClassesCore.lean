/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Clocked Oracle Programs, `BP` Operator, and Lowness Definitions (Schöning 1989 Core)

This module lays the concrete computational foundation for Uwe Schöning,
*"Probabilistic complexity classes and lowness"*, *Journal of Computer and System Sciences*
**39**(1):84–100, 1989 (`doi:10.1016/0022-0000(89)90020-2`; preliminary version in *2nd Annual
Structure in Complexity Theory Conference (SCT '87)*, pp. 2–8, 1987,
`doi:10.1109/psct.1987.10319246`):

1. **Section 1 — Binary Codecs & Word Combinatorics:**
   - Self-delimiting unary (`unary`/`parseUnary`), pairing (`pairWord`/`unpairWord`/`fstWord`/
     `sndWord`), word-list encoding (`encodeWordList`/`decodeWordList`/`nthWord`), uniform `m`-bit
     enumeration (`wordsOfLen`), bitwise XOR (`wordXor`), block slicing (`sliceBlock`), and pair
     folding (`foldPairs`).
2. **Section 2 — Concrete Clocked Polynomial-Time Oracle Programs:**
   - Countable inductive ASTs `OracleWordProg` and `OracleBoolProg` with operational step counters
     (`stepsW`/`stepsB`), query traces (`queriesW`/`queriesB`), syntactic oracle-freeness
     (`WordProg`/`BoolProg`), oracle-agreement locality (`eval_and_queries_congr_mutual`),
     automatic uniform polynomial bounds (`poly_bounds_mutual`), environment-passing oracle
     substitution (`substW`/`substB`), and query-trace verification
     (`checkQueriesW`/`checkQueriesB`).
3. **Section 3 — Concrete Clocked Complexity Classes, `BP·𝒞`, and Arbitrary-Oracle `Low(𝒞)`:**
   - Concrete clocked classes `InP`, `InNP`, `InCoNP`, `InSigmaP`, `InPiP`, `InPH`, parameterized
     probabilistic operator `InBPGap ε C`, `InBP C := InBPGap (1/4) C`, relativized `InBPRel`,
     `InBPP`, `InAM`, `InCoAM`, and arbitrary-oracle lowness `IsLowFor Class A` (without assuming
     `A ∈ NP`).
-/

set_option autoImplicit false

namespace PNP.Sch89

/-! ## Section 1: Binary Codecs and Word Combinatorics -/

/-- Binary strings over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- The everywhere-`false` empty oracle. -/
def emptyOracle : Word → Bool := fun _ => false

/-- Self-delimiting unary encoding `1^n 0` of a natural number `n`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact bit-length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parses a leading `unary n` prefix, returning `some (n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]; rfl

/-- Soundness of `parseUnary`: any successful parse splits `xs` as `unary n ++ rest`. -/
theorem parseUnary_sound :
    ∀ {xs : Word} {n : Nat} {rest : Word}, parseUnary xs = some (n, rest) → xs = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: _, _, _, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: _, _, _, h => by
    simp only [parseUnary, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨m, r⟩, hm, hp⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    have ih := parseUnary_sound hm
    simp only [unary, List.replicate_succ, List.cons_append] at ih ⊢
    exact congrArg (List.cons true) ih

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
  simp only [pairWord, List.length_append, unary_length]; omega

/-- Round-trip law: `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) : unpairWord (pairWord x w) = some (x, w) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  have hle : x.length ≤ (x ++ w).length := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]

/-- Exact first projection on `pairWord x w`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by simp [fstWord]

/-- Exact second projection on `pairWord x w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by simp [sndWord]

/-- `fstWord xs` is never longer than `xs`. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord unpairWord
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
    rcases p with ⟨n, rest⟩
    have hsound := parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [List.length_take, Nat.min_eq_left hle]
      have : xs.length = n + 1 + rest.length := by
        rw [hsound, List.length_append, unary_length]
      omega
    · simp

/-- `sndWord xs` is never longer than `xs`. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord unpairWord
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
    rcases p with ⟨n, rest⟩
    have hsound := parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [List.length_drop]
      have : xs.length = n + 1 + rest.length := by
        rw [hsound, List.length_append, unary_length]
      omega
    · simp

/-- Self-delimiting encoding of a finite list of words. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Fuel-bounded decoder for `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
    match unpairWord xs with
    | none => []
    | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Decodes a binary word into a list of words (inverse to `encodeWordList`). -/
def decodeWordList (xs : Word) : List Word := decodeWordListAux xs.length xs

private theorem decodeWordListAux_eq_of_ge :
    ∀ {f₁ f₂ : Nat} {xs : Word}, xs.length ≤ f₁ → xs.length ≤ f₂ →
      decodeWordListAux f₁ xs = decodeWordListAux f₂ xs
  | 0, f₂, xs, h1, _ => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)
    cases f₂ <;> simp [decodeWordListAux, unpairWord, parseUnary]
  | f₁ + 1, 0, xs, _, h2 => by
    obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)
    simp [decodeWordListAux, unpairWord, parseUnary]
  | f₁ + 1, f₂ + 1, xs, h1, h2 => by
    simp only [decodeWordListAux]
    cases hu : unpairWord xs with
    | none => rfl
    | some p =>
      rcases p with ⟨w, rest⟩
      have hlt : rest.length < xs.length := by
        unfold unpairWord at hu
        cases hp : parseUnary xs with
        | none => simp [hp] at hu
        | some q =>
          rcases q with ⟨n, r⟩
          simp only [hp] at hu
          split_ifs at hu with hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          have hs := parseUnary_sound hp
          have hlen : xs.length = n + 1 + r.length := by
            rw [hs, List.length_append, unary_length]
          simp only [List.length_drop]; omega
      exact congrArg (w :: ·) (decodeWordListAux_eq_of_ge (by omega) (by omega))

/-- Exact round-trip law: `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList : ∀ ws : List Word,
    decodeWordList (encodeWordList ws) = ws
  | [] => rfl
  | w :: ws => by
    unfold decodeWordList
    have hlen : (encodeWordList (w :: ws)).length =
        2 * w.length + (encodeWordList ws).length + 1 := by
      simp [encodeWordList]
    rw [hlen]
    simp only [decodeWordListAux, encodeWordList, unpairWord_pairWord]
    exact congrArg (w :: ·)
      ((decodeWordListAux_eq_of_ge (by omega) (Nat.le_refl _)).trans
        (decodeWordList_encodeWordList ws))

/-- Length of `encodeWordList ws` bounded by `ws.length * (2 * M + 1)` when all entries have length `≤ M`. -/
theorem encodeWordList_length_le {M : Nat} : ∀ {ws : List Word},
    (∀ w ∈ ws, w.length ≤ M) → (encodeWordList ws).length ≤ ws.length * (2 * M + 1)
  | [], _ => Nat.zero_le _
  | w :: ws, h => by
    have hw := h w (List.mem_cons_self ..)
    have hws := encodeWordList_length_le (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [encodeWordList, pairWord_length, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem decodeWordListAux_length_and_mem_le :
    ∀ (fuel : Nat) (xs : Word),
      (decodeWordListAux fuel xs).length ≤ xs.length ∧
      ∀ w ∈ decodeWordListAux fuel xs, w.length ≤ xs.length
  | 0, _ => ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | fuel + 1, xs => by
    simp only [decodeWordListAux]
    cases hu : unpairWord xs with
    | none => exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    | some p =>
      rcases p with ⟨w, rest⟩
      have hbd : w.length ≤ xs.length ∧ rest.length + 1 ≤ xs.length := by
        unfold unpairWord at hu
        cases hp : parseUnary xs with
        | none => simp [hp] at hu
        | some q =>
          rcases q with ⟨n, r⟩
          simp only [hp] at hu
          split_ifs at hu with hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl⟩
          have hs := parseUnary_sound hp
          have hlen : xs.length = n + 1 + r.length := by
            rw [hs, List.length_append, unary_length]
          simp only [List.length_take, List.length_drop, Nat.min_eq_left hle]
          omega
      obtain ⟨ihL, ihM⟩ := decodeWordListAux_length_and_mem_le fuel rest
      refine ⟨by simp only [List.length_cons]; omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hbd.1
      · exact (ihM u hu').trans (by omega)

/-- The decoded list has at most `xs.length` entries. -/
theorem decodeWordList_length_le (xs : Word) : (decodeWordList xs).length ≤ xs.length :=
  (decodeWordListAux_length_and_mem_le xs.length xs).1

/-- Every entry of `decodeWordList xs` has length at most `xs.length`. -/
theorem decodeWordList_mem_length_le {xs w : Word} (h : w ∈ decodeWordList xs) :
    w.length ≤ xs.length :=
  (decodeWordListAux_length_and_mem_le xs.length xs).2 w h

/-- The `i`-th entry of `decodeWordList xs`, defaulting to `[]` if out of bounds. -/
def nthWord (xs : Word) (i : Nat) : Word := (decodeWordList xs).getD i []

/-- `nthWord xs i` is never longer than `xs`. -/
theorem nthWord_length_le (xs : Word) (i : Nat) : (nthWord xs i).length ≤ xs.length := by
  unfold nthWord
  cases h : (decodeWordList xs)[i]? with
  | none => simp [List.getD_eq_getElem?_getD, h]
  | some w =>
    simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]
    exact decodeWordList_mem_length_le (List.mem_of_getElem? h)

/-- Extracts the `j`-th contiguous `R`-bit block from `r`. -/
def sliceBlock (r : Word) (R j : Nat) : Word := (r.drop (j * R)).take R

/-- Length of `sliceBlock r R j` is always at most `R`. -/
theorem sliceBlock_length_le (r : Word) (R j : Nat) : (sliceBlock r R j).length ≤ R := by
  simp [sliceBlock]

/-- Exact length of `sliceBlock r R j` when `(j + 1) * R ≤ r.length`. -/
theorem sliceBlock_length_eq {r : Word} {R j : Nat} (h : (j + 1) * R ≤ r.length) :
    (sliceBlock r R j).length = R := by
  simp only [sliceBlock, List.length_take, List.length_drop]
  rw [Nat.succ_mul] at h; omega

/-- Folds a list of words onto base word `x` via `pairWord`. -/
def foldPairs (x : Word) (ws : List Word) : Word := ws.foldl pairWord x

/-- Folding onto an appended singleton pairs the new word at the end. -/
@[simp] theorem foldPairs_append_singleton (x : Word) (ws : List Word) (w : Word) :
    foldPairs x (ws ++ [w]) = pairWord (foldPairs x ws) w := by
  simp [foldPairs]

/-- Enumerates all binary words of exact length `m` without duplicates. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 => (wordsOfLen m).map (false :: ·) ++ (wordsOfLen m).map (true :: ·)

/-- `wordsOfLen m` contains exactly `2 ^ m` words. -/
@[simp] theorem wordsOfLen_length (m : Nat) : (wordsOfLen m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership in `wordsOfLen m` is exact length equality `w.length = m`. -/
@[simp] theorem mem_wordsOfLen_iff (m : Nat) (w : Word) : w ∈ wordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hlen, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hlen, rfl⟩

/-- `wordsOfLen m` has no duplicate entries. -/
theorem wordsOfLen_nodup (m : Nat) : (wordsOfLen m).Nodup := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨u, _, rfl⟩; rcases hy with ⟨v, _, rfl⟩
    intro heq; cases heq

/-- Concatenating `wordsOfLen a` and `wordsOfLen b` produces `wordsOfLen (a + b)` cleanly. -/
theorem wordsOfLen_add_eq_flatMap (a b : Nat) :
    wordsOfLen (a + b) = (wordsOfLen a).flatMap fun u => (wordsOfLen b).map (u ++ ·) := by
  induction a with
  | zero => simp [wordsOfLen]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [wordsOfLen, ih, List.flatMap_append, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

/-- Prefix-projection counting: filtering `wordsOfLen (a + b)` by a predicate depending only on
the first `a` bits multiplies the count on `wordsOfLen a` by `2 ^ b`. -/
theorem filter_wordsOfLen_take_add (P : Word → Bool) (a b : Nat) :
    ((wordsOfLen (a + b)).filter fun r => P (r.take a)).length =
      ((wordsOfLen a).filter P).length * 2 ^ b := by
  rw [wordsOfLen_add_eq_flatMap, List.filter_flatMap]
  have hgen : ∀ l : List Word, (∀ u ∈ l, u.length = a) →
      (l.flatMap fun u => ((wordsOfLen b).map (u ++ ·)).filter fun r => P (r.take a)).length =
        (l.filter P).length * 2 ^ b := by
    intro l hl
    induction l with
    | nil => simp
    | cons u us ih =>
      have hu : u.length = a := hl u (List.mem_cons_self ..)
      have hus := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      simp only [List.flatMap_cons, List.length_append, List.filter_cons, hus]
      have htake : ∀ v : Word, (u ++ v).take a = u := fun v => by
        rw [List.take_append_of_le_length (le_of_eq hu.symm), ← hu, List.take_length]
      have hmap : (((wordsOfLen b).map (u ++ ·)).filter fun r => P (r.take a)).length =
          if P u then 2 ^ b else 0 := by
        rw [List.filter_map]
        have hcomp : (fun v => P ((u ++ v).take a)) = (fun _ => P u) := funext fun v => by
          rw [htake v]
        simp only [Function.comp_def, htake]
        cases P u <;> simp
      rw [hmap]
      cases P u <;> simp [Nat.succ_mul, Nat.add_comm]
  exact hgen (wordsOfLen a) (fun u hu => (mem_wordsOfLen_iff a u).mp hu)

/-- Bitwise XOR of two binary words. -/
def wordXor (u v : Word) : Word := List.zipWith Bool.xor u v

/-- Length of `wordXor u v` equals `min u.length v.length`. -/
@[simp] theorem wordXor_length (u v : Word) : (wordXor u v).length = min u.length v.length := by
  simp [wordXor]

/-- Self-inverse law of `wordXor` on equal-length words. -/
theorem wordXor_right_cancel {u v : Word} (h : u.length = v.length) :
    wordXor (wordXor u v) v = u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [wordXor]
  | cons a us ih =>
    cases v with
    | nil => simp at h
    | cons b vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [wordXor, List.zipWith_cons_cons, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact congrArg (List.cons a) (ih h)

/-- Commutativity of `wordXor`. -/
theorem wordXor_comm (u v : Word) : wordXor u v = wordXor v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a us ih =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [wordXor, List.zipWith_cons_cons, Bool.xor_comm a b]
      exact congrArg _ (ih vs)

/-- Filtering `wordsOfLen m` under an XOR shift `r ↦ wordXor r u` preserves the exact count
whenever `u.length = m`. -/
theorem filter_wordsOfLen_wordXor (P : Word → Bool) {m : Nat} {u : Word} (hu : u.length = m) :
    ((wordsOfLen m).filter fun r => P (wordXor r u)).length =
      ((wordsOfLen m).filter P).length := by
  have hnodup₁ : ((wordsOfLen m).filter fun r => P (wordXor r u)).Nodup :=
    (wordsOfLen_nodup m).filter _
  have hnodup₂ : ((wordsOfLen m).filter P).Nodup := (wordsOfLen_nodup m).filter _
  have hle₁ : ((wordsOfLen m).filter fun r => P (wordXor r u)).length ≤
      ((wordsOfLen m).filter P).length := by
    have hinj : ∀ r₁ ∈ (wordsOfLen m).filter (fun r => P (wordXor r u)),
        ∀ r₂ ∈ (wordsOfLen m).filter (fun r => P (wordXor r u)),
          wordXor r₁ u = wordXor r₂ u → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁.length = m := (mem_wordsOfLen_iff m r₁).mp (List.mem_filter.mp hr₁).1
      have h2 : r₂.length = m := (mem_wordsOfLen_iff m r₂).mp (List.mem_filter.mp hr₂).1
      calc r₁ = wordXor (wordXor r₁ u) u := (wordXor_right_cancel (h1.trans hu.symm)).symm
        _ = wordXor (wordXor r₂ u) u := by rw [heq]
        _ = r₂ := wordXor_right_cancel (h2.trans hu.symm)
    have hsub : (((wordsOfLen m).filter fun r => P (wordXor r u)).map (wordXor · u)) ⊆
        (wordsOfLen m).filter P := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
      rcases List.mem_filter.mp hr with ⟨hrm, hrp⟩
      have hrl : r.length = m := (mem_wordsOfLen_iff m r).mp hrm
      exact List.mem_filter.mpr ⟨(mem_wordsOfLen_iff m _).mpr (by simp [hrl, hu]), hrp⟩
    have hnd : (((wordsOfLen m).filter fun r => P (wordXor r u)).map (wordXor · u)).Nodup :=
      List.nodup_map_iff_inj_on hnodup₁ |>.mpr hinj
    simpa [List.length_map] using hnd.length_le_of_subset hsub
  have hle₂ : ((wordsOfLen m).filter P).length ≤
      ((wordsOfLen m).filter fun r => P (wordXor r u)).length := by
    have hinj : ∀ r₁ ∈ (wordsOfLen m).filter P, ∀ r₂ ∈ (wordsOfLen m).filter P,
        wordXor r₁ u = wordXor r₂ u → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁.length = m := (mem_wordsOfLen_iff m r₁).mp (List.mem_filter.mp hr₁).1
      have h2 : r₂.length = m := (mem_wordsOfLen_iff m r₂).mp (List.mem_filter.mp hr₂).1
      calc r₁ = wordXor (wordXor r₁ u) u := (wordXor_right_cancel (h1.trans hu.symm)).symm
        _ = wordXor (wordXor r₂ u) u := by rw [heq]
        _ = r₂ := wordXor_right_cancel (h2.trans hu.symm)
    have hsub : (((wordsOfLen m).filter P).map (wordXor · u)) ⊆
        (wordsOfLen m).filter fun r => P (wordXor r u) := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
      rcases List.mem_filter.mp hr with ⟨hrm, hrp⟩
      have hrl : r.length = m := (mem_wordsOfLen_iff m r).mp hrm
      exact List.mem_filter.mpr
        ⟨(mem_wordsOfLen_iff m _).mpr (by simp [hrl, hu]),
         by rwa [wordXor_right_cancel (hrl.trans hu.symm)]⟩
    have hnd : (((wordsOfLen m).filter P).map (wordXor · u)).Nodup :=
      List.nodup_map_iff_inj_on hnodup₂ |>.mpr hinj
    simpa [List.length_map] using hnd.length_le_of_subset hsub
  exact Nat.le_antisymm hle₁ hle₂

/-! ## Section 2: Concrete Clocked Polynomial-Time Oracle Programs -/

mutual
  /-- Concrete, countable, clocked syntax for polynomial-time word-valued oracle programs. -/
  inductive OracleWordProg : Type where
    -- Identity word `x ↦ x`.
    | id : OracleWordProg
    -- Constant word `x ↦ w`.
    | const : Word → OracleWordProg
    -- Word concatenation `e₁(x) ++ e₂(x)`.
    | append : OracleWordProg → OracleWordProg → OracleWordProg
    -- Self-delimiting pairing `pairWord (e₁ x) (e₂ x)`.
    | pair : OracleWordProg → OracleWordProg → OracleWordProg
    -- First projection `fstWord (e x)`.
    | fst : OracleWordProg → OracleWordProg
    -- Second projection `sndWord (e x)`.
    | snd : OracleWordProg → OracleWordProg
    -- Prefix truncation `(e x).take |eB x|`.
    | takeLen : OracleWordProg → OracleWordProg → OracleWordProg
    -- Prefix drop `(e x).drop |eB x|`.
    | dropLen : OracleWordProg → OracleWordProg → OracleWordProg
    -- Unary multiplication `1^{|e₁ x| * |e₂ x|}`.
    | unaryMul : OracleWordProg → OracleWordProg → OracleWordProg
    -- Polynomial unary padding `1^{c * (|e x| + 1) ^ d}`.
    | polyPad : Nat → Nat → OracleWordProg → OracleWordProg
    -- Bitwise XOR `wordXor (e₁ x) (e₂ x)`.
    | wordXor : OracleWordProg → OracleWordProg → OracleWordProg
    -- Entry extraction `nthWord (eL x) |eI x|`.
    | nthEntry : OracleWordProg → OracleWordProg → OracleWordProg
    -- Conditional branch `if b x then e₁ x else e₂ x`.
    | ite : OracleBoolProg → OracleWordProg → OracleWordProg → OracleWordProg
    -- Program composition `e₁ (e₂ x)`.
    | comp : OracleWordProg → OracleWordProg → OracleWordProg

  /-- Concrete, countable, clocked syntax for polynomial-time Boolean oracle predicates. -/
  inductive OracleBoolProg : Type where
    -- Constant Boolean `x ↦ b`.
    | const : Bool → OracleBoolProg
    -- Exact word equality `e₁ x == e₂ x`.
    | eq : OracleWordProg → OracleWordProg → OracleBoolProg
    -- Length comparison `|e₁ x| ≤ |e₂ x|`.
    | leLen : OracleWordProg → OracleWordProg → OracleBoolProg
    -- Bit lookup `(eW x).getD |eI x| false`.
    | bitAt : OracleWordProg → OracleWordProg → OracleBoolProg
    -- Boolean negation `!p x`.
    | not : OracleBoolProg → OracleBoolProg
    -- Boolean conjunction `p₁ x && p₂ x`.
    | and : OracleBoolProg → OracleBoolProg → OracleBoolProg
    -- Oracle membership query `A (e x)`.
    | query : OracleWordProg → OracleBoolProg
    -- Bounded universal loop over `i < |eB x|` passing `pairWord x (1^i)`.
    | allRange : OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Bounded threshold count `|eT x| ≤ |{i < |eB x| : p(pairWord x (1^i))}|`.
    | countGe : OracleWordProg → OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Universal check over all decoded entries `w ∈ decodeWordList (eL x)`.
    | allEntries : OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Predicate composition `p (e x)`.
    | comp : OracleBoolProg → OracleWordProg → OracleBoolProg
end

/-- Boolean disjunction combinator `p₁ || p₂` via De Morgan. -/
def bOr (p₁ p₂ : OracleBoolProg) : OracleBoolProg := .not (.and (.not p₁) (.not p₂))

/-- Boolean implication combinator `p₁ → p₂`. -/
def bImp (p₁ p₂ : OracleBoolProg) : OracleBoolProg := bOr (.not p₁) p₂

/-- Bounded existential loop over `i < |eB x|`. -/
def anyRange (eB : OracleWordProg) (p : OracleBoolProg) : OracleBoolProg :=
  .not (.allRange eB (.not p))

/-- Bounded existential check over decoded entries `w ∈ decodeWordList (eL x)`. -/
def anyEntries (eL : OracleWordProg) (p : OracleBoolProg) : OracleBoolProg :=
  .not (.allEntries eL (.not p))

/-- Block slicing program `(r.drop (|j| * |R|)).take |R|`. -/
def sliceBlockProg (eR eJ eW : OracleWordProg) : OracleWordProg :=
  .takeLen eR (.dropLen (.unaryMul eJ eR) eW)

mutual
  /-- Evaluates an `OracleWordProg` against oracle `A` on input `x`. -/
  def evalW (A : Word → Bool) : OracleWordProg → Word → Word
    | .id, x => x
    | .const w, _ => w
    | .append e₁ e₂, x => evalW A e₁ x ++ evalW A e₂ x
    | .pair e₁ e₂, x => pairWord (evalW A e₁ x) (evalW A e₂ x)
    | .fst e, x => fstWord (evalW A e x)
    | .snd e, x => sndWord (evalW A e x)
    | .takeLen eB e, x => (evalW A e x).take (evalW A eB x).length
    | .dropLen eB e, x => (evalW A e x).drop (evalW A eB x).length
    | .unaryMul e₁ e₂, x => List.replicate ((evalW A e₁ x).length * (evalW A e₂ x).length) true
    | .polyPad c d e, x => List.replicate (c * ((evalW A e x).length + 1) ^ d) true
    | .wordXor e₁ e₂, x => wordXor (evalW A e₁ x) (evalW A e₂ x)
    | .nthEntry eL eI, x => nthWord (evalW A eL x) (evalW A eI x).length
    | .ite b e₁ e₂, x => if evalB A b x then evalW A e₁ x else evalW A e₂ x
    | .comp e₁ e₂, x => evalW A e₁ (evalW A e₂ x)

  /-- Evaluates an `OracleBoolProg` against oracle `A` on input `x`. -/
  def evalB (A : Word → Bool) : OracleBoolProg → Word → Bool
    | .const b, _ => b
    | .eq e₁ e₂, x => evalW A e₁ x == evalW A e₂ x
    | .leLen e₁ e₂, x => decide ((evalW A e₁ x).length ≤ (evalW A e₂ x).length)
    | .bitAt eW eI, x => (evalW A eW x).getD (evalW A eI x).length false
    | .not p, x => !evalB A p x
    | .and p₁ p₂, x => evalB A p₁ x && evalB A p₂ x
    | .query e, x => A (evalW A e x)
    | .allRange eB p, x =>
      (List.range (evalW A eB x).length).all fun i =>
        evalB A p (pairWord x (List.replicate i true))
    | .countGe eB eT p, x =>
      decide ((evalW A eT x).length ≤
        (List.range (evalW A eB x).length).countP fun i =>
          evalB A p (pairWord x (List.replicate i true)))
    | .allEntries eL p, x =>
      (decodeWordList (evalW A eL x)).all fun w => evalB A p (pairWord x w)
    | .comp p e, x => evalB A p (evalW A e x)
end

/-- Evaluation rule for `bOr`. -/
@[simp] theorem evalB_bOr (A : Word → Bool) (p₁ p₂ : OracleBoolProg) (x : Word) :
    evalB A (bOr p₁ p₂) x = (evalB A p₁ x || evalB A p₂ x) := by
  simp [bOr, evalB]

/-- Evaluation rule for `bImp`. -/
@[simp] theorem evalB_bImp (A : Word → Bool) (p₁ p₂ : OracleBoolProg) (x : Word) :
    evalB A (bImp p₁ p₂) x = (!evalB A p₁ x || evalB A p₂ x) := by
  simp [bImp, evalB_bOr, evalB]

private theorem list_not_all_not {α : Type} (l : List α) (f : α → Bool) :
    (!(l.all fun x => !f x)) = l.any f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.all_cons, List.any_cons, ih]

/-- Evaluation rule for `anyRange`. -/
@[simp] theorem evalB_anyRange (A : Word → Bool) (eB : OracleWordProg) (p : OracleBoolProg)
    (x : Word) :
    evalB A (anyRange eB p) x =
      (List.range (evalW A eB x).length).any fun i =>
        evalB A p (pairWord x (List.replicate i true)) := by
  simp only [anyRange, evalB]
  exact list_not_all_not _ _

/-- Evaluation rule for `anyEntries`. -/
@[simp] theorem evalB_anyEntries (A : Word → Bool) (eL : OracleWordProg) (p : OracleBoolProg)
    (x : Word) :
    evalB A (anyEntries eL p) x =
      (decodeWordList (evalW A eL x)).any fun w => evalB A p (pairWord x w) := by
  simp only [anyEntries, evalB]
  exact list_not_all_not _ _

/-- Evaluation rule for `sliceBlockProg`. -/
@[simp] theorem evalW_sliceBlockProg (A : Word → Bool) (eR eJ eW : OracleWordProg) (x : Word) :
    evalW A (sliceBlockProg eR eJ eW) x =
      sliceBlock (evalW A eW x) (evalW A eR x).length (evalW A eJ x).length := by
  simp [sliceBlockProg, evalW, sliceBlock]

mutual
  /-- Exact operational step counter for `OracleWordProg`. -/
  def stepsW (A : Word → Bool) : OracleWordProg → Word → Nat
    | .id, _ => 1
    | .const w, _ => w.length + 1
    | .append e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + 1
    | .pair e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + 2 * (evalW A e₁ x).length + 1
    | .fst e, x => stepsW A e x + (evalW A e x).length + 1
    | .snd e, x => stepsW A e x + (evalW A e x).length + 1
    | .takeLen eB e, x => stepsW A eB x + stepsW A e x + (evalW A eB x).length + 1
    | .dropLen eB e, x => stepsW A eB x + stepsW A e x + (evalW A eB x).length + 1
    | .unaryMul e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length * (evalW A e₂ x).length + 1
    | .polyPad c d e, x => stepsW A e x + c * ((evalW A e x).length + 1) ^ d + 1
    | .wordXor e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + 1
    | .nthEntry eL eI, x => stepsW A eL x + stepsW A eI x + (evalW A eL x).length + 1
    | .ite b e₁ e₂, x =>
      stepsB A b x + (if evalB A b x then stepsW A e₁ x else stepsW A e₂ x) + 1
    | .comp e₁ e₂, x => stepsW A e₂ x + stepsW A e₁ (evalW A e₂ x) + 1

  /-- Exact operational step counter for `OracleBoolProg`. -/
  def stepsB (A : Word → Bool) : OracleBoolProg → Word → Nat
    | .const _, _ => 1
    | .eq e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + 1
    | .leLen e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + 1
    | .bitAt eW eI, x => stepsW A eW x + stepsW A eI x + (evalW A eW x).length + 1
    | .not p, x => stepsB A p x + 1
    | .and p₁ p₂, x => stepsB A p₁ x + stepsB A p₂ x + 1
    | .query e, x => stepsW A e x + (evalW A e x).length + 1
    | .allRange eB p, x =>
      stepsW A eB x + 1 +
        ((List.range (evalW A eB x).length).map fun i =>
          stepsB A p (pairWord x (List.replicate i true)) + 1).sum
    | .countGe eB eT p, x =>
      stepsW A eB x + stepsW A eT x + 1 +
        ((List.range (evalW A eB x).length).map fun i =>
          stepsB A p (pairWord x (List.replicate i true)) + 1).sum
    | .allEntries eL p, x =>
      stepsW A eL x + 1 +
        ((decodeWordList (evalW A eL x)).map fun w =>
          stepsB A p (pairWord x w) + 1).sum
    | .comp p e, x => stepsW A e x + stepsB A p (evalW A e x) + 1
end

mutual
  /-- Exact list of oracle queries issued during `evalW A e x`. -/
  def queriesW (A : Word → Bool) : OracleWordProg → Word → List Word
    | .id, _ => []
    | .const _, _ => []
    | .append e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .pair e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .fst e, x => queriesW A e x
    | .snd e, x => queriesW A e x
    | .takeLen eB e, x => queriesW A eB x ++ queriesW A e x
    | .dropLen eB e, x => queriesW A eB x ++ queriesW A e x
    | .unaryMul e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .polyPad _ _ e, x => queriesW A e x
    | .wordXor e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .nthEntry eL eI, x => queriesW A eL x ++ queriesW A eI x
    | .ite b e₁ e₂, x =>
      queriesB A b x ++ (if evalB A b x then queriesW A e₁ x else queriesW A e₂ x)
    | .comp e₁ e₂, x => queriesW A e₂ x ++ queriesW A e₁ (evalW A e₂ x)

  /-- Exact list of oracle queries issued during `evalB A p x`. -/
  def queriesB (A : Word → Bool) : OracleBoolProg → Word → List Word
    | .const _, _ => []
    | .eq e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .leLen e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .bitAt eW eI, x => queriesW A eW x ++ queriesW A eI x
    | .not p, x => queriesB A p x
    | .and p₁ p₂, x => queriesB A p₁ x ++ queriesB A p₂ x
    | .query e, x => queriesW A e x ++ [evalW A e x]
    | .allRange eB p, x =>
      queriesW A eB x ++
        (List.range (evalW A eB x).length).flatMap fun i =>
          queriesB A p (pairWord x (List.replicate i true))
    | .countGe eB eT p, x =>
      queriesW A eB x ++ queriesW A eT x ++
        (List.range (evalW A eB x).length).flatMap fun i =>
          queriesB A p (pairWord x (List.replicate i true))
    | .allEntries eL p, x =>
      queriesW A eL x ++
        (decodeWordList (evalW A eL x)).flatMap fun w => queriesB A p (pairWord x w)
    | .comp p e, x => queriesW A e x ++ queriesB A p (evalW A e x)
end

mutual
  /-- Syntactic oracle-freeness predicate for `OracleWordProg`. -/
  def IsOracleFreeW : OracleWordProg → Prop
    | .id => True
    | .const _ => True
    | .append e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .pair e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .fst e => IsOracleFreeW e
    | .snd e => IsOracleFreeW e
    | .takeLen eB e => IsOracleFreeW eB ∧ IsOracleFreeW e
    | .dropLen eB e => IsOracleFreeW eB ∧ IsOracleFreeW e
    | .unaryMul e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .polyPad _ _ e => IsOracleFreeW e
    | .wordXor e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .nthEntry eL eI => IsOracleFreeW eL ∧ IsOracleFreeW eI
    | .ite b e₁ e₂ => IsOracleFreeB b ∧ IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .comp e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂

  /-- Syntactic oracle-freeness predicate for `OracleBoolProg`. -/
  def IsOracleFreeB : OracleBoolProg → Prop
    | .const _ => True
    | .eq e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .leLen e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .bitAt eW eI => IsOracleFreeW eW ∧ IsOracleFreeW eI
    | .not p => IsOracleFreeB p
    | .and p₁ p₂ => IsOracleFreeB p₁ ∧ IsOracleFreeB p₂
    | .query _ => False
    | .allRange eB p => IsOracleFreeW eB ∧ IsOracleFreeB p
    | .countGe eB eT p => IsOracleFreeW eB ∧ IsOracleFreeW eT ∧ IsOracleFreeB p
    | .allEntries eL p => IsOracleFreeW eL ∧ IsOracleFreeB p
    | .comp p e => IsOracleFreeB p ∧ IsOracleFreeW e
end

/-- Concrete oracle-free clocked polynomial-time word program. -/
structure WordProg where
  -- Underlying word program AST.
  prog : OracleWordProg
  -- Proof that no `.query` node occurs in `prog`.
  oracleFree : IsOracleFreeW prog

/-- Concrete oracle-free clocked polynomial-time Boolean predicate program. -/
structure BoolProg where
  -- Underlying Boolean predicate AST.
  prog : OracleBoolProg
  -- Proof that no `.query` node occurs in `prog`.
  oracleFree : IsOracleFreeB prog

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      list_all_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_countP_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.countP f = xs.countP g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.countP_cons, h x (List.mem_cons_self ..),
      list_countP_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      list_flatMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **Oracle-Agreement Locality (`eval_and_queries_congr_mutual`):**
If `A₁` and `A₂` agree on every query in the trace of `e` (or `p`) under `A₁`, they produce both
identical outputs and identical query traces. -/
theorem eval_and_queries_congr_mutual (A₁ A₂ : Word → Bool) :
    (∀ (e : OracleWordProg) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) →
        evalW A₁ e x = evalW A₂ e x ∧ queriesW A₁ e x = queriesW A₂ e x) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) →
        evalB A₁ p x = evalB A₂ p x ∧ queriesB A₁ p x = queriesB A₂ p x) := by
  have hW : ∀ (e : OracleWordProg) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) →
        evalW A₁ e x = evalW A₂ e x ∧ queriesW A₁ e x = queriesW A₂ e x := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) →
        evalW A₁ e x = evalW A₂ e x ∧ queriesW A₁ e x = queriesW A₂ e x)
      (motive_2 := fun p => ∀ x, (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) →
        evalB A₁ p x = evalB A₂ p x ∧ queriesB A₁ p x = queriesB A₂ p x)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ ih x h => by obtain ⟨he, hq⟩ := ih x h; exact ⟨by simp [evalW, he], hq⟩)
      (fun _ ih x h => by obtain ⟨he, hq⟩ := ih x h; exact ⟨by simp [evalW, he], hq⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ _ _ ih x h => by obtain ⟨he, hq⟩ := ih x h; exact ⟨by simp [evalW, he], hq⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, he₁, he₂], by simp [queriesW, hq₁, hq₂]⟩)
      (fun _ _ _ ihb ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨hb, hqb⟩ := ihb x fun q hq => h q (Or.inl hq)
        simp only [evalW, queriesW, ← hb, ← hqb]
        split_ifs with hc
        · obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inr (by simpa [hc] using hq))
          exact ⟨he₁, congrArg _ hq₁⟩
        · obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr (by simpa [hc] using hq))
          exact ⟨he₂, congrArg _ hq₂⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₁, hq₁⟩ := ih₁ _ fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalW, ← he₂, he₁], by simp [queriesW, ← he₂, hq₂, hq₁]⟩)
      (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalB, he₁, he₂], by simp [queriesB, hq₁, hq₂]⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalB, he₁, he₂], by simp [queriesB, hq₁, hq₂]⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalB, he₁, he₂], by simp [queriesB, hq₁, hq₂]⟩)
      (fun _ ih x h => by obtain ⟨he, hq⟩ := ih x h; exact ⟨congrArg Bool.not he, hq⟩)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        obtain ⟨he₁, hq₁⟩ := ih₁ x fun q hq => h q (Or.inl hq)
        obtain ⟨he₂, hq₂⟩ := ih₂ x fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalB, he₁, he₂], by simp [queriesB, hq₁, hq₂]⟩)
      (fun _ ih x h => by
        simp only [queriesB, List.mem_append, List.mem_singleton] at h
        obtain ⟨he, hq⟩ := ih x fun q hq => h q (Or.inl hq)
        exact ⟨by simp only [evalB, ← he]; exact h _ (Or.inr rfl),
          by simp only [queriesB, ← he, hq]⟩)
      (fun _ _ ihB ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h
        obtain ⟨heB, hqB⟩ := ihB x fun q hq => h q (Or.inl hq)
        refine ⟨by simp only [evalB, ← heB]; exact list_all_congr fun i hi =>
            (ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩)).1,
          by simp only [queriesB, ← heB, hqB]; congr 1; exact list_flatMap_congr fun i hi =>
            (ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩)).2⟩)
      (fun _ _ _ ihB ihT ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h
        obtain ⟨heB, hqB⟩ := ihB x fun q hq => h q (Or.inl (Or.inl hq))
        obtain ⟨heT, hqT⟩ := ihT x fun q hq => h q (Or.inl (Or.inr hq))
        have hcnt :
            ((List.range (evalW A₁ _ x).length).countP fun i =>
              evalB A₁ _ (pairWord x (List.replicate i true))) =
            ((List.range (evalW A₁ _ x).length).countP fun i =>
              evalB A₂ _ (pairWord x (List.replicate i true))) :=
          list_countP_congr fun i hi =>
            (ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩)).1
        refine ⟨by simp only [evalB, ← heB, ← heT, hcnt],
          by simp only [queriesB, ← heB, hqB, hqT]; congr 1; exact list_flatMap_congr fun i hi =>
            (ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩)).2⟩)
      (fun _ _ ihL ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap] at h
        obtain ⟨heL, hqL⟩ := ihL x fun q hq => h q (Or.inl hq)
        refine ⟨by simp only [evalB, ← heL]; exact list_all_congr fun w hw =>
            (ihp _ fun q hq => h q (Or.inr ⟨w, hw, hq⟩)).1,
          by simp only [queriesB, ← heL, hqL]; congr 1; exact list_flatMap_congr fun w hw =>
            (ihp _ fun q hq => h q (Or.inr ⟨w, hw, hq⟩)).2⟩)
      (fun _ _ ihp ihe x h => by
        simp only [queriesB, List.mem_append] at h
        obtain ⟨he, hqe⟩ := ihe x fun q hq => h q (Or.inl hq)
        obtain ⟨hp, hqp⟩ := ihp _ fun q hq => h q (Or.inr hq)
        exact ⟨by simp [evalB, ← he, hp], by simp [queriesB, ← he, hqe, hqp]⟩)
      e
  refine ⟨hW, fun p x h => ?_⟩
  have hite := hW (.ite p (.const [true]) (.const [false])) x (by simpa [queriesW] using h)
  simp only [evalW, queriesW] at hite
  have hq : queriesB A₁ p x = queriesB A₂ p x := by
    have hq' := hite.2
    split_ifs at hq' <;> simpa [queriesW] using hq'
  have hb : evalB A₁ p x = evalB A₂ p x := by
    have hb' := hite.1
    cases h1 : evalB A₁ p x <;> cases h2 : evalB A₂ p x <;> simp [h1, h2] at hb' ⊢
  exact ⟨hb, hq⟩

/-- Oracle-free programs issue empty query traces and ignore the oracle completely. -/
theorem oracleFree_queries_and_eval_mutual :
    (∀ (e : OracleWordProg), IsOracleFreeW e → ∀ (A₁ A₂ : Word → Bool) (x : Word),
      queriesW A₁ e x = [] ∧ evalW A₁ e x = evalW A₂ e x) ∧
    (∀ (p : OracleBoolProg), IsOracleFreeB p → ∀ (A₁ A₂ : Word → Bool) (x : Word),
      queriesB A₁ p x = [] ∧ evalB A₁ p x = evalB A₂ p x) := by
  have hQ : (∀ e, IsOracleFreeW e → ∀ A x, queriesW A e x = []) ∧
      (∀ p, IsOracleFreeB p → ∀ A x, queriesB A p x = []) := by
    have hW : ∀ e, IsOracleFreeW e → ∀ A x, queriesW A e x = [] := fun e =>
      OracleWordProg.rec
        (motive_1 := fun e => IsOracleFreeW e → ∀ A x, queriesW A e x = [])
        (motive_2 := fun p => IsOracleFreeB p → ∀ A x, queriesB A p x = [])
        (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ ih h A x => ih h A x) (fun _ ih h A x => ih h A x)
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ _ ih h A x => ih h A x)
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ _ ihb ih₁ ih₂ ⟨hb, h₁, h₂⟩ A x => by
          simp only [queriesW, ihb hb A x, List.nil_append]
          split_ifs <;> [exact ih₁ h₁ A x; exact ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesW, ih₂ h₂ A x, ih₁ h₁ A _])
        (fun _ _ _ _ => rfl)
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesB, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesB, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesB, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ ih h A x => ih h A x)
        (fun _ _ ih₁ ih₂ ⟨h₁, h₂⟩ A x => by simp [queriesB, ih₁ h₁ A x, ih₂ h₂ A x])
        (fun _ _ h => False.elim h)
        (fun _ _ ihB ihp ⟨hB, hp⟩ A x => by
          simp [queriesB, ihB hB A x, List.flatMap_eq_nil_iff, hp, ihp])
        (fun _ _ _ ihB ihT ihp ⟨hB, hT, hp⟩ A x => by
          simp [queriesB, ihB hB A x, ihT hT A x, List.flatMap_eq_nil_iff, hp, ihp])
        (fun _ _ ihL ihp ⟨hL, hp⟩ A x => by
          simp [queriesB, ihL hL A x, List.flatMap_eq_nil_iff, hp, ihp])
        (fun _ _ ihp ihe ⟨hp, he⟩ A x => by simp [queriesB, ihe he A x, ihp hp A _])
        e
    refine ⟨hW, fun p hp A x => ?_⟩
    have := hW (.ite p (.const []) (.const [])) ⟨hp, trivial, trivial⟩ A x
    simp only [queriesW, List.append_eq_nil_iff] at this
    exact this.1
  exact ⟨fun e he A₁ A₂ x =>
      ⟨hQ.1 e he A₁ x, ((eval_and_queries_congr_mutual A₁ A₂).1 e x
        (by rw [hQ.1 e he A₁ x]; intro q hq; cases hq)).1⟩,
    fun p hp A₁ A₂ x =>
      ⟨hQ.2 p hp A₁ x, ((eval_and_queries_congr_mutual A₁ A₂).2 p x
        (by rw [hQ.2 p hp A₁ x]; intro q hq; cases hq)).1⟩⟩

private theorem poly_mono_deg {n c d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    c * (n + 1) ^ d₁ ≤ c * (n + 1) ^ d₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

/-- Composition upper bound for univariate polynomials `c₁ * (y + 1)^d₁` when `y ≤ c₂ * (n + 1)^d₂`. -/
theorem poly_comp_le {n y c₁ d₁ c₂ d₂ : Nat} (hy : y ≤ c₂ * (n + 1) ^ d₂) :
    c₁ * (y + 1) ^ d₁ ≤ (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by
  have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : y + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by nlinarith
  calc c₁ * (y + 1) ^ d₁
      ≤ c₁ * ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase d₁)
    _ = (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring

private theorem list_sum_le_mul {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ M) → (l.map f).sum ≤ l.length * M
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have hl := list_sum_le_mul f M l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem list_flatMap_length_le {α β : Type} (f : α → List β) (M : Nat) :
    ∀ (l : List α), (∀ x ∈ l, (f x).length ≤ M) → (l.flatMap f).length ≤ l.length * M
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have hl := list_flatMap_length_le f M l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem poly_un_word {e₁ : OracleWordProg} {c d : Nat}
    (ih : ∀ A x, (evalW A e₁ x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e₁ x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e₁ x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e₁ x, q.length ≤ c * (x.length + 1) ^ d)
    (e : OracleWordProg) (k₁ k₀ : Nat)
    (hL : ∀ A x, (evalW A e x).length ≤ k₁ * (evalW A e₁ x).length + k₀)
    (hS : ∀ A x, stepsW A e x ≤ stepsW A e₁ x + k₁ * (evalW A e₁ x).length + k₀)
    (hQ : ∀ A x, queriesW A e x = queriesW A e₁ x) :
    ∃ c' d' : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c' * (x.length + 1) ^ d' ∧
      stepsW A e x ≤ c' * (x.length + 1) ^ d' ∧
      (queriesW A e x).length ≤ c' * (x.length + 1) ^ d' ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c' * (x.length + 1) ^ d' := by
  refine ⟨(k₁ + 1) * c + k₀, d, fun A x => ?_⟩
  obtain ⟨hl, hs, hql, hqm⟩ := ih A x
  have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hLe := hL A x; have hSe := hS A x; have hQe := hQ A x
  exact ⟨by nlinarith, by nlinarith, by rw [hQe]; nlinarith,
    fun q hq => by rw [hQe] at hq; have := hqm q hq; nlinarith⟩

private theorem poly_bin_word {e₁ e₂ : OracleWordProg} {c₁ d₁ c₂ d₂ : Nat}
    (ih₁ : ∀ A x, (evalW A e₁ x).length ≤ c₁ * (x.length + 1) ^ d₁ ∧
      stepsW A e₁ x ≤ c₁ * (x.length + 1) ^ d₁ ∧
      (queriesW A e₁ x).length ≤ c₁ * (x.length + 1) ^ d₁ ∧
      ∀ q ∈ queriesW A e₁ x, q.length ≤ c₁ * (x.length + 1) ^ d₁)
    (ih₂ : ∀ A x, (evalW A e₂ x).length ≤ c₂ * (x.length + 1) ^ d₂ ∧
      stepsW A e₂ x ≤ c₂ * (x.length + 1) ^ d₂ ∧
      (queriesW A e₂ x).length ≤ c₂ * (x.length + 1) ^ d₂ ∧
      ∀ q ∈ queriesW A e₂ x, q.length ≤ c₂ * (x.length + 1) ^ d₂)
    (e : OracleWordProg) (k₁ k₂ k₀ : Nat)
    (hL : ∀ A x, (evalW A e x).length ≤ k₁ * (evalW A e₁ x).length + k₂ * (evalW A e₂ x).length + k₀)
    (hS : ∀ A x, stepsW A e x ≤ stepsW A e₁ x + stepsW A e₂ x +
      k₁ * (evalW A e₁ x).length + k₂ * (evalW A e₂ x).length + k₀)
    (hQ : ∀ A x, queriesW A e x = queriesW A e₁ x ++ queriesW A e₂ x) :
    ∃ c' d' : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c' * (x.length + 1) ^ d' ∧
      stepsW A e x ≤ c' * (x.length + 1) ^ d' ∧
      (queriesW A e x).length ≤ c' * (x.length + 1) ^ d' ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c' * (x.length + 1) ^ d' := by
  refine ⟨(k₁ + 1) * c₁ + (k₂ + 1) * c₂ + k₀, max d₁ d₂, fun A x => ?_⟩
  obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
  have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hL1 := hl1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hQ1 := hql1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hL2 := hl2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hQ2 := hql2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hLe := hL A x; have hSe := hS A x; have hQe := hQ A x
  refine ⟨by nlinarith, by nlinarith, by rw [hQe, List.length_append]; nlinarith, fun q hq => ?_⟩
  rw [hQe, List.mem_append] at hq
  rcases hq with hq | hq
  · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
  · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith

private theorem poly_range_loop_helper {eB : OracleWordProg} {p : OracleBoolProg}
    {cB dB cp dp : Nat}
    (ihB : ∀ A x, (evalW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      stepsW A eB x ≤ cB * (x.length + 1) ^ dB ∧
      (queriesW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      ∀ q ∈ queriesW A eB x, q.length ≤ cB * (x.length + 1) ^ dB)
    (ihp : ∀ A x, stepsB A p x ≤ cp * (x.length + 1) ^ dp ∧
      (queriesB A p x).length ≤ cp * (x.length + 1) ^ dp ∧
      ∀ q ∈ queriesB A p x, q.length ≤ cp * (x.length + 1) ^ dp) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsW A eB x + 1 + ((List.range (evalW A eB x).length).map fun i =>
        stepsB A p (pairWord x (List.replicate i true)) + 1).sum ≤ c * (x.length + 1) ^ d ∧
      (queriesW A eB x ++ (List.range (evalW A eB x).length).flatMap fun i =>
        queriesB A p (pairWord x (List.replicate i true))).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ (queriesW A eB x ++ (List.range (evalW A eB x).length).flatMap fun i =>
        queriesB A p (pairWord x (List.replicate i true))), q.length ≤ c * (x.length + 1) ^ d := by
  let D := max dB 1; let Cin := 2 + cB + 1; let Cp := cp * (Cin + 1) ^ dp; let Dp := D * dp
  refine ⟨cB + cB * (Cp + 1) + Cp + 1, D + Dp, fun A x => ?_⟩
  obtain ⟨hlB, hsB, hqlB, hqmB⟩ := ihB A x
  have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Dp : 1 ≤ (x.length + 1) ^ Dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Tot : 1 ≤ (x.length + 1) ^ (D + Dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hxD : x.length ≤ (x.length + 1) ^ D := by
    have : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_right dB 1)
    omega
  have hlBD : (evalW A eB x).length ≤ cB * (x.length + 1) ^ D :=
    hlB.trans (poly_mono_deg (Nat.le_max_left dB 1))
  have hsBD : stepsW A eB x ≤ cB * (x.length + 1) ^ (D + Dp) :=
    (hsB.trans (poly_mono_deg (Nat.le_max_left dB 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hqlBD : (queriesW A eB x).length ≤ cB * (x.length + 1) ^ (D + Dp) :=
    (hqlB.trans (poly_mono_deg (Nat.le_max_left dB 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hitem : ∀ i ∈ List.range (evalW A eB x).length,
      stepsB A p (pairWord x (List.replicate i true)) + 1 ≤ (Cp + 1) * (x.length + 1) ^ Dp ∧
      (queriesB A p (pairWord x (List.replicate i true))).length ≤ Cp * (x.length + 1) ^ Dp ∧
      ∀ q ∈ queriesB A p (pairWord x (List.replicate i true)),
        q.length ≤ Cp * (x.length + 1) ^ Dp := by
    intro i hi
    have hi' := List.mem_range.mp hi
    have hin : (pairWord x (List.replicate i true)).length ≤ Cin * (x.length + 1) ^ D := by
      simp only [pairWord_length, List.length_replicate, Cin]; nlinarith
    obtain ⟨hs, hql, hqm⟩ := ihp A (pairWord x (List.replicate i true))
    have hcp := poly_comp_le (c₁ := cp) (d₁ := dp) hin
    refine ⟨?_, hql.trans hcp, fun q hq => (hqm q hq).trans hcp⟩
    have hscp : stepsB A p (pairWord x (List.replicate i true)) ≤ Cp * (x.length + 1) ^ Dp :=
      hs.trans hcp
    have : (Cp + 1) * (x.length + 1) ^ Dp = Cp * (x.length + 1) ^ Dp + (x.length + 1) ^ Dp := by
      ring
    omega
  have hsum := list_sum_le_mul (fun i => stepsB A p (pairWord x (List.replicate i true)) + 1)
    ((Cp + 1) * (x.length + 1) ^ Dp) (List.range (evalW A eB x).length) (fun i hi => (hitem i hi).1)
  have hfm := list_flatMap_length_le (fun i => queriesB A p (pairWord x (List.replicate i true)))
    (Cp * (x.length + 1) ^ Dp) (List.range (evalW A eB x).length) (fun i hi => (hitem i hi).2.1)
  rw [List.length_range] at hsum hfm
  have hprodS : (evalW A eB x).length * ((Cp + 1) * (x.length + 1) ^ Dp) ≤
      (cB * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cB * (x.length + 1) ^ D) * ((Cp + 1) * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hlBD (Nat.le_refl _)
      _ = (cB * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  have hprodQ : (evalW A eB x).length * (Cp * (x.length + 1) ^ Dp) ≤
      (cB * Cp) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cB * (x.length + 1) ^ D) * (Cp * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hlBD (Nat.le_refl _)
      _ = (cB * Cp) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  refine ⟨by nlinarith, by rw [List.length_append]; nlinarith, fun q hq => ?_⟩
  simp only [List.mem_append, List.mem_flatMap] at hq
  rcases hq with hq | ⟨i, hi, hq⟩
  · have := ((hqmB q hq).trans (poly_mono_deg (Nat.le_max_left dB 1))).trans
      (poly_mono_deg (Nat.le_add_right D Dp)); nlinarith
  · have := ((hitem i hi).2.2 q hq).trans (poly_mono_deg (Nat.le_add_left Dp D)); nlinarith

private theorem poly_entries_loop_helper {eL : OracleWordProg} {p : OracleBoolProg}
    {cL dL cp dp : Nat}
    (ihL : ∀ A x, (evalW A eL x).length ≤ cL * (x.length + 1) ^ dL ∧
      stepsW A eL x ≤ cL * (x.length + 1) ^ dL ∧
      (queriesW A eL x).length ≤ cL * (x.length + 1) ^ dL ∧
      ∀ q ∈ queriesW A eL x, q.length ≤ cL * (x.length + 1) ^ dL)
    (ihp : ∀ A x, stepsB A p x ≤ cp * (x.length + 1) ^ dp ∧
      (queriesB A p x).length ≤ cp * (x.length + 1) ^ dp ∧
      ∀ q ∈ queriesB A p x, q.length ≤ cp * (x.length + 1) ^ dp) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsW A eL x + 1 + ((decodeWordList (evalW A eL x)).map fun w =>
        stepsB A p (pairWord x w) + 1).sum ≤ c * (x.length + 1) ^ d ∧
      (queriesW A eL x ++ (decodeWordList (evalW A eL x)).flatMap fun w =>
        queriesB A p (pairWord x w)).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ (queriesW A eL x ++ (decodeWordList (evalW A eL x)).flatMap fun w =>
        queriesB A p (pairWord x w)), q.length ≤ c * (x.length + 1) ^ d := by
  let D := max dL 1; let Cin := 2 + cL + 1; let Cp := cp * (Cin + 1) ^ dp; let Dp := D * dp
  refine ⟨cL + cL * (Cp + 1) + Cp + 1, D + Dp, fun A x => ?_⟩
  obtain ⟨hlL, hsL, hqlL, hqmL⟩ := ihL A x
  have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Dp : 1 ≤ (x.length + 1) ^ Dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Tot : 1 ≤ (x.length + 1) ^ (D + Dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hxD : x.length ≤ (x.length + 1) ^ D := by
    have : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_right dL 1)
    omega
  have hlLD : (evalW A eL x).length ≤ cL * (x.length + 1) ^ D :=
    hlL.trans (poly_mono_deg (Nat.le_max_left dL 1))
  have hdecLen : (decodeWordList (evalW A eL x)).length ≤ cL * (x.length + 1) ^ D :=
    (decodeWordList_length_le _).trans hlLD
  have hsLD : stepsW A eL x ≤ cL * (x.length + 1) ^ (D + Dp) :=
    (hsL.trans (poly_mono_deg (Nat.le_max_left dL 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hqlLD : (queriesW A eL x).length ≤ cL * (x.length + 1) ^ (D + Dp) :=
    (hqlL.trans (poly_mono_deg (Nat.le_max_left dL 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hitem : ∀ w ∈ decodeWordList (evalW A eL x),
      stepsB A p (pairWord x w) + 1 ≤ (Cp + 1) * (x.length + 1) ^ Dp ∧
      (queriesB A p (pairWord x w)).length ≤ Cp * (x.length + 1) ^ Dp ∧
      ∀ q ∈ queriesB A p (pairWord x w), q.length ≤ Cp * (x.length + 1) ^ Dp := by
    intro w hw
    have hwl := (decodeWordList_mem_length_le hw).trans hlLD
    have hin : (pairWord x w).length ≤ Cin * (x.length + 1) ^ D := by
      simp only [pairWord_length, Cin]; nlinarith
    obtain ⟨hs, hql, hqm⟩ := ihp A (pairWord x w)
    have hcp := poly_comp_le (c₁ := cp) (d₁ := dp) hin
    refine ⟨?_, hql.trans hcp, fun q hq => (hqm q hq).trans hcp⟩
    have hscp : stepsB A p (pairWord x w) ≤ Cp * (x.length + 1) ^ Dp := hs.trans hcp
    have : (Cp + 1) * (x.length + 1) ^ Dp = Cp * (x.length + 1) ^ Dp + (x.length + 1) ^ Dp := by
      ring
    omega
  have hsum := list_sum_le_mul (fun w => stepsB A p (pairWord x w) + 1)
    ((Cp + 1) * (x.length + 1) ^ Dp) (decodeWordList (evalW A eL x)) (fun w hw => (hitem w hw).1)
  have hfm := list_flatMap_length_le (fun w => queriesB A p (pairWord x w))
    (Cp * (x.length + 1) ^ Dp) (decodeWordList (evalW A eL x)) (fun w hw => (hitem w hw).2.1)
  have hprodS : (decodeWordList (evalW A eL x)).length * ((Cp + 1) * (x.length + 1) ^ Dp) ≤
      (cL * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cL * (x.length + 1) ^ D) * ((Cp + 1) * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hdecLen (Nat.le_refl _)
      _ = (cL * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  have hprodQ : (decodeWordList (evalW A eL x)).length * (Cp * (x.length + 1) ^ Dp) ≤
      (cL * Cp) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cL * (x.length + 1) ^ D) * (Cp * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hdecLen (Nat.le_refl _)
      _ = (cL * Cp) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  refine ⟨by nlinarith, by rw [List.length_append]; nlinarith, fun q hq => ?_⟩
  simp only [List.mem_append, List.mem_flatMap] at hq
  rcases hq with hq | ⟨w, hw, hq⟩
  · have := ((hqmL q hq).trans (poly_mono_deg (Nat.le_max_left dL 1))).trans
      (poly_mono_deg (Nat.le_add_right D Dp)); nlinarith
  · have := ((hitem w hw).2.2 q hq).trans (poly_mono_deg (Nat.le_add_left Dp D)); nlinarith

/-- **Automatic Uniform Polynomial Bounds (`poly_bounds_mutual`):**
Every concrete `OracleWordProg` and `OracleBoolProg` enjoys uniform (oracle-independent) polynomial
bounds on output length, step count, query count, and query lengths. -/
theorem poly_bounds_mutual :
    (∀ e : OracleWordProg, ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d) ∧
    (∀ p : OracleBoolProg, ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsB A p x ≤ c * (x.length + 1) ^ d ∧
      (queriesB A p x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d) := by
  have hW : ∀ e : OracleWordProg, ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
        (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
        stepsW A e x ≤ c * (x.length + 1) ^ d ∧
        (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
        ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d)
      (motive_2 := fun p => ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
        stepsB A p x ≤ c * (x.length + 1) ^ d ∧
        (queriesB A p x).length ≤ c * (x.length + 1) ^ d ∧
        ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d)
      ⟨1, 1, fun _ x => ⟨by simp [evalW], by simp [stepsW], by simp [queriesW], fun _ h => by cases h⟩⟩
      (fun w => ⟨w.length + 1, 0, fun _ _ => ⟨by simp [evalW], by simp [stepsW],
        by simp [queriesW], fun _ h => by cases h⟩⟩)
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.append e₁ e₂) 1 1 1
        (fun A x => by simp [evalW]) (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.pair e₁ e₂) 2 1 1
        (fun A x => by simp [evalW]) (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ ⟨_, _, ih⟩ => poly_un_word ih (.fst e₁) 1 1
        (fun A x => by simp only [evalW]; exact (fstWord_length_le _).trans (by omega))
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ ⟨_, _, ih⟩ => poly_un_word ih (.snd e₁) 1 1
        (fun A x => by simp only [evalW]; exact (sndWord_length_le _).trans (by omega))
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.takeLen e₁ e₂) 1 1 1
        (fun A x => by simp only [evalW, List.length_take]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.dropLen e₁ e₂) 1 1 1
        (fun A x => by simp only [evalW, List.length_drop]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨c₁ + c₂ + c₁ * c₂ + 1, d₁ + d₂, fun A x => by
        obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ (d₁ + d₂) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
        have hQ1 := hql1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
        have hQ2 := hql2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
        have hprod : (evalW A e₁ x).length * (evalW A e₂ x).length ≤
            (c₁ * c₂) * (x.length + 1) ^ (d₁ + d₂) := by
          calc _ ≤ (c₁ * (x.length + 1) ^ d₁) * (c₂ * (x.length + 1) ^ d₂) := Nat.mul_le_mul hl1 hl2
            _ = (c₁ * c₂) * (x.length + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring
        refine ⟨by simp [evalW]; nlinarith, by simp [stepsW]; nlinarith,
          by simp [queriesW]; nlinarith, fun q hq => ?_⟩
        simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_add_right d₁ d₂)); nlinarith
        · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_add_left d₂ d₁)); nlinarith⟩)
      (fun cp dp e₁ ⟨c, d, ih⟩ => ⟨c + cp * (c + 1) ^ dp + 1, max d (d * dp), fun A x => by
        obtain ⟨hl, hs, hql, hqm⟩ := ih A x
        set P := (x.length + 1) ^ max d (d * dp)
        have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hcomp : cp * ((evalW A e₁ x).length + 1) ^ dp ≤ (cp * (c + 1) ^ dp) * P :=
          (poly_comp_le hl).trans (poly_mono_deg (Nat.le_max_right _ _))
        have hS : stepsW A e₁ x ≤ c * P := hs.trans (poly_mono_deg (Nat.le_max_left d (d * dp)))
        have hQ : (queriesW A e₁ x).length ≤ c * P :=
          hql.trans (poly_mono_deg (Nat.le_max_left d (d * dp)))
        have hdist : (c + cp * (c + 1) ^ dp + 1) * P = c * P + (cp * (c + 1) ^ dp) * P + P := by
          ring
        refine ⟨by simp only [evalW, List.length_replicate]; omega,
          by simp only [stepsW]; omega, by simp only [queriesW]; omega, fun q hq => ?_⟩
        have hqm' : q.length ≤ c * P :=
          (hqm q hq).trans (poly_mono_deg (Nat.le_max_left d (d * dp)))
        omega⟩)
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.wordXor e₁ e₂) 1 0 1
        (fun A x => by simp only [evalW, wordXor_length]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.nthEntry e₁ e₂) 1 0 1
        (fun A x => by simp only [evalW]; exact (nthWord_length_le _ _).trans (by omega))
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun _ _ _ ⟨cb, db, ihb⟩ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ =>
        ⟨cb + c₁ + c₂ + 1, max db (max d₁ d₂), fun A x => by
          obtain ⟨hsb, hqb, hmb⟩ := ihb A x
          obtain ⟨hl1, hs1, hq1, hm1⟩ := ih₁ A x
          obtain ⟨hl2, hs2, hq2, hm2⟩ := ih₂ A x
          set P := (x.length + 1) ^ max db (max d₁ d₂)
          have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hsb' : stepsB A _ x ≤ cb * P := hsb.trans (poly_mono_deg (Nat.le_max_left _ _))
          have hqb' : (queriesB A _ x).length ≤ cb * P :=
            hqb.trans (poly_mono_deg (Nat.le_max_left _ _))
          have hl1' : (evalW A _ x).length ≤ c₁ * P :=
            hl1.trans (poly_mono_deg ((Nat.le_max_left d₁ d₂).trans (Nat.le_max_right _ _)))
          have hs1' : stepsW A _ x ≤ c₁ * P :=
            hs1.trans (poly_mono_deg ((Nat.le_max_left d₁ d₂).trans (Nat.le_max_right _ _)))
          have hq1' : (queriesW A _ x).length ≤ c₁ * P :=
            hq1.trans (poly_mono_deg ((Nat.le_max_left d₁ d₂).trans (Nat.le_max_right _ _)))
          have hl2' : (evalW A _ x).length ≤ c₂ * P :=
            hl2.trans (poly_mono_deg ((Nat.le_max_right d₁ d₂).trans (Nat.le_max_right _ _)))
          have hs2' : stepsW A _ x ≤ c₂ * P :=
            hs2.trans (poly_mono_deg ((Nat.le_max_right d₁ d₂).trans (Nat.le_max_right _ _)))
          have hq2' : (queriesW A _ x).length ≤ c₂ * P :=
            hq2.trans (poly_mono_deg ((Nat.le_max_right d₁ d₂).trans (Nat.le_max_right _ _)))
          have hdist : (cb + c₁ + c₂ + 1) * P = cb * P + c₁ * P + c₂ * P + P := by ring
          refine ⟨by simp only [evalW]; split_ifs <;> omega,
            by simp only [stepsW]; split_ifs <;> omega,
            by simp only [queriesW, List.length_append]; split_ifs <;> omega, fun q hq => ?_⟩
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · have hq' : q.length ≤ cb * P :=
              (hmb q hq).trans (poly_mono_deg (Nat.le_max_left db (max d₁ d₂)))
            omega
          · split_ifs at hq
            · have hq' : q.length ≤ c₁ * P := (hm1 q hq).trans
                (poly_mono_deg ((Nat.le_max_left d₁ d₂).trans (Nat.le_max_right _ _)))
              omega
            · have hq' : q.length ≤ c₂ * P := (hm2 q hq).trans
                (poly_mono_deg ((Nat.le_max_right d₁ d₂).trans (Nat.le_max_right _ _)))
              omega⟩)
      (fun _ e₂ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ =>
        ⟨c₂ + c₁ * (c₂ + 1) ^ d₁ + 1, max d₂ (d₂ * d₁), fun A x => by
          obtain ⟨hl2, hs2, hq2, hm2⟩ := ih₂ A x
          obtain ⟨hl1, hs1, hq1, hm1⟩ := ih₁ A (evalW A e₂ x)
          set P := (x.length + 1) ^ max d₂ (d₂ * d₁)
          have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hcp : c₁ * ((evalW A e₂ x).length + 1) ^ d₁ ≤ (c₁ * (c₂ + 1) ^ d₁) * P :=
            (poly_comp_le hl2).trans (poly_mono_deg (Nat.le_max_right d₂ _))
          have hs2' : stepsW A e₂ x ≤ c₂ * P := hs2.trans (poly_mono_deg (Nat.le_max_left d₂ _))
          have hq2' : (queriesW A e₂ x).length ≤ c₂ * P :=
            hq2.trans (poly_mono_deg (Nat.le_max_left d₂ _))
          have hdist : (c₂ + c₁ * (c₂ + 1) ^ d₁ + 1) * P =
              c₂ * P + (c₁ * (c₂ + 1) ^ d₁) * P + P := by ring
          refine ⟨by simp only [evalW]; have := hl1.trans hcp; omega,
            by simp only [stepsW]; have := hs1.trans hcp; omega,
            by simp only [queriesW, List.length_append]; have := hq1.trans hcp; omega,
            fun q hq => ?_⟩
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · have hq' : q.length ≤ c₂ * P :=
              (hm2 q hq).trans (poly_mono_deg (Nat.le_max_left d₂ (d₂ * d₁)))
            omega
          · have hq' : q.length ≤ (c₁ * (c₂ + 1) ^ d₁) * P := (hm1 q hq).trans hcp
            omega⟩)
      (fun _ => ⟨1, 0, fun _ _ => ⟨by simp [stepsB], by simp [queriesB], fun _ h => by cases h⟩⟩)
      (fun _ _ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨2 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
        obtain ⟨hl1, hs1, hq1, hm1⟩ := ih₁ A x; obtain ⟨_, hs2, hq2, hm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hL1 := hl1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hQ1 := hq1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        have hQ2 := hq2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
        · have := (hm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith⟩)
      (fun _ _ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨c₁ + c₂ + 1, max d₁ d₂, fun A x => by
        obtain ⟨_, hs1, hq1, hm1⟩ := ih₁ A x; obtain ⟨_, hs2, hq2, hm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hQ1 := hq1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        have hQ2 := hq2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
        · have := (hm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith⟩)
      (fun _ _ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨2 * c₁ + c₂ + 1, max d₁ d₂, fun A x => by
        obtain ⟨hl1, hs1, hq1, hm1⟩ := ih₁ A x; obtain ⟨_, hs2, hq2, hm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hL1 := hl1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hQ1 := hq1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        have hQ2 := hq2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
        · have := (hm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith⟩)
      (fun _ ⟨c, d, ih⟩ => ⟨c + 1, d, fun A x => by
        obtain ⟨hs, hq, hm⟩ := ih A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        exact ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith,
          fun q hq' => by have := hm q hq'; nlinarith⟩⟩)
      (fun _ _ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨c₁ + c₂ + 1, max d₁ d₂, fun A x => by
        obtain ⟨hs1, hq1, hm1⟩ := ih₁ A x; obtain ⟨hs2, hq2, hm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hQ1 := hq1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        have hQ2 := hq2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
        · have := (hm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith⟩)
      (fun _ ⟨c, d, ih⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hql, hqm⟩ := ih A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · have := hqm q hq; nlinarith
        · nlinarith⟩)
      (fun _ _ ⟨_, _, ihB⟩ ⟨_, _, ihp⟩ => poly_range_loop_helper ihB ihp)
      (fun eB eT p ⟨_, _, ihB⟩ ⟨cT, dT, ihT⟩ ⟨_, _, ihp⟩ => by
        obtain ⟨cR, dR, hR⟩ := poly_range_loop_helper ihB ihp
        refine ⟨cR + cT, max dR dT, fun A x => ?_⟩
        obtain ⟨hRs, hRq, hRm⟩ := hR A x
        obtain ⟨_, hsT, hqT, hmT⟩ := ihT A x
        set P := (x.length + 1) ^ max dR dT
        have hRs' : stepsW A eB x + 1 + ((List.range (evalW A eB x).length).map fun i =>
            stepsB A p (pairWord x (List.replicate i true)) + 1).sum ≤ cR * P :=
          hRs.trans (poly_mono_deg (Nat.le_max_left dR dT))
        have hRq' : (queriesW A eB x ++ (List.range (evalW A eB x).length).flatMap fun i =>
            queriesB A p (pairWord x (List.replicate i true))).length ≤ cR * P :=
          hRq.trans (poly_mono_deg (Nat.le_max_left dR dT))
        have hsT' : stepsW A eT x ≤ cT * P := hsT.trans (poly_mono_deg (Nat.le_max_right dR dT))
        have hqT' : (queriesW A eT x).length ≤ cT * P :=
          hqT.trans (poly_mono_deg (Nat.le_max_right dR dT))
        have hdist : (cR + cT) * P = cR * P + cT * P := by ring
        refine ⟨by simp only [stepsB]; omega,
          by simp only [queriesB, List.length_append] at hRq' ⊢; omega, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with (hq | hq) | hq
        · have hq' : q.length ≤ cR * P :=
            (hRm q (List.mem_append_left _ hq)).trans (poly_mono_deg (Nat.le_max_left dR dT))
          omega
        · have hq' : q.length ≤ cT * P :=
            (hmT q hq).trans (poly_mono_deg (Nat.le_max_right dR dT))
          omega
        · have hq' : q.length ≤ cR * P :=
            (hRm q (List.mem_append_right _ hq)).trans (poly_mono_deg (Nat.le_max_left dR dT))
          omega)
      (fun _ _ ⟨_, _, ihL⟩ ⟨_, _, ihp⟩ => poly_entries_loop_helper ihL ihp)
      (fun _ e₁ ⟨cp, dp, ihp⟩ ⟨ce, de, ihe⟩ =>
        ⟨ce + cp * (ce + 1) ^ dp + 1, max de (de * dp), fun A x => by
          obtain ⟨hle, hse, hqle, hqme⟩ := ihe A x
          obtain ⟨hsp, hqlp, hqmp⟩ := ihp A (evalW A e₁ x)
          set P := (x.length + 1) ^ max de (de * dp)
          have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hcp : cp * ((evalW A e₁ x).length + 1) ^ dp ≤ (cp * (ce + 1) ^ dp) * P :=
            (poly_comp_le hle).trans (poly_mono_deg (Nat.le_max_right de _))
          have hse' : stepsW A e₁ x ≤ ce * P := hse.trans (poly_mono_deg (Nat.le_max_left de _))
          have hqe' : (queriesW A e₁ x).length ≤ ce * P :=
            hqle.trans (poly_mono_deg (Nat.le_max_left de _))
          have hdist : (ce + cp * (ce + 1) ^ dp + 1) * P =
              ce * P + (cp * (ce + 1) ^ dp) * P + P := by ring
          refine ⟨by simp only [stepsB]; have := hsp.trans hcp; omega,
            by simp only [queriesB, List.length_append]; have := hqlp.trans hcp; omega,
            fun q hq => ?_⟩
          simp only [queriesB, List.mem_append] at hq
          rcases hq with hq | hq
          · have hq' : q.length ≤ ce * P :=
              (hqme q hq).trans (poly_mono_deg (Nat.le_max_left de (de * dp)))
            omega
          · have hq' : q.length ≤ (cp * (ce + 1) ^ dp) * P := (hqmp q hq).trans hcp
            omega⟩)
      e
  refine ⟨hW, fun p => ?_⟩
  obtain ⟨c, d, h⟩ := hW (.ite p (.const []) (.const []))
  refine ⟨c, d, fun A x => ?_⟩
  obtain ⟨_, hs, hql, hqm⟩ := h A x
  simp only [stepsW, queriesW, List.length_append] at hs hql hqm
  exact ⟨by omega, by omega, fun q hq => hqm q (List.mem_append_left _ hq)⟩

/-- Helper reassociating `pairWord (pairWord ctx x) y` to `pairWord ctx (pairWord x y)`. -/
def reassocCtx : OracleWordProg :=
  .pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))

/-- `reassocCtx` is syntactically oracle-free. -/
theorem reassocCtx_oracleFree : IsOracleFreeW reassocCtx := by
  simp [reassocCtx, IsOracleFreeW]

@[simp] private theorem evalW_reassocCtx (A : Word → Bool) (ctx x y : Word) :
    evalW A reassocCtx (pairWord (pairWord ctx x) y) = pairWord ctx (pairWord x y) := by
  simp [reassocCtx, evalW]

mutual
  /-- Environment-passing oracle substitution for `OracleWordProg`: replaces `.query e` with
  `op (pairWord ctx (substW op e))` on inputs `pairWord ctx x`. -/
  def substW (op : OracleBoolProg) : OracleWordProg → OracleWordProg
    | .id => .snd .id
    | .const w => .const w
    | .append e₁ e₂ => .append (substW op e₁) (substW op e₂)
    | .pair e₁ e₂ => .pair (substW op e₁) (substW op e₂)
    | .fst e => .fst (substW op e)
    | .snd e => .snd (substW op e)
    | .takeLen eB e => .takeLen (substW op eB) (substW op e)
    | .dropLen eB e => .dropLen (substW op eB) (substW op e)
    | .unaryMul e₁ e₂ => .unaryMul (substW op e₁) (substW op e₂)
    | .polyPad c d e => .polyPad c d (substW op e)
    | .wordXor e₁ e₂ => .wordXor (substW op e₁) (substW op e₂)
    | .nthEntry eL eI => .nthEntry (substW op eL) (substW op eI)
    | .ite b e₁ e₂ => .ite (substB op b) (substW op e₁) (substW op e₂)
    | .comp e₁ e₂ => .comp (substW op e₁) (.pair (.fst .id) (substW op e₂))

  /-- Environment-passing oracle substitution for `OracleBoolProg`. -/
  def substB (op : OracleBoolProg) : OracleBoolProg → OracleBoolProg
    | .const b => .const b
    | .eq e₁ e₂ => .eq (substW op e₁) (substW op e₂)
    | .leLen e₁ e₂ => .leLen (substW op e₁) (substW op e₂)
    | .bitAt eW eI => .bitAt (substW op eW) (substW op eI)
    | .not p => .not (substB op p)
    | .and p₁ p₂ => .and (substB op p₁) (substB op p₂)
    | .query e => .comp op (.pair (.fst .id) (substW op e))
    | .allRange eB p => .allRange (substW op eB) (.comp (substB op p) reassocCtx)
    | .countGe eB eT p =>
      .countGe (substW op eB) (substW op eT) (.comp (substB op p) reassocCtx)
    | .allEntries eL p => .allEntries (substW op eL) (.comp (substB op p) reassocCtx)
    | .comp p e => .comp (substB op p) (.pair (.fst .id) (substW op e))
end

/-- `substW`/`substB` preserve syntactic oracle-freeness whenever `op` is oracle-free. -/
theorem subst_oracleFree_mutual {op : OracleBoolProg} (hop : IsOracleFreeB op) :
    (∀ e : OracleWordProg, IsOracleFreeW (substW op e)) ∧
    (∀ p : OracleBoolProg, IsOracleFreeB (substB op p)) := by
  have hW : ∀ e : OracleWordProg, IsOracleFreeW (substW op e) := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => IsOracleFreeW (substW op e))
      (motive_2 := fun p => IsOracleFreeB (substB op p))
      trivial (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ih) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ _ ihb ih₁ ih₂ => ⟨ihb, ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, trivial, ih₂⟩)
      (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ⟨hop, trivial, ih⟩)
      (fun _ _ ihB ihp => ⟨ihB, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ _ ihB ihT ihp => ⟨ihB, ihT, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ ihL ihp => ⟨ihL, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ ihp ihe => ⟨ihp, trivial, ihe⟩)
      e
  exact ⟨hW, fun p => (hW (.ite p (.const []) (.const []))).1⟩

/-- Exact denotational correctness of `substW`/`substB` under any base oracle `A`. -/
theorem eval_subst_mutual (A : Word → Bool) (op : OracleBoolProg) (ctx : Word) :
    (∀ (e : OracleWordProg) (x : Word),
      evalW A (substW op e) (pairWord ctx x) =
        evalW (fun q => evalB A op (pairWord ctx q)) e x) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      evalB A (substB op p) (pairWord ctx x) =
        evalB (fun q => evalB A op (pairWord ctx q)) p x) := by
  let O : Word → Bool := fun q => evalB A op (pairWord ctx q)
  have hW : ∀ (e : OracleWordProg) (x : Word),
      evalW A (substW op e) (pairWord ctx x) = evalW O e x := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, evalW A (substW op e) (pairWord ctx x) = evalW O e x)
      (motive_2 := fun p => ∀ x, evalB A (substB op p) (pairWord ctx x) = evalB O p x)
      (fun _ => by simp [substW, evalW]) (fun _ _ => rfl)
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substW, evalW, ih x])
      (fun _ ih x => by simp [substW, evalW, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ _ ih x => by simp [substW, evalW, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ _ ihb ih₁ ih₂ x => by simp [substW, evalW, ihb x, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₂ x, ih₁])
      (fun _ _ => rfl)
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substB, evalB, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substB, evalB, evalW, ih x, O])
      (fun _ _ ihB ihp x => by
        simp only [substB, evalB, ihB x, evalW_reassocCtx]
        exact list_all_congr fun i _ => ihp _)
      (fun _ _ _ ihB ihT ihp x => by
        simp only [substB, evalB, ihB x, ihT x, evalW_reassocCtx]
        congr 1; exact congrArg (_ ≤ ·) (list_countP_congr fun i _ => ihp _))
      (fun _ _ ihL ihp x => by
        simp only [substB, evalB, ihL x, evalW_reassocCtx]
        exact list_all_congr fun w _ => ihp _)
      (fun _ _ ihp ihe x => by simp [substB, evalB, evalW, ihe x, ihp])
      e
  refine ⟨hW, fun p x => ?_⟩
  have heq := hW (.ite p (.const [true]) (.const [false])) x
  simp only [substW, evalW] at heq
  cases h1 : evalB A (substB op p) (pairWord ctx x) <;>
    cases h2 : evalB O p x <;> simp [h1, h2] at heq ⊢

mutual
  /-- Exact query-trace verification compiler for `OracleWordProg`: returns `true` on `pairWord ctx x`
  iff every query in `queriesW (oracleOf ctx) e x` satisfies `cq (pairWord ctx q) = true`. -/
  def checkQueriesW (op cq : OracleBoolProg) : OracleWordProg → OracleBoolProg
    | .id => .const true
    | .const _ => .const true
    | .append e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .pair e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .fst e => checkQueriesW op cq e
    | .snd e => checkQueriesW op cq e
    | .takeLen eB e => .and (checkQueriesW op cq eB) (checkQueriesW op cq e)
    | .dropLen eB e => .and (checkQueriesW op cq eB) (checkQueriesW op cq e)
    | .unaryMul e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .polyPad _ _ e => checkQueriesW op cq e
    | .wordXor e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .nthEntry eL eI => .and (checkQueriesW op cq eL) (checkQueriesW op cq eI)
    | .ite b e₁ e₂ =>
      .and (checkQueriesB op cq b)
        (bOr (.and (substB op b) (checkQueriesW op cq e₁))
          (.and (.not (substB op b)) (checkQueriesW op cq e₂)))
    | .comp e₁ e₂ =>
      .and (checkQueriesW op cq e₂)
        (.comp (checkQueriesW op cq e₁) (.pair (.fst .id) (substW op e₂)))

  /-- Exact query-trace verification compiler for `OracleBoolProg`. -/
  def checkQueriesB (op cq : OracleBoolProg) : OracleBoolProg → OracleBoolProg
    | .const _ => .const true
    | .eq e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .leLen e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .bitAt eW eI => .and (checkQueriesW op cq eW) (checkQueriesW op cq eI)
    | .not p => checkQueriesB op cq p
    | .and p₁ p₂ => .and (checkQueriesB op cq p₁) (checkQueriesB op cq p₂)
    | .query e => .and (checkQueriesW op cq e) (.comp cq (.pair (.fst .id) (substW op e)))
    | .allRange eB p =>
      .and (checkQueriesW op cq eB)
        (.allRange (substW op eB) (.comp (checkQueriesB op cq p) reassocCtx))
    | .countGe eB eT p =>
      .and (.and (checkQueriesW op cq eB) (checkQueriesW op cq eT))
        (.allRange (substW op eB) (.comp (checkQueriesB op cq p) reassocCtx))
    | .allEntries eL p =>
      .and (checkQueriesW op cq eL)
        (.allEntries (substW op eL) (.comp (checkQueriesB op cq p) reassocCtx))
    | .comp p e =>
      .and (checkQueriesW op cq e)
        (.comp (checkQueriesB op cq p) (.pair (.fst .id) (substW op e)))
end

/-- `checkQueriesW`/`checkQueriesB` are syntactically oracle-free whenever `op` and `cq` are. -/
theorem checkQueries_oracleFree_mutual {op cq : OracleBoolProg}
    (hop : IsOracleFreeB op) (hcq : IsOracleFreeB cq) :
    (∀ e : OracleWordProg, IsOracleFreeB (checkQueriesW op cq e)) ∧
    (∀ p : OracleBoolProg, IsOracleFreeB (checkQueriesB op cq p)) := by
  have hsub := subst_oracleFree_mutual hop
  have hW : ∀ e : OracleWordProg, IsOracleFreeB (checkQueriesW op cq e) := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => IsOracleFreeB (checkQueriesW op cq e))
      (motive_2 := fun p => IsOracleFreeB (checkQueriesB op cq p))
      trivial (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ih) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun b _ _ ihb ih₁ ih₂ => ⟨ihb, ⟨⟨hsub.2 b, ih₁⟩, ⟨hsub.2 b, ih₂⟩⟩⟩)
      (fun _ e₂ ih₁ ih₂ => ⟨ih₂, ih₁, trivial, hsub.1 e₂⟩)
      (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun e ih => ⟨ih, hcq, trivial, hsub.1 e⟩)
      (fun eB _ ihB ihp => ⟨ihB, hsub.1 eB, ihp, reassocCtx_oracleFree⟩)
      (fun eB _ _ ihB ihT ihp => ⟨⟨ihB, ihT⟩, hsub.1 eB, ihp, reassocCtx_oracleFree⟩)
      (fun eL _ ihL ihp => ⟨ihL, hsub.1 eL, ihp, reassocCtx_oracleFree⟩)
      (fun _ e ihp ihe => ⟨ihe, ihp, trivial, hsub.1 e⟩)
      e
  exact ⟨hW, fun p => (hW (.ite p (.const []) (.const []))).1⟩

/-- **Exact Query-Trace Verification Theorem (`eval_checkQueries_mutual`):**
`checkQueriesW`/`checkQueriesB` evaluates to `true` on `pairWord ctx x` iff every query in the
simulated execution under `O := fun q => evalB A op (pairWord ctx q)` satisfies `cq`. -/
theorem eval_checkQueries_mutual (A : Word → Bool) (op cq : OracleBoolProg) (ctx : Word) :
    let O : Word → Bool := fun q => evalB A op (pairWord ctx q)
    (∀ (e : OracleWordProg) (x : Word),
      evalB A (checkQueriesW op cq e) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesW O e x, evalB A cq (pairWord ctx q) = true) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      evalB A (checkQueriesB op cq p) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesB O p x, evalB A cq (pairWord ctx q) = true) := by
  intro O
  have hsubW : ∀ (e : OracleWordProg) (x : Word),
      evalW A (substW op e) (pairWord ctx x) = evalW O e x := (eval_subst_mutual A op ctx).1
  have hsubB : ∀ (p : OracleBoolProg) (x : Word),
      evalB A (substB op p) (pairWord ctx x) = evalB O p x := (eval_subst_mutual A op ctx).2
  have hW : ∀ (e : OracleWordProg) (x : Word),
      evalB A (checkQueriesW op cq e) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesW O e x, evalB A cq (pairWord ctx q) = true := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, evalB A (checkQueriesW op cq e) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesW O e x, evalB A cq (pairWord ctx q) = true)
      (motive_2 := fun p => ∀ x, evalB A (checkQueriesB op cq p) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesB O p x, evalB A cq (pairWord ctx q) = true)
      (fun _ => by simp [checkQueriesW, evalB, queriesW])
      (fun _ _ => by simp [checkQueriesW, evalB, queriesW])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ ih x => ih x) (fun _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun b e₁ e₂ ihb ih₁ ih₂ x => by
        simp only [checkQueriesW, evalB, evalB_bOr, queriesW, List.mem_append, or_imp, forall_and,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ihb x, hsubB b x]
        cases hb : evalB O b x <;> simp [ih₁ x, ih₂ x])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [checkQueriesW, evalB, evalW, queriesW, hsubW e₂ x, ih₁ _, ih₂ x, or_imp, forall_and])
      (fun _ _ => by simp [checkQueriesB, evalB, queriesB])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by
        simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun e ih x => by
        simp [checkQueriesB, evalB, evalW, queriesB, hsubW e x, ih x, or_imp, forall_and])
      (fun eB p ihB ihp x => by
        simp only [checkQueriesB, evalB, queriesB, hsubW eB x, evalW_reassocCtx,
          Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_flatMap, or_imp,
          forall_and, ihB x, ihp]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun q ⟨i, hi, hq⟩ => h2 i hi q hq⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun i hi q hq => h2 q ⟨i, hi, hq⟩⟩)
      (fun eB eT p ihB ihT ihp x => by
        simp only [checkQueriesB, evalB, queriesB, hsubW eB x, evalW_reassocCtx,
          Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_flatMap, or_imp,
          forall_and, ihB x, ihT x, ihp]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, h2⟩, fun q ⟨i, hi, hq⟩ => h3 i hi q hq⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, h2⟩, fun i hi q hq => h3 q ⟨i, hi, hq⟩⟩)
      (fun eL p ihL ihp x => by
        simp only [checkQueriesB, evalB, queriesB, hsubW eL x, evalW_reassocCtx,
          Bool.and_eq_true, List.all_eq_true, List.mem_append, List.mem_flatMap, or_imp,
          forall_and, ihL x, ihp]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun q ⟨w, hw, hq⟩ => h2 w hw q hq⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun w hw q hq => h2 q ⟨w, hw, hq⟩⟩)
      (fun p e ihp ihe x => by
        simp [checkQueriesB, evalB, evalW, queriesB, hsubW e x, ihp _, ihe x, or_imp, forall_and])
      e
  refine ⟨hW, fun p x => ?_⟩
  have hite := hW (.ite p (.const []) (.const [])) x
  simp only [checkQueriesW, evalB, evalB_bOr, queriesW, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.mem_append] at hite
  have hcond : ((evalB A (substB op p) (pairWord ctx x) = true ∧ True) ∨
      (evalB A (substB op p) (pairWord ctx x) = false ∧ True)) := by
    cases evalB A (substB op p) (pairWord ctx x) <;> simp
  have htr : ∀ q, q ∈ queriesB O p x ++
      (if evalB O p x = true then queriesW O (.const []) x else queriesW O (.const []) x) ↔
      q ∈ queriesB O p x := fun q => by
    split_ifs <;> simp [queriesW]
  simpa [hcond, htr] using hite

/-! ## Section 3: Concrete Clocked Complexity Classes, `BP·𝒞`, and Arbitrary-Oracle `Low(𝒞)` -/

/-- Bounded-length alternating quantifier evaluation over an `OracleBoolProg`:
`k` alternating blocks of words of length `≤ m`, starting with `∃` when `ex = true` and `∀`
when `ex = false`. -/
def evalAlt (A : Word → Bool) (p : OracleBoolProg) (m : Nat) : Nat → Bool → Word → Prop
  | 0, _, x => evalB A p x = true
  | k + 1, true, x => ∃ w : Word, w.length ≤ m ∧ evalAlt A p m k false (pairWord x w)
  | k + 1, false, x => ∀ w : Word, w.length ≤ m → evalAlt A p m k true (pairWord x w)

/-- Negating the base predicate flips `evalAlt` between `ex` and `!ex`. -/
theorem evalAlt_not (A : Word → Bool) (p : OracleBoolProg) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (x : Word),
      evalAlt A (.not p) m k ex x ↔ ¬ evalAlt A p m k (!ex) x
  | 0, _, x => by simp [evalAlt, evalB]
  | k + 1, true, x => by
    simp only [evalAlt, Bool.not_true]
    constructor
    · rintro ⟨w, hw, h⟩ hall
      exact (evalAlt_not A p m k false (pairWord x w)).mp h (hall w hw)
    · intro hnot
      rw [Classical.not_forall] at hnot
      rcases hnot with ⟨w, hw⟩
      rw [Classical.not_imp] at hw
      exact ⟨w, hw.1, (evalAlt_not A p m k false (pairWord x w)).mpr hw.2⟩
  | k + 1, false, x => by
    simp only [evalAlt, Bool.not_false, not_exists, not_and]
    constructor
    · intro h w hw
      exact (evalAlt_not A p m k true (pairWord x w)).mp (h w hw)
    · intro h w hw
      exact (evalAlt_not A p m k true (pairWord x w)).mpr (h w hw)

/-- List-accumulator form of bounded alternating quantification (used for prenexing). -/
def evalAltList (P : List Word → Prop) (m : Nat) : Nat → Bool → List Word → Prop
  | 0, _, acc => P acc
  | k + 1, true, acc => ∃ w : Word, w.length ≤ m ∧ evalAltList P m k false (acc ++ [w])
  | k + 1, false, acc => ∀ w : Word, w.length ≤ m → evalAltList P m k true (acc ++ [w])

/-- Congruence of `evalAltList` under pointwise equivalent predicates. -/
theorem evalAltList_congr {P Q : List Word → Prop} (hPQ : ∀ ws, P ws ↔ Q ws) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      evalAltList P m k ex acc ↔ evalAltList Q m k ex acc
  | 0, _, acc => hPQ acc
  | k + 1, true, acc => by
    simp only [evalAltList]
    exact exists_congr fun w => and_congr_right fun _ => evalAltList_congr hPQ m k false _
  | k + 1, false, acc => by
    simp only [evalAltList]
    exact forall_congr' fun w => imp_congr_right fun _ => evalAltList_congr hPQ m k true _

/-- Exact equivalence between `evalAlt` and `evalAltList` via `foldPairs`. -/
theorem evalAlt_iff_evalAltList (A : Word → Bool) (p : OracleBoolProg) (m : Nat) (x : Word) :
    ∀ (k : Nat) (ex : Bool) (acc : List Word),
      evalAlt A p m k ex (foldPairs x acc) ↔
        evalAltList (fun ws => evalB A p (foldPairs x ws) = true) m k ex acc
  | 0, _, _ => Iff.rfl
  | k + 1, true, acc => by
    simp only [evalAlt, evalAltList]
    exact exists_congr fun w => and_congr_right fun _ => by
      simpa only [foldPairs_append_singleton] using
        evalAlt_iff_evalAltList A p m x k false (acc ++ [w])
  | k + 1, false, acc => by
    simp only [evalAlt, evalAltList]
    exact forall_congr' fun w => imp_congr_right fun _ => by
      simpa only [foldPairs_append_singleton] using
        evalAlt_iff_evalAltList A p m x k true (acc ++ [w])

/-- Concrete clocked `P^O`: languages decided by a clocked polynomial-time oracle predicate. -/
def InP (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ p : OracleBoolProg, ∀ x : Word, evalB O p x = L x

/-- Concrete clocked `Σ_k^{P, O}`: `k` bounded alternating quantifier blocks starting with `∃`. -/
def InSigmaP (k : Nat) (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
    evalAlt O p (c * (x.length + 1) ^ d) k true x ↔ L x = true

/-- Concrete clocked `Π_k^{P, O}`: `k` bounded alternating quantifier blocks starting with `∀`. -/
def InPiP (k : Nat) (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
    evalAlt O p (c * (x.length + 1) ^ d) k false x ↔ L x = true

/-- Concrete clocked `NP^O := Σ_1^{P, O}`. -/
abbrev InNP (O : Word → Bool) (L : Word → Bool) : Prop := InSigmaP 1 O L

/-- Concrete clocked `co-NP^O := Π_1^{P, O}`. -/
abbrev InCoNP (O : Word → Bool) (L : Word → Bool) : Prop := InPiP 1 O L

/-- Concrete clocked Polynomial Hierarchy `PH^O := ⋃_k Σ_k^{P, O}`. -/
def InPH (O : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaP k O L

/-- Number of `R`-bit random strings on which `B (pairWord x r)` disagrees with `L x`. -/
def errCount (B L : Word → Bool) (R : Nat) (x : Word) : Nat :=
  ((wordsOfLen R).filter fun r => B (pairWord x r) != L x).length

/-- Exact rational error fraction `errCount B L R x / 2 ^ R : ℚ`. -/
def errFrac (B L : Word → Bool) (R : Nat) (x : Word) : ℚ :=
  (errCount B L R x : ℚ) / ((2 ^ R : Nat) : ℚ)

/-- Parameterized probabilistic operator `BP_ε · 𝒞` with rational error threshold `ε : ℚ`. -/
def InBPGap (ε : ℚ) (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ (B : Word → Bool) (c d : Nat), C B ∧
    ∀ x : Word, errFrac B L (c * (x.length + 1) ^ d) x ≤ ε

/-- Standard Schöning (1989) probabilistic operator `BP · 𝒞 := BP_{1/4} · 𝒞`. -/
def InBP (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  InBPGap (1 / 4 : ℚ) C L

/-- Relativized `BP` operator `BP · (𝒞^O)`. -/
def InBPRel (C : (Word → Bool) → (Word → Bool) → Prop) (O : Word → Bool) (L : Word → Bool) : Prop :=
  InBP (C O) L

/-- Concrete clocked `BPP^O := BP · P^O`. -/
def InBPP (O : Word → Bool) (L : Word → Bool) : Prop := InBP (InP O) L

/-- Concrete clocked `AM^O := BP · NP^O`. -/
def InAM (O : Word → Bool) (L : Word → Bool) : Prop := InBP (InNP O) L

/-- Concrete clocked `co-AM^O := BP · co-NP^O`. -/
def InCoAM (O : Word → Bool) (L : Word → Bool) : Prop := InBP (InCoNP O) L

/-- **Generalized Arbitrary-Oracle Lowness (`Low(𝒞)`):**
Oracle `A` is low for relativized class `Class` iff `Class^A ⊆ Class` (without assuming `A ∈ NP`). -/
def IsLowFor (Class : (Word → Bool) → (Word → Bool) → Prop) (A : Word → Bool) : Prop :=
  ∀ L : Word → Bool, Class A L → Class emptyOracle L

/-- `P^O = Σ_0^{P, O}`. -/
theorem inP_iff_inSigmaP_zero (O L : Word → Bool) : InP O L ↔ InSigmaP 0 O L := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, 0, 0, fun x => by simp [evalAlt, hp x]⟩
  · rintro ⟨p, _, _, hp⟩
    exact ⟨p, fun x => Bool.eq_iff_iff.mpr (by simpa [evalAlt] using hp x)⟩

/-- `P^O = Π_0^{P, O}`. -/
theorem inP_iff_inPiP_zero (O L : Word → Bool) : InP O L ↔ InPiP 0 O L := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, 0, 0, fun x => by simp [evalAlt, hp x]⟩
  · rintro ⟨p, _, _, hp⟩
    exact ⟨p, fun x => Bool.eq_iff_iff.mpr (by simpa [evalAlt] using hp x)⟩

/-- Complementation duality: `L ∈ Π_k^{P, O} ↔ !L ∈ Σ_k^{P, O}`. -/
theorem inPiP_iff_compl_inSigmaP (k : Nat) (O L : Word → Bool) :
    InPiP k O L ↔ InSigmaP k O (fun x => !L x) := by
  constructor
  · rintro ⟨p, c, d, hp⟩
    refine ⟨.not p, c, d, fun x => ?_⟩
    rw [evalAlt_not, Bool.not_true, hp x]
    cases hLx : L x <;> simp [hLx]
  · rintro ⟨p, c, d, hp⟩
    refine ⟨.not p, c, d, fun x => ?_⟩
    rw [evalAlt_not, Bool.not_false, hp x]
    cases hLx : L x <;> simp [hLx]

/-- Complementation duality: `L ∈ Σ_k^{P, O} ↔ !L ∈ Π_k^{P, O}`. -/
theorem inSigmaP_iff_compl_inPiP (k : Nat) (O L : Word → Bool) :
    InSigmaP k O L ↔ InPiP k O (fun x => !L x) := by
  have h := inPiP_iff_compl_inSigmaP k O (fun x => !L x)
  have hdbl : (fun x => !!L x) = L := funext fun x => Bool.not_not (L x)
  rw [hdbl] at h
  exact h.symm

/-- Complement of `InP O L` is `InP O (!L)`. -/
theorem inP_compl {O L : Word → Bool} (h : InP O L) : InP O (fun x => !L x) := by
  rcases h with ⟨p, hp⟩
  exact ⟨.not p, fun x => by simp [evalB, hp x]⟩

/-- Monotonicity of `InBPGap` in the error threshold `ε`. -/
theorem inBPGap_mono {ε₁ ε₂ : ℚ} (hε : ε₁ ≤ ε₂) {C : (Word → Bool) → Prop} {L : Word → Bool}
    (h : InBPGap ε₁ C L) : InBPGap ε₂ C L := by
  rcases h with ⟨B, c, d, hB, herr⟩
  exact ⟨B, c, d, hB, fun x => (herr x).trans hε⟩

/-- Monotonicity of `InBP` in the base class `C`. -/
theorem inBP_mono {C₁ C₂ : (Word → Bool) → Prop} (hC : ∀ B, C₁ B → C₂ B) {L : Word → Bool}
    (h : InBP C₁ L) : InBP C₂ L := by
  rcases h with ⟨B, c, d, hB, herr⟩
  exact ⟨B, c, d, hC B hB, herr⟩

/-- Error fraction is unchanged under simultaneous complementation of `B` and `L`. -/
theorem errCount_compl (B L : Word → Bool) (R : Nat) (x : Word) :
    errCount (fun y => !B y) (fun y => !L y) R x = errCount B L R x := by
  unfold errCount
  congr 1; apply List.filter_congr
  intro r _
  dsimp only
  cases B (pairWord x r) <;> cases L x <;> rfl

/-- `L ∈ co-AM^O ↔ !L ∈ AM^O`. -/
theorem inCoAM_iff_compl_inAM (O L : Word → Bool) :
    InCoAM O L ↔ InAM O (fun x => !L x) := by
  constructor
  · rintro ⟨B, c, d, hB, herr⟩
    refine ⟨fun y => !B y, c, d, (inPiP_iff_compl_inSigmaP 1 O B).mp hB, fun x => ?_⟩
    simpa [errFrac, errCount_compl] using herr x
  · rintro ⟨B, c, d, hB, herr⟩
    refine ⟨fun y => !B y, c, d, (inSigmaP_iff_compl_inPiP 1 O B).mp hB, fun x => ?_⟩
    have h1 := errCount_compl B (fun y => !L y) (c * (x.length + 1) ^ d) x
    have h2 : (fun y => !!L y) = L := funext fun y => Bool.not_not (L y)
    rw [h2] at h1
    simpa [errFrac, h1] using herr x

/-- `BPP^O` is closed under complementation. -/
theorem inBPP_compl {O L : Word → Bool} (h : InBPP O L) : InBPP O (fun x => !L x) := by
  rcases h with ⟨B, c, d, hB, herr⟩
  refine ⟨fun y => !B y, c, d, inP_compl hB, fun x => ?_⟩
  simpa [errFrac, errCount_compl] using herr x

/-- Pure-`ℕ` characterization of `errFrac B L R x ≤ a / b` (`0 < b`). -/
theorem errFrac_le_div_iff (B L : Word → Bool) (R : Nat) (x : Word) {a b : Nat} (hb : 0 < b) :
    errFrac B L R x ≤ (a : ℚ) / (b : ℚ) ↔ b * errCount B L R x ≤ a * 2 ^ R := by
  unfold errFrac
  have h2pos : (0 : ℚ) < ((2 ^ R : Nat) : ℚ) := by positivity
  have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ h2pos hbpos]
  norm_cast
  constructor <;> intro h <;> linarith

/-- Explicit clocked characterization of `InBPP O L` (`BP · P^O = BPP^O`). -/
theorem inBPP_iff_clocked_prob (O L : Word → Bool) :
    InBPP O L ↔ ∃ (p : OracleBoolProg) (c d : Nat), ∀ x : Word,
      4 * ((wordsOfLen (c * (x.length + 1) ^ d)).filter
        fun r => evalB O p (pairWord x r) != L x).length ≤
        2 ^ (c * (x.length + 1) ^ d) := by
  constructor
  · rintro ⟨B, c, d, ⟨p, hp⟩, herr⟩
    refine ⟨p, c, d, fun x => ?_⟩
    have h4 := (errFrac_le_div_iff B L (c * (x.length + 1) ^ d) x (a := 1) (b := 4)
      (by decide)).mp (by simpa using herr x)
    have heq : errCount B L (c * (x.length + 1) ^ d) x =
        ((wordsOfLen (c * (x.length + 1) ^ d)).filter
          fun r => evalB O p (pairWord x r) != L x).length := by
      unfold errCount; congr 1; apply List.filter_congr; intro r _; rw [hp]
    omega
  · rintro ⟨p, c, d, hp⟩
    refine ⟨fun y => evalB O p y, c, d, ⟨p, fun _ => rfl⟩, fun x => ?_⟩
    have h4 := (errFrac_le_div_iff (fun y => evalB O p y) L (c * (x.length + 1) ^ d) x
      (a := 1) (b := 4) (by decide)).mpr (by simpa [errCount] using hp x)
    simpa using h4

/-- Definitional identity `BP · P^O = BPP^O`. -/
theorem sch89_bp_P_eq_BPP (O L : Word → Bool) : InBP (InP O) L ↔ InBPP O L := Iff.rfl

/-- Definitional identity `BP · NP^O = AM^O`. -/
theorem sch89_bp_NP_eq_AM (O L : Word → Bool) : InBP (InNP O) L ↔ InAM O L := Iff.rfl

private def stripFirstQuant : Nat → OracleWordProg
  | 0 => .fst .id
  | n + 1 => .pair (.comp (stripFirstQuant n) (.fst .id)) (.snd .id)

private theorem evalW_stripFirstQuant (O : Word → Bool) :
    ∀ (n : Nat) (x w : Word) (ws : List Word), ws.length = n →
      evalW O (stripFirstQuant n) (foldPairs (pairWord x w) ws) = foldPairs x ws
  | 0, x, w, ws, hlen => by
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp [stripFirstQuant, foldPairs, evalW]
  | n + 1, x, w, ws, hlen => by
    cases ws using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init last =>
      simp only [List.length_append, List.length_singleton, Nat.succ.injEq] at hlen
      simp only [foldPairs_append_singleton, stripFirstQuant, evalW, fstWord_pairWord,
        sndWord_pairWord]
      rw [evalW_stripFirstQuant O n x w init hlen]

/-- `L ∈ InSigmaP k O` implies `L ∈ InPiP (k + 1) O` (prepending one unused `∀` block). -/
theorem inSigmaP_subset_inPiP_succ {k : Nat} {O L : Word → Bool} (h : InSigmaP k O L) :
    InPiP (k + 1) O L := by
  rcases h with ⟨p, c, d, hp⟩
  have halt : ∀ (n : Nat) (ex : Bool) (x w : Word) (ws : List Word),
      ws.length + n = k →
      (evalAlt O (.comp p (stripFirstQuant k)) (c * (x.length + 1) ^ d) n ex
          (foldPairs (pairWord x w) ws) ↔
        evalAlt O p (c * (x.length + 1) ^ d) n ex (foldPairs x ws)) := by
    intro n
    induction n with
    | zero =>
      intro ex x w ws hlen
      simp only [Nat.add_zero] at hlen
      simp only [evalAlt, evalB, evalW_stripFirstQuant O k x w ws hlen]
    | succ n ih =>
      intro ex x w ws hlen
      cases ex
      · simp only [evalAlt]
        exact forall_congr' fun u => imp_congr_right fun _ => by
          simpa only [foldPairs_append_singleton] using
            ih true x w (ws ++ [u]) (by simp; omega)
      · simp only [evalAlt]
        exact exists_congr fun u => and_congr_right fun _ => by
          simpa only [foldPairs_append_singleton] using
            ih false x w (ws ++ [u]) (by simp; omega)
  refine ⟨.comp p (stripFirstQuant k), c, d, fun x => ?_⟩
  simp only [evalAlt]
  constructor
  · intro hforall
    have h0 := hforall [] (Nat.zero_le _)
    have hiff := halt k true x [] [] (by simp)
    simp only [foldPairs, List.foldl_nil] at hiff
    exact (hp x).mp (hiff.mp h0)
  · intro hLx w _
    have hiff := halt k true x w [] (by simp)
    simp only [foldPairs, List.foldl_nil] at hiff
    exact hiff.mpr ((hp x).mpr hLx)

/-- `L ∈ InPiP k O` implies `L ∈ InSigmaP (k + 1) O`. -/
theorem inPiP_subset_inSigmaP_succ {k : Nat} {O L : Word → Bool} (h : InPiP k O L) :
    InSigmaP (k + 1) O L :=
  (inSigmaP_iff_compl_inPiP (k + 1) O L).mpr
    (inSigmaP_subset_inPiP_succ ((inPiP_iff_compl_inSigmaP k O L).mp h))

/-- `L ∈ InSigmaP k O` implies `L ∈ InSigmaP (k + 1) O`. -/
theorem inSigmaP_subset_inSigmaP_succ {k : Nat} {O L : Word → Bool} (h : InSigmaP k O L) :
    InSigmaP (k + 1) O L := by
  rcases h with ⟨p, c, d, hp⟩
  refine ⟨.comp p (.fst .id), c, d, fun x => ?_⟩
  have hpush : ∀ (n : Nat) (ex : Bool) (y : Word),
      evalAlt O (.comp p (.fst .id)) (c * (x.length + 1) ^ d) (n + 1) ex y ↔
        evalAlt O p (c * (x.length + 1) ^ d) n ex y := by
    intro n
    induction n with
    | zero =>
      intro ex y
      cases ex
      · simp only [evalAlt, evalB, evalW, fstWord_pairWord]
        exact ⟨fun h => h [] (Nat.zero_le _), fun h _ _ => h⟩
      · simp only [evalAlt, evalB, evalW, fstWord_pairWord]
        exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨[], Nat.zero_le _, h⟩⟩
    | succ n ih =>
      intro ex y
      cases ex
      · simp only [evalAlt]
        exact forall_congr' fun w => imp_congr_right fun _ => ih true (pairWord y w)
      · simp only [evalAlt]
        exact exists_congr fun w => and_congr_right fun _ => ih false (pairWord y w)
  exact (hpush k true x).trans (hp x)

/-- Monotonicity of `InSigmaP` in the hierarchy level `j ≤ k`. -/
theorem inSigmaP_mono {j k : Nat} (hjk : j ≤ k) {O L : Word → Bool} (h : InSigmaP j O L) :
    InSigmaP k O L := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact inSigmaP_subset_inSigmaP_succ ih

/-- Monotonicity of `InPiP` in the hierarchy level `j ≤ k`. -/
theorem inPiP_mono {j k : Nat} (hjk : j ≤ k) {O L : Word → Bool} (h : InPiP j O L) :
    InPiP k O L :=
  (inPiP_iff_compl_inSigmaP k O L).mpr (inSigmaP_mono hjk ((inPiP_iff_compl_inSigmaP j O L).mp h))

/-- `P^O ⊆ NP^O`. -/
theorem inP_subset_inNP {O L : Word → Bool} (h : InP O L) : InNP O L :=
  inSigmaP_subset_inSigmaP_succ ((inP_iff_inSigmaP_zero O L).mp h)

/-- `P^O ⊆ co-NP^O`. -/
theorem inP_subset_inCoNP {O L : Word → Bool} (h : InP O L) : InCoNP O L :=
  inSigmaP_subset_inPiP_succ ((inP_iff_inSigmaP_zero O L).mp h)

/-- `BPP^O ⊆ AM^O`. -/
theorem inBPP_subset_inAM {O L : Word → Bool} (h : InBPP O L) : InAM O L :=
  inBP_mono (fun _ => inP_subset_inNP) h

/-- `BPP^O ⊆ co-AM^O`. -/
theorem inBPP_subset_inCoAM {O L : Word → Bool} (h : InBPP O L) : InCoAM O L :=
  inBP_mono (fun _ => inP_subset_inCoNP) h

/-- `P^O ⊆ BPP^O` (`0`-bit randomness, zero error). -/
theorem inP_subset_inBPP {O L : Word → Bool} (h : InP O L) : InBPP O L := by
  rcases h with ⟨p, hp⟩
  refine ⟨fun y => evalB O p (fstWord y), 0, 0, ⟨.comp p (.fst .id), fun y => by simp [evalB, evalW]⟩,
    fun x => ?_⟩
  simp [errFrac, errCount, wordsOfLen, hp x]

/-- Any class closed under `fstWord` preimage embeds into `BP · 𝒞` (`𝒞 ⊆ BP · 𝒞`). -/
theorem sch89_class_subset_bp {C : (Word → Bool) → Prop}
    (hfst : ∀ L, C L → C (fun y => L (fstWord y))) {L : Word → Bool} (hL : C L) :
    InBP C L := by
  refine ⟨fun y => L (fstWord y), 0, 0, hfst L hL, fun x => ?_⟩
  simp [errFrac, errCount, wordsOfLen]

end PNP.Sch89
