/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Clocked Advice Machine Model, Delayed Diagonalization, and Padding Core (`PNP.BFS09AdviceHierarchyCore`)

This module establishes the concrete clocked machine foundation for our formalization of
Harry Buhrman, Lance Fortnow, and Rahul Santhanam, *"Unconditional Lower Bounds against Advice"*
(*ICALP 2009*, LNCS 5555, pp. 195–209, `doi:10.1007/978-3-642-02927-1_18`):

1. **Binary Words, Self-Delimiting Pairing, Enumeration, and Avoidance (`Section 1`):**
   - Defines `Word := List Bool`, self-delimiting `pairWord` / `unpairWord` and
     `pairNatWord` / `unpairNatWord`, exact finite enumerators `wordsOfLen` / `wordsUpTo` /
     `indexedWords`, and bijective indexing `wordOfIdx` / `idxOfWord` on `{0, 1}^n`.
   - Proves the choice-free halving-based avoidance lemma `avoidingVec_spec`: given any family of
     Boolean functions indexed by advice strings of length `≤ a`, `avoidingVec` constructively
     produces a predicate on `0..a` differing from every such advice string on some index `i ≤ a`.
2. **Concrete Finite-Syntax Clocked Oracle/Advice Machine Model (`Section 2`):**
   - Defines `BFS09Prog`, a concrete countable inductive machine syntax with an explicit
     bijective Gödel coding `encodeProg` / `decodeProg` (`decodeProg_encodeProg`) built over
     bit-interleaving `mixNat`.
   - Defines the unified step-counted and query-counted evaluator `evalCore` (supporting both
     live oracle access `evalTrace` and pre-recorded answer tapes `evalWithAnswers`), proving
     oracle footprint congruence (`evalTrace_congr`), prefix determinism
     (`evalCore_query_prefix_det`), fuel/query monotonicity (`evalCore_mono`), and explicit
     step-cost accounting with zero uncharged exponential searches.
3. **Complexity Classes with Advice and Core Inclusions (`Section 3`):**
   - Defines `InDTIMEAdvice`, `InNTIMEAdvice`, `InPNPAdvice` (`P^{NP[q]}/a`), `InMATIMEAdvice`,
     `InBPTIMEAdvice`, exponential classes `InE`, `InEXP`, `InNE`, `InNEXP`, `InMAEXP`, `InBPEXP`,
     and relativized classes `InNEXPOracle`, `InIONPOracle`, `InIOPOracle`.
   - Proves constructive inclusions (`EXP ⊆ NEXP ⊆ MAEXP`, `EXP ⊆ BPEXP ⊆ MAEXP`,
     `NTIME(t)/a ⊆ DTIME(2^{O(t)})/a`, `P^{NP[q]}(t)/a ⊆ DTIME(2^{O(t)})/a`,
     `MATIME(t)/a ⊆ DTIME(2^{O(t)})/a`, `BPTIME(t)/a ⊆ DTIME(2^{O(t)})/a`, `NP/a ⊆ NE/a`).
4. **Hierarchies, Universal `E`/`NE`, Advice-to-Input Padding, and Theorem 4 (`Section 4`):**
   - Proves **BFS09 Lemma 2 (`bfs09_dtime_advice_hierarchy`):** unconditional deterministic time
     hierarchy with advice (`DTIME(2^{(n+2)^{k+1}}) ⊄ DTIME(2^{(n+2)^k}) / (n+2)^k` and
     `EXP ⊄ P / n^c`), plus explicit non-vacuity (`exists_not_inNTIMEAdvice`).
   - Proves **Zak's (1983) Nondeterministic Time Hierarchy (`zak_ntime_hierarchy`):** concrete
     delayed-diagonalization separation `NTIME(2^{n+2}) ⊊ NTIME(2^{(n+2)^2})`.
   - Constructs `univELang ∈ InEXP` and `univNELang ∈ InNEXP`, and proves **BFS09 Advice-to-Input
     Padding** (`bfs09_advice_to_input_padding`) and **BFS09 Theorem 4**
     (`bfs09_cexp_not_in_cp_poly_advice`) for any syntactic measure between `DTIME(t)` and
     `DTIME(2^{O(t)})`.
-/

set_option autoImplicit false

namespace PNP.BFS09AdviceHierarchyCore

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Enumeration, and Avoidance -/

/-- Binary words over `Bool` (definitionally identical to `List Bool`). -/
abbrev Word := List Bool

/-- Unary prefix `1^n 0` of length `n + 1`. -/
def unary (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading unary prefix `1^n 0`, returning `some (n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]; rfl

/-- Soundness of `parseUnary`: any word parsing to `(n, rest)` equals `unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (w : Word) (n : Nat) (rest : Word),
    parseUnary w = some (n, rest) → w = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: rs, n, rest, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnary] at h
    cases hp : parseUnary rs with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := parseUnary_sound rs p.1 p.2 hp
      simp [unary, List.replicate_succ, ih]

/-- Self-delimiting pairing of a natural number and a word: `unary e ++ x`. -/
def pairNatWord (e : Nat) (x : Word) : Word :=
  unary e ++ x

/-- Inverse of `pairNatWord`. -/
def unpairNatWord (z : Word) : Option (Nat × Word) :=
  parseUnary z

/-- Exact length of `pairNatWord e x`. -/
@[simp] theorem pairNatWord_length (e : Nat) (x : Word) :
    (pairNatWord e x).length = e + 1 + x.length := by
  simp [pairNatWord, Nat.add_assoc]

/-- Round-trip law for `pairNatWord` and `unpairNatWord`. -/
@[simp] theorem unpairNatWord_pairNatWord (e : Nat) (x : Word) :
    unpairNatWord (pairNatWord e x) = some (e, x) :=
  parseUnary_unary_append e x

/-- Soundness of `unpairNatWord`: `e + 1 + u.length = z.length`. -/
theorem unpairNatWord_length {z u : Word} {e : Nat} (h : unpairNatWord z = some (e, u)) :
    e + 1 + u.length = z.length := by
  have hs := parseUnary_sound z e u h; subst hs; simp [Nat.add_assoc]

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word :=
  unary x.length ++ x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match parseUnary z with
  | none => none
  | some (k, rest) =>
    if k ≤ rest.length then some (rest.take k, rest.drop k) else none

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWord]; omega

/-- Round-trip law for `pairWord` and `unpairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_unary_append]
  simp

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg unpairWord h; simpa using h'

/-- Soundness of `unpairWord`: `unpairWord z = some (x, y)` implies `z = pairWord x y`. -/
theorem unpairWord_sound {z x y : Word} (h : unpairWord z = some (x, y)) :
    z = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary z with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hs := parseUnary_sound z p.1 p.2 hp
      have htk : (p.2.take p.1).length = p.1 := by simp [Nat.min_eq_left hle]
      rw [hs, pairWord, htk, List.append_assoc, List.take_append_drop]
    · cases h

/-- All binary words of exact length `n`, in canonical order. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    let prev := wordsOfLen n
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Exact cardinality of `wordsOfLen n` is `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership characterization: `w ∈ wordsOfLen n ↔ w.length = n`. -/
theorem mem_wordsOfLen_iff : ∀ (n : Nat) (w : Word), w ∈ wordsOfLen n ↔ w.length = n
  | 0, w => by cases w <;> simp [wordsOfLen]
  | n + 1, w => by
    cases w with
    | nil =>
      simp only [wordsOfLen, List.mem_append, List.mem_map, List.length_nil]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
      · intro h; cases h
    | cons b bs =>
      simp only [wordsOfLen, List.mem_append, List.mem_map, List.length_cons, Nat.succ.injEq]
      cases b
      · constructor
        · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
          · injection heq with _ hu'; subst hu'
            exact (mem_wordsOfLen_iff n u).mp hu
          · cases heq
        · intro h; left; exact ⟨bs, (mem_wordsOfLen_iff n bs).mpr h, rfl⟩
      · constructor
        · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
          · cases heq
          · injection heq with _ hu'; subst hu'
            exact (mem_wordsOfLen_iff n u).mp hu
        · intro h; right; exact ⟨bs, (mem_wordsOfLen_iff n bs).mpr h, rfl⟩

/-- Mapping an injective function preserves `List.Nodup`. -/
theorem nodup_map_injective {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | _ :: _, List.Pairwise.cons h1 h2 =>
    List.Pairwise.cons (fun _ hb => by
      rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
      exact fun heq => h1 y hy (hf _ _ heq)) (nodup_map_injective hf h2)

/-- `wordsOfLen n` contains no duplicate words. -/
theorem wordsOfLen_nodup : ∀ n : Nat, (wordsOfLen n).Nodup
  | 0 => by simp [wordsOfLen]
  | n + 1 => by
    have ih := wordsOfLen_nodup n
    simp only [wordsOfLen]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_injective (fun _ _ h => (List.cons.inj h).2) ih
    · exact nodup_map_injective (fun _ _ h => (List.cons.inj h).2) ih
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩; rcases hy with ⟨v, _, rfl⟩; cases hxy

/-- All binary words of length at most `n`. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Exact length bound `(wordsUpTo n).length < 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_lt (n : Nat) : (wordsUpTo n).length < 2 ^ (n + 1) := by
  induction n with
  | zero => simp [wordsUpTo, wordsOfLen]
  | succ k ih =>
    simp only [wordsUpTo, List.length_append, wordsOfLen_length]
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- Membership characterization: `w ∈ wordsUpTo n ↔ w.length ≤ n`. -/
theorem mem_wordsUpTo_iff : ∀ (n : Nat) (w : Word), w ∈ wordsUpTo n ↔ w.length ≤ n
  | 0, w => by simp [wordsUpTo, mem_wordsOfLen_iff]
  | n + 1, w => by
    simp only [wordsUpTo, List.mem_append, mem_wordsUpTo_iff n, mem_wordsOfLen_iff]; omega

/-- Canonical `n`-bit LSB-first binary word representing `i`. -/
def wordOfIdx : Nat → Nat → Word
  | 0, _ => []
  | n + 1, i => (i % 2 == 1) :: wordOfIdx n (i / 2)

/-- Exact length of `wordOfIdx n i`. -/
@[simp] theorem wordOfIdx_length : ∀ (n i : Nat), (wordOfIdx n i).length = n
  | 0, _ => rfl
  | n + 1, i => by simp [wordOfIdx, wordOfIdx_length n (i / 2)]

/-- Decode an LSB-first binary word into its natural number index. -/
def idxOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * idxOfWord bs

/-- `idxOfWord` is bounded strictly below `2 ^ w.length`. -/
theorem idxOfWord_lt : ∀ w : Word, idxOfWord w < 2 ^ w.length
  | [] => by simp [idxOfWord]
  | b :: bs => by
    have ih := idxOfWord_lt bs
    simp only [idxOfWord, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- `idxOfWord` is a left inverse to `wordOfIdx n` on `{0, ..., 2^n - 1}`. -/
theorem idxOfWord_wordOfIdx : ∀ (n i : Nat), i < 2 ^ n → idxOfWord (wordOfIdx n i) = i
  | 0, i, hi => by simp only [Nat.pow_zero] at hi; simp [wordOfIdx, idxOfWord]; omega
  | n + 1, i, hi => by
    have hdiv : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    have ih := idxOfWord_wordOfIdx n (i / 2) hdiv
    simp only [wordOfIdx, idxOfWord, ih]
    rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- `wordOfIdx n` is a left inverse to `idxOfWord` on words of length `n`. -/
theorem wordOfIdx_idxOfWord : ∀ (w : Word), wordOfIdx w.length (idxOfWord w) = w
  | [] => rfl
  | b :: bs => by
    have ih := wordOfIdx_idxOfWord bs
    simp only [List.length_cons, idxOfWord, wordOfIdx]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have h1 : (2 * idxOfWord bs) % 2 = 0 := by omega
      have h2 : (2 * idxOfWord bs) / 2 = idxOfWord bs := by omega
      simp [h1, h2, ih]
    · simp only [↓reduceIte]
      have h1 : (1 + 2 * idxOfWord bs) % 2 = 1 := by omega
      have h2 : (1 + 2 * idxOfWord bs) / 2 = idxOfWord bs := by omega
      simp [h1, h2, ih]

/-- `wordOfIdx n` is injective on indices `< 2 ^ n`. -/
theorem wordOfIdx_injective {n i j : Nat} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : wordOfIdx n i = wordOfIdx n j) : i = j := by
  have h' := congrArg idxOfWord h
  rw [idxOfWord_wordOfIdx n i hi, idxOfWord_wordOfIdx n j hj] at h'
  exact h'

/-- Canonical ordering of `{0, 1}^n` by `idxOfWord`: `(List.range (2^n)).map (wordOfIdx n)`. -/
def indexedWords (n : Nat) : List Word :=
  (List.range (2 ^ n)).map (wordOfIdx n)

/-- Length of `indexedWords n` is `2 ^ n`. -/
@[simp] theorem indexedWords_length (n : Nat) : (indexedWords n).length = 2 ^ n := by
  simp [indexedWords]

/-- Element at `idxOfWord x` in `indexedWords x.length` is `x` itself. -/
theorem indexedWords_getElem?_idxOfWord (x : Word) :
    (indexedWords x.length)[idxOfWord x]? = some x := by
  have hlt : idxOfWord x < (indexedWords x.length).length := by
    rw [indexedWords_length]; exact idxOfWord_lt x
  rw [List.getElem?_eq_getElem hlt]
  simp [indexedWords, wordOfIdx_idxOfWord]

/-- Constructive halving step: given an active candidate list and column `i`, picks the minority
Boolean value and filters to the remaining consistent candidates. -/
def avoidStep (f : Word → Nat → Bool) (active : List Word) (i : Nat) : Bool × List Word :=
  let yes := active.filter (fun adv => f adv i)
  let no := active.filter (fun adv => !(f adv i))
  if yes.length ≤ no.length then (true, yes) else (false, no)

/-- Filter partition length identity: `|filter p xs| + |filter (!p) xs| = |xs|`. -/
theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun a => !p a)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hp : p x <;> simp [hp] <;> omega

/-- Each `avoidStep` cuts the active candidate set at least in half. -/
theorem avoidStep_length_halves (f : Word → Nat → Bool) (active : List Word) (i : Nat) :
    2 * (avoidStep f active i).2.length ≤ active.length := by
  unfold avoidStep; dsimp only
  have hsum := length_filter_add_not (fun adv => f adv i) active
  split
  · rename_i hle; dsimp only; omega
  · rename_i hgt; dsimp only; omega

/-- Every active candidate matching the chosen bit at column `i` survives `avoidStep`. -/
theorem avoidStep_mem_of_eq (f : Word → Nat → Bool) (active : List Word) (i : Nat)
    {adv : Word} (hmem : adv ∈ active) (heq : f adv i = (avoidStep f active i).1) :
    adv ∈ (avoidStep f active i).2 := by
  unfold avoidStep at heq ⊢; dsimp only at heq ⊢
  split at heq
  · rename_i hle; simp only [hle, ↓reduceIte]; exact List.mem_filter.mpr ⟨hmem, heq⟩
  · rename_i hgt; simp only [hgt, ↓reduceIte]
    exact List.mem_filter.mpr ⟨hmem, by simp [heq]⟩

/-- Run `avoidStep` starting from an arbitrary initial candidate list `init` for `k` columns. -/
def avoidRun (f : Word → Nat → Bool) (init : List Word) : Nat → List Word × List Bool
  | 0 => (init, [])
  | k + 1 =>
    let st := avoidRun f init k
    let r := avoidStep f st.1 k
    (r.2, st.2 ++ [r.1])

/-- Exact length of the chosen-bit list produced by `avoidRun`. -/
@[simp] theorem avoidRun_bits_length (f : Word → Nat → Bool) (init : List Word) (k : Nat) :
    (avoidRun f init k).2.length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [avoidRun, ih]

/-- Geometric decay invariant of `avoidRun`: `2 ^ k * |remaining| ≤ |init|`. -/
theorem avoidRun_length_le (f : Word → Nat → Bool) (init : List Word) (k : Nat) :
    2 ^ k * (avoidRun f init k).1.length ≤ init.length := by
  induction k with
  | zero => simp [avoidRun]
  | succ m ih =>
    simp only [avoidRun]
    have hhalf := avoidStep_length_halves f (avoidRun f init m).1 m
    rw [Nat.pow_succ]
    calc
      2 ^ m * 2 * (avoidStep f (avoidRun f init m).1 m).2.length
          = 2 ^ m * (2 * (avoidStep f (avoidRun f init m).1 m).2.length) := by rw [Nat.mul_assoc]
      _ ≤ 2 ^ m * (avoidRun f init m).1.length := Nat.mul_le_mul_left _ hhalf
      _ ≤ init.length := ih

/-- Prefix stability: bit `i < k` in `avoidRun f init k` is independent of later rounds. -/
theorem avoidRun_getD_lt (f : Word → Nat → Bool) (init : List Word) :
    ∀ {k i : Nat}, i < k →
      (avoidRun f init k).2.getD i false = (avoidStep f (avoidRun f init i).1 i).1
  | 0, _, hi => by omega
  | m + 1, i, hi => by
    simp only [avoidRun]
    by_cases hlt : i < m
    · have hlen : i < (avoidRun f init m).2.length := by rw [avoidRun_bits_length]; exact hlt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      simpa [List.getD_eq_getElem?_getD] using avoidRun_getD_lt f init hlt
    · have heq : i = m := by omega
      subst heq
      have hlen : (avoidRun f init i).2.length = i := avoidRun_bits_length f init i
      simp [List.getD_eq_getElem?_getD, hlen]

/-- Candidate survival invariant for `avoidRun`. -/
theorem avoidRun_mem_of_agree (f : Word → Nat → Bool) (init : List Word) :
    ∀ (k : Nat) {adv : Word}, adv ∈ init →
      (∀ i < k, f adv i = (avoidRun f init k).2.getD i false) →
      adv ∈ (avoidRun f init k).1
  | 0, _, hmem, _ => hmem
  | m + 1, adv, hmem, hagree => by
    simp only [avoidRun]
    have hprev : adv ∈ (avoidRun f init m).1 := by
      refine avoidRun_mem_of_agree f init m hmem ?_
      intro i hi
      have h1 := hagree i (Nat.lt_succ_of_lt hi)
      rw [avoidRun_getD_lt f init (Nat.lt_succ_of_lt hi)] at h1
      rw [avoidRun_getD_lt f init hi]; exact h1
    have hcur : f adv m = (avoidStep f (avoidRun f init m).1 m).1 := by
      have h1 := hagree m (Nat.lt_succ_self m)
      rw [avoidRun_getD_lt f init (Nat.lt_succ_self m)] at h1; exact h1
    exact avoidStep_mem_of_eq f (avoidRun f init m).1 m hprev hcur

/-- Bit `i` of the constructive avoidance vector against all advice strings of length `≤ a`. -/
def avoidingVec (f : Word → Nat → Bool) (a i : Nat) : Bool :=
  (avoidRun f (wordsUpTo a) (a + 1)).2.getD i false

/-- **Constructive Advice Avoidance Lemma:** For any family `f : Word → Nat → Bool` and any
advice bound `a`, `avoidingVec f a` differs from `f adv` on at least one index `i ≤ a` for
every advice word `adv` of length `≤ a`. -/
theorem avoidingVec_spec (f : Word → Nat → Bool) (a : Nat) (adv : Word) (hadv : adv.length ≤ a) :
    ∃ i : Nat, i ≤ a ∧ avoidingVec f a i ≠ f adv i := by
  exact Classical.byContradiction fun h => by
    have hall : ∀ i < a + 1, f adv i = (avoidRun f (wordsUpTo a) (a + 1)).2.getD i false := by
      intro i hi
      by_cases heq : avoidingVec f a i = f adv i
      · exact heq.symm
      · exact absurd ⟨i, by omega, heq⟩ h
    have hmem : adv ∈ (avoidRun f (wordsUpTo a) (a + 1)).1 :=
      avoidRun_mem_of_agree f (wordsUpTo a) (a + 1) ((mem_wordsUpTo_iff a adv).mpr hadv) hall
    have hpos : 1 ≤ (avoidRun f (wordsUpTo a) (a + 1)).1.length := List.length_pos_of_mem hmem
    have hle := avoidRun_length_le f (wordsUpTo a) (a + 1)
    have hlt := wordsUpTo_length_lt a
    have hmul : 2 ^ (a + 1) ≤ 2 ^ (a + 1) * (avoidRun f (wordsUpTo a) (a + 1)).1.length :=
      Nat.le_mul_of_pos_right _ hpos
    omega

/-! ## Section 2: Concrete Countable Clocked Oracle/Advice Machine Model (`BFS09Prog`) -/

/-- Bit-interleaving pairing of two natural numbers (linear bit-length, fast inverse). -/
def mixNat (a b : Nat) : Nat :=
  if a = 0 ∧ b = 0 then 0
  else (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)
termination_by a + b

/-- Left projection inverse to `mixNat`. -/
def unmixFst (n : Nat) : Nat :=
  if n = 0 then 0 else (n % 2) + 2 * unmixFst (n / 4)
termination_by n

/-- Right projection inverse to `mixNat`. -/
def unmixSnd (n : Nat) : Nat :=
  if n = 0 then 0 else ((n / 2) % 2) + 2 * unmixSnd (n / 4)
termination_by n

/-- `mixNat a b = 0` iff `a = 0 ∧ b = 0`. -/
theorem mixNat_eq_zero_iff (a b : Nat) : mixNat a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold mixNat
  split
  · rename_i h; simp [h]
  · rename_i h
    constructor
    · intro hz
      have ha0 : a % 2 = 0 := by omega
      have hb0 : b % 2 = 0 := by omega
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have ih := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      omega
    · intro hab; exact absurd hab h
termination_by a + b

/-- `unmixFst (mixNat a b) = a`. -/
theorem unmixFst_mixNat (a b : Nat) : unmixFst (mixNat a b) = a := by
  unfold mixNat
  split
  · rename_i h; rcases h with ⟨rfl, rfl⟩; simp [unmixFst]
  · rename_i h
    have hpos : (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2) ≠ 0 := by
      intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have hsub := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      exact h ⟨ha, hb⟩
    conv => lhs; unfold unmixFst
    simp only [hpos, ↓reduceIte]
    have hmod : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) % 2 = a % 2 := by omega
    have hdiv : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 4 =
        mixNat (a / 2) (b / 2) := by omega
    rw [hmod, hdiv, unmixFst_mixNat (a / 2) (b / 2)]; omega
termination_by a + b

/-- `unmixSnd (mixNat a b) = b`. -/
theorem unmixSnd_mixNat (a b : Nat) : unmixSnd (mixNat a b) = b := by
  unfold mixNat
  split
  · rename_i h; rcases h with ⟨rfl, rfl⟩; simp [unmixSnd]
  · rename_i h
    have hpos : (a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2) ≠ 0 := by
      intro hz
      have hm0 : mixNat (a / 2) (b / 2) = 0 := by omega
      have hsub := (mixNat_eq_zero_iff (a / 2) (b / 2)).mp hm0
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      exact h ⟨ha, hb⟩
    conv => lhs; unfold unmixSnd
    simp only [hpos, ↓reduceIte]
    have hmod : (((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 2) % 2 = b % 2 := by omega
    have hdiv : ((a % 2) + 2 * (b % 2) + 4 * mixNat (a / 2) (b / 2)) / 4 =
        mixNat (a / 2) (b / 2) := by omega
    rw [hmod, hdiv, unmixSnd_mixNat (a / 2) (b / 2)]; omega
termination_by a + b

/-- `unmixFst n ≤ n`. -/
theorem unmixFst_le (n : Nat) : unmixFst n ≤ n := by
  unfold unmixFst; split
  · omega
  · have := unmixFst_le (n / 4); omega
termination_by n

/-- `unmixSnd n ≤ n`. -/
theorem unmixSnd_le (n : Nat) : unmixSnd n ≤ n := by
  unfold unmixSnd; split
  · omega
  · have := unmixSnd_le (n / 4); omega
termination_by n

/-- Finite syntactic specification of time and advice bounds for `BFS09Prog`. -/
inductive TimeSpec where
  -- Constant bound `k`.
  | const (k : Nat)
  -- Polynomial bound `c * (n + 1) ^ d`.
  | poly (c d : Nat)
  -- Shifted power bound `(n + 2) ^ d`.
  | shiftedPow (d : Nat)
  -- Exponential bound `2 ^ ((n + 2) ^ k)`.
  | expPow (k : Nat)
  -- Exponential-of-polynomial bound `2 ^ (c * (n + 2) ^ d)`.
  | expPoly (c d : Nat)
  -- Doubly-exponential bound `2 ^ (2 ^ (c * (n + 2)))`.
  | doubleExp (c : Nat)
  deriving DecidableEq, Repr

/-- Evaluate a syntactic `TimeSpec` at input length `n`. -/
def evalTimeSpec : TimeSpec → Nat → Nat
  | .const k, _ => k
  | .poly c d, n => c * (n + 1) ^ d
  | .shiftedPow d, n => (n + 2) ^ d
  | .expPow k, n => 2 ^ ((n + 2) ^ k)
  | .expPoly c d, n => 2 ^ (c * (n + 2) ^ d)
  | .doubleExp c, n => 2 ^ (2 ^ (c * (n + 2)))

/-- Encode a `TimeSpec` as a natural number. -/
def encodeTimeSpec : TimeSpec → Nat
  | .const k => 6 * k
  | .poly c d => 6 * mixNat c d + 1
  | .shiftedPow d => 6 * d + 2
  | .expPow k => 6 * k + 3
  | .expPoly c d => 6 * mixNat c d + 4
  | .doubleExp c => 6 * c + 5

/-- Decode a natural number back to a `TimeSpec`. -/
def decodeTimeSpec (n : Nat) : TimeSpec :=
  let q := n / 6
  match n % 6 with
  | 0 => .const q
  | 1 => .poly (unmixFst q) (unmixSnd q)
  | 2 => .shiftedPow q
  | 3 => .expPow q
  | 4 => .expPoly (unmixFst q) (unmixSnd q)
  | _ => .doubleExp q

/-- Round-trip law: `decodeTimeSpec (encodeTimeSpec t) = t`. -/
@[simp] theorem decodeTimeSpec_encodeTimeSpec (t : TimeSpec) :
    decodeTimeSpec (encodeTimeSpec t) = t := by
  cases t with
  | const k => simp [encodeTimeSpec, decodeTimeSpec]
  | poly c d =>
    simp only [encodeTimeSpec, decodeTimeSpec]
    rw [show (6 * mixNat c d + 1) / 6 = mixNat c d by omega,
        show (6 * mixNat c d + 1) % 6 = 1 by omega]
    simp [unmixFst_mixNat, unmixSnd_mixNat]
  | shiftedPow d =>
    simp only [encodeTimeSpec, decodeTimeSpec]
    rw [show (6 * d + 2) / 6 = d by omega, show (6 * d + 2) % 6 = 2 by omega]; rfl
  | expPow k =>
    simp only [encodeTimeSpec, decodeTimeSpec]
    rw [show (6 * k + 3) / 6 = k by omega, show (6 * k + 3) % 6 = 3 by omega]; rfl
  | expPoly c d =>
    simp only [encodeTimeSpec, decodeTimeSpec]
    rw [show (6 * mixNat c d + 4) / 6 = mixNat c d by omega,
        show (6 * mixNat c d + 4) % 6 = 4 by omega]
    simp [unmixFst_mixNat, unmixSnd_mixNat]
  | doubleExp c =>
    simp only [encodeTimeSpec, decodeTimeSpec]
    rw [show (6 * c + 5) / 6 = c by omega, show (6 * c + 5) % 6 = 5 by omega]; rfl

/-- Encode a binary word into a natural number bijectively. -/
def encodeWord : Word → Nat
  | [] => 0
  | false :: ws => 2 * encodeWord ws + 1
  | true :: ws => 2 * encodeWord ws + 2

/-- Decode a natural number back into a binary word. -/
def decodeWord (n : Nat) : Word :=
  if n = 0 then []
  else if n % 2 = 1 then false :: decodeWord ((n - 1) / 2)
  else true :: decodeWord ((n - 2) / 2)
termination_by n

/-- Round-trip law: `decodeWord (encodeWord w) = w`. -/
@[simp] theorem decodeWord_encodeWord : ∀ w : Word, decodeWord (encodeWord w) = w
  | [] => by simp [encodeWord, decodeWord]
  | false :: ws => by
    conv => lhs; unfold encodeWord decodeWord
    simp [show (2 * encodeWord ws + 1) % 2 = 1 by omega, decodeWord_encodeWord ws]
  | true :: ws => by
    conv => lhs; unfold encodeWord decodeWord
    simp [decodeWord_encodeWord ws]

/-- Encode a finite lookup table `List (Word × Bool)` into `Nat`. -/
def encodeTable : List (Word × Bool) → Nat
  | [] => 0
  | (w, b) :: rest => mixNat (2 * encodeWord w + if b then 1 else 0) (encodeTable rest) + 1

/-- Decode a natural number back to a finite lookup table `List (Word × Bool)`. -/
def decodeTable (n : Nat) : List (Word × Bool) :=
  if hn : n = 0 then []
  else
    let head := unmixFst (n - 1)
    let tail := unmixSnd (n - 1)
    have hlt : tail < n := by have := unmixSnd_le (n - 1); omega
    (decodeWord (head / 2), head % 2 == 1) :: decodeTable tail
termination_by n

/-- Round-trip law: `decodeTable (encodeTable tbl) = tbl`. -/
@[simp] theorem decodeTable_encodeTable :
    ∀ tbl : List (Word × Bool), decodeTable (encodeTable tbl) = tbl
  | [] => by simp [encodeTable, decodeTable]
  | (w, b) :: rest => by
    conv => lhs; unfold encodeTable decodeTable
    let m := mixNat (2 * encodeWord w + if b then 1 else 0) (encodeTable rest)
    simp only [show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeTable_encodeTable rest]
    cases b
    · simp
    · simp [show (2 * encodeWord w + 1) / 2 = encodeWord w by omega,
        show (2 * encodeWord w + 1) % 2 = 1 by omega]

/-- Look up a word in a finite `(Word × Bool)` table, defaulting to `false`. -/
def lookupTable (tbl : List (Word × Bool)) (x : Word) : Bool :=
  match tbl.find? (fun p => p.1 == x) with
  | some (_, b) => b
  | none => false

/-- Finite table encoding a language `L` on all words of length `< N₀`. -/
def finitePatchTable (L : Word → Bool) (N₀ : Nat) : List (Word × Bool) :=
  match N₀ with
  | 0 => []
  | k + 1 => (wordsUpTo k).map (fun x => (x, L x))

/-- `lookupTable (finitePatchTable L N₀) x = L x` for every word `x` with `x.length < N₀`. -/
theorem lookupTable_finitePatchTable (L : Word → Bool) (N₀ : Nat) {x : Word}
    (hx : x.length < N₀) : lookupTable (finitePatchTable L N₀) x = L x := by
  cases N₀ with
  | zero => omega
  | succ k =>
    unfold lookupTable finitePatchTable
    have hmem : (x, L x) ∈ (wordsUpTo k).map (fun y => (y, L y)) :=
      List.mem_map.mpr ⟨x, (mem_wordsUpTo_iff k x).mpr (by omega), rfl⟩
    cases hf : ((wordsUpTo k).map (fun y => (y, L y))).find? (fun p => p.1 == x) with
    | none => have := List.find?_eq_none.mp hf (x, L x) hmem; simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_pred := List.find?_some hf
      simp only [beq_iff_eq] at hp_pred
      rcases List.mem_map.mp hp_mem with ⟨y, _, hy⟩
      subst hy; exact congrArg L hp_pred

/-- Finite syntactic expression producing an oracle query word from the machine tapes. -/
inductive WordExpr where
  -- The input word `x`.
  | wInput
  -- The witness word `w`.
  | wWitness
  -- The random coin word `r`.
  | wCoins
  -- The advice word `adv`.
  | wAdvice
  -- The sequence of previous oracle answers `prev`.
  | wPrevAns
  -- A fixed literal word `u`.
  | wConst (u : Word)
  -- Concatenation of two query expressions.
  | wAppend (e₁ e₂ : WordExpr)
  -- Self-delimiting pairing of two query expressions.
  | wPair (e₁ e₂ : WordExpr)
  deriving DecidableEq, Repr

/-- Evaluate a `WordExpr` against tapes `(x, w, r, adv, prev)`. -/
def evalWordExpr (e : WordExpr) (x w r adv prev : Word) : Word :=
  match e with
  | .wInput => x
  | .wWitness => w
  | .wCoins => r
  | .wAdvice => adv
  | .wPrevAns => prev
  | .wConst u => u
  | .wAppend e₁ e₂ => evalWordExpr e₁ x w r adv prev ++ evalWordExpr e₂ x w r adv prev
  | .wPair e₁ e₂ => pairWord (evalWordExpr e₁ x w r adv prev) (evalWordExpr e₂ x w r adv prev)

/-- Encode a `WordExpr` into `Nat`. -/
def encodeWordExpr : WordExpr → Nat
  | .wInput => 0
  | .wWitness => 1
  | .wCoins => 2
  | .wAdvice => 3
  | .wPrevAns => 4
  | .wConst u => 8 * encodeWord u + 5
  | .wAppend e₁ e₂ => 8 * (mixNat (encodeWordExpr e₁) (encodeWordExpr e₂) + 1) + 6
  | .wPair e₁ e₂ => 8 * (mixNat (encodeWordExpr e₁) (encodeWordExpr e₂) + 1) + 7

/-- Decode a natural number back to a `WordExpr`. -/
def decodeWordExpr (n : Nat) : WordExpr :=
  if n < 5 then
    match n with
    | 0 => .wInput | 1 => .wWitness | 2 => .wCoins | 3 => .wAdvice | _ => .wPrevAns
  else
    let q := n / 8
    match n % 8 with
    | 5 => .wConst (decodeWord q)
    | 6 => if hq : q = 0 then .wInput else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .wAppend (decodeWordExpr (unmixFst (q - 1))) (decodeWordExpr (unmixSnd (q - 1)))
    | 7 => if hq : q = 0 then .wInput else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .wPair (decodeWordExpr (unmixFst (q - 1))) (decodeWordExpr (unmixSnd (q - 1)))
    | _ => .wInput
termination_by n

/-- Round-trip law: `decodeWordExpr (encodeWordExpr e) = e`. -/
@[simp] theorem decodeWordExpr_encodeWordExpr :
    ∀ e : WordExpr, decodeWordExpr (encodeWordExpr e) = e
  | .wInput => by simp [encodeWordExpr, decodeWordExpr]
  | .wWitness => by simp [encodeWordExpr, decodeWordExpr]
  | .wCoins => by simp [encodeWordExpr, decodeWordExpr]
  | .wAdvice => by simp [encodeWordExpr, decodeWordExpr]
  | .wPrevAns => by simp [encodeWordExpr, decodeWordExpr]
  | .wConst u => by
    conv => lhs; unfold encodeWordExpr decodeWordExpr
    simp [show ¬(8 * encodeWord u + 5 < 5) by omega,
      show (8 * encodeWord u + 5) / 8 = encodeWord u by omega,
      show (8 * encodeWord u + 5) % 8 = 5 by omega]
  | .wAppend e₁ e₂ => by
    conv => lhs; unfold encodeWordExpr decodeWordExpr
    let m := mixNat (encodeWordExpr e₁) (encodeWordExpr e₂)
    simp only [show ¬(8 * (m + 1) + 6 < 5) by omega, ↓reduceIte,
      show (8 * (m + 1) + 6) / 8 = m + 1 by omega, show (8 * (m + 1) + 6) % 8 = 6 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeWordExpr_encodeWordExpr e₁, decodeWordExpr_encodeWordExpr e₂]
  | .wPair e₁ e₂ => by
    conv => lhs; unfold encodeWordExpr decodeWordExpr
    let m := mixNat (encodeWordExpr e₁) (encodeWordExpr e₂)
    simp only [show ¬(8 * (m + 1) + 7 < 5) by omega, ↓reduceIte,
      show (8 * (m + 1) + 7) / 8 = m + 1 by omega, show (8 * (m + 1) + 7) % 8 = 7 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel, m, unmixFst_mixNat, unmixSnd_mixNat,
      decodeWordExpr_encodeWordExpr e₁, decodeWordExpr_encodeWordExpr e₂]

/-- Mode selector for deterministic brute-force simulation primitives (`detSim`). -/
inductive DetSimMode where
  -- Exhaustive witness search (`NTIME(t)/a ⊆ DTIME(2^{O(t)})/a`).
  | witness
  -- Exact coin majority counting (`BPTIME(t)/a ⊆ DTIME(2^{O(t)})/a`).
  | bpp
  -- Exhaustive witness + exact coin majority (`MATIME(t)/a ⊆ DTIME(2^{O(t)})/a`).
  | ma
  -- Deterministic elimination of bounded-time `npSatOracle` queries.
  | npOracle
  deriving DecidableEq, Repr

/-- Encode a `DetSimMode` into `Nat`. -/
def encodeDetSimMode : DetSimMode → Nat
  | .witness => 0 | .bpp => 1 | .ma => 2 | .npOracle => 3

/-- Decode a `Nat` to `DetSimMode`. -/
def decodeDetSimMode : Nat → DetSimMode
  | 0 => .witness | 1 => .bpp | 2 => .ma | _ => .npOracle

/-- Round-trip law for `DetSimMode`. -/
@[simp] theorem decodeDetSimMode_encodeDetSimMode (m : DetSimMode) :
    decodeDetSimMode (encodeDetSimMode m) = m := by
  cases m <;> rfl

/-- Concrete countable clocked machine syntax (`BFS09Prog`) with explicit step and query budgets. -/
inductive BFS09Prog where
  -- Output a constant Boolean value (cost `1`).
  | constB (b : Bool)
  -- Negate the Boolean output of a subprogram (cost `1 + cost(p)`).
  | notP (p : BFS09Prog)
  -- Selectively keep/clear witness (`keepW`) and coin (`keepR`) tapes before running `p`.
  | maskTapes (keepW keepR : Bool) (p : BFS09Prog)
  -- Cap witness length and clock strictly to `tSpec |x|` before running `p`.
  | capClock (tSpec : TimeSpec) (p : BFS09Prog)
  -- Finite lookup table for `|x| < N₀`, delegating to `p` for `|x| ≥ N₀`.
  | patchFinite (N₀ : Nat) (tbl : List (Word × Bool)) (p : BFS09Prog)
  -- Adaptive oracle query on `qe`, branching to `yesP` or `noP` with updated `prev`.
  | queryIf (qe : WordExpr) (yesP noP : BFS09Prog)
  -- Check `|w| = (|x| + 2) ^ (k + 2) + 2` and query oracle on `[true, false] ++ x ++ w`.
  | oracleTagCheck (k : Nat)
  -- Universal simulator on `pairNatWord e u` running `decodeProg e` for `tSpec |u|` steps.
  -- When `detTotal = true`, runs deterministically with empty tapes and maps timeout to `false`.
  | univSim (detTotal : Bool) (tSpec : TimeSpec)
  -- Prepend code `e` (`pairNatWord e x`) and run `p`.
  | prependNat (e : Nat) (p : BFS09Prog)
  -- Pack `(x, adv)` into `pairWord x adv` and run `p` with empty advice tape.
  | packAdv (p : BFS09Prog)
  -- Unpack `unpairWord x = some (u, y)` and run `p` on `u` (passing `y` as advice if `passToAdv`).
  | unpackAdv (passToAdv : Bool) (p : BFS09Prog)
  -- Pad `x` via `pairWord x (List.replicate (tSpec |x|) true)` and run `p`.
  | padWith (tSpec : TimeSpec) (p : BFS09Prog)
  -- Deterministic brute-force simulator (`witness`, `bpp`, `ma`, or `npOracle`) with full cost.
  | detSim (mode : DetSimMode) (p : BFS09Prog) (tSpec : TimeSpec)
  -- Concrete deterministic diagonalizer against `DTIME(tSpec) / aSpec`.
  | dtimeAdviceDiag (tSpec aSpec : TimeSpec)
  -- Concrete Zak delayed-diagonalization program separating `NTIME(tSmall)` from `NTIME(tBig)`.
  | zakDiag (tSmall tBig : TimeSpec)
  -- Concrete `NE` round-by-round census verifier simulating `P^{NP[qSpec]}(tSpec)/aSpec`.
  | censusPNP (p : BFS09Prog) (tSpec qSpec aSpec : TimeSpec)
  deriving DecidableEq, Repr

/-- Bijective encoding of `BFS09Prog` into `Nat`. -/
def encodeProg : BFS09Prog → Nat
  | .constB false => 0
  | .constB true => 1
  | .notP p => 18 * (encodeProg p + 1) + 2
  | .maskTapes kw kr p =>
    18 * (mixNat ((if kw then 1 else 0) + 2 * (if kr then 1 else 0)) (encodeProg p) + 1) + 3
  | .capClock t p => 18 * (mixNat (encodeTimeSpec t) (encodeProg p) + 1) + 4
  | .patchFinite N₀ tbl p =>
    18 * (mixNat N₀ (mixNat (encodeTable tbl) (encodeProg p)) + 1) + 5
  | .queryIf qe y n =>
    18 * (mixNat (encodeWordExpr qe) (mixNat (encodeProg y) (encodeProg n)) + 1) + 6
  | .oracleTagCheck k => 18 * k + 7
  | .univSim dt t => 18 * (2 * encodeTimeSpec t + (if dt then 1 else 0)) + 8
  | .prependNat e p => 18 * (mixNat e (encodeProg p) + 1) + 9
  | .packAdv p => 18 * (encodeProg p + 1) + 10
  | .unpackAdv pass p => 18 * (2 * encodeProg p + (if pass then 1 else 0) + 1) + 11
  | .padWith t p => 18 * (mixNat (encodeTimeSpec t) (encodeProg p) + 1) + 12
  | .detSim m p t =>
    18 * (mixNat (encodeDetSimMode m) (mixNat (encodeProg p) (encodeTimeSpec t)) + 1) + 13
  | .dtimeAdviceDiag t a => 18 * mixNat (encodeTimeSpec t) (encodeTimeSpec a) + 14
  | .zakDiag ts tb => 18 * mixNat (encodeTimeSpec ts) (encodeTimeSpec tb) + 15
  | .censusPNP p t q a =>
    18 * (mixNat (encodeProg p)
      (mixNat (encodeTimeSpec t) (mixNat (encodeTimeSpec q) (encodeTimeSpec a))) + 1) + 16

/-- Total decoding from `Nat` to `BFS09Prog`. -/
def decodeProg (n : Nat) : BFS09Prog :=
  if n = 0 then .constB false
  else if n = 1 then .constB true
  else
    let q := n / 18
    match n % 18 with
    | 2 => if hq : q = 0 then .constB false else
        have : q - 1 < n := by omega
        .notP (decodeProg (q - 1))
    | 3 => if hq : q = 0 then .constB false else
        let flags := unmixFst (q - 1)
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .maskTapes (flags % 2 == 1) ((flags / 2) % 2 == 1) (decodeProg (unmixSnd (q - 1)))
    | 4 => if hq : q = 0 then .constB false else
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .capClock (decodeTimeSpec (unmixFst (q - 1))) (decodeProg (unmixSnd (q - 1)))
    | 5 => if hq : q = 0 then .constB false else
        let N₀ := unmixFst (q - 1)
        let sub := unmixSnd (q - 1)
        have hsub : sub ≤ q - 1 := unmixSnd_le (q - 1)
        have : unmixSnd sub < n := by have := unmixSnd_le sub; omega
        .patchFinite N₀ (decodeTable (unmixFst sub)) (decodeProg (unmixSnd sub))
    | 6 => if hq : q = 0 then .constB false else
        let qe := decodeWordExpr (unmixFst (q - 1))
        let sub := unmixSnd (q - 1)
        have hsub : sub ≤ q - 1 := unmixSnd_le (q - 1)
        have : unmixFst sub < n := by have := unmixFst_le sub; omega
        have : unmixSnd sub < n := by have := unmixSnd_le sub; omega
        .queryIf qe (decodeProg (unmixFst sub)) (decodeProg (unmixSnd sub))
    | 7 => .oracleTagCheck q
    | 8 => .univSim (q % 2 == 1) (decodeTimeSpec (q / 2))
    | 9 => if hq : q = 0 then .constB false else
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .prependNat (unmixFst (q - 1)) (decodeProg (unmixSnd (q - 1)))
    | 10 => if hq : q = 0 then .constB false else
        have : q - 1 < n := by omega
        .packAdv (decodeProg (q - 1))
    | 11 => if hq : q = 0 then .constB false else
        have : (q - 1) / 2 < n := by omega
        .unpackAdv ((q - 1) % 2 == 1) (decodeProg ((q - 1) / 2))
    | 12 => if hq : q = 0 then .constB false else
        have : unmixSnd (q - 1) < n := by have := unmixSnd_le (q - 1); omega
        .padWith (decodeTimeSpec (unmixFst (q - 1))) (decodeProg (unmixSnd (q - 1)))
    | 13 => if hq : q = 0 then .constB false else
        let md := decodeDetSimMode (unmixFst (q - 1))
        let sub := unmixSnd (q - 1)
        have hsub : sub ≤ q - 1 := unmixSnd_le (q - 1)
        have : unmixFst sub < n := by have := unmixFst_le sub; omega
        .detSim md (decodeProg (unmixFst sub)) (decodeTimeSpec (unmixSnd sub))
    | 14 => .dtimeAdviceDiag (decodeTimeSpec (unmixFst q)) (decodeTimeSpec (unmixSnd q))
    | 15 => .zakDiag (decodeTimeSpec (unmixFst q)) (decodeTimeSpec (unmixSnd q))
    | 16 => if hq : q = 0 then .constB false else
        have : unmixFst (q - 1) < n := by have := unmixFst_le (q - 1); omega
        let rest := unmixSnd (q - 1)
        let t := decodeTimeSpec (unmixFst rest)
        let qa := unmixSnd rest
        .censusPNP (decodeProg (unmixFst (q - 1))) t
          (decodeTimeSpec (unmixFst qa)) (decodeTimeSpec (unmixSnd qa))
    | _ => .constB false
termination_by n

/-- Bijective Gödel round-trip theorem: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg : ∀ p : BFS09Prog, decodeProg (encodeProg p) = p
  | .constB false => by simp [encodeProg, decodeProg]
  | .constB true => by simp [encodeProg, decodeProg]
  | .notP p => by
    conv => lhs; unfold encodeProg decodeProg
    simp [show 18 * (encodeProg p + 1) + 2 ≠ 1 by omega,
      show (18 * (encodeProg p + 1) + 2) / 18 = encodeProg p + 1 by omega,
      show (18 * (encodeProg p + 1) + 2) % 18 = 2 by omega, decodeProg_encodeProg p]
  | .maskTapes kw kr p => by
    cases kw <;> cases kr <;> (
      conv => lhs; unfold encodeProg decodeProg
      simp [show ∀ k : Nat, 18 * (k + 1) + 3 ≠ 1 by intro k; omega,
        show ∀ k : Nat, (18 * (k + 1) + 3) / 18 = k + 1 by intro k; omega,
        show ∀ k : Nat, (18 * (k + 1) + 3) % 18 = 3 by intro k; omega,
        unmixFst_mixNat, unmixSnd_mixNat, decodeProg_encodeProg p])
  | .capClock t p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeTimeSpec t) (encodeProg p)
    simp only [show 18 * (m + 1) + 4 ≠ 0 by omega, show 18 * (m + 1) + 4 ≠ 1 by omega,
      show (18 * (m + 1) + 4) / 18 = m + 1 by omega, show (18 * (m + 1) + 4) % 18 = 4 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeTimeSpec_encodeTimeSpec, decodeProg_encodeProg p]
  | .patchFinite N₀ tbl p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat N₀ (mixNat (encodeTable tbl) (encodeProg p))
    simp only [show 18 * (m + 1) + 5 ≠ 0 by omega, show 18 * (m + 1) + 5 ≠ 1 by omega,
      show (18 * (m + 1) + 5) / 18 = m + 1 by omega, show (18 * (m + 1) + 5) % 18 = 5 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeTable_encodeTable, decodeProg_encodeProg p]
  | .queryIf qe y n => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeWordExpr qe) (mixNat (encodeProg y) (encodeProg n))
    simp only [show 18 * (m + 1) + 6 ≠ 0 by omega, show 18 * (m + 1) + 6 ≠ 1 by omega,
      show (18 * (m + 1) + 6) / 18 = m + 1 by omega, show (18 * (m + 1) + 6) % 18 = 6 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeWordExpr_encodeWordExpr,
      decodeProg_encodeProg y, decodeProg_encodeProg n]
  | .oracleTagCheck k => by
    conv => lhs; unfold encodeProg decodeProg
    simp [show 18 * k + 7 ≠ 1 by omega,
      show (18 * k + 7) / 18 = k by omega, show (18 * k + 7) % 18 = 7 by omega]
  | .univSim dt t => by
    conv => lhs; unfold encodeProg decodeProg
    cases dt <;> simp [show ∀ k : Nat, 18 * k + 8 ≠ 1 by intro k; omega,
      show ∀ k : Nat, (18 * k + 8) / 18 = k by intro k; omega,
      show ∀ k : Nat, (18 * k + 8) % 18 = 8 by intro k; omega,
      show (2 * encodeTimeSpec t + 1) % 2 = 1 by omega,
      show (2 * encodeTimeSpec t + 1) / 2 = encodeTimeSpec t by omega,
      show (2 * encodeTimeSpec t) % 2 = 0 by omega,
      show (2 * encodeTimeSpec t) / 2 = encodeTimeSpec t by omega]
  | .prependNat e p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat e (encodeProg p)
    simp only [show 18 * (m + 1) + 9 ≠ 0 by omega, show 18 * (m + 1) + 9 ≠ 1 by omega,
      show (18 * (m + 1) + 9) / 18 = m + 1 by omega, show (18 * (m + 1) + 9) % 18 = 9 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeProg_encodeProg p]
  | .packAdv p => by
    conv => lhs; unfold encodeProg decodeProg
    simp [show 18 * (encodeProg p + 1) + 10 ≠ 1 by omega,
      show (18 * (encodeProg p + 1) + 10) / 18 = encodeProg p + 1 by omega,
      show (18 * (encodeProg p + 1) + 10) % 18 = 10 by omega, decodeProg_encodeProg p]
  | .unpackAdv pass p => by
    cases pass <;> (
      conv => lhs; unfold encodeProg decodeProg
      simp [show ∀ k : Nat, 18 * (k + 1) + 11 ≠ 1 by intro k; omega,
        show ∀ k : Nat, (18 * (k + 1) + 11) / 18 = k + 1 by intro k; omega,
        show ∀ k : Nat, (18 * (k + 1) + 11) % 18 = 11 by intro k; omega,
        show (2 * encodeProg p + 1) % 2 = 1 by omega,
        show (2 * encodeProg p + 1) / 2 = encodeProg p by omega,
        show (2 * encodeProg p) % 2 = 0 by omega,
        show (2 * encodeProg p) / 2 = encodeProg p by omega,
        decodeProg_encodeProg p])
  | .padWith t p => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeTimeSpec t) (encodeProg p)
    simp only [show 18 * (m + 1) + 12 ≠ 0 by omega, show 18 * (m + 1) + 12 ≠ 1 by omega,
      show (18 * (m + 1) + 12) / 18 = m + 1 by omega, show (18 * (m + 1) + 12) % 18 = 12 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeTimeSpec_encodeTimeSpec, decodeProg_encodeProg p]
  | .detSim md p t => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeDetSimMode md) (mixNat (encodeProg p) (encodeTimeSpec t))
    simp only [show 18 * (m + 1) + 13 ≠ 0 by omega, show 18 * (m + 1) + 13 ≠ 1 by omega,
      show (18 * (m + 1) + 13) / 18 = m + 1 by omega, show (18 * (m + 1) + 13) % 18 = 13 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeDetSimMode_encodeDetSimMode,
      decodeTimeSpec_encodeTimeSpec, decodeProg_encodeProg p]
  | .dtimeAdviceDiag t a => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeTimeSpec t) (encodeTimeSpec a)
    simp [show 18 * m + 14 ≠ 1 by omega,
      show (18 * m + 14) / 18 = m by omega, show (18 * m + 14) % 18 = 14 by omega,
      m, unmixFst_mixNat, unmixSnd_mixNat]
  | .zakDiag ts tb => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeTimeSpec ts) (encodeTimeSpec tb)
    simp [show 18 * m + 15 ≠ 1 by omega,
      show (18 * m + 15) / 18 = m by omega, show (18 * m + 15) % 18 = 15 by omega,
      m, unmixFst_mixNat, unmixSnd_mixNat]
  | .censusPNP p t q a => by
    conv => lhs; unfold encodeProg decodeProg
    let m := mixNat (encodeProg p)
      (mixNat (encodeTimeSpec t) (mixNat (encodeTimeSpec q) (encodeTimeSpec a)))
    simp only [show 18 * (m + 1) + 16 ≠ 0 by omega, show 18 * (m + 1) + 16 ≠ 1 by omega,
      show (18 * (m + 1) + 16) / 18 = m + 1 by omega, show (18 * (m + 1) + 16) % 18 = 16 by omega,
      show m + 1 ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, m,
      unmixFst_mixNat, unmixSnd_mixNat, decodeTimeSpec_encodeTimeSpec, decodeProg_encodeProg p]

/-- Diagonalization schedule repeating every program code `e` at arbitrarily large lengths. -/
def diagCode (n : Nat) : Nat := unmixFst n

/-- For every program code `e` and threshold `N₀`, there exists `n ≥ N₀` with `diagCode n = e`. -/
theorem exists_diagCode_eq_ge (e N₀ : Nat) : ∃ n : Nat, N₀ ≤ n ∧ diagCode n = e := by
  refine ⟨mixNat e N₀, ?_, unmixFst_mixNat e N₀⟩
  have h := unmixSnd_le (mixNat e N₀); rw [unmixSnd_mixNat] at h; exact h

/-- Zak block start length `zakStart e`. -/
def zakStart : Nat → Nat
  | 0 => 4
  | e + 1 => 2 ^ (zakStart e + 4) + zakStart e + 8

/-- Zak block end length `zakEnd e := 2 ^ (zakStart e + 4) + zakStart e + 2`. -/
def zakEnd (e : Nat) : Nat := 2 ^ (zakStart e + 4) + zakStart e + 2

/-- Every Zak block is non-empty: `zakStart e < zakEnd e`. -/
theorem zakStart_lt_zakEnd (e : Nat) : zakStart e < zakEnd e := by
  unfold zakEnd; have : 0 < 2 ^ (zakStart e + 4) := Nat.pow_pos (by omega); omega

/-- Consecutive Zak blocks are strictly disjoint: `zakEnd e + 2 < zakStart (e + 1)`. -/
theorem zakEnd_lt_zakStart_succ (e : Nat) : zakEnd e + 2 < zakStart (e + 1) := by
  simp [zakEnd, zakStart]

/-- `zakStart` is strictly increasing. -/
theorem zakStart_strictMono : ∀ {a b : Nat}, a < b → zakStart a < zakStart b := by
  intro a b h
  induction h with
  | refl =>
    change zakStart a < zakStart (a + 1)
    have := zakStart_lt_zakEnd a; have := zakEnd_lt_zakStart_succ a; omega
  | step _ ih =>
    rename_i m _
    change zakStart a < zakStart (m + 1)
    have := zakStart_lt_zakEnd m; have := zakEnd_lt_zakStart_succ m; omega

/-- `e < zakStart e` and `4 ≤ zakStart e` for all `e`. -/
theorem zakStart_bounds : ∀ e : Nat, e < zakStart e ∧ 4 ≤ zakStart e
  | 0 => by simp [zakStart]
  | e + 1 => by
    have ⟨ih1, ih2⟩ := zakStart_bounds e
    have := zakStart_lt_zakEnd e; have := zakEnd_lt_zakStart_succ e; omega

/-- Find the unique Zak block `e ≤ m` containing length `m`, if any. -/
def findZakBlock (m : Nat) : Option Nat :=
  (List.range (m + 1)).find? fun e => decide (zakStart e ≤ m ∧ m ≤ zakEnd e)

/-- `findZakBlock m` returns `some e` whenever `zakStart e ≤ m ≤ zakEnd e`. -/
theorem findZakBlock_eq_some {e m : Nat} (h1 : zakStart e ≤ m) (h2 : m ≤ zakEnd e) :
    findZakBlock m = some e := by
  unfold findZakBlock
  have hmem : e ∈ List.range (m + 1) :=
    List.mem_range.mpr (by have := (zakStart_bounds e).1; omega)
  cases hf : List.find? (fun i => decide (zakStart i ≤ m ∧ m ≤ zakEnd i)) (List.range (m + 1)) with
  | none => have := List.find?_eq_none.mp hf e hmem; simp [h1, h2] at this
  | some e' =>
    have hp := List.find?_some hf; simp only [decide_eq_true_eq] at hp
    have heq : e' = e := by
      exact Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hs : zakStart (e' + 1) ≤ zakStart e := by
            rcases Nat.eq_or_lt_of_le (show e' + 1 ≤ e by omega) with rfl | h2'
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (zakStart_strictMono h2')
          have := zakEnd_lt_zakStart_succ e'; omega
        · have hs : zakStart (e + 1) ≤ zakStart e' := by
            rcases Nat.eq_or_lt_of_le (show e + 1 ≤ e' by omega) with rfl | h2'
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (zakStart_strictMono h2')
          have := zakEnd_lt_zakStart_succ e; omega
    rw [heq]

/-- Parse a list of `k` fixed-width `b`-bit natural numbers from a binary word. -/
def unpackNatList (b : Nat) : Nat → Word → Option (List Nat)
  | 0, _ => some []
  | k + 1, w =>
    if b ≤ w.length then
      (unpackNatList b k (w.drop b)).map (idxOfWord (w.take b) :: ·)
    else none

/-- Pack a list of natural numbers each `< 2 ^ b` into a binary word of length `b * xs.length`. -/
def packNatList (b : Nat) : List Nat → Word
  | [] => []
  | v :: vs => wordOfIdx b v ++ packNatList b vs

/-- Exact length of `packNatList b xs`. -/
@[simp] theorem packNatList_length (b : Nat) : ∀ xs : List Nat,
    (packNatList b xs).length = b * xs.length
  | [] => by simp [packNatList]
  | v :: vs => by
    simp only [packNatList, List.length_append, wordOfIdx_length, packNatList_length b vs,
      List.length_cons, Nat.mul_succ]; omega

/-- Round-trip law for `packNatList` and `unpackNatList`. -/
theorem unpackNatList_packNatList (b : Nat) :
    ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ b) →
      unpackNatList b xs.length (packNatList b xs) = some xs
  | [], _ => rfl
  | v :: vs, hv => by
    have ih := unpackNatList_packNatList b vs (fun u hu => hv u (by simp [hu]))
    simp only [List.length_cons, packNatList, unpackNatList]
    have hle : b ≤ (wordOfIdx b v ++ packNatList b vs).length := by simp [wordOfIdx_length]
    simp only [hle, ↓reduceIte]
    have htake : (wordOfIdx b v ++ packNatList b vs).take b = wordOfIdx b v := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (wordOfIdx b v ++ packNatList b vs).drop b = packNatList b vs := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
    rw [htake, hdrop, idxOfWord_wordOfIdx b v (hv v (by simp)), ih]; rfl

/-- Encode a list of `Word`s into a single binary word via self-delimiting `pairWord`. -/
def packWordList : List Word → Word
  | [] => []
  | u :: us => pairWord u (packWordList us)

/-- Decode `k` words packed via `packWordList`. -/
def unpackWordList : Nat → Word → Option (List Word)
  | 0, _ => some []
  | k + 1, z =>
    match unpairWord z with
    | none => none
    | some (u, rest) => (unpackWordList k rest).map (u :: ·)

/-- Round-trip law for `packWordList` and `unpackWordList`. -/
@[simp] theorem unpackWordList_packWordList :
    ∀ us : List Word, unpackWordList us.length (packWordList us) = some us
  | [] => rfl
  | u :: us => by simp [packWordList, unpackWordList, unpackWordList_packWordList us]

/-- Length bound on `packWordList us`: at most `us.length * (2 * B + 1)`. -/
theorem packWordList_length_le (B : Nat) :
    ∀ us : List Word, (∀ u ∈ us, u.length ≤ B) →
      (packWordList us).length ≤ us.length * (2 * B + 1)
  | [], _ => by simp [packWordList]
  | u :: us, hu => by
    have ih := packWordList_length_le B us (fun v hv => hu v (by simp [hv]))
    have hu0 : u.length ≤ B := hu u (by simp)
    have hmul : 2 * B + 1 + us.length * (2 * B + 1) = (us.length + 1) * (2 * B + 1) := by
      rw [Nat.add_comm, ← Nat.succ_mul]
    have hlen : (packWordList (u :: us)).length = 2 * u.length + 1 + (packWordList us).length :=
      pairWord_length u _
    rw [List.length_cons]; omega

/-- Helper evaluating the round-by-round census verifier for `P^{NP[Q]}(L)/a` using a bounded
sub-evaluator `evalFn` (called only with fuel `≤ L`). -/
def evalCensusPNP (evalFn : (Nat → Word → Bool) → BFS09Prog → Word → Word → Word → Word → Word →
    Nat → Nat → Nat → Option Bool × List Word)
    (p₁ : BFS09Prog) (x w adv : Word) (L Q a : Nat) : Option Bool :=
  let n := x.length
  match unpairWord adv with
  | none => some false
  | some (origAdv, censusBits) =>
    if origAdv.length ≤ a then
      match unpackNatList (n + 1) Q censusBits with
      | none => some false
      | some census =>
        match unpackWordList (2 ^ n) w with
        | none => some false
        | some perInput =>
          let inputs := indexedWords n
          let checkPair : Word × Word → Option (Bool × List Bool × List Word) :=
            fun (y, enc) =>
              match unpairWord enc with
              | none => none
              | some (ansVec, witsEnc) =>
                if ansVec.length == Q then
                  match unpackWordList Q witsEnc with
                  | none => none
                  | some wits =>
                    let run := evalFn (fun j _ => ansVec.getD j false) p₁
                      y [] [] origAdv [] 0 L Q
                    let okWits := (List.range Q).all fun j =>
                      if ansVec.getD j false then
                        match run.2[j]? with
                        | none => false
                        | some q =>
                          match unpairNatWord q with
                          | none => false
                          | some (e, rest) =>
                            match unpairNatWord rest with
                            | none => false
                            | some (clk, u) =>
                              let wj := wits.getD j []
                              if clk ≤ L ∧ wj.length ≤ clk then
                                (evalFn (fun _ _ => false) (decodeProg e)
                                  u wj [] [] [] 0 clk 0).1 == some true
                              else false
                      else true
                    if okWits then
                      match run.1 with
                      | none => none
                      | some outB => some (outB, ansVec, run.2)
                    else none
                else none
          let pairs := inputs.zip perInput
          let evaluated := pairs.map checkPair
          if evaluated.all Option.isSome then
            let roundsOk := (List.range Q).all fun j =>
              let cnt := (evaluated.filter fun o =>
                match o with
                | none => false
                | some (_, av, qs) => j < qs.length && av.getD j false).length
              cnt == census.getD j 0
            if roundsOk then
              match evaluated[idxOfWord x]? with
              | some (some (outB, _, _)) => some outB
              | _ => some false
            else some false
          else some false
    else some false

/-- Unified step-counted and query-counted evaluator for `BFS09Prog` over an indexed oracle /
answer source `getAns : Nat → Word → Bool`. -/
def evalCore (getAns : Nat → Word → Bool) (p : BFS09Prog) (x w r adv prev : Word)
    (qIdx fuel qBudget : Nat) : Option Bool × List Word :=
  if hfuel : fuel = 0 then (none, [])
  else
    match p with
    | .constB b => (some b, [])
    | .notP p₁ =>
      let res := evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget
      (res.1.map (!·), res.2)
    | .maskTapes kw kr p₁ =>
      evalCore getAns p₁ x (if kw then w else []) (if kr then r else []) adv prev
        qIdx (fuel - 1) qBudget
    | .capClock tSpec p₁ =>
      let L := evalTimeSpec tSpec x.length
      if hclk : L + 1 ≤ fuel then
        if w.length ≤ L then
          evalCore getAns p₁ x w r adv prev qIdx L qBudget
        else (some false, [])
      else (none, [])
    | .patchFinite N₀ tbl p₁ =>
      if x.length < N₀ then
        if tbl.length + 1 ≤ fuel then (some (lookupTable tbl x), []) else (none, [])
      else
        evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget
    | .queryIf qe yesP noP =>
      let q := evalWordExpr qe x w r adv prev
      if hq : q.length + 1 ≤ fuel ∧ 1 ≤ qBudget then
        let b := getAns qIdx q
        let sub := evalCore getAns (if b then yesP else noP) x w r adv (prev ++ [b])
          (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1)
        (sub.1, q :: sub.2)
      else (none, [])
    | .oracleTagCheck k =>
      let target := (x.length + 2) ^ (k + 2) + 2
      if w.length == target then
        let q := [true, false] ++ x ++ w
        if hq : q.length + 1 ≤ fuel ∧ 1 ≤ qBudget then
          (some (getAns qIdx q), [q])
        else (none, [])
      else (some false, [])
    | .univSim dt tSpec =>
      match unpairNatWord x with
      | none => (some false, [])
      | some (e, u) =>
        let clk := evalTimeSpec tSpec u.length
        if hclk : clk + x.length + 1 ≤ fuel then
          if dt then
            let res := evalCore (fun _ _ => false) (decodeProg e) u [] [] [] [] 0 clk 0
            (some (res.1 == some true), [])
          else if w.length ≤ clk then
            evalCore getAns (decodeProg e) u w r adv prev qIdx clk qBudget
          else (some false, [])
        else (none, [])
    | .prependNat e p₁ =>
      let x' := pairNatWord e x
      if hlen : x'.length + 1 ≤ fuel then
        evalCore getAns p₁ x' w r adv prev qIdx (fuel - (x'.length + 1)) qBudget
      else (none, [])
    | .packAdv p₁ =>
      match unpairWord adv with
      | none => (some false, [])
      | some (origAdv, extraAdv) =>
        let z := pairWord x origAdv
        if hlen : z.length + 1 ≤ fuel then
          evalCore getAns p₁ z w r extraAdv prev qIdx (fuel - (z.length + 1)) qBudget
        else (none, [])
    | .unpackAdv pass p₁ =>
      match unpairWord x with
      | none => (some false, [])
      | some (u, y) =>
        if hlen : x.length + 1 ≤ fuel then
          evalCore getAns p₁ u w r (if pass then y else adv) prev qIdx (fuel - (x.length + 1))
            qBudget
        else (none, [])
    | .padWith tSpec p₁ =>
      let x' := pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)
      if hlen : x'.length + 1 ≤ fuel then
        evalCore getAns p₁ x' w r adv prev qIdx (fuel - (x'.length + 1)) qBudget
      else (none, [])
    | .detSim md p₁ tSpec =>
      let L := evalTimeSpec tSpec x.length
      match md with
      | .witness =>
        if hcost : 2 ^ (L + 1) * (L + 1) + 1 ≤ fuel then
          have : L < fuel := by
            have := Nat.le_mul_of_pos_left (L + 1) (Nat.pow_pos (a := 2) (n := L + 1) (by omega))
            omega
          let ans := (wordsUpTo L).any fun w' =>
            (evalCore (fun _ _ => false) p₁ x w' [] adv [] 0 L 0).1 == some true
          (some ans, [])
        else (none, [])
      | .bpp =>
        if hcost : 2 ^ (L + 1) * (L + 1) + 1 ≤ fuel then
          have : L < fuel := by
            have := Nat.le_mul_of_pos_left (L + 1) (Nat.pow_pos (a := 2) (n := L + 1) (by omega))
            omega
          let cnt := ((wordsOfLen L).filter fun r' =>
            (evalCore (fun _ _ => false) p₁ x [] r' adv [] 0 L 0).1 == some true).length
          (some (decide (2 * 2 ^ L ≤ 3 * cnt)), [])
        else (none, [])
      | .ma =>
        if hcost : 2 ^ (2 * L + 2) * (L + 1) + 1 ≤ fuel then
          have : L < fuel := by
            have := Nat.le_mul_of_pos_left (L + 1)
              (Nat.pow_pos (a := 2) (n := 2 * L + 2) (by omega))
            omega
          let ans := (wordsUpTo L).any fun w' =>
            let cnt := ((wordsOfLen L).filter fun r' =>
              (evalCore (fun _ _ => false) p₁ x w' r' adv [] 0 L 0).1 == some true).length
            decide (2 * 2 ^ L ≤ 3 * cnt)
          (some ans, [])
        else (none, [])
      | .npOracle =>
        if hcost : 2 ^ (2 * L + 2) * (L + 1) + 1 ≤ fuel then
          have : L < fuel := by
            have := Nat.le_mul_of_pos_left (L + 1)
              (Nat.pow_pos (a := 2) (n := 2 * L + 2) (by omega))
            omega
          let satAns : Nat → Word → Bool := fun _ q =>
            match unpairNatWord q with
            | none => false
            | some (e, rest) =>
              match unpairNatWord rest with
              | none => false
              | some (clk, u) =>
                if hle : clk ≤ L then
                  (wordsUpTo clk).any fun w' =>
                    (evalCore (fun _ _ => false) (decodeProg e) u w' [] [] [] 0 clk 0).1 ==
                      some true
                else false
          ((evalCore satAns p₁ x [] [] adv [] 0 L L).1, [])
        else (none, [])
    | .dtimeAdviceDiag tSpec aSpec =>
      let n := x.length
      let e := diagCode n
      let L := evalTimeSpec tSpec n
      let a := evalTimeSpec aSpec n
      if hcost : 2 ^ (a + 1) * (a + 1) * (L + 1) + n + 1 ≤ fuel then
        have : L < fuel := by
          have hmul : 1 ≤ 2 ^ (a + 1) * (a + 1) :=
            Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
          have := Nat.le_mul_of_pos_left (L + 1) hmul; omega
        if a + 1 ≤ 2 ^ n then
          let idx := idxOfWord x
          if idx ≤ a then
            let tbl : Word → Nat → Bool := fun adv' i =>
              (evalCore (fun _ _ => false) (decodeProg e) (wordOfIdx n i) [] [] adv' []
                0 L 0).1 == some true
            (some (avoidingVec tbl a idx), [])
          else (some false, [])
        else (some false, [])
      else (none, [])
    | .zakDiag tSmall _tBig =>
      let m := x.length
      if x.all id then
        match findZakBlock m with
        | none => (some false, [])
        | some e =>
          let a := zakStart e
          let b := zakEnd e
          if m < b then
            let clk := evalTimeSpec tSmall (m + 1)
            if hclk : clk + m + 2 ≤ fuel then
              have : evalTimeSpec tSmall (x.length + 1) < fuel := by dsimp only [clk, m] at hclk; omega
              if w.length ≤ clk then
                evalCore (fun _ _ => false) (decodeProg e)
                  (List.replicate (m + 1) true) w [] [] [] 0 clk 0
              else (some false, [])
            else (none, [])
          else
            let clk := evalTimeSpec tSmall a
            if hcost : 2 ^ (clk + 1) * (clk + 1) + m + 2 ≤ fuel then
              have : clk < fuel := by
                have := Nat.le_mul_of_pos_left (clk + 1)
                  (Nat.pow_pos (a := 2) (n := clk + 1) (by omega))
                omega
              let acc := (wordsUpTo clk).any fun w' =>
                (evalCore (fun _ _ => false) (decodeProg e)
                  (List.replicate a true) w' [] [] [] 0 clk 0).1 == some true
              (some (!acc), [])
            else (none, [])
      else (some false, [])
    | .censusPNP p₁ tSpec qSpec aSpec =>
      let n := x.length
      let L := evalTimeSpec tSpec n
      let Q := evalTimeSpec qSpec n
      let a := evalTimeSpec aSpec n
      if hcost : 2 ^ n * (L + Q + 2) + 1 ≤ fuel then
        have hL : L < fuel := by
          have := Nat.le_mul_of_pos_left (L + Q + 2) (Nat.pow_pos (a := 2) (n := n) (by omega))
          omega
        (evalCensusPNP (fun g p u w' r' adv' prev' qi fl qb =>
          if hfl : fl ≤ L then evalCore g p u w' r' adv' prev' qi fl qb else (none, []))
          p₁ x w adv L Q a, [])
      else (none, [])
termination_by fuel

/-- Live oracle evaluation returning `(Option Bool × List Word)` (result and query trace). -/
def evalTrace (O : Word → Bool) (p : BFS09Prog) (x w r adv : Word) (fuel qBudget : Nat) :
    Option Bool × List Word :=
  evalCore (fun _ q => O q) p x w r adv [] 0 fuel qBudget

/-- Pre-recorded answer-tape evaluation returning `(Option Bool × List Word)`. -/
def evalWithAnswers (ans : List Bool) (p : BFS09Prog) (x w r adv : Word) (fuel qBudget : Nat) :
    Option Bool × List Word :=
  evalCore (fun j _ => ans.getD j false) p x w r adv [] 0 fuel qBudget

/-- Result-only clocked evaluator against oracle `O`. -/
def evalProg (O : Word → Bool) (p : BFS09Prog) (x w r adv : Word) (fuel qBudget : Nat) :
    Option Bool :=
  (evalTrace O p x w r adv fuel qBudget).1

/-- Empty oracle (all queries return `false`). -/
def emptyOracle : Word → Bool := fun _ => false

/-- Canonical bounded-time `NP` oracle (`npSatOracle`): accepts `pairNatWord e (pairNatWord clk u)`
iff `decodeProg e` has a witness `w` of length `≤ clk` accepted within `clk` steps. -/
def npSatOracle (q : Word) : Bool :=
  match unpairNatWord q with
  | none => false
  | some (e, rest) =>
    match unpairNatWord rest with
    | none => false
    | some (clk, u) =>
      (wordsUpTo clk).any fun w =>
        evalProg emptyOracle (decodeProg e) u w [] [] clk 0 == some true

/-- Query-length and query-count bounds on `evalCore`: every recorded query has length `< fuel`,
and the total number of queries is bounded by both `fuel` and `qBudget`. -/
theorem evalCore_queries_bound (getAns : Nat → Word → Bool) (p : BFS09Prog)
    (x w r adv prev : Word) (qIdx fuel qBudget : Nat) :
    let res := evalCore getAns p x w r adv prev qIdx fuel qBudget
    res.2.length ≤ fuel ∧ res.2.length ≤ qBudget ∧ ∀ q ∈ res.2, q.length < fuel := by
  unfold evalCore
  split
  · simp
  · cases p with
    | constB _ => simp
    | notP p₁ =>
      have ih := evalCore_queries_bound getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget
      dsimp only at ih ⊢
      exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
    | maskTapes kw kr p₁ =>
      have ih := evalCore_queries_bound getAns p₁ x (if kw then w else []) (if kr then r else [])
        adv prev qIdx (fuel - 1) qBudget
      dsimp only at ih ⊢
      exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
    | capClock tSpec p₁ =>
      dsimp only; split
      · split
        · rename_i hclk _
          have ih := evalCore_queries_bound getAns p₁ x w r adv prev qIdx
            (evalTimeSpec tSpec x.length) qBudget
          dsimp only at ih ⊢
          exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
        · simp
      · simp
    | patchFinite N₀ tbl p₁ =>
      dsimp only; split
      · split <;> simp
      · have ih := evalCore_queries_bound getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget
        dsimp only at ih ⊢
        exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
    | queryIf qe yesP noP =>
      dsimp only; split
      · rename_i hq
        have ih := evalCore_queries_bound getAns
          (if getAns qIdx (evalWordExpr qe x w r adv prev) then yesP else noP) x w r adv
          (prev ++ [getAns qIdx (evalWordExpr qe x w r adv prev)]) (qIdx + 1)
          (fuel - ((evalWordExpr qe x w r adv prev).length + 1)) (qBudget - 1)
        dsimp only at ih ⊢
        have hq1 := hq.1; have hq2 := hq.2
        have hlen1 := ih.1; have hlen2 := ih.2.1
        refine ⟨by rw [List.length_cons]; omega, by rw [List.length_cons]; omega, fun q hmem => ?_⟩
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · omega
        · have := ih.2.2 q hmem'; omega
      · simp
    | oracleTagCheck k =>
      dsimp only; split
      · split
        · rename_i hq
          have h1 := hq.1; have h2 := hq.2
          simp only [List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨by omega, by omega, fun q hmem => by rw [hmem]; omega⟩
        · simp
      · simp
    | univSim dt tSpec =>
      dsimp only; cases unpairNatWord x with
      | none => simp
      | some eu =>
        dsimp only; split
        · cases dt
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i hclk _
              have ih := evalCore_queries_bound getAns (decodeProg eu.1) eu.2 w r adv prev qIdx
                (evalTimeSpec tSpec eu.2.length) qBudget
              dsimp only at ih ⊢
              exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
            · simp
          · simp
        · simp
    | prependNat e p₁ =>
      dsimp only; split
      · rename_i hlen
        have ih := evalCore_queries_bound getAns p₁ (pairNatWord e x) w r adv prev qIdx
          (fuel - ((pairNatWord e x).length + 1)) qBudget
        dsimp only at ih ⊢
        exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
      · simp
    | packAdv p₁ =>
      dsimp only; cases unpairWord adv with
      | none => simp
      | some oa =>
        dsimp only; split
        · rename_i hlen
          have ih := evalCore_queries_bound getAns p₁ (pairWord x oa.1) w r oa.2 prev qIdx
            (fuel - ((pairWord x oa.1).length + 1)) qBudget
          dsimp only at ih ⊢
          exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
        · simp
    | unpackAdv pass p₁ =>
      dsimp only; cases unpairWord x with
      | none => simp
      | some uy =>
        dsimp only; split
        · rename_i hlen
          have ih := evalCore_queries_bound getAns p₁ uy.1 w r (if pass then uy.2 else adv) prev
            qIdx (fuel - (x.length + 1)) qBudget
          dsimp only at ih ⊢
          exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
        · simp
    | padWith tSpec p₁ =>
      dsimp only; split
      · rename_i hlen
        let x' := pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)
        have ih := evalCore_queries_bound getAns p₁ x' w r adv prev qIdx
          (fuel - (x'.length + 1)) qBudget
        dsimp only [x'] at hlen ih ⊢
        exact ⟨by omega, ih.2.1, fun q hq => by have := ih.2.2 q hq; omega⟩
      · simp
    | detSim md _ _ => cases md <;> dsimp only <;> split <;> simp
    | dtimeAdviceDiag _ _ => dsimp only; split <;> (try split) <;> (try split) <;> simp
    | zakDiag tSmall _ =>
      dsimp only; split
      · cases findZakBlock x.length with
        | none => simp
        | some e =>
          dsimp only; split
          · split
            · split
              · rename_i hclk _
                have ih := evalCore_queries_bound (fun _ _ => false) (decodeProg e)
                  (List.replicate (x.length + 1) true) w [] [] [] 0
                  (evalTimeSpec tSmall (x.length + 1)) 0
                dsimp only at ih ⊢
                exact ⟨by omega, by omega, fun q hq => by have := ih.2.2 q hq; omega⟩
              · simp
            · simp
          · split <;> simp
      · simp
    | censusPNP _ _ _ _ => dsimp only; split <;> simp
termination_by fuel

/-- **Fuel & Query-Budget Monotonicity (`evalCore_mono`):** Increasing `fuel` and `qBudget`
preserves every halting outcome `(some b, qs)` of `evalCore`. -/
theorem evalCore_mono (getAns : Nat → Word → Bool) (p : BFS09Prog)
    (x w r adv prev : Word) (qIdx fuel fuel' qBudget qBudget' : Nat)
    (b : Bool) (qs : List Word)
    (hfuel : fuel ≤ fuel') (hq : qBudget ≤ qBudget')
    (heval : evalCore getAns p x w r adv prev qIdx fuel qBudget = (some b, qs)) :
    evalCore getAns p x w r adv prev qIdx fuel' qBudget' = (some b, qs) := by
  by_cases hf0 : fuel = 0
  · subst hf0; unfold evalCore at heval; simp at heval
  · have hf0' : fuel' ≠ 0 := by omega
    cases p with
    | constB _ => unfold evalCore at heval ⊢; simp [hf0, hf0'] at heval ⊢; exact heval
    | notP p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      cases hsub : evalCore getAns p₁ x w r adv prev qIdx (fuel - 1) qBudget with
      | mk o qs1 =>
        rw [hsub] at heval
        cases o with
        | none => simp at heval
        | some b1 =>
          simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq] at heval
          rw [evalCore_mono getAns p₁ x w r adv prev qIdx (fuel - 1) (fuel' - 1)
            qBudget qBudget' b1 qs1 (by omega) hq hsub]
          simp [heval]
    | maskTapes kw kr p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      exact evalCore_mono getAns p₁ x (if kw then w else []) (if kr then r else []) adv prev
        qIdx (fuel - 1) (fuel' - 1) qBudget qBudget' b qs (by omega) hq heval
    | capClock tSpec p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hclk
        simp only [show evalTimeSpec tSpec x.length + 1 ≤ fuel' by omega, ↓reduceDIte]
        split at heval
        · rename_i hw; simp only [hw, ↓reduceIte]
          exact evalCore_mono getAns p₁ x w r adv prev qIdx (evalTimeSpec tSpec x.length)
            (evalTimeSpec tSpec x.length) qBudget qBudget' b qs (Nat.le_refl _) hq heval
        · rename_i hw; simp [hw, heval]
      · simp at heval
    | patchFinite N₀ tbl p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hlt; simp only [hlt, ↓reduceIte]
        split at heval
        · rename_i hle; simp [show tbl.length + 1 ≤ fuel' by omega, heval]
        · simp at heval
      · rename_i hge; simp only [hge, ↓reduceIte]
        exact evalCore_mono getAns p₁ x w r adv prev qIdx (fuel - 1) (fuel' - 1)
          qBudget qBudget' b qs (by omega) hq heval
    | queryIf qe yesP noP =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      let q := evalWordExpr qe x w r adv prev
      split at heval
      · rename_i hcond
        have hcond' : (evalWordExpr qe x w r adv prev).length + 1 ≤ fuel' ∧ 1 ≤ qBudget' :=
          ⟨by omega, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true hcond')]
        cases hsub : evalCore getAns (if getAns qIdx q then yesP else noP) x w r adv
            (prev ++ [getAns qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1) with
        | mk o qs1 =>
          rw [hsub] at heval
          cases o with
          | none => simp at heval
          | some b1 =>
            simp only [Prod.mk.injEq, Option.some.injEq] at heval
            rw [evalCore_mono getAns (if getAns qIdx q then yesP else noP) x w r adv
              (prev ++ [getAns qIdx q]) (qIdx + 1) (fuel - (q.length + 1))
              (fuel' - (q.length + 1)) (qBudget - 1) (qBudget' - 1) b1 qs1
              (by omega) (by omega) hsub]
            simp [heval]
      · simp at heval
    | oracleTagCheck k =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hlen; simp only [hlen, ↓reduceIte]
        split at heval
        · rename_i hcond
          have hcond' : ([true, false] ++ x ++ w).length + 1 ≤ fuel' ∧ 1 ≤ qBudget' :=
            ⟨by omega, by omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond')]; exact heval
        · simp at heval
      · rename_i hlen; simp [hlen, heval]
    | univSim dt tSpec =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      cases hup : unpairNatWord x with
      | none => simp [hup] at heval ⊢; exact heval
      | some eu =>
        simp only [hup] at heval ⊢
        split at heval
        · rename_i hclk
          simp only [show evalTimeSpec tSpec eu.2.length + x.length + 1 ≤ fuel' by omega,
            ↓reduceDIte]
          cases dt
          · simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
            split at heval
            · rename_i hw; simp only [hw, ↓reduceIte]
              exact evalCore_mono getAns (decodeProg eu.1) eu.2 w r adv prev qIdx
                (evalTimeSpec tSpec eu.2.length) (evalTimeSpec tSpec eu.2.length)
                qBudget qBudget' b qs (Nat.le_refl _) hq heval
            · rename_i hw; simp [hw, heval]
          · simpa using heval
        · simp at heval
    | prependNat e p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hlen
        simp only [show (pairNatWord e x).length + 1 ≤ fuel' by omega, ↓reduceDIte]
        exact evalCore_mono getAns p₁ (pairNatWord e x) w r adv prev qIdx
          (fuel - ((pairNatWord e x).length + 1)) (fuel' - ((pairNatWord e x).length + 1))
          qBudget qBudget' b qs (by omega) hq heval
      · simp at heval
    | packAdv p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      cases hup : unpairWord adv with
      | none => simp [hup] at heval ⊢; exact heval
      | some oa =>
        simp only [hup] at heval ⊢
        split at heval
        · rename_i hlen
          simp only [show (pairWord x oa.1).length + 1 ≤ fuel' by omega, ↓reduceDIte]
          exact evalCore_mono getAns p₁ (pairWord x oa.1) w r oa.2 prev qIdx
            (fuel - ((pairWord x oa.1).length + 1)) (fuel' - ((pairWord x oa.1).length + 1))
            qBudget qBudget' b qs (by omega) hq heval
        · simp at heval
    | unpackAdv pass p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      cases hup : unpairWord x with
      | none => simp [hup] at heval ⊢; exact heval
      | some uy =>
        simp only [hup] at heval ⊢
        split at heval
        · rename_i hlen
          simp only [show x.length + 1 ≤ fuel' by omega, ↓reduceDIte]
          exact evalCore_mono getAns p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
            (fuel - (x.length + 1)) (fuel' - (x.length + 1)) qBudget qBudget' b qs (by omega) hq heval
        · simp at heval
    | padWith tSpec p₁ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hlen
        let x' := pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)
        have hlen' : (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1 ≤
            fuel' := by omega
        simp only [hlen', ↓reduceDIte]
        exact evalCore_mono getAns p₁ x' w r adv prev qIdx
          (fuel - (x'.length + 1)) (fuel' - (x'.length + 1)) qBudget qBudget' b qs (by omega) hq heval
      · simp at heval
    | detSim md p₁ tSpec =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      cases md <;> dsimp only at heval ⊢ <;> split at heval
      · rename_i hc; simp only [show 2 ^ (evalTimeSpec tSpec x.length + 1) *
          (evalTimeSpec tSpec x.length + 1) + 1 ≤ fuel' by omega, ↓reduceDIte]; exact heval
      · simp at heval
      · rename_i hc; simp only [show 2 ^ (evalTimeSpec tSpec x.length + 1) *
          (evalTimeSpec tSpec x.length + 1) + 1 ≤ fuel' by omega, ↓reduceDIte]; exact heval
      · simp at heval
      · rename_i hc; simp only [show 2 ^ (2 * evalTimeSpec tSpec x.length + 2) *
          (evalTimeSpec tSpec x.length + 1) + 1 ≤ fuel' by omega, ↓reduceDIte]; exact heval
      · simp at heval
      · rename_i hc; simp only [show 2 ^ (2 * evalTimeSpec tSpec x.length + 2) *
          (evalTimeSpec tSpec x.length + 1) + 1 ≤ fuel' by omega, ↓reduceDIte]; exact heval
      · simp at heval
    | dtimeAdviceDiag tSpec aSpec =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hc
        simp only [show 2 ^ (evalTimeSpec aSpec x.length + 1) * (evalTimeSpec aSpec x.length + 1) *
          (evalTimeSpec tSpec x.length + 1) + x.length + 1 ≤ fuel' by omega, ↓reduceDIte]
        exact heval
      · simp at heval
    | zakDiag tSmall _ =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hall; simp only [hall, ↓reduceIte]
        cases hblk : findZakBlock x.length with
        | none => simp [hblk] at heval ⊢; exact heval
        | some e =>
          simp only [hblk] at heval ⊢
          split at heval
          · rename_i hlt; simp only [hlt, ↓reduceIte]
            split at heval
            · rename_i hc; simp only [show evalTimeSpec tSmall (x.length + 1) + x.length + 2 ≤
                fuel' by omega, ↓reduceDIte]; exact heval
            · simp at heval
          · rename_i hge; simp only [hge, ↓reduceIte]
            split at heval
            · rename_i hc
              simp only [show 2 ^ (evalTimeSpec tSmall (zakStart e) + 1) *
                (evalTimeSpec tSmall (zakStart e) + 1) + x.length + 2 ≤ fuel' by omega, ↓reduceDIte]
              exact heval
            · simp at heval
      · rename_i hall; simp [hall, heval]
    | censusPNP p₁ tSpec qSpec aSpec =>
      unfold evalCore at heval ⊢; simp only [hf0, hf0', ↓reduceDIte] at heval ⊢
      split at heval
      · rename_i hc
        simp only [show 2 ^ x.length * (evalTimeSpec tSpec x.length +
          evalTimeSpec qSpec x.length + 2) + 1 ≤ fuel' by omega, ↓reduceDIte]
        exact heval
      · simp at heval
termination_by fuel

/-- Fuel/query monotonicity specialized to `evalProg`. -/
theorem evalProg_mono {O p x w r adv fuel fuel' qBudget qBudget' b}
    (hfuel : fuel ≤ fuel') (hq : qBudget ≤ qBudget')
    (heval : evalProg O p x w r adv fuel qBudget = some b) :
    evalProg O p x w r adv fuel' qBudget' = some b := by
  unfold evalProg evalTrace at heval ⊢
  cases h : evalCore (fun _ q => O q) p x w r adv [] 0 fuel qBudget with
  | mk o qs =>
    rw [h] at heval; dsimp only at heval; subst heval
    rw [evalCore_mono (fun _ q => O q) p x w r adv [] 0 fuel fuel' qBudget qBudget' b qs hfuel hq h]

/-- **Indexed Answer-Source Congruence (`evalCore_congr`):** If `g₁` and `g₂` agree on every
`(qIdx + j, q_j)` along the query trace produced by `g₁`, then `evalCore` returns identical
outcomes and query traces under `g₁` and `g₂`. -/
theorem evalCore_congr (g₁ g₂ : Nat → Word → Bool) (p : BFS09Prog)
    (x w r adv prev : Word) (qIdx fuel qBudget : Nat)
    (hagree : ∀ j : Nat, (hj : j < (evalCore g₁ p x w r adv prev qIdx fuel qBudget).2.length) →
      g₁ (qIdx + j) ((evalCore g₁ p x w r adv prev qIdx fuel qBudget).2[j]) =
      g₂ (qIdx + j) ((evalCore g₁ p x w r adv prev qIdx fuel qBudget).2[j])) :
    evalCore g₁ p x w r adv prev qIdx fuel qBudget =
    evalCore g₂ p x w r adv prev qIdx fuel qBudget := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalCore; simp
  · cases p with
    | constB _ => unfold evalCore; simp [hfuel]
    | notP p₁ =>
      have h1 : evalCore g₁ (.notP p₁) x w r adv prev qIdx fuel qBudget =
          let res := evalCore g₁ p₁ x w r adv prev qIdx (fuel - 1) qBudget
          (res.1.map (!·), res.2) := by conv => lhs; unfold evalCore; simp [hfuel]
      have h2 : evalCore g₂ (.notP p₁) x w r adv prev qIdx fuel qBudget =
          let res := evalCore g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget
          (res.1.map (!·), res.2) := by conv => lhs; unfold evalCore; simp [hfuel]
      rw [h1] at hagree
      rw [h1, h2, evalCore_congr g₁ g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget hagree]
    | maskTapes kw kr p₁ =>
      have h1 : evalCore g₁ (.maskTapes kw kr p₁) x w r adv prev qIdx fuel qBudget =
          evalCore g₁ p₁ x (if kw then w else []) (if kr then r else []) adv prev
            qIdx (fuel - 1) qBudget := by conv => lhs; unfold evalCore; simp [hfuel]
      have h2 : evalCore g₂ (.maskTapes kw kr p₁) x w r adv prev qIdx fuel qBudget =
          evalCore g₂ p₁ x (if kw then w else []) (if kr then r else []) adv prev
            qIdx (fuel - 1) qBudget := by conv => lhs; unfold evalCore; simp [hfuel]
      rw [h1] at hagree; rw [h1, h2]
      exact evalCore_congr g₁ g₂ p₁ x (if kw then w else []) (if kr then r else []) adv prev
        qIdx (fuel - 1) qBudget hagree
    | capClock tSpec p₁ =>
      let L := evalTimeSpec tSpec x.length
      by_cases hclk : L + 1 ≤ fuel
      · by_cases hw : w.length ≤ L
        · have h1 : evalCore g₁ (.capClock tSpec p₁) x w r adv prev qIdx fuel qBudget =
              evalCore g₁ p₁ x w r adv prev qIdx L qBudget := by
            conv => lhs; unfold evalCore; simp [hfuel, L, hclk, hw]
          have h2 : evalCore g₂ (.capClock tSpec p₁) x w r adv prev qIdx fuel qBudget =
              evalCore g₂ p₁ x w r adv prev qIdx L qBudget := by
            conv => lhs; unfold evalCore; simp [hfuel, L, hclk, hw]
          rw [h1] at hagree; rw [h1, h2]
          exact evalCore_congr g₁ g₂ p₁ x w r adv prev qIdx L qBudget hagree
        · unfold evalCore; simp [hfuel, L, hclk, hw]
      · unfold evalCore; simp [hfuel, L, hclk]
    | patchFinite N₀ tbl p₁ =>
      by_cases hlt : x.length < N₀
      · unfold evalCore; simp [hfuel, hlt]
      · have h1 : evalCore g₁ (.patchFinite N₀ tbl p₁) x w r adv prev qIdx fuel qBudget =
            evalCore g₁ p₁ x w r adv prev qIdx (fuel - 1) qBudget := by
          conv => lhs; unfold evalCore; simp [hfuel, hlt]
        have h2 : evalCore g₂ (.patchFinite N₀ tbl p₁) x w r adv prev qIdx fuel qBudget =
            evalCore g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget := by
          conv => lhs; unfold evalCore; simp [hfuel, hlt]
        rw [h1] at hagree; rw [h1, h2]
        exact evalCore_congr g₁ g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget hagree
    | queryIf qe yesP noP =>
      let q := evalWordExpr qe x w r adv prev
      by_cases hq : q.length + 1 ≤ fuel ∧ 1 ≤ qBudget
      · have h1 : evalCore g₁ (.queryIf qe yesP noP) x w r adv prev qIdx fuel qBudget =
            let b := g₁ qIdx q
            let sub := evalCore g₁ (if b then yesP else noP) x w r adv (prev ++ [b])
              (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1)
            (sub.1, q :: sub.2) := by conv => lhs; unfold evalCore; simp [hfuel, q, hq]
        have h2 : evalCore g₂ (.queryIf qe yesP noP) x w r adv prev qIdx fuel qBudget =
            let b := g₂ qIdx q
            let sub := evalCore g₂ (if b then yesP else noP) x w r adv (prev ++ [b])
              (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1)
            (sub.1, q :: sub.2) := by conv => lhs; unfold evalCore; simp [hfuel, q, hq]
        rw [h1] at hagree; dsimp only at hagree
        have hb : g₁ qIdx q = g₂ qIdx q := by
          have h0 := hagree 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0
          exact h0
        have ih : evalCore g₁ (if g₁ qIdx q then yesP else noP) x w r adv
              (prev ++ [g₁ qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1) =
            evalCore g₂ (if g₁ qIdx q then yesP else noP) x w r adv
              (prev ++ [g₁ qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1) := by
          refine evalCore_congr g₁ g₂ _ _ _ _ _ _ (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1) ?_
          intro j hj
          have hstep := hagree (j + 1) (by simp; omega)
          have hidx : qIdx + (j + 1) = qIdx + 1 + j := by omega
          simpa [hidx] using hstep
        rw [h1, h2]; dsimp only; rw [← hb, ih]
      · unfold evalCore; simp [hfuel, q, hq]
    | oracleTagCheck k =>
      by_cases hlen : (w.length == (x.length + 2) ^ (k + 2) + 2) = true
      · by_cases hq : ([true, false] ++ x ++ w).length + 1 ≤ fuel ∧ 1 ≤ qBudget
        · have h1 : evalCore g₁ (.oracleTagCheck k) x w r adv prev qIdx fuel qBudget =
              (some (g₁ qIdx ([true, false] ++ x ++ w)), [[true, false] ++ x ++ w]) := by
            conv => lhs; unfold evalCore
            simp only [hfuel, ↓reduceDIte]
            rw [ite_eq_left_iff.mpr (fun h => absurd hlen h), dite_eq_left_of_eq_true (eq_true hq)]
          have h2 : evalCore g₂ (.oracleTagCheck k) x w r adv prev qIdx fuel qBudget =
              (some (g₂ qIdx ([true, false] ++ x ++ w)), [[true, false] ++ x ++ w]) := by
            conv => lhs; unfold evalCore
            simp only [hfuel, ↓reduceDIte]
            rw [ite_eq_left_iff.mpr (fun h => absurd hlen h), dite_eq_left_of_eq_true (eq_true hq)]
          rw [h1] at hagree
          have hb := hagree 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at hb
          rw [h1, h2, hb]
        · unfold evalCore; simp only [hfuel, ↓reduceDIte]
          simp only [ite_eq_left_iff.mpr (fun h => absurd hlen h),
            dite_eq_right_of_eq_false (eq_false hq)]
      · unfold evalCore; simp only [hfuel, ↓reduceDIte]
        simp only [ite_eq_right_iff.mpr (fun h => absurd h hlen)]
    | univSim dt tSpec =>
      cases hup : unpairNatWord x with
      | none => unfold evalCore; simp [hfuel, hup]
      | some eu =>
        let clk := evalTimeSpec tSpec eu.2.length
        by_cases hclk : clk + x.length + 1 ≤ fuel
        · cases dt
          · by_cases hw : w.length ≤ clk
            · have h1 : evalCore g₁ (.univSim false tSpec) x w r adv prev qIdx fuel qBudget =
                  evalCore g₁ (decodeProg eu.1) eu.2 w r adv prev qIdx clk qBudget := by
                conv => lhs; unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
              have h2 : evalCore g₂ (.univSim false tSpec) x w r adv prev qIdx fuel qBudget =
                  evalCore g₂ (decodeProg eu.1) eu.2 w r adv prev qIdx clk qBudget := by
                conv => lhs; unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
              rw [h1] at hagree; rw [h1, h2]
              exact evalCore_congr g₁ g₂ (decodeProg eu.1) eu.2 w r adv prev qIdx clk qBudget hagree
            · unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
          · unfold evalCore; simp [hfuel, hup, clk, hclk]
        · unfold evalCore; simp [hfuel, hup, clk, hclk]
    | prependNat e p₁ =>
      by_cases hlen : (pairNatWord e x).length + 1 ≤ fuel
      · have h1 : evalCore g₁ (.prependNat e p₁) x w r adv prev qIdx fuel qBudget =
            evalCore g₁ p₁ (pairNatWord e x) w r adv prev qIdx
              (fuel - ((pairNatWord e x).length + 1)) qBudget := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        have h2 : evalCore g₂ (.prependNat e p₁) x w r adv prev qIdx fuel qBudget =
            evalCore g₂ p₁ (pairNatWord e x) w r adv prev qIdx
              (fuel - ((pairNatWord e x).length + 1)) qBudget := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        rw [h1] at hagree; rw [h1, h2]
        exact evalCore_congr g₁ g₂ p₁ (pairNatWord e x) w r adv prev qIdx
          (fuel - ((pairNatWord e x).length + 1)) qBudget hagree
      · unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
    | packAdv p₁ =>
      cases hup : unpairWord adv with
      | none => unfold evalCore; simp [hfuel, hup]
      | some oa =>
        by_cases hlen : (pairWord x oa.1).length + 1 ≤ fuel
        · have h1 : evalCore g₁ (.packAdv p₁) x w r adv prev qIdx fuel qBudget =
              evalCore g₁ p₁ (pairWord x oa.1) w r oa.2 prev qIdx
                (fuel - ((pairWord x oa.1).length + 1)) qBudget := by
            conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
          have h2 : evalCore g₂ (.packAdv p₁) x w r adv prev qIdx fuel qBudget =
              evalCore g₂ p₁ (pairWord x oa.1) w r oa.2 prev qIdx
                (fuel - ((pairWord x oa.1).length + 1)) qBudget := by
            conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
          rw [h1] at hagree; rw [h1, h2]
          exact evalCore_congr g₁ g₂ p₁ (pairWord x oa.1) w r oa.2 prev qIdx
            (fuel - ((pairWord x oa.1).length + 1)) qBudget hagree
        · unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
    | unpackAdv pass p₁ =>
      cases hup : unpairWord x with
      | none => unfold evalCore; simp [hfuel, hup]
      | some uy =>
        by_cases hlen : x.length + 1 ≤ fuel
        · have h1 : evalCore g₁ (.unpackAdv pass p₁) x w r adv prev qIdx fuel qBudget =
              evalCore g₁ p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
                (fuel - (x.length + 1)) qBudget := by
            conv => lhs; unfold evalCore; simp [hfuel, hup, hlen]
          have h2 : evalCore g₂ (.unpackAdv pass p₁) x w r adv prev qIdx fuel qBudget =
              evalCore g₂ p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
                (fuel - (x.length + 1)) qBudget := by
            conv => lhs; unfold evalCore; simp [hfuel, hup, hlen]
          rw [h1] at hagree; rw [h1, h2]
          exact evalCore_congr g₁ g₂ p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
            (fuel - (x.length + 1)) qBudget hagree
        · unfold evalCore; simp [hfuel, hup, hlen]
    | padWith tSpec p₁ =>
      by_cases hlen : (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1 ≤
          fuel
      · have h1 : evalCore g₁ (.padWith tSpec p₁) x w r adv prev qIdx fuel qBudget =
            evalCore g₁ p₁ (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true))
              w r adv prev qIdx
              (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
              qBudget := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        have h2 : evalCore g₂ (.padWith tSpec p₁) x w r adv prev qIdx fuel qBudget =
            evalCore g₂ p₁ (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true))
              w r adv prev qIdx
              (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
              qBudget := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        rw [h1] at hagree; rw [h1, h2]
        exact evalCore_congr g₁ g₂ p₁
          (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)) w r adv prev qIdx
          (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
          qBudget hagree
      · unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
    | detSim _ _ _ => unfold evalCore; simp [hfuel]
    | dtimeAdviceDiag _ _ => unfold evalCore; simp [hfuel]
    | zakDiag _ _ => unfold evalCore; simp [hfuel]
    | censusPNP _ _ _ _ => unfold evalCore; simp [hfuel]
termination_by fuel

/-- **Oracle Footprint Congruence (`evalTrace_congr`):** If two oracles `O₁` and `O₂` agree on
every query asked along `evalTrace O₁`, then `evalTrace O₁` and `evalTrace O₂` are identical. -/
theorem evalTrace_congr (O₁ O₂ : Word → Bool) (p : BFS09Prog)
    (x w r adv : Word) (fuel qBudget : Nat)
    (hagree : ∀ q ∈ (evalTrace O₁ p x w r adv fuel qBudget).2, O₁ q = O₂ q) :
    evalTrace O₁ p x w r adv fuel qBudget = evalTrace O₂ p x w r adv fuel qBudget :=
  evalCore_congr (fun _ q => O₁ q) (fun _ q => O₂ q) p x w r adv [] 0 fuel qBudget
    (fun _ hj => hagree _ (List.getElem_mem hj))

/-- **Answer-Tape Agreement Lemma (`evalWithAnswers_eq_evalTrace`):** If a pre-recorded answer
tape `ans` agrees with oracle `O` on every query asked by `evalWithAnswers ans`, then
`evalWithAnswers ans` equals `evalTrace O`. -/
theorem evalWithAnswers_eq_evalTrace (O : Word → Bool) (ans : List Bool) (p : BFS09Prog)
    (x w r adv : Word) (fuel qBudget : Nat)
    (hagree : ∀ j : Nat, (hj : j < (evalWithAnswers ans p x w r adv fuel qBudget).2.length) →
      ans.getD j false = O ((evalWithAnswers ans p x w r adv fuel qBudget).2[j])) :
    evalWithAnswers ans p x w r adv fuel qBudget = evalTrace O p x w r adv fuel qBudget := by
  unfold evalWithAnswers at hagree ⊢
  unfold evalTrace
  exact evalCore_congr (fun j _ => ans.getD j false) (fun _ q => O q) p x w r adv [] 0 fuel qBudget
    (fun j hj => by simpa using hagree j hj)

/-- **Prefix Determinism of Oracle Queries (`evalCore_query_prefix_det`):** If two answer sources
`g₁` and `g₂` agree on indices `qIdx .. qIdx + k - 1`, then query `k` produced by `evalCore`
is identical under `g₁` and `g₂`. -/
theorem evalCore_query_prefix_det (g₁ g₂ : Nat → Word → Bool) (p : BFS09Prog)
    (x w r adv prev : Word) (qIdx fuel qBudget : Nat) :
    ∀ (k : Nat),
      (∀ j < k, (hj : j < (evalCore g₁ p x w r adv prev qIdx fuel qBudget).2.length) →
        g₁ (qIdx + j) ((evalCore g₁ p x w r adv prev qIdx fuel qBudget).2[j]) =
        g₂ (qIdx + j) ((evalCore g₁ p x w r adv prev qIdx fuel qBudget).2[j])) →
      (evalCore g₁ p x w r adv prev qIdx fuel qBudget).2[k]? =
      (evalCore g₂ p x w r adv prev qIdx fuel qBudget).2[k]? := by
  intro k hagree
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalCore; simp
  · cases p with
    | constB _ => unfold evalCore; simp [hfuel]
    | notP p₁ =>
      have h1 : (evalCore g₁ (.notP p₁) x w r adv prev qIdx fuel qBudget).2 =
          (evalCore g₁ p₁ x w r adv prev qIdx (fuel - 1) qBudget).2 := by
        conv => lhs; unfold evalCore; simp [hfuel]
      have h2 : (evalCore g₂ (.notP p₁) x w r adv prev qIdx fuel qBudget).2 =
          (evalCore g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget).2 := by
        conv => lhs; unfold evalCore; simp [hfuel]
      rw [h1] at hagree; rw [h1, h2]
      exact evalCore_query_prefix_det g₁ g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget k hagree
    | maskTapes kw kr p₁ =>
      have h1 : (evalCore g₁ (.maskTapes kw kr p₁) x w r adv prev qIdx fuel qBudget).2 =
          (evalCore g₁ p₁ x (if kw then w else []) (if kr then r else []) adv prev
            qIdx (fuel - 1) qBudget).2 := by conv => lhs; unfold evalCore; simp [hfuel]
      have h2 : (evalCore g₂ (.maskTapes kw kr p₁) x w r adv prev qIdx fuel qBudget).2 =
          (evalCore g₂ p₁ x (if kw then w else []) (if kr then r else []) adv prev
            qIdx (fuel - 1) qBudget).2 := by conv => lhs; unfold evalCore; simp [hfuel]
      rw [h1] at hagree; rw [h1, h2]
      exact evalCore_query_prefix_det g₁ g₂ p₁ x (if kw then w else []) (if kr then r else [])
        adv prev qIdx (fuel - 1) qBudget k hagree
    | capClock tSpec p₁ =>
      let L := evalTimeSpec tSpec x.length
      by_cases hclk : L + 1 ≤ fuel
      · by_cases hw : w.length ≤ L
        · have h1 : (evalCore g₁ (.capClock tSpec p₁) x w r adv prev qIdx fuel qBudget).2 =
              (evalCore g₁ p₁ x w r adv prev qIdx L qBudget).2 := by
            conv => lhs; unfold evalCore; simp [hfuel, L, hclk, hw]
          have h2 : (evalCore g₂ (.capClock tSpec p₁) x w r adv prev qIdx fuel qBudget).2 =
              (evalCore g₂ p₁ x w r adv prev qIdx L qBudget).2 := by
            conv => lhs; unfold evalCore; simp [hfuel, L, hclk, hw]
          rw [h1] at hagree; rw [h1, h2]
          exact evalCore_query_prefix_det g₁ g₂ p₁ x w r adv prev qIdx L qBudget k hagree
        · unfold evalCore; simp [hfuel, L, hclk, hw]
      · unfold evalCore; simp [hfuel, L, hclk]
    | patchFinite N₀ tbl p₁ =>
      by_cases hlt : x.length < N₀
      · unfold evalCore; simp [hfuel, hlt]
      · have h1 : (evalCore g₁ (.patchFinite N₀ tbl p₁) x w r adv prev qIdx fuel qBudget).2 =
            (evalCore g₁ p₁ x w r adv prev qIdx (fuel - 1) qBudget).2 := by
          conv => lhs; unfold evalCore; simp [hfuel, hlt]
        have h2 : (evalCore g₂ (.patchFinite N₀ tbl p₁) x w r adv prev qIdx fuel qBudget).2 =
            (evalCore g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget).2 := by
          conv => lhs; unfold evalCore; simp [hfuel, hlt]
        rw [h1] at hagree; rw [h1, h2]
        exact evalCore_query_prefix_det g₁ g₂ p₁ x w r adv prev qIdx (fuel - 1) qBudget k hagree
    | queryIf qe yesP noP =>
      let q := evalWordExpr qe x w r adv prev
      by_cases hq : q.length + 1 ≤ fuel ∧ 1 ≤ qBudget
      · have h1 : (evalCore g₁ (.queryIf qe yesP noP) x w r adv prev qIdx fuel qBudget).2 =
            q :: (evalCore g₁ (if g₁ qIdx q then yesP else noP) x w r adv
              (prev ++ [g₁ qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1)).2 := by
          conv => lhs; unfold evalCore; simp [hfuel, q, hq]
        have h2 : (evalCore g₂ (.queryIf qe yesP noP) x w r adv prev qIdx fuel qBudget).2 =
            q :: (evalCore g₂ (if g₂ qIdx q then yesP else noP) x w r adv
              (prev ++ [g₂ qIdx q]) (qIdx + 1) (fuel - (q.length + 1)) (qBudget - 1)).2 := by
          conv => lhs; unfold evalCore; simp [hfuel, q, hq]
        rw [h1] at hagree; rw [h1, h2]
        cases k with
        | zero => simp
        | succ k' =>
          have hb : g₁ qIdx q = g₂ qIdx q := by
            have h0 := hagree 0 (by omega) (by simp)
            simp only [Nat.add_zero, List.getElem_cons_zero] at h0
            exact h0
          rw [← hb]; simp only [List.getElem?_cons_succ]
          refine evalCore_query_prefix_det g₁ g₂ _ _ _ _ _ _ (qIdx + 1)
            (fuel - (q.length + 1)) (qBudget - 1) k' ?_
          intro j hj hlen
          have hstep := hagree (j + 1) (by omega) (by simp; omega)
          have hidx : qIdx + (j + 1) = qIdx + 1 + j := by omega
          simpa [hidx] using hstep
      · unfold evalCore; simp [hfuel, q, hq]
    | oracleTagCheck k0 =>
      by_cases hlen : (w.length == (x.length + 2) ^ (k0 + 2) + 2) = true
      · by_cases hq : ([true, false] ++ x ++ w).length + 1 ≤ fuel ∧ 1 ≤ qBudget
        · have h1 : (evalCore g₁ (.oracleTagCheck k0) x w r adv prev qIdx fuel qBudget).2 =
              [[true, false] ++ x ++ w] := by
            conv => lhs; unfold evalCore
            simp only [hfuel, ↓reduceDIte]
            rw [ite_eq_left_iff.mpr (fun h => absurd hlen h), dite_eq_left_of_eq_true (eq_true hq)]
          have h2 : (evalCore g₂ (.oracleTagCheck k0) x w r adv prev qIdx fuel qBudget).2 =
              [[true, false] ++ x ++ w] := by
            conv => lhs; unfold evalCore
            simp only [hfuel, ↓reduceDIte]
            rw [ite_eq_left_iff.mpr (fun h => absurd hlen h), dite_eq_left_of_eq_true (eq_true hq)]
          rw [h1, h2]
        · unfold evalCore; simp only [hfuel, ↓reduceDIte]
          simp only [ite_eq_left_iff.mpr (fun h => absurd hlen h),
            dite_eq_right_of_eq_false (eq_false hq)]
      · unfold evalCore; simp only [hfuel, ↓reduceDIte]
        simp only [ite_eq_right_iff.mpr (fun h => absurd h hlen)]
    | univSim dt tSpec =>
      cases hup : unpairNatWord x with
      | none => unfold evalCore; simp [hfuel, hup]
      | some eu =>
        let clk := evalTimeSpec tSpec eu.2.length
        by_cases hclk : clk + x.length + 1 ≤ fuel
        · cases dt
          · by_cases hw : w.length ≤ clk
            · have h1 : (evalCore g₁ (.univSim false tSpec) x w r adv prev qIdx fuel qBudget).2 =
                  (evalCore g₁ (decodeProg eu.1) eu.2 w r adv prev qIdx clk qBudget).2 := by
                conv => lhs; unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
              have h2 : (evalCore g₂ (.univSim false tSpec) x w r adv prev qIdx fuel qBudget).2 =
                  (evalCore g₂ (decodeProg eu.1) eu.2 w r adv prev qIdx clk qBudget).2 := by
                conv => lhs; unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
              rw [h1] at hagree; rw [h1, h2]
              exact evalCore_query_prefix_det g₁ g₂ (decodeProg eu.1) eu.2 w r adv prev qIdx clk
                qBudget k hagree
            · unfold evalCore; simp [hfuel, hup, clk, hclk, hw]
          · unfold evalCore; simp [hfuel, hup, clk, hclk]
        · unfold evalCore; simp [hfuel, hup, clk, hclk]
    | prependNat e p₁ =>
      by_cases hlen : (pairNatWord e x).length + 1 ≤ fuel
      · have h1 : (evalCore g₁ (.prependNat e p₁) x w r adv prev qIdx fuel qBudget).2 =
            (evalCore g₁ p₁ (pairNatWord e x) w r adv prev qIdx
              (fuel - ((pairNatWord e x).length + 1)) qBudget).2 := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        have h2 : (evalCore g₂ (.prependNat e p₁) x w r adv prev qIdx fuel qBudget).2 =
            (evalCore g₂ p₁ (pairNatWord e x) w r adv prev qIdx
              (fuel - ((pairNatWord e x).length + 1)) qBudget).2 := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        rw [h1] at hagree; rw [h1, h2]
        exact evalCore_query_prefix_det g₁ g₂ p₁ (pairNatWord e x) w r adv prev qIdx
          (fuel - ((pairNatWord e x).length + 1)) qBudget k hagree
      · unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
    | packAdv p₁ =>
      cases hup : unpairWord adv with
      | none => unfold evalCore; simp [hfuel, hup]
      | some oa =>
        by_cases hlen : (pairWord x oa.1).length + 1 ≤ fuel
        · have h1 : (evalCore g₁ (.packAdv p₁) x w r adv prev qIdx fuel qBudget).2 =
              (evalCore g₁ p₁ (pairWord x oa.1) w r oa.2 prev qIdx
                (fuel - ((pairWord x oa.1).length + 1)) qBudget).2 := by
            conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
          have h2 : (evalCore g₂ (.packAdv p₁) x w r adv prev qIdx fuel qBudget).2 =
              (evalCore g₂ p₁ (pairWord x oa.1) w r oa.2 prev qIdx
                (fuel - ((pairWord x oa.1).length + 1)) qBudget).2 := by
            conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
          rw [h1] at hagree; rw [h1, h2]
          exact evalCore_query_prefix_det g₁ g₂ p₁ (pairWord x oa.1) w r oa.2 prev qIdx
            (fuel - ((pairWord x oa.1).length + 1)) qBudget k hagree
        · unfold evalCore; simp only [hfuel, ↓reduceDIte, hup, hlen]
    | unpackAdv pass p₁ =>
      cases hup : unpairWord x with
      | none => unfold evalCore; simp [hfuel, hup]
      | some uy =>
        by_cases hlen : x.length + 1 ≤ fuel
        · have h1 : (evalCore g₁ (.unpackAdv pass p₁) x w r adv prev qIdx fuel qBudget).2 =
              (evalCore g₁ p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
                (fuel - (x.length + 1)) qBudget).2 := by
            conv => lhs; unfold evalCore; simp [hfuel, hup, hlen]
          have h2 : (evalCore g₂ (.unpackAdv pass p₁) x w r adv prev qIdx fuel qBudget).2 =
              (evalCore g₂ p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
                (fuel - (x.length + 1)) qBudget).2 := by
            conv => lhs; unfold evalCore; simp [hfuel, hup, hlen]
          rw [h1] at hagree; rw [h1, h2]
          exact evalCore_query_prefix_det g₁ g₂ p₁ uy.1 w r (if pass then uy.2 else adv) prev qIdx
            (fuel - (x.length + 1)) qBudget k hagree
        · unfold evalCore; simp [hfuel, hup, hlen]
    | padWith tSpec p₁ =>
      by_cases hlen : (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1 ≤
          fuel
      · have h1 : (evalCore g₁ (.padWith tSpec p₁) x w r adv prev qIdx fuel qBudget).2 =
            (evalCore g₁ p₁ (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true))
              w r adv prev qIdx
              (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
              qBudget).2 := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        have h2 : (evalCore g₂ (.padWith tSpec p₁) x w r adv prev qIdx fuel qBudget).2 =
            (evalCore g₂ p₁ (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true))
              w r adv prev qIdx
              (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
              qBudget).2 := by
          conv => lhs; unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
        rw [h1] at hagree; rw [h1, h2]
        exact evalCore_query_prefix_det g₁ g₂ p₁
          (pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)) w r adv prev qIdx
          (fuel - ((pairWord x (List.replicate (evalTimeSpec tSpec x.length) true)).length + 1))
          qBudget k hagree
      · unfold evalCore; simp only [hfuel, ↓reduceDIte, hlen]
    | detSim _ _ _ => unfold evalCore; simp [hfuel]
    | dtimeAdviceDiag _ _ => unfold evalCore; simp [hfuel]
    | zakDiag _ _ => unfold evalCore; simp [hfuel]
    | censusPNP _ _ _ _ => unfold evalCore; simp [hfuel]
termination_by fuel

/-! ## Section 3: Concrete Clocked Complexity Classes with Advice and Core Inclusions -/

/-- Deterministic time `t(n)` with oracle `O`, query budget `q(n)`, and advice bound `a(n)`. -/
def InDTIMEOracleAdvice (O : Word → Bool) (t q a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (adv : Nat → Word),
    (∀ n, (adv n).length ≤ a n) ∧
    ∀ x : Word, evalProg O p x [] [] (adv x.length) (t x.length) (q x.length) = some (L x)

/-- Deterministic time `t(n)` with `a(n)` bits of advice (no oracle queries). -/
def InDTIMEAdvice (t a : Nat → Nat) (L : Word → Bool) : Prop :=
  InDTIMEOracleAdvice emptyOracle t (fun _ => 0) a L

/-- Uniform deterministic time `t(n)` (zero advice, zero oracle queries). -/
def InDTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ p : BFS09Prog, ∀ x : Word, evalProg emptyOracle p x [] [] [] (t x.length) 0 = some (L x)

/-- Uniform deterministic linear-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Word → Bool) : Prop :=
  ∃ c : Nat, InDTIME (fun n => 2 ^ (c * (n + 2))) L

/-- Deterministic exponential time `EXP = ⋃_k DTIME(2^{(n+2)^k})`. -/
def InEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InDTIME (fun n => 2 ^ ((n + 2) ^ k)) L

/-- Deterministic polynomial time with `a(n)` bits of advice (`P / a(n)`). -/
def InPAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ c d : Nat, InDTIMEAdvice (fun n => c * (n + 1) ^ d) a L

/-- Nondeterministic time `t(n)` with oracle `O`, query budget `q(n)`, and advice `a(n)`. -/
def InNTIMEOracleAdvice (O : Word → Bool) (t q a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (adv : Nat → Word),
    (∀ n, (adv n).length ≤ a n) ∧
    ∀ x : Word,
      L x = true ↔
        ∃ w : Word, w.length ≤ t x.length ∧
          evalProg O p x w [] (adv x.length) (t x.length) (q x.length) = some true

/-- Nondeterministic time `t(n)` with `a(n)` bits of advice (no oracle). -/
def InNTIMEAdvice (t a : Nat → Nat) (L : Word → Bool) : Prop :=
  InNTIMEOracleAdvice emptyOracle t (fun _ => 0) a L

/-- Uniform nondeterministic time `t(n)` (zero advice). -/
def InNTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ p : BFS09Prog, ∀ x : Word,
    L x = true ↔
      ∃ w : Word, w.length ≤ t x.length ∧
        evalProg emptyOracle p x w [] [] (t x.length) 0 = some true

/-- Uniform nondeterministic linear-exponential time `NE = NTIME(2^{O(n)})`. -/
def InNE (L : Word → Bool) : Prop :=
  ∃ c : Nat, InNTIME (fun n => 2 ^ (c * (n + 2))) L

/-- Nondeterministic linear-exponential time `NE` with `a(n)` bits of advice. -/
def InNEAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ c : Nat, InNTIMEAdvice (fun n => 2 ^ (c * (n + 2))) a L

/-- Uniform nondeterministic exponential time `NEXP = ⋃_k NTIME(2^{(n+2)^k})`. -/
def InNEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InNTIME (fun n => 2 ^ ((n + 2) ^ k)) L

/-- Nondeterministic polynomial time with `a(n)` bits of advice (`NP / a(n)`). -/
def InNPAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ c d : Nat, InNTIMEAdvice (fun n => c * (n + 1) ^ d) a L

/-- Deterministic polynomial time with at most `q(n)` adaptive queries to `npSatOracle` and
`a(n)` bits of advice (`P^{NP[q(n)]} / a(n)`). -/
def InPNPAdvice (q a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ c d : Nat,
    InDTIMEOracleAdvice npSatOracle (fun n => c * (n + 1) ^ d) q a L

/-- Merlin–Arthur time `t(n)` with `a(n)` bits of advice (`MATIME(t) / a`), using exact integer
counting `3 * cnt ≥ 2 * 2^m` (completeness `≥ 2/3`) and `3 * cnt ≤ 2^m` (soundness `≤ 1/3`). -/
def InMATIMEAdvice (t a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (adv : Nat → Word),
    (∀ n, (adv n).length ≤ a n) ∧
    ∀ x : Word,
      let m := t x.length
      (L x = true →
        ∃ w : Word, w.length ≤ m ∧
          2 * 2 ^ m ≤ 3 * ((wordsOfLen m).filter fun r =>
            evalProg emptyOracle p x w r (adv x.length) m 0 == some true).length) ∧
      (L x = false →
        ∀ w : Word, w.length ≤ m →
          3 * ((wordsOfLen m).filter fun r =>
            evalProg emptyOracle p x w r (adv x.length) m 0 == some true).length ≤ 2 ^ m)

/-- Uniform Merlin–Arthur time `t(n)` (zero advice). -/
def InMATIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ p : BFS09Prog, ∀ x : Word,
    let m := t x.length
    (L x = true →
      ∃ w : Word, w.length ≤ m ∧
        2 * 2 ^ m ≤ 3 * ((wordsOfLen m).filter fun r =>
          evalProg emptyOracle p x w r [] m 0 == some true).length) ∧
    (L x = false →
      ∀ w : Word, w.length ≤ m →
        3 * ((wordsOfLen m).filter fun r =>
          evalProg emptyOracle p x w r [] m 0 == some true).length ≤ 2 ^ m)

/-- Uniform Merlin–Arthur exponential time `MAEXP = ⋃_k MATIME(2^{(n+2)^k})`. -/
def InMAEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InMATIME (fun n => 2 ^ ((n + 2) ^ k)) L

/-- Merlin–Arthur polynomial time with `a(n)` bits of advice (`MA / a(n)`). -/
def InMAAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ c d : Nat, InMATIMEAdvice (fun n => c * (n + 1) ^ d) a L

/-- Bounded-error probabilistic time `t(n)` with `a(n)` bits of advice (`BPTIME(t) / a`). -/
def InBPTIMEAdvice (t a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (adv : Nat → Word),
    (∀ n, (adv n).length ≤ a n) ∧
    ∀ x : Word,
      let m := t x.length
      let cnt := ((wordsOfLen m).filter fun r =>
        evalProg emptyOracle p x [] r (adv x.length) m 0 == some true).length
      (L x = true → 2 * 2 ^ m ≤ 3 * cnt) ∧
      (L x = false → 3 * cnt ≤ 2 ^ m)

/-- Uniform bounded-error probabilistic time `t(n)` (zero advice). -/
def InBPTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ p : BFS09Prog, ∀ x : Word,
    let m := t x.length
    let cnt := ((wordsOfLen m).filter fun r =>
      evalProg emptyOracle p x [] r [] m 0 == some true).length
    (L x = true → 2 * 2 ^ m ≤ 3 * cnt) ∧
    (L x = false → 3 * cnt ≤ 2 ^ m)

/-- Uniform bounded-error probabilistic exponential time `BPEXP = ⋃_k BPTIME(2^{(n+2)^k})`. -/
def InBPEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBPTIME (fun n => 2 ^ ((n + 2) ^ k)) L

/-- Bounded-error probabilistic polynomial time with `a(n)` bits of advice (`BPP / a(n)`). -/
def InBPPAdvice (a : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ c d : Nat, InBPTIMEAdvice (fun n => c * (n + 1) ^ d) a L

/-- Relativized `NEXP^A`: nondeterministic time `2^{(n+2)^k}` with unrestricted oracle access. -/
def InNEXPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (k : Nat), ∀ x : Word,
    L x = true ↔
      ∃ w : Word, w.length ≤ 2 ^ ((x.length + 2) ^ k) ∧
        evalProg A p x w [] [] (2 ^ ((x.length + 2) ^ k)) (2 ^ ((x.length + 2) ^ k)) = some true

/-- Relativized infinitely-often `NP^A` (`i.o.-NP^A`). -/
def InIONPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (c d : Nat), ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
    ∀ x : Word, x.length = n →
      (L x = true ↔
        ∃ w : Word, w.length ≤ c * (n + 2) ^ d ∧
          evalProg A p x w [] [] (c * (n + 2) ^ d) (c * (n + 2) ^ d) = some true)

/-- Relativized infinitely-often `P^A` (`i.o.-P^A`). -/
def InIOPOracle (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : BFS09Prog) (c d : Nat), ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧
    ∀ x : Word, x.length = n →
      evalProg A p x [] [] [] (c * (n + 2) ^ d) (c * (n + 2) ^ d) = some (L x)

/-! ### Arithmetic Dominance Helpers -/

/-- For all `n`, `n < 2 ^ n`. -/
theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by simp
  | k + 1 => by have := lt_two_pow_self k; rw [Nat.pow_succ]; omega

/-- For any `k`, `(n + 2) ^ k < 2 ^ ((k + 1) * (n + 2))` and `≤ 2 ^ ((k + 1) * (n + 2))`. -/
theorem pow_le_two_pow_linear (d n : Nat) : (n + 2) ^ d ≤ 2 ^ ((d + 1) * (n + 2)) := by
  have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt (lt_two_pow_self (n + 2))
  calc
    (n + 2) ^ d ≤ (2 ^ (n + 2)) ^ d := Nat.pow_le_pow_left h1 d
    _ = 2 ^ ((n + 2) * d) := (Nat.pow_mul 2 (n + 2) d).symm
    _ ≤ 2 ^ ((d + 1) * (n + 2)) :=
      Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm (n + 2) d, Nat.succ_mul]; omega)

/-- For any constants `c, d`, `c * (n + 1) ^ d + 1 ≤ 2 ^ ((c + d + 2) * (n + 2))`. -/
theorem poly_succ_le_two_pow_linear (c d n : Nat) :
    c * (n + 1) ^ d + 1 ≤ 2 ^ ((c + d + 2) * (n + 2)) := by
  have hc : c ≤ 2 ^ c := Nat.le_of_lt (lt_two_pow_self c)
  have hp : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 := pow_le_two_pow_linear d n
  have hmul : c * (n + 1) ^ d ≤ 2 ^ (c + (d + 1) * (n + 2)) := by
    calc
      c * (n + 1) ^ d ≤ 2 ^ c * 2 ^ ((d + 1) * (n + 2)) :=
        Nat.mul_le_mul hc (Nat.le_trans hp h2)
      _ = 2 ^ (c + (d + 1) * (n + 2)) := (Nat.pow_add 2 c _).symm
  have hexp : c + (d + 1) * (n + 2) + 1 ≤ (c + d + 2) * (n + 2) := by
    have hsplit : (c + d + 2) * (n + 2) = c * (n + 2) + (d + 1) * (n + 2) + (n + 2) := by
      have h1 : c + d + 2 = c + (d + 1) + 1 := by omega
      rw [h1, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hcm : c ≤ c * (n + 2) := Nat.le_mul_of_pos_right c (by omega)
    omega
  have hstep : 2 ^ (c + (d + 1) * (n + 2)) + 1 ≤ 2 ^ (c + (d + 1) * (n + 2) + 1) := by
    rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := c + (d + 1) * (n + 2)) (by omega); omega
  exact Nat.le_trans (by omega) (Nat.le_trans hstep (Nat.pow_le_pow_right (by omega) hexp))

/-- For any `c, d`, `c * (n + 2) ^ d ≤ (n + 2) ^ (c + d + 1)`. -/
theorem mul_pow_le_shiftedPow (c d n : Nat) :
    c * (n + 2) ^ d ≤ (n + 2) ^ (c + d + 1) := by
  have h1 : c ≤ 2 ^ (c + 1) := Nat.le_of_lt (Nat.lt_trans (lt_two_pow_self c)
    (Nat.pow_lt_pow_right (by omega) (by omega)))
  have h2 : 2 ^ (c + 1) ≤ (n + 2) ^ (c + 1) := Nat.pow_le_pow_left (by omega) (c + 1)
  have h3 : (n + 2) ^ (c + d + 1) = (n + 2) ^ (c + 1) * (n + 2) ^ d := by
    rw [show c + d + 1 = (c + 1) + d by omega, Nat.pow_add]
  rw [h3]; exact Nat.mul_le_mul_right _ (Nat.le_trans h1 h2)

/-- Helper bound: `2 ^ (L + 1) * (L + 1) + 1 ≤ 2 ^ (2 * L + 3)`. -/
theorem brute_cost_le_two_pow (L : Nat) : 2 ^ (L + 1) * (L + 1) + 1 ≤ 2 ^ (2 * L + 3) := by
  have h1 : L + 1 ≤ 2 ^ (L + 1) := Nat.le_of_lt (lt_two_pow_self (L + 1))
  have h2 : 2 ^ (L + 1) * (L + 1) ≤ 2 ^ (2 * L + 2) := by
    calc
      2 ^ (L + 1) * (L + 1) ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ ((L + 1) + (L + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (2 * L + 2) := by congr 1; omega
  have h3 : 2 ^ (2 * L + 3) = 2 ^ (2 * L + 2) + 2 ^ (2 * L + 2) := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ (2 * L + 2) := Nat.pow_pos (by omega)
  omega

/-- Helper bound: `2 ^ (2 * L + 2) * (L + 1) + 1 ≤ 2 ^ (3 * L + 4)`. -/
theorem bruteMA_cost_le_two_pow (L : Nat) : 2 ^ (2 * L + 2) * (L + 1) + 1 ≤ 2 ^ (3 * L + 4) := by
  have h1 : L + 1 ≤ 2 ^ (L + 1) := Nat.le_of_lt (lt_two_pow_self (L + 1))
  have h2 : 2 ^ (2 * L + 2) * (L + 1) ≤ 2 ^ (3 * L + 3) := by
    calc
      2 ^ (2 * L + 2) * (L + 1) ≤ 2 ^ (2 * L + 2) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ ((2 * L + 2) + (L + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (3 * L + 3) := by congr 1; omega
  have h3 : 2 ^ (3 * L + 4) = 2 ^ (3 * L + 3) + 2 ^ (3 * L + 3) := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ (3 * L + 3) := Nat.pow_pos (by omega)
  omega

/-- Elementary upward induction from a base `m : Nat` in pure Lean Core. -/
theorem nat_le_induction {m : Nat} {P : Nat → Prop} (base : P m)
    (step : ∀ k, m ≤ k → P k → P (k + 1)) : ∀ n, m ≤ n → P n := by
  intro n h
  induction h with
  | refl => exact base
  | step h' ih => exact step _ h' ih

/-- Polynomials are eventually dominated by `2 ^ n`: for every `k`, there exists `N₀` such that
`(n + 2) ^ k + 1 ≤ 2 ^ n` for all `n ≥ N₀`. -/
theorem exists_shiftedPow_lt_two_pow : ∀ k : Nat, ∃ N₀ : Nat, ∀ n ≥ N₀, (n + 2) ^ k + 1 ≤ 2 ^ n
  | 0 => ⟨2, fun n hn => by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simp at this ⊢; omega⟩
  | 1 => ⟨4, fun n hn => by
    refine nat_le_induction (m := 4) (P := fun x => (x + 2) ^ 1 + 1 ≤ 2 ^ x) (by decide)
      (fun m _ ih => by rw [Nat.pow_succ]; simp at ih ⊢; omega) n hn⟩
  | k + 2 => by
    have hstep : ∀ d : Nat, ∃ M : Nat, ∀ n ≥ M, n + 2 ≤ 2 ^ (n / (d + 1)) := by
      intro d
      refine ⟨(d + 1) * (2 * d + 8), fun n hn => ?_⟩
      let q := n / (d + 1)
      have hq : 2 * d + 8 ≤ q := by
        have h1 : (d + 1) * (2 * d + 8) ≤ n := hn
        have hpos : 0 < d + 1 := by omega
        exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact h1)
      have hn_le : n ≤ (d + 1) * q + d := by
        have h1 := Nat.div_add_mod n (d + 1)
        have h2 := Nat.mod_lt n (show 0 < d + 1 by omega)
        dsimp only [q]; omega
      have hpow_lin : ∀ t : Nat, t ≥ 8 → t * t + 2 * t ≤ 2 ^ t := by
        intro t ht
        refine nat_le_induction (m := 8) (P := fun x => x * x + 2 * x ≤ 2 ^ x) (by decide)
          (fun j hj ih => by
            rw [Nat.pow_succ]
            have hjj : 2 * j + 3 ≤ j * j + 2 * j := by
              have : 8 * j ≤ j * j := Nat.mul_le_mul_right j hj
              omega
            have hsq : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega) t ht
      have hq8 : q ≥ 8 := by omega
      have hqq := hpow_lin q hq8
      have hdq : (d + 1) * q + d + 2 ≤ q * q + 2 * q := by
        have h1 : (d + 1) * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
        omega
      dsimp only [q] at hqq hdq hn_le; omega
    rcases hstep (k + 2) with ⟨M, hM⟩
    refine ⟨max M (k + 3), fun n hn => ?_⟩
    have hnM : n ≥ M := Nat.le_trans (Nat.le_max_left _ _) hn
    have h1 : n + 2 ≤ 2 ^ (n / (k + 3)) := hM n hnM
    have h2 : (n + 2) ^ (k + 2) ≤ (2 ^ (n / (k + 3))) ^ (k + 2) := Nat.pow_le_pow_left h1 (k + 2)
    rw [← Nat.pow_mul] at h2
    have hmul : n / (k + 3) * (k + 2) + 1 ≤ n := by
      have hdiv : (k + 3) * (n / (k + 3)) ≤ n := Nat.mul_div_le n (k + 3)
      have hpos : 1 ≤ n / (k + 3) := by
        have hnk : k + 3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmul2 : n / (k + 3) * (k + 2) + n / (k + 3) = (k + 3) * (n / (k + 3)) := by
        conv => rhs; rw [Nat.mul_comm (k + 3), show k + 3 = (k + 2) + 1 by omega,
          Nat.mul_add, Nat.mul_one]
      omega
    have h3 : 2 ^ (n / (k + 3) * (k + 2)) + 1 ≤ 2 ^ n := by
      have h4 : 2 ^ (n / (k + 3) * (k + 2) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hmul
      rw [Nat.pow_succ] at h4
      have hpos : 1 ≤ 2 ^ (n / (k + 3) * (k + 2)) := Nat.pow_pos (by omega)
      omega
    omega

/-! ### Core Monotonicity and Inclusion Theorems -/

/-- Monotonicity of `InDTIMEAdvice` in time and advice bounds. -/
theorem inDTIMEAdvice_mono {t₁ t₂ a₁ a₂ : Nat → Nat} {L : Word → Bool}
    (ht : ∀ n, t₁ n ≤ t₂ n) (ha : ∀ n, a₁ n ≤ a₂ n) (h : InDTIMEAdvice t₁ a₁ L) :
    InDTIMEAdvice t₂ a₂ L := by
  rcases h with ⟨p, adv, hadv, heval⟩
  exact ⟨p, adv, fun n => Nat.le_trans (hadv n) (ha n),
    fun x => evalProg_mono (ht x.length) (Nat.le_refl 0) (heval x)⟩

/-- Monotonicity of `InDTIME` in the time bound. -/
theorem inDTIME_mono {t₁ t₂ : Nat → Nat} {L : Word → Bool}
    (ht : ∀ n, t₁ n ≤ t₂ n) (h : InDTIME t₁ L) : InDTIME t₂ L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun x => evalProg_mono (ht x.length) (Nat.le_refl 0) (hp x)⟩

/-- Uniform `DTIME(t)` embeds into `DTIME(t) / a` for any advice bound `a`. -/
theorem inDTIME_implies_inDTIMEAdvice {t a : Nat → Nat} {L : Word → Bool}
    (h : InDTIME t L) : InDTIMEAdvice t a L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun _ => [], fun _ => by simp, hp⟩

/-- `InE ⊆ InEXP`: linear-exponential deterministic time lies inside `EXP`. -/
theorem inE_implies_inEXP {L : Word → Bool} (h : InE L) : InEXP L := by
  rcases h with ⟨c, hp⟩
  refine ⟨c + 2, inDTIME_mono (fun n => Nat.pow_le_pow_right (by omega) ?_) hp⟩
  simpa using mul_pow_le_shiftedPow c 1 n

/-- `InEXP ⊆ InNEXP`: every deterministic exponential language is in `NEXP`. -/
theorem inEXP_implies_inNEXP {L : Word → Bool} (h : InEXP L) : InNEXP L := by
  rcases h with ⟨k, p, hp⟩
  refine ⟨k + 1, .maskTapes false false p, fun x => ?_⟩
  have hle : 2 ^ ((x.length + 2) ^ k) ≤ 2 ^ ((x.length + 2) ^ (k + 1)) - 1 := by
    have hpow : (x.length + 2) ^ k + 1 ≤ (x.length + 2) ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hpos : 1 ≤ (x.length + 2) ^ k := Nat.pow_pos (by omega)
      have hmul : (x.length + 2) ^ k * 2 ≤ (x.length + 2) ^ k * (x.length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : 2 ^ ((x.length + 2) ^ k + 1) ≤ 2 ^ ((x.length + 2) ^ (k + 1)) :=
      Nat.pow_le_pow_right (by omega) hpow
    rw [Nat.pow_succ] at h2
    have hpos : 1 ≤ 2 ^ ((x.length + 2) ^ k) := Nat.pow_pos (by omega)
    omega
  have hev : ∀ w, evalProg emptyOracle (.maskTapes false false p) x w [] []
      (2 ^ ((x.length + 2) ^ (k + 1))) 0 = some (L x) := by
    intro w
    have hne : 2 ^ ((x.length + 2) ^ (k + 1)) ≠ 0 := by
      have : 0 < 2 ^ ((x.length + 2) ^ (k + 1)) := Nat.pow_pos (by omega); omega
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    exact evalProg_mono hle (Nat.le_refl 0) (hp x)
  exact ⟨fun hL => ⟨[], by simp, by rw [hev [], hL]⟩,
    fun ⟨w, _, hw⟩ => by rw [hev w] at hw; exact Option.some.inj hw⟩

/-- `InEXP ⊆ InBPEXP`: deterministic exponential time embeds into `BPEXP`. -/
theorem inEXP_implies_inBPEXP {L : Word → Bool} (h : InEXP L) : InBPEXP L := by
  rcases h with ⟨k, p, hp⟩
  refine ⟨k + 1, .maskTapes false false p, fun x => ?_⟩
  let m := 2 ^ ((x.length + 2) ^ (k + 1))
  have hle : 2 ^ ((x.length + 2) ^ k) ≤ m - 1 := by
    have hpow : (x.length + 2) ^ k + 1 ≤ (x.length + 2) ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hpos : 1 ≤ (x.length + 2) ^ k := Nat.pow_pos (by omega)
      have hmul : (x.length + 2) ^ k * 2 ≤ (x.length + 2) ^ k * (x.length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : 2 ^ ((x.length + 2) ^ k + 1) ≤ 2 ^ ((x.length + 2) ^ (k + 1)) :=
      Nat.pow_le_pow_right (by omega) hpow
    rw [Nat.pow_succ] at h2
    have hpos : 1 ≤ 2 ^ ((x.length + 2) ^ k) := Nat.pow_pos (by omega)
    dsimp only [m]; omega
  have hne : m ≠ 0 := by have : 0 < m := Nat.pow_pos (by omega); omega
  have hev : ∀ r, evalProg emptyOracle (.maskTapes false false p) x [] r [] m 0 = some (L x) := by
    intro r
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    exact evalProg_mono hle (Nat.le_refl 0) (hp x)
  constructor
  · intro hL
    have hflt : ((wordsOfLen m).filter fun r =>
        evalProg emptyOracle (.maskTapes false false p) x [] r [] m 0 == some true) =
        wordsOfLen m :=
      List.filter_eq_self.mpr (fun r _ => by simp [hev r, hL])
    dsimp only [m] at hflt ⊢; rw [hflt, wordsOfLen_length]; omega
  · intro hL
    have hflt : ((wordsOfLen m).filter fun r =>
        evalProg emptyOracle (.maskTapes false false p) x [] r [] m 0 == some true) = [] :=
      List.filter_eq_nil_iff.mpr (fun r _ => by simp [hev r, hL])
    dsimp only [m] at hflt ⊢; rw [hflt]; simp

/-- `InNEXP ⊆ InMAEXP`: nondeterministic exponential time embeds into `MAEXP` via `capClock`. -/
theorem inNEXP_implies_inMAEXP {L : Word → Bool} (h : InNEXP L) : InMAEXP L := by
  rcases h with ⟨k, p, hp⟩
  refine ⟨k + 1, .maskTapes true false (.capClock (.expPow k) p), fun x => ?_⟩
  let m := 2 ^ ((x.length + 2) ^ (k + 1))
  let t0 := 2 ^ ((x.length + 2) ^ k)
  have hlt_m : t0 + 2 ≤ m := by
    have hpow : (x.length + 2) ^ k + 1 ≤ (x.length + 2) ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hpos : 1 ≤ (x.length + 2) ^ k := Nat.pow_pos (by omega)
      have hmul : (x.length + 2) ^ k * 2 ≤ (x.length + 2) ^ k * (x.length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h2 : 2 ^ ((x.length + 2) ^ k + 1) ≤ 2 ^ ((x.length + 2) ^ (k + 1)) :=
      Nat.pow_le_pow_right (by omega) hpow
    rw [Nat.pow_succ] at h2
    have hpos : 2 ≤ t0 := by
      have h1 : 1 ≤ (x.length + 2) ^ k := Nat.pow_pos (by omega)
      have h2' : 2 ^ 1 ≤ 2 ^ ((x.length + 2) ^ k) := Nat.pow_le_pow_right (by omega) h1
      simpa [t0] using h2'
    dsimp only [m, t0]; omega
  have hev : ∀ w r, evalProg emptyOracle (.maskTapes true false (.capClock (.expPow k) p))
      x w r [] m 0 =
      if w.length ≤ t0 then evalProg emptyOracle p x w [] [] t0 0 else some false := by
    intro w r
    have ht0_pos : 0 < t0 := Nat.pow_pos (by omega)
    have hne : m ≠ 0 := by dsimp only [m, t0] at hlt_m ht0_pos ⊢; omega
    have hne1 : m - 1 ≠ 0 := by dsimp only [m, t0] at hlt_m ht0_pos ⊢; omega
    have hclk : t0 + 1 ≤ m - 1 := by dsimp only [m, t0] at hlt_m ht0_pos ⊢; omega
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    conv => lhs; unfold evalCore
    dsimp only [evalTimeSpec]
    simp only [hne1, ↓reduceDIte, show 2 ^ ((x.length + 2) ^ k) + 1 ≤ m - 1 from hclk]
    by_cases hw : w.length ≤ t0 <;> simp [t0, hw]
  constructor
  · intro hL
    rcases (hp x).mp hL with ⟨w, hw, hacc⟩
    dsimp only at hw
    have hw_m : w.length ≤ m := by dsimp only [m, t0] at hlt_m ⊢; omega
    refine ⟨w, hw_m, ?_⟩
    have hflt : ((wordsOfLen m).filter fun r =>
        evalProg emptyOracle (.maskTapes true false (.capClock (.expPow k) p)) x w r [] m 0 ==
          some true) = wordsOfLen m :=
      List.filter_eq_self.mpr (fun r _ => by rw [hev w r]; simp [t0, hw, hacc])
    dsimp only [m] at hflt ⊢; rw [hflt, wordsOfLen_length]; omega
  · intro hL w _
    have hfalse : ∀ r, evalProg emptyOracle (.maskTapes true false (.capClock (.expPow k) p))
        x w r [] m 0 ≠ some true := by
      intro r heq
      rw [hev w r] at heq
      split at heq
      · rename_i hw
        have htrue := (hp x).mpr ⟨w, hw, heq⟩
        rw [hL] at htrue; cases htrue
      · cases heq
    have hflt : ((wordsOfLen m).filter fun r =>
        evalProg emptyOracle (.maskTapes true false (.capClock (.expPow k) p)) x w r [] m 0 ==
          some true) = [] :=
      List.filter_eq_nil_iff.mpr (fun r _ => by simp [hfalse r])
    dsimp only [m] at hflt ⊢; rw [hflt]; simp

/-- `InEXP ⊆ InMAEXP`: deterministic exponential time embeds into `MAEXP`. -/
theorem inEXP_implies_inMAEXP {L : Word → Bool} (h : InEXP L) : InMAEXP L :=
  inNEXP_implies_inMAEXP (inEXP_implies_inNEXP h)

/-- `InNTIMEAdvice (evalTimeSpec tSpec) a ⊆ InDTIMEAdvice (2^{2*t + 3}) a`: constructive
exponential deterministic simulation of nondeterministic time via `detSim .witness`. -/
theorem inNTIMEAdvice_subset_inDTIMEAdvice_exp (tSpec : TimeSpec) {a : Nat → Nat}
    {L : Word → Bool} (h : InNTIMEAdvice (evalTimeSpec tSpec) a L) :
    InDTIMEAdvice (fun n => 2 ^ (2 * evalTimeSpec tSpec n + 3)) a L := by
  rcases h with ⟨p, adv, hadv, hL⟩
  refine ⟨.detSim .witness p tSpec, adv, hadv, fun x => ?_⟩
  have hne : 2 ^ (2 * evalTimeSpec tSpec x.length + 3) ≠ 0 := by
    have : 0 < 2 ^ (2 * evalTimeSpec tSpec x.length + 3) := Nat.pow_pos (by omega); omega
  have hcost := brute_cost_le_two_pow (evalTimeSpec tSpec x.length)
  dsimp only; unfold evalProg evalTrace; conv => lhs; unfold evalCore
  simp only [hne, ↓reduceDIte, hcost]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, hL x]
  constructor
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, (mem_wordsUpTo_iff _ w).mp hw, beq_iff_eq.mp hacc⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw, beq_iff_eq.mpr hacc⟩

/-- `InBPTIMEAdvice (evalTimeSpec tSpec) a ⊆ InDTIMEAdvice (2^{2*t + 3}) a`: constructive
deterministic simulation of bounded-error probabilistic time via `detSim .bpp`. -/
theorem inBPTIMEAdvice_subset_inDTIMEAdvice_exp (tSpec : TimeSpec) {a : Nat → Nat}
    {L : Word → Bool} (h : InBPTIMEAdvice (evalTimeSpec tSpec) a L) :
    InDTIMEAdvice (fun n => 2 ^ (2 * evalTimeSpec tSpec n + 3)) a L := by
  rcases h with ⟨p, adv, hadv, hL⟩
  refine ⟨.detSim .bpp p tSpec, adv, hadv, fun x => ?_⟩
  have hne : 2 ^ (2 * evalTimeSpec tSpec x.length + 3) ≠ 0 := by
    have : 0 < 2 ^ (2 * evalTimeSpec tSpec x.length + 3) := Nat.pow_pos (by omega); omega
  have hcost := brute_cost_le_two_pow (evalTimeSpec tSpec x.length)
  dsimp only; unfold evalProg evalTrace; conv => lhs; unfold evalCore
  simp only [hne, ↓reduceDIte, hcost]
  congr 1
  have ⟨hT, hF⟩ := hL x
  cases hLx : L x
  · have hle := hF hLx
    unfold evalProg evalTrace emptyOracle at hle
    have hpos : 0 < 2 ^ evalTimeSpec tSpec x.length := Nat.pow_pos (by omega)
    simp only [decide_eq_false_iff_not]; omega
  · have hge := hT hLx
    unfold evalProg evalTrace emptyOracle at hge
    simp only [decide_eq_true_eq]; exact hge

/-- `InMATIMEAdvice (evalTimeSpec tSpec) a ⊆ InDTIMEAdvice (2^{3*t + 4}) a`: constructive
deterministic simulation of Merlin–Arthur time via `detSim .ma`. -/
theorem inMATIMEAdvice_subset_inDTIMEAdvice_exp (tSpec : TimeSpec) {a : Nat → Nat}
    {L : Word → Bool} (h : InMATIMEAdvice (evalTimeSpec tSpec) a L) :
    InDTIMEAdvice (fun n => 2 ^ (3 * evalTimeSpec tSpec n + 4)) a L := by
  rcases h with ⟨p, adv, hadv, hL⟩
  refine ⟨.detSim .ma p tSpec, adv, hadv, fun x => ?_⟩
  have hne : 2 ^ (3 * evalTimeSpec tSpec x.length + 4) ≠ 0 := by
    have : 0 < 2 ^ (3 * evalTimeSpec tSpec x.length + 4) := Nat.pow_pos (by omega); omega
  have hcost := bruteMA_cost_le_two_pow (evalTimeSpec tSpec x.length)
  dsimp only; unfold evalProg evalTrace; conv => lhs; unfold evalCore
  simp only [hne, ↓reduceDIte, hcost]
  congr 1
  have ⟨hT, hF⟩ := hL x
  cases hLx : L x
  · simp only [List.any_eq_false, decide_eq_true_eq, Nat.not_le]
    intro w hw
    have hle := hF hLx w ((mem_wordsUpTo_iff (evalTimeSpec tSpec x.length) w).mp hw)
    unfold evalProg evalTrace emptyOracle at hle
    have hpos : 0 < 2 ^ evalTimeSpec tSpec x.length := Nat.pow_pos (by omega)
    omega
  · simp only [List.any_eq_true, decide_eq_true_eq]
    rcases hT hLx with ⟨w, hw, hcnt⟩
    unfold evalProg evalTrace emptyOracle at hcnt
    exact ⟨w, (mem_wordsUpTo_iff (evalTimeSpec tSpec x.length) w).mpr hw, hcnt⟩

/-- `NP / a ⊆ NE / a`: every nondeterministic polynomial-time advice language lies in `NE / a`. -/
theorem inNPAdvice_subset_inNEAdvice {a : Nat → Nat} {L : Word → Bool}
    (h : InNPAdvice a L) : InNEAdvice a L := by
  rcases h with ⟨c, d, p, adv, hadv, hL⟩
  refine ⟨c + d + 2, .capClock (.poly c d) p, adv, hadv, fun x => ?_⟩
  have hle : c * (x.length + 1) ^ d + 1 ≤ 2 ^ ((c + d + 2) * (x.length + 2)) :=
    poly_succ_le_two_pow_linear c d x.length
  have hne : 2 ^ ((c + d + 2) * (x.length + 2)) ≠ 0 := by omega
  have hev : ∀ w, evalProg emptyOracle (.capClock (.poly c d) p) x w [] (adv x.length)
        (2 ^ ((c + d + 2) * (x.length + 2))) 0 =
      if w.length ≤ c * (x.length + 1) ^ d then
        evalProg emptyOracle p x w [] (adv x.length) (c * (x.length + 1) ^ d) 0
      else some false := by
    intro w
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, evalTimeSpec, hle]
    by_cases hw : w.length ≤ c * (x.length + 1) ^ d <;> simp [hw]
  rw [hL x]
  dsimp only
  constructor
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, Nat.le_trans hw (by omega), by rw [hev w]; simp [hw, hacc]⟩
  · rintro ⟨w, _, hacc⟩
    rw [hev w] at hacc
    split at hacc
    · rename_i hw; exact ⟨w, hw, hacc⟩
    · cases hacc

/-! ## Section 4: Hierarchies, Universal `E`/`NE`, Advice-to-Input Padding, and Theorem 4 -/

/-- Explicit deterministic advice-diagonalization language against `DTIME(tSpec) / aSpec`. -/
def dtimeAdviceDiagLang (tSpec aSpec : TimeSpec) (x : Word) : Bool :=
  let n := x.length
  let e := diagCode n
  let L := evalTimeSpec tSpec n
  let a := evalTimeSpec aSpec n
  if a + 1 ≤ 2 ^ n then
    let idx := idxOfWord x
    if idx ≤ a then
      let tbl : Word → Nat → Bool := fun adv' i =>
        evalProg emptyOracle (decodeProg e) (wordOfIdx n i) [] [] adv' L 0 == some true
      avoidingVec tbl a idx
    else false
  else false

/-- `dtimeAdviceDiagLang (.expPow k) (.shiftedPow k)` lies in `InDTIME (2^{(n+2)^{k+2}})`
for every `k ≥ 1`. -/
theorem dtimeAdviceDiagLang_in_dtime (k : Nat) (hk : 1 ≤ k) :
    InDTIME (fun n => 2 ^ ((n + 2) ^ (k + 2)))
      (dtimeAdviceDiagLang (.expPow k) (.shiftedPow k)) := by
  let L := dtimeAdviceDiagLang (.expPow k) (.shiftedPow k)
  refine ⟨.patchFinite 6 (finitePatchTable L 6) (.dtimeAdviceDiag (.expPow k) (.shiftedPow k)),
    fun x => ?_⟩
  dsimp only
  have hne : 2 ^ ((x.length + 2) ^ (k + 2)) ≠ 0 := by
    have : 0 < 2 ^ ((x.length + 2) ^ (k + 2)) := Nat.pow_pos (by omega); omega
  by_cases hlt : x.length < 6
  · have htbl : (finitePatchTable L 6).length + 1 ≤ 2 ^ ((x.length + 2) ^ (k + 2)) := by
      have hlen : (finitePatchTable L 6).length = (wordsUpTo 5).length := by simp [finitePatchTable]
      have hwu : (wordsUpTo 5).length < 2 ^ 6 := wordsUpTo_length_lt 5
      have hexp : 6 ≤ (x.length + 2) ^ (k + 2) := by
        have h1 : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (k + 2) ≤ (x.length + 2) ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
        omega
      have hf6 : 2 ^ 6 ≤ 2 ^ ((x.length + 2) ^ (k + 2)) := Nat.pow_le_pow_right (by omega) hexp
      omega
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, hlt, ↓reduceIte, htbl, lookupTable_finitePatchTable L 6 hlt]
    rfl
  · have hcost : 2 ^ ((x.length + 2) ^ k + 1) * ((x.length + 2) ^ k + 1) *
        (2 ^ ((x.length + 2) ^ k) + 1) + x.length + 1 ≤ 2 ^ ((x.length + 2) ^ (k + 2)) - 1 := by
      let a := (x.length + 2) ^ k
      have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.le_of_lt (lt_two_pow_self (a + 1))
      have h2 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
        rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := a) (by omega); omega
      have hprod : 2 ^ (a + 1) * (a + 1) * (2 ^ a + 1) ≤ 2 ^ (3 * a + 3) := by
        calc
          2 ^ (a + 1) * (a + 1) * (2 ^ a + 1)
              ≤ 2 ^ (a + 1) * 2 ^ (a + 1) * 2 ^ (a + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 2 ^ ((a + 1) + (a + 1) + (a + 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
          _ = 2 ^ (3 * a + 3) := by congr 1; omega
      have hxa : x.length + 2 ≤ a := by
        dsimp only [a]
        have : (x.length + 2) ^ 1 ≤ (x.length + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
        simpa using this
      have hxle : x.length + 2 ≤ 2 ^ (3 * a + 3) :=
        Nat.le_trans (Nat.le_of_lt (lt_two_pow_self _))
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hexp : 3 * a + 4 ≤ (x.length + 2) ^ (k + 2) := by
        have hpos : 1 ≤ a := Nat.pow_pos (by omega)
        have hpow1 : a * 8 ≤ (x.length + 2) ^ (k + 1) := by
          rw [Nat.pow_succ]; exact Nat.mul_le_mul_left a (by omega)
        have hpow2 : (x.length + 2) ^ (k + 1) ≤ (x.length + 2) ^ (k + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hstep : 2 ^ (3 * a + 3) + 2 ^ (3 * a + 3) ≤ 2 ^ ((x.length + 2) ^ (k + 2)) := by
        have h4 : 2 ^ (3 * a + 4) ≤ 2 ^ ((x.length + 2) ^ (k + 2)) :=
          Nat.pow_le_pow_right (by omega) hexp
        rw [Nat.pow_succ] at h4; omega
      dsimp only [a] at hprod hxle hstep; omega
    have hne1 : 2 ^ ((x.length + 2) ^ (k + 2)) - 1 ≠ 0 := by omega
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, hlt, ↓reduceIte]
    conv => lhs; unfold evalCore
    simp only [hne1, ↓reduceDIte, evalTimeSpec, hcost]
    unfold dtimeAdviceDiagLang
    dsimp only [evalTimeSpec]
    by_cases h1 : (x.length + 2) ^ k + 1 ≤ 2 ^ x.length
    · by_cases h2 : idxOfWord x ≤ (x.length + 2) ^ k
      · simp [h1, h2, evalProg, evalTrace, emptyOracle]
      · simp [h1, h2]
    · simp [h1]

/-- `dtimeAdviceDiagLang (.expPow k) (.shiftedPow k)` is outside
`InDTIMEAdvice (2^{(n+2)^k}) ((n+2)^k)` for every `k : Nat`. -/
theorem dtimeAdviceDiagLang_not_in_dtimeAdvice (k : Nat) :
    ¬ InDTIMEAdvice (fun n => 2 ^ ((n + 2) ^ k)) (fun n => (n + 2) ^ k)
        (dtimeAdviceDiagLang (.expPow k) (.shiftedPow k)) := by
  rintro ⟨p, adv, hadv, heval⟩
  rcases exists_shiftedPow_lt_two_pow k with ⟨N₀, hN₀⟩
  rcases exists_diagCode_eq_ge (encodeProg p) N₀ with ⟨n, hn, hcode⟩
  have hdom : (n + 2) ^ k + 1 ≤ 2 ^ n := hN₀ n hn
  let tbl : Word → Nat → Bool := fun adv' i =>
    evalProg emptyOracle (decodeProg (diagCode n)) (wordOfIdx n i) [] [] adv'
      (2 ^ ((n + 2) ^ k)) 0 == some true
  rcases avoidingVec_spec tbl ((n + 2) ^ k) (adv n) (hadv n) with ⟨i, hi, hne⟩
  let x := wordOfIdx n i
  have hxlen : x.length = n := wordOfIdx_length n i
  have hilt : i < 2 ^ n := by omega
  have hidx : idxOfWord x = i := idxOfWord_wordOfIdx n i hilt
  have hL : dtimeAdviceDiagLang (.expPow k) (.shiftedPow k) x = avoidingVec tbl ((n + 2) ^ k) i := by
    unfold dtimeAdviceDiagLang
    simp only [hxlen, evalTimeSpec, hdom, ↓reduceIte, hidx, hi]
    rfl
  have hp_eq : tbl (adv n) i = dtimeAdviceDiagLang (.expPow k) (.shiftedPow k) x := by
    dsimp only [tbl]
    rw [hcode, decodeProg_encodeProg]
    have hxev := heval x
    rw [hxlen] at hxev
    rw [hxev]
    cases dtimeAdviceDiagLang (.expPow k) (.shiftedPow k) x <;> rfl
  rw [hL] at hp_eq
  exact hne hp_eq.symm

/-- **BFS09 Lemma 2 (Deterministic Time Hierarchy with Advice):** For every `k ≥ 1`, there
exists a uniform deterministic language in `DTIME(2^{(n+2)^{k+2}})` outside
`DTIME(2^{(n+2)^k}) / (n+2)^k`. -/
theorem bfs09_dtime_advice_hierarchy (k : Nat) (hk : 1 ≤ k) :
    ∃ L : Word → Bool,
      InDTIME (fun n => 2 ^ ((n + 2) ^ (k + 2))) L ∧
      ¬ InDTIMEAdvice (fun n => 2 ^ ((n + 2) ^ k)) (fun n => (n + 2) ^ k) L :=
  ⟨dtimeAdviceDiagLang (.expPow k) (.shiftedPow k),
    dtimeAdviceDiagLang_in_dtime k hk, dtimeAdviceDiagLang_not_in_dtimeAdvice k⟩

/-- Corollary: `EXP ⊄ P / n^c` for every constant `c : Nat`. -/
theorem bfs09_exp_not_in_p_poly_advice (c : Nat) :
    ∃ L : Word → Bool, InEXP L ∧ ¬ InPAdvice (fun n => n ^ c) L := by
  exact Classical.byContradiction fun h => by
    have hall : ∀ L : Word → Bool, InEXP L → InPAdvice (fun n => n ^ c) L :=
      fun L hL => Classical.byContradiction fun hnot => h ⟨L, hL, hnot⟩
    let k := c + 2
    have hk : 1 ≤ k := by omega
    let L := dtimeAdviceDiagLang (.expPow k) (.shiftedPow k)
    have hEXP : InEXP L := ⟨k + 2, dtimeAdviceDiagLang_in_dtime k hk⟩
    rcases hall L hEXP with ⟨c₀, d₀, p, adv, hadv, heval⟩
    rcases exists_shiftedPow_lt_two_pow k with ⟨N₀, hN₀⟩
    let N₁ := max N₀ (c₀ + d₀ + 2)
    rcases exists_diagCode_eq_ge (encodeProg p) N₁ with ⟨n, hn, hcode⟩
    have hn0 : N₀ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn1 : c₀ + d₀ + 2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hdom : (n + 2) ^ k + 1 ≤ 2 ^ n := hN₀ n hn0
    have htime : c₀ * (n + 1) ^ d₀ ≤ 2 ^ ((n + 2) ^ k) := by
      have h1 := poly_succ_le_two_pow_linear c₀ d₀ n
      have h2 : (c₀ + d₀ + 2) * (n + 2) ≤ (n + 2) ^ k := by
        have hsq : (n + 2) * (n + 2) = (n + 2) ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
        have hmul : (c₀ + d₀ + 2) * (n + 2) ≤ (n + 2) * (n + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have hpow : (n + 2) ^ 2 ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact Nat.le_trans (by omega) (Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) h2))
    have hadv_le : (adv n).length ≤ (n + 2) ^ k := by
      have h1 : n ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
      have h2 : (n + 2) ^ c ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (hadv n) (Nat.le_trans h1 h2)
    let tbl : Word → Nat → Bool := fun adv' i =>
      evalProg emptyOracle (decodeProg (diagCode n)) (wordOfIdx n i) [] [] adv'
        (2 ^ ((n + 2) ^ k)) 0 == some true
    rcases avoidingVec_spec tbl ((n + 2) ^ k) (adv n) hadv_le with ⟨i, hi, hne⟩
    let x := wordOfIdx n i
    have hxlen : x.length = n := wordOfIdx_length n i
    have hidx : idxOfWord x = i := idxOfWord_wordOfIdx n i (by omega)
    have hLx : L x = avoidingVec tbl ((n + 2) ^ k) i := by
      dsimp only [L]; unfold dtimeAdviceDiagLang
      simp only [hxlen, evalTimeSpec, hdom, ↓reduceIte, hidx, hi]; rfl
    have hp_eq : tbl (adv n) i = L x := by
      dsimp only [tbl]
      rw [hcode, decodeProg_encodeProg]
      have hxev := heval x
      rw [hxlen] at hxev
      have hmono := evalProg_mono htime (Nat.le_refl 0) hxev
      rw [hmono]; cases L x <;> rfl
    rw [hLx] at hp_eq
    exact hne hp_eq.symm

/-- Explicit non-vacuity of polynomial/power-bounded `InNTIMEAdvice`: for every `k ≥ 1`,
there exists a language in `EXP` outside `NTIME((n+2)^k) / (n+2)^k`. -/
theorem exists_inEXP_not_inNTIMEAdvice_pow (k : Nat) (hk : 1 ≤ k) :
    ∃ L : Word → Bool, InEXP L ∧
      ¬ InNTIMEAdvice (fun n => (n + 2) ^ k) (fun n => (n + 2) ^ k) L := by
  rcases bfs09_dtime_advice_hierarchy (k + 2) (by omega) with ⟨L, hD, hnot⟩
  refine ⟨L, ⟨k + 4, hD⟩, fun hN => hnot ?_⟩
  have hsim := inNTIMEAdvice_subset_inDTIMEAdvice_exp (.shiftedPow k) hN
  refine inDTIMEAdvice_mono (fun n => ?_) (fun n => Nat.pow_le_pow_right (by omega) (by omega)) hsim
  dsimp only [evalTimeSpec]
  refine Nat.pow_le_pow_right (by omega) ?_
  have h2 : 2 ≤ (n + 2) ^ k := by
    have h1 : (n + 2) ^ 1 ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.pow_one] at h1; omega
  have hpow1 : (n + 2) ^ k * 2 ≤ (n + 2) ^ (k + 1) := by
    rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpow2 : (n + 2) ^ (k + 1) * 2 ≤ (n + 2) ^ (k + 2) := by
    rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Concrete Zak (1983) delayed-diagonalization language separating `NTIME(2^{n+2})` from
`NTIME(2^{(n+2)^2})`. -/
def zakDiagLang (x : Word) : Bool :=
  let m := x.length
  if x.all id then
    match findZakBlock m with
    | none => false
    | some e =>
      let a := zakStart e
      let b := zakEnd e
      if m < b then
        let clk := 2 ^ (m + 3)
        (wordsUpTo clk).any fun w =>
          evalProg emptyOracle (decodeProg e) (List.replicate (m + 1) true) w [] [] clk 0 ==
            some true
      else
        let clk := 2 ^ (a + 2)
        !((wordsUpTo clk).any fun w =>
          evalProg emptyOracle (decodeProg e) (List.replicate a true) w [] [] clk 0 ==
            some true)
  else false

/-- `zakDiagLang` belongs to `InNTIME (fun n => 2 ^ ((n + 2) ^ 2))`. -/
theorem zakDiagLang_in_ntime :
    InNTIME (fun n => 2 ^ ((n + 2) ^ 2)) zakDiagLang := by
  refine ⟨.zakDiag (.expPow 1) (.expPow 2), fun x => ?_⟩
  dsimp only
  have hne : 2 ^ ((x.length + 2) ^ 2) ≠ 0 := by
    have : 0 < 2 ^ ((x.length + 2) ^ 2) := Nat.pow_pos (by omega); omega
  unfold zakDiagLang
  by_cases hall : x.all id = true
  · simp only [hall, ↓reduceIte]
    cases hblk : findZakBlock x.length with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨w, _, hev⟩
      unfold evalProg evalTrace at hev; conv at hev => lhs; unfold evalCore
      simp [hall, hblk] at hev
    | some e =>
      have hge4 : 4 ≤ x.length := by
        unfold findZakBlock at hblk
        have hp := List.find?_some hblk
        simp only [decide_eq_true_eq] at hp
        have := (zakStart_bounds e).2; omega
      by_cases hlt : x.length < zakEnd e
      · simp only [hlt, ↓reduceIte]
        have hclk : 2 ^ (x.length + 1 + 2) + x.length + 2 ≤ 2 ^ ((x.length + 2) ^ 2) := by
          have hexp : x.length + 4 ≤ (x.length + 2) ^ 2 := by
            rw [Nat.pow_succ, Nat.pow_one]
            have : (x.length + 2) * 6 ≤ (x.length + 2) * (x.length + 2) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          have h2 : 2 ^ (x.length + 4) ≤ 2 ^ ((x.length + 2) ^ 2) :=
            Nat.pow_le_pow_right (by omega) hexp
          have hm : x.length + 2 ≤ 2 ^ (x.length + 3) :=
            Nat.le_trans (Nat.le_of_lt (lt_two_pow_self _))
              (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.pow_succ] at h2
          have : x.length + 1 + 2 = x.length + 3 := by omega
          rw [this]; omega
        have hev : ∀ w, evalProg emptyOracle (.zakDiag (.expPow 1) (.expPow 2)) x w [] []
              (2 ^ ((x.length + 2) ^ 2)) 0 =
            if w.length ≤ 2 ^ (x.length + 3) then
              evalProg emptyOracle (decodeProg e) (List.replicate (x.length + 1) true) w [] []
                (2 ^ (x.length + 3)) 0
            else some false := by
          intro w
          unfold evalProg evalTrace; conv => lhs; unfold evalCore
          simp only [hne, ↓reduceDIte, hall, ↓reduceIte, hblk, hlt, evalTimeSpec, Nat.pow_one, hclk]
          have heq3 : x.length + 1 + 2 = x.length + 3 := by omega
          rw [heq3]; split <;> rfl
        rw [List.any_eq_true]
        constructor
        · rintro ⟨w, hw, hacc⟩
          have hw' : w.length ≤ 2 ^ (x.length + 3) := (mem_wordsUpTo_iff _ w).mp hw
          have h3 : 2 ^ (x.length + 3) ≤ 2 ^ ((x.length + 2) ^ 2) := by
            have : x.length + 1 + 2 = x.length + 3 := by omega
            rw [this] at hclk; omega
          refine ⟨w, Nat.le_trans hw' h3, ?_⟩
          rw [hev w]; simp [hw', beq_iff_eq.mp hacc]
        · rintro ⟨w, _, hacc⟩
          rw [hev w] at hacc
          split at hacc
          · rename_i hw'
            exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw', beq_iff_eq.mpr hacc⟩
          · cases hacc
      · simp only [hlt, ↓reduceIte]
        have hmeq : x.length = zakEnd e := by
          unfold findZakBlock at hblk
          have hp := List.find?_some hblk; simp only [decide_eq_true_eq] at hp; omega
        have ha4 : 4 ≤ zakStart e := (zakStart_bounds e).2
        have hcost : 2 ^ (2 ^ (zakStart e + 2) + 1) * (2 ^ (zakStart e + 2) + 1) +
            x.length + 2 ≤ 2 ^ ((x.length + 2) ^ 2) := by
          have hb := brute_cost_le_two_pow (2 ^ (zakStart e + 2))
          have hpow1 : 2 * 2 ^ (zakStart e + 2) + 3 = 2 ^ (zakStart e + 3) + 3 := by
            conv => rhs; rw [show zakStart e + 3 = (zakStart e + 2) + 1 by omega, Nat.pow_succ]
            omega
          rw [hpow1] at hb
          have hm_ge : 2 ^ (zakStart e + 3) + 4 ≤ x.length := by
            have h4 : 2 ^ 2 ≤ 2 ^ (zakStart e + 3) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [hmeq]; unfold zakEnd
            conv => rhs; rw [show zakStart e + 4 = (zakStart e + 3) + 1 by omega, Nat.pow_succ]
            omega
          have hm_le : x.length + 2 ≤ 2 ^ (2 ^ (zakStart e + 3) + 3) := by
            have h1 : x.length + 2 ≤ 2 ^ (zakStart e + 5) := by
              rw [hmeq]; unfold zakEnd
              conv => rhs; rw [show zakStart e + 5 = (zakStart e + 4) + 1 by omega, Nat.pow_succ]
              have : zakStart e + 4 ≤ 2 ^ (zakStart e + 4) :=
                Nat.le_of_lt (lt_two_pow_self _)
              omega
            refine Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) ?_)
            have : zakStart e + 5 ≤ 2 ^ (zakStart e + 3) := by
              have hge16 : 2 ^ 4 ≤ 2 ^ (zakStart e + 3) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hlt' : zakStart e + 2 < 2 ^ (zakStart e + 2) := lt_two_pow_self _
              rw [show zakStart e + 3 = (zakStart e + 2) + 1 by omega, Nat.pow_succ]
              rw [show zakStart e + 3 = (zakStart e + 2) + 1 by omega, Nat.pow_succ] at hge16
              omega
            omega
          have hexp : 2 ^ (zakStart e + 3) + 4 ≤ (x.length + 2) ^ 2 := by
            have hsq : x.length ≤ (x.length + 2) ^ 2 := by
              rw [Nat.pow_succ, Nat.pow_one]
              have := Nat.le_mul_of_pos_right (x.length + 2) (show 0 < x.length + 2 by omega); omega
            omega
          have h2 : 2 ^ (2 ^ (zakStart e + 3) + 4) ≤ 2 ^ ((x.length + 2) ^ 2) :=
            Nat.pow_le_pow_right (by omega) hexp
          rw [show 2 ^ (zakStart e + 3) + 4 = (2 ^ (zakStart e + 3) + 3) + 1 by omega,
            Nat.pow_succ] at h2
          omega
        have hev : ∀ w, evalProg emptyOracle (.zakDiag (.expPow 1) (.expPow 2)) x w [] []
              (2 ^ ((x.length + 2) ^ 2)) 0 =
            some (!((wordsUpTo (2 ^ (zakStart e + 2))).any fun w' =>
              evalProg emptyOracle (decodeProg e) (List.replicate (zakStart e) true) w' [] []
                (2 ^ (zakStart e + 2)) 0 == some true)) := by
          intro w
          unfold evalProg evalTrace; conv => lhs; unfold evalCore
          simp only [hne, ↓reduceDIte, hall, ↓reduceIte, hblk, hlt, evalTimeSpec, Nat.pow_one, hcost]
          rfl
        constructor
        · intro hT; exact ⟨[], by simp, by rw [hev [], hT]⟩
        · rintro ⟨w, _, hacc⟩; rw [hev w] at hacc; exact Option.some.inj hacc
  · simp only [hall, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨w, _, hev⟩
    unfold evalProg evalTrace at hev; conv at hev => lhs; unfold evalCore
    simp [hall] at hev

/-- `zakDiagLang` is outside `InNTIME (fun n => 2 ^ (n + 2))`. -/
theorem zakDiagLang_not_in_ntime :
    ¬ InNTIME (fun n => 2 ^ (n + 2)) zakDiagLang := by
  rintro ⟨p, hp⟩
  let e := encodeProg p
  let a := zakStart e
  let b := zakEnd e
  have hchain : ∀ d : Nat, d ≤ b - a →
      (zakDiagLang (List.replicate (a + d) true) = true ↔
        zakDiagLang (List.replicate a true) = true) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have hd' : d' ≤ b - a := by omega
      have hm_lt : a + d' < b := by have := zakStart_lt_zakEnd e; omega
      have hstep : zakDiagLang (List.replicate (a + d') true) = true ↔
          zakDiagLang (List.replicate (a + d' + 1) true) = true := by
        have hblk : findZakBlock (a + d') = some e :=
          findZakBlock_eq_some (by omega) (by omega)
        have hlen : (List.replicate (a + d') true).length = a + d' := List.length_replicate
        have hall : (List.replicate (a + d') true).all id = true := by simp
        have hL : zakDiagLang (List.replicate (a + d') true) = true ↔
            ∃ w : Word, w.length ≤ 2 ^ (a + d' + 3) ∧
              evalProg emptyOracle p (List.replicate (a + d' + 1) true) w [] []
                (2 ^ (a + d' + 3)) 0 = some true := by
          have hm_lt' : a + d' < zakEnd e := hm_lt
          unfold zakDiagLang
          simp only [hlen, hall, ↓reduceIte, hblk, hm_lt', List.any_eq_true, beq_iff_eq,
            e, decodeProg_encodeProg]
          constructor
          · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mp hw, hacc⟩
          · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw, hacc⟩
        have hp1 := hp (List.replicate (a + d' + 1) true)
        simp only [List.length_replicate, show a + d' + 1 + 2 = a + d' + 3 by omega] at hp1
        rw [hL, hp1]
      rw [show a + (d' + 1) = a + d' + 1 by omega, ← hstep, ih hd']
  have hab : a + (b - a) = b := by have := zakStart_lt_zakEnd e; omega
  have heq_end := hchain (b - a) (Nat.le_refl _)
  rw [hab] at heq_end
  have hblk_b : findZakBlock b = some e :=
    findZakBlock_eq_some (Nat.le_of_lt (zakStart_lt_zakEnd e)) (Nat.le_refl b)
  have hlen_b : (List.replicate b true).length = b := List.length_replicate
  have hall_b : (List.replicate b true).all id = true := by simp
  have hneg : zakDiagLang (List.replicate b true) = true ↔
      zakDiagLang (List.replicate a true) ≠ true := by
    have hnotlt : ¬ (b < zakEnd e) := by dsimp only [b]; omega
    conv => lhs; unfold zakDiagLang
    simp only [hlen_b, hall_b, ↓reduceIte, hblk_b, hnotlt,
      Bool.not_eq_true', List.any_eq_false, beq_iff_eq, e, decodeProg_encodeProg]
    rw [Ne, hp (List.replicate a true)]
    simp only [List.length_replicate]
    constructor
    · intro h ⟨w, hw, hacc⟩; exact h w ((mem_wordsUpTo_iff _ w).mpr hw) hacc
    · intro h w hw hacc; exact h ⟨w, (mem_wordsUpTo_iff _ w).mp hw, hacc⟩
  exact (hneg.mp (heq_end.mpr (by
    by_cases ha : zakDiagLang (List.replicate a true) = true
    · exact ha
    · exfalso; exact ha (heq_end.mp (hneg.mpr ha))))) (by
    by_cases ha : zakDiagLang (List.replicate a true) = true
    · exact ha
    · exfalso; exact ha (heq_end.mp (hneg.mpr ha)))

/-- **Zak's (1983) Concrete Nondeterministic Time Hierarchy Theorem:**
`NTIME(2^{n+2}) ⊊ NTIME(2^{(n+2)^2})` unconditionally over `BFS09Prog`. -/
theorem zak_ntime_hierarchy :
    ∃ L : Word → Bool,
      InNTIME (fun n => 2 ^ ((n + 2) ^ 2)) L ∧ ¬ InNTIME (fun n => 2 ^ (n + 2)) L :=
  ⟨zakDiagLang, zakDiagLang_in_ntime, zakDiagLang_not_in_ntime⟩

/-- Universal `E` language: accepts `pairNatWord e u` iff deterministic machine `decodeProg e`
accepts `u` within `2 ^ (|u| + 2)` steps. -/
def univELang (z : Word) : Bool :=
  match unpairNatWord z with
  | none => false
  | some (e, u) =>
    evalProg emptyOracle (decodeProg e) u [] [] [] (2 ^ (u.length + 2)) 0 == some true

/-- `univELang` belongs to `InEXP` (in fact `InDTIME (fun n => 2 ^ ((n + 2) ^ 2))`). -/
theorem univELang_in_EXP : InEXP univELang := by
  refine ⟨2, .univSim true (.expPow 1), fun z => ?_⟩
  dsimp only
  have hne : 2 ^ ((z.length + 2) ^ 2) ≠ 0 := by
    have : 0 < 2 ^ ((z.length + 2) ^ 2) := Nat.pow_pos (by omega); omega
  unfold univELang
  cases hup : unpairNatWord z with
  | none =>
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, hup]
  | some eu =>
    have hulen : eu.2.length < z.length := by have := unpairNatWord_length hup; omega
    have hclk : 2 ^ (eu.2.length + 2) + z.length + 1 ≤ 2 ^ ((z.length + 2) ^ 2) := by
      have h1 : 2 ^ (eu.2.length + 2) ≤ 2 ^ (z.length + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : z.length + 1 ≤ 2 ^ (z.length + 1) := Nat.le_of_lt (lt_two_pow_self _)
      have h3 : 2 ^ (z.length + 2) ≤ 2 ^ ((z.length + 2) ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.pow_succ] at h3; omega
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, hup, evalTimeSpec, Nat.pow_one, hclk, ↓reduceIte]
    rfl

/-- Universal `NE` language: accepts `pairNatWord e u` iff `decodeProg e` has a witness `w` of
length `≤ 2 ^ (|u| + 2)` accepted within `2 ^ (|u| + 2)` steps. -/
def univNELang (z : Word) : Bool :=
  match unpairNatWord z with
  | none => false
  | some (e, u) =>
    (wordsUpTo (2 ^ (u.length + 2))).any fun w =>
      evalProg emptyOracle (decodeProg e) u w [] [] (2 ^ (u.length + 2)) 0 == some true

/-- `univNELang` belongs to `InNEXP` (in fact `InNTIME (fun n => 2 ^ ((n + 2) ^ 2))`). -/
theorem univNELang_in_NEXP : InNEXP univNELang := by
  refine ⟨2, .univSim false (.expPow 1), fun z => ?_⟩
  dsimp only
  have hne : 2 ^ ((z.length + 2) ^ 2) ≠ 0 := by
    have : 0 < 2 ^ ((z.length + 2) ^ 2) := Nat.pow_pos (by omega); omega
  unfold univNELang
  cases hup : unpairNatWord z with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨w, _, hev⟩
    unfold evalProg evalTrace at hev; conv at hev => lhs; unfold evalCore
    simp [hup] at hev
  | some eu =>
    have hulen : eu.2.length < z.length := by have := unpairNatWord_length hup; omega
    have hclk : 2 ^ (eu.2.length + 2) + z.length + 1 ≤ 2 ^ ((z.length + 2) ^ 2) := by
      have h1 : 2 ^ (eu.2.length + 2) ≤ 2 ^ (z.length + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : z.length + 1 ≤ 2 ^ (z.length + 1) := Nat.le_of_lt (lt_two_pow_self _)
      have h3 : 2 ^ (z.length + 2) ≤ 2 ^ ((z.length + 2) ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        rw [Nat.pow_succ, Nat.pow_one]
        exact Nat.le_mul_of_pos_right _ (by omega)
      rw [Nat.pow_succ] at h3; omega
    have hev : ∀ w, evalProg emptyOracle (.univSim false (.expPow 1)) z w [] []
          (2 ^ ((z.length + 2) ^ 2)) 0 =
        if w.length ≤ 2 ^ (eu.2.length + 2) then
          evalProg emptyOracle (decodeProg eu.1) eu.2 w [] [] (2 ^ (eu.2.length + 2)) 0
        else some false := by
      intro w
      unfold evalProg evalTrace; conv => lhs; unfold evalCore
      simp only [hne, ↓reduceDIte, hup, evalTimeSpec, Nat.pow_one, hclk, Bool.false_eq_true,
        ↓reduceIte]
      split <;> rfl
    rw [List.any_eq_true]
    constructor
    · rintro ⟨w, hw, hacc⟩
      have hw' : w.length ≤ 2 ^ (eu.2.length + 2) := (mem_wordsUpTo_iff _ w).mp hw
      refine ⟨w, Nat.le_trans hw' (by omega), ?_⟩
      rw [hev w]; simp [hw', beq_iff_eq.mp hacc]
    · rintro ⟨w, _, hacc⟩
      rw [hev w] at hacc
      split at hacc
      · rename_i hw'; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw', beq_iff_eq.mpr hacc⟩
      · cases hacc

/-- **Linear-Time `NE`-Completeness of `univNELang` (Single-Scale Form):** If `univNELang` lies in
`InDTIMEAdvice (2^{C * (N + 2)^D}) ((N + 2)^A)` with `1 ≤ D`, then EVERY language
`L ∈ InNTIME (2^{n+2})` lies in `InDTIMEAdvice (2^{K * (n + 2)^D}) (K * (n + 2)^A)` for a
constant `K` depending only on `(L, C, D, A)`. -/
theorem inNTIME_exp1_reduces_to_univNE {C D A : Nat} (hD : 1 ≤ D)
    (huniv : InDTIMEAdvice (fun N => 2 ^ (C * (N + 2) ^ D)) (fun N => (N + 2) ^ A) univNELang)
    {L : Word → Bool} (hL : InNTIME (fun n => 2 ^ (n + 2)) L) :
    ∃ K : Nat, InDTIMEAdvice (fun n => 2 ^ (K * (n + 2) ^ D)) (fun n => K * (n + 2) ^ A) L := by
  rcases huniv with ⟨pU, advU, hadvU, hevU⟩
  rcases hL with ⟨pL, hpL⟩
  let e := encodeProg pL
  have hred : ∀ x : Word, univNELang (pairNatWord e x) = L x := by
    intro x
    apply Bool.eq_iff_iff.mpr
    unfold univNELang
    simp only [unpairNatWord_pairNatWord, List.any_eq_true, beq_iff_eq, e, decodeProg_encodeProg]
    rw [hpL x]
    constructor
    · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mp hw, hacc⟩
    · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw, hacc⟩
  let scale := e + 2
  refine ⟨(C + 1) * scale ^ D + scale ^ A + 4, .prependNat e pU,
    fun n => advU (e + 1 + n), fun n => ?_, fun x => ?_⟩
  · have h1 : (e + 1 + n + 2) ≤ scale * (n + 2) := by
      dsimp only [scale]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 : (e + 1 + n + 2) ^ A ≤ scale ^ A * (n + 2) ^ A := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 A
    have h3 : scale ^ A * (n + 2) ^ A ≤ ((C + 1) * scale ^ D + scale ^ A + 4) * (n + 2) ^ A :=
      Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (hadvU (e + 1 + n)) (Nat.le_trans h2 h3)
  · dsimp only
    have hne : 2 ^ (((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D) ≠ 0 := by
      have : 0 < 2 ^ (((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D) :=
        Nat.pow_pos (by omega)
      omega
    have h1 : (e + 1 + x.length + 2) ≤ scale * (x.length + 2) := by
      dsimp only [scale]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hpow : (e + 1 + x.length + 2) ^ D ≤ scale ^ D * (x.length + 2) ^ D := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 D
    have hexp1 : C * (e + 1 + x.length + 2) ^ D ≤ C * scale ^ D * (x.length + 2) ^ D := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C hpow
    have hlin : (pairNatWord e x).length + 1 ≤ scale ^ D * (x.length + 2) ^ D := by
      have hsc : scale ≤ scale ^ D := by
        have : scale ^ 1 ≤ scale ^ D := Nat.pow_le_pow_right (by dsimp only [scale]; omega) hD
        simpa using this
      have hxl : x.length + 2 ≤ (x.length + 2) ^ D := by
        have : (x.length + 2) ^ 1 ≤ (x.length + 2) ^ D := Nat.pow_le_pow_right (by omega) hD
        simpa using this
      have hmul : scale * (x.length + 2) ≤ scale ^ D * (x.length + 2) ^ D :=
        Nat.mul_le_mul hsc hxl
      simp only [pairNatWord_length]; omega
    have hlen_le : (pairNatWord e x).length + 1 ≤ 2 ^ (scale ^ D * (x.length + 2) ^ D) :=
      Nat.le_trans hlin (Nat.le_of_lt (lt_two_pow_self _))
    have hsub_le : 2 ^ (C * ((pairNatWord e x).length + 2) ^ D) + ((pairNatWord e x).length + 1) ≤
        2 ^ (((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D) := by
      have hA : 2 ^ (C * ((pairNatWord e x).length + 2) ^ D) ≤
          2 ^ ((C + 1) * scale ^ D * (x.length + 2) ^ D) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        simp only [pairNatWord_length]
        have hmul : C * scale ^ D * (x.length + 2) ^ D ≤
            (C + 1) * scale ^ D * (x.length + 2) ^ D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        exact Nat.le_trans hexp1 hmul
      have hB : (pairNatWord e x).length + 1 ≤
          2 ^ ((C + 1) * scale ^ D * (x.length + 2) ^ D) := by
        refine Nat.le_trans hlen_le (Nat.pow_le_pow_right (by omega) ?_)
        have : 1 * scale ^ D ≤ (C + 1) * scale ^ D := Nat.mul_le_mul_right _ (by omega)
        have h2 := Nat.mul_le_mul_right ((x.length + 2) ^ D) this
        simpa using h2
      have hpow_succ : 2 ^ ((C + 1) * scale ^ D * (x.length + 2) ^ D + 1) ≤
          2 ^ (((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hpos : 1 ≤ (x.length + 2) ^ D := Nat.pow_pos (by omega)
        have hdist : ((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D =
            (C + 1) * scale ^ D * (x.length + 2) ^ D + scale ^ A * (x.length + 2) ^ D +
              4 * (x.length + 2) ^ D := by
          rw [Nat.add_mul, Nat.add_mul]
        omega
      rw [Nat.pow_succ] at hpow_succ
      omega
    have hpre : (pairNatWord e x).length + 1 ≤
        2 ^ (((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D) :=
      Nat.le_trans (Nat.le_add_left _ _) hsub_le
    unfold evalProg evalTrace; conv => lhs; unfold evalCore
    simp only [hne, ↓reduceDIte, hpre]
    have hxU := hevU (pairNatWord e x)
    rw [hred x, pairNatWord_length] at hxU
    have hmono_le : 2 ^ (C * (e + 1 + x.length + 2) ^ D) ≤
        2 ^ (((C + 1) * scale ^ D + scale ^ A + 4) * (x.length + 2) ^ D) -
          ((pairNatWord e x).length + 1) := by
      rw [pairNatWord_length] at hsub_le ⊢; omega
    exact evalProg_mono hmono_le (Nat.le_refl 0) hxU

/-- **BFS09 Advice-to-Input Explicit Language:** Given a nondeterministic program `p` with
clock `2 ^ (c₀ * (n + 2))`, `advExplicitLang p c₀` accepts `pairWord x y` iff `p` accepts
`(x, y)` as `(input, advice)` within `2 ^ (c₀ * (|x| + 2))` steps. -/
def advExplicitLang (p : BFS09Prog) (c₀ : Nat) (z : Word) : Bool :=
  match unpairWord z with
  | none => false
  | some (x, y) =>
    let clk := 2 ^ (c₀ * (x.length + 2))
    (wordsUpTo clk).any fun w =>
      evalProg emptyOracle p x w [] y clk 0 == some true

/-- **BFS09 Advice-to-Input Padding Lemma (`bfs09_advice_to_input_padding`):**
For any `p` and `c₀`, `advExplicitLang p c₀` lies in `InNTIME (fun N => 2 ^ (c₀ * (N + 2) + 2))`
(with ZERO advice!), and padding by `padWith` puts it inside `InNTIME (fun N => 2 ^ (N + 2))`
for a padded copy. -/
theorem advExplicitLang_in_NE (p : BFS09Prog) (c₀ : Nat) :
    InNE (advExplicitLang p c₀) := by
  refine ⟨c₀ + 2, .unpackAdv true (.capClock (.expPoly c₀ 1) p), fun z => ?_⟩
  dsimp only
  have hne : 2 ^ ((c₀ + 2) * (z.length + 2)) ≠ 0 := by
    have : 0 < 2 ^ ((c₀ + 2) * (z.length + 2)) := Nat.pow_pos (by omega); omega
  unfold advExplicitLang
  cases hup : unpairWord z with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨w, _, hev⟩
    unfold evalProg evalTrace at hev; conv at hev => lhs; unfold evalCore
    simp [hup] at hev
  | some xy =>
    have hxz : xy.1.length < z.length := by
      have hs := unpairWord_sound hup; subst hs; simp; omega
    have hclk_le : 2 ^ (c₀ * (xy.1.length + 2)) + z.length + 2 ≤ 2 ^ ((c₀ + 2) * (z.length + 2)) := by
      have h1 : c₀ * (xy.1.length + 2) ≤ c₀ * (z.length + 2) := Nat.mul_le_mul_left c₀ (by omega)
      have h2 : 2 ^ (c₀ * (xy.1.length + 2)) ≤ 2 ^ (c₀ * (z.length + 2)) :=
        Nat.pow_le_pow_right (by omega) h1
      have h3 : z.length + 2 ≤ 2 ^ (z.length + 2) := Nat.le_of_lt (lt_two_pow_self _)
      have hge1 : 1 ≤ 2 ^ (c₀ * (z.length + 2)) := Nat.pow_pos (by omega)
      have hge2 : 2 ≤ 2 ^ (z.length + 2) := by
        have : 2 ^ 1 ≤ 2 ^ (z.length + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      have hsq : 2 * 2 ^ (z.length + 2) ≤ 2 ^ (2 * (z.length + 2)) := by
        conv => rhs; rw [show 2 * (z.length + 2) = (z.length + 2) + (z.length + 2) by omega,
          Nat.pow_add]
        exact Nat.mul_le_mul_right _ hge2
      have hprod1 : 2 ^ (c₀ * (z.length + 2)) + 2 ^ (z.length + 2) ≤
          2 ^ (c₀ * (z.length + 2)) * 2 ^ (2 * (z.length + 2)) := by
        have hA : 2 ^ (c₀ * (z.length + 2)) * (2 * 2 ^ (z.length + 2)) ≤
            2 ^ (c₀ * (z.length + 2)) * 2 ^ (2 * (z.length + 2)) :=
          Nat.mul_le_mul_left _ hsq
        have hB : 2 ^ (c₀ * (z.length + 2)) * 2 ≤
            2 ^ (c₀ * (z.length + 2)) * (2 ^ (z.length + 2)) := Nat.mul_le_mul_left _ hge2
        have hC : 1 * (2 ^ (z.length + 2)) ≤
            2 ^ (c₀ * (z.length + 2)) * (2 ^ (z.length + 2)) := Nat.mul_le_mul_right _ hge1
        have hD : 2 ^ (c₀ * (z.length + 2)) * (2 * 2 ^ (z.length + 2)) =
            2 ^ (c₀ * (z.length + 2)) * 2 ^ (z.length + 2) +
              2 ^ (c₀ * (z.length + 2)) * 2 ^ (z.length + 2) := by
          rw [Nat.two_mul, Nat.mul_add]
        omega
      have heq : (c₀ + 2) * (z.length + 2) = c₀ * (z.length + 2) + 2 * (z.length + 2) := by
        rw [Nat.add_mul]
      rw [heq, Nat.pow_add]; omega
    have hclk_pos : 1 ≤ 2 ^ (c₀ * (xy.1.length + 2)) := Nat.pow_pos (by omega)
    have hlen1 : z.length + 1 ≤ 2 ^ ((c₀ + 2) * (z.length + 2)) := by omega
    have hne1 : 2 ^ ((c₀ + 2) * (z.length + 2)) - (z.length + 1) ≠ 0 := by omega
    have hclk2 : 2 ^ (c₀ * (xy.1.length + 2)) + 1 ≤
        2 ^ ((c₀ + 2) * (z.length + 2)) - (z.length + 1) := by omega
    have hev : ∀ w, evalProg emptyOracle (.unpackAdv true (.capClock (.expPoly c₀ 1) p))
        z w [] [] (2 ^ ((c₀ + 2) * (z.length + 2))) 0 =
        if w.length ≤ 2 ^ (c₀ * (xy.1.length + 2)) then
          evalProg emptyOracle p xy.1 w [] xy.2 (2 ^ (c₀ * (xy.1.length + 2))) 0
        else some false := by
      intro w
      unfold evalProg evalTrace; conv => lhs; unfold evalCore
      simp only [hne, ↓reduceDIte, hup, hlen1, ↓reduceIte]
      conv => lhs; unfold evalCore
      simp only [hne1, ↓reduceDIte, evalTimeSpec, Nat.pow_one, hclk2]
      by_cases hw : w.length ≤ 2 ^ (c₀ * (xy.1.length + 2)) <;> simp [hw]
    rw [List.any_eq_true]
    constructor
    · rintro ⟨w, hw, hacc⟩
      have hw' : w.length ≤ 2 ^ (c₀ * (xy.1.length + 2)) := (mem_wordsUpTo_iff _ w).mp hw
      refine ⟨w, Nat.le_trans hw' (by omega), ?_⟩
      rw [hev w]; simp [hw', beq_iff_eq.mp hacc]
    · rintro ⟨w, _, hacc⟩
      rw [hev w] at hacc
      split at hacc
      · rename_i hw'; exact ⟨w, (mem_wordsUpTo_iff _ w).mpr hw', beq_iff_eq.mpr hacc⟩
      · cases hacc

end PNP.BFS09AdviceHierarchyCore
