/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log

/-!
# Polynomial-Time Membership Comparable Sets: Foundations and Structural Lattice (Ogihara 1995)

This module establishes the concrete computational and complexity-theoretic foundations for
Mitsunori Ogihara, *"Polynomial-Time Membership Comparable Sets"*, *SIAM Journal on Computing*
**24**(5):1068–1081 (1995), `doi:10.1137/s0097539793258131` (conference version in *9th IEEE
Structure in Complexity Theory Conference*, 1994, pp. 2–11, `doi:10.1109/sct.1994.315823`).

1. **Binary Words, Self-Delimiting Pairing, List Codecs, & Numerals:**
   Defines `Word := List Bool`, prefix-free bit-doubling pairing (`pairWord`, `unpairWord`,
   `fstWord`, `sndWord`, `isPairWord`), list codecs (`encodeList`, `decodeList`), unary numerals
   (`unaryWord`), and canonical LSB-first binary numerals (`natToBin`, `binToNat`, `binSucc`,
   `binAdd`) with exact round-trip and bit-length bounds.
2. **Concrete Clocked Word Program Model (`PolyBound`, `WordProg`, `InP`, `PolyFn`, `InNP`):**
   Defines a pure, general-purpose clocked binary-word combinator language `WordProg` whose
   deterministic operational semantics `WordProg.eval` tracks exact step counts dominating output
   construction (`WordProg.run_length_le`), grounding `HasPolyTime`, `PolyFn`, `InP`, `InNP`, and
   polynomial-time many-one reductions (`ManyOneReduces`) without vacuous wrappers.
3. **Concrete Disjunctively Self-Reducible `CNF-SAT`:**
   Defines `CNFFormula`, `evalCNF`, `isSat`, `substVar`, disjoint-variable `disjunctiveOr`,
   `m`-way Tseitin `disjunctiveOrList`, satisfiability-preserving `padCNF`, canonical binary-variable
   encoding `encodeCNF`/`decodeCNF`, and `satLang`, proving `satLang ∈ InNP` and linear-in-`m`
   encoded bit-length bounds for `disjunctiveOrList`.
4. **Membership Comparability (`InPMc`), `P`-Selectivity (`InPSelective`), & `P`-Cheatability:**
   Defines `InPMc g A`, `InPSelective A`, `InPMcCard g m A`, and `InPCheatable k A`, and proves
   the structural lattice: `p_subset_pmc_one`, `inP_implies_pSelective`, `pselective_subset_pmc_two`,
   `pcheatable_subset_pmc`, `pmc_mono`, `pmc_closed_compl`, and `pmc_closed_manyOne`.
-/

set_option autoImplicit false

namespace PNP.Ogihara95MembershipCompCore

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, List Codecs, and Numerals -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Bit-doubling escape map for prefix-free self-delimiting pairing: `b ↦ b, b`. -/
def escapeWord : Word → Word
  | [] => []
  | b :: rest => b :: b :: escapeWord rest

/-- Length of `escapeWord a` is exactly `2 * a.length`. -/
@[simp] theorem escapeWord_length : ∀ a : Word, (escapeWord a).length = 2 * a.length
  | [] => rfl
  | _ :: rest => by simp [escapeWord, escapeWord_length rest]; omega

/-- Self-delimiting pairing of two binary words using bit-doubling and separator `[false, true]`. -/
def pairWord (a b : Word) : Word :=
  escapeWord a ++ [false, true] ++ b

/-- Exact bit-length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + b.length + 2 := by
  simp [pairWord, escapeWord_length]
  omega

/-- Decoder inverting `pairWord`: returns `some (a, b)` iff the input has valid escaped prefix. -/
def unpairWord : Word → Option (Word × Word)
  | false :: true :: rest => some ([], rest)
  | c :: d :: rest =>
      if c == d then
        match unpairWord rest with
        | some (a, b) => some (c :: a, b)
        | none => none
      else none
  | _ => none

/-- `unpairWord` exactly left-inverts `pairWord`. -/
@[simp] theorem unpairWord_pairWord : ∀ a b : Word, unpairWord (pairWord a b) = some (a, b)
  | [], b => by simp [pairWord, escapeWord, unpairWord]
  | c :: rest, b => by
      have ih := unpairWord_pairWord rest b
      simp only [pairWord, escapeWord, List.cons_append, List.nil_append, List.append_assoc] at ih ⊢
      cases c <;> simp [unpairWord, ih]

/-- Soundness of `unpairWord`: whenever `unpairWord w = some (a, b)`, `w = pairWord a b`. -/
theorem pairWord_of_unpairWord : ∀ {w a b : Word}, unpairWord w = some (a, b) → w = pairWord a b
  | [], _, _, h => by simp [unpairWord] at h
  | [_], _, _, h => by simp [unpairWord] at h
  | false :: true :: rest, a, b, h => by
      simp [unpairWord] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | false :: false :: rest, a, b, h => by
      simp only [unpairWord, beq_self_eq_true, ↓reduceIte] at h
      cases hu : unpairWord rest with
      | none => simp [hu] at h
      | some p =>
          simp [hu] at h
          rcases h with ⟨rfl, rfl⟩
          have hr := pairWord_of_unpairWord hu
          simp [pairWord, escapeWord, hr]
  | true :: true :: rest, a, b, h => by
      simp only [unpairWord, beq_self_eq_true, ↓reduceIte] at h
      cases hu : unpairWord rest with
      | none => simp [hu] at h
      | some p =>
          simp [hu] at h
          rcases h with ⟨rfl, rfl⟩
          have hr := pairWord_of_unpairWord hu
          simp [pairWord, escapeWord, hr]
  | true :: false :: rest, _, _, h => by
      simp [unpairWord] at h

/-- First projection of a paired word (defaults to `[]` on non-pairs). -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (a, _) => a
  | none => []

/-- Second projection of a paired word (defaults to `[]` on non-pairs). -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, b) => b
  | none => []

/-- Boolean predicate testing whether a word is a valid `pairWord`. -/
def isPairWord (w : Word) : Bool :=
  (unpairWord w).isSome

/-- `fstWord` recovers the first component of `pairWord`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  simp [fstWord]

/-- `sndWord` recovers the second component of `pairWord`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  simp [sndWord]

/-- Every `pairWord` satisfies `isPairWord = true`. -/
@[simp] theorem isPairWord_pairWord (a b : Word) : isPairWord (pairWord a b) = true := by
  simp [isPairWord]

/-- The empty word is not a pair. -/
@[simp] theorem isPairWord_nil : isPairWord [] = false := rfl

/-- Reconstruction from `isPairWord w = true`. -/
theorem eq_pairWord_of_isPairWord {w : Word} (h : isPairWord w = true) :
    w = pairWord (fstWord w) (sndWord w) := by
  cases hu : unpairWord w with
  | none => simp [isPairWord, hu] at h
  | some p =>
      rcases p with ⟨a, b⟩
      simp only [fstWord, sndWord, hu]
      exact pairWord_of_unpairWord hu

/-- `fstWord w` never exceeds the length of `w`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  cases hu : unpairWord w with
  | none => simp [fstWord, hu]
  | some p =>
      rcases p with ⟨a, b⟩
      have hw := pairWord_of_unpairWord hu
      simp only [fstWord, hu]
      rw [hw, pairWord_length]
      omega

/-- `sndWord w` never exceeds the length of `w`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  cases hu : unpairWord w with
  | none => simp [sndWord, hu]
  | some p =>
      rcases p with ⟨a, b⟩
      have hw := pairWord_of_unpairWord hu
      simp only [sndWord, hu]
      rw [hw, pairWord_length]
      omega

/-- For every valid pair word, `sndWord w` is strictly shorter than `w`. -/
theorem sndWord_length_lt_of_isPairWord {w : Word} (h : isPairWord w = true) :
    (sndWord w).length < w.length := by
  have hw := eq_pairWord_of_isPairWord h
  conv_rhs => rw [hw]
  rw [pairWord_length]
  omega

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_inj {a₁ b₁ a₂ b₂ : Word} (h : pairWord a₁ b₁ = pairWord a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg fstWord h
  have h2 := congrArg sndWord h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Self-delimiting list encoding via right-nested `pairWord` with empty word `[]` as nil. -/
def encodeList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeList ws)

/-- Exact bit-length recurrence of `encodeList`. -/
@[simp] theorem encodeList_nil : encodeList [] = [] := rfl

/-- Exact cons equation for `encodeList`. -/
@[simp] theorem encodeList_cons (w : Word) (ws : List Word) :
    encodeList (w :: ws) = pairWord w (encodeList ws) := rfl

/-- Exact length bound for `encodeList` when every element has length `≤ M`. -/
theorem encodeList_length_le {ws : List Word} {M : Nat} (h : ∀ w ∈ ws, w.length ≤ M) :
    (encodeList ws).length ≤ ws.length * (2 * M + 2) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      simp only [encodeList_cons, pairWord_length, List.length_cons]
      have hw := h w (by simp)
      have hws := ih (fun u hu => h u (by simp [hu]))
      calc
        2 * w.length + (encodeList ws).length + 2
            ≤ 2 * M + ws.length * (2 * M + 2) + 2 := by omega
        _ = (ws.length + 1) * (2 * M + 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega

/-- Decoder inverting `encodeList`. -/
def decodeList (w : Word) : List Word :=
  if h : isPairWord w = true then
    have : (sndWord w).length < w.length := sndWord_length_lt_of_isPairWord h
    fstWord w :: decodeList (sndWord w)
  else []
termination_by w.length

/-- `decodeList [] = []`. -/
@[simp] theorem decodeList_nil : decodeList [] = [] := by
  rw [decodeList]
  simp

/-- `decodeList` unfolds on any `pairWord`. -/
@[simp] theorem decodeList_pairWord (w rest : Word) :
    decodeList (pairWord w rest) = w :: decodeList rest := by
  rw [decodeList]
  simp

/-- `decodeList` exactly left-inverts `encodeList`. -/
@[simp] theorem decodeList_encodeList : ∀ ws : List Word, decodeList (encodeList ws) = ws
  | [] => decodeList_nil
  | w :: ws => by rw [encodeList_cons, decodeList_pairWord, decodeList_encodeList ws]

/-- List length is at most half the bit-length of `decodeList`'s input word. -/
theorem decodeList_length_le (w : Word) : 2 * (decodeList w).length ≤ w.length := by
  unfold decodeList
  split
  · rename_i h
    have hlt := sndWord_length_lt_of_isPairWord h
    have ih := decodeList_length_le (sndWord w)
    have hw := eq_pairWord_of_isPairWord h
    have hlen : w.length = 2 * (fstWord w).length + (sndWord w).length + 2 := by
      conv_lhs => rw [hw]
      exact pairWord_length _ _
    simp only [List.length_cons]
    omega
  · simp
termination_by w.length

/-- Every element extracted by `decodeList w` has length `≤ w.length`. -/
theorem mem_decodeList_length_le (w : Word) :
    ∀ u ∈ decodeList w, u.length ≤ w.length := by
  unfold decodeList
  split
  · rename_i h
    have hlt := sndWord_length_lt_of_isPairWord h
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact fstWord_length_le w
    · exact Nat.le_trans (mem_decodeList_length_le (sndWord w) u hu) (sndWord_length_le w)
  · intro u hu; simp at hu
termination_by w.length

/-- Canonical unary numeral: `n` represented as `n` copies of `true`. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n` is `n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n := by
  simp [unaryWord]

/-- `unaryWord` is injective. -/
theorem unaryWord_inj {a b : Nat} (h : unaryWord a = unaryWord b) : a = b := by
  have := congrArg List.length h
  simpa [unaryWord] using this

/-- Concatenation of unary words implements natural addition. -/
@[simp] theorem unaryWord_add (a b : Nat) :
    unaryWord a ++ unaryWord b = unaryWord (a + b) := by
  induction a with
  | zero => simp [unaryWord]
  | succ a ih =>
      rw [Nat.succ_add]
      simp [unaryWord, List.replicate_succ] at ih ⊢

/-- Canonical LSB-first binary encoding of natural numbers (`0 ↦ []`, no trailing `false`). -/
def natToBin : Nat → Word
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      decide ((n + 1) % 2 = 1) :: natToBin ((n + 1) / 2)

/-- Evaluation of an LSB-first binary word to a natural number. -/
def binToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binToNat bs

/-- `binToNat` left-inverts `natToBin`. -/
@[simp] theorem binToNat_natToBin (n : Nat) : binToNat (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBin, binToNat]
      | succ m =>
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
          rw [natToBin, binToNat, ih _ hlt]
          have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- `natToBin` is injective. -/
theorem natToBin_inj {a b : Nat} (h : natToBin a = natToBin b) : a = b := by
  have := congrArg binToNat h
  simpa using this

/-- Bit-length of `natToBin n` is at most `Nat.log 2 n + 1`. -/
theorem natToBin_length_le (n : Nat) : (natToBin n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBin]
      | succ m =>
          by_cases h1 : m + 1 = 1
          · rw [h1]; simp [natToBin]
          · have hge : 2 ≤ m + 1 := by omega
            have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
            have hih := ih ((m + 1) / 2) hlt
            have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by omega) hge
            rw [natToBin, List.length_cons, hlog]
            omega

/-- Canonical binary successor on LSB-first binary words. -/
def binSucc : Word → Word
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: binSucc bs

/-- `binSucc` computes `natToBin (n + 1)` on canonical binary words. -/
theorem binSucc_natToBin (n : Nat) : binSucc (natToBin n) = natToBin (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBin, binSucc]
      | succ m =>
          have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · have hdiv : (m + 2) / 2 = (m + 1) / 2 := by omega
            have hm2 : (m + 2) % 2 = 1 := by omega
            rw [natToBin, show decide ((m + 1) % 2 = 1) = false by simp [h0], binSucc]
            conv_rhs => rw [natToBin]
            simp [hm2, hdiv]
          · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
            have hdiv : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
            have hm2 : (m + 2) % 2 = 0 := by omega
            rw [natToBin, show decide ((m + 1) % 2 = 1) = true by simp [h1], binSucc,
              ih ((m + 1) / 2) hlt]
            conv_rhs => rw [natToBin]
            simp [hm2, hdiv]

/-- Canonical LSB-first binary addition with carry. -/
def binAddCarry : Bool → Word → Word → Word
  | false, [], bs => bs
  | true, [], bs => binSucc bs
  | false, as, [] => as
  | true, as, [] => binSucc as
  | c, a :: as, b :: bs =>
      let s := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)
      decide (s % 2 = 1) :: binAddCarry (decide (2 ≤ s)) as bs

/-- Canonical LSB-first binary addition `binAdd a b`. -/
def binAdd (a b : Word) : Word := binAddCarry false a b

/-- `binAddCarry` computes `natToBin (m + n + c)` on canonical binary encodings. -/
theorem binAddCarry_natToBin :
    ∀ (m n : Nat) (c : Bool),
      binAddCarry c (natToBin m) (natToBin n) = natToBin (m + n + if c then 1 else 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro n c
      cases m with
      | zero =>
          cases c with
          | false => simp [natToBin, binAddCarry]
          | true => simp [natToBin, binAddCarry, binSucc_natToBin]
      | succ m' =>
          cases n with
          | zero =>
              cases c with
              | false =>
                  rw [show natToBin 0 = [] by simp [natToBin]]
                  cases hm : natToBin (m' + 1) with
                  | nil => simp [binAddCarry, hm]
                  | cons hd tl => simp [binAddCarry, hm]
              | true =>
                  rw [show natToBin 0 = [] by simp [natToBin]]
                  have hs := binSucc_natToBin (m' + 1)
                  cases hm : natToBin (m' + 1) with
                  | nil =>
                      rw [hm] at hs
                      simp [binAddCarry, hs]
                  | cons hd tl =>
                      rw [hm] at hs
                      simp [binAddCarry, hs]
          | succ n' =>
              have hlt : (m' + 1) / 2 < m' + 1 := Nat.div_lt_self (by omega) (by omega)
              conv_lhs => rw [natToBin, natToBin]
              rw [binAddCarry]
              have hih := ih ((m' + 1) / 2) hlt ((n' + 1) / 2)
                (decide (2 ≤ (if decide ((m' + 1) % 2 = 1) then 1 else 0) +
                  (if decide ((n' + 1) % 2 = 1) then 1 else 0) + (if c then 1 else 0)))
              rw [hih]
              let b1 := decide ((m' + 1) % 2 = 1)
              let b2 := decide ((n' + 1) % 2 = 1)
              let s := (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if c then 1 else 0)
              let tot := m' + 1 + (n' + 1) + if c then 1 else 0
              have hb1 : (if b1 then 1 else 0) = (m' + 1) % 2 := by
                have h : (m' + 1) % 2 = 0 ∨ (m' + 1) % 2 = 1 := by omega
                rcases h with h0 | h1
                · simp [b1, h0]
                · simp [b1, h1]
              have hb2 : (if b2 then 1 else 0) = (n' + 1) % 2 := by
                have h : (n' + 1) % 2 = 0 ∨ (n' + 1) % 2 = 1 := by omega
                rcases h with h0 | h1
                · simp [b2, h0]
                · simp [b2, h1]
              have hs_eq : s = (m' + 1) % 2 + (n' + 1) % 2 + (if c then 1 else 0) := by
                simp only [s, hb1, hb2]
              have hdiv :
                  tot / 2 = (m' + 1) / 2 + (n' + 1) / 2 + if decide (2 ≤ s) then 1 else 0 := by
                cases hs2 : decide (2 ≤ s) <;> cases c <;>
                  simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] at hs2 <;>
                  simp only [tot, Bool.false_eq_true, ↓reduceIte] at hs_eq ⊢ <;> omega
              have hmod : tot % 2 = s % 2 := by
                cases c <;> simp only [tot, Bool.false_eq_true, ↓reduceIte] at hs_eq ⊢ <;> omega
              obtain ⟨t, ht⟩ : ∃ t, tot = t + 1 := ⟨tot - 1, by omega⟩
              have hnat : natToBin tot = decide (tot % 2 = 1) :: natToBin (tot / 2) := by
                rw [ht, natToBin]
              rw [hnat, hmod, hdiv]

/-- `binAdd` exactly computes binary addition on canonical encodings. -/
@[simp] theorem binAdd_natToBin (m n : Nat) :
    binAdd (natToBin m) (natToBin n) = natToBin (m + n) := by
  simpa [binAdd] using binAddCarry_natToBin m n false

/-! ## Section 2: Concrete Clocked Word Programs (`PolyBound`, `WordProg`, `InP`, `PolyFn`, `InNP`) -/

/-- Explicit polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative constant.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input size `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ c * (n + 1)`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Sum dominating `p.eval n + q.eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Polynomial bound dominating the composition `n ↦ p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- `PolyBound.eval` is monotone in its argument. -/
theorem PolyBound.mono (p : PolyBound) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    p.eval n₁ ≤ p.eval n₂ :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- Evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (c n : Nat) :
    (PolyBound.linear c).eval n = c * (n + 1) := by
  simp [PolyBound.linear, PolyBound.eval]

/-- `PolyBound.add` dominates the pointwise sum. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  simp only [PolyBound.add, PolyBound.eval, Nat.add_mul]
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- `PolyBound.mul` equals the pointwise product. -/
theorem PolyBound.eval_mul_eq (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  simp only [PolyBound.mul, PolyBound.eval, Nat.pow_add]
  have h1 : p.coeff * (n + 1) ^ p.deg * (q.coeff * (n + 1) ^ q.deg) =
      p.coeff * q.coeff * ((n + 1) ^ p.deg * (n + 1) ^ q.deg) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ p.deg) q.coeff, ← Nat.mul_assoc]
  exact h1

/-- `PolyBound.comp` dominates the pointwise composition `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [PolyBound.comp, PolyBound.eval]
  have h1 : q.eval n + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    simp only [PolyBound.eval, Nat.add_mul, Nat.one_mul]
    have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    omega
  have hpow : (q.eval n + 1) ^ p.deg ≤ ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left h1 p.deg
  calc
    p.coeff * (q.eval n + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
            Nat.mul_le_mul_left _ hpow
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by
            rw [Nat.mul_pow]
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
            rw [Nat.pow_mul, Nat.mul_assoc]

/-- Concrete general-purpose clocked binary-word combinator language.
Every constructor is a domain-independent binary-word or list combinator whose deterministic
operational semantics `WordProg.eval` tracks exact step counts dominating output size. -/
inductive WordProg : Type where
  | id : WordProg
  | const : Word → WordProg
  | cons : Bool → WordProg
  | tail : WordProg
  | headBit : WordProg
  | isEmpty : WordProg
  | isPair : WordProg
  | fst : WordProg
  | snd : WordProg
  | pair : WordProg → WordProg → WordProg
  | comp : WordProg → WordProg → WordProg
  | cond : WordProg → WordProg → WordProg → WordProg
  | eqWord : WordProg → WordProg → WordProg
  | append : WordProg → WordProg → WordProg
  | iter : WordProg → WordProg → WordProg → WordProg
  | foldList : WordProg → WordProg → WordProg → WordProg
  deriving Repr

/-- Exact clocked iteration helper for `WordProg.iter`: runs `k` iterations with indices
`0, 1, ..., k - 1`, charging every step and pair construction honestly. -/
def iterEval (stepFn : Word → Word × Nat) (x : Word) : Nat → Word → Word × Nat
  | 0, acc => (acc, 0)
  | k + 1, acc =>
      let r1 := iterEval stepFn x k acc
      let arg := pairWord (unaryWord k) (pairWord r1.1 x)
      let r2 := stepFn arg
      (r2.1, r1.2 + r2.2 + 2 * k + 2 * r1.1.length + x.length + 5)

/-- Exact clocked list-fold helper for `WordProg.foldList`: folds right-to-left over `elems`
with 0-based indices, charging every step and pair construction honestly. -/
def foldListEval (stepFn : Word → Word × Nat) (x initAcc : Word) :
    Nat → List Word → Word × Nat
  | _, [] => (initAcc, 0)
  | idx, e :: es =>
      let r1 := foldListEval stepFn x initAcc (idx + 1) es
      let arg := pairWord (unaryWord idx) (pairWord e (pairWord r1.1 x))
      let r2 := stepFn arg
      (r2.1, r1.2 + r2.2 + 2 * idx + 2 * e.length + 2 * r1.1.length + x.length + 7)

/-- Deterministic clocked operational semantics `(output, stepCount)` of `WordProg`. -/
def WordProg.eval : WordProg → Word → Word × Nat
  | .id, x => (x, 1)
  | .const w, _ => (w, w.length + 1)
  | .cons b, x => (b :: x, 1)
  | .tail, x => (x.tail, 1)
  | .headBit, x => ([x.headD false], 1)
  | .isEmpty, x => ([x.isEmpty], 1)
  | .isPair, x => ([isPairWord x], x.length + 1)
  | .fst, x => (fstWord x, x.length + 1)
  | .snd, x => (sndWord x, x.length + 1)
  | .pair p q, x =>
      let r1 := p.eval x
      let r2 := q.eval x
      (pairWord r1.1 r2.1, r1.2 + r2.2 + 2 * r1.1.length + r2.1.length + 2)
  | .comp p q, x =>
      let r1 := q.eval x
      let r2 := p.eval r1.1
      (r2.1, r1.2 + r2.2 + 1)
  | .cond c t e, x =>
      let rc := c.eval x
      if rc.1.headD false then
        let rt := t.eval x
        (rt.1, rc.2 + rt.2 + 1)
      else
        let re := e.eval x
        (re.1, rc.2 + re.2 + 1)
  | .eqWord p q, x =>
      let r1 := p.eval x
      let r2 := q.eval x
      ([r1.1 == r2.1], r1.2 + r2.2 + r1.1.length + r2.1.length + 1)
  | .append p q, x =>
      let r1 := p.eval x
      let r2 := q.eval x
      (r1.1 ++ r2.1, r1.2 + r2.2 + r1.1.length + r2.1.length + 1)
  | .iter countP initP stepP, x =>
      let rc := countP.eval x
      let ri := initP.eval x
      let rf := iterEval stepP.eval x rc.1.length ri.1
      (rf.1, rc.2 + ri.2 + rf.2 + 1)
  | .foldList listP initP stepP, x =>
      let rl := listP.eval x
      let ri := initP.eval x
      let rf := foldListEval stepP.eval x ri.1 0 (decodeList rl.1)
      (rf.1, rl.2 + ri.2 + rf.2 + rl.1.length + 1)

/-- Output word computed by `p` on input `x`. -/
def WordProg.run (p : WordProg) (x : Word) : Word := (p.eval x).1

/-- Exact step count consumed by `p` on input `x`. -/
def WordProg.steps (p : WordProg) (x : Word) : Nat := (p.eval x).2

/-- Pure state evolution of `iter` after `k` steps. -/
def iterState (stepP : WordProg) (x acc0 : Word) : Nat → Word
  | 0 => acc0
  | k + 1 => stepP.run (pairWord (unaryWord k) (pairWord (iterState stepP x acc0 k) x))

/-- `iterEval`'s output component coincides with `iterState`. -/
theorem iterEval_fst (stepP : WordProg) (x acc0 : Word) :
    ∀ k : Nat, (iterEval stepP.eval x k acc0).1 = iterState stepP x acc0 k
  | 0 => rfl
  | k + 1 => by
      simp only [iterEval, iterState, WordProg.run]
      rw [iterEval_fst stepP x acc0 k]

/-- Pure state evolution of `foldList` over a suffix starting at index `idx`. -/
def foldListState (stepP : WordProg) (x initAcc : Word) : Nat → List Word → Word
  | _, [] => initAcc
  | idx, e :: es =>
      stepP.run (pairWord (unaryWord idx) (pairWord e (pairWord (foldListState stepP x initAcc (idx + 1) es) x)))

/-- `foldListEval`'s output component coincides with `foldListState`. -/
theorem foldListEval_fst (stepP : WordProg) (x initAcc : Word) :
    ∀ (idx : Nat) (es : List Word),
      (foldListEval stepP.eval x initAcc idx es).1 = foldListState stepP x initAcc idx es
  | _, [] => rfl
  | idx, e :: es => by
      simp only [foldListEval, foldListState, WordProg.run]
      rw [foldListEval_fst stepP x initAcc (idx + 1) es]

private theorem iterEval_length_le (stepP : WordProg)
    (hstep : ∀ y, (stepP.eval y).1.length ≤ y.length + (stepP.eval y).2)
    (x acc0 : Word) :
    ∀ k : Nat, (iterEval stepP.eval x k acc0).1.length ≤ acc0.length + (iterEval stepP.eval x k acc0).2
  | 0 => by simp [iterEval]
  | k + 1 => by
      simp only [iterEval]
      have h2 := hstep (pairWord (unaryWord k) (pairWord (iterEval stepP.eval x k acc0).1 x))
      simp only [pairWord_length, unaryWord_length] at h2
      omega

private theorem foldListEval_length_le (stepP : WordProg)
    (hstep : ∀ y, (stepP.eval y).1.length ≤ y.length + (stepP.eval y).2)
    (x initAcc : Word) :
    ∀ (idx : Nat) (es : List Word),
      (foldListEval stepP.eval x initAcc idx es).1.length ≤
        initAcc.length + (foldListEval stepP.eval x initAcc idx es).2
  | _, [] => by simp [foldListEval]
  | idx, e :: es => by
      simp only [foldListEval]
      have h2 := hstep (pairWord (unaryWord idx)
        (pairWord e (pairWord (foldListEval stepP.eval x initAcc (idx + 1) es).1 x)))
      simp only [pairWord_length, unaryWord_length] at h2
      omega

/-- Fundamental non-vacuity invariant: every bit written by `WordProg` is paid for in steps,
so `(p.run x).length ≤ x.length + p.steps x` for every program `p` and input `x`. -/
theorem WordProg.run_length_le (p : WordProg) :
    ∀ x : Word, (p.run x).length ≤ x.length + p.steps x := by
  induction p with
  | id => intro x; simp [WordProg.run, WordProg.steps, WordProg.eval]
  | const w => intro x; simp [WordProg.run, WordProg.steps, WordProg.eval]; omega
  | cons b => intro x; simp [WordProg.run, WordProg.steps, WordProg.eval]
  | tail =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval]
      cases x with
      | nil => simp
      | cons _ tl => simp; omega
  | headBit => intro x; simp [WordProg.run, WordProg.steps, WordProg.eval]
  | isEmpty => intro x; simp [WordProg.run, WordProg.steps, WordProg.eval]
  | isPair => intro x; simp [WordProg.run, WordProg.steps, WordProg.eval]; omega
  | fst =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval]
      have := fstWord_length_le x
      omega
  | snd =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval]
      have := sndWord_length_le x
      omega
  | pair p q _ _ =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval, pairWord_length]
      omega
  | comp p q ihp ihq =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval] at ihp ihq ⊢
      have h1 := ihq x
      have h2 := ihp (q.eval x).1
      omega
  | cond c t e _ iht ihe =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval] at iht ihe ⊢
      cases hc : (c.eval x).1.headD false
      · simp only [Bool.false_eq_true, ↓reduceIte]; have := ihe x; omega
      · simp only [↓reduceIte]; have := iht x; omega
  | eqWord p q _ _ =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval, List.length_singleton]
      omega
  | append p q _ _ =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval, List.length_append]
      omega
  | iter countP initP stepP _ ihi ihs =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval] at ihi ihs ⊢
      have h1 := ihi x
      have h2 := iterEval_length_le stepP ihs x (initP.eval x).1 (countP.eval x).1.length
      omega
  | foldList listP initP stepP _ ihi ihs =>
      intro x
      simp only [WordProg.run, WordProg.steps, WordProg.eval] at ihi ihs ⊢
      have h1 := ihi x
      have h2 := foldListEval_length_le stepP ihs x (initP.eval x).1 0 (decodeList (listP.eval x).1)
      omega

/-- A concrete `WordProg` runs in polynomial time iff its exact step count is bounded by a
`PolyBound` in the input length. -/
def HasPolyTime (p : WordProg) : Prop :=
  ∃ B : PolyBound, ∀ x : Word, p.steps x ≤ B.eval x.length

/-- Every polynomial-time `WordProg` also has polynomially bounded output length. -/
theorem HasPolyTime.output_poly {p : WordProg} (hp : HasPolyTime p) :
    ∃ B : PolyBound, ∀ x : Word, (p.run x).length ≤ B.eval x.length := by
  rcases hp with ⟨B, hB⟩
  refine ⟨(PolyBound.linear 1).add B, fun x => ?_⟩
  have h1 := p.run_length_le x
  have h2 := hB x
  have h3 := (PolyBound.linear 1).eval_add_le B x.length
  simp only [PolyBound.eval_linear, Nat.one_mul] at h3
  omega

/-- Concrete polynomial-time computable function `Word → Word`. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ p : WordProg, HasPolyTime p ∧ ∀ x : Word, p.run x = f x

/-- Concrete deterministic polynomial-time language class `P` over `Word := List Bool`. -/
def InP (A : Word → Bool) : Prop :=
  ∃ p : WordProg, HasPolyTime p ∧ ∀ x : Word, (p.run x).headD false = A x

/-- Concrete nondeterministic polynomial-time language class `NP` over `Word := List Bool`. -/
def InNP (A : Word → Bool) : Prop :=
  ∃ (v : WordProg) (pw : PolyBound),
    HasPolyTime v ∧
      ∀ x : Word,
        A x = true ↔
          ∃ w : Word, w.length ≤ pw.eval x.length ∧ (v.run (pairWord x w)).headD false = true

/-- Concrete polynomial-time many-one reduction `A ≤_m^p B` with explicit output-length bound `p`. -/
def ManyOneReducesWithBound (p : PolyBound) (A B : Word → Bool) : Prop :=
  ∃ r : WordProg,
    HasPolyTime r ∧
      (∀ x : Word, (r.run x).length ≤ p.eval x.length) ∧
      (∀ x : Word, A x = B (r.run x))

/-- Concrete polynomial-time many-one reduction `A ≤_m^p B`. -/
def ManyOneReduces (A B : Word → Bool) : Prop :=
  ∃ p : PolyBound, ManyOneReducesWithBound p A B

/-- Compositional polynomial-time closure rules for every `WordProg` constructor. -/
theorem hasPolyTime_id : HasPolyTime .id :=
  ⟨PolyBound.const 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Constant programs run in constant time. -/
theorem hasPolyTime_const (w : Word) : HasPolyTime (.const w) :=
  ⟨PolyBound.const (w.length + 1), fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Bit-cons runs in constant time. -/
theorem hasPolyTime_cons (b : Bool) : HasPolyTime (.cons b) :=
  ⟨PolyBound.const 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Tail runs in constant time. -/
theorem hasPolyTime_tail : HasPolyTime .tail :=
  ⟨PolyBound.const 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Head-bit inspection runs in constant time. -/
theorem hasPolyTime_headBit : HasPolyTime .headBit :=
  ⟨PolyBound.const 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Emptiness test runs in constant time. -/
theorem hasPolyTime_isEmpty : HasPolyTime .isEmpty :=
  ⟨PolyBound.const 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Pair-tag check runs in linear time. -/
theorem hasPolyTime_isPair : HasPolyTime .isPair :=
  ⟨PolyBound.linear 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- First projection runs in linear time. -/
theorem hasPolyTime_fst : HasPolyTime .fst :=
  ⟨PolyBound.linear 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Second projection runs in linear time. -/
theorem hasPolyTime_snd : HasPolyTime .snd :=
  ⟨PolyBound.linear 1, fun _ => by simp [WordProg.steps, WordProg.eval]⟩

/-- Pairing preserves polynomial time. -/
theorem hasPolyTime_pair {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (.pair p q) := by
  rcases hp with ⟨Bp, hBp⟩
  rcases hq with ⟨Bq, hBq⟩
  rcases (HasPolyTime.output_poly ⟨Bp, hBp⟩) with ⟨Op, hOp⟩
  rcases (HasPolyTime.output_poly ⟨Bq, hBq⟩) with ⟨Oq, hOq⟩
  refine ⟨((Bp.add Bq).add ((Op.add Op).add Oq)).add (PolyBound.const 2), fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  have h1 : (p.eval x).2 ≤ Bp.eval x.length := hBp x
  have h2 : (q.eval x).2 ≤ Bq.eval x.length := hBq x
  have h3 : (p.eval x).1.length ≤ Op.eval x.length := hOp x
  have h4 : (q.eval x).1.length ≤ Oq.eval x.length := hOq x
  have ha := Bp.eval_add_le Bq x.length
  have hb := Op.eval_add_le Op x.length
  have hc := (Op.add Op).eval_add_le Oq x.length
  have hd := (Bp.add Bq).eval_add_le ((Op.add Op).add Oq) x.length
  have he := ((Bp.add Bq).add ((Op.add Op).add Oq)).eval_add_le (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at he
  omega

/-- Composition preserves polynomial time. -/
theorem hasPolyTime_comp {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (.comp p q) := by
  rcases hp with ⟨Bp, hBp⟩
  rcases hq with ⟨Bq, hBq⟩
  rcases (HasPolyTime.output_poly ⟨Bq, hBq⟩) with ⟨Oq, hOq⟩
  refine ⟨(Bq.add (Bp.comp Oq)).add (PolyBound.const 1), fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  have h1 : (q.eval x).2 ≤ Bq.eval x.length := hBq x
  have h2 : (p.eval (q.eval x).1).2 ≤ Bp.eval (q.eval x).1.length := hBp (q.eval x).1
  have h3 : (q.eval x).1.length ≤ Oq.eval x.length := hOq x
  have h4 := Bp.mono h3
  have h5 := Bp.eval_comp_le Oq x.length
  have h6 := Bq.eval_add_le (Bp.comp Oq) x.length
  have h7 := (Bq.add (Bp.comp Oq)).eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at h7
  omega

/-- Branching preserves polynomial time. -/
theorem hasPolyTime_cond {c t e : WordProg}
    (hc : HasPolyTime c) (ht : HasPolyTime t) (he : HasPolyTime e) :
    HasPolyTime (.cond c t e) := by
  rcases hc with ⟨Bc, hBc⟩
  rcases ht with ⟨Bt, hBt⟩
  rcases he with ⟨Be, hBe⟩
  refine ⟨(Bc.add (Bt.add Be)).add (PolyBound.const 1), fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  have h1 : (c.eval x).2 ≤ Bc.eval x.length := hBc x
  have h2 : (t.eval x).2 ≤ Bt.eval x.length := hBt x
  have h3 : (e.eval x).2 ≤ Be.eval x.length := hBe x
  have ha := Bt.eval_add_le Be x.length
  have hb := Bc.eval_add_le (Bt.add Be) x.length
  have hd := (Bc.add (Bt.add Be)).eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hd
  cases (c.eval x).1.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

/-- Word equality preserves polynomial time. -/
theorem hasPolyTime_eqWord {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (.eqWord p q) := by
  rcases hp with ⟨Bp, hBp⟩
  rcases hq with ⟨Bq, hBq⟩
  rcases (HasPolyTime.output_poly ⟨Bp, hBp⟩) with ⟨Op, hOp⟩
  rcases (HasPolyTime.output_poly ⟨Bq, hBq⟩) with ⟨Oq, hOq⟩
  refine ⟨((Bp.add Bq).add (Op.add Oq)).add (PolyBound.const 1), fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  have h1 : (p.eval x).2 ≤ Bp.eval x.length := hBp x
  have h2 : (q.eval x).2 ≤ Bq.eval x.length := hBq x
  have h3 : (p.eval x).1.length ≤ Op.eval x.length := hOp x
  have h4 : (q.eval x).1.length ≤ Oq.eval x.length := hOq x
  have ha := Bp.eval_add_le Bq x.length
  have hb := Op.eval_add_le Oq x.length
  have hc := (Bp.add Bq).eval_add_le (Op.add Oq) x.length
  have hd := ((Bp.add Bq).add (Op.add Oq)).eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hd
  omega

/-- Word concatenation preserves polynomial time. -/
theorem hasPolyTime_append {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (.append p q) := by
  rcases hp with ⟨Bp, hBp⟩
  rcases hq with ⟨Bq, hBq⟩
  rcases (HasPolyTime.output_poly ⟨Bp, hBp⟩) with ⟨Op, hOp⟩
  rcases (HasPolyTime.output_poly ⟨Bq, hBq⟩) with ⟨Oq, hOq⟩
  refine ⟨((Bp.add Bq).add (Op.add Oq)).add (PolyBound.const 1), fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  have h1 : (p.eval x).2 ≤ Bp.eval x.length := hBp x
  have h2 : (q.eval x).2 ≤ Bq.eval x.length := hBq x
  have h3 : (p.eval x).1.length ≤ Op.eval x.length := hOp x
  have h4 : (q.eval x).1.length ≤ Oq.eval x.length := hOq x
  have ha := Bp.eval_add_le Bq x.length
  have hb := Op.eval_add_le Oq x.length
  have hc := (Bp.add Bq).eval_add_le (Op.add Oq) x.length
  have hd := ((Bp.add Bq).add (Op.add Oq)).eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hd
  omega

private theorem iterEval_steps_le {stepP : WordProg} {Bs : PolyBound}
    (hstep : ∀ y, stepP.steps y ≤ Bs.eval y.length)
    (x acc0 : Word) (M K : Nat)
    (hstate : ∀ t, t ≤ K → (iterState stepP x acc0 t).length ≤ M) :
    ∀ k, k ≤ K →
      (iterEval stepP.eval x k acc0).2 ≤
        k * (Bs.eval (2 * K + 2 * M + x.length + 4) + 2 * K + 2 * M + x.length + 5)
  | 0, _ => by simp [iterEval]
  | k + 1, hk => by
      simp only [iterEval]
      have ih := iterEval_steps_le hstep x acc0 M K hstate k (by omega)
      have hst : (iterEval stepP.eval x k acc0).1.length ≤ M := by
        rw [iterEval_fst]
        exact hstate k (by omega)
      let arg := pairWord (unaryWord k) (pairWord (iterEval stepP.eval x k acc0).1 x)
      have harg_len : arg.length ≤ 2 * K + 2 * M + x.length + 4 := by
        simp only [arg, pairWord_length, unaryWord_length]
        omega
      have hs : (stepP.eval arg).2 ≤ Bs.eval (2 * K + 2 * M + x.length + 4) :=
        Nat.le_trans (hstep arg) (Bs.mono harg_len)
      dsimp only [arg] at hs
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Bounded-state iteration preserves polynomial time: if the iteration count, initial state,
and every intermediate accumulator `iterState` are polynomially bounded in `x.length`, then
`WordProg.iter countP initP stepP` runs in polynomial time. -/
theorem hasPolyTime_iter {countP initP stepP : WordProg}
    (hcount : HasPolyTime countP) (hinit : HasPolyTime initP) (hstep : HasPolyTime stepP)
    (hstate : ∃ B : PolyBound, ∀ x t, t ≤ (countP.run x).length →
      (iterState stepP x (initP.run x) t).length ≤ B.eval x.length) :
    HasPolyTime (.iter countP initP stepP) := by
  rcases hcount with ⟨Bc, hBc⟩
  rcases hinit with ⟨Bi, hBi⟩
  rcases hstep with ⟨Bs, hBs⟩
  rcases (HasPolyTime.output_poly ⟨Bc, hBc⟩) with ⟨Oc, hOc⟩
  rcases hstate with ⟨Bm, hBm⟩
  let argB : PolyBound :=
    ((Oc.add Oc).add (Bm.add Bm)).add ((PolyBound.linear 1).add (PolyBound.const 5))
  let perStep : PolyBound := (Bs.comp argB).add argB
  let total : PolyBound := ((Bc.add Bi).add (Oc.mul perStep)).add (PolyBound.const 1)
  refine ⟨total, fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  let K := (countP.eval x).1.length
  let M := Bm.eval x.length
  have hK : K ≤ Oc.eval x.length := hOc x
  have hit := iterEval_steps_le hBs x (initP.eval x).1 M K (fun t ht => hBm x t ht) K (Nat.le_refl K)
  have harg : 2 * K + 2 * M + x.length + 5 ≤ argB.eval x.length := by
    have h1 := Oc.eval_add_le Oc x.length
    have h2 := Bm.eval_add_le Bm x.length
    have h3 := (Oc.add Oc).eval_add_le (Bm.add Bm) x.length
    have h4 := (PolyBound.linear 1).eval_add_le (PolyBound.const 5) x.length
    have h5 := ((Oc.add Oc).add (Bm.add Bm)).eval_add_le
      ((PolyBound.linear 1).add (PolyBound.const 5)) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at h4
    dsimp only [argB, K, M] at h5 ⊢
    omega
  have hstep_b : Bs.eval (2 * K + 2 * M + x.length + 4) + 2 * K + 2 * M + x.length + 5 ≤
      perStep.eval x.length := by
    have h1 : Bs.eval (2 * K + 2 * M + x.length + 4) ≤ Bs.eval (argB.eval x.length) :=
      Bs.mono (by omega)
    have h2 := Bs.eval_comp_le argB x.length
    have h3 := (Bs.comp argB).eval_add_le argB x.length
    dsimp only [perStep] at h3 ⊢
    omega
  have hprod : K * (Bs.eval (2 * K + 2 * M + x.length + 4) + 2 * K + 2 * M + x.length + 5) ≤
      (Oc.mul perStep).eval x.length := by
    rw [← Oc.eval_mul_eq perStep x.length]
    exact Nat.mul_le_mul hK hstep_b
  have h1 : (countP.eval x).2 ≤ Bc.eval x.length := hBc x
  have h2 : (initP.eval x).2 ≤ Bi.eval x.length := hBi x
  have ha := Bc.eval_add_le Bi x.length
  have hb := (Bc.add Bi).eval_add_le (Oc.mul perStep) x.length
  have hc := ((Bc.add Bi).add (Oc.mul perStep)).eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hc
  dsimp only [total, K, M] at hit hprod hc ⊢
  omega

private theorem foldListEval_steps_le {stepP : WordProg} {Bs : PolyBound}
    (hstep : ∀ y, stepP.steps y ≤ Bs.eval y.length)
    (x initAcc : Word) (E M L : Nat) :
    ∀ (idx : Nat) (es : List Word),
      idx + es.length ≤ L →
      (∀ e ∈ es, e.length ≤ E) →
      (∀ suf : List Word, ∀ i : Nat,
        (∃ pref : List Word, pref ++ suf = es ∧ i = idx + pref.length) →
        (foldListState stepP x initAcc i suf).length ≤ M) →
      (foldListEval stepP.eval x initAcc idx es).2 ≤
        es.length * (Bs.eval (2 * L + 2 * E + 2 * M + x.length + 6) +
          2 * L + 2 * E + 2 * M + x.length + 7)
  | _, [], _, _, _ => by simp [foldListEval]
  | idx, e :: es, hlen, he, hst => by
      simp only [foldListEval, List.length_cons] at hlen ⊢
      have ih := foldListEval_steps_le hstep x initAcc E M L (idx + 1) es (by omega)
        (fun u hu => he u (by simp [hu]))
        (fun suf i ⟨pref, hp, hi⟩ => hst suf i ⟨e :: pref, by simp [hp], by simp [hi]; omega⟩)
      have hacc_len : (foldListEval stepP.eval x initAcc (idx + 1) es).1.length ≤ M := by
        rw [foldListEval_fst]
        exact hst es (idx + 1) ⟨[e], rfl, rfl⟩
      have he_len : e.length ≤ E := he e (by simp)
      let arg := pairWord (unaryWord idx)
        (pairWord e (pairWord (foldListEval stepP.eval x initAcc (idx + 1) es).1 x))
      have harg_len : arg.length ≤ 2 * L + 2 * E + 2 * M + x.length + 6 := by
        simp only [arg, pairWord_length, unaryWord_length]
        omega
      have hs : (stepP.eval arg).2 ≤ Bs.eval (2 * L + 2 * E + 2 * M + x.length + 6) :=
        Nat.le_trans (hstep arg) (Bs.mono harg_len)
      dsimp only [arg] at hs
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Bounded-state list fold preserves polynomial time: if the list word, initial accumulator,
and every intermediate suffix accumulator `foldListState` are polynomially bounded in `x.length`,
then `WordProg.foldList listP initP stepP` runs in polynomial time. -/
theorem hasPolyTime_foldList {listP initP stepP : WordProg}
    (hlist : HasPolyTime listP) (hinit : HasPolyTime initP) (hstep : HasPolyTime stepP)
    (hstate : ∃ B : PolyBound, ∀ x suf i,
      (∃ pref, pref ++ suf = decodeList (listP.run x) ∧ i = pref.length) →
      (foldListState stepP x (initP.run x) i suf).length ≤ B.eval x.length) :
    HasPolyTime (.foldList listP initP stepP) := by
  rcases hlist with ⟨Bl, hBl⟩
  rcases hinit with ⟨Bi, hBi⟩
  rcases hstep with ⟨Bs, hBs⟩
  rcases (HasPolyTime.output_poly ⟨Bl, hBl⟩) with ⟨Ol, hOl⟩
  rcases hstate with ⟨Bm, hBm⟩
  let fourOl : PolyBound := (Ol.add Ol).add (Ol.add Ol)
  let argB : PolyBound :=
    (fourOl.add (Bm.add Bm)).add ((PolyBound.linear 1).add (PolyBound.const 7))
  let perStep : PolyBound := (Bs.comp argB).add argB
  let total : PolyBound := (((Bl.add Bi).add Ol).add (Ol.mul perStep)).add (PolyBound.const 1)
  refine ⟨total, fun x => ?_⟩
  simp only [WordProg.steps, WordProg.eval]
  let lw := (listP.eval x).1
  let es := decodeList lw
  let M := Bm.eval x.length
  have hlw : lw.length ≤ Ol.eval x.length := hOl x
  have hes_len : es.length ≤ lw.length := by
    have := decodeList_length_le lw
    dsimp only [es]
    omega
  have hf := foldListEval_steps_le hBs x (initP.eval x).1 lw.length M lw.length 0 es
    (by omega) (fun e he => mem_decodeList_length_le lw e he)
    (fun suf i ⟨pref, hp, hi⟩ => hBm x suf i ⟨pref, hp, by omega⟩)
  have harg : 2 * lw.length + 2 * lw.length + 2 * M + x.length + 7 ≤ argB.eval x.length := by
    have h1 := Ol.eval_add_le Ol x.length
    have h2 := (Ol.add Ol).eval_add_le (Ol.add Ol) x.length
    have h3 := Bm.eval_add_le Bm x.length
    have h4 := fourOl.eval_add_le (Bm.add Bm) x.length
    have h5 := (PolyBound.linear 1).eval_add_le (PolyBound.const 7) x.length
    have h6 := (fourOl.add (Bm.add Bm)).eval_add_le
      ((PolyBound.linear 1).add (PolyBound.const 7)) x.length
    simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at h5
    dsimp only [argB, fourOl, lw, M] at hlw h4 h6 ⊢
    omega
  have hstep_b : Bs.eval (2 * lw.length + 2 * lw.length + 2 * M + x.length + 6) +
      2 * lw.length + 2 * lw.length + 2 * M + x.length + 7 ≤ perStep.eval x.length := by
    have h1 : Bs.eval (2 * lw.length + 2 * lw.length + 2 * M + x.length + 6) ≤
        Bs.eval (argB.eval x.length) := Bs.mono (by omega)
    have h2 := Bs.eval_comp_le argB x.length
    have h3 := (Bs.comp argB).eval_add_le argB x.length
    dsimp only [perStep] at h3 ⊢
    omega
  have hprod : es.length * (Bs.eval (2 * lw.length + 2 * lw.length + 2 * M + x.length + 6) +
      2 * lw.length + 2 * lw.length + 2 * M + x.length + 7) ≤ (Ol.mul perStep).eval x.length := by
    rw [← Ol.eval_mul_eq perStep x.length]
    exact Nat.mul_le_mul (Nat.le_trans hes_len hlw) hstep_b
  have h1 : (listP.eval x).2 ≤ Bl.eval x.length := hBl x
  have h2 : (initP.eval x).2 ≤ Bi.eval x.length := hBi x
  have ha := Bl.eval_add_le Bi x.length
  have hb := (Bl.add Bi).eval_add_le Ol x.length
  have hc := ((Bl.add Bi).add Ol).eval_add_le (Ol.mul perStep) x.length
  have hd := (((Bl.add Bi).add Ol).add (Ol.mul perStep)).eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hd
  dsimp only [total, lw, es, M] at hf hprod hlw hd ⊢
  omega

/-- Elementary polynomial-time closure: `ManyOneReduces A B` pulls `InP` back from `B` to `A`. -/
theorem manyOne_inP_of_inP {A B : Word → Bool} (hred : ManyOneReduces A B) (hB : InP B) :
    InP A := by
  rcases hred with ⟨_, r, hr, _, hspec⟩
  rcases hB with ⟨p, hp, hpSpec⟩
  refine ⟨.comp p r, hasPolyTime_comp hp hr, fun x => ?_⟩
  change (p.run (r.run x)).headD false = A x
  rw [hpSpec (r.run x), hspec x]

/-- Complementation preserves `InP`. -/
theorem inP_compl {A : Word → Bool} (hA : InP A) : InP (fun x => !A x) := by
  rcases hA with ⟨p, hp, hspec⟩
  refine ⟨.cond p (.const [false]) (.const [true]),
    hasPolyTime_cond hp (hasPolyTime_const [false]) (hasPolyTime_const [true]), fun x => ?_⟩
  simp only [WordProg.run, WordProg.eval]
  have hx := hspec x
  simp only [WordProg.run] at hx
  rw [hx]
  cases A x <;> rfl

/-- Every `InP` language belongs to `InNP` (ignoring the witness). -/
theorem inP_subset_inNP {A : Word → Bool} (hA : InP A) : InNP A := by
  rcases hA with ⟨p, hp, hspec⟩
  refine ⟨.comp p .fst, PolyBound.const 0, hasPolyTime_comp hp hasPolyTime_fst, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨[], by simp, ?_⟩
    simp only [WordProg.run, WordProg.eval, fstWord_pairWord]
    exact (hspec x).trans hx
  · rintro ⟨w, _, hw⟩
    simp only [WordProg.run, WordProg.eval, fstWord_pairWord] at hw
    exact (hspec x).symm.trans hw

/-! ### Reusable `WordProg` Combinators and Polynomial-Time Closure Lemmas -/

/-- Projection of loop index inside `WordProg.iter` step programs. -/
def iterIdx : WordProg := .fst

/-- Projection of accumulator inside `WordProg.iter` step programs. -/
def iterAcc : WordProg := .comp .fst .snd

/-- Projection of original input inside `WordProg.iter` step programs. -/
def iterOrig : WordProg := .comp .snd .snd

/-- Projection of element index inside `WordProg.foldList` step programs. -/
def foldIdx : WordProg := .fst

/-- Projection of current list element inside `WordProg.foldList` step programs. -/
def foldElem : WordProg := .comp .fst .snd

/-- Projection of tail accumulator inside `WordProg.foldList` step programs. -/
def foldAcc : WordProg := .comp .fst (.comp .snd .snd)

/-- Projection of original input inside `WordProg.foldList` step programs. -/
def foldOrig : WordProg := .comp .snd (.comp .snd .snd)

/-- `iterIdx` runs in polynomial time. -/
theorem hasPolyTime_iterIdx : HasPolyTime iterIdx := hasPolyTime_fst

/-- `iterAcc` runs in polynomial time. -/
theorem hasPolyTime_iterAcc : HasPolyTime iterAcc :=
  hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd

/-- `iterOrig` runs in polynomial time. -/
theorem hasPolyTime_iterOrig : HasPolyTime iterOrig :=
  hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd

/-- `foldIdx` runs in polynomial time. -/
theorem hasPolyTime_foldIdx : HasPolyTime foldIdx := hasPolyTime_fst

/-- `foldElem` runs in polynomial time. -/
theorem hasPolyTime_foldElem : HasPolyTime foldElem :=
  hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd

/-- `foldAcc` runs in polynomial time. -/
theorem hasPolyTime_foldAcc : HasPolyTime foldAcc :=
  hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)

/-- `foldOrig` runs in polynomial time. -/
theorem hasPolyTime_foldOrig : HasPolyTime foldOrig :=
  hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)

/-- Simplification rules for `WordProg.run` on basic constructors. -/
@[simp] theorem run_id (x : Word) : WordProg.id.run x = x := rfl

/-- `const` returns its fixed word. -/
@[simp] theorem run_const (w x : Word) : (WordProg.const w).run x = w := rfl

/-- `cons` prepends a bit. -/
@[simp] theorem run_cons (b : Bool) (x : Word) : (WordProg.cons b).run x = b :: x := rfl

/-- `tail` drops the first bit. -/
@[simp] theorem run_tail (x : Word) : WordProg.tail.run x = x.tail := rfl

/-- `headBit` reads the head bit with `false` default. -/
@[simp] theorem run_headBit (x : Word) : WordProg.headBit.run x = [x.headD false] := rfl

/-- `isEmpty` tests word emptiness. -/
@[simp] theorem run_isEmpty (x : Word) : WordProg.isEmpty.run x = [x.isEmpty] := rfl

/-- `isPair` tests pair structure. -/
@[simp] theorem run_isPair (x : Word) : WordProg.isPair.run x = [isPairWord x] := rfl

/-- `fst` projects the first component. -/
@[simp] theorem run_fst (x : Word) : WordProg.fst.run x = fstWord x := rfl

/-- `snd` projects the second component. -/
@[simp] theorem run_snd (x : Word) : WordProg.snd.run x = sndWord x := rfl

/-- `pair` runs both subprograms and pairs their outputs. -/
@[simp] theorem run_pair (p q : WordProg) (x : Word) :
    (WordProg.pair p q).run x = pairWord (p.run x) (q.run x) := rfl

/-- `comp` composes two `WordProg`s. -/
@[simp] theorem run_comp (p q : WordProg) (x : Word) :
    (WordProg.comp p q).run x = p.run (q.run x) := rfl

/-- `cond` branches on the head bit of its condition program. -/
@[simp] theorem run_cond (c t e : WordProg) (x : Word) :
    (WordProg.cond c t e).run x = if (c.run x).headD false then t.run x else e.run x := by
  simp only [WordProg.run, WordProg.eval]
  split <;> simp_all

/-- `eqWord` tests word equality. -/
@[simp] theorem run_eqWord (p q : WordProg) (x : Word) :
    (WordProg.eqWord p q).run x = [p.run x == q.run x] := rfl

/-- `append` concatenates two outputs. -/
@[simp] theorem run_append (p q : WordProg) (x : Word) :
    (WordProg.append p q).run x = p.run x ++ q.run x := rfl

/-- `iter` computes `iterState` for `(countP.run x).length` steps. -/
@[simp] theorem run_iter (countP initP stepP : WordProg) (x : Word) :
    (WordProg.iter countP initP stepP).run x =
      iterState stepP x (initP.run x) (countP.run x).length := by
  simp only [WordProg.run, WordProg.eval]
  exact iterEval_fst stepP x (initP.eval x).1 (countP.eval x).1.length

/-- `foldList` computes `foldListState` over `decodeList (listP.run x)`. -/
@[simp] theorem run_foldList (listP initP stepP : WordProg) (x : Word) :
    (WordProg.foldList listP initP stepP).run x =
      foldListState stepP x (initP.run x) 0 (decodeList (listP.run x)) := by
  simp only [WordProg.run, WordProg.eval]
  exact foldListEval_fst stepP x (initP.eval x).1 0 (decodeList (listP.eval x).1)

/-- Boolean negation combinator on a `WordProg` predicate. -/
def progNot (p : WordProg) : WordProg :=
  .cond p (.const [false]) (.const [true])

/-- Boolean conjunction combinator on two `WordProg` predicates. -/
def progAnd (p q : WordProg) : WordProg :=
  .cond p q (.const [false])

/-- Boolean disjunction combinator on two `WordProg` predicates. -/
def progOr (p q : WordProg) : WordProg :=
  .cond p (.const [true]) q

/-- `progNot` preserves polynomial time. -/
theorem hasPolyTime_progNot {p : WordProg} (hp : HasPolyTime p) : HasPolyTime (progNot p) :=
  hasPolyTime_cond hp (hasPolyTime_const [false]) (hasPolyTime_const [true])

/-- `progAnd` preserves polynomial time. -/
theorem hasPolyTime_progAnd {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progAnd p q) :=
  hasPolyTime_cond hp hq (hasPolyTime_const [false])

/-- `progOr` preserves polynomial time. -/
theorem hasPolyTime_progOr {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progOr p q) :=
  hasPolyTime_cond hp (hasPolyTime_const [true]) hq

/-- Semantics of `progNot`. -/
@[simp] theorem run_progNot (p : WordProg) (x : Word) :
    (progNot p).run x = [!((p.run x).headD false)] := by
  simp only [progNot, run_cond, run_const]
  cases (p.run x).headD false <;> rfl

/-- Semantics of `progAnd`. -/
@[simp] theorem run_progAnd_head (p q : WordProg) (x : Word) :
    ((progAnd p q).run x).headD false = ((p.run x).headD false && (q.run x).headD false) := by
  simp only [progAnd, run_cond, run_const]
  cases (p.run x).headD false <;> rfl

/-- Semantics of `progOr`. -/
@[simp] theorem run_progOr_head (p q : WordProg) (x : Word) :
    ((progOr p q).run x).headD false = ((p.run x).headD false || (q.run x).headD false) := by
  simp only [progOr, run_cond, run_const]
  cases (p.run x).headD false <;> rfl

/-- `WordProg` computing `unaryWord (p.run x).length`. -/
def progUnaryLen (p : WordProg) : WordProg :=
  .iter p (.const []) (.comp (.cons true) iterAcc)

private theorem iterState_unaryLen (x : Word) :
    ∀ t : Nat, iterState (.comp (.cons true) iterAcc) x [] t = unaryWord t
  | 0 => rfl
  | t + 1 => by
      have ih := iterState_unaryLen x t
      simp only [iterState, run_comp, run_cons, iterAcc, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord] at ih ⊢
      rw [ih]
      simp [unaryWord, List.replicate_succ]

/-- `progUnaryLen p` computes `unaryWord (p.run x).length`. -/
@[simp] theorem run_progUnaryLen (p : WordProg) (x : Word) :
    (progUnaryLen p).run x = unaryWord (p.run x).length := by
  simp only [progUnaryLen, run_iter, run_const]
  exact iterState_unaryLen x (p.run x).length

/-- `progUnaryLen` preserves polynomial time. -/
theorem hasPolyTime_progUnaryLen {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progUnaryLen p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  refine hasPolyTime_iter hp (hasPolyTime_const [])
    (hasPolyTime_comp (hasPolyTime_cons true) hasPolyTime_iterAcc) ⟨Op, fun x t ht => ?_⟩
  rw [run_const, iterState_unaryLen, unaryWord_length]
  exact Nat.le_trans ht (hOp x)

/-- `WordProg` multiplying two unary lengths: outputs `unaryWord (|p x| * |q x|)`. -/
def progUnaryMul (p q : WordProg) : WordProg :=
  .iter p (.const []) (.append (.comp q iterOrig) iterAcc)

private theorem iterState_unaryMul (q : WordProg) (x : Word) :
    ∀ t : Nat,
      iterState (.append (.comp q iterOrig) iterAcc) x [] t =
        (List.replicate t (q.run x)).flatten
  | 0 => rfl
  | t + 1 => by
      have ih := iterState_unaryMul q x t
      simp only [iterState, run_append, run_comp, iterOrig, iterAcc, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord] at ih ⊢
      rw [ih, List.replicate_succ, List.flatten_cons]

/-- Length of `progUnaryMul p q` is `(p.run x).length * (q.run x).length`. -/
theorem run_progUnaryMul_unary {p q : WordProg} {x : Word} {a b : Nat}
    (hp : p.run x = unaryWord a) (hq : q.run x = unaryWord b) :
    (progUnaryMul p q).run x = unaryWord (a * b) := by
  simp only [progUnaryMul, run_iter, run_const, hp, unaryWord_length]
  rw [iterState_unaryMul q x a, hq]
  clear hp hq
  induction a with
  | zero => simp [unaryWord]
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, unaryWord_add, Nat.succ_mul, Nat.add_comm]

/-- `progUnaryMul` preserves polynomial time. -/
theorem hasPolyTime_progUnaryMul {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progUnaryMul p q) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  rcases hq.output_poly with ⟨Oq, hOq⟩
  refine hasPolyTime_iter hp (hasPolyTime_const [])
    (hasPolyTime_append (hasPolyTime_comp hq hasPolyTime_iterOrig) hasPolyTime_iterAcc)
    ⟨Op.mul Oq, fun x t ht => ?_⟩
  rw [run_const, iterState_unaryMul]
  have hlen : ((List.replicate t (q.run x)).flatten).length = t * (q.run x).length := by
    clear ht
    induction t with
    | zero => simp
    | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul,
          Nat.add_comm]
  rw [hlen, ← Op.eval_mul_eq Oq x.length]
  exact Nat.mul_le_mul (Nat.le_trans ht (hOp x)) (hOq x)

/-- `WordProg` computing `unaryWord (|p x| ^ d)` for a fixed constant exponent `d`. -/
def progUnaryPow : Nat → WordProg → WordProg
  | 0, _ => .const [true]
  | d + 1, p => progUnaryMul p (progUnaryPow d p)

/-- `progUnaryPow d p` computes `unaryWord (a ^ d)` on unary inputs. -/
theorem run_progUnaryPow_unary {p : WordProg} {x : Word} {a : Nat}
    (hp : p.run x = unaryWord a) :
    ∀ d : Nat, (progUnaryPow d p).run x = unaryWord (a ^ d)
  | 0 => rfl
  | d + 1 => by
      simp only [progUnaryPow]
      rw [run_progUnaryMul_unary hp (run_progUnaryPow_unary hp d), Nat.pow_succ, Nat.mul_comm]

/-- `progUnaryPow d` preserves polynomial time for every fixed `d : Nat`. -/
theorem hasPolyTime_progUnaryPow {p : WordProg} (hp : HasPolyTime p) :
    ∀ d : Nat, HasPolyTime (progUnaryPow d p)
  | 0 => hasPolyTime_const [true]
  | d + 1 => hasPolyTime_progUnaryMul hp (hasPolyTime_progUnaryPow hp d)

/-- `WordProg` computing `unaryWord (B.eval (p.run x).length)` for any fixed `PolyBound` `B`. -/
def progPolyBound (B : PolyBound) (p : WordProg) : WordProg :=
  progUnaryMul (.const (unaryWord B.coeff)) (progUnaryPow B.deg (.comp (.cons true) (progUnaryLen p)))

/-- `progPolyBound B p` computes `unaryWord (B.eval (p.run x).length)`. -/
@[simp] theorem run_progPolyBound (B : PolyBound) (p : WordProg) (x : Word) :
    (progPolyBound B p).run x = unaryWord (B.eval (p.run x).length) := by
  have h1 : (WordProg.comp (.cons true) (progUnaryLen p)).run x =
      unaryWord ((p.run x).length + 1) := by
    simp [unaryWord, List.replicate_succ]
  exact run_progUnaryMul_unary (run_const _ x) (run_progUnaryPow_unary h1 B.deg)

/-- `progPolyBound B` preserves polynomial time for every fixed `PolyBound` `B`. -/
theorem hasPolyTime_progPolyBound (B : PolyBound) {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progPolyBound B p) :=
  hasPolyTime_progUnaryMul (hasPolyTime_const _)
    (hasPolyTime_progUnaryPow (hasPolyTime_comp (hasPolyTime_cons true)
      (hasPolyTime_progUnaryLen hp)) B.deg)

/-- `WordProg` reversing a raw binary word `p.run x`. -/
def progReverse (p : WordProg) : WordProg :=
  .comp .snd
    (.iter p (.pair p (.const []))
      (.pair (.comp .tail (.comp .fst iterAcc))
        (.cond (.comp .headBit (.comp .fst iterAcc))
          (.comp (.cons true) (.comp .snd iterAcc))
          (.comp (.cons false) (.comp .snd iterAcc)))))

private theorem iterState_reverse (x : Word) :
    ∀ (t : Nat) (rem acc : Word), t ≤ rem.length →
      iterState
        (.pair (.comp .tail (.comp .fst iterAcc))
          (.cond (.comp .headBit (.comp .fst iterAcc))
            (.comp (.cons true) (.comp .snd iterAcc))
            (.comp (.cons false) (.comp .snd iterAcc))))
        x (pairWord rem acc) t =
      pairWord (rem.drop t) ((rem.take t).reverse ++ acc)
  | 0, rem, acc, _ => by simp [iterState]
  | t + 1, rem, acc, ht => by
      simp only [iterState]
      rw [iterState_reverse x t rem acc (by omega)]
      simp only [run_pair, run_comp, iterAcc, run_fst, run_snd, fstWord_pairWord,
        sndWord_pairWord, run_tail, run_cond, run_headBit, run_cons, List.headD_cons]
      have hdrop : rem.drop t = rem[t] :: rem.drop (t + 1) := List.drop_eq_getElem_cons (by omega)
      have htake : rem.take (t + 1) = rem.take t ++ [rem[t]] := List.take_succ_eq_append_getElem (by omega)
      rw [hdrop, htake, List.reverse_append]
      cases hbit : rem[t] <;> simp

/-- `progReverse p` reverses `p.run x`. -/
@[simp] theorem run_progReverse (p : WordProg) (x : Word) :
    (progReverse p).run x = (p.run x).reverse := by
  simp only [progReverse, run_comp, run_snd, run_iter, run_pair, run_const]
  rw [iterState_reverse x (p.run x).length (p.run x) [] (Nat.le_refl _)]
  simp

/-- `progReverse` preserves polynomial time. -/
theorem hasPolyTime_progReverse {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progReverse p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  let stepP : WordProg :=
    .pair (.comp .tail (.comp .fst iterAcc))
      (.cond (.comp .headBit (.comp .fst iterAcc))
        (.comp (.cons true) (.comp .snd iterAcc))
        (.comp (.cons false) (.comp .snd iterAcc)))
  have hstep : HasPolyTime stepP :=
    hasPolyTime_pair
      (hasPolyTime_comp hasPolyTime_tail (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc))
      (hasPolyTime_cond
        (hasPolyTime_comp hasPolyTime_headBit (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc))
        (hasPolyTime_comp (hasPolyTime_cons true) (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc))
        (hasPolyTime_comp (hasPolyTime_cons false) (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)))
  refine hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_iter hp (hasPolyTime_pair hp (hasPolyTime_const [])) hstep
      ⟨(Op.add Op).add (PolyBound.const 2), fun x t ht => ?_⟩)
  simp only [run_pair, run_const]
  rw [iterState_reverse x t (p.run x) [] ht, pairWord_length]
  simp only [List.length_drop, List.length_append, List.length_reverse, List.length_take,
    List.length_nil]
  have h1 := hOp x
  have ha := Op.eval_add_le Op x.length
  have hb := (Op.add Op).eval_add_le (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at hb
  omega

/-- `WordProg` computing `[(wordP.run x).getD (idxP.run x).length false]`. -/
def progGetBit (idxP wordP : WordProg) : WordProg :=
  .comp .headBit (.iter idxP wordP (.comp .tail iterAcc))

private theorem iterState_drop (x w : Word) :
    ∀ t : Nat, iterState (.comp .tail iterAcc) x w t = w.drop t
  | 0 => rfl
  | t + 1 => by
      rw [iterState, iterState_drop x w t]
      simp [iterAcc, List.tail_drop]

/-- `progGetBit idxP wordP` extracts the `|(idxP.run x)|`-th bit of `wordP.run x`. -/
@[simp] theorem run_progGetBit (idxP wordP : WordProg) (x : Word) :
    (progGetBit idxP wordP).run x = [(wordP.run x).getD (idxP.run x).length false] := by
  simp only [progGetBit, run_comp, run_headBit, run_iter]
  rw [iterState_drop]
  generalize wordP.run x = w
  generalize (idxP.run x).length = k
  induction k generalizing w with
  | zero => cases w <;> rfl
  | succ k ih =>
      cases w with
      | nil => rfl
      | cons b bs => exact ih bs

/-- `progGetBit` preserves polynomial time. -/
theorem hasPolyTime_progGetBit {idxP wordP : WordProg}
    (hi : HasPolyTime idxP) (hw : HasPolyTime wordP) :
    HasPolyTime (progGetBit idxP wordP) := by
  rcases hw.output_poly with ⟨Ow, hOw⟩
  refine hasPolyTime_comp hasPolyTime_headBit
    (hasPolyTime_iter hi hw (hasPolyTime_comp hasPolyTime_tail hasPolyTime_iterAcc)
      ⟨Ow, fun x t _ => ?_⟩)
  rw [iterState_drop, List.length_drop]
  exact Nat.le_trans (Nat.sub_le _ _) (hOw x)

/-- `WordProg` padding `wordP.run x` with `false`s up to `(lenP.run x).length` and flipping every bit. -/
def progPadNot (lenP wordP : WordProg) : WordProg :=
  progReverse
    (.comp .snd
      (.iter lenP (.pair wordP (.const []))
        (.pair (.comp .tail (.comp .fst iterAcc))
          (.cond (.comp .headBit (.comp .fst iterAcc))
            (.comp (.cons false) (.comp .snd iterAcc))
            (.comp (.cons true) (.comp .snd iterAcc))))))

/-- Pure specification of `progPadNot`: length `m` word whose `j`-th bit is `!(w.getD j false)`. -/
def padNotWord (m : Nat) (w : Word) : Word :=
  (List.range m).map (fun j => !(w.getD j false))

/-- Length of `padNotWord m w` is `m`. -/
@[simp] theorem padNotWord_length (m : Nat) (w : Word) : (padNotWord m w).length = m := by
  simp [padNotWord]

/-- For every `j < m`, `(padNotWord m w).getD j false = !(w.getD j false)`. -/
theorem padNotWord_getD {m j : Nat} (w : Word) (hj : j < m) :
    (padNotWord m w).getD j false = !(w.getD j false) := by
  simp [padNotWord, List.getD, hj]

private theorem iterState_padNot (x : Word) :
    ∀ (t : Nat) (w : Word),
      iterState
        (.pair (.comp .tail (.comp .fst iterAcc))
          (.cond (.comp .headBit (.comp .fst iterAcc))
            (.comp (.cons false) (.comp .snd iterAcc))
            (.comp (.cons true) (.comp .snd iterAcc))))
        x (pairWord w []) t =
      pairWord (w.drop t) (padNotWord t w).reverse
  | 0, w => by simp [iterState, padNotWord]
  | t + 1, w => by
      simp only [iterState]
      rw [iterState_padNot x t w]
      simp only [run_pair, run_comp, iterAcc, run_fst, run_snd, fstWord_pairWord,
        sndWord_pairWord, run_tail, run_cond, run_headBit, run_cons, List.headD_cons,
        List.tail_drop]
      have hhd : (w.drop t).headD false = w.getD t false := by
        induction t generalizing w with
        | zero => cases w <;> rfl
        | succ k ih =>
            cases w with
            | nil => rfl
            | cons b bs => exact ih bs
      rw [hhd]
      simp only [padNotWord, List.range_succ, List.map_append, List.map_singleton,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
      cases w.getD t false <;> rfl

/-- `progPadNot lenP wordP` computes `padNotWord (lenP.run x).length (wordP.run x)`. -/
@[simp] theorem run_progPadNot (lenP wordP : WordProg) (x : Word) :
    (progPadNot lenP wordP).run x = padNotWord (lenP.run x).length (wordP.run x) := by
  simp only [progPadNot, run_progReverse, run_comp, run_snd, run_iter, run_pair, run_const]
  rw [iterState_padNot, sndWord_pairWord, List.reverse_reverse]

/-- `progPadNot` preserves polynomial time. -/
theorem hasPolyTime_progPadNot {lenP wordP : WordProg}
    (hl : HasPolyTime lenP) (hw : HasPolyTime wordP) :
    HasPolyTime (progPadNot lenP wordP) := by
  rcases hl.output_poly with ⟨Ol, hOl⟩
  rcases hw.output_poly with ⟨Ow, hOw⟩
  let stepP : WordProg :=
    .pair (.comp .tail (.comp .fst iterAcc))
      (.cond (.comp .headBit (.comp .fst iterAcc))
        (.comp (.cons false) (.comp .snd iterAcc))
        (.comp (.cons true) (.comp .snd iterAcc)))
  have hstep : HasPolyTime stepP :=
    hasPolyTime_pair
      (hasPolyTime_comp hasPolyTime_tail (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc))
      (hasPolyTime_cond
        (hasPolyTime_comp hasPolyTime_headBit (hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc))
        (hasPolyTime_comp (hasPolyTime_cons false) (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc))
        (hasPolyTime_comp (hasPolyTime_cons true) (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)))
  refine hasPolyTime_progReverse (hasPolyTime_comp hasPolyTime_snd
    (hasPolyTime_iter hl (hasPolyTime_pair hw (hasPolyTime_const [])) hstep
      ⟨((Ow.add Ow).add Ol).add (PolyBound.const 2), fun x t ht => ?_⟩))
  simp only [run_pair, run_const]
  rw [iterState_padNot, pairWord_length, List.length_drop, List.length_reverse, padNotWord_length]
  have h1 := hOw x
  have h2 := Nat.le_trans ht (hOl x)
  have ha := Ow.eval_add_le Ow x.length
  have hb := (Ow.add Ow).eval_add_le Ol x.length
  have hc := ((Ow.add Ow).add Ol).eval_add_le (PolyBound.const 2) x.length
  simp only [PolyBound.eval_const] at hc
  omega

/-- Re-encoding a decoded list never exceeds the original word length. -/
theorem encodeList_decodeList_length_le (w : Word) :
    (encodeList (decodeList w)).length ≤ w.length := by
  unfold decodeList
  split
  · rename_i h
    have hlt := sndWord_length_lt_of_isPairWord h
    have ih := encodeList_decodeList_length_le (sndWord w)
    have hw := eq_pairWord_of_isPairWord h
    have hlen : w.length = 2 * (fstWord w).length + (sndWord w).length + 2 := by
      conv_lhs => rw [hw]
      exact pairWord_length _ _
    simp only [encodeList_cons, pairWord_length]
    omega
  · simp
termination_by w.length

/-- Length of `encodeList (a ++ b)` is additive. -/
theorem encodeList_append_length (a b : List Word) :
    (encodeList (a ++ b)).length = (encodeList a).length + (encodeList b).length := by
  induction a with
  | nil => simp
  | cons u us ih =>
      simp only [List.cons_append, encodeList_cons, pairWord_length, ih]
      omega

/-- `WordProg` computing `[(decodeList (listP.run x)).any ...]`. -/
def progAnyList (listP pred : WordProg) : WordProg :=
  .foldList listP (.const [false])
    (.cond (.comp pred (.pair foldElem foldOrig)) (.const [true]) foldAcc)

private theorem foldListState_anyList (pred : WordProg) (x : Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState (.cond (.comp pred (.pair foldElem foldOrig)) (.const [true]) foldAcc) x [false] idx es =
        [es.any (fun e => (pred.run (pairWord e x)).headD false)]
  | _, [] => rfl
  | idx, e :: es => by
      rw [foldListState, foldListState_anyList pred x (idx + 1) es]
      simp only [run_cond, run_comp, run_pair, foldElem, foldOrig, foldAcc,
        run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, run_const, List.any_cons]
      cases (pred.run (pairWord e x)).headD false <;> rfl

/-- `progAnyList` computes existential predicate test over an `encodeList`. -/
@[simp] theorem run_progAnyList (listP pred : WordProg) (x : Word) :
    (progAnyList listP pred).run x =
      [(decodeList (listP.run x)).any (fun e => (pred.run (pairWord e x)).headD false)] := by
  simp only [progAnyList, run_foldList, run_const]
  exact foldListState_anyList pred x 0 (decodeList (listP.run x))

/-- `progAnyList` preserves polynomial time. -/
theorem hasPolyTime_progAnyList {listP pred : WordProg}
    (hlist : HasPolyTime listP) (hpred : HasPolyTime pred) :
    HasPolyTime (progAnyList listP pred) := by
  refine hasPolyTime_foldList hlist (hasPolyTime_const [false])
    (hasPolyTime_cond (hasPolyTime_comp hpred (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldOrig))
      (hasPolyTime_const [true]) hasPolyTime_foldAcc)
    ⟨PolyBound.const 1, fun x suf i _ => ?_⟩
  rw [run_const, foldListState_anyList]
  simp

/-- `WordProg` computing `[(decodeList (listP.run x)).all (fun e => (pred.run (pairWord e x)).headD false)]`. -/
def progAllList (listP pred : WordProg) : WordProg :=
  .foldList listP (.const [true])
    (.cond (.comp pred (.pair foldElem foldOrig)) foldAcc (.const [false]))

private theorem foldListState_allList (pred : WordProg) (x : Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState (.cond (.comp pred (.pair foldElem foldOrig)) foldAcc (.const [false])) x [true] idx es =
        [es.all (fun e => (pred.run (pairWord e x)).headD false)]
  | _, [] => rfl
  | idx, e :: es => by
      rw [foldListState, foldListState_allList pred x (idx + 1) es]
      simp only [run_cond, run_comp, run_pair, foldElem, foldOrig, foldAcc,
        run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, run_const, List.all_cons]
      cases (pred.run (pairWord e x)).headD false <;> rfl

/-- `progAllList` computes universal predicate test over an `encodeList`. -/
@[simp] theorem run_progAllList (listP pred : WordProg) (x : Word) :
    (progAllList listP pred).run x =
      [(decodeList (listP.run x)).all (fun e => (pred.run (pairWord e x)).headD false)] := by
  simp only [progAllList, run_foldList, run_const]
  exact foldListState_allList pred x 0 (decodeList (listP.run x))

/-- `progAllList` preserves polynomial time. -/
theorem hasPolyTime_progAllList {listP pred : WordProg}
    (hlist : HasPolyTime listP) (hpred : HasPolyTime pred) :
    HasPolyTime (progAllList listP pred) := by
  refine hasPolyTime_foldList hlist (hasPolyTime_const [true])
    (hasPolyTime_cond (hasPolyTime_comp hpred (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldOrig))
      hasPolyTime_foldAcc (hasPolyTime_const [false]))
    ⟨PolyBound.const 1, fun x suf i _ => ?_⟩
  rw [run_const, foldListState_allList]
  simp

/-- `WordProg` mapping `fElem` (receiving `pairWord elem orig`) across an `encodeList`. -/
def progMapList (listP fElem : WordProg) : WordProg :=
  .foldList listP (.const [])
    (.pair (.comp fElem (.pair foldElem foldOrig)) foldAcc)

private theorem foldListState_mapList (fElem : WordProg) (x : Word) :
    ∀ (idx : Nat) (es : List Word),
      foldListState (.pair (.comp fElem (.pair foldElem foldOrig)) foldAcc) x [] idx es =
        encodeList (es.map (fun e => fElem.run (pairWord e x)))
  | _, [] => rfl
  | idx, e :: es => by
      rw [foldListState, foldListState_mapList fElem x (idx + 1) es]
      simp only [run_pair, run_comp, foldElem, foldOrig, foldAcc, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord, List.map_cons, encodeList_cons]

/-- `progMapList` maps `fElem` over every element of `decodeList (listP.run x)`. -/
@[simp] theorem run_progMapList (listP fElem : WordProg) (x : Word) :
    (progMapList listP fElem).run x =
      encodeList ((decodeList (listP.run x)).map (fun e => fElem.run (pairWord e x))) := by
  simp only [progMapList, run_foldList, run_const]
  exact foldListState_mapList fElem x 0 (decodeList (listP.run x))

/-- `progMapList` preserves polynomial time. -/
theorem hasPolyTime_progMapList {listP fElem : WordProg}
    (hlist : HasPolyTime listP) (hf : HasPolyTime fElem) :
    HasPolyTime (progMapList listP fElem) := by
  rcases hlist.output_poly with ⟨Ol, hOl⟩
  rcases hf.output_poly with ⟨Of, hOf⟩
  let argB : PolyBound := (Ol.add Ol).add ((PolyBound.linear 1).add (PolyBound.const 2))
  let elemB : PolyBound := Of.comp argB
  let perElem : PolyBound := (elemB.add elemB).add (PolyBound.const 2)
  refine hasPolyTime_foldList hlist (hasPolyTime_const [])
    (hasPolyTime_pair (hasPolyTime_comp hf (hasPolyTime_pair hasPolyTime_foldElem hasPolyTime_foldOrig))
      hasPolyTime_foldAcc)
    ⟨Ol.mul perElem, fun x suf i ⟨pref, hp, _⟩ => ?_⟩
  rw [run_const, foldListState_mapList]
  have hlw : (listP.run x).length ≤ Ol.eval x.length := hOl x
  have hsuf_len : suf.length ≤ Ol.eval x.length := by
    have h1 := decodeList_length_le (listP.run x)
    have h2 : suf.length ≤ (decodeList (listP.run x)).length := by
      rw [← hp, List.length_append]; omega
    omega
  have he_bound : ∀ u ∈ suf.map (fun e => fElem.run (pairWord e x)),
      u.length ≤ elemB.eval x.length := by
    intro u hu
    rw [List.mem_map] at hu
    rcases hu with ⟨e, he, rfl⟩
    have he_mem : e ∈ decodeList (listP.run x) := by
      rw [← hp, List.mem_append]; exact Or.inr he
    have he_len : e.length ≤ (listP.run x).length := mem_decodeList_length_le _ e he_mem
    have harg : (pairWord e x).length ≤ argB.eval x.length := by
      rw [pairWord_length]
      have h1 := Ol.eval_add_le Ol x.length
      have h2 := (PolyBound.linear 1).eval_add_le (PolyBound.const 2) x.length
      have h3 := (Ol.add Ol).eval_add_le ((PolyBound.linear 1).add (PolyBound.const 2)) x.length
      simp only [PolyBound.eval_linear, PolyBound.eval_const, Nat.one_mul] at h2
      dsimp only [argB] at h3 ⊢
      omega
    exact Nat.le_trans (hOf (pairWord e x))
      (Nat.le_trans (Of.mono harg) (Of.eval_comp_le argB x.length))
  have henc := encodeList_length_le he_bound
  rw [List.length_map] at henc
  have hper : 2 * elemB.eval x.length + 2 ≤ perElem.eval x.length := by
    have h1 := elemB.eval_add_le elemB x.length
    have h2 := (elemB.add elemB).eval_add_le (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const] at h2
    dsimp only [perElem] at h2 ⊢
    omega
  rw [← Ol.eval_mul_eq perElem x.length]
  exact Nat.le_trans henc (Nat.mul_le_mul hsuf_len hper)

/-- `WordProg` subtracting `|q x|` from `|p x|` by dropping `|q x|` bits from `p x`. -/
def progUnarySub (p q : WordProg) : WordProg :=
  .iter q p (.comp .tail iterAcc)

/-- `progUnarySub p q` drops `|q x|` bits from `p x`. -/
@[simp] theorem run_progUnarySub (p q : WordProg) (x : Word) :
    (progUnarySub p q).run x = (p.run x).drop (q.run x).length := by
  simp only [progUnarySub, run_iter]
  exact iterState_drop x (p.run x) (q.run x).length

/-- `progUnarySub` preserves polynomial time. -/
theorem hasPolyTime_progUnarySub {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progUnarySub p q) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  refine hasPolyTime_iter hq hp (hasPolyTime_comp hasPolyTime_tail hasPolyTime_iterAcc)
    ⟨Op, fun x t _ => ?_⟩
  rw [iterState_drop, List.length_drop]
  exact Nat.le_trans (Nat.sub_le _ _) (hOp x)

/-- `WordProg` testing `|p x| ≤ |q x|` via emptiness of `(p x).drop |q x|`. -/
def progUnaryLe (p q : WordProg) : WordProg :=
  .comp .isEmpty (progUnarySub p q)

/-- `WordProg` testing `|p x| < |q x|`. -/
def progUnaryLt (p q : WordProg) : WordProg :=
  progUnaryLe (.comp (.cons true) p) q

/-- `progUnaryLe` returns `[decide (|p x| ≤ |q x|)]`. -/
@[simp] theorem run_progUnaryLe (p q : WordProg) (x : Word) :
    (progUnaryLe p q).run x = [decide ((p.run x).length ≤ (q.run x).length)] := by
  simp only [progUnaryLe, run_comp, run_isEmpty, run_progUnarySub]
  by_cases h : (p.run x).length ≤ (q.run x).length
  · have hnil : (p.run x).drop (q.run x).length = [] := List.drop_eq_nil_of_le h
    simp [h, hnil]
  · have hne : (p.run x).drop (q.run x).length ≠ [] := by
      intro heq
      exact h (List.drop_eq_nil_iff.mp heq)
    cases hd : (p.run x).drop (q.run x).length with
    | nil => exact absurd hd hne
    | cons _ _ => simp [h]

/-- `progUnaryLt` returns `[decide (|p x| < |q x|)]`. -/
@[simp] theorem run_progUnaryLt (p q : WordProg) (x : Word) :
    (progUnaryLt p q).run x = [decide ((p.run x).length < (q.run x).length)] := by
  simp only [progUnaryLt, run_progUnaryLe, run_comp, run_cons, List.length_cons]
  by_cases h : (p.run x).length < (q.run x).length
  · have h' : (p.run x).length + 1 ≤ (q.run x).length := by omega
    simp [h, h']
  · have h' : ¬ ((p.run x).length + 1 ≤ (q.run x).length) := by omega
    simp [h, h']

/-- `progUnaryLe` preserves polynomial time. -/
theorem hasPolyTime_progUnaryLe {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progUnaryLe p q) :=
  hasPolyTime_comp hasPolyTime_isEmpty (hasPolyTime_progUnarySub hp hq)

/-- `progUnaryLt` preserves polynomial time. -/
theorem hasPolyTime_progUnaryLt {p q : WordProg} (hp : HasPolyTime p) (hq : HasPolyTime q) :
    HasPolyTime (progUnaryLt p q) :=
  hasPolyTime_progUnaryLe (hasPolyTime_comp (hasPolyTime_cons true) hp) hq

/-- Step helper for `progBinSucc`: state is `(carry, (rem, revOut))`. -/
def binSuccStepProg : WordProg :=
  let carry := .comp .fst iterAcc
  let rem := .comp .fst (.comp .snd iterAcc)
  let revOut := .comp .snd (.comp .snd iterAcc)
  .cond carry
    (.cond (.comp .headBit rem)
      (.pair (.const [true]) (.pair (.comp .tail rem) (.comp (.cons false) revOut)))
      (.pair (.const [false]) (.pair (.comp .tail rem) (.comp (.cons true) revOut))))
    (.pair (.const [false])
      (.pair (.comp .tail rem)
        (.cond (.comp .headBit rem)
          (.comp (.cons true) revOut)
          (.comp (.cons false) revOut))))

/-- `WordProg` computing canonical binary successor `binSucc (p.run x)`. -/
def progBinSucc (p : WordProg) : WordProg :=
  let loop := .iter p (.pair (.const [true]) (.pair p (.const []))) binSuccStepProg
  progReverse (.cond (.comp .fst loop)
    (.comp (.cons true) (.comp .snd (.comp .snd loop)))
    (.comp .snd (.comp .snd loop)))

/-- Pure specification of `binSuccStepProg` with carry `c` over prefix `xs`. -/
def binSuccCarry : Bool → Word → Bool × Word
  | false, xs => (false, xs)
  | true, [] => (true, [])
  | true, false :: xs => (false, true :: xs)
  | true, true :: xs =>
      let r := binSuccCarry true xs
      (r.1, false :: r.2)

private theorem binSuccCarry_len :
    ∀ (c : Bool) (xs : Word), (binSuccCarry c xs).2.length = xs.length
  | false, xs => by cases xs <;> rfl
  | true, [] => rfl
  | true, false :: _ => rfl
  | true, true :: xs => by
      simp only [binSuccCarry, List.length_cons]
      exact congrArg Nat.succ (binSuccCarry_len true xs)

private theorem binSuccCarry_append (c : Bool) :
    ∀ (xs ys : Word),
      binSuccCarry c (xs ++ ys) =
        let r1 := binSuccCarry c xs
        let r2 := binSuccCarry r1.1 ys
        (r2.1, r1.2 ++ r2.2)
  | [], ys => by cases c <;> simp [binSuccCarry]
  | false :: xs, ys => by cases c <;> simp [binSuccCarry]
  | true :: xs, ys => by
      cases c with
      | false => simp [binSuccCarry]
      | true =>
          simp only [List.cons_append, binSuccCarry]
          rw [binSuccCarry_append true xs ys]

private theorem binSucc_eq_binSuccCarry :
    ∀ xs : Word,
      binSucc xs =
        let r := binSuccCarry true xs
        if r.1 then r.2 ++ [true] else r.2
  | [] => rfl
  | false :: _ => rfl
  | true :: xs => by
      simp only [binSucc, binSuccCarry]
      rw [binSucc_eq_binSuccCarry xs]
      by_cases hc : (binSuccCarry true xs).1 = true <;> simp [hc]

private theorem iterState_binSucc (x : Word) :
    ∀ (t : Nat) (rem : Word), t ≤ rem.length →
      iterState binSuccStepProg x (pairWord [true] (pairWord rem [])) t =
        let r := binSuccCarry true (rem.take t)
        pairWord [r.1] (pairWord (rem.drop t) r.2.reverse)
  | 0, rem, _ => by simp [iterState, binSuccCarry]
  | t + 1, rem, ht => by
      rw [iterState, iterState_binSucc x t rem (by omega)]
      have hdrop : rem.drop t = rem[t] :: rem.drop (t + 1) := List.drop_eq_getElem_cons (by omega)
      have htake : rem.take (t + 1) = rem.take t ++ [rem[t]] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake, binSuccCarry_append]
      simp only [binSuccStepProg, run_cond, run_comp, run_pair, run_const, run_headBit, run_tail,
        run_cons, iterAcc, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      rw [hdrop]
      simp only [List.headD_cons, List.tail_cons]
      cases h1 : (binSuccCarry true (rem.take t)).1 <;> cases h2 : rem[t] <;>
        simp [binSuccCarry, List.reverse_append]

/-- `progBinSucc p` computes `binSucc (p.run x)`. -/
@[simp] theorem run_progBinSucc (p : WordProg) (x : Word) :
    (progBinSucc p).run x = binSucc (p.run x) := by
  simp only [progBinSucc, run_progReverse, run_cond, run_comp, run_fst, run_snd, run_iter,
    run_pair, run_const, run_cons]
  rw [iterState_binSucc x (p.run x).length (p.run x) (Nat.le_refl _)]
  simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.take_length]
  rw [binSucc_eq_binSuccCarry]
  by_cases hc : (binSuccCarry true (p.run x)).1 = true <;> simp [hc]

private theorem hasPolyTime_binSuccStepProg : HasPolyTime binSuccStepProg := by
  have hc : HasPolyTime (.comp .fst iterAcc) := hasPolyTime_comp hasPolyTime_fst hasPolyTime_iterAcc
  have hr : HasPolyTime (.comp .fst (.comp .snd iterAcc)) :=
    hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  have ho : HasPolyTime (.comp .snd (.comp .snd iterAcc)) :=
    hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hasPolyTime_iterAcc)
  exact hasPolyTime_cond hc
    (hasPolyTime_cond (hasPolyTime_comp hasPolyTime_headBit hr)
      (hasPolyTime_pair (hasPolyTime_const [true])
        (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_tail hr)
          (hasPolyTime_comp (hasPolyTime_cons false) ho)))
      (hasPolyTime_pair (hasPolyTime_const [false])
        (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_tail hr)
          (hasPolyTime_comp (hasPolyTime_cons true) ho))))
    (hasPolyTime_pair (hasPolyTime_const [false])
      (hasPolyTime_pair (hasPolyTime_comp hasPolyTime_tail hr)
        (hasPolyTime_cond (hasPolyTime_comp hasPolyTime_headBit hr)
          (hasPolyTime_comp (hasPolyTime_cons true) ho)
          (hasPolyTime_comp (hasPolyTime_cons false) ho))))

/-- `progBinSucc` preserves polynomial time. -/
theorem hasPolyTime_progBinSucc {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progBinSucc p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  have hloop :
      HasPolyTime (.iter p (.pair (.const [true]) (.pair p (.const []))) binSuccStepProg) := by
    refine hasPolyTime_iter hp
      (hasPolyTime_pair (hasPolyTime_const [true]) (hasPolyTime_pair hp (hasPolyTime_const [])))
      hasPolyTime_binSuccStepProg
      ⟨(Op.add Op).add (PolyBound.const 6), fun x t ht => ?_⟩
    simp only [run_pair, run_const]
    rw [iterState_binSucc x t (p.run x) ht, pairWord_length, pairWord_length,
      List.length_singleton, List.length_drop, List.length_reverse, binSuccCarry_len,
      List.length_take]
    have h1 := hOp x
    have ha := Op.eval_add_le Op x.length
    have hb := (Op.add Op).eval_add_le (PolyBound.const 6) x.length
    simp only [PolyBound.eval_const] at hb
    omega
  exact hasPolyTime_progReverse
    (hasPolyTime_cond (hasPolyTime_comp hasPolyTime_fst hloop)
      (hasPolyTime_comp (hasPolyTime_cons true)
        (hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hloop)))
      (hasPolyTime_comp hasPolyTime_snd (hasPolyTime_comp hasPolyTime_snd hloop)))

/-- `WordProg` converting unary length `|(p.run x)|` to canonical binary `natToBin |(p.run x)|`. -/
def progUnaryToBin (p : WordProg) : WordProg :=
  .iter p (.const []) (progBinSucc iterAcc)

private theorem iterState_unaryToBin (x : Word) :
    ∀ t : Nat, iterState (progBinSucc iterAcc) x [] t = natToBin t
  | 0 => by simp [iterState, natToBin]
  | t + 1 => by
      rw [iterState, iterState_unaryToBin x t]
      simp only [run_progBinSucc, iterAcc, run_comp, run_fst, run_snd,
        fstWord_pairWord, sndWord_pairWord]
      exact binSucc_natToBin t

/-- `progUnaryToBin p` computes `natToBin (p.run x).length`. -/
@[simp] theorem run_progUnaryToBin (p : WordProg) (x : Word) :
    (progUnaryToBin p).run x = natToBin (p.run x).length := by
  simp only [progUnaryToBin, run_iter, run_const]
  exact iterState_unaryToBin x (p.run x).length

/-- `progUnaryToBin` preserves polynomial time. -/
theorem hasPolyTime_progUnaryToBin {p : WordProg} (hp : HasPolyTime p) :
    HasPolyTime (progUnaryToBin p) := by
  rcases hp.output_poly with ⟨Op, hOp⟩
  refine hasPolyTime_iter hp (hasPolyTime_const [])
    (hasPolyTime_progBinSucc hasPolyTime_iterAcc)
    ⟨Op.add (PolyBound.const 1), fun x t ht => ?_⟩
  rw [run_const, iterState_unaryToBin]
  have hlog : Nat.log 2 t ≤ t := Nat.log_le_self 2 t
  have hlen := natToBin_length_le t
  have h1 := hOp x
  have ha := Op.eval_add_le (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at ha
  omega

/-! ## Section 3: Concrete Disjunctively Self-Reducible `CNF-SAT` -/

/-- A propositional literal `(var, polarity)` (`true` = positive `x_var`, `false` = `¬x_var`). -/
abbrev Lit := Nat × Bool

/-- A disjunctive clause of literals. -/
abbrev Clause := List Lit

/-- Concrete conjunctive normal form formula with explicit variable count `numVars`. -/
structure CNFFormula where
  -- Upper bound on variable indices (`0, ..., numVars - 1`).
  numVars : Nat
  -- Conjunctive list of disjunctive clauses.
  clauses : List Clause
  deriving DecidableEq, Repr

/-- Decidable well-formedness: every literal mentions a variable index strictly below `numVars`. -/
def CNFFormula.WellFormed (φ : CNFFormula) : Bool :=
  φ.clauses.all (fun c => c.all (fun l => decide (l.1 < φ.numVars)))

/-- Evaluate a literal under a Boolean assignment `α : Nat → Bool`. -/
def evalLit (α : Nat → Bool) (l : Lit) : Bool :=
  (α l.1) == l.2

/-- Evaluate a clause (disjunction of literals) under `α`. -/
def evalClause (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit α)

/-- Evaluate a CNF formula (conjunction of clauses) under `α`. -/
def evalCNF (α : Nat → Bool) (φ : CNFFormula) : Bool :=
  φ.clauses.all (evalClause α)

/-- Propositional satisfiability of a CNF formula. -/
def isSat (φ : CNFFormula) : Prop :=
  ∃ α : Nat → Bool, evalCNF α φ = true

/-- Computable truth-table evaluation at bitmask `mask : Nat`. -/
def evalCNFNat (mask : Nat) (φ : CNFFormula) : Bool :=
  evalCNF (fun v => mask.testBit v) φ

/-- Computable Boolean satisfiability decision procedure over `0 .. 2^numVars - 1`. -/
def isSatBool (φ : CNFFormula) : Bool :=
  (List.range (2 ^ φ.numVars)).any (fun mask => evalCNFNat mask φ)

/-- Bitmask packing the first `m` bits of an assignment `α : Nat → Bool`. -/
def packAssign (α : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => packAssign α m + if α m then 2 ^ m else 0

private theorem packAssign_lt (α : Nat → Bool) : ∀ m : Nat, packAssign α m < 2 ^ m
  | 0 => by simp [packAssign]
  | m + 1 => by
      have ih := packAssign_lt α m
      simp only [packAssign, Nat.pow_succ]
      cases α m <;> simp <;> omega

private theorem packAssign_testBit (α : Nat → Bool) :
    ∀ (m v : Nat), v < m → (packAssign α m).testBit v = α v
  | 0, _, hv => by omega
  | m + 1, v, hv => by
      simp only [packAssign]
      have hlt := packAssign_lt α m
      by_cases hvm : v < m
      · have ih := packAssign_testBit α m v hvm
        cases hα : α m
        · simp [ih]
        · simp only [↓reduceIte]
          have hdiv : (packAssign α m + 2 ^ m) / 2 ^ v =
              packAssign α m / 2 ^ v + 2 ^ (m - v) := by
            have hpow : 2 ^ m = 2 ^ (m - v) * 2 ^ v := by
              rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos v)]
          have heven : 2 ^ (m - v) % 2 = 0 := by
            obtain ⟨d, hd⟩ : ∃ d, m - v = d + 1 := ⟨m - v - 1, by omega⟩
            rw [hd, Nat.pow_succ]
            omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at ih
          have hmod :
              (packAssign α m / 2 ^ v + 2 ^ (m - v)) % 2 = (packAssign α m / 2 ^ v) % 2 := by
            omega
          rw [Nat.and_comm 1, Nat.and_one_is_mod, hmod, ← Nat.and_one_is_mod, Nat.and_comm _ 1]
          exact ih
      · have heq : v = m := by omega
        subst heq
        cases hα : α v
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          rfl
        · simp only [↓reduceIte]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (packAssign α v + 2 ^ v) / 2 ^ v = 1 := by
            have h1 : (packAssign α v + 1 * 2 ^ v) / 2 ^ v = packAssign α v / 2 ^ v + 1 :=
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos v)
            rw [Nat.one_mul, Nat.div_eq_of_lt hlt] at h1
            exact h1
          rw [hdiv]
          rfl

private theorem evalClause_congr {α β : Nat → Bool} {c : Clause}
    (h : ∀ l ∈ c, α l.1 = β l.1) : evalClause α c = evalClause β c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [evalClause, List.any_cons, evalLit] at ih ⊢
      rw [h l (by simp), ih (fun u hu => h u (by simp [hu]))]

private theorem evalCNF_congr {α β : Nat → Bool} {φ : CNFFormula}
    (h : ∀ c ∈ φ.clauses, ∀ l ∈ c, α l.1 = β l.1) : evalCNF α φ = evalCNF β φ := by
  simp only [evalCNF]
  generalize φ.clauses = cs at h ⊢
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons]
      rw [evalClause_congr (h c (by simp)), ih (fun d hd => h d (by simp [hd]))]

/-- For every well-formed `CNFFormula`, `isSatBool φ = true` iff `isSat φ`. -/
theorem isSatBool_eq_true_iff {φ : CNFFormula} (hwf : φ.WellFormed = true) :
    isSatBool φ = true ↔ isSat φ := by
  simp only [isSatBool, List.any_eq_true, List.mem_range, isSat, evalCNFNat]
  constructor
  · rintro ⟨mask, _, hsat⟩
    exact ⟨fun v => mask.testBit v, hsat⟩
  · rintro ⟨α, hα⟩
    refine ⟨packAssign α φ.numVars, packAssign_lt α φ.numVars, ?_⟩
    rw [← hα]
    refine evalCNF_congr fun c hc l hl => ?_
    simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hwf
    exact packAssign_testBit α φ.numVars l.1 (hwf c hc l hl)

/-- Total number of literal occurrences in a CNF formula. -/
def totalLits (φ : CNFFormula) : Nat :=
  (φ.clauses.map List.length).sum

/-- Canonical encoding of a literal `(v, s)` as `s :: natToBin v`. -/
def encodeLit (l : Lit) : Word := l.2 :: natToBin l.1

/-- Canonical encoding of a clause as `encodeList (c.map encodeLit)`. -/
def encodeClause (c : Clause) : Word := encodeList (c.map encodeLit)

/-- Canonical encoding of a `CNFFormula`: unary `numVars` paired with encoded clause list. -/
def encodeCNF (φ : CNFFormula) : Word :=
  pairWord (unaryWord φ.numVars) (encodeList (φ.clauses.map encodeClause))

/-- Decoder for a canonical literal word. -/
def decodeLit : Word → Option Lit
  | [] => none
  | s :: bs =>
      let v := binToNat bs
      if natToBin v == bs then some (v, s) else none

/-- Exact list-level decoder verifying every word is a canonical encoded element. -/
def decodeOptList {α : Type} (dec : Word → Option α) : List Word → Option (List α)
  | [] => some []
  | w :: ws =>
      match dec w, decodeOptList dec ws with
      | some a, some as => some (a :: as)
      | _, _ => none

/-- Decoder for a canonical clause word. -/
def decodeClause (w : Word) : Option Clause :=
  if encodeList (decodeList w) == w then
    decodeOptList decodeLit (decodeList w)
  else none

/-- Decoder for a canonical well-formed `CNFFormula`. -/
def decodeCNF (w : Word) : Option CNFFormula :=
  if isPairWord w then
    let nv := fstWord w
    let clw := sndWord w
    if nv == unaryWord nv.length && encodeList (decodeList clw) == clw then
      match decodeOptList decodeClause (decodeList clw) with
      | some cs =>
          let φ : CNFFormula := ⟨nv.length, cs⟩
          if φ.WellFormed then some φ else none
      | none => none
    else none
  else none

/-- `decodeLit` left-inverts `encodeLit`. -/
@[simp] theorem decodeLit_encodeLit (l : Lit) : decodeLit (encodeLit l) = some l := by
  rcases l with ⟨v, s⟩
  simp [encodeLit, decodeLit]

/-- Soundness of `decodeLit`. -/
theorem encodeLit_of_decodeLit {w : Word} {l : Lit} (h : decodeLit w = some l) :
    encodeLit l = w := by
  cases w with
  | nil => simp [decodeLit] at h
  | cons s bs =>
      simp only [decodeLit] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        rw [← h, encodeLit]
        simp only [beq_iff_eq] at heq
        rw [heq]
      · simp at h

private theorem decodeOptList_map {α : Type} (enc : α → Word) (dec : Word → Option α)
    (hinv : ∀ a, dec (enc a) = some a) :
    ∀ xs : List α, decodeOptList dec (xs.map enc) = some xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, decodeOptList, hinv x, decodeOptList_map enc dec hinv xs]

private theorem decodeOptList_sound {α : Type} (enc : α → Word) (dec : Word → Option α)
    (hsound : ∀ w a, dec w = some a → enc a = w) :
    ∀ (ws : List Word) (xs : List α), decodeOptList dec ws = some xs → xs.map enc = ws
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [decodeOptList] at h
  | w :: ws, xs, h => by
      simp only [decodeOptList] at h
      cases h1 : dec w with
      | none => simp [h1] at h
      | some a =>
          cases h2 : decodeOptList dec ws with
          | none => simp [h1, h2] at h
          | some as =>
              simp [h1, h2] at h
              rw [← h, List.map_cons, hsound w a h1,
                decodeOptList_sound enc dec hsound ws as h2]

/-- `decodeClause` left-inverts `encodeClause`. -/
@[simp] theorem decodeClause_encodeClause (c : Clause) :
    decodeClause (encodeClause c) = some c := by
  simp [encodeClause, decodeClause, decodeOptList_map encodeLit decodeLit decodeLit_encodeLit]

/-- Soundness of `decodeClause`. -/
theorem encodeClause_of_decodeClause {w : Word} {c : Clause} (h : decodeClause w = some c) :
    encodeClause c = w := by
  simp only [decodeClause] at h
  split at h
  · rename_i heq
    simp only [beq_iff_eq] at heq
    have hm := decodeOptList_sound encodeLit decodeLit (fun _ _ => encodeLit_of_decodeLit)
      (decodeList w) c h
    rw [encodeClause, hm, heq]
  · simp at h

/-- `decodeCNF` left-inverts `encodeCNF` on well-formed formulas. -/
@[simp] theorem decodeCNF_encodeCNF {φ : CNFFormula} (hwf : φ.WellFormed = true) :
    decodeCNF (encodeCNF φ) = some φ := by
  simp [encodeCNF, decodeCNF, decodeOptList_map encodeClause decodeClause decodeClause_encodeClause,
    hwf]

/-- Soundness of `decodeCNF`: every decoded formula is well-formed and re-encodes identically. -/
theorem encodeCNF_of_decodeCNF {w : Word} {φ : CNFFormula} (h : decodeCNF w = some φ) :
    φ.WellFormed = true ∧ encodeCNF φ = w := by
  simp only [decodeCNF] at h
  split at h
  · rename_i hpair
    split at h
    · rename_i hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      cases hdec : decodeOptList decodeClause (decodeList (sndWord w)) with
      | none => simp [hdec] at h
      | some cs =>
          simp only [hdec] at h
          split at h
          · rename_i hwf
            simp only [Option.some.injEq] at h
            subst h
            refine ⟨hwf, ?_⟩
            have hm := decodeOptList_sound encodeClause decodeClause
              (fun _ _ => encodeClause_of_decodeClause) (decodeList (sndWord w)) cs hdec
            rw [encodeCNF, hm, hchk.2, ← hchk.1]
            exact (eq_pairWord_of_isPairWord hpair).symm
          · simp at h
    · simp at h
  · simp at h

/-- `numVars` is bounded by the encoded bit-length of `φ`. -/
theorem numVars_le_encodeCNF (φ : CNFFormula) : φ.numVars ≤ (encodeCNF φ).length := by
  simp only [encodeCNF, pairWord_length, unaryWord_length]
  omega

/-- Clause count is bounded by the encoded bit-length of `φ`. -/
theorem clauses_le_encodeCNF (φ : CNFFormula) : φ.clauses.length ≤ (encodeCNF φ).length := by
  have h1 := decodeList_length_le (encodeList (φ.clauses.map encodeClause))
  rw [decodeList_encodeList, List.length_map] at h1
  simp only [encodeCNF, pairWord_length, unaryWord_length]
  omega

private theorem encodeClause_length_ge (c : Clause) :
    4 * c.length ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [encodeClause]
  | cons l ls ih =>
      simp only [encodeClause, List.map_cons, encodeList_cons, pairWord_length,
        List.length_cons] at ih ⊢
      have hl : 1 ≤ (encodeLit l).length := by simp [encodeLit]
      omega

private theorem encodeList_clauses_length_ge :
    ∀ cs : List Clause, 4 * (cs.map List.length).sum ≤ (encodeList (cs.map encodeClause)).length
  | [] => by simp
  | c :: cs => by
      simp only [List.map_cons, List.sum_cons, encodeList_cons, pairWord_length]
      have h1 := encodeClause_length_ge c
      have h2 := encodeList_clauses_length_ge cs
      omega

/-- Total literal count is bounded by the encoded bit-length of `φ`. -/
theorem totalLits_le_encodeCNF (φ : CNFFormula) : totalLits φ ≤ (encodeCNF φ).length := by
  have h1 := encodeList_clauses_length_ge φ.clauses
  simp only [encodeCNF, pairWord_length, unaryWord_length, totalLits]
  omega

/-- Concrete `CNF-SAT` decision language over binary words (`Word → Bool`). -/
def satLang (w : Word) : Bool :=
  match decodeCNF w with
  | some φ => isSatBool φ
  | none => false

/-- On canonical encodings of well-formed formulas, `satLang (encodeCNF φ) = true ↔ isSat φ`. -/
theorem satLang_encodeCNF_iff {φ : CNFFormula} (hwf : φ.WellFormed = true) :
    satLang (encodeCNF φ) = true ↔ isSat φ := by
  simp only [satLang, decodeCNF_encodeCNF hwf]
  exact isSatBool_eq_true_iff hwf

/-- Exact `CNFFormula` clause substitution: drops clauses satisfied by `(v, val)` and removes
`(v, !val)` from remaining clauses. -/
def substClause (v : Nat) (val : Bool) (c : Clause) : Option Clause :=
  if c.any (fun l => l.1 == v && l.2 == val) then none
  else some (c.filter (fun l => l.1 != v))

/-- Substitute `x_v := val` throughout a CNF formula `φ`. -/
def substVar (v : Nat) (val : Bool) (φ : CNFFormula) : CNFFormula :=
  ⟨φ.numVars, φ.clauses.filterMap (substClause v val)⟩

private theorem evalClause_subst_some {α : Nat → Bool} {v : Nat} {val : Bool} {c c' : Clause}
    (h : substClause v val c = some c') :
    evalClause α c' = evalClause (fun u => if u == v then val else α u) c := by
  simp only [substClause] at h
  split at h
  · simp at h
  · rename_i hno
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.not_eq_true, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and] at hno
    induction c with
    | nil => rfl
    | cons l ls ih =>
        simp only [List.filter_cons, evalClause, List.any_cons, evalLit]
        by_cases hv : l.1 = v
        · have hne : l.2 ≠ val := hno l (by simp) hv
          have hfl : (l.1 != v) = false := by simp [hv]
          have hlit : ((if l.1 == v then val else α l.1) == l.2) = false := by
            simp [hv, beq_eq_false_iff_ne, Ne.symm hne]
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, hlit, Bool.false_or]
          exact ih (fun u hu => hno u (by simp [hu]))
        · have htr : (l.1 != v) = true := by simp [hv]
          have hbe : (l.1 == v) = false := by simp [hv]
          simp only [htr, ↓reduceIte, List.any_cons, evalLit, hbe, Bool.false_eq_true]
          congr 1
          exact ih (fun u hu => hno u (by simp [hu]))

private theorem evalClause_subst_none {α : Nat → Bool} {v : Nat} {val : Bool} {c : Clause}
    (h : substClause v val c = none) :
    evalClause (fun u => if u == v then val else α u) c = true := by
  simp only [substClause] at h
  split at h
  · rename_i hyes
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hyes
    rcases hyes with ⟨l, hl, h1, h2⟩
    simp only [evalClause, List.any_eq_true]
    exact ⟨l, hl, by simp [evalLit, h1, h2]⟩
  · simp at h

/-- Exact semantic correctness of `substVar`. -/
theorem evalCNF_substVar (α : Nat → Bool) (v : Nat) (val : Bool) (φ : CNFFormula) :
    evalCNF α (substVar v val φ) = evalCNF (fun u => if u == v then val else α u) φ := by
  simp only [evalCNF, substVar]
  induction φ.clauses with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.filterMap_cons, List.all_cons]
      cases hs : substClause v val c with
      | none =>
          simp only [evalClause_subst_none hs, Bool.true_and]
          exact ih
      | some c' =>
          simp only [List.all_cons, evalClause_subst_some hs]
          rw [ih]

/-- Disjunctive self-reducibility of `CNFFormula`:
`isSat φ ↔ isSat (substVar v false φ) ∨ isSat (substVar v true φ)`. -/
theorem isSat_iff_substVar (v : Nat) (φ : CNFFormula) :
    isSat φ ↔ isSat (substVar v false φ) ∨ isSat (substVar v true φ) := by
  constructor
  · rintro ⟨α, hα⟩
    cases hval : α v with
    | false =>
        left
        refine ⟨α, ?_⟩
        rw [evalCNF_substVar]
        have heq : (fun u => if u == v then false else α u) = α := by
          funext u
          by_cases huv : u = v
          · simp [huv, hval]
          · simp [huv]
        rwa [heq]
    | true =>
        right
        refine ⟨α, ?_⟩
        rw [evalCNF_substVar]
        have heq : (fun u => if u == v then true else α u) = α := by
          funext u
          by_cases huv : u = v
          · simp [huv, hval]
          · simp [huv]
        rwa [heq]
  · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
    · rw [evalCNF_substVar] at hα
      exact ⟨_, hα⟩
    · rw [evalCNF_substVar] at hα
      exact ⟨_, hα⟩

/-- `substVar` preserves well-formedness. -/
theorem substVar_wellFormed {φ : CNFFormula} (hwf : φ.WellFormed = true) (v : Nat) (val : Bool) :
    (substVar v val φ).WellFormed = true := by
  simp only [CNFFormula.WellFormed, substVar, List.all_eq_true, List.mem_filterMap,
    decide_eq_true_eq] at hwf ⊢
  rintro c' ⟨c, hc, hsc⟩ l hl
  simp only [substClause] at hsc
  split at hsc
  · simp at hsc
  · simp only [Option.some.injEq] at hsc
    subst hsc
    rw [List.mem_filter] at hl
    exact decide_eq_true (hwf c hc l hl.1)

/-- `substVar` removes every occurrence of variable `v` and introduces no new variables. -/
theorem substVar_mem_lit {φ : CNFFormula} {v : Nat} {val : Bool} {c' : Clause}
    (hc' : c' ∈ (substVar v val φ).clauses) {l : Lit} (hl : l ∈ c') :
    l.1 ≠ v ∧ ∃ c ∈ φ.clauses, l ∈ c := by
  simp only [substVar, List.mem_filterMap] at hc'
  rcases hc' with ⟨c, hc, hsc⟩
  simp only [substClause] at hsc
  split at hsc
  · simp at hsc
  · simp only [Option.some.injEq] at hsc
    subst hsc
    rw [List.mem_filter] at hl
    simp only [bne_iff_ne] at hl
    exact ⟨hl.2, c, hc, hl.1⟩

private theorem encodeClause_filter_length_le (p : Lit → Bool) (c : Clause) :
    (encodeClause (c.filter p)).length ≤ (encodeClause c).length := by
  induction c with
  | nil => simp [encodeClause]
  | cons l ls ih =>
      simp only [encodeClause, List.filter_cons, List.map_cons, encodeList_cons] at ih ⊢
      cases p l
      · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length]; omega
      · simp only [↓reduceIte, List.map_cons, encodeList_cons, pairWord_length]; omega

/-- `substVar` never increases `encodeCNF` bit-length. -/
theorem substVar_encodeCNF_length_le (v : Nat) (val : Bool) (φ : CNFFormula) :
    (encodeCNF (substVar v val φ)).length ≤ (encodeCNF φ).length := by
  simp only [encodeCNF, substVar, pairWord_length, unaryWord_length]
  suffices h : (encodeList ((φ.clauses.filterMap (substClause v val)).map encodeClause)).length ≤
      (encodeList (φ.clauses.map encodeClause)).length by omega
  induction φ.clauses with
  | nil => simp
  | cons c cs ih =>
      simp only [List.filterMap_cons, List.map_cons, encodeList_cons]
      cases hs : substClause v val c with
      | none =>
          simp only [pairWord_length]; omega
      | some c' =>
          simp only [List.map_cons, encodeList_cons, pairWord_length]
          have hc' : (encodeClause c').length ≤ (encodeClause c).length := by
            simp only [substClause] at hs
            split at hs
            · simp at hs
            · simp only [Option.some.injEq] at hs
              subst hs
              exact encodeClause_filter_length_le _ c
          omega

/-- When all literals have been eliminated (every clause is empty), `isSat φ ↔ φ.clauses = []`. -/
theorem isSat_iff_clauses_nil_of_no_lits {φ : CNFFormula}
    (hno : ∀ c ∈ φ.clauses, c = []) : isSat φ ↔ φ.clauses = [] := by
  constructor
  · rintro ⟨α, hα⟩
    cases hcs : φ.clauses with
    | nil => rfl
    | cons c cs =>
        have hc : c = [] := hno c (by simp [hcs])
        simp [evalCNF, hcs, hc, evalClause] at hα
  · intro hnil
    exact ⟨fun _ => false, by simp [evalCNF, hnil]⟩

/-- Shift every variable index in a clause by `offset`. -/
def shiftClause (offset : Nat) (c : Clause) : Clause :=
  c.map (fun l => (l.1 + offset, l.2))

private theorem evalClause_shiftClause (α : Nat → Bool) (offset : Nat) (c : Clause) :
    evalClause α (shiftClause offset c) = evalClause (fun u => α (u + offset)) c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [shiftClause, List.map_cons, evalClause, List.any_cons, evalLit] at ih ⊢
      rw [ih]

/-- Disjoint-variable binary Tseitin disjunction `φ₁ ∨ φ₂` in CNF with linear size blowup:
selector `0` switches between `φ₁` (shifted by `1`) and `φ₂` (shifted by `1 + φ₁.numVars`). -/
def disjunctiveOr (φ₁ φ₂ : CNFFormula) : CNFFormula :=
  let c1 := φ₁.clauses.map (fun c => (0, false) :: shiftClause 1 c)
  let c2 := φ₂.clauses.map (fun c => (0, true) :: shiftClause (1 + φ₁.numVars) c)
  ⟨1 + φ₁.numVars + φ₂.numVars, c1 ++ c2⟩

/-- `disjunctiveOr` preserves well-formedness. -/
theorem disjunctiveOr_wellFormed {φ₁ φ₂ : CNFFormula}
    (h1 : φ₁.WellFormed = true) (h2 : φ₂.WellFormed = true) :
    (disjunctiveOr φ₁ φ₂).WellFormed = true := by
  simp only [CNFFormula.WellFormed, disjunctiveOr, List.all_eq_true, List.mem_append,
    List.mem_map] at h1 h2 ⊢
  rintro c (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) l hl
  · simp only [List.mem_cons, shiftClause, List.mem_map] at hl
    rcases hl with rfl | ⟨u, hu, rfl⟩
    · exact decide_eq_true (by omega)
    · have hu' : u.1 < φ₁.numVars := of_decide_eq_true (h1 d hd u hu)
      exact decide_eq_true (by omega)
  · simp only [List.mem_cons, shiftClause, List.mem_map] at hl
    rcases hl with rfl | ⟨u, hu, rfl⟩
    · exact decide_eq_true (by omega)
    · have hu' : u.1 < φ₂.numVars := of_decide_eq_true (h2 d hd u hu)
      exact decide_eq_true (by omega)

/-- Exact satisfiability equivalence for `disjunctiveOr`:
`isSat (disjunctiveOr φ₁ φ₂) ↔ isSat φ₁ ∨ isSat φ₂`. -/
theorem isSat_disjunctiveOr (φ₁ φ₂ : CNFFormula) :
    isSat (disjunctiveOr φ₁ φ₂) ↔ isSat φ₁ ∨ isSat φ₂ := by
  constructor
  · rintro ⟨α, hα⟩
    simp only [evalCNF, disjunctiveOr, List.all_append, Bool.and_eq_true, List.all_map,
      List.all_eq_true, Function.comp_def] at hα
    cases h0 : α 0 with
    | true =>
        left
        refine ⟨fun u => α (u + 1), ?_⟩
        simp only [evalCNF, List.all_eq_true]
        intro c hc
        have hsat := hα.1 c hc
        change (evalLit α (0, false) || evalClause α (shiftClause 1 c)) = true at hsat
        simp only [evalLit, h0, evalClause_shiftClause] at hsat
        exact hsat
    | false =>
        right
        refine ⟨fun u => α (u + (1 + φ₁.numVars)), ?_⟩
        simp only [evalCNF, List.all_eq_true]
        intro c hc
        have hsat := hα.2 c hc
        change (evalLit α (0, true) || evalClause α (shiftClause (1 + φ₁.numVars) c)) = true at hsat
        simp only [evalLit, h0, evalClause_shiftClause] at hsat
        exact hsat
  · rintro (⟨α₁, h1⟩ | ⟨α₂, h2⟩)
    · refine ⟨fun u => if u = 0 then true else α₁ (u - 1), ?_⟩
      simp only [evalCNF, disjunctiveOr, List.all_append, Bool.and_eq_true, List.all_map,
        List.all_eq_true, Function.comp_def]
      constructor
      · intro c hc
        change (evalLit (fun u => if u = 0 then true else α₁ (u - 1)) (0, false) ||
          evalClause (fun u => if u = 0 then true else α₁ (u - 1)) (shiftClause 1 c)) = true
        rw [evalClause_shiftClause]
        have heq : (fun u => if u + 1 = 0 then true else α₁ (u + 1 - 1)) = α₁ := by
          funext u; simp
        rw [heq]
        simp only [evalCNF, List.all_eq_true] at h1
        rw [h1 c hc, Bool.or_true]
      · intro c _
        simp [evalClause, evalLit]
    · refine ⟨fun u => if u = 0 then false else α₂ (u - (1 + φ₁.numVars)), ?_⟩
      simp only [evalCNF, disjunctiveOr, List.all_append, Bool.and_eq_true, List.all_map,
        List.all_eq_true, Function.comp_def]
      constructor
      · intro c _
        simp [evalClause, evalLit]
      · intro c hc
        change (evalLit (fun u => if u = 0 then false else α₂ (u - (1 + φ₁.numVars))) (0, true) ||
          evalClause (fun u => if u = 0 then false else α₂ (u - (1 + φ₁.numVars)))
            (shiftClause (1 + φ₁.numVars) c)) = true
        rw [evalClause_shiftClause]
        have heq : (fun u => if u + (1 + φ₁.numVars) = 0 then false
            else α₂ (u + (1 + φ₁.numVars) - (1 + φ₁.numVars))) = α₂ := by
          funext u; simp
        rw [heq]
        simp only [evalCNF, List.all_eq_true] at h2
        rw [h2 c hc, Bool.or_true]

/-- Linear clause count of `disjunctiveOr`. -/
@[simp] theorem disjunctiveOr_clauses_length (φ₁ φ₂ : CNFFormula) :
    (disjunctiveOr φ₁ φ₂).clauses.length = φ₁.clauses.length + φ₂.clauses.length := by
  simp [disjunctiveOr]

/-- Maximum `numVars` across a list of formulas. -/
def maxNumVars : List CNFFormula → Nat
  | [] => 0
  | φ :: fs => max φ.numVars (maxNumVars fs)

private theorem le_maxNumVars {φ : CNFFormula} :
    ∀ {fs : List CNFFormula}, φ ∈ fs → φ.numVars ≤ maxNumVars fs
  | [], h => by simp at h
  | f :: fs, h => by
      simp only [List.mem_cons] at h
      simp only [maxNumVars]
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxNumVars h) (Nat.le_max_right _ _)

/-- Helper building the shifted selector-guarded clauses for `fs` starting at selector index `idx`
with global variable shift `m`. -/
def disjOrClauses (m : Nat) : Nat → List CNFFormula → List Clause
  | _, [] => []
  | idx, φ :: fs =>
      φ.clauses.map (fun c => (idx, false) :: shiftClause m c) ++ disjOrClauses m (idx + 1) fs

/-- `m`-way Tseitin disjunction of a list of CNF formulas `fs = [φ₀, ..., φ_{m-1}]`:
clause `0` asserts `⋁_{i < m} s_i`, and for each `i < m` every clause `c ∈ φ_i` becomes
`¬s_i ∨ shiftClause m c`. Handles `fs = []` (producing `[[]]`, UNSAT) uniformly. -/
def disjunctiveOrList (fs : List CNFFormula) : CNFFormula :=
  let m := fs.length
  let selClause : Clause := (List.range m).map (fun i => (i, true))
  ⟨m + maxNumVars fs, selClause :: disjOrClauses m 0 fs⟩

private theorem disjOrClauses_wellFormed (m V : Nat) :
    ∀ (idx : Nat) (fs : List CNFFormula),
      idx + fs.length ≤ m →
      (∀ φ ∈ fs, φ.WellFormed = true ∧ φ.numVars ≤ V) →
      ∀ c ∈ disjOrClauses m idx fs, ∀ l ∈ c, l.1 < m + V
  | _, [], _, _, c, hc => by simp [disjOrClauses] at hc
  | idx, φ :: fs, hlen, hwf, c, hc => by
      simp only [disjOrClauses, List.mem_append, List.mem_map] at hc
      simp only [List.length_cons] at hlen
      rcases hc with ⟨d, hd, rfl⟩ | hc
      · intro l hl
        simp only [List.mem_cons, shiftClause, List.mem_map] at hl
        rcases hl with rfl | ⟨u, hu, rfl⟩
        · omega
        · have ⟨hw, hv⟩ := hwf φ (by simp)
          simp only [CNFFormula.WellFormed, List.all_eq_true, decide_eq_true_eq] at hw
          have := hw d hd u hu
          omega
      · exact disjOrClauses_wellFormed m V (idx + 1) fs (by omega)
          (fun ψ hψ => hwf ψ (by simp [hψ])) c hc

/-- `disjunctiveOrList` preserves well-formedness. -/
theorem disjunctiveOrList_wellFormed {fs : List CNFFormula}
    (hwf : ∀ φ ∈ fs, φ.WellFormed = true) :
    (disjunctiveOrList fs).WellFormed = true := by
  simp only [CNFFormula.WellFormed, disjunctiveOrList, List.all_eq_true, List.mem_cons]
  rintro c (rfl | hc) l hl
  · simp only [List.mem_map, List.mem_range] at hl
    rcases hl with ⟨i, hi, rfl⟩
    exact decide_eq_true (by omega)
  · exact decide_eq_true (disjOrClauses_wellFormed fs.length (maxNumVars fs) 0 fs (by omega)
      (fun φ hφ => ⟨hwf φ hφ, le_maxNumVars hφ⟩) c hc l hl)

private theorem mem_disjOrClauses_of_getElem (m : Nat) :
    ∀ (idx : Nat) (fs : List CNFFormula) (j : Nat) (hj : j < fs.length) (c : Clause),
      c ∈ fs[j].clauses → ((idx + j, false) :: shiftClause m c) ∈ disjOrClauses m idx fs
  | _, [], j, hj, _, _ => by simp at hj
  | idx, φ :: fs, 0, _, c, hc => by
      simp only [Nat.add_zero, List.getElem_cons_zero] at hc ⊢
      simp only [disjOrClauses, List.mem_append, List.mem_map]
      exact Or.inl ⟨c, hc, rfl⟩
  | idx, φ :: fs, j + 1, hj, c, hc => by
      simp only [List.getElem_cons_succ] at hc
      simp only [disjOrClauses, List.mem_append]
      right
      have h := mem_disjOrClauses_of_getElem m (idx + 1) fs j (by simp at hj; omega) c hc
      rwa [show idx + 1 + j = idx + (j + 1) by omega] at h

private theorem disjOrClauses_sat_of_mem (m : Nat) (i : Nat) (αi : Nat → Bool) :
    ∀ (idx : Nat) (fs : List CNFFormula),
      idx + fs.length ≤ m →
      (∀ (j : Nat) (hj : j < fs.length), idx + j = i → evalCNF αi fs[j] = true) →
      ∀ c ∈ disjOrClauses m idx fs,
        evalClause (fun u => if u < m then u == i else αi (u - m)) c = true
  | _, [], _, _, c, hc => by simp [disjOrClauses] at hc
  | idx, φ :: fs, hlen, hsat, c, hc => by
      simp only [List.length_cons] at hlen
      simp only [disjOrClauses, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨d, hd, rfl⟩ | hc
      · by_cases hi : idx = i
        · subst hi
          have hφ := hsat 0 (by simp) (by omega)
          simp only [List.getElem_cons_zero, evalCNF, List.all_eq_true] at hφ
          simp only [evalClause, List.any_cons]
          change (evalLit (fun u => if u < m then u == idx else αi (u - m)) (idx, false) ||
            evalClause (fun u => if u < m then u == idx else αi (u - m)) (shiftClause m d)) = true
          rw [evalClause_shiftClause]
          have hsh : evalClause (fun u => if u + m < m then u + m == idx else αi (u + m - m)) d =
              evalClause αi d := by
            refine evalClause_congr fun l _ => ?_
            have hnot : ¬ (l.1 + m < m) := by omega
            simp [hnot]
          rw [hsh, hφ d hd, Bool.or_true]
        · have hlt : idx < m := by omega
          simp only [evalClause, List.any_cons, evalLit, hlt, ↓reduceIte]
          have hbe : (idx == i) = false := by simp [hi]
          simp [hbe]
      · exact disjOrClauses_sat_of_mem m i αi (idx + 1) fs (by omega)
          (fun j hj heq => hsat (j + 1) (by simp; omega) (by omega)) c hc

/-- Exact satisfiability equivalence for `disjunctiveOrList`:
`isSat (disjunctiveOrList fs) ↔ ∃ φ ∈ fs, isSat φ`. -/
theorem isSat_disjunctiveOrList (fs : List CNFFormula) :
    isSat (disjunctiveOrList fs) ↔ ∃ φ ∈ fs, isSat φ := by
  constructor
  · rintro ⟨α, hα⟩
    simp only [evalCNF, disjunctiveOrList, List.all_cons, Bool.and_eq_true, List.all_eq_true] at hα
    rcases hα with ⟨hsel, hrest⟩
    simp only [evalClause, List.any_map, List.any_eq_true, List.mem_range, Function.comp_def,
      evalLit, beq_true] at hsel
    rcases hsel with ⟨i, hi, hαi⟩
    refine ⟨fs[i], List.getElem_mem hi, fun u => α (u + fs.length), ?_⟩
    simp only [evalCNF, List.all_eq_true]
    intro c hc
    have hmem := mem_disjOrClauses_of_getElem fs.length 0 fs i hi c hc
    simp only [Nat.zero_add] at hmem
    have hcsat := hrest _ hmem
    simp only [evalClause, List.any_cons, evalLit, hαi] at hcsat
    change (false || evalClause α (shiftClause fs.length c)) = true at hcsat
    rw [Bool.false_or, evalClause_shiftClause] at hcsat
    exact hcsat
  · rintro ⟨φ, hφ, αi, hαi⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hφ
    refine ⟨fun u => if u < fs.length then u == i else αi (u - fs.length), ?_⟩
    simp only [evalCNF, disjunctiveOrList, List.all_cons, Bool.and_eq_true, List.all_eq_true]
    constructor
    · simp only [evalClause, List.any_map, List.any_eq_true, List.mem_range, Function.comp_def,
        evalLit]
      exact ⟨i, hi, by simp [hi]⟩
    · exact disjOrClauses_sat_of_mem fs.length i αi 0 fs (by omega)
        (fun j hj heq => by
          have : j = i := by omega
          subst this; exact hαi)

/-- Canonical tautological clause `[x₀ ∨ ¬x₀]` used for satisfiability-preserving CNF padding. -/
def tautClause : Clause := [(0, true), (0, false)]

/-- Satisfiability-preserving CNF padding: ensures `numVars ≥ 1` and appends `m` copies of
`tautClause`. -/
def padCNF (m : Nat) (φ : CNFFormula) : CNFFormula :=
  ⟨max φ.numVars 1, φ.clauses ++ List.replicate m tautClause⟩

/-- `padCNF` preserves well-formedness. -/
theorem padCNF_wellFormed {φ : CNFFormula} (hwf : φ.WellFormed = true) (m : Nat) :
    (padCNF m φ).WellFormed = true := by
  simp only [CNFFormula.WellFormed, padCNF, List.all_append, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hwf ⊢
  constructor
  · intro c hc l hl
    exact decide_eq_true (Nat.lt_of_lt_of_le (hwf c hc l hl) (Nat.le_max_left _ _))
  · intro c hc l hl
    rw [List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩
    simp only [tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    have h1 : 0 < max φ.numVars 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
    rcases hl with rfl | rfl <;> exact decide_eq_true h1

/-- `padCNF` preserves evaluation under every assignment. -/
theorem evalCNF_padCNF (α : Nat → Bool) (m : Nat) (φ : CNFFormula) :
    evalCNF α (padCNF m φ) = evalCNF α φ := by
  simp only [evalCNF, padCNF, List.all_append]
  have htaut : (List.replicate m tautClause).all (evalClause α) = true := by
    simp only [List.all_eq_true]
    intro c hc
    rw [List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩
    simp only [tautClause, evalClause, List.any_cons, evalLit]
    cases α 0 <;> rfl
  rw [htaut, Bool.and_true]

/-- `padCNF` preserves satisfiability exactly. -/
theorem isSat_padCNF (m : Nat) (φ : CNFFormula) :
    isSat (padCNF m φ) ↔ isSat φ := by
  simp only [isSat, evalCNF_padCNF]

/-- Exact linear bit-length growth of `padCNF`. -/
theorem padCNF_encodeCNF_length (m : Nat) (φ : CNFFormula) :
    (encodeCNF (padCNF m φ)).length =
      2 * max φ.numVars 1 + 2 +
        (encodeList (φ.clauses.map encodeClause)).length +
        m * (2 * (encodeClause tautClause).length + 2) := by
  simp only [encodeCNF, padCNF, pairWord_length, unaryWord_length, List.map_append,
    encodeList_append_length, List.map_replicate]
  have hrep : (encodeList (List.replicate m (encodeClause tautClause))).length =
      m * (2 * (encodeClause tautClause).length + 2) := by
    induction m with
    | zero => simp
    | succ k ih =>
        rw [List.replicate_succ, encodeList_cons, pairWord_length, ih, Nat.succ_mul k]
        omega
  rw [hrep]
  omega

/-! ## Section 4: Membership Comparability (`InPMc`), `P`-Selectivity, `P`-Cheatability, and Lattice -/

/-- **Polynomial-Time `g`-Membership Comparable Sets (`InPMc g A`, Ogihara 1995):**
There exists a concrete polynomial-time `WordProg` `f` such that for every length bound `N` and
every list `xs` of at least `g N` strings of length `≤ N`, `f(N, xs)` outputs a forbidden
bit-vector differing from `(A(xs[0]), ..., A(xs[g N - 1]))` on at least one coordinate
`j : Fin (g N)`. -/
def InPMc (g : Nat → Nat) (A : Word → Bool) : Prop :=
  ∃ f : WordProg, HasPolyTime f ∧
    ∀ (N : Nat) (xs : List Word),
      g N ≤ xs.length →
      (∀ w ∈ xs, w.length ≤ N) →
      ∃ j : Fin (g N),
        A (xs.getD j.val []) ≠
          (f.run (pairWord (unaryWord N) (encodeList xs))).getD j.val false

/-- Tuple specialization of `InPMc g A`: on any `k = g N`-tuple `x : Fin (g N) → Word` with
`∀ j, (x j).length ≤ N`, the comparator outputs a forbidden bit-vector `b ≠ (fun j => A (x j))`. -/
theorem InPMc.applyTuple {g : Nat → Nat} {A : Word → Bool}
    {f : WordProg}
    (hf : ∀ (N : Nat) (xs : List Word), g N ≤ xs.length → (∀ w ∈ xs, w.length ≤ N) →
      ∃ j : Fin (g N),
        A (xs.getD j.val []) ≠
          (f.run (pairWord (unaryWord N) (encodeList xs))).getD j.val false)
    (N : Nat) (x : Fin (g N) → Word) (hlen : ∀ j, (x j).length ≤ N) :
    (fun j : Fin (g N) => A (x j)) ≠
      (fun j : Fin (g N) =>
        (f.run (pairWord (unaryWord N) (encodeList (List.ofFn x)))).getD j.val false) := by
  have h1 : g N ≤ (List.ofFn x).length := by simp
  have h2 : ∀ w ∈ List.ofFn x, w.length ≤ N := by
    intro w hw
    rw [List.mem_ofFn] at hw
    rcases hw with ⟨j, rfl⟩
    exact hlen j
  obtain ⟨j, hj⟩ := hf N (List.ofFn x) h1 h2
  intro heq
  have hAt := congrFun heq j
  have hget : (List.ofFn x).getD j.val [] = x j := by
    simp [List.getD, j.isLt]
  rw [hget] at hj
  exact hj hAt

/-- **Selman (1979) `P`-Selective Sets (`InPSelective A`):**
There exists a concrete polynomial-time selector `sel : WordProg` such that for all `x, y : Word`,
`sel(x, y) ∈ {x, y}` and `(A x = true ∨ A y = true) → A (sel(x, y)) = true`. -/
def InPSelective (A : Word → Bool) : Prop :=
  ∃ sel : WordProg, HasPolyTime sel ∧
    ∀ x y : Word,
      (sel.run (pairWord x y) = x ∨ sel.run (pairWord x y) = y) ∧
      ((A x = true ∨ A y = true) → A (sel.run (pairWord x y)) = true)

/-- **Bounded-Query Output-Cardinality Membership Enumerability (`InPMcCard g m A`):**
Given `N` and `xs` of length `≥ g N` with all strings of length `≤ N`, a polynomial-time
`WordProg` outputs an `encodeList` of at most `m N` candidate bit-vectors containing the true
membership vector `List.ofFn (fun j : Fin (g N) => A (xs.getD j.val []))`. -/
def InPMcCard (g m : Nat → Nat) (A : Word → Bool) : Prop :=
  ∃ f : WordProg, HasPolyTime f ∧
    ∀ (N : Nat) (xs : List Word),
      g N ≤ xs.length →
      (∀ w ∈ xs, w.length ≤ N) →
      let cands := decodeList (f.run (pairWord (unaryWord N) (encodeList xs)))
      cands.length ≤ m N ∧
        List.ofFn (fun j : Fin (g N) => A (xs.getD j.val [])) ∈ cands

/-- **Beigel (1987) `k`-Cheatable Sets (`InPCheatable k A`):**
Given `2 ^ k` inputs, a polynomial-time function narrows their joint membership vector to at
most `2 ^ k` candidates out of `2 ^ (2 ^ k)`. -/
def InPCheatable (k : Nat) (A : Word → Bool) : Prop :=
  InPMcCard (fun _ => 2 ^ k) (fun _ => 2 ^ k) A

/-- **`p_subset_pmc_one`:** `InP A ↔ InPMc (fun _ => 1) A`.
Forbidding a single bit `b ∈ {false, true}` on `[x]` uniquely determines `A x = !b`. -/
theorem p_subset_pmc_one (A : Word → Bool) :
    InP A ↔ InPMc (fun _ => 1) A := by
  constructor
  · rintro ⟨p, hp, hspec⟩
    refine ⟨progNot (.comp p (.comp .fst .snd)),
      hasPolyTime_progNot (hasPolyTime_comp hp (hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd)),
      fun N xs hlen _ => ?_⟩
    cases xs with
    | nil => simp at hlen
    | cons x0 rest =>
        refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
        simp only [run_progNot, run_comp, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord,
          encodeList_cons, hspec x0, List.getD_cons_zero]
        cases A x0 <;> decide
  · rintro ⟨f, hf, hspec⟩
    let decP : WordProg :=
      progNot (.comp f (.pair (progUnaryLen .id) (.pair .id (.const []))))
    refine ⟨decP, hasPolyTime_progNot (hasPolyTime_comp hf
      (hasPolyTime_pair (hasPolyTime_progUnaryLen hasPolyTime_id)
        (hasPolyTime_pair hasPolyTime_id (hasPolyTime_const [])))), fun x => ?_⟩
    obtain ⟨⟨j, hj⟩, hne⟩ := hspec x.length [x] (Nat.le_refl 1) (fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw; exact Nat.le_refl _)
    have hj0 : j = 0 := by dsimp at hj; omega
    subst hj0
    simp only [decP, run_progNot, run_comp, run_pair, run_progUnaryLen, run_id, run_const,
      List.headD_cons]
    simp only [List.getD_cons_zero, encodeList_cons, encodeList_nil] at hne
    have hhd : (f.run (pairWord (unaryWord x.length) (pairWord x []))).headD false =
        (f.run (pairWord (unaryWord x.length) (pairWord x []))).getD 0 false := by
      cases f.run (pairWord (unaryWord x.length) (pairWord x [])) <;> rfl
    rw [hhd]
    cases hAx : A x <;> cases hfx : (f.run (pairWord (unaryWord x.length) (pairWord x []))).getD 0 false
    · rw [hAx, hfx] at hne; exact absurd rfl hne
    · rfl
    · rfl
    · rw [hAx, hfx] at hne; exact absurd rfl hne

/-- Every language in `InP` is `P`-selective. -/
theorem inP_implies_pSelective {A : Word → Bool} (hA : InP A) : InPSelective A := by
  rcases hA with ⟨p, hp, hspec⟩
  refine ⟨.cond (.comp p .fst) .fst .snd,
    hasPolyTime_cond (hasPolyTime_comp hp hasPolyTime_fst) hasPolyTime_fst hasPolyTime_snd,
    fun x y => ?_⟩
  simp only [run_cond, run_comp, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, hspec x]
  cases hAx : A x
  · exact ⟨Or.inr rfl, fun h => by rcases h with h1 | h2; exact absurd h1 (by simp); exact h2⟩
  · exact ⟨Or.inl rfl, fun _ => hAx⟩

/-- **`pselective_subset_pmc_two`:** Every Selman `P`-selective set belongs to `P-mc(2)`:
if `sel(x₀, x₁) = x₀` forbid `[false, true]`, otherwise forbid `[true, false]`. -/
theorem pselective_subset_pmc_two {A : Word → Bool} (hS : InPSelective A) :
    InPMc (fun _ => 2) A := by
  rcases hS with ⟨sel, hsel, hspec⟩
  let x0P : WordProg := .comp .fst .snd
  let x1P : WordProg := .comp .fst (.comp .snd .snd)
  let f : WordProg :=
    .cond (.eqWord (.comp sel (.pair x0P x1P)) x0P)
      (.const [false, true]) (.const [true, false])
  have hx0 : HasPolyTime x0P := hasPolyTime_comp hasPolyTime_fst hasPolyTime_snd
  have hx1 : HasPolyTime x1P :=
    hasPolyTime_comp hasPolyTime_fst (hasPolyTime_comp hasPolyTime_snd hasPolyTime_snd)
  refine ⟨f, hasPolyTime_cond (hasPolyTime_eqWord (hasPolyTime_comp hsel (hasPolyTime_pair hx0 hx1))
    hx0) (hasPolyTime_const _) (hasPolyTime_const _), fun N xs hlen _ => ?_⟩
  cases xs with
  | nil => simp at hlen
  | cons x0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons x1 tail =>
          obtain ⟨hmem, himp⟩ := hspec x0 x1
          simp only [f, x0P, x1P, run_cond, run_eqWord, run_comp, run_pair, run_fst, run_snd,
            run_const, fstWord_pairWord, sndWord_pairWord, encodeList_cons, List.headD_cons]
          by_cases hsel0 : sel.run (pairWord x0 x1) = x0
          · simp only [hsel0, beq_self_eq_true, ↓reduceIte]
            cases h0 : A x0 with
            | true => exact ⟨⟨0, by omega⟩, by simp [h0]⟩
            | false =>
                cases h1 : A x1 with
                | false => exact ⟨⟨1, by omega⟩, by simp [h1]⟩
                | true =>
                    have hcontra := himp (Or.inr h1)
                    rw [hsel0, h0] at hcontra; cases hcontra
          · have hsel1 : sel.run (pairWord x0 x1) = x1 := by
              rcases hmem with h | h
              · exact absurd h hsel0
              · exact h
            have hbeq : (sel.run (pairWord x0 x1) == x0) = false :=
              beq_false_of_ne hsel0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            cases h1 : A x1 with
            | true => exact ⟨⟨1, by omega⟩, by simp [h1]⟩
            | false =>
                cases h0 : A x0 with
                | false => exact ⟨⟨0, by omega⟩, by simp [h0]⟩
                | true =>
                    have hcontra := himp (Or.inl h0)
                    rw [hsel1, h1] at hcontra; cases hcontra

/-- All `2 ^ m` binary words of exact length `m`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 => (allWordsOfLen m).map (false :: ·) ++ (allWordsOfLen m).map (true :: ·)

private theorem allWordsOfLen_length : ∀ m : Nat, (allWordsOfLen m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [allWordsOfLen, List.length_append, List.length_map, allWordsOfLen_length m,
        Nat.pow_succ]
      omega

private theorem mem_allWordsOfLen_iff : ∀ (m : Nat) (w : Word), w ∈ allWordsOfLen m ↔ w.length = m
  | 0, [] => by simp [allWordsOfLen]
  | 0, _ :: _ => by simp [allWordsOfLen]
  | m + 1, [] => by simp [allWordsOfLen]
  | m + 1, b :: bs => by
      simp only [allWordsOfLen, List.mem_append, List.mem_map, List.length_cons]
      cases b
      · simp [mem_allWordsOfLen_iff m bs]
      · simp [mem_allWordsOfLen_iff m bs]

private theorem allWordsOfLen_nodup : ∀ m : Nat, (allWordsOfLen m).Nodup
  | 0 => by simp [allWordsOfLen]
  | m + 1 => by
      have ih := allWordsOfLen_nodup m
      simp only [allWordsOfLen, List.nodup_append]
      refine ⟨List.Pairwise.map (false :: ·) (fun _ _ hne heq => hne (by injection heq)) ih,
        List.Pairwise.map (true :: ·) (fun _ _ hne heq => hne (by injection heq)) ih, ?_⟩
      intro u hu v hv
      rw [List.mem_map] at hu hv
      rcases hu with ⟨_, _, rfl⟩
      rcases hv with ⟨_, _, rfl⟩
      intro h; cases h

private theorem exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], _, _, hlt => by simp at hlt
  | x :: xs, ys, hnd, hlt => by
      rw [List.nodup_cons] at hnd
      by_cases hx : x ∈ ys
      · have hfilt : (ys.filter (· != x)).length < ys.length := by
          clear hnd hlt
          induction ys with
          | nil => simp at hx
          | cons y ys ih =>
              simp only [List.mem_cons] at hx
              simp only [List.filter_cons, List.length_cons]
              by_cases hyx : y = x
              · subst hyx
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                exact Nat.lt_succ_of_le (List.length_filter_le _ _)
              · have hne : (y != x) = true := bne_iff_ne.mpr hyx
                simp only [hne, ↓reduceIte, List.length_cons]
                rcases hx with rfl | hx
                · exact absurd rfl hyx
                · exact Nat.succ_lt_succ (ih hx)
        simp only [List.length_cons] at hlt
        obtain ⟨z, hz_xs, hz_not⟩ :=
          exists_not_mem_of_nodup_lt hnd.2 (show (ys.filter (· != x)).length < xs.length by omega)
        refine ⟨z, List.mem_cons_of_mem _ hz_xs, fun hz_ys => hz_not ?_⟩
        rw [List.mem_filter]
        exact ⟨hz_ys, bne_iff_ne.mpr (fun heq => hnd.1 (heq ▸ hz_xs))⟩
      · exact ⟨x, List.mem_cons_self, hx⟩

/-- **`pcheatable_subset_pmc`:** Every `k`-cheatable set is `2 ^ k`-membership
comparable (`InPMc (fun _ => 2 ^ k) A`). -/
theorem pcheatable_subset_pmc {k : Nat} {A : Word → Bool}
    (hC : InPCheatable k A) : InPMc (fun _ => 2 ^ k) A := by
  rcases hC with ⟨f, hf, hspec⟩
  let m := 2 ^ k
  let candsW := allWordsOfLen m
  let inListP : WordProg :=
    progAnyList (.comp f foldOrig) (.eqWord .fst (.comp foldElem .snd))
  let pickStep : WordProg := .cond inListP foldAcc foldElem
  let picker : WordProg := .foldList (.const (encodeList candsW)) (.const []) pickStep
  have hstep : HasPolyTime pickStep :=
    hasPolyTime_cond
      (hasPolyTime_progAnyList (hasPolyTime_comp hf hasPolyTime_foldOrig)
        (hasPolyTime_eqWord hasPolyTime_fst (hasPolyTime_comp hasPolyTime_foldElem hasPolyTime_snd)))
      hasPolyTime_foldAcc hasPolyTime_foldElem
  have hfold_spec : ∀ (orig : Word) (idx : Nat) (es : List Word),
      (∃ v ∈ es, v ∉ decodeList (f.run orig)) →
      let out := foldListState pickStep orig [] idx es
      out ∈ es ∧ out ∉ decodeList (f.run orig) := by
    intro orig idx es
    induction es generalizing idx with
    | nil => rintro ⟨_, h, _⟩; simp at h
    | cons e es ih =>
        intro hex
        rw [foldListState]
        simp only [pickStep, inListP, run_cond, run_progAnyList, run_comp, run_eqWord, foldOrig,
          foldAcc, foldElem, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        by_cases he : e ∈ decodeList (f.run orig)
        · have hany : (decodeList (f.run orig)).any (fun u => (u == e)) = true :=
            List.any_eq_true.mpr ⟨e, he, beq_self_eq_true e⟩
          simp only [hany, ↓reduceIte]
          have hex' : ∃ v ∈ es, v ∉ decodeList (f.run orig) := by
            rcases hex with ⟨v, hv, hnot⟩
            simp only [List.mem_cons] at hv
            rcases hv with rfl | hv
            · exact absurd he hnot
            · exact ⟨v, hv, hnot⟩
          have ⟨hm, hnm⟩ := ih (idx + 1) hex'
          exact ⟨List.mem_cons_of_mem _ hm, hnm⟩
        · have hany : (decodeList (f.run orig)).any (fun u => (u == e)) = false := by
            rw [List.any_eq_false]
            intro u hu hbeq
            rw [beq_iff_eq] at hbeq
            subst hbeq
            exact he hu
          simp only [hany, Bool.false_eq_true, ↓reduceIte]
          exact ⟨List.mem_cons_self, he⟩
  have hfold_len : ∀ (orig : Word) (idx : Nat) (es : List Word),
      (∀ v ∈ es, v.length ≤ m) →
      (foldListState pickStep orig [] idx es).length ≤ m := by
    intro orig idx es hle
    induction es generalizing idx with
    | nil => simp [foldListState]
    | cons e es ih =>
        rw [foldListState]
        simp only [pickStep, inListP, run_cond, run_progAnyList, run_comp, run_eqWord, foldOrig,
          foldAcc, foldElem, run_fst, run_snd, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
        split
        · exact ih (idx + 1) (fun u hu => hle u (List.mem_cons_of_mem _ hu))
        · exact hle e List.mem_cons_self
  have hpicker : HasPolyTime picker := by
    refine hasPolyTime_foldList (hasPolyTime_const _) (hasPolyTime_const []) hstep
      ⟨PolyBound.const m, fun x suf i ⟨pref, hpre, _⟩ => ?_⟩
    rw [run_const, PolyBound.eval_const]
    refine hfold_len x i suf fun v hv => ?_
    have hmem : v ∈ candsW := by
      have hdec : decodeList (encodeList candsW) = candsW := decodeList_encodeList candsW
      rw [run_const, hdec] at hpre
      rw [← hpre, List.mem_append]; exact Or.inr hv
    exact Nat.le_of_eq ((mem_allWordsOfLen_iff m v).mp hmem)
  refine ⟨picker, hpicker, fun N xs hlen hbound => ?_⟩
  obtain ⟨hcard, htrue⟩ := hspec N xs hlen hbound
  let inp := pairWord (unaryWord N) (encodeList xs)
  have hlt : (decodeList (f.run inp)).length < candsW.length := by
    rw [allWordsOfLen_length]
    exact Nat.lt_of_le_of_lt hcard Nat.lt_two_pow_self
  obtain ⟨v0, hv0_mem, hv0_not⟩ := exists_not_mem_of_nodup_lt (allWordsOfLen_nodup m) hlt
  have ⟨hout_mem, hout_not⟩ := hfold_spec inp 0 candsW ⟨v0, hv0_mem, hv0_not⟩
  have hrun_eq : picker.run inp = foldListState pickStep inp [] 0 candsW := by
    simp only [picker, run_foldList, run_const, decodeList_encodeList]
  have hout_len : (picker.run inp).length = m := by
    rw [hrun_eq]
    exact (mem_allWordsOfLen_iff m _).mp hout_mem
  have hne_vec : List.ofFn (fun j : Fin m => A (xs.getD j.val [])) ≠ picker.run inp := by
    intro heq
    rw [hrun_eq] at heq
    rw [← heq] at hout_not
    exact hout_not htrue
  by_contra hall
  apply hne_vec
  apply List.ext_getElem
  · simp [hout_len]
  · intro i h1 h2
    have hi : i < m := by simpa using h1
    have hEq : A (xs.getD i []) = (picker.run inp).getD i false := by
      by_contra hne
      exact hall ⟨⟨i, hi⟩, hne⟩
    simp only [List.getElem_ofFn]
    have hget : (picker.run inp).getD i false = (picker.run inp)[i]'h2 := by
      simp [List.getD, h2]
    rw [hEq, hget]

/-- **`pmc_mono`:** Monotonicity of `InPMc` in the query-tuple size `g`. -/
theorem pmc_mono {g₁ g₂ : Nat → Nat} {A : Word → Bool}
    (hle : ∀ N, g₁ N ≤ g₂ N) (h : InPMc g₁ A) : InPMc g₂ A := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨f, hf, fun N xs hlen hbound => ?_⟩
  obtain ⟨j, hj⟩ := hspec N xs (Nat.le_trans (hle N) hlen) hbound
  exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (hle N)⟩, hj⟩

/-- **`pmc_closed_compl`:** `InPMc g` is closed under complementation for EVERY `g : Nat → Nat`. -/
theorem pmc_closed_compl (g : Nat → Nat) (A : Word → Bool) :
    InPMc g A ↔ InPMc g (fun x => !A x) := by
  have hdir : ∀ B : Word → Bool, InPMc g B → InPMc g (fun x => !B x) := by
    intro B ⟨f, hf, hspec⟩
    let xsLenP : WordProg := progUnaryLen (.comp .snd .id)
    let f' : WordProg := progPadNot xsLenP f
    refine ⟨f', hasPolyTime_progPadNot (hasPolyTime_progUnaryLen (hasPolyTime_comp hasPolyTime_snd
      hasPolyTime_id)) hf, fun N xs hlen hbound => ?_⟩
    obtain ⟨j, hj⟩ := hspec N xs hlen hbound
    refine ⟨j, ?_⟩
    have hj_lt : j.val < (encodeList xs).length := by
      have h1 := decodeList_length_le (encodeList xs)
      rw [decodeList_encodeList] at h1
      omega
    simp only [f', xsLenP, run_progPadNot, run_progUnaryLen, run_comp, run_snd, run_id,
      sndWord_pairWord, unaryWord_length]
    rw [padNotWord_getD _ hj_lt]
    intro heq
    apply hj
    cases B (xs.getD j.val []) <;> cases (f.run (pairWord (unaryWord N) (encodeList xs))).getD j.val false <;>
      simp_all
  exact ⟨hdir A, fun h => by
    have h2 := hdir (fun x => !A x) h
    have heq : (fun x => !!A x) = A := by funext x; simp
    rwa [heq] at h2⟩

/-- **`pmc_closed_manyOne`:** Closure of `InPMc` under concrete polynomial-time many-one
reductions with explicit length bound `p`: `A ≤_m^p B` and `B ∈ P-mc(g)` imply
`A ∈ P-mc(fun N => g (p.eval N))`. -/
theorem pmc_closed_manyOne {p : PolyBound} {g : Nat → Nat} {A B : Word → Bool}
    (hred : ManyOneReducesWithBound p A B) (hB : InPMc g B) :
    InPMc (fun N => g (p.eval N)) A := by
  rcases hred with ⟨r, hr, hrLen, hrSpec⟩
  rcases hB with ⟨f, hf, hfSpec⟩
  let f' : WordProg :=
    .comp f (.pair (progPolyBound p .fst) (progMapList .snd (.comp r .fst)))
  refine ⟨f', hasPolyTime_comp hf (hasPolyTime_pair (hasPolyTime_progPolyBound p hasPolyTime_fst)
    (hasPolyTime_progMapList hasPolyTime_snd (hasPolyTime_comp hr hasPolyTime_fst))),
    fun N xs hlen hbound => ?_⟩
  let ys := xs.map r.run
  have hys_len : g (p.eval N) ≤ ys.length := by simpa [ys] using hlen
  have hys_bound : ∀ y ∈ ys, y.length ≤ p.eval N := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨w, hw, rfl⟩
    exact Nat.le_trans (hrLen w) (p.mono (hbound w hw))
  obtain ⟨j, hj⟩ := hfSpec (p.eval N) ys hys_len hys_bound
  refine ⟨j, ?_⟩
  have hj_xs : j.val < xs.length := Nat.lt_of_lt_of_le j.isLt hlen
  have hget_ys : ys.getD j.val [] = r.run (xs.getD j.val []) := by
    simp [ys, List.getD, hj_xs]
  rw [hget_ys, ← hrSpec] at hj
  simpa [f', ys, unaryWord_length] using hj

/-- Constant-arity `P-mc(k)` is closed under arbitrary polynomial-time many-one reductions. -/
theorem pmc_const_closed_manyOne {k : Nat} {A B : Word → Bool}
    (hred : ManyOneReduces A B) (hB : InPMc (fun _ => k) B) :
    InPMc (fun _ => k) A := by
  rcases hred with ⟨p, hp⟩
  exact pmc_closed_manyOne hp hB

/-- `P-mc(c log n)` is closed under length-preserving many-one reductions (`|r x| ≤ |x|`). -/
theorem pmc_clog_closed_lenPreserving_manyOne {a b : Nat} {A B : Word → Bool}
    (hred : ∃ r : WordProg, HasPolyTime r ∧ (∀ x, (r.run x).length ≤ x.length) ∧
      (∀ x, A x = B (r.run x)))
    (hB : InPMc (fun N => a * Nat.log 2 N / b) B) :
    InPMc (fun N => a * Nat.log 2 N / b) A := by
  rcases hred with ⟨r, hr, hrLen, hrSpec⟩
  rcases hB with ⟨f, hf, hfSpec⟩
  let f' : WordProg := .comp f (.pair .fst (progMapList .snd (.comp r .fst)))
  refine ⟨f', hasPolyTime_comp hf (hasPolyTime_pair hasPolyTime_fst
    (hasPolyTime_progMapList hasPolyTime_snd (hasPolyTime_comp hr hasPolyTime_fst))),
    fun N xs hlen hbound => ?_⟩
  let ys := xs.map r.run
  have hys_len : a * Nat.log 2 N / b ≤ ys.length := by simpa [ys] using hlen
  have hys_bound : ∀ y ∈ ys, y.length ≤ N := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨w, hw, rfl⟩
    exact Nat.le_trans (hrLen w) (hbound w hw)
  obtain ⟨j, hj⟩ := hfSpec N ys hys_len hys_bound
  refine ⟨j, ?_⟩
  have hj_xs : j.val < xs.length := Nat.lt_of_lt_of_le j.isLt hlen
  have hget_ys : ys.getD j.val [] = r.run (xs.getD j.val []) := by
    simp [ys, List.getD, hj_xs]
  rw [hget_ys, ← hrSpec] at hj
  simpa [f', ys] using hj

end PNP.Ogihara95MembershipCompCore
