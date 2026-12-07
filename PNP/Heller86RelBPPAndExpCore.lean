/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relativized Polynomial, Probabilistic, and Exponential Oracle Classes (Heller 1986)

This module builds the concrete operational foundation for Hans Heller,
*"On relativized exponential and probabilistic complexity classes"*,
*Information and Control* 71(3):231–243 (December 1986),
`doi:10.1016/s0019-9958(86)80012-2`.

## Core Components

1. **Binary Words, Fixed-Length Domains, Bitwise XOR, and Oracles:**
   - Binary words `Word := List Bool`, decision oracles `Oracle := Word → Bool`,
     unary words `unaryWord n`, duplicate-free enumeration `wordList n` and
     `allWordsOfLen n : Finset Word` of cardinality `2 ^ n`, bitwise `xorWord`,
     and bijective fixed-length conversion `wordOfNat` / `natOfWord`.
2. **Unified Concrete Clocked Oracle Machines (`OracleMachine`, `OracleProgram`):**
   - Step-bounded uniform oracle machines with explicit step/query clock `stepBound`,
     query-length bound `maxQueryLen`, `.halt`, `.silent`, and `.query` actions,
     concrete execution `execSteps` returning both decision bit and `queriedStrings`,
     fuel-monotone halting predicate `HaltsWith`, and oracle-agreement coupling
     (`runMachinePair_eq_of_oracle_agree_on_queried`).
   - Countable `Nat.Partrec.Code`-backed `OracleProgram` with explicit totality
     predicate `IsTotal`, surjective enumeration `enumProgram`, and both polynomial
     (`toPolyMachine`) and exponential (`toExpMachine`) clock interpretations.
3. **Nine Concrete Relativized Complexity Classes:**
   - `InPA`, `InNPA`, `InCoNPA`, `InDelta2PA`, `InSigma2PA`, `InPi2PA`,
     `InBPPA` (exact rational acceptance probability over `Fin (2 ^ r(|x|))` with
     `≥ 2/3` vs `≤ 1/3`), `InEXPA`, and `InNEXPA`.
4. **Relativizing Inclusions & Closure Laws:**
   - Concrete computable simulations proving for every oracle `A`:
     `P^A ⊆ NP^A ⊆ Δ_2^{P,A} ⊆ Σ_2^{P,A} ⊆ EXP^A ⊆ NEXP^A`, `Π_2^{P,A} ⊆ EXP^A`,
     `P^A ⊆ BPP^A`, and complement closures of `co-NP^A`, `Π_2^{P,A}`, `BPP^A`, and
     `EXP^A` (relativized Sipser–Gács–Lautemann `BPP^A ⊆ Σ_2^{P,A} ∩ Π_2^{P,A}` is
     established in `PNP.Heller86BPPExpCollapseAndSharpnessTheorem`).
-/

namespace PNP.Heller86

/-! ## Section 1: Binary Words, Fixed-Length Finsets, Bitwise XOR, and Oracles -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean decision oracle mapping binary words to Booleans. -/
abbrev Oracle := Word → Bool

/-- The unary word `1^n` consisting of `n` copies of `true`. -/
def unaryWord (n : ℕ) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unaryWord_length (n : ℕ) : (unaryWord n).length = n :=
  List.length_replicate

/-- Computable duplicate-free list enumerating all `2 ^ n` binary words of length `n`. -/
def wordList : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordList n).map (false :: ·) ++ (wordList n).map (true :: ·)

/-- `wordList n` contains exactly `2 ^ n` words. -/
theorem wordList_length (n : ℕ) : (wordList n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordList, ih, Nat.pow_succ, Nat.mul_two]

/-- A word belongs to `wordList n` iff its length equals `n`. -/
theorem mem_wordList_iff (n : ℕ) (w : Word) : w ∈ wordList n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordList]
    | cons b bs => simp [wordList]
  | succ n ih =>
    cases w with
    | nil => simp [wordList]
    | cons b bs =>
      cases b <;> simp [wordList, ih]

/-- `wordList n` has no duplicate words. -/
theorem wordList_nodup (n : ℕ) : (wordList n).Nodup := by
  induction n with
  | zero => simp [wordList]
  | succ n ih =>
    rw [wordList, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨u, _, rfl⟩ := ha
    obtain ⟨v, _, rfl⟩ := hb
    simp

/-- Computable `Finset` of all `2 ^ n` binary words of length `n`. -/
def allWordsOfLen (n : ℕ) : Finset Word :=
  ⟨Multiset.ofList (wordList n), wordList_nodup n⟩

/-- Membership in `allWordsOfLen n` characterizes words of length `n`. -/
@[simp] theorem mem_allWordsOfLen (n : ℕ) (w : Word) :
    w ∈ allWordsOfLen n ↔ w.length = n :=
  mem_wordList_iff n w

/-- The finite set `allWordsOfLen n` has cardinality `2 ^ n`. -/
@[simp] theorem card_allWordsOfLen (n : ℕ) : (allWordsOfLen n).card = 2 ^ n :=
  wordList_length n

/-- Convert a natural number `k` into a binary word of fixed length `m` (LSB first). -/
def wordOfNat : ℕ → ℕ → Word
  | 0, _ => []
  | m + 1, k => (k % 2 == 1) :: wordOfNat m (k / 2)

/-- Convert a binary word (LSB first) into a natural number `< 2 ^ w.length`. -/
def natOfWord : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfWord bs

/-- `wordOfNat m k` always has length `m`. -/
@[simp] theorem wordOfNat_length (m k : ℕ) : (wordOfNat m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [wordOfNat, ih]

/-- `natOfWord w` is strictly less than `2 ^ w.length`. -/
theorem natOfWord_lt (w : Word) : natOfWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfWord]
  | cons b bs ih =>
    cases b
    · simp only [natOfWord, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.pow_succ]
      omega
    · simp only [natOfWord, ↓reduceIte, List.length_cons, Nat.pow_succ]
      omega

/-- `wordOfNat` is a left inverse of `natOfWord` at length `w.length`. -/
theorem wordOfNat_natOfWord (w : Word) : wordOfNat w.length (natOfWord w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [natOfWord, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_cons,
        wordOfNat]
      have hmod : (2 * natOfWord bs) % 2 = 0 := by omega
      have hdiv : (2 * natOfWord bs) / 2 = natOfWord bs := by omega
      simp [hmod, hdiv, ih]
    · simp only [natOfWord, ↓reduceIte, List.length_cons, wordOfNat]
      have hmod : (1 + 2 * natOfWord bs) % 2 = 1 := by omega
      have hdiv : (1 + 2 * natOfWord bs) / 2 = natOfWord bs := by omega
      simp [hmod, hdiv, ih]

/-- `natOfWord` is a left inverse of `wordOfNat m` on numbers `< 2 ^ m`. -/
theorem natOfWord_wordOfNat {m k : ℕ} (hk : k < 2 ^ m) : natOfWord (wordOfNat m k) = k := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.pow_zero] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    have hdiv : k / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hk
      omega
    have hih := ih hdiv
    simp only [wordOfNat, natOfWord]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0, hih]
      omega
    · simp [h1, hih]
      omega

/-- Taking the first `m` bits of `wordOfNat (m + d) k` equals `wordOfNat m k`. -/
theorem wordOfNat_take_add (m d k : ℕ) :
    (wordOfNat (m + d) k).take m = wordOfNat m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.succ_add, wordOfNat, List.take_succ_cons, ih]

/-- `wordOfNat m k` depends only on `k % 2 ^ m`. -/
theorem wordOfNat_mod (m k : ℕ) : wordOfNat m (k % 2 ^ m) = wordOfNat m k := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    have h1 : (k % 2 ^ (m + 1)) % 2 = k % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mod_mul_right_mod k 2 (2 ^ m)
    have h2 : (k % 2 ^ (m + 1)) / 2 = (k / 2) % 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    simp [wordOfNat, h1, h2, ih]

/-- Explicit bijection `Fin (2 ^ m) → Word` producing all `2 ^ m` words of length `m`. -/
def wordOfFin (m : ℕ) (c : Fin (2 ^ m)) : Word := wordOfNat m c.val

/-- `wordOfFin m c` always has length `m`. -/
@[simp] theorem wordOfFin_length (m : ℕ) (c : Fin (2 ^ m)) : (wordOfFin m c).length = m :=
  wordOfNat_length m c.val

/-- `wordOfFin m` is injective on `Fin (2 ^ m)`. -/
theorem wordOfFin_injective (m : ℕ) : Function.Injective (wordOfFin m) := by
  intro a b h
  apply Fin.ext
  have ha := natOfWord_wordOfNat a.isLt
  have hb := natOfWord_wordOfNat b.isLt
  change natOfWord (wordOfFin m a) = a.val at ha
  change natOfWord (wordOfFin m b) = b.val at hb
  rw [← ha, ← hb, h]

/-- Bitwise XOR of two binary words (truncated to the shorter length). -/
def xorWord (u v : Word) : Word := List.zipWith xor u v

/-- Length of `xorWord u v` is `min u.length v.length`. -/
@[simp] theorem xorWord_length (u v : Word) : (xorWord u v).length = min u.length v.length :=
  List.length_zipWith

/-- Bitwise XOR is commutative. -/
theorem xorWord_comm (u v : Word) : xorWord u v = xorWord v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      simp only [xorWord, List.zipWith_cons_cons, Bool.xor_comm]
      exact congrArg _ (ih bs)

/-- Bitwise XOR is self-inverse on equal-length words: `(u ⊕ v) ⊕ v = u`. -/
theorem xorWord_cancel_right {u v : Word} (h : u.length = v.length) :
    xorWord (xorWord u v) v = u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [xorWord]
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [xorWord, List.zipWith_cons_cons, Bool.xor_assoc, bne_self_eq_false,
        Bool.xor_false]
      exact congrArg (a :: ·) (ih h)

/-- Canonical `ℕ`-encoding of a binary word via Mathlib's `Encodable (List Bool)`. -/
def encodeWord (w : Word) : ℕ := Encodable.encode w

/-- Total inverse decoder mapping `ℕ` back to a binary word (defaulting to `[]`). -/
def decodeWord (n : ℕ) : Word := (Encodable.decode (α := Word) n).getD []

/-- Decoding an encoded word recovers it verbatim. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  simp [decodeWord, encodeWord]

/-- `encodeWord` is primitive recursive. -/
theorem primrec_encodeWord : Primrec encodeWord := Primrec.encode

/-- `decodeWord` is primitive recursive. -/
theorem primrec_decodeWord : Primrec decodeWord := by
  have hdec : Primrec (Encodable.decode (α := Word)) := Primrec.decode
  have hget : Primrec (fun o : Option Word => o.getD []) :=
    (Primrec.option_casesOn Primrec.id (Primrec.const []) Primrec₂.right).of_eq fun o => by
      cases o <;> rfl
  exact hget.comp hdec

/-- Natural-number pairing `Nat.pair` is primitive recursive in both arguments. -/
theorem primrec₂_natPair : Primrec₂ Nat.pair :=
  Primrec.encode

/-- Natural-number exponentiation is primitive recursive in both arguments. -/
theorem primrec₂_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- Computable `if f a = g a then t a else e a` branch on natural numbers. -/
theorem computable_ite_eq {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f g : α → ℕ} {t e : α → σ}
    (hf : Computable f) (hg : Computable g) (ht : Computable t) (he : Computable e) :
    Computable (fun a => if f a = g a then t a else e a) := by
  have hdec : Computable (fun a => decide (f a = g a)) :=
    (Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)).to_comp.comp
      (hf.pair hg) |>.of_eq fun a => by by_cases h : f a = g a <;> simp [h]
  exact (Computable.cond hdec ht he).of_eq fun a => by by_cases h : f a = g a <;> simp [h]

/-- Computable `if f a ≤ g a then t a else e a` branch on natural numbers. -/
theorem computable_ite_le {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f g : α → ℕ} {t e : α → σ}
    (hf : Computable f) (hg : Computable g) (ht : Computable t) (he : Computable e) :
    Computable (fun a => if f a ≤ g a then t a else e a) := by
  have hdec : Computable (fun a => decide (f a ≤ g a)) :=
    (Primrec.ite Primrec.nat_le (Primrec.const true) (Primrec.const false)).to_comp.comp
      (hf.pair hg) |>.of_eq fun a => by by_cases h : f a ≤ g a <;> simp [h]
  exact (Computable.cond hdec ht he).of_eq fun a => by by_cases h : f a ≤ g a <;> simp [h]

/-- `unaryWord` is primitive recursive. -/
theorem primrec_unaryWord : Primrec unaryWord := by
  have hmap : Primrec (fun n : ℕ => (List.range n).map (fun _ => true)) :=
    Primrec.list_map Primrec.list_range (Primrec.const true)
  refine hmap.of_eq fun n => ?_
  simp [unaryWord, List.map_const']

/-- `wordOfNat` is primitive recursive in both arguments. -/
theorem primrec₂_wordOfNat : Primrec₂ wordOfNat := by
  have heq : ∀ m k, wordOfNat m k = (List.range m).map (fun i => ((k / 2 ^ i) % 2 == 1)) := by
    intro m
    induction m with
    | zero => intro k; rfl
    | succ m ih =>
      intro k
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one, wordOfNat]
      congr 1
      rw [ih (k / 2)]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.div_div_eq_div_mul]
  have hbit : Primrec₂ (fun (p : ℕ × ℕ) (i : ℕ) => ((p.2 / 2 ^ i) % 2 == 1)) := by
    have hpow : Primrec (fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2) :=
      primrec₂_pow.comp (Primrec.const 2) Primrec.snd
    have hdiv : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2 / 2 ^ q.2) :=
      Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) hpow
    have hmod : Primrec (fun q : (ℕ × ℕ) × ℕ => (q.1.2 / 2 ^ q.2) % 2) :=
      Primrec.nat_mod.comp hdiv (Primrec.const 2)
    have hpred : PrimrecPred (fun q : (ℕ × ℕ) × ℕ => (q.1.2 / 2 ^ q.2) % 2 = 1) :=
      Primrec.eq.comp hmod (Primrec.const 1)
    exact (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun q => by
      by_cases h : (q.1.2 / 2 ^ q.2) % 2 = 1 <;> simp [h]
  have hmap : Primrec (fun p : ℕ × ℕ =>
      (List.range p.1).map (fun i => ((p.2 / 2 ^ i) % 2 == 1))) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit
  exact hmap.of_eq fun p => (heq p.1 p.2).symm

/-- `xorWord` is primitive recursive in both arguments. -/
theorem primrec₂_xorWord : Primrec₂ xorWord := by
  have heq : ∀ u v : Word,
      xorWord u v =
        (List.range (min u.length v.length)).map
          (fun i => xor (u.getD i false) (v.getD i false)) := by
    intro u
    induction u with
    | nil => intro v; simp [xorWord]
    | cons a as ih =>
      intro v
      cases v with
      | nil => simp [xorWord]
      | cons b bs =>
        simp only [xorWord, List.zipWith_cons_cons, List.length_cons, Nat.add_min_add_right,
          List.range_succ_eq_map, List.map_cons, List.map_map, List.getD_cons_zero]
        congr 1
        change xorWord as bs = _
        rw [ih bs]
        apply List.map_congr_left
        intro i _
        simp [Function.comp_apply]
  have hmin : Primrec (fun p : Word × Word => min p.1.length p.2.length) := by
    have hl1 : Primrec (fun p : Word × Word => p.1.length) :=
      Primrec.list_length.comp Primrec.fst
    have hl2 : Primrec (fun p : Word × Word => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    exact (Primrec.ite (Primrec.nat_le.comp hl1 hl2) hl1 hl2).of_eq fun p => by
      by_cases h : p.1.length ≤ p.2.length
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_ge h)]
  have hbit : Primrec₂ (fun (p : Word × Word) (i : ℕ) =>
      xor (p.1.getD i false) (p.2.getD i false)) := by
    have hb1 : Primrec (fun q : (Word × Word) × ℕ => q.1.1.getD q.2 false) :=
      (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have hb2 : Primrec (fun q : (Word × Word) × ℕ => q.1.2.getD q.2 false) :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hneq : PrimrecPred (fun q : (Word × Word) × ℕ =>
        q.1.1.getD q.2 false = q.1.2.getD q.2 false) :=
      Primrec.eq.comp hb1 hb2
    exact (Primrec.ite hneq (Primrec.const false) (Primrec.const true)).of_eq fun q => by
      dsimp only
      cases h1 : q.1.1.getD q.2 false <;> cases h2 : q.1.2.getD q.2 false <;> simp
  have hmap : Primrec (fun p : Word × Word =>
      (List.range (min p.1.length p.2.length)).map
        (fun i => xor (p.1.getD i false) (p.2.getD i false))) :=
    Primrec.list_map (Primrec.list_range.comp hmin) hbit
  exact hmap.of_eq fun p => (heq p.1 p.2).symm

/-- The everywhere-false oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Oracle obtained from `A` by forcing `A w = true` while leaving all other words unchanged. -/
def insertOracle (A : Oracle) (w : Word) : Oracle :=
  fun u => if u = w then true else A u

/-- Oracle obtained from `A` by flipping the bit at `w` while leaving all other words unchanged. -/
def flipOracle (A : Oracle) (w : Word) : Oracle :=
  fun u => if u = w then !A w else A u

/-! ## Section 2: Unified Clocked Oracle Machines & Countable Programs -/

/-- A single operational step of a uniform clocked oracle machine. -/
inductive MAction where
  -- Halt immediately and output the given Boolean acceptance decision.
  | halt (accept : Bool)
  -- Perform one internal transition without querying the oracle.
  | silent (nextState : ℕ)
  -- Query the oracle on `w` and branch to `nextFalse` or `nextTrue`.
  | query (w : Word) (nextFalse nextTrue : ℕ)

/-- Concrete clocked oracle machine with explicit step/query clock `stepBound` and
maximum query-length bound `maxQueryLen`. -/
structure OracleMachine where
  -- Maximum number of computation/query steps allowed on inputs of length `n`.
  stepBound : ℕ → ℕ
  -- Maximum length of any queried word on inputs of length `n`.
  maxQueryLen : ℕ → ℕ
  -- Initial control state.
  initState : ℕ
  -- Deterministic transition function `step x aux state`.
  step : Word → Word → ℕ → MAction

/-- Structural-recursion executor running `M` against oracle `A` on main input `x` and
auxiliary tape `aux` for `fuel` steps, returning `(accepted, queriedStrings)`. -/
def execSteps (M : OracleMachine) (A : Oracle) (x aux : Word) :
    ℕ → ℕ → Bool × Finset Word
  | 0, state =>
    match M.step x aux state with
    | .halt b => (b, ∅)
    | .silent _ => (false, ∅)
    | .query _ _ _ => (false, ∅)
  | fuel + 1, state =>
    match M.step x aux state with
    | .halt b => (b, ∅)
    | .silent next => execSteps M A x aux fuel next
    | .query w sF sT =>
      if w.length ≤ M.maxQueryLen x.length then
        let next := if A w then sT else sF
        let res := execSteps M A x aux fuel next
        (res.1, insert w res.2)
      else
        (false, ∅)

/-- Run `M` on `(x, aux)` with full budget `M.stepBound x.length`, returning both the
decision bit and the `Finset` of all queried oracle strings. -/
def runMachinePair (M : OracleMachine) (A : Oracle) (x aux : Word) : Bool × Finset Word :=
  execSteps M A x aux (M.stepBound x.length) M.initState

/-- Boolean acceptance output of `M` on `(x, aux)` relative to oracle `A`. -/
def runMachine (M : OracleMachine) (A : Oracle) (x aux : Word) : Bool :=
  (runMachinePair M A x aux).1

/-- Finite set of oracle strings queried by `M` on `(x, aux)` relative to oracle `A`. -/
def queriedStrings (M : OracleMachine) (A : Oracle) (x aux : Word) : Finset Word :=
  (runMachinePair M A x aux).2

/-- Fuel-monotone halting predicate: `M` reaches `.halt b` within `fuel` steps from `state`. -/
def HaltsWith (M : OracleMachine) (A : Oracle) (x aux : Word) : ℕ → ℕ → Bool → Prop
  | 0, state, b => M.step x aux state = .halt b
  | fuel + 1, state, b =>
    match M.step x aux state with
    | .halt b' => b' = b
    | .silent next => HaltsWith M A x aux fuel next b
    | .query w sF sT =>
      w.length ≤ M.maxQueryLen x.length ∧
        HaltsWith M A x aux fuel (if A w then sT else sF) b

/-- If `HaltsWith M A x aux fuel state b`, then `execSteps` outputs `b`. -/
theorem execSteps_fst_of_haltsWith (M : OracleMachine) (A : Oracle) (x aux : Word) :
    ∀ fuel state b, HaltsWith M A x aux fuel state b →
      (execSteps M A x aux fuel state).1 = b := by
  intro fuel
  induction fuel with
  | zero =>
    intro state b h
    simp only [HaltsWith] at h
    simp [execSteps, h]
  | succ fuel ih =>
    intro state b h
    simp only [HaltsWith] at h
    simp only [execSteps]
    cases hst : M.step x aux state with
    | halt b' =>
      rw [hst] at h
      simpa using h
    | silent next =>
      rw [hst] at h
      exact ih next b h
    | query w sF sT =>
      rw [hst] at h
      simp only [h.1, ↓reduceIte]
      exact ih (if A w then sT else sF) b h.2

/-- `HaltsWith` is monotone in the step budget `fuel`. -/
theorem haltsWith_mono (M : OracleMachine) (A : Oracle) (x aux : Word) :
    ∀ {f₁ f₂ state b}, HaltsWith M A x aux f₁ state b → f₁ ≤ f₂ →
      HaltsWith M A x aux f₂ state b := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ state b h _
    simp only [HaltsWith] at h
    cases f₂ with
    | zero => exact h
    | succ f₂ => simp [HaltsWith, h]
  | succ f₁ ih =>
    intro f₂ state b h hle
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      simp only [HaltsWith] at h ⊢
      cases hst : M.step x aux state with
      | halt b' => rw [hst] at h; exact h
      | silent next => rw [hst] at h; exact ih h hle'
      | query w sF sT =>
        rw [hst] at h
        exact ⟨h.1, ih h.2 hle'⟩

/-- If `execSteps` outputs `true` in `fuel` steps, then `HaltsWith ... fuel state true`. -/
theorem haltsWith_of_execSteps_fst_true (M : OracleMachine) (A : Oracle) (x aux : Word) :
    ∀ fuel state, (execSteps M A x aux fuel state).1 = true →
      HaltsWith M A x aux fuel state true := by
  intro fuel
  induction fuel with
  | zero =>
    intro state h
    simp only [execSteps] at h
    cases hst : M.step x aux state with
    | halt b =>
      rw [hst] at h
      simp only at h
      subst h
      exact hst
    | silent _ => rw [hst] at h; exact Bool.noConfusion h
    | query _ _ _ => rw [hst] at h; exact Bool.noConfusion h
  | succ fuel ih =>
    intro state h
    simp only [execSteps] at h
    simp only [HaltsWith]
    cases hst : M.step x aux state with
    | halt b =>
      rw [hst] at h
      simpa using h
    | silent next =>
      rw [hst] at h
      exact ih next h
    | query w sF sT =>
      rw [hst] at h
      by_cases hlen : w.length ≤ M.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte] at h
        exact ⟨hlen, ih _ h⟩
      · simp only [hlen, ↓reduceIte] at h
        exact Bool.noConfusion h

/-- Determinism of `HaltsWith`: two halting derivations from the same state agree on output. -/
theorem haltsWith_det (M : OracleMachine) (A : Oracle) (x aux : Word) {f₁ f₂ state b₁ b₂}
    (h₁ : HaltsWith M A x aux f₁ state b₁) (h₂ : HaltsWith M A x aux f₂ state b₂) :
    b₁ = b₂ := by
  have h1 := execSteps_fst_of_haltsWith M A x aux (max f₁ f₂) state b₁
    (haltsWith_mono M A x aux h₁ (le_max_left f₁ f₂))
  have h2 := execSteps_fst_of_haltsWith M A x aux (max f₁ f₂) state b₂
    (haltsWith_mono M A x aux h₂ (le_max_right f₁ f₂))
  rw [← h1, h2]

/-- Every execution of `execSteps` queries at most `fuel` oracle strings. -/
theorem card_execSteps_le (M : OracleMachine) (A : Oracle) (x aux : Word) :
    ∀ fuel state, (execSteps M A x aux fuel state).2.card ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro state
    simp only [execSteps]
    cases M.step x aux state <;> simp
  | succ fuel ih =>
    intro state
    simp only [execSteps]
    cases M.step x aux state with
    | halt _ => simp
    | silent next => exact Nat.le_trans (ih next) (Nat.le_succ fuel)
    | query w sF sT =>
      by_cases hlen : w.length ≤ M.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte]
        exact Nat.le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (ih _))
      · simp [hlen]

/-- Structural query-count bound: `|queriedStrings| ≤ M.stepBound |x|`. -/
theorem card_queriedStrings_le (M : OracleMachine) (A : Oracle) (x aux : Word) :
    (queriedStrings M A x aux).card ≤ M.stepBound x.length :=
  card_execSteps_le M A x aux (M.stepBound x.length) M.initState

/-- Every word queried during `execSteps` has length at most `M.maxQueryLen |x|`. -/
theorem execSteps_len_le (M : OracleMachine) (A : Oracle) (x aux : Word) :
    ∀ fuel state w, w ∈ (execSteps M A x aux fuel state).2 →
      w.length ≤ M.maxQueryLen x.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro state w hw
    simp only [execSteps] at hw
    cases hst : M.step x aux state <;> rw [hst] at hw <;> simp at hw
  | succ fuel ih =>
    intro state w hw
    simp only [execSteps] at hw
    cases hst : M.step x aux state with
    | halt _ => rw [hst] at hw; simp at hw
    | silent next => rw [hst] at hw; exact ih next w hw
    | query q sF sT =>
      rw [hst] at hw
      by_cases hlen : q.length ≤ M.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte, Finset.mem_insert] at hw
        rcases hw with rfl | hmem
        · exact hlen
        · exact ih (if A q then sT else sF) w hmem
      · simp [hlen] at hw

/-- Structural query-length bound: every queried string has length `≤ M.maxQueryLen |x|`. -/
theorem queriedStrings_len_le (M : OracleMachine) (A : Oracle) (x aux : Word)
    {w : Word} (hw : w ∈ queriedStrings M A x aux) :
    w.length ≤ M.maxQueryLen x.length :=
  execSteps_len_le M A x aux (M.stepBound x.length) M.initState w hw

/-- **Core Oracle-Agreement Coupling Lemma:** If `A'` agrees with `A` on every word queried
during `execSteps`, then the execution result `(accepted, queriedStrings)` is identical. -/
theorem execSteps_eq_of_oracle_agree (M : OracleMachine) (A A' : Oracle) (x aux : Word) :
    ∀ fuel state,
      (∀ w ∈ (execSteps M A x aux fuel state).2, A' w = A w) →
      execSteps M A' x aux fuel state = execSteps M A x aux fuel state := by
  intro fuel
  induction fuel with
  | zero =>
    intro state _
    rfl
  | succ fuel ih =>
    intro state hAgree
    simp only [execSteps] at hAgree ⊢
    cases hst : M.step x aux state with
    | halt _ => rfl
    | silent next =>
      rw [hst] at hAgree
      exact ih next hAgree
    | query q sF sT =>
      rw [hst] at hAgree
      by_cases hlen : q.length ≤ M.maxQueryLen x.length
      · simp only [hlen, ↓reduceIte] at hAgree ⊢
        have hq : A' q = A q := hAgree q (Finset.mem_insert_self q _)
        have hSub : ∀ w ∈ (execSteps M A x aux fuel (if A q then sT else sF)).2, A' w = A w :=
          fun w hw => hAgree w (Finset.mem_insert_of_mem hw)
        rw [hq, ih (if A q then sT else sF) hSub]
      · simp [hlen]

/-- Machine-level oracle agreement on `queriedStrings`. -/
theorem runMachinePair_eq_of_oracle_agree_on_queried (M : OracleMachine) (A A' : Oracle)
    (x aux : Word) (hAgree : ∀ w ∈ queriedStrings M A x aux, A' w = A w) :
    runMachinePair M A' x aux = runMachinePair M A x aux :=
  execSteps_eq_of_oracle_agree M A A' x aux (M.stepBound x.length) M.initState hAgree

/-- Acceptance-bit consequence of `runMachinePair_eq_of_oracle_agree_on_queried`. -/
theorem runMachine_eq_of_oracle_agree_on_queried (M : OracleMachine) (A A' : Oracle)
    (x aux : Word) (hAgree : ∀ w ∈ queriedStrings M A x aux, A' w = A w) :
    runMachine M A' x aux = runMachine M A x aux :=
  congrArg Prod.fst (runMachinePair_eq_of_oracle_agree_on_queried M A A' x aux hAgree)

/-- Length-bounded oracle agreement: if `A'` agrees with `A` on all words of length
`≤ M.maxQueryLen |x|`, then `runMachinePair` is identical under `A'` and `A`. -/
theorem runMachinePair_eq_of_oracle_agree_le_len (M : OracleMachine) (A A' : Oracle)
    (x aux : Word) (hAgree : ∀ w : Word, w.length ≤ M.maxQueryLen x.length → A' w = A w) :
    runMachinePair M A' x aux = runMachinePair M A x aux :=
  runMachinePair_eq_of_oracle_agree_on_queried M A A' x aux
    (fun _ hw => hAgree _ (queriedStrings_len_le M A x aux hw))

/-- Canonical monotone polynomial bound `c * (n + 1) ^ d`. -/
def polyBound (c d n : ℕ) : ℕ := c * (n + 1) ^ d

/-- `polyBound c d` is monotone in `n`. -/
theorem polyBound_mono {c d n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    polyBound c d n₁ ≤ polyBound c d n₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ h) d)

/-- `polyBound c d` is primitive recursive in `n`. -/
theorem primrec_polyBound (c d : ℕ) : Primrec (polyBound c d) :=
  Primrec.nat_mul.comp (Primrec.const c)
    (primrec₂_pow.comp (Primrec.succ.comp Primrec.id) (Primrec.const d))

/-- Totalized evaluation of a `Nat.Partrec.Code`, returning `0` on non-halting inputs. -/
noncomputable def evalTotal (c : Nat.Partrec.Code) (n : ℕ) : ℕ :=
  letI := Classical.dec (c.eval n).Dom
  if h : (c.eval n).Dom then (c.eval n).get h else 0

/-- Predicate asserting that a `Nat.Partrec.Code` halts on every input `n : ℕ`. -/
def IsTotalCode (c : Nat.Partrec.Code) : Prop :=
  ∀ n : ℕ, (c.eval n).Dom

/-- If `c.eval n = Part.some v`, then `evalTotal c n = v`. -/
theorem evalTotal_of_eval_eq_some {c : Nat.Partrec.Code} {n v : ℕ}
    (h : c.eval n = Part.some v) : evalTotal c n = v := by
  classical
  unfold evalTotal
  have hdom : (c.eval n).Dom := by rw [h]; trivial
  simp only [hdom, ↓reduceDIte]
  exact (Part.get_eq_iff_eq_some).mpr h

/-- If `c` is total (`IsTotalCode c`), then `evalTotal c` is genuinely `Computable`. -/
theorem computable_evalTotal_of_isTotal {c : Nat.Partrec.Code} (ht : IsTotalCode c) :
    Computable (evalTotal c) := by
  have hpart : Nat.Partrec c.eval := Nat.Partrec.Code.exists_code.mpr ⟨c, rfl⟩
  have heq : c.eval = fun n => Part.some (evalTotal c n) := by
    funext n
    have hdom := ht n
    classical
    unfold evalTotal
    simp only [hdom, ↓reduceDIte]
    exact (Part.some_get hdom).symm
  rw [heq] at hpart
  exact Partrec.nat_iff.mpr hpart

/-- Every computable function `f : ℕ → ℕ` is realized by a total `Nat.Partrec.Code`. -/
theorem exists_total_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, IsTotalCode c ∧ ∀ n : ℕ, evalTotal c n = f n := by
  have hpart : Nat.Partrec (fun n => Part.some (f n)) := Partrec.nat_iff.mp hf.partrec
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  refine ⟨c, ?_, ?_⟩
  · intro n
    have hcn := congrFun hc n
    rw [hcn]
    trivial
  · intro n
    exact evalTotal_of_eval_eq_some (congrFun hc n)

/-- Decode a natural-number action code into a concrete `MAction`:
`0` = halt `false`, `1` = halt `true`, `2 + 2 * s` = silent transition to `s`,
`3 + 2 * m` = query `decodeWord m.unpair.1` and branch to `m.unpair.2.unpair`. -/
def decodeMAction (code : ℕ) : MAction :=
  match code with
  | 0 => .halt false
  | 1 => .halt true
  | k + 2 =>
    let m := k / 2
    if k % 2 = 0 then
      .silent m
    else
      .query (decodeWord m.unpair.1) m.unpair.2.unpair.1 m.unpair.2.unpair.2

/-- Encode `.halt b` into `0` or `1`. -/
def encodeHaltAction (b : Bool) : ℕ := if b then 1 else 0

/-- Encode `.silent s` into `2 + 2 * s`. -/
def encodeSilentAction (s : ℕ) : ℕ := 2 * s + 2

/-- Encode `.query w sF sT` into `3 + 2 * pair (encodeWord w) (pair sF sT)`. -/
def encodeQueryAction (w : Word) (sF sT : ℕ) : ℕ :=
  2 * Nat.pair (encodeWord w) (Nat.pair sF sT) + 3

/-- Decoding `encodeHaltAction b` recovers `.halt b`. -/
@[simp] theorem decodeMAction_encodeHaltAction (b : Bool) :
    decodeMAction (encodeHaltAction b) = .halt b := by
  cases b <;> rfl

/-- Decoding `encodeSilentAction s` recovers `.silent s`. -/
@[simp] theorem decodeMAction_encodeSilentAction (s : ℕ) :
    decodeMAction (encodeSilentAction s) = .silent s := by
  unfold decodeMAction encodeSilentAction
  simp

/-- Decoding `encodeQueryAction w sF sT` recovers `.query w sF sT`. -/
@[simp] theorem decodeMAction_encodeQueryAction (w : Word) (sF sT : ℕ) :
    decodeMAction (encodeQueryAction w sF sT) = .query w sF sT := by
  unfold decodeMAction encodeQueryAction
  have hmod : (2 * Nat.pair (encodeWord w) (Nat.pair sF sT) + 1) % 2 = 1 := by omega
  have hdiv : (2 * Nat.pair (encodeWord w) (Nat.pair sF sT) + 1) / 2 =
      Nat.pair (encodeWord w) (Nat.pair sF sT) := by omega
  simp [hmod, hdiv]

/-- Countable `Nat.Partrec.Code`-backed uniform oracle program. -/
structure OracleProgram where
  -- Coefficient in step/query bound (or exponent for exponential machines).
  stepCoeff : ℕ
  -- Degree in step/query bound (or exponent for exponential machines).
  stepDeg : ℕ
  -- Coefficient in query-length bound (or exponent for exponential machines).
  lenCoeff : ℕ
  -- Degree in query-length bound (or exponent for exponential machines).
  lenDeg : ℕ
  -- Initial control state.
  initState : ℕ
  -- Transition program mapping `Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) state`
  -- to an encoded `MAction`.
  actionCode : Nat.Partrec.Code

/-- An `OracleProgram` is total iff its transition `actionCode` halts on every input. -/
def OracleProgram.IsTotal (P : OracleProgram) : Prop :=
  IsTotalCode P.actionCode

/-- Polynomial step/query clock of `P`: `P.stepCoeff * (n + 1) ^ P.stepDeg`. -/
def OracleProgram.polyStepBound (P : OracleProgram) (n : ℕ) : ℕ :=
  polyBound P.stepCoeff P.stepDeg n

/-- Polynomial query-length bound of `P`: `P.lenCoeff * (n + 1) ^ P.lenDeg`. -/
def OracleProgram.polyMaxQueryLen (P : OracleProgram) (n : ℕ) : ℕ :=
  polyBound P.lenCoeff P.lenDeg n

/-- Compile `P` into a concrete polynomial-clocked `OracleMachine`. -/
noncomputable def OracleProgram.toPolyMachine (P : OracleProgram) : OracleMachine where
  stepBound := P.polyStepBound
  maxQueryLen := P.polyMaxQueryLen
  initState := P.initState
  step x aux st :=
    decodeMAction (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st))

/-- Compile `P` into a concrete exponential-clocked `OracleMachine` (`2 ^ poly(n)` steps and
`2 ^ poly(n)` maximum query length). -/
noncomputable def OracleProgram.toExpMachine (P : OracleProgram) : OracleMachine where
  stepBound n := 2 ^ P.polyStepBound n
  maxQueryLen n := 2 ^ P.polyMaxQueryLen n
  initState := P.initState
  step x aux st :=
    decodeMAction (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st))

/-- Injective encoding of an `OracleProgram` into `ℕ`. -/
def encodeProgram (P : OracleProgram) : ℕ :=
  Nat.pair P.stepCoeff <| Nat.pair P.stepDeg <| Nat.pair P.lenCoeff <| Nat.pair P.lenDeg <|
    Nat.pair P.initState (Nat.Partrec.Code.encodeCode P.actionCode)

/-- Effective surjective enumeration `ℕ → OracleProgram`. -/
def enumProgram (e : ℕ) : OracleProgram :=
  let (sc, r1) := e.unpair
  let (sd, r2) := r1.unpair
  let (lc, r3) := r2.unpair
  let (ld, r4) := r3.unpair
  let (st, ac) := r4.unpair
  { stepCoeff := sc
    stepDeg := sd
    lenCoeff := lc
    lenDeg := ld
    initState := st
    actionCode := Nat.Partrec.Code.ofNatCode ac }

/-- Left-inverse property: `enumProgram (encodeProgram P) = P`. -/
theorem enumProgram_encodeProgram (P : OracleProgram) :
    enumProgram (encodeProgram P) = P := by
  cases P
  simp only [enumProgram, encodeProgram, Nat.unpair_pair]
  have h1 : ∀ c : Nat.Partrec.Code,
      Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode c) = c :=
    fun c => Denumerable.ofNat_encode c
  simp [h1]

/-- `enumProgram : ℕ → OracleProgram` is literally surjective. -/
theorem enumProgram_surjective : Function.Surjective enumProgram :=
  fun P => ⟨encodeProgram P, enumProgram_encodeProgram P⟩

/-! ## Section 3: Exact Rational Acceptance Probabilities & Nine Relativized Classes -/

/-- Exact integer count of accepting coin outcomes `c : Fin (2 ^ m)` for machine `M` on `x`. -/
def acceptCount (M : OracleMachine) (A : Oracle) (x : Word) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin (2 ^ m) => runMachine M A x (wordOfFin m c) = true)).card

/-- Exact rational acceptance probability of `M` over `Fin (2 ^ m)` on input `x`. -/
def acceptProb (M : OracleMachine) (A : Oracle) (x : Word) (m : ℕ) : ℚ :=
  (acceptCount M A x m : ℚ) / (2 ^ m : ℚ)

/-- `acceptCount` equals the cardinality of accepting words in `allWordsOfLen m`. -/
theorem acceptCount_eq_card_allWordsOfLen (M : OracleMachine) (A : Oracle) (x : Word) (m : ℕ) :
    acceptCount M A x m =
      ((allWordsOfLen m).filter (fun w => runMachine M A x w = true)).card := by
  unfold acceptCount
  refine Finset.card_bij (fun c _ => wordOfFin m c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [mem_allWordsOfLen, hc]
  · intro c₁ _ c₂ _ h
    exact wordOfFin_injective m h
  · intro w hw
    simp only [Finset.mem_filter, mem_allWordsOfLen] at hw
    refine ⟨⟨natOfWord w, hw.1 ▸ natOfWord_lt w⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change runMachine M A x (wordOfNat m (natOfWord w)) = true
      have hwn : wordOfNat m (natOfWord w) = w := by
        rw [← hw.1]
        exact wordOfNat_natOfWord w
      rw [hwn]
      exact hw.2
    · change wordOfNat m (natOfWord w) = w
      rw [← hw.1]
      exact wordOfNat_natOfWord w

/-- Exact rational probability equivalence: `acceptProb ≥ 2/3` iff `2 * 2^m ≤ 3 * acceptCount`. -/
theorem two_thirds_le_acceptProb_iff (M : OracleMachine) (A : Oracle) (x : Word) (m : ℕ) :
    (2 : ℚ) / 3 ≤ acceptProb M A x m ↔ 2 * 2 ^ m ≤ 3 * acceptCount M A x m := by
  unfold acceptProb
  have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) hpos]
  have hcast : (2 : ℚ) * (2 ^ m : ℚ) ≤ (acceptCount M A x m : ℚ) * 3 ↔
      2 * 2 ^ m ≤ 3 * acceptCount M A x m := by
    norm_cast
    omega
  exact hcast

/-- Exact rational probability equivalence: `acceptProb ≤ 1/3` iff `3 * acceptCount ≤ 2^m`. -/
theorem acceptProb_le_one_third_iff (M : OracleMachine) (A : Oracle) (x : Word) (m : ℕ) :
    acceptProb M A x m ≤ (1 : ℚ) / 3 ↔ 3 * acceptCount M A x m ≤ 2 ^ m := by
  unfold acceptProb
  have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 3)]
  have hcast : (acceptCount M A x m : ℚ) * 3 ≤ 1 * (2 ^ m : ℚ) ↔
      3 * acceptCount M A x m ≤ 2 ^ m := by
    norm_cast
    omega
  exact hcast

/-- Padding unused coin bits (`m` to `m + d` when `M` only reads the first `m` bits of `aux`)
preserves exact rational acceptance probability verbatim. -/
theorem acceptProb_pad_coins (M M' : OracleMachine) (A : Oracle) (x : Word) (m d : ℕ)
    (hagree : ∀ w : Word, w.length = m + d →
      runMachine M' A x w = runMachine M A x (w.take m)) :
    acceptProb M' A x (m + d) = acceptProb M A x m := by
  unfold acceptProb
  have hcard : acceptCount M' A x (m + d) = 2 ^ d * acceptCount M A x m := by
    rw [acceptCount_eq_card_allWordsOfLen, acceptCount_eq_card_allWordsOfLen]
    let S₁ := (allWordsOfLen m).filter (fun u => runMachine M A x u = true)
    let S₂ := allWordsOfLen d
    have hbij : ((allWordsOfLen (m + d)).filter (fun w => runMachine M' A x w = true)).card =
        (S₁ ×ˢ S₂).card := by
      refine Finset.card_bij (fun w _ => (w.take m, w.drop m)) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, mem_allWordsOfLen] at hw
        simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, mem_allWordsOfLen]
        refine ⟨⟨by simp [hw.1], ?_⟩, by simp [hw.1]⟩
        rw [← hagree w hw.1]
        exact hw.2
      · intro w₁ _ w₂ _ h
        have h1 : w₁.take m = w₂.take m := congrArg Prod.fst h
        have h2 : w₁.drop m = w₂.drop m := congrArg Prod.snd h
        rw [← List.take_append_drop m w₁, ← List.take_append_drop m w₂, h1, h2]
      · intro uv huv
        simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, mem_allWordsOfLen] at huv
        refine ⟨uv.1 ++ uv.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_allWordsOfLen]
          have hlen : (uv.1 ++ uv.2).length = m + d := by simp [huv.1.1, huv.2]
          refine ⟨hlen, ?_⟩
          rw [hagree _ hlen]
          have htake : (uv.1 ++ uv.2).take m = uv.1 := by
            rw [List.take_append_of_le_length (by omega), huv.1.1.symm, List.take_length]
          rw [htake]
          exact huv.1.2
        · ext1
          · simp [List.take_append_of_le_length (le_of_eq huv.1.1.symm), huv.1.1]
          · simp [List.drop_append_of_le_length (le_of_eq huv.1.1.symm), huv.1.1]
    rw [hbij, Finset.card_product, card_allWordsOfLen, Nat.mul_comm]
  rw [hcard]
  have h2d : (2 ^ d : ℚ) ≠ 0 := by positivity
  have h2m : (2 ^ m : ℚ) ≠ 0 := by positivity
  push_cast
  rw [pow_add, mul_comm ((2 : ℚ) ^ m) ((2 : ℚ) ^ d)]
  exact mul_div_mul_left _ _ h2d

/-- Concrete relativized class `P^A`: languages decided by a total polynomial-clocked
`OracleProgram` with empty auxiliary tape. -/
def InPA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ P : OracleProgram, P.IsTotal ∧
    ∀ x : Word, L x ↔ runMachine P.toPolyMachine A x [] = true

/-- Concrete relativized class `NP^A`: existential quantification over exact polynomial-length
witnesses checked by a total polynomial-clocked `OracleProgram`. -/
def InNPA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (P : OracleProgram) (wc wd : ℕ), P.IsTotal ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length = polyBound wc wd x.length ∧
      runMachine P.toPolyMachine A x w = true

/-- Concrete relativized class `co-NP^A`: universal quantification over exact polynomial-length
witnesses checked by a total polynomial-clocked `OracleProgram`. -/
def InCoNPA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (P : OracleProgram) (wc wd : ℕ), P.IsTotal ∧
    ∀ x : Word, L x ↔ ∀ w : Word, w.length = polyBound wc wd x.length →
      runMachine P.toPolyMachine A x w = true

/-- Concrete relativized class `Δ_2^{P,A} = P^{NP^A}`: languages decided in `P^B` for some
oracle `B` belonging to `NP^A`. -/
def InDelta2PA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ B : Oracle, InNPA A (fun w => B w = true) ∧ InPA B L

/-- Concrete relativized class `Σ_2^{P,A}`: `∃ y ∀ z` alternation over exact polynomial-length
witnesses checked by a total polynomial-clocked `OracleProgram` on `y ++ z`. -/
def InSigma2PA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (P : OracleProgram) (yc yd zc zd : ℕ), P.IsTotal ∧
    ∀ x : Word, L x ↔
      ∃ y : Word, y.length = polyBound yc yd x.length ∧
        ∀ z : Word, z.length = polyBound zc zd x.length →
          runMachine P.toPolyMachine A x (y ++ z) = true

/-- Concrete relativized class `Π_2^{P,A}`: `∀ y ∃ z` alternation over exact polynomial-length
witnesses checked by a total polynomial-clocked `OracleProgram` on `y ++ z`. -/
def InPi2PA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (P : OracleProgram) (yc yd zc zd : ℕ), P.IsTotal ∧
    ∀ x : Word, L x ↔
      ∀ y : Word, y.length = polyBound yc yd x.length →
        ∃ z : Word, z.length = polyBound zc zd x.length ∧
          runMachine P.toPolyMachine A x (y ++ z) = true

/-- Concrete relativized class `BPP^A`: languages decided with exact rational acceptance
probability `≥ 2/3` on YES inputs and `≤ 1/3` on NO inputs over `Fin (2 ^ polyBound rc rd |x|)`. -/
def InBPPA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (P : OracleProgram) (rc rd : ℕ), P.IsTotal ∧
    (∀ x : Word, L x → (2 : ℚ) / 3 ≤ acceptProb P.toPolyMachine A x (polyBound rc rd x.length)) ∧
    (∀ x : Word, ¬ L x → acceptProb P.toPolyMachine A x (polyBound rc rd x.length) ≤ (1 : ℚ) / 3)

/-- Concrete relativized class `EXP^A`: languages decided by a total exponential-clocked
`OracleProgram` (`2 ^ poly(|x|)` steps and query length) with empty auxiliary tape. -/
def InEXPA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ P : OracleProgram, P.IsTotal ∧
    ∀ x : Word, L x ↔ runMachine P.toExpMachine A x [] = true

/-- Concrete relativized class `NEXP^A`: existential quantification over exact exponential-length
witnesses `2 ^ poly(|x|)` checked by a total exponential-clocked `OracleProgram`. -/
def InNEXPA (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ (P : OracleProgram) (wc wd : ℕ), P.IsTotal ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length = 2 ^ polyBound wc wd x.length ∧
      runMachine P.toExpMachine A x w = true

/-! ## Section 4: Computable Subroutine Combinator & Relativizing Inclusions -/

/-- Sum of two polynomial bounds is dominated by a single `polyBound`. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ n + polyBound c₂ d₂ n ≤ polyBound (c₁ + c₂) (max d₁ d₂) n := by
  unfold polyBound
  have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d₂)
  have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d₂)
  calc
    c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂
        ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
      Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm

/-- Product of two polynomial bounds equals a single `polyBound`. -/
theorem polyBound_mul_eq (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ n * polyBound c₂ d₂ n = polyBound (c₁ * c₂) (d₁ + d₂) n := by
  unfold polyBound
  rw [pow_add]
  ring

/-- Adding a constant `k` to a polynomial bound is dominated by `polyBound (c + k) d n`. -/
theorem polyBound_add_const_le (c d k n : ℕ) :
    polyBound c d n + k ≤ polyBound (c + k) d n := by
  unfold polyBound
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hk : k ≤ k * (n + 1) ^ d := by simpa using Nat.mul_le_mul_left k h1
  calc
    c * (n + 1) ^ d + k ≤ c * (n + 1) ^ d + k * (n + 1) ^ d := Nat.add_le_add_left hk _
    _ = (c + k) * (n + 1) ^ d := (Nat.add_mul c k _).symm

/-- Composition of two polynomial bounds is dominated by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : ℕ) :
    polyBound c₁ d₁ (polyBound c₂ d₂ n) ≤ polyBound (c₁ * (c₂ + 1) ^ d₁) (d₁ * d₂) n := by
  unfold polyBound
  have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hbase : c₂ * (n + 1) ^ d₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left h1 _
  have hpow : (c₂ * (n + 1) ^ d₂ + 1) ^ d₁ ≤ ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ :=
    Nat.pow_le_pow_left hbase d₁
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d₂ d₁] at hpow
  calc
    c₁ * (c₂ * (n + 1) ^ d₂ + 1) ^ d₁
        ≤ c₁ * ((c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂)) := Nat.mul_le_mul_left c₁ hpow
    _ = c₁ * (c₂ + 1) ^ d₁ * (n + 1) ^ (d₁ * d₂) := by ring

/-- Every natural number satisfies `k ≤ 2 ^ k`. -/
theorem nat_le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- `encodeSilentAction` is primitive recursive. -/
theorem primrec_encodeSilentAction : Primrec encodeSilentAction :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2))

/-- `encodeQueryAction` is primitive recursive in `(w, sF, sT)`. -/
theorem primrec_encodeQueryAction :
    Primrec (fun t : Word × ℕ × ℕ => encodeQueryAction t.1 t.2.1 t.2.2) := by
  unfold encodeQueryAction
  have hw : Primrec (fun t : Word × ℕ × ℕ => encodeWord t.1) :=
    primrec_encodeWord.comp Primrec.fst
  have hst : Primrec (fun t : Word × ℕ × ℕ => Nat.pair t.2.1 t.2.2) :=
    primrec₂_natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun t : Word × ℕ × ℕ => Nat.pair (encodeWord t.1) (Nat.pair t.2.1 t.2.2)) :=
    primrec₂_natPair.comp hw hst
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hp) (Primrec.const 3)

/-- Single-step subroutine simulator translating one raw action code of an inner program
(with remaining budget `pRem`, max query length `maxLen`, next-state encoder `encNext`,
and result continuation states `onFalse`/`onTrue`) into an outer encoded `MAction`. -/
def simInnerAction (rawCode maxLen pRem : ℕ) (encNext : ℕ → ℕ → ℕ)
    (onFalse onTrue : ℕ) : ℕ :=
  match pRem with
  | 0 =>
    match rawCode with
    | 1 => encodeSilentAction onTrue
    | _ => encodeSilentAction onFalse
  | pRem' + 1 =>
    match rawCode with
    | 0 => encodeSilentAction onFalse
    | 1 => encodeSilentAction onTrue
    | k + 2 =>
      let m := k / 2
      if k % 2 = 0 then
        encodeSilentAction (encNext pRem' m)
      else
        let qWord := decodeWord m.unpair.1
        if qWord.length ≤ maxLen then
          encodeQueryAction qWord (encNext pRem' m.unpair.2.unpair.1)
            (encNext pRem' m.unpair.2.unpair.2)
        else
          encodeSilentAction onFalse

/-- `simInnerAction` is computable whenever all its arguments and `encNext` are computable. -/
theorem computable_simInnerAction {α : Type*} [Primcodable α]
    {fRaw fMax fRem fOnF fOnT : α → ℕ} {fEnc : α → ℕ → ℕ → ℕ}
    (hRaw : Computable fRaw) (hMax : Computable fMax) (hRem : Computable fRem)
    (hOnF : Computable fOnF) (hOnT : Computable fOnT)
    (hEnc : Computable (fun q : α × ℕ × ℕ => fEnc q.1 q.2.1 q.2.2)) :
    Computable (fun a => simInnerAction (fRaw a) (fMax a) (fRem a) (fEnc a) (fOnF a) (fOnT a)) := by
  have hSil : Computable encodeSilentAction := primrec_encodeSilentAction.to_comp
  have hQry : Computable (fun t : Word × ℕ × ℕ => encodeQueryAction t.1 t.2.1 t.2.2) :=
    primrec_encodeQueryAction.to_comp
  have hSub2 : Computable (fun a => fRaw a - 2) :=
    Primrec.nat_sub.to_comp.comp hRaw (Computable.const 2)
  have hPredRem : Computable (fun a => fRem a - 1) :=
    Primrec.nat_sub.to_comp.comp hRem (Computable.const 1)
  have hM : Computable (fun a => (fRaw a - 2) / 2) :=
    Primrec.nat_div.to_comp.comp hSub2 (Computable.const 2)
  have hMod : Computable (fun a => (fRaw a - 2) % 2) :=
    Primrec.nat_mod.to_comp.comp hSub2 (Computable.const 2)
  have hUnp : Computable (fun a => ((fRaw a - 2) / 2).unpair) :=
    Primrec.unpair.to_comp.comp hM
  have hUnp2 : Computable (fun a => ((fRaw a - 2) / 2).unpair.2.unpair) :=
    Primrec.unpair.to_comp.comp (Computable.snd.comp hUnp)
  have hWord : Computable (fun a => decodeWord ((fRaw a - 2) / 2).unpair.1) :=
    primrec_decodeWord.to_comp.comp (Computable.fst.comp hUnp)
  have hWLen : Computable (fun a => (decodeWord ((fRaw a - 2) / 2).unpair.1).length) :=
    Primrec.list_length.to_comp.comp hWord
  have hEncSil : Computable (fun a => encodeSilentAction (fEnc a (fRem a - 1) ((fRaw a - 2) / 2))) :=
    hSil.comp (hEnc.comp (Computable.id.pair (hPredRem.pair hM)))
  have hEncF : Computable (fun a => fEnc a (fRem a - 1) ((fRaw a - 2) / 2).unpair.2.unpair.1) :=
    hEnc.comp (Computable.id.pair (hPredRem.pair (Computable.fst.comp hUnp2)))
  have hEncT : Computable (fun a => fEnc a (fRem a - 1) ((fRaw a - 2) / 2).unpair.2.unpair.2) :=
    hEnc.comp (Computable.id.pair (hPredRem.pair (Computable.snd.comp hUnp2)))
  have hQryAct : Computable (fun a =>
      encodeQueryAction (decodeWord ((fRaw a - 2) / 2).unpair.1)
        (fEnc a (fRem a - 1) ((fRaw a - 2) / 2).unpair.2.unpair.1)
        (fEnc a (fRem a - 1) ((fRaw a - 2) / 2).unpair.2.unpair.2)) :=
    hQry.comp (hWord.pair (hEncF.pair hEncT))
  have hSilF : Computable (fun a => encodeSilentAction (fOnF a)) := hSil.comp hOnF
  have hSilT : Computable (fun a => encodeSilentAction (fOnT a)) := hSil.comp hOnT
  have hBranchLen := computable_ite_le hWLen hMax hQryAct hSilF
  have hBranchMod := computable_ite_eq hMod (Computable.const 0) hEncSil hBranchLen
  have hBranch1 := computable_ite_eq hRaw (Computable.const 1) hSilT hBranchMod
  have hBranchPos := computable_ite_eq hRaw (Computable.const 0) hSilF hBranch1
  have hBranchZero := computable_ite_eq hRaw (Computable.const 1) hSilT hSilF
  have hAll := computable_ite_eq hRem (Computable.const 0) hBranchZero hBranchPos
  refine hAll.of_eq fun a => ?_
  cases hrem : fRem a with
  | zero =>
    cases hraw : fRaw a with
    | zero => simp [simInnerAction]
    | succ r =>
      cases r with
      | zero => simp [simInnerAction]
      | succ r' => simp [simInnerAction]
  | succ pRem' =>
    cases hraw : fRaw a with
    | zero => simp [simInnerAction]
    | succ r =>
      cases r with
      | zero => simp [simInnerAction]
      | succ k =>
        have hksub : k + 2 - 2 = k := by omega
        have hpsub : pRem' + 1 - 1 = pRem' := by omega
        simp [simInnerAction, hksub, hpsub]

/-- **Generic Subroutine Simulation Lemma (Arbitrary Inner Clock):** If an outer machine `M`
implements `simInnerAction` for an inner machine `M_in` backed by `P.actionCode` on
`(subX, subAux)` over states `encNext pRem pState`, then any continuation halting in `rest`
steps yields a full outer run halting in `pRem + 1 + rest` steps. -/
theorem haltsWith_simInnerAction_gen
    (M M_in : OracleMachine) (P : OracleProgram) (A : Oracle) (x aux subX subAux : Word)
    (encNext : ℕ → ℕ → ℕ) (onFalse onTrue : ℕ)
    (hInStep : ∀ st, M_in.step subX subAux st =
      decodeMAction (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) st)))
    (hLen : M_in.maxQueryLen subX.length ≤ M.maxQueryLen x.length)
    (hStep : ∀ pRem pState,
      M.step x aux (encNext pRem pState) =
        decodeMAction (simInnerAction
          (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState))
          (M_in.maxQueryLen subX.length) pRem encNext onFalse onTrue)) :
    ∀ pRem pState rest b,
      HaltsWith M A x aux rest
        (if (execSteps M_in A subX subAux pRem pState).1 then onTrue else onFalse) b →
      HaltsWith M A x aux (pRem + 1 + rest) (encNext pRem pState) b := by
  intro pRem
  induction pRem with
  | zero =>
    intro pState rest b hcont
    rw [Nat.zero_add, Nat.add_comm]
    simp only [HaltsWith, hStep 0 pState]
    set raw := evalTotal P.actionCode
      (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState)
    cases hraw : raw with
    | zero =>
      simp only [simInnerAction, decodeMAction_encodeSilentAction]
      have hres : (execSteps M_in A subX subAux 0 pState).1 = false := by
        simp [execSteps, hInStep, raw, hraw, decodeMAction]
      rw [hres] at hcont; exact hcont
    | succ r =>
      cases r with
      | zero =>
        simp only [simInnerAction, decodeMAction_encodeSilentAction]
        have hres : (execSteps M_in A subX subAux 0 pState).1 = true := by
          simp [execSteps, hInStep, raw, hraw, decodeMAction]
        rw [hres] at hcont; exact hcont
      | succ k =>
        simp only [simInnerAction, decodeMAction_encodeSilentAction]
        have hres : (execSteps M_in A subX subAux 0 pState).1 = false := by
          simp only [execSteps, hInStep]
          change (match decodeMAction raw with
            | .halt b => (b, ∅) | .silent _ => (false, ∅) | .query _ _ _ => (false, ∅)).1 = false
          rw [hraw]; unfold decodeMAction; by_cases hm : k % 2 = 0 <;> simp [hm]
        rw [hres] at hcont; exact hcont
  | succ pRem' ih =>
    intro pState rest b hcont
    have hfuel : pRem' + 1 + 1 + rest = (pRem' + 1 + rest) + 1 := by omega
    rw [hfuel]
    simp only [HaltsWith, hStep (pRem' + 1) pState]
    set raw := evalTotal P.actionCode
      (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState)
    cases hraw : raw with
    | zero =>
      simp only [simInnerAction, decodeMAction_encodeSilentAction]
      have hres : (execSteps M_in A subX subAux (pRem' + 1) pState).1 = false := by
        simp [execSteps, hInStep, raw, hraw, decodeMAction]
      rw [hres] at hcont; exact haltsWith_mono M A x aux hcont (by omega)
    | succ r =>
      cases r with
      | zero =>
        simp only [simInnerAction, decodeMAction_encodeSilentAction]
        have hres : (execSteps M_in A subX subAux (pRem' + 1) pState).1 = true := by
          simp [execSteps, hInStep, raw, hraw, decodeMAction]
        rw [hres] at hcont; exact haltsWith_mono M A x aux hcont (by omega)
      | succ k =>
        simp only [simInnerAction]
        by_cases hmod : k % 2 = 0
        · simp only [hmod, ↓reduceIte, decodeMAction_encodeSilentAction]
          have hres : (execSteps M_in A subX subAux (pRem' + 1) pState).1 =
              (execSteps M_in A subX subAux pRem' (k / 2)).1 := by
            simp only [execSteps, hInStep]
            change (match decodeMAction raw with | .halt b => (b, ∅) | .silent nxt => _ | .query _ _ _ => _).1 = _
            rw [hraw]; simp [decodeMAction, hmod]
          rw [hres] at hcont; exact ih (k / 2) rest b hcont
        · simp only [hmod, ↓reduceIte]
          set qWord := decodeWord (k / 2).unpair.1
          set sF := (k / 2).unpair.2.unpair.1
          set sT := (k / 2).unpair.2.unpair.2
          by_cases hqlen : qWord.length ≤ M_in.maxQueryLen subX.length
          · simp only [hqlen, ↓reduceIte, decodeMAction_encodeQueryAction]
            refine ⟨Nat.le_trans hqlen hLen, ?_⟩
            have hres : (execSteps M_in A subX subAux (pRem' + 1) pState).1 =
                (execSteps M_in A subX subAux pRem' (if A qWord then sT else sF)).1 := by
              simp only [execSteps, hInStep]
              change (match decodeMAction raw with | .halt b => (b, ∅) | .silent _ => _ | .query _ _ _ => _).1 = _
              rw [hraw]; simp [decodeMAction, hmod, qWord, sF, sT, hqlen]
            rw [hres] at hcont
            cases hAq : A qWord
            · simp only [hAq, Bool.false_eq_true, ↓reduceIte] at hcont ⊢; exact ih sF rest b hcont
            · simp only [hAq, ↓reduceIte] at hcont ⊢; exact ih sT rest b hcont
          · simp only [hqlen, ↓reduceIte, decodeMAction_encodeSilentAction]
            have hres : (execSteps M_in A subX subAux (pRem' + 1) pState).1 = false := by
              simp only [execSteps, hInStep]
              change (match decodeMAction raw with | .halt b => (b, ∅) | .silent _ => _ | .query _ _ _ => _).1 = _
              rw [hraw]; simp [decodeMAction, hmod, qWord, hqlen]
            rw [hres] at hcont; exact haltsWith_mono M A x aux hcont (by omega)

/-- **Generic Subroutine Simulation Lemma (Polynomial Inner Clock):** Specialization of
`haltsWith_simInnerAction_gen` to `P.toPolyMachine`. -/
theorem haltsWith_simInnerAction
    (M : OracleMachine) (P : OracleProgram) (A : Oracle) (x aux subX subAux : Word)
    (encNext : ℕ → ℕ → ℕ) (onFalse onTrue : ℕ)
    (hLen : P.polyMaxQueryLen subX.length ≤ M.maxQueryLen x.length)
    (hStep : ∀ pRem pState,
      M.step x aux (encNext pRem pState) =
        decodeMAction (simInnerAction
          (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState))
          (P.polyMaxQueryLen subX.length) pRem encNext onFalse onTrue)) :
    ∀ pRem pState rest b,
      HaltsWith M A x aux rest
        (if (execSteps P.toPolyMachine A subX subAux pRem pState).1 then onTrue else onFalse) b →
      HaltsWith M A x aux (pRem + 1 + rest) (encNext pRem pState) b :=
  haltsWith_simInnerAction_gen M P.toPolyMachine P A x aux subX subAux encNext onFalse onTrue
    (fun _ => rfl) hLen hStep

/-- Converse of `haltsWith_simInnerAction`: if an outer machine implementing `simInnerAction`
halts with `b` from `encNext pRem pState`, then it also halts with `b` from `onTrue`/`onFalse`. -/
theorem haltsWith_simInnerAction_inv
    (M : OracleMachine) (P : OracleProgram) (A : Oracle) (x aux subX subAux : Word)
    (encNext : ℕ → ℕ → ℕ) (onFalse onTrue : ℕ)
    (hStep : ∀ pRem pState,
      M.step x aux (encNext pRem pState) =
        decodeMAction (simInnerAction
          (evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState))
          (P.polyMaxQueryLen subX.length) pRem encNext onFalse onTrue)) :
    ∀ pRem pState f b,
      HaltsWith M A x aux f (encNext pRem pState) b →
      ∃ f', HaltsWith M A x aux f'
        (if (execSteps P.toPolyMachine A subX subAux pRem pState).1 then onTrue else onFalse) b := by
  intro pRem
  induction pRem with
  | zero =>
    intro pState f b hf
    cases f with
    | zero =>
      simp only [HaltsWith, hStep 0 pState] at hf
      set raw := evalTotal P.actionCode
        (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState)
      cases hraw : raw with
      | zero => rw [hraw] at hf; simp [simInnerAction] at hf
      | succ r => cases r <;> (rw [hraw] at hf; simp [simInnerAction] at hf)
    | succ f' =>
      simp only [HaltsWith, hStep 0 pState] at hf
      set raw := evalTotal P.actionCode
        (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState)
      cases hraw : raw with
      | zero =>
        rw [hraw] at hf; simp only [simInnerAction, decodeMAction_encodeSilentAction] at hf
        have hres : (execSteps P.toPolyMachine A subX subAux 0 pState).1 = false := by
          simp [execSteps, OracleProgram.toPolyMachine, raw, hraw, decodeMAction]
        rw [hres]; exact ⟨f', hf⟩
      | succ r =>
        cases r with
        | zero =>
          rw [hraw] at hf; simp only [simInnerAction, decodeMAction_encodeSilentAction] at hf
          have hres : (execSteps P.toPolyMachine A subX subAux 0 pState).1 = true := by
            simp [execSteps, OracleProgram.toPolyMachine, raw, hraw, decodeMAction]
          rw [hres]; exact ⟨f', hf⟩
        | succ k =>
          rw [hraw] at hf; simp only [simInnerAction, decodeMAction_encodeSilentAction] at hf
          have hres : (execSteps P.toPolyMachine A subX subAux 0 pState).1 = false := by
            simp only [execSteps, OracleProgram.toPolyMachine]
            change (match decodeMAction raw with
              | .halt b => (b, ∅) | .silent _ => (false, ∅) | .query _ _ _ => (false, ∅)).1 = false
            rw [hraw]; unfold decodeMAction; by_cases hm : k % 2 = 0 <;> simp [hm]
          rw [hres]; exact ⟨f', hf⟩
  | succ pRem' ih =>
    intro pState f b hf
    cases f with
    | zero =>
      simp only [HaltsWith, hStep (pRem' + 1) pState] at hf
      set raw := evalTotal P.actionCode
        (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState)
      cases hraw : raw with
      | zero => rw [hraw] at hf; simp [simInnerAction] at hf
      | succ r =>
        cases r with
        | zero => rw [hraw] at hf; simp [simInnerAction] at hf
        | succ k =>
          rw [hraw] at hf; simp only [simInnerAction] at hf
          by_cases hm : k % 2 = 0
          · simp [hm] at hf
          · simp only [hm, ↓reduceIte] at hf
            by_cases hl : (decodeWord (k / 2).unpair.1).length ≤ P.polyMaxQueryLen subX.length <;>
              simp [hl] at hf
    | succ f' =>
      simp only [HaltsWith, hStep (pRem' + 1) pState] at hf
      set raw := evalTotal P.actionCode
        (Nat.pair (Nat.pair (encodeWord subX) (encodeWord subAux)) pState)
      cases hraw : raw with
      | zero =>
        rw [hraw] at hf; simp only [simInnerAction, decodeMAction_encodeSilentAction] at hf
        have hres : (execSteps P.toPolyMachine A subX subAux (pRem' + 1) pState).1 = false := by
          simp [execSteps, OracleProgram.toPolyMachine, raw, hraw, decodeMAction]
        rw [hres]; exact ⟨f', hf⟩
      | succ r =>
        cases r with
        | zero =>
          rw [hraw] at hf; simp only [simInnerAction, decodeMAction_encodeSilentAction] at hf
          have hres : (execSteps P.toPolyMachine A subX subAux (pRem' + 1) pState).1 = true := by
            simp [execSteps, OracleProgram.toPolyMachine, raw, hraw, decodeMAction]
          rw [hres]; exact ⟨f', hf⟩
        | succ k =>
          rw [hraw] at hf; simp only [simInnerAction] at hf
          by_cases hm : k % 2 = 0
          · simp only [hm, ↓reduceIte, decodeMAction_encodeSilentAction] at hf
            have hres : (execSteps P.toPolyMachine A subX subAux (pRem' + 1) pState).1 =
                (execSteps P.toPolyMachine A subX subAux pRem' (k / 2)).1 := by
              simp only [execSteps, OracleProgram.toPolyMachine]
              change (match decodeMAction raw with | .halt b => (b, ∅) | .silent _ => _ | .query _ _ _ => _).1 = _
              rw [hraw]; simp [decodeMAction, hm]
            rw [hres]; exact ih (k / 2) f' b hf
          · simp only [hm, ↓reduceIte] at hf
            set qWord := decodeWord (k / 2).unpair.1
            set sF := (k / 2).unpair.2.unpair.1
            set sT := (k / 2).unpair.2.unpair.2
            by_cases hl : qWord.length ≤ P.polyMaxQueryLen subX.length
            · simp only [hl, ↓reduceIte, decodeMAction_encodeQueryAction] at hf
              have hres : (execSteps P.toPolyMachine A subX subAux (pRem' + 1) pState).1 =
                  (execSteps P.toPolyMachine A subX subAux pRem' (if A qWord then sT else sF)).1 := by
                simp only [execSteps, OracleProgram.toPolyMachine]
                change (match decodeMAction raw with | .halt b => (b, ∅) | .silent _ => _ | .query _ _ _ => _).1 = _
                rw [hraw]; simp [decodeMAction, hm, qWord, sF, sT, hl]
              rw [hres]
              cases hAq : A qWord
              · simp only [hAq, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                exact ih sF f' b hf.2
              · simp only [hAq, ↓reduceIte] at hf ⊢
                exact ih sT f' b hf.2
            · simp only [hl, ↓reduceIte, decodeMAction_encodeSilentAction] at hf
              have hres : (execSteps P.toPolyMachine A subX subAux (pRem' + 1) pState).1 = false := by
                simp only [execSteps, OracleProgram.toPolyMachine]
                change (match decodeMAction raw with | .halt b => (b, ∅) | .silent _ => _ | .query _ _ _ => _).1 = _
                rw [hraw]; simp [decodeMAction, hm, qWord, hl]
              rw [hres]; exact ⟨f', hf⟩

/-- Lift a computable function of `(x, aux, st)` to a computable function of
`Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) st`. -/
theorem computable_of_triple {f : Word × Word × ℕ → ℕ} (hf : Computable f) :
    Computable (fun n : ℕ =>
      f (decodeWord n.unpair.1.unpair.1, decodeWord n.unpair.1.unpair.2, n.unpair.2)) := by
  have hx : Computable (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
    primrec_decodeWord.to_comp.comp (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
      (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))
  have haux : Computable (fun n : ℕ => decodeWord n.unpair.1.unpair.2) :=
    primrec_decodeWord.to_comp.comp (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
      (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))
  have hst : Computable (fun n : ℕ => n.unpair.2) :=
    Primrec.snd.to_comp.comp Primrec.unpair.to_comp
  exact hf.comp (hx.pair (haux.pair hst))

/-- Step transition function for `wrapPolyProgram`. -/
noncomputable def wrapPolyStepFn (P : OracleProgram) (ignoreAux flipOut : Bool) (n : ℕ) : ℕ :=
  let xw := n.unpair.1
  let st := n.unpair.2
  let x := decodeWord xw.unpair.1
  let aux := if ignoreAux then [] else decodeWord xw.unpair.2
  match st with
  | 0 => encodeSilentAction (Nat.pair (P.polyStepBound x.length) P.initState + 3)
  | 1 => encodeHaltAction flipOut
  | 2 => encodeHaltAction (!flipOut)
  | s + 3 =>
    let pRem := s.unpair.1
    let pState := s.unpair.2
    let raw := evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord aux)) pState)
    simInnerAction raw (P.polyMaxQueryLen x.length) pRem
      (fun r s' => Nat.pair r s' + 3) 1 2

/-- `wrapPolyStepFn` is computable whenever `P.IsTotal`. -/
theorem computable_wrapPolyStepFn (P : OracleProgram) (hP : P.IsTotal)
    (ignoreAux flipOut : Bool) :
    Computable (wrapPolyStepFn P ignoreAux flipOut) := by
  have hx : Computable (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
    primrec_decodeWord.to_comp.comp
      (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
        (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))
  have haux : Computable (fun n : ℕ =>
      if ignoreAux then ([] : Word) else decodeWord n.unpair.1.unpair.2) := by
    cases ignoreAux
    · exact (primrec_decodeWord.to_comp.comp
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
          (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))).of_eq fun _ => rfl
    · exact (Computable.const ([] : Word)).of_eq fun _ => rfl
  have hst : Computable (fun n : ℕ => n.unpair.2) :=
    Primrec.snd.to_comp.comp Primrec.unpair.to_comp
  have hxlen : Computable (fun n : ℕ => (decodeWord n.unpair.1.unpair.1).length) :=
    Primrec.list_length.to_comp.comp hx
  have hsb : Computable (fun n : ℕ => P.polyStepBound (decodeWord n.unpair.1.unpair.1).length) :=
    (primrec_polyBound P.stepCoeff P.stepDeg).to_comp.comp hxlen
  have hml : Computable (fun n : ℕ => P.polyMaxQueryLen (decodeWord n.unpair.1.unpair.1).length) :=
    (primrec_polyBound P.lenCoeff P.lenDeg).to_comp.comp hxlen
  have hs3 : Computable (fun n : ℕ => n.unpair.2 - 3) :=
    Primrec.nat_sub.to_comp.comp hst (Computable.const 3)
  have hpRem : Computable (fun n : ℕ => (n.unpair.2 - 3).unpair.1) :=
    Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hs3)
  have hpSt : Computable (fun n : ℕ => (n.unpair.2 - 3).unpair.2) :=
    Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hs3)
  have hArg : Computable (fun n : ℕ =>
      Nat.pair (Nat.pair (encodeWord (decodeWord n.unpair.1.unpair.1))
        (encodeWord (if ignoreAux then [] else decodeWord n.unpair.1.unpair.2)))
        (n.unpair.2 - 3).unpair.2) :=
    primrec₂_natPair.to_comp.comp
      (primrec₂_natPair.to_comp.comp
        (primrec_encodeWord.to_comp.comp hx) (primrec_encodeWord.to_comp.comp haux)) hpSt
  have hRaw : Computable (fun n : ℕ =>
      evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord (decodeWord n.unpair.1.unpair.1))
        (encodeWord (if ignoreAux then [] else decodeWord n.unpair.1.unpair.2)))
        (n.unpair.2 - 3).unpair.2)) :=
    (computable_evalTotal_of_isTotal hP).comp hArg
  have hEnc : Computable (fun q : ℕ × ℕ × ℕ => (fun (_ : ℕ) r s' => Nat.pair r s' + 3) q.1 q.2.1 q.2.2) :=
    Primrec.nat_add.to_comp.comp
      (primrec₂_natPair.to_comp.comp
        (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (Computable.const 3)
  have hSim := computable_simInnerAction (fEnc := fun (_ : ℕ) r s' => Nat.pair r s' + 3)
    hRaw hml hpRem (Computable.const 1) (Computable.const 2) hEnc
  have h0 : Computable (fun n : ℕ =>
      encodeSilentAction (Nat.pair (P.polyStepBound (decodeWord n.unpair.1.unpair.1).length)
        P.initState + 3)) :=
    primrec_encodeSilentAction.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (primrec₂_natPair.to_comp.comp hsb (Computable.const P.initState))
        (Computable.const 3))
  have hB2 := computable_ite_eq hst (Computable.const 2)
    (Computable.const (encodeHaltAction (!flipOut))) hSim
  have hB1 := computable_ite_eq hst (Computable.const 1)
    (Computable.const (encodeHaltAction flipOut)) hB2
  have hB0 := computable_ite_eq hst (Computable.const 0) h0 hB1
  exact hB0.of_eq fun n => by
    unfold wrapPolyStepFn
    cases h : n.unpair.2 with
    | zero => simp
    | succ s1 =>
      cases s1 with
      | zero => simp
      | succ s2 =>
        cases s2 with
        | zero => simp
        | succ s3 =>
          have hsub : s3 + 3 - 3 = s3 := by omega
          simp [hsub]

/-- Wrap a total `OracleProgram` `P` into a total program that runs `P.toPolyMachine` on
`(x, aux)` for its exact polynomial clock and halts with `if flip then !res else res` in
`P.polyStepBound |x| + 2` steps. -/
noncomputable def wrapPolyProgram (P : OracleProgram) (hP : P.IsTotal)
    (ignoreAux flipOut : Bool) : OracleProgram where
  stepCoeff := P.stepCoeff + 2
  stepDeg := P.stepDeg
  lenCoeff := P.lenCoeff
  lenDeg := P.lenDeg
  initState := 0
  actionCode := Classical.choose
    (exists_total_code_of_computable (computable_wrapPolyStepFn P hP ignoreAux flipOut))

/-- `wrapPolyProgram` is always total. -/
theorem wrapPolyProgram_isTotal (P : OracleProgram) (hP : P.IsTotal)
    (ignoreAux flipOut : Bool) :
    (wrapPolyProgram P hP ignoreAux flipOut).IsTotal :=
  (Classical.choose_spec
    (exists_total_code_of_computable (computable_wrapPolyStepFn P hP ignoreAux flipOut))).1

/-- `wrapPolyProgram` halts cleanly within `P.polyStepBound |x| + 2` steps with the exact
output `xor flipOut (runMachine P.toPolyMachine A x (if ignoreAux then [] else aux))`. -/
theorem wrapPolyProgram_haltsWith (P : OracleProgram) (hP : P.IsTotal)
    (ignoreAux flipOut : Bool) (A : Oracle) (x aux : Word) :
    HaltsWith (wrapPolyProgram P hP ignoreAux flipOut).toPolyMachine A x aux
      (P.polyStepBound x.length + 2) 0
      (xor flipOut (runMachine P.toPolyMachine A x (if ignoreAux then [] else aux))) := by
  let W := wrapPolyProgram P hP ignoreAux flipOut
  have hspec : ∀ n, evalTotal W.actionCode n = wrapPolyStepFn P ignoreAux flipOut n :=
    (Classical.choose_spec
      (exists_total_code_of_computable (computable_wrapPolyStepFn P hP ignoreAux flipOut))).2
  have hStep0 : W.toPolyMachine.step x aux 0 =
      .silent (Nat.pair (P.polyStepBound x.length) P.initState + 3) := by
    simp only [OracleProgram.toPolyMachine, hspec, wrapPolyStepFn, Nat.unpair_pair,
      decodeWord_encodeWord, decodeMAction_encodeSilentAction]
  have hStep1 : W.toPolyMachine.step x aux 1 = .halt flipOut := by
    simp only [OracleProgram.toPolyMachine, hspec, wrapPolyStepFn, Nat.unpair_pair,
      decodeMAction_encodeHaltAction]
  have hStep2 : W.toPolyMachine.step x aux 2 = .halt (!flipOut) := by
    simp only [OracleProgram.toPolyMachine, hspec, wrapPolyStepFn, Nat.unpair_pair,
      decodeMAction_encodeHaltAction]
  have hStepSub : ∀ pRem pState,
      W.toPolyMachine.step x aux (Nat.pair pRem pState + 3) =
        decodeMAction (simInnerAction
          (evalTotal P.actionCode
            (Nat.pair (Nat.pair (encodeWord x) (encodeWord (if ignoreAux then [] else aux))) pState))
          (P.polyMaxQueryLen x.length) pRem (fun r s' => Nat.pair r s' + 3) 1 2) := by
    intro pRem pState
    simp only [OracleProgram.toPolyMachine, hspec, wrapPolyStepFn, Nat.unpair_pair,
      decodeWord_encodeWord]
  have hLen : P.polyMaxQueryLen x.length ≤ W.toPolyMachine.maxQueryLen x.length := le_rfl
  have hSub := haltsWith_simInnerAction W.toPolyMachine P A x aux x
    (if ignoreAux then [] else aux) (fun r s' => Nat.pair r s' + 3) 1 2 hLen hStepSub
    (P.polyStepBound x.length) P.initState 0
    (xor flipOut (runMachine P.toPolyMachine A x (if ignoreAux then [] else aux)))
  have hCont : HaltsWith W.toPolyMachine A x aux 0
      (if (execSteps P.toPolyMachine A x (if ignoreAux then [] else aux)
          (P.polyStepBound x.length) P.initState).1 then 2 else 1)
      (xor flipOut (runMachine P.toPolyMachine A x (if ignoreAux then [] else aux))) := by
    change HaltsWith W.toPolyMachine A x aux 0
      (if (execSteps P.toPolyMachine A x (if ignoreAux then [] else aux)
          (P.polyStepBound x.length) P.initState).1 then 2 else 1)
      (xor flipOut (execSteps P.toPolyMachine A x (if ignoreAux then [] else aux)
          (P.polyStepBound x.length) P.initState).1)
    cases (execSteps P.toPolyMachine A x (if ignoreAux then [] else aux)
      (P.polyStepBound x.length) P.initState).1 <;>
      cases flipOut <;> simp [HaltsWith, hStep1, hStep2]
  have hSim := hSub hCont
  change HaltsWith W.toPolyMachine A x aux ((P.polyStepBound x.length + 1 + 0) + 1) 0 _
  simp only [HaltsWith, hStep0]
  exact hSim

/-- Exact operational semantics of `wrapPolyProgram.toPolyMachine`. -/
theorem wrapPolyProgram_runPoly (P : OracleProgram) (hP : P.IsTotal)
    (ignoreAux flipOut : Bool) (A : Oracle) (x aux : Word) :
    runMachine (wrapPolyProgram P hP ignoreAux flipOut).toPolyMachine A x aux =
      xor flipOut (runMachine P.toPolyMachine A x (if ignoreAux then [] else aux)) := by
  have hH := wrapPolyProgram_haltsWith P hP ignoreAux flipOut A x aux
  have hle : P.polyStepBound x.length + 2 ≤
      (wrapPolyProgram P hP ignoreAux flipOut).toPolyMachine.stepBound x.length := by
    exact polyBound_add_const_le P.stepCoeff P.stepDeg 2 x.length
  exact execSteps_fst_of_haltsWith _ _ _ _ _ _ _ (haltsWith_mono _ _ _ _ hH hle)

/-- Exact operational semantics of `wrapPolyProgram.toExpMachine`. -/
theorem wrapPolyProgram_runExp (P : OracleProgram) (hP : P.IsTotal)
    (ignoreAux flipOut : Bool) (A : Oracle) (x aux : Word) :
    runMachine (wrapPolyProgram P hP ignoreAux flipOut).toExpMachine A x aux =
      xor flipOut (runMachine P.toPolyMachine A x (if ignoreAux then [] else aux)) := by
  have hH := wrapPolyProgram_haltsWith P hP ignoreAux flipOut A x aux
  have hLift : ∀ f s b,
      HaltsWith (wrapPolyProgram P hP ignoreAux flipOut).toPolyMachine A x aux f s b →
      HaltsWith (wrapPolyProgram P hP ignoreAux flipOut).toExpMachine A x aux f s b := by
    intro f
    induction f with
    | zero => intro s b h; exact h
    | succ f ih =>
      intro s b h
      simp only [HaltsWith] at h ⊢
      have hsteq : (wrapPolyProgram P hP ignoreAux flipOut).toExpMachine.step x aux s =
          (wrapPolyProgram P hP ignoreAux flipOut).toPolyMachine.step x aux s := rfl
      rw [hsteq]
      cases hst : (wrapPolyProgram P hP ignoreAux flipOut).toPolyMachine.step x aux s with
      | halt b' => rw [hst] at h; exact h
      | silent nxt => rw [hst] at h; exact ih nxt b h
      | query w sF sT =>
        rw [hst] at h
        refine ⟨Nat.le_trans h.1 (nat_le_two_pow _), ih _ b h.2⟩
  have hHE := hLift _ _ _ hH
  have hle : P.polyStepBound x.length + 2 ≤
      (wrapPolyProgram P hP ignoreAux flipOut).toExpMachine.stepBound x.length := by
    exact Nat.le_trans (polyBound_add_const_le P.stepCoeff P.stepDeg 2 x.length) (nat_le_two_pow _)
  exact execSteps_fst_of_haltsWith _ _ _ _ _ _ _ (haltsWith_mono _ _ _ _ hHE hle)

/-- **Relativizing Inclusion:** `P^A ⊆ NP^A` for every oracle `A`. -/
theorem inPA_subset_inNPA {A : Oracle} {L : Word → Prop} (h : InPA A L) : InNPA A L := by
  obtain ⟨P, hP, hL⟩ := h
  refine ⟨P, 0, 0, hP, fun x => ?_⟩
  rw [hL x]
  constructor
  · intro hrun
    exact ⟨[], by simp [polyBound], hrun⟩
  · rintro ⟨w, hw, hrun⟩
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [polyBound] using hw)
    subst hw0
    exact hrun

/-- **Relativizing Inclusion:** `P^A ⊆ co-NP^A` for every oracle `A`. -/
theorem inPA_subset_inCoNPA {A : Oracle} {L : Word → Prop} (h : InPA A L) : InCoNPA A L := by
  obtain ⟨P, hP, hL⟩ := h
  refine ⟨P, 0, 0, hP, fun x => ?_⟩
  rw [hL x]
  constructor
  · intro hrun w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [polyBound] using hw)
    subst hw0
    exact hrun
  · intro hall
    exact hall [] (by simp [polyBound])

/-- **Relativizing Inclusion:** `P^A ⊆ BPP^A` for every oracle `A`. -/
theorem inPA_subset_inBPPA {A : Oracle} {L : Word → Prop} (h : InPA A L) : InBPPA A L := by
  obtain ⟨P, hP, hL⟩ := h
  refine ⟨P, 0, 0, hP, ?_, ?_⟩
  · intro x hx
    have hrun : runMachine P.toPolyMachine A x [] = true := (hL x).mp hx
    rw [two_thirds_le_acceptProb_iff, acceptCount_eq_card_allWordsOfLen]
    have h0 : polyBound 0 0 x.length = 0 := by simp [polyBound]
    rw [h0]
    have hfilt : (allWordsOfLen 0).filter (fun w => runMachine P.toPolyMachine A x w = true) =
        {[]} := by
      ext w
      simp only [Finset.mem_filter, mem_allWordsOfLen, Finset.mem_singleton]
      constructor
      · intro hw; exact List.eq_nil_of_length_eq_zero hw.1
      · rintro rfl; exact ⟨rfl, hrun⟩
    rw [hfilt]
    simp
  · intro x hx
    have hrun : runMachine P.toPolyMachine A x [] = false := by
      cases hr : runMachine P.toPolyMachine A x []
      · rfl
      · exact False.elim (hx ((hL x).mpr hr))
    rw [acceptProb_le_one_third_iff, acceptCount_eq_card_allWordsOfLen]
    have h0 : polyBound 0 0 x.length = 0 := by simp [polyBound]
    rw [h0]
    have hfilt : (allWordsOfLen 0).filter (fun w => runMachine P.toPolyMachine A x w = true) =
        ∅ := by
      ext w
      simp only [Finset.mem_filter, mem_allWordsOfLen, Finset.notMem_empty, iff_false, not_and]
      intro hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hw0
      simp [hrun]
    rw [hfilt]
    simp

/-- **Relativizing Inclusion:** `P^A ⊆ EXP^A` for every oracle `A`. -/
theorem inPA_subset_inEXPA {A : Oracle} {L : Word → Prop} (h : InPA A L) : InEXPA A L := by
  obtain ⟨P, hP, hL⟩ := h
  refine ⟨wrapPolyProgram P hP true false, wrapPolyProgram_isTotal P hP true false, fun x => ?_⟩
  rw [wrapPolyProgram_runExp, Bool.false_xor, hL x]
  simp

/-- Complement characterization of `co-NP^A`: `L ∈ co-NP^A ↔ Lᶜ ∈ NP^A`. -/
theorem inCoNPA_iff_compl_inNPA (A : Oracle) (L : Word → Prop) :
    InCoNPA A L ↔ InNPA A (fun x => ¬ L x) := by
  constructor
  · rintro ⟨P, wc, wd, hP, hL⟩
    refine ⟨wrapPolyProgram P hP false true, wc, wd, wrapPolyProgram_isTotal P hP false true,
      fun x => ?_⟩
    dsimp only
    rw [hL x]
    simp only [not_forall, wrapPolyProgram_runPoly, Bool.false_eq_true, ↓reduceIte, Bool.true_xor,
      Bool.not_eq_true']
    constructor
    · rintro ⟨w, hw, hne⟩
      exact ⟨w, hw, Bool.eq_false_iff.mpr hne⟩
    · rintro ⟨w, hw, hfalse⟩
      exact ⟨w, hw, by simp [hfalse]⟩
  · rintro ⟨P, wc, wd, hP, hL⟩
    refine ⟨wrapPolyProgram P hP false true, wc, wd, wrapPolyProgram_isTotal P hP false true,
      fun x => ?_⟩
    have hx := hL x
    dsimp only at hx
    simp only [wrapPolyProgram_runPoly, Bool.false_eq_true, ↓reduceIte, Bool.true_xor,
      Bool.not_eq_true']
    constructor
    · intro hLx w hw
      by_contra hne
      have ht : runMachine P.toPolyMachine A x w = true := by
        cases hr : runMachine P.toPolyMachine A x w
        · exact False.elim (hne hr)
        · rfl
      exact (hx.mpr ⟨w, hw, ht⟩) hLx
    · intro hall
      by_contra hnLx
      obtain ⟨w, hw, ht⟩ := hx.mp hnLx
      have hf := hall w hw
      rw [ht] at hf
      exact Bool.noConfusion hf

/-- Complement characterization of `Π_2^{P,A}`: `L ∈ Π_2^{P,A} ↔ Lᶜ ∈ Σ_2^{P,A}`. -/
theorem inPi2PA_iff_compl_inSigma2PA (A : Oracle) (L : Word → Prop) :
    InPi2PA A L ↔ InSigma2PA A (fun x => ¬ L x) := by
  constructor
  · rintro ⟨P, yc, yd, zc, zd, hP, hL⟩
    refine ⟨wrapPolyProgram P hP false true, yc, yd, zc, zd,
      wrapPolyProgram_isTotal P hP false true, fun x => ?_⟩
    dsimp only
    rw [hL x]
    simp only [not_forall, not_exists, not_and, wrapPolyProgram_runPoly, Bool.false_eq_true,
      ↓reduceIte, Bool.true_xor, Bool.not_eq_true']
    constructor
    · rintro ⟨y, hy, hall⟩
      exact ⟨y, hy, fun z hz => Bool.eq_false_iff.mpr (hall z hz)⟩
    · rintro ⟨y, hy, hall⟩
      exact ⟨y, hy, fun z hz => by simp [hall z hz]⟩
  · rintro ⟨P, yc, yd, zc, zd, hP, hL⟩
    refine ⟨wrapPolyProgram P hP false true, yc, yd, zc, zd,
      wrapPolyProgram_isTotal P hP false true, fun x => ?_⟩
    have hx := hL x
    dsimp only at hx
    simp only [wrapPolyProgram_runPoly, Bool.false_eq_true, ↓reduceIte, Bool.true_xor,
      Bool.not_eq_true']
    constructor
    · intro hLx y hy
      by_contra hnone
      push Not at hnone
      have hnot : ¬ L x := hx.mpr ⟨y, hy, fun z hz => by
        cases hr : runMachine P.toPolyMachine A x (y ++ z)
        · exact False.elim (hnone z hz hr)
        · rfl⟩
      exact hnot hLx
    · intro hall
      by_contra hnLx
      obtain ⟨y, hy, hallz⟩ := hx.mp hnLx
      obtain ⟨z, hz, hf⟩ := hall y hy
      have ht := hallz z hz
      rw [ht] at hf
      exact Bool.noConfusion hf

/-- **Complement Closure of `BPP^A`:** `L ∈ BPP^A → Lᶜ ∈ BPP^A` for every oracle `A`. -/
theorem inBPPA_compl {A : Oracle} {L : Word → Prop} (h : InBPPA A L) :
    InBPPA A (fun x => ¬ L x) := by
  obtain ⟨P, rc, rd, hP, hYes, hNo⟩ := h
  let W := wrapPolyProgram P hP false true
  have hsum : ∀ x m, acceptCount W.toPolyMachine A x m + acceptCount P.toPolyMachine A x m = 2 ^ m := by
    intro x m
    rw [acceptCount_eq_card_allWordsOfLen, acceptCount_eq_card_allWordsOfLen]
    have hcomp : (allWordsOfLen m).filter (fun w => runMachine W.toPolyMachine A x w = true) =
        (allWordsOfLen m).filter (fun w => ¬ (runMachine P.toPolyMachine A x w = true)) := by
      ext w
      simp only [Finset.mem_filter, W, wrapPolyProgram_runPoly, Bool.false_eq_true, ↓reduceIte,
        Bool.true_xor, Bool.not_eq_true', Bool.eq_false_iff]
    rw [hcomp, Nat.add_comm, Finset.card_filter_add_card_filter_not, card_allWordsOfLen]
  refine ⟨W, rc, rd, wrapPolyProgram_isTotal P hP false true, ?_, ?_⟩
  · intro x hnot
    have h1 := (acceptProb_le_one_third_iff _ _ _ _).mp (hNo x hnot)
    rw [two_thirds_le_acceptProb_iff]
    have hs := hsum x (polyBound rc rd x.length)
    omega
  · intro x hnotnot
    have hx : L x := Classical.byContradiction hnotnot
    have h2 := (two_thirds_le_acceptProb_iff _ _ _ _).mp (hYes x hx)
    rw [acceptProb_le_one_third_iff]
    have hs := hsum x (polyBound rc rd x.length)
    omega

/-- **Complement Closure of `EXP^A`:** `L ∈ EXP^A → Lᶜ ∈ EXP^A` for every oracle `A`. -/
theorem inEXPA_compl {A : Oracle} {L : Word → Prop} (h : InEXPA A L) :
    InEXPA A (fun x => ¬ L x) := by
  obtain ⟨P, hP, hL⟩ := h
  let stepFn : ℕ → ℕ := fun n =>
    let x := decodeWord n.unpair.1.unpair.1
    let st := n.unpair.2
    match st with
    | 0 => encodeSilentAction (Nat.pair (2 ^ P.polyStepBound x.length) P.initState + 3)
    | 1 => encodeHaltAction true
    | 2 => encodeHaltAction false
    | s + 3 =>
      let pRem := s.unpair.1
      let pState := s.unpair.2
      let raw := evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) pState)
      simInnerAction raw (2 ^ P.polyMaxQueryLen x.length) pRem
        (fun r s' => Nat.pair r s' + 3) 1 2
  have hComp : Computable stepFn := by
    have hx : Computable (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
      primrec_decodeWord.to_comp.comp
        (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
          (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))
    have hst : Computable (fun n : ℕ => n.unpair.2) :=
      Primrec.snd.to_comp.comp Primrec.unpair.to_comp
    have hxlen : Computable (fun n : ℕ => (decodeWord n.unpair.1.unpair.1).length) :=
      Primrec.list_length.to_comp.comp hx
    have hsb : Computable (fun n : ℕ => 2 ^ P.polyStepBound (decodeWord n.unpair.1.unpair.1).length) :=
      primrec₂_pow.to_comp.comp
        (Computable.const 2) ((primrec_polyBound P.stepCoeff P.stepDeg).to_comp.comp hxlen)
    have hml : Computable (fun n : ℕ => 2 ^ P.polyMaxQueryLen (decodeWord n.unpair.1.unpair.1).length) :=
      primrec₂_pow.to_comp.comp
        (Computable.const 2) ((primrec_polyBound P.lenCoeff P.lenDeg).to_comp.comp hxlen)
    have hs3 : Computable (fun n : ℕ => n.unpair.2 - 3) :=
      Primrec.nat_sub.to_comp.comp hst (Computable.const 3)
    have hpRem : Computable (fun n : ℕ => (n.unpair.2 - 3).unpair.1) :=
      Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hs3)
    have hpSt : Computable (fun n : ℕ => (n.unpair.2 - 3).unpair.2) :=
      Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hs3)
    have hArg : Computable (fun n : ℕ =>
        Nat.pair (Nat.pair (encodeWord (decodeWord n.unpair.1.unpair.1)) (encodeWord []))
          (n.unpair.2 - 3).unpair.2) :=
      primrec₂_natPair.to_comp.comp
        (primrec₂_natPair.to_comp.comp
          (primrec_encodeWord.to_comp.comp hx) (Computable.const (encodeWord []))) hpSt
    have hRaw : Computable (fun n : ℕ =>
        evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord (decodeWord n.unpair.1.unpair.1))
          (encodeWord [])) (n.unpair.2 - 3).unpair.2)) :=
      (computable_evalTotal_of_isTotal hP).comp hArg
    have hEnc : Computable (fun q : ℕ × ℕ × ℕ => (fun (_ : ℕ) r s' => Nat.pair r s' + 3) q.1 q.2.1 q.2.2) :=
      Primrec.nat_add.to_comp.comp
        (primrec₂_natPair.to_comp.comp
          (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (Computable.const 3)
    have hSim := computable_simInnerAction (fEnc := fun (_ : ℕ) r s' => Nat.pair r s' + 3)
      hRaw hml hpRem (Computable.const 1) (Computable.const 2) hEnc
    have h0 : Computable (fun n : ℕ =>
        encodeSilentAction (Nat.pair (2 ^ P.polyStepBound (decodeWord n.unpair.1.unpair.1).length)
          P.initState + 3)) :=
      primrec_encodeSilentAction.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (primrec₂_natPair.to_comp.comp hsb (Computable.const P.initState))
          (Computable.const 3))
    have hB2 := computable_ite_eq hst (Computable.const 2)
      (Computable.const (encodeHaltAction false)) hSim
    have hB1 := computable_ite_eq hst (Computable.const 1)
      (Computable.const (encodeHaltAction true)) hB2
    have hB0 := computable_ite_eq hst (Computable.const 0) h0 hB1
    exact hB0.of_eq fun n => by
      dsimp only [stepFn]
      cases h : n.unpair.2 with
      | zero => simp
      | succ s1 =>
        cases s1 with
        | zero => simp
        | succ s2 =>
          cases s2 with
          | zero => simp
          | succ s3 =>
            have hsub : s3 + 3 - 3 = s3 := by omega
            simp [hsub]
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let Q : OracleProgram :=
    { stepCoeff := P.stepCoeff + 2
      stepDeg := P.stepDeg
      lenCoeff := P.lenCoeff
      lenDeg := P.lenDeg
      initState := 0
      actionCode := c }
  refine ⟨Q, hcTot, fun x => ?_⟩
  have hSub := haltsWith_simInnerAction_gen Q.toExpMachine P.toExpMachine P A x [] x []
    (fun r s' => Nat.pair r s' + 3) 1 2 (fun _ => rfl) le_rfl (fun pRem pState => by
      simp only [OracleProgram.toExpMachine, Q, hcSpec, stepFn, Nat.unpair_pair,
        decodeWord_encodeWord])
  have hRun : runMachine Q.toExpMachine A x [] = !(runMachine P.toExpMachine A x []) := by
    have hH0 : HaltsWith Q.toExpMachine A x [] (2 ^ P.polyStepBound x.length + 2) 0
        (!(runMachine P.toExpMachine A x [])) := by
      change HaltsWith Q.toExpMachine A x [] ((2 ^ P.polyStepBound x.length + 1 + 0) + 1) 0 _
      simp only [HaltsWith]
      have hst0 : Q.toExpMachine.step x [] 0 =
          .silent (Nat.pair (2 ^ P.polyStepBound x.length) P.initState + 3) := by
        simp [OracleProgram.toExpMachine, Q, hcSpec, stepFn, decodeMAction_encodeSilentAction]
      rw [hst0]
      refine hSub (2 ^ P.polyStepBound x.length) P.initState 0 _ ?_
      change HaltsWith Q.toExpMachine A x [] 0
        (if (execSteps P.toExpMachine A x [] (2 ^ P.polyStepBound x.length) P.initState).1
          then 2 else 1)
        (!(execSteps P.toExpMachine A x [] (2 ^ P.polyStepBound x.length) P.initState).1)
      cases (execSteps P.toExpMachine A x [] (2 ^ P.polyStepBound x.length) P.initState).1 <;>
        simp [HaltsWith, OracleProgram.toExpMachine, Q, hcSpec, stepFn]
    have hle : 2 ^ P.polyStepBound x.length + 2 ≤ Q.toExpMachine.stepBound x.length := by
      have hpe : P.polyStepBound x.length + 2 ≤ Q.polyStepBound x.length :=
        polyBound_add_const_le P.stepCoeff P.stepDeg 2 x.length
      have h2 : 2 ^ P.polyStepBound x.length + 2 ≤ 2 ^ (P.polyStepBound x.length + 2) := by
        have h1 : 1 ≤ 2 ^ P.polyStepBound x.length := Nat.one_le_pow _ 2 (by omega)
        rw [Nat.pow_add]
        omega
      exact Nat.le_trans h2 (Nat.pow_le_pow_right (by omega) hpe)
    exact execSteps_fst_of_haltsWith _ _ _ _ _ _ _ (haltsWith_mono _ _ _ _ hH0 hle)
  dsimp only
  rw [hRun, hL x]
  cases runMachine P.toExpMachine A x [] <;> simp

/-- **Relativizing Inclusion:** `NP^A ⊆ Δ_2^{P,A}` for every oracle `A`. -/
theorem inNPA_subset_inDelta2PA {A : Oracle} {L : Word → Prop} (h : InNPA A L) :
    InDelta2PA A L := by
  classical
  let B : Oracle := fun w => decide (L w)
  have hB : InNPA A (fun w => B w = true) := by
    obtain ⟨P, wc, wd, hP, hL⟩ := h
    exact ⟨P, wc, wd, hP, fun w => by simp [B, hL w]⟩
  let stepFn : ℕ → ℕ := fun n =>
    let x := decodeWord n.unpair.1.unpair.1
    match n.unpair.2 with
    | 0 => encodeQueryAction x 1 2
    | 1 => encodeHaltAction false
    | _ => encodeHaltAction true
  have hComp : Computable stepFn := by
    have hx : Computable (fun n : ℕ => decodeWord n.unpair.1.unpair.1) :=
      primrec_decodeWord.to_comp.comp
        (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
          (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))
    have hst : Computable (fun n : ℕ => n.unpair.2) :=
      Primrec.snd.to_comp.comp Primrec.unpair.to_comp
    have hq : Computable (fun n : ℕ => encodeQueryAction (decodeWord n.unpair.1.unpair.1) 1 2) :=
      primrec_encodeQueryAction.to_comp.comp (hx.pair (Computable.const (1, 2)))
    have h1 := computable_ite_eq hst (Computable.const 1)
      (Computable.const (encodeHaltAction false)) (Computable.const (encodeHaltAction true))
    have h0 := computable_ite_eq hst (Computable.const 0) hq h1
    exact h0.of_eq fun n => by
      dsimp only [stepFn]
      cases n.unpair.2 with
      | zero => simp
      | succ s => cases s <;> simp
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let Q : OracleProgram :=
    { stepCoeff := 1, stepDeg := 0, lenCoeff := 1, lenDeg := 1, initState := 0, actionCode := c }
  refine ⟨B, hB, Q, hcTot, fun x => ?_⟩
  have hsb : Q.toPolyMachine.stepBound x.length = 1 := by
    simp [OracleProgram.toPolyMachine, OracleProgram.polyStepBound, polyBound, Q]
  have hml : x.length ≤ Q.polyMaxQueryLen x.length := by
    simp [OracleProgram.polyMaxQueryLen, polyBound, Q]
  unfold runMachine runMachinePair
  rw [hsb]
  change L x ↔ (execSteps Q.toPolyMachine B x [] 1 0).1 = true
  simp only [execSteps, OracleProgram.toPolyMachine, Q, hcSpec, stepFn, Nat.unpair_pair,
    decodeWord_encodeWord, decodeMAction_encodeQueryAction]
  have hml' : x.length ≤
      { stepCoeff := 1, stepDeg := 0, lenCoeff := 1, lenDeg := 1, initState := 0,
        actionCode := c : OracleProgram }.polyMaxQueryLen x.length := hml
  simp only [hml', ↓reduceIte]
  cases hBx : B x
  · simp only [Bool.false_eq_true, ↓reduceIte, decodeMAction_encodeHaltAction, Bool.false_eq_true,
      iff_false]
    intro hLx
    simp [B, hLx] at hBx
  · simp only [↓reduceIte, decodeMAction_encodeHaltAction, iff_true]
    simpa [B] using hBx

/-- **Relativizing Inclusion:** `EXP^A ⊆ NEXP^A` for every oracle `A`. -/
theorem inEXPA_subset_inNEXPA {A : Oracle} {L : Word → Prop} (h : InEXPA A L) :
    InNEXPA A L := by
  obtain ⟨P, hP, hL⟩ := h
  let stepFn : ℕ → ℕ := fun n =>
    evalTotal P.actionCode
      (Nat.pair (Nat.pair n.unpair.1.unpair.1 (encodeWord [])) n.unpair.2)
  have hComp : Computable stepFn := by
    have harg : Computable (fun n : ℕ =>
        Nat.pair (Nat.pair n.unpair.1.unpair.1 (encodeWord [])) n.unpair.2) :=
      primrec₂_natPair.to_comp.comp
        (primrec₂_natPair.to_comp.comp
          (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
            (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)))
          (Computable.const (encodeWord [])))
        (Primrec.snd.to_comp.comp Primrec.unpair.to_comp)
    exact (computable_evalTotal_of_isTotal hP).comp harg
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let Q : OracleProgram :=
    { stepCoeff := P.stepCoeff, stepDeg := P.stepDeg, lenCoeff := P.lenCoeff, lenDeg := P.lenDeg,
      initState := P.initState, actionCode := c }
  have hEq : ∀ x w, runMachine Q.toExpMachine A x w = runMachine P.toExpMachine A x [] := by
    intro x w
    have hgen : ∀ f st, execSteps Q.toExpMachine A x w f st = execSteps P.toExpMachine A x [] f st := by
      intro f
      induction f with
      | zero =>
        intro st
        simp [execSteps, OracleProgram.toExpMachine, Q, hcSpec, stepFn]
      | succ f ih =>
        intro st
        have hst : Q.toExpMachine.step x w st = P.toExpMachine.step x [] st := by
          simp [OracleProgram.toExpMachine, Q, hcSpec, stepFn]
        simp only [execSteps, hst]
        cases P.toExpMachine.step x [] st with
        | halt _ => rfl
        | silent nxt => exact ih nxt
        | query q sF sT =>
          have hml : Q.toExpMachine.maxQueryLen x.length = P.toExpMachine.maxQueryLen x.length := rfl
          rw [hml]
          by_cases hl : q.length ≤ P.toExpMachine.maxQueryLen x.length
          · simp [hl, ih]
          · simp [hl]
    exact congrArg Prod.fst (hgen _ _)
  refine ⟨Q, 0, 0, hcTot, fun x => ?_⟩
  rw [hL x]
  constructor
  · intro ht
    exact ⟨[false], by simp [polyBound], by rw [hEq]; exact ht⟩
  · rintro ⟨w, _, ht⟩
    rw [hEq] at ht
    exact ht

private def delta2Outer (i st : ℕ) : ℕ := 3 + 2 * Nat.pair i st

private def delta2Check (i nxt ansBit uCode nRem nSt : ℕ) : ℕ :=
  4 + 2 * Nat.pair (Nat.pair i nxt) (Nat.pair (Nat.pair ansBit uCode) (Nat.pair nRem nSt))

private noncomputable def delta2StepFn (PP PN : OracleProgram) (wc wd yC yD wMaxC wMaxD : ℕ)
    (t : Word × Word × ℕ) : ℕ :=
  let x := t.1
  let aux := t.2.1
  let st := t.2.2
  let Q := PP.polyStepBound x.length
  let Lmax := PP.polyMaxQueryLen x.length
  let Wmax := polyBound wMaxC wMaxD x.length
  let yLen := polyBound yC yD x.length
  let y := aux.take yLen
  let z := aux.drop yLen
  match st with
  | 0 => encodeSilentAction (delta2Outer 0 PP.initState)
  | 1 => encodeHaltAction false
  | 2 => encodeHaltAction true
  | s + 3 =>
    let pay := s / 2
    if s % 2 = 0 then
      let i := pay.unpair.1
      let pSt := pay.unpair.2
      let raw := evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) pSt)
      if i = Q then
        if raw = 1 then encodeHaltAction true else encodeHaltAction false
      else
        match raw with
        | 0 => encodeHaltAction false
        | 1 => encodeHaltAction true
        | k + 2 =>
          let m := k / 2
          if k % 2 = 0 then encodeSilentAction (delta2Outer (i + 1) m)
          else
            let uCode := m.unpair.1
            let u := decodeWord uCode
            if u.length ≤ Lmax then
              let ans := y.getD i false
              let nxt := if ans then m.unpair.2.unpair.2 else m.unpair.2.unpair.1
              encodeSilentAction (delta2Check i nxt (if ans then 1 else 0) uCode
                (PN.polyStepBound u.length) PN.initState)
            else encodeHaltAction false
    else
      let p1 := pay.unpair.1
      let p2 := pay.unpair.2
      let i := p1.unpair.1
      let nxt := p1.unpair.2
      let ansBit := p2.unpair.1.unpair.1
      let uCode := p2.unpair.1.unpair.2
      let nRem := p2.unpair.2.unpair.1
      let nSt := p2.unpair.2.unpair.2
      let u := decodeWord uCode
      let wLen := polyBound wc wd u.length
      let wit := if ansBit = 1 then (y.drop (Q + i * Wmax)).take wLen
        else (z.drop (i * Wmax)).take wLen
      let rawN := evalTotal PN.actionCode (Nat.pair (Nat.pair (encodeWord u) (encodeWord wit)) nSt)
      let onF := if ansBit = 1 then 1 else delta2Outer (i + 1) nxt
      let onT := if ansBit = 1 then delta2Outer (i + 1) nxt else 1
      simInnerAction rawN (PN.polyMaxQueryLen u.length) nRem
        (fun r' s' => delta2Check i nxt ansBit uCode r' s') onF onT

private theorem computable_delta2StepFn (PP PN : OracleProgram) (hPP : PP.IsTotal)
    (hPN : PN.IsTotal) (wc wd yC yD wMaxC wMaxD : ℕ) :
    Computable (delta2StepFn PP PN wc wd yC yD wMaxC wMaxD) := by
  let fx : Word × Word × ℕ → Word := fun t => t.1
  let faux : Word × Word × ℕ → Word := fun t => t.2.1
  let fst : Word × Word × ℕ → ℕ := fun t => t.2.2
  have hx : Computable fx := Computable.fst
  have haux : Computable faux := Computable.fst.comp Computable.snd
  have hst : Computable fst := Computable.snd.comp Computable.snd
  have hxlen : Computable (fun t => (fx t).length) := Primrec.list_length.to_comp.comp hx
  have hQ : Computable (fun t => PP.polyStepBound (fx t).length) :=
    (primrec_polyBound PP.stepCoeff PP.stepDeg).to_comp.comp hxlen
  have hLmax : Computable (fun t => PP.polyMaxQueryLen (fx t).length) :=
    (primrec_polyBound PP.lenCoeff PP.lenDeg).to_comp.comp hxlen
  have hWmax : Computable (fun t => polyBound wMaxC wMaxD (fx t).length) :=
    (primrec_polyBound wMaxC wMaxD).to_comp.comp hxlen
  have hyLen : Computable (fun t => polyBound yC yD (fx t).length) :=
    (primrec_polyBound yC yD).to_comp.comp hxlen
  have hy : Computable (fun t => (faux t).take (polyBound yC yD (fx t).length)) :=
    Primrec.list_take.to_comp.comp hyLen haux
  have hz : Computable (fun t => (faux t).drop (polyBound yC yD (fx t).length)) :=
    Primrec.list_drop.to_comp.comp hyLen haux
  have hs3 : Computable (fun t => fst t - 3) := Primrec.nat_sub.to_comp.comp hst (Computable.const 3)
  have hPay : Computable (fun t => (fst t - 3) / 2) :=
    Primrec.nat_div.to_comp.comp hs3 (Computable.const 2)
  have hMod : Computable (fun t => (fst t - 3) % 2) :=
    Primrec.nat_mod.to_comp.comp hs3 (Computable.const 2)
  have hP1 : Computable (fun t => ((fst t - 3) / 2).unpair.1) :=
    Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hPay)
  have hP2 : Computable (fun t => ((fst t - 3) / 2).unpair.2) :=
    Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hPay)
  have hRawP : Computable (fun t => evalTotal PP.actionCode
      (Nat.pair (Nat.pair (encodeWord (fx t)) (encodeWord [])) ((fst t - 3) / 2).unpair.2)) :=
    (computable_evalTotal_of_isTotal hPP).comp
      (primrec₂_natPair.to_comp.comp
        (primrec₂_natPair.to_comp.comp (primrec_encodeWord.to_comp.comp hx)
          (Computable.const (encodeWord []))) hP2)
  have hK := Primrec.nat_sub.to_comp.comp hRawP (Computable.const 2)
  have hM := Primrec.nat_div.to_comp.comp hK (Computable.const 2)
  have hKMod := Primrec.nat_mod.to_comp.comp hK (Computable.const 2)
  have hUCodeO := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hM)
  have hUO := primrec_decodeWord.to_comp.comp hUCodeO
  have hUOLen := Primrec.list_length.to_comp.comp hUO
  have hSF := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
    (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hM)))
  have hST := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
    (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hM)))
  have hAns := (Primrec.list_getD false).to_comp.comp hy hP1
  have hNxtO := Computable.cond hAns hST hSF
  have hAnsBitO := Computable.cond hAns (Computable.const 1) (Computable.const 0)
  have hNStepsO := (primrec_polyBound PN.stepCoeff PN.stepDeg).to_comp.comp hUOLen
  have hEncCheckO : Computable (fun t => encodeSilentAction (delta2Check ((fst t - 3) / 2).unpair.1
      (cond ((faux t).take (polyBound yC yD (fx t).length) |>.getD ((fst t - 3) / 2).unpair.1 false)
        (((evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord (fx t)) (encodeWord []))
          ((fst t - 3) / 2).unpair.2) - 2) / 2).unpair.2.unpair.2)
        (((evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord (fx t)) (encodeWord []))
          ((fst t - 3) / 2).unpair.2) - 2) / 2).unpair.2.unpair.1))
      (cond ((faux t).take (polyBound yC yD (fx t).length) |>.getD ((fst t - 3) / 2).unpair.1 false) 1 0)
      (((evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord (fx t)) (encodeWord []))
        ((fst t - 3) / 2).unpair.2) - 2) / 2).unpair.1)
      (PN.polyStepBound (decodeWord (((evalTotal PP.actionCode
        (Nat.pair (Nat.pair (encodeWord (fx t)) (encodeWord []))
          ((fst t - 3) / 2).unpair.2) - 2) / 2).unpair.1)).length) PN.initState)) :=
    primrec_encodeSilentAction.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const 4)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (primrec₂_natPair.to_comp.comp
            (primrec₂_natPair.to_comp.comp hP1 hNxtO)
            (primrec₂_natPair.to_comp.comp (primrec₂_natPair.to_comp.comp hAnsBitO hUCodeO)
              (primrec₂_natPair.to_comp.comp hNStepsO (Computable.const PN.initState))))))
  have hEncOuterSil := primrec_encodeSilentAction.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 3)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (Primrec.succ.to_comp.comp hP1) hM)))
  have hOuter := computable_ite_eq hP1 hQ
    (computable_ite_eq hRawP (Computable.const 1)
      (Computable.const (encodeHaltAction true)) (Computable.const (encodeHaltAction false)))
    (computable_ite_eq hRawP (Computable.const 0) (Computable.const (encodeHaltAction false))
      (computable_ite_eq hRawP (Computable.const 1) (Computable.const (encodeHaltAction true))
        (computable_ite_eq hKMod (Computable.const 0) hEncOuterSil
          (computable_ite_le hUOLen hLmax hEncCheckO (Computable.const (encodeHaltAction false))))))
  -- Inner branch
  have hIdxI := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP1)
  have hNxtI := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP1)
  have hP21 := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hP22 := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hAnsBitI := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP21)
  have hUCodeI := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP21)
  have hNRemI := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP22)
  have hNStI := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP22)
  have hUI := primrec_decodeWord.to_comp.comp hUCodeI
  have hUILen := Primrec.list_length.to_comp.comp hUI
  have hWLenI := (primrec_polyBound wc wd).to_comp.comp hUILen
  have hOffZ := Primrec.nat_mul.to_comp.comp hIdxI hWmax
  have hOffY := Primrec.nat_add.to_comp.comp hQ hOffZ
  have hWit := computable_ite_eq hAnsBitI (Computable.const 1)
    (Primrec.list_take.to_comp.comp hWLenI (Primrec.list_drop.to_comp.comp hOffY hy))
    (Primrec.list_take.to_comp.comp hWLenI (Primrec.list_drop.to_comp.comp hOffZ hz))
  have hRawN := (computable_evalTotal_of_isTotal hPN).comp
    (primrec₂_natPair.to_comp.comp
      (primrec₂_natPair.to_comp.comp (primrec_encodeWord.to_comp.comp hUI)
        (primrec_encodeWord.to_comp.comp hWit)) hNStI)
  have hNMaxLenI := (primrec_polyBound PN.lenCoeff PN.lenDeg).to_comp.comp hUILen
  have hNextOut := Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (primrec₂_natPair.to_comp.comp (Primrec.succ.to_comp.comp hIdxI) hNxtI))
  have hOnF := computable_ite_eq hAnsBitI (Computable.const 1) (Computable.const 1) hNextOut
  have hOnT := computable_ite_eq hAnsBitI (Computable.const 1) hNextOut (Computable.const 1)
  let fEnc : (Word × Word × ℕ) → ℕ → ℕ → ℕ := fun t r' s' =>
    delta2Check ((fst t - 3) / 2).unpair.1.unpair.1 ((fst t - 3) / 2).unpair.1.unpair.2
      ((fst t - 3) / 2).unpair.2.unpair.1.unpair.1 ((fst t - 3) / 2).unpair.2.unpair.1.unpair.2 r' s'
  have hEncI : Computable (fun q : (Word × Word × ℕ) × ℕ × ℕ => fEnc q.1 q.2.1 q.2.2) :=
    (Primrec.nat_add.to_comp.comp (Computable.const 4)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (hP1.comp Computable.fst)
          (primrec₂_natPair.to_comp.comp (hP21.comp Computable.fst)
            (primrec₂_natPair.to_comp.comp
              (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)))))).of_eq
      fun q => by simp [fEnc, delta2Check, fst]
  have hInner := computable_simInnerAction (fEnc := fEnc) hRawN hNMaxLenI hNRemI hOnF hOnT hEncI
  have hGe3 := computable_ite_eq hMod (Computable.const 0) hOuter hInner
  have hAll := computable_ite_eq hst (Computable.const 0)
    (Computable.const (encodeSilentAction (delta2Outer 0 PP.initState)))
    (computable_ite_eq hst (Computable.const 1) (Computable.const (encodeHaltAction false))
      (computable_ite_eq hst (Computable.const 2) (Computable.const (encodeHaltAction true)) hGe3))
  refine hAll.of_eq fun t => ?_
  unfold delta2StepFn
  cases hstval : t.2.2 with
  | zero => simp [fst, hstval]
  | succ s1 =>
    cases s1 with
    | zero => simp [fst, hstval]
    | succ s2 =>
      cases s2 with
      | zero => simp [fst, hstval]
      | succ s3 =>
        have hsub : s3 + 3 - 3 = s3 := by omega
        simp only [fst, fx, faux, hstval, Nat.add_eq_zero_iff, and_false,
          ↓reduceIte, Nat.reduceEqDiff, hsub]
        by_cases hm : s3 % 2 = 0
        · simp only [hm, ↓reduceIte]
          by_cases hq : (s3 / 2).unpair.1 = PP.polyStepBound t.1.length
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            cases hr : evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord t.1) (encodeWord []))
                (s3 / 2).unpair.2) with
            | zero => simp
            | succ r1 =>
              cases r1 with
              | zero => simp
              | succ k =>
                have hk : k + 2 - 2 = k := by omega
                simp [hk, delta2Outer, cond_eq_ite]
        · simp only [hm, ↓reduceIte]
          apply congrArg
            (fun (g : ℕ → ℕ → ℕ) => simInnerAction _ _ _ g _ _)
          funext r' s'
          simp [fEnc, fst, hstval, hsub]

private noncomputable def delta2BuildY (PP PN : OracleProgram) (A B : Oracle)
    (wc wd : ℕ) (hB : ∀ w, B w = true ↔ ∃ v : Word, v.length = polyBound wc wd w.length ∧
      runMachine PN.toPolyMachine A w v = true)
    (x : Word) (Lmax Wmax : ℕ) : ℕ → ℕ → Word × Word
  | 0, _ => ([], [])
  | rem + 1, pState =>
    match PP.toPolyMachine.step x [] pState with
    | .halt _ =>
      let r := delta2BuildY PP PN A B wc wd hB x Lmax Wmax rem pState
      (false :: r.1, List.replicate Wmax false ++ r.2)
    | .silent nxt =>
      let r := delta2BuildY PP PN A B wc wd hB x Lmax Wmax rem nxt
      (false :: r.1, List.replicate Wmax false ++ r.2)
    | .query u sF sT =>
      if u.length ≤ Lmax then
        let ans := B u
        let wit : Word :=
          if hBu : B u = true then
            let w0 := Classical.choose ((hB u).mp hBu)
            w0 ++ List.replicate (Wmax - w0.length) false
          else List.replicate Wmax false
        let r := delta2BuildY PP PN A B wc wd hB x Lmax Wmax rem (if ans then sT else sF)
        (ans :: r.1, wit ++ r.2)
      else
        let r := delta2BuildY PP PN A B wc wd hB x Lmax Wmax rem pState
        (false :: r.1, List.replicate Wmax false ++ r.2)

/-- **Relativizing Inclusion:** `Δ_2^{P,A} ⊆ Σ_2^{P,A}` for every oracle `A`. -/
theorem inDelta2PA_subset_inSigma2PA {A : Oracle} {L : Word → Prop} (h : InDelta2PA A L) :
    InSigma2PA A L := by
  obtain ⟨B, ⟨PN, wc, wd, hPN, hB⟩, ⟨PP, hPP, hL⟩⟩ := h
  let wMaxC := wc * (PP.lenCoeff + 1) ^ wd
  let wMaxD := wd * PP.lenDeg
  let qNStepC := PN.stepCoeff * (PP.lenCoeff + 1) ^ PN.stepDeg
  let qNStepD := PN.stepDeg * PP.lenDeg
  let qNLenC := PN.lenCoeff * (PP.lenCoeff + 1) ^ PN.lenDeg
  let qNLenD := PN.lenDeg * PP.lenDeg
  let yC := PP.stepCoeff + PP.stepCoeff * wMaxC
  let yD := max PP.stepDeg (PP.stepDeg + wMaxD)
  let zC := PP.stepCoeff * wMaxC
  let zD := PP.stepDeg + wMaxD
  have hComp := computable_of_triple (computable_delta2StepFn PP PN hPP hPN wc wd yC yD wMaxC wMaxD)
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let MS : OracleProgram :=
    { stepCoeff := (PP.stepCoeff + 1) * (qNStepC + 3) + 2
      stepDeg := PP.stepDeg + qNStepD
      lenCoeff := qNLenC
      lenDeg := qNLenD
      initState := 0
      actionCode := c }
  refine ⟨MS, yC, yD, zC, zD, hcTot, fun x => ?_⟩
  let Q := PP.polyStepBound x.length
  let Lmax := PP.polyMaxQueryLen x.length
  let Wmax := polyBound wMaxC wMaxD x.length
  let yLen := polyBound yC yD x.length
  let zLen := polyBound zC zD x.length
  have hQStepBound : ∀ u : Word, u.length ≤ Lmax →
      PN.polyStepBound u.length ≤ polyBound qNStepC qNStepD x.length :=
    fun u hu => Nat.le_trans (polyBound_mono hu) (polyBound_comp_le _ _ _ _ _)
  have hQLenBound : ∀ u : Word, u.length ≤ Lmax →
      PN.polyMaxQueryLen u.length ≤ MS.toPolyMachine.maxQueryLen x.length :=
    fun u hu => Nat.le_trans (polyBound_mono hu) (polyBound_comp_le _ _ _ _ _)
  have hWBound : ∀ u : Word, u.length ≤ Lmax → polyBound wc wd u.length ≤ Wmax :=
    fun u hu => Nat.le_trans (polyBound_mono hu) (polyBound_comp_le _ _ _ _ _)
  have hYLenGe : Q + Q * Wmax ≤ yLen := by
    have h1 := polyBound_add_le PP.stepCoeff PP.stepDeg (PP.stepCoeff * wMaxC) (PP.stepDeg + wMaxD) x.length
    rw [← polyBound_mul_eq] at h1
    exact h1
  have hZLenEq : Q * Wmax = zLen := polyBound_mul_eq PP.stepCoeff PP.stepDeg wMaxC wMaxD x.length
  have hTotalFuel : 1 + (Q + 1) * (polyBound qNStepC qNStepD x.length + 3) ≤
      MS.toPolyMachine.stepBound x.length := by
    have hq1 : Q + 1 ≤ polyBound (PP.stepCoeff + 1) PP.stepDeg x.length :=
      polyBound_add_const_le PP.stepCoeff PP.stepDeg 1 x.length
    have hn3 : polyBound qNStepC qNStepD x.length + 3 ≤ polyBound (qNStepC + 3) qNStepD x.length :=
      polyBound_add_const_le qNStepC qNStepD 3 x.length
    have hmul := Nat.mul_le_mul hq1 hn3
    rw [polyBound_mul_eq] at hmul
    have h2 : polyBound ((PP.stepCoeff + 1) * (qNStepC + 3)) (PP.stepDeg + qNStepD) x.length + 2 ≤
        MS.toPolyMachine.stepBound x.length :=
      polyBound_add_const_le _ _ 2 x.length
    omega
  have hStepCheck : ∀ (y z : Word), y.length = yLen →
      ∀ (i nxt : ℕ) (ans : Bool) (uCode nRem nSt : ℕ),
      let u := decodeWord uCode
      let wit := if ans then (y.drop (Q + i * Wmax)).take (polyBound wc wd u.length)
        else (z.drop (i * Wmax)).take (polyBound wc wd u.length)
      MS.toPolyMachine.step x (y ++ z) (delta2Check i nxt (if ans then 1 else 0) uCode nRem nSt) =
        decodeMAction (simInnerAction
          (evalTotal PN.actionCode (Nat.pair (Nat.pair (encodeWord u) (encodeWord wit)) nSt))
          (PN.polyMaxQueryLen u.length) nRem
          (fun r' s' => delta2Check i nxt (if ans then 1 else 0) uCode r' s')
          (if ans then 1 else delta2Outer (i + 1) nxt)
          (if ans then delta2Outer (i + 1) nxt else 1)) := by
    intro y z hy i nxt ans uCode nRem nSt u wit
    have hst : delta2Check i nxt (if ans then 1 else 0) uCode nRem nSt =
        (2 * Nat.pair (Nat.pair i nxt)
          (Nat.pair (Nat.pair (if ans then 1 else 0) uCode) (Nat.pair nRem nSt)) + 1) + 3 := by
      unfold delta2Check; omega
    simp only [OracleProgram.toPolyMachine, MS, hcSpec]
    rw [hst]
    simp only [Nat.unpair_pair, decodeWord_encodeWord, delta2StepFn]
    have hty : (y ++ z).take (polyBound yC yD x.length) = y := by
      change (y ++ z).take yLen = y; rw [← hy, List.take_left]
    have hdz : (y ++ z).drop (polyBound yC yD x.length) = z := by
      change (y ++ z).drop yLen = z; rw [← hy, List.drop_left]
    have hm1 : (2 * Nat.pair (Nat.pair i nxt)
        (Nat.pair (Nat.pair (if ans then 1 else 0) uCode) (Nat.pair nRem nSt)) + 1) % 2 = 1 := by omega
    have hd1 : (2 * Nat.pair (Nat.pair i nxt)
        (Nat.pair (Nat.pair (if ans then 1 else 0) uCode) (Nat.pair nRem nSt)) + 1) / 2 =
        Nat.pair (Nat.pair i nxt)
          (Nat.pair (Nat.pair (if ans then 1 else 0) uCode) (Nat.pair nRem nSt)) := by omega
    simp only [hm1, hd1, Nat.unpair_pair, hty, hdz]
    cases ans <;> simp [u, wit, Q, Wmax]
  rw [hL x]
  constructor
  · intro hPPAcc
    let buildY := delta2BuildY PP PN A B wc wd hB x Lmax Wmax
    have hBuildLen : ∀ rem st, (buildY rem st).1.length = rem ∧ (buildY rem st).2.length = rem * Wmax := by
      intro rem
      induction rem with
      | zero => intro st; simp [buildY, delta2BuildY]
      | succ rem ih =>
        intro st
        simp only [buildY, delta2BuildY]
        cases PP.toPolyMachine.step x [] st with
        | halt _ => have h := ih st; simp only [buildY] at h; simp [h.1, h.2, Nat.succ_mul, Nat.add_comm]
        | silent nxt => have h := ih nxt; simp only [buildY] at h; simp [h.1, h.2, Nat.succ_mul, Nat.add_comm]
        | query u sF sT =>
          by_cases hu : u.length ≤ Lmax
          · simp only [hu, ↓reduceIte]
            have h := ih (if B u then sT else sF)
            simp only [buildY] at h
            refine ⟨by simp [h.1], ?_⟩
            by_cases hBu : B u = true
            · have hwle : (Classical.choose ((hB u).mp hBu)).length ≤ Wmax :=
                (Classical.choose_spec ((hB u).mp hBu)).1.symm ▸ hWBound u hu
              have h2 := h.2
              simp only [hBu, ↓reduceIte] at h2
              simp only [hBu, ↓reduceDIte, ↓reduceIte, List.length_append, List.length_replicate,
                Nat.succ_mul]
              omega
            · have hBf : B u = false := Bool.eq_false_iff.mpr hBu
              have h2 := h.2
              simp only [hBf, Bool.false_eq_true, ↓reduceIte] at h2
              simp only [hBf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, List.length_append,
                List.length_replicate, Nat.succ_mul]
              omega
          · simp only [hu, ↓reduceIte]
            have h := ih st; simp only [buildY] at h; simp [h.1, h.2, Nat.succ_mul, Nat.add_comm]
    let pY := buildY Q PP.initState
    let y : Word := pY.1 ++ pY.2 ++ List.replicate (yLen - (Q + Q * Wmax)) false
    have hyLenEq : y.length = yLen := by
      have hl := hBuildLen Q PP.initState
      simp only [y, pY, List.length_append, List.length_replicate, hl.1, hl.2]; omega
    refine ⟨y, hyLenEq, fun z hz => ?_⟩
    have hFwd : ∀ rem st (prefBits prefWits : Word),
        prefBits.length = Q - rem → prefWits.length = (Q - rem) * Wmax → rem ≤ Q →
        y = (prefBits ++ (buildY rem st).1) ++ (prefWits ++ (buildY rem st).2) ++
          List.replicate (yLen - (Q + Q * Wmax)) false →
        HaltsWith MS.toPolyMachine A x (y ++ z)
          ((rem + 1) * (polyBound qNStepC qNStepD x.length + 3))
          (delta2Outer (Q - rem) st)
          (execSteps PP.toPolyMachine B x [] rem st).1 := by
      intro rem
      induction rem with
      | zero =>
        intro st _ _ _ _ _ _
        simp only [Nat.sub_zero, Nat.zero_add, Nat.one_mul]
        have hstep : MS.toPolyMachine.step x (y ++ z) (delta2Outer Q st) =
            if evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st) = 1
            then .halt true else .halt false := by
          simp only [OracleProgram.toPolyMachine, MS, hcSpec, delta2Outer]
          have hst3 : 3 + 2 * Nat.pair Q st = (2 * Nat.pair Q st) + 3 := by omega
          rw [hst3]
          simp only [Nat.unpair_pair, decodeWord_encodeWord, delta2StepFn, Nat.mul_mod_right,
            ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
          have hQq : Q = PP.polyStepBound x.length := rfl
          rw [← hQq]
          simp only [↓reduceIte]
          split_ifs <;> simp
        refine haltsWith_mono _ _ _ _ (f₁ := 0) ?_ (by omega)
        unfold HaltsWith
        rw [hstep]
        simp only [execSteps, OracleProgram.toPolyMachine]
        cases hr : evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st) with
        | zero => simp [decodeMAction]
        | succ r1 =>
          cases r1 with
          | zero => simp [decodeMAction]
          | succ k =>
            simp only [Nat.reduceEqDiff, ↓reduceIte]
            unfold decodeMAction; by_cases hm : k % 2 = 0 <;> simp [hm]
      | succ rem' ih =>
        intro st prefBits prefWits hpb hpw hle hyEq
        have hidxNe : Q - (rem' + 1) ≠ PP.polyStepBound x.length := by change Q - (rem' + 1) ≠ Q; omega
        have hidxSucc : Q - (rem' + 1) + 1 = Q - rem' := by omega
        have hfuelSplit : (rem' + 1 + 1) * (polyBound qNStepC qNStepD x.length + 3) =
            ((polyBound qNStepC qNStepD x.length + 2) +
              (rem' + 1) * (polyBound qNStepC qNStepD x.length + 3)) + 1 := by ring
        rw [hfuelSplit]
        simp only [HaltsWith]
        have hty : (y ++ z).take (polyBound yC yD x.length) = y := by
          change (y ++ z).take yLen = y; rw [← hyLenEq, List.take_left]
        have hstO : MS.toPolyMachine.step x (y ++ z) (delta2Outer (Q - (rem' + 1)) st) =
            decodeMAction (match evalTotal PP.actionCode
                (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st) with
              | 0 => encodeHaltAction false
              | 1 => encodeHaltAction true
              | k + 2 =>
                if k % 2 = 0 then encodeSilentAction (delta2Outer (Q - (rem' + 1) + 1) (k / 2))
                else
                  let u := decodeWord (k / 2).unpair.1
                  if u.length ≤ Lmax then
                    let ans := y.getD (Q - (rem' + 1)) false
                    encodeSilentAction (delta2Check (Q - (rem' + 1))
                      (if ans then (k / 2).unpair.2.unpair.2 else (k / 2).unpair.2.unpair.1)
                      (if ans then 1 else 0) (k / 2).unpair.1 (PN.polyStepBound u.length) PN.initState)
                  else encodeHaltAction false) := by
          simp only [OracleProgram.toPolyMachine, MS, hcSpec, delta2Outer]
          have hst3 : 3 + 2 * Nat.pair (Q - (rem' + 1)) st =
              (2 * Nat.pair (Q - (rem' + 1)) st) + 3 := by omega
          rw [hst3]
          simp only [Nat.unpair_pair, decodeWord_encodeWord, delta2StepFn, Nat.mul_mod_right,
            ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2), hidxNe, hty]
          rfl
        rw [hstO]
        set raw := evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st)
        have hStepPP : PP.toPolyMachine.step x [] st = decodeMAction raw := rfl
        cases hraw : raw with
        | zero =>
          simp only [decodeMAction_encodeHaltAction]
          have hPPh : PP.toPolyMachine.step x [] st = .halt false := by rw [hStepPP, hraw]; rfl
          simp [execSteps, hPPh]
        | succ r1 =>
          cases r1 with
          | zero =>
            simp only [decodeMAction_encodeHaltAction]
            have hPPh : PP.toPolyMachine.step x [] st = .halt true := by rw [hStepPP, hraw]; rfl
            simp [execSteps, hPPh]
          | succ k =>
            by_cases hmod : k % 2 = 0
            · simp only [hmod, ↓reduceIte, decodeMAction_encodeSilentAction, hidxSucc]
              have hPPsil : PP.toPolyMachine.step x [] st = .silent (k / 2) := by
                rw [hStepPP, hraw]; simp [decodeMAction, hmod]
              have hexec : (execSteps PP.toPolyMachine B x [] (rem' + 1) st).1 =
                  (execSteps PP.toPolyMachine B x [] rem' (k / 2)).1 := by simp [execSteps, hPPsil]
              rw [hexec]
              have hbuildStep : buildY (rem' + 1) st =
                  (false :: (buildY rem' (k / 2)).1,
                    List.replicate Wmax false ++ (buildY rem' (k / 2)).2) := by
                simp only [buildY, delta2BuildY, hPPsil]
              have hyNext : y = ((prefBits ++ [false]) ++ (buildY rem' (k / 2)).1) ++
                  ((prefWits ++ List.replicate Wmax false) ++ (buildY rem' (k / 2)).2) ++
                  List.replicate (yLen - (Q + Q * Wmax)) false := by
                rw [hyEq, hbuildStep]; simp [List.append_assoc]
              exact haltsWith_mono _ _ _ _ (ih (k / 2) (prefBits ++ [false])
                (prefWits ++ List.replicate Wmax false) (by simp [hpb]; omega)
                (by simp [hpw, ← hidxSucc, Nat.succ_mul]) (by omega) hyNext) (by omega)
            · simp only [hmod, ↓reduceIte]
              set uCode := (k / 2).unpair.1
              set u := decodeWord uCode
              set sF := (k / 2).unpair.2.unpair.1
              set sT := (k / 2).unpair.2.unpair.2
              have hPPqry : PP.toPolyMachine.step x [] st = .query u sF sT := by
                rw [hStepPP, hraw]; simp [decodeMAction, hmod, u, uCode, sF, sT]
              by_cases hu : u.length ≤ Lmax
              · simp only [hu, ↓reduceIte, decodeMAction_encodeSilentAction]
                have huM : u.length ≤ PP.toPolyMachine.maxQueryLen x.length := hu
                have hexec : (execSteps PP.toPolyMachine B x [] (rem' + 1) st).1 =
                    (execSteps PP.toPolyMachine B x [] rem' (if B u then sT else sF)).1 := by
                  simp only [execSteps]; rw [hPPqry]; simp [huM]
                rw [hexec]
                set witU : Word := if hBu : B u = true then
                  let w0 := Classical.choose ((hB u).mp hBu)
                  w0 ++ List.replicate (Wmax - w0.length) false
                else List.replicate Wmax false
                have hbuildStep : buildY (rem' + 1) st =
                    (B u :: (buildY rem' (if B u then sT else sF)).1,
                      witU ++ (buildY rem' (if B u then sT else sF)).2) := by
                  simp only [buildY, delta2BuildY, hPPqry, hu, ↓reduceIte, witU]
                have hYBit : y.getD (Q - (rem' + 1)) false = B u := by
                  rw [hyEq, hbuildStep, List.append_assoc, List.append_assoc,
                    List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
                  simp [hpb]
                rw [hYBit]
                let wit := if B u then (y.drop (Q + (Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length)
                  else (z.drop ((Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length)
                have hSim := haltsWith_simInnerAction MS.toPolyMachine PN A x (y ++ z) u wit
                  (fun r' s' => delta2Check (Q - (rem' + 1)) (if B u then sT else sF)
                    (if B u then 1 else 0) uCode r' s')
                  (if B u then 1 else delta2Outer (Q - (rem' + 1) + 1) (if B u then sT else sF))
                  (if B u then delta2Outer (Q - (rem' + 1) + 1) (if B u then sT else sF) else 1)
                  (hQLenBound u hu)
                  (hStepCheck y z hyLenEq (Q - (rem' + 1)) (if B u then sT else sF) (B u) uCode)
                  (PN.polyStepBound u.length) PN.initState
                  ((rem' + 1) * (polyBound qNStepC qNStepD x.length + 3))
                  (execSteps PP.toPolyMachine B x [] rem' (if B u then sT else sF)).1
                have hQStepLe : PN.polyStepBound u.length + 1 +
                    (rem' + 1) * (polyBound qNStepC qNStepD x.length + 3) ≤
                    polyBound qNStepC qNStepD x.length + 2 +
                    (rem' + 1) * (polyBound qNStepC qNStepD x.length + 3) := by
                  have := hQStepBound u hu; omega
                refine haltsWith_mono _ _ _ _ (hSim ?_) hQStepLe
                have hRunEq :
                    (execSteps PN.toPolyMachine A u wit (PN.polyStepBound u.length) PN.initState).1 =
                      B u := by
                  cases hBu : B u
                  · have hzLenW : wit.length = polyBound wc wd u.length := by
                      simp only [wit, hBu, Bool.false_eq_true, ↓reduceIte, List.length_take,
                        List.length_drop, hz]
                      have hwle := hWBound u hu
                      have hmul : (Q - (rem' + 1)) * Wmax + Wmax ≤ Q * Wmax := by
                        have h1 : (Q - (rem' + 1) + 1) * Wmax ≤ Q * Wmax :=
                          Nat.mul_le_mul_right Wmax (by omega)
                        simpa [Nat.add_mul] using h1
                      have hzEq : zLen = Q * Wmax := hZLenEq.symm
                      change min (polyBound wc wd u.length) (zLen - (Q - (rem' + 1)) * Wmax) =
                        polyBound wc wd u.length
                      omega
                    cases hrn : runMachine PN.toPolyMachine A u wit
                    · exact hrn
                    · have hBt : B u = true := (hB u).mpr ⟨wit, hzLenW, hrn⟩
                      rw [hBu] at hBt; exact Bool.noConfusion hBt
                  · have hwSpec := Classical.choose_spec ((hB u).mp hBu)
                    set w0 := Classical.choose ((hB u).mp hBu)
                    have hWitEq : wit = w0 := by
                      have hwit1 : wit = (y.drop (Q + (Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length) := by
                        simp [wit, hBu]
                      rw [hwit1, hyEq, hbuildStep]
                      have hPrefLen : (prefBits ++ (B u :: (buildY rem' (if B u then sT else sF)).1)).length = Q := by
                        have hl := (hBuildLen rem' (if B u then sT else sF)).1
                        simp [hpb, hl]; omega
                      let bitsPart := prefBits ++ (B u :: (buildY rem' (if B u then sT else sF)).1)
                      let restWits := (buildY rem' (if B u then sT else sF)).2 ++
                        List.replicate (yLen - (Q + Q * Wmax)) false
                      have hDrop1 : ((bitsPart ++ (prefWits ++ (witU ++ (buildY rem' (if B u then sT else sF)).2))) ++
                          List.replicate (yLen - (Q + Q * Wmax)) false).drop (Q + (Q - (rem' + 1)) * Wmax) =
                          witU ++ restWits := by
                        have h1 : (bitsPart ++ (prefWits ++ (witU ++ (buildY rem' (if B u then sT else sF)).2))) ++
                            List.replicate (yLen - (Q + Q * Wmax)) false =
                            bitsPart ++ (prefWits ++ (witU ++ restWits)) := by
                          simp [restWits, List.append_assoc]
                        rw [h1, ← List.drop_drop]
                        have hdA : (bitsPart ++ (prefWits ++ (witU ++ restWits))).drop Q =
                            prefWits ++ (witU ++ restWits) := by
                          rw [← hPrefLen, List.drop_left]
                        rw [hdA, ← hpw, List.drop_left]
                      change (((bitsPart ++ (prefWits ++ (witU ++ (buildY rem' (if B u then sT else sF)).2))) ++
                          List.replicate (yLen - (Q + Q * Wmax)) false).drop (Q + (Q - (rem' + 1)) * Wmax)).take
                          (polyBound wc wd u.length) = w0
                      rw [hDrop1]
                      have hwitDef : witU = w0 ++ List.replicate (Wmax - w0.length) false := by
                        simp [witU, hBu, w0]
                      rw [hwitDef, List.append_assoc, ← hwSpec.1, List.take_left]
                    rw [hWitEq]; exact hwSpec.2
                rw [hRunEq]
                have hTarget : (if B u = true then if B u = true then delta2Outer (Q - (rem' + 1) + 1)
                    (if B u = true then sT else sF) else 1
                    else if B u = true then 1 else delta2Outer (Q - (rem' + 1) + 1)
                    (if B u = true then sT else sF)) =
                    delta2Outer (Q - rem') (if B u then sT else sF) := by
                  cases B u <;> simp [hidxSucc]
                rw [hTarget]
                have hwitULen : witU.length = Wmax := by
                  dsimp only [witU]
                  by_cases hBu : B u = true
                  · simp only [hBu, ↓reduceDIte, List.length_append, List.length_replicate]
                    have hwle : (Classical.choose ((hB u).mp hBu)).length ≤ Wmax :=
                      (Classical.choose_spec ((hB u).mp hBu)).1.symm ▸ hWBound u hu
                    omega
                  · simp [hBu]
                have hyNext : y = ((prefBits ++ [B u]) ++ (buildY rem' (if B u then sT else sF)).1) ++
                    ((prefWits ++ witU) ++ (buildY rem' (if B u then sT else sF)).2) ++
                    List.replicate (yLen - (Q + Q * Wmax)) false := by
                  rw [hyEq, hbuildStep]; simp [List.append_assoc]
                exact ih (if B u then sT else sF) (prefBits ++ [B u]) (prefWits ++ witU)
                  (by simp [hpb]; omega) (by simp [hpw, hwitULen, ← hidxSucc, Nat.succ_mul])
                  (by omega) hyNext
              · have huM : ¬ u.length ≤ PP.toPolyMachine.maxQueryLen x.length := hu
                simp only [hu, ↓reduceIte, decodeMAction_encodeHaltAction]
                simp only [execSteps]; rw [hPPqry]; simp [huM]
    have hStart : HaltsWith MS.toPolyMachine A x (y ++ z)
        (1 + (Q + 1) * (polyBound qNStepC qNStepD x.length + 3)) 0 true := by
      rw [Nat.add_comm]
      simp only [HaltsWith]
      have hst0 : MS.toPolyMachine.step x (y ++ z) 0 = .silent (delta2Outer 0 PP.initState) := by
        simp [OracleProgram.toPolyMachine, MS, hcSpec, delta2StepFn]
      rw [hst0]
      have hMain := hFwd Q PP.initState [] [] (by simp) (by simp) le_rfl (by simp [y, pY])
      simp only [Nat.sub_self] at hMain
      have hacc : (execSteps PP.toPolyMachine B x [] Q PP.initState).1 = true := hPPAcc
      rw [hacc] at hMain
      exact hMain
    exact execSteps_fst_of_haltsWith _ _ _ _ _ _ _ (haltsWith_mono _ _ _ _ hStart hTotalFuel)
  · rintro ⟨y, hy, hallZ⟩
    have hNever1 : ∀ z f, ¬ HaltsWith MS.toPolyMachine A x (y ++ z) f 1 true := by
      intro z f hf1
      have hst1 : MS.toPolyMachine.step x (y ++ z) 1 = .halt false := by
        simp [OracleProgram.toPolyMachine, MS, hcSpec, delta2StepFn]
      cases f <;> simp [HaltsWith, hst1] at hf1
    have hBwd : ∀ rem st, rem ≤ Q →
        (∀ z : Word, z.length = zLen →
          ∃ f, HaltsWith MS.toPolyMachine A x (y ++ z) f (delta2Outer (Q - rem) st) true) →
        (execSteps PP.toPolyMachine B x [] rem st).1 = true := by
      intro rem
      induction rem with
      | zero =>
        intro st _ hex
        obtain ⟨f, hf⟩ := hex (List.replicate zLen false) List.length_replicate
        have hstep : MS.toPolyMachine.step x (y ++ List.replicate zLen false) (delta2Outer Q st) =
            if evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st) = 1
            then .halt true else .halt false := by
          simp only [OracleProgram.toPolyMachine, MS, hcSpec, delta2Outer]
          have hst3 : 3 + 2 * Nat.pair Q st = (2 * Nat.pair Q st) + 3 := by omega
          rw [hst3]
          simp only [Nat.unpair_pair, decodeWord_encodeWord, delta2StepFn, Nat.mul_mod_right,
            ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
          have hQq : Q = PP.polyStepBound x.length := rfl
          rw [← hQq]
          simp only [↓reduceIte]
          split_ifs <;> simp
        simp only [Nat.sub_zero] at hf
        have hraw1 : evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st) = 1 := by
          by_contra hne
          simp only [hne, ↓reduceIte] at hstep
          cases f <;> simp [HaltsWith, hstep] at hf
        simp [execSteps, OracleProgram.toPolyMachine, hraw1, decodeMAction]
      | succ rem' ih =>
        intro st hle hex
        have hidxNe : Q - (rem' + 1) ≠ PP.polyStepBound x.length := by change Q - (rem' + 1) ≠ Q; omega
        have hidxSucc : Q - (rem' + 1) + 1 = Q - rem' := by omega
        have hstO : ∀ z : Word, MS.toPolyMachine.step x (y ++ z) (delta2Outer (Q - (rem' + 1)) st) =
            decodeMAction (match evalTotal PP.actionCode
                (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st) with
              | 0 => encodeHaltAction false
              | 1 => encodeHaltAction true
              | k + 2 =>
                if k % 2 = 0 then encodeSilentAction (delta2Outer (Q - (rem' + 1) + 1) (k / 2))
                else
                  let u := decodeWord (k / 2).unpair.1
                  if u.length ≤ Lmax then
                    let ans := y.getD (Q - (rem' + 1)) false
                    encodeSilentAction (delta2Check (Q - (rem' + 1))
                      (if ans then (k / 2).unpair.2.unpair.2 else (k / 2).unpair.2.unpair.1)
                      (if ans then 1 else 0) (k / 2).unpair.1 (PN.polyStepBound u.length) PN.initState)
                  else encodeHaltAction false) := by
          intro z
          have hty : (y ++ z).take (polyBound yC yD x.length) = y := by
            rw [← hy, List.take_left]
          simp only [OracleProgram.toPolyMachine, MS, hcSpec, delta2Outer]
          have hst3 : 3 + 2 * Nat.pair (Q - (rem' + 1)) st =
              (2 * Nat.pair (Q - (rem' + 1)) st) + 3 := by omega
          rw [hst3]
          simp only [Nat.unpair_pair, decodeWord_encodeWord, delta2StepFn, Nat.mul_mod_right,
            ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2), hidxNe, hty]
          rfl
        set raw := evalTotal PP.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord [])) st)
        have hStepPP : PP.toPolyMachine.step x [] st = decodeMAction raw := rfl
        cases hraw : raw with
        | zero =>
          obtain ⟨f, hf⟩ := hex (List.replicate zLen false) List.length_replicate
          have hs := hstO (List.replicate zLen false); rw [hraw] at hs
          cases f <;> simp [HaltsWith, hs] at hf
        | succ r1 =>
          cases r1 with
          | zero => simp [execSteps, hStepPP, hraw, decodeMAction]
          | succ k =>
            by_cases hmod : k % 2 = 0
            · have hPPsil : PP.toPolyMachine.step x [] st = .silent (k / 2) := by
                rw [hStepPP, hraw]; simp [decodeMAction, hmod]
              simp only [execSteps, hPPsil]
              refine ih (k / 2) (by omega) fun z hz => ?_
              obtain ⟨f, hf⟩ := hex z hz
              have hs := hstO z; rw [hraw] at hs
              simp only [hmod, ↓reduceIte, decodeMAction_encodeSilentAction, hidxSucc] at hs
              cases f with
              | zero => simp [HaltsWith, hs] at hf
              | succ f' => simp only [HaltsWith, hs] at hf; exact ⟨f', hf⟩
            · set uCode := (k / 2).unpair.1
              set u := decodeWord uCode
              set sF := (k / 2).unpair.2.unpair.1
              set sT := (k / 2).unpair.2.unpair.2
              have hPPqry : PP.toPolyMachine.step x [] st = .query u sF sT := by
                rw [hStepPP, hraw]; simp [decodeMAction, hmod, u, uCode, sF, sT]
              by_cases hu : u.length ≤ Lmax
              · have huM : u.length ≤ PP.toPolyMachine.maxQueryLen x.length := hu
                simp only [execSteps, hPPqry, huM, ↓reduceIte]
                set ans := y.getD (Q - (rem' + 1)) false
                have hAfterCheck : ∀ z : Word, z.length = zLen →
                    let wit := if ans then (y.drop (Q + (Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length)
                      else (z.drop ((Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length)
                    runMachine PN.toPolyMachine A u wit = ans ∧
                    ∃ f', HaltsWith MS.toPolyMachine A x (y ++ z) f'
                      (delta2Outer (Q - rem') (if ans then sT else sF)) true := by
                  intro z hz wit
                  obtain ⟨f, hf⟩ := hex z hz
                  have hs := hstO z; rw [hraw] at hs
                  have huRaw : (decodeWord (k / 2).unpair.1).length ≤ Lmax := hu
                  simp only [hmod, ↓reduceIte, huRaw, decodeMAction_encodeSilentAction] at hs
                  cases f with
                  | zero => simp [HaltsWith, hs] at hf
                  | succ f1 =>
                    simp only [HaltsWith, hs] at hf
                    obtain ⟨f2, hf2⟩ := haltsWith_simInnerAction_inv MS.toPolyMachine PN A x (y ++ z) u wit
                      (fun r' s' => delta2Check (Q - (rem' + 1)) (if ans then sT else sF)
                        (if ans then 1 else 0) uCode r' s')
                      (if ans then 1 else delta2Outer (Q - (rem' + 1) + 1) (if ans then sT else sF))
                      (if ans then delta2Outer (Q - (rem' + 1) + 1) (if ans then sT else sF) else 1)
                      (hStepCheck y z hy (Q - (rem' + 1)) (if ans then sT else sF) ans uCode)
                      (PN.polyStepBound u.length) PN.initState f1 true hf
                    cases hans : ans <;>
                      cases hres : (execSteps PN.toPolyMachine A u wit (PN.polyStepBound u.length) PN.initState).1
                    · exact ⟨hres, f2, by simpa [hans, hres, hidxSucc] using hf2⟩
                    · exfalso; exact hNever1 z f2 (by simpa [hans, hres] using hf2)
                    · exfalso; exact hNever1 z f2 (by simpa [hans, hres] using hf2)
                    · exact ⟨hres, f2, by simpa [hans, hres, hidxSucc] using hf2⟩
                have hAnsEqB : ans = B u := by
                  cases hans : ans
                  · cases hBu : B u
                    · rfl
                    · exfalso
                      obtain ⟨v0, hv0Len, hv0Acc⟩ := (hB u).mp hBu
                      have hv0Le : v0.length ≤ Wmax := hv0Len ▸ hWBound u hu
                      let prefixZ := List.replicate ((Q - (rem' + 1)) * Wmax) false
                      let slotZ := v0 ++ List.replicate (Wmax - v0.length) false
                      let zStar := prefixZ ++ slotZ ++ List.replicate (zLen - ((Q - (rem' + 1)) * Wmax + Wmax)) false
                      have hSlotBound : (Q - (rem' + 1)) * Wmax + Wmax ≤ zLen := by
                        rw [← hZLenEq]
                        have h1 : (Q - (rem' + 1) + 1) * Wmax ≤ Q * Wmax :=
                          Nat.mul_le_mul_right Wmax (by omega)
                        simpa [Nat.add_mul] using h1
                      have hzStarLen : zStar.length = zLen := by
                        simp only [zStar, prefixZ, slotZ, List.length_append, List.length_replicate]
                        omega
                      have hDropZ : (zStar.drop ((Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length) = v0 := by
                        have hpLen : prefixZ.length = (Q - (rem' + 1)) * Wmax := List.length_replicate
                        let tailZ := List.replicate (zLen - ((Q - (rem' + 1)) * Wmax + Wmax)) false
                        have hzEq : zStar = prefixZ ++ (slotZ ++ tailZ) := by
                          simp [zStar, tailZ, List.append_assoc]
                        rw [hzEq, ← hpLen, List.drop_left]
                        have hsEq : slotZ ++ tailZ =
                            v0 ++ (List.replicate (Wmax - v0.length) false ++ tailZ) := by
                          simp [slotZ, List.append_assoc]
                        rw [hsEq, ← hv0Len, List.take_left]
                      have hContra := (hAfterCheck zStar hzStarLen).1
                      simp only [hans, Bool.false_eq_true, ↓reduceIte, hDropZ] at hContra
                      rw [hv0Acc] at hContra; exact Bool.noConfusion hContra
                  · have hAcc := (hAfterCheck (List.replicate zLen false) List.length_replicate).1
                    simp only [hans, ↓reduceIte] at hAcc
                    have hWitLen : ((y.drop (Q + (Q - (rem' + 1)) * Wmax)).take (polyBound wc wd u.length)).length =
                        polyBound wc wd u.length := by
                      rw [List.length_take, List.length_drop, hy]
                      have hwle := hWBound u hu
                      have hmul : (Q - (rem' + 1)) * Wmax + Wmax ≤ Q * Wmax := by
                        have h1 : (Q - (rem' + 1) + 1) * Wmax ≤ Q * Wmax :=
                          Nat.mul_le_mul_right Wmax (by omega)
                        simpa [Nat.add_mul] using h1
                      omega
                    exact ((hB u).mpr ⟨_, hWitLen, hAcc⟩).symm
                rw [← hAnsEqB]
                exact ih (if ans then sT else sF) (by omega) (fun z hz => (hAfterCheck z hz).2)
              · obtain ⟨f, hf⟩ := hex (List.replicate zLen false) List.length_replicate
                have hs := hstO (List.replicate zLen false); rw [hraw] at hs
                have huRaw : ¬ (decodeWord (k / 2).unpair.1).length ≤ Lmax := hu
                simp only [hmod, ↓reduceIte, huRaw, decodeMAction_encodeHaltAction] at hs
                cases f <;> simp [HaltsWith, hs] at hf
    have hInit : ∀ z : Word, z.length = zLen →
        ∃ f, HaltsWith MS.toPolyMachine A x (y ++ z) f (delta2Outer 0 PP.initState) true := by
      intro z hz
      have hH := haltsWith_of_execSteps_fst_true MS.toPolyMachine A x (y ++ z) _ 0 (hallZ z hz)
      have hst0 : MS.toPolyMachine.step x (y ++ z) 0 = .silent (delta2Outer 0 PP.initState) := by
        simp [OracleProgram.toPolyMachine, MS, hcSpec, delta2StepFn]
      cases hsb : MS.toPolyMachine.stepBound x.length with
      | zero => rw [hsb] at hH; simp [HaltsWith, hst0] at hH
      | succ f' => rw [hsb] at hH; simp only [HaltsWith, hst0] at hH; exact ⟨f', hH⟩
    have hRes := hBwd Q PP.initState le_rfl (by simpa [Nat.sub_self] using hInit)
    exact hRes

/-- **Relativizing Inclusion:** `NP^A ⊆ Σ_2^{P,A}` for every oracle `A`. -/
theorem inNPA_subset_inSigma2PA {A : Oracle} {L : Word → Prop} (h : InNPA A L) :
    InSigma2PA A L :=
  inDelta2PA_subset_inSigma2PA (inNPA_subset_inDelta2PA h)

/-- **Relativizing Inclusion:** `co-NP^A ⊆ Π_2^{P,A}` for every oracle `A`. -/
theorem inCoNPA_subset_inPi2PA {A : Oracle} {L : Word → Prop} (h : InCoNPA A L) :
    InPi2PA A L :=
  (inPi2PA_iff_compl_inSigma2PA A L).mpr (inNPA_subset_inSigma2PA ((inCoNPA_iff_compl_inNPA A L).mp h))

private def s2ExpSub (yi zi pRem pSt : ℕ) : ℕ :=
  4 + 2 * Nat.pair (Nat.pair yi zi) (Nat.pair pRem pSt)

private noncomputable def s2ExpStepFn (P : OracleProgram) (yc yd zc zd : ℕ)
    (t : Word × Word × ℕ) : ℕ :=
  let x := t.1
  let st := t.2.2
  let yLen := polyBound yc yd x.length
  let zLen := polyBound zc zd x.length
  match st with
  | 0 => encodeSilentAction (delta2Outer 0 0)
  | 1 => encodeHaltAction false
  | 2 => encodeHaltAction true
  | s + 3 =>
    let pay := s / 2
    if s % 2 = 0 then
      let yi := pay.unpair.1
      let zi := pay.unpair.2
      if 2 ^ yLen ≤ yi then encodeHaltAction false
      else if 2 ^ zLen ≤ zi then encodeHaltAction true
      else encodeSilentAction (s2ExpSub yi zi (P.polyStepBound x.length) P.initState)
    else
      let yi := pay.unpair.1.unpair.1
      let zi := pay.unpair.1.unpair.2
      let pRem := pay.unpair.2.unpair.1
      let pSt := pay.unpair.2.unpair.2
      let auxW := wordOfNat yLen yi ++ wordOfNat zLen zi
      let raw := evalTotal P.actionCode (Nat.pair (Nat.pair (encodeWord x) (encodeWord auxW)) pSt)
      simInnerAction raw (P.polyMaxQueryLen x.length) pRem
        (fun r' s' => s2ExpSub yi zi r' s') (delta2Outer (yi + 1) 0) (delta2Outer yi (zi + 1))

private theorem computable_s2ExpStepFn (P : OracleProgram) (hP : P.IsTotal) (yc yd zc zd : ℕ) :
    Computable (s2ExpStepFn P yc yd zc zd) := by
  let fx : Word × Word × ℕ → Word := fun t => t.1
  let fst : Word × Word × ℕ → ℕ := fun t => t.2.2
  have hx : Computable fx := Computable.fst
  have hst : Computable fst := Computable.snd.comp Computable.snd
  have hxlen := Primrec.list_length.to_comp.comp hx
  have hyLen := (primrec_polyBound yc yd).to_comp.comp hxlen
  have hzLen := (primrec_polyBound zc zd).to_comp.comp hxlen
  have h2y := primrec₂_pow.to_comp.comp (Computable.const 2) hyLen
  have h2z := primrec₂_pow.to_comp.comp (Computable.const 2) hzLen
  have hsb := (primrec_polyBound P.stepCoeff P.stepDeg).to_comp.comp hxlen
  have hml := (primrec_polyBound P.lenCoeff P.lenDeg).to_comp.comp hxlen
  have hs3 := Primrec.nat_sub.to_comp.comp hst (Computable.const 3)
  have hPay := Primrec.nat_div.to_comp.comp hs3 (Computable.const 2)
  have hMod := Primrec.nat_mod.to_comp.comp hs3 (Computable.const 2)
  have hP1 := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hPay)
  have hP2 := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hPay)
  have hSubInit := primrec_encodeSilentAction.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Computable.const 4)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (primrec₂_natPair.to_comp.comp hP1 hP2)
          (primrec₂_natPair.to_comp.comp hsb (Computable.const P.initState)))))
  have hLoop := computable_ite_le h2y hP1 (Computable.const (encodeHaltAction false))
    (computable_ite_le h2z hP2 (Computable.const (encodeHaltAction true)) hSubInit)
  have hYi := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP1)
  have hZi := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP1)
  have hPRem := Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hPSt := Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp hP2)
  have hAuxW := Primrec.list_append.to_comp.comp
    (primrec₂_wordOfNat.to_comp.comp hyLen hYi) (primrec₂_wordOfNat.to_comp.comp hzLen hZi)
  have hRaw := (computable_evalTotal_of_isTotal hP).comp
    (primrec₂_natPair.to_comp.comp
      (primrec₂_natPair.to_comp.comp (primrec_encodeWord.to_comp.comp hx)
        (primrec_encodeWord.to_comp.comp hAuxW)) hPSt)
  have hOnF := Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (primrec₂_natPair.to_comp.comp (Primrec.succ.to_comp.comp hYi) (Computable.const 0)))
  have hOnT := Primrec.nat_add.to_comp.comp (Computable.const 3)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (primrec₂_natPair.to_comp.comp hYi (Primrec.succ.to_comp.comp hZi)))
  let fEnc : (Word × Word × ℕ) → ℕ → ℕ → ℕ := fun t r' s' =>
    s2ExpSub ((fst t - 3) / 2).unpair.1.unpair.1 ((fst t - 3) / 2).unpair.1.unpair.2 r' s'
  have hEnc : Computable (fun q : (Word × Word × ℕ) × ℕ × ℕ => fEnc q.1 q.2.1 q.2.2) :=
    (Primrec.nat_add.to_comp.comp (Computable.const 4)
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (primrec₂_natPair.to_comp.comp (hP1.comp Computable.fst)
          (primrec₂_natPair.to_comp.comp
            (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))))).of_eq
      fun q => by simp [fEnc, s2ExpSub, fst]
  have hInner := computable_simInnerAction (fEnc := fEnc) hRaw hml hPRem hOnF hOnT hEnc
  have hGe3 := computable_ite_eq hMod (Computable.const 0) hLoop hInner
  have hAll := computable_ite_eq hst (Computable.const 0)
    (Computable.const (encodeSilentAction (delta2Outer 0 0)))
    (computable_ite_eq hst (Computable.const 1) (Computable.const (encodeHaltAction false))
      (computable_ite_eq hst (Computable.const 2) (Computable.const (encodeHaltAction true)) hGe3))
  refine hAll.of_eq fun t => ?_
  unfold s2ExpStepFn
  cases hstval : t.2.2 with
  | zero => simp [fst, hstval]
  | succ s1 =>
    cases s1 with
    | zero => simp [fst, hstval]
    | succ s2 =>
      cases s2 with
      | zero => simp [fst, hstval]
      | succ s3 =>
        have hsub : s3 + 3 - 3 = s3 := by omega
        simp only [fst, fx, hstval, Nat.add_eq_zero_iff, and_false, ↓reduceIte,
          Nat.reduceEqDiff, hsub]
        by_cases hm : s3 % 2 = 0
        · simp only [hm, ↓reduceIte]; rfl
        · simp only [hm, ↓reduceIte]
          apply congrArg (fun (g : ℕ → ℕ → ℕ) => simInnerAction _ _ _ g _ _)
          funext r' s'; simp [fEnc, fst, hstval, hsub]

/-- **Relativizing Inclusion:** `Σ_2^{P,A} ⊆ EXP^A` for every oracle `A`. -/
theorem inSigma2PA_subset_inEXPA {A : Oracle} {L : Word → Prop} (h : InSigma2PA A L) :
    InEXPA A L := by
  obtain ⟨P, yc, yd, zc, zd, hP, hL⟩ := h
  have hComp := computable_of_triple (computable_s2ExpStepFn P hP yc yd zc zd)
  obtain ⟨c, hcTot, hcSpec⟩ := exists_total_code_of_computable hComp
  let eC := yc + zc + P.stepCoeff + 5
  let eD := max yd (max zd P.stepDeg)
  let ME : OracleProgram :=
    { stepCoeff := eC, stepDeg := eD, lenCoeff := P.lenCoeff, lenDeg := P.lenDeg,
      initState := 0, actionCode := c }
  refine ⟨ME, hcTot, fun x => ?_⟩
  let yLen := polyBound yc yd x.length
  let zLen := polyBound zc zd x.length
  let pS := P.polyStepBound x.length
  have hLenLe : P.polyMaxQueryLen x.length ≤ ME.toExpMachine.maxQueryLen x.length :=
    nat_le_two_pow _
  have hStepSub : ∀ yi zi pRem pSt,
      ME.toExpMachine.step x [] (s2ExpSub yi zi pRem pSt) =
        decodeMAction (simInnerAction
          (evalTotal P.actionCode
            (Nat.pair (Nat.pair (encodeWord x)
              (encodeWord (wordOfNat yLen yi ++ wordOfNat zLen zi))) pSt))
          (P.polyMaxQueryLen x.length) pRem (fun r' s' => s2ExpSub yi zi r' s')
          (delta2Outer (yi + 1) 0) (delta2Outer yi (zi + 1))) := by
    intro yi zi pRem pSt
    have hst : s2ExpSub yi zi pRem pSt =
        (2 * Nat.pair (Nat.pair yi zi) (Nat.pair pRem pSt) + 1) + 3 := by unfold s2ExpSub; omega
    simp only [OracleProgram.toExpMachine, ME, hcSpec]
    rw [hst]
    simp only [Nat.unpair_pair, decodeWord_encodeWord, s2ExpStepFn]
    have hm1 : (2 * Nat.pair (Nat.pair yi zi) (Nat.pair pRem pSt) + 1) % 2 = 1 := by omega
    have hd1 : (2 * Nat.pair (Nat.pair yi zi) (Nat.pair pRem pSt) + 1) / 2 =
        Nat.pair (Nat.pair yi zi) (Nat.pair pRem pSt) := by omega
    simp [hm1, hd1, yLen, zLen]
  have hStepLoop : ∀ yi zi,
      ME.toExpMachine.step x [] (delta2Outer yi zi) =
        if 2 ^ yLen ≤ yi then .halt false
        else if 2 ^ zLen ≤ zi then .halt true
        else .silent (s2ExpSub yi zi pS P.initState) := by
    intro yi zi
    have hst : delta2Outer yi zi = (2 * Nat.pair yi zi) + 3 := by unfold delta2Outer; omega
    simp only [OracleProgram.toExpMachine, ME, hcSpec]
    rw [hst]
    simp only [Nat.unpair_pair, decodeWord_encodeWord, s2ExpStepFn, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by omega : 0 < 2)]
    split_ifs <;> simp [pS]
  classical
  let zAll (yi zi : ℕ) : Bool :=
    decide (∀ j, zi ≤ j → j < 2 ^ zLen →
      runMachine P.toPolyMachine A x (wordOfNat yLen yi ++ wordOfNat zLen j) = true)
  let yAny (yi : ℕ) : Bool :=
    decide (∃ i, yi ≤ i ∧ i < 2 ^ yLen ∧ zAll i 0 = true)
  have hYInd : ∀ dy, dy ≤ 2 ^ yLen →
      HaltsWith ME.toExpMachine A x [] (dy * (2 ^ zLen * (pS + 2) + 1) + 1)
        (delta2Outer (2 ^ yLen - dy) 0) (yAny (2 ^ yLen - dy)) := by
    intro dy
    induction dy with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
      have hY0 : yAny (2 ^ yLen) = false := by simp [yAny]; omega
      rw [hY0]
      exact haltsWith_mono _ _ _ _ (f₁ := 0) (by simp [HaltsWith, hStepLoop]) (by omega)
    | succ dy' ih =>
      intro hdy
      set yi := 2 ^ yLen - (dy' + 1)
      have hyiLt : yi < 2 ^ yLen := by omega
      have hyiSucc : yi + 1 = 2 ^ yLen - dy' := by omega
      have hNextY := ih (by omega)
      rw [← hyiSucc] at hNextY
      have hZInd : ∀ dz, dz ≤ 2 ^ zLen →
          HaltsWith ME.toExpMachine A x []
            (dz * (pS + 2) + 1 + (dy' * (2 ^ zLen * (pS + 2) + 1) + 1))
            (delta2Outer yi (2 ^ zLen - dz))
            (zAll yi (2 ^ zLen - dz) || yAny (yi + 1)) := by
        intro dz
        induction dz with
        | zero =>
          intro _
          simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
          have hZ0 : zAll yi (2 ^ zLen) = true := by simp [zAll]; omega
          rw [hZ0, Bool.true_or]
          have hst : ME.toExpMachine.step x [] (delta2Outer yi (2 ^ zLen)) = .halt true := by
            rw [hStepLoop]; simp [Nat.not_le_of_lt hyiLt]
          exact haltsWith_mono _ _ _ _ (f₁ := 0) (by simp [HaltsWith, hst]) (by omega)
        | succ dz' ihz =>
          intro hdz
          set zi := 2 ^ zLen - (dz' + 1)
          have hziLt : zi < 2 ^ zLen := by omega
          have hziSucc : zi + 1 = 2 ^ zLen - dz' := by omega
          have hfuel : (dz' + 1) * (pS + 2) + 1 + (dy' * (2 ^ zLen * (pS + 2) + 1) + 1) =
              ((pS + 1 + (dz' * (pS + 2) + 1 + (dy' * (2 ^ zLen * (pS + 2) + 1) + 1)))) + 1 := by ring
          rw [hfuel]
          have hStepCur : ME.toExpMachine.step x [] (delta2Outer yi zi) =
              .silent (s2ExpSub yi zi pS P.initState) := by
            rw [hStepLoop]; simp [Nat.not_le_of_lt hyiLt, Nat.not_le_of_lt hziLt]
          have hGoal : HaltsWith ME.toExpMachine A x []
              (pS + 1 + (dz' * (pS + 2) + 1 + (dy' * (2 ^ zLen * (pS + 2) + 1) + 1)))
              (s2ExpSub yi zi pS P.initState) (zAll yi zi || yAny (yi + 1)) →
              HaltsWith ME.toExpMachine A x []
                ((pS + 1 + (dz' * (pS + 2) + 1 + (dy' * (2 ^ zLen * (pS + 2) + 1) + 1))) + 1)
                (delta2Outer yi zi) (zAll yi zi || yAny (yi + 1)) := by
            intro hsub
            simp only [HaltsWith, hStepCur]
            exact hsub
          apply hGoal
          refine haltsWith_simInnerAction ME.toExpMachine P A x [] x
            (wordOfNat yLen yi ++ wordOfNat zLen zi) (fun r' s' => s2ExpSub yi zi r' s')
            (delta2Outer (yi + 1) 0) (delta2Outer yi (zi + 1)) hLenLe (hStepSub yi zi)
            pS P.initState _ _ ?_
          cases hrun : (execSteps P.toPolyMachine A x (wordOfNat yLen yi ++ wordOfNat zLen zi)
              pS P.initState).1
          · have hrun' : runMachine P.toPolyMachine A x (wordOfNat yLen yi ++ wordOfNat zLen zi) = false := hrun
            have hZf : zAll yi zi = false := by
              simp only [zAll, decide_eq_false_iff_not, not_forall]
              exact ⟨zi, le_rfl, hziLt, by simp [hrun']⟩
            rw [hZf, Bool.false_or]
            exact haltsWith_mono _ _ _ _ hNextY (by omega)
          · have hrun' : runMachine P.toPolyMachine A x (wordOfNat yLen yi ++ wordOfNat zLen zi) = true := hrun
            have hZeq : zAll yi zi = zAll yi (zi + 1) := by
              apply Bool.eq_iff_iff.mpr
              simp only [zAll, decide_eq_true_eq]
              constructor
              · intro hall j hj1 hj2; exact hall j (by omega) hj2
              · intro hall j hj1 hj2
                by_cases heq : j = zi
                · subst heq; exact hrun'
                · exact hall j (by omega) hj2
            rw [hZeq, hziSucc]
            exact ihz (by omega)
      have hFullZ := hZInd (2 ^ zLen) le_rfl
      simp only [Nat.sub_self] at hFullZ
      have hOrEq : (zAll yi 0 || yAny (yi + 1)) = yAny yi := by
        apply Bool.eq_iff_iff.mpr
        simp only [yAny, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (hz0 | ⟨i, hi1, hi2, hzi⟩)
          · exact ⟨yi, le_rfl, hyiLt, hz0⟩
          · exact ⟨i, by omega, hi2, hzi⟩
        · rintro ⟨i, hi1, hi2, hzi⟩
          by_cases heq : i = yi
          · subst heq; exact Or.inl hzi
          · exact Or.inr ⟨i, by omega, hi2, hzi⟩
      rw [hOrEq] at hFullZ
      have hFuelEq : 2 ^ zLen * (pS + 2) + 1 + (dy' * (2 ^ zLen * (pS + 2) + 1) + 1) =
          (dy' + 1) * (2 ^ zLen * (pS + 2) + 1) + 1 := by ring
      rw [hFuelEq] at hFullZ
      exact hFullZ
  have hMain := hYInd (2 ^ yLen) le_rfl
  simp only [Nat.sub_self] at hMain
  have hBudget : 2 ^ yLen * (2 ^ zLen * (pS + 2) + 1) + 2 ≤ ME.toExpMachine.stepBound x.length := by
    have hExpLe : yLen + zLen + (pS + 4) ≤ ME.polyStepBound x.length := by
      have h1 : yLen ≤ polyBound yc eD x.length :=
        Nat.mul_le_mul_left yc (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      have h2 : zLen ≤ polyBound zc eD x.length :=
        Nat.mul_le_mul_left zc (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))
      have h3 : pS ≤ polyBound P.stepCoeff eD x.length :=
        Nat.mul_le_mul_left P.stepCoeff (Nat.pow_le_pow_right (Nat.succ_pos _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))
      have h4 : 4 ≤ 5 * (x.length + 1) ^ eD := by
        have := Nat.one_le_pow eD (x.length + 1) (Nat.succ_pos _); omega
      change yLen + zLen + (pS + 4) ≤ (yc + zc + P.stepCoeff + 5) * (x.length + 1) ^ eD
      unfold polyBound at h1 h2 h3
      nlinarith
    have hPow : 2 ^ yLen * (2 ^ zLen * (pS + 2) + 1) + 2 ≤ 2 ^ (yLen + zLen + (pS + 4)) := by
      have hp : pS + 2 ≤ 2 ^ (pS + 2) := nat_le_two_pow _
      have h1 : 1 ≤ 2 ^ yLen := Nat.one_le_pow _ 2 (by omega)
      have h2 : 1 ≤ 2 ^ zLen := Nat.one_le_pow _ 2 (by omega)
      have h3 : 1 ≤ 2 ^ (pS + 2) := Nat.one_le_pow _ 2 (by omega)
      have hinner : 2 ^ zLen * (pS + 2) + 1 ≤ 2 * (2 ^ zLen * 2 ^ (pS + 2)) := by
        have ha : 2 ^ zLen * (pS + 2) ≤ 2 ^ zLen * 2 ^ (pS + 2) := Nat.mul_le_mul_left _ hp
        have hb : 1 ≤ 2 ^ zLen * 2 ^ (pS + 2) := Nat.mul_pos h2 h3
        omega
      have houter : 2 ^ yLen * (2 ^ zLen * (pS + 2) + 1) ≤
          2 * (2 ^ yLen * (2 ^ zLen * 2 ^ (pS + 2))) := by
        have hm := Nat.mul_le_mul_left (2 ^ yLen) hinner
        linarith
      have hprod : 1 ≤ 2 ^ yLen * (2 ^ zLen * 2 ^ (pS + 2)) :=
        Nat.mul_pos h1 (Nat.mul_pos h2 h3)
      rw [Nat.pow_add, Nat.pow_add, show pS + 4 = (pS + 2) + 2 from rfl, Nat.pow_add]
      have hmul4 : 2 ^ yLen * 2 ^ zLen * (2 ^ (pS + 2) * 2 ^ 2) =
          4 * (2 ^ yLen * (2 ^ zLen * 2 ^ (pS + 2))) := by ring
      rw [hmul4]
      omega
    exact Nat.le_trans hPow (Nat.pow_le_pow_right (by omega) hExpLe)
  have hH0 : HaltsWith ME.toExpMachine A x [] (2 ^ yLen * (2 ^ zLen * (pS + 2) + 1) + 2) 0 (yAny 0) := by
    change HaltsWith ME.toExpMachine A x [] ((2 ^ yLen * (2 ^ zLen * (pS + 2) + 1) + 1) + 1) 0 (yAny 0)
    simp only [HaltsWith]
    have hst0 : ME.toExpMachine.step x [] 0 = .silent (delta2Outer 0 0) := by
      simp [OracleProgram.toExpMachine, ME, hcSpec, s2ExpStepFn]
    rw [hst0]; exact hMain
  have hRun : runMachine ME.toExpMachine A x [] = yAny 0 :=
    execSteps_fst_of_haltsWith _ _ _ _ _ _ _ (haltsWith_mono _ _ _ _ hH0 hBudget)
  rw [hRun, hL x]
  simp only [yAny, zAll, Nat.zero_le, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hall⟩
    have hylt : natOfWord y < 2 ^ yLen := by
      rw [show yLen = y.length from hy.symm]; exact natOfWord_lt y
    refine ⟨natOfWord y, hylt, fun j _ _ => ?_⟩
    have hyw : wordOfNat yLen (natOfWord y) = y := by
      change wordOfNat (polyBound yc yd x.length) (natOfWord y) = y
      rw [← hy]; exact wordOfNat_natOfWord y
    rw [hyw]
    exact hall (wordOfNat zLen j) (wordOfNat_length zLen j)
  · rintro ⟨i, hi, hall⟩
    refine ⟨wordOfNat yLen i, wordOfNat_length yLen i, fun z hz => ?_⟩
    have hzlt : natOfWord z < 2 ^ zLen := by
      rw [show zLen = z.length from hz.symm]; exact natOfWord_lt z
    have hzw : wordOfNat zLen (natOfWord z) = z := by
      change wordOfNat (polyBound zc zd x.length) (natOfWord z) = z
      rw [← hz]; exact wordOfNat_natOfWord z
    rw [← hzw]
    exact hall (natOfWord z) trivial hzlt

/-- **Relativizing Inclusion:** `Π_2^{P,A} ⊆ EXP^A` for every oracle `A`. -/
theorem inPi2PA_subset_inEXPA {A : Oracle} {L : Word → Prop} (h : InPi2PA A L) :
    InEXPA A L := by
  have h1 : InEXPA A (fun x => ¬ L x) :=
    inSigma2PA_subset_inEXPA ((inPi2PA_iff_compl_inSigma2PA A L).mp h)
  have h2 : InEXPA A (fun x => ¬ ¬ L x) := inEXPA_compl h1
  obtain ⟨P, hP, hEq⟩ := h2
  exact ⟨P, hP, fun x => by simpa using hEq x⟩

end PNP.Heller86
