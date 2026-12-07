/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivalued NP Functions, NPSV-Selectivity, and Tournament Domination (HNOS 1996)

This module lays the complexity-theoretic and combinatorial foundation for the collapse theorem of
Lane A. Hemaspaandra, Ashish V. Naik, Mitsunori Ogiwara, and Alan L. Selman,
*"P-Selective Sets and Reducing Search to Decision vs. Self-Reducibility"*,
*Journal of Computer and System Sciences* **53**(2):194–209 (1996),
`doi:10.1006/jcss.1996.0061` (preliminary version: A. V. Naik, M. Ogiwara, and A. L. Selman,
*8th IEEE Structure in Complexity Theory Conference (SCT '93)*, pp. 52–64,
`doi:10.1109/sct.1993.336541`).

## Main Components

1. **Words, self-delimiting pairing, list encoding, padding, and order (Section 1).** Binary
   words `Word`, self-delimiting pairs `pairWord` with total projections `fstWord`/`sndWord`,
   right-nested list encodings `encodeList` with indexed projection `nthWord`, fixed-width
   reversible padding `padWord`/`unpadWord`, a total antisymmetric word order `wordLe` with
   commutative pair sorting `sortPair`, and explicit monotone polynomial bounds `PolyBound`.
2. **Concrete clocked word programs (Section 2).** A Cobham-style word-transducer algebra
   `WordProg` with functional semantics `WordProg.eval`, explicit step count `WordProg.cost`,
   output-length bound `WordProg.eval_length_le_cost`, and universal polynomial clock theorem
   `WordProg.exists_clock`.
3. **Derived word programs (Section 3).** Boolean connectives, unary arithmetic (`onesProg`,
   `zerosProg`, `mulLenProg`, `powLenProg`, `polyLenProg`), length comparisons (`lenLeProg`,
   `lenEqProg`, `lenLtProg`), reversible padding (`padProg`, `unpadProg`), list indexing
   (`nthProg`), bounded existential/universal index loops (`anyIdxProg`, `allIdxProg`), and
   pair sorting (`wordLeProg`, `sortPairProg`).
4. **Polynomial hierarchy and advice classes (Section 4).** Concrete definitions of `InP`,
   `InNP`, `InCoNP`, `InNPPoly`, `InSigmaP k`, `InPiP k`, and `InPH`, with complement duality
   and explicit two-block characterizations of `InSigmaP 2` and `InPiP 2`.
5. **Multivalued functions and `NPSV`-selectivity (Section 5).** `InNPMV`, `InNPSV`,
   `Refines` (`g ⊆_c f`), `InNPSVSelective`, `InPSelective`, the two-line proof that
   `NPMV ⊆_c NPSV` makes every `NP` language `NPSV`-selective
   (`hnos96_npmv_refines_npsv_implies_all_np_npsv_selective`), and symmetry normalization
   (`npsv_selector_symmetrize`).
6. **Finite tournament dominating-set lemma (Section 6).** Double-counting plus strong induction
   on cardinality proves that every finite set `S` under a symmetric total choice function admits
   a dominating subset `D ⊆ S` of size at most `Nat.log 2 S.card + 1`
   (`tournament_exists_log_dominating_set`), yielding `|D| ≤ m + 1` on any slice `S ⊆ {0, 1}^m`
   (`tournament_word_slice_dominating_set`).

## Scope Notes

- **Machine model.** All complexity classes (`InP`, `InNP`, `InCoNP`, `InNPPoly`, `InSigmaP`,
  `InPiP`, `InNPMV`, `InNPSV`, `InPSelective`) are defined over the concrete clocked word-program
  algebra `WordProg`. Every program in the algebra runs in polynomial time
  (`WordProg.exists_clock`). The classical equivalence between Cobham's bounded-recursion algebra
  and polynomial-time multitape Turing machines is not mechanized here, so all inclusions hold
  for the classes of this syntactic polynomial-time system.
- **Symmetry of selectors.** An arbitrary `NPSV`-selector `g(x, y)` need not satisfy
  `g(x, y) = g(y, x)`. `npsv_selector_symmetrize` normalizes any `NPSV`-selector into a
  symmetric one by sorting its two input words under the `WordProg`-computable linear order
  `wordLe`, so that the finite tournament double-counting lemma applies without loss of
  generality.
-/

set_option autoImplicit false

namespace PNP.HNOS96

/-! ## Section 1: Words, Pairing, Encoding, Padding, Order, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Complementing twice returns the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- Decodes the truth value of a word by reading its leading bit (`false` on the empty word). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of any singleton word. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Decodes an optional word output: a leading `true` signals `some tail`; otherwise `none`. -/
def decodeOption : Word → Option Word
  | true :: rest => some rest
  | _ => none

/-- `decodeOption` returns `some w` on `true :: w`. -/
@[simp] theorem decodeOption_cons_true (w : Word) : decodeOption (true :: w) = some w := rfl

/-- `decodeOption` returns `none` on the empty word. -/
@[simp] theorem decodeOption_nil : decodeOption [] = none := rfl

/-- `decodeOption` returns `none` on a word starting with `false`. -/
@[simp] theorem decodeOption_cons_false (w : Word) : decodeOption (false :: w) = none := rfl

/-- `decodeOption z = some w` holds exactly when `z = true :: w`. -/
theorem decodeOption_eq_some_iff (z w : Word) :
    decodeOption z = some w ↔ z = true :: w := by
  cases z with
  | nil => simp [decodeOption]
  | cons b rest =>
    cases b <;> simp [decodeOption]

/-- The unary word `1^n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- A unary word is accepted exactly when it is nonempty. -/
@[simp] theorem wordToBool_unary (n : Nat) : wordToBool (unary n) = decide (0 < n) := by
  cases n with
  | zero => rfl
  | succ n => simp [unary, List.replicate_succ, wordToBool]

/-- Self-delimiting pairing: `pairWord a b = 1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- The number of leading `true` bits of a word. -/
def leadOnes (z : Word) : Nat := (z.takeWhile (fun b => b)).length

/-- First projection of `pairWord` (total on all words). -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection of `pairWord` (total on all words). -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- The length of a pair is `2 * |a| + 1 + |b|`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, unary_length, List.length_cons]
  omega

/-- The unary length header of a pair is read back exactly. -/
theorem leadOnes_header (n : Nat) (r : Word) : leadOnes (unary n ++ false :: r) = n := by
  induction n with
  | zero => simp [leadOnes, unary]
  | succ n ih =>
    simp only [leadOnes, unary, List.replicate_succ, List.cons_append, List.takeWhile_cons,
      ite_true, List.length_cons] at ih ⊢
    omega

/-- Dropping the unary header and its delimiter exposes the payload. -/
theorem drop_header (n : Nat) (r : Word) : (unary n ++ false :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp [unary]
  | succ n ih => simpa [unary, List.replicate_succ] using ih

/-- `fstWord (pairWord a b) = a`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_header, drop_header]
  simp

/-- `sndWord (pairWord a b) = b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_header]
  have h : 2 * a.length + 1 = (a.length + 1) + a.length := by omega
  rw [h, ← List.drop_drop, drop_header]
  simp

/-- The first projection never exceeds the length of its argument. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  simp only [fstWord, List.length_take, List.length_drop]
  omega

/-- The second projection never exceeds the length of its argument. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  simp only [sndWord, List.length_drop]
  omega

/-- Right-nested pairing encoding of a finite list of words. -/
def encodeList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeList ws)

/-- Iterated `sndWord` followed by `fstWord`, extracting the `j`-th component of an encoded list. -/
def nthWord : Word → Nat → Word
  | z, 0 => fstWord z
  | z, j + 1 => nthWord (sndWord z) j

/-- `nthWord` extracts the `j`-th element of an `encodeList`. -/
theorem nthWord_encodeList : ∀ (ws : List Word) (j : Nat) (hj : j < ws.length),
    nthWord (encodeList ws) j = ws[j]
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | w :: _, 0, _ => by simp [nthWord, encodeList]
  | _ :: ws, j + 1, hj => by
    simp only [nthWord, encodeList, sndWord_pairWord, List.getElem_cons_succ]
    exact nthWord_encodeList ws j (Nat.lt_of_succ_lt_succ hj)

/-- Length bound on `encodeList`: if every element has length at most `B`, then the encoded list
has length at most `ws.length * (2 * B + 1)`. -/
theorem encodeList_length_le (ws : List Word) (B : Nat) (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeList ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [encodeList]
  | cons w ws ih =>
    have hw : w.length ≤ B := hB w (List.mem_cons_self ..)
    have hws : (encodeList ws).length ≤ ws.length * (2 * B + 1) :=
      ih (fun u hu => hB u (List.mem_cons_of_mem w hu))
    simp only [encodeList, pairWord_length, List.length_cons]
    calc 2 * w.length + 1 + (encodeList ws).length
        ≤ 2 * B + 1 + ws.length * (2 * B + 1) := by omega
      _ = (ws.length + 1) * (2 * B + 1) := by ring

/-- Fixed-width reversible padding: encodes any word `w` of length at most `m` as the
`(m + 1)`-bit word `0^{m - |w|} 1 w`. -/
def padWord (m : Nat) (w : Word) : Word :=
  List.replicate (m - w.length) false ++ (true :: w)

/-- Reverses `padWord` by stripping leading `false` bits and the first `true` delimiter. -/
def unpadWord : Word → Word
  | [] => []
  | true :: bs => bs
  | false :: bs => unpadWord bs

/-- `padWord m w` has length exactly `m + 1` whenever `|w| ≤ m`. -/
theorem padWord_length {m : Nat} {w : Word} (hw : w.length ≤ m) :
    (padWord m w).length = m + 1 := by
  simp only [padWord, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- `unpadWord` inverts `padWord` for all `m` and `w`. -/
@[simp] theorem unpadWord_padWord (m : Nat) (w : Word) : unpadWord (padWord m w) = w := by
  unfold padWord
  induction (m - w.length) with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, unpadWord] using ih

/-- `unpadWord` never increases word length. -/
theorem unpadWord_length_le : ∀ z : Word, (unpadWord z).length ≤ z.length
  | [] => Nat.le_refl 0
  | true :: bs => by simp [unpadWord]
  | false :: bs => by
    have ih := unpadWord_length_le bs
    simp only [unpadWord, List.length_cons]
    omega

/-- Lexicographic order on equal-length words (`false < true`). -/
def lexLeEq : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then lexLeEq as bs else !a

/-- Total antisymmetric linear order on binary words (length-lexicographic: shorter first, then
lexicographic with `false < true`). -/
def wordLe (a b : Word) : Bool :=
  if a.length < b.length then true
  else if b.length < a.length then false
  else lexLeEq a b

/-- `lexLeEq` is reflexive. -/
theorem lexLeEq_refl : ∀ a : Word, lexLeEq a a = true
  | [] => rfl
  | _ :: as => by simp [lexLeEq, lexLeEq_refl as]

/-- `lexLeEq` is total on equal-length words. -/
theorem lexLeEq_total : ∀ a b : Word, a.length = b.length →
    lexLeEq a b = true ∨ lexLeEq b a = true
  | [], [], _ => Or.inl rfl
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    cases a <;> cases b
    · simpa [lexLeEq] using lexLeEq_total as bs hlen'
    · exact Or.inl (by simp [lexLeEq])
    · exact Or.inr (by simp [lexLeEq])
    · simpa [lexLeEq] using lexLeEq_total as bs hlen'

/-- `lexLeEq` is antisymmetric on equal-length words. -/
theorem lexLeEq_antisymm : ∀ a b : Word, a.length = b.length →
    lexLeEq a b = true → lexLeEq b a = true → a = b
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, hlen, hab, hba => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    cases a <;> cases b
    · exact congrArg (List.cons false) (lexLeEq_antisymm as bs hlen'
        (by simpa [lexLeEq] using hab) (by simpa [lexLeEq] using hba))
    · simp [lexLeEq] at hba
    · simp [lexLeEq] at hab
    · exact congrArg (List.cons true) (lexLeEq_antisymm as bs hlen'
        (by simpa [lexLeEq] using hab) (by simpa [lexLeEq] using hba))

/-- `wordLe` is reflexive. -/
theorem wordLe_refl (a : Word) : wordLe a a = true := by
  simp [wordLe, lexLeEq_refl]

/-- `wordLe` is total. -/
theorem wordLe_total (a b : Word) : wordLe a b = true ∨ wordLe b a = true := by
  unfold wordLe
  by_cases h1 : a.length < b.length
  · exact Or.inl (by simp [h1])
  · by_cases h2 : b.length < a.length
    · exact Or.inr (by simp [h2])
    · have hlen : a.length = b.length := by omega
      simp only [h1, h2, ↓reduceIte]
      exact lexLeEq_total a b hlen

/-- `wordLe` is antisymmetric. -/
theorem wordLe_antisymm {a b : Word} (hab : wordLe a b = true) (hba : wordLe b a = true) :
    a = b := by
  unfold wordLe at hab hba
  by_cases h1 : a.length < b.length
  · have h2 : ¬ b.length < a.length := by omega
    simp [h1, h2] at hba
  · by_cases h2 : b.length < a.length
    · simp [h1, h2] at hab
    · have hlen : a.length = b.length := by omega
      simp only [h1, h2, ↓reduceIte] at hab hba
      exact lexLeEq_antisymm a b hlen hab hba

/-- Canonical sorted pairing of two words under `wordLe`. -/
def sortPair (a b : Word) : Word :=
  if wordLe a b then pairWord a b else pairWord b a

/-- `sortPair` is commutative. -/
theorem sortPair_comm (a b : Word) : sortPair a b = sortPair b a := by
  unfold sortPair
  rcases h1 : wordLe a b with _ | _ <;> rcases h2 : wordLe b a with _ | _
  · rcases wordLe_total a b with h | h <;> simp [h1, h2] at h
  · simp
  · simp
  · have heq := wordLe_antisymm h1 h2
    subst heq
    rfl

/-- `sortPair a b` is either `pairWord a b` or `pairWord b a`. -/
theorem sortPair_eq_or (a b : Word) : sortPair a b = pairWord a b ∨ sortPair a b = pairWord b a := by
  unfold sortPair
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Length of `sortPair a b` is at most `2 * max |a| |b| + 1 + max |a| |b|`. -/
theorem sortPair_length_le (a b : Word) :
    (sortPair a b).length ≤ 3 * (a.length + b.length) + 1 := by
  rcases sortPair_eq_or a b with h | h <;> rw [h, pairWord_length] <;> omega

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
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

/-- Every input length is bounded by `PolyBound.lin`. -/
theorem PolyBound.id_le (n : Nat) : n ≤ PolyBound.lin.eval n := by
  simp [PolyBound.eval_lin]

/-- The sum bound dominates the sum of evaluations. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  calc p.coeff * (n + 1) ^ p.deg + q.coeff * (n + 1) ^ q.deg
      ≤ p.coeff * (n + 1) ^ max p.deg q.deg + q.coeff * (n + 1) ^ max p.deg q.deg :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (p.coeff + q.coeff) * (n + 1) ^ max p.deg q.deg := by ring

/-- The product bound evaluates to the product of evaluations. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.eval PolyBound.mul
  simp only [pow_add]
  ring

/-- The composition bound dominates the composition of evaluations. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    calc q.coeff * (n + 1) ^ q.deg + 1 ≤ q.coeff * (n + 1) ^ q.deg + (n + 1) ^ q.deg :=
          Nat.add_le_add_left hpos _
      _ = (q.coeff + 1) * (n + 1) ^ q.deg := by ring
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
        rw [mul_pow, ← pow_mul]
        ring

/-- Sum rule for clock arithmetic. -/
theorem PolyBound.add_le {p q : PolyBound} {a b n : Nat} (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) :
    a + b ≤ (p.add q).eval n :=
  (Nat.add_le_add ha hb).trans (p.eval_add_le q n)

/-- Product rule for clock arithmetic. -/
theorem PolyBound.mul_le {p q : PolyBound} {a b n : Nat} (ha : a ≤ p.eval n) (hb : b ≤ q.eval n) :
    a * b ≤ (p.mul q).eval n := by
  rw [PolyBound.eval_mul]
  exact Nat.mul_le_mul ha hb

/-- Composition rule for clock arithmetic. -/
theorem PolyBound.comp_le {p q : PolyBound} {a n : Nat} (ha : a ≤ q.eval n) :
    p.eval a ≤ (p.comp q).eval n :=
  (p.mono ha).trans (p.eval_comp_le q n)

/-- Any constant is bounded by its constant clock. -/
theorem PolyBound.const_le (c n : Nat) : c ≤ (PolyBound.const c).eval n :=
  le_of_eq (PolyBound.eval_const c n).symm

/-! ## Section 2: Concrete Clocked Word Programs -/

/-- A Cobham-style function algebra of word transducers. Every constructor denotes a total
function `Word → Word` (`WordProg.eval`) together with an explicit step count (`WordProg.cost`). -/
inductive WordProg : Type
  -- Returns the input unchanged.
  | id : WordProg
  -- Returns the fixed word `w`.
  | const (w : Word) : WordProg
  -- Sequential composition: runs `q`, then runs `p` on the output of `q`.
  | comp (p q : WordProg) : WordProg
  -- Self-delimiting pair of the two outputs.
  | pair (p q : WordProg) : WordProg
  -- First projection of a pair.
  | fst : WordProg
  -- Second projection of a pair.
  | snd : WordProg
  -- Conditional on the leading bit of the output of `c`.
  | ite (c t e : WordProg) : WordProg
  -- Concatenation of the two outputs.
  | app (p q : WordProg) : WordProg
  -- The first `|p x|` bits of `q x`.
  | takeLen (p q : WordProg) : WordProg
  -- `q x` with its first `|p x|` bits removed.
  | dropLen (p q : WordProg) : WordProg
  -- One-bit equality test of the two outputs.
  | eqW (p q : WordProg) : WordProg
  -- Bounded concatenation: joins `f (x, 1^j)` for `j < |b x|`.
  | concatMap (b f : WordProg) : WordProg
  -- Bounded iteration: `|b x|` rounds of `s` on `(x, (1^j, state))` from the initial state
  -- `i x`, with every state truncated to length `|c x|`.
  | iter (b c i s : WordProg) : WordProg
  deriving DecidableEq

/-- The state after `j` rounds of a length-clamped loop with step function `f` and clamp `C`. -/
def loopVal (f : Nat → Word → Word) (C : Nat) : Nat → Word → Word
  | 0, st => st
  | j + 1, st => (f j (loopVal f C j st)).take C

/-- The accumulated step count of `j` rounds of a length-clamped loop whose round `i` costs
`g i state + 1`. -/
def loopCost (f : Nat → Word → Word) (g : Nat → Word → Nat) (C : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | j + 1, st => loopCost f g C j st + (g j (loopVal f C j st) + 1)

/-- Functional semantics of word programs. -/
def WordProg.eval : WordProg → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .comp p q, x => p.eval (q.eval x)
  | .pair p q, x => pairWord (p.eval x) (q.eval x)
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .ite c t e, x => if wordToBool (c.eval x) then t.eval x else e.eval x
  | .app p q, x => p.eval x ++ q.eval x
  | .takeLen p q, x => (q.eval x).take (p.eval x).length
  | .dropLen p q, x => (q.eval x).drop (p.eval x).length
  | .eqW p q, x => [decide (p.eval x = q.eval x)]
  | .concatMap b f, x =>
      (List.range (b.eval x).length).flatMap (fun j => f.eval (pairWord x (unary j)))
  | .iter b c i s, x =>
      loopVal (fun j st => s.eval (pairWord x (pairWord (unary j) st))) (c.eval x).length
        (b.eval x).length ((i.eval x).take (c.eval x).length)

/-- Step-count semantics of word programs. Projections and constants are charged the length of the
word they read or write, composite programs are charged the sum of their parts, and loops are
charged the sum of their rounds plus one step per round. The output of every program is never
longer than its step count (`WordProg.eval_length_le_cost`). -/
def WordProg.cost : WordProg → Word → Nat
  | .id, x => x.length + 1
  | .const w, _ => w.length + 1
  | .comp p q, x => q.cost x + p.cost (q.eval x) + 1
  | .pair p q, x => 2 * p.cost x + q.cost x + 2
  | .fst, x => x.length + 1
  | .snd, x => x.length + 1
  | .ite c t e, x => c.cost x + (if wordToBool (c.eval x) then t.cost x else e.cost x) + 1
  | .app p q, x => p.cost x + q.cost x + 1
  | .takeLen p q, x => p.cost x + q.cost x + 1
  | .dropLen p q, x => p.cost x + q.cost x + 1
  | .eqW p q, x => p.cost x + q.cost x + 1
  | .concatMap b f, x =>
      b.cost x +
        ((List.range (b.eval x).length).map (fun j => f.cost (pairWord x (unary j)) + 1)).sum + 1
  | .iter b c i s, x =>
      b.cost x + c.cost x + i.cost x +
        loopCost (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
          (fun j st => s.cost (pairWord x (pairWord (unary j) st))) (c.eval x).length
          (b.eval x).length ((i.eval x).take (c.eval x).length) + 1

/-- Boolean acceptance of a word program: the leading bit of `p.eval x`. -/
def WordProg.accepts (p : WordProg) (x : Word) : Bool :=
  wordToBool (p.eval x)

/-- A word program `p` is clocked by `T` when its step count on every input `x` is at most
`T.eval x.length`. -/
def Clocked (p : WordProg) (T : PolyBound) : Prop :=
  ∀ x : Word, p.cost x ≤ T.eval x.length

/-- A clamped loop started from a state within the clamp stays within the clamp. -/
theorem loopVal_length_le (f : Nat → Word → Word) (C : Nat) :
    ∀ (j : Nat) (st : Word), st.length ≤ C → (loopVal f C j st).length ≤ C
  | 0, _, h => h
  | _ + 1, _, _ => by
    simp only [loopVal, List.length_take]
    exact Nat.min_le_left _ _

/-- Shifting a clamped loop by its first step: `m + 1` steps from `st` equals `m` shifted steps
from `(f 0 st).take C`. -/
theorem loopVal_succ_start (f : Nat → Word → Word) (C : Nat) :
    ∀ (m : Nat) (st : Word),
      loopVal f C (m + 1) st = loopVal (fun j s => f (j + 1) s) C m ((f 0 st).take C)
  | 0, _ => rfl
  | m + 1, st => by
    show (f (m + 1) (loopVal f C (m + 1) st)).take C = _
    rw [loopVal_succ_start f C m st]
    rfl

/-- If every round costs at most `B` on states within the clamp, `N` rounds cost at most
`N * (B + 1)`. -/
theorem loopCost_le (f : Nat → Word → Word) (g : Nat → Word → Nat) (C B : Nat) :
    ∀ (N : Nat) (st : Word), st.length ≤ C →
      (∀ j st', j < N → st'.length ≤ C → g j st' ≤ B) → loopCost f g C N st ≤ N * (B + 1)
  | 0, _, _, _ => by simp [loopCost]
  | N + 1, st, hst, hg => by
    have ih := loopCost_le f g C B N st hst
      (fun j st' hj hst' => hg j st' (Nat.lt_succ_of_lt hj) hst')
    have hstep := hg N (loopVal f C N st) (Nat.lt_succ_self N) (loopVal_length_le f C N st hst)
    simp only [loopCost]
    calc loopCost f g C N st + (g N (loopVal f C N st) + 1) ≤ N * (B + 1) + (B + 1) :=
          Nat.add_le_add ih (Nat.succ_le_succ hstep)
      _ = (N + 1) * (B + 1) := by ring

/-- The length of a bounded concatenation is at most the sum of per-block bounds. -/
theorem length_flatMap_le_sum (g : Nat → Word) (h : Nat → Nat) (hg : ∀ j, (g j).length ≤ h j) :
    ∀ l : List Nat, (l.flatMap g).length ≤ (l.map (fun j => h j + 1)).sum
  | [] => by simp
  | a :: l => by
    have ih := length_flatMap_le_sum g h hg l
    have ha := hg a
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-- A sum of `N` terms each at most `B` is at most `N * B`. -/
theorem sum_map_range_le (g : Nat → Nat) (B : Nat) :
    ∀ N : Nat, (∀ j < N, g j ≤ B) → ((List.range N).map g).sum ≤ N * B
  | 0, _ => by simp
  | N + 1, hg => by
    have ih := sum_map_range_le g B N (fun j hj => hg j (Nat.lt_succ_of_lt hj))
    have hN := hg N (Nat.lt_succ_self N)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    calc ((List.range N).map g).sum + g N ≤ N * B + B := Nat.add_le_add ih hN
      _ = (N + 1) * B := by ring

/-- **Output bounded by time.** Every program's output is at most as long as its step count. -/
theorem WordProg.eval_length_le_cost (p : WordProg) : ∀ x : Word, (p.eval x).length ≤ p.cost x := by
  induction p with
  | id => intro x; simp [WordProg.eval, WordProg.cost]
  | const w => intro x; simp [WordProg.eval, WordProg.cost]
  | comp p q ihp _ =>
    intro x
    have h := ihp (q.eval x)
    simp only [WordProg.eval, WordProg.cost]
    omega
  | pair p q ihp ihq =>
    intro x
    have h1 := ihp x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, pairWord_length]
    omega
  | fst =>
    intro x
    have h := fstWord_length_le x
    simp only [WordProg.eval, WordProg.cost]
    omega
  | snd =>
    intro x
    have h := sndWord_length_le x
    simp only [WordProg.eval, WordProg.cost]
    omega
  | ite c t e _ iht ihe =>
    intro x
    have h1 := iht x
    have h2 := ihe x
    simp only [WordProg.eval, WordProg.cost]
    split <;> omega
  | app p q ihp ihq =>
    intro x
    have h1 := ihp x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, List.length_append]
    omega
  | takeLen p q _ ihq =>
    intro x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, List.length_take]
    omega
  | dropLen p q _ ihq =>
    intro x
    have h2 := ihq x
    simp only [WordProg.eval, WordProg.cost, List.length_drop]
    omega
  | eqW p q _ _ => intro x; simp [WordProg.eval, WordProg.cost]
  | concatMap b f _ ihf =>
    intro x
    have h := length_flatMap_le_sum (fun j => f.eval (pairWord x (unary j)))
      (fun j => f.cost (pairWord x (unary j))) (fun j => ihf _) (List.range (b.eval x).length)
    simp only [WordProg.eval, WordProg.cost]
    omega
  | iter b c i s _ ihc _ _ =>
    intro x
    have hlen : (loopVal (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
        (c.eval x).length (b.eval x).length ((i.eval x).take (c.eval x).length)).length ≤
        (c.eval x).length :=
      loopVal_length_le _ _ _ _ (by simp [List.length_take])
    have hc := ihc x
    simp only [WordProg.eval, WordProg.cost]
    omega

/-- **Universal polynomial clock.** Every program in `WordProg` runs within an explicit
polynomial bound `PolyBound`. -/
theorem WordProg.exists_clock (p : WordProg) : ∃ T : PolyBound, Clocked p T := by
  induction p with
  | id =>
    refine ⟨PolyBound.lin, fun x => ?_⟩
    simp [WordProg.cost, PolyBound.eval_lin]
  | const w =>
    refine ⟨PolyBound.const (w.length + 1), fun x => ?_⟩
    simp [WordProg.cost, PolyBound.eval_const]
  | comp p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tq.add (Tp.comp Tq)).add (PolyBound.const 1), fun x => ?_⟩
    have h1 : q.cost x ≤ Tq.eval x.length := hTq x
    have h2 : (q.eval x).length ≤ Tq.eval x.length := (q.eval_length_le_cost x).trans h1
    have h3 : p.cost (q.eval x) ≤ (Tp.comp Tq).eval x.length :=
      (hTp (q.eval x)).trans (PolyBound.comp_le h2)
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le h1 h3) (PolyBound.const_le 1 x.length)
  | pair p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(((PolyBound.const 2).mul Tp).add Tq).add (PolyBound.const 2), fun x => ?_⟩
    have h1 : 2 * p.cost x ≤ ((PolyBound.const 2).mul Tp).eval x.length :=
      PolyBound.mul_le (PolyBound.const_le 2 x.length) (hTp x)
    have h2 : q.cost x ≤ Tq.eval x.length := hTq x
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le h1 h2) (PolyBound.const_le 2 x.length)
  | fst =>
    refine ⟨PolyBound.lin, fun x => ?_⟩
    simp [WordProg.cost, PolyBound.eval_lin]
  | snd =>
    refine ⟨PolyBound.lin, fun x => ?_⟩
    simp [WordProg.cost, PolyBound.eval_lin]
  | ite c t e ihc iht ihe =>
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Tt, hTt⟩ := iht
    obtain ⟨Te, hTe⟩ := ihe
    refine ⟨(Tc.add (Tt.add Te)).add (PolyBound.const 1), fun x => ?_⟩
    have hbr : (if wordToBool (c.eval x) then t.cost x else e.cost x) ≤
        (Tt.add Te).eval x.length := by
      split
      · exact (hTt x).trans ((Nat.le_add_right _ _).trans (Tt.eval_add_le Te x.length))
      · exact (hTe x).trans ((Nat.le_add_left _ _).trans (Tt.eval_add_le Te x.length))
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le (hTc x) hbr) (PolyBound.const_le 1 x.length)
  | app p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tp.add Tq).add (PolyBound.const 1), fun x => ?_⟩
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le (hTp x) (hTq x)) (PolyBound.const_le 1 x.length)
  | takeLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tp.add Tq).add (PolyBound.const 1), fun x => ?_⟩
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le (hTp x) (hTq x)) (PolyBound.const_le 1 x.length)
  | dropLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tp.add Tq).add (PolyBound.const 1), fun x => ?_⟩
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le (hTp x) (hTq x)) (PolyBound.const_le 1 x.length)
  | eqW p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tp.add Tq).add (PolyBound.const 1), fun x => ?_⟩
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le (hTp x) (hTq x)) (PolyBound.const_le 1 x.length)
  | concatMap b f ihb ihf =>
    obtain ⟨Tb, hTb⟩ := ihb
    obtain ⟨Tf, hTf⟩ := ihf
    let argB : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).add Tb
    let stepB : PolyBound := (Tf.comp argB).add (PolyBound.const 1)
    refine ⟨(Tb.add (Tb.mul stepB)).add (PolyBound.const 1), fun x => ?_⟩
    have hb : (b.eval x).length ≤ Tb.eval x.length := (b.eval_length_le_cost x).trans (hTb x)
    have hsum : ((List.range (b.eval x).length).map
        (fun j => f.cost (pairWord x (unary j)) + 1)).sum ≤
        (b.eval x).length * stepB.eval x.length := by
      apply sum_map_range_le
      intro j hj
      have harg : (pairWord x (unary j)).length ≤ argB.eval x.length := by
        rw [pairWord_length, unary_length]
        have hx : 2 * x.length ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
          PolyBound.mul_le (PolyBound.const_le 2 x.length) (PolyBound.id_le x.length)
        have h1 : 2 * x.length + 1 ≤
            (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).eval x.length :=
          PolyBound.add_le hx (PolyBound.const_le 1 x.length)
        exact PolyBound.add_le h1 (Nat.le_trans (Nat.le_of_lt hj) hb)
      have hf : f.cost (pairWord x (unary j)) ≤ (Tf.comp argB).eval x.length :=
        (hTf _).trans (PolyBound.comp_le harg)
      exact PolyBound.add_le hf (PolyBound.const_le 1 x.length)
    have hmul : (b.eval x).length * stepB.eval x.length ≤ (Tb.mul stepB).eval x.length :=
      PolyBound.mul_le hb (le_refl _)
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le (hTb x) (hsum.trans hmul))
        (PolyBound.const_le 1 x.length)
  | iter b c i s ihb ihc ihi ihs =>
    obtain ⟨Tb, hTb⟩ := ihb
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Ti, hTi⟩ := ihi
    obtain ⟨Ts, hTs⟩ := ihs
    let innerArg : PolyBound :=
      (((PolyBound.const 2).mul Tb).add (PolyBound.const 1)).add Tc
    let argB : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).add innerArg
    let stepB : PolyBound := (Ts.comp argB).add (PolyBound.const 1)
    let hdrB : PolyBound := (Tb.add Tc).add Ti
    refine ⟨(hdrB.add (Tb.mul stepB)).add (PolyBound.const 1), fun x => ?_⟩
    have hb : (b.eval x).length ≤ Tb.eval x.length := (b.eval_length_le_cost x).trans (hTb x)
    have hc : (c.eval x).length ≤ Tc.eval x.length := (c.eval_length_le_cost x).trans (hTc x)
    have hloop : loopCost
        (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
        (fun j st => s.cost (pairWord x (pairWord (unary j) st)))
        (c.eval x).length (b.eval x).length ((i.eval x).take (c.eval x).length) ≤
        (b.eval x).length * ((Ts.comp argB).eval x.length + 1) := by
      apply loopCost_le
      · simp [List.length_take]
      · intro j st hj hst
        have hinner : (pairWord (unary j) st).length ≤ innerArg.eval x.length := by
          rw [pairWord_length, unary_length]
          have hj1 : 2 * j ≤ ((PolyBound.const 2).mul Tb).eval x.length :=
            PolyBound.mul_le (PolyBound.const_le 2 x.length) (Nat.le_trans (Nat.le_of_lt hj) hb)
          exact PolyBound.add_le (PolyBound.add_le hj1 (PolyBound.const_le 1 x.length))
            (hst.trans hc)
        have harg : (pairWord x (pairWord (unary j) st)).length ≤ argB.eval x.length := by
          rw [pairWord_length]
          have hx : 2 * x.length ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
            PolyBound.mul_le (PolyBound.const_le 2 x.length) (PolyBound.id_le x.length)
          exact PolyBound.add_le (PolyBound.add_le hx (PolyBound.const_le 1 x.length)) hinner
        exact (hTs _).trans (PolyBound.comp_le harg)
    have hstepLe : (Ts.comp argB).eval x.length + 1 ≤ stepB.eval x.length :=
      PolyBound.add_le (le_refl _) (PolyBound.const_le 1 x.length)
    have hloopB : loopCost
        (fun j st => s.eval (pairWord x (pairWord (unary j) st)))
        (fun j st => s.cost (pairWord x (pairWord (unary j) st)))
        (c.eval x).length (b.eval x).length ((i.eval x).take (c.eval x).length) ≤
        (Tb.mul stepB).eval x.length :=
      hloop.trans (PolyBound.mul_le hb hstepLe)
    have hhdr : b.cost x + c.cost x + i.cost x ≤ hdrB.eval x.length :=
      PolyBound.add_le (PolyBound.add_le (hTb x) (hTc x)) (hTi x)
    simpa [WordProg.cost] using
      PolyBound.add_le (PolyBound.add_le hhdr hloopB) (PolyBound.const_le 1 x.length)

/-! ## Section 3: Derived Word Programs and Exact Evaluation Lemmas -/

/-- Boolean negation on word programs. -/
def WordProg.notB (p : WordProg) : WordProg := .ite p (.const [false]) (.const [true])

/-- Boolean conjunction on word programs. -/
def WordProg.andB (p q : WordProg) : WordProg := .ite p q (.const [false])

/-- Boolean disjunction on word programs. -/
def WordProg.orB (p q : WordProg) : WordProg := .ite p (.const [true]) q

/-- Boolean implication on word programs. -/
def WordProg.impB (p q : WordProg) : WordProg := .ite p q (.const [true])

/-- `notB` negates acceptance. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (x : Word) :
    p.notB.accepts x = !p.accepts x := by
  simp only [WordProg.accepts, WordProg.notB, WordProg.eval]
  cases wordToBool (p.eval x) <;> rfl

/-- `andB` computes conjunction of acceptance. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (x : Word) :
    (p.andB q).accepts x = (p.accepts x && q.accepts x) := by
  simp only [WordProg.accepts, WordProg.andB, WordProg.eval]
  cases wordToBool (p.eval x) <;> simp

/-- `orB` computes disjunction of acceptance. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (x : Word) :
    (p.orB q).accepts x = (p.accepts x || q.accepts x) := by
  simp only [WordProg.accepts, WordProg.orB, WordProg.eval]
  cases wordToBool (p.eval x) <;> simp

/-- `impB` computes implication of acceptance. -/
@[simp] theorem WordProg.accepts_impB (p q : WordProg) (x : Word) :
    (p.impB q).accepts x = (!p.accepts x || q.accepts x) := by
  simp only [WordProg.accepts, WordProg.impB, WordProg.eval]
  cases wordToBool (p.eval x) <;> simp

/-- Acceptance of `eqW` is decidable word equality. -/
@[simp] theorem WordProg.accepts_eqW (p q : WordProg) (x : Word) :
    (WordProg.eqW p q).accepts x = decide (p.eval x = q.eval x) := by
  simp [WordProg.accepts, WordProg.eval]

/-- Produces `1^{|p x|}`. -/
def onesProg (p : WordProg) : WordProg := .concatMap p (.const [true])

/-- Produces `0^{|p x|}`. -/
def zerosProg (p : WordProg) : WordProg := .concatMap p (.const [false])

/-- `flatMap` of a constant singleton `[b]` over `List.range n` is `List.replicate n b`. -/
theorem flatMap_range_singleton (b : Bool) :
    ∀ n : Nat, (List.range n).flatMap (fun _ => [b]) = List.replicate n b
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_singleton b n]
    simp [List.replicate_succ']

/-- `onesProg p` evaluates to `unary (p.eval x).length`. -/
@[simp] theorem eval_onesProg (p : WordProg) (x : Word) :
    (onesProg p).eval x = unary (p.eval x).length := by
  simp [onesProg, WordProg.eval, unary, flatMap_range_singleton]

/-- `zerosProg p` evaluates to `List.replicate (p.eval x).length false`. -/
@[simp] theorem eval_zerosProg (p : WordProg) (x : Word) :
    (zerosProg p).eval x = List.replicate (p.eval x).length false := by
  simp [zerosProg, WordProg.eval, flatMap_range_singleton]

/-- Unary multiplication: produces `1^{|p x| * |q x|}`. -/
def mulLenProg (p q : WordProg) : WordProg :=
  .concatMap p (.comp (onesProg q) .fst)

/-- `flatMap` of a constant unary word over `List.range a` is `unary (a * b)`. -/
theorem flatMap_range_unary (b : Nat) :
    ∀ a : Nat, (List.range a).flatMap (fun _ => unary b) = unary (a * b)
  | 0 => by simp [unary]
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_unary b a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unary,
      Nat.add_mul, Nat.one_mul, ← List.replicate_add]

/-- `mulLenProg p q` evaluates to `unary ((p.eval x).length * (q.eval x).length)`. -/
@[simp] theorem eval_mulLenProg (p q : WordProg) (x : Word) :
    (mulLenProg p q).eval x = unary ((p.eval x).length * (q.eval x).length) := by
  simp only [mulLenProg, WordProg.eval, eval_onesProg, fstWord_pairWord]
  exact flatMap_range_unary (q.eval x).length (p.eval x).length

/-- Unary exponentiation: produces `1^{|p x| ^ d}`. -/
def powLenProg (p : WordProg) : Nat → WordProg
  | 0 => .const [true]
  | d + 1 => mulLenProg (powLenProg p d) p

/-- `powLenProg p d` evaluates to `unary ((p.eval x).length ^ d)`. -/
@[simp] theorem eval_powLenProg (p : WordProg) :
    ∀ (d : Nat) (x : Word), (powLenProg p d).eval x = unary ((p.eval x).length ^ d)
  | 0, _ => rfl
  | d + 1, x => by
    simp only [powLenProg, eval_mulLenProg, eval_powLenProg p d x, unary_length, Nat.pow_succ]

/-- Evaluates a `PolyBound` in unary on the length of `p.eval x`: produces
`unary (B.eval (p.eval x).length)`. -/
def polyLenProg (B : PolyBound) (p : WordProg) : WordProg :=
  mulLenProg (.const (unary B.coeff)) (powLenProg (.app p (.const [true])) B.deg)

/-- `polyLenProg B p` evaluates to `unary (B.eval (p.eval x).length)`. -/
@[simp] theorem eval_polyLenProg (B : PolyBound) (p : WordProg) (x : Word) :
    (polyLenProg B p).eval x = unary (B.eval (p.eval x).length) := by
  simp [polyLenProg, PolyBound.eval, WordProg.eval]

/-- Tests `|p x| ≤ |q x|` via `dropLen q p = []`. -/
def lenLeProg (p q : WordProg) : WordProg :=
  .eqW (.dropLen q p) (.const [])

/-- `lenLeProg p q` accepts `x` iff `(p.eval x).length ≤ (q.eval x).length`. -/
@[simp] theorem accepts_lenLeProg (p q : WordProg) (x : Word) :
    (lenLeProg p q).accepts x = decide ((p.eval x).length ≤ (q.eval x).length) := by
  simp only [lenLeProg, WordProg.accepts_eqW, WordProg.eval, List.drop_eq_nil_iff]

/-- Tests `|p x| = |q x|`. -/
def lenEqProg (p q : WordProg) : WordProg :=
  (lenLeProg p q).andB (lenLeProg q p)

/-- `lenEqProg p q` accepts `x` iff `(p.eval x).length = (q.eval x).length`. -/
@[simp] theorem accepts_lenEqProg (p q : WordProg) (x : Word) :
    (lenEqProg p q).accepts x = decide ((p.eval x).length = (q.eval x).length) := by
  simp only [lenEqProg, WordProg.accepts_andB, accepts_lenLeProg]
  by_cases h : (p.eval x).length = (q.eval x).length
  · simp [h]
  · simp only [h, decide_false]
    by_cases h1 : (p.eval x).length ≤ (q.eval x).length
    · have h2 : ¬ (q.eval x).length ≤ (p.eval x).length := fun h2 => h (Nat.le_antisymm h1 h2)
      simp [h1, h2]
    · simp [h1]

/-- Tests `|p x| < |q x|`. -/
def lenLtProg (p q : WordProg) : WordProg :=
  (lenLeProg q p).notB

/-- `lenLtProg p q` accepts `x` iff `(p.eval x).length < (q.eval x).length`. -/
@[simp] theorem accepts_lenLtProg (p q : WordProg) (x : Word) :
    (lenLtProg p q).accepts x = decide ((p.eval x).length < (q.eval x).length) := by
  simp only [lenLtProg, WordProg.accepts_notB, accepts_lenLeProg]
  by_cases h : (p.eval x).length < (q.eval x).length
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

/-- Fixed-width padding program: computes `padWord |mProg x| (wProg x)`. -/
def padProg (mProg wProg : WordProg) : WordProg :=
  .app (.dropLen wProg (zerosProg mProg)) (.app (.const [true]) wProg)

/-- `padProg mProg wProg` evaluates to `padWord (mProg.eval x).length (wProg.eval x)`. -/
@[simp] theorem eval_padProg (mProg wProg : WordProg) (x : Word) :
    (padProg mProg wProg).eval x = padWord (mProg.eval x).length (wProg.eval x) := by
  simp [padProg, WordProg.eval, eval_zerosProg, padWord, List.drop_replicate]

/-- Step function for `unpadProg`: state is `pairWord flag rem`, where `flag = []` means still
skipping leading `false` bits and `flag = [true]` means the first `true` delimiter has been
passed. -/
def unpadStep : WordProg :=
  let st := WordProg.comp .snd .snd
  let flag := WordProg.comp .fst st
  let rem := WordProg.comp .snd st
  let tailRem := WordProg.dropLen (.const [true]) rem
  .ite flag st (.ite rem (.pair (.const [true]) tailRem) (.pair (.const []) tailRem))

/-- Unpadding program implementing `unpadWord`. -/
def unpadProg : WordProg :=
  .comp .snd (.iter .id (.app (.const [true, true, true]) .id) (.pair (.const []) .id) unpadStep)

/-- Helper lemma for `unpadProg`: once the flag is `[true]`, the clamped loop preserves
`pairWord [true] w` as long as `w.length + 3 ≤ C`. -/
theorem unpadStep_loopVal_done (x : Word) (C : Nat) (k : Nat) (w : Word) (hw : w.length + 3 ≤ C) :
    loopVal (fun j st => unpadStep.eval (pairWord x (pairWord (unary j) st))) C k
      (pairWord [true] w) = pairWord [true] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlen : (pairWord [true] w).length ≤ C := by
      simp only [pairWord_length, List.length_singleton]
      omega
    rw [loopVal, ih]
    simp only [unpadStep, WordProg.eval, sndWord_pairWord, fstWord_pairWord,
      wordToBool_singleton, ↓reduceIte]
    exact List.take_of_length_le hlen

/-- Helper lemma for `unpadProg`: running `k` steps from `pairWord [] z` strips at most `k`
leading bits to reach `unpadWord z` whenever `|z| ≤ k` and `|z| + 3 ≤ C`. -/
theorem unpadStep_loopVal_spec (x : Word) (C : Nat) :
    ∀ (k : Nat) (z : Word), z.length ≤ k → z.length + 3 ≤ C →
      sndWord (loopVal (fun j st => unpadStep.eval (pairWord x (pairWord (unary j) st))) C k
        (pairWord [] z)) = unpadWord z
  | 0, [], _, _ => by simp [loopVal, unpadWord]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], _, hC => by
    have hind : ∀ n,
        loopVal (fun j st => unpadStep.eval (pairWord x (pairWord (unary j) st))) C n
          (pairWord [] []) = pairWord [] [] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        have hlen : (pairWord [] []).length ≤ C := by
          simp only [pairWord_length, List.length_nil]
          omega
        rw [loopVal, ihn]
        simp only [unpadStep, WordProg.eval, sndWord_pairWord, fstWord_pairWord,
          wordToBool_nil, Bool.false_eq_true, ↓reduceIte, List.drop_nil]
        exact List.take_of_length_le hlen
    rw [hind (k + 1)]
    simp [unpadWord]
  | k + 1, b :: bs, hlen, hC => by
    have hfn :
        (fun j st => unpadStep.eval (pairWord x (pairWord (unary (j + 1)) st))) =
        (fun j st => unpadStep.eval (pairWord x (pairWord (unary j) st))) := by
      funext j st
      simp [unpadStep, WordProg.eval]
    rw [loopVal_succ_start, hfn]
    cases b with
    | true =>
      have hlen' : (pairWord [true] bs).length ≤ C := by
        simp only [pairWord_length, List.length_singleton]
        simp only [List.length_cons] at hC
        omega
      have h1 : (unpadStep.eval (pairWord x (pairWord (unary 0) (pairWord [] (true :: bs))))).take C
          = pairWord [true] bs := by
        simp only [unpadStep, WordProg.eval, sndWord_pairWord, fstWord_pairWord,
          Bool.false_eq_true, ↓reduceIte, wordToBool, List.length_singleton, List.drop_succ_cons,
          List.drop_zero]
        exact List.take_of_length_le hlen'
      rw [h1, unpadStep_loopVal_done x C k bs (by simp at hC; omega)]
      simp [unpadWord]
    | false =>
      have hlen' : (pairWord [] bs).length ≤ C := by
        simp only [pairWord_length, List.length_nil]
        simp only [List.length_cons] at hC
        omega
      have h1 :
          (unpadStep.eval (pairWord x (pairWord (unary 0) (pairWord [] (false :: bs))))).take C =
          pairWord [] bs := by
        simp only [unpadStep, WordProg.eval, sndWord_pairWord, fstWord_pairWord,
          Bool.false_eq_true, ↓reduceIte, wordToBool, List.length_singleton, List.drop_succ_cons,
          List.drop_zero]
        exact List.take_of_length_le hlen'
      rw [h1]
      exact unpadStep_loopVal_spec x C k bs (by simp at hlen; omega) (by simp at hC; omega)

/-- `unpadProg` computes `unpadWord` on every input word. -/
@[simp] theorem eval_unpadProg (x : Word) : unpadProg.eval x = unpadWord x := by
  have hlen : (pairWord [] x).length ≤ 3 + x.length := by
    simp only [pairWord_length, List.length_nil]
    omega
  have htake : (pairWord [] x).take (3 + x.length) = pairWord [] x :=
    List.take_of_length_le hlen
  have hC : ([true, true, true] ++ x).length = 3 + x.length := by simp; omega
  simp only [unpadProg, WordProg.eval, hC, htake]
  exact unpadStep_loopVal_spec x (3 + x.length) x.length x (le_refl _) (by omega)

/-- List-indexing program: computes `nthWord (listProg.eval x) (idxProg.eval x).length`. -/
def nthProg (listProg idxProg : WordProg) : WordProg :=
  .comp .fst (.iter idxProg listProg listProg (.comp .snd (.comp .snd .snd)))

/-- Helper: iterated `sndWord` inside a clamp of size at least `|z|` equals `sndWord^[j] z`. -/
theorem loopVal_snd_eq (C : Nat) :
    ∀ (j : Nat) (z : Word), z.length ≤ C →
      fstWord (loopVal (fun _ st => sndWord st) C j z) = nthWord z j
  | 0, z, _ => by simp [loopVal, nthWord]
  | j + 1, z, hz => by
    rw [loopVal_succ_start]
    have hsnd : (sndWord z).length ≤ C := (sndWord_length_le z).trans hz
    rw [List.take_of_length_le hsnd]
    exact loopVal_snd_eq C j (sndWord z) hsnd

/-- `nthProg listProg idxProg` computes `nthWord (listProg.eval x) (idxProg.eval x).length`. -/
@[simp] theorem eval_nthProg (listProg idxProg : WordProg) (x : Word) :
    (nthProg listProg idxProg).eval x = nthWord (listProg.eval x) (idxProg.eval x).length := by
  have htake : (listProg.eval x).take (listProg.eval x).length = listProg.eval x :=
    List.take_of_length_le (le_refl _)
  have hstep :
      (fun j st => (WordProg.comp .snd (.comp .snd .snd)).eval
        (pairWord x (pairWord (unary j) st))) = (fun _ st => sndWord st) := by
    funext j st
    simp [WordProg.eval]
  show fstWord (loopVal
      (fun j st => (WordProg.comp .snd (.comp .snd .snd)).eval
        (pairWord x (pairWord (unary j) st)))
      (listProg.eval x).length (idxProg.eval x).length
      ((listProg.eval x).take (listProg.eval x).length)) = _
  rw [htake, hstep]
  exact loopVal_snd_eq (listProg.eval x).length (idxProg.eval x).length (listProg.eval x) (le_refl _)

/-- Bounded existential index search: accepts `x` iff there exists `j < |boundProg x|` such that
`predProg.accepts (pairWord x (unary j)) = true`. -/
def anyIdxProg (boundProg predProg : WordProg) : WordProg :=
  .iter boundProg (.const [true]) (.const [false])
    (.ite (.comp .snd .snd) (.const [true])
      (.ite (.comp predProg (.pair .fst (.comp .fst .snd))) (.const [true]) (.const [false])))

/-- Helper for `anyIdxProg`: evaluates the clamped 1-bit loop over `j < n`. -/
theorem anyIdx_loopVal_spec (P : Nat → Bool) :
    ∀ n : Nat,
      wordToBool (loopVal
        (fun j st => if wordToBool st then [true] else if P j then [true] else [false])
        1 n [false]) = decide (∃ j < n, P j = true)
  | 0 => by simp [loopVal]
  | n + 1 => by
    have ih := anyIdx_loopVal_spec P n
    simp only [loopVal]
    set st := loopVal
      (fun j st => if wordToBool st then [true] else if P j then [true] else [false])
      1 n [false]
    cases hst : wordToBool st with
    | true =>
      have hex : ∃ j < n, P j = true := by
        rw [hst] at ih
        exact of_decide_eq_true ih.symm
      obtain ⟨j, hj, hPj⟩ := hex
      have hex' : ∃ j < n + 1, P j = true := ⟨j, Nat.lt_succ_of_lt hj, hPj⟩
      simp [hex']
    | false =>
      have hno : ¬ ∃ j < n, P j = true := by
        rw [hst] at ih
        exact of_decide_eq_false ih.symm
      cases hPn : P n with
      | true =>
        have hex' : ∃ j < n + 1, P j = true := ⟨n, Nat.lt_succ_self n, hPn⟩
        simp [hex']
      | false =>
        have hno' : ¬ ∃ j < n + 1, P j = true := by
          rintro ⟨j, hj, hPj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hno ⟨j, hlt, hPj⟩
          · rw [hPn] at hPj; cases hPj
        simp [hno']

/-- `anyIdxProg boundProg predProg` accepts `x` iff some `j < (boundProg.eval x).length` makes
`predProg.accepts (pairWord x (unary j)) = true`. -/
@[simp] theorem accepts_anyIdxProg (boundProg predProg : WordProg) (x : Word) :
    (anyIdxProg boundProg predProg).accepts x =
      decide (∃ j < (boundProg.eval x).length, predProg.accepts (pairWord x (unary j)) = true) := by
  have heq :
      (fun j st =>
        (WordProg.ite (.comp .snd .snd) (.const [true])
          (.ite (.comp predProg (.pair .fst (.comp .fst .snd)))
            (.const [true]) (.const [false]))).eval (pairWord x (pairWord (unary j) st))) =
      (fun j st =>
        if wordToBool st then [true]
        else if predProg.accepts (pairWord x (unary j)) then [true] else [false]) := by
    funext j st
    simp only [WordProg.eval, WordProg.accepts, fstWord_pairWord, sndWord_pairWord]
    rfl
  show wordToBool (loopVal
      (fun j st =>
        (WordProg.ite (.comp .snd .snd) (.const [true])
          (.ite (.comp predProg (.pair .fst (.comp .fst .snd)))
            (.const [true]) (.const [false]))).eval (pairWord x (pairWord (unary j) st)))
      ([true] : Word).length (boundProg.eval x).length
      (([false] : Word).take ([true] : Word).length)) = _
  rw [heq]
  exact anyIdx_loopVal_spec (fun j => predProg.accepts (pairWord x (unary j)))
    (boundProg.eval x).length

/-- Bounded universal index check: accepts `x` iff every `j < |boundProg x|` makes
`predProg.accepts (pairWord x (unary j)) = true`. -/
def allIdxProg (boundProg predProg : WordProg) : WordProg :=
  (anyIdxProg boundProg predProg.notB).notB

/-- `allIdxProg boundProg predProg` accepts `x` iff all `j < (boundProg.eval x).length` satisfy
`predProg.accepts (pairWord x (unary j)) = true`. -/
@[simp] theorem accepts_allIdxProg (boundProg predProg : WordProg) (x : Word) :
    (allIdxProg boundProg predProg).accepts x =
      decide (∀ j < (boundProg.eval x).length, predProg.accepts (pairWord x (unary j)) = true) := by
  simp only [allIdxProg, WordProg.accepts_notB, accepts_anyIdxProg]
  by_cases h : ∀ j < (boundProg.eval x).length, predProg.accepts (pairWord x (unary j)) = true
  · have hno : ¬ ∃ j < (boundProg.eval x).length, (!predProg.accepts (pairWord x (unary j))) = true := by
      rintro ⟨j, hj, hbad⟩
      rw [h j hj] at hbad
      cases hbad
    rw [decide_eq_true h, decide_eq_false hno]
    rfl
  · have hnot : ¬ ∀ j < (boundProg.eval x).length,
        predProg.accepts (pairWord x (unary j)) = true := h
    push Not at h
    obtain ⟨j, hj, hne⟩ := h
    have hex : ∃ j < (boundProg.eval x).length, (!predProg.accepts (pairWord x (unary j))) = true := by
      refine ⟨j, hj, ?_⟩
      cases hval : predProg.accepts (pairWord x (unary j))
      · rfl
      · exact absurd hval hne
    rw [decide_eq_true hex, decide_eq_false hnot]
    rfl

/-- Step function for equal-length lexicographic comparison `lexLeEq` on `pairWord a b`.
State is `[]` while bits agree, `[true]` once `a[j] = false < true = b[j]`, and `[false]` once
`a[j] = true > false = b[j]`. -/
def lexLeStep : WordProg :=
  let a := WordProg.comp .fst .fst
  let b := WordProg.comp .snd .fst
  let j := WordProg.comp .fst .snd
  let st := WordProg.comp .snd .snd
  let aj := WordProg.takeLen (.const [true]) (.dropLen j a)
  let bj := WordProg.takeLen (.const [true]) (.dropLen j b)
  .ite (.eqW st (.const []))
    (.ite (.eqW aj bj) (.const []) (.ite bj (.const [true]) (.const [false])))
    st

/-- Equal-length lexicographic comparison program on a pair `pairWord a b`. -/
def lexLeProg : WordProg :=
  let res := WordProg.iter .fst (.const [true]) (.const []) lexLeStep
  .ite (.eqW res (.const [])) (.const [true]) res

/-- Helper: `lexLeStep` preserves a decided state (`[true]` or `[false]`) at any index offset. -/
theorem lexLeStep_decided_offset (a b : Word) (k : Nat) (val : Bool) (n : Nat) :
    loopVal (fun j st => lexLeStep.eval (pairWord (pairWord a b) (pairWord (unary (k + j)) st)))
      1 n [val] = [val] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loopVal, ih]
    simp [lexLeStep, WordProg.eval]

/-- Helper: `lexLeStep` preserves a decided state (`[true]` or `[false]`). -/
theorem lexLeStep_decided (a b : Word) (val : Bool) (n : Nat) :
    loopVal (fun j st => lexLeStep.eval (pairWord (pairWord a b) (pairWord (unary j) st))) 1 n
      [val] = [val] := by
  simpa using lexLeStep_decided_offset a b 0 val n

/-- Helper: running `n` steps of `lexLeStep` starting from offset `k` computes `lexLeEq` on the
length-`n` suffixes `a.drop k` and `b.drop k`. -/
theorem lexLeStep_suffix (a b : Word) :
    ∀ (n k : Nat), k + n = a.length → a.length = b.length →
      (let res := loopVal
        (fun j st => lexLeStep.eval (pairWord (pairWord a b) (pairWord (unary (k + j)) st)))
        1 n []
       wordToBool (if res = [] then [true] else res) = lexLeEq (a.drop k) (b.drop k))
  | 0, k, hkn, hlen => by
    have ha : a.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp [loopVal, ha, lexLeEq]
  | n + 1, k, hkn, hlen => by
    have hka : k < a.length := by omega
    have hkb : k < b.length := by omega
    have ha_drop : a.drop k = a[k] :: a.drop (k + 1) := List.drop_eq_getElem_cons hka
    have hb_drop : b.drop k = b[k] :: b.drop (k + 1) := List.drop_eq_getElem_cons hkb
    have hfn :
        (fun j st => lexLeStep.eval (pairWord (pairWord a b) (pairWord (unary (k + (j + 1))) st))) =
        (fun j st => lexLeStep.eval (pairWord (pairWord a b) (pairWord (unary (k + 1 + j)) st))) := by
      funext j st
      have : k + (j + 1) = k + 1 + j := by omega
      rw [this]
    have hstep0 :
        (lexLeStep.eval (pairWord (pairWord a b) (pairWord (unary (k + 0)) []))).take 1 =
        (if a[k] = b[k] then [] else if b[k] then [true] else [false]) := by
      simp only [Nat.add_zero, lexLeStep, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        unary_length, ha_drop, hb_drop, List.length_singleton, List.take_succ_cons, List.take_zero,
        decide_true, wordToBool_singleton, ↓reduceIte, List.cons.injEq, and_true]
      by_cases hab : a[k] = b[k]
      · simp [hab]
      · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases hb : b[k] <;> simp
    dsimp only
    rw [loopVal_succ_start, hstep0, hfn, ha_drop, hb_drop]
    by_cases hab : a[k] = b[k]
    · simp only [hab, ↓reduceIte, lexLeEq, beq_self_eq_true]
      exact lexLeStep_suffix a b n (k + 1) (by omega) hlen
    · cases hb : b[k] with
      | true =>
        have ha_f : a[k] = false := by cases ha : a[k] <;> simp_all
        have hdec := lexLeStep_decided_offset a b (k + 1) true n
        simp [ha_f, hdec, lexLeEq]
      | false =>
        have ha_t : a[k] = true := by cases ha : a[k] <;> simp_all
        have hdec := lexLeStep_decided_offset a b (k + 1) false n
        simp [ha_t, hdec, lexLeEq]

/-- `lexLeProg` accepts `pairWord a b` iff `lexLeEq a b = true` whenever `|a| = |b|`. -/
theorem accepts_lexLeProg {a b : Word} (hlen : a.length = b.length) :
    lexLeProg.accepts (pairWord a b) = lexLeEq a b := by
  have h := lexLeStep_suffix a b a.length 0 (by omega) hlen
  simpa [lexLeProg, WordProg.accepts, WordProg.eval] using h

/-- Length-lexicographic comparison program on `pairWord a b`: computes `wordLe a b`. -/
def wordLeProg (p q : WordProg) : WordProg :=
  .ite (lenLtProg p q) (.const [true])
    (.ite (lenLtProg q p) (.const [false]) (.comp lexLeProg (.pair p q)))

/-- `wordLeProg p q` accepts `x` iff `wordLe (p.eval x) (q.eval x) = true`. -/
@[simp] theorem accepts_wordLeProg (p q : WordProg) (x : Word) :
    (wordLeProg p q).accepts x = wordLe (p.eval x) (q.eval x) := by
  unfold wordLeProg wordLe
  simp only [WordProg.accepts, WordProg.eval]
  have h1 : wordToBool ((lenLtProg p q).eval x) = decide ((p.eval x).length < (q.eval x).length) :=
    accepts_lenLtProg p q x
  have h2 : wordToBool ((lenLtProg q p).eval x) = decide ((q.eval x).length < (p.eval x).length) :=
    accepts_lenLtProg q p x
  rw [h1, h2]
  by_cases hlt1 : (p.eval x).length < (q.eval x).length
  · simp [hlt1]
  · by_cases hlt2 : (q.eval x).length < (p.eval x).length
    · simp [hlt1, hlt2]
    · have hlen : (p.eval x).length = (q.eval x).length := by omega
      simp only [hlt1, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact accepts_lexLeProg hlen

/-- Pair-sorting program: computes `sortPair (p.eval x) (q.eval x)`. -/
def sortPairProg (p q : WordProg) : WordProg :=
  .ite (wordLeProg p q) (.pair p q) (.pair q p)

/-- `sortPairProg p q` evaluates to `sortPair (p.eval x) (q.eval x)`. -/
@[simp] theorem eval_sortPairProg (p q : WordProg) (x : Word) :
    (sortPairProg p q).eval x = sortPair (p.eval x) (q.eval x) := by
  unfold sortPairProg sortPair
  have h : wordToBool ((wordLeProg p q).eval x) = wordLe (p.eval x) (q.eval x) :=
    accepts_wordLeProg p q x
  simp [WordProg.eval, h]

/-! ## Section 4: Complexity Classes (`P`, `NP`, `co-NP`, `NP/poly`, `Σ_k^P`, `Π_k^P`, `PH`) -/

/-- Clocked deterministic polynomial time `P` over `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ (M : WordProg) (T : PolyBound), Clocked M T ∧ ∀ x : Word, M.accepts x = L x

/-- Clocked nondeterministic polynomial time `NP` over `WordProg`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : WordProg) (tV pW : PolyBound), Clocked V tV ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ pW.eval x.length ∧ V.accepts (pairWord x w) = true

/-- `co-NP`: languages whose complement lies in `NP`. -/
def InCoNP (L : Lang) : Prop :=
  InNP (compLang L)

/-- Nondeterministic polynomial time with polynomial advice (`NP/poly`). -/
def InNPPoly (L : Lang) : Prop :=
  ∃ (V : WordProg) (tV pA pW : PolyBound) (adv : Nat → Word),
    Clocked V tV ∧
    (∀ n : Nat, (adv n).length ≤ pA.eval n) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ pW.eval x.length ∧
        V.accepts (pairWord x (pairWord (adv x.length) w)) = true

mutual
  /-- Level `k` existential class `Σ_k^P` of the Polynomial Hierarchy. -/
  def InSigmaP : Nat → Lang → Prop
    | 0, L => InP L
    | k + 1, L =>
        ∃ (B : Lang) (p : PolyBound), InPiP k B ∧
          ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ B (pairWord x y) = true

  /-- Level `k` universal class `Π_k^P` of the Polynomial Hierarchy. -/
  def InPiP : Nat → Lang → Prop
    | 0, L => InP L
    | k + 1, L =>
        ∃ (B : Lang) (p : PolyBound), InSigmaP k B ∧
          ∀ x : Word, L x = true ↔ ∀ y : Word, y.length ≤ p.eval x.length → B (pairWord x y) = true
end

/-- The Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop :=
  ∃ k : Nat, InSigmaP k L

/-- `P` is closed under complement. -/
theorem inP_compLang {L : Lang} (hL : InP L) : InP (compLang L) := by
  obtain ⟨M, _, _, hM⟩ := hL
  obtain ⟨T', hT'⟩ := M.notB.exists_clock
  refine ⟨M.notB, T', hT', fun x => ?_⟩
  simp [compLang, hM x]

/-- `P` is closed under `WordProg` preimages. -/
theorem inP_preimage {L : Lang} (f : WordProg) (hL : InP L) :
    InP (fun x => L (f.eval x)) := by
  obtain ⟨M, _, _, hM⟩ := hL
  obtain ⟨T', hT'⟩ := (WordProg.comp M f).exists_clock
  refine ⟨.comp M f, T', hT', fun x => ?_⟩
  simpa [WordProg.accepts, WordProg.eval] using hM (f.eval x)

/-- `P` is closed under pointwise conjunction. -/
theorem inP_and {A B : Lang} (hA : InP A) (hB : InP B) :
    InP (fun x => A x && B x) := by
  obtain ⟨Ma, _, _, hMa⟩ := hA
  obtain ⟨Mb, _, _, hMb⟩ := hB
  obtain ⟨T', hT'⟩ := (Ma.andB Mb).exists_clock
  refine ⟨Ma.andB Mb, T', hT', fun x => ?_⟩
  simp [hMa x, hMb x]

/-- `Σ_0^P = P`. -/
theorem inSigmaP_zero_iff_inP (L : Lang) : InSigmaP 0 L ↔ InP L := Iff.rfl

/-- `Π_0^P = P`. -/
theorem inPiP_zero_iff_inP (L : Lang) : InPiP 0 L ↔ InP L := Iff.rfl

/-- `Σ_1^P = NP`. -/
theorem inSigmaP_one_iff_inNP (L : Lang) : InSigmaP 1 L ↔ InNP L := by
  constructor
  · rintro ⟨B, p, hB, hL⟩
    obtain ⟨V, tV, htV, hV⟩ := hB
    refine ⟨V, tV, p, htV, fun x => ?_⟩
    rw [hL x]
    simp only [hV]
  · rintro ⟨V, tV, p, htV, hL⟩
    refine ⟨fun z => V.accepts z, p, ⟨V, tV, htV, fun _ => rfl⟩, hL⟩

/-- Universal-verifier characterization of `co-NP`. -/
theorem inCoNP_iff_forall (L : Lang) :
    InCoNP L ↔
      ∃ (V : WordProg) (tV pW : PolyBound), Clocked V tV ∧
        ∀ x : Word, L x = true ↔
          ∀ w : Word, w.length ≤ pW.eval x.length → V.accepts (pairWord x w) = true := by
  constructor
  · rintro ⟨V, _, pW, _, hV⟩
    obtain ⟨tV', htV'⟩ := V.notB.exists_clock
    refine ⟨V.notB, tV', pW, htV', fun x => ?_⟩
    have hx := hV x
    simp only [compLang, Bool.not_eq_true'] at hx
    constructor
    · intro hLx w hw
      rw [WordProg.accepts_notB, Bool.not_eq_true']
      by_contra hacc
      have haccT : V.accepts (pairWord x w) = true := by
        cases hv : V.accepts (pairWord x w) <;> simp_all
      have hfalse : L x = false := hx.mpr ⟨w, hw, haccT⟩
      rw [hLx] at hfalse
      cases hfalse
    · intro hall
      cases hLx : L x with
      | true => rfl
      | false =>
        obtain ⟨w, hw, hacc⟩ := hx.mp hLx
        have hbad := hall w hw
        rw [WordProg.accepts_notB, hacc] at hbad
        cases hbad
  · rintro ⟨V, _, pW, _, hV⟩
    obtain ⟨tV', htV'⟩ := V.notB.exists_clock
    refine ⟨V.notB, tV', pW, htV', fun x => ?_⟩
    have hx := hV x
    simp only [compLang, Bool.not_eq_true']
    constructor
    · intro hLx
      by_contra hno
      push Not at hno
      have hall : ∀ w : Word, w.length ≤ pW.eval x.length → V.accepts (pairWord x w) = true := by
        intro w hw
        have hne := hno w hw
        rw [WordProg.accepts_notB] at hne
        cases hv : V.accepts (pairWord x w) <;> simp_all
      have hT : L x = true := hx.mpr hall
      rw [hLx] at hT
      cases hT
    · rintro ⟨w, hw, hacc⟩
      rw [WordProg.accepts_notB, Bool.not_eq_true'] at hacc
      cases hLx : L x with
      | false => rfl
      | true =>
        have hT := (hx.mp hLx) w hw
        rw [hT] at hacc
        cases hacc

/-- `Π_1^P = co-NP`. -/
theorem inPiP_one_iff_inCoNP (L : Lang) : InPiP 1 L ↔ InCoNP L := by
  rw [inCoNP_iff_forall]
  constructor
  · rintro ⟨B, p, hB, hL⟩
    obtain ⟨V, tV, htV, hV⟩ := hB
    refine ⟨V, tV, p, htV, fun x => ?_⟩
    rw [hL x]
    simp only [hV]
  · rintro ⟨V, tV, p, htV, hL⟩
    refine ⟨fun z => V.accepts z, p, ⟨V, tV, htV, fun _ => rfl⟩, hL⟩

/-- Complement duality across all levels of the Polynomial Hierarchy:
`L̄ ∈ Σ_k^P ↔ L ∈ Π_k^P` and `L̄ ∈ Π_k^P ↔ L ∈ Σ_k^P`. -/
theorem ph_compLang_duality :
    ∀ k : Nat, (∀ L : Lang, InSigmaP k (compLang L) ↔ InPiP k L) ∧
      (∀ L : Lang, InPiP k (compLang L) ↔ InSigmaP k L)
  | 0 =>
    ⟨fun L => ⟨fun h => by rw [← compLang_compLang L]; exact inP_compLang h, fun h => inP_compLang h⟩,
     fun L => ⟨fun h => by rw [← compLang_compLang L]; exact inP_compLang h, fun h => inP_compLang h⟩⟩
  | k + 1 => by
    obtain ⟨ihS, ihP⟩ := ph_compLang_duality k
    have hS : ∀ L : Lang, InSigmaP (k + 1) (compLang L) ↔ InPiP (k + 1) L := by
      intro L
      constructor
      · rintro ⟨B, p, hB, hL⟩
        have hBc : InSigmaP k (compLang B) := by
          have h1 : InPiP k (compLang (compLang B)) := by simpa using hB
          exact (ihP (compLang B)).mp h1
        refine ⟨compLang B, p, hBc, fun x => ?_⟩
        have hx := hL x
        simp only [compLang, Bool.not_eq_true'] at hx ⊢
        constructor
        · intro hLx y hy
          by_contra hby
          have hbyT : B (pairWord x y) = true := by
            cases hv : B (pairWord x y) <;> simp_all
          have hfalse := hx.mpr ⟨y, hy, hbyT⟩
          rw [hLx] at hfalse; cases hfalse
        · intro hall
          cases hLx : L x with
          | true => rfl
          | false =>
            obtain ⟨y, hy, hby⟩ := hx.mp hLx
            have hbad := hall y hy
            rw [hby] at hbad; cases hbad
      · rintro ⟨B, p, hB, hL⟩
        refine ⟨compLang B, p, (ihP B).mpr hB, fun x => ?_⟩
        have hx := hL x
        simp only [compLang, Bool.not_eq_true']
        constructor
        · intro hLx
          by_contra hno
          push Not at hno
          have hall : ∀ y : Word, y.length ≤ p.eval x.length → B (pairWord x y) = true := by
            intro y hy
            have hne := hno y hy
            cases hv : B (pairWord x y) <;> simp_all
          have hT := hx.mpr hall
          rw [hLx] at hT; cases hT
        · rintro ⟨y, hy, hby⟩
          cases hLx : L x with
          | false => rfl
          | true =>
            have hT := (hx.mp hLx) y hy
            rw [hT] at hby; cases hby
    refine ⟨hS, fun L => ?_⟩
    have := hS (compLang L)
    simpa using this.symm

/-- `InSigmaP k (compLang L) ↔ InPiP k L`. -/
theorem inSigmaP_compLang_iff_inPiP (k : Nat) (L : Lang) :
    InSigmaP k (compLang L) ↔ InPiP k L :=
  (ph_compLang_duality k).1 L

/-- `InPiP k (compLang L) ↔ InSigmaP k L`. -/
theorem inPiP_compLang_iff_inSigmaP (k : Nat) (L : Lang) :
    InPiP k (compLang L) ↔ InSigmaP k L :=
  (ph_compLang_duality k).2 L

/-- Explicit two-block `∃ u ∀ v` characterization of `Σ_2^P`. -/
theorem inSigmaP2_iff_explicit (L : Lang) :
    InSigmaP 2 L ↔
      ∃ (V : WordProg) (tV pu pv : PolyBound), Clocked V tV ∧
        ∀ x : Word, L x = true ↔
          ∃ u : Word, u.length ≤ pu.eval x.length ∧
            ∀ v : Word, v.length ≤ pv.eval x.length →
              V.accepts (pairWord x (pairWord u v)) = true := by
  constructor
  · rintro ⟨B, pu, hB, hL⟩
    obtain ⟨V₀, _, pv₀, _, hB_eq⟩ := (inPiP_one_iff_inCoNP B).mp hB |> (inCoNP_iff_forall B).mp
    let pairLenB : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add (PolyBound.const 1)).add pu
    let pv : PolyBound := pv₀.comp pairLenB
    let xP := WordProg.fst
    let uP := WordProg.comp .fst .snd
    let vP := WordProg.comp .snd .snd
    let xuP := WordProg.pair xP uP
    let V : WordProg :=
      (lenLeProg vP (polyLenProg pv₀ xuP)).impB (.comp V₀ (.pair xuP vP))
    obtain ⟨tV, htV⟩ := V.exists_clock
    have hV_acc : ∀ x u v : Word,
        V.accepts (pairWord x (pairWord u v)) =
          (!decide (v.length ≤ pv₀.eval (pairWord x u).length) ||
            V₀.accepts (pairWord (pairWord x u) v)) := by
      intro x u v
      simp only [V, WordProg.accepts_impB, accepts_lenLeProg, eval_polyLenProg, unary_length]
      simp [xP, uP, vP, xuP, WordProg.accepts, WordProg.eval]
    refine ⟨V, tV, pu, pv, htV, fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨u, hu, hBu⟩
      refine ⟨u, hu, fun v _ => ?_⟩
      rw [hV_acc x u v]
      by_cases hv : v.length ≤ pv₀.eval (pairWord x u).length
      · rw [decide_eq_true hv, (hB_eq (pairWord x u)).mp hBu v hv]; rfl
      · rw [decide_eq_false hv]; rfl
    · rintro ⟨u, hu, hall⟩
      refine ⟨u, hu, (hB_eq (pairWord x u)).mpr fun v hv => ?_⟩
      have hlen : (pairWord x u).length ≤ pairLenB.eval x.length := by
        rw [pairWord_length]
        have hx : 2 * x.length ≤ ((PolyBound.const 2).mul PolyBound.lin).eval x.length :=
          PolyBound.mul_le (PolyBound.const_le 2 x.length) (PolyBound.id_le x.length)
        exact PolyBound.add_le (PolyBound.add_le hx (PolyBound.const_le 1 x.length)) hu
      have hv' : v.length ≤ pv.eval x.length := hv.trans (PolyBound.comp_le hlen)
      have hacc := hall v hv'
      rw [hV_acc x u v, decide_eq_true hv] at hacc
      simpa using hacc
  · rintro ⟨V, _, pu, pv, _, hL⟩
    let xP := WordProg.comp .fst .fst
    let uP := WordProg.comp .snd .fst
    let vP := WordProg.snd
    let V' : WordProg :=
      (lenLeProg vP (polyLenProg pv xP)).impB (.comp V (.pair xP (.pair uP vP)))
    obtain ⟨tV', htV'⟩ := V'.exists_clock
    have hV'_acc : ∀ z v : Word,
        V'.accepts (pairWord z v) =
          (!decide (v.length ≤ pv.eval (fstWord z).length) ||
            V.accepts (pairWord (fstWord z) (pairWord (sndWord z) v))) := by
      intro z v
      simp only [V', WordProg.accepts_impB, accepts_lenLeProg, eval_polyLenProg, unary_length]
      simp [xP, uP, vP, WordProg.accepts, WordProg.eval]
    let B : Lang := fun z =>
      haveI := Classical.propDecidable
      decide (∀ v : Word, v.length ≤ pv.eval (fstWord z).length →
        V.accepts (pairWord (fstWord z) (pairWord (sndWord z) v)) = true)
    have hB : InPiP 1 B := by
      rw [inPiP_one_iff_inCoNP, inCoNP_iff_forall]
      refine ⟨V', tV', pv, htV', fun z => ?_⟩
      simp only [B, decide_eq_true_eq]
      constructor
      · intro hall v _
        rw [hV'_acc z v]
        by_cases hv : v.length ≤ pv.eval (fstWord z).length
        · rw [decide_eq_true hv, hall v hv]; rfl
        · rw [decide_eq_false hv]; rfl
      · intro hall v hv
        have hle : v.length ≤ pv.eval z.length := hv.trans (pv.mono (fstWord_length_le z))
        have hacc := hall v hle
        rw [hV'_acc z v, decide_eq_true hv] at hacc
        simpa using hacc
    refine ⟨B, pu, hB, fun x => ?_⟩
    rw [hL x]
    simp [B]

/-- Explicit two-block `∀ u ∃ v` characterization of `Π_2^P`. -/
theorem inPiP2_iff_explicit (L : Lang) :
    InPiP 2 L ↔
      ∃ (V : WordProg) (tV pu pv : PolyBound), Clocked V tV ∧
        ∀ x : Word, L x = true ↔
          ∀ u : Word, u.length ≤ pu.eval x.length →
            ∃ v : Word, v.length ≤ pv.eval x.length ∧
              V.accepts (pairWord x (pairWord u v)) = true := by
  rw [← inSigmaP_compLang_iff_inPiP, inSigmaP2_iff_explicit]
  constructor
  · rintro ⟨V, _, pu, pv, _, hL⟩
    obtain ⟨tV', htV'⟩ := V.notB.exists_clock
    refine ⟨V.notB, tV', pu, pv, htV', fun x => ?_⟩
    have hx := hL x
    simp only [compLang, Bool.not_eq_true'] at hx
    constructor
    · intro hLx u hu
      by_contra hno
      push Not at hno
      have hall : ∀ v : Word, v.length ≤ pv.eval x.length →
          V.accepts (pairWord x (pairWord u v)) = true := by
        intro v hv
        have hne := hno v hv
        rw [WordProg.accepts_notB] at hne
        cases hv' : V.accepts (pairWord x (pairWord u v)) <;> simp_all
      have hfalse := hx.mpr ⟨u, hu, hall⟩
      rw [hLx] at hfalse; cases hfalse
    · intro hall
      cases hLx : L x with
      | true => rfl
      | false =>
        obtain ⟨u, hu, hvu⟩ := hx.mp hLx
        obtain ⟨v, hv, hacc⟩ := hall u hu
        rw [WordProg.accepts_notB, hvu v hv] at hacc
        cases hacc
  · rintro ⟨V, _, pu, pv, _, hL⟩
    obtain ⟨tV', htV'⟩ := V.notB.exists_clock
    refine ⟨V.notB, tV', pu, pv, htV', fun x => ?_⟩
    have hx := hL x
    simp only [compLang, Bool.not_eq_true']
    constructor
    · intro hLx
      by_contra hno
      push Not at hno
      have hall : ∀ u : Word, u.length ≤ pu.eval x.length →
          ∃ v : Word, v.length ≤ pv.eval x.length ∧
            V.accepts (pairWord x (pairWord u v)) = true := by
        intro u hu
        obtain ⟨v, hv, hne⟩ := hno u hu
        rw [WordProg.accepts_notB] at hne
        refine ⟨v, hv, ?_⟩
        cases hv' : V.accepts (pairWord x (pairWord u v)) <;> simp_all
      have hT := hx.mpr hall
      rw [hLx] at hT; cases hT
    · rintro ⟨u, hu, hvu⟩
      cases hLx : L x with
      | false => rfl
      | true =>
        obtain ⟨v, hv, hacc⟩ := (hx.mp hLx) u hu
        have hbad := hvu v hv
        rw [WordProg.accepts_notB, hacc] at hbad
        cases hbad

/-! ## Section 5: Multivalued Functions (`NPMV`, `NPSV`), Refinement, and Selectivity -/

/-- A partial multivalued function on binary words, represented by its input–output graph. -/
abbrev MVFun : Type := Word → Word → Prop

/-- Domain of definition of a multivalued function. -/
def Dom (f : MVFun) (x : Word) : Prop :=
  ∃ z : Word, f x z

/-- Single-valuedness: every input has at most one output value. -/
def SingleValued (f : MVFun) : Prop :=
  ∀ x z₁ z₂ : Word, f x z₁ → f x z₂ → z₁ = z₂

/-- Refinement (`g ⊆_c f`): `g` is defined everywhere `f` is defined and only produces values
allowed by `f`. -/
def Refines (g f : MVFun) : Prop :=
  (∀ x : Word, Dom f x → Dom g x) ∧ (∀ x z : Word, g x z → f x z)

/-- A refinement preserves the exact domain of definition. -/
theorem Refines.dom_iff {g f : MVFun} (h : Refines g f) (x : Word) : Dom g x ↔ Dom f x :=
  ⟨fun ⟨z, hz⟩ => ⟨z, h.2 x z hz⟩, h.1 x⟩

/-- `NPMV`: multivalued functions computed by clocked nondeterministic word transducers. -/
def InNPMV (f : MVFun) : Prop :=
  ∃ (G : WordProg) (tG pW : PolyBound), Clocked G tG ∧
    ∀ x z : Word, f x z ↔
      ∃ w : Word, w.length ≤ pW.eval x.length ∧ decodeOption (G.eval (pairWord x w)) = some z

/-- `NPSV`: single-valued functions in `NPMV`. -/
def InNPSV (g : MVFun) : Prop :=
  InNPMV g ∧ SingleValued g

/-- Symmetry of a two-argument multivalued function on paired inputs. -/
def IsSymmetricMVFun (g : MVFun) : Prop :=
  ∀ x y z : Word, g (pairWord x y) z ↔ g (pairWord y x) z

/-- The pair-selector multivalued function for a language `L`: on `(x, y)` it outputs `x` if
`x ∈ L` and `y` if `y ∈ L` (both if both lie in `L`, none if neither does). -/
def pairSel (L : Lang) : MVFun :=
  fun p z => (z = fstWord p ∧ L (fstWord p) = true) ∨ (z = sndWord p ∧ L (sndWord p) = true)

/-- For every `L ∈ NP`, its pair-selector multivalued function `pairSel L` lies in `NPMV`. -/
theorem pairSel_inNPMV {L : Lang} (hL : InNP L) : InNPMV (pairSel L) := by
  obtain ⟨V, _, pV, _, hV⟩ := hL
  let pP := WordProg.fst
  let wP := WordProg.snd
  let flagP := WordProg.comp .fst wP
  let witP := WordProg.comp .snd wP
  let candP := WordProg.ite flagP (.comp .snd pP) (.comp .fst pP)
  let G : WordProg :=
    .ite ((lenLeProg witP (polyLenProg pV candP)).andB (.comp V (.pair candP witP)))
      (.app (.const [true]) candP)
      (.const [])
  obtain ⟨tG, htG⟩ := G.exists_clock
  let pW : PolyBound := (PolyBound.const 3).add pV
  have hG_eval : ∀ p w : Word,
      let c := if wordToBool (fstWord w) then sndWord p else fstWord p
      G.eval (pairWord p w) =
        if (decide ((sndWord w).length ≤ pV.eval c.length) && V.accepts (pairWord c (sndWord w))) = true
        then true :: c
        else [] := by
    intro p w
    have hcand : candP.eval (pairWord p w) =
        if wordToBool (fstWord w) then sndWord p else fstWord p := by
      simp [candP, flagP, pP, wP, WordProg.eval]
    have hcond :
        ((lenLeProg witP (polyLenProg pV candP)).andB (.comp V (.pair candP witP))).accepts
          (pairWord p w) =
        (decide ((sndWord w).length ≤ pV.eval (candP.eval (pairWord p w)).length) &&
          V.accepts (pairWord (candP.eval (pairWord p w)) (sndWord w))) := by
      simp only [WordProg.accepts_andB, accepts_lenLeProg, eval_polyLenProg, unary_length]
      simp [witP, wP, WordProg.accepts, WordProg.eval]
    change (if ((lenLeProg witP (polyLenProg pV candP)).andB (.comp V (.pair candP witP))).accepts
        (pairWord p w) = true
      then [true] ++ candP.eval (pairWord p w)
      else []) = _
    rw [hcond, hcand]
    rfl
  refine ⟨G, tG, pW, htG, fun p z => ?_⟩
  constructor
  · rintro (⟨rfl, h1⟩ | ⟨rfl, h2⟩)
    · obtain ⟨v, hv, hacc⟩ := (hV (fstWord p)).mp h1
      refine ⟨pairWord [] v, ?_, ?_⟩
      · rw [pairWord_length]
        have hv' : v.length ≤ pV.eval p.length := hv.trans (pV.mono (fstWord_length_le p))
        have htot : 3 + v.length ≤ pW.eval p.length :=
          PolyBound.add_le (PolyBound.const_le 3 p.length) hv'
        simp only [List.length_nil]
        omega
      · rw [hG_eval p (pairWord [] v)]
        simp [hv, hacc]
    · obtain ⟨v, hv, hacc⟩ := (hV (sndWord p)).mp h2
      refine ⟨pairWord [true] v, ?_, ?_⟩
      · rw [pairWord_length]
        have hv' : v.length ≤ pV.eval p.length := hv.trans (pV.mono (sndWord_length_le p))
        have htot : 3 + v.length ≤ pW.eval p.length :=
          PolyBound.add_le (PolyBound.const_le 3 p.length) hv'
        simp only [List.length_singleton]
        omega
      · rw [hG_eval p (pairWord [true] v)]
        simp [hv, hacc]
  · rintro ⟨w, _, hG⟩
    rw [hG_eval p w] at hG
    cases hfl : wordToBool (fstWord w)
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hG
      split at hG
      · rename_i hcond
        simp only [decodeOption_cons_true, Option.some.injEq] at hG
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact Or.inl ⟨hG.symm, (hV (fstWord p)).mpr ⟨sndWord w, hcond.1, hcond.2⟩⟩
      · simp at hG
    · simp only [hfl, ↓reduceIte] at hG
      split at hG
      · rename_i hcond
        simp only [decodeOption_cons_true, Option.some.injEq] at hG
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact Or.inr ⟨hG.symm, (hV (sndWord p)).mpr ⟨sndWord w, hcond.1, hcond.2⟩⟩
      · simp at hG

/-- `g` is an `NPSV`-selector for `L`: `g ∈ NPSV`, `g(x, y)` is defined whenever `x ∈ L ∨ y ∈ L`,
and every output of `g(x, y)` belongs to `{x, y} ∩ L`. -/
def IsNPSVSelector (L : Lang) (g : MVFun) : Prop :=
  InNPSV g ∧
  (∀ x y : Word, (L x = true ∨ L y = true) → Dom g (pairWord x y)) ∧
  (∀ x y z : Word, g (pairWord x y) z → (z = x ∧ L x = true) ∨ (z = y ∧ L y = true))

/-- A language `L` is `NPSV`-selective when it admits an `NPSV`-selector. -/
def InNPSVSelective (L : Lang) : Prop :=
  ∃ g : MVFun, IsNPSVSelector L g

/-- **HNOS (1996), Step 1 (`NPMV ⊆_c NPSV → NP ⊆ NPSV-sel`).** If every `NPMV` function has an
`NPSV` refinement, then every `NP` language is `NPSV`-selective. -/
theorem hnos96_npmv_refines_npsv_implies_all_np_npsv_selective
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    ∀ L : Lang, InNP L → InNPSVSelective L := by
  intro L hL
  obtain ⟨g, hg, href⟩ := hRef (pairSel L) (pairSel_inNPMV hL)
  refine ⟨g, hg, ?_, ?_⟩
  · intro x y hxy
    apply href.1 (pairWord x y)
    rcases hxy with hx | hy
    · exact ⟨x, Or.inl ⟨by simp, by simpa using hx⟩⟩
    · exact ⟨y, Or.inr ⟨by simp, by simpa using hy⟩⟩
  · intro x y z hgz
    have hps := href.2 (pairWord x y) z hgz
    simpa [pairSel] using hps

/-- **Symmetry normalization for `NPSV`-selectors.** Every `NPSV`-selective language admits a
*symmetric* `NPSV`-selector (`g (pairWord x y) z ↔ g (pairWord y x) z`), obtained by sorting the
pair `(x, y)` under the `WordProg`-computable linear order `wordLe` before invoking the selector. -/
theorem npsv_selector_symmetrize {L : Lang} (hSel : InNPSVSelective L) :
    ∃ g : MVFun, IsNPSVSelector L g ∧ IsSymmetricMVFun g := by
  obtain ⟨g₀, ⟨⟨G₀, _, pW₀, _, hG₀⟩, hSV₀⟩, hDom₀, hOut₀⟩ := hSel
  let gSym : MVFun := fun p z => g₀ (sortPair (fstWord p) (sndWord p)) z
  let pP := WordProg.fst
  let wP := WordProg.snd
  let spP := sortPairProg (.comp .fst pP) (.comp .snd pP)
  let G : WordProg :=
    .ite (lenLeProg wP (polyLenProg pW₀ spP)) (.comp G₀ (.pair spP wP)) (.const [])
  obtain ⟨tG, htG⟩ := G.exists_clock
  let lenBound : PolyBound := ((PolyBound.const 6).mul PolyBound.lin).add (PolyBound.const 1)
  let pW : PolyBound := pW₀.comp lenBound
  have hNPMV : InNPMV gSym := by
    refine ⟨G, tG, pW, htG, fun p z => ?_⟩
    have hspLen : (sortPair (fstWord p) (sndWord p)).length ≤ lenBound.eval p.length := by
      have h1 := sortPair_length_le (fstWord p) (sndWord p)
      have h2 := fstWord_length_le p
      have h3 := sndWord_length_le p
      have h6 : 6 * p.length ≤ ((PolyBound.const 6).mul PolyBound.lin).eval p.length :=
        PolyBound.mul_le (PolyBound.const_le 6 p.length) (PolyBound.id_le p.length)
      have htot : 6 * p.length + 1 ≤ lenBound.eval p.length :=
        PolyBound.add_le h6 (PolyBound.const_le 1 p.length)
      omega
    have hG_eval : ∀ w : Word,
        G.eval (pairWord p w) =
          if w.length ≤ pW₀.eval (sortPair (fstWord p) (sndWord p)).length
          then G₀.eval (pairWord (sortPair (fstWord p) (sndWord p)) w)
          else [] := by
      intro w
      have hcond : (lenLeProg wP (polyLenProg pW₀ spP)).accepts (pairWord p w) =
          decide (w.length ≤ pW₀.eval (sortPair (fstWord p) (sndWord p)).length) := by
        simp only [accepts_lenLeProg, eval_polyLenProg, unary_length]
        simp [wP, spP, pP, WordProg.eval]
      change (if (lenLeProg wP (polyLenProg pW₀ spP)).accepts (pairWord p w) = true
        then G₀.eval (pairWord (spP.eval (pairWord p w)) (wP.eval (pairWord p w)))
        else []) = _
      rw [hcond]
      simp [spP, pP, wP, WordProg.eval]
    constructor
    · intro hgz
      obtain ⟨w, hw, hdec⟩ := (hG₀ (sortPair (fstWord p) (sndWord p)) z).mp hgz
      refine ⟨w, hw.trans (PolyBound.comp_le hspLen), ?_⟩
      rw [hG_eval w]
      simpa [hw] using hdec
    · rintro ⟨w, _, hdec⟩
      rw [hG_eval w] at hdec
      split at hdec
      · rename_i hw
        exact (hG₀ (sortPair (fstWord p) (sndWord p)) z).mpr ⟨w, hw, hdec⟩
      · simp at hdec
  have hSV : SingleValued gSym :=
    fun p z₁ z₂ h1 h2 => hSV₀ (sortPair (fstWord p) (sndWord p)) z₁ z₂ h1 h2
  have hDom : ∀ x y : Word, (L x = true ∨ L y = true) → Dom gSym (pairWord x y) := by
    intro x y hxy
    simp only [Dom, gSym, fstWord_pairWord, sndWord_pairWord]
    rcases sortPair_eq_or x y with h | h <;> rw [h]
    · exact hDom₀ x y hxy
    · exact hDom₀ y x hxy.symm
  have hOut : ∀ x y z : Word, gSym (pairWord x y) z →
      (z = x ∧ L x = true) ∨ (z = y ∧ L y = true) := by
    intro x y z hgz
    simp only [gSym, fstWord_pairWord, sndWord_pairWord] at hgz
    rcases sortPair_eq_or x y with h | h <;> rw [h] at hgz
    · exact hOut₀ x y z hgz
    · exact (hOut₀ y x z hgz).symm
  have hSym : IsSymmetricMVFun gSym := by
    intro x y z
    simp only [gSym, fstWord_pairWord, sndWord_pairWord, sortPair_comm x y]
  exact ⟨gSym, ⟨⟨hNPMV, hSV⟩, hDom, hOut⟩, hSym⟩

/-- `P`-selectivity: there exists a clocked `WordProg` selector `f` choosing from `{x, y}` and
landing inside `L` whenever at least one of `x, y` belongs to `L`. -/
def InPSelective (L : Lang) : Prop :=
  ∃ (f : WordProg) (T : PolyBound), Clocked f T ∧
    (∀ x y : Word, f.eval (pairWord x y) = x ∨ f.eval (pairWord x y) = y) ∧
    (∀ x y : Word, (L x = true ∨ L y = true) → L (f.eval (pairWord x y)) = true)

/-- Every `P`-selective language in `NP` is `NPSV`-selective. -/
theorem inPSelective_implies_inNPSVSelective {L : Lang} (hNP : InNP L) (hPSel : InPSelective L) :
    InNPSVSelective L := by
  obtain ⟨V, _, pV, _, hV⟩ := hNP
  obtain ⟨f, tf, htf, hfChoice, hfMem⟩ := hPSel
  let g : MVFun := fun p z => z = f.eval p ∧ L z = true
  let pP := WordProg.fst
  let wP := WordProg.snd
  let zP := WordProg.comp f pP
  let G : WordProg :=
    .ite ((lenLeProg wP (polyLenProg pV zP)).andB (.comp V (.pair zP wP)))
      (.app (.const [true]) zP)
      (.const [])
  obtain ⟨tG, htG⟩ := G.exists_clock
  let pW : PolyBound := pV.comp tf
  have hNPMV : InNPMV g := by
    refine ⟨G, tG, pW, htG, fun p z => ?_⟩
    have hfzLen : (f.eval p).length ≤ tf.eval p.length := (f.eval_length_le_cost p).trans (htf p)
    have hG_eval : ∀ w : Word,
        G.eval (pairWord p w) =
          if (decide (w.length ≤ pV.eval (f.eval p).length) &&
              V.accepts (pairWord (f.eval p) w)) = true
          then true :: f.eval p
          else [] := by
      intro w
      have hcond :
          ((lenLeProg wP (polyLenProg pV zP)).andB (.comp V (.pair zP wP))).accepts (pairWord p w) =
          (decide (w.length ≤ pV.eval (f.eval p).length) && V.accepts (pairWord (f.eval p) w)) := by
        simp only [WordProg.accepts_andB, accepts_lenLeProg, eval_polyLenProg, unary_length]
        simp [wP, zP, pP, WordProg.accepts, WordProg.eval]
      change (if ((lenLeProg wP (polyLenProg pV zP)).andB (.comp V (.pair zP wP))).accepts
          (pairWord p w) = true
        then [true] ++ zP.eval (pairWord p w)
        else []) = _
      rw [hcond]
      simp [zP, pP, WordProg.eval]
    constructor
    · rintro ⟨rfl, hLf⟩
      obtain ⟨w, hw, hacc⟩ := (hV (f.eval p)).mp hLf
      refine ⟨w, hw.trans (PolyBound.comp_le hfzLen), ?_⟩
      rw [hG_eval w]
      simp [hw, hacc]
    · rintro ⟨w, _, hdec⟩
      rw [hG_eval w] at hdec
      split at hdec
      · rename_i hcond
        simp only [decodeOption_cons_true, Option.some.injEq] at hdec
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hdec.symm, (hV (f.eval p)).mpr ⟨w, hcond.1, hcond.2⟩ |> fun h => hdec ▸ h⟩
      · simp at hdec
  refine ⟨g, ⟨hNPMV, fun p z₁ z₂ h1 h2 => h1.1.trans h2.1.symm⟩, ?_, ?_⟩
  · intro x y hxy
    exact ⟨f.eval (pairWord x y), rfl, hfMem x y hxy⟩
  · intro x y z ⟨hz, hLz⟩
    rw [hz]
    rcases hfChoice x y with h | h
    · exact Or.inl ⟨h, by simpa [hz, h] using hLz⟩
    · exact Or.inr ⟨h, by simpa [hz, h] using hLz⟩

/-- Every language in `P` is `P`-selective. -/
theorem inP_implies_inPSelective {L : Lang} (hP : InP L) : InPSelective L := by
  obtain ⟨M, _, _, hM⟩ := hP
  let f : WordProg := .ite (.comp M .fst) .fst .snd
  obtain ⟨T, hT⟩ := f.exists_clock
  refine ⟨f, T, hT, ?_, ?_⟩
  · intro x y
    simp only [f, WordProg.eval, fstWord_pairWord, sndWord_pairWord]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro x y hxy
    have hcond : wordToBool (M.eval x) = L x := hM x
    simp only [f, WordProg.eval, fstWord_pairWord, sndWord_pairWord, hcond]
    rcases hxy with hx | hy
    · simp [hx]
    · split
      · assumption
      · exact hy

/-- Every language in `P` is in `NP`. -/
theorem inP_subset_inNP {L : Lang} (hP : InP L) : InNP L := by
  obtain ⟨M, _, _, hM⟩ := hP
  let V : WordProg := .comp M .fst
  obtain ⟨tV, htV⟩ := V.exists_clock
  refine ⟨V, tV, PolyBound.const 0, htV, fun x => ?_⟩
  have hV_acc : ∀ w : Word, V.accepts (pairWord x w) = L x := fun w => by
    simpa [V, WordProg.accepts, WordProg.eval] using hM x
  constructor
  · intro hLx
    exact ⟨[], by simp, by rw [hV_acc]; exact hLx⟩
  · rintro ⟨w, _, hacc⟩
    rwa [hV_acc] at hacc

/-- Every language in `P` is `NPSV`-selective. -/
theorem inP_implies_inNPSVSelective {L : Lang} (hP : InP L) : InNPSVSelective L :=
  inPSelective_implies_inNPSVSelective (inP_subset_inNP hP) (inP_implies_inPSelective hP)

/-! ## Section 6: Finite Tournament Dominating-Set Lemma -/

/-- Double-counting identity for a symmetric total choice function on a finite set `S`:
twice the sum of cover sizes `|{x ∈ S | sel x d = x}|` over `d ∈ S` is at least
`S.card * (S.card + 1)`. -/
theorem tournament_sum_cover_ge {α : Type*} [DecidableEq α] (S : Finset α)
    (sel : α → α → α)
    (hsel : ∀ x ∈ S, ∀ y ∈ S, (sel x y = x ∨ sel x y = y) ∧ sel x y = sel y x) :
    S.card * (S.card + 1) ≤
      2 * ∑ d ∈ S, (S.filter (fun x => sel x d = x)).card := by
  have h1 : ∀ d ∈ S, (S.filter (fun x => sel x d = x)).card =
      ∑ x ∈ S, if sel x d = x then 1 else 0 := fun d _ =>
    Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1]
  have hswap :
      ∑ d ∈ S, ∑ x ∈ S, (if sel x d = x then (1 : Nat) else 0) =
      ∑ d ∈ S, ∑ x ∈ S, (if sel d x = d then (1 : Nat) else 0) :=
    Finset.sum_comm
  have h2 : 2 * ∑ d ∈ S, ∑ x ∈ S, (if sel x d = x then (1 : Nat) else 0) =
      ∑ d ∈ S, ∑ x ∈ S,
        ((if sel x d = x then (1 : Nat) else 0) + (if sel d x = d then 1 else 0)) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
  rw [h2]
  have hpair :
      ∑ d ∈ S, ∑ x ∈ S, (if d = x then (2 : Nat) else 1) ≤
      ∑ d ∈ S, ∑ x ∈ S,
        ((if sel x d = x then (1 : Nat) else 0) + (if sel d x = d then 1 else 0)) := by
    refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hchoice, hsym⟩ := hsel x hx d hd
    by_cases hdx : d = x
    · subst hdx
      have hself : sel d d = d := by rcases hchoice with h | h <;> exact h
      simp [hself]
    · simp only [hdx, ↓reduceIte]
      rcases hchoice with h | h
      · simp [h]
      · have h' : sel d x = d := by rw [← hsym]; exact h
        simp [h']
  have hdiag : ∑ d ∈ S, ∑ x ∈ S, (if d = x then (2 : Nat) else 1) = S.card * (S.card + 1) := by
    have hinner : ∀ d ∈ S, ∑ x ∈ S, (if d = x then (2 : Nat) else 1) = S.card + 1 := by
      intro d hd
      have hsplit : ∀ x ∈ S, (if d = x then (2 : Nat) else 1) = 1 + (if d = x then 1 else 0) := by
        intro x _; split <;> rfl
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp [hd]
    rw [Finset.sum_congr rfl hinner]
    simp
  omega

/-- Every nonempty finite tournament admits a vertex covering at least half of the vertices
(specifically `2 * |cov| ≥ |S| + 1`). -/
theorem tournament_exists_half_cover {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (sel : α → α → α)
    (hsel : ∀ x ∈ S, ∀ y ∈ S, (sel x y = x ∨ sel x y = y) ∧ sel x y = sel y x) :
    ∃ d ∈ S, S.card + 1 ≤ 2 * (S.filter (fun x => sel x d = x)).card := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image S
    (fun d => (S.filter (fun x => sel x d = x)).card) hS
  refine ⟨d, hd, ?_⟩
  have hsum := tournament_sum_cover_ge S sel hsel
  have hle : ∑ u ∈ S, (S.filter (fun x => sel x u = x)).card ≤
      S.card * (S.filter (fun x => sel x d = x)).card := by
    calc ∑ u ∈ S, (S.filter (fun x => sel x u = x)).card
        ≤ ∑ _u ∈ S, (S.filter (fun x => sel x d = x)).card :=
          Finset.sum_le_sum fun u hu => hmax u hu
      _ = S.card * (S.filter (fun x => sel x d = x)).card := by simp
  have hmul : S.card * (S.card + 1) ≤ S.card * (2 * (S.filter (fun x => sel x d = x)).card) := by
    calc S.card * (S.card + 1)
        ≤ 2 * ∑ u ∈ S, (S.filter (fun x => sel x u = x)).card := hsum
      _ ≤ 2 * (S.card * (S.filter (fun x => sel x d = x)).card) := Nat.mul_le_mul_left 2 hle
      _ = S.card * (2 * (S.filter (fun x => sel x d = x)).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hS.card_pos

/-- **Finite Tournament Dominating-Set Lemma.** Every finite set `S` equipped with a symmetric
total choice function `sel` admits a dominating subset `D ⊆ S` of cardinality at most
`Nat.log 2 S.card + 1` such that every `x ∈ S` either lies in `D` or satisfies `sel x d = x` for
some `d ∈ D`. -/
theorem tournament_exists_log_dominating_set {α : Type*} [DecidableEq α] :
    ∀ (N : Nat) (S : Finset α) (sel : α → α → α),
      S.card ≤ N →
      (∀ x ∈ S, ∀ y ∈ S, (sel x y = x ∨ sel x y = y) ∧ sel x y = sel y x) →
      ∃ D : Finset α, D ⊆ S ∧ D.card ≤ Nat.log 2 S.card + 1 ∧
        ∀ x ∈ S, x ∈ D ∨ ∃ d ∈ D, sel x d = x := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S sel hcard hsel
    by_cases hEmpty : S = ∅
    · subst hEmpty
      exact ⟨∅, Finset.Subset.refl _, by simp, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    · have hNE : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨d, hd, hcov⟩ := tournament_exists_half_cover S hNE sel hsel
      set cov := S.filter (fun x => sel x d = x)
      set rem := S \ cov
      have hcov_sub : cov ⊆ S := Finset.filter_subset _ S
      have hcov_le : cov.card ≤ S.card := Finset.card_le_card hcov_sub
      have hrem_card : rem.card = S.card - cov.card := Finset.card_sdiff_of_subset hcov_sub
      have hcov_pos : 1 ≤ cov.card := by
        have := hNE.card_pos
        omega
      have hrem_half : rem.card ≤ S.card / 2 := by
        omega
      have hrem_lt : rem.card < N := by
        have := hNE.card_pos
        omega
      by_cases hRemEmpty : rem = ∅
      · refine ⟨{d}, Finset.singleton_subset_iff.mpr hd, by simp, fun x hx => ?_⟩
        by_cases hxd : x = d
        · exact Or.inl (Finset.mem_singleton.mpr hxd)
        · have hx_not_rem : x ∉ rem := by simp [hRemEmpty]
          have hx_cov : x ∈ cov := by
            by_contra hnc
            exact hx_not_rem (Finset.mem_sdiff.mpr ⟨hx, hnc⟩)
          exact Or.inr ⟨d, Finset.mem_singleton_self d, (Finset.mem_filter.mp hx_cov).2⟩
      · have hRemNE : rem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hRemEmpty
        have hS_ge2 : 2 ≤ S.card := by
          have := hRemNE.card_pos
          omega
        have hrem_sub : rem ⊆ S := Finset.sdiff_subset
        obtain ⟨D', hD'sub, hD'card, hD'dom⟩ := ih rem.card hrem_lt rem sel (le_refl _)
          (fun x hx y hy => hsel x (hrem_sub hx) y (hrem_sub hy))
        refine ⟨insert d D', Finset.insert_subset_iff.mpr ⟨hd, hD'sub.trans hrem_sub⟩, ?_, ?_⟩
        · have hlog_le : Nat.log 2 rem.card ≤ Nat.log 2 (S.card / 2) :=
            Nat.log_mono_right hrem_half
          have hlog_step : Nat.log 2 S.card = Nat.log 2 (S.card / 2) + 1 :=
            Nat.log_of_one_lt_of_le (by omega) hS_ge2
          calc (insert d D').card
              ≤ D'.card + 1 := Finset.card_insert_le d D'
            _ ≤ (Nat.log 2 rem.card + 1) + 1 := Nat.add_le_add_right hD'card 1
            _ ≤ (Nat.log 2 (S.card / 2) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right hlog_le 1) 1
            _ = Nat.log 2 S.card + 1 := by omega
        · intro x hx
          by_cases hxcov : x ∈ cov
          · exact Or.inr ⟨d, Finset.mem_insert_self d D', (Finset.mem_filter.mp hxcov).2⟩
          · have hxrem : x ∈ rem := Finset.mem_sdiff.mpr ⟨hx, hxcov⟩
            rcases hD'dom x hxrem with hxD' | ⟨d', hd', hbeat⟩
            · exact Or.inl (Finset.mem_insert_of_mem hxD')
            · exact Or.inr ⟨d', Finset.mem_insert_of_mem hd', hbeat⟩

/-- The finite set of all binary words of length `m`. -/
def wordSliceUniv (m : Nat) : Finset Word :=
  (Finset.univ : Finset (Fin m → Bool)).image List.ofFn

/-- A word belongs to `wordSliceUniv m` iff its length is `m`. -/
theorem mem_wordSliceUniv (m : Nat) (w : Word) : w ∈ wordSliceUniv m ↔ w.length = m := by
  simp only [wordSliceUniv, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · intro hlen
    refine ⟨fun i => w[i.val]'(by omega), ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp

/-- The cardinality of `wordSliceUniv m` is at most `2 ^ m`. -/
theorem card_wordSliceUniv_le (m : Nat) : (wordSliceUniv m).card ≤ 2 ^ m := by
  calc (wordSliceUniv m).card
      ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_image_le
    _ = 2 ^ m := by simp

/-- **Length-Slice Tournament Dominating-Set Bound.** Any subset `S` of binary words of fixed
length `m` under a symmetric total choice function admits a dominating set `D ⊆ S` of size at
most `m + 1`. -/
theorem tournament_word_slice_dominating_set (m : Nat) (S : Finset Word)
    (hSlice : ∀ w ∈ S, w.length = m) (sel : Word → Word → Word)
    (hsel : ∀ x ∈ S, ∀ y ∈ S, (sel x y = x ∨ sel x y = y) ∧ sel x y = sel y x) :
    ∃ D : Finset Word, D ⊆ S ∧ D.card ≤ m + 1 ∧
      ∀ x ∈ S, x ∈ D ∨ ∃ d ∈ D, sel x d = x := by
  have hsub : S ⊆ wordSliceUniv m := fun w hw => (mem_wordSliceUniv m w).mpr (hSlice w hw)
  have hcard : S.card ≤ 2 ^ m := (Finset.card_le_card hsub).trans (card_wordSliceUniv_le m)
  obtain ⟨D, hDsub, hDcard, hDdom⟩ :=
    tournament_exists_log_dominating_set S.card S sel (le_refl _) hsel
  have hlog : Nat.log 2 S.card ≤ m := by
    calc Nat.log 2 S.card ≤ Nat.log 2 (2 ^ m) := Nat.log_mono_right hcard
      _ = m := Nat.log_pow (by omega) m
  exact ⟨D, hDsub, hDcard.trans (Nat.add_le_add_right hlog 1), hDdom⟩

end PNP.HNOS96
