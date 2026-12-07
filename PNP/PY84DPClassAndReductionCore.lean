/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Difference Class `D^P`, Clocked Polynomial-Time Model, and Structural Core (Papadimitriou–Yannakakis 1984)

This module formalizes the clocked polynomial-time computation model, binary codecs, `CNF` and
`FinGraph` representations, and structural complexity theory of the difference class
`D^P = {L₁ ∩ L₂ | L₁ ∈ NP ∧ L₂ ∈ co-NP}` introduced by Christos H. Papadimitriou and Mihalis
Yannakakis, *"The Complexity of Facets (and Some Facets of Complexity)"*, *Journal of Computer and
System Sciences* **28**(2):244–259 (1984), `doi:10.1016/0022-0000(84)90068-0` (conference version
in *14th Annual ACM STOC '82*, pp. 255–260, `doi:10.1145/800070.802199`).

## Contents

1. **Bitstrings, Self-Delimiting Encodings, and Polynomial Arithmetic (`Section 1`):**
   Prefix-free pairing (`pairWord` / `unpairWord`), unary and binary natural/integer codecs,
   fuel-bounded `encodeWordList` / `decodeWordList`, exact roundtrips, and length bounds.
2. **Concrete `CNF` Formulas and Propositional Difference Languages (`Section 2`):**
   `Literal`, `Clause`, `CNF`, well-formedness, `satBool`, `atMostOneSatBool`, `uniqueSatBool`,
   `minUnsatBool`, `encodeCNF` / `decodeCNF`, and languages `satLang`, `unsatLang`,
   `satUnsatLang`, `atMostOneSatLang`, `uniqueSatLang`, `minUnsatLang`.
3. **Finite Graphs, Masks, Encodings, and Executable Reduction Builders (`Section 3`):**
   `FinGraph`, `hasEdge`, `ofEdge`, cliques/independent-sets/vertex-covers/maximal-cliques/
   critical-cliques, graph constructions (`complement`, `completeGraph`, `blowup`, `disjUnion`,
   `join`, `karpGraph`, `py84BlowupJoin`, `py84FacetPadGraph`), and the executable Cramer/adjugate
   rank-facet witness verifier `verifyIndSetRankFacetCert`.
4. **Concrete Clocked Polynomial-Time Model and Complexity Classes (`Section 4`):**
   Countable syntactic `PrimOp`, `WordProg`, and `OracleWordProg` defining `InP`, `PolyTimeFn`,
   `PolyManyOneRed` (`≤_m^p`), `InNP`, `InCoNP`, `InDP`, `InCoDP`, `InPNP2` (`P^{NP[2]}`),
   `InDelta2P` (`Δ_2^P`), `IsNPHard`, `IsNPComplete`, `IsDPHard`, and `IsDPComplete`.
5. **Structural Theorems for `D^P` and `co-D^P` (`Section 5`):**
   Unconditional inclusions `P ⊆ NP ∩ co-NP`, `NP ∪ co-NP ⊆ D^P ⊆ P^{NP[2]} ⊆ Δ_2^P`, closure
   of `D^P` under `≤_m^p` pullbacks and finite intersections, closure of `co-D^P` under unions,
   and exact collapse theorems (`NP = co-NP ↔ D^P = NP`, `NP = co-NP → D^P = co-D^P`,
   `P = NP → D^P = P`).
-/

set_option autoImplicit false

namespace PNP.PY84DPClassAndReductionCore

open scoped BigOperators

/-! ## Section 1: Bitstrings, Self-Delimiting Encodings, and Polynomial Arithmetic -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Monotonicity of `N ^ d` in the exponent when `1 ≤ N`. -/
theorem pow_le_pow_of_le {N d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd : d₁ ≤ d₂) :
    N ^ d₁ ≤ N ^ d₂ :=
  Nat.pow_le_pow_right hN hd

/-- Composition bound: `(c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e)` for `1 ≤ N`. -/
theorem poly_comp_pow_le {N c d k e : ℕ} (hN : 1 ≤ N) :
    (c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e) := by
  have hpow : 1 ≤ N ^ d := Nat.one_le_pow d N hN
  have hk : k ≤ k * N ^ d := Nat.le_mul_of_pos_right k (by omega)
  have hbase : c * N ^ d + k ≤ (c + k) * N ^ d := by
    rw [Nat.add_mul]; exact Nat.add_le_add_left hk _
  calc (c * N ^ d + k) ^ e ≤ ((c + k) * N ^ d) ^ e := Nat.pow_le_pow_left hbase e
    _ = (c + k) ^ e * (N ^ d) ^ e := Nat.mul_pow _ _ _
    _ = (c + k) ^ e * N ^ (d * e) := by rw [← Nat.pow_mul]

/-- Shifted-base bound: `(n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k`. -/
theorem pow_add_two_le (n k : ℕ) : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
  calc (n + 2) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 2 ^ k * (n + 1) ^ k := Nat.mul_pow 2 (n + 1) k

/-- Prefix-free encoding of a word: each bit `b` becomes `[true, b]`, terminated by `[false]`. -/
def encodePrefixed : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: encodePrefixed bs

/-- Decodes a prefix-free word from the front of a bitstring, returning `(word, remainder)`. -/
def decodePrefixed : Word → Option (Word × Word)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
      match decodePrefixed rest with
      | some (w, tail) => some (b :: w, tail)
      | none => none
  | true :: [] => none

/-- Exact length of `encodePrefixed w` is `2 * w.length + 1`. -/
@[simp] theorem encodePrefixed_length (w : Word) :
    (encodePrefixed w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [encodePrefixed, List.length_cons, ih]; omega

/-- Decoding `encodePrefixed w ++ rest` recovers `(w, rest)` exactly. -/
@[simp] theorem decodePrefixed_encodePrefixed (w rest : Word) :
    decodePrefixed (encodePrefixed w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [encodePrefixed, List.cons_append, decodePrefixed, ih]

/-- Length conservation for `decodePrefixed`. -/
theorem decodePrefixed_length_eq :
    ∀ (s : Word) {w rest : Word}, decodePrefixed s = some (w, rest) →
      2 * w.length + 1 + rest.length = s.length
  | [], _, _, h => by simp [decodePrefixed] at h
  | false :: rest, _, _, h => by
      simp only [decodePrefixed, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp only [List.length_nil, List.length_cons]; omega
  | true :: [], _, _, h => by simp [decodePrefixed] at h
  | true :: b :: rest', w, rest, h => by
      simp only [decodePrefixed] at h
      cases hrec : decodePrefixed rest' with
      | none => simp [hrec] at h
      | some p =>
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hih := decodePrefixed_length_eq rest' hrec
          simp only [List.length_cons]; omega

/-- Prefix-free pairing of two words. -/
def pairWord (x y : Word) : Word := encodePrefixed x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (w : Word) : Option (Word × Word) := decodePrefixed w

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWord]

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) :=
  decodePrefixed_encodePrefixed x y

/-- Self-delimiting unary encoding of a natural number: `n` `true` bits followed by `false`. -/
def encodeNatUnary (n : ℕ) : Word := List.replicate n true ++ [false]

/-- Decodes a self-delimiting unary natural number from the front of a word. -/
def decodeNatUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match decodeNatUnary rest with
      | some (n, tail) => some (n + 1, tail)
      | none => none

/-- Exact length of `encodeNatUnary n` is `n + 1`. -/
@[simp] theorem encodeNatUnary_length (n : ℕ) :
    (encodeNatUnary n).length = n + 1 := by
  simp [encodeNatUnary]

/-- Decoding `encodeNatUnary n ++ rest` recovers `(n, rest)` exactly. -/
@[simp] theorem decodeNatUnary_encodeNatUnary (n : ℕ) (rest : Word) :
    decodeNatUnary (encodeNatUnary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [encodeNatUnary, List.replicate_succ, List.cons_append, decodeNatUnary] at ih ⊢
      rw [ih]

/-- Length conservation for `decodeNatUnary`. -/
theorem decodeNatUnary_length_eq :
    ∀ (s : Word) {n : ℕ} {rest : Word}, decodeNatUnary s = some (n, rest) →
      n + 1 + rest.length = s.length
  | [], _, _, h => by simp [decodeNatUnary] at h
  | false :: rest, _, _, h => by
      simp only [decodeNatUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp only [List.length_cons]; omega
  | true :: rest', n, rest, h => by
      simp only [decodeNatUnary] at h
      cases hrec : decodeNatUnary rest' with
      | none => simp [hrec] at h
      | some p =>
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hih := decodeNatUnary_length_eq rest' hrec
          simp only [List.length_cons]; omega

/-- Little-endian binary digits of a natural number (`0 ↦ []`). -/
def natToBits : ℕ → Word
  | 0 => []
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- Reconstructs a natural number from little-endian binary digits. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat` is a left inverse to `natToBits`. -/
@[simp] theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ m =>
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
          rw [natToBits, bitsToNat, ih _ hlt]
          have hmod : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Length of `natToBits n` is at most `Nat.log 2 n + 1`. -/
theorem natToBits_length_le (n : ℕ) : (natToBits n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          by_cases h1 : m + 1 < 2
          · have hm : m = 0 := by omega
            subst hm; simp [natToBits]
          · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
            have hih := ih ((m + 1) / 2) hlt
            have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by omega) (by omega)
            rw [natToBits, List.length_cons, hlog]; omega

/-- Encodes a signed integer as a binary word `[sign] ++ natToBits z.natAbs`. -/
def intToWord (z : ℤ) : Word := decide (z < 0) :: natToBits z.natAbs

/-- Decodes a signed integer from a binary word produced by `intToWord`. -/
def wordToInt : Word → Option ℤ
  | [] => none
  | isNeg :: bits => some (if isNeg then -(bitsToNat bits : ℤ) else (bitsToNat bits : ℤ))

/-- `wordToInt` is a left inverse to `intToWord`. -/
@[simp] theorem wordToInt_intToWord (z : ℤ) : wordToInt (intToWord z) = some z := by
  unfold intToWord wordToInt
  simp only [bitsToNat_natToBits, Option.some.injEq]
  cases z with
  | ofNat n =>
      have hnot : ¬((n : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg n)
      simp only [Int.ofNat_eq_natCast, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte,
        Int.natAbs_natCast]
  | negSucc n =>
      have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      rw [decide_eq_true_eq.mpr hneg]
      simp only [↓reduceIte, Int.negSucc_eq]
      omega

/-- Length bound on `intToWord z`. -/
theorem intToWord_length_le (z : ℤ) : (intToWord z).length ≤ Nat.log 2 z.natAbs + 2 := by
  have h := natToBits_length_le z.natAbs
  simp only [intToWord, List.length_cons]; omega

/-- Self-delimiting encoding of a list of binary words. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: encodePrefixed w ++ encodeWordList ws

/-- Fuel-bounded decoder for a self-delimiting list of binary words. -/
def decodeWordListFuel : ℕ → Word → Option (List Word × Word)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match decodePrefixed rest with
      | some (w, tail1) =>
          match decodeWordListFuel fuel tail1 with
          | some (ws, tail2) => some (w :: ws, tail2)
          | none => none
      | none => none

/-- Decodes a self-delimiting list of binary words from the front of a word. -/
def decodeWordList (s : Word) : Option (List Word × Word) :=
  decodeWordListFuel (s.length + 1) s

/-- Exact length formula for `encodeWordList`. -/
theorem encodeWordList_length (ws : List Word) :
    (encodeWordList ws).length = 2 * (ws.map List.length).sum + 2 * ws.length + 1 := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, List.length_cons, List.length_append, encodePrefixed_length,
        List.map_cons, List.sum_cons, ih]
      omega

/-- Fuel-sufficient decoding of `encodeWordList ws ++ rest` recovers `(ws, rest)`. -/
theorem decodeWordListFuel_encodeWordList (ws : List Word) (rest : Word) {fuel : ℕ}
    (hfuel : ws.length + 1 ≤ fuel) :
    decodeWordListFuel fuel (encodeWordList ws ++ rest) = some (ws, rest) := by
  induction ws generalizing fuel with
  | nil =>
      cases fuel with
      | zero => omega
      | succ f => simp [encodeWordList, decodeWordListFuel]
  | cons w ws ih =>
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [encodeWordList, List.cons_append, List.append_assoc, decodeWordListFuel,
            decodePrefixed_encodePrefixed]
          have hf' : ws.length + 1 ≤ f := by simp only [List.length_cons] at hfuel; omega
          rw [ih hf']

/-- Decoding `encodeWordList ws ++ rest` recovers `(ws, rest)` exactly. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) (rest : Word) :
    decodeWordList (encodeWordList ws ++ rest) = some (ws, rest) := by
  unfold decodeWordList
  apply decodeWordListFuel_encodeWordList
  rw [List.length_append, encodeWordList_length]
  omega

/-- Length bound for `encodeWordList` when every element has length at most `B`. -/
theorem encodeWordList_length_le (ws : List Word) (B : ℕ) (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 2) + 1 := by
  rw [encodeWordList_length]
  have hsum : (ws.map List.length).sum ≤ ws.length * B := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
        have h1 := hB w List.mem_cons_self
        have h2 := ih (fun u hu => hB u (List.mem_cons_of_mem w hu))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
  nlinarith

/-- Length conservation for `decodeWordListFuel`. -/
theorem decodeWordListFuel_length_eq :
    ∀ (fuel : ℕ) (s : Word) {ws : List Word} {rest : Word},
      decodeWordListFuel fuel s = some (ws, rest) →
      2 * (ws.map List.length).sum + 2 * ws.length + 1 + rest.length = s.length
  | 0, _, _, _, h => by simp [decodeWordListFuel] at h
  | _ + 1, [], _, _, h => by simp [decodeWordListFuel] at h
  | _ + 1, false :: rest, _, _, h => by
      simp only [decodeWordListFuel, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp only [List.map_nil, List.sum_nil, List.length_nil,
        List.length_cons]; omega
  | fuel + 1, true :: rest, ws, tail, h => by
      simp only [decodeWordListFuel] at h
      cases h1 : decodePrefixed rest with
      | none => simp [h1] at h
      | some p =>
          simp only [h1] at h
          cases h2 : decodeWordListFuel fuel p.2 with
          | none => simp [h2] at h
          | some q =>
              simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hl1 := decodePrefixed_length_eq rest h1
              have hl2 := decodeWordListFuel_length_eq fuel p.2 h2
              simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Length conservation for `decodeWordList`. -/
theorem decodeWordList_length_eq {s : Word} {ws : List Word} {rest : Word}
    (h : decodeWordList s = some (ws, rest)) :
    2 * (ws.map List.length).sum + 2 * ws.length + 1 + rest.length = s.length :=
  decodeWordListFuel_length_eq (s.length + 1) s h

/-- Mapping `f` then monadically decoding with a left-inverse `g` recovers `some xs`. -/
theorem mapM_map_of_left_inv {α β : Type} (f : α → β) (g : β → Option α)
    (h : ∀ a, g (f a) = some a) (xs : List α) : (xs.map f).mapM g = some xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.mapM_cons, h, ih]

/-- Every element of a list of naturals is at most the sum of the list. -/
theorem list_le_sum_of_mem {a : ℕ} {ls : List ℕ} (ha : a ∈ ls) : a ≤ ls.sum := by
  induction ls with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · omega
      · have := ih hmem; omega

/-- Encodes a list of natural numbers via `encodeWordList`. -/
def encodeNatList (ns : List ℕ) : Word := encodeWordList (ns.map natToBits)

/-- Decodes a list of natural numbers via `decodeWordList`. -/
def decodeNatList (w : Word) : Option (List ℕ) :=
  match decodeWordList w with
  | some (ws, []) => some (ws.map bitsToNat)
  | _ => none

/-- Roundtrip property for `encodeNatList` / `decodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (ns : List ℕ) :
    decodeNatList (encodeNatList ns) = some ns := by
  unfold encodeNatList decodeNatList
  have h : decodeWordList (encodeWordList (ns.map natToBits)) = some (ns.map natToBits, []) := by
    simpa using decodeWordList_encodeWordList (ns.map natToBits) []
  rw [h]; simp [List.map_map, Function.comp_def]

/-- Encodes a list of signed integers via `encodeWordList`. -/
def encodeIntList (zs : List ℤ) : Word := encodeWordList (zs.map intToWord)

/-- Decodes a list of signed integers via `decodeWordList`. -/
def decodeIntList (w : Word) : Option (List ℤ) :=
  match decodeWordList w with
  | some (ws, []) => ws.mapM wordToInt
  | _ => none

/-- Roundtrip property for `encodeIntList` / `decodeIntList`. -/
@[simp] theorem decodeIntList_encodeIntList (zs : List ℤ) :
    decodeIntList (encodeIntList zs) = some zs := by
  unfold encodeIntList decodeIntList
  have h : decodeWordList (encodeWordList (zs.map intToWord)) = some (zs.map intToWord, []) := by
    simpa using decodeWordList_encodeWordList (zs.map intToWord) []
  rw [h]; dsimp only
  exact mapM_map_of_left_inv intToWord wordToInt wordToInt_intToWord zs

/-- Enumerates all `2^n` binary words of exact length `n`. -/
def allBitvecs : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (allBitvecs n).map (false :: ·) ++ (allBitvecs n).map (true :: ·)

/-- Membership in `allBitvecs n` characterizes exact length `n`. -/
theorem mem_allBitvecs_iff {n : ℕ} {v : Word} :
    v ∈ allBitvecs n ↔ v.length = n := by
  induction n generalizing v with
  | zero => cases v <;> simp [allBitvecs]
  | succ n ih =>
      cases v with
      | nil => simp [allBitvecs]
      | cons b bs =>
          simp only [allBitvecs, List.mem_append, List.mem_map, List.length_cons, Nat.succ.injEq]
          cases b <;> simp [ih]

/-- `allBitvecs n` has no duplicate entries. -/
theorem allBitvecs_nodup (n : ℕ) : (allBitvecs n).Nodup := by
  induction n with
  | zero => simp [allBitvecs]
  | succ n ih =>
      simp only [allBitvecs, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      simp at hxy

/-! ## Section 2: Concrete `CNF` Formulas and Propositional Difference Languages -/

/-- A propositional literal referencing variable `var`, negated when `neg = true`. -/
structure Literal where
  -- Zero-based variable index.
  var : ℕ
  -- Polarity flag (`true` means negated literal `¬x_var`).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluates a literal under assignment `w`. -/
def Literal.evalWord (l : Literal) (w : Word) : Bool :=
  let b := w.getD l.var false
  if l.neg then !b else b

/-- Disjunctive clause of propositional literals. -/
abbrev Clause := List Literal

/-- Evaluates a clause as the disjunction of its literals under assignment `w`. -/
def Clause.evalWord (c : Clause) (w : Word) : Bool :=
  c.any (fun l => l.evalWord w)

/-- Concrete Conjunctive Normal Form (`CNF`) Boolean formula. -/
structure CNF where
  -- Number of Boolean variables.
  numVars : ℕ
  -- List of disjunctive clauses.
  clauses : List Clause
  deriving DecidableEq, Repr

/-- Evaluates a `CNF` formula as the conjunction of its clauses under assignment `w`. -/
def CNF.evalWord (φ : CNF) (w : Word) : Bool :=
  φ.clauses.all (fun c => c.evalWord w)

/-- Well-formedness: every literal references a variable strictly below `φ.numVars`. -/
def CNF.wellFormed (φ : CNF) : Prop :=
  ∀ c ∈ φ.clauses, ∀ l ∈ c, l.var < φ.numVars

/-- Executable Boolean well-formedness check for `CNF`. -/
def CNF.wellFormedBool (φ : CNF) : Bool :=
  φ.clauses.all (fun c => c.all (fun l => decide (l.var < φ.numVars)))

/-- `CNF.wellFormedBool φ = true` iff `φ.wellFormed`. -/
theorem CNF.wellFormedBool_eq_true_iff (φ : CNF) :
    φ.wellFormedBool = true ↔ φ.wellFormed := by
  simp [CNF.wellFormedBool, CNF.wellFormed]

/-- Propositional satisfiability of `φ` by a word assignment of length `φ.numVars`. -/
def CNF.isSat (φ : CNF) : Prop :=
  ∃ w : Word, w.length = φ.numVars ∧ φ.evalWord w = true

/-- Executable Boolean satisfiability checker over all `2^φ.numVars` assignments. -/
def CNF.satBool (φ : CNF) : Bool :=
  (allBitvecs φ.numVars).any (fun w => φ.evalWord w)

/-- `φ.satBool = true` iff `φ.isSat`. -/
theorem CNF.satBool_eq_true_iff (φ : CNF) :
    φ.satBool = true ↔ φ.isSat := by
  simp [CNF.satBool, CNF.isSat, mem_allBitvecs_iff]

/-- Decidability of `CNF.isSat` via `CNF.satBool`. -/
instance (φ : CNF) : Decidable φ.isSat :=
  decidable_of_iff (φ.satBool = true) (CNF.satBool_eq_true_iff φ)

/-- At-most-one satisfying assignment predicate (`AT_MOST_ONE_SAT`). -/
def CNF.isAtMostOneSat (φ : CNF) : Prop :=
  ∀ w₁ w₂ : Word, w₁.length = φ.numVars → w₂.length = φ.numVars →
    φ.evalWord w₁ = true → φ.evalWord w₂ = true → w₁ = w₂

/-- Executable Boolean checker for at-most-one satisfying assignment. -/
def CNF.atMostOneSatBool (φ : CNF) : Bool :=
  ((allBitvecs φ.numVars).filter (fun w => φ.evalWord w)).length ≤ 1

/-- `φ.atMostOneSatBool = true` iff `φ.isAtMostOneSat`. -/
theorem CNF.atMostOneSatBool_eq_true_iff (φ : CNF) :
    φ.atMostOneSatBool = true ↔ φ.isAtMostOneSat := by
  unfold CNF.atMostOneSatBool CNF.isAtMostOneSat
  rw [decide_eq_true_eq]
  set L := (allBitvecs φ.numVars).filter (fun w => φ.evalWord w)
  constructor
  · intro hle w₁ w₂ h1 h2 he1 he2
    have hm1 : w₁ ∈ L := List.mem_filter.mpr ⟨mem_allBitvecs_iff.mpr h1, he1⟩
    have hm2 : w₂ ∈ L := List.mem_filter.mpr ⟨mem_allBitvecs_iff.mpr h2, he2⟩
    cases hL : L with
    | nil => simp [hL] at hm1
    | cons a t =>
        cases t with
        | nil => simp only [hL, List.mem_singleton] at hm1 hm2; exact hm1.trans hm2.symm
        | cons b ts => rw [hL] at hle; simp at hle
  · intro huniq
    cases hL : L with
    | nil => simp
    | cons a t =>
        cases t with
        | nil => simp
        | cons b ts =>
            have ha : a ∈ L := by simp [hL]
            have hb : b ∈ L := by simp [hL]
            have hnodup : L.Nodup := (allBitvecs_nodup φ.numVars).filter _
            rw [hL, List.nodup_cons] at hnodup
            have ha' := List.mem_filter.mp ha
            have hb' := List.mem_filter.mp hb
            have hab := huniq a b (mem_allBitvecs_iff.mp ha'.1) (mem_allBitvecs_iff.mp hb'.1) ha'.2 hb'.2
            exact absurd (hab ▸ List.mem_cons_self) hnodup.1

/-- Unique satisfiability (`UNIQUE_SAT`): exact existence and uniqueness of a satisfying assignment. -/
def CNF.isUniqueSat (φ : CNF) : Prop := φ.isSat ∧ φ.isAtMostOneSat

/-- Executable Boolean checker for `UNIQUE_SAT`. -/
def CNF.uniqueSatBool (φ : CNF) : Bool := φ.satBool && φ.atMostOneSatBool

/-- `φ.uniqueSatBool = true` iff `φ.isUniqueSat`. -/
theorem CNF.uniqueSatBool_eq_true_iff (φ : CNF) :
    φ.uniqueSatBool = true ↔ φ.isUniqueSat := by
  simp [CNF.uniqueSatBool, CNF.isUniqueSat, CNF.satBool_eq_true_iff, CNF.atMostOneSatBool_eq_true_iff]

/-- Deletes the `i`-th clause from a `CNF` formula. -/
def CNF.eraseClause (φ : CNF) (i : ℕ) : CNF := ⟨φ.numVars, φ.clauses.eraseIdx i⟩

/-- Minimal unsatisfiability (`MIN_UNSAT` / `CRITICAL_SAT`). -/
def CNF.isMinUnsat (φ : CNF) : Prop :=
  ¬φ.isSat ∧ ∀ i < φ.clauses.length, (φ.eraseClause i).isSat

/-- Executable Boolean checker for `MIN_UNSAT`. -/
def CNF.minUnsatBool (φ : CNF) : Bool :=
  !φ.satBool && (List.range φ.clauses.length).all (fun i => (φ.eraseClause i).satBool)

/-- `φ.minUnsatBool = true` iff `φ.isMinUnsat`. -/
theorem CNF.minUnsatBool_eq_true_iff (φ : CNF) :
    φ.minUnsatBool = true ↔ φ.isMinUnsat := by
  simp [CNF.minUnsatBool, CNF.isMinUnsat, Bool.eq_false_iff, CNF.satBool_eq_true_iff,
    List.mem_range]

/-- Total number of literal occurrences across all clauses of `φ`. -/
def CNF.totalLiterals (φ : CNF) : ℕ := (φ.clauses.map List.length).sum

/-- Binary word encoding of a single literal (`neg :: natToBits var`). -/
def literalToWord (l : Literal) : Word := l.neg :: natToBits l.var

/-- Decodes a single literal from a word produced by `literalToWord`. -/
def wordToLiteral : Word → Option Literal
  | [] => none
  | neg :: bits => some ⟨bitsToNat bits, neg⟩

/-- `wordToLiteral` is a left inverse to `literalToWord`. -/
@[simp] theorem wordToLiteral_literalToWord (l : Literal) :
    wordToLiteral (literalToWord l) = some l := by
  simp [literalToWord, wordToLiteral]

/-- Encodes a clause via `encodeWordList`. -/
def encodeClause (c : Clause) : Word := encodeWordList (c.map literalToWord)

/-- Decodes a clause via `decodeWordList`. -/
def decodeClause (w : Word) : Option Clause :=
  match decodeWordList w with
  | some (ws, []) => ws.mapM wordToLiteral
  | _ => none

/-- Roundtrip property for `encodeClause` / `decodeClause`. -/
@[simp] theorem decodeClause_encodeClause (c : Clause) :
    decodeClause (encodeClause c) = some c := by
  unfold encodeClause decodeClause
  have h : decodeWordList (encodeWordList (c.map literalToWord)) = some (c.map literalToWord, []) := by
    simpa using decodeWordList_encodeWordList (c.map literalToWord) []
  rw [h]; dsimp only
  exact mapM_map_of_left_inv literalToWord wordToLiteral wordToLiteral_literalToWord c

/-- Length conservation for `decodeClause`: decoded clause length is bounded by bit-length. -/
theorem decodeClause_length_le {w : Word} {c : Clause} (h : decodeClause w = some c) :
    c.length ≤ w.length := by
  unfold decodeClause at h
  cases h1 : decodeWordList w with
  | none => simp [h1] at h
  | some p =>
      rcases p with ⟨ws, rest⟩
      cases rest with
      | cons _ _ => simp [h1] at h
      | nil =>
          simp only [h1] at h
          have hlen := decodeWordList_length_eq h1
          have hmlen : ∀ (xs : List Word) (cs : Clause),
              xs.mapM wordToLiteral = some cs → cs.length = xs.length := by
            intro xs; induction xs with
            | nil => intro cs hc; simp at hc; subst hc; rfl
            | cons u us ih =>
                intro cs hc; simp only [List.mapM_cons] at hc
                cases hu : wordToLiteral u with
                | none => simp [hu] at hc
                | some l =>
                    simp only [hu, bind, Option.bind_some] at hc
                    cases hrec : us.mapM wordToLiteral with
                    | none => simp [hrec] at hc
                    | some ls =>
                        simp only [hrec, Option.bind_some, pure, Option.some.injEq] at hc
                        subst hc; simp [ih ls hrec]
          have := hmlen ws c h; omega

/-- Canonical binary encoding of a `CNF` formula. -/
def encodeCNF (φ : CNF) : Word :=
  encodeNatUnary φ.numVars ++ encodeWordList (φ.clauses.map encodeClause)

/-- Canonical binary decoder of a well-formed `CNF` formula. -/
def decodeCNF (w : Word) : Option CNF :=
  match decodeNatUnary w with
  | some (n, rest) =>
      match decodeWordList rest with
      | some (cws, []) =>
          match cws.mapM decodeClause with
          | some cs =>
              let φ : CNF := ⟨n, cs⟩
              if φ.wellFormedBool then some φ else none
          | none => none
      | _ => none
  | none => none

/-- Roundtrip property for well-formed `CNF` formulas. -/
theorem decodeCNF_encodeCNF {φ : CNF} (hwf : φ.wellFormed) :
    decodeCNF (encodeCNF φ) = some φ := by
  unfold encodeCNF decodeCNF
  rw [decodeNatUnary_encodeNatUnary]; dsimp only
  have hwl : decodeWordList (encodeWordList (φ.clauses.map encodeClause)) =
      some (φ.clauses.map encodeClause, []) := by
    simpa using decodeWordList_encodeWordList (φ.clauses.map encodeClause) []
  rw [hwl]; dsimp only
  rw [mapM_map_of_left_inv encodeClause decodeClause decodeClause_encodeClause φ.clauses]
  simp [(CNF.wellFormedBool_eq_true_iff φ).mpr hwf]

/-- Every decoded `CNF` formula is well-formed and has `numVars`, `clauses.length`, and
`totalLiterals` bounded by the bit-length of its encoding. -/
theorem decodeCNF_bounds {w : Word} {φ : CNF} (h : decodeCNF w = some φ) :
    φ.wellFormed ∧ φ.numVars + φ.clauses.length + φ.totalLiterals ≤ w.length := by
  unfold decodeCNF at h
  cases h1 : decodeNatUnary w with
  | none => simp [h1] at h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [h1] at h
      cases h2 : decodeWordList rest with
      | none => simp [h2] at h
      | some q =>
          rcases q with ⟨cws, qrest⟩
          cases qrest with
          | cons _ _ => simp [h2] at h
          | nil =>
              simp only [h2] at h
              cases h3 : cws.mapM decodeClause with
              | none => simp [h3] at h
              | some cs =>
                  simp only [h3] at h
                  split at h
                  · rename_i hwf
                    simp only [Option.some.injEq] at h; subst h
                    have hl1 := decodeNatUnary_length_eq w h1
                    have hl2 := decodeWordList_length_eq h2
                    have hsum_aux : ∀ (xs : List Word) (ys : List Clause),
                        xs.mapM decodeClause = some ys →
                          ys.length = xs.length ∧ (ys.map List.length).sum ≤ (xs.map List.length).sum := by
                      intro xs; induction xs with
                      | nil => intro ys hy; simp at hy; subst hy; simp
                      | cons cw cws ih =>
                          intro ys hy; simp only [List.mapM_cons] at hy
                          cases hcw : decodeClause cw with
                          | none => simp [hcw] at hy
                          | some c =>
                              simp only [hcw, bind, Option.bind_some] at hy
                              cases hrec : cws.mapM decodeClause with
                              | none => simp [hrec] at hy
                              | some cs' =>
                                  simp only [hrec, Option.bind_some, pure, Option.some.injEq] at hy
                                  subst hy
                                  have hcl := decodeClause_length_le hcw
                                  have hih := ih cs' hrec
                                  simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
                    have hsum := hsum_aux cws cs h3
                    refine ⟨(CNF.wellFormedBool_eq_true_iff _).mp hwf, ?_⟩
                    simp only [CNF.totalLiterals]; omega
                  · simp at h

/-- Canonical `SAT` language over bitstrings. -/
def satLang (w : Word) : Bool :=
  match decodeCNF w with | some φ => φ.satBool | none => false

/-- Complement `UNSAT` language (`fun w => !satLang w`). -/
def unsatLang (w : Word) : Bool := !satLang w

/-- Canonical `SAT_UNSAT` language `{(φ, ψ) | φ ∈ SAT ∧ ψ ∉ SAT}`. -/
def satUnsatLang (w : Word) : Bool :=
  match unpairWord w with
  | some (w₁, w₂) =>
      match decodeCNF w₁, decodeCNF w₂ with
      | some φ, some ψ => φ.satBool && !ψ.satBool
      | _, _ => false
  | none => false

/-- Canonical `AT_MOST_ONE_SAT` language. -/
def atMostOneSatLang (w : Word) : Bool :=
  match decodeCNF w with | some φ => φ.atMostOneSatBool | none => false

/-- Canonical `UNIQUE_SAT` language. -/
def uniqueSatLang (w : Word) : Bool :=
  match decodeCNF w with | some φ => φ.uniqueSatBool | none => false

/-- Canonical `MIN_UNSAT` (`CRITICAL_SAT`) language. -/
def minUnsatLang (w : Word) : Bool :=
  match decodeCNF w with | some φ => φ.minUnsatBool | none => false

/-- Characterization of `satLang` on well-formed encoded `CNF` formulas. -/
theorem satLang_encodeCNF {φ : CNF} (hwf : φ.wellFormed) :
    satLang (encodeCNF φ) = true ↔ φ.isSat := by
  simp [satLang, decodeCNF_encodeCNF hwf, CNF.satBool_eq_true_iff]

/-- Characterization of `satUnsatLang` on pairs of well-formed encoded `CNF` formulas. -/
theorem satUnsatLang_encodeCNF {φ ψ : CNF} (hwf₁ : φ.wellFormed) (hwf₂ : ψ.wellFormed) :
    satUnsatLang (pairWord (encodeCNF φ) (encodeCNF ψ)) = true ↔ φ.isSat ∧ ¬ψ.isSat := by
  simp [satUnsatLang, decodeCNF_encodeCNF hwf₁, decodeCNF_encodeCNF hwf₂, Bool.eq_false_iff,
    CNF.satBool_eq_true_iff]

/-! ## Section 3: Concrete Finite Graphs, Masks, Encodings, and Reduction Builders -/

/-- Concrete finite undirected loopless simple graph stored by vertex count `n` and flattened
adjacency bits `adj` of length `n * n`. -/
structure FinGraph where
  -- Number of vertices `0, ..., n - 1`.
  n : ℕ
  -- Flattened `n × n` adjacency bit array.
  adj : List Bool
  deriving DecidableEq, Repr

/-- Undirected loopless adjacency predicate on `FinGraph`, symmetrized and bounded by `G.n`. -/
def FinGraph.hasEdge (G : FinGraph) (u v : ℕ) : Bool :=
  (u != v) && decide (u < G.n) && decide (v < G.n) &&
    (G.adj.getD (u * G.n + v) false || G.adj.getD (v * G.n + u) false)

/-- Irreflexivity of `FinGraph.hasEdge`. -/
@[simp] theorem FinGraph.hasEdge_self (G : FinGraph) (u : ℕ) : G.hasEdge u u = false := by
  simp [FinGraph.hasEdge]

/-- Symmetry of `FinGraph.hasEdge`. -/
theorem FinGraph.hasEdge_symm (G : FinGraph) (u v : ℕ) : G.hasEdge u v = G.hasEdge v u := by
  unfold FinGraph.hasEdge
  by_cases huv : u = v
  · subst huv; simp
  · rw [bne_iff_ne.mpr huv, bne_iff_ne.mpr (Ne.symm huv)]
    cases decide (u < G.n) <;> cases decide (v < G.n) <;>
      cases G.adj.getD (u * G.n + v) false <;> cases G.adj.getD (v * G.n + u) false <;> rfl

/-- Builds a canonical `FinGraph` on `n` vertices from an executable edge predicate `e`. -/
def FinGraph.ofEdge (n : ℕ) (e : ℕ → ℕ → Bool) : FinGraph where
  n := n
  adj := (List.range (n * n)).map (fun idx =>
    (idx / n != idx % n) && (e (idx / n) (idx % n) || e (idx % n) (idx / n)))

/-- Exact vertex count of `FinGraph.ofEdge n e`. -/
@[simp] theorem FinGraph.ofEdge_n (n : ℕ) (e : ℕ → ℕ → Bool) :
    (FinGraph.ofEdge n e).n = n := rfl

/-- Exact adjacency array length of `FinGraph.ofEdge n e`. -/
@[simp] theorem FinGraph.ofEdge_adj_length (n : ℕ) (e : ℕ → ℕ → Bool) :
    (FinGraph.ofEdge n e).adj.length = n * n := by simp [FinGraph.ofEdge]

/-- Exact edge characterization of `FinGraph.ofEdge n e`. -/
theorem FinGraph.hasEdge_ofEdge (n : ℕ) (e : ℕ → ℕ → Bool) (u v : ℕ) :
    (FinGraph.ofEdge n e).hasEdge u v =
      ((u != v) && decide (u < n) && decide (v < n) && (e u v || e v u)) := by
  unfold FinGraph.hasEdge FinGraph.ofEdge
  by_cases hu : u < n
  · by_cases hv : v < n
    · have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
      have hidx1 : u * n + v < n * n := by nlinarith
      have hidx2 : v * n + u < n * n := by nlinarith
      have hd1 : (u * n + v) / n = u := by
        rw [Nat.mul_comm u n, Nat.mul_add_div hpos, Nat.div_eq_of_lt hv, Nat.add_zero]
      have hm1 : (u * n + v) % n = v := by
        rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      have hd2 : (v * n + u) / n = v := by
        rw [Nat.mul_comm v n, Nat.mul_add_div hpos, Nat.div_eq_of_lt hu, Nat.add_zero]
      have hm2 : (v * n + u) % n = u := by
        rw [Nat.mul_comm v n, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      have hget1 :
          ((List.range (n * n)).map (fun idx =>
              (idx / n != idx % n) && (e (idx / n) (idx % n) || e (idx % n) (idx / n)))).getD
            (u * n + v) false = ((u != v) && (e u v || e v u)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx1]
        simp [hd1, hm1]
      have hget2 :
          ((List.range (n * n)).map (fun idx =>
              (idx / n != idx % n) && (e (idx / n) (idx % n) || e (idx % n) (idx / n)))).getD
            (v * n + u) false = ((v != u) && (e v u || e u v)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx2]
        simp [hd2, hm2]
      rw [hget1, hget2]
      by_cases huv : u = v
      · subst huv; simp
      · simp [hu, hv, bne_iff_ne.mpr huv, bne_iff_ne.mpr (Ne.symm huv), Bool.or_comm]
    · simp [hu, hv]
  · simp [hu]

/-- A subset `S : Finset (Fin G.n)` is a clique of `G`. -/
def FinGraph.isClique (G : FinGraph) (S : Finset (Fin G.n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.hasEdge u.val v.val = true

/-- A subset `S : Finset (Fin G.n)` is an independent set of `G`. -/
def FinGraph.isIndSet (G : FinGraph) (S : Finset (Fin G.n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.hasEdge u.val v.val = false

/-- A subset `S : Finset (Fin G.n)` is a vertex cover of `G`. -/
def FinGraph.isVertexCover (G : FinGraph) (S : Finset (Fin G.n)) : Prop :=
  ∀ u v : Fin G.n, G.hasEdge u.val v.val = true → u ∈ S ∨ v ∈ S

/-- Existence of a clique of exact cardinality `k`. -/
def FinGraph.hasClique (G : FinGraph) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin G.n), G.isClique S ∧ S.card = k

/-- Existence of an independent set of exact cardinality `k`. -/
def FinGraph.hasIndSet (G : FinGraph) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin G.n), G.isIndSet S ∧ S.card = k

/-- Existence of a vertex cover of exact cardinality `k`. -/
def FinGraph.hasVertexCover (G : FinGraph) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin G.n), G.isVertexCover S ∧ S.card = k

/-- Exact maximum clique size equals `k` (`ω(G) = k`). -/
def FinGraph.exactClique (G : FinGraph) (k : ℕ) : Prop :=
  G.hasClique k ∧ ¬G.hasClique (k + 1)

/-- Exact maximum independent set size equals `k` (`α(G) = k`). -/
def FinGraph.exactIndSet (G : FinGraph) (k : ℕ) : Prop :=
  G.hasIndSet k ∧ ¬G.hasIndSet (k + 1)

/-- Exact minimum vertex cover size equals `k` (`τ(G) = k`). -/
def FinGraph.exactVertexCover (G : FinGraph) (k : ℕ) : Prop :=
  G.hasVertexCover k ∧ ∀ m < k, ¬G.hasVertexCover m

/-- A clique `C` is maximal in `G` iff no vertex outside `C` is adjacent to every vertex of `C`. -/
def FinGraph.isMaximalClique (G : FinGraph) (C : Finset (Fin G.n)) : Prop :=
  G.isClique C ∧ ∀ u : Fin G.n, u ∉ C → ∃ c ∈ C, G.hasEdge u.val c.val = false

/-- Adds an undirected edge `{u, v}` to `G`. -/
def FinGraph.addEdge (G : FinGraph) (u v : ℕ) : FinGraph :=
  FinGraph.ofEdge G.n (fun a b => G.hasEdge a b || (a == u && b == v) || (a == v && b == u))

/-- Edge-critical clique-number property (`CRITICAL_CLIQUE`). -/
def FinGraph.isCriticalClique (G : FinGraph) (k : ℕ) : Prop :=
  G.exactClique k ∧
    ∀ u v : Fin G.n, u ≠ v → G.hasEdge u.val v.val = false →
      (G.addEdge u.val v.val).hasClique (k + 1)

/-- Executable clique check for a bitmask word `mask` of length `G.n`. -/
def FinGraph.isCliqueMask (G : FinGraph) (mask : Word) : Bool :=
  (mask.length == G.n) &&
    (List.range G.n).all (fun u =>
      (List.range G.n).all (fun v =>
        !(mask.getD u false && mask.getD v false && (u != v)) || G.hasEdge u v))

/-- Executable independent-set check for a bitmask word `mask` of length `G.n`. -/
def FinGraph.isIndSetMask (G : FinGraph) (mask : Word) : Bool :=
  (mask.length == G.n) &&
    (List.range G.n).all (fun u =>
      (List.range G.n).all (fun v =>
        !(mask.getD u false && mask.getD v false) || !G.hasEdge u v))

/-- Executable vertex-cover check for a bitmask word `mask` of length `G.n`. -/
def FinGraph.isVertexCoverMask (G : FinGraph) (mask : Word) : Bool :=
  (mask.length == G.n) &&
    (List.range G.n).all (fun u =>
      (List.range G.n).all (fun v =>
        !G.hasEdge u v || mask.getD u false || mask.getD v false))

/-- Executable `hasClique` checker. -/
def FinGraph.hasCliqueBool (G : FinGraph) (k : ℕ) : Bool :=
  (allBitvecs G.n).any (fun m => G.isCliqueMask m && (m.count true == k))

/-- Executable `hasIndSet` checker. -/
def FinGraph.hasIndSetBool (G : FinGraph) (k : ℕ) : Bool :=
  (allBitvecs G.n).any (fun m => G.isIndSetMask m && (m.count true == k))

/-- Executable `hasVertexCover` checker. -/
def FinGraph.hasVertexCoverBool (G : FinGraph) (k : ℕ) : Bool :=
  (allBitvecs G.n).any (fun m => G.isVertexCoverMask m && (m.count true == k))

/-- Executable exact maximum clique checker (`ω(G) = k`). -/
def FinGraph.exactCliqueBool (G : FinGraph) (k : ℕ) : Bool :=
  G.hasCliqueBool k && !G.hasCliqueBool (k + 1)

/-- Executable exact maximum independent-set checker (`α(G) = k`). -/
def FinGraph.exactIndSetBool (G : FinGraph) (k : ℕ) : Bool :=
  G.hasIndSetBool k && !G.hasIndSetBool (k + 1)

/-- Executable exact minimum vertex-cover checker (`τ(G) = k`). -/
def FinGraph.exactVertexCoverBool (G : FinGraph) (k : ℕ) : Bool :=
  G.hasVertexCoverBool k && (List.range k).all (fun m => !G.hasVertexCoverBool m)

/-- Executable `O(n^2)` maximal-clique checker on bitmask `mask`. -/
def FinGraph.isMaximalCliqueMask (G : FinGraph) (mask : Word) : Bool :=
  G.isCliqueMask mask &&
    (List.range G.n).all (fun u =>
      mask.getD u false ||
        (List.range G.n).any (fun c => mask.getD c false && !G.hasEdge u c))

/-- Executable checker for `CRITICAL_CLIQUE`. -/
def FinGraph.isCriticalCliqueBool (G : FinGraph) (k : ℕ) : Bool :=
  G.exactCliqueBool k &&
    (List.range G.n).all (fun u =>
      (List.range G.n).all (fun v =>
        (u == v) || G.hasEdge u v || (G.addEdge u v).hasCliqueBool (k + 1)))

/-- Graph complement `Ḡ`. -/
def FinGraph.complement (G : FinGraph) : FinGraph :=
  FinGraph.ofEdge G.n (fun u v => !G.hasEdge u v)

/-- Complete graph `K_m` on `m` vertices. -/
def FinGraph.completeGraph (m : ℕ) : FinGraph :=
  FinGraph.ofEdge m (fun _ _ => true)

/-- Clique blow-up `G[K_m]` replacing each vertex of `G` by a clique of size `m`. -/
def FinGraph.blowup (G : FinGraph) (m : ℕ) : FinGraph :=
  FinGraph.ofEdge (G.n * m) (fun x y =>
    if m = 0 then false else (x / m == y / m) || G.hasEdge (x / m) (y / m))

/-- Disjoint union `G₁ ⊔ G₂` of two graphs. -/
def FinGraph.disjUnion (G₁ G₂ : FinGraph) : FinGraph :=
  FinGraph.ofEdge (G₁.n + G₂.n) (fun x y =>
    if x < G₁.n ∧ y < G₁.n then G₁.hasEdge x y
    else if G₁.n ≤ x ∧ G₁.n ≤ y then G₂.hasEdge (x - G₁.n) (y - G₁.n)
    else false)

/-- Graph join `G₁ ∨ G₂`: preserves internal edges and adds every cross-edge. -/
def FinGraph.join (G₁ G₂ : FinGraph) : FinGraph :=
  FinGraph.ofEdge (G₁.n + G₂.n) (fun x y =>
    if x < G₁.n ∧ y < G₁.n then G₁.hasEdge x y
    else if G₁.n ≤ x ∧ G₁.n ≤ y then G₂.hasEdge (x - G₁.n) (y - G₁.n)
    else true)

/-- Canonical binary encoding of a `FinGraph`. -/
def encodeGraph (G : FinGraph) : Word :=
  let G' := FinGraph.ofEdge G.n G.hasEdge
  encodeNatUnary G'.n ++ G'.adj

/-- Canonical binary decoder for `FinGraph`. -/
def decodeGraph (w : Word) : Option FinGraph :=
  match decodeNatUnary w with
  | some (n, rest) => if rest.length == n * n then some ⟨n, rest⟩ else none
  | none => none

/-- Roundtrip property for canonical `FinGraph` encodings. -/
theorem decodeGraph_encodeGraph (G : FinGraph) :
    decodeGraph (encodeGraph G) = some (FinGraph.ofEdge G.n G.hasEdge) := by
  unfold encodeGraph decodeGraph; rw [decodeNatUnary_encodeNatUnary]; simp; rfl

/-- `FinGraph.ofEdge G.n G.hasEdge` has identical adjacency to `G`. -/
@[simp] theorem FinGraph.hasEdge_normalize (G : FinGraph) (u v : ℕ) :
    (FinGraph.ofEdge G.n G.hasEdge).hasEdge u v = G.hasEdge u v := by
  rw [FinGraph.hasEdge_ofEdge, G.hasEdge_symm v u, Bool.or_self]
  unfold FinGraph.hasEdge
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hu : u < G.n
    · by_cases hv : v < G.n
      · simp [bne_iff_ne.mpr huv, hu, hv]
      · simp [hv]
    · simp [hu]

/-- Length of `encodeGraph G` is `G.n + 1 + G.n * G.n`. -/
@[simp] theorem encodeGraph_length (G : FinGraph) :
    (encodeGraph G).length = G.n + 1 + G.n * G.n := by simp [encodeGraph]

/-- Every decoded `FinGraph` satisfies `G.n + 1 + G.n * G.n = w.length`. -/
theorem decodeGraph_length_eq {w : Word} {G : FinGraph} (h : decodeGraph w = some G) :
    G.n + 1 + G.n * G.n = w.length := by
  unfold decodeGraph at h
  cases h1 : decodeNatUnary w with
  | none => simp [h1] at h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [h1] at h
      split at h
      · rename_i hlen
        simp only [Option.some.injEq] at h; subst h
        have hlen1 := decodeNatUnary_length_eq w h1
        have hlen2 := beq_iff_eq.mp hlen
        simp only; omega
      · simp at h

/-- Canonical `EXACT_CLIQUE` language `{(G, k) | ω(G) = k}`. -/
def exactCliqueLang (w : Word) : Bool :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) => G.exactCliqueBool k
      | _, _ => false
  | none => false

/-- Canonical `EXACT_INDSET` language `{(G, k) | α(G) = k}`. -/
def exactIndSetLang (w : Word) : Bool :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) => G.exactIndSetBool k
      | _, _ => false
  | none => false

/-- Canonical `EXACT_VERTEX_COVER` language `{(G, k) | τ(G) = k}`. -/
def exactVertexCoverLang (w : Word) : Bool :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) => G.exactVertexCoverBool k
      | _, _ => false
  | none => false

/-- Canonical `CRITICAL_CLIQUE` language. -/
def criticalCliqueLang (w : Word) : Bool :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) => G.isCriticalCliqueBool k
      | _, _ => false
  | none => false

/-- Canonical `MAX_CLIQUE_INEQ_FACET` language `{(G, C) | C is a maximal clique of G}`. -/
def maxCliqueIneqLang (w : Word) : Bool :=
  match unpairWord w with
  | some (wG, mask) =>
      match decodeGraph wG with
      | some G => G.isMaximalCliqueMask mask
      | none => false
  | none => false

/-- Adds a tautological clause `[x_0, ¬x_0]` to `φ`. -/
def addTautClause (φ : CNF) : CNF :=
  ⟨max φ.numVars 1, [⟨0, false⟩, ⟨0, true⟩] :: φ.clauses⟩

/-- Flattens a `CNF` formula into its list of `(clauseIdx, literal)` occurrences. -/
def cnfOccurrences (φ : CNF) : List (ℕ × Literal) :=
  (φ.clauses.zipIdx).flatMap (fun (c, i) => c.map (fun l => (i, l)))

/-- Length of `cnfOccurrences φ` equals `φ.totalLiterals`. -/
theorem cnfOccurrences_length (φ : CNF) : (cnfOccurrences φ).length = φ.totalLiterals := by
  unfold cnfOccurrences CNF.totalLiterals
  rw [List.length_flatMap]
  have haux : ∀ (cs : List Clause) (k : ℕ),
      ((cs.zipIdx k).map (fun x => x.1.length)).sum = (cs.map List.length).sum := by
    intro cs; induction cs with
    | nil => intro _; simp
    | cons c cs ih => intro k; simp [List.zipIdx_cons, ih]
  simpa [Function.comp_def] using haux φ.clauses 0

/-- Karp's clique graph `G(φ)` for a `CNF` formula `φ`. -/
def karpGraph (φ : CNF) : FinGraph :=
  let occs := cnfOccurrences φ
  FinGraph.ofEdge occs.length (fun p q =>
    match occs[p]?, occs[q]? with
    | some (i, l₁), some (j, l₂) =>
        (i != j) && !((l₁.var == l₂.var) && (l₁.neg != l₂.neg))
    | _, _ => false)

/-- Exact PY84 blow-up join construction `(H, K)` for `SAT_UNSAT → EXACT_CLIQUE`. -/
def py84BlowupJoin (φ ψ : CNF) : FinGraph × ℕ :=
  let φ' := addTautClause φ
  let ψ' := addTautClause ψ
  let k₁ := φ'.clauses.length
  let k₂ := ψ'.clauses.length
  let m := k₂ + 1
  (((karpGraph φ').blowup m).join ((karpGraph ψ').disjUnion (FinGraph.completeGraph (k₂ - 1))),
    m * k₁ + (k₂ - 1))

/-- Concrete bitstring reduction `SAT_UNSAT → EXACT_CLIQUE`. -/
def py84SatUnsatToExactCliqueFn (w : Word) : Word :=
  match unpairWord w with
  | some (w₁, w₂) =>
      match decodeCNF w₁, decodeCNF w₂ with
      | some φ, some ψ =>
          let res := py84BlowupJoin φ ψ
          pairWord (encodeGraph res.1) (encodeNatUnary res.2)
      | _, _ => []
  | none => []

/-- Concrete bitstring reduction `EXACT_CLIQUE → EXACT_INDSET`. -/
def exactCliqueToExactIndSetFn (w : Word) : Word :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) => pairWord (encodeGraph G.complement) (encodeNatUnary k)
      | _, _ => []
  | none => []

/-- Concrete bitstring reduction `EXACT_INDSET → EXACT_VERTEX_COVER`. -/
def exactIndSetToExactVertexCoverFn (w : Word) : Word :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) =>
          if k ≤ G.n then pairWord (encodeGraph G) (encodeNatUnary (G.n - k))
          else pairWord (encodeGraph (FinGraph.completeGraph 2)) (encodeNatUnary 0)
      | _, _ => []
  | none => []

/-- Selector-variable transformation mapping `φ` to `φ'` with `#Sol(φ') = 1 + #Sol(φ)`. -/
def unsatToUniqueSatCNF (φ : CNF) : CNF :=
  let z := φ.numVars
  ⟨z + 1, φ.clauses.map (fun c => ⟨z, true⟩ :: c) ++
    (List.range z).map (fun i => [⟨z, false⟩, ⟨i, true⟩])⟩

/-- Concrete bitstring reduction `UNSAT → UNIQUE_SAT`. -/
def unsatToUniqueSatFn (w : Word) : Word :=
  match decodeCNF w with
  | some φ => encodeCNF (unsatToUniqueSatCNF φ)
  | none => encodeCNF ⟨1, [[⟨0, false⟩]]⟩

/-- Odd-cycle attachment gadget `G⁺` for `EXACT_INDSET ≤_m^p INDSET_RANK_FACET`. -/
def py84FacetPadGraph (G : FinGraph) (k : ℕ) : FinGraph × ℕ :=
  if 1 ≤ k ∧ k ≤ G.n then
    let m := 2 * k + 3
    let N := 1 + G.n * m
    let adjFn : ℕ → ℕ → Bool := fun x y =>
      if x = y then false
      else if x = 0 then decide (0 < y ∧ (y - 1) % m ≠ 0)
      else if y = 0 then decide (0 < x ∧ (x - 1) % m ≠ 0)
      else
        let ix := (x - 1) / m; let tx := (x - 1) % m
        let iy := (y - 1) / m; let ty := (y - 1) % m
        if ix = iy then decide ((tx + 1) % m = ty ∨ (ty + 1) % m = tx)
        else if tx = 0 ∧ ty = 0 then G.hasEdge ix iy
        else true
    (FinGraph.ofEdge N adjFn, k + 1)
  else if G.n = 0 ∧ k = 0 then (FinGraph.completeGraph 1, 1)
  else (FinGraph.completeGraph 2, 2)

/-- Concrete bitstring reduction `EXACT_INDSET → INDSET_RANK_FACET`. -/
def exactIndSetToRankFacetFn (w : Word) : Word :=
  match unpairWord w with
  | some (wG, wK) =>
      match decodeGraph wG, decodeNatUnary wK with
      | some G, some (k, []) =>
          let res := py84FacetPadGraph G k
          pairWord (encodeGraph res.1) (encodeNatUnary res.2)
      | _, _ => []
  | none => []

/-- Encodes a Cramer/adjugate rank-facet witness `(rows, Bflat, d)` as a binary word. -/
def encodeRankFacetCert (rows : List (List ℕ)) (Bflat : List ℤ) (d : ℤ) : Word :=
  pairWord (encodeWordList (rows.map encodeNatList))
    (pairWord (encodeIntList Bflat) (intToWord d))

/-- Decodes a Cramer/adjugate rank-facet witness `(rows, Bflat, d)`. -/
def decodeRankFacetCert (w : Word) : Option (List (List ℕ) × List ℤ × ℤ) :=
  match unpairWord w with
  | some (wRows, wRest) =>
      match decodeWordList wRows, unpairWord wRest with
      | some (rowWords, []), some (wB, wD) =>
          match rowWords.mapM decodeNatList, decodeIntList wB, wordToInt wD with
          | some rows, some Bflat, some d => some (rows, Bflat, d)
          | _, _, _ => none
      | _, _ => none
  | none => none

/-- Roundtrip theorem for `encodeRankFacetCert` / `decodeRankFacetCert`. -/
theorem decodeRankFacetCert_encodeRankFacetCert (rows : List (List ℕ)) (Bflat : List ℤ) (d : ℤ) :
    decodeRankFacetCert (encodeRankFacetCert rows Bflat d) = some (rows, Bflat, d) := by
  unfold encodeRankFacetCert decodeRankFacetCert
  simp only [unpairWord_pairWord]
  have hwl : decodeWordList (encodeWordList (rows.map encodeNatList)) =
      some (rows.map encodeNatList, []) := by
    simpa using decodeWordList_encodeWordList (rows.map encodeNatList) []
  rw [hwl]; dsimp only
  rw [mapM_map_of_left_inv encodeNatList decodeNatList decodeNatList_encodeNatList rows,
    decodeIntList_encodeIntList, wordToInt_intToWord]

/-- Checks that `row` is a duplicate-free `k`-element independent set of `G`. -/
def isIndSetRow (G : FinGraph) (k : ℕ) (row : List ℕ) : Bool :=
  (row.length == k) && row.Nodup &&
    row.all (fun u => decide (u < G.n)) &&
    row.all (fun u => row.all (fun v => !G.hasEdge u v))

/-- Executable `NP` verifier for the existential half of `INDSET_RANK_FACET`. -/
def verifyIndSetRankFacetCert (xw : Word) : Bool :=
  match unpairWord xw with
  | some (x, cert) =>
      match unpairWord x, decodeRankFacetCert cert with
      | some (wG, wK), some (rows, Bflat, d) =>
          match decodeGraph wG, decodeNatUnary wK with
          | some G, some (k, []) =>
              decide (1 ≤ G.n) && decide (1 ≤ k) &&
                (rows.length == G.n) && (Bflat.length == G.n * G.n) && decide (d ≠ 0) &&
                rows.all (isIndSetRow G k) &&
                (List.range G.n).all (fun i =>
                  (List.range G.n).all (fun j =>
                    let row := rows.getD i []
                    let dotVal : ℤ := (row.map (fun l => Bflat.getD (l * G.n + j) 0)).sum
                    decide (dotVal = if i = j then d else 0)))
          | _, _ => false
      | _, _ => false
  | none => false

/-! ## Section 4: Concrete Clocked Polynomial-Time Model and Complexity Classes -/

/-- Countable closed set of concrete polynomial-time word primitives. -/
inductive PrimOp where
  -- Identity word map.
  | id
  -- Constant binary word.
  | const (w : Word)
  -- First projection of `unpairWord`.
  | fst
  -- Second projection of `unpairWord`.
  | snd
  -- Negate head bit.
  | notBit
  -- Conjunction of head bits of paired words.
  | andBit
  -- Disjunction of head bits of paired words.
  | orBit
  -- Exact word equality on paired words.
  | eqWord
  -- Prepends constant tag bit.
  | consBit (b : Bool)
  -- Strips head bit.
  | tailWord
  -- Extracts head bit as singleton word.
  | headBit
  -- Checks witness length bound `w.length ≤ c * (x.length + 1) ^ k` on `pairWord x w`.
  | checkPolyLen (c k : ℕ)
  -- Finite-list membership decider (DFA-regular languages).
  | finiteWordMem (words : List Word)
  -- Verifies a `CNF` assignment certificate.
  | checkCNFSat
  -- Verifies a `2`-solution certificate for `¬AT_MOST_ONE_SAT`.
  | checkTwoSatWitness
  -- Verifies a clause-deletion witness list for `MIN_UNSAT`.
  | checkMinUnsatWitness
  -- Verifies a `k`-clique certificate.
  | checkCliqueWitness
  -- Verifies a `(k + 1)`-clique certificate.
  | checkCliqueSuccWitness
  -- Verifies a `k`-independent-set certificate.
  | checkIndSetWitness
  -- Verifies a `(k + 1)`-independent-set certificate.
  | checkIndSetSuccWitness
  -- Verifies a `k`-vertex-cover certificate.
  | checkVertexCoverWitness
  -- Verifies a `(< k)`-vertex-cover certificate.
  | checkVertexCoverLtWitness
  -- Verifies the `NP` half of `CRITICAL_CLIQUE`.
  | checkCriticalCliqueWitness
  -- Decides maximal-clique membership `MAX_CLIQUE_INEQ_FACET` in `O(n^2)`.
  | decideMaximalClique
  -- Verifies a Cramer/adjugate witness for `INDSET_RANK_FACET`.
  | checkIndSetRankFacetWitness
  -- PY84 blow-up join reduction `SAT_UNSAT → EXACT_CLIQUE`.
  | redSatUnsatToExactClique
  -- Complement reduction `EXACT_CLIQUE → EXACT_INDSET`.
  | redExactCliqueToExactIndSet
  -- Complement reduction `EXACT_INDSET → EXACT_VERTEX_COVER`.
  | redExactIndSetToExactVertexCover
  -- Selector-variable reduction `UNSAT → UNIQUE_SAT`.
  | redUnsatToUniqueSat
  -- Odd-cycle padding reduction `EXACT_INDSET → INDSET_RANK_FACET`.
  | redExactIndSetToRankFacet
  deriving DecidableEq

/-- Verifier for `SAT`. -/
def verifyCNFSatCert (xw : Word) : Bool :=
  match unpairWord xw with
  | some (x, w) =>
      match decodeCNF x with
      | some φ => (w.length == φ.numVars) && φ.evalWord w
      | none => false
  | none => false

/-- Verifier for `¬AT_MOST_ONE_SAT`. -/
def verifyNotAtMostOneSatCert (xw : Word) : Bool :=
  match unpairWord xw with
  | some (x, w) =>
      match decodeCNF x with
      | some φ =>
          match unpairWord w with
          | some (w₁, w₂) =>
              (w₁.length == φ.numVars) && (w₂.length == φ.numVars) &&
                (w₁ != w₂) && φ.evalWord w₁ && φ.evalWord w₂
          | none => false
      | none => true
  | none => false

/-- Verifier for the `NP` half of `MIN_UNSAT`. -/
def verifyMinUnsatCert (xw : Word) : Bool :=
  match unpairWord xw with
  | some (x, w) =>
      match decodeCNF x, decodeWordList w with
      | some φ, some (ws, []) =>
          (ws.length == φ.clauses.length) &&
            (List.range φ.clauses.length).all (fun i =>
              let wi := ws.getD i []
              (wi.length == φ.numVars) && (φ.eraseClause i).evalWord wi)
      | _, _ => false
  | none => false

/-- Generic bitmask certificate verifier for `(G, k)` graph properties. -/
def verifyGraphMaskCert (pred : FinGraph → ℕ → Word → Bool) (xw : Word) : Bool :=
  match unpairWord xw with
  | some (x, mask) =>
      match unpairWord x with
      | some (wG, wK) =>
          match decodeGraph wG, decodeNatUnary wK with
          | some G, some (k, []) => pred G k mask
          | _, _ => false
      | none => false
  | none => false

/-- Verifier for the `NP` half of `CRITICAL_CLIQUE`. -/
def verifyCriticalCliqueCert (xw : Word) : Bool :=
  match unpairWord xw with
  | some (x, w) =>
      match unpairWord x, unpairWord w with
      | some (wG, wK), some (m₀, wList) =>
          match decodeGraph wG, decodeNatUnary wK, decodeWordList wList with
          | some G, some (k, []), some (ms, []) =>
              G.isCliqueMask m₀ && (m₀.count true == k) && (ms.length == G.n * G.n) &&
                (List.range G.n).all (fun u =>
                  (List.range G.n).all (fun v =>
                    (u == v) || G.hasEdge u v ||
                      let muv := ms.getD (u * G.n + v) []
                      (G.addEdge u v).isCliqueMask muv && (muv.count true == k + 1)))
          | _, _, _ => false
      | _, _ => false
  | none => false

/-- Evaluates a `PrimOp` on a binary word. -/
def PrimOp.eval : PrimOp → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .fst, x => match unpairWord x with | some (a, _) => a | none => []
  | .snd, x => match unpairWord x with | some (_, b) => b | none => []
  | .notBit, x => [!(x.headD false)]
  | .andBit, x =>
      match unpairWord x with | some (a, b) => [a.headD false && b.headD false] | none => [false]
  | .orBit, x =>
      match unpairWord x with | some (a, b) => [a.headD false || b.headD false] | none => [false]
  | .eqWord, x =>
      match unpairWord x with | some (a, b) => [a == b] | none => [false]
  | .consBit b, x => b :: x
  | .tailWord, x => x.tail
  | .headBit, x => [x.headD false]
  | .checkPolyLen c k, x =>
      match unpairWord x with
      | some (a, b) => [decide (b.length ≤ c * (a.length + 1) ^ k)]
      | none => [false]
  | .finiteWordMem words, x => [words.contains x]
  | .checkCNFSat, x => [verifyCNFSatCert x]
  | .checkTwoSatWitness, x => [verifyNotAtMostOneSatCert x]
  | .checkMinUnsatWitness, x => [verifyMinUnsatCert x]
  | .checkCliqueWitness, x =>
      [verifyGraphMaskCert (fun G k m => G.isCliqueMask m && (m.count true == k)) x]
  | .checkCliqueSuccWitness, x =>
      [verifyGraphMaskCert (fun G k m => G.isCliqueMask m && (m.count true == k + 1)) x]
  | .checkIndSetWitness, x =>
      [verifyGraphMaskCert (fun G k m => G.isIndSetMask m && (m.count true == k)) x]
  | .checkIndSetSuccWitness, x =>
      [verifyGraphMaskCert (fun G k m => G.isIndSetMask m && (m.count true == k + 1)) x]
  | .checkVertexCoverWitness, x =>
      [verifyGraphMaskCert (fun G k m => G.isVertexCoverMask m && (m.count true == k)) x]
  | .checkVertexCoverLtWitness, x =>
      [verifyGraphMaskCert (fun G k m => G.isVertexCoverMask m && decide (m.count true < k)) x]
  | .checkCriticalCliqueWitness, x => [verifyCriticalCliqueCert x]
  | .decideMaximalClique, x => [maxCliqueIneqLang x]
  | .checkIndSetRankFacetWitness, x => [verifyIndSetRankFacetCert x]
  | .redSatUnsatToExactClique, x => py84SatUnsatToExactCliqueFn x
  | .redExactCliqueToExactIndSet, x => exactCliqueToExactIndSetFn x
  | .redExactIndSetToExactVertexCover, x => exactIndSetToExactVertexCoverFn x
  | .redUnsatToUniqueSat, x => unsatToUniqueSatFn x
  | .redExactIndSetToRankFacet, x => exactIndSetToRankFacetFn x

/-- Explicit step cost of executing a `PrimOp` on input `x`. -/
def PrimOp.cost (op : PrimOp) (x : Word) : ℕ :=
  match op with
  | .const w => w.length + 1
  | .finiteWordMem words => (words.map List.length).sum + words.length + x.length + 1
  | .redSatUnsatToExactClique => (x.length + 2) ^ 4 + (op.eval x).length + 1
  | .redExactIndSetToRankFacet => (x.length + 2) ^ 4 + (op.eval x).length + 1
  | _ => (x.length + 2) ^ 3 + (op.eval x).length + 1

/-- Output length bound for `py84SatUnsatToExactCliqueFn`. -/
theorem py84SatUnsatToExactCliqueFn_length_le (x : Word) :
    (py84SatUnsatToExactCliqueFn x).length ≤ 300 * (x.length + 1) ^ 4 := by
  unfold py84SatUnsatToExactCliqueFn
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨w₁, w₂⟩
      dsimp only
      cases h1 : decodeCNF w₁ with
      | none => simp
      | some φ =>
          cases h2 : decodeCNF w₂ with
          | none => simp
          | some ψ =>
              have hpx := decodePrefixed_length_eq x hu
              have hb1 := (decodeCNF_bounds h1).2
              have hb2 := (decodeCNF_bounds h2).2
              have hN : (py84BlowupJoin φ ψ).1.n ≤ 10 * (x.length + 1) ^ 2 := by
                simp only [py84BlowupJoin, FinGraph.join, FinGraph.blowup, FinGraph.disjUnion,
                  FinGraph.completeGraph, karpGraph, FinGraph.ofEdge_n, addTautClause,
                  cnfOccurrences_length, CNF.totalLiterals, List.length_cons, List.length_nil,
                  List.map_cons, List.sum_cons, Nat.add_sub_cancel]
                have hlit1 : (φ.clauses.map List.length).sum ≤ x.length := by
                  simp only [CNF.totalLiterals] at hb1; omega
                have hlit2 : (ψ.clauses.map List.length).sum ≤ x.length := by
                  simp only [CNF.totalLiterals] at hb2; omega
                have hcl2 : ψ.clauses.length ≤ x.length := by omega
                have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
                nlinarith
              have hK : (py84BlowupJoin φ ψ).2 ≤ 6 * (x.length + 1) ^ 2 := by
                simp only [py84BlowupJoin, addTautClause, List.length_cons, Nat.add_sub_cancel]
                have hcl1 : φ.clauses.length ≤ x.length := by omega
                have hcl2 : ψ.clauses.length ≤ x.length := by omega
                have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
                nlinarith
              dsimp only
              rw [pairWord_length, encodeGraph_length, encodeNatUnary_length]
              have hN2 : (py84BlowupJoin φ ψ).1.n * (py84BlowupJoin φ ψ).1.n ≤
                  100 * (x.length + 1) ^ 4 := by
                calc _ ≤ (10 * (x.length + 1) ^ 2) * (10 * (x.length + 1) ^ 2) := Nat.mul_le_mul hN hN
                  _ = 100 * (x.length + 1) ^ 4 := by ring
              have h24 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 4 :=
                pow_le_pow_of_le (by omega) (by omega)
              have h14 : 1 ≤ (x.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
              nlinarith

/-- Output length bound for `exactCliqueToExactIndSetFn`. -/
theorem exactCliqueToExactIndSetFn_length_le (x : Word) :
    (exactCliqueToExactIndSetFn x).length ≤ 10 * (x.length + 1) ^ 2 := by
  unfold exactCliqueToExactIndSetFn
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩
      dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  have hpx := decodePrefixed_length_eq x hu
                  have hlG := decodeGraph_length_eq hG
                  have hlK := decodeNatUnary_length_eq wK hK
                  simp only [pairWord_length, encodeGraph_length, encodeNatUnary_length,
                    FinGraph.complement, FinGraph.ofEdge_n]
                  have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
                  nlinarith

/-- Output length bound for `exactIndSetToExactVertexCoverFn`. -/
theorem exactIndSetToExactVertexCoverFn_length_le (x : Word) :
    (exactIndSetToExactVertexCoverFn x).length ≤ 20 * (x.length + 1) ^ 2 := by
  unfold exactIndSetToExactVertexCoverFn
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩
      dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  have hpx := decodePrefixed_length_eq x hu
                  have hlG := decodeGraph_length_eq hG
                  have hsub : G.n - k ≤ G.n := Nat.sub_le _ _
                  have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
                  dsimp only
                  split <;> simp only [pairWord_length, encodeGraph_length, encodeNatUnary_length,
                    FinGraph.completeGraph, FinGraph.ofEdge_n] <;> nlinarith

/-- Output length bound for `unsatToUniqueSatFn`. -/
theorem unsatToUniqueSatFn_length_le (x : Word) :
    (unsatToUniqueSatFn x).length ≤ 80 * (x.length + 1) ^ 3 := by
  unfold unsatToUniqueSatFn
  cases hd : decodeCNF x with
  | none =>
      dsimp only
      have hlen : (encodeCNF ⟨1, [[⟨0, false⟩]]⟩).length ≤ 40 := by
        simp [encodeCNF, encodeClause, literalToWord, natToBits, encodeWordList, encodePrefixed,
          encodeNatUnary]
      have : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      omega
  | some φ =>
      have ⟨hwf, hbd⟩ := decodeCNF_bounds hd
      have hlit : ∀ l : Literal, l.var ≤ φ.numVars → (literalToWord l).length ≤ φ.numVars + 2 := by
        intro l hl
        have h1 := natToBits_length_le l.var
        have h2 : Nat.log 2 l.var ≤ l.var := Nat.log_le_self 2 l.var
        simp only [literalToWord, List.length_cons]; omega
      have hcl_len : ∀ c : Clause, (∀ l ∈ c, l.var ≤ φ.numVars) →
          (encodeClause c).length ≤ c.length * (2 * φ.numVars + 6) + 1 := by
        intro c hc; unfold encodeClause
        have h1 := encodeWordList_length_le (c.map literalToWord) (φ.numVars + 2) (fun w hw => by
          rcases List.mem_map.mp hw with ⟨l, hl, rfl⟩; exact hlit l (hc l hl))
        rw [List.length_map] at h1
        have h2 : 2 * (φ.numVars + 2) + 2 = 2 * φ.numVars + 6 := by omega
        rwa [h2] at h1
      simp only [encodeCNF, unsatToUniqueSatCNF, List.length_append, encodeNatUnary_length]
      set cs := φ.clauses.map (fun c => ⟨φ.numVars, true⟩ :: c) ++
        (List.range φ.numVars).map (fun i => [⟨φ.numVars, false⟩, ⟨i, true⟩])
      have hcs_len : cs.length = φ.clauses.length + φ.numVars := by simp [cs]
      have hmax_c : ∀ c ∈ cs, (encodeClause c).length ≤ (x.length + 2) * (2 * x.length + 6) + 1 := by
        intro c hc
        rcases List.mem_append.mp hc with hm | hm
        · rcases List.mem_map.mp hm with ⟨c₀, hc₀, rfl⟩
          have h1 := hcl_len (⟨φ.numVars, true⟩ :: c₀) (fun l hl => by
            rcases List.mem_cons.mp hl with rfl | hl₀
            · exact le_rfl
            · exact Nat.le_of_lt (hwf c₀ hc₀ l hl₀))
          have hc₀_le : c₀.length ≤ φ.totalLiterals :=
            list_le_sum_of_mem (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
          simp only [List.length_cons] at h1
          have hnv : φ.numVars ≤ x.length := by omega
          have htl : φ.totalLiterals ≤ x.length := by omega
          nlinarith
        · rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
          have hi' := List.mem_range.mp hi
          have h1 := hcl_len [⟨φ.numVars, false⟩, ⟨i, true⟩] (fun l hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact le_rfl
            · exact Nat.le_of_lt hi')
          simp only [List.length_cons, List.length_nil] at h1
          have hnv : φ.numVars ≤ x.length := by omega
          nlinarith
      have hwl := encodeWordList_length_le (cs.map encodeClause)
        ((x.length + 2) * (2 * x.length + 6) + 1) (fun w hw => by
          rcases List.mem_map.mp hw with ⟨c, hc, rfl⟩; exact hmax_c c hc)
      rw [List.length_map, hcs_len] at hwl
      have hnv : φ.numVars ≤ x.length := by omega
      have hcln : φ.clauses.length ≤ x.length := by omega
      have hpow : (x.length + 1) ^ 3 = (x.length + 1) * (x.length + 1) * (x.length + 1) := by ring
      nlinarith

/-- Output length bound for `exactIndSetToRankFacetFn`. -/
theorem exactIndSetToRankFacetFn_length_le (x : Word) :
    (exactIndSetToRankFacetFn x).length ≤ 100 * (x.length + 1) ^ 4 := by
  unfold exactIndSetToRankFacetFn
  cases hu : unpairWord x with
  | none => simp
  | some p =>
      rcases p with ⟨wG, wK⟩
      dsimp only
      cases hG : decodeGraph wG with
      | none => simp
      | some G =>
          cases hK : decodeNatUnary wK with
          | none => simp
          | some q =>
              rcases q with ⟨k, qrest⟩
              cases qrest with
              | cons _ _ => simp
              | nil =>
                  have hpx := decodePrefixed_length_eq x hu
                  have hlG := decodeGraph_length_eq hG
                  have hlK := decodeNatUnary_length_eq wK hK
                  have h14 : 1 ≤ (x.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
                  have h24 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 4 :=
                    pow_le_pow_of_le (by omega) (by omega)
                  have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
                  dsimp only
                  unfold py84FacetPadGraph
                  split
                  · simp only [pairWord_length, encodeGraph_length, encodeNatUnary_length, FinGraph.ofEdge_n]
                    have hN : 1 + G.n * (2 * k + 3) ≤ 3 * (x.length + 1) ^ 2 := by nlinarith
                    have hN2 : (1 + G.n * (2 * k + 3)) * (1 + G.n * (2 * k + 3)) ≤
                        9 * (x.length + 1) ^ 4 := by
                      calc _ ≤ (3 * (x.length + 1) ^ 2) * (3 * (x.length + 1) ^ 2) := Nat.mul_le_mul hN hN
                        _ = 9 * (x.length + 1) ^ 4 := by ring
                    nlinarith
                  · split <;> simp only [pairWord_length, encodeGraph_length, encodeNatUnary_length,
                      FinGraph.completeGraph, FinGraph.ofEdge_n] <;> nlinarith

/-- Every `PrimOp` satisfies an explicit polynomial bound on both step cost and output length. -/
theorem PrimOp.cost_and_len_poly (op : PrimOp) :
    ∃ c k : ℕ, ∀ x : Word,
      op.cost x ≤ c * (x.length + 1) ^ k ∧ (op.eval x).length ≤ c * (x.length + 1) ^ k := by
  have h13 : ∀ n : ℕ, 1 ≤ (n + 1) ^ 3 ∧ n + 1 ≤ (n + 1) ^ 3 ∧ (n + 1) ^ 2 ≤ (n + 1) ^ 3 :=
    fun n => ⟨Nat.one_le_pow 3 _ (by omega), Nat.le_self_pow (by omega) _,
      pow_le_pow_of_le (by omega) (by omega)⟩
  cases op with
  | const w => exact ⟨w.length + 1, 0, fun _ => by simp [PrimOp.cost, PrimOp.eval]⟩
  | finiteWordMem words =>
      refine ⟨(words.map List.length).sum + words.length + 2, 1, fun x => ?_⟩
      simp only [PrimOp.cost, PrimOp.eval, List.length_singleton, pow_one]
      constructor <;> nlinarith
  | redSatUnsatToExactClique =>
      refine ⟨350, 4, fun x => ?_⟩
      have hlen := py84SatUnsatToExactCliqueFn_length_le x
      have h4 := pow_add_two_le x.length 4
      have h14 : 1 ≤ (x.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      simp only [PrimOp.cost, PrimOp.eval]; omega
  | redExactIndSetToRankFacet =>
      refine ⟨120, 4, fun x => ?_⟩
      have hlen := exactIndSetToRankFacetFn_length_le x
      have h4 := pow_add_two_le x.length 4
      have h14 : 1 ≤ (x.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      simp only [PrimOp.cost, PrimOp.eval]; omega
  | redExactCliqueToExactIndSet =>
      refine ⟨24, 3, fun x => ?_⟩
      have h1 := exactCliqueToExactIndSetFn_length_le x
      have h2 := pow_add_two_le x.length 3
      have ⟨h3a, _, h3c⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval]; constructor <;> omega
  | redExactIndSetToExactVertexCover =>
      refine ⟨36, 3, fun x => ?_⟩
      have h1 := exactIndSetToExactVertexCoverFn_length_le x
      have h2 := pow_add_two_le x.length 3
      have ⟨h3a, _, h3c⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval]; constructor <;> omega
  | redUnsatToUniqueSat =>
      refine ⟨96, 3, fun x => ?_⟩
      have h1 := unsatToUniqueSatFn_length_le x
      have h2 := pow_add_two_le x.length 3
      have ⟨h3a, _, _⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval]; constructor <;> omega
  | id =>
      refine ⟨16, 3, fun x => ?_⟩
      have h2 := pow_add_two_le x.length 3; have ⟨h3a, h3b, _⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval]; constructor <;> omega
  | fst =>
      refine ⟨16, 3, fun x => ?_⟩
      have hlen : (PrimOp.fst.eval x).length ≤ x.length := by
        simp only [PrimOp.eval]
        cases hu : unpairWord x with
        | none => simp
        | some p => dsimp only; have := decodePrefixed_length_eq x hu; omega
      have h2 := pow_add_two_le x.length 3; have ⟨h3a, h3b, _⟩ := h13 x.length
      simp only [PrimOp.cost]; constructor <;> omega
  | snd =>
      refine ⟨16, 3, fun x => ?_⟩
      have hlen : (PrimOp.snd.eval x).length ≤ x.length := by
        simp only [PrimOp.eval]
        cases hu : unpairWord x with
        | none => simp
        | some p => dsimp only; have := decodePrefixed_length_eq x hu; omega
      have h2 := pow_add_two_le x.length 3; have ⟨h3a, h3b, _⟩ := h13 x.length
      simp only [PrimOp.cost]; constructor <;> omega
  | consBit b =>
      refine ⟨16, 3, fun x => ?_⟩
      have h2 := pow_add_two_le x.length 3; have ⟨h3a, h3b, _⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval, List.length_cons]; constructor <;> omega
  | tailWord =>
      refine ⟨16, 3, fun x => ?_⟩
      have h2 := pow_add_two_le x.length 3; have ⟨h3a, h3b, _⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval, List.length_tail]; constructor <;> omega
  | notBit | andBit | orBit | eqWord | headBit | checkPolyLen _ _ | checkCNFSat
  | checkTwoSatWitness | checkMinUnsatWitness | checkCliqueWitness | checkCliqueSuccWitness
  | checkIndSetWitness | checkIndSetSuccWitness | checkVertexCoverWitness
  | checkVertexCoverLtWitness | checkCriticalCliqueWitness | decideMaximalClique
  | checkIndSetRankFacetWitness =>
      refine ⟨16, 3, fun x => ?_⟩
      have h2 := pow_add_two_le x.length 3; have ⟨h3a, _, _⟩ := h13 x.length
      simp only [PrimOp.cost, PrimOp.eval]
      first | (simp only [List.length_cons, List.length_nil]; constructor <;> omega)
            | (split <;> (simp only [List.length_cons, List.length_nil]; constructor <;> omega))

/-- Concrete syntactic polynomial-time word program language. -/
inductive WordProg where
  -- Execute a concrete primitive operation.
  | prim (op : PrimOp)
  -- Sequential composition (`p₂ (p₁ x)`).
  | comp (p₁ p₂ : WordProg)
  -- Parallel pairing (`pairWord (p₁ x) (p₂ x)`).
  | pair (p₁ p₂ : WordProg)
  -- Conditional branch on the head bit of `cond x`.
  | ite (cond tBranch fBranch : WordProg)
  deriving DecidableEq

/-- Executable semantics of `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .prim op, x => op.eval x
  | .comp p₁ p₂, x => p₂.eval (p₁.eval x)
  | .pair p₁ p₂, x => pairWord (p₁.eval x) (p₂.eval x)
  | .ite cond tB fB, x => if (cond.eval x).headD false then tB.eval x else fB.eval x

/-- Explicit step count of `WordProg` on input `x`. -/
def WordProg.steps : WordProg → Word → ℕ
  | .prim op, x => op.cost x
  | .comp p₁ p₂, x => p₁.steps x + p₂.steps (p₁.eval x) + 1
  | .pair p₁ p₂, x => p₁.steps x + p₂.steps x + 2 * (p₁.eval x).length + (p₂.eval x).length + 2
  | .ite cond tB fB, x =>
      cond.steps x + (if (cond.eval x).headD false then tB.steps x else fB.steps x) + 1

/-- Every `WordProg` runs in polynomial time and produces polynomial-length outputs. -/
theorem WordProg.poly_bound (p : WordProg) :
    ∃ c k : ℕ, ∀ x : Word,
      p.steps x ≤ c * (x.length + 1) ^ k ∧ (p.eval x).length ≤ c * (x.length + 1) ^ k := by
  induction p with
  | prim op => exact op.cost_and_len_poly
  | comp p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c₁, k₁, h₁⟩ := ih₁; obtain ⟨c₂, k₂, h₂⟩ := ih₂
      refine ⟨c₁ + c₂ * (c₁ + 1) ^ k₂ + 1, k₁ + k₁ * k₂, fun x => ?_⟩
      have hx1 : 1 ≤ x.length + 1 := by omega
      have ⟨hs₁, hl₁⟩ := h₁ x; have ⟨hs₂, hl₂⟩ := h₂ (p₁.eval x)
      have hpow : ((p₁.eval x).length + 1) ^ k₂ ≤ (c₁ + 1) ^ k₂ * (x.length + 1) ^ (k₁ * k₂) :=
        le_trans (Nat.pow_le_pow_left (by omega) k₂) (poly_comp_pow_le hx1)
      have hp1 := pow_le_pow_of_le hx1 (Nat.le_add_right k₁ (k₁ * k₂))
      have hp2 := pow_le_pow_of_le hx1 (Nat.le_add_left (k₁ * k₂) k₁)
      have hp0 : 1 ≤ (x.length + 1) ^ (k₁ + k₁ * k₂) := Nat.one_le_pow _ _ hx1
      have hmul : c₂ * ((p₁.eval x).length + 1) ^ k₂ ≤
          c₂ * (c₁ + 1) ^ k₂ * (x.length + 1) ^ (k₁ + k₁ * k₂) := by
        calc _ ≤ c₂ * ((c₁ + 1) ^ k₂ * (x.length + 1) ^ (k₁ * k₂)) := Nat.mul_le_mul_left c₂ hpow
          _ = c₂ * (c₁ + 1) ^ k₂ * (x.length + 1) ^ (k₁ * k₂) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hp2
      have hs₁' := le_trans hs₁ (Nat.mul_le_mul_left c₁ hp1)
      simp only [WordProg.steps, WordProg.eval]; constructor <;> nlinarith
  | pair p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c₁, k₁, h₁⟩ := ih₁; obtain ⟨c₂, k₂, h₂⟩ := ih₂
      refine ⟨3 * c₁ + 2 * c₂ + 2, max k₁ k₂, fun x => ?_⟩
      have hx1 : 1 ≤ x.length + 1 := by omega
      have ⟨hs₁, hl₁⟩ := h₁ x; have ⟨hs₂, hl₂⟩ := h₂ x
      have hp1 := pow_le_pow_of_le hx1 (le_max_left k₁ k₂)
      have hp2 := pow_le_pow_of_le hx1 (le_max_right k₁ k₂)
      have hp0 : 1 ≤ (x.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ hx1
      have := le_trans hs₁ (Nat.mul_le_mul_left c₁ hp1)
      have := le_trans hl₁ (Nat.mul_le_mul_left c₁ hp1)
      have := le_trans hs₂ (Nat.mul_le_mul_left c₂ hp2)
      have := le_trans hl₂ (Nat.mul_le_mul_left c₂ hp2)
      simp only [WordProg.steps, WordProg.eval, pairWord_length]; constructor <;> nlinarith
  | ite cond tB fB ihc iht ihf =>
      obtain ⟨c₀, k₀, h₀⟩ := ihc; obtain ⟨c₁, k₁, h₁⟩ := iht; obtain ⟨c₂, k₂, h₂⟩ := ihf
      refine ⟨c₀ + c₁ + c₂ + 1, max k₀ (max k₁ k₂), fun x => ?_⟩
      have hx1 : 1 ≤ x.length + 1 := by omega
      have ⟨hs₀, _⟩ := h₀ x; have ⟨hs₁, hl₁⟩ := h₁ x; have ⟨hs₂, hl₂⟩ := h₂ x
      have hp0 := pow_le_pow_of_le hx1 (le_max_left k₀ (max k₁ k₂))
      have hp1 := pow_le_pow_of_le hx1 (le_trans (le_max_left k₁ k₂) (le_max_right k₀ _))
      have hp2 := pow_le_pow_of_le hx1 (le_trans (le_max_right k₁ k₂) (le_max_right k₀ _))
      have hp : 1 ≤ (x.length + 1) ^ max k₀ (max k₁ k₂) := Nat.one_le_pow _ _ hx1
      have := le_trans hs₀ (Nat.mul_le_mul_left c₀ hp0)
      have := le_trans hs₁ (Nat.mul_le_mul_left c₁ hp1)
      have := le_trans hl₁ (Nat.mul_le_mul_left c₁ hp1)
      have := le_trans hs₂ (Nat.mul_le_mul_left c₂ hp2)
      have := le_trans hl₂ (Nat.mul_le_mul_left c₂ hp2)
      simp only [WordProg.steps, WordProg.eval]; split <;> constructor <;> nlinarith

/-- Clocked deterministic polynomial-time class `P`. -/
def InP (L : Word → Bool) : Prop :=
  ∃ (p : WordProg) (c k : ℕ),
    (∀ x : Word, p.steps x ≤ c * (x.length + 1) ^ k) ∧
    (∀ x : Word, (p.eval x).headD false = L x)

/-- Helper constructor for `InP` directly from a `WordProg`. -/
theorem inP_of_wordProg {L : Word → Bool} (p : WordProg)
    (heval : ∀ x : Word, (p.eval x).headD false = L x) : InP L := by
  obtain ⟨c, k, hck⟩ := p.poly_bound
  exact ⟨p, c, k, fun x => (hck x).1, heval⟩

/-- Deterministic polynomial-time computable word function (`FP`). -/
def PolyTimeFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c k : ℕ),
    (∀ x : Word, p.steps x ≤ c * (x.length + 1) ^ k ∧ (p.eval x).length ≤ c * (x.length + 1) ^ k) ∧
    (∀ x : Word, p.eval x = f x)

/-- Helper constructor for `PolyTimeFn` directly from a `WordProg`. -/
theorem polyTimeFn_of_wordProg {f : Word → Word} (p : WordProg)
    (heval : ∀ x : Word, p.eval x = f x) : PolyTimeFn f := by
  obtain ⟨c, k, hck⟩ := p.poly_bound
  exact ⟨p, c, k, hck, heval⟩

/-- Polynomial-time many-one reducibility `L₁ ≤_m^p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, PolyTimeFn f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (L : Word → Bool) : PolyManyOneRed L L :=
  ⟨id, polyTimeFn_of_wordProg (.prim .id) (fun _ => rfl), fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {L₁ L₂ L₃ : Word → Bool}
    (h₁₂ : PolyManyOneRed L₁ L₂) (h₂₃ : PolyManyOneRed L₂ L₃) : PolyManyOneRed L₁ L₃ := by
  rcases h₁₂ with ⟨f, ⟨pf, _, _, _, hpf⟩, hred₁⟩
  rcases h₂₃ with ⟨g, ⟨pg, _, _, _, hpg⟩, hred₂⟩
  exact ⟨fun x => g (f x), polyTimeFn_of_wordProg (.comp pf pg) (fun x => by
    simp [WordProg.eval, hpf, hpg]), fun x => by rw [hred₁, hred₂]⟩

/-- Nondeterministic polynomial time `NP`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ V : Word → Bool, InP V ∧ ∃ c k : ℕ,
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V (pairWord x w) = true

/-- Co-nondeterministic polynomial time `co-NP`. -/
def InCoNP (L : Word → Bool) : Prop := InNP (fun x => !L x)

/-- Papadimitriou–Yannakakis difference class `D^P = {L₁ ∩ L₂ | L₁ ∈ NP ∧ L₂ ∈ co-NP}`. -/
def InDP (L : Word → Bool) : Prop :=
  ∃ L₁ L₂ : Word → Bool, InNP L₁ ∧ InCoNP L₂ ∧ ∀ x : Word, L x = (L₁ x && L₂ x)

/-- Complement class `co-D^P = {L̄ | L ∈ D^P}`. -/
def InCoDP (L : Word → Bool) : Prop := InDP (fun x => !L x)

/-- `NP`-hardness under `≤_m^p`. -/
def IsNPHard (L : Word → Bool) : Prop := ∀ A : Word → Bool, InNP A → PolyManyOneRed A L

/-- `NP`-completeness under `≤_m^p`. -/
def IsNPComplete (L : Word → Bool) : Prop := InNP L ∧ IsNPHard L

/-- `D^P`-hardness under `≤_m^p`. -/
def IsDPHard (L : Word → Bool) : Prop := ∀ A : Word → Bool, InDP A → PolyManyOneRed A L

/-- `D^P`-completeness under `≤_m^p`. -/
def IsDPComplete (L : Word → Bool) : Prop := InDP L ∧ IsDPHard L

/-- Oracle-equipped clocked polynomial-time program syntax (for `P^{NP[2]}` and `Δ_2^P`). -/
inductive OracleWordProg where
  -- Pure zero-oracle `WordProg`.
  | pure (p : WordProg)
  -- Adaptive oracle query returning `[O (q x)]`.
  | query (q : OracleWordProg)
  -- Sequential composition.
  | comp (p₁ p₂ : OracleWordProg)
  -- Parallel pairing.
  | pair (p₁ p₂ : OracleWordProg)
  -- Conditional branch.
  | ite (cond tBranch fBranch : OracleWordProg)
  deriving DecidableEq

/-- Evaluates an `OracleWordProg` relative to oracle `O`. -/
def OracleWordProg.eval (O : Word → Bool) : OracleWordProg → Word → Word
  | .pure p, x => p.eval x
  | .query q, x => [O (q.eval O x)]
  | .comp p₁ p₂, x => p₂.eval O (p₁.eval O x)
  | .pair p₁ p₂, x => pairWord (p₁.eval O x) (p₂.eval O x)
  | .ite cond tB fB, x => if (cond.eval O x).headD false then tB.eval O x else fB.eval O x

/-- Step count of an `OracleWordProg` relative to `O`. -/
def OracleWordProg.steps (O : Word → Bool) : OracleWordProg → Word → ℕ
  | .pure p, x => p.steps x
  | .query q, x => q.steps O x + (q.eval O x).length + 1
  | .comp p₁ p₂, x => p₁.steps O x + p₂.steps O (p₁.eval O x) + 1
  | .pair p₁ p₂, x =>
      p₁.steps O x + p₂.steps O x + 2 * (p₁.eval O x).length + (p₂.eval O x).length + 2
  | .ite cond tB fB, x =>
      cond.steps O x + (if (cond.eval O x).headD false then tB.steps O x else fB.steps O x) + 1

/-- Number of oracle queries made by an `OracleWordProg`. -/
def OracleWordProg.queryCount (O : Word → Bool) : OracleWordProg → Word → ℕ
  | .pure _, _ => 0
  | .query q, x => q.queryCount O x + 1
  | .comp p₁ p₂, x => p₁.queryCount O x + p₂.queryCount O (p₁.eval O x)
  | .pair p₁ p₂, x => p₁.queryCount O x + p₂.queryCount O x
  | .ite cond tB fB, x =>
      cond.queryCount O x +
        (if (cond.eval O x).headD false then tB.queryCount O x else fB.queryCount O x)

/-- Polynomial-time oracle class `P^O`. -/
def InPOracle (O L : Word → Bool) : Prop :=
  ∃ (p : OracleWordProg) (c k : ℕ),
    (∀ x : Word, p.steps O x ≤ c * (x.length + 1) ^ k) ∧
    (∀ x : Word, (p.eval O x).headD false = L x)

/-- Bounded-query polynomial-time oracle class `P^{O[q]}`. -/
def InPOracleBounded (O : Word → Bool) (q : ℕ) (L : Word → Bool) : Prop :=
  ∃ (p : OracleWordProg) (c k : ℕ),
    (∀ x : Word, p.steps O x ≤ c * (x.length + 1) ^ k) ∧
    (∀ x : Word, p.queryCount O x ≤ q) ∧
    (∀ x : Word, (p.eval O x).headD false = L x)

/-- Two-query `NP`-oracle class `P^{NP[2]}`. -/
def InPNP2 (L : Word → Bool) : Prop := ∃ O : Word → Bool, InNP O ∧ InPOracleBounded O 2 L

/-- Second level deterministic polynomial hierarchy `Δ_2^P = P^{NP}`. -/
def InDelta2P (L : Word → Bool) : Prop := ∃ O : Word → Bool, InNP O ∧ InPOracle O L

/-! ## Section 5: Structural Complexity Theorems for `D^P` and `co-D^P` -/

/-- The constant-true language belongs to `P`. -/
theorem inP_const_true : InP (fun _ => true) :=
  inP_of_wordProg (.prim (.const [true])) (fun _ => rfl)

/-- The constant-false language belongs to `P`. -/
theorem inP_const_false : InP (fun _ => false) :=
  inP_of_wordProg (.prim (.const [false])) (fun _ => rfl)

/-- `P` is closed under complementation. -/
theorem inP_compl {L : Word → Bool} (h : InP L) : InP (fun x => !L x) := by
  rcases h with ⟨p, _, _, _, hp⟩
  exact inP_of_wordProg (.comp p (.prim .notBit)) (fun x => by
    simp only [WordProg.eval, PrimOp.eval, List.headD_cons, hp])

/-- `P` is closed under `≤_m^p` pullbacks. -/
theorem inP_pullback {L₁ L₂ : Word → Bool} (hred : PolyManyOneRed L₁ L₂) (h₂ : InP L₂) : InP L₁ := by
  rcases hred with ⟨f, ⟨pf, _, _, _, hpf⟩, hiff⟩
  rcases h₂ with ⟨p₂, _, _, _, hp₂⟩
  exact inP_of_wordProg (.comp pf p₂) (fun x => by
    simp only [WordProg.eval, hpf, hp₂, hiff])

/-- `P` is closed under finite intersection. -/
theorem inP_inter {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨p₁, _, _, _, hp₁⟩; rcases h₂ with ⟨p₂, _, _, _, hp₂⟩
  exact inP_of_wordProg (.comp (.pair p₁ p₂) (.prim .andBit)) (fun x => by
    simp only [WordProg.eval, PrimOp.eval, unpairWord_pairWord, List.headD_cons, hp₁, hp₂])

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Word → Bool} (h : InP L) : InNP L := by
  rcases h with ⟨p, _, _, _, hp⟩
  refine ⟨fun xw => L (PrimOp.fst.eval xw),
    inP_of_wordProg (.comp (.prim .fst) p) (fun xw => by simp only [WordProg.eval, hp]),
    0, 0, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp, by simpa [PrimOp.eval] using hx⟩
  · rintro ⟨_, _, hw⟩; simpa [PrimOp.eval] using hw

/-- `P ⊆ co-NP`. -/
theorem inP_subset_inCoNP {L : Word → Bool} (h : InP L) : InCoNP L := inP_subset_inNP (inP_compl h)

/-- Complement duality `InNP L ↔ InCoNP (fun x => !L x)`. -/
theorem inNP_iff_inCoNP_compl (L : Word → Bool) : InNP L ↔ InCoNP (fun x => !L x) := by
  unfold InCoNP; have heq : (fun x => !!L x) = L := by funext x; simp
  rw [heq]

/-- `NP` is closed under `≤_m^p` pullbacks. -/
theorem inNP_closed_under_polyManyOneRed {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InNP L₂) : InNP L₁ := by
  rcases hred with ⟨f, ⟨pf, cf, kf, hpf_bd, hpf⟩, hiff⟩
  rcases h₂ with ⟨V, ⟨pV, _, _, _, hpV⟩, cV, kV, hV⟩
  let pairFxW : WordProg := .pair (.comp (.prim .fst) pf) (.prim .snd)
  let pV' : WordProg :=
    .comp (.pair (.comp pairFxW (.prim (.checkPolyLen cV kV))) (.comp pairFxW pV)) (.prim .andBit)
  refine ⟨fun xw => (pV'.eval xw).headD false, inP_of_wordProg pV' (fun _ => rfl),
    cV * (cf + 1) ^ kV, kf * kV, fun x => ?_⟩
  rw [hiff x, hV (f x)]
  have hlen : (f x).length ≤ cf * (x.length + 1) ^ kf := by rw [← hpf x]; exact (hpf_bd x).2
  have hpoly : ((f x).length + 1) ^ kV ≤ (cf + 1) ^ kV * (x.length + 1) ^ (kf * kV) :=
    le_trans (Nat.pow_le_pow_left (by omega) kV) (poly_comp_pow_le (by omega))
  constructor
  · rintro ⟨w, hwlen, hVw⟩
    refine ⟨w, ?_, ?_⟩
    · calc w.length ≤ cV * ((f x).length + 1) ^ kV := hwlen
        _ ≤ cV * ((cf + 1) ^ kV * (x.length + 1) ^ (kf * kV)) := Nat.mul_le_mul_left cV hpoly
        _ = cV * (cf + 1) ^ kV * (x.length + 1) ^ (kf * kV) := by ring
    · simp only [pV', pairFxW, WordProg.eval, PrimOp.eval, unpairWord_pairWord, hpf, hpV,
        List.headD_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hwlen, hVw⟩
  · rintro ⟨w, _, hVw⟩
    simp only [pV', pairFxW, WordProg.eval, PrimOp.eval, unpairWord_pairWord, hpf, hpV,
      List.headD_cons, Bool.and_eq_true, decide_eq_true_eq] at hVw
    exact ⟨w, hVw.1, hVw.2⟩

/-- `co-NP` is closed under `≤_m^p` pullbacks. -/
theorem inCoNP_closed_under_polyManyOneRed {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InCoNP L₂) : InCoNP L₁ := by
  rcases hred with ⟨f, hf, hiff⟩
  exact inNP_closed_under_polyManyOneRed ⟨f, hf, fun x => by simp [hiff x]⟩ h₂

/-- `NP` is closed under finite intersection. -/
theorem inNP_inter {L₁ L₂ : Word → Bool} (h₁ : InNP L₁) (h₂ : InNP L₂) :
    InNP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨V₁, ⟨p₁, _, _, _, hp₁⟩, c₁, k₁, hV₁⟩
  rcases h₂ with ⟨V₂, ⟨p₂, _, _, _, hp₂⟩, c₂, k₂, hV₂⟩
  let xw1 : WordProg := .pair (.prim .fst) (.comp (.prim .snd) (.prim .fst))
  let xw2 : WordProg := .pair (.prim .fst) (.comp (.prim .snd) (.prim .snd))
  let chk1 : WordProg :=
    .comp (.pair (.comp xw1 (.prim (.checkPolyLen c₁ k₁))) (.comp xw1 p₁)) (.prim .andBit)
  let chk2 : WordProg :=
    .comp (.pair (.comp xw2 (.prim (.checkPolyLen c₂ k₂))) (.comp xw2 p₂)) (.prim .andBit)
  let pV : WordProg := .comp (.pair chk1 chk2) (.prim .andBit)
  refine ⟨fun xw => (pV.eval xw).headD false, inP_of_wordProg pV (fun _ => rfl),
    2 * c₁ + c₂ + 1, max k₁ k₂, fun x => ?_⟩
  have hp1m := pow_le_pow_of_le (N := x.length + 1) (by omega) (le_max_left k₁ k₂)
  have hp2m := pow_le_pow_of_le (N := x.length + 1) (by omega) (le_max_right k₁ k₂)
  have hp0 : 1 ≤ (x.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
  rw [Bool.and_eq_true, hV₁ x, hV₂ x]
  constructor
  · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
    refine ⟨pairWord w₁ w₂, ?_, ?_⟩
    · rw [pairWord_length]
      have := le_trans hw₁ (Nat.mul_le_mul_left c₁ hp1m)
      have := le_trans hw₂ (Nat.mul_le_mul_left c₂ hp2m); nlinarith
    · simp only [pV, chk1, chk2, xw1, xw2, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
        List.headD_cons, Bool.and_eq_true, decide_eq_true_eq, hp₁, hp₂]
      exact ⟨⟨hw₁, h1⟩, ⟨hw₂, h2⟩⟩
  · rintro ⟨w, _, hw⟩
    simp only [pV, chk1, chk2, xw1, xw2, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
      List.headD_cons, Bool.and_eq_true, decide_eq_true_eq, hp₁, hp₂] at hw
    cases hu : unpairWord w with
    | none =>
        simp only [hu, List.length_nil, Nat.zero_le, true_and] at hw
        exact ⟨⟨[], Nat.zero_le _, hw.1⟩, ⟨[], Nat.zero_le _, hw.2⟩⟩
    | some p =>
        simp only [hu] at hw
        exact ⟨⟨p.1, hw.1.1, hw.1.2⟩, ⟨p.2, hw.2.1, hw.2.2⟩⟩

/-- `NP` is closed under finite union. -/
theorem inNP_union {L₁ L₂ : Word → Bool} (h₁ : InNP L₁) (h₂ : InNP L₂) :
    InNP (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨V₁, ⟨p₁, _, _, _, hp₁⟩, c₁, k₁, hV₁⟩
  rcases h₂ with ⟨V₂, ⟨p₂, _, _, _, hp₂⟩, c₂, k₂, hV₂⟩
  let xwTail : WordProg := .pair (.prim .fst) (.comp (.prim .snd) (.prim .tailWord))
  let chk1 : WordProg :=
    .comp (.pair (.comp xwTail (.prim (.checkPolyLen c₁ k₁))) (.comp xwTail p₁)) (.prim .andBit)
  let chk2 : WordProg :=
    .comp (.pair (.comp xwTail (.prim (.checkPolyLen c₂ k₂))) (.comp xwTail p₂)) (.prim .andBit)
  let pV : WordProg := .ite (.comp (.prim .snd) (.prim .headBit)) chk2 chk1
  refine ⟨fun xw => (pV.eval xw).headD false, inP_of_wordProg pV (fun _ => rfl),
    c₁ + c₂ + 1, max k₁ k₂, fun x => ?_⟩
  have hp1m := pow_le_pow_of_le (N := x.length + 1) (by omega) (le_max_left k₁ k₂)
  have hp2m := pow_le_pow_of_le (N := x.length + 1) (by omega) (le_max_right k₁ k₂)
  have hp0 : 1 ≤ (x.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ (by omega)
  rw [Bool.or_eq_true, hV₁ x, hV₂ x]
  constructor
  · rintro (⟨w, hw, h1⟩ | ⟨w, hw, h2⟩)
    · refine ⟨false :: w, ?_, ?_⟩
      · have := le_trans hw (Nat.mul_le_mul_left c₁ hp1m); simp only [List.length_cons]; nlinarith
      · simp only [pV, chk1, xwTail, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
          List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, Bool.and_eq_true,
          decide_eq_true_eq, hp₁]
        exact ⟨hw, h1⟩
    · refine ⟨true :: w, ?_, ?_⟩
      · have := le_trans hw (Nat.mul_le_mul_left c₂ hp2m); simp only [List.length_cons]; nlinarith
      · simp only [pV, chk2, xwTail, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
          List.headD_cons, ↓reduceIte, List.tail_cons, Bool.and_eq_true, decide_eq_true_eq, hp₂]
        exact ⟨hw, h2⟩
  · rintro ⟨w, _, hw⟩
    simp only [pV, chk1, chk2, xwTail, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
      List.headD_cons] at hw
    cases hb : w.headD false with
    | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bool.and_eq_true,
          decide_eq_true_eq, hp₁] at hw
        exact Or.inl ⟨w.tail, hw.1, hw.2⟩
    | true =>
        simp only [hb, ↓reduceIte, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq, hp₂] at hw
        exact Or.inr ⟨w.tail, hw.1, hw.2⟩

/-- `co-NP` is closed under finite intersection. -/
theorem inCoNP_inter {L₁ L₂ : Word → Bool} (h₁ : InCoNP L₁) (h₂ : InCoNP L₂) :
    InCoNP (fun x => L₁ x && L₂ x) := by
  unfold InCoNP
  have heq : (fun x => !(L₁ x && L₂ x)) = (fun x => !L₁ x || !L₂ x) := by
    funext x; simp [Bool.not_and]
  rw [heq]; exact inNP_union h₁ h₂

/-- Tagged disjoint union of two `NP` languages lies in `NP`. -/
theorem inNP_taggedUnion {L₁ L₂ : Word → Bool} (h₁ : InNP L₁) (h₂ : InNP L₂) :
    InNP (fun y => match y with | false :: x => L₁ x | true :: x => L₂ x | [] => false) := by
  rcases h₁ with ⟨V₁, ⟨p₁, _, _, _, hp₁⟩, c₁, k₁, hV₁⟩
  rcases h₂ with ⟨V₂, ⟨p₂, _, _, _, hp₂⟩, c₂, k₂, hV₂⟩
  let nonEmpty : WordProg :=
    .comp (.pair (.prim .fst) (.prim (.const []))) (.comp (.prim .eqWord) (.prim .notBit))
  let txw : WordProg := .pair (.comp (.prim .fst) (.prim .tailWord)) (.prim .snd)
  let chk1 : WordProg :=
    .comp (.pair (.comp txw (.prim (.checkPolyLen c₁ k₁))) (.comp txw p₁)) (.prim .andBit)
  let chk2 : WordProg :=
    .comp (.pair (.comp txw (.prim (.checkPolyLen c₂ k₂))) (.comp txw p₂)) (.prim .andBit)
  let pV : WordProg :=
    .ite nonEmpty (.ite (.comp (.prim .fst) (.prim .headBit)) chk2 chk1) (.prim (.const [false]))
  refine ⟨fun xw => (pV.eval xw).headD false, inP_of_wordProg pV (fun _ => rfl),
    c₁ + c₂ + 1, max k₁ k₂, fun y => ?_⟩
  cases y with
  | nil => simp [pV, nonEmpty, WordProg.eval, PrimOp.eval]
  | cons b x =>
      have hp1m : (x.length + 1) ^ k₁ ≤ ((b :: x).length + 1) ^ max k₁ k₂ :=
        le_trans (pow_le_pow_of_le (by omega) (le_max_left _ _)) (Nat.pow_le_pow_left (by simp) _)
      have hp2m : (x.length + 1) ^ k₂ ≤ ((b :: x).length + 1) ^ max k₁ k₂ :=
        le_trans (pow_le_pow_of_le (by omega) (le_max_right _ _)) (Nat.pow_le_pow_left (by simp) _)
      have hne : (b :: x == []) = false := rfl
      cases b with
      | false =>
          rw [hV₁ x]; constructor
          · rintro ⟨w, hw, h1⟩
            refine ⟨w, ?_, ?_⟩
            · have hle1 := le_trans hw (Nat.mul_le_mul_left c₁ hp1m)
              have hle2 : c₁ * ((false :: x).length + 1) ^ max k₁ k₂ ≤
                  (c₁ + c₂ + 1) * ((false :: x).length + 1) ^ max k₁ k₂ :=
                Nat.mul_le_mul_right _ (by omega)
              exact le_trans hle1 hle2
            · simp only [pV, nonEmpty, chk1, txw, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
                List.headD_cons, hne, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
                List.tail_cons, Bool.and_eq_true, decide_eq_true_eq, hp₁]
              exact ⟨hw, h1⟩
          · rintro ⟨w, _, hw⟩
            simp only [pV, nonEmpty, chk1, txw, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
              List.headD_cons, hne, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
              List.tail_cons, Bool.and_eq_true, decide_eq_true_eq, hp₁] at hw
            exact ⟨w, hw.1, hw.2⟩
      | true =>
          rw [hV₂ x]; constructor
          · rintro ⟨w, hw, h2⟩
            refine ⟨w, ?_, ?_⟩
            · have hle1 := le_trans hw (Nat.mul_le_mul_left c₂ hp2m)
              have hle2 : c₂ * ((true :: x).length + 1) ^ max k₁ k₂ ≤
                  (c₁ + c₂ + 1) * ((true :: x).length + 1) ^ max k₁ k₂ :=
                Nat.mul_le_mul_right _ (by omega)
              exact le_trans hle1 hle2
            · simp only [pV, nonEmpty, chk2, txw, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
                List.headD_cons, hne, Bool.not_false, ↓reduceIte, List.tail_cons, Bool.and_eq_true,
                decide_eq_true_eq, hp₂]
              exact ⟨hw, h2⟩
          · rintro ⟨w, _, hw⟩
            simp only [pV, nonEmpty, chk2, txw, WordProg.eval, PrimOp.eval, unpairWord_pairWord,
              List.headD_cons, hne, Bool.not_false, ↓reduceIte, List.tail_cons, Bool.and_eq_true,
              decide_eq_true_eq, hp₂] at hw
            exact ⟨w, hw.1, hw.2⟩

/-- `NP ⊆ D^P`. -/
theorem inNP_subset_inDP {L : Word → Bool} (h : InNP L) : InDP L :=
  ⟨L, fun _ => true, h, inP_subset_inCoNP inP_const_true, fun _ => by simp⟩

/-- `co-NP ⊆ D^P`. -/
theorem inCoNP_subset_inDP {L : Word → Bool} (h : InCoNP L) : InDP L :=
  ⟨fun _ => true, L, inP_subset_inNP inP_const_true, h, fun _ => by simp⟩

/-- `P ⊆ D^P`. -/
theorem inP_subset_inDP {L : Word → Bool} (h : InP L) : InDP L :=
  inNP_subset_inDP (inP_subset_inNP h)

/-- `D^P ⊆ P^{NP[2]}`. -/
theorem inDP_subset_inPNP2 {L : Word → Bool} (h : InDP L) : InPNP2 L := by
  rcases h with ⟨L₁, L₂, h₁, h₂, heq⟩
  let O : Word → Bool := fun y =>
    match y with | false :: x => L₁ x | true :: x => !L₂ x | [] => false
  let q1 : OracleWordProg := .query (.pure (.prim (.consBit false)))
  let q2 : OracleWordProg := .comp (.query (.pure (.prim (.consBit true)))) (.pure (.prim .notBit))
  let prog : OracleWordProg := .comp (.pair q1 q2) (.pure (.prim .andBit))
  refine ⟨O, inNP_taggedUnion h₁ h₂, prog, 400, 3, fun x => ?_,
    fun _ => by simp [prog, q1, q2, OracleWordProg.queryCount], fun x => ?_⟩
  · have hlin : x.length + 1 ≤ (x.length + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have h2 := pow_add_two_le x.length 3
    have h3 : (x.length + 3) ^ 3 ≤ 27 * (x.length + 1) ^ 3 := by
      calc (x.length + 3) ^ 3 ≤ (3 * (x.length + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 27 * (x.length + 1) ^ 3 := by ring
    have h13 : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    simp only [prog, q1, q2, OracleWordProg.steps, OracleWordProg.eval, WordProg.steps,
      WordProg.eval, PrimOp.cost, PrimOp.eval, List.length_cons, List.length_nil,
      pairWord_length, unpairWord_pairWord, List.headD_cons]
    omega
  · simp [prog, q1, q2, O, OracleWordProg.eval, WordProg.eval, PrimOp.eval, heq]

/-- `P^{NP[2]} ⊆ Δ_2^P`. -/
theorem inPNP2_subset_inDelta2P {L : Word → Bool} (h : InPNP2 L) : InDelta2P L := by
  rcases h with ⟨O, hO, p, c, k, hs, _, he⟩; exact ⟨O, hO, p, c, k, hs, he⟩

/-- `D^P ⊆ Δ_2^P`. -/
theorem inDP_subset_inDelta2P {L : Word → Bool} (h : InDP L) : InDelta2P L :=
  inPNP2_subset_inDelta2P (inDP_subset_inPNP2 h)

/-- `D^P` is closed under `≤_m^p` pullbacks. -/
theorem inDP_closed_under_polyManyOneRed {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InDP L₂) : InDP L₁ := by
  rcases hred with ⟨f, hf, hiff⟩
  rcases h₂ with ⟨A, B, hA, hB, hAB⟩
  exact ⟨fun x => A (f x), fun x => B (f x),
    inNP_closed_under_polyManyOneRed ⟨f, hf, fun _ => rfl⟩ hA,
    inCoNP_closed_under_polyManyOneRed ⟨f, hf, fun _ => rfl⟩ hB,
    fun x => by rw [hiff x, hAB (f x)]⟩

/-- `co-D^P` is closed under `≤_m^p` pullbacks. -/
theorem inCoDP_closed_under_polyManyOneRed {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneRed L₁ L₂) (h₂ : InCoDP L₂) : InCoDP L₁ := by
  rcases hred with ⟨f, hf, hiff⟩
  exact inDP_closed_under_polyManyOneRed ⟨f, hf, fun x => by simp [hiff x]⟩ h₂

/-- `D^P` is closed under finite intersections. -/
theorem inDP_closed_under_inter {L₁ L₂ : Word → Bool} (h₁ : InDP L₁) (h₂ : InDP L₂) :
    InDP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨A₁, B₁, hA₁, hB₁, hE₁⟩; rcases h₂ with ⟨A₂, B₂, hA₂, hB₂, hE₂⟩
  refine ⟨fun x => A₁ x && A₂ x, fun x => B₁ x && B₂ x,
    inNP_inter hA₁ hA₂, inCoNP_inter hB₁ hB₂, fun x => ?_⟩
  dsimp only
  rw [hE₁ x, hE₂ x]; cases A₁ x <;> cases A₂ x <;> cases B₁ x <;> cases B₂ x <;> rfl

/-- `co-D^P` is closed under finite unions. -/
theorem inCoDP_closed_under_union {L₁ L₂ : Word → Bool} (h₁ : InCoDP L₁) (h₂ : InCoDP L₂) :
    InCoDP (fun x => L₁ x || L₂ x) := by
  unfold InCoDP
  have heq : (fun x => !(L₁ x || L₂ x)) = (fun x => !L₁ x && !L₂ x) := by
    funext x; simp [Bool.not_or]
  rw [heq]; exact inDP_closed_under_inter h₁ h₂

/-- Exact collapse characterization: `NP = co-NP ↔ D^P = NP`. -/
theorem inNP_eq_inCoNP_iff_inDP_eq_inNP :
    (∀ L : Word → Bool, InNP L ↔ InCoNP L) ↔ (∀ L : Word → Bool, InDP L ↔ InNP L) := by
  constructor
  · intro hEq L; constructor
    · rintro ⟨A, B, hA, hB, hAB⟩
      have hfun : L = fun x => A x && B x := funext hAB
      rw [hfun]; exact inNP_inter hA ((hEq B).mpr hB)
    · exact inNP_subset_inDP
  · intro hDP L; constructor
    · intro hL
      exact (hDP (fun x => !L x)).mp (inCoNP_subset_inDP ((inNP_iff_inCoNP_compl L).mp hL))
    · intro hL; exact (hDP L).mp (inCoNP_subset_inDP hL)

/-- If `NP = co-NP`, then `D^P = NP` and `D^P = co-D^P`. -/
theorem inNP_eq_inCoNP_implies_inDP_eq_inNP_and_inCoDP
    (hEq : ∀ L : Word → Bool, InNP L ↔ InCoNP L) :
    (∀ L : Word → Bool, InDP L ↔ InNP L) ∧ (∀ L : Word → Bool, InDP L ↔ InCoDP L) := by
  have h1 := inNP_eq_inCoNP_iff_inDP_eq_inNP.mp hEq
  refine ⟨h1, fun L => ?_⟩
  rw [h1 L, hEq L]; unfold InCoNP InCoDP; exact (h1 (fun x => !L x)).symm

/-- If `P = NP`, then `D^P = P`. -/
theorem inP_eq_inNP_implies_inDP_eq_inP (hEq : ∀ L : Word → Bool, InP L ↔ InNP L) :
    ∀ L : Word → Bool, InDP L ↔ InP L := by
  intro L; constructor
  · rintro ⟨A, B, hA, hB, hAB⟩
    have hBP : InP B := by
      have hfun : B = fun x => !(!B x) := by funext x; simp
      rw [hfun]; exact inP_compl ((hEq _).mpr hB)
    have hfun : L = fun x => A x && B x := funext hAB
    rw [hfun]; exact inP_inter ((hEq A).mpr hA) hBP
  · exact inP_subset_inDP

/-- `D^P`-hardness propagates forward along `≤_m^p`. -/
theorem isDPHard_of_polyManyOneRed {L₁ L₂ : Word → Bool}
    (h₁ : IsDPHard L₁) (hred : PolyManyOneRed L₁ L₂) : IsDPHard L₂ :=
  fun A hA => polyManyOneRed_trans (h₁ A hA) hred

end PNP.PY84DPClassAndReductionCore
