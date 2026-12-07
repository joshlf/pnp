/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ko–Schöning (1985) Circuit Complexity, Advice, and Low Hierarchy Core

This module builds the concrete computational foundation for Ker-I Ko and Uwe Schöning (1985),
*"On Circuit-Size Complexity and the Low Hierarchy in NP"*, *SIAM Journal on Computing*
**14**(1):41–51 (`doi:10.1137/0214003`).

## Main Components

1. **Words, Self-Delimiting Codecs, Word Enumerators, and Polynomial Bounds (Section 1):**
   Binary words `Word := List Bool`, oracles `Oracle := Word → Bool`, languages `Lang := Word → Bool`,
   2-bit-escaped pairing (`pairWord` / `unpairWord` / `fstWord` / `sndWord`), self-delimiting word
   lists (`packList` / `unpackList`), unary naturals (`unary` / `parseUnary`), complete word
   enumerators (`allWordsOfLen`, `allWordsUpTo`), and monotone `PolyBound`s closed under addition,
   multiplication, and composition.
2. **Concrete Boolean Circuits, Sparsity, Tally Sets, and `CNF-SAT` (Section 2):**
   Acyclic Boolean circuits (`CircuitGate`, `PolyCircuit`, `PolyCircuit.WellFormed`, `evalCircuit`),
   prefix-free binary circuit and circuit-table codecs (`encodeCircuit`, `decodeCircuit`,
   `encodeCircuitTable`, `evalCircuitTableWord`), `InPPoly`, `IsSparse`, `IsTally` (with direct
   proofs `isTally_implies_isSparse` and `isTally_implies_inPPoly`), and concrete downward
   self-reducible `CNF-SAT` (`CnfInst`, `encodeCnf`, `decodeCnf`, `restrictCnf`, `cnfSat`).
3. **Concrete Clocked Oracle Word Programs (`OracleWordProg`, `WordProg`) (Section 3):**
   A finitary syntactic AST of clocked oracle word programs with exact operational step count and
   query-trace semantics (`ProgRes`, `evalProg`). Proves output-length and query-length bounds
   (`evalProg_invariants`, `evalProg_query_length_le_steps`, `evalProg_queries_length_le_steps`),
   oracle-free invariance (`evalProg_oracleFree`), query-trace extensionality
   (`evalProg_oracle_congr`), context closing (`closeCtx`), parameterized oracle inlining
   (`inlineOracleAt`, `evalProg_inlineOracleAt`), and query-coverage verification
   (`checkQueriesProg`, `evalProg_checkQueriesProg`).
4. **Relativized Polynomial Hierarchy, Low/High Hierarchies, Advice, `APT`, and Self-Reducibility
   (Section 4):**
   Clocked oracle classes `InPOracle`, `InP`, `InNP`, `InCoNP`, `ManyOnePolyRed`, `IsNPComplete`,
   `InSigmaP`, `InPiP`, `InPH`, `InLow`, `InHigh`, `InPLog`, `InPLogPrefix`, `IsAPT`, and
   `IsDownwardSelfReducible` (instantiated unconditionally on `cnfSat`).
5. **Foundational Monotonicity and Collapse Infrastructure (Section 5):**
   - `inLow_mono` (`L_k ⊆ L_{k+1}`),
   - `inP_subset_inLow_zero` (`P ⊆ L_0`),
   - `inNP_inter_coNP_subset_inLow_one` (`NP ∩ co-NP ⊆ L_1`),
   - `inHigh_zero_inLow_implies_ph_collapse` and `np_complete_inLow_implies_ph_collapse`
     (`SAT ∈ L_k ⇒ Σ_{k+1}^P = Σ_k^P = Π_k^P = PH`).
-/

set_option autoImplicit false

namespace PNP.KS85

/-! ## Section 1: Words, Languages, Self-Delimiting Codecs, and Polynomial Bounds -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The identically-`false` empty oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Helper: `getD` at an in-bounds index equals `getElem`. -/
theorem list_getD_lt {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Helper: `getD` at an out-of-bounds index equals the default value. -/
theorem list_getD_ge {α : Type} (l : List α) (i : Nat) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Decodes a word as a Boolean by inspecting its leading bit (`false` on `[]`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the bit of any singleton word `[b]`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` evaluates to `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Double complement recovers the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x; simp [compLang]

/-- Self-delimiting unary encoding of `n`: `n` copies of `true` followed by `false`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parses a leading self-delimiting `unary n` prefix, returning `(n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [unary, List.replicate_succ, List.cons_append, parseUnary, Option.map_some] using
      congrArg (Option.map fun p : Nat × Word => (p.1 + 1, p.2)) ih

/-- Soundness of `parseUnary`: returning `some (n, rest)` implies `xs = unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | true =>
      cases hp : parseUnary xs with
      | none => simp [parseUnary, hp] at h
      | some p =>
        simp only [parseUnary, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hp)

/-- 2-bit escaping for self-delimiting pairing: `b ↦ [b, false]`. -/
def escapeWord : Word → Word
  | [] => []
  | b :: bs => b :: false :: escapeWord bs

/-- `escapeWord` doubles bit-length. -/
@[simp] theorem escapeWord_length (x : Word) : (escapeWord x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [escapeWord, ih]; omega

/-- Self-delimiting binary pairing `pairWord x w := escapeWord x ++ [true, true] ++ w`. -/
def pairWord (x w : Word) : Word := escapeWord x ++ [true, true] ++ w

/-- Exact length of `pairWord x w`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 2 := by
  simp [pairWord]; omega

/-- Linear-scan inverse decoder for `pairWord`. -/
def unpairWord : Word → Option (Word × Word)
  | true :: true :: rest => some ([], rest)
  | b :: false :: rest =>
    match unpairWord rest with
    | some (xs, ys) => some (b :: xs, ys)
    | none => none
  | _ => none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) : unpairWord (pairWord x w) = some (x, w) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [pairWord, escapeWord, unpairWord] at ih ⊢ <;> rw [ih]

/-- Soundness of `unpairWord`: any successfully decoded word equals `pairWord x w`. -/
theorem unpairWord_sound : ∀ {zs x w : Word}, unpairWord zs = some (x, w) → zs = pairWord x w
  | [], _, _, h => by simp [unpairWord] at h
  | [_], _, _, h => by simp [unpairWord] at h
  | true :: true :: rest, x, w, h => by
    simp only [unpairWord, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | false :: true :: _, _, _, h => by simp [unpairWord] at h
  | b :: false :: rest, x, w, h => by
    simp only [unpairWord] at h
    cases hu : unpairWord rest with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨xs, ys⟩
      simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [pairWord, escapeWord, unpairWord_sound hu]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have hu := congrArg unpairWord h
  simpa only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] using hu

/-- First projection of `unpairWord`, defaulting to `[]`. -/
def fstWord (w : Word) : Word :=
  match unpairWord w with | some (a, _) => a | none => []

/-- Second projection of `unpairWord`, defaulting to `[]`. -/
def sndWord (w : Word) : Word :=
  match unpairWord w with | some (_, b) => b | none => []

/-- `fstWord (pairWord x w) = x`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by simp [fstWord]

/-- `sndWord (pairWord x w) = w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by simp [sndWord]

/-- Length of `fstWord w` never exceeds `w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hl := congrArg List.length (unpairWord_sound hu)
    simp only [pairWord_length] at hl
    dsimp only; omega

/-- Length of `sndWord w` never exceeds `w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩
    have hl := congrArg List.length (unpairWord_sound hu)
    simp only [pairWord_length] at hl
    dsimp only; omega

/-- Right-nested pairing of three words. -/
def pair3 (a b c : Word) : Word := pairWord a (pairWord b c)

/-- Right-nested pairing of four words. -/
def pair4 (a b c d : Word) : Word := pairWord a (pair3 b c d)

/-- Right-nested self-delimiting encoding of a list of words. -/
def packList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packList ws)

/-- Fuel-bounded decoder inverting `packList`. -/
def unpackListFuel : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, w =>
    match unpairWord w with
    | some (hd, tl) => hd :: unpackListFuel fuel tl
    | none => []

/-- Total decoder for `packList`. -/
def unpackList (w : Word) : List Word := unpackListFuel w.length w

/-- `unpackListFuel` inverts `packList` whenever `fuel ≥ (packList ws).length`. -/
theorem unpackListFuel_packList : ∀ (ws : List Word) (fuel : Nat),
    (packList ws).length ≤ fuel → unpackListFuel fuel (packList ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | w :: ws, fuel, h => by
    cases fuel with
    | zero => simp only [packList, pairWord_length] at h; omega
    | succ fuel' =>
      simp only [packList, unpackListFuel, unpairWord_pairWord]
      have h' : (packList ws).length ≤ fuel' := by
        simp only [packList, pairWord_length] at h; omega
      rw [unpackListFuel_packList ws fuel' h']

/-- `unpackList` is a left inverse to `packList`. -/
@[simp] theorem unpackList_packList (ws : List Word) : unpackList (packList ws) = ws :=
  unpackListFuel_packList ws (packList ws).length (Nat.le_refl _)

/-- Every element extracted by `unpackListFuel` has length at most `w.length`. -/
theorem mem_unpackListFuel_length_le : ∀ (fuel : Nat) (w u : Word),
    u ∈ unpackListFuel fuel w → u.length ≤ w.length
  | 0, _, _, h => by simp [unpackListFuel] at h
  | fuel + 1, w, u, h => by
    unfold unpackListFuel at h
    cases hu : unpairWord w with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨hd, tl⟩
      simp only [hu, List.mem_cons] at h
      have hlen := congrArg List.length (unpairWord_sound hu)
      simp only [pairWord_length] at hlen
      rcases h with rfl | htl
      · omega
      · have hih := mem_unpackListFuel_length_le fuel tl u htl; omega

/-- Every element extracted by `unpackList w` has length at most `w.length`. -/
theorem mem_unpackList_length_le {w u : Word} (h : u ∈ unpackList w) : u.length ≤ w.length :=
  mem_unpackListFuel_length_le w.length w u h

/-- Number of elements extracted by `unpackListFuel` never exceeds `w.length`. -/
theorem unpackListFuel_length_le : ∀ (fuel : Nat) (w : Word),
    (unpackListFuel fuel w).length ≤ w.length
  | 0, _ => Nat.zero_le _
  | fuel + 1, w => by
    unfold unpackListFuel
    cases hu : unpairWord w with
    | none => simp
    | some p =>
      rcases p with ⟨hd, tl⟩
      have hlen := congrArg List.length (unpairWord_sound hu)
      simp only [pairWord_length] at hlen
      have hih := unpackListFuel_length_le fuel tl
      simp only [List.length_cons]; omega

/-- Number of elements extracted by `unpackList w` never exceeds `w.length`. -/
theorem unpackList_length_le (w : Word) : (unpackList w).length ≤ w.length :=
  unpackListFuel_length_le w.length w

/-- Length upper bound for `packList` when each entry has length `≤ B`. -/
theorem packList_length_le (B : Nat) : ∀ (ws : List Word),
    (∀ w ∈ ws, w.length ≤ B) → (packList ws).length ≤ ws.length * (2 * B + 2)
  | [], _ => by simp [packList]
  | w :: ws, h => by
    have hw := h w (List.mem_cons_self ..)
    have hws := packList_length_le B ws (fun u hu => h u (List.mem_cons_of_mem w hu))
    simp only [packList, pairWord_length, List.length_cons]
    have hmul : (ws.length + 1) * (2 * B + 2) = ws.length * (2 * B + 2) + (2 * B + 2) :=
      Nat.succ_mul ws.length (2 * B + 2)
    omega

/-- Complete duplicate-free enumeration of all binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    (allWordsOfLen n).map (fun w => false :: w) ++ (allWordsOfLen n).map (fun w => true :: w)

/-- `allWordsOfLen n` has length `2 ^ n`. -/
@[simp] theorem allWordsOfLen_length (n : Nat) : (allWordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allWordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership in `allWordsOfLen n` is exact: `w ∈ allWordsOfLen n ↔ w.length = n`. -/
theorem mem_allWordsOfLen (n : Nat) (w : Word) : w ∈ allWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
    cases w with
    | nil => simp [allWordsOfLen]
    | cons b bs =>
      cases b <;>
        simp only [allWordsOfLen, List.mem_append, List.mem_map, List.length_cons,
          Nat.add_right_cancel_iff]
      · constructor
        · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
          · injection heq with _ htl; subst htl; exact (ih u).mp hu
          · cases heq
        · intro hlen; exact Or.inl ⟨bs, (ih bs).mpr hlen, rfl⟩
      · constructor
        · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
          · cases heq
          · injection heq with _ htl; subst htl; exact (ih u).mp hu
        · intro hlen; exact Or.inr ⟨bs, (ih bs).mpr hlen, rfl⟩

/-- `allWordsOfLen n` has no duplicate words. -/
theorem nodup_allWordsOfLen (n : Nat) : (allWordsOfLen n).Nodup := by
  induction n with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
    simp only [allWordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => by injection h), ih.map (fun _ _ h => by injection h), ?_⟩
    intro a ha b hb heq
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    cases heq

/-- Complete enumeration of all binary words of length `≤ k`. -/
def allWordsUpTo : Nat → List Word
  | 0 => allWordsOfLen 0
  | k + 1 => allWordsUpTo k ++ allWordsOfLen (k + 1)

/-- Membership in `allWordsUpTo k` is exact: `w ∈ allWordsUpTo k ↔ w.length ≤ k`. -/
theorem mem_allWordsUpTo (k : Nat) (w : Word) : w ∈ allWordsUpTo k ↔ w.length ≤ k := by
  induction k with
  | zero => simp [allWordsUpTo, mem_allWordsOfLen]
  | succ k ih => simp only [allWordsUpTo, List.mem_append, ih, mem_allWordsOfLen]; omega

/-- Length of `allWordsUpTo k` is strictly less than `2 ^ (k + 1)`. -/
theorem allWordsUpTo_length_lt (k : Nat) : (allWordsUpTo k).length < 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [allWordsUpTo, List.length_append, allWordsOfLen_length]
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- Exponential of a logarithmic bound is polynomially bounded:
`2 ^ (c * Nat.log 2 (n + 1) + c + 1) ≤ 2 ^ (c + 1) * (n + 1) ^ c`. -/
theorem two_pow_log_poly_le (c n : Nat) :
    2 ^ (c * Nat.log 2 (n + 1) + c + 1) ≤ 2 ^ (c + 1) * (n + 1) ^ c := by
  have hlog : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ (c * Nat.log 2 (n + 1) + c + 1)
      = 2 ^ (c + 1) * 2 ^ (Nat.log 2 (n + 1) * c) := by rw [← Nat.pow_add]; congr 1; ring
    _ = 2 ^ (c + 1) * (2 ^ Nat.log 2 (n + 1)) ^ c := by rw [Nat.pow_mul]
    _ ≤ 2 ^ (c + 1) * (n + 1) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog c)

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat := p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (by omega) p.deg)

/-- `(PolyBound.const c).eval n = c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- `PolyBound.lin.eval n = n + 1`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.lin]

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)))
    (Nat.mul_le_mul_left q.coeff (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)))

/-- `p.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.left_le_add (p q : PolyBound) (n : Nat) : p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (PolyBound.le_add p q n)

/-- `q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.right_le_add (p q : PolyBound) (n : Nat) : q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (PolyBound.le_add p q n)

/-- `p.eval n * q.eval n = (p.mul q).eval n`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n = (p.mul q).eval n := by
  simp only [PolyBound.eval, PolyBound.mul, Nat.pow_add]; ring

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [PolyBound.eval, PolyBound.comp]
  have h1 : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by rw [Nat.mul_pow]
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by
        rw [← Nat.pow_mul, Nat.mul_comm q.deg p.deg, Nat.mul_assoc]

/-! ## Section 2: Concrete Boolean Circuits, Sparsity, Tally Sets, and `CNF-SAT` -/

/-- A single gate in a topologically ordered Boolean circuit. -/
inductive CircuitGate where
  -- Read input bit at index `i`.
  | input (i : Nat)
  -- Constant Boolean gate.
  | const (b : Bool)
  -- Logical negation of earlier wire `s`.
  | neg (s : Nat)
  -- Logical conjunction of earlier wires `l` and `r`.
  | conj (l r : Nat)
  -- Logical disjunction of earlier wires `l` and `r`.
  | disj (l r : Nat)
  deriving DecidableEq, Repr

/-- Concrete finite Boolean circuit with `varCount` inputs, topological `gates`, and output `out`. -/
structure PolyCircuit where
  -- Expected binary input width.
  varCount : Nat
  -- Topologically ordered gate list.
  gates : List CircuitGate
  -- Output wire index.
  out : Nat
  deriving DecidableEq, Repr

/-- Evaluates a single `CircuitGate` against input `z` and previously computed wire values `vals`. -/
def CircuitGate.eval (z vals : Word) : CircuitGate → Bool
  | .input i => z.getD i false
  | .const b => b
  | .neg s => !(vals.getD s false)
  | .conj l r => vals.getD l false && vals.getD r false
  | .disj l r => vals.getD l false || vals.getD r false

/-- Evaluates a gate list sequentially, appending each gate's Boolean output onto `vals`. -/
def evalCircuitGates (z : Word) : List CircuitGate → Word → Word
  | [], vals => vals
  | g :: gs, vals => evalCircuitGates z gs (vals ++ [g.eval z vals])

/-- Evaluates a `PolyCircuit` on input word `z`. -/
def evalCircuit (C : PolyCircuit) (z : Word) : Bool :=
  (evalCircuitGates z C.gates []).getD C.out false

/-- Validity predicate for a gate at wire position `pos` in a `varCount`-input circuit. -/
def CircuitGate.valid (varCount pos : Nat) : CircuitGate → Bool
  | .input i => decide (i < varCount)
  | .const _ => true
  | .neg s => decide (s < pos)
  | .conj l r => decide (l < pos) && decide (r < pos)
  | .disj l r => decide (l < pos) && decide (r < pos)

/-- Checks topological acyclicity of all gates starting from wire index `pos`. -/
def validCircuitGates (varCount : Nat) : Nat → List CircuitGate → Bool
  | _, [] => true
  | pos, g :: gs => g.valid varCount pos && validCircuitGates varCount (pos + 1) gs

/-- Well-formedness of a `PolyCircuit`: strictly topological gates and in-range output wire. -/
def PolyCircuit.WellFormed (C : PolyCircuit) : Prop :=
  validCircuitGates C.varCount 0 C.gates = true ∧ C.out < C.gates.length

/-- Prefix-free binary encoding of a single `CircuitGate`. -/
def encodeCircuitGate : CircuitGate → Word
  | .input i => [false, false, false] ++ unary i
  | .const false => [false, false, true]
  | .const true => [false, true, false]
  | .neg s => [false, true, true] ++ unary s
  | .conj l r => [true, false, false] ++ unary l ++ unary r
  | .disj l r => [true, false, true] ++ unary l ++ unary r

/-- Prefix-free binary decoder for a single `CircuitGate`. -/
def decodeCircuitGate : Word → Option (CircuitGate × Word)
  | false :: false :: false :: rest => (parseUnary rest).map fun p => (.input p.1, p.2)
  | false :: false :: true :: rest => some (.const false, rest)
  | false :: true :: false :: rest => some (.const true, rest)
  | false :: true :: true :: rest => (parseUnary rest).map fun p => (.neg p.1, p.2)
  | true :: false :: false :: rest => do
    let (l, r1) ← parseUnary rest; let (r, r2) ← parseUnary r1; pure (.conj l r, r2)
  | true :: false :: true :: rest => do
    let (l, r1) ← parseUnary rest; let (r, r2) ← parseUnary r1; pure (.disj l r, r2)
  | _ => none

/-- `decodeCircuitGate` inverts `encodeCircuitGate` on any suffix `rest`. -/
@[simp] theorem decodeCircuitGate_encode (g : CircuitGate) (rest : Word) :
    decodeCircuitGate (encodeCircuitGate g ++ rest) = some (g, rest) := by
  cases g with
  | input i => simp [encodeCircuitGate, decodeCircuitGate]
  | const b => cases b <;> rfl
  | neg s => simp [encodeCircuitGate, decodeCircuitGate]
  | conj l r => simp [encodeCircuitGate, decodeCircuitGate, List.append_assoc]
  | disj l r => simp [encodeCircuitGate, decodeCircuitGate, List.append_assoc]

/-- Prefix-free binary encoding of a list of gates. -/
def encodeCircuitGates (gs : List CircuitGate) : Word :=
  unary gs.length ++ gs.flatMap encodeCircuitGate

/-- Parses exactly `cnt` consecutive encoded gates. -/
def decodeCircuitGatesN : Nat → Word → Option (List CircuitGate × Word)
  | 0, rest => some ([], rest)
  | cnt + 1, rest => do
    let (g, r1) ← decodeCircuitGate rest
    let (gs, r2) ← decodeCircuitGatesN cnt r1
    pure (g :: gs, r2)

/-- `decodeCircuitGatesN` inverts `flatMap encodeCircuitGate`. -/
theorem decodeCircuitGatesN_encode (gs : List CircuitGate) (rest : Word) :
    decodeCircuitGatesN gs.length (gs.flatMap encodeCircuitGate ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeCircuitGatesN,
      decodeCircuitGate_encode, Bind.bind, Option.bind, ih, pure]

/-- Prefix-free binary encoding of a `PolyCircuit`. -/
def encodeCircuit (C : PolyCircuit) : Word :=
  unary C.varCount ++ unary C.out ++ encodeCircuitGates C.gates

/-- Inverse binary decoder for `PolyCircuit`. -/
def decodeCircuit (w : Word) : Option PolyCircuit := do
  let (vc, r1) ← parseUnary w
  let (out, r2) ← parseUnary r1
  let (cnt, r3) ← parseUnary r2
  let (gs, r4) ← decodeCircuitGatesN cnt r3
  if r4.isEmpty then some ⟨vc, gs, out⟩ else none

/-- `decodeCircuit` is a left inverse to `encodeCircuit`. -/
@[simp] theorem decodeCircuit_encodeCircuit (C : PolyCircuit) :
    decodeCircuit (encodeCircuit C) = some C := by
  unfold decodeCircuit encodeCircuit encodeCircuitGates
  simp only [List.append_assoc, parseUnary_append, Bind.bind, Option.bind]
  have h := decodeCircuitGatesN_encode C.gates []
  simp only [List.append_nil] at h; rw [h]; rfl

/-- Encodes a table of circuits `[C_0, ..., C_m]` (indexed by input length) into a single `Word`. -/
def encodeCircuitTable (cs : List PolyCircuit) : Word := packList (cs.map encodeCircuit)

/-- Decodes a circuit-table word into a list of optional `PolyCircuit`s. -/
def decodeCircuitTable (tbl : Word) : List (Option PolyCircuit) := (unpackList tbl).map decodeCircuit

/-- Evaluates a circuit-table word `tbl` on input `z` by selecting the `z.length`-th circuit. -/
def evalCircuitTableWord (tbl z : Word) : Bool :=
  match (decodeCircuitTable tbl).getD z.length none with
  | some C => evalCircuit C z
  | none => false

/-- On an encoded circuit table `encodeCircuitTable cs`, `evalCircuitTableWord` evaluates
`cs[z.length]` whenever `z.length < cs.length`. -/
theorem evalCircuitTableWord_encode (cs : List PolyCircuit) (z : Word)
    (hz : z.length < cs.length) :
    evalCircuitTableWord (encodeCircuitTable cs) z = evalCircuit cs[z.length] z := by
  unfold evalCircuitTableWord decodeCircuitTable encodeCircuitTable
  rw [unpackList_packList, List.map_map]
  have hlen : z.length < (cs.map (decodeCircuit ∘ encodeCircuit)).length := by simp [hz]
  rw [list_getD_lt _ _ _ hlen]
  simp only [List.getElem_map, Function.comp_apply, decodeCircuit_encodeCircuit]

/-- Non-uniform polynomial-size Boolean circuit complexity `P/poly`. -/
def InPPoly (L : Lang) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat, ∃ C : PolyCircuit,
    C.WellFormed ∧ C.varCount = n ∧ (encodeCircuit C).length ≤ p.eval n ∧
    ∀ z : Word, z.length = n → evalCircuit C z = L z

/-- Sparsity: `S` contains at most `p(n)` words of length `n` for some polynomial `p`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat, ((allWordsOfLen n).filter (fun z => S z)).length ≤ p.eval n

/-- Tally language: every accepted word consists solely of `true` bits (`1^*`). -/
def IsTally (T : Lang) : Prop :=
  ∀ z : Word, T z = true → ∀ b ∈ z, b = true

/-- Every all-`true` word of length `n` equals `List.replicate n true`. -/
theorem eq_replicate_true_of_all_true {z : Word} (h : ∀ b ∈ z, b = true) :
    z = List.replicate z.length true := by
  induction z with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = true := h b (List.mem_cons_self ..)
    subst hb
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons true) (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Every tally language is sparse with census at most `1` per input length. -/
theorem isTally_implies_isSparse {T : Lang} (hT : IsTally T) : IsSparse T := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  simp only [PolyBound.eval_const]
  have hsub : ∀ z ∈ (allWordsOfLen n).filter (fun z => T z), z = List.replicate n true := by
    intro z hz
    rcases List.mem_filter.mp hz with ⟨hlen, hTz⟩
    rw [← (mem_allWordsOfLen n z).mp hlen]
    exact eq_replicate_true_of_all_true (hT z hTz)
  have hnd : ((allWordsOfLen n).filter (fun z => T z)).Nodup := (nodup_allWordsOfLen n).filter _
  cases hflt : (allWordsOfLen n).filter (fun z => T z) with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rw [hflt] at hnd hsub
      have hab : a = b := (hsub a (List.mem_cons_self ..)).trans
        (hsub b (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm
      rw [List.nodup_cons] at hnd
      exact False.elim (hnd.1 (hab ▸ List.mem_cons_self ..))

/-- Concrete `n`-input conjunction circuit recognizing `{1^n}` in `2n + 1` gates. -/
def allTrueCircuit (n : Nat) : PolyCircuit :=
  let rec go : Nat → List CircuitGate
    | 0 => [.const true]
    | k + 1 => go k ++ [.input k, .conj (2 * k) (2 * k + 1)]
  ⟨n, go n, 2 * n⟩

/-- Auxiliary gate-count lemma for `allTrueCircuit.go`. -/
theorem allTrueCircuit_go_length (k : Nat) : (allTrueCircuit.go k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allTrueCircuit.go, List.length_append, List.length_cons, List.length_nil, ih]; omega

/-- Exact append law for `evalCircuitGates`. -/
theorem evalCircuitGates_append_eq (z : Word) (gs₁ gs₂ : List CircuitGate) (vals : Word) :
    evalCircuitGates z (gs₁ ++ gs₂) vals =
      evalCircuitGates z gs₂ (evalCircuitGates z gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g tl ih => exact ih (vals ++ [g.eval z vals])

/-- Length of wire-value vector produced by `evalCircuitGates`. -/
theorem evalCircuitGates_length (z : Word) (gs : List CircuitGate) (vals : Word) :
    (evalCircuitGates z gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalCircuitGates]
  | cons g tl ih =>
    simp only [evalCircuitGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

/-- Evaluating `allTrueCircuit.go k` yields wire `2 * k` equal to `∀ i < k, z.getD i false = true`. -/
theorem evalCircuitGates_allTrue_go (z : Word) (k : Nat) :
    (evalCircuitGates z (allTrueCircuit.go k) []).getD (2 * k) false =
      decide (∀ i < k, z.getD i false = true) := by
  induction k with
  | zero => simp [allTrueCircuit.go, evalCircuitGates, CircuitGate.eval]
  | succ k ih =>
    rw [allTrueCircuit.go, evalCircuitGates_append_eq]
    set v := evalCircuitGates z (allTrueCircuit.go k) []
    have hvlen : v.length = 2 * k + 1 := by
      simp [v, evalCircuitGates_length, allTrueCircuit_go_length]
    set v1 := v ++ [z.getD k false]
    have hv1len : v1.length = 2 * k + 2 := by simp [v1, hvlen]
    have hget1 : v1.getD (2 * k) false = v.getD (2 * k) false := by
      rw [list_getD_lt v1 (2 * k) false (by omega),
          list_getD_lt v (2 * k) false (by omega)]
      exact List.getElem_append_left (by omega)
    have hget2 : v1.getD (2 * k + 1) false = z.getD k false := by
      rw [list_getD_lt v1 (2 * k + 1) false (by omega)]
      simp only [v1]
      rw [List.getElem_append_right (by omega)]
      simp [hvlen]
    have hget3 : (v1 ++ [v1.getD (2 * k) false && v1.getD (2 * k + 1) false]).getD (2 * (k + 1)) false =
        (v1.getD (2 * k) false && v1.getD (2 * k + 1) false) := by
      rw [list_getD_lt (v1 ++ [_]) (2 * (k + 1)) false (by simp [hv1len]; omega),
          List.getElem_append_right (by omega)]
      simp [hv1len]
    have hstep : evalCircuitGates z [.input k, .conj (2 * k) (2 * k + 1)] v =
        v1 ++ [v1.getD (2 * k) false && v1.getD (2 * k + 1) false] := rfl
    rw [hstep, hget3, hget1, hget2, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h; exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- Validity helper for `validCircuitGates` over appended lists. -/
theorem validCircuitGates_append (vc pos : Nat) (gs₁ gs₂ : List CircuitGate) :
    validCircuitGates vc pos (gs₁ ++ gs₂) =
      (validCircuitGates vc pos gs₁ && validCircuitGates vc (pos + gs₁.length) gs₂) := by
  induction gs₁ generalizing pos with
  | nil => simp [validCircuitGates]
  | cons g tl ih =>
    simp only [List.cons_append, validCircuitGates, ih, List.length_cons, Bool.and_assoc]
    rw [show pos + 1 + tl.length = pos + (tl.length + 1) by omega]

/-- `allTrueCircuit n` is well-formed. -/
theorem allTrueCircuit_wellFormed (n : Nat) : (allTrueCircuit n).WellFormed := by
  refine ⟨?_, by simp [allTrueCircuit, allTrueCircuit_go_length]⟩
  have hgo : ∀ k ≤ n, validCircuitGates n 0 (allTrueCircuit.go k) = true := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [allTrueCircuit.go, validCircuitGates_append, ih (by omega), allTrueCircuit_go_length]
      simp only [validCircuitGates, CircuitGate.valid, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]; omega
  exact hgo n (Nat.le_refl n)

/-- Encoded bit-length bound for `allTrueCircuit n`. -/
theorem encodeCircuit_allTrueCircuit_le (n : Nat) :
    (encodeCircuit (allTrueCircuit n)).length ≤ 16 * (n + 1) ^ 2 := by
  have hgo : ∀ k : Nat,
      ((allTrueCircuit.go k).flatMap encodeCircuitGate).length ≤ 6 * (k + 1) ^ 2 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [allTrueCircuit.go, List.flatMap_append]
      simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        encodeCircuitGate, unary_length, List.length_cons, List.length_nil]; nlinarith
  have hg := hgo n
  unfold encodeCircuit encodeCircuitGates allTrueCircuit
  simp only [List.length_append, unary_length, allTrueCircuit_go_length]; nlinarith

/-- Constant-`false` `n`-input well-formed circuit. -/
def falseCircuit (n : Nat) : PolyCircuit := ⟨n, [.const false], 0⟩

/-- `falseCircuit n` is well-formed and evaluates to `false`. -/
theorem falseCircuit_spec (n : Nat) :
    (falseCircuit n).WellFormed ∧ (falseCircuit n).varCount = n ∧
    (encodeCircuit (falseCircuit n)).length ≤ n + 8 ∧
    ∀ z : Word, evalCircuit (falseCircuit n) z = false := by
  refine ⟨⟨rfl, Nat.zero_lt_one⟩, rfl, ?_, fun _ => rfl⟩
  unfold encodeCircuit encodeCircuitGates falseCircuit encodeCircuitGate
  simp only [List.length_append, unary_length, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega

/-- Every tally language lies in `P/poly` (`IsTally T → InPPoly T`). -/
theorem isTally_implies_inPPoly {T : Lang} (hT : IsTally T) : InPPoly T := by
  refine ⟨⟨16, 2⟩, fun n => ?_⟩
  by_cases hacc : T (List.replicate n true) = true
  · refine ⟨allTrueCircuit n, allTrueCircuit_wellFormed n, rfl,
      by simpa [PolyBound.eval] using encodeCircuit_allTrueCircuit_le n, fun z hz => ?_⟩
    unfold evalCircuit allTrueCircuit
    rw [evalCircuitGates_allTrue_go]
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
    constructor
    · intro hall
      have hallb : ∀ b ∈ z, b = true := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hget := hall i (hz ▸ hi)
        rwa [list_getD_lt _ _ _ hi] at hget
      rw [eq_replicate_true_of_all_true hallb, hz]; exact hacc
    · intro hTz i hi
      have hi' : i < z.length := hz.symm ▸ hi
      rw [list_getD_lt _ _ _ hi']
      exact hT z hTz _ (List.getElem_mem hi')
  · have hfalse : T (List.replicate n true) = false := by
      cases h : T (List.replicate n true) <;> simp_all
    obtain ⟨hwf, hvc, hlen, hev⟩ := falseCircuit_spec n
    refine ⟨falseCircuit n, hwf, hvc, by simp only [PolyBound.eval]; nlinarith, fun z hz => ?_⟩
    rw [hev z]
    cases hTz : T z with
    | false => rfl
    | true =>
      have hrepl := eq_replicate_true_of_all_true (hT z hTz)
      rw [hrepl, hz, hfalse] at hTz; cases hTz

/-! ### Concrete Downward Self-Reducible `CNF-SAT` -/

/-- A CNF formula instance with explicit variable count `numVars` and clauses of `(varIdx, polarity)`. -/
structure CnfInst where
  -- Number of propositional variables `0 .. numVars - 1`.
  numVars : Nat
  -- Conjunction of clauses; each literal `(v, pol)` asserts `assign[v] = pol`.
  clauses : List (List (Nat × Bool))
  deriving DecidableEq, Repr

/-- Evaluates a single CNF literal against an assignment word. -/
def evalCnfLit (a : Word) (lit : Nat × Bool) : Bool := a.getD lit.1 false == lit.2

/-- Evaluates a single CNF clause (disjunction of literals). -/
def evalCnfClause (a : Word) (cl : List (Nat × Bool)) : Bool := cl.any (evalCnfLit a)

/-- Evaluates a CNF instance under assignment `a`. -/
def evalCnf (φ : CnfInst) (a : Word) : Bool := φ.clauses.all (evalCnfClause a)

/-- Restricts variable `0` of a CNF clause to `b`, decrementing remaining variable indices. -/
def restrictCnfClause (b : Bool) (cl : List (Nat × Bool)) : Option (List (Nat × Bool)) :=
  if cl.any (fun lit => lit.1 == 0 && lit.2 == b) then none
  else some (cl.filterMap fun lit =>
    match lit.1 with | 0 => none | v + 1 => some (v, lit.2))

/-- Single-variable restriction of `CnfInst` on variable `0`. -/
def restrictCnf (φ : CnfInst) (b : Bool) : CnfInst :=
  ⟨φ.numVars - 1, φ.clauses.filterMap (restrictCnfClause b)⟩

/-- Semantic correctness of `restrictCnf`: evaluating `restrictCnf φ b` on `a` equals evaluating `φ`
on `b :: a`. -/
theorem evalCnf_restrict (φ : CnfInst) (b : Bool) (a : Word) :
    evalCnf (restrictCnf φ b) a = evalCnf φ (b :: a) := by
  unfold evalCnf restrictCnf
  induction φ.clauses with
  | nil => rfl
  | cons cl cls ih =>
    simp only [List.filterMap_cons, List.all_cons]
    by_cases hsat : cl.any (fun lit => lit.1 == 0 && lit.2 == b) = true
    · have hcl : evalCnfClause (b :: a) cl = true := by
        unfold evalCnfClause; rw [List.any_eq_true] at hsat ⊢
        obtain ⟨lit, hmem, hlit⟩ := hsat
        simp only [Bool.and_eq_true, beq_iff_eq] at hlit
        exact ⟨lit, hmem, by simp [evalCnfLit, hlit.1, hlit.2]⟩
      simp only [restrictCnfClause, hsat, ↓reduceIte, hcl, Bool.true_and]; exact ih
    · have hsatF : cl.any (fun lit => lit.1 == 0 && lit.2 == b) = false := by
        cases h : cl.any (fun lit => lit.1 == 0 && lit.2 == b) <;> simp_all
      simp only [restrictCnfClause, hsatF, Bool.false_eq_true, ↓reduceIte, List.all_cons]
      rw [ih]; congr 1
      apply Bool.eq_iff_iff.mpr; unfold evalCnfClause
      simp only [List.any_eq_true, List.mem_filterMap]
      constructor
      · rintro ⟨lit', ⟨⟨v, pol⟩, hmem, hmap⟩, hev⟩
        cases v with
        | zero => simp at hmap
        | succ v' =>
          simp only [Option.some.injEq] at hmap; subst hmap
          exact ⟨(v' + 1, pol), hmem, by simpa [evalCnfLit] using hev⟩
      · rintro ⟨⟨v, pol⟩, hmem, hev⟩
        cases v with
        | zero =>
          simp only [evalCnfLit, List.getD_cons_zero, beq_iff_eq] at hev
          have hcontr : cl.any (fun lit => lit.1 == 0 && lit.2 == b) = true :=
            List.any_eq_true.mpr ⟨(0, pol), hmem, by simp [hev]⟩
          rw [hsatF] at hcontr; cases hcontr
        | succ v' =>
          exact ⟨(v', pol), ⟨(v' + 1, pol), hmem, rfl⟩, by simpa [evalCnfLit] using hev⟩

/-- Prefix-free encoding of a single CNF literal `(v, pol)`. -/
def encodeCnfLit (lit : Nat × Bool) : Word := lit.2 :: unary lit.1

/-- Prefix-free encoding of a CNF clause. -/
def encodeCnfClause (cl : List (Nat × Bool)) : Word :=
  unary cl.length ++ cl.flatMap encodeCnfLit

/-- Prefix-free encoding of a `CnfInst`. -/
def encodeCnf (φ : CnfInst) : Word :=
  unary φ.numVars ++ unary φ.clauses.length ++ φ.clauses.flatMap encodeCnfClause

/-- Decodes one CNF literal. -/
def decodeCnfLit : Word → Option ((Nat × Bool) × Word)
  | [] => none
  | pol :: rest => (parseUnary rest).map fun p => ((p.1, pol), p.2)

/-- Decodes `k` consecutive CNF literals. -/
def decodeCnfLits : Nat → Word → Option (List (Nat × Bool) × Word)
  | 0, rest => some ([], rest)
  | k + 1, rest => do
    let (lit, r1) ← decodeCnfLit rest
    let (lits, r2) ← decodeCnfLits k r1
    pure (lit :: lits, r2)

/-- Decodes `k` consecutive CNF clauses. -/
def decodeCnfClauses : Nat → Word → Option (List (List (Nat × Bool)) × Word)
  | 0, rest => some ([], rest)
  | k + 1, rest => do
    let (len, r1) ← parseUnary rest
    let (cl, r2) ← decodeCnfLits len r1
    let (cls, r3) ← decodeCnfClauses k r2
    pure (cl :: cls, r3)

/-- Exact inverse decoder for `encodeCnf`. -/
def decodeCnf (w : Word) : Option CnfInst := do
  let (nv, r1) ← parseUnary w
  let (nc, r2) ← parseUnary r1
  let (cls, r3) ← decodeCnfClauses nc r2
  if r3.isEmpty then some ⟨nv, cls⟩ else none

/-- `decodeCnfLits` inverts `flatMap encodeCnfLit`. -/
theorem decodeCnfLits_encode (cl : List (Nat × Bool)) (rest : Word) :
    decodeCnfLits cl.length (cl.flatMap encodeCnfLit ++ rest) = some (cl, rest) := by
  induction cl with
  | nil => rfl
  | cons lit tl ih =>
    rcases lit with ⟨v, pol⟩
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, encodeCnfLit,
      List.cons_append, decodeCnfLits, decodeCnfLit, parseUnary_append, Option.map_some,
      Bind.bind, Option.bind, ih, pure]

/-- `decodeCnfClauses` inverts `flatMap encodeCnfClause`. -/
theorem decodeCnfClauses_encode (cls : List (List (Nat × Bool))) (rest : Word) :
    decodeCnfClauses cls.length (cls.flatMap encodeCnfClause ++ rest) = some (cls, rest) := by
  induction cls with
  | nil => rfl
  | cons cl tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, encodeCnfClause,
      decodeCnfClauses, parseUnary_append, Bind.bind, Option.bind, decodeCnfLits_encode, ih, pure]

/-- `decodeCnf` is a left inverse to `encodeCnf`. -/
@[simp] theorem decodeCnf_encodeCnf (φ : CnfInst) : decodeCnf (encodeCnf φ) = some φ := by
  unfold decodeCnf encodeCnf
  simp only [List.append_assoc, parseUnary_append, Bind.bind, Option.bind]
  have h := decodeCnfClauses_encode φ.clauses []
  simp only [List.append_nil] at h; rw [h]; rfl

/-- Soundness of `decodeCnfLits`. -/
theorem decodeCnfLits_sound : ∀ {k : Nat} {xs rest : Word} {cl : List (Nat × Bool)},
    decodeCnfLits k xs = some (cl, rest) →
    cl.length = k ∧ xs = cl.flatMap encodeCnfLit ++ rest
  | 0, xs, rest, cl, h => by
    simp only [decodeCnfLits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | k + 1, xs, rest, cl, h => by
    unfold decodeCnfLits at h
    cases hl : decodeCnfLit xs with
    | none => simp [hl] at h
    | some p1 =>
      rcases p1 with ⟨lit, r1⟩
      simp only [hl, Bind.bind, Option.bind] at h
      cases htl : decodeCnfLits k r1 with
      | none => simp [htl] at h
      | some p2 =>
        rcases p2 with ⟨lits, r2⟩
        simp only [htl, pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hlen, hrest⟩ := decodeCnfLits_sound htl
        cases xs with
        | nil => simp [decodeCnfLit] at hl
        | cons pol ys =>
          simp only [decodeCnfLit] at hl
          cases hp : parseUnary ys with
          | none => simp [hp] at hl
          | some p0 =>
            simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
            rcases hl with ⟨rfl, rfl⟩
            exact ⟨by simp [hlen], by simp [encodeCnfLit, parseUnary_sound hp, hrest, List.append_assoc]⟩

/-- Soundness of `decodeCnfClauses`. -/
theorem decodeCnfClauses_sound : ∀ {k : Nat} {xs rest : Word} {cls : List (List (Nat × Bool))},
    decodeCnfClauses k xs = some (cls, rest) →
    cls.length = k ∧ xs = cls.flatMap encodeCnfClause ++ rest
  | 0, xs, rest, cls, h => by
    simp only [decodeCnfClauses, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | k + 1, xs, rest, cls, h => by
    unfold decodeCnfClauses at h
    cases hp : parseUnary xs with
    | none => simp [hp] at h
    | some p1 =>
      rcases p1 with ⟨len, r1⟩; simp only [hp, Bind.bind, Option.bind] at h
      cases hl : decodeCnfLits len r1 with
      | none => simp [hl] at h
      | some p2 =>
        rcases p2 with ⟨cl, r2⟩; simp only [hl] at h
        cases htl : decodeCnfClauses k r2 with
        | none => simp [htl] at h
        | some p3 =>
          rcases p3 with ⟨tl, r3⟩
          simp only [htl, pure, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hllen, hr1⟩ := decodeCnfLits_sound hl
          have ⟨hclen, hr2⟩ := decodeCnfClauses_sound htl
          exact ⟨by simp [hclen],
            by simp [encodeCnfClause, parseUnary_sound hp, hr1, hr2, hllen, List.append_assoc]⟩

/-- Soundness of `decodeCnf`: successful decoding implies `w = encodeCnf φ`. -/
theorem decodeCnf_sound {w : Word} {φ : CnfInst} (h : decodeCnf w = some φ) :
    w = encodeCnf φ := by
  unfold decodeCnf at h
  cases h1 : parseUnary w with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨nv, r1⟩; simp only [h1, Bind.bind, Option.bind] at h
    cases h2 : parseUnary r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨nc, r2⟩; simp only [h2] at h
      cases h3 : decodeCnfClauses nc r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨cls, r3⟩; simp only [h3] at h
        cases r3 with
        | cons _ _ => simp at h
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h; subst h
          have ⟨hclen, hr2⟩ := decodeCnfClauses_sound h3
          simp [encodeCnf, parseUnary_sound h1, parseUnary_sound h2, hr2, hclen, List.append_assoc]

/-- Restricting a clause never increases its encoded bit-length. -/
theorem encodeCnfClause_restrict_le (b : Bool) (cl : List (Nat × Bool)) :
    ∀ cl', restrictCnfClause b cl = some cl' →
      (encodeCnfClause cl').length ≤ (encodeCnfClause cl).length := by
  intro cl' h; unfold restrictCnfClause at h; split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h
    have hfm : ∀ l : List (Nat × Bool),
        (l.filterMap fun lit => match lit.1 with | 0 => none | v + 1 => some (v, lit.2)).length ≤
          l.length ∧
        ((l.filterMap fun lit => match lit.1 with | 0 => none | v + 1 => some (v, lit.2)).flatMap
          encodeCnfLit).length ≤ (l.flatMap encodeCnfLit).length := by
      intro l; induction l with
      | nil => simp
      | cons lit tl ih =>
        rcases lit with ⟨v, pol⟩
        cases v with
        | zero =>
          simp only [List.filterMap_cons, List.length_cons, List.flatMap_cons, List.length_append]
          omega
        | succ v' =>
          simp only [List.filterMap_cons, List.length_cons, List.flatMap_cons, List.length_append,
            encodeCnfLit, unary_length]; omega
    have hpair := hfm cl
    simp only [encodeCnfClause, List.length_append, unary_length]; omega

/-- Strict bit-length shrinkage of `encodeCnf` under `restrictCnf` whenever `φ.numVars > 0`. -/
theorem encodeCnf_restrict_length_lt (φ : CnfInst) (hpos : 0 < φ.numVars) (b : Bool) :
    (encodeCnf (restrictCnf φ b)).length < (encodeCnf φ).length := by
  have hcls : ∀ cls : List (List (Nat × Bool)),
      (cls.filterMap (restrictCnfClause b)).length ≤ cls.length ∧
      ((cls.filterMap (restrictCnfClause b)).flatMap encodeCnfClause).length ≤
        (cls.flatMap encodeCnfClause).length := by
    intro cls; induction cls with
    | nil => simp
    | cons cl tl ih =>
      cases hr : restrictCnfClause b cl with
      | none =>
        simp only [List.filterMap_cons, hr, List.length_cons, List.flatMap_cons, List.length_append]
        omega
      | some cl' =>
        have hle := encodeCnfClause_restrict_le b cl cl' hr
        simp only [List.filterMap_cons, hr, List.length_cons, List.flatMap_cons, List.length_append]
        omega
  have hp := hcls φ.clauses
  simp only [encodeCnf, restrictCnf, List.length_append, unary_length]; omega

/-- Concrete `CNF-SAT` language on binary words. -/
def cnfSat (w : Word) : Bool :=
  match decodeCnf w with
  | none => false
  | some φ => (allWordsOfLen φ.numVars).any (evalCnf φ)

/-- Exact characterization of `cnfSat` via existence of a satisfying assignment. -/
theorem cnfSat_iff (w : Word) :
    cnfSat w = true ↔ ∃ φ : CnfInst, decodeCnf w = some φ ∧
      ∃ a : Word, a.length = φ.numVars ∧ evalCnf φ a = true := by
  unfold cnfSat
  cases hd : decodeCnf w with
  | none => simp
  | some φ =>
    simp only [List.any_eq_true, mem_allWordsOfLen]
    constructor
    · rintro ⟨a, ha, hev⟩; exact ⟨φ, rfl, a, ha, hev⟩
    · rintro ⟨φ', hφ', a, ha, hev⟩; simp only [Option.some.injEq] at hφ'; subst hφ'
      exact ⟨a, ha, hev⟩

/-- Tests whether a word decodes to a 0-variable CNF instance. -/
def cnfIsZeroVarWord (w : Word) : Bool :=
  match decodeCnf w with | some φ => decide (φ.numVars = 0) | none => false

/-- Evaluates a 0-variable CNF word. -/
def cnfEvalZeroWord (w : Word) : Bool :=
  match decodeCnf w with | some φ => if φ.numVars = 0 then evalCnf φ [] else false | none => false

/-- Restricts variable `0` of an encoded CNF word (returning `[]` on invalid/0-var words). -/
def cnfRestrictWord (b : Bool) (w : Word) : Word :=
  match decodeCnf w with
  | some φ => if 0 < φ.numVars then encodeCnf (restrictCnf φ b) else []
  | none => []

/-- Length of `cnfRestrictWord b w` never exceeds `w.length`. -/
theorem cnfRestrictWord_length_le (b : Bool) (w : Word) :
    (cnfRestrictWord b w).length ≤ w.length := by
  unfold cnfRestrictWord
  cases hd : decodeCnf w with
  | none => simp
  | some φ =>
    dsimp only
    split
    · next hpos => rw [decodeCnf_sound hd]; exact Nat.le_of_lt (encodeCnf_restrict_length_lt φ hpos b)
    · simp

/-- Checks whether `a` has length `φ.numVars` and satisfies `φ` (when `decodeCnf w = some φ`). -/
def cnfEvalAssignWord (w a : Word) : Bool :=
  match decodeCnf w with
  | some φ => decide (a.length = φ.numVars) && evalCnf φ a
  | none => false

/-! ## Section 3: Concrete Clocked Oracle Word Programs (`OracleWordProg`, `WordProg`) -/

/-- Executes a finite-state DFA transition table on a binary word. -/
def runDFASteps (stepF stepT : List Nat) : Nat → Word → Nat
  | st, [] => st
  | st, false :: bs => runDFASteps stepF stepT (stepF.getD st st) bs
  | st, true :: bs => runDFASteps stepF stepT (stepT.getD st st) bs

/-- Evaluates a finite-state DFA represented by initial state, accept mask, and transition tables. -/
def evalDFA (start : Nat) (accept : List Bool) (stepF stepT : List Nat) (x : Word) : Bool :=
  accept.getD (runDFASteps stepF stepT start x) false

/-- Finitary syntactic AST of clocked polynomial-time oracle word programs. -/
inductive OracleWordProg where
  -- Constant binary word literal.
  | constWord (w : Word)
  -- Top-level input word `x`.
  | input
  -- Lexical variable `env[idx]`.
  | var (idx : Nat)
  -- Context register `ctxs[idx]` (unaffected by `letIn`).
  | ctxAt (idx : Nat)
  -- Lexical binding `let v = e₁ in e₂`.
  | letIn (e₁ e₂ : OracleWordProg)
  -- Subroutine invocation on a computed input word `arg` with fresh local environment.
  | withInput (arg body : OracleWordProg)
  -- Pushes `cExpr` onto the context stack for `body`.
  | withCtx (cExpr body : OracleWordProg)
  -- Tests whether word is empty.
  | isEmpty (e : OracleWordProg)
  -- Exact word equality test.
  | eqWord (e₁ e₂ : OracleWordProg)
  -- Boolean negation of `wordToBool e`.
  | notBool (e : OracleWordProg)
  -- Boolean conjunction.
  | andBool (e₁ e₂ : OracleWordProg)
  -- Boolean disjunction.
  | orBool (e₁ e₂ : OracleWordProg)
  -- Conditional branch on `wordToBool cond`.
  | ite (cond t f : OracleWordProg)
  -- Self-delimiting pairing `pairWord`.
  | pair (e₁ e₂ : OracleWordProg)
  -- First projection `fstWord`.
  | fst (e : OracleWordProg)
  -- Second projection `sndWord`.
  | snd (e : OracleWordProg)
  -- Polynomial length check `|e₁| ≤ p.eval |e₂|`.
  | lenLePoly (p : PolyBound) (e₁ e₂ : OracleWordProg)
  -- Oracle query `O(e)`.
  | query (e : OracleWordProg)
  -- Concrete Boolean circuit-table evaluation `evalCircuitTableWord tbl z`.
  | evalCircTbl (tblExpr zExpr : OracleWordProg)
  -- Universal bounded iteration over `unpackList listExpr` (element pushed at `var 0`).
  | listAll (listExpr body : OracleWordProg)
  -- Existential bounded iteration over `unpackList listExpr` (element pushed at `var 0`).
  | listAny (listExpr body : OracleWordProg)
  -- Length-indexed list lookup `(unpackList listExpr).getD |idxWord| []`.
  | listGet (listExpr idxWordExpr : OracleWordProg)
  -- Enumerates `packList (allWordsUpTo (c * log₂(|idxWord| + 1) + c))`.
  | wordsUpToLog (c : Nat) (idxWordExpr : OracleWordProg)
  -- Executes a finite-state DFA in linear time with zero oracle queries.
  | runDFA (start : Nat) (accept : List Bool) (stepF stepT : List Nat) (e : OracleWordProg)
  -- Tests whether word decodes to a 0-variable CNF instance.
  | cnfIsZeroVar (e : OracleWordProg)
  -- Evaluates a 0-variable CNF instance.
  | cnfEvalZero (e : OracleWordProg)
  -- Restricts variable `0` of an encoded CNF instance to `b`.
  | cnfRestrict (b : Bool) (e : OracleWordProg)
  -- Checks whether an assignment satisfies an encoded CNF instance.
  | cnfEvalAssign (formExpr assignExpr : OracleWordProg)
  -- Downward self-reduction witness search for CNF using oracle-free `decider` at `var 0`.
  | cnfSearchWitness (decider formExpr : OracleWordProg)
  deriving DecidableEq, Repr

/-- Exact operational execution outcome of an `OracleWordProg`. -/
structure ProgRes where
  -- Output word.
  val : Word
  -- Total clocked step count (`≥ 1`).
  steps : Nat
  -- Ordered trace of all oracle queries issued during execution.
  queries : List Word
  deriving DecidableEq, Repr

/-- Syntactic predicate stating that an `OracleWordProg` contains zero `query` instructions. -/
def OracleWordProg.IsOracleFree : OracleWordProg → Bool
  | .constWord _ | .input | .var _ | .ctxAt _ => true
  | .query _ => false
  | .isEmpty e | .notBool e | .fst e | .snd e | .wordsUpToLog _ e
  | .runDFA _ _ _ _ e | .cnfIsZeroVar e | .cnfEvalZero e | .cnfRestrict _ e
  | .cnfSearchWitness _ e => e.IsOracleFree
  | .letIn e₁ e₂ | .withInput e₁ e₂ | .withCtx e₁ e₂ | .eqWord e₁ e₂
  | .andBool e₁ e₂ | .orBool e₁ e₂ | .pair e₁ e₂ | .lenLePoly _ e₁ e₂
  | .evalCircTbl e₁ e₂ | .listAll e₁ e₂ | .listAny e₁ e₂ | .listGet e₁ e₂
  | .cnfEvalAssign e₁ e₂ => e₁.IsOracleFree && e₂.IsOracleFree
  | .ite c t f => c.IsOracleFree && t.IsOracleFree && f.IsOracleFree

/-- Oracle-free clocked polynomial-time word program. -/
abbrev WordProg := { p : OracleWordProg // p.IsOracleFree = true }

/-- Helper executing `listAll` / `listAny` across a decoded word list without short-circuiting. -/
def evalListFold (isAll : Bool) (stepFn : Word → ProgRes) : List Word → ProgRes
  | [] => ⟨[isAll], 0, []⟩
  | w :: ws =>
    let r₁ := stepFn w
    let r₂ := evalListFold isAll stepFn ws
    let b := if isAll then wordToBool r₁.val && wordToBool r₂.val
             else wordToBool r₁.val || wordToBool r₂.val
    ⟨[b], r₁.steps + r₂.steps, r₁.queries ++ r₂.queries⟩

/-- Helper executing `cnfSearchWitness` for `k` remaining variables. -/
def evalCnfSearchLoop (stepFn : Word → ProgRes) : Nat → CnfInst → ProgRes
  | 0, _ => ⟨[], 0, []⟩
  | k + 1, cur =>
    let subF := encodeCnf (restrictCnf cur false)
    let rDec := stepFn subF
    let bit := !(wordToBool rDec.val)
    let rRest := evalCnfSearchLoop stepFn k (restrictCnf cur bit)
    ⟨bit :: rRest.val, rDec.steps + rRest.steps + 1, rDec.queries ++ rRest.queries⟩

/-- Exact clocked operational semantics of `OracleWordProg`. -/
def evalProg (O : Oracle) (ctxs env : List Word) (x : Word) : OracleWordProg → ProgRes
  | .constWord w => ⟨w, w.length + 1, []⟩
  | .input => ⟨x, x.length + 1, []⟩
  | .var idx => let v := env.getD idx []; ⟨v, v.length + 1, []⟩
  | .ctxAt idx => let v := ctxs.getD idx []; ⟨v, v.length + 1, []⟩
  | .letIn e₁ e₂ =>
    let r₁ := evalProg O ctxs env x e₁
    let r₂ := evalProg O ctxs (r₁.val :: env) x e₂
    ⟨r₂.val, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .withInput arg body =>
    let r₁ := evalProg O ctxs env x arg
    let r₂ := evalProg O ctxs [] r₁.val body
    ⟨r₂.val, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .withCtx cExpr body =>
    let r₁ := evalProg O ctxs env x cExpr
    let r₂ := evalProg O (r₁.val :: ctxs) env x body
    ⟨r₂.val, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .isEmpty e =>
    let r := evalProg O ctxs env x e; ⟨[r.val.isEmpty], r.steps + 1, r.queries⟩
  | .eqWord e₁ e₂ =>
    let r₁ := evalProg O ctxs env x e₁; let r₂ := evalProg O ctxs env x e₂
    ⟨[decide (r₁.val = r₂.val)], r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .notBool e =>
    let r := evalProg O ctxs env x e; ⟨[!wordToBool r.val], r.steps + 1, r.queries⟩
  | .andBool e₁ e₂ =>
    let r₁ := evalProg O ctxs env x e₁; let r₂ := evalProg O ctxs env x e₂
    ⟨[wordToBool r₁.val && wordToBool r₂.val], r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .orBool e₁ e₂ =>
    let r₁ := evalProg O ctxs env x e₁; let r₂ := evalProg O ctxs env x e₂
    ⟨[wordToBool r₁.val || wordToBool r₂.val], r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .ite cond t f =>
    let rc := evalProg O ctxs env x cond
    if wordToBool rc.val then
      let rt := evalProg O ctxs env x t
      ⟨rt.val, rc.steps + rt.steps + 1, rc.queries ++ rt.queries⟩
    else
      let rf := evalProg O ctxs env x f
      ⟨rf.val, rc.steps + rf.steps + 1, rc.queries ++ rf.queries⟩
  | .pair e₁ e₂ =>
    let r₁ := evalProg O ctxs env x e₁; let r₂ := evalProg O ctxs env x e₂
    ⟨pairWord r₁.val r₂.val, 2 * r₁.steps + r₂.steps + 3, r₁.queries ++ r₂.queries⟩
  | .fst e =>
    let r := evalProg O ctxs env x e; ⟨fstWord r.val, r.steps + 1, r.queries⟩
  | .snd e =>
    let r := evalProg O ctxs env x e; ⟨sndWord r.val, r.steps + 1, r.queries⟩
  | .lenLePoly p e₁ e₂ =>
    let r₁ := evalProg O ctxs env x e₁; let r₂ := evalProg O ctxs env x e₂
    ⟨[decide (r₁.val.length ≤ p.eval r₂.val.length)], r₁.steps + r₂.steps + 1,
      r₁.queries ++ r₂.queries⟩
  | .query e =>
    let r := evalProg O ctxs env x e; ⟨[O r.val], r.steps + 1, r.queries ++ [r.val]⟩
  | .evalCircTbl tblE zE =>
    let r₁ := evalProg O ctxs env x tblE; let r₂ := evalProg O ctxs env x zE
    ⟨[evalCircuitTableWord r₁.val r₂.val], r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries⟩
  | .listAll listE body =>
    let rL := evalProg O ctxs env x listE
    let rF := evalListFold true (fun w => evalProg O ctxs (w :: env) x body) (unpackList rL.val)
    ⟨rF.val, rL.steps + rF.steps + 1, rL.queries ++ rF.queries⟩
  | .listAny listE body =>
    let rL := evalProg O ctxs env x listE
    let rF := evalListFold false (fun w => evalProg O ctxs (w :: env) x body) (unpackList rL.val)
    ⟨rF.val, rL.steps + rF.steps + 1, rL.queries ++ rF.queries⟩
  | .listGet listE idxE =>
    let rL := evalProg O ctxs env x listE; let rI := evalProg O ctxs env x idxE
    ⟨(unpackList rL.val).getD rI.val.length [], rL.steps + rI.steps + 1, rL.queries ++ rI.queries⟩
  | .wordsUpToLog c idxE =>
    let rI := evalProg O ctxs env x idxE
    let out := packList (allWordsUpTo (c * Nat.log 2 (rI.val.length + 1) + c))
    ⟨out, rI.steps + out.length + 1, rI.queries⟩
  | .runDFA start acc stepF stepT e =>
    let r := evalProg O ctxs env x e; ⟨[evalDFA start acc stepF stepT r.val], r.steps + 1, r.queries⟩
  | .cnfIsZeroVar e =>
    let r := evalProg O ctxs env x e; ⟨[cnfIsZeroVarWord r.val], r.steps + 1, r.queries⟩
  | .cnfEvalZero e =>
    let r := evalProg O ctxs env x e; ⟨[cnfEvalZeroWord r.val], r.steps + 1, r.queries⟩
  | .cnfRestrict b e =>
    let r := evalProg O ctxs env x e; ⟨cnfRestrictWord b r.val, r.steps + 1, r.queries⟩
  | .cnfEvalAssign fE aE =>
    let rF := evalProg O ctxs env x fE; let rA := evalProg O ctxs env x aE
    ⟨[cnfEvalAssignWord rF.val rA.val], rF.steps + rA.steps + 1, rF.queries ++ rA.queries⟩
  | .cnfSearchWitness decider formE =>
    let rF := evalProg O ctxs env x formE
    match decodeCnf rF.val with
    | none => ⟨[], rF.steps + 1, rF.queries⟩
    | some φ =>
      let rS := evalCnfSearchLoop (fun w => evalProg emptyOracle ctxs (w :: env) x decider) φ.numVars φ
      ⟨rS.val, rF.steps + rS.steps + 1, rF.queries⟩

/-- Semantic characterization of `evalListFold true`. -/
theorem evalListFold_true_iff (stepFn : Word → ProgRes) (ws : List Word) :
    wordToBool (evalListFold true stepFn ws).val = true ↔
      ∀ w ∈ ws, wordToBool (stepFn w).val = true := by
  induction ws with | nil => simp [evalListFold] | cons w tl ih => simp [evalListFold, ih]

/-- Semantic characterization of `evalListFold false`. -/
theorem evalListFold_false_iff (stepFn : Word → ProgRes) (ws : List Word) :
    wordToBool (evalListFold false stepFn ws).val = true ↔
      ∃ w ∈ ws, wordToBool (stepFn w).val = true := by
  induction ws with | nil => simp [evalListFold] | cons w tl ih => simp [evalListFold, ih]

/-- Step upper bound for `evalListFold` when every element takes at most `B` steps. -/
theorem evalListFold_steps_le (isAll : Bool) (stepFn : Word → ProgRes) (B : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, (stepFn w).steps ≤ B) →
      (evalListFold isAll stepFn ws).steps ≤ ws.length * B
  | [], _ => Nat.zero_le _
  | w :: ws, h => by
    have hw := h w (List.mem_cons_self ..)
    have hws := evalListFold_steps_le isAll stepFn B ws (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [evalListFold, List.length_cons, Nat.succ_mul]; omega

/-- Output length of `evalListFold` is always `1`. -/
theorem evalListFold_val_length (isAll : Bool) (stepFn : Word → ProgRes) (ws : List Word) :
    (evalListFold isAll stepFn ws).val.length = 1 := by cases ws <;> rfl

/-- Query-length invariant for `evalListFold`. -/
theorem evalListFold_query_length_le (isAll : Bool) (stepFn : Word → ProgRes) (ws : List Word)
    (h : ∀ w ∈ ws, ∀ q ∈ (stepFn w).queries, q.length ≤ (stepFn w).steps) :
    ∀ q ∈ (evalListFold isAll stepFn ws).queries,
      q.length ≤ (evalListFold isAll stepFn ws).steps := by
  induction ws with
  | nil => intro q hq; simp [evalListFold] at hq
  | cons w tl ih =>
    intro q hq; simp only [evalListFold, List.mem_append] at hq ⊢
    rcases hq with hq₁ | hq₂
    · exact Nat.le_trans (h w (List.mem_cons_self ..) q hq₁) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) q hq₂)
        (Nat.le_add_left _ _)

/-- Output-length invariant for `evalCnfSearchLoop`. -/
theorem evalCnfSearchLoop_val_le_steps (stepFn : Word → ProgRes) :
    ∀ (k : Nat) (cur : CnfInst),
      (evalCnfSearchLoop stepFn k cur).val.length ≤ (evalCnfSearchLoop stepFn k cur).steps
  | 0, _ => Nat.le_refl _
  | k + 1, cur => by
    have ih := evalCnfSearchLoop_val_le_steps stepFn k
      (restrictCnf cur !(wordToBool (stepFn (encodeCnf (restrictCnf cur false))).val))
    simp only [evalCnfSearchLoop, List.length_cons]; omega

/-- Core operational invariants of `evalProg`: `1 ≤ steps`, `|val| ≤ steps`, and every query has
length `≤ steps`. -/
theorem evalProg_invariants (O : Oracle) (ctxs env : List Word) (x : Word) (p : OracleWordProg) :
    1 ≤ (evalProg O ctxs env x p).steps ∧
    (evalProg O ctxs env x p).val.length ≤ (evalProg O ctxs env x p).steps ∧
    ∀ q ∈ (evalProg O ctxs env x p).queries, q.length ≤ (evalProg O ctxs env x p).steps := by
  induction p generalizing ctxs env x with
  | constWord _ | input | var _ | ctxAt _ => simp [evalProg]
  | isEmpty e ih | notBool e ih | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih =>
    have h := ih ctxs env x; simp only [evalProg, List.length_singleton]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h.2.2 q hq) (by omega)⟩
  | fst e ih =>
    have h := ih ctxs env x; have hfl := fstWord_length_le (evalProg O ctxs env x e).val
    simp only [evalProg]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h.2.2 q hq) (by omega)⟩
  | snd e ih =>
    have h := ih ctxs env x; have hsl := sndWord_length_le (evalProg O ctxs env x e).val
    simp only [evalProg]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h.2.2 q hq) (by omega)⟩
  | wordsUpToLog _ e ih =>
    have h := ih ctxs env x; simp only [evalProg]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h.2.2 q hq) (by omega)⟩
  | cnfRestrict b e ih =>
    have h := ih ctxs env x; have hr := cnfRestrictWord_length_le b (evalProg O ctxs env x e).val
    simp only [evalProg]
    exact ⟨by omega, by omega, fun q hq => Nat.le_trans (h.2.2 q hq) (by omega)⟩
  | query e ih =>
    have h := ih ctxs env x
    simp only [evalProg, List.length_singleton, List.mem_append, List.mem_singleton]
    refine ⟨by omega, by omega, fun q hq => ?_⟩
    rcases hq with hq₁ | rfl
    · exact Nat.le_trans (h.2.2 q hq₁) (by omega)
    · omega
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs env x
    simp only [evalProg, List.length_singleton, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (h₁.2.2 q h) (by omega))
      (fun h => Nat.le_trans (h₂.2.2 q h) (by omega))⟩
  | pair e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs env x
    simp only [evalProg, pairWord_length, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (h₁.2.2 q h) (by omega))
      (fun h => Nat.le_trans (h₂.2.2 q h) (by omega))⟩
  | letIn e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs ((evalProg O ctxs env x e₁).val :: env) x
    simp only [evalProg, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (h₁.2.2 q h) (by omega))
      (fun h => Nat.le_trans (h₂.2.2 q h) (by omega))⟩
  | withInput e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs [] (evalProg O ctxs env x e₁).val
    simp only [evalProg, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (h₁.2.2 q h) (by omega))
      (fun h => Nat.le_trans (h₂.2.2 q h) (by omega))⟩
  | withCtx e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ((evalProg O ctxs env x e₁).val :: ctxs) env x
    simp only [evalProg, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (h₁.2.2 q h) (by omega))
      (fun h => Nat.le_trans (h₂.2.2 q h) (by omega))⟩
  | ite c t f ihc iht ihf =>
    have hc := ihc ctxs env x; simp only [evalProg]; split
    · have ht := iht ctxs env x; simp only [List.mem_append]
      exact ⟨by omega, by omega, fun q hq => hq.elim
        (fun h => Nat.le_trans (hc.2.2 q h) (by omega))
        (fun h => Nat.le_trans (ht.2.2 q h) (by omega))⟩
    · have hf := ihf ctxs env x; simp only [List.mem_append]
      exact ⟨by omega, by omega, fun q hq => hq.elim
        (fun h => Nat.le_trans (hc.2.2 q h) (by omega))
        (fun h => Nat.le_trans (hf.2.2 q h) (by omega))⟩
  | listAll lE body ihL ihB =>
    have hL := ihL ctxs env x
    have hF := evalListFold_query_length_le true (fun w => evalProg O ctxs (w :: env) x body)
      (unpackList (evalProg O ctxs env x lE).val) (fun w _ q hq => (ihB ctxs (w :: env) x).2.2 q hq)
    simp only [evalProg, evalListFold_val_length, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (hL.2.2 q h) (by omega))
      (fun h => Nat.le_trans (hF q h) (by omega))⟩
  | listAny lE body ihL ihB =>
    have hL := ihL ctxs env x
    have hF := evalListFold_query_length_le false (fun w => evalProg O ctxs (w :: env) x body)
      (unpackList (evalProg O ctxs env x lE).val) (fun w _ q hq => (ihB ctxs (w :: env) x).2.2 q hq)
    simp only [evalProg, evalListFold_val_length, List.mem_append]
    exact ⟨by omega, by omega, fun q hq => hq.elim
      (fun h => Nat.le_trans (hL.2.2 q h) (by omega))
      (fun h => Nat.le_trans (hF q h) (by omega))⟩
  | listGet lE iE ihL ihI =>
    have hL := ihL ctxs env x; have hI := ihI ctxs env x
    simp only [evalProg, List.mem_append]
    refine ⟨by omega, ?_, fun q hq => hq.elim
      (fun h => Nat.le_trans (hL.2.2 q h) (by omega))
      (fun h => Nat.le_trans (hI.2.2 q h) (by omega))⟩
    set ws := unpackList (evalProg O ctxs env x lE).val
    set idx := (evalProg O ctxs env x iE).val.length
    by_cases hlt : idx < ws.length
    · rw [list_getD_lt _ _ _ hlt]
      have hm := mem_unpackList_length_le (List.getElem_mem hlt); omega
    · rw [list_getD_ge _ _ _ (Nat.le_of_not_lt hlt)]; simp
  | cnfSearchWitness dec fE _ ihF =>
    have hF := ihF ctxs env x; simp only [evalProg]
    cases decodeCnf (evalProg O ctxs env x fE).val with
    | none =>
      dsimp only
      exact ⟨by have := hF.1; omega, by simp, fun q hq => Nat.le_trans (hF.2.2 q hq) (by omega)⟩
    | some φ =>
      dsimp only
      have hS := evalCnfSearchLoop_val_le_steps
        (fun w => evalProg emptyOracle ctxs (w :: env) x dec) φ.numVars φ
      exact ⟨by have := hF.1; omega, by have := hF.1; omega,
        fun q hq => Nat.le_trans (hF.2.2 q hq) (by omega)⟩

/-- Every query issued by `evalProg` has bit-length at most `steps`. -/
theorem evalProg_query_length_le_steps (O : Oracle) (ctxs env : List Word) (x : Word)
    (p : OracleWordProg) {q : Word} (hq : q ∈ (evalProg O ctxs env x p).queries) :
    q.length ≤ (evalProg O ctxs env x p).steps :=
  (evalProg_invariants O ctxs env x p).2.2 q hq

/-- Helper: `evalListFold` query count never exceeds its steps. -/
theorem evalListFold_queries_length_le (isAll : Bool) (stepFn : Word → ProgRes) (ws : List Word)
    (h : ∀ w ∈ ws, (stepFn w).queries.length ≤ (stepFn w).steps) :
    (evalListFold isAll stepFn ws).queries.length ≤ (evalListFold isAll stepFn ws).steps := by
  induction ws with
  | nil => simp [evalListFold]
  | cons w tl ih =>
    have hw := h w (List.mem_cons_self ..)
    have htl := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [evalListFold, List.length_append]; omega

/-- The total number of oracle queries issued by `evalProg` never exceeds `steps`. -/
theorem evalProg_queries_length_le_steps (O : Oracle) (ctxs env : List Word) (x : Word)
    (p : OracleWordProg) :
    (evalProg O ctxs env x p).queries.length ≤ (evalProg O ctxs env x p).steps := by
  induction p generalizing ctxs env x with
  | constWord _ | input | var _ | ctxAt _ => simp [evalProg]
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | wordsUpToLog _ e ih
  | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
    have h := ih ctxs env x; simp only [evalProg]; omega
  | query e ih =>
    have h := ih ctxs env x; simp only [evalProg, List.length_append, List.length_singleton]; omega
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂ | pair e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂
  | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs env x
    simp only [evalProg, List.length_append]; omega
  | letIn e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs ((evalProg O ctxs env x e₁).val :: env) x
    simp only [evalProg, List.length_append]; omega
  | withInput e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ctxs [] (evalProg O ctxs env x e₁).val
    simp only [evalProg, List.length_append]; omega
  | withCtx e₁ e₂ ih₁ ih₂ =>
    have h₁ := ih₁ ctxs env x; have h₂ := ih₂ ((evalProg O ctxs env x e₁).val :: ctxs) env x
    simp only [evalProg, List.length_append]; omega
  | ite c t f ihc iht ihf =>
    have hc := ihc ctxs env x; simp only [evalProg]; split
    · have ht := iht ctxs env x; simp only [List.length_append]; omega
    · have hf := ihf ctxs env x; simp only [List.length_append]; omega
  | listAll lE body ihL ihB =>
    have hL := ihL ctxs env x
    have hF := evalListFold_queries_length_le true (fun w => evalProg O ctxs (w :: env) x body)
      (unpackList (evalProg O ctxs env x lE).val) (fun w _ => ihB ctxs (w :: env) x)
    simp only [evalProg, List.length_append]; omega
  | listAny lE body ihL ihB =>
    have hL := ihL ctxs env x
    have hF := evalListFold_queries_length_le false (fun w => evalProg O ctxs (w :: env) x body)
      (unpackList (evalProg O ctxs env x lE).val) (fun w _ => ihB ctxs (w :: env) x)
    simp only [evalProg, List.length_append]; omega
  | cnfSearchWitness _ fE _ ihF =>
    have hF := ihF ctxs env x; simp only [evalProg]
    cases decodeCnf (evalProg O ctxs env x fE).val <;> (dsimp only; omega)

/-- Congruence of `evalListFold` under pointwise equality of `stepFn`. -/
theorem evalListFold_congr (isAll : Bool) (f₁ f₂ : Word → ProgRes) (ws : List Word)
    (h : ∀ w ∈ ws, f₁ w = f₂ w) :
    evalListFold isAll f₁ ws = evalListFold isAll f₂ ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [evalListFold, h w (List.mem_cons_self ..),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

/-- Congruence of `evalCnfSearchLoop` under pointwise equality of `stepFn`. -/
theorem evalCnfSearchLoop_congr (f₁ f₂ : Word → ProgRes) :
    ∀ (k : Nat) (cur : CnfInst),
      (∀ w, f₁ w = f₂ w) → evalCnfSearchLoop f₁ k cur = evalCnfSearchLoop f₂ k cur
  | 0, _, _ => rfl
  | k + 1, cur, h => by simp only [evalCnfSearchLoop, h, evalCnfSearchLoop_congr f₁ f₂ k _ h]

/-- Oracle-query congruence helper for `evalListFold`. -/
theorem evalListFold_oracle_congr (isAll : Bool) (f₁ f₂ : Word → ProgRes) (ws : List Word)
    (h : ∀ w ∈ ws, (∀ q ∈ (f₁ w).queries, q ∈ (evalListFold isAll f₁ ws).queries) → f₁ w = f₂ w) :
    evalListFold isAll f₁ ws = evalListFold isAll f₂ ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    have hw := h w (List.mem_cons_self ..) (fun q hq => by simp [evalListFold, hq])
    have htl := ih fun u hu hmem => h u (List.mem_cons_of_mem _ hu)
      (fun q hq => by simp only [evalListFold, List.mem_append]; exact Or.inr (hmem q hq))
    simp only [evalListFold, hw, htl]

/-- Query-trace extensionality: agreeing on all queries issued by `evalProg O₁` yields identical
results under `O₁` and `O₂`. -/
theorem evalProg_oracle_congr (O₁ O₂ : Oracle) (ctxs env : List Word) (x : Word)
    (p : OracleWordProg)
    (hag : ∀ q ∈ (evalProg O₁ ctxs env x p).queries, O₁ q = O₂ q) :
    evalProg O₁ ctxs env x p = evalProg O₂ ctxs env x p := by
  induction p generalizing ctxs env x with
  | constWord _ | input | var _ | ctxAt _ => rfl
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | wordsUpToLog _ e ih
  | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
    simp only [evalProg] at hag ⊢; rw [ih ctxs env x hag]
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂ | pair e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂
  | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    simp only [evalProg, List.mem_append] at hag ⊢
    rw [ih₁ ctxs env x (fun q hq => hag q (Or.inl hq)),
        ih₂ ctxs env x (fun q hq => hag q (Or.inr hq))]
  | letIn e₁ e₂ ih₁ ih₂ =>
    simp only [evalProg, List.mem_append] at hag ⊢
    have h₁ := ih₁ ctxs env x (fun q hq => hag q (Or.inl hq))
    have h₂ := ih₂ ctxs ((evalProg O₁ ctxs env x e₁).val :: env) x (fun q hq => hag q (Or.inr hq))
    rw [h₁] at h₂ ⊢; rw [h₂]
  | withInput e₁ e₂ ih₁ ih₂ =>
    simp only [evalProg, List.mem_append] at hag ⊢
    have h₁ := ih₁ ctxs env x (fun q hq => hag q (Or.inl hq))
    have h₂ := ih₂ ctxs [] (evalProg O₁ ctxs env x e₁).val (fun q hq => hag q (Or.inr hq))
    rw [h₁] at h₂ ⊢; rw [h₂]
  | withCtx e₁ e₂ ih₁ ih₂ =>
    simp only [evalProg, List.mem_append] at hag ⊢
    have h₁ := ih₁ ctxs env x (fun q hq => hag q (Or.inl hq))
    have h₂ := ih₂ ((evalProg O₁ ctxs env x e₁).val :: ctxs) env x (fun q hq => hag q (Or.inr hq))
    rw [h₁] at h₂ ⊢; rw [h₂]
  | ite c t f ihc iht ihf =>
    simp only [evalProg] at hag ⊢
    split at hag
    · next hcond =>
      simp only [List.mem_append] at hag
      have hc := ihc ctxs env x (fun q hq => hag q (Or.inl hq))
      have ht := iht ctxs env x (fun q hq => hag q (Or.inr hq))
      rw [← hc]; split
      · simp [hc, ht]
      · contradiction
    · next hcond =>
      simp only [List.mem_append] at hag
      have hc := ihc ctxs env x (fun q hq => hag q (Or.inl hq))
      have hf := ihf ctxs env x (fun q hq => hag q (Or.inr hq))
      rw [← hc]; split
      · contradiction
      · simp [hc, hf]
  | query e ih =>
    simp only [evalProg, List.mem_append, List.mem_singleton] at hag ⊢
    have he := ih ctxs env x (fun q hq => hag q (Or.inl hq))
    have hq := hag (evalProg O₁ ctxs env x e).val (Or.inr rfl)
    rw [he] at hq ⊢; rw [hq]
  | listAll lE body ihL ihB =>
    simp only [evalProg, List.mem_append] at hag ⊢
    have hL := ihL ctxs env x (fun q hq => hag q (Or.inl hq))
    rw [← hL]
    have hF := evalListFold_oracle_congr true
      (fun w => evalProg O₁ ctxs (w :: env) x body) (fun w => evalProg O₂ ctxs (w :: env) x body)
      (unpackList (evalProg O₁ ctxs env x lE).val)
      (fun w _ hmem => ihB ctxs (w :: env) x (fun q hq => hag q (Or.inr (hmem q hq))))
    rw [hF, hL]
  | listAny lE body ihL ihB =>
    simp only [evalProg, List.mem_append] at hag ⊢
    have hL := ihL ctxs env x (fun q hq => hag q (Or.inl hq))
    rw [← hL]
    have hF := evalListFold_oracle_congr false
      (fun w => evalProg O₁ ctxs (w :: env) x body) (fun w => evalProg O₂ ctxs (w :: env) x body)
      (unpackList (evalProg O₁ ctxs env x lE).val)
      (fun w _ hmem => ihB ctxs (w :: env) x (fun q hq => hag q (Or.inr (hmem q hq))))
    rw [hF, hL]
  | cnfSearchWitness _ fE _ ihF =>
    simp only [evalProg] at hag ⊢
    cases hdec : decodeCnf (evalProg O₁ ctxs env x fE).val with
    | none =>
      simp only [hdec] at hag ⊢
      have hF := ihF ctxs env x hag; rw [← hF, hdec]
    | some φ =>
      simp only [hdec] at hag ⊢
      have hF := ihF ctxs env x hag; rw [← hF, hdec]

/-- Length-bounded oracle congruence. -/
theorem evalProg_oracle_congr_len (O₁ O₂ : Oracle) (ctxs env : List Word) (x : Word)
    (p : OracleWordProg)
    (hag : ∀ q : Word, q.length ≤ (evalProg O₁ ctxs env x p).steps → O₁ q = O₂ q) :
    evalProg O₁ ctxs env x p = evalProg O₂ ctxs env x p :=
  evalProg_oracle_congr O₁ O₂ ctxs env x p
    (fun q hq => hag q (evalProg_query_length_le_steps O₁ ctxs env x p hq))

/-- Oracle-free programs emit zero queries and evaluate identically under every oracle. -/
theorem evalProg_oracleFree (O₁ O₂ : Oracle) (ctxs env : List Word) (x : Word)
    (p : OracleWordProg) (hf : p.IsOracleFree = true) :
    (evalProg O₁ ctxs env x p).queries = [] ∧
    evalProg O₁ ctxs env x p = evalProg O₂ ctxs env x p := by
  have hq : ∀ O ctxs env x, (evalProg O ctxs env x p).queries = [] := by
    induction p with
    | constWord _ | input | var _ | ctxAt _ => intro _ _ _ _; rfl
    | query _ => simp [OracleWordProg.IsOracleFree] at hf
    | isEmpty e ih | notBool e ih | fst e ih | snd e ih | wordsUpToLog _ e ih
    | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
      simp only [OracleWordProg.IsOracleFree] at hf
      intro O ctxs env x; simp [evalProg, ih hf]
    | cnfSearchWitness _ e _ ih =>
      simp only [OracleWordProg.IsOracleFree] at hf
      intro O ctxs env x; simp only [evalProg]
      cases decodeCnf (evalProg O ctxs env x e).val <;> simp [ih hf]
    | letIn e₁ e₂ ih₁ ih₂ | withInput e₁ e₂ ih₁ ih₂ | withCtx e₁ e₂ ih₁ ih₂
    | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂
    | pair e₁ e₂ ih₁ ih₂ | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂
    | listGet e₁ e₂ ih₁ ih₂ | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
      simp only [OracleWordProg.IsOracleFree, Bool.and_eq_true] at hf
      intro O ctxs env x; simp [evalProg, ih₁ hf.1, ih₂ hf.2]
    | ite c t f ihc iht ihf =>
      simp only [OracleWordProg.IsOracleFree, Bool.and_eq_true] at hf
      intro O ctxs env x; simp only [evalProg]
      split <;> simp [ihc hf.1.1, iht hf.1.2, ihf hf.2]
    | listAll lE body ihL ihB =>
      simp only [OracleWordProg.IsOracleFree, Bool.and_eq_true] at hf
      intro O ctxs env x
      have hfold : ∀ ws : List Word,
          (evalListFold true (fun w => evalProg O ctxs (w :: env) x body) ws).queries = [] := by
        intro ws; induction ws with | nil => rfl | cons w tl ih => simp [evalListFold, ihB hf.2, ih]
      simp [evalProg, ihL hf.1, hfold]
    | listAny lE body ihL ihB =>
      simp only [OracleWordProg.IsOracleFree, Bool.and_eq_true] at hf
      intro O ctxs env x
      have hfold : ∀ ws : List Word,
          (evalListFold false (fun w => evalProg O ctxs (w :: env) x body) ws).queries = [] := by
        intro ws; induction ws with | nil => rfl | cons w tl ih => simp [evalListFold, ihB hf.2, ih]
      simp [evalProg, ihL hf.1, hfold]
  refine ⟨hq O₁ ctxs env x, evalProg_oracle_congr O₁ O₂ ctxs env x p ?_⟩
  rw [hq O₁ ctxs env x]; intro _ h; cases h

/-! ### Context Closing, Parameterized Oracle Inlining, and Query Coverage -/

/-- Replaces out-of-scope context references `ctxAt i` (`i ≥ d`) by `constWord []`, isolating a
closed program from any ambient context stack. -/
def closeCtx (d : Nat) : OracleWordProg → OracleWordProg
  | .constWord w => .constWord w
  | .input => .input
  | .var i => .var i
  | .ctxAt i => if i < d then .ctxAt i else .constWord []
  | .letIn e₁ e₂ => .letIn (closeCtx d e₁) (closeCtx d e₂)
  | .withInput e₁ e₂ => .withInput (closeCtx d e₁) (closeCtx d e₂)
  | .withCtx e₁ e₂ => .withCtx (closeCtx d e₁) (closeCtx (d + 1) e₂)
  | .isEmpty e => .isEmpty (closeCtx d e)
  | .eqWord e₁ e₂ => .eqWord (closeCtx d e₁) (closeCtx d e₂)
  | .notBool e => .notBool (closeCtx d e)
  | .andBool e₁ e₂ => .andBool (closeCtx d e₁) (closeCtx d e₂)
  | .orBool e₁ e₂ => .orBool (closeCtx d e₁) (closeCtx d e₂)
  | .ite c t f => .ite (closeCtx d c) (closeCtx d t) (closeCtx d f)
  | .pair e₁ e₂ => .pair (closeCtx d e₁) (closeCtx d e₂)
  | .fst e => .fst (closeCtx d e)
  | .snd e => .snd (closeCtx d e)
  | .lenLePoly p e₁ e₂ => .lenLePoly p (closeCtx d e₁) (closeCtx d e₂)
  | .query e => .query (closeCtx d e)
  | .evalCircTbl e₁ e₂ => .evalCircTbl (closeCtx d e₁) (closeCtx d e₂)
  | .listAll e₁ e₂ => .listAll (closeCtx d e₁) (closeCtx d e₂)
  | .listAny e₁ e₂ => .listAny (closeCtx d e₁) (closeCtx d e₂)
  | .listGet e₁ e₂ => .listGet (closeCtx d e₁) (closeCtx d e₂)
  | .wordsUpToLog c e => .wordsUpToLog c (closeCtx d e)
  | .runDFA st acc sF sT e => .runDFA st acc sF sT (closeCtx d e)
  | .cnfIsZeroVar e => .cnfIsZeroVar (closeCtx d e)
  | .cnfEvalZero e => .cnfEvalZero (closeCtx d e)
  | .cnfRestrict b e => .cnfRestrict b (closeCtx d e)
  | .cnfEvalAssign e₁ e₂ => .cnfEvalAssign (closeCtx d e₁) (closeCtx d e₂)
  | .cnfSearchWitness dec f => .cnfSearchWitness (closeCtx d dec) (closeCtx d f)

/-- `closeCtx` preserves `IsOracleFree`. -/
theorem closeCtx_isOracleFree (d : Nat) (p : OracleWordProg) :
    (closeCtx d p).IsOracleFree = p.IsOracleFree := by
  induction p generalizing d with
  | ctxAt i => simp only [closeCtx]; split <;> rfl
  | _ => simp_all [closeCtx, OracleWordProg.IsOracleFree]

/-- Exact context-isolation theorem for `closeCtx`: evaluating `closeCtx pref.length p` under
`pref ++ extra` equals evaluating `p` under `pref` alone. -/
theorem evalProg_closeCtx (O : Oracle) (extra : List Word) (p : OracleWordProg) :
    ∀ (pref env : List Word) (x : Word),
      evalProg O (pref ++ extra) env x (closeCtx pref.length p) =
        evalProg O pref env x p := by
  induction p generalizing O with
  | constWord _ | input | var _ => intro _ _ _; rfl
  | ctxAt i =>
    intro pref env x; simp only [closeCtx]; split
    · next hlt =>
      simp only [evalProg]
      rw [list_getD_lt _ _ _ (by simp; omega), list_getD_lt _ _ _ hlt, List.getElem_append_left hlt]
    · next hge =>
      simp only [evalProg, list_getD_ge _ _ _ (Nat.le_of_not_lt hge)]
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | query e ih | wordsUpToLog _ e ih
  | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
    intro pref env x; simp only [closeCtx, evalProg, ih O pref env x]
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂ | pair e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂
  | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    intro pref env x; simp only [closeCtx, evalProg, ih₁ O pref env x, ih₂ O pref env x]
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro pref env x; simp only [closeCtx, evalProg, ih₁ O pref env x, ih₂ O pref _ x]
  | withInput e₁ e₂ ih₁ ih₂ =>
    intro pref env x; simp only [closeCtx, evalProg, ih₁ O pref env x, ih₂ O pref [] _]
  | withCtx e₁ e₂ ih₁ ih₂ =>
    intro pref env x; simp only [closeCtx, evalProg, ih₁ O pref env x]
    have h₂ := ih₂ O ((evalProg O pref env x e₁).val :: pref) env x
    simp only [List.length_cons, List.cons_append] at h₂; rw [h₂]
  | ite c t f ihc iht ihf =>
    intro pref env x; simp only [closeCtx, evalProg, ihc O pref env x]
    split <;> simp [iht O pref env x, ihf O pref env x]
  | listAll lE body ihL ihB =>
    intro pref env x; simp only [closeCtx, evalProg, ihL O pref env x]
    rw [evalListFold_congr true _ _ _ (fun w _ => ihB O pref (w :: env) x)]
  | listAny lE body ihL ihB =>
    intro pref env x; simp only [closeCtx, evalProg, ihL O pref env x]
    rw [evalListFold_congr false _ _ _ (fun w _ => ihB O pref (w :: env) x)]
  | cnfSearchWitness dec fE ihD ihF =>
    intro pref env x; simp only [closeCtx, evalProg, ihF O pref env x]
    cases decodeCnf (evalProg O pref env x fE).val with
    | none => rfl
    | some φ =>
      dsimp only
      rw [evalCnfSearchLoop_congr _ _ φ.numVars φ (fun w => ihD emptyOracle pref (w :: env) x)]

/-- Lifts context-register indices `≥ cutoff` by `1`. -/
def liftCtx (cutoff : Nat) : OracleWordProg → OracleWordProg
  | .constWord w => .constWord w
  | .input => .input
  | .var i => .var i
  | .ctxAt i => .ctxAt (if i < cutoff then i else i + 1)
  | .letIn e₁ e₂ => .letIn (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .withInput e₁ e₂ => .withInput (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .withCtx e₁ e₂ => .withCtx (liftCtx cutoff e₁) (liftCtx (cutoff + 1) e₂)
  | .isEmpty e => .isEmpty (liftCtx cutoff e)
  | .eqWord e₁ e₂ => .eqWord (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .notBool e => .notBool (liftCtx cutoff e)
  | .andBool e₁ e₂ => .andBool (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .orBool e₁ e₂ => .orBool (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .ite c t f => .ite (liftCtx cutoff c) (liftCtx cutoff t) (liftCtx cutoff f)
  | .pair e₁ e₂ => .pair (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .fst e => .fst (liftCtx cutoff e)
  | .snd e => .snd (liftCtx cutoff e)
  | .lenLePoly p e₁ e₂ => .lenLePoly p (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .query e => .query (liftCtx cutoff e)
  | .evalCircTbl e₁ e₂ => .evalCircTbl (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .listAll e₁ e₂ => .listAll (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .listAny e₁ e₂ => .listAny (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .listGet e₁ e₂ => .listGet (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .wordsUpToLog c e => .wordsUpToLog c (liftCtx cutoff e)
  | .runDFA st acc sF sT e => .runDFA st acc sF sT (liftCtx cutoff e)
  | .cnfIsZeroVar e => .cnfIsZeroVar (liftCtx cutoff e)
  | .cnfEvalZero e => .cnfEvalZero (liftCtx cutoff e)
  | .cnfRestrict b e => .cnfRestrict b (liftCtx cutoff e)
  | .cnfEvalAssign e₁ e₂ => .cnfEvalAssign (liftCtx cutoff e₁) (liftCtx cutoff e₂)
  | .cnfSearchWitness dec f => .cnfSearchWitness (liftCtx cutoff dec) (liftCtx cutoff f)

/-- Helper for inserting an element `tbl` into `ctxs` at position `pref.length`. -/
theorem getD_insert_ctx (pref suf : List Word) (tbl : Word) (i : Nat) :
    (pref ++ tbl :: suf).getD (if i < pref.length then i else i + 1) [] =
      (pref ++ suf).getD i [] := by
  split
  · next hlt =>
    rw [list_getD_lt _ _ _ (by simp; omega), list_getD_lt _ _ _ (by simp; omega),
        List.getElem_append_left hlt, List.getElem_append_left hlt]
  · next hge =>
    have hge' : pref.length ≤ i := Nat.le_of_not_lt hge
    by_cases hlt2 : i < (pref ++ suf).length
    · rw [list_getD_lt _ _ _ (by simp at hlt2 ⊢; omega), list_getD_lt _ _ _ hlt2,
          List.getElem_append_right (by omega), List.getElem_append_right hge']
      have hidx : i + 1 - pref.length = (i - pref.length) + 1 := by omega
      simp [hidx]
    · rw [list_getD_ge _ _ _ (by simp at hlt2 ⊢; omega),
          list_getD_ge _ _ _ (Nat.le_of_not_lt hlt2)]

/-- `liftCtx` preserves exact evaluation when `tbl` is inserted at index `pref.length`. -/
theorem evalProg_liftCtx (O : Oracle) (tbl : Word) (p : OracleWordProg) :
    ∀ (pref suf env : List Word) (x : Word),
      evalProg O (pref ++ tbl :: suf) env x (liftCtx pref.length p) =
        evalProg O (pref ++ suf) env x p := by
  induction p generalizing O with
  | constWord _ | input | var _ => intro _ _ _ _; rfl
  | ctxAt i => intro pref suf env x; simp only [liftCtx, evalProg, getD_insert_ctx]
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | query e ih | wordsUpToLog _ e ih
  | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
    intro pref suf env x; simp only [liftCtx, evalProg, ih O pref suf env x]
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂ | pair e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂
  | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x; simp only [liftCtx, evalProg, ih₁ O pref suf env x, ih₂ O pref suf env x]
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x; simp only [liftCtx, evalProg, ih₁ O pref suf env x, ih₂ O pref suf _ x]
  | withInput e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x; simp only [liftCtx, evalProg, ih₁ O pref suf env x, ih₂ O pref suf [] _]
  | withCtx e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x; simp only [liftCtx, evalProg, ih₁ O pref suf env x]
    have h₂ := ih₂ O ((evalProg O (pref ++ suf) env x e₁).val :: pref) suf env x
    simp only [List.length_cons, List.cons_append] at h₂; rw [h₂]
  | ite c t f ihc iht ihf =>
    intro pref suf env x; simp only [liftCtx, evalProg, ihc O pref suf env x]
    split <;> simp [iht O pref suf env x, ihf O pref suf env x]
  | listAll lE body ihL ihB =>
    intro pref suf env x; simp only [liftCtx, evalProg, ihL O pref suf env x]
    rw [evalListFold_congr true _ _ _ (fun w _ => ihB O pref suf (w :: env) x)]
  | listAny lE body ihL ihB =>
    intro pref suf env x; simp only [liftCtx, evalProg, ihL O pref suf env x]
    rw [evalListFold_congr false _ _ _ (fun w _ => ihB O pref suf (w :: env) x)]
  | cnfSearchWitness dec fE ihD ihF =>
    intro pref suf env x; simp only [liftCtx, evalProg, ihF O pref suf env x]
    cases decodeCnf (evalProg O (pref ++ suf) env x fE).val with
    | none => rfl
    | some φ =>
      dsimp only
      rw [evalCnfSearchLoop_congr _ _ φ.numVars φ (fun w => ihD emptyOracle pref suf (w :: env) x)]

/-- Replaces every `query e` in `p` with `letIn e' (subAt d)`. -/
def inlineOracleAt (subAt : Nat → OracleWordProg) (d : Nat) : OracleWordProg → OracleWordProg
  | .constWord w => .constWord w
  | .input => .input
  | .var i => .var i
  | .ctxAt i => .ctxAt (if i < d then i else i + 1)
  | .letIn e₁ e₂ => .letIn (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .withInput e₁ e₂ => .withInput (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .withCtx e₁ e₂ => .withCtx (inlineOracleAt subAt d e₁) (inlineOracleAt subAt (d + 1) e₂)
  | .isEmpty e => .isEmpty (inlineOracleAt subAt d e)
  | .eqWord e₁ e₂ => .eqWord (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .notBool e => .notBool (inlineOracleAt subAt d e)
  | .andBool e₁ e₂ => .andBool (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .orBool e₁ e₂ => .orBool (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .ite c t f => .ite (inlineOracleAt subAt d c) (inlineOracleAt subAt d t)
      (inlineOracleAt subAt d f)
  | .pair e₁ e₂ => .pair (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .fst e => .fst (inlineOracleAt subAt d e)
  | .snd e => .snd (inlineOracleAt subAt d e)
  | .lenLePoly p e₁ e₂ => .lenLePoly p (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .query e => .letIn (inlineOracleAt subAt d e) (subAt d)
  | .evalCircTbl e₁ e₂ => .evalCircTbl (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .listAll e₁ e₂ => .listAll (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .listAny e₁ e₂ => .listAny (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .listGet e₁ e₂ => .listGet (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .wordsUpToLog c e => .wordsUpToLog c (inlineOracleAt subAt d e)
  | .runDFA st acc sF sT e => .runDFA st acc sF sT (inlineOracleAt subAt d e)
  | .cnfIsZeroVar e => .cnfIsZeroVar (inlineOracleAt subAt d e)
  | .cnfEvalZero e => .cnfEvalZero (inlineOracleAt subAt d e)
  | .cnfRestrict b e => .cnfRestrict b (inlineOracleAt subAt d e)
  | .cnfEvalAssign e₁ e₂ => .cnfEvalAssign (inlineOracleAt subAt d e₁) (inlineOracleAt subAt d e₂)
  | .cnfSearchWitness dec f => .cnfSearchWitness (liftCtx d dec) (inlineOracleAt subAt d f)

/-- `inlineOracleAt` produces an oracle-free program whenever `subAt d` is oracle-free. -/
theorem inlineOracleAt_isOracleFree (subAt : Nat → OracleWordProg)
    (hf : ∀ d, (subAt d).IsOracleFree = true) (d : Nat) (p : OracleWordProg) :
    (inlineOracleAt subAt d p).IsOracleFree = true := by
  induction p generalizing d <;> simp_all [inlineOracleAt, OracleWordProg.IsOracleFree]

/-- Master Oracle-Inlining Theorem: `inlineOracleAt subAt pref.length p` reproduces the exact
output value of `evalProg O' (pref ++ suf) env x p` with step count `≤ orig.steps * (B + 2)`. -/
theorem evalProg_inlineOracleAt (O' : Oracle) (subAt : Nat → OracleWordProg) (tbl : Word)
    (S B : Nat)
    (hsub : ∀ (pref suf env : List Word) (x q : Word), q.length ≤ S →
      (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x (subAt pref.length)).val = [O' q] ∧
      (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x (subAt pref.length)).steps ≤ B)
    (p : OracleWordProg) :
    ∀ (pref suf env : List Word) (x : Word),
      (evalProg O' (pref ++ suf) env x p).steps ≤ S →
      (evalProg emptyOracle (pref ++ tbl :: suf) env x (inlineOracleAt subAt pref.length p)).val =
        (evalProg O' (pref ++ suf) env x p).val ∧
      (evalProg emptyOracle (pref ++ tbl :: suf) env x (inlineOracleAt subAt pref.length p)).steps ≤
        (evalProg O' (pref ++ suf) env x p).steps * (B + 2) := by
  induction p with
  | constWord _ | input | var _ =>
    intro pref suf env x _; simp only [inlineOracleAt, evalProg]
    exact ⟨trivial, Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  | ctxAt i =>
    intro pref suf env x _; simp only [inlineOracleAt, evalProg, getD_insert_ctx]
    exact ⟨trivial, Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | wordsUpToLog _ e ih
  | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hv, hs⟩ := ih pref suf env x (by omega); rw [hv]; exact ⟨rfl, by nlinarith⟩
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂ | pair e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂
  | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hv₁, hs₁⟩ := ih₁ pref suf env x (by omega)
    have ⟨hv₂, hs₂⟩ := ih₂ pref suf env x (by omega)
    rw [hv₁, hv₂]; exact ⟨rfl, by nlinarith⟩
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hv₁, hs₁⟩ := ih₁ pref suf env x (by omega); rw [hv₁]
    have ⟨hv₂, hs₂⟩ := ih₂ pref suf ((evalProg O' (pref ++ suf) env x e₁).val :: env) x (by omega)
    exact ⟨hv₂, by nlinarith⟩
  | withInput e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hv₁, hs₁⟩ := ih₁ pref suf env x (by omega); rw [hv₁]
    have ⟨hv₂, hs₂⟩ := ih₂ pref suf [] (evalProg O' (pref ++ suf) env x e₁).val (by omega)
    exact ⟨hv₂, by nlinarith⟩
  | withCtx e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hv₁, hs₁⟩ := ih₁ pref suf env x (by omega); rw [hv₁]
    set c := (evalProg O' (pref ++ suf) env x e₁).val
    have ⟨hv₂, hs₂⟩ := ih₂ (c :: pref) suf env x (by simpa [List.cons_append] using (by omega : _))
    simp only [List.length_cons, List.cons_append] at hv₂ hs₂
    exact ⟨hv₂, by nlinarith⟩
  | ite c t f ihc iht ihf =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢; split at hS
    · next hcond =>
      dsimp only at hS
      have ⟨hvc, hsc⟩ := ihc pref suf env x (by omega)
      have ⟨hvt, hst⟩ := iht pref suf env x (by omega)
      rw [hvc]; simp only [hcond, ↓reduceIte]; exact ⟨hvt, by nlinarith⟩
    · next hcond =>
      dsimp only at hS
      have ⟨hvc, hsc⟩ := ihc pref suf env x (by omega)
      have ⟨hvf, hsf⟩ := ihf pref suf env x (by omega)
      rw [hvc]; split
      · contradiction
      · exact ⟨hvf, by nlinarith⟩
  | query e ih =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hv, hs⟩ := ih pref suf env x (by omega); rw [hv]
    have hqlen : (evalProg O' (pref ++ suf) env x e).val.length ≤ S :=
      Nat.le_trans (evalProg_invariants O' (pref ++ suf) env x e).2.1 (by omega)
    have ⟨hsubv, hsubs⟩ := hsub pref suf env x (evalProg O' (pref ++ suf) env x e).val hqlen
    exact ⟨hsubv, by nlinarith⟩
  | listAll lE body ihL ihB =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hvL, hsL⟩ := ihL pref suf env x (by omega); rw [hvL]
    have hfold : ∀ ws : List Word,
        (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps ≤ S →
        (evalListFold true (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (inlineOracleAt subAt pref.length body)) ws).val =
          (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).val ∧
        (evalListFold true (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (inlineOracleAt subAt pref.length body)) ws).steps ≤
          (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps *
            (B + 2) := by
      intro ws; induction ws with
      | nil => intro _; exact ⟨rfl, Nat.zero_le _⟩
      | cons w tl ihw =>
        intro hws; simp only [evalListFold] at hws ⊢
        have ⟨hvb, hsb⟩ := ihB pref suf (w :: env) x (by omega)
        have ⟨hvt, hst⟩ := ihw (by omega)
        rw [hvb, hvt]; exact ⟨rfl, by nlinarith⟩
    have ⟨hvF, hsF⟩ := hfold (unpackList (evalProg O' (pref ++ suf) env x lE).val) (by omega)
    exact ⟨hvF, by nlinarith⟩
  | listAny lE body ihL ihB =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    have ⟨hvL, hsL⟩ := ihL pref suf env x (by omega); rw [hvL]
    have hfold : ∀ ws : List Word,
        (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps ≤ S →
        (evalListFold false (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (inlineOracleAt subAt pref.length body)) ws).val =
          (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).val ∧
        (evalListFold false (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (inlineOracleAt subAt pref.length body)) ws).steps ≤
          (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps *
            (B + 2) := by
      intro ws; induction ws with
      | nil => intro _; exact ⟨rfl, Nat.zero_le _⟩
      | cons w tl ihw =>
        intro hws; simp only [evalListFold] at hws ⊢
        have ⟨hvb, hsb⟩ := ihB pref suf (w :: env) x (by omega)
        have ⟨hvt, hst⟩ := ihw (by omega)
        rw [hvb, hvt]; exact ⟨rfl, by nlinarith⟩
    have ⟨hvF, hsF⟩ := hfold (unpackList (evalProg O' (pref ++ suf) env x lE).val) (by omega)
    exact ⟨hvF, by nlinarith⟩
  | cnfSearchWitness dec fE _ ihF =>
    intro pref suf env x hS; simp only [inlineOracleAt, evalProg] at hS ⊢
    cases hdec : decodeCnf (evalProg O' (pref ++ suf) env x fE).val with
    | none =>
      simp only [hdec] at hS
      have ⟨hvF, hsF⟩ := ihF pref suf env x (by omega)
      rw [hvF, hdec]; exact ⟨rfl, by nlinarith⟩
    | some φ =>
      simp only [hdec] at hS
      have ⟨hvF, hsF⟩ := ihF pref suf env x (by omega)
      rw [hvF, hdec]; dsimp only
      rw [evalCnfSearchLoop_congr _ _ φ.numVars φ
        (fun w => evalProg_liftCtx emptyOracle tbl dec pref suf (w :: env) x)]
      exact ⟨rfl, by nlinarith⟩

/-- AST size metric for bounding the constant-factor overhead of `checkQueriesProg`. -/
def OracleWordProg.astSize : OracleWordProg → Nat
  | .constWord _ | .input | .var _ | .ctxAt _ => 1
  | .isEmpty e | .notBool e | .fst e | .snd e | .query e | .wordsUpToLog _ e
  | .runDFA _ _ _ _ e | .cnfIsZeroVar e | .cnfEvalZero e | .cnfRestrict _ e => e.astSize + 1
  | .letIn e₁ e₂ | .withInput e₁ e₂ | .withCtx e₁ e₂ | .eqWord e₁ e₂ | .andBool e₁ e₂
  | .orBool e₁ e₂ | .pair e₁ e₂ | .lenLePoly _ e₁ e₂ | .evalCircTbl e₁ e₂ | .listAll e₁ e₂
  | .listAny e₁ e₂ | .listGet e₁ e₂ | .cnfEvalAssign e₁ e₂ | .cnfSearchWitness e₁ e₂ =>
      e₁.astSize + e₂.astSize + 1
  | .ite c t f => c.astSize + t.astSize + f.astSize + 1

/-- Oracle-free program checking that every query issued by `p` under `subAt` satisfies `checkAt`. -/
def checkQueriesProg (subAt checkAt : Nat → OracleWordProg) (d : Nat) :
    OracleWordProg → OracleWordProg
  | .constWord _ | .input | .var _ | .ctxAt _ => .constWord [true]
  | .letIn e₁ e₂ =>
    .andBool (checkQueriesProg subAt checkAt d e₁)
      (.letIn (inlineOracleAt subAt d e₁) (checkQueriesProg subAt checkAt d e₂))
  | .withInput e₁ e₂ =>
    .andBool (checkQueriesProg subAt checkAt d e₁)
      (.withInput (inlineOracleAt subAt d e₁) (checkQueriesProg subAt checkAt d e₂))
  | .withCtx e₁ e₂ =>
    .andBool (checkQueriesProg subAt checkAt d e₁)
      (.withCtx (inlineOracleAt subAt d e₁) (checkQueriesProg subAt checkAt (d + 1) e₂))
  | .isEmpty e | .notBool e | .fst e | .snd e | .wordsUpToLog _ e | .runDFA _ _ _ _ e
  | .cnfIsZeroVar e | .cnfEvalZero e | .cnfRestrict _ e | .cnfSearchWitness _ e =>
      checkQueriesProg subAt checkAt d e
  | .eqWord e₁ e₂ | .andBool e₁ e₂ | .orBool e₁ e₂ | .pair e₁ e₂ | .lenLePoly _ e₁ e₂
  | .evalCircTbl e₁ e₂ | .listGet e₁ e₂ | .cnfEvalAssign e₁ e₂ =>
    .andBool (checkQueriesProg subAt checkAt d e₁) (checkQueriesProg subAt checkAt d e₂)
  | .ite c t f =>
    .andBool (checkQueriesProg subAt checkAt d c)
      (.ite (inlineOracleAt subAt d c)
        (checkQueriesProg subAt checkAt d t) (checkQueriesProg subAt checkAt d f))
  | .query e =>
    .andBool (checkQueriesProg subAt checkAt d e) (.letIn (inlineOracleAt subAt d e) (checkAt d))
  | .listAll lE body | .listAny lE body =>
    .andBool (checkQueriesProg subAt checkAt d lE)
      (.listAll (inlineOracleAt subAt d lE) (checkQueriesProg subAt checkAt d body))

/-- `checkQueriesProg` is oracle-free whenever `subAt` and `checkAt` are oracle-free. -/
theorem checkQueriesProg_isOracleFree (subAt checkAt : Nat → OracleWordProg)
    (hs : ∀ d, (subAt d).IsOracleFree = true) (hc : ∀ d, (checkAt d).IsOracleFree = true)
    (d : Nat) (p : OracleWordProg) :
    (checkQueriesProg subAt checkAt d p).IsOracleFree = true := by
  induction p generalizing d <;>
    simp_all [checkQueriesProg, OracleWordProg.IsOracleFree, inlineOracleAt_isOracleFree]

/-- Arithmetic helper for unary `checkQueriesProg` step monotonicity. -/
private theorem check_steps_mono (a₁ a₂ s₁ s₂ K : Nat) (ha : a₁ ≤ a₂) (hs : s₁ ≤ s₂) :
    3 * a₁ * s₁ * K ≤ 3 * a₂ * s₂ * K :=
  Nat.mul_le_mul_right K (Nat.mul_le_mul (Nat.mul_le_mul_left 3 ha) hs)

/-- Arithmetic helper for binary / sequencing `checkQueriesProg` step bounds. -/
private theorem check_steps_bin (a₁ a₂ a s₁ s₂ K : Nat)
    (h1 : a₁ + 1 ≤ a) (h2 : a₂ + 1 ≤ a) (hK : 2 ≤ K) :
    3 * a₁ * s₁ * K + s₁ * K + 3 * a₂ * s₂ * K + 2 ≤ 3 * a * (s₁ + s₂ + 1) * K := by
  have ht1 : 3 * a₁ * s₁ * K + s₁ * K ≤ 3 * a * s₁ * K := by
    have : (3 * a₁ + 1) * (s₁ * K) ≤ (3 * a) * (s₁ * K) :=
      Nat.mul_le_mul_right (s₁ * K) (by omega)
    linarith
  have ht2 : 3 * a₂ * s₂ * K ≤ 3 * a * s₂ * K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_right s₂ (by omega))
  have ht3 : 2 ≤ 3 * a * 1 * K := by nlinarith
  linarith

/-- Exact specification and step bound of `checkQueriesProg`. -/
theorem evalProg_checkQueriesProg (O' : Oracle) (P : Word → Bool)
    (subAt checkAt : Nat → OracleWordProg) (tbl : Word) (S B : Nat)
    (hsub : ∀ (pref suf env : List Word) (x q : Word), q.length ≤ S →
      (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x (subAt pref.length)).val = [O' q] ∧
      (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x (subAt pref.length)).steps ≤ B)
    (hchk : ∀ (pref suf env : List Word) (x q : Word), q.length ≤ S →
      wordToBool (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x
        (checkAt pref.length)).val = P q ∧
      (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x (checkAt pref.length)).steps ≤ B)
    (p : OracleWordProg) :
    ∀ (pref suf env : List Word) (x : Word),
      (evalProg O' (pref ++ suf) env x p).steps ≤ S →
      (wordToBool (evalProg emptyOracle (pref ++ tbl :: suf) env x
          (checkQueriesProg subAt checkAt pref.length p)).val = true ↔
        ∀ q ∈ (evalProg O' (pref ++ suf) env x p).queries, P q = true) ∧
      (evalProg emptyOracle (pref ++ tbl :: suf) env x
          (checkQueriesProg subAt checkAt pref.length p)).steps ≤
        3 * (p.astSize + 1) * (evalProg O' (pref ++ suf) env x p).steps * (B + 2) := by
  induction p with
  | constWord _ | input | var _ | ctxAt _ =>
    intro pref suf env x _
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      List.not_mem_nil, false_implies, implies_true, List.length_singleton]
    refine ⟨trivial, ?_⟩
    exact Nat.le_trans (by omega : 2 ≤ 3 * (1 + 1) * 1 * (B + 2))
      (Nat.mul_le_mul_right (B + 2) (Nat.mul_le_mul_left _ (Nat.succ_pos _)))
  | isEmpty e ih | notBool e ih | fst e ih | snd e ih | wordsUpToLog _ e ih
  | runDFA _ _ _ _ e ih | cnfIsZeroVar e ih | cnfEvalZero e ih | cnfRestrict _ e ih =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize] at hS ⊢
    have ⟨hiff, hst⟩ := ih pref suf env x (by omega)
    exact ⟨hiff, Nat.le_trans hst (check_steps_mono _ _ _ _ _ (by omega) (by omega))⟩
  | cnfSearchWitness _ fE _ ihF =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize] at hS ⊢
    cases hdec : decodeCnf (evalProg O' (pref ++ suf) env x fE).val <;> simp only [hdec] at hS ⊢
    · have ⟨hiff, hst⟩ := ihF pref suf env x (by omega)
      exact ⟨hiff, Nat.le_trans hst (check_steps_mono _ _ _ _ _ (by omega) (by omega))⟩
    · have ⟨hiff, hst⟩ := ihF pref suf env x (by omega)
      exact ⟨hiff, Nat.le_trans hst (check_steps_mono _ _ _ _ _ (by omega) (by omega))⟩
  | eqWord e₁ e₂ ih₁ ih₂ | andBool e₁ e₂ ih₁ ih₂ | orBool e₁ e₂ ih₁ ih₂
  | lenLePoly _ e₁ e₂ ih₁ ih₂ | evalCircTbl e₁ e₂ ih₁ ih₂ | listGet e₁ e₂ ih₁ ih₂
  | cnfEvalAssign e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiff₁, hst₁⟩ := ih₁ pref suf env x (by omega)
    have ⟨hiff₂, hst₂⟩ := ih₂ pref suf env x (by omega)
    have hbd := check_steps_bin (e₁.astSize + 1) (e₂.astSize + 1) (e₁.astSize + e₂.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x e₁).steps (evalProg O' (pref ++ suf) env x e₂).steps
      (B + 2) (by omega) (by omega) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiff₁.mp h1 q) (hiff₂.mp h2 q),
      fun h => ⟨hiff₁.mpr (fun q hq => h q (Or.inl hq)),
                hiff₂.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | pair e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiff₁, hst₁⟩ := ih₁ pref suf env x (by omega)
    have ⟨hiff₂, hst₂⟩ := ih₂ pref suf env x (by omega)
    have hbd := check_steps_bin (e₁.astSize + 1) (e₂.astSize + 1) (e₁.astSize + e₂.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x e₁).steps (evalProg O' (pref ++ suf) env x e₂).steps
      (B + 2) (by omega) (by omega) (by omega)
    have hmono := check_steps_mono (e₁.astSize + e₂.astSize + 1 + 1) (e₁.astSize + e₂.astSize + 1 + 1)
      ((evalProg O' (pref ++ suf) env x e₁).steps + (evalProg O' (pref ++ suf) env x e₂).steps + 1)
      (2 * (evalProg O' (pref ++ suf) env x e₁).steps + (evalProg O' (pref ++ suf) env x e₂).steps + 3)
      (B + 2) (Nat.le_refl _) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiff₁.mp h1 q) (hiff₂.mp h2 q),
      fun h => ⟨hiff₁.mpr (fun q hq => h q (Or.inl hq)),
                hiff₂.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiff₁, hst₁⟩ := ih₁ pref suf env x (by omega)
    have ⟨hv₁, hs₁⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub e₁ pref suf env x (by omega)
    rw [hv₁]
    have ⟨hiff₂, hst₂⟩ := ih₂ pref suf ((evalProg O' (pref ++ suf) env x e₁).val :: env) x (by omega)
    have hbd := check_steps_bin (e₁.astSize + 1) (e₂.astSize + 1) (e₁.astSize + e₂.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x e₁).steps
      (evalProg O' (pref ++ suf) ((evalProg O' (pref ++ suf) env x e₁).val :: env) x e₂).steps
      (B + 2) (by omega) (by omega) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiff₁.mp h1 q) (hiff₂.mp h2 q),
      fun h => ⟨hiff₁.mpr (fun q hq => h q (Or.inl hq)),
                hiff₂.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | withInput e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiff₁, hst₁⟩ := ih₁ pref suf env x (by omega)
    have ⟨hv₁, hs₁⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub e₁ pref suf env x (by omega)
    rw [hv₁]
    have ⟨hiff₂, hst₂⟩ := ih₂ pref suf [] (evalProg O' (pref ++ suf) env x e₁).val (by omega)
    have hbd := check_steps_bin (e₁.astSize + 1) (e₂.astSize + 1) (e₁.astSize + e₂.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x e₁).steps
      (evalProg O' (pref ++ suf) [] (evalProg O' (pref ++ suf) env x e₁).val e₂).steps
      (B + 2) (by omega) (by omega) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiff₁.mp h1 q) (hiff₂.mp h2 q),
      fun h => ⟨hiff₁.mpr (fun q hq => h q (Or.inl hq)),
                hiff₂.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | withCtx e₁ e₂ ih₁ ih₂ =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiff₁, hst₁⟩ := ih₁ pref suf env x (by omega)
    have ⟨hv₁, hs₁⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub e₁ pref suf env x (by omega)
    rw [hv₁]
    set c := (evalProg O' (pref ++ suf) env x e₁).val
    have ⟨hiff₂, hst₂⟩ := ih₂ (c :: pref) suf env x (by simpa [List.cons_append] using (by omega : _))
    simp only [List.length_cons, List.cons_append] at hiff₂ hst₂
    have hbd := check_steps_bin (e₁.astSize + 1) (e₂.astSize + 1) (e₁.astSize + e₂.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x e₁).steps
      (evalProg O' (c :: (pref ++ suf)) env x e₂).steps
      (B + 2) (by omega) (by omega) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiff₁.mp h1 q) (hiff₂.mp h2 q),
      fun h => ⟨hiff₁.mpr (fun q hq => h q (Or.inl hq)),
                hiff₂.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | ite c t f ihc iht ihf =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true] at hS ⊢
    split at hS
    · next hcond =>
      dsimp only at hS
      have ⟨hiffc, hstc⟩ := ihc pref suf env x (by omega)
      have ⟨hvc, hsc⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub c pref suf env x (by omega)
      have ⟨hifft, hstt⟩ := iht pref suf env x (by omega)
      rw [hvc]; simp only [hcond, ↓reduceIte, List.mem_append]
      have hbd := check_steps_bin (c.astSize + 1) (t.astSize + 1)
        (c.astSize + t.astSize + f.astSize + 1 + 1)
        (evalProg O' (pref ++ suf) env x c).steps (evalProg O' (pref ++ suf) env x t).steps
        (B + 2) (by omega) (by omega) (by omega)
      exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiffc.mp h1 q) (hifft.mp h2 q),
        fun h => ⟨hiffc.mpr (fun q hq => h q (Or.inl hq)),
                  hifft.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
    · next hcond =>
      dsimp only at hS
      have ⟨hiffc, hstc⟩ := ihc pref suf env x (by omega)
      have ⟨hvc, hsc⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub c pref suf env x (by omega)
      have ⟨hifff, hstf⟩ := ihf pref suf env x (by omega)
      rw [hvc]; split
      · contradiction
      · simp only [List.mem_append]
        have hbd := check_steps_bin (c.astSize + 1) (f.astSize + 1)
          (c.astSize + t.astSize + f.astSize + 1 + 1)
          (evalProg O' (pref ++ suf) env x c).steps (evalProg O' (pref ++ suf) env x f).steps
          (B + 2) (by omega) (by omega) (by omega)
        exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiffc.mp h1 q) (hifff.mp h2 q),
          fun h => ⟨hiffc.mpr (fun q hq => h q (Or.inl hq)),
                    hifff.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | query e ih =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append, List.mem_singleton] at hS ⊢
    have ⟨hiffe, hste⟩ := ih pref suf env x (by omega)
    have ⟨hve, hse⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub e pref suf env x (by omega)
    rw [hve]
    have hqlen : (evalProg O' (pref ++ suf) env x e).val.length ≤ S :=
      Nat.le_trans (evalProg_invariants O' (pref ++ suf) env x e).2.1 (by omega)
    have ⟨hcv, hcs⟩ := hchk pref suf env x (evalProg O' (pref ++ suf) env x e).val hqlen
    rw [hcv]
    have hbd := check_steps_bin (e.astSize + 1) 1 (e.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x e).steps 0 (B + 2) (by omega) (by omega) (by omega)
    have hmono : 3 * (e.astSize + 1 + 1) * ((evalProg O' (pref ++ suf) env x e).steps + 0 + 1) * (B + 2) ≤
        3 * (e.astSize + 1 + 1) * ((evalProg O' (pref ++ suf) env x e).steps + 1) * (B + 2) := by
      simp
    have hstepQ : hcs.trans (Nat.le_refl B) = hcs := rfl
    have hleB : B + 2 ≤ 3 * (e.astSize + 1 + 1) * 1 * (B + 2) := by
      have : 1 ≤ 3 * (e.astSize + 1 + 1) * 1 := by omega
      exact Nat.le_mul_of_pos_left (B + 2) (by omega)
    have hpart1 : 3 * (e.astSize + 1) * (evalProg O' (pref ++ suf) env x e).steps * (B + 2) +
        (evalProg O' (pref ++ suf) env x e).steps * (B + 2) ≤
        3 * (e.astSize + 1 + 1) * (evalProg O' (pref ++ suf) env x e).steps * (B + 2) := by
      have : (3 * (e.astSize + 1) + 1) * ((evalProg O' (pref ++ suf) env x e).steps * (B + 2)) ≤
          (3 * (e.astSize + 1 + 1)) * ((evalProg O' (pref ++ suf) env x e).steps * (B + 2)) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    have hpart2 : B + 2 ≤ 3 * (e.astSize + 1 + 1) * 1 * (B + 2) := hleB
    have hsum : 3 * (e.astSize + 1 + 1) * (evalProg O' (pref ++ suf) env x e).steps * (B + 2) +
        3 * (e.astSize + 1 + 1) * 1 * (B + 2) =
        3 * (e.astSize + 1 + 1) * ((evalProg O' (pref ++ suf) env x e).steps + 1) * (B + 2) := by
      ring
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => by rcases hq with hq₁ | rfl; exact hiffe.mp h1 q hq₁; exact h2,
      fun h => ⟨hiffe.mpr (fun q hq => h q (Or.inl hq)), h _ (Or.inr rfl)⟩⟩, by omega⟩
  | listAll lE body ihL ihB =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiffL, hstL⟩ := ihL pref suf env x (by omega)
    have ⟨hvL, hsL⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub lE pref suf env x (by omega)
    rw [hvL]
    have hfold : ∀ ws : List Word,
        (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps ≤ S →
        (wordToBool (evalListFold true (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (checkQueriesProg subAt checkAt pref.length body)) ws).val = true ↔
          ∀ q ∈ (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).queries,
            P q = true) ∧
        (evalListFold true (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (checkQueriesProg subAt checkAt pref.length body)) ws).steps ≤
          3 * (body.astSize + 1) *
            (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps *
            (B + 2) := by
      intro ws; induction ws with
      | nil => intro _; simp [evalListFold]
      | cons w tl ihw =>
        intro hws
        simp only [evalListFold, ↓reduceIte, wordToBool_singleton, Bool.and_eq_true,
          List.mem_append] at hws ⊢
        have ⟨hiffB, hstB⟩ := ihB pref suf (w :: env) x (by omega)
        have ⟨hiffT, hstT⟩ := ihw (by omega)
        have hdist : 3 * (body.astSize + 1) *
            (evalProg O' (pref ++ suf) (w :: env) x body).steps * (B + 2) +
            3 * (body.astSize + 1) *
              (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) tl).steps *
              (B + 2) =
            3 * (body.astSize + 1) *
              ((evalProg O' (pref ++ suf) (w :: env) x body).steps +
                (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body) tl).steps) *
              (B + 2) := by ring
        exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiffB.mp h1 q) (hiffT.mp h2 q),
          fun h => ⟨hiffB.mpr (fun q hq => h q (Or.inl hq)),
                    hiffT.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
    have ⟨hiffF, hstF⟩ := hfold (unpackList (evalProg O' (pref ++ suf) env x lE).val) (by omega)
    have hbd := check_steps_bin (lE.astSize + 1) (body.astSize + 1)
      (lE.astSize + body.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x lE).steps
      (evalListFold true (fun w => evalProg O' (pref ++ suf) (w :: env) x body)
        (unpackList (evalProg O' (pref ++ suf) env x lE).val)).steps
      (B + 2) (by omega) (by omega) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiffL.mp h1 q) (hiffF.mp h2 q),
      fun h => ⟨hiffL.mpr (fun q hq => h q (Or.inl hq)),
                hiffF.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
  | listAny lE body ihL ihB =>
    intro pref suf env x hS
    simp only [checkQueriesProg, evalProg, OracleWordProg.astSize, wordToBool_singleton,
      Bool.and_eq_true, List.mem_append] at hS ⊢
    have ⟨hiffL, hstL⟩ := ihL pref suf env x (by omega)
    have ⟨hvL, hsL⟩ := evalProg_inlineOracleAt O' subAt tbl S B hsub lE pref suf env x (by omega)
    rw [hvL]
    have hfold : ∀ ws : List Word,
        (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps ≤ S →
        (wordToBool (evalListFold true (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (checkQueriesProg subAt checkAt pref.length body)) ws).val = true ↔
          ∀ q ∈ (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).queries,
            P q = true) ∧
        (evalListFold true (fun w => evalProg emptyOracle (pref ++ tbl :: suf) (w :: env) x
          (checkQueriesProg subAt checkAt pref.length body)) ws).steps ≤
          3 * (body.astSize + 1) *
            (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) ws).steps *
            (B + 2) := by
      intro ws; induction ws with
      | nil => intro _; simp [evalListFold]
      | cons w tl ihw =>
        intro hws
        simp only [evalListFold, ↓reduceIte, wordToBool_singleton, Bool.and_eq_true,
          List.mem_append] at hws ⊢
        have ⟨hiffB, hstB⟩ := ihB pref suf (w :: env) x (by omega)
        have ⟨hiffT, hstT⟩ := ihw (by omega)
        have hdist : 3 * (body.astSize + 1) *
            (evalProg O' (pref ++ suf) (w :: env) x body).steps * (B + 2) +
            3 * (body.astSize + 1) *
              (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) tl).steps *
              (B + 2) =
            3 * (body.astSize + 1) *
              ((evalProg O' (pref ++ suf) (w :: env) x body).steps +
                (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body) tl).steps) *
              (B + 2) := by ring
        exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiffB.mp h1 q) (hiffT.mp h2 q),
          fun h => ⟨hiffB.mpr (fun q hq => h q (Or.inl hq)),
                    hiffT.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩
    have ⟨hiffF, hstF⟩ := hfold (unpackList (evalProg O' (pref ++ suf) env x lE).val) (by omega)
    have hbd := check_steps_bin (lE.astSize + 1) (body.astSize + 1)
      (lE.astSize + body.astSize + 1 + 1)
      (evalProg O' (pref ++ suf) env x lE).steps
      (evalListFold false (fun w => evalProg O' (pref ++ suf) (w :: env) x body)
        (unpackList (evalProg O' (pref ++ suf) env x lE).val)).steps
      (B + 2) (by omega) (by omega) (by omega)
    exact ⟨⟨fun ⟨h1, h2⟩ q hq => hq.elim (hiffL.mp h1 q) (hiffF.mp h2 q),
      fun h => ⟨hiffL.mpr (fun q hq => h q (Or.inl hq)),
                hiffF.mpr (fun q hq => h q (Or.inr hq))⟩⟩, by omega⟩

/-! ## Section 4: Relativized Polynomial Hierarchy, Low/High Hierarchies, Advice, `APT`, Self-Reducibility -/

/-- Clocked polynomial-time oracle class `P^O`: `L` is decided relative to `O` by a syntactic
`OracleWordProg` whose step count obeys a uniform polynomial clock across all oracles. -/
def InPOracle (O : Oracle) (L : Lang) : Prop :=
  ∃ (p : OracleWordProg) (bound : PolyBound),
    (∀ (O' : Oracle) (x : Word), (evalProg O' [] [] x p).steps ≤ bound.eval x.length) ∧
    (∀ x : Word, wordToBool (evalProg O [] [] x p).val = L x)

/-- Deterministic polynomial time `P := P^∅`. -/
def InP (L : Lang) : Prop := InPOracle emptyOracle L

/-- Nondeterministic polynomial time `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (p : PolyBound) (V : Lang),
    InP V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ p.eval x.length ∧ V (pairWord x w) = true

/-- Co-nondeterministic polynomial time `co-NP`. -/
def InCoNP (L : Lang) : Prop := InNP (compLang L)

/-- Polynomial-time many-one reducibility `L₁ ≤_m^p L₂` via an oracle-free `WordProg`. -/
def ManyOnePolyRed (L₁ L₂ : Lang) : Prop :=
  ∃ (f : WordProg) (bound : PolyBound),
    (∀ x : Word, (evalProg emptyOracle [] [] x f.1).steps ≤ bound.eval x.length) ∧
    (∀ x : Word, L₁ x = L₂ (evalProg emptyOracle [] [] x f.1).val)

/-- `NP`-completeness under polynomial-time many-one reducibility. -/
def IsNPComplete (S : Lang) : Prop :=
  InNP S ∧ ∀ L : Lang, InNP L → ManyOnePolyRed L S

/-- Inductive relativized polynomial hierarchy `Σ_k^{P, O}`. -/
def InSigmaP : Nat → Oracle → Lang → Prop
  | 0, O, L => InPOracle O L
  | k + 1, O, L =>
      ∃ (p : PolyBound) (R : Lang),
        InSigmaP k O (compLang R) ∧
        ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true

/-- Dual level `Π_k^{P, O} := co-Σ_k^{P, O}` of the relativized polynomial hierarchy. -/
def InPiP (k : Nat) (O : Oracle) (L : Lang) : Prop := InSigmaP k O (compLang L)

/-- The relativized polynomial hierarchy `PH^O := ⋃_k Σ_k^{P, O}`. -/
def InPH (O : Oracle) (L : Lang) : Prop := ∃ k : Nat, InSigmaP k O L

/-- Schöning's `k`-th Low Hierarchy level `L_k` inside `NP`: `A ∈ NP` and `Σ_k^{P, A} ⊆ Σ_k^P`. -/
def InLow (k : Nat) (A : Lang) : Prop :=
  InNP A ∧ ∀ L : Lang, InSigmaP k A L → InSigmaP k emptyOracle L

/-- Schöning's `k`-th High Hierarchy level `H_k` inside `NP`: `A ∈ NP` and `Σ_{k+1}^P ⊆ Σ_k^{P, A}`. -/
def InHigh (k : Nat) (A : Lang) : Prop :=
  InNP A ∧ ∀ L : Lang, InSigmaP (k + 1) emptyOracle L → InSigmaP k A L

/-- Exact-length logarithmic advice class `P / O(log n)`. -/
def InPLog (A : Lang) : Prop :=
  ∃ (M : WordProg) (bound : PolyBound) (c : Nat),
    (∀ u : Word, (evalProg emptyOracle [] [] u M.1).steps ≤ bound.eval u.length) ∧
    ∀ n : Nat, ∃ adv : Word, adv.length ≤ c * Nat.log 2 (n + 1) + c ∧
      ∀ z : Word, z.length = n →
        wordToBool (evalProg emptyOracle [] [] (pairWord z adv) M.1).val = A z

/-- Prefix logarithmic advice class `P / O(log n)` valid for all inputs of length `≤ n`. -/
def InPLogPrefix (A : Lang) : Prop :=
  ∃ (M : WordProg) (bound : PolyBound) (c : Nat),
    (∀ u : Word, (evalProg emptyOracle [] [] u M.1).steps ≤ bound.eval u.length) ∧
    ∀ n : Nat, ∃ adv : Word, adv.length ≤ c * Nat.log 2 (n + 1) + c ∧
      ∀ z : Word, z.length ≤ n →
        wordToBool (evalProg emptyOracle [] [] (pairWord z adv) M.1).val = A z

/-- Almost Polynomial Time (`APT`, Meyer–Paterson 1979 / Ko–Schöning 1985): a `P`-time machine
outputs `[]` (`⊥`) only on a sparse set and agrees with `A` on all non-`⊥` outputs. -/
def IsAPT (A : Lang) : Prop :=
  ∃ (M : WordProg) (bound : PolyBound),
    (∀ z : Word, (evalProg emptyOracle [] [] z M.1).steps ≤ bound.eval z.length) ∧
    (∀ z : Word, (evalProg emptyOracle [] [] z M.1).val ≠ [] →
      wordToBool (evalProg emptyOracle [] [] z M.1).val = A z) ∧
    IsSparse (fun z => (evalProg emptyOracle [] [] z M.1).val.isEmpty)

/-- Downward self-reducibility: a clocked `P`-time oracle machine decides `A` using strictly
shorter queries (`|q| < |z|`) under every oracle `O`. -/
def IsDownwardSelfReducible (A : Lang) : Prop :=
  ∃ (D : OracleWordProg) (bound : PolyBound),
    (∀ (O : Oracle) (z : Word), (evalProg O [] [] z D).steps ≤ bound.eval z.length) ∧
    (∀ (O : Oracle) (z : Word), ∀ q ∈ (evalProg O [] [] z D).queries, q.length < z.length) ∧
    (∀ z : Word, wordToBool (evalProg A [] [] z D).val = A z)

/-- Replaces all `query` nodes with `constWord [false]` and closes outer context slots. -/
def toClosedOracleFree (p : OracleWordProg) : WordProg :=
  ⟨closeCtx 0 (.withCtx (.constWord []) (inlineOracleAt (fun _ => .constWord [false]) 0 p)), by
    rw [closeCtx_isOracleFree]
    simp only [OracleWordProg.IsOracleFree, Bool.true_and]
    exact inlineOracleAt_isOracleFree _ (fun _ => rfl) 0 p⟩

/-- Semantic and step-bound equivalence of `toClosedOracleFree p` under any ambient oracle and
context stack. -/
theorem evalProg_toClosedOracleFree (O : Oracle) (ctxs : List Word) (x : Word)
    (p : OracleWordProg) :
    (evalProg O ctxs [] x (toClosedOracleFree p).1).val =
      (evalProg emptyOracle [] [] x p).val ∧
    (evalProg O ctxs [] x (toClosedOracleFree p).1).steps ≤
      (evalProg emptyOracle [] [] x p).steps * 4 + 2 := by
  have hfree := (evalProg_oracleFree O emptyOracle ctxs [] x (toClosedOracleFree p).1
    (toClosedOracleFree p).2).2
  rw [hfree]
  unfold toClosedOracleFree
  have hcl := evalProg_closeCtx emptyOracle ctxs
    (.withCtx (.constWord []) (inlineOracleAt (fun _ => .constWord [false]) 0 p)) [] [] x
  simp only [List.nil_append, List.length_nil] at hcl
  rw [hcl]
  simp only [evalProg, List.length_nil]
  have h := evalProg_inlineOracleAt emptyOracle (fun _ => .constWord [false]) []
    (evalProg emptyOracle [] [] x p).steps 2
    (fun _ _ _ _ _ _ => ⟨rfl, by simp [evalProg]⟩) p [] [] [] x (Nat.le_refl _)
  simp only [List.nil_append, List.length_nil] at h
  exact ⟨h.1, by omega⟩

/-- Concrete `CNF-SAT` belongs to `NP` (`cnfSat_inNP`). -/
theorem cnfSat_inNP : InNP cnfSat := by
  refine ⟨PolyBound.lin, fun u => cnfEvalAssignWord (fstWord u) (sndWord u), ?_, fun x => ?_⟩
  · refine ⟨.cnfEvalAssign (.fst .input) (.snd .input), ⟨6, 1⟩, fun _ u => ?_, fun u => ?_⟩
    · simp only [evalProg, PolyBound.eval, Nat.pow_one]
      have := fstWord_length_le u; have := sndWord_length_le u; omega
    · simp [evalProg]
  · rw [cnfSat_iff]
    constructor
    · rintro ⟨φ, hd, a, hlen, hev⟩
      have hnv : φ.numVars ≤ x.length := by
        rw [decodeCnf_sound hd]; simp only [encodeCnf, List.length_append, unary_length]; omega
      exact ⟨a, by simp only [PolyBound.eval_lin]; omega, by simp [cnfEvalAssignWord, hd, hlen, hev]⟩
    · rintro ⟨a, _, hev⟩
      simp only [fstWord_pairWord, sndWord_pairWord, cnfEvalAssignWord] at hev
      cases hd : decodeCnf x with
      | none => simp [hd] at hev
      | some φ =>
        simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at hev
        exact ⟨φ, rfl, a, hev.1, hev.2⟩

/-- Concrete downward self-reduction program for `CNF-SAT`. -/
def cnfSelfRedProg : OracleWordProg :=
  .ite (.cnfIsZeroVar .input)
    (.cnfEvalZero .input)
    (.ite (.isEmpty (.cnfRestrict false .input))
      (.constWord [false])
      (.orBool (.query (.cnfRestrict false .input)) (.query (.cnfRestrict true .input))))

/-- `CNF-SAT` is unconditionally downward self-reducible (`cnfSat_downwardSelfReducible`). -/
theorem cnfSat_downwardSelfReducible : IsDownwardSelfReducible cnfSat := by
  refine ⟨cnfSelfRedProg, ⟨16, 1⟩, fun O z => ?_, fun O z q hq => ?_, fun z => ?_⟩
  · unfold cnfSelfRedProg
    simp only [evalProg, wordToBool_singleton, PolyBound.eval, Nat.pow_one, List.length_singleton]
    cases h1 : cnfIsZeroVarWord z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (cnfRestrictWord false z).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    · simp only [↓reduceIte]; omega
  · unfold cnfSelfRedProg at hq; simp only [evalProg, wordToBool_singleton] at hq
    cases h1 : cnfIsZeroVarWord z
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hq
      cases h2 : (cnfRestrictWord false z).isEmpty
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_append,
          List.mem_singleton] at hq
        have hne' : cnfRestrictWord false z ≠ [] := fun heq => by simp [heq] at h2
        unfold cnfRestrictWord at hne'
        cases hd : decodeCnf z with
        | none => simp [hd] at hne'
        | some φ =>
          simp only [hd] at hne'; split at hne'
          · next hpos =>
            have hz := decodeCnf_sound hd
            rcases hq with rfl | rfl <;>
              (simp only [cnfRestrictWord, hd, hpos, ↓reduceIte]; rw [hz];
               exact encodeCnf_restrict_length_lt φ hpos _)
          · simp at hne'
      · simp [h2] at hq
    · simp [h1] at hq
  · unfold cnfSelfRedProg; simp only [evalProg]
    cases hd : decodeCnf z with
    | none => simp [cnfIsZeroVarWord, cnfRestrictWord, cnfSat, hd]
    | some φ =>
      cases hnv : φ.numVars with
      | zero =>
        simp only [cnfIsZeroVarWord, cnfEvalZeroWord, hd, hnv, decide_true, wordToBool_singleton,
          ↓reduceIte, cnfSat, allWordsOfLen, List.any_cons, List.any_nil, Bool.or_false]
      | succ k =>
        have hpos : 0 < k + 1 := Nat.zero_lt_succ k
        have hne : (encodeCnf (restrictCnf φ false)).isEmpty = false := by simp [encodeCnf, unary]
        simp only [cnfIsZeroVarWord, cnfRestrictWord, hd, hnv, hpos, ↓reduceIte,
          Nat.succ_ne_zero, decide_false, wordToBool_singleton, Bool.false_eq_true, hne]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, cnfSat_iff, decodeCnf_encodeCnf, Option.some.injEq,
          exists_eq_left', hd]
        constructor
        · rintro (⟨a, ha, hev⟩ | ⟨a, ha, hev⟩)
          · refine ⟨false :: a, ?_, ?_⟩
            · simp only [List.length_cons, restrictCnf, hnv, Nat.add_sub_cancel] at ha ⊢; omega
            · simpa [evalCnf_restrict] using hev
          · refine ⟨true :: a, ?_, ?_⟩
            · simp only [List.length_cons, restrictCnf, hnv, Nat.add_sub_cancel] at ha ⊢; omega
            · simpa [evalCnf_restrict] using hev
        · rintro ⟨a, ha, hev⟩
          cases a with
          | nil => simp [hnv] at ha
          | cons b bs =>
            simp only [List.length_cons, hnv, Nat.add_right_cancel_iff] at ha
            cases b with
            | false =>
              exact Or.inl ⟨bs, by simp [restrictCnf, hnv, ha], by simpa [evalCnf_restrict] using hev⟩
            | true =>
              exact Or.inr ⟨bs, by simp [restrictCnf, hnv, ha], by simpa [evalCnf_restrict] using hev⟩

/-! ## Section 5: Foundational Monotonicity, `L_0`, `L_1`, and Collapse Infrastructure -/

/-- `P^O` is closed under Boolean complement. -/
theorem inPOracle_compLang {O : Oracle} {L : Lang} (h : InPOracle O L) :
    InPOracle O (compLang L) := by
  obtain ⟨p, bp, hsteps, hdec⟩ := h
  refine ⟨.notBool p, bp.add (PolyBound.const 1), fun O' x => ?_, fun x => ?_⟩
  · simp only [evalProg]
    exact Nat.le_trans (Nat.add_le_add_right (hsteps O' x) 1) (bp.le_add (PolyBound.const 1) _)
  · simp [evalProg, hdec x, compLang]

/-- `P^O` is closed under pointwise conjunction. -/
theorem inPOracle_and {O : Oracle} {L₁ L₂ : Lang} (h₁ : InPOracle O L₁) (h₂ : InPOracle O L₂) :
    InPOracle O (fun x => L₁ x && L₂ x) := by
  obtain ⟨p₁, b₁, hs₁, hd₁⟩ := h₁; obtain ⟨p₂, b₂, hs₂, hd₂⟩ := h₂
  refine ⟨.andBool p₁ p₂, (b₁.add b₂).add (PolyBound.const 1), fun O' x => ?_, fun x => ?_⟩
  · simp only [evalProg]
    have h12 := b₁.le_add b₂ x.length
    have h12' := (b₁.add b₂).le_add (PolyBound.const 1) x.length
    have h1 := hs₁ O' x; have h2 := hs₂ O' x
    simp only [PolyBound.eval_const] at h12'; omega
  · simp [evalProg, hd₁ x, hd₂ x]

/-- `P^O` is closed under pointwise disjunction. -/
theorem inPOracle_or {O : Oracle} {L₁ L₂ : Lang} (h₁ : InPOracle O L₁) (h₂ : InPOracle O L₂) :
    InPOracle O (fun x => L₁ x || L₂ x) := by
  obtain ⟨p₁, b₁, hs₁, hd₁⟩ := h₁; obtain ⟨p₂, b₂, hs₂, hd₂⟩ := h₂
  refine ⟨.orBool p₁ p₂, (b₁.add b₂).add (PolyBound.const 1), fun O' x => ?_, fun x => ?_⟩
  · simp only [evalProg]
    have h12 := b₁.le_add b₂ x.length
    have h12' := (b₁.add b₂).le_add (PolyBound.const 1) x.length
    have h1 := hs₁ O' x; have h2 := hs₂ O' x
    simp only [PolyBound.eval_const] at h12'; omega
  · simp [evalProg, hd₁ x, hd₂ x]

/-- `P^O` is closed under polynomial-time many-one reduction. -/
theorem inPOracle_of_manyOne {O : Oracle} {L₁ L₂ : Lang}
    (hred : ManyOnePolyRed L₁ L₂) (h₂ : InPOracle O L₂) : InPOracle O L₁ := by
  obtain ⟨f, bf, hfsteps, hfeq⟩ := hred
  obtain ⟨p, bp, hpsteps, hpdec⟩ := h₂
  refine ⟨.withInput f.1 p, (bf.add (bp.comp bf)).add (PolyBound.const 1), fun O' x => ?_, fun x => ?_⟩
  · have hfree := (evalProg_oracleFree O' emptyOracle [] [] x f.1 f.2).2
    simp only [evalProg, hfree]
    set fx := (evalProg emptyOracle [] [] x f.1).val
    have hfxlen : fx.length ≤ bf.eval x.length :=
      Nat.le_trans (evalProg_invariants emptyOracle [] [] x f.1).2.1 (hfsteps x)
    have hp1 : (evalProg O' [] [] fx p).steps ≤ (bp.comp bf).eval x.length :=
      Nat.le_trans (hpsteps O' fx) (Nat.le_trans (bp.mono hfxlen) (bp.le_comp bf x.length))
    have hsum := Nat.le_trans (Nat.add_le_add (hfsteps x) hp1) (bf.le_add (bp.comp bf) x.length)
    exact Nat.le_trans (Nat.add_le_add_right hsum 1)
      ((bf.add (bp.comp bf)).le_add (PolyBound.const 1) x.length)
  · have hfree := (evalProg_oracleFree O emptyOracle [] [] x f.1 f.2).2
    simp only [evalProg, hfree, hpdec, hfeq]

/-- Every `L ∈ P` belongs to `P^O` for any oracle `O`. -/
theorem inP_subset_inPOracle (O : Oracle) {L : Lang} (h : InP L) : InPOracle O L := by
  obtain ⟨p, bp, hsteps, hdec⟩ := h
  refine ⟨(toClosedOracleFree p).1, (bp.mul (PolyBound.const 4)).add (PolyBound.const 2),
    fun O' x => ?_, fun x => ?_⟩
  · have ⟨_, hs⟩ := evalProg_toClosedOracleFree O' [] x p
    have hm : (evalProg emptyOracle [] [] x p).steps * 4 ≤
        (bp.mul (PolyBound.const 4)).eval x.length := by
      rw [← PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.mul_le_mul_right 4 (hsteps emptyOracle x)
    exact Nat.le_trans hs (Nat.le_trans (Nat.add_le_add_right hm 2)
      ((bp.mul (PolyBound.const 4)).le_add (PolyBound.const 2) x.length))
  · rw [(evalProg_toClosedOracleFree O [] x p).1, hdec x]

/-- Every oracle `O` lies in `P^O` via direct query. -/
theorem oracle_inPOracle (O : Oracle) : InPOracle O O := by
  refine ⟨.query .input, PolyBound.lin.add (PolyBound.const 2), fun _ x => ?_, fun x => ?_⟩
  · simp only [evalProg]
    have h := PolyBound.lin.le_add (PolyBound.const 2) x.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at h; omega
  · simp [evalProg]

/-- `Σ_1^P = NP`. -/
theorem inSigmaP_one_iff_inNP (L : Lang) : InSigmaP 1 emptyOracle L ↔ InNP L := by
  constructor
  · rintro ⟨p, R, hR, heq⟩
    have hR' : InP R := by
      have h := inPOracle_compLang hR
      rwa [compLang_compLang] at h
    exact ⟨p, R, hR', heq⟩
  · rintro ⟨p, R, hR, heq⟩
    exact ⟨p, R, inPOracle_compLang hR, heq⟩

/-- `Π_1^P = co-NP`. -/
theorem inPiP_one_iff_inCoNP (L : Lang) : InPiP 1 emptyOracle L ↔ InCoNP L :=
  inSigmaP_one_iff_inNP (compLang L)

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  refine ⟨PolyBound.const 0, fun u => L (fstWord u), ?_, fun x => ?_⟩
  · refine inPOracle_of_manyOne ⟨⟨.fst .input, rfl⟩, PolyBound.lin.add (PolyBound.const 1),
      fun u => ?_, fun _ => rfl⟩ h
    simp only [evalProg]
    have hl := PolyBound.lin.le_add (PolyBound.const 1) u.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hl; omega
  · exact ⟨fun hLx => ⟨[], Nat.le_refl 0, by simpa using hLx⟩, fun ⟨_, _, hLx⟩ => by simpa using hLx⟩

/-- Simultaneous closure of `Σ_k^{P, O}` under conjunction and disjunction with any `P` predicate. -/
theorem inSigmaP_and_or_inP : ∀ (k : Nat) (O : Oracle) {L P : Lang},
    InSigmaP k O L → InP P →
    InSigmaP k O (fun x => L x && P x) ∧ InSigmaP k O (fun x => L x || P x)
  | 0, O, _, _, hL, hP =>
    ⟨inPOracle_and hL (inP_subset_inPOracle O hP), inPOracle_or hL (inP_subset_inPOracle O hP)⟩
  | k + 1, O, L, P, ⟨p, R, hR, heq⟩, hP => by
    have hPfst : InP (fun u => P (fstWord u)) := by
      refine inPOracle_of_manyOne ⟨⟨.fst .input, rfl⟩, PolyBound.lin.add (PolyBound.const 1),
        fun u => ?_, fun _ => rfl⟩ hP
      simp only [evalProg]
      have hl := PolyBound.lin.le_add (PolyBound.const 1) u.length
      simp only [PolyBound.eval_lin, PolyBound.eval_const] at hl; omega
    have ih := inSigmaP_and_or_inP k O hR (inPOracle_compLang hPfst)
    constructor
    · refine ⟨p, fun u => R u && P (fstWord u), ?_, fun x => ?_⟩
      · have heqC : compLang (fun u => R u && P (fstWord u)) =
            (fun u => compLang R u || !P (fstWord u)) := by funext u; simp [compLang]
        rw [heqC]; exact ih.2
      · simp only [Bool.and_eq_true, fstWord_pairWord, heq x]
        exact ⟨fun ⟨⟨y, hy, hRy⟩, hPx⟩ => ⟨y, hy, hRy, hPx⟩,
               fun ⟨y, hy, hRy, hPx⟩ => ⟨⟨y, hy, hRy⟩, hPx⟩⟩
    · refine ⟨p, fun u => R u || P (fstWord u), ?_, fun x => ?_⟩
      · have heqC : compLang (fun u => R u || P (fstWord u)) =
            (fun u => compLang R u && !P (fstWord u)) := by funext u; simp [compLang]
        rw [heqC]; exact ih.1
      · simp only [Bool.or_eq_true, fstWord_pairWord, heq x]
        exact ⟨fun h => h.elim (fun ⟨y, hy, hRy⟩ => ⟨y, hy, Or.inl hRy⟩)
                               (fun hPx => ⟨[], Nat.zero_le _, Or.inr hPx⟩),
               fun ⟨y, hy, h⟩ => h.elim (fun hRy => Or.inl ⟨y, hy, hRy⟩) Or.inr⟩

/-- `Σ_k^{P, O}` is closed under polynomial-time many-one reduction. -/
theorem inSigmaP_of_manyOne : ∀ (k : Nat) (O : Oracle) {L₁ L₂ : Lang},
    ManyOnePolyRed L₁ L₂ → InSigmaP k O L₂ → InSigmaP k O L₁
  | 0, O, _, _, hred, h₂ => inPOracle_of_manyOne hred h₂
  | k + 1, O, L₁, L₂, hred, ⟨p, R, hR, heq⟩ => by
    obtain ⟨f, bf, hfsteps, hfeq⟩ := hred
    let lenOk : Lang := fun u =>
      decide ((sndWord u).length ≤ p.eval (evalProg emptyOracle [] [] (fstWord u) f.1).val.length)
    have hlenOk : InP lenOk := by
      refine ⟨.lenLePoly p (.snd .input) (.withInput (.fst .input) f.1),
        ((bf.comp PolyBound.lin).add (PolyBound.lin.mul (PolyBound.const 2))).add (PolyBound.const 4),
        fun O' u => ?_, fun u => ?_⟩
      · have hfree := (evalProg_oracleFree O' emptyOracle [] [] (fstWord u) f.1 f.2).2
        simp only [evalProg, hfree]
        have hfl := fstWord_length_le u
        have hf1 : (evalProg emptyOracle [] [] (fstWord u) f.1).steps ≤
            (bf.comp PolyBound.lin).eval u.length :=
          Nat.le_trans (hfsteps (fstWord u))
            (Nat.le_trans (bf.mono (by simp only [PolyBound.eval_lin]; omega))
              (bf.le_comp PolyBound.lin u.length))
        have h1 := (bf.comp PolyBound.lin).le_add (PolyBound.lin.mul (PolyBound.const 2)) u.length
        have h2 := ((bf.comp PolyBound.lin).add (PolyBound.lin.mul (PolyBound.const 2))).le_add
          (PolyBound.const 4) u.length
        rw [← PolyBound.eval_mul] at h1
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2; omega
      · simp only [evalProg, wordToBool_singleton, lenOk]; rfl
    let Rraw : Lang := fun u =>
      R (pairWord (evalProg emptyOracle [] [] (fstWord u) f.1).val (sndWord u))
    have hredR : ManyOnePolyRed (compLang Rraw) (compLang R) := by
      let g : WordProg := ⟨.pair (.withInput (.fst .input) f.1) (.snd .input), by
        simp [OracleWordProg.IsOracleFree, f.2]⟩
      refine ⟨g, (((bf.comp PolyBound.lin).mul (PolyBound.const 2)).add
          (PolyBound.lin.mul (PolyBound.const 4))).add (PolyBound.const 8),
        fun u => ?_, fun u => by simp [g, evalProg, compLang, Rraw]⟩
      simp only [g, evalProg]
      have hfl := fstWord_length_le u
      have hf1 : (evalProg emptyOracle [] [] (fstWord u) f.1).steps ≤
          (bf.comp PolyBound.lin).eval u.length :=
        Nat.le_trans (hfsteps (fstWord u))
          (Nat.le_trans (bf.mono (by simp only [PolyBound.eval_lin]; omega))
            (bf.le_comp PolyBound.lin u.length))
      have h1 := ((bf.comp PolyBound.lin).mul (PolyBound.const 2)).le_add
        (PolyBound.lin.mul (PolyBound.const 4)) u.length
      have h2 := (((bf.comp PolyBound.lin).mul (PolyBound.const 2)).add
        (PolyBound.lin.mul (PolyBound.const 4))).le_add (PolyBound.const 8) u.length
      rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
      simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2; omega
    have hRraw := inSigmaP_of_manyOne k O hredR hR
    have hR' : InSigmaP k O (compLang (fun u => Rraw u && lenOk u)) := by
      have heqC : compLang (fun u => Rraw u && lenOk u) =
          (fun u => compLang Rraw u || !lenOk u) := by funext u; simp [compLang]
      rw [heqC]; exact (inSigmaP_and_or_inP k O hRraw (inPOracle_compLang hlenOk)).2
    refine ⟨p.comp bf, fun u => Rraw u && lenOk u, hR', fun x => ?_⟩
    rw [hfeq x, heq]
    set fx := (evalProg emptyOracle [] [] x f.1).val
    have hfxlen : fx.length ≤ bf.eval x.length :=
      Nat.le_trans (evalProg_invariants emptyOracle [] [] x f.1).2.1 (hfsteps x)
    constructor
    · rintro ⟨y, hy, hRy⟩
      exact ⟨y, Nat.le_trans hy (Nat.le_trans (p.mono hfxlen) (p.le_comp bf x.length)),
        by simp [Rraw, lenOk, fx, hy, hRy]⟩
    · rintro ⟨y, _, hboth⟩
      simp only [Rraw, lenOk, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq] at hboth
      exact ⟨y, hboth.2, hboth.1⟩

/-- Every `Π_k^{P, O}` language lies in `Σ_{k+1}^{P, O}`. -/
theorem inPiP_subset_inSigmaP_succ {k : Nat} {O : Oracle} {L : Lang} (h : InPiP k O L) :
    InSigmaP (k + 1) O L := by
  have hred : ManyOnePolyRed (compLang (fun u => L (fstWord u))) (compLang L) := by
    refine ⟨⟨.fst .input, rfl⟩, PolyBound.lin.add (PolyBound.const 1), fun u => ?_, fun _ => rfl⟩
    simp only [evalProg]
    have hl := PolyBound.lin.le_add (PolyBound.const 1) u.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hl; omega
  refine ⟨PolyBound.const 0, fun u => L (fstWord u), inSigmaP_of_manyOne k O hred h, fun x => ?_⟩
  exact ⟨fun hLx => ⟨[], Nat.le_refl 0, by simpa using hLx⟩, fun ⟨_, _, hLx⟩ => by simpa using hLx⟩

/-- Monotonicity of the relativized polynomial hierarchy: `Σ_k^{P, O} ⊆ Σ_{k+1}^{P, O}`. -/
theorem inSigmaP_mono : ∀ {k : Nat} {O : Oracle} {L : Lang},
    InSigmaP k O L → InSigmaP (k + 1) O L
  | 0, _, _, h => inPiP_subset_inSigmaP_succ (inPOracle_compLang h)
  | _ + 1, _, _, ⟨p, R, hR, heq⟩ => ⟨p, R, inSigmaP_mono hR, heq⟩

/-- Transitive hierarchy monotonicity: `Σ_k^{P, O} ⊆ Σ_m^{P, O}` for `k ≤ m`. -/
theorem inSigmaP_mono_le {k m : Nat} (hle : k ≤ m) {O : Oracle} {L : Lang}
    (h : InSigmaP k O L) : InSigmaP m O L := by
  induction hle with | refl => exact h | step _ ih => exact inSigmaP_mono ih

/-- **Low Hierarchy Monotonicity (`inLow_mono`):** `L_k ⊆ L_{k+1}` for every `k : Nat`. -/
theorem inLow_mono {k : Nat} {A : Lang} (h : InLow k A) : InLow (k + 1) A :=
  ⟨h.1, fun _ ⟨p, R, hR, heq⟩ => ⟨p, R, h.2 (compLang R) hR, heq⟩⟩

/-- Transitive Low Hierarchy monotonicity: `L_k ⊆ L_m` for all `k ≤ m`. -/
theorem inLow_mono_le {k m : Nat} (hle : k ≤ m) {A : Lang} (h : InLow k A) : InLow m A := by
  induction hle with | refl => exact h | step _ ih => exact inLow_mono ih

/-- **Base Low Level (`inP_subset_inLow_zero`):** `P ⊆ L_0` (`P^A = P` for every `A ∈ P`). -/
theorem inP_subset_inLow_zero {A : Lang} (hA : InP A) : InLow 0 A := by
  refine ⟨inP_subset_inNP hA, fun L hL => ?_⟩
  obtain ⟨pA, bA, hAsteps, hAdec⟩ := hA
  obtain ⟨pL, bL, hLsteps, hLdec⟩ := hL
  let pAfree : WordProg := toClosedOracleFree pA
  let subAt : Nat → OracleWordProg := fun _ =>
    .notBool (.notBool (.withInput (.var 0) pAfree.1))
  let prog : OracleWordProg := .withCtx (.constWord []) (inlineOracleAt subAt 0 pL)
  have hprogFree : prog.IsOracleFree = true := by
    simp [prog, OracleWordProg.IsOracleFree, inlineOracleAt_isOracleFree, subAt, pAfree.2]
  let B_poly : PolyBound :=
    (((bA.comp bL).mul (PolyBound.const 4)).add bL).add (PolyBound.const 8)
  refine ⟨prog, (bL.mul (B_poly.add (PolyBound.const 2))).add (PolyBound.const 2),
    fun O' x => ?_, fun x => ?_⟩
  · have hfree := (evalProg_oracleFree O' emptyOracle [] [] x prog hprogFree).2
    rw [hfree]
    have hsub : ∀ (pref suf env : List Word) (x' q : Word), q.length ≤ bL.eval x.length →
        (evalProg emptyOracle (pref ++ [] :: suf) (q :: env) x' (subAt pref.length)).val = [A q] ∧
        (evalProg emptyOracle (pref ++ [] :: suf) (q :: env) x' (subAt pref.length)).steps ≤
          B_poly.eval x.length := by
      intro pref suf env x' q hqlen
      simp only [subAt, evalProg, List.getD_cons_zero]
      have ⟨hv, hs⟩ := evalProg_toClosedOracleFree emptyOracle (pref ++ [] :: suf) q pA
      dsimp only [pAfree]
      rw [hv, hAdec q]
      refine ⟨by cases A q <;> rfl, ?_⟩
      have hAq : (evalProg emptyOracle [] [] q pA).steps ≤ (bA.comp bL).eval x.length :=
        Nat.le_trans (hAsteps emptyOracle q)
          (Nat.le_trans (bA.mono hqlen) (bA.le_comp bL x.length))
      have h1 := ((bA.comp bL).mul (PolyBound.const 4)).le_add bL x.length
      have h2 := (((bA.comp bL).mul (PolyBound.const 4)).add bL).le_add (PolyBound.const 8) x.length
      rw [← PolyBound.eval_mul] at h1
      simp only [PolyBound.eval_const] at h1 h2
      dsimp only [B_poly]; omega
    have ⟨_, hst⟩ := evalProg_inlineOracleAt A subAt [] (bL.eval x.length) (B_poly.eval x.length)
      hsub pL [] [] [] x (hLsteps A x)
    simp only [List.nil_append, List.length_nil] at hst
    simp only [prog, evalProg, List.length_nil]
    have hmul : (evalProg A [] [] x pL).steps * (B_poly.eval x.length + 2) ≤
        (bL.mul (B_poly.add (PolyBound.const 2))).eval x.length := by
      rw [← PolyBound.eval_mul]
      exact Nat.mul_le_mul (hLsteps A x) (B_poly.le_add (PolyBound.const 2) x.length)
    have hadd := (bL.mul (B_poly.add (PolyBound.const 2))).le_add (PolyBound.const 2) x.length
    simp only [PolyBound.eval_const] at hadd; omega
  · have hsub : ∀ (pref suf env : List Word) (x' q : Word), q.length ≤ bL.eval x.length →
        (evalProg emptyOracle (pref ++ [] :: suf) (q :: env) x' (subAt pref.length)).val = [A q] ∧
        (evalProg emptyOracle (pref ++ [] :: suf) (q :: env) x' (subAt pref.length)).steps ≤
          B_poly.eval x.length := by
      intro pref suf env x' q hqlen
      simp only [subAt, evalProg, List.getD_cons_zero]
      have ⟨hv, hs⟩ := evalProg_toClosedOracleFree emptyOracle (pref ++ [] :: suf) q pA
      dsimp only [pAfree]
      rw [hv, hAdec q]
      refine ⟨by cases A q <;> rfl, ?_⟩
      have hAq : (evalProg emptyOracle [] [] q pA).steps ≤ (bA.comp bL).eval x.length :=
        Nat.le_trans (hAsteps emptyOracle q)
          (Nat.le_trans (bA.mono hqlen) (bA.le_comp bL x.length))
      have h1 := ((bA.comp bL).mul (PolyBound.const 4)).le_add bL x.length
      have h2 := (((bA.comp bL).mul (PolyBound.const 4)).add bL).le_add (PolyBound.const 8) x.length
      rw [← PolyBound.eval_mul] at h1
      simp only [PolyBound.eval_const] at h1 h2
      dsimp only [B_poly]; omega
    have ⟨hv, _⟩ := evalProg_inlineOracleAt A subAt [] (bL.eval x.length) (B_poly.eval x.length)
      hsub pL [] [] [] x (hLsteps A x)
    simp only [List.nil_append, List.length_nil] at hv
    simp only [prog, evalProg]
    rw [hv, hLdec x]

/-- **First Low Level (`inNP_inter_coNP_subset_inLow_one`):** `NP ∩ co-NP ⊆ L_1`
(`NP^A = NP` for every `A ∈ NP ∩ co-NP`). -/
theorem inNP_inter_coNP_subset_inLow_one {A : Lang} (hNP : InNP A) (hCoNP : InCoNP A) :
    InLow 1 A := by
  refine ⟨hNP, fun L hL => ?_⟩
  rw [inSigmaP_one_iff_inNP]
  rcases hL with ⟨py, R, hRcomp, hLeq⟩
  have hR : InPOracle A R := by simpa [InSigmaP, compLang_compLang] using inPOracle_compLang hRcomp
  obtain ⟨pR, bR, hRsteps, hRdec⟩ := hR
  obtain ⟨pPos, Vpos, ⟨pVp, bVp, hVpSteps, hVpDec⟩, hPosEq⟩ := hNP
  obtain ⟨pNeg, Vneg, ⟨pVn, bVn, hVnSteps, hVnDec⟩, hNegEq⟩ := hCoNP
  let pVpFree := toClosedOracleFree pVp
  let pVnFree := toClosedOracleFree pVn
  -- Table entry format: `pair3 q [b] w`
  let subAt : Nat → OracleWordProg := fun d =>
    .listAny (.ctxAt d)
      (.andBool (.eqWord (.fst (.var 0)) (.var 1)) (.fst (.snd (.var 0))))
  let checkAt : Nat → OracleWordProg := fun d =>
    .listAny (.ctxAt d) (.eqWord (.fst (.var 0)) (.var 1))
  let verifyEntry : OracleWordProg :=
    .ite (.fst (.snd (.var 0)))
      (.andBool (.lenLePoly pPos (.snd (.snd (.var 0))) (.fst (.var 0)))
        (.withInput (.pair (.fst (.var 0)) (.snd (.snd (.var 0)))) pVpFree.1))
      (.andBool (.lenLePoly pNeg (.snd (.snd (.var 0))) (.fst (.var 0)))
        (.withInput (.pair (.fst (.var 0)) (.snd (.snd (.var 0)))) pVnFree.1))
  let verProg : OracleWordProg :=
    .andBool (.lenLePoly py (.fst (.snd .input)) (.fst .input))
      (.andBool (.listAll (.snd (.snd .input)) verifyEntry)
        (.withCtx (.snd (.snd .input))
          (.withInput (.pair (.fst .input) (.fst (.snd .input)))
            (.andBool (checkQueriesProg subAt checkAt 0 pR) (inlineOracleAt subAt 0 pR)))))
  have hverFree : verProg.IsOracleFree = true := by
    simp [verProg, verifyEntry, OracleWordProg.IsOracleFree, pVpFree.2, pVnFree.2,
      checkQueriesProg_isOracleFree, inlineOracleAt_isOracleFree, subAt, checkAt]
  -- Witness length bound for `pairWord y tbl`:
  let S_poly : PolyBound :=
    bR.comp ((PolyBound.lin.mul (PolyBound.const 2)).add py |>.add (PolyBound.const 2))
  let W_poly : PolyBound := (pPos.add pNeg).comp S_poly
  let E_poly : PolyBound := (S_poly.mul (PolyBound.const 2)).add W_poly |>.add (PolyBound.const 8)
  let T_poly : PolyBound := S_poly.mul ((E_poly.mul (PolyBound.const 2)).add (PolyBound.const 2))
  let witBound : PolyBound := (py.mul (PolyBound.const 2)).add T_poly |>.add (PolyBound.const 2)
  -- Verifier polynomial time bound on `u = pairWord x (pairWord y tbl)`:
  let bVentry : PolyBound :=
    (((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).mul (PolyBound.const 4)).add
      (PolyBound.lin.mul (PolyBound.const 20)) |>.add (PolyBound.const 30)
  let bSub : PolyBound :=
    (PolyBound.lin.mul (PolyBound.lin.add (bR.comp (PolyBound.lin.mul (PolyBound.const 4))) |>.mul
      (PolyBound.const 4) |>.add (PolyBound.const 24))).add (PolyBound.lin.add (PolyBound.const 16))
  let bSim : PolyBound :=
    (PolyBound.const (3 * (pR.astSize + 1) + 1)).mul
      ((bR.comp (PolyBound.lin.mul (PolyBound.const 4))).mul (bSub.add (PolyBound.const 2)))
  let verBound : PolyBound :=
    ((PolyBound.lin.mul bVentry).add bSim).add (PolyBound.lin.mul (PolyBound.const 20)) |>.add
      (PolyBound.const 40)
  let V_lang : Lang := fun u => wordToBool (evalProg emptyOracle [] [] u verProg).val
  -- Helper semantic evaluation of `subAt` and `checkAt` on any `tbl`:
  have hSubCheck : ∀ (tbl : Word) (u : Word),
      tbl.length ≤ u.length →
      let O' : Oracle := fun q =>
        (unpackList tbl).any (fun e => decide (fstWord e = q) && wordToBool (fstWord (sndWord e)))
      let P : Word → Bool := fun q =>
        (unpackList tbl).any (fun e => decide (fstWord e = q))
      let S := (bR.comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length
      (∀ (pref suf env : List Word) (x' q : Word), q.length ≤ S →
        (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x' (subAt pref.length)).val = [O' q] ∧
        (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x' (subAt pref.length)).steps ≤
          bSub.eval u.length) ∧
      (∀ (pref suf env : List Word) (x' q : Word), q.length ≤ S →
        wordToBool (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x'
          (checkAt pref.length)).val = P q ∧
        (evalProg emptyOracle (pref ++ tbl :: suf) (q :: env) x' (checkAt pref.length)).steps ≤
          bSub.eval u.length) := by
    intro tbl u htbl O' P S
    have hgetCtx : ∀ (pref suf : List Word), (pref ++ tbl :: suf).getD pref.length [] = tbl := by
      intro pref suf
      rw [list_getD_lt _ _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp
    constructor
    · intro pref suf env x' q hqlen
      simp only [subAt, evalProg, hgetCtx]
      have hfoldVal : wordToBool (evalListFold false (fun w =>
          evalProg emptyOracle (pref ++ tbl :: suf) (w :: q :: env) x'
            (.andBool (.eqWord (.fst (.var 0)) (.var 1)) (.fst (.snd (.var 0)))))
          (unpackList tbl)).val = O' q := by
        apply Bool.eq_iff_iff.mpr
        rw [evalListFold_false_iff]
        simp only [O', List.any_eq_true, evalProg, List.getD_cons_zero, List.getD_cons_succ,
          wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq]
      have hlen1 : (evalListFold false (fun w =>
          evalProg emptyOracle (pref ++ tbl :: suf) (w :: q :: env) x'
            (.andBool (.eqWord (.fst (.var 0)) (.var 1)) (.fst (.snd (.var 0)))))
          (unpackList tbl)).val.length = 1 := evalListFold_val_length ..
      have hvalEq : (evalListFold false (fun w =>
          evalProg emptyOracle (pref ++ tbl :: suf) (w :: q :: env) x'
            (.andBool (.eqWord (.fst (.var 0)) (.var 1)) (.fst (.snd (.var 0)))))
          (unpackList tbl)).val = [O' q] := by
        rcases hvs : (evalListFold false _ (unpackList tbl)).val with _ | ⟨b, tl⟩
        · simp [hvs] at hlen1
        · cases tl with
          | cons _ _ => simp [hvs] at hlen1
          | nil => rw [hvs] at hfoldVal; simp [wordToBool_singleton] at hfoldVal; rw [hfoldVal]
      refine ⟨hvalEq, ?_⟩
      have hstepEl : ∀ w ∈ unpackList tbl,
          (evalProg emptyOracle (pref ++ tbl :: suf) (w :: q :: env) x'
            (.andBool (.eqWord (.fst (.var 0)) (.var 1)) (.fst (.snd (.var 0))))).steps ≤
            4 * (u.length + 1 + S) + 16 := by
        intro w hw
        have hwl : w.length ≤ u.length := Nat.le_trans (mem_unpackList_length_le hw) htbl
        simp only [evalProg, List.getD_cons_zero, List.getD_cons_succ]; omega
      have hfs := evalListFold_steps_le false _ _ (unpackList tbl) hstepEl
      simp only [evalProg] at hfs
      have hunp : (unpackList tbl).length ≤ u.length := Nat.le_trans (unpackList_length_le tbl) htbl
      have hS_eq : S = (bR.comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length := rfl
      have hmul1 : (unpackList tbl).length * (4 * (u.length + 1 + S) + 16) ≤
          (PolyBound.lin.mul ((PolyBound.lin.add (bR.comp (PolyBound.lin.mul (PolyBound.const 4)))).mul
            (PolyBound.const 4) |>.add (PolyBound.const 24))).eval u.length := by
        rw [← PolyBound.eval_mul]
        apply Nat.mul_le_mul (by simp only [PolyBound.eval_lin]; omega)
        have ha1 := PolyBound.lin.le_add (bR.comp (PolyBound.lin.mul (PolyBound.const 4))) u.length
        have ha2 := ((PolyBound.lin.add (bR.comp (PolyBound.lin.mul (PolyBound.const 4)))).mul
          (PolyBound.const 4)).le_add (PolyBound.const 24) u.length
        rw [← PolyBound.eval_mul] at ha2
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha1 ha2; omega
      have hbsub := (PolyBound.lin.mul ((PolyBound.lin.add
        (bR.comp (PolyBound.lin.mul (PolyBound.const 4)))).mul (PolyBound.const 4) |>.add
        (PolyBound.const 24))).le_add (PolyBound.lin.add (PolyBound.const 16)) u.length
      have hlin := PolyBound.lin.le_add (PolyBound.const 16) u.length
      simp only [PolyBound.eval_lin, PolyBound.eval_const] at hlin
      dsimp only [bSub]; omega
    · intro pref suf env x' q hqlen
      simp only [checkAt, evalProg, hgetCtx]
      refine ⟨?_, ?_⟩
      · apply Bool.eq_iff_iff.mpr
        rw [evalListFold_false_iff]
        simp only [P, List.any_eq_true, List.getD_cons_zero, List.getD_cons_succ,
          wordToBool_singleton, decide_eq_true_eq]
      · have hstepEl : ∀ w ∈ unpackList tbl,
            (evalProg emptyOracle (pref ++ tbl :: suf) (w :: q :: env) x'
              (.eqWord (.fst (.var 0)) (.var 1))).steps ≤ 4 * (u.length + 1 + S) + 16 := by
          intro w hw
          have hwl : w.length ≤ u.length := Nat.le_trans (mem_unpackList_length_le hw) htbl
          simp only [evalProg, List.getD_cons_zero, List.getD_cons_succ]; omega
        have hfs := evalListFold_steps_le false _ _ (unpackList tbl) hstepEl
        simp only [evalProg] at hfs
        have hunp : (unpackList tbl).length ≤ u.length := Nat.le_trans (unpackList_length_le tbl) htbl
        have hmul1 : (unpackList tbl).length * (4 * (u.length + 1 + S) + 16) ≤
            (PolyBound.lin.mul ((PolyBound.lin.add (bR.comp (PolyBound.lin.mul (PolyBound.const 4)))).mul
              (PolyBound.const 4) |>.add (PolyBound.const 24))).eval u.length := by
          rw [← PolyBound.eval_mul]
          apply Nat.mul_le_mul (by simp only [PolyBound.eval_lin]; omega)
          have ha1 := PolyBound.lin.le_add (bR.comp (PolyBound.lin.mul (PolyBound.const 4))) u.length
          have ha2 := ((PolyBound.lin.add (bR.comp (PolyBound.lin.mul (PolyBound.const 4)))).mul
            (PolyBound.const 4)).le_add (PolyBound.const 24) u.length
          rw [← PolyBound.eval_mul] at ha2
          simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha1 ha2; omega
        have hbsub := (PolyBound.lin.mul ((PolyBound.lin.add
          (bR.comp (PolyBound.lin.mul (PolyBound.const 4)))).mul (PolyBound.const 4) |>.add
          (PolyBound.const 24))).le_add (PolyBound.lin.add (PolyBound.const 16)) u.length
        have hlin := PolyBound.lin.le_add (PolyBound.const 16) u.length
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at hlin
        dsimp only [bSub]; omega
  refine ⟨witBound, V_lang, ?_, fun x => ?_⟩
  · -- Prove `InP V_lang`
    refine ⟨verProg, verBound, fun O' u => ?_, fun _ => rfl⟩
    have hfree := (evalProg_oracleFree O' emptyOracle [] [] u verProg hverFree).2
    rw [hfree]
    set x' := fstWord u
    set y' := fstWord (sndWord u)
    set tbl := sndWord (sndWord u)
    have hx'l : x'.length ≤ u.length := fstWord_length_le u
    have hy'l : y'.length ≤ u.length := Nat.le_trans (fstWord_length_le _) (sndWord_length_le u)
    have htbll : tbl.length ≤ u.length := Nat.le_trans (sndWord_length_le _) (sndWord_length_le u)
    have hpairLen : (pairWord x' y').length ≤ (PolyBound.lin.mul (PolyBound.const 4)).eval u.length := by
      rw [pairWord_length, ← PolyBound.eval_mul]; simp only [PolyBound.eval_lin, PolyBound.eval_const]
      omega
    -- Bound `listAll` over `verifyEntry`:
    have hverStep : ∀ e ∈ unpackList tbl,
        (evalProg emptyOracle [] [e] u verifyEntry).steps ≤ bVentry.eval u.length := by
      intro e he
      have hel : e.length ≤ u.length := Nat.le_trans (mem_unpackList_length_le he) htbll
      have hpe : (pairWord (fstWord e) (sndWord (sndWord e))).length ≤
          (PolyBound.lin.mul (PolyBound.const 4)).eval u.length := by
        rw [pairWord_length, ← PolyBound.eval_mul]
        simp only [PolyBound.eval_lin, PolyBound.eval_const]
        have hf1 := fstWord_length_le e
        have hf2 := Nat.le_trans (sndWord_length_le _) (sndWord_length_le e); omega
      simp only [verifyEntry, evalProg, List.getD_cons_zero]
      split
      · have ⟨_, hs⟩ := evalProg_toClosedOracleFree emptyOracle []
          (pairWord (fstWord e) (sndWord (sndWord e))) pVp
        have hvp : (evalProg emptyOracle [] [] (pairWord (fstWord e) (sndWord (sndWord e))) pVp).steps ≤
            ((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length :=
          Nat.le_trans (hVpSteps emptyOracle _)
            (Nat.le_trans (bVp.left_le_add bVn _)
              (Nat.le_trans ((bVp.add bVn).mono hpe)
                ((bVp.add bVn).le_comp (PolyBound.lin.mul (PolyBound.const 4)) u.length)))
        have h1 := (((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).mul
          (PolyBound.const 4)).le_add (PolyBound.lin.mul (PolyBound.const 20)) u.length
        have h2 := ((((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).mul
          (PolyBound.const 4)).add (PolyBound.lin.mul (PolyBound.const 20))).le_add
          (PolyBound.const 30) u.length
        rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
        dsimp only [bVentry, pVpFree]; omega
      · have ⟨_, hs⟩ := evalProg_toClosedOracleFree emptyOracle []
          (pairWord (fstWord e) (sndWord (sndWord e))) pVn
        have hvn : (evalProg emptyOracle [] [] (pairWord (fstWord e) (sndWord (sndWord e))) pVn).steps ≤
            ((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length :=
          Nat.le_trans (hVnSteps emptyOracle _)
            (Nat.le_trans (bVp.right_le_add bVn _)
              (Nat.le_trans ((bVp.add bVn).mono hpe)
                ((bVp.add bVn).le_comp (PolyBound.lin.mul (PolyBound.const 4)) u.length)))
        have h1 := (((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).mul
          (PolyBound.const 4)).le_add (PolyBound.lin.mul (PolyBound.const 20)) u.length
        have h2 := ((((bVp.add bVn).comp (PolyBound.lin.mul (PolyBound.const 4))).mul
          (PolyBound.const 4)).add (PolyBound.lin.mul (PolyBound.const 20))).le_add
          (PolyBound.const 30) u.length
        rw [← PolyBound.eval_mul, ← PolyBound.eval_mul] at h1
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2
        dsimp only [bVentry, pVnFree]; omega
    have hlistSteps : (evalListFold true (fun w => evalProg emptyOracle [] [w] u verifyEntry)
        (unpackList tbl)).steps ≤ (PolyBound.lin.mul bVentry).eval u.length := by
      have hf := evalListFold_steps_le true _ _ (unpackList tbl) hverStep
      have hunp : (unpackList tbl).length ≤ u.length := Nat.le_trans (unpackList_length_le tbl) htbll
      rw [← PolyBound.eval_mul]
      exact Nat.le_trans hf (Nat.mul_le_mul_right _ (by simp only [PolyBound.eval_lin]; omega))
    -- Bound simulation (`checkQueriesProg` + `inlineOracleAt`):
    let O' : Oracle := fun q =>
      (unpackList tbl).any (fun e => decide (fstWord e = q) && wordToBool (fstWord (sndWord e)))
    let P : Word → Bool := fun q => (unpackList tbl).any (fun e => decide (fstWord e = q))
    let S := (bR.comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length
    have ⟨hsub, hchk⟩ := hSubCheck tbl u htbll
    have hRstep : (evalProg O' [] [] (pairWord x' y') pR).steps ≤ S :=
      Nat.le_trans (hRsteps O' _)
        (Nat.le_trans (bR.mono hpairLen) (bR.le_comp (PolyBound.lin.mul (PolyBound.const 4)) u.length))
    have ⟨_, hchkSteps⟩ := evalProg_checkQueriesProg O' P subAt checkAt tbl S (bSub.eval u.length)
      hsub hchk pR [] [] [] (pairWord x' y') hRstep
    have ⟨_, hinlSteps⟩ := evalProg_inlineOracleAt O' subAt tbl S (bSub.eval u.length)
      hsub pR [] [] [] (pairWord x' y') hRstep
    simp only [List.nil_append, List.length_nil] at hchkSteps hinlSteps
    have hsimSteps : (evalProg emptyOracle [tbl] [] (pairWord x' y')
          (checkQueriesProg subAt checkAt 0 pR)).steps +
        (evalProg emptyOracle [tbl] [] (pairWord x' y') (inlineOracleAt subAt 0 pR)).steps ≤
        bSim.eval u.length := by
      dsimp only [bSim]
      rw [← PolyBound.eval_mul, ← PolyBound.eval_mul, PolyBound.eval_const]
      have hle : S * (bSub.eval u.length + 2) ≤
          (bR.comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length *
            (bSub.add (PolyBound.const 2)).eval u.length :=
        Nat.mul_le_mul_left S (bSub.le_add (PolyBound.const 2) u.length)
      have hle1 : (evalProg O' [] [] (pairWord x' y') pR).steps * (bSub.eval u.length + 2) ≤
          S * (bSub.eval u.length + 2) := Nat.mul_le_mul_right _ hRstep
      have hle2 : 3 * (pR.astSize + 1) * (evalProg O' [] [] (pairWord x' y') pR).steps *
            (bSub.eval u.length + 2) ≤
          3 * (pR.astSize + 1) * (S * (bSub.eval u.length + 2)) := by
        have := Nat.mul_le_mul_left (3 * (pR.astSize + 1)) hle1; linarith
      nlinarith
    simp only [verProg, evalProg]
    have hsimSteps' : (evalProg emptyOracle [sndWord (sndWord u)] []
          (pairWord (fstWord u) (fstWord (sndWord u)))
          (checkQueriesProg subAt checkAt 0 pR)).steps +
        (evalProg emptyOracle [sndWord (sndWord u)] []
          (pairWord (fstWord u) (fstWord (sndWord u)))
          (inlineOracleAt subAt 0 pR)).steps ≤ bSim.eval u.length := hsimSteps
    have hlistSteps' : (evalListFold true (fun w => evalProg emptyOracle [] [w] u verifyEntry)
        (unpackList (sndWord (sndWord u)))).steps ≤ (PolyBound.lin.mul bVentry).eval u.length :=
      hlistSteps
    have ha1 := (PolyBound.lin.mul bVentry).le_add bSim u.length
    have ha2 := ((PolyBound.lin.mul bVentry).add bSim).le_add (PolyBound.lin.mul (PolyBound.const 20)) u.length
    have ha3 := (((PolyBound.lin.mul bVentry).add bSim).add (PolyBound.lin.mul (PolyBound.const 20))).le_add
      (PolyBound.const 40) u.length
    rw [← PolyBound.eval_mul] at ha2
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at ha2 ha3
    dsimp only [verBound]; omega
  · -- Prove exact equivalence `L x = true ↔ ∃ W, |W| ≤ witBound(|x|) ∧ V_lang (pairWord x W) = true`
    rw [hLeq x]
    constructor
    · rintro ⟨y, hy, hRy⟩
      set qs := (evalProg A [] [] (pairWord x y) pR).queries
      have hxyLen : (pairWord x y).length ≤
          ((PolyBound.lin.mul (PolyBound.const 2)).add py |>.add (PolyBound.const 2)).eval x.length := by
        rw [pairWord_length]
        have h1 := (PolyBound.lin.mul (PolyBound.const 2)).le_add py x.length
        have h2 := ((PolyBound.lin.mul (PolyBound.const 2)).add py).le_add (PolyBound.const 2) x.length
        rw [← PolyBound.eval_mul] at h1
        simp only [PolyBound.eval_lin, PolyBound.eval_const] at h1 h2; omega
      have hSxy : (evalProg A [] [] (pairWord x y) pR).steps ≤ S_poly.eval x.length :=
        Nat.le_trans (hRsteps A _)
          (Nat.le_trans (bR.mono hxyLen) (bR.le_comp _ x.length))
      have hqWit : ∀ q : Word, ∃ w : Word,
          (if A q = true then w.length ≤ pPos.eval q.length ∧ Vpos (pairWord q w) = true
           else w.length ≤ pNeg.eval q.length ∧ Vneg (pairWord q w) = true) := by
        intro q
        cases hAq : A q with
        | true =>
          obtain ⟨w, hw, hv⟩ := (hPosEq q).mp hAq
          exact ⟨w, by simp [hw, hv]⟩
        | false =>
          have hcomp : compLang A q = true := by simp [compLang, hAq]
          obtain ⟨w, hw, hv⟩ := (hNegEq q).mp hcomp
          exact ⟨w, by simp [hw, hv]⟩
      let mkEntry : Word → Word := fun q => pair3 q [A q] (Classical.choose (hqWit q))
      let tbl : Word := packList (qs.map mkEntry)
      have hEntryLen : ∀ e ∈ qs.map mkEntry, e.length ≤ E_poly.eval x.length := by
        intro e he
        rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
        have hql : q.length ≤ S_poly.eval x.length :=
          Nat.le_trans (evalProg_query_length_le_steps A [] [] (pairWord x y) pR hq) hSxy
        have hspec := Classical.choose_spec (hqWit q)
        set cw := Classical.choose (hqWit q)
        have hwl : cw.length ≤ W_poly.eval x.length := by
          rcases Bool.eq_false_or_eq_true (A q) with hAq | hAq
          · simp only [hAq, ↓reduceIte] at hspec
            exact Nat.le_trans hspec.1 (Nat.le_trans (pPos.left_le_add pNeg q.length)
              (Nat.le_trans ((pPos.add pNeg).mono hql) ((pPos.add pNeg).le_comp S_poly x.length)))
          · simp only [hAq, Bool.false_eq_true, ↓reduceIte] at hspec
            exact Nat.le_trans hspec.1 (Nat.le_trans (pPos.right_le_add pNeg q.length)
              (Nat.le_trans ((pPos.add pNeg).mono hql) ((pPos.add pNeg).le_comp S_poly x.length)))
        have hwl' : (Classical.choose (hqWit q)).length ≤ W_poly.eval x.length := hwl
        simp only [mkEntry, pair3, pairWord_length, List.length_singleton]
        have h1 := (S_poly.mul (PolyBound.const 2)).le_add W_poly x.length
        have h2 := ((S_poly.mul (PolyBound.const 2)).add W_poly).le_add (PolyBound.const 8) x.length
        rw [← PolyBound.eval_mul] at h1
        simp only [PolyBound.eval_const] at h1 h2
        dsimp only [E_poly]; omega
      have htblLen : tbl.length ≤ T_poly.eval x.length := by
        have hp := packList_length_le (E_poly.eval x.length) (qs.map mkEntry) hEntryLen
        have hqlen : (qs.map mkEntry).length ≤ S_poly.eval x.length := by
          rw [List.length_map]
          exact Nat.le_trans (evalProg_queries_length_le_steps A [] [] (pairWord x y) pR) hSxy
        dsimp only [T_poly]; rw [← PolyBound.eval_mul]
        refine Nat.le_trans hp (Nat.mul_le_mul hqlen ?_)
        have h1 := (E_poly.mul (PolyBound.const 2)).le_add (PolyBound.const 2) x.length
        rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1; omega
      have hWlen : (pairWord y tbl).length ≤ witBound.eval x.length := by
        rw [pairWord_length]
        have h1 := (py.mul (PolyBound.const 2)).le_add T_poly x.length
        have h2 := ((py.mul (PolyBound.const 2)).add T_poly).le_add (PolyBound.const 2) x.length
        rw [← PolyBound.eval_mul] at h1; simp only [PolyBound.eval_const] at h1 h2
        dsimp only [witBound]; omega
      refine ⟨pairWord y tbl, hWlen, ?_⟩
      -- Show `V_lang (pairWord x (pairWord y tbl)) = true`
      set u := pairWord x (pairWord y tbl)
      have htbll : tbl.length ≤ u.length := by
        simp only [u, pairWord_length]; omega
      have hpairLen : (pairWord x y).length ≤ (PolyBound.lin.mul (PolyBound.const 4)).eval u.length := by
        simp only [u, pairWord_length, ← PolyBound.eval_mul, PolyBound.eval_lin, PolyBound.eval_const]
        omega
      let O' : Oracle := fun q =>
        (unpackList tbl).any (fun e => decide (fstWord e = q) && wordToBool (fstWord (sndWord e)))
      let P : Word → Bool := fun q => (unpackList tbl).any (fun e => decide (fstWord e = q))
      have hO'ag : ∀ q ∈ qs, O' q = A q ∧ P q = true := by
        intro q hq
        have hmem : mkEntry q ∈ unpackList tbl := by
          simp only [tbl, unpackList_packList]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
        constructor
        · apply Bool.eq_iff_iff.mpr
          simp only [O', List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨e, he, hfe, hbe⟩
            simp only [tbl, unpackList_packList, List.mem_map] at he
            rcases he with ⟨q', _, rfl⟩
            simp only [mkEntry, pair3, fstWord_pairWord, sndWord_pairWord,
              wordToBool_singleton] at hfe hbe
            rw [← hfe, hbe]
          · intro hAq
            exact ⟨mkEntry q, hmem, by simp [mkEntry, pair3, hAq]⟩
        · simp only [P, List.any_eq_true, decide_eq_true_eq]
          exact ⟨mkEntry q, hmem, by simp [mkEntry, pair3]⟩
      have hcongr : evalProg A [] [] (pairWord x y) pR = evalProg O' [] [] (pairWord x y) pR :=
        evalProg_oracle_congr A O' [] [] (pairWord x y) pR (fun q hq => (hO'ag q hq).1.symm)
      let S := (bR.comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length
      have ⟨hsub, hchk⟩ := hSubCheck tbl u htbll
      have hRstep : (evalProg O' [] [] (pairWord x y) pR).steps ≤ S :=
        Nat.le_trans (hRsteps O' _)
          (Nat.le_trans (bR.mono hpairLen) (bR.le_comp (PolyBound.lin.mul (PolyBound.const 4)) u.length))
      have ⟨hchkIff, _⟩ := evalProg_checkQueriesProg O' P subAt checkAt tbl S (bSub.eval u.length)
        hsub hchk pR [] [] [] (pairWord x y) hRstep
      have ⟨hinlVal, _⟩ := evalProg_inlineOracleAt O' subAt tbl S (bSub.eval u.length)
        hsub pR [] [] [] (pairWord x y) hRstep
      simp only [List.nil_append, List.length_nil] at hchkIff hinlVal
      have hchkTrue : wordToBool (evalProg emptyOracle [tbl] [] (pairWord x y)
          (checkQueriesProg subAt checkAt 0 pR)).val = true :=
        hchkIff.mpr fun q hq => (hO'ag q (by dsimp only [qs]; rwa [hcongr])).2
      have hinlTrue : wordToBool (evalProg emptyOracle [tbl] [] (pairWord x y)
          (inlineOracleAt subAt 0 pR)).val = true := by
        rw [hinlVal, ← hcongr, hRdec, hRy]
      have hlistTrue : wordToBool (evalListFold true
          (fun w => evalProg emptyOracle [] [w] u verifyEntry) (unpackList tbl)).val = true := by
        rw [evalListFold_true_iff]
        intro e he
        simp only [tbl, unpackList_packList, List.mem_map] at he
        rcases he with ⟨q, _, rfl⟩
        have hspec := Classical.choose_spec (hqWit q)
        simp only [verifyEntry, evalProg, List.getD_cons_zero, mkEntry, pair3,
          fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
        rcases Bool.eq_false_or_eq_true (A q) with hAq | hAq
        · simp only [hAq, ↓reduceIte] at hspec ⊢
          rw [(evalProg_toClosedOracleFree emptyOracle [] _ pVp).1, hVpDec]
          simp [hspec.1, hspec.2]
        · simp only [hAq, Bool.false_eq_true, ↓reduceIte] at hspec ⊢
          rw [(evalProg_toClosedOracleFree emptyOracle [] _ pVn).1, hVnDec]
          simp [hspec.1, hspec.2]
      simp only [V_lang, verProg, evalProg, u, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hy, hlistTrue, hchkTrue, hinlTrue⟩
    · -- Soundness: `V_lang (pairWord x W) = true → ∃ y ≤ py(|x|), R (pairWord x y) = true`
      rintro ⟨W, _, hV⟩
      set u := pairWord x W
      set y := fstWord W
      set tbl := sndWord W
      have htbll : tbl.length ≤ u.length :=
        Nat.le_trans (sndWord_length_le W) (by simp only [u, pairWord_length]; omega)
      have hpairLen : (pairWord x y).length ≤ (PolyBound.lin.mul (PolyBound.const 4)).eval u.length := by
        have hyl : y.length ≤ W.length := fstWord_length_le W
        simp only [u, pairWord_length, ← PolyBound.eval_mul, PolyBound.eval_lin, PolyBound.eval_const]
        omega
      simp only [V_lang, verProg, evalProg, u, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq] at hV
      rcases hV with ⟨hy, hlistTrue, hchkTrue, hinlTrue⟩
      rw [evalListFold_true_iff] at hlistTrue
      -- Every entry `e ∈ unpackList tbl` certifies `wordToBool (fstWord (sndWord e)) = A (fstWord e)`
      have hEntrySound : ∀ e ∈ unpackList tbl,
          wordToBool (fstWord (sndWord e)) = A (fstWord e) := by
        intro e he
        have hve := hlistTrue e he
        simp only [verifyEntry, evalProg, List.getD_cons_zero] at hve
        split at hve
        · next hb =>
          simp only [wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq] at hve
          rw [(evalProg_toClosedOracleFree emptyOracle [] _ pVp).1, hVpDec] at hve
          have hAeq : A (fstWord e) = true := (hPosEq _).mpr ⟨sndWord (sndWord e), hve.1, hve.2⟩
          rw [hb, hAeq]
        · next hb =>
          have hbF : wordToBool (fstWord (sndWord e)) = false := by
            cases h : wordToBool (fstWord (sndWord e)) <;> simp_all
          simp only [wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq] at hve
          rw [(evalProg_toClosedOracleFree emptyOracle [] _ pVn).1, hVnDec] at hve
          have hCeq : compLang A (fstWord e) = true := (hNegEq _).mpr ⟨sndWord (sndWord e), hve.1, hve.2⟩
          simp only [compLang, Bool.not_eq_true'] at hCeq
          rw [hbF, hCeq]
      let O' : Oracle := fun q =>
        (unpackList tbl).any (fun e => decide (fstWord e = q) && wordToBool (fstWord (sndWord e)))
      let P : Word → Bool := fun q => (unpackList tbl).any (fun e => decide (fstWord e = q))
      have hPAg : ∀ q : Word, P q = true → O' q = A q := by
        intro q hPq
        simp only [P, List.any_eq_true, decide_eq_true_eq] at hPq
        obtain ⟨e₀, he₀, hfq₀⟩ := hPq
        apply Bool.eq_iff_iff.mpr
        simp only [O', List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨e, he, hfq, hbe⟩
          have hs := hEntrySound e he; rw [hfq, hbe] at hs; exact hs.symm
        · intro hAq
          have hs := hEntrySound e₀ he₀; rw [hfq₀, hAq] at hs
          exact ⟨e₀, he₀, hfq₀, hs⟩
      let S := (bR.comp (PolyBound.lin.mul (PolyBound.const 4))).eval u.length
      have ⟨hsub, hchk⟩ := hSubCheck tbl u htbll
      have hRstep : (evalProg O' [] [] (pairWord x y) pR).steps ≤ S :=
        Nat.le_trans (hRsteps O' _)
          (Nat.le_trans (bR.mono hpairLen) (bR.le_comp (PolyBound.lin.mul (PolyBound.const 4)) u.length))
      have ⟨hchkIff, _⟩ := evalProg_checkQueriesProg O' P subAt checkAt tbl S (bSub.eval u.length)
        hsub hchk pR [] [] [] (pairWord x y) hRstep
      have ⟨hinlVal, _⟩ := evalProg_inlineOracleAt O' subAt tbl S (bSub.eval u.length)
        hsub pR [] [] [] (pairWord x y) hRstep
      simp only [List.nil_append, List.length_nil] at hchkIff hinlVal
      have hAllP := hchkIff.mp hchkTrue
      have hcongr : evalProg O' [] [] (pairWord x y) pR = evalProg A [] [] (pairWord x y) pR :=
        evalProg_oracle_congr O' A [] [] (pairWord x y) pR (fun q hq => hPAg q (hAllP q hq))
      rw [hinlVal, hcongr, hRdec] at hinlTrue
      exact ⟨y, hy, hinlTrue⟩

/-- If `A ∈ H_0` (i.e., `NP ⊆ P^A`), then `Σ_{k+1}^P ⊆ Σ_k^{P, A}` for every `k : Nat`. -/
theorem inSigmaP_succ_empty_to_inHigh_zero {A : Lang} (hH0 : InHigh 0 A) :
    ∀ (k : Nat) (L : Lang), InSigmaP (k + 1) emptyOracle L → InSigmaP k A L
  | 0, _, hL => hH0.2 _ hL
  | k + 1, _, ⟨p, R, hR, heq⟩ =>
    ⟨p, R, inSigmaP_succ_empty_to_inHigh_zero hH0 k (compLang R) hR, heq⟩

/-- **Low-High Collapse Theorem (`inHigh_zero_inLow_implies_ph_collapse`):**
If `A ∈ L_k ∩ H_0`, then the entire polynomial hierarchy collapses to `Σ_k^P = Π_k^P`:
`Σ_{k+1}^P = Σ_k^P = Π_k^P = PH`. -/
theorem inHigh_zero_inLow_implies_ph_collapse {k : Nat} {A : Lang}
    (hLow : InLow k A) (hHigh : InHigh 0 A) :
    (∀ L : Lang, InSigmaP (k + 1) emptyOracle L → InSigmaP k emptyOracle L) ∧
    (∀ L : Lang, InPiP k emptyOracle L → InSigmaP k emptyOracle L) ∧
    (∀ L : Lang, InPH emptyOracle L → InSigmaP k emptyOracle L) := by
  have hstep : ∀ L : Lang, InSigmaP (k + 1) emptyOracle L → InSigmaP k emptyOracle L :=
    fun L hL => hLow.2 L (inSigmaP_succ_empty_to_inHigh_zero hHigh k L hL)
  have hpi : ∀ L : Lang, InPiP k emptyOracle L → InSigmaP k emptyOracle L :=
    fun L hL => hstep L (inPiP_subset_inSigmaP_succ hL)
  have hadd : ∀ (j : Nat) (L : Lang), InSigmaP (k + j) emptyOracle L → InSigmaP k emptyOracle L := by
    intro j
    induction j with
    | zero => exact fun _ h => h
    | succ j ih =>
      intro L hL
      have hLowJ : InLow (k + j) A := inLow_mono_le (Nat.le_add_right k j) hLow
      have hdown : InSigmaP (k + j) emptyOracle L :=
        hLowJ.2 L (inSigmaP_succ_empty_to_inHigh_zero hHigh (k + j) L hL)
      exact ih L hdown
  refine ⟨hstep, hpi, fun L ⟨m, hm⟩ => ?_⟩
  by_cases hle : m ≤ k
  · exact inSigmaP_mono_le hle hm
  · have hm' : k + (m - k) = m := by omega
    exact hadd (m - k) L (hm'.symm ▸ hm)

/-- Every `NP`-complete language belongs to `H_0`. -/
theorem np_complete_implies_inHigh_zero {S : Lang} (hComp : IsNPComplete S) : InHigh 0 S := by
  refine ⟨hComp.1, fun L hL => ?_⟩
  have hLnp : InNP L := (inSigmaP_one_iff_inNP L).mp hL
  exact inPOracle_of_manyOne (hComp.2 L hLnp) (oracle_inPOracle S)

/-- **`NP`-Complete Lowness Collapse (`np_complete_inLow_implies_ph_collapse`):**
If an `NP`-complete language `S` (such as `SAT`) lies in `L_k`, then
`Σ_{k+1}^P = Σ_k^P = Π_k^P = PH`. -/
theorem np_complete_inLow_implies_ph_collapse {k : Nat} {S : Lang}
    (hComp : IsNPComplete S) (hLow : InLow k S) :
    (∀ L : Lang, InSigmaP (k + 1) emptyOracle L → InSigmaP k emptyOracle L) ∧
    (∀ L : Lang, InPiP k emptyOracle L → InSigmaP k emptyOracle L) ∧
    (∀ L : Lang, InPH emptyOracle L → InSigmaP k emptyOracle L) :=
  inHigh_zero_inLow_implies_ph_collapse hLow (np_complete_implies_inHigh_zero hComp)

end PNP.KS85
