import PNP.UniformSATRefuter
import PNP.WindowCollapseAndMetaComplexity
import PNP.TFNPUniversalQ4
import PNP.LJPropositional
import Foundation.Propositional.Heyting.Semantics

/-!
# Heyting-Algebra Refutation Lattice of Search Problems

This module formalizes the Heyting-algebra structure of polynomial-time search-problem
reducibility and refutations from Shalev Ben-David & M. H. Ebtehaj (`arXiv:2611.25046`,
*"The Metacomplexity Structure of Search Problems"*, Nov 18, 2026), and connects it to
`PNP.UniformSATRefuter` (`gstRefuterCandidates`, `hasLocalDefect`),
`PNP.TFNPUniversalQ4`, `PNP.LJPropositional`, and `PNP.StandardRoot.Heyting`:

1. **Heyting-Algebra Structure of Search-Problem Reducibility & Refutations:**
   - Formalizes `SearchProblem`, `TotalSearchProblem`, `VerifiableSearchProblem`, and
     an explicit step-counted functional `WordExpr` model (`PolyTimeFn`, `InFP`,
     `PolyReduces`).
   - Formalizes the Ben-David–Ebtehaj reducibility polarity (`R ≤ S` meaning `R`
     reduces to `S`): `botSearch` (`∈ FP`), `topSearch` (unsolvable / empty witness
     relation), `searchMeet S T` ("solve `S x` OR solve `T y`"), `searchJoin S T`
     (disjoint sum), degree-indexed refutation arrow `searchImplDeg d S T`
     (`Refute_d(S → T)`), `searchNegDeg d S` (`Refute_d(S)`), and the ideal
     completion `SearchIdeal` with a choice-free `HeytingAlgebra SearchIdeal` instance.
   - Proves the lattice laws, `verifiable_searchMeet_le_iff_exists_searchImplDeg`,
     `searchMeet_le_iff_le_searchImpl` on `SearchIdeal`, and
     `reduces_to_both_and_refute_implies_fp` (`x ∧ ¬x = ⊥` → `R ∈ FP`).
2. **Prime-Ideal `(FP/poly)_{io}` Dichotomy & `UniformSATRefuter` / `TFNP` Bridge:**
   - Proves the constructive matrix-halving covering lemma (`matrix_halving_cover`),
     the explicit finite-window dichotomy
     (`constructive_search_or_refute_window_dichotomy`), and the Ben-David–Ebtehaj
     `(FP/poly)_{io}` dichotomy (`search_or_refute_in_fp_poly_io`).
   - Instantiates `satSearchProblem` (`satRefute_embeds_gst_refuter`, connecting
     to `gstRefuterCandidates` and `not_inP_iff_uniform_self_reduction_refuter`) and
     `tfnpZeroUnarySearchProblem` / `switchedPPPSearchProblem` (`TFNPUniversalQ4`
     `vCodePPP`, `switchedOracleNat`, `TFNP_Q4`).
3. **Intuitionistic Logic `LJPropositional` Bridge & Classical `LEM` / Peirce Failure:**
   - Defines `evalIPCOnSearch` / `evalIPCOnIdeal` and proves `ipc_sound_on_search_lattice`
     (bridging `FFL.Propositional.Hilbert.Int`, `PNP.LJPropositional`, and
     `PNP.StandardRoot.Heyting`).
   - Constructs an explicit super-exponentially sparse diagonal search problem `diagSearch`
     (explicit computable relation, zero custom axioms), proving `diagSearch ∉ FP` and
     `Refute_d(diagSearch) ∉ FP`, `lem_fails_on_search_lattice`, and
     `peirce_fails_on_search_lattice`.
   - Bundles all three parts in the final synthesis theorem.

Scope note: Standard open complexity conjectures (`P ≠ NP`, `NP ≠ coNP`, `TFNP ≠ FP`)
remain completely open; no unresolved separation is claimed or assumed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.HeytingRefutationLattice

open PNP.SATCertificate
open PNP.UniformSATRefuter
open PNP.WindowCollapseAndMetaComplexity

/-- Finite binary word type (`List Bool`) used across the search-problem and `WordExpr` formalization. -/
abbrev Word := List Bool

/-! ## Section 1: Self-Delimiting Word Pairing, Binary Nat Coding, & `WordExpr` Model -/

/-- Self-delimiting pairing `(x, y) ↦ unary |x| ++ x ++ y`. -/
def pairWord (x y : Word) : Word :=
  SATCertificate.unary x.length ++ x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match SATCertificate.parseUnary z with
  | none => none
  | some (n, rest) =>
      if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Exact bit-length of `pairWord x y`: `2 * x.length + y.length + 1`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp only [pairWord, List.length_append, SATCertificate.unary_length]
  omega

private theorem pairWord_isEmpty_false (x y : Word) : (pairWord x y).isEmpty = false := by
  have hpos : 0 < (pairWord x y).length := by rw [pairWord_length]; omega
  cases hp : pairWord x y with
  | nil => rw [hp] at hpos; cases hpos
  | cons _ _ => rfl

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  simp only [unpairWord, pairWord, List.append_assoc, SATCertificate.parseUnary_append,
    List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left]

/-- `pairWord` is injective in both components. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} :
    pairWord x₁ y₁ = pairWord x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hu := congrArg unpairWord h
    simpa only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] using hu
  · rintro ⟨rfl, rfl⟩; rfl

/-- Total first projection of `unpairWord z`, defaulting to `[]` on malformed inputs. -/
def fstWord (z : Word) : Word :=
  ((unpairWord z).getD ([], [])).1

/-- Total second projection of `unpairWord z`, defaulting to `[]` on malformed inputs. -/
def sndWord (z : Word) : Word :=
  ((unpairWord z).getD ([], [])).2

/-- `fstWord (pairWord x y) = x`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp only [fstWord, unpairWord_pairWord, Option.getD_some]

/-- `sndWord (pairWord x y) = y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp only [sndWord, unpairWord_pairWord, Option.getD_some]

/-- Extracting `fstWord z` never increases word length. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  unfold fstWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · simp only [Option.getD_none, List.length_nil, Nat.zero_le]
  · have hz := SATCertificate.parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [Option.getD_some, List.length_take]
      have hrl : rest.length ≤ z.length := by
        rw [hz, List.length_append, SATCertificate.unary_length]; omega
      omega
    · simp only [Option.getD_none, List.length_nil, Nat.zero_le]

/-- Extracting `sndWord z` never increases word length. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  unfold sndWord unpairWord
  rcases hp : SATCertificate.parseUnary z with _ | ⟨n, rest⟩
  · simp only [Option.getD_none, List.length_nil, Nat.zero_le]
  · have hz := SATCertificate.parseUnary_sound hp
    dsimp only
    split_ifs with hle
    · simp only [Option.getD_some, List.length_drop]
      have hrl : rest.length ≤ z.length := by
        rw [hz, List.length_append, SATCertificate.unary_length]; omega
      omega
    · simp only [Option.getD_none, List.length_nil, Nat.zero_le]

/-- Tagged disjoint-sum encoding into `Word`. -/
def tagLeft (x : Word) : Word := false :: x
/-- Right injection (`true :: y`) of the tagged disjoint-sum encoding into `Word`. -/
def tagRight (y : Word) : Word := true :: y

/-- `tagLeft x` has length `x.length + 1`. -/
@[simp] theorem tagLeft_length (x : Word) : (tagLeft x).length = x.length + 1 := rfl
/-- `tagRight y` has length `y.length + 1`. -/
@[simp] theorem tagRight_length (y : Word) : (tagRight y).length = y.length + 1 := rfl

/-- Decode binary LSB-first bit list to `Nat`, matching `WindowCollapseAndMetaComplexity.natToBits`. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Little-endian `bitsToNat` is a left inverse to `natToBits`. -/
theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp only [natToBits]; rfl
      | succ m =>
          have ih' := ih ((m + 1) / 2) (by omega)
          rw [natToBits, bitsToNat, ih']
          by_cases hm : (m + 1) % 2 = 1
          · simp only [hm, decide_true, ↓reduceIte]; omega
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

/-- Explicit step-counted functional `Word → Word` language with lexical bindings,
bounded bit iteration, universal bounded self-simulation, and step-counted `BinaryMachine`
and zero-oracle `OracleRAM` execution. -/
inductive WordExpr where
  | var (idx : Nat)
  | const (w : Word)
  | consBit (b : Bool) (e : WordExpr)
  | headBit (e : WordExpr)
  | tailW (e : WordExpr)
  | isNil (e : WordExpr)
  | eqWord (e₁ e₂ : WordExpr)
  | ite (c t f : WordExpr)
  | letE (v body : WordExpr)
  | appendE (e₁ e₂ : WordExpr)
  | pairE (e₁ e₂ : WordExpr)
  | fstE (e : WordExpr)
  | sndE (e : WordExpr)
  | binLenE (e : WordExpr)
  | loopBits (xs init step : WordExpr)
  | callBounded (codeE argE budgetE : WordExpr)
  | simBinary (progE argE budgetE : WordExpr)
  | simZeroRAM (progE argE budgetE : WordExpr)
  deriving DecidableEq

/-- Self-delimiting binary serialization of `WordExpr`. -/
def encodeExpr : WordExpr → Word
  | .var idx => [false, false, false, false] ++ SATCertificate.unary idx
  | .const w => [false, false, false, true] ++ SATCertificate.unary w.length ++ w
  | .consBit b e => [false, false, true, false, b] ++ encodeExpr e
  | .headBit e => [false, false, true, true] ++ encodeExpr e
  | .tailW e => [false, true, false, false] ++ encodeExpr e
  | .isNil e => [false, true, false, true] ++ encodeExpr e
  | .eqWord e₁ e₂ => [false, true, true, false] ++ encodeExpr e₁ ++ encodeExpr e₂
  | .ite c t f => [false, true, true, true] ++ encodeExpr c ++ encodeExpr t ++ encodeExpr f
  | .letE v body => [true, false, false, false] ++ encodeExpr v ++ encodeExpr body
  | .appendE e₁ e₂ => [true, false, false, true] ++ encodeExpr e₁ ++ encodeExpr e₂
  | .pairE e₁ e₂ => [true, false, true, false] ++ encodeExpr e₁ ++ encodeExpr e₂
  | .fstE e => [true, false, true, true] ++ encodeExpr e
  | .sndE e => [true, true, false, false] ++ encodeExpr e
  | .binLenE e => [true, true, false, true] ++ encodeExpr e
  | .loopBits xs init step =>
      [true, true, true, false] ++ encodeExpr xs ++ encodeExpr init ++ encodeExpr step
  | .callBounded c a b =>
      [true, true, true, true, false] ++ encodeExpr c ++ encodeExpr a ++ encodeExpr b
  | .simBinary p a b =>
      [true, true, true, true, true, false] ++ encodeExpr p ++ encodeExpr a ++ encodeExpr b
  | .simZeroRAM p a b =>
      [true, true, true, true, true, true] ++ encodeExpr p ++ encodeExpr a ++ encodeExpr b

/-- Inverse of `encodeExpr` with explicit structural recursion fuel. -/
def decodeExprAux : Nat → Word → Option (WordExpr × Word)
  | 0, _ => none
  | _ + 1, false :: false :: false :: false :: rest =>
      (SATCertificate.parseUnary rest).map fun p => (.var p.1, p.2)
  | _ + 1, false :: false :: false :: true :: rest => do
      let (len, tail) ← SATCertificate.parseUnary rest
      if len ≤ tail.length then some (.const (tail.take len), tail.drop len) else none
  | fuel + 1, false :: false :: true :: false :: b :: rest =>
      (decodeExprAux fuel rest).map fun p => (.consBit b p.1, p.2)
  | fuel + 1, false :: false :: true :: true :: rest =>
      (decodeExprAux fuel rest).map fun p => (.headBit p.1, p.2)
  | fuel + 1, false :: true :: false :: false :: rest =>
      (decodeExprAux fuel rest).map fun p => (.tailW p.1, p.2)
  | fuel + 1, false :: true :: false :: true :: rest =>
      (decodeExprAux fuel rest).map fun p => (.isNil p.1, p.2)
  | fuel + 1, false :: true :: true :: false :: rest => do
      let (e₁, r₁) ← decodeExprAux fuel rest
      let (e₂, r₂) ← decodeExprAux fuel r₁
      pure (.eqWord e₁ e₂, r₂)
  | fuel + 1, false :: true :: true :: true :: rest => do
      let (c, r₁) ← decodeExprAux fuel rest
      let (t, r₂) ← decodeExprAux fuel r₁
      let (f, r₃) ← decodeExprAux fuel r₂
      pure (.ite c t f, r₃)
  | fuel + 1, true :: false :: false :: false :: rest => do
      let (v, r₁) ← decodeExprAux fuel rest
      let (b, r₂) ← decodeExprAux fuel r₁
      pure (.letE v b, r₂)
  | fuel + 1, true :: false :: false :: true :: rest => do
      let (e₁, r₁) ← decodeExprAux fuel rest
      let (e₂, r₂) ← decodeExprAux fuel r₁
      pure (.appendE e₁ e₂, r₂)
  | fuel + 1, true :: false :: true :: false :: rest => do
      let (e₁, r₁) ← decodeExprAux fuel rest
      let (e₂, r₂) ← decodeExprAux fuel r₁
      pure (.pairE e₁ e₂, r₂)
  | fuel + 1, true :: false :: true :: true :: rest =>
      (decodeExprAux fuel rest).map fun p => (.fstE p.1, p.2)
  | fuel + 1, true :: true :: false :: false :: rest =>
      (decodeExprAux fuel rest).map fun p => (.sndE p.1, p.2)
  | fuel + 1, true :: true :: false :: true :: rest =>
      (decodeExprAux fuel rest).map fun p => (.binLenE p.1, p.2)
  | fuel + 1, true :: true :: true :: false :: rest => do
      let (xs, r₁) ← decodeExprAux fuel rest
      let (init, r₂) ← decodeExprAux fuel r₁
      let (step, r₃) ← decodeExprAux fuel r₂
      pure (.loopBits xs init step, r₃)
  | fuel + 1, true :: true :: true :: true :: false :: rest => do
      let (c, r₁) ← decodeExprAux fuel rest
      let (a, r₂) ← decodeExprAux fuel r₁
      let (b, r₃) ← decodeExprAux fuel r₂
      pure (.callBounded c a b, r₃)
  | fuel + 1, true :: true :: true :: true :: true :: false :: rest => do
      let (p, r₁) ← decodeExprAux fuel rest
      let (a, r₂) ← decodeExprAux fuel r₁
      let (b, r₃) ← decodeExprAux fuel r₂
      pure (.simBinary p a b, r₃)
  | fuel + 1, true :: true :: true :: true :: true :: true :: rest => do
      let (p, r₁) ← decodeExprAux fuel rest
      let (a, r₂) ← decodeExprAux fuel r₁
      let (b, r₃) ← decodeExprAux fuel r₂
      pure (.simZeroRAM p a b, r₃)
  | _ + 1, _ => none

/-- Total decoder for prefix-free `WordExpr` encodings, returning `some e` iff the entire input parses with no trailing bits. -/
def decodeExpr (xs : Word) : Option WordExpr :=
  match decodeExprAux (xs.length + 1) xs with
  | some (e, []) => some e
  | _ => none

private theorem encodeExpr_length_pos (e : WordExpr) : 1 ≤ (encodeExpr e).length := by
  cases e <;> simp only [encodeExpr, List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem le_of_pref_1 {k a f : Nat} (hk : 1 ≤ k) (h : k + a ≤ f + 1) : a ≤ f := by omega
private theorem le_of_pref4_2 {a b f : Nat} (h : 4 + a + b ≤ f + 1) : a ≤ f ∧ b ≤ f := by omega
private theorem le_of_pref_3 {k a b c f : Nat} (hk : 1 ≤ k) (h : k + a + b + c ≤ f + 1) :
    a ≤ f ∧ b ≤ f ∧ c ≤ f := by omega

private theorem decode_bin_step {fuel : Nat} {e₁ e₂ : WordExpr} {rest : Word}
    (h1 : decodeExprAux fuel (encodeExpr e₁ ++ (encodeExpr e₂ ++ rest)) = some (e₁, encodeExpr e₂ ++ rest))
    (h2 : decodeExprAux fuel (encodeExpr e₂ ++ rest) = some (e₂, rest))
    (C : WordExpr → WordExpr → WordExpr) :
    (do let p₁ ← decodeExprAux fuel (encodeExpr e₁ ++ encodeExpr e₂ ++ rest)
        let p₂ ← decodeExprAux fuel p₁.2
        pure (C p₁.1 p₂.1, p₂.2)) = some (C e₁ e₂, rest) := by
  rw [List.append_assoc, h1]; dsimp only [bind, Option.bind]; rw [h2]; rfl

private theorem decode_tern_step {fuel : Nat} {e₁ e₂ e₃ : WordExpr} {rest : Word}
    (h1 : decodeExprAux fuel (encodeExpr e₁ ++ (encodeExpr e₂ ++ (encodeExpr e₃ ++ rest))) =
      some (e₁, encodeExpr e₂ ++ (encodeExpr e₃ ++ rest)))
    (h2 : decodeExprAux fuel (encodeExpr e₂ ++ (encodeExpr e₃ ++ rest)) = some (e₂, encodeExpr e₃ ++ rest))
    (h3 : decodeExprAux fuel (encodeExpr e₃ ++ rest) = some (e₃, rest))
    (C : WordExpr → WordExpr → WordExpr → WordExpr) :
    (do let p₁ ← decodeExprAux fuel (encodeExpr e₁ ++ encodeExpr e₂ ++ encodeExpr e₃ ++ rest)
        let p₂ ← decodeExprAux fuel p₁.2
        let p₃ ← decodeExprAux fuel p₂.2
        pure (C p₁.1 p₂.1 p₃.1, p₃.2)) = some (C e₁ e₂ e₃, rest) := by
  rw [List.append_assoc, List.append_assoc, h1]; dsimp only [bind, Option.bind]
  rw [h2]; dsimp only [bind, Option.bind]; rw [h3]; rfl

private theorem decodeExprAux_encodeExpr_aux :
    ∀ (e : WordExpr) (fuel : Nat) (rest : Word), (encodeExpr e).length ≤ fuel →
      decodeExprAux fuel (encodeExpr e ++ rest) = some (e, rest)
  | e, 0, _, hf => absurd hf (Nat.not_le_of_gt (encodeExpr_length_pos e))
  | .var idx, _ + 1, _, _ => by
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [SATCertificate.parseUnary_append]; rfl
  | .const w, _ + 1, rest, _ => by
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [List.append_assoc, SATCertificate.parseUnary_append]; dsimp only [bind, Option.bind, pure]
      rw [List.length_append]; simp only [Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left]
  | .consBit b e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 4) hf)]; rfl
  | .headBit e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 3) hf)]; rfl
  | .tailW e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 3) hf)]; rfl
  | .isNil e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 3) hf)]; rfl
  | .fstE e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 3) hf)]; rfl
  | .sndE e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 3) hf)]; rfl
  | .binLenE e, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append] at hf
      dsimp only [encodeExpr, List.cons_append, List.nil_append, decodeExprAux]
      rw [decodeExprAux_encodeExpr_aux e fuel rest (le_of_pref_1 (Nat.succ_pos 3) hf)]; rfl
  | .eqWord e₁ e₂, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2⟩ := le_of_pref4_2 hf
      exact decode_bin_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel rest h2) .eqWord
  | .letE e₁ e₂, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2⟩ := le_of_pref4_2 hf
      exact decode_bin_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel rest h2) .letE
  | .appendE e₁ e₂, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2⟩ := le_of_pref4_2 hf
      exact decode_bin_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel rest h2) .appendE
  | .pairE e₁ e₂, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2⟩ := le_of_pref4_2 hf
      exact decode_bin_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel rest h2) .pairE
  | .ite e₁ e₂ e₃, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2, h3⟩ := le_of_pref_3 (Nat.succ_pos 3) hf
      exact decode_tern_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel _ h2) (decodeExprAux_encodeExpr_aux e₃ fuel rest h3) .ite
  | .loopBits e₁ e₂ e₃, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2, h3⟩ := le_of_pref_3 (Nat.succ_pos 3) hf
      exact decode_tern_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel _ h2) (decodeExprAux_encodeExpr_aux e₃ fuel rest h3) .loopBits
  | .callBounded e₁ e₂ e₃, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2, h3⟩ := le_of_pref_3 (Nat.succ_pos 4) hf
      exact decode_tern_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel _ h2) (decodeExprAux_encodeExpr_aux e₃ fuel rest h3) .callBounded
  | .simBinary e₁ e₂ e₃, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2, h3⟩ := le_of_pref_3 (Nat.succ_pos 5) hf
      exact decode_tern_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel _ h2) (decodeExprAux_encodeExpr_aux e₃ fuel rest h3) .simBinary
  | .simZeroRAM e₁ e₂ e₃, fuel + 1, rest, hf => by
      rw [encodeExpr, List.length_append, List.length_append, List.length_append] at hf
      obtain ⟨h1, h2, h3⟩ := le_of_pref_3 (Nat.succ_pos 5) hf
      exact decode_tern_step (decodeExprAux_encodeExpr_aux e₁ fuel _ h1) (decodeExprAux_encodeExpr_aux e₂ fuel _ h2) (decodeExprAux_encodeExpr_aux e₃ fuel rest h3) .simZeroRAM

/-- `decodeExprAux` recovers `(e, rest)` from `encodeExpr e ++ rest` whenever `fuel ≥ (encodeExpr e).length`. -/
theorem decodeExprAux_encodeExpr
    (e : WordExpr) {fuel : Nat} (rest : Word) (hf : (encodeExpr e).length ≤ fuel) :
    decodeExprAux fuel (encodeExpr e ++ rest) = some (e, rest) :=
  decodeExprAux_encodeExpr_aux e fuel rest hf

/-- `decodeExpr` is a left inverse to `encodeExpr`. -/
@[simp] theorem decodeExpr_encodeExpr (e : WordExpr) : decodeExpr (encodeExpr e) = some e := by
  unfold decodeExpr
  have h := decodeExprAux_encodeExpr e [] (Nat.le_succ _)
  simp only [List.append_nil] at h
  rw [h]

/-! ### Step-Counted `WordExpr` Evaluator & Fuel Invariants -/

mutual
/-- Step-counted, output-length-charged evaluator for `WordExpr`, returning `some (value, remainingFuel)` on completion or `none` on fuel exhaustion. -/
def evalExpr (fuel : Nat) (env : List Word) (e : WordExpr) : Option (Word × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
      match e with
      | .var idx =>
          let v := env[idx]?.getD []
          if v.length ≤ fuel' then some (v, fuel' - v.length) else none
      | .const w =>
          if w.length ≤ fuel' then some (w, fuel' - w.length) else none
      | .consBit b e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              match r with
              | 0 => none
              | r' + 1 => some (b :: v, r')
      | .headBit e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              match r with
              | 0 => none
              | r' + 1 => some (match v with | [] => [] | b :: _ => [b], r')
      | .tailW e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              match r with
              | 0 => none
              | r' + 1 => some (v.tail, r')
      | .isNil e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              match r with
              | 0 => none
              | r' + 1 => some ([v.isEmpty], r')
      | .eqWord e₁ e₂ =>
          match evalExpr fuel' env e₁ with
          | none => none
          | some (v₁, r₁) =>
              match evalExpr (min r₁ fuel') env e₂ with
              | none => none
              | some (v₂, r₂) =>
                  if min v₁.length v₂.length < r₂ then
                    some ([v₁ == v₂], r₂ - (min v₁.length v₂.length + 1))
                  else none
      | .ite c t f =>
          match evalExpr fuel' env c with
          | none => none
          | some (vc, r₁) =>
              if vc.head? == some true then evalExpr (min r₁ fuel') env t
              else evalExpr (min r₁ fuel') env f
      | .letE v body =>
          match evalExpr fuel' env v with
          | none => none
          | some (vv, r₁) => evalExpr (min r₁ fuel') (vv :: env) body
      | .appendE e₁ e₂ =>
          match evalExpr fuel' env e₁ with
          | none => none
          | some (v₁, r₁) =>
              match evalExpr (min r₁ fuel') env e₂ with
              | none => none
              | some (v₂, r₂) =>
                  if v₁.length + v₂.length < r₂ then
                    some (v₁ ++ v₂, r₂ - (v₁.length + v₂.length + 1))
                  else none
      | .pairE e₁ e₂ =>
          match evalExpr fuel' env e₁ with
          | none => none
          | some (v₁, r₁) =>
              match evalExpr (min r₁ fuel') env e₂ with
              | none => none
              | some (v₂, r₂) =>
                  if 2 * v₁.length + v₂.length < r₂ then
                    some (pairWord v₁ v₂, r₂ - (2 * v₁.length + v₂.length + 1))
                  else none
      | .fstE e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              if v.length < r then some (fstWord v, r - (v.length + 1)) else none
      | .sndE e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              if v.length < r then some (sndWord v, r - (v.length + 1)) else none
      | .binLenE e =>
          match evalExpr fuel' env e with
          | none => none
          | some (v, r) =>
              if 2 * v.length < r then
                some (natToBits v.length, r - (2 * v.length + 1))
              else none
      | .loopBits xs init step =>
          match evalExpr fuel' env xs with
          | none => none
          | some (vxs, r₁) =>
              match evalExpr (min r₁ fuel') env init with
              | none => none
              | some (vacc, r₂) =>
                  evalLoop (min r₂ fuel') env vxs vacc step
      | .callBounded codeE argE budgetE =>
          match evalExpr fuel' env codeE with
          | none => none
          | some (code, r₁) =>
              match evalExpr (min r₁ fuel') env argE with
              | none => none
              | some (arg, r₂) =>
                  match evalExpr (min r₂ fuel') env budgetE with
                  | none => none
                  | some (bud, r₃) =>
                      let b := bud.length
                      if b + code.length < min r₃ fuel' then
                        let res :=
                          match decodeExpr code with
                          | none => []
                          | some prog =>
                              match evalExpr b [arg] prog with
                              | none => []
                              | some (out, _) => out
                        some (res, min r₃ fuel' - (b + code.length + 1))
                      else none
      | .simBinary progE argE budgetE =>
          match evalExpr fuel' env progE with
          | none => none
          | some (pw, r₁) =>
              match evalExpr (min r₁ fuel') env argE with
              | none => none
              | some (arg, r₂) =>
                  match evalExpr (min r₂ fuel') env budgetE with
                  | none => none
                  | some (bud, r₃) =>
                      let b := bud.length
                      if b + pw.length + arg.length < r₃ then
                        let res :=
                          match BinaryMachine.evaluate (BinaryMachine.decodeProgram (bitsToNat pw)) arg b with
                          | none => []
                          | some outb => [outb]
                        some (res, r₃ - (b + pw.length + arg.length + 1))
                      else none
      | .simZeroRAM progE argE budgetE =>
          match evalExpr fuel' env progE with
          | none => none
          | some (pw, r₁) =>
              match evalExpr (min r₁ fuel') env argE with
              | none => none
              | some (arg, r₂) =>
                  match evalExpr (min r₂ fuel') env budgetE with
                  | none => none
                  | some (bud, r₃) =>
                      let b := bud.length
                      let prog : TFNPUniversalQ4.Prog := (Encodable.decode (bitsToNat pw)).getD []
                      let outOpt := TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) prog (bitsToNat arg) 0 b
                      let res := match outOpt with | none => [] | some n => natToBits n
                      if res.length + b + pw.length + arg.length < r₃ then
                        some (res, r₃ - (res.length + b + pw.length + arg.length + 1))
                      else none
  termination_by (fuel, 1)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (Nat.lt_succ_of_le (Nat.min_le_right _ _))
      | exact Or.inl (Nat.lt_succ_of_le (by omega))

/-- Bit-by-bit fold evaluator paired with `evalExpr` for `WordExpr.loopBits`, threading the accumulator and remaining fuel across `xs`. -/
def evalLoop (fuel : Nat) (env : List Word) (xs acc : Word) (step : WordExpr) : Option (Word × Nat) :=
  match xs with
  | [] => some (acc, fuel)
  | b :: bs =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match evalExpr fuel' ([b] :: acc :: env) step with
          | none => none
          | some (acc', r) => evalLoop (min r fuel') env bs acc' step
  termination_by (fuel, xs.length + 2)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (Nat.lt_succ_of_le (Nat.min_le_right _ _))
end

private theorem evalExpr_rem_un1 {op : Word → Word} (ev : Nat → Option (Word × Nat)) {fuel' r : Nat} {v : Word}
    (h : (match ev fuel' with | none => none | some (v₁, r₁) => match r₁ with | 0 => none | r₁' + 1 => some (op v₁, r₁')) = some (v, r))
    (ho : ∀ v₁ r₁, ev fuel' = some (v₁, r₁) → r₁ ≤ fuel' ∧ v₁.length ≤ fuel' - r₁)
    (hop : ∀ w, (op w).length ≤ w.length + 1) :
    r ≤ fuel' + 1 ∧ v.length ≤ fuel' + 1 - r := by
  rcases he : ev fuel' with _ | ⟨v₁, _ | r₁'⟩ <;> rw [he] at h
  · cases h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have ih := ho v₁ (r₁' + 1) he
    have hlen := hop v₁
    omega

private theorem evalExpr_rem_un_cost {op : Word → Word} {cost : Word → Nat}
    (ev : Nat → Option (Word × Nat)) {fuel' r : Nat} {v : Word}
    (h : (match ev fuel' with | none => none | some (v₁, r₁) => if cost v₁ < r₁ then some (op v₁, r₁ - (cost v₁ + 1)) else none) = some (v, r))
    (ho : ∀ v₁ r₁, ev fuel' = some (v₁, r₁) → r₁ ≤ fuel' ∧ v₁.length ≤ fuel' - r₁)
    (hop : ∀ w, (op w).length ≤ cost w + 1) :
    r ≤ fuel' + 1 ∧ v.length ≤ fuel' + 1 - r := by
  rcases he : ev fuel' with _ | ⟨v₁, r₁⟩ <;> rw [he] at h
  · cases h
  · dsimp only at h; split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have ih := ho v₁ r₁ he
    have hlen := hop v₁
    omega

private theorem evalExpr_rem_bin_cost {op : Word → Word → Word} {cost : Word → Word → Nat}
    {fuel' r : Nat} {env : List Word} {e₁ e₂ : WordExpr} {v : Word}
    (ho₁ : ∀ v₁ r₁, evalExpr fuel' env e₁ = some (v₁, r₁) → r₁ ≤ fuel' ∧ v₁.length ≤ fuel' - r₁)
    (ho₂ : ∀ r₁ ≤ fuel', ∀ v₂ r₂, evalExpr r₁ env e₂ = some (v₂, r₂) → r₂ ≤ r₁ ∧ v₂.length ≤ r₁ - r₂)
    (hop : ∀ v₁ v₂, (op v₁ v₂).length ≤ cost v₁ v₂ + 1)
    (h : (match evalExpr fuel' env e₁ with
      | none => none
      | some (v₁, r₁) => match evalExpr (min r₁ fuel') env e₂ with
        | none => none
        | some (v₂, r₂) => if cost v₁ v₂ < r₂ then some (op v₁ v₂, r₂ - (cost v₁ v₂ + 1)) else none) = some (v, r)) :
    r ≤ fuel' + 1 ∧ v.length ≤ fuel' + 1 - r := by
  rcases he₁ : evalExpr fuel' env e₁ with _ | ⟨v₁, r₁⟩ <;> rw [he₁] at h
  · cases h
  · have ih₁ := ho₁ v₁ r₁ he₁
    dsimp only at h; rw [Nat.min_eq_left ih₁.1] at h
    rcases he₂ : evalExpr r₁ env e₂ with _ | ⟨v₂, r₂⟩ <;> rw [he₂] at h
    · cases h
    · have ih₂ := ho₂ r₁ ih₁.1 v₂ r₂ he₂
      dsimp only at h; split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlen := hop v₁ v₂
      omega

private theorem evalExpr_rem_tern_cost {op : Word → Word → Word → Word} {cost : Word → Word → Word → Nat}
    {fuel' r : Nat} {env : List Word} {e₁ e₂ e₃ : WordExpr} {v : Word}
    (ho₁ : ∀ v₁ r₁, evalExpr fuel' env e₁ = some (v₁, r₁) → r₁ ≤ fuel' ∧ v₁.length ≤ fuel' - r₁)
    (ho₂ : ∀ r₁ ≤ fuel', ∀ v₂ r₂, evalExpr r₁ env e₂ = some (v₂, r₂) → r₂ ≤ r₁ ∧ v₂.length ≤ r₁ - r₂)
    (ho₃ : ∀ r₂ ≤ fuel', ∀ v₃ r₃, evalExpr r₂ env e₃ = some (v₃, r₃) → r₃ ≤ r₂ ∧ v₃.length ≤ r₂ - r₃)
    (hop : ∀ v₁ v₂ v₃, (op v₁ v₂ v₃).length ≤ cost v₁ v₂ v₃ + 1)
    (h : (match evalExpr fuel' env e₁ with
      | none => none
      | some (v₁, r₁) => match evalExpr (min r₁ fuel') env e₂ with
        | none => none
        | some (v₂, r₂) => match evalExpr (min r₂ fuel') env e₃ with
          | none => none
          | some (v₃, r₃) => if cost v₁ v₂ v₃ < r₃ then some (op v₁ v₂ v₃, r₃ - (cost v₁ v₂ v₃ + 1)) else none) = some (v, r)) :
    r ≤ fuel' + 1 ∧ v.length ≤ fuel' + 1 - r := by
  rcases he₁ : evalExpr fuel' env e₁ with _ | ⟨v₁, r₁⟩ <;> rw [he₁] at h
  · cases h
  · have ih₁ := ho₁ v₁ r₁ he₁
    dsimp only at h; rw [Nat.min_eq_left ih₁.1] at h
    rcases he₂ : evalExpr r₁ env e₂ with _ | ⟨v₂, r₂⟩ <;> rw [he₂] at h
    · cases h
    · have ih₂ := ho₂ r₁ ih₁.1 v₂ r₂ he₂
      have hr₂ : r₂ ≤ fuel' := Nat.le_trans ih₂.1 ih₁.1
      dsimp only at h; rw [Nat.min_eq_left hr₂] at h
      rcases he₃ : evalExpr r₂ env e₃ with _ | ⟨v₃, r₃⟩ <;> rw [he₃] at h
      · cases h
      · have ih₃ := ho₃ r₂ hr₂ v₃ r₃ he₃
        dsimp only at h; split_ifs at h with hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen := hop v₁ v₂ v₃
        omega

private theorem nat_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => Nat.one_pos
  | n + 1 => by have := nat_lt_two_pow n; rw [Nat.pow_succ]; omega

private theorem nat_log2_le_self : ∀ n : Nat, Nat.log2 n ≤ n
  | 0 => Nat.zero_le 0
  | n + 1 => Nat.le_of_lt ((Nat.log2_lt (Nat.succ_ne_zero n)).mpr (nat_lt_two_pow (n + 1)))

mutual
/-- Fuel conservation and output-length bound for `evalExpr`: remaining fuel `r ≤ fuel` and `v.length ≤ fuel - r`. -/
theorem evalExpr_rem_and_len :
    ∀ (fuel : Nat) (env : List Word) (e : WordExpr) (v : Word) (r : Nat),
      evalExpr fuel env e = some (v, r) → r ≤ fuel ∧ v.length ≤ fuel - r
  | 0, _, _, _, _, h => by simp only [evalExpr, reduceCtorEq] at h
  | fuel' + 1, env, e, v, r, h => by
      cases e with
      | var idx | const _ =>
          simp only [evalExpr] at h; split_ifs at h with hle
          injection h with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; omega
      | consBit b e =>
          simp only [evalExpr] at h
          exact evalExpr_rem_un1 (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e)
            (fun _ => Nat.le_refl _)
      | headBit e =>
          simp only [evalExpr] at h
          exact evalExpr_rem_un1 (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e)
            (fun w => by cases w <;> simp only [List.length_nil, List.length_cons] <;> omega)
      | tailW e =>
          simp only [evalExpr] at h
          exact evalExpr_rem_un1 (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e)
            (fun w => by cases w <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] <;> omega)
      | isNil e =>
          simp only [evalExpr] at h
          exact evalExpr_rem_un1 (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e)
            (fun _ => by simp only [List.length_singleton]; omega)
      | eqWord e₁ e₂ =>
          simp only [evalExpr] at h
          exact evalExpr_rem_bin_cost (evalExpr_rem_and_len fuel' env e₁)
            (fun r₁ _ => evalExpr_rem_and_len r₁ env e₂)
            (fun _ _ => by simp only [List.length_singleton]; omega) h
      | ite c t f =>
          simp only [evalExpr] at h
          rcases hc : evalExpr fuel' env c with _ | ⟨vc, r₁⟩
          · simp only [hc, reduceCtorEq] at h
          · have ihc := evalExpr_rem_and_len fuel' env c vc r₁ hc
            rw [hc] at h; dsimp only at h; rw [Nat.min_eq_left ihc.1] at h
            split_ifs at h
            · have iht := evalExpr_rem_and_len r₁ env t v r h; omega
            · have ihf := evalExpr_rem_and_len r₁ env f v r h; omega
      | letE e₁ e₂ =>
          simp only [evalExpr] at h
          rcases he₁ : evalExpr fuel' env e₁ with _ | ⟨v₁, r₁⟩
          · simp only [he₁, reduceCtorEq] at h
          · have ih₁ := evalExpr_rem_and_len fuel' env e₁ v₁ r₁ he₁
            rw [he₁] at h; dsimp only at h; rw [Nat.min_eq_left ih₁.1] at h
            have ih₂ := evalExpr_rem_and_len r₁ (v₁ :: env) e₂ v r h; omega
      | appendE e₁ e₂ =>
          simp only [evalExpr] at h
          exact evalExpr_rem_bin_cost (evalExpr_rem_and_len fuel' env e₁)
            (fun r₁ _ => evalExpr_rem_and_len r₁ env e₂)
            (fun v₁ v₂ => by simp only [List.length_append]; omega) h
      | pairE e₁ e₂ =>
          simp only [evalExpr] at h
          exact evalExpr_rem_bin_cost (evalExpr_rem_and_len fuel' env e₁)
            (fun r₁ _ => evalExpr_rem_and_len r₁ env e₂)
            (fun v₁ v₂ => pairWord_length v₁ v₂ ▸ Nat.le_refl _) h
      | fstE e =>
          simp only [evalExpr] at h
          exact evalExpr_rem_un_cost (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e)
            (fun w => Nat.le_trans (fstWord_length_le w) (Nat.le_succ _))
      | sndE e =>
          simp only [evalExpr] at h
          exact evalExpr_rem_un_cost (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e)
            (fun w => Nat.le_trans (sndWord_length_le w) (Nat.le_succ _))
      | binLenE e =>
          simp only [evalExpr] at h
          refine evalExpr_rem_un_cost (evalExpr · env e) h (evalExpr_rem_and_len fuel' env e) (fun v₁ => ?_)
          have hlog := natToBits_length_le v₁.length
          have hlog_le := nat_log2_le_self v₁.length
          omega
      | loopBits xs init step =>
          simp only [evalExpr] at h
          rcases hxs : evalExpr fuel' env xs with _ | ⟨vxs, r₁⟩
          · simp only [hxs, reduceCtorEq] at h
          · have ihx := evalExpr_rem_and_len fuel' env xs vxs r₁ hxs
            rw [hxs] at h; dsimp only at h; rw [Nat.min_eq_left ihx.1] at h
            rcases hi : evalExpr r₁ env init with _ | ⟨vacc, r₂⟩
            · simp only [hi, reduceCtorEq] at h
            · have ihi := evalExpr_rem_and_len r₁ env init vacc r₂ hi
              rw [hi] at h; dsimp only at h; rw [Nat.min_eq_left (Nat.le_trans ihi.1 ihx.1)] at h
              have ihl := evalLoop_rem_and_len r₂ env vxs vacc step v r h; omega
      | callBounded codeE argE budgetE =>
          simp only [evalExpr] at h
          rcases hc : evalExpr fuel' env codeE with _ | ⟨code, r₁⟩
          · simp only [hc, reduceCtorEq] at h
          · have ihc := evalExpr_rem_and_len fuel' env codeE code r₁ hc
            rw [hc] at h; dsimp only at h; rw [Nat.min_eq_left ihc.1] at h
            rcases ha : evalExpr r₁ env argE with _ | ⟨arg, r₂⟩
            · simp only [ha, reduceCtorEq] at h
            · have iha := evalExpr_rem_and_len r₁ env argE arg r₂ ha
              rw [ha] at h; dsimp only at h; rw [Nat.min_eq_left (Nat.le_trans iha.1 ihc.1)] at h
              rcases hb : evalExpr r₂ env budgetE with _ | ⟨bud, r₃⟩
              · simp only [hb, reduceCtorEq] at h
              · have ihb := evalExpr_rem_and_len r₂ env budgetE bud r₃ hb
                have hr₃_le : r₃ ≤ fuel' := Nat.le_trans ihb.1 (Nat.le_trans iha.1 ihc.1)
                rw [hb] at h; dsimp only at h; rw [Nat.min_eq_left hr₃_le] at h
                split_ifs at h with hlt
                injection h with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                have hsub : (match decodeExpr code with
                    | none => []
                    | some prog => match evalExpr bud.length [arg] prog with | none => [] | some (out, _) => out).length ≤ bud.length := by
                  cases decodeExpr code with
                  | none => exact Nat.zero_le _
                  | some prog =>
                      rcases hs : evalExpr bud.length [arg] prog with _ | ⟨out, r_out⟩
                      · simp only [hs, List.length_nil, Nat.zero_le]
                      · have ihs := evalExpr_rem_and_len bud.length [arg] prog out r_out hs; simp only [hs]; omega
                exact ⟨by omega, Nat.le_trans hsub (by omega)⟩
      | simBinary progE argE budgetE =>
          simp only [evalExpr] at h
          refine evalExpr_rem_tern_cost (evalExpr_rem_and_len fuel' env progE)
            (fun r₁ _ => evalExpr_rem_and_len r₁ env argE)
            (fun r₂ _ => evalExpr_rem_and_len r₂ env budgetE) (fun pw arg bud => ?_) h
          have hlen : (match BinaryMachine.evaluate (BinaryMachine.decodeProgram (bitsToNat pw)) arg bud.length with
              | none => []
              | some outb => [outb]).length ≤ 1 := by
            cases BinaryMachine.evaluate (BinaryMachine.decodeProgram (bitsToNat pw)) arg bud.length <;>
              simp only [List.length_nil, List.length_singleton, Nat.zero_le, Nat.le_refl]
          exact le_trans hlen (by omega)
      | simZeroRAM progE argE budgetE =>
          simp only [evalExpr] at h
          refine evalExpr_rem_tern_cost (evalExpr_rem_and_len fuel' env progE)
            (fun r₁ _ => evalExpr_rem_and_len r₁ env argE)
            (fun r₂ _ => evalExpr_rem_and_len r₂ env budgetE) (fun pw arg bud => ?_) h
          have : 1 = 1 := rfl
          omega
  termination_by fuel _ _ _ _ => (fuel, 1)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (by omega)

/-- Fuel conservation and output-length bound for `evalLoop`: remaining fuel `r ≤ fuel` and `v.length ≤ acc.length + (fuel - r)`. -/
theorem evalLoop_rem_and_len :
    ∀ (fuel : Nat) (env : List Word) (xs acc : Word) (step : WordExpr) (v : Word) (r : Nat),
      evalLoop fuel env xs acc step = some (v, r) → r ≤ fuel ∧ v.length ≤ acc.length + (fuel - r)
  | fuel, _, [], acc, _, v, r, h => by
      simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; omega
  | 0, _, _ :: _, _, _, _, _, h => by simp only [evalLoop, reduceCtorEq] at h
  | fuel' + 1, env, b :: bs, acc, step, v, r, h => by
      simp only [evalLoop] at h
      rcases hs : evalExpr fuel' ([b] :: acc :: env) step with _ | ⟨acc', r₁⟩
      · simp only [hs, reduceCtorEq] at h
      · have ihs := evalExpr_rem_and_len fuel' ([b] :: acc :: env) step acc' r₁ hs
        have hm₁ : min r₁ fuel' = r₁ := Nat.min_eq_left ihs.1
        rw [hs] at h; dsimp only at h; rw [hm₁] at h
        have ihl := evalLoop_rem_and_len r₁ env bs acc' step v r h
        omega
  termination_by fuel _ xs _ _ _ _ => (fuel, xs.length + 2)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (by omega)
end

/-- Remaining fuel `r` returned by `evalExpr` never exceeds the initial `fuel`. -/
theorem evalExpr_rem_le {fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (h : evalExpr fuel env e = some (v, r)) : r ≤ fuel :=
  (evalExpr_rem_and_len fuel env e v r h).1

private theorem evalExpr_const_of {fuel : Nat} {env : List Word} {w : Word}
    (hle : w.length + 1 ≤ fuel) :
    evalExpr fuel env (.const w) = some (w, fuel - 1 - w.length) := by
  rcases fuel with _ | f'
  · cases hle
  · have hle' : w.length ≤ f' := Nat.le_of_succ_le_succ hle
    simp only [evalExpr, hle', ↓reduceIte]; rfl

private theorem evalExpr_var_of {fuel : Nat} {env : List Word} {i : Nat} {v : Word}
    (hv : env[i]?.getD [] = v) (hle : v.length + 1 ≤ fuel) :
    evalExpr fuel env (.var i) = some (v, fuel - 1 - v.length) := by
  rcases fuel with _ | f'
  · cases hle
  · have hle' : v.length ≤ f' := Nat.le_of_succ_le_succ hle
    simp only [evalExpr, hv, hle', ↓reduceIte]; rfl

private theorem evalExpr_fstE_of {fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (hf : 1 ≤ fuel) (he : evalExpr (fuel - 1) env e = some (v, r)) (hlt : v.length < r) :
    evalExpr fuel env (.fstE e) = some (fstWord v, r - (v.length + 1)) := by
  rcases fuel with _ | f'
  · cases hf
  · rw [Nat.add_sub_cancel] at he; simp only [evalExpr, he, hlt, ↓reduceIte]

private theorem evalExpr_sndE_of {fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (hf : 1 ≤ fuel) (he : evalExpr (fuel - 1) env e = some (v, r)) (hlt : v.length < r) :
    evalExpr fuel env (.sndE e) = some (sndWord v, r - (v.length + 1)) := by
  rcases fuel with _ | f'
  · cases hf
  · rw [Nat.add_sub_cancel] at he; simp only [evalExpr, he, hlt, ↓reduceIte]

private theorem evalExpr_pairE_of {fuel : Nat} {env : List Word} {e₁ e₂ : WordExpr}
    {v₁ v₂ : Word} {r₁ r₂ : Nat} (hf : 1 ≤ fuel)
    (h₁ : evalExpr (fuel - 1) env e₁ = some (v₁, r₁))
    (h₂ : evalExpr r₁ env e₂ = some (v₂, r₂)) (hlt : 2 * v₁.length + v₂.length < r₂) :
    evalExpr fuel env (.pairE e₁ e₂) = some (pairWord v₁ v₂, r₂ - (2 * v₁.length + v₂.length + 1)) := by
  rcases fuel with _ | f'
  · cases hf
  · rw [Nat.add_sub_cancel] at h₁
    simp only [evalExpr, h₁, Nat.min_eq_left (evalExpr_rem_le h₁), h₂, hlt, ↓reduceIte]

private theorem evalExpr_letE_of {fuel : Nat} {env : List Word} {e₁ e₂ : WordExpr}
    {v₁ : Word} {r₁ : Nat} (hf : 1 ≤ fuel)
    (h₁ : evalExpr (fuel - 1) env e₁ = some (v₁, r₁)) :
    evalExpr fuel env (.letE e₁ e₂) = evalExpr r₁ (v₁ :: env) e₂ := by
  rcases fuel with _ | f'
  · cases hf
  · rw [Nat.add_sub_cancel] at h₁
    simp only [evalExpr, h₁, Nat.min_eq_left (evalExpr_rem_le h₁)]

private theorem evalExpr_ite_of {fuel : Nat} {env : List Word} {c t f : WordExpr}
    {vc : Word} {r₁ : Nat} (hf : 1 ≤ fuel)
    (hc : evalExpr (fuel - 1) env c = some (vc, r₁)) :
    evalExpr fuel env (.ite c t f) =
      if vc.head? == some true then evalExpr r₁ env t else evalExpr r₁ env f := by
  rcases fuel with _ | f'
  · cases hf
  · rw [Nat.add_sub_cancel] at hc
    simp only [evalExpr, hc, Nat.min_eq_left (evalExpr_rem_le hc)]

/-- Any word `v` produced by `evalExpr` has length bounded by the consumed fuel `fuel - r`. -/
theorem evalExpr_length_le {fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (h : evalExpr fuel env e = some (v, r)) : v.length ≤ fuel - r :=
  (evalExpr_rem_and_len fuel env e v r h).2

private theorem evalExpr_add_un1 {op : Word → Word} (ev : Nat → Option (Word × Nat)) {fuel' r k : Nat} {v : Word}
    (h : (match ev fuel' with | none => none | some (v₁, r₁) => match r₁ with | 0 => none | r₁' + 1 => some (op v₁, r₁')) = some (v, r))
    (ho : ∀ v₁ r₁, ev fuel' = some (v₁, r₁) → ev (fuel' + k) = some (v₁, r₁ + k)) :
    (match ev (fuel' + k) with | none => none | some (v₁, r₁) => match r₁ with | 0 => none | r₁' + 1 => some (op v₁, r₁')) = some (v, r + k) := by
  rcases he : ev fuel' with _ | ⟨v₁, _ | r₁'⟩ <;> rw [he] at h
  · cases h
  · cases h
  · rw [ho v₁ (r₁' + 1) he]
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [show r₁' + 1 + k = (r₁' + k) + 1 by omega]

private theorem evalExpr_add_un_cost {op : Word → Word} {cost : Word → Nat}
    (ev : Nat → Option (Word × Nat)) {fuel' r k : Nat} {v : Word}
    (h : (match ev fuel' with | none => none | some (v₁, r₁) => if cost v₁ < r₁ then some (op v₁, r₁ - (cost v₁ + 1)) else none) = some (v, r))
    (ho : ∀ v₁ r₁, ev fuel' = some (v₁, r₁) → ev (fuel' + k) = some (v₁, r₁ + k)) :
    (match ev (fuel' + k) with | none => none | some (v₁, r₁) => if cost v₁ < r₁ then some (op v₁, r₁ - (cost v₁ + 1)) else none) = some (v, r + k) := by
  rcases he : ev fuel' with _ | ⟨v₁, r₁⟩ <;> rw [he] at h
  · cases h
  · dsimp only at h; split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [ho v₁ r₁ he]; dsimp only
    have hlt' : cost v₁ < r₁ + k := by omega
    simp only [hlt', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem evalExpr_add_bin_cost {op : Word → Word → Word} {cost : Word → Word → Nat}
    {fuel' r k : Nat} {env : List Word} {e₁ e₂ : WordExpr} {v : Word}
    (ho₁ : ∀ v₁ r₁, evalExpr fuel' env e₁ = some (v₁, r₁) → evalExpr (fuel' + k) env e₁ = some (v₁, r₁ + k))
    (ho₂ : ∀ r₁ ≤ fuel', ∀ v₂ r₂, evalExpr r₁ env e₂ = some (v₂, r₂) → evalExpr (r₁ + k) env e₂ = some (v₂, r₂ + k))
    (h : (match evalExpr fuel' env e₁ with
      | none => none
      | some (v₁, r₁) => match evalExpr (min r₁ fuel') env e₂ with
        | none => none
        | some (v₂, r₂) => if cost v₁ v₂ < r₂ then some (op v₁ v₂, r₂ - (cost v₁ v₂ + 1)) else none) = some (v, r)) :
    (match evalExpr (fuel' + k) env e₁ with
      | none => none
      | some (v₁, r₁) => match evalExpr (min r₁ (fuel' + k)) env e₂ with
        | none => none
        | some (v₂, r₂) => if cost v₁ v₂ < r₂ then some (op v₁ v₂, r₂ - (cost v₁ v₂ + 1)) else none) = some (v, r + k) := by
  rcases he₁ : evalExpr fuel' env e₁ with _ | ⟨v₁, r₁⟩ <;> rw [he₁] at h
  · cases h
  · have hr₁ := evalExpr_rem_le he₁
    dsimp only at h; rw [Nat.min_eq_left hr₁] at h
    rw [ho₁ v₁ r₁ he₁]; dsimp only; rw [Nat.min_eq_left (by omega : r₁ + k ≤ fuel' + k)]
    rcases he₂ : evalExpr r₁ env e₂ with _ | ⟨v₂, r₂⟩ <;> rw [he₂] at h
    · cases h
    · rw [ho₂ r₁ hr₁ v₂ r₂ he₂]; dsimp only at h ⊢
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlt' : cost v₁ v₂ < r₂ + k := by omega
      simp only [hlt', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]; omega

private theorem evalExpr_add_tern_cost {op : Word → Word → Word → Word} {cost : Word → Word → Word → Nat}
    {fuel' r k : Nat} {env : List Word} {e₁ e₂ e₃ : WordExpr} {v : Word}
    (ho₁ : ∀ v₁ r₁, evalExpr fuel' env e₁ = some (v₁, r₁) → evalExpr (fuel' + k) env e₁ = some (v₁, r₁ + k))
    (ho₂ : ∀ r₁ ≤ fuel', ∀ v₂ r₂, evalExpr r₁ env e₂ = some (v₂, r₂) → evalExpr (r₁ + k) env e₂ = some (v₂, r₂ + k))
    (ho₃ : ∀ r₂ ≤ fuel', ∀ v₃ r₃, evalExpr r₂ env e₃ = some (v₃, r₃) → evalExpr (r₂ + k) env e₃ = some (v₃, r₃ + k))
    (h : (match evalExpr fuel' env e₁ with
      | none => none
      | some (v₁, r₁) => match evalExpr (min r₁ fuel') env e₂ with
        | none => none
        | some (v₂, r₂) => match evalExpr (min r₂ fuel') env e₃ with
          | none => none
          | some (v₃, r₃) => if cost v₁ v₂ v₃ < r₃ then some (op v₁ v₂ v₃, r₃ - (cost v₁ v₂ v₃ + 1)) else none) = some (v, r)) :
    (match evalExpr (fuel' + k) env e₁ with
      | none => none
      | some (v₁, r₁) => match evalExpr (min r₁ (fuel' + k)) env e₂ with
        | none => none
        | some (v₂, r₂) => match evalExpr (min r₂ (fuel' + k)) env e₃ with
          | none => none
          | some (v₃, r₃) => if cost v₁ v₂ v₃ < r₃ then some (op v₁ v₂ v₃, r₃ - (cost v₁ v₂ v₃ + 1)) else none) = some (v, r + k) := by
  rcases he₁ : evalExpr fuel' env e₁ with _ | ⟨v₁, r₁⟩ <;> rw [he₁] at h
  · cases h
  · have hr₁ := evalExpr_rem_le he₁
    dsimp only at h; rw [Nat.min_eq_left hr₁] at h
    rw [ho₁ v₁ r₁ he₁]; dsimp only; rw [Nat.min_eq_left (by omega : r₁ + k ≤ fuel' + k)]
    rcases he₂ : evalExpr r₁ env e₂ with _ | ⟨v₂, r₂⟩ <;> rw [he₂] at h
    · cases h
    · have hr₂ := Nat.le_trans (evalExpr_rem_le he₂) hr₁
      dsimp only at h; rw [Nat.min_eq_left hr₂] at h
      rw [ho₂ r₁ hr₁ v₂ r₂ he₂]; dsimp only; rw [Nat.min_eq_left (by omega : r₂ + k ≤ fuel' + k)]
      rcases he₃ : evalExpr r₂ env e₃ with _ | ⟨v₃, r₃⟩ <;> rw [he₃] at h
      · cases h
      · rw [ho₃ r₂ hr₂ v₃ r₃ he₃]; dsimp only at h ⊢
        split_ifs at h with hlt
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlt' : cost v₁ v₂ v₃ < r₃ + k := by omega
        simp only [hlt', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]; omega

mutual
/-- Adding `k` extra units of fuel to a succeeding `evalExpr` run produces the same value with `r + k` fuel remaining. -/
theorem evalExpr_add_fuel :
    ∀ (fuel : Nat) (env : List Word) (e : WordExpr) (v : Word) (r k : Nat),
      evalExpr fuel env e = some (v, r) → evalExpr (fuel + k) env e = some (v, r + k)
  | 0, _, _, _, _, _, h => by simp only [evalExpr, reduceCtorEq] at h
  | fuel' + 1, env, e, v, r, k, h => by
      rw [show (fuel' + 1) + k = (fuel' + k) + 1 by omega]
      cases e with
      | var _ | const _ =>
          simp only [evalExpr] at h ⊢; split_ifs at h with hle
          injection h with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          split_ifs
          · simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
          · omega
      | consBit _ e | headBit e | tailW e | isNil e =>
          simp only [evalExpr] at h ⊢
          exact evalExpr_add_un1 (evalExpr · env e) h (fun v₁ r₁ => evalExpr_add_fuel fuel' env e v₁ r₁ k)
      | eqWord e₁ e₂ | appendE e₁ e₂ | pairE e₁ e₂ =>
          simp only [evalExpr] at h ⊢
          exact evalExpr_add_bin_cost (fun v₁ r₁ => evalExpr_add_fuel fuel' env e₁ v₁ r₁ k)
            (fun r₁ _ v₂ r₂ => evalExpr_add_fuel r₁ env e₂ v₂ r₂ k) h
      | ite c t f =>
          simp only [evalExpr] at h ⊢
          rcases hc : evalExpr fuel' env c with _ | ⟨vc, r₁⟩
          · simp only [hc, reduceCtorEq] at h
          · have hr₁ := evalExpr_rem_le hc
            rw [hc] at h; dsimp only at h; rw [Nat.min_eq_left hr₁] at h
            rw [evalExpr_add_fuel fuel' env c vc r₁ k hc]; dsimp only
            rw [Nat.min_eq_left (by omega : r₁ + k ≤ fuel' + k)]
            split_ifs at h with hcond
            · simp only [hcond, ↓reduceIte]; exact evalExpr_add_fuel r₁ env t v r k h
            · simp only [hcond, ↓reduceIte]; exact evalExpr_add_fuel r₁ env f v r k h
      | letE e₁ e₂ =>
          simp only [evalExpr] at h ⊢
          rcases he₁ : evalExpr fuel' env e₁ with _ | ⟨v₁, r₁⟩
          · simp only [he₁, reduceCtorEq] at h
          · have hr₁ := evalExpr_rem_le he₁
            rw [he₁] at h; dsimp only at h; rw [Nat.min_eq_left hr₁] at h
            rw [evalExpr_add_fuel fuel' env e₁ v₁ r₁ k he₁]; dsimp only
            rw [Nat.min_eq_left (by omega : r₁ + k ≤ fuel' + k)]
            exact evalExpr_add_fuel r₁ (v₁ :: env) e₂ v r k h
      | fstE e | sndE e | binLenE e =>
          simp only [evalExpr] at h ⊢
          exact evalExpr_add_un_cost (evalExpr · env e) h (fun v₁ r₁ => evalExpr_add_fuel fuel' env e v₁ r₁ k)
      | loopBits xs init step =>
          simp only [evalExpr] at h ⊢
          rcases hxs : evalExpr fuel' env xs with _ | ⟨vxs, r₁⟩
          · simp only [hxs, reduceCtorEq] at h
          · have hr₁ := evalExpr_rem_le hxs
            rw [hxs] at h; dsimp only at h; rw [Nat.min_eq_left hr₁] at h
            rw [evalExpr_add_fuel fuel' env xs vxs r₁ k hxs]; dsimp only
            rw [Nat.min_eq_left (by omega : r₁ + k ≤ fuel' + k)]
            rcases hi : evalExpr r₁ env init with _ | ⟨vacc, r₂⟩
            · simp only [hi, reduceCtorEq] at h
            · have hr₂ := Nat.le_trans (evalExpr_rem_le hi) hr₁
              rw [hi] at h; dsimp only at h; rw [Nat.min_eq_left hr₂] at h
              rw [evalExpr_add_fuel r₁ env init vacc r₂ k hi]; dsimp only
              rw [Nat.min_eq_left (by omega : r₂ + k ≤ fuel' + k)]
              exact evalLoop_add_fuel r₂ env vxs vacc step v r k h
      | callBounded codeE argE budgetE =>
          simp only [evalExpr] at h ⊢
          rcases hc : evalExpr fuel' env codeE with _ | ⟨code, r₁⟩
          · simp only [hc, reduceCtorEq] at h
          · have hr₁ := evalExpr_rem_le hc
            rw [hc] at h; dsimp only at h; rw [Nat.min_eq_left hr₁] at h
            rw [evalExpr_add_fuel fuel' env codeE code r₁ k hc]; dsimp only
            rw [Nat.min_eq_left (by omega : r₁ + k ≤ fuel' + k)]
            rcases ha : evalExpr r₁ env argE with _ | ⟨arg, r₂⟩
            · simp only [ha, reduceCtorEq] at h
            · have hr₂ := Nat.le_trans (evalExpr_rem_le ha) hr₁
              rw [ha] at h; dsimp only at h; rw [Nat.min_eq_left hr₂] at h
              rw [evalExpr_add_fuel r₁ env argE arg r₂ k ha]; dsimp only
              rw [Nat.min_eq_left (by omega : r₂ + k ≤ fuel' + k)]
              rcases hb : evalExpr r₂ env budgetE with _ | ⟨bud, r₃⟩
              · simp only [hb, reduceCtorEq] at h
              · have hr₃ := Nat.le_trans (evalExpr_rem_le hb) hr₂
                rw [hb] at h; dsimp only at h; rw [Nat.min_eq_left hr₃] at h
                rw [evalExpr_add_fuel r₂ env budgetE bud r₃ k hb]; dsimp only
                rw [Nat.min_eq_left (by omega : r₃ + k ≤ fuel' + k)]
                split_ifs at h with hlt
                injection h with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
                have hlt' : bud.length + code.length < r₃ + k := by omega
                simp only [hlt', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]; omega
      | simBinary c a b | simZeroRAM c a b =>
          simp only [evalExpr] at h ⊢
          exact evalExpr_add_tern_cost (fun v₁ r₁ => evalExpr_add_fuel fuel' env c v₁ r₁ k)
            (fun r₁ _ v₂ r₂ => evalExpr_add_fuel r₁ env a v₂ r₂ k)
            (fun r₂ _ v₃ r₃ => evalExpr_add_fuel r₂ env b v₃ r₃ k) h
  termination_by fuel _ _ _ _ _ => (fuel, 1)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (by omega)

/-- Adding `k` extra units of fuel to a succeeding `evalLoop` run produces the same value with `r + k` fuel remaining. -/
theorem evalLoop_add_fuel :
    ∀ (fuel : Nat) (env : List Word) (xs acc : Word) (step : WordExpr) (v : Word) (r k : Nat),
      evalLoop fuel env xs acc step = some (v, r) → evalLoop (fuel + k) env xs acc step = some (v, r + k)
  | fuel, _, [], acc, _, v, r, k, h => by
      simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp only [evalLoop]
  | 0, _, _ :: _, _, _, _, _, _, h => by simp only [evalLoop, reduceCtorEq] at h
  | fuel' + 1, env, b :: bs, acc, step, v, r, k, h => by
      rw [show (fuel' + 1) + k = (fuel' + k) + 1 by omega]
      simp only [evalLoop] at h ⊢
      rcases hs : evalExpr fuel' ([b] :: acc :: env) step with _ | ⟨acc', r₁⟩
      · simp only [hs, reduceCtorEq] at h
      · have hr₁ := evalExpr_rem_le hs
        have hm₁ : min r₁ fuel' = r₁ := Nat.min_eq_left hr₁
        have hm₁' : min (r₁ + k) (fuel' + k) = r₁ + k := Nat.min_eq_left (by omega)
        rw [hs] at h; dsimp only at h; rw [hm₁] at h
        rw [evalExpr_add_fuel fuel' ([b] :: acc :: env) step acc' r₁ k hs]; dsimp only; rw [hm₁']
        exact evalLoop_add_fuel r₁ env bs acc' step v r k h
  termination_by fuel _ xs _ _ _ _ _ => (fuel, xs.length + 2)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (by omega)
end

/-- Fuel monotonicity of `evalExpr`: succeeding at `f₁ ≤ f₂` implies succeeding at `f₂` with the same value and `r + (f₂ - f₁)` fuel left. -/
theorem evalExpr_mono {f₁ f₂ : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (hle : f₁ ≤ f₂) (h : evalExpr f₁ env e = some (v, r)) :
    evalExpr f₂ env e = some (v, r + (f₂ - f₁)) := by
  have hadd := evalExpr_add_fuel f₁ env e v r (f₂ - f₁) h
  rwa [Nat.add_sub_of_le hle] at hadd

/-- Determinism of `evalExpr` across fuel budgets: two terminating evaluations of the same expression and environment agree on their output value. -/
theorem evalExpr_eq_of_le {f₁ f₂ : Nat} {env : List Word} {e : WordExpr} {v₁ v₂ : Word} {r₁ r₂ : Nat}
    (h₁ : evalExpr f₁ env e = some (v₁, r₁)) (h₂ : evalExpr f₂ env e = some (v₂, r₂)) :
    v₁ = v₂ := by
  rcases Nat.le_total f₁ f₂ with hle | hle
  · have hm := evalExpr_mono hle h₁
    rw [h₂] at hm; exact (Prod.mk.inj (Option.some.inj hm)).1.symm
  · have hm := evalExpr_mono hle h₂
    rw [h₁] at hm; exact (Prod.mk.inj (Option.some.inj hm)).1

/-- Depth-closure check ensuring `evalExpr` only depends on the first `depth` env slots. -/
def IsClosed (depth : Nat) : WordExpr → Bool
  | .var idx => decide (idx < depth)
  | .const _ => true
  | .consBit _ e | .headBit e | .tailW e | .isNil e | .fstE e | .sndE e | .binLenE e =>
      IsClosed depth e
  | .eqWord e₁ e₂ | .appendE e₁ e₂ | .pairE e₁ e₂ =>
      IsClosed depth e₁ && IsClosed depth e₂
  | .ite c t f => IsClosed depth c && IsClosed depth t && IsClosed depth f
  | .letE v body => IsClosed depth v && IsClosed (depth + 1) body
  | .loopBits xs init step =>
      IsClosed depth xs && IsClosed depth init && IsClosed (depth + 2) step
  | .callBounded c a b | .simBinary c a b | .simZeroRAM c a b =>
      IsClosed depth c && IsClosed depth a && IsClosed depth b

mutual
/-- Evaluation of a `depth`-closed `WordExpr` depends only on the first `depth` entries of the environment. -/
theorem evalExpr_take_congr :
    ∀ (fuel : Nat) (depth : Nat) (env₁ env₂ : List Word) (e : WordExpr),
      IsClosed depth e = true → env₁.take depth = env₂.take depth →
      evalExpr fuel env₁ e = evalExpr fuel env₂ e
  | 0, _, _, _, _, _, _ => by simp only [evalExpr]
  | fuel' + 1, depth, env₁, env₂, e, hc, htake => by
      cases e with
      | var idx =>
          have hid : idx < depth := decide_eq_true_eq.mp hc
          have heq : env₁[idx]? = env₂[idx]? := by
            have htk := congrArg (fun (l : List Word) => l[idx]?) htake
            rwa [List.getElem?_take_of_lt hid, List.getElem?_take_of_lt hid] at htk
          simp only [evalExpr, heq]
      | const _ => simp only [evalExpr]
      | consBit _ e | headBit e | tailW e | isNil e | fstE e | sndE e | binLenE e =>
          simp only [IsClosed] at hc
          simp only [evalExpr, evalExpr_take_congr fuel' depth env₁ env₂ e hc htake]
      | eqWord e₁ e₂ | appendE e₁ e₂ | pairE e₁ e₂ =>
          simp only [IsClosed, Bool.and_eq_true] at hc
          simp only [evalExpr, evalExpr_take_congr fuel' depth env₁ env₂ e₁ hc.1 htake]
          cases evalExpr fuel' env₂ e₁ with
          | none => rfl
          | some p => simp only [evalExpr_take_congr (min p.2 fuel') depth env₁ env₂ e₂ hc.2 htake]
      | ite c t f =>
          simp only [IsClosed, Bool.and_eq_true] at hc
          simp only [evalExpr, evalExpr_take_congr fuel' depth env₁ env₂ c hc.1.1 htake]
          cases evalExpr fuel' env₂ c with
          | none => rfl
          | some p =>
              dsimp only
              split_ifs
              · exact evalExpr_take_congr (min p.2 fuel') depth env₁ env₂ t hc.1.2 htake
              · exact evalExpr_take_congr (min p.2 fuel') depth env₁ env₂ f hc.2 htake
      | letE v body =>
          simp only [IsClosed, Bool.and_eq_true] at hc
          simp only [evalExpr, evalExpr_take_congr fuel' depth env₁ env₂ v hc.1 htake]
          cases evalExpr fuel' env₂ v with
          | none => rfl
          | some p =>
              exact evalExpr_take_congr (min p.2 fuel') (depth + 1) (p.1 :: env₁) (p.1 :: env₂)
                body hc.2 (by simp only [List.take_succ_cons, htake])
      | loopBits xs init step =>
          simp only [IsClosed, Bool.and_eq_true] at hc
          simp only [evalExpr, evalExpr_take_congr fuel' depth env₁ env₂ xs hc.1.1 htake]
          cases evalExpr fuel' env₂ xs with
          | none => rfl
          | some p₁ =>
              simp only [evalExpr_take_congr (min p₁.2 fuel') depth env₁ env₂ init hc.1.2 htake]
              cases evalExpr (min p₁.2 fuel') env₂ init with
              | none => rfl
              | some p₂ =>
                  exact evalLoop_take_congr (min p₂.2 fuel') depth env₁ env₂ p₁.1 p₂.1 step hc.2 htake
      | callBounded c a b | simBinary c a b | simZeroRAM c a b =>
          simp only [IsClosed, Bool.and_eq_true] at hc
          simp only [evalExpr, evalExpr_take_congr fuel' depth env₁ env₂ c hc.1.1 htake]
          cases evalExpr fuel' env₂ c with
          | none => rfl
          | some p₁ =>
              simp only [evalExpr_take_congr (min p₁.2 fuel') depth env₁ env₂ a hc.1.2 htake]
              cases evalExpr (min p₁.2 fuel') env₂ a with
              | none => rfl
              | some p₂ =>
                  simp only [evalExpr_take_congr (min p₂.2 fuel') depth env₁ env₂ b hc.2 htake]
  termination_by fuel _ _ _ _ _ _ => (fuel, 1)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (Nat.lt_succ_of_le (Nat.min_le_right _ _))

/-- Evaluation of `evalLoop` with a `(depth + 2)`-closed step body depends only on the first `depth` entries of the outer environment. -/
theorem evalLoop_take_congr :
    ∀ (fuel : Nat) (depth : Nat) (env₁ env₂ : List Word) (xs acc : Word) (step : WordExpr),
      IsClosed (depth + 2) step = true → env₁.take depth = env₂.take depth →
      evalLoop fuel env₁ xs acc step = evalLoop fuel env₂ xs acc step
  | _, _, _, _, [], _, _, _, _ => by simp only [evalLoop]
  | 0, _, _, _, _ :: _, _, _, _, _ => by simp only [evalLoop]
  | fuel' + 1, depth, env₁, env₂, b :: bs, acc, step, hc, htake => by
      simp only [evalLoop]
      have h1 : evalExpr fuel' ([b] :: acc :: env₁) step =
          evalExpr fuel' ([b] :: acc :: env₂) step :=
        evalExpr_take_congr fuel' (depth + 2) ([b] :: acc :: env₁) ([b] :: acc :: env₂) step hc
          (by simp [List.take_succ_cons, htake])
      rw [h1]
      cases evalExpr fuel' ([b] :: acc :: env₂) step with
      | none => rfl
      | some p => exact evalLoop_take_congr (min p.2 fuel') depth env₁ env₂ bs p.1 step hc htake
  termination_by fuel _ _ _ xs _ _ _ _ => (fuel, xs.length + 2)
  decreasing_by
    all_goals
      simp only [Prod.lex_def]
      first
      | exact Or.inl (Nat.lt_succ_self _)
      | exact Or.inl (Nat.lt_succ_of_le (Nat.min_le_right _ _))
end

/-- A 1-closed `WordExpr` evaluates identically in `x :: rest` and in the singleton environment `[x]`. -/
theorem evalExpr_closed1 (fuel : Nat) (e : WordExpr) (hc : IsClosed 1 e = true)
    (x : Word) (rest : List Word) :
    evalExpr fuel (x :: rest) e = evalExpr fuel [x] e :=
  evalExpr_take_congr fuel 1 (x :: rest) [x] e hc rfl

/-- Polynomial-time witness for a `Word → Word` function in `WordExpr`. -/
structure PolyWitness (f : Word → Word) where
  prog : WordExpr
  closed : IsClosed 1 prog = true
  coeff : Nat
  deg : Nat
  spec : ∀ x : Word, ∃ r, evalExpr (coeff * (x.length + 1) ^ deg) [x] prog = some (f x, r)

/-- Uniform polynomial-time computability on `Word → Word`. -/
def PolyTimeFn (f : Word → Word) : Prop := Nonempty (PolyWitness f)

/-- `PolyTimeFn` is invariant under pointwise equality of functions. -/
theorem PolyTimeFn.of_eq {f g : Word → Word} (hf : PolyTimeFn f) (heq : ∀ x, f x = g x) :
    PolyTimeFn g := by
  rcases hf with ⟨w⟩
  exact ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun x => by simpa only [heq x] using w.spec x⟩⟩

/-- Binary polynomial-time computability via `pairWord`. -/
def PolyTimeFn2 (g : Word → Word → Word) : Prop :=
  PolyTimeFn (fun z => g (fstWord z) (sndWord z))

/-- Polynomial-time Boolean predicate on pairs `(x, y)` via `pairWord`. -/
def PolyTimeBoolFn2 (p : Word → Word → Bool) : Prop :=
  PolyTimeFn (fun z => [p (fstWord z) (sndWord z)])

/-! ### Polynomial Arithmetic & `WordExpr` Closure Toolkit -/

/-- Any positive natural number raised to any power `d` remains positive. -/
theorem nat_pow_pos {a : Nat} (ha : 0 < a) (d : Nat) : 0 < a ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha

/-- For `1 ≤ n`, a constant `c` is bounded by `c * n ^ d`. -/
theorem poly_const_le {n : Nat} (hn : 1 ≤ n) (c d : Nat) : c ≤ c * n ^ d := by
  calc c = c * 1 := (Nat.mul_one c).symm
    _ ≤ c * n ^ d := Nat.mul_le_mul_left c (nat_pow_pos hn d)

/-- Combines two monomials `c₁ * n^d₁ + c₂ * n^d₂` into `(c₁ + c₂) * n^(max d₁ d₂)` for `1 ≤ n`. -/
theorem poly_term_le {n : Nat} (hn : 1 ≤ n) (c₁ d₁ c₂ d₂ : Nat) :
    c₁ * n ^ d₁ + c₂ * n ^ d₂ ≤ (c₁ + c₂) * n ^ max d₁ d₂ := by
  have h1 : n ^ d₁ ≤ n ^ max d₁ d₂ := Nat.pow_le_pow_right hn (le_max_left d₁ d₂)
  have h2 : n ^ d₂ ≤ n ^ max d₁ d₂ := Nat.pow_le_pow_right hn (le_max_right d₁ d₂)
  calc c₁ * n ^ d₁ + c₂ * n ^ d₂
      ≤ c₁ * n ^ max d₁ d₂ + c₂ * n ^ max d₁ d₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)
    _ = (c₁ + c₂) * n ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm

/-- Product identity `(c₁ * n^d₁) * (c₂ * n^d₂) = (c₁ * c₂) * n^(d₁ + d₂)`. -/
theorem poly_mul_le (c₁ d₁ c₂ d₂ n : Nat) :
    (c₁ * n ^ d₁) * (c₂ * n ^ d₂) = (c₁ * c₂) * n ^ (d₁ + d₂) := by
  rw [Nat.pow_add]
  calc (c₁ * n ^ d₁) * (c₂ * n ^ d₂)
      = (c₁ * c₂) * (n ^ d₁ * n ^ d₂) := by rw [Nat.mul_assoc, Nat.mul_left_comm (n ^ d₁), ← Nat.mul_assoc]

/-- Monomial upper bound for substituting a polynomial `cf * n^df + 1` into `cg * (·)^dg` when `1 ≤ n`. -/
theorem poly_comp_bound (cf df cg dg n : Nat) (hn : 1 ≤ n) :
    cg * (cf * n ^ df + 1) ^ dg ≤ cg * (cf + 1) ^ dg * n ^ (df * dg) := by
  have h1 : cf * n ^ df + 1 ≤ (cf + 1) * n ^ df := by
    calc cf * n ^ df + 1
        ≤ cf * n ^ df + n ^ df := Nat.add_le_add_left (nat_pow_pos hn df) _
      _ = (cf + 1) * n ^ df := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : (cf * n ^ df + 1) ^ dg ≤ ((cf + 1) * n ^ df) ^ dg :=
    Nat.pow_le_pow_left h1 dg
  have h3 : ((cf + 1) * n ^ df) ^ dg = (cf + 1) ^ dg * n ^ (df * dg) := by
    rw [Nat.mul_pow, Nat.pow_mul]
  calc cg * (cf * n ^ df + 1) ^ dg
      ≤ cg * ((cf + 1) ^ dg * n ^ (df * dg)) := by
          exact Nat.mul_le_mul_left cg (h3 ▸ h2)
    _ = cg * (cf + 1) ^ dg * n ^ (df * dg) := (Nat.mul_assoc _ _ _).symm

/-- Elementary inequality `2 * a + b + 2 ≤ 3 * (a + 1) * (b + 1)` used to bound `pairWord` lengths. -/
theorem poly_pair_bound (a b : Nat) :
    2 * a + b + 2 ≤ 3 * (a + 1) * (b + 1) := by
  have hmul : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [Nat.mul_assoc, hmul]
  omega

/-- `IsClosed` is monotone in the variable depth bound (`d₁ ≤ d₂`). -/
theorem isClosed_mono {d₁ d₂ : Nat} {e : WordExpr} (hle : d₁ ≤ d₂) (hc : IsClosed d₁ e = true) :
    IsClosed d₂ e = true := by
  induction e generalizing d₁ d₂ with
  | var idx =>
      simp only [IsClosed, decide_eq_true_eq] at hc ⊢; omega
  | const _ => rfl
  | consBit _ e ih | headBit e ih | tailW e ih | isNil e ih | fstE e ih | sndE e ih | binLenE e ih =>
      exact ih hle hc
  | eqWord e₁ e₂ ih₁ ih₂ | appendE e₁ e₂ ih₁ ih₂ | pairE e₁ e₂ ih₁ ih₂ =>
      simp only [IsClosed, Bool.and_eq_true] at hc ⊢
      exact ⟨ih₁ hle hc.1, ih₂ hle hc.2⟩
  | ite c t f ihc iht ihf =>
      simp only [IsClosed, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨ihc hle hc.1.1, iht hle hc.1.2⟩, ihf hle hc.2⟩
  | letE v body ihv ihb =>
      simp only [IsClosed, Bool.and_eq_true] at hc ⊢
      exact ⟨ihv hle hc.1, ihb (Nat.add_le_add_right hle 1) hc.2⟩
  | loopBits xs init step ihx ihi ihs =>
      simp only [IsClosed, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨ihx hle hc.1.1, ihi hle hc.1.2⟩, ihs (Nat.add_le_add_right hle 2) hc.2⟩
  | callBounded c a b ihc iha ihb | simBinary c a b ihc iha ihb | simZeroRAM c a b ihc iha ihb =>
      simp only [IsClosed, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨ihc hle hc.1.1, iha hle hc.1.2⟩, ihb hle hc.2⟩

/-- Any `PolyWitness f` bounds the output length `(f x).length ≤ w.coeff * (x.length + 1) ^ w.deg`. -/
theorem PolyWitness.len_le {f : Word → Word} (w : PolyWitness f) (x : Word) :
    (f x).length ≤ w.coeff * (x.length + 1) ^ w.deg := by
  obtain ⟨r, hr⟩ := w.spec x
  have hl := evalExpr_length_le hr
  omega

/-- If `evalExpr` succeeds with fuel `f₀` and `f₀ + margin ≤ fuel`, it succeeds at `fuel` with at least `margin` fuel remaining. -/
theorem evalExpr_ge_rem {f₀ margin fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r₀ : Nat}
    (hle : f₀ + margin ≤ fuel) (h : evalExpr f₀ env e = some (v, r₀)) :
    ∃ r, evalExpr fuel env e = some (v, r) ∧ margin ≤ r ∧ margin ≤ min r fuel := by
  have hm := evalExpr_mono (f₁ := f₀) (f₂ := fuel) (by omega) h
  refine ⟨r₀ + (fuel - f₀), hm, by omega, ?_⟩
  exact le_min (by omega) (by omega)

/-- Evaluates a `PolyWitness f` with explicit leftover fuel `margin` whenever `fuel ≥ w.coeff * (|x| + 1)^w.deg + margin`. -/
theorem polyWitness_eval_margin {f : Word → Word} (w : PolyWitness f) (x : Word)
    {margin fuel : Nat} (hle : w.coeff * (x.length + 1) ^ w.deg + margin ≤ fuel) :
    ∃ r, evalExpr fuel [x] w.prog = some (f x, r) ∧ margin ≤ r ∧ margin ≤ min r fuel := by
  obtain ⟨r₀, hr₀⟩ := w.spec x
  exact evalExpr_ge_rem hle hr₀

/-- The identity function `fun x => x` is in `PolyTimeFn`. -/
theorem polyTimeFn_id : PolyTimeFn (fun x => x) := by
  refine ⟨⟨.var 0, by decide, 1, 1, fun x => ?_⟩⟩
  refine ⟨0, ?_⟩
  rw [Nat.one_mul, Nat.pow_one]
  simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some, Nat.le_refl, ↓reduceIte,
    Nat.sub_self]

/-- Every constant word function `fun _ => w` is in `PolyTimeFn`. -/
theorem polyTimeFn_const (w : Word) : PolyTimeFn (fun _ => w) := by
  refine ⟨⟨.const w, rfl, w.length + 1, 0, fun x => ?_⟩⟩
  refine ⟨0, ?_⟩
  simp only [Nat.pow_zero, Nat.mul_one, evalExpr, Nat.le_refl, ↓reduceIte, Nat.sub_self]

/-- Fuel monotonicity of `evalLoop`: succeeding at `f₁ ≤ f₂` implies succeeding at `f₂` with `r + (f₂ - f₁)` fuel left. -/
theorem evalLoop_mono {f₁ f₂ : Nat} {env : List Word} {xs acc : Word} {step : WordExpr} {v : Word} {r : Nat}
    (hle : f₁ ≤ f₂) (h : evalLoop f₁ env xs acc step = some (v, r)) :
    evalLoop f₂ env xs acc step = some (v, r + (f₂ - f₁)) := by
  have hadd := evalLoop_add_fuel f₁ env xs acc step v r (f₂ - f₁) h
  simpa [Nat.add_sub_of_le hle] using hadd

/-- If `evalLoop` succeeds with fuel `f₀` and `f₀ + margin ≤ fuel`, it succeeds at `fuel` with at least `margin` fuel remaining. -/
theorem evalLoop_ge_rem {f₀ margin fuel : Nat} {env : List Word} {xs acc : Word} {step : WordExpr}
    {v : Word} {r₀ : Nat} (hle : f₀ + margin ≤ fuel)
    (h : evalLoop f₀ env xs acc step = some (v, r₀)) :
    ∃ r, evalLoop fuel env xs acc step = some (v, r) ∧ margin ≤ r :=
  ⟨r₀ + (fuel - f₀), evalLoop_mono (by omega) h, by omega⟩

private theorem evalExpr_var0_rem (x : Word) (c : Nat) :
    evalExpr (c + x.length + 1) [x] (.var 0) = some (x, c) := by
  simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some,
    show x.length ≤ c + x.length by omega, ↓reduceIte, Nat.add_sub_cancel]

/-- Prepending a fixed bit `b` is in `PolyTimeFn`. -/
theorem polyTimeFn_consBit (b : Bool) : PolyTimeFn (fun x => b :: x) := by
  refine ⟨⟨.consBit b (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (2 * x.length + 1 + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem]

/-- Extracting the head bit as a 0- or 1-bit word is in `PolyTimeFn`. -/
theorem polyTimeFn_headBit : PolyTimeFn (fun x => match x with | [] => [] | b :: _ => [b]) := by
  refine ⟨⟨.headBit (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (2 * x.length + 1 + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem]

/-- Taking the tail `x.tail` of a word is in `PolyTimeFn`. -/
theorem polyTimeFn_tailW : PolyTimeFn (fun x => x.tail) := by
  refine ⟨⟨.tailW (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (2 * x.length + 1 + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem]

/-- Testing emptiness `[x.isEmpty]` is in `PolyTimeFn`. -/
theorem polyTimeFn_isNil : PolyTimeFn (fun x => [x.isEmpty]) := by
  refine ⟨⟨.isNil (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (2 * x.length + 1 + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem]

/-- First projection `fstWord` is in `PolyTimeFn`. -/
theorem polyTimeFn_fst : PolyTimeFn fstWord := by
  refine ⟨⟨.fstE (.var 0), rfl, 3, 1, fun x => ⟨x.length, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (x.length + 1 + x.length + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem, show x.length < x.length + 1 + x.length by omega, ↓reduceIte]
  congr 2; omega

/-- Second projection `sndWord` is in `PolyTimeFn`. -/
theorem polyTimeFn_snd : PolyTimeFn sndWord := by
  refine ⟨⟨.sndE (.var 0), rfl, 3, 1, fun x => ⟨x.length, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (x.length + 1 + x.length + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem, show x.length < x.length + 1 + x.length by omega, ↓reduceIte]
  congr 2; omega

/-- Disjoint-sum left injection `tagLeft` is in `PolyTimeFn`. -/
theorem polyTimeFn_tagLeft : PolyTimeFn tagLeft := polyTimeFn_consBit false
/-- Disjoint-sum right injection `tagRight` is in `PolyTimeFn`. -/
theorem polyTimeFn_tagRight : PolyTimeFn tagRight := polyTimeFn_consBit true

/-- Computing the binary length encoding `natToBits x.length` is in `PolyTimeFn`. -/
theorem polyTimeFn_binLen : PolyTimeFn (fun x => natToBits x.length) := by
  refine ⟨⟨.binLenE (.var 0), rfl, 3, 1, fun x => ⟨0, ?_⟩⟩⟩
  rw [Nat.pow_one, show 3 * (x.length + 1) = (2 * x.length + 1 + x.length + 1) + 1 by omega]
  simp only [evalExpr, evalExpr_var0_rem, show 2 * x.length < 2 * x.length + 1 by omega, ↓reduceIte]
  congr 2; omega

/-- `PolyTimeFn` is closed under function composition (`g ∘ f`). -/
theorem polyTimeFn_comp {f g : Word → Word} (hg : PolyTimeFn g) (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => g (f x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let C := wf.coeff + wg.coeff * (wf.coeff + 1) ^ wg.deg + 2
  let D := max wf.deg (wf.deg * wg.deg)
  refine ⟨⟨.letE wf.prog wg.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]
    exact ⟨wf.closed, isClosed_mono (by omega) wg.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bf := wf.coeff * n ^ wf.deg
    let Bg := wg.coeff * (Bf + 1) ^ wg.deg
    have hBg : Bg ≤ wg.coeff * (wf.coeff + 1) ^ wg.deg * n ^ (wf.deg * wg.deg) :=
      poly_comp_bound wf.coeff wf.deg wg.coeff wg.deg n hn
    have hsum : Bf + Bg + 2 ≤ C * n ^ D := by
      have h1 : Bf + wg.coeff * (wf.coeff + 1) ^ wg.deg * n ^ (wf.deg * wg.deg) ≤
          (wf.coeff + wg.coeff * (wf.coeff + 1) ^ wg.deg) * n ^ D :=
        poly_term_le hn wf.coeff wf.deg (wg.coeff * (wf.coeff + 1) ^ wg.deg) (wf.deg * wg.deg)
      have h2 : 2 ≤ 2 * n ^ D := by
        have := nat_pow_pos hn D; omega
      have h3 : (wf.coeff + wg.coeff * (wf.coeff + 1) ^ wg.deg) * n ^ D + 2 * n ^ D = C * n ^ D := by
        rw [← Nat.add_mul]
      omega
    have hpos : 0 < C * n ^ D := by omega
    have hpred : Bf + (Bg + 1) ≤ C * n ^ D - 1 := by omega
    obtain ⟨r₁, hr₁, hr₁m, hm₁⟩ := polyWitness_eval_margin wf x hpred
    have hfx : (f x).length ≤ Bf := wf.len_le x
    have hfg : wg.coeff * ((f x).length + 1) ^ wg.deg ≤ min r₁ (C * n ^ D - 1) := by
      have hpow : ((f x).length + 1) ^ wg.deg ≤ (Bf + 1) ^ wg.deg :=
        Nat.pow_le_pow_left (by omega) wg.deg
      have hmul : wg.coeff * ((f x).length + 1) ^ wg.deg ≤ Bg :=
        Nat.mul_le_mul_left wg.coeff hpow
      omega
    obtain ⟨r₂, hr₂⟩ := wg.spec (f x)
    have hmono := evalExpr_mono hfg hr₂
    refine ⟨r₂ + (min r₁ (C * n ^ D - 1) - wg.coeff * ((f x).length + 1) ^ wg.deg), ?_⟩
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    simp only [evalExpr, hr₁]
    rw [evalExpr_closed1 _ wg.prog wg.closed (f x) [x]]
    exact hmono

/-- `PolyTimeFn` closure under prepending a fixed bit `b`. -/
theorem polyTimeFn_consBit_of {f : Word → Word} (hf : PolyTimeFn f) (b : Bool) :
    PolyTimeFn (fun x => b :: f x) :=
  polyTimeFn_comp (polyTimeFn_consBit b) hf

/-- `PolyTimeFn` closure under extracting the head bit. -/
theorem polyTimeFn_headBit_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  polyTimeFn_comp polyTimeFn_headBit hf

/-- `PolyTimeFn` closure under taking `.tail`. -/
theorem polyTimeFn_tailW_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => (f x).tail) :=
  polyTimeFn_comp polyTimeFn_tailW hf

/-- `PolyTimeFn` closure under testing emptiness. -/
theorem polyTimeFn_isNil_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [(f x).isEmpty]) :=
  polyTimeFn_comp polyTimeFn_isNil hf

/-- `PolyTimeFn` closure under `fstWord`. -/
theorem polyTimeFn_fst_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => fstWord (f x)) :=
  polyTimeFn_comp polyTimeFn_fst hf

/-- `PolyTimeFn` closure under `sndWord`. -/
theorem polyTimeFn_snd_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => sndWord (f x)) :=
  polyTimeFn_comp polyTimeFn_snd hf

/-- `PolyTimeFn` closure under `tagLeft`. -/
theorem polyTimeFn_tagLeft_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => tagLeft (f x)) :=
  polyTimeFn_comp polyTimeFn_tagLeft hf

/-- `PolyTimeFn` closure under `tagRight`. -/
theorem polyTimeFn_tagRight_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => tagRight (f x)) :=
  polyTimeFn_comp polyTimeFn_tagRight hf

/-- `PolyTimeFn` closure under computing `natToBits (f x).length`. -/
theorem polyTimeFn_binLen_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => natToBits (f x).length) :=
  polyTimeFn_comp polyTimeFn_binLen hf

/-- `PolyTimeFn` is closed under `pairWord (f x) (g x)`. -/
theorem polyTimeFn_pair {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => pairWord (f x) (g x)) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let C := 3 * wf.coeff + 2 * wg.coeff + 3
  let D := max wf.deg wg.deg
  refine ⟨⟨.pairE wf.prog wg.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨wf.closed, wg.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bf := wf.coeff * n ^ wf.deg
    let Bg := wg.coeff * n ^ wg.deg
    have hpowf : n ^ wf.deg ≤ n ^ D := Nat.pow_le_pow_right hn (le_max_left _ _)
    have hpowg : n ^ wg.deg ≤ n ^ D := Nat.pow_le_pow_right hn (le_max_right _ _)
    have hBf : Bf ≤ wf.coeff * n ^ D := Nat.mul_le_mul_left _ hpowf
    have hBg : Bg ≤ wg.coeff * n ^ D := Nat.mul_le_mul_left _ hpowg
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have hsum : Bf + (Bg + (2 * Bf + Bg + 1)) + 1 ≤ C * n ^ D := by
      have hmulC : C * n ^ D = (3 * wf.coeff + 2 * wg.coeff + 3) * n ^ D := rfl
      rw [hmulC]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    have hpos : 0 < C * n ^ D := by omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wf x (by omega : Bf + (Bg + (2 * Bf + Bg + 1)) ≤ C * n ^ D - 1)
    obtain ⟨r₂, hr₂, hr₂m, _⟩ := polyWitness_eval_margin wg x (by omega : Bg + (2 * Bf + Bg + 1) ≤ min r₁ (C * n ^ D - 1))
    have hfx : (f x).length ≤ Bf := wf.len_le x
    have hgx : (g x).length ≤ Bg := wg.len_le x
    have hlt : 2 * (f x).length + (g x).length < r₂ := by omega
    refine ⟨r₂ - (2 * (f x).length + (g x).length + 1), ?_⟩
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    simp only [evalExpr, hr₁, hr₂, hlt, ↓reduceIte]

/-- `PolyTimeFn` is closed under word concatenation `f x ++ g x`. -/
theorem polyTimeFn_append {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => f x ++ g x) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let C := 2 * wf.coeff + 2 * wg.coeff + 3
  let D := max wf.deg wg.deg
  refine ⟨⟨.appendE wf.prog wg.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨wf.closed, wg.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bf := wf.coeff * n ^ wf.deg
    let Bg := wg.coeff * n ^ wg.deg
    have hBf : Bf ≤ wf.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
    have hBg : Bg ≤ wg.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have hsum : Bf + (Bg + (Bf + Bg + 1)) + 1 ≤ C * n ^ D := by
      have hmulC : C * n ^ D = (2 * wf.coeff + 2 * wg.coeff + 3) * n ^ D := rfl
      rw [hmulC]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wf x (by omega : Bf + (Bg + (Bf + Bg + 1)) ≤ C * n ^ D - 1)
    obtain ⟨r₂, hr₂, hr₂m, _⟩ := polyWitness_eval_margin wg x (by omega : Bg + (Bf + Bg + 1) ≤ min r₁ (C * n ^ D - 1))
    have hfx : (f x).length ≤ Bf := wf.len_le x
    have hgx : (g x).length ≤ Bg := wg.len_le x
    have hlt : (f x).length + (g x).length < r₂ := by omega
    refine ⟨r₂ - ((f x).length + (g x).length + 1), ?_⟩
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    simp only [evalExpr, hr₁, hr₂, hlt, ↓reduceIte]

/-- `PolyTimeFn` is closed under word equality testing `[f x == g x]`. -/
theorem polyTimeFn_eq {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [f x == g x]) := by
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let C := 2 * wf.coeff + wg.coeff + 3
  let D := max wf.deg wg.deg
  refine ⟨⟨.eqWord wf.prog wg.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨wf.closed, wg.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bf := wf.coeff * n ^ wf.deg
    let Bg := wg.coeff * n ^ wg.deg
    have hBf : Bf ≤ wf.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
    have hBg : Bg ≤ wg.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have hsum : Bf + (Bg + (Bf + 1)) + 1 ≤ C * n ^ D := by
      have hmulC : C * n ^ D = (2 * wf.coeff + wg.coeff + 3) * n ^ D := rfl
      rw [hmulC]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wf x (by omega : Bf + (Bg + (Bf + 1)) ≤ C * n ^ D - 1)
    obtain ⟨r₂, hr₂, hr₂m, _⟩ := polyWitness_eval_margin wg x (by omega : Bg + (Bf + 1) ≤ min r₁ (C * n ^ D - 1))
    have hfx : (f x).length ≤ Bf := wf.len_le x
    have hlt : min (f x).length (g x).length < r₂ := by
      have : min (f x).length (g x).length ≤ (f x).length := Nat.min_le_left _ _
      omega
    refine ⟨r₂ - (min (f x).length (g x).length + 1), ?_⟩
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    simp only [evalExpr, hr₁, hr₂, hlt, ↓reduceIte]

/-- `PolyTimeFn` is closed under conditional branching on `(c x).head? == some true`. -/
theorem polyTimeFn_ite {c t f : Word → Word}
    (hc : PolyTimeFn c) (ht : PolyTimeFn t) (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => if (c x).head? == some true then t x else f x) := by
  rcases hc with ⟨wc⟩
  rcases ht with ⟨wt⟩
  rcases hf with ⟨wf⟩
  let C := wc.coeff + wt.coeff + wf.coeff + 2
  let D := max wc.deg (max wt.deg wf.deg)
  refine ⟨⟨.ite wc.prog wt.prog wf.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨⟨wc.closed, wt.closed⟩, wf.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bc := wc.coeff * n ^ wc.deg
    let Bt := wt.coeff * n ^ wt.deg
    let Bf := wf.coeff * n ^ wf.deg
    have hBc : Bc ≤ wc.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
    have hBt : Bt ≤ wt.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hBf : Bf ≤ wf.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have hsum : Bc + (Bt + Bf) + 1 ≤ C * n ^ D := by
      have hmulC : C * n ^ D = (wc.coeff + wt.coeff + wf.coeff + 2) * n ^ D := rfl
      rw [hmulC]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wc x (by omega : Bc + (Bt + Bf) ≤ C * n ^ D - 1)
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    by_cases hcond : ((c x).head? == some true) = true
    · obtain ⟨r₂, hr₂, _, _⟩ := polyWitness_eval_margin wt x (by omega : Bt + 0 ≤ min r₁ (C * n ^ D - 1))
      refine ⟨r₂, ?_⟩
      simp only [evalExpr, hr₁, hcond, ↓reduceIte, hr₂]
    · obtain ⟨r₂, hr₂, _, _⟩ := polyWitness_eval_margin wf x (by omega : Bf + 0 ≤ min r₁ (C * n ^ D - 1))
      refine ⟨r₂, ?_⟩
      simp only [evalExpr, hr₁, hcond, Bool.false_eq_true, ↓reduceIte, hr₂]

/-- `PolyTimeFn` is closed under Boolean `if p x then t x else f x` when `[p x]` is in `PolyTimeFn`. -/
theorem polyTimeFn_iteBool {p : Word → Bool} {t f : Word → Word}
    (hp : PolyTimeFn (fun x => [p x])) (ht : PolyTimeFn t) (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => if p x then t x else f x) :=
  (polyTimeFn_ite hp ht hf).of_eq fun x => by cases p x <;> rfl

/-- Composing a binary `PolyTimeFn2 h` with unary `PolyTimeFn` arguments `f` and `g` stays in `PolyTimeFn`. -/
theorem polyTimeFn_comp2 {h : Word → Word → Word} {f g : Word → Word}
    (hh : PolyTimeFn2 h) (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => h (f x) (g x)) := by
  have hp := polyTimeFn_pair hf hg
  have hc := polyTimeFn_comp hh hp
  simpa only [fstWord_pairWord, sndWord_pairWord] using hc

/-- `PolyTimeFn2` is closed under pointwise `pairWord`. -/
theorem polyTimeFn_pair2 {f g : Word → Word → Word}
    (hf : PolyTimeFn2 f) (hg : PolyTimeFn2 g) :
    PolyTimeFn2 (fun x y => pairWord (f x y) (g x y)) :=
  polyTimeFn_pair hf hg

/-- Definitional unfolding of `PolyTimeBoolFn2 p` as `PolyTimeFn (fun z => [p (fstWord z) (sndWord z)])`. -/
theorem polyTimeBoolFn2_iff {p : Word → Word → Bool} :
    PolyTimeBoolFn2 p ↔ PolyTimeFn (fun z => [p (fstWord z) (sndWord z)]) :=
  Iff.rfl

/-- Composing a binary predicate `PolyTimeBoolFn2 p` with unary `PolyTimeFn` maps `f` and `g` yields a `PolyTimeFn` Boolean indicator. -/
theorem polyTimeBoolFn2_comp {p : Word → Word → Bool} {f g : Word → Word}
    (hp : PolyTimeBoolFn2 p) (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [p (f x) (g x)]) := by
  have hp2 : PolyTimeFn2 (fun x y => [p x y]) := hp
  exact polyTimeFn_comp2 hp2 hf hg

/-- Base fuel bound showing `evalLoop` with step `.consBit true (.var 1)` prepends `xs.length` `true` bits onto `acc`. -/
theorem evalLoop_consBit_true_base :
    ∀ (xs acc : Word) (env : List Word),
      ∃ r, evalLoop (xs.length * (acc.length + xs.length + 4)) env xs acc (.consBit true (.var 1)) =
        some (List.replicate xs.length true ++ acc, r)
  | [], acc, env => by
      simp only [List.length_nil, Nat.zero_mul, evalLoop, List.replicate_zero, List.nil_append]
      exact ⟨0, rfl⟩
  | b :: bs, acc, env => by
      let m := bs.length
      have ih := evalLoop_consBit_true_base bs (true :: acc) env
      obtain ⟨r_rec, hrec⟩ := ih
      have hrec_len : (true :: acc).length + bs.length + 4 = acc.length + m + 5 := by
        simp only [List.length_cons, m]; omega
      rw [hrec_len] at hrec
      let F_step := acc.length + m + 5
      let F_rec := m * (acc.length + m + 5)
      let F_tot := (m + 1) * (acc.length + (m + 1) + 4)
      have hFtot : F_tot = F_rec + F_step := by
        dsimp only [F_tot, F_rec, F_step]
        rw [show acc.length + (m + 1) + 4 = acc.length + m + 5 by omega, Nat.add_mul, Nat.one_mul]
      have hmin : min (F_tot - 4 - acc.length) (F_tot - 1) = F_tot - 4 - acc.length := by
        dsimp only [F_tot, F_rec, F_step] at hFtot ⊢; omega
      have hge : F_rec ≤ F_tot - 4 - acc.length := by omega
      have heval : evalExpr (F_tot - 1) ([b] :: acc :: env) (.consBit true (.var 1)) =
          some (true :: acc, F_tot - 4 - acc.length) := by
        have hpos3 : acc.length ≤ F_tot - 3 := by omega
        rw [show F_tot - 1 = (F_tot - 2) + 1 by omega]
        simp only [evalExpr]
        rw [show F_tot - 2 = (F_tot - 3) + 1 by omega]
        simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          hpos3, ↓reduceIte, show F_tot - 3 - acc.length = (F_tot - 4 - acc.length) + 1 by omega]
      have hloop := evalLoop_mono (env := env) (xs := bs) (acc := true :: acc)
        (step := .consBit true (.var 1)) hge hrec
      have hrep : List.replicate bs.length true ++ (true :: acc) =
          List.replicate (b :: bs).length true ++ acc := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc]; rfl
      refine ⟨r_rec + (F_tot - 4 - acc.length - F_rec), ?_⟩
      change evalLoop F_tot env (b :: bs) acc (.consBit true (.var 1)) =
        some (List.replicate (b :: bs).length true ++ acc, r_rec + (F_tot - 4 - acc.length - F_rec))
      conv_lhs => rw [show F_tot = (F_tot - 1) + 1 by omega]
      simp only [evalLoop, heval, hmin]
      rw [← hrep]
      exact hloop

/-- Margin-carrying version of `evalLoop_consBit_true_base` preserving at least `margin` leftover fuel. -/
theorem evalLoop_consBit_true {xs acc : Word} {env : List Word} {margin fuel : Nat}
    (hle : xs.length * (acc.length + xs.length + 4) + margin ≤ fuel) :
    ∃ r, evalLoop fuel env xs acc (.consBit true (.var 1)) =
      some (List.replicate xs.length true ++ acc, r) ∧ margin ≤ r := by
  obtain ⟨r₀, hr₀⟩ := evalLoop_consBit_true_base xs acc env
  exact evalLoop_ge_rem hle hr₀

/-- `SATCertificate.unary n` equals `List.replicate n true ++ [false]`. -/
theorem satUnary_eq_replicate (n : Nat) :
    SATCertificate.unary n = List.replicate n true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [SATCertificate.unary, ih, List.replicate_succ]

/-- Computing the unary length encoding `SATCertificate.unary x.length` is in `PolyTimeFn`. -/
theorem polyTimeFn_unary : PolyTimeFn (fun x => SATCertificate.unary x.length) := by
  refine ⟨⟨.loopBits (.var 0) (.const [false]) (.consBit true (.var 1)), rfl, 10, 2, fun x => ?_⟩⟩
  let n := x.length + 1
  let F := 10 * n ^ 2
  have hF : F ≥ (x.length + 1) + 2 + x.length * (1 + x.length + 4) + 5 := by
    have hpow : n ^ 2 = (x.length + 1) * (x.length + 1) := Nat.pow_two _
    have hmul : (x.length + 1) * (x.length + 1) =
        x.length * x.length + 2 * x.length + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hmul2 : x.length * (1 + x.length + 4) = x.length * x.length + 5 * x.length := by
      rw [Nat.mul_add, Nat.mul_add]; omega
    dsimp only [F]; rw [hpow, hmul, hmul2]; omega
  obtain ⟨r, hr, _⟩ := evalLoop_consBit_true (xs := x) (acc := [false]) (env := [x]) (margin := 0)
    (fuel := F - 1 - (x.length + 1) - 2) (by simp only [List.length_cons, List.length_nil, Nat.zero_add]; omega)
  refine ⟨r, ?_⟩
  change evalExpr F [x] (.loopBits (.var 0) (.const [false]) (.consBit true (.var 1))) =
    some (SATCertificate.unary x.length, r)
  rw [satUnary_eq_replicate x.length]
  rw [show F = (F - 1) + 1 by omega]
  simp only [evalExpr]
  have hxvar : evalExpr (F - 1) [x] (.var 0) = some (x, F - 2 - x.length) := by
    rw [show F - 1 = (F - 2) + 1 by omega]
    simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some,
      show x.length ≤ F - 2 by omega, ↓reduceIte]
  rw [hxvar]; dsimp only
  have hmin1 : min (F - 2 - x.length) (F - 1) = F - 2 - x.length := by omega
  rw [hmin1]
  have hconst : evalExpr (F - 2 - x.length) [x] (.const [false]) =
      some ([false], F - 4 - x.length) := by
    rw [show F - 2 - x.length = (F - 3 - x.length) + 1 by omega]
    simp only [evalExpr, List.length_cons, List.length_nil, Nat.zero_add,
      show 1 ≤ F - 3 - x.length by omega, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    omega
  rw [hconst]; dsimp only
  have hmin2 : min (F - 4 - x.length) (F - 1) = F - 4 - x.length := by omega
  rw [hmin2]
  simpa only [show F - 1 - (x.length + 1) - 2 = F - 4 - x.length by omega] using hr

/-- Nested-loop fuel bound showing that iterating `evalLoop_consBit_true` over `ys` prepends `ys.length * xs.length` `true` bits onto `acc`. -/
theorem evalLoop_outerMul_base (xs p x : Word) (hp : sndWord p = xs) :
    ∀ (ys acc : Word),
      ∃ r, evalLoop
          (ys.length * (xs.length + 1) * (acc.length + ys.length * xs.length + 2 * p.length + xs.length + 20))
          [p, x] ys acc (.loopBits (.sndE (.var 2)) (.var 1) (.consBit true (.var 1))) =
        some (List.replicate (ys.length * xs.length) true ++ acc, r)
  | [], acc => by
      simp only [List.length_nil, Nat.zero_mul, evalLoop, List.replicate_zero, List.nil_append]
      exact ⟨0, rfl⟩
  | b :: bs, acc => by
      let k := bs.length
      let S := acc.length + (k + 1) * xs.length + 2 * p.length + xs.length + 20
      let F_step := (xs.length + 1) * S
      let F_rec := k * (xs.length + 1) * S
      let F_tot := (k + 1) * (xs.length + 1) * S
      have hS_eq : (List.replicate xs.length true ++ acc).length + bs.length * xs.length + 2 * p.length + xs.length + 20 = S := by
        simp only [List.length_append, List.length_replicate, S, k]
        rw [Nat.add_mul, Nat.one_mul]; omega
      have ih := evalLoop_outerMul_base xs p x hp bs (List.replicate xs.length true ++ acc)
      obtain ⟨r_rec, hrec⟩ := ih
      rw [hS_eq] at hrec
      have hFtot : F_tot = F_rec + F_step := by
        dsimp only [F_tot, F_rec, F_step]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have hFstep : F_step ≥ xs.length * (acc.length + xs.length + 4) + 2 * p.length + acc.length + 10 := by
        have h1 : (xs.length + 1) * S ≥ (xs.length + 1) * (acc.length + 2 * p.length + xs.length + 20) := by
          apply Nat.mul_le_mul_left; dsimp only [S]; omega
        have h2 : (xs.length + 1) * (acc.length + 2 * p.length + xs.length + 20) =
            xs.length * (acc.length + 2 * p.length + xs.length + 20) + (acc.length + 2 * p.length + xs.length + 20) := by
          rw [Nat.add_mul, Nat.one_mul]
        have h3 : xs.length * (acc.length + xs.length + 4) ≤
            xs.length * (acc.length + 2 * p.length + xs.length + 20) := by
          apply Nat.mul_le_mul_left; omega
        clear * - h1 h2 h3; omega
      let F' := F_tot - 1
      have hF' : F_tot = F' + 1 := by clear * - hFtot hFstep; omega
      have hsnd : evalExpr (F' - 1) ([b] :: acc :: [p, x]) (.sndE (.var 2)) =
          some (xs, F' - 4 - 2 * p.length) := by
        have hv := evalExpr_var_of (env := [b] :: acc :: [p, x]) (i := 2) (v := p) rfl
          (fuel := F' - 2) (by clear * - hFtot hFstep hF'; omega)
        have hs := evalExpr_sndE_of (fuel := F' - 1) (by clear * - hFtot hFstep hF'; omega) hv (by clear * - hFtot hFstep hF'; omega)
        rwa [hp, show F' - 2 - 1 - p.length - (p.length + 1) = F' - 4 - 2 * p.length by clear * -; omega] at hs
      have hmin1 : min (F' - 4 - 2 * p.length) (F' - 1) = F' - 4 - 2 * p.length := by clear * -; omega
      have hacc_var : evalExpr (F' - 4 - 2 * p.length) ([b] :: acc :: [p, x]) (.var 1) =
          some (acc, F' - 5 - 2 * p.length - acc.length) := by
        have hv := evalExpr_var_of (env := [b] :: acc :: [p, x]) (i := 1) (v := acc) rfl
          (fuel := F' - 4 - 2 * p.length) (by clear * - hFtot hFstep hF'; omega)
        rwa [show F' - 4 - 2 * p.length - 1 - acc.length = F' - 5 - 2 * p.length - acc.length by clear * -; omega] at hv
      have hmin2 : min (F' - 5 - 2 * p.length - acc.length) (F' - 1) =
          F' - 5 - 2 * p.length - acc.length := by clear * -; omega
      obtain ⟨r_in, hin, hr_in⟩ := evalLoop_consBit_true (xs := xs) (acc := acc)
        (env := [b] :: acc :: [p, x]) (margin := F_rec)
        (fuel := F' - 5 - 2 * p.length - acc.length) (by clear * - hFtot hFstep hF'; omega)
      have hstep : evalExpr F' ([b] :: acc :: [p, x])
          (.loopBits (.sndE (.var 2)) (.var 1) (.consBit true (.var 1))) =
          some (List.replicate xs.length true ++ acc, r_in) := by
        rw [show F' = (F' - 1) + 1 by clear * - hFtot hFstep hF'; omega]
        simp only [evalExpr, hsnd, hmin1, hacc_var, hmin2]
        exact hin
      have hmin_out : min r_in F' = r_in := by
        have := evalLoop_rem_and_len _ _ _ _ _ _ _ hin
        clear * - this; omega
      have hrec' := evalLoop_mono (env := [p, x]) (xs := bs)
        (acc := List.replicate xs.length true ++ acc)
        (step := .loopBits (.sndE (.var 2)) (.var 1) (.consBit true (.var 1))) hr_in hrec
      have hrep : List.replicate (bs.length * xs.length) true ++ (List.replicate xs.length true ++ acc) =
          List.replicate ((b :: bs).length * xs.length) true ++ acc := by
        rw [← List.append_assoc, ← List.replicate_add]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      refine ⟨r_rec + (r_in - F_rec), ?_⟩
      change evalLoop F_tot [p, x] (b :: bs) acc
        (.loopBits (.sndE (.var 2)) (.var 1) (.consBit true (.var 1))) =
        some (List.replicate ((b :: bs).length * xs.length) true ++ acc, r_rec + (r_in - F_rec))
      conv_lhs => rw [hF']
      simp only [evalLoop, hstep, hmin_out]
      rw [← hrep]
      exact hrec'

/-- Computing the unary word of length `(f x).length * (g x).length` is in `PolyTimeFn`. -/
theorem polyTimeFn_unaryLenMul {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => List.replicate ((f x).length * (g x).length) true) := by
  have hp := polyTimeFn_pair hf hg
  rcases hp with ⟨wp⟩
  let innerLoop : WordExpr := .loopBits (.sndE (.var 2)) (.var 1) (.consBit true (.var 1))
  let bodyExpr : WordExpr := .loopBits (.fstE (.var 0)) (.const []) innerLoop
  let D := 4 * wp.deg
  let C := wp.coeff + 25 * (wp.coeff + 1) ^ 4 + 20
  refine ⟨⟨.letE wp.prog bodyExpr, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true, innerLoop, bodyExpr]
    exact ⟨wp.closed, by decide⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := Nat.succ_pos _
    let p := pairWord (f x) (g x)
    let Bp := wp.coeff * n ^ wp.deg
    have hp_len : p.length ≤ Bp := wp.len_le x
    have hfx_len : (f x).length ≤ Bp := le_trans (by dsimp only [p]; rw [pairWord_length]; clear * -; omega) hp_len
    have hgx_len : (g x).length ≤ Bp := le_trans (by dsimp only [p]; rw [pairWord_length]; clear * -; omega) hp_len
    let S := 0 + (f x).length * (g x).length + 2 * p.length + (g x).length + 20
    let M_loop := (f x).length * ((g x).length + 1) * S
    have hS_le2 : S ≤ 21 * (Bp + 1) * (Bp + 1) := by
      have h1 : (f x).length * (g x).length ≤ (Bp + 1) * (Bp + 1) :=
        Nat.mul_le_mul (Nat.le_succ_of_le hfx_len) (Nat.le_succ_of_le hgx_len)
      have h21 : 21 * (Bp + 1) * (Bp + 1) = (Bp + 1) * (Bp + 1) + 20 * (Bp + 1) * (Bp + 1) := by
        rw [show (21 : Nat) = 1 + 20 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have h20 : 20 * (Bp + 1) ≤ 20 * (Bp + 1) * (Bp + 1) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      dsimp only [S]; clear * - h1 h21 h20 hp_len hgx_len; omega
    have hM_le : M_loop ≤ 21 * (Bp + 1) ^ 4 := by
      have h4 : (Bp + 1) ^ 4 = ((Bp + 1) * (Bp + 1)) * ((Bp + 1) * (Bp + 1)) := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]
      have h1 : (f x).length * ((g x).length + 1) ≤ (Bp + 1) * (Bp + 1) :=
        Nat.mul_le_mul (Nat.le_succ_of_le hfx_len) (Nat.succ_le_succ hgx_len)
      calc M_loop = ((f x).length * ((g x).length + 1)) * S := rfl
        _ ≤ ((Bp + 1) * (Bp + 1)) * (21 * (Bp + 1) * (Bp + 1)) := Nat.mul_le_mul h1 hS_le2
        _ = 21 * (((Bp + 1) * (Bp + 1)) * ((Bp + 1) * (Bp + 1))) := by
            rw [Nat.mul_comm ((Bp + 1) * (Bp + 1)), Nat.mul_assoc 21, Nat.mul_assoc]
        _ = 21 * (Bp + 1) ^ 4 := by rw [← h4]
    have hM_poly : 21 * (Bp + 1) ^ 4 ≤ 21 * (wp.coeff + 1) ^ 4 * n ^ D :=
      (poly_comp_bound wp.coeff wp.deg 21 4 n hn).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.mul_comm wp.deg 4).le))
    have hBp_poly : Bp ≤ wp.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by dsimp only [D]; clear * -; omega))
    have htot : Bp + (2 * Bp + 10 + M_loop) + 5 ≤ C * n ^ D := by
      have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
      have hwc : wp.coeff ≤ (wp.coeff + 1) ^ 4 :=
        (Nat.le_succ wp.coeff).trans <| (Nat.pow_one _).symm.le.trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left 1 3))
      have hlin : (3 * wp.coeff + 21 * (wp.coeff + 1) ^ 4 + 15) * n ^ D ≤ C * n ^ D :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; clear * - hwc; omega)
      simp only [Nat.add_mul, Nat.mul_assoc] at hlin hM_poly ⊢
      clear * - h1 hlin hM_poly hM_le hBp_poly; omega
    have hpos : 0 < C * n ^ D := Nat.mul_pos (by dsimp only [C]; clear * -; omega) (nat_pow_pos hn D)
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wp x (by clear * - htot; omega : Bp + (2 * Bp + 10 + M_loop + 4) ≤ C * n ^ D - 1)
    let R₁ := min r₁ (C * n ^ D - 1)
    have hR₁_pos : 2 * Bp + 10 + M_loop + 4 ≤ R₁ := hm₁
    have hfstp : fstWord p = f x := fstWord_pairWord (f x) (g x)
    have h2p : 2 * p.length + 10 ≤ R₁ := by clear * - hR₁_pos hp_len; omega
    have hfst : evalExpr (R₁ - 1) [p, x] (.fstE (.var 0)) = some (f x, R₁ - 4 - 2 * p.length) := by
      have hv := evalExpr_var_of (env := [p, x]) (i := 0) (v := p) rfl (fuel := R₁ - 2) (by clear * - h2p; omega)
      have hf' := evalExpr_fstE_of (fuel := R₁ - 1) (by clear * - h2p; omega) hv (by clear * - h2p; omega)
      rwa [hfstp, show R₁ - 2 - 1 - p.length - (p.length + 1) = R₁ - 4 - 2 * p.length by clear * -; omega] at hf'
    have hmin_fst : min (R₁ - 4 - 2 * p.length) (R₁ - 1) = R₁ - 4 - 2 * p.length := by clear * - h2p; omega
    have hconst : evalExpr (R₁ - 4 - 2 * p.length) [p, x] (.const []) =
        some ([], R₁ - 5 - 2 * p.length) := by
      have hc := evalExpr_const_of (env := [p, x]) (w := []) (fuel := R₁ - 4 - 2 * p.length) (by rw [List.length_nil]; clear * - h2p; omega)
      rwa [List.length_nil, Nat.sub_zero, show R₁ - 4 - 2 * p.length - 1 = R₁ - 5 - 2 * p.length by clear * -; omega] at hc
    have hmin_c : min (R₁ - 5 - 2 * p.length) (R₁ - 1) = R₁ - 5 - 2 * p.length := by clear * - h2p; omega
    obtain ⟨r_b, hr_b⟩ := evalLoop_outerMul_base (g x) p x (sndWord_pairWord (f x) (g x)) (f x) []
    have hr_b' := evalLoop_mono (env := [p, x]) (xs := f x) (acc := []) (step := innerLoop)
      (by clear * - hR₁_pos hp_len; omega : M_loop ≤ R₁ - 5 - 2 * p.length) hr_b
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by clear * - hpos; omega]
    simp only [evalExpr, hr₁]
    change ∃ r, evalExpr R₁ [p, x] bodyExpr = some (List.replicate ((f x).length * (g x).length) true, r)
    rw [show R₁ = (R₁ - 1) + 1 by clear * - h2p; omega]
    simp only [bodyExpr, evalExpr, hfst, hmin_fst, hconst, hmin_c, List.append_nil] at *
    exact ⟨_, hr_b'⟩

/-- Computing a unary budget word `1^(c * (|x| + 1)^d)` is in `PolyTimeFn` for fixed constants `c, d`. -/
theorem polyTimeFn_polyBudget (c d : Nat) :
    PolyTimeFn (fun x => List.replicate (c * (x.length + 1) ^ d) true) := by
  induction d with
  | zero =>
      simpa only [Nat.pow_zero, Nat.mul_one] using polyTimeFn_const (List.replicate c true)
  | succ d ih =>
      have hmul := polyTimeFn_unaryLenMul ih (polyTimeFn_consBit true)
      simpa only [List.length_replicate, List.length_cons, Nat.pow_succ, Nat.mul_assoc] using hmul

/-- Computing a dynamic unary budget word `1^((|fcw x| + 1) * (|fa x| + 1)^d)` is in `PolyTimeFn` for fixed degree `d`. -/
theorem polyTimeFn_polyBudget_of {fcw fa : Word → Word} (hcw : PolyTimeFn fcw) (ha : PolyTimeFn fa)
    (d : Nat) :
    PolyTimeFn (fun x => List.replicate (((fcw x).length + 1) * ((fa x).length + 1) ^ d) true) := by
  induction d with
  | zero =>
      have h1 : PolyTimeFn (fun x => List.replicate ((fcw x).length + 1) true) := by
        have hm := polyTimeFn_unaryLenMul (polyTimeFn_consBit_of hcw true) (polyTimeFn_const [true])
        simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one] using hm
      simpa only [Nat.pow_zero, Nat.mul_one] using h1
  | succ d ih =>
      have hm := polyTimeFn_unaryLenMul ih (polyTimeFn_consBit_of ha true)
      simpa only [List.length_replicate, List.length_cons, Nat.pow_succ, Nat.mul_assoc] using hm

/-- Universal step-bounded `WordExpr` evaluation (decoding `fc x` and running it on `fa x` for `(fb x).length` steps) is in `PolyTimeFn`. -/
theorem polyTimeFn_callBounded {fc fa fb : Word → Word}
    (hc : PolyTimeFn fc) (ha : PolyTimeFn fa) (hb : PolyTimeFn fb) :
    PolyTimeFn (fun x =>
      match decodeExpr (fc x) with
      | none => []
      | some prog =>
          match evalExpr (fb x).length [fa x] prog with
          | none => []
          | some (out, _) => out) := by
  rcases hc with ⟨wc⟩
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  let C := 2 * wc.coeff + wa.coeff + 2 * wb.coeff + 5
  let D := max wc.deg (max wa.deg wb.deg)
  refine ⟨⟨.callBounded wc.prog wa.prog wb.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨⟨wc.closed, wa.closed⟩, wb.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bc := wc.coeff * n ^ wc.deg
    let Ba := wa.coeff * n ^ wa.deg
    let Bb := wb.coeff * n ^ wb.deg
    have hBc : Bc ≤ wc.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
    have hBa : Ba ≤ wa.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hBb : Bb ≤ wb.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have htot : Bc + Ba + Bb + (Bb + Bc + 2) + 1 ≤ C * n ^ D := by
      have hc_eq : C * n ^ D = (2 * wc.coeff + wa.coeff + 2 * wb.coeff + 5) * n ^ D := rfl
      rw [hc_eq]
      simp only [Nat.add_mul, Nat.mul_assoc]
      omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wc x (by omega : Bc + (Ba + Bb + (Bb + Bc + 2)) ≤ C * n ^ D - 1)
    obtain ⟨r₂, hr₂, _, hm₂⟩ := polyWitness_eval_margin wa x (by omega : Ba + (Bb + (Bb + Bc + 2)) ≤ min r₁ (C * n ^ D - 1))
    obtain ⟨r₃, hr₃, _, hm₃⟩ := polyWitness_eval_margin wb x (by omega : Bb + (Bb + Bc + 2) ≤ min r₂ (C * n ^ D - 1))
    have hcl : (fc x).length ≤ Bc := wc.len_le x
    have hbl : (fb x).length ≤ Bb := wb.len_le x
    have hlt : (fb x).length + (fc x).length < min r₃ (C * n ^ D - 1) := by omega
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    simp only [evalExpr, hr₁, hr₂, hr₃, hlt, ↓reduceIte]
    exact ⟨_, rfl⟩

/-- Bounded simulation of a `BinaryMachine` program (coded by `bitsToNat (fp x)`) on input `fa x` for `(fb x).length` steps is in `PolyTimeFn`. -/
theorem polyTimeFn_simBinary {fp fa fb : Word → Word}
    (hp : PolyTimeFn fp) (ha : PolyTimeFn fa) (hb : PolyTimeFn fb) :
    PolyTimeFn (fun x =>
      match BinaryMachine.evaluate (BinaryMachine.decodeProgram (bitsToNat (fp x))) (fa x) (fb x).length with
      | none => []
      | some outb => [outb]) := by
  rcases hp with ⟨wp⟩
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  let C := 2 * wp.coeff + 2 * wa.coeff + 2 * wb.coeff + 5
  let D := max wp.deg (max wa.deg wb.deg)
  refine ⟨⟨.simBinary wp.prog wa.prog wb.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨⟨wp.closed, wa.closed⟩, wb.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bp := wp.coeff * n ^ wp.deg
    let Ba := wa.coeff * n ^ wa.deg
    let Bb := wb.coeff * n ^ wb.deg
    have hBp : Bp ≤ wp.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
    have hBa : Ba ≤ wa.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hBb : Bb ≤ wb.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have htot : Bp + Ba + Bb + (Bb + Bp + Ba + 2) + 1 ≤ C * n ^ D := by
      have hc_eq : C * n ^ D = (2 * wp.coeff + 2 * wa.coeff + 2 * wb.coeff + 5) * n ^ D := rfl
      calc Bp + Ba + Bb + (Bb + Bp + Ba + 2) + 1
          ≤ 2 * (wp.coeff * n ^ D) + 2 * (wa.coeff * n ^ D) + 2 * (wb.coeff * n ^ D) + 3 * n ^ D := by omega
        _ = (2 * wp.coeff + 2 * wa.coeff + 2 * wb.coeff + 3) * n ^ D := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
        _ ≤ C * n ^ D := by rw [hc_eq]; apply Nat.mul_le_mul_right; omega
    obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wp x (by omega : Bp + (Ba + Bb + (Bb + Bp + Ba + 2)) ≤ C * n ^ D - 1)
    obtain ⟨r₂, hr₂, _, hm₂⟩ := polyWitness_eval_margin wa x (by omega : Ba + (Bb + (Bb + Bp + Ba + 2)) ≤ min r₁ (C * n ^ D - 1))
    obtain ⟨r₃, hr₃, hr₃m, _⟩ := polyWitness_eval_margin wb x (by omega : Bb + (Bb + Bp + Ba + 2) ≤ min r₂ (C * n ^ D - 1))
    have hpl : (fp x).length ≤ Bp := wp.len_le x
    have hal : (fa x).length ≤ Ba := wa.len_le x
    have hbl : (fb x).length ≤ Bb := wb.len_le x
    have hlt : (fb x).length + (fp x).length + (fa x).length < r₃ := by omega
    refine ⟨r₃ - ((fb x).length + (fp x).length + (fa x).length + 1), ?_⟩
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
    simp only [evalExpr, hr₁, hr₂, hr₃, hlt, ↓reduceIte]

/-- Encoding `f x` as the `WordExpr.const (f x)` AST word is in `PolyTimeFn`. -/
theorem polyTimeFn_encodeConst {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => encodeExpr (.const (f x))) := by
  have h1 := polyTimeFn_const [false, false, false, true]
  have h2 := polyTimeFn_comp polyTimeFn_unary hf
  have h3 := polyTimeFn_append h1 (polyTimeFn_append h2 hf)
  simpa only [encodeExpr, List.append_assoc] using h3

/-- Canonical encoding of a degree-`d` candidate reduction `(pf, pg, c)` as a `Word`. -/
def encodeImplCand (pf pg : WordExpr) (c : Nat) : Word :=
  pairWord (pairWord (encodeExpr pf) (encodeExpr pg)) (List.replicate c true)

/-- Bounded degree-`d` evaluator for serialized `WordExpr` code on single input `arg`. -/
def evalCodeBounded (c d : Nat) (code arg : Word) : Word :=
  match decodeExpr code with
  | none => []
  | some prog =>
      match evalExpr ((c + 1) * (arg.length + 1) ^ d) [arg] prog with
      | none => []
      | some (out, _) => out

/-- Running `evalCodeBounded` with polynomial-time code, input, and coefficient-word extractors at fixed degree `d` is in `PolyTimeFn`. -/
theorem polyTimeFn_evalCodeBounded {fc fa fcw : Word → Word}
    (hc : PolyTimeFn fc) (ha : PolyTimeFn fa) (hcw : PolyTimeFn fcw) (d : Nat) :
    PolyTimeFn (fun x => evalCodeBounded (fcw x).length d (fc x) (fa x)) := by
  have hb := polyTimeFn_polyBudget_of hcw ha d
  have hcall := polyTimeFn_callBounded hc ha hb
  simpa only [evalCodeBounded, List.length_replicate] using hcall

/-- Check whether `M` is a properly paired `encodeImplCand`-shaped candidate word. -/
def isWellFormedImplCand (M : Word) : Bool :=
  (pairWord (fstWord M) (sndWord M) == M) &&
    (pairWord (fstWord (fstWord M)) (sndWord (fstWord M)) == fstWord M)

/-- Checking well-formedness of a nested implication candidate `M = pairWord (pairWord cf cg) cw` is in `PolyTimeFn`. -/
theorem polyTimeFn_isWellFormedImplCand :
    PolyTimeFn (fun M => [isWellFormedImplCand M]) := by
  have h1 : PolyTimeFn (fun M => [pairWord (fstWord M) (sndWord M) == M]) :=
    polyTimeFn_eq (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd) polyTimeFn_id
  have h2 : PolyTimeFn (fun M => [pairWord (fstWord (fstWord M)) (sndWord (fstWord M)) == fstWord M]) :=
    polyTimeFn_eq
      (polyTimeFn_pair (polyTimeFn_fst_of polyTimeFn_fst) (polyTimeFn_snd_of polyTimeFn_fst))
      polyTimeFn_fst
  exact (polyTimeFn_iteBool h1 h2 (polyTimeFn_const [false])).of_eq fun M => by
    by_cases hm : pairWord (fstWord M) (sndWord M) = M <;> simp [isWellFormedImplCand, hm]

/-- Every canonically encoded candidate `encodeImplCand pf pg c` satisfies `isWellFormedImplCand`. -/
theorem isWellFormedImplCand_encode (pf pg : WordExpr) (c : Nat) :
    isWellFormedImplCand (encodeImplCand pf pg c) = true := by
  simp [isWellFormedImplCand, encodeImplCand]

/-- `isWellFormedImplCand M = true` iff `M` unpacks via `unpairWord` into `((cf, cg), cw)`. -/
theorem isWellFormedImplCand_iff {M : Word} :
    isWellFormedImplCand M = true ↔
      ∃ code cw cf cg, unpairWord M = some (code, cw) ∧ unpairWord code = some (cf, cg) := by
  unfold isWellFormedImplCand
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro ⟨hm, hcode⟩
    refine ⟨fstWord M, sndWord M, fstWord (fstWord M), sndWord (fstWord M), ?_, ?_⟩
    · conv_lhs => rw [← hm]
      exact unpairWord_pairWord _ _
    · conv_lhs => rw [← hcode]
      exact unpairWord_pairWord _ _
  · rintro ⟨code, cw, cf, cg, hM, hC⟩
    have hf : fstWord M = code := by simp [fstWord, hM]
    have hs : sndWord M = cw := by simp [sndWord, hM]
    have hcf : fstWord code = cf := by simp [fstWord, hC]
    have hcg : sndWord code = cg := by simp [sndWord, hC]
    have hpM : pairWord code cw = M := by
      unfold unpairWord at hM
      rcases hpu : SATCertificate.parseUnary M with _ | ⟨n, rest⟩
      · simp [hpu] at hM
      · simp only [hpu] at hM
        split_ifs at hM with hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        obtain ⟨rfl, rfl⟩ := hM
        have hps := SATCertificate.parseUnary_sound hpu
        rw [pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop, ← hps]
    have hpC : pairWord cf cg = code := by
      unfold unpairWord at hC
      rcases hpu : SATCertificate.parseUnary code with _ | ⟨n, rest⟩
      · simp [hpu] at hC
      · simp only [hpu] at hC
        split_ifs at hC with hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hC
        obtain ⟨rfl, rfl⟩ := hC
        have hps := SATCertificate.parseUnary_sound hpu
        rw [pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop, ← hps]
    exact ⟨by rw [hf, hs, hpM], by rw [hf, hcf, hcg, hpC]⟩

/-! ## Section 3: Search Problems, Poly-Time Reducibility & Heyting Refutation Lattice -/

/-- General search problem `R : Word → Word → Prop` ("`y` is a valid solution for instance `x`"). -/
structure SearchProblem where
  rel : Word → Word → Prop

/-- Polynomial witness-length bound predicate (standard `FNP`/`TFNP` restriction). -/
def SearchProblem.IsPolyBounded (S : SearchProblem) : Prop :=
  ∃ c k : Nat, ∀ x y : Word, S.rel x y → y.length ≤ c * (x.length + 1) ^ k

/-- Total polynomial-bounded search problem (`TFNP` class signature). -/
structure TotalSearchProblem extends SearchProblem where
  total : ∀ x : Word, ∃ y : Word, rel x y
  polyBound : toSearchProblem.IsPolyBounded

/-- Polynomial-time verifiable search problem (`FNP` / `SAT` class signature). -/
structure VerifiableSearchProblem extends SearchProblem where
  verify : Word → Word → Bool
  verify_poly : PolyTimeBoolFn2 verify
  verify_spec : ∀ x y : Word, rel x y ↔ verify x y = true
  polyBound : toSearchProblem.IsPolyBounded

/-- Uniform deterministic polynomial-time solver predicate. -/
def PolySolver (S : SearchProblem) (f : Word → Word) : Prop :=
  PolyTimeFn f ∧ ∀ x : Word, S.rel x (f x)

/-- `InFP S`: `S` admits a uniform deterministic polynomial-time `WordExpr` solver. -/
def InFP (S : SearchProblem) : Prop :=
  ∃ f : Word → Word, PolySolver S f

/-- Ben-David–Ebtehaj polynomial-time Levin/many-one search reduction (`R ≤ S`):
a solver for `S` produces a solver for `R` via `(f, g) ∈ FP × FP`. -/
def PolyReduces (R S : SearchProblem) : Prop :=
  ∃ (f : Word → Word) (g : Word → Word → Word),
    PolyTimeFn f ∧ PolyTimeFn2 g ∧ ∀ x w : Word, S.rel (f x) w → R.rel x (g x w)

/-- Mutual polynomial-time reducibility equivalence on search problems. -/
def PolyEquiv (R S : SearchProblem) : Prop :=
  PolyReduces R S ∧ PolyReduces S R

/-- Reflexivity of polynomial-time search-problem reducibility (`PolyReduces R R`). -/
theorem search_preorder_refl (R : SearchProblem) : PolyReduces R R :=
  ⟨fun x => x, fun _ w => w, polyTimeFn_id, polyTimeFn_snd, fun _ _ h => h⟩

/-- Transitivity of polynomial-time search-problem reducibility. -/
theorem search_preorder_trans {R S T : SearchProblem}
    (h1 : PolyReduces R S) (h2 : PolyReduces S T) : PolyReduces R T := by
  rcases h1 with ⟨f₁, g₁, hf₁, hg₁, hred₁⟩
  rcases h2 with ⟨f₂, g₂, hf₂, hg₂, hred₂⟩
  refine ⟨fun x => f₂ (f₁ x), fun x w => g₁ x (g₂ (f₁ x) w),
    polyTimeFn_comp hf₂ hf₁, ?_, fun x w hw => hred₁ x _ (hred₂ (f₁ x) w hw)⟩
  have hf1_fst : PolyTimeFn (fun z => f₁ (fstWord z)) := polyTimeFn_comp hf₁ polyTimeFn_fst
  have hg2_arg : PolyTimeFn (fun z => g₂ (f₁ (fstWord z)) (sndWord z)) :=
    polyTimeFn_comp2 hg₂ hf1_fst polyTimeFn_snd
  exact polyTimeFn_comp2 hg₁ polyTimeFn_fst hg2_arg

/-- Bottom search problem `⊥`: uniquely solved by `[]` on every input (`∈ FP`). -/
def botSearch : SearchProblem where
  rel _ w := w = []

/-- Top search problem `⊤`: unsolvable (`rel x w = False`). -/
def topSearch : SearchProblem where
  rel _ _ := False

/-- The trivial search problem `botSearch` is in `FP`. -/
theorem botSearch_inFP : InFP botSearch :=
  ⟨fun _ => [], polyTimeFn_const [], fun _ => rfl⟩

/-- A search problem lies in `FP` iff it polynomial-time reduces to `botSearch`. -/
theorem inFP_iff_reduces_bot (R : SearchProblem) :
    InFP R ↔ PolyReduces R botSearch := by
  constructor
  · rintro ⟨f, hf, hsol⟩
    refine ⟨fun _ => [], fun x _ => f x, polyTimeFn_const [],
      polyTimeFn_comp hf polyTimeFn_fst, fun x _ _ => hsol x⟩
  · rintro ⟨f, g, _, hg, hred⟩
    refine ⟨fun x => g x [], ?_, fun x => hred x [] rfl⟩
    have hp := polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])
    have hc := polyTimeFn_comp hg hp
    simpa only [fstWord_pairWord, sndWord_pairWord] using hc

/-- `botSearch` is the bottom element of the `PolyReduces` preorder. -/
theorem botSearch_le (R : SearchProblem) : PolyReduces botSearch R :=
  ⟨fun _ => [], fun _ _ => [], polyTimeFn_const [], polyTimeFn_const [], fun _ _ _ => rfl⟩

/-- `topSearch` (empty witness relation) is the top element of the `PolyReduces` preorder. -/
theorem le_topSearch (R : SearchProblem) : PolyReduces R topSearch :=
  ⟨fun _ => [], fun _ _ => [], polyTimeFn_const [], polyTimeFn_const [], fun _ _ h => False.elim h⟩

/-- `InFP` is closed downward under `PolyReduces`. -/
theorem inFP_of_le {R S : SearchProblem} (hRS : PolyReduces R S) (hS : InFP S) : InFP R :=
  (inFP_iff_reduces_bot R).mpr (search_preorder_trans hRS ((inFP_iff_reduces_bot S).mp hS))

/-- Helper predicate deciding well-formed `pairWord` inputs in `WordExpr`. -/
def isPairWord (u : Word) : Bool :=
  pairWord (fstWord u) (sndWord u) == u

/-- Testing whether a word `u` is a canonical `pairWord` encoding is in `PolyTimeFn`. -/
theorem polyTimeFn_isPairWord : PolyTimeFn (fun u => [isPairWord u]) :=
  polyTimeFn_eq (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd) polyTimeFn_id

/-- Every `pairWord x y` satisfies `isPairWord`. -/
theorem isPairWord_pairWord (x y : Word) : isPairWord (pairWord x y) = true := by
  simp [isPairWord]

/-- `isPairWord u = true` iff `unpairWord u = some (x, y)` for some `x, y`. -/
theorem isPairWord_iff {u : Word} :
    isPairWord u = true ↔ ∃ x y, unpairWord u = some (x, y) := by
  unfold isPairWord
  rw [beq_iff_eq]
  constructor
  · intro hm
    refine ⟨fstWord u, sndWord u, ?_⟩
    conv_lhs => rw [← hm]
    exact unpairWord_pairWord _ _
  · rintro ⟨x, y, hu⟩
    have hf : fstWord u = x := by simp [fstWord, hu]
    have hs : sndWord u = y := by simp [sndWord, hu]
    unfold unpairWord at hu
    rcases hpu : SATCertificate.parseUnary u with _ | ⟨n, rest⟩
    · simp [hpu] at hu
    · simp only [hpu] at hu
      split_ifs at hu with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      have hps := SATCertificate.parseUnary_sound hpu
      rw [hf, hs, pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop, ← hps]

/-- Heyting Meet `S ⊓ T` (OR-combination): given `(x, y)`, output a solution to `S x` OR `T y`.
On malformed non-paired inputs, `[]` is accepted. -/
def searchMeet (S T : SearchProblem) : SearchProblem where
  rel u w :=
    match unpairWord u with
    | none => w = []
    | some (x, y) =>
        (∃ s, w = tagLeft s ∧ S.rel x s) ∨ (∃ t, w = tagRight t ∧ T.rel y t)

/-- Heyting Join `S ⊔ T` (disjoint sum): tagged inputs `tagLeft x ↦ S x`, `tagRight y ↦ T y`. -/
def searchJoin (S T : SearchProblem) : SearchProblem where
  rel u w :=
    match u with
    | [] => w = []
    | false :: x => S.rel x w
    | true :: y => T.rel y w

/-- Left projection of the search-problem meet: `searchMeet S T ≤ S`. -/
theorem searchMeet_le_left (S T : SearchProblem) : PolyReduces (searchMeet S T) S := by
  refine ⟨fstWord, fun u s => if isPairWord u then tagLeft s else [], polyTimeFn_fst, ?_, ?_⟩
  · have hp := polyTimeFn_comp polyTimeFn_isPairWord polyTimeFn_fst
    exact polyTimeFn_iteBool hp (polyTimeFn_tagLeft_of polyTimeFn_snd) (polyTimeFn_const [])
  · intro u s hs
    cases hu : unpairWord u with
    | none =>
        have hnp : isPairWord u = false := by
          cases hb : isPairWord u with
          | false => rfl
          | true =>
              obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb
              rw [hu] at hxy; cases hxy
        simp [searchMeet, hu, hnp]
    | some p =>
        obtain ⟨x, y⟩ := p
        have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
        have hf : fstWord u = x := by simp [fstWord, hu]
        rw [hf] at hs
        simp [searchMeet, hu, hp]
        exact Or.inl ⟨s, rfl, hs⟩

/-- Right projection of the search-problem meet: `searchMeet S T ≤ T`. -/
theorem searchMeet_le_right (S T : SearchProblem) : PolyReduces (searchMeet S T) T := by
  refine ⟨sndWord, fun u t => if isPairWord u then tagRight t else [], polyTimeFn_snd, ?_, ?_⟩
  · have hp := polyTimeFn_comp polyTimeFn_isPairWord polyTimeFn_fst
    exact polyTimeFn_iteBool hp (polyTimeFn_tagRight_of polyTimeFn_snd) (polyTimeFn_const [])
  · intro u t ht
    cases hu : unpairWord u with
    | none =>
        have hnp : isPairWord u = false := by
          cases hb : isPairWord u with
          | false => rfl
          | true =>
              obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb
              rw [hu] at hxy; cases hxy
        simp [searchMeet, hu, hnp]
    | some p =>
        obtain ⟨x, y⟩ := p
        have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
        have hs : sndWord u = y := by simp [sndWord, hu]
        rw [hs] at ht
        simp [searchMeet, hu, hp]
        exact Or.inr ⟨t, rfl, ht⟩

/-- Universal property of the search-problem meet: `R ≤ S` and `R ≤ T` imply `R ≤ searchMeet S T`. -/
theorem le_searchMeet {R S T : SearchProblem}
    (hS : PolyReduces R S) (hT : PolyReduces R T) : PolyReduces R (searchMeet S T) := by
  rcases hS with ⟨f₁, g₁, hf₁, hg₁, hr₁⟩
  rcases hT with ⟨f₂, g₂, hf₂, hg₂, hr₂⟩
  let gOut : Word → Word → Word := fun x w =>
    if (w.head? == some true) = true then g₂ x w.tail else g₁ x w.tail
  refine ⟨fun x => pairWord (f₁ x) (f₂ x), gOut, polyTimeFn_pair hf₁ hf₂, ?_, ?_⟩
  · have hhead : PolyTimeFn (fun z => match sndWord z with | [] => [] | b :: _ => [b]) :=
      polyTimeFn_headBit_of polyTimeFn_snd
    have hg1' : PolyTimeFn (fun z => g₁ (fstWord z) (sndWord z).tail) :=
      polyTimeFn_comp2 hg₁ polyTimeFn_fst (polyTimeFn_tailW_of polyTimeFn_snd)
    have hg2' : PolyTimeFn (fun z => g₂ (fstWord z) (sndWord z).tail) :=
      polyTimeFn_comp2 hg₂ polyTimeFn_fst (polyTimeFn_tailW_of polyTimeFn_snd)
    have hite := polyTimeFn_ite hhead hg2' hg1'
    rcases hite with ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun z => ?_⟩⟩
    have heq : (if (match sndWord z with | [] => [] | b :: _ => [b]).head? == some true then
        g₂ (fstWord z) (sndWord z).tail else g₁ (fstWord z) (sndWord z).tail) =
        gOut (fstWord z) (sndWord z) := by
      cases sndWord z with
      | nil => simp [gOut]
      | cons b bs => cases b <;> simp [gOut]
    simpa only [heq] using w.spec z
  · intro x w hw
    simp only [searchMeet, unpairWord_pairWord] at hw
    rcases hw with ⟨s, rfl, hs⟩ | ⟨t, rfl, ht⟩
    · simp only [gOut, tagLeft, List.head?_cons, Option.some_beq_some,
        show (false == true) = false by rfl, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
      exact hr₁ x s hs
    · simp only [gOut, tagRight, List.head?_cons, Option.some_beq_some,
        show (true == true) = true by rfl, ↓reduceIte, List.tail_cons]
      exact hr₂ x t ht

/-- `searchMeet` is monotone in its left argument under `PolyReduces`. -/
theorem searchMeet_mono_left {R₁ R₂ A : SearchProblem} (h : PolyReduces R₁ R₂) :
    PolyReduces (searchMeet R₁ A) (searchMeet R₂ A) :=
  le_searchMeet (search_preorder_trans (searchMeet_le_left R₁ A) h) (searchMeet_le_right R₁ A)

/-- `searchMeet` is monotone in its right argument under `PolyReduces`. -/
theorem searchMeet_mono_right {R A₁ A₂ : SearchProblem} (h : PolyReduces A₁ A₂) :
    PolyReduces (searchMeet R A₁) (searchMeet R A₂) :=
  le_searchMeet (searchMeet_le_left R A₁) (search_preorder_trans (searchMeet_le_right R A₁) h)

/-- Left injection of the search-problem join: `S ≤ searchJoin S T`. -/
theorem searchJoin_left_le (S T : SearchProblem) : PolyReduces S (searchJoin S T) :=
  ⟨tagLeft, fun _ w => w, polyTimeFn_tagLeft, polyTimeFn_snd, fun _ _ hw => hw⟩

/-- Right injection of the search-problem join: `T ≤ searchJoin S T`. -/
theorem searchJoin_right_le (S T : SearchProblem) : PolyReduces T (searchJoin S T) :=
  ⟨tagRight, fun _ w => w, polyTimeFn_tagRight, polyTimeFn_snd, fun _ _ hw => hw⟩

/-- Universal property of the search-problem join: `S ≤ R` and `T ≤ R` imply `searchJoin S T ≤ R`. -/
theorem searchJoin_le {S T R : SearchProblem}
    (hS : PolyReduces S R) (hT : PolyReduces T R) : PolyReduces (searchJoin S T) R := by
  rcases hS with ⟨f₁, g₁, hf₁, hg₁, hr₁⟩
  rcases hT with ⟨f₂, g₂, hf₂, hg₂, hr₂⟩
  let fOut : Word → Word := fun u =>
    if u.isEmpty then [] else if (u.head? == some true) = true then f₂ u.tail else f₁ u.tail
  let gOut : Word → Word → Word := fun u w =>
    if u.isEmpty then [] else if (u.head? == some true) = true then g₂ u.tail w else g₁ u.tail w
  refine ⟨fOut, gOut, ?_, ?_, ?_⟩
  · have hbranch : PolyTimeFn (fun u =>
        if (match u with | [] => [] | b :: _ => [b]).head? == some true then
          f₂ u.tail else f₁ u.tail) :=
      polyTimeFn_ite polyTimeFn_headBit (polyTimeFn_comp hf₂ polyTimeFn_tailW)
        (polyTimeFn_comp hf₁ polyTimeFn_tailW)
    have hfull := polyTimeFn_ite polyTimeFn_isNil (polyTimeFn_const []) hbranch
    rcases hfull with ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun u => ?_⟩⟩
    have heq : (if ([u.isEmpty]).head? == some true then [] else
        if (match u with | [] => [] | b :: _ => [b]).head? == some true then
          f₂ u.tail else f₁ u.tail) = fOut u := by
      cases u with
      | nil => simp [fOut]
      | cons b xs => cases b <;> simp [fOut]
    simpa only [heq] using w.spec u
  · have hf_fst : PolyTimeFn (fun z => (fstWord z).tail) := polyTimeFn_tailW_of polyTimeFn_fst
    have hg1' : PolyTimeFn (fun z => g₁ (fstWord z).tail (sndWord z)) :=
      polyTimeFn_comp2 hg₁ hf_fst polyTimeFn_snd
    have hg2' : PolyTimeFn (fun z => g₂ (fstWord z).tail (sndWord z)) :=
      polyTimeFn_comp2 hg₂ hf_fst polyTimeFn_snd
    have hbranch : PolyTimeFn (fun z =>
        if (match fstWord z with | [] => [] | b :: _ => [b]).head? == some true then
          g₂ (fstWord z).tail (sndWord z) else g₁ (fstWord z).tail (sndWord z)) :=
      polyTimeFn_ite (polyTimeFn_headBit_of polyTimeFn_fst) hg2' hg1'
    have hfull := polyTimeFn_ite (polyTimeFn_isNil_of polyTimeFn_fst) (polyTimeFn_const []) hbranch
    rcases hfull with ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun z => ?_⟩⟩
    have heq : (if ([(fstWord z).isEmpty]).head? == some true then [] else
        if (match fstWord z with | [] => [] | b :: _ => [b]).head? == some true then
          g₂ (fstWord z).tail (sndWord z) else g₁ (fstWord z).tail (sndWord z)) =
        gOut (fstWord z) (sndWord z) := by
      cases fstWord z with
      | nil => simp [gOut]
      | cons b xs => cases b <;> simp [gOut]
    simpa only [heq] using w.spec z
  · intro u w hw
    cases u with
    | nil => simp [searchJoin, gOut]
    | cons b xs =>
        cases b
        · simp only [searchJoin, fOut, gOut, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.head?_cons, Option.some_beq_some, show (false == true) = false by rfl,
            List.tail_cons] at hw ⊢
          exact hr₁ xs w hw
        · simp only [searchJoin, fOut, gOut, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.head?_cons, Option.some_beq_some, show (true == true) = true by rfl,
            List.tail_cons] at hw ⊢
          exact hr₂ xs w hw

/-- Left distributivity of `searchMeet` over `searchJoin` in the `PolyReduces` preorder. -/
theorem searchMeet_distrib_left (R₁ R₂ A : SearchProblem) :
    PolyReduces (searchMeet (searchJoin R₁ R₂) A)
      (searchJoin (searchMeet R₁ A) (searchMeet R₂ A)) := by
  let fOut : Word → Word := fun u =>
    let u₁ := fstWord u
    let a := sndWord u
    if isPairWord u && !u₁.isEmpty then
      if (u₁.head? == some true) = true then
        tagRight (pairWord u₁.tail a)
      else
        tagLeft (pairWord u₁.tail a)
    else
      []
  let gOut : Word → Word → Word := fun u w =>
    if isPairWord u then
      if (fstWord u).isEmpty then tagLeft [] else w
    else
      []
  refine ⟨fOut, gOut, ?_, ?_, ?_⟩
  · have hu1 : PolyTimeFn (fun u => fstWord u) := polyTimeFn_fst
    have ha : PolyTimeFn (fun u => sndWord u) := polyTimeFn_snd
    have hp_tail : PolyTimeFn (fun u => pairWord (fstWord u).tail (sndWord u)) :=
      polyTimeFn_pair (polyTimeFn_tailW_of hu1) ha
    have hinner := polyTimeFn_ite (polyTimeFn_headBit_of hu1)
      (polyTimeFn_tagRight_of hp_tail) (polyTimeFn_tagLeft_of hp_tail)
    have houter := polyTimeFn_ite (polyTimeFn_isNil_of hu1) (polyTimeFn_const []) hinner
    have htop := polyTimeFn_iteBool polyTimeFn_isPairWord houter (polyTimeFn_const [])
    rcases htop with ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun u => ?_⟩⟩
    have heq : (if isPairWord u = true then
        if ([(fstWord u).isEmpty]).head? == some true then [] else
        if (match fstWord u with | [] => [] | b :: _ => [b]).head? == some true then
          tagRight (pairWord (fstWord u).tail (sndWord u))
        else
          tagLeft (pairWord (fstWord u).tail (sndWord u))
        else []) = fOut u := by
      cases hp : isPairWord u <;> cases hfs : fstWord u with
      | nil => simp [fOut, hp, hfs]
      | cons b xs => cases b <;> simp [fOut, hp, hfs]
    simpa only [heq] using w.spec u
  · have hinner := polyTimeFn_ite (polyTimeFn_isNil_of (polyTimeFn_fst_of polyTimeFn_fst))
      (polyTimeFn_const (tagLeft [])) polyTimeFn_snd
    have hpair_fst : PolyTimeFn (fun z => [isPairWord (fstWord z)]) :=
      polyTimeFn_comp polyTimeFn_isPairWord polyTimeFn_fst
    have htop := polyTimeFn_iteBool hpair_fst hinner (polyTimeFn_const [])
    rcases htop with ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.coeff, w.deg, fun z => ?_⟩⟩
    have heq : (if isPairWord (fstWord z) = true then
        if ([(fstWord (fstWord z)).isEmpty]).head? == some true then tagLeft [] else sndWord z
        else []) = gOut (fstWord z) (sndWord z) := by
      by_cases hp : isPairWord (fstWord z) = true
      · simp only [gOut, hp, ↓reduceIte]
        cases fstWord (fstWord z) <;> simp
      · simp only [gOut, hp, Bool.false_eq_true, ↓reduceIte]
    simpa only [heq] using w.spec z
  · intro u w hw
    cases hu : unpairWord u with
    | none =>
        have hnp : isPairWord u = false := by
          cases hb : isPairWord u with
          | false => rfl
          | true => obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb; rw [hu] at hxy; cases hxy
        simp only [searchMeet, hu, gOut, hnp, Bool.false_eq_true, ↓reduceIte]
    | some p =>
        obtain ⟨u₁, a⟩ := p
        have hp : isPairWord u = true := isPairWord_iff.mpr ⟨u₁, a, hu⟩
        have hfu : fstWord u = u₁ := by simp only [fstWord, hu, Option.getD_some]
        have hsu : sndWord u = a := by simp only [sndWord, hu, Option.getD_some]
        cases u₁ with
        | nil =>
            simp only [searchMeet, hu, gOut, hp, hfu, List.isEmpty_nil, ↓reduceIte]
            exact Or.inl ⟨[], rfl, rfl⟩
        | cons b xs =>
            cases b <;>
            · simp only [fOut, hp, hfu, hsu, List.isEmpty_cons, Bool.not_false, Bool.and_self,
                ↓reduceIte, List.head?_cons, Option.some_beq_some,
                show (false == true) = false from rfl, show (true == true) = true from rfl,
                Bool.false_eq_true, List.tail_cons, tagLeft, tagRight, searchJoin, searchMeet,
                unpairWord_pairWord] at hw
              simp only [searchMeet, hu, gOut, hp, hfu, List.isEmpty_cons, Bool.false_eq_true,
                ↓reduceIte, searchJoin]
              exact hw

/-- Degree-`d` Ben-David–Ebtehaj refutation arrow `Refute_d(S → T)`:
on a well-formed candidate reduction `M = encodeImplCand pf pg c`, a valid witness is
a counterexample `z = pairWord y w` such that `T.rel (pf y) w` holds while `pg z` fails to solve `S y`. -/
def searchImplDeg (d : Nat) (S T : SearchProblem) : SearchProblem where
  rel M z :=
    if isWellFormedImplCand M = true then
      let cf := fstWord (fstWord M)
      let cg := sndWord (fstWord M)
      let c := (sndWord M).length
      match unpairWord z with
      | none => False
      | some (y, w) =>
          T.rel (evalCodeBounded c d cf y) w ∧ ¬ S.rel y (evalCodeBounded c d cg z)
    else
      z = []

/-- Degree-`d` self-refutation `Refute_d(S) := searchImplDeg d S botSearch`. -/
abbrev searchNegDeg (d : Nat) (S : SearchProblem) : SearchProblem :=
  searchImplDeg d S botSearch

/-- Specializing `pf` from a 2-arg reduction `f (pairWord x y)` by hardcoding `x`. -/
def pfSpecExpr (x : Word) (pfProg : WordExpr) : WordExpr :=
  .letE (.pairE (.const x) (.var 0)) pfProg

/-- Specializing `pg` from a 2-arg reduction `(g (pairWord x y) w).tail` by hardcoding `x`. -/
def pgSpecExpr (x : Word) (pgProg : WordExpr) : WordExpr :=
  .letE (.pairE (.pairE (.const x) (.fstE (.var 0))) (.sndE (.var 0))) (.tailW pgProg)

/-- Explicit bit-level expansion of `encodeExpr (pfSpecExpr x pfProg)` as constant framing concatenated with `encodeExpr (.const x)` and `encodeExpr pfProg`. -/
theorem encodeExpr_pfSpec (x : Word) (pfProg : WordExpr) :
    encodeExpr (pfSpecExpr x pfProg) =
      [true, false, false, false, true, false, true, false] ++ encodeExpr (.const x) ++
        ([false, false, false, false, false] ++ encodeExpr pfProg) := by
  simp [pfSpecExpr, encodeExpr, SATCertificate.unary, List.append_assoc]

/-- Explicit bit-level expansion of `encodeExpr (pgSpecExpr x pgProg)` as constant framing concatenated with `encodeExpr (.const x)` and `encodeExpr pgProg`. -/
theorem encodeExpr_pgSpec (x : Word) (pgProg : WordExpr) :
    encodeExpr (pgSpecExpr x pgProg) =
      [true, false, false, false, true, false, true, false, true, false, true, false] ++
        encodeExpr (.const x) ++
        ([true, false, true, true, false, false, false, false, false,
          true, true, false, false, false, false, false, false, false,
          false, true, false, false] ++ encodeExpr pgProg) := by
  simp only [pgSpecExpr, encodeExpr, SATCertificate.unary, List.append_assoc,
    List.replicate_zero, List.nil_append, List.cons_append]

private theorem poly_spec_fuel_bound {w : Word → Word} (ww : PolyWitness w)
    (nx nz d C₀ k_arg c_margin c_base uLen : Nat)
    (hd : ww.deg ≤ d) (hd1 : 1 ≤ d)
    (hC₀ : k_arg + c_margin + ww.coeff * c_base ^ ww.deg ≤ C₀)
    (hu : uLen + 1 ≤ c_base * nx * nz) (hnx : 1 ≤ nx) (hnz : 1 ≤ nz) :
    k_arg * (nx * nz) + ww.coeff * (uLen + 1) ^ ww.deg + c_margin ≤ (C₀ * nx ^ d + 1) * nz ^ d := by
  have hnxd : 1 ≤ nx ^ d := nat_pow_pos hnx d
  have hnzd : 1 ≤ nz ^ d := nat_pow_pos hnz d
  have h1 : nx ≤ nx ^ d := Nat.le_self_pow (Nat.ne_of_gt hd1) nx
  have h2 : nz ≤ nz ^ d := Nat.le_self_pow (Nat.ne_of_gt hd1) nz
  have hk : k_arg * (nx * nz) ≤ k_arg * (nx ^ d * nz ^ d) := Nat.mul_le_mul_left k_arg (Nat.mul_le_mul h1 h2)
  have hwf_b : ww.coeff * (uLen + 1) ^ ww.deg ≤ ww.coeff * c_base ^ ww.deg * (nx ^ d * nz ^ d) := by
    have hp1 : (uLen + 1) ^ ww.deg ≤ (c_base * nx * nz) ^ ww.deg := Nat.pow_le_pow_left hu ww.deg
    have hp2 : (c_base * nx * nz) ^ ww.deg = c_base ^ ww.deg * nx ^ ww.deg * nz ^ ww.deg := by rw [Nat.mul_pow, Nat.mul_pow]
    calc ww.coeff * (uLen + 1) ^ ww.deg
        ≤ ww.coeff * (c_base ^ ww.deg * nx ^ ww.deg * nz ^ ww.deg) := Nat.mul_le_mul_left _ (hp2 ▸ hp1)
      _ = (ww.coeff * c_base ^ ww.deg) * (nx ^ ww.deg * nz ^ ww.deg) := by
          rw [Nat.mul_assoc (c_base ^ ww.deg), ← Nat.mul_assoc ww.coeff]
      _ ≤ (ww.coeff * c_base ^ ww.deg) * (nx ^ d * nz ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hnx hd) (Nat.pow_le_pow_right hnz hd))
  have hm_le : c_margin ≤ c_margin * (nx ^ d * nz ^ d) :=
    Nat.le_mul_of_pos_right c_margin (Nat.mul_pos hnxd hnzd)
  have hC_ge : (k_arg + c_margin + ww.coeff * c_base ^ ww.deg) * (nx ^ d * nz ^ d) ≤ (C₀ * nx ^ d + 1) * nz ^ d :=
    Nat.le_trans (Nat.mul_le_mul_right _ hC₀)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hsum_d : k_arg * (nx ^ d * nz ^ d) + ww.coeff * c_base ^ ww.deg * (nx ^ d * nz ^ d) + c_margin * (nx ^ d * nz ^ d) =
      (k_arg + c_margin + ww.coeff * c_base ^ ww.deg) * (nx ^ d * nz ^ d) := by
    simp only [Nat.add_mul]; clear * -; omega
  clear * - hk hwf_b hm_le hC_ge hsum_d; omega

/-- Correctness of the specialized forward reduction code `pfSpecExpr x wf.prog`: evaluates to `f (pairWord x y)` within `evalCodeBounded` for a polynomial budget in `|x|`. -/
theorem evalExpr_pfSpec {f : Word → Word} (wf : PolyWitness f) (x y : Word)
    (d C₀ : Nat) (hd : wf.deg ≤ d) (hd1 : 1 ≤ d)
    (hC₀ : 10 + wf.coeff * 3 ^ wf.deg ≤ C₀) :
    evalCodeBounded (C₀ * (x.length + 1) ^ d) d (encodeExpr (pfSpecExpr x wf.prog)) y =
      f (pairWord x y) := by
  let nx := x.length + 1
  let ny := y.length + 1
  have hnx : 1 ≤ nx := by clear * -; omega
  have hny : 1 ≤ ny := by clear * -; omega
  let F := (C₀ * nx ^ d + 1) * ny ^ d
  have hpair_b : 2 * x.length + y.length + 2 ≤ 3 * nx * ny := poly_pair_bound x.length y.length
  have harg_b : 3 * x.length + 2 * y.length + 8 ≤ 8 * (nx * ny) := by
    have hmul : nx * ny = x.length * y.length + x.length + y.length + 1 := by
      simp only [nx, ny]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear * -; omega
    clear * - hmul; omega
  have htot := poly_spec_fuel_bound wf nx ny d C₀ 8 2 3 (pairWord x y).length hd hd1 hC₀
    (by rw [pairWord_length]; exact hpair_b) hnx hny
  have hF_ge : (3 * x.length + 2 * y.length + 8) + wf.coeff * ((pairWord x y).length + 1) ^ wf.deg + 2 ≤ F :=
    Nat.le_trans (by clear * - harg_b; omega) htot
  clear harg_b htot hnx hny hpair_b
  let F' := F - 1
  have hFpos : 1 ≤ F := by clear * - hF_ge; omega
  have hpair_eval : evalExpr F' [y] (.pairE (.const x) (.var 0)) =
      some (pairWord x y, F' - (3 * x.length + 2 * y.length + 4)) := by
    have hconst := evalExpr_const_of (env := [y]) (w := x) (fuel := F' - 1) (by clear * - hF_ge hFpos; omega)
    have hvar := evalExpr_var_of (env := [y]) (i := 0) (v := y) rfl (fuel := F' - 1 - 1 - x.length) (by clear * - hF_ge hFpos; omega)
    have hp := evalExpr_pairE_of (by clear * - hF_ge hFpos; omega) hconst hvar (by clear * - hF_ge hFpos; omega)
    have hsub : F' - 1 - 1 - x.length - 1 - y.length - (2 * x.length + y.length + 1) =
        F' - (3 * x.length + 2 * y.length + 4) := by clear * -; omega
    rwa [hsub] at hp
  obtain ⟨r_wf, h_wf, _, _⟩ := polyWitness_eval_margin wf (pairWord x y)
    (margin := 0) (fuel := F' - (3 * x.length + 2 * y.length + 4)) (by clear * - hF_ge hFpos; omega)
  have h_let : evalExpr F [y] (pfSpecExpr x wf.prog) = some (f (pairWord x y), r_wf) := by
    rw [pfSpecExpr, evalExpr_letE_of hFpos hpair_eval, evalExpr_closed1 _ wf.prog wf.closed (pairWord x y) [y]]
    exact h_wf
  simp only [evalCodeBounded, decodeExpr_encodeExpr]
  change (match evalExpr F [y] (pfSpecExpr x wf.prog) with | none => [] | some (out, _) => out) = _
  rw [h_let]

/-- Correctness of the specialized backward reduction code `pgSpecExpr x wg.prog`: evaluates to `(g_pair (pairWord (pairWord x (fstWord z)) (sndWord z))).tail` within `evalCodeBounded`. -/
theorem evalExpr_pgSpec {g_pair : Word → Word} (wg : PolyWitness g_pair) (x z : Word)
    (d C₀ : Nat) (hd : wg.deg ≤ d) (hd1 : 1 ≤ d)
    (hC₀ : 30 + wg.coeff * 5 ^ wg.deg ≤ C₀) :
    evalCodeBounded (C₀ * (x.length + 1) ^ d) d (encodeExpr (pgSpecExpr x wg.prog)) z =
      (g_pair (pairWord (pairWord x (fstWord z)) (sndWord z))).tail := by
  let nx := x.length + 1
  let nz := z.length + 1
  have hnx : 1 ≤ nx := Nat.succ_pos _
  have hnz : 1 ≤ nz := Nat.succ_pos _
  let F := (C₀ * nx ^ d + 1) * nz ^ d
  let u := pairWord (pairWord x (fstWord z)) (sndWord z)
  have hfst_le : (fstWord z).length ≤ z.length := fstWord_length_le z
  have hsnd_le : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hu_len : u.length + 1 ≤ 5 * nx * nz := by
    have hu_raw : u.length + 1 = 4 * x.length + 2 * (fstWord z).length + (sndWord z).length + 4 := by
      dsimp only [u]; rw [pairWord_length, pairWord_length]; clear * -; omega
    have hmul : nx * nz = x.length * z.length + x.length + z.length + 1 := by
      simp only [nx, nz]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear * -; omega
    rw [Nat.mul_assoc, hmul]; clear * - hu_raw hfst_le hsnd_le; omega
  have harg_b : 8 * x.length + 8 * z.length + 25 ≤ 25 * (nx * nz) := by
    have hmul : nx * nz = x.length * z.length + x.length + z.length + 1 := by
      simp only [nx, nz]; rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear * -; omega
    clear * - hmul; omega
  have htot := poly_spec_fuel_bound wg nx nz d C₀ 25 5 5 u.length hd hd1 hC₀ hu_len hnx hnz
  have hF_ge : (8 * x.length + 8 * z.length + 25) + wg.coeff * (u.length + 1) ^ wg.deg + 5 ≤ F :=
    Nat.le_trans (by clear * - harg_b; omega) htot
  clear harg_b htot hnx hnz
  let F' := F - 1
  have hFpos : 1 ≤ F := by clear * - hF_ge; omega
  have hmargin : 8 * x.length + 8 * z.length + 25 ≤ F' - (wg.coeff * (u.length + 1) ^ wg.deg + 4) := by
    clear * - hF_ge hFpos; omega
  let M_tail := wg.coeff * (u.length + 1) ^ wg.deg + 3
  have h_const := evalExpr_const_of (env := [z]) (w := x) (fuel := F' - 2) (by clear * - hmargin; omega)
  have h_fstz : evalExpr (F' - 2 - 1 - x.length) [z] (.fstE (.var 0)) =
      some (fstWord z, F' - 6 - x.length - 2 * z.length) := by
    have hv := evalExpr_var_of (env := [z]) (i := 0) (v := z) rfl (fuel := F' - 2 - 1 - x.length - 1) (by clear * - hmargin; omega)
    have hf := evalExpr_fstE_of (by clear * - hmargin; omega) hv (by clear * - hmargin; omega)
    rwa [show F' - 2 - 1 - x.length - 1 - 1 - z.length - (z.length + 1) = F' - 6 - x.length - 2 * z.length by
      clear * -; omega] at hf
  let rem1 := F' - 6 - x.length - 2 * z.length
  have h_pair1 : evalExpr (F' - 1) [z] (.pairE (.const x) (.fstE (.var 0))) =
      some (pairWord x (fstWord z), rem1 - (2 * x.length + (fstWord z).length + 1)) :=
    evalExpr_pairE_of (by clear * - hmargin; omega) h_const h_fstz
      (by dsimp only [rem1]; clear * - hmargin hfst_le; omega)
  let rem2 := rem1 - (2 * x.length + (fstWord z).length + 1)
  have h_sndz : evalExpr rem2 [z] (.sndE (.var 0)) = some (sndWord z, rem2 - (2 * z.length + 3)) := by
    have hv := evalExpr_var_of (env := [z]) (i := 0) (v := z) rfl (fuel := rem2 - 1)
      (by dsimp only [rem2, rem1]; clear * - hmargin hfst_le; omega)
    have hs := evalExpr_sndE_of (by dsimp only [rem2, rem1]; clear * - hmargin hfst_le; omega) hv
      (by dsimp only [rem2, rem1]; clear * - hmargin hfst_le; omega)
    rwa [show rem2 - 1 - 1 - z.length - (z.length + 1) = rem2 - (2 * z.length + 3) by clear * -; omega] at hs
  let rem3 := rem2 - (2 * z.length + 3)
  have h_pair2 : evalExpr F' [z] (.pairE (.pairE (.const x) (.fstE (.var 0))) (.sndE (.var 0))) =
      some (u, rem3 - (2 * (pairWord x (fstWord z)).length + (sndWord z).length + 1)) :=
    evalExpr_pairE_of (by clear * - hmargin; omega) h_pair1 h_sndz
      (by dsimp only [rem3, rem2, rem1]; rw [pairWord_length]; clear * - hmargin hfst_le hsnd_le; omega)
  let rem4 := rem3 - (2 * (pairWord x (fstWord z)).length + (sndWord z).length + 1)
  have hrem4_ge : M_tail ≤ rem4 := by
    have hplen : (pairWord x (fstWord z)).length = 2 * x.length + (fstWord z).length + 1 := pairWord_length _ _
    dsimp only [M_tail, rem4, rem3, rem2, rem1]; rw [hplen]; clear * - hmargin hfst_le hsnd_le; omega
  obtain ⟨r_wg, h_wg, hr_wg, _⟩ := polyWitness_eval_margin wg u (margin := 1)
    (fuel := rem4 - 1) (by dsimp only [M_tail] at hrem4_ge; clear * - hrem4_ge; omega)
  have h_tail : evalExpr rem4 (u :: [z]) (.tailW wg.prog) = some ((g_pair u).tail, r_wg - 1) := by
    rw [show rem4 = (rem4 - 1) + 1 by dsimp only [M_tail] at hrem4_ge; clear * - hrem4_ge; omega]
    simp only [evalExpr, evalExpr_closed1 _ wg.prog wg.closed u [z], h_wg]
    cases r_wg with
    | zero => clear * - hr_wg; omega
    | succ r' => rfl
  have h_let : evalExpr F [z] (pgSpecExpr x wg.prog) = some ((g_pair u).tail, r_wg - 1) := by
    rw [pgSpecExpr, evalExpr_letE_of hFpos h_pair2]; exact h_tail
  simp only [evalCodeBounded, decodeExpr_encodeExpr]
  change (match evalExpr F [z] (pgSpecExpr x wg.prog) with | none => [] | some (out, _) => out) = _
  rw [h_let]

/-- **Exact Degree-Indexed Heyting Adjunction:**
for any search problems `R, T` and verifiable search problem `S`,
`R ⊓ S ≤ T` iff there exists a fixed polynomial degree `d` such that `R ≤ Refute_d(S → T)`. -/
theorem verifiable_searchMeet_le_iff_exists_searchImplDeg
    (R : SearchProblem) (S : VerifiableSearchProblem) (T : SearchProblem) :
    PolyReduces (searchMeet R S.toSearchProblem) T ↔
      ∃ d : Nat, PolyReduces R (searchImplDeg d S.toSearchProblem T) := by
  constructor
  · rintro ⟨f, g, hf, hg, hred⟩
    rcases hf with ⟨wf⟩
    rcases hg with ⟨wg⟩
    let d := max 1 (max wf.deg wg.deg)
    let C₀ := 30 + wf.coeff * 3 ^ wf.deg + wg.coeff * 5 ^ wg.deg
    let fR : Word → Word := fun x =>
      encodeImplCand (pfSpecExpr x wf.prog) (pgSpecExpr x wg.prog) (C₀ * (x.length + 1) ^ d)
    let gR : Word → Word → Word := fun x z =>
      (g (pairWord x (fstWord z)) (sndWord z)).tail
    refine ⟨d, fR, gR, ?_, ?_, ?_⟩
    · have hpf : PolyTimeFn (fun x => encodeExpr (pfSpecExpr x wf.prog)) := by
        have hp := polyTimeFn_append (polyTimeFn_const [true, false, false, false, true, false, true, false])
          (polyTimeFn_append (polyTimeFn_encodeConst polyTimeFn_id)
            (polyTimeFn_const ([false, false, false, false, false] ++ encodeExpr wf.prog)))
        simpa only [encodeExpr_pfSpec, List.append_assoc] using hp
      have hpg : PolyTimeFn (fun x => encodeExpr (pgSpecExpr x wg.prog)) := by
        have hp := polyTimeFn_append
          (polyTimeFn_const [true, false, false, false, true, false, true, false, true, false, true, false])
          (polyTimeFn_append (polyTimeFn_encodeConst polyTimeFn_id)
            (polyTimeFn_const ([true, false, true, true, false, false, false, false, false,
              true, true, false, false, false, false, false, false, false,
              false, true, false, false] ++ encodeExpr wg.prog)))
        simpa only [encodeExpr_pgSpec, List.append_assoc] using hp
      have hbud := polyTimeFn_polyBudget C₀ d
      exact polyTimeFn_pair (polyTimeFn_pair hpf hpg) hbud
    · have h_arg1 : PolyTimeFn (fun q => pairWord (fstWord q) (fstWord (sndWord q))) :=
        polyTimeFn_pair polyTimeFn_fst (polyTimeFn_fst_of polyTimeFn_snd)
      have h_arg2 : PolyTimeFn (fun q => sndWord (sndWord q)) :=
        polyTimeFn_snd_of polyTimeFn_snd
      have hg2 : PolyTimeFn2 (fun x y => g x y) := ⟨wg⟩
      exact polyTimeFn_tailW_of (polyTimeFn_comp2 hg2 h_arg1 h_arg2)
    · intro x z hz
      have hwf_M : isWellFormedImplCand (fR x) = true := isWellFormedImplCand_encode _ _ _
      simp only [searchImplDeg] at hz
      rw [hwf_M] at hz
      simp only [fR, encodeImplCand, fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hz
      cases hzu : unpairWord z with
      | none => rw [hzu] at hz; cases hz
      | some p =>
          obtain ⟨y, w⟩ := p
          simp only [hzu] at hz
          obtain ⟨hT, hnS⟩ := hz
          have hd_f : wf.deg ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
          have hd_g : wg.deg ≤ d := le_trans (le_max_right _ _) (le_max_right _ _)
          have hd1 : 1 ≤ d := le_max_left _ _
          have hf_eq := evalExpr_pfSpec wf x y d C₀ hd_f hd1 (by dsimp only [C₀]; omega)
          have hg_eq := evalExpr_pgSpec wg x z d C₀ hd_g hd1 (by dsimp only [C₀]; omega)
          have hz_fst : fstWord z = y := by simp only [fstWord, hzu, Option.getD_some]
          have hz_snd : sndWord z = w := by simp only [sndWord, hzu, Option.getD_some]
          rw [hf_eq] at hT
          rw [hg_eq, hz_fst, hz_snd] at hnS
          have hmeet := hred (pairWord x y) w hT
          simp only [searchMeet, unpairWord_pairWord] at hmeet
          rcases hmeet with ⟨r, hgr, hr⟩ | ⟨s, hgs, hs⟩
          · simp only [gR, hz_fst, hz_snd, hgr, tagLeft, List.tail_cons]; exact hr
          · exact absurd (by simpa only [hgs, tagRight, List.tail_cons, fstWord_pairWord, sndWord_pairWord] using hs) hnS
  · rintro ⟨d, f, g, hf, hg, hred⟩
    let fMeet : Word → Word := fun u =>
      let x := fstWord u
      let y := sndWord u
      let M := f x
      if isPairWord u && isWellFormedImplCand M then
        evalCodeBounded (sndWord M).length d (fstWord (fstWord M)) y
      else
        []
    let gMeet : Word → Word → Word := fun u w =>
      let x := fstWord u
      let y := sndWord u
      let M := f x
      if isPairWord u then
        if isWellFormedImplCand M then
          let s := evalCodeBounded (sndWord M).length d (sndWord (fstWord M)) (pairWord y w)
          if S.verify y s then tagRight s else tagLeft (g x (pairWord y w))
        else
          tagLeft (g x [])
      else
        []
    refine ⟨fMeet, gMeet, ?_, ?_, ?_⟩
    · have hf_x : PolyTimeFn (fun u => f (fstWord u)) := polyTimeFn_comp hf polyTimeFn_fst
      have hcf : PolyTimeFn (fun u => fstWord (fstWord (f (fstWord u)))) :=
        polyTimeFn_fst_of (polyTimeFn_fst_of hf_x)
      have hcw : PolyTimeFn (fun u => sndWord (f (fstWord u))) :=
        polyTimeFn_snd_of hf_x
      have heval := polyTimeFn_evalCodeBounded hcf polyTimeFn_snd hcw d
      have hwf_x : PolyTimeFn (fun u => [isWellFormedImplCand (f (fstWord u))]) :=
        polyTimeFn_comp polyTimeFn_isWellFormedImplCand hf_x
      have hcond : PolyTimeFn (fun u =>
          if isPairWord u then [isWellFormedImplCand (f (fstWord u))] else [false]) :=
        polyTimeFn_iteBool polyTimeFn_isPairWord hwf_x (polyTimeFn_const [false])
      have heq_cond : PolyTimeFn (fun u => [isPairWord u && isWellFormedImplCand (f (fstWord u))]) :=
        hcond.of_eq fun u => by cases isPairWord u <;> rfl
      exact polyTimeFn_iteBool heq_cond heval (polyTimeFn_const [])
    · have hu : PolyTimeFn (fun q => fstWord q) := polyTimeFn_fst
      have hw : PolyTimeFn (fun q => sndWord q) := polyTimeFn_snd
      have hx : PolyTimeFn (fun q => fstWord (fstWord q)) := polyTimeFn_fst_of hu
      have hy : PolyTimeFn (fun q => sndWord (fstWord q)) := polyTimeFn_snd_of hu
      have hM : PolyTimeFn (fun q => f (fstWord (fstWord q))) := polyTimeFn_comp hf hx
      have hcg : PolyTimeFn (fun q => sndWord (fstWord (f (fstWord (fstWord q))))) :=
        polyTimeFn_snd_of (polyTimeFn_fst_of hM)
      have hcw : PolyTimeFn (fun q => sndWord (f (fstWord (fstWord q)))) :=
        polyTimeFn_snd_of hM
      have hpyw : PolyTimeFn (fun q => pairWord (sndWord (fstWord q)) (sndWord q)) :=
        polyTimeFn_pair hy hw
      have hs : PolyTimeFn (fun q =>
          evalCodeBounded (sndWord (f (fstWord (fstWord q)))).length d
            (sndWord (fstWord (f (fstWord (fstWord q)))))
            (pairWord (sndWord (fstWord q)) (sndWord q))) :=
        polyTimeFn_evalCodeBounded hcg hpyw hcw d
      have hver : PolyTimeFn (fun q => [S.verify (sndWord (fstWord q))
          (evalCodeBounded (sndWord (f (fstWord (fstWord q)))).length d
            (sndWord (fstWord (f (fstWord (fstWord q)))))
            (pairWord (sndWord (fstWord q)) (sndWord q)))]) :=
        polyTimeBoolFn2_comp S.verify_poly hy hs
      have hg_yw : PolyTimeFn (fun q => g (fstWord (fstWord q)) (pairWord (sndWord (fstWord q)) (sndWord q))) :=
        polyTimeFn_comp2 hg hx hpyw
      have hg_nil : PolyTimeFn (fun q => g (fstWord (fstWord q)) []) :=
        polyTimeFn_comp2 hg hx (polyTimeFn_const [])
      have hbranch_ver := polyTimeFn_iteBool hver (polyTimeFn_tagRight_of hs) (polyTimeFn_tagLeft_of hg_yw)
      have hwf_q : PolyTimeFn (fun q => [isWellFormedImplCand (f (fstWord (fstWord q)))]) :=
        polyTimeFn_comp polyTimeFn_isWellFormedImplCand hM
      have hbranch_wf := polyTimeFn_iteBool hwf_q hbranch_ver (polyTimeFn_tagLeft_of hg_nil)
      have hpair_u : PolyTimeFn (fun q => [isPairWord (fstWord q)]) :=
        polyTimeFn_comp polyTimeFn_isPairWord hu
      exact polyTimeFn_iteBool hpair_u hbranch_wf (polyTimeFn_const [])
    · intro u w hT
      cases hu : unpairWord u with
      | none =>
          have hnp : isPairWord u = false := by
            cases hb : isPairWord u with
            | false => rfl
            | true => obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb; rw [hu] at hxy; cases hxy
          simp only [searchMeet, hu, gMeet, hnp, Bool.false_eq_true, ↓reduceIte]
      | some p =>
          obtain ⟨x, y⟩ := p
          have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
          have hfu : fstWord u = x := by simp only [fstWord, hu, Option.getD_some]
          have hsu : sndWord u = y := by simp only [sndWord, hu, Option.getD_some]
          by_cases hwfM : isWellFormedImplCand (f x) = true
          · let s := evalCodeBounded (sndWord (f x)).length d (sndWord (fstWord (f x))) (pairWord y w)
            have hg_base : gMeet u w = if S.verify y s then tagRight s else tagLeft (g x (pairWord y w)) := by
              simp only [gMeet, hp, hfu, hsu, hwfM, ↓reduceIte]; rfl
            by_cases hvs : S.verify y s = true
            · simp only [searchMeet, hu, hg_base, hvs, ↓reduceIte]
              exact Or.inr ⟨s, rfl, (S.verify_spec y s).mpr hvs⟩
            · simp only [searchMeet, hu, hg_base, hvs, Bool.false_eq_true, ↓reduceIte]
              have hnS : ¬ S.rel y s := fun hrel => hvs ((S.verify_spec y s).mp hrel)
              have hfT : T.rel (evalCodeBounded (sndWord (f x)).length d (fstWord (fstWord (f x))) y) w := by
                simpa only [fMeet, hp, hwfM, Bool.and_self, ↓reduceIte, hfu, hsu] using hT
              exact Or.inl ⟨g x (pairWord y w), rfl, hred x (pairWord y w) (by
                simp only [searchImplDeg, hwfM, ↓reduceIte, unpairWord_pairWord]; exact ⟨hfT, hnS⟩)⟩
          · have hwfF : isWellFormedImplCand (f x) = false := Bool.eq_false_iff.mpr hwfM
            simp only [searchMeet, hu, gMeet, hp, hfu, hwfF, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨g x [], rfl, hred x [] (by simp only [searchImplDeg, hwfF, Bool.false_eq_true, ↓reduceIte])⟩

/-- **Intuitionistic Non-Contradiction (`x ∧ ¬x = ⊥` → `S ⊓ Refute_d(S) ∈ FP`):**
given any `x` and candidate degree-`d` solver `M` for a verifiable problem `S`,
running `M(x)` either solves `S(x)` or immediately refutes `M` at `x`. -/
theorem searchMeet_negDeg_inFP (S : VerifiableSearchProblem) (d : Nat) :
    InFP (searchMeet S.toSearchProblem (searchNegDeg d S.toSearchProblem)) := by
  have h1 : PolyReduces (searchMeet (searchNegDeg d S.toSearchProblem) S.toSearchProblem) botSearch :=
    (verifiable_searchMeet_le_iff_exists_searchImplDeg
      (searchNegDeg d S.toSearchProblem) S botSearch).mpr
      ⟨d, search_preorder_refl (searchNegDeg d S.toSearchProblem)⟩
  have hcomm : PolyReduces (searchMeet S.toSearchProblem (searchNegDeg d S.toSearchProblem))
      (searchMeet (searchNegDeg d S.toSearchProblem) S.toSearchProblem) :=
    le_searchMeet (searchMeet_le_right _ _) (searchMeet_le_left _ _)
  exact (inFP_iff_reduces_bot _).mpr (search_preorder_trans hcomm h1)

/-- **Intuitionistic Non-Contradiction Law for Search Problems:**
if `R` reduces to both a verifiable search problem `S` and its degree-`d` self-refutation
`Refute_d(S)`, then `R ∈ FP` (explicit reduction, zero custom axioms). -/
theorem reduces_to_both_and_refute_implies_fp {R : SearchProblem} {S : VerifiableSearchProblem} {d : Nat}
    (hS : PolyReduces R S.toSearchProblem)
    (hNeg : PolyReduces R (searchNegDeg d S.toSearchProblem)) : InFP R := by
  have hMeet : PolyReduces (searchMeet R S.toSearchProblem) botSearch :=
    (verifiable_searchMeet_le_iff_exists_searchImplDeg R S botSearch).mpr ⟨d, hNeg⟩
  have hR : PolyReduces R (searchMeet R S.toSearchProblem) :=
    le_searchMeet (search_preorder_refl R) hS
  exact (inFP_iff_reduces_bot R).mpr (search_preorder_trans hR hMeet)

/-! ### Ideal Completion `SearchIdeal` & Choice-Free `HeytingAlgebra SearchIdeal` Instance -/

/-- Downward-closed, join-closed non-empty ideal of `SearchProblem`s under `PolyReduces`. -/
structure SearchIdeal where
  mem : SearchProblem → Prop
  has_bot : mem botSearch
  downward : ∀ {R S : SearchProblem}, PolyReduces R S → mem S → mem R
  join_closed : ∀ {R S : SearchProblem}, mem R → mem S → mem (searchJoin R S)

namespace SearchIdeal

/-- Extensionality for `SearchIdeal`: two ideals are equal iff they contain the same search problems. -/
@[ext] theorem ext {I J : SearchIdeal} (h : ∀ R, I.mem R ↔ J.mem R) : I = J := by
  rcases I with ⟨m₁, hb₁, hd₁, hj₁⟩
  rcases J with ⟨m₂, hb₂, hd₂, hj₂⟩
  have hm : m₁ = m₂ := funext fun R => propext (h R)
  subst hm
  rfl

/-- Principal ideal `↓S` generated by a search problem `S`. -/
def principal (S : SearchProblem) : SearchIdeal where
  mem R := PolyReduces R S
  has_bot := botSearch_le S
  downward := search_preorder_trans
  join_closed h₁ h₂ := searchJoin_le h₁ h₂

/-- Membership characterization of the principal ideal: `R ∈ principal S ↔ PolyReduces R S`. -/
@[simp] theorem mem_principal (R S : SearchProblem) : (principal S).mem R ↔ PolyReduces R S :=
  Iff.rfl

instance : PartialOrder SearchIdeal where
  le I J := ∀ R, I.mem R → J.mem R
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ R hR := h₂₃ R (h₁₂ R hR)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun R => ⟨h₁₂ R, h₂₁ R⟩

/-- The principal-ideal map embeds the `PolyReduces` preorder faithfully into `SearchIdeal`. -/
theorem principal_le_iff (R S : SearchProblem) :
    principal R ≤ principal S ↔ PolyReduces R S :=
  ⟨fun h => h R (search_preorder_refl R), fun hRS _ hT => search_preorder_trans hT hRS⟩

instance : OrderBot SearchIdeal where
  bot :=
    { mem := InFP
      has_bot := botSearch_inFP
      downward := fun hRS hS => inFP_of_le hRS hS
      join_closed := fun hR hS =>
        (inFP_iff_reduces_bot _).mpr (searchJoin_le
          ((inFP_iff_reduces_bot _).mp hR) ((inFP_iff_reduces_bot _).mp hS)) }
  bot_le I R hR := I.downward ((inFP_iff_reduces_bot R).mp hR) I.has_bot

instance : OrderTop SearchIdeal where
  top :=
    { mem := fun _ => True
      has_bot := trivial
      downward := fun _ _ => trivial
      join_closed := fun _ _ => trivial }
  le_top _ _ _ := trivial

/-- Ideal meet `I ⊓ J` (`I ∩ J`). -/
def infIdeal (I J : SearchIdeal) : SearchIdeal where
  mem R := I.mem R ∧ J.mem R
  has_bot := ⟨I.has_bot, J.has_bot⟩
  downward hRS hS := ⟨I.downward hRS hS.1, J.downward hRS hS.2⟩
  join_closed h₁ h₂ := ⟨I.join_closed h₁.1 h₂.1, J.join_closed h₁.2 h₂.2⟩

/-- Ideal join `I ⊔ J`: downward closure of `searchJoin` over `I × J`. -/
def supIdeal (I J : SearchIdeal) : SearchIdeal where
  mem R := ∃ A B : SearchProblem, I.mem A ∧ J.mem B ∧ PolyReduces R (searchJoin A B)
  has_bot := ⟨botSearch, botSearch, I.has_bot, J.has_bot, botSearch_le _⟩
  downward hRT hT := by
    obtain ⟨A, B, hA, hB, hTB⟩ := hT
    exact ⟨A, B, hA, hB, search_preorder_trans hRT hTB⟩
  join_closed := by
    rintro R₁ R₂ ⟨A₁, B₁, hA₁, hB₁, hR₁⟩ ⟨A₂, B₂, hA₂, hB₂, hR₂⟩
    refine ⟨searchJoin A₁ A₂, searchJoin B₁ B₂, I.join_closed hA₁ hA₂, J.join_closed hB₁ hB₂, ?_⟩
    apply searchJoin_le
    · exact search_preorder_trans hR₁
        (searchJoin_le
          (search_preorder_trans (searchJoin_left_le A₁ A₂) (searchJoin_left_le _ _))
          (search_preorder_trans (searchJoin_left_le B₁ B₂) (searchJoin_right_le _ _)))
    · exact search_preorder_trans hR₂
        (searchJoin_le
          (search_preorder_trans (searchJoin_right_le A₁ A₂) (searchJoin_left_le _ _))
          (search_preorder_trans (searchJoin_right_le B₁ B₂) (searchJoin_right_le _ _)))

instance : Lattice SearchIdeal where
  inf := infIdeal
  sup := supIdeal
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ R hR := ⟨h₁ R hR, h₂ R hR⟩
  le_sup_left I J R hR := ⟨R, botSearch, hR, J.has_bot, searchJoin_left_le R botSearch⟩
  le_sup_right I J R hR := ⟨botSearch, R, I.has_bot, hR, searchJoin_right_le botSearch R⟩
  sup_le I J K hIK hJK R := by
    rintro ⟨A, B, hA, hB, hRAB⟩
    exact K.downward hRAB (K.join_closed (hIK A hA) (hJK B hB))

instance : HImp SearchIdeal where
  himp I J :=
    { mem := fun R => ∀ A : SearchProblem, I.mem A → J.mem (searchMeet R A)
      has_bot := fun A _ => J.downward (searchMeet_le_left botSearch A) J.has_bot
      downward := fun hRS hS A hA => J.downward (searchMeet_mono_left hRS) (hS A hA)
      join_closed := fun hR₁ hR₂ A hA =>
        J.downward (searchMeet_distrib_left _ _ A) (J.join_closed (hR₁ A hA) (hR₂ A hA)) }

instance : Compl SearchIdeal where
  compl I := I ⇨ ⊥

/-- Membership in `⊥ : SearchIdeal` is exact `InFP` membership. -/
@[simp] theorem mem_bot (R : SearchProblem) : (⊥ : SearchIdeal).mem R ↔ InFP R := Iff.rfl
/-- Every search problem belongs to `⊤ : SearchIdeal`. -/
@[simp] theorem mem_top (R : SearchProblem) : (⊤ : SearchIdeal).mem R ↔ True := Iff.rfl
/-- Membership in `I ⊓ J` is conjunction of membership in `I` and `J`. -/
@[simp] theorem mem_inf (I J : SearchIdeal) (R : SearchProblem) :
    (I ⊓ J).mem R ↔ I.mem R ∧ J.mem R := Iff.rfl
/-- Membership in `I ⊔ J` holds iff `R` reduces to `searchJoin A B` for some `A ∈ I` and `B ∈ J`. -/
@[simp] theorem mem_sup (I J : SearchIdeal) (R : SearchProblem) :
    (I ⊔ J).mem R ↔ ∃ A B : SearchProblem, I.mem A ∧ J.mem B ∧ PolyReduces R (searchJoin A B) :=
  Iff.rfl
/-- Membership in the Heyting implication `I ⇨ J` holds iff `searchMeet R A ∈ J` for all `A ∈ I`. -/
@[simp] theorem mem_himp (I J : SearchIdeal) (R : SearchProblem) :
    (I ⇨ J).mem R ↔ ∀ A : SearchProblem, I.mem A → J.mem (searchMeet R A) := Iff.rfl
/-- Membership in the Heyting pseudocomplement `Iᶜ` holds iff `searchMeet R A ∈ FP` for all `A ∈ I`. -/
@[simp] theorem mem_compl (I : SearchIdeal) (R : SearchProblem) :
    Iᶜ.mem R ↔ ∀ A : SearchProblem, I.mem A → InFP (searchMeet R A) := Iff.rfl

/-- Exact Heyting residuation adjunction on `SearchIdeal`: `I ⊓ J ≤ K ↔ I ≤ J ⇨ K`. -/
theorem searchMeet_le_iff_le_searchImpl (I J K : SearchIdeal) :
    I ⊓ J ≤ K ↔ I ≤ J ⇨ K := by
  constructor
  · intro h R hR A hA
    exact h (searchMeet R A) ((mem_inf I J _).mpr ⟨I.downward (searchMeet_le_left R A) hR,
      J.downward (searchMeet_le_right R A) hA⟩)
  · intro h R hIJ
    obtain ⟨hRI, hRJ⟩ := (mem_inf I J R).mp hIJ
    exact K.downward (le_searchMeet (search_preorder_refl R) (search_preorder_refl R)) (h R hRI R hRJ)

instance : HeytingAlgebra SearchIdeal where
  le_himp_iff I J K := (searchMeet_le_iff_le_searchImpl I J K).symm
  himp_bot _ := rfl

/-- The principal ideal of `botSearch` is `⊥`. -/
@[simp] theorem principal_bot : principal botSearch = ⊥ :=
  SearchIdeal.ext fun R => (inFP_iff_reduces_bot R).symm

/-- The principal ideal of `topSearch` is `⊤`. -/
@[simp] theorem principal_top : principal topSearch = ⊤ :=
  SearchIdeal.ext fun R => ⟨fun _ => trivial, fun _ => le_topSearch R⟩

/-- `principal` preserves binary meets (`principal (searchMeet S T) = principal S ⊓ principal T`). -/
@[simp] theorem principal_meet (S T : SearchProblem) :
    principal (searchMeet S T) = principal S ⊓ principal T :=
  SearchIdeal.ext fun R => by
    rw [mem_principal, mem_inf, mem_principal, mem_principal]
    exact ⟨fun h => ⟨search_preorder_trans h (searchMeet_le_left S T),
      search_preorder_trans h (searchMeet_le_right S T)⟩,
      fun ⟨h₁, h₂⟩ => le_searchMeet h₁ h₂⟩

/-- `principal` preserves binary joins (`principal (searchJoin S T) = principal S ⊔ principal T`). -/
@[simp] theorem principal_join (S T : SearchProblem) :
    principal (searchJoin S T) = principal S ⊔ principal T :=
  SearchIdeal.ext fun R => by
    rw [mem_principal, mem_sup]
    constructor
    · intro h
      exact ⟨S, T, search_preorder_refl S, search_preorder_refl T, h⟩
    · rintro ⟨A, B, hA, hB, hRAB⟩
      exact search_preorder_trans hRAB
        (searchJoin_le (search_preorder_trans ((mem_principal A S).mp hA) (searchJoin_left_le S T))
          (search_preorder_trans ((mem_principal B T).mp hB) (searchJoin_right_le S T)))

/-- For a verifiable `S`, `R ∈ principal S ⇨ principal T` iff `R` reduces to `searchImplDeg d S T` for some degree `d`. -/
theorem mem_himp_principal_iff_exists_searchImplDeg
    (S : VerifiableSearchProblem) (T R : SearchProblem) :
    (principal S.toSearchProblem ⇨ principal T).mem R ↔
      ∃ d : Nat, PolyReduces R (searchImplDeg d S.toSearchProblem T) := by
  rw [← verifiable_searchMeet_le_iff_exists_searchImplDeg R S T]
  constructor
  · intro h
    exact h S.toSearchProblem (search_preorder_refl _)
  · intro h A hAS
    exact search_preorder_trans (searchMeet_mono_right hAS) h

/-- For a verifiable `S`, `R ∈ (principal S)ᶜ` iff `R` reduces to `searchNegDeg d S` for some degree `d`. -/
theorem mem_compl_principal_iff_exists_searchNegDeg
    (S : VerifiableSearchProblem) (R : SearchProblem) :
    (principal S.toSearchProblem)ᶜ.mem R ↔
      ∃ d : Nat, PolyReduces R (searchNegDeg d S.toSearchProblem) := by
  change (principal S.toSearchProblem ⇨ (⊥ : SearchIdeal)).mem R ↔ _
  rw [← principal_bot]
  exact mem_himp_principal_iff_exists_searchImplDeg S botSearch R

end SearchIdeal

/-! ## Section 4: Constructive Matrix-Halving, `(FP/poly)_{io}` Dichotomy, `UniformSATRefuter` & `TFNP` -/

section I12b

/-- Alias of `polyTimeBoolFn2_comp`: composing a `PolyTimeBoolFn2` with two `PolyTimeFn` arguments stays in `PolyTimeFn`. -/
theorem polyTimeFn_comp2_bool {p : Word → Word → Bool} {f g : Word → Word}
    (hp : PolyTimeBoolFn2 p) (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => [p (f x) (g x)]) :=
  (polyTimeFn_comp hp (polyTimeFn_pair hf hg)).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-! ### Part 4.1: Bounded-Memory `loopBits` Combinator & Constructive `listSearch` -/

private theorem evalLoop_foldl_bounded
    {stepFn : Bool → Word → Word → Word} (wStep : PolyWitness (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (u : Word) (P : Word → Prop) (B : Nat)
    (hB : ∀ b acc, P acc → acc.length ≤ B ∧ P (stepFn b acc u)) :
    ∀ (xs : List Bool) (acc : Word) (fuel : Nat),
      P acc →
      let S := 5 * B + 3 * u.length + wStep.coeff * (2 * B + u.length + 5) ^ wStep.deg + 25
      xs.length * (S + 1) ≤ fuel →
      ∃ r, evalLoop fuel [u] xs acc (.letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) wStep.prog) =
        some (xs.foldl (fun a b => stepFn b a u) acc, r) := by
  intro xs
  induction xs with
  | nil =>
      intro acc fuel _ S _
      exact ⟨fuel, by simp only [evalLoop, List.foldl_nil]⟩
  | cons b bs ih =>
      intro acc fuel hP S hfuel
      have hlen_acc : acc.length ≤ B := (hB b acc hP).1
      have hP_next : P (stepFn b acc u) := (hB b acc hP).2
      have hfuel_ge : S + 1 ≤ fuel := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hfuel
        clear * - hfuel; omega
      let fuel' := fuel - 1
      have hfuel_succ : fuel = fuel' + 1 := by clear * - hfuel_ge; omega
      let p1 := pairWord acc u
      let p2 := pairWord [b] p1
      have hp1_len : p1.length = 2 * acc.length + u.length + 1 := pairWord_length acc u
      have hp2_len : p2.length = 2 * acc.length + u.length + 4 := by
        simp only [p2, p1, pairWord_length, List.length_singleton]; clear * -; omega
      have h_acc := evalExpr_var_of (env := [b] :: acc :: [u]) (i := 1) (v := acc) rfl (fuel := fuel' - 5)
        (by dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge hlen_acc; omega)
      have h_u := evalExpr_var_of (env := [b] :: acc :: [u]) (i := 2) (v := u) rfl (fuel := fuel' - 5 - 1 - acc.length)
        (by dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge hlen_acc; omega)
      have hp1_eval : evalExpr (fuel' - 4) ([b] :: acc :: [u]) (.pairE (.var 1) (.var 2)) =
          some (p1, fuel' - 8 - 3 * acc.length - 2 * u.length) := by
        have hp := evalExpr_pairE_of (fuel := fuel' - 4) (by dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge; omega)
          h_acc h_u (by dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge hlen_acc; omega)
        rwa [show fuel' - 5 - 1 - acc.length - 1 - u.length - (2 * acc.length + u.length + 1) =
          fuel' - 8 - 3 * acc.length - 2 * u.length by clear * -; omega] at hp
      have h_b : evalExpr (fuel' - 2) ([b] :: acc :: [u]) (.var 0) = some ([b], fuel' - 4) := by
        have hb := evalExpr_var_of (env := [b] :: acc :: [u]) (i := 0) (v := [b]) rfl (fuel := fuel' - 2)
          (by rw [List.length_singleton]; dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge; omega)
        rwa [show fuel' - 2 - 1 - ([b] : Word).length = fuel' - 4 by rw [List.length_singleton]; clear * -; omega] at hb
      have hp2_eval : evalExpr (fuel' - 1) ([b] :: acc :: [u])
          (.pairE (.var 0) (.pairE (.var 1) (.var 2))) =
          some (p2, fuel' - 12 - 5 * acc.length - 3 * u.length) := by
        have hp := evalExpr_pairE_of (fuel := fuel' - 1) (by dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge; omega)
          h_b hp1_eval (by simp only [List.length_singleton, hp1_len]; dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge hlen_acc; omega)
        rwa [show fuel' - 8 - 3 * acc.length - 2 * u.length - (2 * ([b] : Word).length + p1.length + 1) =
          fuel' - 12 - 5 * acc.length - 3 * u.length by simp only [List.length_singleton, hp1_len]; clear * -; omega] at hp
      let rem1 := fuel' - 12 - 5 * acc.length - 3 * u.length
      have hmin_r1 : min rem1 (fuel' - 1) = rem1 := by
        dsimp only [rem1]; clear * -; omega
      let margin := bs.length * (S + 1)
      have hpow_p2 : (p2.length + 1) ^ wStep.deg ≤ (2 * B + u.length + 5) ^ wStep.deg :=
        Nat.pow_le_pow_left (by clear * - hp2_len hlen_acc; omega) _
      have hcoeff_p2 : wStep.coeff * (p2.length + 1) ^ wStep.deg ≤
          wStep.coeff * (2 * B + u.length + 5) ^ wStep.deg :=
        Nat.mul_le_mul_left _ hpow_p2
      have hrem1_margin : wStep.coeff * (p2.length + 1) ^ wStep.deg + margin ≤ rem1 := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hfuel
        dsimp only [rem1, margin, fuel', S] at *
        clear * - hfuel hlen_acc hcoeff_p2
        omega
      obtain ⟨r₀, hr₀, hr₀_margin, _⟩ := polyWitness_eval_margin wStep p2 hrem1_margin
      have hstep_eq : stepFn ((fstWord p2).headD false) (fstWord (sndWord p2)) (sndWord (sndWord p2)) =
          stepFn b acc u := by
        simp only [p2, p1, fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      rw [hstep_eq] at hr₀
      have hbody_eval : evalExpr fuel' ([b] :: acc :: [u])
          (.letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) wStep.prog) =
          some (stepFn b acc u, r₀) := by
        conv_lhs => rw [show fuel' = (fuel' - 1) + 1 by
          dsimp only [fuel', S] at hfuel_ge ⊢; clear * - hfuel_ge; omega]
        simp only [evalExpr, hp2_eval]
        change evalExpr (min rem1 (fuel' - 1)) (p2 :: [b] :: acc :: [u]) wStep.prog = _
        rw [hmin_r1, evalExpr_closed1 _ wStep.prog wStep.closed p2 _, hr₀]
      have hmin_fin : bs.length * (S + 1) ≤ min r₀ fuel' := by
        have hmf : bs.length * (S + 1) ≤ fuel' := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hfuel
          dsimp only [fuel', S] at hfuel ⊢; clear * - hfuel; omega
        exact le_min hr₀_margin hmf
      obtain ⟨rfin, hrfin⟩ := ih (stepFn b acc u) (min r₀ fuel') hP_next hmin_fin
      refine ⟨rfin, ?_⟩
      conv_lhs => rw [hfuel_succ]
      simp only [evalLoop, hbody_eval]
      exact hrfin

/-- General bounded-memory polynomial-time `loopBits` combinator. -/
theorem polyTimeFn_loopBits_bounded {xsFn initFn : Word → Word}
    {stepFn : Bool → Word → Word → Word}
    (hxs : PolyTimeFn xsFn) (hinit : PolyTimeFn initFn)
    (hstep : PolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : Word → Word → Prop) (cB kB : Nat)
    (hinitP : ∀ u, P u (initFn u))
    (hstepP : ∀ u b acc, P u acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ P u (stepFn b acc u)) :
    PolyTimeFn (fun u => (xsFn u).foldl (fun a b => stepFn b a u) (initFn u)) := by
  rcases hxs with ⟨wxs⟩
  rcases hinit with ⟨winit⟩
  rcases hstep with ⟨wstep⟩
  let kB' := max kB 1
  let dM := max kB' (kB' * wstep.deg)
  let deg := max (wxs.deg + dM) (max winit.deg 1)
  have hkB_le : kB ≤ kB' := le_max_left _ _
  have h1_kB' : 1 ≤ kB' := le_max_right _ _
  have h1_dM : 1 ≤ dM := le_trans h1_kB' (le_max_left _ _)
  have hxs_le : wxs.deg ≤ deg := le_trans (Nat.le_add_right _ _) (le_max_left _ _)
  have hinit_le : winit.deg ≤ deg := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1_le : 1 ≤ deg := le_trans (le_max_right _ _) (le_max_right _ _)
  let K2 := 2 * cB + 6
  let C_step := 5 * cB + 3 + wstep.coeff * K2 ^ wstep.deg + 26
  let C_tot := wxs.coeff + winit.coeff + (wxs.coeff + 1) * C_step + 10
  let stepProg : WordExpr := .letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) wstep.prog
  let prog : WordExpr := .loopBits wxs.prog winit.prog stepProg
  have hstepProg_c : IsClosed 3 stepProg = true := by
    simp only [stepProg, IsClosed, Bool.and_true, decide_true]
    exact isClosed_mono (by omega) wstep.closed
  have hclosed : IsClosed 1 prog = true := by
    simp only [prog, IsClosed, wxs.closed, winit.closed, hstepProg_c, Bool.and_self]
  refine ⟨⟨prog, hclosed, C_tot, deg, fun u => ?_⟩⟩
  let n := u.length + 1
  have hn1 : 1 ≤ n := by omega
  let B := cB * n ^ kB'
  have hB_ge : ∀ acc, P u acc → acc.length ≤ B := fun acc hP =>
    le_trans (hstepP u false acc hP).1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hkB_le))
  let S := 5 * B + 3 * u.length + wstep.coeff * (2 * B + u.length + 5) ^ wstep.deg + 25
  have hxs_len : (xsFn u).length ≤ wxs.coeff * n ^ wxs.deg := wxs.len_le u
  have h2B_bound : 2 * B + u.length + 5 ≤ K2 * n ^ kB' := by
    have hk_pow : n ≤ n ^ kB' := by
      calc n = n ^ 1 := (Nat.pow_one n).symm
        _ ≤ n ^ kB' := Nat.pow_le_pow_right hn1 h1_kB'
    have hu_le : u.length + 5 ≤ 6 * n ^ kB' := by
      have : u.length + 5 ≤ 6 * n := by simp [n]; omega
      exact le_trans this (Nat.mul_le_mul_left 6 hk_pow)
    calc 2 * B + u.length + 5 = (2 * cB) * n ^ kB' + (u.length + 5) := by
          dsimp only [B]; rw [← Nat.mul_assoc, Nat.add_assoc]
      _ ≤ (2 * cB) * n ^ kB' + 6 * n ^ kB' := Nat.add_le_add_left hu_le _
      _ = K2 * n ^ kB' := by simp only [K2, Nat.add_mul]
  have hpow_step : (2 * B + u.length + 5) ^ wstep.deg ≤ K2 ^ wstep.deg * n ^ (kB' * wstep.deg) := by
    calc (2 * B + u.length + 5) ^ wstep.deg
        ≤ (K2 * n ^ kB') ^ wstep.deg := Nat.pow_le_pow_left h2B_bound _
      _ = K2 ^ wstep.deg * (n ^ kB') ^ wstep.deg := Nat.mul_pow _ _ _
      _ = K2 ^ wstep.deg * n ^ (kB' * wstep.deg) := by rw [← Nat.pow_mul]
  have hndM : 1 ≤ n ^ dM := nat_pow_pos hn1 dM
  have hS_bound : S + 1 ≤ C_step * n ^ dM := by
    have h5B : 5 * B ≤ (5 * cB) * n ^ dM := by
      have hp := Nat.pow_le_pow_right hn1 (le_max_left kB' (kB' * wstep.deg))
      calc 5 * B = (5 * cB) * n ^ kB' := by dsimp only [B]; rw [← Nat.mul_assoc]
        _ ≤ (5 * cB) * n ^ dM := Nat.mul_le_mul_left _ hp
    have hu3 : 3 * u.length ≤ 3 * n ^ dM := by
      have hp : n ≤ n ^ dM := by
        calc n = n ^ 1 := (Nat.pow_one n).symm
          _ ≤ n ^ dM := Nat.pow_le_pow_right hn1 h1_dM
      have : 3 * u.length ≤ 3 * n := by dsimp only [n]; omega
      exact le_trans this (Nat.mul_le_mul_left 3 hp)
    have hws_b : wstep.coeff * (2 * B + u.length + 5) ^ wstep.deg ≤
        (wstep.coeff * K2 ^ wstep.deg) * n ^ dM := by
      have hp := Nat.pow_le_pow_right hn1 (le_max_right kB' (kB' * wstep.deg))
      calc wstep.coeff * (2 * B + u.length + 5) ^ wstep.deg
          ≤ wstep.coeff * (K2 ^ wstep.deg * n ^ (kB' * wstep.deg)) :=
            Nat.mul_le_mul_left _ hpow_step
        _ = (wstep.coeff * K2 ^ wstep.deg) * n ^ (kB' * wstep.deg) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (wstep.coeff * K2 ^ wstep.deg) * n ^ dM := Nat.mul_le_mul_left _ hp
    have hc26 : 26 ≤ 26 * n ^ dM := by omega
    have hCstep_exp : C_step * n ^ dM =
        (5 * cB) * n ^ dM + 3 * n ^ dM + (wstep.coeff * K2 ^ wstep.deg) * n ^ dM + 26 * n ^ dM := by
      simp only [C_step, Nat.add_mul]
    dsimp only [S]; omega
  let L_loop := (xsFn u).length * (S + 1)
  have hL_loop : L_loop ≤ (wxs.coeff + 1) * C_step * n ^ deg := by
    have h1 : (xsFn u).length * (S + 1) ≤ (wxs.coeff * n ^ wxs.deg) * (C_step * n ^ dM) :=
      Nat.mul_le_mul hxs_len hS_bound
    have h2 : (wxs.coeff * n ^ wxs.deg) * (C_step * n ^ dM) =
        (wxs.coeff * C_step) * n ^ (wxs.deg + dM) := by
      rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (n ^ wxs.deg), ← Nat.mul_assoc]
    have h3 : n ^ (wxs.deg + dM) ≤ n ^ deg := Nat.pow_le_pow_right hn1 (le_max_left _ _)
    calc L_loop ≤ (wxs.coeff * C_step) * n ^ (wxs.deg + dM) := le_trans h1 (le_of_eq h2)
      _ ≤ (wxs.coeff * C_step) * n ^ deg := Nat.mul_le_mul_left _ h3
      _ ≤ ((wxs.coeff + 1) * C_step) * n ^ deg := by
          apply Nat.mul_le_mul_right
          simp only [Nat.add_mul, Nat.one_mul]; omega
  let F := C_tot * n ^ deg
  have hndeg : 1 ≤ n ^ deg := nat_pow_pos hn1 deg
  have hwxs_cost : wxs.coeff * n ^ wxs.deg ≤ wxs.coeff * n ^ deg :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hxs_le)
  have hwinit_cost : winit.coeff * n ^ winit.deg ≤ winit.coeff * n ^ deg :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hinit_le)
  have hF_split : wxs.coeff * n ^ wxs.deg + (winit.coeff * n ^ winit.deg + L_loop) + 1 ≤ F := by
    have hCtot_exp : C_tot * n ^ deg =
        wxs.coeff * n ^ deg + winit.coeff * n ^ deg + (wxs.coeff + 1) * C_step * n ^ deg + 10 * n ^ deg := by
      simp only [C_tot, Nat.add_mul]
    dsimp only [F]; omega
  obtain ⟨r₁, hr₁, hr₁_m, hr₁_min⟩ := polyWitness_eval_margin wxs u
    (margin := winit.coeff * n ^ winit.deg + L_loop) (fuel := F - 1)
    (by dsimp only [n] at hF_split ⊢; omega)
  obtain ⟨r₂, hr₂, hr₂_m, hr₂_min⟩ := polyWitness_eval_margin winit u
    (margin := L_loop) (fuel := min r₁ (F - 1)) hr₁_min
  have hmin2 : L_loop ≤ min r₂ (F - 1) :=
    le_min hr₂_m (le_trans (Nat.le_add_left L_loop (winit.coeff * n ^ winit.deg))
      (le_trans hr₁_min (min_le_right _ _)))
  obtain ⟨rfin, hrfin⟩ := evalLoop_foldl_bounded wstep u (P u) B
    (fun b acc hP => ⟨hB_ge acc hP, (hstepP u b acc hP).2⟩)
    (xsFn u) (initFn u) (min r₂ (F - 1)) (hinitP u) hmin2
  refine ⟨rfin, ?_⟩
  change evalExpr F [u] prog = _
  rw [show F = (F - 1) + 1 by dsimp only [F]; omega]
  simp only [prog, evalExpr, hr₁, hr₂]
  exact hrfin

/-- Encode a list of binary words as a right-nested `pairWord` chain (`[]` for empty). -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- The encoded word length of `encodeWordList ws` is at least the number of elements `ws.length`. -/
theorem length_le_encodeWordList : ∀ ws : List Word, ws.length ≤ (encodeWordList ws).length
  | [] => Nat.zero_le _
  | w :: ws => by
      simp only [encodeWordList, List.length_cons, pairWord_length]
      have := length_le_encodeWordList ws
      omega

/-- If every word in `ws` has length at most `m`, then `(encodeWordList ws).length ≤ ws.length * (2 * m + 1)`. -/
theorem encodeWordList_length_le (m : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ m) → (encodeWordList ws).length ≤ ws.length * (2 * m + 1)
  | [], _ => Nat.zero_le _
  | w :: ws, hw => by
      have hw1 : w.length ≤ m := hw w (List.mem_cons_self ..)
      have hws : (encodeWordList ws).length ≤ ws.length * (2 * m + 1) :=
        encodeWordList_length_le m ws fun u hu => hw u (List.mem_cons_of_mem _ hu)
      simp only [encodeWordList, pairWord_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Single step of bounded-list linear search (`acc = pairWord rem res`, `u = pairWord x a`). -/
def listSearchStep (ok : Word → Word → Bool) (ans : Word → Word → Word)
    (_ : Bool) (acc u : Word) : Word :=
  let x := fstWord u
  let rem := fstWord acc
  let res := sndWord acc
  if res.isEmpty then
    if rem.isEmpty then acc
    else
      let hd := fstWord rem
      let tl := sndWord rem
      if ok x hd then pairWord tl (tagRight (ans x hd)) else pairWord tl []
  else acc

/-- Scans an `encodeWordList`-encoded list `a` for the first entry `w` satisfying `ok x w`, returning `tagRight (ans x w)` (or `[]` if none matches). -/
def listSearchRaw (ok : Word → Word → Bool) (ans : Word → Word → Word) (a x : Word) : Word :=
  sndWord (a.foldl (fun acc b => listSearchStep ok ans b acc (pairWord x a)) (pairWord a []))

private theorem listSearchStep_foldl_done (ok : Word → Word → Bool) (ans : Word → Word → Word)
    (u : Word) : ∀ (xs : List Bool) (rem res : Word), res.isEmpty = false →
    xs.foldl (fun acc b => listSearchStep ok ans b acc u) (pairWord rem res) = pairWord rem res
  | [], _, _, _ => rfl
  | b :: xs, rem, res, hne => by
      have hstep : listSearchStep ok ans b (pairWord rem res) u = pairWord rem res := by
        simp only [listSearchStep, fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]
      simpa only [List.foldl_cons, hstep] using listSearchStep_foldl_done ok ans u xs rem res hne

private theorem listSearchRaw_foldl_spec (ok : Word → Word → Bool) (ans : Word → Word → Word)
    (x a : Word) :
    ∀ (ws : List Word) (xs : List Bool),
      (encodeWordList ws).length ≤ xs.length →
      sndWord (xs.foldl (fun acc b => listSearchStep ok ans b acc (pairWord x a))
          (pairWord (encodeWordList ws) [])) =
        match ws.find? (ok x) with
        | none => []
        | some w => tagRight (ans x w)
  | [], xs, _ => by
      induction xs with
      | nil => simp [encodeWordList]
      | cons b bs ih =>
          have hstep : listSearchStep ok ans b (pairWord (encodeWordList []) []) (pairWord x a) =
              pairWord (encodeWordList []) [] := by
            simp [listSearchStep, encodeWordList]
          simpa [List.foldl_cons, hstep] using ih (Nat.zero_le _)
  | w :: ws, xs, hlen => by
      cases xs with
      | nil =>
          simp only [encodeWordList, pairWord_length, List.length_nil] at hlen
          omega
      | cons b bs =>
          simp only [List.foldl_cons]
          by_cases hok : ok x w = true
          · have hstep : listSearchStep ok ans b (pairWord (encodeWordList (w :: ws)) []) (pairWord x a) =
                pairWord (encodeWordList ws) (tagRight (ans x w)) := by
              have hne : (pairWord w (encodeWordList ws)).isEmpty = false :=
                pairWord_isEmpty_false w (encodeWordList ws)
              simp only [listSearchStep, encodeWordList, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_nil, ↓reduceIte, hne, Bool.false_eq_true, hok]
            rw [hstep, listSearchStep_foldl_done ok ans _ bs _ _ rfl, sndWord_pairWord]
            simp [List.find?_cons, hok]
          · have hokf : ok x w = false := Bool.eq_false_iff.mpr hok
            have hstep : listSearchStep ok ans b (pairWord (encodeWordList (w :: ws)) []) (pairWord x a) =
                pairWord (encodeWordList ws) [] := by
              have hne : (pairWord w (encodeWordList ws)).isEmpty = false :=
                pairWord_isEmpty_false w (encodeWordList ws)
              simp only [listSearchStep, encodeWordList, fstWord_pairWord, sndWord_pairWord,
                List.isEmpty_nil, ↓reduceIte, hne, Bool.false_eq_true, hokf]
            rw [hstep]
            have hlen' : (encodeWordList ws).length ≤ bs.length := by
              simp only [encodeWordList, pairWord_length, List.length_cons] at hlen
              omega
            simpa [List.find?_cons, hokf] using listSearchRaw_foldl_spec ok ans x a ws bs hlen'

/-- Functional specification of `listSearchRaw`: taking `.tail` yields `ans x w` for the first `w ∈ ws` with `ok x w = true`, or `[]` if `ws.find? (ok x) = none`. -/
theorem listSearchRaw_spec (ok : Word → Word → Bool) (ans : Word → Word → Word)
    (x : Word) (ws : List Word) :
    (listSearchRaw ok ans (encodeWordList ws) x).tail =
      match ws.find? (ok x) with
      | none => []
      | some w => ans x w := by
  have h := listSearchRaw_foldl_spec ok ans x (encodeWordList ws) ws (encodeWordList ws) (Nat.le_refl _)
  dsimp only [listSearchRaw]
  rw [h]
  cases ws.find? (ok x) <;> rfl

/-- `listSearchRaw ok ans` is in `PolyTimeFn2` whenever `ok` is in `PolyTimeBoolFn2` and `ans` is in `PolyTimeFn2`. -/
theorem polyTimeFn_listSearch {ok : Word → Word → Bool} {ans : Word → Word → Word}
    (hok : PolyTimeBoolFn2 ok) (hans : PolyTimeFn2 ans) :
    PolyTimeFn2 (listSearchRaw ok ans) := by
  rcases hans with ⟨wans⟩
  have hans' : PolyTimeFn2 ans := ⟨wans⟩
  have hstep_pt : PolyTimeFn (fun p =>
      listSearchStep ok ans ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc : PolyTimeFn (fun p => fstWord (sndWord p)) := polyTimeFn_fst_of polyTimeFn_snd
    have hu : PolyTimeFn (fun p => sndWord (sndWord p)) := polyTimeFn_snd_of polyTimeFn_snd
    have hx : PolyTimeFn (fun p => fstWord (sndWord (sndWord p))) := polyTimeFn_fst_of hu
    have hrem : PolyTimeFn (fun p => fstWord (fstWord (sndWord p))) := polyTimeFn_fst_of hacc
    have hres : PolyTimeFn (fun p => sndWord (fstWord (sndWord p))) := polyTimeFn_snd_of hacc
    have hhd : PolyTimeFn (fun p => fstWord (fstWord (fstWord (sndWord p)))) := polyTimeFn_fst_of hrem
    have htl : PolyTimeFn (fun p => sndWord (fstWord (fstWord (sndWord p)))) := polyTimeFn_snd_of hrem
    have hok2 : PolyTimeFn (fun p => [ok (fstWord (sndWord (sndWord p))) (fstWord (fstWord (fstWord (sndWord p))))]) :=
      polyTimeFn_comp2_bool hok hx hhd
    have hans2 : PolyTimeFn (fun p => ans (fstWord (sndWord (sndWord p))) (fstWord (fstWord (fstWord (sndWord p))))) :=
      polyTimeFn_comp2 hans' hx hhd
    have hthen : PolyTimeFn (fun p =>
        pairWord (sndWord (fstWord (fstWord (sndWord p))))
          (tagRight (ans (fstWord (sndWord (sndWord p))) (fstWord (fstWord (fstWord (sndWord p))))))) :=
      polyTimeFn_pair htl (polyTimeFn_tagRight_of hans2)
    have helse : PolyTimeFn (fun p => pairWord (sndWord (fstWord (fstWord (sndWord p)))) []) :=
      polyTimeFn_pair htl (polyTimeFn_const [])
    have hinner := polyTimeFn_iteBool hok2 hthen helse
    have hrem_branch := polyTimeFn_iteBool (polyTimeFn_isNil_of hrem) hacc hinner
    exact polyTimeFn_iteBool (polyTimeFn_isNil_of hres) hrem_branch hacc
  let cB := 2 + wans.coeff * 3 ^ wans.deg + 2
  let kB := max wans.deg 1
  let Inv : Word → Word → Prop := fun u acc =>
    isPairWord acc = true ∧ (fstWord acc).length ≤ (sndWord u).length ∧
      (sndWord acc = [] ∨ ∃ hd : Word, hd.length ≤ (sndWord u).length ∧
        sndWord acc = tagRight (ans (fstWord u) hd))
  have hfold : PolyTimeFn (fun u =>
      (sndWord u).foldl (fun acc b => listSearchStep ok ans b acc u) (pairWord (sndWord u) [])) := by
    refine polyTimeFn_loopBits_bounded polyTimeFn_snd (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const []))
      hstep_pt Inv cB kB ?_ ?_
    · intro u
      exact ⟨isPairWord_pairWord _ _, fstWord_pairWord _ _ ▸ Nat.le_refl _, Or.inl (sndWord_pairWord _ _)⟩
    · intro u b acc ⟨hp, hrem_le, hres⟩
      constructor
      · have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by
          simpa only [isPairWord, beq_iff_eq] using hp
        have hlen_acc : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
          conv_lhs => rw [← hp_eq]
          exact pairWord_length _ _
        have hlen_res : (sndWord acc).length ≤ wans.coeff * 3 ^ wans.deg * (u.length + 1) ^ wans.deg + 1 := by
          rcases hres with hnil | ⟨hd, hhd_le, htag⟩
          · rw [hnil, List.length_nil]; exact Nat.zero_le _
          · have hx_le := fstWord_length_le u
            have hwlen := wans.len_le (pairWord (fstWord u) hd)
            simp only [fstWord_pairWord, sndWord_pairWord] at hwlen
            have hpair_le : (pairWord (fstWord u) hd).length + 1 ≤ 3 * (u.length + 1) := by
              rw [pairWord_length]; clear * - hx_le hhd_le; have := sndWord_length_le u; omega
            have hpow1 : ((pairWord (fstWord u) hd).length + 1) ^ wans.deg ≤
                3 ^ wans.deg * (u.length + 1) ^ wans.deg :=
              (Nat.pow_le_pow_left hpair_le _).trans_eq (Nat.mul_pow _ _ _)
            have hans_le : (ans (fstWord u) hd).length ≤ wans.coeff * 3 ^ wans.deg * (u.length + 1) ^ wans.deg :=
              hwlen.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left wans.coeff hpow1)
            rw [htag, tagRight, List.length_cons]; clear * - hans_le; omega
        have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _
        have hn_kB : (u.length + 1) ^ wans.deg ≤ (u.length + 1) ^ kB :=
          Nat.pow_le_pow_right hu1 (le_max_left _ _)
        have hu_kB : (sndWord u).length ≤ (u.length + 1) ^ kB :=
          ((sndWord_length_le u).trans (Nat.le_succ _)).trans
            ((Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right hu1 (le_max_right wans.deg 1)))
        have h1_kB : 1 ≤ (u.length + 1) ^ kB := nat_pow_pos hu1 kB
        have h1 := Nat.mul_le_mul_left 2 (hrem_le.trans hu_kB)
        have h2 := Nat.mul_le_mul_left (wans.coeff * 3 ^ wans.deg) hn_kB
        have htot : 2 * (fstWord acc).length + (sndWord acc).length + 1 ≤
            (2 + wans.coeff * 3 ^ wans.deg + 2) * (u.length + 1) ^ kB := by
          simp only [Nat.add_mul]; clear * - h1 h2 hlen_res h1_kB; omega
        exact hlen_acc ▸ htot
      · dsimp only [listSearchStep]
        by_cases hempty : (sndWord acc).isEmpty = true
        · simp only [hempty, ↓reduceIte]
          by_cases hrem : (fstWord acc).isEmpty = true
          · simp only [hrem, ↓reduceIte]; exact ⟨hp, hrem_le, hres⟩
          · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
            have htl_le := (sndWord_length_le _).trans hrem_le
            have hhd_le := (fstWord_length_le _).trans hrem_le
            by_cases hokb : ok (fstWord u) (fstWord (fstWord acc)) = true
            · simp only [hokb, ↓reduceIte]
              exact ⟨isPairWord_pairWord _ _, fstWord_pairWord _ _ ▸ htl_le,
                Or.inr ⟨fstWord (fstWord acc), hhd_le, sndWord_pairWord _ _⟩⟩
            · simp only [hokb, Bool.false_eq_true, ↓reduceIte]
              exact ⟨isPairWord_pairWord _ _, fstWord_pairWord _ _ ▸ htl_le,
                Or.inl (sndWord_pairWord _ _)⟩
        · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hp, hrem_le, hres⟩
  have hcomp := polyTimeFn_comp (polyTimeFn_snd_of hfold) (polyTimeFn_pair polyTimeFn_snd polyTimeFn_fst)
  refine hcomp.of_eq fun u => ?_
  simp only [listSearchRaw, fstWord_pairWord, sndWord_pairWord]

/-! ### Part 4.2: Constructive Zero-Choice Matrix-Halving Cover (`matrix_halving_cover`) -/

private theorem nat_log2_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
      intro hab
      by_cases hb : b < 2
      · have ha : a < 2 := by omega
        have ha' : ¬(2 ≤ a) := by omega
        have hb' : ¬(2 ≤ b) := by omega
        rw [Nat.log2_def a, Nat.log2_def b]
        simp [ha, hb, ha', hb']
      · have hb2 : 2 ≤ b := by omega
        by_cases ha : a < 2
        · have ha' : ¬(2 ≤ a) := by omega
          rw [Nat.log2_def a]
          simp [ha, ha']
        · have ha2 : 2 ≤ a := by omega
          have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab
          have hlt : b / 2 < b := Nat.div_lt_self (by omega) (by omega)
          have hih := ih (b / 2) hlt hdiv
          have hlog_a : Nat.log2 a = Nat.log2 (a / 2) + 1 := by
            conv_lhs => rw [Nat.log2_def a]
            simp [ha, ha2]
          have hlog_b : Nat.log2 b = Nat.log2 (b / 2) + 1 := by
            conv_lhs => rw [Nat.log2_def b]
            simp [hb, hb2]
          omega

private theorem nat_log2_halve {m n : Nat} (_hm : 1 ≤ m) (hn : 2 ≤ n) (hle : m ≤ n / 2) :
    Nat.log2 m + 1 ≤ Nat.log2 n := by
  have hn' : ¬(n < 2) := by omega
  have hlog_n : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
    conv_lhs => rw [Nat.log2_def n]
    simp [hn, hn']
  have := nat_log2_mono hle
  omega

private theorem countP_not_add_countP {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP (fun x => !p x) + l.countP p = l.length
  | [] => rfl
  | x :: l => by
      have ih := countP_not_add_countP p l
      cases hp : p x <;> simp [List.countP_cons, hp] <;> omega

private theorem length_filter_not_add_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x)).length + l.countP p = l.length := by
  rw [← List.countP_eq_length_filter]
  exact countP_not_add_countP p l

private theorem sum_countP_comm {α γ : Type} (f : α → γ → Bool) :
    ∀ (xs : List α) (cs : List γ),
      (xs.map (fun x => cs.countP (fun c => f x c))).sum =
        (cs.map (fun c => xs.countP (fun x => f x c))).sum
  | [], cs => by
      induction cs with
      | nil => rfl
      | cons c cs ih => simp [List.countP_nil, ih]
  | x :: xs, cs => by
      have ih := sum_countP_comm f xs cs
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction cs with
      | nil => simp [List.countP_nil]
      | cons c cs ihc =>
          simp only [List.countP_cons, List.map_cons, List.sum_cons] at ihc ⊢
          cases h : f x c <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem sum_map_le_mul {α : Type} (g : α → Nat) (m : Nat) :
    ∀ l : List α, (∀ a ∈ l, g a ≤ m) → (l.map g).sum ≤ l.length * m
  | [], _ => Nat.zero_le _
  | a :: l, h => by
      have ha : g a ≤ m := h a (List.mem_cons_self ..)
      have hl : (l.map g).sum ≤ l.length * m := sum_map_le_mul g m l fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

private theorem exists_mem_gt_of_mul_lt_sum {α : Type} (g : α → Nat) (m : Nat)
    (l : List α) (hne : l ≠ []) (hlt : l.length * m < (l.map g).sum) :
    ∃ a ∈ l, m < g a := by
  match l with
  | [] => exact absurd rfl hne
  | a :: l' =>
      by_cases ha : m < g a
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · have hle : g a ≤ m := by omega
        by_cases hl' : l' = []
        · subst hl'
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlt
          omega
        · have hlt' : l'.length * m < (l'.map g).sum := by
            simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons] at hlt
            omega
          obtain ⟨b, hb, hbg⟩ := exists_mem_gt_of_mul_lt_sum g m l' hl' hlt'
          exact ⟨b, List.mem_cons_of_mem _ hb, hbg⟩

private theorem find?_exists_of_exists {α : Type} (p : α → Bool) :
    ∀ l : List α, (∃ a ∈ l, p a = true) → ∃ a, l.find? p = some a ∧ a ∈ l ∧ p a = true
  | [], ⟨_, h, _⟩ => by cases h
  | x :: l, h => by
      cases hx : p x with
      | true => exact ⟨x, by simp [List.find?_cons, hx], List.mem_cons_self .., hx⟩
      | false =>
          have h' : ∃ a ∈ l, p a = true := by
            rcases h with ⟨a, ha, hpa⟩
            rcases List.mem_cons.mp ha with rfl | hal
            · simp [hx] at hpa
            · exact ⟨a, hal, hpa⟩
          obtain ⟨a, hfind, hal, hpa⟩ := find?_exists_of_exists p l h'
          exact ⟨a, by simp [List.find?_cons, hx, hfind], List.mem_cons_of_mem _ hal, hpa⟩

private theorem matrix_halving_rec {α γ : Type} (ok : α → γ → Bool) :
    ∀ (N : Nat) (xs : List α) (cs : List γ), xs.length + cs.length ≤ N →
      (∃ cs' : List γ, (∀ c ∈ cs', c ∈ cs) ∧
          cs'.length ≤ (if xs = [] then 0 else Nat.log2 xs.length + 1) ∧
          ∀ x ∈ xs, ∃ c ∈ cs', ok x c = true) ∨
        (∃ zs : List α, (∀ z ∈ zs, z ∈ xs) ∧
          zs.length ≤ (if cs = [] then 0 else Nat.log2 cs.length + 1) ∧
          ∀ c ∈ cs, ∃ z ∈ zs, ok z c = false) := by
  intro N
  induction N with
  | zero =>
      intro xs cs hsum
      have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      left
      exact ⟨[], fun _ h => by simp at h, by simp [hx0], fun x hx => by subst hx0; simp at hx⟩
  | succ N ih =>
      intro xs cs hsum
      by_cases hxs : xs = []
      · left
        exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp only [hxs, ↓reduceIte, List.length_nil, Nat.zero_le], fun x hx => by subst hxs; cases hx⟩
      · by_cases hcs : cs = []
        · right
          exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp only [hcs, ↓reduceIte, List.length_nil, Nat.zero_le], fun c hc => by subst hcs; cases hc⟩
        · have hxs_pos : 1 ≤ xs.length := List.length_pos_iff.mpr hxs
          have hcs_pos : 1 ≤ cs.length := List.length_pos_iff.mpr hcs
          by_cases hcov : ∃ c ∈ cs, xs.length ≤ 2 * xs.countP (fun x => ok x c)
          · obtain ⟨c₀, hc₀, hhalf⟩ := hcov
            let xs' := xs.filter (fun x => !ok x c₀)
            have hxs'_eq : xs'.length + xs.countP (fun x => ok x c₀) = xs.length :=
              length_filter_not_add_countP (fun x => ok x c₀) xs
            have hcnt_pos : 1 ≤ xs.countP (fun x => ok x c₀) := by omega
            have hxs'_lt : xs'.length < xs.length := by omega
            have hxs'_half : xs'.length ≤ xs.length / 2 := by omega
            have hsub_sum : xs'.length + cs.length ≤ N := by omega
            rcases ih xs' cs hsub_sum with ⟨cs', hcs'_sub, hcs'_len, hcs'_cov⟩ | ⟨zs, hzs_sub, hzs_len, hzs_ref⟩
            · left
              refine ⟨c₀ :: cs', fun c hc => ?_, ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp hc with rfl | hc'
                · exact hc₀
                · exact hcs'_sub c hc'
              · simp only [hxs, ↓reduceIte, List.length_cons]
                by_cases hxs'0 : xs' = []
                · simp only [hxs'0, ↓reduceIte] at hcs'_len
                  omega
                · simp only [hxs'0, ↓reduceIte] at hcs'_len
                  have hxs'_pos : 1 ≤ xs'.length := List.length_pos_iff.mpr hxs'0
                  have hxs2 : 2 ≤ xs.length := by omega
                  have hlog := nat_log2_halve hxs'_pos hxs2 hxs'_half
                  omega
              · by_cases hokx : ok x c₀ = true
                · exact ⟨c₀, List.mem_cons_self .., hokx⟩
                · have hmem' : x ∈ xs' := List.mem_filter.mpr ⟨hx, by rw [Bool.eq_false_of_not_eq_true hokx]; rfl⟩
                  obtain ⟨c, hc, hokc⟩ := hcs'_cov x hmem'
                  exact ⟨c, List.mem_cons_of_mem _ hc, hokc⟩
            · right
              exact ⟨zs, fun z hz => (List.mem_filter.mp (hzs_sub z hz)).1, hzs_len, hzs_ref⟩
          · have hlt_all : ∀ c ∈ cs, 2 * xs.countP (fun x => ok x c) < xs.length := by
              intro c hc
              by_contra hge
              exact hcov ⟨c, hc, by omega⟩
            have hnot_all : ∀ c ∈ cs, xs.length + 1 ≤ 2 * xs.countP (fun x => !ok x c) := by
              intro c hc
              have h1 := countP_not_add_countP (fun x => ok x c) xs
              have h2 := hlt_all c hc
              omega
            have hsum_c : cs.length * (xs.length + 1) ≤
                2 * (cs.map (fun c => xs.countP (fun x => !ok x c))).sum := by
              clear ih hcov hlt_all hsum hcs_pos
              induction cs with
              | nil => exact absurd rfl hcs
              | cons c cs_tl ihc =>
                  have hc1 := hnot_all c (List.mem_cons_self ..)
                  by_cases htl : cs_tl = []
                  · subst htl
                    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul,
                      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
                    omega
                  · have iht := ihc htl (fun d hd => hnot_all d (List.mem_cons_of_mem _ hd))
                    simp only [List.length_cons, List.map_cons, List.sum_cons]
                    rw [Nat.add_mul, Nat.one_mul]
                    omega
            have hcomm := sum_countP_comm (fun x c => !ok x c) xs cs
            have hsum_x : cs.length * xs.length < 2 * (xs.map (fun x => cs.countP (fun c => !ok x c))).sum := by
              rw [← hcomm] at hsum_c
              have : cs.length * xs.length < cs.length * (xs.length + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
              omega
            have hmul_lt : xs.length * cs.length < (xs.map (fun x => 2 * cs.countP (fun c => !ok x c))).sum := by
              have hmap2 : (xs.map (fun x => 2 * cs.countP (fun c => !ok x c))).sum =
                  2 * (xs.map (fun x => cs.countP (fun c => !ok x c))).sum := by
                clear ih hcov hlt_all hnot_all hsum_c hcomm hsum_x hsum hxs hxs_pos
                induction xs with
                | nil => rfl
                | cons x xs_tl ihx =>
                    simp only [List.map_cons, List.sum_cons, ihx, Nat.mul_add]
              rw [hmap2, Nat.mul_comm xs.length cs.length]
              exact hsum_x
            obtain ⟨z₀, hz₀, hbad_gt⟩ :=
              exists_mem_gt_of_mul_lt_sum (fun x => 2 * cs.countP (fun c => !ok x c)) cs.length xs hxs hmul_lt
            let cs' := cs.filter (fun c => ok z₀ c)
            have hcs'_eq : cs.countP (fun c => !ok z₀ c) + cs'.length = cs.length := by
              simpa only [cs', ← List.countP_eq_length_filter] using
                countP_not_add_countP (fun c => ok z₀ c) cs
            have hbad_pos : 1 ≤ cs.countP (fun c => !ok z₀ c) := by omega
            have hcs'_lt : cs'.length < cs.length := by omega
            have hcs'_half : cs'.length ≤ cs.length / 2 := by omega
            have hsub_sum : xs.length + cs'.length ≤ N := by omega
            rcases ih xs cs' hsub_sum with ⟨cs_sub, hcs_sub, hcs_len, hcs_cov⟩ | ⟨zs, hzs_sub, hzs_len, hzs_ref⟩
            · left
              exact ⟨cs_sub, fun c hc => (List.mem_filter.mp (hcs_sub c hc)).1, hcs_len, hcs_cov⟩
            · right
              refine ⟨z₀ :: zs, fun z hz => ?_, ?_, fun c hc => ?_⟩
              · rcases List.mem_cons.mp hz with rfl | hz'
                · exact hz₀
                · exact hzs_sub z hz'
              · simp only [hcs, ↓reduceIte, List.length_cons]
                by_cases hcs'0 : cs' = []
                · simp only [hcs'0, ↓reduceIte] at hzs_len
                  omega
                · simp only [hcs'0, ↓reduceIte] at hzs_len
                  have hcs'_pos : 1 ≤ cs'.length := List.length_pos_iff.mpr hcs'0
                  have hcs2 : 2 ≤ cs.length := by omega
                  have hlog := nat_log2_halve hcs'_pos hcs2 hcs'_half
                  omega
              · by_cases hokc : ok z₀ c = false
                · exact ⟨z₀, List.mem_cons_self .., hokc⟩
                · have hokt : ok z₀ c = true := Bool.eq_true_of_not_eq_false hokc
                  have hmem' : c ∈ cs' := List.mem_filter.mpr ⟨hc, hokt⟩
                  obtain ⟨z, hz, hokz⟩ := hzs_ref c hmem'
                  exact ⟨z, List.mem_cons_of_mem _ hz, hokz⟩

/-- **Constructive Zero-Choice Matrix-Halving Cover (`matrix_halving_cover`):**
For any finite instance list `xs`, finite solver list `cs`, and decidable check `ok : α → γ → Bool`,
either `≤ log₂ |xs| + 1` solvers from `cs` cover ALL `x ∈ xs`, or `≤ log₂ |cs| + 1` instances
from `xs` refute ALL `c ∈ cs` (explicit recursive halving witness). -/
theorem matrix_halving_cover {α γ : Type} (ok : α → γ → Bool)
    (xs : List α) (cs : List γ) :
    (∃ cs' : List γ, (∀ c ∈ cs', c ∈ cs) ∧
        cs'.length ≤ (if xs = [] then 0 else Nat.log2 xs.length + 1) ∧
        ∀ x ∈ xs, ∃ c ∈ cs', ok x c = true) ∨
      (∃ zs : List α, (∀ z ∈ zs, z ∈ xs) ∧
        zs.length ≤ (if cs = [] then 0 else Nat.log2 cs.length + 1) ∧
        ∀ c ∈ cs, ∃ z ∈ zs, ok z c = false) :=
  matrix_halving_rec ok (xs.length + cs.length) xs cs (le_refl _)

/-! ### Part 4.3: `FP/poly`, Constructive Window Dichotomy & `(FP/poly)_{io}` Dichotomy -/

/-- Non-uniform polynomial-advice solver predicate (`FP/poly = FP/advice`). -/
def PolyAdviceSolver (S : SearchProblem) (M : Word → Word → Word) (c k : Nat) : Prop :=
  PolyTimeFn2 M ∧ ∀ n : Nat, ∃ a : Word, a.length ≤ c * (n + 1) ^ k ∧
    ∀ x : Word, x.length = n → S.rel x (M a x)

/-- `InFPPoly S`: `S ∈ FP/poly` via a fixed polynomial-time interpreter and polynomial-size advice. -/
def InFPPoly (S : SearchProblem) : Prop :=
  ∃ (M : Word → Word → Word) (c k : Nat), PolyAdviceSolver S M c k

/-- `InFPPolyIO S`: `S ∈ (FP/poly)_{io}` (infinitely many input lengths solved by fixed poly-advice). -/
def InFPPolyIO (S : SearchProblem) : Prop :=
  ∃ (M : Word → Word → Word) (c k : Nat), PolyTimeFn2 M ∧
    ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ ∃ a : Word, a.length ≤ c * (n + 1) ^ k ∧
      ∀ x : Word, x.length = n → S.rel x (M a x)

/-- `InFPPolyAE S`: `S ∈ (FP/poly)_{ae}` (almost every input length solved by fixed poly-advice). -/
def InFPPolyAE (S : SearchProblem) : Prop :=
  ∃ (M : Word → Word → Word) (c k n₀ : Nat), PolyTimeFn2 M ∧
    ∀ n : Nat, n₀ ≤ n → ∃ a : Word, a.length ≤ c * (n + 1) ^ k ∧
      ∀ x : Word, x.length = n → S.rel x (M a x)

/-- Every uniform `FP` search problem lies in `InFPPoly` (with empty advice). -/
theorem inFP_implies_inFPPoly {S : SearchProblem} (h : InFP S) : InFPPoly S := by
  rcases h with ⟨f, hf, hsol⟩
  refine ⟨fun _ x => f x, 0, 0, polyTimeFn_comp hf polyTimeFn_snd, fun n =>
    ⟨[], by simp, fun x _ => hsol x⟩⟩

/-- `InFPPoly` implies `InFPPolyAE` (almost-everywhere advice starting at `n₀ = 0`). -/
theorem inFPPoly_implies_inFPPolyAE {S : SearchProblem} (h : InFPPoly S) : InFPPolyAE S := by
  rcases h with ⟨M, c, k, hM, hall⟩
  exact ⟨M, c, k, 0, hM, fun n _ => hall n⟩

/-- `InFPPolyAE` implies `InFPPolyIO` (infinitely-often advice). -/
theorem inFPPolyAE_implies_inFPPolyIO {S : SearchProblem} (h : InFPPolyAE S) : InFPPolyIO S := by
  rcases h with ⟨M, c, k, n₀, hM, hae⟩
  exact ⟨M, c, k, hM, fun m => ⟨max m n₀, le_max_left _ _, hae _ (le_max_right _ _)⟩⟩

private theorem exists_finite_advice_list (S : SearchProblem) (M : Word → Word → Word) (c k : Nat)
    (hall : ∀ l : Nat, ∃ a : Word, a.length ≤ c * (l + 1) ^ k ∧
      ∀ x : Word, x.length = l → S.rel x (M a x)) :
    ∀ m : Nat, ∃ entries : List Word, entries.length = m ∧
      (∀ e ∈ entries, e.length ≤ 2 * m + c * (m + 1) ^ k + 1) ∧
      (∀ e ∈ entries, ∀ y : Word, y.length = (fstWord e).length → S.rel y (M (sndWord e) y)) ∧
      (∀ l : Nat, l < m → ∃ e ∈ entries, (fstWord e).length = l) := by
  intro m
  induction m with
  | zero =>
      exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h), fun _ hl => by omega⟩
  | succ m ih =>
      obtain ⟨entries, hlen, hbound, hok, hcov⟩ := ih
      obtain ⟨a, ha_len, ha_sol⟩ := hall m
      let entry := pairWord (List.replicate m false) a
      refine ⟨entry :: entries, by simp only [List.length_cons, hlen], fun e he => ?_, fun e he y hy => ?_, fun l hl => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · have hm_pow : (m + 1) ^ k ≤ (m + 1 + 1) ^ k := Nat.pow_le_pow_left (by omega) k
          have : c * (m + 1) ^ k ≤ c * (m + 1 + 1) ^ k := Nat.mul_le_mul_left c hm_pow
          simp only [entry, pairWord_length, List.length_replicate]; omega
        · have he_b := hbound e he'
          have hm_pow : (m + 1) ^ k ≤ (m + 1 + 1) ^ k := Nat.pow_le_pow_left (by omega) k
          have : c * (m + 1) ^ k ≤ c * (m + 1 + 1) ^ k := Nat.mul_le_mul_left c hm_pow
          omega
      · rcases List.mem_cons.mp he with rfl | he'
        · simp only [entry, fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hy ⊢
          exact ha_sol y hy
        · exact hok e he' y hy
      · by_cases hlm : l < m
        · obtain ⟨e, he, hfst⟩ := hcov l hlm
          exact ⟨e, List.mem_cons_of_mem _ he, hfst⟩
        · have rfl_lm : l = m := by omega
          subst rfl_lm
          exact ⟨entry, List.mem_cons_self .., by simp only [entry, fstWord_pairWord, List.length_replicate]⟩

/-- `InFPPoly` is closed downward under uniform polynomial-time reductions `PolyReduces`. -/
theorem inFPPoly_closed_downward {R S : SearchProblem}
    (hRS : PolyReduces R S) (hS : InFPPoly S) : InFPPoly R := by
  rcases hRS with ⟨f, g, hf, hg, hred⟩
  rcases hS with ⟨M, c, k, hM, hall⟩
  rcases hf with ⟨wf⟩
  have hf' : PolyTimeFn f := ⟨wf⟩
  let okLen : Word → Word → Bool := fun x entry => (fstWord entry).length == (f x).length
  let ansEntry : Word → Word → Word := fun x entry => g x (M (sndWord entry) (f x))
  have hok_pt : PolyTimeBoolFn2 okLen := by
    have hl : PolyTimeFn (fun u => SATCertificate.unary (fstWord (sndWord u)).length) :=
      polyTimeFn_comp polyTimeFn_unary (polyTimeFn_fst_of polyTimeFn_snd)
    have hr : PolyTimeFn (fun u => SATCertificate.unary (f (fstWord u)).length) :=
      polyTimeFn_comp polyTimeFn_unary (polyTimeFn_comp hf' polyTimeFn_fst)
    have heq := polyTimeFn_eq hl hr
    refine heq.of_eq fun u => ?_
    have hb : (SATCertificate.unary (fstWord (sndWord u)).length ==
        SATCertificate.unary (f (fstWord u)).length) =
        ((fstWord (sndWord u)).length == (f (fstWord u)).length) := by
      by_cases h : (fstWord (sndWord u)).length = (f (fstWord u)).length
      · rw [h, beq_self_eq_true, beq_self_eq_true]
      · rw [beq_false_of_ne h, beq_false_of_ne (fun he => h (Nat.succ.inj (by simpa only [SATCertificate.unary_length] using congrArg List.length he)))]
    simpa only [okLen] using congrArg (fun b => [b]) hb
  have hans_pt : PolyTimeFn2 ansEntry := by
    have hf_fst : PolyTimeFn (fun u => f (fstWord u)) := polyTimeFn_comp hf' polyTimeFn_fst
    have hM_arg : PolyTimeFn (fun u => M (sndWord (sndWord u)) (f (fstWord u))) :=
      polyTimeFn_comp2 hM (polyTimeFn_snd_of polyTimeFn_snd) hf_fst
    exact (polyTimeFn_comp2 hg polyTimeFn_fst hM_arg).of_eq fun _ => rfl
  have hsearch := polyTimeFn_listSearch hok_pt hans_pt
  let M_R : Word → Word → Word := fun a x => (listSearchRaw okLen ansEntry a x).tail
  have hM_R : PolyTimeFn2 M_R := polyTimeFn_tailW_of hsearch
  let Bfn (n : Nat) := wf.coeff * (n + 1) ^ wf.deg
  let k' := max wf.deg 1
  let k_adv := k' * (k + 1) + k'
  let C_adv := (wf.coeff + 1) * (4 * (wf.coeff + 1) + 2 * c * (wf.coeff + 2) ^ k + 6)
  refine ⟨M_R, C_adv, k_adv, hM_R, fun n => ?_⟩
  obtain ⟨entries, hent_len, hent_bound, hent_ok, hent_cov⟩ :=
    exists_finite_advice_list S M c k hall (Bfn n + 1)
  refine ⟨encodeWordList entries, ?_, fun x hx => ?_⟩
  · have hlist_len := encodeWordList_length_le (2 * (Bfn n + 1) + c * (Bfn n + 2) ^ k + 1) entries hent_bound
    have hn1 : 1 ≤ n + 1 := by omega
    have hn_deg : (n + 1) ^ wf.deg ≤ (n + 1) ^ k' :=
      Nat.pow_le_pow_right hn1 (le_max_left _ _)
    have hB_le : Bfn n + 1 ≤ (wf.coeff + 1) * (n + 1) ^ k' := by
      have hp := nat_pow_pos hn1 k'
      have : wf.coeff * (n + 1) ^ wf.deg ≤ wf.coeff * (n + 1) ^ k' :=
        Nat.mul_le_mul_left _ hn_deg
      simp only [Bfn, Nat.add_mul, Nat.one_mul]; clear * - hp this; omega
    have hB2_le : Bfn n + 2 ≤ (wf.coeff + 2) * (n + 1) ^ k' := by
      have hp := nat_pow_pos hn1 k'
      have : wf.coeff * (n + 1) ^ wf.deg ≤ wf.coeff * (n + 1) ^ k' :=
        Nat.mul_le_mul_left _ hn_deg
      simp only [Bfn, Nat.add_mul]; clear * - hp this; omega
    have hpow_B2 : (Bfn n + 2) ^ k ≤ (wf.coeff + 2) ^ k * (n + 1) ^ (k' * k) := by
      calc (Bfn n + 2) ^ k ≤ ((wf.coeff + 2) * (n + 1) ^ k') ^ k := Nat.pow_le_pow_left hB2_le _
        _ = (wf.coeff + 2) ^ k * ((n + 1) ^ k') ^ k := Nat.mul_pow _ _ _
        _ = (wf.coeff + 2) ^ k * (n + 1) ^ (k' * k) := by rw [← Nat.pow_mul]
    have hpow_kk : (n + 1) ^ (k' * k) ≤ (n + 1) ^ (k' * (k + 1)) :=
      Nat.pow_le_pow_right hn1 (Nat.mul_le_mul_left k' (by omega))
    have hpow_k1 : (n + 1) ^ k' ≤ (n + 1) ^ (k' * (k + 1)) :=
      Nat.pow_le_pow_right hn1 (Nat.le_mul_of_pos_right _ (by omega))
    have h1_kk : 1 ≤ (n + 1) ^ (k' * (k + 1)) := nat_pow_pos hn1 _
    have hitem : 2 * (2 * (Bfn n + 1) + c * (Bfn n + 2) ^ k + 1) + 1 ≤
        (4 * (wf.coeff + 1) + 2 * c * (wf.coeff + 2) ^ k + 6) * (n + 1) ^ (k' * (k + 1)) := by
      have h1 : 4 * (Bfn n + 1) ≤ (4 * (wf.coeff + 1)) * (n + 1) ^ (k' * (k + 1)) := by
        have := Nat.mul_le_mul_left 4 (le_trans hB_le (Nat.mul_le_mul_left _ hpow_k1))
        simpa [Nat.mul_assoc] using this
      have h2 : 2 * (c * (Bfn n + 2) ^ k) ≤ (2 * c * (wf.coeff + 2) ^ k) * (n + 1) ^ (k' * (k + 1)) := by
        have := Nat.mul_le_mul_left (2 * c) (le_trans hpow_B2 (Nat.mul_le_mul_left _ hpow_kk))
        simpa [Nat.mul_assoc] using this
      have hexp : 2 * (2 * (Bfn n + 1) + c * (Bfn n + 2) ^ k + 1) + 1 =
          4 * (Bfn n + 1) + 2 * (c * (Bfn n + 2) ^ k) + 3 := by omega
      rw [hexp]
      simp only [Nat.add_mul]; clear * - h1 h2 h1_kk; omega
    calc (encodeWordList entries).length
        ≤ entries.length * (2 * (2 * (Bfn n + 1) + c * (Bfn n + 2) ^ k + 1) + 1) := hlist_len
      _ ≤ ((wf.coeff + 1) * (n + 1) ^ k') *
            ((4 * (wf.coeff + 1) + 2 * c * (wf.coeff + 2) ^ k + 6) * (n + 1) ^ (k' * (k + 1))) := by
          rw [hent_len]
          exact Nat.mul_le_mul hB_le hitem
      _ = C_adv * ((n + 1) ^ k' * (n + 1) ^ (k' * (k + 1))) := by
          simp only [C_adv, Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ k')]
      _ = C_adv * (n + 1) ^ k_adv := by
          rw [← Nat.pow_add, show k' + k' * (k + 1) = k_adv by simp only [k_adv]; omega]
  · have hfx_le : (f x).length ≤ Bfn n := by
      simpa [Bfn, hx] using wf.len_le x
    obtain ⟨e, he, hfst_e⟩ := hent_cov (f x).length (by omega)
    obtain ⟨w, hfind, hw_mem, hok_w⟩ := find?_exists_of_exists (okLen x) entries ⟨e, he, by
      simp [okLen, hfst_e]⟩
    have hw_len : (f x).length = (fstWord w).length :=
      (beq_iff_eq.mp (by simpa only [okLen] using hok_w)).symm
    have hMR_eq : M_R (encodeWordList entries) x = ansEntry x w := by
      simp only [M_R, listSearchRaw_spec, hfind]
    rw [hMR_eq]
    exact hred x _ (hent_ok w hw_mem (f x) hw_len)

private theorem nat_log2_two_pow : ∀ n : Nat, Nat.log2 (2 ^ n) = n
  | 0 => rfl
  | n + 1 => by
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, Nat.log2_two_mul (Nat.ne_of_gt (nat_pow_pos (by omega : 1 ≤ 2) n)), nat_log2_two_pow n]

/-- Candidate solver evaluation on `(x, M)` matching `searchNegDeg d`. -/
def candSolveEval (d : Nat) (x M : Word) : Word :=
  if isWellFormedImplCand M then
    evalCodeBounded (sndWord M).length d (sndWord (fstWord M)) (pairWord x [])
  else []

/-- Universal candidate solver evaluation `candSolveEval d` is in `PolyTimeFn2` for every fixed degree `d`. -/
theorem polyTimeFn_candSolveEval (d : Nat) : PolyTimeFn2 (candSolveEval d) := by
  have hwf : PolyTimeFn (fun u => [isWellFormedImplCand (sndWord u)]) :=
    polyTimeFn_comp polyTimeFn_isWellFormedImplCand polyTimeFn_snd
  have hev : PolyTimeFn (fun u =>
      evalCodeBounded (sndWord (sndWord u)).length d
        (sndWord (fstWord (sndWord u))) (pairWord (fstWord u) [])) :=
    polyTimeFn_evalCodeBounded (polyTimeFn_snd_of (polyTimeFn_fst_of polyTimeFn_snd))
      (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_const [])) (polyTimeFn_snd_of polyTimeFn_snd) d
  exact polyTimeFn_iteBool hwf hev (polyTimeFn_const [])

/-- Predicate testing whether candidate `M` produces a valid `S`-witness on input `x` at degree `d`. -/
def univOkSolver (S : VerifiableSearchProblem) (d : Nat) (x M : Word) : Bool :=
  S.verify x (candSolveEval d x M)

/-- Universal advice-driven solver combiner: scans the candidate list `a` and outputs the first `S`-valid witness found by `candSolveEval d`. -/
def univCombiner (S : VerifiableSearchProblem) (d : Nat) (a x : Word) : Word :=
  (listSearchRaw (univOkSolver S d) (candSolveEval d) a x).tail

/-- Predicate testing whether instance `z` refutes candidate `M` on verifiable search problem `S` at degree `d`. -/
def univOkRefuter (S : VerifiableSearchProblem) (d : Nat) (M z : Word) : Bool :=
  !(S.verify z (candSolveEval d z M))

/-- Formats a refuting instance `z` as the refutation witness `pairWord z []`. -/
def univAnsRefuter (_ z : Word) : Word := pairWord z []

/-- Universal advice-driven refuter: for a well-formed candidate `M`, scans the instance list `a` for the first `z` on which `M` fails `S.verify`. -/
def univRefuter (S : VerifiableSearchProblem) (d : Nat) (a M : Word) : Word :=
  if isWellFormedImplCand M then
    (listSearchRaw (univOkRefuter S d) univAnsRefuter a M).tail
  else []

/-- `univCombiner S d` is in `PolyTimeFn2` for every verifiable search problem `S` and degree `d`. -/
theorem polyTimeFn_univCombiner (S : VerifiableSearchProblem) (d : Nat) :
    PolyTimeFn2 (univCombiner S d) := by
  have hcand := polyTimeFn_candSolveEval d
  have hok : PolyTimeBoolFn2 (univOkSolver S d) :=
    (polyTimeFn_comp2_bool S.verify_poly polyTimeFn_fst hcand).of_eq fun _ => rfl
  exact polyTimeFn_tailW_of (polyTimeFn_listSearch hok hcand)

/-- `univRefuter S d` is in `PolyTimeFn2` for every verifiable search problem `S` and degree `d`. -/
theorem polyTimeFn_univRefuter (S : VerifiableSearchProblem) (d : Nat) :
    PolyTimeFn2 (univRefuter S d) := by
  have hcand := polyTimeFn_candSolveEval d
  have hcand_rev : PolyTimeFn (fun u => candSolveEval d (sndWord u) (fstWord u)) :=
    polyTimeFn_comp2 hcand polyTimeFn_snd polyTimeFn_fst
  have hver_rev : PolyTimeFn (fun u => [S.verify (sndWord u) (candSolveEval d (sndWord u) (fstWord u))]) :=
    polyTimeFn_comp2_bool S.verify_poly polyTimeFn_snd hcand_rev
  have hok : PolyTimeBoolFn2 (univOkRefuter S d) := by
    have hb := polyTimeFn_iteBool hver_rev (polyTimeFn_const [false]) (polyTimeFn_const [true])
    refine hb.of_eq fun u => ?_
    cases h : S.verify (sndWord u) (candSolveEval d (sndWord u) (fstWord u)) <;>
      simp [univOkRefuter, h]
  have hans : PolyTimeFn2 univAnsRefuter :=
    polyTimeFn_pair polyTimeFn_snd (polyTimeFn_const [])
  have hsearch := polyTimeFn_tailW_of (polyTimeFn_listSearch hok hans)
  have hwf : PolyTimeFn (fun u => [isWellFormedImplCand (sndWord u)]) :=
    polyTimeFn_comp polyTimeFn_isWellFormedImplCand polyTimeFn_snd
  exact polyTimeFn_iteBool hwf hsearch (polyTimeFn_const [])

/-- **Constructive Zero-Choice Finite-Window Search/Refute Dichotomy
(`constructive_search_or_refute_window_dichotomy`):**
For every `S : VerifiableSearchProblem`, degree `d : Nat`, and slice length `n : Nat`,
either `O(n²)` advice solves `S` on ALL length-`n` inputs via `univCombiner S d`,
or `O(n²)` advice solves `Refute_d(S)` (`searchNegDeg d S`) on ALL length-`n` candidates via `univRefuter S d`
(explicit witness proof, zero custom axioms). -/
theorem constructive_search_or_refute_window_dichotomy
    (S : VerifiableSearchProblem) (d n : Nat) :
    (∃ a : Word, a.length ≤ 3 * (n + 1) ^ 2 ∧
        ∀ x : Word, x.length = n → S.rel x (univCombiner S d a x)) ∨
      (∃ a' : Word, a'.length ≤ 3 * (n + 1) ^ 2 ∧
        ∀ M : Word, M.length = n → (searchNegDeg d S.toSearchProblem).rel M (univRefuter S d a' M)) := by
  let xs := ConstructiveKarpLipton.wordsOfLen n
  let cs := ConstructiveKarpLipton.wordsOfLen n
  have hxs_ne : xs ≠ [] := by
    intro h
    have hl := ConstructiveKarpLipton.wordsOfLen_length n
    rw [show xs = ConstructiveKarpLipton.wordsOfLen n from rfl] at h
    rw [h] at hl
    exact Nat.ne_of_gt (nat_pow_pos (by omega : 1 ≤ 2) n) hl.symm
  rcases matrix_halving_cover (univOkSolver S d) xs cs with
    ⟨cs', hcs'_sub, hcs'_len, hcs'_cov⟩ | ⟨zs, hzs_sub, hzs_len, hzs_ref⟩
  · left
    have hlog : cs'.length ≤ n + 1 := by
      simpa only [hxs_ne, ↓reduceIte, xs, ConstructiveKarpLipton.wordsOfLen_length,
        nat_log2_two_pow] using hcs'_len
    have hmem_len : ∀ M ∈ cs', M.length ≤ n := fun M hM => by
      have := (ConstructiveKarpLipton.mem_wordsOfLen_iff n M).mp (hcs'_sub M hM)
      omega
    have hadv_len : (encodeWordList cs').length ≤ 3 * (n + 1) ^ 2 := by
      have h1 := encodeWordList_length_le n cs' hmem_len
      have h2 : cs'.length * (2 * n + 1) ≤ (n + 1) * (2 * n + 1) :=
        Nat.mul_le_mul_right _ hlog
      have h3 : (n + 1) * (2 * n + 1) ≤ 3 * (n + 1) ^ 2 := by
        rw [Nat.pow_two, show 3 * ((n + 1) * (n + 1)) = (n + 1) * (3 * n + 3) by
          rw [show 3 * n + 3 = 3 * (n + 1) by omega, Nat.mul_left_comm]]
        exact Nat.mul_le_mul_left _ (by omega)
      exact le_trans h1 (le_trans h2 h3)
    refine ⟨encodeWordList cs', hadv_len, fun x hx => ?_⟩
    have hx_mem : x ∈ xs := (ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx
    obtain ⟨M, hM_mem, hM_ok⟩ := hcs'_cov x hx_mem
    obtain ⟨M', hfind, _, hM'_ok⟩ := find?_exists_of_exists (univOkSolver S d x) cs' ⟨M, hM_mem, hM_ok⟩
    have hcomb : univCombiner S d (encodeWordList cs') x = candSolveEval d x M' := by
      simp only [univCombiner, listSearchRaw_spec, hfind]
    rw [hcomb]
    exact (S.verify_spec x (candSolveEval d x M')).mpr hM'_ok
  · right
    have hcs_ne : cs ≠ [] := hxs_ne
    have hlog : zs.length ≤ n + 1 := by
      simpa only [hcs_ne, ↓reduceIte, cs, ConstructiveKarpLipton.wordsOfLen_length,
        nat_log2_two_pow] using hzs_len
    have hmem_len : ∀ z ∈ zs, z.length ≤ n := fun z hz => by
      have := (ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp (hzs_sub z hz)
      omega
    have hadv_len : (encodeWordList zs).length ≤ 3 * (n + 1) ^ 2 := by
      have h1 := encodeWordList_length_le n zs hmem_len
      have h2 : zs.length * (2 * n + 1) ≤ (n + 1) * (2 * n + 1) :=
        Nat.mul_le_mul_right _ hlog
      have h3 : (n + 1) * (2 * n + 1) ≤ 3 * (n + 1) ^ 2 := by
        rw [Nat.pow_two, show 3 * ((n + 1) * (n + 1)) = (n + 1) * (3 * n + 3) by
          rw [show 3 * n + 3 = 3 * (n + 1) by omega, Nat.mul_left_comm]]
        exact Nat.mul_le_mul_left _ (by omega)
      exact le_trans h1 (le_trans h2 h3)
    refine ⟨encodeWordList zs, hadv_len, fun M hM => ?_⟩
    by_cases hwf : isWellFormedImplCand M = true
    · have hM_mem : M ∈ cs := (ConstructiveKarpLipton.mem_wordsOfLen_iff n M).mpr hM
      obtain ⟨z, hz_mem, hz_bad⟩ := hzs_ref M hM_mem
      have hok_z : univOkRefuter S d M z = true := by
        simp only [univOkRefuter, univOkSolver] at hz_bad ⊢
        rw [hz_bad]; rfl
      obtain ⟨z', hfind, _, hz'_ok⟩ := find?_exists_of_exists (univOkRefuter S d M) zs ⟨z, hz_mem, hok_z⟩
      have href_eq : univRefuter S d (encodeWordList zs) M = pairWord z' [] := by
        simp only [univRefuter, hwf, ↓reduceIte, listSearchRaw_spec, hfind, univAnsRefuter]
      rw [href_eq]
      simp only [searchNegDeg, searchImplDeg, hwf, ↓reduceIte, unpairWord_pairWord, botSearch]
      refine ⟨trivial, fun hrel => ?_⟩
      have hver : S.verify z' (candSolveEval d z' M) = true :=
        (S.verify_spec _ _).mp (by simpa only [candSolveEval, hwf, ↓reduceIte] using hrel)
      simp only [univOkRefuter, candSolveEval, hwf, ↓reduceIte] at hz'_ok
      simp only [candSolveEval, hwf, ↓reduceIte] at hver
      rw [hver] at hz'_ok
      cases hz'_ok
    · have hwf_f : isWellFormedImplCand M = false := Bool.eq_false_iff.mpr hwf
      have href_eq : univRefuter S d (encodeWordList zs) M = [] := by
        simp only [univRefuter, hwf_f, Bool.false_eq_true, ↓reduceIte]
      rw [href_eq]
      simp only [searchNegDeg, searchImplDeg, hwf_f, Bool.false_eq_true, ↓reduceIte, topSearch]

/-- **Ben-David–Ebtehaj `(FP/poly)_{io}` Dichotomy (`search_or_refute_in_fp_poly_io`):**
For every verifiable search problem `S` and degree `d`, EITHER `S ∈ (FP/poly)_{io}` OR
`Refute_d(S) ∈ (FP/poly)_{ae}` (hence `Refute_d(S) ∈ (FP/poly)_{io}`). -/
theorem search_or_refute_in_fp_poly_io (S : VerifiableSearchProblem) (d : Nat) :
    InFPPolyIO S.toSearchProblem ∨ InFPPolyAE (searchNegDeg d S.toSearchProblem) := by
  let Win (n : Nat) : Prop :=
    ∃ a : Word, a.length ≤ 3 * (n + 1) ^ 2 ∧
      ∀ x : Word, x.length = n → S.rel x (univCombiner S d a x)
  by_cases hio : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ Win n
  · left
    exact ⟨univCombiner S d, 3, 2, polyTimeFn_univCombiner S d, hio⟩
  · right
    have hnot : ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ Win n := by
      simpa only [not_forall, not_exists, not_and] using hio
    obtain ⟨n₀, hn₀⟩ := hnot
    refine ⟨univRefuter S d, 3, 2, n₀, polyTimeFn_univRefuter S d, fun n hn => ?_⟩
    rcases constructive_search_or_refute_window_dichotomy S d n with hwin | href
    · exact absurd hwin (hn₀ n hn)
    · exact href

/-- Contrapositive of the `(FP/poly)_{io}` dichotomy: if verifiable `S ∉ (FP/poly)_{io}`, then every degree-`d` refutation `searchNegDeg d S` lies in `(FP/poly)_{ae}`. -/
theorem not_inFPPolyIO_implies_all_deg_refute_inFPPolyAE
    {S : VerifiableSearchProblem} (hnot : ¬ InFPPolyIO S.toSearchProblem) :
    ∀ d : Nat, InFPPolyAE (searchNegDeg d S.toSearchProblem) := by
  intro d
  rcases search_or_refute_in_fp_poly_io S d with h | h
  · exact absurd h hnot
  · exact h

/-! ### Part 4.4: `satSearchProblem` & `UniformSATRefuter` Embedding (`satRefute_embeds_gst_refuter`) -/

/-- Iteratively takes `.tail` of `w` once per bit in `kW` (polynomial-time `WordExpr` implementation of `w.drop kW.length`). -/
def dropBits (kW w : Word) : Word :=
  kW.foldl (fun a _ => a.tail) w

/-- `dropBits kW w` agrees identically with `w.drop kW.length`. -/
theorem dropBits_eq : ∀ (kW w : Word), dropBits kW w = w.drop kW.length
  | [], w => rfl
  | _ :: ks, w => by
      simp only [dropBits, List.foldl_cons, List.length_cons]
      have h := dropBits_eq ks w.tail
      dsimp only [dropBits] at h
      rw [h, show w.tail = w.drop 1 by cases w <;> rfl, List.drop_drop, Nat.add_comm]

/-- `dropBits` is in `PolyTimeFn2`. -/
theorem polyTimeFn_dropBits : PolyTimeFn2 dropBits := by
  have hstep : PolyTimeFn (fun p => ((fstWord (sndWord p)).tail)) :=
    polyTimeFn_tailW_of (polyTimeFn_fst_of polyTimeFn_snd)
  have hfold := polyTimeFn_loopBits_bounded polyTimeFn_fst polyTimeFn_snd
    (hstep.of_eq fun _ => rfl) (fun u acc => acc.length ≤ (sndWord u).length) 1 1
    (fun _ => le_rfl)
    (fun u _ acc hle => ⟨le_trans hle (by rw [Nat.pow_one, Nat.one_mul]; exact le_trans (sndWord_length_le u) (Nat.le_succ _)), by
      have : acc.tail.length ≤ acc.length := by cases acc <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons, Nat.le_refl, Nat.le_succ]
      exact le_trans this hle⟩)
  exact hfold.of_eq fun u => rfl

/-- Compact `Word` encoding of the finite tokenizer phase (`0..6`) for `SATCertificate.tokenize`. -/
def phCode : Nat → Word
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | 3 => [false, false]
  | 4 => [false, true]
  | 5 => [true, false]
  | _ => [true, true]

/-- `Word` encoding of a single RPN formula token (`0` = falsum, `1` = neg, `2` = and, `k + 3` = variable `k` as `1^(k+2)`). -/
def tokCode : Nat → Word
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | k + 3 => true :: true :: List.replicate k true

/-- Encodes a reversed RPN token stream as a `Word` via `encodeWordList`. -/
def encodeRevTokens (ts : List Nat) : Word :=
  encodeWordList (ts.map tokCode)

/-- Packs the five tokenizer state fields `(ph, nW, remW, curW, revW)` into a single `Word` using nested `pairWord`. -/
def packTokSt (ph nW remW curW revW : Word) : Word :=
  pairWord ph (pairWord nW (pairWord remW (pairWord curW revW)))

/-- Single-bit transition function of the word-encoded `SATCertificate` formula tokenizer. -/
def tokStepCore (b : Bool) (st : Word) : Word :=
  let ph := fstWord st
  let r1 := sndWord st
  let nW := fstWord r1
  let r2 := sndWord r1
  let remW := fstWord r2
  let r3 := sndWord r2
  let curW := fstWord r3
  let revW := sndWord r3
  if ph == [] then
    if b then packTokSt [] (true :: nW) [] [] []
    else packTokSt [false] nW [] [] []
  else if ph == [false] then
    if b then packTokSt [false, false] nW [] [] revW
    else packTokSt [true] nW [] [] revW
  else if ph == [true] then
    if b then packTokSt [false] nW [] [] (pairWord [false] revW)
    else packTokSt [false] nW [] [] (pairWord [] revW)
  else if ph == [false, false] then
    if b then packTokSt [false, true] nW [] [] revW
    else packTokSt [false] nW [] [] (pairWord [true] revW)
  else if ph == [false, true] then
    if b then packTokSt [true, false] nW nW [] revW
    else packTokSt [true, true] [] [] [] []
  else if ph == [true, false] then
    if b then packTokSt [true, false] nW remW.tail (true :: curW) revW
    else if remW.isEmpty then packTokSt [true, true] [] [] [] []
    else packTokSt [false] nW [] [] (pairWord (true :: true :: curW) revW)
  else
    packTokSt [true, true] [] [] [] []

/-- Step-counted outer fold step wrapping `tokStepCore` so the fold maintains a bounded-memory invariant. -/
def tokOuterStep (b : Bool) (acc _ : Word) : Word :=
  let stepRem := fstWord acc
  let st := sndWord acc
  if stepRem.isEmpty then acc
  else pairWord stepRem.tail (tokStepCore b st)

/-- Word-level polynomial-time implementation of `SATCertificate.tokenize`. -/
def tokenizeWState (x : Word) : Word :=
  sndWord (x.foldl (fun acc b => tokOuterStep b acc x) (pairWord x (packTokSt [] [] [] [] [])))

private theorem polyTimeFn_tokStepCore :
    PolyTimeFn (fun p => tokStepCore ((fstWord p).headD false) (sndWord (fstWord (sndWord p)))) := by
  have hb : PolyTimeFn (fun p => [((fstWord p).headD false)]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of polyTimeFn_fst)
      (polyTimeFn_const [false]) (polyTimeFn_headBit_of polyTimeFn_fst)).of_eq fun p => by
      cases fstWord p <;> rfl
  have hst : PolyTimeFn (fun p => sndWord (fstWord (sndWord p))) :=
    polyTimeFn_snd_of (polyTimeFn_fst_of polyTimeFn_snd)
  have hph := polyTimeFn_fst_of hst
  have hr1 := polyTimeFn_snd_of hst
  have hnW := polyTimeFn_fst_of hr1
  have hr2 := polyTimeFn_snd_of hr1
  have hremW := polyTimeFn_fst_of hr2
  have hr3 := polyTimeFn_snd_of hr2
  have hcurW := polyTimeFn_fst_of hr3
  have hrevW := polyTimeFn_snd_of hr3
  have mkPack {fph fnW fremW fcurW frevW : Word → Word}
      (h1 : PolyTimeFn fph) (h2 : PolyTimeFn fnW) (h3 : PolyTimeFn fremW)
      (h4 : PolyTimeFn fcurW) (h5 : PolyTimeFn frevW) :
      PolyTimeFn (fun p => packTokSt (fph p) (fnW p) (fremW p) (fcurW p) (frevW p)) :=
    polyTimeFn_pair h1 (polyTimeFn_pair h2 (polyTimeFn_pair h3 (polyTimeFn_pair h4 h5)))
  have h0 := polyTimeFn_iteBool hb
    (mkPack (polyTimeFn_const []) (polyTimeFn_consBit_of hnW true) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []))
    (mkPack (polyTimeFn_const [false]) hnW (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []))
  have h1 := polyTimeFn_iteBool hb
    (mkPack (polyTimeFn_const [false, false]) hnW (polyTimeFn_const []) (polyTimeFn_const []) hrevW)
    (mkPack (polyTimeFn_const [true]) hnW (polyTimeFn_const []) (polyTimeFn_const []) hrevW)
  have h2 := polyTimeFn_iteBool hb
    (mkPack (polyTimeFn_const [false]) hnW (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_pair (polyTimeFn_const [false]) hrevW))
    (mkPack (polyTimeFn_const [false]) hnW (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_pair (polyTimeFn_const []) hrevW))
  have h3 := polyTimeFn_iteBool hb
    (mkPack (polyTimeFn_const [false, true]) hnW (polyTimeFn_const []) (polyTimeFn_const []) hrevW)
    (mkPack (polyTimeFn_const [false]) hnW (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_pair (polyTimeFn_const [true]) hrevW))
  have h4 := polyTimeFn_iteBool hb
    (mkPack (polyTimeFn_const [true, false]) hnW hnW (polyTimeFn_const []) hrevW)
    (mkPack (polyTimeFn_const [true, true]) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []))
  have h5_else := polyTimeFn_iteBool (polyTimeFn_isNil_of hremW)
    (mkPack (polyTimeFn_const [true, true]) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []))
    (mkPack (polyTimeFn_const [false]) hnW (polyTimeFn_const []) (polyTimeFn_const [])
      (polyTimeFn_pair (polyTimeFn_consBit_of (polyTimeFn_consBit_of hcurW true) true) hrevW))
  have h5 := polyTimeFn_iteBool hb
    (mkPack (polyTimeFn_const [true, false]) hnW (polyTimeFn_tailW_of hremW) (polyTimeFn_consBit_of hcurW true) hrevW)
    h5_else
  have h6 := mkPack (polyTimeFn_const [true, true]) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const []) (polyTimeFn_const [])
  have hite5 := polyTimeFn_ite (polyTimeFn_eq hph (polyTimeFn_const [true, false])) h5 h6
  have hite4 := polyTimeFn_ite (polyTimeFn_eq hph (polyTimeFn_const [false, true])) h4 hite5
  have hite3 := polyTimeFn_ite (polyTimeFn_eq hph (polyTimeFn_const [false, false])) h3 hite4
  have hite2 := polyTimeFn_ite (polyTimeFn_eq hph (polyTimeFn_const [true])) h2 hite3
  have hite1 := polyTimeFn_ite (polyTimeFn_eq hph (polyTimeFn_const [false])) h1 hite2
  have hite0 := polyTimeFn_ite (polyTimeFn_eq hph (polyTimeFn_const [])) h0 hite1
  exact hite0.of_eq fun p => by
    simp only [tokStepCore, packTokSt]
    cases h : ((fstWord p).headD false) <;>
      simp [h, List.head?_eq_some_iff]

/-- Memory-bound invariant preserved at every step of `tokOuterStep` to prove `tokenizeWState ∈ PolyTimeFn`. -/
def TokInv (x acc : Word) : Prop :=
  ∃ stepRem ph nW remW curW revW,
    acc = pairWord stepRem (packTokSt ph nW remW curW revW) ∧
    ph.length ≤ 2 ∧ nW.length + stepRem.length ≤ x.length ∧
    remW.length ≤ x.length ∧ 5 * stepRem.length + 2 * curW.length + revW.length ≤ 5 * x.length

private theorem tokOuterStep_inv (x : Word) (b : Bool) (acc : Word) (hinv : TokInv x acc) :
    acc.length ≤ 200 * (x.length + 1) ^ 1 ∧ TokInv x (tokOuterStep b acc x) := by
  rcases hinv with ⟨stepRem, ph, nW, remW, curW, revW, rfl, hph, hnW, hremW, hrevW⟩
  constructor
  · have hpack : (packTokSt ph nW remW curW revW).length =
        2 * ph.length + 2 * nW.length + 2 * remW.length + 2 * curW.length + revW.length + 4 := by
      simp only [packTokSt, pairWord_length]; omega
    rw [pairWord_length, hpack, Nat.pow_one]
    omega
  · simp only [tokOuterStep, fstWord_pairWord, sndWord_pairWord]
    by_cases hemp : stepRem.isEmpty = true
    · simp only [hemp, ↓reduceIte]
      exact ⟨stepRem, ph, nW, remW, curW, revW, rfl, hph, hnW, hremW, hrevW⟩
    · have htail_len : stepRem.tail.length + 1 = stepRem.length := by
        cases stepRem with
        | nil => exact absurd rfl hemp
        | cons _ _ => rfl
      simp only [hemp, Bool.false_eq_true, ↓reduceIte, tokStepCore, packTokSt,
        fstWord_pairWord, sndWord_pairWord]
      have hnil : ([] : Word).length = 0 := rfl
      have h1len (b₀ : Bool) : ([b₀] : Word).length = 1 := rfl
      have hnil_inv : ∀ (ph' nW' : Word), ph'.length ≤ 2 → nW'.length + stepRem.tail.length ≤ x.length →
          TokInv x (pairWord stepRem.tail (packTokSt ph' nW' [] [] [])) := fun ph' nW' hp hn =>
        ⟨stepRem.tail, ph', nW', [], [], [], rfl, hp, hn, Nat.zero_le _, by rw [hnil]; clear * - hn; omega⟩
      have hrev_inv : ∀ (ph' nW' revW' : Word), ph'.length ≤ 2 → nW'.length + stepRem.tail.length ≤ x.length →
          revW'.length ≤ revW.length + 5 →
          TokInv x (pairWord stepRem.tail (packTokSt ph' nW' [] [] revW')) := fun ph' nW' revW' hp hn hr =>
        ⟨stepRem.tail, ph', nW', [], [], revW', rfl, hp, hn, Nat.zero_le _, by rw [hnil]; clear * - htail_len hrevW hr; omega⟩
      by_cases hp0 : (ph == []) = true
      · simp only [hp0, ↓reduceIte]
        cases b with
        | false => exact hnil_inv [false] nW (Nat.le_succ 1) (by clear * - htail_len hnW; omega)
        | true => exact hnil_inv [] (true :: nW) (Nat.zero_le 2) (by rw [List.length_cons]; clear * - htail_len hnW; omega)
      · simp only [hp0, Bool.false_eq_true, ↓reduceIte]
        by_cases hp1 : (ph == [false]) = true
        · simp only [hp1, ↓reduceIte]
          cases b with
          | false => exact hrev_inv [true] nW revW (Nat.le_succ 1) (by clear * - htail_len hnW; omega) (Nat.le_add_right _ 5)
          | true => exact hrev_inv [false, false] nW revW (Nat.le_refl 2) (by clear * - htail_len hnW; omega) (Nat.le_add_right _ 5)
        · simp only [hp1, Bool.false_eq_true, ↓reduceIte]
          by_cases hp2 : (ph == [true]) = true
          · simp only [hp2, ↓reduceIte]
            cases b with
            | false =>
                exact hrev_inv [false] nW (pairWord [] revW) (Nat.le_succ 1) (by clear * - htail_len hnW; omega)
                  (by rw [pairWord_length, hnil]; clear * -; omega)
            | true =>
                exact hrev_inv [false] nW (pairWord [false] revW) (Nat.le_succ 1) (by clear * - htail_len hnW; omega)
                  (by rw [pairWord_length, h1len]; clear * -; omega)
          · simp only [hp2, Bool.false_eq_true, ↓reduceIte]
            by_cases hp3 : (ph == [false, false]) = true
            · simp only [hp3, ↓reduceIte]
              cases b with
              | false =>
                  exact hrev_inv [false] nW (pairWord [true] revW) (Nat.le_succ 1) (by clear * - htail_len hnW; omega)
                    (by rw [pairWord_length, h1len]; clear * -; omega)
              | true =>
                  exact hrev_inv [false, true] nW revW (Nat.le_refl 2) (by clear * - htail_len hnW; omega) (Nat.le_add_right _ 5)
            · simp only [hp3, Bool.false_eq_true, ↓reduceIte]
              by_cases hp4 : (ph == [false, true]) = true
              · simp only [hp4, ↓reduceIte]
                cases b with
                | false => exact hnil_inv [true, true] [] (Nat.le_refl 2) (by rw [hnil]; clear * - htail_len hnW; omega)
                | true =>
                    exact ⟨stepRem.tail, [true, false], nW, nW, [], revW, rfl, Nat.le_refl 2,
                      by clear * - htail_len hnW; omega, by clear * - hnW; omega, by rw [hnil]; clear * - htail_len hrevW; omega⟩
              · simp only [hp4, Bool.false_eq_true, ↓reduceIte]
                by_cases hp5 : (ph == [true, false]) = true
                · simp only [hp5, ↓reduceIte]
                  cases b with
                  | false =>
                      by_cases hrem_e : remW.isEmpty = true
                      · simp only [hrem_e, ↓reduceIte]
                        exact hnil_inv [true, true] [] (Nat.le_refl 2) (by rw [hnil]; clear * - htail_len hnW; omega)
                      · simp only [hrem_e, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨stepRem.tail, [false], nW, [], [], pairWord (true :: true :: curW) revW,
                          rfl, Nat.le_succ 1, by clear * - htail_len hnW; omega, Nat.zero_le _,
                          by rw [pairWord_length, hnil]; simp only [List.length_cons]; clear * - htail_len hrevW; omega⟩
                  | true =>
                      have hrt_le : remW.tail.length ≤ remW.length := by
                        cases remW <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons, Nat.le_refl, Nat.le_succ]
                      exact ⟨stepRem.tail, [true, false], nW, remW.tail, true :: curW, revW, rfl,
                        Nat.le_refl 2, by clear * - htail_len hnW; omega, Nat.le_trans hrt_le hremW,
                        by rw [List.length_cons]; clear * - htail_len hrevW; omega⟩
                · simp only [hp5, Bool.false_eq_true, ↓reduceIte]
                  exact hnil_inv [true, true] [] (Nat.le_refl 2) (by rw [hnil]; clear * - htail_len hnW; omega)

/-- `tokenizeWState` is in `PolyTimeFn`. -/
theorem polyTimeFn_tokenizeWState : PolyTimeFn tokenizeWState := by
  have hacc := polyTimeFn_fst_of polyTimeFn_snd
  have hrem := polyTimeFn_fst_of hacc
  have houter : PolyTimeFn (fun p => tokOuterStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hrem) hacc
      (polyTimeFn_pair (polyTimeFn_tailW_of hrem) polyTimeFn_tokStepCore)).of_eq fun _ => rfl
  have hfold := polyTimeFn_loopBits_bounded polyTimeFn_id
    (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const (packTokSt [] [] [] [] [])))
    houter TokInv 200 1
    (fun x => ⟨x, [], [], [], [], [], rfl, by decide, by simp only [List.length_nil, Nat.zero_add, Nat.le_refl], Nat.zero_le _, by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl]⟩)
    tokOuterStep_inv
  exact (polyTimeFn_snd_of hfold).of_eq fun _ => rfl

/-- Simulation relation linking `SATCertificate.TokState` to its `packTokSt`-encoded `Word` representation. -/
def TokStateMatches (st : SATCertificate.TokState) (wSt : Word) : Prop :=
  ∃ ph n cur rev, st = (ph, (n, (cur, rev))) ∧
    wSt = packTokSt (phCode ph) (List.replicate n true)
      (if ph == 5 then List.replicate (n - cur) true else [])
      (if ph == 5 then List.replicate cur true else [])
      (encodeRevTokens rev)

private theorem tokOuterStep_foldl_matches (x : Word) :
    ∀ (xs : List Bool) (stepRem : Word) (st : SATCertificate.TokState) (wSt : Word),
      xs.length ≤ stepRem.length →
      TokStateMatches st wSt →
      TokStateMatches (xs.foldl SATCertificate.tokStep st)
        (sndWord (xs.foldl (fun acc b => tokOuterStep b acc x) (pairWord stepRem wSt)))
  | [], _, st, wSt, _, hm => by simpa only [List.foldl_nil, sndWord_pairWord] using hm
  | b :: xs, stepRem, st, wSt, hlen, hm => by
      have hne : stepRem.isEmpty = false := by
        cases stepRem with
        | nil => cases hlen
        | cons _ _ => rfl
      have hlen' : xs.length ≤ stepRem.tail.length := by
        cases stepRem with
        | nil => cases hlen
        | cons _ _ => simp only [List.tail_cons, List.length_cons] at hlen ⊢; omega
      have hm' : TokStateMatches (SATCertificate.tokStep st b) (tokStepCore b wSt) := by
        have mkTok : ∀ (ph : Nat) {n : Nat} {rev : List Nat}, (ph == 5) = false →
            TokStateMatches (ph, n, 0, rev)
              (packTokSt (phCode ph) (List.replicate n true) [] [] (encodeRevTokens rev)) := by
          intro ph n rev h5
          exact ⟨ph, n, 0, rev, rfl, by simp only [h5, Bool.false_eq_true, ↓reduceIte]⟩
        rcases hm with ⟨ph, n, cur, rev, rfl, rfl⟩
        have mkTokRev (r₀ : Nat) : TokStateMatches (1, n, 0, r₀ :: rev)
            (packTokSt [false] (List.replicate n true) [] []
              (pairWord (tokCode r₀) (encodeRevTokens rev))) := by
          simpa only [phCode, packTokSt, Bool.false_eq_true, ↓reduceIte,
            encodeRevTokens, encodeWordList, List.map_cons, tokCode, List.map_nil] using
            mkTok 1 (n := n) (rev := r₀ :: rev) rfl
        simp only [tokStepCore, packTokSt, fstWord_pairWord, sndWord_pairWord]
        match ph with
        | 0 =>
            simp only [phCode, beq_self_eq_true, beq_iff_eq, reduceCtorEq, List.cons.injEq,
              and_false, and_true, and_self, Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            cases b with
            | false => exact mkTok 1 rfl
            | true => exact List.replicate_succ ▸ mkTok 0 rfl
        | 1 =>
            simp only [phCode, beq_self_eq_true, beq_iff_eq, reduceCtorEq, List.cons.injEq,
              and_false, and_true, and_self, Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            cases b with
            | false => exact mkTok 2 rfl
            | true => exact mkTok 3 rfl
        | 2 =>
            simp only [phCode, beq_self_eq_true, beq_iff_eq, reduceCtorEq, List.cons.injEq,
              and_false, and_true, and_self, Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            cases b with
            | false => exact mkTokRev 0
            | true => exact mkTokRev 1
        | 3 =>
            simp only [phCode, beq_self_eq_true, beq_iff_eq, reduceCtorEq, List.cons.injEq,
              and_false, and_true, and_self, Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            cases b with
            | false => exact mkTokRev 2
            | true => exact mkTok 4 rfl
        | 4 =>
            simp only [phCode, beq_self_eq_true, beq_iff_eq, reduceCtorEq, List.cons.injEq,
              and_false, and_true, and_self, Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            cases b with
            | false => exact mkTok 6 rfl
            | true => exact ⟨5, n, 0, rev, rfl, by
                simp only [packTokSt, phCode, show ((5 : Nat) == 5) = true from rfl, ↓reduceIte, Nat.sub_zero, List.replicate_zero]⟩
        | 5 =>
            simp only [phCode, beq_self_eq_true, beq_iff_eq, reduceCtorEq, List.cons.injEq,
              and_false, and_true, and_self, Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            cases b with
            | false =>
                by_cases hlt : cur < n
                · have hne_r : (List.replicate (n - cur) true).isEmpty = false := by
                    rw [show n - cur = (n - cur - 1) + 1 by omega]; rfl
                  simp only [hlt, ↓reduceIte, hne_r, Bool.false_eq_true]
                  exact mkTokRev (cur + 3)
                · have he_r : (List.replicate (n - cur) true).isEmpty = true := by
                    rw [show n - cur = 0 by omega]; rfl
                  simp only [hlt, ↓reduceIte, he_r]
                  exact mkTok 6 rfl
            | true =>
                have htail : (List.replicate (n - cur) true).tail = List.replicate (n - (cur + 1)) true := by
                  cases h : n - cur with
                  | zero => rw [show n - (cur + 1) = 0 by omega]; rfl
                  | succ m => rw [List.replicate_succ, List.tail_cons, show n - (cur + 1) = m by omega]
                exact ⟨5, n, cur + 1, rev, rfl, by
                  simp only [packTokSt, phCode, htail, show ((5 : Nat) == 5) = true from rfl, ↓reduceIte, List.replicate_succ]⟩
        | _ + 6 =>
            simp only [phCode, beq_iff_eq, reduceCtorEq, List.cons.injEq, and_false, and_self,
              Bool.false_eq_true, ↓reduceIte, SATCertificate.tokStep]
            exact mkTok 6 rfl
      have hstep : tokOuterStep b (pairWord stepRem wSt) x = pairWord stepRem.tail (tokStepCore b wSt) := by
        simp only [tokOuterStep, fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]
      rw [List.foldl_cons, List.foldl_cons, hstep]
      exact tokOuterStep_foldl_matches x xs stepRem.tail (SATCertificate.tokStep st b) (tokStepCore b wSt) hlen' hm'

/-- `tokenizeWState x` simulates `SATCertificate.tokenize x` faithfully under `TokStateMatches`. -/
theorem tokenizeWState_matches (x : Word) :
    TokStateMatches (SATCertificate.tokenize x) (tokenizeWState x) :=
  tokOuterStep_foldl_matches x x x (0, (0, (0, []))) (packTokSt [] [] [] [] []) (le_refl _)
    ⟨0, 0, 0, [], rfl, by simp only [packTokSt, phCode, encodeRevTokens, encodeWordList, List.map_nil,
      List.replicate_zero, show ((0 : Nat) == 5) = false from rfl, Bool.false_eq_true, ↓reduceIte]⟩

/-- Single-token evaluation step of the word-encoded RPN Boolean formula evaluator under assignment word `w`. -/
def rpnStepCore (w : Word) (tok stk ok : Word) : Word :=
  if ok.isEmpty then pairWord [] []
  else if tok == [] then pairWord [true] (false :: stk)
  else if tok == [false] then
    if stk.isEmpty then pairWord [] []
    else
      let b0 := stk.headD false
      pairWord [true] ((!b0) :: stk.tail)
  else if tok == [true] then
    if stk.isEmpty || stk.tail.isEmpty then pairWord [] []
    else
      let b1 := stk.headD false
      let b2 := stk.tail.headD false
      pairWord [true] ((b1 && b2) :: stk.tail.tail)
  else
    let idx := tok.tail.tail
    let bit := (dropBits idx w).headD false
    pairWord [true] (bit :: stk)

/-- Bounded-memory outer fold step advancing `rpnStepCore` across the encoded RPN token stream. -/
def rpnOuterStep (_ : Bool) (acc u : Word) : Word :=
  let w := sndWord u
  let stepRem := fstWord acc
  let r1 := sndWord acc
  let ok := fstWord r1
  let r2 := sndWord r1
  let stk := fstWord r2
  let remRev := sndWord r2
  if stepRem.isEmpty || remRev.isEmpty then acc
  else
    let res := rpnStepCore w (fstWord remRev) stk ok
    pairWord stepRem.tail (pairWord (fstWord res) (pairWord (sndWord res) (sndWord remRev)))

/-- Evaluates an encoded RPN token stream `revW` under assignment `w`, returning the packed `(ok, stk, remRev)` state. -/
def rpnFold (revW w : Word) : Word :=
  sndWord (revW.foldl (fun acc b => rpnOuterStep b acc (pairWord revW w))
    (pairWord revW (pairWord [true] (pairWord [] revW))))

/-- Polynomial-time SAT witness verifier on `(x, w)`: checks that `x` tokenizes cleanly with variable count `w.length` and evaluates to `true` under `w`. -/
def evalRpnW (x w : Word) : Bool :=
  let stW := tokenizeWState x
  let ph := fstWord stW
  let nW := fstWord (sndWord stW)
  let revW := sndWord (sndWord (sndWord (sndWord stW)))
  if (ph == [false]) && (SATCertificate.unary w.length == (nW ++ [false])) then
    let r1 := rpnFold revW w
    let ok := fstWord r1
    let stk := fstWord (sndWord r1)
    (!ok.isEmpty) && (stk == [true])
  else false

private theorem polyTimeFn_rpnStepCore :
    PolyTimeFn (fun p =>
      let u := sndWord (sndWord p)
      let w := sndWord u
      let acc := fstWord (sndWord p)
      let r1 := sndWord acc
      let ok := fstWord r1
      let r2 := sndWord r1
      let stk := fstWord r2
      let remRev := sndWord r2
      rpnStepCore w (fstWord remRev) stk ok) := by
  have hacc := polyTimeFn_fst_of polyTimeFn_snd
  have hu := polyTimeFn_snd_of polyTimeFn_snd
  have hw := polyTimeFn_snd_of hu
  have hr1 := polyTimeFn_snd_of hacc
  have hok := polyTimeFn_fst_of hr1
  have hr2 := polyTimeFn_snd_of hr1
  have hstk := polyTimeFn_fst_of hr2
  have hremRev := polyTimeFn_snd_of hr2
  have htok := polyTimeFn_fst_of hremRev
  let stkF : Word → Word := fun p => fstWord (sndWord (sndWord (fstWord (sndWord p))))
  let tokF : Word → Word := fun p => fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))
  let wF : Word → Word := fun p => sndWord (sndWord (sndWord p))
  have hb0 : PolyTimeFn (fun p => [(stkF p).headD false]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hstk) (polyTimeFn_const [false]) (polyTimeFn_headBit_of hstk)).of_eq
      fun p => by dsimp only [stkF]; cases fstWord (sndWord (sndWord (fstWord (sndWord p)))) <;> simp
  have hb1 : PolyTimeFn (fun p => [!(stkF p).headD false]) :=
    (polyTimeFn_iteBool hb0 (polyTimeFn_const [false]) (polyTimeFn_const [true])).of_eq fun p => by
      cases (stkF p).headD false <;> rfl
  have hstk_tl := polyTimeFn_tailW_of hstk
  have hb2 : PolyTimeFn (fun p => [(stkF p).tail.headD false]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hstk_tl) (polyTimeFn_const [false]) (polyTimeFn_headBit_of hstk_tl)).of_eq
      fun p => by dsimp only [stkF]; cases (stkF p).tail <;> simp [stkF]
  have hand : PolyTimeFn (fun p => [(stkF p).headD false && (stkF p).tail.headD false]) :=
    (polyTimeFn_iteBool hb0 hb2 (polyTimeFn_const [false])).of_eq fun p => by
      cases (stkF p).headD false <;> simp
  have hneg_stk := polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_append hb1 hstk_tl)
  have hneg := polyTimeFn_iteBool (polyTimeFn_isNil_of hstk) (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_const [])) hneg_stk
  have hand_cond : PolyTimeFn (fun p => [(stkF p).isEmpty || (stkF p).tail.isEmpty]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hstk) (polyTimeFn_const [true]) (polyTimeFn_isNil_of hstk_tl)).of_eq
      fun p => by dsimp only [stkF]; cases (stkF p).isEmpty <;> simp
  have hconj_stk := polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_append hand (polyTimeFn_tailW_of hstk_tl))
  have hconj := polyTimeFn_iteBool hand_cond (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_const [])) hconj_stk
  have hdrop : PolyTimeFn (fun p => dropBits (tokF p).tail.tail (wF p)) :=
    polyTimeFn_comp2 polyTimeFn_dropBits (polyTimeFn_tailW_of (polyTimeFn_tailW_of htok)) hw
  have hbit : PolyTimeFn (fun p => [(dropBits (tokF p).tail.tail (wF p)).headD false]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hdrop) (polyTimeFn_const [false]) (polyTimeFn_headBit_of hdrop)).of_eq
      fun p => by dsimp only [tokF, wF]; cases dropBits (tokF p).tail.tail (wF p) <;> simp [tokF, wF]
  have hvar := polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_append hbit hstk)
  have hfal := polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_consBit_of hstk false)
  have hc0 := polyTimeFn_eq htok (polyTimeFn_const [])
  have hc1 := polyTimeFn_eq htok (polyTimeFn_const [false])
  have hc2 := polyTimeFn_eq htok (polyTimeFn_const [true])
  have hbr2 := polyTimeFn_ite hc2 hconj hvar
  have hbr1 := polyTimeFn_ite hc1 hneg hbr2
  have hbr0 := polyTimeFn_ite hc0 hfal hbr1
  have htop := polyTimeFn_iteBool (polyTimeFn_isNil_of hok) (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_const [])) hbr0
  exact htop.of_eq fun p => by
    simp only [rpnStepCore]
    by_cases h1 : (fstWord (sndWord (fstWord (sndWord p)))).isEmpty = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (tokF p == []) = true
      · simp [h2, List.head?_eq_some_iff, tokF]
      · dsimp only [tokF] at h2
        simp only [h2, Bool.false_eq_true, ↓reduceIte, List.head?_eq_some_iff]
        by_cases h3 : (tokF p == [false]) = true
        · dsimp only [tokF] at h3
          simp only [h3, ↓reduceIte]
          cases hstke : (stkF p).isEmpty <;>
            simp [hstke, List.append_cons, stkF, tokF]
        · dsimp only [tokF] at h3
          simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (tokF p == [true]) = true
          · dsimp only [tokF] at h4
            simp only [h4, ↓reduceIte]
            by_cases hstke : ((stkF p).isEmpty || (stkF p).tail.isEmpty) = true
            · simp [hstke, stkF, tokF]
            · simp [hstke, stkF, tokF]
          · simp [h4, stkF, tokF, wF]
/-- Memory-bound invariant preserved by `rpnOuterStep` to prove `rpnFold ∈ PolyTimeFn2`. -/
def RpnInv (u acc : Word) : Prop :=
  ∃ stepRem ok stk remRev,
    acc = pairWord stepRem (pairWord ok (pairWord stk remRev)) ∧
    ok.length ≤ 1 ∧ stk.length + stepRem.length ≤ u.length ∧ remRev.length ≤ u.length

private theorem rpnOuterStep_inv (u : Word) (b : Bool) (acc : Word) (hinv : RpnInv u acc) :
    acc.length ≤ 20 * (u.length + 1) ^ 1 ∧ RpnInv u (rpnOuterStep b acc u) := by
  rcases hinv with ⟨stepRem, ok, stk, remRev, rfl, hok, hstk, hremRev⟩
  constructor
  · simp only [pairWord_length, Nat.pow_one]; omega
  · simp only [rpnOuterStep, fstWord_pairWord, sndWord_pairWord]
    by_cases hdone : (stepRem.isEmpty || remRev.isEmpty) = true
    · simp only [hdone, ↓reduceIte]
      exact ⟨stepRem, ok, stk, remRev, rfl, hok, hstk, hremRev⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hst_len : stepRem.tail.length + 1 = stepRem.length := by
        cases stepRem with
        | nil => exact absurd rfl hdone
        | cons _ _ => rfl
      have hrr_le : (sndWord remRev).length ≤ u.length := le_trans (sndWord_length_le _) hremRev
      have hnil : ([] : Word).length = 0 := rfl
      have h1len : ([true] : Word).length = 1 := rfl
      have mkRpn : ∀ (ok' stk' : Word), ok'.length ≤ 1 → stk'.length ≤ stk.length + 1 →
          RpnInv u (pairWord stepRem.tail (pairWord ok' (pairWord stk' (sndWord remRev)))) :=
        fun ok' stk' ho hs =>
          ⟨stepRem.tail, ok', stk', sndWord remRev, rfl, ho, by clear * - hst_len hstk hs; omega, hrr_le⟩
      have mkNil := mkRpn [] [] (Nat.zero_le 1) (Nat.zero_le _)
      have mkPush (b₀ : Bool) (stk' : Word) (hs : stk'.length ≤ stk.length) :=
        mkRpn [true] (b₀ :: stk') (Nat.le_refl 1) (by rw [List.length_cons]; exact Nat.succ_le_succ hs)
      simp only [rpnStepCore]
      by_cases hok_e : ok.isEmpty = true
      · simp only [hok_e, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]; exact mkNil
      · simp only [hok_e, Bool.false_eq_true, ↓reduceIte]
        by_cases ht0 : (fstWord remRev == []) = true
        · simp only [ht0, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          exact mkPush false stk (Nat.le_refl _)
        · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
          by_cases ht1 : (fstWord remRev == [false]) = true
          · simp only [ht1, ↓reduceIte]
            by_cases hstke : stk.isEmpty = true
            · simp only [hstke, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]; exact mkNil
            · simp only [hstke, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
              exact mkPush (!stk.headD false) stk.tail (by cases stk <;> simp only [List.tail_nil, List.tail_cons, Nat.le_refl, List.length_cons, Nat.le_succ])
          · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
            by_cases ht2 : (fstWord remRev == [true]) = true
            · simp only [ht2, ↓reduceIte]
              by_cases hstke2 : (stk.isEmpty || stk.tail.isEmpty) = true
              · simp only [hstke2, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]; exact mkNil
              · simp only [hstke2, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
                have htl2 : stk.tail.tail.length ≤ stk.length := by
                  cases stk with
                  | nil => exact Nat.zero_le _
                  | cons _ tl => cases tl with | nil => exact Nat.zero_le _ | cons _ _ => exact Nat.le_add_right _ 2
                exact mkPush (stk.headD false && stk.tail.headD false) stk.tail.tail htl2
            · simp only [ht2, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
              exact mkPush ((dropBits (fstWord remRev).tail.tail (sndWord u)).headD false) stk (Nat.le_refl _)

/-- `rpnFold` is in `PolyTimeFn2`. -/
theorem polyTimeFn_rpnFold : PolyTimeFn2 rpnFold := by
  have hacc := polyTimeFn_fst_of polyTimeFn_snd
  have hrem := polyTimeFn_fst_of hacc
  have hr1 := polyTimeFn_snd_of hacc
  have hremRev := polyTimeFn_snd_of (polyTimeFn_snd_of hr1)
  have hcond : PolyTimeFn (fun p =>
      [(fstWord (fstWord (sndWord p))).isEmpty || (sndWord (sndWord (sndWord (fstWord (sndWord p))))).isEmpty]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hrem) (polyTimeFn_const [true]) (polyTimeFn_isNil_of hremRev)).of_eq
      fun p => by cases (fstWord (fstWord (sndWord p))).isEmpty <;> simp
  have helse := polyTimeFn_pair (polyTimeFn_tailW_of hrem)
    (polyTimeFn_pair (polyTimeFn_fst_of polyTimeFn_rpnStepCore)
      (polyTimeFn_pair (polyTimeFn_snd_of polyTimeFn_rpnStepCore) (polyTimeFn_snd_of hremRev)))
  have houter := (polyTimeFn_iteBool hcond hacc helse).of_eq fun _ => rfl
  have hfold := polyTimeFn_loopBits_bounded polyTimeFn_fst
    (polyTimeFn_pair polyTimeFn_fst (polyTimeFn_pair (polyTimeFn_const [true]) (polyTimeFn_pair (polyTimeFn_const []) polyTimeFn_fst)))
    houter RpnInv 20 1
    (fun u => ⟨fstWord u, [true], [], fstWord u, rfl, by simp, by simp [fstWord_length_le], fstWord_length_le u⟩)
    rpnOuterStep_inv
  exact (polyTimeFn_comp (polyTimeFn_snd_of hfold) (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd)).of_eq fun _ => by
    simp only [rpnFold, fstWord_pairWord, sndWord_pairWord]

/-- `evalRpnW` is in `PolyTimeBoolFn2`. -/
theorem polyTimeFn_evalRpnW : PolyTimeBoolFn2 evalRpnW := by
  have hst := polyTimeFn_comp polyTimeFn_tokenizeWState polyTimeFn_fst
  have hph := polyTimeFn_fst_of hst
  have hnW := polyTimeFn_fst_of (polyTimeFn_snd_of hst)
  have hrevW := polyTimeFn_snd_of (polyTimeFn_snd_of (polyTimeFn_snd_of (polyTimeFn_snd_of hst)))
  have hr1 := polyTimeFn_comp2 polyTimeFn_rpnFold hrevW polyTimeFn_snd
  have hok_f := polyTimeFn_fst_of hr1
  have hstk_f := polyTimeFn_fst_of (polyTimeFn_snd_of hr1)
  have hlen_w := polyTimeFn_eq (polyTimeFn_comp polyTimeFn_unary polyTimeFn_snd) (polyTimeFn_append hnW (polyTimeFn_const [false]))
  have hph1 := polyTimeFn_eq hph (polyTimeFn_const [false])
  have hok_pos : PolyTimeFn (fun u => [!(fstWord (rpnFold (sndWord (sndWord (sndWord (sndWord (tokenizeWState (fstWord u)))))) (sndWord u))).isEmpty]) :=
    (polyTimeFn_iteBool (polyTimeFn_isNil_of hok_f) (polyTimeFn_const [false]) (polyTimeFn_const [true])).of_eq fun u => by
      cases (fstWord (rpnFold (sndWord (sndWord (sndWord (sndWord (tokenizeWState (fstWord u)))))) (sndWord u))).isEmpty <;> rfl
  have hstk1 := polyTimeFn_eq hstk_f (polyTimeFn_const [true])
  have hres := polyTimeFn_iteBool hph1
    (polyTimeFn_iteBool hlen_w
      (polyTimeFn_iteBool hok_pos hstk1 (polyTimeFn_const [false]))
      (polyTimeFn_const [false]))
    (polyTimeFn_const [false])
  refine hres.of_eq fun u => ?_
  dsimp only [evalRpnW]
  by_cases hp : (fstWord (tokenizeWState (fstWord u)) == [false]) = true
  · simp only [hp, Bool.true_and, ↓reduceIte]
    by_cases hl : (SATCertificate.unary (sndWord u).length ==
        fstWord (sndWord (tokenizeWState (fstWord u))) ++ [false]) = true
    · simp only [hl, ↓reduceIte]
      by_cases hok : (fstWord (rpnFold (sndWord (sndWord (sndWord (sndWord (tokenizeWState (fstWord u)))))) (sndWord u))).isEmpty = true
      · simp [hok]
      · simp [hok]
    · have hlf : (SATCertificate.unary (sndWord u).length ==
          fstWord (sndWord (tokenizeWState (fstWord u))) ++ [false]) = false :=
        Bool.eq_false_iff.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
  · have hpf : (fstWord (tokenizeWState (fstWord u)) == [false]) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, Bool.false_and, ↓reduceIte]

/-- Bit `k` of `bitsToNat w` equals `(w.drop k).headD false`. -/
theorem testBit_bitsToNat : ∀ (w : Word) (k : Nat),
    (bitsToNat w).testBit k = (w.drop k).headD false
  | [], _ => by simp [bitsToNat]
  | b :: ws, 0 => by cases b <;> simp [bitsToNat, Nat.testBit_zero]
  | b :: ws, k + 1 => by
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat ws) / 2 = bitsToNat ws := by
        cases b
        · simp
        · simp; omega
      rw [List.drop_succ_cons, bitsToNat, Nat.testBit_succ, hdiv]
      exact testBit_bitsToNat ws k

private theorem drop_headD_eq_getD : ∀ (w : Word) (k : Nat),
    (w.drop k).headD false = w[k]?.getD false
  | [], _ => by simp
  | b :: ws, 0 => by simp
  | b :: ws, k + 1 => drop_headD_eq_getD ws k

private theorem rpnOuterStep_foldl_done (w revW : Word) (ok stk : Word) :
    ∀ (xs : List Bool) (stepRem : Word),
      xs.foldl (fun acc b => rpnOuterStep b acc (pairWord revW w))
        (pairWord stepRem (pairWord ok (pairWord stk []))) =
        pairWord stepRem (pairWord ok (pairWord stk []))
  | [], _ => rfl
  | b :: xs, stepRem => by
      have hstep : rpnOuterStep b (pairWord stepRem (pairWord ok (pairWord stk []))) (pairWord revW w) =
          pairWord stepRem (pairWord ok (pairWord stk [])) := by
        simp [rpnOuterStep]
      simpa only [List.foldl_cons, hstep] using rpnOuterStep_foldl_done w revW ok stk xs stepRem

private theorem tokCode_ne (k : Nat) :
    (tokCode (k + 3) == []) = false ∧
    (tokCode (k + 3) == [false]) = false ∧
    (tokCode (k + 3) == [true]) = false := by
  simp [tokCode]

private theorem rpnOuterStep_foldl_matches (w revW : Word) :
    ∀ (ts : List Nat) (xs : List Bool) (stepRem : Word) (st : Bool × List Bool),
      ts.length ≤ stepRem.length →
      (encodeRevTokens ts).length ≤ xs.length →
      sndWord (xs.foldl (fun acc b => rpnOuterStep b acc (pairWord revW w))
        (pairWord stepRem (pairWord (if st.1 then [true] else []) (pairWord st.2 (encodeRevTokens ts))))) =
        let fin := ts.foldl (SATCertificate.rpnStep (bitsToNat w)) st
        pairWord (if fin.1 then [true] else []) (pairWord fin.2 [])
  | [], xs, stepRem, st, _, _ => by
      rw [encodeRevTokens, List.map_nil, encodeWordList, rpnOuterStep_foldl_done, sndWord_pairWord]
      rfl
  | tok :: ts, xs, stepRem, st, hlen_sr, hlen_xs => by
      cases xs with
      | nil =>
          simp only [encodeRevTokens, List.map_cons, encodeWordList, pairWord_length, List.length_nil] at hlen_xs
          omega
      | cons b bs =>
          have hne_sr : stepRem.isEmpty = false := by
            cases stepRem with
            | nil => cases hlen_sr
            | cons _ _ => rfl
          have hdef_rr : encodeRevTokens (tok :: ts) = pairWord (tokCode tok) (encodeRevTokens ts) := rfl
          have hne_rr : (encodeRevTokens (tok :: ts)).isEmpty = false := by
            rw [hdef_rr]; exact pairWord_isEmpty_false _ _
          have hlen_sr' : ts.length ≤ stepRem.tail.length := by
            cases stepRem with
            | nil => cases hlen_sr
            | cons _ _ => simp only [List.tail_cons, List.length_cons] at hlen_sr ⊢; omega
          have hlen_xs' : (encodeRevTokens ts).length ≤ bs.length := by
            have hlen_eq : (encodeRevTokens (tok :: ts)).length =
                2 * (tokCode tok).length + (encodeRevTokens ts).length + 1 := by
              rw [hdef_rr, pairWord_length]
            simp only [List.length_cons] at hlen_xs
            omega
          have hstep : rpnOuterStep b (pairWord stepRem (pairWord (if st.1 then [true] else [])
                (pairWord st.2 (encodeRevTokens (tok :: ts))))) (pairWord revW w) =
              pairWord stepRem.tail (pairWord (if (SATCertificate.rpnStep (bitsToNat w) st tok).1 then [true] else [])
                (pairWord (SATCertificate.rpnStep (bitsToNat w) st tok).2 (encodeRevTokens ts))) := by
            simp only [rpnOuterStep, fstWord_pairWord, sndWord_pairWord, hne_sr, hne_rr,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [hdef_rr, fstWord_pairWord, sndWord_pairWord]
            rcases st with ⟨ok, stk⟩
            cases ok with
            | false => simp [rpnStepCore, SATCertificate.rpnStep]
            | true =>
                match tok with
                | 0 => simp [rpnStepCore, SATCertificate.rpnStep, tokCode]
                | 1 => cases stk <;> simp [rpnStepCore, SATCertificate.rpnStep, tokCode]
                | 2 =>
                    cases stk with
                    | nil => simp [rpnStepCore, SATCertificate.rpnStep, tokCode]
                    | cons b1 tl => cases tl <;> simp [rpnStepCore, SATCertificate.rpnStep, tokCode]
                | k + 3 =>
                    obtain ⟨h0, h1, h2⟩ := tokCode_ne k
                    simp only [rpnStepCore, List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
                      h0, h1, h2, fstWord_pairWord, sndWord_pairWord]
                    have hdrop : (dropBits (tokCode (k + 3)).tail.tail w).headD false = (bitsToNat w).testBit k := by
                      simp only [tokCode, List.tail_cons, List.length_replicate, dropBits_eq, testBit_bitsToNat]
                    rw [hdrop]
                    simp only [SATCertificate.rpnStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [List.foldl_cons, hstep]
          dsimp only
          rw [List.foldl_cons]
          exact rpnOuterStep_foldl_matches w revW ts bs stepRem.tail
            (SATCertificate.rpnStep (bitsToNat w) st tok) hlen_sr' hlen_xs'

private theorem tokStep_replicate_true :
    ∀ (k m : Nat),
      (List.replicate k true).foldl SATCertificate.tokStep (0, m, 0, []) = (0, m + k, 0, [])
  | 0, _ => rfl
  | k + 1, m => by
      simp only [List.replicate_succ, List.foldl_cons, SATCertificate.tokStep, ↓reduceIte]
      rw [tokStep_replicate_true k (m + 1)]
      simp only [Prod.mk.injEq, and_true, true_and]
      omega

private theorem tokStep_step_inv (b : Bool) (ph n cur : Nat) (rev : List Nat)
    (hlo : 1 ≤ ph) (hhi : ph ≤ 5) :
    let nst := SATCertificate.tokStep (ph, n, cur, rev) b
    (1 ≤ nst.1 ∧ nst.1 ≤ 5 ∧ nst.2.1 = n) ∨ nst.1 = 6 := by
  match ph with
  | 0 => omega
  | 1 => cases b <;> simp only [SATCertificate.tokStep, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inl ⟨by omega, by omega, trivial⟩
  | 2 => cases b <;> simp only [SATCertificate.tokStep, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inl ⟨by omega, by omega, trivial⟩
  | 3 => cases b <;> simp only [SATCertificate.tokStep, Bool.false_eq_true, ↓reduceIte] <;> exact Or.inl ⟨by omega, by omega, trivial⟩
  | 4 =>
      cases b with
      | false => simp only [SATCertificate.tokStep, Bool.false_eq_true, ↓reduceIte]; exact Or.inr trivial
      | true => simp only [SATCertificate.tokStep, ↓reduceIte]; exact Or.inl ⟨by omega, by omega, trivial⟩
  | 5 =>
      cases b with
      | false =>
          simp only [SATCertificate.tokStep, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : cur < n
          · simp only [hlt, ↓reduceIte]; exact Or.inl ⟨by omega, by omega, trivial⟩
          · simp only [hlt, ↓reduceIte]; exact Or.inr trivial
      | true => simp only [SATCertificate.tokStep, ↓reduceIte]; exact Or.inl ⟨by omega, by omega, trivial⟩
  | _ + 6 => omega

private theorem tokStep_6_stuck :
    ∀ (ys : Word) (n0 cur0 : Nat) (rev0 : List Nat),
      (ys.foldl SATCertificate.tokStep (6, n0, cur0, rev0)).1 ≠ 1
  | [], _, _, _ => by simp only [List.foldl_nil]; decide
  | b' :: bs', n0, cur0, rev0 => by
      simp only [List.foldl_cons, SATCertificate.tokStep]
      cases b' <;> exact tokStep_6_stuck bs' 0 0 []

private theorem tokStep_eq1_preserve_n :
    ∀ (xs : Word) (ph n cur : Nat) (rev : List Nat),
      1 ≤ ph → ph ≤ 5 →
      (xs.foldl SATCertificate.tokStep (ph, n, cur, rev)).1 = 1 →
      (xs.foldl SATCertificate.tokStep (ph, n, cur, rev)).2.1 = n
  | [], _, _, _, _, _, _, _ => rfl
  | b :: bs, ph, n, cur, rev, hlo, hhi, hfin => by
      rw [List.foldl_cons] at hfin ⊢
      rcases hnst : SATCertificate.tokStep (ph, n, cur, rev) b with ⟨p, n', cur', rev'⟩
      rw [hnst] at hfin
      have hinv := tokStep_step_inv b ph n cur rev hlo hhi
      rw [hnst] at hinv
      rcases hinv with ⟨hlo', hhi', hn'⟩ | h6
      · exact (tokStep_eq1_preserve_n bs p n' cur' rev' hlo' hhi' hfin).trans hn'
      · exfalso
        dsimp only at h6
        subst h6
        exact tokStep_6_stuck bs n' cur' rev' hfin

private theorem tokenize_encodeFormula_snd_eq {n : Nat} (f : FiniteSearch.Formula n)
    (h1 : (SATCertificate.tokenize (SATCertificate.encodeFormula f)).1 = 1) :
    (SATCertificate.tokenize (SATCertificate.encodeFormula f)).2.1 = n := by
  simp only [SATCertificate.tokenize, SATCertificate.encodeFormula, SATCertificate.unary,
    List.append_assoc, List.foldl_append, List.foldl_cons, tokStep_replicate_true, Nat.zero_add] at h1 ⊢
  simp only [SATCertificate.tokStep] at h1 ⊢
  exact tokStep_eq1_preserve_n (SATCertificate.encodeBody f) 1 n 0 [] (by omega) (by omega) h1

/-- Exact semantic characterization of `evalRpnW`: `evalRpnW x w = true` iff `x` decodes to an `n`-variable formula satisfied by the `n`-bit assignment `w`. -/
theorem evalRpnW_iff (x w : Word) :
    evalRpnW x w = true ↔
      ∃ (n : Nat) (f : FiniteSearch.Formula n),
        SATCertificate.decodeFormula x = some ⟨n, f⟩ ∧ w.length = n ∧
          f.eval (fun i => w[i.val]?.getD false) = true := by
  obtain ⟨ph, n, cur, rev, htok_eq, hwSt⟩ := tokenizeWState_matches x
  have hph_eq : fstWord (tokenizeWState x) = phCode ph := by
    simp only [hwSt, packTokSt, fstWord_pairWord]
  have hnW_eq : fstWord (sndWord (tokenizeWState x)) = List.replicate n true := by
    simp only [hwSt, packTokSt, fstWord_pairWord, sndWord_pairWord]
  have hrevW_eq : sndWord (sndWord (sndWord (sndWord (tokenizeWState x)))) = encodeRevTokens rev := by
    simp only [hwSt, packTokSt, sndWord_pairWord]
  have hph_iff : (phCode ph == [false]) = true ↔ ph = 1 := by
    match ph with
    | 1 => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | 0 | 2 | 3 | 4 | 5 => simp only [phCode]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
    | _ + 6 => simp only [phCode]; exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  have hlen_iff : (SATCertificate.unary w.length == List.replicate n true ++ [false]) = true ↔ w.length = n := by
    rw [beq_iff_eq]
    refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
    have hl := congrArg List.length h
    simp only [SATCertificate.unary, List.length_append, List.length_replicate, List.length_singleton] at hl
    exact Nat.succ.inj hl
  have hrev_len : rev.length ≤ (encodeRevTokens rev).length := by
    simpa only [encodeRevTokens, List.length_map] using length_le_encodeWordList (rev.map tokCode)
  have hrpn_eq : rpnFold (encodeRevTokens rev) w =
      let fin := rev.foldl (SATCertificate.rpnStep (bitsToNat w)) (true, [])
      pairWord (if fin.1 then [true] else []) (pairWord fin.2 []) :=
    rpnOuterStep_foldl_matches w (encodeRevTokens rev) rev (encodeRevTokens rev)
      (encodeRevTokens rev) (true, []) hrev_len (le_refl _)
  have heval_iff : evalRpnW x w = true ↔
      (SATCertificate.tokenize x).1 = 1 ∧ w.length = (SATCertificate.tokenize x).2.1 ∧
        SATCertificate.evalFormulaNat x (bitsToNat w) = some true := by
    dsimp only [evalRpnW]
    rw [hph_eq, hnW_eq, hrevW_eq, hrpn_eq]
    by_cases hp : phCode ph = [false]
    · have hpt : ph = 1 := hph_iff.mp (beq_iff_eq.mpr hp)
      by_cases hl : SATCertificate.unary w.length = List.replicate n true ++ [false]
      · have hlt : w.length = n := hlen_iff.mp (beq_iff_eq.mpr hl)
        have hcond : ((phCode ph == [false]) && (SATCertificate.unary w.length == List.replicate n true ++ [false])) = true := by
          simp only [hp, hl, beq_self_eq_true, Bool.and_self]
        rw [hcond]
        simp only [↓reduceIte, htok_eq, hpt, hlt, true_and, SATCertificate.evalFormulaNat]
        rcases hr : rev.foldl (SATCertificate.rpnStep (bitsToNat w)) (true, []) with ⟨ok, stk⟩
        cases ok with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, reduceCtorEq]
        | true =>
            simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.not_false, Bool.true_and, beq_iff_eq]
            refine ⟨fun hstk => by rw [hstk], fun hopt => ?_⟩
            cases stk with
            | nil => cases hopt
            | cons b tl =>
                cases tl with
                | nil => injection hopt with hb; subst hb; rfl
                | cons _ _ => cases hopt
      · have hne_l : (SATCertificate.unary w.length == List.replicate n true ++ [false]) = false :=
          Bool.eq_false_iff.mpr fun h => hl (beq_iff_eq.mp h)
        have hne_w : w.length ≠ n := fun h => hl (beq_iff_eq.mp (hlen_iff.mpr h))
        simp only [hp, beq_self_eq_true, hne_l, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          htok_eq, hne_w, false_and, and_false]
    · have hne_p : (phCode ph == [false]) = false :=
        Bool.eq_false_iff.mpr fun h => hp (beq_iff_eq.mp h)
      have hne_1 : ph ≠ 1 := fun h => hp (beq_iff_eq.mp (hph_iff.mpr h))
      simp only [hne_p, Bool.false_and, Bool.false_eq_true, ↓reduceIte, htok_eq, hne_1, false_and]
  rw [heval_iff, SATCertificate.evalFormulaNat_eq]
  have hassign_fn : ∀ (n' : Nat), (fun i : Fin n' => (bitsToNat w).testBit i.val) = (fun i : Fin n' => w[i.val]?.getD false) :=
    fun _ => funext fun i => by rw [testBit_bitsToNat, drop_headD_eq_getD]
  constructor
  · rintro ⟨ht1, hlen, hsat⟩
    rcases hd : SATCertificate.decodeFormula x with _ | ⟨n', f⟩
    · simp only [hd, reduceCtorEq] at hsat
    · simp only [hd, Option.some.injEq] at hsat
      have hx : x = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hd
      have ht2 : (SATCertificate.tokenize x).2.1 = n' := by
        rw [hx]; exact tokenize_encodeFormula_snd_eq f (hx ▸ ht1)
      refine ⟨n', f, rfl, hlen.trans ht2, ?_⟩
      rwa [← hassign_fn n']
  · rintro ⟨n', f, hd, hlen, hev⟩
    have hx := SATCertificate.decodeFormula_sound hd
    have hevNat : SATCertificate.evalFormulaNat x (bitsToNat w) = some true := by
      rw [SATCertificate.evalFormulaNat_eq, hd]; simp only [hassign_fn n', hev]
    have htok1 : (SATCertificate.tokenize x).1 = 1 := by
      dsimp only [SATCertificate.evalFormulaNat] at hevNat
      by_cases h1 : (SATCertificate.tokenize x).1 = 1
      · exact h1
      · simp only [h1, ↓reduceIte, reduceCtorEq] at hevNat
    have htok2 : (SATCertificate.tokenize x).2.1 = n' := by
      rw [hx]; exact tokenize_encodeFormula_snd_eq f (hx ▸ htok1)
    exact ⟨htok1, htok2 ▸ hlen, by simpa only [SATCertificate.evalFormulaNat_eq, hd, hassign_fn n', Option.some.injEq] using hev⟩

/-- Pure `FNP` SAT witness search problem (`satSearchProblem : VerifiableSearchProblem`). -/
def satSearchProblem : VerifiableSearchProblem where
  rel x w := evalRpnW x w = true
  verify := evalRpnW
  verify_poly := polyTimeFn_evalRpnW
  verify_spec _ _ := Iff.rfl
  polyBound := ⟨1, 1, fun x w hw => by
    obtain ⟨n, f, hd, hlen, _⟩ := (evalRpnW_iff x w).mp hw
    have hx := SATCertificate.decodeFormula_sound hd
    have hnx : n + 1 ≤ x.length := by
      rw [hx, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
      omega
    simp only [Nat.one_mul, Nat.pow_one]
    omega⟩

/-- SAT decision search (`rel x ans ↔ ans = [satWord x]`). -/
def satDecisionSearch : TotalSearchProblem where
  rel x ans := ans = [SATCertificate.satWord x]
  total x := ⟨[SATCertificate.satWord x], rfl⟩
  polyBound := ⟨1, 0, fun x y hy => by subst hy; simp⟩

/-- Totalized SAT witness search (`tagRight assign` if `satWord x`, else `tagLeft []`). -/
def satWitnessTotalSearch : TotalSearchProblem where
  rel x w :=
    (SATCertificate.satWord x = true ∧ ∃ assign, w = tagRight assign ∧ evalRpnW x assign = true) ∨
      (SATCertificate.satWord x = false ∧ w = tagLeft [])
  total x := by
    by_cases hs : SATCertificate.satWord x = true
    · rcases hd : SATCertificate.decodeFormula x with _ | ⟨n, f⟩
      · simp [SATCertificate.satWord, hd] at hs
      · have hsat : FiniteSearch.Satisfiable f := by
          obtain rfl := SATCertificate.decodeFormula_sound hd
          exact (SATCertificate.satWord_encodeFormula_iff f).mp hs
        obtain ⟨assign, ha⟩ := hsat
        let w : Word := (List.finRange n).map assign
        have hw_len : w.length = n := by simp [w]
        have hev : f.eval (fun i => w[i.val]?.getD false) = true := by
          have hfn : (fun i : Fin n => w[i.val]?.getD false) = assign := by
            funext i
            have hi : i.val < w.length := by rw [hw_len]; exact i.isLt
            simp [w, List.getElem?_eq_getElem hi]
          rw [hfn]; exact ha
        exact ⟨tagRight w, Or.inl ⟨hs, w, rfl, (evalRpnW_iff x w).mpr ⟨n, f, hd, hw_len, hev⟩⟩⟩
    · exact ⟨tagLeft [], Or.inr ⟨Bool.eq_false_iff.mpr hs, rfl⟩⟩
  polyBound := ⟨2, 1, fun x w hw => by
    rcases hw with ⟨_, assign, rfl, hev⟩ | ⟨_, rfl⟩
    · obtain ⟨n, f, hd, hlen, _⟩ := (evalRpnW_iff x assign).mp hev
      have hx := SATCertificate.decodeFormula_sound hd
      have hnx : n + 1 ≤ x.length := by
        rw [hx, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
        omega
      simp only [tagRight, List.length_cons, Nat.pow_one]; omega
    · simp only [tagLeft, List.length_cons, List.length_nil, Nat.pow_one]; omega⟩

/-- If the total SAT-or-UNSAT witness search problem lies in `FP`, then `SATCertificate.satWord` is decidable in `PolyTimeFn`. -/
theorem satWitnessTotalSearch_inFP_implies_satWord_inFP
    (h : InFP satWitnessTotalSearch.toSearchProblem) :
    ∃ L : Word → Bool, PolyTimeFn (fun x => [L x]) ∧ ∀ x, L x = SATCertificate.satWord x := by
  rcases h with ⟨f, hf, hsol⟩
  refine ⟨fun x => evalRpnW x (f x).tail, ?_, fun x => ?_⟩
  · exact polyTimeFn_comp2_bool polyTimeFn_evalRpnW polyTimeFn_id (polyTimeFn_tailW_of hf)
  · rcases hsol x with ⟨hs, assign, hfx, hev⟩ | ⟨hns, hfx⟩
    · simp [hs, hfx, tagRight, hev]
    · simp only [hns, hfx, tagLeft, List.tail_cons]
      by_contra he
      have ht : evalRpnW x [] = true := Bool.eq_true_of_not_eq_false he
      obtain ⟨n, φ, hd, hlen, hsat⟩ := (evalRpnW_iff x []).mp ht
      have hsat_true : SATCertificate.satWord x = true := by
        have hx := SATCertificate.decodeFormula_sound hd
        rw [hx, SATCertificate.satWord_encodeFormula_iff]
        exact ⟨fun _ => false, by simpa using hsat⟩
      rw [hns] at hsat_true
      cases hsat_true

private theorem option_bool_match_ne_singleton (o : Option Bool) (b : Bool) :
    (match o with | none => [] | some outb => [outb]) ≠ [b] ↔ o ≠ some b := by
  cases o <;> cases b <;> simp

private theorem coded_index_of_enumerate {w e c k : Nat}
    (h : CodedClockedFamily.enumerate w = (e, c, k)) :
    CodedClockedFamily.index e c k = w := by
  have hpair : CodedClockedFamily.index
      (CodedClockedFamily.enumerate w).1
      (CodedClockedFamily.enumerate w).2.1
      (CodedClockedFamily.enumerate w).2.2 = w := by
    unfold CodedClockedFamily.index CodedClockedFamily.enumerate
    rw [Nat.pair_unpair, Nat.pair_unpair]
  simpa [h] using hpair

/-- **Uniform SAT Refuter Embedding (`satRefute_embeds_gst_refuter`):**
Every `UniformSATRefuter` `BinaryMachine` candidate `w : Nat` embeds via `WordExpr.simBinary` into a
well-formed candidate `(d, M_w)` of `searchNegDeg d satDecisionSearch.toSearchProblem` such that any local
defect (`hasLocalDefect w xs = true`) produces an explicit `y ∈ gstRefuterCandidates w m` refuting BOTH
`CodedClockedFamily.run w y = some (satWord y)` AND `(searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y [])`
(explicit constructive embedding, zero custom axioms). -/
theorem satRefute_embeds_gst_refuter (w : Nat) :
    ∃ (d : Nat) (M_w : Word),
      isWellFormedImplCand M_w = true ∧
      (∀ y : Word, (searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y []) ↔
        CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y)) ∧
      (∀ m : Nat, (∃ xs : Word, xs.length = m ∧ UniformSATRefuter.hasLocalDefect w xs = true) →
        ∃ y ∈ UniformSATRefuter.gstRefuterCandidates w m,
          y.length ≤ (UniformSATRefuter.defectFormulaWord w m).length ∧
          CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y) ∧
          (searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y [])) := by
  rcases h_enum : CodedClockedFamily.enumerate w with ⟨e, c, k⟩
  have hw_idx : CodedClockedFamily.index e c k = w := coded_index_of_enumerate h_enum
  clear h_enum
  have hbud : PolyTimeFn (fun z => List.replicate (c * ((fstWord z).length + 1) ^ k) true) := by
    by_cases hc : c = 0
    · simpa only [hc, Nat.zero_mul, List.replicate_zero] using polyTimeFn_const []
    · have hpb := polyTimeFn_polyBudget_of (polyTimeFn_const (List.replicate (c - 1) true)) polyTimeFn_fst k
      have hlen : (List.replicate (c - 1) true).length + 1 = c := by
        simp only [List.length_replicate]; omega
      simpa only [hlen] using hpb
  have hsim := polyTimeFn_simBinary (polyTimeFn_const (natToBits e)) polyTimeFn_fst hbud
  rcases hsim with ⟨wb⟩
  obtain ⟨d, hd⟩ : ∃ d : Nat, d = max wb.deg 1 := ⟨max wb.deg 1, rfl⟩
  obtain ⟨M_w, hMw⟩ : ∃ M_w : Word, M_w = encodeImplCand (.const []) wb.prog wb.coeff :=
    ⟨encodeImplCand (.const []) wb.prog wb.coeff, rfl⟩
  have hwf_M : isWellFormedImplCand M_w = true := by
    rw [hMw]
    exact isWellFormedImplCand_encode _ _ _
  have hiff : ∀ y : Word,
      (searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y []) ↔
        CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y) := by
    intro y
    have hrun : CodedClockedFamily.run w y =
        BinaryMachine.evaluate (BinaryMachine.decodeProgram e) y (c * (y.length + 1) ^ k) := by
      rw [← hw_idx, CodedClockedFamily.run_index, BinaryMachine.evalCode]
    have hle_d : wb.deg ≤ d := by rw [hd]; exact le_max_left _ _
    have hmargin : wb.coeff * ((pairWord y []).length + 1) ^ wb.deg + 0 ≤
        (wb.coeff + 1) * ((pairWord y []).length + 1) ^ d := by
      have hpow : ((pairWord y []).length + 1) ^ wb.deg ≤ ((pairWord y []).length + 1) ^ d :=
        Nat.pow_le_pow_right (by omega) hle_d
      have hmul : wb.coeff * ((pairWord y []).length + 1) ^ wb.deg ≤
          wb.coeff * ((pairWord y []).length + 1) ^ d := Nat.mul_le_mul_left _ hpow
      have hmul2 : wb.coeff * ((pairWord y []).length + 1) ^ d ≤
          (wb.coeff + 1) * ((pairWord y []).length + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨r, hr, _, _⟩ := polyWitness_eval_margin wb (pairWord y []) hmargin
    have hwb_spec : evalCodeBounded wb.coeff d (encodeExpr wb.prog) (pairWord y []) =
        match CodedClockedFamily.run w y with
        | none => []
        | some outb => [outb] := by
      dsimp only [evalCodeBounded]
      rw [decodeExpr_encodeExpr]
      dsimp only
      rw [hr]
      dsimp only
      rw [List.length_replicate, bitsToNat_natToBits, fstWord_pairWord, ← hrun]
    have hrel_eq : (searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y []) ↔
        evalCodeBounded wb.coeff d (encodeExpr wb.prog) (pairWord y []) ≠
          [SATCertificate.satWord y] := by
      rw [hMw]
      dsimp only [searchNegDeg, searchImplDeg]
      rw [isWellFormedImplCand_encode]
      dsimp only [encodeImplCand, botSearch, satDecisionSearch]
      simp only [↓reduceIte, fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord,
        List.length_replicate, true_and]
    rw [hrel_eq, hwb_spec]
    exact option_bool_match_ne_singleton _ _
  refine ⟨d, M_w, hwf_M, hiff, fun m hdef => ?_⟩
  obtain ⟨y, hy, hlen, hne⟩ := UniformSATRefuter.gst_self_reduction_refuter hdef
  exact ⟨y, hy, hlen, hne, (hiff y).mpr hne⟩

/-! ### Part 4.5: `TFNPUniversalQ4` Bridge (`tfnpZeroSearchProblem`, `vProgPPP`, and `switchedOracleNat`) -/

section TFNPBridge

/-- Little-endian `bitsToNat w` is strictly less than `2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow : ∀ w : Word, bitsToNat w < 2 ^ w.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt_two_pow bs
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Any `n ≤ 2 ^ K` has binary encoding length `(natToBits n).length ≤ K + 1`. -/
theorem natToBits_length_le_of_le_pow :
    ∀ (K n : Nat), n ≤ 2 ^ K → (natToBits n).length ≤ K + 1
  | 0, n, hn => by
      have h1 : n = 0 ∨ n = 1 := by simp only [Nat.pow_zero] at hn; omega
      rcases h1 with rfl | rfl <;> simp [natToBits]
  | K + 1, 0, _ => by simp [natToBits]
  | K + 1, n + 1, hn => by
      have ih := natToBits_length_le_of_le_pow K ((n + 1) / 2) (by
        simp only [Nat.pow_succ] at hn; omega)
      rw [natToBits, List.length_cons]
      omega

/-- Appending a most-significant bit `b` adds `2 ^ w.length * (if b then 1 else 0)` to `bitsToNat w`. -/
theorem bitsToNat_append_bit (w : Word) (b : Bool) :
    bitsToNat (w ++ [b]) = bitsToNat w + 2 ^ w.length * (if b then 1 else 0) := by
  induction w with
  | nil => simp [bitsToNat]
  | cons a as ih =>
      simp only [List.cons_append, bitsToNat, List.length_cons, ih, Nat.pow_succ]
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> omega

/-- Low-bit / high-tail decomposition `bitsToNat w = headBit + 2 * bitsToNat w.tail`. -/
theorem bitsToNat_tail_eq (w : Word) :
    bitsToNat w = (if w.headD false then 1 else 0) + 2 * bitsToNat w.tail := by
  cases w <;> rfl

/-- Splitting `w` at bit index `k` satisfies `bitsToNat (w.take k) + 2^k * bitsToNat (w.drop k) = bitsToNat w`. -/
theorem bitsToNat_eq_mod_add_div (w : Word) :
    ∀ k : Nat, bitsToNat (w.take k) + 2 ^ k * bitsToNat (w.drop k) = bitsToNat w
  | 0 => by simp only [List.take_zero, List.drop_zero, bitsToNat, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | k + 1 => by
      cases w with
      | nil => simp only [List.take_nil, List.drop_nil, bitsToNat, Nat.mul_zero, Nat.add_zero]
      | cons b bs =>
          simp only [List.take_succ_cons, List.drop_succ_cons, bitsToNat, Nat.pow_succ]
          have h := bitsToNat_eq_mod_add_div bs k
          have hmul : 2 ^ k * 2 * bitsToNat (bs.drop k) = 2 * (2 ^ k * bitsToNat (bs.drop k)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ k)]
          omega

/-- Recurrence for `bitsToNat (w.take (k + 1))` adding bit `k` at weight `2^k`. -/
theorem bitsToNat_take_succ :
    ∀ (w : Word) (k : Nat),
      bitsToNat (w.take (k + 1)) =
        bitsToNat (w.take k) + 2 ^ k * (if (w.drop k).headD false then 1 else 0)
  | [], _ => by simp only [List.take_nil, List.drop_nil, List.headD_nil, bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  | _ :: _, 0 => by simp only [List.take_succ_cons, List.take_zero, List.drop_zero, List.headD_cons, bitsToNat, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  | b :: bs, k + 1 => by
      have ih := bitsToNat_take_succ bs k
      simp only [List.take_succ_cons, List.drop_succ_cons, bitsToNat, Nat.pow_succ, ih]
      have hmul : 2 ^ k * 2 * (if (bs.drop k).headD false then 1 else 0) =
          2 * (2 ^ k * (if (bs.drop k).headD false then 1 else 0)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ k)]
      omega

/-- `natToBits n = [true]` iff `n = 1`. -/
theorem natToBits_eq_singleton_true_iff (n : Nat) : natToBits n = [true] ↔ n = 1 := by
  constructor
  · intro h
    have := congrArg bitsToNat h
    rw [bitsToNat_natToBits] at this
    simpa only [bitsToNat, Nat.mul_zero, Nat.add_zero, ↓reduceIte] using this
  · intro h; subst h; rw [natToBits]; simp only [Nat.zero_add, decide_true]; rw [show 1 / 2 = 0 from rfl, natToBits]

/-- `PolyTimeFn` closure under extracting the defaulted head Boolean `[(f x).headD false]`. -/
theorem polyTimeFn_headBool_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => [(f x).headD false]) :=
  (polyTimeFn_iteBool (polyTimeFn_isNil_of hf) (polyTimeFn_const [false])
    (polyTimeFn_headBit_of hf)).of_eq fun x => by
    cases f x <;> rfl

/-- Any 3-ary Boolean combination `g (p1 x) (p2 x) (p3 x)` of `PolyTimeFn` predicates stays in `PolyTimeFn`. -/
theorem polyTimeFn_bool3 {p1 p2 p3 : Word → Bool}
    (h1 : PolyTimeFn (fun x => [p1 x]))
    (h2 : PolyTimeFn (fun x => [p2 x]))
    (h3 : PolyTimeFn (fun x => [p3 x]))
    (g : Bool → Bool → Bool → Bool) :
    PolyTimeFn (fun x => [g (p1 x) (p2 x) (p3 x)]) := by
  have h11 : PolyTimeFn (fun x => [g true true (p3 x)]) :=
    (polyTimeFn_iteBool h3 (polyTimeFn_const [g true true true]) (polyTimeFn_const [g true true false])).of_eq
      fun x => by cases p3 x <;> rfl
  have h10 : PolyTimeFn (fun x => [g true false (p3 x)]) :=
    (polyTimeFn_iteBool h3 (polyTimeFn_const [g true false true]) (polyTimeFn_const [g true false false])).of_eq
      fun x => by cases p3 x <;> rfl
  have h01 : PolyTimeFn (fun x => [g false true (p3 x)]) :=
    (polyTimeFn_iteBool h3 (polyTimeFn_const [g false true true]) (polyTimeFn_const [g false true false])).of_eq
      fun x => by cases p3 x <;> rfl
  have h00 : PolyTimeFn (fun x => [g false false (p3 x)]) :=
    (polyTimeFn_iteBool h3 (polyTimeFn_const [g false false true]) (polyTimeFn_const [g false false false])).of_eq
      fun x => by cases p3 x <;> rfl
  have h1_ : PolyTimeFn (fun x => [g true (p2 x) (p3 x)]) :=
    (polyTimeFn_iteBool h2 h11 h10).of_eq fun x => by cases p2 x <;> rfl
  have h0_ : PolyTimeFn (fun x => [g false (p2 x) (p3 x)]) :=
    (polyTimeFn_iteBool h2 h01 h00).of_eq fun x => by cases p2 x <;> rfl
  exact (polyTimeFn_iteBool h1 h1_ h0_).of_eq fun x => by cases p1 x <;> rfl

private def revStep (b : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let rev := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (b :: rev)

/-- Word reversal `List.reverse` is in `PolyTimeFn`. -/
theorem polyTimeFn_reverse : PolyTimeFn (fun w => w.reverse) := by
  have hstep : PolyTimeFn (fun p =>
      revStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := polyTimeFn_fst_of polyTimeFn_snd
    have hrem := polyTimeFn_fst_of hacc
    have hrev := polyTimeFn_snd_of hacc
    have hremIsNil := polyTimeFn_isNil_of hrem
    have hcons : PolyTimeFn (fun p => ((fstWord p).headD false) :: sndWord (fstWord (sndWord p))) := by
      exact (polyTimeFn_iteBool (polyTimeFn_headBool_of polyTimeFn_fst)
        (polyTimeFn_consBit_of hrev true) (polyTimeFn_consBit_of hrev false)).of_eq fun p => by
        cases (fstWord p).headD false <;> rfl
    have hnext := polyTimeFn_pair (polyTimeFn_tailW_of hrem) hcons
    exact (polyTimeFn_iteBool hremIsNil hacc hnext).of_eq fun p => by
      simp only [revStep]
  have hloop := polyTimeFn_loopBits_bounded polyTimeFn_id
    (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])) hstep
    (fun u acc => ∃ rem rev, acc = pairWord rem rev ∧ rem.length + rev.length ≤ u.length)
    3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u b acc ⟨rem, rev, heq, hlen⟩ => by
      subst heq
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, Nat.pow_one]; omega
      · simp only [revStep, fstWord_pairWord, sndWord_pairWord]
        cases hrem : rem with
        | nil => exact ⟨[], rev, rfl, by simpa [hrem] using hlen⟩
        | cons x xs =>
            exact ⟨xs, b :: rev, by simp [hrem], by simp only [hrem, List.length_cons] at hlen ⊢; omega⟩)
  have hspec : ∀ (u bs rem rev : Word), rem.length = bs.length →
      bs.foldl (fun a b => revStep b a u) (pairWord rem rev) = pairWord [] (bs.reverse ++ rev) := by
    intro u bs
    induction bs with
    | nil =>
        intro rem rev hlen
        cases rem with
        | nil => simp
        | cons _ _ => simp at hlen
    | cons b bs ih =>
        intro rem rev hlen
        cases rem with
        | nil => simp at hlen
        | cons r rs =>
            rw [List.foldl_cons]
            have hstep1 : revStep b (pairWord (r :: rs) rev) u = pairWord rs (b :: rev) := by
              simp only [revStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [hstep1, ih rs (b :: rev) (Nat.succ.inj hlen)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (polyTimeFn_snd_of hloop).of_eq fun u => by
    rw [hspec u u u [] rfl, sndWord_pairWord, List.append_nil]

/-- `PolyTimeFn` closure under `List.reverse`. -/
theorem polyTimeFn_reverse_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => (f x).reverse) :=
  polyTimeFn_comp polyTimeFn_reverse hf

private def maskFalseStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (false :: out)

/-- Replacing every bit of `w` with `false` (preserving length) is in `PolyTimeFn`. -/
theorem polyTimeFn_maskFalse : PolyTimeFn (fun w => List.replicate w.length false) := by
  have hstep : PolyTimeFn (fun p =>
      maskFalseStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := polyTimeFn_fst_of polyTimeFn_snd
    have hrem := polyTimeFn_fst_of hacc
    have hout := polyTimeFn_snd_of hacc
    exact (polyTimeFn_iteBool (polyTimeFn_isNil_of hrem) hacc
      (polyTimeFn_pair (polyTimeFn_tailW_of hrem) (polyTimeFn_consBit_of hout false))).of_eq fun p => by
      simp only [maskFalseStep]
  have hloop := polyTimeFn_loopBits_bounded polyTimeFn_id
    (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length)
    3 1
    (fun u => ⟨u, [], rfl, Nat.le_refl _⟩)
    (fun u b acc ⟨rem, out, heq, hlen⟩ => by
      subst heq
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, Nat.pow_one]; omega
      · simp only [maskFalseStep, fstWord_pairWord, sndWord_pairWord]
        cases hrem : rem with
        | nil => exact ⟨[], out, rfl, by simpa only [hrem] using hlen⟩
        | cons _ xs => exact ⟨xs, false :: out, rfl, by simp only [hrem, List.length_cons] at hlen ⊢; omega⟩)
  have hspec : ∀ (u bs rem out : Word), rem.length = bs.length →
      bs.foldl (fun a b => maskFalseStep b a u) (pairWord rem out) =
        pairWord [] (List.replicate bs.length false ++ out) := by
    intro u bs
    induction bs with
    | nil =>
        intro rem out hlen
        cases rem with
        | nil => rfl
        | cons _ _ => cases hlen
    | cons _ bs ih =>
        intro rem out hlen
        cases rem with
        | nil => cases hlen
        | cons hd rs =>
            rw [List.foldl_cons]
            have hstep1 : maskFalseStep false (pairWord (hd :: rs) out) u = pairWord rs (false :: out) := by
              simp only [maskFalseStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            have hstep_b : ∀ bit, maskFalseStep bit (pairWord (hd :: rs) out) u =
                maskFalseStep false (pairWord (hd :: rs) out) u := fun _ => rfl
            rw [hstep_b, hstep1, ih rs (false :: out) (Nat.succ.inj hlen)]
            rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
  exact (polyTimeFn_snd_of hloop).of_eq fun u => by
    rw [hspec u u u [] rfl, sndWord_pairWord, List.append_nil]

/-- `PolyTimeFn` closure under producing `List.replicate (f x).length false`. -/
theorem polyTimeFn_maskFalse_of {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (fun x => List.replicate (f x).length false) :=
  polyTimeFn_comp polyTimeFn_maskFalse hf

/-- Comparing word lengths `decide (|fstWord u| ≤ |sndWord u|)` is in `PolyTimeFn`. -/
theorem polyTimeFn_lenLe :
    PolyTimeFn (fun u => [decide ((fstWord u).length ≤ (sndWord u).length)]) := by
  have hstep : PolyTimeFn (fun p => (fstWord (sndWord p)).tail) :=
    polyTimeFn_tailW_of (polyTimeFn_fst_of polyTimeFn_snd)
  have hloop := polyTimeFn_loopBits_bounded (stepFn := fun _ acc _ => acc.tail)
    polyTimeFn_snd polyTimeFn_fst hstep
    (fun u acc => acc.length ≤ u.length) 1 1
    (fun u => fstWord_length_le u)
    (fun u _ acc hlen => ⟨by simp only [Nat.one_mul, Nat.pow_one]; omega, by
      cases acc with
      | nil => exact Nat.zero_le _
      | cons _ _ => simp only [List.tail_cons, List.length_cons] at hlen ⊢; omega⟩)
  have hfold : ∀ (bs a : Word), bs.foldl (fun acc _ => acc.tail) a = a.drop bs.length := by
    intro bs
    induction bs with
    | nil => intro a; rfl
    | cons _ bs ih =>
        intro a
        rw [List.foldl_cons, ih]
        cases a with
        | nil => simp only [List.drop_nil, List.tail_nil]
        | cons _ _ => simp only [List.length_cons, List.drop_succ_cons, List.tail_cons]
  exact (polyTimeFn_isNil_of hloop).of_eq fun u => by
    rw [hfold (sndWord u) (fstWord u)]
    by_cases hle : (fstWord u).length ≤ (sndWord u).length
    · have hnil : (fstWord u).drop (sndWord u).length = [] := List.drop_eq_nil_of_le hle
      simp only [hle, hnil, List.isEmpty_nil, decide_true]
    · have hne : (fstWord u).drop (sndWord u).length ≠ [] := by
        intro hn; exact hle (List.drop_eq_nil_iff.mp hn)
      cases hd : (fstWord u).drop (sndWord u).length with
      | nil => exact absurd hd hne
      | cons _ _ => simp only [hle, List.isEmpty_cons, decide_false]

private def packAddSt (xr yr c rev : Word) : Word :=
  pairWord (pairWord xr yr) (pairWord c rev)

private def addBitStep (_ : Bool) (acc _ : Word) : Word :=
  let xy := fstWord acc
  let cr := sndWord acc
  let xr := fstWord xy
  let yr := sndWord xy
  let c := fstWord cr
  let rev := sndWord cr
  if xr.isEmpty && yr.isEmpty && c.isEmpty then acc
  else
    let bx := xr.headD false
    let by_ := yr.headD false
    let bc := c.headD false
    let sumBit := xor bx (xor by_ bc)
    let nextC := if (bx && by_) || (bc && (bx || by_)) then [true] else []
    packAddSt xr.tail yr.tail nextC (sumBit :: rev)

/-- Ripple-carry little-endian binary addition on `Word`. -/
def addW (x y : Word) : Word :=
  let xs := x ++ List.replicate y.length false ++ [false]
  let st := xs.foldl (fun a b => addBitStep b a (pairWord x y)) (packAddSt x y [] [])
  (sndWord (sndWord st)).reverse

private theorem addBitStep_foldl_congr :
    ∀ (xs₁ xs₂ : Word) (a b init : Word), xs₁.length = xs₂.length →
      xs₁.foldl (fun acc bit => addBitStep bit acc a) init =
        xs₂.foldl (fun acc bit => addBitStep bit acc b) init
  | [], [], _, _, init, _ => rfl
  | _ :: _, [], _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, h => by simp at h
  | b1 :: t1, b2 :: t2, a, b, init, h => by
      rw [List.foldl_cons, List.foldl_cons]
      have hs : addBitStep b1 init a = addBitStep b2 init b := rfl
      rw [hs]
      exact addBitStep_foldl_congr t1 t2 a b _ (by simpa using h)

/-- Binary addition `addW` is in `PolyTimeFn` on paired words. -/
theorem polyTimeFn_addW : PolyTimeFn (fun u => addW (fstWord u) (sndWord u)) := by
  have hxs : PolyTimeFn (fun u => fstWord u ++ List.replicate (sndWord u).length false ++ [false]) :=
    polyTimeFn_append (polyTimeFn_append polyTimeFn_fst (polyTimeFn_maskFalse_of polyTimeFn_snd))
      (polyTimeFn_const [false])
  have hinit : PolyTimeFn (fun u => packAddSt (fstWord u) (sndWord u) [] []) :=
    polyTimeFn_pair (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd)
      (polyTimeFn_pair (polyTimeFn_const []) (polyTimeFn_const []))
  have hstep : PolyTimeFn (fun p =>
      addBitStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accF : Word → Word := fun p => fstWord (sndWord p)
    have hacc : PolyTimeFn accF := polyTimeFn_fst_of polyTimeFn_snd
    have hxy := polyTimeFn_fst_of hacc
    have hcr := polyTimeFn_snd_of hacc
    have hxr := polyTimeFn_fst_of hxy
    have hyr := polyTimeFn_snd_of hxy
    have hc := polyTimeFn_fst_of hcr
    have hrev := polyTimeFn_snd_of hcr
    let xrF : Word → Word := fun p => fstWord (fstWord (accF p))
    let yrF : Word → Word := fun p => sndWord (fstWord (accF p))
    let cF : Word → Word := fun p => fstWord (sndWord (accF p))
    have hdone : PolyTimeFn (fun p => [(xrF p).isEmpty && (yrF p).isEmpty && (cF p).isEmpty]) :=
      polyTimeFn_bool3 (polyTimeFn_isNil_of hxr) (polyTimeFn_isNil_of hyr) (polyTimeFn_isNil_of hc)
        (fun a b c => a && b && c)
    have hbx := polyTimeFn_headBool_of hxr
    have hby := polyTimeFn_headBool_of hyr
    have hbc := polyTimeFn_headBool_of hc
    have hsumBit : PolyTimeFn (fun p => [xor ((xrF p).headD false) (xor ((yrF p).headD false) ((cF p).headD false))]) :=
      polyTimeFn_bool3 hbx hby hbc (fun bx by_ bc => xor bx (xor by_ bc))
    have hnextC_cond : PolyTimeFn (fun p =>
        let bx := (xrF p).headD false
        let by_ := (yrF p).headD false
        let bc := (cF p).headD false
        [(bx && by_) || (bc && (bx || by_))]) :=
      polyTimeFn_bool3 hbx hby hbc (fun bx by_ bc => (bx && by_) || (bc && (bx || by_)))
    have hnextC := polyTimeFn_iteBool hnextC_cond (polyTimeFn_const [true]) (polyTimeFn_const [])
    have hnewRev := polyTimeFn_iteBool hsumBit (polyTimeFn_consBit_of hrev true) (polyTimeFn_consBit_of hrev false)
    have hpack := polyTimeFn_pair (polyTimeFn_pair (polyTimeFn_tailW_of hxr) (polyTimeFn_tailW_of hyr))
      (polyTimeFn_pair hnextC hnewRev)
    exact (polyTimeFn_iteBool hdone hacc hpack).of_eq fun p => by
      by_cases hd : ((xrF p).isEmpty && (yrF p).isEmpty && (cF p).isEmpty) = true
      · simp only [addBitStep, accF, xrF, yrF, cF, hd, ↓reduceIte]
      · simp only [addBitStep, accF, xrF, yrF, cF, hd, Bool.false_eq_true, ↓reduceIte, packAddSt]
        cases (xrF p).headD false <;> cases (yrF p).headD false <;> cases (cF p).headD false <;> rfl
  have bool_len1 : ∀ c : Bool, (if c then [true] else []).length ≤ 1 := by
    intro c; cases c <;> [exact Nat.zero_le 1; exact Nat.le_refl 1]
  have addBitStep_inv : ∀ (u : Word) (b : Bool) (xr yr c rev : Word),
      2 * (xr.length + yr.length) + c.length + rev.length ≤ 4 * u.length →
      c.length ≤ 1 →
      ∃ xr' yr' c' rev',
        addBitStep b (packAddSt xr yr c rev) u = packAddSt xr' yr' c' rev' ∧
        2 * (xr'.length + yr'.length) + c'.length + rev'.length ≤ 4 * u.length ∧
        c'.length ≤ 1 := by
    intro u b xr yr c rev hlen hc1
    simp only [addBitStep, packAddSt, fstWord_pairWord, sndWord_pairWord]
    by_cases hdone : xr.isEmpty && yr.isEmpty && c.isEmpty
    · simp only [hdone, ↓reduceIte]
      exact ⟨xr, yr, c, rev, rfl, hlen, hc1⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      let c' := if (xr.headD false && yr.headD false) || (c.headD false && (xr.headD false || yr.headD false)) then [true] else []
      have hnc1 : c'.length ≤ 1 := bool_len1 _
      refine ⟨xr.tail, yr.tail, c', _ :: rev, rfl, ?_, hnc1⟩
      have hdec : 2 * (xr.tail.length + yr.tail.length) + c'.length + 1 ≤ 2 * (xr.length + yr.length) + c.length := by
        cases xr with
        | nil =>
            cases yr with
            | nil =>
                cases c with
                | nil => exact absurd rfl hdone
                | cons _ _ =>
                    simp only [c', List.length_nil, List.tail_nil, List.length_cons, List.headD_nil,
                      List.headD_cons, Bool.false_and, Bool.and_false, Bool.false_or, Bool.or_false,
                      Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hlen ⊢; omega
            | cons _ _ => simp only [List.length_nil, List.tail_nil, List.tail_cons, List.length_cons] at hlen ⊢; omega
        | cons _ _ =>
            have hyt : yr.tail.length ≤ yr.length := by
              cases yr <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons, Nat.le_refl, Nat.le_succ]
            simp only [List.tail_cons, List.length_cons] at hlen ⊢; omega
      rw [List.length_cons]; clear * - hlen hdec; omega
  have hloop := polyTimeFn_loopBits_bounded hxs hinit hstep
    (fun u acc => ∃ xr yr c rev, acc = packAddSt xr yr c rev ∧
      2 * (xr.length + yr.length) + c.length + rev.length ≤ 4 * u.length ∧ c.length ≤ 1)
    20 1
    (fun u => ⟨fstWord u, sndWord u, [], [], rfl, by
      have h1 := fstWord_length_le u
      have h2 := sndWord_length_le u
      rw [List.length_nil]; clear * - h1 h2; omega, Nat.zero_le 1⟩)
    (fun u b acc ⟨xr, yr, c, rev, heq, hlen, hc1⟩ => by
      subst heq
      refine ⟨by simp only [packAddSt, pairWord_length, Nat.pow_one]; omega,
        addBitStep_inv u b xr yr c rev hlen hc1⟩)
  exact (polyTimeFn_reverse_of (polyTimeFn_snd_of (polyTimeFn_snd_of hloop))).of_eq fun u => by
    simp only [addW]
    rw [addBitStep_foldl_congr
      (fstWord u ++ List.replicate (sndWord u).length false ++ [false])
      (fstWord u ++ List.replicate (sndWord u).length false ++ [false])
      u (pairWord (fstWord u) (sndWord u))
      (packAddSt (fstWord u) (sndWord u) [] []) rfl]

private theorem fullAdder_arith (a b c : Bool) :
    (if xor a (xor b c) then 1 else 0) +
        2 * (if (if (a && b) || (c && (a || b)) then [true] else []).headD false then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem addBitStep_foldl_spec (x y u : Word) :
    ∀ (t : Nat),
      ∃ xr yr c rev,
        (List.replicate t false).foldl (fun a b => addBitStep b a u) (packAddSt x y [] []) =
          packAddSt xr yr c rev ∧
        xr = x.drop t ∧ yr = y.drop t ∧ c.length ≤ 1 ∧ rev.length ≤ t ∧
        (max x.length y.length + 1 ≤ t → xr = [] ∧ yr = [] ∧ c = []) ∧
        bitsToNat rev.reverse +
            2 ^ rev.length * (bitsToNat xr + bitsToNat yr + (if c.headD false then 1 else 0)) =
          bitsToNat x + bitsToNat y
  | 0 => ⟨x, y, [], [], rfl, rfl, rfl, Nat.zero_le _, Nat.zero_le _,
      fun h => by omega, by simp only [List.reverse_nil, bitsToNat, List.length_nil, Nat.pow_zero,
        Nat.one_mul, List.headD_nil, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]⟩
  | t + 1 => by
      obtain ⟨xr, yr, c, rev, hfold, hxr, hyr, hc1, hrev, hdoneT, hval⟩ :=
        addBitStep_foldl_spec x y u t
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
      simp only [addBitStep, packAddSt, fstWord_pairWord, sndWord_pairWord]
      by_cases hnil : xr.isEmpty && yr.isEmpty && c.isEmpty
      · simp only [hnil, ↓reduceIte]
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hnil
        obtain ⟨⟨hxr0, hyr0⟩, hc0⟩ := hnil
        refine ⟨xr, yr, c, rev, rfl, ?_, ?_, hc1, by omega, fun _ => ⟨hxr0, hyr0, hc0⟩, hval⟩
        · rw [hxr0]; symm; exact List.drop_of_length_le (by
            have : x.length ≤ t := List.drop_eq_nil_iff.mp (hxr ▸ hxr0); omega)
        · rw [hyr0]; symm; exact List.drop_of_length_le (by
            have : y.length ≤ t := List.drop_eq_nil_iff.mp (hyr ▸ hyr0); omega)
      · simp only [hnil, Bool.false_eq_true, ↓reduceIte]
        let bx := xr.headD false
        let by_ := yr.headD false
        let bc := c.headD false
        let sumBit := xor bx (xor by_ bc)
        let nextC := if (bx && by_) || (bc && (bx || by_)) then [true] else []
        refine ⟨xr.tail, yr.tail, nextC, sumBit :: rev, rfl, ?_, ?_, ?_, by rw [List.length_cons]; clear * - hrev; omega, fun hbig => ?_, ?_⟩
        · rw [hxr, List.drop_add_one_eq_tail_drop]
        · rw [hyr, List.drop_add_one_eq_tail_drop]
        · dsimp only [nextC]; cases (bx && by_) || (bc && (bx || by_)) <;> [exact Nat.zero_le 1; exact Nat.le_refl 1]
        · have hxr0 : xr = [] := hxr ▸ List.drop_eq_nil_of_le (by clear * - hbig; omega)
          have hyr0 : yr = [] := hyr ▸ List.drop_eq_nil_of_le (by clear * - hbig; omega)
          have hc_nil : nextC = [] := by
            simp only [nextC, bx, by_, hxr0, hyr0, List.headD_nil, Bool.and_false, Bool.or_self,
              Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [hxr0]; rfl, by rw [hyr0]; rfl, hc_nil⟩
        · have hbit_arith := fullAdder_arith bx by_ bc
          have hx_eq := bitsToNat_tail_eq xr
          have hy_eq := bitsToNat_tail_eq yr
          have hrev_eq : bitsToNat (sumBit :: rev).reverse =
              bitsToNat rev.reverse + 2 ^ rev.length * (if sumBit then 1 else 0) := by
            rw [List.reverse_cons, bitsToNat_append_bit, List.length_reverse]
          rw [hrev_eq, List.length_cons, Nat.pow_succ]
          have hcomb : bitsToNat rev.reverse + 2 ^ rev.length * (if sumBit then 1 else 0) +
              2 ^ rev.length * 2 * (bitsToNat xr.tail + bitsToNat yr.tail + (if nextC.headD false then 1 else 0)) =
              bitsToNat rev.reverse + 2 ^ rev.length * (bitsToNat xr + bitsToNat yr + (if bc then 1 else 0)) := by
            rw [Nat.add_assoc, Nat.mul_assoc (2 ^ rev.length) 2, ← Nat.mul_add]
            congr 2; rw [hx_eq, hy_eq]; dsimp only [bx, by_, bc, sumBit, nextC] at hbit_arith ⊢; omega
          exact hcomb.trans hval

/-- Semantic correctness of `addW`: `bitsToNat (addW x y) = bitsToNat x + bitsToNat y`. -/
theorem bitsToNat_addW (x y : Word) : bitsToNat (addW x y) = bitsToNat x + bitsToNat y := by
  obtain ⟨xr, yr, c, rev, hfold, _, _, _, _, hdone, hval⟩ :=
    addBitStep_foldl_spec x y (pairWord x y) (x.length + y.length + 1)
  have hdone' := hdone (by omega)
  have hlen_xs : (x ++ List.replicate y.length false ++ [false]).length =
      (List.replicate (x.length + y.length + 1) false).length := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
  simp only [addW]
  rw [addBitStep_foldl_congr _ _ (pairWord x y) (pairWord x y) _ hlen_xs, hfold]
  simp only [packAddSt, sndWord_pairWord]
  rcases hdone' with ⟨rfl, rfl, rfl⟩
  simp only [bitsToNat, List.headD_nil, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at hval
  exact hval

/-- Length bound `(addW x y).length ≤ x.length + y.length + 1`. -/
theorem addW_length_le (x y : Word) : (addW x y).length ≤ x.length + y.length + 1 := by
  obtain ⟨xr, yr, c, rev, hfold, _, _, _, hrev, _, _⟩ :=
    addBitStep_foldl_spec x y (pairWord x y) (x.length + y.length + 1)
  have hlen_xs : (x ++ List.replicate y.length false ++ [false]).length =
      (List.replicate (x.length + y.length + 1) false).length := by
    simp only [List.length_append, List.length_replicate, List.length_singleton]
  simp only [addW]
  rw [addBitStep_foldl_congr _ _ (pairWord x y) (pairWord x y) _ hlen_xs, hfold]
  simp only [packAddSt, sndWord_pairWord, List.length_reverse]
  exact hrev

private def ltBitStep (_ : Bool) (acc _ : Word) : Word :=
  let xy := fstWord acc
  let cmp := sndWord acc
  let xr := fstWord xy
  let yr := sndWord xy
  if xr.isEmpty && yr.isEmpty then acc
  else
    let bx := xr.headD false
    let by_ := yr.headD false
    let cmp' := if bx == by_ then cmp else if by_ then [true] else [false]
    pairWord (pairWord xr.tail yr.tail) cmp'

/-- Little-endian strict less-than comparison on `Word`. -/
def ltW (x y : Word) : Bool :=
  let xs := x ++ List.replicate y.length false
  let st := xs.foldl (fun a b => ltBitStep b a (pairWord x y)) (pairWord (pairWord x y) [])
  sndWord st == [true]

/-- Binary comparison `ltW` is in `PolyTimeFn` on paired words. -/
theorem polyTimeFn_ltW : PolyTimeFn (fun u => [ltW (fstWord u) (sndWord u)]) := by
  have hxs := polyTimeFn_append polyTimeFn_fst (polyTimeFn_maskFalse_of polyTimeFn_snd)
  have hinit := polyTimeFn_pair (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd) (polyTimeFn_const [])
  have hstep : PolyTimeFn (fun p =>
      ltBitStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accF : Word → Word := fun p => fstWord (sndWord p)
    have hacc : PolyTimeFn accF := polyTimeFn_fst_of polyTimeFn_snd
    have hxy := polyTimeFn_fst_of hacc
    have hcmp := polyTimeFn_snd_of hacc
    have hxr := polyTimeFn_fst_of hxy
    have hyr := polyTimeFn_snd_of hxy
    have hdone : PolyTimeFn (fun p =>
        [(fstWord (fstWord (accF p))).isEmpty && (sndWord (fstWord (accF p))).isEmpty]) :=
      (polyTimeFn_iteBool (polyTimeFn_isNil_of hxr) (polyTimeFn_isNil_of hyr) (polyTimeFn_const [false])).of_eq
        fun p => by cases (fstWord (fstWord (accF p))).isEmpty <;> rfl
    have hbx := polyTimeFn_headBool_of hxr
    have hby := polyTimeFn_headBool_of hyr
    have heq : PolyTimeFn (fun p =>
        [(fstWord (fstWord (accF p))).headD false == (sndWord (fstWord (accF p))).headD false]) :=
      polyTimeFn_eq hbx hby |>.of_eq fun p => by
        cases (fstWord (fstWord (accF p))).headD false <;>
          cases (sndWord (fstWord (accF p))).headD false <;> rfl
    have hcmp_diff := polyTimeFn_iteBool hby (polyTimeFn_const [true]) (polyTimeFn_const [false])
    have hcmp' := polyTimeFn_iteBool heq hcmp hcmp_diff
    have hnext := polyTimeFn_pair (polyTimeFn_pair (polyTimeFn_tailW_of hxr) (polyTimeFn_tailW_of hyr)) hcmp'
    exact (polyTimeFn_iteBool hdone hacc hnext).of_eq fun p => by
      by_cases hd : (fstWord (fstWord (accF p))).isEmpty && (sndWord (fstWord (accF p))).isEmpty
      · simp only [ltBitStep, accF, hd, ↓reduceIte]
      · simp only [ltBitStep, accF, hd, Bool.false_eq_true, ↓reduceIte]
  have hloop := polyTimeFn_loopBits_bounded hxs hinit hstep
    (fun u acc => ∃ xr yr cmp, acc = pairWord (pairWord xr yr) cmp ∧
      xr.length + yr.length ≤ 2 * u.length ∧ cmp.length ≤ 1)
    12 1
    (fun u => ⟨fstWord u, sndWord u, [], rfl, by
      have := fstWord_length_le u; have := sndWord_length_le u; omega, Nat.zero_le _⟩)
    (fun u _ acc ⟨xr, yr, cmp, heq, hlen, hc1⟩ => by
      subst heq
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, Nat.pow_one]; omega
      · simp only [ltBitStep, fstWord_pairWord, sndWord_pairWord]
        by_cases hdone : xr.isEmpty && yr.isEmpty
        · simp only [hdone, ↓reduceIte]; exact ⟨xr, yr, cmp, rfl, hlen, hc1⟩
        · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
          refine ⟨xr.tail, yr.tail, _, rfl, ?_, ?_⟩
          · cases xr with
            | nil =>
                cases yr with
                | nil => exact absurd rfl hdone
                | cons _ _ => simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at hlen ⊢; omega
            | cons _ _ =>
                cases yr with
                | nil => simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at hlen ⊢; omega
                | cons _ _ => simp only [List.tail_cons, List.length_cons] at hlen ⊢; omega
          · split_ifs <;> first | exact hc1 | decide)
  have hcongr : ∀ (xs₁ xs₂ : Word) (a b : Word), xs₁.length = xs₂.length →
      xs₁.foldl (fun acc bit => ltBitStep bit acc a) = xs₂.foldl (fun acc bit => ltBitStep bit acc b) := by
    intro xs₁
    induction xs₁ with
    | nil => intro xs₂ a b hl; cases xs₂ with
        | nil => rfl
        | cons _ _ => cases hl
    | cons _ t1 ih =>
        intro xs₂ a b hl
        cases xs₂ with
        | nil => cases hl
        | cons _ t2 =>
            funext st
            simp only [List.foldl_cons]
            exact congrFun (ih t2 a b (Nat.succ.inj hl)) (ltBitStep false st b)
  exact (polyTimeFn_eq (polyTimeFn_snd_of hloop) (polyTimeFn_const [true])).of_eq fun u => by
    simp only [ltW]
    rw [congrFun (hcongr
      (fstWord u ++ List.replicate (sndWord u).length false)
      (fstWord u ++ List.replicate (sndWord u).length false)
      (pairWord (fstWord u) (sndWord u)) u rfl)
      (pairWord (pairWord (fstWord u) (sndWord u)) [])]

private theorem ltBitStep_cmp_iff (bx by_ : Bool) (cmp : Word) (a b B : Nat)
    (ha : a < B) (hb : b < B)
    (hlt : cmp = [true] ↔ a < b)
    (heq : cmp = [] ↔ a = b)
    (hgt : cmp = [false] ↔ b < a) :
    let nextCmp := if bx == by_ then cmp else if by_ then [true] else [false]
    (nextCmp = [true] ↔ a + B * (if bx then 1 else 0) < b + B * (if by_ then 1 else 0)) ∧
    (nextCmp = [] ↔ a + B * (if bx then 1 else 0) = b + B * (if by_ then 1 else 0)) ∧
    (nextCmp = [false] ↔ b + B * (if by_ then 1 else 0) < a + B * (if bx then 1 else 0)) := by
  dsimp only
  cases bx <;> cases by_
  · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Nat.mul_zero, Nat.add_zero,
      hlt, heq, hgt, and_self]
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero,
      Nat.mul_one, List.cons.injEq, and_true, reduceCtorEq]
    constructor
    · exact Iff.intro (fun _ => by omega) (fun _ => rfl)
    constructor
    · exact Iff.intro (fun h => by cases h) (fun h => by omega)
    · exact Iff.intro (fun h => by cases h) (fun h => by omega)
  · simp only [Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true, Nat.mul_one,
      Nat.mul_zero, Nat.add_zero, List.cons.injEq, and_true, reduceCtorEq]
    constructor
    · exact Iff.intro (fun h => by cases h) (fun h => by omega)
    constructor
    · exact Iff.intro (fun h => by cases h) (fun h => by omega)
    · exact Iff.intro (fun _ => by omega) (fun _ => rfl)
  · simp only [beq_self_eq_true, ↓reduceIte, Nat.mul_one]
    exact ⟨hlt.trans ⟨fun h => by omega, fun h => by omega⟩,
      heq.trans ⟨fun h => by omega, fun h => by omega⟩,
      hgt.trans ⟨fun h => by omega, fun h => by omega⟩⟩

private theorem ltBitStep_foldl_spec (x y u : Word) :
    ∀ (t : Nat),
      ∃ xr yr cmp,
        (List.replicate t false).foldl (fun a b => ltBitStep b a u) (pairWord (pairWord x y) []) =
          pairWord (pairWord xr yr) cmp ∧
        xr = x.drop t ∧ yr = y.drop t ∧
        (max x.length y.length ≤ t → xr = [] ∧ yr = []) ∧
        (cmp = [true] ↔ bitsToNat (x.take t) < bitsToNat (y.take t)) ∧
        (cmp = [] ↔ bitsToNat (x.take t) = bitsToNat (y.take t)) ∧
        (cmp = [false] ↔ bitsToNat (y.take t) < bitsToNat (x.take t))
  | 0 => ⟨x, y, [], rfl, rfl, rfl,
      fun h => ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩,
      by simp [bitsToNat], by simp [bitsToNat], by simp [bitsToNat]⟩
  | t + 1 => by
      obtain ⟨xr, yr, cmp, hfold, hxr, hyr, hdoneT, hlt, heq, hgt⟩ := ltBitStep_foldl_spec x y u t
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
      simp only [ltBitStep, fstWord_pairWord, sndWord_pairWord]
      have hx_succ := bitsToNat_take_succ x t
      have hy_succ := bitsToNat_take_succ y t
      have hxt_lt : bitsToNat (x.take t) < 2 ^ t :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow (x.take t)) (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
      have hyt_lt : bitsToNat (y.take t) < 2 ^ t :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow (y.take t)) (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
      by_cases hnil : xr.isEmpty && yr.isEmpty
      · simp only [hnil, ↓reduceIte]
        have hxr0 : xr = [] := by cases xr <;> simp at hnil ⊢
        have hyr0 : yr = [] := by
          cases yr with
          | nil => rfl
          | cons _ _ => simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true] at hnil
        have hbx0 : (x.drop t).headD false = false := by rw [← hxr, hxr0]; rfl
        have hby0 : (y.drop t).headD false = false := by rw [← hyr, hyr0]; rfl
        rw [hbx0] at hx_succ
        rw [hby0] at hy_succ
        refine ⟨xr, yr, cmp, rfl,
          by rw [hxr0]; symm; exact List.drop_of_length_le (by have := List.drop_eq_nil_iff.mp (hxr ▸ hxr0); omega),
          by rw [hyr0]; symm; exact List.drop_of_length_le (by have := List.drop_eq_nil_iff.mp (hyr ▸ hyr0); omega),
          fun _ => ⟨hxr0, hyr0⟩, ?_, ?_, ?_⟩ <;> simp [hx_succ, hy_succ, hlt, heq, hgt]
      · simp only [hnil, Bool.false_eq_true, ↓reduceIte]
        rw [← hxr] at hx_succ
        rw [← hyr] at hy_succ
        have hstep := ltBitStep_cmp_iff (xr.headD false) (yr.headD false) cmp
          (bitsToNat (x.take t)) (bitsToNat (y.take t)) (2 ^ t) hxt_lt hyt_lt hlt heq hgt
        dsimp only at hstep
        refine ⟨xr.tail, yr.tail, _, rfl,
          by rw [hxr, List.drop_add_one_eq_tail_drop],
          by rw [hyr, List.drop_add_one_eq_tail_drop],
          fun hbig => ⟨by rw [hxr, ← List.drop_add_one_eq_tail_drop]; exact List.drop_of_length_le (by omega),
            by rw [hyr, ← List.drop_add_one_eq_tail_drop]; exact List.drop_of_length_le (by omega)⟩,
          ?_, ?_, ?_⟩
        · simpa only [hx_succ, hy_succ] using hstep.1
        · simpa only [hx_succ, hy_succ] using hstep.2.1
        · simpa only [hx_succ, hy_succ] using hstep.2.2

/-- Semantic correctness of `ltW`: `ltW x y = true ↔ bitsToNat x < bitsToNat y`. -/
theorem ltW_iff (x y : Word) : ltW x y = true ↔ bitsToNat x < bitsToNat y := by
  have hcongr : ∀ (xs : Word) (a : Word),
      xs.foldl (fun acc bit => ltBitStep bit acc a) =
        (List.replicate xs.length false).foldl (fun acc bit => ltBitStep bit acc a) := by
    intro xs a
    induction xs with
    | nil => rfl
    | cons _ xs ih =>
        funext st
        simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
        exact congrFun ih (ltBitStep false st a)
  obtain ⟨xr, yr, cmp, hfold, _, _, _, hlt, _, _⟩ :=
    ltBitStep_foldl_spec x y (pairWord x y) (x.length + y.length)
  have hlen : (x ++ List.replicate y.length false).length = x.length + y.length := by simp
  have htx : x.take (x.length + y.length) = x := List.take_of_length_le (by omega)
  have hty : y.take (x.length + y.length) = y := List.take_of_length_le (by omega)
  simp only [ltW]
  rw [congrFun (hcongr _ (pairWord x y)) (pairWord (pairWord x y) []), hlen, hfold, sndWord_pairWord,
    beq_iff_eq, hlt, htx, hty]

private def mulBitStep (b : Bool) (acc _ : Word) : Word :=
  let xy := fstWord acc
  let remX := fstWord xy
  let shiftedY := sndWord xy
  let sum := sndWord acc
  if remX.isEmpty then acc
  else
    let nextSum := if b then addW sum shiftedY else sum
    pairWord (pairWord remX.tail (false :: shiftedY)) nextSum

/-- Shift-and-add little-endian binary multiplication on `Word`. -/
def mulW (x y : Word) : Word :=
  sndWord (x.foldl (fun a b => mulBitStep b a (pairWord x y)) (pairWord (pairWord x y) []))

/-- Binary multiplication `mulW` is in `PolyTimeFn` on paired words. -/
theorem polyTimeFn_mulW : PolyTimeFn (fun u => mulW (fstWord u) (sndWord u)) := by
  have hinit := polyTimeFn_pair (polyTimeFn_pair polyTimeFn_fst polyTimeFn_snd) (polyTimeFn_const [])
  have hstep : PolyTimeFn (fun p =>
      mulBitStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let accF : Word → Word := fun p => fstWord (sndWord p)
    have hacc : PolyTimeFn accF := polyTimeFn_fst_of polyTimeFn_snd
    have hxy := polyTimeFn_fst_of hacc
    have hrem := polyTimeFn_fst_of hxy
    have hshY := polyTimeFn_snd_of hxy
    have hsum := polyTimeFn_snd_of hacc
    have hadd := polyTimeFn_comp polyTimeFn_addW (polyTimeFn_pair hsum hshY)
    have hadd_eq : PolyTimeFn (fun p => addW (sndWord (accF p)) (sndWord (fstWord (accF p)))) :=
      hadd.of_eq fun p => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hnextSum := polyTimeFn_iteBool (polyTimeFn_headBool_of polyTimeFn_fst) hadd_eq hsum
    have hnext := polyTimeFn_pair
      (polyTimeFn_pair (polyTimeFn_tailW_of hrem) (polyTimeFn_consBit_of hshY false))
      hnextSum
    exact (polyTimeFn_iteBool (polyTimeFn_isNil_of hrem) hacc hnext).of_eq fun p => by
      by_cases hd : (fstWord (fstWord (accF p))).isEmpty = true
      · simp only [mulBitStep, accF, hd, ↓reduceIte]
      · simp only [mulBitStep, accF, hd, Bool.false_eq_true, ↓reduceIte]
  have hloop := polyTimeFn_loopBits_bounded polyTimeFn_fst hinit hstep
    (fun u acc => ∃ remX shiftedY sum, acc = pairWord (pairWord remX shiftedY) sum ∧
      remX.length ≤ (fstWord u).length ∧
      shiftedY.length + remX.length ≤ (fstWord u).length + (sndWord u).length ∧
      sum.length ≤ ((fstWord u).length - remX.length) * ((fstWord u).length + (sndWord u).length + 1))
    40 2
    (fun u => ⟨fstWord u, sndWord u, [], rfl, le_rfl, by rw [Nat.add_comm], Nat.zero_le _⟩)
    (fun u b acc ⟨remX, shiftedY, sum, heq, hrx, hsh, hsum⟩ => by
      subst heq
      have hfu := fstWord_length_le u
      have hsu := sndWord_length_le u
      refine ⟨?_, ?_⟩
      · have h1 : remX.length ≤ u.length := le_trans hrx hfu
        have h2 : shiftedY.length ≤ 2 * u.length := by clear * - hsh hfu hsu; omega
        have h3' : sum.length ≤ 4 * (u.length + 1) ^ 2 := by
          have hsub : (fstWord u).length - remX.length ≤ u.length := by clear * - hfu; omega
          have hadd : (fstWord u).length + (sndWord u).length + 1 ≤ 2 * (u.length + 1) := by clear * - hfu hsu; omega
          calc sum.length ≤ ((fstWord u).length - remX.length) * ((fstWord u).length + (sndWord u).length + 1) := hsum
            _ ≤ (2 * (u.length + 1)) * (2 * (u.length + 1)) := Nat.mul_le_mul (by clear * - hsub; omega) hadd
            _ = 4 * (u.length + 1) ^ 2 := by
                  rw [Nat.pow_two, Nat.mul_assoc 2 (u.length + 1), Nat.mul_left_comm (u.length + 1) 2, ← Nat.mul_assoc 2 2]
        have hp_len : (pairWord (pairWord remX shiftedY) sum).length =
            4 * remX.length + 2 * shiftedY.length + sum.length + 3 := by
          simp only [pairWord_length]; clear * -; omega
        have hsq_pos : 1 ≤ (u.length + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        have hu_sq : u.length ≤ (u.length + 1) ^ 2 :=
          le_trans (Nat.le_succ _) (Nat.le_self_pow (Nat.succ_ne_zero 1) _)
        clear * - hp_len h1 h2 h3' hsq_pos hu_sq; omega
      · simp only [mulBitStep, fstWord_pairWord, sndWord_pairWord]
        cases hrem : remX with
        | nil => exact ⟨[], shiftedY, sum, rfl, hrem ▸ hrx, hrem ▸ hsh, hrem ▸ hsum⟩
        | cons _ rx =>
            refine ⟨rx, false :: shiftedY, _, rfl, by simp only [hrem, List.length_cons] at hrx; clear * - hrx; omega,
              by simp only [hrem, List.length_cons] at hsh ⊢; clear * - hsh; omega, ?_⟩
            have hrem_pos : (fstWord u).length - rx.length = ((fstWord u).length - (rx.length + 1)) + 1 := by
              simp only [hrem, List.length_cons] at hrx; clear * - hrx; omega
            rw [hrem, List.length_cons] at hsum
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact le_trans hsum (Nat.mul_le_mul_right _ (by clear * -; omega))
            · simp only [↓reduceIte]
              have had := addW_length_le sum shiftedY
              have hsh' : shiftedY.length ≤ (fstWord u).length + (sndWord u).length := by
                simp only [hrem, List.length_cons] at hsh; clear * - hsh; omega
              rw [hrem_pos, Nat.add_mul, Nat.one_mul]
              clear * - had hsum hsh'; omega)
  have hcongr : ∀ (xs a b st : Word),
      xs.foldl (fun acc bit => mulBitStep bit acc a) st =
        xs.foldl (fun acc bit => mulBitStep bit acc b) st := by
    intro xs a b st
    induction xs generalizing st with
    | nil => rfl
    | cons bit rest ih =>
        simp only [List.foldl_cons]
        have hs : mulBitStep bit st a = mulBitStep bit st b := rfl
        rw [hs, ih]
  exact (polyTimeFn_snd_of hloop).of_eq fun u => by
    simp only [mulW]
    rw [hcongr (fstWord u) u (pairWord (fstWord u) (sndWord u)) (pairWord (pairWord (fstWord u) (sndWord u)) [])]

/-- Semantic correctness of `mulW`: `bitsToNat (mulW x y) = bitsToNat x * bitsToNat y`. -/
theorem bitsToNat_mulW (x y : Word) : bitsToNat (mulW x y) = bitsToNat x * bitsToNat y := by
  have hspec : ∀ (xs remX shiftedY sum : Word), remX.length = xs.length →
      bitsToNat (sndWord (xs.foldl (fun a b => mulBitStep b a (pairWord x y))
        (pairWord (pairWord remX shiftedY) sum))) =
        bitsToNat sum + bitsToNat xs * bitsToNat shiftedY := by
    intro xs
    induction xs with
    | nil =>
        intro remX shiftedY sum _
        simp only [List.foldl_nil, sndWord_pairWord, bitsToNat, Nat.zero_mul, Nat.add_zero]
    | cons b bs ih =>
        intro remX shiftedY sum hlen
        cases remX with
        | nil => cases hlen
        | cons hd rx =>
            rw [List.foldl_cons]
            have hstep1 : mulBitStep b (pairWord (pairWord (hd :: rx) shiftedY) sum) (pairWord x y) =
                pairWord (pairWord rx (false :: shiftedY)) (if b then addW sum shiftedY else sum) := by
              simp only [mulBitStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [hstep1, ih rx (false :: shiftedY) _ (by simpa only [List.length_cons, Nat.succ.injEq] using hlen)]
            have hsh : bitsToNat (false :: shiftedY) = 2 * bitsToNat shiftedY := by simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            have hsum_val : bitsToNat (if b = true then addW sum shiftedY else sum) =
                bitsToNat sum + (if b then bitsToNat shiftedY else 0) := by
              cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, bitsToNat_addW]
            rw [hsh, hsum_val, bitsToNat]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              have hmul : 2 * bitsToNat bs * bitsToNat shiftedY = bitsToNat bs * (2 * bitsToNat shiftedY) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm 2]
              omega
            · simp only [↓reduceIte]
              have hmul : (1 + 2 * bitsToNat bs) * bitsToNat shiftedY =
                  bitsToNat shiftedY + bitsToNat bs * (2 * bitsToNat shiftedY) := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm 2]
              omega
  simpa only [mulW, fstWord_pairWord, sndWord_pairWord, bitsToNat, Nat.zero_add] using hspec x x y [] rfl

/-- Word-level implementation of Szudzik pairing `Nat.pair` using `ltW`, `addW`, and `mulW`. -/
def pairNatW (x y : Word) : Word :=
  if ltW x y then addW (mulW y y) x else addW (addW (mulW x x) x) y

/-- Binary Szudzik pairing `pairNatW` is in `PolyTimeFn` on paired words. -/
theorem polyTimeFn_pairNatW : PolyTimeFn (fun u => pairNatW (fstWord u) (sndWord u)) := by
  have hlt : PolyTimeFn (fun u => [ltW (fstWord u) (sndWord u)]) := polyTimeFn_ltW
  have hyy := polyTimeFn_comp polyTimeFn_mulW (polyTimeFn_pair polyTimeFn_snd polyTimeFn_snd)
  have hyy_eq : PolyTimeFn (fun u => mulW (sndWord u) (sndWord u)) :=
    hyy.of_eq fun u => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hlt_br := polyTimeFn_comp polyTimeFn_addW (polyTimeFn_pair hyy_eq polyTimeFn_fst)
  have hxx := polyTimeFn_comp polyTimeFn_mulW (polyTimeFn_pair polyTimeFn_fst polyTimeFn_fst)
  have hxx_eq : PolyTimeFn (fun u => mulW (fstWord u) (fstWord u)) :=
    hxx.of_eq fun u => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hxx_x := polyTimeFn_comp polyTimeFn_addW (polyTimeFn_pair hxx_eq polyTimeFn_fst)
  have hxx_x_eq : PolyTimeFn (fun u => addW (mulW (fstWord u) (fstWord u)) (fstWord u)) :=
    hxx_x.of_eq fun u => by simp only [fstWord_pairWord, sndWord_pairWord]
  have hge_br := polyTimeFn_comp polyTimeFn_addW (polyTimeFn_pair hxx_x_eq polyTimeFn_snd)
  exact (polyTimeFn_iteBool hlt hlt_br hge_br).of_eq fun u => by
    simp only [pairNatW, fstWord_pairWord, sndWord_pairWord]

/-- Semantic correctness of `pairNatW`: `bitsToNat (pairNatW x y) = Nat.pair (bitsToNat x) (bitsToNat y)`. -/
theorem bitsToNat_pairNatW (x y : Word) :
    bitsToNat (pairNatW x y) = Nat.pair (bitsToNat x) (bitsToNat y) := by
  simp only [pairNatW, Nat.pair]
  by_cases h : ltW x y = true
  · have hlt := (ltW_iff x y).mp h
    simp only [h, hlt, ↓reduceIte, bitsToNat_addW, bitsToNat_mulW]
  · have hn : ¬ bitsToNat x < bitsToNat y := fun hlt => h ((ltW_iff x y).mpr hlt)
    rw [Bool.eq_false_iff.mpr h]
    simp only [hn, Bool.false_eq_true, ↓reduceIte, bitsToNat_addW, bitsToNat_mulW]

/-- Relocates branch-target addresses in a `TFNPUniversalQ4.Instr` by adding offset `d`. -/
def shiftInstr (d : Nat) : TFNPUniversalQ4.Instr → TFNPUniversalQ4.Instr
  | (5, a, b, c) => (5, a, b + d, c)
  | ins => ins

/-- Relocates all branch targets in a `TFNPUniversalQ4.Prog` by offset `d`. -/
def shiftProg (d : Nat) (p : TFNPUniversalQ4.Prog) : TFNPUniversalQ4.Prog :=
  p.map (shiftInstr d)

/-- Prepends an `unpair` instruction to `shiftProg 1 p` so a 2-input RAM program can receive `(x, y)` packed via `Nat.pair x y` in register `0`. -/
def wrapPairProg (p : TFNPUniversalQ4.Prog) : TFNPUniversalQ4.Prog :=
  TFNPUniversalQ4.mkUnpair 0 1 0 :: shiftProg 1 p

private theorem memReadNat_cons_congr {m₁ m₂ : List (Nat × Nat)}
    (h : ∀ r, TFNPUniversalQ4.memReadNat m₁ r = TFNPUniversalQ4.memReadNat m₂ r) (a v r : Nat) :
    TFNPUniversalQ4.memReadNat ((a, v) :: m₁) r = TFNPUniversalQ4.memReadNat ((a, v) :: m₂) r := by
  simp only [TFNPUniversalQ4.memReadNat]
  split_ifs <;> [rfl; exact h r]

private theorem stepRAMOpt_wrapPair_tail (p : TFNPUniversalQ4.Prog) (pc : Nat)
    {m₁ m₂ : List (Nat × Nat)}
    (hm : ∀ r, TFNPUniversalQ4.memReadNat m₁ r = TFNPUniversalQ4.memReadNat m₂ r) :
    match TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p (pc, m₂) with
    | none => TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) (wrapPairProg p) (pc + 1, m₁) = none
    | some (pc', m₂') =>
        ∃ m₁', TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) (wrapPairProg p) (pc + 1, m₁) = some (pc' + 1, m₁') ∧
          ∀ r, TFNPUniversalQ4.memReadNat m₁' r = TFNPUniversalQ4.memReadNat m₂' r := by
  unfold TFNPUniversalQ4.stepRAMOpt
  let wp := wrapPairProg p
  have hget : wp[pc + 1]? = (p[pc]?).map (shiftInstr 1) := by
    simp only [wp, wrapPairProg, shiftProg, List.getElem?_cons_succ, List.getElem?_map]
  dsimp only [wp] at hget
  rw [hget]
  cases hp : p[pc]? with
  | none => rfl
  | some ins =>
      rcases ins with ⟨op, a, b, c⟩
      match op with
      | 0 => exact ⟨_, rfl, memReadNat_cons_congr hm a b⟩
      | 1 => exact ⟨_, rfl, by simp only [shiftInstr, Option.map_some, hm b, hm c]; exact memReadNat_cons_congr hm a _⟩
      | 2 => exact ⟨_, rfl, by simp only [shiftInstr, Option.map_some, hm b, hm c]; exact memReadNat_cons_congr hm a _⟩
      | 3 => exact ⟨_, rfl, by simp only [shiftInstr, Option.map_some, hm b, hm _]; exact memReadNat_cons_congr hm a _⟩
      | 4 => exact ⟨_, rfl, by simp only [shiftInstr, Option.map_some, hm a, hm b]; exact memReadNat_cons_congr hm _ _⟩
      | 5 =>
          simp only [shiftInstr, Option.map_some, hm a]
          split_ifs <;> exact ⟨_, rfl, hm⟩
      | 6 =>
          refine ⟨_, rfl, ?_⟩
          simp only [hm c]
          exact memReadNat_cons_congr (memReadNat_cons_congr hm a _) b _
      | 7 => exact ⟨_, rfl, memReadNat_cons_congr hm a 0⟩
      | op + 8 => simp only [shiftInstr, Option.map_some]

/-- Evaluating `wrapPairProg p` on `(Nat.pair x y, 0)` for `fuel + 1` steps under the zero oracle equals evaluating `p` on `(x, y)` for `fuel` steps. -/
theorem evalRAM2Nat_wrapPair (p : TFNPUniversalQ4.Prog) (x y fuel : Nat) :
    TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) (wrapPairProg p) (Nat.pair x y) 0 (fuel + 1) =
      TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p x y fuel := by
  have hstep0 : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) (wrapPairProg p) (0, [(1, 0), (0, Nat.pair x y)]) =
      some (1, (1, y) :: (0, x) :: [(1, 0), (0, Nat.pair x y)]) := by
    simp only [wrapPairProg, TFNPUniversalQ4.stepRAMOpt, List.getElem?_cons_zero,
      TFNPUniversalQ4.mkUnpair, TFNPUniversalQ4.memReadNat, Nat.unpair_pair,
      show (1 : Nat) = 0 ↔ False by decide, ↓reduceIte]
  have hm0 : ∀ r, TFNPUniversalQ4.memReadNat ((1, y) :: (0, x) :: [(1, 0), (0, Nat.pair x y)]) r =
      TFNPUniversalQ4.memReadNat [(1, y), (0, x)] r := by
    intro r
    simp only [TFNPUniversalQ4.memReadNat]
    split_ifs <;> rfl
  have hrun : ∀ (f pc : Nat) (m₁ m₂ : List (Nat × Nat)),
      (∀ r, TFNPUniversalQ4.memReadNat m₁ r = TFNPUniversalQ4.memReadNat m₂ r) →
      let r1 := (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) (wrapPairProg p)) f (pc + 1, m₁)).1
      let r2 := (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) f (pc, m₂)).1
      r1.1 = r2.1 + 1 ∧ (∀ r, TFNPUniversalQ4.memReadNat r1.2 r = TFNPUniversalQ4.memReadNat r2.2 r) := by
    intro f
    induction f with
    | zero => intro pc m₁ m₂ hm; exact ⟨rfl, hm⟩
    | succ f ih =>
        intro pc m₁ m₂ hm
        have hs := stepRAMOpt_wrapPair_tail p pc hm
        simp only [ClockedSearch.run]
        cases hst2 : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p (pc, m₂) with
        | none =>
            rw [hst2] at hs
            simp only [hs]
            exact ⟨trivial, hm⟩
        | some cfg2 =>
            rcases cfg2 with ⟨pc', m₂'⟩
            rw [hst2] at hs
            rcases hs with ⟨m₁', hst1, hm'⟩
            rw [hst1]
            exact ih pc' m₁' m₂' hm'
  simp only [TFNPUniversalQ4.evalRAM2Nat, ClockedSearch.run, hstep0]
  obtain ⟨hpc, hm_fin⟩ := hrun fuel 0 _ _ hm0
  have hst_fin := stepRAMOpt_wrapPair_tail p
    (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1.1 hm_fin
  have hr1_eq :
      ((ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1.1 + 1,
        (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) (wrapPairProg p)) fuel
          (1, (1, y) :: (0, x) :: [(1, 0), (0, Nat.pair x y)])).1.2) =
      (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) (wrapPairProg p)) fuel
        (1, (1, y) :: (0, x) :: [(1, 0), (0, Nat.pair x y)])).1 :=
    Prod.ext hpc.symm rfl
  cases h2 : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p
      (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1 with
  | none =>
      have hh2 : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p
          ((ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1.1,
           (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1.2) =
          none := h2
      rw [hh2] at hst_fin
      rw [← hr1_eq, hst_fin]
      dsimp only [Option.isNone]
      simp only [hm_fin 0, ↓reduceIte]
  | some cfg2 =>
      rcases cfg2 with ⟨pc', m₂'⟩
      have hh2 : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p
          ((ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1.1,
           (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) fuel (0, [(1, y), (0, x)])).1.2) =
          some (pc', m₂') := h2
      rw [hh2] at hst_fin
      rcases hst_fin with ⟨m₁', hst1, _⟩
      rw [← hr1_eq, hst1]
      rfl

private theorem unpair_le (n : Nat) : n.unpair.1 ≤ n ∧ n.unpair.2 ≤ n :=
  ⟨Nat.unpair_left_le n, Nat.unpair_right_le n⟩

private theorem decode_instr_const_le (n : Nat) (ins : TFNPUniversalQ4.Instr)
    (h : Encodable.decode n = some ins) : ins.2.2.1 ≤ n := by
  simp only [Encodable.decode_prod_val, Encodable.decode_nat, Option.bind_some, Option.map_some,
    Option.some.injEq] at h
  subst h
  dsimp only
  have h1 := (unpair_le n).2
  have h2 := (unpair_le n.unpair.2).2
  have h3 := (unpair_le n.unpair.2.unpair.2).1
  omega

private theorem decode_prog_const_le :
    ∀ (n : Nat) (p : TFNPUniversalQ4.Prog),
      Encodable.decode n = some p → ∀ ins ∈ p, ins.2.2.1 ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro p hp ins hins
      cases n with
      | zero =>
          have hp0 : p = [] := by
            change Encodable.decodeList 0 = some p at hp
            simpa [Encodable.decodeList] using hp
          subst hp0
          cases hins
      | succ v =>
          change Encodable.decodeList (v + 1) = some p at hp
          simp only [Encodable.decodeList] at hp
          rcases hhd : (Encodable.decode (α := TFNPUniversalQ4.Instr) v.unpair.1) with _ | a
          · rw [hhd] at hp
            dsimp only [Functor.map, Option.map, Seq.seq, Option.bind] at hp
            cases hp
          · rcases htl : (Encodable.decodeList (α := TFNPUniversalQ4.Instr) v.unpair.2) with _ | t
            · rw [hhd, htl] at hp
              dsimp only [Functor.map, Option.map, Seq.seq, Option.bind] at hp
              cases hp
            · rw [hhd, htl] at hp
              simp only [Functor.map, Option.map, Seq.seq, Option.bind, Option.some.injEq] at hp
              subst hp
              have hu := unpair_le v
              rcases List.mem_cons.mp hins with rfl | hmem
              · exact le_trans (decode_instr_const_le _ _ hhd) (by omega)
              · have ih' := ih v.unpair.2 (by omega) t htl ins hmem
                omega

private theorem memReadNat_le_of_bound {m : List (Nat × Nat)} {B : Nat}
    (hm : ∀ kv ∈ m, kv.2 ≤ B) (a : Nat) : TFNPUniversalQ4.memReadNat m a ≤ B := by
  induction m with
  | nil => simp [TFNPUniversalQ4.memReadNat]
  | cons kv rest ih =>
      simp only [TFNPUniversalQ4.memReadNat]
      split_ifs
      · exact hm kv (by simp)
      · exact ih (fun x hx => hm x (by simp [hx]))

private theorem stepRAMOpt_zero_mem_bound {p : TFNPUniversalQ4.Prog} {M B : Nat}
    (hp : ∀ ins ∈ p, ins.2.2.1 ≤ M) (hMB : M ≤ B)
    {pc : Nat} {m : List (Nat × Nat)} (hm : ∀ kv ∈ m, kv.2 ≤ B)
    {pc' : Nat} {m' : List (Nat × Nat)}
    (hst : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p (pc, m) = some (pc', m')) :
    ∀ kv ∈ m', kv.2 ≤ 2 * B := by
  unfold TFNPUniversalQ4.stepRAMOpt at hst
  cases hget : p[pc]? with
  | none => simp [hget] at hst
  | some ins =>
      rw [hget] at hst
      rcases ins with ⟨op, a, b, c⟩
      have hins : (op, a, b, c) ∈ p := List.mem_of_getElem? hget
      have hbM : b ≤ M := hp _ hins
      have hstep_cons : ∀ {k v}, v ≤ 2 * B → ∀ kv ∈ (k, v) :: m, kv.2 ≤ 2 * B := by
        intro k v hv kv hkv
        rcases List.mem_cons.mp hkv with rfl | hm'
        · exact hv
        · exact le_trans (hm kv hm') (by omega)
      match op with
      | 0 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          exact hstep_cons (by omega)
      | 1 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          have := memReadNat_le_of_bound hm b
          have := memReadNat_le_of_bound hm c
          exact hstep_cons (by omega)
      | 2 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          have := memReadNat_le_of_bound hm b
          exact hstep_cons (by omega)
      | 3 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          have := memReadNat_le_of_bound hm (TFNPUniversalQ4.memReadNat m b)
          exact hstep_cons (by omega)
      | 4 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          have := memReadNat_le_of_bound hm b
          exact hstep_cons (by omega)
      | 5 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          exact fun kv hkv => le_trans (hm kv hkv) (by omega)
      | 6 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          have hv := memReadNat_le_of_bound hm c
          have hu := unpair_le (TFNPUniversalQ4.memReadNat m c)
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hkv1
          · omega
          · exact hstep_cons (by omega) kv hkv1
      | 7 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨_, rfl⟩
          exact hstep_cons (by omega)
      | op + 8 => simp at hst

/-- Exponential value bound on the output of `evalRAM2Nat` under the zero oracle: `out ≤ (max x (max y M) + 1) * 2 ^ fuel`. -/
theorem evalRAM2Nat_zero_bound (p : TFNPUniversalQ4.Prog) (M x y fuel : Nat)
    (hp : ∀ ins ∈ p, ins.2.2.1 ≤ M) {out : Nat}
    (hev : TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p x y fuel = some out) :
    out ≤ (max x (max y M) + 1) * 2 ^ fuel := by
  have hrun : ∀ (f B pc : Nat) (m : List (Nat × Nat)),
      M ≤ B → (∀ kv ∈ m, kv.2 ≤ B) →
      ∀ kv ∈ (ClockedSearch.run (TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p) f (pc, m)).1.2,
        kv.2 ≤ B * 2 ^ f := by
    intro f
    induction f with
    | zero =>
        intro B pc m _ hm kv hkv
        simpa [ClockedSearch.run] using hm kv hkv
    | succ f ih =>
        intro B pc m hMB hm kv hkv
        simp only [ClockedSearch.run] at hkv
        cases hst : TFNPUniversalQ4.stepRAMOpt (fun _ _ => 0) p (pc, m) with
        | none =>
            rw [hst] at hkv
            have hle : kv.2 ≤ B := hm kv hkv
            have hpow : 1 ≤ 2 ^ (f + 1) := Nat.one_le_pow _ _ (by omega)
            calc kv.2 ≤ B := hle
              _ = B * 1 := (Nat.mul_one B).symm
              _ ≤ B * 2 ^ (f + 1) := Nat.mul_le_mul_left _ hpow
        | some cfg' =>
            rcases cfg' with ⟨pc', m'⟩
            rw [hst] at hkv
            have hm' := stepRAMOpt_zero_mem_bound hp hMB hm hst
            have ih' := ih (2 * B) pc' m' (by omega) hm' kv hkv
            calc kv.2 ≤ (2 * B) * 2 ^ f := ih'
              _ = B * (2 * 2 ^ f) := by rw [Nat.mul_assoc, Nat.mul_left_comm 2]
              _ = B * 2 ^ (f + 1) := by rw [← Nat.pow_succ']
  simp only [TFNPUniversalQ4.evalRAM2Nat] at hev
  split_ifs at hev with hnone
  simp only [Option.some.injEq] at hev
  subst hev
  refine memReadNat_le_of_bound (hrun fuel (max x (max y M) + 1) 0 [(1, y), (0, x)] (by omega) ?_) 0
  intro kv hkv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
  rcases hkv with rfl | rfl <;> omega

/-- Simulating a zero-oracle `TFNPUniversalQ4` RAM program via `WordExpr.simZeroRAM` is in `PolyTimeFn`. -/
theorem polyTimeFn_simZeroRAM {fp fa fb : Word → Word}
    (hp : PolyTimeFn fp) (ha : PolyTimeFn fa) (hb : PolyTimeFn fb) :
    PolyTimeFn (fun x =>
      let b := (fb x).length
      let prog : TFNPUniversalQ4.Prog := (Encodable.decode (bitsToNat (fp x))).getD []
      match TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) prog (bitsToNat (fa x)) 0 b with
      | none => []
      | some n => natToBits n) := by
  rcases hp with ⟨wp⟩
  rcases ha with ⟨wa⟩
  rcases hb with ⟨wb⟩
  let C := 3 * wp.coeff + 3 * wa.coeff + 4 * wb.coeff + 4
  let D := max 1 (max wp.deg (max wa.deg wb.deg))
  refine ⟨⟨.simZeroRAM wp.prog wa.prog wb.prog, ?_, C, D, fun x => ?_⟩⟩
  · simp only [IsClosed, Bool.and_eq_true]; exact ⟨⟨wp.closed, wa.closed⟩, wb.closed⟩
  · let n := x.length + 1
    have hn : 1 ≤ n := by omega
    let Bp := wp.coeff * n ^ wp.deg
    let Ba := wa.coeff * n ^ wa.deg
    let Bb := wb.coeff * n ^ wb.deg
    have hBp : Bp ≤ wp.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hBa : Ba ≤ wa.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
    have hBb : Bb ≤ wb.coeff * n ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
    have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
    have htot : Bp + Ba + Bb + (2 * Bp + 2 * Ba + 3 * Bb + 2) + 1 ≤ C * n ^ D := by
      have hc_eq : C * n ^ D = (3 * wp.coeff + 3 * wa.coeff + 4 * wb.coeff + 4) * n ^ D := rfl
      calc Bp + Ba + Bb + (2 * Bp + 2 * Ba + 3 * Bb + 2) + 1
          ≤ 3 * (wp.coeff * n ^ D) + 3 * (wa.coeff * n ^ D) + 4 * (wb.coeff * n ^ D) + 3 * n ^ D := by omega
        _ = (3 * wp.coeff + 3 * wa.coeff + 4 * wb.coeff + 3) * n ^ D := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
        _ ≤ C * n ^ D := by rw [hc_eq]; apply Nat.mul_le_mul_right; omega
    have hCnD_pos : 1 ≤ C * n ^ D := Nat.mul_pos (by clear * -; omega) h1
    obtain ⟨r₁, hr₁, _, hm₁⟩ :=
      polyWitness_eval_margin wp x (by clear * - htot; omega : Bp + (Ba + Bb + (2 * Bp + 2 * Ba + 3 * Bb + 2)) ≤ C * n ^ D - 1)
    obtain ⟨r₂, hr₂, _, hm₂⟩ :=
      polyWitness_eval_margin wa x (by clear * - hm₁; omega : Ba + (Bb + (2 * Bp + 2 * Ba + 3 * Bb + 2)) ≤ min r₁ (C * n ^ D - 1))
    obtain ⟨r₃, hr₃, hr₃m, _⟩ :=
      polyWitness_eval_margin wb x (by clear * - hm₂; omega : Bb + (2 * Bp + 2 * Ba + 3 * Bb + 2) ≤ min r₂ (C * n ^ D - 1))
    have hpl : (fp x).length ≤ Bp := wp.len_le x
    have hal : (fa x).length ≤ Ba := wa.len_le x
    have hbl : (fb x).length ≤ Bb := wb.len_le x
    let prog : TFNPUniversalQ4.Prog := (Encodable.decode (bitsToNat (fp x))).getD []
    have hprog_const : ∀ ins ∈ prog, ins.2.2.1 ≤ bitsToNat (fp x) := by
      intro ins hins
      dsimp only [prog] at hins
      cases hd : Encodable.decode (α := TFNPUniversalQ4.Prog) (bitsToNat (fp x)) with
      | none => simp only [hd, Option.getD_none, List.not_mem_nil] at hins
      | some q =>
          simp only [hd, Option.getD_some] at hins
          exact decode_prog_const_le _ q hd ins hins
    let res :=
      match TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) prog (bitsToNat (fa x)) 0 (fb x).length with
      | none => []
      | some m => natToBits m
    have hres_len : res.length ≤ Bp + Ba + Bb + 1 := by
      dsimp only [res]
      cases hev : TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) prog (bitsToNat (fa x)) 0 (fb x).length with
      | none => exact Nat.zero_le _
      | some m =>
          have hm_bd := evalRAM2Nat_zero_bound prog (bitsToNat (fp x)) (bitsToNat (fa x)) 0
            (fb x).length hprog_const hev
          have h2 : 1 ≤ 2 := Nat.succ_pos 1
          have hax := lt_of_lt_of_le (bitsToNat_lt_two_pow (fa x)) (Nat.pow_le_pow_right h2 hal)
          have hpx := lt_of_lt_of_le (bitsToNat_lt_two_pow (fp x)) (Nat.pow_le_pow_right h2 hpl)
          have h1pow : 1 ≤ 2 ^ Bp := Nat.one_le_pow _ _ h2
          have h2pow : 1 ≤ 2 ^ Ba := Nat.one_le_pow _ _ h2
          have htotpow : 1 ≤ 2 ^ (Ba + Bp) := Nat.one_le_pow _ _ h2
          have hmax_le : max (bitsToNat (fa x)) (max 0 (bitsToNat (fp x))) + 1 ≤ 2 ^ (Ba + Bp) :=
            Nat.succ_le_of_lt (max_lt
              (lt_of_lt_of_le hax (by rw [Nat.pow_add]; exact Nat.le_mul_of_pos_right _ h1pow))
              (max_lt htotpow (lt_of_lt_of_le hpx (by rw [Nat.pow_add]; exact Nat.le_mul_of_pos_left _ h2pow))))
          have hm_pow : m ≤ 2 ^ (Ba + Bp + Bb) := by
            calc m ≤ (max (bitsToNat (fa x)) (max 0 (bitsToNat (fp x))) + 1) * 2 ^ (fb x).length := hm_bd
              _ ≤ 2 ^ (Ba + Bp) * 2 ^ Bb := Nat.mul_le_mul hmax_le (Nat.pow_le_pow_right h2 hbl)
              _ = 2 ^ (Ba + Bp + Bb) := (Nat.pow_add _ _ _).symm
          have hnat := natToBits_length_le_of_le_pow (Ba + Bp + Bb) m hm_pow
          dsimp only; clear * - hnat; omega
    have hlt : res.length + (fb x).length + (fp x).length + (fa x).length < r₃ := by
      clear * - hres_len hbl hpl hal hr₃m; omega
    refine ⟨r₃ - (res.length + (fb x).length + (fp x).length + (fa x).length + 1), ?_⟩
    rw [show C * n ^ D = (C * n ^ D - 1) + 1 by clear * - hCnD_pos; omega]
    simp only [evalExpr, hr₁, hr₂, hr₃, prog, res, hlt, ↓reduceIte]

private theorem polyTimeFn_budgetPlusOne (c k : Nat) :
    PolyTimeFn (fun z => List.replicate (c * ((fstWord z).length + 1) ^ k + 1) true) := by
  by_cases hc : c = 0
  · subst hc
    simpa only [Nat.zero_mul, Nat.zero_add, List.replicate_one] using polyTimeFn_const [true]
  · have hpb := polyTimeFn_polyBudget_of (polyTimeFn_const (List.replicate (c - 1) true)) polyTimeFn_fst k
    have hlen : (List.replicate (c - 1) true).length + 1 = c := by
      simp only [List.length_replicate]; omega
    have hpb' : PolyTimeFn (fun z => List.replicate (c * ((fstWord z).length + 1) ^ k) true) := by
      simpa only [hlen] using hpb
    simpa only [List.replicate_succ] using polyTimeFn_consBit_of hpb' true

private theorem polyTimeFn_budgetZero (c k : Nat) :
    PolyTimeFn (fun z => List.replicate (c * ((fstWord z).length + 1) ^ k) true) := by
  by_cases hc : c = 0
  · subst hc
    simpa only [Nat.zero_mul, List.replicate_zero] using polyTimeFn_const []
  · have hpb := polyTimeFn_polyBudget_of (polyTimeFn_const (List.replicate (c - 1) true)) polyTimeFn_fst k
    have hlen : (List.replicate (c - 1) true).length + 1 = c := by
      simp only [List.length_replicate]; omega
    simpa only [hlen] using hpb

private theorem polyTimeFn_zeroRAMCheck (p : TFNPUniversalQ4.Prog) (cV kV cW kW : Nat)
    {inputWord : Word → Word} {inputNat : Word → Nat}
    (harg : PolyTimeFn (fun z => pairNatW (inputWord (fstWord z)) (sndWord z)))
    (hbit : ∀ w, bitsToNat (inputWord w) = inputNat w) :
    PolyTimeFn (fun z =>
      [decide ((sndWord z).length ≤ cW * ((fstWord z).length + 1) ^ kW) &&
        (TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p (inputNat (fstWord z)) (bitsToNat (sndWord z))
          (cV * ((fstWord z).length + 1) ^ kV) == some 1)]) := by
  have hlen_ok : PolyTimeFn (fun z => [decide ((sndWord z).length ≤ cW * ((fstWord z).length + 1) ^ kW)]) :=
    (polyTimeFn_comp polyTimeFn_lenLe (polyTimeFn_pair polyTimeFn_snd (polyTimeFn_budgetZero cW kW))).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
  have hsim := polyTimeFn_simZeroRAM
    (polyTimeFn_const (natToBits (Encodable.encode (wrapPairProg p))))
    harg (polyTimeFn_budgetPlusOne cV kV)
  have hsim_eq : PolyTimeFn (fun z =>
      match TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p
          (inputNat (fstWord z)) (bitsToNat (sndWord z))
          (cV * ((fstWord z).length + 1) ^ kV) with
      | none => []
      | some n => natToBits n) :=
    hsim.of_eq fun z => by
      simp only [bitsToNat_natToBits, Encodable.encodek, Option.getD_some,
        bitsToNat_pairNatW, hbit, List.length_replicate, evalRAM2Nat_wrapPair]
  have hram_ok : PolyTimeFn (fun z =>
      [TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p
        (inputNat (fstWord z)) (bitsToNat (sndWord z))
        (cV * ((fstWord z).length + 1) ^ kV) == some 1]) := by
    refine (polyTimeFn_eq hsim_eq (polyTimeFn_const [true])).of_eq fun z => ?_
    cases hev : TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p
        (inputNat (fstWord z)) (bitsToNat (sndWord z))
        (cV * ((fstWord z).length + 1) ^ kV) with
    | none => rfl
    | some m =>
        dsimp only
        by_cases hm : m = 1
        · subst hm; have hn1 : natToBits 1 = [true] := (natToBits_eq_singleton_true_iff 1).mpr rfl
          rw [hn1, beq_self_eq_true, beq_self_eq_true]
        · have hne : natToBits m ≠ [true] := fun h => hm ((natToBits_eq_singleton_true_iff m).mp h)
          rw [beq_false_of_ne hne, beq_false_of_ne (fun h => hm (Option.some.inj h))]
  exact (polyTimeFn_iteBool hlen_ok hram_ok (polyTimeFn_const [false])).of_eq fun z => by
    cases hd : decide ((sndWord z).length ≤ cW * ((fstWord z).length + 1) ^ kW) <;>
      simp only [hd, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Any clocked zero-oracle `TFNPUniversalQ4.Prog` verifier (`cV, kV`) with polynomial witness bound
(`cW, kW`) on binary input `x` produces a genuine `VerifiableSearchProblem` (zero custom axioms). -/
def tfnpZeroSearchProblem (p : TFNPUniversalQ4.Prog) (cV kV cW kW : Nat) :
    VerifiableSearchProblem where
  rel x y :=
    y.length ≤ cW * (x.length + 1) ^ kW ∧
      TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p (bitsToNat x) (bitsToNat y)
        (cV * (x.length + 1) ^ kV) = some 1
  verify x y :=
    decide (y.length ≤ cW * (x.length + 1) ^ kW) &&
      (TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p (bitsToNat x) (bitsToNat y)
        (cV * (x.length + 1) ^ kV) == some 1)
  verify_poly := polyTimeFn_zeroRAMCheck p cV kV cW kW
    (inputWord := id) (inputNat := bitsToNat) polyTimeFn_pairNatW (fun _ => rfl)
  verify_spec x y := by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, iff_self]
  polyBound := ⟨cW, kW, fun _ _ hw => hw.1⟩

/-- Unary security-parameter (`n = x.length`) variant of `tfnpZeroSearchProblem`, matching `TFNPUniversalQ4`
problems such as `vProgPPP` whose clock `25 * (n + 1)` and witness size `O(n)` are polynomial in `n = |x|`. -/
def tfnpZeroUnarySearchProblem (p : TFNPUniversalQ4.Prog) (cV kV cW kW : Nat) :
    VerifiableSearchProblem where
  rel x y :=
    y.length ≤ cW * (x.length + 1) ^ kW ∧
      TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p x.length (bitsToNat y)
        (cV * (x.length + 1) ^ kV) = some 1
  verify x y :=
    decide (y.length ≤ cW * (x.length + 1) ^ kW) &&
      (TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) p x.length (bitsToNat y)
        (cV * (x.length + 1) ^ kV) == some 1)
  verify_poly := polyTimeFn_zeroRAMCheck p cV kV cW kW
    (inputWord := fun w => natToBits w.length) (inputNat := List.length)
    ((polyTimeFn_comp polyTimeFn_pairNatW
      (polyTimeFn_pair (polyTimeFn_binLen_of polyTimeFn_fst) polyTimeFn_snd)).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord])
    (fun w => bitsToNat_natToBits w.length)
  verify_spec x y := by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, iff_self]
  polyBound := ⟨cW, kW, fun _ _ hw => hw.1⟩

/-- Unrelativized zero-oracle `PPP` (`TFNPUniversalQ4.vProgPPP`, clock `25 * (|x| + 1)`) as a concrete
`VerifiableSearchProblem`. -/
def zeroPPPSearchProblem : VerifiableSearchProblem :=
  tfnpZeroUnarySearchProblem TFNPUniversalQ4.vProgPPP 25 1 3 1

section SwitchedTFNPBridge
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private def zeroOracleDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “r x y. r = 0”

private theorem zeroOracleDef_eval (v : Fin 3 → Nat) :
    zeroOracleDef.val.Eval v Empty.elim ↔ v 0 = (0 : Nat) := by
  simp [zeroOracleDef]

private instance zeroOracle_defined :
    𝚺ᴬ₁-Function₂ (fun _ _ : Nat => (0 : Nat)) via zeroOracleDef :=
  .mk fun v => zeroOracleDef_eval v

private theorem le_foundation_iff_nat (a b : Nat) :
    @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation a b ↔ Nat.le a b := by
  simpa [Nat.cast_id] using TFNPUniversalQ4.le_natCast_iff_nat (V := Nat) a b

private theorem foundation_natCast_eq (n : Nat) :
    @Nat.cast Nat (FFL.FirstOrder.Arithmetic.instCommSemiring_foundation (M := Nat)).toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast n = n := by
  let am : AddMonoidWithOne Nat :=
    (FFL.FirstOrder.Arithmetic.instCommSemiring_foundation (M := Nat)).toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
  induction n with
  | zero => exact @Nat.cast_zero Nat am
  | succ k ih => rw [@Nat.cast_succ Nat am k, ih]

/-- Under the zero oracle, `vProgPPP` accepts witness `1` on input `n` within `25 * (n + 1)` steps. -/
theorem zeroPPPSearchProblem_eval_one (n : Nat) :
    TFNPUniversalQ4.evalRAM2Nat (fun _ _ => 0) TFNPUniversalQ4.vProgPPP n 1 (25 * (n + 1)) = some 1 := by
  have h1eq : (1 : Nat) = ⟪(0 : Nat), (1 : Nat)⟫ := by
    simpa [Nat.cast_id, Nat.pair] using PNP.ArithmeticRegisterExecution.pair_natCast (V := Nat) 0 1
  have hexec := (TFNPUniversalQ4.vProgPPP_execV (V := Nat) (ODef := zeroOracleDef)
    (O := fun _ _ => 0) n 1).2
  have hp1 : π₁ (1 : Nat) = 0 := by conv_lhs => rw [h1eq]; exact pi₁_pair 0 1
  have hp2 : π₂ (1 : Nat) = 1 := by conv_lhs => rw [h1eq]; exact pi₂_pair 0 1
  have hpow2 : @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation (π₂ (1 : Nat))
      (PNP.ArithmeticEvaluator.power (2 : Nat) n) := by
    rw [hp2]
    have hpow : PNP.ArithmeticEvaluator.power (2 : Nat) n = 2 ^ n := by simp
    rw [hpow]
    exact (le_foundation_iff_nat 1 (2 ^ n)).mpr (Nat.one_le_pow n 2 (by omega))
  have hrhs : π₁ (1 : Nat) < π₂ (1 : Nat) ∧
      @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation (π₂ (1 : Nat))
        (PNP.ArithmeticEvaluator.power (2 : Nat) n) ∧
      (0 : Nat) = (0 : Nat) := ⟨by omega, hpow2, rfl⟩
  have hevV := hexec.mpr hrhs
  rw [foundation_natCast_eq, PNP.ArithmeticEvaluator.power_one] at hevV
  have hcorr := TFNPUniversalQ4.evalRAM2V_nat_correspondence zeroOracleDef (fun _ _ => 0)
    TFNPUniversalQ4.vProgPPP n 1 (25 * (n + 1))
  have hevV' : TFNPUniversalQ4.evalRAM2V zeroOracleDef (fun _ _ => 0) (Encodable.encode TFNPUniversalQ4.vProgPPP)
      n 1 (25 * (n + 1)) = Encodable.encode (some 1 : Option Nat) := by
    change _ = (2 : Nat)
    convert hevV using 1
    · rfl
    · rw [← @one_add_one_eq_two Nat
        (FFL.FirstOrder.Arithmetic.instCommSemiring_foundation (M := Nat)).toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne]
      rfl
  rw [hcorr] at hevV'
  exact Encodable.encode_injective hevV'

/-- The single-bit word `[true]` (encoding `1`) is a valid witness for `zeroPPPSearchProblem` on every input `x`. -/
theorem zeroPPPSearchProblem_rel_one (x : Word) :
    zeroPPPSearchProblem.rel x [true] := by
  refine ⟨by simp only [List.length_singleton, Nat.pow_one]; omega, ?_⟩
  have hb1 : bitsToNat [true] = 1 := by simp [bitsToNat]
  simpa only [Nat.pow_one, hb1] using zeroPPPSearchProblem_eval_one x.length

/-- `zeroPPPSearchProblem` is total, witnessed uniformly by `[true]`. -/
theorem zeroPPPSearchProblem_total : ∀ x : Word, ∃ y : Word, zeroPPPSearchProblem.rel x y :=
  fun x => ⟨[true], zeroPPPSearchProblem_rel_one x⟩

/-- `zeroPPPSearchProblem` lies in `FP`, solved by the constant function `fun _ => [true]`. -/
theorem zeroPPPSearchProblem_inFP : InFP zeroPPPSearchProblem.toSearchProblem :=
  ⟨fun _ => [true], polyTimeFn_const [true], zeroPPPSearchProblem_rel_one⟩

private theorem searchTotal_extract (E2 : 𝚺ᴬ₁.Semisentence 5) (g : Nat → Nat → Nat → Nat → Nat)
    (hE2 : ∀ v : Fin 5 → Nat, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat)
    (h : Nat↓[ℒₒᵣ] ⊧ TFNPUniversalQ4.tfnpSearchTotalOf E2 vCode cV kV) :
    ∀ n : Nat, ∃ y : Nat, g vCode n y (cV * (n + 1) ^ kV) = 2 := by
  rw [models_iff] at h
  have hev : (TFNPUniversalQ4.tfnpSearchTotalOf E2 vCode cV kV).Evalb (M := Nat) ![] ↔
      ∀ x : Nat, ∃ y : Nat, (2 : Nat) = g vCode x y (cV * (x + 1) ^ kV) := by
    simp [TFNPUniversalQ4.tfnpSearchTotalOf, Semiformula.Evalb, hE2, numeral_eq_natCast]
    exact Iff.rfl
  rw [hev] at h
  intro n
  obtain ⟨y, hv⟩ := h n
  exact ⟨y, hv.symm⟩

/-- Computable `#[]`-axiom `SearchProblem` for `TFNPUniversalQ4.vProgPPP` relativized to `switchedOracleNat`. -/
def switchedNatPPPSearchProblem : SearchProblem where
  rel x y :=
    y.length ≤ 3 * (x.length + 1) ∧
      TFNPUniversalQ4.evalRAM2Nat TFNPUniversalQ4.switchedOracleNat TFNPUniversalQ4.vProgPPP
        x.length (bitsToNat y) (25 * (x.length + 1)) = some 1

/-- Standard-model `TotalSearchProblem` for `TFNPUniversalQ4`'s syntactic `PPP^O` instance
(`switchedOracleV`), unconditionally total via `TFNPUniversalQ4.switched_pa_search_total`. -/
noncomputable def switchedPPPSearchProblem : TotalSearchProblem where
  rel x y :=
    y.length ≤ 3 * (x.length + 1) ∧
      TFNPUniversalQ4.evalRAM2Nat (TFNPUniversalQ4.switchedOracleV (V := Nat)) TFNPUniversalQ4.vProgPPP
        x.length (bitsToNat y) (25 * (x.length + 1)) = some 1
  polyBound := ⟨3, 1, fun _ _ hw => by simpa only [Nat.pow_one] using hw.1⟩
  total x := by
    have hsound := Theory.Proof.sound TFNPUniversalQ4.switched_pa_search_total
      (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)
    have hevAll := searchTotal_extract
      (TFNPUniversalQ4.evalRAM2Def TFNPUniversalQ4.switchedOracleDef)
      (TFNPUniversalQ4.evalRAM2V TFNPUniversalQ4.switchedOracleDef (TFNPUniversalQ4.switchedOracleV (V := Nat)))
      (TFNPUniversalQ4.evalRAM2Def_eval_vec TFNPUniversalQ4.switchedOracleDef (TFNPUniversalQ4.switchedOracleV (V := Nat)))
      TFNPUniversalQ4.vCodePPP 25 1 hsound
    obtain ⟨y, hev'⟩ := hevAll x.length
    have hexec := (TFNPUniversalQ4.vProgPPP_execV (V := Nat)
      (ODef := TFNPUniversalQ4.switchedOracleDef)
      (O := TFNPUniversalQ4.switchedOracleV (V := Nat)) x.length y).2
    rw [foundation_natCast_eq, PNP.ArithmeticEvaluator.power_one] at hexec
    have hevP : TFNPUniversalQ4.evalRAM2V TFNPUniversalQ4.switchedOracleDef
        (TFNPUniversalQ4.switchedOracleV (V := Nat)) TFNPUniversalQ4.vCodePPP
        x.length y (25 * (x.length + 1)) = 2 := by
      simpa only [Nat.pow_one] using hev'
    have hspec := hexec.mp (by
      convert hevP using 1
      · rfl
      · rw [← @one_add_one_eq_two Nat
          (FFL.FirstOrder.Arithmetic.instCommSemiring_foundation (M := Nat)).toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne]
        rfl)
    have hy_pair : y = ⟪y.unpair.1, y.unpair.2⟫ := by
      rw [show ⟪y.unpair.1, y.unpair.2⟫ = Nat.pair y.unpair.1 y.unpair.2 from by
        simpa [Nat.cast_id] using (PNP.ArithmeticRegisterExecution.pair_natCast (V := Nat) y.unpair.1 y.unpair.2).symm]
      exact (Nat.pair_unpair y).symm
    have hp1 : π₁ y = y.unpair.1 := by conv_lhs => rw [hy_pair]; simp [pi₁_pair]
    have hp2 : π₂ y = y.unpair.2 := by conv_lhs => rw [hy_pair]; simp [pi₂_pair]
    have hpow2 : PNP.ArithmeticEvaluator.power (2 : Nat) x.length = 2 ^ x.length := by simp
    have hlt12 : y.unpair.1 < y.unpair.2 := by rw [← hp1, ← hp2]; exact hspec.1
    have hy2_le : y.unpair.2 ≤ 2 ^ x.length :=
      (le_foundation_iff_nat y.unpair.2 (2 ^ x.length)).mp (by rw [← hp2, ← hpow2]; exact hspec.2.1)
    have hy12 : y.unpair.1 < y.unpair.2 ∧ y.unpair.2 ≤ 2 ^ x.length := ⟨hlt12, hy2_le⟩
    have hy_le : y ≤ 2 ^ (3 * x.length + 2) := by
      have hpair : y = Nat.pair y.unpair.1 y.unpair.2 := (Nat.pair_unpair y).symm
      rw [hpair, Nat.pair]
      simp only [hy12.1, ↓reduceIte]
      have hsq : y.unpair.2 * y.unpair.2 ≤ 2 ^ x.length * 2 ^ x.length := Nat.mul_le_mul hy12.2 hy12.2
      have hpow_add : 2 ^ x.length * 2 ^ x.length = 2 ^ (2 * x.length) := by
        rw [← Nat.pow_add, Nat.two_mul]
      have h1pow : 2 ^ x.length ≤ 2 ^ (2 * x.length) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2pow : 2 ^ (2 * x.length) + 2 ^ (2 * x.length) = 2 * 2 ^ (2 * x.length) := by omega
      have h3pow : 2 * 2 ^ (2 * x.length) = 2 ^ (2 * x.length + 1) := by rw [← Nat.pow_succ']
      have h4pow : 2 ^ (2 * x.length + 1) ≤ 2 ^ (3 * x.length + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlen : (natToBits y).length ≤ 3 * (x.length + 1) := by
      have := natToBits_length_le_of_le_pow (3 * x.length + 2) y hy_le
      omega
    refine ⟨natToBits y, hlen, ?_⟩
    rw [bitsToNat_natToBits]
    have hcorr := TFNPUniversalQ4.evalRAM2V_nat_correspondence
      TFNPUniversalQ4.switchedOracleDef (TFNPUniversalQ4.switchedOracleV (V := Nat))
      TFNPUniversalQ4.vProgPPP x.length y (25 * (x.length + 1))
    have hev25 : TFNPUniversalQ4.evalRAM2V TFNPUniversalQ4.switchedOracleDef
        (TFNPUniversalQ4.switchedOracleV (V := Nat)) (Encodable.encode TFNPUniversalQ4.vProgPPP)
        x.length y (25 * (x.length + 1)) = Encodable.encode (some 1 : Option Nat) := by
      have h2enc : (2 : Nat) = Encodable.encode (some 1 : Option Nat) := rfl
      rw [h2enc] at hev'
      simpa only [PNP.ArithmeticEvaluator.power_one, Nat.pow_one, TFNPUniversalQ4.vCodePPP] using hev'
    rw [hcorr] at hev25
    exact Encodable.encode_injective hev25

/-- Under `[Entailment.Consistent Peano]`, the switched oracle vanishes in `Nat`, so `switchedNatPPPSearchProblem` agrees pointwise with `zeroPPPSearchProblem`. -/
theorem switchedNatPPPSearchProblem_eq_zero_of_consistent [Entailment.Consistent Peano] :
    ∀ x y : Word, switchedNatPPPSearchProblem.rel x y ↔ zeroPPPSearchProblem.rel x y := by
  intro x y
  have ho : TFNPUniversalQ4.switchedOracleNat = fun _ _ => 0 := by
    funext n u
    exact TFNPUniversalQ4.switchedOracleNat_eq_zero_of_consistent n u
  simp only [switchedNatPPPSearchProblem, zeroPPPSearchProblem, tfnpZeroUnarySearchProblem,
    ho, Nat.pow_one]

/-- Under `[Entailment.Consistent Peano]`, `switchedPPPSearchProblem` agrees pointwise with `zeroPPPSearchProblem`. -/
theorem switchedPPPSearchProblem_eq_zero_of_consistent [Entailment.Consistent Peano] :
    ∀ x y : Word, switchedPPPSearchProblem.rel x y ↔ zeroPPPSearchProblem.rel x y := by
  intro x y
  have ho : TFNPUniversalQ4.switchedOracleV (V := Nat) = fun _ _ => 0 := by
    funext n u
    rw [← TFNPUniversalQ4.switchedOracleNat_eq_switchedOracleV_of_consistent n u,
      TFNPUniversalQ4.switchedOracleNat_eq_zero_of_consistent n u]
  simp only [switchedPPPSearchProblem, zeroPPPSearchProblem, tfnpZeroUnarySearchProblem,
    ho, Nat.pow_one]

/-- Complete `TFNPUniversalQ4` Heyting Bridge (`switched_tfnp_heyting_bridge`):
combines (1) `TFNPUniversalQ4.tfnp_headline_separation` (showing `uTFNPCode vCodePPP` satisfies
`TFNP_Q4`, fails `TFNP_Q1..Q3`, and realizes strict double-negation `Heyting ⊢ ∼∼φ`, `Heyting ⊬ φ`,
`Heyting ⊬ ∼∼φ 🡒 φ`), (2) standard-model collapse of `switchedPPPSearchProblem` and
`switchedNatPPPSearchProblem` to the `FP`-solvable `VerifiableSearchProblem` `zeroPPPSearchProblem`,
and (3) the Heyting consistency & finite-window dichotomy laws on `zeroPPPSearchProblem`. -/
theorem switched_tfnp_heyting_bridge [Entailment.Consistent Peano] :
    (Peano ⊢ TFNPUniversalQ4.tfnpSearchTotal TFNPUniversalQ4.switchedOracleDef TFNPUniversalQ4.vCodePPP 25 1) ∧
    TFNPUniversalQ4.TFNP_Q4 TFNPUniversalQ4.switchedOracleDef TFNPUniversalQ4.vCodePPP 25 1 ∧
    ¬TFNPUniversalQ4.TFNP_Q1 TFNPUniversalQ4.switchedOracleDef TFNPUniversalQ4.vCodePPP 25 1 ∧
    (StandardRoot.Heyting ⊢ ∼∼(StandardRoot.intuitionisticReading
      ((TFNPUniversalQ4.tfnpPsi TFNPUniversalQ4.switchedOracleDef TFNPUniversalQ4.vCodePPP 25 1)/[(↑(TFNPUniversalQ4.uTFNPCode TFNPUniversalQ4.vCodePPP) : ClosedTerm ℒₒᵣ)]))) ∧
    (StandardRoot.Heyting ⊬ StandardRoot.intuitionisticReading
      ((TFNPUniversalQ4.tfnpPsi TFNPUniversalQ4.switchedOracleDef TFNPUniversalQ4.vCodePPP 25 1)/[(↑(TFNPUniversalQ4.uTFNPCode TFNPUniversalQ4.vCodePPP) : ClosedTerm ℒₒᵣ)])) ∧
    InFP zeroPPPSearchProblem.toSearchProblem ∧
    (∀ x y : Word, switchedNatPPPSearchProblem.rel x y ↔ zeroPPPSearchProblem.rel x y) ∧
    (∀ x y : Word, switchedPPPSearchProblem.rel x y ↔ zeroPPPSearchProblem.rel x y) ∧
    (∀ (R : SearchProblem) (d : Nat),
      PolyReduces R zeroPPPSearchProblem.toSearchProblem →
      PolyReduces R (searchNegDeg d zeroPPPSearchProblem.toSearchProblem) → InFP R) ∧
    (∀ d m : Nat,
      (∃ a : Word,
        a.length ≤ 3 * (m + 1) ^ 2 ∧
        ∀ x : Word, x.length = m →
          zeroPPPSearchProblem.rel x (univCombiner zeroPPPSearchProblem d a x)) ∨
      ∃ a' : Word,
        a'.length ≤ 3 * (m + 1) ^ 2 ∧
        ∀ M : Word, M.length = m →
          (searchNegDeg d zeroPPPSearchProblem.toSearchProblem).rel M
            (univRefuter zeroPPPSearchProblem d a' M)) := by
  have hsep := TFNPUniversalQ4.tfnp_headline_separation
  refine ⟨hsep.2.1, hsep.2.2.2.1, hsep.2.2.2.2.2.1, hsep.2.2.2.2.2.2.2.2.2.1,
    hsep.2.2.2.2.2.2.2.2.2.2.1, zeroPPPSearchProblem_inFP,
    switchedNatPPPSearchProblem_eq_zero_of_consistent,
    switchedPPPSearchProblem_eq_zero_of_consistent, ?_, ?_⟩
  · intro R d h1 h2
    exact reduces_to_both_and_refute_implies_fp h1 h2
  · intro d m
    exact constructive_search_or_refute_window_dichotomy zeroPPPSearchProblem d m

end SwitchedTFNPBridge

end TFNPBridge

end I12b

/-! ## Section 5: Intuitionistic Logic `LJPropositional` Bridge & Unconditional Failure of Classical `LEM` / Peirce -/

section I12c

namespace SearchIdeal

/-- `SearchIdeal` is nontrivial (`⊥ ≠ ⊤`), witnessed by unsolvable `topSearch`. -/
instance : Nontrivial SearchIdeal where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have hmem : (⊥ : SearchIdeal).mem topSearch := h ▸ trivial
    obtain ⟨f, _, hf⟩ := hmem
    exact hf []⟩

end SearchIdeal

/-- `Heyting.Model` wrapping `SearchIdeal` with propositional atoms interpreted as principal
search-problem ideals. -/
def searchHeytingModel (ρ : Nat → SearchProblem) : FFL.Propositional.Heyting.Model Nat where
  Algebra := SearchIdeal
  valAtom i := SearchIdeal.principal (ρ i)

/-- Interpret an intuitionistic propositional formula in `SearchIdeal` directly. -/
def evalIPCOnIdeal (φ : FFL.Propositional.Formula Nat) (v : Nat → SearchIdeal) : SearchIdeal :=
  FFL.Propositional.Formula.hVal v φ

/-- Interpret an intuitionistic propositional formula on a search-problem valuation `ρ : Nat → SearchProblem`
into the Heyting algebra `SearchIdeal` (`⊥ ↦ FP`, `∧ ↦ searchMeet`, `∨ ↦ searchJoin`, `→ ↦ refutation arrow`). -/
def evalIPCOnSearch (φ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) : SearchIdeal :=
  evalIPCOnIdeal φ (fun i => SearchIdeal.principal (ρ i))

/-- Evaluating an atomic formula `.atom i` in `SearchIdeal` returns `v i`. -/
@[simp] theorem evalIPCOnIdeal_atom (i : Nat) (v : Nat → SearchIdeal) :
    evalIPCOnIdeal (.atom i) v = v i := rfl
/-- Evaluating `⊥` in `SearchIdeal` returns `⊥`. -/
@[simp] theorem evalIPCOnIdeal_falsum (v : Nat → SearchIdeal) :
    evalIPCOnIdeal ⊥ v = ⊥ := rfl
/-- Evaluating `⊤` in `SearchIdeal` returns `⊤`. -/
@[simp] theorem evalIPCOnIdeal_verum (v : Nat → SearchIdeal) :
    evalIPCOnIdeal ⊤ v = ⊤ := FFL.Propositional.Formula.hVal_verum v
/-- Evaluating `φ ⋏ ψ` in `SearchIdeal` returns the ideal meet `⊓`. -/
@[simp] theorem evalIPCOnIdeal_and (φ ψ : FFL.Propositional.Formula Nat) (v : Nat → SearchIdeal) :
    evalIPCOnIdeal (φ ⋏ ψ) v = evalIPCOnIdeal φ v ⊓ evalIPCOnIdeal ψ v := rfl
/-- Evaluating `φ ⋎ ψ` in `SearchIdeal` returns the ideal join `⊔`. -/
@[simp] theorem evalIPCOnIdeal_or (φ ψ : FFL.Propositional.Formula Nat) (v : Nat → SearchIdeal) :
    evalIPCOnIdeal (φ ⋎ ψ) v = evalIPCOnIdeal φ v ⊔ evalIPCOnIdeal ψ v := rfl
/-- Evaluating `φ 🡒 ψ` in `SearchIdeal` returns the Heyting implication `⇨`. -/
@[simp] theorem evalIPCOnIdeal_imp (φ ψ : FFL.Propositional.Formula Nat) (v : Nat → SearchIdeal) :
    evalIPCOnIdeal (φ 🡒 ψ) v = evalIPCOnIdeal φ v ⇨ evalIPCOnIdeal ψ v := rfl
/-- Evaluating `∼φ` in `SearchIdeal` returns the Heyting pseudocomplement `(·)ᶜ`. -/
@[simp] theorem evalIPCOnIdeal_neg (φ : FFL.Propositional.Formula Nat) (v : Nat → SearchIdeal) :
    evalIPCOnIdeal (∼φ) v = (evalIPCOnIdeal φ v)ᶜ := FFL.Propositional.Formula.hVal_neg v φ

/-- Evaluating `.atom i` under `ρ : Nat → SearchProblem` yields `SearchIdeal.principal (ρ i)`. -/
@[simp] theorem evalIPCOnSearch_atom (i : Nat) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch (.atom i) ρ = SearchIdeal.principal (ρ i) := rfl
/-- Evaluating `⊥` under `evalIPCOnSearch` yields `⊥`. -/
@[simp] theorem evalIPCOnSearch_falsum (ρ : Nat → SearchProblem) :
    evalIPCOnSearch ⊥ ρ = ⊥ := rfl
/-- Evaluating `⊤` under `evalIPCOnSearch` yields `⊤`. -/
@[simp] theorem evalIPCOnSearch_verum (ρ : Nat → SearchProblem) :
    evalIPCOnSearch ⊤ ρ = ⊤ := evalIPCOnIdeal_verum _
/-- Evaluating `φ ⋏ ψ` under `evalIPCOnSearch` yields the ideal meet `⊓`. -/
@[simp] theorem evalIPCOnSearch_and (φ ψ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch (φ ⋏ ψ) ρ = evalIPCOnSearch φ ρ ⊓ evalIPCOnSearch ψ ρ := rfl
/-- Evaluating `φ ⋎ ψ` under `evalIPCOnSearch` yields the ideal join `⊔`. -/
@[simp] theorem evalIPCOnSearch_or (φ ψ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch (φ ⋎ ψ) ρ = evalIPCOnSearch φ ρ ⊔ evalIPCOnSearch ψ ρ := rfl
/-- Evaluating `φ 🡒 ψ` under `evalIPCOnSearch` yields the Heyting implication `⇨`. -/
@[simp] theorem evalIPCOnSearch_imp (φ ψ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch (φ 🡒 ψ) ρ = evalIPCOnSearch φ ρ ⇨ evalIPCOnSearch ψ ρ := rfl
/-- Evaluating `∼φ` under `evalIPCOnSearch` yields the Heyting pseudocomplement `(·)ᶜ`. -/
@[simp] theorem evalIPCOnSearch_neg (φ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch (∼φ) ρ = (evalIPCOnSearch φ ρ)ᶜ := evalIPCOnIdeal_neg _ _

/-- `topSearch` does not reduce to `botSearch` (non-degeneracy of the search-problem lattice). -/
theorem not_polyReduces_topSearch_botSearch : ¬ PolyReduces topSearch botSearch := by
  intro h
  have hfp := (inFP_iff_reduces_bot topSearch).mpr h
  obtain ⟨f, _, hf⟩ := hfp
  exact hf []

/-- For every assignment `ρ`, `searchHeytingModel ρ` validates all axioms of intuitionistic propositional logic `Hilbert.Int`. -/
theorem searchHeytingModel_models_int (ρ : Nat → SearchProblem) :
    (searchHeytingModel ρ) ⊧* (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) := by
  constructor
  intro φ hφ
  rcases hφ with ⟨ψ, rfl⟩
  change (FFL.Propositional.Formula.hVal (searchHeytingModel ρ).valAtom (⊥ 🡒 ψ) : SearchIdeal) = ⊤
  simp [FFL.Propositional.Formula.hVal]

/-- **`ipc_sound_on_search_ideal`:**
Every intuitionistically provable propositional tautology (`Hilbert.Int ⊢ φ`) evaluates to `⊤`
on every valuation `v : Nat → SearchIdeal`. -/
theorem ipc_sound_on_search_ideal
    (φ : FFL.Propositional.Formula Nat)
    (hφ : (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ)
    (v : Nat → SearchIdeal) : evalIPCOnIdeal φ v = ⊤ := by
  let M : FFL.Propositional.Heyting.Model Nat := { Algebra := SearchIdeal, valAtom := v }
  have hM : M ⊧* (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) := by
    constructor
    intro ψ hψ
    rcases hψ with ⟨χ, rfl⟩
    change (FFL.Propositional.Formula.hVal M.valAtom (⊥ 🡒 χ) : SearchIdeal) = ⊤
    simp [FFL.Propositional.Formula.hVal]
  exact FFL.Propositional.Heyting.Model.mod_models_iff.mp
    (FFL.Propositional.Heyting.Model.sound hφ) M hM

/-- **`ipc_sound_on_search_lattice`:**
Every intuitionistically provable propositional tautology (`Hilbert.Int ⊢ φ`) evaluates to `⊤`
under every `SearchProblem` assignment `ρ : Nat → SearchProblem`, translating black-box into
polynomial-time search-problem reducibility and refutation laws. -/
theorem ipc_sound_on_search_lattice
    (φ : FFL.Propositional.Formula Nat)
    (hφ : (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ)
    (ρ : Nat → SearchProblem) : evalIPCOnSearch φ ρ = ⊤ :=
  ipc_sound_on_search_ideal φ hφ (fun i => SearchIdeal.principal (ρ i))

/-- `evalIPCOnSearch (φ 🡒 ψ) ρ = ⊤` iff `evalIPCOnSearch φ ρ ≤ evalIPCOnSearch ψ ρ` in `SearchIdeal`. -/
theorem evalIPCOnSearch_imply_iff (φ ψ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch (φ 🡒 ψ) ρ = ⊤ ↔ evalIPCOnSearch φ ρ ≤ evalIPCOnSearch ψ ρ := by
  simp only [evalIPCOnSearch_imp, himp_eq_top_iff]

/-- Validity of `.atom 0 🡒 .atom 1` under `(S, T)` is equivalent to `PolyReduces S T`. -/
theorem evalIPCOnSearch_atom_imply_iff (S T : SearchProblem) :
    evalIPCOnSearch (.atom 0 🡒 .atom 1) (fun i => if i = 0 then S else T) = ⊤ ↔ PolyReduces S T := by
  rw [evalIPCOnSearch_imply_iff]
  simpa using SearchIdeal.principal_le_iff S T

/-- Black-box IPC corollary: `∼(p ⋏ ∼p)` holds unconditionally on every `SearchProblem`,
yielding `R ≤ S → R ≤ Refute_d(S) → InFP R` for every `VerifiableSearchProblem`. -/
theorem ipc_noncontradiction_on_search (R : SearchProblem) (S : VerifiableSearchProblem) (d : Nat)
    (hRS : PolyReduces R S.toSearchProblem)
    (hRneg : PolyReduces R (searchNegDeg d S.toSearchProblem)) : InFP R :=
  reduces_to_both_and_refute_implies_fp hRS hRneg

/-- Black-box IPC corollary (`(p 🡒 q) 🡒 (∼q 🡒 ∼p)`): every `PolyReduces R S` between
`VerifiableSearchProblem`s contraposes onto degree-indexed refutations (`Refute(S) ≤ Refute(R)`),
using the intuitionistic `SearchIdeal` ordering. -/
theorem ipc_contraposition_on_search (R S : VerifiableSearchProblem)
    (hRS : PolyReduces R.toSearchProblem S.toSearchProblem) (d : Nat) :
    ∃ d' : Nat, PolyReduces (searchNegDeg d S.toSearchProblem) (searchNegDeg d' R.toSearchProblem) := by
  have hle : SearchIdeal.principal R.toSearchProblem ≤ SearchIdeal.principal S.toSearchProblem :=
    (SearchIdeal.principal_le_iff R.toSearchProblem S.toSearchProblem).mpr hRS
  have hneg_le : (SearchIdeal.principal S.toSearchProblem)ᶜ ≤ (SearchIdeal.principal R.toSearchProblem)ᶜ :=
    compl_le_compl hle
  have hmemS : (SearchIdeal.principal S.toSearchProblem)ᶜ.mem (searchNegDeg d S.toSearchProblem) :=
    (SearchIdeal.mem_compl_principal_iff_exists_searchNegDeg S (searchNegDeg d S.toSearchProblem)).mpr
      ⟨d, search_preorder_refl _⟩
  exact (SearchIdeal.mem_compl_principal_iff_exists_searchNegDeg R (searchNegDeg d S.toSearchProblem)).mp
    (hneg_le _ hmemS)

/-- Black-box IPC corollary (`∼∼(p ⋎ ∼p)`): on `SearchIdeal`, `((I ⊔ Iᶜ)ᶜ) = ⊥` (`¬¬(p ∨ ¬p) = ⊤`). -/
theorem ipc_double_neg_lem_on_search (S : SearchProblem) :
    ((SearchIdeal.principal S ⊔ (SearchIdeal.principal S)ᶜ)ᶜ) = ⊥ := by
  rw [compl_sup]
  exact inf_compl_eq_bot

/-- Structural first-order embedding of `FFL.Propositional.Formula Nat` into `FFL.FirstOrder.Sentenceᵢ L`. -/
def embedIPCInSentence {L : FFL.FirstOrder.Language} (v : Nat → FFL.FirstOrder.Sentenceᵢ L) :
    FFL.Propositional.Formula Nat → FFL.FirstOrder.Sentenceᵢ L
  | .atom i => v i
  | ⊥ => ⊥
  | φ ⋏ ψ => embedIPCInSentence v φ ⋏ embedIPCInSentence v ψ
  | φ ⋎ ψ => embedIPCInSentence v φ ⋎ embedIPCInSentence v ψ
  | φ 🡒 ψ => embedIPCInSentence v φ 🡒 embedIPCInSentence v ψ

/-- Coercion of `embedIPCInSentence v (.atom i)` to `Propositionᵢ` equals `v i`. -/
@[simp] theorem coe_embedIPC_atom {L : FFL.FirstOrder.Language}
    (v : Nat → FFL.FirstOrder.Sentenceᵢ L) (i : Nat) :
    ((embedIPCInSentence v (.atom i) : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) =
      (v i : FFL.FirstOrder.Propositionᵢ L) := rfl

/-- Coercion of `embedIPCInSentence v ⊥` to `Propositionᵢ` equals `⊥`. -/
@[simp] theorem coe_embedIPC_bot {L : FFL.FirstOrder.Language}
    (v : Nat → FFL.FirstOrder.Sentenceᵢ L) :
    ((embedIPCInSentence v ⊥ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) = ⊥ := rfl

/-- Coercion of `embedIPCInSentence v (φ ⋏ ψ)` distributes over `⋏`. -/
@[simp] theorem coe_embedIPC_and {L : FFL.FirstOrder.Language}
    (v : Nat → FFL.FirstOrder.Sentenceᵢ L) (φ ψ : FFL.Propositional.Formula Nat) :
    ((embedIPCInSentence v (φ ⋏ ψ) : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) =
      ((embedIPCInSentence v φ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) ⋏
        ((embedIPCInSentence v ψ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) := by
  rfl

/-- Coercion of `embedIPCInSentence v (φ ⋎ ψ)` distributes over `⋎`. -/
@[simp] theorem coe_embedIPC_or {L : FFL.FirstOrder.Language}
    (v : Nat → FFL.FirstOrder.Sentenceᵢ L) (φ ψ : FFL.Propositional.Formula Nat) :
    ((embedIPCInSentence v (φ ⋎ ψ) : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) =
      ((embedIPCInSentence v φ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) ⋎
        ((embedIPCInSentence v ψ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) := by
  rfl

/-- Coercion of `embedIPCInSentence v (φ 🡒 ψ)` distributes over `🡒`. -/
@[simp] theorem coe_embedIPC_imp {L : FFL.FirstOrder.Language}
    (v : Nat → FFL.FirstOrder.Sentenceᵢ L) (φ ψ : FFL.Propositional.Formula Nat) :
    ((embedIPCInSentence v (φ 🡒 ψ) : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) =
      ((embedIPCInSentence v φ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) 🡒
        ((embedIPCInSentence v ψ : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L) := by
  rfl

/-- Every intuitionistic propositional tautology (`Hilbert.Int ⊢ φ`) lifts constructively into
`PNP.LJPropositional.OpenTheory L` (`Entailment.Int`) under any sentence substitution `v`. -/
theorem ipc_provable_to_lj {L : FFL.FirstOrder.Language} [L.DecidableEq]
    (T : PNP.LJPropositional.OpenTheory L) (v : Nat → FFL.FirstOrder.Sentenceᵢ L)
    {φ : FFL.Propositional.Formula Nat}
    (h : (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ) :
    T ⊢ (embedIPCInSentence v φ : FFL.FirstOrder.Propositionᵢ L) := by
  let _ : FFL.Entailment.Int T := PNP.LJPropositional.OpenTheory.int T
  rcases h with ⟨d⟩
  induction d with
  | axm hax =>
      rcases hax with ⟨ψ, rfl⟩
      simp only [FFL.Axioms.EFQ, coe_embedIPC_imp, coe_embedIPC_bot]
      exact FFL.Entailment.efq (𝓢 := T)
  | mdp _ _ ihpq ihp =>
      simp only [coe_embedIPC_imp] at ihpq
      exact FFL.Entailment.ModusPonens.mdp (𝓢 := T) ihpq ihp
  | verum =>
      change T ⊢ ((embedIPCInSentence v (⊥ 🡒 ⊥) : FFL.FirstOrder.Sentenceᵢ L) : FFL.FirstOrder.Propositionᵢ L)
      simp only [coe_embedIPC_imp, coe_embedIPC_bot]
      exact FFL.Entailment.C_id (𝓢 := T)
  | implyS =>
      simp only [FFL.Axioms.ImplyS, coe_embedIPC_imp]
      exact FFL.Entailment.implyS (𝓢 := T)
  | implyK =>
      simp only [FFL.Axioms.ImplyK, coe_embedIPC_imp]
      exact FFL.Entailment.implyK (𝓢 := T)
  | andElimL =>
      simp only [FFL.Axioms.AndElim₁, coe_embedIPC_imp, coe_embedIPC_and]
      exact FFL.Entailment.and₁ (𝓢 := T)
  | andElimR =>
      simp only [FFL.Axioms.AndElim₂, coe_embedIPC_imp, coe_embedIPC_and]
      exact FFL.Entailment.and₂ (𝓢 := T)
  | andIntro =>
      simp only [FFL.Axioms.AndInst, coe_embedIPC_imp, coe_embedIPC_and]
      exact FFL.Entailment.and₃ (𝓢 := T)
  | orIntroL =>
      simp only [FFL.Axioms.OrInst₁, coe_embedIPC_imp, coe_embedIPC_or]
      exact FFL.Entailment.or₁ (𝓢 := T)
  | orIntroR =>
      simp only [FFL.Axioms.OrInst₂, coe_embedIPC_imp, coe_embedIPC_or]
      exact FFL.Entailment.or₂ (𝓢 := T)
  | orElim =>
      simp only [FFL.Axioms.OrElim, coe_embedIPC_imp, coe_embedIPC_or]
      exact FFL.Entailment.or₃ (𝓢 := T)

/-- **Simultaneous IPC Bridge (`ipc_sound_on_lj_and_heyting`):**
every `Hilbert.Int ⊢ φ` holds simultaneously in `SearchIdeal` (`evalIPCOnSearch φ ρ = ⊤`),
in `StandardRoot.Heyting` (`Heyting ⊢ embedIPCInSentence v φ`), and at the standard Kripke root
(`ForcesHead` via `StandardRoot.heyting_sound`). -/
theorem ipc_sound_on_lj_and_heyting
    {φ : FFL.Propositional.Formula Nat}
    (h : (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ)
    (v : Nat → FFL.FirstOrder.Sentenceᵢ ℒₒᵣ) (ρ : Nat → SearchProblem) :
    evalIPCOnSearch φ ρ = ⊤ ∧
      StandardRoot.Heyting ⊢ embedIPCInSentence v φ := by
  refine ⟨ipc_sound_on_search_lattice φ h ρ, ?_⟩
  exact PNP.LJPropositional.OpenTheory.toTheory
    (T := ⟨StandardRoot.Heyting⟩)
    (ipc_provable_to_lj ⟨StandardRoot.Heyting⟩ v h)

/-! ### Part 5.2: Explicit Super-Exponentially Sparse Diagonal Search Problem (`diagSearch`) -/

section DiagSearch

/-- Super-exponential sparsity tower: `superExp 0 = 4`, `superExp (n + 1) = (superExp n) ^ (n + 4) + 20`. -/
def superExp : Nat → Nat
  | 0 => 4
  | n + 1 => (superExp n) ^ (n + 4) + 20

/-- Lower bound `4 ≤ superExp n` for all `n`. -/
theorem superExp_ge_four : ∀ n : Nat, 4 ≤ superExp n
  | 0 => Nat.le_refl 4
  | n + 1 => by
      have ih := superExp_ge_four n
      have hp : 1 ≤ (superExp n) ^ (n + 4) := Nat.one_le_pow _ _ (by omega)
      simp only [superExp]
      omega

/-- Linear lower bound `n + 4 ≤ superExp n` for all `n`. -/
theorem superExp_add_le : ∀ n : Nat, n + 4 ≤ superExp n
  | 0 => Nat.le_refl 4
  | n + 1 => by
      have ih := superExp_add_le n
      have h4 : 4 ≤ superExp n := superExp_ge_four n
      have hpow : superExp n * 4 ≤ (superExp n) ^ (n + 4) := by
        have h1 : (superExp n) ^ 2 ≤ (superExp n) ^ (n + 4) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : superExp n * 4 ≤ superExp n * superExp n := Nat.mul_le_mul_left _ h4
        rw [Nat.pow_two] at h1
        exact le_trans h2 h1
      simp only [superExp]
      omega

/-- Strict step growth `superExp n < superExp (n + 1)` for all `n`. -/
theorem superExp_lt_succ (n : Nat) : superExp n < superExp (n + 1) := by
  have h4 : 4 ≤ superExp n := superExp_ge_four n
  have h1 : superExp n ≤ (superExp n) ^ (n + 4) := by
    calc superExp n = (superExp n) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (superExp n) ^ (n + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [superExp]
  omega

/-- `superExp` is strictly increasing on `Nat`. -/
theorem superExp_strictMono : StrictMono superExp :=
  strictMono_nat_of_lt_succ superExp_lt_succ

/-- `superExp` is injective. -/
theorem superExp_inj : Function.Injective superExp :=
  superExp_strictMono.injective

/-- Injectively encode an arbitrary `Word` (preserving trailing `false`s!) as a positive `Nat`. -/
def encodeWordNZ (w : Word) : Nat := bitsToNat (w ++ [true])

/-- Inverse of `encodeWordNZ` on `Nat`. -/
def decodeWordNZ (n : Nat) : Word := (natToBits n).dropLast

private theorem dropLast_append_true : ∀ (w : Word), (w ++ [true]).dropLast = w
  | [] => rfl
  | b :: bs => by
      have ih := dropLast_append_true bs
      have hne : bs ++ [true] ≠ [] := List.append_ne_nil_of_right_ne_nil bs (List.cons_ne_nil true [])
      rw [List.cons_append, List.dropLast_cons_of_ne_nil hne, ih]

/-- Round-trip identity `natToBits (bitsToNat (w ++ [true])) = w ++ [true]` for sentinel-terminated bitstrings. -/
theorem natToBits_bitsToNat_append_true :
    ∀ w : Word, natToBits (bitsToNat (w ++ [true])) = w ++ [true]
  | [] => by simp [bitsToNat, natToBits]
  | b :: bs => by
      have ih := natToBits_bitsToNat_append_true bs
      have hpos : 1 ≤ bitsToNat (bs ++ [true]) := by
        rw [bitsToNat_append_bit]
        have := nat_pow_pos (a := 2) (by omega) bs.length
        simp only [↓reduceIte, Nat.mul_one]
        omega
      rw [List.cons_append]
      rw [show bitsToNat (b :: (bs ++ [true])) = (if b then 1 else 0) + 2 * bitsToNat (bs ++ [true]) from rfl]
      cases hm : (if b then 1 else 0) + 2 * bitsToNat (bs ++ [true]) with
      | zero =>
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;> omega
      | succ k =>
          rw [natToBits]
          have hmod : decide ((k + 1) % 2 = 1) = b := by
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
              [exact decide_eq_false (by omega); exact decide_eq_true (by omega)]
          have hdiv : (k + 1) / 2 = bitsToNat (bs ++ [true]) := by
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;> omega
          rw [hmod, hdiv, ih]

/-- `decodeWordNZ` is a left inverse to the non-zero word encoding `encodeWordNZ`. -/
theorem decodeWordNZ_encodeWordNZ (w : Word) : decodeWordNZ (encodeWordNZ w) = w := by
  simp only [decodeWordNZ, encodeWordNZ, natToBits_bitsToNat_append_true]
  exact dropLast_append_true w

/-- Recover the unique diagonal index `k` with `superExp k = L`, if one exists. -/
def diagIdx? (L : Nat) : Option Nat :=
  (List.range (L + 1)).find? (fun k => decide (superExp k = L))

private theorem list_find?_eq_some_of_unique {α : Type*} (P : α → Bool) (k : α) :
    ∀ (l : List α), k ∈ l → P k = true → (∀ j ∈ l, P j = true → j = k) → l.find? P = some k
  | [], hk, _, _ => by cases hk
  | a :: as, hk, hPk, huniq => by
      rw [List.find?_cons]
      cases hPa : P a
      · have hne : k ≠ a := fun h => by subst h; simp [hPk] at hPa
        have hmem : k ∈ as := by
          rcases List.mem_cons.mp hk with rfl | h
          · exact absurd rfl hne
          · exact h
        exact list_find?_eq_some_of_unique P k as hmem hPk (fun j hj hPj => huniq j (by simp [hj]) hPj)
      · have ha : a = k := huniq a (by simp) hPa
        simp [ha]

/-- `diagIdx? (superExp k)` recovers `some k`. -/
theorem diagIdx?_superExp (k : Nat) : diagIdx? (superExp k) = some k := by
  refine list_find?_eq_some_of_unique _ k (List.range (superExp k + 1)) ?_ (by simp) ?_
  · rw [List.mem_range]
    have := superExp_add_le k
    omega
  · intro j _ hj
    simp only [decide_eq_true_eq] at hj
    exact superExp_inj hj

/-- If `diagIdx? L = some k`, then `superExp k = L`. -/
theorem diagIdx?_eq_some_iff {L k : Nat} : diagIdx? L = some k → superExp k = L := by
  intro h
  have hpred := List.find?_some h
  simpa only [decide_eq_true_eq] using hpred

/-- Choice-free diagonal output bit at input `x : Word`. -/
def diagAns (x : Word) : Bool :=
  match diagIdx? x.length with
  | none => false
  | some k =>
      if x == List.replicate (superExp k) false then
        let c := k.unpair.1
        let d := k.unpair.2.unpair.1
        let code := decodeWordNZ k.unpair.2.unpair.2
        decide (evalCodeBounded c d code x = [false])
      else false

/-- Explicit diagonal total search problem (zero custom axioms). -/
def diagSearch : TotalSearchProblem where
  rel x y := y = [diagAns x]
  polyBound := ⟨1, 1, fun _ _ h => by subst h; simp only [List.length_singleton, Nat.one_mul, Nat.pow_one]; omega⟩
  total x := ⟨[diagAns x], rfl⟩

/-- **`diagSearch_not_inFP`:**
`diagSearch` is unconditionally outside uniform `FP`. -/
theorem diagSearch_not_inFP : ¬ InFP diagSearch.toSearchProblem := by
  rintro ⟨f, ⟨wf⟩, hsol⟩
  let codeNat := encodeWordNZ (encodeExpr wf.prog)
  let k := Nat.pair wf.coeff (Nat.pair wf.deg codeNat)
  let x := List.replicate (superExp k) false
  have hlen : x.length = superExp k := List.length_replicate
  have hmargin : wf.coeff * (x.length + 1) ^ wf.deg + 0 ≤ (wf.coeff + 1) * (x.length + 1) ^ wf.deg := by
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨r, hr, _, _⟩ := polyWitness_eval_margin wf x hmargin
  have hev : evalCodeBounded wf.coeff wf.deg (encodeExpr wf.prog) x = f x := by
    dsimp only [evalCodeBounded]
    rw [decodeExpr_encodeExpr]
    dsimp only
    rw [hr]
  have hdiag : diagAns x = decide (f x = [false]) := by
    dsimp only [diagAns]
    rw [hlen, diagIdx?_superExp k]
    dsimp only [k, codeNat, x] at hev ⊢
    simp only [beq_self_eq_true, ↓reduceIte, Nat.unpair_pair,
      decodeWordNZ_encodeWordNZ, hev]
  have hrel : f x = [diagAns x] := hsol x
  rw [hdiag] at hrel
  by_cases hf0 : f x = [false]
  · simp [hf0] at hrel
  · simp [hf0] at hrel

/-- Finite prefix lookup expression hardcoding `diagAns` on the first `K` diagonal lengths. -/
def diagLookupBody : Nat → WordExpr
  | 0 => .const [false]
  | j + 1 =>
      .ite (.eqWord (.var 0) (.const (List.replicate (superExp j) false)))
        (.const [diagAns (List.replicate (superExp j) false)])
        (diagLookupBody j)

/-- Top-level lookup expression decoding `y = fstWord z` once via `letE`. -/
def diagLookupProg (K : Nat) : WordExpr :=
  .letE (.fstE (.var 0)) (diagLookupBody K)

/-- Pure specification of `diagLookupBody K`. -/
def diagAnsBelow : Nat → Word → Bool
  | 0, _ => false
  | j + 1, y =>
      if y == List.replicate (superExp j) false then diagAns (List.replicate (superExp j) false)
      else diagAnsBelow j y

/-- The finite lookup table `diagAnsBelow K` agrees with `diagAns` on every input word shorter than `superExp K`. -/
theorem diagAnsBelow_eq_of_lt :
    ∀ {K : Nat} {y : Word}, y.length < superExp K → diagAnsBelow K y = diagAns y
  | 0, y, hy => by
      simp only [diagAnsBelow, diagAns]
      cases hidx : diagIdx? y.length with
      | none => rfl
      | some m =>
          exfalso
          have hm := diagIdx?_eq_some_iff hidx
          have hm4 := superExp_ge_four m
          have h0 : superExp 0 = 4 := rfl
          omega
  | K + 1, y, hy => by
      simp only [diagAnsBelow]
      by_cases heq : y == List.replicate (superExp K) false
      · have hyK : y = List.replicate (superExp K) false := beq_iff_eq.mp heq
        simp only [heq, ↓reduceIte, hyK, beq_self_eq_true]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : y ≠ List.replicate (superExp K) false := fun h => heq (beq_iff_eq.mpr h)
        by_cases hltK : y.length < superExp K
        · exact diagAnsBelow_eq_of_lt hltK
        · have hgeK : superExp K ≤ y.length := Nat.le_of_not_lt hltK
          have hbelow : ∀ j ≤ K, diagAnsBelow j y = false := by
            intro j hj
            induction j with
            | zero => rfl
            | succ m ihm =>
                simp only [diagAnsBelow]
                have hltm : superExp m < superExp K := superExp_strictMono (by omega)
                have hnem : y ≠ List.replicate (superExp m) false := fun hm => by
                  have hl := congrArg List.length hm
                  rw [List.length_replicate] at hl; omega
                simp only [beq_false_of_ne hnem, Bool.false_eq_true, ↓reduceIte]
                exact ihm (by omega)
          rw [hbelow K le_rfl]
          symm
          simp only [diagAns]
          cases hidx : diagIdx? y.length with
          | none => rfl
          | some m =>
              have hm := diagIdx?_eq_some_iff hidx
              by_cases hmk : m = K
              · subst hmk
                simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              · have h1 : ¬ m < K := fun h => absurd (superExp_strictMono h) (by omega)
                have h2 : ¬ K + 1 ≤ m := fun h => absurd (superExp_strictMono.monotone h) (by omega)
                omega

private theorem evalExpr_eqWord_var0_const {y target : Word} {env : List Word} {fuel : Nat}
    (h0 : env[0]? = some y) (hf : 2 * y.length + target.length + 5 ≤ fuel) :
    ∃ r, evalExpr fuel env (.eqWord (.var 0) (.const target)) = some ([y == target], r) ∧
      fuel - (2 * y.length + target.length + 5) ≤ r := by
  have hvar := evalExpr_var_of (env := env) (i := 0) (v := y) (by simp only [h0, Option.getD_some])
    (fuel := fuel - 1) (by clear * - hf; omega)
  have hconst := evalExpr_const_of (env := env) (w := target)
    (fuel := fuel - 1 - 1 - y.length) (by clear * - hf; omega)
  have hlt : min y.length target.length < fuel - 1 - 1 - y.length - 1 - target.length := by
    have := min_le_left y.length target.length; clear * - hf this; omega
  rcases fuel with _ | f'
  · cases hf
  · refine ⟨f' - 1 - y.length - 1 - target.length - (min y.length target.length + 1), ?_, ?_⟩
    · simp only [Nat.add_sub_cancel] at hvar hconst hlt
      simp only [evalExpr, hvar, Nat.min_eq_left (evalExpr_rem_le hvar), hconst, hlt, ↓reduceIte]
    · have := min_le_left y.length target.length; clear * - hf this; omega

private theorem evalExpr_diagLookupBody :
    ∀ (K B : Nat) (y : Word) (env : List Word) (fuel : Nat),
      (∀ j < K, superExp j ≤ B) →
      env[0]? = some y →
      (K + 1) * (2 * y.length + B + 10) ≤ fuel →
      ∃ rem, evalExpr fuel env (diagLookupBody K) = some ([diagAnsBelow K y], rem) ∧
        fuel - (K + 1) * (2 * y.length + B + 10) ≤ rem
  | 0, B, y, env, fuel, _, _, hfuel => by
      have hf2 : ([false] : Word).length + 1 ≤ fuel := by
        rw [List.length_singleton]; simp only [Nat.zero_add, Nat.one_mul] at hfuel; clear * - hfuel; omega
      refine ⟨fuel - 2, ?_, by simp only [Nat.zero_add, Nat.one_mul]; clear * -; omega⟩
      have hc := evalExpr_const_of (env := env) (w := [false]) hf2
      rwa [List.length_singleton, show fuel - 1 - 1 = fuel - 2 by clear * -; omega] at hc
  | j + 1, B, y, env, fuel, hB, h0, hfuel => by
      have hmul_pos : 1 ≤ (j + 1 + 1) * (2 * y.length + B + 10) :=
        Nat.mul_pos (Nat.succ_pos _) (by clear * -; omega)
      have hjB : superExp j ≤ B := hB j (Nat.lt_succ_self j)
      have hmul : (j + 1 + 1) * (2 * y.length + B + 10) =
          (j + 1) * (2 * y.length + B + 10) + (2 * y.length + B + 10) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hfeq : 2 * y.length + (List.replicate (superExp j) false).length + 5 ≤ fuel - 1 := by
        rw [List.length_replicate]; clear * - hfuel hmul hjB; omega
      obtain ⟨rc, hrc, hrc_bd⟩ := evalExpr_eqWord_var0_const h0 hfeq
      rw [List.length_replicate] at hrc_bd
      have hstep : 2 * y.length + B + 10 ≤ (j + 1 + 1) * (2 * y.length + B + 10) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hite := evalExpr_ite_of
        (t := .const [diagAns (List.replicate (superExp j) false)]) (f := diagLookupBody j)
        (by clear * - hfuel hmul_pos; omega) hrc
      rw [diagLookupBody, hite, diagAnsBelow]
      dsimp only [List.head?_cons, beq_self_eq_true]
      by_cases heq : y == List.replicate (superExp j) false
      · simp only [heq, ↓reduceIte]
        have hrc_pos : ([diagAns (List.replicate (superExp j) false)] : Word).length + 1 ≤ rc := by
          rw [List.length_singleton]; clear * - hrc_bd hfuel hstep hjB; omega
        refine ⟨rc - 2, ?_, by clear * - hrc_bd hfuel hmul hjB; omega⟩
        have hc := evalExpr_const_of (env := env) (w := [diagAns (List.replicate (superExp j) false)]) hrc_pos
        rw [List.length_singleton, show rc - 1 - 1 = rc - 2 by clear * -; omega] at hc
        simpa only [beq_self_eq_true, ↓reduceIte] using hc
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hf_ih : (j + 1) * (2 * y.length + B + 10) ≤ rc := by
          clear * - hrc_bd hfuel hmul hjB; omega
        obtain ⟨rem, hrem, hrem_bd⟩ :=
          evalExpr_diagLookupBody j B y env rc (fun i hi => hB i (by omega)) h0 hf_ih
        refine ⟨rem, hrem, by clear * - hrc_bd hfuel hmul hjB hrem_bd; omega⟩

/-- The finite table-lookup program `diagLookupProg (K₀ + 1)` computes `[diagAns y]` on all `y` shorter than `superExp (K₀ + 1)` within its polynomial budget. -/
theorem evalCodeBounded_diagLookupProg (K₀ c d : Nat) (y w : Word)
    (hd : 1 ≤ d)
    (hc : 4 * (K₀ + 2) * (superExp K₀ + 10) ≤ c + 1)
    (hy : y.length < superExp (K₀ + 1)) :
    evalCodeBounded c d (encodeExpr (diagLookupProg (K₀ + 1))) (pairWord y w) = [diagAns y] := by
  let z := pairWord y w
  have hyz : y.length ≤ z.length := by have h := fstWord_length_le z; rwa [fstWord_pairWord] at h
  have hf_tot : (K₀ + 2) * (2 * z.length + superExp K₀ + 10) + (2 * z.length + 5) ≤ (c + 1) * (z.length + 1) ^ d := by
    have hpow : z.length + 1 ≤ (z.length + 1) ^ d := by
      calc z.length + 1 = (z.length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (z.length + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos _) hd
    have hmul : (4 * (K₀ + 2) * (superExp K₀ + 10)) * (z.length + 1) ≤ (c + 1) * (z.length + 1) ^ d :=
      Nat.mul_le_mul hc hpow
    have hlin : (K₀ + 2) * (2 * z.length + superExp K₀ + 10) + (2 * z.length + 5) ≤
        4 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) := by
      have h1 : 2 * z.length + superExp K₀ + 10 ≤ 2 * (superExp K₀ + 10) * (z.length + 1) := by
        have hmul2 : 2 * (superExp K₀ + 10) * (z.length + 1) =
            2 * (superExp K₀ + 10) * z.length + 2 * (superExp K₀ + 10) := by rw [Nat.mul_add, Nat.mul_one]
        have h2z : 2 * z.length ≤ 2 * (superExp K₀ + 10) * z.length := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (by clear * -; omega))
        clear * - hmul2 h2z; omega
      have h2 : (K₀ + 2) * (2 * z.length + superExp K₀ + 10) ≤
          2 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) := by
        calc (K₀ + 2) * (2 * z.length + superExp K₀ + 10)
            ≤ (K₀ + 2) * (2 * (superExp K₀ + 10) * (z.length + 1)) := Nat.mul_le_mul_left _ h1
          _ = 2 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (K₀ + 2) 2]
      have h3 : 2 * z.length + 5 ≤ 2 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) := by
        have hle1 : 2 * z.length + 5 ≤ 2 * (superExp K₀ + 10) * (z.length + 1) := by
          have h4s := superExp_ge_four K₀
          clear * - h1 h4s; omega
        calc 2 * z.length + 5 ≤ 1 * (2 * (superExp K₀ + 10) * (z.length + 1)) := by clear * - hle1; omega
          _ ≤ (K₀ + 2) * (2 * (superExp K₀ + 10) * (z.length + 1)) :=
              Nat.mul_le_mul_right _ (by clear * -; omega)
          _ = 2 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (K₀ + 2) 2]
      have h4 : 2 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) +
            2 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) =
          4 * (K₀ + 2) * (superExp K₀ + 10) * (z.length + 1) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      clear * - h2 h3 h4; omega
    exact le_trans hlin hmul
  have hlet : ∃ r₁, evalExpr ((c + 1) * (z.length + 1) ^ d) [z] (diagLookupProg (K₀ + 1)) =
      some ([diagAnsBelow (K₀ + 1) y], r₁) := by
    have hf_pos : 2 * z.length + 5 ≤ (c + 1) * (z.length + 1) ^ d := by
      have hp : 1 ≤ (K₀ + 2) * (2 * z.length + superExp K₀ + 10) :=
        Nat.mul_pos (Nat.succ_pos _) (by clear * -; omega)
      clear * - hf_tot hp; omega
    let F := (c + 1) * (z.length + 1) ^ d
    have hvar := evalExpr_var_of (env := [z]) (i := 0) (v := z) rfl (fuel := F - 2) (by clear * - hf_pos; omega)
    have hfst : evalExpr (F - 1) [z] (.fstE (.var 0)) = some (y, F - 1 - (2 * z.length + 3)) := by
      have hf' := evalExpr_fstE_of (fuel := F - 1) (by clear * - hf_pos; omega) hvar (by clear * - hf_pos; omega)
      rwa [fstWord_pairWord, show F - 2 - 1 - z.length - (z.length + 1) = F - 1 - (2 * z.length + 3) by clear * -; omega] at hf'
    have hf_body : (K₀ + 2) * (2 * y.length + superExp K₀ + 10) ≤ F - 1 - (2 * z.length + 3) := by
      have hmul_yz : (K₀ + 2) * (2 * y.length + superExp K₀ + 10) ≤
          (K₀ + 2) * (2 * z.length + superExp K₀ + 10) :=
        Nat.mul_le_mul_left _ (by clear * - hyz; omega)
      clear * - hf_tot hmul_yz; omega
    obtain ⟨rem, hrem, _⟩ := evalExpr_diagLookupBody (K₀ + 1) (superExp K₀) y [y, z]
      (F - 1 - (2 * z.length + 3)) (fun j hj => superExp_strictMono.monotone (by omega)) rfl hf_body
    exact ⟨rem, by rw [diagLookupProg, evalExpr_letE_of (by clear * - hf_pos; omega) hfst]; exact hrem⟩
  rcases hlet with ⟨r₁, hr₁⟩
  dsimp only [evalCodeBounded]
  rw [decodeExpr_encodeExpr]
  dsimp only
  rw [hr₁, diagAnsBelow_eq_of_lt hy]

private theorem encodeExpr_const_len (w : Word) :
    (encodeExpr (.const w)).length = w.length + w.length + 5 := by
  simp [encodeExpr, SATCertificate.unary_length]
  omega

/-- Upper bound on the bit-length of `encodeExpr (diagLookupBody K)` in terms of `K` and a cap `B` on `superExp j` for `j < K`. -/
theorem encodeExpr_diagLookupBody_len :
    ∀ (K B : Nat), (∀ j < K, superExp j ≤ B) →
      (encodeExpr (diagLookupBody K)).length ≤ (K + 1) * (2 * B + 40)
  | 0, B, _ => by
      simp [diagLookupBody, encodeExpr, SATCertificate.unary_length]
  | j + 1, B, hB => by
      have ih := encodeExpr_diagLookupBody_len j B (fun i hi => hB i (by omega))
      have hjB := hB j (Nat.lt_succ_self j)
      have hc1 : (encodeExpr (.const (List.replicate (superExp j) false))).length = 2 * superExp j + 5 := by
        simp [encodeExpr, SATCertificate.unary_length]; omega
      have hc2 : (encodeExpr (.const [diagAns (List.replicate (superExp j) false)])).length = 7 := by
        simp [encodeExpr, SATCertificate.unary_length]
      have hv0 : (encodeExpr (.var 0)).length = 5 := by
        simp [encodeExpr, SATCertificate.unary_length]
      simp only [diagLookupBody, encodeExpr, List.length_append, List.length_cons, List.length_nil] at hc1 hc2 hv0 ⊢
      have hmul : (j + 1 + 1) * (2 * B + 40) = (j + 1) * (2 * B + 40) + (2 * B + 40) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem nat_add_one_le_four_pow : ∀ n : Nat, n + 1 ≤ 4 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have ih := nat_add_one_le_four_pow n
      have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (Nat.succ_pos 3)
      rw [Nat.pow_succ]; omega

/-- Growth domination lemma: for any polynomial `(C, D)`, setting `K₀ = C + 6 * D + 2` makes `superExp (K₀ + 1)` strictly exceed the polynomial budget evaluated on `diagLookupProg (K₀ + 1)`. -/
theorem poly_bound_lt_superExp_succ (C D : Nat) :
    let K₀ := C + 6 * D + 2
    let prog := diagLookupProg (K₀ + 1)
    let c := 4 * (K₀ + 2) * (superExp K₀ + 10)
    let M := encodeImplCand (.const []) prog c
    C * (M.length + 1) ^ D < superExp (K₀ + 1) := by
  intro K₀ prog c M
  have hS_ge4 : 4 ≤ superExp K₀ := superExp_ge_four K₀
  have hK_le : K₀ + 2 ≤ superExp K₀ := by
    have := superExp_add_le K₀
    omega
  have hbody_len : (encodeExpr (diagLookupBody (K₀ + 1))).length ≤ (K₀ + 2) * (2 * superExp K₀ + 40) :=
    encodeExpr_diagLookupBody_len (K₀ + 1) (superExp K₀) (fun j hj => superExp_strictMono.monotone (by omega))
  have hprog_len : (encodeExpr prog).length ≤ (K₀ + 2) * (2 * superExp K₀ + 40) + 13 := by
    simp only [prog, diagLookupProg, encodeExpr, List.length_append, List.length_cons, List.length_nil,
      SATCertificate.unary_length]
    omega
  have hM_len : M.length + 1 ≤ 125 * (superExp K₀) ^ 2 := by
    have hc0 : (encodeExpr (.const [])).length = 5 := by
      simp only [encodeExpr, SATCertificate.unary_length, List.length_append, List.length_cons, List.length_nil]
    have hpw : M.length = 2 * (2 * 5 + (encodeExpr prog).length + 1) + c + 1 := by
      simp only [M, encodeImplCand, pairWord_length, hc0, List.length_replicate]
    have he1 : 2 * ((K₀ + 2) * (2 * superExp K₀ + 40)) = 4 * (K₀ + 2) * (superExp K₀ + 20) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (K₀ + 2), Nat.mul_assoc,
        show 2 * (2 * superExp K₀ + 40) = 4 * (superExp K₀ + 20) by omega,
        ← Nat.mul_assoc, Nat.mul_comm (K₀ + 2) 4]
    have he2 : c ≤ 4 * (K₀ + 2) * (superExp K₀ + 20) := Nat.mul_le_mul_left _ (by omega)
    have he3 : 50 ≤ 2 * (K₀ + 2) * (superExp K₀ + 20) :=
      (by omega : 50 ≤ 2 * 2 * 24).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega))
    have h1 : M.length + 1 ≤ 10 * (K₀ + 2) * (superExp K₀ + 20) := by
      have h10 : 10 * (K₀ + 2) * (superExp K₀ + 20) =
          4 * (K₀ + 2) * (superExp K₀ + 20) + 4 * (K₀ + 2) * (superExp K₀ + 20) +
            2 * (K₀ + 2) * (superExp K₀ + 20) := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      omega
    calc M.length + 1 ≤ 10 * (K₀ + 2) * (superExp K₀ + 20) := h1
      _ ≤ 10 * superExp K₀ * (6 * superExp K₀) := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hK_le) (by omega)
      _ = 60 * (superExp K₀) ^ 2 := by
          rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (superExp K₀) 6, ← Nat.mul_assoc]
      _ ≤ 125 * (superExp K₀) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hbase_pow : M.length + 1 ≤ (superExp K₀) ^ 6 := by
    have h256 : 125 ≤ (superExp K₀) ^ 4 := by
      have : 4 ^ 4 ≤ (superExp K₀) ^ 4 := Nat.pow_le_pow_left hS_ge4 4
      omega
    have h6 : (superExp K₀) ^ 4 * (superExp K₀) ^ 2 = (superExp K₀) ^ 6 := by
      rw [← Nat.pow_add]
    calc M.length + 1 ≤ 125 * (superExp K₀) ^ 2 := hM_len
      _ ≤ (superExp K₀) ^ 4 * (superExp K₀) ^ 2 := Nat.mul_le_mul_right _ h256
      _ = (superExp K₀) ^ 6 := h6
  have hD_pow : (M.length + 1) ^ D ≤ (superExp K₀) ^ (6 * D) := by
    calc (M.length + 1) ^ D ≤ ((superExp K₀) ^ 6) ^ D := Nat.pow_le_pow_left hbase_pow D
      _ = (superExp K₀) ^ (6 * D) := (Nat.pow_mul _ 6 D).symm
  have hC_pow : C ≤ (superExp K₀) ^ (C + 1) := by
    have h1 := nat_add_one_le_four_pow C
    have h2 : 4 ^ C ≤ (superExp K₀) ^ C := Nat.pow_le_pow_left hS_ge4 C
    have h3 : (superExp K₀) ^ C ≤ (superExp K₀) ^ (C + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprod : C * (M.length + 1) ^ D ≤ (superExp K₀) ^ (C + 1 + 6 * D) := by
    calc C * (M.length + 1) ^ D ≤ (superExp K₀) ^ (C + 1) * (superExp K₀) ^ (6 * D) :=
          Nat.mul_le_mul hC_pow hD_pow
      _ = (superExp K₀) ^ (C + 1 + 6 * D) := (Nat.pow_add _ _ _).symm
  have hexp : (superExp K₀) ^ (C + 1 + 6 * D) ≤ (superExp K₀) ^ (K₀ + 4) :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [K₀]; omega)
  simp only [superExp]
  omega

private theorem diagSearch_negDeg_rel_impl (d c : Nat) (prog : WordExpr) (M W y w : Word)
    (hM : M = encodeImplCand (.const []) prog c) (hW : W = pairWord y w)
    (hrel : (searchNegDeg d diagSearch.toSearchProblem).rel M W) :
      ¬ diagSearch.rel y (evalCodeBounded c d (encodeExpr prog) (pairWord y w)) := by
  subst hM hW
  dsimp only [searchNegDeg, searchImplDeg] at hrel
  rw [isWellFormedImplCand_encode] at hrel
  dsimp only [encodeImplCand] at hrel
  simp only [↓reduceIte, unpairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
    List.length_replicate] at hrel
  exact hrel.2

private theorem unpairWord_sound {z x y : Word} (h : unpairWord z = some (x, y)) :
    z = pairWord x y := by
  dsimp only [unpairWord] at h
  cases hpu : SATCertificate.parseUnary z with
  | none => rw [hpu] at h; cases h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hpu] at h
      by_cases hle : n ≤ rest.length
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hps := SATCertificate.parseUnary_sound hpu
        rw [pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop, ← hps]
      · simp only [hle, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-- **`diagSearch_negDeg_not_inFP`:**
for every `d ≥ 1`, the degree-`d` refutation `Refute_d(diagSearch)` is unconditionally outside `FP`.
Together with `diagSearch_not_inFP`, `diagSearch` sits strictly inside the non-classical middle of
the refutation lattice. -/
theorem diagSearch_negDeg_not_inFP (d : Nat) (hd : 1 ≤ d) :
    ¬ InFP (searchNegDeg d diagSearch.toSearchProblem) := by
  rintro ⟨g, ⟨wg⟩, hsol⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = wg.coeff + 6 * wg.deg + 2 := ⟨_, rfl⟩
  obtain ⟨prog, hprog⟩ : ∃ prog, prog = diagLookupProg (K₀ + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * (K₀ + 2) * (superExp K₀ + 10) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = encodeImplCand (.const []) prog c := ⟨_, rfl⟩
  have hrel : (searchNegDeg d diagSearch.toSearchProblem).rel M (g M) := hsol M
  cases hu : unpairWord (g M) with
  | none =>
      exfalso
      dsimp only [searchNegDeg, searchImplDeg] at hrel
      rw [hu] at hrel
      rw [hM, isWellFormedImplCand_encode] at hrel
      simp only [↓reduceIte] at hrel
  | some p =>
      rcases p with ⟨y, w⟩
      have hgm : g M = pairWord y w := unpairWord_sound hu
      have hy_le : y.length ≤ (g M).length := by
        have h := fstWord_length_le (pairWord y w)
        rw [fstWord_pairWord, ← hgm] at h
        exact h
      have hwg_len : (g M).length ≤ wg.coeff * (M.length + 1) ^ wg.deg := wg.len_le M
      have hsuper : wg.coeff * (M.length + 1) ^ wg.deg < superExp (K₀ + 1) := by
        have h := poly_bound_lt_superExp_succ wg.coeff wg.deg
        dsimp only at h
        rwa [← hK₀, ← hprog, ← hc, ← hM] at h
      have hy_lt : y.length < superExp (K₀ + 1) := lt_of_le_of_lt (le_trans hy_le hwg_len) hsuper
      have hev : evalCodeBounded c d (encodeExpr prog) (pairWord y w) = [diagAns y] := by
        rw [hprog]
        exact evalCodeBounded_diagLookupProg K₀ c d y w hd (by rw [hc]; exact Nat.le_succ _) hy_lt
      have hnot := diagSearch_negDeg_rel_impl d c prog M (g M) y w hM hgm hrel
      rw [hev] at hnot
      exact hnot rfl

end DiagSearch

/-! ### Part 5.3: Unconditional Failure of Classical `LEM` & Peirce's Law -/

/-- Every problem in the Heyting complement `(principal diagSearch)ᶜ` is total:
if `B` lacked a witness at some `y₀`, solving `B ⊓ diagSearch` at `(y₀, z)` would solve `diagSearch` in `FP`. -/
theorem diagSearch_compl_mem_total (B : SearchProblem)
    (hB : (SearchIdeal.principal diagSearch.toSearchProblem)ᶜ.mem B) (y₀ : Word) :
    ∃ w : Word, B.rel y₀ w := by
  by_contra hnone
  have hno : ∀ w : Word, ¬ B.rel y₀ w := fun w hw => hnone ⟨w, hw⟩
  have hfp : InFP (searchMeet B diagSearch.toSearchProblem) :=
    hB diagSearch.toSearchProblem (search_preorder_refl _)
  rcases hfp with ⟨h, hh, hsol⟩
  have hf : PolyTimeFn (fun z => (h (pairWord y₀ z)).tail) :=
    polyTimeFn_tailW_of (polyTimeFn_comp hh (polyTimeFn_pair (polyTimeFn_const y₀) polyTimeFn_id))
  apply diagSearch_not_inFP
  refine ⟨fun z => (h (pairWord y₀ z)).tail, hf, fun z => ?_⟩
  have hz := hsol (pairWord y₀ z)
  simp only [searchMeet, unpairWord_pairWord] at hz
  rcases hz with ⟨s, hs, hBs⟩ | ⟨t, ht, hdt⟩
  · exact absurd hBs (hno s)
  · simpa [ht, tagRight] using hdt

/-- Every problem in `principal diagSearch` is total. -/
theorem diagSearch_principal_mem_total (A : SearchProblem)
    (hA : (SearchIdeal.principal diagSearch.toSearchProblem).mem A) (y₀ : Word) :
    ∃ w : Word, A.rel y₀ w := by
  rcases hA with ⟨f, g, _, _, hred⟩
  obtain ⟨w, hw⟩ := diagSearch.total (f y₀)
  exact ⟨g y₀ w, hred y₀ w hw⟩

/-- Whenever every problem in ideals `I` and `J` is total, `topSearch ∉ I ⊔ J`, hence `I ⊔ J ≠ ⊤`. -/
theorem sup_ne_top_of_total {I J : SearchIdeal}
    (hI : ∀ A, I.mem A → ∀ y, ∃ w, A.rel y w)
    (hJ : ∀ B, J.mem B → ∀ y, ∃ w, B.rel y w) :
    I ⊔ J ≠ ⊤ := by
  intro heq
  have hmem : (I ⊔ J).mem topSearch := heq ▸ trivial
  rcases hmem with ⟨A, B, hA, hB, ⟨f, g, _, _, hred⟩⟩
  cases hf : f [] with
  | nil =>
      have hjoin : (searchJoin A B).rel (f []) [] := by simp [searchJoin, hf]
      exact hred [] [] hjoin
  | cons b u =>
      cases b
      · obtain ⟨w, hw⟩ := hI A hA u
        have hjoin : (searchJoin A B).rel (f []) w := by simp [searchJoin, hf, hw]
        exact hred [] w hjoin
      · obtain ⟨w, hw⟩ := hJ B hB u
        have hjoin : (searchJoin A B).rel (f []) w := by simp [searchJoin, hf, hw]
        exact hred [] w hjoin

/-- **`lem_fails_on_search_lattice`:**
Classical Excluded Middle (`p ⋎ ∼p`) fails unconditionally in the search-problem Heyting algebra,
witnessed explicitly by `diagSearch`. -/
theorem lem_fails_on_search_lattice :
    evalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤ := by
  simpa [evalIPCOnSearch] using
    sup_ne_top_of_total diagSearch_principal_mem_total diagSearch_compl_mem_total

/-- **`peirce_fails_on_search_ideal`:**
Classical Peirce's Law `(((p 🡒 q) 🡒 p) 🡒 p)` fails unconditionally in `SearchIdeal` at
`p := principal diagSearch ⊔ (principal diagSearch)ᶜ`, `q := ⊥`. -/
theorem peirce_fails_on_search_ideal :
    evalIPCOnIdeal ((((.atom 0 🡒 .atom 1) 🡒 .atom 0) 🡒 .atom 0))
      (fun i => if i = 0 then
          SearchIdeal.principal diagSearch.toSearchProblem ⊔ (SearchIdeal.principal diagSearch.toSearchProblem)ᶜ
        else ⊥) ≠ ⊤ := by
  let p : SearchIdeal :=
    SearchIdeal.principal diagSearch.toSearchProblem ⊔ (SearchIdeal.principal diagSearch.toSearchProblem)ᶜ
  have hpc : p ⇨ (⊥ : SearchIdeal) = ⊥ := by
    rw [himp_bot, compl_sup]
    exact inf_compl_eq_bot
  have hp_eq : evalIPCOnIdeal ((((.atom 0 🡒 .atom 1) 🡒 .atom 0) 🡒 .atom 0))
      (fun i => if i = 0 then p else ⊥) = p := by
    simp only [evalIPCOnIdeal_imp, evalIPCOnIdeal_atom, ↓reduceIte,
      show ((1 : Nat) = 0) ↔ False from by decide]
    rw [hpc, bot_himp, top_himp]
  rw [hp_eq]
  simpa [p, evalIPCOnSearch] using lem_fails_on_search_lattice

/-- **`peirce_fails_on_search_lattice`:**
Classical Peirce's Law instance `(((LEM 🡒 ⊥) 🡒 LEM) 🡒 LEM)` fails directly on `diagSearch`
(`evalIPCOnSearch` assignment `ρ _ := diagSearch`). -/
theorem peirce_fails_on_search_lattice :
    evalIPCOnSearch
      (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
      (fun _ => diagSearch.toSearchProblem) ≠ ⊤ := by
  let p : SearchIdeal := evalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem)
  have hpc : p ⇨ (⊥ : SearchIdeal) = ⊥ := by
    rw [himp_bot]
    exact ipc_double_neg_lem_on_search diagSearch.toSearchProblem
  have hval : evalIPCOnSearch
      (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
      (fun _ => diagSearch.toSearchProblem) = p := by
    simp only [evalIPCOnSearch_imp, evalIPCOnSearch_falsum]
    change ((p ⇨ ⊥) ⇨ p) ⇨ p = p
    rw [hpc, bot_himp, top_himp]
  rw [hval]
  exact lem_fails_on_search_lattice

/-- **`diagSearch_inFP_and_refute_fail`:**
neither `diagSearch` nor any `Refute_d(diagSearch)` (`d ≥ 1`) lies in `FP`. -/
theorem diagSearch_inFP_and_refute_fail :
    ¬ InFP diagSearch.toSearchProblem ∧
      ∀ d : Nat, 1 ≤ d → ¬ InFP (searchNegDeg d diagSearch.toSearchProblem) :=
  ⟨diagSearch_not_inFP, diagSearch_negDeg_not_inFP⟩

/-- **Complete Heyting Refutation Lattice Synthesis Theorem:**
unites the three main developments of Ben-David & Ebtehaj (`arXiv:2611.25046`) in one bundle:
1. Heyting-algebra adjunction on `SearchIdeal` and `VerifiableSearchProblem`, together with
   `reduces_to_both_and_refute_implies_fp` (`R ≤ S ∧ R ≤ Refute_d(S) → R ∈ FP`);
2. constructive finite-window dichotomy `constructive_search_or_refute_window_dichotomy`,
   `(FP/poly)_{io}` dichotomy `search_or_refute_in_fp_poly_io`, `UniformSATRefuter` embedding
   `satRefute_embeds_gst_refuter`, and `TFNPUniversalQ4` bridge `switched_tfnp_heyting_bridge`;
3. soundness of intuitionistic logic `ipc_sound_on_search_lattice` and the `LJPropositional` /
   `StandardRoot.Heyting` bridge (`ipc_sound_on_lj_and_heyting`), alongside unconditional
   refutations of classical `LEM` (`lem_fails_on_search_lattice`),
   Peirce's Law (`peirce_fails_on_search_lattice`), and both-`FP` decidability
   (`diagSearch_inFP_and_refute_fail`), with zero custom axioms. -/
theorem i12_heyting_refutation_lattice_synthesis [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ I J K : SearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) ∧
    (∀ (R : SearchProblem) (S : VerifiableSearchProblem) (d : Nat),
      PolyReduces R S.toSearchProblem → PolyReduces R (searchNegDeg d S.toSearchProblem) → InFP R) ∧
    (∀ (S : VerifiableSearchProblem) (d m : Nat),
      (∃ a : Word, a.length ≤ 3 * (m + 1) ^ 2 ∧
        ∀ x : Word, x.length = m → S.rel x (univCombiner S d a x)) ∨
      ∃ a' : Word, a'.length ≤ 3 * (m + 1) ^ 2 ∧
        ∀ M : Word, M.length = m →
          (searchNegDeg d S.toSearchProblem).rel M (univRefuter S d a' M)) ∧
    (∀ (S : VerifiableSearchProblem) (d : Nat),
      InFPPolyIO S.toSearchProblem ∨ InFPPolyAE (searchNegDeg d S.toSearchProblem)) ∧
    (∀ w : Nat, ∃ (d : Nat) (M_w : Word),
      isWellFormedImplCand M_w = true ∧
      (∀ y : Word, (searchNegDeg d satDecisionSearch.toSearchProblem).rel M_w (pairWord y []) ↔
        CodedClockedFamily.run w y ≠ some (SATCertificate.satWord y))) ∧
    InFP zeroPPPSearchProblem.toSearchProblem ∧
    (∀ φ : FFL.Propositional.Formula Nat,
      (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ →
      ∀ (v : Nat → FFL.FirstOrder.Sentenceᵢ ℒₒᵣ) (ρ : Nat → SearchProblem),
        evalIPCOnSearch φ ρ = ⊤ ∧ StandardRoot.Heyting ⊢ embedIPCInSentence v φ) ∧
    (evalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤) ∧
    (evalIPCOnSearch
      (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
      (fun _ => diagSearch.toSearchProblem) ≠ ⊤) ∧
    (¬ InFP diagSearch.toSearchProblem ∧
      ∀ d : Nat, 1 ≤ d → ¬ InFP (searchNegDeg d diagSearch.toSearchProblem)) := by
  refine ⟨SearchIdeal.searchMeet_le_iff_le_searchImpl,
    fun R S d h1 h2 => reduces_to_both_and_refute_implies_fp h1 h2,
    constructive_search_or_refute_window_dichotomy,
    search_or_refute_in_fp_poly_io,
    fun w => ?_,
    zeroPPPSearchProblem_inFP,
    fun φ hφ v ρ => ipc_sound_on_lj_and_heyting hφ v ρ,
    lem_fails_on_search_lattice,
    peirce_fails_on_search_lattice,
    diagSearch_inFP_and_refute_fail⟩
  obtain ⟨d, M_w, hwf, hiff, _⟩ := satRefute_embeds_gst_refuter w
  exact ⟨d, M_w, hwf, hiff⟩

end I12c

end PNP.HeytingRefutationLattice



