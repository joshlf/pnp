/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Alternating Bounded-Quantifier Hierarchy and Concrete Polynomial-Time Machines (Wrathall 1976)

This module establishes the concrete computational and structural foundations for Celia Wrathall,
*"Complete sets and the polynomial-time hierarchy"*, *Theoretical Computer Science*
**3**(1):23–33 (October 1976), `doi:10.1016/0304-3975(76)90062-1`.

## Main Contents

1. **Polynomial Bounds and Binary Word Codecs (Sections 1–2):**
   - `PolyBound` (`c * (n + 1) ^ d`) with monotonicity, addition, multiplication, composition,
     and domination (`max`) closures.
   - Self-delimiting pairing (`pairWord` / `unpairWord` / `fstWord` / `sndWord`), fixed-width
     sentinel padding (`encodePad` / `decodePad`) giving a surjection from `(m + 1)`-bit strings
     onto `{y | |y| ≤ m}`, and fixed-width binary natural-number encoding (`natToBits` /
     `bitsToNat`).
2. **Concrete Uniform Clocked Polynomial-Time Machines and Transducers (Sections 3–4):**
   - Concrete, countable, finite-syntax inductive languages `PolyNatExpr`, `PolyNatBool`,
     `WordProg`, and `BoolProg` with explicit step counters (`stepsW`, `stepsB`) and
     syntactically proved polynomial step and output-length bounds (`lenBoundW`, `timeBoundW`,
     `timeBoundB`).
   - `PolyTimeMachine`, `PolyTimeTransducer`, `InP`, and polynomial-time many-one reducibility
     `PolyTimeReducible` (`≤_m^p`), with reflexivity, transitivity, Boolean closure, and
     downward closure.
   - **Genuine uniformity / non-triviality (`diagLang_not_inP`):** an explicit computable
     enumeration of all `BoolProg` programs yields a concrete diagonal language `diagLang`
     provably outside `InP`.
3. **Alternating Polynomial-Length Bounded-Quantifier Hierarchy (Sections 5–6):**
   - Inductive levels `InQuantSigma k L` and `InQuantPi k L` for every `k : ℕ`, with
     `InQuantSigma 0 L ↔ InP L` and `InQuantPi 0 L ↔ InP L`.
   - Flat `k`-block alternating predicate `evalAltQuant` and exact equivalence theorems
     `inQuantSigma_iff_flat` and `inQuantPi_iff_flat`.
   - Complementation duality (`L ∈ Σ_k^P ↔ Lᶜ ∈ Π_k^P`), level monotonicity
     (`Σ_k^P ∪ Π_k^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`), `≤_m^p`-downward closure, quantifier
     contraction (`∃∃ = ∃`, `∀∀ = ∀`), Boolean closure (`∧`, `∨`), and bounded universal
     index-conjunction closure (`inQuantPi_bounded_forall`).
-/

set_option autoImplicit false

namespace PNP.Wrathall76AlternatingQuantifierCore

/-! ## Section 1: Monotone Polynomial Bounds -/
/-- A binary word over `{false, true}`. -/
abbrev Word := List Bool
/-- A decidable language over `{false, true}^*`, represented by its characteristic function. -/
abbrev Lang := Word → Bool
/-- Pointwise complement of a language. -/
def complLang (L : Lang) : Lang := fun x => !(L x)
/-- Pointwise intersection of two languages. -/
def andLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x && L₂ x
/-- Pointwise union of two languages. -/
def orLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x || L₂ x
/-- Complementing twice recovers the original language. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by funext x; simp [complLang]
/-- Explicit monotone polynomial bound `coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  /- Leading multiplicative coefficient. -/
  coeff : ℕ
  /- Degree in `(n + 1)`. -/
  deg : ℕ
  deriving DecidableEq, Repr
/-- Evaluates `p : PolyBound` at input size `n`. -/
def PolyBound.eval (p : PolyBound) (n : ℕ) : ℕ := p.coeff * (n + 1) ^ p.deg
/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : ℕ) : PolyBound := ⟨c, 0⟩
/-- Linear polynomial bound `n + 1`. -/
def PolyBound.linear : PolyBound := ⟨1, 1⟩
/-- Pointwise upper bound on `p.eval n + q.eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩
/-- Pointwise product `p.eval n * q.eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.coeff * q.coeff, p.deg + q.deg⟩
/-- Pointwise upper bound on `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound := ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩
/-- Pointwise upper bound on `max (p.eval n) (q.eval n)`. -/
def PolyBound.maxB (p q : PolyBound) : PolyBound := ⟨max p.coeff q.coeff, max p.deg q.deg⟩
/-- `PolyBound.const c` evaluates to `c`. -/
@[simp] theorem PolyBound.eval_const (c n : ℕ) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]
/-- `PolyBound.linear` evaluates to `n + 1`. -/
@[simp] theorem PolyBound.eval_linear (n : ℕ) : PolyBound.linear.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.linear]
/-- Every `PolyBound` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)
/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : ℕ) : p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
/-- `p.eval n * q.eval n = (p.mul q).eval n`. -/
theorem PolyBound.eval_mul_eq (p q : PolyBound) (n : ℕ) : p.eval n * q.eval n = (p.mul q).eval n := by
  simp only [PolyBound.eval, PolyBound.mul, pow_add]; ring
/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : ℕ) : p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [PolyBound.eval, PolyBound.comp]
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hinner : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
  have hpow : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hinner p.deg
  rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm q.deg p.deg] at hpow
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg)) := Nat.mul_le_mul_left p.coeff hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by ring
/-- Left domination for `PolyBound.maxB`. -/
theorem PolyBound.le_eval_maxB_left (p q : PolyBound) (n : ℕ) : p.eval n ≤ (p.maxB q).eval n := by
  simp only [PolyBound.eval, PolyBound.maxB]
  exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
/-- Right domination for `PolyBound.maxB`. -/
theorem PolyBound.le_eval_maxB_right (p q : PolyBound) (n : ℕ) : q.eval n ≤ (p.maxB q).eval n := by
  simp only [PolyBound.eval, PolyBound.maxB]
  exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _))
/-- `n ≤ (p.maxB PolyBound.linear).eval n`. -/
theorem PolyBound.self_le_maxB_linear (p : PolyBound) (n : ℕ) : n ≤ (p.maxB PolyBound.linear).eval n := by
  have h := PolyBound.le_eval_maxB_right p PolyBound.linear n; simp only [PolyBound.eval_linear] at h; omega
/-- `p.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_eval_add_left (p q : PolyBound) (n : ℕ) : p.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_right _ _) (PolyBound.eval_add_le p q n)
/-- `q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_eval_add_right (p q : PolyBound) (n : ℕ) : q.eval n ≤ (p.add q).eval n :=
  Nat.le_trans (Nat.le_add_left _ _) (PolyBound.eval_add_le p q n)

/-! ## Section 2: Binary Word Pairing, Sentinel Padding, and Fixed-Width Numbers -/
/-- Self-delimiting binary pairing `1^{|u|} ++ [false] ++ u ++ v`. -/
def pairWord (u v : Word) : Word := List.replicate u.length true ++ [false] ++ u ++ v
/-- Exact bit-length of `pairWord u v`. -/
theorem pairWord_length (u v : Word) : (pairWord u v).length = 2 * u.length + 1 + v.length := by
  simp [pairWord]; omega
/-- Counts leading `true` bits before the first `false` bit. -/
def countLeadingTrue : Word → Option (ℕ × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match countLeadingTrue rest with
    | none => none
    | some (k, tail) => some (k + 1, tail)
/-- Exact inverse of `List.replicate k true ++ [false] ++ rest`. -/
theorem countLeadingTrue_replicate (k : ℕ) (rest : Word) :
    countLeadingTrue (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, countLeadingTrue, ih]
/-- Soundness of `countLeadingTrue`. -/
theorem countLeadingTrue_sound : ∀ {xs : Word} {k : ℕ} {rest : Word},
      countLeadingTrue xs = some (k, rest) → xs = List.replicate k true ++ false :: rest
  | [], _, _, h => by simp [countLeadingTrue] at h
  | false :: rs, k, rest, h => by
    simp only [countLeadingTrue, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: rs, k, rest, h => by
    simp only [countLeadingTrue] at h
    cases hc : countLeadingTrue rs with
    | none => simp [hc] at h
    | some p =>
      rcases p with ⟨k', t⟩
      simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [List.replicate_succ, countLeadingTrue_sound hc]
/-- Inverse of `pairWord`; returns `none` on malformed words. -/
def unpairWord (w : Word) : Option (Word × Word) :=
  match countLeadingTrue w with
  | none => none
  | some (k, rest) =>
    if k ≤ rest.length then some (rest.take k, rest.drop k) else none
/-- Exact round-trip law: `unpairWord (pairWord u v) = some (u, v)`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = some (u, v) := by
  have h1 : pairWord u v = List.replicate u.length true ++ false :: (u ++ v) := by simp [pairWord, List.append_assoc]
  rw [h1, unpairWord, countLeadingTrue_replicate]
  simp
/-- Soundness of `unpairWord`: valid decodings reconstruct the original word. -/
theorem unpairWord_sound {w u v : Word} (h : unpairWord w = some (u, v)) : w = pairWord u v := by
  unfold unpairWord at h
  cases hc : countLeadingTrue w with
  | none => simp [hc] at h
  | some p =>
    rcases p with ⟨k, rest⟩
    simp only [hc] at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have htk : (rest.take k).length = k := by simp [List.length_take, Nat.min_eq_left hle]
      have hw := countLeadingTrue_sound hc; rw [hw]
      simp only [pairWord, List.append_assoc, List.cons_append, List.nil_append, htk, List.take_append_drop]
    · cases h
/-- Injectivity of `pairWord`. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hu := congrArg unpairWord h; simpa using hu
/-- First projection of `unpairWord` (defaulting to `[]`). -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (u, _) => u
  | none => []
/-- Second projection of `unpairWord` (defaulting to `[]`). -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, v) => v
  | none => []
/-- `fstWord (pairWord u v) = u`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by simp [fstWord]
/-- `sndWord (pairWord u v) = v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by simp [sndWord]
/-- `(fstWord w).length ≤ w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨u, v⟩
    have hw := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hw; dsimp only; omega
/-- `(sndWord w).length ≤ w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
    rcases p with ⟨u, v⟩
    have hw := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hw; dsimp only; omega
/-- Fixed-width sentinel padding: encodes `y` (truncated to `m` bits) as an `(m + 1)`-bit word
`y.take m ++ [true] ++ replicate (m - (y.take m).length) false`. -/
def encodePad (m : ℕ) (y : Word) : Word :=
  let y' := y.take m
  y' ++ [true] ++ List.replicate (m - y'.length) false
/-- Exact length of `encodePad m y` is always `m + 1`. -/
@[simp] theorem encodePad_length (m : ℕ) (y : Word) : (encodePad m y).length = m + 1 := by
  simp only [encodePad, List.length_append, List.length_singleton, List.length_replicate, List.length_take]; omega
/-- Strips trailing `false` bits from a reversed word, then removes one `true` sentinel. -/
def stripPadRev : Word → Word
  | [] => []
  | false :: rs => stripPadRev rs
  | true :: rs => rs.reverse
/-- Decodes a sentinel-padded word by dropping trailing `false` bits and one `true` sentinel. -/
def decodePad (v : Word) : Word := stripPadRev v.reverse
private theorem stripPadRev_replicate_false (k : ℕ) (rs : Word) :
    stripPadRev (List.replicate k false ++ rs) = stripPadRev rs := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, stripPadRev, ih]
/-- Round-trip law: for every `y` with `y.length ≤ m`, `decodePad (encodePad m y) = y`. -/
theorem decodePad_encodePad {m : ℕ} {y : Word} (h : y.length ≤ m) : decodePad (encodePad m y) = y := by
  have ht : y.take m = y := List.take_of_length_le h
  simp only [decodePad, encodePad, ht, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.append_assoc, List.singleton_append]
  rw [stripPadRev_replicate_false]; simp [stripPadRev]
private theorem stripPadRev_length_lt : ∀ (rs : Word), rs ≠ [] → (stripPadRev rs).length < rs.length
  | [], h => absurd rfl h
  | true :: rs, _ => by simp [stripPadRev]
  | false :: rs, _ => by
    cases rs with
    | nil => simp [stripPadRev]
    | cons b bs =>
      have ih := stripPadRev_length_lt (b :: bs) (List.cons_ne_nil _ _)
      simp only [stripPadRev, List.length_cons] at ih ⊢; omega
/-- Every non-empty word decodes under `decodePad` to a strictly shorter word. -/
theorem decodePad_length_lt {v : Word} (hv : v ≠ []) : (decodePad v).length < v.length := by
  have hrev : v.reverse ≠ [] := by intro h; exact hv (List.reverse_eq_nil_iff.mp h)
  have hlt := stripPadRev_length_lt v.reverse hrev; simpa [decodePad] using hlt
/-- Every `(m + 1)`-bit word decodes under `decodePad` to a word of length at most `m`. -/
theorem decodePad_length_le_of_eq {m : ℕ} {v : Word} (hv : v.length = m + 1) : (decodePad v).length ≤ m := by
  have hne : v ≠ [] := by intro h; subst h; simp at hv
  have hlt := decodePad_length_lt hne; omega
/-- Every word decodes under `decodePad` to a word of length at most `v.length`. -/
theorem decodePad_length_le (v : Word) : (decodePad v).length ≤ v.length := by
  cases v with
  | nil => simp [decodePad, stripPadRev]
  | cons b bs => exact Nat.le_of_lt (decodePad_length_lt (List.cons_ne_nil _ _))
/-- Existential equivalence between bounded-length words and exact-length padded words. -/
theorem exists_le_iff_exists_pad (m : ℕ) (P : Word → Prop) : (∃ y : Word, y.length ≤ m ∧ P y) ↔
      (∃ v : Word, v.length = m + 1 ∧ P (decodePad v)) := by
  constructor
  · rintro ⟨y, hy, hP⟩
    exact ⟨encodePad m y, encodePad_length m y, by rwa [decodePad_encodePad hy]⟩
  · rintro ⟨v, hv, hP⟩; exact ⟨decodePad v, decodePad_length_le_of_eq hv, hP⟩
/-- Universal equivalence between bounded-length words and exact-length padded words. -/
theorem forall_le_iff_forall_pad (m : ℕ) (P : Word → Prop) : (∀ y : Word, y.length ≤ m → P y) ↔
      (∀ v : Word, v.length = m + 1 → P (decodePad v)) := by
  constructor
  · intro h v hv; exact h (decodePad v) (decodePad_length_le_of_eq hv)
  · intro h y hy
    have hv := h (encodePad m y) (encodePad_length m y)
    rwa [decodePad_encodePad hy] at hv
/-- LSB-first fixed-width binary encoding of a natural number `n` in `W` bits. -/
def natToBits (W n : ℕ) : Word := (List.range W).map fun i => n.testBit i
/-- Exact length of `natToBits W n`. -/
@[simp] theorem natToBits_length (W n : ℕ) : (natToBits W n).length = W := by simp [natToBits]
/-- Decodes an LSB-first binary word into a natural number. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs
private theorem natToBits_succ (W n : ℕ) : natToBits (W + 1) n = n.testBit 0 :: natToBits W (n / 2) := by
  unfold natToBits; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.testBit_div_two]
/-- `bitsToNat (natToBits W n) = n % 2 ^ W`. -/
theorem bitsToNat_natToBits (W : ℕ) : ∀ n : ℕ, bitsToNat (natToBits W n) = n % 2 ^ W := by
  induction W with
  | zero => intro n; simp [natToBits, bitsToNat, Nat.mod_one]
  | succ W ih =>
    intro n; rw [natToBits_succ, bitsToNat, ih (n / 2), Nat.testBit_zero]
    have hmod : n % 2 ^ (W + 1) = n % 2 + 2 * ((n / 2) % 2 ^ W) := by
      have hdiv : n / 2 = 2 ^ W * ((n / 2) / 2 ^ W) + (n / 2) % 2 ^ W :=
        (Nat.div_add_mod (n / 2) (2 ^ W)).symm
      have hn : n = 2 * (n / 2) + n % 2 := by omega
      have hlt : n % 2 + 2 * ((n / 2) % 2 ^ W) < 2 ^ (W + 1) := by
        have h1 : n % 2 < 2 := Nat.mod_lt n (by decide)
        have h2 : (n / 2) % 2 ^ W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W); rw [pow_succ']; omega
      have hdecomp : n = (n / 2 / 2 ^ W) * 2 ^ (W + 1) + (n % 2 + 2 * ((n / 2) % 2 ^ W)) := by
        rw [pow_succ']; linarith
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
/-- Exact round-trip law: `bitsToNat (natToBits W n) = n` whenever `n < 2 ^ W`. -/
theorem bitsToNat_natToBits_of_lt {W n : ℕ} (h : n < 2 ^ W) : bitsToNat (natToBits W n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]
/-- Right-pads or truncates a word to exact length `m` using `false`. -/
def fixWidth (m : ℕ) (w : Word) : Word := w.take m ++ List.replicate (m - w.length) false
/-- Exact length of `fixWidth m w` is `m`. -/
@[simp] theorem fixWidth_length (m : ℕ) (w : Word) : (fixWidth m w).length = m := by simp [fixWidth]; omega
/-- `fixWidth m w = w` whenever `w.length = m`. -/
theorem fixWidth_eq_of_length {m : ℕ} {w : Word} (h : w.length = m) : fixWidth m w = w := by
  simp [fixWidth, h, List.take_of_length_le (Nat.le_of_eq h)]
/-- Exact bijective dyadic encoding from binary words to natural numbers. -/
def wordToNat : Word → ℕ
  | [] => 0
  | b :: bs => 2 * wordToNat bs + (if b then 2 else 1)
/-- Exact inverse of `wordToNat`. -/
def natToWord : ℕ → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)
/-- `natToWord (wordToNat w) = w`. -/
theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: bs => by
    have h : wordToNat (false :: bs) = (2 * wordToNat bs) + 1 := rfl; rw [h, natToWord]
    have hm : (2 * wordToNat bs) % 2 = 0 := Nat.mul_mod_right 2 _
    have hd : (2 * wordToNat bs) / 2 = wordToNat bs := Nat.mul_div_right _ (by decide)
    simp [hm, hd, natToWord_wordToNat bs]
  | true :: bs => by
    have h : wordToNat (true :: bs) = (2 * wordToNat bs + 1) + 1 := rfl; rw [h, natToWord]
    have hm : (2 * wordToNat bs + 1) % 2 = 1 := by omega
    have hd : (2 * wordToNat bs + 1) / 2 = wordToNat bs := by omega
    simp [hm, hd, natToWord_wordToNat bs]
/-- `wordToNat (natToWord n) = n`. -/
theorem wordToNat_natToWord : ∀ n : ℕ, wordToNat (natToWord n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToWord, wordToNat]
    | succ m =>
      rw [natToWord, wordToNat, ih (m / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

/-! ## Section 3: Concrete Uniform Clocked Polynomial-Time Programs -/
/-- Concrete finite-syntax polynomial-bounded natural-number expressions over the current input
length `inputLen` and enclosing loop indices `loopVar k`. -/
inductive PolyNatExpr : Type where
  /- Constant natural number. -/
  | const : ℕ → PolyNatExpr
  /- Length `|x|` of the current input word. -/
  | inputLen : PolyNatExpr
  /- Loop variable at de Bruijn index `idx` (defaulting to `0`). -/
  | loopVar : ℕ → PolyNatExpr
  /- Sum `e₁ + e₂`. -/
  | add : PolyNatExpr → PolyNatExpr → PolyNatExpr
  /- Product `e₁ * e₂`. -/
  | mul : PolyNatExpr → PolyNatExpr → PolyNatExpr
  /- Truncated subtraction `e₁ - e₂`. -/
  | sub : PolyNatExpr → PolyNatExpr → PolyNatExpr
  /- Euclidean quotient `e₁ / e₂` (`0` when `e₂ = 0`). -/
  | div : PolyNatExpr → PolyNatExpr → PolyNatExpr
  /- Euclidean remainder `e₁ % e₂`. -/
  | mod : PolyNatExpr → PolyNatExpr → PolyNatExpr
  /- Binary bit-length `Nat.size e` (satisfying `e < 2 ^ Nat.size e` and `Nat.size e ≤ e`). -/
  | bitLen : PolyNatExpr → PolyNatExpr
  deriving DecidableEq, Repr
/-- Boolean comparisons over `PolyNatExpr` (evaluated at compile/index time). -/
inductive PolyNatBool : Type where
  /- Constant Boolean. -/
  | const : Bool → PolyNatBool
  /- Strict inequality `e₁ < e₂`. -/
  | lt : PolyNatExpr → PolyNatExpr → PolyNatBool
  /- Equality `e₁ = e₂`. -/
  | eq : PolyNatExpr → PolyNatExpr → PolyNatBool
  /- Bit test `(e₁).testBit (e₂)`. -/
  | testBit : PolyNatExpr → PolyNatExpr → PolyNatBool
  /- Logical negation. -/
  | not : PolyNatBool → PolyNatBool
  /- Logical conjunction. -/
  | and : PolyNatBool → PolyNatBool → PolyNatBool
  /- Logical disjunction. -/
  | or : PolyNatBool → PolyNatBool → PolyNatBool
  deriving DecidableEq, Repr
/-- Evaluates a `PolyNatExpr` given input length `n` and loop-index environment `env`. -/
def PolyNatExpr.eval (e : PolyNatExpr) (n : ℕ) (env : List ℕ) : ℕ :=
  match e with
  | .const c => c
  | .inputLen => n
  | .loopVar i => env.getD i 0
  | .add a b => a.eval n env + b.eval n env
  | .mul a b => a.eval n env * b.eval n env
  | .sub a b => a.eval n env - b.eval n env
  | .div a b => a.eval n env / b.eval n env
  | .mod a b => a.eval n env % b.eval n env
  | .bitLen a => Nat.size (a.eval n env)
/-- Evaluates a `PolyNatBool` given input length `n` and loop-index environment `env`. -/
def PolyNatBool.eval (b : PolyNatBool) (n : ℕ) (env : List ℕ) : Bool :=
  match b with
  | .const v => v
  | .lt e₁ e₂ => decide (e₁.eval n env < e₂.eval n env)
  | .eq e₁ e₂ => decide (e₁.eval n env = e₂.eval n env)
  | .testBit e₁ e₂ => (e₁.eval n env).testBit (e₂.eval n env)
  | .not p => !(p.eval n env)
  | .and p q => p.eval n env && q.eval n env
  | .or p q => p.eval n env || q.eval n env
/-- Shifts all `loopVar` indices in a `PolyNatExpr` up by `k`. -/
def PolyNatExpr.shift (k : ℕ) : PolyNatExpr → PolyNatExpr
  | .const c => .const c
  | .inputLen => .inputLen
  | .loopVar i => .loopVar (i + k)
  | .add a b => .add (a.shift k) (b.shift k)
  | .mul a b => .mul (a.shift k) (b.shift k)
  | .sub a b => .sub (a.shift k) (b.shift k)
  | .div a b => .div (a.shift k) (b.shift k)
  | .mod a b => .mod (a.shift k) (b.shift k)
  | .bitLen a => .bitLen (a.shift k)
/-- Shifts all `loopVar` indices in a `PolyNatBool` up by `k`. -/
def PolyNatBool.shift (k : ℕ) : PolyNatBool → PolyNatBool
  | .const v => .const v
  | .lt a b => .lt (a.shift k) (b.shift k)
  | .eq a b => .eq (a.shift k) (b.shift k)
  | .testBit a b => .testBit (a.shift k) (b.shift k)
  | .not p => .not (p.shift k)
  | .and p q => .and (p.shift k) (q.shift k)
  | .or p q => .or (p.shift k) (q.shift k)
/-- Shifting by `1` ignores a newly pushed head of `env`. -/
@[simp] theorem PolyNatExpr.eval_shift_one (e : PolyNatExpr) (n i : ℕ) (env : List ℕ) :
    (e.shift 1).eval n (i :: env) = e.eval n env := by
  induction e with
  | const c => rfl
  | inputLen => rfl
  | loopVar j => simp [PolyNatExpr.shift, PolyNatExpr.eval]
  | add a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | mul a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | sub a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | div a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | mod a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | bitLen a iha => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha]
/-- Shifting a `PolyNatBool` by `1` ignores a newly pushed head of `env`. -/
@[simp] theorem PolyNatBool.eval_shift_one (b : PolyNatBool) (n i : ℕ) (env : List ℕ) :
    (b.shift 1).eval n (i :: env) = b.eval n env := by
  induction b with
  | const v => rfl
  | lt e₁ e₂ => simp [PolyNatBool.shift, PolyNatBool.eval]
  | eq e₁ e₂ => simp [PolyNatBool.shift, PolyNatBool.eval]
  | testBit e₁ e₂ => simp [PolyNatBool.shift, PolyNatBool.eval]
  | not p ih => simp [PolyNatBool.shift, PolyNatBool.eval, ih]
  | and p q ihp ihq => simp [PolyNatBool.shift, PolyNatBool.eval, ihp, ihq]
  | or p q ihp ihq => simp [PolyNatBool.shift, PolyNatBool.eval, ihp, ihq]
/-- Syntactic polynomial upper bound on `e.eval n env` as a function of `max n (maxEnv env)`. -/
def PolyNatExpr.polyBound : PolyNatExpr → PolyBound
  | .const c => PolyBound.const c
  | .inputLen => PolyBound.linear
  | .loopVar _ => PolyBound.linear
  | .add a b => a.polyBound.add b.polyBound
  | .mul a b => a.polyBound.mul b.polyBound
  | .sub a _ => a.polyBound
  | .div a _ => a.polyBound
  | .mod a _ => a.polyBound
  | .bitLen a => a.polyBound
/-- Maximum entry in a loop-index environment. -/
def maxEnv : List ℕ → ℕ
  | [] => 0
  | a :: as => max a (maxEnv as)
/-- Every entry `env.getD i 0` is bounded by `maxEnv env`. -/
theorem getD_le_maxEnv : ∀ (env : List ℕ) (i : ℕ), env.getD i 0 ≤ maxEnv env
  | [], _ => Nat.zero_le _
  | a :: as, 0 => le_max_left a (maxEnv as)
  | a :: as, i + 1 => Nat.le_trans (getD_le_maxEnv as i) (le_max_right a (maxEnv as))
/-- Every `PolyNatExpr` is bounded by its syntactic `polyBound` at `M ≥ max n (maxEnv env)`. -/
theorem PolyNatExpr.eval_le_polyBound (e : PolyNatExpr) {n M : ℕ} {env : List ℕ}
    (hn : n ≤ M) (henv : maxEnv env ≤ M) :
    e.eval n env ≤ e.polyBound.eval M := by
  induction e with
  | const c => simp [PolyNatExpr.eval, PolyNatExpr.polyBound]
  | inputLen => simp [PolyNatExpr.eval, PolyNatExpr.polyBound]; omega
  | loopVar i =>
    simp only [PolyNatExpr.eval, PolyNatExpr.polyBound, PolyBound.eval_linear]
    have h := Nat.le_trans (getD_le_maxEnv env i) henv; omega
  | add a b iha ihb => exact Nat.le_trans (Nat.add_le_add iha ihb) (PolyBound.eval_add_le _ _ M)
  | mul a b iha ihb =>
    rw [PolyNatExpr.eval, PolyNatExpr.polyBound, ← PolyBound.eval_mul_eq]; exact Nat.mul_le_mul iha ihb
  | sub a b iha _ => exact Nat.le_trans (Nat.sub_le _ _) iha
  | div a b iha _ => exact Nat.le_trans (Nat.div_le_self _ _) iha
  | mod a b iha _ => exact Nat.le_trans (Nat.mod_le _ _) iha
  | bitLen a iha => exact Nat.le_trans (Nat.size_le.mpr Nat.lt_two_pow_self) iha

mutual
  /-- Concrete finite-syntax uniform polynomial-time word transducers (`Word → Word`).
  Every program carries a syntactically proved polynomial bound on both output length and
  step count. -/
  inductive WordProg : Type where
    /- Returns the current input word `x`. -/
    | id : WordProg
    /- Returns a fixed constant word `w`. -/
    | const : Word → WordProg
    /- Concatenates `e₁(x) ++ e₂(x)`. -/
    | append : WordProg → WordProg → WordProg
    /- First projection `fstWord (e x)`. -/
    | fst : WordProg → WordProg
    /- Second projection `sndWord (e x)`. -/
    | snd : WordProg → WordProg
    /- Subword slice `((w x).drop |(s x)|).take |(l x)|`. -/
    | slice : WordProg → WordProg → WordProg → WordProg
    /- Sentinel unpadding `decodePad (w x)`. -/
    | unpad : WordProg → WordProg
    /- Unary word `List.replicate (e.eval |x| env) true`. -/
    | unaryExpr : PolyNatExpr → WordProg
    /- Fixed-width LSB-first binary integer `natToBits (W.eval |x| env) (v.eval |x| env)`. -/
    | natBits : PolyNatExpr → PolyNatExpr → WordProg
    /- Unary product `List.replicate (|a x| * |b x|) true`. -/
    | mulUnary : WordProg → WordProg → WordProg
    /- Conditional branch `if b x then e₁ x else e₂ x`. -/
    | ite : BoolProg → WordProg → WordProg → WordProg
    /- Sequential composition `f (g x)` (with `f` evaluated in empty loop environment). -/
    | comp : WordProg → WordProg → WordProg
    /- Fixed-width bounded concatenation over `i ∈ [0, count)`: each body output is
    normalized to exact width `width` via `fixWidth`. -/
    | flatMapFixed : PolyNatExpr → PolyNatExpr → WordProg → WordProg
    deriving DecidableEq

  /-- Concrete finite-syntax uniform polynomial-time Boolean deciders (`Word → Bool`). -/
  inductive BoolProg : Type where
    /- Evaluates a `PolyNatBool` comparison on `(|x|, env)`. -/
    | natCmp : PolyNatBool → BoolProg
    /- Logical negation. -/
    | not : BoolProg → BoolProg
    /- Logical conjunction. -/
    | and : BoolProg → BoolProg → BoolProg
    /- Word equality `u x == v x`. -/
    | eqWord : WordProg → WordProg → BoolProg
    /- Word length comparison `|u x| ≤ |v x|`. -/
    | leLen : WordProg → WordProg → BoolProg
    /- Binary-indexed bit access `(w x).getD (bitsToNat (idx x)) false`. -/
    | bitAtBin : WordProg → WordProg → BoolProg
    /- Checks whether `unpairWord (w x)` succeeds. -/
    | isPair : WordProg → BoolProg
    /- Pullback along a word transducer `b (g x)` (with `b` in empty loop environment). -/
    | comp : BoolProg → WordProg → BoolProg
    /- Bounded universal index quantification `∀ i < bound, body x (i :: env)`. -/
    | forAllIdx : PolyNatExpr → BoolProg → BoolProg
    deriving DecidableEq
end
/-- Derived constructor: prepend a fixed bit `b :: e(x)`. -/
def WordProg.cons (b : Bool) (e : WordProg) : WordProg := .append (.const [b]) e
/-- Derived constructor: self-delimiting binary pair `pairWord (e₁ x) (e₂ x)`. -/
def WordProg.pair (e₁ e₂ : WordProg) : WordProg :=
  .append (.append (.append (.mulUnary e₁ (.const [true])) (.const [false])) e₁) e₂
/-- Derived constructor: constant Boolean program. -/
def BoolProg.const (b : Bool) : BoolProg := .natCmp (.const b)
/-- Derived constructor: logical disjunction via De Morgan's law. -/
def BoolProg.or (p q : BoolProg) : BoolProg := .not (.and (.not p) (.not q))
/-- Derived constructor: unary-indexed bit access `(w x).getD |(idx x)| false`. -/
def BoolProg.bitAt (w idx : WordProg) : BoolProg := .eqWord (.slice w idx (.const [true])) (.const [true])
/-- Derived constructor: bounded existential index quantification via De Morgan's law. -/
def BoolProg.existsIdx (bnd : PolyNatExpr) (body : BoolProg) : BoolProg := .not (.forAllIdx bnd (.not body))

mutual
  /-- Evaluates a `WordProg` on input `x` and loop environment `env`. -/
  def evalW : WordProg → Word → List ℕ → Word
    | .id, x, _ => x
    | .const w, _, _ => w
    | .append e₁ e₂, x, env => evalW e₁ x env ++ evalW e₂ x env
    | .fst e, x, env => fstWord (evalW e x env)
    | .snd e, x, env => sndWord (evalW e x env)
    | .slice w s l, x, env => ((evalW w x env).drop (evalW s x env).length).take (evalW l x env).length
    | .unpad w, x, env => decodePad (evalW w x env)
    | .unaryExpr e, x, env => List.replicate (e.eval x.length env) true
    | .natBits W v, x, env => natToBits (W.eval x.length env) (v.eval x.length env)
    | .mulUnary a b, x, env => List.replicate ((evalW a x env).length * (evalW b x env).length) true
    | .ite c t f, x, env => if evalB c x env then evalW t x env else evalW f x env
    | .comp f g, x, env => evalW f (evalW g x env) []
    | .flatMapFixed cnt wid body, x, env =>
      let w := wid.eval x.length env
      (List.range (cnt.eval x.length env)).flatMap fun i => fixWidth w (evalW body x (i :: env))

  /-- Evaluates a `BoolProg` on input `x` and loop environment `env`. -/
  def evalB : BoolProg → Word → List ℕ → Bool
    | .natCmp p, x, env => p.eval x.length env
    | .not p, x, env => !(evalB p x env)
    | .and p q, x, env => evalB p x env && evalB q x env
    | .eqWord u v, x, env => decide (evalW u x env = evalW v x env)
    | .leLen u v, x, env => decide ((evalW u x env).length ≤ (evalW v x env).length)
    | .bitAtBin w idx, x, env => (evalW w x env).getD (bitsToNat (evalW idx x env)) false
    | .isPair w, x, env => (unpairWord (evalW w x env)).isSome
    | .comp b g, x, env => evalB b (evalW g x env) []
    | .forAllIdx bnd body, x, env => (List.range (bnd.eval x.length env)).all fun i => evalB body x (i :: env)
end
/-- Evaluation law for `WordProg.cons`. -/
@[simp] theorem evalW_cons (b : Bool) (e : WordProg) (x : Word) (env : List ℕ) :
    evalW (.cons b e) x env = b :: evalW e x env := rfl
/-- Evaluation law for `WordProg.pair`. -/
@[simp] theorem evalW_pair (e₁ e₂ : WordProg) (x : Word) (env : List ℕ) :
    evalW (.pair e₁ e₂) x env = pairWord (evalW e₁ x env) (evalW e₂ x env) := by
  simp [WordProg.pair, evalW, pairWord]
/-- Evaluation law for `BoolProg.const`. -/
@[simp] theorem evalB_const (b : Bool) (x : Word) (env : List ℕ) : evalB (.const b) x env = b := rfl
/-- Evaluation law for `BoolProg.or`. -/
@[simp] theorem evalB_or (p q : BoolProg) (x : Word) (env : List ℕ) :
    evalB (.or p q) x env = (evalB p x env || evalB q x env) := by
  simp [BoolProg.or, evalB]
/-- Evaluation law for `BoolProg.bitAt`. -/
@[simp] theorem evalB_bitAt (w idx : WordProg) (x : Word) (env : List ℕ) :
    evalB (.bitAt w idx) x env = (evalW w x env).getD (evalW idx x env).length false := by
  simp only [BoolProg.bitAt, evalB, evalW, List.length_cons, List.length_nil, Nat.zero_add]
  generalize evalW w x env = u
  generalize (evalW idx x env).length = i
  by_cases hi : i < u.length
  · have hd : u.drop i = u[i] :: u.drop (i + 1) := by
      induction u generalizing i with
      | nil => cases hi
      | cons a as ih =>
        cases i with
        | zero => rfl
        | succ j => exact ih j (by simp only [List.length_cons] at hi; omega)
    rw [hd, List.take_succ_cons, List.take_zero]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    cases u[i] <;> decide
  · have hd : u.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : u.length ≤ i)]
/-- Evaluation law for `BoolProg.existsIdx`. -/
@[simp] theorem evalB_existsIdx (bnd : PolyNatExpr) (body : BoolProg) (x : Word) (env : List ℕ) :
    evalB (.existsIdx bnd body) x env =
      (List.range (bnd.eval x.length env)).any fun i => evalB body x (i :: env) := by
  simp only [BoolProg.existsIdx, evalB]; rw [Bool.eq_iff_iff]; simp [List.any_eq_true]

/- Explicit step-count cost model for `WordProg` and `BoolProg`. -/
mutual
  /-- Number of primitive steps taken to evaluate `WordProg` on `(x, env)`. -/
  def stepsW : WordProg → Word → List ℕ → ℕ
    | .id, x, _ => x.length + 1
    | .const w, _, _ => w.length + 1
    | .append e₁ e₂, x, env => stepsW e₁ x env + stepsW e₂ x env + 1
    | .fst e, x, env => stepsW e x env + (evalW e x env).length + 1
    | .snd e, x, env => stepsW e x env + (evalW e x env).length + 1
    | .slice w s l, x, env => stepsW w x env + stepsW s x env + stepsW l x env + (evalW w x env).length + 1
    | .unpad w, x, env => stepsW w x env + (evalW w x env).length + 1
    | .unaryExpr e, x, env => e.eval x.length env + 1
    | .natBits W _, x, env => W.eval x.length env + 1
    | .mulUnary a b, x, env => stepsW a x env + stepsW b x env + (evalW a x env).length * (evalW b x env).length + 1
    | .ite c t f, x, env => stepsB c x env + (if evalB c x env then stepsW t x env else stepsW f x env) + 1
    | .comp f g, x, env => stepsW g x env + stepsW f (evalW g x env) [] + 1
    | .flatMapFixed cnt wid body, x, env =>
      let c := cnt.eval x.length env; let w := wid.eval x.length env
      1 + ((List.range c).map fun i => stepsW body x (i :: env) + w + 1).sum

  /-- Number of primitive steps taken to evaluate `BoolProg` on `(x, env)`. -/
  def stepsB : BoolProg → Word → List ℕ → ℕ
    | .natCmp _, _, _ => 1
    | .not p, x, env => stepsB p x env + 1
    | .and p q, x, env => stepsB p x env + stepsB q x env + 1
    | .eqWord u v, x, env => stepsW u x env + stepsW v x env + (evalW u x env).length + (evalW v x env).length + 1
    | .leLen u v, x, env => stepsW u x env + stepsW v x env + 1
    | .bitAtBin w idx, x, env =>
      stepsW w x env + stepsW idx x env + (evalW w x env).length + (evalW idx x env).length + 1
    | .isPair w, x, env => stepsW w x env + (evalW w x env).length + 1
    | .comp b g, x, env => stepsW g x env + stepsB b (evalW g x env) [] + 1
    | .forAllIdx bnd body, x, env =>
      1 + ((List.range (bnd.eval x.length env)).map fun i => stepsB body x (i :: env) + 1).sum
end
/-- Syntactic polynomial upper bound on output length of a `WordProg` as a function of `max |x| (maxEnv env)`. -/
def lenBoundW : WordProg → PolyBound
  | .id => PolyBound.linear
  | .const w => PolyBound.const w.length
  | .append e₁ e₂ => (lenBoundW e₁).add (lenBoundW e₂)
  | .fst e => lenBoundW e
  | .snd e => lenBoundW e
  | .slice w _ _ => lenBoundW w
  | .unpad w => lenBoundW w
  | .unaryExpr e => e.polyBound
  | .natBits W _ => W.polyBound
  | .mulUnary a b => (lenBoundW a).mul (lenBoundW b)
  | .ite _ t f => (lenBoundW t).maxB (lenBoundW f)
  | .comp f g => (lenBoundW f).comp (lenBoundW g)
  | .flatMapFixed cnt wid _ => cnt.polyBound.mul wid.polyBound

/- Syntactic polynomial step bounds for `WordProg` and `BoolProg`. -/
mutual
  /-- Syntactic polynomial upper bound on `stepsW p x env` as a function of `max |x| (maxEnv env)`. -/
  def timeBoundW : WordProg → PolyBound
    | .id => PolyBound.linear.add (PolyBound.const 1)
    | .const w => PolyBound.const (w.length + 1)
    | .append e₁ e₂ => ((timeBoundW e₁).add (timeBoundW e₂)).add (PolyBound.const 1)
    | .fst e => ((timeBoundW e).add (lenBoundW e)).add (PolyBound.const 1)
    | .snd e => ((timeBoundW e).add (lenBoundW e)).add (PolyBound.const 1)
    | .slice w s l =>
      ((((timeBoundW w).add (timeBoundW s)).add (timeBoundW l)).add (lenBoundW w)).add (PolyBound.const 1)
    | .unpad w => ((timeBoundW w).add (lenBoundW w)).add (PolyBound.const 1)
    | .unaryExpr e => e.polyBound.add (PolyBound.const 1)
    | .natBits W _ => W.polyBound.add (PolyBound.const 1)
    | .mulUnary a b =>
      (((timeBoundW a).add (timeBoundW b)).add ((lenBoundW a).mul (lenBoundW b))).add (PolyBound.const 1)
    | .ite c t f => ((timeBoundB c).add ((timeBoundW t).maxB (timeBoundW f))).add (PolyBound.const 1)
    | .comp f g => ((timeBoundW g).add ((timeBoundW f).comp (lenBoundW g))).add (PolyBound.const 1)
    | .flatMapFixed cnt wid body =>
      let mArg := cnt.polyBound.maxB PolyBound.linear
      let perIter := (((timeBoundW body).comp mArg).add wid.polyBound).add (PolyBound.const 1)
      (PolyBound.const 1).add (cnt.polyBound.mul perIter)

  /-- Syntactic polynomial upper bound on `stepsB b x env` as a function of `max |x| (maxEnv env)`. -/
  def timeBoundB : BoolProg → PolyBound
    | .natCmp _ => PolyBound.const 1
    | .not p => (timeBoundB p).add (PolyBound.const 1)
    | .and p q => ((timeBoundB p).add (timeBoundB q)).add (PolyBound.const 1)
    | .eqWord u v =>
      ((((timeBoundW u).add (timeBoundW v)).add (lenBoundW u)).add (lenBoundW v)).add (PolyBound.const 1)
    | .leLen u v => ((timeBoundW u).add (timeBoundW v)).add (PolyBound.const 1)
    | .bitAtBin w idx =>
      ((((timeBoundW w).add (timeBoundW idx)).add (lenBoundW w)).add (lenBoundW idx)).add (PolyBound.const 1)
    | .isPair w => ((timeBoundW w).add (lenBoundW w)).add (PolyBound.const 1)
    | .comp b g => ((timeBoundW g).add ((timeBoundB b).comp (lenBoundW g))).add (PolyBound.const 1)
    | .forAllIdx bnd body =>
      let mArg := bnd.polyBound.maxB PolyBound.linear
      let perIter := ((timeBoundB body).comp mArg).add (PolyBound.const 1)
      (PolyBound.const 1).add (bnd.polyBound.mul perIter)
end
private theorem list_sum_map_le (xs : List ℕ) (f : ℕ → ℕ) (B : ℕ)
    (hf : ∀ i ∈ xs, f i ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := hf a (List.mem_cons_self ..)
    have has := ih fun i hi => hf i (List.mem_cons_of_mem _ hi)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
private theorem list_sum_replicate (n w : ℕ) : (List.replicate n w).sum = n * w := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
private theorem list_flatMap_length_eq (n w : ℕ) (f : ℕ → Word)
    (hf : ∀ i, (f i).length = w) : ((List.range n).flatMap f).length = n * w := by
  rw [List.length_flatMap]
  have hmap : (List.range n).map (fun i => (f i).length) = List.replicate n w := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂; simp [hf]
  rw [hmap, list_sum_replicate]
/-- Syntactic output-length bound theorem: every `WordProg` produces output of length bounded by `lenBoundW`. -/
theorem evalW_length_le_lenBoundW : ∀ (p : WordProg) {x : Word} {env : List ℕ} {M : ℕ},
      x.length ≤ M → maxEnv env ≤ M →
      (evalW p x env).length ≤ (lenBoundW p).eval M
  | .id, x, _, M, hx, _ => by simp [evalW, lenBoundW]; omega
  | .const w, _, _, M, _, _ => by simp [evalW, lenBoundW]
  | .append e₁ e₂, x, env, M, hx, henv => by
    have ih₁ := evalW_length_le_lenBoundW e₁ hx henv; have ih₂ := evalW_length_le_lenBoundW e₂ hx henv
    have hadd := PolyBound.eval_add_le (lenBoundW e₁) (lenBoundW e₂) M
    simp only [evalW, List.length_append, lenBoundW]; omega
  | .fst e, x, env, M, hx, henv => Nat.le_trans (fstWord_length_le _) (evalW_length_le_lenBoundW e hx henv)
  | .snd e, x, env, M, hx, henv => Nat.le_trans (sndWord_length_le _) (evalW_length_le_lenBoundW e hx henv)
  | .slice w s l, x, env, M, hx, henv => by
    have ih := evalW_length_le_lenBoundW w hx henv; simp only [evalW, List.length_take, List.length_drop, lenBoundW]
    omega
  | .unpad w, x, env, M, hx, henv => Nat.le_trans (decodePad_length_le _) (evalW_length_le_lenBoundW w hx henv)
  | .unaryExpr e, x, env, M, hx, henv => by simpa [evalW, lenBoundW] using e.eval_le_polyBound hx henv
  | .natBits W v, x, env, M, hx, henv => by simpa [evalW, lenBoundW] using W.eval_le_polyBound hx henv
  | .mulUnary a b, x, env, M, hx, henv => by
    have iha := evalW_length_le_lenBoundW a hx henv; have ihb := evalW_length_le_lenBoundW b hx henv
    simp only [evalW, List.length_replicate, lenBoundW, ← PolyBound.eval_mul_eq]; exact Nat.mul_le_mul iha ihb
  | .ite c t f, x, env, M, hx, henv => by
    simp only [evalW, lenBoundW]
    split
    · exact Nat.le_trans (evalW_length_le_lenBoundW t hx henv) (PolyBound.le_eval_maxB_left _ _ M)
    · exact Nat.le_trans (evalW_length_le_lenBoundW f hx henv) (PolyBound.le_eval_maxB_right _ _ M)
  | .comp f g, x, env, M, hx, henv => by
    have ihg := evalW_length_le_lenBoundW g hx henv
    have ihf := evalW_length_le_lenBoundW f (env := []) (M := (lenBoundW g).eval M)
      ihg (Nat.zero_le _)
    exact Nat.le_trans ihf (PolyBound.eval_comp_le (lenBoundW f) (lenBoundW g) M)
  | .flatMapFixed cnt wid body, x, env, M, hx, henv => by
    simp only [evalW, lenBoundW, ← PolyBound.eval_mul_eq]
    rw [list_flatMap_length_eq _ _ _ (fun _ => fixWidth_length _ _)]
    exact Nat.mul_le_mul (cnt.eval_le_polyBound hx henv) (wid.eval_le_polyBound hx henv)

private theorem polyAdd1_le {a b : PolyBound} {M va vb : ℕ} (ha : va ≤ a.eval M) (hb : vb ≤ b.eval M) :
    va + vb + 1 ≤ ((a.add b).add (PolyBound.const 1)).eval M := by
  have h1 := PolyBound.eval_add_le a b M; have h2 := PolyBound.eval_add_le (a.add b) (PolyBound.const 1) M
  simp only [PolyBound.eval_const] at h2; omega
private theorem polyAdd3_le {a b c d : PolyBound} {M va vb vc vd : ℕ}
    (ha : va ≤ a.eval M) (hb : vb ≤ b.eval M) (hc : vc ≤ c.eval M) (hd : vd ≤ d.eval M) :
    va + vb + vc + vd + 1 ≤ ((((a.add b).add c).add d).add (PolyBound.const 1)).eval M := by
  have h1 := PolyBound.eval_add_le a b M; have h2 := PolyBound.eval_add_le (a.add b) c M
  have h3 := PolyBound.eval_add_le ((a.add b).add c) d M
  have h4 := PolyBound.eval_add_le (((a.add b).add c).add d) (PolyBound.const 1) M
  simp only [PolyBound.eval_const] at h4; omega
private theorem polyAdd_const1_le {a : PolyBound} {M va : ℕ} (ha : va ≤ a.eval M) :
    va + 1 ≤ (a.add (PolyBound.const 1)).eval M := by
  have h1 := PolyBound.eval_add_le a (PolyBound.const 1) M; simp only [PolyBound.eval_const] at h1; omega

mutual
  /-- Syntactic polynomial step bound theorem for `WordProg`. -/
  theorem stepsW_le_timeBoundW : ∀ (p : WordProg) {x : Word} {env : List ℕ} {M : ℕ}, x.length ≤ M → maxEnv env ≤ M →
        stepsW p x env ≤ (timeBoundW p).eval M
    | .id, _, _, _, hx, _ => polyAdd_const1_le (by simp [PolyBound.eval_linear]; omega)
    | .const w, _, _, M, _, _ => by simp [stepsW, timeBoundW]
    | .append e₁ e₂, _, _, _, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW e₁ hx henv) (stepsW_le_timeBoundW e₂ hx henv)
    | .fst e, _, _, _, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW e hx henv) (evalW_length_le_lenBoundW e hx henv)
    | .snd e, _, _, _, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW e hx henv) (evalW_length_le_lenBoundW e hx henv)
    | .slice w s l, _, _, _, hx, henv =>
      polyAdd3_le (stepsW_le_timeBoundW w hx henv) (stepsW_le_timeBoundW s hx henv)
        (stepsW_le_timeBoundW l hx henv) (evalW_length_le_lenBoundW w hx henv)
    | .unpad w, _, _, _, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW w hx henv) (evalW_length_le_lenBoundW w hx henv)
    | .unaryExpr e, _, _, _, hx, henv => polyAdd_const1_le (e.eval_le_polyBound hx henv)
    | .natBits W _, _, _, _, hx, henv => polyAdd_const1_le (W.eval_le_polyBound hx henv)
    | .mulUnary a b, x, env, M, hx, henv => by
      have h1 := PolyBound.eval_add_le (timeBoundW a) (timeBoundW b) M
      have hprod : (evalW a x env).length * (evalW b x env).length ≤ ((lenBoundW a).mul (lenBoundW b)).eval M := by
        rw [← PolyBound.eval_mul_eq]
        exact Nat.mul_le_mul (evalW_length_le_lenBoundW a hx henv) (evalW_length_le_lenBoundW b hx henv)
      exact polyAdd1_le (Nat.le_trans (Nat.add_le_add (stepsW_le_timeBoundW a hx henv)
        (stepsW_le_timeBoundW b hx henv)) h1) hprod
    | .ite c t f, x, env, M, hx, henv => by
      have hbr : (if evalB c x env then stepsW t x env else stepsW f x env) ≤
          ((timeBoundW t).maxB (timeBoundW f)).eval M := by
        split
        · exact Nat.le_trans (stepsW_le_timeBoundW t hx henv) (PolyBound.le_eval_maxB_left _ _ M)
        · exact Nat.le_trans (stepsW_le_timeBoundW f hx henv) (PolyBound.le_eval_maxB_right _ _ M)
      exact polyAdd1_le (stepsB_le_timeBoundB c hx henv) hbr
    | .comp f g, x, env, M, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW g hx henv)
        (Nat.le_trans (stepsW_le_timeBoundW f (env := []) (M := (lenBoundW g).eval M)
          (evalW_length_le_lenBoundW g hx henv) (Nat.zero_le _))
          (PolyBound.eval_comp_le (timeBoundW f) (lenBoundW g) M))
    | .flatMapFixed cnt wid body, x, env, M, hx, henv => by
      simp only [stepsW, timeBoundW]; set mArg := cnt.polyBound.maxB PolyBound.linear
      set perIter := (((timeBoundW body).comp mArg).add wid.polyBound).add (PolyBound.const 1)
      have hMle := PolyBound.self_le_maxB_linear cnt.polyBound M
      have hcnt := cnt.eval_le_polyBound hx henv; have hwid := wid.eval_le_polyBound hx henv
      have hsum : ((List.range (cnt.eval x.length env)).map fun i =>
          stepsW body x (i :: env) + wid.eval x.length env + 1).sum ≤
          (cnt.eval x.length env) * perIter.eval M := by
        simpa using list_sum_map_le (List.range (cnt.eval x.length env))
          (fun i => stepsW body x (i :: env) + wid.eval x.length env + 1) (perIter.eval M)
          (fun i hi => by
            have hile : i ≤ mArg.eval M := Nat.le_trans (Nat.le_of_lt (List.mem_range.mp hi))
              (Nat.le_trans hcnt (PolyBound.le_eval_maxB_left _ _ M))
            simpa [perIter] using polyAdd1_le (Nat.le_trans (stepsW_le_timeBoundW body (env := i :: env)
              (M := mArg.eval M) (Nat.le_trans hx hMle) (max_le hile (Nat.le_trans henv hMle)))
              (PolyBound.eval_comp_le (timeBoundW body) mArg M)) hwid)
      have hmul : cnt.eval x.length env * perIter.eval M ≤ (cnt.polyBound.mul perIter).eval M := by
        rw [← PolyBound.eval_mul_eq]; exact Nat.mul_le_mul_right _ hcnt
      have hadd := PolyBound.eval_add_le (PolyBound.const 1) (cnt.polyBound.mul perIter) M
      simp only [PolyBound.eval_const] at hadd; omega

  /-- Syntactic polynomial step bound theorem for `BoolProg`. -/
  theorem stepsB_le_timeBoundB : ∀ (b : BoolProg) {x : Word} {env : List ℕ} {M : ℕ}, x.length ≤ M → maxEnv env ≤ M →
        stepsB b x env ≤ (timeBoundB b).eval M
    | .natCmp _, _, _, _, _, _ => by simp [stepsB, timeBoundB]
    | .not p, _, _, _, hx, henv => polyAdd_const1_le (stepsB_le_timeBoundB p hx henv)
    | .and p q, _, _, _, hx, henv =>
      polyAdd1_le (stepsB_le_timeBoundB p hx henv) (stepsB_le_timeBoundB q hx henv)
    | .eqWord u v, _, _, _, hx, henv =>
      polyAdd3_le (stepsW_le_timeBoundW u hx henv) (stepsW_le_timeBoundW v hx henv)
        (evalW_length_le_lenBoundW u hx henv) (evalW_length_le_lenBoundW v hx henv)
    | .leLen u v, _, _, _, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW u hx henv) (stepsW_le_timeBoundW v hx henv)
    | .bitAtBin w idx, _, _, _, hx, henv =>
      polyAdd3_le (stepsW_le_timeBoundW w hx henv) (stepsW_le_timeBoundW idx hx henv)
        (evalW_length_le_lenBoundW w hx henv) (evalW_length_le_lenBoundW idx hx henv)
    | .isPair w, _, _, _, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW w hx henv) (evalW_length_le_lenBoundW w hx henv)
    | .comp b g, _, _, M, hx, henv =>
      polyAdd1_le (stepsW_le_timeBoundW g hx henv)
        (Nat.le_trans (stepsB_le_timeBoundB b (env := []) (M := (lenBoundW g).eval M)
          (evalW_length_le_lenBoundW g hx henv) (Nat.zero_le _))
          (PolyBound.eval_comp_le (timeBoundB b) (lenBoundW g) M))
    | .forAllIdx bnd body, x, env, M, hx, henv => by
      simp only [stepsB, timeBoundB]; set mArg := bnd.polyBound.maxB PolyBound.linear
      set perIter := ((timeBoundB body).comp mArg).add (PolyBound.const 1)
      have hMle := PolyBound.self_le_maxB_linear bnd.polyBound M
      have hbnd := bnd.eval_le_polyBound hx henv
      have hsum : ((List.range (bnd.eval x.length env)).map fun i =>
          stepsB body x (i :: env) + 1).sum ≤ (bnd.eval x.length env) * perIter.eval M := by
        simpa using list_sum_map_le (List.range (bnd.eval x.length env))
          (fun i => stepsB body x (i :: env) + 1) (perIter.eval M)
          (fun i hi => by
            have hile : i ≤ mArg.eval M := Nat.le_trans (Nat.le_of_lt (List.mem_range.mp hi))
              (Nat.le_trans hbnd (PolyBound.le_eval_maxB_left _ _ M))
            simpa [perIter] using polyAdd_const1_le (Nat.le_trans (stepsB_le_timeBoundB body (env := i :: env)
              (M := mArg.eval M) (Nat.le_trans hx hMle) (max_le hile (Nat.le_trans henv hMle)))
              (PolyBound.eval_comp_le (timeBoundB body) mArg M)))
      have hmul : bnd.eval x.length env * perIter.eval M ≤ (bnd.polyBound.mul perIter).eval M := by
        rw [← PolyBound.eval_mul_eq]; exact Nat.mul_le_mul_right _ hbnd
      have hadd := PolyBound.eval_add_le (PolyBound.const 1) (bnd.polyBound.mul perIter) M
      simp only [PolyBound.eval_const] at hadd; omega
end

/-! ## Section 4: `PolyTimeMachine`, `PolyTimeTransducer`, `InP`, `≤_m^p`, and Diagonalization -/
/-- A concrete clocked polynomial-time decider (`Word → Bool`) with syntactic step clock. -/
structure PolyTimeMachine where
  /- Concrete uniform finite-syntax Boolean program. -/
  prog : BoolProg
  deriving DecidableEq
/-- Executes a `PolyTimeMachine` on input `x`. -/
def PolyTimeMachine.run (M : PolyTimeMachine) (x : Word) : Bool := evalB M.prog x []
/-- Polynomial clock bound of a `PolyTimeMachine`. -/
def PolyTimeMachine.clock (M : PolyTimeMachine) : PolyBound := timeBoundB M.prog
/-- Concrete step count of `M` on `x`. -/
def PolyTimeMachine.steps (M : PolyTimeMachine) (x : Word) : ℕ := stepsB M.prog x []
/-- Every `PolyTimeMachine` halts within its syntactic polynomial clock. -/
theorem PolyTimeMachine.steps_le_clock (M : PolyTimeMachine) (x : Word) : M.steps x ≤ M.clock.eval x.length :=
  stepsB_le_timeBoundB M.prog (Nat.le_refl _) (Nat.zero_le _)
/-- A concrete clocked polynomial-time transducer (`Word → Word`) with syntactic step and output-length bounds. -/
structure PolyTimeTransducer where
  /- Concrete uniform finite-syntax word program. -/
  prog : WordProg
  deriving DecidableEq
/-- Executes a `PolyTimeTransducer` on input `x`. -/
def PolyTimeTransducer.run (T : PolyTimeTransducer) (x : Word) : Word := evalW T.prog x []
/-- Polynomial clock bound of a `PolyTimeTransducer`. -/
def PolyTimeTransducer.clock (T : PolyTimeTransducer) : PolyBound := timeBoundW T.prog
/-- Polynomial output-length bound of a `PolyTimeTransducer`. -/
def PolyTimeTransducer.outBound (T : PolyTimeTransducer) : PolyBound := lenBoundW T.prog
/-- Concrete step count of `T` on `x`. -/
def PolyTimeTransducer.steps (T : PolyTimeTransducer) (x : Word) : ℕ := stepsW T.prog x []
/-- Every `PolyTimeTransducer` halts within its syntactic polynomial clock. -/
theorem PolyTimeTransducer.steps_le_clock (T : PolyTimeTransducer) (x : Word) : T.steps x ≤ T.clock.eval x.length :=
  stepsW_le_timeBoundW T.prog (Nat.le_refl _) (Nat.zero_le _)
/-- Every `PolyTimeTransducer` obeys its syntactic polynomial output-length bound. -/
theorem PolyTimeTransducer.length_le_outBound (T : PolyTimeTransducer) (x : Word) :
    (T.run x).length ≤ T.outBound.eval x.length :=
  evalW_length_le_lenBoundW T.prog (Nat.le_refl _) (Nat.zero_le _)
/-- Deterministic polynomial time (`P`): languages decided by a concrete uniform `PolyTimeMachine`. -/
def InP (L : Lang) : Prop := ∃ M : PolyTimeMachine, ∀ x : Word, M.run x = L x
/-- Polynomial-time many-one reducibility (`L₁ ≤_m^p L₂`): there exists a concrete
`PolyTimeTransducer` mapping `L₁` into `L₂`. -/
def PolyTimeReducible (L₁ L₂ : Lang) : Prop := ∃ T : PolyTimeTransducer, ∀ x : Word, L₁ x = L₂ (T.run x)
/-- Reflexivity of `≤_m^p`. -/
theorem polyTimeReducible_refl (L : Lang) : PolyTimeReducible L L := ⟨⟨.id⟩, fun _ => rfl⟩
/-- Transitivity of `≤_m^p`. -/
theorem polyTimeReducible_trans {L₁ L₂ L₃ : Lang} (h₁₂ : PolyTimeReducible L₁ L₂) (h₂₃ : PolyTimeReducible L₂ L₃) :
    PolyTimeReducible L₁ L₃ := by
  rcases h₁₂ with ⟨T₁, h₁⟩
  rcases h₂₃ with ⟨T₂, h₂⟩
  refine ⟨⟨.comp T₂.prog T₁.prog⟩, fun x => ?_⟩
  rw [h₁ x, h₂ (T₁.run x)]; rfl
/-- `InP` is closed downward under `≤_m^p`. -/
theorem inP_of_reducible {L₁ L₂ : Lang} (hred : PolyTimeReducible L₁ L₂) (h₂ : InP L₂) : InP L₁ := by
  rcases hred with ⟨T, hT⟩
  rcases h₂ with ⟨M, hM⟩
  refine ⟨⟨.comp M.prog T.prog⟩, fun x => ?_⟩
  change M.run (T.run x) = L₁ x; rw [hM (T.run x), ← hT x]
/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (h : InP L) : InP (complLang L) := by
  rcases h with ⟨M, hM⟩
  exact ⟨⟨.not M.prog⟩, fun x => by
    change (!(M.run x)) = !(L x)
    rw [hM x]⟩
/-- `InP` is closed under intersection (`∧`). -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (andLang L₁ L₂) := by
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  exact ⟨⟨.and M₁.prog M₂.prog⟩, fun x => by
    change (M₁.run x && M₂.run x) = (L₁ x && L₂ x)
    rw [hM₁ x, hM₂ x]⟩
/-- `InP` is closed under union (`∨`). -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (orLang L₁ L₂) := by
  rcases h₁ with ⟨M₁, hM₁⟩
  rcases h₂ with ⟨M₂, hM₂⟩
  exact ⟨⟨.or M₁.prog M₂.prog⟩, fun x => by
    simp only [PolyTimeMachine.run, orLang, evalB_or]
    exact congrArg₂ (· || ·) (hM₁ x) (hM₂ x)⟩
/-- Constant languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) := ⟨⟨.const b⟩, fun _ => rfl⟩

/-! ### Genuine Uniformity: Computable Enumeration and `diagLang ∉ InP` -/
/-- Standard Cantor-style bijective pairing `ℕ × ℕ → ℕ` via `Nat.pair` / `Nat.unpair`. -/
private def tagPair (t payload : ℕ) : ℕ := Nat.pair t payload
/-- Encodes a `PolyNatExpr` into `ℕ` injectively. -/
def encodePolyNatExpr : PolyNatExpr → ℕ
  | .const c => tagPair 0 c
  | .inputLen => tagPair 1 0
  | .loopVar i => tagPair 2 i
  | .add a b => tagPair 3 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .mul a b => tagPair 4 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .sub a b => tagPair 5 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .div a b => tagPair 6 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .mod a b => tagPair 7 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .bitLen a => tagPair 8 (encodePolyNatExpr a)
/-- Encodes a `PolyNatBool` into `ℕ` injectively. -/
def encodePolyNatBool : PolyNatBool → ℕ
  | .const b => tagPair 0 (if b then 1 else 0)
  | .lt a b => tagPair 1 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .eq a b => tagPair 2 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .testBit a b => tagPair 3 (Nat.pair (encodePolyNatExpr a) (encodePolyNatExpr b))
  | .not p => tagPair 4 (encodePolyNatBool p)
  | .and p q => tagPair 5 (Nat.pair (encodePolyNatBool p) (encodePolyNatBool q))
  | .or p q => tagPair 6 (Nat.pair (encodePolyNatBool p) (encodePolyNatBool q))

mutual
  /-- Encodes a `WordProg` into `ℕ` injectively. -/
  def encodeWordProg : WordProg → ℕ
    | .id => tagPair 0 0
    | .const w => tagPair 1 (wordToNat w)
    | .append a b => tagPair 2 (Nat.pair (encodeWordProg a) (encodeWordProg b))
    | .fst e => tagPair 3 (encodeWordProg e)
    | .snd e => tagPair 4 (encodeWordProg e)
    | .slice w s l => tagPair 5 (Nat.pair (encodeWordProg w) (Nat.pair (encodeWordProg s) (encodeWordProg l)))
    | .unpad w => tagPair 6 (encodeWordProg w)
    | .unaryExpr e => tagPair 7 (encodePolyNatExpr e)
    | .natBits W v => tagPair 8 (Nat.pair (encodePolyNatExpr W) (encodePolyNatExpr v))
    | .mulUnary a b => tagPair 9 (Nat.pair (encodeWordProg a) (encodeWordProg b))
    | .ite c t f => tagPair 10 (Nat.pair (encodeBoolProg c) (Nat.pair (encodeWordProg t) (encodeWordProg f)))
    | .comp f g => tagPair 11 (Nat.pair (encodeWordProg f) (encodeWordProg g))
    | .flatMapFixed c w b =>
      tagPair 12 (Nat.pair (encodePolyNatExpr c) (Nat.pair (encodePolyNatExpr w) (encodeWordProg b)))

  /-- Encodes a `BoolProg` into `ℕ` injectively. -/
  def encodeBoolProg : BoolProg → ℕ
    | .natCmp p => tagPair 0 (encodePolyNatBool p)
    | .not p => tagPair 1 (encodeBoolProg p)
    | .and p q => tagPair 2 (Nat.pair (encodeBoolProg p) (encodeBoolProg q))
    | .eqWord u v => tagPair 3 (Nat.pair (encodeWordProg u) (encodeWordProg v))
    | .leLen u v => tagPair 4 (Nat.pair (encodeWordProg u) (encodeWordProg v))
    | .bitAtBin w i => tagPair 5 (Nat.pair (encodeWordProg w) (encodeWordProg i))
    | .isPair w => tagPair 6 (encodeWordProg w)
    | .comp b g => tagPair 7 (Nat.pair (encodeBoolProg b) (encodeWordProg g))
    | .forAllIdx b p => tagPair 8 (Nat.pair (encodePolyNatExpr b) (encodeBoolProg p))
end
private theorem tagPair_inj {t₁ t₂ p₁ p₂ : ℕ} (h : tagPair t₁ p₁ = tagPair t₂ p₂) : t₁ = t₂ ∧ p₁ = p₂ := by
  simpa [tagPair, Nat.unpair_pair] using congrArg Nat.unpair h
private theorem natPair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : Nat.pair a₁ b₁ = Nat.pair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  simpa [Nat.unpair_pair] using congrArg Nat.unpair h
/-- `encodePolyNatExpr` is injective. -/
theorem encodePolyNatExpr_inj : Function.Injective encodePolyNatExpr := by
  intro a b h; cases a <;> cases b <;> have ⟨ht, hp⟩ := tagPair_inj h <;> try contradiction
  all_goals first | rfl | (subst hp; rfl) | (rw [encodePolyNatExpr_inj hp]) |
    (obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatExpr_inj h1, encodePolyNatExpr_inj h2])
/-- `encodePolyNatBool` is injective. -/
theorem encodePolyNatBool_inj : Function.Injective encodePolyNatBool := by
  intro a b h; cases a <;> cases b <;> have ⟨ht, hp⟩ := tagPair_inj h <;> try contradiction
  · rename_i x y; cases x <;> cases y <;> simp at hp ⊢
  · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatExpr_inj h1, encodePolyNatExpr_inj h2]
  · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatExpr_inj h1, encodePolyNatExpr_inj h2]
  · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatExpr_inj h1, encodePolyNatExpr_inj h2]
  · rw [encodePolyNatBool_inj hp]
  · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatBool_inj h1, encodePolyNatBool_inj h2]
  · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatBool_inj h1, encodePolyNatBool_inj h2]

mutual
  /-- `encodeWordProg` is injective. -/
  theorem encodeWordProg_inj : ∀ {a b : WordProg}, encodeWordProg a = encodeWordProg b → a = b := by
    intro a b h; cases a <;> cases b <;> have ⟨ht, hp⟩ := tagPair_inj h <;> try contradiction
    · rfl
    · simpa [natToWord_wordToNat] using congrArg natToWord hp
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeWordProg_inj h1, encodeWordProg_inj h2]
    · rw [encodeWordProg_inj hp]
    · rw [encodeWordProg_inj hp]
    · obtain ⟨h1, h23⟩ := natPair_inj hp; obtain ⟨h2, h3⟩ := natPair_inj h23
      rw [encodeWordProg_inj h1, encodeWordProg_inj h2, encodeWordProg_inj h3]
    · rw [encodeWordProg_inj hp]
    · rw [encodePolyNatExpr_inj hp]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatExpr_inj h1, encodePolyNatExpr_inj h2]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeWordProg_inj h1, encodeWordProg_inj h2]
    · obtain ⟨h1, h23⟩ := natPair_inj hp; obtain ⟨h2, h3⟩ := natPair_inj h23
      rw [encodeBoolProg_inj h1, encodeWordProg_inj h2, encodeWordProg_inj h3]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeWordProg_inj h1, encodeWordProg_inj h2]
    · obtain ⟨h1, h23⟩ := natPair_inj hp; obtain ⟨h2, h3⟩ := natPair_inj h23
      rw [encodePolyNatExpr_inj h1, encodePolyNatExpr_inj h2, encodeWordProg_inj h3]

  /-- `encodeBoolProg` is injective. -/
  theorem encodeBoolProg_inj : ∀ {a b : BoolProg}, encodeBoolProg a = encodeBoolProg b → a = b := by
    intro a b h; cases a <;> cases b <;> have ⟨ht, hp⟩ := tagPair_inj h <;> try contradiction
    · rw [encodePolyNatBool_inj hp]
    · rw [encodeBoolProg_inj hp]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeBoolProg_inj h1, encodeBoolProg_inj h2]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeWordProg_inj h1, encodeWordProg_inj h2]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeWordProg_inj h1, encodeWordProg_inj h2]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeWordProg_inj h1, encodeWordProg_inj h2]
    · rw [encodeWordProg_inj hp]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodeBoolProg_inj h1, encodeWordProg_inj h2]
    · obtain ⟨h1, h2⟩ := natPair_inj hp; rw [encodePolyNatExpr_inj h1, encodeBoolProg_inj h2]
end
/-- Classical diagonal language flipping every `PolyTimeMachine` on its own Gödel word. -/
noncomputable def diagLang (x : Word) : Bool := open Classical in
  if h : ∃ P : BoolProg, encodeBoolProg P = wordToNat x then
    !(evalB (Classical.choose h) x [])
  else false
/-- **Genuine Uniformity / Non-Triviality of `InP`:** `diagLang` is provably outside `InP`,
ruling out vacuous encodings where every language lies in `InP`. -/
theorem diagLang_not_inP : ¬ InP diagLang := by
  rintro ⟨⟨P⟩, hP⟩; let x := natToWord (encodeBoolProg P)
  have hx : ∃ Q : BoolProg, encodeBoolProg Q = wordToNat x :=
    ⟨P, by simp [x, wordToNat_natToWord]⟩
  have hQ : Classical.choose hx = P := by
    apply encodeBoolProg_inj; have hc := Classical.choose_spec hx; rw [hc, wordToNat_natToWord]
  have h1 := hP x
  have h2 : diagLang x = !(evalB P x []) := by unfold diagLang; simp only [hx, ↓reduceDIte, hQ]
  rw [PolyTimeMachine.run, h2] at h1
  cases hb : evalB P x [] <;> simp [hb] at h1

/-! ## Section 5: Alternating Polynomial-Length Bounded-Quantifier Hierarchy -/
/-- Decidable bounded existential quantification over all words of length `≤ m`. -/
def wordsUpTo : ℕ → List Word
  | 0 => [[]]
  | m + 1 =>
    let prev := wordsUpTo m
    prev ++ prev.map (false :: ·) ++ prev.map (true :: ·)
/-- `w ∈ wordsUpTo m ↔ w.length ≤ m`. -/
theorem mem_wordsUpTo_iff (m : ℕ) : ∀ w : Word, w ∈ wordsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero =>
    intro w
    cases w <;> simp [wordsUpTo]
  | succ m ih =>
    intro w
    cases w with
    | nil => simp [wordsUpTo, ih]
    | cons b bs =>
      simp only [wordsUpTo, List.mem_append, List.mem_map, List.length_cons, ih]
      cases b
      · constructor
        · rintro ((h | ⟨u, hu, hEq⟩) | ⟨u, _, hEq⟩)
          · omega
          · injection hEq with _ htl; subst htl; omega
          · cases hEq
        · intro h
          left; right; exact ⟨bs, by omega, rfl⟩
      · constructor
        · rintro ((h | ⟨u, _, hEq⟩) | ⟨u, hu, hEq⟩)
          · omega
          · cases hEq
          · injection hEq with _ htl; subst htl; omega
        · intro h
          right; exact ⟨bs, by omega, rfl⟩
/-- Alternating polynomial-length bounded-quantifier hierarchy (`Σ_k^P` / `Π_k^P`).
`InQuantLevel k true L` is `Σ_k^P` and `InQuantLevel k false L` is `Π_k^P`. -/
def InQuantLevel : ℕ → Bool → Lang → Prop
  | 0, _, L => InP L
  | k + 1, true, L =>
    ∃ (p : PolyBound) (R : Lang), InQuantLevel k false R ∧
      ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true
  | k + 1, false, L =>
    ∃ (p : PolyBound) (R : Lang), InQuantLevel k true R ∧
      ∀ x : Word, L x = true ↔ ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true
/-- `Σ_k^P` defined via `k` alternating polynomial-length bounded quantifiers starting with `∃`. -/
def InQuantSigma (k : ℕ) (L : Lang) : Prop := InQuantLevel k true L
/-- `Π_k^P` defined via `k` alternating polynomial-length bounded quantifiers starting with `∀`. -/
def InQuantPi (k : ℕ) (L : Lang) : Prop := InQuantLevel k false L
/-- Base level `k = 0`: `Σ_0^P = P`. -/
theorem inQuantSigma_zero_iff (L : Lang) : InQuantSigma 0 L ↔ InP L := Iff.rfl
/-- Base level `k = 0`: `Π_0^P = P`. -/
theorem inQuantPi_zero_iff (L : Lang) : InQuantPi 0 L ↔ InP L := Iff.rfl
/-- Inductive step for `Σ_{k+1}^P`. -/
theorem inQuantSigma_succ_iff (k : ℕ) (L : Lang) : InQuantSigma (k + 1) L ↔
      ∃ (p : PolyBound) (R : Lang), InQuantPi k R ∧ ∀ x : Word, L x = true ↔
          ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true := Iff.rfl
/-- Inductive step for `Π_{k+1}^P`. -/
theorem inQuantPi_succ_iff (k : ℕ) (L : Lang) : InQuantPi (k + 1) L ↔ ∃ (p : PolyBound) (R : Lang), InQuantSigma k R ∧
        ∀ x : Word, L x = true ↔ ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true := Iff.rfl
/-- Explicit flat `k`-block alternating bounded-quantifier predicate over `x` and `k` witness
blocks `(y_1, ..., y_k)`, each bounded by a polynomial `bounds i` in `|x|`, packed by iterated
`pairWord` into the inner relation `R`. -/
def evalAltQuantAux (baseLen : ℕ) : (k : ℕ) → Bool → (Fin k → PolyBound) → Lang → Word → Prop
  | 0, _, _, R, acc => R acc = true
  | k + 1, true, bs, R, acc =>
    ∃ y : Word, y.length ≤ (bs 0).eval baseLen ∧
      evalAltQuantAux baseLen k false (fun i => bs i.succ) R (pairWord acc y)
  | k + 1, false, bs, R, acc =>
    ∀ y : Word, y.length ≤ (bs 0).eval baseLen →
      evalAltQuantAux baseLen k true (fun i => bs i.succ) R (pairWord acc y)
/-- Explicit flat `k`-block alternating predicate on input `x`. -/
def evalAltQuant (k : ℕ) (startEx : Bool) (bounds : Fin k → PolyBound) (R : Lang) (x : Word) : Prop :=
  evalAltQuantAux x.length k startEx bounds R x
/-- Executable Boolean evaluator corresponding to `evalAltQuantAux`. -/
def evalAltQuantBoolAux (baseLen : ℕ) : (k : ℕ) → Bool → (Fin k → PolyBound) → Lang → Word → Bool
  | 0, _, _, R, acc => R acc
  | k + 1, true, bs, R, acc =>
    (wordsUpTo ((bs 0).eval baseLen)).any fun y =>
      evalAltQuantBoolAux baseLen k false (fun i => bs i.succ) R (pairWord acc y)
  | k + 1, false, bs, R, acc =>
    (wordsUpTo ((bs 0).eval baseLen)).all fun y =>
      evalAltQuantBoolAux baseLen k true (fun i => bs i.succ) R (pairWord acc y)
/-- Exact equivalence between executable `evalAltQuantBoolAux` and `evalAltQuantAux`. -/
theorem evalAltQuantBoolAux_eq_true_iff (baseLen : ℕ) :
    ∀ (k : ℕ) (ex : Bool) (bs : Fin k → PolyBound) (R : Lang) (acc : Word),
      evalAltQuantBoolAux baseLen k ex bs R acc = true ↔ evalAltQuantAux baseLen k ex bs R acc
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, true, bs, R, acc => by
    simp only [evalAltQuantBoolAux, evalAltQuantAux, List.any_eq_true, mem_wordsUpTo_iff]
    exact exists_congr fun y => and_congr_right fun _ =>
      evalAltQuantBoolAux_eq_true_iff baseLen k false (fun i => bs i.succ) R (pairWord acc y)
  | k + 1, false, bs, R, acc => by
    simp only [evalAltQuantBoolAux, evalAltQuantAux, List.all_eq_true, mem_wordsUpTo_iff]
    exact forall_congr' fun y => imp_congr_right fun _ =>
      evalAltQuantBoolAux_eq_true_iff baseLen k true (fun i => bs i.succ) R (pairWord acc y)

/-! ## Section 6: Hierarchy Structural Laws -/
/-- Helper: `InQuantLevel` is closed under extensional equality of languages. -/
theorem inQuantLevel_congr {k : ℕ} {ex : Bool} {L₁ L₂ : Lang}
    (heq : ∀ x, L₁ x = L₂ x) (h : InQuantLevel k ex L₁) : InQuantLevel k ex L₂ := by
  have hfun : L₁ = L₂ := funext heq
  subst hfun; exact h
/-- **Complementation Duality:** `L ∈ InQuantLevel k ex ↔ Lᶜ ∈ InQuantLevel k (!ex)`. -/
theorem inQuantLevel_compl : ∀ (k : ℕ) (ex : Bool) (L : Lang),
      InQuantLevel k ex L → InQuantLevel k (!ex) (complLang L)
  | 0, ex, L, h => by
    cases ex <;> exact inP_compl h
  | k + 1, true, L, ⟨p, R, hR, hiff⟩ => by
    refine ⟨p, complLang R, ?_, fun x => ?_⟩
    · simpa using inQuantLevel_compl k false R hR
    · simp only [complLang, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hiff, not_exists, not_and]
  | k + 1, false, L, ⟨p, R, hR, hiff⟩ => by
    refine ⟨p, complLang R, ?_, fun x => ?_⟩
    · simpa using inQuantLevel_compl k true R hR
    · simp only [complLang, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hiff]
      constructor
      · intro h
        by_contra hne
        push Not at hne
        exact h hne
      · rintro ⟨y, hy, hny⟩ hall; exact hny (hall y hy)
/-- **Complementation Duality (`Σ_k^P ↔ Π_k^P`):** `L ∈ Σ_k^P ↔ Lᶜ ∈ Π_k^P`. -/
theorem inQuantSigma_iff_compl_inQuantPi (k : ℕ) (L : Lang) : InQuantSigma k L ↔ InQuantPi k (complLang L) := by
  constructor
  · exact inQuantLevel_compl k true L
  · intro h; simpa [InQuantSigma, complLang_complLang] using inQuantLevel_compl k false (complLang L) h
/-- **Complementation Duality (`Π_k^P ↔ Σ_k^P`):** `L ∈ Π_k^P ↔ Lᶜ ∈ Σ_k^P`. -/
theorem inQuantPi_iff_compl_inQuantSigma (k : ℕ) (L : Lang) : InQuantPi k L ↔ InQuantSigma k (complLang L) := by
  constructor
  · exact inQuantLevel_compl k false L
  · intro h; simpa [InQuantPi, complLang_complLang] using inQuantLevel_compl k true (complLang L) h
/-- Converts a `PolyBound` into a `PolyNatExpr` in `inputLen`. -/
def polyBoundExprAux (e : PolyNatExpr) : ℕ → PolyNatExpr
  | 0 => .const 1
  | d + 1 => .mul e (polyBoundExprAux e d)
private theorem eval_polyBoundExprAux (e : PolyNatExpr) (d n : ℕ) (env : List ℕ) :
    (polyBoundExprAux e d).eval n env = (e.eval n env) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [polyBoundExprAux, PolyNatExpr.eval, ih, pow_succ']
/-- `PolyNatExpr` computing `p.eval (e.eval n env)`. -/
def polyBoundExpr (p : PolyBound) (e : PolyNatExpr) : PolyNatExpr :=
  .mul (.const p.coeff) (polyBoundExprAux (.add e (.const 1)) p.deg)
/-- `polyBoundExpr p e` evaluates to `p.eval (e.eval n env)`. -/
@[simp] theorem eval_polyBoundExpr (p : PolyBound) (e : PolyNatExpr) (n : ℕ) (env : List ℕ) :
    (polyBoundExpr p e).eval n env = p.eval (e.eval n env) := by
  simp [polyBoundExpr, PolyNatExpr.eval, eval_polyBoundExprAux, PolyBound.eval]
/-- `WordProg` computing `List.replicate (p.eval |v x|) true`. -/
def polyBoundUnaryProg (p : PolyBound) (v : WordProg) : WordProg := .comp (.unaryExpr (polyBoundExpr p .inputLen)) v
/-- Length of `polyBoundUnaryProg p v` equals `p.eval |evalW v x env|`. -/
@[simp] theorem evalW_polyBoundUnaryProg_length (p : PolyBound) (v : WordProg) (x : Word) (env : List ℕ) :
    (evalW (polyBoundUnaryProg p v) x env).length = p.eval (evalW v x env).length := by
  simp [polyBoundUnaryProg, evalW, PolyNatExpr.eval]
/-- Every language in `InP` belongs to every level `Σ_k^P` and `Π_k^P`. -/
theorem inP_subset_inQuantLevel : ∀ (k : ℕ) (ex : Bool) {L : Lang}, InP L → InQuantLevel k ex L
  | 0, ex, _, h => by cases ex <;> exact h
  | k + 1, true, L, h => by
    let R : Lang := fun w => L (fstWord w)
    have hR : InP R := inP_of_reducible ⟨⟨.fst .id⟩, fun _ => rfl⟩ h
    refine ⟨PolyBound.const 0, R, inP_subset_inQuantLevel k false hR, fun x => ?_⟩
    constructor
    · intro hx; exact ⟨[], by simp, by simpa [R] using hx⟩
    · rintro ⟨y, _, hy⟩; simpa [R] using hy
  | k + 1, false, L, h => by
    let R : Lang := fun w => L (fstWord w)
    have hR : InP R := inP_of_reducible ⟨⟨.fst .id⟩, fun _ => rfl⟩ h
    refine ⟨PolyBound.const 0, R, inP_subset_inQuantLevel k true hR, fun x => ?_⟩
    constructor
    · intro hx y _; simpa [R] using hx
    · intro hy; simpa [R] using hy [] (by simp)
/-- Combined `≤_m^p`-downward closure and Boolean (`∧`, `∨`) closure at every hierarchy level `k`,
proved simultaneously by induction on `k`. -/
private theorem inQuantLevel_closures : ∀ k : ℕ, (∀ (ex : Bool) {L₁ L₂ : Lang},
        PolyTimeReducible L₁ L₂ → InQuantLevel k ex L₂ → InQuantLevel k ex L₁) ∧
      (∀ (ex : Bool) {L₁ L₂ : Lang},
        InQuantLevel k ex L₁ → InQuantLevel k ex L₂ → InQuantLevel k ex (andLang L₁ L₂)) ∧
      (∀ (ex : Bool) {L₁ L₂ : Lang}, InQuantLevel k ex L₁ → InQuantLevel k ex L₂ → InQuantLevel k ex (orLang L₁ L₂))
  | 0 =>
    ⟨fun ex _ _ hred h₂ => by cases ex <;> exact inP_of_reducible hred h₂,
     fun ex _ _ h₁ h₂ => by cases ex <;> exact inP_and h₁ h₂,
     fun ex _ _ h₁ h₂ => by cases ex <;> exact inP_or h₁ h₂⟩
  | k + 1 => by
    obtain ⟨hred_k, hand_k, hor_k⟩ := inQuantLevel_closures k
    have hred_true : ∀ {L₁ L₂ : Lang},
        PolyTimeReducible L₁ L₂ → InQuantLevel (k + 1) true L₂ → InQuantLevel (k + 1) true L₁ := by
      intro L₁ L₂ ⟨T, hT⟩ ⟨p, R, hR, hiff⟩
      let G : Lang := fun w => decide ((sndWord w).length ≤ p.eval (T.run (fstWord w)).length)
      let R₁ : Lang := fun w => R (pairWord (T.run (fstWord w)) (sndWord w))
      have hG : InP G := ⟨⟨.leLen (.snd .id) (polyBoundUnaryProg p (.comp T.prog (.fst .id)))⟩, fun w => by
        simp [G, PolyTimeMachine.run, PolyTimeTransducer.run, evalB, evalW]; rfl⟩
      have hR₁ : InQuantLevel k false R₁ := hred_k false ⟨⟨.pair (.comp T.prog (.fst .id)) (.snd .id)⟩,
        fun w => by simp [R₁, PolyTimeTransducer.run, evalW]⟩ hR
      refine ⟨p.comp T.outBound, andLang G R₁, hand_k false (inP_subset_inQuantLevel k false hG) hR₁, fun x => ?_⟩
      rw [hT x, hiff (T.run x)]
      refine ⟨fun ⟨y, hy, hRy⟩ => ⟨y, Nat.le_trans hy (Nat.le_trans (p.eval_mono (T.length_le_outBound x))
          (PolyBound.eval_comp_le p T.outBound x.length)), by simp [andLang, G, R₁, hy, hRy]⟩,
        fun ⟨y, _, hGR⟩ => by
          simp only [andLang, Bool.and_eq_true, G, R₁, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq] at hGR
          exact ⟨y, hGR.1, hGR.2⟩⟩
    have hand_true : ∀ {L₁ L₂ : Lang},
        InQuantLevel (k + 1) true L₁ → InQuantLevel (k + 1) true L₂ → InQuantLevel (k + 1) true (andLang L₁ L₂) := by
      intro L₁ L₂ ⟨p₁, R₁, hR₁, hiff₁⟩ ⟨p₂, R₂, hR₂, hiff₂⟩
      let p : PolyBound := (((PolyBound.const 2).mul p₁).add (PolyBound.const 1)).add p₂
      let G : Lang := fun w => (unpairWord (sndWord w)).isSome &&
        decide ((fstWord (sndWord w)).length ≤ p₁.eval (fstWord w).length) &&
        decide ((sndWord (sndWord w)).length ≤ p₂.eval (fstWord w).length)
      have hG : InP G := ⟨⟨.and (.and (.isPair (.snd .id)) (.leLen (.fst (.snd .id)) (polyBoundUnaryProg p₁ (.fst
        .id))))
        (.leLen (.snd (.snd .id)) (polyBoundUnaryProg p₂ (.fst .id)))⟩,
        fun w => by simp [G, PolyTimeMachine.run, evalB, evalW]⟩
      let R₁' : Lang := fun w => R₁ (pairWord (fstWord w) (fstWord (sndWord w)))
      let R₂' : Lang := fun w => R₂ (pairWord (fstWord w) (sndWord (sndWord w)))
      have hR₁' : InQuantLevel k false R₁' :=
        hred_k false ⟨⟨.pair (.fst .id) (.fst (.snd .id))⟩, fun w => by simp [R₁', PolyTimeTransducer.run, evalW]⟩ hR₁
      have hR₂' : InQuantLevel k false R₂' :=
        hred_k false ⟨⟨.pair (.fst .id) (.snd (.snd .id))⟩, fun w => by simp [R₂', PolyTimeTransducer.run, evalW]⟩ hR₂
      refine ⟨p, andLang G (andLang R₁' R₂'),
        hand_k false (inP_subset_inQuantLevel k false hG) (hand_k false hR₁' hR₂'), fun x => ?_⟩
      simp only [andLang, Bool.and_eq_true, hiff₁ x, hiff₂ x]
      refine ⟨fun ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩ => ⟨pairWord y₁ y₂, ?_, by simp [G, R₁', R₂', hy₁, hy₂, h1, h2]⟩,
        fun ⟨y, _, hy⟩ => by
          simp only [G, R₁', R₂', Bool.and_eq_true, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq] at hy
          exact ⟨⟨fstWord y, hy.1.1.2, hy.2.1⟩, ⟨sndWord y, hy.1.2, hy.2.2⟩⟩⟩
      rw [pairWord_length]; have hm := PolyBound.eval_mul_eq (PolyBound.const 2) p₁ x.length
      have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul p₁) (PolyBound.const 1) x.length
      have ha2 := PolyBound.eval_add_le (((PolyBound.const 2).mul p₁).add (PolyBound.const 1)) p₂ x.length
      simp only [p, PolyBound.eval_const] at hm ha1 ha2 ⊢; omega
    have hor_true : ∀ {L₁ L₂ : Lang},
        InQuantLevel (k + 1) true L₁ → InQuantLevel (k + 1) true L₂ → InQuantLevel (k + 1) true (orLang L₁ L₂) := by
      intro L₁ L₂ ⟨p₁, R₁, hR₁, hiff₁⟩ ⟨p₂, R₂, hR₂, hiff₂⟩
      let G₁ : Lang := fun w => decide ((sndWord w).length ≤ p₁.eval (fstWord w).length)
      let G₂ : Lang := fun w => decide ((sndWord w).length ≤ p₂.eval (fstWord w).length)
      have hG₁ : InP G₁ := ⟨⟨.leLen (.snd .id) (polyBoundUnaryProg p₁ (.fst .id))⟩,
        fun w => by simp [G₁, PolyTimeMachine.run, evalB, evalW]⟩
      have hG₂ : InP G₂ := ⟨⟨.leLen (.snd .id) (polyBoundUnaryProg p₂ (.fst .id))⟩,
        fun w => by simp [G₂, PolyTimeMachine.run, evalB, evalW]⟩
      refine ⟨p₁.maxB p₂, orLang (andLang G₁ R₁) (andLang G₂ R₂),
        hor_k false (hand_k false (inP_subset_inQuantLevel k false hG₁) hR₁)
          (hand_k false (inP_subset_inQuantLevel k false hG₂) hR₂), fun x => ?_⟩
      simp only [orLang, Bool.or_eq_true, hiff₁ x, hiff₂ x]
      refine ⟨fun h => h.elim
          (fun ⟨y, hy, h1⟩ => ⟨y, Nat.le_trans hy (PolyBound.le_eval_maxB_left p₁ p₂ x.length), by simp [andLang, G₁,
            hy, h1]⟩)
          (fun ⟨y, hy, h2⟩ => ⟨y, Nat.le_trans hy (PolyBound.le_eval_maxB_right p₁ p₂ x.length), by simp [andLang, G₂,
            hy, h2]⟩),
        fun ⟨y, _, hRxy⟩ => by
          simp only [andLang, G₁, G₂, Bool.and_eq_true, fstWord_pairWord, sndWord_pairWord,
            decide_eq_true_eq] at hRxy
          exact hRxy.elim (fun ⟨hy, h1⟩ => Or.inl ⟨y, hy, h1⟩) (fun ⟨hy, h2⟩ => Or.inr ⟨y, hy, h2⟩)⟩
    refine ⟨fun ex L₁ L₂ hred h₂ => ?_, fun ex L₁ L₂ h₁ h₂ => ?_, fun ex L₁ L₂ h₁ h₂ => ?_⟩
    · cases ex
      · rcases hred with ⟨T, hT⟩
        simpa [complLang_complLang] using inQuantLevel_compl (k + 1) true (complLang L₁)
          (hred_true ⟨T, fun x => by simp [complLang, hT x]⟩ (inQuantLevel_compl (k + 1) false L₂ h₂))
      · exact hred_true hred h₂
    · cases ex
      · have hdm : complLang (orLang (complLang L₁) (complLang L₂)) = andLang L₁ L₂ := by
          funext x; simp [complLang, orLang, andLang]
        simpa [hdm] using inQuantLevel_compl (k + 1) true _
          (hor_true (inQuantLevel_compl (k + 1) false L₁ h₁) (inQuantLevel_compl (k + 1) false L₂ h₂))
      · exact hand_true h₁ h₂
    · cases ex
      · have hdm : complLang (andLang (complLang L₁) (complLang L₂)) = orLang L₁ L₂ := by
          funext x; simp [complLang, orLang, andLang]
        simpa [hdm] using inQuantLevel_compl (k + 1) true _
          (hand_true (inQuantLevel_compl (k + 1) false L₁ h₁) (inQuantLevel_compl (k + 1) false L₂ h₂))
      · exact hor_true h₁ h₂
/-- **`≤_m^p`-Downward Closure of `InQuantLevel`.** -/
theorem inQuantLevel_of_reducible {k : ℕ} {ex : Bool} {L₁ L₂ : Lang}
    (hred : PolyTimeReducible L₁ L₂) (h₂ : InQuantLevel k ex L₂) : InQuantLevel k ex L₁ :=
  (inQuantLevel_closures k).1 ex hred h₂
/-- **`≤_m^p`-Downward Closure of `Σ_k^P`.** -/
theorem inQuantSigma_of_reducible {k : ℕ} {L₁ L₂ : Lang}
    (hred : PolyTimeReducible L₁ L₂) (h₂ : InQuantSigma k L₂) : InQuantSigma k L₁ :=
  inQuantLevel_of_reducible hred h₂
/-- **`≤_m^p`-Downward Closure of `Π_k^P`.** -/
theorem inQuantPi_of_reducible {k : ℕ} {L₁ L₂ : Lang}
    (hred : PolyTimeReducible L₁ L₂) (h₂ : InQuantPi k L₂) : InQuantPi k L₁ :=
  inQuantLevel_of_reducible hred h₂
/-- Boolean intersection closure (`∧`) within `Σ_k^P`. -/
theorem inQuantSigma_and {k : ℕ} {L₁ L₂ : Lang}
    (h₁ : InQuantSigma k L₁) (h₂ : InQuantSigma k L₂) : InQuantSigma k (andLang L₁ L₂) :=
  (inQuantLevel_closures k).2.1 true h₁ h₂
/-- Boolean union closure (`∨`) within `Σ_k^P`. -/
theorem inQuantSigma_or {k : ℕ} {L₁ L₂ : Lang}
    (h₁ : InQuantSigma k L₁) (h₂ : InQuantSigma k L₂) : InQuantSigma k (orLang L₁ L₂) :=
  (inQuantLevel_closures k).2.2 true h₁ h₂
/-- Boolean intersection closure (`∧`) within `Π_k^P`. -/
theorem inQuantPi_and {k : ℕ} {L₁ L₂ : Lang}
    (h₁ : InQuantPi k L₁) (h₂ : InQuantPi k L₂) : InQuantPi k (andLang L₁ L₂) :=
  (inQuantLevel_closures k).2.1 false h₁ h₂
/-- Boolean union closure (`∨`) within `Π_k^P`. -/
theorem inQuantPi_or {k : ℕ} {L₁ L₂ : Lang}
    (h₁ : InQuantPi k L₁) (h₂ : InQuantPi k L₂) : InQuantPi k (orLang L₁ L₂) :=
  (inQuantLevel_closures k).2.2 false h₁ h₂
/-- **Monotonicity (`Π_k^P ⊆ Σ_{k+1}^P`):** adding a dummy outer existential quantifier. -/
theorem inQuantPi_subset_sigma_succ {k : ℕ} {L : Lang} (h : InQuantPi k L) : InQuantSigma (k + 1) L := by
  let R : Lang := fun w => L (fstWord w)
  have hR : InQuantPi k R := inQuantPi_of_reducible ⟨⟨.fst .id⟩, fun _ => rfl⟩ h
  refine ⟨PolyBound.const 0, R, hR, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp, by simpa [R] using hx⟩
  · rintro ⟨_, _, hy⟩; simpa [R] using hy
/-- **Monotonicity (`Σ_k^P ⊆ Π_{k+1}^P`):** adding a dummy outer universal quantifier. -/
theorem inQuantSigma_subset_pi_succ {k : ℕ} {L : Lang} (h : InQuantSigma k L) : InQuantPi (k + 1) L := by
  let R : Lang := fun w => L (fstWord w)
  have hR : InQuantSigma k R := inQuantSigma_of_reducible ⟨⟨.fst .id⟩, fun _ => rfl⟩ h
  refine ⟨PolyBound.const 0, R, hR, fun x => ?_⟩
  constructor
  · intro hx _ _; simpa [R] using hx
  · intro hy; simpa [R] using hy [] (by simp)
/-- **Monotonicity (`Σ_k^P ⊆ Σ_{k+1}^P` and `Π_k^P ⊆ Π_{k+1}^P`).** -/
theorem inQuantLevel_succ_mono : ∀ (k : ℕ) (ex : Bool) {L : Lang}, InQuantLevel k ex L → InQuantLevel (k + 1) ex L
  | 0, true, _, h => inQuantPi_subset_sigma_succ h
  | 0, false, _, h => inQuantSigma_subset_pi_succ h
  | k + 1, true, _, ⟨p, R, hR, hiff⟩ => ⟨p, R, inQuantLevel_succ_mono k false hR, hiff⟩
  | k + 1, false, _, ⟨p, R, hR, hiff⟩ => ⟨p, R, inQuantLevel_succ_mono k true hR, hiff⟩
/-- **Combined One-Step Inclusion (`Σ_k^P ∪ Π_k^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`).** -/
theorem inQuant_step_inclusion (k : ℕ) (L : Lang) : (InQuantSigma k L ∨ InQuantPi k L) →
      (InQuantSigma (k + 1) L ∧ InQuantPi (k + 1) L) := by
  rintro (hS | hP)
  · exact ⟨inQuantLevel_succ_mono k true hS, inQuantSigma_subset_pi_succ hS⟩
  · exact ⟨inQuantPi_subset_sigma_succ hP, inQuantLevel_succ_mono k false hP⟩
/-- **General Level Monotonicity (`j ≤ k → Σ_j^P ⊆ Σ_k^P`).** -/
theorem inQuantSigma_mono {j k : ℕ} (hjk : j ≤ k) {L : Lang} (hL : InQuantSigma j L) : InQuantSigma k L := by
  induction hjk with
  | refl => exact hL
  | step _ ih => exact inQuantLevel_succ_mono _ true ih
/-- **General Level Monotonicity (`j ≤ k → Π_j^P ⊆ Π_k^P`).** -/
theorem inQuantPi_mono {j k : ℕ} (hjk : j ≤ k) {L : Lang} (hL : InQuantPi j L) : InQuantPi k L := by
  induction hjk with
  | refl => exact hL
  | step _ ih => exact inQuantLevel_succ_mono _ false ih
/-- **Quantifier Contraction (`∃∃ = ∃`):** prepending a polynomial-bounded existential quantifier
to a `Σ_{k+1}^P` relation stays in `Σ_{k+1}^P` (no new alternation). -/
theorem quant_contraction_exists {k : ℕ} {L R : Lang} {p : PolyBound} (hR : InQuantSigma (k + 1) R)
    (hL : ∀ x : Word, L x = true ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ R (pairWord x y) = true) :
    InQuantSigma (k + 1) L := by
  rcases hR with ⟨q, S, hS, hRiff⟩
  -- Bound on `|pairWord x y|`: `2 * |x| + 1 + p(|x|)`.
  let pairLenB : PolyBound :=
    (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add p
  let qB : PolyBound := q.comp pairLenB
  let totalB : PolyBound := (((PolyBound.const 2).mul p).add (PolyBound.const 1)).add qB
  let G : Lang := fun w =>
    (unpairWord (sndWord w)).isSome &&
      decide ((fstWord (sndWord w)).length ≤ p.eval (fstWord w).length) &&
      decide ((sndWord (sndWord w)).length ≤ q.eval (pairWord (fstWord w) (fstWord (sndWord w))).length)
  have hG : InP G :=
    ⟨⟨.and (.and (.isPair (.snd .id)) (.leLen (.fst (.snd .id)) (polyBoundUnaryProg p (.fst .id))))
        (.leLen (.snd (.snd .id)) (polyBoundUnaryProg q (.pair (.fst .id) (.fst (.snd .id)))))⟩,
      fun w => by simp [G, PolyTimeMachine.run, evalB, evalW]⟩
  let S' : Lang := fun w =>
    S (pairWord (pairWord (fstWord w) (fstWord (sndWord w))) (sndWord (sndWord w)))
  have hS' : InQuantPi k S' :=
    inQuantPi_of_reducible ⟨⟨.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))⟩, fun w => by
        simp [S', PolyTimeTransducer.run, evalW]⟩ hS
  refine ⟨totalB, andLang G S', inQuantPi_and (inP_subset_inQuantLevel k false hG) hS', fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨y₁, hy₁, hRy₁⟩; rw [hRiff (pairWord x y₁)] at hRy₁
    rcases hRy₁ with ⟨y₂, hy₂, hSy⟩
    have hpxy : (pairWord x y₁).length ≤ pairLenB.eval x.length := by
      rw [pairWord_length]; have hm := PolyBound.eval_mul_eq (PolyBound.const 2) PolyBound.linear x.length
      have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.linear)
        (PolyBound.const 1) x.length
      have ha2 := PolyBound.eval_add_le
        (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)) p x.length
      simp only [pairLenB, PolyBound.eval_const, PolyBound.eval_linear] at hm ha1 ha2 ⊢; omega
    have hy₂B : y₂.length ≤ qB.eval x.length :=
      Nat.le_trans hy₂ (Nat.le_trans (q.eval_mono hpxy) (PolyBound.eval_comp_le q pairLenB x.length))
    refine ⟨pairWord y₁ y₂, ?_, ?_⟩
    · rw [pairWord_length]
      have hm := PolyBound.eval_mul_eq (PolyBound.const 2) p x.length
      have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul p) (PolyBound.const 1) x.length
      have ha2 := PolyBound.eval_add_le
        (((PolyBound.const 2).mul p).add (PolyBound.const 1)) qB x.length
      simp only [totalB, PolyBound.eval_const] at hm ha1 ha2 ⊢; omega
    · simp [andLang, G, S', hy₁, hy₂, hSy]
  · rintro ⟨w, _, hGS⟩
    simp only [andLang, G, S', Bool.and_eq_true, fstWord_pairWord, sndWord_pairWord,
      decide_eq_true_eq] at hGS
    refine ⟨fstWord w, hGS.1.1.2, ?_⟩; rw [hRiff]; exact ⟨sndWord w, hGS.1.2, hGS.2⟩
/-- **Quantifier Contraction (`∀∀ = ∀`):** prepending a polynomial-bounded universal quantifier
to a `Π_{k+1}^P` relation stays in `Π_{k+1}^P` (no new alternation). -/
theorem quant_contraction_forall {k : ℕ} {L R : Lang} {p : PolyBound} (hR : InQuantPi (k + 1) R)
    (hL : ∀ x : Word, L x = true ↔ ∀ y : Word, y.length ≤ p.eval x.length → R (pairWord x y) = true) :
    InQuantPi (k + 1) L := by
  have hRc : InQuantSigma (k + 1) (complLang R) :=
    (inQuantPi_iff_compl_inQuantSigma (k + 1) R).mp hR
  have hLc : InQuantSigma (k + 1) (complLang L) := by
    refine quant_contraction_exists (p := p) hRc fun x => ?_
    simp only [complLang, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hL x]
    constructor
    · intro h
      by_contra hne; push Not at hne; exact h hne
    · rintro ⟨y, hy, hny⟩ hall; exact hny (hall y hy)
  exact (inQuantPi_iff_compl_inQuantSigma (k + 1) L).mpr hLc
/-- Iterates `WordProg.fst` `m` times. -/
def iterFstProg : ℕ → WordProg → WordProg
  | 0, w => w
  | m + 1, w => .fst (iterFstProg m w)
/-- Iterates `fstWord` `m` times. -/
def iterFstWord : ℕ → Word → Word
  | 0, w => w
  | m + 1, w => fstWord (iterFstWord m w)
private theorem evalW_iterFstProg (m : ℕ) (w : WordProg) (z : Word) (env : List ℕ) :
    evalW (iterFstProg m w) z env = iterFstWord m (evalW w z env) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iterFstProg, iterFstWord, evalW, ih]
private theorem iterFstWord_succ_pair (m : ℕ) (acc y : Word) :
    iterFstWord (m + 1) (pairWord acc y) = iterFstWord m acc := by
  induction m generalizing acc y with
  | zero => simp [iterFstWord]
  | succ m ih =>
    change fstWord (iterFstWord (m + 1) (pairWord acc y)) = fstWord (iterFstWord m acc); rw [ih]
/-- Wraps `body : BoolProg` with polarity-matched length guards `|y_j| ≤ (qs j).eval |base|` for
each of `m` nested witness slots `(y_0, ..., y_{m-1})` packed above `base`. -/
def guardAltProg : (m : ℕ) → Bool → (Fin m → PolyBound) → WordProg → BoolProg → BoolProg
  | 0, _, _, _, body => body
  | m + 1, curEx, qs, baseProg, body =>
    let y0 : WordProg := .snd (iterFstProg m .id)
    let chk : BoolProg := .leLen y0 (polyBoundUnaryProg (qs 0) baseProg)
    let inner := guardAltProg m (!curEx) (fun i => qs i.succ) baseProg body
    if curEx then .and chk inner else .or (.not chk) inner
/-- Congruence for `evalAltQuantAux` when predicates agree on all words projecting to `a`. -/
theorem evalAltQuantAux_congr {bigLen : ℕ} : ∀ (m : ℕ) (ex : Bool) (qs : Fin m → PolyBound)
    {R₁ R₂ : Lang} (a : Word), (∀ z : Word, iterFstWord m z = a → R₁ z = R₂ z) →
    (evalAltQuantAux bigLen m ex qs R₁ a ↔ evalAltQuantAux bigLen m ex qs R₂ a)
  | 0, _, _, _, _, a, hEq => by simp only [evalAltQuantAux, hEq a rfl]
  | m + 1, ex, qs, R₁, R₂, a, hEq => by
    have hsub : ∀ w z, iterFstWord m z = pairWord a w → R₁ z = R₂ z := fun w z hz =>
      hEq z (by change fstWord (iterFstWord m z) = a; rw [hz, fstWord_pairWord])
    cases ex <;> simp only [evalAltQuantAux]
    · exact forall_congr' fun w => imp_congr_right fun _ => evalAltQuantAux_congr m true _ _ (hsub w)
    · exact exists_congr fun w => and_congr_right fun _ => evalAltQuantAux_congr m false _ _ (hsub w)
/-- Pulls a constant Boolean conjunction out of `evalAltQuantAux`. -/
theorem evalAltQuantAux_pull_and {bigLen : ℕ} : ∀ (m : ℕ) (ex : Bool) (qs : Fin m → PolyBound)
    (b : Bool) (R : Lang) (a : Word),
    evalAltQuantAux bigLen m ex qs (fun z => b && R z) a ↔ (b = true ∧ evalAltQuantAux bigLen m ex qs R a)
  | 0, _, _, _, _, _ => by simp [evalAltQuantAux]
  | m + 1, false, qs, b, R, a => by
    simp only [evalAltQuantAux]; constructor
    · intro h
      have h0 := (evalAltQuantAux_pull_and m true _ b R (pairWord a [])).mp (h [] (Nat.zero_le _))
      exact ⟨h0.1, fun w hw => ((evalAltQuantAux_pull_and m true _ b R (pairWord a w)).mp (h w hw)).2⟩
    · rintro ⟨hb, h⟩ w hw; exact (evalAltQuantAux_pull_and m true _ b R (pairWord a w)).mpr ⟨hb, h w hw⟩
  | m + 1, true, qs, b, R, a => by
    simp only [evalAltQuantAux]; constructor
    · rintro ⟨w, hw, h⟩; have h' := (evalAltQuantAux_pull_and m false _ b R (pairWord a w)).mp h
      exact ⟨h'.1, w, hw, h'.2⟩
    · rintro ⟨hb, w, hw, h⟩; exact ⟨w, hw, (evalAltQuantAux_pull_and m false _ b R (pairWord a w)).mpr ⟨hb, h⟩⟩
/-- Pulls a constant Boolean implication out of `evalAltQuantAux`. -/
theorem evalAltQuantAux_pull_imp {bigLen : ℕ} : ∀ (m : ℕ) (ex : Bool) (qs : Fin m → PolyBound)
    (b : Bool) (R : Lang) (a : Word),
    evalAltQuantAux bigLen m ex qs (fun z => (!b) || R z) a ↔ (b = true → evalAltQuantAux bigLen m ex qs R a)
  | 0, _, _, b, _, _ => by cases b <;> simp [evalAltQuantAux]
  | m + 1, ex, qs, b, R, a => by
    cases b
    · simp only [Bool.not_false, Bool.true_or, Bool.false_eq_true, false_implies, iff_true]
      cases ex
      · intro w _; exact (evalAltQuantAux_pull_imp m true _ false R (pairWord a w)).mpr (fun h => by cases h)
      · exact ⟨[], Nat.zero_le _,
          (evalAltQuantAux_pull_imp m false _ false R (pairWord a [])).mpr (fun h => by cases h)⟩
    · simp only [Bool.not_true, Bool.false_or, true_implies]
private theorem guardAltProg_evalAltQuantAux :
    ∀ (m : ℕ) (curEx : Bool) (qs : Fin m → PolyBound) (bigQs : Fin m → PolyBound)
      (baseProg : WordProg) (body : BoolProg) (baseLen bigLen : ℕ) (acc : Word),
      (∀ i : Fin m, (qs i).eval baseLen ≤ (bigQs i).eval bigLen) →
      (∀ (z : Word), iterFstWord m z = acc → (evalW baseProg z []).length = baseLen) →
      (evalAltQuantAux baseLen m curEx qs (fun z => evalB body z []) acc ↔ evalAltQuantAux bigLen m curEx bigQs
          (fun z => evalB (guardAltProg m curEx qs baseProg body) z []) acc)
  | 0, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | m + 1, curEx, qs, bigQs, baseProg, body, baseLen, bigLen, acc, hle, hbase => by
    have hih : ∀ y : Word,
        evalAltQuantAux baseLen m (!curEx) (fun i => qs i.succ) (fun z => evalB body z []) (pairWord acc y) ↔
        evalAltQuantAux bigLen m (!curEx) (fun i => bigQs i.succ)
          (fun z => evalB (guardAltProg m (!curEx) (fun i => qs i.succ) baseProg body) z []) (pairWord acc y) :=
      fun y => guardAltProg_evalAltQuantAux m (!curEx) (fun i => qs i.succ) (fun i => bigQs i.succ)
        baseProg body baseLen bigLen (pairWord acc y) (fun i => hle i.succ)
        (fun z hz => hbase z (by change fstWord (iterFstWord m z) = acc; rw [hz, fstWord_pairWord]))
    have hchk : ∀ y z, iterFstWord m z = pairWord acc y →
        evalB (.leLen (.snd (iterFstProg m .id)) (polyBoundUnaryProg (qs 0) baseProg)) z [] =
          decide (y.length ≤ (qs 0).eval baseLen) := fun y z hz => by
      have hlen := hbase z (by change fstWord (iterFstWord m z) = acc; rw [hz, fstWord_pairWord])
      simp only [evalB, evalW, evalW_iterFstProg, hz, sndWord_pairWord, evalW_polyBoundUnaryProg_length, hlen]
    cases curEx
    · simp only [evalAltQuantAux, guardAltProg, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hih ⊢
      have hinner : ∀ y : Word,
          evalAltQuantAux bigLen m true (fun i => bigQs i.succ)
            (fun z => evalB (.or (.not (.leLen (.snd (iterFstProg m .id)) (polyBoundUnaryProg (qs 0) baseProg)))
              (guardAltProg m true (fun i => qs i.succ) baseProg body)) z []) (pairWord acc y) ↔
          (y.length ≤ (qs 0).eval baseLen → evalAltQuantAux bigLen m true (fun i => bigQs i.succ)
              (fun z => evalB (guardAltProg m true (fun i => qs i.succ) baseProg body) z []) (pairWord acc y)) :=
        fun y => by
          rw [evalAltQuantAux_congr m true _
              (R₂ := fun z => (!decide (y.length ≤ (qs 0).eval baseLen)) ||
                evalB (guardAltProg m true (fun i => qs i.succ) baseProg body) z []) _
              (fun z hz => by simp only [evalB_or]; rw [evalB, hchk y z hz]),
            evalAltQuantAux_pull_imp]; simp
      exact ⟨fun h y _ => (hinner y).mpr fun hy => (hih y).mp (h y hy),
        fun h y hy => (hih y).mpr ((hinner y).mp (h y (Nat.le_trans hy (hle 0))) hy)⟩
    · simp only [evalAltQuantAux, guardAltProg, ↓reduceIte, Bool.not_true] at hih ⊢
      have hinner : ∀ y : Word,
          evalAltQuantAux bigLen m false (fun i => bigQs i.succ)
            (fun z => evalB (.and (.leLen (.snd (iterFstProg m .id)) (polyBoundUnaryProg (qs 0) baseProg))
              (guardAltProg m false (fun i => qs i.succ) baseProg body)) z []) (pairWord acc y) ↔
          (y.length ≤ (qs 0).eval baseLen ∧ evalAltQuantAux bigLen m false (fun i => bigQs i.succ)
              (fun z => evalB (guardAltProg m false (fun i => qs i.succ) baseProg body) z []) (pairWord acc y)) :=
        fun y => by
          rw [evalAltQuantAux_congr m false _
              (R₂ := fun z => decide (y.length ≤ (qs 0).eval baseLen) &&
                evalB (guardAltProg m false (fun i => qs i.succ) baseProg body) z []) _
              (fun z hz => by rw [evalB, hchk y z hz]),
            evalAltQuantAux_pull_and]; simp
      exact ⟨fun ⟨y, hy, hb⟩ => ⟨y, Nat.le_trans hy (hle 0), (hinner y).mpr ⟨hy, (hih y).mp hb⟩⟩,
        fun ⟨y, _, hb⟩ => let ⟨hy, hr⟩ := (hinner y).mp hb; ⟨y, hy, (hih y).mpr hr⟩⟩
/-- **Flat `k`-Block Representation (`InQuantLevel` → `evalAltQuant`):** every language at level
`k` is decided by `k` alternating polynomial-length bounded quantifiers (each bounded in `|x|`)
over a single concrete `PolyTimeMachine`. -/
theorem inQuantLevel_to_flat : ∀ (k : ℕ) (ex : Bool) {L : Lang}, InQuantLevel k ex L →
        ∃ (bs : Fin k → PolyBound) (M : PolyTimeMachine), ∀ x : Word, L x = true ↔ evalAltQuant k ex bs M.run x
  | 0, ex, L, h => by
    have hP : InP L := by cases ex <;> exact h
    rcases hP with ⟨M, hM⟩
    refine ⟨Fin.elim0, M, fun x => ?_⟩
    simp [evalAltQuant, evalAltQuantAux, hM x]
  | k + 1, ex, L, h => by
    have liftAux : ∀ (R : Lang) (p : PolyBound), InQuantLevel k (!ex) R →
        ∃ (bs : Fin (k + 1) → PolyBound) (M : PolyTimeMachine), bs 0 = p ∧
          ∀ (x y : Word), y.length ≤ p.eval x.length → (R (pairWord x y) = true ↔
              evalAltQuantAux x.length k (!ex) (fun i => bs i.succ) M.run (pairWord x y)) := by
      intro R p hR; obtain ⟨bsR, MR, hMR⟩ := inQuantLevel_to_flat k (!ex) hR
      let pairLenB : PolyBound :=
        (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add p
      let bs : Fin (k + 1) → PolyBound := Fin.cases p (fun i => (bsR i).comp pairLenB)
      let Mprog : BoolProg := guardAltProg k (!ex) bsR (iterFstProg k .id) MR.prog
      refine ⟨bs, ⟨Mprog⟩, rfl, fun x y hy => ?_⟩
      have hpxy : (pairWord x y).length ≤ pairLenB.eval x.length := by
        rw [pairWord_length]; have hm := PolyBound.eval_mul_eq (PolyBound.const 2) PolyBound.linear x.length
        have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul PolyBound.linear)
          (PolyBound.const 1) x.length
        have ha2 := PolyBound.eval_add_le
          (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)) p x.length
        simp only [pairLenB, PolyBound.eval_const, PolyBound.eval_linear] at hm ha1 ha2 ⊢; omega
      rw [hMR (pairWord x y)]
      exact guardAltProg_evalAltQuantAux k (!ex) bsR (fun i => (bsR i).comp pairLenB)
        (iterFstProg k .id) MR.prog (pairWord x y).length x.length (pairWord x y)
        (fun i => Nat.le_trans ((bsR i).eval_mono hpxy) (PolyBound.eval_comp_le (bsR i) pairLenB x.length))
        (fun z hz => by simp [evalW_iterFstProg, evalW, hz])
    cases ex
    · rcases h with ⟨p, R, hR, hiff⟩
      obtain ⟨bs, M, hbs0, hM⟩ := liftAux R p hR
      refine ⟨bs, M, fun x => ?_⟩
      rw [hiff x]; simp only [evalAltQuant, evalAltQuantAux, hbs0]
      exact forall_congr' fun y => imp_congr_right fun hy => hM x y hy
    · rcases h with ⟨p, R, hR, hiff⟩
      obtain ⟨bs, M, hbs0, hM⟩ := liftAux R p hR
      refine ⟨bs, M, fun x => ?_⟩
      rw [hiff x]; simp only [evalAltQuant, evalAltQuantAux, hbs0]
      exact exists_congr fun y => and_congr_right fun hy => hM x y hy
/-- **Flat `k`-Block Completeness (`evalAltQuant` → `InQuantLevel`):** any language defined by
`k` alternating polynomial-length bounded quantifiers over a `PolyTimeMachine` belongs to
`InQuantLevel k ex`. -/
theorem flat_to_inQuantLevel : ∀ (k : ℕ) (ex : Bool) (bs : Fin k → PolyBound) (M : PolyTimeMachine) (L : Lang),
      (∀ x : Word, L x = true ↔ evalAltQuant k ex bs M.run x) →
      InQuantLevel k ex L
  | 0, ex, _, M, L, hiff => by
    have hP : InP L := ⟨M, fun x => by
      have h := hiff x; simp only [evalAltQuant, evalAltQuantAux] at h
      cases hL : L x <;> cases hM : M.run x <;> simp_all⟩
    cases ex <;> exact hP
  | k + 1, ex, bs, M, L, hiff => by
    let bsTail : Fin k → PolyBound := fun i => bs i.succ
    -- Inside the remaining `k` quantifiers on `pairWord x y`, `|x| ≤ |pairWord x y|`.
    let Mguard : PolyTimeMachine :=
      ⟨guardAltProg k (!ex) bsTail (iterFstProg (k + 1) .id) M.prog⟩
    let R : Lang := fun w => evalAltQuantBoolAux w.length k (!ex) bsTail Mguard.run w
    have hR : InQuantLevel k (!ex) R :=
      flat_to_inQuantLevel k (!ex) bsTail Mguard R (fun w =>
        evalAltQuantBoolAux_eq_true_iff w.length k (!ex) bsTail Mguard.run w)
    have hstep : ∀ x y : Word,
        evalAltQuantAux x.length k (!ex) bsTail M.run (pairWord x y) ↔ R (pairWord x y) = true := by
      intro x y; rw [evalAltQuantBoolAux_eq_true_iff]
      have hxle : x.length ≤ (pairWord x y).length := by rw [pairWord_length]; omega
      exact guardAltProg_evalAltQuantAux k (!ex) bsTail bsTail (iterFstProg (k + 1) .id) M.prog
        x.length (pairWord x y).length (pairWord x y)
        (fun i => (bsTail i).eval_mono hxle)
        (fun z hz => by
          simp only [evalW_iterFstProg, evalW]; change (fstWord (iterFstWord k z)).length = x.length
          rw [hz, fstWord_pairWord])
    cases ex
    · refine ⟨bs 0, R, hR, fun x => ?_⟩
      rw [hiff x]; simp only [evalAltQuant, evalAltQuantAux]
      exact forall_congr' fun y => imp_congr_right fun _ => hstep x y
    · refine ⟨bs 0, R, hR, fun x => ?_⟩
      rw [hiff x]; simp only [evalAltQuant, evalAltQuantAux]
      exact exists_congr fun y => and_congr_right fun _ => hstep x y
/-- **Exact Flat `k`-Block Characterization of `Σ_k^P`.** -/
theorem inQuantSigma_iff_flat (k : ℕ) (L : Lang) : InQuantSigma k L ↔
      ∃ (bs : Fin k → PolyBound) (M : PolyTimeMachine), ∀ x : Word, L x = true ↔ evalAltQuant k true bs M.run x :=
  ⟨inQuantLevel_to_flat k true, fun ⟨bs, M, h⟩ => flat_to_inQuantLevel k true bs M L h⟩
/-- **Exact Flat `k`-Block Characterization of `Π_k^P`.** -/
theorem inQuantPi_iff_flat (k : ℕ) (L : Lang) : InQuantPi k L ↔ ∃ (bs : Fin k → PolyBound) (M : PolyTimeMachine),
        ∀ x : Word, L x = true ↔ evalAltQuant k false bs M.run x :=
  ⟨inQuantLevel_to_flat k false, fun ⟨bs, M, h⟩ => flat_to_inQuantLevel k false bs M L h⟩
/-- **Bounded Universal Index-Conjunction Closure of `Π_k^P` (`k ≥ 1`):**
for every `R ∈ Π_k^P`, polynomial count bound `cnt`, `InP` guard `G`, and `PolyTimeTransducer`
`item` mapping `(x, 1^i)` to an instance of `R`, the universally indexed conjunction
`∀ i < cnt(|x|), G(x, 1^i) → R(item(x, 1^i))` remains in `Π_k^P` (merging `∀ i` into the
leading `∀` block with zero extra alternations). -/
private theorem pairWord_length_le_poly {a b : PolyBound} {u v : Word} {n : ℕ}
    (hu : u.length ≤ a.eval n) (hv : v.length ≤ b.eval n) :
    (pairWord u v).length ≤ ((((PolyBound.const 2).mul a).add (PolyBound.const 1)).add b).eval n := by
  rw [pairWord_length]
  have hm := PolyBound.eval_mul_eq (PolyBound.const 2) a n
  have ha1 := PolyBound.eval_add_le ((PolyBound.const 2).mul a) (PolyBound.const 1) n
  have ha2 := PolyBound.eval_add_le (((PolyBound.const 2).mul a).add (PolyBound.const 1)) b n
  simp only [PolyBound.eval_const] at hm ha1 ha2; omega
/-- Bounded universal quantification over a polynomial index range preserves `Π_k^P` (`k ≥ 1`). -/
theorem inQuantPi_bounded_forall {k : ℕ} (hk : 1 ≤ k) {R G L : Lang}
    (hR : InQuantPi k R) (hG : InP G) (cnt : PolyBound) (item : PolyTimeTransducer)
    (hL : ∀ x : Word, L x = true ↔ ∀ i : ℕ, i < cnt.eval x.length → G (pairWord x (List.replicate i true)) = true →
        R (item.run (pairWord x (List.replicate i true))) = true) :
    InQuantPi k L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rcases hR with ⟨q, S, hS, hRiff⟩; rcases hG with ⟨MG, hMG⟩
  let pairIdxB : PolyBound := (((PolyBound.const 2).mul PolyBound.linear).add (PolyBound.const 1)).add cnt
  let itemLenB : PolyBound := item.outBound.comp pairIdxB; let qB : PolyBound := q.comp itemLenB
  let totalB : PolyBound := (((PolyBound.const 2).mul cnt).add (PolyBound.const 1)).add qB
  let isAllTrue : WordProg → BoolProg := fun u => .comp (.forAllIdx .inputLen (.bitAt .id (.unaryExpr (.loopVar 0)))) u
  have hisAllTrue : ∀ (u : WordProg) (z : Word),
      evalB (isAllTrue u) z [] = true ↔ (evalW u z []).all (· == true) = true := fun u z => by
    simp only [isAllTrue, evalB, evalB_bitAt, evalW, List.all_eq_true, List.mem_range, PolyNatExpr.eval]
    refine ⟨fun h b hb => ?_, fun h i hi => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb; have h1 := h i hi
      simp only [List.length_replicate, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi] at h1; simp [h1]
    · have h1 := beq_iff_eq.mp (h _ (List.getElem_mem hi))
      simp only [List.length_replicate, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi, h1]
  have hrep : ∀ w : Word, w.all (· == true) = true → w = List.replicate w.length true := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro hw; simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hw
      rw [hw.1, List.length_cons, List.replicate_succ]; exact congrArg (List.cons true) (ih hw.2)
  let idxWord : WordProg := .fst (.snd .id); let uWord : WordProg := .snd (.snd .id)
  let xIdx : WordProg := .pair (.fst .id) idxWord; let itemExpr : WordProg := .comp item.prog xIdx
  let guardProg : BoolProg := .and (.and (.and (.and (.isPair (.snd .id)) (isAllTrue idxWord))
      (.leLen (.cons true idxWord) (polyBoundUnaryProg cnt (.fst .id)))) (.comp MG.prog xIdx))
      (.leLen uWord (polyBoundUnaryProg q itemExpr))
  let notGuardLang : Lang := fun w => !(evalB guardProg w [])
  let S' : Lang := fun w => S (pairWord (item.run (pairWord (fstWord w) (fstWord (sndWord w)))) (sndWord (sndWord w)))
  have hS' : InQuantSigma k' S' := inQuantSigma_of_reducible ⟨⟨.pair itemExpr uWord⟩, fun w => by
    simp [S', itemExpr, xIdx, idxWord, uWord, PolyTimeTransducer.run, evalW]⟩ hS
  refine ⟨totalB, orLang notGuardLang S',
    inQuantSigma_or (inP_subset_inQuantLevel k' true (inP_compl ⟨⟨guardProg⟩, fun _ => rfl⟩)) hS', fun x => ?_⟩
  rw [hL x]; constructor
  · intro hall w _; simp only [orLang, notGuardLang, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    by_cases hg : evalB guardProg (pairWord x w) [] = true
    · right
      simp only [guardProg, Bool.and_eq_true, evalB, evalW, evalW_pair, evalW_cons, xIdx, idxWord, uWord, itemExpr,
        fstWord_pairWord, sndWord_pairWord, evalW_polyBoundUnaryProg_length, List.length_cons, decide_eq_true_eq] at hg
      have hidxEq := hrep _ (by simpa [idxWord, evalW] using (hisAllTrue idxWord (pairWord x w)).mp hg.1.1.1.2)
      have hRi := hall (fstWord w).length (by omega) (by rw [← hidxEq, ← hMG]; exact hg.1.2)
      rw [hRiff] at hRi; simpa [S', ← hidxEq] using hRi (sndWord w) (by rw [← hidxEq]; exact hg.2)
    · exact Or.inl hg
  · intro hall i hilt hGi; rw [hRiff]; intro u hu; let idx := List.replicate i true
    have hpairIdx : (pairWord x idx).length ≤ pairIdxB.eval x.length :=
      pairWord_length_le_poly (by simp [PolyBound.eval_linear]) (by simp [idx]; omega)
    have hitemLen : (item.run (pairWord x idx)).length ≤ itemLenB.eval x.length :=
      Nat.le_trans (item.length_le_outBound _)
        (Nat.le_trans (item.outBound.eval_mono hpairIdx) (PolyBound.eval_comp_le item.outBound pairIdxB x.length))
    have huB : u.length ≤ qB.eval x.length :=
      Nat.le_trans hu (Nat.le_trans (q.eval_mono hitemLen) (PolyBound.eval_comp_le q itemLenB x.length))
    have hres := hall (pairWord idx u) (pairWord_length_le_poly (by simp [idx]; omega) huB)
    have hguardTrue : evalB guardProg (pairWord x (pairWord idx u)) [] = true := by
      simp only [guardProg, evalB, Bool.and_eq_true, xIdx, idxWord, uWord, itemExpr, evalW, evalW_pair, evalW_cons,
        fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, Option.isSome_some, evalW_polyBoundUnaryProg_length,
        List.length_cons, decide_eq_true_eq]
      refine ⟨⟨⟨⟨trivial, (hisAllTrue idxWord _).mpr (by simp [idxWord, evalW, idx])⟩,
        by simp [idx]; omega⟩, by
          rw [show evalB MG.prog (pairWord x idx) [] = MG.run (pairWord x idx) from rfl, hMG]; exact hGi⟩, hu⟩
    simp only [orLang, notGuardLang, hguardTrue, Bool.not_true, Bool.false_or] at hres; simpa [S'] using hres

/-! ## Section 6: Boolean Circuits, 3-CNF / 3-DNF, and Dualized Tseitin Compilation -/
/-- A single gate in a concrete Boolean circuit over quantified input wires `y` and prior gate wires `z`. -/
inductive Gate : Type where
  /- Constant Boolean value. -/
  | const : Bool → Gate
  /- Reads quantified input bit `y[idx]`. -/
  | yInput : ℕ → Gate
  /- Copies prior gate wire `z[w]`. -/
  | wire : ℕ → Gate
  /- Logical negation of prior gate wire `z[w]`. -/
  | not : ℕ → Gate
  /- Logical conjunction of prior gate wires `z[w₁]` and `z[w₂]`. -/
  | and : ℕ → ℕ → Gate
  /- Logical disjunction of prior gate wires `z[w₁]` and `z[w₂]`. -/
  | or : ℕ → ℕ → Gate
  deriving DecidableEq, Repr
/-- Well-formedness of a gate at index `w` with `numY` quantified input wires: every `yInput`
is `< numY` and every wire reference is `< w`. -/
def Gate.wf (numY w : ℕ) : Gate → Prop
  | .const _ => True
  | .yInput i => i < numY
  | .wire a => a < w
  | .not a => a < w
  | .and a b => a < w ∧ b < w
  | .or a b => a < w ∧ b < w
/-- Well-formedness of a gate list starting at global gate offset `off`. -/
def GatesWf (numY off : ℕ) : List Gate → Prop
  | [] => True
  | g :: gs => g.wf numY off ∧ GatesWf numY (off + 1) gs
/-- Evaluates a single gate given quantified input bits `y` and prior gate wire values `z`. -/
def evalGate (y z : Word) : Gate → Bool
  | .const b => b
  | .yInput i => y.getD i false
  | .wire a => z.getD a false
  | .not a => !(z.getD a false)
  | .and a b => z.getD a false && z.getD b false
  | .or a b => z.getD a false || z.getD b false
/-- Evaluates a sequence of gates sequentially, appending each new wire value to `acc`. -/
def evalGatesAux (y : Word) (acc : Word) : List Gate → Word
  | [] => acc
  | g :: gs => evalGatesAux y (acc ++ [evalGate y acc g]) gs
/-- Wire-value trace of a circuit `gs` on input assignment `y`. -/
def evalGates (y : Word) (gs : List Gate) : Word := evalGatesAux y [] gs
/-- Output Boolean value of a nonempty circuit `gs` (value of its final gate wire). -/
def evalCircuit (y : Word) (gs : List Gate) : Bool := (evalGates y gs).getD (gs.length - 1) false
/-- Length of `evalGatesAux y acc gs` equals `acc.length + gs.length`. -/
theorem evalGatesAux_length (y : Word) :
    ∀ (acc : Word) (gs : List Gate), (evalGatesAux y acc gs).length = acc.length + gs.length
  | acc, [] => by simp [evalGatesAux]
  | acc, g :: gs => by
    simp only [evalGatesAux, evalGatesAux_length, List.length_append, List.length_cons, List.length_nil]; omega
/-- Length of `evalGates y gs` equals `gs.length`. -/
@[simp] theorem evalGates_length (y : Word) (gs : List Gate) : (evalGates y gs).length = gs.length := by
  simp [evalGates, evalGatesAux_length]
/-- Prefix preservation: evaluating additional gates leaves earlier wire values unchanged. -/
theorem evalGatesAux_getD_prefix (y : Word) : ∀ (acc : Word) (gs : List Gate) {i : ℕ}, i < acc.length →
      (evalGatesAux y acc gs).getD i false = acc.getD i false
  | acc, [], _, _ => rfl
  | acc, g :: gs, i, hi => by
    have hlt : i < (acc ++ [evalGate y acc g]).length := by simp; omega
    rw [evalGatesAux, evalGatesAux_getD_prefix y (acc ++ [evalGate y acc g]) gs hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
/-- Evaluating a concatenated gate list `gs₁ ++ gs₂` equals continuing `evalGatesAux` from
`evalGatesAux y acc gs₁`. -/
theorem evalGatesAux_append (y : Word) : ∀ (acc : Word) (gs₁ gs₂ : List Gate),
      evalGatesAux y acc (gs₁ ++ gs₂) = evalGatesAux y (evalGatesAux y acc gs₁) gs₂
  | acc, [], gs₂ => rfl
  | acc, g :: gs₁, gs₂ => by
    simp only [List.cons_append, evalGatesAux]; exact evalGatesAux_append y (acc ++ [evalGate y acc g]) gs₁ gs₂
/-- `GatesWf` over a concatenation splits into the prefix and shifted suffix. -/
theorem gatesWf_append (numY : ℕ) : ∀ (off : ℕ) (gs₁ gs₂ : List Gate),
      GatesWf numY off (gs₁ ++ gs₂) ↔ GatesWf numY off gs₁ ∧ GatesWf numY (off + gs₁.length) gs₂
  | off, [], gs₂ => by simp [GatesWf]
  | off, g :: gs₁, gs₂ => by
    simp only [List.cons_append, GatesWf, List.length_cons]
    rw [gatesWf_append numY (off + 1) gs₁ gs₂, show off + 1 + gs₁.length = off + (gs₁.length + 1) by omega]
    exact and_assoc.symm
/-- `Gate.wf` depends only on prefix wires `< w`. -/
theorem evalGate_congr_lt {y z₁ z₂ : Word} {numY w : ℕ} {g : Gate}
    (hwf : g.wf numY w) (hagree : ∀ j < w, z₁.getD j false = z₂.getD j false) :
    evalGate y z₁ g = evalGate y z₂ g := by
  cases g with
  | const _ => rfl
  | yInput _ => rfl
  | wire a => exact hagree a hwf
  | not a => simp only [evalGate, hagree a hwf]
  | and a b => simp only [evalGate, hagree a hwf.1, hagree b hwf.2]
  | or a b => simp only [evalGate, hagree a hwf.1, hagree b hwf.2]
/-- A propositional literal `(varIdx, pos)` (`pos = true` for positive, `false` for negated). -/
structure Literal where
  /- Zero-based variable index. -/
  varIdx : ℕ
  /- Polarity (`true` = positive literal, `false` = negated literal). -/
  pos : Bool
  deriving DecidableEq, Repr
/-- Negates a propositional literal. -/
def Literal.neg (l : Literal) : Literal := ⟨l.varIdx, !l.pos⟩
/-- A 3-literal clause (disjunction in 3-CNF) or 3-literal cube (conjunction in 3-DNF). -/
structure Clause3 where
  /- First literal. -/
  l₁ : Literal
  /- Second literal. -/
  l₂ : Literal
  /- Third literal. -/
  l₃ : Literal
  deriving DecidableEq, Repr
/-- Pointwise De Morgan negation of a 3-literal clause/cube. -/
def Clause3.neg (c : Clause3) : Clause3 := ⟨c.l₁.neg, c.l₂.neg, c.l₃.neg⟩
/-- Evaluates a literal under assignment `a`. -/
def evalLit (a : Word) (l : Literal) : Bool := (a.getD l.varIdx false) == l.pos
/-- Evaluates a 3-literal clause as a disjunction. -/
def evalClause3 (a : Word) (c : Clause3) : Bool := evalLit a c.l₁ || evalLit a c.l₂ || evalLit a c.l₃
/-- Evaluates a 3-literal cube as a conjunction. -/
def evalCube3 (a : Word) (c : Clause3) : Bool := evalLit a c.l₁ && evalLit a c.l₂ && evalLit a c.l₃
/-- Evaluates a 3-CNF formula (conjunction of 3-clauses). -/
def evalCNF3 (a : Word) (cs : List Clause3) : Bool := cs.all (evalClause3 a)
/-- Evaluates a 3-DNF formula (disjunction of 3-cubes). -/
def evalDNF3 (a : Word) (cs : List Clause3) : Bool := cs.any (evalCube3 a)
/-- Negating a literal flips its truth value. -/
@[simp] theorem evalLit_neg (a : Word) (l : Literal) : evalLit a l.neg = !(evalLit a l) := by
  unfold evalLit Literal.neg
  cases a.getD l.varIdx false <;> cases l.pos <;> rfl
/-- Negating a 3-clause yields its exact De Morgan dual 3-cube. -/
@[simp] theorem evalCube3_neg (a : Word) (c : Clause3) : evalCube3 a c.neg = !(evalClause3 a c) := by
  simp [evalCube3, evalClause3, Clause3.neg]
/-- Negating a 3-cube yields its exact De Morgan dual 3-clause. -/
@[simp] theorem evalClause3_neg (a : Word) (c : Clause3) : evalClause3 a c.neg = !(evalCube3 a c) := by
  simp [evalCube3, evalClause3, Clause3.neg]
/-- **Exact 3-CNF ↔ 3-DNF De Morgan Duality:** negating every literal in a 3-CNF produces a
3-DNF whose truth value is the exact Boolean negation of the original 3-CNF. -/
theorem evalDNF3_map_neg (a : Word) (cs : List Clause3) : evalDNF3 a (cs.map Clause3.neg) = !(evalCNF3 a cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalDNF3, evalCNF3, List.map_cons, List.any_cons, List.all_cons, evalCube3_neg] at ih ⊢; rw [ih]; simp
/-- Dual direction: negating every literal in a 3-DNF produces a 3-CNF with negated value. -/
theorem evalCNF3_map_neg (a : Word) (cs : List Clause3) : evalCNF3 a (cs.map Clause3.neg) = !(evalDNF3 a cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalDNF3, evalCNF3, List.map_cons, List.any_cons, List.all_cons, evalClause3_neg] at ih ⊢
    rw [ih]; simp
/-- Unit clause/cube `(l, l, l)`. -/
def mkUnit3 (l : Literal) : Clause3 := ⟨l, l, l⟩
/-- Binary clause/cube `(l₁, l₂, l₂)`. -/
def mkBin3 (l₁ l₂ : Literal) : Clause3 := ⟨l₁, l₂, l₂⟩
/-- Fixed-size Tseitin 3-CNF constraint for gate `g` at wire index `w` (variable `numY + w`):
always emits **exact length 3** clauses. -/
def gateClauses3 (numY w : ℕ) (g : Gate) : List Clause3 :=
  let v := numY + w
  match g with
  | .const b => [mkUnit3 ⟨v, b⟩, mkUnit3 ⟨v, b⟩, mkUnit3 ⟨v, b⟩]
  | .yInput i => [mkBin3 ⟨v, false⟩ ⟨i, true⟩, mkBin3 ⟨v, true⟩ ⟨i, false⟩, mkBin3 ⟨v, true⟩ ⟨i, false⟩]
  | .wire a =>
    [mkBin3 ⟨v, false⟩ ⟨numY + a, true⟩, mkBin3 ⟨v, true⟩ ⟨numY + a, false⟩, mkBin3 ⟨v, true⟩ ⟨numY + a, false⟩]
  | .not a =>
    [mkBin3 ⟨v, false⟩ ⟨numY + a, false⟩, mkBin3 ⟨v, true⟩ ⟨numY + a, true⟩, mkBin3 ⟨v, true⟩ ⟨numY + a, true⟩]
  | .and a b =>
    [mkBin3 ⟨v, false⟩ ⟨numY + a, true⟩, mkBin3 ⟨v, false⟩ ⟨numY + b, true⟩,
      ⟨⟨v, true⟩, ⟨numY + a, false⟩, ⟨numY + b, false⟩⟩]
  | .or a b =>
    [mkBin3 ⟨v, true⟩ ⟨numY + a, false⟩, mkBin3 ⟨v, true⟩ ⟨numY + b, false⟩,
      ⟨⟨v, false⟩, ⟨numY + a, true⟩, ⟨numY + b, true⟩⟩]
/-- Every gate emits exactly 3 Tseitin clauses. -/
@[simp] theorem gateClauses3_length (numY w : ℕ) (g : Gate) : (gateClauses3 numY w g).length = 3 := by
  cases g <;> rfl
private theorem getD_append_left_of_lt {y z : Word} {i : ℕ} (hi : i < y.length) :
    (y ++ z).getD i false = y.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
private theorem getD_append_right_of_eq {y z : Word} {numY j : ℕ} (hy : y.length = numY) :
    (y ++ z).getD (numY + j) false = z.getD j false := by
  have hge : y.length ≤ numY + j := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hy, Nat.add_sub_cancel_left]
/-- Exact single-gate Tseitin equivalence: `gateClauses3 numY w g` holds on `y ++ z` iff
wire `z[w]` equals `evalGate y z g`. -/
theorem evalCNF3_gateClauses3_iff {y z : Word} {numY w : ℕ} {g : Gate} (hy : y.length = numY) (hwf : g.wf numY w) :
    evalCNF3 (y ++ z) (gateClauses3 numY w g) = true ↔ z.getD w false = evalGate y z g := by
  cases g with
  | const b =>
    simp only [gateClauses3, evalCNF3, evalClause3, mkUnit3, evalLit, evalGate,
      getD_append_right_of_eq hy, List.all_cons, List.all_nil, Bool.and_true]
    cases z.getD w false <;> cases b <;> decide
  | yInput i =>
    have hi : i < y.length := by rw [hy]; exact hwf
    simp only [gateClauses3, evalCNF3, evalClause3, mkBin3, evalLit, evalGate,
      getD_append_right_of_eq hy, getD_append_left_of_lt hi, List.all_cons, List.all_nil,
      Bool.and_true]
    cases z.getD w false <;> cases y.getD i false <;> decide
  | wire a =>
    simp only [gateClauses3, evalCNF3, evalClause3, mkBin3, evalLit, evalGate,
      getD_append_right_of_eq hy, List.all_cons, List.all_nil, Bool.and_true]
    cases z.getD w false <;> cases z.getD a false <;> decide
  | not a =>
    simp only [gateClauses3, evalCNF3, evalClause3, mkBin3, evalLit, evalGate,
      getD_append_right_of_eq hy, List.all_cons, List.all_nil, Bool.and_true]
    cases z.getD w false <;> cases z.getD a false <;> decide
  | and a b =>
    simp only [gateClauses3, evalCNF3, evalClause3, mkBin3, evalLit, evalGate,
      getD_append_right_of_eq hy, List.all_cons, List.all_nil, Bool.and_true]
    cases z.getD w false <;> cases z.getD a false <;> cases z.getD b false <;> decide
  | or a b =>
    simp only [gateClauses3, evalCNF3, evalClause3, mkBin3, evalLit, evalGate,
      getD_append_right_of_eq hy, List.all_cons, List.all_nil, Bool.and_true]
    cases z.getD w false <;> cases z.getD a false <;> cases z.getD b false <;> decide
/-- Tseitin validity 3-CNF for a gate list starting at offset `off`. -/
def tseitinValidAux (numY : ℕ) : ℕ → List Gate → List Clause3
  | _, [] => []
  | off, g :: gs => gateClauses3 numY off g ++ tseitinValidAux numY (off + 1) gs
/-- Tseitin validity 3-CNF for an entire circuit `gs` (`3 * gs.length` clauses). -/
def tseitinValidCNF3 (numY : ℕ) (gs : List Gate) : List Clause3 := tseitinValidAux numY 0 gs
/-- Exact clause count of `tseitinValidAux`. -/
theorem tseitinValidAux_length (numY : ℕ) :
    ∀ (off : ℕ) (gs : List Gate), (tseitinValidAux numY off gs).length = 3 * gs.length
  | _, [] => by simp [tseitinValidAux]
  | off, g :: gs => by
    simp only [tseitinValidAux, List.length_append, gateClauses3_length,
      tseitinValidAux_length numY (off + 1) gs, List.length_cons]
    omega
/-- Concatenation law for `tseitinValidAux`. -/
theorem tseitinValidAux_append (numY : ℕ) : ∀ (off : ℕ) (gs₁ gs₂ : List Gate), tseitinValidAux numY off (gs₁ ++ gs₂) =
        tseitinValidAux numY off gs₁ ++ tseitinValidAux numY (off + gs₁.length) gs₂
  | off, [], gs₂ => by simp [tseitinValidAux]
  | off, g :: gs₁, gs₂ => by
    simp only [List.cons_append, tseitinValidAux, List.append_assoc, List.length_cons]
    rw [tseitinValidAux_append numY (off + 1) gs₁ gs₂,
      show off + 1 + gs₁.length = off + (gs₁.length + 1) by omega]
private theorem evalCNF3_append (a : Word) (cs₁ cs₂ : List Clause3) :
    evalCNF3 a (cs₁ ++ cs₂) = (evalCNF3 a cs₁ && evalCNF3 a cs₂) := by
  simp [evalCNF3, List.all_append]
private theorem evalDNF3_append (a : Word) (cs₁ cs₂ : List Clause3) :
    evalDNF3 a (cs₁ ++ cs₂) = (evalDNF3 a cs₁ || evalDNF3 a cs₂) := by
  simp [evalDNF3, List.any_append]
private theorem evalCNF3_tseitinValidAux_iff (y : Word) {numY : ℕ} (hy : y.length = numY) :
    ∀ (gs : List Gate) (acc z : Word), GatesWf numY acc.length gs → z.length = acc.length + gs.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (evalCNF3 (y ++ z) (tseitinValidAux numY acc.length gs) = true ↔ z = evalGatesAux y acc gs)
  | [], acc, z, _, hzlen, hpre => by
    simp only [tseitinValidAux, evalCNF3, List.all_nil, evalGatesAux, true_iff]; apply List.ext_getElem
    · simpa using hzlen
    · intro i hi₁ hi₂
      have h := hpre i hi₂
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂, Option.getD_some] at h
      exact h
  | g :: gs, acc, z, ⟨hgwf, hgswf⟩, hzlen, hpre => by
    simp only [tseitinValidAux, evalCNF3_append, Bool.and_eq_true, evalGatesAux]
    rw [evalCNF3_gateClauses3_iff hy hgwf]
    have hgate : evalGate y z g = evalGate y acc g := evalGate_congr_lt hgwf hpre; rw [hgate]
    let acc' := acc ++ [evalGate y acc g]
    have hacc'Len : acc'.length = acc.length + 1 := by simp [acc']
    have hzlen' : z.length = acc'.length + gs.length := by rw [hacc'Len]; simp only [List.length_cons] at hzlen; omega
    have hgswf' : GatesWf numY acc'.length gs := by rwa [hacc'Len]
    constructor
    · rintro ⟨hzw, hrest⟩
      have hpre' : ∀ j < acc'.length, z.getD j false = acc'.getD j false := by
        intro j hj
        by_cases hlt : j < acc.length
        · rw [hpre j hlt]; simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have heq : j = acc.length := by omega
          subst heq; rw [hzw]; simp [acc', List.getD_eq_getElem?_getD]
      have hih := (evalCNF3_tseitinValidAux_iff y hy gs acc' z hgswf' hzlen' hpre').mp; rw [hacc'Len] at hih
      exact hih hrest
    · intro hzeq
      have hpre' : ∀ j < acc'.length, z.getD j false = acc'.getD j false := by
        intro j hj; rw [hzeq, evalGatesAux_getD_prefix y acc' gs hj]
      have hzw : z.getD acc.length false = evalGate y acc g := by
        have h := hpre' acc.length (by omega); simpa [acc', List.getD_eq_getElem?_getD] using h
      have hih := (evalCNF3_tseitinValidAux_iff y hy gs acc' z hgswf' hzlen' hpre').mpr hzeq; rw [hacc'Len] at hih
      exact ⟨hzw, hih⟩
/-- **Tseitin Wire-Uniqueness Theorem (`evalCNF3_tseitinValid_iff`):**
for any well-formed circuit `gs`, an auxiliary wire vector `z` of length `gs.length` satisfies
the Tseitin validity 3-CNF iff `z` equals the exact circuit wire trace `evalGates y gs`. -/
theorem evalCNF3_tseitinValid_iff {y z : Word} {numY : ℕ} {gs : List Gate}
    (hy : y.length = numY) (hz : z.length = gs.length) (hwf : GatesWf numY 0 gs) :
    evalCNF3 (y ++ z) (tseitinValidCNF3 numY gs) = true ↔ z = evalGates y gs := by
  exact evalCNF3_tseitinValidAux_iff y hy gs [] z hwf (by simpa using hz) (fun _ h => by cases h)
/-- **Odd-`k` Existential Tseitin 3-CNF:** `validGates ∧ outWire`. -/
def tseitinExistCNF3 (numY : ℕ) (gs : List Gate) : List Clause3 :=
  tseitinValidCNF3 numY gs ++ [mkUnit3 ⟨numY + (gs.length - 1), true⟩]
/-- **Even-`k` Universal Dual Tseitin 3-DNF:** `(⋁ ¬validGate) ∨ outWire`, i.e., `validGates → outWire`. -/
def tseitinUnivDNF3 (numY : ℕ) (gs : List Gate) : List Clause3 :=
  (tseitinValidCNF3 numY gs).map Clause3.neg ++ [mkUnit3 ⟨numY + (gs.length - 1), true⟩]
/-- **Odd-`k` Existential Tseitin Equivalence:** `evalCircuit y gs = true` iff there exists a
wire trace `z` satisfying the 3-CNF `tseitinExistCNF3 numY gs`. -/
theorem evalCircuit_iff_exists_tseitinCNF3 {y : Word} {numY : ℕ} {gs : List Gate}
    (hy : y.length = numY) (hwf : GatesWf numY 0 gs) :
    evalCircuit y gs = true ↔ ∃ z : Word, z.length = gs.length ∧
        evalCNF3 (y ++ z) (tseitinExistCNF3 numY gs) = true := by
  constructor
  · intro h
    refine ⟨evalGates y gs, evalGates_length y gs, ?_⟩
    simp only [tseitinExistCNF3, evalCNF3_append, Bool.and_eq_true]
    refine ⟨(evalCNF3_tseitinValid_iff hy (evalGates_length y gs) hwf).mpr rfl, ?_⟩
    simp only [evalCNF3, evalClause3, mkUnit3, evalLit, getD_append_right_of_eq hy,
      List.all_cons, List.all_nil, Bool.and_true]
    simpa [evalCircuit] using h
  · rintro ⟨z, hz, hcnf⟩; simp only [tseitinExistCNF3, evalCNF3_append, Bool.and_eq_true] at hcnf
    have hzeq := (evalCNF3_tseitinValid_iff hy hz hwf).mp hcnf.1; have hout := hcnf.2
    simp only [evalCNF3, evalClause3, mkUnit3, evalLit, getD_append_right_of_eq hy,
      List.all_cons, List.all_nil, Bool.and_true, Bool.or_self, beq_true] at hout
    rw [hzeq] at hout; exact hout
/-- **Even-`k` Universal Dual Tseitin Equivalence:** `evalCircuit y gs = true` iff EVERY wire
vector `z` satisfies the 3-DNF `tseitinUnivDNF3 numY gs` (`validGates → outWire`). -/
theorem evalCircuit_iff_forall_tseitinDNF3 {y : Word} {numY : ℕ} {gs : List Gate}
    (hy : y.length = numY) (hwf : GatesWf numY 0 gs) :
    evalCircuit y gs = true ↔ ∀ z : Word, z.length = gs.length →
        evalDNF3 (y ++ z) (tseitinUnivDNF3 numY gs) = true := by
  constructor
  · intro h z hz; simp only [tseitinUnivDNF3, evalDNF3_append, evalDNF3_map_neg, Bool.or_eq_true]
    by_cases hv : evalCNF3 (y ++ z) (tseitinValidCNF3 numY gs) = true
    · right
      have hzeq := (evalCNF3_tseitinValid_iff hy hz hwf).mp hv
      simp only [evalDNF3, evalCube3, mkUnit3, evalLit, getD_append_right_of_eq hy,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_self, beq_true]
      rw [hzeq]; exact h
    · left; simp [hv]
  · intro hall
    have hres := hall (evalGates y gs) (evalGates_length y gs)
    have hval : evalCNF3 (y ++ evalGates y gs) (tseitinValidCNF3 numY gs) = true :=
      (evalCNF3_tseitinValid_iff hy (evalGates_length y gs) hwf).mpr rfl
    rw [tseitinUnivDNF3, evalDNF3_append, evalDNF3_map_neg, hval] at hres
    simp only [Bool.not_true, Bool.false_or, evalDNF3, evalCube3, mkUnit3, evalLit,
      getD_append_right_of_eq hy, List.any_cons, List.any_nil, Bool.or_false, Bool.and_self,
      beq_true] at hres
    exact hres


/-! ### Arithmetic, Environment-Clamping, Pairing, and Padding Helpers -/
/-- Predicate asserting a `PolyNatExpr` contains no `loopVar` references (so its value depends only
on `inputLen`, never on loop indices). -/
def noLoopVarsExpr : PolyNatExpr → Prop
  | .const _ => True
  | .inputLen => True
  | .loopVar _ => False
  | .add a b => noLoopVarsExpr a ∧ noLoopVarsExpr b
  | .mul a b => noLoopVarsExpr a ∧ noLoopVarsExpr b
  | .sub a b => noLoopVarsExpr a ∧ noLoopVarsExpr b
  | .div a b => noLoopVarsExpr a ∧ noLoopVarsExpr b
  | .mod a b => noLoopVarsExpr a ∧ noLoopVarsExpr b
  | .bitLen a => noLoopVarsExpr a
/-- Auxiliary arithmetic/word lemma `noLoopVarsExpr_eval_eq`. -/
theorem noLoopVarsExpr_eval_eq {e : PolyNatExpr} (he : noLoopVarsExpr e) (n : ℕ)
    (env₁ env₂ : List ℕ) : e.eval n env₁ = e.eval n env₂ := by
  induction e with
  | const _ => rfl
  | inputLen => rfl
  | loopVar _ => exact he.elim
  | add _ _ iha ihb => simp [PolyNatExpr.eval, iha he.1, ihb he.2]
  | mul _ _ iha ihb => simp [PolyNatExpr.eval, iha he.1, ihb he.2]
  | sub _ _ iha ihb => simp [PolyNatExpr.eval, iha he.1, ihb he.2]
  | div _ _ iha ihb => simp [PolyNatExpr.eval, iha he.1, ihb he.2]
  | mod _ _ iha ihb => simp [PolyNatExpr.eval, iha he.1, ihb he.2]
  | bitLen _ iha => simp [PolyNatExpr.eval, iha he]
/-- Auxiliary arithmetic/word lemma `noLoopVarsExpr_shift`. -/
theorem noLoopVarsExpr_shift {e : PolyNatExpr} (he : noLoopVarsExpr e) (k : ℕ) : noLoopVarsExpr (e.shift k) := by
  induction e with
  | const _ => trivial
  | inputLen => trivial
  | loopVar _ => exact he.elim
  | add _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | mul _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | sub _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | div _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | mod _ _ iha ihb => exact ⟨iha he.1, ihb he.2⟩
  | bitLen _ iha => exact iha he
/-- Iterated product `e ^ d` as a `PolyNatExpr`. -/
def powPolyExpr (e : PolyNatExpr) : ℕ → PolyNatExpr
  | 0 => .const 1
  | d + 1 => .mul e (powPolyExpr e d)
/-- Auxiliary arithmetic/word lemma `eval_powPolyExpr`. -/
theorem eval_powPolyExpr (e : PolyNatExpr) (d n : ℕ) (env : List ℕ) :
    (powPolyExpr e d).eval n env = (e.eval n env) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [powPolyExpr, PolyNatExpr.eval, ih, pow_succ']
/-- Auxiliary arithmetic/word lemma `noLoopVars_powPolyExpr`. -/
theorem noLoopVars_powPolyExpr {e : PolyNatExpr} (he : noLoopVarsExpr e) : ∀ d : ℕ, noLoopVarsExpr (powPolyExpr e d)
  | 0 => trivial
  | d + 1 => ⟨he, noLoopVars_powPolyExpr he d⟩
/-- Translates a `PolyBound` applied to `arg` into a `PolyNatExpr`. -/
def polyBoundToExpr (pb : PolyBound) (arg : PolyNatExpr) : PolyNatExpr :=
  .mul (.const pb.coeff) (powPolyExpr (.add arg (.const 1)) pb.deg)
/-- Auxiliary arithmetic/word lemma `eval_polyBoundToExpr`. -/
theorem eval_polyBoundToExpr (pb : PolyBound) (arg : PolyNatExpr) (n : ℕ) (env : List ℕ) :
    (polyBoundToExpr pb arg).eval n env = pb.eval (arg.eval n env) := by
  simp [polyBoundToExpr, PolyBound.eval, PolyNatExpr.eval, eval_powPolyExpr]
/-- Auxiliary arithmetic/word lemma `noLoopVars_polyBoundToExpr`. -/
theorem noLoopVars_polyBoundToExpr (pb : PolyBound) {arg : PolyNatExpr}
    (ha : noLoopVarsExpr arg) : noLoopVarsExpr (polyBoundToExpr pb arg) := by
  exact ⟨trivial, noLoopVars_powPolyExpr (show noLoopVarsExpr (.add arg (.const 1)) from ⟨ha, trivial⟩) pb.deg⟩
/-- Clamps `loopVar i` to `0` when `d = some k` and `k ≤ i` (representing the reset environment
inside `WordProg.comp` / `BoolProg.comp`). -/
def clampExpr (d : Option ℕ) : PolyNatExpr → PolyNatExpr
  | .const c => .const c
  | .inputLen => .inputLen
  | .loopVar i => match d with
    | none => .loopVar i
    | some k => if i < k then .loopVar i else .const 0
  | .add a b => .add (clampExpr d a) (clampExpr d b)
  | .mul a b => .mul (clampExpr d a) (clampExpr d b)
  | .sub a b => .sub (clampExpr d a) (clampExpr d b)
  | .div a b => .div (clampExpr d a) (clampExpr d b)
  | .mod a b => .mod (clampExpr d a) (clampExpr d b)
  | .bitLen a => .bitLen (clampExpr d a)
/-- Clamps `loopVar` references inside a `PolyNatBool`. -/
def clampBool (d : Option ℕ) : PolyNatBool → PolyNatBool
  | .const v => .const v
  | .lt a b => .lt (clampExpr d a) (clampExpr d b)
  | .eq a b => .eq (clampExpr d a) (clampExpr d b)
  | .testBit a b => .testBit (clampExpr d a) (clampExpr d b)
  | .not p => .not (clampBool d p)
  | .and p q => .and (clampBool d p) (clampBool d q)
  | .or p q => .or (clampBool d p) (clampBool d q)
/-- Environment projection matching `clampExpr d`: `none` keeps `env`; `some k` takes `k` entries. -/
def envView : Option ℕ → List ℕ → List ℕ
  | none, env => env
  | some k, env => env.take k
/-- Auxiliary arithmetic/word lemma `getD_envView`. -/
theorem getD_envView (d : Option ℕ) (env : List ℕ) (i : ℕ) : (envView d env).getD i 0 = match d with
      | none => env.getD i 0
      | some k => if i < k then env.getD i 0 else 0 := by
  cases d with
  | none => rfl
  | some k =>
    simp only [envView, List.getD_eq_getElem?_getD, List.getElem?_take]
    split_ifs <;> rfl
/-- Auxiliary arithmetic/word lemma `eval_clampExpr`. -/
theorem eval_clampExpr (d : Option ℕ) (e : PolyNatExpr) (n : ℕ) (env : List ℕ) :
    (clampExpr d e).eval n env = e.eval n (envView d env) := by
  induction e with
  | const c => rfl
  | inputLen => rfl
  | loopVar i =>
    simp only [PolyNatExpr.eval]; rw [getD_envView]
    cases d with
    | none => rfl
    | some k => simp only [clampExpr]; split_ifs <;> rfl
  | add a b iha ihb => simp [clampExpr, PolyNatExpr.eval, iha, ihb]
  | mul a b iha ihb => simp [clampExpr, PolyNatExpr.eval, iha, ihb]
  | sub a b iha ihb => simp [clampExpr, PolyNatExpr.eval, iha, ihb]
  | div a b iha ihb => simp [clampExpr, PolyNatExpr.eval, iha, ihb]
  | mod a b iha ihb => simp [clampExpr, PolyNatExpr.eval, iha, ihb]
  | bitLen a iha => simp [clampExpr, PolyNatExpr.eval, iha]
/-- Auxiliary arithmetic/word lemma `eval_clampBool`. -/
theorem eval_clampBool (d : Option ℕ) (b : PolyNatBool) (n : ℕ) (env : List ℕ) :
    (clampBool d b).eval n env = b.eval n (envView d env) := by
  induction b with
  | const v => rfl
  | lt a b => simp [clampBool, PolyNatBool.eval, eval_clampExpr]
  | eq a b => simp [clampBool, PolyNatBool.eval, eval_clampExpr]
  | testBit a b => simp [clampBool, PolyNatBool.eval, eval_clampExpr]
  | not p ih => simp [clampBool, PolyNatBool.eval, ih]
  | and p q ihp ihq => simp [clampBool, PolyNatBool.eval, ihp, ihq]
  | or p q ihp ihq => simp [clampBool, PolyNatBool.eval, ihp, ihq]
/-- Auxiliary arithmetic/word lemma `envView_map_succ`. -/
theorem envView_map_succ (d : Option ℕ) (i : ℕ) (env : List ℕ) :
    envView (d.map (· + 1)) (i :: env) = i :: envView d env := by
  cases d <;> rfl
/-- Auxiliary arithmetic/word lemma `maxEnv_take_le`. -/
theorem maxEnv_take_le : ∀ (k : ℕ) (env : List ℕ), maxEnv (env.take k) ≤ maxEnv env
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.zero_le _
  | k + 1, a :: as => max_le_max_left a (maxEnv_take_le k as)

/-- Characterization predicate: `k` is the valid pairing header length of `w`. -/
def isPairAt (w : Word) (k : ℕ) : Prop :=
  2 * k + 1 ≤ w.length ∧ w.getD k false = false ∧ ∀ j < k, w.getD j false = true
/-- Auxiliary arithmetic/word lemma `countLeadingTrue_eq_of_isPairAt`. -/
theorem countLeadingTrue_eq_of_isPairAt {w : Word} {k : ℕ} (hk : k < w.length) (hfalse : w.getD k false = false)
    (htrue : ∀ j < k, w.getD j false = true) :
    countLeadingTrue w = some (k, w.drop (k + 1)) := by
  have hw : w = List.replicate k true ++ false :: w.drop (k + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi₁ hi₂
      by_cases hik : i < k
      · have ht := htrue i hik
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at ht
        simp [ht, List.getElem_append_left (by simp [hik] : i < (List.replicate k true).length)]
      · by_cases heq : i = k
        · subst heq; simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at hfalse
          simp [hfalse, List.getElem_append_right (by simp : (List.replicate i true).length ≤ i)]
        · have hgt : k < i := by omega
          have hge : (List.replicate k true).length ≤ i := by simp; omega
          rw [List.getElem_append_right hge]
          have hpos : ∃ d, i - (List.replicate k true).length = d + 1 := ⟨i - k - 1, by simp; omega⟩
          rcases hpos with ⟨d, hd⟩
          simp only [hd, List.getElem_cons_succ, List.getElem_drop]; congr 1; simp at hd; omega
  conv_lhs => rw [hw]
  exact countLeadingTrue_replicate k (w.drop (k + 1))
/-- Auxiliary arithmetic/word lemma `unpairWord_eq_some_iff_isPairAt`. -/
theorem unpairWord_eq_some_iff_isPairAt (w : Word) (k : ℕ) :
    (∃ u v, unpairWord w = some (u, v) ∧ u.length = k) ↔ isPairAt w k := by
  constructor
  · rintro ⟨u, v, hu, rfl⟩
    have hw := unpairWord_sound hu
    have hlen : w.length = 2 * u.length + 1 + v.length := by rw [hw, pairWord_length]
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · rw [hw, pairWord, List.getD_eq_getElem?_getD]; simp only [List.append_assoc, List.singleton_append]
      rw [List.getElem?_append_right (by simp : (List.replicate u.length true).length ≤ u.length)]
      simp
    · rw [hw, pairWord, List.getD_eq_getElem?_getD]; simp only [List.append_assoc]
      rw [List.getElem?_append_left (by simp [hj] : j < (List.replicate u.length true).length),
        List.getElem?_eq_getElem (by simp [hj] : j < (List.replicate u.length true).length)]
      simp
  · rintro ⟨hlen, hfalse, htrue⟩
    have hc := countLeadingTrue_eq_of_isPairAt (by omega) hfalse htrue
    refine ⟨(w.drop (k + 1)).take k, (w.drop (k + 1)).drop k, ?_, ?_⟩
    · simp only [unpairWord, hc, List.length_drop, show k ≤ w.length - (k + 1) by omega, ↓reduceIte]
    · simp only [List.length_take, List.length_drop]; omega
/-- Auxiliary arithmetic/word lemma `isPairAt_unique`. -/
theorem isPairAt_unique {w : Word} {k₁ k₂ : ℕ} (h₁ : isPairAt w k₁) (h₂ : isPairAt w k₂) : k₁ = k₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := h₂.2.2 k₁ hlt; rw [h₁.2.1] at this; cases this
  · have := h₁.2.2 k₂ hgt; rw [h₂.2.1] at this; cases this
/-- Auxiliary arithmetic/word lemma `fstWord_of_isPairAt`. -/
theorem fstWord_of_isPairAt {w : Word} {k : ℕ} (h : isPairAt w k) :
    (fstWord w).length = k ∧ ∀ i < k, (fstWord w).getD i false = w.getD (k + 1 + i) false := by
  rcases h with ⟨hlen, hfalse, htrue⟩
  have hc := countLeadingTrue_eq_of_isPairAt (by omega) hfalse htrue
  have hu : unpairWord w = some ((w.drop (k + 1)).take k, (w.drop (k + 1)).drop k) := by
    simp only [unpairWord, hc, List.length_drop, show k ≤ w.length - (k + 1) by omega, ↓reduceIte]
  simp only [fstWord, hu, List.length_take, List.length_drop]
  refine ⟨by omega, fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
/-- Auxiliary arithmetic/word lemma `sndWord_of_isPairAt`. -/
theorem sndWord_of_isPairAt {w : Word} {k : ℕ} (h : isPairAt w k) : (sndWord w).length = w.length - (2 * k + 1) ∧
    ∀ i : ℕ, (sndWord w).getD i false = w.getD (2 * k + 1 + i) false := by
  rcases h with ⟨hlen, hfalse, htrue⟩
  have hc := countLeadingTrue_eq_of_isPairAt (by omega) hfalse htrue
  have hu : unpairWord w = some ((w.drop (k + 1)).take k, (w.drop (k + 1)).drop k) := by
    simp only [unpairWord, hc, List.length_drop, show k ≤ w.length - (k + 1) by omega, ↓reduceIte]
  simp only [sndWord, hu, List.drop_drop, List.length_drop]
  refine ⟨by omega, fun i => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show k + 1 + k + i = 2 * k + 1 + i by omega]

/-- Auxiliary arithmetic/word lemma `bitsToNat_lt_two_pow`. -/
theorem bitsToNat_lt_two_pow : ∀ u : Word, bitsToNat u < 2 ^ u.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs; simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega
/-- Auxiliary arithmetic/word lemma `testBit_bitsToNat`. -/
theorem testBit_bitsToNat : ∀ (u : Word) (r : ℕ), (bitsToNat u).testBit r = u.getD r false
  | [], r => by simp [bitsToNat]
  | b :: bs, 0 => by cases b <;> simp [bitsToNat, Nat.testBit_zero]
  | b :: bs, r + 1 => by
    have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
      cases b
      · simp
      · simp only [↓reduceIte]; omega
    simp only [bitsToNat, Nat.testBit_succ, hdiv, testBit_bitsToNat bs r,
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
/-- Auxiliary arithmetic/word lemma `bitsToNat_eq_iff`. -/
theorem bitsToNat_eq_iff {u : Word} {L j : ℕ} (huL : u.length ≤ L) :
    bitsToNat u = j ↔ Nat.size j ≤ u.length ∧ ∀ r < L, u.getD r false = j.testBit r := by
  constructor
  · rintro rfl
    refine ⟨Nat.size_le.mpr (bitsToNat_lt_two_pow u), fun r _ => (testBit_bitsToNat u r).symm⟩
  · rintro ⟨hsz, hbits⟩
    have hjlt : j < 2 ^ u.length := Nat.size_le.mp hsz; apply Nat.eq_of_testBit_eq; intro r; rw [testBit_bitsToNat]
    by_cases hr : r < u.length
    · exact hbits r (by omega)
    · have hnone : u.getD r false = false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : u.length ≤ r)]
      rw [hnone]
      exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hjlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm
/-- Auxiliary arithmetic/word lemma `decodePad_bit_spec`. -/
theorem decodePad_bit_spec (u : Word) :
    (∀ j : ℕ, j < (decodePad u).length ↔ ∃ r, j < r ∧ r < u.length ∧ u.getD r false = true) ∧
    (∀ j : ℕ, (decodePad u).getD j false = (decide (j < (decodePad u).length) && u.getD j false)) := by
  have hstrip : ∀ xs : Word,
      (∀ j : ℕ, j < (stripPadRev xs).length ↔ ∃ r, j < r ∧ r < xs.length ∧ xs.reverse.getD r false = true) ∧
      (∀ j < (stripPadRev xs).length, (stripPadRev xs).getD j false = xs.reverse.getD j false) := by
    intro xs
    induction xs with
    | nil => refine ⟨fun j => by simp [stripPadRev], fun j hj => by simp [stripPadRev] at hj⟩
    | cons b rs ih =>
      cases b
      · simp only [stripPadRev, List.reverse_cons, List.length_cons]
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · rw [ih.1 j]
          constructor
          · rintro ⟨r, hjr, hrl, htr⟩
            refine ⟨r, hjr, by omega, ?_⟩
            simpa [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hrl] : r < rs.reverse.length)] using htr
          · rintro ⟨r, hjr, hrl, htr⟩
            by_cases hlast : r = rs.length
            · subst hlast; simp [List.getD_eq_getElem?_getD] at htr
            · refine ⟨r, hjr, by omega, ?_⟩
              simpa [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp; omega : r < rs.reverse.length)] using htr
        · have hjlt : j < rs.length := by
            have := (ih.1 j).mp hj; rcases this with ⟨r, _, _, _⟩; omega
          rw [ih.2 j hj]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hjlt] : j < rs.reverse.length)]
      · simp only [stripPadRev, List.reverse_cons, List.length_reverse, List.length_cons]
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · constructor
          · intro hj
            refine ⟨rs.length, hj, by omega, ?_⟩
            simp [List.getD_eq_getElem?_getD]
          · rintro ⟨r, hjr, hrl, _⟩; omega
        · simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hj] : j < rs.reverse.length)]
  have hs := hstrip u.reverse; simp only [List.reverse_reverse, List.length_reverse] at hs
  refine ⟨hs.1, fun j => ?_⟩
  by_cases hj : j < (decodePad u).length
  · simp only [hj, decide_true, Bool.true_and]; exact hs.2 j hj
  · simp only [hj, decide_false, Bool.false_and]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (decodePad u).length ≤ j)]


/-- Fixed-width encoding of a single literal (`W + 1` bits: polarity followed by `W`-bit index). -/
def encodeLit (W : ℕ) (l : Literal) : Word := l.pos :: natToBits W l.varIdx
/-- Exact bit-length of `encodeLit W l`. -/
@[simp] theorem encodeLit_length (W : ℕ) (l : Literal) : (encodeLit W l).length = W + 1 := by simp [encodeLit]
/-- Fixed-width encoding of a 3-literal clause/cube (`3 * (W + 1)` bits). -/
def encodeClause3 (W : ℕ) (c : Clause3) : Word := encodeLit W c.l₁ ++ encodeLit W c.l₂ ++ encodeLit W c.l₃
/-- Exact bit-length of `encodeClause3 W c`. -/
@[simp] theorem encodeClause3_length (W : ℕ) (c : Clause3) : (encodeClause3 W c).length = 3 * (W + 1) := by
  simp [encodeClause3]; omega
/-- Fixed-width encoding of a list of 3-clauses/cubes. -/
def encodeMatrix (W : ℕ) (cs : List Clause3) : Word := cs.flatMap (encodeClause3 W)
/-- Exact bit-length of `encodeMatrix W cs`. -/
theorem encodeMatrix_length (W : ℕ) (cs : List Clause3) : (encodeMatrix W cs).length = cs.length * (3 * (W + 1)) := by
  induction cs with
  | nil => simp [encodeMatrix]
  | cons c cs ih =>
    simp only [encodeMatrix, List.flatMap_cons, List.length_append, encodeClause3_length, List.length_cons] at ih ⊢
    rw [ih]; ring
/-- Decodes a single literal from `W + 1` bits. -/
def decodeLit (W : ℕ) (w : Word) : Literal :=
  match w with
  | [] => ⟨0, false⟩
  | p :: bs => ⟨bitsToNat (bs.take W), p⟩
/-- Decodes a 3-clause from `3 * (W + 1)` bits. -/
def decodeClause3 (W : ℕ) (w : Word) : Clause3 :=
  let s := W + 1
  ⟨decodeLit W (w.take s), decodeLit W ((w.drop s).take s), decodeLit W ((w.drop (2 * s)).take s)⟩
/-- Decodes `C` fixed-width 3-clauses from a body word. -/
def decodeMatrix (W : ℕ) : ℕ → Word → List Clause3
  | 0, _ => []
  | c + 1, w =>
    let cw := 3 * (W + 1)
    decodeClause3 W (w.take cw) :: decodeMatrix W c (w.drop cw)


/-! ## Section 3: Uniform `GateTemplate` Circuit Families and `WordProg` Tseitin Emitters -/
/-- Substitutes `PolyNatExpr.inputLen` with a given `PolyNatExpr` `rep`. -/
def substLenExpr (rep : PolyNatExpr) : PolyNatExpr → PolyNatExpr
  | .const c => .const c
  | .inputLen => rep
  | .loopVar i => .loopVar i
  | .add a b => .add (substLenExpr rep a) (substLenExpr rep b)
  | .mul a b => .mul (substLenExpr rep a) (substLenExpr rep b)
  | .sub a b => .sub (substLenExpr rep a) (substLenExpr rep b)
  | .div a b => .div (substLenExpr rep a) (substLenExpr rep b)
  | .mod a b => .mod (substLenExpr rep a) (substLenExpr rep b)
  | .bitLen a => .bitLen (substLenExpr rep a)
/-- Substitutes `PolyNatExpr.inputLen` in a `PolyNatBool`. -/
def substLenBool (rep : PolyNatExpr) : PolyNatBool → PolyNatBool
  | .const v => .const v
  | .lt a b => .lt (substLenExpr rep a) (substLenExpr rep b)
  | .eq a b => .eq (substLenExpr rep a) (substLenExpr rep b)
  | .testBit a b => .testBit (substLenExpr rep a) (substLenExpr rep b)
  | .not p => .not (substLenBool rep p)
  | .and p q => .and (substLenBool rep p) (substLenBool rep q)
  | .or p q => .or (substLenBool rep p) (substLenBool rep q)
/-- Evaluation law for `substLenExpr`. -/
@[simp] theorem eval_substLenExpr (rep e : PolyNatExpr) (n : ℕ) (env : List ℕ) :
    (substLenExpr rep e).eval n env = e.eval (rep.eval n env) env := by
  induction e with
  | const _ => rfl
  | inputLen => rfl
  | loopVar _ => rfl
  | add _ _ iha ihb => simp [substLenExpr, PolyNatExpr.eval, iha, ihb]
  | mul _ _ iha ihb => simp [substLenExpr, PolyNatExpr.eval, iha, ihb]
  | sub _ _ iha ihb => simp [substLenExpr, PolyNatExpr.eval, iha, ihb]
  | div _ _ iha ihb => simp [substLenExpr, PolyNatExpr.eval, iha, ihb]
  | mod _ _ iha ihb => simp [substLenExpr, PolyNatExpr.eval, iha, ihb]
  | bitLen _ iha => simp [substLenExpr, PolyNatExpr.eval, iha]
/-- Evaluation law for `substLenBool`. -/
@[simp] theorem eval_substLenBool (rep : PolyNatExpr) (b : PolyNatBool) (n : ℕ) (env : List ℕ) :
    (substLenBool rep b).eval n env = b.eval (rep.eval n env) env := by
  induction b with
  | const _ => rfl
  | lt _ _ => simp [substLenBool, PolyNatBool.eval]
  | eq _ _ => simp [substLenBool, PolyNatBool.eval]
  | testBit _ _ => simp [substLenBool, PolyNatBool.eval]
  | not _ ih => simp [substLenBool, PolyNatBool.eval, ih]
  | and _ _ ihp ihq => simp [substLenBool, PolyNatBool.eval, ihp, ihq]
  | or _ _ ihp ihq => simp [substLenBool, PolyNatBool.eval, ihp, ihq]
/-- A single parameterized gate in a uniform circuit template. -/
inductive LeafGate : Type where
  /- Constant Boolean gate. -/
  | const : Bool → LeafGate
  /- Hardwired bit of the fixed input word `x[idx]`. -/
  | xBit : PolyNatExpr → LeafGate
  /- Quantified variable wire `y[idx]`. -/
  | yBit : PolyNatExpr → LeafGate
  /- Copy prior gate wire `z[w]`. -/
  | wire : PolyNatExpr → LeafGate
  /- Negation of prior gate wire `z[w]`. -/
  | not : PolyNatExpr → LeafGate
  /- Conjunction of prior gate wires `z[w₁]` and `z[w₂]`. -/
  | and : PolyNatExpr → PolyNatExpr → LeafGate
  /- Disjunction of prior gate wires `z[w₁]` and `z[w₂]`. -/
  | or : PolyNatExpr → PolyNatExpr → LeafGate
  /- Constant bit `(natToBits W v).getD idx false` computed uniformly from `PolyNatExpr`s. -/
  | natBit : PolyNatExpr → PolyNatExpr → PolyNatExpr → LeafGate
  /- Compile-time branch between two single gates. -/
  | cond : PolyNatBool → LeafGate → LeafGate → LeafGate
  deriving DecidableEq
/-- A uniform polynomial-size Boolean circuit family template. -/
inductive GateTemplate : Type where
  /- Empty gate sequence (0 gates). -/
  | empty : GateTemplate
  /- Single parameterized gate (1 gate). -/
  | leaf : LeafGate → GateTemplate
  /- Sequential concatenation of two templates. -/
  | seq : GateTemplate → GateTemplate → GateTemplate
  /- Bounded loop over `i ∈ [0, bound)`, each iteration emitting `bodySize` gates. -/
  | repeatLoop : PolyNatExpr → PolyNatExpr → GateTemplate → GateTemplate
  deriving DecidableEq
/-- Shifts all `loopVar` indices in a `LeafGate` up by `k`. -/
def LeafGate.shift (k : ℕ) : LeafGate → LeafGate
  | .const b => .const b
  | .xBit i => .xBit (i.shift k)
  | .yBit i => .yBit (i.shift k)
  | .wire a => .wire (a.shift k)
  | .not a => .not (a.shift k)
  | .and a b => .and (a.shift k) (b.shift k)
  | .or a b => .or (a.shift k) (b.shift k)
  | .natBit W v i => .natBit (W.shift k) (v.shift k) (i.shift k)
  | .cond c g₁ g₂ => .cond (c.shift k) (g₁.shift k) (g₂.shift k)
/-- Instantiates a `LeafGate` into a concrete `Gate` given fixed input `x` and loop `env`. -/
def LeafGate.instantiate (g : LeafGate) (x : Word) (env : List ℕ) : Gate :=
  match g with
  | .const b => .const b
  | .xBit i => .const (x.getD (i.eval x.length env) false)
  | .yBit i => .yInput (i.eval x.length env)
  | .wire a => .wire (a.eval x.length env)
  | .not a => .not (a.eval x.length env)
  | .and a b => .and (a.eval x.length env) (b.eval x.length env)
  | .or a b => .or (a.eval x.length env) (b.eval x.length env)
  | .natBit W v i => .const ((natToBits (W.eval x.length env) (v.eval x.length env)).getD (i.eval x.length env) false)
  | .cond c g₁ g₂ =>
    if c.eval x.length env then g₁.instantiate x env else g₂.instantiate x env
/-- Syntactic gate count of a `GateTemplate`. -/
def GateTemplate.size : GateTemplate → PolyNatExpr
  | .empty => .const 0
  | .leaf _ => .const 1
  | .seq t₁ t₂ => .add t₁.size t₂.size
  | .repeatLoop b bs _ => .mul b bs
/-- Instantiates a `GateTemplate` into a concrete `List Gate` for fixed input `x` and `env`. -/
def GateTemplate.instantiate : GateTemplate → Word → List ℕ → List Gate
  | .empty, _, _ => []
  | .leaf g, x, env => [g.instantiate x env]
  | .seq t₁ t₂, x, env => t₁.instantiate x env ++ t₂.instantiate x env
  | .repeatLoop b _ body, x, env => (List.range (b.eval x.length env)).flatMap fun i => body.instantiate x (i :: env)
/-- Constant-per-iteration size invariant on `GateTemplate` loops. -/
def GateTemplate.SizeValid : GateTemplate → Prop
  | .empty => True
  | .leaf _ => True
  | .seq t₁ t₂ => t₁.SizeValid ∧ t₂.SizeValid
  | .repeatLoop _ bs body => body.SizeValid ∧ ∀ (n i : ℕ) (env : List ℕ), body.size.eval n (i :: env) = bs.eval n env
/-- Under `SizeValid`, the number of instantiated gates equals `t.size.eval x.length env`. -/
theorem GateTemplate.instantiate_length : ∀ (t : GateTemplate), t.SizeValid → ∀ (x : Word) (env : List ℕ),
      (t.instantiate x env).length = t.size.eval x.length env
  | .empty, _, _, _ => rfl
  | .leaf _, _, _, _ => rfl
  | .seq t₁ t₂, ⟨h₁, h₂⟩, x, env => by
    simp only [instantiate, List.length_append, size, PolyNatExpr.eval,
      instantiate_length t₁ h₁ x env, instantiate_length t₂ h₂ x env]
  | .repeatLoop b bs body, ⟨hb, hsz⟩, x, env => by
    simp only [instantiate, size, PolyNatExpr.eval, List.length_flatMap]
    have hmap : (List.range (b.eval x.length env)).map
        (fun i => (body.instantiate x (i :: env)).length) =
        List.replicate (b.eval x.length env) (bs.eval x.length env) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
          instantiate_length body hb x (i :: env), hsz x.length i env]
    rw [hmap]
    have hrep : ∀ m v : ℕ, (List.replicate m v).sum = m * v := by
      intro m v; induction m with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    exact hrep _ _
/-- `WordProg` emitting a single fixed-width literal (`W + 1` bits). -/
def emitLitProg (W idx : PolyNatExpr) (pol : Bool) : WordProg := .cons pol (.natBits W idx)
/-- `WordProg` emitting a single fixed-width 3-literal clause/cube (`3 * (W + 1)` bits). -/
def emitClause3Prog (W i₁ i₂ i₃ : PolyNatExpr) (p₁ p₂ p₃ : Bool) : WordProg :=
  .append (.append (emitLitProg W i₁ p₁) (emitLitProg W i₂ p₂)) (emitLitProg W i₃ p₃)
/-- `WordProg` emitting the 3 fixed-width Tseitin clauses (when `neg = false`) or 3 negated
Tseitin cubes (when `neg = true`) for a `LeafGate` at wire `w` with `numY` input variables. -/
def LeafGate.emitTseitin (neg : Bool) (numY w W : PolyNatExpr) : LeafGate → WordProg
  | .const b =>
    let v := .add numY w; let p := if neg then !b else b; let c := emitClause3Prog W v v v p p p
    .append (.append c c) c
  | .xBit idx =>
    let v := .add numY w; let pT := if neg then false else true; let pF := if neg then true else false
    let cT := emitClause3Prog W v v v pT pT pT; let cF := emitClause3Prog W v v v pF pF pF
    .ite (.bitAt .id (.unaryExpr idx)) (.append (.append cT cT) cT) (.append (.append cF cF) cF)
  | .yBit idx =>
    let v := .add numY w; let pF := if neg then true else false; let pT := if neg then false else true
    let c1 := emitClause3Prog W v idx idx pF pT pT; let c2 := emitClause3Prog W v idx idx pT pF pF
    .append (.append c1 c2) c2
  | .wire a =>
    let v := .add numY w; let va := .add numY a; let pF := if neg then true else false
    let pT := if neg then false else true; let c1 := emitClause3Prog W v va va pF pT pT
    let c2 := emitClause3Prog W v va va pT pF pF
    .append (.append c1 c2) c2
  | .not a =>
    let v := .add numY w; let va := .add numY a; let pF := if neg then true else false
    let pT := if neg then false else true; let c1 := emitClause3Prog W v va va pF pF pF
    let c2 := emitClause3Prog W v va va pT pT pT
    .append (.append c1 c2) c2
  | .and a b =>
    let v := .add numY w; let va := .add numY a; let vb := .add numY b; let pF := if neg then true else false
    let pT := if neg then false else true; let c1 := emitClause3Prog W v va va pF pT pT
    let c2 := emitClause3Prog W v vb vb pF pT pT; let c3 := emitClause3Prog W v va vb pT pF pF
    .append (.append c1 c2) c3
  | .or a b =>
    let v := .add numY w; let va := .add numY a; let vb := .add numY b; let pF := if neg then true else false
    let pT := if neg then false else true; let c1 := emitClause3Prog W v va va pT pF pF
    let c2 := emitClause3Prog W v vb vb pT pF pF; let c3 := emitClause3Prog W v va vb pF pT pT
    .append (.append c1 c2) c3
  | .natBit Wv vv idx =>
    let v := .add numY w; let pT := if neg then false else true; let pF := if neg then true else false
    let cT := emitClause3Prog W v v v pT pT pT; let cF := emitClause3Prog W v v v pF pF pF
    .ite (.bitAt (.natBits Wv vv) (.unaryExpr idx)) (.append (.append cT cT) cT) (.append (.append cF cF) cF)
  | .cond c g₁ g₂ => .ite (.natCmp c) (g₁.emitTseitin neg numY w W) (g₂.emitTseitin neg numY w W)
/-- `WordProg` emitting the exact fixed-width binary Tseitin 3-CNF (`neg = false`) or negated
Tseitin 3-DNF (`neg = true`) for an entire `GateTemplate`. -/
def GateTemplate.emitTseitin (neg : Bool) (numY base W : PolyNatExpr) : GateTemplate → WordProg
  | .empty => .const []
  | .leaf g => g.emitTseitin neg numY base W
  | .seq t₁ t₂ => .append (t₁.emitTseitin neg numY base W) (t₂.emitTseitin neg numY (.add base t₁.size) W)
  | .repeatLoop b bs body =>
    let wid := .mul (.mul (.const 9) bs) (.add W (.const 1))
    let iterBase := .add (base.shift 1) (.mul (.loopVar 0) (bs.shift 1))
    .flatMapFixed b wid (body.emitTseitin neg (numY.shift 1) iterBase (W.shift 1))
private theorem evalW_leaf_emitTseitin (neg : Bool) (numY w W : PolyNatExpr) (g : LeafGate)
    (x : Word) (env : List ℕ) :
    let cs := gateClauses3 (numY.eval x.length env) (w.eval x.length env) (g.instantiate x env)
    evalW (g.emitTseitin neg numY w W) x env =
      encodeMatrix (W.eval x.length env) (if neg then cs.map Clause3.neg else cs) := by
  induction g with
  | const b =>
    cases neg <;> cases b <;>
      simp [LeafGate.emitTseitin, LeafGate.instantiate, gateClauses3, emitClause3Prog,
        emitLitProg, encodeMatrix, encodeClause3, encodeLit, mkUnit3, Clause3.neg, Literal.neg,
        evalW, PolyNatExpr.eval]
  | xBit idx =>
    simp only [LeafGate.emitTseitin, LeafGate.instantiate, evalW, evalB_bitAt, List.length_replicate]
    cases hb : x.getD (idx.eval x.length env) false <;> cases neg <;>
      simp [gateClauses3, emitClause3Prog, emitLitProg, encodeMatrix, encodeClause3, encodeLit,
        mkUnit3, Clause3.neg, Literal.neg, evalW, PolyNatExpr.eval]
  | yBit idx =>
    cases neg <;>
      simp [LeafGate.emitTseitin, LeafGate.instantiate, gateClauses3, emitClause3Prog,
        emitLitProg, encodeMatrix, encodeClause3, encodeLit, mkBin3, Clause3.neg, Literal.neg,
        evalW, PolyNatExpr.eval]
  | wire a =>
    cases neg <;>
      simp [LeafGate.emitTseitin, LeafGate.instantiate, gateClauses3, emitClause3Prog,
        emitLitProg, encodeMatrix, encodeClause3, encodeLit, mkBin3, Clause3.neg, Literal.neg,
        evalW, PolyNatExpr.eval]
  | not a =>
    cases neg <;>
      simp [LeafGate.emitTseitin, LeafGate.instantiate, gateClauses3, emitClause3Prog,
        emitLitProg, encodeMatrix, encodeClause3, encodeLit, mkBin3, Clause3.neg, Literal.neg,
        evalW, PolyNatExpr.eval]
  | and a b =>
    cases neg <;>
      simp [LeafGate.emitTseitin, LeafGate.instantiate, gateClauses3, emitClause3Prog,
        emitLitProg, encodeMatrix, encodeClause3, encodeLit, mkBin3, Clause3.neg, Literal.neg,
        evalW, PolyNatExpr.eval]
  | or a b =>
    cases neg <;>
      simp [LeafGate.emitTseitin, LeafGate.instantiate, gateClauses3, emitClause3Prog,
        emitLitProg, encodeMatrix, encodeClause3, encodeLit, mkBin3, Clause3.neg, Literal.neg,
        evalW, PolyNatExpr.eval]
  | natBit Wv vv idx =>
    simp only [LeafGate.emitTseitin, LeafGate.instantiate, evalW, evalB_bitAt, List.length_replicate]
    cases hb : (natToBits (Wv.eval x.length env) (vv.eval x.length env)).getD
        (idx.eval x.length env) false <;> cases neg <;>
      simp [gateClauses3, emitClause3Prog, emitLitProg, encodeMatrix, encodeClause3, encodeLit,
        mkUnit3, Clause3.neg, Literal.neg, evalW, PolyNatExpr.eval]
  | cond c g₁ g₂ ih₁ ih₂ =>
    simp only [LeafGate.emitTseitin, LeafGate.instantiate, evalW, evalB]
    by_cases hc : c.eval x.length env = true
    · simp only [hc, ↓reduceIte]; exact ih₁
    · simp only [hc]; exact ih₂
private theorem tseitinValidAux_flatMap_range (numY base S : ℕ) (f : ℕ → List Gate) (hS : ∀ i, (f i).length = S) :
    ∀ n : ℕ, tseitinValidAux numY base ((List.range n).flatMap f) =
        (List.range n).flatMap fun i => tseitinValidAux numY (base + i * S) (f i)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton,
      tseitinValidAux_append, tseitinValidAux_flatMap_range numY base S f hS n]
    have hlen : ((List.range n).flatMap f).length = n * S := by
      rw [List.length_flatMap]
      have hmap : (List.range n).map (fun i => (f i).length) = List.replicate n S := by
        apply List.ext_getElem; · simp
        · intro i _ _; simp [hS]
      rw [hmap]
      clear hmap; induction n with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    rw [hlen]
/-- **Master Tseitin Emitter Theorem (`evalW_emitTseitin`):**
for every `SizeValid` `GateTemplate`, `t.emitTseitin` produces bit-for-bit the exact fixed-width
binary encoding of the Tseitin validity 3-CNF (`neg = false`) or its negated 3-DNF (`neg = true`). -/
theorem evalW_emitTseitin (neg : Bool) : ∀ (t : GateTemplate), t.SizeValid →
      ∀ (numY base W : PolyNatExpr) (x : Word) (env : List ℕ),
        let cs := tseitinValidAux (numY.eval x.length env) (base.eval x.length env)
          (t.instantiate x env)
        evalW (t.emitTseitin neg numY base W) x env =
          encodeMatrix (W.eval x.length env) (if neg then cs.map Clause3.neg else cs)
  | .empty, _, _, _, _, _, _ => by
    cases neg <;> simp [GateTemplate.emitTseitin, GateTemplate.instantiate, tseitinValidAux, encodeMatrix, evalW]
  | .leaf g, _, numY, base, W, x, env => by
    simpa [GateTemplate.emitTseitin, GateTemplate.instantiate, tseitinValidAux,
      List.append_nil] using evalW_leaf_emitTseitin neg numY base W g x env
  | .seq t₁ t₂, ⟨h₁, h₂⟩, numY, base, W, x, env => by
    have ih₁ := evalW_emitTseitin neg t₁ h₁ numY base W x env
    have ih₂ := evalW_emitTseitin neg t₂ h₂ numY (.add base t₁.size) W x env
    have hlen₁ := t₁.instantiate_length h₁ x env
    simp only [GateTemplate.emitTseitin, GateTemplate.instantiate, evalW,
      tseitinValidAux_append, hlen₁, ih₁, ih₂, PolyNatExpr.eval]
    cases neg <;> simp [encodeMatrix, List.map_append, List.flatMap_append]
  | .repeatLoop b bs body, ⟨hb, hsz⟩, numY, base, W, x, env => by
    simp only [GateTemplate.emitTseitin, GateTemplate.instantiate, evalW, PolyNatExpr.eval]
    have hlen : ∀ i : ℕ, (body.instantiate x (i :: env)).length = bs.eval x.length env := fun i => by
      rw [body.instantiate_length hb x (i :: env), hsz x.length i env]
    rw [tseitinValidAux_flatMap_range (numY.eval x.length env) (base.eval x.length env)
      (bs.eval x.length env) (fun i => body.instantiate x (i :: env)) hlen]
    have hiter : ∀ i : ℕ,
        fixWidth (9 * bs.eval x.length env * (W.eval x.length env + 1)) (evalW (body.emitTseitin neg (numY.shift 1)
            (.add (base.shift 1) (.mul (.loopVar 0) (bs.shift 1))) (W.shift 1)) x (i :: env)) =
        encodeMatrix (W.eval x.length env)
          (let cs := tseitinValidAux (numY.eval x.length env)
            (base.eval x.length env + i * bs.eval x.length env) (body.instantiate x (i :: env))
           if neg then cs.map Clause3.neg else cs) := by
      intro i; have ih := evalW_emitTseitin neg body hb (numY.shift 1)
        (.add (base.shift 1) (.mul (.loopVar 0) (bs.shift 1))) (W.shift 1) x (i :: env)
      simp only [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] at ih; rw [ih]
      apply fixWidth_eq_of_length; rw [encodeMatrix_length]
      have hcl : (tseitinValidAux (numY.eval x.length env) (base.eval x.length env + i * bs.eval x.length env)
          (body.instantiate x (i :: env))).length = 3 * bs.eval x.length env := by
        rw [tseitinValidAux_length, hlen i]
      cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, hcl] <;> ring
    have hcong : ((List.range (b.eval x.length env)).flatMap fun i =>
        fixWidth (9 * bs.eval x.length env * (W.eval x.length env + 1)) (evalW (body.emitTseitin neg (numY.shift 1)
            (.add (base.shift 1) (.mul (.loopVar 0) (bs.shift 1))) (W.shift 1)) x (i :: env))) =
        (List.range (b.eval x.length env)).flatMap fun i =>
          encodeMatrix (W.eval x.length env)
            (let cs := tseitinValidAux (numY.eval x.length env)
              (base.eval x.length env + i * bs.eval x.length env) (body.instantiate x (i :: env))
             if neg then cs.map Clause3.neg else cs) := by
      congr 1; funext i; exact hiter i
    rw [hcong]
    cases neg
    · simp [encodeMatrix, List.flatMap_assoc]
    · simp only [↓reduceIte, encodeMatrix, List.map_flatMap, List.flatMap_assoc]

/-! ## Section 4: Contiguous `BitBuf` Layouts, Combinators, and Uniform Circuit Compilation -/
/-- Wire layout for a bounded-capacity binary word inside a `GateTemplate`:
wires `[base, base + cap)` store `hasBit j = decide (j < |w|)` and wires
`[base + cap, base + 2 * cap)` store `bit j = w.getD j false`. -/
structure BufLayout where
  /- Starting gate-wire offset of the buffer. -/
  base : PolyNatExpr
  /- Compile-time capacity upper bound `L ≥ |w|`. -/
  cap : PolyNatExpr
  deriving DecidableEq
/-- Shifts a `BufLayout`'s wire expressions up by `k` de Bruijn loop levels. -/
def BufLayout.shift (k : ℕ) (b : BufLayout) : BufLayout := ⟨b.base.shift k, b.cap.shift k⟩
/-- Shifting a `BufLayout` shifts its `cap` field. -/
@[simp] theorem BufLayout.shift_cap (k : ℕ) (b : BufLayout) : (b.shift k).cap = b.cap.shift k := rfl
/-- Wire index of `hasBit j` in `buf`. -/
def BufLayout.hasWire (buf : BufLayout) (j : PolyNatExpr) : PolyNatExpr := .add buf.base j
/-- Wire index of `bit j` in `buf`. -/
def BufLayout.bitWire (buf : BufLayout) (j : PolyNatExpr) : PolyNatExpr := .add (.add buf.base buf.cap) j
/-- Semantic representation invariant: gate trace `z` faithfully stores word `w` in `buf`. -/
def BufRepresents (buf : BufLayout) (n : ℕ) (env : List ℕ) (z : Word) (w : Word) : Prop :=
  let b := buf.base.eval n env; let L := buf.cap.eval n env
  w.length ≤ L ∧
  b + 2 * L ≤ z.length ∧
  (∀ j < L, z.getD (b + j) false = decide (j < w.length)) ∧
  (∀ j < L, z.getD (b + L + j) false = w.getD j false)
/-- `BufRepresents` is preserved whenever additional gates are appended to `acc`. -/
theorem BufRepresents.mono {buf : BufLayout} {n : ℕ} {env : List ℕ} {y acc w : Word}
    {gs : List Gate} (h : BufRepresents buf n env acc w) :
    BufRepresents buf n env (evalGatesAux y acc gs) w := by
  rcases h with ⟨hw, hlen, hhas, hbit⟩
  refine ⟨hw, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [evalGatesAux_length]; omega
  · rw [evalGatesAux_getD_prefix y acc gs (by omega)]; exact hhas j hj
  · rw [evalGatesAux_getD_prefix y acc gs (by omega)]; exact hbit j hj
/-- Shifting a `BufLayout` by `1` preserves `BufRepresents` under pushing `i :: env`. -/
theorem BufRepresents.shift_one {buf : BufLayout} {n i : ℕ} {env : List ℕ} {z w : Word}
    (h : BufRepresents buf n env z w) :
    BufRepresents (buf.shift 1) n (i :: env) z w := by
  simpa [BufRepresents, BufLayout.shift] using h
/-- Evaluating a single gate appends its output bit to `acc`. -/
theorem evalGatesAux_singleton (y acc : Word) (g : Gate) : evalGatesAux y acc [g] = acc ++ [evalGate y acc g] := rfl
/-- Reading index `acc.length` of `acc ++ [b]` returns `b`. -/
theorem getD_append_singleton_last (acc : Word) (b : Bool) : (acc ++ [b]).getD acc.length false = b := by
  simp [List.getD_eq_getElem?_getD]
/-- Master `repeatLoop` evaluation and well-formedness lemma: if each iteration `i < B` runs a
well-formed `S`-gate body preserving earlier wires and writing `val i` to its last wire, then
the full loop is `SizeValid`, `GatesWf`, and writes `val i` at wire `base + i * S + S - 1`. -/
theorem evalGatesAux_repeatLoop_spec {numY : ℕ} {bs : PolyNatExpr} {body : GateTemplate} {x y : Word} {env : List ℕ}
    (hsz : ∀ (n i : ℕ) (e : List ℕ), body.size.eval n (i :: e) = bs.eval n e)
    (hbv : body.SizeValid) :
    ∀ (k : ℕ) (acc : Word) (P : ℕ → Word → Prop), P 0 acc → (∀ i < k, ∀ acc_i : Word,
        acc_i.length = acc.length + i * bs.eval x.length env →
        P i acc_i →
        GatesWf numY acc_i.length (body.instantiate x (i :: env)) ∧
        P (i + 1) (evalGatesAux y acc_i (body.instantiate x (i :: env)))) →
      GatesWf numY acc.length ((List.range k).flatMap fun i => body.instantiate x (i :: env)) ∧
      P k (evalGatesAux y acc ((List.range k).flatMap fun i => body.instantiate x (i :: env)))
  | 0, acc, _, hP0, _ => ⟨trivial, hP0⟩
  | k + 1, acc, P, hP0, hstep => by
    obtain ⟨hwfK, hPK⟩ := evalGatesAux_repeatLoop_spec hsz hbv k acc P hP0
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hlenK : ((List.range k).flatMap fun i => body.instantiate x (i :: env)).length =
        k * bs.eval x.length env := by
      rw [List.length_flatMap]
      have hmap : (List.range k).map (fun i => (body.instantiate x (i :: env)).length) =
          List.replicate k (bs.eval x.length env) := by
        apply List.ext_getElem; · simp
        · intro i _ _; simp [body.instantiate_length hbv, hsz]
      rw [hmap]
      clear hmap; induction k with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, Nat.succ_mul, Nat.add_comm]
    let accK := evalGatesAux y acc ((List.range k).flatMap fun i => body.instantiate x (i :: env))
    have haccKLen : accK.length = acc.length + k * bs.eval x.length env := by rw [evalGatesAux_length, hlenK]
    obtain ⟨hwfLast, hPLast⟩ := hstep k (Nat.lt_succ_self k) accK haccKLen hPK
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, gatesWf_append,
      evalGatesAux_append, hlenK, ← haccKLen]
    exact ⟨⟨hwfK, hwfLast⟩, hPLast⟩
/-- 4-gate multiplexer template: computes `if c then a else b` at its last gate `cur + 3`. -/
def tplMux (c a b cur : PolyNatExpr) : GateTemplate := .seq (.seq (.seq (.leaf (.not c)) (.leaf (.and c a)))
    (.leaf (.and cur b))) (.leaf (.or (.add cur (.const 1)) (.add cur (.const 2))))
/-- Exact 4-gate specification for `tplMux`. -/
theorem eval_tplMux {numY : ℕ} {c a b cur : PolyNatExpr} {x y acc : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env)
    (hc : c.eval x.length env < acc.length)
    (ha : a.eval x.length env < acc.length)
    (hb : b.eval x.length env < acc.length) :
    (tplMux c a b cur).SizeValid ∧
    GatesWf numY acc.length ((tplMux c a b cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplMux c a b cur).instantiate x env)).getD (acc.length + 3) false =
      if acc.getD (c.eval x.length env) false then acc.getD (a.eval x.length env) false
      else acc.getD (b.eval x.length env) false := by
  refine ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, ?_, ?_⟩
  · simp only [tplMux, GateTemplate.instantiate, List.cons_append,
      List.nil_append, GatesWf, LeafGate.instantiate, Gate.wf, PolyNatExpr.eval]
    exact ⟨hc, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · simp only [tplMux, GateTemplate.instantiate, List.cons_append, List.nil_append,
      evalGatesAux, LeafGate.instantiate, evalGate, PolyNatExpr.eval, ← hacc]
    have h0 : (acc ++ [!(acc.getD (c.eval x.length env) false)]).getD (c.eval x.length env) false =
        acc.getD (c.eval x.length env) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hc]
    have h1 : (acc ++ [!(acc.getD (c.eval x.length env) false)]).getD (a.eval x.length env) false =
        acc.getD (a.eval x.length env) false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ha]
    rw [h0, h1]; set vC := acc.getD (c.eval x.length env) false; set vA := acc.getD (a.eval x.length env) false
    set vB := acc.getD (b.eval x.length env) false
    have hacc1 : (acc ++ [!vC, vC && vA]).getD acc.length false = !vC := by simp [List.getD_eq_getElem?_getD]
    have hacc2 : (acc ++ [!vC, vC && vA]).getD (b.eval x.length env) false = vB := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hb, vB]
    have ha1 : acc ++ [!vC] ++ [vC && vA] = acc ++ [!vC, vC && vA] := by simp
    rw [ha1, hacc1, hacc2]
    have ha2 : acc ++ [!vC, vC && vA] ++ [!vC && vB] = acc ++ [!vC, vC && vA, !vC && vB] := by simp
    have hacc3 : (acc ++ [!vC, vC && vA, !vC && vB]).getD (acc.length + 1) false = (vC && vA) := by
      simp [List.getD_eq_getElem?_getD]
    have hacc4 : (acc ++ [!vC, vC && vA, !vC && vB]).getD (acc.length + 2) false = (!vC && vB) := by
      simp [List.getD_eq_getElem?_getD]
    rw [ha2, hacc3, hacc4]
    have hlast : (acc ++ [!vC, vC && vA, !vC && vB] ++ [(vC && vA) || (!vC && vB)]).getD
        (acc.length + 3) false = ((vC && vA) || (!vC && vB)) := by
      have hl : (acc ++ [!vC, vC && vA, !vC && vB]).length = acc.length + 3 := by simp
      rw [← hl]; exact getD_append_singleton_last _ _
    rw [hlast]
    cases vC <;> cases vA <;> cases vB <;> rfl
/-- 4-gate exact length test `decide (|buf| = idx)` placed at `cur` (result at `cur + 3`). -/
def tplIsLenEq (buf : BufLayout) (idx cur : PolyNatExpr) : GateTemplate :=
  let prevGate : LeafGate :=
    .cond (.eq idx (.const 0)) (.const true) (.cond (.lt (.sub idx (.const 1)) buf.cap)
        (.wire (buf.hasWire (.sub idx (.const 1)))) (.const false))
  let curGate : LeafGate :=
    .cond (.lt idx buf.cap) (.wire (buf.hasWire idx)) (.const false)
  .seq (.seq (.seq (.leaf prevGate) (.leaf curGate)) (.leaf (.not (.add cur (.const 1)))))
    (.leaf (.and cur (.add cur (.const 2))))
/-- Exact 4-gate specification for `tplIsLenEq`. -/
theorem eval_tplIsLenEq {numY : ℕ} {buf : BufLayout} {idx cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env) (hbuf : BufRepresents buf x.length env acc w) :
    (tplIsLenEq buf idx cur).SizeValid ∧ GatesWf numY acc.length ((tplIsLenEq buf idx cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplIsLenEq buf idx cur).instantiate x env)).getD (acc.length + 3) false =
      decide (w.length = idx.eval x.length env) := by
  rcases hbuf with ⟨hwL, hbufLen, hhas, _⟩
  set i := idx.eval x.length env; set L := buf.cap.eval x.length env; set b := buf.base.eval x.length env
  have hwf0 : ((LeafGate.cond (.eq idx (.const 0)) (.const true) (.cond (.lt (.sub idx (.const 1)) buf.cap)
        (.wire (buf.hasWire (.sub idx (.const 1)))) (.const false))).instantiate x env).wf numY acc.length := by
    simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
    split_ifs with h0 h1
    · trivial
    · have h1' := of_decide_eq_true h1; exact Nat.lt_of_lt_of_le (by omega) hbufLen
    · trivial
  have hwf1 : ((LeafGate.cond (.lt idx buf.cap) (.wire (buf.hasWire idx)) (.const false)).instantiate x env).wf
      numY (acc.length + 1) := by
    simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
    split_ifs with h1
    · have h1' := of_decide_eq_true h1; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_succ_of_le hbufLen)
    · trivial
  refine ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, ?_, ?_⟩
  · simp only [tplIsLenEq, GateTemplate.instantiate, List.cons_append, List.nil_append, GatesWf,
      LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, ← hacc] at hwf0 hwf1 ⊢
    exact ⟨hwf0, hwf1, by omega, ⟨by omega, by omega⟩, trivial⟩
  · simp only [tplIsLenEq, GateTemplate.instantiate, List.cons_append, List.nil_append, evalGatesAux]
    set g0 := evalGate y acc ((LeafGate.cond (.eq idx (.const 0)) (.const true)
      (.cond (.lt (.sub idx (.const 1)) buf.cap) (.wire (buf.hasWire (.sub idx (.const 1)))) (.const
        false))).instantiate x env)
    set g1 := evalGate y (acc ++ [g0]) ((LeafGate.cond (.lt idx buf.cap) (.wire (buf.hasWire idx))
      (.const false)).instantiate x env)
    have hstep : (acc ++ [g0] ++ [g1] ++ [evalGate y (acc ++ [g0]
      ++ [g1]) ((LeafGate.not (.add cur (.const 1))).instantiate x env)] ++
        [evalGate y (acc ++ [g0] ++ [g1] ++ [evalGate y (acc ++ [g0]
          ++ [g1]) ((LeafGate.not (.add cur (.const 1))).instantiate x env)])
          ((LeafGate.and cur (.add cur (.const 2))).instantiate x env)]).getD (acc.length + 3) false = (g0 && !g1) := by
      simp [LeafGate.instantiate, evalGate, PolyNatExpr.eval, ← hacc, List.getD_eq_getElem?_getD]
    rw [hstep]
    have hg0 : g0 = decide (i ≤ w.length) := by
      simp only [g0, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
      change evalGate y acc (if decide (i = 0) = true then Gate.const true else
        if decide (i - 1 < L) = true then Gate.wire (b + (i - 1)) else Gate.const false) = decide (i ≤ w.length)
      by_cases hi0 : i = 0
      · simp [hi0, evalGate]
      · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : i - 1 < L
        · simp only [hlt, decide_true, ↓reduceIte, evalGate, hhas (i - 1) hlt]
          rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, evalGate]
          rw [Bool.eq_iff_iff]; simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]; omega
    have hg1 : g1 = decide (i < w.length) := by
      simp only [g1, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
      change evalGate y (acc ++ [g0]) (if decide (i < L) = true then Gate.wire (b + i) else Gate.const false) =
        decide (i < w.length)
      by_cases hlt : i < L
      · simp only [hlt, decide_true, ↓reduceIte, evalGate]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : b + i < acc.length),
          ← List.getD_eq_getElem?_getD, hhas i hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, evalGate]
        rw [Bool.eq_iff_iff]; simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]; omega
    rw [hg0, hg1, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega
/-- Generic `any` (`isOr = true`) or `all` (`isOr = false`) fold template over `i ∈ [0, bound)`. -/
def tplFold (isOr : Bool) (bound bodySize : PolyNatExpr) (body : GateTemplate) (cur : PolyNatExpr) : GateTemplate :=
  let initGate : LeafGate := .const (!isOr)
  let prevAcc : PolyNatExpr :=
    .add (cur.shift 1) (.mul (.loopVar 0) (.add (bodySize.shift 1) (.const 1)))
  let bodyOut : PolyNatExpr := .add prevAcc (bodySize.shift 1)
  let combGate : LeafGate := if isOr then .or prevAcc bodyOut else .and prevAcc bodyOut
  .seq (.leaf initGate) (.repeatLoop bound (.add bodySize (.const 1)) (.seq body (.leaf combGate)))
/-- Exact specification of `tplFold`. -/
theorem eval_tplFold {numY : ℕ} {isOr : Bool} {bound bodySize cur : PolyNatExpr}
    {body : GateTemplate} {x y acc : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env)
    (hbv : body.SizeValid)
    (hsz : ∀ (n i : ℕ) (e : List ℕ), body.size.eval n (i :: e) = bodySize.eval n e)
    (hpos : 1 ≤ bodySize.eval x.length env)
    (val : ℕ → Bool)
    (hstep : ∀ i < bound.eval x.length env, ∀ acc_i : Word,
      acc_i.length = cur.eval x.length env + 1 + i * (bodySize.eval x.length env + 1) →
      (∀ j < acc.length, acc_i.getD j false = acc.getD j false) →
      GatesWf numY acc_i.length (body.instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i (body.instantiate x (i :: env))).getD
        (acc_i.length + bodySize.eval x.length env - 1) false = val i) :
    (tplFold isOr bound bodySize body cur).SizeValid ∧
    GatesWf numY acc.length ((tplFold isOr bound bodySize body cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplFold isOr bound bodySize body cur).instantiate x env)).getD
      (acc.length + bound.eval x.length env * (bodySize.eval x.length env + 1)) false =
      if isOr then (List.range (bound.eval x.length env)).any val
      else (List.range (bound.eval x.length env)).all val := by
  set B := bound.eval x.length env; set S := bodySize.eval x.length env; set C := cur.eval x.length env
  let combGate : LeafGate :=
    let prevAcc : PolyNatExpr :=
      .add (cur.shift 1) (.mul (.loopVar 0) (.add (bodySize.shift 1) (.const 1)))
    let bodyOut : PolyNatExpr := .add prevAcc (bodySize.shift 1)
    if isOr then .or prevAcc bodyOut else .and prevAcc bodyOut
  let iterBody : GateTemplate := .seq body (.leaf combGate)
  have hiterSz : ∀ (n i : ℕ) (e : List ℕ),
      iterBody.size.eval n (i :: e) = (PolyNatExpr.add bodySize (.const 1)).eval n e := by
    intro n i e; simp [iterBody, GateTemplate.size, PolyNatExpr.eval, hsz]
  have hiterV : iterBody.SizeValid := ⟨hbv, trivial⟩; let acc0 := acc ++ [!isOr]
  have hacc0Len : acc0.length = C + 1 := by simp [acc0, hacc]
  let P : ℕ → Word → Prop := fun k z =>
    (∀ j < acc.length, z.getD j false = acc.getD j false) ∧
    z.getD (C + k * (S + 1)) false =
      if isOr then (List.range k).any val else (List.range k).all val
  have hP0 : P 0 acc0 := by
    refine ⟨fun j hj => by simp [acc0, List.getD_eq_getElem?_getD, List.getElem?_append_left hj], ?_⟩
    cases isOr <;> simp [acc0, hacc, List.getD_eq_getElem?_getD]
  obtain ⟨hwfLoop, hPB⟩ := evalGatesAux_repeatLoop_spec (numY := numY)
    (bs := .add bodySize (.const 1)) (body := iterBody) (x := x) (y := y) (env := env)
    hiterSz hiterV B acc0 P hP0 (fun i hi acc_i hlen_i hPi => by
      have hlen_i' : acc_i.length = C + 1 + i * (S + 1) := by simpa [hacc0Len, PolyNatExpr.eval, S] using hlen_i
      obtain ⟨hwfB, hvalB⟩ := hstep i hi acc_i hlen_i' hPi.1
      set zB := evalGatesAux y acc_i (body.instantiate x (i :: env))
      have hzBLen : zB.length = C + 1 + i * (S + 1) + S := by
        rw [evalGatesAux_length, body.instantiate_length hbv, hsz, hlen_i']
      have hprevLt : C + i * (S + 1) < zB.length := by omega
      have houtLt : C + i * (S + 1) + S < zB.length := by omega
      have hcombWf : (combGate.instantiate x (i :: env)).wf numY zB.length := by
        cases isOr <;> simp only [combGate, ↓reduceIte, Bool.false_eq_true, LeafGate.instantiate,
          Gate.wf, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] <;>
          exact ⟨hprevLt, houtLt⟩
      have hwfIter : GatesWf numY acc_i.length (iterBody.instantiate x (i :: env)) := by
        simp only [iterBody, GateTemplate.instantiate, gatesWf_append, GatesWf]; rw [body.instantiate_length hbv, hsz]
        refine ⟨hwfB, ?_, trivial⟩
        have heq : acc_i.length + S = zB.length := by omega
        rwa [heq]
      refine ⟨hwfIter, ?_, ?_⟩
      · intro j hj; simp only [iterBody, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < zB.length),
          ← List.getD_eq_getElem?_getD, evalGatesAux_getD_prefix y acc_i _ (by omega)]
        exact hPi.1 j hj
      · simp only [iterBody, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton]
        have hidxEq : C + (i + 1) * (S + 1) = zB.length := by rw [hzBLen]; ring
        rw [hidxEq, getD_append_singleton_last]
        have hprevVal : zB.getD (C + i * (S + 1)) false =
            if isOr then (List.range i).any val else (List.range i).all val := by
          rw [evalGatesAux_getD_prefix y acc_i _ (by omega)]; exact hPi.2
        have houtVal : zB.getD (C + i * (S + 1) + S) false = val i := by
          have heq : C + i * (S + 1) + S = acc_i.length + S - 1 := by omega
          rw [heq]; exact hvalB
        cases isOr <;> simp only [combGate, ↓reduceIte, Bool.false_eq_true, LeafGate.instantiate,
          evalGate, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero]
        · rw [hprevVal, houtVal, List.range_succ, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true]; simp
        · rw [hprevVal, houtVal, List.range_succ, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false]; simp)
  refine ⟨⟨trivial, ⟨hiterV, hiterSz⟩⟩, ?_, ?_⟩
  · simp only [tplFold, GateTemplate.instantiate, gatesWf_append, GatesWf, LeafGate.instantiate,
      Gate.wf, List.length_singleton]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    have hlen1 : acc.length + 1 = acc0.length := by simp [acc0]
    rw [hlen1]; exact hwfLoop
  · simp only [tplFold, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton,
      LeafGate.instantiate, evalGate]
    have heq : acc.length + B * (S + 1) = C + B * (S + 1) := by rw [hacc]
    rw [heq]; exact hPB.2
/-- Helper lemma for an indexed `repeatLoop` storing per-index results at stride `S`. -/
theorem eval_tplMapLoop {numY : ℕ} {cap stepSize : PolyNatExpr} {step : GateTemplate}
    {x y acc : Word} {env : List ℕ} (val : ℕ → Bool)
    (hsv : step.SizeValid)
    (hsz : ∀ (n i : ℕ) (e : List ℕ), step.size.eval n (i :: e) = stepSize.eval n e)
    (hpos : 1 ≤ stepSize.eval x.length env)
    (hstep : ∀ i < cap.eval x.length env, ∀ acc_i : Word, acc_i.length = acc.length + i * stepSize.eval x.length env →
      (∀ j < acc.length, acc_i.getD j false = acc.getD j false) →
      GatesWf numY acc_i.length (step.instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i (step.instantiate x (i :: env))).getD
        (acc_i.length + stepSize.eval x.length env - 1) false = val i) :
    (GateTemplate.repeatLoop cap stepSize step).SizeValid ∧
    GatesWf numY acc.length ((GateTemplate.repeatLoop cap stepSize step).instantiate x env) ∧
    (evalGatesAux y acc ((GateTemplate.repeatLoop cap stepSize step).instantiate x env)).length =
      acc.length + cap.eval x.length env * stepSize.eval x.length env ∧
    (∀ j < acc.length,
      (evalGatesAux y acc ((GateTemplate.repeatLoop cap stepSize step).instantiate x env)).getD j false =
        acc.getD j false) ∧
    (∀ i < cap.eval x.length env,
      (evalGatesAux y acc ((GateTemplate.repeatLoop cap stepSize step).instantiate x env)).getD
        (acc.length + (i + 1) * stepSize.eval x.length env - 1) false = val i) := by
  set L := cap.eval x.length env; set S := stepSize.eval x.length env
  let P : ℕ → Word → Prop := fun k z =>
    (∀ j < acc.length, z.getD j false = acc.getD j false) ∧
    (∀ i < k, z.getD (acc.length + (i + 1) * S - 1) false = val i)
  obtain ⟨hwf, hP⟩ := evalGatesAux_repeatLoop_spec (numY := numY) (bs := stepSize)
    (body := step) (x := x) (y := y) (env := env) hsz hsv L acc P
    ⟨fun _ _ => rfl, fun _ h => by cases h⟩ (fun i hi acc_i hlen_i hPi => by
      obtain ⟨hwfI, hvalI⟩ := hstep i hi acc_i hlen_i hPi.1
      refine ⟨hwfI, fun j hj => ?_, fun j hj => ?_⟩
      · rw [evalGatesAux_getD_prefix y acc_i _ (by omega)]; exact hPi.1 j hj
      · by_cases hlt : j < i
        · have hm : (j + 1) * S ≤ i * S := Nat.mul_le_mul_right S (by omega)
          have h1s : 1 ≤ (j + 1) * S := Nat.mul_pos (Nat.succ_pos j) hpos
          have hlt' : acc.length + (j + 1) * S - 1 < acc_i.length := by
            have : acc_i.length = acc.length + i * S := hlen_i; omega
          rw [evalGatesAux_getD_prefix y acc_i _ hlt']; exact hPi.2 j hlt
        · have heq : j = i := by omega
          subst heq
          have hmul : (j + 1) * S = j * S + S := by ring
          have hlen' : acc_i.length = acc.length + j * S := hlen_i
          have hidx : acc.length + (j + 1) * S - 1 = acc_i.length + S - 1 := by omega
          rw [hidx]; exact hvalI)
  refine ⟨⟨hsv, hsz⟩, hwf, ?_, hP.1, hP.2⟩
  rw [evalGatesAux_length, GateTemplate.instantiate_length (GateTemplate.repeatLoop cap stepSize step) ⟨hsv, hsz⟩]
  rfl
/-- Builds a contiguous `BufLayout` of capacity `cap` at `outBase`, computing `hasBit i` via
`hasStep` (of size `hasSize ≥ 1`), `bit i` via `bitStep` (of size `bitSize ≥ 1`), and copying
their final wires into `[outBase .. outBase + 2 * cap)`. -/
def tplBuildBuf (cap hasSize bitSize : PolyNatExpr) (hasStep bitStep : GateTemplate)
    (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let hasLoop := GateTemplate.repeatLoop cap hasSize hasStep
  let bitBase := PolyNatExpr.add cur (PolyNatExpr.mul cap hasSize)
  let bitLoop := GateTemplate.repeatLoop cap bitSize bitStep
  let outBase := PolyNatExpr.add bitBase (PolyNatExpr.mul cap bitSize)
  let hasCopy := GateTemplate.repeatLoop cap (.const 1)
    (.leaf (.wire (.sub (.add (cur.shift 1) (.mul (.add (.loopVar 0) (.const 1)) (hasSize.shift 1))) (.const 1))))
  let bitCopy := GateTemplate.repeatLoop cap (.const 1)
    (.leaf (.wire (.sub (.add (bitBase.shift 1) (.mul (.add (.loopVar 0) (.const 1)) (bitSize.shift 1))) (.const 1))))
  (.seq (.seq (.seq hasLoop bitLoop) hasCopy) bitCopy, ⟨outBase, cap⟩)
/-- Exact specification of `tplBuildBuf`. -/
theorem eval_tplBuildBuf {numY : ℕ} {cap hasSize bitSize cur : PolyNatExpr}
    {hasStep bitStep : GateTemplate} {x y acc w : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env)
    (hwL : w.length ≤ cap.eval x.length env)
    (hhv : hasStep.SizeValid) (hbv : bitStep.SizeValid)
    (hhSz : ∀ (n i : ℕ) (e : List ℕ), hasStep.size.eval n (i :: e) = hasSize.eval n e)
    (hbSz : ∀ (n i : ℕ) (e : List ℕ), bitStep.size.eval n (i :: e) = bitSize.eval n e)
    (hhPos : 1 ≤ hasSize.eval x.length env) (hbPos : 1 ≤ bitSize.eval x.length env)
    (hHas : ∀ i < cap.eval x.length env, ∀ acc_i : Word,
      acc_i.length = cur.eval x.length env + i * hasSize.eval x.length env →
      (∀ j < acc.length, acc_i.getD j false = acc.getD j false) →
      GatesWf numY acc_i.length (hasStep.instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i (hasStep.instantiate x (i :: env))).getD
        (acc_i.length + hasSize.eval x.length env - 1) false = decide (i < w.length))
    (hBit : ∀ i < cap.eval x.length env, ∀ acc_i : Word,
      acc_i.length = cur.eval x.length env + cap.eval x.length env * hasSize.eval x.length env +
        i * bitSize.eval x.length env →
      (∀ j < acc.length, acc_i.getD j false = acc.getD j false) →
      GatesWf numY acc_i.length (bitStep.instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i (bitStep.instantiate x (i :: env))).getD
        (acc_i.length + bitSize.eval x.length env - 1) false = w.getD i false) :
    let res := tplBuildBuf cap hasSize bitSize hasStep bitStep cur
    res.1.SizeValid ∧
    GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) w := by
  set L := cap.eval x.length env; set HS := hasSize.eval x.length env; set BS := bitSize.eval x.length env
  set C := cur.eval x.length env; let t1 := GateTemplate.repeatLoop cap hasSize hasStep
  let t2 := GateTemplate.repeatLoop cap bitSize bitStep
  let copyH := GateTemplate.leaf (.wire (.sub (.add (cur.shift 1)
    (.mul (.add (.loopVar 0) (.const 1)) (hasSize.shift 1))) (.const 1)))
  let t3 := GateTemplate.repeatLoop cap (.const 1) copyH
  let bitBase := PolyNatExpr.add cur (PolyNatExpr.mul cap hasSize)
  let copyB := GateTemplate.leaf (.wire (.sub (.add (bitBase.shift 1)
    (.mul (.add (.loopVar 0) (.const 1)) (bitSize.shift 1))) (.const 1)))
  let t4 := GateTemplate.repeatLoop cap (.const 1) copyB
  obtain ⟨hv1, hwf1, hl1, hpre1, hval1⟩ := eval_tplMapLoop (numY := numY) (cap := cap)
    (stepSize := hasSize) (step := hasStep) (x := x) (y := y) (acc := acc) (env := env)
    (fun i => decide (i < w.length)) hhv hhSz hhPos (fun i hi acc_i hlen hpre =>
      hHas i hi acc_i (by rwa [← hacc]) hpre)
  let z1 := evalGatesAux y acc (t1.instantiate x env)
  have hz1 : z1.length = C + L * HS := by rw [hl1, hacc]
  obtain ⟨hv2, hwf2, hl2, hpre2, hval2⟩ := eval_tplMapLoop (numY := numY) (cap := cap)
    (stepSize := bitSize) (step := bitStep) (x := x) (y := y) (acc := z1) (env := env)
    (fun i => w.getD i false) hbv hbSz hbPos (fun i hi acc_i hlen hpre =>
      hBit i hi acc_i (by rw [hlen, hz1]) (fun j hj => by
        rw [hpre j (by rw [hz1, ← hacc]; omega)]; exact hpre1 j hj))
  let z2 := evalGatesAux y z1 (t2.instantiate x env)
  have hz2 : z2.length = C + L * HS + L * BS := by rw [hl2, hz1]
  obtain ⟨hv3, hwf3, hl3, hpre3, hval3⟩ := eval_tplMapLoop (numY := numY) (cap := cap)
    (stepSize := .const 1) (step := copyH) (x := x) (y := y) (acc := z2) (env := env)
    (fun i => decide (i < w.length)) trivial (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval])
    (fun i hi acc_i hlen hpre => by
      have hm : (i + 1) * HS ≤ L * HS := Nat.mul_le_mul_right HS (by omega)
      have h1pos : 1 ≤ (i + 1) * HS := Nat.mul_pos (Nat.succ_pos i) hhPos
      have hlt : C + (i + 1) * HS - 1 < z1.length := by rw [hz1]; omega
      have hlt2 : C + (i + 1) * HS - 1 < z2.length := by rw [hz2]; omega
      have hltAcc : C + (i + 1) * HS - 1 < acc_i.length := by rw [hlen, hz2]; omega
      refine ⟨?_, ?_⟩
      · simp only [copyH, GateTemplate.instantiate, GatesWf, LeafGate.instantiate, Gate.wf,
          PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero]
        exact ⟨hltAcc, trivial⟩
      · simp only [copyH, GateTemplate.instantiate, evalGatesAux_singleton, LeafGate.instantiate,
          evalGate, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero,
          Nat.add_sub_cancel, getD_append_singleton_last]
        rw [hpre _ hlt2, hpre2 _ hlt, ← hacc]; exact hval1 i hi)
  let z3 := evalGatesAux y z2 (t3.instantiate x env)
  have hz3 : z3.length = C + L * HS + L * BS + L := by rw [hl3, hz2]; simp [PolyNatExpr.eval, L]
  obtain ⟨hv4, hwf4, hl4, hpre4, hval4⟩ := eval_tplMapLoop (numY := numY) (cap := cap)
    (stepSize := .const 1) (step := copyB) (x := x) (y := y) (acc := z3) (env := env)
    (fun i => w.getD i false) trivial (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval])
    (fun i hi acc_i hlen hpre => by
      have hm : (i + 1) * BS ≤ L * BS := Nat.mul_le_mul_right BS (by omega)
      have h1pos : 1 ≤ (i + 1) * BS := Nat.mul_pos (Nat.succ_pos i) hbPos
      have hlt2 : C + L * HS + (i + 1) * BS - 1 < z2.length := by rw [hz2]; omega
      have hlt3 : C + L * HS + (i + 1) * BS - 1 < z3.length := by rw [hz3]; omega
      have hltAcc : C + L * HS + (i + 1) * BS - 1 < acc_i.length := by rw [hlen, hz3]; omega
      refine ⟨?_, ?_⟩
      · simp only [copyB, bitBase, GateTemplate.instantiate, GatesWf, LeafGate.instantiate,
          Gate.wf, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero]
        exact ⟨hltAcc, trivial⟩
      · simp only [copyB, bitBase, GateTemplate.instantiate, evalGatesAux_singleton,
          LeafGate.instantiate, evalGate, PolyNatExpr.eval, PolyNatExpr.eval_shift_one,
          List.getD_cons_zero, Nat.add_sub_cancel, getD_append_singleton_last]
        rw [hpre _ hlt3, hpre3 _ hlt2, ← hz1]; exact hval2 i hi)
  have hinst : (tplBuildBuf cap hasSize bitSize hasStep bitStep cur).1.instantiate x env =
      ((t1.instantiate x env ++ t2.instantiate x env) ++ t3.instantiate x env) ++ t4.instantiate x env := rfl
  refine ⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, ?_, ?_⟩
  · rw [hinst, gatesWf_append, gatesWf_append, gatesWf_append]
    have hg1 : (t1.instantiate x env).length = L * HS := by rw [GateTemplate.instantiate_length t1 hv1]; rfl
    have hg2 : (t2.instantiate x env).length = L * BS := by rw [GateTemplate.instantiate_length t2 hv2]; rfl
    have hg3 : (t3.instantiate x env).length = L := by
      rw [GateTemplate.instantiate_length t3 hv3]; simp [t3, GateTemplate.size, PolyNatExpr.eval, L]
    refine ⟨⟨⟨hwf1, by rw [hg1, ← hl1]; exact hwf2⟩,
      by rw [List.length_append, hg1, hg2, show acc.length + (L * HS + L * BS) = z2.length by
        rw [hz2, hacc]; omega]; exact hwf3⟩,
      by rw [List.length_append, List.length_append, hg1, hg2, hg3,
        show acc.length + (L * HS + L * BS + L) = z3.length by rw [hz3, hacc]; omega]; exact hwf4⟩
  · rw [hinst, evalGatesAux_append, evalGatesAux_append, evalGatesAux_append]
    show BufRepresents ⟨PolyNatExpr.add bitBase (PolyNatExpr.mul cap bitSize), cap⟩ x.length env
      (evalGatesAux y z3 (t4.instantiate x env)) w
    simp only [BufRepresents, bitBase, PolyNatExpr.eval]
    have hz4 : (evalGatesAux y z3 (t4.instantiate x env)).length = C + L * HS + L * BS + 2 * L := by
      rw [hl4, hz3]; simp [PolyNatExpr.eval, L]; omega
    refine ⟨hwL, by rw [hz4], fun j hj => ?_, fun j hj => ?_⟩
    · have hlt3 : C + L * HS + L * BS + j < z3.length := by rw [hz3]; omega
      rw [hpre4 _ hlt3]
      have hidx : C + L * HS + L * BS + j = z2.length + (j + 1) * 1 - 1 := by rw [hz2]; omega
      rw [hidx]; exact hval3 j hj
    · have hidx : C + L * HS + L * BS + L + j = z3.length + (j + 1) * 1 - 1 := by rw [hz3]; omega
      rw [hidx]; exact hval4 j hj
/-- Switches over all possible lengths `L ∈ [0, src.cap]` of `src`, computing
`⋁_{L=0}^{src.cap} (decide (|src| = L) ∧ branch(L))`. -/
def tplSwitchLen (src : BufLayout) (branch : LeafGate) (cur : PolyNatExpr) : GateTemplate :=
  let eqCur : PolyNatExpr :=
    .add (.add (cur.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 7))
  let body : GateTemplate :=
    .seq (.seq (tplIsLenEq (src.shift 1) (.loopVar 0) eqCur) (.leaf branch))
      (.leaf (.and (.add eqCur (.const 3)) (.add eqCur (.const 4))))
  tplFold true (.add src.cap (.const 1)) (.const 6) body cur
/-- Exact specification for `tplSwitchLen`. -/
theorem eval_tplSwitchLen {numY : ℕ} {src : BufLayout} {branch : LeafGate}
    {cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ} (val : ℕ → Bool)
    (hacc : acc.length = cur.eval x.length env) (hbuf : BufRepresents src x.length env acc w)
    (hbr : ∀ L ≤ src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (branch.instantiate x (L :: env)).wf numY z.length ∧
      evalGate y z (branch.instantiate x (L :: env)) = val L) :
    (tplSwitchLen src branch cur).SizeValid
      ∧ GatesWf numY acc.length ((tplSwitchLen src branch cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplSwitchLen src branch cur).instantiate x env)).getD
      (acc.length + (src.cap.eval x.length env + 1) * 7) false = val w.length := by
  set Cap := src.cap.eval x.length env; have hwL : w.length ≤ Cap := hbuf.1
  let eqCur : PolyNatExpr := .add (.add (cur.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 7))
  let body : GateTemplate := .seq (.seq (tplIsLenEq (src.shift 1) (.loopVar 0) eqCur) (.leaf branch))
      (.leaf (.and (.add eqCur (.const 3)) (.add eqCur (.const 4))))
  have hfold := eval_tplFold (numY := numY) (isOr := true) (bound := .add src.cap (.const 1)) (bodySize := .const 6)
    (body := body) (cur := cur) (x := x) (y := y) (acc := acc) (env := env) hacc
    ⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩ (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval])
    (fun L => decide (w.length = L) && val L) (fun L hL acc_L hlen_L hpre => by
      have hLle : L ≤ Cap := by simp only [PolyNatExpr.eval] at hL; omega
      have hbuf_L : BufRepresents (src.shift 1) x.length (L :: env) acc_L w := by
        rcases hbuf with ⟨h1, h2, h3, h4⟩; simp only [BufRepresents, BufLayout.shift, PolyNatExpr.eval_shift_one]
        exact ⟨h1, by omega, fun j hj => by rw [hpre _ (by omega)]; exact h3 j hj,
          fun j hj => by rw [hpre _ (by omega)]; exact h4 j hj⟩
      have heqCur : acc_L.length = eqCur.eval x.length (L :: env) := by
        simpa [eqCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_L
      obtain ⟨_, hwfEq, hvalEq⟩ := eval_tplIsLenEq (numY := numY) (buf := src.shift 1)
        (idx := .loopVar 0) (cur := eqCur) (x := x) (y := y) (acc := acc_L) (env := L :: env) heqCur hbuf_L
      have hlen4 : ((tplIsLenEq (src.shift 1) (.loopVar 0) eqCur).instantiate x (L :: env)).length = 4 := by
        simp [tplIsLenEq, GateTemplate.instantiate]
      let zEq := evalGatesAux y acc_L ((tplIsLenEq (src.shift 1) (.loopVar 0) eqCur).instantiate x (L :: env))
      have hzEqLen : zEq.length = acc_L.length + 4 := by rw [evalGatesAux_length, hlen4]
      obtain ⟨hbrWf, hbrVal⟩ := hbr L hLle zEq (by omega) (fun j hj => by
        rw [evalGatesAux_getD_prefix y acc_L _ (by omega)]; exact hpre j hj)
      refine ⟨?_, ?_⟩
      · simp only [body, GateTemplate.instantiate, gatesWf_append, GatesWf, LeafGate.instantiate,
          Gate.wf, PolyNatExpr.eval, List.length_append, List.length_singleton, hlen4]
        exact ⟨⟨hwfEq, by simpa [hzEqLen, Gate.wf] using hbrWf, trivial⟩, ⟨by omega, by omega⟩, trivial⟩
      · simp only [body, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton,
          LeafGate.instantiate, PolyNatExpr.eval]
        change (evalGatesAux y (zEq ++ [evalGate y zEq (branch.instantiate x (L :: env))])
          [Gate.and (eqCur.eval x.length (L :: env) + 3) (eqCur.eval x.length (L :: env) + 4)]).getD
            (acc_L.length + 6 - 1) false = _
        rw [hbrVal, evalGatesAux_singleton, show acc_L.length + 6 - 1 = (zEq ++ [val L]).length by simp [hzEqLen],
          getD_append_singleton_last, evalGate, ← heqCur,
          show (zEq ++ [val L]).getD (acc_L.length + 3) false = zEq.getD (acc_L.length + 3) false by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : acc_L.length + 3 < zEq.length)],
          show acc_L.length + 4 = zEq.length from hzEqLen.symm, getD_append_singleton_last, hvalEq]
        simp [PolyNatExpr.eval])
  refine ⟨hfold.1, hfold.2.1, ?_⟩; have hres := hfold.2.2; simp only [↓reduceIte, PolyNatExpr.eval] at hres
  change (evalGatesAux y acc ((tplFold true (.add src.cap (.const 1)) (.const 6) body cur).instantiate
    x env)).getD (acc.length + (Cap + 1) * 7) false = _
  rw [hres, Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨L, _, hL, hv⟩ => by subst hL; exact hv, fun hv => ⟨w.length, by omega, rfl, hv⟩⟩
/-- Evaluates a `PolyNatBool` predicate `pred` at `(|inBuf|, env)` by switching on `|inBuf|`. -/
def tplEvalNatPred (inBuf : BufLayout) (pred : PolyNatBool) (cur : PolyNatExpr) : GateTemplate :=
  tplSwitchLen inBuf (.cond (substLenBool (.loopVar 0) (pred.shift 1)) (.const true) (.const false)) cur
/-- Exact specification of `tplEvalNatPred`. -/
theorem eval_tplEvalNatPred {numY : ℕ} {inBuf : BufLayout} {pred : PolyNatBool}
    {cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env)
    (hbuf : BufRepresents inBuf x.length env acc w) :
    (tplEvalNatPred inBuf pred cur).SizeValid ∧
    GatesWf numY acc.length ((tplEvalNatPred inBuf pred cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplEvalNatPred inBuf pred cur).instantiate x env)).getD
      (acc.length + (inBuf.cap.eval x.length env + 1) * 7) false =
      pred.eval w.length env :=
  eval_tplSwitchLen (fun L => pred.eval L env) hacc hbuf (fun L _ z _ _ => by
    simp only [LeafGate.instantiate, eval_substLenBool, PolyNatBool.eval_shift_one,
      PolyNatExpr.eval, List.getD_cons_zero]
    cases pred.eval L env <;> exact ⟨trivial, rfl⟩)

/-! ### Section 4b: Uniform Circuit Combinators and Structural Compilation (`compileW` / `compileB`) -/
/-- `BufRepresents` is preserved by any trace extending `acc` as a prefix. -/
theorem BufRepresents.of_prefix {buf : BufLayout} {n : ℕ} {env : List ℕ} {acc z w : Word}
    (h : BufRepresents buf n env acc w) (hlen : acc.length ≤ z.length)
    (hpre : ∀ j < acc.length, z.getD j false = acc.getD j false) :
    BufRepresents buf n env z w := by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, by omega, fun j hj => by rw [hpre _ (by omega)]; exact h3 j hj,
    fun j hj => by rw [hpre _ (by omega)]; exact h4 j hj⟩
/-- Prefix-extension plus 1-level de Bruijn shift for `BufRepresents`. -/
theorem BufRepresents.shift_of_prefix {buf : BufLayout} {n i : ℕ} {env : List ℕ}
    {acc z w : Word} (h : BufRepresents buf n env acc w) (hlen : acc.length ≤ z.length)
    (hpre : ∀ j < acc.length, z.getD j false = acc.getD j false) :
    BufRepresents (buf.shift 1) n (i :: env) z w :=
  (h.of_prefix hlen hpre).shift_one
/-- Evaluating `e.shift 2` under `i :: j :: env` ignores `i` and `j`. -/
theorem eval_shift_two (e : PolyNatExpr) (n i j : ℕ) (env : List ℕ) :
    (e.shift 2).eval n (i :: j :: env) = e.eval n env := by
  induction e with
  | const c => rfl
  | inputLen => rfl
  | loopVar k => simp [PolyNatExpr.shift, PolyNatExpr.eval]
  | add a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | mul a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | sub a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | div a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | mod a b iha ihb => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha, ihb]
  | bitLen a iha => simp [PolyNatExpr.shift, PolyNatExpr.eval, iha]
/-- Shifting a `BufLayout` by `2` preserves `BufRepresents` under `i :: j :: env`. -/
theorem BufRepresents.shift_two {buf : BufLayout} {n i j : ℕ} {env : List ℕ} {z w : Word}
    (h : BufRepresents buf n env z w) :
    BufRepresents (buf.shift 2) n (i :: j :: env) z w := by
  simpa [BufRepresents, BufLayout.shift, eval_shift_two] using h

/-- Emits `m` constant-`true` gates (the `hasBit` half of a constant word buffer). -/
def tplConstTrue : ℕ → GateTemplate
  | 0 => .empty
  | m + 1 => .seq (tplConstTrue m) (.leaf (.const true))
/-- Emits the `bit` gates of a constant word `w`. -/
def tplConstBits : Word → GateTemplate
  | [] => .empty
  | b :: bs => .seq (.leaf (.const b)) (tplConstBits bs)
/-- Emits a `BufLayout` storing a fixed constant word `w`. -/
def tplConstWord (w : Word) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  (.seq (tplConstTrue w.length) (tplConstBits w), ⟨cur, .const w.length⟩)
/-- Size and evaluation specification for `tplConstTrue`. -/
theorem tplConstTrue_spec {numY : ℕ} (m : ℕ) (x y acc : Word) (env : List ℕ) :
    (tplConstTrue m).SizeValid ∧ noLoopVarsExpr (tplConstTrue m).size ∧
    (tplConstTrue m).size.eval x.length env = m ∧
    GatesWf numY acc.length ((tplConstTrue m).instantiate x env) ∧
    evalGatesAux y acc ((tplConstTrue m).instantiate x env) = acc ++ List.replicate m true := by
  induction m with
  | zero => exact ⟨trivial, trivial, rfl, trivial, by simp [tplConstTrue, GateTemplate.instantiate, evalGatesAux]⟩
  | succ m ih =>
    rcases ih with ⟨hv, hnl, hsz, hwf, hev⟩
    refine ⟨⟨hv, trivial⟩, ⟨hnl, trivial⟩, by simp [tplConstTrue, GateTemplate.size, PolyNatExpr.eval, hsz], ?_, ?_⟩
    · simp only [tplConstTrue, GateTemplate.instantiate, gatesWf_append, GatesWf]; exact ⟨hwf, trivial, trivial⟩
    · simp only [tplConstTrue, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton,
        LeafGate.instantiate, evalGate, hev, List.replicate_succ', List.append_assoc]
/-- Size and evaluation specification for `tplConstBits`. -/
theorem tplConstBits_spec {numY : ℕ} (w : Word) (x y : Word) (env : List ℕ) :
    (tplConstBits w).SizeValid ∧ noLoopVarsExpr (tplConstBits w).size ∧
    (tplConstBits w).size.eval x.length env = w.length ∧
    ∀ acc : Word, GatesWf numY acc.length ((tplConstBits w).instantiate x env) ∧
      evalGatesAux y acc ((tplConstBits w).instantiate x env) = acc ++ w := by
  induction w with
  | nil =>
    exact ⟨trivial, trivial, rfl, fun acc => ⟨trivial, by simp [tplConstBits, GateTemplate.instantiate, evalGatesAux]⟩⟩
  | cons b bs ih =>
    rcases ih with ⟨hv, hnl, hsz, hrest⟩
    refine ⟨⟨trivial, hv⟩, ⟨trivial, hnl⟩, by simp [tplConstBits, GateTemplate.size, PolyNatExpr.eval, hsz]; omega,
      fun acc => ?_⟩
    obtain ⟨hwfR, hevR⟩ := hrest (acc ++ [b]); refine ⟨?_, ?_⟩
    · simp only [tplConstBits, GateTemplate.instantiate, gatesWf_append, GatesWf, List.length_singleton]
      exact ⟨⟨trivial, trivial⟩, by simpa using hwfR⟩
    · rw [tplConstBits, GateTemplate.instantiate, evalGatesAux_append, GateTemplate.instantiate,
        evalGatesAux_singleton, LeafGate.instantiate, evalGate, hevR]
      simp
/-- Size and `BufRepresents` specification for `tplConstWord`. -/
theorem eval_tplConstWord {numY : ℕ} (w : Word) {cur : PolyNatExpr}
    {x y acc : Word} {env : List ℕ} (hacc : acc.length = cur.eval x.length env) :
    let res := tplConstWord w cur
    res.1.SizeValid ∧ noLoopVarsExpr res.1.size ∧ noLoopVarsExpr res.2.cap ∧
    GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) w := by
  obtain ⟨hv1, hnl1, hsz1, hwf1, hev1⟩ := tplConstTrue_spec (numY := numY) w.length x y acc env
  obtain ⟨hv2, hnl2, _, hrest2⟩ := tplConstBits_spec (numY := numY) w x y env
  obtain ⟨hwf2, hev2⟩ := hrest2 (acc ++ List.replicate w.length true)
  refine ⟨⟨hv1, hv2⟩, ⟨hnl1, hnl2⟩, trivial, ?_, ?_⟩
  · simp only [tplConstWord, GateTemplate.instantiate, gatesWf_append]
    rw [GateTemplate.instantiate_length _ hv1, hsz1]
    exact ⟨hwf1, by simpa using hwf2⟩
  · simp only [tplConstWord, GateTemplate.instantiate, evalGatesAux_append, hev1, hev2,
      BufRepresents, PolyNatExpr.eval, ← hacc]
    refine ⟨le_rfl, by simp; omega, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [hj] : j < (List.replicate w.length true).length),
        List.getElem?_eq_getElem (by simp [hj] : j < (List.replicate w.length true).length),
        List.getElem_replicate, Option.getD_some, hj, decide_true]
    · have hlt : (acc ++ List.replicate w.length true).length = acc.length + w.length := by simp
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlt]; omega : (acc ++ List.replicate w.length true).length ≤
          acc.length + w.length + j), hlt]
      have hsub : acc.length + w.length + j - (acc.length + w.length) = j := by omega
      rw [hsub]
/-- 6-gate multiplexer on two arbitrary leaf gates `gA`, `gB` controlled by wire `c` (output at `cur + 5`). -/
def tplLeafMux (c : PolyNatExpr) (gA gB : LeafGate) (cur : PolyNatExpr) : GateTemplate :=
  .seq (.seq (.leaf gA) (.leaf gB)) (tplMux c cur (.add cur (.const 1)) (.add cur (.const 2)))
/-- `tplLeafMux` is always `SizeValid`. -/
theorem tplLeafMux_sizeValid (c : PolyNatExpr) (gA gB : LeafGate) (cur : PolyNatExpr) :
    (tplLeafMux c gA gB cur).SizeValid :=
  ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩
/-- Exact 6-gate specification for `tplLeafMux`. -/
theorem eval_tplLeafMux {numY : ℕ} {c cur : PolyNatExpr} {gA gB : LeafGate} {x y acc : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env)
    (hc : c.eval x.length env < acc.length)
    (hA : (gA.instantiate x env).wf numY acc.length)
    (hB : (gB.instantiate x env).wf numY (acc.length + 1)) :
    (tplLeafMux c gA gB cur).SizeValid ∧
    GatesWf numY acc.length ((tplLeafMux c gA gB cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplLeafMux c gA gB cur).instantiate x env)).getD (acc.length + 5) false =
      if acc.getD (c.eval x.length env) false then evalGate y acc (gA.instantiate x env)
      else evalGate y (acc ++ [evalGate y acc (gA.instantiate x env)]) (gB.instantiate x env) := by
  let vA := evalGate y acc (gA.instantiate x env); let vB := evalGate y (acc ++ [vA]) (gB.instantiate x env)
  let z2 := acc ++ [vA, vB]
  have hz2Len : z2.length = acc.length + 2 := by simp [z2]
  obtain ⟨hvM, hwfM, hvalM⟩ := eval_tplMux (numY := numY) (c := c) (a := cur)
    (b := .add cur (.const 1)) (cur := .add cur (.const 2)) (x := x) (y := y) (acc := z2) (env := env)
    (by simp [hz2Len, hacc, PolyNatExpr.eval]) (by omega)
    (by simp [← hacc, hz2Len]) (by simp [PolyNatExpr.eval, ← hacc, hz2Len])
  refine ⟨⟨⟨trivial, trivial⟩, hvM⟩, ?_, ?_⟩
  · simp only [tplLeafMux, GateTemplate.instantiate, gatesWf_append, GatesWf,
      List.length_append, List.length_singleton]
    exact ⟨⟨⟨hA, trivial⟩, ⟨hB, trivial⟩⟩, by simpa [hz2Len] using hwfM⟩
  · simp only [tplLeafMux, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton]
    have ha : acc ++ [vA] ++ [vB] = z2 := by simp [z2]
    change (evalGatesAux y (acc ++ [vA] ++ [vB])
      ((tplMux c cur (.add cur (.const 1)) (.add cur (.const 2))).instantiate x env)).getD (acc.length + 5) false = _
    rw [ha, show acc.length + 5 = z2.length + 3 by omega, hvalM]
    have hzc : z2.getD (c.eval x.length env) false = acc.getD (c.eval x.length env) false := by
      simp [z2, List.getD_eq_getElem?_getD, List.getElem?_append_left hc]
    have hza : z2.getD (cur.eval x.length env) false = vA := by simp [z2, ← hacc, List.getD_eq_getElem?_getD]
    have hzb : z2.getD ((PolyNatExpr.add cur (.const 1)).eval x.length env) false = vB := by
      simp [z2, ← hacc, PolyNatExpr.eval, List.getD_eq_getElem?_getD]
    rw [hzc, hza, hzb]
/-- 7-gate biconditional on two leaf gates `gA`, `gB` (computes `decide (vA = vB)` at `cur + 6`). -/
def tplLeafIff (gA gB : LeafGate) (cur : PolyNatExpr) : GateTemplate :=
  .seq (.seq (.seq (.seq (.seq (.seq (.leaf gA) (.leaf gB)) (.leaf (.not cur))) (.leaf (.not (.add cur (.const 1)))))
    (.leaf (.and cur (.add cur (.const 1)))))
    (.leaf (.and (.add cur (.const 2)) (.add cur (.const 3)))))
    (.leaf (.or (.add cur (.const 4)) (.add cur (.const 5))))
/-- Exact 7-gate specification for `tplLeafIff`. -/
theorem eval_tplLeafIff {numY : ℕ} {gA gB : LeafGate} {cur : PolyNatExpr} {x y acc : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env) (hA : (gA.instantiate x env).wf numY acc.length)
    (hB : (gB.instantiate x env).wf numY (acc.length + 1)) :
    (tplLeafIff gA gB cur).SizeValid ∧ GatesWf numY acc.length ((tplLeafIff gA gB cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplLeafIff gA gB cur).instantiate x env)).getD (acc.length + 6) false =
      (evalGate y acc (gA.instantiate x env) ==
        evalGate y (acc ++ [evalGate y acc (gA.instantiate x env)]) (gB.instantiate x env)) := by
  refine ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ?_, ?_⟩
  · simp only [tplLeafIff, GateTemplate.instantiate, List.cons_append, List.nil_append, GatesWf,
      LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, ← hacc]
    exact ⟨hA, hB, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · simp only [tplLeafIff, GateTemplate.instantiate, List.cons_append, List.nil_append, evalGatesAux]
    set vA := evalGate y acc (gA.instantiate x env); set vB := evalGate y (acc ++ [vA]) (gB.instantiate x env)
    simp only [LeafGate.instantiate, evalGate, PolyNatExpr.eval, ← hacc, List.getD_eq_getElem?_getD,
      List.append_assoc, List.cons_append, List.nil_append, List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.sub_self, Nat.add_sub_cancel_left,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    cases vA <;> cases vB <;> rfl
end PNP.Wrathall76AlternatingQuantifierCore
