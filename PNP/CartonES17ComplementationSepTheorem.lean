/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import PNP.CartonES17TwoWayTwoTapeCore

/-!
# Non-Closure of Alternating Two-Way Two-Tape Automata Under Complementation (`CartonES17`)

Formalizes the main separation result (`Theorem 1`, `Lemma 2`, and `Lemma 3`) of Olivier Carton,
Léo Exibard, and Olivier Serre, *"Two-way Two-tape Automata"* (`arXiv:1710.00213v1` / *DLT 2017*,
`doi:10.1007/978-3-319-62809-7_10`, Section 4), together with explicit formal repairs for the
manuscript's edge cases (`[CES17-E1]` and `[CES17-E2]`):

1. **Permutation-Matrix Relation `permRel` & 2-Bit Binary Encoding `permRelAlpha` (Section 1):**
   Encodes each permutation `π : Equiv.Perm (Fin n)` as `n` columns of length `n` separated by `#`,
   with exact tape-2 length `2 * n^2 + 2 * n - 1` and midpoint `$` at position `M = n^2 + n` for
   `n ≥ 1` (and `(ε, $)` for `n = 0`), plus a 2-bit block encoding (`0 ↦ z₀ z₀`, `1 ↦ z₀ z₁`,
   `# ↦ z₁ z₀`, `$ ↦ z₁ z₁`) for every finite alphabet `|Σ| ≥ 2`.
2. **Explicit `2A2TA` Recognizing `permRel` and `permRelAlpha` (`Lemma 2`, Section 2):**
   - Deterministic Phase-1 checkers (`permZeroCaseDFA`, `formatSplitDFA`, `halfColsCheckDFA`) and
     alternating row-surjectivity checker (`halfRowsSurjAFA`) verifying `(a^n, σ₁ $ σ₂)` format,
     column lengths/weights, and row weights;
   - Universal Phase-2 inversion-loop checker (`phase2EqPermAFA`) with repaired right-side `⊣`
     acceptance (`[CES17-E1]`), proving `permRel ∈ 2A2TA` (`lemma2_permRel_in_2A2TA`) and lifting
     via a generic 2-bit block decoder (`decode2BitAFA`) to every alphabet with `z₀ ≠ z₁`
     (`lemma2_permRelAlpha_in_2A2TA`);
   - Formal negative control showing that omitting right-side `⊣` acceptance causes rejection of
     the valid `n = 2` identity pair `(a^2, 10 # 01 $ 10 # 01)`.
3. **Single-Slice Gluing, Pure-`ℕ` Pigeonhole, and `Theorem 1` (`Lemma 3`, Section 3):**
   Glues any two `ProofOfReject` certificates agreeing on a single fixed separator slice `τ_M`
   (`glue_proofOfReject_single_slice`), combines with pure-`ℕ` `((|Δ| + 2) ^ |Q|) ^ (n + 2) < n!`
   (`exists_pow_lt_factorial`) to prove `permRel ∉ co-2A2TA` and `permRelAlpha ∉ co-2A2TA`, and
   concludes `Theorem 1` (`theorem1_2A2TA_not_closed_compl`): `2A2TA` is not closed under
   complementation over any finite alphabet of cardinality `≥ 2`.
-/

set_option autoImplicit false

namespace PNP.CartonES17ComplementationSepTheorem

open PNP.RS59FiniteAutomataCore
open PNP.CartonES17TwoWayTwoTapeCore

/-! ## Section 1: Permutation-Matrix Encoding `permRel` and 2-Bit Alphabet Lifting -/

/-- Five-symbol alphabet `{a, 0, 1, #, $}` used in Carton–Exibard–Serre's permutation relation `P`. -/
inductive PermSym where
  -- Unary counter letter `a` (tape 1).
  | a
  -- Matrix entry `0`.
  | b0
  -- Matrix entry `1`.
  | b1
  -- Column separator `#`.
  | sep
  -- Half separator `$`.
  | mid
  deriving DecidableEq, Repr

/-- `Fintype` instance for `PermSym` (cardinality `5`). -/
instance instFintypePermSym : Fintype PermSym :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun i => match i.val with | 0 => .a | 1 => .b0 | 2 => .b1 | 3 => .sep | _ => .mid,
     fun s => match s with
       | .a => ⟨0, by decide⟩ | .b0 => ⟨1, by decide⟩ | .b1 => ⟨2, by decide⟩
       | .sep => ⟨3, by decide⟩ | .mid => ⟨4, by decide⟩,
     fun i => by
       rcases i with ⟨v, hv⟩
       rcases v with _ | _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s <;> rfl⟩

/-- Joins a list of blocks with a single separator symbol `s` between adjacent blocks. -/
def joinSep {α : Type} (s : α) : List (List α) → List α
  | [] => []
  | [w] => w
  | w :: w' :: rest => w ++ [s] ++ joinSep s (w' :: rest)

/-- Length of `joinSep s ws` when all blocks have common length `n`. -/
theorem joinSep_length_uniform {α : Type} (s : α) (n : ℕ) :
    ∀ ws : List (List α), (∀ w ∈ ws, w.length = n) →
      (joinSep s ws).length = if ws.length = 0 then 0 else ws.length * n + (ws.length - 1)
  | [], _ => rfl
  | [w], h => by simp [joinSep, h w (List.mem_cons_self ..)]
  | w :: w' :: rest, h => by
      have hw := h w (List.mem_cons_self ..)
      have ih := joinSep_length_uniform s n (w' :: rest) fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [joinSep, List.length_append, hw, List.length_cons, List.length_nil,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
      have hmul : (rest.length + 1 + 1) * n = n + (rest.length + 1) * n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

/-- Exact character lookup inside `joinSep s ws` when all blocks have length `n` (`n ≥ 1` or
even `n = 0`): block `c` occupies indices `c * (n + 1) .. c * (n + 1) + n - 1` and separator `s`
occupies `c * (n + 1) + n`. -/
theorem joinSep_getElem_bit {α : Type} (s : α) (n : ℕ) :
    ∀ (ws : List (List α)) (hw : ∀ w ∈ ws, w.length = n) (c : ℕ) (hc : c < ws.length)
      (r : ℕ) (hr : r < n) (hidx : c * (n + 1) + r < (joinSep s ws).length),
      (joinSep s ws)[c * (n + 1) + r]'hidx = (ws[c]'hc)[r]'(by rw [hw _ (List.getElem_mem hc)]; exact hr)
  | [], _, _, hc, _, _, _ => by cases hc
  | [w], _, c, hc, _, _, _ => by rcases show c = 0 by simp at hc; omega with rfl; simp [joinSep]
  | w :: w' :: rest, hw, c, hc, r, hr, hidx => by
      have hw0 : w.length = n := hw w (List.mem_cons_self ..)
      cases c with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, joinSep, List.append_assoc] at hidx ⊢
          rw [List.getElem_append_left (by omega)]; rfl
      | succ c' =>
          have hshift : (c' + 1) * (n + 1) + r = w.length + 1 + (c' * (n + 1) + r) := by
            rw [hw0, Nat.add_mul, Nat.one_mul]; omega
          simp only [joinSep, List.append_assoc] at hidx ⊢
          rw [List.getElem_append_right (by omega)]
          have hsub : (c' + 1) * (n + 1) + r - w.length = (c' * (n + 1) + r) + 1 := by omega
          have hlt' : c' * (n + 1) + r < (joinSep s (w' :: rest)).length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hidx; omega
          simp only [List.cons_append, List.nil_append]
          rw [show (s :: joinSep s (w' :: rest))[(c' + 1) * (n + 1) + r - w.length]'(by
              simp only [List.length_append, List.length_cons] at hidx ⊢; omega) =
              (joinSep s (w' :: rest))[c' * (n + 1) + r]'hlt' by simp [hsub]]
          exact joinSep_getElem_bit s n (w' :: rest) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
            c' (by simp at hc; omega) r hr hlt'

/-- Separator lookup inside `joinSep s ws` when all blocks have length `n`. -/
theorem joinSep_getElem_sep {α : Type} (s : α) (n : ℕ) :
    ∀ (ws : List (List α)), (∀ w ∈ ws, w.length = n) → ∀ (c : ℕ), c + 1 < ws.length →
      ∀ (hidx : c * (n + 1) + n < (joinSep s ws).length),
      (joinSep s ws)[c * (n + 1) + n]'hidx = s
  | [], _, _, hc, _ => by simp at hc
  | [_], _, _, hc, _ => by simp at hc
  | w :: w' :: rest, hw, c, hc, hidx => by
      have hw0 : w.length = n := hw w (List.mem_cons_self ..)
      cases c with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, joinSep, List.append_assoc] at hidx ⊢
          rw [List.getElem_append_right (by omega)]; simp [hw0]
      | succ c' =>
          have hshift : (c' + 1) * (n + 1) + n = w.length + 1 + (c' * (n + 1) + n) := by
            rw [hw0, Nat.add_mul, Nat.one_mul]; omega
          simp only [joinSep, List.append_assoc] at hidx ⊢
          rw [List.getElem_append_right (by omega)]
          have hsub : (c' + 1) * (n + 1) + n - w.length = (c' * (n + 1) + n) + 1 := by omega
          have hlt' : c' * (n + 1) + n < (joinSep s (w' :: rest)).length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at hidx; omega
          simp only [List.cons_append, List.nil_append]
          rw [show (s :: joinSep s (w' :: rest))[(c' + 1) * (n + 1) + n - w.length]'(by
              simp only [List.length_append, List.length_cons] at hidx ⊢; omega) =
              (joinSep s (w' :: rest))[c' * (n + 1) + n]'hlt' by simp [hsub]]
          exact joinSep_getElem_sep s n (w' :: rest) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
            c' (by simp only [List.length_cons] at hc ⊢; omega) hlt'

/-- Column encoding of row `r : Fin n`: length `n` over `{b0, b1}` with `b1` at position `r`. -/
def permCol (n : ℕ) (r : Fin n) : List PermSym :=
  List.ofFn fun i : Fin n => if i = r then .b1 else .b0

/-- Length of `permCol n r` is `n`. -/
@[simp] theorem permCol_length (n : ℕ) (r : Fin n) : (permCol n r).length = n := by
  simp [permCol]

/-- Lookup into `permCol n r` at index `k < n`. -/
theorem permCol_getElem (n : ℕ) (r : Fin n) (k : ℕ) (hk : k < n) :
    (permCol n r)[k]'(by simp [hk]) = if k = r.val then .b1 else .b0 := by
  simp [permCol, Fin.ext_iff]

/-- Encodes a permutation `π : Equiv.Perm (Fin n)` as `c_0 # c_1 # ... # c_{n-1}` (and `[]` for
`n = 0`). -/
def encodePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : List PermSym :=
  joinSep .sep (List.ofFn fun c : Fin n => permCol n (π c))

/-- Exact length of `encodePerm π`: `0` when `n = 0`, and `n * n + n - 1` when `n ≥ 1`. -/
theorem encodePerm_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (encodePerm π).length = if n = 0 then 0 else n * n + (n - 1) := by
  unfold encodePerm
  have h := joinSep_length_uniform PermSym.sep n (List.ofFn fun c : Fin n => permCol n (π c))
    (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨c, rfl⟩ := hw; exact permCol_length n (π c))
  rw [h]; simp

/-- Exact bit lookup in `encodePerm π`: entry `(c, r)` is `b1` iff `r = (π c).val`. -/
theorem encodePerm_getElem_bit {n : ℕ} (π : Equiv.Perm (Fin n)) (c r : Fin n)
    (hidx : c.val * (n + 1) + r.val < (encodePerm π).length) :
    (encodePerm π)[c.val * (n + 1) + r.val]'hidx = if r = π c then .b1 else .b0 := by
  unfold encodePerm at hidx ⊢
  have h := joinSep_getElem_bit PermSym.sep n (List.ofFn fun x : Fin n => permCol n (π x))
    (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨x, rfl⟩ := hw; exact permCol_length n (π x))
    c.val (by simp [c.isLt]) r.val r.isLt hidx
  rw [h]
  simp [permCol, Fin.ext_iff]

/-- Exact separator lookup in `encodePerm π`: position `c * (n + 1) + n` (`c + 1 < n`) holds `#`. -/
theorem encodePerm_getElem_sep {n : ℕ} (π : Equiv.Perm (Fin n)) (c : ℕ) (hc : c + 1 < n)
    (hidx : c * (n + 1) + n < (encodePerm π).length) :
    (encodePerm π)[c * (n + 1) + n]'hidx = .sep := by
  unfold encodePerm at hidx ⊢
  exact joinSep_getElem_sep PermSym.sep n (List.ofFn fun x : Fin n => permCol n (π x))
    (fun w hw => by rw [List.mem_ofFn] at hw; obtain ⟨x, rfl⟩ := hw; exact permCol_length n (π x))
    c (by simp [hc]) hidx

/-- Every character of `encodePerm π` lies in `{b0, b1, sep}` (never `a` or `mid`). -/
theorem encodePerm_mem_ne_mid {n : ℕ} (π : Equiv.Perm (Fin n)) {x : PermSym}
    (hx : x ∈ encodePerm π) : x = .b0 ∨ x = .b1 ∨ x = .sep := by
  have hgo : ∀ ws : List (List PermSym), (∀ w ∈ ws, ∀ y ∈ w, y = .b0 ∨ y = .b1) →
      ∀ y ∈ joinSep .sep ws, y = .b0 ∨ y = .b1 ∨ y = .sep := by
    intro ws; induction ws with
    | nil => intro _ _ h; cases h
    | cons w rest ih =>
        intro hall y hy; cases rest with
        | nil => rcases hall w (List.mem_cons_self ..) y hy with h | h <;> simp [h]
        | cons w' rest' =>
            simp only [joinSep, List.mem_append, List.mem_singleton] at hy
            rcases hy with (hw | rfl) | hrest
            · rcases hall w (List.mem_cons_self ..) y hw with h | h <;> simp [h]
            · exact Or.inr (Or.inr rfl)
            · exact ih (fun z hz => hall z (List.mem_cons_of_mem _ hz)) y hrest
  refine hgo _ (fun w hw y hy => ?_) x hx
  rw [List.mem_ofFn] at hw; obtain ⟨c, rfl⟩ := hw; unfold permCol at hy; rw [List.mem_ofFn] at hy
  obtain ⟨r, rfl⟩ := hy; by_cases h : r = π c <;> simp [h]

/-- `encodePerm` is injective on `Equiv.Perm (Fin n)`. -/
theorem encodePerm_injective {n : ℕ} : Function.Injective (encodePerm (n := n)) := by
  intro π₁ π₂ heq; ext c
  have hne : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)
  have hlen : (encodePerm π₁).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne, ↓reduceIte]
  have hidx : c.val * (n + 1) + (π₁ c).val < (encodePerm π₁).length := by
    rw [hlen]; have hc := c.isLt; have hr := (π₁ c).isLt
    have hmul : c.val * (n + 1) ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (n - 1) * (n + 1) + n = n * n + (n - 1) := by
      cases n with
      | zero => omega
      | succ m =>
          simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega
  have h1 := encodePerm_getElem_bit π₁ c (π₁ c) hidx
  have hidx2 : c.val * (n + 1) + (π₁ c).val < (encodePerm π₂).length := by rwa [← heq]
  have hget : (encodePerm π₁)[c.val * (n + 1) + (π₁ c).val]'hidx =
      (encodePerm π₂)[c.val * (n + 1) + (π₁ c).val]'hidx2 := by simp [heq]
  rw [h1, encodePerm_getElem_bit π₂ c (π₁ c) hidx2] at hget; simp only [↓reduceIte] at hget
  by_cases h : π₁ c = π₂ c
  · exact congrArg Fin.val h
  · simp [h] at hget

/-- Carton–Exibard–Serre's permutation relation `P` over `PermSym = {a, 0, 1, #, $}`:
`(a^n, c_1 # ... # c_n $ c_1 # ... # c_n)` for `n ∈ ℕ` and `(c_1, ..., c_n) ∈ S_n`
(including `(ε, $)` at `n = 0`). -/
def permRel (u v : List PermSym) : Prop :=
  ∃ (n : ℕ) (π : Equiv.Perm (Fin n)),
    u = List.replicate n .a ∧ v = encodePerm π ++ [.mid] ++ encodePerm π

/-- Formal `[CES17-E2]` receipt: for every `n ≥ 1` and `π : Equiv.Perm (Fin n)`, the true tape-2
word length is `2 * n^2 + 2 * n - 1` (strictly exceeding the manuscript's `2 * n + 2` for `n ≥ 2`),
and the central `$` sits at 1-based tape position `M = n^2 + n`. -/
theorem erratum_E2_tape2_length_and_mid {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (encodePerm π ++ [PermSym.mid] ++ encodePerm π).length = 2 * n * n + 2 * n - 1 ∧
    (2 ≤ n → 2 * n + 2 < (encodePerm π ++ [PermSym.mid] ++ encodePerm π).length) ∧
    tapeAt (encodePerm π ++ [PermSym.mid] ++ encodePerm π)
      ⟨n * n + n, by
        have hlen := encodePerm_length π; have hne : n ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hlen; simp only [List.length_append, List.length_singleton, hlen]
        have : 1 ≤ n * n := Nat.mul_pos hn hn; omega⟩ = .sym .mid := by
  have hne : n ≠ 0 := by omega
  have hlen : (encodePerm π).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne, ↓reduceIte]
  have hnn : 1 ≤ n * n := Nat.mul_pos hn hn
  have h2nn : 2 * n * n = n * n + n * n := by rw [Nat.two_mul, Nat.add_mul]
  have htot : (encodePerm π ++ [PermSym.mid] ++ encodePerm π).length = 2 * n * n + 2 * n - 1 := by
    simp only [List.length_append, List.length_singleton, hlen]; omega
  refine ⟨htot, fun hn2 => by have := Nat.mul_le_mul_right n hn2; omega, ?_⟩
  rw [tapeAt_interior _ (by dsimp only; omega) (by dsimp only; rw [htot]; omega)]; congr 1
  rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_append_right (by dsimp only; omega)]
  simp [show n * n + n - 1 = (encodePerm π).length by omega]

/-- 2-bit block encoding of `PermSym` over any pair of distinct letters `(z₀, z₁)`:
`0 ↦ z₀ z₀`, `1 ↦ z₀ z₁`, `# ↦ z₁ z₀`, `$ ↦ z₁ z₁`. -/
def encPermSym {α : Type} (z₀ z₁ : α) : PermSym → List α
  | .b0 => [z₀, z₀] | .b1 => [z₀, z₁] | .sep => [z₁, z₀] | .mid => [z₁, z₁] | .a => [z₀, z₀]

/-- Word-level 2-bit block encoding `encPermWord z₀ z₁ v`. -/
def encPermWord {α : Type} (z₀ z₁ : α) (v : List PermSym) : List α := v.flatMap (encPermSym z₀ z₁)

/-- Length of `encPermWord z₀ z₁ v` is `2 * v.length`. -/
@[simp] theorem encPermWord_length {α : Type} (z₀ z₁ : α) (v : List PermSym) :
    (encPermWord z₀ z₁ v).length = 2 * v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
      unfold encPermWord at ih ⊢; simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      cases x <;> simp [encPermSym] <;> omega

/-- `encPermWord` distributes over concatenation. -/
@[simp] theorem encPermWord_append {α : Type} (z₀ z₁ : α) (v₁ v₂ : List PermSym) :
    encPermWord z₀ z₁ (v₁ ++ v₂) = encPermWord z₀ z₁ v₁ ++ encPermWord z₀ z₁ v₂ := by
  simp [encPermWord, List.flatMap_append]

/-- Injectivity of `encPermWord z₀ z₁` on words over `{b0, b1, sep, mid}` when `z₀ ≠ z₁`. -/
theorem encPermWord_injective {α : Type} {z₀ z₁ : α} (hne : z₀ ≠ z₁) :
    ∀ {v₁ v₂ : List PermSym}, (∀ x ∈ v₁, x ≠ .a) → (∀ x ∈ v₂, x ≠ .a) →
      encPermWord z₀ z₁ v₁ = encPermWord z₀ z₁ v₂ → v₁ = v₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by have hl := congrArg List.length h; simp at hl
  | x :: xs, y :: ys, hx, hy, h => by
      have hxa := hx x (List.mem_cons_self ..); have hya := hy y (List.mem_cons_self ..)
      simp only [encPermWord, List.flatMap_cons] at h
      cases x <;> cases y <;> simp only [encPermSym, List.cons_append, List.nil_append, List.cons.injEq] at h
      all_goals first
        | exact absurd rfl hxa | exact absurd rfl hya
        | exact absurd h.1 hne | exact absurd h.1.symm hne
        | exact absurd h.2.1 hne | exact absurd h.2.1.symm hne
        | exact congrArg _ (encPermWord_injective hne
            (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h.2.2)

/-- 2-bit encoded permutation relation `P_2` lifted to any alphabet `α` with `z₀ ≠ z₁` (`[CES17-E1]`). -/
def permRelAlpha {α : Type} (z₀ z₁ : α) (u v : List α) : Prop :=
  ∃ (n : ℕ) (π : Equiv.Perm (Fin n)),
    u = List.replicate n z₀ ∧ v = encPermWord z₀ z₁ (encodePerm π ++ [.mid] ++ encodePerm π)

/-- Binary-alphabet permutation relation `P_2 ⊆ {0, 1}^* × {0, 1}^*` (`[CES17-E1]`). -/
abbrev permRelBin : List Bool → List Bool → Prop := permRelAlpha false true

/-! ## Section 2: `Lemma 2` — Explicit `2A2TA` for `permRel` and `permRelAlpha` -/

/-! ### 2.1 Deterministic Phase-1 Checkers (`n = 0`, Tape-1/Split, Columns, and Rows) -/

/-- Control states of the 4-state `2D2TA` recognizing `{(ε, $)}` (`n = 0` branch, `[CES17-E1]`). -/
inductive ZeroCaseQ where
  -- At `(0, 0)`: step `(R, R)`.
  | s0
  -- At `(1, 1)`: require `(⊣, $)` and step `(.Stay, .R)`.
  | s1
  -- At `(1, 2)`: require `(⊣, ⊣)` and accept.
  | s2
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `ZeroCaseQ`. -/
instance instFintypeZeroCaseQ : Fintype ZeroCaseQ :=
  Fintype.ofEquiv (Fin 4)
    ⟨fun i => match i.val with | 0 => .s0 | 1 => .s1 | 2 => .s2 | _ => .acc,
     fun s => match s with
       | .s0 => ⟨0, by decide⟩ | .s1 => ⟨1, by decide⟩ | .s2 => ⟨2, by decide⟩ | .acc => ⟨3, by decide⟩,
     fun i => by rcases i with ⟨v, hv⟩; rcases v with _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s <;> rfl⟩

/-- `2D2TA` recognizing exactly `{(ε, $)}`. -/
def permZeroCaseDFA : TwoWayTwoTapeDFA ZeroCaseQ PermSym where
  start := .s0
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s, a₁, a₂ with
    | .s0, .leftEnd, .leftEnd => some (.s1, .R, .R)
    | .s1, .rightEnd, .sym .mid => some (.s2, .Stay, .R)
    | .s2, .rightEnd, .rightEnd => some (.acc, .Stay, .Stay)
    | _, _, _ => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | s0 => cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; decide
    | s1 =>
        cases a₁ with
        | rightEnd =>
            cases a₂ with
            | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; decide
            | _ => simp at h
        | _ => simp at h
    | s2 => cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; decide
    | acc => simp at h

/-- `permZeroCaseDFA` accepts `(u, v)` if and only if `u = [] ∧ v = [.mid]`. -/
theorem permZeroCaseDFA_accepts_iff (u v : List PermSym) :
    permZeroCaseDFA.Accepts u v ↔ u = [] ∧ v = [.mid] := by
  unfold TwoWayTwoTapeDFA.Accepts
  have hs0 : permZeroCaseDFA.stepCfg u v (initCfg u.length v.length .s0) = some ⟨.s1, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ :=
    (permZeroCaseDFA.stepCfg_eq_some_iff u v _ _).mpr
      ⟨.R, .R, rfl, by simp [initCfg, Move3.stepPos], by simp [initCfg, Move3.stepPos]⟩
  rw [show initCfg u.length v.length permZeroCaseDFA.start = initCfg u.length v.length .s0 from rfl,
    dfa_accepts_step_iff _ _ _ rfl hs0]
  cases u with
  | cons x us =>
      have ht1 : tapeAt (x :: us) ⟨1, by simp⟩ = .sym x := tapeAt_interior _ (by dsimp only; omega) (by simp)
      have hn : permZeroCaseDFA.stepCfg (x :: us) v ⟨.s1, ⟨1, by simp⟩, ⟨1, by omega⟩⟩ = none :=
        (permZeroCaseDFA.stepCfg_eq_none_iff _ _ _).mpr (by dsimp only [permZeroCaseDFA]; rw [ht1])
      exact ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn), fun ⟨h, _⟩ => by cases h⟩
  | nil =>
      cases v with
      | nil =>
          have hn : permZeroCaseDFA.stepCfg [] [] ⟨.s1, ⟨1, by decide⟩, ⟨1, by decide⟩⟩ = none := by decide
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn), fun ⟨_, h⟩ => by cases h⟩
      | cons b rest =>
          have ht1 : tapeAt ([] : List PermSym) ⟨1, by decide⟩ = .rightEnd := rfl
          have ht2 : tapeAt (b :: rest) ⟨1, by simp⟩ = .sym b := tapeAt_interior _ (by dsimp only; omega) (by simp)
          by_cases hb : b = .mid
          · subst hb
            have hs1 : permZeroCaseDFA.stepCfg [] (.mid :: rest) ⟨.s1, ⟨1, by decide⟩, ⟨1, by simp⟩⟩ =
                some ⟨.s2, ⟨1, by decide⟩, ⟨2, by simp⟩⟩ :=
              (permZeroCaseDFA.stepCfg_eq_some_iff _ _ _ _).mpr
                ⟨.Stay, .R, by dsimp only [permZeroCaseDFA]; rw [ht1, ht2], rfl, by simp [Move3.stepPos]⟩
            rw [dfa_accepts_step_iff _ _ _ rfl hs1]
            cases rest with
            | nil =>
                have hs2 : permZeroCaseDFA.stepCfg [] [.mid] ⟨.s2, ⟨1, by decide⟩, ⟨2, by decide⟩⟩ =
                    some ⟨.acc, ⟨1, by decide⟩, ⟨2, by decide⟩⟩ := by decide
                rw [dfa_accepts_step_iff _ _ _ rfl hs2]; exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨0, _, rfl, rfl⟩⟩
            | cons c cs =>
                have ht3 : tapeAt (PermSym.mid :: c :: cs) ⟨2, by simp⟩ = .sym c :=
                  tapeAt_interior _ (by dsimp only; omega) (by simp)
                have hn : permZeroCaseDFA.stepCfg [] (.mid :: c :: cs) ⟨.s2, ⟨1, by decide⟩, ⟨2, by simp⟩⟩ = none :=
                  (permZeroCaseDFA.stepCfg_eq_none_iff _ _ _).mpr (by dsimp only [permZeroCaseDFA]; rw [ht1, ht3])
                exact ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn), fun ⟨_, h⟩ => by cases h⟩
          · have hn : permZeroCaseDFA.stepCfg [] (b :: rest) ⟨.s1, ⟨1, by decide⟩, ⟨1, by simp⟩⟩ = none :=
              (permZeroCaseDFA.stepCfg_eq_none_iff _ _ _).mpr
                (by dsimp only [permZeroCaseDFA]; rw [ht1, ht2]; cases b <;> first | exact absurd rfl hb | rfl)
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn),
              fun ⟨_, h⟩ => absurd (List.cons.inj h).1 hb⟩

/-- Control states for checking `u = a^n` (`n ≥ 1`) and `v = σ₁ $ σ₂` with `σ₁, σ₂ ∈ {0, 1, #}^*`. -/
inductive FormatSplitQ where
  -- At `(0, 0)`: step `(R, R)`.
  | init
  -- Scanning tape 1 verifying `a^+` (after at least one `a`).
  | scanU (seenA : Bool)
  -- Scanning tape 2 verifying `{0, 1, #}^* $ {0, 1, #}^*` (`seenMid = false / true`).
  | scanV (seenMid : Bool)
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `FormatSplitQ`. -/
instance instFintypeFormatSplitQ : Fintype FormatSplitQ :=
  Fintype.ofEquiv (Bool ⊕ Bool ⊕ Bool)
    ⟨fun x => (match x with
        | .inl false => .init | .inl true => .acc
        | .inr (.inl b) => .scanU b | .inr (.inr b) => .scanV b),
     fun s => (match s with
        | .init => .inl false | .acc => .inl true
        | .scanU b => .inr (.inl b) | .scanV b => .inr (.inr b)),
     fun x => by rcases x with b | b | b <;> cases b <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- `2D2TA` verifying `u = a^n` (`n ≥ 1`) and `v = σ₁ ++ [.mid] ++ σ₂` with `σ₁, σ₂ ∈ {0, 1, #}^*`. -/
def formatSplitDFA : TwoWayTwoTapeDFA FormatSplitQ PermSym where
  start := .init
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .init => match a₁, a₂ with | .leftEnd, .leftEnd => some (.scanU false, .R, .R) | _, _ => none
    | .scanU seen => match a₁ with
        | .sym .a => some (.scanU true, .R, .Stay)
        | .rightEnd => if seen then some (.scanV false, .Stay, .Stay) else none
        | _ => none
    | .scanV seenM => match a₂ with
        | .sym .b0 | .sym .b1 | .sym .sep => some (.scanV seenM, .Stay, .R)
        | .sym .mid => if !seenM then some (.scanV true, .Stay, .R) else none
        | .rightEnd => if seenM then some (.acc, .Stay, .Stay) else none
        | _ => none
    | .acc => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | init =>
        cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; decide
    | scanU seen =>
        cases a₁ with
        | leftEnd => simp at h
        | rightEnd => cases seen <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
        | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
    | scanV seenM =>
        cases a₂ with
        | leftEnd => simp at h
        | rightEnd => cases seenM <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
        | sym b =>
            cases b <;> cases seenM <;> simp at h <;>
              (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | acc => simp at h

/-- Exact specification of `formatSplitDFA`. -/
theorem formatSplitDFA_accepts_iff (u v : List PermSym) :
    formatSplitDFA.Accepts u v ↔
      (1 ≤ u.length ∧ u = List.replicate u.length .a) ∧
      ∃ σ₁ σ₂ : List PermSym, v = σ₁ ++ [.mid] ++ σ₂ ∧
        (∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep) ∧
        (∀ x ∈ σ₂, x = .b0 ∨ x = .b1 ∨ x = .sep) := by
  let D := formatSplitDFA
  let acc (c : Cfg FormatSplitQ u.length v.length) : Prop := ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  have hscanV : ∀ (i : Fin (u.length + 2)) (d : ℕ) (j : Fin (v.length + 2)) (seenM : Bool),
      v.length + 1 - j.val = d → 1 ≤ j.val →
      (acc ⟨.scanV seenM, i, j⟩ ↔
        if seenM then ∀ k, j.val - 1 ≤ k → (hk : k < v.length) → v[k]'hk = .b0 ∨ v[k]'hk = .b1 ∨ v[k]'hk = .sep
        else ∃ p, j.val - 1 ≤ p ∧ ∃ hp : p < v.length, v[p]'hp = .mid ∧
          (∀ k, j.val - 1 ≤ k → k < p → (hk : k < v.length) → v[k]'hk = .b0 ∨ v[k]'hk = .b1 ∨ v[k]'hk = .sep) ∧
          (∀ k, p < k → (hk : k < v.length) → v[k]'hk = .b0 ∨ v[k]'hk = .b1 ∨ v[k]'hk = .sep)) := by
    intro i d; induction d with
    | zero =>
        intro j seenM hd hj1
        have ht : tapeAt v j = .rightEnd := (tapeAt_eq_rightEnd_iff v j).mpr (by have := j.isLt; omega)
        cases seenM with
        | true =>
            have hs : D.stepCfg u v ⟨.scanV true, i, j⟩ = some ⟨.acc, i, j⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, formatSplitDFA, ht], rfl, rfl⟩
            rw [hst _ _ rfl hs]; simp only [↓reduceIte]
            exact ⟨fun _ k _ hk => by have := j.isLt; omega, fun _ => ⟨0, _, rfl, rfl⟩⟩
        | false =>
            have hn : D.stepCfg u v ⟨.scanV false, i, j⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, formatSplitDFA, ht])
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn),
              fun ⟨_, _, _, _⟩ => by have := j.isLt; omega⟩
    | succ d ih =>
        intro j seenM hd hj1; have hjle : j.val ≤ v.length := by have := j.isLt; omega
        have ht : tapeAt v j = .sym (v[j.val - 1]'(by omega)) := tapeAt_interior v (by omega) hjle
        have hstepR : Move3.stepPos v.length j .R = some ⟨j.val + 1, by omega⟩ := by
          simp [Move3.stepPos, show j.val + 1 < v.length + 2 by omega]
        cases hch : v[j.val - 1]'(by omega) with
        | a =>
            have hn : D.stepCfg u v ⟨.scanV seenM, i, j⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, formatSplitDFA, ht, hch])
            refine ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn), fun h => ?_⟩
            cases seenM with
            | true =>
                simp only [↓reduceIte] at h
                have := h (j.val - 1) le_rfl (by omega); rw [hch] at this; rcases this with h | h | h <;> cases h
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨p, hp1, hp2, hpmid, hpre, _⟩ := h
                by_cases heq : p = j.val - 1
                · subst heq; rw [hch] at hpmid; cases hpmid
                · have := hpre (j.val - 1) le_rfl (by omega) (by omega)
                  rw [hch] at this; rcases this with h | h | h <;> cases h
        | mid =>
            cases seenM with
            | true =>
                have hn : D.stepCfg u v ⟨.scanV true, i, j⟩ = none :=
                  (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, formatSplitDFA, ht, hch])
                simp only [↓reduceIte]; refine ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn), fun h => ?_⟩
                have := h (j.val - 1) le_rfl (by omega); rw [hch] at this; rcases this with h | h | h <;> cases h
            | false =>
                have hs : D.stepCfg u v ⟨.scanV false, i, j⟩ = some ⟨.scanV true, i, ⟨j.val + 1, by omega⟩⟩ :=
                  (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R, by simp [D, formatSplitDFA, ht, hch], rfl, hstepR⟩
                rw [hst _ _ rfl hs, ih ⟨j.val + 1, by omega⟩ true (by dsimp only; omega) (by dsimp only; omega)]
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun hpost => ⟨j.val - 1, le_rfl, by omega, hch, fun _ _ _ _ => by omega,
                    fun k _ hk2 => hpost k (by omega) hk2⟩,
                  fun ⟨p, hp1, _, _, hpre, hpost⟩ => ?_⟩
                have hp_eq : p = j.val - 1 := by
                  by_contra hne; have := hpre (j.val - 1) le_rfl (by omega) (by omega)
                  rw [hch] at this; rcases this with h | h | h <;> cases h
                exact fun k _ hk2 => hpost k (by omega) hk2
        | b0 | b1 | sep =>
            have hgood : v[j.val - 1]'(by omega) = .b0 ∨ v[j.val - 1]'(by omega) = .b1 ∨
                v[j.val - 1]'(by omega) = .sep := by simp [hch]
            have hs : D.stepCfg u v ⟨.scanV seenM, i, j⟩ = some ⟨.scanV seenM, i, ⟨j.val + 1, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R, by simp [D, formatSplitDFA, ht, hch], rfl, hstepR⟩
            rw [hst _ _ rfl hs, ih ⟨j.val + 1, by omega⟩ seenM (by dsimp only; omega) (by dsimp only; omega)]
            cases seenM with
            | true =>
                simp only [↓reduceIte]
                exact ⟨fun h k hk1 hk2 => if heq : k = j.val - 1 then heq ▸ hgood else h k (by omega) hk2,
                  fun h k hk1 hk2 => h k (by omega) hk2⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun ⟨p, _, hp2, hpmid, hpre, hpost⟩ => ⟨p, by omega, hp2, hpmid,
                    fun k _ hk2 hk3 => if heq : k = j.val - 1 then heq ▸ hgood else hpre k (by omega) hk2 hk3, hpost⟩,
                  fun ⟨p, _, hp2, hpmid, hpre, hpost⟩ =>
                    have hpne : p ≠ j.val - 1 := fun heq => by subst heq; rw [hch] at hpmid; cases hpmid
                    ⟨p, by omega, hp2, hpmid, fun k _ hk2 hk3 => hpre k (by omega) hk2 hk3, hpost⟩⟩
  have hscanU : ∀ (d : ℕ) (i : Fin (u.length + 2)) (seenA : Bool), u.length + 1 - i.val = d → 1 ≤ i.val →
      (acc ⟨.scanU seenA, i, ⟨1, by omega⟩⟩ ↔
        (seenA = true ∨ i.val ≤ u.length) ∧ (∀ k, i.val - 1 ≤ k → (hk : k < u.length) → u[k]'hk = .a) ∧
        acc ⟨.scanV false, ⟨u.length + 1, by omega⟩, ⟨1, by omega⟩⟩) := by
    intro d; induction d with
    | zero =>
        intro i seenA hd hi1; have hilast : i.val = u.length + 1 := by have := i.isLt; omega
        have ht : tapeAt u i = .rightEnd := (tapeAt_eq_rightEnd_iff u i).mpr hilast
        cases seenA with
        | false =>
            have hn : D.stepCfg u v ⟨.scanU false, i, ⟨1, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, formatSplitDFA, ht])
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn),
              fun ⟨h, _⟩ => by rcases h with h1 | h2; cases h1; omega⟩
        | true =>
            have hs : D.stepCfg u v ⟨.scanU true, i, ⟨1, by omega⟩⟩ = some ⟨.scanV false, i, ⟨1, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, formatSplitDFA, ht], rfl, rfl⟩
            rw [hst _ _ rfl hs, show i = ⟨u.length + 1, by omega⟩ from Fin.ext hilast]
            exact ⟨fun h => ⟨Or.inl rfl, fun _ hk1 _ => by dsimp only at hk1; omega, h⟩, fun ⟨_, _, h⟩ => h⟩
    | succ d ih =>
        intro i seenA hd hi1; have hile : i.val ≤ u.length := by have := i.isLt; omega
        have ht : tapeAt u i = .sym (u[i.val - 1]'(by omega)) := tapeAt_interior u (by omega) hile
        cases hch : u[i.val - 1]'(by omega) with
        | a =>
            have hs : D.stepCfg u v ⟨.scanU seenA, i, ⟨1, by omega⟩⟩ =
                some ⟨.scanU true, ⟨i.val + 1, by omega⟩, ⟨1, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .Stay, by simp [D, formatSplitDFA, ht, hch],
                by simp [Move3.stepPos, show i.val + 1 < u.length + 2 by omega], rfl⟩
            rw [hst _ _ rfl hs, ih ⟨i.val + 1, by omega⟩ true (by dsimp only; omega) (by dsimp only; omega)]
            exact ⟨fun ⟨_, hall, hV⟩ => ⟨Or.inr hile, fun k hk1 hk2 =>
                if heq : k = i.val - 1 then heq ▸ hch else hall k (by dsimp only; omega) hk2, hV⟩,
              fun ⟨_, hall, hV⟩ => ⟨Or.inl rfl, fun k hk1 hk2 => hall k (by dsimp only at hk1; omega) hk2, hV⟩⟩
        | b0 | b1 | sep | mid =>
            have hn : D.stepCfg u v ⟨.scanU seenA, i, ⟨1, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, formatSplitDFA, ht, hch])
            refine ⟨fun h => absurd h (dfa_not_accepts_of_none _ _ _ rfl hn), fun ⟨_, hall, _⟩ => ?_⟩
            have := hall (i.val - 1) le_rfl (by omega); rw [hch] at this; cases this
  have hinit : D.stepCfg u v (initCfg u.length v.length .init) = some ⟨.scanU false, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ :=
    (D.stepCfg_eq_some_iff u v _ _).mpr
      ⟨.R, .R, rfl, by simp [initCfg, Move3.stepPos], by simp [initCfg, Move3.stepPos]⟩
  change acc (initCfg u.length v.length .init) ↔ _
  rw [hst _ _ rfl hinit, hscanU u.length ⟨1, by omega⟩ false (by dsimp only; omega) le_rfl,
    hscanV ⟨u.length + 1, by omega⟩ v.length ⟨1, by omega⟩ false (by dsimp only; omega) le_rfl]
  simp only [Bool.false_eq_true, false_or, Nat.sub_self, Nat.zero_le, true_imp_iff, ↓reduceIte]
  constructor
  · rintro ⟨hu1, hua, ⟨p, _, hp, hpmid, hpre, hpost⟩⟩
    refine ⟨⟨hu1, List.ext_getElem (by simp) fun k hk _ => by simp [hua k hk]⟩, v.take p, v.drop (p + 1), ?_, ?_, ?_⟩
    · have h1 : v.take p ++ [v[p]'hp] ++ v.drop (p + 1) = v := by
        rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
      rw [hpmid] at h1; exact h1.symm
    · intro x hx; rw [List.mem_iff_getElem] at hx; obtain ⟨k, hk, rfl⟩ := hx
      have hkl : k < p := by simp at hk; omega
      rw [List.getElem_take]; exact hpre k hkl (by omega)
    · intro x hx; rw [List.mem_iff_getElem] at hx; obtain ⟨k, hk, rfl⟩ := hx
      rw [List.getElem_drop]; exact hpost (p + 1 + k) (by omega) (by simp at hk; omega)
  · rintro ⟨⟨hu1, hurep⟩, σ₁, σ₂, rfl, h1, h2⟩
    refine ⟨hu1, fun k hk => by rw [List.getElem_of_eq hurep]; simp, σ₁.length, trivial, by simp, ?_, ?_, ?_⟩
    · rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
    · intro k hkl _
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hkl]; exact h1 _ (List.getElem_mem hkl)
    · intro k hkp hklt
      have hlt2 : k - (σ₁ ++ [PermSym.mid]).length < σ₂.length := by
        simp only [List.length_append, List.length_singleton] at hklt ⊢; omega
      rw [List.getElem_append_right (by simp; omega)]; exact h2 _ (List.getElem_mem hlt2)

/-- Helper predicate: a half-word `σ` has `m` `#`-separated blocks, each of length `n` over
`{b0, b1}` containing at least one `b1` — specifically `σ = joinSep .sep cols` with `cols.length = m`,
`∀ c ∈ cols, c.length = n ∧ c.count .b1 = 1 ∧ ∀ x ∈ c, x = .b0 ∨ x = .b1`. -/
def ValidColsHalf (n : ℕ) (σ : List PermSym) : Prop :=
  ∃ cols : List (List PermSym), cols.length = n ∧ σ = joinSep .sep cols ∧
    ∀ c ∈ cols, c.length = n ∧ c.count .b1 = 1 ∧ ∀ x ∈ c, x = .b0 ∨ x = .b1

/-- Helper: end-of-half tape symbol (`$` on left half `false`, `⊣` on right half `true`). -/
def halfEndSym (side : Bool) : TapeSym PermSym :=
  if side then .rightEnd else .sym .mid

/-- Helper: start-of-half tape symbol (`⊢` on left half `false`, `$` on right half `true`). -/
def halfStartSym (side : Bool) : TapeSym PermSym :=
  if side then .sym .mid else .leftEnd

/-- Control states for Pass-A block checking on half `side`: verifies every `#`-separated block
has length `n` over `{b0, b1}` with exact weight `1`. -/
inductive HalfColsQ where
  -- At `(0, 0)`: move head 2 to start delimiter (`⊢` or `$`).
  | seekStart
  -- At `(0, delim)` before a block: step `(R, R)` into `scanCol false`.
  | colStart
  -- Scanning a block against `a^n` tracking whether `b1` was seen.
  | scanCol (seen1 : Bool)
  -- Rewinding head 1 to `0` between blocks.
  | rewindU
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `HalfColsQ` (cardinality `6`). -/
instance instFintypeHalfColsQ : Fintype HalfColsQ :=
  Fintype.ofEquiv (Fin 6)
    ⟨fun i => match i.val with
      | 0 => .seekStart | 1 => .colStart | 2 => .scanCol false
      | 3 => .scanCol true | 4 => .rewindU | _ => .acc,
     fun s => match s with
      | .seekStart => ⟨0, by decide⟩ | .colStart => ⟨1, by decide⟩
      | .scanCol false => ⟨2, by decide⟩ | .scanCol true => ⟨3, by decide⟩
      | .rewindU => ⟨4, by decide⟩ | .acc => ⟨5, by decide⟩,
     fun i => by rcases i with ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s with | scanCol b => cases b <;> rfl | _ => rfl⟩

/-- Deterministic `2D2TA` checking that half `side` is a non-empty `#`-separated sequence of length-`n`
weight-1 blocks over `{b0, b1}`. -/
def halfColsCheckDFA (side : Bool) : TwoWayTwoTapeDFA HalfColsQ PermSym where
  start := .seekStart
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .seekStart =>
        if a₂ == halfStartSym side then some (.colStart, .Stay, .Stay)
        else match a₂ with | .rightEnd => none | _ => some (.seekStart, .Stay, .R)
    | .colStart => match a₁, a₂ with
        | .rightEnd, _ => none
        | _, .rightEnd => none
        | _, _ => some (.scanCol false, .R, .R)
    | .scanCol seen1 => match a₁ with
        | .rightEnd =>
            if !seen1 then none
            else if a₂ == .sym .sep then some (.rewindU, .L, .Stay)
            else if a₂ == halfEndSym side then some (.acc, .Stay, .Stay)
            else none
        | .sym .a => match a₂ with
            | .sym .b0 => some (.scanCol seen1, .R, .R)
            | .sym .b1 => if seen1 then none else some (.scanCol true, .R, .R)
            | _ => none
        | .sym _ => none
        | .leftEnd => none
    | .rewindU => match a₁ with
        | .leftEnd => some (.colStart, .Stay, .Stay)
        | _ => some (.rewindU, .L, .Stay)
    | .acc => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | seekStart =>
        dsimp only at h; by_cases hc : (a₂ == halfStartSym side) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
        · simp only [hc] at h
          cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | colStart => cases a₁ <;> cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
    | scanCol seen1 =>
        cases a₁ with
        | leftEnd => simp at h
        | sym b =>
            cases b <;> simp at h; cases a₂ with
            | leftEnd | rightEnd => simp at h
            | sym c => cases c <;> cases seen1 <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
        | rightEnd =>
            dsimp only at h; cases seen1
            · simp at h
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h1 : (a₂ == TapeSym.sym PermSym.sep) = true
              · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
              · simp only [h1] at h; by_cases h2 : (a₂ == halfEndSym side) = true
                · simp only [h2, ↓reduceIte] at h
                  cases h; cases a₂ <;> simp [Move3.validFor]
                · simp only [h2] at h; cases h
    | rewindU => cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor])
    | acc => simp at h

/-- Control states for the 4-state `2D2TA` verifying that half `side` contains exactly `n - 1`
separators `#` (equivalently `n` blocks). -/
inductive HalfSepCountQ where
  -- Seek head 2 to `halfStartSym side`, then step `(R, R)` into `scan`.
  | seek
  -- Scan half `side`: advance head 1 on every `#` and on `halfEndSym side`.
  | scan
  -- Verify head 1 reached `⊣` after seeing `halfEndSym side`.
  | checkEnd
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `HalfSepCountQ` (cardinality `4`). -/
instance instFintypeHalfSepCountQ : Fintype HalfSepCountQ :=
  Fintype.ofEquiv (Fin 4)
    ⟨fun i => match i.val with | 0 => .seek | 1 => .scan | 2 => .checkEnd | _ => .acc,
     fun s => match s with
       | .seek => ⟨0, by decide⟩ | .scan => ⟨1, by decide⟩ | .checkEnd => ⟨2, by decide⟩ | .acc => ⟨3, by decide⟩,
     fun i => by rcases i with ⟨v, hv⟩; rcases v with _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s <;> rfl⟩

/-- Four-state deterministic `2D2TA` checking `(halfWord side σ₁ σ₂).count .sep + 1 = n`. -/
def halfSepCountDFA (side : Bool) : TwoWayTwoTapeDFA HalfSepCountQ PermSym where
  start := .seek
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .seek =>
        if a₂ == halfStartSym side then
          match a₁, a₂ with | .rightEnd, _ => none | _, .rightEnd => none | _, _ => some (.scan, .R, .R)
        else match a₂ with | .rightEnd => none | _ => some (.seek, .Stay, .R)
    | .scan =>
        if a₂ == .sym .sep then match a₁ with | .sym .a => some (.scan, .R, .R) | _ => none
        else if a₂ == halfEndSym side then match a₁ with | .sym .a => some (.checkEnd, .R, .Stay) | _ => none
        else match a₂ with | .sym .b0 | .sym .b1 => some (.scan, .Stay, .R) | _ => none
    | .checkEnd => match a₁ with | .rightEnd => some (.acc, .Stay, .Stay) | _ => none
    | .acc => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | seek =>
        dsimp only at h; by_cases hc : (a₂ == halfStartSym side) = true
        · simp only [hc, ↓reduceIte] at h
          cases a₁ <;> cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
        · simp only [hc] at h
          cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | scan =>
        dsimp only at h; by_cases h1 : (a₂ == TapeSym.sym PermSym.sep) = true
        · simp only [h1, ↓reduceIte] at h; have ha2 : a₂ = .sym .sep := beq_iff_eq.mp h1; subst ha2
          cases a₁ with
          | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
          | _ => simp at h
        · simp only [h1] at h; by_cases h2 : (a₂ == halfEndSym side) = true
          · simp only [h2, ↓reduceIte] at h
            cases a₁ with
            | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
            | _ => simp at h
          · simp only [h2] at h; cases a₂ with
            | sym c => cases c <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
            | _ => simp at h
    | checkEnd => cases a₁ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
    | acc => simp at h

/-- Helper predicate for `halfColsCheckDFA`: `w` consists of `{b0, b1}` and contains `0` (if `seen1`)
or `1` (if `!seen1`) occurrences of `b1`. -/
private def exactOneB1 (seen1 : Bool) : List PermSym → Prop
  | [] => seen1 = true
  | .b0 :: xs => exactOneB1 seen1 xs
  | .b1 :: xs => seen1 = false ∧ exactOneB1 true xs
  | _ :: _ => False

private theorem exactOneB1_iff (seen1 : Bool) (w : List PermSym) :
    exactOneB1 seen1 w ↔
      (∀ x ∈ w, x = .b0 ∨ x = .b1) ∧ w.count .b1 = (if seen1 then 0 else 1) := by
  induction w generalizing seen1 with
  | nil => cases seen1 <;> simp [exactOneB1]
  | cons x xs ih =>
      cases x with
      | b0 =>
          simp only [exactOneB1, ih, List.mem_cons, List.count_cons_of_ne (show PermSym.b0 ≠ .b1 by decide)]
          constructor
          · rintro ⟨hall, hcnt⟩; exact ⟨fun y hy => hy.elim (fun h => Or.inl h) (hall y), hcnt⟩
          · rintro ⟨hall, hcnt⟩; exact ⟨fun y hy => hall y (Or.inr hy), hcnt⟩
      | b1 =>
          cases seen1 with
          | true =>
              simp only [exactOneB1, Bool.true_eq_false, false_and, ↓reduceIte, false_iff, not_and]
              intro _; rw [List.count_cons_self]; omega
          | false =>
              simp only [exactOneB1, true_and, ih, List.mem_cons, ↓reduceIte, Bool.false_eq_true,
                List.count_cons_self]
              constructor
              · rintro ⟨hall, hcnt⟩; exact ⟨fun y hy => hy.elim (fun h => Or.inr h) (hall y), by omega⟩
              · rintro ⟨hall, hcnt⟩; exact ⟨fun y hy => hall y (Or.inr hy), by omega⟩
      | a | sep | mid =>
          simp only [exactOneB1, false_iff, not_and]
          intro hall; rcases hall _ (List.mem_cons_self ..) with h | h <;> cases h

/-- Helper: start delimiter position `sPos` of half `side` inside `σ₁ ++ [.mid] ++ σ₂`. -/
private def halfSPos (side : Bool) (σ₁ : List PermSym) : ℕ :=
  if side then σ₁.length + 1 else 0

/-- Helper: end delimiter position `ePos` of half `side` inside `σ₁ ++ [.mid] ++ σ₂`. -/
private def halfEPos (side : Bool) (σ₁ σ₂ : List PermSym) : ℕ :=
  if side then (σ₁ ++ [PermSym.mid] ++ σ₂).length + 1 else σ₁.length + 1

/-- Helper: selected half word (`σ₁` if `side = false`, `σ₂` if `side = true`). -/
private def halfWord (side : Bool) (σ₁ σ₂ : List PermSym) : List PermSym :=
  if side then σ₂ else σ₁

private theorem half_tapeAt_start (side : Bool) (σ₁ σ₂ : List PermSym) :
    tapeAt (σ₁ ++ [PermSym.mid] ++ σ₂)
      ⟨halfSPos side σ₁, by cases side with | false => simp [halfSPos] | true => simp [halfSPos]; omega⟩ =
      halfStartSym side := by
  cases side with
  | false => exact tapeAt_zero _
  | true =>
      simp only [halfSPos, halfStartSym, ↓reduceIte]
      have hle : σ₁.length + 1 ≤ (σ₁ ++ [PermSym.mid] ++ σ₂).length := by simp
      rw [tapeAt_interior _ (by dsimp only; omega) hle]
      congr 1; rw [List.getElem_append_left (by simp), List.getElem_append_right (by dsimp only; omega)]; simp

private theorem half_tapeAt_end (side : Bool) (σ₁ σ₂ : List PermSym) :
    tapeAt (σ₁ ++ [PermSym.mid] ++ σ₂)
      ⟨halfEPos side σ₁ σ₂, by cases side with | false => simp [halfEPos]; omega | true => simp [halfEPos]⟩ =
      halfEndSym side := by
  cases side with
  | false =>
      simp only [halfEPos, halfEndSym, Bool.false_eq_true, ↓reduceIte]
      have hle : σ₁.length + 1 ≤ (σ₁ ++ [PermSym.mid] ++ σ₂).length := by simp
      rw [tapeAt_interior _ (by dsimp only; omega) hle]
      congr 1; rw [List.getElem_append_left (by simp), List.getElem_append_right (by dsimp only; omega)]; simp
  | true => exact tapeAt_last _

private theorem half_tapeAt_interior (side : Bool) (σ₁ σ₂ : List PermSym)
    (p : ℕ) (hp1 : halfSPos side σ₁ < p) (hp2 : p < halfEPos side σ₁ σ₂)
    (hplt : p < (σ₁ ++ [PermSym.mid] ++ σ₂).length + 2) :
    tapeAt (σ₁ ++ [PermSym.mid] ++ σ₂) ⟨p, hplt⟩ =
      .sym ((halfWord side σ₁ σ₂)[p - halfSPos side σ₁ - 1]'(by
        cases side <;> simp [halfSPos, halfEPos, halfWord] at hp1 hp2 ⊢ <;> omega)) := by
  have hle : p ≤ (σ₁ ++ [PermSym.mid] ++ σ₂).length := by
    cases side <;> simp [halfEPos] at hp2 ⊢ <;> omega
  rw [tapeAt_interior _ (by dsimp only; omega) hle]
  congr 1
  cases side with
  | false =>
      simp only [halfSPos, halfEPos, halfWord, Bool.false_eq_true, ↓reduceIte] at hp1 hp2 ⊢
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      simp
  | true =>
      simp only [halfSPos, halfEPos, halfWord, ↓reduceIte] at hp1 hp2 ⊢
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega

private theorem halfWord_len (side : Bool) (σ₁ σ₂ : List PermSym) :
    (halfWord side σ₁ σ₂).length = halfEPos side σ₁ σ₂ - halfSPos side σ₁ - 1 := by
  cases side <;> simp [halfWord, halfSPos, halfEPos]

private theorem halfEPos_le (side : Bool) (σ₁ σ₂ : List PermSym) :
    halfEPos side σ₁ σ₂ ≤ (σ₁ ++ [PermSym.mid] ++ σ₂).length + 1 := by
  cases side <;> simp [halfEPos]

private theorem halfSPos_lt_ePos (side : Bool) (σ₁ σ₂ : List PermSym) :
    halfSPos side σ₁ < halfEPos side σ₁ σ₂ := by
  cases side <;> simp [halfSPos, halfEPos]

/-- Before `halfSPos side σ₁`, tape 2 cannot read `halfStartSym side` (when `σ₁` has no `.mid`). -/
private theorem half_tapeAt_ne_start (side : Bool) (σ₁ σ₂ : List PermSym)
    (h1 : ∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep)
    (j : Fin ((σ₁ ++ [PermSym.mid] ++ σ₂).length + 2)) (hj : j.val < halfSPos side σ₁) :
    tapeAt (σ₁ ++ [PermSym.mid] ++ σ₂) j ≠ halfStartSym side := by
  cases side with
  | false => simp [halfSPos] at hj
  | true =>
      dsimp only [halfStartSym]
      by_cases h0 : j.val = 0
      · rw [(tapeAt_eq_leftEnd_iff _ j).mpr h0]; intro h; cases h
      · have hj1 : j.val - 1 < σ₁.length := by simp [halfSPos] at hj; omega
        rw [tapeAt_interior _ (by omega) (by simp; omega)]
        intro h; injection h with hch
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj1] at hch
        rcases h1 _ (List.getElem_mem hj1) with hm | hm | hm <;> rw [hm] at hch <;> cases hch

/-- Counting separators in `joinSep .sep cols`: when `cols ≠ []` and no column contains `.sep`,
`(joinSep .sep cols).count .sep + 1 = cols.length`. -/
private theorem joinSep_count_sep :
    ∀ (cols : List (List PermSym)), cols ≠ [] → (∀ c ∈ cols, ∀ x ∈ c, x = .b0 ∨ x = .b1) →
      (joinSep .sep cols).count .sep + 1 = cols.length
  | [], hne, _ => absurd rfl hne
  | [c], _, hall => by
      have h0 : c.count .sep = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hall c (List.mem_cons_self ..) .sep hmem with h | h <;> cases h
      simp [joinSep, h0]
  | c :: c' :: rest, _, hall => by
      have h0 : c.count .sep = 0 := List.count_eq_zero.mpr fun hmem => by
        rcases hall c (List.mem_cons_self ..) .sep hmem with h | h <;> cases h
      have ih := joinSep_count_sep (c' :: rest) (List.cons_ne_nil _ _) fun w hw =>
        hall w (List.mem_cons_of_mem _ hw)
      simp only [joinSep, List.count_append, h0, List.count_singleton_self, List.length_cons] at ih ⊢
      omega

/-- Exact specification of `halfSepCountDFA side` on formatted inputs `(a^n, σ₁ $ σ₂)` (`n ≥ 1`):
accepts iff `(halfWord side σ₁ σ₂).count .sep + 1 = n`. -/
theorem halfSepCountDFA_accepts_iff (side : Bool) {n : ℕ} (hn : 1 ≤ n) (σ₁ σ₂ : List PermSym)
    (h1 : ∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep) (h2 : ∀ x ∈ σ₂, x = .b0 ∨ x = .b1 ∨ x = .sep) :
    (halfSepCountDFA side).Accepts (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂) ↔
      (halfWord side σ₁ σ₂).count .sep + 1 = n := by
  let u := List.replicate n PermSym.a; let v := σ₁ ++ [PermSym.mid] ++ σ₂
  let D := halfSepCountDFA side; let sP := halfSPos side σ₁; let eP := halfEPos side σ₁ σ₂
  let hw := halfWord side σ₁ σ₂
  let acc (c : Cfg HalfSepCountQ u.length v.length) : Prop := ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have heLe : eP ≤ v.length + 1 := halfEPos_le side σ₁ σ₂
  have hsLe : sP < eP := halfSPos_lt_ePos side σ₁ σ₂
  have hsLt : sP < v.length + 2 := by omega
  have hhlen : hw.length = eP - sP - 1 := halfWord_len side σ₁ σ₂
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  have hscan : ∀ (rem j k : ℕ), eP - j = rem → sP < j → (hj : j ≤ eP) → 1 ≤ k → (hk : k ≤ n + 1) →
      (acc ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ ↔ k + (hw.drop (j - sP - 1)).count .sep = n) := by
    intro rem; induction rem with
    | zero =>
        intro j k hrem hj1 hj2 hk1 hk2
        have hsymE : tapeAt v ⟨j, by omega⟩ = halfEndSym side := by
          convert half_tapeAt_end side σ₁ σ₂ using 2; exact Fin.ext (by dsimp only [eP]; omega)
        have hdrop : (hw.drop (j - sP - 1)).count .sep = 0 := by rw [List.drop_of_length_le (by omega)]; rfl
        simp only [hdrop, Nat.add_zero]
        by_cases hkn : k ≤ n
        · have hta : tapeAt u ⟨k, by simp [u]; omega⟩ = .sym .a := by
            rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
          have hs : D.stepCfg u v ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ =
              some ⟨.checkEnd, ⟨k + 1, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .Stay,
              by dsimp only [D, halfSepCountDFA]; rw [hsymE, hta]; cases side <;> rfl,
              by simp [Move3.stepPos, u, show k + 1 < n + 2 by omega], rfl⟩
          rw [hst _ _ rfl hs]
          by_cases hke : k = n
          · have htr : tapeAt u ⟨k + 1, by simp [u]; omega⟩ = .rightEnd :=
              (tapeAt_eq_rightEnd_iff u _).mpr (by simp [u]; omega)
            have haccS : D.stepCfg u v ⟨.checkEnd, ⟨k + 1, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ =
                some ⟨.acc, ⟨k + 1, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, halfSepCountDFA, htr], rfl, rfl⟩
            rw [hst _ _ rfl haccS]; exact ⟨fun _ => hke, fun _ => ⟨0, _, rfl, rfl⟩⟩
          · have hta2 : tapeAt u ⟨k + 1, by simp [u]; omega⟩ = .sym .a := by
              rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
            have hnone : D.stepCfg u v ⟨.checkEnd, ⟨k + 1, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, halfSepCountDFA, hta2])
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone), fun h => by omega⟩
        · have htr : tapeAt u ⟨k, by simp [u]; omega⟩ = .rightEnd :=
            (tapeAt_eq_rightEnd_iff u _).mpr (by simp [u]; omega)
          have hnone : D.stepCfg u v ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr
              (by dsimp only [D, halfSepCountDFA]; rw [hsymE, htr]; cases side <;> rfl)
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone), fun h => by omega⟩
    | succ rem ih =>
        intro j k hrem hj1 hj2 hk1 hk2
        have hidx : j - sP - 1 < hw.length := by omega
        have hsym : tapeAt v ⟨j, by omega⟩ = .sym (hw[j - sP - 1]'hidx) :=
          half_tapeAt_interior side σ₁ σ₂ j (by omega)
            (by dsimp only [eP] at hrem ⊢; omega) (by dsimp only [v] at heLe; omega)
        have hdrop : hw.drop (j - sP - 1) = hw[j - sP - 1]'hidx :: hw.drop (j + 1 - sP - 1) := by
          rw [show j + 1 - sP - 1 = (j - sP - 1) + 1 by omega]; exact List.drop_eq_getElem_cons hidx
        rw [hdrop]
        cases hch : hw[j - sP - 1]'hidx with
        | a | mid =>
            exfalso; have hmem := List.getElem_mem hidx
            cases side with
            | false =>
                simp only [hw, halfWord, Bool.false_eq_true, ↓reduceIte] at hmem hch
                rcases h1 _ hmem with hm | hm | hm <;> rw [hm] at hch <;> cases hch
            | true =>
                simp only [hw, halfWord, ↓reduceIte] at hmem hch
                rcases h2 _ hmem with hm | hm | hm <;> rw [hm] at hch <;> cases hch
        | b0 | b1 =>
            have hs : D.stepCfg u v ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ =
                some ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j + 1, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
                by dsimp only [D, halfSepCountDFA]; rw [hsym, hch]; cases side <;> rfl, rfl,
                by simp only [Move3.stepPos, show j + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
            rw [hst _ _ rfl hs, ih (j + 1) k (by omega) (by omega) (by omega) hk1 hk2,
              List.count_cons_of_ne (by decide)]
        | sep =>
            rw [List.count_cons_self]
            by_cases hkn : k ≤ n
            · have hta : tapeAt u ⟨k, by simp [u]; omega⟩ = .sym .a := by
                rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
              have hs : D.stepCfg u v ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ =
                  some ⟨.scan, ⟨k + 1, by simp [u]; omega⟩, ⟨j + 1, by omega⟩⟩ :=
                (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R, by simp [D, halfSepCountDFA, hsym, hch, hta],
                  by simp [Move3.stepPos, u, show k + 1 < n + 2 by omega],
                  by simp only [Move3.stepPos, show j + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
              rw [hst _ _ rfl hs, ih (j + 1) (k + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
            · have htr : tapeAt u ⟨k, by simp [u]; omega⟩ = .rightEnd :=
                (tapeAt_eq_rightEnd_iff u _).mpr (by simp [u]; omega)
              have hnone : D.stepCfg u v ⟨.scan, ⟨k, by simp [u]; omega⟩, ⟨j, by omega⟩⟩ = none :=
                (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, halfSepCountDFA, hsym, hch, htr])
              exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone), fun h => by omega⟩
  have hseek : ∀ d (j : Fin (v.length + 2)), sP - j.val = d → j.val ≤ sP →
      (acc ⟨.seek, ⟨0, by simp [u]⟩, j⟩ ↔ acc ⟨.scan, ⟨1, by simp [u]⟩, ⟨sP + 1, by omega⟩⟩) := by
    intro d; induction d with
    | zero =>
        intro j hd hle; have hj : j = ⟨sP, hsLt⟩ := Fin.ext (by dsimp only; omega); subst hj
        have hs : D.stepCfg u v ⟨.seek, ⟨0, by simp [u]⟩, ⟨sP, hsLt⟩⟩ =
            some ⟨.scan, ⟨1, by simp [u]⟩, ⟨sP + 1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R,
            by dsimp only [D, halfSepCountDFA]; rw [tapeAt_zero, half_tapeAt_start]; cases side <;> rfl,
            by simp [Move3.stepPos, u],
            by simp only [Move3.stepPos, show sP + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
        exact hst _ _ rfl hs
    | succ d ih =>
        intro j hd hle; have hne_start := half_tapeAt_ne_start side σ₁ σ₂ h1 j (by dsimp only [sP] at hd; omega)
        have hne_end : tapeAt v j ≠ .rightEnd := fun h => by have := (tapeAt_eq_rightEnd_iff v j).mp h; omega
        have hs : D.stepCfg u v ⟨.seek, ⟨0, by simp [u]⟩, j⟩ =
            some ⟨.seek, ⟨0, by simp [u]⟩, ⟨j.val + 1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
            by dsimp only [D, halfSepCountDFA]; rw [beq_false_of_ne hne_start]
               simp only [Bool.false_eq_true, ↓reduceIte],
            rfl, by simp only [Move3.stepPos, show j.val + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
        rw [hst _ _ rfl hs]; exact ih ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  change acc ⟨.seek, ⟨0, by simp [u]⟩, ⟨0, by omega⟩⟩ ↔ _
  rw [hseek sP ⟨0, by omega⟩ (Nat.sub_zero _) (Nat.zero_le _),
    hscan (eP - (sP + 1)) (sP + 1) 1 rfl (by omega) (by omega) le_rfl (by omega)]
  have h0 : sP + 1 - sP - 1 = 0 := by omega
  rw [h0, List.drop_zero, Nat.add_comm]

/-- Pass A column scan helper for `halfColsCheckDFA`. -/
private theorem halfCols_scanCol (side : Bool) {n : ℕ} (σ₁ σ₂ : List PermSym)
    (rem k : ℕ) (hrem : n - k = rem) (hk : k ≤ n) (j0 : ℕ)
    (hj0_lo : halfSPos side σ₁ ≤ j0) (hj0_hi : j0 + 1 + k ≤ halfEPos side σ₁ σ₂) (seen1 : Bool) :
    (∃ t c, (halfColsCheckDFA side).runFrom (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂) t
        ⟨.scanCol seen1, ⟨k + 1, by simp; omega⟩,
          ⟨j0 + 1 + k, by have := halfEPos_le side σ₁ σ₂; omega⟩⟩ = some c ∧
        (halfColsCheckDFA side).accept c.q = true) ↔
      ∃ (_ : j0 + 1 + n ≤ halfEPos side σ₁ σ₂),
        exactOneB1 seen1 (((halfWord side σ₁ σ₂).drop (j0 - halfSPos side σ₁ + k)).take (n - k)) ∧
        ∃ t c, (halfColsCheckDFA side).runFrom (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂) t
          ⟨.scanCol true, ⟨n + 1, by simp⟩,
            ⟨j0 + 1 + n, by have := halfEPos_le side σ₁ σ₂; omega⟩⟩ = some c ∧
          (halfColsCheckDFA side).accept c.q = true := by
  let u := List.replicate n PermSym.a; let v := σ₁ ++ [PermSym.mid] ++ σ₂
  let D := halfColsCheckDFA side; let sP := halfSPos side σ₁; let eP := halfEPos side σ₁ σ₂
  let hw := halfWord side σ₁ σ₂
  have heLe : eP ≤ v.length + 1 := halfEPos_le side σ₁ σ₂
  have hhlen : hw.length = eP - sP - 1 := halfWord_len side σ₁ σ₂
  induction rem generalizing k seen1 with
  | zero =>
      have hkn : k = n := by omega
      subst k; simp only [Nat.sub_self, List.take_zero]
      cases seen1 with
      | true => exact ⟨fun h => ⟨hj0_hi, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
      | false =>
          have htr : tapeAt u ⟨n + 1, by simp [u]⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff u _).mpr (by simp [u])
          have hnone : D.stepCfg u v ⟨.scanCol false, ⟨n + 1, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, halfColsCheckDFA, htr])
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone),
            fun ⟨_, h1, _⟩ => by simp [exactOneB1] at h1⟩
  | succ rem ih =>
      have hta : tapeAt u ⟨k + 1, by simp [u]; omega⟩ = .sym .a := by
        rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
      by_cases hhit : j0 + 1 + k = eP
      · have hsymE : tapeAt v ⟨j0 + 1 + k, by omega⟩ = halfEndSym side := by
          convert half_tapeAt_end side σ₁ σ₂ using 2; exact Fin.ext (by dsimp only [eP] at hhit; exact hhit)
        have hnone : D.stepCfg u v ⟨.scanCol seen1, ⟨k + 1, by simp [u]; omega⟩, ⟨j0 + 1 + k, by omega⟩⟩ = none :=
          (D.stepCfg_eq_none_iff u v _).mpr (by dsimp only [D, halfColsCheckDFA]; rw [hta, hsymE]; cases side <;> rfl)
        exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone), fun ⟨hle, _⟩ => by omega⟩
      · have hidx_h : j0 - sP + k < hw.length := by omega
        have hsymV : tapeAt v ⟨j0 + 1 + k, by omega⟩ = .sym (hw[j0 - sP + k]'hidx_h) := by
          rw [half_tapeAt_interior side σ₁ σ₂ (j0 + 1 + k) (by omega)
            (by dsimp only [eP] at hhit; omega) (by dsimp only [v] at heLe; omega)]
          congr 1; simp [hw, sP, show j0 + 1 + k - halfSPos side σ₁ - 1 = j0 - halfSPos side σ₁ + k by omega]
        have htake_eq : (hw.drop (j0 - sP + k)).take (n - k) =
            hw[j0 - sP + k]'hidx_h :: (hw.drop (j0 - sP + (k + 1))).take (n - (k + 1)) := by
          have hdrop : hw.drop (j0 - sP + k) = hw[j0 - sP + k]'hidx_h :: hw.drop (j0 - sP + (k + 1)) := by
            rw [show j0 - sP + (k + 1) = (j0 - sP + k) + 1 by omega]; exact List.drop_eq_getElem_cons hidx_h
          rw [hdrop, show n - k = (n - (k + 1)) + 1 by omega, List.take_succ_cons]
        rw [show ((halfWord side σ₁ σ₂).drop (j0 - halfSPos side σ₁ + k)).take (n - k) =
          hw[j0 - sP + k]'hidx_h :: (hw.drop (j0 - sP + (k + 1))).take (n - (k + 1)) from htake_eq]
        cases hch : hw[j0 - sP + k]'hidx_h with
        | b0 =>
            have hstep : D.stepCfg u v ⟨.scanCol seen1, ⟨k + 1, by simp [u]; omega⟩, ⟨j0 + 1 + k, by omega⟩⟩ =
                some ⟨.scanCol seen1, ⟨k + 1 + 1, by simp [u]; omega⟩, ⟨j0 + 1 + (k + 1), by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R, by simp [D, halfColsCheckDFA, hta, hsymV, hch],
                by simp [Move3.stepPos, u, show k + 1 + 1 < n + 2 by omega],
                by simp only [Move3.stepPos, show j0 + 1 + k + 1 < v.length + 2 by omega, ↓reduceDIte,
                  Option.some.injEq]; exact Fin.ext (by dsimp only; omega)⟩
            rw [dfa_accepts_step_iff D u v rfl hstep]; exact ih (k + 1) (by omega) (by omega) (by omega) seen1
        | b1 =>
            cases seen1 with
            | true =>
                have hnone : D.stepCfg u v
                    ⟨.scanCol true, ⟨k + 1, by simp [u]; omega⟩, ⟨j0 + 1 + k, by omega⟩⟩ = none :=
                  (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, halfColsCheckDFA, hta, hsymV, hch])
                exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone),
                  fun ⟨_, h1, _⟩ => by simp [exactOneB1] at h1⟩
            | false =>
                have hstep : D.stepCfg u v ⟨.scanCol false, ⟨k + 1, by simp [u]; omega⟩, ⟨j0 + 1 + k, by omega⟩⟩ =
                    some ⟨.scanCol true, ⟨k + 1 + 1, by simp [u]; omega⟩, ⟨j0 + 1 + (k + 1), by omega⟩⟩ :=
                  (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R, by simp [D, halfColsCheckDFA, hta, hsymV, hch],
                    by simp [Move3.stepPos, u, show k + 1 + 1 < n + 2 by omega],
                    by simp only [Move3.stepPos, show j0 + 1 + k + 1 < v.length + 2 by omega, ↓reduceDIte,
                      Option.some.injEq]; exact Fin.ext (by dsimp only; omega)⟩
                rw [dfa_accepts_step_iff D u v rfl hstep]
                simpa [exactOneB1] using ih (k + 1) (by omega) (by omega) (by omega) true
        | a | sep | mid =>
            have hnone : D.stepCfg u v ⟨.scanCol seen1, ⟨k + 1, by simp [u]; omega⟩, ⟨j0 + 1 + k, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, halfColsCheckDFA, hta, hsymV, hch])
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hnone),
              fun ⟨_, h1, _⟩ => by simp [exactOneB1] at h1⟩

/-- Exact specification of `halfColsCheckDFA side` on formatted inputs `(a^n, σ₁ $ σ₂)` (`n ≥ 1`):
accepts iff `halfWord side σ₁ σ₂` is a non-empty `#`-separated sequence of length-`n` weight-1 blocks. -/
theorem halfColsCheckDFA_accepts_iff (side : Bool) {n : ℕ} (hn : 1 ≤ n) (σ₁ σ₂ : List PermSym)
    (h1 : ∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep) (h2 : ∀ x ∈ σ₂, x = .b0 ∨ x = .b1 ∨ x = .sep) :
    (halfColsCheckDFA side).Accepts (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂) ↔
      ∃ cols : List (List PermSym), cols ≠ [] ∧ halfWord side σ₁ σ₂ = joinSep .sep cols ∧
        ∀ col ∈ cols, col.length = n ∧ col.count .b1 = 1 ∧ ∀ x ∈ col, x = .b0 ∨ x = .b1 := by
  let u := List.replicate n PermSym.a; let v := σ₁ ++ [PermSym.mid] ++ σ₂
  let D := halfColsCheckDFA side; let sP := halfSPos side σ₁; let eP := halfEPos side σ₁ σ₂
  let hw := halfWord side σ₁ σ₂
  let acc (c : Cfg HalfColsQ u.length v.length) : Prop := ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have heLe : eP ≤ v.length + 1 := halfEPos_le side σ₁ σ₂
  have hsLe : sP < eP := halfSPos_lt_ePos side σ₁ σ₂
  have hsLt : sP < v.length + 2 := by omega
  have hhlen : hw.length = eP - sP - 1 := halfWord_len side σ₁ σ₂
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  have hseek : ∀ d (j : Fin (v.length + 2)), sP - j.val = d → j.val ≤ sP →
      (acc ⟨.seekStart, ⟨0, by simp [u]⟩, j⟩ ↔ acc ⟨.colStart, ⟨0, by simp [u]⟩, ⟨sP, hsLt⟩⟩) := by
    intro d; induction d with
    | zero =>
        intro j hd hle; have hj : j = ⟨sP, hsLt⟩ := Fin.ext (by dsimp only; omega); subst hj
        have hs : D.stepCfg u v ⟨.seekStart, ⟨0, by simp [u]⟩, ⟨sP, hsLt⟩⟩ =
            some ⟨.colStart, ⟨0, by simp [u]⟩, ⟨sP, hsLt⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay,
            by dsimp only [D, halfColsCheckDFA, v, sP]; rw [half_tapeAt_start]; simp, rfl, rfl⟩
        exact hst _ _ rfl hs
    | succ d ih =>
        intro j hd hle; have hne_start := half_tapeAt_ne_start side σ₁ σ₂ h1 j (by dsimp only [sP] at hd; omega)
        have hne_end : tapeAt v j ≠ .rightEnd := fun h => by have := (tapeAt_eq_rightEnd_iff v j).mp h; omega
        have hs : D.stepCfg u v ⟨.seekStart, ⟨0, by simp [u]⟩, j⟩ =
            some ⟨.seekStart, ⟨0, by simp [u]⟩, ⟨j.val + 1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
            by dsimp only [D, halfColsCheckDFA]; rw [beq_false_of_ne hne_start]
               simp only [Bool.false_eq_true, ↓reduceIte],
            rfl, by simp only [Move3.stepPos, show j.val + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
        rw [hst _ _ rfl hs]; exact ih ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hrewU : ∀ (iv : ℕ) (hiv : iv < u.length + 2) (j : Fin (v.length + 2)),
      (acc ⟨.rewindU, ⟨iv, hiv⟩, j⟩ ↔ acc ⟨.colStart, ⟨0, by simp [u]⟩, j⟩) := by
    intro iv; induction iv with
    | zero =>
        intro hiv j
        have hs : D.stepCfg u v ⟨.rewindU, ⟨0, hiv⟩, j⟩ = some ⟨.colStart, ⟨0, by simp [u]⟩, j⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, halfColsCheckDFA, tapeAt], rfl, rfl⟩
        exact hst _ _ rfl hs
    | succ k ih =>
        intro hiv j
        have hne : tapeAt u ⟨k + 1, hiv⟩ ≠ .leftEnd := fun h => by
          have := (tapeAt_eq_leftEnd_iff u ⟨k + 1, hiv⟩).mp h; dsimp only at this; omega
        have hs : D.stepCfg u v ⟨.rewindU, ⟨k + 1, hiv⟩, j⟩ = some ⟨.rewindU, ⟨k, by omega⟩, j⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.L, .Stay,
            by dsimp only [D, halfColsCheckDFA]; cases ht : tapeAt u ⟨k + 1, hiv⟩ with
              | leftEnd => exact absurd ht hne | _ => rfl, by simp [Move3.stepPos], rfl⟩
        rw [hst _ _ rfl hs]; exact ih (by omega) j
  have hpassA : ∀ (rem j0 : ℕ), eP - j0 = rem → sP ≤ j0 → (hj0_hi : j0 < eP) →
      (acc ⟨.colStart, ⟨0, by simp [u]⟩, ⟨j0, by omega⟩⟩ ↔
        ∃ cols : List (List PermSym), cols ≠ [] ∧
          (∀ col ∈ cols, col.length = n ∧ col.count .b1 = 1 ∧ ∀ x ∈ col, x = .b0 ∨ x = .b1) ∧
          hw.drop (j0 - sP) = joinSep .sep cols) := by
    intro rem; induction rem using Nat.strong_induction_on with
    | h rem ih =>
        intro j0 hrem hj0_lo hj0_hi
        have hstep0 : D.stepCfg u v ⟨.colStart, ⟨0, by simp [u]⟩, ⟨j0, by omega⟩⟩ =
            some ⟨.scanCol false, ⟨1, by simp [u]⟩, ⟨j0 + 1, by omega⟩⟩ := by
          apply (D.stepCfg_eq_some_iff u v _ _).mpr
          have hne1 : tapeAt u ⟨0, by simp [u]⟩ ≠ .rightEnd := by rw [tapeAt_zero]; intro h; cases h
          have hne2 : tapeAt v ⟨j0, by omega⟩ ≠ .rightEnd := fun h => by
            have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
          refine ⟨.R, .R, ?_, by simp [Move3.stepPos, u, show 1 < n + 2 by omega],
            by simp only [Move3.stepPos, show j0 + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
          dsimp only [D, halfColsCheckDFA]
          cases h1t : tapeAt u ⟨0, by simp [u]⟩ <;> cases h2t : tapeAt v ⟨j0, by omega⟩
          all_goals first | rfl | exact absurd h1t hne1 | exact absurd h2t hne2
        rw [hst _ _ rfl hstep0]
        have hsc := halfCols_scanCol side σ₁ σ₂ n 0 (Nat.sub_zero n) (Nat.zero_le n) j0 hj0_lo (by omega) false
        simp only [Nat.add_zero, Nat.sub_zero] at hsc; rw [show acc _ ↔ _ from hsc]
        have htr : tapeAt u ⟨n + 1, by simp [u]⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff u _).mpr (by simp [u])
        by_cases hend : j0 + 1 + n = eP
        · have hsymE : tapeAt v ⟨j0 + 1 + n, by omega⟩ = halfEndSym side := by
            convert half_tapeAt_end side σ₁ σ₂ using 2; exact Fin.ext (by dsimp only [eP] at hend; exact hend)
          have hstepE : D.stepCfg u v ⟨.scanCol true, ⟨n + 1, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ =
              some ⟨.acc, ⟨n + 1, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay,
              by dsimp only [D, halfColsCheckDFA]; rw [htr, hsymE]; cases side <;> rfl, rfl, rfl⟩
          have hdrop_len : (hw.drop (j0 - sP)).length = n := by rw [List.length_drop, hhlen]; omega
          have hcol0_eq : (hw.drop (j0 - sP)).take n = hw.drop (j0 - sP) := List.take_of_length_le (by omega)
          constructor
          · rintro ⟨_, hex1, _⟩
            rw [exactOneB1_iff] at hex1; simp only [Bool.false_eq_true, ↓reduceIte] at hex1
            exact ⟨[(hw.drop (j0 - sP)).take n], List.cons_ne_nil _ _,
              fun c hc => by
                simp only [List.mem_singleton] at hc; subst hc; exact ⟨by rw [hcol0_eq, hdrop_len], hex1.2, hex1.1⟩,
              by simp [joinSep, hcol0_eq]⟩
          · rintro ⟨cols, hne_c, hgood_c, hjoin_c⟩
            have hne0 : cols.length ≠ 0 := fun h => hne_c (List.eq_nil_of_length_eq_zero h)
            have hjl := joinSep_length_uniform .sep n cols (fun c hc => (hgood_c c hc).1)
            simp only [hne0, ↓reduceIte] at hjl; rw [← hjoin_c, hdrop_len] at hjl
            rcases cols with _ | ⟨c0, _ | ⟨c1, rest'⟩⟩
            · exact absurd rfl hne_c
            · simp only [joinSep] at hjoin_c; have hc0 := hgood_c c0 (List.mem_cons_self ..)
              refine ⟨by omega, by rw [exactOneB1_iff, hcol0_eq, hjoin_c]; exact ⟨hc0.2.2, hc0.2.1⟩,
                (dfa_accepts_step_iff D u v rfl hstepE).mpr ⟨0, _, rfl, rfl⟩⟩
            · simp only [List.length_cons] at hjl
              have : 2 * n ≤ (rest'.length + 1 + 1) * n := Nat.mul_le_mul_right n (by omega); omega
        · by_cases hlt : j0 + 1 + n < eP
          · have hidx_sep : j0 - sP + n < hw.length := by omega
            have hsymN : tapeAt v ⟨j0 + 1 + n, by omega⟩ = .sym (hw[j0 - sP + n]'hidx_sep) := by
              rw [half_tapeAt_interior side σ₁ σ₂ (j0 + 1 + n) (by dsimp only [sP] at hj0_lo ⊢; omega)
                (by dsimp only [eP] at hlt ⊢; exact hlt) (by dsimp only [v] at heLe; omega)]
              congr 1; simp [hw, sP, show j0 + 1 + n - halfSPos side σ₁ - 1 = j0 - halfSPos side σ₁ + n by omega]
            cases hch : hw[j0 - sP + n]'hidx_sep with
            | sep =>
                have hstepSep : D.stepCfg u v ⟨.scanCol true, ⟨n + 1, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ =
                    some ⟨.rewindU, ⟨n, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ :=
                  (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.L, .Stay,
                    by simp [D, halfColsCheckDFA, htr, hsymN, hch], by simp [Move3.stepPos], rfl⟩
                have hcol0_len : ((hw.drop (j0 - sP)).take n).length = n := by
                  rw [List.length_take, List.length_drop, hhlen]; omega
                have hsplit : hw.drop (j0 - sP) =
                    (hw.drop (j0 - sP)).take n ++ [.sep] ++ hw.drop (j0 + 1 + n - sP) := by
                  conv_lhs => rw [← List.take_append_drop n (hw.drop (j0 - sP))]
                  rw [List.drop_drop, List.drop_eq_getElem_cons hidx_sep, hch,
                    show j0 + 1 + n - sP = j0 - sP + n + 1 by omega]; simp
                have hih := ih (eP - (j0 + 1 + n)) (by omega) (j0 + 1 + n) rfl (by omega) hlt
                constructor
                · rintro ⟨_, hex1, hrun⟩
                  rw [exactOneB1_iff] at hex1; simp only [Bool.false_eq_true, ↓reduceIte] at hex1
                  have hrun' : acc ⟨.rewindU, ⟨n, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ :=
                    (dfa_accepts_step_iff D u v rfl hstepSep).mp hrun
                  rw [hrewU n (by simp [u]) _, hih] at hrun'
                  obtain ⟨cols', hne', hgood', hjoin'⟩ := hrun'
                  refine ⟨(hw.drop (j0 - sP)).take n :: cols', List.cons_ne_nil _ _, fun c hc => ?_, ?_⟩
                  · rcases List.mem_cons.mp hc with rfl | hmem
                    · exact ⟨hcol0_len, hex1.2, hex1.1⟩
                    · exact hgood' c hmem
                  · rcases cols' with _ | ⟨c1, rest'⟩
                    · exact absurd rfl hne'
                    · simp only [joinSep] at hjoin' ⊢; conv_lhs => rw [hsplit, hjoin']
                · rintro ⟨cols, hne_c, hgood_c, hjoin_c⟩
                  rcases cols with _ | ⟨c0, _ | ⟨c1, rest'⟩⟩
                  · exact absurd rfl hne_c
                  · simp only [joinSep] at hjoin_c; have hlen1 := congrArg List.length hjoin_c
                    rw [List.length_drop, hhlen, (hgood_c c0 (List.mem_cons_self ..)).1] at hlen1; omega
                  · simp only [joinSep] at hjoin_c; have hc0 := hgood_c c0 (List.mem_cons_self ..)
                    have hcol0_eq : (hw.drop (j0 - sP)).take n = c0 := by
                      rw [hjoin_c, List.append_assoc, List.take_left' hc0.1]
                    have htail_eq : hw.drop (j0 + 1 + n - sP) = joinSep .sep (c1 :: rest') := by
                      rw [hsplit, hcol0_eq, List.append_assoc, List.append_assoc] at hjoin_c
                      simpa using List.append_cancel_left hjoin_c
                    refine ⟨by omega, by rw [exactOneB1_iff, hcol0_eq]; exact ⟨hc0.2.2, hc0.2.1⟩, ?_⟩
                    exact (dfa_accepts_step_iff D u v rfl hstepSep).mpr
                      ((hrewU n (by simp [u]) _).mpr (hih.mpr ⟨c1 :: rest', List.cons_ne_nil _ _,
                        fun c hc => hgood_c c (List.mem_cons_of_mem _ hc), htail_eq⟩))
            | a | mid =>
                exfalso; have hmem := List.getElem_mem hidx_sep
                cases side with
                | false =>
                    simp only [hw, halfWord, Bool.false_eq_true, ↓reduceIte] at hmem hch
                    rcases h1 _ hmem with hm | hm | hm <;> rw [hm] at hch <;> cases hch
                | true =>
                    simp only [hw, halfWord, ↓reduceIte] at hmem hch
                    rcases h2 _ hmem with hm | hm | hm <;> rw [hm] at hch <;> cases hch
            | b0 | b1 =>
                have hnone : D.stepCfg u v ⟨.scanCol true, ⟨n + 1, by simp [u]⟩, ⟨j0 + 1 + n, by omega⟩⟩ = none :=
                  (D.stepCfg_eq_none_iff u v _).mpr
                    (by dsimp only [D, halfColsCheckDFA]; rw [htr, hsymN, hch]; cases side <;> rfl)
                constructor
                · rintro ⟨_, _, hrun⟩; exact absurd hrun (dfa_not_accepts_of_none D u v rfl hnone)
                · rintro ⟨cols, hne_c, hgood_c, hjoin_c⟩
                  rcases cols with _ | ⟨c0, _ | ⟨c1, rest'⟩⟩
                  · exact absurd rfl hne_c
                  · simp only [joinSep] at hjoin_c; have hlen1 := congrArg List.length hjoin_c
                    rw [List.length_drop, hhlen, (hgood_c c0 (List.mem_cons_self ..)).1] at hlen1; omega
                  · have hget1 : (hw.drop (j0 - sP))[n]'(by rw [List.length_drop, hhlen]; omega) =
                        hw[j0 - sP + n]'hidx_sep := List.getElem_drop
                    have hget2 : (joinSep .sep (c0 :: c1 :: rest'))[n]'(by
                        rw [← hjoin_c, List.length_drop, hhlen]; omega) = .sep := by
                      have hc0len := (hgood_c c0 (List.mem_cons_self ..)).1
                      simp only [joinSep, List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp [hc0len]
                    have hsep_eq : hw[j0 - sP + n]'hidx_sep = .sep := by
                      rw [← hget1, List.getElem_of_eq hjoin_c, hget2]
                    rw [hch] at hsep_eq; cases hsep_eq
          · constructor
            · rintro ⟨hle, _⟩; omega
            · rintro ⟨cols, hne_c, hgood_c, hjoin_c⟩
              have hne0 : cols.length ≠ 0 := fun h => hne_c (List.eq_nil_of_length_eq_zero h)
              have hjl := joinSep_length_uniform .sep n cols (fun c hc => (hgood_c c hc).1)
              simp only [hne0, ↓reduceIte] at hjl; rw [← hjoin_c, List.length_drop, hhlen] at hjl
              have hge : n ≤ cols.length * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hne0); omega
  change acc ⟨.seekStart, ⟨0, by simp [u]⟩, ⟨0, by omega⟩⟩ ↔ _
  rw [hseek sP ⟨0, by omega⟩ (Nat.sub_zero _) (Nat.zero_le _), hpassA (eP - sP) sP rfl le_rfl hsLe]
  simp only [Nat.sub_self, List.drop_zero]
  exact ⟨fun ⟨c, h1, h2, h3⟩ => ⟨c, h1, h3, h2⟩, fun ⟨c, h1, h2, h3⟩ => ⟨c, h1, h3, h2⟩⟩

/-- Combining `halfColsCheckDFA` and `halfSepCountDFA` characterizes `ValidColsHalf n`. -/
theorem validColsHalf_iff_blocks_and_count (side : Bool) {n : ℕ} (hn : 1 ≤ n)
    (σ₁ σ₂ : List PermSym)
    (h1 : ∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep)
    (h2 : ∀ x ∈ σ₂, x = .b0 ∨ x = .b1 ∨ x = .sep) :
    ((halfColsCheckDFA side).Accepts (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂) ∧
      (halfSepCountDFA side).Accepts (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂)) ↔
      ValidColsHalf n (halfWord side σ₁ σ₂) := by
  rw [halfColsCheckDFA_accepts_iff side hn σ₁ σ₂ h1 h2, halfSepCountDFA_accepts_iff side hn σ₁ σ₂ h1 h2]
  constructor
  · rintro ⟨⟨cols, hne, hjoin, hgood⟩, hcnt⟩
    have hcl := joinSep_count_sep cols hne (fun c hc => (hgood c hc).2.2)
    rw [← hjoin, hcnt] at hcl
    exact ⟨cols, hcl.symm, hjoin, hgood⟩
  · rintro ⟨cols, hlen, hjoin, hgood⟩
    have hne : cols ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨⟨cols, hne, hjoin, hgood⟩, ?_⟩
    rw [hjoin, joinSep_count_sep cols hne (fun c hc => (hgood c hc).2.2), hlen]

/-! ### 2.2 Force-Cycle Helpers and Row-Surjectivity Checker -/

/-- One step forced for any accepting strategy: from a non-accepting configuration, either a
universal step to any successor `c'`, or an existential step where every other successor fails to
accept. -/
private def ForceStep {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (c c' : Cfg Q u.length v.length) : Prop :=
  A.accept c.q = false ∧
    ((A.kind c.q = .univ ∧ c' ∈ A.succs u v c) ∨
     (A.kind c.q = .exist ∧ ∀ x ∈ A.succs u v c, x = c' ∨ ¬ A.AcceptsFrom u v x))

/-- Every deterministic singleton transition from a non-accepting state is a `ForceStep`. -/
private theorem ForceStep.of_det {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    {c c' : Cfg Q u.length v.length} (hna : A.accept c.q = false) (hs : A.succs u v c = [c']) :
    ForceStep A u v c c' := ⟨hna, by
  cases hk : A.kind c.q
  · exact Or.inr ⟨rfl, fun x hx => Or.inl (by rw [hs, List.mem_singleton] at hx; exact hx)⟩
  · exact Or.inl ⟨rfl, by rw [hs]; exact List.mem_singleton_self _⟩⟩

/-- Reflexive-transitive closure of `ForceStep`. -/
private inductive ForceReach {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α) :
    Cfg Q u.length v.length → Cfg Q u.length v.length → Prop where
  | refl (c) : ForceReach A u v c c
  | step {c c₁ c₂} : ForceStep A u v c c₁ → ForceReach A u v c₁ c₂ → ForceReach A u v c c₂

private theorem ForceReach.trans {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    {c₁ c₂ c₃ : Cfg Q u.length v.length}
    (h1 : ForceReach A u v c₁ c₂) (h2 : ForceReach A u v c₂ c₃) : ForceReach A u v c₁ c₃ := by
  induction h1 with | refl => exact h2 | step hs _ ih => exact .step hs (ih h2)

/-- Non-empty `ForceStep` reachability (one or more steps). -/
private def ForcePlus {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (c₁ c₂ : Cfg Q u.length v.length) : Prop :=
  ∃ c', ForceStep A u v c₁ c' ∧ ForceReach A u v c' c₂

private theorem forceStep_preserves_accepts {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    {c c' : Cfg Q u.length v.length} (hf : ForceStep A u v c c') (hacc : A.AcceptsFrom u v c) :
    A.AcceptsFrom u v c' := by
  rcases hf with ⟨hna, ⟨hku, hmem⟩ | ⟨hke, hall⟩⟩
  · cases hacc with
    | acc ha => rw [hna] at ha; cases ha
    | exist hk _ _ => rw [hku] at hk; cases hk
    | univ _ hu => exact hu c' hmem
  · cases hacc with
    | acc ha => rw [hna] at ha; cases ha
    | univ hk _ => rw [hke] at hk; cases hk
    | exist _ hmem haccx => exact (hall _ hmem).elim (fun h => h ▸ haccx) (fun h => absurd haccx h)

private theorem forceReach_preserves_accepts {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    {c₁ c₂ : Cfg Q u.length v.length} (hr : ForceReach A u v c₁ c₂) (hacc : A.AcceptsFrom u v c₁) :
    A.AcceptsFrom u v c₂ := by
  induction hr with | refl => exact hacc | step hf _ ih => exact ih (forceStep_preserves_accepts hf hacc)

/-- Any non-empty closed cycle of forced steps prevents acceptance. -/
private theorem not_acceptsFrom_of_force_cycle {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u v : List α}
    {c₀ : Cfg Q u.length v.length} (hcyc : ForcePlus A u v c₀ c₀) :
    ¬ A.AcceptsFrom u v c₀ := by
  have hinv : ∀ {c : Cfg Q u.length v.length}, A.AcceptsFrom u v c → ¬ ForcePlus A u v c c₀ := by
    intro c hacc; induction hacc with
    | acc ha => rintro ⟨_, ⟨hna, _⟩, _⟩; rw [hna] at ha; cases ha
    | exist hk hmem haccx ih =>
        rintro ⟨c₁, ⟨_, ⟨hku, _⟩ | ⟨_, hall⟩⟩, hreach⟩
        · rw [hk] at hku; cases hku
        · rcases hall _ hmem with rfl | hnot
          · cases hreach with | refl => exact ih hcyc | step hf' hr' => exact ih ⟨_, hf', hr'⟩
          · exact absurd haccx hnot
    | @univ cx hk hall ih =>
        rintro ⟨c₁, ⟨_, ⟨_, hmem⟩ | ⟨hke, _⟩⟩, hreach⟩
        · cases hreach with | refl => exact ih _ hmem hcyc | step hf' hr' => exact ih _ hmem ⟨_, hf', hr'⟩
        · rw [hk] at hke; cases hke
  exact fun h => hinv h hcyc

/-- Control states for the 6-state `2A2TA` checking row surjectivity on half `side`. -/
inductive HalfRowsQ where
  -- Seek head 2 to `halfStartSym side` (`⊢` or `$`), then enter `pickRow` at `(1, sPos)`.
  | seekStart
  -- Universal choice over all rows `r = 0, ..., n - 1` (represented by tape-1 position `r + 1`).
  | pickRow
  -- Existential choice over columns `c = 0, ..., n - 1` on half `side`.
  | pickCol
  -- Scan past the bits of the current column to the next `#`.
  | skipCol
  -- Decrement tape 1 by `r + 1` while advancing tape 2 by `r + 1`, checking for `b1`.
  | checkEntry
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `HalfRowsQ` (cardinality `6`). -/
instance instFintypeHalfRowsQ : Fintype HalfRowsQ :=
  Fintype.ofEquiv (Fin 6)
    ⟨fun i => match i.val with
      | 0 => .seekStart | 1 => .pickRow | 2 => .pickCol
      | 3 => .skipCol | 4 => .checkEntry | _ => .acc,
     fun s => match s with
      | .seekStart => ⟨0, by decide⟩ | .pickRow => ⟨1, by decide⟩ | .pickCol => ⟨2, by decide⟩
      | .skipCol => ⟨3, by decide⟩ | .checkEntry => ⟨4, by decide⟩ | .acc => ⟨5, by decide⟩,
     fun i => by rcases i with ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s <;> rfl⟩

/-- Six-state `2A2TA` verifying that every row `r : Fin n` has at least one `b1` on half `side`. -/
def halfRowsSurjAFA (side : Bool) : TwoWayTwoTapeAFA HalfRowsQ PermSym where
  init := fun s => s == .seekStart
  kind := fun s => match s with | .pickRow => .univ | _ => .exist
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .seekStart =>
        if a₂ == halfStartSym side then
          match a₁ with | .rightEnd => [] | _ => [(.pickRow, .R, .Stay)]
        else match a₂ with | .rightEnd => [] | _ => [(.seekStart, .Stay, .R)]
    | .pickRow => match a₁ with
        | .rightEnd => [(.acc, .Stay, .Stay)]
        | .sym .a => [(.pickRow, .R, .Stay), (.pickCol, .Stay, .Stay)]
        | _ => []
    | .pickCol => match a₂ with
        | .rightEnd => []
        | _ => [(.checkEntry, .Stay, .Stay), (.skipCol, .Stay, .R)]
    | .skipCol => match a₂ with
        | .sym .sep => [(.pickCol, .Stay, .Stay)]
        | .sym .b0 | .sym .b1 => [(.skipCol, .Stay, .R)]
        | _ => []
    | .checkEntry => match a₁ with
        | .leftEnd => match a₂ with | .sym .b1 => [(.acc, .Stay, .Stay)] | _ => []
        | .sym .a => match a₂ with | .rightEnd => [] | _ => [(.checkEntry, .L, .R)]
        | _ => []
    | .acc => []
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | seekStart =>
        dsimp only at h; by_cases hc : (a₂ == halfStartSym side) = true
        · simp only [hc, ↓reduceIte] at h
          cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor])
        · simp only [hc] at h
          cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | pickRow => cases a₁ with
      | leftEnd => simp at h
      | rightEnd => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
      | sym b =>
          cases b <;> simp at h
          rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> (cases a₂ <;> simp [Move3.validFor])
    | pickCol => cases a₂ with
      | rightEnd => simp at h
      | leftEnd | sym _ =>
          simp at h; rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> (cases a₁ <;> simp [Move3.validFor])
    | skipCol => cases a₂ with
      | leftEnd | rightEnd => simp at h
      | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | checkEntry => cases a₁ with
      | rightEnd => simp at h
      | leftEnd =>
          cases a₂ with
          | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
          | _ => simp at h
      | sym b => cases b <;> simp at h; cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
    | acc => simp at h

/-- Extracts the unique row index `f c : Fin n` of the single `b1` in each column of a `ValidColsHalf`
half-word `σ`. -/
private theorem validColsHalf_to_fun {n : ℕ} {σ : List PermSym} (hv : ValidColsHalf n σ) :
    ∃ f : Fin n → Fin n, σ = joinSep .sep (List.ofFn fun c : Fin n => permCol n (f c)) := by
  obtain ⟨cols, hlen, rfl, hgood⟩ := hv
  have hcol_ex : ∀ c : Fin n, ∃ r : Fin n, cols[c.val]'(by omega) = permCol n r := by
    intro c; have hc := hgood (cols[c.val]'(by omega)) (List.getElem_mem (by omega))
    have hpos : 0 < (cols[c.val]'(by omega)).count .b1 := by omega
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp hpos)
    refine ⟨⟨r, by omega⟩, List.ext_getElem (by simp [hc.1]) fun k hk1 _ => ?_⟩
    rw [permCol_getElem n ⟨r, by omega⟩ k (by omega)]; dsimp only
    by_cases hkr : k = r
    · subst hkr; simp [hget]
    · simp only [hkr, ↓reduceIte]
      rcases hc.2.2 _ (List.getElem_mem hk1) with h0 | h1
      · exact h0
      · exfalso
        set fl := (List.finRange (cols[c.val]'(by omega)).length).filter
          fun i => (cols[c.val]'(by omega))[i.val]'i.isLt == .b1
        have hcnt_eq : (cols[c.val]'(by omega)).count .b1 = fl.length := by
          have hmap : cols[c.val]'(by omega) =
              (List.finRange (cols[c.val]'(by omega)).length).map
                fun i => (cols[c.val]'(by omega))[i.val]'i.isLt :=
            List.ext_getElem (by simp) fun _ _ _ => by simp
          conv_lhs => rw [hmap]
          rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]; rfl
        have hcard : 2 ≤ fl.toFinset.card := by
          rw [← Finset.card_pair (show (⟨r, hr⟩ : Fin _) ≠ ⟨k, hk1⟩ from fun he => hkr (congrArg Fin.val he).symm)]
          exact Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hx ⊢
            rcases hx with rfl | rfl <;> simp [fl, List.mem_finRange, hget, h1]
        have := List.toFinset_card_le fl; omega
  choose f hf using hcol_ex
  exact ⟨f, congrArg (joinSep PermSym.sep)
    (List.ext_getElem (by rw [List.length_ofFn]; exact hlen) fun i hi1 _ => by simp [hf ⟨i, by omega⟩])⟩

/-- Exact specification of `halfRowsSurjAFA side` given `ValidColsHalf n (halfWord side σ₁ σ₂)`
represented by `f : Fin n → Fin n`: accepts iff `f` is surjective (hence bijective). -/
theorem halfRowsSurjAFA_accepts_iff (side : Bool) {n : ℕ} (hn : 1 ≤ n) (σ₁ σ₂ : List PermSym)
    (h1 : ∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep) (f : Fin n → Fin n)
    (hf : halfWord side σ₁ σ₂ = joinSep .sep (List.ofFn fun c : Fin n => permCol n (f c))) :
    (halfRowsSurjAFA side).Accepts (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂) ↔
      Function.Surjective f := by
  let u := List.replicate n PermSym.a; let v := σ₁ ++ [PermSym.mid] ++ σ₂
  let A := halfRowsSurjAFA side; let sP := halfSPos side σ₁; let eP := halfEPos side σ₁ σ₂
  let hw := halfWord side σ₁ σ₂
  have heLe : eP ≤ v.length + 1 := halfEPos_le side σ₁ σ₂
  have hsLe : sP < eP := halfSPos_lt_ePos side σ₁ σ₂
  have hsLt : sP < v.length + 2 := by omega
  have hhlen : hw.length = eP - sP - 1 := halfWord_len side σ₁ σ₂
  have hne0 : n ≠ 0 := by omega
  have hcols_len : ∀ w ∈ (List.ofFn fun c : Fin n => permCol n (f c)), w.length = n := by
    intro w hw; rw [List.mem_ofFn] at hw; obtain ⟨c, rfl⟩ := hw; exact permCol_length n (f c)
  have hjoin_len : (joinSep .sep (List.ofFn fun c : Fin n => permCol n (f c))).length = n * n + (n - 1) := by
    rw [joinSep_length_uniform .sep n _ hcols_len]; simp [hne0]
  have hlen_e : eP - sP - 1 = n * n + (n - 1) := by rw [← hhlen]; dsimp only [hw]; rw [hf, hjoin_len]
  have hcol_bound : ∀ c : ℕ, c < n → sP + c * (n + 1) + 1 + n ≤ eP := by
    intro c hc; have hmul : c * (n + 1) ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (n - 1) * (n + 1) + n = n * n + (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
    omega
  have hbit_sym : ∀ (c r : Fin n) (hplt : sP + c.val * (n + 1) + 1 + r.val < v.length + 2),
      tapeAt v ⟨sP + c.val * (n + 1) + 1 + r.val, hplt⟩ = .sym (if r = f c then .b1 else .b0) := by
    intro c r hplt; have hcb := hcol_bound c.val c.isLt
    rw [half_tapeAt_interior side σ₁ σ₂ _ (by dsimp only [sP]; omega) (by dsimp only [sP, eP] at hcb ⊢; omega) hplt]
    have hidx : c.val * (n + 1) + r.val < (joinSep .sep (List.ofFn fun x : Fin n => permCol n (f x))).length := by
      rw [hjoin_len]; omega
    have heq : (halfWord side σ₁ σ₂)[sP + c.val * (n + 1) + 1 + r.val - halfSPos side σ₁ - 1]'(by
          rw [halfWord_len]; dsimp only [sP, eP] at hcb; omega) =
        (joinSep .sep (List.ofFn fun x : Fin n => permCol n (f x)))[c.val * (n + 1) + r.val]'hidx := by
      simp [hf, sP, show halfSPos side σ₁ + c.val * (n + 1) + 1 + r.val - halfSPos side σ₁ - 1 =
        c.val * (n + 1) + r.val by omega]
    rw [heq, joinSep_getElem_bit .sep n _ hcols_len c.val (by simp [c.isLt]) r.val r.isLt hidx]
    simp [permCol, Fin.ext_iff]
  have hcheck : ∀ (c r : Fin n) (k : ℕ) (hk : k ≤ r.val + 1),
      A.AcceptsFrom u v ⟨.checkEntry, ⟨k, by simp [u]; omega⟩,
        ⟨sP + c.val * (n + 1) + (r.val + 1 - k), by have := hcol_bound c.val c.isLt; omega⟩⟩ ↔ f c = r := by
    intro c r k; induction k with
    | zero =>
        intro _; have hcb := hcol_bound c.val c.isLt
        have hsym' : tapeAt v ⟨sP + c.val * (n + 1) + (r.val + 1 - 0), by omega⟩ =
            .sym (if r = f c then .b1 else .b0) := by
          convert hbit_sym c r (by omega) using 2; exact Fin.ext (by dsimp only; omega)
        by_cases heq : f c = r
        · have hs := afa_succs_singleton A u v
            (c := ⟨.checkEntry, ⟨0, by simp [u]⟩, ⟨sP + c.val * (n + 1) + (r.val + 1 - 0), by omega⟩⟩)
            (q' := .acc) (d₁ := .Stay) (d₂ := .Stay)
            (by dsimp only [A, halfRowsSurjAFA]; rw [tapeAt_zero, hsym']; simp [heq]) rfl rfl
          rw [afa_accepts_det_iff A u v rfl hs]; exact ⟨fun _ => heq, fun _ => .acc rfl⟩
        · have hs : A.succs u v ⟨.checkEntry, ⟨0, by simp [u]⟩,
              ⟨sP + c.val * (n + 1) + (r.val + 1 - 0), by omega⟩⟩ = [] := by
            unfold TwoWayTwoTapeAFA.succs; dsimp only [A, halfRowsSurjAFA]; rw [tapeAt_zero, hsym']; simp [Ne.symm heq]
          exact ⟨fun h => absurd h (afa_not_accepts_empty A u v rfl rfl hs), fun h => absurd h heq⟩
    | succ k ih =>
        intro hk; have hcb := hcol_bound c.val c.isLt
        have hta : tapeAt u ⟨k + 1, by simp [u]; omega⟩ = .sym .a := by
          rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
        have hne2 : tapeAt v ⟨sP + c.val * (n + 1) + (r.val + 1 - (k + 1)), by omega⟩ ≠ .rightEnd := fun h => by
          have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
        have hs : A.succs u v ⟨.checkEntry, ⟨k + 1, by simp [u]; omega⟩,
            ⟨sP + c.val * (n + 1) + (r.val + 1 - (k + 1)), by omega⟩⟩ =
            [⟨.checkEntry, ⟨k, by simp [u]; omega⟩, ⟨sP + c.val * (n + 1) + (r.val + 1 - k), by omega⟩⟩] :=
          afa_succs_singleton A u v (d₁ := .L) (d₂ := .R)
            (by dsimp only [A, halfRowsSurjAFA]; rw [hta]
                cases ht : tapeAt v ⟨sP + c.val * (n + 1) + (r.val + 1 - (k + 1)), by omega⟩ with
                | rightEnd => exact absurd ht hne2 | _ => rfl)
            (by simp [Move3.stepPos])
            (by simp only [Move3.stepPos,
              show sP + c.val * (n + 1) + (r.val + 1 - (k + 1)) + 1 < v.length + 2 by omega,
              ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega))
        rw [afa_accepts_det_iff A u v rfl hs]; exact ih (by omega)
  have hskip : ∀ (r c : Fin n) (rem off : ℕ), n - off = rem → (hoff : off ≤ n) →
      (A.AcceptsFrom u v ⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP + c.val * (n + 1) + 1 + off, by have := hcol_bound c.val c.isLt; omega⟩⟩ ↔
        A.AcceptsFrom u v ⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP + c.val * (n + 1) + 1 + n, by have := hcol_bound c.val c.isLt; omega⟩⟩) := by
    intro r c rem; induction rem with
    | zero => intro off hrem _; rcases show off = n by omega with rfl; rfl
    | succ rem ih =>
        intro off hrem _; have hcb := hcol_bound c.val c.isLt
        have hsym := hbit_sym c ⟨off, by omega⟩ (by omega)
        have hs : A.succs u v ⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP + c.val * (n + 1) + 1 + off, by omega⟩⟩ =
            [⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP + c.val * (n + 1) + 1 + (off + 1), by omega⟩⟩] :=
          afa_succs_singleton A u v (d₁ := .Stay) (d₂ := .R)
            (by by_cases heq : (⟨off, by omega⟩ : Fin n) = f c <;> simp [A, halfRowsSurjAFA, hsym, heq]) rfl
            (by simp only [Move3.stepPos, show sP + c.val * (n + 1) + 1 + off + 1 < v.length + 2 by omega,
              ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega))
        rw [afa_accepts_det_iff A u v rfl hs]; exact ih (off + 1) (by omega) (by omega)
  have hpickCol : ∀ (r : Fin n) (rem c : ℕ), n - c = rem → (hc : c < n) →
      (A.AcceptsFrom u v ⟨.pickCol, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP + c * (n + 1), by have := hcol_bound c hc; omega⟩⟩ ↔ ∃ c' : Fin n, c ≤ c'.val ∧ f c' = r) := by
    intro r rem; induction rem with
    | zero => intro c hrem hc; omega
    | succ rem ih =>
        intro c hrem hc; have hcb := hcol_bound c hc
        have hne2 : tapeAt v ⟨sP + c * (n + 1), by omega⟩ ≠ .rightEnd := fun h => by
          have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
        have hs : A.succs u v ⟨.pickCol, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP + c * (n + 1), by omega⟩⟩ =
            [⟨.checkEntry, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP + c * (n + 1), by omega⟩⟩,
             ⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP + c * (n + 1) + 1, by omega⟩⟩] :=
          afa_succs_pair A u v (d₁ := .Stay) (d₂ := .Stay) (e₁ := .Stay) (e₂ := .R)
            (by dsimp only [A, halfRowsSurjAFA]; cases ht : tapeAt v ⟨sP + c * (n + 1), by omega⟩ with
              | rightEnd => exact absurd ht hne2 | _ => rfl)
            rfl rfl rfl (by simp only [Move3.stepPos, show sP + c * (n + 1) + 1 < v.length + 2 by omega, ↓reduceDIte])
        rw [afa_accepts_exist2_iff A u v rfl rfl hs]
        have hchk := hcheck ⟨c, hc⟩ r (r.val + 1) le_rfl; simp only [Nat.sub_self, Nat.add_zero] at hchk
        have hsk := hskip r ⟨c, hc⟩ n 0 (Nat.sub_zero n) (Nat.zero_le n); simp only [Nat.add_zero] at hsk
        rw [hchk, hsk]
        by_cases hlast : c + 1 = n
        · have hpos_eq : sP + c * (n + 1) + 1 + n = eP := by
            have hexp : c * (n + 1) + n = (c + 1) * n + c := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
            rw [hlast] at hexp; omega
          have hsymE : tapeAt v ⟨sP + c * (n + 1) + 1 + n, by omega⟩ = halfEndSym side := by
            convert half_tapeAt_end side σ₁ σ₂ using 2; exact Fin.ext (by dsimp only [eP] at hpos_eq; exact hpos_eq)
          have hnil : A.succs u v ⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩,
              ⟨sP + c * (n + 1) + 1 + n, by omega⟩⟩ = [] := by
            simp only [TwoWayTwoTapeAFA.succs, A, halfRowsSurjAFA, hsymE]; cases side <;> rfl
          have hrej := afa_not_accepts_empty A u v rfl rfl hnil
          exact ⟨fun h => h.elim (fun heq => ⟨⟨c, hc⟩, le_rfl, heq⟩) (fun hb => absurd hb hrej),
            fun ⟨c', hle, heq⟩ => Or.inl (by
              have : c' = ⟨c, hc⟩ := Fin.ext (by dsimp only; have := c'.isLt; omega); subst this; exact heq)⟩
        · have hidx_sep : c * (n + 1) + n < (joinSep .sep (List.ofFn fun x : Fin n => permCol n (f x))).length := by
            rw [hjoin_len]; have h1m : (c + 1) * (n + 1) ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
            have hleft : (c + 1) * (n + 1) = c * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
            cases n with
            | zero => omega
            | succ m =>
                simp only [Nat.add_sub_cancel] at h1m ⊢
                have hright : m * (m + 1 + 1) = m * (m + 1) + m := by rw [Nat.mul_add, Nat.mul_one]
                have htot : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := by rw [Nat.add_mul, Nat.one_mul]
                omega
          have hsymSep : tapeAt v ⟨sP + c * (n + 1) + 1 + n, by omega⟩ = .sym .sep := by
            rw [half_tapeAt_interior side σ₁ σ₂ _ (by dsimp only [sP]; omega)
              (by dsimp only [sP, eP] at hlen_e ⊢; rw [hjoin_len] at hidx_sep; omega)
              (by dsimp only [v] at heLe; omega)]
            have heq : (halfWord side σ₁ σ₂)[sP + c * (n + 1) + 1 + n - halfSPos side σ₁ - 1]'(by
                  rw [halfWord_len]; dsimp only [sP, eP] at hlen_e ⊢; rw [hjoin_len] at hidx_sep; omega) =
                (joinSep .sep (List.ofFn fun x : Fin n => permCol n (f x)))[c * (n + 1) + n]'hidx_sep := by
              simp [hf, sP, show halfSPos side σ₁ + c * (n + 1) + 1 + n - halfSPos side σ₁ - 1 =
                c * (n + 1) + n by omega]
            rw [heq, joinSep_getElem_sep .sep n _ hcols_len c (by simp; omega) hidx_sep]
          have hnextPos : sP + c * (n + 1) + 1 + n = sP + (c + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hstepSep : A.succs u v ⟨.skipCol, ⟨r.val + 1, by simp [u]; omega⟩,
              ⟨sP + c * (n + 1) + 1 + n, by omega⟩⟩ =
              [⟨.pickCol, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP + (c + 1) * (n + 1), by omega⟩⟩] :=
            afa_succs_singleton A u v (d₁ := .Stay) (d₂ := .Stay)
              (by simp [A, halfRowsSurjAFA, hsymSep]) rfl (by simp [Move3.stepPos, hnextPos])
          rw [afa_accepts_det_iff A u v rfl hstepSep, ih (c + 1) (by omega) (by omega)]
          exact ⟨fun h => h.elim (fun heq => ⟨⟨c, hc⟩, le_rfl, heq⟩) (fun ⟨c', hle, heq⟩ => ⟨c', by omega, heq⟩),
            fun ⟨c', hle, heq⟩ => if heqc : c'.val = c then
              Or.inl (by rw [show (⟨c, hc⟩ : Fin n) = c' from Fin.ext heqc.symm]; exact heq)
              else Or.inr ⟨c', by omega, heq⟩⟩
  have hpickRow : ∀ (rem k : ℕ), n + 1 - k = rem → 1 ≤ k → (hk2 : k ≤ n + 1) →
      (A.AcceptsFrom u v ⟨.pickRow, ⟨k, by simp [u]; omega⟩, ⟨sP, by omega⟩⟩ ↔
        ∀ r : Fin n, k - 1 ≤ r.val → ∃ c : Fin n, f c = r) := by
    intro rem; induction rem with
    | zero =>
        intro k hrem hk1 hk2; rcases show k = n + 1 by omega with rfl
        have htr : tapeAt u ⟨n + 1, by simp [u]⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff u _).mpr (by simp [u])
        have hs := afa_succs_singleton A u v (c := ⟨.pickRow, ⟨n + 1, by simp [u]⟩, ⟨sP, by omega⟩⟩)
          (q' := .acc) (d₁ := .Stay) (d₂ := .Stay) (by simp [A, halfRowsSurjAFA, htr]) rfl rfl
        rw [afa_accepts_det_iff A u v rfl hs]; exact ⟨fun _ r hr => by omega, fun _ => .acc rfl⟩
    | succ rem ih =>
        intro k hrem hk1 hk2
        have hta : tapeAt u ⟨k, by simp [u]; omega⟩ = .sym .a := by
          rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
        have hs := afa_succs_pair A u v (c := ⟨.pickRow, ⟨k, by simp [u]; omega⟩, ⟨sP, by omega⟩⟩)
          (q₁ := .pickRow) (d₁ := .R) (d₂ := .Stay) (q₂ := .pickCol) (e₁ := .Stay) (e₂ := .Stay)
          (i₁ := ⟨k + 1, by simp [u]; omega⟩) (j₁ := ⟨sP, by omega⟩)
          (i₂ := ⟨k, by simp [u]; omega⟩) (j₂ := ⟨sP, by omega⟩)
          (by simp [A, halfRowsSurjAFA, hta]) (by simp [Move3.stepPos, u, show k + 1 < n + 2 by omega]) rfl rfl rfl
        rw [afa_accepts_univ2_iff A u v rfl rfl hs, ih (k + 1) (by omega) (by omega) (by omega)]
        have hpc := hpickCol ⟨k - 1, by omega⟩ n 0 (Nat.sub_zero n) (by omega)
        simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_le, true_and] at hpc
        have hkeq : (⟨k, by simp [u]; omega⟩ : Fin (u.length + 2)) =
            ⟨(⟨k - 1, by omega⟩ : Fin n).val + 1, by simp [u]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hkeq, hpc]
        exact ⟨fun ⟨hrest, hthis⟩ r hr =>
            if heq : r.val = k - 1 then (show r = ⟨k - 1, by omega⟩ from Fin.ext heq) ▸ hthis else hrest r (by omega),
          fun hall => ⟨fun r hr => hall r (by omega), hall ⟨k - 1, by omega⟩ le_rfl⟩⟩
  have hseek : ∀ (d : ℕ) (j : Fin (v.length + 2)), sP - j.val = d → j.val ≤ sP →
      (A.AcceptsFrom u v ⟨.seekStart, ⟨0, by simp [u]⟩, j⟩ ↔
        A.AcceptsFrom u v ⟨.pickRow, ⟨1, by simp [u]⟩, ⟨sP, hsLt⟩⟩) := by
    intro d; induction d with
    | zero =>
        intro j hd hle; have hj : j = ⟨sP, hsLt⟩ := Fin.ext (by dsimp only; omega); subst hj
        have hs := afa_succs_singleton A u v (c := ⟨.seekStart, ⟨0, by simp [u]⟩, ⟨sP, hsLt⟩⟩)
          (q' := .pickRow) (d₁ := .R) (d₂ := .Stay) (i' := ⟨1, by simp [u]⟩) (j' := ⟨sP, hsLt⟩)
          (by dsimp only [A, halfRowsSurjAFA]; rw [tapeAt_zero, half_tapeAt_start]; simp)
          (by simp [Move3.stepPos, u, show 1 < n + 2 by omega]) rfl
        exact afa_accepts_det_iff A u v rfl hs
    | succ d ih =>
        intro j hd hle; have hne_start := half_tapeAt_ne_start side σ₁ σ₂ h1 j (by dsimp only [sP] at hd; omega)
        have hne_end : tapeAt v j ≠ .rightEnd := fun h => by have := (tapeAt_eq_rightEnd_iff v j).mp h; omega
        have hs : A.succs u v ⟨.seekStart, ⟨0, by simp [u]⟩, j⟩ =
            [⟨.seekStart, ⟨0, by simp [u]⟩, ⟨j.val + 1, by omega⟩⟩] :=
          afa_succs_singleton A u v (d₁ := .Stay) (d₂ := .R)
            (by dsimp only [A, halfRowsSurjAFA]; rw [beq_false_of_ne hne_start]
                simp only [Bool.false_eq_true, ↓reduceIte])
            rfl (by simp only [Move3.stepPos, show j.val + 1 < v.length + 2 by omega, ↓reduceDIte])
        rw [afa_accepts_det_iff A u v rfl hs]
        exact ih ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hacc_eq : A.Accepts u v ↔ A.AcceptsFrom u v ⟨.seekStart, ⟨0, by simp [u]⟩, ⟨0, by omega⟩⟩ :=
    ⟨fun ⟨q, hq, hrun⟩ => by
        have : q = .seekStart := by simpa [A, halfRowsSurjAFA] using hq
        subst this; simpa [initCfg] using hrun,
     fun hrun => ⟨.seekStart, rfl, by simpa [initCfg] using hrun⟩⟩
  rw [hacc_eq, hseek sP ⟨0, by omega⟩ (Nat.sub_zero _) (Nat.zero_le _), hpickRow n 1 (by omega) le_rfl (by omega)]
  simp [Function.Surjective]

/-- Combining `ValidColsHalf` and `halfRowsSurjAFA` yields an exact permutation encoding
`halfWord side σ₁ σ₂ = encodePerm π`. -/
theorem validPerm_iff_cols_and_rows (side : Bool) {n : ℕ} (hn : 1 ≤ n)
    (σ₁ σ₂ : List PermSym)
    (h1 : ∀ x ∈ σ₁, x = .b0 ∨ x = .b1 ∨ x = .sep) :
    (ValidColsHalf n (halfWord side σ₁ σ₂) ∧
      (halfRowsSurjAFA side).Accepts (List.replicate n .a) (σ₁ ++ [PermSym.mid] ++ σ₂)) ↔
      ∃ π : Equiv.Perm (Fin n), halfWord side σ₁ σ₂ = encodePerm π := by
  constructor
  · rintro ⟨hv, hrows⟩
    obtain ⟨f, hf⟩ := validColsHalf_to_fun hv
    have hsurj : Function.Surjective f := (halfRowsSurjAFA_accepts_iff side hn σ₁ σ₂ h1 f hf).mp hrows
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    refine ⟨Equiv.ofBijective f hbij, ?_⟩
    rw [hf]; rfl
  · rintro ⟨π, hπ⟩
    refine ⟨⟨List.ofFn fun c : Fin n => permCol n (π c), by simp, hπ, fun w hw => ?_⟩, ?_⟩
    · rw [List.mem_ofFn] at hw; obtain ⟨c, rfl⟩ := hw
      refine ⟨permCol_length n (π c), ?_, fun x hx => ?_⟩
      · unfold permCol
        rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
        have h1eq : (List.finRange n).countP
            ((fun x => x == PermSym.b1) ∘ fun i : Fin n => if i = π c then PermSym.b1 else .b0) =
            (List.finRange n).countP (fun i : Fin n => i == π c) := by
          congr 1; funext i; simp only [Function.comp_apply]; by_cases h : i = π c <;> simp [h]
        rw [h1eq, ← List.count_eq_countP, List.count_finRange]
      · unfold permCol at hx; rw [List.mem_ofFn] at hx; obtain ⟨r, rfl⟩ := hx
        by_cases h : r = π c <;> simp [h]
    · exact (halfRowsSurjAFA_accepts_iff side hn σ₁ σ₂ h1 π hπ).mpr π.surjective

/-! ### 2.3 Phase-2 Inversion-Loop Equality Checker (`[CES17-E1]`) and `Lemma 2` for `permRel` -/

/-- Control states for Carton–Exibard–Serre's universal Phase-2 permutation-equality checker. -/
inductive Phase2Q where
  -- At `(0, 0)`: step `(Stay, R)` into `advanceRight false` (past column `0` of `σ₁`).
  | init
  -- Scan right across remaining bits of the current column on half `side` to `#` or end-of-half.
  | advanceRight (side : Bool)
  -- Universal branch at column boundary `#` on half `side`: measure this column or skip right.
  | chooseNextCol (side : Bool)
  -- Measure the row `r` of the `b1` bit in the selected column on half `side` into tape 1.
  | measureRow (side : Bool)
  -- Cross tape 2 from half `side` to the start delimiter of half `!side` preserving head 1.
  | gotoOppStart (side : Bool)
  -- Existentially pick the unique column `d*` on half `side` with `b1` in row `r` (skipping bits).
  | pickOppCol (side : Bool)
  -- Probe candidate column `d` on half `side` by walking `(L, R)` down `r + 1` steps; reject on `b0`.
  | probeDown (side : Bool)
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Phase2Q` (cardinality `14`). -/
instance instFintypePhase2Q : Fintype Phase2Q :=
  Fintype.ofEquiv (Bool ⊕ (Fin 6 × Bool))
    ⟨fun x => (match x with
        | .inl false => .init | .inl true => .acc
        | .inr (⟨0, _⟩, b) => .advanceRight b | .inr (⟨1, _⟩, b) => .chooseNextCol b
        | .inr (⟨2, _⟩, b) => .measureRow b | .inr (⟨3, _⟩, b) => .gotoOppStart b
        | .inr (⟨4, _⟩, b) => .pickOppCol b | .inr (_, b) => .probeDown b),
     fun s => (match s with
        | .init => .inl false | .acc => .inl true
        | .advanceRight b => .inr (⟨0, by decide⟩, b) | .chooseNextCol b => .inr (⟨1, by decide⟩, b)
        | .measureRow b => .inr (⟨2, by decide⟩, b) | .gotoOppStart b => .inr (⟨3, by decide⟩, b)
        | .pickOppCol b => .inr (⟨4, by decide⟩, b) | .probeDown b => .inr (⟨5, by decide⟩, b)),
     fun x => by
       rcases x with b | ⟨⟨v, hv⟩, b⟩
       · cases b <;> rfl
       · rcases v with _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s <;> rfl⟩

/-- Phase-2 universal inversion-loop `2A2TA` checking `π₁ = π₂` on `(a^n, encodePerm π₁ $ encodePerm π₂)`.
The parameter `acceptRightEnd : Bool` captures `[CES17-E1]`: `true` is the repaired machine that
accepts upon hitting right endmarker `⊣` on the right half; `false` models the manuscript's omission
(accepting only at `$`), which fails on `n = 2`, `π₁ = π₂ = id`. -/
def phase2EqPermAFA (acceptRightEnd : Bool) : TwoWayTwoTapeAFA Phase2Q PermSym where
  init := fun s => s == .init
  kind := fun s => match s with | .chooseNextCol _ => .univ | _ => .exist
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .init => match a₂ with | .rightEnd => [] | _ => [(.advanceRight false, .Stay, .R)]
    | .advanceRight side =>
        if a₂ == .sym .sep then [(.chooseNextCol side, .Stay, .Stay)]
        else if a₂ == halfEndSym side then
          if !side || acceptRightEnd then [(.acc, .Stay, .Stay)] else []
        else match a₂ with | .sym .b0 | .sym .b1 => [(.advanceRight side, .Stay, .R)] | _ => []
    | .chooseNextCol side => match a₁, a₂ with
        | .rightEnd, _ => []
        | _, .rightEnd => []
        | _, _ => [(.measureRow side, .R, .R), (.advanceRight side, .Stay, .R)]
    | .measureRow side => match a₂ with
        | .sym .b0 => match a₁ with | .rightEnd => [] | _ => [(.measureRow side, .R, .R)]
        | .sym .b1 => [(.gotoOppStart side, .Stay, .Stay)]
        | _ => []
    | .gotoOppStart side =>
        if side then
          match a₂ with | .leftEnd => [(.pickOppCol false, .Stay, .Stay)] | _ => [(.gotoOppStart true, .Stay, .L)]
        else
          match a₂ with
          | .sym .mid => [(.pickOppCol true, .Stay, .Stay)]
          | .rightEnd => []
          | _ => [(.gotoOppStart false, .Stay, .R)]
    | .pickOppCol side =>
        if a₂ == halfStartSym side || a₂ == .sym .sep then
          match a₂ with
          | .rightEnd => []
          | _ => [(.probeDown side, .Stay, .Stay), (.pickOppCol side, .Stay, .R)]
        else match a₂ with | .sym .b0 | .sym .b1 => [(.pickOppCol side, .Stay, .R)] | _ => []
    | .probeDown side => match a₁ with
        | .leftEnd => match a₂ with
            | .sym .b1 => [(.advanceRight side, .Stay, .R)]
            | _ => []
        | .sym .a => match a₂ with | .rightEnd => [] | _ => [(.probeDown side, .L, .R)]
        | _ => []
    | .acc => []
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | init => cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | advanceRight side =>
        dsimp only at h; by_cases h1 : (a₂ == TapeSym.sym PermSym.sep) = true
        · simp only [h1, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> cases a₂ <;> simp [Move3.validFor]
        · simp only [h1] at h; by_cases h2 : (a₂ == halfEndSym side) = true
          · simp only [h2, ↓reduceIte] at h; cases side <;> cases acceptRightEnd <;> simp at h
            all_goals (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> cases a₂ <;> simp [Move3.validFor])
          · simp only [h2] at h; cases a₂ with
            | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
            | _ => simp at h
    | chooseNextCol _ =>
        cases a₁ <;> cases a₂ <;> simp at h <;>
          (rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp [Move3.validFor])
    | measureRow _ =>
        cases a₂ with
        | sym b =>
            cases b <;> simp at h
            · cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
            · rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
        | _ => simp at h
    | gotoOppStart side =>
        cases side with
        | true =>
            dsimp only at h
            cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
        | false =>
            dsimp only at h; cases a₂ with
            | rightEnd => simp at h
            | leftEnd => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
            | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | pickOppCol side =>
        dsimp only at h; by_cases hc : ((a₂ == halfStartSym side) || (a₂ == TapeSym.sym PermSym.sep)) = true
        · simp only [hc, ↓reduceIte] at h; cases a₂ <;> simp at h <;>
            (rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases a₁ <;> simp [Move3.validFor])
        · simp only [hc] at h; cases a₂ with
          | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
          | _ => simp at h
    | probeDown _ =>
        cases a₁ with
        | rightEnd => simp at h
        | leftEnd =>
            cases a₂ with
            | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
            | _ => simp at h
        | sym b =>
            cases b <;> simp at h
            cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
    | acc => simp at h

/-- Every non-identity permutation on `Fin n` admits an inversion `a < b` with `f b < f a`. -/
private theorem perm_exists_inversion {n : ℕ} {f : Equiv.Perm (Fin n)} (hne : f ≠ Equiv.refl (Fin n)) :
    ∃ a b : Fin n, a.val < b.val ∧ (f b).val < (f a).val := by
  by_contra hall; push Not at hall
  have hmono : ∀ a b : Fin n, a.val < b.val → (f a).val < (f b).val := fun a b hab => by
    have := hall a b hab
    have : (f a).val ≠ (f b).val := fun hv => (Nat.ne_of_lt hab) (congrArg Fin.val (f.injective (Fin.ext hv)))
    omega
  have hge : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val := fun k => by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih => intro hk; have := hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k); have := ih (by omega); omega
  have hle : ∀ (d k : ℕ), n - 1 - k = d → (hk : k < n) → (f ⟨k, hk⟩).val ≤ k := fun d => by
    induction d with
    | zero => intro k _ hk; have := (f ⟨k, hk⟩).isLt; omega
    | succ d ih =>
        intro k _ hk; have := hmono ⟨k, hk⟩ ⟨k + 1, by omega⟩ (Nat.lt_succ_self k)
        have := ih (k + 1) (by omega) (by omega); omega
  apply hne; ext i; have h1 := hge i.val i.isLt; have h2 := hle (n - 1 - i.val) i.val rfl i.isLt
  have hfi : f ⟨i.val, i.isLt⟩ = f i := rfl; rw [hfi] at h1 h2; simp only [Equiv.refl_apply]; omega

/-- Reusable column bound for `encodePerm π₁ ++ [.mid] ++ encodePerm π₂`. -/
private theorem encodePerm_col_bound {n : ℕ} (hn : 1 ≤ n) (π₁ π₂ : Equiv.Perm (Fin n))
    (side : Bool) (c : Fin n) :
    halfSPos side (encodePerm π₁) + c.val * (n + 1) + 1 + n ≤
      halfEPos side (encodePerm π₁) (encodePerm π₂) := by
  have hne0 : n ≠ 0 := by omega
  have hl1 : (encodePerm π₁).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne0, ↓reduceIte]
  have hl2 : (encodePerm π₂).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne0, ↓reduceIte]
  have hmul : c.val * (n + 1) ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hexp : (n - 1) * (n + 1) + n = n * n + (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
  cases side <;> simp [halfSPos, halfEPos, hl1, hl2] <;> omega

/-- Reusable tape-2 separator lookup for `encodePerm π₁ ++ [.mid] ++ encodePerm π₂`. -/
private theorem encodePerm_tapeAt_sep {n : ℕ} (hn : 1 ≤ n) (π₁ π₂ : Equiv.Perm (Fin n))
    (side : Bool) (c : ℕ) (hcn : c + 1 < n)
    (hj : halfSPos side (encodePerm π₁) + c * (n + 1) + 1 + n <
      (encodePerm π₁ ++ [PermSym.mid] ++ encodePerm π₂).length + 2) :
    tapeAt (encodePerm π₁ ++ [PermSym.mid] ++ encodePerm π₂)
      ⟨halfSPos side (encodePerm π₁) + c * (n + 1) + 1 + n, hj⟩ = .sym .sep := by
  have hne0 : n ≠ 0 := by omega
  set p := if side then π₂ else π₁
  have hlp : (encodePerm p).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne0, ↓reduceIte]
  have hidx : c * (n + 1) + n < (encodePerm p).length := by
    rw [hlp]; have h1m : (c + 1) * (n + 1) ≤ (n - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hleft : (c + 1) * (n + 1) = c * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
    cases n with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel] at h1m ⊢
        have := Nat.mul_add m (m + 1) 1; have := Nat.add_mul m 1 (m + 1); omega
  have hwh : halfWord side (encodePerm π₁) (encodePerm π₂) = encodePerm p := by cases side <;> rfl
  have hh := halfWord_len side (encodePerm π₁) (encodePerm π₂); rw [hwh] at hh
  rw [half_tapeAt_interior side (encodePerm π₁) (encodePerm π₂) _ (by omega) (by omega) hj]
  have hsub : halfSPos side (encodePerm π₁) + c * (n + 1) + 1 + n - halfSPos side (encodePerm π₁) - 1 =
      c * (n + 1) + n := by omega
  have heq : (halfWord side (encodePerm π₁) (encodePerm π₂))[
      halfSPos side (encodePerm π₁) + c * (n + 1) + 1 + n - halfSPos side (encodePerm π₁) - 1]'(by
        rw [halfWord_len]; omega) = (encodePerm p)[c * (n + 1) + n]'hidx := by
    cases side <;> simp [halfWord, p, hsub]
  rw [heq, encodePerm_getElem_sep p c hcn hidx]

/-- Core macro-step characterization of `phase2EqPermAFA acceptRightEnd` on valid permutation pairs
`(a^n, encodePerm π₁ $ encodePerm π₂)` (`n ≥ 1`). -/
private theorem phase2_macro_steps (acceptRightEnd : Bool) {n : ℕ} (hn : 1 ≤ n)
    (π₁ π₂ : Equiv.Perm (Fin n)) :
    let u := List.replicate n PermSym.a
    let v := encodePerm π₁ ++ [PermSym.mid] ++ encodePerm π₂
    let A := phase2EqPermAFA acceptRightEnd
    let sP := fun side => halfSPos side (encodePerm π₁)
    let pOf := fun (side : Bool) => if side then π₂ else π₁
    (∀ (side : Bool) (c : Fin n) (off : ℕ), off ≤ n →
        ∀ (hj : sP side + c.val * (n + 1) + 1 + off < v.length + 2)
          (hjN : sP side + c.val * (n + 1) + 1 + n < v.length + 2),
      ForceReach A u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + off, hj⟩⟩
        ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hjN⟩⟩ ∧
      (A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + off, hj⟩⟩ ↔
        A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hjN⟩⟩)) ∧
    (∀ (side : Bool) (c : Fin n), c.val + 1 < n →
        ∀ (hj : sP side + c.val * (n + 1) + 1 + n < v.length + 2)
          (hj' : sP side + (c.val + 1) * (n + 1) < v.length + 2),
      ForceStep A u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩
        ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + (c.val + 1) * (n + 1), hj'⟩⟩ ∧
      (A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩ ↔
        A.AcceptsFrom u v ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + (c.val + 1) * (n + 1), hj'⟩⟩)) ∧
    (∀ (side : Bool) (c : Fin n), c.val + 1 = n →
        ∀ (hj : sP side + c.val * (n + 1) + 1 + n < v.length + 2),
      A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩ ↔
        (!side || acceptRightEnd) = true) ∧
    (∀ (side : Bool) (c : Fin n)
        (hj : sP side + c.val * (n + 1) < v.length + 2)
        (hj1 : sP side + c.val * (n + 1) + 1 < v.length + 2)
        (hj' : sP (!side) + ((pOf (!side)).symm (pOf side c)).val * (n + 1) + 1 + n < v.length + 2),
      ForcePlus A u v ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1), hj⟩⟩
        ⟨.advanceRight (!side), ⟨0, by simp [u]⟩,
          ⟨sP (!side) + ((pOf (!side)).symm (pOf side c)).val * (n + 1) + 1 + n, hj'⟩⟩ ∧
      (A.AcceptsFrom u v ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1), hj⟩⟩ ↔
        A.AcceptsFrom u v ⟨.advanceRight (!side), ⟨0, by simp [u]⟩,
          ⟨sP (!side) + ((pOf (!side)).symm (pOf side c)).val * (n + 1) + 1 + n, hj'⟩⟩ ∧
        A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩,
          ⟨sP side + c.val * (n + 1) + 1, hj1⟩⟩)) := by
  intro u v A sP pOf
  set eP := fun side => halfEPos side (encodePerm π₁) (encodePerm π₂)
  let fR (c₁ c₂ : Cfg Phase2Q u.length v.length) : Prop :=
    ForceReach A u v c₁ c₂ ∧ (A.AcceptsFrom u v c₁ ↔ A.AcceptsFrom u v c₂)
  have hne0 : n ≠ 0 := by omega
  have hl1 : (encodePerm π₁).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne0, ↓reduceIte]
  have hl2 : (encodePerm π₂).length = n * n + (n - 1) := by rw [encodePerm_length]; simp only [hne0, ↓reduceIte]
  have hbound : ∀ (side : Bool) (c : Fin n), sP side + c.val * (n + 1) + 1 + n ≤ eP side :=
    encodePerm_col_bound hn π₁ π₂
  have hltV : ∀ (side : Bool) (c : Fin n), sP side + c.val * (n + 1) + 1 + n < v.length + 2 := fun side c => by
    have := hbound side c; have := halfEPos_le side (encodePerm π₁) (encodePerm π₂); dsimp only [sP, eP, v] at *; omega
  have hsLtV : ∀ (side : Bool), sP side < v.length + 2 := fun side => by
    have := halfSPos_lt_ePos side (encodePerm π₁) (encodePerm π₂)
    have := halfEPos_le side (encodePerm π₁) (encodePerm π₂); dsimp only [sP, v] at *; omega
  have hbit : ∀ (side : Bool) (c r : Fin n) (hj : sP side + c.val * (n + 1) + 1 + r.val < v.length + 2),
      tapeAt v ⟨sP side + c.val * (n + 1) + 1 + r.val, hj⟩ = .sym (if r = pOf side c then .b1 else .b0) := by
    intro side c r hj; have hcb := hbound side c
    rw [half_tapeAt_interior side (encodePerm π₁) (encodePerm π₂) _
      (by dsimp only [sP]; omega) (by dsimp only [sP, eP] at hcb ⊢; omega) hj]
    have hsub : sP side + c.val * (n + 1) + 1 + r.val - halfSPos side (encodePerm π₁) - 1 =
        c.val * (n + 1) + r.val := by dsimp only [sP]; omega
    have hidx : c.val * (n + 1) + r.val < (encodePerm (pOf side)).length := by
      have hh := halfWord_len side (encodePerm π₁) (encodePerm π₂)
      have hwh : halfWord side (encodePerm π₁) (encodePerm π₂) = encodePerm (pOf side) := by cases side <;> rfl
      rw [← hwh, hh]; dsimp only [sP, eP] at hcb; omega
    have heq : (halfWord side (encodePerm π₁) (encodePerm π₂))[
        sP side + c.val * (n + 1) + 1 + r.val - halfSPos side (encodePerm π₁) - 1]'(by
          rw [halfWord_len]; dsimp only [sP, eP] at hcb; omega) =
        (encodePerm (pOf side))[c.val * (n + 1) + r.val]'hidx := by cases side <;> simp [halfWord, pOf, hsub]
    rw [heq, encodePerm_getElem_bit (pOf side) c r hidx]
  have hcolEnd : ∀ (side : Bool) (d : ℕ), d + 1 = n → sP side + d * (n + 1) + 1 + n = eP side := fun side d hlast => by
    have hexp : d * (n + 1) + n = (d + 1) * n + d := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]; omega
    rw [hlast] at hexp; cases side <;> simp [sP, eP, halfSPos, halfEPos, hl1, hl2] <;> omega
  have hcolNext : ∀ (side : Bool) (d : ℕ), sP side + d * (n + 1) + 1 + n = sP side + (d + 1) * (n + 1) :=
    fun side d => by rw [Nat.add_mul, Nat.one_mul]; omega
  -- 1. Unified bit-column scan for `advanceRight side` and `pickOppCol side`.
  have hscan : ∀ (q : Phase2Q), A.accept q = false →
      (∀ a₁, A.step q a₁ (.sym .b0) = [(q, .Stay, .R)] ∧ A.step q a₁ (.sym .b1) = [(q, .Stay, .R)]) →
      ∀ (side : Bool) (c : Fin n) (i : Fin (u.length + 2)) (rem off : ℕ), n - off = rem → off ≤ n →
        ∀ (hj : sP side + c.val * (n + 1) + 1 + off < v.length + 2)
          (hjN : sP side + c.val * (n + 1) + 1 + n < v.length + 2),
        fR ⟨q, i, ⟨sP side + c.val * (n + 1) + 1 + off, hj⟩⟩
           ⟨q, i, ⟨sP side + c.val * (n + 1) + 1 + n, hjN⟩⟩ := by
    intro q hna hst side c i rem; induction rem with
    | zero => intro off hrem _ hj hjN; rcases show off = n by omega with rfl; exact ⟨.refl _, Iff.rfl⟩
    | succ rem ih =>
        intro off hrem hoff hj hjN; have hsym := hbit side c ⟨off, by omega⟩ hj
        have hsucc : A.succs u v ⟨q, i, ⟨sP side + c.val * (n + 1) + 1 + off, hj⟩⟩ =
            [⟨q, i, ⟨sP side + c.val * (n + 1) + 1 + (off + 1), by omega⟩⟩] := by
          apply afa_succs_singleton _ _ _ (d₁ := .Stay) (d₂ := .R)
          · rw [hsym]; by_cases heq : (⟨off, by omega⟩ : Fin n) = pOf side c <;>
              simp only [heq, ↓reduceIte, (hst _).1, (hst _).2]
          · rfl
          · simp only [Move3.stepPos, show sP side + c.val * (n + 1) + 1 + off + 1 < v.length + 2 by omega,
              ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega)
        have ⟨hfr, hiff⟩ := ih (off + 1) (by omega) (by omega) (by omega) hjN
        exact ⟨.step (.of_det hna hsucc) hfr, (afa_accepts_det_iff A u v hna hsucc).trans hiff⟩
  have hadv : ∀ (side : Bool) (c : Fin n) (off : ℕ), off ≤ n →
      ∀ (hj : sP side + c.val * (n + 1) + 1 + off < v.length + 2)
        (hjN : sP side + c.val * (n + 1) + 1 + n < v.length + 2),
      fR ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + off, hj⟩⟩
         ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hjN⟩⟩ :=
    fun side c off hoff hj hjN => hscan (.advanceRight side) rfl
      (fun _ => ⟨by cases side <;> rfl, by cases side <;> rfl⟩) side c ⟨0, by simp [u]⟩ (n - off) off rfl hoff hj hjN
  -- 2. `advanceRight` at column end (`#` vs `halfEndSym`).
  have hsep_step : ∀ (side : Bool) (c : Fin n), c.val + 1 < n →
      ∀ (hj : sP side + c.val * (n + 1) + 1 + n < v.length + 2)
        (hj' : sP side + (c.val + 1) * (n + 1) < v.length + 2),
      ForceStep A u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩
        ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + (c.val + 1) * (n + 1), hj'⟩⟩ ∧
      (A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩ ↔
        A.AcceptsFrom u v ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + (c.val + 1) * (n + 1), hj'⟩⟩) := by
    intro side c hcn hj hj'
    have hsymSep : tapeAt v ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩ = .sym .sep :=
      encodePerm_tapeAt_sep hn π₁ π₂ side c.val hcn hj
    have hsucc := afa_succs_singleton A u v
      (c := ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩)
      (q' := .chooseNextCol side) (d₁ := .Stay) (d₂ := .Stay)
      (i' := ⟨0, by simp [u]⟩) (j' := ⟨sP side + (c.val + 1) * (n + 1), hj'⟩)
      (by simp [A, phase2EqPermAFA, hsymSep]) rfl (by simp [Move3.stepPos, hcolNext side c.val])
    exact ⟨.of_det rfl hsucc, afa_accepts_det_iff A u v rfl hsucc⟩
  have hend_step : ∀ (side : Bool) (c : Fin n), c.val + 1 = n →
      ∀ (hj : sP side + c.val * (n + 1) + 1 + n < v.length + 2),
      A.AcceptsFrom u v ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩ ↔
        (!side || acceptRightEnd) = true := by
    intro side c hlast hj
    have hsymE : tapeAt v ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩ = halfEndSym side := by
      convert half_tapeAt_end side (encodePerm π₁) (encodePerm π₂) using 2; exact Fin.ext (hcolEnd side c.val hlast)
    by_cases hok : (!side || acceptRightEnd) = true
    · have hsucc := afa_succs_singleton A u v
        (c := ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩)
        (q' := .acc) (d₁ := .Stay) (d₂ := .Stay)
        (by dsimp only [A, phase2EqPermAFA]; rw [hsymE]; cases side <;> (simp [halfEndSym] at hok ⊢; try simp [hok]))
        rfl rfl
      rw [afa_accepts_det_iff A u v rfl hsucc]; exact ⟨fun _ => hok, fun _ => .acc rfl⟩
    · have hnil : A.succs u v
          ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1 + n, hj⟩⟩ = [] := by
        unfold TwoWayTwoTapeAFA.succs; dsimp only [A, phase2EqPermAFA]; rw [hsymE]
        cases side <;> (simp [halfEndSym] at hok ⊢; try simp [hok])
      exact ⟨fun h => absurd h (afa_not_accepts_empty A u v rfl rfl hnil), fun h => absurd h hok⟩
  -- 3. Deterministic cross-over chain: `measureRow -> gotoOppStart -> pickOppCol`.
  have hmeas_goto : ∀ (side : Bool) (c : Fin n),
      fR ⟨.measureRow side, ⟨1, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1, by have := hltV side c; omega⟩⟩
         ⟨.pickOppCol (!side), ⟨(pOf side c).val + 1, by simp [u]; omega⟩, ⟨sP (!side), hsLtV (!side)⟩⟩ := by
    intro side c
    have hgoto : ∀ (r : Fin n) (d : ℕ) (j : Fin (v.length + 2)),
        (if side then j.val else sP true - j.val) = d → (if side then True else j.val ≤ sP true) →
        fR ⟨.gotoOppStart side, ⟨r.val + 1, by simp [u]; omega⟩, j⟩
           ⟨.pickOppCol (!side), ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP (!side), hsLtV (!side)⟩⟩ := by
      intro r d; induction d with
      | zero =>
          intro j hd hle; cases side with
          | true =>
              simp only [↓reduceIte] at hd
              have hj0 : j = ⟨sP false, hsLtV false⟩ := Fin.ext (by dsimp only [sP, halfSPos]; exact hd); subst hj0
              have hs := afa_succs_singleton A u v (q' := .pickOppCol false) (d₁ := .Stay) (d₂ := .Stay)
                (c := ⟨.gotoOppStart true, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP false, hsLtV false⟩⟩)
                (by simp only [A, phase2EqPermAFA, sP, halfSPos, Bool.false_eq_true, ↓reduceIte, tapeAt_zero]) rfl rfl
              exact ⟨.step (.of_det rfl hs) (.refl _), afa_accepts_det_iff A u v rfl hs⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hd hle
              have hjeq : j = ⟨sP true, hsLtV true⟩ := Fin.ext (by dsimp only; omega); subst hjeq
              have hmid := half_tapeAt_start true (encodePerm π₁) (encodePerm π₂)
              have hs := afa_succs_singleton A u v (q' := .pickOppCol true) (d₁ := .Stay) (d₂ := .Stay)
                (c := ⟨.gotoOppStart false, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP true, hsLtV true⟩⟩)
                (by dsimp only [A, phase2EqPermAFA]; rw [hmid]; rfl) rfl rfl
              exact ⟨.step (.of_det rfl hs) (.refl _), afa_accepts_det_iff A u v rfl hs⟩
      | succ d ih =>
          intro j hd hle; cases side with
          | true =>
              simp only [↓reduceIte] at hd
              have hneL : tapeAt v j ≠ .leftEnd := fun h => by have := (tapeAt_eq_leftEnd_iff v j).mp h; omega
              have hs : A.succs u v ⟨.gotoOppStart true, ⟨r.val + 1, by simp [u]; omega⟩, j⟩ =
                  [⟨.gotoOppStart true, ⟨r.val + 1, by simp [u]; omega⟩, ⟨j.val - 1, by omega⟩⟩] :=
                afa_succs_singleton _ _ _ (d₁ := .Stay) (d₂ := .L)
                  (by dsimp only [A, phase2EqPermAFA]
                      cases ht : tapeAt v j with | leftEnd => exact absurd ht hneL | _ => rfl)
                  rfl (by simp [Move3.stepPos, show 0 < j.val by omega])
              have ⟨hfr, hiff⟩ := ih ⟨j.val - 1, by omega⟩ (by simp only [↓reduceIte]; omega) trivial
              exact ⟨.step (.of_det rfl hs) hfr, (afa_accepts_det_iff A u v rfl hs).trans hiff⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hd hle; have hsT := hsLtV true
              have hneM := half_tapeAt_ne_start true (encodePerm π₁) (encodePerm π₂)
                (fun _ hx => encodePerm_mem_ne_mid π₁ hx) j (by dsimp only [sP] at hd; omega)
              have hneR : tapeAt v j ≠ .rightEnd := fun h => by
                have := (tapeAt_eq_rightEnd_iff v j).mp h; simp [sP, halfSPos, v] at hd this; omega
              have hs : A.succs u v ⟨.gotoOppStart false, ⟨r.val + 1, by simp [u]; omega⟩, j⟩ =
                  [⟨.gotoOppStart false, ⟨r.val + 1, by simp [u]; omega⟩, ⟨j.val + 1, by omega⟩⟩] :=
                afa_succs_singleton _ _ _ (d₁ := .Stay) (d₂ := .R)
                  (by dsimp only [A, phase2EqPermAFA]; cases ht : tapeAt v j with
                    | leftEnd => rfl | rightEnd => exact absurd ht hneR
                    | sym b => cases b with | mid => exact absurd ht hneM | _ => rfl)
                  rfl (by simp only [Move3.stepPos, show j.val + 1 < v.length + 2 by omega, ↓reduceDIte])
              have ⟨hfr, hiff⟩ := ih ⟨j.val + 1, by omega⟩
                (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              exact ⟨.step (.of_det rfl hs) hfr, (afa_accepts_det_iff A u v rfl hs).trans hiff⟩
    have hgo : ∀ (rem k : ℕ), (pOf side c).val - k = rem → (hk : k ≤ (pOf side c).val) →
        fR ⟨.measureRow side, ⟨k + 1, by simp [u]; omega⟩,
            ⟨sP side + c.val * (n + 1) + 1 + k, by have := hltV side c; omega⟩⟩
           ⟨.pickOppCol (!side), ⟨(pOf side c).val + 1, by simp [u]; omega⟩, ⟨sP (!side), hsLtV (!side)⟩⟩ := by
      intro rem; induction rem with
      | zero =>
          intro k hrem hk; rcases show k = (pOf side c).val by omega with rfl
          have hcb := hbound side c; have hlt := hltV side c
          have hsym1 : tapeAt v ⟨sP side + c.val * (n + 1) + 1 + (pOf side c).val, by omega⟩ = .sym .b1 := by
            rw [hbit side c (pOf side c) (by omega)]; simp
          have hs := afa_succs_singleton A u v (q' := .gotoOppStart side) (d₁ := .Stay) (d₂ := .Stay)
            (c := ⟨.measureRow side, ⟨(pOf side c).val + 1, by simp [u]; omega⟩,
              ⟨sP side + c.val * (n + 1) + 1 + (pOf side c).val, by omega⟩⟩)
            (by simp [A, phase2EqPermAFA, hsym1]) rfl rfl
          have hgt := hgoto (pOf side c) _ ⟨sP side + c.val * (n + 1) + 1 + (pOf side c).val, by omega⟩ rfl
            (by cases side with | true => trivial | false => simp [sP, eP, halfSPos, halfEPos] at hcb ⊢; omega)
          exact ⟨.step (.of_det rfl hs) hgt.1, (afa_accepts_det_iff A u v rfl hs).trans hgt.2⟩
      | succ rem ih =>
          intro k hrem hk; have hlt := hltV side c
          have hsym0 : tapeAt v ⟨sP side + c.val * (n + 1) + 1 + k, by omega⟩ = .sym .b0 := by
            rw [hbit side c ⟨k, by omega⟩ (by omega)]
            simp [show (⟨k, by omega⟩ : Fin n) ≠ pOf side c from
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega]
          have hneR : tapeAt u ⟨k + 1, by simp [u]; omega⟩ ≠ .rightEnd := fun h => by
            have := (tapeAt_eq_rightEnd_iff u _).mp h; simp [u] at this; omega
          have hs : A.succs u v ⟨.measureRow side, ⟨k + 1, by simp [u]; omega⟩,
              ⟨sP side + c.val * (n + 1) + 1 + k, by omega⟩⟩ =
              [⟨.measureRow side, ⟨k + 1 + 1, by simp [u]; omega⟩,
                ⟨sP side + c.val * (n + 1) + 1 + (k + 1), by omega⟩⟩] :=
            afa_succs_singleton _ _ _ (d₁ := .R) (d₂ := .R)
              (by dsimp only [A, phase2EqPermAFA]; rw [hsym0]
                  cases ht : tapeAt u ⟨k + 1, by simp [u]; omega⟩ with | rightEnd => exact absurd ht hneR | _ => rfl)
              (by simp [Move3.stepPos, u, show k + 1 + 1 < n + 2 by omega])
              (by simp only [Move3.stepPos, show sP side + c.val * (n + 1) + 1 + k + 1 < v.length + 2 by omega,
                ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega))
          have ⟨hfr, hiff⟩ := ih (k + 1) (by omega) (by omega)
          exact ⟨.step (.of_det rfl hs) hfr, (afa_accepts_det_iff A u v rfl hs).trans hiff⟩
    simpa only [Nat.add_zero] using hgo (pOf side c).val 0 (Nat.sub_zero _) (Nat.zero_le _)
  -- 4. Existential `pickOppCol` search on half `side`: uniquely forces `d* = (pOf side)⁻¹ r`.
  have hprobe : ∀ (side : Bool) (r : Fin n),
      let dStar := (pOf side).symm r
      fR ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side, hsLtV side⟩⟩
         ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + dStar.val * (n + 1) + 1 + n, hltV side dStar⟩⟩ := by
    intro side r
    have hdown : ∀ (d : Fin n) (k : ℕ), (hk : k ≤ r.val + 1) →
        fR ⟨.probeDown side, ⟨k, by simp [u]; omega⟩,
            ⟨sP side + d.val * (n + 1) + (r.val + 1 - k), by have := hltV side d; omega⟩⟩
           ⟨.probeDown side, ⟨0, by simp [u]⟩,
            ⟨sP side + d.val * (n + 1) + 1 + r.val, by have := hltV side d; omega⟩⟩ := by
      intro d k; induction k with
      | zero =>
          intro _; have hlt := hltV side d
          have hceq : (⟨.probeDown side, ⟨0, by simp [u]⟩,
              ⟨sP side + d.val * (n + 1) + (r.val + 1 - 0), by omega⟩⟩ : Cfg Phase2Q u.length v.length) =
              ⟨.probeDown side, ⟨0, by simp [u]⟩, ⟨sP side + d.val * (n + 1) + 1 + r.val, by omega⟩⟩ := by
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hceq]; exact ⟨.refl _, Iff.rfl⟩
      | succ k ih =>
          intro hk; have hlt := hltV side d
          have hta : tapeAt u ⟨k + 1, by simp [u]; omega⟩ = .sym .a := by
            rw [tapeAt_interior u (by dsimp only; omega) (by dsimp only; simp [u]; omega)]; simp [u]
          have hneR : tapeAt v ⟨sP side + d.val * (n + 1) + (r.val + 1 - (k + 1)), by omega⟩ ≠ .rightEnd := fun h => by
            have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
          have hs : A.succs u v ⟨.probeDown side, ⟨k + 1, by simp [u]; omega⟩,
              ⟨sP side + d.val * (n + 1) + (r.val + 1 - (k + 1)), by omega⟩⟩ =
              [⟨.probeDown side, ⟨k, by simp [u]; omega⟩,
                ⟨sP side + d.val * (n + 1) + (r.val + 1 - k), by omega⟩⟩] :=
            afa_succs_singleton _ _ _ (d₁ := .L) (d₂ := .R)
              (by dsimp only [A, phase2EqPermAFA]; rw [hta]
                  cases ht : tapeAt v ⟨sP side + d.val * (n + 1) + (r.val + 1 - (k + 1)), by omega⟩ with
                  | rightEnd => exact absurd ht hneR | _ => rfl)
              (by simp [Move3.stepPos])
              (by simp only [Move3.stepPos,
                show sP side + d.val * (n + 1) + (r.val + 1 - (k + 1)) + 1 < v.length + 2 by omega,
                ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega))
          have ⟨hfr, hiff⟩ := ih (by omega)
          exact ⟨.step (.of_det rfl hs) hfr, (afa_accepts_det_iff A u v rfl hs).trans hiff⟩
    have hprobe_rej : ∀ (d : Fin n), d ≠ (pOf side).symm r →
        ¬ A.AcceptsFrom u v ⟨.probeDown side, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP side + d.val * (n + 1), by have := hltV side d; omega⟩⟩ := by
      intro d hne; have hlt := hltV side d
      have hdn := (hdown d (r.val + 1) le_rfl).2; simp only [Nat.sub_self, Nat.add_zero] at hdn
      have hsym0 : tapeAt v ⟨sP side + d.val * (n + 1) + 1 + r.val, by omega⟩ = .sym .b0 := by
        rw [hbit side d r (by omega)]; simp [show r ≠ pOf side d from fun h => hne (by rw [h, Equiv.symm_apply_apply])]
      have hnil : A.succs u v ⟨.probeDown side, ⟨0, by simp [u]⟩,
          ⟨sP side + d.val * (n + 1) + 1 + r.val, by omega⟩⟩ = [] := by
        unfold TwoWayTwoTapeAFA.succs; dsimp only [A, phase2EqPermAFA]; rw [tapeAt_zero, hsym0]; rfl
      rw [hdn]; exact afa_not_accepts_empty A u v rfl rfl hnil
    have hskipC : ∀ (d : Fin n),
        fR ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
            ⟨sP side + d.val * (n + 1) + 1, by have := hltV side d; omega⟩⟩
           ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
            ⟨sP side + d.val * (n + 1) + 1 + n, hltV side d⟩⟩ := fun d => by
      simpa only [Nat.add_zero] using hscan (.pickOppCol side) rfl
        (fun _ => ⟨by cases side <;> rfl, by cases side <;> rfl⟩)
        side d ⟨r.val + 1, by simp [u]; omega⟩ n 0 (Nat.sub_zero n) (Nat.zero_le n)
        (by have := hltV side d; omega) (hltV side d)
    have hpick_pair : ∀ (d : Fin n),
        A.succs u v ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP side + d.val * (n + 1), by have := hltV side d; omega⟩⟩ =
        [⟨.probeDown side, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP side + d.val * (n + 1), by have := hltV side d; omega⟩⟩,
         ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP side + d.val * (n + 1) + 1, by have := hltV side d; omega⟩⟩] := by
      intro d; have hlt := hltV side d
      apply afa_succs_pair _ _ _ (d₁ := .Stay) (d₂ := .Stay) (e₁ := .Stay) (e₂ := .R)
      · rcases d with ⟨dv, hdv⟩; cases dv with
        | zero =>
            have hst : tapeAt v ⟨sP side + 0 * (n + 1), by omega⟩ = halfStartSym side := by
              convert half_tapeAt_start side (encodePerm π₁) (encodePerm π₂) using 2; exact Fin.ext (by simp [sP])
            dsimp only [A, phase2EqPermAFA]; rw [hst]; cases side <;> rfl
        | succ d' =>
            dsimp only at hlt
            have hsp : tapeAt v ⟨sP side + (d' + 1) * (n + 1), by omega⟩ = .sym .sep := by
              convert encodePerm_tapeAt_sep hn π₁ π₂ side d' (by omega)
                (by have hcn := hcolNext side d'; dsimp only [sP, v] at hlt hcn; omega) using 2
              exact Fin.ext (hcolNext side d').symm
            dsimp only [A, phase2EqPermAFA]; rw [hsp]; cases side <;> rfl
      · rfl
      · rfl
      · rfl
      · simp only [Move3.stepPos, show sP side + d.val * (n + 1) + 1 < v.length + 2 by omega, ↓reduceDIte]
    have hskip_rej_next : ∀ (remd d : ℕ), n - 1 - d = remd → (hd : d < n) → ((pOf side).symm r).val ≤ d →
        ¬ A.AcceptsFrom u v ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
          ⟨sP side + d * (n + 1) + 1, by have := hltV side ⟨d, hd⟩; dsimp only at this; omega⟩⟩ := by
      intro remd; induction remd with
      | zero =>
          intro d hrem hd _ h2; have hlt := hltV side ⟨d, hd⟩; dsimp only at hlt
          rw [(hskipC ⟨d, hd⟩).2] at h2
          have hsymE : tapeAt v ⟨sP side + d * (n + 1) + 1 + n, by omega⟩ = halfEndSym side := by
            convert half_tapeAt_end side (encodePerm π₁) (encodePerm π₂) using 2
            exact Fin.ext (hcolEnd side d (by omega))
          have hnil : A.succs u v ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
              ⟨sP side + d * (n + 1) + 1 + n, by omega⟩⟩ = [] := by
            unfold TwoWayTwoTapeAFA.succs; dsimp only [A, phase2EqPermAFA]; rw [hsymE]; cases side <;> rfl
          exact afa_not_accepts_empty A u v rfl rfl hnil h2
      | succ remd ih =>
          intro d hrem hd hge h2
          have hlt := hltV side ⟨d, hd⟩; have hlt1 := hltV side ⟨d + 1, by omega⟩; dsimp only at hlt hlt1
          rw [(hskipC ⟨d, hd⟩).2] at h2
          have hceq : (⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
              ⟨sP side + d * (n + 1) + 1 + n, by omega⟩⟩ : Cfg Phase2Q u.length v.length) =
              ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side + (d + 1) * (n + 1), by omega⟩⟩ := by
            congr 1; exact Fin.ext (hcolNext side d)
          rw [hceq, afa_accepts_exist2_iff A u v rfl rfl (hpick_pair ⟨d + 1, by omega⟩)] at h2
          rcases h2 with h1 | h2'
          · exact hprobe_rej ⟨d + 1, by omega⟩
              (fun he => by have := congrArg Fin.val he; dsimp only at this; omega) h1
          · exact ih (d + 1) (by omega) (by omega) (by omega) h2'
    have hloop : ∀ (rem d : ℕ), ((pOf side).symm r).val - d = rem → (hd : d ≤ ((pOf side).symm r).val) →
        fR ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
            ⟨sP side + d * (n + 1), by have := hltV side ⟨d, by omega⟩; dsimp only at this; omega⟩⟩
           ⟨.advanceRight side, ⟨0, by simp [u]⟩,
            ⟨sP side + ((pOf side).symm r).val * (n + 1) + 1 + n, hltV side ((pOf side).symm r)⟩⟩ := by
      intro rem; induction rem with
      | zero =>
          intro d hrem hd; rcases show d = ((pOf side).symm r).val by omega with rfl
          set dStar := (pOf side).symm r; have hlt := hltV side dStar
          have hskip_no := hskip_rej_next (n - 1 - dStar.val) dStar.val rfl dStar.isLt le_rfl
          have hf_pick : ForceStep A u v
              ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side + dStar.val * (n + 1), by omega⟩⟩
              ⟨.probeDown side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side + dStar.val * (n + 1), by omega⟩⟩ := by
            refine ⟨rfl, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
            rw [hpick_pair dStar] at hx
            rcases List.mem_cons.mp hx with rfl | hx2
            · exact Or.inl rfl
            · rw [List.mem_singleton] at hx2; subst hx2; exact Or.inr hskip_no
          have hdn := hdown dStar (r.val + 1) le_rfl; simp only [Nat.sub_self, Nat.add_zero] at hdn
          have hsym1 : tapeAt v ⟨sP side + dStar.val * (n + 1) + 1 + r.val, by omega⟩ = .sym .b1 := by
            rw [hbit side dStar r (by omega)]; simp [dStar]
          have hs1 : A.succs u v ⟨.probeDown side, ⟨0, by simp [u]⟩,
              ⟨sP side + dStar.val * (n + 1) + 1 + r.val, by omega⟩⟩ =
              [⟨.advanceRight side, ⟨0, by simp [u]⟩,
                ⟨sP side + dStar.val * (n + 1) + 1 + (r.val + 1), by omega⟩⟩] :=
            afa_succs_singleton _ _ _ (d₁ := .Stay) (d₂ := .R)
              (by dsimp only [A, phase2EqPermAFA]; rw [tapeAt_zero, hsym1]) rfl
              (by simp only [Move3.stepPos,
                show sP side + dStar.val * (n + 1) + 1 + r.val + 1 < v.length + 2 by omega,
                ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega))
          have ha := hadv side dStar (r.val + 1) (by omega) (by omega) hlt
          refine ⟨.step hf_pick (hdn.1.trans (.step (.of_det rfl hs1) ha.1)), ?_⟩
          rw [afa_accepts_exist2_iff A u v rfl rfl (hpick_pair dStar)]
          exact ⟨fun h => (hdn.2.trans ((afa_accepts_det_iff A u v rfl hs1).trans ha.2)).mp
              (h.elim id (fun h2 => absurd h2 hskip_no)),
            fun h => Or.inl ((hdn.2.trans ((afa_accepts_det_iff A u v rfl hs1).trans ha.2)).mpr h)⟩
      | succ rem ih =>
          intro d hrem hd
          have hdlt : d < n := by have := ((pOf side).symm r).isLt; omega
          have hd1lt : d + 1 < n := by have := ((pOf side).symm r).isLt; omega
          have hlt := hltV side ⟨d, hdlt⟩; have hlt1 := hltV side ⟨d + 1, hd1lt⟩; dsimp only at hlt hlt1
          have hpr_no := hprobe_rej ⟨d, hdlt⟩ (fun he => by have := congrArg Fin.val he; dsimp only at this; omega)
          have hf_pick : ForceStep A u v
              ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side + d * (n + 1), by omega⟩⟩
              ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side + d * (n + 1) + 1, by omega⟩⟩ := by
            refine ⟨rfl, Or.inr ⟨rfl, fun x hx => ?_⟩⟩
            rw [hpick_pair ⟨d, hdlt⟩] at hx
            rcases List.mem_cons.mp hx with rfl | hx2
            · exact Or.inr hpr_no
            · rw [List.mem_singleton] at hx2; exact Or.inl hx2
          have hsk := hskipC ⟨d, hdlt⟩; have hrec := ih (d + 1) (by omega) (by omega)
          have hceq : (⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩,
              ⟨sP side + d * (n + 1) + 1 + n, by omega⟩⟩ : Cfg Phase2Q u.length v.length) =
              ⟨.pickOppCol side, ⟨r.val + 1, by simp [u]; omega⟩, ⟨sP side + (d + 1) * (n + 1), by omega⟩⟩ := by
            congr 1; exact Fin.ext (hcolNext side d)
          rw [hceq] at hsk
          refine ⟨.step hf_pick (hsk.1.trans hrec.1), ?_⟩
          rw [afa_accepts_exist2_iff A u v rfl rfl (hpick_pair ⟨d, hdlt⟩)]
          exact ⟨fun h => (hsk.2.trans hrec.2).mp (h.elim (fun h1 => absurd h1 hpr_no) id),
            fun h => Or.inr ((hsk.2.trans hrec.2).mpr h)⟩
    simpa only [Nat.zero_mul, Nat.add_zero] using
      hloop ((pOf side).symm r).val 0 (Nat.sub_zero _) (Nat.zero_le _)
  -- Assemble all 4 bundled claims.
  refine ⟨hadv, hsep_step, hend_step, fun side c hj hj1 hj' => ?_⟩
  have hlt := hltV side c
  have hne1 : tapeAt u ⟨0, by simp [u]⟩ ≠ .rightEnd := by rw [tapeAt_zero]; intro h; cases h
  have hne2 : tapeAt v ⟨sP side + c.val * (n + 1), hj⟩ ≠ .rightEnd := fun h => by
    have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
  have hpair : A.succs u v ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1), hj⟩⟩ =
      [⟨.measureRow side, ⟨1, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1, by omega⟩⟩,
       ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c.val * (n + 1) + 1, by omega⟩⟩] :=
    afa_succs_pair _ _ _ (d₁ := .R) (d₂ := .R) (e₁ := .Stay) (e₂ := .R)
      (by dsimp only [A, phase2EqPermAFA]
          cases h1t : tapeAt u ⟨0, by simp [u]⟩ <;> cases h2t : tapeAt v ⟨sP side + c.val * (n + 1), hj⟩
          all_goals first | rfl | exact absurd h1t hne1 | exact absurd h2t hne2)
      (by simp [Move3.stepPos, u])
      (by simp only [Move3.stepPos, show sP side + c.val * (n + 1) + 1 < v.length + 2 by omega, ↓reduceDIte])
      rfl (by simp only [Move3.stepPos, show sP side + c.val * (n + 1) + 1 < v.length + 2 by omega, ↓reduceDIte])
  have hm := hmeas_goto side c; have hp := hprobe (!side) (pOf side c)
  refine ⟨⟨_, ⟨rfl, Or.inl ⟨rfl, by rw [hpair]; simp⟩⟩, hm.1.trans hp.1⟩, ?_⟩
  rw [afa_accepts_univ2_iff A u v rfl rfl hpair, hm.2, hp.2]

/-- Exact specification of the repaired `phase2EqPermAFA true` on valid permutation pairs:
accepts `(a^n, encodePerm π₁ $ encodePerm π₂)` iff `π₁ = π₂`. -/
theorem phase2EqPermAFA_accepts_iff {n : ℕ} (hn : 1 ≤ n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    (phase2EqPermAFA true).Accepts (List.replicate n .a)
      (encodePerm π₁ ++ [PermSym.mid] ++ encodePerm π₂) ↔ π₁ = π₂ := by
  have ⟨hadv, hsep, hend, hchoose⟩ := phase2_macro_steps true hn π₁ π₂
  set u := List.replicate n PermSym.a
  set v := encodePerm π₁ ++ [PermSym.mid] ++ encodePerm π₂
  set A := phase2EqPermAFA true
  set sP := fun side => halfSPos side (encodePerm π₁)
  have hbound : ∀ (side : Bool) (c : Fin n), sP side + c.val * (n + 1) + 1 + n < v.length + 2 := fun side c => by
    have := encodePerm_col_bound hn π₁ π₂ side c
    have := halfEPos_le side (encodePerm π₁) (encodePerm π₂)
    dsimp only [sP, v] at *; omega
  have hacc_init : A.Accepts u v ↔
      A.AcceptsFrom u v ⟨.advanceRight false, ⟨0, by simp [u]⟩,
        ⟨sP false + 0 * (n + 1) + 1 + n, hbound false ⟨0, by omega⟩⟩⟩ := by
    have h0 : A.Accepts u v ↔ A.AcceptsFrom u v ⟨.init, ⟨0, by simp [u]⟩, ⟨0, by omega⟩⟩ :=
      ⟨fun ⟨q, hq, hr⟩ => by have hqi : q = .init := (by simpa [A, phase2EqPermAFA] using hq); subst hqi; exact hr,
       fun hr => ⟨.init, rfl, hr⟩⟩
    have hs0 : A.succs u v ⟨.init, ⟨0, by simp [u]⟩, ⟨0, by omega⟩⟩ =
        [⟨.advanceRight false, ⟨0, by simp [u]⟩, ⟨1, by omega⟩⟩] :=
      afa_succs_singleton A u v (d₁ := .Stay) (d₂ := .R)
        (by dsimp only [A, phase2EqPermAFA]; rw [tapeAt_zero]) rfl (by simp [Move3.stepPos])
    rw [h0, afa_accepts_det_iff A u v rfl hs0]
    simpa only [sP, halfSPos, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_zero] using
      (hadv false ⟨0, by omega⟩ 0 (Nat.zero_le n) (by simp [sP, halfSPos]) (hbound false ⟨0, by omega⟩)).2
  rw [hacc_init]
  constructor
  · intro hacc; by_contra hne
    have hfne : π₁.trans π₂.symm ≠ Equiv.refl (Fin n) := fun h => hne <| Equiv.ext fun x => by
      simpa using congrArg (fun e : Equiv.Perm (Fin n) => π₂ (e x)) h
    obtain ⟨a, b, hab, hfb⟩ := perm_exists_inversion hfne
    have hn2 : 2 ≤ n := by have := b.isLt; omega
    have hskip_to : ∀ (side : Bool) (d : ℕ) (c₁ c₂ : Fin n), c₂.val - c₁.val = d → c₁.val ≤ c₂.val →
        ForceReach A u v
          ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + c₁.val * (n + 1), by have := hbound side c₁; omega⟩⟩
          ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + c₂.val * (n + 1), by have := hbound side c₂; omega⟩⟩ := by
      intro side d; induction d with
      | zero => intro c₁ c₂ hd hle; have : c₁ = c₂ := Fin.ext (by omega); subst this; exact .refl _
      | succ d ih =>
          intro c₁ c₂ hd hle; have hc1_lt : c₁.val + 1 < n := by have := c₂.isLt; omega
          have hcb := hbound side c₁; have hcb1 := hbound side ⟨c₁.val + 1, hc1_lt⟩; dsimp only at hcb1
          have hstepR : ForceStep A u v
              ⟨.chooseNextCol side, ⟨0, by simp [u]⟩, ⟨sP side + c₁.val * (n + 1), by omega⟩⟩
              ⟨.advanceRight side, ⟨0, by simp [u]⟩, ⟨sP side + c₁.val * (n + 1) + 1, by omega⟩⟩ := by
            have hne1 : tapeAt u ⟨0, by simp [u]⟩ ≠ .rightEnd := by rw [tapeAt_zero]; intro h; cases h
            have hne2 : tapeAt v ⟨sP side + c₁.val * (n + 1), by omega⟩ ≠ .rightEnd := fun h => by
              have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
            refine ⟨rfl, Or.inl ⟨rfl, (A.mem_succs_iff u v _ _).mpr ⟨.Stay, .R, ?_, rfl, ?_⟩⟩⟩
            · dsimp only [A, phase2EqPermAFA]
              cases h1t : tapeAt u ⟨0, by simp [u]⟩ <;> cases h2t : tapeAt v ⟨sP side + c₁.val * (n + 1), by omega⟩
              all_goals first | exact absurd h1t hne1 | exact absurd h2t hne2 | simp
            · simp only [Move3.stepPos, show sP side + c₁.val * (n + 1) + 1 < v.length + 2 by omega, ↓reduceDIte]
          have ha := (hadv side c₁ 0 (Nat.zero_le n) (by omega) hcb).1; simp only [Nat.add_zero] at ha
          have hs := (hsep side c₁ hc1_lt hcb (by omega)).1
          exact .step hstepR (ha.trans (.step hs
            (ih ⟨c₁.val + 1, hc1_lt⟩ c₂ (by dsimp only; omega) (by dsimp only; omega))))
    have hreach_b : ForceReach A u v
        ⟨.advanceRight false, ⟨0, by simp [u]⟩, ⟨sP false + 0 * (n + 1) + 1 + n, hbound false ⟨0, by omega⟩⟩⟩
        ⟨.chooseNextCol false, ⟨0, by simp [u]⟩, ⟨sP false + b.val * (n + 1), by have := hbound false b; omega⟩⟩ :=
      .step (hsep false ⟨0, by omega⟩ (by dsimp only; omega) (hbound false ⟨0, by omega⟩)
          (by have := hbound false ⟨1, by omega⟩; dsimp only at this ⊢; omega)).1
        (hskip_to false (b.val - 1) ⟨1, by omega⟩ b rfl (by dsimp only; omega))
    set d₂ := π₂.symm (π₁ b); set d₁ := π₂.symm (π₁ a)
    have hd2_lt_d1 : d₂.val < d₁.val := by simpa [d₂, d₁, Equiv.trans_apply] using hfb
    have hbb := hbound false b; have hbd1 := hbound true d₁; have hbd2 := hbound true d₂; have hba := hbound false a
    have ⟨cMid, hf1, hr1⟩ := (hchoose false b (by omega) (by omega) hbd2).1
    have hsep1 := (hsep true d₂ (by have := d₁.isLt; omega) hbd2
      (by have := hbound true ⟨d₂.val + 1, by have := d₁.isLt; omega⟩; dsimp only at this; omega)).1
    have hsk1 := hskip_to true (d₁.val - (d₂.val + 1)) ⟨d₂.val + 1, by have := d₁.isLt; omega⟩ d₁
      rfl (by dsimp only; omega)
    have ha_eq : π₁.symm (π₂ d₁) = a := by simp [d₁]
    have ⟨_, hf2, hr2⟩ := (hchoose true d₁ (by omega) (by omega)
      (by simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha_eq]; exact hba)).1
    have hsep2 := (hsep false a (by have := b.isLt; omega) hba
      (by have := hbound false ⟨a.val + 1, by have := b.isLt; omega⟩; dsimp only at this; omega)).1
    have hsk2 := hskip_to false (b.val - (a.val + 1)) ⟨a.val + 1, by have := b.isLt; omega⟩ b
      rfl (by dsimp only; omega)
    have hhr2 : ForceReach A u v
        ⟨.chooseNextCol true, ⟨0, by simp [u]⟩, ⟨sP true + d₁.val * (n + 1), by omega⟩⟩
        ⟨.advanceRight false, ⟨0, by simp [u]⟩, ⟨sP false + a.val * (n + 1) + 1 + n, hba⟩⟩ := by
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha_eq] using (.step hf2 hr2 : ForceReach A u v _ _)
    exact not_acceptsFrom_of_force_cycle
      ⟨cMid, hf1, hr1.trans (.step hsep1 (hsk1.trans (hhr2.trans (.step hsep2 hsk2))))⟩
      (forceReach_preserves_accepts hreach_b hacc)
  · rintro rfl
    have hwin : ∀ (rem : ℕ) (side : Bool) (c : Fin n), n - c.val = rem →
        A.AcceptsFrom u v ⟨.chooseNextCol side, ⟨0, by simp [u]⟩,
          ⟨sP side + c.val * (n + 1), by have := hbound side c; omega⟩⟩ := by
      intro rem; induction rem with
      | zero => intro side c hrem; have := c.isLt; omega
      | succ rem ih =>
          intro side c hrem; have hcb := hbound side c
          have hid : (if !side then π₁ else π₁).symm ((if side then π₁ else π₁) c) = c := by cases side <;> simp
          rw [(hchoose side c (by omega) (by omega) (by dsimp only; rw [hid]; exact hbound (!side) c)).2]
          have hadv_self := (hadv side c 0 (Nat.zero_le n) (by omega) hcb).2
          simp only [Nat.add_zero] at hadv_self; rw [hadv_self]
          by_cases hlast : c.val + 1 = n
          · exact ⟨by simpa only [hid] using (hend (!side) c hlast (hbound (!side) c)).mpr (by simp),
              (hend side c hlast hcb).mpr (by simp)⟩
          · have hcn : c.val + 1 < n := by omega
            have hcb1 := hbound side ⟨c.val + 1, hcn⟩; have hcb2 := hbound (!side) ⟨c.val + 1, hcn⟩
            dsimp only at hcb1 hcb2
            exact ⟨by simpa only [hid] using ((hsep (!side) c hcn (hbound (!side) c) (by omega)).2.mpr
                (ih (!side) ⟨c.val + 1, hcn⟩ (by dsimp only; omega))),
              (hsep side c hcn hcb (by omega)).2.mpr (ih side ⟨c.val + 1, hcn⟩ (by dsimp only; omega))⟩
    by_cases hn1 : n = 1
    · exact (hend false ⟨0, by omega⟩ (by dsimp only; omega) (hbound false ⟨0, by omega⟩)).mpr (by simp)
    · exact (hsep false ⟨0, by omega⟩ (by dsimp only; omega) (hbound false ⟨0, by omega⟩)
        (by have := hbound false ⟨1, by omega⟩; dsimp only at this ⊢; omega)).2.mpr
        (hwin (n - 1) false ⟨1, by omega⟩ rfl)

/-- Formal `[CES17-E1]` negative-control receipt: omitting right-side `⊣` acceptance (`acceptRightEnd = false`)
causes `phase2EqPermAFA false` to reject the valid `n = 2` identity pair `(a^2, 10 # 01 $ 10 # 01)`,
whereas the repaired `phase2EqPermAFA true` accepts it. -/
theorem erratum_E1_missing_rightEnd_rejects_id2 :
    (phase2EqPermAFA true).Accepts (List.replicate 2 .a)
      (encodePerm (Equiv.refl (Fin 2)) ++ [PermSym.mid] ++ encodePerm (Equiv.refl (Fin 2))) ∧
    ¬ (phase2EqPermAFA false).Accepts (List.replicate 2 .a)
      (encodePerm (Equiv.refl (Fin 2)) ++ [PermSym.mid] ++ encodePerm (Equiv.refl (Fin 2))) := by
  refine ⟨(phase2EqPermAFA_accepts_iff (by decide) _ _).mpr rfl, fun hacc => ?_⟩
  have ⟨hadv, hsep, hend, hchoose⟩ := phase2_macro_steps false (by decide) (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))
  set u := List.replicate 2 PermSym.a
  set v := encodePerm (Equiv.refl (Fin 2)) ++ [PermSym.mid] ++ encodePerm (Equiv.refl (Fin 2))
  set A := phase2EqPermAFA false
  obtain ⟨q, hq, hr⟩ := hacc
  have hq0 : q = .init := by simpa [A, phase2EqPermAFA] using hq
  subst hq0
  have hs0 : A.succs u v ⟨.init, ⟨0, by simp [u]⟩, ⟨0, by simp [v]⟩⟩ =
      [⟨.advanceRight false, ⟨0, by simp [u]⟩, ⟨1, by simp [v]⟩⟩] :=
    afa_succs_singleton A u v (d₁ := .Stay) (d₂ := .R)
      (by dsimp only [A, phase2EqPermAFA]; rw [tapeAt_zero]) rfl (by simp [Move3.stepPos])
  have hr1 := (afa_accepts_det_iff A u v rfl hs0).mp hr
  have hr2 := forceReach_preserves_accepts (hadv false ⟨0, by decide⟩ 0 (Nat.zero_le 2) (by decide) (by decide)).1 hr1
  have hr3 := forceStep_preserves_accepts (hsep false ⟨0, by decide⟩ (by decide) (by decide) (by decide)).1 hr2
  have ⟨_, hf, hfr⟩ := (hchoose false ⟨1, by decide⟩ (by decide) (by decide) (by decide)).1
  have hr4 := forceReach_preserves_accepts (.step hf hfr) hr3
  have hbad := (hend true ⟨1, by decide⟩ rfl (by decide)).mp hr4
  cases hbad

/-- Complete explicit computable `2A2TA` recognizing `permRel` (balanced depth-3 intersection tree
with concrete singleton initial-state lists so `attractorBool` reduces by kernel `decide`). -/
def permAFA :=
  let aL1 := interAFA formatSplitDFA.toAFA (halfColsCheckDFA false).toAFA [.init] [.seekStart]
  let aL2 := interAFA (halfColsCheckDFA true).toAFA (halfSepCountDFA false).toAFA [.seekStart] [.seek]
  let aR1 := interAFA (halfSepCountDFA true).toAFA (halfRowsSurjAFA false) [.seek] [.seekStart]
  let aR2 := interAFA (halfRowsSurjAFA true) (phase2EqPermAFA true) [.seekStart] [.init]
  let aL := interAFA aL1 aL2 [.root] [.root]
  let aR := interAFA aR1 aR2 [.root] [.root]
  unionAFA permZeroCaseDFA.toAFA (interAFA aL aR [.root] [.root])

/-- Exact correctness of `permAFA`: `permAFA.Accepts u v ↔ permRel u v`. -/
theorem permAFA_accepts_iff (u v : List PermSym) : permAFA.Accepts u v ↔ permRel u v := by
  unfold permAFA; dsimp only
  have hdfa : ∀ {Q : Type} [DecidableEq Q] (D : TwoWayTwoTapeDFA Q PermSym) (q₀ : Q),
      q₀ = D.start → ∀ q, q ∈ [q₀] ↔ D.toAFA.init q = true :=
    fun D q₀ hq q => by subst hq; simp [TwoWayTwoTapeDFA.toAFA, TwoWayTwoTapeNFA.toAFA, TwoWayTwoTapeDFA.toNFA]
  have hroot : ∀ {Q₁ Q₂ : Type} (A : TwoWayTwoTapeAFA Q₁ PermSym) (B : TwoWayTwoTapeAFA Q₂ PermSym)
      (l₁ : List Q₁) (l₂ : List Q₂) (q : InterAFAState Q₁ Q₂),
      q ∈ [InterAFAState.root] ↔ (interAFA A B l₁ l₂).init q = true :=
    fun _ _ _ _ q => by cases q <;> simp [interAFA]
  rw [unionAFA_accepts_iff,
    interAFA_accepts_iff _ _ _ _ (hroot _ _ _ _) (hroot _ _ _ _),
    interAFA_accepts_iff _ _ _ _ (hroot _ _ _ _) (hroot _ _ _ _),
    interAFA_accepts_iff _ _ _ _ (hdfa formatSplitDFA .init rfl) (hdfa (halfColsCheckDFA false) .seekStart rfl),
    interAFA_accepts_iff _ _ _ _ (hdfa (halfColsCheckDFA true) .seekStart rfl) (hdfa (halfSepCountDFA false) .seek rfl),
    interAFA_accepts_iff _ _ _ _ (hroot _ _ _ _) (hroot _ _ _ _),
    interAFA_accepts_iff _ _ _ _ (hdfa (halfSepCountDFA true) .seek rfl)
      (fun q => by cases q <;> simp [halfRowsSurjAFA]),
    interAFA_accepts_iff _ _ _ _ (fun q => by cases q <;> simp [halfRowsSurjAFA])
      (fun q => by cases q <;> simp [phase2EqPermAFA]),
    ← TwoWayTwoTapeDFA.accepts_iff_toAFA, ← TwoWayTwoTapeDFA.accepts_iff_toAFA,
    ← TwoWayTwoTapeDFA.accepts_iff_toAFA, ← TwoWayTwoTapeDFA.accepts_iff_toAFA,
    ← TwoWayTwoTapeDFA.accepts_iff_toAFA, ← TwoWayTwoTapeDFA.accepts_iff_toAFA,
    permZeroCaseDFA_accepts_iff, formatSplitDFA_accepts_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨⟨⟨⟨⟨hu1, hurep⟩, σ₁, σ₂, rfl, h1, h2⟩, hc1⟩, ⟨hc2, hs1⟩⟩, ⟨⟨hs2, hr1⟩, ⟨hr2, hp2⟩⟩⟩)
    · exact ⟨0, Equiv.refl (Fin 0), rfl, rfl⟩
    · rw [hurep] at hc1 hc2 hs1 hs2 hr1 hr2 hp2
      have hvc1 : ValidColsHalf u.length σ₁ := (validColsHalf_iff_blocks_and_count false hu1 σ₁ σ₂ h1 h2).mp ⟨hc1, hs1⟩
      have hvc2 : ValidColsHalf u.length σ₂ := (validColsHalf_iff_blocks_and_count true hu1 σ₁ σ₂ h1 h2).mp ⟨hc2, hs2⟩
      obtain ⟨π₁, hπ1⟩ := (validPerm_iff_cols_and_rows false hu1 σ₁ σ₂ h1).mp ⟨hvc1, hr1⟩
      obtain ⟨π₂, hπ2⟩ := (validPerm_iff_cols_and_rows true hu1 σ₁ σ₂ h1).mp ⟨hvc2, hr2⟩
      simp only [halfWord, Bool.false_eq_true, ↓reduceIte] at hπ1 hπ2
      rw [hπ1, hπ2] at hp2
      have heq := (phase2EqPermAFA_accepts_iff hu1 π₁ π₂).mp hp2
      subst heq; exact ⟨u.length, π₁, hurep, by rw [hπ1, hπ2]⟩
  · rintro ⟨n, π, rfl, rfl⟩
    cases n with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ m =>
        right
        have hpos : 1 ≤ m + 1 := Nat.succ_pos m
        have hmem : ∀ x ∈ encodePerm π, x = .b0 ∨ x = .b1 ∨ x = .sep := fun _ hx => encodePerm_mem_ne_mid π hx
        have hp1 := (validPerm_iff_cols_and_rows false hpos (encodePerm π) (encodePerm π) hmem).mpr ⟨π, rfl⟩
        have hp2 := (validPerm_iff_cols_and_rows true hpos (encodePerm π) (encodePerm π) hmem).mpr ⟨π, rfl⟩
        have hbc1 := (validColsHalf_iff_blocks_and_count false hpos _ _ hmem hmem).mpr hp1.1
        have hbc2 := (validColsHalf_iff_blocks_and_count true hpos _ _ hmem hmem).mpr hp2.1
        exact ⟨⟨⟨⟨⟨by simp, by simp⟩, encodePerm π, encodePerm π, rfl, hmem, hmem⟩, hbc1.1⟩, ⟨hbc2.1, hbc1.2⟩⟩,
          ⟨⟨hbc2.2, hp1.2⟩, ⟨hp2.2, (phase2EqPermAFA_accepts_iff hpos π π).mpr rfl⟩⟩⟩

/-- **`Lemma 2` (Carton–Exibard–Serre 2017, Section 4):** The permutation-matrix relation `permRel`
is recognized by an alternating two-way two-tape automaton (`permRel ∈ 2A2TA`). -/
theorem lemma2_permRel_in_2A2TA : In2A2TA permRel :=
  ⟨_, inferInstance, Classical.decEq _, permAFA, permAFA_accepts_iff⟩

/-! ### 2.4 Two-Bit Block Alphabet Lifting (`|Σ| ≥ 2`) -/

/-- Decodes two indicator bits `(hi == z₁, lo == z₁)` back into `{b0, b1, sep, mid}`. -/
def decode2Sym (hi lo : Bool) : PermSym :=
  match hi, lo with
  | false, false => .b0
  | false, true => .b1
  | true, false => .sep
  | true, true => .mid

private theorem encPermSym_decode2Sym {α : Type} [DecidableEq α] {z₀ z₁ : α} (hne : z₀ ≠ z₁)
    {x y : α} (hx : x = z₀ ∨ x = z₁) (hy : y = z₀ ∨ y = z₁) :
    encPermSym z₀ z₁ (decode2Sym (x == z₁) (y == z₁)) = [x, y] := by
  have hb : (z₀ == z₁) = false := beq_false_of_ne hne
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [decode2Sym, encPermSym, hb]

private theorem decode2Sym_encPermSym {α : Type} [DecidableEq α] {z₀ z₁ : α} (hne : z₀ ≠ z₁)
    {s : PermSym} (hsa : s ≠ .a) :
    ∃ hi lo, encPermSym z₀ z₁ s = [hi, lo] ∧ decode2Sym (hi == z₁) (lo == z₁) = s := by
  have hb : (z₀ == z₁) = false := beq_false_of_ne hne
  cases s with
  | a => exact absurd rfl hsa
  | b0 | b1 | sep | mid => exact ⟨_, _, rfl, by simp [decode2Sym, hb]⟩

/-- Control states for the 5-state `2D2TA` checking `u ∈ {z₀}^*` and `v ∈ {z₀, z₁}^{2k}`. -/
inductive Check2Q where
  -- Initial state at `(0, 0)`.
  | init
  -- Scanning tape 1 verifying all symbols equal `z₀`.
  | scanU
  -- Reading high bit of a 2-bit block on tape 2 (or `⊣` to accept).
  | readHi
  -- Reading low bit of a 2-bit block on tape 2.
  | readLo
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Check2Q` (cardinality `5`). -/
instance instFintypeCheck2Q : Fintype Check2Q :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun i => match i.val with | 0 => .init | 1 => .scanU | 2 => .readHi | 3 => .readLo | _ => .acc,
     fun s => match s with
        | .init => ⟨0, by decide⟩ | .scanU => ⟨1, by decide⟩ | .readHi => ⟨2, by decide⟩
        | .readLo => ⟨3, by decide⟩ | .acc => ⟨4, by decide⟩,
     fun i => by rcases i with ⟨v, hv⟩; rcases v with _ | _ | _ | _ | _ | k <;> first | rfl | omega,
     fun s => by cases s <;> rfl⟩

/-- Deterministic `2D2TA` checking `u = z₀^*` and `v = encPermWord z₀ z₁ v₀` (`v₀ ∈ {0,1,#,$}^*`). -/
def check2BitFormatDFA {α : Type} [DecidableEq α] (z₀ z₁ : α) : TwoWayTwoTapeDFA Check2Q α where
  start := .init
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .init => match a₁, a₂ with
        | .leftEnd, .leftEnd => some (.scanU, .R, .R)
        | _, _ => none
    | .scanU => match a₁ with
        | .sym x => if x == z₀ then some (.scanU, .R, .Stay) else none
        | .rightEnd => some (.readHi, .Stay, .Stay)
        | .leftEnd => none
    | .readHi => match a₂ with
        | .sym x => if x == z₀ || x == z₁ then some (.readLo, .Stay, .R) else none
        | .rightEnd => some (.acc, .Stay, .Stay)
        | .leftEnd => none
    | .readLo => match a₂ with
        | .sym x => if x == z₀ || x == z₁ then some (.readHi, .Stay, .R) else none
        | _ => none
    | .acc => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | init => cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
    | scanU => cases a₁ with
      | leftEnd => simp at h
      | rightEnd => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
      | sym _ =>
          dsimp only at h; split at h
          · simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor]
          · cases h
    | readHi => cases a₂ with
      | leftEnd => simp at h
      | rightEnd => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
      | sym _ =>
          dsimp only at h; split at h
          · simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
          · cases h
    | readLo => cases a₂ with
      | sym _ =>
          dsimp only at h; split at h
          · simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
          · cases h
      | _ => simp at h
    | acc => simp at h

/-- Exact specification of `check2BitFormatDFA`. -/
theorem check2BitFormatDFA_accepts_iff {α : Type} [DecidableEq α] {z₀ z₁ : α} (hne : z₀ ≠ z₁)
    (u v : List α) :
    (check2BitFormatDFA z₀ z₁).Accepts u v ↔
      u = List.replicate u.length z₀ ∧
        ∃ v₀ : List PermSym, (∀ s ∈ v₀, s ≠ .a) ∧ v = encPermWord z₀ z₁ v₀ := by
  let D := check2BitFormatDFA z₀ z₁
  let acc (c : Cfg Check2Q u.length v.length) : Prop := ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have henc_iff : ∀ w : List α, (∃ v₀ : List PermSym, (∀ s ∈ v₀, s ≠ .a) ∧ w = encPermWord z₀ z₁ v₀) ↔
      w.length % 2 = 0 ∧ ∀ x ∈ w, x = z₀ ∨ x = z₁ := fun w => by
    have aux : ∀ n (l : List α), l.length = n →
        ((∃ v₀ : List PermSym, (∀ s ∈ v₀, s ≠ .a) ∧ l = encPermWord z₀ z₁ v₀) ↔
          l.length % 2 = 0 ∧ ∀ x ∈ l, x = z₀ ∨ x = z₁) := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro l hl; rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
          · exact ⟨fun _ => ⟨rfl, fun _ h => by cases h⟩, fun _ => ⟨[], (fun _ h => by cases h), rfl⟩⟩
          · exact ⟨fun ⟨_, _, hv⟩ => by have := congrArg List.length hv; simp [encPermWord_length] at this; omega,
              fun ⟨hmod, _⟩ => by simp at hmod⟩
          · constructor
            · rintro ⟨v₀, hva, hv⟩; rcases v₀ with _ | ⟨s, rs⟩
              · simp [encPermWord] at hv
              · obtain ⟨hi, lo, hsym, _⟩ := decode2Sym_encPermSym hne (hva s (List.mem_cons_self ..))
                have hxy : (x = z₀ ∨ x = z₁) ∧ (y = z₀ ∨ y = z₁) := by
                  simp only [encPermWord, List.flatMap_cons] at hv
                  cases s with
                  | a => exact absurd rfl (hva _ (List.mem_cons_self ..))
                  | b0 | b1 | sep | mid =>
                      simp only [encPermSym, List.cons_append, List.nil_append, List.cons.injEq] at hv
                      simp [hv.1, hv.2.1]
                simp only [encPermWord, List.flatMap_cons, hsym, List.cons_append, List.nil_append,
                  List.cons.injEq] at hv
                have ⟨hm, ha⟩ := (ih rest.length (by simp at hl; omega) rest rfl).mp
                  ⟨rs, fun t ht => hva t (List.mem_cons_of_mem _ ht), hv.2.2⟩
                refine ⟨by simp; omega, fun z hz => ?_⟩
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hxy.1
                · exact (List.mem_cons.mp hz').elim (fun h => h ▸ hxy.2) (ha z)
            · rintro ⟨hmod, hall⟩
              have hx := hall x (List.mem_cons_self ..)
              have hy := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have ⟨rs, hrs, hrest⟩ := (ih rest.length (by simp at hl; omega) rest rfl).mpr
                ⟨by simp at hmod; omega, fun z hz => hall z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))⟩
              refine ⟨decode2Sym (x == z₁) (y == z₁) :: rs, fun s hs => (List.mem_cons.mp hs).elim
                (fun h => by subst h; cases (x == z₁) <;> cases (y == z₁) <;> decide) (hrs s), ?_⟩
              rw [hrest]; simp only [encPermWord, List.flatMap_cons, encPermSym_decode2Sym hne hx hy]; rfl
    exact aux w.length w rfl
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  have hV : ∀ (i : Fin (u.length + 2)) (rem j : ℕ) (isLo : Bool), v.length + 1 - j = rem → 1 ≤ j →
      (hj : j ≤ v.length + 1) →
      (acc ⟨if isLo then .readLo else .readHi, i, ⟨j, by omega⟩⟩ ↔
        (v.length - (j - 1)) % 2 = (if isLo then 1 else 0) ∧
          ∀ k, j - 1 ≤ k → (hk : k < v.length) → v[k]'hk = z₀ ∨ v[k]'hk = z₁) := by
    intro i rem; induction rem with
    | zero =>
        intro j isLo hrem hj1 hj2
        have ht : tapeAt v ⟨j, by omega⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; omega)
        cases isLo with
        | false =>
            have hs : D.stepCfg u v ⟨.readHi, i, ⟨j, by omega⟩⟩ = some ⟨.acc, i, ⟨j, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, check2BitFormatDFA, ht], rfl, rfl⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hst _ _ rfl hs]; exact ⟨fun _ => ⟨by omega, fun k _ hk => by omega⟩, fun _ => ⟨0, _, rfl, rfl⟩⟩
        | true =>
            have hn : D.stepCfg u v ⟨.readLo, i, ⟨j, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, check2BitFormatDFA, ht])
            simp only [↓reduceIte]
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn), fun ⟨hmod, _⟩ => by omega⟩
    | succ rem ih =>
        intro j isLo hrem hj1 hj2
        have ht : tapeAt v ⟨j, by omega⟩ = .sym (v[j - 1]'(by omega)) :=
          tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)
        have hna : D.accept (if isLo then .readLo else .readHi) = false := by cases isLo <;> rfl
        by_cases hx : v[j - 1]'(by omega) = z₀ ∨ v[j - 1]'(by omega) = z₁
        · have hb : (v[j - 1]'(by omega) == z₀ || v[j - 1]'(by omega) == z₁) = true := by
            rcases hx with h | h <;> simp [h]
          have hs : D.stepCfg u v ⟨if isLo then .readLo else .readHi, i, ⟨j, by omega⟩⟩ =
              some ⟨if !isLo then .readLo else .readHi, i, ⟨j + 1, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
              by cases isLo <;> (dsimp only [D, check2BitFormatDFA]; rw [ht]; simp [hb]), rfl,
              by simp only [Move3.stepPos, show j + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
          rw [hst _ _ hna hs, ih (j + 1) (!isLo) (by omega) (by omega) (by omega)]
          exact ⟨fun ⟨hmod, hall⟩ => ⟨by cases isLo <;> simp at hmod ⊢ <;> omega,
              fun k hk1 hk2 => if he : k = j - 1 then he ▸ hx else hall k (by omega) hk2⟩,
            fun ⟨hmod, hall⟩ => ⟨by cases isLo <;> simp at hmod ⊢ <;> omega, fun k hk1 hk2 => hall k (by omega) hk2⟩⟩
        · have hb : (v[j - 1]'(by omega) == z₀ || v[j - 1]'(by omega) == z₁) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
          have hn : D.stepCfg u v ⟨if isLo then .readLo else .readHi, i, ⟨j, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr
              (by cases isLo <;> (dsimp only [D, check2BitFormatDFA]; rw [ht]; simp [hb]))
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v hna hn),
            fun ⟨_, hall⟩ => absurd (hall (j - 1) le_rfl (by omega)) hx⟩
  have hU : ∀ (rem i : ℕ), u.length + 1 - i = rem → 1 ≤ i → (hi : i ≤ u.length + 1) →
      (acc ⟨.scanU, ⟨i, by omega⟩, ⟨1, by omega⟩⟩ ↔
        (∀ k, i - 1 ≤ k → (hk : k < u.length) → u[k]'hk = z₀) ∧
          v.length % 2 = 0 ∧ ∀ x ∈ v, x = z₀ ∨ x = z₁) := by
    intro rem; induction rem with
    | zero =>
        intro i hrem hi1 hi2
        have ht : tapeAt u ⟨i, by omega⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff u _).mpr (by dsimp only; omega)
        have hs : D.stepCfg u v ⟨.scanU, ⟨i, by omega⟩, ⟨1, by omega⟩⟩ = some ⟨.readHi, ⟨i, by omega⟩, ⟨1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, check2BitFormatDFA, ht], rfl, rfl⟩
        have hV0 := hV ⟨i, by omega⟩ v.length 1 false (by omega) le_rfl (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.sub_zero, Nat.zero_le, true_imp_iff] at hV0
        rw [hst _ _ rfl hs, hV0]
        exact ⟨fun ⟨hm, ha⟩ => ⟨fun k _ hk => by omega, hm, fun x hx => by
            rw [List.mem_iff_getElem] at hx; obtain ⟨k, hk, rfl⟩ := hx; exact ha k hk⟩,
          fun ⟨_, hm, ha⟩ => ⟨hm, fun k hk => ha _ (List.getElem_mem hk)⟩⟩
    | succ rem ih =>
        intro i hrem hi1 hi2
        have ht : tapeAt u ⟨i, by omega⟩ = .sym (u[i - 1]'(by omega)) :=
          tapeAt_interior u (by dsimp only; omega) (by dsimp only; omega)
        by_cases hx : u[i - 1]'(by omega) = z₀
        · have hs : D.stepCfg u v ⟨.scanU, ⟨i, by omega⟩, ⟨1, by omega⟩⟩ =
              some ⟨.scanU, ⟨i + 1, by omega⟩, ⟨1, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .Stay,
              by dsimp only [D, check2BitFormatDFA]; rw [ht]; simp [hx],
              by simp only [Move3.stepPos, show i + 1 < u.length + 2 by omega, ↓reduceDIte], rfl⟩
          rw [hst _ _ rfl hs, ih (i + 1) (by omega) (by omega) (by omega)]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun k hk1 hk2 => if he : k = i - 1 then he ▸ hx else h1 k (by omega) hk2, h2⟩,
            fun ⟨h1, h2⟩ => ⟨fun k hk1 hk2 => h1 k (by omega) hk2, h2⟩⟩
        · have hn : D.stepCfg u v ⟨.scanU, ⟨i, by omega⟩, ⟨1, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr
              (by dsimp only [D, check2BitFormatDFA]; rw [ht]; simp [beq_false_of_ne hx])
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
            fun ⟨h1, _⟩ => absurd (h1 (i - 1) le_rfl (by omega)) hx⟩
  have hs0 : D.stepCfg u v (initCfg u.length v.length .init) = some ⟨.scanU, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ :=
    (D.stepCfg_eq_some_iff u v _ _).mpr
      ⟨.R, .R, rfl, by simp [initCfg, Move3.stepPos], by simp [initCfg, Move3.stepPos]⟩
  change acc (initCfg u.length v.length .init) ↔ _
  rw [hst _ _ rfl hs0, hU u.length 1 (by omega) le_rfl (by omega), henc_iff v]
  simp only [Nat.sub_self, Nat.zero_le, true_imp_iff]
  exact ⟨fun ⟨hu, hv⟩ => ⟨List.ext_getElem (by simp) fun k hk _ => by simp [hu k hk], hv⟩,
    fun ⟨hu, hv⟩ => ⟨fun k hk => by rw [List.getElem_of_eq hu]; simp, hv⟩⟩

/-- State space for simulating any `2A2TA` `A` over `PermSym` on 2-bit encoded inputs over `α`. -/
inductive Decode2Q (Q : Type) where
  -- At virtual position `j₀` (physical position `0`, `2*j₀ - 1`, or `2*m + 1`).
  | atPos (q : Q)
  -- Just read high bit `hi` at `2*j₀ - 1`; now reading low bit at `2*j₀` and simulating `A.step q`.
  | readLo (q : Q) (hi : Bool)
  -- Moving left 1 of 2 steps after a virtual `.L` from an interior 2-bit block.
  | back1 (q : Q)
  -- Final left step: stay at `⊢` (`0`) or step left once more onto the high bit of the previous block.
  | back2 (q : Q)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Decode2Q Q`. -/
instance instFintypeDecode2Q (Q : Type) [Fintype Q] : Fintype (Decode2Q Q) :=
  Fintype.ofEquiv (Q ⊕ (Q × Bool) ⊕ Q ⊕ Q)
    ⟨fun x => match x with
        | .inl q => .atPos q | .inr (.inl (q, b)) => .readLo q b
        | .inr (.inr (.inl q)) => .back1 q | .inr (.inr (.inr q)) => .back2 q,
     fun s => match s with
        | .atPos q => .inl q | .readLo q b => .inr (.inl (q, b))
        | .back1 q => .inr (.inr (.inl q)) | .back2 q => .inr (.inr (.inr q)),
     fun x => by rcases x with _ | ⟨_, _⟩ | _ | _ <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Decodes a tape-1 symbol over `α` to a `PermSym` tape symbol (`sym _ ↦ sym .a`). -/
def decTape1Sym {α : Type} : TapeSym α → TapeSym PermSym
  | .leftEnd => .leftEnd
  | .rightEnd => .rightEnd
  | .sym _ => .sym .a

/-- Generic `2A2TA` simulating `A` over `PermSym` on 2-bit encoded inputs `(z₀^n, encPermWord z₀ z₁ v₀)`. -/
def decode2BitAFA {Q α : Type} [DecidableEq α] (_z₀ z₁ : α) (A : TwoWayTwoTapeAFA Q PermSym) :
    TwoWayTwoTapeAFA (Decode2Q Q) α where
  init := fun s => match s with | .atPos q => A.init q | _ => false
  kind := fun s => match s with | .atPos q | .readLo q _ => A.kind q | .back1 _ | .back2 _ => .exist
  accept := fun s => match s with | .atPos q => A.accept q | _ => false
  step := fun s a₁ a₂ => match s with
    | .atPos q => match a₂ with
        | .leftEnd => (A.step q (decTape1Sym a₁) .leftEnd).map fun (q', d₁, d₂) =>
            match d₂ with | .R => (.atPos q', d₁, .R) | _ => (.atPos q', d₁, .Stay)
        | .rightEnd => (A.step q (decTape1Sym a₁) .rightEnd).map fun (q', d₁, d₂) =>
            match d₂ with | .L => (.back2 q', d₁, .L) | _ => (.atPos q', d₁, .Stay)
        | .sym x => [(.readLo q (x == z₁), .Stay, .R)]
    | .readLo q hi => match a₂ with
        | .sym y => (A.step q (decTape1Sym a₁) (.sym (decode2Sym hi (y == z₁)))).map fun (q', d₁, d₂) =>
            match d₂ with
            | .R => (.atPos q', d₁, .R)
            | .Stay => (.atPos q', d₁, .L)
            | .L => (.back1 q', d₁, .L)
        | _ => []
    | .back1 q => match a₂ with | .leftEnd => [] | _ => [(.back2 q, .Stay, .L)]
    | .back2 q => match a₂ with | .leftEnd => [(.atPos q, .Stay, .Stay)] | _ => [(.atPos q, .Stay, .L)]
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    have h1v : ∀ d : Move3, d.validFor (decTape1Sym a₁) = true → d.validFor a₁ = true := fun d hv => by
      cases a₁ <;> cases d <;> simp [decTape1Sym, Move3.validFor] at hv ⊢
    cases s with
    | atPos q => cases a₂ with
      | leftEnd | rightEnd =>
          simp only [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hst, heq⟩ := h
          have hb := A.boundary_safe q (decTape1Sym a₁) _ r e₁ e₂ hst
          cases e₂ <;> simp only [Prod.mk.injEq] at heq <;>
            (rcases heq with ⟨_, rfl, rfl⟩; exact ⟨h1v e₁ hb.1, by simp [Move3.validFor]⟩)
      | sym _ => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
    | readLo q hi => cases a₂ with
      | sym _ =>
          simp only [List.mem_map] at h; obtain ⟨⟨r, e₁, e₂⟩, hst, heq⟩ := h
          have hb := A.boundary_safe q (decTape1Sym a₁) (.sym _) r e₁ e₂ hst
          cases e₂ <;> simp only [Prod.mk.injEq] at heq <;>
            (rcases heq with ⟨_, rfl, rfl⟩; exact ⟨h1v e₁ hb.1, by simp [Move3.validFor]⟩)
      | _ => simp at h
    | back1 _ | back2 _ => cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])

/-- Deterministic single-successor rank decrease for `attractorBool`. -/
private theorem attractorBool_det_lt {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    {c c' : Cfg Q u.length v.length} (hna : A.accept c.q = false) (hs : A.succs u v c = [c'])
    {k : ℕ} (ht : attractorBool A u v k c = true) :
    ∃ k' < k, attractorBool A u v k' c' = true := by
  cases k with
  | zero => cases ht
  | succ m =>
      simp only [attractorBool, hna, Bool.false_or, hs] at ht
      cases hk : A.kind c.q <;> simp only [hk, List.any_cons, List.any_nil, Bool.or_false,
        List.all_cons, List.all_nil, Bool.and_true] at ht
      all_goals exact ⟨m, Nat.lt_succ_self m, ht⟩

/-- Exact simulation of `A` by `decode2BitAFA z₀ z₁ A` on 2-bit encoded inputs. -/
theorem decode2BitAFA_accepts_iff {Q α : Type} [DecidableEq α] {z₀ z₁ : α} (hne : z₀ ≠ z₁)
    (A : TwoWayTwoTapeAFA Q PermSym) (n : ℕ) (v₀ : List PermSym) (hva : ∀ s ∈ v₀, s ≠ .a) :
    (decode2BitAFA z₀ z₁ A).Accepts (List.replicate n z₀) (encPermWord z₀ z₁ v₀) ↔
      A.Accepts (List.replicate n .a) v₀ := by
  let u := List.replicate n z₀; let u₀ := List.replicate n PermSym.a
  let v := encPermWord z₀ z₁ v₀; let B := decode2BitAFA z₀ z₁ A
  have hvlen : v.length = 2 * v₀.length := encPermWord_length z₀ z₁ v₀
  let phys (j : Fin (v₀.length + 2)) : Fin (v.length + 2) :=
    ⟨if j.val = 0 then 0 else if j.val ≤ v₀.length then 2 * j.val - 1 else 2 * v₀.length + 1,
      by split <;> [omega; (split <;> omega)]⟩
  let castI (i : Fin (u₀.length + 2)) : Fin (u.length + 2) :=
    ⟨i.val, by have := i.isLt; simp [u, u₀] at this ⊢; exact this⟩
  have ht1 : ∀ i, decTape1Sym (tapeAt u (castI i)) = tapeAt u₀ i := fun i => by
    by_cases h0 : i.val = 0
    · rw [(tapeAt_eq_leftEnd_iff u _).mpr h0, (tapeAt_eq_leftEnd_iff u₀ _).mpr h0]; rfl
    · by_cases hlast : i.val = u₀.length + 1
      · rw [(tapeAt_eq_rightEnd_iff u _).mpr (by simp [castI, u, u₀] at hlast ⊢; omega),
          (tapeAt_eq_rightEnd_iff u₀ _).mpr hlast]; rfl
      · rw [tapeAt_interior u (by dsimp only [castI]; omega) (by have := i.isLt; simp [castI, u, u₀] at *; omega),
          tapeAt_interior u₀ (by omega) (by have := i.isLt; omega)]; simp [decTape1Sym, u₀]
  have hget2 : ∀ (k : ℕ) (hk : k < v₀.length),
      ∃ hi lo, encPermSym z₀ z₁ (v₀[k]'hk) = [hi, lo] ∧
        v[2 * k]'(by omega) = hi ∧ v[2 * k + 1]'(by omega) = lo ∧
        decode2Sym (hi == z₁) (lo == z₁) = v₀[k]'hk := by
    intro k hk
    obtain ⟨hi, lo, henc, hdec⟩ := decode2Sym_encPermSym hne (hva _ (List.getElem_mem hk))
    have hsp : v = encPermWord z₀ z₁ (v₀.take k) ++ encPermSym z₀ z₁ (v₀[k]'hk) ++
        encPermWord z₀ z₁ (v₀.drop (k + 1)) := by
      have hv0 := (List.take_append_drop k v₀).symm; rw [List.drop_eq_getElem_cons hk] at hv0
      dsimp only [v]; conv_lhs => rw [hv0]
      rw [encPermWord_append]; simp only [encPermWord, List.flatMap_cons, List.append_assoc]
    have htk : (encPermWord z₀ z₁ (v₀.take k)).length = 2 * k := by
      rw [encPermWord_length, List.length_take, Nat.min_eq_left (by omega)]
    refine ⟨hi, lo, henc, ?_, ?_, hdec⟩
    · rw [List.getElem_of_eq hsp, List.getElem_append_left (by simp [htk, henc]),
        List.getElem_append_right (by omega)]; simp [htk, henc]
    · rw [List.getElem_of_eq hsp, List.getElem_append_left (by simp [htk, henc]),
        List.getElem_append_right (by omega)]; simp [htk, henc]
  have hstepI : ∀ (i i' : Fin (u₀.length + 2)) (d : Move3),
      Move3.stepPos u₀.length i d = some i' ↔ Move3.stepPos u.length (castI i) d = some (castI i') := by
    intro i i' d; have hlu : u.length = u₀.length := by simp [u, u₀]
    cases d <;> simp only [Move3.stepPos, castI, hlu, Fin.ext_iff, Option.some.injEq]
    · by_cases h : 0 < i.val <;> simp [h, Fin.ext_iff]
    · by_cases h : i.val + 1 < u₀.length + 2 <;> simp [h, Fin.ext_iff]
  have hvalidStep : ∀ (j : Fin (v₀.length + 2)) (d : Move3),
      d.validFor (tapeAt v₀ j) = true → ∃ j', Move3.stepPos v₀.length j d = some j' := by
    intro j d hv; cases d with
    | Stay => exact ⟨j, rfl⟩
    | L =>
        have hpos : 0 < j.val := by
          by_contra h0; rw [(tapeAt_eq_leftEnd_iff v₀ j).mpr (by omega)] at hv; cases hv
        exact ⟨⟨j.val - 1, by omega⟩, by simp [Move3.stepPos, hpos]⟩
    | R =>
        have hlt : j.val + 1 < v₀.length + 2 := by
          by_contra h0; have := j.isLt
          rw [(tapeAt_eq_rightEnd_iff v₀ j).mpr (by omega)] at hv; cases hv
        exact ⟨⟨j.val + 1, hlt⟩, by simp [Move3.stepPos, hlt]⟩
  have hback2 : ∀ (q : Q) (i : Fin (u₀.length + 2)) (j : Fin (v₀.length + 2)) (hj : 1 ≤ j.val),
      let pos : Fin (v.length + 2) := ⟨if j.val = 1 then 0 else 2 * (j.val - 1),
        by split <;> [omega; (have := j.isLt; omega)]⟩
      B.succs u v ⟨.back2 q, castI i, pos⟩ = [⟨.atPos q, castI i, phys ⟨j.val - 1, by omega⟩⟩] := by
    intro q i j hj pos
    by_cases hj1 : j.val = 1
    · have hp0 : pos = ⟨0, by omega⟩ := Fin.ext (by simp [pos, hj1])
      have hph : phys ⟨j.val - 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [phys, hj1])
      rw [hp0, hph]; exact afa_succs_singleton B u v (d₁ := .Stay) (d₂ := .Stay)
        (by dsimp only [B, decode2BitAFA]; rw [tapeAt_zero]) rfl rfl
    · have hpv : pos.val = 2 * (j.val - 1) := by simp [pos, hj1]
      have hneL : tapeAt v pos ≠ .leftEnd := fun h => by have := (tapeAt_eq_leftEnd_iff v pos).mp h; omega
      apply afa_succs_singleton _ _ _ (d₁ := .Stay) (d₂ := .L)
      · dsimp only [B, decode2BitAFA]; cases ht : tapeAt v pos with | leftEnd => exact absurd ht hneL | _ => rfl
      · rfl
      · simp only [Move3.stepPos, show 0 < pos.val by omega, ↓reduceDIte, Option.some.injEq]
        apply Fin.ext; dsimp only [phys]
        simp only [show j.val - 1 ≠ 0 by omega, show j.val - 1 ≤ v₀.length by have := j.isLt; omega, ↓reduceIte]; omega
  have hback1 : ∀ (q : Q) (i : Fin (u₀.length + 2)) (j : Fin (v₀.length + 2))
      (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ v₀.length),
      let pos : Fin (v.length + 2) := ⟨if j.val = 1 then 0 else 2 * (j.val - 1), by split <;> omega⟩
      B.succs u v ⟨.back1 q, castI i, ⟨2 * j.val - 1, by omega⟩⟩ = [⟨.back2 q, castI i, pos⟩] := by
    intro q i j hj1 hj2 pos
    have hneL : tapeAt v ⟨2 * j.val - 1, by omega⟩ ≠ .leftEnd := fun h => by
      have := (tapeAt_eq_leftEnd_iff v _).mp h; dsimp only at this; omega
    apply afa_succs_singleton _ _ _ (d₁ := .Stay) (d₂ := .L)
    · dsimp only [B, decode2BitAFA]
      cases ht : tapeAt v ⟨2 * j.val - 1, by omega⟩ with | leftEnd => exact absurd ht hneL | _ => rfl
    · rfl
    · simp only [Move3.stepPos, show 0 < 2 * j.val - 1 by omega, ↓reduceDIte, Option.some.injEq]
      exact Fin.ext (by dsimp only [pos]; split <;> omega)
  let eqv (y : Cfg (Decode2Q Q) u.length v.length) (c' : Cfg Q u₀.length v₀.length) : Prop :=
    (B.AcceptsFrom u v y ↔ B.AcceptsFrom u v ⟨.atPos c'.q, castI c'.i, phys c'.j⟩) ∧
      ∀ m, attractorBool B u v m y = true →
        ∃ m' ≤ m, attractorBool B u v m' ⟨.atPos c'.q, castI c'.i, phys c'.j⟩ = true
  have heqv_refl : ∀ c', eqv ⟨.atPos c'.q, castI c'.i, phys c'.j⟩ c' := fun _ => ⟨Iff.rfl, fun m ht => ⟨m, le_rfl, ht⟩⟩
  have heqv_back2 : ∀ (q : Q) (i : Fin (u₀.length + 2)) (j : Fin (v₀.length + 2)) (hj : 1 ≤ j.val),
      eqv ⟨.back2 q, castI i, ⟨if j.val = 1 then 0 else 2 * (j.val - 1),
        by split <;> [omega; (have := j.isLt; omega)]⟩⟩ ⟨q, i, ⟨j.val - 1, by omega⟩⟩ := fun q i j hj =>
    ⟨afa_accepts_det_iff B u v rfl (hback2 q i j hj),
     fun _ ht => let ⟨m', hlt, h'⟩ := attractorBool_det_lt B u v rfl (hback2 q i j hj) ht; ⟨m', Nat.le_of_lt hlt, h'⟩⟩
  have heqv_back1 : ∀ (q : Q) (i : Fin (u₀.length + 2)) (j : Fin (v₀.length + 2))
      (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ v₀.length),
      eqv ⟨.back1 q, castI i, ⟨2 * j.val - 1, by omega⟩⟩ ⟨q, i, ⟨j.val - 1, by omega⟩⟩ := fun q i j hj1 hj2 =>
    ⟨(afa_accepts_det_iff B u v rfl (hback1 q i j hj1 hj2)).trans (heqv_back2 q i j hj1).1,
     fun _ ht =>
       let ⟨m₁, hlt1, h1⟩ := attractorBool_det_lt B u v rfl (hback1 q i j hj1 hj2) ht
       let ⟨m₂, hle2, h2⟩ := (heqv_back2 q i j hj1).2 m₁ h1
       ⟨m₂, le_trans hle2 (Nat.le_of_lt hlt1), h2⟩⟩
  have hcfg : ∀ {y : Cfg (Decode2Q Q) u.length v.length} {q' i' j'},
      y.q = q' → y.i = i' → y.j = j' → y = ⟨q', i', j'⟩ := by
    intro y; cases y; rintro _ _ _ rfl rfl rfl; rfl
  -- Shared forward/backward successor correspondence for any mapped `A.step` list.
  have hmap : ∀ (c : Cfg Q u₀.length v₀.length) (cMid : Cfg (Decode2Q Q) u.length v.length)
      (f : Q × Move3 × Move3 → Decode2Q Q × Move3 × Move3),
      cMid.i = castI c.i →
      B.step cMid.q (tapeAt u cMid.i) (tapeAt v cMid.j) = (A.step c.q (tapeAt u₀ c.i) (tapeAt v₀ c.j)).map f →
      (∀ r e₁ e₂, (r, e₁, e₂) ∈ A.step c.q (tapeAt u₀ c.i) (tapeAt v₀ c.j) →
        (f (r, e₁, e₂)).2.1 = e₁ ∧ ∀ j', Move3.stepPos v₀.length c.j e₂ = some j' →
          ∃ jB, Move3.stepPos v.length cMid.j (f (r, e₁, e₂)).2.2 = some jB ∧
            ∀ i', eqv ⟨(f (r, e₁, e₂)).1, castI i', jB⟩ ⟨r, i', j'⟩) →
      (∀ c' ∈ A.succs u₀ v₀ c, ∃ y ∈ B.succs u v cMid, eqv y c') ∧
      (∀ y ∈ B.succs u v cMid, ∃ c' ∈ A.succs u₀ v₀ c, eqv y c') := by
    intro c cMid f hci htr hmv
    constructor
    · intro c' hm
      obtain ⟨e₁, e₂, hst, hi, hj⟩ := (A.mem_succs_iff u₀ v₀ c c').mp hm
      obtain ⟨hd1, hjs⟩ := hmv c'.q e₁ e₂ hst
      obtain ⟨jB, hjB, heqv⟩ := hjs c'.j hj
      refine ⟨⟨(f (c'.q, e₁, e₂)).1, castI c'.i, jB⟩, (B.mem_succs_iff u v cMid _).mpr
        ⟨(f (c'.q, e₁, e₂)).2.1, (f (c'.q, e₁, e₂)).2.2,
          by rw [htr]; exact List.mem_map.mpr ⟨(c'.q, e₁, e₂), hst, rfl⟩,
          by rw [hci, hd1]; exact (hstepI _ _ _).mp hi, hjB⟩, ?_⟩
      simpa using heqv c'.i
    · intro y hm
      obtain ⟨d₁, d₂, hstB, hiB, hjB⟩ := (B.mem_succs_iff u v cMid y).mp hm
      rw [htr, List.mem_map] at hstB; obtain ⟨⟨r, e₁, e₂⟩, hstA, hf⟩ := hstB
      obtain ⟨hd1, hjs⟩ := hmv r e₁ e₂ hstA
      have hd1eq : d₁ = e₁ := by have h1 := congrArg (fun p => p.2.1) hf; dsimp only at h1; exact h1.symm.trans hd1
      have hd2eq : d₂ = (f (r, e₁, e₂)).2.2 := (congrArg (fun p => p.2.2) hf).symm
      have hyq : y.q = (f (r, e₁, e₂)).1 := (congrArg Prod.fst hf).symm
      obtain ⟨j', hj'⟩ := hvalidStep c.j e₂ (A.boundary_safe _ _ _ _ _ _ hstA).2
      obtain ⟨jB, hjB', heqv⟩ := hjs j' hj'
      have hyj : y.j = jB := Option.some.inj (by rw [← hjB, hd2eq, hjB'])
      let i' : Fin (u₀.length + 2) := ⟨y.i.val, by have := y.i.isLt; simp [u, u₀] at this ⊢; exact this⟩
      have hi' : Move3.stepPos u₀.length c.i e₁ = some i' :=
        (hstepI c.i i' e₁).mpr (by rw [← hci, ← hd1eq]; exact hiB)
      refine ⟨⟨r, i', j'⟩, (A.mem_succs_iff u₀ v₀ c _).mpr ⟨e₁, e₂, hstA, hi', hj'⟩, ?_⟩
      rw [hcfg hyq (Fin.ext rfl) hyj]; exact heqv i'
  -- Unified one-macro-step correspondence covering `{leftEnd, interior, rightEnd}`.
  have hmacro : ∀ (c : Cfg Q u₀.length v₀.length), A.accept c.q = false →
      ∃ cMid : Cfg (Decode2Q Q) u.length v.length,
        (B.kind cMid.q = A.kind c.q ∧ B.accept cMid.q = false) ∧
        (B.AcceptsFrom u v ⟨.atPos c.q, castI c.i, phys c.j⟩ ↔ B.AcceptsFrom u v cMid) ∧
        (∀ k, attractorBool B u v k ⟨.atPos c.q, castI c.i, phys c.j⟩ = true →
          ∃ k' ≤ k, attractorBool B u v k' cMid = true) ∧
        (∀ c' ∈ A.succs u₀ v₀ c, ∃ y ∈ B.succs u v cMid, eqv y c') ∧
        (∀ y ∈ B.succs u v cMid, ∃ c' ∈ A.succs u₀ v₀ c, eqv y c') := by
    intro c hna
    by_cases h0 : c.j.val = 0
    · have htj : tapeAt v₀ c.j = .leftEnd := (tapeAt_eq_leftEnd_iff v₀ c.j).mpr h0
      have htp : tapeAt v (phys c.j) = .leftEnd := (tapeAt_eq_leftEnd_iff v _).mpr (by simp [phys, h0])
      let fL : Q × Move3 × Move3 → Decode2Q Q × Move3 × Move3 := fun (r, e₁, e₂) =>
        match e₂ with | .R => (.atPos r, e₁, .R) | _ => (.atPos r, e₁, .Stay)
      refine ⟨⟨.atPos c.q, castI c.i, phys c.j⟩, ⟨rfl, hna⟩, Iff.rfl, fun k ht => ⟨k, le_rfl, ht⟩,
        hmap c ⟨.atPos c.q, castI c.i, phys c.j⟩ fL rfl
          (by dsimp only [B, decode2BitAFA]; rw [htp, ht1 c.i, htj]) fun r e₁ e₂ hst => ?_⟩
      have hb2 := (A.boundary_safe _ _ _ _ _ _ hst).2; rw [htj] at hb2
      cases e₂ with
      | L => cases hb2
      | Stay =>
          refine ⟨rfl, fun j' hj' => ?_⟩
          have hjeq := Option.some.inj hj'
          exact ⟨phys j', by simp [fL, Move3.stepPos, hjeq], fun i' => heqv_refl ⟨r, i', j'⟩⟩
      | R =>
          refine ⟨rfl, fun j' hj' => ?_⟩
          have hjval : j'.val = 1 := by
            simp only [Move3.stepPos, show c.j.val + 1 < v₀.length + 2 by omega, ↓reduceDIte, Option.some.injEq] at hj'
            have := congrArg Fin.val hj'; dsimp only at this; omega
          have hph : phys j' = ⟨1, by omega⟩ := by
            apply Fin.ext; dsimp only [phys]; rw [hjval]
            by_cases hv0 : v₀.length = 0
            · simp [hv0]
            · have : 1 ≤ v₀.length := by omega
              simp [this]
          exact ⟨phys j', by simp only [fL, Move3.stepPos, phys, h0, ↓reduceIte,
            show 0 + 1 < v.length + 2 by omega, ↓reduceDIte, Option.some.injEq]; exact hph.symm,
            fun i' => heqv_refl ⟨r, i', j'⟩⟩
    · by_cases hle : c.j.val ≤ v₀.length
      · obtain ⟨hiB, loB, _, hvi1, hvi2, hdec⟩ := hget2 (c.j.val - 1) (by omega)
        have htj : tapeAt v₀ c.j = .sym (v₀[c.j.val - 1]'(by omega)) := tapeAt_interior v₀ (by omega) hle
        have hp1 : (phys c.j).val = 2 * c.j.val - 1 := by simp [phys, h0, hle]
        have htp1 : tapeAt v (phys c.j) = .sym hiB := by
          rw [tapeAt_interior v (by omega) (by omega)]; congr 1; convert hvi1 using 2; omega
        have htp2 : tapeAt v ⟨2 * c.j.val, by omega⟩ = .sym loB := by
          rw [tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)]; congr 1; convert hvi2 using 2
          dsimp only; omega
        have hs_hi : B.succs u v ⟨.atPos c.q, castI c.i, phys c.j⟩ =
            [⟨.readLo c.q (hiB == z₁), castI c.i, ⟨2 * c.j.val, by omega⟩⟩] :=
          afa_succs_singleton B u v (d₁ := .Stay) (d₂ := .R) (by dsimp only [B, decode2BitAFA]; rw [htp1]) rfl
            (by simp only [Move3.stepPos, hp1, show 2 * c.j.val - 1 + 1 < v.length + 2 by omega, ↓reduceDIte,
              Option.some.injEq]; exact Fin.ext (by dsimp only; omega))
        let fInt : Q × Move3 × Move3 → Decode2Q Q × Move3 × Move3 := fun (r, e₁, e₂) =>
          match e₂ with | .R => (.atPos r, e₁, .R) | .Stay => (.atPos r, e₁, .L) | .L => (.back1 r, e₁, .L)
        refine ⟨⟨.readLo c.q (hiB == z₁), castI c.i, ⟨2 * c.j.val, by omega⟩⟩, ⟨rfl, rfl⟩,
          afa_accepts_det_iff B u v (c := ⟨.atPos c.q, castI c.i, phys c.j⟩) hna hs_hi,
          fun k ht => let ⟨k', hlt, h'⟩ :=
            attractorBool_det_lt B u v (c := ⟨.atPos c.q, castI c.i, phys c.j⟩) hna hs_hi ht
            ⟨k', Nat.le_of_lt hlt, h'⟩,
          hmap c ⟨.readLo c.q (hiB == z₁), castI c.i, ⟨2 * c.j.val, by omega⟩⟩ fInt rfl
            (by dsimp only [B, decode2BitAFA]; rw [htp2]; dsimp only; rw [ht1 c.i, hdec, htj]) ?_⟩
        intro r e₁ e₂ _; cases e₂ with
        | R =>
            refine ⟨rfl, fun j' hj' => ?_⟩
            have hjval : j'.val = c.j.val + 1 := by
              simp only [Move3.stepPos, show c.j.val + 1 < v₀.length + 2 by omega, ↓reduceDIte,
                Option.some.injEq] at hj'
              have := congrArg Fin.val hj'; dsimp only at this; omega
            have hph : (phys j').val = 2 * c.j.val + 1 := by
              dsimp only [phys]; rw [hjval]; by_cases hl : c.j.val + 1 ≤ v₀.length <;> simp [hl] <;> omega
            exact ⟨phys j', by simp only [fInt, Move3.stepPos, show 2 * c.j.val + 1 < v.length + 2 by omega,
              ↓reduceDIte, Option.some.injEq]; exact Fin.ext hph.symm, fun i' => heqv_refl ⟨r, i', j'⟩⟩
        | Stay =>
            refine ⟨rfl, fun j' hj' => ?_⟩
            have hjeq := Option.some.inj hj'
            exact ⟨phys j', by simp only [fInt, Move3.stepPos, show 0 < 2 * c.j.val by omega, ↓reduceDIte,
              Option.some.injEq]; exact Fin.ext (by subst hjeq; exact hp1.symm), fun i' => heqv_refl ⟨r, i', j'⟩⟩
        | L =>
            refine ⟨rfl, fun j' hj' => ?_⟩
            have hjeq : j' = ⟨c.j.val - 1, by omega⟩ := by
              simp only [Move3.stepPos, show 0 < c.j.val by omega, ↓reduceDIte, Option.some.injEq] at hj'
              exact hj'.symm
            exact ⟨⟨2 * c.j.val - 1, by omega⟩, by simp only [fInt, Move3.stepPos, show 0 < 2 * c.j.val by omega,
              ↓reduceDIte], fun i' => by simpa only [← hjeq] using heqv_back1 r i' c.j (by omega) hle⟩
      · have hlast : c.j.val = v₀.length + 1 := by have := c.j.isLt; omega
        have htj : tapeAt v₀ c.j = .rightEnd := (tapeAt_eq_rightEnd_iff v₀ c.j).mpr hlast
        have htp : tapeAt v (phys c.j) = .rightEnd :=
          (tapeAt_eq_rightEnd_iff v _).mpr (by simp [phys, h0, hle, hvlen])
        let fR : Q × Move3 × Move3 → Decode2Q Q × Move3 × Move3 := fun (r, e₁, e₂) =>
          match e₂ with | .L => (.back2 r, e₁, .L) | _ => (.atPos r, e₁, .Stay)
        refine ⟨⟨.atPos c.q, castI c.i, phys c.j⟩, ⟨rfl, hna⟩, Iff.rfl, fun k ht => ⟨k, le_rfl, ht⟩,
          hmap c ⟨.atPos c.q, castI c.i, phys c.j⟩ fR rfl
            (by dsimp only [B, decode2BitAFA]; rw [htp, ht1 c.i, htj]) ?_⟩
        intro r e₁ e₂ hst
        have hb2 := (A.boundary_safe _ _ _ _ _ _ hst).2; rw [htj] at hb2
        cases e₂ with
        | R => cases hb2
        | Stay =>
            refine ⟨rfl, fun j' hj' => ?_⟩
            exact ⟨phys j', by simp [fR, Move3.stepPos, Option.some.inj hj'], fun i' => heqv_refl ⟨r, i', j'⟩⟩
        | L =>
            refine ⟨rfl, fun j' hj' => ?_⟩
            have hjeq : j' = ⟨c.j.val - 1, by omega⟩ := by
              simp only [Move3.stepPos, show 0 < c.j.val by omega, ↓reduceDIte, Option.some.injEq] at hj'
              exact hj'.symm
            exact ⟨⟨if c.j.val = 1 then 0 else 2 * (c.j.val - 1), by split <;> omega⟩,
              by simp only [fR, Move3.stepPos, phys, h0, hle, ↓reduceIte, show 0 < 2 * v₀.length + 1 by omega,
                ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; split <;> omega),
              fun i' => by simpa only [← hjeq] using heqv_back2 r i' c.j (by omega)⟩
  have hfwd : ∀ {c : Cfg Q u₀.length v₀.length},
      A.AcceptsFrom u₀ v₀ c → B.AcceptsFrom u v ⟨.atPos c.q, castI c.i, phys c.j⟩ := by
    intro c ha; induction ha with
    | acc hacc => exact .acc hacc
    | @exist c c' hk hm _ ih =>
        cases haq : A.accept c.q
        · obtain ⟨cMid, ⟨hkm, _⟩, hiff, _, hfwdS, _⟩ := hmacro c haq
          obtain ⟨y, hym, hyiff, _⟩ := hfwdS c' hm
          exact hiff.mpr (.exist (hkm.trans hk) hym (hyiff.mpr ih))
        · exact .acc haq
    | @univ c hk _ ih =>
        cases haq : A.accept c.q
        · obtain ⟨cMid, ⟨hkm, _⟩, hiff, _, _, hbwdS⟩ := hmacro c haq
          refine hiff.mpr (.univ (hkm.trans hk) fun y hym => ?_)
          obtain ⟨c', hc'm, hyiff, _⟩ := hbwdS y hym; exact hyiff.mpr (ih c' hc'm)
        · exact .acc haq
  have hbwd : ∀ (k : ℕ) (c : Cfg Q u₀.length v₀.length),
      attractorBool B u v k ⟨.atPos c.q, castI c.i, phys c.j⟩ = true → A.AcceptsFrom u₀ v₀ c := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
        intro c ht; cases haq : A.accept c.q
        · obtain ⟨cMid, ⟨hkm, hnaM⟩, _, hleM, hfwdS, hbwdS⟩ := hmacro c haq
          obtain ⟨k', hk'le, htk'⟩ := hleM k ht; cases k' with
          | zero => cases htk'
          | succ m =>
              simp only [attractorBool, hnaM, Bool.false_or] at htk'
              cases hkc : A.kind c.q
              · rw [hkm, hkc, List.any_eq_true] at htk'; obtain ⟨y, hym, hty⟩ := htk'
                obtain ⟨c', hc'm, _, hyattr⟩ := hbwdS y hym; obtain ⟨m', hm'le, htm'⟩ := hyattr m hty
                exact .exist hkc hc'm (ih m' (by omega) c' htm')
              · rw [hkm, hkc, List.all_eq_true] at htk'; refine .univ hkc fun c' hc'm => ?_
                obtain ⟨y, hym, _, hyattr⟩ := hfwdS c' hc'm; obtain ⟨m', hm'le, htm'⟩ := hyattr m (htk' y hym)
                exact ih m' (by omega) c' htm'
        · exact .acc haq
  unfold TwoWayTwoTapeAFA.Accepts
  constructor
  · rintro ⟨s, hs, ha⟩
    cases s with
    | atPos q =>
        obtain ⟨k, hk⟩ := acceptsFrom_implies_exists_attractorBool B u v ha
        exact ⟨q, hs, hbwd k (initCfg u₀.length v₀.length q) (by simpa [initCfg, castI, phys] using hk)⟩
    | readLo _ _ | back1 _ | back2 _ => cases hs
  · rintro ⟨q, hq, ha⟩
    exact ⟨.atPos q, hq, by simpa [initCfg, castI, phys] using hfwd ha⟩

/-- **`Lemma 2` Lifted to Every Alphabet `|Σ| ≥ 2` (`[CES17-E1]`):**
For any alphabet `α` with distinct letters `z₀ ≠ z₁`, `permRelAlpha z₀ z₁ ∈ 2A2TA`. -/
theorem lemma2_permRelAlpha_in_2A2TA {α : Type} [DecidableEq α] {z₀ z₁ : α} (hne : z₀ ≠ z₁) :
    In2A2TA (permRelAlpha z₀ z₁) := by
  have hfmt : In2A2TA (fun u v => u = List.replicate u.length z₀ ∧
      ∃ v₀ : List PermSym, (∀ s ∈ v₀, s ≠ .a) ∧ v = encPermWord z₀ z₁ v₀) :=
    in2D2TA_subset_in2A2TA ⟨Check2Q, inferInstance, inferInstance, check2BitFormatDFA z₀ z₁,
      check2BitFormatDFA_accepts_iff hne⟩
  have hdec : In2A2TA (fun u v => (decode2BitAFA z₀ z₁ permAFA).Accepts u v) :=
    ⟨_, inferInstance, Classical.decEq _, decode2BitAFA z₀ z₁ permAFA, fun _ _ => Iff.rfl⟩
  obtain ⟨Q, hF, hD, M, hM⟩ := in2A2TA_inter hfmt hdec
  refine ⟨Q, hF, hD, M, fun u v => ?_⟩
  rw [hM u v]
  constructor
  · rintro ⟨⟨hurep, v₀, hva, rfl⟩, hacc⟩
    rw [hurep, decode2BitAFA_accepts_iff hne permAFA u.length v₀ hva, permAFA_accepts_iff] at hacc
    obtain ⟨n, π, hu0, hv0⟩ := hacc
    have hlen : u.length = n := by simpa using congrArg List.length hu0
    exact ⟨n, π, by rw [← hlen]; exact hurep, by rw [hv0]⟩
  · rintro ⟨n, π, rfl, rfl⟩
    have hva : ∀ s ∈ encodePerm π ++ [PermSym.mid] ++ encodePerm π, s ≠ .a := fun s hs => by
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with (h1 | rfl) | h2
      · rcases encodePerm_mem_ne_mid π h1 with rfl | rfl | rfl <;> decide
      · decide
      · rcases encodePerm_mem_ne_mid π h2 with rfl | rfl | rfl <;> decide
    refine ⟨⟨by simp, _, hva, rfl⟩, ?_⟩
    rw [decode2BitAFA_accepts_iff hne permAFA n _ hva, permAFA_accepts_iff]
    exact ⟨n, π, rfl, rfl⟩

/-! ## Section 3: `Lemma 3` & `Theorem 1` — Single-Slice Pigeonhole and Non-Closure Under Complementation -/

/-- Pure-`ℕ` factorial dominance: for every base `B : ℕ`, there exists `n ≥ 1` with `B ^ (n + 2) < n!`. -/
theorem exists_pow_lt_factorial (B : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ B ^ (n + 2) < n.factorial := by
  have hpow_fac : ∀ a b : ℕ, a ^ b ≤ (a + b).factorial := fun a b => by
    induction b with
    | zero => simpa using Nat.succ_le_of_lt (Nat.factorial_pos a)
    | succ b ih =>
        rw [Nat.pow_succ, show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, Nat.mul_comm (a + b + 1)]
        exact Nat.mul_le_mul ih (by omega)
  let m := max B 1; have hm1 : 1 ≤ m := le_max_right B 1; have hBm : B ≤ m := le_max_left B 1
  let k := m * (2 * m + 2) + 1; refine ⟨2 * m + k, by omega, ?_⟩
  have h1 : B ^ (2 * m + k + 2) ≤ m ^ (2 * m + 2) * m ^ k := by
    calc B ^ (2 * m + k + 2) ≤ m ^ (2 * m + k + 2) := Nat.pow_le_pow_left hBm _
      _ = m ^ (2 * m + 2 + k) := by congr 1; omega
      _ = m ^ (2 * m + 2) * m ^ k := Nat.pow_add m (2 * m + 2) k
  have h2 : m ^ (2 * m + 2) < 2 ^ k := calc
    m ^ (2 * m + 2) ≤ (2 ^ m) ^ (2 * m + 2) := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
    _ = 2 ^ (m * (2 * m + 2)) := (Nat.pow_mul 2 m (2 * m + 2)).symm
    _ < 2 ^ k := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le
    (by rw [Nat.mul_pow]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by omega))) (hpow_fac (2 * m) k))

/-- Generic `0`-BB single-slice pigeonhole lower bound (`[CES17-E2]`): any relation matching an
injective uniform-length encoding `f_n : Equiv.Perm (Fin n) → List α` with separator `c` and
right-suffix `s` cannot belong to `co-2A2TA`. -/
theorem not_inCo2A2TA_of_symmetric_enc {α : Type} [Fintype α] [DecidableEq α]
    (R : List α → List α → Prop) (uOf : ℕ → List α)
    (encL encR : ∀ n, Equiv.Perm (Fin n) → List α) (c : α)
    (hu_len : ∀ n, (uOf n).length = n)
    (hL_len : ∀ n (π₁ π₂ : Equiv.Perm (Fin n)), (encL n π₁).length = (encL n π₂).length)
    (hR_len : ∀ n (π₁ π₂ : Equiv.Perm (Fin n)), (encR n π₁).length = (encR n π₂).length)
    (hdiag : ∀ n (π : Equiv.Perm (Fin n)), R (uOf n) (encL n π ++ [c] ++ encR n π))
    (hoff : ∀ n (π₁ π₂ : Equiv.Perm (Fin n)), π₁ ≠ π₂ → ¬ R (uOf n) (encL n π₁ ++ [c] ++ encR n π₂)) :
    ¬ InCo2A2TA R := by
  rintro ⟨Q, _, _, A, hA⟩
  obtain ⟨n, _, hlt⟩ := exists_pow_lt_factorial ((deltaSize A + 2) ^ Fintype.card Q)
  have hrej : ∀ π : Equiv.Perm (Fin n), ¬ A.Accepts (uOf n) (encL n π ++ [c] ++ encR n π) := fun π ha =>
    ((hA _ _).mp ha) (hdiag n π)
  let P : ∀ π : Equiv.Perm (Fin n), ProofOfReject A (uOf n) (encL n π ++ [c] ++ encR n π) :=
    fun π => extractProofOfReject A (uOf n) (encL n π ++ [c] ++ encR n π) (hrej π)
  let sliceFn : Equiv.Perm (Fin n) → Tape2Slice A (uOf n).length :=
    fun π => proofSlice (P π) ⟨(encL n π).length + 1, by simp; omega⟩
  have hcard : Fintype.card (Tape2Slice A (uOf n).length) < Fintype.card (Equiv.Perm (Fin n)) := by
    rw [card_tape2Slice, hu_len n, Fintype.card_perm, Fintype.card_fin]; exact hlt
  obtain ⟨π₁, π₂, hne, hslice⟩ := Fintype.exists_ne_map_eq_of_card_lt sliceFn hcard
  have hagree := proofSlice_eq_implies_cell_eq (P π₁) (P π₂)
    ⟨(encL n π₁).length + 1, by simp; omega⟩ ⟨(encL n π₂).length + 1, by simp; omega⟩ hslice
  have hglue := glueProofOfReject (hL_len n π₁ π₂) (hR_len n π₁ π₂) (P π₁) (P π₂) hagree
  exact proofOfReject_implies_not_accepts hglue ((hA _ _).mpr (hoff n π₁ π₂ hne))

/-- **`Lemma 3` (Carton–Exibard–Serre 2017, Section 4):** `permRel ∉ co-2A2TA` (hence `permRelᶜ ∉ 2A2TA`). -/
theorem lemma3_permRel_not_in_co2A2TA : ¬ InCo2A2TA permRel :=
  not_inCo2A2TA_of_symmetric_enc permRel (fun n => List.replicate n .a)
    (fun _ π => encodePerm π) (fun _ π => encodePerm π) .mid
    (fun n => by simp)
    (fun _ π₁ π₂ => by simp [encodePerm_length])
    (fun _ π₁ π₂ => by simp [encodePerm_length])
    (fun n π => ⟨n, π, rfl, rfl⟩)
    (fun n π₁ π₂ hne ⟨m, π, hu, hv⟩ => by
      have hnm : n = m := by simpa using congrArg List.length hu
      subst hnm
      have hv' : encodePerm π₁ ++ (PermSym.mid :: encodePerm π₂) =
          encodePerm π ++ (PermSym.mid :: encodePerm π) := by simpa [List.append_assoc] using hv
      have hlen : (encodePerm π₁).length = (encodePerm π).length := by simp [encodePerm_length]
      have ⟨hl, hr⟩ := List.append_inj hv' hlen
      exact hne ((encodePerm_injective hl).trans (encodePerm_injective (List.cons.inj hr).2).symm))

/-- **`Lemma 3` Lifted to Every Alphabet `|Σ| ≥ 2` (`[CES17-E1]`, `[CES17-E2]`):**
For any finite alphabet `α` with distinct letters `z₀ ≠ z₁`, `permRelAlpha z₀ z₁ ∉ co-2A2TA`. -/
theorem lemma3_permRelAlpha_not_in_co2A2TA {α : Type} [Fintype α] [DecidableEq α]
    {z₀ z₁ : α} (hne : z₀ ≠ z₁) : ¬ InCo2A2TA (permRelAlpha z₀ z₁) :=
  not_inCo2A2TA_of_symmetric_enc (permRelAlpha z₀ z₁) (fun n => List.replicate n z₀)
    (fun _ π => encPermWord z₀ z₁ (encodePerm π))
    (fun _ π => z₁ :: encPermWord z₀ z₁ (encodePerm π)) z₁
    (fun n => by simp)
    (fun _ π₁ π₂ => by simp [encodePerm_length])
    (fun _ π₁ π₂ => by simp [encodePerm_length])
    (fun n π => ⟨n, π, rfl, by simp [encPermWord, encPermSym, List.append_assoc]⟩)
    (fun n π₁ π₂ hneπ ⟨m, π, hu, hv⟩ => by
      have hnm : n = m := by simpa using congrArg List.length hu
      subst hnm
      rw [encPermWord_append, encPermWord_append] at hv
      have hmid : encPermWord z₀ z₁ [PermSym.mid] = [z₁, z₁] := rfl
      rw [hmid] at hv
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
      have hlen : (encPermWord z₀ z₁ (encodePerm π₁)).length =
          (encPermWord z₀ z₁ (encodePerm π)).length := by simp [encodePerm_length]
      have ⟨hl, hr⟩ := List.append_inj hv hlen
      have hr' := (List.cons.inj (List.cons.inj hr).2).2
      have hva : ∀ σ : Equiv.Perm (Fin n), ∀ x ∈ encodePerm σ, x ≠ .a := fun σ x hx => by
        rcases encodePerm_mem_ne_mid σ hx with rfl | rfl | rfl <;> decide
      exact hneπ ((encodePerm_injective (encPermWord_injective hne (hva π₁) (hva π) hl)).trans
        (encodePerm_injective (encPermWord_injective hne (hva π₂) (hva π) hr')).symm))

/-- **`Theorem 1` (Carton–Exibard–Serre 2017, Section 4):**
Over every finite alphabet `α` of cardinality `|α| ≥ 2`, the class `2A2TA` of relations recognized
by alternating two-way two-tape automata is not closed under complementation. -/
theorem theorem1_2A2TA_not_closed_compl {α : Type} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    ∃ R : List α → List α → Prop, In2A2TA R ∧ ¬ In2A2TA (fun u v => ¬ R u v) := by
  have h1 : 1 < Fintype.card α := by omega
  obtain ⟨z₀, z₁, hne⟩ := Fintype.exists_pair_of_one_lt_card h1
  exact ⟨permRelAlpha z₀ z₁, lemma2_permRelAlpha_in_2A2TA hne, lemma3_permRelAlpha_not_in_co2A2TA hne⟩

end PNP.CartonES17ComplementationSepTheorem
