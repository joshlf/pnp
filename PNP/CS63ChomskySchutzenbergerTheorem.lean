/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CS63ParseTreeBracketEncodingCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# The Chomsky–Schützenberger (1963) Representation Theorem, Universal `Dyck_2`, and Sharpness

This module assembles the three flagship theorems of Noam Chomsky and Marcel P. Schützenberger,
*The Algebraic Theory of Context-Free Languages*, in *Computer Programming and Formal Systems*
(P. Braffort and D. Hirschberg, eds., Studies in Logic and the Foundations of Mathematics,
North-Holland, 1963, pp. 118–161, `doi:10.1016/s0049-237x(08)72023-8`):

1. **Flagship Theorem 1 (`cs63_chomsky_schutzenberger_representation`):** A language `L` over any
   decidable alphabet `T` is context-free iff there exist `k : ℕ`, a regular language `R` over
   `Bracket k`, and a strictly erasing homomorphism `h : Bracket k → List T` (`∀ b, (h b).length ≤ 1`)
   such that `L = homWord h '' (DyckLang k ⊓ R)`.
2. **Flagship Theorem 2 (`cs63_universal_dyck2_reduction`):** Using an explicit fixed-length binary
   bracket code `encodeKTo2 k : List (Bracket k) → List (Bracket 2)` of width `Nat.clog 2 k + 1`,
   `DyckLang k = encodeKTo2 k ⁻¹' DyckLang 2` (`dyck_k_eq_preimage_dyck2`), the encoded image of
   any regular filter `R` is recognized by an explicit deterministic block-buffering DFA
   `blockEncodeDFA k M`, and every context-free language `L` is represented both as a rational
   bimorphism `homWord h '' ((encodeKTo2 k) ⁻¹' DyckLang 2 ⊓ R)` and via fixed-block decoding of
   `DyckLang 2 ⊓ (blockEncodeDFA k M).accepts`. We also record the exact alphabet-size cap
   (`dyck2_erasing_hom_alphabet_cap`) showing why direct erasing homomorphisms out of `Bracket 2`
   cannot cover alphabets of cardinality `> 4` without the inverse homomorphism.
3. **Flagship Theorem 3 (`cs63_sharpness_and_concrete_witnesses`):**
   - **Sharpness Contrast 1 (`dyck1_nonregular`, `dyck1_counter_characterization`,
     `palindromes_eq_hom_dyck2_inter_reg`):** `Dyck_1` is non-regular (Myhill–Nerode pigeonhole)
     and characterized by a single non-negative balance counter, whereas `homWord palHom ''
     (DyckLang 2 ⊓ palFilterDFA.accepts)` captures the non-deterministic CFL of even-length binary
     palindromes.
   - **Sharpness Contrast 2 (`cfl_pumping_lemma`, `anbncn_not_cfl`, `cfl_not_closed_under_inter`):**
     Self-contained Bar-Hillel–Perles–Shamir context-free pumping lemma via `TreeContext` proving
     `{ a^n b^n c^n }` is not context-free, while `{ a^n b^n c^m }` and `{ a^m b^n c^n }` are both
     context-free, contrasting `CFL ∩ REG ⊆ CFL` with `CFL ∩ CFL ⊄ CFL`.
   - **Kernel-Verified Concrete Witnesses:** Explicit verified bracket
     encodings and DFA acceptances for `"aabb"` in `{ a^n b^n }`, `"abba"` in even palindromes, and
     a 3-bracket Dyck word binary-encoded into `Dyck_2`.
-/

namespace PNP.CS63ChomskySchutzenbergerTheorem

open PNP.CS63DyckAndCFGCore
open PNP.CS63ParseTreeBracketEncodingCore

/-! ## Section 1: Flagship Theorem 1 — Chomsky–Schützenberger Representation -/

/-- **Flagship Theorem 1 (`cs63_chomsky_schutzenberger_representation`):**
A language `L : Language T` is context-free iff there exist `k : ℕ`, a regular language
`R : Language (Bracket k)`, and a strictly erasing homomorphism `h : Bracket k → List T`
(`∀ b, (h b).length ≤ 1`) such that `L = homWord h '' (DyckLang k ⊓ R)`. -/
theorem cs63_chomsky_schutzenberger_representation {T : Type} [DecidableEq T] (L : Language T) :
    IsCFL L ↔
      ∃ (k : ℕ) (R : Language (Bracket k)) (h : Bracket k → List T),
        R.IsRegular ∧ IsErasingHom h ∧ L = homWord h '' (DyckLang k ⊓ R) := by
  constructor
  · rintro ⟨N, hFinN, hDecN, G, rfl⟩
    obtain ⟨N', hFinN', hDecN', C, hsep, _, hlang⟩ := cfg_to_cnf G
    refine ⟨bracketCount C, (treeFilterDFA C).accepts, bracketHom C,
      treeFilterDFA_accepts_isRegular C, bracketHom_isErasing C, ?_⟩
    rw [← hlang]
    exact cs63_cnf_lang_eq_hom_dyck_inter_treeFilter C hsep
  · rintro ⟨k, R, h, hR, _, rfl⟩
    exact cs63_hom_dyck_inter_reg_isCFL k hR h

/-- Explicit-DFA form of the Chomsky–Schützenberger (1963) representation theorem. -/
theorem cs63_chomsky_schutzenberger_dfa {T : Type} [DecidableEq T] (L : Language T) :
    IsCFL L ↔
      ∃ (k : ℕ) (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q)
        (M : DFA (Bracket k) Q) (h : Bracket k → List T),
        IsErasingHom h ∧ L = homWord h '' (DyckLang k ⊓ M.accepts) := by
  classical
  rw [cs63_chomsky_schutzenberger_representation]
  constructor
  · rintro ⟨k, R, h, ⟨Q, hFinQ, M, rfl⟩, herase, hEq⟩
    exact ⟨k, Q, hFinQ, inferInstance, M, h, herase, hEq⟩
  · rintro ⟨k, Q, hFinQ, _, M, h, herase, hEq⟩
    exact ⟨k, M.accepts, h, ⟨Q, hFinQ, M, rfl⟩, herase, hEq⟩

/-! ## Section 2: Flagship Theorem 2 — Universal `Dyck_2` Binary Bracket Reduction -/

/-- Least-significant-bit-first fixed-length binary encoding of `n` in `m` bits over `Fin 2`. -/
def natToBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | m + 1, n => (if n % 2 = 0 then (0 : Fin 2) else (1 : Fin 2)) :: natToBits m (n / 2)

/-- Decodes a least-significant-bit-first bit list back to a natural number. -/
def bitsToNat : List (Fin 2) → ℕ
  | [] => 0
  | b :: bs => b.val + 2 * bitsToNat bs

/-- `natToBits m n` always has length exactly `m`. -/
@[simp] theorem natToBits_length (m n : ℕ) : (natToBits m n).length = m := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => simp [natToBits, ih]

/-- `bitsToNat (natToBits m n) = n % 2 ^ m`. -/
theorem bitsToNat_natToBits (m n : ℕ) : bitsToNat (natToBits m n) = n % 2 ^ m := by
  induction m generalizing n with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ m ih =>
    simp only [natToBits, bitsToNat, ih]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h]
    · simp [h]

/-- `bitsToNat` is a left inverse to `natToBits m` on numbers `< 2 ^ m`. -/
theorem bitsToNat_natToBits_of_lt {m n : ℕ} (hn : n < 2 ^ m) :
    bitsToNat (natToBits m n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hn]

/-- `natToBits m` is injective on numbers `< 2 ^ m`. -/
theorem natToBits_injective {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : natToBits m a = natToBits m b) : a = b := by
  have h1 := congrArg bitsToNat h
  rw [bitsToNat_natToBits_of_lt ha, bitsToNat_natToBits_of_lt hb] at h1
  exact h1

/-- Fixed binary width `Nat.clog 2 k + 1` (always `≥ 1` and strictly accommodating all `Fin k`). -/
def bitWidth (k : ℕ) : ℕ := Nat.clog 2 k + 1

/-- `bitWidth k` is strictly positive for every `k : ℕ`. -/
theorem bitWidth_pos (k : ℕ) : 0 < bitWidth k := Nat.succ_pos _

/-- Every `i : Fin k` satisfies `i.val < 2 ^ bitWidth k`. -/
theorem fin_val_lt_two_pow_bitWidth {k : ℕ} (i : Fin k) : i.val < 2 ^ bitWidth k := by
  have hle : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by omega) k
  have hpow : 2 ^ Nat.clog 2 k ≤ 2 ^ bitWidth k :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  omega

/-- Per-bracket binary encoding homomorphism from `Bracket k` into `List (Bracket 2)`:
`openB i` pushes the `m` bits of `i` in order, and `closeB i` pops them in reverse order. -/
def encodeBracketKTo2 (m k : ℕ) : Bracket k → List (Bracket 2)
  | Sum.inl i => (natToBits m i.val).map openB
  | Sum.inr i => (natToBits m i.val).reverse.map closeB

/-- Word-level fixed-length binary bracket encoding `List (Bracket k) → List (Bracket 2)`. -/
def encodeKTo2 (k : ℕ) (w : List (Bracket k)) : List (Bracket 2) :=
  homWord (encodeBracketKTo2 (bitWidth k) k) w

/-- Every encoded bracket has length exactly `m`. -/
@[simp] theorem encodeBracketKTo2_length (m k : ℕ) (b : Bracket k) :
    (encodeBracketKTo2 m k b).length = m := by
  cases b <;> simp [encodeBracketKTo2]

/-- Stack-level encoding lifting a `Fin k` stack to a `Fin 2` stack. -/
def encodeStack (m k : ℕ) (s : List (Fin k)) : List (Fin 2) :=
  s.flatMap fun i => (natToBits m i.val).reverse

/-- Pushing a list of open brackets prepends their reversal onto the Dyck stack. -/
theorem dyckRun_map_openB {k : ℕ} (bs : List (Fin k)) (s : List (Fin k)) :
    dyckRun (some s) (bs.map openB) = some (bs.reverse ++ s) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, dyckRun, List.foldl_cons, dyckStep, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    exact ih (b :: s)

/-- Popping a list of close brackets matches an exact prefix of the Dyck stack. -/
theorem dyckRun_map_closeB {k : ℕ} :
    ∀ (bs s : List (Fin k)),
      dyckRun (some s) (bs.map closeB) =
        if bs.length ≤ s.length ∧ s.take bs.length = bs then some (s.drop bs.length) else none := by
  intro bs
  induction bs with
  | nil => intro s; simp [dyckRun]
  | cons b bs ih =>
    intro s
    cases s with
    | nil => simp [dyckRun, dyckStep]
    | cons a s' =>
      simp only [List.map_cons, dyckRun, List.foldl_cons, dyckStep, List.length_cons,
        Nat.succ_le_succ_iff, List.take_succ_cons, List.cons.injEq, List.drop_succ_cons]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, true_and]
        exact ih s'
      · simp only [hab, ↓reduceIte, foldl_dyckStep_none, false_and, and_false]

/-- Operational stack simulation invariant: running `dyckRun` on `encodeKTo2 k w` from the
encoded stack `encodeStack m k s` produces the encoded result of `dyckRun (some s) w`. -/
theorem dyckRun_encodeKTo2 {k : ℕ} (w : List (Bracket k)) :
    ∀ s : Option (List (Fin k)),
      dyckRun (s.map (encodeStack (bitWidth k) k)) (encodeKTo2 k w) =
        (dyckRun s w).map (encodeStack (bitWidth k) k) := by
  induction w with
  | nil => intro s; rfl
  | cons b w ih =>
    intro s
    have hsplit : encodeKTo2 k (b :: w) = encodeBracketKTo2 (bitWidth k) k b ++ encodeKTo2 k w := rfl
    rw [hsplit, dyckRun_append]
    cases s with
    | none =>
      simp only [Option.map_none, dyckRun, List.foldl_cons, dyckStep, foldl_dyckStep_none]
    | some stk =>
      simp only [Option.map_some]
      cases b with
      | inl i =>
        have hstep : dyckRun (some (encodeStack (bitWidth k) k stk))
            (encodeBracketKTo2 (bitWidth k) k (openB i)) =
            some (encodeStack (bitWidth k) k (i :: stk)) := by
          simp only [encodeBracketKTo2, dyckRun_map_openB, encodeStack, List.flatMap_cons]
        rw [hstep]
        exact ih (some (i :: stk))
      | inr i =>
        cases stk with
        | nil =>
          have hstep : dyckRun (some (encodeStack (bitWidth k) k []))
              (encodeBracketKTo2 (bitWidth k) k (closeB i)) = none := by
            simp only [encodeBracketKTo2, dyckRun_map_closeB, encodeStack, List.flatMap_nil,
              List.length_reverse, natToBits_length, List.length_nil]
            have hpos : ¬ bitWidth k ≤ 0 := by have := bitWidth_pos k; omega
            simp [hpos]
          rw [hstep]
          exact ih none
        | cons j stk' =>
          have hstep : dyckRun (some (encodeStack (bitWidth k) k (j :: stk')))
              (encodeBracketKTo2 (bitWidth k) k (closeB i)) =
              (dyckStep (some (j :: stk')) (closeB i)).map (encodeStack (bitWidth k) k) := by
            simp only [encodeBracketKTo2, dyckRun_map_closeB, encodeStack, List.flatMap_cons,
              List.length_reverse, natToBits_length, List.length_append, Nat.le_add_right,
              true_and, dyckStep]
            have htake : ((natToBits (bitWidth k) j.val).reverse ++
                stk'.flatMap (fun x => (natToBits (bitWidth k) x.val).reverse)).take (bitWidth k) =
                (natToBits (bitWidth k) j.val).reverse := by
              rw [List.take_append_of_le_length (by simp)]
              simp
            have hdrop : ((natToBits (bitWidth k) j.val).reverse ++
                stk'.flatMap (fun x => (natToBits (bitWidth k) x.val).reverse)).drop (bitWidth k) =
                stk'.flatMap (fun x => (natToBits (bitWidth k) x.val).reverse) := by
              rw [List.drop_append_of_le_length (by simp)]
              simp
            rw [htake, hdrop]
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, Option.map_some]
              rfl
            · have hne : (natToBits (bitWidth k) j.val).reverse ≠
                  (natToBits (bitWidth k) i.val).reverse := by
                intro hrev
                apply hji
                apply Fin.ext
                exact natToBits_injective (fin_val_lt_two_pow_bitWidth j)
                  (fin_val_lt_two_pow_bitWidth i) (List.reverse_injective hrev)
              simp [hji, hne]
          rw [hstep]
          exact ih (dyckStep (some (j :: stk')) (closeB i))

/-- **Exact `Dyck_k ↔ Dyck_2` Equivalence (`dyck_k_iff_encodeKTo2_dyck2`):**
A bracket word `w` lies in `Dyck_k` iff its binary bracket encoding `encodeKTo2 k w` lies in
`Dyck_2`. -/
theorem dyck_k_iff_encodeKTo2_dyck2 (k : ℕ) (w : List (Bracket k)) :
    Dyck k w ↔ Dyck 2 (encodeKTo2 k w) := by
  rw [dyck_grammar_iff_stack, dyck_grammar_iff_stack]
  have h := dyckRun_encodeKTo2 (k := k) w (some [])
  simp only [Option.map_some, encodeStack, List.flatMap_nil] at h
  change dyckRun (some []) w = some [] ↔ dyckRun (some []) (encodeKTo2 k w) = some []
  rw [h]
  cases hres : dyckRun (some []) w with
  | none => simp
  | some stk =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro henc
      cases stk with
      | nil => rfl
      | cons i stk' =>
        exfalso
        have hlen := congrArg List.length henc
        simp only [encodeStack, List.flatMap_cons, List.length_append, List.length_reverse,
          natToBits_length, List.length_nil] at hlen
        unfold bitWidth at hlen
        omega

/-- **Exact Inverse-Homomorphism Identity (`dyck_k_eq_preimage_dyck2`):**
`DyckLang k` is literally the preimage of `DyckLang 2` under the fixed-length binary bracket
homomorphism `encodeKTo2 k`. -/
theorem dyck_k_eq_preimage_dyck2 (k : ℕ) :
    DyckLang k = encodeKTo2 k ⁻¹' DyckLang 2 := by
  ext w
  exact dyck_k_iff_encodeKTo2_dyck2 k w

/-- Decodes a single `bitWidth k`-length block of `Bracket 2` symbols back to a `Bracket k`,
returning `none` if the block is malformed or out of range. -/
def decodeBlockK (k : ℕ) (blk : List (Bracket 2)) : Option (Bracket k) :=
  if blk.length = bitWidth k then
    if blk.all (fun | Sum.inl _ => true | Sum.inr _ => false) then
      let bits := blk.filterMap fun | Sum.inl b => some b | Sum.inr _ => none
      let n := bitsToNat bits
      if h : n < k then some (openB ⟨n, h⟩) else none
    else if blk.all (fun | Sum.inr _ => true | Sum.inl _ => false) then
      let bits := blk.filterMap fun | Sum.inr b => some b | Sum.inl _ => none
      let n := bitsToNat bits.reverse
      if h : n < k then some (closeB ⟨n, h⟩) else none
    else none
  else none

/-- `decodeBlockK k` is a left inverse to `encodeBracketKTo2 (bitWidth k) k`. -/
theorem decodeBlockK_encodeBracketKTo2 (k : ℕ) (b : Bracket k) :
    decodeBlockK k (encodeBracketKTo2 (bitWidth k) k b) = some b := by
  cases b with
  | inl i =>
    have hlen : (encodeBracketKTo2 (bitWidth k) k (openB i)).length = bitWidth k :=
      encodeBracketKTo2_length _ _ _
    have hall : (encodeBracketKTo2 (bitWidth k) k (openB i)).all
        (fun | Sum.inl _ => true | Sum.inr _ => false) = true := by
      simp [encodeBracketKTo2]
    have hfilt : (encodeBracketKTo2 (bitWidth k) k (openB i)).filterMap
        (fun | Sum.inl b => some b | Sum.inr _ => none) = natToBits (bitWidth k) i.val := by
      simp only [encodeBracketKTo2, List.filterMap_map]
      induction natToBits (bitWidth k) i.val with
      | nil => rfl
      | cons x xs ih => simp
    unfold decodeBlockK
    simp only [hlen, ↓reduceIte, hall, hfilt,
      bitsToNat_natToBits_of_lt (fin_val_lt_two_pow_bitWidth i), i.isLt, ↓reduceDIte]
  | inr i =>
    have hlen : (encodeBracketKTo2 (bitWidth k) k (closeB i)).length = bitWidth k :=
      encodeBracketKTo2_length _ _ _
    have hall1 : (encodeBracketKTo2 (bitWidth k) k (closeB i)).all
        (fun | Sum.inl _ => true | Sum.inr _ => false) = false := by
      have hne : natToBits (bitWidth k) i.val ≠ [] := by
        intro h
        have hl := congrArg List.length h
        simp only [natToBits_length, List.length_nil] at hl
        have := bitWidth_pos k; omega
      cases hr : (natToBits (bitWidth k) i.val).reverse with
      | nil => exact (hne (List.reverse_eq_nil_iff.mp hr)).elim
      | cons x xs => simp [encodeBracketKTo2, closeB, hr]
    have hall2 : (encodeBracketKTo2 (bitWidth k) k (closeB i)).all
        (fun | Sum.inr _ => true | Sum.inl _ => false) = true := by
      simp [encodeBracketKTo2]
    have hfilt : (encodeBracketKTo2 (bitWidth k) k (closeB i)).filterMap
        (fun | Sum.inr b => some b | Sum.inl _ => none) =
        (natToBits (bitWidth k) i.val).reverse := by
      simp only [encodeBracketKTo2, List.filterMap_map]
      induction (natToBits (bitWidth k) i.val).reverse with
      | nil => rfl
      | cons x xs ih => simp
    unfold decodeBlockK
    simp only [hlen, ↓reduceIte, hall1, Bool.false_eq_true, hall2, hfilt, List.reverse_reverse,
      bitsToNat_natToBits_of_lt (fin_val_lt_two_pow_bitWidth i), i.isLt, ↓reduceDIte]

/-- Soundness of `decodeBlockK`: if `decodeBlockK k blk = some b`, then `blk` equals the
canonical encoding `encodeBracketKTo2 (bitWidth k) k b`. -/
theorem decodeBlockK_sound {k : ℕ} {blk : List (Bracket 2)} {b : Bracket k}
    (h : decodeBlockK k blk = some b) :
    blk = encodeBracketKTo2 (bitWidth k) k b := by
  have hbits_eq : ∀ (m : ℕ) (bits : List (Fin 2)),
      bits.length = m → natToBits m (bitsToNat bits) = bits := by
    intro m
    induction m with
    | zero => intro bits hl; exact (List.length_eq_zero_iff.mp hl).symm
    | succ m ih =>
      intro bits hl
      cases bits with
      | nil => simp at hl
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [bitsToNat, natToBits]
        have hmod : (x.val + 2 * bitsToNat xs) % 2 = x.val := by
          have := x.isLt; omega
        have hdiv : (x.val + 2 * bitsToNat xs) / 2 = bitsToNat xs := by
          have := x.isLt; omega
        simp only [hmod, hdiv, ih xs hl]
        fin_cases x <;> rfl
  unfold decodeBlockK at h
  by_cases hlen : blk.length = bitWidth k
  · simp only [hlen, ↓reduceIte] at h
    by_cases hall1 : blk.all (fun | Sum.inl _ => true | Sum.inr _ => false) = true
    · simp only [hall1, ↓reduceIte] at h
      by_cases hlt1 : bitsToNat (blk.filterMap fun | Sum.inl b => some b | Sum.inr _ => none) < k
      · simp only [hlt1, ↓reduceDIte, Option.some.injEq] at h
        subst h
        have hmap : blk = (blk.filterMap fun | Sum.inl x => some x | Sum.inr _ => none).map openB := by
          clear hlen hlt1
          induction blk with
          | nil => rfl
          | cons c cs ih =>
            cases c with
            | inl x =>
              simp only [List.all_cons, Bool.true_and] at hall1
              exact congrArg (Sum.inl x :: ·) (ih hall1)
            | inr _ => cases hall1
        have hfl : (blk.filterMap fun | Sum.inl x => some x | Sum.inr _ => none).length =
            bitWidth k := by
          have := congrArg List.length hmap
          simpa [List.length_map, hlen] using this.symm
        simp only [encodeBracketKTo2]
        rw [hbits_eq (bitWidth k) _ hfl]
        exact hmap
      · simp only [hlt1, ↓reduceDIte, reduceCtorEq] at h
    · have hall1f : blk.all (fun | Sum.inl _ => true | Sum.inr _ => false) = false :=
        Bool.eq_false_iff.mpr hall1
      simp only [hall1f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hall2 : blk.all (fun | Sum.inr _ => true | Sum.inl _ => false) = true
      · simp only [hall2, ↓reduceIte] at h
        by_cases hlt2 : bitsToNat
            (blk.filterMap fun | Sum.inr b => some b | Sum.inl _ => none).reverse < k
        · simp only [hlt2, ↓reduceDIte, Option.some.injEq] at h
          subst h
          have hmap : blk =
              (blk.filterMap fun | Sum.inr x => some x | Sum.inl _ => none).map closeB := by
            clear hlen hall1 hall1f hlt2
            induction blk with
            | nil => rfl
            | cons c cs ih =>
              cases c with
              | inl _ => cases hall2
              | inr x =>
                simp only [List.all_cons, Bool.true_and] at hall2
                exact congrArg (Sum.inr x :: ·) (ih hall2)
          have hfl : (blk.filterMap fun | Sum.inr x => some x | Sum.inl _ => none).reverse.length =
              bitWidth k := by
            have := congrArg List.length hmap
            simpa [List.length_reverse, List.length_map, hlen] using this.symm
          simp only [encodeBracketKTo2]
          rw [hbits_eq (bitWidth k) _ hfl, List.reverse_reverse]
          exact hmap
        · simp only [hlt2, ↓reduceDIte, reduceCtorEq] at h
      · have hall2f : blk.all (fun | Sum.inr _ => true | Sum.inl _ => false) = false :=
          Bool.eq_false_iff.mpr hall2
        simp only [hall2f, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · simp only [hlen, ↓reduceIte, reduceCtorEq] at h

/-- Decodes a full `Bracket 2` word in `bitWidth k`-sized blocks back into a `List (Bracket k)`. -/
def decode2ToK (k : ℕ) : List (Bracket 2) → Option (List (Bracket k))
  | [] => some []
  | u =>
      if bitWidth k ≤ u.length then
        match decodeBlockK k (u.take (bitWidth k)), decode2ToK k (u.drop (bitWidth k)) with
        | some b, some rest => some (b :: rest)
        | _, _ => none
      else none
termination_by u => u.length
decreasing_by
  simp only [List.length_drop]
  have hpos := bitWidth_pos k
  omega

/-- `decode2ToK k` is a left inverse to `encodeKTo2 k`. -/
theorem decode2ToK_encodeKTo2 (k : ℕ) (w : List (Bracket k)) :
    decode2ToK k (encodeKTo2 k w) = some w := by
  induction w with
  | nil => simp [encodeKTo2, decode2ToK]
  | cons b w ih =>
    have hlen : (encodeBracketKTo2 (bitWidth k) k b).length = bitWidth k :=
      encodeBracketKTo2_length _ _ _
    have hne : encodeKTo2 k (b :: w) ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp only [encodeKTo2, homWord_cons, List.length_append, hlen, List.length_nil] at hl
      have := bitWidth_pos k; omega
    cases hu : encodeKTo2 k (b :: w) with
    | nil => exact (hne hu).elim
    | cons c cs =>
      unfold decode2ToK
      have hle : bitWidth k ≤ (c :: cs).length := by
        rw [← hu]; simp [encodeKTo2, hlen]
      simp only [hle, ↓reduceIte]
      have htake : (c :: cs).take (bitWidth k) = encodeBracketKTo2 (bitWidth k) k b := by
        rw [← hu]; simp only [encodeKTo2, homWord_cons]
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : (c :: cs).drop (bitWidth k) = encodeKTo2 k w := by
        rw [← hu]; simp only [encodeKTo2, homWord_cons]
        rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
          List.nil_append]
      rw [htake, hdrop, decodeBlockK_encodeBracketKTo2, ih]

/-- `encodeKTo2 k` is injective on `List (Bracket k)`. -/
theorem encodeKTo2_injective (k : ℕ) : Function.Injective (encodeKTo2 k) := by
  intro w₁ w₂ h
  have := congrArg (decode2ToK k) h
  rw [decode2ToK_encodeKTo2, decode2ToK_encodeKTo2] at this
  exact Option.some.inj this

/-- Soundness of `decode2ToK k`: whenever `decode2ToK k u = some w`, `u = encodeKTo2 k w`. -/
theorem decode2ToK_sound (k : ℕ) :
    ∀ (u : List (Bracket 2)) (w : List (Bracket k)),
      decode2ToK k u = some w → u = encodeKTo2 k w := by
  intro u
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | h n ih =>
    intro w hdec
    cases u with
    | nil =>
      simp only [decode2ToK, Option.some.injEq] at hdec
      subst hdec; rfl
    | cons c cs =>
      unfold decode2ToK at hdec
      split_ifs at hdec with hle
      · cases hb : decodeBlockK k ((c :: cs).take (bitWidth k)) with
        | none => simp [hb] at hdec
        | some b =>
          cases hr : decode2ToK k ((c :: cs).drop (bitWidth k)) with
          | none => simp [hb, hr] at hdec
          | some rest =>
            simp only [hb, hr, Option.some.injEq] at hdec
            subst hdec
            have hbl := decodeBlockK_sound hb
            have hpos := bitWidth_pos k
            have hlt : ((c :: cs).drop (bitWidth k)).length < n := by
              rw [← hn, List.length_drop]; omega
            have hrest := ih _ hlt _ rfl rest hr
            calc
              c :: cs = (c :: cs).take (bitWidth k) ++ (c :: cs).drop (bitWidth k) :=
                (List.take_append_drop _ _).symm
              _ = encodeBracketKTo2 (bitWidth k) k b ++ encodeKTo2 k rest := by rw [hbl, hrest]
              _ = encodeKTo2 k (b :: rest) := rfl

/-- Finite buffer of strictly fewer than `m` `Bracket 2` symbols. -/
abbrev BlockBuf (m : ℕ) := { l : List (Bracket 2) // l.length < m }

instance blockBufFintype (m : ℕ) : Fintype (BlockBuf m) := by
  let e : BlockBuf m ≃ (Σ len : Fin m, Fin len.val → Bracket 2) :=
    { toFun := fun ⟨l, hl⟩ => ⟨⟨l.length, hl⟩, fun i => l[i.val]'i.isLt⟩
      invFun := fun ⟨len, f⟩ => ⟨List.ofFn f, by simp [len.isLt]⟩
      left_inv := fun ⟨l, hl⟩ => by
        apply Subtype.ext
        exact List.ofFn_getElem
      right_inv := fun ⟨len, f⟩ => by
        refine Sigma.ext ?_ ?_
        · apply Fin.ext; simp
        · refine Function.hfunext (by simp) ?_
          intro a b hab
          have hfin : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) (x : Fin n₁) (y : Fin n₂),
              HEq x y → x.val = y.val := by
            rintro _ _ rfl _ _ h; exact congrArg Fin.val (eq_of_heq h)
          have hval : a.val = b.val := hfin (by simp) a b hab
          have hlt : a.val < len.val := hval ▸ b.isLt
          have hget : (List.ofFn f)[a.val]'a.isLt = f ⟨a.val, hlt⟩ := List.getElem_ofFn a.isLt
          change HEq ((List.ofFn f)[a.val]'a.isLt) (f b)
          rw [hget]
          exact heq_of_eq (congrArg f (Fin.ext hval)) }
  exact Fintype.ofEquiv _ e.symm

/-- Deterministic block-buffering DFA recognizing `encodeKTo2 k '' M.accepts` over `Bracket 2`. -/
def blockEncodeDFA (k : ℕ) {Q : Type} (M : DFA (Bracket k) Q) :
    DFA (Bracket 2) (Option (Q × BlockBuf (bitWidth k))) where
  step := fun s c =>
    match s with
    | none => none
    | some (q, ⟨buf, _⟩) =>
        let buf' := buf ++ [c]
        if hlt : buf'.length < bitWidth k then
          some (q, ⟨buf', hlt⟩)
        else
          match decodeBlockK k buf' with
          | some b => some (M.step q b, ⟨[], bitWidth_pos k⟩)
          | none => none
  start := some (M.start, ⟨[], bitWidth_pos k⟩)
  accept := { s | ∃ q ∈ M.accept, s = some (q, ⟨[], bitWidth_pos k⟩) }

/-- The dead sink `none` is absorbing in `blockEncodeDFA k M`. -/
@[simp] theorem blockEncodeDFA_evalFrom_none (k : ℕ) {Q : Type} (M : DFA (Bracket k) Q)
    (u : List (Bracket 2)) :
    (blockEncodeDFA k M).evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Feeding a single valid block `encodeBracketKTo2 (bitWidth k) k b` from buffer `[]` advances
`blockEncodeDFA k M` cleanly from `some (q, [])` to `some (M.step q b, [])`. -/
theorem blockEncodeDFA_evalFrom_block (k : ℕ) {Q : Type} (M : DFA (Bracket k) Q)
    (q : Q) (b : Bracket k) :
    (blockEncodeDFA k M).evalFrom (some (q, ⟨[], bitWidth_pos k⟩))
      (encodeBracketKTo2 (bitWidth k) k b) =
      some (M.step q b, ⟨[], bitWidth_pos k⟩) := by
  have haux : ∀ (pref suf : List (Bracket 2)) (hp : pref.length < bitWidth k),
      pref ++ suf = encodeBracketKTo2 (bitWidth k) k b →
      suf ≠ [] →
      (blockEncodeDFA k M).evalFrom (some (q, ⟨pref, hp⟩)) suf =
        some (M.step q b, ⟨[], bitWidth_pos k⟩) := by
    intro pref suf
    induction suf generalizing pref with
    | nil => intro _ _ hne; exact (hne rfl).elim
    | cons c cs ih =>
      intro hp hEq _
      rw [DFA.evalFrom_cons]
      have htot : pref.length + (cs.length + 1) = bitWidth k := by
        have := congrArg List.length hEq
        simp only [List.length_append, List.length_cons, encodeBracketKTo2_length] at this
        exact this
      cases cs with
      | nil =>
        have hnot : ¬ (pref ++ [c]).length < bitWidth k := by
          simp only [List.length_append, List.length_singleton]
          simp only [List.length_nil, Nat.zero_add] at htot
          omega
        have hblk : pref ++ [c] = encodeBracketKTo2 (bitWidth k) k b := hEq
        have hstep : (blockEncodeDFA k M).step (some (q, ⟨pref, hp⟩)) c =
            some (M.step q b, ⟨[], bitWidth_pos k⟩) := by
          dsimp only [blockEncodeDFA]
          rw [dite_eq_right_of_eq_false (eq_false hnot), hblk, decodeBlockK_encodeBracketKTo2]
        rw [hstep, DFA.evalFrom_nil]
      | cons c' cs' =>
        have hlt : (pref ++ [c]).length < bitWidth k := by simp at htot ⊢; omega
        have hstep : (blockEncodeDFA k M).step (some (q, ⟨pref, hp⟩)) c =
            some (q, ⟨pref ++ [c], hlt⟩) := by
          simp only [blockEncodeDFA, hlt, ↓reduceDIte]
        rw [hstep]
        exact ih (pref ++ [c]) hlt (by simpa [List.append_assoc] using hEq) (by simp)
  have hne : encodeBracketKTo2 (bitWidth k) k b ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [encodeBracketKTo2_length, List.length_nil] at this
    have := bitWidth_pos k; omega
  exact haux [] (encodeBracketKTo2 (bitWidth k) k b) (bitWidth_pos k) rfl hne

/-- `blockEncodeDFA k M` accepts `u` iff `u = encodeKTo2 k w` for some `w ∈ M.accepts`. -/
theorem blockEncodeDFA_accepts (k : ℕ) {Q : Type} (M : DFA (Bracket k) Q) :
    (blockEncodeDFA k M).accepts = encodeKTo2 k '' M.accepts := by
  have hfwd : ∀ (u : List (Bracket 2)) (q : Q) (buf : BlockBuf (bitWidth k)) (q' : Q),
      (blockEncodeDFA k M).evalFrom (some (q, buf)) u =
        some (q', ⟨[], bitWidth_pos k⟩) →
      ∃ w : List (Bracket k), buf.1 ++ u = encodeKTo2 k w ∧ M.evalFrom q w = q' := by
    intro u
    induction u with
    | nil =>
      intro q ⟨buf, hbuf⟩ q' heval
      simp only [DFA.evalFrom_nil, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      exact ⟨[], rfl, rfl⟩
    | cons c u ih =>
      intro q ⟨buf, hbuf⟩ q' heval
      rw [DFA.evalFrom_cons] at heval
      dsimp only [blockEncodeDFA] at heval
      split_ifs at heval with hlt
      · obtain ⟨w, hw, hq⟩ := ih q ⟨buf ++ [c], hlt⟩ q' heval
        exact ⟨w, by simpa [List.append_assoc] using hw, hq⟩
      · cases hdec : decodeBlockK k (buf ++ [c]) with
        | none =>
          rw [hdec] at heval
          change (blockEncodeDFA k M).evalFrom none u = _ at heval
          rw [blockEncodeDFA_evalFrom_none] at heval
          cases heval
        | some b =>
          rw [hdec] at heval
          obtain ⟨w, hw, hq⟩ := ih (M.step q b) ⟨[], bitWidth_pos k⟩ q' heval
          have hblk := decodeBlockK_sound hdec
          refine ⟨b :: w, ?_, by simpa [DFA.evalFrom_cons] using hq⟩
          simp only [List.nil_append] at hw
          calc
            buf ++ c :: u = (buf ++ [c]) ++ u := by simp [List.append_assoc]
            _ = encodeBracketKTo2 (bitWidth k) k b ++ encodeKTo2 k w := by rw [hblk, hw]
            _ = encodeKTo2 k (b :: w) := rfl
  have hbwd : ∀ (w : List (Bracket k)) (q : Q),
      (blockEncodeDFA k M).evalFrom (some (q, ⟨[], bitWidth_pos k⟩)) (encodeKTo2 k w) =
        some (M.evalFrom q w, ⟨[], bitWidth_pos k⟩) := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons b w ih =>
      intro q
      simp only [encodeKTo2, homWord_cons, DFA.evalFrom_of_append, blockEncodeDFA_evalFrom_block,
        DFA.evalFrom_cons]
      exact ih (M.step q b)
  ext u
  rw [DFA.mem_accepts]
  change (∃ q' ∈ M.accept, (blockEncodeDFA k M).evalFrom (blockEncodeDFA k M).start u =
      some (q', ⟨[], bitWidth_pos k⟩)) ↔
    ∃ w, w ∈ M.accepts ∧ encodeKTo2 k w = u
  constructor
  · rintro ⟨q', hacc, heval⟩
    obtain ⟨w, hw, hq⟩ := hfwd u M.start ⟨[], bitWidth_pos k⟩ q' heval
    refine ⟨w, ?_, hw.symm⟩
    rw [DFA.mem_accepts]
    simpa [DFA.eval, hq] using hacc
  · rintro ⟨w, hacc, rfl⟩
    rw [DFA.mem_accepts] at hacc
    exact ⟨M.eval w, hacc, hbwd w M.start⟩

/-- **Encoded Regular Filter Preservation:** If `R` is regular over `Bracket k`, then
`encodeKTo2 k '' R` is regular over `Bracket 2`, and
`encodeKTo2 k '' (DyckLang k ⊓ R) = DyckLang 2 ⊓ (encodeKTo2 k '' R)`. -/
theorem encodeKTo2_inter_reg (k : ℕ) {R : Language (Bracket k)} (hR : R.IsRegular) :
    Language.IsRegular (encodeKTo2 k '' R) ∧
    (encodeKTo2 k '' (DyckLang k ⊓ R) : Language (Bracket 2)) =
      DyckLang 2 ⊓ (encodeKTo2 k '' R) := by
  obtain ⟨Q, hFinQ, M, rfl⟩ := hR
  refine ⟨⟨Option (Q × BlockBuf (bitWidth k)), inferInstance, blockEncodeDFA k M,
    blockEncodeDFA_accepts k M⟩, ?_⟩
  ext u
  change (∃ w, w ∈ DyckLang k ⊓ M.accepts ∧ encodeKTo2 k w = u) ↔
    u ∈ DyckLang 2 ∧ ∃ w, w ∈ M.accepts ∧ encodeKTo2 k w = u
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Language.mem_inf] at hw
    exact ⟨(dyck_k_iff_encodeKTo2_dyck2 k w).mp hw.1, w, hw.2, rfl⟩
  · rintro ⟨hdyck2, w, hM, rfl⟩
    refine ⟨w, ?_, rfl⟩
    rw [Language.mem_inf]
    exact ⟨(dyck_k_iff_encodeKTo2_dyck2 k w).mpr hdyck2, hM⟩

/-- **Flagship Theorem 2 (`cs63_universal_dyck2_reduction` — Universal 2-Bracket Chomsky–Schützenberger):**
Every context-free language `L : Language T` reduces to the single universal 2-bracket Dyck
language `DyckLang 2`:
1. **(Bimorphism / Inverse-Homomorphism Form):** There exist `k : ℕ`, a regular language
   `R : Language (Bracket k)`, and an erasing homomorphism `h : Bracket k → List T` such that
   `L = homWord h '' ((encodeKTo2 k) ⁻¹' DyckLang 2 ⊓ R)`.
2. **(Fixed-Block `Dyck_2 ∩ R'` Decoding Form):** With the regular language
   `R' := encodeKTo2 k '' R` over `Bracket 2`, a word `w` lies in `L` iff there exists
   `u ∈ DyckLang 2 ⊓ R'` whose fixed-block decoding `decode2ToK k u` projects via `homWord h` to `w`. -/
theorem cs63_universal_dyck2_reduction {T : Type} [DecidableEq T] {L : Language T} (hL : IsCFL L) :
    ∃ (k : ℕ) (R : Language (Bracket k)) (R' : Language (Bracket 2)) (h : Bracket k → List T),
      R.IsRegular ∧ R'.IsRegular ∧ IsErasingHom h ∧
      L = homWord h '' (encodeKTo2 k ⁻¹' DyckLang 2 ⊓ R) ∧
      (∀ w : List T, w ∈ L ↔
        ∃ u ∈ DyckLang 2 ⊓ R', (decode2ToK k u).map (homWord h) = some w) := by
  obtain ⟨k, R, h, hR, herase, hEq⟩ := (cs63_chomsky_schutzenberger_representation L).mp hL
  obtain ⟨hR', hImg⟩ := encodeKTo2_inter_reg k hR
  refine ⟨k, R, encodeKTo2 k '' R, h, hR, hR', herase, ?_, ?_⟩
  · rw [← dyck_k_eq_preimage_dyck2 k]; exact hEq
  · intro w
    rw [hEq]
    change (∃ x, x ∈ DyckLang k ⊓ R ∧ homWord h x = w) ↔
      ∃ u ∈ DyckLang 2 ⊓ (encodeKTo2 k '' R), (decode2ToK k u).map (homWord h) = some w
    rw [← hImg]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨encodeKTo2 k x, ⟨x, hx, rfl⟩, by rw [decode2ToK_encodeKTo2]; rfl⟩
    · rintro ⟨u, ⟨x, hx, rfl⟩, hdec⟩
      rw [decode2ToK_encodeKTo2] at hdec
      exact ⟨x, hx, Option.some.inj hdec⟩

/-- **Alphabet-Size Sharpness for Direct Erasing Homomorphisms out of `Bracket 2`:**
Every letter appearing in `homWord h u` for an erasing homomorphism `h : Bracket 2 → List T`
must belong to the finite image `{ a | ∃ b : Bracket 2, h b = [a] }` of cardinality at most `4`.
Thus direct erasing homomorphisms from `Dyck_2 ∩ R'` cannot cover alphabets of size `> 4`
without the inverse homomorphism `encodeKTo2` (or enlarging the bracket alphabet). -/
theorem dyck2_erasing_hom_alphabet_cap {T : Type} [DecidableEq T]
    (h : Bracket 2 → List T) (herase : IsErasingHom h) :
    ∃ S : Finset T, S.card ≤ 4 ∧
      ∀ (u : List (Bracket 2)) (a : T), a ∈ homWord h u → a ∈ S := by
  let allOut : List T := h (openB 0) ++ h (openB 1) ++ h (closeB 0) ++ h (closeB 1)
  refine ⟨allOut.toFinset, ?_, ?_⟩
  · have hlen : allOut.length ≤ 4 := by
      have h0 := herase (openB 0)
      have h1 := herase (openB 1)
      have h2 := herase (closeB 0)
      have h3 := herase (closeB 1)
      simp only [allOut, List.length_append]
      omega
    exact (List.toFinset_card_le allOut).trans hlen
  · intro u a ha
    simp only [homWord, List.mem_flatMap] at ha
    obtain ⟨b, _, hab⟩ := ha
    rw [List.mem_toFinset]
    simp only [allOut, List.mem_append]
    cases b with
    | inl i =>
      rcases i with ⟨_ | _ | n, hi⟩
      · exact Or.inl (Or.inl (Or.inl hab))
      · exact Or.inl (Or.inl (Or.inr hab))
      · omega
    | inr i =>
      rcases i with ⟨_ | _ | n, hi⟩
      · exact Or.inl (Or.inr hab)
      · exact Or.inr hab
      · omega

/-! ## Section 3: Flagship Theorem 3 — Sharpness Contrasts & Kernel-Verified Witnesses -/

/-! ### 3A. Sharpness Contrast 1: `Dyck_1` Non-Regularity & Unary Counter vs. `Dyck_2` Palindromes -/

/-- Pushing `n` opening brackets `openB 0` followed by `m` closing brackets `closeB 0` reduces
to `some []` iff `n = m`. -/
theorem dyckReduce_replicate_open_close (n m : ℕ) :
    dyckReduce (k := 1) (List.replicate n (openB (0 : Fin 1)) ++
      List.replicate m (closeB (0 : Fin 1))) = some [] ↔ n = m := by
  have h1 : dyckRun (some []) (List.replicate n (openB (0 : Fin 1))) =
      some (List.replicate n (0 : Fin 1)) := by
    have hr : List.replicate n (openB (0 : Fin 1)) = (List.replicate n (0 : Fin 1)).map openB := by
      simp
    rw [hr, dyckRun_map_openB]
    simp
  have h2 : List.replicate m (closeB (0 : Fin 1)) = (List.replicate m (0 : Fin 1)).map closeB := by
    simp
  rw [dyckReduce, dyckRun_append, h1, h2, dyckRun_map_closeB]
  simp only [List.length_replicate]
  by_cases hle : m ≤ n
  · have htake : (List.replicate n (0 : Fin 1)).take m = List.replicate m (0 : Fin 1) := by
      simp [List.take_replicate, Nat.min_eq_left hle]
    simp only [hle, htake, and_self, ↓reduceIte, Option.some.injEq, List.drop_replicate,
      List.replicate_eq_nil_iff]
    omega
  · have hnot : ¬ (m ≤ n ∧ (List.replicate n (0 : Fin 1)).take m = List.replicate m 0) :=
      fun h => hle h.1
    simp only [hnot, ↓reduceIte, reduceCtorEq, false_iff]
    omega

/-- **Sharpness Contrast 1a (`dyck1_nonregular`):** `Dyck_1` is not regular (Myhill–Nerode
pigeonhole on the infinite distinguishing family `{ (_0^n }`). -/
theorem dyck1_nonregular : ¬ (DyckLang 1).IsRegular := by
  rintro ⟨Q, hFinQ, M, hEq⟩
  let f : Fin (Fintype.card Q + 1) → Q := fun n => M.eval (List.replicate n.val (openB (0 : Fin 1)))
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi_mem : List.replicate i.val (openB (0 : Fin 1)) ++
      List.replicate i.val (closeB (0 : Fin 1)) ∈ M.accepts := by
    rw [hEq]
    exact (dyck_grammar_iff_stack _).mpr ((dyckReduce_replicate_open_close i.val i.val).mpr rfl)
  have hj_mem : List.replicate j.val (openB (0 : Fin 1)) ++
      List.replicate i.val (closeB (0 : Fin 1)) ∈ M.accepts := by
    rw [DFA.mem_accepts] at hi_mem ⊢
    rw [DFA.eval, DFA.evalFrom_of_append] at hi_mem ⊢
    change M.evalFrom (f j) (List.replicate i.val (closeB (0 : Fin 1))) ∈ M.accept
    rw [← hfeq]
    exact hi_mem
  rw [hEq] at hj_mem
  have hred := (dyck_grammar_iff_stack _).mp hj_mem
  exact hne_val ((dyckReduce_replicate_open_close j.val i.val).mp hred).symm

/-- Unary counter characterization of `Dyck_1`: stack height equals `count (openB 0) - count (closeB 0)`
and every prefix maintains `#open ≥ #close`. -/
theorem dyck1_counter_characterization (w : List (Bracket 1)) :
    Dyck 1 w ↔
      (∀ p s, p ++ s = w → p.count (closeB 0) ≤ p.count (openB 0)) ∧
      w.count (openB 0) = w.count (closeB 0) := by
  have hco : ∀ l : List (Bracket 1),
      (openB (0 : Fin 1) :: l).count (openB 0) = l.count (openB 0) + 1 ∧
      (openB (0 : Fin 1) :: l).count (closeB 0) = l.count (closeB 0) := fun l => by
    have h1 : (openB (0 : Fin 1) == openB 0) = true := rfl
    have h2 : (openB (0 : Fin 1) == closeB 0) = false := rfl
    simp [List.count_cons, h1, h2]
  have hcc : ∀ l : List (Bracket 1),
      (closeB (0 : Fin 1) :: l).count (openB 0) = l.count (openB 0) ∧
      (closeB (0 : Fin 1) :: l).count (closeB 0) = l.count (closeB 0) + 1 := fun l => by
    have h1 : (closeB (0 : Fin 1) == openB 0) = false := rfl
    have h2 : (closeB (0 : Fin 1) == closeB 0) = true := rfl
    simp [List.count_cons, h1, h2]
  classical
  have hrun : ∀ (u : List (Bracket 1)) (n : ℕ),
      dyckRun (some (List.replicate n (0 : Fin 1))) u =
        if ∀ p s, p ++ s = u → p.count (closeB 0) ≤ n + p.count (openB 0) then
          some (List.replicate (n + u.count (openB 0) - u.count (closeB 0)) (0 : Fin 1))
        else none := by
    intro u
    induction u with
    | nil => intro n; simp [dyckRun]
    | cons b u ih =>
      intro n
      cases b with
      | inl i =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hstep : dyckStep (some (List.replicate n (0 : Fin 1))) (openB 0) =
            some (List.replicate (n + 1) (0 : Fin 1)) := by
          simp [dyckStep, List.replicate_succ]
        change dyckRun (dyckStep (some (List.replicate n (0 : Fin 1))) (openB 0)) u = _
        rw [hstep, ih (n + 1)]
        have hiff : (∀ p s, p ++ s = u → p.count (closeB 0) ≤ n + 1 + p.count (openB 0)) ↔
            (∀ p s, p ++ s = openB (0 : Fin 1) :: u →
              p.count (closeB 0) ≤ n + p.count (openB 0)) := by
          constructor
          · intro h p s hps
            cases p with
            | nil => simp
            | cons c p' =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj hps
              have h1 := h p' s rfl
              have ⟨ho, hc⟩ := hco p'
              omega
          · intro h p s hps
            have h1 := h (openB 0 :: p) s (by simp [hps])
            have ⟨ho, hc⟩ := hco p
            omega
        by_cases hcond : ∀ p s, p ++ s = u → p.count (closeB 0) ≤ n + 1 + p.count (openB 0)
        · have hcond' := hiff.mp hcond
          rw [ite_eq_left_iff.mpr (fun hn => (hn hcond).elim),
            ite_eq_left_iff.mpr (fun hn => (hn hcond').elim)]
          have ⟨ho, hc⟩ := hco u
          congr 2
          change n + 1 + u.count (openB 0) - u.count (closeB 0) =
            n + (openB 0 :: u).count (openB 0) - (openB 0 :: u).count (closeB 0)
          rw [ho, hc]; omega
        · have hcond' : ¬ ∀ p s, p ++ s = openB (0 : Fin 1) :: u →
              p.count (closeB 0) ≤ n + p.count (openB 0) := fun hc => hcond (hiff.mpr hc)
          rw [ite_eq_right_iff.mpr (fun hc => (hcond hc).elim),
            ite_eq_right_iff.mpr (fun hc => (hcond' hc).elim)]
      | inr i =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        cases n with
        | zero =>
          change dyckRun (dyckStep (some (List.replicate 0 (0 : Fin 1))) (closeB 0)) u = _
          have hstep : dyckStep (some (List.replicate 0 (0 : Fin 1))) (closeB 0) = none := rfl
          rw [hstep, dyckRun_none]
          have hbad : ¬ ∀ p s, p ++ s = closeB (0 : Fin 1) :: u →
              p.count (closeB 0) ≤ 0 + p.count (openB 0) := by
            intro h
            have h1 := h [closeB 0] u rfl
            have ⟨ho, hc⟩ := hcc []
            simp only [List.count_nil] at ho hc
            omega
          rw [ite_eq_right_iff.mpr (fun hc => (hbad hc).elim)]
        | succ n =>
          have hstep : dyckStep (some (List.replicate (n + 1) (0 : Fin 1))) (closeB 0) =
              some (List.replicate n (0 : Fin 1)) := by
            simp [dyckStep, List.replicate_succ]
          change dyckRun (dyckStep (some (List.replicate (n + 1) (0 : Fin 1))) (closeB 0)) u = _
          rw [hstep, ih n]
          have hiff : (∀ p s, p ++ s = u → p.count (closeB 0) ≤ n + p.count (openB 0)) ↔
              (∀ p s, p ++ s = closeB (0 : Fin 1) :: u →
                p.count (closeB 0) ≤ n + 1 + p.count (openB 0)) := by
            constructor
            · intro h p s hps
              cases p with
              | nil => simp
              | cons c p' =>
                obtain ⟨rfl, rfl⟩ := List.cons.inj hps
                have h1 := h p' s rfl
                have ⟨ho, hc⟩ := hcc p'
                omega
            · intro h p s hps
              have h1 := h (closeB 0 :: p) s (by simp [hps])
              have ⟨ho, hc⟩ := hcc p
              omega
          by_cases hcond : ∀ p s, p ++ s = u → p.count (closeB 0) ≤ n + p.count (openB 0)
          · have hcond' := hiff.mp hcond
            rw [ite_eq_left_iff.mpr (fun hn => (hn hcond).elim),
              ite_eq_left_iff.mpr (fun hn => (hn hcond').elim)]
            have ⟨ho, hc⟩ := hcc u
            congr 2
            change n + u.count (openB 0) - u.count (closeB 0) =
              n + 1 + (closeB 0 :: u).count (openB 0) - (closeB 0 :: u).count (closeB 0)
            rw [ho, hc]; omega
          · have hcond' : ¬ ∀ p s, p ++ s = closeB (0 : Fin 1) :: u →
                p.count (closeB 0) ≤ n + 1 + p.count (openB 0) := fun hc => hcond (hiff.mpr hc)
            rw [ite_eq_right_iff.mpr (fun hc => (hcond hc).elim),
              ite_eq_right_iff.mpr (fun hc => (hcond' hc).elim)]
  rw [dyck_grammar_iff_stack, dyckReduce]
  have h0 := hrun w 0
  simp only [List.replicate_zero, Nat.zero_add] at h0
  rw [h0]
  by_cases hcond : ∀ p s, p ++ s = w → p.count (closeB 0) ≤ p.count (openB 0)
  · rw [ite_eq_left_iff.mpr (fun hn => (hn hcond).elim)]
    simp only [Option.some.injEq, List.replicate_eq_nil_iff]
    have htot := hcond w [] (List.append_nil w)
    exact ⟨fun h => ⟨hcond, by omega⟩, fun ⟨_, heq⟩ => by omega⟩
  · rw [ite_eq_right_iff.mpr (fun hc => (hcond hc).elim)]
    exact ⟨by simp, fun h => (hcond h.1).elim⟩

/-- Even-length binary palindromes `{ v ++ v.reverse | v : List Bool }`. -/
def EvenPalindromes : Language Bool :=
  { w | ∃ v : List Bool, w = v ++ v.reverse }

/-- Homomorphism projecting `Bracket 2` symbols onto binary letters (`0 ↦ false`, `1 ↦ true`). -/
def palHom : Bracket 2 → List Bool
  | Sum.inl i => [decide (i = 1)]
  | Sum.inr i => [decide (i = 1)]

/-- 3-state DFA over `Bracket 2` accepting `(openB 0 | openB 1)* (closeB 0 | closeB 1)*`. -/
def palFilterDFA : DFA (Bracket 2) (Fin 3) where
  step := fun q b =>
    match q.val, b with
    | 0, Sum.inl _ => 0
    | 0, Sum.inr _ => 1
    | 1, Sum.inr _ => 1
    | _, _ => 2
  start := 0
  accept := { q | q = 0 ∨ q = 1 }

/-- Evaluating `palFilterDFA` on a sequence of opening brackets stays at state `0`. -/
theorem palFilterDFA_evalFrom_opens (bs : List (Fin 2)) :
    palFilterDFA.evalFrom 0 (bs.map openB) = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [DFA.evalFrom_cons, palFilterDFA, openB] using ih

/-- Evaluating `palFilterDFA` on closing brackets from state `0` or `1` lands in `{0, 1}`. -/
theorem palFilterDFA_evalFrom_closes (bs : List (Fin 2)) :
    palFilterDFA.evalFrom 0 (bs.map closeB) ∈ palFilterDFA.accept ∧
    palFilterDFA.evalFrom 1 (bs.map closeB) ∈ palFilterDFA.accept := by
  induction bs with
  | nil => simp [palFilterDFA]
  | cons b bs ih =>
    simp only [List.map_cons, DFA.evalFrom_cons]
    have h0 : palFilterDFA.step 0 (closeB b) = 1 := rfl
    have h1 : palFilterDFA.step 1 (closeB b) = 1 := rfl
    rw [h0, h1]
    exact ⟨ih.2, ih.2⟩

/-- State `2` is an absorbing rejecting sink in `palFilterDFA`. -/
@[simp] theorem palFilterDFA_evalFrom_two (u : List (Bracket 2)) :
    palFilterDFA.evalFrom 2 u = 2 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Any word accepted by `palFilterDFA` consists of opening brackets followed by closing brackets. -/
theorem palFilterDFA_accepts_iff (u : List (Bracket 2)) :
    u ∈ palFilterDFA.accepts ↔
      ∃ (os cs : List (Fin 2)), u = os.map openB ++ cs.map closeB := by
  have h1 : ∀ (v : List (Bracket 2)),
      palFilterDFA.evalFrom 1 v ∈ palFilterDFA.accept → ∃ cs : List (Fin 2), v = cs.map closeB := by
    intro v
    induction v with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons b v ih =>
      intro hacc
      rw [DFA.evalFrom_cons] at hacc
      cases b with
      | inl i =>
        have hstep : palFilterDFA.step 1 (openB i) = 2 := rfl
        rw [hstep, palFilterDFA_evalFrom_two] at hacc
        simp [palFilterDFA] at hacc
      | inr i =>
        have hstep : palFilterDFA.step 1 (closeB i) = 1 := rfl
        rw [hstep] at hacc
        obtain ⟨cs, rfl⟩ := ih hacc
        exact ⟨i :: cs, rfl⟩
  have h0 : ∀ (v : List (Bracket 2)),
      palFilterDFA.evalFrom 0 v ∈ palFilterDFA.accept →
      ∃ (os cs : List (Fin 2)), v = os.map openB ++ cs.map closeB := by
    intro v
    induction v with
    | nil => intro _; exact ⟨[], [], rfl⟩
    | cons b v ih =>
      intro hacc
      rw [DFA.evalFrom_cons] at hacc
      cases b with
      | inl i =>
        have hstep : palFilterDFA.step 0 (openB i) = 0 := rfl
        rw [hstep] at hacc
        obtain ⟨os, cs, rfl⟩ := ih hacc
        exact ⟨i :: os, cs, rfl⟩
      | inr i =>
        have hstep : palFilterDFA.step 0 (closeB i) = 1 := rfl
        rw [hstep] at hacc
        obtain ⟨cs, rfl⟩ := h1 v hacc
        exact ⟨[], i :: cs, rfl⟩
  constructor
  · exact h0 u
  · rintro ⟨os, cs, rfl⟩
    rw [DFA.mem_accepts]
    change palFilterDFA.evalFrom 0 (os.map openB ++ cs.map closeB) ∈ palFilterDFA.accept
    rw [DFA.evalFrom_of_append, palFilterDFA_evalFrom_opens]
    exact (palFilterDFA_evalFrom_closes cs).1

private theorem homWord_palHom_map_openB (os : List (Fin 2)) :
    homWord palHom (os.map openB) = os.map (fun i => decide (i = 1)) := by
  induction os with
  | nil => rfl
  | cons i os ih =>
    change palHom (Sum.inl i) ++ homWord palHom (os.map openB) = decide (i = 1) :: _
    rw [ih]; rfl

private theorem homWord_palHom_map_closeB (cs : List (Fin 2)) :
    homWord palHom (cs.map closeB) = cs.map (fun i => decide (i = 1)) := by
  induction cs with
  | nil => rfl
  | cons i cs ih =>
    change palHom (Sum.inr i) ++ homWord palHom (cs.map closeB) = decide (i = 1) :: _
    rw [ih]; rfl

/-- **Sharpness Contrast 1b (`palindromes_eq_hom_dyck2_inter_reg`):** Even-length binary
palindromes equal `homWord palHom '' (DyckLang 2 ⊓ palFilterDFA.accepts)` and are therefore a CFL. -/
theorem palindromes_eq_hom_dyck2_inter_reg :
    EvenPalindromes = homWord palHom '' (DyckLang 2 ⊓ palFilterDFA.accepts) := by
  have hmap_rt : ∀ v : List Bool,
      (v.map fun b : Bool => if b then (1 : Fin 2) else 0).map (fun i => decide (i = 1)) = v := by
    intro v
    induction v with
    | nil => rfl
    | cons b v ih => cases b <;> simp [ih]
  ext w
  change (∃ v : List Bool, w = v ++ v.reverse) ↔
    ∃ u, u ∈ DyckLang 2 ⊓ palFilterDFA.accepts ∧ homWord palHom u = w
  constructor
  · rintro ⟨v, rfl⟩
    let os : List (Fin 2) := v.map fun b => if b then 1 else 0
    let u : List (Bracket 2) := os.map openB ++ os.reverse.map closeB
    refine ⟨u, ?_, ?_⟩
    · rw [Language.mem_inf]
      refine ⟨?_, (palFilterDFA_accepts_iff u).mpr ⟨os, os.reverse, rfl⟩⟩
      change Dyck 2 u
      rw [dyck_grammar_iff_stack, dyckReduce, dyckRun_append, dyckRun_map_openB, dyckRun_map_closeB]
      simp
    · dsimp only [u]
      rw [homWord_append, homWord_palHom_map_openB, homWord_palHom_map_closeB, List.map_reverse]
      dsimp only [os]
      rw [hmap_rt]
  · rintro ⟨u, hu, rfl⟩
    rw [Language.mem_inf] at hu
    obtain ⟨os, cs, rfl⟩ := (palFilterDFA_accepts_iff u).mp hu.2
    have hred := (dyck_grammar_iff_stack _).mp hu.1
    rw [dyckReduce, dyckRun_append, dyckRun_map_openB, dyckRun_map_closeB] at hred
    simp only [List.append_nil, List.length_reverse] at hred
    split_ifs at hred with hcond
    · obtain ⟨hle, htake⟩ := hcond
      have hdrop : os.reverse.drop cs.length = [] := Option.some.inj hred
      have hlen : os.length = cs.length := by
        have := List.drop_eq_nil_iff.mp hdrop
        simp only [List.length_reverse] at this; omega
      have hcs : cs = os.reverse := by
        have hlenrev : os.reverse.length = cs.length := by simp [hlen]
        rw [← htake, ← hlenrev, List.take_length]
      subst hcs
      refine ⟨os.map (fun i => decide (i = 1)), ?_⟩
      rw [homWord_append, homWord_palHom_map_openB, homWord_palHom_map_closeB, List.map_reverse]

/-- Even-length binary palindromes form a context-free language. -/
theorem evenPalindromes_isCFL : IsCFL EvenPalindromes := by
  rw [palindromes_eq_hom_dyck2_inter_reg]
  exact cs63_hom_dyck_inter_reg_isCFL 2 ⟨Fin 3, inferInstance, palFilterDFA, rfl⟩ palHom

/-! ### 3B. Sharpness Contrast 2: Context-Free Pumping Lemma & `CFL ∩ CFL ⊄ CFL` -/

/-- A `CNFParseTree C A` with a single hole expecting a subtree of nonterminal `B`. -/
inductive TreeContext {T N : Type} (C : CNFGrammar T N) : N → N → Type where
  | hole (A : N) : TreeContext C A A
  | goLeft (r : Fin C.binRules.length) {B : N}
      (ctxL : TreeContext C (C.binRules[r.val]'r.isLt).2.1 B)
      (tR : CNFParseTree C (C.binRules[r.val]'r.isLt).2.2) :
      TreeContext C (C.binRules[r.val]'r.isLt).1 B
  | goRight (r : Fin C.binRules.length) {B : N}
      (tL : CNFParseTree C (C.binRules[r.val]'r.isLt).2.1)
      (ctxR : TreeContext C (C.binRules[r.val]'r.isLt).2.2 B) :
      TreeContext C (C.binRules[r.val]'r.isLt).1 B

/-- Terminal yield to the left of the hole in a `TreeContext`. -/
def TreeContext.leftYield {T N : Type} {C : CNFGrammar T N} :
    {A B : N} → TreeContext C A B → List T
  | _, _, .hole _ => []
  | _, _, .goLeft _ ctxL _ => ctxL.leftYield
  | _, _, .goRight _ tL ctxR => tL.yield ++ ctxR.leftYield

/-- Terminal yield to the right of the hole in a `TreeContext`. -/
def TreeContext.rightYield {T N : Type} {C : CNFGrammar T N} :
    {A B : N} → TreeContext C A B → List T
  | _, _, .hole _ => []
  | _, _, .goLeft _ ctxL tR => ctxL.rightYield ++ tR.yield
  | _, _, .goRight _ _ ctxR => ctxR.rightYield

/-- Plugs a subtree `s : CNFParseTree C B` into the hole of `ctx : TreeContext C A B`. -/
def TreeContext.plug {T N : Type} {C : CNFGrammar T N} :
    {A B : N} → TreeContext C A B → CNFParseTree C B → CNFParseTree C A
  | _, _, .hole _, s => s
  | _, _, .goLeft r ctxL tR, s => CNFParseTree.branch r (ctxL.plug s) tR
  | _, _, .goRight r tL ctxR, s => CNFParseTree.branch r tL (ctxR.plug s)

/-- Composition of two `TreeContext`s. -/
def TreeContext.comp {T N : Type} {C : CNFGrammar T N} :
    {A B D : N} → TreeContext C A B → TreeContext C B D → TreeContext C A D
  | _, _, _, .hole _, c2 => c2
  | _, _, _, .goLeft r ctxL tR, c2 => .goLeft r (ctxL.comp c2) tR
  | _, _, _, .goRight r tL ctxR, c2 => .goRight r tL (ctxR.comp c2)

/-- Yield of plugging `s` into `ctx` equals `ctx.leftYield ++ s.yield ++ ctx.rightYield`. -/
theorem TreeContext.plug_yield {T N : Type} {C : CNFGrammar T N} {A B : N}
    (ctx : TreeContext C A B) (s : CNFParseTree C B) :
    (ctx.plug s).yield = ctx.leftYield ++ s.yield ++ ctx.rightYield := by
  induction ctx with
  | hole _ => simp [TreeContext.plug, TreeContext.leftYield, TreeContext.rightYield]
  | goLeft _ _ tR ih =>
    simp [TreeContext.plug, CNFParseTree.yield, TreeContext.leftYield, TreeContext.rightYield,
      ih, List.append_assoc]
  | goRight _ tL _ ih =>
    simp [TreeContext.plug, CNFParseTree.yield, TreeContext.leftYield, TreeContext.rightYield,
      ih, List.append_assoc]

/-- Plugging into a composed context equals nested plugging. -/
theorem TreeContext.comp_plug {T N : Type} {C : CNFGrammar T N} {A B D : N}
    (c1 : TreeContext C A B) (c2 : TreeContext C B D) (s : CNFParseTree C D) :
    (c1.comp c2).plug s = c1.plug (c2.plug s) := by
  induction c1 with
  | hole _ => rfl
  | goLeft _ _ _ ih => simp [TreeContext.comp, TreeContext.plug, ih]
  | goRight _ _ _ ih => simp [TreeContext.comp, TreeContext.plug, ih]

/-- A `TreeContext` is proper if it contains at least one branching step (not `.hole`). -/
def TreeContext.isProper {T N : Type} {C : CNFGrammar T N} :
    {A B : N} → TreeContext C A B → Prop
  | _, _, .hole _ => False
  | _, _, .goLeft _ _ _ => True
  | _, _, .goRight _ _ _ => True

/-- Every proper `TreeContext` contributes at least one terminal symbol (`leftYield ++ rightYield ≠ []`). -/
theorem TreeContext.proper_yield_ne_nil {T N : Type} {C : CNFGrammar T N} {A B : N}
    (ctx : TreeContext C A B) (hp : ctx.isProper) :
    ctx.leftYield ++ ctx.rightYield ≠ [] := by
  cases ctx with
  | hole _ => exact hp.elim
  | goLeft _ ctxL tR =>
    intro h
    have hR : tR.yield = [] :=
      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2
    exact tR.yield_ne_nil hR
  | goRight _ tL ctxR =>
    intro h
    have hL : tL.yield = [] :=
      (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
    exact tL.yield_ne_nil hL

/-- Composing a proper context on the left (or right) produces a proper context. -/
theorem TreeContext.comp_isProper_left {T N : Type} {C : CNFGrammar T N} {A B D : N}
    (c1 : TreeContext C A B) (c2 : TreeContext C B D) (hp : c1.isProper) :
    (c1.comp c2).isProper := by
  cases c1 with
  | hole _ => exact hp.elim
  | goLeft _ _ _ => trivial
  | goRight _ _ _ => trivial

/-- Composing a proper context on the right produces a proper context. -/
theorem TreeContext.comp_isProper_right {T N : Type} {C : CNFGrammar T N} {A B D : N}
    (c1 : TreeContext C A B) (c2 : TreeContext C B D) (hp : c2.isProper) :
    (c1.comp c2).isProper := by
  cases c1 with
  | hole _ => exact hp
  | goLeft _ _ _ => trivial
  | goRight _ _ _ => trivial

/-- Iterates a loop context `ctx : TreeContext C B B` `m` times around a base subtree `s`. -/
def TreeContext.iterPlug {T N : Type} {C : CNFGrammar T N} {B : N}
    (ctx : TreeContext C B B) (s : CNFParseTree C B) : ℕ → CNFParseTree C B
  | 0 => s
  | m + 1 => ctx.plug (ctx.iterPlug s m)

/-- Repeats a list `w` `m` times (`w^m`). -/
def repWord {T : Type} (w : List T) : ℕ → List T
  | 0 => []
  | m + 1 => w ++ repWord w m

/-- Yield of `ctx.iterPlug s m` equals `repWord ctx.leftYield m ++ s.yield ++ repWord ctx.rightYield m`. -/
theorem TreeContext.iterPlug_yield {T N : Type} {C : CNFGrammar T N} {B : N}
    (ctx : TreeContext C B B) (s : CNFParseTree C B) (m : ℕ) :
    (ctx.iterPlug s m).yield =
      repWord ctx.leftYield m ++ s.yield ++ repWord ctx.rightYield m := by
  induction m with
  | zero => simp [TreeContext.iterPlug, repWord]
  | succ m ih =>
    have hrepR : ∀ (v : List T) (n : ℕ), repWord v n ++ v = repWord v (n + 1) := by
      intro v n
      induction n with
      | zero => simp [repWord]
      | succ n ih' => simp [repWord, List.append_assoc, ih']
    calc
      (ctx.iterPlug s (m + 1)).yield =
          ctx.leftYield ++ (ctx.iterPlug s m).yield ++ ctx.rightYield :=
        ctx.plug_yield (ctx.iterPlug s m)
      _ = ctx.leftYield ++ (repWord ctx.leftYield m ++ s.yield ++ repWord ctx.rightYield m) ++
            ctx.rightYield := by rw [ih]
      _ = (ctx.leftYield ++ repWord ctx.leftYield m) ++ s.yield ++
            (repWord ctx.rightYield m ++ ctx.rightYield) := by simp [List.append_assoc]
      _ = repWord ctx.leftYield (m + 1) ++ s.yield ++ repWord ctx.rightYield (m + 1) := by
        rw [hrepR]; rfl

/-- A binary CNF parse tree of height `h` has leaf yield length at most `2 ^ h`. -/
theorem yield_length_le_two_pow_height {T N : Type} {C : CNFGrammar T N} :
    ∀ {A : N} (t : CNFParseTree C A), t.yield.length ≤ 2 ^ t.height
  | _, .leaf _ => by simp [CNFParseTree.yield, CNFParseTree.height]
  | _, .branch _ tL tR => by
    have hL := yield_length_le_two_pow_height tL
    have hR := yield_length_le_two_pow_height tR
    have hL' : 2 ^ tL.height ≤ 2 ^ max tL.height tR.height :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hR' : 2 ^ tR.height ≤ 2 ^ max tL.height tR.height :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    simp only [CNFParseTree.yield, CNFParseTree.height, List.length_append, pow_succ]
    omega

/-- Plugging a subtree `s` into any context `c` cannot decrease height. -/
theorem height_le_plug_height {T N : Type} {C : CNFGrammar T N} {A B : N}
    (c : TreeContext C A B) (s : CNFParseTree C B) :
    s.height ≤ (c.plug s).height := by
  induction c with
  | hole _ => exact Nat.le_refl _
  | goLeft _ _ tR ih =>
    simp only [TreeContext.plug, CNFParseTree.height]
    exact Nat.le_trans (ih s) (Nat.le_succ_of_le (Nat.le_max_left _ _))
  | goRight _ tL _ ih =>
    simp only [TreeContext.plug, CNFParseTree.height]
    exact Nat.le_trans (ih s) (Nat.le_succ_of_le (Nat.le_max_right _ _))

/-- Context composition is associative. -/
theorem TreeContext.comp_assoc {T N : Type} {C : CNFGrammar T N} {A B D E : N}
    (c1 : TreeContext C A B) (c2 : TreeContext C B D) (c3 : TreeContext C D E) :
    (c1.comp c2).comp c3 = c1.comp (c2.comp c3) := by
  induction c1 with
  | hole _ => rfl
  | goLeft _ _ _ ih => simp [TreeContext.comp, ih]
  | goRight _ _ _ ih => simp [TreeContext.comp, ih]

/-- Extracts a subtree of exact height `h` from any parse tree of height `≥ h`. -/
theorem extract_subtree_of_height {T N : Type} {C : CNFGrammar T N} :
    ∀ {A : N} (t : CNFParseTree C A) (h : ℕ), h ≤ t.height →
      ∃ (A₀ : N) (ctx : TreeContext C A A₀) (t₀ : CNFParseTree C A₀),
        ctx.plug t₀ = t ∧ t₀.height = h
  | _, .leaf r, h, hh => by
    have h0 : h = 0 := by simp [CNFParseTree.height] at hh; omega
    subst h0
    exact ⟨_, .hole _, .leaf r, rfl, rfl⟩
  | _, .branch r tL tR, h, hh => by
    by_cases hEq : h = max tL.height tR.height + 1
    · exact ⟨_, .hole _, .branch r tL tR, rfl, hEq.symm⟩
    · have hle : h ≤ max tL.height tR.height := by
        simp only [CNFParseTree.height] at hh; omega
      by_cases hLR : tR.height ≤ tL.height
      · have hL : h ≤ tL.height := by rw [max_eq_left hLR] at hle; exact hle
        obtain ⟨A₀, ctx, t₀, hplug, ht0⟩ := extract_subtree_of_height tL h hL
        exact ⟨A₀, .goLeft r ctx tR, t₀, by simp [TreeContext.plug, hplug], ht0⟩
      · have hR : h ≤ tR.height := by rw [max_eq_right (by omega)] at hle; exact hle
        obtain ⟨A₀, ctx, t₀, hplug, ht0⟩ := extract_subtree_of_height tR h hR
        exact ⟨A₀, .goRight r tL ctx, t₀, by simp [TreeContext.plug, hplug], ht0⟩

/-- Finds a repeated nonterminal and a proper pumping loop inside any parse tree whose height plus
distinct ancestor count reaches `Fintype.card N`. -/
private theorem find_pumping_loop {T N : Type} [Fintype N] [DecidableEq N] {C : CNFGrammar T N}
    {A_root : N} :
    ∀ {A₀ : N} (t₀ : CNFParseTree C A₀) (ctxHere : TreeContext C A_root A₀)
      (anc : List (Σ B : N, TreeContext C A_root B × { c : TreeContext C B A₀ // c.isProper })),
      (anc.map Sigma.fst).Nodup →
      (∀ e ∈ anc, e.2.1.comp e.2.2.1 = ctxHere) →
      Fintype.card N ≤ anc.length + t₀.height →
      ∃ (B : N) (cOut : TreeContext C A_root B) (cLoop : TreeContext C B B)
        (tCore : CNFParseTree C B),
        cLoop.isProper ∧ cOut.plug (cLoop.plug tCore) = ctxHere.plug t₀
  | A₀, t₀, ctxHere, anc, hnodup, hcomp, hcard => by
    by_cases hmem : A₀ ∈ anc.map Sigma.fst
    · rw [List.mem_map] at hmem
      obtain ⟨⟨B, cOut, ⟨cLoop, hprop⟩⟩, he_mem, hEq⟩ := hmem
      dsimp only at hEq
      subst hEq
      have hc := hcomp ⟨B, cOut, ⟨cLoop, hprop⟩⟩ he_mem
      refine ⟨B, cOut, cLoop, t₀, hprop, ?_⟩
      rw [← TreeContext.comp_plug, hc]
    · have hnd_cons : (A₀ :: anc.map Sigma.fst).Nodup := List.nodup_cons.mpr ⟨hmem, hnodup⟩
      have hcard_le : anc.length + 1 ≤ Fintype.card N := by
        have h1 : (A₀ :: anc.map Sigma.fst).toFinset.card ≤ Fintype.card N :=
          Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnd_cons, List.length_cons, List.length_map] at h1
        exact h1
      cases t₀ with
      | leaf r =>
        simp only [CNFParseTree.height, Nat.add_zero] at hcard
        omega
      | branch r tL tR =>
        by_cases hLR : tR.height ≤ tL.height
        · let stepCtx : TreeContext C _ _ := .goLeft r (.hole _) tR
          let newAnc : List (Σ B : N,
              TreeContext C A_root B × { c : TreeContext C B _ // c.isProper }) :=
            ⟨_, ctxHere, ⟨stepCtx, trivial⟩⟩ ::
              anc.map fun ⟨B, o, ⟨c, hp⟩⟩ =>
                ⟨B, o, ⟨c.comp stepCtx, c.comp_isProper_left stepCtx hp⟩⟩
          have hnd' : (newAnc.map Sigma.fst).Nodup := by
            have hmap : newAnc.map Sigma.fst = (C.binRules[r.val]'r.isLt).1 :: anc.map Sigma.fst := by
              simp [newAnc, List.map_map, Function.comp_def]
            rw [hmap]; exact hnd_cons
          have hcomp' : ∀ e ∈ newAnc, e.2.1.comp e.2.2.1 = ctxHere.comp stepCtx := by
            intro e he
            simp only [newAnc, List.mem_cons, List.mem_map] at he
            rcases he with rfl | ⟨⟨B, o, ⟨c, hp⟩⟩, hmemE, rfl⟩
            · rfl
            · dsimp only
              rw [← TreeContext.comp_assoc, hcomp ⟨B, o, ⟨c, hp⟩⟩ hmemE]
          have hcard' : Fintype.card N ≤ newAnc.length + tL.height := by
            simp only [newAnc, List.length_cons, List.length_map]
            simp only [CNFParseTree.height, max_eq_left hLR] at hcard
            omega
          obtain ⟨B, cOut, cLoop, tCore, hprop, hplug⟩ :=
            find_pumping_loop tL (ctxHere.comp stepCtx) newAnc hnd' hcomp' hcard'
          refine ⟨B, cOut, cLoop, tCore, hprop, ?_⟩
          rw [hplug, TreeContext.comp_plug]
          rfl
        · let stepCtx : TreeContext C _ _ := .goRight r tL (.hole _)
          let newAnc : List (Σ B : N,
              TreeContext C A_root B × { c : TreeContext C B _ // c.isProper }) :=
            ⟨_, ctxHere, ⟨stepCtx, trivial⟩⟩ ::
              anc.map fun ⟨B, o, ⟨c, hp⟩⟩ =>
                ⟨B, o, ⟨c.comp stepCtx, c.comp_isProper_left stepCtx hp⟩⟩
          have hnd' : (newAnc.map Sigma.fst).Nodup := by
            have hmap : newAnc.map Sigma.fst = (C.binRules[r.val]'r.isLt).1 :: anc.map Sigma.fst := by
              simp [newAnc, List.map_map, Function.comp_def]
            rw [hmap]; exact hnd_cons
          have hcomp' : ∀ e ∈ newAnc, e.2.1.comp e.2.2.1 = ctxHere.comp stepCtx := by
            intro e he
            simp only [newAnc, List.mem_cons, List.mem_map] at he
            rcases he with rfl | ⟨⟨B, o, ⟨c, hp⟩⟩, hmemE, rfl⟩
            · rfl
            · dsimp only
              rw [← TreeContext.comp_assoc, hcomp ⟨B, o, ⟨c, hp⟩⟩ hmemE]
          have hcard' : Fintype.card N ≤ newAnc.length + tR.height := by
            simp only [newAnc, List.length_cons, List.length_map]
            simp only [CNFParseTree.height, max_eq_right (by omega : tL.height ≤ tR.height)] at hcard
            omega
          obtain ⟨B, cOut, cLoop, tCore, hprop, hplug⟩ :=
            find_pumping_loop tR (ctxHere.comp stepCtx) newAnc hnd' hcomp' hcard'
          refine ⟨B, cOut, cLoop, tCore, hprop, ?_⟩
          rw [hplug, TreeContext.comp_plug]
          rfl

/-- **Bar-Hillel–Perles–Shamir Context-Free Pumping Lemma (`cfl_pumping_lemma`):**
For every context-free language `L : Language T` (`[DecidableEq T]`), there exists a pumping
length `p ≥ 1` such that every word `w ∈ L` with `p ≤ w.length` splits as
`w = u ++ v ++ x ++ y ++ z` with `v ++ y ≠ []`, `(v ++ x ++ y).length ≤ p`, and
`u ++ repWord v m ++ x ++ repWord y m ++ z ∈ L` for all `m : ℕ`. -/
theorem cfl_pumping_lemma {T : Type} [DecidableEq T] {L : Language T} (hL : IsCFL L) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ u v x y z : List T,
        w = u ++ v ++ x ++ y ++ z ∧
        v ++ y ≠ [] ∧
        (v ++ x ++ y).length ≤ p ∧
        ∀ m : ℕ, u ++ repWord v m ++ x ++ repWord y m ++ z ∈ L := by
  obtain ⟨N0, hFin0, hDec0, G, rfl⟩ := hL
  obtain ⟨N, hFinN, hDecN, C, hsep, _, hlang⟩ := cfg_to_cnf G
  rw [← hlang]
  let k := Fintype.card N
  refine ⟨2 ^ k + 1, Nat.succ_pos _, fun w hw hlen => ?_⟩
  rcases (mem_toCFG_lang_iff_parseTree C hsep w).mp hw with ⟨rfl, _⟩ | ⟨t, rfl⟩
  · simp at hlen
  · have hheight : k ≤ t.height := by
      have hpow := yield_length_le_two_pow_height t
      by_contra hlt
      have hle : t.height ≤ k := by omega
      have : 2 ^ t.height ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
      omega
    obtain ⟨A₀, ctxTop, t₀, hplugTop, ht0_h⟩ := extract_subtree_of_height t k hheight
    obtain ⟨B, ctxMid, ctxLoop, tCore, hloop_prop, hplugMid⟩ :=
      find_pumping_loop t₀ (.hole A₀) [] List.nodup_nil (fun _ h => by cases h)
        (by simp [ht0_h, k])
    let ctxOuter : TreeContext C C.start B := ctxTop.comp ctxMid
    have hplug_full : ctxOuter.plug (ctxLoop.plug tCore) = t := by
      dsimp only [ctxOuter]
      rw [TreeContext.comp_plug, hplugMid, TreeContext.plug, hplugTop]
    refine ⟨ctxOuter.leftYield, ctxLoop.leftYield, tCore.yield, ctxLoop.rightYield,
      ctxOuter.rightYield, ?_, ctxLoop.proper_yield_ne_nil hloop_prop, ?_, ?_⟩
    · rw [← hplug_full, TreeContext.plug_yield, TreeContext.plug_yield]
      simp [List.append_assoc]
    · have hmid_eq : (ctxLoop.plug tCore).yield =
          ctxLoop.leftYield ++ tCore.yield ++ ctxLoop.rightYield :=
        ctxLoop.plug_yield tCore
      rw [← hmid_eq]
      have hh_le : (ctxLoop.plug tCore).height ≤ t₀.height := by
        have := height_le_plug_height ctxMid (ctxLoop.plug tCore)
        simpa [hplugMid, TreeContext.plug] using this
      have h1 := yield_length_le_two_pow_height (ctxLoop.plug tCore)
      have h2 : 2 ^ (ctxLoop.plug tCore).height ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by omega) (ht0_h ▸ hh_le)
      omega
    · intro m
      rw [mem_toCFG_lang_iff_parseTree C hsep]
      right
      refine ⟨ctxOuter.plug (ctxLoop.iterPlug tCore m), ?_⟩
      rw [TreeContext.plug_yield, TreeContext.iterPlug_yield]
      simp [List.append_assoc]

/-- The non-context-free language `{ a^n b^n c^n | n : ℕ }` over `Fin 3`. -/
def LangAnBnCn : Language (Fin 3) :=
  { w | ∃ n : ℕ, w = List.replicate n (0 : Fin 3) ++ List.replicate n 1 ++ List.replicate n 2 }

/-- The context-free language `{ a^n b^n c^m | n m : ℕ }` over `Fin 3`. -/
def LangAnBnCm : Language (Fin 3) :=
  { w | ∃ n m : ℕ, w = List.replicate n (0 : Fin 3) ++ List.replicate n 1 ++ List.replicate m 2 }

/-- The context-free language `{ a^m b^n c^n | m n : ℕ }` over `Fin 3`. -/
def LangAmBnCn : Language (Fin 3) :=
  { w | ∃ m n : ℕ, w = List.replicate m (0 : Fin 3) ++ List.replicate n 1 ++ List.replicate n 2 }

/-- Explicit 3-nonterminal CFG for `LangAnBnCm`: `S → A C`, `A → 0 A 1 | ε`, `C → 2 C | ε`. -/
def cfgAnBnCm : CS63CFG (Fin 3) (Fin 3) where
  start := 0
  rules := [
    (0, [Sum.inr 1, Sum.inr 2]),
    (1, [Sum.inl 0, Sum.inr 1, Sum.inl 1]),
    (1, []),
    (2, [Sum.inl 2, Sum.inr 2]),
    (2, [])
  ]

/-- Explicit 3-nonterminal CFG for `LangAmBnCn`: `S → A B`, `A → 0 A | ε`, `B → 1 B 2 | ε`. -/
def cfgAmBnCn : CS63CFG (Fin 3) (Fin 3) where
  start := 0
  rules := [
    (0, [Sum.inr 1, Sum.inr 2]),
    (1, [Sum.inl 0, Sum.inr 1]),
    (1, []),
    (2, [Sum.inl 1, Sum.inr 2, Sum.inl 2]),
    (2, [])
  ]

/-- `LangAnBnCm` is context-free (`cfgAnBnCm.lang = LangAnBnCm`). -/
theorem langAnBnCm_isCFL : IsCFL LangAnBnCm := by
  refine ⟨Fin 3, inferInstance, inferInstance, cfgAnBnCm, ?_⟩
  have h1 : ∀ w, Generates cfgAnBnCm 1 w ↔
      ∃ n, w = List.replicate n (0 : Fin 3) ++ List.replicate n 1 := by
    intro w
    constructor
    · intro h
      have haux : ∀ {α : List (CS63DyckAndCFGCore.Symbol (Fin 3) (Fin 3))} {w : List (Fin 3)},
          Gen cfgAnBnCm α w →
          (α = [Sum.inr 1] → ∃ n, w = List.replicate n 0 ++ List.replicate n 1) ∧
          (α = [Sum.inl 0, Sum.inr 1, Sum.inl 1] →
            ∃ n, w = List.replicate (n + 1) 0 ++ List.replicate (n + 1) 1) ∧
          (α = [Sum.inr 1, Sum.inl 1] →
            ∃ n, w = List.replicate n 0 ++ List.replicate (n + 1) 1) := by
        intro α w hg
        induction hg with
        | nil => exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        | cons_term _ ih =>
          refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
          cases h
          obtain ⟨n, rfl⟩ := ih.2.2 rfl
          exact ⟨n, by simp [List.replicate_succ]⟩
        | @cons_nonterm A rhs α w₁ w₂ hr h₁ h₂ ih₁ ih₂ =>
          have hA1 : A = 1 → ∃ n, w₁ = List.replicate n 0 ++ List.replicate n 1 := by
            intro hA; subst hA
            simp only [cfgAnBnCm, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
            rcases hr with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
            · cases h0
            · obtain ⟨n, rfl⟩ := ih₁.2.1 rfl; exact ⟨n + 1, rfl⟩
            · rw [gen_nil_iff.mp h₁]; exact ⟨0, rfl⟩
            · cases h0
            · cases h0
          refine ⟨fun h => ?_, fun h => (by cases h), fun h => ?_⟩
          · cases h
            rw [gen_nil_iff.mp h₂, List.append_nil]; exact hA1 rfl
          · cases h
            obtain ⟨n, rfl⟩ := hA1 rfl
            rw [gen_singleton_term_iff.mp h₂]
            exact ⟨n, by simp [List.replicate_succ', List.append_assoc]⟩
      exact (haux h).1 rfl
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact Generates.rule (by simp [cfgAnBnCm]) Gen.nil
      | succ n ih =>
        have hstep : Gen cfgAnBnCm [Sum.inl 0, Sum.inr 1, Sum.inl 1]
            (0 :: (List.replicate n 0 ++ List.replicate n 1) ++ [1]) := by
          simpa [List.cons_append, List.append_assoc] using
            Gen.cons_term (gen_cons_nonterm_iff.mpr
              ⟨List.replicate n 0 ++ List.replicate n 1, [1], rfl, ih, Gen.cons_term Gen.nil⟩)
        have hEq : 0 :: (List.replicate n 0 ++ List.replicate n 1) ++ [1] =
            List.replicate (n + 1) (0 : Fin 3) ++ List.replicate (n + 1) 1 := by
          rw [List.replicate_succ, List.replicate_succ']
          simp [List.cons_append, List.append_assoc]
        rw [← hEq]
        exact Generates.rule (by simp [cfgAnBnCm]) hstep
  have h2 : ∀ w, Generates cfgAnBnCm 2 w ↔ ∃ m, w = List.replicate m (2 : Fin 3) := by
    intro w
    constructor
    · intro h
      have haux : ∀ {α : List (CS63DyckAndCFGCore.Symbol (Fin 3) (Fin 3))} {w : List (Fin 3)},
          Gen cfgAnBnCm α w →
          (α = [Sum.inr 2] → ∃ m, w = List.replicate m 2) ∧
          (α = [Sum.inl 2, Sum.inr 2] → ∃ m, w = List.replicate (m + 1) 2) := by
        intro α w hg
        induction hg with
        | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | cons_term _ ih =>
          refine ⟨fun h => (by cases h), fun h => ?_⟩
          cases h
          obtain ⟨m, rfl⟩ := ih.1 rfl
          exact ⟨m, by simp [List.replicate_succ]⟩
        | @cons_nonterm A rhs α w₁ w₂ hr h₁ h₂ ih₁ _ =>
          refine ⟨fun h => ?_, fun h => (by cases h)⟩
          cases h
          rw [gen_nil_iff.mp h₂, List.append_nil]
          simp only [cfgAnBnCm, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
          rcases hr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · obtain ⟨m, rfl⟩ := ih₁.2 rfl; exact ⟨m + 1, rfl⟩
          · rw [gen_nil_iff.mp h₁]; exact ⟨0, rfl⟩
      exact (haux h).1 rfl
    · rintro ⟨m, rfl⟩
      induction m with
      | zero => exact Generates.rule (by simp [cfgAnBnCm]) Gen.nil
      | succ m ih =>
        rw [List.replicate_succ]
        exact Generates.rule (by simp [cfgAnBnCm]) (Gen.cons_term ih)
  ext w
  rw [mem_lang_iff_generates]
  change Generates cfgAnBnCm 0 w ↔ w ∈ LangAnBnCm
  rw [generates_iff_exists_rule]
  constructor
  · rintro ⟨rhs, hr, hgen⟩
    simp only [cfgAnBnCm, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · obtain ⟨w₁, w₂, rfl, hg1, hg2⟩ := gen_pair_nonterm_iff.mp hgen
      obtain ⟨n, rfl⟩ := (h1 w₁).mp hg1
      obtain ⟨m, rfl⟩ := (h2 w₂).mp hg2
      exact ⟨n, m, rfl⟩
    · cases h0
    · cases h0
    · cases h0
    · cases h0
  · rintro ⟨n, m, rfl⟩
    refine ⟨[Sum.inr 1, Sum.inr 2], by simp [cfgAnBnCm], ?_⟩
    exact gen_pair_nonterm_iff.mpr ⟨_, _, rfl, (h1 _).mpr ⟨n, rfl⟩, (h2 _).mpr ⟨m, rfl⟩⟩

/-- `LangAmBnCn` is context-free (`cfgAmBnCn.lang = LangAmBnCn`). -/
theorem langAmBnCn_isCFL : IsCFL LangAmBnCn := by
  refine ⟨Fin 3, inferInstance, inferInstance, cfgAmBnCn, ?_⟩
  have h1 : ∀ w, Generates cfgAmBnCn 1 w ↔ ∃ m, w = List.replicate m (0 : Fin 3) := by
    intro w
    constructor
    · intro h
      have haux : ∀ {α : List (CS63DyckAndCFGCore.Symbol (Fin 3) (Fin 3))} {w : List (Fin 3)},
          Gen cfgAmBnCn α w →
          (α = [Sum.inr 1] → ∃ m, w = List.replicate m 0) ∧
          (α = [Sum.inl 0, Sum.inr 1] → ∃ m, w = List.replicate (m + 1) 0) := by
        intro α w hg
        induction hg with
        | nil => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | cons_term _ ih =>
          refine ⟨fun h => (by cases h), fun h => ?_⟩
          cases h
          obtain ⟨m, rfl⟩ := ih.1 rfl
          exact ⟨m, by simp [List.replicate_succ]⟩
        | @cons_nonterm A rhs α w₁ w₂ hr h₁ h₂ ih₁ _ =>
          refine ⟨fun h => ?_, fun h => (by cases h)⟩
          cases h
          rw [gen_nil_iff.mp h₂, List.append_nil]
          simp only [cfgAmBnCn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
          rcases hr with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
          · cases h0
          · obtain ⟨m, rfl⟩ := ih₁.2 rfl; exact ⟨m + 1, rfl⟩
          · rw [gen_nil_iff.mp h₁]; exact ⟨0, rfl⟩
          · cases h0
          · cases h0
      exact (haux h).1 rfl
    · rintro ⟨m, rfl⟩
      induction m with
      | zero => exact Generates.rule (by simp [cfgAmBnCn]) Gen.nil
      | succ m ih =>
        rw [List.replicate_succ]
        exact Generates.rule (by simp [cfgAmBnCn]) (Gen.cons_term ih)
  have h2 : ∀ w, Generates cfgAmBnCn 2 w ↔
      ∃ n, w = List.replicate n (1 : Fin 3) ++ List.replicate n 2 := by
    intro w
    constructor
    · intro h
      have haux : ∀ {α : List (CS63DyckAndCFGCore.Symbol (Fin 3) (Fin 3))} {w : List (Fin 3)},
          Gen cfgAmBnCn α w →
          (α = [Sum.inr 2] → ∃ n, w = List.replicate n 1 ++ List.replicate n 2) ∧
          (α = [Sum.inl 1, Sum.inr 2, Sum.inl 2] →
            ∃ n, w = List.replicate (n + 1) 1 ++ List.replicate (n + 1) 2) ∧
          (α = [Sum.inr 2, Sum.inl 2] →
            ∃ n, w = List.replicate n 1 ++ List.replicate (n + 1) 2) := by
        intro α w hg
        induction hg with
        | nil => exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
        | cons_term _ ih =>
          refine ⟨fun h => (by cases h), fun h => ?_, fun h => (by cases h)⟩
          cases h
          obtain ⟨n, rfl⟩ := ih.2.2 rfl
          exact ⟨n, by simp [List.replicate_succ]⟩
        | @cons_nonterm A rhs α w₁ w₂ hr h₁ h₂ ih₁ _ =>
          have hA2 : A = 2 → ∃ n, w₁ = List.replicate n 1 ++ List.replicate n 2 := by
            intro hA; subst hA
            simp only [cfgAmBnCn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
            rcases hr with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · obtain ⟨n, rfl⟩ := ih₁.2.1 rfl; exact ⟨n + 1, rfl⟩
            · rw [gen_nil_iff.mp h₁]; exact ⟨0, rfl⟩
          refine ⟨fun h => ?_, fun h => (by cases h), fun h => ?_⟩
          · cases h
            rw [gen_nil_iff.mp h₂, List.append_nil]; exact hA2 rfl
          · cases h
            obtain ⟨n, rfl⟩ := hA2 rfl
            rw [gen_singleton_term_iff.mp h₂]
            exact ⟨n, by simp [List.replicate_succ', List.append_assoc]⟩
      exact (haux h).1 rfl
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact Generates.rule (by simp [cfgAmBnCn]) Gen.nil
      | succ n ih =>
        have hstep : Gen cfgAmBnCn [Sum.inl 1, Sum.inr 2, Sum.inl 2]
            (1 :: (List.replicate n 1 ++ List.replicate n 2) ++ [2]) := by
          simpa [List.cons_append, List.append_assoc] using
            Gen.cons_term (gen_cons_nonterm_iff.mpr
              ⟨List.replicate n 1 ++ List.replicate n 2, [2], rfl, ih, Gen.cons_term Gen.nil⟩)
        have hEq : 1 :: (List.replicate n 1 ++ List.replicate n 2) ++ [2] =
            List.replicate (n + 1) (1 : Fin 3) ++ List.replicate (n + 1) 2 := by
          rw [List.replicate_succ, List.replicate_succ']
          simp [List.cons_append, List.append_assoc]
        rw [← hEq]
        exact Generates.rule (by simp [cfgAmBnCn]) hstep
  ext w
  rw [mem_lang_iff_generates]
  change Generates cfgAmBnCn 0 w ↔ w ∈ LangAmBnCn
  rw [generates_iff_exists_rule]
  constructor
  · rintro ⟨rhs, hr, hgen⟩
    simp only [cfgAmBnCn, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · obtain ⟨w₁, w₂, rfl, hg1, hg2⟩ := gen_pair_nonterm_iff.mp hgen
      obtain ⟨m, rfl⟩ := (h1 w₁).mp hg1
      obtain ⟨n, rfl⟩ := (h2 w₂).mp hg2
      exact ⟨m, n, by simp [List.append_assoc]⟩
    · cases h0
    · cases h0
    · cases h0
    · cases h0
  · rintro ⟨m, n, rfl⟩
    refine ⟨[Sum.inr 1, Sum.inr 2], by simp [cfgAmBnCn], ?_⟩
    exact gen_pair_nonterm_iff.mpr
      ⟨_, _, by simp [List.append_assoc], (h1 _).mpr ⟨m, rfl⟩, (h2 _).mpr ⟨n, rfl⟩⟩

/-- The intersection of `LangAnBnCm` and `LangAmBnCn` is exactly `LangAnBnCn`. -/
theorem langAnBnCm_inf_langAmBnCn : LangAnBnCm ⊓ LangAmBnCn = LangAnBnCn := by
  ext w
  rw [Language.mem_inf]
  constructor
  · rintro ⟨⟨n, m, hw1⟩, ⟨m', n', hw2⟩⟩
    have h1 := congrArg (List.count (1 : Fin 3)) (hw1.symm.trans hw2)
    have h2 := congrArg (List.count (2 : Fin 3)) (hw1.symm.trans hw2)
    have h01 : ((0 : Fin 3) == 1) = false := rfl
    have h21 : ((2 : Fin 3) == 1) = false := rfl
    have h02 : ((0 : Fin 3) == 2) = false := rfl
    have h12 : ((1 : Fin 3) == 2) = false := rfl
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, h01, h21, h02, h12,
      ↓reduceIte, Bool.false_eq_true] at h1 h2
    have hnm : m = n := by omega
    subst hnm
    exact ⟨m, hw1⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, n, rfl⟩, ⟨n, n, rfl⟩⟩

/-- **Non-CFL Proof (`anbncn_not_cfl`):** `{ a^n b^n c^n | n : ℕ }` is not context-free. -/
theorem anbncn_not_cfl : ¬ IsCFL LangAnBnCn := by
  intro hCFL
  obtain ⟨p, hp, hpump⟩ := cfl_pumping_lemma hCFL
  let w : List (Fin 3) :=
    List.replicate p (0 : Fin 3) ++ List.replicate p 1 ++ List.replicate p 2
  have hw_mem : w ∈ LangAnBnCn := ⟨p, rfl⟩
  have hw_len : p ≤ w.length := by simp [w]
  obtain ⟨u, v, x, y, z, hsplit, hvy_ne, hvxy_le, hiter⟩ := hpump w hw_mem hw_len
  have hnot_both : ¬ ((0 : Fin 3) ∈ v ++ x ++ y ∧ (2 : Fin 3) ∈ v ++ x ++ y) := by
    rintro ⟨h0, h2⟩
    obtain ⟨i0, hi0, hget0⟩ := List.getElem_of_mem h0
    obtain ⟨i2, hi2, hget2⟩ := List.getElem_of_mem h2
    have hEqW : w = u ++ ((v ++ x ++ y) ++ z) := by simpa [List.append_assoc] using hsplit
    have hbound0 : u.length + i0 < w.length := by
      rw [hEqW, List.length_append, List.length_append]; omega
    have hbound2 : u.length + i2 < w.length := by
      rw [hEqW, List.length_append, List.length_append]; omega
    have hgetW0 : w[u.length + i0]'hbound0 = 0 := by
      have h1 : (u ++ ((v ++ x ++ y) ++ z))[u.length + i0]'(by rw [← hEqW]; exact hbound0) = 0 := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left hi0]
        exact hget0
      simpa [hEqW] using h1
    have hgetW2 : w[u.length + i2]'hbound2 = 2 := by
      have h1 : (u ++ ((v ++ x ++ y) ++ z))[u.length + i2]'(by rw [← hEqW]; exact hbound2) = 2 := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left hi2]
        exact hget2
      simpa [hEqW] using h1
    have hlt0 : u.length + i0 < p := by
      by_contra hge
      have hne0 : (List.replicate p (0 : Fin 3) ++ (List.replicate p 1 ++ List.replicate p 2))[
          u.length + i0]'(by simpa [w, List.append_assoc] using hbound0) ≠ 0 := by
        rw [List.getElem_append_right (by simp; omega)]
        by_cases hlt1 : u.length + i0 - p < p
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; decide
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; decide
      apply hne0
      simpa [w, List.append_assoc] using hgetW0
    have hge2 : 2 * p ≤ u.length + i2 := by
      by_contra hlt2
      have hne2 : (List.replicate p (0 : Fin 3) ++ List.replicate p 1 ++ List.replicate p 2)[
          u.length + i2]'(by simpa [w] using hbound2) ≠ 2 := by
        rw [List.getElem_append_left (by simp; omega)]
        by_cases hlt1 : u.length + i2 < p
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; decide
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; decide
      apply hne2
      simpa [w] using hgetW2
    omega
  obtain ⟨q, hq⟩ := hiter 2
  have hcount_rep : ∀ (n : ℕ) (c : Fin 3),
      (List.replicate n (0 : Fin 3) ++ List.replicate n 1 ++ List.replicate n 2).count c = n := by
    intro n c
    fin_cases c <;> simp [List.count_append, List.count_replicate]
  have hcount_orig : ∀ c : Fin 3,
      u.count c + v.count c + x.count c + y.count c + z.count c = p := by
    intro c
    have hc := congrArg (List.count c) hsplit
    rw [hcount_rep p c] at hc
    simp only [List.count_append] at hc
    omega
  have hcount_two : ∀ c : Fin 3,
      u.count c + 2 * v.count c + x.count c + 2 * y.count c + z.count c = q := by
    intro c
    have hc := congrArg (List.count c) hq
    rw [hcount_rep q c] at hc
    simp only [repWord, List.append_nil, List.count_append] at hc
    omega
  have hdiff : ∀ c : Fin 3, v.count c + y.count c + p = q := by
    intro c
    have ho := hcount_orig c
    have ht := hcount_two c
    omega
  have hsum_pos : 0 < (v.count 0 + y.count 0) + (v.count 1 + y.count 1) +
      (v.count 2 + y.count 2) := by
    have hlen_pos : 0 < (v ++ y).length := List.length_pos_of_ne_nil hvy_ne
    have hsum_len : ∀ l : List (Fin 3), l.count 0 + l.count 1 + l.count 2 = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        fin_cases a <;> simp <;> omega
    have hv := hsum_len v
    have hy := hsum_len y
    simp only [List.length_append] at hlen_pos
    omega
  have h0_or_2 : v.count 0 + y.count 0 = 0 ∨ v.count 2 + y.count 2 = 0 := by
    by_contra hboth
    push Not at hboth
    apply hnot_both
    constructor
    · have hpos : 0 < (v ++ x ++ y).count 0 := by
        simp only [List.count_append]; omega
      exact List.count_pos_iff.mp hpos
    · have hpos : 0 < (v ++ x ++ y).count 2 := by
        simp only [List.count_append]; omega
      exact List.count_pos_iff.mp hpos
  have hd0 := hdiff 0
  have hd1 := hdiff 1
  have hd2 := hdiff 2
  omega

/-- **Sharpness Contrast 2 (`cfl_not_closed_under_inter`):** Context-free languages are NOT
closed under intersection (`LangAnBnCm` and `LangAmBnCn` are CFLs, yet `LangAnBnCm ⊓ LangAmBnCn`
is not context-free), contrasting sharply with `CFL ∩ REG ⊆ CFL` (`cs63_cfl_inter_reg`). -/
theorem cfl_not_closed_under_inter :
    ∃ L₁ L₂ : Language (Fin 3), IsCFL L₁ ∧ IsCFL L₂ ∧ ¬ IsCFL (L₁ ⊓ L₂) :=
  ⟨LangAnBnCm, LangAmBnCn, langAnBnCm_isCFL, langAmBnCn_isCFL,
    by rw [langAnBnCm_inf_langAmBnCn]; exact anbncn_not_cfl⟩

/-! ### 3C. Concrete Kernel-Verified Witnesses -/

/-- Explicit start-separated CNF grammar for `{ false^n ++ true^n | n ≥ 1 }` over `Bool` with
nonterminals `0 = S`, `1 = A`, `2 = B`, `3 = D` (`S → A B | A D`, `D → S' B`, `S' → A B | A D`,
`A → false`, `B → true`). -/
def anbnCNF : CNFGrammar Bool (Fin 5) where
  start := 0
  binRules := [(0, 1, 2), (0, 1, 3), (3, 4, 2), (4, 1, 2), (4, 1, 3)]
  termRules := [(1, false), (2, true)]
  acceptsEmpty := false

/-- `anbnCNF` is start-separated (`0` never appears on any binary RHS). -/
theorem anbnCNF_startSeparated : anbnCNF.StartSeparated := by
  intro r hr
  simp only [anbnCNF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit CNF parse tree for `"aabb"` (`[false, false, true, true]`) in `anbnCNF`:
`S → A D`, `D → S' B`, `S' → A B`, `A → false`, `B → true`. -/
def aabbTree : CNFParseTree anbnCNF 0 :=
  .branch ⟨1, by decide⟩
    (.leaf ⟨0, by decide⟩)
    (.branch ⟨2, by decide⟩
      (.branch ⟨3, by decide⟩ (.leaf ⟨0, by decide⟩) (.leaf ⟨1, by decide⟩))
      (.leaf ⟨1, by decide⟩))

/-- Kernel-verified yield, Dyck stack balance, `treeFilterDFA` acceptance, and erasing-homomorphism
projection for `"aabb"` in `anbnCNF`. -/
theorem witness_aabb_verified :
    dyckReduce (bracketWord aabbTree) = some [] ∧
    treeFilterAcceptBool anbnCNF ((treeFilterDFA anbnCNF).eval (bracketWord aabbTree)) = true ∧
    homWord (bracketHom anbnCNF) (bracketWord aabbTree) = [false, false, true, true] := by
  refine ⟨by decide, by decide, by decide⟩

/-- Explicit bracket word `[(_0, (_1, )_1, )_0]` witnessing `"abba"` (`[false, true, true, false]`)
in `homWord palHom '' (DyckLang 2 ⊓ palFilterDFA.accepts)`. -/
def abbaDyck2 : List (Bracket 2) :=
  [openB 0, openB 1, closeB 1, closeB 0]

/-- Kernel-verified palindrome witness `"abba"` in `Dyck_2 ∩ L(palFilterDFA)`. -/
theorem witness_abba_palindrome_verified :
    dyckReduce abbaDyck2 = some [] ∧
    abbaDyck2 ∈ palFilterDFA.accepts ∧
    homWord palHom abbaDyck2 = [false, true, true, false] ∧
    [false, true, true, false] ∈ EvenPalindromes := by
  refine ⟨by decide, ?_, by decide, ⟨[false, true], rfl⟩⟩
  rw [DFA.mem_accepts]
  change palFilterDFA.eval abbaDyck2 = 0 ∨ palFilterDFA.eval abbaDyck2 = 1
  right; decide

/-- Concrete 3-bracket Dyck word `[(_0, (_2, )_2, (_1, )_1, )_0]` demonstrating `encodeKTo2 3`. -/
def sampleDyck3 : List (Bracket 3) :=
  [openB 0, openB 2, closeB 2, openB 1, closeB 1, closeB 0]

/-- Kernel-verified binary reduction witness for `sampleDyck3` into `Dyck_2`. -/
theorem witness_dyck3_to_dyck2_verified :
    dyckReduce sampleDyck3 = some [] ∧
    dyckReduce (encodeKTo2 3 sampleDyck3) = some [] ∧
    decode2ToK 3 (encodeKTo2 3 sampleDyck3) = some sampleDyck3 :=
  ⟨by decide, by decide, decode2ToK_encodeKTo2 3 sampleDyck3⟩

/-- **Flagship Theorem 3 (`cs63_sharpness_and_concrete_witnesses`):** Bundles both sharpness
contrasts (`Dyck_1` non-regularity & unary counter vs. `Dyck_2` palindromes; `CFL ∩ CFL ⊄ CFL`)
together with the three kernel-verified concrete witnesses. -/
theorem cs63_sharpness_and_concrete_witnesses :
    (¬ (DyckLang 1).IsRegular) ∧
    (EvenPalindromes = homWord palHom '' (DyckLang 2 ⊓ palFilterDFA.accepts)) ∧
    (∃ L₁ L₂ : Language (Fin 3), IsCFL L₁ ∧ IsCFL L₂ ∧ ¬ IsCFL (L₁ ⊓ L₂)) ∧
    (dyckReduce (bracketWord aabbTree) = some [] ∧
      treeFilterAcceptBool anbnCNF ((treeFilterDFA anbnCNF).eval (bracketWord aabbTree)) = true ∧
      homWord (bracketHom anbnCNF) (bracketWord aabbTree) = [false, false, true, true]) ∧
    (dyckReduce abbaDyck2 = some [] ∧
      abbaDyck2 ∈ palFilterDFA.accepts ∧
      homWord palHom abbaDyck2 = [false, true, true, false]) ∧
    (dyckReduce (encodeKTo2 3 sampleDyck3) = some [] ∧
      decode2ToK 3 (encodeKTo2 3 sampleDyck3) = some sampleDyck3) :=
  ⟨dyck1_nonregular,
   palindromes_eq_hom_dyck2_inter_reg,
   cfl_not_closed_under_inter,
   witness_aabb_verified,
   ⟨witness_abba_palindrome_verified.1, witness_abba_palindrome_verified.2.1,
    witness_abba_palindrome_verified.2.2.1⟩,
   ⟨witness_dyck3_to_dyck2_verified.2.1, witness_dyck3_to_dyck2_verified.2.2⟩⟩

end PNP.CS63ChomskySchutzenbergerTheorem
