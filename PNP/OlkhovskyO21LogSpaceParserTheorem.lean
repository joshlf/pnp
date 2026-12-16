/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.OlkhovskyO21LinConjGrammarCore
import PNP.OlkhovskyO21AlignedNormalizationTheorem

/-!
# Log-Space and Linear-Time Parsing for `LL(k)` Linear Conjunctive Grammars (`PNP.OlkhovskyO21LogSpaceParserTheorem`)

This module formalizes Section 6 (**Theorem 2**) of Ilya Olkhovsky and Alexander Okhotin,
*On LL(k) linear conjunctive grammars* (`arXiv:2112.08014v1`, Dec 2021), strictly without Mathlib
over `PNP.Hart78LogSpaceTransducerAndPadCore`:

1. **Fixed-Width Binary Input Encoding and `k`-Way Bit-Interleaving (`packK` / `unpackK`):**
   - `bitsPerSym`, `encodeNatFixed`, `decodeNatFixed`, `encodeString`, `decodeWord`: canonical
     fixed-width binary representation of words over `G.terminals` on `Hart78.Word = List Bool`.
   - `packK` / `unpackK`: exact `m`-way bit-interleaving of `m` natural numbers `< 2^W` into
     a single integer `< 2^(m * W)`, giving tight `O(|N| log n)` workspace packing.
2. **Succinct `(Z', i)` Parser with All Three Soundness Guards:**
   - `succinctStep`, `succinctRunFrom`, `succinctParserAccepts` implementing:
     - **Guard 1 (Terminal span equality):** terminal rule `A → y` requires `i + |y| + vlen = n`
       as well as `w[i .. i + |y|) = y` (rejecting trailing-unread non-members such as `"ab"`
       and `"dabc"`).
     - **Guard 2 (Non-overlap span bound):** nonterminal rule `A → & a B_r v_r` requires
       `i + 1 + |v_r| + vlen ≤ n` before checking the right-end slice.
     - **Guard 3 (Uniform `|Z'| ≤ |N|` / slot-collision rejection):** rejecting immediately on
       any nonterminal slot collision (`oldVlen ≠ newVlen`, e.g. `"aaaabbbb"`), ensuring uniform
       `O(|N| log n)` space across all inputs `w ∈ Σ^*`.
   - `succinctParserAccepts_iff_inLang`: exact soundness and completeness against `InLang G w`.
3. **Concrete Two-Way Streaming `LogSpaceMachine` (`ll1LogSpaceParser`) & `InLogSpace`:**
   - Explicit 9-mode `Hart78.LogSpaceMachine` simulating `decodeWord` and `succinctParserAccepts`
     directly over the two-way read-only binary input tape.
   - `olkhovsky21_aligned_ll1_logspace_computes` (`Hart78.LogSpaceComputes`),
     `olkhovsky21_aligned_ll1_in_logspace` (`Hart78.InLogSpace`),
     `olkhovsky21_aligned_ll1_poly_time` (via `Hart78.logSpaceComputes_poly_time_and_length`),
     and end-to-end **Theorem 2** (`olkhovsky21_llk_in_logspace`) for arbitrary `LL(k)` linear
     conjunctive grammars via `olkhovsky21_llk_to_aligned_ll1`.
4. **Standalone Verified `O(n)` Deterministic Linear-Time Step Recurrence:**
   - `succinctStepCost`, `succinctTotalCost`, `succinctStepBound`, and
     `olkhovsky21_succinct_parser_linear_time` proving `succinctTotalCost G tbl w ≤ C_G * (|w| + 1)`
     in the random-access RAM cost model (distinct from the single-head `Hart78` tape machine).

## References

- I. Olkhovsky and A. Okhotin, *On LL(k) linear conjunctive grammars*,
  `arXiv:2112.08014v1 [cs.FL]`, December 2021.
- J. Hartmanis, *On log-tape isomorphisms of complete sets*,
  *Theoretical Computer Science* **7**(3):273–286, 1978.
-/

namespace PNP.OlkhovskyO21LogSpaceParserTheorem

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore
open PNP.OlkhovskyO21AlignedNormalizationTheorem

/-! ## Section 1: Fixed-Width Binary Word Encoding and `k`-Way Bit-Interleaving -/

/-- Number of bits used to encode each terminal symbol in an alphabet of size `σ` (`≥ 1`). -/
def bitsPerSym (σ : Nat) : Nat :=
  Nat.log2 σ + 1

/-- `bitsPerSym σ` is always positive. -/
theorem bitsPerSym_pos (σ : Nat) : 0 < bitsPerSym σ :=
  Nat.succ_pos _

/-- Every alphabet index `< σ` fits strictly below `2 ^ bitsPerSym σ`. -/
theorem lt_two_pow_bitsPerSym (σ : Nat) : σ < 2 ^ bitsPerSym σ :=
  lt_two_pow_log2_succ σ

/-- Encode a natural number `c` in `B` bits (LSB-first). -/
def encodeNatFixed : Nat → Nat → Word
  | 0, _ => []
  | B + 1, c => (c % 2 == 1) :: encodeNatFixed B (c / 2)

/-- Decode a fixed-width LSB-first bit list back to a natural number. -/
def decodeNatFixed : Word → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * decodeNatFixed rest

/-- Length of `encodeNatFixed B c` equals `B`. -/
theorem encodeNatFixed_length (B c : Nat) : (encodeNatFixed B c).length = B := by
  induction B generalizing c with
  | zero => rfl
  | succ B ih => simp [encodeNatFixed, ih]

/-- `decodeNatFixed bits < 2 ^ bits.length`. -/
theorem decodeNatFixed_lt_two_pow (bits : Word) : decodeNatFixed bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [decodeNatFixed]
  | cons b rest ih =>
      simp only [decodeNatFixed, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `decodeNatFixed` is a left inverse to `encodeNatFixed B` for `c < 2 ^ B`. -/
theorem decodeNatFixed_encodeNatFixed {B c : Nat} (hc : c < 2 ^ B) :
    decodeNatFixed (encodeNatFixed B c) = c := by
  induction B generalizing c with
  | zero => simp only [Nat.pow_zero] at hc; rw [show c = 0 by omega]; rfl
  | succ B ih =>
      simp only [encodeNatFixed, decodeNatFixed]; rw [ih (by rw [Nat.pow_succ] at hc; omega)]
      cases hmod : (c % 2 == 1) with
      | true => have : c % 2 = 1 := (by simpa using hmod); simp; omega
      | false => have : c % 2 ≠ 1 := (by simpa using hmod); simp; omega

/-- Fixed-width binary encoding of a word `w` over `G.terminals`. -/
def encodeString {Sym N : Type} [DecidableEq Sym] (G : LCGGrammar Sym N) (w : List Sym) : Word :=
  w.flatMap fun a => encodeNatFixed (bitsPerSym G.terminals.length) (idxOf a G.terminals)

/-- Length of `encodeString G w` equals `bitsPerSym |Σ| * w.length`. -/
theorem encodeString_length {Sym N : Type} [DecidableEq Sym] (G : LCGGrammar Sym N)
    (w : List Sym) : (encodeString G w).length = bitsPerSym G.terminals.length * w.length := by
  induction w with
  | nil => simp [encodeString]
  | cons a ws ih =>
      simp only [encodeString, List.flatMap_cons, List.length_append, encodeNatFixed_length,
        List.length_cons]
      rw [← encodeString, ih, Nat.mul_succ, Nat.add_comm]

/-- Structural fuel-bounded helper decoding a binary word in fixed `B`-bit chunks. -/
private def decodeWordAuxFuel {Sym : Type} (terminals : List Sym) (B : Nat) :
    Nat → Word → Option (List Sym)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
      if (b :: bs).length < B then none
      else match terminals[decodeNatFixed ((b :: bs).take B)]? with
        | none => none
        | some a => (decodeWordAuxFuel terminals B fuel ((b :: bs).drop B)).map (a :: ·)

/-- `decodeWordAuxFuel` is independent of excess fuel whenever `B ≥ 1`. -/
private theorem decodeWordAuxFuel_irrel {Sym : Type} (terminals : List Sym) (B : Nat) (hB : 0 < B) :
    ∀ f1 f2 x, x.length ≤ f1 → x.length ≤ f2 →
      decodeWordAuxFuel terminals B f1 x = decodeWordAuxFuel terminals B f2 x := by
  intro f1; induction f1 with
  | zero => intro f2 x h1 _; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)]; cases f2 <;> rfl
  | succ f1 ih =>
      intro f2 x h1 h2; cases x with
      | nil => cases f2 <;> rfl
      | cons b bs =>
          cases f2 with
          | zero => simp at h2
          | succ f2 =>
              simp only [decodeWordAuxFuel]; by_cases hlt : (b :: bs).length < B
              · simp only [hlt, ↓reduceIte]
              · simp only [hlt, ↓reduceIte]
                cases terminals[decodeNatFixed ((b :: bs).take B)]? with
                | none => rfl
                | some a =>
                    rw [ih f2 _ (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega)]

/-- Helper decoding a binary word in fixed `B`-bit chunks (`B ≥ 1`) into `Option (List Sym)`. -/
def decodeWordAux {Sym : Type} (terminals : List Sym) (B : Nat) (_hB : 0 < B) (x : Word) :
    Option (List Sym) :=
  decodeWordAuxFuel terminals B x.length x

/-- One-step unfolding equation for `decodeWordAux` on a nonempty binary word. -/
private theorem decodeWordAux_cons {Sym : Type} (terminals : List Sym) (B : Nat) (hB : 0 < B)
    (b : Bool) (bs : Word) :
    decodeWordAux terminals B hB (b :: bs) =
      if _hlt : (b :: bs).length < B then none
      else
        let c := decodeNatFixed ((b :: bs).take B)
        match terminals[c]? with
        | none => none
        | some a => (decodeWordAux terminals B hB ((b :: bs).drop B)).map (a :: ·) := by
  simp only [decodeWordAux, List.length_cons, decodeWordAuxFuel]
  by_cases hlt : (b :: bs).length < B
  · simp only [List.length_cons] at hlt; simp only [hlt, ↓reduceIte, ↓reduceDIte]
  · have hlt' : ¬ bs.length + 1 < B := by simpa using hlt
    simp only [hlt', ↓reduceIte, ↓reduceDIte]
    cases terminals[decodeNatFixed ((b :: bs).take B)]? with
    | none => rfl
    | some a =>
        rw [decodeWordAuxFuel_irrel terminals B hB bs.length ((b :: bs).drop B).length _
          (by simp; omega) (Nat.le_refl _)]

/-- Canonical fixed-width binary decoder for inputs over `G.terminals`. -/
def decodeWord {Sym N : Type} (G : LCGGrammar Sym N) (x : Word) : Option (List Sym) :=
  decodeWordAux G.terminals (bitsPerSym G.terminals.length) (bitsPerSym_pos _) x

/-- `decodeWord` depends exclusively on `G.terminals` (invariant under grammar normalization). -/
theorem decodeWord_eq_of_terminals {Sym N₁ N₂ : Type}
    {G₁ : LCGGrammar Sym N₁} {G₂ : LCGGrammar Sym N₂}
    (hterm : G₁.terminals = G₂.terminals) (x : Word) :
    decodeWord G₁ x = decodeWord G₂ x := by
  simp only [decodeWord, hterm]

/-- `decodeWord` is an exact left inverse to `encodeString` on words over `G.terminals`. -/
theorem decodeWord_encodeString {Sym N : Type} [DecidableEq Sym] {G : LCGGrammar Sym N}
    {w : List Sym} (hw : ∀ a ∈ w, a ∈ G.terminals) :
    decodeWord G (encodeString G w) = some w := by
  let B := bitsPerSym G.terminals.length
  have hB : 0 < B := bitsPerSym_pos _
  induction w with
  | nil => simp [decodeWord, decodeWordAux, decodeWordAuxFuel, encodeString]
  | cons a ws ih =>
      have ha : a ∈ G.terminals := hw a (List.mem_cons_self ..)
      have hws : ∀ b ∈ ws, b ∈ G.terminals := fun b hb => hw b (List.mem_cons_of_mem a hb)
      have hidx := idxOf_spec ha
      have henc_len : (encodeNatFixed B (idxOf a G.terminals)).length = B := encodeNatFixed_length B _
      have hne : encodeNatFixed B (idxOf a G.terminals) ++ encodeString G ws ≠ [] := fun h0 => by
        have := congrArg List.length h0; simp only [List.length_append, henc_len, List.length_nil] at this; omega
      have hcat : encodeString G (a :: ws) = encodeNatFixed B (idxOf a G.terminals) ++ encodeString G ws := by
        simp [encodeString, B]
      simp only [decodeWord, hcat]
      cases hcons : encodeNatFixed B (idxOf a G.terminals) ++ encodeString G ws with
      | nil => exact absurd hcons hne
      | cons hd tl =>
          rw [decodeWordAux_cons]
          have hlen_ge : ¬ (hd :: tl).length < bitsPerSym G.terminals.length := by
            rw [← hcons, List.length_append, henc_len]; dsimp [B]; omega
          simp only [hlen_ge, ↓reduceDIte]
          have htk : (hd :: tl).take B = encodeNatFixed B (idxOf a G.terminals) := by
            rw [← hcons, List.take_left' henc_len]
          have hdr : (hd :: tl).drop B = encodeString G ws := by rw [← hcons, List.drop_left' henc_len]
          have hdec : decodeNatFixed ((hd :: tl).take B) = idxOf a G.terminals := by
            rw [htk]; exact decodeNatFixed_encodeNatFixed (Nat.lt_trans hidx.1 (lt_two_pow_bitsPerSym _))
          dsimp only [B] at hdec hdr; rw [hdec, hidx.2, hdr]
          have ih' : decodeWordAux G.terminals B hB (encodeString G ws) = some ws := ih hws
          dsimp only [B] at ih'; rw [ih']; rfl

/-- Structural properties of a validly decoded binary input word `decodeWord G x = some w`. -/
theorem decodeWord_eq_some_props {Sym N : Type} [DecidableEq Sym] {G : LCGGrammar Sym N}
    {x : Word} {w : List Sym} (hd : decodeWord G x = some w) :
    x.length = bitsPerSym G.terminals.length * w.length ∧
    (∀ a ∈ w, a ∈ G.terminals) ∧
    (∀ idx (hidx : idx < w.length),
      decodeNatFixed ((x.drop (bitsPerSym G.terminals.length * idx)).take
        (bitsPerSym G.terminals.length)) = idxOf w[idx] G.terminals) := by
  let B := bitsPerSym G.terminals.length
  have hB : 0 < B := bitsPerSym_pos _
  have aux : ∀ m (x : Word) (w : List Sym), x.length ≤ m →
      decodeWordAux G.terminals B hB x = some w →
      x.length = B * w.length ∧
      (∀ a ∈ w, a ∈ G.terminals) ∧
      (∀ idx (hidx : idx < w.length),
        decodeNatFixed ((x.drop (B * idx)).take B) = idxOf w[idx] G.terminals) := by
    intro m
    induction m with
    | zero =>
        intro x w hle hdec
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)] at hdec ⊢
        simp only [decodeWordAux, decodeWordAuxFuel, Option.some.injEq] at hdec; subst hdec
        exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | succ m ih =>
        intro x w hle hdec
        cases x with
        | nil =>
            simp only [decodeWordAux, decodeWordAuxFuel, Option.some.injEq] at hdec; subst hdec
            exact ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        | cons hd tl =>
            rw [decodeWordAux_cons] at hdec
            by_cases hlt : (hd :: tl).length < B
            · simp only [hlt, ↓reduceDIte] at hdec; cases hdec
            · simp only [hlt, ↓reduceDIte] at hdec
              cases hget : G.terminals[decodeNatFixed ((hd :: tl).take B)]? with
              | none => simp [hget] at hdec
              | some a =>
                  simp only [hget, Option.map_eq_some_iff] at hdec
                  rcases hdec with ⟨ws, hws, rfl⟩
                  have hdr_le : ((hd :: tl).drop B).length ≤ m := by
                    simp only [List.length_drop, List.length_cons] at hle ⊢; omega
                  rcases ih _ ws hdr_le hws with ⟨hlen_ws, hmem_ws, hget_ws⟩
                  have hlt_c : decodeNatFixed ((hd :: tl).take B) < G.terminals.length :=
                    Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hget; cases hget
                  have ha_eq : G.terminals[decodeNatFixed ((hd :: tl).take B)] = a := by
                    rw [List.getElem?_eq_getElem hlt_c] at hget; exact Option.some.inj hget
                  have ha_mem : a ∈ G.terminals := ha_eq ▸ List.getElem_mem hlt_c
                  have ha_idx : idxOf a G.terminals = decodeNatFixed ((hd :: tl).take B) := by
                    rw [← ha_eq]; exact idxOf_getElem_of_nodup G.terminals_nodup hlt_c
                  refine ⟨?_, ?_, ?_⟩
                  · simp only [List.length_drop, List.length_cons] at hlen_ws hlt ⊢; rw [Nat.mul_succ]; omega
                  · intro b hb; cases List.mem_cons.mp hb with
                    | inl h => exact h ▸ ha_mem
                    | inr hbm => exact hmem_ws b hbm
                  · intro idx hidx; cases idx with
                    | zero => simpa using ha_idx.symm
                    | succ idx' =>
                        have hidx' : idx' < ws.length := by simp only [List.length_cons] at hidx; omega
                        have hmul : B * (idx' + 1) = B + B * idx' := by rw [Nat.mul_succ, Nat.add_comm]
                        simp only [hmul, List.getElem_cons_succ, ← List.drop_drop]; exact hget_ws idx' hidx'
  exact aux x.length x w (Nat.le_refl _) hd

/-- Sum of a list of natural numbers (termination measure for `packK`). -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Halving every element strictly decreases `listSum` whenever at least one element is nonzero. -/
private theorem listSum_map_div2_lt {xs : List Nat} (h : xs.any (· != 0) = true) :
    listSum (xs.map (· / 2)) < listSum xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
      simp only [List.map_cons, listSum]
      have hle : ∀ l : List Nat, listSum (l.map (· / 2)) ≤ listSum l := fun l => by
        induction l with | nil => exact Nat.le_refl 0 | cons x rest ihr => simp [listSum]; omega
      simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with ha | hxs
      · have : a ≠ 0 := (by simpa using ha); have := hle xs; omega
      · have := ih hxs; omega

/-- Pack the low bit (`v % 2`) of each element of `xs` into an integer `< 2 ^ xs.length`. -/
def packLowBits : List Nat → Nat
  | [] => 0
  | v :: vs => (v % 2) + 2 * packLowBits vs

/-- Unpack `m` low bits (`0` or `1`) from `low`. -/
def unpackLowBits : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, low => (low % 2) :: unpackLowBits m (low / 2)

/-- `packLowBits xs < 2 ^ xs.length`. -/
theorem packLowBits_lt (xs : List Nat) : packLowBits xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [packLowBits]
  | cons v vs ih =>
      simp only [packLowBits, List.length_cons, Nat.pow_succ]
      omega

/-- `unpackLowBits xs.length (packLowBits xs) = xs.map (· % 2)`. -/
theorem unpackLowBits_packLowBits (xs : List Nat) :
    unpackLowBits xs.length (packLowBits xs) = xs.map (· % 2) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.length_cons, packLowBits, unpackLowBits, List.map_cons]
      have hmod : (v % 2 + 2 * packLowBits vs) % 2 = v % 2 := by omega
      have hdiv : (v % 2 + 2 * packLowBits vs) / 2 = packLowBits vs := by omega
      rw [hmod, hdiv, ih]

/-- Elementwise halving (`x / 2`), avoiding higher-order `.attach` wrappers in well-founded `packK`. -/
def mapDiv2 : List Nat → List Nat
  | [] => []
  | x :: xs => (x / 2) :: mapDiv2 xs

/-- `mapDiv2 xs = xs.map (· / 2)`. -/
private theorem mapDiv2_eq (xs : List Nat) : mapDiv2 xs = xs.map (· / 2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [mapDiv2, ih]

/-- `k`-way bit-interleaving packing of a list of natural numbers into a single `Nat`. -/
def packK (vals : List Nat) : Nat :=
  if h : vals.any (· != 0) = true then
    packLowBits vals + 2 ^ vals.length * packK (mapDiv2 vals)
  else 0
termination_by listSum vals
decreasing_by
  rw [mapDiv2_eq]
  exact listSum_map_div2_lt h

/-- Exact inverse of `packK` recovering a list of exact length `m`. -/
def unpackK (m : Nat) (n : Nat) : List Nat :=
  if m = 0 then []
  else if n = 0 then List.replicate m 0
  else
    let lows := unpackLowBits m (n % 2 ^ m)
    let highs := unpackK m (n / 2 ^ m)
    List.zipWith (fun lo hi => lo + 2 * hi) lows highs
termination_by n
decreasing_by
  have hge2 : 2 ≤ 2 ^ m := by
    cases m with
    | zero => contradiction
    | succ m' =>
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos m'
        omega
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹n ≠ 0›) hge2

/-- `packK vals = 0` iff every element of `vals` is `0`. -/
theorem packK_eq_zero_iff (vals : List Nat) : packK vals = 0 ↔ ∀ v ∈ vals, v = 0 := by
  have aux : ∀ s (vals : List Nat), listSum vals = s → (packK vals = 0 ↔ ∀ v ∈ vals, v = 0) := by
    intro s; refine Nat.strongRecOn s fun s ih vals hs => ?_
    rw [packK]; by_cases h : vals.any (· != 0) = true
    · simp only [h, ↓reduceDIte, mapDiv2_eq]; constructor
      · intro h0
        have hpos : 0 < 2 ^ vals.length := Nat.two_pow_pos _
        have hpl : packLowBits vals = 0 := by omega
        have hpk : packK (vals.map (· / 2)) = 0 :=
          (Nat.mul_eq_zero.mp (by omega : 2 ^ vals.length * packK (vals.map (· / 2)) = 0)).resolve_left
            (Nat.ne_of_gt hpos)
        have hdiv0 := (ih _ (hs ▸ listSum_map_div2_lt h) _ rfl).mp hpk
        have hall0 : ∀ m, ∀ b ∈ unpackLowBits m 0, b = 0 := by
          intro m; induction m with
          | zero => intro _ hb; cases hb
          | succ m ihm =>
              intro b hb; cases List.mem_cons.mp hb with
              | inl h => exact h
              | inr h => exact ihm b h
        have hlow := unpackLowBits_packLowBits vals; rw [hpl] at hlow
        intro v hv
        have hd0 : v / 2 = 0 := hdiv0 (v / 2) (List.mem_map.mpr ⟨v, hv, rfl⟩)
        have hm0 : v % 2 = 0 := hall0 vals.length (v % 2) (hlow ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
        omega
      · intro hall; exfalso; simp only [List.any_eq_true, bne_iff_ne] at h
        rcases h with ⟨v, hv, hne⟩; exact hne (hall v hv)
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, true_iff]
      intro v hv; by_cases hv0 : v = 0; · exact hv0
      · exfalso; exact h (List.any_eq_true.mpr ⟨v, hv, bne_iff_ne.mpr hv0⟩)
  exact aux (listSum vals) vals rfl

/-- `unpackK vals.length (packK vals) = vals` for every list `vals : List Nat`. -/
theorem unpackK_packK (vals : List Nat) : unpackK vals.length (packK vals) = vals := by
  have aux : ∀ s (vals : List Nat), listSum vals = s → unpackK vals.length (packK vals) = vals := by
    intro s; refine Nat.strongRecOn s fun s ih vals hs => ?_
    by_cases hm : vals.length = 0
    · rw [List.eq_nil_of_length_eq_zero hm, unpackK]; simp
    · by_cases h : vals.any (· != 0) = true
      · have hne0 : packK vals ≠ 0 := fun h0 => by
          have hall := (packK_eq_zero_iff vals).mp h0
          rcases List.any_eq_true.mp h with ⟨v, hv, hne⟩; exact (bne_iff_ne.mp hne) (hall v hv)
        have hstep : packK vals = packLowBits vals + 2 ^ vals.length * packK (vals.map (· / 2)) := by
          rw [packK]; simp [h, mapDiv2_eq]
        rw [unpackK]; simp only [hm, hne0, ↓reduceIte]; rw [hstep]
        have hplt : packLowBits vals < 2 ^ vals.length := packLowBits_lt vals
        have hmod : (packLowBits vals + 2 ^ vals.length * packK (vals.map (· / 2))) %
            2 ^ vals.length = packLowBits vals := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hplt]
        have hdiv : (packLowBits vals + 2 ^ vals.length * packK (vals.map (· / 2))) /
            2 ^ vals.length = packK (vals.map (· / 2)) := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hplt, Nat.zero_add]
        rw [hmod, hdiv, unpackLowBits_packLowBits]
        have hrec := ih _ (hs ▸ listSum_map_div2_lt h) (vals.map (· / 2)) rfl
        simp only [List.length_map] at hrec; rw [hrec]
        clear ih hs h hm hne0 hstep hplt hmod hdiv hrec
        induction vals with
        | nil => rfl
        | cons v vs ihv => simp only [List.map_cons, List.zipWith_cons_cons, ihv]; congr 1; omega
      · have hall0 : ∀ v ∈ vals, v = 0 := fun v hv => by
          by_cases hv0 : v = 0; · exact hv0
          · exfalso; exact h (List.any_eq_true.mpr ⟨v, hv, bne_iff_ne.mpr hv0⟩)
        rw [(packK_eq_zero_iff vals).mpr hall0, unpackK]; simp only [hm, ↓reduceIte]
        clear ih hs h hm
        induction vals with
        | nil => rfl
        | cons v vs ihv =>
            have hv0 : v = 0 := hall0 v (List.mem_cons_self ..); subst hv0
            simp only [List.length_cons, List.replicate_succ]
            congr 1; exact ihv fun u hu => hall0 u (List.mem_cons_of_mem 0 hu)
  exact aux (listSum vals) vals rfl

/-- Tight bit-width bound for `packK`: if every element of `vals` is `< 2 ^ W`, then
    `packK vals < 2 ^ (vals.length * W)`. -/
theorem packK_lt_two_pow {vals : List Nat} {W : Nat} (hb : ∀ v ∈ vals, v < 2 ^ W) :
    packK vals < 2 ^ (vals.length * W) := by
  induction W generalizing vals with
  | zero =>
      rw [(packK_eq_zero_iff vals).mpr fun v hv => by have := hb v hv; simp at this; omega]
      exact Nat.two_pow_pos _
  | succ W ih =>
      rw [packK]; by_cases h : vals.any (· != 0) = true
      · simp only [h, ↓reduceDIte, mapDiv2_eq]
        have hrec := ih (vals := vals.map (· / 2)) fun v hv => by
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; have := hb u hu; rw [Nat.pow_succ] at this; omega
        simp only [List.length_map] at hrec
        have hplt : packLowBits vals < 2 ^ vals.length := packLowBits_lt vals
        rw [show vals.length * (W + 1) = vals.length + vals.length * W by rw [Nat.mul_succ, Nat.add_comm],
          Nat.pow_add]
        have h1 : 2 ^ vals.length * packK (vals.map (· / 2)) + 2 ^ vals.length ≤
            2 ^ vals.length * 2 ^ (vals.length * W) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hrec
        omega
      · simp only [h, Bool.false_eq_true, ↓reduceDIte]; exact Nat.two_pow_pos _

/-! ## Section 2: Succinct `(Z', i)` Parser with All Three Soundness Guards -/

/-- Check whether `pat` occurs verbatim starting at index `start` in `w`. -/
def matchSubword {Sym : Type} [DecidableEq Sym] (w : List Sym) (start : Nat) (pat : List Sym) :
    Bool :=
  start + pat.length ≤ w.length && ((w.drop start).take pat.length == pat)

/-- Exact specification of `matchSubword`. -/
theorem matchSubword_eq_true_iff {Sym : Type} [DecidableEq Sym] {w pat : List Sym} {start : Nat} :
    matchSubword w start pat = true ↔
      start + pat.length ≤ w.length ∧ (w.drop start).take pat.length = pat := by
  simp [matchSubword]

/-- Initial slot vector of length `|N|` with `G.start ↦ some 0` (encoded as `1`) and all other
    nonterminals absent (`0`). -/
def initSlotVec {Sym N : Type} [DecidableEq N] (G : LCGGrammar Sym N) : List Nat :=
  (List.replicate G.nonterms.length 0).set (idxOf G.start G.nonterms) 1

/-- Empty slot vector of length `M` (all slots `0`). -/
def emptySlotVec (M : Nat) : List Nat :=
  List.replicate M 0

/-- Process a list of aligned conjuncts `cs` for active nonterminal `(A, vlen)` at position `i`
    on `w`, enforcing Guard 2 (`i + 1 + |v'| + vlen ≤ n`) and Guard 3 (rejecting nonterminal slot
    collisions `oldVlen ≠ vlen + |v'|` so `|Z'| ≤ |N|` holds uniformly on all inputs). -/
def succinctProcessConj {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (w : List Sym) (i vlen : Nat) :
    List (Conjunct Sym N) → List Nat → Option (List Nat)
  | [], nextZ => some nextZ
  | c :: rest, nextZ =>
      if i + 1 + c.right.length + vlen ≤ w.length then
        if matchSubword w (w.length - vlen - c.right.length) c.right then
          let qB := idxOf c.nt G.nonterms
          let newVlen := vlen + c.right.length
          match nextZ[qB]? with
          | some 0 => succinctProcessConj G w i vlen rest (nextZ.set qB (newVlen + 1))
          | some (old + 1) =>
              if old == newVlen then succinctProcessConj G w i vlen rest nextZ else none
          | none => none
        else none
      else none

/-- Structural fuel-bounded helper processing nonterminal slots `q .. |N| - 1` of `curZ`. -/
private def succinctStepFromFuel {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat) (curZ : List Nat) :
    Nat → Nat → List Nat → Option (List Nat)
  | 0, _, nextZ => some nextZ
  | d + 1, q, nextZ =>
      if hq : q < G.nonterms.length then
        match curZ[q]? with
        | some (vlen + 1) =>
            match tbl G.nonterms[q] (firstK 1 (w.drop i)) with
            | none => none
            | some (.term y) =>
                if i + y.length + vlen == w.length && matchSubword w i y then
                  succinctStepFromFuel G tbl w i curZ d (q + 1) nextZ
                else none
            | some (.conj cs) =>
                match w[i]? with
                | none => none
                | some a =>
                    if cs.all (fun c => c.left == [a]) then
                      match succinctProcessConj G w i vlen cs nextZ with
                      | none => none
                      | some nextZ' => succinctStepFromFuel G tbl w i curZ d (q + 1) nextZ'
                    else none
        | _ => succinctStepFromFuel G tbl w i curZ d (q + 1) nextZ
      else some nextZ

/-- Process nonterminal slots `q, q + 1, ..., |N| - 1` of `curZ` at position `i` on `w`,
    enforcing Guard 1 (`i + |y| + vlen = n` on terminal rules), Guard 2, and Guard 3. -/
def succinctStepFrom {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat)
    (curZ : List Nat) (q : Nat) (nextZ : List Nat) : Option (List Nat) :=
  succinctStepFromFuel G tbl w i curZ (G.nonterms.length - q) q nextZ

/-- Exact one-slot unfolding equation for `succinctStepFrom`. -/
private theorem succinctStepFrom_eq {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat)
    (curZ : List Nat) (q : Nat) (nextZ : List Nat) :
    succinctStepFrom G tbl w i curZ q nextZ =
      if hq : q < G.nonterms.length then
        match curZ[q]? with
        | some (vlen + 1) =>
            match tbl G.nonterms[q] (firstK 1 (w.drop i)) with
            | none => none
            | some (.term y) =>
                if i + y.length + vlen == w.length && matchSubword w i y then
                  succinctStepFrom G tbl w i curZ (q + 1) nextZ
                else none
            | some (.conj cs) =>
                match w[i]? with
                | none => none
                | some a =>
                    if cs.all (fun c => c.left == [a]) then
                      match succinctProcessConj G w i vlen cs nextZ with
                      | none => none
                      | some nextZ' => succinctStepFrom G tbl w i curZ (q + 1) nextZ'
                    else none
        | _ => succinctStepFrom G tbl w i curZ (q + 1) nextZ
      else some nextZ := by
  by_cases hq : q < G.nonterms.length
  · have hsub : G.nonterms.length - q = (G.nonterms.length - (q + 1)) + 1 := by omega
    simp only [succinctStepFrom, hsub, succinctStepFromFuel, hq, ↓reduceDIte]
  · have hsub : G.nonterms.length - q = 0 := by omega
    simp only [succinctStepFrom, hsub, succinctStepFromFuel, hq, ↓reduceDIte]

/-- One full position step `i → i + 1` of the succinct `(Z', i)` parser. -/
def succinctStep {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat)
    (curZ : List Nat) : Option (List Nat) :=
  succinctStepFrom G tbl w i curZ 0 (emptySlotVec G.nonterms.length)

/-- Structural fuel-bounded loop driving `succinctRunFrom`. -/
private def succinctRunFromFuel {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) :
    Nat → Nat → List Nat → Bool
  | 0, _, curZ => curZ == emptySlotVec G.nonterms.length
  | d + 1, i, curZ =>
      match succinctStep G tbl w i curZ with
      | none => false
      | some nextZ => succinctRunFromFuel G tbl w d (i + 1) nextZ

/-- Run the succinct parser from position `i` through `w.length`, accepting iff all steps
    succeed and the final slot vector after step `w.length` is all zeros. -/
def succinctRunFrom {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym)
    (i : Nat) (curZ : List Nat) : Bool :=
  succinctRunFromFuel G tbl w (w.length + 1 - i) i curZ

/-- Exact one-position unfolding equation for `succinctRunFrom`. -/
private theorem succinctRunFrom_eq {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat) (curZ : List Nat) :
    succinctRunFrom G tbl w i curZ =
      if _hi : i ≤ w.length then
        match succinctStep G tbl w i curZ with
        | none => false
        | some nextZ => succinctRunFrom G tbl w (i + 1) nextZ
      else curZ == emptySlotVec G.nonterms.length := by
  by_cases hi : i ≤ w.length
  · have hsub : w.length + 1 - i = (w.length + 1 - (i + 1)) + 1 := by omega
    simp only [succinctRunFrom, hsub, succinctRunFromFuel, hi, ↓reduceDIte]
  · have hsub : w.length + 1 - i = 0 := by omega
    simp only [succinctRunFrom, hsub, succinctRunFromFuel, hi, ↓reduceDIte]

/-- Top-level Boolean acceptance predicate of the guarded succinct `(Z', i)` parser. -/
def succinctParserAccepts {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) : Bool :=
  succinctRunFrom G tbl w 0 (initSlotVec G)

/-- Membership in `l.set i a` implies membership in `l` or equality with `a`. -/
private theorem mem_set_or {α : Type} {l : List α} {i : Nat} {a b : α} (h : b ∈ l.set i a) :
    b ∈ l ∨ b = a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.set_cons_zero, List.mem_cons] at h
          rcases h with rfl | hm
          · exact Or.inr rfl
          · exact Or.inl (List.mem_cons_of_mem x hm)
      | succ i' =>
          simp only [List.set_cons_succ, List.mem_cons] at h
          rcases h with rfl | hm
          · exact Or.inl (List.mem_cons_self ..)
          · rcases ih hm with hm' | rfl
            · exact Or.inl (List.mem_cons_of_mem x hm')
            · exact Or.inr rfl

/-- Preserved length and value invariants of `succinctProcessConj`: every entry in `nextZ'`
    is bounded by `w.length + 1`, existing nonzero entries are preserved, and every conjunct
    in `cs` is recorded in `nextZ'` with its verified suffix length. -/
theorem succinctProcessConj_props {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {w : List Sym} {i vlen : Nat}
    {cs : List (Conjunct Sym N)} {nextZ nextZ' : List Nat}
    (hlen : nextZ.length = G.nonterms.length)
    (hb : ∀ v ∈ nextZ, v ≤ w.length + 1)
    (hproc : succinctProcessConj G w i vlen cs nextZ = some nextZ') :
    nextZ'.length = G.nonterms.length ∧
    (∀ v ∈ nextZ', v ≤ w.length + 1) ∧
    (∀ (q vl : Nat), nextZ[q]? = some (vl + 1) → nextZ'[q]? = some (vl + 1)) ∧
    (∀ c ∈ cs,
      i + 1 + c.right.length + vlen ≤ w.length ∧
      (w.drop (w.length - vlen - c.right.length)).take c.right.length = c.right ∧
      nextZ'[idxOf c.nt G.nonterms]? = some (vlen + c.right.length + 1)) ∧
    (∀ (q vl : Nat), nextZ'[q]? = some (vl + 1) →
      nextZ[q]? = some (vl + 1) ∨
      ∃ c ∈ cs, idxOf c.nt G.nonterms = q ∧ vl = vlen + c.right.length) := by
  induction cs generalizing nextZ with
  | nil =>
      simp only [succinctProcessConj, Option.some.injEq] at hproc
      subst hproc
      exact ⟨hlen, hb, fun _ _ h => h, (fun _ h => by cases h), fun _ _ h => Or.inl h⟩
  | cons c rest ih =>
      simp only [succinctProcessConj] at hproc
      by_cases hguard : i + 1 + c.right.length + vlen ≤ w.length
      · simp only [hguard, ↓reduceIte] at hproc
        cases hm : matchSubword w (w.length - vlen - c.right.length) c.right with
        | false => simp [hm] at hproc
        | true =>
            simp only [hm, ↓reduceIte] at hproc
            have hmatch := (matchSubword_eq_true_iff.mp hm).2
            cases hslot : nextZ[idxOf c.nt G.nonterms]? with
            | none => simp [hslot] at hproc
            | some slotVal =>
                have hqlt : idxOf c.nt G.nonterms < nextZ.length :=
                  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hslot; cases hslot
                cases slotVal with
                | zero =>
                    simp only [hslot] at hproc
                    let mid := nextZ.set (idxOf c.nt G.nonterms) (vlen + c.right.length + 1)
                    have hmid_len : mid.length = G.nonterms.length := by
                      simp [mid, hlen]
                    have hmid_b : ∀ v ∈ mid, v ≤ w.length + 1 := by
                      intro v hv
                      rcases mem_set_or hv with hmem | rfl
                      · exact hb v hmem
                      · omega
                    rcases ih hmid_len hmid_b hproc with ⟨hl', hb', hpres', hcs', hback'⟩
                    have hmid_at : mid[idxOf c.nt G.nonterms]? = some (vlen + c.right.length + 1) := by
                      simp [mid, List.getElem?_set_self hqlt]
                    refine ⟨hl', hb', ?_, ?_, ?_⟩
                    · intro q vl hq
                      apply hpres'
                      by_cases hqe : q = idxOf c.nt G.nonterms
                      · subst hqe; rw [hslot] at hq; cases hq
                      · simp [mid, List.getElem?_set_ne (Ne.symm hqe), hq]
                    · intro c0 hc0
                      rcases List.mem_cons.mp hc0 with rfl | hmem
                      · exact ⟨hguard, hmatch, hpres' _ _ hmid_at⟩
                      · exact hcs' c0 hmem
                    · intro q vl hq
                      rcases hback' q vl hq with hmidq | ⟨c1, hc1, hq1, hvl1⟩
                      · by_cases hqe : q = idxOf c.nt G.nonterms
                        · subst hqe
                          rw [hmid_at] at hmidq
                          injection hmidq with hveq
                          exact Or.inr ⟨c, List.mem_cons_self .., rfl, by omega⟩
                        · simp only [mid, List.getElem?_set_ne (Ne.symm hqe)] at hmidq
                          exact Or.inl hmidq
                      · exact Or.inr ⟨c1, List.mem_cons_of_mem c hc1, hq1, hvl1⟩
                | succ old =>
                    simp only [hslot] at hproc
                    cases heq : (old == vlen + c.right.length) with
                    | false => simp [heq] at hproc
                    | true =>
                        simp only [heq, ↓reduceIte] at hproc
                        have hold : old = vlen + c.right.length := by simpa using heq
                        rcases ih hlen hb hproc with ⟨hl', hb', hpres', hcs', hback'⟩
                        refine ⟨hl', hb', hpres', ?_, ?_⟩
                        · intro c0 hc0
                          rcases List.mem_cons.mp hc0 with rfl | hmem
                          · exact ⟨hguard, hmatch, hpres' _ _ (hold ▸ hslot)⟩
                          · exact hcs' c0 hmem
                        · intro q vl hq
                          rcases hback' q vl hq with holdq | ⟨c1, hc1, hq1, hvl1⟩
                          · exact Or.inl holdq
                          · exact Or.inr ⟨c1, List.mem_cons_of_mem c hc1, hq1, hvl1⟩
      · simp [hguard] at hproc

/-- Structural invariants of `succinctStepFrom` (preserving bounds and linking every active slot
    in `curZ` to either a verified terminal span or spawned conjuncts in `nextZ'`). -/
theorem succinctStepFrom_props {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {w : List Sym} {i : Nat}
    {curZ nextZ nextZ' : List Nat} {q0 : Nat}
    (hlen : nextZ.length = G.nonterms.length)
    (hb : ∀ v ∈ nextZ, v ≤ w.length + 1)
    (hstep : succinctStepFrom G tbl w i curZ q0 nextZ = some nextZ') :
    nextZ'.length = G.nonterms.length ∧
    (∀ v ∈ nextZ', v ≤ w.length + 1) ∧
    (∀ (q vl : Nat), nextZ[q]? = some (vl + 1) → nextZ'[q]? = some (vl + 1)) ∧
    (∀ q (hq : q < G.nonterms.length), q0 ≤ q → ∀ vlen,
      curZ[q]? = some (vlen + 1) →
      match tbl G.nonterms[q] (firstK 1 (w.drop i)) with
      | none => False
      | some (.term y) =>
          i + y.length + vlen = w.length ∧ (w.drop i).take y.length = y
      | some (.conj cs) =>
          ∃ a, w[i]? = some a ∧ (∀ c ∈ cs, c.left = [a]) ∧
            ∀ c ∈ cs, i + 1 + c.right.length + vlen ≤ w.length ∧
              (w.drop (w.length - vlen - c.right.length)).take c.right.length = c.right ∧
              nextZ'[idxOf c.nt G.nonterms]? = some (vlen + c.right.length + 1)) := by
  have aux : ∀ d q0 (nextZ : List Nat),
      G.nonterms.length - q0 = d →
      nextZ.length = G.nonterms.length → (∀ v ∈ nextZ, v ≤ w.length + 1) →
      succinctStepFrom G tbl w i curZ q0 nextZ = some nextZ' →
      nextZ'.length = G.nonterms.length ∧
      (∀ v ∈ nextZ', v ≤ w.length + 1) ∧
      (∀ (q vl : Nat), nextZ[q]? = some (vl + 1) → nextZ'[q]? = some (vl + 1)) ∧
      (∀ q (hq : q < G.nonterms.length), q0 ≤ q → ∀ vlen,
        curZ[q]? = some (vlen + 1) →
        match tbl G.nonterms[q] (firstK 1 (w.drop i)) with
        | none => False
        | some (.term y) =>
            i + y.length + vlen = w.length ∧ (w.drop i).take y.length = y
        | some (.conj cs) =>
            ∃ a, w[i]? = some a ∧ (∀ c ∈ cs, c.left = [a]) ∧
              ∀ c ∈ cs, i + 1 + c.right.length + vlen ≤ w.length ∧
                (w.drop (w.length - vlen - c.right.length)).take c.right.length = c.right ∧
                nextZ'[idxOf c.nt G.nonterms]? = some (vlen + c.right.length + 1)) := by
    intro d
    induction d with
    | zero =>
        intro q0 nextZ hd hlen hb hstep
        rw [succinctStepFrom_eq] at hstep
        simp only [show ¬ q0 < G.nonterms.length by omega, ↓reduceDIte, Option.some.injEq] at hstep
        subst hstep; exact ⟨hlen, hb, fun _ _ h => h, fun q hq hge => by omega⟩
    | succ d ih =>
        intro q0 nextZ hd hlen hb hstep
        have hq0 : q0 < G.nonterms.length := by omega
        rw [succinctStepFrom_eq] at hstep; simp only [hq0, ↓reduceDIte] at hstep
        cases hcur : curZ[q0]? with
        | none =>
            simp only [hcur] at hstep
            rcases ih (q0 + 1) nextZ (by omega) hlen hb hstep with ⟨hl', hb', hp', hall'⟩
            refine ⟨hl', hb', hp', fun q hq hge vlen hcq => ?_⟩
            by_cases hqe : q = q0; · subst hqe; rw [hcur] at hcq; cases hcq
            · exact hall' q hq (by omega) vlen hcq
        | some slotVal =>
            cases slotVal with
            | zero =>
                simp only [hcur] at hstep
                rcases ih (q0 + 1) nextZ (by omega) hlen hb hstep with ⟨hl', hb', hp', hall'⟩
                refine ⟨hl', hb', hp', fun q hq hge vlen hcq => ?_⟩
                by_cases hqe : q = q0; · subst hqe; rw [hcur] at hcq; cases hcq
                · exact hall' q hq (by omega) vlen hcq
            | succ vlen0 =>
                simp only [hcur] at hstep
                cases ht : tbl G.nonterms[q0] (firstK 1 (w.drop i)) with
                | none => simp [ht] at hstep
                | some rhs =>
                    simp only [ht] at hstep
                    cases rhs with
                    | term y =>
                        cases hchk : (i + y.length + vlen0 == w.length && matchSubword w i y) with
                        | false => simp [hchk] at hstep
                        | true =>
                            simp only [hchk, ↓reduceIte] at hstep
                            rcases (Bool.and_eq_true _ _).mp hchk with ⟨heq_b, hm_b⟩
                            rcases ih (q0 + 1) nextZ (by omega) hlen hb hstep with ⟨hl', hb', hp', hall'⟩
                            refine ⟨hl', hb', hp', fun q hq hge vlen hcq => ?_⟩
                            by_cases hqe : q = q0
                            · subst hqe; rw [hcur] at hcq; injection hcq with hveq; injection hveq with hveq
                              subst hveq; rw [ht]; exact ⟨by simpa using heq_b, (matchSubword_eq_true_iff.mp hm_b).2⟩
                            · exact hall' q hq (by omega) vlen hcq
                    | conj cs =>
                        cases hwi : w[i]? with
                        | none => simp [hwi] at hstep
                        | some a =>
                            simp only [hwi] at hstep
                            cases hall_a : cs.all (fun c => c.left == [a]) with
                            | false => simp [hall_a] at hstep
                            | true =>
                                simp only [hall_a, ↓reduceIte] at hstep
                                cases hpc : succinctProcessConj G w i vlen0 cs nextZ with
                                | none => simp [hpc] at hstep
                                | some mid =>
                                    simp only [hpc] at hstep
                                    rcases succinctProcessConj_props hlen hb hpc with ⟨hml, hmb, hmp, hmcs, _⟩
                                    rcases ih (q0 + 1) mid (by omega) hml hmb hstep with ⟨hl', hb', hp', hall'⟩
                                    refine ⟨hl', hb', fun q vl hq => hp' q vl (hmp q vl hq),
                                      fun q hq hge vlen hcq => ?_⟩
                                    by_cases hqe : q = q0
                                    · subst hqe; rw [hcur] at hcq; injection hcq with hveq; injection hveq with hveq
                                      subst hveq; rw [ht]
                                      refine ⟨a, rfl, fun c hc => by
                                        rw [List.all_eq_true] at hall_a; simpa using hall_a c hc,
                                        fun c hc => by
                                          rcases hmcs c hc with ⟨hg, hm, hnext⟩
                                          exact ⟨hg, hm, hp' _ _ hnext⟩⟩
                                    · simpa [hwi] using hall' q hq (by omega) vlen hcq
  exact aux (G.nonterms.length - q0) q0 nextZ rfl hlen hb hstep

/-- Helper splitting a contiguous slice of `w` into `[w[i]] ++ middle ++ rightSuffix`. -/
private theorem slice_split_conj {Sym : Type} {w v' : List Sym} {i vlen : Nat} {a : Sym}
    (hwi : w[i]? = some a)
    (hguard : i + 1 + v'.length + vlen ≤ w.length)
    (hv' : (w.drop (w.length - vlen - v'.length)).take v'.length = v') :
    [a] ++ (w.drop (i + 1)).take (w.length - (vlen + v'.length) - (i + 1)) ++ v' =
      (w.drop i).take (w.length - vlen - i) := by
  have hilt : i < w.length := by omega
  have hwa : w[i] = a := by rw [List.getElem?_eq_getElem hilt] at hwi; exact Option.some.inj hwi
  have hdrop_i : w.drop i = a :: w.drop (i + 1) := by
    rw [← hwa]; exact List.drop_eq_getElem_cons hilt
  have hlen_sub : w.length - vlen - i = (w.length - vlen - (i + 1)) + 1 := by omega
  rw [hdrop_i, hlen_sub, List.take_succ_cons]
  simp only [List.cons_append, List.nil_append]
  congr 1
  have hsplit : w.length - vlen - (i + 1) =
      (w.length - (vlen + v'.length) - (i + 1)) + v'.length := by omega
  rw [hsplit, List.take_add]
  congr 1
  rw [List.drop_drop]
  have hoff : i + 1 + (w.length - (vlen + v'.length) - (i + 1)) =
      w.length - vlen - v'.length := by omega
  rw [hoff, hv']

/-- **Soundness of the Guarded Succinct `(Z', i)` Parser:** If `succinctParserAccepts G tbl w = true`
    for an aligned `LL(1)` grammar `(G, tbl)`, then `InLang G w`. -/
theorem succinctParser_sound {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) {w : List Sym}
    (hacc : succinctParserAccepts G tbl w = true) :
    InLang G w := by
  have hdown : ∀ d i curZ, i + d = w.length + 1 → i ≤ w.length →
      succinctRunFrom G tbl w i curZ = true →
      ∀ q (hq : q < G.nonterms.length) vlen, curZ[q]? = some (vlen + 1) →
        i + vlen ≤ w.length ∧
        LCGDerives G G.nonterms[q] ((w.drop i).take (w.length - vlen - i)) := by
    intro d
    induction d with
    | zero => intro i _ hd hle; omega
    | succ d ih =>
        intro i curZ hd hle hrun q hq vlen hcq
        rw [succinctRunFrom_eq] at hrun
        simp only [hle, ↓reduceDIte] at hrun
        cases hst : succinctStep G tbl w i curZ with
        | none => simp [hst] at hrun
        | some nextZ =>
            simp only [hst] at hrun
            have hempty_len : (emptySlotVec G.nonterms.length).length = G.nonterms.length := by
              simp [emptySlotVec]
            have hempty_b : ∀ v ∈ emptySlotVec G.nonterms.length, v ≤ w.length + 1 := by
              intro v hv; simp only [emptySlotVec, List.mem_replicate] at hv; omega
            rcases succinctStepFrom_props hempty_len hempty_b hst with ⟨_, _, _, hall⟩
            have hq_spec := hall q hq (Nat.zero_le q) vlen hcq
            cases ht : tbl G.nonterms[q] (firstK 1 (w.drop i)) with
            | none => simp [ht] at hq_spec
            | some rhs =>
                simp only [ht] at hq_spec
                have hrule := hll.table_sound _ _ _ ht
                cases rhs with
                | term y =>
                    rcases hq_spec with ⟨heq_len, hmy⟩
                    have hsub_len : w.length - vlen - i = y.length := by omega
                    rw [hsub_len, hmy]
                    exact ⟨by omega, .term hrule⟩
                | conj cs =>
                    rcases hq_spec with ⟨a, hwi, ha_cs, hcs_spec⟩
                    have hne : cs ≠ [] := (hal _ hrule).1
                    have hilt : i < w.length := Nat.lt_of_not_ge fun hge => by
                      rw [List.getElem?_eq_none hge] at hwi; cases hwi
                    have hvlen_le : i + vlen ≤ w.length := by
                      cases cs with
                      | nil => exact absurd rfl hne
                      | cons c0 cs0 =>
                          have := (hcs_spec c0 (List.mem_cons_self ..)).1; omega
                    refine ⟨hvlen_le, .conj hrule hne (lcgDerivesAll_iff.mpr fun c hc => ?_)⟩
                    rcases hcs_spec c hc with ⟨hguard, hmatch, hnext⟩
                    have hcnt_mem : c.nt ∈ G.nonterms := (G.rules_wf _ hrule).2.2 c hc |>.1
                    have hqB := idxOf_spec hcnt_mem
                    have hih := ih (i + 1) nextZ (by omega) (by omega) hrun
                      (idxOf c.nt G.nonterms) hqB.1 (vlen + c.right.length) hnext
                    have hnt_eq : G.nonterms[idxOf c.nt G.nonterms] = c.nt := by
                      rw [List.getElem?_eq_getElem hqB.1] at hqB
                      exact Option.some.inj hqB.2
                    rw [hnt_eq] at hih
                    refine ⟨(w.drop (i + 1)).take (w.length - (vlen + c.right.length) - (i + 1)),
                      ?_, hih.2⟩
                    rw [ha_cs c hc]
                    exact slice_split_conj hwi hguard hmatch
  have hS := idxOf_spec G.start_mem
  have hinit_at : (initSlotVec G)[idxOf G.start G.nonterms]? = some 1 := by
    simp [initSlotVec, hS.1]
  have hres := hdown (w.length + 1) 0 (initSlotVec G) (by omega) (Nat.zero_le _) hacc
    (idxOf G.start G.nonterms) hS.1 0 hinit_at
  have hS_eq : G.nonterms[idxOf G.start G.nonterms] = G.start := by
    rw [List.getElem?_eq_getElem hS.1] at hS
    exact Option.some.inj hS.2
  rw [hS_eq] at hres
  simpa [InLang, List.take_length] using hres.2

/-- Helper recovering a pre-image element from `stackStepRaw tbl rem Z = some Z'`. -/
private theorem stackStepRaw_mem_aux {Sym N : Type} [DecidableEq Sym]
    {tbl : LLTable Sym N} {rem : List Sym} {Z Z' : List (N × List Sym)}
    (h : stackStepRaw tbl rem Z = some Z') :
    ∀ e' ∈ Z', ∃ e ∈ Z, ∃ sp, stackStepElem tbl rem e = some sp ∧ e' ∈ sp := by
  induction Z generalizing Z' with
  | nil =>
      simp only [stackStepRaw, Option.some.injEq] at h; subst h
      intro _ hm; cases hm
  | cons e es ih =>
      simp only [stackStepRaw] at h
      cases h1 : stackStepElem tbl rem e with
      | none => simp [h1] at h
      | some sp =>
          cases h2 : stackStepRaw tbl rem es with
          | none => simp [h1, h2] at h
          | some rest =>
              simp only [h1, h2, Option.some.injEq] at h; subst h
              intro e' he'
              rcases List.mem_append.mp he' with hm | hm
              · exact ⟨e, List.mem_cons_self .., sp, h1, hm⟩
              · rcases ih h2 e' hm with ⟨e0, he0, sp0, hsp0, hm0⟩
                exact ⟨e0, List.mem_cons_of_mem e he0, sp0, hsp0, hm0⟩

/-- **Completeness of the Guarded Succinct `(Z', i)` Parser:** On every member `w ∈ L(G)` of an
    aligned `LL(1)` grammar `(G, tbl)`, `succinctParserAccepts G tbl w = true` (by Lemmas 7 & 8). -/
theorem succinctParser_complete {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) {w : List Sym}
    (hmem : InLang G w) :
    succinctParserAccepts G tbl w = true := by
  rcases lcgDerives_iff_exists_tree.mp hmem with ⟨t, hv, hroot, hyield⟩
  rcases olkhovsky21_lemma7_stack_complete hal hll hv hroot hyield with ⟨hpref, hend⟩
  -- For every `i ≤ w.length`, show `Z'_i` matches `Z_i` slot-for-slot
  have hmatch_Z : ∀ i ≤ w.length,
      ∃ Z_i Z'_i,
        stackTrace G tbl w i = some Z_i ∧
        Z'_i.length = G.nonterms.length ∧
        (∀ q (hq : q < G.nonterms.length) vlen,
          Z'_i[q]? = some (vlen + 1) ↔ ∃ v, (G.nonterms[q], v) ∈ Z_i ∧ v.length = vlen) ∧
        (succinctRunFrom G tbl w 0 (initSlotVec G) = succinctRunFrom G tbl w i Z'_i) := by
    intro i
    induction i with
    | zero =>
        intro _
        rcases hpref 0 (Nat.zero_le _) with ⟨Z_0, ht0, _, hiff0⟩
        have hZ0 : Z_0 = [(G.start, [])] := by
          simp only [stackTrace, Option.some.injEq] at ht0; exact ht0.symm
        subst hZ0
        refine ⟨[(G.start, [])], initSlotVec G, rfl, by simp [initSlotVec], ?_, rfl⟩
        intro q hq vlen
        have hS := idxOf_spec G.start_mem
        by_cases hqe : q = idxOf G.start G.nonterms
        · subst hqe
          have hS_eq : G.nonterms[idxOf G.start G.nonterms] = G.start := by
            rw [List.getElem?_eq_getElem hS.1] at hS; exact Option.some.inj hS.2
          have hinit_self : (initSlotVec G)[idxOf G.start G.nonterms]? = some 1 := by
            simp [initSlotVec, hS.1]
          rw [hinit_self, hS_eq]
          constructor
          · intro h0; injection h0 with h1; exact ⟨[], List.mem_singleton.mpr rfl, by simp; omega⟩
          · rintro ⟨v, hv_mem, hvl⟩
            rcases List.mem_singleton.mp hv_mem with hpeq
            injection hpeq with _ hv0; subst hv0
            simp only [List.length_nil] at hvl; subst hvl; rfl
        · have hne_nt : G.nonterms[q] ≠ G.start := fun heq => by
            have := idxOf_getElem_of_nodup G.nonterms_nodup hq
            rw [heq] at this; exact hqe this.symm
          have hinit_ne : (initSlotVec G)[q]? = some 0 := by
            rw [initSlotVec, List.getElem?_set_ne (Ne.symm hqe)]; simp [hq]
          rw [hinit_ne]
          constructor
          · intro h; cases h
          · rintro ⟨v, hv_mem, _⟩
            rcases List.mem_singleton.mp hv_mem with hpeq
            injection hpeq with hnt _
            exact absurd hnt hne_nt
    | succ i ih =>
        intro hle
        rcases ih (by omega) with ⟨Z_i, Z'_i, hti, hlen_i, hslot_i, hrun_eq⟩
        rcases hpref i (by omega) with ⟨Z_i', hti', _, hiff_i⟩
        rw [hti] at hti'; injection hti' with heqZi; subst heqZi
        rcases hpref (i + 1) hle with ⟨Z_next, hti1, _, hiff_next⟩
        rcases olkhovsky21_stack_card_le_nonterms hal hll hmem (i + 1) hle with
          ⟨Z_next', hti1', _, huniq_next, _⟩
        rw [hti1] at hti1'; injection hti1' with heqZn; subst heqZn
        have hilt : i < w.length := by omega
        have hstep_full : stackStep tbl (w.drop i) Z_i = some Z_next := by
          simpa [stackTrace, hti] using hti1
        simp only [stackStep, Option.map_eq_some_iff] at hstep_full
        rcases hstep_full with ⟨raw, hraw, hdedup⟩
        -- Build `succinctStepFrom` cleanly by induction on `G.nonterms.length - q`
        have hinv_step : ∀ d q (acc : List Nat),
            G.nonterms.length - q = d →
            acc.length = G.nonterms.length →
            (∀ r (hr : r < G.nonterms.length) vl, acc[r]? = some (vl + 1) →
              ∃ v, (G.nonterms[r], v) ∈ Z_next ∧ v.length = vl) →
            (∀ r (hr : r < G.nonterms.length) (hrq : r < q) vlen,
              Z'_i[r]? = some (vlen + 1) →
              ∀ cs, tbl G.nonterms[r] (firstK 1 (w.drop i)) = some (.conj cs) →
                ∀ c ∈ cs, acc[idxOf c.nt G.nonterms]? = some (vlen + c.right.length + 1)) →
            ∃ Z'_next, succinctStepFrom G tbl w i Z'_i q acc = some Z'_next ∧
              Z'_next.length = G.nonterms.length ∧
              (∀ r (hr : r < G.nonterms.length) vl, Z'_next[r]? = some (vl + 1) →
                ∃ v, (G.nonterms[r], v) ∈ Z_next ∧ v.length = vl) ∧
              (∀ r (hr : r < G.nonterms.length) vlen,
                Z'_i[r]? = some (vlen + 1) →
                ∀ cs, tbl G.nonterms[r] (firstK 1 (w.drop i)) = some (.conj cs) →
                  ∀ c ∈ cs, Z'_next[idxOf c.nt G.nonterms]? = some (vlen + c.right.length + 1)) := by
          intro d
          induction d with
          | zero =>
              intro q acc hd halen hacc_sub hacc_cov
              have hnlt : ¬ q < G.nonterms.length := by omega
              refine ⟨acc, by rw [succinctStepFrom_eq]; simp [hnlt], halen, hacc_sub,
                fun r hr => hacc_cov r hr (by omega)⟩
          | succ d ihd =>
              intro q acc hd halen hacc_sub hacc_cov
              have hq : q < G.nonterms.length := by omega
              rw [succinctStepFrom_eq]
              simp only [hq, ↓reduceDIte]
              cases hcur : Z'_i[q]? with
              | none =>
                  exact ihd (q + 1) acc (by omega) halen hacc_sub fun r hr hrq vlen hcr => by
                    by_cases hre : r = q
                    · subst hre; rw [hcur] at hcr; cases hcr
                    · exact hacc_cov r hr (by omega) vlen hcr
              | some sv =>
                  cases sv with
                  | zero =>
                      exact ihd (q + 1) acc (by omega) halen hacc_sub fun r hr hrq vlen hcr => by
                        by_cases hre : r = q
                        · subst hre; rw [hcur] at hcr; cases hcr
                        · exact hacc_cov r hr (by omega) vlen hcr
                  | succ vlen =>
                      rcases (hslot_i q hq vlen).mp hcur with ⟨v, hAv, hvlen⟩
                      rcases (hiff_i _ v).mp hAv with ⟨sub, hocc, hsr⟩
                      have hp := subtreeOcc_props hv hocc
                      have hsub_rem : sub.yield ++ v = w.drop i := by
                        apply append_cancel_left (l := w.take i)
                        rw [← List.append_assoc, hp.2.1, hyield, List.take_append_drop]
                      have hpred := hll.predict t (w.take i) v sub hv hroot hocc
                      rw [hsr, hsub_rem] at hpred
                      rw [hpred]
                      cases sub with
                      | term A₀ y =>
                          simp only [LCGParseTree.rootRHS]
                          simp only [LCGParseTree.yield] at hsub_rem
                          have hlen_y : i + y.length + vlen = w.length := by
                            have := congrArg List.length hsub_rem
                            simp only [List.length_append, List.length_drop, hvlen] at this
                            omega
                          have hmy : matchSubword w i y = true := by
                            rw [matchSubword_eq_true_iff]
                            refine ⟨by omega, ?_⟩
                            rw [← hsub_rem, List.take_left]
                          simp only [hlen_y, beq_self_eq_true, hmy, Bool.and_self, ↓reduceIte]
                          exact ihd (q + 1) acc (by omega) halen hacc_sub fun r hr hrq vl hcr cs htcs => by
                            by_cases hre : r = q
                            · subst hre; rw [hpred] at htcs; cases htcs
                            · exact hacc_cov r hr (by omega) vl hcr cs htcs
                      | conj A₀ cs w₀ ch =>
                          simp only [LCGParseTree.rootRHS]
                          simp only [LCGParseTree.yield] at hsub_rem
                          have hrule := hll.table_sound _ _ _ hpred
                          rcases hal _ hrule with ⟨hne_cs, a, ha_cs⟩
                          have hwi_eq : w[i]? = some a := by
                            cases cs with
                            | nil => exact absurd rfl hne_cs
                            | cons c0 cs0 =>
                                cases ch with
                                | nil => cases hp.1.2.2
                                | cons u0 us0 =>
                                    have hsp0 := hp.1.2.2.2.2.1
                                    rw [ha_cs c0 (List.mem_cons_self ..)] at hsp0
                                    rw [← hsp0, List.drop_eq_getElem_cons hilt] at hsub_rem
                                    simp only [List.cons_append, List.nil_append,
                                      List.cons.injEq] at hsub_rem
                                    rw [List.getElem?_eq_getElem hilt, hsub_rem.1]
                          have hall_a : cs.all (fun c => c.left == [a]) = true := by
                            rw [List.all_eq_true]; intro c hc; simp [ha_cs c hc]
                          simp only [hwi_eq, hall_a, ↓reduceIte]
                          -- Process all conjuncts of `cs` without any guard failure!
                          have hcs_ok : ∀ cs₀ (acc₀ : List Nat),
                              (∀ c ∈ cs₀, c ∈ cs) →
                              acc₀.length = G.nonterms.length →
                              (∀ r (hr : r < G.nonterms.length) vl, acc₀[r]? = some (vl + 1) →
                                ∃ v', (G.nonterms[r], v') ∈ Z_next ∧ v'.length = vl) →
                              ∃ acc₁, succinctProcessConj G w i vlen cs₀ acc₀ = some acc₁ ∧
                                acc₁.length = G.nonterms.length ∧
                                (∀ r (hr : r < G.nonterms.length) vl, acc₁[r]? = some (vl + 1) →
                                  ∃ v', (G.nonterms[r], v') ∈ Z_next ∧ v'.length = vl) := by
                            intro cs₀
                            induction cs₀ with
                            | nil => intro acc₀ _ hl hsub; exact ⟨acc₀, rfl, hl, hsub⟩
                            | cons c cs0 ihc =>
                                intro acc₀ hsub_cs hl hacc0_sub
                                have hc_in : c ∈ cs := hsub_cs c (List.mem_cons_self ..)
                                rcases exists_childPair_of_mem hp.1.2.2 hc_in with ⟨child, hcp⟩
                                rcases validChildren_childPair hp.1.2.2 hcp with
                                  ⟨hcv, hcr, hcsplit, _⟩
                                have hcl : c.left = [a] := ha_cs c hc_in
                                have hsplit_rem : (a :: child.yield) ++ c.right ++ v = w.drop i := by
                                  rw [← hsub_rem, ← hcsplit, hcl]; simp [List.append_assoc]
                                have hguard : i + 1 + c.right.length + vlen ≤ w.length := by
                                  have := congrArg List.length hsplit_rem
                                  simp only [List.length_append, List.length_cons, List.length_drop,
                                    hvlen] at this
                                  omega
                                have hmatch_v' : matchSubword w (w.length - vlen - c.right.length)
                                    c.right = true := by
                                  rw [matchSubword_eq_true_iff]
                                  refine ⟨by omega, ?_⟩
                                  have hdrop_eq : w.drop (w.length - vlen - c.right.length) =
                                      c.right ++ v := by
                                    have hlen_l : (a :: child.yield).length =
                                        w.length - vlen - c.right.length - i := by
                                      have := congrArg List.length hsplit_rem
                                      simp only [List.length_append, List.length_cons,
                                        List.length_drop, hvlen] at this ⊢
                                      omega
                                    have h1 : (w.drop i).drop (a :: child.yield).length =
                                        c.right ++ v := by
                                      rw [← hsplit_rem, List.append_assoc, List.drop_left]
                                    rw [List.drop_drop, hlen_l] at h1
                                    have hoff : i + (w.length - vlen - c.right.length - i) =
                                        w.length - vlen - c.right.length := by omega
                                    rwa [hoff] at h1
                                  rw [hdrop_eq, List.take_left]
                                have hcnt_mem : c.nt ∈ G.nonterms :=
                                  (G.rules_wf _ hrule).2.2 c hc_in |>.1
                                have hqB := idxOf_spec hcnt_mem
                                have hqB_lt : idxOf c.nt G.nonterms < acc₀.length := by omega
                                have hnt_eq : G.nonterms[idxOf c.nt G.nonterms] = c.nt := by
                                  rw [List.getElem?_eq_getElem hqB.1] at hqB
                                  exact Option.some.inj hqB.2
                                have hc_in_Zn : (c.nt, c.right ++ v) ∈ Z_next := by
                                  rw [hiff_next]
                                  have htake_s : w.take (i + 1) = w.take i ++ [a] := by
                                    have h1 := List.take_succ_eq_append_getElem hilt
                                    rw [List.getElem?_eq_getElem hilt] at hwi_eq
                                    rw [Option.some.inj hwi_eq] at h1
                                    exact h1
                                  refine ⟨child, ?_, hcr⟩
                                  have hs := hocc.trans (.step hcp (.here child))
                                  simpa [htake_s, hcl] using hs
                                simp only [succinctProcessConj, hguard, hmatch_v', ↓reduceIte]
                                rw [List.getElem?_eq_getElem hqB_lt]
                                cases hslot_val : acc₀[idxOf c.nt G.nonterms] with
                                | zero =>
                                    let acc' := acc₀.set (idxOf c.nt G.nonterms)
                                      (vlen + c.right.length + 1)
                                    refine ihc acc' (fun c' hc' => hsub_cs c'
                                      (List.mem_cons_of_mem c hc')) (by simp [acc', hl]) ?_
                                    intro r hr vl hacc'r
                                    by_cases hre : r = idxOf c.nt G.nonterms
                                    · subst hre
                                      simp only [acc', List.getElem?_set_self hqB_lt,
                                        Option.some.injEq, Nat.succ.injEq] at hacc'r
                                      have hc_mem' : (G.nonterms[idxOf c.nt G.nonterms], c.right ++ v) ∈
                                          Z_next := by rwa [hnt_eq]
                                      refine ⟨c.right ++ v, hc_mem', ?_⟩
                                      simp [hvlen, ← hacc'r, Nat.add_comm]
                                    · simp only [acc', List.getElem?_set_ne (Ne.symm hre)] at hacc'r
                                      exact hacc0_sub r hr vl hacc'r
                                | succ old =>
                                    have hacc0_at : acc₀[idxOf c.nt G.nonterms]? = some (old + 1) := by
                                      rw [List.getElem?_eq_getElem hqB_lt, hslot_val]
                                    rcases hacc0_sub (idxOf c.nt G.nonterms) hqB.1 old hacc0_at with
                                      ⟨v_old, hv_old_in, hv_old_len⟩
                                    rw [hnt_eq] at hv_old_in
                                    -- Lemma 8 uniqueness forces `v_old = c.right ++ v`, so `old = vlen + |c.right|`.
                                    have hv_eq := huniq_next c.nt v_old (c.right ++ v) hv_old_in hc_in_Zn
                                    have hold_eq : old = vlen + c.right.length := by
                                      rw [← hv_old_len, hv_eq, List.length_append, hvlen, Nat.add_comm]
                                    simp only [hold_eq, beq_self_eq_true, ↓reduceIte]
                                    exact ihc acc₀ (fun c' hc' => hsub_cs c'
                                      (List.mem_cons_of_mem c hc')) hl hacc0_sub
                          rcases hcs_ok cs acc (fun _ h => h) halen hacc_sub with
                            ⟨mid, hpc, hmid_len, hmid_sub⟩
                          have hacc_b : ∀ v ∈ acc, v ≤ w.length + 1 := by
                            intro v hv_acc
                            rcases List.getElem_of_mem hv_acc with ⟨r, hr, rfl⟩
                            cases hval : acc[r] with
                            | zero => omega
                            | succ vl =>
                                rcases hacc_sub r (by omega) vl (by rw [List.getElem?_eq_getElem hr, hval]) with
                                  ⟨v', hv', rfl⟩
                                rcases (hiff_next _ v').mp hv' with ⟨sub', hocc', _⟩
                                have hp' := (subtreeOcc_props hv hocc').2.1
                                have := congrArg List.length hp'
                                simp only [List.length_append, hyield] at this
                                omega
                          rcases succinctProcessConj_props halen hacc_b hpc with
                            ⟨_, _, hmid_pres, hmid_cs, _⟩
                          rw [hpc]
                          exact ihd (q + 1) mid (by omega) hmid_len hmid_sub
                            fun r hr hrq vl hcr cs' htcs' c hc' => by
                              by_cases hre : r = q
                              · subst hre
                                rw [hcur] at hcr; injection hcr with hveq; injection hveq with hveq
                                subst hveq
                                rw [hpred] at htcs'
                                simp only [LCGParseTree.rootRHS, Option.some.injEq,
                                  LCGRHS.conj.injEq] at htcs'
                                subst htcs'
                                exact (hmid_cs c hc').2.2
                              · exact hmid_pres _ _ (hacc_cov r hr (by omega) vl hcr cs' htcs' c hc')
        have he_len : (emptySlotVec G.nonterms.length).length = G.nonterms.length := by
          simp [emptySlotVec]
        have he_sub : ∀ r (hr : r < G.nonterms.length) vl,
            (emptySlotVec G.nonterms.length)[r]? = some (vl + 1) →
            ∃ v, (G.nonterms[r], v) ∈ Z_next ∧ v.length = vl := by
          intro r hr vl h
          simp [emptySlotVec, hr] at h
        rcases hinv_step G.nonterms.length 0 (emptySlotVec G.nonterms.length) (by omega)
          he_len he_sub (fun _ _ h => by omega) with
          ⟨Z'_next, hstep_succ, hlen_next, hsub_next, hcov_next⟩
        refine ⟨Z_next, Z'_next, hti1, hlen_next, ?_, ?_⟩
        · intro q hq vlen
          constructor
          · exact hsub_next q hq vlen
          · rintro ⟨v', hBv', hvlen'⟩
            rw [← hdedup, mem_dedupList] at hBv'
            rcases stackStepRaw_mem_aux hraw (G.nonterms[q], v') hBv' with
              ⟨⟨A, v⟩, hAv, sp, hsp, hmem_sp⟩
            have hA_mem : A ∈ G.nonterms := by
              rcases (hiff_i A v).mp hAv with ⟨sub, hocc, hsr⟩
              exact hsr ▸ validTree_root_mem_nonterms (subtreeOcc_props hv hocc).1
            have hqA := idxOf_spec hA_mem
            have hA_eq : G.nonterms[idxOf A G.nonterms] = A := by
              rw [List.getElem?_eq_getElem hqA.1] at hqA; exact Option.some.inj hqA.2
            have hcurA : Z'_i[idxOf A G.nonterms]? = some (v.length + 1) :=
              (hslot_i (idxOf A G.nonterms) hqA.1 v.length).mpr ⟨v, hA_eq.symm ▸ hAv, rfl⟩
            simp only [stackStepElem] at hsp
            cases ht : tbl A (firstK 1 (w.drop i)) with
            | none => simp [ht] at hsp
            | some rhs =>
                simp only [ht] at hsp
                cases rhs with
                | term y =>
                    by_cases hcond : (y ++ v == w.drop i) = true
                    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hsp; subst hsp; cases hmem_sp
                    · simp [hcond] at hsp
                | conj cs =>
                    cases hdrop : w.drop i with
                    | nil => simp [hdrop] at hsp
                    | cons a rest =>
                        simp only [hdrop] at hsp
                        by_cases hcond : cs.all (fun c => c.left == [a]) = true
                        · simp only [hcond, ↓reduceIte, Option.some.injEq] at hsp; subst hsp
                          rcases List.mem_map.mp hmem_sp with ⟨c, hc, heq⟩
                          injection heq with hnt hv'eq
                          have hq_eq : idxOf c.nt G.nonterms = q := by
                            rw [hnt]; exact idxOf_getElem_of_nodup G.nonterms_nodup hq
                          have hcov := hcov_next (idxOf A G.nonterms) hqA.1 v.length hcurA cs
                            (hA_eq.symm ▸ ht) c hc
                          rw [hq_eq] at hcov
                          have hvl_eq : vlen = v.length + c.right.length := by
                            rw [← hvlen', ← hv'eq, List.length_append, Nat.add_comm]
                          rw [hvl_eq]; exact hcov
                        · simp [hcond] at hsp
        · rw [hrun_eq, succinctRunFrom_eq]
          simp only [show i ≤ w.length by omega, ↓reduceDIte, succinctStep, hstep_succ]
  rcases hmatch_Z w.length (Nat.le_refl _) with ⟨Z_n, Z'_n, htn, hlen_n, hslot_n, hrun_n⟩
  rcases hpref w.length (Nat.le_refl _) with ⟨Z_n', htn', _, hiff_n⟩
  rw [htn] at htn'; injection htn' with heqZn; subst heqZn
  have hstep_final : succinctStep G tbl w w.length Z'_n = some (emptySlotVec G.nonterms.length) := by
    have aux : ∀ d q, G.nonterms.length - q = d →
        succinctStepFrom G tbl w w.length Z'_n q (emptySlotVec G.nonterms.length) =
          some (emptySlotVec G.nonterms.length) := by
      intro d; induction d with
      | zero => intro q hd; rw [succinctStepFrom_eq]; simp [show ¬ q < G.nonterms.length by omega]
      | succ d ih =>
          intro q hd; have hq : q < G.nonterms.length := by omega
          rw [succinctStepFrom_eq]; simp only [hq, ↓reduceDIte]
          cases hcur : Z'_n[q]? with
          | none => exact ih (q + 1) (by omega)
          | some sv =>
              cases sv with
              | zero => exact ih (q + 1) (by omega)
              | succ vlen =>
                  rcases (hslot_n q hq vlen).mp hcur with ⟨v, hAv, hvlen⟩
                  rcases (hiff_n _ v).mp hAv with ⟨sub, hocc, hsr⟩
                  have hp := subtreeOcc_props hv hocc
                  have hy0 : sub.yield ++ v = [] := append_cancel_left (l := w) (by
                    rw [List.take_length] at hp; rw [← List.append_assoc, hp.2.1, hyield, List.append_nil])
                  rcases List.append_eq_nil_iff.mp hy0 with ⟨hsy0, rfl⟩
                  have hv0 : vlen = 0 := by simpa using hvlen.symm
                  subst hv0; have hpred := hll.predict t (w.take w.length) [] sub hv hroot hocc
                  rw [hsr, hsy0, List.nil_append] at hpred
                  cases sub with
                  | term A₀ y =>
                      simp only [LCGParseTree.yield] at hsy0; subst hsy0
                      simp only [LCGParseTree.rootRHS] at hpred; rw [List.drop_length, hpred]
                      simp only [List.length_nil, Nat.add_zero, beq_self_eq_true, matchSubword,
                        Nat.le_refl, decide_true, List.drop_length, List.take_nil, Bool.and_self, ↓reduceIte]
                      exact ih (q + 1) (by omega)
                  | conj A₀ cs w₀ ch =>
                      rcases hp.1 with ⟨hrule, hne, hch⟩; rcases hal _ hrule with ⟨_, a, ha⟩
                      cases cs with
                      | nil => exact absurd rfl hne
                      | cons c0 cs0 =>
                          cases ch with
                          | nil => cases hch
                          | cons u0 us0 =>
                              have hsp := hch.2.2.1; rw [ha c0 (List.mem_cons_self ..)] at hsp
                              simp only [LCGParseTree.yield] at hsy0; rw [hsy0] at hsp; simp at hsp
    exact aux G.nonterms.length 0 (by omega)
  simp only [succinctParserAccepts]; rw [hrun_n, succinctRunFrom_eq]
  simp only [Nat.le_refl, ↓reduceDIte, hstep_final]; rw [succinctRunFrom_eq]
  simp [show ¬ w.length + 1 ≤ w.length by omega]

/-- **Exact Equivalence of the Guarded Succinct `(Z', i)` Parser:**
    For every aligned `LL(1)` linear conjunctive grammar `(G, tbl)` and every `w : List Sym`,
    `succinctParserAccepts G tbl w = true ↔ InLang G w`. -/
theorem succinctParserAccepts_iff_inLang {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) (w : List Sym) :
    succinctParserAccepts G tbl w = true ↔ InLang G w :=
  ⟨succinctParser_sound hal hll, succinctParser_complete hal hll⟩

/-! ## Section 3: Concrete Two-Way Streaming `LogSpaceMachine` and `InLogSpace` Proof -/

/-- Decidable binary language of an aligned `LL(1)` grammar over `Hart78.Word = List Bool`. -/
def encodedLangAligned {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (x : Word) : Bool :=
  match decodeWord G x with
  | none => false
  | some w => succinctParserAccepts G tbl w

/-- `encodedLangAligned G tbl x = true ↔ ∃ w, decodeWord G x = some w ∧ InLang G w`. -/
theorem encodedLangAligned_eq_true_iff {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N}
    (hal : IsAligned G) (hll : IsLLk G tbl 1) (x : Word) :
    encodedLangAligned G tbl x = true ↔ ∃ w, decodeWord G x = some w ∧ InLang G w := by
  simp only [encodedLangAligned]
  cases hd : decodeWord G x with
  | none => simp
  | some w =>
      simp only [Option.some.injEq, exists_eq_left']
      exact succinctParserAccepts_iff_inLang hal hll w

/-- Generic monotonicity of `foldl (fun acc x => Nat.max acc (f x))`. -/
private theorem foldl_max_ge {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun acc x => Nat.max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

/-- Generic membership upper bound for `foldl (fun acc x => Nat.max acc (f x))`. -/
private theorem foldl_max_mem {α : Type} (f : α → Nat) {l : List α} {a : α} (ha : a ∈ l)
    (init : Nat) : f a ≤ l.foldl (fun acc x => Nat.max acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons x xs ih =>
      simp only [List.foldl_cons]; rcases List.mem_cons.mp ha with rfl | hm
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge f xs _)
      · exact ih hm _

/-- Helper giving the maximum string length of a single rule's right-hand side. -/
private def ruleStrLen {Sym N : Type} (r : LCGRule Sym N) : Nat :=
  match r.rhs with | .term y => y.length | .conj cs => cs.foldl (fun acc c => Nat.max acc c.right.length) 0

/-- Helper giving the conjunct count of a single rule (`0` for terminal rules). -/
private def ruleConjCount {Sym N : Type} (r : LCGRule Sym N) : Nat :=
  match r.rhs with | .term _ => 0 | .conj cs => cs.length

/-- Maximum length of any terminal string or conjunct right-suffix appearing in `G.rules`. -/
def maxRuleStrLen {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  G.rules.foldl (fun acc r => Nat.max acc (ruleStrLen r)) 0

/-- Maximum number of conjuncts in any nonterminal rule of `G.rules`. -/
def maxRuleConjCount {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  G.rules.foldl (fun acc r => Nat.max acc (ruleConjCount r)) 0

/-- Any terminal rule in `G.rules` has string length at most `maxRuleStrLen G`. -/
theorem term_length_le_maxRuleStrLen {Sym N : Type} {G : LCGGrammar Sym N} {A : N} {y : List Sym}
    (hr : ⟨A, .term y⟩ ∈ G.rules) : y.length ≤ maxRuleStrLen G :=
  foldl_max_mem ruleStrLen hr 0

/-- Any conjunct right-suffix in `G.rules` has length at most `maxRuleStrLen G`. -/
theorem conj_right_length_le_maxRuleStrLen {Sym N : Type} {G : LCGGrammar Sym N}
    {A : N} {cs : List (Conjunct Sym N)} {c : Conjunct Sym N}
    (hr : ⟨A, .conj cs⟩ ∈ G.rules) (hc : c ∈ cs) : c.right.length ≤ maxRuleStrLen G :=
  Nat.le_trans (foldl_max_mem (fun c' : Conjunct Sym N => c'.right.length) hc 0)
    (foldl_max_mem ruleStrLen hr 0)

/-- Any nonterminal rule in `G.rules` has conjunct count at most `maxRuleConjCount G`. -/
theorem conj_length_le_maxRuleConjCount {Sym N : Type} {G : LCGGrammar Sym N}
    {A : N} {cs : List (Conjunct Sym N)} (hr : ⟨A, .conj cs⟩ ∈ G.rules) :
    cs.length ≤ maxRuleConjCount G :=
  foldl_max_mem ruleConjCount hr 0

/-- Structured register snapshot of the concrete two-way streaming `LogSpaceMachine`
    implementing the guarded succinct `(Z', i)` parser. -/
structure ParserState where
  mode : Nat
  retMode : Nat
  bitIdx : Nat
  symAcc : Nat
  lookIdx : Nat
  q : Nat
  cIdx : Nat
  sIdx : Nat
  headPos : Nat
  n : Nat
  i : Nat
  symIdx : Nat
  curZ : List Nat
  nextZ : List Nat
  deriving DecidableEq, Repr

/-- Constant upper bound on every grammar-bounded register field of `ParserState`. -/
def parserConstMax {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  let B := bitsPerSym G.terminals.length
  Nat.max 16 <| Nat.max (2 ^ B) <| Nat.max (G.terminals.length + 1) <|
    Nat.max (G.nonterms.length + 1) <| Nat.max (maxRuleConjCount G + 1) (maxRuleStrLen G + 1)

/-- Bit-width per constant-bounded register field (`< 2 ^ parserConstWidth G`). -/
def parserConstWidth {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  Nat.log2 (parserConstMax G) + 1

/-- Multiplicative logarithmic workspace constant `c = 4 + 2 * |N|`. -/
def parserSpaceC {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  4 + 2 * G.nonterms.length

/-- Additive logarithmic workspace constant `d = 8 * constWidth + 4 + 2 * |N|`. -/
def parserSpaceD {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  8 * parserConstWidth G + (4 + 2 * G.nonterms.length)

/-- Encode a `ParserState` into a single natural number via `tagPack` + `packK`. -/
def encodeParserState {Sym N : Type} (G : LCGGrammar Sym N) (st : ParserState) : Nat :=
  let cBits := 8 * parserConstWidth G
  let constCode := packK [st.mode, st.retMode, st.bitIdx, st.symAcc, st.lookIdx, st.q, st.cIdx, st.sIdx]
  let dynCode := packK (st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ))
  tagPack cBits constCode dynCode

/-- Decode a natural number back into a `ParserState` with `curZ.length = nextZ.length = |N|`. -/
def decodeParserState {Sym N : Type} (G : LCGGrammar Sym N) (code : Nat) : ParserState :=
  let cBits := 8 * parserConstWidth G
  let M := G.nonterms.length
  let (constCode, dynCode) := tagUnpack cBits code
  let cs := unpackK 8 constCode
  let ds := unpackK (4 + 2 * M) dynCode
  { mode := cs[0]?.getD 0, retMode := cs[1]?.getD 0, bitIdx := cs[2]?.getD 0,
    symAcc := cs[3]?.getD 0, lookIdx := cs[4]?.getD 0, q := cs[5]?.getD 0,
    cIdx := cs[6]?.getD 0, sIdx := cs[7]?.getD 0, headPos := ds[0]?.getD 0,
    n := ds[1]?.getD 0, i := ds[2]?.getD 0, symIdx := ds[3]?.getD 0,
    curZ := (ds.drop 4).take M, nextZ := (ds.drop (4 + M)).take M }

/-- Validity invariant guaranteeing lossless round-trip encoding and exact logarithmic bit-width
    `< 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) len`. -/
abbrev ParserStateWF {Sym N : Type} (G : LCGGrammar Sym N) (len : Nat) (st : ParserState) : Prop :=
  st.mode < parserConstMax G ∧ st.retMode < parserConstMax G ∧
  st.bitIdx < parserConstMax G ∧ st.symAcc < parserConstMax G ∧
  st.lookIdx < parserConstMax G ∧ st.q < parserConstMax G ∧
  st.cIdx < parserConstMax G ∧ st.sIdx < parserConstMax G ∧
  st.headPos ≤ len + 1 ∧ st.n ≤ len ∧ st.i ≤ len ∧ st.symIdx ≤ len ∧
  st.curZ.length = G.nonterms.length ∧ st.nextZ.length = G.nonterms.length ∧
  (∀ v ∈ st.curZ, v ≤ len + 1) ∧ (∀ v ∈ st.nextZ, v ≤ len + 1)

/-- Helper bounding the packed 8 constant-bounded fields of a well-formed `ParserState`. -/
private theorem parserConst_packK_lt {Sym N : Type} {G : LCGGrammar Sym N} {len : Nat}
    {st : ParserState} (hwf : ParserStateWF G len st) :
    packK [st.mode, st.retMode, st.bitIdx, st.symAcc, st.lookIdx, st.q, st.cIdx, st.sIdx] <
      2 ^ (8 * parserConstWidth G) := by
  rcases hwf with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  have hKlt : parserConstMax G < 2 ^ parserConstWidth G := lt_two_pow_log2_succ _
  simpa using packK_lt_two_pow (W := parserConstWidth G)
    (vals := [st.mode, st.retMode, st.bitIdx, st.symAcc, st.lookIdx, st.q, st.cIdx, st.sIdx])
    fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- `decodeParserState` is an exact left inverse of `encodeParserState` on well-formed states. -/
theorem decodeParserState_encode {Sym N : Type} {G : LCGGrammar Sym N} {len : Nat}
    {st : ParserState} (hwf : ParserStateWF G len st) :
    decodeParserState G (encodeParserState G st) = st := by
  have hconst_lt := parserConst_packK_lt hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcl, hnl, _, _⟩
  simp only [decodeParserState, encodeParserState, tagUnpack_tagPack hconst_lt]
  have hcs := unpackK_packK [st.mode, st.retMode, st.bitIdx, st.symAcc, st.lookIdx, st.q, st.cIdx, st.sIdx]
  have hlen_dyn : (st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ)).length =
      4 + 2 * G.nonterms.length := by simp only [List.length_cons, List.length_append, hcl, hnl]; omega
  have hds := unpackK_packK (st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ))
  rw [hlen_dyn] at hds
  simp only [List.length_cons, List.length_nil] at hcs
  rw [hcs, hds]
  have hcur : ((st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ)).drop 4).take
      G.nonterms.length = st.curZ := by
    simp only [List.drop_succ_cons, List.drop_zero, ← hcl, List.take_left]
  have hnext : ((st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ)).drop
      (4 + G.nonterms.length)).take G.nonterms.length = st.nextZ := by
    rw [show 4 + G.nonterms.length = 4 + st.curZ.length by rw [hcl], ← List.drop_drop]
    simp only [List.drop_succ_cons, List.drop_zero, List.drop_left, ← hnl, List.take_length]
  rw [hcur, hnext]; cases st; rfl

/-- Exact logarithmic workspace bound for `encodeParserState`. -/
theorem encodeParserState_lt {Sym N : Type} {G : LCGGrammar Sym N} {len : Nat}
    {st : ParserState} (hwf : ParserStateWF G len st) :
    encodeParserState G st < 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) len := by
  have hconst_lt := parserConst_packK_lt hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, hhp, hn, hi, hsi, hcl, hnl, hcb, hnb⟩
  let W := Nat.log2 (len + 2) + 1
  have hW : len + 2 < 2 ^ W := lt_two_pow_log2_succ (len + 2)
  have hdyn_lt : packK (st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ)) <
      2 ^ ((4 + 2 * G.nonterms.length) * W) := by
    have hlen_dyn : (st.headPos :: st.n :: st.i :: st.symIdx :: (st.curZ ++ st.nextZ)).length =
        4 + 2 * G.nonterms.length := by simp only [List.length_cons, List.length_append, hcl, hnl]; omega
    rw [← hlen_dyn]
    refine packK_lt_two_pow fun v hv => ?_
    simp only [List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | rfl | rfl | rfl | hcv | hnv <;>
      first | omega | (have := hcb _ hcv; omega) | (have := hnb _ hnv; omega)
  have htag := tagPack_lt_two_pow hconst_lt hdyn_lt
  have hexp : 8 * parserConstWidth G + (4 + 2 * G.nonterms.length) * W =
      workSpaceLimit (parserSpaceC G) (parserSpaceD G) len := by
    simp only [workSpaceLimit, parserSpaceC, parserSpaceD, W, Nat.mul_add, Nat.mul_one]; omega
  simpa [encodeParserState, hexp] using htag

/-- Decode lookahead index `lookIdx` (`< |Σ|` -> `[G.terminals[lookIdx]]`, `≥ |Σ|` -> `[]`). -/
def decodeLookIdx {Sym N : Type} (G : LCGGrammar Sym N) (lookIdx : Nat) : List Sym :=
  match G.terminals[lookIdx]? with
  | some a => [a]
  | none => []

/-- Initial `ParserState` at `mode = 0` (`SCAN`) and `headPos = 0`. -/
def initParserState {Sym N : Type} (G : LCGGrammar Sym N) : ParserState :=
  { mode := 0, retMode := 0, bitIdx := 0, symAcc := 0, lookIdx := 0, q := 0, cIdx := 0, sIdx := 0,
    headPos := 0, n := 0, i := 0, symIdx := 0,
    curZ := emptySlotVec G.nonterms.length, nextZ := emptySlotVec G.nonterms.length }

/-- Helper returning a halting step result with fixed state `0` and emitted Boolean answer. -/
def haltStep (ans : Bool) : StepResult :=
  ⟨0, .stay, some ans, true⟩

/-- Helper returning a non-halting step result encoding `st'` with head movement `mv`. -/
def contStep {Sym N : Type} (G : LCGGrammar Sym N) (st' : ParserState) (mv : HeadMove) :
    StepResult :=
  ⟨encodeParserState G st', mv, none, false⟩

/-- Single deterministic step function of `ll1LogSpaceParser` operating on decoded `ParserState`. -/
def parserStepCore {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (st : ParserState) (sym : TapeSym) : StepResult :=
  let B := bitsPerSym G.terminals.length
  let σ := G.terminals.length
  let M := G.nonterms.length
  match st.mode with
  | 0 => -- `SCAN`: validate `B`-bit chunks and count symbols `n`
      match sym with
      | .leftEnd =>
          contStep G { st with headPos := 1, n := 0, bitIdx := 0, symAcc := 0 } .right
      | .bit b =>
          let acc' := st.symAcc + (if b then 2 ^ st.bitIdx else 0)
          if st.bitIdx + 1 == B then
            if acc' < σ then
              contStep G { st with
                headPos := st.headPos + 1, n := st.n + 1, bitIdx := 0, symAcc := 0 } .right
            else haltStep false
          else
            contStep G { st with
              headPos := st.headPos + 1, bitIdx := st.bitIdx + 1, symAcc := acc' } .right
      | .rightEnd =>
          if st.bitIdx == 0 then
            contStep G { st with
              mode := 2, i := 0, symIdx := 0, bitIdx := 0, symAcc := 0,
              curZ := initSlotVec G, nextZ := emptySlotVec M } .stay
          else haltStep false
  | 1 => -- `SEEK_READ`: move to `1 + B * symIdx + bitIdx`, accumulate `B` bits, jump to `retMode`
      let target := 1 + B * st.symIdx + st.bitIdx
      if st.headPos < target then
        contStep G { st with headPos := st.headPos + 1 } .right
      else if st.headPos > target then
        contStep G { st with headPos := st.headPos - 1 } .left
      else
        match sym with
        | .bit b =>
            let acc' := st.symAcc + (if b then 2 ^ st.bitIdx else 0)
            if st.bitIdx + 1 < B then
              contStep G { st with
                headPos := st.headPos + 1, bitIdx := st.bitIdx + 1, symAcc := acc' } .right
            else
              contStep G { st with mode := st.retMode, bitIdx := 0, symAcc := acc' } .stay
        | _ => haltStep false
  | 2 => -- `START_STEP`: fetch `w[i]` if `i < n`, else set `lookIdx := σ` (`ε`)
      if st.i < st.n then
        contStep G { st with mode := 1, retMode := 6, symIdx := st.i, bitIdx := 0, symAcc := 0 } .stay
      else
        contStep G { st with mode := 3, lookIdx := σ, q := 0, nextZ := emptySlotVec M } .stay
  | 6 => -- `GOT_LOOK`: store fetched symbol index into `lookIdx` and enter `PROCESS_NT`
      contStep G { st with
        mode := 3, lookIdx := st.symAcc, symAcc := 0, q := 0, nextZ := emptySlotVec M } .stay
  | 3 => -- `PROCESS_NT`: iterate `q = 0 .. M - 1`
      if hq : st.q < M then
        match st.curZ[st.q]? with
        | some (vlen + 1) =>
            let A := G.nonterms[st.q]
            match tbl A (decodeLookIdx G st.lookIdx) with
            | none => haltStep false
            | some (.term y) =>
                if st.i + y.length + vlen == st.n then
                  contStep G { st with mode := 4, sIdx := 0 } .stay
                else haltStep false
            | some (.conj cs) =>
                if st.i < st.n then
                  match G.terminals[st.lookIdx]? with
                  | none => haltStep false
                  | some a =>
                      if cs.all (fun c => c.left == [a]) then
                        contStep G { st with mode := 5, cIdx := 0, sIdx := 0 } .stay
                      else haltStep false
                else haltStep false
        | _ => contStep G { st with q := st.q + 1 } .stay
      else
        if st.i == st.n then
          if st.nextZ == emptySlotVec M then haltStep true else haltStep false
        else
          contStep G { st with
            mode := 2, i := st.i + 1, curZ := st.nextZ, nextZ := emptySlotVec M, q := 0 } .stay
  | 4 => -- `MATCH_TERM`: match `y[sIdx]` against `w[i + sIdx]`
      match G.nonterms[st.q]? with
      | none => haltStep false
      | some A =>
          match tbl A (decodeLookIdx G st.lookIdx) with
          | some (.term y) =>
              if st.sIdx < y.length then
                contStep G { st with
                  mode := 1, retMode := 7, symIdx := st.i + st.sIdx, bitIdx := 0, symAcc := 0 } .stay
              else
                contStep G { st with mode := 3, q := st.q + 1, sIdx := 0 } .stay
          | _ => haltStep false
  | 7 => -- `CHECK_TERM_SYM`: compare fetched `w[i + sIdx]` with `y[sIdx]`
      match G.nonterms[st.q]? with
      | none => haltStep false
      | some A =>
          match tbl A (decodeLookIdx G st.lookIdx) with
          | some (.term y) =>
              match y[st.sIdx]? with
              | some b =>
                  if st.symAcc == idxOf b G.terminals then
                    contStep G { st with mode := 4, sIdx := st.sIdx + 1, symAcc := 0 } .stay
                  else haltStep false
              | none => haltStep false
          | _ => haltStep false
  | 5 => -- `MATCH_CONJ`: match each conjunct's right suffix `v'` and update `nextZ`
      match G.nonterms[st.q]?, st.curZ[st.q]? with
      | some A, some (vlen + 1) =>
          match tbl A (decodeLookIdx G st.lookIdx) with
          | some (.conj cs) =>
              match cs[st.cIdx]? with
              | none =>
                  contStep G { st with mode := 3, q := st.q + 1, cIdx := 0, sIdx := 0 } .stay
              | some c =>
                  if st.sIdx == 0 && !(st.i + 1 + c.right.length + vlen ≤ st.n) then
                    haltStep false
                  else if st.sIdx < c.right.length then
                    contStep G { st with
                      mode := 1, retMode := 8, symIdx := st.n - vlen - c.right.length + st.sIdx,
                      bitIdx := 0, symAcc := 0 } .stay
                  else
                    let qB := idxOf c.nt G.nonterms
                    let newVlen := vlen + c.right.length
                    match st.nextZ[qB]? with
                    | some 0 =>
                        contStep G { st with
                          cIdx := st.cIdx + 1, sIdx := 0,
                          nextZ := st.nextZ.set qB (newVlen + 1) } .stay
                    | some (old + 1) =>
                        if old == newVlen then
                          contStep G { st with cIdx := st.cIdx + 1, sIdx := 0 } .stay
                        else haltStep false
                    | none => haltStep false
          | _ => haltStep false
      | _, _ => haltStep false
  | 8 => -- `CHECK_CONJ_SYM`: compare fetched right-suffix symbol with `c.right[sIdx]`
      match G.nonterms[st.q]? with
      | none => haltStep false
      | some A =>
          match tbl A (decodeLookIdx G st.lookIdx) with
          | some (.conj cs) =>
              match cs[st.cIdx]? with
              | some c =>
                  match c.right[st.sIdx]? with
                  | some b =>
                      if st.symAcc == idxOf b G.terminals then
                        contStep G { st with mode := 5, sIdx := st.sIdx + 1, symAcc := 0 } .stay
                      else haltStep false
                  | none => haltStep false
              | none => haltStep false
          | _ => haltStep false
  | _ => haltStep false

/-- Concrete two-way streaming `Hart78.LogSpaceMachine` deciding `encodedLangAligned G tbl`. -/
def ll1LogSpaceParser {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) : LogSpaceMachine where
  startState := encodeParserState G (initParserState G)
  step code sym := parserStepCore G tbl (decodeParserState G code) sym

/-- Shorthand for the machine configuration corresponding to a well-formed `ParserState`. -/
def mkParserCfg {Sym N : Type} (G : LCGGrammar Sym N) (st : ParserState) : Cfg :=
  ⟨encodeParserState G st, st.headPos, false⟩

/-- Helper lemma: executing one step from `mkParserCfg G st` when `ParserStateWF G x.length st`. -/
private theorem stepCfg_mkParserCfg {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st : ParserState}
    (hwf : ParserStateWF G x.length st) :
    stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) =
      let res := parserStepCore G tbl st (readInput x st.headPos)
      (⟨res.nextState, applyMove x.length st.headPos res.move, res.halt⟩, res.emit) := by
  simp [stepCfg, mkParserCfg, ll1LogSpaceParser, decodeParserState_encode hwf]

/-- Helper bound: `0 < 2 ^ workSpaceLimit c d len`. -/
private theorem zero_lt_ws (c d len : Nat) : 0 < 2 ^ workSpaceLimit c d len := Nat.two_pow_pos _

/-- Constant bound helper: `parserConstMax G` dominates `16`, `2 ^ B`, `σ + 1`, `M + 1`,
    `maxRuleConjCount G + 1`, and `maxRuleStrLen G + 1`. -/
private theorem parserConstMax_ge {Sym N : Type} (G : LCGGrammar Sym N) :
    16 ≤ parserConstMax G ∧
    2 ^ bitsPerSym G.terminals.length ≤ parserConstMax G ∧
    G.terminals.length + 1 ≤ parserConstMax G ∧
    G.nonterms.length + 1 ≤ parserConstMax G ∧
    maxRuleConjCount G + 1 ≤ parserConstMax G ∧
    maxRuleStrLen G + 1 ≤ parserConstMax G := by
  simp only [parserConstMax]
  refine ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))⟩

/-- Appending one LSB-first bit adds `2 ^ l.length` when the bit is `true`. -/
private theorem decodeNatFixed_append_bit (l : Word) (b : Bool) :
    decodeNatFixed (l ++ [b]) = decodeNatFixed l + (if b then 2 ^ l.length else 0) := by
  induction l with
  | nil => cases b <;> simp [decodeNatFixed]
  | cons a rest ih =>
      simp only [List.cons_append, decodeNatFixed, ih, List.length_cons, Nat.pow_succ]
      cases a <;> cases b <;> simp <;> omega

/-- Every natural number satisfies `k < 2 ^ k`. -/
private theorem lt_two_pow_self (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Taking `bi ≤ B` bits from `l` decodes to `< 2 ^ B`. -/
private theorem decodeNatFixed_take_lt (l : Word) {bi B : Nat} (hle : bi ≤ B) :
    decodeNatFixed (l.take bi) < 2 ^ B := by
  have h1 := decodeNatFixed_lt_two_pow (l.take bi)
  have h2 : (l.take bi).length ≤ B := by simp only [List.length_take]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)

/-- Helper establishing `ParserStateWF` for `SCAN`-phase updates of `initParserState G`. -/
private theorem parserStateWF_scan {Sym N : Type} (G : LCGGrammar Sym N) {len hp n bi acc : Nat}
    (hbi : bi < parserConstMax G) (hacc : acc < parserConstMax G)
    (hhp : hp ≤ len + 1) (hn : n ≤ len) :
    ParserStateWF G len { initParserState G with headPos := hp, n := n, bitIdx := bi, symAcc := acc } := by
  rcases parserConstMax_ge G with ⟨hK16, _, _, _, _, _⟩
  simp only [ParserStateWF, initParserState]
  exact ⟨by omega, by omega, hbi, hacc, by omega, by omega, by omega, by omega,
    hhp, hn, by omega, by omega, by simp [emptySlotVec], by simp [emptySlotVec],
    fun v hv => by simp [emptySlotVec] at hv; omega,
    fun v hv => by simp [emptySlotVec] at hv; omega⟩

/-- Helper chaining a silent prefix run into a halting suffix run while preserving workspace bounds. -/
private theorem runSteps_chain_halt {M : LogSpaceMachine} {x : Word} {c0 c1 : Cfg}
    {t1 t2 B : Nat} {out : Word}
    (h1 : runSteps M x t1 c0 = (c1, []))
    (hs1 : ∀ t ≤ t1, (runSteps M x t c0).1.state < B)
    (hh2 : (runSteps M x t2 c1).1.halted = true)
    (ho2 : (runSteps M x t2 c1).2 = out)
    (hs2 : ∀ t ≤ t2, (runSteps M x t c1).1.state < B) :
    (runSteps M x (t1 + t2) c0).1.halted = true ∧
    (runSteps M x (t1 + t2) c0).2 = out ∧
    ∀ t ≤ t1 + t2, (runSteps M x t c0).1.state < B := by
  have hadd : runSteps M x (t1 + t2) c0 = ((runSteps M x t2 c1).1, [] ++ (runSteps M x t2 c1).2) := by
    rw [runSteps_add, h1]
  refine ⟨by rw [hadd]; exact hh2, by rw [hadd]; simpa using ho2, fun t ht => ?_⟩
  by_cases hle : t ≤ t1
  · exact hs1 t hle
  · rw [show t = t1 + (t - t1) by omega, runSteps_add, h1]; dsimp only
    exact hs2 (t - t1) (by omega)

/-- **Sub-phase Lemma A (`SEEK_READ`):** From `mode = 1` with `symIdx < w.length` (where
    `decodeWord G x = some w`), the machine seeks to `1 + B * symIdx`, reads all `B` bits of
    `w[symIdx]` into `symAcc = idxOf w[symIdx] G.terminals`, and enters `retMode` within
    workspace `< 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length`. -/
private theorem seekRead_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {w : List Sym}
    (hdec : decodeWord G x = some w) {st : ParserState}
    (hmode : st.mode = 1) (hbi0 : st.bitIdx = 0) (hacc0 : st.symAcc = 0)
    (hidx_lt : st.symIdx < w.length) (hn : st.n = w.length)
    (hwf : ParserStateWF G x.length st) :
    ∃ T head', head' ≤ x.length + 1 ∧
      let st' := { st with
        mode := st.retMode, bitIdx := 0,
        symAcc := idxOf w[st.symIdx] G.terminals, headPos := head' }
      ParserStateWF G x.length st' ∧
      runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st) = (mkParserCfg G st', []) ∧
      ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G st)).1.state <
        2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length := by
  let B := bitsPerSym G.terminals.length
  let Wlim := 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length
  rcases decodeWord_eq_some_props hdec with ⟨hxlen, hwm, hget_dec⟩
  have hB : 0 < B := bitsPerSym_pos _
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  have htarget_le : 1 + B * st.symIdx ≤ x.length := by
    have : B * (st.symIdx + 1) ≤ B * w.length := Nat.mul_le_mul_left B hidx_lt
    rw [Nat.mul_succ] at this; dsimp [B] at this ⊢; omega
  have hseek : ∀ dist (hp : Nat),
      (if hp ≤ 1 + B * st.symIdx then 1 + B * st.symIdx - hp else hp - (1 + B * st.symIdx)) = dist →
      hp ≤ x.length + 1 →
      let s0 := { st with headPos := hp }
      let s1 := { st with headPos := 1 + B * st.symIdx }
      runSteps (ll1LogSpaceParser G tbl) x dist (mkParserCfg G s0) = (mkParserCfg G s1, []) ∧
      ∀ t ≤ dist, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G s0)).1.state < Wlim := by
    intro dist
    induction dist with
    | zero =>
        intro hp hdist hple
        have hpeq : hp = 1 + B * st.symIdx := by split at hdist <;> omega
        subst hpeq
        have hwf0 : ParserStateWF G x.length { st with headPos := 1 + B * st.symIdx } := by
          rcases hwf with ⟨a0, a1, a2, a3, a4, a5, a6, a7, _, b1, b2, b3, b4, b5, b6, b7⟩
          exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, by omega, b1, b2, b3, b4, b5, b6, b7⟩
        refine ⟨rfl, fun t ht => ?_⟩
        have : t = 0 := by omega
        subst this; exact encodeParserState_lt hwf0
    | succ dist ih =>
        intro hp hdist hple
        have hwf0 : ParserStateWF G x.length { st with headPos := hp } := by
          rcases hwf with ⟨a0, a1, a2, a3, a4, a5, a6, a7, _, b1, b2, b3, b4, b5, b6, b7⟩
          exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, hple, b1, b2, b3, b4, b5, b6, b7⟩
        by_cases hlt : hp < 1 + B * st.symIdx
        · have hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G { st with headPos := hp }) =
              (mkParserCfg G { st with headPos := hp + 1 }, none) := by
            rw [stepCfg_mkParserCfg hwf0]
            have hlt' : hp < 1 + bitsPerSym G.terminals.length * st.symIdx := hlt
            simp only [parserStepCore, hmode, hbi0, Nat.add_zero, hlt', ↓reduceIte, contStep,
              applyMove, show hp < x.length + 1 by omega, mkParserCfg]
          have hdist' : (if hp + 1 ≤ 1 + B * st.symIdx then 1 + B * st.symIdx - (hp + 1)
              else hp + 1 - (1 + B * st.symIdx)) = dist := by
            have h1 : hp ≤ 1 + B * st.symIdx := by omega
            have h2 : hp + 1 ≤ 1 + B * st.symIdx := by omega
            simp only [h1, ↓reduceIte] at hdist; simp only [h2, ↓reduceIte]; omega
          rcases ih (hp + 1) hdist' (by omega) with ⟨hrun', hsp'⟩
          exact ⟨by simp [runSteps, hstp, hrun'],
            runSteps_succ_sp hstp (encodeParserState_lt hwf0) hsp'⟩
        · have hgt : hp > 1 + B * st.symIdx := by
            by_cases hle' : hp ≤ 1 + B * st.symIdx
            · simp only [hle', ↓reduceIte] at hdist; omega
            · omega
          have hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G { st with headPos := hp }) =
              (mkParserCfg G { st with headPos := hp - 1 }, none) := by
            rw [stepCfg_mkParserCfg hwf0]
            have hlt' : ¬ hp < 1 + bitsPerSym G.terminals.length * st.symIdx := hlt
            have hgt' : hp > 1 + bitsPerSym G.terminals.length * st.symIdx := hgt
            simp only [parserStepCore, hmode, hbi0, Nat.add_zero, hlt', ↓reduceIte, hgt', contStep,
              applyMove, mkParserCfg]
          have hdist' : (if hp - 1 ≤ 1 + B * st.symIdx then 1 + B * st.symIdx - (hp - 1)
              else hp - 1 - (1 + B * st.symIdx)) = dist := by
            have h1 : ¬ hp ≤ 1 + B * st.symIdx := by omega
            simp only [h1, ↓reduceIte] at hdist; split <;> omega
          rcases ih (hp - 1) hdist' (by omega) with ⟨hrun', hsp'⟩
          exact ⟨by simp [runSteps, hstp, hrun'],
            runSteps_succ_sp hstp (encodeParserState_lt hwf0) hsp'⟩
  have hread : ∀ rem (bi acc : Nat), bi + rem = B → 0 < rem →
      acc = decodeNatFixed ((x.drop (B * st.symIdx)).take bi) →
      let s0 := { st with bitIdx := bi, symAcc := acc, headPos := 1 + B * st.symIdx + bi }
      let sEnd := { st with
        mode := st.retMode, bitIdx := 0,
        symAcc := idxOf w[st.symIdx] G.terminals, headPos := 1 + B * st.symIdx + (B - 1) }
      runSteps (ll1LogSpaceParser G tbl) x rem (mkParserCfg G s0) = (mkParserCfg G sEnd, []) ∧
      ∀ t ≤ rem, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G s0)).1.state < Wlim := by
    intro rem
    induction rem with
    | zero => intro _ _ _ hpos; cases hpos
    | succ rem ih =>
        intro bi acc hsum _ hacc_eq
        have hbi_lt : bi < B := by omega
        have hacc_lt : acc < 2 ^ B := hacc_eq ▸ decodeNatFixed_take_lt _ (by omega)
        have hpos_le : 1 + B * st.symIdx + bi ≤ x.length := by
          have : B * (st.symIdx + 1) ≤ B * w.length := Nat.mul_le_mul_left B hidx_lt
          rw [Nat.mul_succ] at this; dsimp [B] at this hbi_lt ⊢; omega
        have hB_lt : B < 2 ^ B := lt_two_pow_self B
        have hwf0 : ParserStateWF G x.length
            { st with bitIdx := bi, symAcc := acc, headPos := 1 + B * st.symIdx + bi } := by
          rcases hwf with ⟨a0, a1, _, _, a4, a5, a6, a7, _, b1, b2, b3, b4, b5, b6, b7⟩
          simp only [ParserStateWF]
          exact ⟨a0, a1, by dsimp [B] at hbi_lt hB_lt; omega, by dsimp [B] at hacc_lt; omega,
            a4, a5, a6, a7, by omega, b1, b2, b3, b4, b5, b6, b7⟩
        have hidx_x : B * st.symIdx + bi < x.length := by omega
        have hread_sym : readInput x (1 + B * st.symIdx + bi) = .bit x[B * st.symIdx + bi] := by
          rw [show 1 + B * st.symIdx + bi = (B * st.symIdx + bi) + 1 by omega, readInput,
            List.getElem?_eq_getElem hidx_x]
        have hacc_next : acc + (if x[B * st.symIdx + bi] then 2 ^ bi else 0) =
            decodeNatFixed ((x.drop (B * st.symIdx)).take (bi + 1)) := by
          have hlt_d : bi < (x.drop (B * st.symIdx)).length := by simp only [List.length_drop]; omega
          have htk : (x.drop (B * st.symIdx)).take (bi + 1) =
              (x.drop (B * st.symIdx)).take bi ++ [x[B * st.symIdx + bi]] := by
            simpa [List.getElem_drop] using List.take_succ_eq_append_getElem hlt_d
          have hlen_tk : ((x.drop (B * st.symIdx)).take bi).length = bi := by
            simp only [List.length_take, List.length_drop]; omega
          rw [htk, decodeNatFixed_append_bit, hlen_tk, hacc_eq]
        have hnotlt : ¬ (1 + bitsPerSym G.terminals.length * st.symIdx + bi <
            1 + bitsPerSym G.terminals.length * st.symIdx + bi) := Nat.lt_irrefl _
        have hread_sym' : readInput x (1 + bitsPerSym G.terminals.length * st.symIdx + bi) =
            .bit x[B * st.symIdx + bi] := hread_sym
        cases rem with
        | zero =>
            have hacc_final : acc + (if x[B * st.symIdx + bi] then 2 ^ bi else 0) =
                idxOf w[st.symIdx] G.terminals := by
              rw [hacc_next, show bi + 1 = B by omega]; exact hget_dec st.symIdx hidx_lt
            have hbi_sub : bi = B - 1 := by omega
            have hnotltB : ¬ (bi + 1 < bitsPerSym G.terminals.length) := by dsimp [B] at hsum; omega
            have hstp : stepCfg (ll1LogSpaceParser G tbl) x
                (mkParserCfg G { st with bitIdx := bi, symAcc := acc, headPos := 1 + B * st.symIdx + bi }) =
                (mkParserCfg G { st with
                  mode := st.retMode, bitIdx := 0,
                  symAcc := idxOf w[st.symIdx] G.terminals,
                  headPos := 1 + B * st.symIdx + (B - 1) }, none) := by
              rw [stepCfg_mkParserCfg hwf0]
              dsimp only [parserStepCore, B]
              simp only [hmode, hnotlt, ↓reduceIte, hread_sym', hnotltB, contStep, applyMove,
                mkParserCfg, hacc_final]
              rw [hbi_sub]
            have hwf_end : ParserStateWF G x.length { st with
                mode := st.retMode, bitIdx := 0,
                symAcc := idxOf w[st.symIdx] G.terminals,
                headPos := 1 + B * st.symIdx + (B - 1) } := by
              have hidx_s := (idxOf_spec (hwm _ (List.getElem_mem hidx_lt))).1
              have hmul_le : B * (st.symIdx + 1) ≤ B * w.length := Nat.mul_le_mul_left B hidx_lt
              rw [Nat.mul_succ] at hmul_le
              rcases hwf with ⟨_, a1, _, _, a4, a5, a6, a7, _, b1, b2, b3, b4, b5, b6, b7⟩
              simp only [ParserStateWF]
              exact ⟨a1, a1, by omega, by omega, a4, a5, a6, a7, by dsimp only [B] at hmul_le hB ⊢; omega,
                b1, b2, b3, b4, b5, b6, b7⟩
            exact ⟨by simp [runSteps, hstp],
              runSteps_one_sp hstp (encodeParserState_lt hwf0) (encodeParserState_lt hwf_end)⟩
        | succ rem' =>
            have hltB : bi + 1 < bitsPerSym G.terminals.length := by dsimp [B] at hsum; omega
            have hstp : stepCfg (ll1LogSpaceParser G tbl) x
                (mkParserCfg G { st with bitIdx := bi, symAcc := acc, headPos := 1 + B * st.symIdx + bi }) =
                (mkParserCfg G { st with
                  bitIdx := bi + 1,
                  symAcc := acc + (if x[B * st.symIdx + bi] then 2 ^ bi else 0),
                  headPos := 1 + B * st.symIdx + (bi + 1) }, none) := by
              rw [stepCfg_mkParserCfg hwf0]
              dsimp only [parserStepCore, B]
              simp only [hmode, hnotlt, ↓reduceIte, hread_sym', hltB, contStep, applyMove,
                show 1 + bitsPerSym G.terminals.length * st.symIdx + bi < x.length + 1 by
                  dsimp [B] at hpos_le; omega, mkParserCfg]
              rw [show 1 + bitsPerSym G.terminals.length * st.symIdx + bi + 1 =
                1 + bitsPerSym G.terminals.length * st.symIdx + (bi + 1) by omega]
            rcases ih (bi + 1) (acc + (if x[B * st.symIdx + bi] then 2 ^ bi else 0))
              (by omega) (Nat.succ_pos _) hacc_next with ⟨hrun', hsp'⟩
            exact ⟨by rw [runSteps, hstp]; exact hrun',
              runSteps_succ_sp hstp (encodeParserState_lt hwf0) hsp'⟩
  let dist := if st.headPos ≤ 1 + B * st.symIdx then 1 + B * st.symIdx - st.headPos
    else st.headPos - (1 + B * st.symIdx)
  rcases hseek dist st.headPos rfl hwf.2.2.2.2.2.2.2.2.1 with ⟨hrun1, hsp1⟩
  rcases hread B 0 0 (by omega) hB (by simp [decodeNatFixed]) with ⟨hrun2, hsp2⟩
  have hst0_eq : { st with headPos := st.headPos } = st := by cases st; rfl
  have hst1_eq : { st with bitIdx := 0, symAcc := 0, headPos := 1 + B * st.symIdx + 0 } =
      { st with headPos := 1 + B * st.symIdx } := by cases st; simp_all
  rw [hst0_eq] at hrun1 hsp1; rw [hst1_eq] at hrun2 hsp2
  rcases runSteps_chain hrun1 hrun2 hsp1 hsp2 with ⟨hrun_all, hsp_all⟩
  have hidx_s := (idxOf_spec (hwm _ (List.getElem_mem hidx_lt))).1
  have hwf_end : ParserStateWF G x.length { st with
      mode := st.retMode, bitIdx := 0, symAcc := idxOf w[st.symIdx] G.terminals,
      headPos := 1 + B * st.symIdx + (B - 1) } := by
    rcases hwf with ⟨_, a1, _, _, a4, a5, a6, a7, _, b1, b2, b3, b4, b5, b6, b7⟩
    have : B * (st.symIdx + 1) ≤ B * w.length := Nat.mul_le_mul_left B hidx_lt
    rw [Nat.mul_succ] at this; simp only [ParserStateWF]
    exact ⟨a1, a1, by omega, by omega, a4, a5, a6, a7, by dsimp [B] at this hB ⊢; omega,
      b1, b2, b3, b4, b5, b6, b7⟩
  exact ⟨dist + B, 1 + B * st.symIdx + (B - 1), hwf_end.2.2.2.2.2.2.2.2.1, hwf_end,
    by simpa using hrun_all, hsp_all⟩

/-- **Sub-phase Lemma B (`SCAN_VALIDATE`):** From `initCfg`, `ll1LogSpaceParser` scans the input
    tape once, rejecting with `[false]` iff `decodeWord G x = none`, and otherwise entering
    `mode = 2` (`START_STEP`) with `n = w.length`, `i = 0`, `curZ = initSlotVec G`, and
    `headPos = x.length + 1` while staying strictly within the logarithmic workspace limit. -/
private theorem scanValidate_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (x : Word) :
    let Wlim := 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length
    match decodeWord G x with
    | none =>
        ∃ T, (runSteps (ll1LogSpaceParser G tbl) x T (initCfg (ll1LogSpaceParser G tbl))).1.halted = true ∧
          (runSteps (ll1LogSpaceParser G tbl) x T (initCfg (ll1LogSpaceParser G tbl))).2 = [false] ∧
          ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (initCfg (ll1LogSpaceParser G tbl))).1.state < Wlim
    | some w =>
        ∃ T,
          let st2 := { initParserState G with
            mode := 2, headPos := x.length + 1, n := w.length, i := 0,
            curZ := initSlotVec G, nextZ := emptySlotVec G.nonterms.length }
          ParserStateWF G x.length st2 ∧
          runSteps (ll1LogSpaceParser G tbl) x T (initCfg (ll1LogSpaceParser G tbl)) =
            (mkParserCfg G st2, []) ∧
          ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (initCfg (ll1LogSpaceParser G tbl))).1.state < Wlim := by
  let B := bitsPerSym G.terminals.length
  let σ := G.terminals.length
  let M := G.nonterms.length
  let Wlim := 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length
  have hB : 0 < B := bitsPerSym_pos _
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  have hB_lt : B < 2 ^ B := lt_two_pow_self B
  have hscan : ∀ rem (cnt : Nat), x.length - B * cnt = rem → B * cnt ≤ x.length →
      let st_in := { initParserState G with headPos := 1 + B * cnt, n := cnt, bitIdx := 0, symAcc := 0 }
      match decodeWordAux G.terminals B hB (x.drop (B * cnt)) with
      | none =>
          ∃ T, (runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st_in)).1.halted = true ∧
            (runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st_in)).2 = [false] ∧
            ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G st_in)).1.state < Wlim
      | some w_rest =>
          ∃ T,
            let st2 := { initParserState G with
              mode := 2, headPos := x.length + 1, n := cnt + w_rest.length, i := 0,
              curZ := initSlotVec G, nextZ := emptySlotVec M }
            ParserStateWF G x.length st2 ∧
            runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st_in) = (mkParserCfg G st2, []) ∧
            ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G st_in)).1.state < Wlim := by
    intro rem
    refine Nat.strongRecOn rem fun rem ih cnt hrem hle => ?_
    have hcnt_le : cnt ≤ x.length := by
      have : 1 * cnt ≤ B * cnt := Nat.mul_le_mul_right cnt hB; omega
    have hwf_in := parserStateWF_scan G (len := x.length) (hp := 1 + B * cnt) (n := cnt)
      (bi := 0) (acc := 0) (by omega) (by omega) (by omega) hcnt_le
    have hchunk : ∀ d (bi acc : Nat), bi + d < B → B * cnt + bi + d ≤ x.length →
        acc = decodeNatFixed ((x.drop (B * cnt)).take bi) →
        let s0 := { initParserState G with
          headPos := 1 + B * cnt + bi, n := cnt, bitIdx := bi, symAcc := acc }
        let s1 := { initParserState G with
          headPos := 1 + B * cnt + (bi + d), n := cnt, bitIdx := bi + d,
          symAcc := decodeNatFixed ((x.drop (B * cnt)).take (bi + d)) }
        runSteps (ll1LogSpaceParser G tbl) x d (mkParserCfg G s0) = (mkParserCfg G s1, []) ∧
        ∀ t ≤ d, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G s0)).1.state < Wlim := by
      intro d
      induction d with
      | zero =>
          intro bi acc hltB hle_x hacc
          have hacc_lt : acc < 2 ^ B := hacc ▸ decodeNatFixed_take_lt _ (by omega)
          have hwf0 := parserStateWF_scan G (len := x.length) (hp := 1 + B * cnt + bi) (n := cnt)
            (bi := bi) (acc := acc) (by dsimp [B] at hltB hB_lt; omega)
            (by dsimp [B] at hacc_lt; omega) (by omega) hcnt_le
          refine ⟨by simp [runSteps, hacc], fun t ht => ?_⟩
          have : t = 0 := by omega
          subst this; exact encodeParserState_lt hwf0
      | succ d ihd =>
          intro bi acc hltB hle_x hacc
          have hacc_lt : acc < 2 ^ B := hacc ▸ decodeNatFixed_take_lt _ (by omega)
          have hwf0 := parserStateWF_scan G (len := x.length) (hp := 1 + B * cnt + bi) (n := cnt)
            (bi := bi) (acc := acc) (by dsimp [B] at hltB hB_lt; omega)
            (by dsimp [B] at hacc_lt; omega) (by omega) hcnt_le
          have hidx_x : B * cnt + bi < x.length := by omega
          have hread_sym : readInput x (1 + B * cnt + bi) = .bit x[B * cnt + bi] := by
            rw [show 1 + B * cnt + bi = (B * cnt + bi) + 1 by omega, readInput,
              List.getElem?_eq_getElem hidx_x]
          have hacc_next : acc + (if x[B * cnt + bi] then 2 ^ bi else 0) =
              decodeNatFixed ((x.drop (B * cnt)).take (bi + 1)) := by
            have hlt_d : bi < (x.drop (B * cnt)).length := by simp only [List.length_drop]; omega
            have htk : (x.drop (B * cnt)).take (bi + 1) =
                (x.drop (B * cnt)).take bi ++ [x[B * cnt + bi]] := by
              simpa [List.getElem_drop] using List.take_succ_eq_append_getElem hlt_d
            have hlen_tk : ((x.drop (B * cnt)).take bi).length = bi := by
              simp only [List.length_take, List.length_drop]; omega
            rw [htk, decodeNatFixed_append_bit, hlen_tk, hacc]
          have hneB : (bi + 1 == bitsPerSym G.terminals.length) = false := by
            simp only [beq_eq_false_iff_ne]; dsimp [B] at hltB; omega
          have hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G
              { initParserState G with headPos := 1 + B * cnt + bi, n := cnt, bitIdx := bi, symAcc := acc }) =
              (mkParserCfg G { initParserState G with
                headPos := 1 + B * cnt + (bi + 1), n := cnt, bitIdx := bi + 1,
                symAcc := acc + (if x[B * cnt + bi] then 2 ^ bi else 0) }, none) := by
            rw [stepCfg_mkParserCfg hwf0]
            simp only [parserStepCore, initParserState, hread_sym, hneB, Bool.false_eq_true,
              ↓reduceIte, contStep, applyMove, show 1 + B * cnt + bi < x.length + 1 by omega, mkParserCfg]
            rw [show 1 + B * cnt + bi + 1 = 1 + B * cnt + (bi + 1) by omega]
          rcases ihd (bi + 1) (acc + (if x[B * cnt + bi] then 2 ^ bi else 0))
            (by omega) (by omega) hacc_next with ⟨hrun', hsp'⟩
          rw [show bi + 1 + d = bi + (d + 1) by omega] at hrun'
          exact ⟨by simp [runSteps, hstp, hrun'],
            runSteps_succ_sp hstp (encodeParserState_lt hwf0) hsp'⟩
    cases hrem_eq : rem with
    | zero =>
        have hdrop0 : x.drop (B * cnt) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop0, decodeWordAux, decodeWordAuxFuel]; simp only [List.length_nil, Nat.add_zero]
        have hpos_end : 1 + B * cnt = x.length + 1 := by omega
        have hread_end : readInput x (1 + B * cnt) = .rightEnd :=
          hpos_end ▸ (readInput_eq_rightEnd_iff (Nat.le_refl _)).mpr rfl
        have hwf_end : ParserStateWF G x.length { initParserState G with
            mode := 2, headPos := x.length + 1, n := cnt, i := 0,
            curZ := initSlotVec G, nextZ := emptySlotVec M } := by
          simp only [ParserStateWF, initParserState]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            Nat.le_refl _, hcnt_le, by omega, by omega, by simp [initSlotVec],
            by simp [emptySlotVec, M], ?_, fun v hv => by simp [emptySlotVec] at hv; omega⟩
          intro v hv
          rcases mem_set_or hv with hmem | rfl
          · simp only [List.mem_replicate] at hmem; omega
          · omega
        have hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G
            { initParserState G with headPos := 1 + B * cnt, n := cnt, bitIdx := 0, symAcc := 0 }) =
            (mkParserCfg G { initParserState G with
              mode := 2, headPos := x.length + 1, n := cnt, i := 0,
              curZ := initSlotVec G, nextZ := emptySlotVec M }, none) := by
          rw [stepCfg_mkParserCfg hwf_in]
          dsimp only [parserStepCore, initParserState, M]
          rw [hread_end]
          simp only [beq_self_eq_true, ↓reduceIte, contStep, applyMove, hpos_end, mkParserCfg]
        exact ⟨1, hwf_end, by simp [runSteps, hstp],
          runSteps_one_sp hstp (encodeParserState_lt hwf_in) (encodeParserState_lt hwf_end)⟩
    | succ rem' =>
        have hdrop_ne : x.drop (B * cnt) ≠ [] := fun h0 => by
          have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this; omega
        cases hdrop_c : x.drop (B * cnt) with
        | nil => exact absurd hdrop_c hdrop_ne
        | cons b0 bs0 =>
            rw [decodeWordAux_cons]
            have hlen_rem : (b0 :: bs0).length = rem' + 1 := by
              have := congrArg List.length hdrop_c; simp only [List.length_drop] at this; omega
            by_cases hltB : (b0 :: bs0).length < B
            · simp only [hltB, ↓reduceDIte]
              rcases hchunk (rem' + 1) 0 0 (by omega) (by omega) (by simp [decodeNatFixed]) with
                ⟨hrun1, hsp1⟩
              simp only [Nat.add_zero, Nat.zero_add] at hrun1 hsp1
              have hacc_lt := decodeNatFixed_take_lt (x.drop (B * cnt)) (bi := rem' + 1) (B := B) (by omega)
              have hwf_mid := parserStateWF_scan G (len := x.length)
                (hp := 1 + B * cnt + (rem' + 1)) (n := cnt) (bi := rem' + 1)
                (acc := decodeNatFixed ((x.drop (B * cnt)).take (rem' + 1)))
                (by dsimp only [B] at hltB hB_lt; omega) (by dsimp only [B] at *; omega)
                (by omega) hcnt_le
              have hread_end : readInput x (1 + B * cnt + (rem' + 1)) = .rightEnd := by
                rw [show 1 + B * cnt + (rem' + 1) = x.length + 1 by omega]
                exact (readInput_eq_rightEnd_iff (Nat.le_refl _)).mpr rfl
              have hstp_rej : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G
                  { initParserState G with
                    headPos := 1 + B * cnt + (rem' + 1), n := cnt, bitIdx := rem' + 1,
                    symAcc := decodeNatFixed ((x.drop (B * cnt)).take (rem' + 1)) }) =
                  (⟨0, 1 + B * cnt + (rem' + 1), true⟩, some false) := by
                rw [stepCfg_mkParserCfg hwf_mid]
                simp only [parserStepCore, initParserState, hread_end, beq_iff_eq,
                  Nat.add_one_ne_zero, ↓reduceIte, haltStep, applyMove]
              have hrun2 : runSteps (ll1LogSpaceParser G tbl) x 1 (mkParserCfg G
                  { initParserState G with
                    headPos := 1 + B * cnt + (rem' + 1), n := cnt, bitIdx := rem' + 1,
                    symAcc := decodeNatFixed ((x.drop (B * cnt)).take (rem' + 1)) }) =
                  (⟨0, 1 + B * cnt + (rem' + 1), true⟩, [false]) := by simp [runSteps, hstp_rej]
              have hsp2 := runSteps_one_sp hstp_rej (encodeParserState_lt hwf_mid) (zero_lt_ws _ _ _)
              rcases runSteps_chain hrun1 hrun2 hsp1 hsp2 with ⟨hall, hsp_all⟩
              exact ⟨rem' + 1 + 1, by simp [hall], by simp [hall], hsp_all⟩
            · simp only [hltB, ↓reduceDIte]
              rcases hchunk (B - 1) 0 0 (by omega) (by omega) (by simp [decodeNatFixed]) with
                ⟨hrun1, hsp1⟩
              simp only [Nat.add_zero, Nat.zero_add] at hrun1 hsp1
              let acc_prev := decodeNatFixed ((x.drop (B * cnt)).take (B - 1))
              have hacc_prev_lt : acc_prev < 2 ^ B := decodeNatFixed_take_lt _ (by omega)
              have hwf_mid := parserStateWF_scan G (len := x.length)
                (hp := 1 + B * cnt + (B - 1)) (n := cnt) (bi := B - 1) (acc := acc_prev)
                (by dsimp [B] at hB_lt; omega) (by dsimp [B] at hacc_prev_lt; omega) (by omega) hcnt_le
              have hidx_last : B * cnt + (B - 1) < x.length := by omega
              have hread_last : readInput x (1 + B * cnt + (B - 1)) = .bit x[B * cnt + (B - 1)] := by
                rw [show 1 + B * cnt + (B - 1) = (B * cnt + (B - 1)) + 1 by omega, readInput,
                  List.getElem?_eq_getElem hidx_last]
              have hacc_full : acc_prev + (if x[B * cnt + (B - 1)] then 2 ^ (B - 1) else 0) =
                  decodeNatFixed ((b0 :: bs0).take B) := by
                rw [← hdrop_c]
                have hlt_d : B - 1 < (x.drop (B * cnt)).length := by simp only [List.length_drop]; omega
                have htk : (x.drop (B * cnt)).take B =
                    (x.drop (B * cnt)).take (B - 1) ++ [x[B * cnt + (B - 1)]] := by
                  have h1 := List.take_succ_eq_append_getElem hlt_d
                  rw [show B - 1 + 1 = B by omega] at h1
                  simpa [List.getElem_drop] using h1
                have hlen_tk : ((x.drop (B * cnt)).take (B - 1)).length = B - 1 := by
                  simp only [List.length_take, List.length_drop]; omega
                rw [htk, decodeNatFixed_append_bit, hlen_tk]
              have hbi_eqB : (B - 1 + 1 == bitsPerSym G.terminals.length) = true := by
                simp [show B - 1 + 1 = bitsPerSym G.terminals.length by dsimp [B]; omega]
              cases hget : G.terminals[decodeNatFixed ((b0 :: bs0).take B)]? with
              | none =>
                  have hge_sig : ¬ decodeNatFixed ((b0 :: bs0).take B) < G.terminals.length := fun hlt => by
                    rw [List.getElem?_eq_getElem hlt] at hget; cases hget
                  have hstp_rej : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G
                      { initParserState G with
                        headPos := 1 + B * cnt + (B - 1), n := cnt,
                        bitIdx := B - 1, symAcc := acc_prev }) =
                      (⟨0, 1 + B * cnt + (B - 1), true⟩, some false) := by
                    rw [stepCfg_mkParserCfg hwf_mid]
                    simp only [parserStepCore, initParserState, hread_last, hbi_eqB,
                      ↓reduceIte, hacc_full, hge_sig, haltStep, applyMove]
                  have hrun2 : runSteps (ll1LogSpaceParser G tbl) x 1 (mkParserCfg G
                      { initParserState G with
                        headPos := 1 + B * cnt + (B - 1), n := cnt,
                        bitIdx := B - 1, symAcc := acc_prev }) =
                      (⟨0, 1 + B * cnt + (B - 1), true⟩, [false]) := by simp [runSteps, hstp_rej]
                  have hsp2 := runSteps_one_sp hstp_rej (encodeParserState_lt hwf_mid) (zero_lt_ws _ _ _)
                  rcases runSteps_chain hrun1 hrun2 hsp1 hsp2 with ⟨hall, hsp_all⟩
                  exact ⟨(B - 1) + 1, by simp [hall], by simp [hall], hsp_all⟩
              | some a =>
                  have hlt_sig : decodeNatFixed ((b0 :: bs0).take B) < G.terminals.length :=
                    Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hget; cases hget
                  have hpos_next : 1 + B * cnt + (B - 1) + 1 = 1 + B * (cnt + 1) := by
                    rw [Nat.mul_succ]; omega
                  have hcnt1_le : cnt + 1 ≤ x.length := by
                    have : 1 * (cnt + 1) ≤ B * (cnt + 1) := Nat.mul_le_mul_right _ hB
                    rw [Nat.mul_succ] at this; omega
                  have hwf_next := parserStateWF_scan G (len := x.length)
                    (hp := 1 + B * (cnt + 1)) (n := cnt + 1) (bi := 0) (acc := 0)
                    (by omega) (by omega) (by rw [Nat.mul_succ]; omega) hcnt1_le
                  have hstp_ok : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G
                      { initParserState G with
                        headPos := 1 + B * cnt + (B - 1), n := cnt,
                        bitIdx := B - 1, symAcc := acc_prev }) =
                      (mkParserCfg G { initParserState G with
                        headPos := 1 + B * (cnt + 1), n := cnt + 1, bitIdx := 0, symAcc := 0 }, none) := by
                    rw [stepCfg_mkParserCfg hwf_mid]
                    simp only [parserStepCore, initParserState, hread_last, hbi_eqB,
                      ↓reduceIte, hacc_full, hlt_sig, contStep, applyMove,
                      show 1 + B * cnt + (B - 1) < x.length + 1 by omega, hpos_next, mkParserCfg]
                  have hrun2 : runSteps (ll1LogSpaceParser G tbl) x 1 (mkParserCfg G
                      { initParserState G with
                        headPos := 1 + B * cnt + (B - 1), n := cnt,
                        bitIdx := B - 1, symAcc := acc_prev }) =
                      (mkParserCfg G { initParserState G with
                        headPos := 1 + B * (cnt + 1), n := cnt + 1, bitIdx := 0, symAcc := 0 }, []) := by
                    simp [runSteps, hstp_ok]
                  have hsp2 := runSteps_one_sp hstp_ok (encodeParserState_lt hwf_mid)
                    (encodeParserState_lt hwf_next)
                  rcases runSteps_chain hrun1 hrun2 hsp1 hsp2 with ⟨hrun12, hsp12⟩
                  have hdrop_next : (b0 :: bs0).drop B = x.drop (B * (cnt + 1)) := by
                    rw [← hdrop_c, List.drop_drop, Nat.mul_succ]
                  have hih := ih (x.length - B * (cnt + 1)) (by rw [Nat.mul_succ]; omega) (cnt + 1)
                    rfl (by rw [Nat.mul_succ]; omega)
                  rw [hdrop_next]
                  cases hd_next : decodeWordAux G.terminals B hB (x.drop (B * (cnt + 1))) with
                  | none =>
                      simp only [hd_next] at hih ⊢
                      rcases hih with ⟨T3, hh3, ho3, hsp3⟩
                      rcases runSteps_chain_halt hrun12 hsp12 hh3 ho3 hsp3 with ⟨hh', ho', hsp'⟩
                      exact ⟨(B - 1) + 1 + T3, hh', ho', hsp'⟩
                  | some ws =>
                      simp only [hd_next, Option.map_some] at hih ⊢
                      rcases hih with ⟨T3, hwf3, hrun3, hsp3⟩
                      rcases runSteps_chain hrun12 hrun3 hsp12 hsp3 with ⟨hall, hsp_all⟩
                      rw [show cnt + 1 + ws.length = cnt + (a :: ws).length by simp; omega] at hwf3 hall
                      exact ⟨(B - 1) + 1 + T3, hwf3, by simpa using hall, hsp_all⟩
  have hwf0 : ParserStateWF G x.length (initParserState G) :=
    parserStateWF_scan G (len := x.length) (hp := 0) (n := 0) (bi := 0) (acc := 0)
      (by omega) (by omega) (by omega) (Nat.zero_le _)
  have hwf1 : ParserStateWF G x.length { initParserState G with headPos := 1 } :=
    parserStateWF_scan G (len := x.length) (hp := 1) (n := 0) (bi := 0) (acc := 0)
      (by omega) (by omega) (by omega) (Nat.zero_le _)
  have hstp0 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G (initParserState G)) =
      (mkParserCfg G { initParserState G with headPos := 1 }, none) := by
    rw [stepCfg_mkParserCfg hwf0]
    simp only [parserStepCore, initParserState, readInput, contStep, applyMove,
      Nat.zero_lt_succ, ↓reduceIte, mkParserCfg]
  have hrun0 : runSteps (ll1LogSpaceParser G tbl) x 1 (initCfg (ll1LogSpaceParser G tbl)) =
      (mkParserCfg G { initParserState G with headPos := 1 }, []) := by
    change runSteps (ll1LogSpaceParser G tbl) x 1 (mkParserCfg G (initParserState G)) = _
    simp [runSteps, hstp0]
  have hsp0 : ∀ t ≤ 1, (runSteps (ll1LogSpaceParser G tbl) x t
      (initCfg (ll1LogSpaceParser G tbl))).1.state < Wlim :=
    runSteps_one_sp hstp0 (encodeParserState_lt hwf0) (encodeParserState_lt hwf1)
  have hsc := hscan x.length 0 (by simp) (Nat.zero_le _)
  simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, Nat.zero_add] at hsc
  simp only [decodeWord]
  cases hd : decodeWordAux G.terminals B hB x with
  | none =>
      simp only [hd] at hsc ⊢
      rcases hsc with ⟨T1, hh1, ho1, hsp1⟩
      rcases runSteps_chain_halt hrun0 hsp0 hh1 ho1 hsp1 with ⟨hh', ho', hsp'⟩
      exact ⟨1 + T1, hh', ho', hsp'⟩
  | some w =>
      simp only [hd] at hsc ⊢
      rcases hsc with ⟨T1, hwf_end, hrun1, hsp1⟩
      rcases runSteps_chain hrun0 hrun1 hsp0 hsp1 with ⟨hall, hsp_all⟩
      exact ⟨1 + T1, hwf_end, by simpa using hall, hsp_all⟩

/-- Predicate: `ll1LogSpaceParser` halts from `st` emitting `[ans]` within the log-space limit. -/
private def HaltsWith {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (x : Word) (st : ParserState) (ans : Bool) : Prop :=
  ∃ T, (runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st)).1.halted = true ∧
    (runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st)).2 = [ans] ∧
    ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G st)).1.state <
      2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length

/-- Predicate: `ll1LogSpaceParser` runs silently from `st` to a well-formed `st'` satisfying `P`. -/
private def RunsTo {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (x : Word) (st : ParserState)
    (P : ParserState → Prop) : Prop :=
  ∃ T st', ParserStateWF G x.length st' ∧ P st' ∧
    runSteps (ll1LogSpaceParser G tbl) x T (mkParserCfg G st) = (mkParserCfg G st', []) ∧
    ∀ t ≤ T, (runSteps (ll1LogSpaceParser G tbl) x t (mkParserCfg G st)).1.state <
      2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length

/-- Zero-step `RunsTo` witness. -/
private theorem runsTo_refl {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st : ParserState}
    {P : ParserState → Prop} (hwf : ParserStateWF G x.length st) (hp : P st) :
    RunsTo G tbl x st P :=
  ⟨0, st, hwf, hp, rfl, fun t ht => by rw [show t = 0 by omega]; exact encodeParserState_lt hwf⟩

/-- One-step silent transition into `RunsTo`. -/
private theorem runsTo_step {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st st1 : ParserState}
    {P : ParserState → Prop} (hwf : ParserStateWF G x.length st) (hwf1 : ParserStateWF G x.length st1)
    (hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st1, none))
    (hnext : RunsTo G tbl x st1 P) : RunsTo G tbl x st P := by
  rcases hnext with ⟨T, st', hwf', hp', hrun, hsp⟩
  rcases runSteps_chain (c1 := mkParserCfg G st1) (o1 := []) (by simp [runSteps, hstp]) hrun
    (runSteps_one_sp hstp (encodeParserState_lt hwf) (encodeParserState_lt hwf1)) hsp with ⟨hall, hsp_all⟩
  exact ⟨1 + T, st', hwf', hp', by simpa using hall, hsp_all⟩

/-- One-step silent transition into `HaltsWith`. -/
private theorem haltsWith_step {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st st1 : ParserState} {ans : Bool}
    (hwf : ParserStateWF G x.length st) (hwf1 : ParserStateWF G x.length st1)
    (hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st1, none))
    (hnext : HaltsWith G tbl x st1 ans) : HaltsWith G tbl x st ans := by
  rcases hnext with ⟨T, hh, ho, hsp⟩
  rcases runSteps_chain_halt (c1 := mkParserCfg G st1) (by simp [runSteps, hstp])
    (runSteps_one_sp hstp (encodeParserState_lt hwf) (encodeParserState_lt hwf1)) hh ho hsp with ⟨hh', ho', hsp'⟩
  exact ⟨1 + T, hh', ho', hsp'⟩

/-- One-step immediate halt into `HaltsWith`. -/
private theorem haltsWith_one {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st : ParserState} {ans : Bool}
    (hwf : ParserStateWF G x.length st)
    (hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (⟨0, st.headPos, true⟩, some ans)) :
    HaltsWith G tbl x st ans :=
  ⟨1, by simp [runSteps, hstp], by simp [runSteps, hstp],
    runSteps_one_sp hstp (encodeParserState_lt hwf) (zero_lt_ws _ _ _)⟩

/-- Chain `RunsTo` into `RunsTo`. -/
private theorem runsTo_bind {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st : ParserState}
    {P Q : ParserState → Prop} (h1 : RunsTo G tbl x st P)
    (h2 : ∀ st1, ParserStateWF G x.length st1 → P st1 → RunsTo G tbl x st1 Q) :
    RunsTo G tbl x st Q := by
  rcases h1 with ⟨T1, st1, hwf1, hp1, hrun1, hsp1⟩
  rcases h2 st1 hwf1 hp1 with ⟨T2, st2, hwf2, hq2, hrun2, hsp2⟩
  rcases runSteps_chain hrun1 hrun2 hsp1 hsp2 with ⟨hall, hsp_all⟩
  exact ⟨T1 + T2, st2, hwf2, hq2, by simpa using hall, hsp_all⟩

/-- Chain `RunsTo` into `HaltsWith`. -/
private theorem runsTo_bind_halt {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {x : Word} {st : ParserState}
    {P : ParserState → Prop} {ans : Bool} (h1 : RunsTo G tbl x st P)
    (h2 : ∀ st1, ParserStateWF G x.length st1 → P st1 → HaltsWith G tbl x st1 ans) :
    HaltsWith G tbl x st ans := by
  rcases h1 with ⟨T1, st1, hwf1, hp1, hrun1, hsp1⟩
  rcases h2 st1 hwf1 hp1 with ⟨T2, hh2, ho2, hsp2⟩
  rcases runSteps_chain_halt hrun1 hsp1 hh2 ho2 hsp2 with ⟨hh', ho', hsp'⟩
  exact ⟨T1 + T2, hh', ho', hsp'⟩

/-- **Sub-phase Lemma C (`MATCH_TERM`):** From `mode = 4` with `tbl G.nonterms[q] look = some (.term y)`
    and `i + y.length ≤ w.length`, verifies `w[i + sIdx .. i + y.length) = y.drop sIdx`,
    returning to `mode = 3` with `q + 1` on match or halting `[false]` on mismatch. -/
private theorem matchTerm_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1)
    {x : Word} {w y : List Sym} (hdec : decodeWord G x = some w) {st : ParserState}
    (hmode : st.mode = 4) (hn : st.n = w.length) (hq : st.q < G.nonterms.length)
    (ht : tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some (.term y))
    (hbound : st.i + y.length ≤ w.length) (hs_le : st.sIdx ≤ y.length)
    (hwf : ParserStateWF G x.length st) :
    if (w.drop (st.i + st.sIdx)).take (y.length - st.sIdx) = y.drop st.sIdx then
      RunsTo G tbl x st fun st' =>
        st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
        st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = st.nextZ
    else HaltsWith G tbl x st false := by
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  rcases decodeWord_eq_some_props hdec with ⟨hxlen, hwm, _⟩
  have hrule := hll.table_sound _ _ _ ht
  have hy_len : y.length ≤ maxRuleStrLen G := term_length_le_maxRuleStrLen hrule
  have hy_term : ∀ b ∈ y, b ∈ G.terminals := (G.rules_wf _ hrule).2
  have hw_le_x : w.length ≤ x.length := by
    have := Nat.mul_le_mul_right w.length (bitsPerSym_pos G.terminals.length); omega
  have aux : ∀ d (st : ParserState), y.length - st.sIdx = d →
      st.mode = 4 → st.n = w.length → (hq : st.q < G.nonterms.length) →
      tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some (.term y) →
      st.i + y.length ≤ w.length → st.sIdx ≤ y.length → ParserStateWF G x.length st →
      if (w.drop (st.i + st.sIdx)).take (y.length - st.sIdx) = y.drop st.sIdx then
        RunsTo G tbl x st fun st' =>
          st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
          st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = st.nextZ
      else HaltsWith G tbl x st false := by
    intro d; induction d with
    | zero =>
        intro st hd hmode hn hq ht hbound hs_le hwf
        have htriv : (w.drop (st.i + st.sIdx)).take (y.length - st.sIdx) = y.drop st.sIdx := by
          rw [show st.sIdx = y.length by omega, Nat.sub_self, List.take_zero, List.drop_length]
        simp only [htriv, ↓reduceIte]
        let st' := { st with mode := 3, q := st.q + 1, sIdx := 0 }
        have hwf' : ParserStateWF G x.length st' := by
          rcases hwf with ⟨_, a1, a2, a3, a4, _, a6, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
          simp only [ParserStateWF, st']
          exact ⟨by omega, a1, a2, a3, a4, by omega, a6, by omega, b0, b1, b2, b3, b4, b5, b6, b7⟩
        have hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st', none) := by
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, List.getElem?_eq_getElem hq, ht, show ¬ st.sIdx < y.length by omega,
            ↓reduceIte, contStep, applyMove, mkParserCfg, st']
        exact runsTo_step hwf hwf' hstp (runsTo_refl hwf' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | succ d ih =>
        intro st hd hmode hn hq ht hbound hs_le hwf
        have hslt : st.sIdx < y.length := by omega
        have hpos_lt : st.i + st.sIdx < w.length := by omega
        let st1 := { st with mode := 1, retMode := 7, symIdx := st.i + st.sIdx, bitIdx := 0, symAcc := 0 }
        have hwf1 : ParserStateWF G x.length st1 := by
          rcases hwf with ⟨_, _, _, _, a4, a5, a6, a7, b0, b1, b2, _, b4, b5, b6, b7⟩
          simp only [ParserStateWF, st1]
          exact ⟨by omega, by omega, by omega, by omega, a4, a5, a6, a7, b0, b1, b2, by omega,
            b4, b5, b6, b7⟩
        have hstp1 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st1, none) := by
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, List.getElem?_eq_getElem hq, ht, hslt, ↓reduceIte,
            contStep, applyMove, mkParserCfg, st1]
        rcases seekRead_correct (tbl := tbl) hdec (st := st1) rfl rfl rfl hpos_lt hn hwf1 with
          ⟨T_sr, head1, _, hwf2, hrun2, hsp2⟩
        let st2 := { st1 with
          mode := 7, bitIdx := 0, symAcc := idxOf w[st.i + st.sIdx] G.terminals, headPos := head1 }
        have hto2 : RunsTo G tbl x st (· = st2) :=
          runsTo_step hwf hwf1 hstp1 ⟨T_sr, st2, hwf2, rfl, hrun2, hsp2⟩
        have hsplit_lhs : (w.drop (st.i + st.sIdx)).take (y.length - st.sIdx) =
            w[st.i + st.sIdx] :: (w.drop (st.i + (st.sIdx + 1))).take (y.length - (st.sIdx + 1)) := by
          rw [List.drop_eq_getElem_cons hpos_lt, show y.length - st.sIdx = (y.length - (st.sIdx + 1)) + 1 by omega,
            List.take_succ_cons, show st.i + st.sIdx + 1 = st.i + (st.sIdx + 1) by omega]
        have hsplit_rhs : y.drop st.sIdx = y[st.sIdx] :: y.drop (st.sIdx + 1) := List.drop_eq_getElem_cons hslt
        have hidx_iff : idxOf w[st.i + st.sIdx] G.terminals = idxOf y[st.sIdx] G.terminals ↔
            w[st.i + st.sIdx] = y[st.sIdx] := ⟨fun hidx => by
              have h1 := (idxOf_spec (hwm _ (List.getElem_mem hpos_lt))).2
              have h2 := (idxOf_spec (hy_term _ (List.getElem_mem hslt))).2
              rw [hidx, h2] at h1; exact Option.some.inj h1.symm, fun h => by rw [h]⟩
        by_cases hsym_eq : w[st.i + st.sIdx] = y[st.sIdx]
        · have hidx_eq : (idxOf w[st.i + st.sIdx] G.terminals == idxOf y[st.sIdx] G.terminals) = true := by
            simp [hsym_eq]
          let st3 := { st with
            mode := 4, retMode := 7, bitIdx := 0, symAcc := 0,
            sIdx := st.sIdx + 1, symIdx := st.i + st.sIdx, headPos := head1 }
          have hwf3 : ParserStateWF G x.length st3 := by
            rcases hwf2 with ⟨_, a1, a2, _, a4, a5, a6, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
            simp only [ParserStateWF, st1, st3] at a1 a2 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 b7 ⊢
            exact ⟨by omega, a1, a2, by omega, a4, a5, a6, by omega, b0, b1, b2, b3, b4, b5, b6, b7⟩
          have hstp3 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st2) = (mkParserCfg G st3, none) := by
            rw [stepCfg_mkParserCfg hwf2]
            simp only [parserStepCore, List.getElem?_eq_getElem hq, ht, List.getElem?_eq_getElem hslt, hidx_eq,
              ↓reduceIte, contStep, applyMove, mkParserCfg, st1, st3]
          have hih := ih st3 (by simp [st3]; omega) rfl hn hq ht hbound (by simp [st3]; omega) hwf3
          rw [hsplit_lhs, hsplit_rhs]; simp only [st3, List.cons.injEq, hsym_eq, true_and] at hih ⊢
          by_cases htail : (w.drop (st.i + (st.sIdx + 1))).take (y.length - (st.sIdx + 1)) = y.drop (st.sIdx + 1)
          · simp only [htail, ↓reduceIte] at hih ⊢
            exact runsTo_bind hto2 fun _ _ h => by subst h; exact runsTo_step hwf2 hwf3 hstp3 hih
          · simp only [htail, ↓reduceIte] at hih ⊢
            exact runsTo_bind_halt hto2 fun _ _ h => by subst h; exact haltsWith_step hwf2 hwf3 hstp3 hih
        · have hidx_ne : (idxOf w[st.i + st.sIdx] G.terminals == idxOf y[st.sIdx] G.terminals) = false := by
            simp only [beq_eq_false_iff_ne]; intro h; exact hsym_eq (hidx_iff.mp h)
          have hnot_eq : ¬ (w.drop (st.i + st.sIdx)).take (y.length - st.sIdx) = y.drop st.sIdx := by
            rw [hsplit_lhs, hsplit_rhs]; intro h; exact hsym_eq (List.cons.inj h).1
          simp only [hnot_eq, ↓reduceIte]
          have hstp3 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st2) =
              (⟨0, st2.headPos, true⟩, some false) := by
            rw [stepCfg_mkParserCfg hwf2]
            simp only [parserStepCore, List.getElem?_eq_getElem hq, ht, List.getElem?_eq_getElem hslt, hidx_ne,
              Bool.false_eq_true, ↓reduceIte, haltStep, applyMove, st1]; rfl
          exact runsTo_bind_halt hto2 fun _ _ h => by subst h; exact haltsWith_one hwf2 hstp3
  exact aux (y.length - st.sIdx) st rfl hmode hn hq ht hbound hs_le hwf

/-- **Sub-phase Lemma D1 (`MATCH_RIGHT`):** From `mode = 5` on conjunct `c = cs[cIdx]` with Guard 2
    satisfied (`i + 1 + c.right.length + vlen ≤ w.length`), verifies
    `w[w.length - vlen - c.right.length + sIdx .. w.length - vlen) = c.right.drop sIdx`,
    reaching `sIdx = c.right.length` in `mode = 5` on match or halting `[false]` on mismatch. -/
private theorem matchRight_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1)
    {x : Word} {w : List Sym} {cs : List (Conjunct Sym N)} {c : Conjunct Sym N} {vlen : Nat}
    (hdec : decodeWord G x = some w) {st : ParserState}
    (hmode : st.mode = 5) (hn : st.n = w.length) (hq : st.q < G.nonterms.length)
    (hcur : st.curZ[st.q]? = some (vlen + 1))
    (ht : tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some (.conj cs))
    (hc : cs[st.cIdx]? = some c)
    (hguard : st.i + 1 + c.right.length + vlen ≤ w.length) (hs_le : st.sIdx ≤ c.right.length)
    (hwf : ParserStateWF G x.length st) :
    let base := w.length - vlen - c.right.length
    if (w.drop (base + st.sIdx)).take (c.right.length - st.sIdx) = c.right.drop st.sIdx then
      RunsTo G tbl x st fun st' =>
        st'.mode = 5 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q ∧ st'.cIdx = st.cIdx ∧
        st'.sIdx = c.right.length ∧ st'.lookIdx = st.lookIdx ∧
        st'.curZ = st.curZ ∧ st'.nextZ = st.nextZ
    else HaltsWith G tbl x st false := by
  let base := w.length - vlen - c.right.length
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  rcases decodeWord_eq_some_props hdec with ⟨hxlen, hwm, _⟩
  have hrule := hll.table_sound _ _ _ ht
  have hc_mem : c ∈ cs := List.mem_of_getElem? hc
  have hcr_len : c.right.length ≤ maxRuleStrLen G := conj_right_length_le_maxRuleStrLen hrule hc_mem
  have hcr_term : ∀ b ∈ c.right, b ∈ G.terminals := ((G.rules_wf _ hrule).2.2 c hc_mem).2.2
  have hw_le_x : w.length ≤ x.length := by
    have : 1 * w.length ≤ bitsPerSym G.terminals.length * w.length :=
      Nat.mul_le_mul_right _ (bitsPerSym_pos _)
    omega
  have aux : ∀ d (st : ParserState), c.right.length - st.sIdx = d →
      st.mode = 5 → st.n = w.length → (hq : st.q < G.nonterms.length) →
      st.curZ[st.q]? = some (vlen + 1) →
      tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some (.conj cs) →
      cs[st.cIdx]? = some c →
      st.i + 1 + c.right.length + vlen ≤ w.length → st.sIdx ≤ c.right.length →
      ParserStateWF G x.length st →
      if (w.drop (base + st.sIdx)).take (c.right.length - st.sIdx) = c.right.drop st.sIdx then
        RunsTo G tbl x st fun st' =>
          st'.mode = 5 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q ∧ st'.cIdx = st.cIdx ∧
          st'.sIdx = c.right.length ∧ st'.lookIdx = st.lookIdx ∧
          st'.curZ = st.curZ ∧ st'.nextZ = st.nextZ
      else HaltsWith G tbl x st false := by
    intro d
    induction d with
    | zero =>
        intro st hd hmode hn hq hcur ht hc hguard hs_le hwf
        have hseq : st.sIdx = c.right.length := by omega
        have htriv : (w.drop (base + st.sIdx)).take (c.right.length - st.sIdx) = c.right.drop st.sIdx := by
          rw [hseq, Nat.sub_self, List.take_zero, List.drop_length]
        simp only [htriv, ↓reduceIte]
        exact runsTo_refl hwf ⟨hmode, rfl, rfl, rfl, rfl, hseq, rfl, rfl, rfl⟩
    | succ d ih =>
        intro st hd hmode hn hq hcur ht hc hguard hs_le hwf
        have hslt : st.sIdx < c.right.length := by omega
        have hpos_lt : base + st.sIdx < w.length := by omega
        have hguard_b : (st.sIdx == 0 && !(st.i + 1 + c.right.length + vlen ≤ w.length)) = false := by
          simp [hguard]
        let st1 := { st with
          mode := 1, retMode := 8, symIdx := base + st.sIdx, bitIdx := 0, symAcc := 0 }
        have hwf1 : ParserStateWF G x.length st1 := by
          rcases hwf with ⟨_, _, _, _, a4, a5, a6, a7, b0, b1, b2, _, b4, b5, b6, b7⟩
          simp only [ParserStateWF, st1]
          exact ⟨by omega, by omega, by omega, by omega, a4, a5, a6, a7, b0, b1, b2, by omega,
            b4, b5, b6, b7⟩
        have hstp1 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st1, none) := by
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, List.getElem?_eq_getElem hq, hcur, ht, hc, hn, hguard_b,
            Bool.false_eq_true, ↓reduceIte, hslt, contStep, applyMove, mkParserCfg, st1, base]
        rcases seekRead_correct (tbl := tbl) hdec (st := st1) rfl rfl rfl hpos_lt hn hwf1 with
          ⟨T_sr, head1, _, hwf2, hrun2, hsp2⟩
        let st2 := { st1 with
          mode := 8, bitIdx := 0, symAcc := idxOf w[base + st.sIdx] G.terminals, headPos := head1 }
        have hto2 : RunsTo G tbl x st (· = st2) :=
          runsTo_step hwf hwf1 hstp1 ⟨T_sr, st2, hwf2, rfl, hrun2, hsp2⟩
        have hsplit_lhs : (w.drop (base + st.sIdx)).take (c.right.length - st.sIdx) =
            w[base + st.sIdx] :: (w.drop (base + (st.sIdx + 1))).take (c.right.length - (st.sIdx + 1)) := by
          rw [List.drop_eq_getElem_cons hpos_lt,
            show c.right.length - st.sIdx = (c.right.length - (st.sIdx + 1)) + 1 by omega,
            List.take_succ_cons, show base + st.sIdx + 1 = base + (st.sIdx + 1) by omega]
        have hsplit_rhs : c.right.drop st.sIdx = c.right[st.sIdx] :: c.right.drop (st.sIdx + 1) :=
          List.drop_eq_getElem_cons hslt
        have hidx_iff : idxOf w[base + st.sIdx] G.terminals = idxOf c.right[st.sIdx] G.terminals ↔
            w[base + st.sIdx] = c.right[st.sIdx] := ⟨fun hidx => by
              have h1 := (idxOf_spec (hwm _ (List.getElem_mem hpos_lt))).2
              have h2 := (idxOf_spec (hcr_term _ (List.getElem_mem hslt))).2
              rw [hidx, h2] at h1; exact Option.some.inj h1.symm, fun h => by rw [h]⟩
        by_cases hsym_eq : w[base + st.sIdx] = c.right[st.sIdx]
        · have hidx_eq : (idxOf w[base + st.sIdx] G.terminals == idxOf c.right[st.sIdx] G.terminals) =
              true := by simp [hsym_eq]
          let st3 := { st with
            mode := 5, retMode := 8, bitIdx := 0, symAcc := 0,
            sIdx := st.sIdx + 1, symIdx := base + st.sIdx, headPos := head1 }
          have hwf3 : ParserStateWF G x.length st3 := by
            rcases hwf2 with ⟨_, a1, a2, _, a4, a5, a6, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
            simp only [ParserStateWF, st1, st3] at a1 a2 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 b7 ⊢
            exact ⟨by omega, a1, a2, by omega, a4, a5, a6, by omega, b0, b1, b2, b3, b4, b5, b6, b7⟩
          have hstp3 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st2) = (mkParserCfg G st3, none) := by
            rw [stepCfg_mkParserCfg hwf2]
            simp only [parserStepCore, List.getElem?_eq_getElem hq, ht, hc,
              List.getElem?_eq_getElem hslt, hidx_eq, ↓reduceIte, contStep, applyMove,
              mkParserCfg, st1, st3]
          have hih := ih st3 (by simp [st3]; omega) rfl hn hq hcur ht hc hguard
            (by simp [st3]; omega) hwf3
          rw [hsplit_lhs, hsplit_rhs]
          simp only [st3, List.cons.injEq, hsym_eq, true_and] at hih ⊢
          by_cases htail : (w.drop (base + (st.sIdx + 1))).take (c.right.length - (st.sIdx + 1)) =
              c.right.drop (st.sIdx + 1)
          · simp only [htail, ↓reduceIte] at hih ⊢
            exact runsTo_bind hto2 fun _ _ h => by subst h; exact runsTo_step hwf2 hwf3 hstp3 hih
          · simp only [htail, ↓reduceIte] at hih ⊢
            exact runsTo_bind_halt hto2 fun _ _ h => by subst h; exact haltsWith_step hwf2 hwf3 hstp3 hih
        · have hidx_ne : (idxOf w[base + st.sIdx] G.terminals == idxOf c.right[st.sIdx] G.terminals) =
              false := by simp only [beq_eq_false_iff_ne]; intro h; exact hsym_eq (hidx_iff.mp h)
          have hnot_eq : ¬ (w.drop (base + st.sIdx)).take (c.right.length - st.sIdx) =
              c.right.drop st.sIdx := by
            rw [hsplit_lhs, hsplit_rhs]; intro h; exact hsym_eq (List.cons.inj h).1
          simp only [hnot_eq, ↓reduceIte]
          have hstp3 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st2) =
              (⟨0, st2.headPos, true⟩, some false) := by
            rw [stepCfg_mkParserCfg hwf2]
            simp only [parserStepCore, List.getElem?_eq_getElem hq, ht, hc,
              List.getElem?_eq_getElem hslt, hidx_ne, Bool.false_eq_true, ↓reduceIte,
              haltStep, applyMove, st1]
            rfl
          exact runsTo_bind_halt hto2 fun _ _ h => by subst h; exact haltsWith_one hwf2 hstp3
  exact aux (c.right.length - st.sIdx) st rfl hmode hn hq hcur ht hc hguard hs_le hwf

/-- **Sub-phase Lemma D2 (`MATCH_CONJ`):** From `mode = 5` with `sIdx = 0`, simulates
    `succinctProcessConj G w st.i vlen (cs.drop st.cIdx) st.nextZ`, returning to `mode = 3`
    with `q + 1` and updated `nextZ` on `some nextZ'` or halting `[false]` on `none`. -/
private theorem matchConj_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1)
    {x : Word} {w : List Sym} {cs : List (Conjunct Sym N)} {vlen : Nat}
    (hdec : decodeWord G x = some w) {st : ParserState}
    (hmode : st.mode = 5) (hn : st.n = w.length) (hq : st.q < G.nonterms.length)
    (hcur : st.curZ[st.q]? = some (vlen + 1))
    (ht : tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some (.conj cs))
    (hs0 : st.sIdx = 0) (hc_le : st.cIdx ≤ cs.length) (hwf : ParserStateWF G x.length st) :
    match succinctProcessConj G w st.i vlen (cs.drop st.cIdx) st.nextZ with
    | none => HaltsWith G tbl x st false
    | some nextZ' =>
        RunsTo G tbl x st fun st' =>
          st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
          st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  rcases decodeWord_eq_some_props hdec with ⟨hxlen, _, _⟩
  have hrule := hll.table_sound _ _ _ ht
  have hcs_len : cs.length ≤ maxRuleConjCount G := conj_length_le_maxRuleConjCount hrule
  have hw_le_x : w.length ≤ x.length := by
    have : 1 * w.length ≤ bitsPerSym G.terminals.length * w.length :=
      Nat.mul_le_mul_right _ (bitsPerSym_pos _)
    omega
  have aux : ∀ d (st : ParserState), cs.length - st.cIdx = d →
      st.mode = 5 → st.n = w.length → (hq : st.q < G.nonterms.length) →
      st.curZ[st.q]? = some (vlen + 1) →
      tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some (.conj cs) →
      st.sIdx = 0 → st.cIdx ≤ cs.length → ParserStateWF G x.length st →
      match succinctProcessConj G w st.i vlen (cs.drop st.cIdx) st.nextZ with
      | none => HaltsWith G tbl x st false
      | some nextZ' =>
          RunsTo G tbl x st fun st' =>
            st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
            st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
    intro d
    induction d with
    | zero =>
        intro st hd hmode hn hq hcur ht hs0 hc_le hwf
        have hceq : st.cIdx = cs.length := by omega
        have hget : cs[st.cIdx]? = none := List.getElem?_eq_none (by omega)
        rw [show cs.drop st.cIdx = [] by rw [hceq, List.drop_length]]; simp only [succinctProcessConj]
        let st' := { st with mode := 3, q := st.q + 1, cIdx := 0, sIdx := 0 }
        have hwf' : ParserStateWF G x.length st' := by
          rcases hwf with ⟨_, a1, a2, a3, a4, _, _, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
          simp only [ParserStateWF, st']
          exact ⟨by omega, a1, a2, a3, a4, by omega, by omega, by omega, b0, b1, b2, b3, b4, b5, b6, b7⟩
        have hstp : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st', none) := by
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, List.getElem?_eq_getElem hq, hcur, ht, hget,
            contStep, applyMove, mkParserCfg, st']
        exact runsTo_step hwf hwf' hstp (runsTo_refl hwf' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | succ d ih =>
        intro st hd hmode hn hq hcur ht hs0 hc_le hwf
        have hclt : st.cIdx < cs.length := by omega
        have hget : cs[st.cIdx]? = some cs[st.cIdx] := List.getElem?_eq_getElem hclt
        rw [List.drop_eq_getElem_cons hclt]; simp only [succinctProcessConj]
        generalize hc_def : cs[st.cIdx] = c at hget ⊢
        have hc_mem : c ∈ cs := hc_def ▸ List.getElem_mem hclt
        by_cases hguard : st.i + 1 + c.right.length + vlen ≤ w.length
        · simp only [hguard, ↓reduceIte]
          have hmr := matchRight_correct hll hdec hmode hn hq hcur ht hget hguard (by omega) hwf
          simp only [hs0, Nat.add_zero, Nat.sub_zero, List.drop_zero] at hmr
          have hm_iff : matchSubword w (w.length - vlen - c.right.length) c.right = true ↔
              (w.drop (w.length - vlen - c.right.length)).take c.right.length = c.right :=
            ⟨fun h => (matchSubword_eq_true_iff.mp h).2, fun h => matchSubword_eq_true_iff.mpr ⟨by omega, h⟩⟩
          by_cases hmatch : (w.drop (w.length - vlen - c.right.length)).take c.right.length = c.right
          · simp only [hm_iff.mpr hmatch, ↓reduceIte]
            simp only [hmatch, ↓reduceIte] at hmr
            have hcnt_mem : c.nt ∈ G.nonterms := ((G.rules_wf _ hrule).2.2 c hc_mem).1
            have hqB_lt : idxOf c.nt G.nonterms < st.nextZ.length := by
              rw [hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (idxOf_spec hcnt_mem).1
            -- Shared continuation once conjunct `c` advances to `st2` with updated `nextZ`
            have hcont : ∀ (nz : List Nat) (st1 st2 : ParserState),
                ParserStateWF G x.length st1 → ParserStateWF G x.length st2 →
                (st1.mode = 5 ∧ st1.n = st.n ∧ st1.i = st.i ∧ st1.q = st.q ∧ st1.cIdx = st.cIdx ∧
                  st1.sIdx = c.right.length ∧ st1.lookIdx = st.lookIdx ∧
                  st1.curZ = st.curZ ∧ st1.nextZ = st.nextZ) →
                st2 = { st1 with cIdx := st.cIdx + 1, sIdx := 0, nextZ := nz } →
                stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st1) = (mkParserCfg G st2, none) →
                match succinctProcessConj G w st.i vlen (cs.drop (st.cIdx + 1)) nz with
                | none => HaltsWith G tbl x st1 false
                | some nextZ' => RunsTo G tbl x st1 fun st' =>
                    st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
                    st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
              rintro nz st1 st2 hwf1 hwf2 ⟨hm1, hn1, hi1, hq1, _, _, hl1, hcz1, _⟩ hst2 hstp2
              have hst2_n : st2.n = st.n := by rw [hst2]; exact hn1
              have hst2_i : st2.i = st.i := by rw [hst2]; exact hi1
              have hst2_q : st2.q = st.q := by rw [hst2]; exact hq1
              have hst2_l : st2.lookIdx = st.lookIdx := by rw [hst2]; exact hl1
              have hst2_cz : st2.curZ = st.curZ := by rw [hst2]; exact hcz1
              have hst2_c : st2.cIdx = st.cIdx + 1 := by rw [hst2]
              have hst2_nz : st2.nextZ = nz := by rw [hst2]
              have hih := ih st2 (by rw [hst2_c]; omega) (by rw [hst2]; exact hm1)
                (by rw [hst2_n, hn]) (by rw [hst2_q]; exact hq)
                (by rw [hst2_cz, hst2_q]; exact hcur)
                (by simpa only [hst2_q, hst2_l] using ht)
                (by rw [hst2]) (by rw [hst2_c]; omega) hwf2
              rw [hst2_i, hst2_c, hst2_nz] at hih
              cases hpc : succinctProcessConj G w st.i vlen (cs.drop (st.cIdx + 1)) nz with
              | none => simp only [hpc] at hih ⊢; exact haltsWith_step hwf1 hwf2 hstp2 hih
              | some nextZ' =>
                  simp only [hpc] at hih ⊢
                  refine runsTo_step hwf1 hwf2 hstp2 (runsTo_bind hih fun st' hwf' h' =>
                    runsTo_refl hwf' ?_)
                  rcases h' with ⟨a0, a1, a2, a3, a4, a5, a6⟩
                  exact ⟨a0, by omega, a2, by omega, by rw [a4, hst2_l], by rw [a5, hst2_cz], a6⟩
            cases hslot : st.nextZ[idxOf c.nt G.nonterms]? with
            | none => rw [List.getElem?_eq_getElem hqB_lt] at hslot; cases hslot
            | some sv =>
                cases sv with
                | zero =>
                    let nz := st.nextZ.set (idxOf c.nt G.nonterms) (vlen + c.right.length + 1)
                    have hstep_z : ∀ st1, ParserStateWF G x.length st1 →
                        (st1.mode = 5 ∧ st1.n = st.n ∧ st1.i = st.i ∧ st1.q = st.q ∧ st1.cIdx = st.cIdx ∧
                          st1.sIdx = c.right.length ∧ st1.lookIdx = st.lookIdx ∧
                          st1.curZ = st.curZ ∧ st1.nextZ = st.nextZ) →
                        match succinctProcessConj G w st.i vlen (cs.drop (st.cIdx + 1)) nz with
                        | none => HaltsWith G tbl x st1 false
                        | some nextZ' => RunsTo G tbl x st1 fun st' =>
                            st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
                            st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
                      rintro st1 hwf1 ⟨hm1, hn1, hi1, hq1, hc1, hs1, hl1, hcz1, hnz1⟩
                      let st2 := { st1 with cIdx := st.cIdx + 1, sIdx := 0, nextZ := nz }
                      have hwf2 : ParserStateWF G x.length st2 := by
                        rcases hwf1 with ⟨a0, a1, a2, a3, a4, a5, _, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
                        simp only [ParserStateWF, st2]
                        refine ⟨a0, a1, a2, a3, a4, a5, by omega, by omega, b0, b1, b2, b3, b4,
                          by simp only [nz, List.length_set]; rw [← hnz1]; exact b5, b6, fun v hv => ?_⟩
                        rcases mem_set_or hv with hm_old | rfl
                        · exact b7 v (hnz1 ▸ hm_old)
                        · omega
                      have hstp2 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st1) =
                          (mkParserCfg G st2, none) := by
                        rw [stepCfg_mkParserCfg hwf1]
                        have hg : (st1.sIdx == 0 && !(st1.i + 1 + c.right.length + vlen ≤ st1.n)) =
                            false := by rw [hi1, hn1, hn]; simp [hguard]
                        simp only [parserStepCore, hm1, hq1, List.getElem?_eq_getElem hq,
                          hcz1, hcur, hl1, ht, hc1, hget, hg, Bool.false_eq_true, ↓reduceIte,
                          show ¬ st1.sIdx < c.right.length by omega, hnz1, hslot, contStep,
                          applyMove, mkParserCfg, st2, nz]
                      exact hcont nz st1 st2 hwf1 hwf2
                        ⟨hm1, hn1, hi1, hq1, hc1, hs1, hl1, hcz1, hnz1⟩ rfl hstp2
                    cases hpc : succinctProcessConj G w st.i vlen (cs.drop (st.cIdx + 1)) nz with
                    | none => exact runsTo_bind_halt hmr fun st1 hwf1 hp1 => by simpa [hpc] using hstep_z st1 hwf1 hp1
                    | some nextZ' => exact runsTo_bind hmr fun st1 hwf1 hp1 => by simpa [hpc] using hstep_z st1 hwf1 hp1
                | succ old =>
                    by_cases hold : old = vlen + c.right.length
                    · have hold_b : (old == vlen + c.right.length) = true := by simp [hold]
                      simp only [hold_b, ↓reduceIte]
                      have hstep_same : ∀ st1, ParserStateWF G x.length st1 →
                          (st1.mode = 5 ∧ st1.n = st.n ∧ st1.i = st.i ∧ st1.q = st.q ∧ st1.cIdx = st.cIdx ∧
                            st1.sIdx = c.right.length ∧ st1.lookIdx = st.lookIdx ∧
                            st1.curZ = st.curZ ∧ st1.nextZ = st.nextZ) →
                          match succinctProcessConj G w st.i vlen (cs.drop (st.cIdx + 1)) st.nextZ with
                          | none => HaltsWith G tbl x st1 false
                          | some nextZ' => RunsTo G tbl x st1 fun st' =>
                              st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = st.q + 1 ∧
                              st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
                        rintro st1 hwf1 ⟨hm1, hn1, hi1, hq1, hc1, hs1, hl1, hcz1, hnz1⟩
                        let st2 := { st1 with cIdx := st.cIdx + 1, sIdx := 0, nextZ := st.nextZ }
                        have hwf2 : ParserStateWF G x.length st2 := by
                          rcases hwf1 with ⟨a0, a1, a2, a3, a4, a5, _, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
                          simp only [ParserStateWF, st2]
                          exact ⟨a0, a1, a2, a3, a4, a5, by omega, by omega, b0, b1, b2, b3, b4,
                            hnz1 ▸ b5, b6, fun v hv => b7 v (hnz1 ▸ hv)⟩
                        have hstp2 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st1) =
                            (mkParserCfg G st2, none) := by
                          rw [stepCfg_mkParserCfg hwf1]
                          have hg : (st1.sIdx == 0 && !(st1.i + 1 + c.right.length + vlen ≤ st1.n)) =
                              false := by rw [hi1, hn1, hn]; simp [hguard]
                          simp only [parserStepCore, hm1, hq1, List.getElem?_eq_getElem hq,
                            hcz1, hcur, hl1, ht, hc1, hget, hg, Bool.false_eq_true, ↓reduceIte,
                            show ¬ st1.sIdx < c.right.length by omega, hnz1, hslot, hold_b, contStep,
                            applyMove, mkParserCfg, st2]
                        exact hcont st.nextZ st1 st2 hwf1 hwf2
                          ⟨hm1, hn1, hi1, hq1, hc1, hs1, hl1, hcz1, hnz1⟩ rfl hstp2
                      cases hpc : succinctProcessConj G w st.i vlen (cs.drop (st.cIdx + 1)) st.nextZ with
                      | none =>
                          exact runsTo_bind_halt hmr fun st1 hwf1 hp1 => by
                            simpa [hpc] using hstep_same st1 hwf1 hp1
                      | some nextZ' =>
                          exact runsTo_bind hmr fun st1 hwf1 hp1 => by
                            simpa [hpc] using hstep_same st1 hwf1 hp1
                    · have hold_b : (old == vlen + c.right.length) = false := by
                        simp only [beq_eq_false_iff_ne]; exact hold
                      simp only [hold_b, Bool.false_eq_true, ↓reduceIte]
                      refine runsTo_bind_halt hmr fun st1 hwf1 hp1 => ?_
                      rcases hp1 with ⟨hm1, hn1, hi1, hq1, hc1, hs1, hl1, hcz1, hnz1⟩
                      have hg : (st1.sIdx == 0 && !(st1.i + 1 + c.right.length + vlen ≤ st1.n)) =
                          false := by rw [hi1, hn1, hn]; simp [hguard]
                      refine haltsWith_one hwf1 ?_
                      rw [stepCfg_mkParserCfg hwf1]
                      simp only [parserStepCore, hm1, hq1, List.getElem?_eq_getElem hq,
                        hcz1, hcur, hl1, ht, hc1, hget, hg, Bool.false_eq_true, ↓reduceIte,
                        show ¬ st1.sIdx < c.right.length by omega, hnz1, hslot, hold_b, haltStep, applyMove]
          · have hm_false : matchSubword w (w.length - vlen - c.right.length) c.right = false := by
              cases hmb : matchSubword w (w.length - vlen - c.right.length) c.right with
              | false => rfl
              | true => exact absurd (hm_iff.mp hmb) hmatch
            simp only [hm_false, Bool.false_eq_true, ↓reduceIte]
            simp only [hmatch, ↓reduceIte] at hmr; exact hmr
        · simp only [hguard, ↓reduceIte]
          have hg : (st.sIdx == 0 && !(st.i + 1 + c.right.length + vlen ≤ st.n)) = true := by
            rw [hs0, hn]; simp [hguard]
          refine haltsWith_one hwf ?_
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, List.getElem?_eq_getElem hq, hcur, ht, hget, hg,
            ↓reduceIte, haltStep, applyMove]
  exact aux (cs.length - st.cIdx) st rfl hmode hn hq hcur ht hs0 hc_le hwf

/-- **Sub-phase Lemma E (`PROCESS_NT`):** From `mode = 3` with `lookIdx` encoding `firstK 1 (w.drop i)`,
    simulates `succinctStepFrom G tbl w st.i st.curZ st.q st.nextZ`, reaching `q = |N|` on
    `some nextZ'` or halting `[false]` on `none`. -/
private theorem processNT_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1)
    {x : Word} {w : List Sym} (hdec : decodeWord G x = some w) {st : ParserState}
    (hmode : st.mode = 3) (hn : st.n = w.length) (hi : st.i ≤ w.length)
    (hlook : decodeLookIdx G st.lookIdx = firstK 1 (w.drop st.i))
    (hlook_a : st.i < w.length → G.terminals[st.lookIdx]? = w[st.i]?)
    (hq_le : st.q ≤ G.nonterms.length) (hwf : ParserStateWF G x.length st) :
    match succinctStepFrom G tbl w st.i st.curZ st.q st.nextZ with
    | none => HaltsWith G tbl x st false
    | some nextZ' =>
        RunsTo G tbl x st fun st' =>
          st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = G.nonterms.length ∧
          st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  have aux : ∀ d (st : ParserState), G.nonterms.length - st.q = d →
      st.mode = 3 → st.n = w.length → st.i ≤ w.length →
      decodeLookIdx G st.lookIdx = firstK 1 (w.drop st.i) →
      (st.i < w.length → G.terminals[st.lookIdx]? = w[st.i]?) →
      st.q ≤ G.nonterms.length → ParserStateWF G x.length st →
      match succinctStepFrom G tbl w st.i st.curZ st.q st.nextZ with
      | none => HaltsWith G tbl x st false
      | some nextZ' =>
          RunsTo G tbl x st fun st' =>
            st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = G.nonterms.length ∧
            st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
    intro d
    induction d with
    | zero =>
        intro st hd hmode hn hi hlook hlook_a hq_le hwf
        have hqeq : st.q = G.nonterms.length := by omega
        rw [succinctStepFrom_eq]; simp only [show ¬ st.q < G.nonterms.length by omega, ↓reduceDIte]
        exact runsTo_refl hwf ⟨hmode, rfl, rfl, hqeq, rfl, rfl, rfl⟩
    | succ d ih =>
        intro st hd hmode hn hi hlook hlook_a hq_le hwf
        have hq : st.q < G.nonterms.length := by omega
        rw [succinctStepFrom_eq]; simp only [hq, ↓reduceDIte]
        -- Shared continuation after completing slot `q` with next-vector `mid`
        have hcont_q : ∀ (mid : List Nat),
            RunsTo G tbl x st (fun st2 =>
              st2.mode = 3 ∧ st2.n = st.n ∧ st2.i = st.i ∧ st2.q = st.q + 1 ∧
              st2.lookIdx = st.lookIdx ∧ st2.curZ = st.curZ ∧ st2.nextZ = mid) →
            match succinctStepFrom G tbl w st.i st.curZ (st.q + 1) mid with
            | none => HaltsWith G tbl x st false
            | some nextZ' => RunsTo G tbl x st fun st' =>
                st'.mode = 3 ∧ st'.n = st.n ∧ st'.i = st.i ∧ st'.q = G.nonterms.length ∧
                st'.lookIdx = st.lookIdx ∧ st'.curZ = st.curZ ∧ st'.nextZ = nextZ' := by
          intro mid hto2
          cases hrec : succinctStepFrom G tbl w st.i st.curZ (st.q + 1) mid with
          | none =>
              refine runsTo_bind_halt hto2 fun st2 hwf2 hp2 => ?_
              rcases hp2 with ⟨hm2, hn2, hi2, hq2, hl2, hcz2, hnz2⟩
              have hih := ih st2 (by omega) hm2 (by omega) (by omega)
                (by rw [hl2, hi2]; exact hlook) (by rw [hl2, hi2]; exact hlook_a) (by omega) hwf2
              simpa [hi2, hcz2, hq2, hnz2, hrec] using hih
          | some nextZ' =>
              refine runsTo_bind hto2 fun st2 hwf2 hp2 => ?_
              rcases hp2 with ⟨hm2, hn2, hi2, hq2, hl2, hcz2, hnz2⟩
              have hih := ih st2 (by omega) hm2 (by omega) (by omega)
                (by rw [hl2, hi2]; exact hlook) (by rw [hl2, hi2]; exact hlook_a) (by omega) hwf2
              rw [hi2, hcz2, hq2, hnz2, hrec] at hih
              refine runsTo_bind hih fun st' hwf' h' => runsTo_refl hwf' ?_
              rcases h' with ⟨a0, a1, a2, a3, a4, a5, a6⟩
              exact ⟨a0, by omega, by omega, a3, by rw [a4, hl2], a5, a6⟩
        have hskip_wf : ParserStateWF G x.length { st with q := st.q + 1 } := by
          rcases hwf with ⟨a0, a1, a2, a3, a4, _, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
          simp only [ParserStateWF]
          exact ⟨a0, a1, a2, a3, a4, by omega, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7⟩
        cases hcur : st.curZ[st.q]? with
        | none =>
            refine hcont_q st.nextZ (runsTo_step hwf hskip_wf ?_
              (runsTo_refl hskip_wf ⟨hmode, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            rw [stepCfg_mkParserCfg hwf]
            simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, contStep, applyMove, mkParserCfg]
        | some sv =>
            cases sv with
            | zero =>
                refine hcont_q st.nextZ (runsTo_step hwf hskip_wf ?_
                  (runsTo_refl hskip_wf ⟨hmode, rfl, rfl, rfl, rfl, rfl, rfl⟩))
                rw [stepCfg_mkParserCfg hwf]
                simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, contStep, applyMove, mkParserCfg]
            | succ vlen =>
                cases ht : tbl G.nonterms[st.q] (firstK 1 (w.drop st.i)) with
                | none =>
                    have ht' : tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = none := by
                      rw [hlook]; exact ht
                    refine haltsWith_one hwf ?_
                    rw [stepCfg_mkParserCfg hwf]
                    simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, ht', haltStep, applyMove]
                | some rhs =>
                    have ht' : tbl G.nonterms[st.q] (decodeLookIdx G st.lookIdx) = some rhs := by
                      rw [hlook]; exact ht
                    cases rhs with
                    | term y =>
                        by_cases hlen_eq : st.i + y.length + vlen = w.length
                        · have hlen_b : (st.i + y.length + vlen == st.n) = true := by rw [hn]; simp [hlen_eq]
                          let st1 := { st with mode := 4, sIdx := 0 }
                          have hwf1 : ParserStateWF G x.length st1 := by
                            rcases hwf with ⟨_, a1, a2, a3, a4, a5, a6, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
                            simp only [ParserStateWF, st1]
                            exact ⟨by omega, a1, a2, a3, a4, a5, a6, by omega,
                              b0, b1, b2, b3, b4, b5, b6, b7⟩
                          have hstp1 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) =
                              (mkParserCfg G st1, none) := by
                            rw [stepCfg_mkParserCfg hwf]
                            simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, ht', hlen_b,
                              ↓reduceIte, contStep, applyMove, mkParserCfg, st1]
                          have hmt := matchTerm_correct hll hdec (st := st1) rfl hn hq ht'
                            (by dsimp only [st1]; omega) (Nat.zero_le _) hwf1
                          simp only [st1, Nat.add_zero, Nat.sub_zero, List.drop_zero] at hmt
                          by_cases hmy : (w.drop st.i).take y.length = y
                          · have hchk : (st.i + y.length + vlen == w.length &&
                                matchSubword w st.i y) = true := by
                              rw [Bool.and_eq_true, beq_iff_eq, matchSubword_eq_true_iff]
                              exact ⟨hlen_eq, by omega, hmy⟩
                            simp only [hchk, ↓reduceIte]
                            simp only [hmy, ↓reduceIte] at hmt
                            exact hcont_q st.nextZ (runsTo_step hwf hwf1 hstp1 hmt)
                          · have hchk : (st.i + y.length + vlen == w.length &&
                                matchSubword w st.i y) = false := by
                              cases hm : matchSubword w st.i y with
                              | false => simp
                              | true => exact absurd (matchSubword_eq_true_iff.mp hm).2 hmy
                            simp only [hchk, Bool.false_eq_true, ↓reduceIte]
                            simp only [hmy, ↓reduceIte] at hmt
                            exact haltsWith_step hwf hwf1 hstp1 hmt
                        · have hlen_b : (st.i + y.length + vlen == st.n) = false := by
                            rw [hn]; simp only [beq_eq_false_iff_ne]; exact hlen_eq
                          have hchk : (st.i + y.length + vlen == w.length &&
                              matchSubword w st.i y) = false := by
                            have : (st.i + y.length + vlen == w.length) = false := by
                              simp only [beq_eq_false_iff_ne]; exact hlen_eq
                            simp [this]
                          simp only [hchk, Bool.false_eq_true, ↓reduceIte]
                          refine haltsWith_one hwf ?_
                          rw [stepCfg_mkParserCfg hwf]
                          simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, ht', hlen_b,
                            Bool.false_eq_true, ↓reduceIte, haltStep, applyMove]
                    | conj cs =>
                        by_cases hilt : st.i < w.length
                        · have hwi : w[st.i]? = some w[st.i] := List.getElem?_eq_getElem hilt
                          have hga : G.terminals[st.lookIdx]? = some w[st.i] := by rw [hlook_a hilt, hwi]
                          simp only [hwi]
                          by_cases hall_a : cs.all (fun c => c.left == [w[st.i]]) = true
                          · simp only [hall_a, ↓reduceIte]
                            let st1 := { st with mode := 5, cIdx := 0, sIdx := 0 }
                            have hwf1 : ParserStateWF G x.length st1 := by
                              rcases hwf with ⟨_, a1, a2, a3, a4, a5, _, _, b0, b1, b2, b3, b4, b5, b6, b7⟩
                              simp only [ParserStateWF, st1]
                              exact ⟨by omega, a1, a2, a3, a4, a5, by omega, by omega,
                                b0, b1, b2, b3, b4, b5, b6, b7⟩
                            have hstp1 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) =
                                (mkParserCfg G st1, none) := by
                              rw [stepCfg_mkParserCfg hwf]
                              simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, ht', hn, hilt,
                                ↓reduceIte, hga, hall_a, contStep, applyMove, mkParserCfg, st1]
                            have hmc := matchConj_correct hll hdec (st := st1) rfl hn hq hcur ht'
                              rfl (Nat.zero_le _) hwf1
                            simp only [st1, List.drop_zero] at hmc
                            cases hpc : succinctProcessConj G w st.i vlen cs st.nextZ with
                            | none =>
                                simp only [hpc] at hmc ⊢
                                exact haltsWith_step hwf hwf1 hstp1 hmc
                            | some mid =>
                                simp only [hpc] at hmc ⊢
                                exact hcont_q mid (runsTo_step hwf hwf1 hstp1 hmc)
                          · have hall_f : cs.all (fun c => c.left == [w[st.i]]) = false := by
                              cases hb : cs.all (fun c => c.left == [w[st.i]]) with
                              | false => rfl
                              | true => exact absurd hb hall_a
                            simp only [hall_f, Bool.false_eq_true, ↓reduceIte]
                            refine haltsWith_one hwf ?_
                            rw [stepCfg_mkParserCfg hwf]
                            simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, ht', hn, hilt,
                              ↓reduceIte, hga, hall_f, Bool.false_eq_true, haltStep, applyMove]
                        · rw [List.getElem?_eq_none (by omega)]
                          refine haltsWith_one hwf ?_
                          rw [stepCfg_mkParserCfg hwf]
                          simp only [parserStepCore, hmode, hq, ↓reduceDIte, hcur, ht', hn, hilt,
                            ↓reduceIte, haltStep, applyMove]
  exact aux (G.nonterms.length - st.q) st rfl hmode hn hi hlook hlook_a hq_le hwf

/-- **Sub-phase Lemma F (`MAIN_LOOP`):** From `mode = 2` (`START_STEP`) with `st.n = w.length` and
    `st.i ≤ w.length`, `ll1LogSpaceParser` halts emitting `[succinctRunFrom G tbl w st.i st.curZ]`
    while maintaining workspace `< 2 ^ workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length`. -/
private theorem mainLoop_correct {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1)
    {x : Word} {w : List Sym} (hdec : decodeWord G x = some w) {st : ParserState}
    (hmode : st.mode = 2) (hn : st.n = w.length) (hi : st.i ≤ w.length)
    (hwf : ParserStateWF G x.length st) :
    HaltsWith G tbl x st (succinctRunFrom G tbl w st.i st.curZ) := by
  rcases parserConstMax_ge G with ⟨hK16, hK2B, hKσ, hKM, hKc, hKs⟩
  rcases decodeWord_eq_some_props hdec with ⟨hxlen, hwm, _⟩
  have hw_le_x : w.length ≤ x.length := by
    have : 1 * w.length ≤ bitsPerSym G.terminals.length * w.length :=
      Nat.mul_le_mul_right _ (bitsPerSym_pos _)
    omega
  have hempty_len : (emptySlotVec G.nonterms.length).length = G.nonterms.length := by
    simp [emptySlotVec]
  have hempty_b : ∀ v ∈ emptySlotVec G.nonterms.length, v ≤ x.length + 1 := by
    intro v hv; simp [emptySlotVec] at hv; omega
  have aux : ∀ d (st : ParserState), w.length - st.i = d →
      st.mode = 2 → st.n = w.length → st.i ≤ w.length → ParserStateWF G x.length st →
      HaltsWith G tbl x st (succinctRunFrom G tbl w st.i st.curZ) := by
    intro d
    induction d with
    | zero =>
        intro st hd hmode hn hi hwf
        have hieq : st.i = w.length := by omega
        have hnlt : ¬ st.i < st.n := by omega
        rw [succinctRunFrom_eq]; simp only [hi, ↓reduceDIte, succinctStep]
        let st1 := { st with
          mode := 3, lookIdx := G.terminals.length, q := 0,
          nextZ := emptySlotVec G.nonterms.length }
        have hwf1 : ParserStateWF G x.length st1 := by
          rcases hwf with ⟨_, a1, a2, a3, _, _, a6, a7, b0, b1, b2, b3, b4, _, b6, _⟩
          simp only [ParserStateWF, st1]
          exact ⟨by omega, a1, a2, a3, by omega, by omega, a6, a7, b0, b1, b2, b3, b4,
            hempty_len, b6, hempty_b⟩
        have hstp1 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st1, none) := by
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, hnlt, ↓reduceIte, contStep, applyMove, mkParserCfg, st1]
        have hlook1 : decodeLookIdx G G.terminals.length = firstK 1 (w.drop st.i) := by
          rw [hieq, List.drop_length, firstK, List.take_nil, decodeLookIdx,
            List.getElem?_eq_none (Nat.le_refl _)]
        have hpnt := processNT_correct hll hdec (st := st1) rfl hn hi hlook1
          (fun h => by dsimp only [st1] at h; omega) (Nat.zero_le _) hwf1
        simp only [st1] at hpnt
        cases hstep : succinctStepFrom G tbl w st.i st.curZ 0 (emptySlotVec G.nonterms.length) with
        | none =>
            simp only [hstep] at hpnt ⊢
            exact haltsWith_step hwf hwf1 hstp1 hpnt
        | some nextZ' =>
            simp only [hstep] at hpnt ⊢
            rw [succinctRunFrom_eq]; simp only [show ¬ st.i + 1 ≤ w.length by omega, ↓reduceDIte]
            refine haltsWith_step hwf hwf1 hstp1 (runsTo_bind_halt hpnt fun st2 hwf2 hp2 => ?_)
            rcases hp2 with ⟨hm2, hn2, hi2, hq2, _, _, hnz2⟩
            refine haltsWith_one hwf2 ?_
            rw [stepCfg_mkParserCfg hwf2]
            have hieqn : (st2.i == st2.n) = true := by rw [hi2, hn2, hn, hieq]; simp
            simp only [parserStepCore, hm2, show ¬ st2.q < G.nonterms.length by omega, ↓reduceDIte,
              hieqn, ↓reduceIte, hnz2]
            cases (nextZ' == emptySlotVec G.nonterms.length) <;> simp [haltStep, applyMove]
    | succ d ih =>
        intro st hd hmode hn hi hwf
        have hilt : st.i < w.length := by omega
        rw [succinctRunFrom_eq]; simp only [hi, ↓reduceDIte, succinctStep]
        let st1 := { st with mode := 1, retMode := 6, symIdx := st.i, bitIdx := 0, symAcc := 0 }
        have hwf1 : ParserStateWF G x.length st1 := by
          rcases hwf with ⟨_, _, _, _, a4, a5, a6, a7, b0, b1, b2, _, b4, b5, b6, b7⟩
          simp only [ParserStateWF, st1]
          exact ⟨by omega, by omega, by omega, by omega, a4, a5, a6, a7, b0, b1, b2, by omega,
            b4, b5, b6, b7⟩
        have hstp1 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st) = (mkParserCfg G st1, none) := by
          rw [stepCfg_mkParserCfg hwf]
          simp only [parserStepCore, hmode, show st.i < st.n by omega, ↓reduceIte, contStep,
            applyMove, mkParserCfg, st1]
        rcases seekRead_correct (tbl := tbl) hdec (st := st1) rfl rfl rfl hilt hn hwf1 with
          ⟨T_sr, head1, _, hwf2, hrun2, hsp2⟩
        let st2 := { st1 with
          mode := 6, bitIdx := 0, symAcc := idxOf w[st.i] G.terminals, headPos := head1 }
        let st3 := { st with
          mode := 3, retMode := 6, bitIdx := 0, symAcc := 0,
          lookIdx := idxOf w[st.i] G.terminals, q := 0, symIdx := st.i,
          headPos := head1, nextZ := emptySlotVec G.nonterms.length }
        have hwf3 : ParserStateWF G x.length st3 := by
          rcases hwf2 with ⟨_, a1, a2, a3, _, _, a6, a7, b0, b1, b2, b3, b4, _, b6, _⟩
          simp only [ParserStateWF, st1, st3] at a1 a2 a3 a6 a7 b0 b1 b2 b3 b4 b6 ⊢
          exact ⟨by omega, a1, a2, by omega, a3, by omega, a6, a7, b0, b1, b2, b3, b4,
            hempty_len, b6, hempty_b⟩
        have hstp3 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st2) = (mkParserCfg G st3, none) := by
          rw [stepCfg_mkParserCfg hwf2]
          simp only [parserStepCore, contStep, applyMove, mkParserCfg, st1, st3]
        have hto3 : RunsTo G tbl x st (· = st3) :=
          runsTo_step hwf hwf1 hstp1 (runsTo_bind ⟨T_sr, st2, hwf2, rfl, hrun2, hsp2⟩
            fun _ _ h => by subst h; exact runsTo_step hwf2 hwf3 hstp3 (runsTo_refl hwf3 rfl))
        have hga : G.terminals[idxOf w[st.i] G.terminals]? = some w[st.i] :=
          (idxOf_spec (hwm _ (List.getElem_mem hilt))).2
        have hlook3 : decodeLookIdx G (idxOf w[st.i] G.terminals) = firstK 1 (w.drop st.i) := by
          rw [decodeLookIdx, hga, firstK, List.drop_eq_getElem_cons hilt]; rfl
        have hlook_a3 : st.i < w.length → G.terminals[idxOf w[st.i] G.terminals]? = w[st.i]? := by
          intro _; rw [hga, List.getElem?_eq_getElem hilt]
        have hpnt := processNT_correct hll hdec (st := st3) rfl hn hi hlook3 hlook_a3
          (Nat.zero_le _) hwf3
        simp only [st3] at hpnt
        cases hstep : succinctStepFrom G tbl w st.i st.curZ 0 (emptySlotVec G.nonterms.length) with
        | none =>
            simp only [hstep] at hpnt ⊢
            exact runsTo_bind_halt hto3 fun _ _ h => by subst h; exact hpnt
        | some nextZ' =>
            simp only [hstep] at hpnt ⊢
            refine runsTo_bind_halt hto3 fun _ _ h => by
              subst h
              refine runsTo_bind_halt hpnt fun st4 hwf4 hp4 => ?_
              rcases hp4 with ⟨hm4, hn4, hi4, hq4, _, _, hnz4⟩
              let st5 := { st4 with
                mode := 2, i := st.i + 1, curZ := nextZ',
                nextZ := emptySlotVec G.nonterms.length, q := 0 }
              have hwf5 : ParserStateWF G x.length st5 := by
                rcases hwf4 with ⟨_, a1, a2, a3, a4, _, a6, a7, b0, b1, _, b3, _, b5, _, b7⟩
                simp only [ParserStateWF, st5]
                exact ⟨by omega, a1, a2, a3, a4, by omega, a6, a7, b0, b1, by omega, b3,
                  hnz4 ▸ b5, hempty_len, fun v hv => b7 v (hnz4 ▸ hv), hempty_b⟩
              have hstp5 : stepCfg (ll1LogSpaceParser G tbl) x (mkParserCfg G st4) =
                  (mkParserCfg G st5, none) := by
                rw [stepCfg_mkParserCfg hwf4]
                have hne : (st4.i == st4.n) = false := by simp only [beq_eq_false_iff_ne]; omega
                simp only [parserStepCore, hm4, show ¬ st4.q < G.nonterms.length by omega,
                  ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte, contStep, applyMove,
                  mkParserCfg, st5]
                rw [hi4, hnz4]
              exact haltsWith_step hwf4 hwf5 hstp5
                (ih st5 (by simp [st5]; omega) rfl (by simp [st5, hn4, hn])
                  (by simp [st5]; omega) hwf5)
  exact aux (w.length - st.i) st rfl hmode hn hi hwf

/-- **Concrete `LogSpaceComputes` Certificate for Aligned `LL(1)` Grammars:**
    `ll1LogSpaceParser G tbl` computes `[encodedLangAligned G tbl x]` within explicit
    logarithmic workspace `(4 + 2 * |N|) * log2(|x| + 2) + parserSpaceD G`. -/
theorem olkhovsky21_aligned_ll1_logspace_computes {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1) :
    LogSpaceComputes (ll1LogSpaceParser G tbl) (parserSpaceC G) (parserSpaceD G)
      (fun x => [encodedLangAligned G tbl x]) := by
  intro x
  have hsc := scanValidate_correct (G := G) (tbl := tbl) x
  simp only [encodedLangAligned]
  cases hd : decodeWord G x with
  | none =>
      simp only [hd] at hsc ⊢
      rcases hsc with ⟨T, hh, ho, hsp⟩
      exact ⟨runSteps_all_sp_of_halted hh hsp, T, hh, ho⟩
  | some w =>
      simp only [hd] at hsc ⊢
      rcases hsc with ⟨T1, hwf1, hrun1, hsp1⟩
      rcases mainLoop_correct hll hd rfl rfl (Nat.zero_le _) hwf1 with ⟨T2, hh2, ho2, hsp2⟩
      rcases runSteps_chain_halt hrun1 hsp1 hh2 ho2 hsp2 with ⟨hh, ho, hsp⟩
      exact ⟨runSteps_all_sp_of_halted hh hsp, T1 + T2, hh, by simpa [succinctParserAccepts] using ho⟩

/-- **Logarithmic-Space Membership for Aligned `LL(1)` Linear Conjunctive Languages:**
    Every aligned `LL(1)` linear conjunctive grammar's binary-encoded language lies in
    `Hart78.InLogSpace`. -/
theorem olkhovsky21_aligned_ll1_in_logspace {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1) :
    InLogSpace (encodedLangAligned G tbl) :=
  ⟨ll1LogSpaceParser G tbl, parserSpaceC G, parserSpaceD G,
    olkhovsky21_aligned_ll1_logspace_computes hll⟩

/-- **Automatic Polynomial-Time Bound for the Two-Way Log-Space Machine:**
    Directly from `Hart78.logSpaceComputes_poly_time_and_length`, `ll1LogSpaceParser G tbl`
    halts on every binary input `x` within `N ≤ 2^(parserSpaceD G) * (|x| + 2)^(parserSpaceC G + 1)`
    steps (reflecting the two-way read-only input-tape cost). -/
theorem olkhovsky21_aligned_ll1_poly_time {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1) (x : Word) :
    let W := workSpaceLimit (parserSpaceC G) (parserSpaceD G) x.length
    let N := 2 ^ W * (x.length + 2)
    (runSteps (ll1LogSpaceParser G tbl) x N (initCfg (ll1LogSpaceParser G tbl))).1.halted = true ∧
    (runSteps (ll1LogSpaceParser G tbl) x N (initCfg (ll1LogSpaceParser G tbl))).2 =
      [encodedLangAligned G tbl x] ∧
    N ≤ 2 ^ parserSpaceD G * (x.length + 2) ^ (parserSpaceC G + 1) := by
  have h := logSpaceComputes_poly_time_and_length (olkhovsky21_aligned_ll1_logspace_computes hll) x
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Theorem 2 (`LL(k)` Linear Conjunctive Languages in `L = DSPACE(O(log n))`):**
    For every `k : Nat` and every `LL(k)` linear conjunctive grammar `(G, tbl)` (including `k = 0`),
    its fixed-width binary-encoded language lies in `Hart78.InLogSpace`: there exists a decidable
    binary language `L` with `InLogSpace L` such that `L x = true ↔ ∃ w, decodeWord G x = some w ∧
    InLang G w` (and in particular `L (encodeString G w) = true ↔ InLang G w` for all `w ∈ Σ*`). -/
theorem olkhovsky21_llk_in_logspace {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hll : IsLLk G tbl k) :
    ∃ L : Word → Bool,
      InLogSpace L ∧
      (∀ x : Word, L x = true ↔ ∃ w : List Sym, decodeWord G x = some w ∧ InLang G w) ∧
      (∀ w : List Sym, (∀ a ∈ w, a ∈ G.terminals) → (L (encodeString G w) = true ↔ InLang G w)) := by
  rcases olkhovsky21_llk_to_aligned_ll1 G tbl k hll with
    ⟨N', instN', G', tbl', hterm', ⟨hal', hll'⟩, hlang'⟩
  letI := instN'
  refine ⟨encodedLangAligned G' tbl', olkhovsky21_aligned_ll1_in_logspace hll', ?_, ?_⟩
  · intro x
    rw [encodedLangAligned_eq_true_iff hal' hll', decodeWord_eq_of_terminals hterm']
    constructor
    · rintro ⟨w, hdw, hm⟩; exact ⟨w, hdw, (hlang' w).mp hm⟩
    · rintro ⟨w, hdw, hm⟩; exact ⟨w, hdw, (hlang' w).mpr hm⟩
  · intro w hwm
    rw [encodedLangAligned_eq_true_iff hal' hll', decodeWord_eq_of_terminals hterm',
      decodeWord_encodeString hwm]
    simp only [Option.some.injEq, exists_eq_left']
    exact hlang' w

/-! ## Section 4: Standalone Verified `O(n)` Deterministic RAM-Model Step Recurrence -/

/-- Unit-cost RAM-model step count for processing conjunct list `cs` at one position `i`:
    checks Guard 2, compares all `|c.right|` suffix symbols by random access, and updates `nextZ`. -/
def succinctConjCost {Sym N : Type} (cs : List (Conjunct Sym N)) : Nat :=
  cs.foldl (fun acc c => acc + (1 + c.right.length)) 0

/-- Unit-cost RAM-model step count for processing slots `q .. |N| - 1` of `curZ` at position `i`. -/
def succinctStepFromCost {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat)
    (curZ : List Nat) (q : Nat) : Nat :=
  if hq : q < G.nonterms.length then
    let selfCost :=
      match curZ[q]? with
      | some (_ + 1) =>
          match tbl G.nonterms[q] (firstK 1 (w.drop i)) with
          | none => 1
          | some (.term y) => 1 + y.length
          | some (.conj cs) => 1 + succinctConjCost cs
      | _ => 1
    selfCost + succinctStepFromCost G tbl w i curZ (q + 1)
  else 0
termination_by G.nonterms.length - q

/-- Unit-cost RAM-model step count for one position step `i → i + 1`. -/
def succinctStepCost {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) (i : Nat)
    (curZ : List Nat) : Nat :=
  1 + succinctStepFromCost G tbl w i curZ 0

/-- Total unit-cost RAM-model step count accumulated by `succinctRunFrom G tbl w i curZ`. -/
def succinctRunFromCost {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym)
    (i : Nat) (curZ : List Nat) : Nat :=
  if _hi : i ≤ w.length then
    let c := succinctStepCost G tbl w i curZ
    match succinctStep G tbl w i curZ with
    | none => c
    | some nextZ => c + succinctRunFromCost G tbl w (i + 1) nextZ
  else 0
termination_by w.length + 1 - i

/-- Total unit-cost RAM-model step count of the guarded succinct `(Z', i)` parser on input `w`. -/
def succinctTotalCost {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (w : List Sym) : Nat :=
  succinctRunFromCost G tbl w 0 (initSlotVec G)

/-- Grammar-dependent constant per-position RAM step bound
    `1 + |N| * (1 + maxRuleStrLen G + maxRuleConjCount G * (1 + maxRuleStrLen G))`. -/
def succinctStepBound {Sym N : Type} (G : LCGGrammar Sym N) : Nat :=
  1 + G.nonterms.length * (1 + maxRuleStrLen G + maxRuleConjCount G * (1 + maxRuleStrLen G))

/-- **Standalone `O(n)` Deterministic RAM-Model Linear-Time Bound (`Theorem 2`, RAM model):**
    Under unit-cost random access to `w` and `tbl` (distinct from the two-way read-only input
    tape model of `Hart78.LogSpaceMachine`), the guarded succinct `(Z', i)` parser executes at
    most `succinctStepBound G * (w.length + 1)` elementary operations on every input `w` —
    valid or invalid — because Guard 3 caps the active set size at `|N|` uniformly on all inputs. -/
theorem olkhovsky21_succinct_parser_linear_time {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (hll : IsLLk G tbl 1) (w : List Sym) :
    succinctTotalCost G tbl w ≤ succinctStepBound G * (w.length + 1) := by
  let perNT := 1 + maxRuleStrLen G + maxRuleConjCount G * (1 + maxRuleStrLen G)
  have hconj_le : ∀ (cs : List (Conjunct Sym N)) (init : Nat),
      (∀ c ∈ cs, c.right.length ≤ maxRuleStrLen G) →
      cs.foldl (fun acc c => acc + (1 + c.right.length)) init ≤
        init + cs.length * (1 + maxRuleStrLen G) := by
    intro cs
    induction cs with
    | nil => intro init _; simp
    | cons c rest ih =>
        intro init hb
        simp only [List.foldl_cons, List.length_cons]
        have hc := hb c (List.mem_cons_self ..)
        have hrec := ih (init + (1 + c.right.length)) fun c' hc' =>
          hb c' (List.mem_cons_of_mem c hc')
        rw [Nat.succ_mul]; omega
  have hstepFrom_le : ∀ d q i curZ, G.nonterms.length - q = d →
      succinctStepFromCost G tbl w i curZ q ≤ d * perNT := by
    intro d
    induction d with
    | zero => intro q i curZ hd; rw [succinctStepFromCost]; simp [show ¬ q < G.nonterms.length by omega]
    | succ d ih =>
        intro q i curZ hd
        have hq : q < G.nonterms.length := by omega
        rw [succinctStepFromCost]; simp only [hq, ↓reduceDIte]
        have hrec := ih (q + 1) i curZ (by omega)
        have hself : (match curZ[q]? with
            | some (_ + 1) =>
                match tbl G.nonterms[q] (firstK 1 (w.drop i)) with
                | none => 1 | some (.term y) => 1 + y.length | some (.conj cs) => 1 + succinctConjCost cs
            | _ => 1) ≤ perNT := by
          cases curZ[q]? with
          | none => dsimp [perNT]; omega
          | some sv =>
              cases sv with
              | zero => dsimp [perNT]; omega
              | succ _ =>
                  cases ht : tbl G.nonterms[q] (firstK 1 (w.drop i)) with
                  | none => dsimp [perNT]; omega
                  | some rhs =>
                      have hrule := hll.table_sound _ _ _ ht
                      cases rhs with
                      | term y =>
                          exact Nat.le_trans (Nat.add_le_add_left (term_length_le_maxRuleStrLen hrule) 1)
                            (Nat.le_add_right _ _)
                      | conj cs =>
                          have hcc := hconj_le cs 0 fun c hc => conj_right_length_le_maxRuleStrLen hrule hc
                          have hmul := Nat.mul_le_mul_right (1 + maxRuleStrLen G)
                            (conj_length_le_maxRuleConjCount hrule)
                          have hcc' : succinctConjCost cs ≤ maxRuleConjCount G * (1 + maxRuleStrLen G) :=
                            Nat.le_trans (by simpa [succinctConjCost] using hcc) hmul
                          change 1 + succinctConjCost cs ≤ perNT; dsimp only [perNT]; omega
        rw [Nat.succ_mul]; omega
  have hstep_le : ∀ i curZ, succinctStepCost G tbl w i curZ ≤ succinctStepBound G := fun i curZ => by
    have h := hstepFrom_le G.nonterms.length 0 i curZ (by omega)
    dsimp [succinctStepCost, succinctStepBound, perNT] at h ⊢; omega
  have hrun_le : ∀ d i curZ, w.length + 1 - i = d →
      succinctRunFromCost G tbl w i curZ ≤ succinctStepBound G * d := by
    intro d; induction d with
    | zero => intro i curZ hd; rw [succinctRunFromCost]; simp [show ¬ i ≤ w.length by omega]
    | succ d ih =>
        intro i curZ hd; rw [succinctRunFromCost]; simp only [show i ≤ w.length by omega, ↓reduceDIte]
        have hs := hstep_le i curZ
        cases succinctStep G tbl w i curZ with
        | none => dsimp only; rw [Nat.mul_succ]; omega
        | some nextZ => have hrec := ih (i + 1) nextZ (by omega); dsimp only; rw [Nat.mul_succ]; omega
  simpa [succinctTotalCost] using hrun_le (w.length + 1) 0 (initSlotVec G) (by omega)

/-- Unguarded set-based succinct step (storing `List (N × Nat)` without Guard 3 slot deduplication),
    provided so negative-control witnesses can exhibit `|Z'| > |N|` on non-members when Guard 3
    is omitted. -/
def unguardedSuccinctStep {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (tbl : LLTable Sym N) (w : List Sym) (i : Nat) (Z' : List (N × Nat)) :
    Option (List (N × Nat)) :=
  let rec go : List (N × Nat) → Option (List (N × Nat))
    | [] => some []
    | (A, vlen) :: rest =>
        match tbl A (firstK 1 (w.drop i)) with
        | none => none
        | some (.term y) =>
            if i + y.length + vlen == w.length && matchSubword w i y then go rest else none
        | some (.conj cs) =>
            match w[i]? with
            | none => none
            | some a =>
                if cs.all (fun c => c.left == [a]) &&
                   cs.all (fun c => decide (i + 1 + c.right.length + vlen ≤ w.length) &&
                     matchSubword w (w.length - vlen - c.right.length) c.right) then
                  (go rest).map (fun rs => cs.map (fun c => (c.nt, vlen + c.right.length)) ++ rs)
                else none
  (go Z').map dedupList

end PNP.OlkhovskyO21LogSpaceParserTheorem
