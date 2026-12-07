/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV08HonestReductionsAndNPCompletenessCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hitchcock–Pavan–Vinodchandran (2008): Unconditional `EXP` Partial Bi-Immunity, Sharpness, and Witnesses

This module constructs an explicit exponential-time language `expBiImmuneLang ∈ InEXP` that is
almost-everywhere `(2 * n + 1)`-partially `P`-bi-immune, proving the unconditional existence and
sharpness results accompanying John M. Hitchcock, Aduri Pavan, and N. V. Vinodchandran,
*"Partial Bi-immunity, Scaled Dimension, and NP-Completeness"*, *Theory of Computing Systems*
**42**(1):131–142 (2008), `doi:10.1007/s00224-007-9000-2` (conference version in *19th IEEE
CCC '04*, pp. 136–143, `doi:10.1109/ccc.2004.1313842`).

## Main Components

1. **Abstract greedy unfixed-witness matching engine (Section 1).**
   Defines witness tables `Table := List (Word × Bool)`, lookup `tableLookup`, greedy unfixed
   selection `greedyPickStep`/`greedyAssign`, and proves `hpv08_greedy_exact_threshold`: any
   collection of `m` duplicate-free sets each of cardinality at least `m` can be simultaneously
   hit on distinct witnesses with prescribed negated polarities.
2. **Unconditional `(2 * n + 1)`-partial `P`-bi-immunity in `InEXP` (Section 2).**
   Constructs `expBiImmuneTable`, `expBiImmuneLang`, and the concrete exponential-time `Prog`
   implementation `expBiImmuneProg` (built from `tableLookupProg`, `scanReqProg`, `foldNat`, and
   `univSim` with hard `2 ^ n` simulation cap), proving:
   - `expBiImmuneLang_ae_partial_bi_immune`: `IsAEPartialPBiImmune (fun n => 2 * n + 1) expBiImmuneLang`,
   - `expBiImmuneLang_inEXP`: `InEXP expBiImmuneLang`,
   - `hpv08_exists_linear_ae_partial_bi_immune_in_exp`: flagship unconditional existence theorem,
   - corollaries establishing polynomial (`n ^ d`, `d ≥ 2`) and subexponential (`2 ^ intRoot k n`)
     partial `P`-bi-immunity, `InP ≠ InEXP`, `¬ PIsomorphic expBiImmuneLang cnfSatLang`, and
     non-hardness under `1-1` `P`-invertible reductions.
3. **Sharpness theorems and kernel-checked `decide` witnesses (Section 3).**
   Contrasts the `m`-element threshold with universal `f = 1` impossibility and verifies three
   concrete finite witnesses by `decide`:
   - `witness_greedy_four_sets_of_five` (`m = 2`, four size-`5` sets in `{0, 1}^3`),
   - `witness_singleton_collision_impossible` (`S₁ = S₂ = {000}` opposing polarities),
   - `witness_cnf_unsat_core_dense` (`n = 3`, exact counts of malformed and valid-CNF `UNSAT` cores
     rejected by `cnfSatLang`, plus `n = 5` core cardinalities `16` and `4`).
-/

set_option autoImplicit false

namespace PNP.HPV08

/-! ## Section 1: Abstract Greedy Unfixed-Witness Matching Engine -/

/-- Finite witness table associating fixed strings with prescribed Boolean labels. -/
abbrev Table : Type := List (Word × Bool)

/-- First-match lookup in a witness table. -/
def tableLookup : Table → Word → Option Bool
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else tableLookup rest x

/-- Keys currently fixed in a witness table. -/
def tableKeys (tbl : Table) : List Word := tbl.map Prod.fst

/-- `tableLookup tbl x` is `some _` iff `x ∈ tableKeys tbl`. -/
theorem tableLookup_isSome_iff_mem_keys (tbl : Table) (x : Word) :
    (tableLookup tbl x).isSome ↔ x ∈ tableKeys tbl := by
  induction tbl with
  | nil => simp [tableLookup, tableKeys]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      by_cases hkx : k = x
      · subst hkx; simp [tableLookup, tableKeys]
      · have hbeq : (k == x) = false := beq_false_of_ne hkx
        simp only [tableLookup, hbeq, Bool.false_eq_true, ↓reduceIte, tableKeys, List.map_cons,
          List.mem_cons]
        constructor
        · intro h; exact Or.inr (ih.mp h)
        · rintro (rfl | hm)
          · exact absurd rfl hkx
          · exact ih.mpr hm

/-- `tableLookup tbl x = none` iff `x ∉ tableKeys tbl`. -/
theorem tableLookup_eq_none_iff (tbl : Table) (x : Word) :
    tableLookup tbl x = none ↔ x ∉ tableKeys tbl := by
  rw [← Option.not_isSome_iff_eq_none, tableLookup_isSome_iff_mem_keys]

/-- Prepending a fresh key `y` (`tableLookup tbl y = none`) never alters existing lookups. -/
theorem tableLookup_cons_preserved {tbl : Table} {y x : Word} {v b : Bool}
    (hfresh : tableLookup tbl y = none) (hold : tableLookup tbl x = some b) :
    tableLookup ((y, v) :: tbl) x = some b := by
  have hne : y ≠ x := by
    intro heq
    subst heq
    rw [hfresh] at hold
    cases hold
  have hbeq : (y == x) = false := beq_false_of_ne hne
  simp [tableLookup, hbeq, hold]

/-- Prepending `(y, v)` sets `tableLookup ((y, v) :: tbl) y = some v`. -/
@[simp] theorem tableLookup_cons_self (tbl : Table) (y : Word) (v : Bool) :
    tableLookup ((y, v) :: tbl) y = some v := by
  simp [tableLookup]

/-- Pigeonhole lemma: if `S` is duplicate-free and `tbl.length < S.length`, then `S` contains
at least one unfixed string `y` with `tableLookup tbl y = none`. -/
theorem exists_unfixed_of_card_lt {S : List Word} {tbl : Table}
    (hnodup : S.Nodup) (hlt : tbl.length < S.length) :
    ∃ y ∈ S, tableLookup tbl y = none := by
  by_contra hall
  push Not at hall
  have hsub : S.toFinset ⊆ (tableKeys tbl).toFinset := by
    intro y hy
    rw [List.mem_toFinset] at hy ⊢
    have hne := hall y hy
    rw [← tableLookup_isSome_iff_mem_keys]
    exact Option.isSome_iff_ne_none.mpr hne
  have hcard1 : S.toFinset.card = S.length := List.toFinset_card_of_nodup hnodup
  have hcard2 : (tableKeys tbl).toFinset.card ≤ tbl.length := by
    calc
      (tableKeys tbl).toFinset.card ≤ (tableKeys tbl).length := List.toFinset_card_le _
      _ = tbl.length := List.length_map _
  have hle := Finset.card_le_card hsub
  omega

/-- Single greedy step: finds the first unfixed element `y ∈ S` and records `(y, !b)`. -/
def greedyPickStep (tbl : Table) (S : List Word) (b : Bool) : Table :=
  match S.find? (fun y => (tableLookup tbl y).isNone) with
  | none => tbl
  | some y => (y, !b) :: tbl

/-- Length of `greedyPickStep tbl S b` increases by at most `1`. -/
theorem greedyPickStep_length_le (tbl : Table) (S : List Word) (b : Bool) :
    (greedyPickStep tbl S b).length ≤ tbl.length + 1 := by
  unfold greedyPickStep
  cases S.find? (fun y => (tableLookup tbl y).isNone) <;> simp

/-- `greedyPickStep` preserves every previously fixed entry in `tbl`. -/
theorem greedyPickStep_preserves {tbl : Table} {S : List Word} {b : Bool} {x : Word} {v : Bool}
    (hold : tableLookup tbl x = some v) :
    tableLookup (greedyPickStep tbl S b) x = some v := by
  unfold greedyPickStep
  cases hf : S.find? (fun y => (tableLookup tbl y).isNone) with
  | none => exact hold
  | some y =>
      have hpred := List.find?_some hf
      have hnone : tableLookup tbl y = none := Option.isNone_iff_eq_none.mp hpred
      exact tableLookup_cons_preserved hnone hold

/-- Iterated greedy witness assignment over a list of requirements `(S, b)`. -/
def greedyAssign : List (List Word × Bool) → Table
  | [] => []
  | (S, b) :: rest => greedyPickStep (greedyAssign rest) S b

/-- Length of `greedyAssign reqs` never exceeds `reqs.length`. -/
theorem greedyAssign_length_le (reqs : List (List Word × Bool)) :
    (greedyAssign reqs).length ≤ reqs.length := by
  induction reqs with
  | nil => simp [greedyAssign]
  | cons r rest ih =>
      rcases r with ⟨S, b⟩
      simp only [greedyAssign, List.length_cons]
      have := greedyPickStep_length_le (greedyAssign rest) S b
      omega

/-- **Exact Greedy Matching Threshold (`hpv08_greedy_exact_threshold`):**
If every requirement `(S, b) ∈ reqs` is duplicate-free and satisfies `reqs.length ≤ S.length`,
then `greedyAssign reqs` assigns a witness `y ∈ S` with `tableLookup (greedyAssign reqs) y = some (!b)`
for every `(S, b) ∈ reqs`. -/
theorem hpv08_greedy_exact_threshold (reqs : List (List Word × Bool))
    (hreqs : ∀ r ∈ reqs, r.1.Nodup ∧ reqs.length ≤ r.1.length) :
    ∀ r ∈ reqs, ∃ y ∈ r.1, tableLookup (greedyAssign reqs) y = some (!r.2) := by
  induction reqs with
  | nil => intro r hr; cases hr
  | cons hd rest ih =>
      rcases hd with ⟨S, b⟩
      intro r hr
      simp only [greedyAssign]
      rcases List.mem_cons.mp hr with rfl | hmem
      · have ⟨hnodup, hlen⟩ := hreqs (S, b) (List.mem_cons_self ..)
        simp only [List.length_cons] at hlen
        have htbl_lt : (greedyAssign rest).length < S.length := by
          have := greedyAssign_length_le rest
          omega
        obtain ⟨y₀, hy₀_mem, hy₀_none⟩ := exists_unfixed_of_card_lt hnodup htbl_lt
        have hsome :
            (S.find? (fun y => (tableLookup (greedyAssign rest) y).isNone)).isSome = true := by
          rw [List.find?_isSome]
          exact ⟨y₀, hy₀_mem, Option.isNone_iff_eq_none.mpr hy₀_none⟩
        cases hf : S.find? (fun y => (tableLookup (greedyAssign rest) y).isNone) with
        | none => rw [hf] at hsome; cases hsome
        | some y =>
            refine ⟨y, List.mem_of_find?_eq_some hf, ?_⟩
            simp [greedyPickStep, hf]
      · have hrest : ∀ r' ∈ rest, r'.1.Nodup ∧ rest.length ≤ r'.1.length := by
          intro r' hr'
          have ⟨hn, hl⟩ := hreqs r' (List.mem_cons_of_mem _ hr')
          simp only [List.length_cons] at hl
          exact ⟨hn, by omega⟩
        obtain ⟨y, hy_mem, hy_val⟩ := ih hrest r hmem
        exact ⟨y, hy_mem, greedyPickStep_preserves hy_val⟩

/-! ## Section 2: Unconditional `(2 * n + 1)`-Partial `P`-Bi-Immunity in `InEXP` -/

/-- Binary encoding of a witness `Table` as a nested `pairWord`-linked list. -/
def encodeTable : Table → Word
  | [] => []
  | (y, v) :: rest => pairWord (pairWord y [v]) (encodeTable rest)

/-- Upper bound on the binary length of `encodeTable tbl` when every key has length `n`. -/
theorem encodeTable_length_le (n : Nat) (tbl : Table)
    (hkeys : ∀ kv ∈ tbl, kv.1.length = n) :
    (encodeTable tbl).length ≤ tbl.length * (4 * n + 6) := by
  induction tbl with
  | nil => simp [encodeTable]
  | cons kv rest ih =>
      rcases kv with ⟨y, v⟩
      have hy : y.length = n := hkeys (y, v) (List.mem_cons_self ..)
      have hrest := ih (fun e he => hkeys e (List.mem_cons_of_mem _ he))
      simp only [encodeTable, pairWord_length, List.length_cons, List.length_nil, hy]
      nlinarith

/-- Checks whether program code `i` accepts word `y` within the hard exponential budget `2 ^ n`. -/
def simAccepts (i n : Nat) (y : Word) : Bool :=
  match decodeProg i with
  | none => false
  | some q => evalOut q y (2 ^ n) == some [true]

/-- Single scan step over index `w < 2 ^ n` for requirement `(i, n)` against witness table `tbl`,
tracking `(count, firstUnfixedOpt)`. -/
def scanWordStep (n i : Nat) (tbl : Table) (w : Nat) (st : Nat × Option Word) :
    Nat × Option Word :=
  let y := fixedBits n w
  if simAccepts i n y then
    let nextWit :=
      match st.2 with
      | some w0 => some w0
      | none => if (tableLookup tbl y).isNone then some y else none
    (st.1 + 1, nextWit)
  else st

/-- Pure scan over `rem` indices starting at `idx`, computing `(count, firstUnfixedOpt)`. -/
def scanWordLoop (n i : Nat) (tbl : Table) :
    Nat → Nat → Nat × Option Word → Nat × Option Word
  | _, 0, st => st
  | idx, rem + 1, st => scanWordLoop n i tbl (idx + 1) rem (scanWordStep n i tbl idx st)

/-- Specification of a single greedy stage `(n, i, b)` updating witness table `tbl`:
scans all `2 ^ n` length-`n` words, and if at least `2 * n + 1` are accepted by `simAccepts i n`
and an unfixed accepted word `y*` was found, prepends `(y*, !b)` to `tbl`. -/
def scanReqSpec (n i : Nat) (b : Bool) (tbl : Table) : Table :=
  let res := scanWordLoop n i tbl 0 (2 ^ n) (0, none)
  if 2 * n + 1 ≤ res.1 then
    match res.2 with
    | some y => (y, !b) :: tbl
    | none => tbl
  else tbl

/-- Iterated greedy table construction for length `n` across the first `k` machine codes
(processing both polarities `false` and `true` at each code `j < k`). -/
def expBiImmuneTableAux (n : Nat) : Nat → Table
  | 0 => []
  | k + 1 =>
      let tbl0 := expBiImmuneTableAux n k
      let tbl1 := scanReqSpec n k false tbl0
      scanReqSpec n k true tbl1

/-- Final length-`n` witness table for `expBiImmuneLang`. -/
def expBiImmuneTable (n : Nat) : Table := expBiImmuneTableAux n n

/-- Explicit `EXP` language `expBiImmuneLang`: looks up `x` in `expBiImmuneTable x.length`,
defaulting to `false` outside the `≤ 2 * |x|` fixed witnesses. -/
def expBiImmuneLang (x : Word) : Bool :=
  (tableLookup (expBiImmuneTable x.length) x).getD false

/-- Invariant of `scanWordLoop`: count accumulates accepted words, and any recorded witness `y`
has length `n`, is accepted by `simAccepts i n`, and is unfixed in `tbl`. -/
private theorem scanWordLoop_inv (n i : Nat) (tbl : Table) :
    ∀ (rem idx : Nat) (st : Nat × Option Word),
      (∀ y, st.2 = some y → y.length = n ∧ simAccepts i n y = true ∧ tableLookup tbl y = none) →
      let res := scanWordLoop n i tbl idx rem st
      res.1 = st.1 + ((Finset.range rem).filter (fun d => simAccepts i n (fixedBits n (idx + d)) = true)).card ∧
      (∀ y, res.2 = some y → y.length = n ∧ simAccepts i n y = true ∧ tableLookup tbl y = none) ∧
      ((∃ d < rem, simAccepts i n (fixedBits n (idx + d)) = true ∧
          tableLookup tbl (fixedBits n (idx + d)) = none) →
        res.2.isSome = true) ∧
      (st.2.isSome = true → res.2.isSome = true) := by
  intro rem
  induction rem with
  | zero =>
      intro idx st hst
      refine ⟨by simp [scanWordLoop], hst, ?_, fun h => h⟩
      rintro ⟨d, hd, _⟩; omega
  | succ rem' ih =>
      intro idx st hst
      let st' := scanWordStep n i tbl idx st
      have hst' : ∀ y, st'.2 = some y →
          y.length = n ∧ simAccepts i n y = true ∧ tableLookup tbl y = none := by
        intro y hy
        dsimp only [st', scanWordStep] at hy
        by_cases hacc : simAccepts i n (fixedBits n idx) = true
        · simp only [hacc, ↓reduceIte] at hy
          cases h2 : st.2 with
          | some w0 =>
              rw [h2] at hy; simp only [Option.some.injEq] at hy
              subst hy; exact hst w0 h2
          | none =>
              rw [h2] at hy
              by_cases hnone : (tableLookup tbl (fixedBits n idx)).isNone = true
              · simp only [hnone, ↓reduceIte, Option.some.injEq] at hy
                subst hy
                exact ⟨fixedBits_length n idx, hacc, Option.isNone_iff_eq_none.mp hnone⟩
              · simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hy
                cases hy
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hy
          exact hst y hy
      have hrec := ih (idx + 1) st' hst'
      have hcard_split :
          ((Finset.range (rem' + 1)).filter
            (fun d => simAccepts i n (fixedBits n (idx + d)) = true)).card =
          (if simAccepts i n (fixedBits n idx) = true then 1 else 0) +
          ((Finset.range rem').filter
            (fun d => simAccepts i n (fixedBits n (idx + 1 + d)) = true)).card := by
        let f := fun d => simAccepts i n (fixedBits n (idx + d)) = true
        have hrange : Finset.range (rem' + 1) =
            insert 0 ((Finset.range rem').image Nat.succ) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          cases k with
          | zero => simp
          | succ k' => simp
        rw [hrange, Finset.filter_insert]
        have hfilt_img :
            ((Finset.range rem').image Nat.succ).filter f =
            ((Finset.range rem').filter
              (fun d => simAccepts i n (fixedBits n (idx + 1 + d)) = true)).image Nat.succ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, f]
          constructor
          · rintro ⟨⟨d, hd, rfl⟩, hfd⟩
            exact ⟨d, ⟨hd, by simpa [show idx + (d + 1) = idx + 1 + d by omega] using hfd⟩, rfl⟩
          · rintro ⟨d, ⟨hd, hfd⟩, rfl⟩
            exact ⟨⟨d, hd, rfl⟩, by simpa [show idx + (d + 1) = idx + 1 + d by omega] using hfd⟩
        rw [hfilt_img]
        have hnotmem' : (0 : Nat) ∉
            ((Finset.range rem').filter
              (fun d => simAccepts i n (fixedBits n (idx + 1 + d)) = true)).image Nat.succ := by
          simp
        have hcard_img :
            (((Finset.range rem').filter
              (fun d => simAccepts i n (fixedBits n (idx + 1 + d)) = true)).image Nat.succ).card =
            ((Finset.range rem').filter
              (fun d => simAccepts i n (fixedBits n (idx + 1 + d)) = true)).card :=
          Finset.card_image_of_injective _ Nat.succ_injective
        by_cases h0 : simAccepts i n (fixedBits n idx) = true
        · simp only [Nat.add_zero, h0, ↓reduceIte, Finset.card_insert_of_notMem hnotmem', hcard_img]
          omega
        · simp only [Nat.add_zero, h0, Bool.false_eq_true, ↓reduceIte, hcard_img, Nat.zero_add]
      have hst'_cnt :
          st'.1 = st.1 + (if simAccepts i n (fixedBits n idx) = true then 1 else 0) := by
        dsimp only [st', scanWordStep]
        cases h : simAccepts i n (fixedBits n idx) <;> simp
      have hst'_some : st.2.isSome = true → st'.2.isSome = true := by
        intro hs
        dsimp only [st', scanWordStep]
        by_cases hacc : simAccepts i n (fixedBits n idx) = true
        · simp only [hacc, ↓reduceIte]
          cases h2 : st.2 with
          | none => rw [h2] at hs; cases hs
          | some w0 => simp
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte]; exact hs
      refine ⟨?_, hrec.2.1, ?_, fun hs => hrec.2.2.2 (hst'_some hs)⟩
      · simp only [scanWordLoop]
        rw [hrec.1, hst'_cnt, hcard_split]
        omega
      · rintro ⟨d, hd, hacc, hnone⟩
        cases d with
        | zero =>
            simp only [Nat.add_zero] at hacc hnone
            have hst'_s : st'.2.isSome = true := by
              dsimp only [st', scanWordStep]
              simp only [hacc, ↓reduceIte]
              cases h2 : st.2 with
              | some w0 => simp
              | none => simp [Option.isNone_iff_eq_none.mpr hnone]
            exact hrec.2.2.2 hst'_s
        | succ d' =>
            apply hrec.2.2.1
            refine ⟨d', by omega, ?_, ?_⟩
            · simpa [show idx + 1 + d' = idx + (d' + 1) by omega] using hacc
            · simpa [show idx + 1 + d' = idx + (d' + 1) by omega] using hnone

/-- `scanReqSpec` increases table length by at most `1`, preserves existing lookups, and only
inserts keys of exact length `n`. -/
theorem scanReqSpec_props (n i : Nat) (b : Bool) (tbl : Table)
    (hkeys : ∀ kv ∈ tbl, kv.1.length = n) :
    (scanReqSpec n i b tbl).length ≤ tbl.length + 1 ∧
    (∀ kv ∈ scanReqSpec n i b tbl, kv.1.length = n) ∧
    (∀ x v, tableLookup tbl x = some v → tableLookup (scanReqSpec n i b tbl) x = some v) := by
  have hinv := scanWordLoop_inv n i tbl (2 ^ n) 0 (0, none) (fun _ h => by cases h)
  unfold scanReqSpec
  dsimp only
  by_cases hge : 2 * n + 1 ≤ (scanWordLoop n i tbl 0 (2 ^ n) (0, none)).1
  · simp only [hge, ↓reduceIte]
    cases h2 : (scanWordLoop n i tbl 0 (2 ^ n) (0, none)).2 with
    | none => exact ⟨by simp, hkeys, fun _ _ h => h⟩
    | some y =>
        have ⟨hylen, _, hynone⟩ := hinv.2.1 y h2
        refine ⟨by simp, ?_, fun x v hv => tableLookup_cons_preserved hynone hv⟩
        intro kv hkv
        rcases List.mem_cons.mp hkv with rfl | hmem
        · exact hylen
        · exact hkeys kv hmem
  · simp only [hge, ↓reduceIte]
    exact ⟨by omega, hkeys, fun _ _ h => h⟩

/-- Length and key-length invariants for `expBiImmuneTableAux n k`. -/
theorem expBiImmuneTableAux_props (n k : Nat) :
    (expBiImmuneTableAux n k).length ≤ 2 * k ∧
    (∀ kv ∈ expBiImmuneTableAux n k, kv.1.length = n) := by
  induction k with
  | zero => simp [expBiImmuneTableAux]
  | succ k ih =>
      have h1 := scanReqSpec_props n k false (expBiImmuneTableAux n k) ih.2
      have h2 := scanReqSpec_props n k true (scanReqSpec n k false (expBiImmuneTableAux n k)) h1.2.1
      have hl0 := ih.1
      have hl1 := h1.1
      have hl2 := h2.1
      simp only [expBiImmuneTableAux]
      exact ⟨by omega, h2.2.1⟩

/-- Monotonicity of lookups across later stages `k₁ ≤ k₂` of `expBiImmuneTableAux`. -/
theorem expBiImmuneTableAux_preserves {n k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {x : Word} {v : Bool}
    (h : tableLookup (expBiImmuneTableAux n k₁) x = some v) :
    tableLookup (expBiImmuneTableAux n k₂) x = some v := by
  induction k₂ with
  | zero =>
      have hk1 : k₁ = 0 := by omega
      subst hk1; exact h
  | succ k ih =>
      by_cases hlt : k₁ ≤ k
      · have hprev := ih hlt
        have hp := expBiImmuneTableAux_props n k
        have h1 := scanReqSpec_props n k false (expBiImmuneTableAux n k) hp.2
        have h2 := scanReqSpec_props n k true (scanReqSpec n k false (expBiImmuneTableAux n k)) h1.2.1
        exact h2.2.2 x v (h1.2.2 x v hprev)
      · have heq : k₁ = k + 1 := by omega
        subst heq; exact h

/-- Core correctness theorem: `expBiImmuneLang` is almost-everywhere `(2 * n + 1)`-partially
`P`-bi-immune. -/
theorem expBiImmuneLang_ae_partial_bi_immune :
    IsAEPartialPBiImmune (fun n => 2 * n + 1) expBiImmuneLang := by
  intro A hA
  rcases hA with ⟨p, c, k, hp⟩
  let i₀ := encodeProg p
  obtain ⟨N₀, hN₀⟩ := polyClock_le_two_pow_eventually c k
  refine ⟨max N₀ (i₀ + 1), fun n hn => ?_⟩
  have hn_N0 : n ≥ N₀ := le_trans (le_max_left _ _) hn
  have hi₀_lt : i₀ < n := by
    have : i₀ + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hsim_eq : ∀ y : Word, y.length = n → simAccepts i₀ n y = A y := by
    intro y hylen
    unfold simAccepts
    have hdec : decodeProg i₀ = some p := decodeProg_encodeProg p
    simp only [hdec]
    have hclock : polyClock c k y.length ≤ 2 ^ n := by rw [hylen]; exact hN₀ n hn_N0
    have hev := evalOut_mono hclock (hp y)
    rw [hev]
    cases A y <;> rfl
  have hcount_eq :
      ((Finset.range (2 ^ n)).filter (fun w => simAccepts i₀ n (fixedBits n w) = true)).card =
      sliceCard A n := by
    unfold sliceCard sliceFinset wordsOfLen
    have himg :
        ((Finset.range (2 ^ n)).image (fixedBits n)).filter (fun x => A x = true) =
        ((Finset.range (2 ^ n)).filter (fun w => simAccepts i₀ n (fixedBits n w) = true)).image
          (fixedBits n) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hAy⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        rw [hsim_eq (fixedBits n w) (fixedBits_length n w)]
        exact hAy
      · rintro ⟨w, ⟨hw, hsim⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        rw [← hsim_eq (fixedBits n w) (fixedBits_length n w)]
        exact hsim
    rw [himg]
    symm
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' : a < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 := congrArg natOfWord hab
    rw [natOfWord_fixedBits_of_lt ha', natOfWord_fixedBits_of_lt hb'] at h1
    exact h1
  have hkill : ∀ (b : Bool) (tbl : Table),
      tbl.length < 2 * n + 1 → 2 * n + 1 ≤ sliceCard A n →
      ∃ y : Word, y.length = n ∧ A y = true ∧
        tableLookup (scanReqSpec n i₀ b tbl) y = some (!b) := by
    intro b tbl htbl_lt hcard_ge
    have hinv := scanWordLoop_inv n i₀ tbl (2 ^ n) 0 (0, none) (fun _ h => by cases h)
    have hcount_eq' :
        ((Finset.range (2 ^ n)).filter (fun d => simAccepts i₀ n (fixedBits n (0 + d)) = true)).card =
        sliceCard A n := by simpa using hcount_eq
    have hres1 : (scanWordLoop n i₀ tbl 0 (2 ^ n) (0, none)).1 = sliceCard A n := by
      have h1 := hinv.1
      rw [Nat.zero_add, hcount_eq'] at h1
      exact h1
    have hex_unfixed : ∃ w < 2 ^ n,
        simAccepts i₀ n (fixedBits n w) = true ∧ tableLookup tbl (fixedBits n w) = none := by
      by_contra hnone
      push Not at hnone
      have hsub : sliceFinset A n ⊆ (tableKeys tbl).toFinset := by
        intro y hy
        rw [mem_sliceFinset] at hy
        rw [List.mem_toFinset, ← tableLookup_isSome_iff_mem_keys, Option.isSome_iff_ne_none]
        have hw_lt : natOfWord y < 2 ^ n := by rw [← hy.1]; exact natOfWord_lt_two_pow y
        have hfix : fixedBits n (natOfWord y) = y := by rw [← hy.1]; exact fixedBits_natOfWord y
        have hsim : simAccepts i₀ n (fixedBits n (natOfWord y)) = true := by
          rw [hfix, hsim_eq y hy.1]; exact hy.2
        have hne := hnone (natOfWord y) hw_lt hsim
        rwa [hfix] at hne
      have hle := Finset.card_le_card hsub
      have hle2 : (tableKeys tbl).toFinset.card ≤ tbl.length :=
        le_trans (List.toFinset_card_le _) (by simp [tableKeys])
      unfold sliceCard at hcard_ge
      omega
    have hsome : (scanWordLoop n i₀ tbl 0 (2 ^ n) (0, none)).2.isSome = true := by
      apply hinv.2.2.1
      rcases hex_unfixed with ⟨w, hw, hsim, hnone⟩
      exact ⟨w, hw, by simpa using hsim, by simpa using hnone⟩
    cases h2 : (scanWordLoop n i₀ tbl 0 (2 ^ n) (0, none)).2 with
    | none => rw [h2] at hsome; cases hsome
    | some y =>
        have ⟨hylen, hysim, _⟩ := hinv.2.1 y h2
        have hyA : A y = true := by rwa [hsim_eq y hylen] at hysim
        refine ⟨y, hylen, hyA, ?_⟩
        unfold scanReqSpec
        dsimp only
        rw [hres1]
        have hge : 2 * n + 1 ≤ sliceCard A n := hcard_ge
        simp only [hge, ↓reduceIte, h2, tableLookup_cons_self]
  constructor
  · intro hsubL
    by_contra hge
    push Not at hge
    have hp0 := expBiImmuneTableAux_props n i₀
    have h1 := scanReqSpec_props n i₀ false (expBiImmuneTableAux n i₀) hp0.2
    let tbl1 := scanReqSpec n i₀ false (expBiImmuneTableAux n i₀)
    have htbl1_lt : tbl1.length < 2 * n + 1 := by
      have hl0 := hp0.1; have hl1 := h1.1; dsimp only [tbl1]; omega
    obtain ⟨y, hylen, hyA, hyVal⟩ := hkill true tbl1 htbl1_lt hge
    have hval_succ : tableLookup (expBiImmuneTableAux n (i₀ + 1)) y = some false := by
      simpa [expBiImmuneTableAux, tbl1] using hyVal
    have hval_final : tableLookup (expBiImmuneTable n) y = some false :=
      expBiImmuneTableAux_preserves (by omega : i₀ + 1 ≤ n) hval_succ
    have hLy : expBiImmuneLang y = false := by
      unfold expBiImmuneLang
      rw [hylen, hval_final]; rfl
    have hLyT := hsubL y hylen hyA
    rw [hLy] at hLyT; cases hLyT
  · intro hsubC
    by_contra hge
    push Not at hge
    have hp0 := expBiImmuneTableAux_props n i₀
    have htbl0_lt : (expBiImmuneTableAux n i₀).length < 2 * n + 1 := by
      have hl0 := hp0.1; omega
    obtain ⟨y, hylen, hyA, hyVal⟩ := hkill false (expBiImmuneTableAux n i₀) htbl0_lt hge
    have h1 := scanReqSpec_props n i₀ false (expBiImmuneTableAux n i₀) hp0.2
    have h2 := scanReqSpec_props n i₀ true (scanReqSpec n i₀ false (expBiImmuneTableAux n i₀)) h1.2.1
    have hval_succ : tableLookup (expBiImmuneTableAux n (i₀ + 1)) y = some true := by
      simpa [expBiImmuneTableAux] using h2.2.2 y true hyVal
    have hval_final : tableLookup (expBiImmuneTable n) y = some true :=
      expBiImmuneTableAux_preserves (by omega : i₀ + 1 ≤ n) hval_succ
    have hLy : expBiImmuneLang y = true := by
      unfold expBiImmuneLang
      rw [hylen, hval_final]; rfl
    have hLyF := hsubC y hylen hyA
    simp [complLang, hLy] at hLyF

/-! ### Concrete `Prog` Realization of `expBiImmuneLang` in `InEXP` -/

/-- Reusable evaluation combinator for `Prog.univSim`. -/
theorem evalOut_univSim {pC pA pB : Prog} {x cw aw bw : Word} {fc fa fb : Nat}
    (hc : evalOut pC x fc = some cw)
    (ha : evalOut pA x fa = some aw)
    (hb : evalOut pB x fb = some bw) :
    evalOut (.univSim pC pA pB) x (fc + fa + fb + natOfWord bw + 1) =
      some (match decodeProg (natOfWord cw) with
        | none => []
        | some q => match evalOut q aw (natOfWord bw) with
          | none => []
          | some res => true :: res) := by
  obtain ⟨rC, hrC, hC'⟩ := evalSteps_of_evalOut hc
  obtain ⟨rA, hrA, hA'⟩ := evalSteps_of_evalOut ha
  obtain ⟨rB, hrB, hB'⟩ := evalSteps_of_evalOut hb
  let b := natOfWord bw
  have h1 := evalSteps_add (fa + fb + b) hC'
  have h2 := evalSteps_add (rC + fb + b) hA'
  have h3 := evalSteps_add (rA + rC + b) hB'
  have hl1 : rC + (fa + fb + b) ≤ fc + (fa + fb + b) := by omega
  have he1 : rC + (fa + fb + b) = fa + (rC + fb + b) := by omega
  have hl2 : rA + (rC + fb + b) ≤ fc + (fa + fb + b) := by omega
  have he2 : rA + (rC + fb + b) = fb + (rA + rC + b) := by omega
  have hl3 : rB + (rA + rC + b) ≤ fc + (fa + fb + b) ∧
      natOfWord bw ≤ rB + (rA + rC + b) := by omega
  unfold evalOut
  rw [show fc + fa + fb + b + 1 = (fc + (fa + fb + b)) + 1 by omega]
  simp only [evalSteps]
  rw [h1]
  simp only [hl1, ↓reduceDIte]
  rw [he1, h2]
  simp only [hl2, ↓reduceDIte]
  rw [he2, h3]
  dsimp only
  simp only [hl3]
  cases decodeProg (natOfWord cw) with
  | none => rfl
  | some q =>
      dsimp only
      cases evalSteps q aw (natOfWord bw) with
      | none => rfl
      | some resr => rfl

/-- `pairWord u v` is always non-empty. -/
private theorem pairWord_isEmpty_false (u v : Word) : (pairWord u v).isEmpty = false := by
  cases u with
  | nil => rfl
  | cons b bs => rfl

/-- Non-empty table encodings are never empty words. -/
private theorem encodeTable_cons_isEmpty_false (k : Word) (v : Bool) (rest : Table) :
    (encodeTable ((k, v) :: rest)).isEmpty = false :=
  pairWord_isEmpty_false (pairWord k [v]) (encodeTable rest)

/-- Step body for `tableLookupProg`: peels one entry `(key, val)` from `curTbl` and records `val`
on the first key match with `target`. -/
def tableLookupStepProg : Prog :=
  let getAcc : Prog := .comp .fst .snd
  let getInp : Prog := .comp .snd .snd
  let getCur : Prog := .comp .fst getAcc
  let getFound : Prog := .comp .snd getAcc
  let getTarget : Prog := .comp .snd (.comp .snd getInp)
  let getEntry : Prog := .comp .fst getCur
  let getRest : Prog := .comp .snd getCur
  let getKey : Prog := .comp .fst getEntry
  let getVal : Prog := .comp .snd getEntry
  let keyMatch : Prog := .comp .eqPair (.pair getKey getTarget)
  let nextFound : Prog := .cond (.comp .isNil getFound)
    (.cond keyMatch getVal getFound) getFound
  .cond (.comp .isNil getCur) getAcc (.pair getRest nextFound)

/-- Concrete `Prog` computing `tableLookup`: given `pairWord (wordOfNat maxE) (pairWord tblW target)`,
returns `[v]` if `tableLookup tbl target = some v` (assuming `tbl.length ≤ maxE`) else `[]`. -/
def tableLookupProg : Prog :=
  .comp .snd (.foldNat .fst (.pair (.comp .fst .snd) (.const [])) tableLookupStepProg)

/-- Pure step function matching `tableLookupStepProg`. -/
def tableLookupStepFn (target : Word) (_ : Nat) (acc _ : Word) : Word :=
  let pr := unpairWord acc
  if pr.1.isEmpty then acc
  else
    let entry := (unpairWord pr.1).1
    let rest := (unpairWord pr.1).2
    let key := (unpairWord entry).1
    let val := (unpairWord entry).2
    let nextFound :=
      if pr.2.isEmpty then
        if key = target then val else pr.2
      else pr.2
    pairWord rest nextFound

/-- Unfolding `tableLookupStepFn` on a non-empty encoded table. -/
private theorem tableLookupStepFn_cons (target inp k : Word) (v : Bool) (rest : Table)
    (found : Word) (idx : Nat) :
    tableLookupStepFn target idx (pairWord (encodeTable ((k, v) :: rest)) found) inp =
      pairWord (encodeTable rest)
        (if found.isEmpty then (if k = target then [v] else found) else found) := by
  unfold tableLookupStepFn
  rw [unpairWord_pairWord]
  dsimp only
  rw [encodeTable_cons_isEmpty_false]
  simp only [Bool.false_eq_true, ↓reduceIte, encodeTable, unpairWord_pairWord]

/-- Exact `.snd` invariant of `tableLookupStepFn` on encoded tables. -/
private theorem tableLookupLoop_snd (target inp : Word) :
    ∀ (rem idx : Nat) (tbl : Table) (found : Word),
      tbl.length ≤ rem →
      (found = [] ∨ ∃ b : Bool, found = [b]) →
      (unpairWord (foldSpec (tableLookupStepFn target) inp idx rem
        (pairWord (encodeTable tbl) found))).2 =
      if found.isEmpty then
        match tableLookup tbl target with
        | none => []
        | some v => [v]
      else found := by
  intro rem
  induction rem with
  | zero =>
      intro idx tbl found hle _
      have hnil : tbl = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [foldSpec_zero, encodeTable, unpairWord_pairWord, tableLookup]
      cases found <;> rfl
  | succ rem' ih =>
      intro idx tbl found hle hfound
      cases tbl with
      | nil =>
          simp only [foldSpec_succ, tableLookupStepFn, encodeTable, unpairWord_pairWord,
            List.isEmpty_nil, ↓reduceIte]
          have h := ih (idx + 1) [] found (by simp) hfound
          simpa [encodeTable, tableLookup] using h
      | cons kv rest =>
          rcases kv with ⟨k, v⟩
          simp only [List.length_cons] at hle
          rw [foldSpec_succ, tableLookupStepFn_cons]
          rcases hfound with rfl | ⟨b, rfl⟩
          · simp only [List.isEmpty_nil, ↓reduceIte]
            by_cases hkt : k = target
            · subst hkt
              simp only [↓reduceIte, tableLookup, beq_self_eq_true]
              have h := ih (idx + 1) rest [v] (by omega) (Or.inr ⟨v, rfl⟩)
              simpa using h
            · simp only [hkt, ↓reduceIte, tableLookup, beq_false_of_ne hkt]
              have h := ih (idx + 1) rest [] (by omega) (Or.inl rfl)
              simpa using h
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            have h := ih (idx + 1) rest [b] (by omega) (Or.inr ⟨b, rfl⟩)
            simpa using h

/-- Standalone step-body evaluation lemma for `tableLookupStepProg`. -/
private theorem tableLookupStepProg_eval
    {maxE k : Nat} {tbl subTbl : Table} {target found : Word}
    (hk_len : (wordOfNat k).length ≤
      (pairWord (wordOfNat maxE) (pairWord (encodeTable tbl) target)).length)
    (hcur_le : (encodeTable subTbl).length ≤ (encodeTable tbl).length)
    (hfound_le : found.length ≤ 1) :
    let inp := pairWord (wordOfNat maxE) (pairWord (encodeTable tbl) target)
    let acc := pairWord (encodeTable subTbl) found
    let arg := pairWord (wordOfNat k) (pairWord acc inp)
    evalOut tableLookupStepProg arg (240 * (inp.length + 1)) =
      some (tableLookupStepFn target k acc inp) := by
  intro inp acc arg
  set L := inp.length + 1
  have hL_ge : 3 ≤ L := by simp only [L, inp, pairWord_length]; omega
  have htbl_le : (encodeTable tbl).length ≤ L := by simp only [L, inp, pairWord_length]; omega
  have htgt_le : target.length ≤ L := by simp only [L, inp, pairWord_length]; omega
  have hacc_le : acc.length ≤ 2 * L + 2 := by simp only [acc, pairWord_length]; omega
  have hpa_le : (pairWord acc inp).length ≤ 5 * L + 5 := by simp only [pairWord_length]; omega
  have hk_le : (wordOfNat k).length ≤ L := by dsimp only [L, inp]; omega
  have harg_le : arg.length ≤ 8 * L + 6 := by simp only [arg, pairWord_length]; omega
  have hsndA : evalOut .snd arg (11 * L) = some (pairWord acc inp) :=
    evalOut_mono (by omega)
      (show evalOut .snd arg (arg.length + 1) = some (pairWord acc inp) by
        unfold evalOut; simp [evalSteps, spendFuel, arg])
  have hgetAcc : evalOut (.comp .fst .snd) arg (19 * L) = some acc :=
    evalOut_mono (by omega) (evalOut_comp hsndA
      (show evalOut .fst (pairWord acc inp) ((pairWord acc inp).length + 1) = some acc by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetInp : evalOut (.comp .snd .snd) arg (19 * L) = some inp :=
    evalOut_mono (by omega) (evalOut_comp hsndA
      (show evalOut .snd (pairWord acc inp) ((pairWord acc inp).length + 1) = some inp by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetCur : evalOut (.comp .fst (.comp .fst .snd)) arg (23 * L) = some (encodeTable subTbl) :=
    evalOut_mono (by omega) (evalOut_comp hgetAcc
      (show evalOut .fst acc (acc.length + 1) = some (encodeTable subTbl) by
        unfold evalOut; simp [evalSteps, spendFuel, acc]))
  have hgetFound : evalOut (.comp .snd (.comp .fst .snd)) arg (23 * L) = some found :=
    evalOut_mono (by omega) (evalOut_comp hgetAcc
      (show evalOut .snd acc (acc.length + 1) = some found by
        unfold evalOut; simp [evalSteps, spendFuel, acc]))
  have hisNilC : evalOut (.comp .isNil (.comp .fst (.comp .fst .snd))) arg (25 * L) =
      some [(encodeTable subTbl).isEmpty] :=
    evalOut_mono (by omega) (evalOut_comp hgetCur
      (show evalOut .isNil (encodeTable subTbl) 1 = some [(encodeTable subTbl).isEmpty] by
        unfold evalOut; simp [evalSteps]))
  cases subTbl with
  | nil =>
      have hbr := evalOut_cond_true
        (pF := .pair (.comp .snd (.comp .fst (.comp .fst .snd)))
          (.cond (.comp .isNil (.comp .snd (.comp .fst .snd)))
            (.cond (.comp .eqPair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd))))
                (.comp .snd (.comp .snd (.comp .snd .snd)))))
              (.comp .snd (.comp .fst (.comp .fst (.comp .fst .snd))))
              (.comp .snd (.comp .fst .snd)))
            (.comp .snd (.comp .fst .snd))))
        hisNilC rfl hgetAcc
      have hfn : tableLookupStepFn target k acc inp = acc := by
        simp [tableLookupStepFn, acc, encodeTable]
      rw [hfn]
      exact evalOut_mono (by omega) hbr
  | cons kv rest =>
      rcases kv with ⟨k', v'⟩
      let cur' := encodeTable ((k', v') :: rest)
      have hne := encodeTable_cons_isEmpty_false k' v' rest
      have hcur'_le : cur'.length ≤ L := le_trans hcur_le htbl_le
      have hent_le : (pairWord k' [v']).length ≤ L := by
        simp only [cur', encodeTable, pairWord_length] at hcur'_le ⊢; omega
      have hrest_le : (encodeTable rest).length ≤ L := by
        simp only [cur', encodeTable, pairWord_length] at hcur'_le ⊢; omega
      have hk'_le : k'.length ≤ L := by simp only [pairWord_length] at hent_le; omega
      have hgetEntry : evalOut (.comp .fst (.comp .fst (.comp .fst .snd))) arg (25 * L) =
          some (pairWord k' [v']) :=
        evalOut_mono (by omega) (evalOut_comp hgetCur
          (show evalOut .fst cur' (cur'.length + 1) = some (pairWord k' [v']) by
            unfold evalOut; simp [evalSteps, spendFuel, cur', encodeTable]))
      have hgetRest : evalOut (.comp .snd (.comp .fst (.comp .fst .snd))) arg (25 * L) =
          some (encodeTable rest) :=
        evalOut_mono (by omega) (evalOut_comp hgetCur
          (show evalOut .snd cur' (cur'.length + 1) = some (encodeTable rest) by
            unfold evalOut; simp [evalSteps, spendFuel, cur', encodeTable]))
      have hgetKey : evalOut (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))) arg (27 * L) =
          some k' :=
        evalOut_mono (by omega) (evalOut_comp hgetEntry
          (show evalOut .fst (pairWord k' [v']) ((pairWord k' [v']).length + 1) = some k' by
            unfold evalOut; simp [evalSteps, spendFuel]))
      have hgetVal : evalOut (.comp .snd (.comp .fst (.comp .fst (.comp .fst .snd)))) arg (27 * L) =
          some [v'] :=
        evalOut_mono (by omega) (evalOut_comp hgetEntry
          (show evalOut .snd (pairWord k' [v']) ((pairWord k' [v']).length + 1) = some [v'] by
            unfold evalOut; simp [evalSteps, spendFuel]))
      have hgetTgt : evalOut (.comp .snd (.comp .snd (.comp .snd .snd))) arg (25 * L) =
          some target :=
        evalOut_mono (by simp only [pairWord_length] at htbl_le htgt_le ⊢; omega)
          (evalOut_comp
            (evalOut_comp hgetInp
              (show evalOut .snd inp (inp.length + 1) = some (pairWord (encodeTable tbl) target) by
                unfold evalOut; simp [evalSteps, spendFuel, inp]))
            (show evalOut .snd (pairWord (encodeTable tbl) target)
                ((pairWord (encodeTable tbl) target).length + 1) = some target by
              unfold evalOut; simp [evalSteps, spendFuel]))
      have hkeyMatch :
          evalOut (.comp .eqPair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd))))
              (.comp .snd (.comp .snd (.comp .snd .snd))))) arg (60 * L) =
            some [decide (k' = target)] :=
        evalOut_mono (by simp only [pairWord_length]; omega)
          (evalOut_comp (evalOut_pair hgetKey hgetTgt)
            (show evalOut .eqPair (pairWord k' target) ((pairWord k' target).length + 1) =
                some [decide (k' = target)] by
              unfold evalOut; simp [evalSteps, spendFuel]))
      have hisNilF : evalOut (.comp .isNil (.comp .snd (.comp .fst .snd))) arg (25 * L) =
          some [found.isEmpty] :=
        evalOut_mono (by omega) (evalOut_comp hgetFound
          (show evalOut .isNil found 1 = some [found.isEmpty] by unfold evalOut; simp [evalSteps]))
      let nfVal := if found.isEmpty then (if k' = target then [v'] else found) else found
      have hnf_len : nfVal.length ≤ 1 := by
        dsimp only [nfVal]; split <;> [split <;> [simp; exact hfound_le]; exact hfound_le]
      have hnf :
          evalOut (.cond (.comp .isNil (.comp .snd (.comp .fst .snd)))
              (.cond (.comp .eqPair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd))))
                  (.comp .snd (.comp .snd (.comp .snd .snd)))))
                (.comp .snd (.comp .fst (.comp .fst (.comp .fst .snd))))
                (.comp .snd (.comp .fst .snd)))
              (.comp .snd (.comp .fst .snd))) arg (120 * L) = some nfVal := by
        cases found with
        | nil =>
            by_cases hkt : k' = target
            · have hbr1 := evalOut_cond_true (pF := .comp .snd (.comp .fst .snd))
                (by simpa [hkt] using hkeyMatch) rfl hgetVal
              have hbr2 := evalOut_cond_true (pF := .comp .snd (.comp .fst .snd)) hisNilF rfl hbr1
              simpa [nfVal, hkt] using evalOut_mono (by omega) hbr2
            · have hbr1 := evalOut_cond_false
                (pT := .comp .snd (.comp .fst (.comp .fst (.comp .fst .snd))))
                (by simpa [hkt] using hkeyMatch) (by simp) hgetFound
              have hbr2 := evalOut_cond_true (pF := .comp .snd (.comp .fst .snd)) hisNilF rfl hbr1
              simpa [nfVal, hkt] using evalOut_mono (by omega) hbr2
        | cons fb fbs =>
            have hbr := evalOut_cond_false
              (pT := .cond (.comp .eqPair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd))))
                  (.comp .snd (.comp .snd (.comp .snd .snd)))))
                (.comp .snd (.comp .fst (.comp .fst (.comp .fst .snd))))
                (.comp .snd (.comp .fst .snd)))
              hisNilF (by simp) hgetFound
            simpa [nfVal] using evalOut_mono (by omega) hbr
      have hpairOut := evalOut_pair hgetRest hnf
      have hbr := evalOut_cond_false (pT := .comp .fst .snd) (by simpa [cur', hne] using hisNilC)
        (by simp) hpairOut
      rw [tableLookupStepFn_cons]
      exact evalOut_mono (by simp only [pairWord_length]; omega) hbr

/-- Correctness and quadratic time bound for `tableLookupProg`. -/
theorem tableLookupProg_eval (maxE : Nat) (tbl : Table) (target : Word)
    (hlen : tbl.length ≤ maxE) :
    let inp := pairWord (wordOfNat maxE) (pairWord (encodeTable tbl) target)
    evalOut tableLookupProg inp (300 * (maxE + 1) * (inp.length + 1)) =
      some (match tableLookup tbl target with | none => [] | some v => [v]) := by
  intro inp
  have hfst : evalOut .fst inp (inp.length + 1) = some (wordOfNat maxE) := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hsnd : evalOut .snd inp (inp.length + 1) = some (pairWord (encodeTable tbl) target) := by
    unfold evalOut; simp [evalSteps, spendFuel, inp]
  have hinitTbl := evalOut_comp hsnd
    (show evalOut .fst (pairWord (encodeTable tbl) target)
        ((pairWord (encodeTable tbl) target).length + 1) = some (encodeTable tbl) by
      unfold evalOut; simp [evalSteps, spendFuel])
  have hcNil : evalOut (.const []) inp 1 = some [] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hinitEv := evalOut_pair hinitTbl hcNil
  have htbl_le : (encodeTable tbl).length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have htgt_le : target.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have hm_le : (wordOfNat maxE).length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  let Inv : Nat → Word → Prop := fun _ acc =>
    ∃ (subTbl : Table) (found : Word),
      (encodeTable subTbl).length ≤ (encodeTable tbl).length ∧
      found.length ≤ 1 ∧ acc = pairWord (encodeTable subTbl) found
  have hfold := evalOut_foldNat_of_spec (stepFn := tableLookupStepFn target) (Inv := Inv)
    (argBound := 10 * inp.length + 10) (stepCost := 240 * (inp.length + 1))
    hfst hinitEv ⟨tbl, [], le_rfl, by simp, rfl⟩
    (fun k acc hk ⟨subTbl, found, hcur_le, hfound_le, hacc_eq⟩ => by
      rw [natOfWord_wordOfNat] at hk
      subst hacc_eq
      have hk_len : (wordOfNat k).length ≤ inp.length := by
        have hklt : k < 2 ^ (wordOfNat maxE).length := by
          have := natOfWord_lt_two_pow (wordOfNat maxE)
          rw [natOfWord_wordOfNat] at this; omega
        exact le_trans (wordOfNat_length_le_of_lt_two_pow hklt) hm_le
      have harg_le : (pairWord (wordOfNat k) (pairWord (pairWord (encodeTable subTbl) found) inp)).length ≤
          10 * inp.length + 10 := by
        simp only [pairWord_length]; omega
      refine ⟨harg_le, tableLookupStepProg_eval hk_len hcur_le hfound_le, ?_⟩
      cases subTbl with
      | nil =>
          exact ⟨[], found, by simp [encodeTable], hfound_le, by simp [tableLookupStepFn, encodeTable]⟩
      | cons kv rest =>
          rcases kv with ⟨k', v'⟩
          refine ⟨rest, if found.isEmpty then (if k' = target then [v'] else found) else found,
            ?_, ?_, tableLookupStepFn_cons target inp k' v' rest found k⟩
          · simp only [encodeTable, pairWord_length] at hcur_le ⊢; omega
          · split <;> [split <;> [simp; exact hfound_le]; exact hfound_le])
  rw [natOfWord_wordOfNat] at hfold
  set finalAcc := foldSpec (tableLookupStepFn target) inp 0 maxE (pairWord (encodeTable tbl) [])
  have hsndOut : evalOut .snd finalAcc (finalAcc.length + 1) = some (unpairWord finalAcc).2 := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hfinalEv := evalOut_comp hfold hsndOut
  have hfinal_snd :
      (unpairWord finalAcc).2 =
        match tableLookup tbl target with | none => [] | some v => [v] := by
    have h := tableLookupLoop_snd target inp maxE 0 tbl [] hlen (Or.inl rfl)
    simpa [finalAcc] using h
  rw [hfinal_snd] at hfinalEv
  have hfinal_len : finalAcc.length ≤ 2 * (encodeTable tbl).length + 2 := by
    have hinv : ∀ (rem idx : Nat) (subTbl : Table) (found : Word),
        (encodeTable subTbl).length ≤ (encodeTable tbl).length → found.length ≤ 1 →
        (foldSpec (tableLookupStepFn target) inp idx rem (pairWord (encodeTable subTbl) found)).length ≤
          2 * (encodeTable tbl).length + 2 := by
      intro rem; induction rem with
      | zero =>
          intro idx subTbl found h1 h2
          simp only [foldSpec_zero, pairWord_length]; omega
      | succ rem' ih =>
          intro idx subTbl found h1 h2
          cases subTbl with
          | nil =>
              simpa [foldSpec_succ, tableLookupStepFn, encodeTable] using
                ih (idx + 1) [] found h1 h2
          | cons kv rest =>
              rcases kv with ⟨k', v'⟩
              have hrest_le : (encodeTable rest).length ≤ (encodeTable tbl).length := by
                simp only [encodeTable, pairWord_length] at h1 ⊢; omega
              have hnf_le :
                  (if found.isEmpty then (if k' = target then [v'] else found) else found).length ≤ 1 := by
                split <;> [split <;> [simp; exact h2]; exact h2]
              rw [foldSpec_succ, tableLookupStepFn_cons]
              exact ih (idx + 1) rest _ hrest_le hnf_le
    exact hinv maxE 0 tbl [] le_rfl (by simp)
  have htot :
      ((inp.length + 1) +
        ((inp.length + 1 + ((pairWord (encodeTable tbl) target).length + 1) + 1) + 1 +
          (pairWord (encodeTable tbl) []).length + 1) +
        maxE * (10 * inp.length + 10 + 240 * (inp.length + 1) + 1) + 1) +
        (finalAcc.length + 1) + 1 ≤ 300 * (maxE + 1) * (inp.length + 1) := by
    simp only [pairWord_length, List.length_nil] at htbl_le htgt_le ⊢
    nlinarith
  exact evalOut_mono htot hfinalEv

/-- Inner step program for `scanReqProg`: given `pairWord (wordOfNat w) (pairWord acc inp)` where
`inp = pairWord (pairWord (wordOfNat n) (wordOfNat i)) (pairWord [b] tblWord)` and
`acc = pairWord (wordOfNat cnt) witOpt`, simulates code `i` on `fixedBits n w` with budget `2 ^ n`
and updates `(cnt, witOpt)`. -/
def scanWordStepProg : Prog :=
  let getW : Prog := .fst
  let getAcc : Prog := .comp .fst .snd
  let getInp : Prog := .comp .snd .snd
  let getCnt : Prog := .comp .fst getAcc
  let getWit : Prog := .comp .snd getAcc
  let getN : Prog := .comp .fst (.comp .fst getInp)
  let getI : Prog := .comp .snd (.comp .fst getInp)
  let getTbl : Prog := .comp .snd (.comp .snd getInp)
  let getY : Prog := .comp .padToLen (.pair getN getW)
  let getBudget : Prog := .comp (.arith .pow2) getN
  let simOut : Prog := .univSim getI getY getBudget
  let isAcc : Prog := .comp .eqPair (.pair simOut (.const [true, true]))
  let nextCnt : Prog := .comp (.arith .add) (.pair getCnt (.const [true]))
  let twoN : Prog := .comp (.arith .add) (.pair getN getN)
  let lookupY : Prog := .comp tableLookupProg (.pair twoN (.pair getTbl getY))
  let nextWit : Prog :=
    .cond (.comp .isNil getWit)
      (.cond (.comp .isNil lookupY) (.comp (.cons true) getY) (.const []))
      getWit
  .cond isAcc (.pair nextCnt nextWit) getAcc

/-- Concrete `Prog` realizing a single greedy stage `scanReqSpec n i b tbl`.
Input: `pairWord (pairWord (wordOfNat n) (wordOfNat i)) (pairWord [b] (encodeTable tbl))`. -/
def scanReqProg : Prog :=
  let getN : Prog := .comp .fst .fst
  let getB : Prog := .comp .fst .snd
  let getTbl : Prog := .comp .snd .snd
  let pow2N : Prog := .comp (.arith .pow2) getN
  let twoN1 : Prog :=
    .comp (.arith .add) (.pair (.comp (.arith .add) (.pair getN getN)) (.const [true]))
  let scanRes : Prog := .foldNat pow2N (.pair (.const []) (.const [])) scanWordStepProg
  let resCnt : Prog := .comp .fst scanRes
  let resWit : Prog := .comp .snd scanRes
  let hasEnough : Prog := .comp (.arith .le) (.pair twoN1 resCnt)
  let negB : Prog := .cond getB (.const [false]) (.const [true])
  let newEntry : Prog := .pair (.comp .tail resWit) negB
  .cond hasEnough
    (.cond (.comp .isNil resWit) getTbl (.pair newEntry getTbl))
    getTbl

/-- Binary encoding of `(count, witOpt)` used by `scanWordStepProg`. -/
def encodeScanState (st : Nat × Option Word) : Word :=
  pairWord (wordOfNat st.1) (match st.2 with | none => [] | some y => true :: y)

/-- Pure step function matching `scanWordStepProg`. -/
def scanWordStepFn (n i : Nat) (tbl : Table) (w : Nat) (acc _ : Word) : Word :=
  let pr := unpairWord acc
  let y := fixedBits n w
  if simAccepts i n y then
    let nextCnt := wordOfNat (natOfWord pr.1 + 1)
    let nextWit :=
      if pr.2.isEmpty then
        if (tableLookup tbl y).isNone then true :: y else []
      else pr.2
    pairWord nextCnt nextWit
  else acc

/-- `scanWordStepFn` commutes with `encodeScanState` and `scanWordStep`. -/
theorem scanWordStepFn_encode (n i : Nat) (tbl : Table) (w : Nat) (st : Nat × Option Word)
    (inp : Word) :
    scanWordStepFn n i tbl w (encodeScanState st) inp =
      encodeScanState (scanWordStep n i tbl w st) := by
  unfold scanWordStepFn scanWordStep encodeScanState
  simp only [unpairWord_pairWord, natOfWord_wordOfNat]
  cases h : simAccepts i n (fixedBits n w) with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      cases h2 : st.2 with
      | none =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          cases (tableLookup tbl (fixedBits n w)).isNone <;> rfl
      | some w0 => simp

/-- `foldSpec` of `scanWordStepFn` commutes with `encodeScanState` and `scanWordLoop`. -/
theorem foldSpec_scanWordStepFn (n i : Nat) (tbl : Table) (inp : Word) :
    ∀ (rem idx : Nat) (st : Nat × Option Word),
      foldSpec (scanWordStepFn n i tbl) inp idx rem (encodeScanState st) =
        encodeScanState (scanWordLoop n i tbl idx rem st) := by
  intro rem
  induction rem with
  | zero => intro idx st; rfl
  | succ rem' ih =>
      intro idx st
      simp only [foldSpec_succ, scanWordLoop, scanWordStepFn_encode]
      exact ih (idx + 1) (scanWordStep n i tbl idx st)

/-- Exponential growth helper: `(n + 1) ^ 3 ≤ 2 ^ (3 * n + 3)` for all `n`. -/
private theorem poly_cube_le_two_pow (n : Nat) :
    (n + 1) ^ 3 ≤ 2 ^ (3 * n + 3) := by
  have h1 : ∀ m : Nat, m ≤ 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
        omega
  calc
    (n + 1) ^ 3 ≤ (2 ^ (n + 1)) ^ 3 := Nat.pow_le_pow_left (h1 (n + 1)) 3
    _ = 2 ^ ((n + 1) * 3) := by rw [← Nat.pow_mul]
    _ = 2 ^ (3 * n + 3) := by ring_nf

/-- Standalone step-body evaluation lemma for `scanWordStepProg` using normalized 1-term
intermediate fuel bounds to keep elaboration instantaneous. -/
private theorem scanWordStepProg_eval
    {n i w : Nat} {b : Bool} {tbl : Table} {st : Nat × Option Word}
    (hi : i < n) (hw : w < 2 ^ n) (htbl_len : tbl.length ≤ 2 * n)
    (hkeys : ∀ kv ∈ tbl, kv.1.length = n)
    (hst1 : st.1 ≤ w) (hst2 : ∀ y, st.2 = some y → y.length = n) :
    let inp := pairWord (pairWord (wordOfNat n) (wordOfNat i)) (pairWord [b] (encodeTable tbl))
    let acc := encodeScanState st
    let arg := pairWord (wordOfNat w) (pairWord acc inp)
    evalOut scanWordStepProg arg (10 * 2 ^ n + 50000 * (n + 1) ^ 3) =
      some (scanWordStepFn n i tbl w acc inp) := by
  intro inp acc arg
  set M := (n + 1) ^ 2
  set C := (n + 1) ^ 3
  have hM_ge : n + 1 ≤ M := Nat.le_self_pow (by omega) (n + 1)
  have hC_ge : M ≤ C := by
    dsimp only [M, C]
    have : (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
    nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hn_len : (wordOfNat n).length ≤ n := wordOfNat_length_le n
  have hi_len : (wordOfNat i).length ≤ n := le_trans (wordOfNat_length_le i) (by omega)
  have hw_len : (wordOfNat w).length ≤ n := wordOfNat_length_le_of_lt_two_pow hw
  have hcnt_len : (wordOfNat st.1).length ≤ n := wordOfNat_length_le_of_lt_two_pow (by omega)
  let witW0 : Word := match st.2 with | none => [] | some y => true :: y
  have hwit_len : witW0.length ≤ n + 1 := by
    dsimp only [witW0]
    cases h2 : st.2 with
    | none => simp
    | some y => simp [hst2 y h2]
  have het_len : (encodeTable tbl).length ≤ 10 * M := by
    have h1 := le_trans (encodeTable_length_le n tbl hkeys) (Nat.mul_le_mul_right _ htbl_len)
    have h2 : 2 * n * (4 * n + 6) ≤ 10 * M := by dsimp only [M]; nlinarith
    omega
  have hinp_le : inp.length ≤ 25 * M := by
    simp only [inp, pairWord_length, List.length_singleton]; omega
  have hacc_le : acc.length ≤ 4 * M := by
    change (pairWord (wordOfNat st.1) witW0).length ≤ 4 * M
    rw [pairWord_length]; omega
  have hpa_le : (pairWord acc inp).length ≤ 35 * M := by simp only [pairWord_length]; omega
  have harg_le : arg.length ≤ 40 * M := by simp only [arg, pairWord_length]; omega
  -- Normalize all leaf extractions to clean multiples of `M`.
  have hgetW : evalOut .fst arg (45 * M) = some (wordOfNat w) :=
    evalOut_mono (by omega)
      (show evalOut .fst arg (arg.length + 1) = some (wordOfNat w) by
        unfold evalOut; simp [evalSteps, spendFuel, arg])
  have hsndA : evalOut .snd arg (45 * M) = some (pairWord acc inp) :=
    evalOut_mono (by omega)
      (show evalOut .snd arg (arg.length + 1) = some (pairWord acc inp) by
        unfold evalOut; simp [evalSteps, spendFuel, arg])
  have hgetAcc : evalOut (.comp .fst .snd) arg (90 * M) = some acc :=
    evalOut_mono (by omega) (evalOut_comp hsndA
      (show evalOut .fst (pairWord acc inp) ((pairWord acc inp).length + 1) = some acc by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetInp : evalOut (.comp .snd .snd) arg (90 * M) = some inp :=
    evalOut_mono (by omega) (evalOut_comp hsndA
      (show evalOut .snd (pairWord acc inp) ((pairWord acc inp).length + 1) = some inp by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetCnt : evalOut (.comp .fst (.comp .fst .snd)) arg (100 * M) = some (wordOfNat st.1) :=
    evalOut_mono (by omega) (evalOut_comp hgetAcc
      (show evalOut .fst acc (acc.length + 1) = some (wordOfNat st.1) by
        unfold evalOut; simp [evalSteps, spendFuel, acc, encodeScanState]))
  let witW := match st.2 with | none => [] | some y => true :: y
  have hgetWit : evalOut (.comp .snd (.comp .fst .snd)) arg (100 * M) = some witW :=
    evalOut_mono (by omega) (evalOut_comp hgetAcc
      (show evalOut .snd acc (acc.length + 1) = some witW by
        unfold evalOut; simp [evalSteps, spendFuel, acc, encodeScanState, witW]))
  have hfstI : evalOut (.comp .fst (.comp .snd .snd)) arg (120 * M) =
      some (pairWord (wordOfNat n) (wordOfNat i)) :=
    evalOut_mono (by omega) (evalOut_comp hgetInp
      (show evalOut .fst inp (inp.length + 1) = some (pairWord (wordOfNat n) (wordOfNat i)) by
        unfold evalOut; simp [evalSteps, spendFuel, inp]))
  have hsndI : evalOut (.comp .snd (.comp .snd .snd)) arg (120 * M) =
      some (pairWord [b] (encodeTable tbl)) :=
    evalOut_mono (by omega) (evalOut_comp hgetInp
      (show evalOut .snd inp (inp.length + 1) = some (pairWord [b] (encodeTable tbl)) by
        unfold evalOut; simp [evalSteps, spendFuel, inp]))
  have hgetN : evalOut (.comp .fst (.comp .fst (.comp .snd .snd))) arg (130 * M) =
      some (wordOfNat n) :=
    evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_comp hfstI
      (show evalOut .fst (pairWord (wordOfNat n) (wordOfNat i))
          ((pairWord (wordOfNat n) (wordOfNat i)).length + 1) = some (wordOfNat n) by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetI : evalOut (.comp .snd (.comp .fst (.comp .snd .snd))) arg (130 * M) =
      some (wordOfNat i) :=
    evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_comp hfstI
      (show evalOut .snd (pairWord (wordOfNat n) (wordOfNat i))
          ((pairWord (wordOfNat n) (wordOfNat i)).length + 1) = some (wordOfNat i) by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetTbl : evalOut (.comp .snd (.comp .snd (.comp .snd .snd))) arg (140 * M) =
      some (encodeTable tbl) :=
    evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega) (evalOut_comp hsndI
      (show evalOut .snd (pairWord [b] (encodeTable tbl))
          ((pairWord [b] (encodeTable tbl)).length + 1) = some (encodeTable tbl) by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetY :
      evalOut (.comp .padToLen (.pair (.comp .fst (.comp .fst (.comp .snd .snd))) .fst))
        arg (200 * M) = some (fixedBits n w) :=
    evalOut_mono (by simp only [pairWord_length]; omega)
      (evalOut_comp (evalOut_pair hgetN hgetW)
        (show evalOut .padToLen (pairWord (wordOfNat n) (wordOfNat w))
            (n + (pairWord (wordOfNat n) (wordOfNat w)).length + 1) = some (fixedBits n w) by
          unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetBudget :
      evalOut (.comp (.arith .pow2) (.comp .fst (.comp .fst (.comp .snd .snd)))) arg (140 * M) =
        some (wordOfNat (2 ^ n)) :=
    evalOut_mono (by omega) (evalOut_comp hgetN
      (show evalOut (.arith .pow2) (wordOfNat n) (n + (wordOfNat n).length + 2) =
          some (wordOfNat (2 ^ n)) by
        unfold evalOut; simp [evalSteps, evalArith, spendFuel]))
  -- Evaluate `univSim` via `evalOut_univSim`!
  let simOutVal : Word :=
    match decodeProg i with
    | none => []
    | some q => match evalOut q (fixedBits n w) (2 ^ n) with
      | none => []
      | some res => true :: res
  have hsimOut :
      evalOut
        (.univSim (.comp .snd (.comp .fst (.comp .snd .snd)))
          (.comp .padToLen (.pair (.comp .fst (.comp .fst (.comp .snd .snd))) .fst))
          (.comp (.arith .pow2) (.comp .fst (.comp .fst (.comp .snd .snd)))))
        arg (500 * M + 2 ^ n) = some simOutVal := by
    have hu := evalOut_univSim hgetI hgetY hgetBudget
    simp only [natOfWord_wordOfNat] at hu
    exact evalOut_mono (by omega) hu
  have hsim_len : simOutVal.length ≤ n + 2 ^ n + 1 := by
    dsimp only [simOutVal]
    cases decodeProg i with
    | none => simp
    | some q =>
        dsimp only
        cases hq : evalOut q (fixedBits n w) (2 ^ n) with
        | none => simp
        | some res =>
            have hl := evalOut_length_le hq
            rw [fixedBits_length] at hl
            simp only [List.length_cons]; omega
  have hsimOut_eq : decide (simOutVal = [true, true]) = simAccepts i n (fixedBits n w) := by
    dsimp only [simOutVal]
    unfold simAccepts
    have haux : ∀ o : Option Prog,
        decide ((match o with
          | none => []
          | some q => match evalOut q (fixedBits n w) (2 ^ n) with
            | none => []
            | some res => true :: res) = [true, true]) =
        (match o with
          | none => false
          | some q => evalOut q (fixedBits n w) (2 ^ n) == some [true]) := by
      intro o
      cases o with
      | none => rfl
      | some q =>
          dsimp only
          have haux2 : ∀ r : Option Word,
              decide ((match r with | none => [] | some res => true :: res) = [true, true]) =
                (r == some [true]) := by
            intro r
            cases r with
            | none => rfl
            | some res =>
                cases res with
                | nil => rfl
                | cons b0 r0 => cases b0 <;> cases r0 <;> rfl
          exact haux2 (evalOut q (fixedBits n w) (2 ^ n))
    exact haux (decodeProg i)
  have hcTT : evalOut (.const [true, true]) arg 3 = some [true, true] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hisAcc :
      evalOut (.comp .eqPair (.pair
          (.univSim (.comp .snd (.comp .fst (.comp .snd .snd)))
            (.comp .padToLen (.pair (.comp .fst (.comp .fst (.comp .snd .snd))) .fst))
            (.comp (.arith .pow2) (.comp .fst (.comp .fst (.comp .snd .snd)))))
          (.const [true, true]))) arg (600 * M + 6 * 2 ^ n) =
        some [simAccepts i n (fixedBits n w)] := by
    have h1 := evalOut_comp (evalOut_pair hsimOut hcTT)
      (show evalOut .eqPair (pairWord simOutVal [true, true])
          ((pairWord simOutVal [true, true]).length + 1) =
          some [decide (simOutVal = [true, true])] by
        unfold evalOut; simp [evalSteps, spendFuel])
    rw [hsimOut_eq] at h1
    exact evalOut_mono (by simp only [pairWord_length, List.length_cons, List.length_nil]; omega) h1
  let pN : Prog := .comp .fst (.comp .fst (.comp .snd .snd))
  let pTbl : Prog := .comp .snd (.comp .snd (.comp .snd .snd))
  let pY : Prog := .comp .padToLen (.pair pN .fst)
  let pTwoN : Prog := .comp (.arith .add) (.pair pN pN)
  let pLook : Prog := .comp tableLookupProg (.pair pTwoN (.pair pTbl pY))
  let pInnerW : Prog := .cond (.comp .isNil pLook) (.comp (.cons true) pY) (.const [])
  let pNextW : Prog :=
    .cond (.comp .isNil (.comp .snd (.comp .fst .snd))) pInnerW (.comp .snd (.comp .fst .snd))
  let pNextC : Prog := .comp (.arith .add) (.pair (.comp .fst (.comp .fst .snd)) (.const [true]))
  cases haccB : simAccepts i n (fixedBits n w) with
  | false =>
      have hbr := evalOut_cond_false (pT := .pair pNextC pNextW)
        (by simpa [haccB] using hisAcc) (by simp) hgetAcc
      have hfn : scanWordStepFn n i tbl w acc inp = acc := by
        simp [scanWordStepFn, haccB]
      rw [hfn]
      exact evalOut_mono (by omega) hbr
  | true =>
      have hcT1 : evalOut (.const [true]) arg 2 = some [true] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hnextCnt : evalOut pNextC arg (120 * M) = some (wordOfNat (st.1 + 1)) :=
        evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega)
          (evalOut_comp (evalOut_pair hgetCnt hcT1)
            (show evalOut (.arith .add) (pairWord (wordOfNat st.1) [true])
                ((pairWord (wordOfNat st.1) [true]).length + 2) =
                some (wordOfNat (st.1 + 1)) by
              unfold evalOut; simp [evalSteps, evalArith, spendFuel, natOfWord]))
      have hisNilW : evalOut (.comp .isNil (.comp .snd (.comp .fst .snd))) arg (105 * M) =
          some [witW.isEmpty] :=
        evalOut_mono (by omega) (evalOut_comp hgetWit
          (show evalOut .isNil witW 1 = some [witW.isEmpty] by unfold evalOut; simp [evalSteps]))
      let nwVal := if witW.isEmpty then
        (if (tableLookup tbl (fixedBits n w)).isNone then true :: fixedBits n w else [])
        else witW
      have hnextWit : evalOut pNextW arg (40000 * C) = some nwVal := by
        cases hwitC : st.2 with
        | some w0 =>
            have hneW : witW = true :: w0 := by simp [witW, hwitC]
            have hbr := evalOut_cond_false (pT := pInnerW)
              (by simpa [hneW] using hisNilW) (by simp) hgetWit
            have hnw : nwVal = witW := by simp [nwVal, hneW]
            rw [hnw]
            exact evalOut_mono (by omega) hbr
        | none =>
            have hnilW : witW = [] := by simp [witW, hwitC]
            have htwoN : evalOut pTwoN arg (280 * M) = some (wordOfNat (2 * n)) :=
              evalOut_mono (by simp only [pairWord_length]; omega)
                (evalOut_comp (evalOut_pair hgetN hgetN)
                  (show evalOut (.arith .add) (pairWord (wordOfNat n) (wordOfNat n))
                      ((pairWord (wordOfNat n) (wordOfNat n)).length + 2) =
                      some (wordOfNat (2 * n)) by
                    unfold evalOut
                    simp [evalSteps, evalArith, spendFuel, show n + n = 2 * n by omega]))
            have h2n_len : (wordOfNat (2 * n)).length ≤ 2 * n := wordOfNat_length_le (2 * n)
            have hlook_len :
                (pairWord (wordOfNat (2 * n)) (pairWord (encodeTable tbl) (fixedBits n w))).length + 1 ≤
                  30 * M := by
              simp only [pairWord_length, fixedBits_length]; omega
            have hlook_cost :
                300 * (2 * n + 1) *
                  ((pairWord (wordOfNat (2 * n)) (pairWord (encodeTable tbl) (fixedBits n w))).length + 1) ≤
                  20000 * C := by
              have h1 : 300 * (2 * n + 1) *
                  ((pairWord (wordOfNat (2 * n)) (pairWord (encodeTable tbl) (fixedBits n w))).length + 1) ≤
                  300 * (2 * (n + 1)) * (30 * M) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 300 (by omega)) hlook_len
              have h2 : 300 * (2 * (n + 1)) * (30 * M) = 18000 * C := by dsimp only [M, C]; ring
              omega
            let lookRes := match tableLookup tbl (fixedBits n w) with | none => [] | some v => [v]
            have hlookOut : evalOut pLook arg (25000 * C) = some lookRes := by
              have h1 := evalOut_comp (evalOut_pair htwoN (evalOut_pair hgetTbl hgetY))
                (tableLookupProg_eval (2 * n) tbl (fixedBits n w) htbl_len)
              have hpairTY_len : (pairWord (encodeTable tbl) (fixedBits n w)).length ≤ 25 * M := by
                simp only [pairWord_length, fixedBits_length]; omega
              have hle_look :
                  (280 * M + (140 * M + 200 * M + (pairWord (encodeTable tbl) (fixedBits n w)).length + 1) +
                    (pairWord (wordOfNat (2 * n))
                      (pairWord (encodeTable tbl) (fixedBits n w))).length + 1) +
                  300 * (2 * n + 1) *
                    ((pairWord (wordOfNat (2 * n))
                      (pairWord (encodeTable tbl) (fixedBits n w))).length + 1) + 1 ≤
                  25000 * C := by
                linarith [hlook_len, hlook_cost, hpairTY_len, hC_ge, hM_pos]
              exact evalOut_mono hle_look h1
            have hisNilL : evalOut (.comp .isNil pLook) arg (25100 * C) = some [lookRes.isEmpty] :=
              evalOut_mono (by omega) (evalOut_comp hlookOut
                (show evalOut .isNil lookRes 1 = some [lookRes.isEmpty] by
                  unfold evalOut; simp [evalSteps]))
            have hinner : evalOut pInnerW arg (30000 * C) =
                some (if (tableLookup tbl (fixedBits n w)).isNone then true :: fixedBits n w else []) := by
              cases htl : tableLookup tbl (fixedBits n w) with
              | none =>
                  have hconsY : evalOut (.comp (.cons true) pY) arg (205 * M) =
                      some (true :: fixedBits n w) :=
                    evalOut_mono (by omega) (evalOut_comp hgetY
                      (show evalOut (.cons true) (fixedBits n w) 1 = some (true :: fixedBits n w) by
                        unfold evalOut; simp [evalSteps]))
                  have hbr := evalOut_cond_true (pF := .const [])
                    (by simpa [lookRes, htl] using hisNilL) rfl hconsY
                  simpa [htl] using evalOut_mono (by omega) hbr
              | some v =>
                  have hcNil' : evalOut (.const []) arg 1 = some [] := by
                    unfold evalOut; simp [evalSteps, spendFuel]
                  have hbr := evalOut_cond_false (pT := .comp (.cons true) pY)
                    (by simpa [lookRes, htl] using hisNilL) (by simp) hcNil'
                  simpa [htl] using evalOut_mono (by omega) hbr
            have hbr := evalOut_cond_true (pF := .comp .snd (.comp .fst .snd))
              (by simpa [hnilW] using hisNilW) rfl hinner
            have hnw : nwVal =
                if (tableLookup tbl (fixedBits n w)).isNone then true :: fixedBits n w else [] := by
              simp [nwVal, hnilW]
            rw [hnw]
            exact evalOut_mono (by omega) hbr
      have hcnt1_len : (wordOfNat (st.1 + 1)).length ≤ n + 1 := by
        apply wordOfNat_length_le_of_lt_two_pow
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        omega
      have hnw_len : nwVal.length ≤ n + 1 := by
        dsimp only [nwVal]
        split
        · split <;> [simp [fixedBits_length]; simp]
        · exact hwit_len
      have hpairOut : evalOut (.pair pNextC pNextW) arg (41000 * C) =
          some (pairWord (wordOfNat (st.1 + 1)) nwVal) :=
        evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_pair hnextCnt hnextWit)
      have hbr := evalOut_cond_true (pF := .comp .fst .snd)
        (by simpa [haccB] using hisAcc) rfl hpairOut
      have hfn_eq : scanWordStepFn n i tbl w acc inp = pairWord (wordOfNat (st.1 + 1)) nwVal := by
        unfold scanWordStepFn
        simp only [acc, encodeScanState, unpairWord_pairWord, haccB, ↓reduceIte,
          natOfWord_wordOfNat, witW, nwVal]
      rw [hfn_eq]
      exact evalOut_mono (by omega) hbr

/-- Correctness and exponential step bound for `scanReqProg`. -/
theorem scanReqProg_eval (n i : Nat) (b : Bool) (tbl : Table)
    (hi : i < n) (htbl_len : tbl.length ≤ 2 * n)
    (hkeys : ∀ kv ∈ tbl, kv.1.length = n) :
    let inp := pairWord (pairWord (wordOfNat n) (wordOfNat i)) (pairWord [b] (encodeTable tbl))
    evalOut scanReqProg inp (2 ^ (4 * n + 26)) =
      some (encodeTable (scanReqSpec n i b tbl)) := by
  intro inp
  set M := (n + 1) ^ 2
  set C := (n + 1) ^ 3
  have hM_ge : n + 1 ≤ M := Nat.le_self_pow (by omega) (n + 1)
  have hC_ge : M ≤ C := by
    dsimp only [M, C]
    have : (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
    nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hn_len : (wordOfNat n).length ≤ n := wordOfNat_length_le n
  have hi_len : (wordOfNat i).length ≤ n := le_trans (wordOfNat_length_le i) (by omega)
  have het_len : (encodeTable tbl).length ≤ 10 * M := by
    have h1 := le_trans (encodeTable_length_le n tbl hkeys) (Nat.mul_le_mul_right _ htbl_len)
    have h2 : 2 * n * (4 * n + 6) ≤ 10 * M := by dsimp only [M]; nlinarith
    omega
  have hinp_le : inp.length ≤ 25 * M := by
    simp only [inp, pairWord_length, List.length_singleton]; omega
  have hfst : evalOut .fst inp (30 * M) = some (pairWord (wordOfNat n) (wordOfNat i)) :=
    evalOut_mono (by omega)
      (show evalOut .fst inp (inp.length + 1) = some (pairWord (wordOfNat n) (wordOfNat i)) by
        unfold evalOut; simp [evalSteps, spendFuel, inp])
  have hsnd : evalOut .snd inp (30 * M) = some (pairWord [b] (encodeTable tbl)) :=
    evalOut_mono (by omega)
      (show evalOut .snd inp (inp.length + 1) = some (pairWord [b] (encodeTable tbl)) by
        unfold evalOut; simp [evalSteps, spendFuel, inp])
  have hgetN : evalOut (.comp .fst .fst) inp (40 * M) = some (wordOfNat n) :=
    evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_comp hfst
      (show evalOut .fst (pairWord (wordOfNat n) (wordOfNat i))
          ((pairWord (wordOfNat n) (wordOfNat i)).length + 1) = some (wordOfNat n) by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetB : evalOut (.comp .fst .snd) inp (50 * M) = some [b] :=
    evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega) (evalOut_comp hsnd
      (show evalOut .fst (pairWord [b] (encodeTable tbl))
          ((pairWord [b] (encodeTable tbl)).length + 1) = some [b] by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hgetTbl : evalOut (.comp .snd .snd) inp (50 * M) = some (encodeTable tbl) :=
    evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega) (evalOut_comp hsnd
      (show evalOut .snd (pairWord [b] (encodeTable tbl))
          ((pairWord [b] (encodeTable tbl)).length + 1) = some (encodeTable tbl) by
        unfold evalOut; simp [evalSteps, spendFuel]))
  have hpow2N : evalOut (.comp (.arith .pow2) (.comp .fst .fst)) inp (45 * M) =
      some (wordOfNat (2 ^ n)) :=
    evalOut_mono (by omega) (evalOut_comp hgetN
      (show evalOut (.arith .pow2) (wordOfNat n) (n + (wordOfNat n).length + 2) =
          some (wordOfNat (2 ^ n)) by
        unfold evalOut; simp [evalSteps, evalArith, spendFuel]))
  have hinit0 : evalOut (.pair (.const []) (.const [])) inp 5 = some (pairWord [] []) :=
    evalOut_mono (by simp [pairWord_length]) (evalOut_pair
      (show evalOut (.const []) inp 1 = some [] by unfold evalOut; simp [evalSteps, spendFuel])
      (show evalOut (.const []) inp 1 = some [] by unfold evalOut; simp [evalSteps, spendFuel]))
  let argB := 40 * M
  let stepC := 10 * 2 ^ n + 50000 * C
  let Inv : Nat → Word → Prop := fun k acc =>
    ∃ st : Nat × Option Word,
      st.1 ≤ k ∧ (∀ y, st.2 = some y → y.length = n) ∧ acc = encodeScanState st
  have hinit_enc : encodeScanState (0, none) = pairWord [] [] := by
    simp [encodeScanState]
  have hfold_raw := evalOut_foldNat_of_spec (stepFn := scanWordStepFn n i tbl) (Inv := Inv)
    (argBound := argB) (stepCost := stepC)
    hpow2N hinit0 ⟨(0, none), le_rfl, (fun _ h => by cases h), hinit_enc.symm⟩
    (fun w acc hw ⟨st, hst1, hst2, hacc_eq⟩ => by
      rw [natOfWord_wordOfNat] at hw
      subst hacc_eq
      have hw_len : (wordOfNat w).length ≤ n := wordOfNat_length_le_of_lt_two_pow hw
      have hcnt_len : (wordOfNat st.1).length ≤ n := wordOfNat_length_le_of_lt_two_pow (by omega)
      let witW1 : Word := match st.2 with | none => [] | some y => true :: y
      have hwit_len : witW1.length ≤ n + 1 := by
        dsimp only [witW1]
        cases h2 : st.2 with
        | none => simp
        | some y => simp [hst2 y h2]
      have harg_le : (pairWord (wordOfNat w) (pairWord (encodeScanState st) inp)).length ≤ argB := by
        change (pairWord (wordOfNat w)
          (pairWord (pairWord (wordOfNat st.1) witW1) inp)).length ≤ argB
        simp only [argB, pairWord_length]; omega
      refine ⟨harg_le, scanWordStepProg_eval hi hw htbl_len hkeys hst1 hst2, ?_⟩
      refine ⟨scanWordStep n i tbl w st, ?_, ?_, scanWordStepFn_encode n i tbl w st inp⟩
      · unfold scanWordStep
        cases haccB : simAccepts i n (fixedBits n w) <;> simp [haccB] <;> omega
      · intro y hy
        unfold scanWordStep at hy
        by_cases hacc : simAccepts i n (fixedBits n w) = true
        · simp only [hacc, ↓reduceIte] at hy
          cases h2 : st.2 with
          | some w0 => rw [h2] at hy; simp only [Option.some.injEq] at hy; subst hy; exact hst2 w0 h2
          | none =>
              rw [h2] at hy
              by_cases hnone : (tableLookup tbl (fixedBits n w)).isNone = true
              · simp only [hnone, ↓reduceIte, Option.some.injEq] at hy
                subst hy; exact fixedBits_length n w
              · simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hy; cases hy
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hy; exact hst2 y hy)
  rw [natOfWord_wordOfNat] at hfold_raw
  have hfold_eq :
      foldSpec (scanWordStepFn n i tbl) inp 0 (2 ^ n) (pairWord [] []) =
        encodeScanState (scanWordLoop n i tbl 0 (2 ^ n) (0, none)) := by
    rw [← hinit_enc]
    exact foldSpec_scanWordStepFn n i tbl inp (2 ^ n) 0 (0, none)
  rw [hfold_eq] at hfold_raw
  set finalSt := scanWordLoop n i tbl 0 (2 ^ n) (0, none)
  have hcube_pow : C ≤ 2 ^ (3 * n + 3) := poly_cube_le_two_pow n
  have hfoldF_le : 45 * M + 5 + 2 ^ n * (argB + stepC + 1) + 1 ≤ 2 ^ (4 * n + 20) := by
    have hpow_mul : 2 ^ n * 2 ^ (3 * n + 3) = 2 ^ (4 * n + 3) := by rw [← Nat.pow_add]; ring_nf
    have hpow_sq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← Nat.pow_add]; ring_nf
    have h2n_le : 2 ^ (2 * n) ≤ 2 ^ (4 * n + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4n20 : 2 ^ (4 * n + 20) = 131072 * 2 ^ (4 * n + 3) := by
      rw [show 4 * n + 20 = (4 * n + 3) + 17 by omega, Nat.pow_add]; ring
    have hC_le_4n : C ≤ 2 ^ (4 * n + 3) :=
      le_trans hcube_pow (Nat.pow_le_pow_right (by omega) (by omega))
    have hargStep : argB + stepC + 1 ≤ 10 * 2 ^ n + 50100 * C := by dsimp only [argB, stepC]; omega
    have hprod : 2 ^ n * (argB + stepC + 1) ≤ 50110 * 2 ^ (4 * n + 3) := by
      calc
        2 ^ n * (argB + stepC + 1)
            ≤ 2 ^ n * (10 * 2 ^ n + 50100 * C) := Nat.mul_le_mul_left _ hargStep
        _ = 10 * (2 ^ n * 2 ^ n) + 50100 * (2 ^ n * C) := by ring
        _ ≤ 10 * 2 ^ (4 * n + 3) + 50100 * (2 ^ n * 2 ^ (3 * n + 3)) := by
            have := Nat.mul_le_mul_left (2 ^ n) hcube_pow
            omega
        _ = 50110 * 2 ^ (4 * n + 3) := by rw [hpow_mul]; ring
    omega
  have hfold :
      evalOut (.foldNat (.comp (.arith .pow2) (.comp .fst .fst))
        (.pair (.const []) (.const [])) scanWordStepProg) inp (2 ^ (4 * n + 20)) =
        some (encodeScanState finalSt) :=
    evalOut_mono hfoldF_le hfold_raw
  have hst_inv := scanWordLoop_inv n i tbl (2 ^ n) 0 (0, none) (fun _ h => by cases h)
  have hcnt_le : finalSt.1 ≤ 2 ^ n := by
    have h1 := hst_inv.1
    have h2 : ((Finset.range (2 ^ n)).filter
        (fun d => simAccepts i n (fixedBits n (0 + d)) = true)).card ≤ 2 ^ n :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    dsimp only [finalSt]; omega
  have hfcnt_len : (wordOfNat finalSt.1).length ≤ n + 1 := by
    apply wordOfNat_length_le_of_lt_two_pow
    have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  let finalWitW : Word := match finalSt.2 with | none => [] | some y => true :: y
  have hfwit_len : finalWitW.length ≤ n + 1 := by
    dsimp only [finalWitW]
    cases h2 : finalSt.2 with
    | none => simp
    | some y => simp [(hst_inv.2.1 y h2).1]
  have hfs_len : (encodeScanState finalSt).length ≤ 4 * M := by
    change (pairWord (wordOfNat finalSt.1) finalWitW).length ≤ 4 * M
    rw [pairWord_length]; omega
  have hC20 : C ≤ 2 ^ (4 * n + 20) :=
    le_trans hcube_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hM20 : M ≤ 2 ^ (4 * n + 20) := le_trans hC_ge hC20
  have h2n1_len : (wordOfNat (2 * n + 1)).length ≤ 2 * n + 1 := wordOfNat_length_le (2 * n + 1)
  have h4n26 : 2 ^ (4 * n + 26) = 64 * 2 ^ (4 * n + 20) := by
    rw [show 4 * n + 26 = (4 * n + 20) + 6 by omega, Nat.pow_add]; ring
  have htwoN :
      evalOut (.comp (.arith .add) (.pair (.comp .fst .fst) (.comp .fst .fst))) inp (100 * M) =
        some (wordOfNat (2 * n)) :=
    evalOut_mono (by simp only [pairWord_length]; omega)
      (evalOut_comp (evalOut_pair hgetN hgetN)
        (show evalOut (.arith .add) (pairWord (wordOfNat n) (wordOfNat n))
            ((pairWord (wordOfNat n) (wordOfNat n)).length + 2) = some (wordOfNat (2 * n)) by
          unfold evalOut; simp [evalSteps, evalArith, spendFuel, show n + n = 2 * n by omega]))
  have hcT : evalOut (.const [true]) inp 2 = some [true] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have htwoN1 :
      evalOut (.comp (.arith .add)
          (.pair (.comp (.arith .add) (.pair (.comp .fst .fst) (.comp .fst .fst))) (.const [true])))
        inp (120 * M) = some (wordOfNat (2 * n + 1)) := by
    have h2n_l : (wordOfNat (2 * n)).length ≤ 2 * n := wordOfNat_length_le (2 * n)
    exact evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega)
      (evalOut_comp (evalOut_pair htwoN hcT)
        (show evalOut (.arith .add) (pairWord (wordOfNat (2 * n)) [true])
            ((pairWord (wordOfNat (2 * n)) [true]).length + 2) = some (wordOfNat (2 * n + 1)) by
          unfold evalOut; simp [evalSteps, evalArith, spendFuel, natOfWord]))
  have hresCnt :
      evalOut (.comp .fst (.foldNat (.comp (.arith .pow2) (.comp .fst .fst))
        (.pair (.const []) (.const [])) scanWordStepProg)) inp (2 * 2 ^ (4 * n + 20)) =
        some (wordOfNat finalSt.1) := by
    have h1 := evalOut_comp hfold
      (show evalOut .fst (encodeScanState finalSt) ((encodeScanState finalSt).length + 1) =
          some (wordOfNat finalSt.1) by
        unfold evalOut; simp [evalSteps, spendFuel, encodeScanState])
    have h4M : 4 * M + 2 ≤ 2 ^ (4 * n + 20) := by
      have : 2 ^ (4 * n + 20) = 131072 * 2 ^ (4 * n + 3) := by
        rw [show 4 * n + 20 = (4 * n + 3) + 17 by omega, Nat.pow_add]; ring
      have : M ≤ 2 ^ (4 * n + 3) := le_trans hC_ge (le_trans hcube_pow (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    exact evalOut_mono (by omega) h1
  have hresWit :
      evalOut (.comp .snd (.foldNat (.comp (.arith .pow2) (.comp .fst .fst))
        (.pair (.const []) (.const [])) scanWordStepProg)) inp (2 * 2 ^ (4 * n + 20)) =
        some finalWitW := by
    have h1 := evalOut_comp hfold
      (show evalOut .snd (encodeScanState finalSt) ((encodeScanState finalSt).length + 1) =
          some finalWitW by
        unfold evalOut; simp [evalSteps, spendFuel, encodeScanState, finalWitW])
    have h4M : 4 * M + 2 ≤ 2 ^ (4 * n + 20) := by
      have : 2 ^ (4 * n + 20) = 131072 * 2 ^ (4 * n + 3) := by
        rw [show 4 * n + 20 = (4 * n + 3) + 17 by omega, Nat.pow_add]; ring
      have : M ≤ 2 ^ (4 * n + 3) := le_trans hC_ge (le_trans hcube_pow (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    exact evalOut_mono (by omega) h1
  have h1000M : 1000 * M ≤ 2 ^ (4 * n + 20) := by
    have : 2 ^ (4 * n + 20) = 131072 * 2 ^ (4 * n + 3) := by
      rw [show 4 * n + 20 = (4 * n + 3) + 17 by omega, Nat.pow_add]; ring
    have : M ≤ 2 ^ (4 * n + 3) := le_trans hC_ge (le_trans hcube_pow (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  have hhasEnough :
      evalOut (.comp (.arith .le)
        (.pair (.comp (.arith .add)
            (.pair (.comp (.arith .add) (.pair (.comp .fst .fst) (.comp .fst .fst))) (.const [true])))
          (.comp .fst (.foldNat (.comp (.arith .pow2) (.comp .fst .fst))
            (.pair (.const []) (.const [])) scanWordStepProg))))
        inp (4 * 2 ^ (4 * n + 20)) = some [decide (2 * n + 1 ≤ finalSt.1)] :=
    evalOut_mono (by simp only [pairWord_length]; omega)
      (evalOut_comp (evalOut_pair htwoN1 hresCnt)
        (show evalOut (.arith .le) (pairWord (wordOfNat (2 * n + 1)) (wordOfNat finalSt.1))
            ((pairWord (wordOfNat (2 * n + 1)) (wordOfNat finalSt.1)).length + 2) =
            some [decide (2 * n + 1 ≤ finalSt.1)] by
          unfold evalOut; simp [evalSteps, evalArith, spendFuel]))
  let pScanRes : Prog := .foldNat (.comp (.arith .pow2) (.comp .fst .fst))
    (.pair (.const []) (.const [])) scanWordStepProg
  let pNewEntry : Prog := .pair (.comp .tail (.comp .snd pScanRes))
    (.cond (.comp .fst .snd) (.const [false]) (.const [true]))
  by_cases hge : 2 * n + 1 ≤ finalSt.1
  · have hhas' : evalOut (.comp (.arith .le)
        (.pair (.comp (.arith .add)
            (.pair (.comp (.arith .add) (.pair (.comp .fst .fst) (.comp .fst .fst))) (.const [true])))
          (.comp .fst pScanRes))) inp (4 * 2 ^ (4 * n + 20)) = some [true] := by
      simpa [hge] using hhasEnough
    have hisNilRW := evalOut_comp hresWit
      (show evalOut .isNil finalWitW 1 = some [finalWitW.isEmpty] by unfold evalOut; simp [evalSteps])
    cases h2 : finalSt.2 with
    | none =>
        have hfnil : finalWitW = [] := by simp [finalWitW, h2]
        have hbr2 := evalOut_cond_true (pF := .pair pNewEntry (.comp .snd .snd))
          (by simpa [hfnil] using hisNilRW) rfl hgetTbl
        have hbr1 := evalOut_cond_true (pF := .comp .snd .snd) hhas' rfl hbr2
        have hspec : scanReqSpec n i b tbl = tbl := by
          unfold scanReqSpec; dsimp only; simp [finalSt, hge, h2]
        rw [hspec]
        exact evalOut_mono (by omega) hbr1
    | some y =>
        have hfsome : finalWitW = true :: y := by simp [finalWitW, h2]
        have hylen : y.length = n := (hst_inv.2.1 y h2).1
        have htailY := evalOut_comp (by simpa [hfsome] using hresWit)
          (show evalOut .tail (true :: y) 1 = some y by unfold evalOut; simp [evalSteps])
        have hnegB : evalOut (.cond (.comp .fst .snd) (.const [false]) (.const [true])) inp
            (55 * M) = some [!b] := by
          cases b with
          | true =>
              exact evalOut_mono (by omega) (evalOut_cond_true (pF := .const [true]) hgetB rfl
                (show evalOut (.const [false]) inp 2 = some [false] by
                  unfold evalOut; simp [evalSteps, spendFuel]))
          | false =>
              exact evalOut_mono (by omega) (evalOut_cond_false (pT := .const [false]) hgetB (by simp)
                (show evalOut (.const [true]) inp 2 = some [true] by
                  unfold evalOut; simp [evalSteps, spendFuel]))
        have hnewTbl := evalOut_pair (evalOut_pair htailY hnegB) hgetTbl
        have hbr2 := evalOut_cond_false (pT := .comp .snd .snd)
          (by simpa [hfsome] using hisNilRW) (by simp) hnewTbl
        have hbr1 := evalOut_cond_true (pF := .comp .snd .snd) hhas' rfl hbr2
        have hspec : scanReqSpec n i b tbl = (y, !b) :: tbl := by
          unfold scanReqSpec; dsimp only; simp [finalSt, hge, h2]
        rw [hspec, encodeTable]
        exact evalOut_mono (by simp only [pairWord_length, List.length_singleton, hylen]; omega) hbr1
  · have hhas' : evalOut (.comp (.arith .le)
        (.pair (.comp (.arith .add)
            (.pair (.comp (.arith .add) (.pair (.comp .fst .fst) (.comp .fst .fst))) (.const [true])))
          (.comp .fst pScanRes))) inp (4 * 2 ^ (4 * n + 20)) = some [false] := by
      simpa [hge] using hhasEnough
    have hbr := evalOut_cond_false
      (pT := .cond (.comp .isNil (.comp .snd pScanRes)) (.comp .snd .snd)
        (.pair pNewEntry (.comp .snd .snd)))
      hhas' (by simp) hgetTbl
    have hspec : scanReqSpec n i b tbl = tbl := by
      unfold scanReqSpec; dsimp only; simp [finalSt, hge]
    rw [hspec]
    exact evalOut_mono (by omega) hbr

/-- Outer step program for `expBiImmuneProg`: given `pairWord (wordOfNat k) (pairWord tblWord x)`,
runs `scanReqProg` for polarity `false` then polarity `true` at code `k` and length `n = x.length`. -/
def expOuterStepProg : Prog :=
  let getK : Prog := .fst
  let getTbl : Prog := .comp .fst .snd
  let getX : Prog := .comp .snd .snd
  let getN : Prog := .comp .len getX
  let pairNK : Prog := .pair getN getK
  let tbl1 : Prog := .comp scanReqProg (.pair pairNK (.pair (.const [false]) getTbl))
  .comp scanReqProg (.pair pairNK (.pair (.const [true]) tbl1))

/-- Concrete exponential-time `Prog` deciding `expBiImmuneLang`. -/
def expBiImmuneProg : Prog :=
  let finalTbl : Prog := .foldNat .len (.const []) expOuterStepProg
  let twoN : Prog := .comp (.arith .add) (.pair .len .len)
  normBoolProg (.comp tableLookupProg (.pair twoN (.pair finalTbl .id)))

/-- `expBiImmuneLang` lies in `InEXP` with explicit `expClock 50 1` budget (`2 ^ (50 * (n + 1))`). -/
theorem expBiImmuneLang_inEXP : InEXP expBiImmuneLang := by
  refine ⟨expBiImmuneProg, 50, 1, fun x => ?_⟩
  let n := x.length
  set M := (n + 1) ^ 2
  set C := (n + 1) ^ 3
  have hM_ge : n + 1 ≤ M := Nat.le_self_pow (by omega) (n + 1)
  have hC_ge : M ≤ C := by
    dsimp only [M, C]
    have : (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
    nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hlenX : evalOut .len x (n + 1) = some (wordOfNat n) := by
    unfold evalOut; simp [evalSteps, spendFuel, n]
  have hcNil : evalOut (.const []) x 1 = some [] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hn_len : (wordOfNat n).length ≤ n := wordOfNat_length_le n
  let stepFn : Nat → Word → Word → Word := fun k _ _ =>
    encodeTable (expBiImmuneTableAux n (k + 1))
  let Inv : Nat → Word → Prop := fun k acc => acc = encodeTable (expBiImmuneTableAux n k)
  let argB := 40 * M
  let stepC := 4 * 2 ^ (4 * n + 26)
  have hcube_pow : C ≤ 2 ^ (3 * n + 3) := poly_cube_le_two_pow n
  have h1000C : 1000 * C ≤ 2 ^ (4 * n + 26) := by
    have h23 : 2 ^ (4 * n + 26) = 2 ^ (n + 23) * 2 ^ (3 * n + 3) := by
      rw [← Nat.pow_add]; ring_nf
    have h23_ge : 1000 ≤ 2 ^ (n + 23) :=
      le_trans (by decide : 1000 ≤ 2 ^ 23) (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul := Nat.mul_le_mul h23_ge hcube_pow
    omega
  have hfold := evalOut_foldNat_of_spec (stepFn := stepFn) (Inv := Inv)
    (argBound := argB) (stepCost := stepC)
    hlenX hcNil rfl
    (fun k acc hk hacc_eq => by
      rw [natOfWord_wordOfNat] at hk
      subst hacc_eq
      let tbl0 := expBiImmuneTableAux n k
      let tbl1 := scanReqSpec n k false tbl0
      let acc := encodeTable tbl0
      let arg := pairWord (wordOfNat k) (pairWord acc x)
      have hp0 := expBiImmuneTableAux_props n k
      have hp1 := scanReqSpec_props n k false tbl0 hp0.2
      have htbl0_le : tbl0.length ≤ 2 * n := by have h0 := hp0.1; dsimp only [tbl0]; omega
      have htbl1_le : tbl1.length ≤ 2 * n := by
        have h0 := hp0.1; have h1 := hp1.1
        dsimp only [tbl1, tbl0] at h0 h1 ⊢; omega
      have het0_le : (encodeTable tbl0).length ≤ 10 * M := by
        have h1 := le_trans (encodeTable_length_le n tbl0 hp0.2) (Nat.mul_le_mul_right _ htbl0_le)
        have h2 : 2 * n * (4 * n + 6) ≤ 10 * M := by dsimp only [M]; nlinarith
        omega
      have hacc_len : acc.length ≤ 10 * M := het0_le
      have het1_le : (encodeTable tbl1).length ≤ 10 * M := by
        have h1 := le_trans (encodeTable_length_le n tbl1 hp1.2.1) (Nat.mul_le_mul_right _ htbl1_le)
        have h2 : 2 * n * (4 * n + 6) ≤ 10 * M := by dsimp only [M]; nlinarith
        omega
      have hk_len : (wordOfNat k).length ≤ n := le_trans (wordOfNat_length_le k) (by omega)
      have harg_le : arg.length ≤ argB := by
        simp only [arg, argB, acc, pairWord_length]; omega
      have hgetK : evalOut .fst arg (45 * M) = some (wordOfNat k) :=
        evalOut_mono (by omega)
          (show evalOut .fst arg (arg.length + 1) = some (wordOfNat k) by
            unfold evalOut; simp [evalSteps, spendFuel, arg])
      have hsndA : evalOut .snd arg (45 * M) = some (pairWord acc x) :=
        evalOut_mono (by omega)
          (show evalOut .snd arg (arg.length + 1) = some (pairWord acc x) by
            unfold evalOut; simp [evalSteps, spendFuel, arg])
      have hgetTbl : evalOut (.comp .fst .snd) arg (75 * M) = some acc :=
        evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_comp hsndA
          (show evalOut .fst (pairWord acc x) ((pairWord acc x).length + 1) = some acc by
            unfold evalOut; simp [evalSteps, spendFuel]))
      have hgetX : evalOut (.comp .snd .snd) arg (75 * M) = some x :=
        evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_comp hsndA
          (show evalOut .snd (pairWord acc x) ((pairWord acc x).length + 1) = some x by
            unfold evalOut; simp [evalSteps, spendFuel]))
      have hgetN : evalOut (.comp .len (.comp .snd .snd)) arg (80 * M) = some (wordOfNat n) :=
        evalOut_mono (by omega) (evalOut_comp hgetX hlenX)
      have hpairNK : evalOut (.pair (.comp .len (.comp .snd .snd)) .fst) arg (140 * M) =
          some (pairWord (wordOfNat n) (wordOfNat k)) :=
        evalOut_mono (by simp only [pairWord_length]; omega) (evalOut_pair hgetN hgetK)
      have hcF : evalOut (.const [false]) arg 2 = some [false] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hcT : evalOut (.const [true]) arg 2 = some [true] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hscan1 :
          evalOut (.comp scanReqProg (.pair (.pair (.comp .len (.comp .snd .snd)) .fst)
              (.pair (.const [false]) (.comp .fst .snd))))
            arg (2 * 2 ^ (4 * n + 26)) = some (encodeTable tbl1) :=
        evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega)
          (evalOut_comp (evalOut_pair hpairNK (evalOut_pair hcF hgetTbl))
            (scanReqProg_eval n k false tbl0 hk htbl0_le hp0.2))
      have hscan2 := evalOut_comp (evalOut_pair hpairNK (evalOut_pair hcT hscan1))
        (scanReqProg_eval n k true tbl1 hk htbl1_le hp1.2.1)
      refine ⟨harg_le, evalOut_mono (by simp only [pairWord_length, List.length_singleton]; omega) hscan2, rfl⟩)
  rw [natOfWord_wordOfNat] at hfold
  have hfold_val : ∀ (rem idx : Nat),
      foldSpec stepFn x idx rem (encodeTable (expBiImmuneTableAux n idx)) =
        encodeTable (expBiImmuneTableAux n (idx + rem)) := by
    intro rem; induction rem with
    | zero => intro idx; simp
    | succ rem' ih =>
        intro idx
        simp only [foldSpec_succ, stepFn]
        rw [ih (idx + 1), show idx + 1 + rem' = idx + (rem' + 1) by omega]
  have hfv := hfold_val n 0
  simp only [expBiImmuneTableAux, encodeTable, Nat.zero_add] at hfv
  rw [hfv] at hfold
  have htwoN := evalOut_comp (evalOut_pair hlenX hlenX)
    (show evalOut (.arith .add) (pairWord (wordOfNat n) (wordOfNat n))
        ((pairWord (wordOfNat n) (wordOfNat n)).length + 2) = some (wordOfNat (2 * n)) by
      unfold evalOut; simp [evalSteps, evalArith, spendFuel, show n + n = 2 * n by omega])
  have hid : evalOut .id x 1 = some x := by unfold evalOut; simp [evalSteps]
  have hpFinal := expBiImmuneTableAux_props n n
  have hlook := evalOut_comp
    (evalOut_pair htwoN (evalOut_pair hfold hid))
    (tableLookupProg_eval (2 * n) (expBiImmuneTable n) x hpFinal.1)
  have hnorm := evalOut_normBoolProg hlook
  have hres_eq :
      ((match tableLookup (expBiImmuneTable n) x with | none => [] | some v => [v]).head? ==
        some true) = expBiImmuneLang x := by
    unfold expBiImmuneLang
    cases h : tableLookup (expBiImmuneTable n) x with
    | none => rfl
    | some v => cases v <;> rfl
  rw [hres_eq] at hnorm
  have hetF_le : (encodeTable (expBiImmuneTable n)).length ≤ 10 * M := by
    have h1 := le_trans (encodeTable_length_le n (expBiImmuneTable n) hpFinal.2)
      (Nat.mul_le_mul_right _ hpFinal.1)
    have h2 : 2 * n * (4 * n + 6) ≤ 10 * M := by dsimp only [M]; nlinarith
    omega
  have h2n_len : (wordOfNat (2 * n)).length ≤ 2 * n := wordOfNat_length_le (2 * n)
  have htot :
      ((((n + 1 + (n + 1) + (pairWord (wordOfNat n) (wordOfNat n)).length + 1) +
        ((pairWord (wordOfNat n) (wordOfNat n)).length + 2) + 1) +
        ((n + 1 + 1 + n * (argB + stepC + 1) + 1) + 1 +
          (pairWord (encodeTable (expBiImmuneTable n)) x).length + 1) +
        (pairWord (wordOfNat (2 * n)) (pairWord (encodeTable (expBiImmuneTable n)) x)).length + 1) +
        300 * (2 * n + 1) *
          ((pairWord (wordOfNat (2 * n)) (pairWord (encodeTable (expBiImmuneTable n)) x)).length + 1) +
        1 + 3) ≤ expClock 50 1 n := by
    unfold expClock
    simp only [pow_one, pairWord_length]
    dsimp only [argB, stepC]
    have hpow_50 : 2 ^ 20 * (2 ^ (4 * n + 26) * (n + 1)) ≤ 2 ^ (50 * (n + 1)) := by
      have hn1_pow : n + 1 ≤ 2 ^ (n + 1) := by
        have h1 : ∀ m : Nat, m ≤ 2 ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
              have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
              have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
              omega
        exact h1 (n + 1)
      calc
        2 ^ 20 * (2 ^ (4 * n + 26) * (n + 1))
            ≤ 2 ^ 20 * (2 ^ (4 * n + 26) * 2 ^ (n + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn1_pow)
        _ = 2 ^ (5 * n + 47) := by rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
        _ ≤ 2 ^ (50 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h20_val : (2 : Nat) ^ 20 = 1048576 := by rfl
    have hbase_le : 2 ^ (4 * n + 26) ≤ 2 ^ (4 * n + 26) * (n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hC_le_big : C ≤ 2 ^ (4 * n + 26) * (n + 1) := le_trans (by omega) hbase_le
    have hlook_cube :
        300 * (2 * n + 1) * (2 * (wordOfNat (2 * n)).length + 1 +
          (2 * (encodeTable (expBiImmuneTable n)).length + 1 + n) + 1) ≤
        20000 * C := by
      have hinner : 2 * (wordOfNat (2 * n)).length + 1 +
          (2 * (encodeTable (expBiImmuneTable n)).length + 1 + n) + 1 ≤ 30 * M := by omega
      have h1 : 300 * (2 * n + 1) * (2 * (wordOfNat (2 * n)).length + 1 +
          (2 * (encodeTable (expBiImmuneTable n)).length + 1 + n) + 1) ≤
          300 * (2 * (n + 1)) * (30 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 300 (by omega)) hinner
      have h2 : 300 * (2 * (n + 1)) * (30 * M) = 18000 * C := by dsimp only [M, C]; ring
      omega
    have hloop_bound :
        n * (40 * M + 4 * 2 ^ (4 * n + 26) + 1) ≤ 50 * (2 ^ (4 * n + 26) * (n + 1)) := by
      have h1 : 40 * M + 4 * 2 ^ (4 * n + 26) + 1 ≤ 50 * 2 ^ (4 * n + 26) := by omega
      have h2 : n * (40 * M + 4 * 2 ^ (4 * n + 26) + 1) ≤ (n + 1) * (50 * 2 ^ (4 * n + 26)) :=
        Nat.mul_le_mul (by omega) h1
      have h3 : (n + 1) * (50 * 2 ^ (4 * n + 26)) = 50 * (2 ^ (4 * n + 26) * (n + 1)) := by ring
      omega
    rw [h20_val] at hpow_50
    have hM_le_C : M ≤ C := hC_ge
    have hM_le_big : M ≤ 2 ^ (4 * n + 26) * (n + 1) := le_trans hM_le_C hC_le_big
    have hn_le_M : n ≤ M := by omega
    linarith [hpow_50, hbase_le, hC_le_big, hM_le_big, hn_le_M, hM_pos,
      hn_len, h2n_len, hetF_le, hlook_cube, hloop_bound]
  exact evalOut_mono htot hnorm

/-- **Flagship Existence Theorem (`hpv08_exists_linear_ae_partial_bi_immune_in_exp`):**
Unconditionally in `InEXP`, there exists a language `L` that is almost-everywhere
`(2 * n + 1)`-partially `P`-bi-immune. -/
theorem hpv08_exists_linear_ae_partial_bi_immune_in_exp :
    ∃ L : Lang, InEXP L ∧ IsAEPartialPBiImmune (fun n => 2 * n + 1) L :=
  ⟨expBiImmuneLang, expBiImmuneLang_inEXP, expBiImmuneLang_ae_partial_bi_immune⟩

/-- Corollary 1: `expBiImmuneLang` is almost-everywhere `n ^ d`-partially `P`-bi-immune
for every polynomial degree `d ≥ 2`. -/
theorem hpv08_exp_poly_bi_immune {d : Nat} (hd : 2 ≤ d) :
    IsAEPartialPBiImmune (fun n => n ^ d) expBiImmuneLang := by
  apply isAEPartialPBiImmune_mono (f := fun n => 2 * n + 1)
  · refine ⟨3, fun n hn => ?_⟩
    have hsq : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    have hpow : n ^ 2 ≤ n ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  · exact expBiImmuneLang_ae_partial_bi_immune

/-- Corollary 2: `expBiImmuneLang` is almost-everywhere `2 ^ (intRoot k n)`-partially
`P`-bi-immune for every integer root `k ≥ 1`. -/
theorem hpv08_exp_subexp_bi_immune {k : Nat} (hk : 1 ≤ k) :
    IsAEPartialPBiImmune (fun n => 2 ^ (intRoot k n)) expBiImmuneLang := by
  apply isAEPartialPBiImmune_mono (f := fun n => 2 * n + 1)
  · obtain ⟨M, hM⟩ := polyClock_le_two_pow_eventually 4 k
    refine ⟨(M + 2) ^ k, fun n hn => ?_⟩
    have hr_ge : M + 2 ≤ intRoot k n := le_intRoot_of_pow_le hk hn
    have hpc := hM (intRoot k n) (by omega)
    unfold polyClock at hpc
    have hlt := lt_succ_intRoot_pow (n := n) hk
    omega
  · exact expBiImmuneLang_ae_partial_bi_immune

/-- Corollary 3: Unconditional separation `expBiImmuneLang ∉ InP` (hence `InP ≠ InEXP`). -/
theorem hpv08_exp_not_inP : ¬ InP expBiImmuneLang ∧ InP ≠ InEXP := by
  have hnotP : ¬ InP expBiImmuneLang := by
    intro hP
    apply hpv08_no_lang_in_P_is_half_exp_bi_immune hP
    apply isAEPartialPBiImmune_mono (f := fun n => 2 * n + 1)
    · refine ⟨6, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      clear hn
      induction m with
      | zero => decide
      | succ m ih =>
          have hpow : 2 ^ (m + 6) = 2 * 2 ^ (m + 5) := by ring
          simp only [show m + 1 + 6 - 1 = m + 6 by omega,
            show m + 6 - 1 = m + 5 by omega] at ih ⊢
          omega
    · exact expBiImmuneLang_ae_partial_bi_immune
  refine ⟨hnotP, fun heq => hnotP (heq ▸ expBiImmuneLang_inEXP)⟩

/-- Corollary 4: `expBiImmuneLang` is neither `P`-isomorphic to `cnfSatLang` nor `P`-hard
under `1-1`, `P`-invertible reductions. -/
theorem hpv08_exp_not_pIsomorphic_sat_and_not_inv_hard :
    ¬ PIsomorphic expBiImmuneLang cnfSatLang ∧
    ∀ (g inv : Word → Word), IsPInvertibleWitness g inv →
      ¬ (∀ x : Word, zeroPrefixLang x = expBiImmuneLang (g x)) := by
  constructor
  · intro hiso
    obtain ⟨d, hd, hnot⟩ := hpv08_pIsomorphic_sat_not_subexp_bi_immune hiso
    exact hnot (hpv08_exp_subexp_bi_immune hd)
  · intro g inv hinv hred
    obtain ⟨c, k, hstretch⟩ := inFP_output_length_poly hinv.1
    exact hpv08_honest_inv_hard_not_subexp_bi_immune hinv hred hstretch
      (hpv08_exp_subexp_bi_immune (k := k + 1) (by omega))

/-! ## Section 3: Sharpness Theorems and Kernel-Checked `decide` Witnesses -/

/-- Combined sharpness statement contrasting universal `f = 1` impossibility against unconditional
`EXP` `(2 * n + 1)`-partial `P`-bi-immunity. -/
theorem hpv08_sharpness_floor_vs_exp_linear :
    (∀ L : Lang, ¬ IsAEPartialPBiImmune (fun _ => 1) L) ∧
    (∃ L : Lang, InEXP L ∧ IsAEPartialPBiImmune (fun n => 2 * n + 1) L) :=
  ⟨hpv08_ae_one_partial_bi_immune_impossible, hpv08_exists_linear_ae_partial_bi_immune_in_exp⟩

/-- Concrete `m = 2` (`4` requirements of size `5` in `{0, 1}^3`) witness specification for
`greedyAssign`. -/
def fourSetsOfFive : List (List Word × Bool) :=
  let s1 : List Word :=
    [[false, false, false], [false, false, true], [false, true, false],
     [false, true, true], [true, false, false]]
  let s2 : List Word :=
    [[false, false, false], [false, false, true], [false, true, false],
     [true, false, true], [true, true, false]]
  let s3 : List Word :=
    [[false, false, false], [false, true, false], [true, false, false],
     [true, true, false], [true, true, true]]
  let s4 : List Word :=
    [[false, false, true], [false, true, true], [true, false, true],
     [true, true, false], [true, true, true]]
  [(s1, true), (s2, false), (s3, true), (s4, false)]

/-- **Kernel-checked `decide` witness 1 (`witness_greedy_four_sets_of_five`):**
On four size-`5` subsets of `{0, 1}^3` (`m = 2`), `greedyAssign` selects `4` distinct witness
strings satisfying all four negated-polarity requirements simultaneously. -/
theorem witness_greedy_four_sets_of_five :
    let tbl := greedyAssign fourSetsOfFive
    tbl.length = 4 ∧
    (tableKeys tbl).Nodup ∧
    fourSetsOfFive.all (fun r => r.1.any (fun y => tableLookup tbl y == some (!r.2))) = true := by
  decide

/-- **Kernel-checked `decide` witness 2 (`witness_singleton_collision_impossible`):**
Opposing singleton requirements `S₁ = {000}` (`b = true`) and `S₂ = {000}` (`b = false`) have
no Boolean assignment `L : Bool → Bool → Bool → Bool` on `{0, 1}^3` simultaneously defeating both
at `000` (and across all `2` assignments to `L(000)` neither satisfies both `L(000) = false` and
`L(000) = true`). -/
theorem witness_singleton_collision_impossible :
    ∀ b : Bool,
      ¬ (([false, false, false] ∈ [[false, false, false]] ∧ b = false) ∧
         ([false, false, false] ∈ [[false, false, false]] ∧ b = true)) := by
  decide

/-- **Kernel-checked `decide` witness 3 (`witness_cnf_unsat_core_dense`):**
Concrete dense `UNSAT` core witness for `cnfSatLang`: at `n = 3`, all `4 = 2 ^ (3 - 1)` malformed
`zeroPrefixLang` strings and the `1 = 2 ^ (3 - 3)` valid `cnfTrivialUnsatCore` string are
rejected by `cnfSatLang`; at `n = 5`, the exact counts are `16` malformed and `4` valid
`trivialUnsatCNF` encodings. -/
theorem witness_cnf_unsat_core_dense :
    let words3 := (List.range 8).map (fixedBits 3)
    let mal3 := words3.filter (fun w => zeroPrefixLang w)
    let valid3 := words3.filter (fun w => cnfTrivialUnsatCore w)
    let words5 := (List.range 32).map (fixedBits 5)
    let mal5 := words5.filter (fun w => zeroPrefixLang w)
    let valid5 := words5.filter (fun w => cnfTrivialUnsatCore w)
    mal3.length = 4 ∧ valid3.length = 1 ∧
    mal3.all (fun w => !cnfSatLang w) = true ∧
    valid3.all (fun w => decodeCNF w == some trivialUnsatCNF && !cnfSatLang w) = true ∧
    mal5.length = 16 ∧ valid5.length = 4 ∧
    mal5.all (fun w => decodeCNF w == none) = true ∧
    valid5.all (fun w => decodeCNF w == some trivialUnsatCNF) = true := by
  decide

end PNP.HPV08
