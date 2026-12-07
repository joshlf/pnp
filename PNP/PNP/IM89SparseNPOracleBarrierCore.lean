/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IM89TwoOracleCompositionCore

/-!
# Immerman–Mahaney (1989): Sparse `NP` Oracle Separation & Relativized Karp–Lipton Barrier

This module formalizes the core oracle-construction and relativization-barrier theorems of
Neil Immerman and Stephen R. Mahaney, *"Relativizing relativized computations"*,
*Theoretical Computer Science* **68**(3):267–276 (November 1989),
`doi:10.1016/0304-3975(89)90164-3`:

1. **Section 1 (Constructive Universal Bounded-`NP` Base Oracle `baseOracleB`):**
   Defines `encodeBQuery` and the well-founded computable oracle `baseOracleB` (by recursion on
   query length) that answers bounded `NP^{B ⊕ D}` queries whenever supplied with an exact finite
   table of the diagonal oracle `D` up to the time bound.
2. **Section 2 (Diagonal Oracle `diagOracleD`, Joined Oracle `im89OracleA`, and `1`-Sparse Tally
   `im89OracleS`):**
   Constructs Baker–Gill–Solovay diagonalization `diagOracleD` at super-exponentially spaced heights
   `stageHeight k` against all clocked `P^{B ⊕ D}` machines, packages `im89OracleA := B ⊕ D`,
   and encodes `diagOracleD` into a `1`-sparse tally oracle `im89OracleS` (even markers at `4 * r`,
   odd witness bits at `4 * r + 2 * j + 1`). Proves `reconstructDTableProg` rebuilds the exact
   prefix table of `diagOracleD` in polynomial time using `im89OracleS`.
3. **Section 3 (Flagship Theorems 1 & 2):**
   Proves `im89_np_in_p_sparse_yet_p_neq_np` (`NP^A ⊆ P^{A ⊕ S}` and `NP^A ⊆ P^A/poly` via a
   `1`-sparse tally `S` while `P^A ≠ NP^A`, witnessed by `im89WitnessLang ∈ NP^A \ P^A`) and
   `im89_relativized_kl_cannot_collapse_to_p` (refuting any relativizing upgrade of Karp–Lipton
   from `NP^O ⊆ P^O/poly` or `NP^O ⊆ P^{O ⊕ S}` to `P^O = NP^O`).
4. **Section 4 (Relativized Karp–Lipton Collapse & Flagship Theorem 3):**
   Proves via witness-prefix self-reduction and `inlineSecondOracleTable` that whenever `S` is
   sparse and `NP^A ⊆ P^{A ⊕ S}`, we have `Σ_2^{P,A} = Π_2^{P,A}` and `PH^A = Σ_2^{P,A}`
   (`relativized_karp_lipton_sigma2_eq_pi2`, `relativized_karp_lipton_ph_collapse`), yielding
   `im89_ph_sparse_witness_oracle_separation` (tightness of Karp–Lipton's collapse level under
   relativization).
-/

set_option autoImplicit false

namespace PNP.IM89

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound unpairWord_eq_some_iff pairWord_injective)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup
  wordsUpTo mem_wordsUpTo_iff)

/-! ## Section 1: Constructive Universal Bounded-`NP` Base Oracle `baseOracleB` -/

/-- Encodes a bounded `NP^{B ⊕ D}` query for `baseOracleB`: time bound `tBound` (unary),
witness length bound `wBound` (unary), program code `progCode` (unary), input `x`, and
encoded table `dTable` of the sparse diagonal oracle `D`. -/
def encodeBQuery (tBound wBound progCode : Nat) (x dTable : Word) : Word :=
  pairWord (unary1 tBound)
    (pairWord (unary1 wBound)
      (pairWord (unary1 progCode)
        (pairWord x dTable)))

/-- Every `encodeBQuery` strictly exceeds its encoded time bound `tBound` in bit length. -/
theorem tBound_lt_encodeBQuery_length (tBound wBound progCode : Nat) (x dTable : Word) :
    tBound < (encodeBQuery tBound wBound progCode x dTable).length := by
  simp only [encodeBQuery, pairWord_length, unary1, List.length_replicate]
  omega

/-- Constructive universal bounded-`NP` base oracle `B` defined by well-founded recursion on query
length `q.length`. On a well-formed query `encodeBQuery tBound wBound progCode x dTable`, `B`
evaluates whether there exists a witness `w` of length `≤ wBound` accepted by `decodeProg progCode`
within `tBound` steps relative to the truncated oracle `B_{< |q|} ⊕ memEncodedWordList dTable`. -/
def baseOracleB (q : Word) : Bool :=
  match unpairWord q with
  | none => false
  | some (uT, r1) =>
    match unpairWord r1 with
    | none => false
    | some (uW, r2) =>
      match unpairWord r2 with
      | none => false
      | some (uP, r3) =>
        match unpairWord r3 with
        | none => false
        | some (x, dTable) =>
          let oSub : Oracle := fun z =>
            match z with
            | [] => false
            | false :: u => if _h : u.length < q.length then baseOracleB u else false
            | true :: u => memEncodedWordList dTable u
          (wordsUpTo uW.length).any fun w =>
            match evalFuel oSub (decodeProg uP.length) uT.length [pairWord x w] with
            | some ([true], _) => true
            | _ => false
termination_by q.length

/-- **Exact Semantics of `baseOracleB`:** Whenever `dTable` matches an arbitrary oracle `D` on all
strings of length `< tBound`, querying `baseOracleB` on `encodeBQuery tBound wBound progCode x dTable`
returns `true` if and only if `decodeProg progCode` accepts `(x, w)` within `tBound` steps relative
to `joinOracle baseOracleB D` for some witness `w` of length `≤ wBound`. -/
theorem baseOracleB_encodeBQuery (D : Oracle) (tBound wBound progCode : Nat) (x dTable : Word)
    (hd : ∀ u : Word, u.length < tBound → memEncodedWordList dTable u = D u) :
    baseOracleB (encodeBQuery tBound wBound progCode x dTable) = true ↔
      ∃ w : Word, w.length ≤ wBound ∧
        RunsIn (joinOracle baseOracleB D) (decodeProg progCode) (pairWord x w) [true] tBound := by
  set q := encodeBQuery tBound wBound progCode x dTable
  have hlt : tBound < q.length := tBound_lt_encodeBQuery_length tBound wBound progCode x dTable
  have hq1 : unpairWord q = some (unary1 tBound,
      pairWord (unary1 wBound) (pairWord (unary1 progCode) (pairWord x dTable))) :=
    unpairWord_pairWord _ _
  rw [baseOracleB.eq_1]
  simp only [hq1, unpairWord_pairWord, unary1, List.length_replicate,
    List.any_eq_true, mem_wordsUpTo_iff]
  set oSub : Oracle := fun z =>
    match z with
    | [] => false
    | false :: u => if _h : u.length < q.length then baseOracleB u else false
    | true :: u => memEncodedWordList dTable u
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨w, hw, ?_⟩
    have hag : ∀ z ∈ evalQueries oSub (decodeProg progCode) tBound [pairWord x w],
        oSub z = joinOracle baseOracleB D z := by
      intro z hz
      have hzlt : z.length < tBound :=
        evalQueries_word_length_lt oSub (decodeProg progCode) tBound [pairWord x w] z hz
      cases z with
      | nil => rfl
      | cons b u =>
        cases b with
        | false =>
          have hult : u.length < q.length := by simp only [List.length_cons] at hzlt; omega
          simp only [oSub, hult, ↓reduceDIte, joinOracle]
        | true =>
          have hult : u.length < tBound := by simp only [List.length_cons] at hzlt; omega
          simp only [oSub, joinOracle, hd u hult]
    have hcongr := (evalFuel_congr_of_agree_on_queries oSub (joinOracle baseOracleB D) tBound
      (decodeProg progCode) [pairWord x w] hag).1
    cases he : evalFuel oSub (decodeProg progCode) tBound [pairWord x w] with
    | none => simp only [oSub] at he; rw [he] at hacc; cases hacc
    | some r =>
      rcases r with ⟨v, rem⟩
      cases v with
      | nil => simp only [oSub] at he; rw [he] at hacc; cases hacc
      | cons b bs =>
        cases b with
        | false => simp only [oSub] at he; rw [he] at hacc; cases hacc
        | true =>
          cases bs with
          | nil => exact ⟨rem, hcongr.symm.trans he⟩
          | cons _ _ => simp only [oSub] at he; rw [he] at hacc; cases hacc
  · rintro ⟨w, hw, rem, hrem⟩
    refine ⟨w, hw, ?_⟩
    have hag : ∀ z ∈ evalQueries (joinOracle baseOracleB D) (decodeProg progCode) tBound
        [pairWord x w], joinOracle baseOracleB D z = oSub z := by
      intro z hz
      have hzlt : z.length < tBound :=
        evalQueries_word_length_lt (joinOracle baseOracleB D) (decodeProg progCode) tBound
          [pairWord x w] z hz
      cases z with
      | nil => rfl
      | cons b u =>
        cases b with
        | false =>
          have hult : u.length < q.length := by simp only [List.length_cons] at hzlt; omega
          simp only [oSub, hult, ↓reduceDIte, joinOracle]
        | true =>
          have hult : u.length < tBound := by simp only [List.length_cons] at hzlt; omega
          simp only [oSub, joinOracle, hd u hult]
    have hcongr := (evalFuel_congr_of_agree_on_queries (joinOracle baseOracleB D) oSub tBound
      (decodeProg progCode) [pairWord x w] hag).1
    have he : evalFuel oSub (decodeProg progCode) tBound [pairWord x w] = some ([true], rem) :=
      hcongr.symm.trans hrem
    simp only [oSub] at he
    rw [he]

/-! ## Section 2: Diagonal Oracle `diagOracleD`, Joined Oracle `im89OracleA`, and `1`-Sparse Tally `im89OracleS` -/

/-- Decodes stage index `k : Nat` into candidate triple `(progCode, coeff, deg)`. -/
def decodeStageTriple (k : Nat) : Nat × Nat × Nat :=
  let p := k.unpair
  let bd := p.2.unpair
  (p.1, bd.1, bd.2)

/-- Every `(progCode, coeff, deg)` triple appears at an explicit stage index `k`. -/
theorem decodeStageTriple_surj (progCode c d : Nat) :
    decodeStageTriple (Nat.pair progCode (Nat.pair c d)) = (progCode, c, d) := by
  simp [decodeStageTriple, Nat.unpair_pair]

/-- Elementary threshold `polyExpThreshold c d` guaranteeing `c * (n + 1) ^ d < 2 ^ n` for all
`n ≥ polyExpThreshold c d`. -/
def polyExpThreshold (c d : Nat) : Nat := (d + 1) * (2 * d + c + 7)

private theorem succ_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

private theorem linear_le_two_pow_base (k : Nat) :
    k * (2 * k + 5) ≤ 2 ^ (2 * k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 4) = 4 * 2 ^ (2 * k + 4) := by
      have : 2 * (k + 1) + 4 = (2 * k + 4) + 2 := by omega
      rw [this, Nat.pow_add]; ring
    have hge : 2 * k + 5 ≤ 2 ^ (2 * k + 4) := succ_le_two_pow (2 * k + 4)
    rw [hpow]
    nlinarith

private theorem linear_le_two_pow (k m : Nat) (hm : 2 * k + 4 ≤ m) :
    k * (m + 1) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : m + 1 = 2 * k + 4
    · rw [heq]; exact linear_le_two_pow_base k
    · have hle : 2 * k + 4 ≤ m := by omega
      have hprev := ih hle
      have hk : k ≤ 2 ^ m := le_trans (by omega : k ≤ m + 1) (succ_le_two_pow m)
      rw [Nat.pow_succ]
      nlinarith

/-- For every `c, d : Nat` and `n ≥ polyExpThreshold c d`, `c * (n + 1) ^ d < 2 ^ n`. -/
theorem poly_lt_two_pow_of_ge_threshold (c d n : Nat) (hn : polyExpThreshold c d ≤ n) :
    c * (n + 1) ^ d < 2 ^ n := by
  set q := n / (d + 1)
  have hdpos : 0 < d + 1 := Nat.succ_pos d
  have hq_ge : 2 * d + c + 7 ≤ q := by
    have h1 : (2 * d + c + 7) * (d + 1) ≤ n := by
      simpa [polyExpThreshold, Nat.mul_comm] using hn
    exact (Nat.le_div_iff_mul_le hdpos).mpr h1
  have hmod : n % (d + 1) < d + 1 := Nat.mod_lt n hdpos
  have hdiv : (d + 1) * q + n % (d + 1) = n := Nat.div_add_mod n (d + 1)
  have hn1_le : n + 1 ≤ (d + 1) * (q + 1) := by nlinarith
  have hlin : (d + 1) * (q + 1) ≤ 2 ^ q := linear_le_two_pow (d + 1) q (by omega)
  have hbase : n + 1 ≤ 2 ^ q := le_trans hn1_le hlin
  have hpow_d : (n + 1) ^ d ≤ (2 ^ q) ^ d := Nat.pow_le_pow_left hbase d
  have hc_lt : c < 2 ^ q := lt_of_lt_of_le (by omega : c < q + 1) (succ_le_two_pow q)
  have hpos_d : 0 < (2 ^ q) ^ d := Nat.pow_pos (Nat.pow_pos (by omega))
  have hmul_le : c * (n + 1) ^ d ≤ c * (2 ^ q) ^ d := Nat.mul_le_mul_left c hpow_d
  have hmul_lt : c * (2 ^ q) ^ d < 2 ^ q * (2 ^ q) ^ d := Nat.mul_lt_mul_of_pos_right hc_lt hpos_d
  have hcomb : 2 ^ q * (2 ^ q) ^ d = 2 ^ (q * (d + 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_mul]
  have hqmul : q * (d + 1) ≤ n := by rw [Nat.mul_comm]; omega
  have hpow_n : 2 ^ (q * (d + 1)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hqmul
  omega

/-- Super-exponentially spaced diagonalization stage heights `stageHeight k`.
Each stage `k` satisfies `stageHeight k ≥ polyExpThreshold c_k d_k` and
`stageHeight (k + 1) ≥ max (2 * stageHeight k + 2) (c_k * (stageHeight k + 1) ^ d_k + 2)`. -/
def stageHeight : Nat → Nat
  | 0 =>
    let (_, c0, d0) := decodeStageTriple 0
    max 4 (polyExpThreshold c0 d0)
  | k + 1 =>
    let ek := stageHeight k
    let (_, ck, dk) := decodeStageTriple k
    let (_, ck1, dk1) := decodeStageTriple (k + 1)
    max (2 * ek + 2) (max (ck * (ek + 1) ^ dk + 2) (polyExpThreshold ck1 dk1))

/-- Every stage height is at least `4`. -/
theorem four_le_stageHeight (k : Nat) : 4 ≤ stageHeight k := by
  cases k with
  | zero => simp [stageHeight]
  | succ k =>
    have := four_le_stageHeight k
    simp only [stageHeight]
    omega

/-- Consecutive stage heights satisfy `2 * stageHeight k + 2 ≤ stageHeight (k + 1)`. -/
theorem stageHeight_step_ge (k : Nat) : 2 * stageHeight k + 2 ≤ stageHeight (k + 1) := by
  simp only [stageHeight]; exact le_max_left _ _

/-- `stageHeight` is strictly increasing. -/
theorem stageHeight_strictMono : StrictMono stageHeight := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := stageHeight_step_ge k
  have h2 := four_le_stageHeight k
  omega

/-- Every stage height exceeds its stage index (`k < stageHeight k`). -/
theorem lt_stageHeight (k : Nat) : k < stageHeight k := by
  induction k with
  | zero => exact lt_of_lt_of_le (by omega) (four_le_stageHeight 0)
  | succ k ih =>
    have := stageHeight_step_ge k
    omega

/-- Stage `k`'s height satisfies the polynomial-vs-exponential threshold for stage `k`'s triple. -/
theorem polyExpThreshold_le_stageHeight (k : Nat) :
    polyExpThreshold (decodeStageTriple k).2.1 (decodeStageTriple k).2.2 ≤ stageHeight k := by
  cases k with
  | zero =>
    simp only [stageHeight]
    exact le_max_right _ _
  | succ k =>
    simp only [stageHeight]
    exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Stage `k`'s time bound `c_k * (e_k + 1) ^ d_k` is strictly below `stageHeight (k + 1) - 1`. -/
theorem stageBudget_add_two_le_next (k : Nat) :
    (decodeStageTriple k).2.1 * (stageHeight k + 1) ^ (decodeStageTriple k).2.2 + 2 ≤
      stageHeight (k + 1) := by
  simp only [stageHeight]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Computable lookup returning the unique stage `k` with `stageHeight k = r`, if any. -/
def findStageForLen (r : Nat) : Option Nat :=
  (List.range r).find? (fun k => decide (stageHeight k = r))

/-- `findStageForLen r = some k` if and only if `stageHeight k = r`. -/
theorem findStageForLen_eq_some_iff (r k : Nat) :
    findStageForLen r = some k ↔ stageHeight k = r := by
  constructor
  · intro h
    have hsat := List.find?_some h
    simp only [decide_eq_true_eq] at hsat
    exact hsat
  · intro h
    have hk_lt : k < r := by rw [← h]; exact lt_stageHeight k
    unfold findStageForLen
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp [h], List.range k, List.range' (k + 1) (r - (k + 1)), ?_, ?_⟩
    · have : r = k + 1 + (r - (k + 1)) := by omega
      conv_lhs => rw [this]
      rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
      congr 1; simp [List.range'_eq_map_range]
    · intro j hj
      rw [List.mem_range] at hj
      have hlt : stageHeight j < stageHeight k := stageHeight_strictMono hj
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega

/-- At stage `k` given previously added diagonal words `prev`, chooses at most one diagonal word
of length `stageHeight k` avoiding all queries made by candidate program `k`. -/
def stageChoice (prev : List Word) (k : Nat) : Option Word :=
  let (progCode, c, d) := decodeStageTriple k
  let e := stageHeight k
  let t := c * (e + 1) ^ d
  let Ak : Oracle := joinOracle baseOracleB (fun u => decide (u ∈ prev))
  match evalFuel Ak (decodeProg progCode) t [unary1 e] with
  | some ([true], _) => none
  | _ =>
    let qs := evalQueries Ak (decodeProg progCode) t [unary1 e]
    (wordsOfLen e).find? (fun w => !decide ((true :: w) ∈ qs))

/-- Accumulates all diagonal words chosen at stages `0, 1, ..., n - 1`. -/
def stageWordsUpTo : Nat → List Word
  | 0 => []
  | k + 1 =>
    let prev := stageWordsUpTo k
    match stageChoice prev k with
    | none => prev
    | some w => w :: prev

/-- The optional diagonal word chosen at stage `k`. -/
def stageWord (k : Nat) : Option Word := stageChoice (stageWordsUpTo k) k

/-- Every word chosen at stage `k` has exact length `stageHeight k`. -/
theorem stageWord_length {k : Nat} {w : Word} (hw : stageWord k = some w) :
    w.length = stageHeight k := by
  unfold stageWord stageChoice at hw
  dsimp only at hw
  split at hw
  · cases hw
  · have hmem := List.mem_of_find?_eq_some hw
    exact (mem_wordsOfLen_iff _ _).mp hmem

/-- Exact membership characterization of `stageWordsUpTo n`. -/
theorem mem_stageWordsUpTo_iff (n : Nat) (w : Word) :
    w ∈ stageWordsUpTo n ↔ ∃ k < n, stageWord k = some w := by
  induction n with
  | zero => simp [stageWordsUpTo]
  | succ k ih =>
    simp only [stageWordsUpTo]
    change w ∈ (match stageWord k with | none => stageWordsUpTo k | some u => u :: stageWordsUpTo k) ↔ _
    cases hk : stageWord k with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨j, hj, hwj⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hwj⟩
      · rintro ⟨j, hj, hwj⟩
        by_cases hjk : j = k
        · subst hjk; rw [hk] at hwj; cases hwj
        · exact ⟨j, by omega, hwj⟩
    | some u =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, hwj⟩)
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, hwj⟩
      · rintro ⟨j, hj, hwj⟩
        by_cases hjk : j = k
        · subst hjk; rw [hk] at hwj; cases hwj; exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, hwj⟩

/-- Constructive Baker–Gill–Solovay diagonal oracle `D` relative to `baseOracleB`. -/
def diagOracleD (w : Word) : Bool :=
  match findStageForLen w.length with
  | none => false
  | some k => stageWord k == some w

/-- `diagOracleD w = true` iff `w` is the chosen diagonal word at some stage `k`. -/
theorem diagOracleD_eq_true_iff (w : Word) :
    diagOracleD w = true ↔ ∃ k : Nat, stageWord k = some w := by
  unfold diagOracleD
  cases hf : findStageForLen w.length with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro k hwk
    have hlen := stageWord_length hwk
    have hsome := (findStageForLen_eq_some_iff w.length k).mpr hlen.symm
    rw [hf] at hsome; cases hsome
  | some k =>
    simp only [beq_iff_eq]
    constructor
    · intro h; exact ⟨k, h⟩
    · rintro ⟨j, hwj⟩
      have hj : stageHeight j = w.length := (stageWord_length hwj).symm
      have hk : stageHeight k = w.length := (findStageForLen_eq_some_iff w.length k).mp hf
      have heq : j = k := stageHeight_strictMono.injective (hj.trans hk.symm)
      subst heq; exact hwj

/-- `diagOracleD` agrees with `stageWordsUpTo n` on all strings of length `< stageHeight n`. -/
theorem diagOracleD_eq_stageWordsUpTo_of_lt (n : Nat) (u : Word) (hu : u.length < stageHeight n) :
    diagOracleD u = decide (u ∈ stageWordsUpTo n) := by
  apply Bool.eq_iff_iff.mpr
  rw [diagOracleD_eq_true_iff, decide_eq_true_eq, mem_stageWordsUpTo_iff]
  constructor
  · rintro ⟨k, hwk⟩
    have hlen := stageWord_length hwk
    have hklt : k < n := by
      by_contra hge
      have hle : n ≤ k := Nat.le_of_not_lt hge
      have := stageHeight_strictMono.monotone hle
      omega
    exact ⟨k, hklt, hwk⟩
  · rintro ⟨k, _, hwk⟩; exact ⟨k, hwk⟩

/-- The Immerman–Mahaney composite base oracle `A := B ⊕ D`. -/
def im89OracleA : Oracle := joinOracle baseOracleB diagOracleD

/-- The `1`-sparse tally oracle `S` encoding `diagOracleD`:
- At even length `4 * r`, returns `true` iff `r = stageHeight k` and stage `k` chose a word `w_k`.
- At odd length `4 * r + 2 * j + 1` (`j < r = stageHeight k`), returns bit `j` of `w_k`.
- Returns `false` on all other inputs. -/
def im89OracleS (u : Word) : Bool :=
  if u.all (· == true) then
    if u.length % 2 == 0 then
      if u.length % 4 == 0 then
        match findStageForLen (u.length / 4) with
        | none => false
        | some k => (stageWord k).isSome
      else false
    else
      match (List.range (u.length + 1)).find? (fun k =>
          decide (4 * stageHeight k < u.length ∧ u.length < 6 * stageHeight k)) with
      | none => false
      | some k =>
        match stageWord k with
        | none => false
        | some w => w.getD ((u.length - 4 * stageHeight k - 1) / 2) false
  else false

/-- `im89OracleS` is a tally oracle (`⊆ 1^*`). -/
theorem im89OracleS_isTally : IsTally im89OracleS := by
  intro w hw
  unfold im89OracleS at hw
  split at hw
  · next hall => exact hall
  · cases hw

/-- `im89OracleS` has census at most `1` at every length (`1`-sparse). -/
theorem im89OracleS_census_le_one (n : Nat) : censusAt im89OracleS n ≤ 1 :=
  censusAt_tally_le_one im89OracleS_isTally n

/-- `im89OracleS` is sparse. -/
theorem im89OracleS_isSparse : IsSparse im89OracleS :=
  isTally_to_isSparse im89OracleS_isTally

/-- Marker semantics of `im89OracleS` at `unary1 (4 * r)`. -/
theorem im89OracleS_marker (r : Nat) :
    im89OracleS (unary1 (4 * r)) =
      match findStageForLen r with
      | none => false
      | some k => (stageWord k).isSome := by
  have hall : (unary1 (4 * r)).all (· == true) = true := by simp [unary1]
  have hlen : (unary1 (4 * r)).length = 4 * r := by simp [unary1]
  unfold im89OracleS
  simp only [hall, ↓reduceIte, hlen]
  have h2 : (4 * r) % 2 = 0 := by omega
  have h4 : (4 * r) % 4 = 0 := by omega
  have hd : (4 * r) / 4 = r := by omega
  simp [h2, h4, hd]

/-- Witness-bit semantics of `im89OracleS` at `unary1 (4 * r + 2 * j + 1)` when `r = stageHeight k`
and `stageWord k = some w`. -/
theorem im89OracleS_bit {r k j : Nat} {w : Word}
    (hf : findStageForLen r = some k) (hw : stageWord k = some w) (hj : j < r) :
    im89OracleS (unary1 (4 * r + 2 * j + 1)) = w.getD j false := by
  have hr : stageHeight k = r := (findStageForLen_eq_some_iff r k).mp hf
  have hall : (unary1 (4 * r + 2 * j + 1)).all (· == true) = true := by simp [unary1]
  have hlen : (unary1 (4 * r + 2 * j + 1)).length = 4 * r + 2 * j + 1 := by simp [unary1]
  unfold im89OracleS
  simp only [hall, ↓reduceIte, hlen]
  have hodd : (4 * r + 2 * j + 1) % 2 ≠ 0 := by omega
  simp only [beq_iff_eq, hodd, ↓reduceIte]
  set N := 4 * r + 2 * j + 1
  have hfind : (List.range (N + 1)).find? (fun m =>
      decide (4 * stageHeight m < N ∧ N < 6 * stageHeight m)) = some k := by
    have hk_lt : k < N + 1 := by have := lt_stageHeight k; omega
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simp only [decide_eq_true_eq, hr, N]; omega,
      List.range k, List.range' (k + 1) (N + 1 - (k + 1)), ?_, ?_⟩
    · have : N + 1 = k + 1 + (N + 1 - (k + 1)) := by omega
      conv_lhs => rw [this]
      rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
      congr 1; simp [List.range'_eq_map_range]
    · intro m hm
      rw [List.mem_range] at hm
      have hstep : 2 * stageHeight m + 2 ≤ stageHeight k := by
        have hle : m + 1 ≤ k := hm
        exact le_trans (stageHeight_step_ge m) (stageHeight_strictMono.monotone hle)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
  rw [hfind]; dsimp only; rw [hw]
  have hidx : (N - 4 * stageHeight k - 1) / 2 = j := by simp only [N, hr]; omega
  rw [hidx]

/-- Helper `OracleWordProg` that, given `pairWord (unary1 r) (unary1 (4 * r))`, queries
`im89OracleS` (via the right half of `joinOracle im89OracleA im89OracleS`) at lengths
`4 * r + 2 * j + 1` for `j = 0, ..., r - 1` to reconstruct the `r`-bit word `w`. -/
def readWordFromSProg : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.iter (.var 1) (.const [])
        (.binOp .concat (.var 0)
          (.query (.binOp .concat (.const [true])
            (.binOp .concat (.var 2)
              (.binOp .concat (.binOp .concat (.var 1) (.var 1)) (.const [true]))))))))

/-- `readWordFromSProg` reconstructs `w` when `findStageForLen r = some k` and `stageWord k = some w`,
within `80 * (r + 1) ^ 2 + 200` steps relative to `joinOracle im89OracleA im89OracleS`. -/
theorem runsIn_readWordFromSProg {r k : Nat} {w : Word}
    (hf : findStageForLen r = some k) (hw : stageWord k = some w) :
    RunsIn (joinOracle im89OracleA im89OracleS) readWordFromSProg
      (pairWord (unary1 r) (unary1 (4 * r))) w (80 * (r + 1) ^ 2 + 200) := by
  set O := joinOracle im89OracleA im89OracleS
  set arg := pairWord (unary1 r) (unary1 (4 * r))
  set uR := unary1 r
  set u4R := unary1 (4 * r)
  have hwlen : w.length = r := by
    rw [stageWord_length hw, (findStageForLen_eq_some_iff r k).mp hf]
  have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var O 0 [arg])
  have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 1 [uR, arg])
  simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, arg, unpairWord_pairWord,
    Option.map_some, Option.getD_some] at h1 h2
  set env2 : List Word := [u4R, uR, arg]
  have hcnt := RunsInEnv.var O 1 env2
  simp only [env2, List.getD_cons_succ, List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.const O [] env2
  let seq : Nat → Word := fun j => w.take j
  have hstep : ∀ j < uR.length,
      RunsInEnv O
        (.binOp .concat (.var 0)
          (.query (.binOp .concat (.const [true])
            (.binOp .concat (.var 2)
              (.binOp .concat (.binOp .concat (.var 1) (.var 1)) (.const [true]))))))
        (seq j :: unary1 j :: env2) (seq (j + 1)) (60 * r + 60) := by
    intro j hj
    have hjr : j < r := by simpa [uR, unary1] using hj
    set envS : List Word := seq j :: unary1 j :: env2
    have h2j_run := RunsInEnv.binOp .concat (RunsInEnv.var O 1 envS) (RunsInEnv.var O 1 envS)
    have h2j1_run := RunsInEnv.binOp .concat h2j_run (RunsInEnv.const O [true] envS)
    have h4r_run := RunsInEnv.binOp .concat (RunsInEnv.var O 2 envS) h2j1_run
    have hq_arg := RunsInEnv.binOp .concat (RunsInEnv.const O [true] envS) h4r_run
    have hq := RunsInEnv.query hq_arg
    have hcat := RunsInEnv.binOp .concat (RunsInEnv.var O 0 envS) hq
    simp only [envS, env2, List.getD_cons_zero, List.getD_cons_succ, evalBinOp,
      List.singleton_append, u4R] at hcat
    have hu_eq : unary1 (4 * r) ++ (unary1 j ++ unary1 j ++ [true]) =
        unary1 (4 * r + 2 * j + 1) := by
      have h1 : unary1 j ++ unary1 j = unary1 (2 * j) := by rw [← unary1_add]; congr 1; omega
      have h2 : unary1 (2 * j) ++ [true] = unary1 (2 * j + 1) := (unary1_add (2 * j) 1).symm
      rw [h1, h2, ← unary1_add, Nat.add_assoc]
    rw [hu_eq] at hcat
    have hObit : O (true :: unary1 (4 * r + 2 * j + 1)) = w.getD j false := by
      simp only [O, joinOracle]; exact im89OracleS_bit hf hw hjr
    rw [hObit] at hcat
    have htake : seq j ++ [w.getD j false] = seq (j + 1) := by
      simp only [seq, List.take_add_one]
      have hget : w[j]? = some (w.getD j false) := by
        rw [List.getElem?_eq_getElem (by omega : j < w.length)]
        simp [List.getD, List.getElem?_eq_getElem (by omega : j < w.length)]
      rw [hget]; rfl
    rw [htake] at hcat
    refine RunsInEnv.mono hcat ?_
    have hlen_take : (seq j).length = j := List.length_take_of_le (by omega)
    simp only [unary1, List.length_replicate, List.length_cons, List.length_nil,
      List.length_append, hlen_take] at *
    omega
  have hiter := RunsInEnv.iter seq hcnt hinit hstep
  have htake_all : seq uR.length = w := by
    have : uR.length = w.length := by simp [uR, unary1, hwlen]
    simp only [seq, this, List.take_length]
  rw [htake_all] at hiter
  have hfull := RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hiter)
  refine RunsIn.mono hfull ?_
  have harglen : arg.length = 6 * r + 1 := by
    simp only [arg, pairWord_length, unary1, List.length_replicate]; omega
  have hurlen : uR.length = r := by simp [uR, unary1]
  simp only [arg, hurlen, pairWord_length, unary1, List.length_replicate, List.length_nil] at *
  nlinarith

/-- Reconstructs the encoded table of all strings in `diagOracleD` of length `< m` from
input `unary1 m` by scanning `r = 0, ..., m - 1` against `im89OracleS`. -/
def reconstructDTableProg : OracleWordProg :=
  .iter (.var 0) (.const [])
    (.letIn (.binOp .concat (.var 1) (.var 1))
      (.letIn (.binOp .concat (.var 0) (.var 0))
        (.ifBit (.query (.binOp .concat (.const [true]) (.var 0)))
          (.binOp .pair (.call readWordFromSProg (.binOp .pair (.var 3) (.var 0))) (.var 2))
          (.var 2))))

/-- Pure specification of the word list reconstructed by `reconstructDTableProg` after `m` steps. -/
def reconstructedDList : Nat → List Word
  | 0 => []
  | r + 1 =>
    match findStageForLen r with
    | none => reconstructedDList r
    | some k =>
      match stageWord k with
      | none => reconstructedDList r
      | some w => w :: reconstructedDList r

/-- Length bound on `encodeWordList (reconstructedDList m)`: at most `m * (2 * m + 1)`. -/
theorem reconstructedDList_encode_length_le (m : Nat) :
    (encodeWordList (reconstructedDList m)).length ≤ m * (2 * m + 1) := by
  induction m with
  | zero => simp [reconstructedDList, encodeWordList]
  | succ r ih =>
    simp only [reconstructedDList]
    have hstep : r * (2 * r + 1) ≤ (r + 1) * (2 * (r + 1) + 1) := by nlinarith
    cases hf : findStageForLen r with
    | none => exact le_trans ih hstep
    | some k =>
      dsimp only
      cases hw : stageWord k with
      | none => exact le_trans ih hstep
      | some w =>
        have hwlen : w.length = r := by
          rw [stageWord_length hw, (findStageForLen_eq_some_iff r k).mp hf]
        simp only [encodeWordList, pairWord_length, hwlen]
        nlinarith

private theorem reconstructedDList_length_lt :
    ∀ (m : Nat) (v : Word), v ∈ reconstructedDList m → v.length < m := by
  intro m
  induction m with
  | zero => simp [reconstructedDList]
  | succ a iha =>
    intro v hv
    simp only [reconstructedDList] at hv
    cases hfa : findStageForLen a with
    | none => rw [hfa] at hv; exact Nat.lt_succ_of_lt (iha v hv)
    | some ka =>
      rw [hfa] at hv; dsimp only at hv
      cases hwa : stageWord ka with
      | none => rw [hwa] at hv; exact Nat.lt_succ_of_lt (iha v hv)
      | some wa =>
        rw [hwa] at hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · have := stageWord_length hwa; have := (findStageForLen_eq_some_iff a ka).mp hfa; omega
        · exact Nat.lt_succ_of_lt (iha v hv')

/-- `encodeWordList (reconstructedDList m)` agrees with `diagOracleD` on every string of
length `< m`. -/
theorem memEncodedWordList_reconstructedDList (m : Nat) (u : Word) (hu : u.length < m) :
    memEncodedWordList (encodeWordList (reconstructedDList m)) u = diagOracleD u := by
  rw [memEncodedWordList_encodeWordList]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, diagOracleD_eq_true_iff]
  induction m with
  | zero => omega
  | succ r ih =>
    simp only [reconstructedDList]
    by_cases hlt : u.length < r
    · cases hf : findStageForLen r with
      | none => exact ih hlt
      | some k =>
        dsimp only
        cases hw : stageWord k with
        | none => exact ih hlt
        | some w =>
          simp only [List.mem_cons]
          have hne : u ≠ w := by
            intro h; subst h
            have := stageWord_length hw; have := (findStageForLen_eq_some_iff r k).mp hf; omega
          simp only [hne, false_or]; exact ih hlt
    · have heq : u.length = r := by omega
      cases hf : findStageForLen r with
      | none =>
        constructor
        · intro hmem; have := reconstructedDList_length_lt r u hmem; omega
        · rintro ⟨k, hwk⟩
          have hlen := stageWord_length hwk
          have hsome := (findStageForLen_eq_some_iff r k).mpr (by omega)
          rw [hf] at hsome; cases hsome
      | some k =>
        dsimp only
        have hklen : stageHeight k = r := (findStageForLen_eq_some_iff r k).mp hf
        cases hw : stageWord k with
        | none =>
          constructor
          · intro hmem; have := reconstructedDList_length_lt r u hmem; omega
          · rintro ⟨j, hwj⟩
            have hj : stageHeight j = r := by have := stageWord_length hwj; omega
            have hjk : j = k := stageHeight_strictMono.injective (hj.trans hklen.symm)
            subst hjk; rw [hw] at hwj; cases hwj
        | some w =>
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hmem)
            · exact ⟨k, hw⟩
            · have := reconstructedDList_length_lt r u hmem; omega
          · rintro ⟨j, hwj⟩
            have hj : stageHeight j = r := by have := stageWord_length hwj; omega
            have hjk : j = k := stageHeight_strictMono.injective (hj.trans hklen.symm)
            subst hjk; rw [hw] at hwj; cases hwj; exact Or.inl rfl

/-- `reconstructDTableProg` computes `encodeWordList (reconstructedDList m)` on input `unary1 m`
within `160 * (m + 1) ^ 3 + 500` steps relative to `joinOracle im89OracleA im89OracleS`. -/
theorem runsIn_reconstructDTableProg (m : Nat) :
    RunsIn (joinOracle im89OracleA im89OracleS) reconstructDTableProg
      (unary1 m) (encodeWordList (reconstructedDList m)) (160 * (m + 1) ^ 3 + 500) := by
  set O := joinOracle im89OracleA im89OracleS
  set uM := unary1 m
  have hcnt := RunsInEnv.var O 0 [uM]
  simp only [List.getD_cons_zero] at hcnt
  have hinit := RunsInEnv.const O [] [uM]
  let seq : Nat → Word := fun r => encodeWordList (reconstructedDList r)
  have hstep : ∀ r < uM.length,
      RunsInEnv O
        (.letIn (.binOp .concat (.var 1) (.var 1))
          (.letIn (.binOp .concat (.var 0) (.var 0))
            (.ifBit (.query (.binOp .concat (.const [true]) (.var 0)))
              (.binOp .pair (.call readWordFromSProg (.binOp .pair (.var 3) (.var 0))) (.var 2))
              (.var 2))))
        (seq r :: unary1 r :: [uM]) (seq (r + 1)) (140 * (m + 1) ^ 2 + 350) := by
    intro r hr
    have hrm : r < m := by simpa [uM, unary1] using hr
    set acc := seq r
    have hacclen : acc.length ≤ r * (2 * r + 1) := reconstructedDList_encode_length_le r
    set env0 : List Word := [acc, unary1 r, uM]
    have hs1 := RunsInEnv.binOp .concat (RunsInEnv.var O 1 env0) (RunsInEnv.var O 1 env0)
    simp only [env0, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hs1
    have h2r : unary1 r ++ unary1 r = unary1 (2 * r) := by rw [← unary1_add]; congr 1; omega
    rw [h2r] at hs1
    set env1 : List Word := unary1 (2 * r) :: env0
    have hs2 := RunsInEnv.binOp .concat (RunsInEnv.var O 0 env1) (RunsInEnv.var O 0 env1)
    simp only [env1, List.getD_cons_zero, evalBinOp] at hs2
    have h4r : unary1 (2 * r) ++ unary1 (2 * r) = unary1 (4 * r) := by
      rw [← unary1_add]; congr 1; omega
    rw [h4r] at hs2
    set env2 : List Word := unary1 (4 * r) :: env1
    have hmq := RunsInEnv.query
      (RunsInEnv.binOp .concat (RunsInEnv.const O [true] env2) (RunsInEnv.var O 0 env2))
    simp only [env2, List.getD_cons_zero, evalBinOp, List.singleton_append] at hmq
    have hOm : O (true :: unary1 (4 * r)) =
        match findStageForLen r with | none => false | some k => (stageWord k).isSome := by
      simp only [O, joinOracle]; exact im89OracleS_marker r
    rw [hOm] at hmq
    cases hf : findStageForLen r with
    | none =>
      rw [hf] at hmq; dsimp only at hmq
      have hbr := RunsInEnv.var O 2 env2
      simp only [env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero] at hbr
      have hif := RunsInEnv.ifBit_false
        (t := .binOp .pair (.call readWordFromSProg (.binOp .pair (.var 3) (.var 0))) (.var 2))
        hmq rfl hbr
      have heq_seq : acc = seq (r + 1) := by simp [seq, acc, reconstructedDList, hf]
      rw [heq_seq] at hif
      refine RunsInEnv.mono (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif)) ?_
      rw [← heq_seq]
      simp only [unary1, List.length_replicate, List.length_cons, List.length_nil] at *
      nlinarith
    | some k =>
      cases hw : stageWord k with
      | none =>
        rw [hf] at hmq; dsimp only at hmq; rw [hw] at hmq; simp only [Option.isSome_none] at hmq
        have hbr := RunsInEnv.var O 2 env2
        simp only [env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero] at hbr
        have hif := RunsInEnv.ifBit_false
          (t := .binOp .pair (.call readWordFromSProg (.binOp .pair (.var 3) (.var 0))) (.var 2))
          hmq rfl hbr
        have heq_seq : acc = seq (r + 1) := by simp [seq, acc, reconstructedDList, hf, hw]
        rw [heq_seq] at hif
        refine RunsInEnv.mono (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif)) ?_
        rw [← heq_seq]
        simp only [unary1, List.length_replicate, List.length_cons, List.length_nil] at *
        nlinarith
      | some w =>
        rw [hf] at hmq; dsimp only at hmq; rw [hw] at hmq; simp only [Option.isSome_some] at hmq
        have hwlen : w.length = r := by
          rw [stageWord_length hw, (findStageForLen_eq_some_iff r k).mp hf]
        have harg := RunsInEnv.binOp .pair (RunsInEnv.var O 3 env2) (RunsInEnv.var O 0 env2)
        simp only [env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at harg
        have hcall := RunsInEnv.call harg (runsIn_readWordFromSProg hf hw)
        have hbr := RunsInEnv.binOp .pair hcall (RunsInEnv.var O 2 env2)
        simp only [env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hbr
        have hif := RunsInEnv.ifBit_true (f := .var 2) hmq rfl hbr
        have heq_seq : pairWord w acc = seq (r + 1) := by
          simp [seq, acc, reconstructedDList, hf, hw, encodeWordList]
        rw [heq_seq] at hif
        refine RunsInEnv.mono (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif)) ?_
        simp only [unary1, List.length_replicate, List.length_cons, List.length_nil, hwlen] at *
        nlinarith
  have hiter := RunsInEnv.iter seq hcnt hinit hstep
  have hum : uM.length = m := by simp [uM, unary1]
  rw [hum] at hiter
  refine RunsIn.mono hiter ?_
  simp only [List.length_nil] at *
  nlinarith

/-! ## Section 3: Flagship Theorems 1 & 2 (`NP^A ⊆ P^{A ⊕ S} ∧ P^A ≠ NP^A` and KL Barrier) -/

/-- Explicit witness language `im89WitnessLang` separating `P^A` from `NP^A`:
accepts `1^n` iff `diagOracleD` contains some word of length `n`. -/
def im89WitnessLang (x : Word) : Bool :=
  x.all (· == true) && (wordsOfLen x.length).any (fun w => diagOracleD w)

/-- Explicit `NP^A` verifier program for `im89WitnessLang`. -/
def im89WitnessVerifier : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.binOp .andBit
        (.binOp .eqWord (.var 1) (.unOp .lenUnary (.var 1)))
        (.binOp .andBit
          (.binOp .eqWord (.unOp .lenUnary (.var 0)) (.unOp .lenUnary (.var 1)))
          (.query (.binOp .concat (.const [true]) (.var 0))))))

/-- `im89WitnessLang` belongs to `NP^{im89OracleA}`. -/
theorem im89WitnessLang_in_np : InNPRel im89OracleA im89WitnessLang := by
  refine ⟨im89WitnessVerifier, ⟨1, 1⟩, ⟨30, 1⟩, ?_, ?_⟩
  · intro z
    set x := (unpairWord z).map Prod.fst |>.getD []
    set w := (unpairWord z).map Prod.snd |>.getD []
    have hxle : x.length ≤ z.length := by
      cases hu : unpairWord z with
      | none => simp [x, hu]
      | some p =>
        rcases p with ⟨a, b⟩
        have hlen := pairWord_length a b; rw [← unpairWord_sound hu] at hlen
        simp only [x, hu, Option.map_some, Option.getD_some]; omega
    have hwle : w.length ≤ z.length := by
      cases hu : unpairWord z with
      | none => simp [w, hu]
      | some p =>
        rcases p with ⟨a, b⟩
        have hlen := pairWord_length a b; rw [← unpairWord_sound hu] at hlen
        simp only [w, hu, Option.map_some, Option.getD_some]; omega
    have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var im89OracleA 0 [z])
    have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var im89OracleA 1 [x, z])
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp] at h1 h2
    set env2 : List Word := [w, x, z]
    have hc1 := RunsInEnv.binOp .eqWord (RunsInEnv.var im89OracleA 1 env2)
      (RunsInEnv.unOp .lenUnary (RunsInEnv.var im89OracleA 1 env2))
    have hc2 := RunsInEnv.binOp .eqWord
      (RunsInEnv.unOp .lenUnary (RunsInEnv.var im89OracleA 0 env2))
      (RunsInEnv.unOp .lenUnary (RunsInEnv.var im89OracleA 1 env2))
    have hc3 := RunsInEnv.query
      (RunsInEnv.binOp .concat (RunsInEnv.const im89OracleA [true] env2)
        (RunsInEnv.var im89OracleA 0 env2))
    have hand := RunsInEnv.binOp .andBit hc1 (RunsInEnv.binOp .andBit hc2 hc3)
    simp only [env2, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
      List.singleton_append, List.headD_cons, im89OracleA, joinOracle] at hand
    set b := (decide (x = unary1 x.length) &&
      (decide (unary1 w.length = unary1 x.length) && diagOracleD w))
    refine ⟨b, RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hand)) ?_⟩
    simp only [PolyBound.eval, Nat.pow_one, unary1, List.length_replicate,
      List.length_cons, List.length_nil] at *
    omega
  · intro x
    have hrun : ∀ w : Word, RunsIn im89OracleA im89WitnessVerifier (pairWord x w)
        [decide (x = unary1 x.length) &&
          (decide (unary1 w.length = unary1 x.length) && diagOracleD w)]
        ((⟨30, 1⟩ : PolyBound).eval (pairWord x w).length) := by
      intro w
      set z := pairWord x w
      have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var im89OracleA 0 [z])
      have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var im89OracleA 1 [x, z])
      simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, z, unpairWord_pairWord,
        Option.map_some, Option.getD_some] at h1 h2
      set env2 : List Word := [w, x, z]
      have hc1 := RunsInEnv.binOp .eqWord (RunsInEnv.var im89OracleA 1 env2)
        (RunsInEnv.unOp .lenUnary (RunsInEnv.var im89OracleA 1 env2))
      have hc2 := RunsInEnv.binOp .eqWord
        (RunsInEnv.unOp .lenUnary (RunsInEnv.var im89OracleA 0 env2))
        (RunsInEnv.unOp .lenUnary (RunsInEnv.var im89OracleA 1 env2))
      have hc3 := RunsInEnv.query
        (RunsInEnv.binOp .concat (RunsInEnv.const im89OracleA [true] env2)
          (RunsInEnv.var im89OracleA 0 env2))
      have hand := RunsInEnv.binOp .andBit hc1 (RunsInEnv.binOp .andBit hc2 hc3)
      simp only [env2, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
        List.singleton_append, List.headD_cons, im89OracleA, joinOracle] at hand
      refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hand)) ?_
      simp only [z, pairWord_length, PolyBound.eval, Nat.pow_one, unary1,
        List.length_replicate, List.length_cons, List.length_nil] at *
      omega
    simp only [im89WitnessLang, Bool.and_eq_true, List.any_eq_true, mem_wordsOfLen_iff]
    constructor
    · rintro ⟨hall, w, hwlen, hdw⟩
      refine ⟨w, by simp [PolyBound.eval]; omega, ?_⟩
      have hrunw := hrun w
      have hxu : x = unary1 x.length := eq_unary1_of_all_true hall
      have hb : (decide (x = unary1 x.length) &&
          (decide (unary1 w.length = unary1 x.length) && diagOracleD w)) = true := by
        rw [decide_eq_true hxu, decide_eq_true (congrArg unary1 hwlen), hdw]; rfl
      rw [hb] at hrunw; exact hrunw
    · rintro ⟨w, _, hacc⟩
      have heq := RunsIn.unique (hrun w) hacc
      have hb : (decide (x = unary1 x.length) &&
          (decide (unary1 w.length = unary1 x.length) && diagOracleD w)) = true := by
        injection heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with ⟨hxu, hwu, hdw⟩
      have hall : x.all (· == true) = true := by rw [hxu]; simp [unary1]
      have hwlen : w.length = x.length := unary1_injective hwu
      exact ⟨hall, w, hwlen, hdw⟩

private theorem stageWordsUpTo_succ (k : Nat) :
    stageWordsUpTo (k + 1) =
      match stageWord k with
      | none => stageWordsUpTo k
      | some w => w :: stageWordsUpTo k := rfl

/-- `im89WitnessLang` does NOT belong to `P^{im89OracleA}`. -/
theorem im89WitnessLang_not_in_p : ¬ InPRel im89OracleA im89WitnessLang := by
  rintro ⟨p, B, hdec⟩
  set k := Nat.pair (encodeProg p) (Nat.pair B.coeff B.deg)
  have htrip : decodeStageTriple k = (encodeProg p, B.coeff, B.deg) :=
    decodeStageTriple_surj (encodeProg p) B.coeff B.deg
  set e := stageHeight k
  set t := B.coeff * (e + 1) ^ B.deg
  have ht_eq : B.eval (unary1 e).length = t := by simp [PolyBound.eval, unary1, t]
  have hp_dec : decodeProg (encodeProg p) = p := decodeProg_encodeProg p
  have hnext : t + 2 ≤ stageHeight (k + 1) := by
    have := stageBudget_add_two_le_next k
    rw [htrip] at this; exact this
  have hthresh : polyExpThreshold B.coeff B.deg ≤ e := by
    have := polyExpThreshold_le_stageHeight k
    rw [htrip] at this; exact this
  have ht_lt_exp : t < 2 ^ e := poly_lt_two_pow_of_ge_threshold B.coeff B.deg e hthresh
  set Ak : Oracle := joinOracle baseOracleB (fun u => decide (u ∈ stageWordsUpTo k))
  set qs := evalQueries Ak p t [unary1 e]
  have hrun_real := hdec (unary1 e)
  rw [ht_eq] at hrun_real
  obtain ⟨rem_real, hrem_real⟩ := hrun_real
  have hsw_eq : stageWord k =
      match evalFuel Ak p t [unary1 e] with
      | some ([true], _) => none
      | _ => (wordsOfLen e).find? (fun w => !decide ((true :: w) ∈ qs)) := by
    rw [stageWord, stageChoice, htrip]; dsimp only; rw [hp_dec]
  have hnot_true : (∀ rem, evalFuel Ak p t [unary1 e] ≠ some ([true], rem)) → False := by
    intro hne_true
    have hqlen : qs.length ≤ t := evalQueries_length_le Ak p t [unary1 e]
    have hex : ∃ w ∈ wordsOfLen e, (!decide ((true :: w) ∈ qs)) = true := by
      by_contra hnone; push Not at hnone
      have hsub : (wordsOfLen e).map (List.cons true) ⊆ qs := by
        intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
        have := hnone w hw; simpa using this
      have hnodup : ((wordsOfLen e).map (List.cons true)).Nodup :=
        (wordsOfLen_nodup e).map fun _ _ h => (List.cons.inj h).2
      have hcard : ((wordsOfLen e).map (List.cons true)).length ≤ qs.length := by
        calc ((wordsOfLen e).map (List.cons true)).length
            = ((wordsOfLen e).map (List.cons true)).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ qs.toFinset.card := Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
          _ ≤ qs.length := List.toFinset_card_le qs
      rw [List.length_map, wordsOfLen_length] at hcard; omega
    obtain ⟨w0, hw0_mem, hw0_ok⟩ := hex
    have hfind_isSome : ((wordsOfLen e).find? (fun w => !decide ((true :: w) ∈ qs))).isSome = true :=
      List.find?_isSome.mpr ⟨w0, hw0_mem, hw0_ok⟩
    cases hfind : (wordsOfLen e).find? (fun w => !decide ((true :: w) ∈ qs)) with
    | none => simp [hfind] at hfind_isSome
    | some wk =>
      have hsw : stageWord k = some wk := by
        rw [hsw_eq]
        cases hAk : evalFuel Ak p t [unary1 e] with
        | none => exact hfind
        | some r =>
          rcases r with ⟨v, rem⟩
          cases v with
          | nil => exact hfind
          | cons b bs =>
            cases b with
            | false => exact hfind
            | true =>
              cases bs with
              | nil => exact False.elim (hne_true rem hAk)
              | cons _ _ => exact hfind
      have hwk_len : wk.length = e := stageWord_length hsw
      have hwk_notq : (true :: wk) ∉ qs := by have := List.find?_some hfind; simpa using this
      have hag : ∀ q ∈ qs, Ak q = im89OracleA q := by
        intro q hq
        have hqlt := evalQueries_word_length_lt Ak p t [unary1 e] q hq
        cases q with
        | nil => rfl
        | cons tag u =>
          cases tag with
          | false => rfl
          | true =>
            have hult : u.length < stageHeight (k + 1) := by simp only [List.length_cons] at hqlt; omega
            have hne : u ≠ wk := fun heq => hwk_notq (heq ▸ hq)
            simp only [Ak, im89OracleA, joinOracle]
            rw [diagOracleD_eq_stageWordsUpTo_of_lt (k + 1) u hult, stageWordsUpTo_succ, hsw]
            simp [hne]
      have hcongr := (evalFuel_congr_of_agree_on_queries Ak im89OracleA t p [unary1 e] hag).1
      rw [hrem_real] at hcongr
      have hLtrue : im89WitnessLang (unary1 e) = true := by
        simp only [im89WitnessLang, Bool.and_eq_true, List.any_eq_true, mem_wordsOfLen_iff,
          unary1, List.length_replicate]
        exact ⟨by simp, wk, hwk_len, (diagOracleD_eq_true_iff wk).mpr ⟨k, hsw⟩⟩
      rw [hLtrue] at hcongr
      exact hne_true rem_real hcongr
  by_cases htrue : ∃ rem, evalFuel Ak p t [unary1 e] = some ([true], rem)
  · obtain ⟨rem, hAk⟩ := htrue
    have hsw : stageWord k = none := by rw [hsw_eq, hAk]
    have hupd : stageWordsUpTo (k + 1) = stageWordsUpTo k := by rw [stageWordsUpTo_succ, hsw]
    have hag : ∀ q ∈ qs, Ak q = im89OracleA q := by
      intro q hq
      have hqlt := evalQueries_word_length_lt Ak p t [unary1 e] q hq
      cases q with
      | nil => rfl
      | cons tag u =>
        cases tag with
        | false => rfl
        | true =>
          have hult : u.length < stageHeight (k + 1) := by simp only [List.length_cons] at hqlt; omega
          simp only [Ak, im89OracleA, joinOracle]
          rw [diagOracleD_eq_stageWordsUpTo_of_lt (k + 1) u hult, hupd]
    have hcongr := (evalFuel_congr_of_agree_on_queries Ak im89OracleA t p [unary1 e] hag).1
    rw [hAk, hrem_real] at hcongr
    have hLtrue : im89WitnessLang (unary1 e) = true :=
      (List.cons.inj (congrArg Prod.fst (Option.some.inj hcongr))).1.symm
    simp only [im89WitnessLang, Bool.and_eq_true, List.any_eq_true, mem_wordsOfLen_iff,
      unary1, List.length_replicate] at hLtrue
    rcases hLtrue with ⟨_, w, hwlen, hdw⟩
    obtain ⟨j, hwj⟩ := (diagOracleD_eq_true_iff w).mp hdw
    have hjlen : stageHeight j = e := (stageWord_length hwj).symm.trans hwlen
    have hjk : j = k := stageHeight_strictMono.injective hjlen
    subst hjk; rw [hsw] at hwj; cases hwj
  · push Not at htrue
    exact hnot_true htrue

/-- Every language in `NP^{im89OracleA}` is decided in `P^{im89OracleA ⊕ im89OracleS}` by
reconstructing the prefix table of `diagOracleD` from `im89OracleS` and issuing a single query to
`baseOracleB`. -/
theorem im89_np_subset_p_join_sparse (L : Lang) (hL : InNPRel im89OracleA L) :
    InPRel (joinOracle im89OracleA im89OracleS) L := by
  obtain ⟨V, B_w, B_t, hVtot, hViff⟩ := hL
  set O := joinOracle im89OracleA im89OracleS
  let B_in : PolyBound := (⟨2, 1⟩ : PolyBound).add B_w
  let B_t' : PolyBound := B_t.comp B_in
  let prog : OracleWordProg :=
    .letIn (polyBoundProg B_t')
      (.letIn (.call (polyBoundProg B_w) (.var 1))
        (.letIn (.call reconstructDTableProg (.var 1))
          (.query (.binOp .concat (.const [false, false])
            (.binOp .pair (.var 2)
              (.binOp .pair (.var 1)
                (.binOp .pair (.const (unary1 (encodeProg V)))
                  (.binOp .pair (.var 3) (.var 0)))))))))
  let B_p1 := polyBoundProgBudget B_t'
  let B_p2 := polyBoundProgBudget B_w
  let B_c := B_t'.add (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩)))
  let C := B_c.coeff + encodeProg V + 10
  let B_tot : PolyBound := ⟨400 * C * C * C + 2000, 3 * max B_c.deg 1⟩
  refine ⟨prog, B_tot, fun x => ?_⟩
  set tB := B_t'.eval x.length
  set wB := B_w.eval x.length
  set dTab := encodeWordList (reconstructedDList tB)
  have h1 := runsIn_polyBoundProg O B_t' x
  have h2 := RunsInEnv.call (RunsInEnv.var O 1 [unary1 tB, x]) (runsIn_polyBoundProg O B_w x)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h2
  set env2 : List Word := [unary1 wB, unary1 tB, x]
  have h3 := RunsInEnv.call (RunsInEnv.var O 1 env2) (runsIn_reconstructDTableProg tB)
  simp only [env2, List.getD_cons_succ, List.getD_cons_zero] at h3
  set env3 : List Word := dTab :: env2
  have hp4 := RunsInEnv.binOp .pair (RunsInEnv.var O 3 env3) (RunsInEnv.var O 0 env3)
  have hp3 := RunsInEnv.binOp .pair (RunsInEnv.const O (unary1 (encodeProg V)) env3) hp4
  have hp2 := RunsInEnv.binOp .pair (RunsInEnv.var O 1 env3) hp3
  have hp1 := RunsInEnv.binOp .pair (RunsInEnv.var O 2 env3) hp2
  have hqarg := RunsInEnv.binOp .concat (RunsInEnv.const O [false, false] env3) hp1
  have hq := RunsInEnv.query hqarg
  simp only [env3, env2, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hq
  have hcat_q : [false, false] ++ encodeBQuery tB wB (encodeProg V) x dTab =
      false :: false :: encodeBQuery tB wB (encodeProg V) x dTab := rfl
  have hqval : O ([false, false] ++
      pairWord (unary1 tB) (pairWord (unary1 wB)
        (pairWord (unary1 (encodeProg V)) (pairWord x dTab)))) = L x := by
    change O (false :: false :: encodeBQuery tB wB (encodeProg V) x dTab) = L x
    simp only [O, im89OracleA, joinOracle]
    apply Bool.eq_iff_iff.mpr
    rw [baseOracleB_encodeBQuery diagOracleD tB wB (encodeProg V) x dTab
      (memEncodedWordList_reconstructedDList tB), decodeProg_encodeProg, hViff x]
    constructor
    · rintro ⟨w, hw, hrun⟩
      have hplen : (pairWord x w).length ≤ B_in.eval x.length := by
        have h1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B_w x.length
        have h2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by
          simp [PolyBound.eval]
        rw [pairWord_length]; change _ ≤ ((⟨2, 1⟩ : PolyBound).add B_w).eval x.length; omega
      have ht_le : B_t.eval (pairWord x w).length ≤ tB :=
        le_trans (B_t.eval_mono hplen) (B_t.eval_comp_ge B_in x.length)
      obtain ⟨b, hb⟩ := hVtot (pairWord x w)
      have hb_mono := RunsIn.mono hb ht_le
      have heq := RunsIn.unique hb_mono hrun
      injection heq with hb_eq; subst hb_eq
      exact ⟨w, hw, hb⟩
    · rintro ⟨w, hw, hrun⟩
      have hplen : (pairWord x w).length ≤ B_in.eval x.length := by
        have h1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B_w x.length
        have h2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by
          simp [PolyBound.eval]
        rw [pairWord_length]; change _ ≤ ((⟨2, 1⟩ : PolyBound).add B_w).eval x.length; omega
      have ht_le : B_t.eval (pairWord x w).length ≤ tB :=
        le_trans (B_t.eval_mono hplen) (B_t.eval_comp_ge B_in x.length)
      exact ⟨w, hw, RunsIn.mono hrun ht_le⟩
  rw [hqval] at hq
  have hfull := RunsInEnv.letIn h1 (RunsInEnv.letIn h2 (RunsInEnv.letIn h3 hq))
  refine RunsIn.mono hfull ?_
  have hdlen : dTab.length ≤ tB * (2 * tB + 1) := reconstructedDList_encode_length_le tB
  have hN : 1 ≤ (x.length + 1) ^ max B_c.deg 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  set N := (x.length + 1) ^ max B_c.deg 1
  have hBc_le : B_c.eval x.length ≤ C * N := by
    unfold PolyBound.eval
    have hp := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left B_c.deg 1)
    have hcoeff : B_c.coeff ≤ C := by simp only [C]; omega
    exact Nat.mul_le_mul hcoeff hp
  have htB_le : tB ≤ C * N := by
    have := B_t'.eval_add_ge (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩))) x.length
    change tB + _ ≤ B_c.eval x.length at this; omega
  have hwB_le : wB ≤ C * N := by
    have h1 := B_t'.eval_add_ge (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩))) x.length
    have h2 := B_w.eval_add_ge (B_p1.add (B_p2.add ⟨2, 1⟩)) x.length
    change tB + _ ≤ B_c.eval x.length at h1; omega
  have hp1_le : B_p1.eval x.length ≤ C * N := by
    have h1 := B_t'.eval_add_ge (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩))) x.length
    have h2 := B_w.eval_add_ge (B_p1.add (B_p2.add ⟨2, 1⟩)) x.length
    have h3 := B_p1.eval_add_ge (B_p2.add ⟨2, 1⟩) x.length
    change tB + _ ≤ B_c.eval x.length at h1; omega
  have hp2_le : B_p2.eval x.length ≤ C * N := by
    have h1 := B_t'.eval_add_ge (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩))) x.length
    have h2 := B_w.eval_add_ge (B_p1.add (B_p2.add ⟨2, 1⟩)) x.length
    have h3 := B_p1.eval_add_ge (B_p2.add ⟨2, 1⟩) x.length
    have h4 := B_p2.eval_add_ge ⟨2, 1⟩ x.length
    change tB + _ ≤ B_c.eval x.length at h1; omega
  have hx_le : x.length ≤ C * N := by
    have h1 := B_t'.eval_add_ge (B_w.add (B_p1.add (B_p2.add ⟨2, 1⟩))) x.length
    have h2 := B_w.eval_add_ge (B_p1.add (B_p2.add ⟨2, 1⟩)) x.length
    have h3 := B_p1.eval_add_ge (B_p2.add ⟨2, 1⟩) x.length
    have h4 := B_p2.eval_add_ge ⟨2, 1⟩ x.length
    have h5 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
    change tB + _ ≤ B_c.eval x.length at h1; omega
  have henc_le : encodeProg V ≤ C * N := by
    have : encodeProg V ≤ C := by simp only [C]; omega
    exact le_trans this (Nat.le_mul_of_pos_right C (by omega))
  have hCN : 10 ≤ C * N := by
    have : 10 ≤ C := by simp only [C]; omega
    exact le_trans this (Nat.le_mul_of_pos_right C (by omega))
  have hBtot : B_tot.eval x.length = (400 * C * C * C + 2000) * (N * N * N) := by
    simp only [B_tot, PolyBound.eval, N]
    rw [show 3 * max B_c.deg 1 = max B_c.deg 1 * 3 by omega, Nat.pow_mul]
    ring
  have hcube : (tB + 1) ^ 3 ≤ (C * N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hsq : dTab.length ≤ 3 * (C * N) * (C * N) := by nlinarith
  rw [hBtot]
  simp only [unary1, List.length_replicate, pairWord_length, List.length_append,
    List.length_cons, List.length_nil] at *
  nlinarith

/-- **Flagship Theorem 1 (`im89_np_in_p_sparse_yet_p_neq_np`):**
There exist explicit computable oracles `A := im89OracleA` and `S := im89OracleS` such that:
1. `S` is a `1`-sparse tally oracle (`IsTally S`, `IsSparse S`, `∀ n, censusAt S n ≤ 1`);
2. Every language in `NP^A` is decided in `P^{A ⊕ S}` (`∀ L, InNPRel A L → InPRel (joinOracle A S) L`)
   and hence in `P^A/poly` (`∀ L, InNPRel A L → InPPolyRel A L`);
3. Yet `P^A ≠ NP^A` (`¬ (∀ L, InNPRel A L → InPRel A L)`), witnessed explicitly by
   `im89WitnessLang ∈ NP^A \ P^A`. -/
theorem im89_np_in_p_sparse_yet_p_neq_np :
    ∃ (A S : Oracle),
      IsTally S ∧
      IsSparse S ∧
      (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InNPRel A L → InPPolyRel A L) ∧
      (∃ Q : Lang, InNPRel A Q ∧ ¬ InPRel A Q) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L) := by
  refine ⟨im89OracleA, im89OracleS, im89OracleS_isTally, im89OracleS_isSparse,
    im89OracleS_census_le_one, im89_np_subset_p_join_sparse, ?_,
    ⟨im89WitnessLang, im89WitnessLang_in_np, im89WitnessLang_not_in_p⟩, ?_⟩
  · intro L hL
    exact inPRel_joinSparse_imp_inPPolyRel im89OracleS_isSparse (im89_np_subset_p_join_sparse L hL)
  · intro hall
    exact im89WitnessLang_not_in_p (hall im89WitnessLang im89WitnessLang_in_np)

/-- **Flagship Theorem 2 (`im89_relativized_kl_cannot_collapse_to_p`):**
Relativization barrier against upgrading Karp–Lipton to `P = NP`: neither
`(∀ O, (∀ L, InNPRel O L → InPPolyRel O L) → (∀ L, InNPRel O L → InPRel O L))` nor
`(∀ O, (∃ S, IsSparse S ∧ ∀ L, InNPRel O L → InPRel (joinOracle O S) L) →
  (∀ L, InNPRel O L → InPRel O L))` holds. -/
theorem im89_relativized_kl_cannot_collapse_to_p :
    (¬ ∀ O : Oracle, (∀ L : Lang, InNPRel O L → InPPolyRel O L) →
      (∀ L : Lang, InNPRel O L → InPRel O L)) ∧
    (¬ ∀ O : Oracle, (∃ S : Oracle, IsSparse S ∧ ∀ L : Lang, InNPRel O L → InPRel (joinOracle O S) L) →
      (∀ L : Lang, InNPRel O L → InPRel O L)) := by
  obtain ⟨A, S, _, hS, _, hNP_AS, hNP_ppoly, _, hneq⟩ := im89_np_in_p_sparse_yet_p_neq_np
  exact ⟨fun h => hneq (h A hNP_ppoly), fun h => hneq (h A ⟨S, hS, hNP_AS⟩)⟩

/-! ## Section 4: Oracle-Oblivious Clamping, Relativized Karp–Lipton Collapse & Flagship Theorem 3 -/

/-- Clamps every `.iter` count, initializer, and step output in `p` to length at most
`|(env.getD depth [])|`, ensuring oracle-independent polynomial-time termination while preserving
exact behavior whenever `p` halts within `|(env.getD depth [])|` steps. -/
def clampProg (depth : Nat) : OracleWordProg → OracleWordProg
  | .var i => if i < depth then .var i else .const []
  | .const w => .const w
  | .unOp op e => .unOp op (clampProg depth e)
  | .binOp op e₁ e₂ => .binOp op (clampProg depth e₁) (clampProg depth e₂)
  | .ifBit c t f => .ifBit (clampProg depth c) (clampProg depth t) (clampProg depth f)
  | .letIn e₁ e₂ => .letIn (clampProg depth e₁) (clampProg (depth + 1) e₂)
  | .call c a =>
    .call (unwrapPairForCall (clampProg 1 c)) (.binOp .pair (clampProg depth a) (.var depth))
  | .query e => .query (clampProg depth e)
  | .iter cnt init step =>
    .iter
      (.letIn (clampProg depth cnt)
        (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 1)))
          (.var 0) (.var (depth + 1))))
      (.letIn (clampProg depth init)
        (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 1)))
          (.var 0) (.const [])))
      (.letIn (clampProg (depth + 2) step)
        (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 3)))
          (.var 0) (.const [])))

/-- Polynomial output-length bound for `clampProg depth p` as a function of `max L C`. -/
def clampOutPoly : OracleWordProg → PolyBound
  | .var _ => ⟨1, 1⟩
  | .const w => ⟨w.length + 1, 0⟩
  | .unOp _ e => (clampOutPoly e).add ⟨1, 0⟩
  | .binOp _ e₁ e₂ =>
    let b₁ := clampOutPoly e₁
    let b₂ := clampOutPoly e₂
    ⟨2 * b₁.coeff + b₂.coeff + 1, max b₁.deg b₂.deg⟩
  | .ifBit _ t f => (clampOutPoly t).add (clampOutPoly f)
  | .letIn e₁ e₂ => (clampOutPoly e₂).comp ((clampOutPoly e₁).add ⟨1, 1⟩)
  | .call c a => (clampOutPoly c).comp ((clampOutPoly a).add ⟨1, 1⟩)
  | .query _ => ⟨1, 0⟩
  | .iter _ _ _ => ⟨1, 1⟩

/-- Polynomial step bound for `clampProg depth p` as a function of `max L C`. -/
def clampStepPoly : OracleWordProg → PolyBound
  | .var _ => ⟨2, 1⟩
  | .const w => ⟨w.length + 2, 0⟩
  | .unOp _ e => (clampStepPoly e).add ((clampOutPoly e).add ⟨4, 0⟩)
  | .binOp _ e₁ e₂ =>
    ((clampStepPoly e₁).add (clampStepPoly e₂)).add
      (((clampOutPoly e₁).add (clampOutPoly e₂)).add ⟨4, 0⟩)
  | .ifBit c t f =>
    (clampStepPoly c).add (((clampStepPoly t).add (clampStepPoly f)).add ⟨4, 0⟩)
  | .letIn e₁ e₂ =>
    let bIn := (clampOutPoly e₁).add ⟨1, 1⟩
    ((clampStepPoly e₁).add ((clampStepPoly e₂).comp bIn)).add ⟨4, 0⟩
  | .call c a =>
    let bIn := (clampOutPoly a).add ⟨1, 1⟩
    (((clampStepPoly a).add ((clampStepPoly c).comp bIn)).add
      ((⟨20, 0⟩ : PolyBound).mul bIn)).add ⟨40, 1⟩
  | .query e => (clampStepPoly e).add ((clampOutPoly e).add ⟨4, 0⟩)
  | .iter cnt init step =>
    let bCnt := (clampStepPoly cnt).add (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly cnt)).add ⟨20, 1⟩)
    let bInit := (clampStepPoly init).add (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly init)).add ⟨20, 1⟩)
    let bStep := (clampStepPoly step).add (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly step)).add ⟨20, 1⟩)
    (bCnt.add bInit).add (((⟨1, 1⟩ : PolyBound).mul (bStep.add ⟨10, 1⟩)).add ⟨20, 1⟩)

private theorem poly_eval_ge_id (N : Nat) : N ≤ (⟨1, 1⟩ : PolyBound).eval N := by
  simp [PolyBound.eval]

/-- **Oracle-Independent Termination (`clampProg_total`):**
For EVERY oracle `O`, `clampProg depth p` halts on every environment `env'` whose first `depth`
entries have length `≤ L` and whose slot `depth` holds `unary1 C`, within `(clampStepPoly p).eval
(max L C)` steps and with output length `≤ (clampOutPoly p).eval (max L C)`. -/
theorem clampProg_total (O : Oracle) (p : OracleWordProg) :
    ∀ (depth L C : Nat) (env' : List Word),
      (∀ i < depth, (env'.getD i []).length ≤ L) →
      env'.getD depth [] = unary1 C →
      ∃ v : Word,
        v.length ≤ (clampOutPoly p).eval (max L C) ∧
        RunsInEnv O (clampProg depth p) env' v ((clampStepPoly p).eval (max L C)) := by
  induction p with
  | var i =>
    intro depth L C env' hL _
    by_cases hi : i < depth
    · refine ⟨env'.getD i [], ?_, ?_⟩
      · have := hL i hi; simp only [clampOutPoly, PolyBound.eval, Nat.pow_one, Nat.one_mul]; omega
      · simp only [clampProg, hi, ↓reduceIte]
        have := hL i hi
        refine RunsInEnv.mono (RunsInEnv.var O i env') ?_
        simp only [clampStepPoly, PolyBound.eval, Nat.pow_one]; omega
    · refine ⟨[], by simp [clampOutPoly, PolyBound.eval], ?_⟩
      simp only [clampProg, hi, ↓reduceIte]
      refine RunsInEnv.mono (RunsInEnv.const O [] env') ?_
      simp only [clampStepPoly, PolyBound.eval, Nat.pow_one, List.length_nil]; omega
  | const w =>
    intro depth L C env' _ _
    refine ⟨w, by simp [clampOutPoly, PolyBound.eval], ?_⟩
    refine RunsInEnv.mono (RunsInEnv.const O w env') ?_
    simp only [clampStepPoly, PolyBound.eval, Nat.pow_zero, Nat.mul_one]; omega
  | unOp op e ih =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨w, hwlen, hrun⟩ := ih depth L C env' hL hC
    rw [← hN] at hwlen hrun
    refine ⟨evalUnOp op w, ?_, ?_⟩
    · have h1 := evalUnOp_length_le op w
      have h2 := (clampOutPoly e).eval_add_ge ⟨1, 0⟩ N
      have h3 : (⟨1, 0⟩ : PolyBound).eval N = 1 := by simp [PolyBound.eval]
      change (evalUnOp op w).length ≤ ((clampOutPoly e).add ⟨1, 0⟩).eval N; omega
    · refine RunsInEnv.mono (RunsInEnv.unOp op hrun) ?_
      have h1 := (clampStepPoly e).eval_add_ge ((clampOutPoly e).add ⟨4, 0⟩) N
      have h2 := (clampOutPoly e).eval_add_ge ⟨4, 0⟩ N
      have h3 : (⟨4, 0⟩ : PolyBound).eval N = 4 := by simp [PolyBound.eval]
      change _ ≤ ((clampStepPoly e).add ((clampOutPoly e).add ⟨4, 0⟩)).eval N
      omega
  | binOp op e₁ e₂ ih₁ ih₂ =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨w₁, hw₁, hrun₁⟩ := ih₁ depth L C env' hL hC
    obtain ⟨w₂, hw₂, hrun₂⟩ := ih₂ depth L C env' hL hC
    rw [← hN] at hw₁ hrun₁ hw₂ hrun₂
    refine ⟨evalBinOp op w₁ w₂, ?_, ?_⟩
    · have hlen := evalBinOp_length_le op w₁ w₂
      simp only [clampOutPoly, PolyBound.eval] at hw₁ hw₂ ⊢
      have hd1 := Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_left (clampOutPoly e₁).deg (clampOutPoly e₂).deg)
      have hd2 := Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_right (clampOutPoly e₁).deg (clampOutPoly e₂).deg)
      have hd3 : 1 ≤ (N + 1) ^ max (clampOutPoly e₁).deg (clampOutPoly e₂).deg :=
        Nat.one_le_pow _ _ (Nat.succ_pos N)
      have hm1 : (clampOutPoly e₁).coeff * (N + 1) ^ (clampOutPoly e₁).deg ≤
          (clampOutPoly e₁).coeff * (N + 1) ^ max (clampOutPoly e₁).deg (clampOutPoly e₂).deg :=
        Nat.mul_le_mul_left _ hd1
      have hm2 : (clampOutPoly e₂).coeff * (N + 1) ^ (clampOutPoly e₂).deg ≤
          (clampOutPoly e₂).coeff * (N + 1) ^ max (clampOutPoly e₁).deg (clampOutPoly e₂).deg :=
        Nat.mul_le_mul_left _ hd2
      nlinarith
    · refine RunsInEnv.mono (RunsInEnv.binOp op hrun₁ hrun₂) ?_
      have h1 := ((clampStepPoly e₁).add (clampStepPoly e₂)).eval_add_ge
        (((clampOutPoly e₁).add (clampOutPoly e₂)).add ⟨4, 0⟩) N
      have h2 := (clampStepPoly e₁).eval_add_ge (clampStepPoly e₂) N
      have h3 := ((clampOutPoly e₁).add (clampOutPoly e₂)).eval_add_ge ⟨4, 0⟩ N
      have h4 := (clampOutPoly e₁).eval_add_ge (clampOutPoly e₂) N
      have h5 : (⟨4, 0⟩ : PolyBound).eval N = 4 := by simp [PolyBound.eval]
      change _ ≤ (((clampStepPoly e₁).add (clampStepPoly e₂)).add
        (((clampOutPoly e₁).add (clampOutPoly e₂)).add ⟨4, 0⟩)).eval N
      omega
  | ifBit c t f ihc iht ihf =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨wc, _, hrc⟩ := ihc depth L C env' hL hC
    rw [← hN] at hrc
    have ho_add := (clampOutPoly t).eval_add_ge (clampOutPoly f) N
    have hs1 := (clampStepPoly c).eval_add_ge (((clampStepPoly t).add (clampStepPoly f)).add ⟨4, 0⟩) N
    have hs2 := ((clampStepPoly t).add (clampStepPoly f)).eval_add_ge ⟨4, 0⟩ N
    have hs3 := (clampStepPoly t).eval_add_ge (clampStepPoly f) N
    have hs4 : (⟨4, 0⟩ : PolyBound).eval N = 4 := by simp [PolyBound.eval]
    cases hb : wc.headD false with
    | true =>
      obtain ⟨wt, hwt, hrt⟩ := iht depth L C env' hL hC
      rw [← hN] at hwt hrt
      refine ⟨wt, by change wt.length ≤ ((clampOutPoly t).add (clampOutPoly f)).eval N; omega, ?_⟩
      refine RunsInEnv.mono (RunsInEnv.ifBit_true (f := clampProg depth f) hrc hb hrt) ?_
      change _ ≤ ((clampStepPoly c).add (((clampStepPoly t).add (clampStepPoly f)).add ⟨4, 0⟩)).eval N
      omega
    | false =>
      obtain ⟨wf, hwf, hrf⟩ := ihf depth L C env' hL hC
      rw [← hN] at hwf hrf
      refine ⟨wf, by change wf.length ≤ ((clampOutPoly t).add (clampOutPoly f)).eval N; omega, ?_⟩
      refine RunsInEnv.mono (RunsInEnv.ifBit_false (t := clampProg depth t) hrc hb hrf) ?_
      change _ ≤ ((clampStepPoly c).add (((clampStepPoly t).add (clampStepPoly f)).add ⟨4, 0⟩)).eval N
      omega
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨w₁, hw₁, hr₁⟩ := ih₁ depth L C env' hL hC
    rw [← hN] at hw₁ hr₁
    set bIn := (clampOutPoly e₁).add ⟨1, 1⟩
    have hadd : (clampOutPoly e₁).eval N + (⟨1, 1⟩ : PolyBound).eval N ≤ bIn.eval N :=
      (clampOutPoly e₁).eval_add_ge ⟨1, 1⟩ N
    have hid := poly_eval_ge_id N
    have hL' : ∀ i < depth + 1, ((w₁ :: env').getD i []).length ≤ bIn.eval N := by
      intro i hi
      cases i with
      | zero => simp only [List.getD_cons_zero]; omega
      | succ j =>
        simp only [List.getD_cons_succ]
        have := hL j (by omega); omega
    have hC' : (w₁ :: env').getD (depth + 1) [] = unary1 C := by
      simp only [List.getD_cons_succ]; exact hC
    have hmax_le : max (bIn.eval N) C ≤ bIn.eval N := by omega
    obtain ⟨w₂, hw₂, hr₂⟩ := ih₂ (depth + 1) (bIn.eval N) C (w₁ :: env') hL' hC'
    refine ⟨w₂, ?_, ?_⟩
    · have h1 := (clampOutPoly e₂).eval_mono hmax_le
      have h2 := (clampOutPoly e₂).eval_comp_ge bIn N
      exact le_trans hw₂ (le_trans h1 h2)
    · refine RunsInEnv.mono (RunsInEnv.letIn hr₁ hr₂) ?_
      have h1 := (clampStepPoly e₂).eval_mono hmax_le
      have h2 := (clampStepPoly e₂).eval_comp_ge bIn N
      have h3 := ((clampStepPoly e₁).add ((clampStepPoly e₂).comp bIn)).eval_add_ge ⟨4, 0⟩ N
      have h4 := (clampStepPoly e₁).eval_add_ge ((clampStepPoly e₂).comp bIn) N
      have h5 : (⟨4, 0⟩ : PolyBound).eval N = 4 := by simp [PolyBound.eval]
      change _ ≤ (((clampStepPoly e₁).add ((clampStepPoly e₂).comp bIn)).add ⟨4, 0⟩).eval N
      omega
  | call c a ihc iha =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨wa, hwa, hra⟩ := iha depth L C env' hL hC
    rw [← hN] at hwa hra
    set bIn := (clampOutPoly a).add ⟨1, 1⟩
    have hadd : (clampOutPoly a).eval N + (⟨1, 1⟩ : PolyBound).eval N ≤ bIn.eval N :=
      (clampOutPoly a).eval_add_ge ⟨1, 1⟩ N
    have hid := poly_eval_ge_id N
    have hmax_le : max (bIn.eval N) C ≤ bIn.eval N := by omega
    have hLc : ∀ i < 1, ([wa, unary1 C, pairWord wa (unary1 C)].getD i []).length ≤ bIn.eval N := by
      intro i hi; cases i with
      | zero => simp only [List.getD_cons_zero]; omega
      | succ _ => omega
    obtain ⟨vc, hvc, hrc⟩ := ihc 1 (bIn.eval N) C [wa, unary1 C, pairWord wa (unary1 C)] hLc rfl
    set P := pairWord wa (unary1 C)
    have hP_len : P.length = 2 * wa.length + C + 1 := by
      simp only [P, pairWord_length, unary1, List.length_replicate]
    have hpair := RunsInEnv.binOp .pair hra (RunsInEnv.var O depth env')
    simp only [hC, evalBinOp] at hpair
    have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 [P])
    have hfst := RunsInEnv.unOp .pairFst (RunsInEnv.var O 1 [unary1 C, P])
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, P, unpairWord_pairWord,
      Option.map_some, Option.getD_some] at hsnd hfst
    have hunwrap := RunsInEnv.letIn hsnd (RunsInEnv.letIn hfst hrc)
    have hcall := RunsInEnv.call hpair hunwrap
    refine ⟨vc, ?_, ?_⟩
    · exact le_trans hvc (le_trans ((clampOutPoly c).eval_mono hmax_le) ((clampOutPoly c).eval_comp_ge bIn N))
    · refine RunsInEnv.mono hcall ?_
      have h1 := (clampStepPoly c).eval_mono hmax_le
      have h2 := (clampStepPoly c).eval_comp_ge bIn N
      have h3 := (((clampStepPoly a).add ((clampStepPoly c).comp bIn)).add
        ((⟨20, 0⟩ : PolyBound).mul bIn)).eval_add_ge ⟨40, 1⟩ N
      have h4 := ((clampStepPoly a).add ((clampStepPoly c).comp bIn)).eval_add_ge
        ((⟨20, 0⟩ : PolyBound).mul bIn) N
      have h5 := (clampStepPoly a).eval_add_ge ((clampStepPoly c).comp bIn) N
      have h6 := (⟨20, 0⟩ : PolyBound).eval_mul_eq bIn N
      have h7 : (⟨20, 0⟩ : PolyBound).eval N = 20 := by simp [PolyBound.eval]
      have h8 : (⟨40, 1⟩ : PolyBound).eval N = 40 * (N + 1) := by simp [PolyBound.eval]
      rw [h7] at h6
      have hP_len' : (pairWord wa (List.replicate C true)).length = 2 * wa.length + C + 1 := by
        rw [pairWord_length, List.length_replicate]
      simp only [hP_len, hP_len', unary1, List.length_replicate] at *
      change _ ≤ ((((clampStepPoly a).add ((clampStepPoly c).comp bIn)).add
        ((⟨20, 0⟩ : PolyBound).mul bIn)).add ⟨40, 1⟩).eval N
      omega
  | query e ih =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨q, hq, hr⟩ := ih depth L C env' hL hC
    rw [← hN] at hq hr
    refine ⟨[O q], by simp [clampOutPoly, PolyBound.eval], ?_⟩
    refine RunsInEnv.mono (RunsInEnv.query hr) ?_
    have h1 := (clampStepPoly e).eval_add_ge ((clampOutPoly e).add ⟨4, 0⟩) N
    have h2 := (clampOutPoly e).eval_add_ge ⟨4, 0⟩ N
    have h3 : (⟨4, 0⟩ : PolyBound).eval N = 4 := by simp [PolyBound.eval]
    change _ ≤ ((clampStepPoly e).add ((clampOutPoly e).add ⟨4, 0⟩)).eval N
    omega
  | iter cnt init step ihc ihi ihs =>
    intro depth L C env' hL hC
    set N := max L C with hN
    obtain ⟨wc0, hwc0, hrc0⟩ := ihc depth L C env' hL hC
    rw [← hN] at hwc0 hrc0
    have hcmp_c := RunsInEnv.binOp .unaryLe
      (RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 (wc0 :: env')))
      (RunsInEnv.var O (depth + 1) (wc0 :: env'))
    simp only [List.getD_cons_zero, List.getD_cons_succ, hC, evalUnOp, evalBinOp,
      unary1, List.length_replicate] at hcmp_c
    have hcnt_cl : ∃ wc : Word, wc.length ≤ C ∧
        RunsInEnv O (.letIn (clampProg depth cnt)
          (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 1)))
            (.var 0) (.var (depth + 1)))) env' wc
          ((clampStepPoly cnt).eval N + 10 * (clampOutPoly cnt).eval N + 20 * (N + 1)) := by
      by_cases hle : wc0.length ≤ C
      · refine ⟨wc0, hle, ?_⟩
        have hbr := RunsInEnv.var O 0 (wc0 :: env')
        simp only [List.getD_cons_zero] at hbr
        have hif := RunsInEnv.ifBit_true (f := .var (depth + 1)) hcmp_c
          (by simp [List.headD, hle]) hbr
        refine RunsInEnv.mono (RunsInEnv.letIn hrc0 hif) ?_
        omega
      · refine ⟨unary1 C, by simp [unary1], ?_⟩
        have hbr := RunsInEnv.var O (depth + 1) (wc0 :: env')
        simp only [List.getD_cons_succ, hC] at hbr
        have hif := RunsInEnv.ifBit_false (t := .var 0) hcmp_c
          (by simp [List.headD, hle]) hbr
        refine RunsInEnv.mono (RunsInEnv.letIn hrc0 hif) ?_
        simp only [unary1, List.length_replicate] at *; omega
    obtain ⟨wc, hwc_le, hrc_cl⟩ := hcnt_cl
    obtain ⟨wi0, hwi0, hri0⟩ := ihi depth L C env' hL hC
    rw [← hN] at hwi0 hri0
    have hcmp_i := RunsInEnv.binOp .unaryLe
      (RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 (wi0 :: env')))
      (RunsInEnv.var O (depth + 1) (wi0 :: env'))
    simp only [List.getD_cons_zero, List.getD_cons_succ, hC, evalUnOp, evalBinOp,
      unary1, List.length_replicate] at hcmp_i
    have hinit_cl : ∃ wi : Word, wi.length ≤ C ∧
        RunsInEnv O (.letIn (clampProg depth init)
          (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 1)))
            (.var 0) (.const []))) env' wi
          ((clampStepPoly init).eval N + 10 * (clampOutPoly init).eval N + 20 * (N + 1)) := by
      by_cases hle : wi0.length ≤ C
      · refine ⟨wi0, hle, ?_⟩
        have hbr := RunsInEnv.var O 0 (wi0 :: env')
        simp only [List.getD_cons_zero] at hbr
        have hif := RunsInEnv.ifBit_true (f := .const []) hcmp_i
          (by simp [List.headD, hle]) hbr
        refine RunsInEnv.mono (RunsInEnv.letIn hri0 hif) ?_
        omega
      · refine ⟨[], by simp, ?_⟩
        have hbr := RunsInEnv.const O [] (wi0 :: env')
        have hif := RunsInEnv.ifBit_false (t := .var 0) hcmp_i
          (by simp [List.headD, hle]) hbr
        refine RunsInEnv.mono (RunsInEnv.letIn hri0 hif) ?_
        simp only [List.length_nil] at *; omega
    obtain ⟨wi, hwi_le, hri_cl⟩ := hinit_cl
    set tStep := (clampStepPoly step).eval N + 10 * (clampOutPoly step).eval N + 20 * (N + 1)
    have hstep_fn : ∀ (acc : Word) (idx : Nat), acc.length ≤ C → idx ≤ C →
        ∃ acc' : Word, acc'.length ≤ C ∧
          RunsInEnv O (.letIn (clampProg (depth + 2) step)
            (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 3)))
              (.var 0) (.const []))) (acc :: unary1 idx :: env') acc' tStep := by
      intro acc idx hacc hidx
      have hLs : ∀ i < depth + 2, ((acc :: unary1 idx :: env').getD i []).length ≤ N := by
        intro i hi; cases i with
        | zero => simp only [List.getD_cons_zero]; omega
        | succ j =>
          cases j with
          | zero => simp only [List.getD_cons_succ, List.getD_cons_zero, unary1, List.length_replicate]; omega
          | succ k => simp only [List.getD_cons_succ]; have := hL k (by omega); omega
      have hCs : (acc :: unary1 idx :: env').getD (depth + 2) [] = unary1 C := by
        simp only [List.getD_cons_succ]; exact hC
      have hmaxN : max N C = N := Nat.max_eq_left (le_max_right L C)
      obtain ⟨ws0, hws0, hrs0⟩ := ihs (depth + 2) N C (acc :: unary1 idx :: env') hLs hCs
      rw [hmaxN] at hws0 hrs0
      have hcmp_s := RunsInEnv.binOp .unaryLe
        (RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 (ws0 :: acc :: unary1 idx :: env')))
        (RunsInEnv.var O (depth + 3) (ws0 :: acc :: unary1 idx :: env'))
      simp only [List.getD_cons_zero, List.getD_cons_succ, hC, evalUnOp, evalBinOp,
        unary1, List.length_replicate] at hcmp_s
      by_cases hle : ws0.length ≤ C
      · refine ⟨ws0, hle, ?_⟩
        have hbr := RunsInEnv.var O 0 (ws0 :: acc :: unary1 idx :: env')
        simp only [List.getD_cons_zero] at hbr
        have hif := RunsInEnv.ifBit_true (f := .const []) hcmp_s
          (by simp [List.headD, hle]) hbr
        refine RunsInEnv.mono (RunsInEnv.letIn hrs0 hif) ?_
        simp only [tStep] at *; omega
      · refine ⟨[], by simp, ?_⟩
        have hbr := RunsInEnv.const O [] (ws0 :: acc :: unary1 idx :: env')
        have hif := RunsInEnv.ifBit_false (t := .var 0) hcmp_s
          (by simp [List.headD, hle]) hbr
        refine RunsInEnv.mono (RunsInEnv.letIn hrs0 hif) ?_
        simp only [tStep, List.length_nil] at *; omega
    have hseq_ex : ∀ k ≤ wc.length, ∃ seq : Nat → Word,
        seq 0 = wi ∧ (∀ j ≤ k, (seq j).length ≤ C) ∧
        (∀ j < k, RunsInEnv O (.letIn (clampProg (depth + 2) step)
          (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 3)))
            (.var 0) (.const []))) (seq j :: unary1 j :: env') (seq (j + 1)) tStep) := by
      intro k; induction k with
      | zero => intro _; exact ⟨fun _ => wi, rfl, fun _ _ => hwi_le, fun _ h => by omega⟩
      | succ k' ihk =>
        intro hk
        obtain ⟨seq, h0, hlen, hst⟩ := ihk (by omega)
        obtain ⟨acc', hacc', hrun'⟩ := hstep_fn (seq k') k' (hlen k' (le_refl _)) (by omega)
        let seq' : Nat → Word := fun j => if j ≤ k' then seq j else acc'
        refine ⟨seq', by simp [seq', h0], fun j hj => ?_, fun j hj => ?_⟩
        · by_cases hjk : j ≤ k'
          · simp only [seq', hjk, ↓reduceIte]; exact hlen j hjk
          · simp only [seq', hjk, ↓reduceIte]; exact hacc'
        · by_cases hjk : j < k'
          · simp only [seq', show j ≤ k' by omega, show j + 1 ≤ k' by omega, ↓reduceIte]; exact hst j hjk
          · have hjeq : j = k' := by omega
            subst j; simp only [seq', le_refl, show ¬ (k' + 1 ≤ k') by omega, ↓reduceIte]; exact hrun'
    obtain ⟨seq, hseq0, hseqlen, hseqstep⟩ := hseq_ex wc.length (le_refl _)
    have hri_cl' : RunsInEnv O (.letIn (clampProg depth init)
        (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 1)))
          (.var 0) (.const []))) env' (seq 0)
        ((clampStepPoly init).eval N + 10 * (clampOutPoly init).eval N + 20 * (N + 1)) := by
      rw [hseq0]; exact hri_cl
    have hiter := RunsInEnv.iter seq hrc_cl hri_cl' hseqstep
    refine ⟨seq wc.length, ?_, ?_⟩
    · have := hseqlen wc.length (le_refl _); simp only [clampOutPoly, PolyBound.eval, Nat.pow_one, Nat.one_mul]; omega
    · refine RunsInEnv.mono hiter ?_
      set bCnt := (clampStepPoly cnt).add (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly cnt)).add ⟨20, 1⟩)
      set bInit := (clampStepPoly init).add (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly init)).add ⟨20, 1⟩)
      set bStep := (clampStepPoly step).add (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly step)).add ⟨20, 1⟩)
      have h10 : (⟨10, 0⟩ : PolyBound).eval N = 10 := by simp [PolyBound.eval]
      have h20 : (⟨20, 1⟩ : PolyBound).eval N = 20 * (N + 1) := by simp [PolyBound.eval]
      have h10n : (⟨10, 1⟩ : PolyBound).eval N = 10 * (N + 1) := by simp [PolyBound.eval]
      have h1n : (⟨1, 1⟩ : PolyBound).eval N = N + 1 := by simp [PolyBound.eval]
      have hbc : (clampStepPoly cnt).eval N + 10 * (clampOutPoly cnt).eval N + 20 * (N + 1) ≤ bCnt.eval N := by
        have h1 := (clampStepPoly cnt).eval_add_ge (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly cnt)).add ⟨20, 1⟩) N
        have h2 := ((⟨10, 0⟩ : PolyBound).mul (clampOutPoly cnt)).eval_add_ge ⟨20, 1⟩ N
        have h3 := (⟨10, 0⟩ : PolyBound).eval_mul_eq (clampOutPoly cnt) N
        rw [h10] at h3; change _ ≤ bCnt.eval N at h1; omega
      have hbi : (clampStepPoly init).eval N + 10 * (clampOutPoly init).eval N + 20 * (N + 1) ≤ bInit.eval N := by
        have h1 := (clampStepPoly init).eval_add_ge (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly init)).add ⟨20, 1⟩) N
        have h2 := ((⟨10, 0⟩ : PolyBound).mul (clampOutPoly init)).eval_add_ge ⟨20, 1⟩ N
        have h3 := (⟨10, 0⟩ : PolyBound).eval_mul_eq (clampOutPoly init) N
        rw [h10] at h3; change _ ≤ bInit.eval N at h1; omega
      have hbs : tStep ≤ bStep.eval N := by
        have h1 := (clampStepPoly step).eval_add_ge (((⟨10, 0⟩ : PolyBound).mul (clampOutPoly step)).add ⟨20, 1⟩) N
        have h2 := ((⟨10, 0⟩ : PolyBound).mul (clampOutPoly step)).eval_add_ge ⟨20, 1⟩ N
        have h3 := (⟨10, 0⟩ : PolyBound).eval_mul_eq (clampOutPoly step) N
        rw [h10] at h3; change _ ≤ bStep.eval N at h1; omega
      have hmul : wc.length * (tStep + 1) ≤ ((⟨1, 1⟩ : PolyBound).mul (bStep.add ⟨10, 1⟩)).eval N := by
        rw [(⟨1, 1⟩ : PolyBound).eval_mul_eq (bStep.add ⟨10, 1⟩) N, h1n]
        have := bStep.eval_add_ge ⟨10, 1⟩ N
        exact Nat.mul_le_mul (by omega) (by omega)
      have htop1 := (bCnt.add bInit).eval_add_ge (((⟨1, 1⟩ : PolyBound).mul (bStep.add ⟨10, 1⟩)).add ⟨20, 1⟩) N
      have htop2 := bCnt.eval_add_ge bInit N
      have htop3 := ((⟨1, 1⟩ : PolyBound).mul (bStep.add ⟨10, 1⟩)).eval_add_ge ⟨20, 1⟩ N
      change _ ≤ ((bCnt.add bInit).add (((⟨1, 1⟩ : PolyBound).mul (bStep.add ⟨10, 1⟩)).add ⟨20, 1⟩)).eval N
      omega

/-- **Exact Agreement of `clampProg` (`clampProg_agree`):**
Whenever `p` terminates within `f` steps with `2 * f ≤ C` under oracle `O`, `clampProg depth p`
produces the exact same output value `v`. -/
theorem clampProg_agree (O : Oracle) (C : Nat) :
    ∀ (f : Nat) (p : OracleWordProg) (depth : Nat) (env env' : List Word) (v : Word) (rem : Nat),
      2 * f ≤ C →
      env.length ≤ depth →
      (∀ i < depth, env'.getD i [] = env.getD i []) →
      env'.getD depth [] = unary1 C →
      evalFuel O p f env = some (v, rem) →
      ∃ t : Nat, RunsInEnv O (clampProg depth p) env' v t := by
  intro f
  induction f using Nat.strong_induction_on with
  | h f ih =>
    intro p depth env env' v rem hf hlen hag hC h
    cases f with
    | zero => simp [evalFuel] at h
    | succ f' =>
      cases p with
      | var i =>
        simp only [evalFuel] at h; split at h
        · cases h
          by_cases hi : i < depth
          · simp only [clampProg, hi, ↓reduceIte]
            have hr := RunsInEnv.var O i env'
            rw [hag i hi] at hr; exact ⟨_, hr⟩
          · have hnil : env.getD i [] = [] := List.getD_eq_default _ _ (by omega)
            rw [hnil]
            simp only [clampProg, hi, ↓reduceIte]
            exact ⟨_, RunsInEnv.const O [] env'⟩
        · cases h
      | const w =>
        simp only [evalFuel] at h; split at h
        · cases h; exact ⟨_, RunsInEnv.const O v env'⟩
        · cases h
      | unOp op e =>
        simp only [evalFuel] at h
        cases he : evalFuel O e f' env with
        | none => simp [he] at h
        | some r =>
          rcases r with ⟨w, f₁⟩; simp only [he] at h
          split at h
          · cases h
            obtain ⟨t, ht⟩ := ih f' (Nat.lt_succ_self f') e depth env env' w f₁ (by omega) hlen hag hC he
            exact ⟨_, RunsInEnv.unOp op ht⟩
          · cases h
      | binOp op e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O e₁ f' env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hrf₁ := evalFuel_rem_le O f' e₁ env w₁ f₁ he₁
          cases he₂ : evalFuel O e₂ f₁ env with
          | none => simp [he₂] at h
          | some r₂ =>
            rcases r₂ with ⟨w₂, f₂⟩; simp only [he₂] at h
            split at h
            · cases h
              obtain ⟨t₁, ht₁⟩ := ih f' (Nat.lt_succ_self f') e₁ depth env env' w₁ f₁ (by omega) hlen hag hC he₁
              obtain ⟨t₂, ht₂⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ depth env env' w₂ f₂ (by omega) hlen hag hC he₂
              exact ⟨_, RunsInEnv.binOp op ht₁ ht₂⟩
            · cases h
      | ifBit c t fbr =>
        simp only [evalFuel] at h
        cases hc : evalFuel O c f' env with
        | none => simp [hc] at h
        | some r₁ =>
          rcases r₁ with ⟨wc, f₁⟩; simp only [hc] at h
          have hrf₁ := evalFuel_rem_le O f' c env wc f₁ hc
          obtain ⟨tc, htc⟩ := ih f' (Nat.lt_succ_self f') c depth env env' wc f₁ (by omega) hlen hag hC hc
          cases hb : wc.headD false with
          | true =>
            simp only [hb, ↓reduceIte] at h
            obtain ⟨tt, htt⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) t depth env env' v rem (by omega) hlen hag hC h
            exact ⟨_, RunsInEnv.ifBit_true (f := clampProg depth fbr) htc hb htt⟩
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨tf, htf⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) fbr depth env env' v rem (by omega) hlen hag hC h
            exact ⟨_, RunsInEnv.ifBit_false (t := clampProg depth t) htc hb htf⟩
      | letIn e₁ e₂ =>
        simp only [evalFuel] at h
        cases he₁ : evalFuel O e₁ f' env with
        | none => simp [he₁] at h
        | some r₁ =>
          rcases r₁ with ⟨w₁, f₁⟩; simp only [he₁] at h
          have hrf₁ := evalFuel_rem_le O f' e₁ env w₁ f₁ he₁
          obtain ⟨t₁, ht₁⟩ := ih f' (Nat.lt_succ_self f') e₁ depth env env' w₁ f₁ (by omega) hlen hag hC he₁
          have hag' : ∀ i < depth + 1, (w₁ :: env').getD i [] = (w₁ :: env).getD i [] := by
            intro i hi; cases i with
            | zero => rfl
            | succ j => simp only [List.getD_cons_succ]; exact hag j (by omega)
          have hC' : (w₁ :: env').getD (depth + 1) [] = unary1 C := by
            simp only [List.getD_cons_succ]; exact hC
          obtain ⟨t₂, ht₂⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) e₂ (depth + 1) (w₁ :: env) (w₁ :: env')
            v rem (by omega) (by simp; omega) hag' hC' h
          exact ⟨_, RunsInEnv.letIn ht₁ ht₂⟩
      | call c a =>
        simp only [evalFuel] at h
        cases ha : evalFuel O a f' env with
        | none => simp [ha] at h
        | some r₁ =>
          rcases r₁ with ⟨wa, f₁⟩; simp only [ha] at h
          have hrf₁ := evalFuel_rem_le O f' a env wa f₁ ha
          obtain ⟨ta, hta⟩ := ih f' (Nat.lt_succ_self f') a depth env env' wa f₁ (by omega) hlen hag hC ha
          have hagc : ∀ i < 1, ([wa, unary1 C, pairWord wa (unary1 C)].getD i []) = [wa].getD i [] := by
            intro i hi; cases i with | zero => rfl | succ _ => omega
          obtain ⟨tc, htc⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) c 1 [wa]
            [wa, unary1 C, pairWord wa (unary1 C)] v rem (by omega) (by simp) hagc rfl h
          have hpair := RunsInEnv.binOp .pair hta (RunsInEnv.var O depth env')
          simp only [hC, evalBinOp] at hpair
          set P := pairWord wa (unary1 C)
          have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var O 0 [P])
          have hfst := RunsInEnv.unOp .pairFst (RunsInEnv.var O 1 [unary1 C, P])
          simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp, P, unpairWord_pairWord,
            Option.map_some, Option.getD_some] at hsnd hfst
          exact ⟨_, RunsInEnv.call hpair (RunsInEnv.letIn hsnd (RunsInEnv.letIn hfst htc))⟩
      | query e =>
        simp only [evalFuel] at h
        cases he : evalFuel O e f' env with
        | none => simp [he] at h
        | some r₁ =>
          rcases r₁ with ⟨q, f₁⟩; simp only [he] at h
          split at h
          · cases h
            obtain ⟨te, hte⟩ := ih f' (Nat.lt_succ_self f') e depth env env' q f₁ (by omega) hlen hag hC he
            exact ⟨_, RunsInEnv.query hte⟩
          · cases h
      | iter cnt init step =>
        simp only [evalFuel] at h
        cases hc : evalFuel O cnt f' env with
        | none => simp [hc] at h
        | some r₁ =>
          rcases r₁ with ⟨wc, f₁⟩; simp only [hc] at h
          have hrf₁ := evalFuel_rem_le O f' cnt env wc f₁ hc
          have hwclen : wc.length ≤ C :=
            le_trans (evalFuel_output_len_le O f' cnt env wc f₁ hc) (by omega)
          cases hi : evalFuel O init f₁ env with
          | none => simp [hi] at h
          | some r₂ =>
            rcases r₂ with ⟨wi, f₂⟩; simp only [hi] at h
            have hrf₂ := evalFuel_rem_le O f₁ init env wi f₂ hi
            have hwilen : wi.length ≤ C :=
              le_trans (evalFuel_output_len_le O f₁ init env wi f₂ hi) (by omega)
            obtain ⟨tc, htc⟩ := ih f' (Nat.lt_succ_self f') cnt depth env env' wc f₁ (by omega) hlen hag hC hc
            obtain ⟨ti, hti⟩ := ih f₁ (Nat.lt_succ_of_le hrf₁) init depth env env' wi f₂ (by omega) hlen hag hC hi
            have hcmp_c := RunsInEnv.binOp .unaryLe
              (RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 (wc :: env')))
              (RunsInEnv.var O (depth + 1) (wc :: env'))
            simp only [List.getD_cons_zero, List.getD_cons_succ, hC, evalUnOp, evalBinOp,
              unary1, List.length_replicate] at hcmp_c
            have hbr_c := RunsInEnv.var O 0 (wc :: env')
            simp only [List.getD_cons_zero] at hbr_c
            have hcnt_run := RunsInEnv.letIn htc
              (RunsInEnv.ifBit_true (f := .var (depth + 1)) hcmp_c (by simp [List.headD, hwclen]) hbr_c)
            have hcmp_i := RunsInEnv.binOp .unaryLe
              (RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 (wi :: env')))
              (RunsInEnv.var O (depth + 1) (wi :: env'))
            simp only [List.getD_cons_zero, List.getD_cons_succ, hC, evalUnOp, evalBinOp,
              unary1, List.length_replicate] at hcmp_i
            have hbr_i := RunsInEnv.var O 0 (wi :: env')
            simp only [List.getD_cons_zero] at hbr_i
            have hinit_run := RunsInEnv.letIn hti
              (RunsInEnv.ifBit_true (f := .const []) hcmp_i (by simp [List.headD, hwilen]) hbr_i)
            have hiter_ind : ∀ (n idx : Nat) (acc : Word) (f_cur : Nat),
                f_cur ≤ f₂ →
                evalIter (fun a i fuel' => evalFuel O step fuel' (a :: unary1 i :: env))
                  idx n acc f_cur = some (v, rem) →
                ∃ (seq : Nat → Word) (tS : Nat),
                  seq 0 = acc ∧ seq n = v ∧
                  ∀ j < n, RunsInEnv O (.letIn (clampProg (depth + 2) step)
                    (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0)) (.var (depth + 3)))
                      (.var 0) (.const []))) (seq j :: unary1 (idx + j) :: env') (seq (j + 1)) tS := by
              intro n
              induction n with
              | zero =>
                intro idx acc f_cur _ h_it
                simp only [evalIter] at h_it; cases h_it
                exact ⟨fun _ => v, 0, rfl, rfl, fun j hj => by omega⟩
              | succ n' ihn =>
                intro idx acc f_cur hf_cur h_it
                cases f_cur with
                | zero => simp [evalIter] at h_it
                | succ f_c =>
                  simp only [evalIter] at h_it
                  cases hs : evalFuel O step f_c (acc :: unary1 idx :: env) with
                  | none => simp [hs] at h_it
                  | some rs =>
                    rcases rs with ⟨acc1, f_next⟩; simp only [hs] at h_it
                    have hrf_s := evalFuel_rem_le O f_c step (acc :: unary1 idx :: env) acc1 f_next hs
                    have hacc1_len : acc1.length ≤ C :=
                      le_trans (evalFuel_output_len_le O f_c step (acc :: unary1 idx :: env) acc1 f_next hs)
                        (by omega)
                    have hag_s : ∀ i < depth + 2,
                        (acc :: unary1 idx :: env').getD i [] = (acc :: unary1 idx :: env).getD i [] := by
                      intro i hi; cases i with
                      | zero => rfl
                      | succ j =>
                        cases j with
                        | zero => rfl
                        | succ k => simp only [List.getD_cons_succ]; exact hag k (by omega)
                    have hC_s : (acc :: unary1 idx :: env').getD (depth + 2) [] = unary1 C := by
                      simp only [List.getD_cons_succ]; exact hC
                    obtain ⟨ts0, hts0⟩ := ih f_c (by omega) step (depth + 2)
                      (acc :: unary1 idx :: env) (acc :: unary1 idx :: env')
                      acc1 f_next (by omega) (by simp; omega) hag_s hC_s hs
                    have hcmp_s := RunsInEnv.binOp .unaryLe
                      (RunsInEnv.unOp .lenUnary (RunsInEnv.var O 0 (acc1 :: acc :: unary1 idx :: env')))
                      (RunsInEnv.var O (depth + 3) (acc1 :: acc :: unary1 idx :: env'))
                    simp only [List.getD_cons_zero, List.getD_cons_succ, hC, evalUnOp, evalBinOp,
                      unary1, List.length_replicate] at hcmp_s
                    have hbr_s := RunsInEnv.var O 0 (acc1 :: acc :: unary1 idx :: env')
                    simp only [List.getD_cons_zero] at hbr_s
                    have hstep0 := RunsInEnv.letIn hts0
                      (RunsInEnv.ifBit_true (f := .const []) hcmp_s (by simp [List.headD, hacc1_len]) hbr_s)
                    obtain ⟨seq', tS', hseq'0, hseq'n, hseq'step⟩ :=
                      ihn (idx + 1) acc1 f_next (by omega) h_it
                    let seq_full : Nat → Word
                      | 0 => acc
                      | j + 1 => seq' j
                    let t0 := ts0 + (acc1.length + 1 + acc1.length + 1 + (C + 1) + acc1.length +
                      C + 1 + (acc1.length + 1) + 1) + 1
                    refine ⟨seq_full, max t0 tS', rfl, hseq'n, fun j hj => ?_⟩
                    cases j with
                    | zero =>
                      simpa [seq_full, hseq'0, t0] using RunsInEnv.mono hstep0 (le_max_left t0 tS')
                    | succ j' =>
                      have hidx_eq : idx + (j' + 1) = idx + 1 + j' := by omega
                      rw [hidx_eq]
                      exact RunsInEnv.mono (hseq'step j' (by omega)) (le_max_right t0 tS')
            obtain ⟨seq, tS, hseq0, hseqn, hseqstep⟩ := hiter_ind wc.length 0 wi f₂ (le_refl _) h
            rw [← hseq0] at hinit_run
            have hrun := RunsInEnv.iter seq hcnt_run hinit_run (fun j hj => by
              simpa using hseqstep j hj)
            rw [hseqn] at hrun
            exact ⟨_, hrun⟩

/-- Top-level clamped wrapper `clampClosedProg M` taking `pairWord q (unary1 C)` and running
`clampProg 1 M` with input `q` and cap `unary1 (2 * C)`. -/
def clampClosedProg (M : OracleWordProg) : OracleWordProg :=
  .letIn (.binOp .concat (.unOp .pairSnd (.var 0)) (.unOp .pairSnd (.var 0)))
    (.letIn (.unOp .pairFst (.var 1))
      (clampProg 1 M))

/-- **Combined Clamped Soundness & Oracle-Independent Totality (`clampClosedProg_spec`):**
1. Under EVERY oracle `O'`, `clampClosedProg M` halts on `pairWord q (unary1 C)` within an
   explicit polynomial budget in `max q.length C`.
2. Whenever `RunsIn O M q v C`, `clampClosedProg M` outputs `v` under `O` within the same budget. -/
theorem clampClosedProg_spec (M : OracleWordProg) :
    ∃ B_cl : PolyBound,
      (∀ (O' : Oracle) (q : Word) (C : Nat),
        ∃ v : Word, RunsIn O' (clampClosedProg M) (pairWord q (unary1 C)) v
          (B_cl.eval (max q.length C))) ∧
      (∀ (O : Oracle) (q v : Word) (C : Nat),
        RunsIn O M q v C →
        RunsIn O (clampClosedProg M) (pairWord q (unary1 C)) v
          (B_cl.eval (max q.length C))) := by
  let B_cl : PolyBound := ((clampStepPoly M).comp ⟨2, 1⟩).add ⟨40, 1⟩
  have hlift : ∀ (O' : Oracle) (q v : Word) (C : Nat),
      RunsInEnv O' (clampProg 1 M) [q, unary1 (2 * C), pairWord q (unary1 C)] v
        ((clampStepPoly M).eval (max q.length (2 * C))) →
      RunsIn O' (clampClosedProg M) (pairWord q (unary1 C)) v (B_cl.eval (max q.length C)) := by
    intro O' q v C hv
    set P := pairWord q (unary1 C)
    have hsnd := RunsInEnv.unOp .pairSnd (RunsInEnv.var O' 0 [P])
    have hcat := RunsInEnv.binOp .concat hsnd hsnd
    simp only [List.getD_cons_zero, evalUnOp, evalBinOp, P, unpairWord_pairWord,
      Option.map_some, Option.getD_some] at hcat
    have h2C : unary1 C ++ unary1 C = unary1 (2 * C) := by rw [← unary1_add]; congr 1; omega
    rw [h2C] at hcat
    have hfst := RunsInEnv.unOp .pairFst (RunsInEnv.var O' 1 [unary1 (2 * C), P])
    simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnOp, P, unpairWord_pairWord,
      Option.map_some, Option.getD_some] at hfst
    refine RunsIn.mono (RunsInEnv.letIn hcat (RunsInEnv.letIn hfst hv)) ?_
    set N := max q.length C
    have hmax_le : max q.length (2 * C) ≤ (⟨2, 1⟩ : PolyBound).eval N := by
      simp only [PolyBound.eval, Nat.pow_one]; omega
    have h1 := le_trans ((clampStepPoly M).eval_mono hmax_le) ((clampStepPoly M).eval_comp_ge ⟨2, 1⟩ N)
    have h2 := ((clampStepPoly M).comp ⟨2, 1⟩).eval_add_ge ⟨40, 1⟩ N
    have h3 : (⟨40, 1⟩ : PolyBound).eval N = 40 * (N + 1) := by simp [PolyBound.eval]
    have hP : (pairWord q (List.replicate C true)).length = 2 * q.length + C + 1 := by
      rw [pairWord_length, List.length_replicate]
    simp only [P, unary1, List.length_replicate, hP] at *
    change _ ≤ (((clampStepPoly M).comp ⟨2, 1⟩).add ⟨40, 1⟩).eval N; omega
  refine ⟨B_cl, ?_, ?_⟩
  · intro O' q C
    have hL : ∀ i < 1, ([q, unary1 (2 * C), pairWord q (unary1 C)].getD i []).length ≤ q.length := by
      intro i hi; cases i with | zero => simp | succ _ => omega
    obtain ⟨v, _, hv⟩ := clampProg_total O' M 1 q.length (2 * C) [q, unary1 (2 * C), pairWord q (unary1 C)] hL rfl
    exact ⟨v, hlift O' q v C hv⟩
  · intro O q v C ⟨rem, hrem⟩
    have hL : ∀ i < 1, ([q, unary1 (2 * C), pairWord q (unary1 C)].getD i []).length ≤ q.length := by
      intro i hi; cases i with | zero => simp | succ _ => omega
    obtain ⟨v', _, hv'⟩ := clampProg_total O M 1 q.length (2 * C) [q, unary1 (2 * C), pairWord q (unary1 C)] hL rfl
    have hag : ∀ i < 1, ([q, unary1 (2 * C), pairWord q (unary1 C)].getD i []) = [q].getD i [] := by
      intro i hi; cases i with | zero => rfl | succ _ => omega
    obtain ⟨_, ht'⟩ := clampProg_agree O (2 * C) C M 1 [q] [q, unary1 (2 * C), pairWord q (unary1 C)] v rem
      (le_refl _) (by simp) hag rfl hrem
    rw [RunsInEnv.unique hv' ht'] at hv'
    exact hlift O q v C hv'

/-- Prefix-extension witness language for a total `NP^A` verifier `(V, B_w, B_t)`:
accepts `pairWord xy u` iff `u` extends to some witness `u ++ v` of length `≤ B_w.eval xy.length`
accepted by `V^A`. -/
def prefixWitLang (A : Oracle) (V : OracleWordProg) (B_w B_t : PolyBound) : Lang :=
  fun q =>
    match unpairWord q with
    | none => false
    | some (xy, u) =>
      (wordsUpTo (B_w.eval xy.length)).any fun v =>
        decide ((u ++ v).length ≤ B_w.eval xy.length) &&
        match evalFuel A V (B_t.eval (pairWord xy (u ++ v)).length) [pairWord xy (u ++ v)] with
        | some ([true], _) => true
        | _ => false

private theorem unpairWord_fst_len_le (z : Word) :
    ((unpairWord z).map Prod.fst |>.getD []).length ≤ z.length := by
  cases hu : unpairWord z with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩; have := pairWord_length a b; rw [← unpairWord_sound hu] at this; simp; omega

private theorem unpairWord_snd_len_le (z : Word) :
    ((unpairWord z).map Prod.snd |>.getD []).length ≤ z.length := by
  cases hu : unpairWord z with
  | none => simp
  | some p =>
    rcases p with ⟨a, b⟩; have := pairWord_length a b; rw [← unpairWord_sound hu] at this; simp; omega

/-- `prefixWitLang A V B_w B_t` belongs to `NP^A` for every total polynomial-time verifier `V`. -/
theorem prefixWitLang_in_np (A : Oracle) (V : OracleWordProg) (B_w B_t : PolyBound)
    (hVtot : ∀ z : Word, ∃ b : Bool, RunsIn A V z [b] (B_t.eval z.length)) :
    InNPRel A (prefixWitLang A V B_w B_t) := by
  let verProg : OracleWordProg :=
    .letIn (.unOp .pairFst (.var 0))
      (.letIn (.unOp .pairSnd (.var 1))
        (.ifBit (.unOp .isValidPair (.var 1))
          (.letIn (.unOp .pairFst (.var 1))
            (.letIn (.unOp .pairSnd (.var 2))
              (.letIn (.binOp .concat (.var 0) (.var 2))
                (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0))
                    (.call (polyBoundProg B_w) (.var 2)))
                  (.call V (.binOp .pair (.var 2) (.var 0)))
                  (.const [false])))))
          (.const [false])))
  let B_pw := polyBoundProgBudget B_w
  let B_arg : PolyBound := ⟨4, 1⟩
  let B_vt : PolyBound := B_t.comp B_arg
  let B_c := B_vt.add (B_pw.add (B_w.add ⟨4, 1⟩))
  let B_tot : PolyBound := ⟨20 * B_c.coeff + 200, max B_c.deg 1⟩
  let verOut (q v : Word) : Bool :=
    match unpairWord q with
    | none => false
    | some (xy, u) =>
      if (u ++ v).length ≤ B_w.eval xy.length then
        match evalFuel A V (B_t.eval (pairWord xy (u ++ v)).length) [pairWord xy (u ++ v)] with
        | some ([true], _) => true | _ => false
      else false
  have hrun_ver : ∀ z : Word,
      RunsIn A verProg z [verOut ((unpairWord z).map Prod.fst |>.getD [])
        ((unpairWord z).map Prod.snd |>.getD [])] (B_tot.eval z.length) := by
    intro z
    set q := (unpairWord z).map Prod.fst |>.getD []
    set v := (unpairWord z).map Prod.snd |>.getD []
    have hqle : q.length ≤ z.length := unpairWord_fst_len_le z
    have hvle : v.length ≤ z.length := unpairWord_snd_len_le z
    have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
    have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [q, z])
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp] at h1 h2
    set env2 : List Word := [v, q, z]
    have hval := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 1 env2)
    simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp] at hval
    have hBtot_ge : B_vt.eval z.length + B_pw.eval z.length + B_w.eval z.length +
        80 * (z.length + 1) + 200 ≤ B_tot.eval z.length := by
      have h1 := B_vt.eval_add_ge (B_pw.add (B_w.add ⟨4, 1⟩)) z.length
      have h2 := B_pw.eval_add_ge (B_w.add ⟨4, 1⟩) z.length
      have h3 := B_w.eval_add_ge ⟨4, 1⟩ z.length
      have h4 : (⟨4, 1⟩ : PolyBound).eval z.length = 4 * (z.length + 1) := by simp [PolyBound.eval]
      have h5 : B_c.eval z.length ≤ B_c.coeff * (z.length + 1) ^ max B_c.deg 1 := by
        unfold PolyBound.eval; exact Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      have h6 : 1 ≤ (z.length + 1) ^ max B_c.deg 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h7 : B_tot.eval z.length = (20 * B_c.coeff + 200) * (z.length + 1) ^ max B_c.deg 1 := rfl
      change B_vt.eval z.length + _ ≤ B_c.eval z.length at h1
      nlinarith
    unfold verOut
    cases hqpair : unpairWord q with
    | none =>
      simp only [hqpair, Option.isSome_none] at hval ⊢
      have hif := RunsInEnv.ifBit_false
        (t := .letIn (.unOp .pairFst (.var 1))
          (.letIn (.unOp .pairSnd (.var 2))
            (.letIn (.binOp .concat (.var 0) (.var 2))
              (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 0))
                  (.call (polyBoundProg B_w) (.var 2)))
                (.call V (.binOp .pair (.var 2) (.var 0)))
                (.const [false])))))
        hval rfl (RunsInEnv.const A [false] env2)
      refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif)) ?_
      simp only [List.length_singleton] at *; omega
    | some p =>
      rcases p with ⟨xy, u⟩
      simp only [hqpair, Option.isSome_some] at hval ⊢
      have hqlen_eq : q.length = 2 * xy.length + u.length + 1 := by
        have := pairWord_length xy u; rw [← unpairWord_sound hqpair] at this; exact this
      have hs1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 env2)
      have hs2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 2 (xy :: env2))
      simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, hqpair,
        Option.map_some, Option.getD_some] at hs1 hs2
      set env4 : List Word := [u, xy, v, q, z]
      have hs3 := RunsInEnv.binOp .concat (RunsInEnv.var A 0 env4) (RunsInEnv.var A 2 env4)
      simp only [env4, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hs3
      set env5 : List Word := (u ++ v) :: env4
      have hcmp := RunsInEnv.binOp .unaryLe
        (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 0 env5))
        (RunsInEnv.call (RunsInEnv.var A 2 env5) (runsIn_polyBoundProg A B_w xy))
      simp only [env5, env4, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
        unary1, List.length_replicate] at hcmp
      by_cases hle : (u ++ v).length ≤ B_w.eval xy.length
      · simp only [hle, ↓reduceIte]
        obtain ⟨b, rem, hrem⟩ := hVtot (pairWord xy (u ++ v))
        have hmatch : (match evalFuel A V (B_t.eval (pairWord xy (u ++ v)).length)
            [pairWord xy (u ++ v)] with | some ([true], _) => true | _ => false) = b := by
          rw [hrem]; cases b <;> rfl
        rw [hmatch]
        have hpair := RunsInEnv.binOp .pair (RunsInEnv.var A 2 env5) (RunsInEnv.var A 0 env5)
        simp only [env5, env4, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hpair
        have hcall := RunsInEnv.call hpair ⟨rem, hrem⟩
        have hinner_if := RunsInEnv.ifBit_true (f := .const [false]) hcmp
          (by simp only [List.headD_cons, decide_eq_true_eq, List.length_append] at *; exact hle) hcall
        have hbody := RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 (RunsInEnv.letIn hs3 hinner_if))
        have houter := RunsInEnv.ifBit_true (f := .const [false]) hval rfl hbody
        refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 houter)) ?_
        have harg_le : (pairWord xy (u ++ v)).length ≤ B_arg.eval z.length := by
          simp only [pairWord_length, List.length_append, B_arg, PolyBound.eval, Nat.pow_one]; omega
        have hvt_le : B_t.eval (pairWord xy (u ++ v)).length ≤ B_vt.eval z.length :=
          le_trans (B_t.eval_mono harg_le) (B_t.eval_comp_ge B_arg z.length)
        have hpw_le : (polyBoundProgBudget B_w).eval xy.length ≤ B_pw.eval z.length :=
          B_pw.eval_mono (by omega)
        have hbw_le : B_w.eval xy.length ≤ B_w.eval z.length := B_w.eval_mono (by omega)
        have hpl : (pairWord xy (u ++ v)).length = 2 * xy.length + u.length + v.length + 1 := by
          rw [pairWord_length, List.length_append]; omega
        simp only [List.length_append] at *; omega
      · simp only [hle, ↓reduceIte]
        have hinner_if := RunsInEnv.ifBit_false
          (t := .call V (.binOp .pair (.var 2) (.var 0)))
          hcmp (by simp only [List.headD_cons, decide_eq_false_iff_not, List.length_append] at *; exact hle)
          (RunsInEnv.const A [false] env5)
        have hbody := RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 (RunsInEnv.letIn hs3 hinner_if))
        have houter := RunsInEnv.ifBit_true (f := .const [false]) hval rfl hbody
        refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 houter)) ?_
        have hpw_le : (polyBoundProgBudget B_w).eval xy.length ≤ B_pw.eval z.length :=
          B_pw.eval_mono (by omega)
        have hbw_le : B_w.eval xy.length ≤ B_w.eval z.length := B_w.eval_mono (by omega)
        simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
  refine ⟨verProg, B_w, B_tot, fun z => ⟨_, hrun_ver z⟩, fun q => ?_⟩
  have hrun_pair : ∀ v : Word,
      RunsIn A verProg (pairWord q v) [verOut q v] (B_tot.eval (pairWord q v).length) := by
    intro v
    have hr := hrun_ver (pairWord q v)
    simp only [unpairWord_pairWord, Option.map_some, Option.getD_some] at hr
    exact hr
  unfold prefixWitLang
  cases hq : unpairWord q with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro v ⟨_, hacc⟩
    have hr := hrun_pair v; simp only [verOut, hq] at hr
    have := RunsIn.unique hr hacc; cases this
  | some p =>
    rcases p with ⟨xy, u⟩
    have hqeq : q = pairWord xy u := unpairWord_sound hq
    subst hqeq
    simp only [List.any_eq_true, mem_wordsUpTo_iff, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, _, hlen, hmatch⟩
      have hqlen : xy.length ≤ (pairWord xy u).length := by rw [pairWord_length]; omega
      have hv_le : v.length ≤ B_w.eval (pairWord xy u).length := by
        have := B_w.eval_mono hqlen; simp only [List.length_append] at hlen; omega
      refine ⟨v, hv_le, ?_⟩
      have hr := hrun_pair v
      simp only [verOut, unpairWord_pairWord, hlen, ↓reduceIte, hmatch] at hr
      exact hr
    · rintro ⟨v, _, hacc⟩
      have heq := RunsIn.unique (hrun_pair v) hacc
      injection heq with hb
      simp only [verOut, unpairWord_pairWord] at hb
      by_cases hle : (u ++ v).length ≤ B_w.eval xy.length
      · simp only [hle, ↓reduceIte] at hb
        have hvlen : v.length ≤ B_w.eval xy.length := by simp only [List.length_append] at hle; omega
        exact ⟨v, hvlen, hle, hb⟩
      · simp only [hle, ↓reduceIte] at hb; cases hb

private def selfRedStepProg (V M_in : OracleWordProg) : OracleWordProg :=
  .ifBit (.call V (.binOp .pair (.var 4) (.var 0)))
    (.var 0)
    (.letIn (.binOp .concat (.var 0) (.const [false]))
      (.ifBit (.call M_in
          (.binOp .pair
            (.binOp .pair (.binOp .pair (.var 5) (.var 0)) (.var 3))
            (.var 6)))
        (.var 0)
        (.binOp .concat (.var 1) (.const [true]))))

private def selfRedBodyProg (V M_in : OracleWordProg) (B1 B2 B_cap : PolyBound) : OracleWordProg :=
  .letIn (.unOp .pairFst (.var 0))
    (.letIn (.unOp .pairSnd (.var 1))
      (.ifBit (.unOp .isValidPair (.var 1))
        (.letIn (.unOp .pairFst (.var 1))
          (.letIn (.unOp .pairSnd (.var 2))
            (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 2))
                (.call (polyBoundProg B1) (.var 1)))
              (.letIn (.binOp .pair (.var 1) (.var 2))
                (.letIn (.call (polyBoundProg B2) (.var 0))
                  (.letIn (.call (polyBoundProg B_cap) (.var 3))
                    (.letIn
                      (.iter (.var 1) (.const []) (selfRedStepProg V M_in))
                      (.call V (.binOp .pair (.var 3) (.var 0)))))))
              (.const [true]))))
        (.const [true])))

private theorem selfRed_poly_bound (B_all : PolyBound) (n : Nat) :
    (B_all.eval n + 1) * (200 * (B_all.eval n + 1) ^ 3 + 2010) +
      100 * B_all.eval n + 500 ≤
    (⟨500 * (B_all.coeff + 20) * (B_all.coeff + 20) * (B_all.coeff + 20) * (B_all.coeff + 20) + 5000,
      4 * max B_all.deg 1⟩ : PolyBound).eval n := by
  set K := B_all.coeff + 20
  set N := (n + 1) ^ max B_all.deg 1
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hBall_le : B_all.eval n ≤ K * N := by
    unfold PolyBound.eval
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
  have hKN : 20 ≤ K * N := le_trans (by omega) (Nat.le_mul_of_pos_right K hN1)
  have hBchk_eq : (⟨500 * K * K * K * K + 5000, 4 * max B_all.deg 1⟩ : PolyBound).eval n =
      (500 * K * K * K * K + 5000) * (N * N * N * N) := by
    simp only [PolyBound.eval, N]
    rw [show 4 * max B_all.deg 1 = max B_all.deg 1 * 4 by omega, Nat.pow_mul]; ring
  have h4 : (B_all.eval n + 1) * (B_all.eval n + 1) ^ 3 ≤ (K * N + 1) ^ 4 := by
    have := Nat.mul_le_mul (by omega : B_all.eval n + 1 ≤ K * N + 1)
      (Nat.pow_le_pow_left (by omega : B_all.eval n + 1 ≤ K * N + 1) 3)
    linarith [show (K * N + 1) * (K * N + 1) ^ 3 = (K * N + 1) ^ 4 by ring]
  have hKN4 : (K * N + 1) ^ 4 ≤ 2 * (K * N) ^ 4 := by
    have h1 : (K * N + 1) ^ 4 = (K * N) ^ 4 + 4 * (K * N) ^ 3 + 6 * (K * N) ^ 2 + 4 * (K * N) + 1 := by ring
    have h2 : (K * N) ^ 3 * 20 ≤ (K * N) ^ 4 := by
      have := Nat.mul_le_mul_left ((K * N) ^ 3) hKN
      linarith [show (K * N) ^ 3 * (K * N) = (K * N) ^ 4 by ring]
    have h3 : (K * N) ^ 2 * 20 ≤ (K * N) ^ 3 := by
      have := Nat.mul_le_mul_left ((K * N) ^ 2) hKN
      linarith [show (K * N) ^ 2 * (K * N) = (K * N) ^ 3 by ring]
    have h4' : (K * N) * 20 ≤ (K * N) ^ 2 := by
      have := Nat.mul_le_mul_left (K * N) hKN
      linarith [show (K * N) * (K * N) = (K * N) ^ 2 by ring]
    omega
  have hKN4_eq : (K * N) ^ 4 = (K * K * K * K) * (N * N * N * N) := by ring
  have hN2 : 1 ≤ N * N := Nat.mul_pos hN1 hN1
  have hN4 : 1 ≤ N * N * N * N := by
    have : 1 ≤ (N * N) * (N * N) := Nat.mul_pos hN2 hN2
    linarith [show (N * N) * (N * N) = N * N * N * N by ring]
  have h200 : (B_all.eval n + 1) * (200 * (B_all.eval n + 1) ^ 3 + 2010) =
      200 * ((B_all.eval n + 1) * (B_all.eval n + 1) ^ 3) + 2010 * (B_all.eval n + 1) := by ring
  have hlin : B_all.eval n + 1 ≤ (K * N + 1) ^ 4 := by
    have h1 : 1 ≤ (K * N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 := Nat.mul_le_mul_left (K * N + 1) h1
    have h3 : (K * N + 1) * (K * N + 1) ^ 3 = (K * N + 1) ^ 4 := by ring
    omega
  have hstep : 500 * ((K * K * K * K) * (N * N * N * N)) + 5000 * (N * N * N * N) =
      (500 * K * K * K * K + 5000) * (N * N * N * N) := by ring
  have hK4_ge : 2 * (K * N) ^ 4 ≤ (K * N) ^ 4 * 2 := by omega
  have h2110 : 2110 * (B_all.eval n + 1) ≤ 100 * (K * N) ^ 4 := by
    have ha : K * N * 20 ≤ (K * N) ^ 2 := by
      have := Nat.mul_le_mul_left (K * N) hKN; linarith [show (K * N) * (K * N) = (K * N) ^ 2 by ring]
    have hb : (K * N) ^ 2 * 20 ≤ (K * N) ^ 3 := by
      have := Nat.mul_le_mul_left ((K * N) ^ 2) hKN; linarith [show (K * N) ^ 2 * (K * N) = (K * N) ^ 3 by ring]
    have hc : (K * N) ^ 3 * 20 ≤ (K * N) ^ 4 := by
      have := Nat.mul_le_mul_left ((K * N) ^ 3) hKN; linarith [show (K * N) ^ 3 * (K * N) = (K * N) ^ 4 by ring]
    omega
  rw [hBchk_eq, h200]; omega

private theorem selfRed_step_arith (N T tabL xyL uL vtL capL q0L argL pargL : Nat)
    (hT : T ≤ N) (htab : tabL ≤ N) (hxy : xyL ≤ N) (hu : uL ≤ N)
    (hvt : vtL ≤ N) (hcap : capL ≤ N)
    (hq0 : q0L = 2 * xyL + uL + 2)
    (harg : argL = 2 * q0L + capL + 1)
    (hparg : pargL = 2 * argL + tabL + 1) :
    3 * xyL + 2 * uL + vtL + (4 * pargL + 6 + T * inlineTableScale T tabL) +
      20 * (q0L + capL + tabL + uL + xyL + 5) ≤ 200 * (N + 1) ^ 3 + 2000 := by
  have hsc_le : inlineTableScale T tabL ≤ 60 * (N + 1) ^ 2 + 120 * (N + 1) + 120 := by
    unfold inlineTableScale
    have hprod : (tabL + 1) * (tabL + 2 * T + 5) ≤ (N + 1) * (3 * (N + 1) + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq1 : (N + 1) * (N + 1) = (N + 1) ^ 2 := by ring
    nlinarith only [hprod, hsq1, hT, htab]
  have hmul_sc : T * inlineTableScale T tabL ≤ (N + 1) * (60 * (N + 1) ^ 2 + 120 * (N + 1) + 120) :=
    Nat.mul_le_mul (by omega) hsc_le
  have hexp : (N + 1) * (60 * (N + 1) ^ 2 + 120 * (N + 1) + 120) =
      60 * (N + 1) ^ 3 + 120 * (N + 1) ^ 2 + 120 * (N + 1) := by ring
  have hlin_sum : 3 * xyL + 2 * uL + vtL + 4 * pargL + 6 +
      20 * (q0L + capL + tabL + uL + xyL + 5) ≤ 250 * (N + 1) + 500 := by omega
  have htail : 120 * (N + 1) ^ 2 + 370 * (N + 1) + 500 ≤ 140 * (N + 1) ^ 3 + 2000 := by
    cases N with
    | zero => decide
    | succ N' =>
      cases N' with
      | zero => decide
      | succ N'' =>
        set m := N'' + 1 + 1 + 1
        have h1 : 3 ≤ m := by omega
        have h2 : m ^ 2 * 3 ≤ m ^ 3 := by
          have : m ^ 2 * 3 ≤ m ^ 2 * m := Nat.mul_le_mul_left _ h1
          linarith [show m ^ 2 * m = m ^ 3 by ring]
        have h3 : m * 3 ≤ m ^ 2 := by
          have : m * 3 ≤ m * m := Nat.mul_le_mul_left _ h1
          linarith [show m * m = m ^ 2 by ring]
        omega
  omega

private theorem selfRed_step_spec {A S : Oracle} (V M M_in : OracleWordProg)
    (B1 B2 B_t B_M B_cl B_cap B_all : PolyBound)
    (hMin_eq : M_in = inlineSecondOracleTable (clampClosedProg M))
    (hBcap_eq : B_cap = B_M.comp (((⟨2, 1⟩ : PolyBound).comp ((⟨2, 1⟩ : PolyBound).add B1)).add
      ((B2.comp ((⟨2, 1⟩ : PolyBound).add B1)).add ⟨4, 0⟩)))
    (hVtot : ∀ z : Word, ∃ b : Bool, RunsIn A V z [b] (B_t.eval z.length))
    (hM : ∀ x : Word, RunsIn (joinOracle A S) M x [prefixWitLang A V B2 B_t x] (B_M.eval x.length))
    (hcl_tot : ∀ (O' : Oracle) (q : Word) (C : Nat),
      ∃ v : Word, RunsIn O' (clampClosedProg M) (pairWord q (unary1 C)) v (B_cl.eval (max q.length C)))
    (hcl_agree : ∀ (O' : Oracle) (q v : Word) (C : Nat),
      RunsIn O' M q v C →
      RunsIn O' (clampClosedProg M) (pairWord q (unary1 C)) v (B_cl.eval (max q.length C)))
    (hBall_parts : ∀ n : Nat,
      B2.eval n + B_cap.eval n + (B_cl.comp (((⟨3, 1⟩ : PolyBound).add B2).add B_cap)).eval n +
        (B_t.comp ((⟨2, 1⟩ : PolyBound).add B2)).eval n + 10 * (n + 1) ≤ B_all.eval n)
    (z xt y x tab xy u : Word) (idx : Nat)
    (hxy : xy = pairWord x y)
    (hxle : x.length ≤ z.length) (_hyle : y.length ≤ z.length)
    (htable : tab.length ≤ z.length) (hxyle : xy.length ≤ z.length)
    (hyB1 : y.length ≤ B1.eval x.length) (hule : u.length ≤ B2.eval xy.length) :
    ∃ u' : Word,
      (u' = u ∨ u' = u ++ [false] ∨ u' = u ++ [true]) ∧
      (RunsIn A V (pairWord xy u) [true] (B_t.eval (pairWord xy u).length) → u' = u) ∧
      (¬ RunsIn A V (pairWord xy u) [true] (B_t.eval (pairWord xy u).length) →
        (∀ w : Word, w.length < B_cap.eval x.length → memEncodedWordList tab w = S w) →
        (prefixWitLang A V B2 B_t (pairWord xy (u ++ [false])) = true → u' = u ++ [false]) ∧
        (prefixWitLang A V B2 B_t (pairWord xy (u ++ [false])) = false → u' = u ++ [true])) ∧
      RunsInEnv A (selfRedStepProg V M_in)
        [u, unary1 idx, unary1 (B_cap.eval x.length), unary1 (B2.eval xy.length),
          xy, tab, x, y, xt, z]
        u' (200 * (B_all.eval z.length + 1) ^ 3 + 2000) := by
  let B_xy : PolyBound := (⟨2, 1⟩ : PolyBound).add B1
  let B_zmax : PolyBound := B2.comp B_xy
  let B_qmax : PolyBound := ((⟨2, 1⟩ : PolyBound).comp B_xy).add (B_zmax.add ⟨4, 0⟩)
  let B_maxin : PolyBound := ((⟨3, 1⟩ : PolyBound).add B2).add B_cap
  let B_cl_z : PolyBound := B_cl.comp B_maxin
  let B_vt_z : PolyBound := B_t.comp ((⟨2, 1⟩ : PolyBound).add B2)
  set uCap := unary1 (B_cap.eval x.length)
  set uB2 := unary1 (B2.eval xy.length)
  set envL : List Word := [u, unary1 idx, uCap, uB2, xy, tab, x, y, xt, z]
  have hparts : B2.eval z.length + B_cap.eval z.length + B_cl_z.eval z.length +
      B_vt_z.eval z.length + 10 * (z.length + 1) ≤ B_all.eval z.length := hBall_parts z.length
  have hB2_z : B2.eval xy.length ≤ B2.eval z.length := B2.eval_mono hxyle
  have hBcap_z : B_cap.eval x.length ≤ B_cap.eval z.length := B_cap.eval_mono hxle
  have hpxyu_le : (pairWord xy u).length ≤ ((⟨2, 1⟩ : PolyBound).add B2).eval z.length := by
    have h1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B2 z.length
    have h2 : (⟨2, 1⟩ : PolyBound).eval z.length = 2 * (z.length + 1) := by simp [PolyBound.eval]
    rw [pairWord_length]; omega
  have hvt_le : B_t.eval (pairWord xy u).length ≤ B_vt_z.eval z.length :=
    le_trans (B_t.eval_mono hpxyu_le) (B_t.eval_comp_ge ((⟨2, 1⟩ : PolyBound).add B2) z.length)
  obtain ⟨bv, hbv⟩ := hVtot (pairWord xy u)
  have hpairV := RunsInEnv.binOp .pair (RunsInEnv.var A 4 envL) (RunsInEnv.var A 0 envL)
  simp only [envL, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hpairV
  have hcallV := RunsInEnv.call hpairV hbv
  cases bv with
  | true =>
    have hvar0 := RunsInEnv.var A 0 envL
    simp only [envL, List.getD_cons_zero] at hvar0
    have hif := RunsInEnv.ifBit_true
      (f := .letIn (.binOp .concat (.var 0) (.const [false]))
        (.ifBit (.call M_in
            (.binOp .pair
              (.binOp .pair (.binOp .pair (.var 5) (.var 0)) (.var 3))
              (.var 6)))
          (.var 0)
          (.binOp .concat (.var 1) (.const [true]))))
      hcallV rfl hvar0
    refine ⟨u, Or.inl rfl, fun _ => rfl, fun hnot => False.elim (hnot hbv), ?_⟩
    rw [selfRedStepProg]
    refine RunsInEnv.mono hif ?_
    have h1 : B_all.eval z.length + 1 ≤ (B_all.eval z.length + 1) ^ 3 := by
      have hpos : 1 ≤ (B_all.eval z.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have heq : (B_all.eval z.length + 1) ^ 3 =
          (B_all.eval z.length + 1) * (B_all.eval z.length + 1) ^ 2 := by ring
      nlinarith only [hpos, heq]
    omega
  | false =>
    set uf := u ++ [false]
    have hcat0 := RunsInEnv.binOp .concat (RunsInEnv.var A 0 envL) (RunsInEnv.const A [false] envL)
    simp only [envL, List.getD_cons_zero, evalBinOp] at hcat0
    set envF : List Word := uf :: envL
    set q0 := pairWord xy uf
    set argCl := pairWord q0 uCap
    have hq0_len : q0.length = 2 * xy.length + u.length + 2 := by
      simp only [q0, uf, pairWord_length, List.length_append, List.length_singleton]; omega
    have hmax_le : max q0.length (B_cap.eval x.length) ≤ B_maxin.eval z.length := by
      have h1 := ((⟨3, 1⟩ : PolyBound).add B2).eval_add_ge B_cap z.length
      have h2 := (⟨3, 1⟩ : PolyBound).eval_add_ge B2 z.length
      have h3 : (⟨3, 1⟩ : PolyBound).eval z.length = 3 * (z.length + 1) := by simp [PolyBound.eval]
      change _ ≤ (((⟨3, 1⟩ : PolyBound).add B2).add B_cap).eval z.length; omega
    have hBcl_le : B_cl.eval (max q0.length (B_cap.eval x.length)) ≤ B_cl_z.eval z.length :=
      le_trans (B_cl.eval_mono hmax_le) (B_cl.eval_comp_ge B_maxin z.length)
    obtain ⟨vM, hvM⟩ := hcl_tot (joinOracle A (memEncodedWordList tab)) q0 (B_cap.eval x.length)
    have hMin : RunsIn A M_in (pairWord argCl tab) vM
        (4 * (pairWord argCl tab).length + 6 +
          B_cl.eval (max q0.length (B_cap.eval x.length)) *
            inlineTableScale (B_cl.eval (max q0.length (B_cap.eval x.length))) tab.length) := by
      rw [hMin_eq]
      exact inlineSecondOracleTable_sound A (clampClosedProg M) argCl tab vM
        (B_cl.eval (max q0.length (B_cap.eval x.length))) hvM
    have hpair1 := RunsInEnv.binOp .pair (RunsInEnv.var A 5 envF) (RunsInEnv.var A 0 envF)
    have hpair2 := RunsInEnv.binOp .pair hpair1 (RunsInEnv.var A 3 envF)
    have hpair3 := RunsInEnv.binOp .pair hpair2 (RunsInEnv.var A 6 envF)
    simp only [envF, envL, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hpair3
    have hcallM := RunsInEnv.call hpair3 hMin
    have hagree_M : (∀ w : Word, w.length < B_cap.eval x.length → memEncodedWordList tab w = S w) →
        vM = [prefixWitLang A V B2 B_t q0] := by
      intro htab_ok
      have hxy_le : xy.length ≤ B_xy.eval x.length := by
        have h1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B1 x.length
        have h2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
        rw [hxy, pairWord_length]; change _ ≤ ((⟨2, 1⟩ : PolyBound).add B1).eval x.length; omega
      have hb2_le : B2.eval xy.length ≤ B_zmax.eval x.length :=
        le_trans (B2.eval_mono hxy_le) (B2.eval_comp_ge B_xy x.length)
      have hq0_x : q0.length ≤ B_qmax.eval x.length := by
        have h1 := ((⟨2, 1⟩ : PolyBound).comp B_xy).eval_add_ge (B_zmax.add ⟨4, 0⟩) x.length
        have h2 := B_zmax.eval_add_ge ⟨4, 0⟩ x.length
        have h3 : (⟨4, 0⟩ : PolyBound).eval x.length = 4 := by simp [PolyBound.eval]
        have h4 := (⟨2, 1⟩ : PolyBound).eval_comp_ge B_xy x.length
        have h5 : (⟨2, 1⟩ : PolyBound).eval (B_xy.eval x.length) = 2 * (B_xy.eval x.length + 1) := by
          simp [PolyBound.eval]
        change _ ≤ (((⟨2, 1⟩ : PolyBound).comp B_xy).add (B_zmax.add ⟨4, 0⟩)).eval x.length; omega
      have hBM_le : B_M.eval q0.length ≤ B_cap.eval x.length := by
        rw [hBcap_eq]; exact le_trans (B_M.eval_mono hq0_x) (B_M.eval_comp_ge B_qmax x.length)
      obtain ⟨remM, hremM⟩ := RunsIn.mono (hM q0) hBM_le
      have hag_q : ∀ w ∈ evalQueries (joinOracle A S) M (B_cap.eval x.length) [q0],
          joinOracle A S w = joinOracle A (memEncodedWordList tab) w := by
        intro w hw
        have hwlt := evalQueries_word_length_lt (joinOracle A S) M (B_cap.eval x.length) [q0] w hw
        cases w with
        | nil => rfl
        | cons tag w' =>
          cases tag with
          | false => rfl
          | true =>
            simp only [joinOracle]
            exact (htab_ok w' (by simp only [List.length_cons] at hwlt; omega)).symm
      have hcongr := (evalFuel_congr_of_agree_on_queries (joinOracle A S)
        (joinOracle A (memEncodedWordList tab)) (B_cap.eval x.length) M [q0] hag_q).1
      have hM_tab : RunsIn (joinOracle A (memEncodedWordList tab)) M q0
          [prefixWitLang A V B2 B_t q0] (B_cap.eval x.length) := ⟨remM, hcongr.symm.trans hremM⟩
      exact RunsIn.unique hvM (hcl_agree (joinOracle A (memEncodedWordList tab)) q0
        [prefixWitLang A V B2 B_t q0] (B_cap.eval x.length) hM_tab)
    have huCap_len : uCap.length = B_cap.eval x.length := by simp [uCap, unary1]
    have hargCl : argCl.length = 2 * q0.length + B_cap.eval x.length + 1 := by
      rw [pairWord_length, huCap_len]
    have hparg : (pairWord argCl tab).length = 2 * argCl.length + tab.length + 1 :=
      pairWord_length argCl tab
    have hbudget_ok := selfRed_step_arith (B_all.eval z.length)
      (B_cl.eval (max q0.length (B_cap.eval x.length))) tab.length xy.length u.length
      (B_t.eval (pairWord xy u).length) (B_cap.eval x.length) q0.length argCl.length
      (pairWord argCl tab).length (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hq0_len hargCl hparg
    have huflen : uf.length = u.length + 1 := by simp [uf]
    cases hbit : vM.headD false with
    | true =>
      have hbr := RunsInEnv.var A 0 envF
      simp only [envF, List.getD_cons_zero] at hbr
      have hifM := RunsInEnv.ifBit_true (f := .binOp .concat (.var 1) (.const [true])) hcallM hbit hbr
      have hifV := RunsInEnv.ifBit_false (t := .var 0) hcallV rfl (RunsInEnv.letIn hcat0 hifM)
      refine ⟨uf, Or.inr (Or.inl rfl),
        (fun hacc => by have := RunsIn.unique hbv hacc; cases this),
        (fun _ htab_ok => ⟨fun _ => rfl, (fun hfalse => by
          have hv := hagree_M htab_ok; rw [hv, hfalse] at hbit; cases hbit)⟩), ?_⟩
      rw [selfRedStepProg]; refine RunsInEnv.mono hifV ?_
      have h1 : (pairWord xy uf).length = q0.length := rfl
      have h2 : (pairWord (pairWord xy uf) uCap).length = argCl.length := rfl
      rw [h1, h2, huflen, huCap_len] at *; simp only [List.length_singleton] at *; omega
    | false =>
      have hbr := RunsInEnv.binOp .concat (RunsInEnv.var A 1 envF) (RunsInEnv.const A [true] envF)
      simp only [envF, envL, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hbr
      have hifM := RunsInEnv.ifBit_false (t := .var 0) hcallM hbit hbr
      have hifV := RunsInEnv.ifBit_false (t := .var 0) hcallV rfl (RunsInEnv.letIn hcat0 hifM)
      refine ⟨u ++ [true], Or.inr (Or.inr rfl),
        (fun hacc => by have := RunsIn.unique hbv hacc; cases this),
        (fun _ htab_ok => ⟨(fun htrue => by
          have hv := hagree_M htab_ok; rw [hv, htrue] at hbit; cases hbit),
          fun _ => rfl⟩), ?_⟩
      rw [selfRedStepProg]; refine RunsInEnv.mono hifV ?_
      have h1 : (pairWord xy uf).length = q0.length := rfl
      have h2 : (pairWord (pairWord xy uf) uCap).length = argCl.length := rfl
      rw [h1, h2, huflen, huCap_len] at *; simp only [List.length_singleton] at *; omega

private theorem selfRed_body_spec {A S : Oracle} {L1 : Lang} (V M : OracleWordProg)
    (B1 B2 B_t B_M B_cl : PolyBound)
    (hVtot : ∀ z : Word, ∃ b : Bool, RunsIn A V z [b] (B_t.eval z.length))
    (hViff : ∀ x : Word, (complLang L1) x = true ↔
      ∃ w : Word, w.length ≤ B2.eval x.length ∧
        RunsIn A V (pairWord x w) [true] (B_t.eval (pairWord x w).length))
    (hM : ∀ x : Word, RunsIn (joinOracle A S) M x [prefixWitLang A V B2 B_t x] (B_M.eval x.length))
    (hcl_tot : ∀ (O' : Oracle) (q : Word) (C : Nat),
      ∃ v : Word, RunsIn O' (clampClosedProg M) (pairWord q (unary1 C)) v (B_cl.eval (max q.length C)))
    (hcl_agree : ∀ (O' : Oracle) (q v : Word) (C : Nat),
      RunsIn O' M q v C →
      RunsIn O' (clampClosedProg M) (pairWord q (unary1 C)) v (B_cl.eval (max q.length C))) :
    let M_in : OracleWordProg := inlineSecondOracleTable (clampClosedProg M)
    let B_xy : PolyBound := (⟨2, 1⟩ : PolyBound).add B1
    let B_zmax : PolyBound := B2.comp B_xy
    let B_qmax : PolyBound := ((⟨2, 1⟩ : PolyBound).comp B_xy).add (B_zmax.add ⟨4, 0⟩)
    let B_cap : PolyBound := B_M.comp B_qmax
    let selfRedBody := selfRedBodyProg V M_in B1 B2 B_cap
    ∃ B_chk : PolyBound,
      (∀ z : Word, ∃ b : Bool, RunsIn A selfRedBody z [b] (B_chk.eval z.length)) ∧
      (∀ (x tab y : Word), y.length ≤ B1.eval x.length →
        RunsIn A selfRedBody (pairWord (pairWord x tab) y) [true]
          (B_chk.eval (pairWord (pairWord x tab) y).length) →
        (complLang L1) (pairWord x y) = true) ∧
      (∀ (x tab y : Word), y.length ≤ B1.eval x.length →
        (∀ u : Word, u.length < B_cap.eval x.length → memEncodedWordList tab u = S u) →
        (complLang L1) (pairWord x y) = true →
        RunsIn A selfRedBody (pairWord (pairWord x tab) y) [true]
          (B_chk.eval (pairWord (pairWord x tab) y).length)) := by
  intro M_in B_xy B_zmax B_qmax B_cap selfRedBody
  let B_p1 := polyBoundProgBudget B1
  let B_p2 := polyBoundProgBudget B2
  let B_pc := polyBoundProgBudget B_cap
  let B_maxin : PolyBound := ((⟨3, 1⟩ : PolyBound).add B2).add B_cap
  let B_cl_z : PolyBound := B_cl.comp B_maxin
  let B_vt_z : PolyBound := B_t.comp ((⟨2, 1⟩ : PolyBound).add B2)
  let B_all := (((B_p1.add B_p2).add (B_pc.add B1)).add ((B2.add B_cap).add B_cl_z)).add
    (B_vt_z.add ⟨10, 1⟩)
  let K := B_all.coeff + 20
  let B_chk : PolyBound := ⟨500 * K * K * K * K + 5000, 4 * max B_all.deg 1⟩
  have hBall_parts : ∀ n : Nat,
      B_p1.eval n + B_p2.eval n + B_pc.eval n + B1.eval n + B2.eval n +
        B_cap.eval n + B_cl_z.eval n + B_vt_z.eval n + 10 * (n + 1) ≤ B_all.eval n := by
    intro n
    have e1 := (((B_p1.add B_p2).add (B_pc.add B1)).add ((B2.add B_cap).add B_cl_z)).eval_add_ge
      (B_vt_z.add ⟨10, 1⟩) n
    have e2 := ((B_p1.add B_p2).add (B_pc.add B1)).eval_add_ge ((B2.add B_cap).add B_cl_z) n
    have e3 := (B_p1.add B_p2).eval_add_ge (B_pc.add B1) n
    have e4 := B_p1.eval_add_ge B_p2 n
    have e5 := B_pc.eval_add_ge B1 n
    have e6 := (B2.add B_cap).eval_add_ge B_cl_z n
    have e7 := B2.eval_add_ge B_cap n
    have e8 := B_vt_z.eval_add_ge ⟨10, 1⟩ n
    have e9 : (⟨10, 1⟩ : PolyBound).eval n = 10 * (n + 1) := by simp [PolyBound.eval]
    change _ ≤ B_all.eval n at e1
    omega
  have hBall_sub : ∀ n : Nat,
      B2.eval n + B_cap.eval n + B_cl_z.eval n + B_vt_z.eval n + 10 * (n + 1) ≤ B_all.eval n :=
    fun n => by have := hBall_parts n; omega
  have hloop_run : ∀ (z xt y x tab xy : Word),
      xy = pairWord x y →
      x.length ≤ z.length → y.length ≤ z.length → tab.length ≤ z.length →
      xy.length ≤ z.length →
      y.length ≤ B1.eval x.length →
      ∃ (w_fin : Word),
        w_fin.length ≤ B2.eval xy.length ∧
        ((∀ u : Word, u.length < B_cap.eval x.length → memEncodedWordList tab u = S u) →
          (complLang L1) xy = true →
          RunsIn A V (pairWord xy w_fin) [true] (B_t.eval (pairWord xy w_fin).length)) ∧
        RunsInEnv A (.iter (.var 1) (.const []) (selfRedStepProg V M_in))
          [unary1 (B_cap.eval x.length), unary1 (B2.eval xy.length), xy, tab, x, y, xt, z]
          w_fin ((B2.eval xy.length + 1) * (200 * (B_all.eval z.length + 1) ^ 3 + 2010) + 10) := by
    intro z xt y x tab xy hxy hxle hyle htable hxyle hyB1
    set uCap := unary1 (B_cap.eval x.length)
    set uB2 := unary1 (B2.eval xy.length)
    set envI : List Word := [uCap, uB2, xy, tab, x, y, xt, z]
    set B2n := B2.eval xy.length
    set Tstep := 200 * (B_all.eval z.length + 1) ^ 3 + 2000
    have htraj : ∀ k ≤ B2n, ∃ seq : Nat → Word,
        seq 0 = [] ∧
        (∀ j ≤ k, (seq j).length ≤ j) ∧
        (∀ j < k, RunsInEnv A (selfRedStepProg V M_in)
          (seq j :: unary1 j :: envI) (seq (j + 1)) Tstep) ∧
        ((∀ u : Word, u.length < B_cap.eval x.length → memEncodedWordList tab u = S u) →
          (complLang L1) xy = true →
          RunsIn A V (pairWord xy (seq k)) [true] (B_t.eval (pairWord xy (seq k)).length) ∨
          ((seq k).length = k ∧ prefixWitLang A V B2 B_t (pairWord xy (seq k)) = true)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => [], rfl, fun j _ => by simp, fun j hj => by omega, ?_⟩
        intro _ hL1true
        right; refine ⟨rfl, ?_⟩
        obtain ⟨w, hwlen, hwacc⟩ := (hViff xy).mp hL1true
        unfold prefixWitLang
        simp only [unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
          Bool.and_eq_true, decide_eq_true_eq, List.nil_append]
        obtain ⟨rem, hrem⟩ := hwacc
        exact ⟨w, hwlen, hwlen, by rw [hrem]⟩
      | succ k' ihk =>
        intro hk'le
        obtain ⟨seq, hseq0, hseqlen, hseqstep, hseqinv⟩ := ihk (by omega)
        have hu_le : (seq k').length ≤ B2n := le_trans (hseqlen k' (le_refl _)) (by omega)
        obtain ⟨u', hu'shape, hu'acc, hu'ext, hu'run⟩ :=
          selfRed_step_spec V M M_in B1 B2 B_t B_M B_cl B_cap B_all rfl rfl hVtot hM hcl_tot
            hcl_agree hBall_sub z xt y x tab xy (seq k') k' hxy hxle hyle htable hxyle hyB1 hu_le
        let seq' : Nat → Word := fun j => if j ≤ k' then seq j else u'
        refine ⟨seq', by simp [seq', hseq0], ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j ≤ k'
          · simp only [seq', hjk, ↓reduceIte]; exact hseqlen j hjk
          · simp only [seq', hjk, ↓reduceIte]
            have hsk := hseqlen k' (le_refl _)
            rcases hu'shape with rfl | rfl | rfl <;> simp <;> omega
        · intro j hj
          by_cases hjk : j < k'
          · simp only [seq', show j ≤ k' by omega, show j + 1 ≤ k' by omega, ↓reduceIte]
            exact hseqstep j hjk
          · have hjeq : j = k' := by omega
            subst j
            simp only [seq', le_refl, show ¬ (k' + 1 ≤ k') by omega, ↓reduceIte]
            exact hu'run
        · intro htab_ok hL1true
          have hnot : ¬ (k' + 1 ≤ k') := by omega
          simp only [seq', hnot, ↓reduceIte]
          rcases hseqinv htab_ok hL1true with hacc | ⟨hlenk, hpref⟩
          · left; rw [hu'acc hacc]; exact hacc
          · by_cases hacc : RunsIn A V (pairWord xy (seq k')) [true]
                (B_t.eval (pairWord xy (seq k')).length)
            · left; rw [hu'acc hacc]; exact hacc
            · unfold prefixWitLang at hpref
              simp only [unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
                Bool.and_eq_true, decide_eq_true_eq] at hpref
              obtain ⟨v, _, hvlen, hvrun⟩ := hpref
              have hvne : v ≠ [] := by
                intro hnil; subst hnil
                simp only [List.append_nil] at hvrun
                cases he : evalFuel A V (B_t.eval (pairWord xy (seq k')).length)
                    [pairWord xy (seq k')] with
                | none => rw [he] at hvrun; cases hvrun
                | some r =>
                  rcases r with ⟨val, rem⟩
                  cases val with
                  | nil => rw [he] at hvrun; cases hvrun
                  | cons b bs =>
                    cases b with
                    | false => rw [he] at hvrun; cases hvrun
                    | true =>
                      cases bs with
                      | nil => exact hacc ⟨rem, he⟩
                      | cons _ _ => rw [he] at hvrun; cases hvrun
              cases hpf : prefixWitLang A V B2 B_t (pairWord xy (seq k' ++ [false])) with
              | true =>
                have hu'eq := (hu'ext hacc htab_ok).1 hpf
                right; rw [hu'eq]; exact ⟨by simp [hlenk], hpf⟩
              | false =>
                have hu'eq := (hu'ext hacc htab_ok).2 hpf
                right; rw [hu'eq]
                refine ⟨by simp [hlenk], ?_⟩
                cases v with
                | nil => exact False.elim (hvne rfl)
                | cons b vt =>
                  cases b with
                  | false =>
                    have htrue : prefixWitLang A V B2 B_t (pairWord xy (seq k' ++ [false])) = true := by
                      unfold prefixWitLang
                      simp only [unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
                        Bool.and_eq_true, decide_eq_true_eq]
                      refine ⟨vt, by simp at hvlen; omega, by simp at hvlen ⊢; omega, ?_⟩
                      have hcat : seq k' ++ [false] ++ vt = seq k' ++ false :: vt := by simp
                      rw [hcat]; exact hvrun
                    rw [htrue] at hpf; cases hpf
                  | true =>
                    unfold prefixWitLang
                    simp only [unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
                      Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨vt, by simp at hvlen; omega, by simp at hvlen ⊢; omega, ?_⟩
                    have hcat : seq k' ++ [true] ++ vt = seq k' ++ true :: vt := by simp
                    rw [hcat]; exact hvrun
    obtain ⟨seq, hseq0, hseqlen, hseqstep, hseqinv⟩ := htraj B2n (le_refl _)
    have hcnt := RunsInEnv.var A 1 envI
    simp only [envI, List.getD_cons_succ, List.getD_cons_zero] at hcnt
    have hinit : RunsInEnv A (.const []) envI (seq 0) (0 + 1) := by
      rw [hseq0]; exact RunsInEnv.const A [] envI
    have hstep_iter : ∀ j < uB2.length, RunsInEnv A (selfRedStepProg V M_in)
        (seq j :: unary1 j :: envI) (seq (j + 1)) Tstep := fun j hj =>
      hseqstep j (by simpa [uB2, B2n, unary1] using hj)
    have hiter := RunsInEnv.iter seq hcnt hinit hstep_iter
    have hub2_len : uB2.length = B2n := by simp [uB2, B2n, unary1]
    rw [hub2_len] at hiter
    refine ⟨seq B2n, hseqlen B2n (le_refl _), ?_, ?_⟩
    · intro htab_ok hL1true
      rcases hseqinv htab_ok hL1true with hacc | ⟨hlenB, hpref⟩
      · exact hacc
      · unfold prefixWitLang at hpref
        simp only [unpairWord_pairWord, List.any_eq_true, mem_wordsUpTo_iff,
          Bool.and_eq_true, decide_eq_true_eq] at hpref
        obtain ⟨v, _, hvlen, hvrun⟩ := hpref
        have hv0 : v.length = 0 := by simp only [List.length_append, hlenB] at hvlen; omega
        have hvnil : v = [] := List.eq_nil_of_length_eq_zero hv0
        subst hvnil; simp only [List.append_nil] at hvrun
        cases he : evalFuel A V (B_t.eval (pairWord xy (seq B2n)).length)
            [pairWord xy (seq B2n)] with
        | none => rw [he] at hvrun; cases hvrun
        | some r =>
          rcases r with ⟨val, rem⟩
          cases val with
          | nil => rw [he] at hvrun; cases hvrun
          | cons b bs =>
            cases b with
            | false => rw [he] at hvrun; cases hvrun
            | true =>
              cases bs with
              | nil => exact ⟨rem, he⟩
              | cons _ _ => rw [he] at hvrun; cases hvrun
    · refine RunsInEnv.mono hiter ?_
      have h1 : B2n * (Tstep + 1) + B2n ≤ B2n * (Tstep + 10) := by
        rw [Nat.mul_add B2n Tstep 1, Nat.mul_add B2n Tstep 10]; omega
      have hT10 : Tstep + 10 = 200 * (B_all.eval z.length + 1) ^ 3 + 2010 := rfl
      have h2 : (B2n + 1) * (Tstep + 10) = B2n * (Tstep + 10) + (Tstep + 10) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hT10] at h2
      have h0 : (seq 0).length = 0 := by simp [hseq0]
      have h3 : B2n * (Tstep + 10) = B2n * (200 * (B_all.eval z.length + 1) ^ 3 + 2010) := by rw [hT10]
      omega
  -- Single unified execution lemma for `selfRedBody` on arbitrary `z`
  have hrun_body : ∀ z : Word,
      ∃ b : Bool,
        RunsIn A selfRedBody z [b] (B_chk.eval z.length) ∧
        (∀ (x tab y : Word), z = pairWord (pairWord x tab) y → y.length ≤ B1.eval x.length →
          (b = true → (complLang L1) (pairWord x y) = true) ∧
          ((∀ u : Word, u.length < B_cap.eval x.length → memEncodedWordList tab u = S u) →
            (complLang L1) (pairWord x y) = true → b = true)) := by
    intro z
    set xt := (unpairWord z).map Prod.fst |>.getD []
    set y := (unpairWord z).map Prod.snd |>.getD []
    have hxt_le : xt.length ≤ z.length := unpairWord_fst_len_le z
    have hy_le : y.length ≤ z.length := unpairWord_snd_len_le z
    have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
    have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [xt, z])
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp] at h1 h2
    set env2 : List Word := [y, xt, z]
    have hval := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 1 env2)
    simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp] at hval
    have hparts := hBall_parts z.length
    have hBchk : (B_all.eval z.length + 1) * (200 * (B_all.eval z.length + 1) ^ 3 + 2010) +
        100 * B_all.eval z.length + 500 ≤ B_chk.eval z.length := selfRed_poly_bound B_all z.length
    let t_inner : OracleWordProg :=
      .letIn (.binOp .pair (.var 1) (.var 2))
        (.letIn (.call (polyBoundProg B2) (.var 0))
          (.letIn (.call (polyBoundProg B_cap) (.var 3))
            (.letIn (.iter (.var 1) (.const []) (selfRedStepProg V M_in))
              (.call V (.binOp .pair (.var 3) (.var 0))))))
    let t_outer : OracleWordProg :=
      .letIn (.unOp .pairFst (.var 1))
        (.letIn (.unOp .pairSnd (.var 2))
          (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 2)) (.call (polyBoundProg B1) (.var 1)))
            t_inner (.const [true])))
    cases hxt : unpairWord xt with
    | none =>
      simp only [hxt, Option.isSome_none] at hval
      have hif := RunsInEnv.ifBit_false (t := t_outer) hval rfl (RunsInEnv.const A [true] env2)
      refine ⟨true, ?_, fun x tab y' hz _ => ?_⟩
      · change RunsIn A (.letIn (.unOp .pairFst (.var 0)) (.letIn (.unOp .pairSnd (.var 1))
          (.ifBit (.unOp .isValidPair (.var 1)) t_outer (.const [true])))) z [true] (B_chk.eval z.length)
        refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif)) ?_
        simp only [List.length_singleton] at *; omega
      · have : xt = pairWord x tab := by simp [xt, hz, unpairWord_pairWord]
        rw [this, unpairWord_pairWord] at hxt; cases hxt
    | some p =>
      rcases p with ⟨x, tab⟩
      simp only [hxt, Option.isSome_some] at hval
      have hxt_eq : xt.length = 2 * x.length + tab.length + 1 := by
        have := pairWord_length x tab; rw [← unpairWord_sound hxt] at this; exact this
      have hs1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 env2)
      have hs2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 2 (x :: env2))
      simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, hxt,
        Option.map_some, Option.getD_some] at hs1 hs2
      set env4 : List Word := [tab, x, y, xt, z]
      have hcmp := RunsInEnv.binOp .unaryLe
        (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 2 env4))
        (RunsInEnv.call (RunsInEnv.var A 1 env4) (runsIn_polyBoundProg A B1 x))
      simp only [env4, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, evalBinOp,
        unary1, List.length_replicate] at hcmp
      by_cases hyB1 : y.length ≤ B1.eval x.length
      · set xy := pairWord x y
        have hxyle : xy.length ≤ z.length := by
          cases hz : unpairWord z with
          | none =>
            have hxt_nil : xt = [] := by simp [xt, hz]
            rw [hxt_nil] at hxt; cases hxt
          | some q =>
            rcases q with ⟨q1, q2⟩
            have hzl := pairWord_length q1 q2; rw [← unpairWord_sound hz] at hzl
            have hq1 : xt = q1 := by simp [xt, hz]
            have hq2 : y = q2 := by simp [y, hz]
            rw [← hq1, ← hq2] at hzl
            simp only [xy, pairWord_length]; omega
        have hxy_run := RunsInEnv.binOp .pair (RunsInEnv.var A 1 env4) (RunsInEnv.var A 2 env4)
        simp only [env4, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hxy_run
        set env5 : List Word := xy :: env4
        have hB2_run := RunsInEnv.call (RunsInEnv.var A 0 env5) (runsIn_polyBoundProg A B2 xy)
        simp only [env5, List.getD_cons_zero] at hB2_run
        set env6 : List Word := unary1 (B2.eval xy.length) :: env5
        have hBcap_run := RunsInEnv.call (RunsInEnv.var A 3 env6) (runsIn_polyBoundProg A B_cap x)
        simp only [env6, env5, env4, List.getD_cons_succ, List.getD_cons_zero] at hBcap_run
        obtain ⟨w_fin, hwfin_le, hfin_ok, hloop⟩ :=
          hloop_run z xt y x tab xy rfl (by omega) hy_le (by omega) hxyle hyB1
        obtain ⟨b, hb⟩ := hVtot (pairWord xy w_fin)
        set env8 : List Word :=
          w_fin :: unary1 (B_cap.eval x.length) :: unary1 (B2.eval xy.length) :: env5
        have hfin_pair := RunsInEnv.binOp .pair (RunsInEnv.var A 3 env8) (RunsInEnv.var A 0 env8)
        simp only [env8, env5, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hfin_pair
        have hfin_call := RunsInEnv.call hfin_pair hb
        have hbody := RunsInEnv.letIn hxy_run (RunsInEnv.letIn hB2_run
          (RunsInEnv.letIn hBcap_run (RunsInEnv.letIn hloop hfin_call)))
        have hif_y := RunsInEnv.ifBit_true (f := .const [true]) hcmp
          (by simp [List.headD, hyB1]) hbody
        have hif_v := RunsInEnv.ifBit_true (f := .const [true]) hval rfl
          (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif_y))
        refine ⟨b, ?_, fun x' tab' y' hz _ => ?_⟩
        · change RunsIn A (.letIn (.unOp .pairFst (.var 0)) (.letIn (.unOp .pairSnd (.var 1))
            (.ifBit (.unOp .isValidPair (.var 1)) t_outer (.const [true])))) z [b] (B_chk.eval z.length)
          refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif_v)) ?_
          have hp1_z : (polyBoundProgBudget B1).eval x.length ≤ B_p1.eval z.length :=
            B_p1.eval_mono (by omega)
          have hp2_z : (polyBoundProgBudget B2).eval xy.length ≤ B_p2.eval z.length :=
            B_p2.eval_mono hxyle
          have hpc_z : (polyBoundProgBudget B_cap).eval x.length ≤ B_pc.eval z.length :=
            B_pc.eval_mono (by omega)
          have hb1_z := B1.eval_mono (by omega : x.length ≤ z.length)
          have hb2_z := B2.eval_mono hxyle
          have hbc_z := B_cap.eval_mono (by omega : x.length ≤ z.length)
          have hpxyw : (pairWord xy w_fin).length ≤ ((⟨2, 1⟩ : PolyBound).add B2).eval z.length := by
            have e1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B2 z.length
            have e2 : (⟨2, 1⟩ : PolyBound).eval z.length = 2 * (z.length + 1) := by simp [PolyBound.eval]
            rw [pairWord_length]; omega
          have hvt_z : B_t.eval (pairWord xy w_fin).length ≤ B_vt_z.eval z.length :=
            le_trans (B_t.eval_mono hpxyw) (B_t.eval_comp_ge ((⟨2, 1⟩ : PolyBound).add B2) z.length)
          have hmul_le : (B2.eval xy.length + 1) * (200 * (B_all.eval z.length + 1) ^ 3 + 2010) ≤
              (B_all.eval z.length + 1) * (200 * (B_all.eval z.length + 1) ^ 3 + 2010) :=
            Nat.mul_le_mul_right _ (by omega)
          have hpwl : (pairWord xy w_fin).length = 2 * xy.length + w_fin.length + 1 :=
            pairWord_length xy w_fin
          omega
        · have hxt' : xt = pairWord x' tab' := by simp [xt, hz, unpairWord_pairWord]
          have hy' : y = y' := by simp [y, hz, unpairWord_pairWord]
          rw [hxt', unpairWord_pairWord] at hxt
          injection hxt with hp
          have hx' : x' = x := (Prod.mk.inj hp).1
          have htab' : tab' = tab := (Prod.mk.inj hp).2
          subst hx'; subst htab'; subst hy'
          refine ⟨fun hbtrue => ?_, fun htab_ok hL1t => ?_⟩
          · subst hbtrue; exact (hViff xy).mpr ⟨w_fin, hwfin_le, hb⟩
          · have hacc := hfin_ok htab_ok hL1t
            have heq := RunsIn.unique hb hacc
            injection heq
      · have hif_y := RunsInEnv.ifBit_false (t := t_inner) hcmp (by simp [List.headD, hyB1])
          (RunsInEnv.const A [true] env4)
        have hif_v := RunsInEnv.ifBit_true (f := .const [true]) hval rfl
          (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif_y))
        refine ⟨true, ?_, fun x' tab' y' hz hyB1' => ?_⟩
        · change RunsIn A (.letIn (.unOp .pairFst (.var 0)) (.letIn (.unOp .pairSnd (.var 1))
            (.ifBit (.unOp .isValidPair (.var 1)) t_outer (.const [true])))) z [true] (B_chk.eval z.length)
          refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif_v)) ?_
          have hp1_z : (polyBoundProgBudget B1).eval x.length ≤ B_p1.eval z.length :=
            B_p1.eval_mono (by omega)
          have hb1_z := B1.eval_mono (by omega : x.length ≤ z.length)
          simp only [List.length_singleton] at *
          omega
        · have hxt' : xt = pairWord x' tab' := by simp [xt, hz, unpairWord_pairWord]
          have hy' : y = y' := by simp [y, hz, unpairWord_pairWord]
          rw [hxt', unpairWord_pairWord] at hxt
          injection hxt with hp; have hx' : x' = x := (Prod.mk.inj hp).1
          rw [hx', ← hy'] at hyB1'; exact False.elim (hyB1 hyB1')
  refine ⟨B_chk, fun z => ⟨(hrun_body z).choose, (hrun_body z).choose_spec.1⟩, ?_, ?_⟩
  · intro x tab y hyB1 hacc
    obtain ⟨b, hb, hspec⟩ := hrun_body (pairWord (pairWord x tab) y)
    have heq := RunsIn.unique hb hacc; injection heq with hbt
    exact (hspec x tab y rfl hyB1).1 hbt
  · intro x tab y hyB1 htab_ok hL1t
    obtain ⟨b, hb, hspec⟩ := hrun_body (pairWord (pairWord x tab) y)
    have hbt := (hspec x tab y rfl hyB1).2 htab_ok hL1t
    rw [hbt] at hb; exact hb

/-- **Relativized Karp–Lipton Collapse (`relativized_karp_lipton_sigma2_eq_pi2`):**
Whenever `S` is sparse and `NP^A ⊆ P^{A ⊕ S}`, we have `Π_2^{P,A} ⊆ Σ_2^{P,A}` and hence
`Σ_2^{P,A} = Π_2^{P,A}`. Proved directly by witness-prefix self-reduction using `clampClosedProg`
and `inlineSecondOracleTable` (zero circuit encoding needed). -/
theorem relativized_karp_lipton_sigma2_eq_pi2 {A S : Oracle}
    (hS : IsSparse S) (hNP : ∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) :
    ∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L := by
  have hPiToSigma : ∀ L : Lang, InPi2Rel A L → InSigma2Rel A L := by
    intro L hPi2
    rcases hPi2 with ⟨L1, B1, hL1_sig1, hL_iff⟩
    have hL1_np : InNPRel A (complLang L1) := (inSigmaKRel_one_iff_inNPRel A (complLang L1)).mp hL1_sig1
    obtain ⟨V, B2, B_t, hVtot, hViff⟩ := hL1_np
    obtain ⟨M, B_M, hM⟩ := hNP (prefixWitLang A V B2 B_t) (prefixWitLang_in_np A V B2 B_t hVtot)
    obtain ⟨B_cl, hcl_tot, hcl_agree⟩ := clampClosedProg_spec M
    let M_in : OracleWordProg := inlineSecondOracleTable (clampClosedProg M)
    let B_xy : PolyBound := (⟨2, 1⟩ : PolyBound).add B1
    let B_zmax : PolyBound := B2.comp B_xy
    let B_qmax : PolyBound := ((⟨2, 1⟩ : PolyBound).comp B_xy).add (B_zmax.add ⟨4, 0⟩)
    let B_cap : PolyBound := B_M.comp B_qmax
    set selfRedBody := selfRedBodyProg V M_in B1 B2 B_cap
    obtain ⟨B_chk, hchk_tot, hchk_sound, hchk_comp⟩ :=
      selfRed_body_spec V M B1 B2 B_t B_M B_cl hVtot hViff hM hcl_tot hcl_agree
    obtain ⟨B_S, hBS⟩ := hS
    let B_tab : PolyBound := (⟨2 * B_S.coeff + 1, B_S.deg + 2⟩ : PolyBound).comp B_cap
    let L_mid : Lang := fun xt =>
      match unpairWord xt with
      | none => false
      | some (x, _) =>
        (wordsUpTo (B1.eval x.length)).all fun y =>
          match evalFuel A selfRedBody (B_chk.eval (pairWord xt y).length) [pairWord xt y] with
          | some ([true], _) => true
          | _ => false
    -- Show `complLang L_mid ∈ NP^A`
    have hLmid_coNP : InNPRel A (complLang L_mid) := by
      let negVer : OracleWordProg :=
        .letIn (.unOp .pairFst (.var 0))
          (.letIn (.unOp .pairSnd (.var 1))
            (.ifBit (.unOp .isValidPair (.var 1))
              (.letIn (.unOp .pairFst (.var 1))
                (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 1))
                    (.call (polyBoundProg B1) (.var 0)))
                  (.unOp .notBit (.call selfRedBody (.var 3)))
                  (.const [false])))
              (.const [true])))
      let B_p1 := polyBoundProgBudget B1
      let B_tot : PolyBound := ((B_chk.add B_p1).add (B1.add ⟨60, 1⟩)).add ⟨50, 0⟩
      let negOut (xt y : Word) : Bool :=
        match unpairWord xt with
        | none => true
        | some (x, _) =>
          if y.length ≤ B1.eval x.length then
            match evalFuel A selfRedBody (B_chk.eval (pairWord xt y).length) [pairWord xt y] with
            | some ([true], _) => false | _ => true
          else false
      have hBtot_ge : ∀ n, B_chk.eval n + B_p1.eval n + B1.eval n +
          60 * (n + 1) + 50 ≤ B_tot.eval n := by
        intro n
        have e1 := ((B_chk.add B_p1).add (B1.add ⟨60, 1⟩)).eval_add_ge ⟨50, 0⟩ n
        have e2 := (B_chk.add B_p1).eval_add_ge (B1.add ⟨60, 1⟩) n
        have e3 := B_chk.eval_add_ge B_p1 n
        have e4 := B1.eval_add_ge ⟨60, 1⟩ n
        have e5 : (⟨60, 1⟩ : PolyBound).eval n = 60 * (n + 1) := by simp [PolyBound.eval]
        have e6 : (⟨50, 0⟩ : PolyBound).eval n = 50 := by simp [PolyBound.eval]
        change _ ≤ B_tot.eval n at e1; omega
      have hrun_neg : ∀ z : Word,
          ∃ b : Bool,
            RunsIn A negVer z [b] (B_tot.eval z.length) ∧
            (∀ xt y, z = pairWord xt y → b = negOut xt y) := by
        intro z
        set xt := (unpairWord z).map Prod.fst |>.getD []
        set y := (unpairWord z).map Prod.snd |>.getD []
        have hxt_le : xt.length ≤ z.length := unpairWord_fst_len_le z
        have hy_le : y.length ≤ z.length := unpairWord_snd_len_le z
        have hBt := hBtot_ge z.length
        have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
        have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [xt, z])
        simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp] at h1 h2
        set env2 : List Word := [y, xt, z]
        have hval := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 1 env2)
        simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp] at hval
        let t_neg1 : OracleWordProg := .unOp .notBit (.call selfRedBody (.var 3))
        let t_neg0 : OracleWordProg :=
          .letIn (.unOp .pairFst (.var 1))
            (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 1))
                (.call (polyBoundProg B1) (.var 0))) t_neg1 (.const [false]))
        cases hxt : unpairWord xt with
        | none =>
          simp only [hxt, Option.isSome_none] at hval
          have hif := RunsInEnv.ifBit_false (t := t_neg0) hval rfl (RunsInEnv.const A [true] env2)
          refine ⟨true, RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif)) ?_, fun xt' y' hz => ?_⟩
          · simp only [List.length_singleton] at *; omega
          · have hxt' : xt' = xt := by simp [xt, hz, unpairWord_pairWord]
            simp [negOut, hxt', hxt]
        | some p =>
          rcases p with ⟨x, tab⟩
          simp only [hxt, Option.isSome_some] at hval
          have hxle : x.length ≤ z.length := by
            have := pairWord_length x tab; rw [← unpairWord_sound hxt] at this; omega
          have hx_run := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 env2)
          simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, hxt,
            Option.map_some, Option.getD_some] at hx_run
          set env3 : List Word := x :: env2
          have hcmp := RunsInEnv.binOp .unaryLe
            (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 1 env3))
            (RunsInEnv.call (RunsInEnv.var A 0 env3) (runsIn_polyBoundProg A B1 x))
          simp only [env3, env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, evalBinOp,
            unary1, List.length_replicate] at hcmp
          have hp1_z : (polyBoundProgBudget B1).eval x.length ≤ B_p1.eval z.length :=
            B_p1.eval_mono hxle
          have hb1_z := B1.eval_mono hxle
          by_cases hyB1 : y.length ≤ B1.eval x.length
          · obtain ⟨b, rem, hrem⟩ := hchk_tot z
            have hcall := RunsInEnv.call (RunsInEnv.var A 3 env3) ⟨rem, hrem⟩
            simp only [env3, env2, List.getD_cons_succ, List.getD_cons_zero] at hcall
            have hnot := RunsInEnv.unOp .notBit hcall
            simp only [evalUnOp, List.headD_cons] at hnot
            have hif1 := RunsInEnv.ifBit_true (f := .const [false]) hcmp
              (by simp [List.headD, hyB1]) hnot
            have hif0 := RunsInEnv.ifBit_true (f := .const [true]) hval rfl (RunsInEnv.letIn hx_run hif1)
            refine ⟨!b, RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif0)) ?_, fun xt' y' hz => ?_⟩
            · simp only [List.length_singleton] at *; omega
            · have hxt' : xt' = xt := by simp [xt, hz, unpairWord_pairWord]
              have hy' : y' = y := by simp [y, hz, unpairWord_pairWord]
              rw [hxt', hy']; rw [hz, hxt', hy'] at hrem
              simp only [negOut, hxt, hyB1, ↓reduceIte]
              change (!b) = match evalFuel A selfRedBody (B_chk.eval (pairWord xt y).length)
                  [pairWord xt y] with | some ([true], _) => false | _ => true
              rw [hrem]; cases b <;> rfl
          · have hif1 := RunsInEnv.ifBit_false (t := t_neg1) hcmp (by simp [List.headD, hyB1])
              (RunsInEnv.const A [false] env3)
            have hif0 := RunsInEnv.ifBit_true (f := .const [true]) hval rfl (RunsInEnv.letIn hx_run hif1)
            refine ⟨false, RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif0)) ?_, fun xt' y' hz => ?_⟩
            · simp only [List.length_singleton] at *; omega
            · have hxt' : xt' = xt := by simp [xt, hz, unpairWord_pairWord]
              have hy' : y' = y := by simp [y, hz, unpairWord_pairWord]
              simp [negOut, hxt', hy', hxt, hyB1]
      refine ⟨negVer, B1, B_tot, fun z => ⟨(hrun_neg z).choose, (hrun_neg z).choose_spec.1⟩, fun xt => ?_⟩
      have hrun_xt : ∀ y : Word,
          RunsIn A negVer (pairWord xt y) [negOut xt y] (B_tot.eval (pairWord xt y).length) := by
        intro y
        obtain ⟨b, hb, heq⟩ := hrun_neg (pairWord xt y)
        rw [heq xt y rfl] at hb; exact hb
      unfold complLang L_mid
      cases hxt : unpairWord xt with
      | none =>
        simp only [Bool.not_false, true_iff]
        refine ⟨[], by simp, ?_⟩
        have hr := hrun_xt []; simp only [negOut, hxt] at hr; exact hr
      | some p =>
        rcases p with ⟨x, tab⟩
        have hxle_xt : x.length ≤ xt.length := by
          have := pairWord_length x tab; rw [← unpairWord_sound hxt] at this; omega
        simp only [Bool.not_eq_true', List.all_eq_false, mem_wordsUpTo_iff]
        constructor
        · rintro ⟨y, hyB1, hbad⟩
          have hy_xt : y.length ≤ B1.eval xt.length := le_trans hyB1 (B1.eval_mono hxle_xt)
          refine ⟨y, hy_xt, ?_⟩
          have hr := hrun_xt y
          simp only [negOut, hxt, hyB1, ↓reduceIte] at hr
          cases he : evalFuel A selfRedBody (B_chk.eval (pairWord xt y).length) [pairWord xt y] with
          | none => rw [he] at hr; exact hr
          | some r =>
            rcases r with ⟨val, rem⟩
            cases val with
            | nil => rw [he] at hr; exact hr
            | cons b bs =>
              cases b with
              | false => rw [he] at hr; exact hr
              | true =>
                cases bs with
                | nil => rw [he] at hbad; simp at hbad
                | cons _ _ => rw [he] at hr; exact hr
        · rintro ⟨y, _, hacc⟩
          have heq := RunsIn.unique (hrun_xt y) hacc
          injection heq with hb
          simp only [negOut, hxt] at hb
          by_cases hyB1 : y.length ≤ B1.eval x.length
          · simp only [hyB1, ↓reduceIte] at hb
            refine ⟨y, hyB1, ?_⟩
            cases he : evalFuel A selfRedBody (B_chk.eval (pairWord xt y).length) [pairWord xt y] with
            | none => simp
            | some r =>
              rcases r with ⟨val, rem⟩
              cases val with
              | nil => simp
              | cons b bs =>
                cases b with
                | false => simp
                | true =>
                  cases bs with
                  | nil => rw [he] at hb; cases hb
                  | cons _ _ => simp
          · simp only [hyB1, ↓reduceIte] at hb; cases hb
    -- Conclude `InSigma2Rel A L` using `L_mid` and `B_tab`!
    refine ⟨L_mid, B_tab, (inSigmaKRel_one_iff_inNPRel A (complLang L_mid)).mpr hLmid_coNP, fun x => ?_⟩
    have hL_univ : L x = true ↔
        ∀ y : Word, y.length ≤ B1.eval x.length → (complLang L1) (pairWord x y) = true := by
      have hiff := hL_iff x
      unfold complLang at hiff ⊢
      constructor
      · intro hLx y hy
        have hfalse : (!L x) = false := by simp [hLx]
        rw [Bool.not_eq_true']
        by_contra hL1t
        have : L1 (pairWord x y) = true := by cases h : L1 (pairWord x y) <;> simp_all
        have := hiff.mpr ⟨y, hy, this⟩
        rw [hfalse] at this; cases this
      · intro hall
        cases hLx : L x with
        | true => rfl
        | false =>
          have hnt : (!L x) = true := by simp [hLx]
          obtain ⟨y, hy, hL1t⟩ := hiff.mp hnt
          have := hall y hy
          rw [hL1t] at this; cases this
    rw [hL_univ]
    constructor
    · intro hall
      set tab := sparseTableWord S (B_cap.eval x.length)
      have htab_len : tab.length ≤ B_tab.eval x.length :=
        le_trans (sparseTableWord_length_le hBS (B_cap.eval x.length)) (PolyBound.eval_comp_ge _ B_cap x.length)
      refine ⟨tab, htab_len, ?_⟩
      unfold L_mid
      simp only [unpairWord_pairWord, List.all_eq_true, mem_wordsUpTo_iff]
      intro y hy
      have htab_ok : ∀ u : Word, u.length < B_cap.eval x.length → memEncodedWordList tab u = S u :=
        fun u hu => memEncodedWordList_sparseTableWord S (B_cap.eval x.length) u (by omega)
      obtain ⟨rem, hrem⟩ := hchk_comp x tab y hy htab_ok (hall y hy)
      rw [hrem]
    · rintro ⟨tab, _, hmid⟩ y hy
      unfold L_mid at hmid
      simp only [unpairWord_pairWord, List.all_eq_true, mem_wordsUpTo_iff] at hmid
      have hmy := hmid y hy
      cases he : evalFuel A selfRedBody (B_chk.eval (pairWord (pairWord x tab) y).length)
          [pairWord (pairWord x tab) y] with
      | none => rw [he] at hmy; cases hmy
      | some r =>
        rcases r with ⟨val, rem⟩
        cases val with
        | nil => rw [he] at hmy; cases hmy
        | cons b bs =>
          cases b with
          | false => rw [he] at hmy; cases hmy
          | true =>
            cases bs with
            | nil => exact hchk_sound x tab y hy ⟨rem, he⟩
            | cons _ _ => rw [he] at hmy; cases hmy
  intro L
  have hcc : complLang (complLang L) = L := by funext x; simp [complLang]
  exact ⟨fun h => hPiToSigma (complLang L) (by unfold InPi2Rel InPiKRel; rw [hcc]; exact h),
    hPiToSigma L⟩

private theorem inSigmaKRel_mono {A : Oracle} {k : Nat} {L : Lang}
    (h : InSigmaKRel A k L) : InSigmaKRel A (k + 1) L := by
  induction k generalizing L with
  | zero => exact (inSigmaKRel_one_iff_inNPRel A L).mpr (inPRel_imp_inNPRel h)
  | succ k ih =>
    rcases h with ⟨L', B, hL', hiff⟩
    exact ⟨L', B, ih hL', hiff⟩

private theorem inSigma2Rel_exists_closure {A : Oracle} {L L1 : Lang} {B1 : PolyBound}
    (hL1 : InSigma2Rel A L1)
    (hiff : ∀ x : Word, L x = true ↔ ∃ w1 : Word, w1.length ≤ B1.eval x.length ∧
      L1 (pairWord x w1) = true) :
    InSigma2Rel A L := by
  rcases hL1 with ⟨L2, B2, hL2_sig1, hL1_iff⟩
  have hL2_coNP : InNPRel A (complLang L2) := (inSigmaKRel_one_iff_inNPRel A (complLang L2)).mp hL2_sig1
  obtain ⟨V2, B_w2, B_t2, hV2tot, hV2iff⟩ := hL2_coNP
  let L_m : Lang := fun q =>
    match unpairWord q with
    | none => false
    | some (x, w) =>
      match unpairWord w with
      | none => false
      | some (w1, w2) =>
        decide (w1.length ≤ B1.eval x.length) &&
        decide (w2.length ≤ B2.eval (pairWord x w1).length) &&
        L2 (pairWord (pairWord x w1) w2)
  have hLm_coNP : InNPRel A (complLang L_m) := by
    let vm : OracleWordProg :=
      .letIn (.unOp .pairFst (.var 0))
        (.letIn (.unOp .pairSnd (.var 1))
          (.ifBit (.unOp .isValidPair (.var 1))
            (.letIn (.unOp .pairFst (.var 1))
              (.letIn (.unOp .pairSnd (.var 2))
                (.ifBit (.unOp .isValidPair (.var 0))
                  (.letIn (.unOp .pairFst (.var 0))
                    (.letIn (.unOp .pairSnd (.var 1))
                      (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 1))
                          (.call (polyBoundProg B1) (.var 3)))
                        (.letIn (.binOp .pair (.var 3) (.var 1))
                          (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 1))
                              (.call (polyBoundProg B2) (.var 0)))
                            (.letIn (.binOp .pair (.var 0) (.var 1))
                              (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 6))
                                  (.call (polyBoundProg B_w2) (.var 0)))
                                (.call V2 (.binOp .pair (.var 0) (.var 6)))
                                (.const [false])))
                            (.const [true])))
                        (.const [true]))))
                  (.const [true]))))
            (.const [true])))
    let B_wm : PolyBound := B_w2.comp ⟨2, 1⟩
    let B_p1 := polyBoundProgBudget B1
    let B_p2 := polyBoundProgBudget B2
    let B_pw2 := (polyBoundProgBudget B_w2).comp ⟨2, 1⟩
    let B_bw2 := B_w2.comp ⟨2, 1⟩
    let B_vt := B_t2.comp ⟨6, 1⟩
    let B_c := (((B_p1.add B_p2).add (B1.add B2)).add (B_pw2.add B_bw2)).add (B_vt.add ⟨40, 1⟩)
    let B_tm : PolyBound := ⟨20 * B_c.coeff + 500, max B_c.deg 1⟩
    have hBtm_ge : ∀ n, B_p1.eval n + B_p2.eval n + B1.eval n + B2.eval n +
        B_pw2.eval n + B_bw2.eval n + B_vt.eval n + 200 * (n + 1) + 500 ≤ B_tm.eval n := by
      intro n
      have e1 := (((B_p1.add B_p2).add (B1.add B2)).add (B_pw2.add B_bw2)).eval_add_ge
        (B_vt.add ⟨40, 1⟩) n
      have e2 := ((B_p1.add B_p2).add (B1.add B2)).eval_add_ge (B_pw2.add B_bw2) n
      have e3 := (B_p1.add B_p2).eval_add_ge (B1.add B2) n
      have e4 := B_p1.eval_add_ge B2 n
      have e4' := B_p1.eval_add_ge B_p2 n
      have e5 := B1.eval_add_ge B2 n
      have e6 := B_pw2.eval_add_ge B_bw2 n
      have e7 := B_vt.eval_add_ge ⟨40, 1⟩ n
      have e8 : (⟨40, 1⟩ : PolyBound).eval n = 40 * (n + 1) := by simp [PolyBound.eval]
      have h1 : B_c.eval n ≤ B_c.coeff * (n + 1) ^ max B_c.deg 1 := by
        unfold PolyBound.eval; exact Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))
      have h2 : 1 ≤ (n + 1) ^ max B_c.deg 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have h3 : B_tm.eval n = (20 * B_c.coeff + 500) * (n + 1) ^ max B_c.deg 1 := rfl
      change _ ≤ B_c.eval n at e1; nlinarith only [e1, e2, e3, e4', e5, e6, e7, e8, h1, h2, h3]
    -- Single unified execution lemma for `vm` on arbitrary `z`
    let vmOut (q wit : Word) : Bool :=
      match unpairWord q with
      | none => true
      | some (x, w) =>
        match unpairWord w with
        | none => true
        | some (w1, w2) =>
          if w1.length ≤ B1.eval x.length then
            if w2.length ≤ B2.eval (pairWord x w1).length then
              let targ := pairWord (pairWord x w1) w2
              if wit.length ≤ B_w2.eval targ.length then
                match evalFuel A V2 (B_t2.eval (pairWord targ wit).length) [pairWord targ wit] with
                | some ([true], _) => true | _ => false
              else false
            else true
          else true
    have hrun_vm : ∀ z : Word,
        RunsIn A vm z [vmOut ((unpairWord z).map Prod.fst |>.getD [])
          ((unpairWord z).map Prod.snd |>.getD [])] (B_tm.eval z.length) := by
      intro z
      set q := (unpairWord z).map Prod.fst |>.getD []
      set wit := (unpairWord z).map Prod.snd |>.getD []
      have hqle : q.length ≤ z.length := unpairWord_fst_len_le z
      have hwitle : wit.length ≤ z.length := unpairWord_snd_len_le z
      have h1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 [z])
      have h2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 [q, z])
      simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnOp] at h1 h2
      set env2 : List Word := [wit, q, z]
      have hval1 := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 1 env2)
      simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp] at hval1
      have hBt := hBtm_ge z.length
      let t5 : OracleWordProg := .call V2 (.binOp .pair (.var 0) (.var 6))
      let t4 : OracleWordProg := .letIn (.binOp .pair (.var 0) (.var 1))
        (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 6))
            (.call (polyBoundProg B_w2) (.var 0))) t5 (.const [false]))
      let t3 : OracleWordProg := .letIn (.binOp .pair (.var 3) (.var 1))
        (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 1))
            (.call (polyBoundProg B2) (.var 0))) t4 (.const [true]))
      let t2 : OracleWordProg := .letIn (.unOp .pairFst (.var 0))
        (.letIn (.unOp .pairSnd (.var 1))
          (.ifBit (.binOp .unaryLe (.unOp .lenUnary (.var 1))
              (.call (polyBoundProg B1) (.var 3))) t3 (.const [true])))
      let t1 : OracleWordProg := .letIn (.unOp .pairFst (.var 1))
        (.letIn (.unOp .pairSnd (.var 2))
          (.ifBit (.unOp .isValidPair (.var 0)) t2 (.const [true])))
      unfold vmOut
      cases hq : unpairWord q with
      | none =>
        simp only [hq, Option.isSome_none] at hval1 ⊢
        have hif := RunsInEnv.ifBit_false (t := t1) hval1 rfl (RunsInEnv.const A [true] env2)
        refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif)) ?_
        simp only [List.length_singleton] at *; omega
      | some p =>
        rcases p with ⟨x, w⟩
        simp only [hq, Option.isSome_some] at hval1 ⊢
        have hq_eq : q.length = 2 * x.length + w.length + 1 := by
          have := pairWord_length x w; rw [← unpairWord_sound hq] at this; exact this
        have hs1 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 1 env2)
        have hs2 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 2 (x :: env2))
        simp only [env2, List.getD_cons_succ, List.getD_cons_zero, evalUnOp, hq,
          Option.map_some, Option.getD_some] at hs1 hs2
        set env4 : List Word := [w, x, wit, q, z]
        have hval2 := RunsInEnv.unOp .isValidPair (RunsInEnv.var A 0 env4)
        simp only [env4, List.getD_cons_zero, evalUnOp] at hval2
        cases hw : unpairWord w with
        | none =>
          simp only [hw, Option.isSome_none] at hval2 ⊢
          have hif2 := RunsInEnv.ifBit_false (t := t2) hval2 rfl (RunsInEnv.const A [true] env4)
          have hif1 := RunsInEnv.ifBit_true (f := .const [true]) hval1 rfl
            (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
          refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
          simp only [List.length_singleton] at *; omega
        | some pw =>
          rcases pw with ⟨w1, w2⟩
          simp only [hw, Option.isSome_some] at hval2 ⊢
          have hw_eq : w.length = 2 * w1.length + w2.length + 1 := by
            have := pairWord_length w1 w2; rw [← unpairWord_sound hw] at this; exact this
          have hs3 := RunsInEnv.unOp .pairFst (RunsInEnv.var A 0 env4)
          have hs4 := RunsInEnv.unOp .pairSnd (RunsInEnv.var A 1 (w1 :: env4))
          simp only [env4, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, hw,
            Option.map_some, Option.getD_some] at hs3 hs4
          set env6 : List Word := [w2, w1, w, x, wit, q, z]
          have hcmp1 := RunsInEnv.binOp .unaryLe
            (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 1 env6))
            (RunsInEnv.call (RunsInEnv.var A 3 env6) (runsIn_polyBoundProg A B1 x))
          simp only [env6, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
            unary1, List.length_replicate] at hcmp1
          have hp1_z : (polyBoundProgBudget B1).eval x.length ≤ B_p1.eval z.length :=
            B_p1.eval_mono (by omega)
          have hb1_z := B1.eval_mono (by omega : x.length ≤ z.length)
          by_cases hw1 : w1.length ≤ B1.eval x.length
          · simp only [hw1, ↓reduceIte]
            set xw1 := pairWord x w1
            have hxw1_le : xw1.length ≤ z.length := by rw [pairWord_length]; omega
            have hxw1_run := RunsInEnv.binOp .pair (RunsInEnv.var A 3 env6) (RunsInEnv.var A 1 env6)
            simp only [env6, List.getD_cons_succ, List.getD_cons_zero, evalBinOp] at hxw1_run
            set env7 : List Word := xw1 :: env6
            have hcmp2 := RunsInEnv.binOp .unaryLe
              (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 1 env7))
              (RunsInEnv.call (RunsInEnv.var A 0 env7) (runsIn_polyBoundProg A B2 xw1))
            simp only [env7, env6, List.getD_cons_zero, List.getD_cons_succ, evalUnOp, evalBinOp,
              unary1, List.length_replicate] at hcmp2
            have hp2_z : (polyBoundProgBudget B2).eval xw1.length ≤ B_p2.eval z.length :=
              B_p2.eval_mono hxw1_le
            have hb2_z := B2.eval_mono hxw1_le
            by_cases hw2 : w2.length ≤ B2.eval xw1.length
            · simp only [hw2, ↓reduceIte]
              set targ := pairWord xw1 w2
              have htarg_le : targ.length ≤ (⟨2, 1⟩ : PolyBound).eval z.length := by
                simp only [targ, xw1, pairWord_length, PolyBound.eval, Nat.pow_one]; omega
              have hpw2_z : (polyBoundProgBudget B_w2).eval targ.length ≤ B_pw2.eval z.length :=
                le_trans ((polyBoundProgBudget B_w2).eval_mono htarg_le)
                  ((polyBoundProgBudget B_w2).eval_comp_ge ⟨2, 1⟩ z.length)
              have hbw2_z : B_w2.eval targ.length ≤ B_bw2.eval z.length :=
                le_trans (B_w2.eval_mono htarg_le) (B_w2.eval_comp_ge ⟨2, 1⟩ z.length)
              have htarg_run := RunsInEnv.binOp .pair (RunsInEnv.var A 0 env7) (RunsInEnv.var A 1 env7)
              simp only [env7, env6, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at htarg_run
              set env8 : List Word := targ :: env7
              have hcmp3 := RunsInEnv.binOp .unaryLe
                (RunsInEnv.unOp .lenUnary (RunsInEnv.var A 6 env8))
                (RunsInEnv.call (RunsInEnv.var A 0 env8) (runsIn_polyBoundProg A B_w2 targ))
              simp only [env8, env7, env6, List.getD_cons_zero, List.getD_cons_succ,
                evalUnOp, evalBinOp, unary1, List.length_replicate] at hcmp3
              by_cases hwit : wit.length ≤ B_w2.eval targ.length
              · simp only [hwit, ↓reduceIte]
                obtain ⟨b, rem, hrem⟩ := hV2tot (pairWord targ wit)
                have hm : (match evalFuel A V2 (B_t2.eval (pairWord targ wit).length)
                    [pairWord targ wit] with | some ([true], _) => true | _ => false) = b := by
                  rw [hrem]; cases b <;> rfl
                rw [hm]
                have harg_le : (pairWord targ wit).length ≤ (⟨6, 1⟩ : PolyBound).eval z.length := by
                  simp only [targ, xw1, pairWord_length, PolyBound.eval, Nat.pow_one]; omega
                have hvt_z : B_t2.eval (pairWord targ wit).length ≤ B_vt.eval z.length :=
                  le_trans (B_t2.eval_mono harg_le) (B_t2.eval_comp_ge ⟨6, 1⟩ z.length)
                have hp_in := RunsInEnv.binOp .pair (RunsInEnv.var A 0 env8) (RunsInEnv.var A 6 env8)
                simp only [env8, env7, env6, List.getD_cons_zero, List.getD_cons_succ,
                  evalBinOp] at hp_in
                have hcall := RunsInEnv.call hp_in ⟨rem, hrem⟩
                have hif5 := RunsInEnv.ifBit_true (f := .const [false]) hcmp3
                  (by simp [hwit]) hcall
                have hif4 := RunsInEnv.ifBit_true (f := .const [true]) hcmp2
                  (by simp [hw2]) (RunsInEnv.letIn htarg_run hif5)
                have hif3 := RunsInEnv.ifBit_true (f := .const [true]) hcmp1
                  (by simp [hw1]) (RunsInEnv.letIn hxw1_run hif4)
                have hif2 := RunsInEnv.ifBit_true (f := .const [true]) hval2 rfl
                  (RunsInEnv.letIn hs3 (RunsInEnv.letIn hs4 hif3))
                have hif1 := RunsInEnv.ifBit_true (f := .const [true]) hval1 rfl
                  (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
                refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
                have htl : targ.length ≤ 2 * z.length := by simp only [targ, xw1, pairWord_length]; omega
                have hpl : (pairWord targ wit).length = 2 * targ.length + wit.length + 1 :=
                  pairWord_length targ wit
                omega
              · simp only [hwit, ↓reduceIte]
                have hif5 := RunsInEnv.ifBit_false (t := t5) hcmp3 (by simp [hwit])
                  (RunsInEnv.const A [false] env8)
                have hif4 := RunsInEnv.ifBit_true (f := .const [true]) hcmp2
                  (by simp [hw2]) (RunsInEnv.letIn htarg_run hif5)
                have hif3 := RunsInEnv.ifBit_true (f := .const [true]) hcmp1
                  (by simp [hw1]) (RunsInEnv.letIn hxw1_run hif4)
                have hif2 := RunsInEnv.ifBit_true (f := .const [true]) hval2 rfl
                  (RunsInEnv.letIn hs3 (RunsInEnv.letIn hs4 hif3))
                have hif1 := RunsInEnv.ifBit_true (f := .const [true]) hval1 rfl
                  (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
                refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
                have htl : targ.length ≤ 2 * z.length := by simp only [targ, xw1, pairWord_length]; omega
                simp only [List.length_singleton] at *; omega
            · simp only [hw2, ↓reduceIte]
              have hif4 := RunsInEnv.ifBit_false (t := t4) hcmp2 (by simp [hw2])
                (RunsInEnv.const A [true] env7)
              have hif3 := RunsInEnv.ifBit_true (f := .const [true]) hcmp1
                (by simp [hw1]) (RunsInEnv.letIn hxw1_run hif4)
              have hif2 := RunsInEnv.ifBit_true (f := .const [true]) hval2 rfl
                (RunsInEnv.letIn hs3 (RunsInEnv.letIn hs4 hif3))
              have hif1 := RunsInEnv.ifBit_true (f := .const [true]) hval1 rfl
                (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
              refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
              simp only [List.length_singleton] at *; omega
          · simp only [hw1, ↓reduceIte]
            have hif3 := RunsInEnv.ifBit_false (t := t3) hcmp1 (by simp [hw1])
              (RunsInEnv.const A [true] env6)
            have hif2 := RunsInEnv.ifBit_true (f := .const [true]) hval2 rfl
              (RunsInEnv.letIn hs3 (RunsInEnv.letIn hs4 hif3))
            have hif1 := RunsInEnv.ifBit_true (f := .const [true]) hval1 rfl
              (RunsInEnv.letIn hs1 (RunsInEnv.letIn hs2 hif2))
            refine RunsIn.mono (RunsInEnv.letIn h1 (RunsInEnv.letIn h2 hif1)) ?_
            simp only [List.length_singleton] at *; omega
    refine ⟨vm, B_wm, B_tm, fun z => ⟨_, hrun_vm z⟩, fun q => ?_⟩
    have hrun_pair : ∀ wit : Word,
        RunsIn A vm (pairWord q wit) [vmOut q wit] (B_tm.eval (pairWord q wit).length) := by
      intro wit
      have hr := hrun_vm (pairWord q wit)
      simp only [unpairWord_pairWord, Option.map_some, Option.getD_some] at hr
      exact hr
    unfold complLang L_m
    cases hq : unpairWord q with
    | none =>
      simp only [Bool.not_false, true_iff]
      refine ⟨[], by simp, ?_⟩
      have hr := hrun_pair []
      simp only [vmOut, hq] at hr; exact hr
    | some p =>
      rcases p with ⟨x, w⟩
      dsimp only
      cases hw : unpairWord w with
      | none =>
        simp only [Bool.not_false, true_iff]
        refine ⟨[], by simp, ?_⟩
        have hr := hrun_pair []
        simp only [vmOut, hq, hw] at hr; exact hr
      | some pw =>
        rcases pw with ⟨w1, w2⟩
        dsimp only
        have htarg_le : (pairWord (pairWord x w1) w2).length ≤ (⟨2, 1⟩ : PolyBound).eval q.length := by
          have h1 := pairWord_length x w; rw [← unpairWord_sound hq] at h1
          have h2 := pairWord_length w1 w2; rw [← unpairWord_sound hw] at h2
          simp only [pairWord_length, PolyBound.eval, Nat.pow_one]; omega
        by_cases hw1 : w1.length ≤ B1.eval x.length
        · by_cases hw2 : w2.length ≤ B2.eval (pairWord x w1).length
          · simp only [hw1, hw2, decide_true, Bool.true_and]
            have hv := hV2iff (pairWord (pairWord x w1) w2)
            unfold complLang at hv
            rw [hv]
            constructor
            · rintro ⟨wit, hwit_le, hwit_acc⟩
              have hwit_m : wit.length ≤ B_wm.eval q.length :=
                le_trans hwit_le (le_trans (B_w2.eval_mono htarg_le) (B_w2.eval_comp_ge ⟨2, 1⟩ q.length))
              refine ⟨wit, hwit_m, ?_⟩
              have hr := hrun_pair wit
              simp only [vmOut, hq, hw, hw1, hw2, hwit_le, ↓reduceIte] at hr
              obtain ⟨rem, hrem⟩ := hwit_acc
              rw [hrem] at hr; exact hr
            · rintro ⟨wit, _, hacc⟩
              have heq := RunsIn.unique (hrun_pair wit) hacc
              injection heq with hb
              simp only [vmOut, hq, hw, hw1, hw2, ↓reduceIte] at hb
              by_cases hwit : wit.length ≤ B_w2.eval (pairWord (pairWord x w1) w2).length
              · simp only [hwit, ↓reduceIte] at hb
                cases he : evalFuel A V2
                    (B_t2.eval (pairWord (pairWord (pairWord x w1) w2) wit).length)
                    [pairWord (pairWord (pairWord x w1) w2) wit] with
                | none => rw [he] at hb; cases hb
                | some r =>
                  rcases r with ⟨val, rem⟩
                  cases val with
                  | nil => rw [he] at hb; cases hb
                  | cons b bs =>
                    cases b with
                    | false => rw [he] at hb; cases hb
                    | true =>
                      cases bs with
                      | nil => exact ⟨wit, hwit, rem, he⟩
                      | cons _ _ => rw [he] at hb; cases hb
              · simp only [hwit, ↓reduceIte] at hb; cases hb
          · simp only [hw1, hw2, decide_true, decide_false, Bool.true_and, Bool.false_and,
              Bool.not_false, true_iff]
            refine ⟨[], by simp, ?_⟩
            have hr := hrun_pair []
            simp only [vmOut, hq, hw, hw1, hw2, ↓reduceIte] at hr; exact hr
        · simp only [hw1, decide_false, Bool.false_and, Bool.not_false, true_iff]
          refine ⟨[], by simp, ?_⟩
          have hr := hrun_pair []
          simp only [vmOut, hq, hw, hw1, ↓reduceIte] at hr; exact hr
  let B_xy : PolyBound := (⟨2, 1⟩ : PolyBound).add B1
  let B_pair : PolyBound := ((⟨2, 1⟩ : PolyBound).comp B1).add ((B2.comp B_xy).add ⟨2, 0⟩)
  refine ⟨L_m, B_pair, (inSigmaKRel_one_iff_inNPRel A (complLang L_m)).mpr hLm_coNP, fun x => ?_⟩
  rw [hiff x]
  constructor
  · rintro ⟨w1, hw1, hL1⟩
    obtain ⟨w2, hw2, hL2⟩ := (hL1_iff (pairWord x w1)).mp hL1
    refine ⟨pairWord w1 w2, ?_, ?_⟩
    · have h1 := ((⟨2, 1⟩ : PolyBound).comp B1).eval_add_ge ((B2.comp B_xy).add ⟨2, 0⟩) x.length
      have h2 := (B2.comp B_xy).eval_add_ge ⟨2, 0⟩ x.length
      have h3 : (⟨2, 0⟩ : PolyBound).eval x.length = 2 := by simp [PolyBound.eval]
      have h4 := (⟨2, 1⟩ : PolyBound).eval_comp_ge B1 x.length
      have h5 : (⟨2, 1⟩ : PolyBound).eval (B1.eval x.length) = 2 * (B1.eval x.length + 1) := by simp [PolyBound.eval]
      have h6 : (pairWord x w1).length ≤ B_xy.eval x.length := by
        have e1 := (⟨2, 1⟩ : PolyBound).eval_add_ge B1 x.length
        have e2 : (⟨2, 1⟩ : PolyBound).eval x.length = 2 * (x.length + 1) := by simp [PolyBound.eval]
        rw [pairWord_length]; change _ ≤ ((⟨2, 1⟩ : PolyBound).add B1).eval x.length; omega
      have h7 := le_trans (B2.eval_mono h6) (B2.eval_comp_ge B_xy x.length)
      rw [pairWord_length]; change _ ≤ (((⟨2, 1⟩ : PolyBound).comp B1).add ((B2.comp B_xy).add ⟨2, 0⟩)).eval x.length
      omega
    · simp only [L_m, unpairWord_pairWord, hw1, hw2, decide_true, Bool.true_and, hL2]
  · rintro ⟨w, _, hLm⟩
    unfold L_m at hLm
    simp only [unpairWord_pairWord] at hLm
    cases hw : unpairWord w with
    | none => rw [hw] at hLm; cases hLm
    | some pw =>
      rcases pw with ⟨w1, w2⟩
      rw [hw] at hLm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLm
      rcases hLm with ⟨⟨hw1, hw2⟩, hL2⟩
      exact ⟨w1, hw1, (hL1_iff (pairWord x w1)).mpr ⟨w2, hw2, hL2⟩⟩

/-- **Relativized Karp–Lipton Polynomial-Hierarchy Collapse (`relativized_karp_lipton_ph_collapse`):**
Whenever `S` is sparse and `NP^A ⊆ P^{A ⊕ S}`, the entire relativized polynomial hierarchy `PH^A`
collapses to `Σ_2^{P,A}` (`∀ L, InPHRel A L → InSigma2Rel A L`). -/
theorem relativized_karp_lipton_ph_collapse {A S : Oracle}
    (hS : IsSparse S) (hNP : ∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) :
    ∀ L : Lang, InPHRel A L → InSigma2Rel A L := by
  have hKL := relativized_karp_lipton_sigma2_eq_pi2 hS hNP
  have hStep : ∀ k : Nat, ∀ L : Lang, InSigmaKRel A k L → InSigma2Rel A L := by
    intro k
    induction k with
    | zero => intro L hL; exact inSigmaKRel_mono (inSigmaKRel_mono hL)
    | succ k ih =>
      cases k with
      | zero => intro L hL; exact inSigmaKRel_mono hL
      | succ k' =>
        cases k' with
        | zero => intro L hL; exact hL
        | succ k'' =>
          intro L hL
          rcases hL with ⟨L1, B1, hL1_prev, hiff⟩
          have hL1_sig2 : InSigma2Rel A (complLang L1) := ih (complLang L1) hL1_prev
          have hL1_pi2 : InPi2Rel A (complLang L1) := (hKL (complLang L1)).mp hL1_sig2
          have hL1_sig2' : InSigma2Rel A L1 := by
            unfold InPi2Rel InPiKRel at hL1_pi2
            have hcc : complLang (complLang L1) = L1 := by funext x; simp [complLang]
            rw [hcc] at hL1_pi2; exact hL1_pi2
          exact inSigma2Rel_exists_closure hL1_sig2' hiff
  intro L ⟨k, hk⟩
  exact hStep k L hk

/-- **Flagship Theorem 3 (`im89_ph_sparse_witness_oracle_separation`):**
Simultaneously establishes for the explicit pair `(im89OracleA, im89OracleS)`:
1. `S` is a `1`-sparse tally oracle with `NP^A ⊆ P^{A ⊕ S}` and `NP^A ⊆ P^A/poly`;
2. `Σ_2^{P,A} = Π_2^{P,A}` and `PH^A = Σ_2^{P,A}` (relativized Karp–Lipton collapse holds at `A`);
3. Yet `P^A ≠ NP^A`, demonstrating that Karp–Lipton's `Σ_2 = Π_2` collapse is sharp under
   relativizing techniques. -/
theorem im89_ph_sparse_witness_oracle_separation :
    ∃ (A S : Oracle),
      IsTally S ∧
      IsSparse S ∧
      (∀ n : Nat, censusAt S n ≤ 1) ∧
      (∀ L : Lang, InNPRel A L → InPRel (joinOracle A S) L) ∧
      (∀ L : Lang, InSigma2Rel A L ↔ InPi2Rel A L) ∧
      (∀ L : Lang, InPHRel A L → InSigma2Rel A L) ∧
      ¬ (∀ L : Lang, InNPRel A L → InPRel A L) := by
  obtain ⟨A, S, hT, hS, h1, hNP_AS, _, _, hneq⟩ := im89_np_in_p_sparse_yet_p_neq_np
  exact ⟨A, S, hT, hS, h1, hNP_AS,
    relativized_karp_lipton_sigma2_eq_pi2 hS hNP_AS,
    relativized_karp_lipton_ph_collapse hS hNP_AS,
    hneq⟩

end PNP.IM89
