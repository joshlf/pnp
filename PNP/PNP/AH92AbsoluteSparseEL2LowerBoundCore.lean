/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AH92ExtendedLowHierarchyCore

/-!
# Allender–Hemachandra (1992): Absolute Lower Bound `SPARSE ⊄ EL_2`

This module proves the absolute lower bound of Eric Allender and Lane A. Hemachandra,
*"Lower bounds for the low hierarchy"*, *Journal of the ACM* **39**(1):234–251 (January 1992),
`doi:10.1145/147508.147546`: there is a sparse set outside the second level `EL_2` of the
extended low hierarchy. Together with `SPARSE ⊆ EL_3` this shows that the upper bound of
Balcázar, Book, and Schöning is optimal and that `EL_2 ⊊ EL_3`. No complexity-theoretic
hypothesis is used.

## Main Components

1. **Counting (Section 1).** Duplicate-freeness of `allWords`, the pigeonhole lemma
   `exists_unqueried`, the canonical choice `firstUnqueried`, and
   `exists_gt_four_mul_lt_pow`: exponentials eventually exceed every polynomial clock.
2. **Stage-wise oracle constructions (Section 2).** `stageOracle`, `limitOracle`, and their
   stability lemmas for strictly increasing stage lengths.
3. **Machine enumeration and diagonalization lengths (Section 3).** The surjective
   enumeration `machineAt` of verifier–bound pairs, the per-stage polynomial `stageBound`,
   the lengths `diagLen` with `4 * stageBound e (n_e) < 2 ^ n_e` and a gap beyond everything
   stage `e` can query, and the exhaustive witness search `findWitness`.
4. **Generic stage diagonalization (Section 4).** Oracle contexts `OracleCtx` (`directCtx`,
   `joinCtx U`), the words `selQueries` of the oracle under construction that a run refers
   to, `Fooling` stage policies, and the generic theorem `diag_fools`.
5. **The test language (Section 5).** `coUnarySlice S = {1^n | S ∩ {0,1}^n = ∅}` and
   `coUnarySlice_in_PiP1`: `coUnarySlice S ∈ Π_1^{P,S}` for every `S`.
6. **The diagonal sparse set (Section 6).** The single-word policy `singleAdd`, the set
   `sDiag`, and the flagship theorems `ah92_sparse_not_subset_EL2`,
   `ah92_EL2_strict_subset_EL3`, `ah92_sparse_EL3_optimal`, and
   `ah92_tally_vs_sparse_EL2_separation`.

## Scope Notes

- **Why the bound is absolute.** A verifier for `NP^{S ⊕ SAT}` on input `1^n` asks polynomially
  many queries along an accepting path; the queries to the `SAT` half are answered without
  reference to `S`, and fewer than `2 ^ n` words of `S` are referred to, so a single unqueried
  word of length `n` can be added to `S` without changing the accepting path while making
  `1^n` a non-member of `coUnarySlice S`. The same argument works for every fixed oracle `U`
  in place of `SAT` (`sparse_fools_fixed_oracle`).
- **Explicit construction.** `sDiag` is defined by an explicit stage construction using
  exhaustive witness search (`findWitness`) and least diagonalization lengths (`Nat.find`); it
  is an ordinary executable Lean definition. The search is exponential, in line with
  `sDiag ∉ P` (`sDiag_not_inP`).
- **Census.** `sDiag` has at most one word of each length (`sDiag_slice_le_one`), hence census
  at most `m + 1` up to length `m`.
-/

set_option autoImplicit false

namespace PNP.AH92

/-! ## Section 1: Counting Binary Words and Unqueried Strings -/

/-- The list of all binary words of length `n` has no duplicates. -/
theorem allWords_nodup : ∀ n : Nat, (allWords n).Nodup
  | 0 => by simp [allWords]
  | n + 1 => by
    simp only [allWords]
    refine List.Nodup.append ((allWords_nodup n).map (List.cons_injective))
      ((allWords_nodup n).map (List.cons_injective)) ?_
    refine List.disjoint_left.mpr (fun a h1 h2 => ?_)
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h2
    simp at hv

/-- **Pigeonhole.** Fewer than `2 ^ n` queried words leave some word of length `n` unqueried. -/
theorem exists_unqueried {n : Nat} {Q : List Word} (h : Q.length < 2 ^ n) :
    ∃ w : Word, w ∈ allWords n ∧ w ∉ Q := by
  by_contra hne
  have hsub : allWords n ⊆ Q := fun w hw => by
    by_contra hw'
    exact hne ⟨w, hw, hw'⟩
  have hle := ((allWords_nodup n).subperm hsub).length_le
  rw [allWords_length] at hle
  omega

/-- The first word of length `n`, in the canonical enumeration, that is not among the queried
words `Q`. -/
def firstUnqueried (n : Nat) (Q : List Word) : Option Word :=
  (allWords n).find? (fun w => decide (w ∉ Q))

/-- With fewer than `2 ^ n` queried words, `firstUnqueried` returns an unqueried word of length
exactly `n`. -/
theorem firstUnqueried_spec {n : Nat} {Q : List Word} (h : Q.length < 2 ^ n) :
    ∃ w : Word, firstUnqueried n Q = some w ∧ w.length = n ∧ w ∉ Q := by
  cases hf : firstUnqueried n Q with
  | none =>
    obtain ⟨w, hw, hwQ⟩ := exists_unqueried h
    have := List.find?_eq_none.mp hf w hw
    simp [hwQ] at this
  | some w =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    exact ⟨w, rfl, mem_allWords.mp h2, by simpa using h1⟩

/-- A duplicate-free list in which any two members satisfying `p` coincide has at most one
member satisfying `p`. -/
theorem filter_length_le_one {l : List Word} (hl : l.Nodup) {p : Word → Bool}
    (hp : ∀ a ∈ l, ∀ b ∈ l, p a = true → p b = true → a = b) : (l.filter p).length ≤ 1 := by
  have hnd : (l.filter p).Nodup := hl.filter _
  rcases hf : l.filter p with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · exfalso
    rw [hf] at hnd
    have ha : a ∈ l.filter p := by rw [hf]; simp
    have hb : b ∈ l.filter p := by rw [hf]; simp
    have hab := hp a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
      (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
    rw [hab] at hnd
    simp at hnd

/-- **Exponentials beat polynomial clocks.** Beyond every threshold `m` there is a length `n`
with `4 * T.eval n < 2 ^ n`. -/
theorem exists_gt_four_mul_lt_pow (T : PolyBound) (m : Nat) :
    ∃ n : Nat, m < n ∧ 4 * T.eval n < 2 ^ n := by
  obtain ⟨c, d⟩ := T
  obtain ⟨j, hj⟩ : ∃ j : Nat, j = 4 * c * (d + 1) ^ d + m + 1 := ⟨_, rfl⟩
  refine ⟨d * (j + 1) + j, by omega, ?_⟩
  have h1 : d * (j + 1) + j + 1 = (d + 1) * (j + 1) := by ring
  have hX : (j + 1) ^ d ≤ (2 ^ (j + 1)) ^ d :=
    Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) d
  have hj2 : j < 2 ^ j := Nat.lt_two_pow_self
  have hK : 4 * c * (d + 1) ^ d ≤ j := by omega
  have hpos : 0 < (2 ^ (j + 1)) ^ d := Nat.pos_of_ne_zero (by positivity)
  have h2 : 2 ^ (d * (j + 1) + j) = (2 ^ (j + 1)) ^ d * 2 ^ j := by
    rw [Nat.pow_add, Nat.mul_comm d (j + 1), Nat.pow_mul]
  show 4 * (c * (d * (j + 1) + j + 1) ^ d) < 2 ^ (d * (j + 1) + j)
  rw [h1, h2, Nat.mul_pow]
  calc 4 * (c * ((d + 1) ^ d * (j + 1) ^ d))
      = (4 * c * (d + 1) ^ d) * (j + 1) ^ d := by ring
    _ ≤ j * (2 ^ (j + 1)) ^ d := Nat.mul_le_mul hK hX
    _ < 2 ^ j * (2 ^ (j + 1)) ^ d := Nat.mul_lt_mul_of_pos_right hj2 hpos
    _ = (2 ^ (j + 1)) ^ d * 2 ^ j := Nat.mul_comm _ _

/-! ## Section 2: Stage-Wise Oracle Constructions -/

/-- Oracle after the first `e` stages of a stage-wise construction: stage `e` adds the words of
length exactly `len e` selected by the policy `add e` from the oracle built so far. -/
def stageOracle (len : Nat → Nat) (add : Nat → Oracle → Oracle) : Nat → Oracle
  | 0 => emptyOracle
  | e + 1 => fun v =>
    stageOracle len add e v || (decide (v.length = len e) && add e (stageOracle len add e) v)

/-- Limit oracle of a stage-wise construction, computed at a stage beyond the length of the
queried word. -/
def limitOracle (len : Nat → Nat) (add : Nat → Oracle → Oracle) : Oracle :=
  fun v => stageOracle len add (v.length + 1) v

/-- A strictly increasing sequence of stage lengths is monotone. -/
theorem stageLen_mono {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1)) {e e' : Nat}
    (h : e ≤ e') : len e ≤ len e' := by
  induction e', h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hlen k))

/-- A strictly increasing sequence of stage lengths dominates the identity. -/
theorem le_stageLen {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1)) : ∀ e : Nat, e ≤ len e
  | 0 => Nat.zero_le _
  | e + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (le_stageLen hlen e) (hlen e))

/-- Every word present after `e` stages has the length of an earlier stage. -/
theorem stageOracle_length (len : Nat → Nat) (add : Nat → Oracle → Oracle) {v : Word} :
    ∀ {e : Nat}, stageOracle len add e v = true → ∃ e', e' < e ∧ v.length = len e'
  | 0, h => by simp [stageOracle, emptyOracle] at h
  | e + 1, h => by
    simp only [stageOracle, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, _⟩
    · obtain ⟨e', he', hv⟩ := stageOracle_length len add h
      exact ⟨e', Nat.lt_succ_of_lt he', hv⟩
    · exact ⟨e, Nat.lt_succ_self e, h⟩

/-- Stages at or beyond the length of a word no longer change its membership. -/
theorem stageOracle_stable {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1))
    (add : Nat → Oracle → Oracle) {v : Word} {e e' : Nat} (hv : v.length < len e)
    (h : e ≤ e') : stageOracle len add e' v = stageOracle len add e v := by
  induction e', h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hne : ¬ v.length = len k := by
      have := stageLen_mono hlen hk
      omega
    simp [stageOracle, ih, hne]

/-- The limit oracle agrees with every stage whose length exceeds the length of the word. -/
theorem limitOracle_eq_stage {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1))
    (add : Nat → Oracle → Oracle) {v : Word} {e : Nat} (hv : v.length < len e) :
    limitOracle len add v = stageOracle len add e v := by
  have hv' : v.length < len (v.length + 1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_stageLen hlen _)
  unfold limitOracle
  rcases Nat.le_total e (v.length + 1) with h | h
  · exact stageOracle_stable hlen add hv h
  · exact (stageOracle_stable hlen add hv' h).symm

/-- On words of the stage length `len e`, the limit oracle is exactly the policy of stage `e`
applied to the oracle built before stage `e`. -/
theorem limitOracle_at_len {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1))
    (add : Nat → Oracle → Oracle) {v : Word} {e : Nat} (hv : v.length = len e) :
    limitOracle len add v = add e (stageOracle len add e) v := by
  rw [limitOracle_eq_stage hlen add (e := e + 1) (by rw [hv]; exact hlen e)]
  have hf : stageOracle len add e v = false := by
    by_contra hne
    have ht : stageOracle len add e v = true := by simpa using hne
    obtain ⟨e', he', hv'⟩ := stageOracle_length len add ht
    have h1 : len e' < len e := Nat.lt_of_lt_of_le (hlen e') (stageLen_mono hlen he')
    omega
  simp [stageOracle, hf, hv]

/-- Before stage `e`, no word of length `len e` or more has been added. -/
theorem stageOracle_eq_false {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1))
    (add : Nat → Oracle → Oracle) {v : Word} {e : Nat} (hv : len e ≤ v.length) :
    stageOracle len add e v = false := by
  by_contra hne
  have ht : stageOracle len add e v = true := by simpa using hne
  obtain ⟨e', he', hv'⟩ := stageOracle_length len add ht
  have h1 : len e' < len e := Nat.lt_of_lt_of_le (hlen e') (stageLen_mono hlen he')
  omega

/-- Below the next stage length and away from the current stage length, the limit oracle
agrees with the oracle built before the current stage. -/
theorem limitOracle_eq_prev {len : Nat → Nat} (hlen : ∀ e, len e < len (e + 1))
    (add : Nat → Oracle → Oracle) {v : Word} {e : Nat} (hv : v.length < len (e + 1))
    (hne : v.length ≠ len e) : limitOracle len add v = stageOracle len add e v := by
  rw [limitOracle_eq_stage hlen add hv]
  simp [stageOracle, hne]

/-! ## Section 3: Machine Enumeration and Diagonalization Lengths -/

/-- Enumeration of all pairs of a verifier program and a witness-length bound. -/
def machineAt (e : Nat) : OracleProg × PolyBound :=
  (Encodable.decode (α := OracleProg × PolyBound) e).getD (.prim .ident, PolyBound.const 0)

/-- Every verifier–bound pair occurs in the enumeration. -/
theorem machineAt_surj (p : OracleProg) (q : PolyBound) : ∃ e : Nat, machineAt e = (p, q) :=
  ⟨Encodable.encode (p, q), by simp [machineAt]⟩

/-- Polynomial bound on the clock (hence on the number and length of oracle queries) of the
`e`-th verifier on unary inputs with witnesses within the `e`-th witness bound. -/
def stageBound (e : Nat) : PolyBound := horizon (machineAt e).1 (machineAt e).2

/-- Diagonalization lengths `n_0 < n_1 < ...`: `n_e` is the least length beyond `n_{e-1}` plus
the reach of stage `e - 1` at which `2 ^ n_e` exceeds four times the stage bound. -/
def diagLen : Nat → Nat
  | 0 => Nat.find (exists_gt_four_mul_lt_pow (stageBound 0) 0)
  | e + 1 => Nat.find (exists_gt_four_mul_lt_pow (stageBound (e + 1))
      (diagLen e + (stageBound e).eval (diagLen e)))

/-- At its diagonalization length, four times the stage bound is below `2 ^ n_e`. -/
theorem diagLen_pow (e : Nat) : 4 * (stageBound e).eval (diagLen e) < 2 ^ diagLen e := by
  cases e with
  | zero => exact (Nat.find_spec (exists_gt_four_mul_lt_pow (stageBound 0) 0)).2
  | succ e => exact (Nat.find_spec (exists_gt_four_mul_lt_pow (stageBound (e + 1)) _)).2

/-- The next diagonalization length lies beyond everything stage `e` can query. -/
theorem diagLen_gap (e : Nat) :
    diagLen e + (stageBound e).eval (diagLen e) < diagLen (e + 1) :=
  (Nat.find_spec (exists_gt_four_mul_lt_pow (stageBound (e + 1)) _)).1

/-- Diagonalization lengths are strictly increasing. -/
theorem diagLen_lt (e : Nat) : diagLen e < diagLen (e + 1) :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (diagLen_gap e)

/-- First accepted witness, in the canonical enumeration of words within the witness bound, of
the verifier `p` on input `x` with oracle `X`. -/
def findWitness (p : OracleProg) (q : PolyBound) (X : Oracle) (x : Word) : Option Word :=
  (allWordsLe (q.eval x.length)).find? (fun w => accepts p X (pairWord x w))

/-- A failed witness search means that no witness within the bound is accepted. -/
theorem findWitness_none {p : OracleProg} {q : PolyBound} {X : Oracle} {x : Word}
    (h : findWitness p q X x = none) {w : Word} (hw : w.length ≤ q.eval x.length) :
    accepts p X (pairWord x w) = false := by
  have := List.find?_eq_none.mp h w (mem_allWordsLe.mpr hw)
  simpa using this

/-- A successful witness search returns an accepted witness within the bound. -/
theorem findWitness_some {p : OracleProg} {q : PolyBound} {X : Oracle} {x w : Word}
    (h : findWitness p q X x = some w) :
    w.length ≤ q.eval x.length ∧ accepts p X (pairWord x w) = true :=
  ⟨mem_allWordsLe.mp (List.mem_of_find?_eq_some h),
    List.find?_some (p := fun w => accepts p X (pairWord x w)) h⟩

/-! ## Section 4: Generic Stage Diagonalization -/

/-- An oracle context describes how the oracle under construction is presented to the machines
being diagonalized against, and which word of that oracle (if any) a machine query refers
to. -/
structure OracleCtx where
  -- The oracle presented to the machines, built from the oracle under construction.
  wrap : Oracle → Oracle
  -- The word of the oracle under construction that a machine query refers to, if any.
  sel : Word → Option Word
  -- Selected words are no longer than the queries referring to them.
  sel_length : ∀ z v : Word, sel z = some v → v.length ≤ z.length
  -- The answer to a query depends only on the selected word of the oracle under construction.
  wrap_congr : ∀ (B B' : Oracle) (z : Word), (∀ v, sel z = some v → B v = B' v) →
    wrap B z = wrap B' z

/-- Direct context: the machines query the oracle under construction itself. -/
def directCtx : OracleCtx where
  wrap := fun B => B
  sel := fun z => some z
  sel_length := fun z v h => by
    cases h
    exact Nat.le_refl _
  wrap_congr := fun _ _ z h => h z rfl

/-- Join context: the machines query `B ⊕ U` for a fixed oracle `U`; only left-half queries
`false :: v` refer to a word `v` of the oracle under construction. -/
def joinCtx (U : Oracle) : OracleCtx where
  wrap := fun B => join B U
  sel := fun z =>
    match z with
    | false :: v => some v
    | _ => none
  sel_length := fun z v h => by
    rcases z with _ | ⟨b, z⟩
    · simp at h
    · cases b
      · simp only [Option.some.injEq] at h
        subst h
        simp
      · simp at h
  wrap_congr := fun B B' z h => by
    rcases z with _ | ⟨b, z⟩
    · rfl
    · cases b
      · exact h z rfl
      · rfl

/-- The words of the oracle under construction that a run refers to. -/
def selQueries (C : OracleCtx) (p : OracleProg) (B : Oracle) (y : Word) : List Word :=
  (runProg p (C.wrap B) y).queries.filterMap C.sel

/-- A run is unchanged when the oracle under construction is modified outside the words it
refers to. -/
theorem OracleCtx.accepts_congr (C : OracleCtx) (p : OracleProg) (B B' : Oracle) (y : Word)
    (h : ∀ v ∈ selQueries C p B y, B v = B' v) :
    accepts p (C.wrap B') y = accepts p (C.wrap B) y := by
  unfold accepts
  rw [runProg_oracle_congr p (C.wrap B) (C.wrap B') y (fun z hz => C.wrap_congr B B' z
    (fun v hv => h v (List.mem_filterMap.mpr ⟨z, hz, hv⟩)))]

/-- Every word referred to by the `e`-th verifier on its diagonalization input, with a witness
within the bound, has length at most the stage bound. -/
theorem selQueries_length_le (C : OracleCtx) (e : Nat) (B : Oracle) {w v : Word}
    (hw : w.length ≤ (machineAt e).2.eval (diagLen e))
    (hv : v ∈ selQueries C (machineAt e).1 B (pairWord (unary (diagLen e)) w)) :
    v.length ≤ (stageBound e).eval (diagLen e) := by
  obtain ⟨z, hz, hzv⟩ := List.mem_filterMap.mp hv
  have h1 := C.sel_length z v hzv
  have h2 := (runProg_bounded (machineAt e).1 (C.wrap B) _).2.2 z hz
  have h3 := runProg_steps_le_clock (machineAt e).1 (C.wrap B) (pairWord (unary (diagLen e)) w)
  have h4 := clock_pair_le_horizon (machineAt e).1 (machineAt e).2 (x := unary (diagLen e))
    (w := w) (by simpa using hw)
  simp only [unary_length] at h4
  unfold stageBound
  omega

/-- The `e`-th verifier refers to fewer than `2 ^ n_e / 4` words on its diagonalization
input. -/
theorem selQueries_card_lt (C : OracleCtx) (e : Nat) (B : Oracle) {w : Word}
    (hw : w.length ≤ (machineAt e).2.eval (diagLen e)) :
    4 * (selQueries C (machineAt e).1 B (pairWord (unary (diagLen e)) w)).length <
      2 ^ diagLen e := by
  have h1 : (selQueries C (machineAt e).1 B (pairWord (unary (diagLen e)) w)).length ≤
      (runProg (machineAt e).1 (C.wrap B) (pairWord (unary (diagLen e)) w)).queries.length :=
    List.length_filterMap_le _ _
  have h2 := (runProg_bounded (machineAt e).1 (C.wrap B)
    (pairWord (unary (diagLen e)) w)).2.1
  have h3 := runProg_steps_le_clock (machineAt e).1 (C.wrap B) (pairWord (unary (diagLen e)) w)
  have h4 := clock_pair_le_horizon (machineAt e).1 (machineAt e).2 (x := unary (diagLen e))
    (w := w) (by simpa using hw)
  simp only [unary_length] at h4
  have h5 := diagLen_pow e
  unfold stageBound at h5
  omega

/-- A stage policy is fooling for a context if, at every stage, it adds nothing when the
current verifier has no accepted witness on its diagonalization input, and otherwise adds at
least one word of the diagonalization length while avoiding every word referred to by the run
on the first accepted witness. -/
def Fooling (C : OracleCtx) (add : Nat → Oracle → Oracle) : Prop :=
  ∀ (e : Nat) (B : Oracle),
    (findWitness (machineAt e).1 (machineAt e).2 (C.wrap B) (unary (diagLen e)) = none →
      ∀ v : Word, v.length = diagLen e → add e B v = false) ∧
    (∀ w : Word,
      findWitness (machineAt e).1 (machineAt e).2 (C.wrap B) (unary (diagLen e)) = some w →
      (∃ v : Word, v.length = diagLen e ∧ add e B v = true) ∧
      ∀ v ∈ selQueries C (machineAt e).1 B (pairWord (unary (diagLen e)) w), add e B v = false)

/-- Diagonal oracle of a stage policy along the diagonalization lengths. -/
def diagOracle (add : Nat → Oracle → Oracle) : Oracle := limitOracle diagLen add

/-- **Generic stage diagonalization.** For a fooling policy, no verifier `p` with witness bound
`q` recognizes emptiness of the length-`n` slices of the diagonal oracle: at the
diagonalization length `n` of `(p, q)`, the slice is empty exactly when `p` has no accepted
witness on `1^n`. -/
theorem diag_fools (C : OracleCtx) (add : Nat → Oracle → Oracle) (hF : Fooling C add)
    (p : OracleProg) (q : PolyBound) :
    ∃ n : Nat, ¬ ((∀ v : Word, v.length = n → diagOracle add v = false) ↔
      ∃ w : Word, w.length ≤ q.eval n ∧
        accepts p (C.wrap (diagOracle add)) (pairWord (unary n) w) = true) := by
  obtain ⟨e, he⟩ := machineAt_surj p q
  have hp : (machineAt e).1 = p := by rw [he]
  have hq : (machineAt e).2 = q := by rw [he]
  refine ⟨diagLen e, fun hiff => ?_⟩
  have hprev : ∀ v : Word, v.length = diagLen e → stageOracle diagLen add e v = false :=
    fun v hv => stageOracle_eq_false diagLen_lt add (Nat.le_of_eq hv.symm)
  have hat : ∀ v : Word, v.length = diagLen e →
      diagOracle add v = add e (stageOracle diagLen add e) v :=
    fun v hv => limitOracle_at_len diagLen_lt add hv
  have hoff : ∀ v : Word, v.length ≤ (stageBound e).eval (diagLen e) → v.length ≠ diagLen e →
      diagOracle add v = stageOracle diagLen add e v := by
    intro v hv hne
    have := diagLen_gap e
    exact limitOracle_eq_prev diagLen_lt add (by omega) hne
  obtain ⟨hnone, hsome⟩ := hF e (stageOracle diagLen add e)
  rw [hp, hq] at hnone hsome
  cases hfw : findWitness p q (C.wrap (stageOracle diagLen add e)) (unary (diagLen e)) with
  | none =>
    have hempty : ∀ v : Word, v.length = diagLen e → diagOracle add v = false :=
      fun v hv => by rw [hat v hv]; exact hnone hfw v hv
    obtain ⟨w, hw, hacc⟩ := hiff.mp hempty
    have hw' : w.length ≤ (machineAt e).2.eval (diagLen e) := by rw [hq]; exact hw
    have htr := C.accepts_congr p (diagOracle add) (stageOracle diagLen add e)
      (pairWord (unary (diagLen e)) w) (fun v hv => by
        have hvl := selQueries_length_le C e (diagOracle add) hw' (by rw [hp]; exact hv)
        by_cases hn : v.length = diagLen e
        · rw [hempty v hn, hprev v hn]
        · exact hoff v hvl hn)
    have hrej := findWitness_none hfw (w := w) (by simpa using hw)
    rw [htr, hacc] at hrej
    exact Bool.noConfusion hrej
  | some w =>
    obtain ⟨⟨v₀, hv₀, hadd⟩, havoid⟩ := hsome w hfw
    obtain ⟨hw, hacc⟩ := findWitness_some hfw
    simp only [unary_length] at hw
    have hw' : w.length ≤ (machineAt e).2.eval (diagLen e) := by rw [hq]; exact hw
    have htr := C.accepts_congr p (stageOracle diagLen add e) (diagOracle add)
      (pairWord (unary (diagLen e)) w) (fun v hv => by
        have hvl := selQueries_length_le C e (stageOracle diagLen add e) hw'
          (by rw [hp]; exact hv)
        by_cases hn : v.length = diagLen e
        · rw [hat v hn, havoid v hv, hprev v hn]
        · exact (hoff v hvl hn).symm)
    have hne : ¬ ∀ v : Word, v.length = diagLen e → diagOracle add v = false := fun hall => by
      have := hall v₀ hv₀
      rw [hat v₀ hv₀, hadd] at this
      exact Bool.noConfusion this
    exact hne (hiff.mpr ⟨w, hw, by rw [htr]; exact hacc⟩)

/-! ## Section 5: The Test Language `coUnarySlice` -/

/-- Test language `coUnarySlice S := {1^n | ∀ w ∈ {0,1}^n, S w = false}`: the unary lengths at
which `S` has an empty slice. -/
def coUnarySlice (S : Lang) : Lang :=
  fun x => x.all id && (allWords x.length).all (fun w => !S w)

/-- Membership in `coUnarySlice S`. -/
theorem coUnarySlice_iff (S : Lang) (x : Word) :
    coUnarySlice S x = true ↔
      x.all id = true ∧ ∀ w : Word, w.length = x.length → S w = false := by
  unfold coUnarySlice
  rw [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  simp only [List.all_eq_true, mem_allWords, Bool.not_eq_true']

/-- On the unary word `1^n`, `coUnarySlice S` holds iff the length-`n` slice of `S` is empty. -/
theorem coUnarySlice_unary (S : Lang) (n : Nat) :
    coUnarySlice S (unary n) = true ↔ ∀ w : Word, w.length = n → S w = false := by
  rw [coUnarySlice_iff]
  simp

/-- `NP^S` verifier for the complement of `coUnarySlice S`: on `pairWord x w`, accept if `x` is
not unary, or if `w` is a member of `S` of length `|x|`. -/
def sliceVerifier : OracleProg :=
  selP (.comp (.prim .isUnary) fstP) (andP (lenEqP sndP fstP) (.comp .query sndP))
    (constP [true])

/-- Acceptance of `sliceVerifier`. -/
theorem accepts_sliceVerifier (S : Oracle) (x w : Word) :
    accepts sliceVerifier S (pairWord x w) =
      if x.all id = true then (decide (w.length = x.length) && S w) else true := by
  simp [sliceVerifier]

/-- **`coUnarySlice S ∈ Π_1^{P,S}` for every oracle `S`.** -/
theorem coUnarySlice_in_PiP1 (S : Lang) : InPiP 1 S (coUnarySlice S) := by
  refine (inSigmaP_one_iff S _).mpr (inNP_iff.mpr ⟨sliceVerifier, PolyBound.lin, fun x => ?_⟩)
  simp only [accepts_sliceVerifier, PolyBound.eval_lin, compLang, Bool.not_eq_true']
  by_cases hu : x.all id = true
  · simp only [hu, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hf
      by_contra hne
      have ht : coUnarySlice S x = true := (coUnarySlice_iff S x).mpr ⟨hu, fun w hw => by
        by_contra hS
        exact hne ⟨w, by omega, hw, by simpa using hS⟩⟩
      rw [hf] at ht
      exact Bool.noConfusion ht
    · rintro ⟨w, _, hw, hS⟩
      by_contra hne
      have ht : coUnarySlice S x = true := by simpa using hne
      have hfalse := ((coUnarySlice_iff S x).mp ht).2 w hw
      rw [hS] at hfalse
      exact Bool.noConfusion hfalse
  · have hf : coUnarySlice S x = false := by
      by_contra hne
      have ht : coUnarySlice S x = true := by simpa using hne
      exact hu ((coUnarySlice_iff S x).mp ht).1
    simp only [hu, hf, Bool.false_eq_true, ↓reduceIte, and_true, true_iff]
    exact ⟨[], by simp⟩

/-- `coUnarySlice S ∈ Σ_2^{P,S}` for every oracle `S`. -/
theorem coUnarySlice_in_Sigma2 (S : Lang) : InSigmaP 2 S (coUnarySlice S) :=
  inPiP_sub_inSigmaP_succ (coUnarySlice_in_PiP1 S)

/-! ## Section 6: The Diagonal Sparse Set `sDiag` -/

/-- Single-word stage policy for a context `C`: if the `e`-th verifier has an accepted witness
on `1^{n_e}` against the presented oracle, add the single first word of length `n_e` that the
run on the first accepted witness does not refer to; otherwise add nothing. -/
def singleAdd (C : OracleCtx) (e : Nat) (B : Oracle) : Oracle := fun v =>
  match findWitness (machineAt e).1 (machineAt e).2 (C.wrap B) (unary (diagLen e)) with
  | none => false
  | some w => decide (firstUnqueried (diagLen e)
      (selQueries C (machineAt e).1 B (pairWord (unary (diagLen e)) w)) = some v)

/-- The single-word stage policy adds at most one word per stage. -/
theorem singleAdd_unique {C : OracleCtx} {e : Nat} {B : Oracle} {v v' : Word}
    (h : singleAdd C e B v = true) (h' : singleAdd C e B v' = true) : v = v' := by
  unfold singleAdd at h h'
  cases hf : findWitness (machineAt e).1 (machineAt e).2 (C.wrap B) (unary (diagLen e)) with
  | none =>
    rw [hf] at h
    exact Bool.noConfusion h
  | some w =>
    rw [hf] at h h'
    simp only [decide_eq_true_eq] at h h'
    rw [h] at h'
    exact Option.some.inj h'

/-- The single-word stage policy is fooling for its context. -/
theorem singleAdd_fooling (C : OracleCtx) : Fooling C (singleAdd C) := by
  intro e B
  constructor
  · intro hnone v _
    unfold singleAdd
    rw [hnone]
  · intro w hw
    obtain ⟨hwl, _⟩ := findWitness_some hw
    have hcard := selQueries_card_lt C e B (w := w) (by simpa using hwl)
    obtain ⟨v₀, hv₀, hlen, hnot⟩ := firstUnqueried_spec (n := diagLen e)
      (Q := selQueries C (machineAt e).1 B (pairWord (unary (diagLen e)) w)) (by omega)
    refine ⟨⟨v₀, hlen, ?_⟩, fun v hv => ?_⟩
    · unfold singleAdd
      rw [hw]
      simp [hv₀]
    · unfold singleAdd
      rw [hw]
      simp only [hv₀, Option.some.injEq, decide_eq_false_iff_not]
      rintro rfl
      exact hnot hv

/-- Two members of a single-word diagonal oracle of the same length coincide. -/
theorem diagSingle_unique (C : OracleCtx) {v v' : Word}
    (hv : diagOracle (singleAdd C) v = true) (hv' : diagOracle (singleAdd C) v' = true)
    (hl : v.length = v'.length) : v = v' := by
  obtain ⟨e, _, he⟩ := stageOracle_length diagLen (singleAdd C) (v := v) hv
  have h1 : diagOracle (singleAdd C) v =
      singleAdd C e (stageOracle diagLen (singleAdd C) e) v :=
    limitOracle_at_len diagLen_lt (singleAdd C) he
  have h2 : diagOracle (singleAdd C) v' =
      singleAdd C e (stageOracle diagLen (singleAdd C) e) v' :=
    limitOracle_at_len diagLen_lt (singleAdd C) (by rw [← hl]; exact he)
  rw [h1] at hv
  rw [h2] at hv'
  exact singleAdd_unique hv hv'

/-- A single-word diagonal oracle has at most one word of each length. -/
theorem diagSingle_slice_le_one (C : OracleCtx) (m : Nat) :
    ((allWords m).filter (diagOracle (singleAdd C))).length ≤ 1 :=
  filter_length_le_one (allWords_nodup m) (fun a ha b hb pa pb =>
    diagSingle_unique C pa pb (by rw [mem_allWords.mp ha, mem_allWords.mp hb]))

/-- **The diagonal sparse set `S_diag`.** A computable stage construction that meets every
`NP^{S ⊕ SAT}` verifier at its own diagonalization length and adds at most one word per
length. -/
def sDiag : Oracle := diagOracle (singleAdd (joinCtx univNP))

/-- **Census at most one per length:** `|S_diag ∩ {0,1}^m| ≤ 1` for every `m`. -/
theorem sDiag_slice_le_one (m : Nat) : ((allWords m).filter sDiag).length ≤ 1 :=
  diagSingle_slice_le_one (joinCtx univNP) m

/-- A language with at most one word per length has census at most `m + 1`. -/
theorem censusLe_le_of_slices {S : Lang} (h : ∀ m, ((allWords m).filter S).length ≤ 1) :
    ∀ m : Nat, censusLe S m ≤ m + 1
  | 0 => h 0
  | m + 1 => by
    have ih := censusLe_le_of_slices h m
    have hs := h (m + 1)
    simp only [censusLe, allWordsLe, List.filter_append, List.length_append] at ih ⊢
    omega

/-- A language with at most one word per length is sparse. -/
theorem isSparse_of_slices {S : Lang} (h : ∀ m, ((allWords m).filter S).length ≤ 1) :
    IsSparse S :=
  ⟨1, 1, fun m => by
    have := censusLe_le_of_slices h m
    rw [Nat.pow_one]
    omega⟩

/-- `S_diag` is sparse. -/
theorem sDiag_isSparse : IsSparse sDiag := isSparse_of_slices sDiag_slice_le_one

/-- `S_diag ∈ EL_3`, by the sparse upper bound. -/
theorem sDiag_inEL3 : InEL 3 sDiag := ah92_sparse_subset_EL3 sDiag_isSparse

/-- **The fooling step, for any fixed oracle `U`.** For the single-word diagonal set `S` built
against `NP^{S ⊕ U}` verifiers, `coUnarySlice S ∉ NP^{S ⊕ U}`: every verifier errs on `1^n` at
its own diagonalization length `n`. -/
theorem coUnarySlice_diagSingle_not_inNP (U : Oracle) :
    ¬ InNP (join (diagOracle (singleAdd (joinCtx U))) U)
      (coUnarySlice (diagOracle (singleAdd (joinCtx U)))) := by
  intro h
  obtain ⟨p, q, hp⟩ := inNP_iff.mp h
  obtain ⟨n, hn⟩ := diag_fools (joinCtx U) (singleAdd (joinCtx U)) (singleAdd_fooling _) p q
  have h1 := hp (unary n)
  rw [coUnarySlice_unary, unary_length] at h1
  exact hn h1

/-- **Sparse diagonalization against any fixed oracle.** For every fixed oracle `U` in the role
of `SAT`, there is a set `S` with at most one word per length — hence sparse and in `EL_3` —
such that `coUnarySlice S ∈ Π_1^{P,S}` lies outside `NP^{S ⊕ U}`. The argument uses only that
`U` does not depend on `S`. -/
theorem sparse_fools_fixed_oracle (U : Oracle) :
    ∃ S : Lang, (∀ m : Nat, ((allWords m).filter S).length ≤ 1) ∧ IsSparse S ∧ InEL 3 S ∧
      InPiP 1 S (coUnarySlice S) ∧ ¬ InNP (join S U) (coUnarySlice S) :=
  ⟨diagOracle (singleAdd (joinCtx U)), diagSingle_slice_le_one (joinCtx U),
    isSparse_of_slices (diagSingle_slice_le_one (joinCtx U)),
    ah92_sparse_subset_EL3 (isSparse_of_slices (diagSingle_slice_le_one (joinCtx U))),
    coUnarySlice_in_PiP1 _, coUnarySlice_diagSingle_not_inNP U⟩

/-- **The fooling step.** `coUnarySlice S_diag ∉ NP^{S_diag ⊕ SAT}`. -/
theorem coUnarySlice_sDiag_not_inNP : ¬ InNP (join sDiag univNP) (coUnarySlice sDiag) :=
  coUnarySlice_diagSingle_not_inNP univNP

/-- `S_diag ∉ EL_2`. -/
theorem sDiag_not_inEL2 : ¬ InEL 2 sDiag := fun h =>
  coUnarySlice_sDiag_not_inNP ((inEL_two_iff sDiag).mp h _ (coUnarySlice_in_Sigma2 sDiag))

/-- **Flagship Theorem 1 (`SPARSE ⊄ EL_2`, unconditional).** There is a sparse set — in fact
with at most one word per length — that lies in `EL_3` but not in `EL_2`; the separation is
witnessed by `coUnarySlice S ∈ Π_1^{P,S} ⊆ Σ_2^{P,S}` and
`coUnarySlice S ∉ NP^{S ⊕ SAT}`. No complexity-theoretic assumption is used. -/
theorem ah92_sparse_not_subset_EL2 :
    ∃ S : Lang, (∀ m : Nat, ((allWords m).filter S).length ≤ 1) ∧ IsSparse S ∧ InEL 3 S ∧
      ¬ InEL 2 S ∧ InPiP 1 S (coUnarySlice S) ∧ InSigmaP 2 S (coUnarySlice S) ∧
      ¬ InNP (join S univNP) (coUnarySlice S) :=
  ⟨sDiag, sDiag_slice_le_one, sDiag_isSparse, sDiag_inEL3, sDiag_not_inEL2,
    coUnarySlice_in_PiP1 sDiag, coUnarySlice_in_Sigma2 sDiag, coUnarySlice_sDiag_not_inNP⟩

/-- **`EL_2 ⊊ EL_3` (unconditional).** The second level of the extended low hierarchy is
contained in the third, and the containment is strict. -/
theorem ah92_EL2_strict_subset_EL3 :
    (∀ A : Oracle, InEL 2 A → InEL 3 A) ∧ ∃ S : Lang, InEL 3 S ∧ ¬ InEL 2 S :=
  ⟨fun _ h => inEL_succ (by decide) h, sDiag, sDiag_inEL3, sDiag_not_inEL2⟩

/-- **`SPARSE ⊆ EL_3` is optimal.** Every sparse set lies in `EL_3`, yet some sparse set lies
outside `EL_2`. -/
theorem ah92_sparse_EL3_optimal :
    (∀ S : Lang, IsSparse S → InEL 3 S) ∧ ∃ S : Lang, IsSparse S ∧ ¬ InEL 2 S :=
  ⟨fun _ h => ah92_sparse_subset_EL3 h, sDiag, sDiag_isSparse, sDiag_not_inEL2⟩

/-- **`TALLY` versus `SPARSE` inside the extended low hierarchy (unconditional).** Every tally
set lies in `EL_2`, yet some sparse set does not. -/
theorem ah92_tally_vs_sparse_EL2_separation :
    (∀ T : Lang, IsTally T → InEL 2 T) ∧ ∃ S : Lang, IsSparse S ∧ ¬ InEL 2 S :=
  ⟨fun _ hT => (ah92_tally_subset_EL1_and_EL2 hT).2, sDiag, sDiag_isSparse, sDiag_not_inEL2⟩

/-- `S_diag` is not a tally set. -/
theorem sDiag_not_tally : ¬ IsTally sDiag := fun h =>
  sDiag_not_inEL2 (ah92_tally_subset_EL1_and_EL2 h).2

/-- `S_diag ∉ EL_1`. -/
theorem sDiag_not_inEL1 : ¬ InEL 1 sDiag := fun h =>
  sDiag_not_inEL2 (inEL_succ (Nat.le_refl 1) h)

/-- `S_diag ∉ P`: polynomial-time decidable sets lie in `EL_1`. -/
theorem sDiag_not_inP : ¬ InP emptyOracle sDiag := fun h => sDiag_not_inEL1 (inP_sub_EL1 h)

end PNP.AH92
