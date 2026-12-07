/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Selman94CollapseAndSeparabilityCore

/-!
# Query Asymmetry, Relativized Separations, Sharpness, and Witnesses (Selman 1994)

This module proves the decision-versus-function query-asymmetry separation, side-by-side
relativizing decision collapse, refinement sharpness theorems, and kernel-checked finite
witnesses for Alan L. Selman, *"A taxonomy of complexity classes of functions"*, *Journal of
Computer and System Sciences* **48**(2):357–381 (April 1994),
`doi:10.1016/s0022-0000(05)80009-1`.

## Main Results

1. **Output-Cardinality Counting Bound (`possibleOutputs_length_le`,
   `runAdaptive_mem_possibleOutputs`):**
   Any concrete adaptive oracle transducer `M : OracleFnProg` making at most `q` binary oracle
   queries on a fixed input `x` can produce at most `2 ^ q` distinct outputs as the oracle `A`
   ranges over all `Oracle := Word → Bool`.
2. **Flagship Theorem 3A — Function Relativization Separation
   (`selman94_pfpar_not_subset_pflog_oracle`, `selman94_pfparnp_not_subset_pflognp_rel`):**
   Via a computable Gödel enumeration of clocked `O(log n)`-query transducers and strictly
   increasing exponential stage lengths `stageLen e = 2 ^ stageExp e`, constructs an explicit
   computable oracle `sepOracle` such that `oracleSliceFn sepOracle` lies in
   `PF_{||}^{sepOracle} ⊆ PF_{||}^{NP^{sepOracle}}` yet lies outside `PF^{O[O(log n)]}` for every
   oracle `O : Oracle`, yielding both `∃ A, PF_{||}^A ⊄ PF^{A[O(log n)]}` and
   `∃ A, PF_{||}^{NP^A} ⊄ PF^{NP^A[O(log n)]}`.
3. **Flagship Theorem 3B — Side-by-Side Relativizing Decision Collapse (`rel_pparnp_eq_plognp`):**
   In the exact same concrete oracle transducer model, proves the relativizing decision-class
   equality `∀ A L, P_{||}^{NP^A} L ↔ P^{NP^A[O(log n)]} L` (tree parallelization for `←` and
   Hemachandra–Wagner census binary search for `→`), exposing the exact decision-versus-function
   relativization asymmetry.
4. **Sharpness Theorems and Kernel-Checked `decide` Witnesses:**
   - `npmvt_strictly_contains_npsvt`: unconditionally `NPSV_t ⊊ NPMV_t` via `constPairFn`, while
     `constPairFn` refines to a constant `PF_t` function (justifying `⊆_c` over `⊆`).
   - `query_cardinality_threshold_sharpness`: `k` adaptive queries suffice to output a `k`-bit
     oracle slice, whereas `k - 1` adaptive queries strictly fail (`2 ^ (k - 1) < 2 ^ k`).
   - Concrete finite `decide` witnesses on a 4-element domain (`Fin 4`) and for `k = 3`
     (`2 ^ 2 = 4 < 8 = 2 ^ 3`).
-/

set_option autoImplicit false

namespace PNP.Selman94QueryAsymmetryAndSharpnessTheorem

open PNP.Selman94MultivaluedFnClassesCore
open PNP.Selman94CollapseAndSeparabilityCore

/-! ## Section 1: Output-Cardinality Counting Bound and Pigeonhole Word Finder -/

/-- Enumerate all possible outputs of an adaptive oracle transducer `M` starting from `(x, hist)`
with remaining query budget `rem` as the binary oracle varies over all `Oracle`. -/
def possibleOutputsAux (M : OracleFnProg) (x hist : Word) : ℕ → List (Option Word)
  | 0 => [M.finish.eval (pairWord x hist)]
  | rem + 1 =>
    match M.nextQuery.eval (pairWord x hist) with
    | none => [M.finish.eval (pairWord x hist)]
    | some _ =>
      possibleOutputsAux M x (hist ++ [false]) rem ++
      possibleOutputsAux M x (hist ++ [true]) rem

/-- Complete list of possible outputs of `M.run A x q` across all oracles `A : Oracle`. -/
def possibleOutputs (M : OracleFnProg) (x : Word) (q : ℕ) : List (Option Word) :=
  possibleOutputsAux M x [] q

/-- Cardinality bound: at most `2 ^ rem` possible outputs from `rem` adaptive binary queries. -/
theorem possibleOutputsAux_length_le (M : OracleFnProg) (x hist : Word) (rem : ℕ) :
    (possibleOutputsAux M x hist rem).length ≤ 2 ^ rem := by
  induction rem generalizing hist with
  | zero => simp [possibleOutputsAux]
  | succ r ih =>
    unfold possibleOutputsAux
    cases M.nextQuery.eval (pairWord x hist) with
    | none =>
      have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      simp [hpos]
    | some _ =>
      simp only [List.length_append, Nat.pow_succ]
      have h1 := ih (hist ++ [false])
      have h2 := ih (hist ++ [true])
      omega

/-- **Output-Cardinality Counting Bound:**
any `M : OracleFnProg` making at most `q` binary oracle queries on input `x` produces at most
`2 ^ q` distinct outputs across all oracles. -/
theorem possibleOutputs_length_le (M : OracleFnProg) (x : Word) (q : ℕ) :
    (possibleOutputs M x q).length ≤ 2 ^ q :=
  possibleOutputsAux_length_le M x [] q

/-- Every actual execution `runAdaptiveAux M A x hist rem` appears in `possibleOutputsAux`. -/
theorem runAdaptiveAux_mem_possibleOutputsAux (M : OracleFnProg) (A : Oracle)
    (x hist : Word) (rem : ℕ) :
    runAdaptiveAux M A x hist rem ∈ possibleOutputsAux M x hist rem := by
  induction rem generalizing hist with
  | zero => simp [runAdaptiveAux, possibleOutputsAux]
  | succ r ih =>
    unfold runAdaptiveAux possibleOutputsAux
    cases hnq : M.nextQuery.eval (pairWord x hist) with
    | none => simp
    | some q =>
      simp only [List.mem_append]
      cases A q with
      | false => exact Or.inl (ih (hist ++ [false]))
      | true => exact Or.inr (ih (hist ++ [true]))

/-- Every actual oracle execution `M.run A x q` appears in `possibleOutputs M x q`. -/
theorem runAdaptive_mem_possibleOutputs (M : OracleFnProg) (A : Oracle) (x : Word) (q : ℕ) :
    M.run A x q ∈ possibleOutputs M x q :=
  runAdaptiveAux_mem_possibleOutputsAux M A x [] q

/-- Enumerate all `2 ^ n` binary words of exact length `n`. -/
def allWordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Exact cardinality `(allWordsOfLen n).length = 2 ^ n`. -/
@[simp] theorem allWordsOfLen_length (n : ℕ) : (allWordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allWordsOfLen, ih, Nat.pow_succ]; omega

/-- Membership characterization: `w ∈ allWordsOfLen n ↔ w.length = n`. -/
theorem mem_allWordsOfLen_iff (n : ℕ) (w : Word) : w ∈ allWordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [allWordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allWordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b t =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b with
        | false => exact Or.inl ⟨t, (ih t).mpr hlen, rfl⟩
        | true => exact Or.inr ⟨t, (ih t).mpr hlen, rfl⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

/-- `allWordsOfLen n` contains no duplicates. -/
theorem allWordsOfLen_nodup (n : ℕ) : (allWordsOfLen n).Nodup := by
  induction n with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
    unfold allWordsOfLen
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih,
      nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) ih, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩
    cases hab

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intros; exact Nat.zero_le _
  | cons a rest ih =>
    intro ys hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ b ∈ rest, b ∈ ys.erase a := fun b hb => by
      have hne : b ≠ a := fun hba => hnd.1 (hba ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (List.mem_cons_of_mem _ hb))
    have hrec := ih (ys.erase a) hnd.2 hsub'
    have herase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

/-- Computable pigeonhole selector: returns the first `n`-bit word `v` with `some v ∉ L`
(or `List.replicate n false` if none exists). -/
def findMissingWord (n : ℕ) (L : List (Option Word)) : Word :=
  ((allWordsOfLen n).find? (fun v => decide (some v ∉ L))).getD (List.replicate n false)

/-- `findMissingWord n L` always has length `n`. -/
theorem findMissingWord_length (n : ℕ) (L : List (Option Word)) :
    (findMissingWord n L).length = n := by
  unfold findMissingWord
  cases hf : (allWordsOfLen n).find? (fun v => decide (some v ∉ L)) with
  | none => simp
  | some v =>
    have hmem : v ∈ allWordsOfLen n := List.mem_of_find?_eq_some hf
    simpa using (mem_allWordsOfLen_iff n v).mp hmem

/-- Whenever `L.length < 2 ^ n`, `some (findMissingWord n L) ∉ L`. -/
theorem findMissingWord_not_mem (n : ℕ) (L : List (Option Word)) (hL : L.length < 2 ^ n) :
    some (findMissingWord n L) ∉ L := by
  unfold findMissingWord
  cases hf : (allWordsOfLen n).find? (fun v => decide (some v ∉ L)) with
  | some v =>
    have hpred := List.find?_some hf
    simpa using hpred
  | none =>
    exfalso
    have hall : ∀ v ∈ allWordsOfLen n, some v ∈ L := fun v hv => by
      have hfalse := List.find?_eq_none.mp hf v hv
      simpa using hfalse
    have hmap_nd : ((allWordsOfLen n).map some).Nodup :=
      nodup_map_of_inj (fun _ _ h => Option.some.inj h) (allWordsOfLen_nodup n)
    have hmap_sub : ∀ x ∈ (allWordsOfLen n).map some, x ∈ L := by
      intro x hx; rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact hall v hv
    have hle := nodup_subset_length_le ((allWordsOfLen n).map some) L hmap_nd hmap_sub
    simp at hle; omega

/-! ## Section 2: Computable Gödel Enumeration and Relativized Function Separation -/

/-- Raw fuel-bounded output-tree enumeration directly over concrete `DetFnProg` ASTs. -/
def rawPossibleOutputsAux (nq fin : DetFnProg) (fuel : ℕ) (x hist : Word) :
    ℕ → List (Option Word)
  | 0 => [(execDet fin (pairWord x hist) fuel).bind Prod.fst]
  | rem + 1 =>
    match (execDet nq (pairWord x hist) fuel).bind Prod.fst with
    | none => [(execDet fin (pairWord x hist) fuel).bind Prod.fst]
    | some _ =>
      rawPossibleOutputsAux nq fin fuel x (hist ++ [false]) rem ++
      rawPossibleOutputsAux nq fin fuel x (hist ++ [true]) rem

/-- Cardinality bound on raw output trees: `(rawPossibleOutputsAux ... rem).length ≤ 2 ^ rem`. -/
theorem rawPossibleOutputsAux_length_le (nq fin : DetFnProg) (fuel : ℕ) (x hist : Word) (rem : ℕ) :
    (rawPossibleOutputsAux nq fin fuel x hist rem).length ≤ 2 ^ rem := by
  induction rem generalizing hist with
  | zero => simp [rawPossibleOutputsAux]
  | succ r ih =>
    unfold rawPossibleOutputsAux
    cases (execDet nq (pairWord x hist) fuel).bind Prod.fst with
    | none => have hpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega); simp [hpos]
    | some _ =>
      simp only [List.length_append, Nat.pow_succ]
      have h1 := ih (hist ++ [false]); have h2 := ih (hist ++ [true]); omega

/-- Agreement between raw fueled execution and `possibleOutputsAux` once fuel suffices. -/
theorem rawPossibleOutputsAux_eq_possibleOutputsAux (M : OracleFnProg) (fuel : ℕ)
    (x : Word) (q : ℕ) (hfNq : ∀ h : Word, h.length ≤ q →
      polyBound M.nextQuery.c M.nextQuery.d (pairWord x h).length ≤ fuel)
    (hfFin : ∀ h : Word, h.length ≤ q →
      polyBound M.finish.c M.finish.d (pairWord x h).length ≤ fuel) :
    ∀ (rem : ℕ) (hist : Word), hist.length + rem ≤ q →
      rawPossibleOutputsAux M.nextQuery.prog M.finish.prog fuel x hist rem =
        possibleOutputsAux M x hist rem := by
  intro rem
  induction rem with
  | zero =>
    intro hist hle
    obtain ⟨s, _, hex⟩ := M.finish.exec_of_le (pairWord x hist) fuel (hfFin hist (by omega))
    simp [rawPossibleOutputsAux, possibleOutputsAux, hex]
  | succ r ih =>
    intro hist hle
    obtain ⟨s₁, _, hexNq⟩ := M.nextQuery.exec_of_le (pairWord x hist) fuel (hfNq hist (by omega))
    obtain ⟨s₂, _, hexFin⟩ := M.finish.exec_of_le (pairWord x hist) fuel (hfFin hist (by omega))
    unfold rawPossibleOutputsAux possibleOutputsAux
    rw [hexNq, hexFin]
    simp only [Option.bind_some]
    cases M.nextQuery.eval (pairWord x hist) with
    | none => rfl
    | some _ =>
      rw [ih (hist ++ [false]) (by simp; omega), ih (hist ++ [true]) (by simp; omega)]

/-- Computable pairing `ℕ × ℕ → ℕ` via `2 ^ a * (2 * b + 1) - 1`. -/
def pairNat (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1) - 1

/-- Computable unpairing auxiliary factoring out powers of `2`. -/
def unpairAux : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m / 2)
  | fuel + 1, m =>
    if m % 2 = 0 then
      let p := unpairAux fuel (m / 2)
      (p.1 + 1, p.2)
    else (0, m / 2)

/-- Computable inverse `ℕ → ℕ × ℕ` of `pairNat`. -/
def unpairNat (n : ℕ) : ℕ × ℕ := unpairAux (n + 1) (n + 1)

private theorem unpairAux_two_pow_mul (a b : ℕ) :
    ∀ fuel : ℕ, a ≤ fuel → unpairAux fuel (2 ^ a * (2 * b + 1)) = (a, b) := by
  induction a with
  | zero =>
    intro fuel _
    cases fuel with
    | zero => simp [unpairAux]; omega
    | succ f => simp [unpairAux]; omega
  | succ a ih =>
    intro fuel hle
    cases fuel with
    | zero => omega
    | succ f =>
      have hmul : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
        rw [Nat.pow_succ]; ring
      have hev : 2 ^ (a + 1) * (2 * b + 1) % 2 = 0 := by rw [hmul]; omega
      have hdiv : 2 ^ (a + 1) * (2 * b + 1) / 2 = 2 ^ a * (2 * b + 1) := by rw [hmul]; omega
      simp only [unpairAux, hev, ↓reduceIte, hdiv, ih f (by omega)]

/-- Exact left-inverse law `unpairNat (pairNat a b) = (a, b)`. -/
@[simp] theorem unpairNat_pairNat (a b : ℕ) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat pairNat
  have hpos : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
  have hsucc : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [hsucc]
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hle : a ≤ 2 ^ a * (2 * b + 1) := by nlinarith
  exact unpairAux_two_pow_mul a b _ hle

private theorem unpairAux_le : ∀ (fuel m : ℕ), 0 < m →
    (unpairAux fuel m).1 ≤ m - 1 ∧ (unpairAux fuel m).2 ≤ m - 1 := by
  intro fuel
  induction fuel with
  | zero => intro m hm; simp [unpairAux]; omega
  | succ f ih =>
    intro m hm
    unfold unpairAux
    split_ifs with hev
    · have hm2 : 0 < m / 2 := by omega
      have ⟨h1, h2⟩ := ih (m / 2) hm2
      dsimp only; omega
    · dsimp only; omega

/-- Both components of `unpairNat n` are bounded by `n`. -/
theorem unpairNat_le (n : ℕ) : (unpairNat n).1 ≤ n ∧ (unpairNat n).2 ≤ n := by
  unfold unpairNat
  have ⟨h1, h2⟩ := unpairAux_le (n + 1) (n + 1) (Nat.succ_pos n)
  omega

/-- Bijective natural-number coding of binary words. -/
def encodeWordNat : Word → ℕ
  | [] => 0
  | false :: t => 2 * encodeWordNat t + 1
  | true :: t => 2 * encodeWordNat t + 2

/-- Computable decoder inverting `encodeWordNat`. -/
def decodeWordNat : ℕ → Word
  | 0 => []
  | n + 1 =>
    if n % 2 = 0 then false :: decodeWordNat (n / 2)
    else true :: decodeWordNat (n / 2)
termination_by n => n

/-- Exact left-inverse law `decodeWordNat (encodeWordNat w) = w`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) : decodeWordNat (encodeWordNat w) = w := by
  induction w with
  | nil => simp [encodeWordNat, decodeWordNat]
  | cons b t ih =>
    cases b with
    | false =>
      simp only [encodeWordNat]
      rw [decodeWordNat]
      have h0 : 2 * encodeWordNat t % 2 = 0 := by omega
      have h1 : 2 * encodeWordNat t / 2 = encodeWordNat t := by omega
      simp [h0, h1, ih]
    | true =>
      simp only [encodeWordNat]
      rw [show 2 * encodeWordNat t + 2 = (2 * encodeWordNat t + 1) + 1 by omega, decodeWordNat]
      have h1 : (2 * encodeWordNat t + 1) / 2 = encodeWordNat t := by omega
      simp [h1, ih]

/-- Gödel encoding of concrete `DetFnProg` ASTs into `ℕ`. -/
def encodeDetProg : DetFnProg → ℕ
  | .id => 0
  | .undef => 1
  | .const w => 16 * encodeWordNat w + 2
  | .cons b p => 16 * (2 * encodeDetProg p + if b then 1 else 0) + 3
  | .head p => 16 * encodeDetProg p + 4
  | .tail p => 16 * encodeDetProg p + 5
  | .fst p => 16 * encodeDetProg p + 6
  | .snd p => 16 * encodeDetProg p + 7
  | .append p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 8
  | .pair p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 9
  | .eq p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 10
  | .isPrefix p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 11
  | .comp p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 12
  | .tryElse p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 13
  | .foldBits p q => 16 * pairNat (encodeDetProg p) (encodeDetProg q) + 14
  | .cond c t e => 16 * pairNat (encodeDetProg c) (pairNat (encodeDetProg t) (encodeDetProg e)) + 15

/-- Computable Gödel decoder `ℕ → DetFnProg` inverting `encodeDetProg`. -/
def decodeDetProg (n : ℕ) : DetFnProg :=
  let tag := n % 16
  let k := n / 16
  if h0 : n = 0 then .id
  else if tag = 0 then .id
  else if tag = 1 then .undef
  else if tag = 2 then .const (decodeWordNat k)
  else if tag = 3 then .cons (k % 2 = 1) (decodeDetProg (k / 2))
  else if tag = 4 then .head (decodeDetProg k)
  else if tag = 5 then .tail (decodeDetProg k)
  else if tag = 6 then .fst (decodeDetProg k)
  else if tag = 7 then .snd (decodeDetProg k)
  else if tag = 8 then
    let p := unpairNat k
    .append (decodeDetProg p.1) (decodeDetProg p.2)
  else if tag = 9 then
    let p := unpairNat k
    .pair (decodeDetProg p.1) (decodeDetProg p.2)
  else if tag = 10 then
    let p := unpairNat k
    .eq (decodeDetProg p.1) (decodeDetProg p.2)
  else if tag = 11 then
    let p := unpairNat k
    .isPrefix (decodeDetProg p.1) (decodeDetProg p.2)
  else if tag = 12 then
    let p := unpairNat k
    .comp (decodeDetProg p.1) (decodeDetProg p.2)
  else if tag = 13 then
    let p := unpairNat k
    .tryElse (decodeDetProg p.1) (decodeDetProg p.2)
  else if tag = 14 then
    let p := unpairNat k
    .foldBits (decodeDetProg p.1) (decodeDetProg p.2)
  else
    let p := unpairNat k
    let q := unpairNat p.2
    .cond (decodeDetProg p.1) (decodeDetProg q.1) (decodeDetProg q.2)
termination_by n
decreasing_by
  all_goals
    have hk : n / 16 < n := by omega
    try exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hk
    try exact Nat.lt_of_le_of_lt (unpairNat_le _).1 hk
    try exact Nat.lt_of_le_of_lt (unpairNat_le _).2 hk
    try exact Nat.lt_of_le_of_lt (le_trans (unpairNat_le _).1 (unpairNat_le _).2) hk
    try exact Nat.lt_of_le_of_lt (le_trans (unpairNat_le _).2 (unpairNat_le _).2) hk
    try exact hk

/-- Exact left-inverse law `decodeDetProg (encodeDetProg p) = p`. -/
@[simp] theorem decodeDetProg_encodeDetProg (p : DetFnProg) :
    decodeDetProg (encodeDetProg p) = p := by
  induction p with
  | id => unfold encodeDetProg; rw [decodeDetProg]; simp
  | undef => unfold encodeDetProg; rw [decodeDetProg]; simp
  | const w =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * encodeWordNat w + 2) % 16 = 2 := by omega
    have hd : (16 * encodeWordNat w + 2) / 16 = encodeWordNat w := by omega
    simp [hm, hd]
  | cons b p ih =>
    unfold encodeDetProg; rw [decodeDetProg]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hm : (16 * (2 * encodeDetProg p) + 3) % 16 = 3 := by omega
      have hd : (16 * (2 * encodeDetProg p) + 3) / 16 = 2 * encodeDetProg p := by omega
      have hm2 : (2 * encodeDetProg p) % 2 = 0 := by omega
      have hd2 : (2 * encodeDetProg p) / 2 = encodeDetProg p := by omega
      simp [hm, hd, hm2, hd2, ih]
    | true =>
      simp only [↓reduceIte]
      have hm : (16 * (2 * encodeDetProg p + 1) + 3) % 16 = 3 := by omega
      have hd : (16 * (2 * encodeDetProg p + 1) + 3) / 16 = 2 * encodeDetProg p + 1 := by omega
      have hm2 : (2 * encodeDetProg p + 1) % 2 = 1 := by omega
      have hd2 : (2 * encodeDetProg p + 1) / 2 = encodeDetProg p := by omega
      simp [hm, hd, hm2, hd2, ih]
  | head p ih =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * encodeDetProg p + 4) % 16 = 4 := by omega
    have hd : (16 * encodeDetProg p + 4) / 16 = encodeDetProg p := by omega
    simp [hm, hd, ih]
  | tail p ih =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * encodeDetProg p + 5) % 16 = 5 := by omega
    have hd : (16 * encodeDetProg p + 5) / 16 = encodeDetProg p := by omega
    simp [hm, hd, ih]
  | fst p ih =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * encodeDetProg p + 6) % 16 = 6 := by omega
    have hd : (16 * encodeDetProg p + 6) / 16 = encodeDetProg p := by omega
    simp [hm, hd, ih]
  | snd p ih =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * encodeDetProg p + 7) % 16 = 7 := by omega
    have hd : (16 * encodeDetProg p + 7) / 16 = encodeDetProg p := by omega
    simp [hm, hd, ih]
  | append p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 8) % 16 = 8 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 8) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | pair p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 9) % 16 = 9 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 9) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | eq p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 10) % 16 = 10 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 10) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | isPrefix p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 11) % 16 = 11 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 11) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | comp p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 12) % 16 = 12 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 12) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | tryElse p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 13) % 16 = 13 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 13) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | foldBits p q ihp ihq =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 14) % 16 = 14 := by omega
    have hd : (16 * pairNat (encodeDetProg p) (encodeDetProg q) + 14) / 16 =
        pairNat (encodeDetProg p) (encodeDetProg q) := by omega
    simp [hm, hd, ihp, ihq]
  | cond c t e ihc iht ihe =>
    unfold encodeDetProg; rw [decodeDetProg]
    have hm : (16 * pairNat (encodeDetProg c) (pairNat (encodeDetProg t) (encodeDetProg e)) + 15) % 16 = 15 := by omega
    have hd : (16 * pairNat (encodeDetProg c) (pairNat (encodeDetProg t) (encodeDetProg e)) + 15) / 16 =
        pairNat (encodeDetProg c) (pairNat (encodeDetProg t) (encodeDetProg e)) := by omega
    simp [hm, hd, ihc, iht, ihe]

/-- Computable Gödel enumeration of clocked `O(log n)`-query oracle transducer specifications
`(nextQueryProg, finishProg, cLog, cClock, dClock)`. -/
def decodeMachine (e : ℕ) : DetFnProg × DetFnProg × ℕ × ℕ × ℕ :=
  let p1 := unpairNat e
  let p2 := unpairNat p1.2
  let p3 := unpairNat p2.2
  let p4 := unpairNat p3.2
  (decodeDetProg p1.1, decodeDetProg p2.1, p3.1, p4.1, p4.2)

/-- Surjectivity of `decodeMachine`. -/
theorem exists_decodeMachine_eq (nq fin : DetFnProg) (c cM dM : ℕ) :
    ∃ e : ℕ, decodeMachine e = (nq, fin, c, cM, dM) :=
  ⟨pairNat (encodeDetProg nq) (pairNat (encodeDetProg fin) (pairNat c (pairNat cM dM))), by
    simp [decodeMachine]⟩

/-- Strictly increasing exponent sequence `stageExp e ≥ max 4 (2 * c_e + 4)`. -/
def stageExp : ℕ → ℕ
  | 0 => max 4 (2 * (decodeMachine 0).2.2.1 + 4)
  | e + 1 => max (stageExp e + 1) (2 * (decodeMachine (e + 1)).2.2.1 + 4)

/-- Stage input length `stageLen e = 2 ^ stageExp e`. -/
def stageLen (e : ℕ) : ℕ := 2 ^ stageExp e

/-- `stageExp e` is at least `max 4 (2 * c_e + 4)`. -/
theorem stageExp_ge (e : ℕ) :
    4 ≤ stageExp e ∧ 2 * (decodeMachine e).2.2.1 + 4 ≤ stageExp e := by
  cases e with
  | zero => simp [stageExp]
  | succ e =>
    simp only [stageExp]
    exact ⟨le_trans (by omega) (le_max_right _ _), le_max_right _ _⟩

/-- `stageExp` is strictly increasing. -/
theorem stageExp_strictMono {e₁ e₂ : ℕ} (h : e₁ < e₂) : stageExp e₁ < stageExp e₂ := by
  induction h with
  | refl => simp only [stageExp]; omega
  | @step m _ ih =>
    have hstep : stageExp m < stageExp (m + 1) := by simp only [stageExp]; omega
    exact lt_trans ih hstep

/-- `stageLen` is strictly increasing and hence injective. -/
theorem stageLen_strictMono {e₁ e₂ : ℕ} (h : e₁ < e₂) : stageLen e₁ < stageLen e₂ :=
  Nat.pow_lt_pow_right (by omega) (stageExp_strictMono h)

/-- Injectivity of `stageLen`. -/
theorem stageLen_inj {e₁ e₂ : ℕ} (h : stageLen e₁ = stageLen e₂) : e₁ = e₂ := by
  rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
  · exact absurd h (ne_of_lt (stageLen_strictMono hlt))
  · exact heq
  · exact absurd h (ne_of_gt (stageLen_strictMono hgt))

/-- Every stage satisfies `e ≤ stageLen e`. -/
theorem le_stageLen (e : ℕ) : e ≤ stageLen e := by
  have he : e ≤ stageExp e := by
    induction e with
    | zero => exact Nat.zero_le _
    | succ e ih => simp only [stageExp]; omega
  exact le_trans he (le_of_lt Nat.lt_two_pow_self)

/-- Key diagonalization budget inequality: at stage `e`, the `O(log n)` query budget is strictly
smaller than `stageLen e`, so `2 ^ q_e < 2 ^ stageLen e`. -/
theorem stageLen_log_budget_lt (e : ℕ) :
    let c := (decodeMachine e).2.2.1
    c * Nat.clog 2 (stageLen e + 2) + c < stageLen e := by
  dsimp only
  set c := (decodeMachine e).2.2.1
  set r := stageExp e
  have ⟨hr4, hrc⟩ := stageExp_ge e
  have h2le : 2 ≤ 2 ^ r := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ r by omega)
    simpa using this
  have hclog : Nat.clog 2 (2 ^ r + 2) ≤ r + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega), Nat.pow_succ]
    omega
  have hsq : r ^ 2 ≤ 2 ^ r := sq_le_pow2 hr4
  have hmul : c * Nat.clog 2 (2 ^ r + 2) ≤ c * (r + 1) := Nat.mul_le_mul_left c hclog
  have hlt : c * (r + 1) + c < r ^ 2 := by nlinarith
  change c * Nat.clog 2 (2 ^ r + 2) + c < 2 ^ r
  omega

/-- Computable diagonalizing word `diagWord e` of length `stageLen e` omitted by machine `e`. -/
def diagWord (e : ℕ) : Word :=
  let m := decodeMachine e
  let n := stageLen e
  let q := m.2.2.1 * Nat.clog 2 (n + 2) + m.2.2.1
  let fuel := polyBound m.2.2.2.1 m.2.2.2.2 (3 * n + 2)
  findMissingWord n (rawPossibleOutputsAux m.1 m.2.1 fuel (unaryOfNat n) [] q)

/-- Exact length of `diagWord e`. -/
theorem diagWord_length (e : ℕ) : (diagWord e).length = stageLen e := by
  unfold diagWord; exact findMissingWord_length _ _

/-- `some (diagWord e)` is omitted from the raw output tree of machine `e` on `unaryOfNat (stageLen e)`. -/
theorem diagWord_not_mem (e : ℕ) :
    some (diagWord e) ∉
      rawPossibleOutputsAux (decodeMachine e).1 (decodeMachine e).2.1
        (polyBound (decodeMachine e).2.2.2.1 (decodeMachine e).2.2.2.2 (3 * stageLen e + 2))
        (unaryOfNat (stageLen e)) []
        ((decodeMachine e).2.2.1 * Nat.clog 2 (stageLen e + 2) + (decodeMachine e).2.2.1) := by
  have hltq := stageLen_log_budget_lt e
  have hpow : 2 ^ ((decodeMachine e).2.2.1 * Nat.clog 2 (stageLen e + 2) + (decodeMachine e).2.2.1) <
      2 ^ stageLen e := Nat.pow_lt_pow_right (by omega) hltq
  have hlen := rawPossibleOutputsAux_length_le (decodeMachine e).1 (decodeMachine e).2.1
    (polyBound (decodeMachine e).2.2.2.1 (decodeMachine e).2.2.2.2 (3 * stageLen e + 2))
    (unaryOfNat (stageLen e)) []
    ((decodeMachine e).2.2.1 * Nat.clog 2 (stageLen e + 2) + (decodeMachine e).2.2.1)
  exact findMissingWord_not_mem (stageLen e) _ (lt_of_le_of_lt hlen hpow)

/-- Computable bounded search recovering `e` from `n = stageLen e`. -/
def findStageIdx (n : ℕ) : Option ℕ :=
  (List.range (n + 1)).find? (fun e => decide (stageLen e = n))

/-- `findStageIdx (stageLen e) = some e`. -/
theorem findStageIdx_stageLen (e : ℕ) : findStageIdx (stageLen e) = some e := by
  unfold findStageIdx
  cases hf : (List.range (stageLen e + 1)).find? (fun k => decide (stageLen k = stageLen e)) with
  | none =>
    exfalso
    have hmem : e ∈ List.range (stageLen e + 1) := List.mem_range.mpr (by have := le_stageLen e; omega)
    have hfalse := List.find?_eq_none.mp hf e hmem
    simp at hfalse
  | some k =>
    have hk : stageLen k = stageLen e := by simpa using List.find?_some hf
    rw [stageLen_inj hk]

/-- Explicit computable separating oracle `sepOracle` encoding `diagWord e` at slice `stageLen e`. -/
def sepOracle : Oracle := fun w =>
  let n := (fstWord w).length
  let i := (sndWord w).length
  match findStageIdx n with
  | none => false
  | some e => (diagWord e)[i]?.getD false

/-- On canonical query `pairWord (unaryOfNat (stageLen e)) (unaryOfNat i)` with `i < stageLen e`,
`sepOracle` returns the `i`-th bit of `diagWord e`. -/
theorem sepOracle_at_stage (e i : ℕ) (hi : i < stageLen e) :
    sepOracle (pairWord (unaryOfNat (stageLen e)) (unaryOfNat i)) =
      (diagWord e)[i]'(by rw [diagWord_length]; exact hi) := by
  unfold sepOracle
  simp only [fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, findStageIdx_stageLen]
  have hi' : i < (diagWord e).length := by rw [diagWord_length]; exact hi
  simp [List.getElem?_eq_getElem hi']

/-- Parallel-query oracle slice function: on input `x` of length `n`, outputs the `n`-bit vector
`[A (pairWord 1^n 1^0), ..., A (pairWord 1^n 1^(n-1))]`. -/
def oracleSliceFn (A : Oracle) : MVFn :=
  fun x y => y = (List.range x.length).map (fun i => A (pairWord (unaryOfNat x.length) (unaryOfNat i)))

private def sliceQGenStepFn (x st : Word) : Word :=
  let idx := fstWord st
  let acc := sndWord st
  pairWord (true :: idx) (acc ++ encodeWordList [pairWord (unaryOfNat x.length) idx])

private theorem foldBitsEval_sliceQGen (x : Word) :
    ∀ (iter : Word) (j : ℕ) (acc : Word),
      foldBitsEval (fun u => some (sliceQGenStepFn x (fstWord (sndWord u)))) iter x
        (pairWord (unaryOfNat j) acc) =
        some (pairWord (unaryOfNat (j + iter.length))
          (acc ++ encodeWordList ((List.range iter.length).map
            (fun t => pairWord (unaryOfNat x.length) (unaryOfNat (j + t)))))) := by
  intro iter
  induction iter with
  | nil => intro j acc; simp [foldBitsEval, encodeWordList]
  | cons _ rest ih =>
    intro j acc
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord, List.length_cons]
    have hst : sliceQGenStepFn x (pairWord (unaryOfNat j) acc) =
        pairWord (unaryOfNat (j + 1)) (acc ++ encodeWordList [pairWord (unaryOfNat x.length) (unaryOfNat j)]) := by
      simp [sliceQGenStepFn, unaryOfNat, List.replicate_succ]
    rw [hst, ih (j + 1) (acc ++ encodeWordList [pairWord (unaryOfNat x.length) (unaryOfNat j)])]
    simp only [Option.some.injEq]
    congr 1
    · congr 1; omega
    · rw [List.append_assoc, ← encodeWordList_append, List.range_succ_eq_map]
      simp only [List.singleton_append, List.map_cons, List.map_map, Nat.add_zero, Function.comp_def]
      congr 1; congr 1; congr 1
      apply List.map_congr_left; intro t _
      congr 1; congr 1; omega

/-- For EVERY oracle `A : Oracle`, `oracleSliceFn A` lies in `PF_{||}^A`. -/
theorem oracleSliceFn_inPFParOracle (A : Oracle) : InPFParOracle A (oracleSliceFn A) := by
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let xP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
  let idxP : PolyDetProg := PolyDetProg.fst stP
  let accP : PolyDetProg := PolyDetProg.snd stP
  let qItem : PolyDetProg := PolyDetProg.pair (PolyDetProg.comp PolyDetProg.lenUnary xP) idxP
  let step : PolyDetProg :=
    (PolyDetProg.pair (PolyDetProg.cons true idxP)
      (PolyDetProg.append accP (PolyDetProg.cons true (PolyDetProg.pair qItem (.const []))))).ofEq
      (fun u => some (sliceQGenStepFn (sndWord (sndWord u)) (fstWord (sndWord u))))
      (fun u => by
        simp only [PolyDetProg.pair_eval, PolyDetProg.cons_eval, PolyDetProg.append_eval,
          PolyDetProg.const_eval, qItem, idxP, accP, stP, xP, PolyDetProg.comp_eval,
          PolyDetProg.lenUnary_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
          Option.map_some, Option.bind_some, sliceQGenStepFn, encodeWordList])
  let loop : PolyDetProg :=
    PolyDetProg.guardedFoldBits (.const (pairWord [] [])) step 16 2 (fun ctx _ h => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at h; subst h
      simp only [pairWord_length, List.length_nil, polyBound]; nlinarith)
  let qgen : PolyDetProg := PolyDetProg.snd (PolyDetProg.comp loop (PolyDetProg.pair .id .id))
  refine ⟨⟨qgen, PolyDetProg.snd .id⟩, fun x y => ?_⟩
  have hfoldEq : ∀ it st0,
      foldBitsEval step.eval it x st0 =
      foldBitsEval (fun u => some (sliceQGenStepFn x (fstWord (sndWord u)))) it x st0 := by
    intro it; induction it with
    | nil => intros; rfl
    | cons b _ ih =>
      intro st0
      have hst : step.eval (pairWord [b] (pairWord st0 x)) = some (sliceQGenStepFn x st0) := by
        change some (sliceQGenStepFn (sndWord (sndWord (pairWord [b] (pairWord st0 x))))
          (fstWord (sndWord (pairWord [b] (pairWord st0 x))))) = _
        simp
      simp only [foldBitsEval, hst, fstWord_pairWord, sndWord_pairWord]
      exact ih _
  have hstay : ∀ pref suf a, x = pref ++ suf →
      foldBitsEval step.eval pref x (pairWord [] []) = some a →
      a.length ≤ polyBound 16 2 x.length := by
    intro pref suf a hsp hfe
    rw [hfoldEq] at hfe
    have hfe' : foldBitsEval (fun u => some (sliceQGenStepFn x (fstWord (sndWord u)))) pref x
        (pairWord (unaryOfNat 0) []) = some a := hfe
    rw [foldBitsEval_sliceQGen] at hfe'; cases hfe'
    have hplen : pref.length ≤ x.length := by rw [hsp]; simp
    have henc := encodeWordList_length_le
      ((List.range pref.length).map (fun t => pairWord (unaryOfNat x.length) (unaryOfNat (0 + t))))
      (3 * x.length + 2) (fun w hw => by
        rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
        have htlt : t < pref.length := List.mem_range.mp ht
        simp only [pairWord_length, unaryOfNat_length]; omega)
    simp only [List.length_map, List.length_range, Nat.zero_add] at henc
    have hmul : pref.length * (2 * (3 * x.length + 2) + 3) ≤ x.length * (2 * (3 * x.length + 2) + 3) :=
      Nat.mul_le_mul_right _ hplen
    have hsq : 16 * (x.length + 1) ^ 2 + 16 = 16 * (x.length * x.length) + 32 * x.length + 32 := by ring
    have hmul2 : x.length * (2 * (3 * x.length + 2) + 3) = 6 * (x.length * x.length) + 7 * x.length := by ring
    simp only [pairWord_length, unaryOfNat_length, List.nil_append, Nat.zero_add, polyBound]
    omega
  have hqgen : qgen.eval x = some (encodeWordList
      ((List.range x.length).map (fun i => pairWord (unaryOfNat x.length) (unaryOfNat i)))) := by
    simp only [qgen, PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
      PolyDetProg.id_eval, Option.bind_some]
    rw [PolyDetProg.guardedFoldBits_eq _ step 16 2 _ x x (pairWord [] []) rfl hstay, hfoldEq]
    change Option.map sndWord (foldBitsEval (fun u => some (sliceQGenStepFn x (fstWord (sndWord u)))) x x
      (pairWord (unaryOfNat 0) [])) = _
    rw [foldBitsEval_sliceQGen]
    simp
  unfold ParOracleFnProg.run oracleSliceFn
  rw [hqgen]
  simp only [decodeWordList_encodeWordList, PolyDetProg.snd_eval, PolyDetProg.id_eval,
    Option.map_some, sndWord_pairWord, List.map_map, Option.some.injEq, Function.comp_def, eq_comm]

/-- **Core Counting Diagonalization Theorem:**
for EVERY oracle `O : Oracle` whatsoever, `oracleSliceFn sepOracle` does NOT lie in
`PF^{O[O(log n)]}`. -/
theorem oracleSliceFn_sepOracle_not_inPFLogOracle (O : Oracle) :
    ¬ InPFLogOracle O (oracleSliceFn sepOracle) := by
  rintro ⟨M, c, hM⟩
  let cM := max M.nextQuery.c M.finish.c
  let dM := max M.nextQuery.d M.finish.d
  obtain ⟨e, he⟩ := exists_decodeMachine_eq M.nextQuery.prog M.finish.prog c cM dM
  let n := stageLen e
  let x := unaryOfNat n
  let q := c * Nat.clog 2 (n + 2) + c
  let fuel := polyBound cM dM (3 * n + 2)
  have hslice : oracleSliceFn sepOracle x (diagWord e) := by
    unfold oracleSliceFn
    apply List.ext_getElem
    · simp [diagWord_length, x, n]
    · intro i hi1 hi2
      have hi : i < n := by simpa [diagWord_length, n] using hi1
      simp only [x, unaryOfNat_length, List.getElem_map, List.getElem_range]
      exact (sepOracle_at_stage e i hi).symm
  have hrun : M.run O x q = some (diagWord e) := by
    have := (hM x (diagWord e)).mp hslice
    simpa [x, q] using this
  have hmem : some (diagWord e) ∈ possibleOutputs M x q := by
    rw [← hrun]; exact runAdaptive_mem_possibleOutputs M O x q
  have hltq : q < n := by
    have := stageLen_log_budget_lt e
    simpa [he, n, q] using this
  have hraw : rawPossibleOutputsAux M.nextQuery.prog M.finish.prog fuel x [] q =
      possibleOutputs M x q := by
    apply rawPossibleOutputsAux_eq_possibleOutputsAux M fuel x q
    · intro h hh
      have hlen : (pairWord x h).length ≤ 3 * n + 2 := by simp [pairWord_length, x]; omega
      exact le_trans (polyBound_mono_n _ _ hlen)
        (polyBound_mono (le_max_left _ _) (le_max_left _ _) le_rfl)
    · intro h hh
      have hlen : (pairWord x h).length ≤ 3 * n + 2 := by simp [pairWord_length, x]; omega
      exact le_trans (polyBound_mono_n _ _ hlen)
        (polyBound_mono (le_max_right _ _) (le_max_right _ _) le_rfl)
    · simp
  have hnot : some (diagWord e) ∉ rawPossibleOutputsAux M.nextQuery.prog M.finish.prog fuel x [] q := by
    have := diagWord_not_mem e
    simpa [he, n, q, fuel, x] using this
  rw [hraw] at hnot
  exact hnot hmem

/-- Relativized parallel `NP^A`-oracle function class `PF_{||}^{NP^A}`. -/
def InPFParNP_rel (A : Oracle) (f : MVFn) : Prop :=
  ∃ (B : Oracle) (K : Lang), InNPOracle A K ∧ IsOracleFor B K ∧ InPFParOracle B f

/-- Relativized `O(log n)`-adaptive `NP^A`-oracle function class `PF^{NP^A[O(log n)]}`. -/
def InPFLogNP_rel (A : Oracle) (f : MVFn) : Prop :=
  ∃ (B : Oracle) (K : Lang), InNPOracle A K ∧ IsOracleFor B K ∧ InPFLogOracle B f

/-- Every oracle `A` decides a language in `NP^A`. -/
theorem oracle_lang_inNPOracle (A : Oracle) : InNPOracle A (fun x => A x = true) := by
  let nextQ : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.eq (PolyDetProg.snd .id) (.const []))
      (PolyDetProg.fst (PolyDetProg.fst .id)) .undef
  let finP : PolyDetProg :=
    PolyDetProg.cond (PolyDetProg.snd .id) (.const [true]) (.const [false])
  refine ⟨⟨nextQ, finP⟩, 1, 0, 0, 0, fun x => ?_⟩
  have hrun : ∀ w : Word, (OracleFnProg.mk nextQ finP).run A (pairWord x w)
      (polyBound 1 0 (pairWord x w).length) = some [A x] := fun w => by
    have h1 : polyBound 1 0 (pairWord x w).length = 2 := by unfold polyBound; simp
    rw [h1]; unfold OracleFnProg.run runAdaptiveAux
    simp only [nextQ, finP, PolyDetProg.cond_eval, PolyDetProg.eq_eval, PolyDetProg.fst_eval,
      PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some,
      fstWord_pairWord, sndWord_pairWord, decide_true, List.nil_append]
    cases A x <;> simp [runAdaptiveAux]
  constructor
  · intro hAx; exact ⟨[], by simp [polyBound], by rw [hrun, hAx]⟩
  · rintro ⟨w, _, hev⟩
    rw [hrun] at hev
    exact (List.cons.inj (Option.some.inj hev)).1

/-- `PF_{||}^A ⊆ PF_{||}^{NP^A}` for every oracle `A`. -/
theorem inPFParOracle_subset_inPFParNP_rel (A : Oracle) {f : MVFn} (hf : InPFParOracle A f) :
    InPFParNP_rel A f :=
  ⟨A, fun x => A x = true, oracle_lang_inNPOracle A, fun _ => Iff.rfl, hf⟩

/-- **Flagship Theorem 3A (Part 1 — Direct Oracle Separation):**
there exists a computable oracle `A` such that `PF_{||}^A ⊄ PF^{A[O(log n)]}`. -/
theorem selman94_pfpar_not_subset_pflog_oracle :
    ∃ A : Oracle, ¬(∀ f : MVFn, InPFParOracle A f → InPFLogOracle A f) :=
  ⟨sepOracle, fun h =>
    oracleSliceFn_sepOracle_not_inPFLogOracle sepOracle
      (h (oracleSliceFn sepOracle) (oracleSliceFn_inPFParOracle sepOracle))⟩

/-- **Flagship Theorem 3A (Part 2 — Relativized `NP^A` Function Separation, Selman 1994):**
there exists a computable oracle `A` such that `PF_{||}^{NP^A} ⊄ PF^{NP^A[O(log n)]}`
(in fact, `oracleSliceFn sepOracle ∈ PF_{||}^{NP^{sepOracle}}` is outside `PF^{B[O(log n)]}` for
every oracle `B`!). -/
theorem selman94_pfparnp_not_subset_pflognp_rel :
    ∃ A : Oracle, ¬(∀ f : MVFn, InPFParNP_rel A f → InPFLogNP_rel A f) := by
  refine ⟨sepOracle, fun h => ?_⟩
  rcases h (oracleSliceFn sepOracle)
    (inPFParOracle_subset_inPFParNP_rel sepOracle (oracleSliceFn_inPFParOracle sepOracle)) with
    ⟨B, _, _, _, hLog⟩
  exact oracleSliceFn_sepOracle_not_inPFLogOracle B hLog

/-! ## Section 3: Side-by-Side Relativizing Decision Collapse (`P_{||}^{NP^A} = P^{NP^A[O(log n)]}`) -/

/-- Relativized parallel-query decision class `P_{||}^A`. -/
def InPParOracle (A : Oracle) (L : Lang) : Prop :=
  InPFParOracle A (charFn L)

/-- Relativized `O(log n)`-adaptive-query decision class `P^{A[O(log n)]}`. -/
def InPLogOracle (A : Oracle) (L : Lang) : Prop :=
  InPFLogOracle A (charFn L)

/-- Relativized parallel `NP^A`-oracle decision class `P_{||}^{NP^A}`. -/
def InPParNP_rel (A : Oracle) (L : Lang) : Prop :=
  ∃ (B : Oracle) (K : Lang), InNPOracle A K ∧ IsOracleFor B K ∧ InPParOracle B L

/-- Relativized `O(log n)`-adaptive `NP^A`-oracle decision class `P^{NP^A[O(log n)]}`. -/
def InPLogNP_rel (A : Oracle) (L : Lang) : Prop :=
  ∃ (B : Oracle) (K : Lang), InNPOracle A K ∧ IsOracleFor B K ∧ InPLogOracle B L

/-- Hemachandra–Wagner combined census and decision language for `M : ParOracleFnProg` and `K : Lang`. -/
def censusLang (M : ParOracleFnProg) (K : Lang) : Lang := fun z =>
  ∃ (tag : Bool) (x w mask : Word) (k : ℕ),
    z = pairWord [tag] (pairWord x (unaryOfNat k)) ∧
    M.qgen.eval x = some w ∧
    mask.length = (decodeWordList w).length ∧
    k ≤ mask.count true ∧
    (∀ i : ℕ, mask[i]? = some true → ∃ q : Word, (decodeWordList w)[i]? = some q ∧ K q) ∧
    (tag = true → M.post.eval (pairWord x mask) = some [true])

private theorem count_true_eq_of_imp :
    ∀ (m a : Word), m.length = a.length →
      (∀ i : ℕ, m[i]? = some true → a[i]? = some true) →
      m.count true ≤ a.count true ∧ (a.count true ≤ m.count true → m = a) := by
  intro m
  induction m with
  | nil =>
    intro a hlen _
    cases a with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons mb mt ih =>
    intro a hlen himp
    cases a with
    | nil => simp at hlen
    | cons ab atail =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0 : mb = true → ab = true := fun hmb => by
        have := himp 0 (by simp [hmb]); simpa using this
      have htail : ∀ i : ℕ, mt[i]? = some true → atail[i]? = some true :=
        fun i hmi => himp (i + 1) (by simpa using hmi)
      obtain ⟨hcnt, heq⟩ := ih atail hlen htail
      cases mb with
      | false =>
        cases ab with
        | false =>
          simp only [List.count_cons_of_ne (by decide : false ≠ true)]
          exact ⟨hcnt, fun h => congrArg (false :: ·) (heq h)⟩
        | true =>
          simp only [List.count_cons_of_ne (by decide : false ≠ true), List.count_cons_self]
          exact ⟨by omega, fun h => by omega⟩
      | true =>
        have hab : ab = true := h0 rfl
        subst hab
        simp only [List.count_cons_self]
        exact ⟨by omega, fun h => congrArg (true :: ·) (heq (by omega))⟩

private theorem foldBitsEval_countTrue (iter ctx acc : Word) :
    foldBitsEval (fun u => some (match fstWord u with
        | true :: _ => true :: fstWord (sndWord u) | _ => fstWord (sndWord u)))
      iter ctx acc = some (unaryOfNat (iter.count true) ++ acc) := by
  induction iter generalizing acc with
  | nil => simp [foldBitsEval, unaryOfNat]
  | cons b rest ih =>
    simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord]
    cases b with
    | false =>
      simp only [List.count_cons_of_ne (by decide : false ≠ true)]
      exact ih acc
    | true =>
      simp only [List.count_cons_self]
      rw [ih (true :: acc)]
      simp only [unaryOfNat, Option.some.injEq]
      rw [List.replicate_succ', List.append_assoc]; rfl

private def countTrueUnaryProg : PolyDetProg :=
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.fst .id)
      (PolyDetProg.cons true (PolyDetProg.fst (PolyDetProg.snd .id)))
      (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u => some (match fstWord u with
        | true :: _ => true :: fstWord (sndWord u) | _ => fstWord (sndWord u)))
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.cons_eval, PolyDetProg.fst_eval,
          PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some]
        cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl)
  let body : PolyDetProg :=
    PolyDetProg.foldBits (.const []) step 1 1 (fun w pref _ _ acc hinit hsplit hfe => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at hinit; subst hinit
      have hfe' : foldBitsEval (fun u => some (match fstWord u with
          | true :: _ => true :: fstWord (sndWord u) | _ => fstWord (sndWord u))) pref (sndWord w) [] =
          some acc := hfe
      rw [foldBitsEval_countTrue] at hfe'; cases hfe'
      have h1 : pref.count true ≤ pref.length := List.count_le_length
      have h2 : pref.length ≤ (fstWord w).length := by rw [hsplit]; simp
      have h3 := fstWord_length_le w
      have h4 : w.length ≤ polyBound 1 1 w.length := by have := linear_le_polyBound 1 0 w.length; simpa using this
      simp only [List.append_nil, unaryOfNat_length]; omega)
  (PolyDetProg.comp body (PolyDetProg.pair .id (.const []))).ofEq
    (fun w => some (unaryOfNat (w.count true)))
    (fun w => by
      simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.id_eval,
        PolyDetProg.const_eval, Option.bind_some, body, PolyDetProg.foldBits_eval,
        sndWord_pairWord, fstWord_pairWord]
      change foldBitsEval (fun u => some (match fstWord u with
          | true :: _ => true :: fstWord (sndWord u) | _ => fstWord (sndWord u))) w [] [] = _
      rw [foldBitsEval_countTrue]; simp)

private def listLenUnaryProg : PolyDetProg :=
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.head (PolyDetProg.fst (PolyDetProg.fst (PolyDetProg.snd .id))))
      (PolyDetProg.pair (PolyDetProg.snd (PolyDetProg.tail (PolyDetProg.fst (PolyDetProg.fst (PolyDetProg.snd .id)))))
        (PolyDetProg.cons true (PolyDetProg.snd (PolyDetProg.fst (PolyDetProg.snd .id)))))
      (PolyDetProg.fst (PolyDetProg.snd .id))).ofEq
      (fun u =>
        let st := fstWord (sndWord u)
        match fstWord st with
        | true :: rest => some (pairWord (sndWord rest) (true :: sndWord st))
        | _ => some st)
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.head_eval, PolyDetProg.pair_eval,
          PolyDetProg.tail_eval, PolyDetProg.cons_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, Option.map_some]
        cases fstWord (fstWord (sndWord u)) with | nil => rfl | cons b _ => cases b <;> rfl)
  have hinv : ∀ (iter ctx rem acc : Word),
      ∃ rem' acc', foldBitsEval step.eval iter ctx (pairWord rem acc) = some (pairWord rem' acc') ∧
        rem'.length ≤ rem.length ∧ acc'.length ≤ acc.length + iter.length ∧
        (rem.length ≤ iter.length → acc' = unaryOfNat (decodeWordList rem).length ++ acc) := by
    intro iter; induction iter with
    | nil =>
      intro ctx rem acc
      refine ⟨rem, acc, rfl, le_rfl, by simp, fun h0 => ?_⟩
      cases rem with | nil => simp [decodeWordList, decodeWordListAux, unaryOfNat] | cons _ _ => simp at h0
    | cons _ rest ih =>
      intro ctx rem acc
      simp only [foldBitsEval, step, PolyDetProg.ofEq_eval, fstWord_pairWord, sndWord_pairWord, List.length_cons]
      cases rem with
      | nil =>
        obtain ⟨r', a', hfe, hrl, hal, heq⟩ := ih ctx [] acc
        exact ⟨r', a', hfe, hrl, by omega, fun _ => by
          simpa [decodeWordList, decodeWordListAux, unaryOfNat] using heq (Nat.zero_le _)⟩
      | cons b tail =>
        cases b with
        | false =>
          have hfr : ∀ it c a, foldBitsEval step.eval it c (pairWord (false :: tail) a) =
              some (pairWord (false :: tail) a) := by
            intro it; induction it with
            | nil => intros; rfl
            | cons _ _ ih2 => intro c a; simpa [foldBitsEval, step] using ih2 c a
          refine ⟨false :: tail, acc, hfr _ _ _, le_rfl, by omega, fun _ => ?_⟩
          simp [decodeWordList, decodeWordListAux, unaryOfNat]
        | true =>
          obtain ⟨r', a', hfe, hrl, hal, heq⟩ := ih ctx (sndWord tail) (true :: acc)
          have hsnd := sndWord_length_le tail
          refine ⟨r', a', hfe, by simp; omega, by simp at hal; omega, fun hlen => ?_⟩
          rw [heq (by simp at hlen; omega)]
          have hdec : decodeWordList (true :: tail) = fstWord tail :: decodeWordList (sndWord tail) := by
            unfold decodeWordList; simp only [List.length_cons, decodeWordListAux]
            congr 1
            have hge : ∀ (u : Word) (k : ℕ), u.length ≤ k → decodeWordListAux k u = decodeWordList u := by
              intro u
              induction hlu : u.length using Nat.strongRecOn generalizing u with
              | ind n ihn =>
                intro k hk
                cases u with
                | nil => unfold decodeWordList; cases k <;> rfl
                | cons bu ru =>
                  cases k with
                  | zero => simp at hlu; omega
                  | succ k' =>
                    unfold decodeWordList; simp only [List.length_cons]
                    cases bu with
                    | false => rfl
                    | true =>
                      simp only [decodeWordListAux]; congr 1
                      have hlt : (sndWord ru).length < n := by have := sndWord_length_le ru; simp at hlu; omega
                      rw [ihn _ hlt (sndWord ru) rfl k' (by have := sndWord_length_le ru; simp at hlu; omega),
                        ihn _ hlt (sndWord ru) rfl ru.length (sndWord_length_le ru)]
            exact hge (sndWord tail) tail.length hsnd
          rw [hdec, List.length_cons]
          simp only [unaryOfNat]; rw [List.replicate_succ', List.append_assoc]; rfl
  let body : PolyDetProg :=
    PolyDetProg.guardedFoldBits (PolyDetProg.pair .id (.const [])) step 5 1 (fun ctx _ h => by
      simp only [PolyDetProg.pair_eval, PolyDetProg.id_eval, PolyDetProg.const_eval, Option.some.injEq] at h
      subst h; simp only [pairWord_length, List.length_nil, polyBound, pow_one]; omega)
  (PolyDetProg.snd (PolyDetProg.comp body (PolyDetProg.pair .id .id))).ofEq
    (fun w => some (unaryOfNat (decodeWordList w).length))
    (fun w => by
      simp only [PolyDetProg.snd_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        PolyDetProg.id_eval, Option.bind_some]
      rw [PolyDetProg.guardedFoldBits_eq _ step 5 1 _ w w (pairWord w []) (by simp)]
      · obtain ⟨r', a', hfe, _, _, heq⟩ := hinv w w w []
        rw [hfe, heq le_rfl]; simp
      · intro pref suf a hsp hfe
        obtain ⟨r', a', hfe2, hrl, hal, _⟩ := hinv pref w w []
        rw [hfe2] at hfe; cases hfe
        have hp : pref.length ≤ w.length := by rw [hsp]; simp
        simp only [pairWord_length, List.length_nil, Nat.zero_add, polyBound, pow_one] at hal ⊢
        omega)

private def censusBlockStepFn (M : ParOracleFnProg) (MK : OracleFnProg) (ck dk cwk dwk : ℕ)
    (Q : ℕ) (zw st : Word) (aBit : Bool) : Word :=
  let z := fstWord zw; let wit := sndWord zw
  let x := fstWord (sndWord z)
  let mask := fstWord wit; let wits := sndWord wit
  let qList := (M.qgen.eval x).getD []
  let idx := fstWord st
  let stepIn := fstWord (sndWord st)
  let stopped := fstWord (sndWord (sndWord st))
  let curHist := fstWord (sndWord (sndWord (sndWord st)))
  let allOk := sndWord (sndWord (sndWord (sndWord st)))
  if idx.length < mask.length then
    let activeMask := mask[idx.length]?.getD false
    let qItem := (decodeWordList qList)[idx.length]?.getD []
    let vItem := (decodeWordList wits)[idx.length]?.getD []
    let uItem := pairWord qItem vItem
    let bLim := polyBound ck dk uItem.length
    let (nextStopped, nextHist) :=
      if activeMask && !(stopped = [true]) && decide (curHist.length < bLim) then
        match MK.nextQuery.eval (pairWord uItem curHist) with
        | none => ([true], curHist)
        | some _ => ([false], curHist ++ [aBit])
      else ([true], curHist)
    if stepIn.length + 1 = Q then
      let itemOk : Bool :=
        if activeMask then
          decide (vItem.length ≤ polyBound cwk dwk qItem.length) &&
          decide (MK.finish.eval (pairWord uItem nextHist) = some [true])
        else true
      let nextOk := if allOk = [true] && itemOk then [true] else [false]
      pairWord (true :: idx) (pairWord [] (pairWord [false] (pairWord [] nextOk)))
    else
      pairWord idx (pairWord (true :: stepIn) (pairWord nextStopped (pairWord nextHist allOk)))
  else st

private def censusNextQueryFn (M : ParOracleFnProg) (MK : OracleFnProg) (ck dk : ℕ)
    (zw st : Word) : Option Word :=
  let z := fstWord zw; let wit := sndWord zw
  let x := fstWord (sndWord z)
  let mask := fstWord wit; let wits := sndWord wit
  let qList := (M.qgen.eval x).getD []
  let idx := fstWord st
  let stopped := fstWord (sndWord (sndWord st))
  let curHist := fstWord (sndWord (sndWord (sndWord st)))
  if idx.length < mask.length then
    let activeMask := mask[idx.length]?.getD false
    let qItem := (decodeWordList qList)[idx.length]?.getD []
    let vItem := (decodeWordList wits)[idx.length]?.getD []
    let uItem := pairWord qItem vItem
    let bLim := polyBound ck dk uItem.length
    if activeMask && !(stopped = [true]) && decide (curHist.length < bLim) then
      match MK.nextQuery.eval (pairWord uItem curHist) with
      | none => some []
      | some qA => some qA
    else some []
  else none

private def censusQItemProg (M : ParOracleFnProg) : PolyDetProg :=
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let zwP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
  let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.fst zwP))
  let qListP : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.comp M.qgen xP) (.const [])
  (PolyDetProg.tryElse
    (PolyDetProg.comp PolyDetProg.nthEncodedWordOpt (PolyDetProg.pair qListP (PolyDetProg.fst stP)))
    (.const [])).ofEq
    (fun u =>
      let zw := sndWord (sndWord u); let st := fstWord (sndWord u)
      some ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[
        (fstWord st).length]?.getD []))
    (fun u => by
      simp only [PolyDetProg.tryElse_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
        qListP, xP, zwP, stP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some, Option.bind_some]
      cases M.qgen.eval (fstWord (sndWord (fstWord (sndWord (sndWord u))))) with
      | none =>
        simp only [Option.bind_some, Option.getD_none, PolyDetProg.nthEncodedWordOpt_eval,
          fstWord_pairWord, sndWord_pairWord]
        cases (decodeWordList [])[(fstWord (fstWord (sndWord u))).length]? <;> rfl
      | some w =>
        simp only [Option.bind_some, Option.getD_some, PolyDetProg.nthEncodedWordOpt_eval,
          fstWord_pairWord, sndWord_pairWord]
        cases (decodeWordList w)[(fstWord (fstWord (sndWord u))).length]? <;> rfl)

private def censusVItemProg : PolyDetProg :=
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let witsP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd .id)))
  (PolyDetProg.tryElse
    (PolyDetProg.comp PolyDetProg.nthEncodedWordOpt (PolyDetProg.pair witsP (PolyDetProg.fst stP)))
    (.const [])).ofEq
    (fun u =>
      let zw := sndWord (sndWord u); let st := fstWord (sndWord u)
      some ((decodeWordList (sndWord (sndWord zw)))[(fstWord st).length]?.getD []))
    (fun u => by
      simp only [PolyDetProg.tryElse_eval, PolyDetProg.comp_eval, PolyDetProg.nthEncodedWordOpt_eval,
        PolyDetProg.pair_eval, witsP, stP, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some, Option.bind_some,
        fstWord_pairWord, sndWord_pairWord]
      cases (decodeWordList (sndWord (sndWord (sndWord (sndWord u)))))[
        (fstWord (fstWord (sndWord u))).length]? <;> rfl)

private def censusNextHistPairFn (M : ParOracleFnProg) (MK : OracleFnProg) (ck dk : ℕ) (u : Word) : Word :=
  let zw := sndWord (sndWord u); let st := fstWord (sndWord u)
  let aB := match fstWord u with | true :: _ => true | _ => false
  let mask := fstWord (sndWord zw)
  let idx := fstWord st
  let stp := fstWord (sndWord (sndWord st))
  let ch := fstWord (sndWord (sndWord (sndWord st)))
  let qIt := (decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[idx.length]?.getD []
  let vIt := (decodeWordList (sndWord (sndWord zw)))[idx.length]?.getD []
  let uIt := pairWord qIt vIt
  if mask[idx.length]?.getD false && !(stp = [true]) && decide (ch.length < polyBound ck dk uIt.length) then
    match MK.nextQuery.eval (pairWord uIt ch) with
    | none => pairWord [true] ch
    | some _ => pairWord [false] (ch ++ [aB])
  else pairWord [true] ch

private def censusNextHistPairProg (M : ParOracleFnProg) (MK : OracleFnProg) (ck dk : ℕ) : PolyDetProg :=
  let aBitP : PolyDetProg := PolyDetProg.cond (PolyDetProg.fst .id) (.const [true]) (.const [false])
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let maskP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd .id)))
  let idxP : PolyDetProg := PolyDetProg.fst stP
  let stopP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd stP))
  let curHP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd stP)))
  let actP : PolyDetProg := PolyDetProg.comp PolyDetProg.getBit (PolyDetProg.pair maskP idxP)
  let uItemP : PolyDetProg := PolyDetProg.pair (censusQItemProg M) censusVItemProg
  let ltBLimP : PolyDetProg :=
    PolyDetProg.leLen (PolyDetProg.cons true curHP) (PolyDetProg.comp (PolyDetProg.polyUnary ck dk) uItemP)
  let isActiveRun : PolyDetProg :=
    PolyDetProg.andBool actP (PolyDetProg.andBool (PolyDetProg.notBool (PolyDetProg.eq stopP (.const [true]))) ltBLimP)
  let hasMkQ : PolyDetProg :=
    PolyDetProg.tryElse
      (PolyDetProg.comp (.const [true]) (PolyDetProg.comp MK.nextQuery (PolyDetProg.pair uItemP curHP)))
      (.const [false])
  (PolyDetProg.cond isActiveRun
    (PolyDetProg.cond hasMkQ
      (PolyDetProg.pair (.const [false]) (PolyDetProg.append curHP aBitP))
      (PolyDetProg.pair (.const [true]) curHP))
    (PolyDetProg.pair (.const [true]) curHP)).ofEq
    (fun u => some (censusNextHistPairFn M MK ck dk u))
    (fun u => by
      have haBit : aBitP.eval u = some [match fstWord u with | true :: _ => true | _ => false] := by
        simp only [aBitP, PolyDetProg.cond_eval, PolyDetProg.fst_eval, PolyDetProg.id_eval,
          PolyDetProg.const_eval, Option.map_some]
        cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl
      have hqE : (censusQItemProg M).eval u =
          some ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord (sndWord (sndWord u)))))).getD []))[
            (fstWord (fstWord (sndWord u))).length]?.getD []) := rfl
      have hvE : censusVItemProg.eval u =
          some ((decodeWordList (sndWord (sndWord (sndWord (sndWord u)))))[
            (fstWord (fstWord (sndWord u))).length]?.getD []) := rfl
      simp only [PolyDetProg.cond_eval, isActiveRun, hasMkQ, actP, ltBLimP, uItemP, maskP, idxP,
        stopP, curHP, stP, PolyDetProg.andBool_eval, PolyDetProg.notBool_eval, PolyDetProg.eq_eval,
        PolyDetProg.leLen_eval, PolyDetProg.tryElse_eval, PolyDetProg.comp_eval,
        PolyDetProg.polyUnary_eval, PolyDetProg.pair_eval, PolyDetProg.cons_eval,
        PolyDetProg.append_eval, PolyDetProg.getBit_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
        PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some, Option.bind_some,
        fstWord_pairWord, sndWord_pairWord, List.length_cons, unaryOfNat_length, hqE, hvE, haBit,
        censusNextHistPairFn]
      set zw := sndWord (sndWord u); set st := fstWord (sndWord u)
      set qIt := (decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[(fstWord st).length]?.getD []
      set vIt := (decodeWordList (sndWord (sndWord zw)))[(fstWord st).length]?.getD []
      set ch := fstWord (sndWord (sndWord (sndWord st)))
      have hltB : ch.length + 1 ≤ polyBound ck dk (pairWord qIt vIt).length ↔
          ch.length < polyBound ck dk (pairWord qIt vIt).length := by omega
      cases (fstWord (sndWord zw))[(fstWord st).length]?.getD false with
      | false => simp
      | true =>
        by_cases hstp : fstWord (sndWord (sndWord st)) = [true]
        · simp [hstp]
        · by_cases hbl : ch.length + 1 ≤ polyBound ck dk (pairWord qIt vIt).length
          · have hlt' : ch.length < polyBound ck dk (pairWord qIt vIt).length := hltB.mp hbl
            rw [decide_eq_true hbl]
            simp only [hstp, hlt', decide_true]
            cases MK.nextQuery.eval (pairWord (pairWord qIt vIt) ch) <;> rfl
          · have hge' : ¬ch.length < polyBound ck dk (pairWord qIt vIt).length := hltB.not.mp hbl
            rw [decide_eq_false hbl]
            simp only [hstp, hge', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte])

private def mkCensusBlockStep (M : ParOracleFnProg) (MK : OracleFnProg)
    (ck dk cwk dwk cQ dQ : ℕ) : PolyDetProg :=
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let zwP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd .id)
  let maskP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd zwP)
  let idxP : PolyDetProg := PolyDetProg.fst stP
  let stepInP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd stP)
  let okP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd stP)))
  let inRangeP : PolyDetProg := PolyDetProg.leLen (PolyDetProg.cons true idxP) maskP
  let actP : PolyDetProg := PolyDetProg.comp PolyDetProg.getBit (PolyDetProg.pair maskP idxP)
  let qItemP : PolyDetProg := censusQItemProg M
  let vItemP : PolyDetProg := censusVItemProg
  let uItemP : PolyDetProg := PolyDetProg.pair qItemP vItemP
  let nhPairP : PolyDetProg := censusNextHistPairProg M MK ck dk
  let nextStopP : PolyDetProg := PolyDetProg.fst nhPairP
  let nextHistP : PolyDetProg := PolyDetProg.snd nhPairP
  let isEndBlock : PolyDetProg :=
    PolyDetProg.eqLen (PolyDetProg.cons true stepInP) (PolyDetProg.comp (PolyDetProg.polyUnary cQ dQ) zwP)
  let chkVLen : PolyDetProg :=
    PolyDetProg.leLen vItemP (PolyDetProg.comp (PolyDetProg.polyUnary cwk dwk) qItemP)
  let chkMkFin : PolyDetProg :=
    PolyDetProg.tryElse
      (PolyDetProg.eq (PolyDetProg.comp MK.finish (PolyDetProg.pair uItemP nextHistP)) (.const [true]))
      (.const [false])
  let itemOkP : PolyDetProg := PolyDetProg.cond actP (PolyDetProg.andBool chkVLen chkMkFin) (.const [true])
  let nextOkP : PolyDetProg := PolyDetProg.andBool (PolyDetProg.eq okP (.const [true])) itemOkP
  (PolyDetProg.cond inRangeP
    (PolyDetProg.cond isEndBlock
      (PolyDetProg.pair (PolyDetProg.cons true idxP)
        (PolyDetProg.pair (.const []) (PolyDetProg.pair (.const [false]) (PolyDetProg.pair (.const []) nextOkP))))
      (PolyDetProg.pair idxP
        (PolyDetProg.pair (PolyDetProg.cons true stepInP)
          (PolyDetProg.pair nextStopP (PolyDetProg.pair nextHistP okP)))))
    stP).ofEq
    (fun u => some (censusBlockStepFn M MK ck dk cwk dwk
      (polyBound cQ dQ (sndWord (sndWord u)).length) (sndWord (sndWord u))
      (fstWord (sndWord u)) (match fstWord u with | true :: _ => true | _ => false)))
    (fun u => by
      have hqE : qItemP.eval u =
          some ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord (sndWord (sndWord u)))))).getD []))[
            (fstWord (fstWord (sndWord u))).length]?.getD []) := rfl
      have hvE : vItemP.eval u =
          some ((decodeWordList (sndWord (sndWord (sndWord (sndWord u)))))[
            (fstWord (fstWord (sndWord u))).length]?.getD []) := rfl
      have hnhE : nhPairP.eval u = some (censusNextHistPairFn M MK ck dk u) := rfl
      simp only [PolyDetProg.cond_eval, inRangeP, isEndBlock, itemOkP, nextOkP, chkVLen, chkMkFin,
        actP, uItemP, nextStopP, nextHistP, maskP, zwP, idxP, stepInP, okP, stP,
        PolyDetProg.andBool_eval, PolyDetProg.leLen_eval, PolyDetProg.eqLen_eval,
        PolyDetProg.eq_eval, PolyDetProg.tryElse_eval, PolyDetProg.comp_eval,
        PolyDetProg.polyUnary_eval, PolyDetProg.pair_eval, PolyDetProg.cons_eval,
        PolyDetProg.getBit_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
        PolyDetProg.const_eval, Option.map_some, Option.bind_some, fstWord_pairWord,
        sndWord_pairWord, List.length_cons, unaryOfNat_length, hqE, hvE, hnhE, censusBlockStepFn]
      set zw := sndWord (sndWord u); set st := fstWord (sndWord u)
      set aB := match fstWord u with | true :: _ => true | _ => false
      set qIt := (decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[(fstWord st).length]?.getD []
      set vIt := (decodeWordList (sndWord (sndWord zw)))[(fstWord st).length]?.getD []
      set act := (fstWord (sndWord zw))[(fstWord st).length]?.getD false
      set stp := fstWord (sndWord (sndWord st))
      set ch := fstWord (sndWord (sndWord (sndWord st)))
      set okw := sndWord (sndWord (sndWord (sndWord st)))
      have hpairEq : fstWord (censusNextHistPairFn M MK ck dk u) =
          (if act && !(stp = [true]) && decide (ch.length < polyBound ck dk (pairWord qIt vIt).length) then
            match MK.nextQuery.eval (pairWord (pairWord qIt vIt) ch) with
            | none => ([true], ch) | some _ => ([false], ch ++ [aB])
          else ([true], ch)).1 ∧
          sndWord (censusNextHistPairFn M MK ck dk u) =
          (if act && !(stp = [true]) && decide (ch.length < polyBound ck dk (pairWord qIt vIt).length) then
            match MK.nextQuery.eval (pairWord (pairWord qIt vIt) ch) with
            | none => ([true], ch) | some _ => ([false], ch ++ [aB])
          else ([true], ch)).2 := by
        have hdef : censusNextHistPairFn M MK ck dk u =
            if act && !(stp = [true]) && decide (ch.length < polyBound ck dk (pairWord qIt vIt).length) then
              match MK.nextQuery.eval (pairWord (pairWord qIt vIt) ch) with
              | none => pairWord [true] ch
              | some _ => pairWord [false] (ch ++ [aB])
            else pairWord [true] ch := rfl
        rw [hdef]
        cases (act && !(stp = [true]) && decide (ch.length < polyBound ck dk (pairWord qIt vIt).length)) with
        | false => simp
        | true => cases MK.nextQuery.eval (pairWord (pairWord qIt vIt) ch) <;> simp
      have hlt : (fstWord st).length + 1 ≤ (fstWord (sndWord zw)).length ↔
          (fstWord st).length < (fstWord (sndWord zw)).length := by omega
      by_cases hir : (fstWord st).length + 1 ≤ (fstWord (sndWord zw)).length
      · have hir' : (fstWord st).length < (fstWord (sndWord zw)).length := hlt.mp hir
        rw [decide_eq_true hir]; simp only [hir', ↓reduceIte]
        by_cases hend : (fstWord (sndWord st)).length + 1 = polyBound cQ dQ zw.length
        · rw [decide_eq_true hend]; simp only [hend, ↓reduceIte, hpairEq.2]
          cases hact : act with
          | false => by_cases hok : okw = [true] <;> simp [hok]
          | true =>
            by_cases hvl : vIt.length ≤ polyBound cwk dwk qIt.length
            · cases hmf : MK.finish.eval (pairWord (pairWord qIt vIt) _) with
              | none => by_cases hok : okw = [true] <;> simp [hvl, hok]
              | some ym => by_cases hym : ym = [true] <;> by_cases hok : okw = [true] <;> simp [hvl, hym, hok]
            · by_cases hok : okw = [true] <;> simp [hvl, hok]
        · rw [decide_eq_false hend]; simp only [hend, ↓reduceIte, hpairEq.1, hpairEq.2]
      · have hir' : ¬(fstWord st).length < (fstWord (sndWord zw)).length := hlt.not.mp hir
        rw [decide_eq_false hir]; simp only [hir', ↓reduceIte])

private def mkCensusNextQuery (M : ParOracleFnProg) (MK : OracleFnProg) (ck dk : ℕ)
    (stateP : PolyDetProg) : PolyDetProg :=
  let zwP : PolyDetProg := PolyDetProg.fst .id
  let zP : PolyDetProg := PolyDetProg.fst zwP
  let witP : PolyDetProg := PolyDetProg.snd zwP
  let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd zP)
  let maskP : PolyDetProg := PolyDetProg.fst witP
  let witsP : PolyDetProg := PolyDetProg.snd witP
  let qListP : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.comp M.qgen xP) (.const [])
  let idxP : PolyDetProg := PolyDetProg.fst stateP
  let stopP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd stateP))
  let curHP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd stateP)))
  let inRangeP : PolyDetProg := PolyDetProg.leLen (PolyDetProg.cons true idxP) maskP
  let actP : PolyDetProg := PolyDetProg.comp PolyDetProg.getBit (PolyDetProg.pair maskP idxP)
  let qItemP : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.comp PolyDetProg.nthEncodedWordOpt (PolyDetProg.pair qListP idxP)) (.const [])
  let vItemP : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.comp PolyDetProg.nthEncodedWordOpt (PolyDetProg.pair witsP idxP)) (.const [])
  let uItemP : PolyDetProg := PolyDetProg.pair qItemP vItemP
  let bLimP : PolyDetProg := PolyDetProg.comp (PolyDetProg.polyUnary ck dk) uItemP
  let ltBLimP : PolyDetProg := PolyDetProg.leLen (PolyDetProg.cons true curHP) bLimP
  let isActiveRun : PolyDetProg :=
    PolyDetProg.andBool actP (PolyDetProg.andBool (PolyDetProg.notBool (PolyDetProg.eq stopP (.const [true]))) ltBLimP)
  let mkNqP : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.comp MK.nextQuery (PolyDetProg.pair uItemP curHP)) (.const [])
  PolyDetProg.cond inRangeP (PolyDetProg.cond isActiveRun mkNqP (.const [])) .undef

private theorem tryElse_const_nil (P : PolyDetProg) (u : Word) :
    (PolyDetProg.tryElse P (.const [])).eval u = some ((P.eval u).getD []) := by
  simp only [PolyDetProg.tryElse_eval, PolyDetProg.const_eval]
  cases P.eval u <;> rfl

private theorem mkCensusNextQuery_eval (M : ParOracleFnProg) (MK : OracleFnProg) (ck dk : ℕ)
    (stateP : PolyDetProg) (zw hist st : Word) (hst : stateP.eval (pairWord zw hist) = some st) :
    (mkCensusNextQuery M MK ck dk stateP).eval (pairWord zw hist) =
      censusNextQueryFn M MK ck dk zw st := by
  unfold mkCensusNextQuery censusNextQueryFn
  simp only [PolyDetProg.cond_eval, PolyDetProg.andBool_eval, PolyDetProg.notBool_eval,
    PolyDetProg.leLen_eval, PolyDetProg.eq_eval, tryElse_const_nil, PolyDetProg.comp_eval,
    PolyDetProg.polyUnary_eval, PolyDetProg.pair_eval, PolyDetProg.cons_eval, PolyDetProg.getBit_eval,
    PolyDetProg.nthEncodedWordOpt_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
    PolyDetProg.const_eval, PolyDetProg.undef_eval, Option.map_some, Option.bind_some,
    fstWord_pairWord, sndWord_pairWord, List.length_cons, unaryOfNat_length, hst]
  by_cases hir : (fstWord st).length + 1 ≤ (fstWord (sndWord zw)).length
  · have hir' : (fstWord st).length < (fstWord (sndWord zw)).length := by omega
    rw [decide_eq_true hir]; simp only [hir', ↓reduceIte]
    cases (fstWord (sndWord zw))[(fstWord st).length]?.getD false with
    | false => simp
    | true =>
      by_cases hstp : fstWord (sndWord (sndWord st)) = [true]
      · simp [hstp]
      · by_cases hbl : (fstWord (sndWord (sndWord (sndWord st)))).length + 1 ≤
            polyBound ck dk (pairWord
              ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[
                (fstWord st).length]?.getD [])
              ((decodeWordList (sndWord (sndWord zw)))[(fstWord st).length]?.getD [])).length
        · have hbl' : (fstWord (sndWord (sndWord (sndWord st)))).length <
              polyBound ck dk (pairWord
                ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[
                  (fstWord st).length]?.getD [])
                ((decodeWordList (sndWord (sndWord zw)))[(fstWord st).length]?.getD [])).length :=
            by omega
          rw [decide_eq_true hbl]
          simp only [hstp, hbl', decide_true]
          cases MK.nextQuery.eval _ <;> rfl
        · have hbl' : ¬(fstWord (sndWord (sndWord (sndWord st)))).length <
              polyBound ck dk (pairWord
                ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[
                  (fstWord st).length]?.getD [])
                ((decodeWordList (sndWord (sndWord zw)))[(fstWord st).length]?.getD [])).length :=
            by omega
          rw [decide_eq_false hbl]
          simp only [hstp, hbl', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have hir' : ¬(fstWord st).length < (fstWord (sndWord zw)).length := by omega
    rw [decide_eq_false hir]; simp only [hir', ↓reduceIte]

private theorem censusBlockStepFn_len (M : ParOracleFnProg) (MK : OracleFnProg)
    (ck dk cwk dwk Q : ℕ) (hQ : 0 < Q) (zw : Word) :
    ∀ (iter : Word) (idx stepIn curHist : Word) (stp ok : Bool),
      idx.length ≤ (fstWord (sndWord zw)).length →
      curHist.length ≤ stepIn.length → stepIn.length < Q →
      let st0 := pairWord idx (pairWord stepIn (pairWord [stp] (pairWord curHist [ok])))
      ∃ (idx' stepIn' curHist' : Word) (stp' ok' : Bool),
        iter.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk Q zw s b) st0 =
          pairWord idx' (pairWord stepIn' (pairWord [stp'] (pairWord curHist' [ok']))) ∧
        idx'.length ≤ (fstWord (sndWord zw)).length ∧
        curHist'.length ≤ stepIn'.length ∧ stepIn'.length < Q := by
  intro iter
  induction iter with
  | nil =>
    intro idx stepIn curHist stp ok hi hc hs
    exact ⟨idx, stepIn, curHist, stp, ok, rfl, hi, hc, hs⟩
  | cons b rest ih =>
    intro idx stepIn curHist stp ok hi hc hs
    simp only [List.foldl_cons]
    unfold censusBlockStepFn
    simp only [fstWord_pairWord, sndWord_pairWord]
    by_cases hir : idx.length < (fstWord (sndWord zw)).length
    · simp only [hir, ↓reduceIte]
      by_cases hend : stepIn.length + 1 = Q
      · simp only [hend, ↓reduceIte]
        set ok' := decide ([ok] = [true]) &&
          if (fstWord (sndWord zw))[idx.length]?.getD false = true then
            decide (((decodeWordList (sndWord (sndWord zw)))[idx.length]?.getD []).length ≤
              polyBound cwk dwk ((decodeWordList ((M.qgen.eval (fstWord (sndWord (fstWord zw)))).getD []))[
                idx.length]?.getD []).length) &&
            decide (MK.finish.eval _ = some [true])
          else true
        have hokEq : (if ok' = true then [true] else [false]) = [ok'] := by cases ok' <;> rfl
        rw [hokEq]
        exact ih (true :: idx) [] [] false ok' (by simp; omega) (by simp) hQ
      · simp only [hend, ↓reduceIte]
        have hs' : (true :: stepIn).length < Q := by simp; omega
        set cond := (fstWord (sndWord zw))[idx.length]?.getD false && !decide ([stp] = [true]) &&
          decide (curHist.length < polyBound ck dk _)
        cases hcond : cond with
        | false =>
          exact ih idx (true :: stepIn) curHist true ok hi (by simp; omega) hs'
        | true =>
          cases hnq : MK.nextQuery.eval _ with
          | none => exact ih idx (true :: stepIn) curHist true ok hi (by simp; omega) hs'
          | some _ =>
            exact ih idx (true :: stepIn) (curHist ++ [b]) false ok hi (by simp; omega) hs'
    · simp only [hir, ↓reduceIte]; exact ih idx stepIn curHist stp ok hi hc hs

private theorem foldBitsEval_censusStep_eq (M : ParOracleFnProg) (MK : OracleFnProg)
    (ck dk cwk dwk cQ dQ : ℕ) (zw : Word) :
    ∀ (iter st0 : Word),
      foldBitsEval (mkCensusBlockStep M MK ck dk cwk dwk cQ dQ).eval iter zw st0 =
        some (iter.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk
          (polyBound cQ dQ zw.length) zw s b) st0) := by
  intro iter
  induction iter with
  | nil => intro st0; rfl
  | cons b rest ih =>
    intro st0
    have hst : (mkCensusBlockStep M MK ck dk cwk dwk cQ dQ).eval (pairWord [b] (pairWord st0 zw)) =
        some (censusBlockStepFn M MK ck dk cwk dwk (polyBound cQ dQ zw.length) zw st0 b) := by
      unfold mkCensusBlockStep; simp only [PolyDetProg.ofEq_eval, fstWord_pairWord, sndWord_pairWord]
      cases b <;> rfl
    simp only [foldBitsEval, hst, List.foldl_cons]
    exact ih _

private theorem runAdaptiveAux_block_sim (M : ParOracleFnProg) (MK : OracleFnProg) (A : Oracle)
    (ck dk cwk dwk Q : ℕ) (zw qList : Word)
    (hqg : M.qgen.eval (fstWord (sndWord (fstWord zw))) = some qList)
    (i : ℕ) (hi : i < (fstWord (sndWord zw)).length)
    (qItem vItem : Word)
    (hqI : (decodeWordList qList)[i]?.getD [] = qItem)
    (hvI : (decodeWordList (sndWord (sndWord zw)))[i]?.getD [] = vItem)
    (hbLt : polyBound ck dk (pairWord qItem vItem).length < Q) :
    ∀ (rem k : ℕ) (curHist : Word) (stopped allOk : Bool),
      k + rem = Q → 0 < rem →
      ((fstWord (sndWord zw))[i]?.getD false = true → stopped = true →
        MK.finish.eval (pairWord (pairWord qItem vItem) curHist) =
          runAdaptiveAux MK A (pairWord qItem vItem) curHist
            (polyBound ck dk (pairWord qItem vItem).length - curHist.length)) →
      (stopped = false → curHist.length = k) →
      (stopped = false → curHist.length ≤ polyBound ck dk (pairWord qItem vItem).length) →
      ∀ (V : OracleFnProg) (hist : Word),
        (∀ h, V.nextQuery.eval (pairWord zw h) =
          censusNextQueryFn M MK ck dk zw
            (h.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk Q zw s b)
              (pairWord [] (pairWord [] (pairWord [false] (pairWord [] [true])))))) →
        hist.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk Q zw s b)
          (pairWord [] (pairWord [] (pairWord [false] (pairWord [] [true])))) =
          pairWord (unaryOfNat i) (pairWord (unaryOfNat k)
            (pairWord [stopped] (pairWord curHist [allOk]))) →
        ∀ (totRem : ℕ), rem ≤ totRem →
          ∃ hist' : Word,
            hist'.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk Q zw s b)
              (pairWord [] (pairWord [] (pairWord [false] (pairWord [] [true])))) =
              pairWord (unaryOfNat (i + 1)) (pairWord [] (pairWord [false] (pairWord []
                [allOk && (if (fstWord (sndWord zw))[i]?.getD false then
                  decide (vItem.length ≤ polyBound cwk dwk qItem.length) &&
                  decide (runAdaptiveAux MK A (pairWord qItem vItem) curHist
                    (polyBound ck dk (pairWord qItem vItem).length - curHist.length) = some [true])
                else true)]))) ∧
            runAdaptiveAux V A zw hist totRem = runAdaptiveAux V A zw hist' (totRem - rem) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hpos; omega
  | succ r ih =>
    intro k curHist stopped allOk hkQ _ hstTrue hlenK hlenB V hist hVNq hFold totRem hle
    obtain ⟨tRem, htRem⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : totRem ≠ 0)
    set active := (fstWord (sndWord zw))[i]?.getD false
    set uItem := pairWord qItem vItem
    set bLim := polyBound ck dk uItem.length
    set st0 := pairWord (unaryOfNat i) (pairWord (unaryOfNat k)
      (pairWord [stopped] (pairWord curHist [allOk])))
    have hnqEq : V.nextQuery.eval (pairWord zw hist) = censusNextQueryFn M MK ck dk zw st0 := by
      rw [hVNq hist, hFold]
    have hnqUnfold : censusNextQueryFn M MK ck dk zw st0 =
        if active && !(decide ([stopped] = [true])) && decide (curHist.length < bLim) then
          match MK.nextQuery.eval (pairWord uItem curHist) with
          | none => some []
          | some qA => some qA
        else some [] := by
      unfold censusNextQueryFn
      simp only [st0, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, hqg, Option.getD_some,
        hi, ↓reduceIte]
      rw [hqI, hvI]
    have hnqSome : ∃ qA, censusNextQueryFn M MK ck dk zw st0 = some qA := by
      rw [hnqUnfold]
      cases (active && !(decide ([stopped] = [true])) && decide (curHist.length < bLim)) with
      | false => exact ⟨[], rfl⟩
      | true => cases MK.nextQuery.eval (pairWord uItem curHist) with
        | none => exact ⟨[], rfl⟩ | some q0 => exact ⟨q0, rfl⟩
    obtain ⟨qA, hqA⟩ := hnqSome
    have hrunStep : runAdaptiveAux V A zw hist totRem =
        runAdaptiveAux V A zw (hist ++ [A qA]) tRem := by
      conv_lhs => rw [htRem]; unfold runAdaptiveAux
      rw [hnqEq, hqA]
    have hfoldStep : (hist ++ [A qA]).foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk Q zw s b)
        (pairWord [] (pairWord [] (pairWord [false] (pairWord [] [true])))) =
        censusBlockStepFn M MK ck dk cwk dwk Q zw st0 (A qA) := by
      rw [List.foldl_append, hFold]; rfl
    have hqA' : (if active && !(decide ([stopped] = [true])) && decide (curHist.length < bLim) then
        match MK.nextQuery.eval (pairWord uItem curHist) with
        | none => some []
        | some q0 => some q0
      else some []) = some qA := hnqUnfold ▸ hqA
    have huI : true :: unaryOfNat i = unaryOfNat (i + 1) := by
      simp [unaryOfNat, List.replicate_succ]
    have huK : true :: unaryOfNat k = unaryOfNat (k + 1) := by
      simp [unaryOfNat, List.replicate_succ]
    have hst1Def : censusBlockStepFn M MK ck dk cwk dwk Q zw st0 (A qA) =
        let nh := if active && !decide ([stopped] = [true]) && decide (curHist.length < bLim) then
          match MK.nextQuery.eval (pairWord uItem curHist) with
          | none => ([true], curHist)
          | some _ => ([false], curHist ++ [A qA])
        else ([true], curHist)
        if k + 1 = Q then
          let itemOk := if active then
            decide (vItem.length ≤ polyBound cwk dwk qItem.length) &&
            decide (MK.finish.eval (pairWord uItem nh.2) = some [true])
          else true
          pairWord (true :: unaryOfNat i) (pairWord [] (pairWord [false] (pairWord []
            (if decide ([allOk] = [true]) && itemOk then [true] else [false]))))
        else
          pairWord (unaryOfNat i) (pairWord (true :: unaryOfNat k)
            (pairWord nh.1 (pairWord nh.2 [allOk]))) := by
      unfold censusBlockStepFn
      simp only [st0, fstWord_pairWord, sndWord_pairWord, unaryOfNat_length, hqg, Option.getD_some,
        hi, ↓reduceIte]
      rw [hqI, hvI]
    have hstep0 :
        let st1 := censusBlockStepFn M MK ck dk cwk dwk Q zw st0 (A qA)
        (r = 0 → st1 = pairWord (unaryOfNat (i + 1)) (pairWord [] (pairWord [false] (pairWord []
          [allOk && (if active then
            decide (vItem.length ≤ polyBound cwk dwk qItem.length) &&
            decide (runAdaptiveAux MK A uItem curHist (bLim - curHist.length) = some [true])
          else true)])))) ∧
        (r ≠ 0 → ∃ stp' hst',
          st1 = pairWord (unaryOfNat i) (pairWord (unaryOfNat (k + 1))
            (pairWord [stp'] (pairWord hst' [allOk]))) ∧
          (active = true → stp' = true → MK.finish.eval (pairWord uItem hst') =
            runAdaptiveAux MK A uItem hst' (bLim - hst'.length)) ∧
          (stp' = false → hst'.length = k + 1) ∧
          (stp' = false → hst'.length ≤ bLim) ∧
          (active = true → runAdaptiveAux MK A uItem hst' (bLim - hst'.length) =
            runAdaptiveAux MK A uItem curHist (bLim - curHist.length))) := by
      have hiteB : ∀ b : Bool, (if b = true then [true] else [false]) = [b] := fun b => by
        cases b <;> rfl
      dsimp only
      rw [hst1Def]; dsimp only
      by_cases hact : active = true
      · by_cases hstp : stopped = true
        · subst hstp
          have hfinEq := hstTrue hact rfl
          constructor
          · intro hr0
            have hk1 : k + 1 = Q := by omega
            simp only [hact, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, hk1, huI, hiteB]
            rw [hfinEq]; cases allOk <;> simp
          · intro hrne
            have hk1 : k + 1 ≠ Q := by omega
            refine ⟨true, curHist, ?_, fun _ _ => hfinEq, by simp, by simp, fun _ => rfl⟩
            simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, hk1, huK]
        · have hsf : stopped = false := by cases stopped <;> simp_all
          subst hsf
          by_cases hltb : curHist.length < bLim
          · have hk1 : k + 1 ≠ Q := by have := hlenK rfl; omega
            have hrunU : runAdaptiveAux MK A uItem curHist (bLim - curHist.length) =
                match MK.nextQuery.eval (pairWord uItem curHist) with
                | none => MK.finish.eval (pairWord uItem curHist)
                | some q => runAdaptiveAux MK A uItem (curHist ++ [A q]) (bLim - (curHist.length + 1)) := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : bLim - curHist.length ≠ 0)
              conv_lhs => rw [hm]; unfold runAdaptiveAux
              have hm' : m = bLim - (curHist.length + 1) := by omega
              rw [hm']; rfl
            cases hnq : MK.nextQuery.eval (pairWord uItem curHist) with
            | none =>
              have hfinEq : MK.finish.eval (pairWord uItem curHist) =
                  runAdaptiveAux MK A uItem curHist (bLim - curHist.length) := by rw [hrunU, hnq]
              refine ⟨fun hr0 => absurd (by omega : k + 1 = Q) hk1, fun _ => ?_⟩
              refine ⟨true, curHist, ?_, fun _ _ => hfinEq, by simp, by simp, fun _ => rfl⟩
              simp only [hact, hltb, decide_true, hk1, huK, List.cons.injEq,
                Bool.false_eq_true, and_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte]
            | some q0 =>
              have hqEq : qA = q0 := by
                simp only [hact, hltb, decide_true, hnq, List.cons.injEq, Bool.false_eq_true,
                  and_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte,
                  Option.some.injEq] at hqA'
                exact hqA'.symm
              subst hqEq
              refine ⟨fun hr0 => absurd (by omega : k + 1 = Q) hk1, fun _ => ?_⟩
              refine ⟨false, curHist ++ [A qA], ?_, fun _ h => absurd h (by simp),
                fun _ => by have := hlenK rfl; simp; omega,
                fun _ => by simp; omega, fun _ => by rw [hrunU, hnq]; simp⟩
              simp only [hact, hltb, decide_true, hk1, huK, List.cons.injEq,
                Bool.false_eq_true, and_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte]
          · have hge : bLim - curHist.length = 0 := by omega
            have hfinEq : MK.finish.eval (pairWord uItem curHist) =
                runAdaptiveAux MK A uItem curHist (bLim - curHist.length) := by rw [hge]; rfl
            constructor
            · intro hr0
              have hk1 : k + 1 = Q := by omega
              simp only [hact, hltb, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                hk1, huI, hiteB]
              rw [hfinEq]; cases allOk <;> simp
            · intro hrne
              have hk1 : k + 1 ≠ Q := by omega
              refine ⟨true, curHist, ?_, fun _ _ => hfinEq, by simp, by simp, fun _ => rfl⟩
              simp only [hltb, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                hk1, huK]
      · have haf : active = false := Bool.eq_false_iff.mpr hact
        constructor
        · intro hr0
          have hk1 : k + 1 = Q := by omega
          simp only [haf, Bool.false_eq_true, ↓reduceIte, hk1, huI, hiteB]
          cases allOk <;> simp
        · intro hrne
          have hk1 : k + 1 ≠ Q := by omega
          refine ⟨true, curHist, ?_, fun h _ => absurd h (by simp [haf]), by simp, by simp,
            fun h => absurd h (by simp [haf])⟩
          simp only [haf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1, huK]
    cases r with
    | zero =>
      refine ⟨hist ++ [A qA], by rw [hfoldStep]; exact hstep0.1 rfl, ?_⟩
      rw [hrunStep]; congr 1; omega
    | succ r' =>
      obtain ⟨stp', hst', hst1, htr', hlk', hlb', hrunEq'⟩ := hstep0.2 (Nat.succ_ne_zero r')
      obtain ⟨hist', hfold', hrun'⟩ := ih (k + 1) hst' stp' allOk (by omega) (Nat.succ_pos _)
        htr' hlk' hlb' V (hist ++ [A qA]) hVNq (by rw [hfoldStep, hst1]) tRem (by omega)
      refine ⟨hist', ?_, ?_⟩
      · rw [hfold']
        cases hact : active with
        | false => rfl
        | true => rw [hrunEq' hact]
      · rw [hrunStep, hrun']; congr 1; omega

-- Top-level syntactic checker for `censusLang M K` factored with `.ofEq` to keep `whnf` fast.
private def mkCensusChkSyn (M : ParOracleFnProg) : PolyDetProg :=
  let zwP : PolyDetProg := PolyDetProg.fst .id
  let zP : PolyDetProg := PolyDetProg.fst zwP
  let witP : PolyDetProg := PolyDetProg.snd zwP
  let xP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd zP)
  let kP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd zP)
  let maskP : PolyDetProg := PolyDetProg.fst witP
  let qListP : PolyDetProg := PolyDetProg.comp M.qgen xP
  let chkTagF : PolyDetProg :=
    PolyDetProg.eq zP
      (PolyDetProg.pair (.const [false]) (PolyDetProg.pair xP (PolyDetProg.comp PolyDetProg.lenUnary kP)))
  let chkTagT : PolyDetProg :=
    PolyDetProg.eq zP
      (PolyDetProg.pair (.const [true]) (PolyDetProg.pair xP (PolyDetProg.comp PolyDetProg.lenUnary kP)))
  let chkZ : PolyDetProg := PolyDetProg.orBool chkTagF chkTagT
  let chkHasQ : PolyDetProg := PolyDetProg.tryElse (PolyDetProg.comp (.const [true]) qListP) (.const [false])
  let chkMLen : PolyDetProg :=
    PolyDetProg.tryElse (PolyDetProg.eqLen maskP (PolyDetProg.comp listLenUnaryProg qListP)) (.const [false])
  let chkCnt : PolyDetProg := PolyDetProg.leLen kP (PolyDetProg.comp countTrueUnaryProg maskP)
  let chkPost : PolyDetProg :=
    PolyDetProg.cond chkTagT
      (PolyDetProg.tryElse (PolyDetProg.eq (PolyDetProg.comp M.post (PolyDetProg.pair xP maskP)) (.const [true]))
        (.const [false]))
      (.const [true])
  (PolyDetProg.andBool chkZ (PolyDetProg.andBool chkHasQ
    (PolyDetProg.andBool chkMLen (PolyDetProg.andBool chkCnt chkPost)))).ofEq
    (fun u =>
      let z := fstWord (fstWord u); let wit := sndWord (fstWord u)
      let x := fstWord (sndWord z); let kU := sndWord (sndWord z); let mask := fstWord wit
      let p1 := decide (z = pairWord [false] (pairWord x (unaryOfNat kU.length)) ∨
        z = pairWord [true] (pairWord x (unaryOfNat kU.length)))
      let p2 := match M.qgen.eval x with
        | none => false
        | some w => decide (mask.length = (decodeWordList w).length)
      let p3 := decide (kU.length ≤ mask.count true)
      let p4 := if z = pairWord [true] (pairWord x (unaryOfNat kU.length)) then
        match M.post.eval (pairWord x mask) with | some y => decide (y = [true]) | none => false
        else true
      some [p1 && p2 && p3 && p4])
    (fun u => by
      set z := fstWord (fstWord u); set wit := sndWord (fstWord u)
      set x := fstWord (sndWord z); set kU := sndWord (sndWord z); set mask := fstWord wit
      have hZ : chkZ.eval u = some [decide (z = pairWord [false] (pairWord x (unaryOfNat kU.length)) ∨
          z = pairWord [true] (pairWord x (unaryOfNat kU.length)))] := by
        simp only [chkZ, chkTagF, chkTagT, zP, xP, kP, zwP, PolyDetProg.orBool_eval,
          PolyDetProg.eq_eval, PolyDetProg.pair_eval, PolyDetProg.comp_eval, PolyDetProg.lenUnary_eval,
          PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
          Option.map_some, Option.bind_some]
        change (match some [decide (z = pairWord [false] (pairWord x (unaryOfNat kU.length)))] with
          | none => none | some (true :: _) => some [true]
          | some _ => match some [decide (z = pairWord [true] (pairWord x (unaryOfNat kU.length)))] with
            | none => none | some (true :: _) => some [true] | some _ => some [false]) = _
        by_cases h0 : z = pairWord [false] (pairWord x (unaryOfNat kU.length))
        · simp [h0]
        · by_cases h1 : z = pairWord [true] (pairWord x (unaryOfNat kU.length))
          · simp only [h1, decide_true, or_true]
            cases decide (pairWord [true] (pairWord x (unaryOfNat kU.length)) =
              pairWord [false] (pairWord x (unaryOfNat kU.length))) <;> rfl
          · simp [h0, h1]
      have hHasQ : chkHasQ.eval u = some [match M.qgen.eval x with | none => false | some _ => true] := by
        simp only [chkHasQ, qListP, xP, zP, zwP, PolyDetProg.tryElse_eval, PolyDetProg.comp_eval,
          PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
          Option.map_some, Option.bind_some]
        cases M.qgen.eval x <;> rfl
      have hMLen : chkMLen.eval u =
          some [match M.qgen.eval x with
            | none => false | some w => decide (mask.length = (decodeWordList w).length)] := by
        simp only [chkMLen, maskP, qListP, xP, zP, witP, zwP, PolyDetProg.tryElse_eval,
          PolyDetProg.eqLen_eval, PolyDetProg.comp_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval,
          PolyDetProg.id_eval, PolyDetProg.const_eval, Option.map_some, Option.bind_some]
        cases M.qgen.eval x with
        | none => rfl
        | some w =>
          have hl : listLenUnaryProg.eval w = some (unaryOfNat (decodeWordList w).length) := rfl
          simp only [Option.bind_some, hl, unaryOfNat_length]; rfl
      have hCnt : chkCnt.eval u = some [decide (kU.length ≤ mask.count true)] := by
        simp only [chkCnt, kP, maskP, zP, witP, zwP, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
          PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some,
          Option.bind_some]
        have hc : countTrueUnaryProg.eval mask = some (unaryOfNat (mask.count true)) := rfl
        rw [hc]; simp only [unaryOfNat_length]; rfl
      have hPost : chkPost.eval u = some [if z = pairWord [true] (pairWord x (unaryOfNat kU.length)) then
          match M.post.eval (pairWord x mask) with | some y => decide (y = [true]) | none => false
          else true] := by
        simp only [chkPost, chkTagT, xP, kP, zP, maskP, witP, zwP, PolyDetProg.cond_eval,
          PolyDetProg.tryElse_eval, PolyDetProg.eq_eval, PolyDetProg.comp_eval, PolyDetProg.pair_eval,
          PolyDetProg.lenUnary_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
          PolyDetProg.const_eval, Option.map_some, Option.bind_some]
        change (match some [decide (z = pairWord [true] (pairWord x (unaryOfNat kU.length)))] with
          | none => none
          | some (true :: _) => match (match M.post.eval (pairWord x mask), some [true] with
            | some u1, some v1 => some [decide (u1 = v1)] | _, _ => none) with
            | some y => some y | none => some [false]
          | some _ => some [true]) = _
        by_cases h1 : z = pairWord [true] (pairWord x (unaryOfNat kU.length))
        · simp only [h1, decide_true, ↓reduceIte]
          cases M.post.eval (pairWord x mask) <;> rfl
        · simp only [h1, decide_false, ↓reduceIte]
      have hAndB : ∀ (P Q : PolyDetProg) (a b : Bool),
          P.eval u = some [a] → Q.eval u = some [b] →
          (PolyDetProg.andBool P Q).eval u = some [a && b] := fun P Q a b hP hQ => by
        simp only [PolyDetProg.andBool_eval, hP, hQ]
        cases a <;> cases b <;> rfl
      have h45 := hAndB chkCnt chkPost _ _ hCnt hPost
      have h345 := hAndB chkMLen (PolyDetProg.andBool chkCnt chkPost) _ _ hMLen h45
      have h2345 := hAndB chkHasQ (PolyDetProg.andBool chkMLen (PolyDetProg.andBool chkCnt chkPost)) _ _ hHasQ h345
      have hAll := hAndB chkZ (PolyDetProg.andBool chkHasQ
        (PolyDetProg.andBool chkMLen (PolyDetProg.andBool chkCnt chkPost))) _ _ hZ h2345
      rw [hAll]
      congr 1; congr 1
      cases M.qgen.eval x <;> (simp [Bool.and_assoc]; try rfl))

private theorem mkCensusChkSyn_iff (M : ParOracleFnProg) (z wit hist : Word) :
    (mkCensusChkSyn M).eval (pairWord (pairWord z wit) hist) = some [true] ↔
      ∃ (tag : Bool) (x w : Word) (k : ℕ),
        z = pairWord [tag] (pairWord x (unaryOfNat k)) ∧
        M.qgen.eval x = some w ∧
        (fstWord wit).length = (decodeWordList w).length ∧
        k ≤ (fstWord wit).count true ∧
        (tag = true → M.post.eval (pairWord x (fstWord wit)) = some [true]) := by
  unfold mkCensusChkSyn
  simp only [PolyDetProg.ofEq_eval, fstWord_pairWord, sndWord_pairWord, Option.some.injEq,
    List.cons.injEq, and_true, Bool.and_eq_true, decide_eq_true_eq]
  set x := fstWord (sndWord z); set kU := sndWord (sndWord z); set mask := fstWord wit
  constructor
  · rintro ⟨⟨⟨hz | hz, hml⟩, hkc⟩, hpo⟩
    · cases hq : M.qgen.eval x with
      | none => rw [hq] at hml; cases hml
      | some w =>
        rw [hq] at hml; simp only [decide_eq_true_eq] at hml
        exact ⟨false, x, w, kU.length, hz, hq, hml, hkc, fun hf => by cases hf⟩
    · cases hq : M.qgen.eval x with
      | none => rw [hq] at hml; cases hml
      | some w =>
        rw [hq] at hml; simp only [decide_eq_true_eq] at hml
        simp only [hz, ↓reduceIte] at hpo
        cases hp : M.post.eval (pairWord x mask) with
        | none => rw [hp] at hpo; cases hpo
        | some y =>
          rw [hp] at hpo; simp only [decide_eq_true_eq] at hpo; subst hpo
          exact ⟨true, x, w, kU.length, hz, hq, hml, hkc, fun _ => hp⟩
  · rintro ⟨tag, x', w, k, rfl, hqg, hml, hkc, hpo⟩
    have hx' : x = x' := by simp [x]
    have hk' : kU.length = k := by simp [kU]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · cases tag <;> simp [hx', hk']
    · rw [hx', hqg]; simp [hml]
    · rw [hk']; exact hkc
    · cases tag with
      | false =>
        have hne : ¬pairWord [false] (pairWord x' (unaryOfNat k)) =
            pairWord [true] (pairWord x (unaryOfNat kU.length)) := by
          intro h; have := (pairWord_inj h).1; cases this
        simp [hne]
      | true =>
        have heq : pairWord [true] (pairWord x' (unaryOfNat k)) =
            pairWord [true] (pairWord x (unaryOfNat kU.length)) := by simp [hx', hk']
        simp [heq, hx', hpo rfl]

/-- Every Hemachandra–Wagner census language `censusLang M K` for `K ∈ NP^A` lies in `NP^A`. -/
theorem censusLang_inNPOracle (A : Oracle) (M : ParOracleFnProg) (K : Lang)
    (hK : InNPOracle A K) : InNPOracle A (censusLang M K) := by
  rcases hK with ⟨MK, ck, dk, cwk, dwk, hMK⟩
  let cQg := M.qgen.c + 1; let dQg := max M.qgen.d 1
  let cU := 2 * cQg + 4; let dU := dQg
  let cQ := ck * (2 * cU + 1) ^ dk + ck + 1; let dQ := dk * dU
  let cSt := 4 * cQ + 20; let dSt := max dQ 1
  let stepP : PolyDetProg := mkCensusBlockStep M MK ck dk cwk dwk cQ dQ
  let initSt : Word := pairWord [] (pairWord [] (pairWord [false] (pairWord [] [true])))
  let stateLoop : PolyDetProg :=
    PolyDetProg.guardedFoldBits (.const initSt) stepP cSt dSt (fun ctx _ h => by
      simp only [PolyDetProg.const_eval, Option.some.injEq] at h; subst h
      have h1 : 1 ≤ (ctx.length + 1) ^ dSt := Nat.one_le_pow _ _ (Nat.succ_pos _)
      simp only [initSt, pairWord_length, List.length_nil, List.length_singleton]
      unfold cSt polyBound; nlinarith)
  -- `stateP` on `pairWord zw hist` folds `hist` over `zw`.
  let stateP : PolyDetProg :=
    PolyDetProg.comp stateLoop (PolyDetProg.pair (PolyDetProg.snd .id) (PolyDetProg.fst .id))
  let nextQP : PolyDetProg := mkCensusNextQuery M MK ck dk stateP
  let maskP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd (PolyDetProg.fst .id))
  let chkSyn : PolyDetProg := mkCensusChkSyn M
  let finOkP : PolyDetProg :=
    PolyDetProg.andBool chkSyn
      (PolyDetProg.andBool (PolyDetProg.eqLen (PolyDetProg.fst stateP) maskP)
        (PolyDetProg.eq (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd (PolyDetProg.snd stateP)))) (.const [true])))
  let V : OracleFnProg := ⟨nextQP, finOkP⟩
  -- Query budget of `V`: `m * Q ≤ polyBound (4 * cQ) (1 + dQ) zw.length`.
  let cV := 4 * cQ; let dV := 1 + dQ
  -- Witness length bound: `mask` has length `m ≤ polyBound cQg dQg z.length`,
  -- each `v_i` has length `≤ polyBound cW dW z.length`.
  let cW := cwk * (2 * cQg + 1) ^ dwk + cwk; let dW := dwk * dQg
  let cwTot := 2 * cQg + 4 * cQg * (2 * cW + 3) + 2; let dwTot := max dQg (dQg + dW)
  have hQpos : ∀ n, 0 < polyBound cQ dQ n := fun n => by unfold cQ polyBound; omega
  have hStateEval : ∀ (zw hist : Word),
      stateP.eval (pairWord zw hist) =
        some (hist.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk
          (polyBound cQ dQ zw.length) zw s b) initSt) := fun zw hist => by
    simp only [stateP, PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval,
      PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
      fstWord_pairWord, sndWord_pairWord]
    rw [PolyDetProg.guardedFoldBits_eq _ stepP cSt dSt _ hist zw initSt rfl]
    · exact foldBitsEval_censusStep_eq M MK ck dk cwk dwk cQ dQ zw hist initSt
    · intro pref _ a _ hfe
      rw [foldBitsEval_censusStep_eq] at hfe; cases hfe
      obtain ⟨idx', stp', cur', sb', ok', heq, hi', hc', hs'⟩ :=
        censusBlockStepFn_len M MK ck dk cwk dwk (polyBound cQ dQ zw.length) (hQpos zw.length) zw
          pref [] [] [] false true (by simp) (by simp) (hQpos zw.length)
      rw [heq]
      have hmask : (fstWord (sndWord zw)).length ≤ zw.length :=
        le_trans (fstWord_length_le _) (sndWord_length_le _)
      have hQle : polyBound cQ dQ zw.length ≤ polyBound cQ dSt zw.length :=
        polyBound_mono le_rfl (le_max_left _ _) le_rfl
      have hzw : zw.length ≤ polyBound 1 dSt zw.length :=
        le_trans (by have := linear_le_polyBound 1 0 zw.length; simpa using this)
          (polyBound_mono le_rfl (le_max_right _ _) le_rfl)
      have hpow : 1 ≤ (zw.length + 1) ^ dSt := Nat.one_le_pow _ _ (Nat.succ_pos _)
      simp only [pairWord_length, List.length_singleton]
      unfold polyBound at hs' hQle hzw; unfold cSt polyBound
      have hdist : (4 * cQ + 20) * (zw.length + 1) ^ dSt =
          4 * (cQ * (zw.length + 1) ^ dSt) + 20 * (zw.length + 1) ^ dSt := by ring
      omega
  have hVNq : ∀ zw hist, V.nextQuery.eval (pairWord zw hist) =
      censusNextQueryFn M MK ck dk zw
        (hist.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk
          (polyBound cQ dQ zw.length) zw s b) initSt) := fun zw hist =>
    mkCensusNextQuery_eval M MK ck dk stateP zw hist _ (hStateEval zw hist)
  -- Multi-block simulation over `i = 0, ..., mask.length`.
  have hAllBlocks : ∀ (zw qList : Word),
      M.qgen.eval (fstWord (sndWord (fstWord zw))) = some qList →
      ∀ (i : ℕ) (allOk : Bool) (hist : Word),
        i ≤ (fstWord (sndWord zw)).length →
        hist.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk
          (polyBound cQ dQ zw.length) zw s b) initSt =
          pairWord (unaryOfNat i) (pairWord [] (pairWord [false] (pairWord [] [allOk]))) →
        ∀ (totRem : ℕ),
          ((fstWord (sndWord zw)).length - i) * polyBound cQ dQ zw.length ≤ totRem →
          ∃ (histFin : Word) (finalOk : Bool),
            histFin.foldl (fun s b => censusBlockStepFn M MK ck dk cwk dwk
              (polyBound cQ dQ zw.length) zw s b) initSt =
              pairWord (unaryOfNat (fstWord (sndWord zw)).length)
                (pairWord [] (pairWord [false] (pairWord [] [finalOk]))) ∧
            (finalOk = true ↔ allOk = true ∧
              ∀ j, i ≤ j → j < (fstWord (sndWord zw)).length →
                (fstWord (sndWord zw))[j]?.getD false = true →
                let qj := (decodeWordList qList)[j]?.getD []
                let vj := (decodeWordList (sndWord (sndWord zw)))[j]?.getD []
                vj.length ≤ polyBound cwk dwk qj.length ∧
                MK.run A (pairWord qj vj) (polyBound ck dk (pairWord qj vj).length) = some [true]) ∧
            runAdaptiveAux V A zw hist totRem = V.finish.eval (pairWord zw histFin) := by
    intro zw qList hqg i
    induction hrem : ((fstWord (sndWord zw)).length - i) generalizing i with
    | zero =>
      intro allOk hist hi hFold totRem _
      have hiEq : i = (fstWord (sndWord zw)).length := by omega
      subst hiEq
      refine ⟨hist, allOk, hFold, ⟨fun h => ⟨h, fun _ h1 h2 => by omega⟩, fun h => h.1⟩, ?_⟩
      cases totRem with
      | zero => rfl
      | succ r =>
        unfold runAdaptiveAux
        rw [hVNq zw hist, hFold]
        have hnqNone : censusNextQueryFn M MK ck dk zw
            (pairWord (unaryOfNat (fstWord (sndWord zw)).length)
              (pairWord [] (pairWord [false] (pairWord [] [allOk])))) = none := by
          unfold censusNextQueryFn; simp
        rw [hnqNone]
    | succ r ih =>
      intro allOk hist hi hFold totRem hle
      have hilt : i < (fstWord (sndWord zw)).length := by omega
      set qItem := (decodeWordList qList)[i]?.getD []
      set vItem := (decodeWordList (sndWord (sndWord zw)))[i]?.getD []
      have hbLt : polyBound ck dk (pairWord qItem vItem).length < polyBound cQ dQ zw.length := by
        have hqLen : qItem.length ≤ polyBound cQg dQg zw.length := by
          have hxLe : (fstWord (sndWord (fstWord zw))).length ≤ zw.length :=
            le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le _))
          have h1 : qItem.length ≤ qList.length := by
            dsimp only [qItem]
            cases hget : (decodeWordList qList)[i]? with
            | none => simp
            | some q0 =>
              have hmem : q0 ∈ decodeWordList qList := List.mem_of_getElem? hget
              exact mem_decodeWordList_length_le hmem
          exact le_trans h1 (le_trans (M.qgen.output_len_poly _ qList hqg)
            (polyBound_mono_n _ _ hxLe))
        have hvLen : vItem.length ≤ zw.length := by
          have h1 : vItem.length ≤ (sndWord (sndWord zw)).length := by
            dsimp only [vItem]
            cases hget : (decodeWordList (sndWord (sndWord zw)))[i]? with
            | none => simp
            | some v0 => exact mem_decodeWordList_length_le (List.mem_of_getElem? hget)
          exact le_trans h1 (le_trans (sndWord_length_le _) (sndWord_length_le _))
        have huLen : (pairWord qItem vItem).length ≤ polyBound cU dU zw.length := by
          rw [pairWord_length]
          have hzw : zw.length + 2 ≤ polyBound 4 dU zw.length :=
            le_trans (by have := linear_le_polyBound 1 2 zw.length; simpa using this)
              (polyBound_mono (by omega) (le_max_right _ _) le_rfl)
          unfold dU polyBound at hqLen hzw ⊢; unfold cU
          have hdist : (2 * cQg + 4) * (zw.length + 1) ^ dQg =
              2 * (cQg * (zw.length + 1) ^ dQg) + 4 * (zw.length + 1) ^ dQg := by ring
          omega
        have hcomp := le_trans (polyBound_mono_n ck dk huLen) (polyBound_comp_le ck dk cU dU zw.length)
        have hadd := polyBound_add_const_le (ck * (2 * cU + 1) ^ dk + ck) (dk * dU) 1 zw.length
        unfold cQ dQ
        omega
      have htotGe : polyBound cQ dQ zw.length ≤ totRem := by
        have h1 : 1 * polyBound cQ dQ zw.length ≤ (r + 1) * polyBound cQ dQ zw.length :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨hist1, hFold1, hRun1⟩ :=
        runAdaptiveAux_block_sim M MK A ck dk cwk dwk (polyBound cQ dQ zw.length) zw qList hqg
          i hilt qItem vItem rfl rfl hbLt (polyBound cQ dQ zw.length) 0 [] false allOk
          (by omega) (hQpos _) (by simp) (by simp) (by simp) V hist (hVNq zw) hFold totRem htotGe
      set nextOk := allOk && (if (fstWord (sndWord zw))[i]?.getD false then
        decide (vItem.length ≤ polyBound cwk dwk qItem.length) &&
        decide (runAdaptiveAux MK A (pairWord qItem vItem) []
          (polyBound ck dk (pairWord qItem vItem).length - 0) = some [true])
      else true)
      have hrem1 : r * polyBound cQ dQ zw.length ≤ totRem - polyBound cQ dQ zw.length := by
        have hmul : (r + 1) * polyBound cQ dQ zw.length =
            r * polyBound cQ dQ zw.length + polyBound cQ dQ zw.length := by ring
        omega
      obtain ⟨histFin, finalOk, hFoldFin, hOkIff, hRunFin⟩ :=
        ih (i + 1) (by omega) nextOk hist1 (by omega) hFold1 (totRem - polyBound cQ dQ zw.length) hrem1
      refine ⟨histFin, finalOk, hFoldFin, ?_, by rw [hRun1, hRunFin]⟩
      rw [hOkIff]
      constructor
      · rintro ⟨hnOk, hrest⟩
        have hall : allOk = true := by dsimp only [nextOk] at hnOk; simp at hnOk; exact hnOk.1
        refine ⟨hall, fun j hj1 hj2 hjact => ?_⟩
        by_cases hjeq : j = i
        · subst hjeq
          dsimp only [nextOk] at hnOk
          simp only [hall, Bool.true_and, hjact, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            Nat.sub_zero] at hnOk
          exact hnOk
        · exact hrest j (by omega) hj2 hjact
      · rintro ⟨hall, hallJ⟩
        refine ⟨?_, fun j hj1 hj2 hjact => hallJ j (by omega) hj2 hjact⟩
        dsimp only [nextOk]
        cases hact : (fstWord (sndWord zw))[i]?.getD false with
        | false => simp [hall]
        | true =>
          have hiOk := hallJ i le_rfl hilt hact
          simp only [hall, Bool.true_and, ↓reduceIte, Nat.sub_zero, Bool.and_eq_true,
            decide_eq_true_eq]
          exact hiOk
  refine ⟨V, cV, dV, cwTot, dwTot, fun z => ?_⟩
  constructor
  · rintro ⟨tag, x, w, mask, k, rfl, hqg, hml, hkc, hKall, hpost⟩
    -- Build witness list `vs` of length `mask.length` with `K`-witnesses at `mask[i] = true`.
    have hexW : ∀ i : Fin mask.length, ∃ v : Word,
        (mask[i.1]? = some true →
          ∃ q, (decodeWordList w)[i.1]? = some q ∧
            v.length ≤ polyBound cwk dwk q.length ∧
            MK.run A (pairWord q v) (polyBound ck dk (pairWord q v).length) = some [true]) ∧
        v.length ≤ polyBound cW dW (pairWord [tag] (pairWord x (unaryOfNat k))).length := by
      intro i
      by_cases hm : mask[i.1]? = some true
      · obtain ⟨q, hqGet, hKq⟩ := hKall i.1 hm
        obtain ⟨v, hvLen, hvAcc⟩ := (hMK q).mp hKq
        have hqMem : q ∈ decodeWordList w := List.mem_of_getElem? hqGet
        have hqLe : q.length ≤ polyBound cQg dQg (pairWord [tag] (pairWord x (unaryOfNat k))).length :=
          le_trans (mem_decodeWordList_length_le hqMem) (le_trans (M.qgen.output_len_poly x w hqg)
            (polyBound_mono_n _ _ (by simp [pairWord_length]; omega)))
        have hvB : v.length ≤ polyBound cW dW (pairWord [tag] (pairWord x (unaryOfNat k))).length :=
          le_trans hvLen (le_trans (polyBound_mono_n cwk dwk hqLe) (polyBound_comp_le cwk dwk cQg dQg _))
        exact ⟨v, fun _ => ⟨q, hqGet, hvLen, hvAcc⟩, hvB⟩
      · exact ⟨[], fun h => absurd h hm, Nat.zero_le _⟩
    choose fW hfW using hexW
    let vs : List Word := List.ofFn fW
    let wit : Word := pairWord mask (encodeWordList vs)
    have hvsLen : vs.length = mask.length := by simp [vs]
    have hwitLen : wit.length ≤ polyBound cwTot dwTot (pairWord [tag] (pairWord x (unaryOfNat k))).length := by
      set z0 := pairWord [tag] (pairWord x (unaryOfNat k))
      have hmLen : mask.length ≤ polyBound cQg dQg z0.length := by
        rw [hml]
        exact le_trans (decodeWordList_length_le w) (le_trans (M.qgen.output_len_poly x w hqg)
          (polyBound_mono_n _ _ (by simp [z0, pairWord_length]; omega)))
      have henc := encodeWordList_length_le vs (polyBound cW dW z0.length) (fun v hv => by
        rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩; exact (hfW i).2)
      rw [hvsLen] at henc
      have h2 : 2 * polyBound cW dW z0.length + 3 ≤ polyBound (2 * cW + 3) dW z0.length := by
        have h1 : 1 ≤ (z0.length + 1) ^ dW := Nat.one_le_pow _ _ (Nat.succ_pos _)
        unfold polyBound
        have : (2 * cW + 3) * (z0.length + 1) ^ dW =
            2 * (cW * (z0.length + 1) ^ dW) + 3 * (z0.length + 1) ^ dW := by ring
        omega
      have hmul := le_trans (Nat.mul_le_mul hmLen h2) (polyBound_mul_le cQg dQg (2 * cW + 3) dW z0.length)
      have hc1 : polyBound cQg dQg z0.length ≤ polyBound cQg dwTot z0.length :=
        polyBound_mono le_rfl (le_max_left _ _) le_rfl
      have hc2 : polyBound (4 * cQg * (2 * cW + 3)) (dQg + dW) z0.length ≤
          polyBound (4 * cQg * (2 * cW + 3)) dwTot z0.length :=
        polyBound_mono le_rfl (le_max_right _ _) le_rfl
      have h1 : 1 ≤ (z0.length + 1) ^ dwTot := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [wit]; rw [pairWord_length]
      unfold polyBound at henc hmLen hmul hc1 hc2; unfold cwTot polyBound
      have hdist : (2 * cQg + 4 * cQg * (2 * cW + 3) + 2) * (z0.length + 1) ^ dwTot =
          2 * (cQg * (z0.length + 1) ^ dwTot) + (4 * cQg * (2 * cW + 3)) * (z0.length + 1) ^ dwTot +
          2 * (z0.length + 1) ^ dwTot := by ring
      omega
    refine ⟨wit, hwitLen, ?_⟩
    set z0 := pairWord [tag] (pairWord x (unaryOfNat k))
    set zw := pairWord z0 wit
    have hbud : mask.length * polyBound cQ dQ zw.length ≤ polyBound cV dV zw.length := by
      have hmLe : mask.length ≤ polyBound 1 1 zw.length := by
        have h1 : mask.length ≤ zw.length := by simp [zw, wit, pairWord_length]; omega
        have h2 : zw.length ≤ polyBound 1 1 zw.length := by
          have := linear_le_polyBound 1 0 zw.length; simpa using this
        omega
      have hmul := le_trans (Nat.mul_le_mul_right _ hmLe) (polyBound_mul_le 1 1 cQ dQ zw.length)
      simpa [cV, dV] using hmul
    obtain ⟨histFin, finalOk, hFoldFin, hOkIff, hRunFin⟩ :=
      hAllBlocks zw w (by simpa [zw, z0] using hqg) 0 true [] (Nat.zero_le _) rfl
        (polyBound cV dV zw.length) (by simpa [zw, wit] using hbud)
    have hfinT : finalOk = true := hOkIff.mpr ⟨rfl, fun j _ hj hjact => by
      have hj' : j < mask.length := by simpa [zw, wit] using hj
      have hmT : mask[j]? = some true := by
        simp only [zw, wit, fstWord_pairWord, sndWord_pairWord] at hjact
        rw [List.getElem?_eq_getElem hj'] at hjact ⊢
        simpa using hjact
      obtain ⟨q, hqGet, hvLen, hvAcc⟩ := (hfW ⟨j, hj'⟩).1 hmT
      have hqEq : (decodeWordList w)[j]?.getD [] = q := by rw [hqGet]; rfl
      have hvEq : (decodeWordList (sndWord (sndWord zw)))[j]?.getD [] = fW ⟨j, hj'⟩ := by
        simp only [zw, wit, vs, sndWord_pairWord, decodeWordList_encodeWordList,
          List.getElem?_ofFn, hj', ↓reduceDIte, Option.getD_some]
      rw [hqEq, hvEq]; exact ⟨hvLen, hvAcc⟩⟩
    unfold OracleFnProg.run; rw [hRunFin]
    have hSynT : chkSyn.eval (pairWord zw histFin) = some [true] :=
      (mkCensusChkSyn_iff M z0 wit histFin).mpr ⟨tag, x, w, k, rfl, hqg, by simpa [wit] using hml,
        by simpa [wit] using hkc, by simpa [wit] using hpost⟩
    simp only [V, finOkP, maskP, PolyDetProg.andBool_eval, PolyDetProg.eqLen_eval, PolyDetProg.eq_eval,
      PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
      Option.map_some, hSynT, hStateEval zw histFin, hFoldFin, hfinT, fstWord_pairWord,
      sndWord_pairWord, unaryOfNat_length, decide_true]
  · rintro ⟨wit, _, hAcc⟩
    set zw := pairWord z wit
    have hsynMain : ∃ (tag : Bool) (x w : Word) (k : ℕ),
        z = pairWord [tag] (pairWord x (unaryOfNat k)) ∧
        M.qgen.eval x = some w ∧ (fstWord wit).length = (decodeWordList w).length ∧
        k ≤ (fstWord wit).count true ∧
        (tag = true → M.post.eval (pairWord x (fstWord wit)) = some [true]) := by
      have hgen : ∀ (r : ℕ) (h0 : Word), ∃ hf, runAdaptiveAux V A zw h0 r = V.finish.eval (pairWord zw hf) := by
        intro r; induction r with
        | zero => intro h0; exact ⟨h0, rfl⟩
        | succ r' ihr =>
          intro h0; unfold runAdaptiveAux
          cases V.nextQuery.eval (pairWord zw h0) with
          | none => exact ⟨h0, rfl⟩
          | some q => exact ihr (h0 ++ [A q])
      obtain ⟨hf, hrf⟩ := hgen (polyBound cV dV zw.length) []
      unfold OracleFnProg.run at hAcc; rw [hrf] at hAcc
      have hsynT : chkSyn.eval (pairWord zw hf) = some [true] := by
        simp only [V, finOkP, PolyDetProg.andBool_eval] at hAcc
        have hval : ∃ b : Bool, chkSyn.eval (pairWord zw hf) = some [b] := ⟨_, rfl⟩
        rcases hval with ⟨b, hb⟩
        rw [hb] at hAcc
        cases b with
        | false => cases hAcc
        | true => exact hb
      exact (mkCensusChkSyn_iff M z wit hf).mp hsynT
    rcases hsynMain with ⟨tag, x, w, k, rfl, hqg, hml, hkc, hpost⟩
    have hbud : (fstWord wit).length * polyBound cQ dQ zw.length ≤ polyBound cV dV zw.length := by
      have hmLe : (fstWord wit).length ≤ polyBound 1 1 zw.length := by
        have h1 : (fstWord wit).length ≤ zw.length := by
          have := fstWord_length_le wit; simp [zw, pairWord_length]; omega
        have h2 : zw.length ≤ polyBound 1 1 zw.length := by
          have := linear_le_polyBound 1 0 zw.length; simpa using this
        omega
      have hmul := le_trans (Nat.mul_le_mul_right _ hmLe) (polyBound_mul_le 1 1 cQ dQ zw.length)
      simpa [cV, dV] using hmul
    obtain ⟨histFin, finalOk, hFoldFin, hOkIff, hRunFin⟩ :=
      hAllBlocks zw w (by simpa [zw] using hqg) 0 true [] (Nat.zero_le _) rfl
        (polyBound cV dV zw.length) (by simpa [zw] using hbud)
    unfold OracleFnProg.run at hAcc; rw [hRunFin] at hAcc
    have hfinT : finalOk = true := by
      simp only [V, finOkP, maskP, PolyDetProg.andBool_eval, PolyDetProg.eqLen_eval, PolyDetProg.eq_eval,
        PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
        Option.map_some, hStateEval zw histFin, hFoldFin, fstWord_pairWord, sndWord_pairWord,
        unaryOfNat_length, decide_true] at hAcc
      cases finalOk with
      | true => rfl
      | false =>
        cases hcs : chkSyn.eval (pairWord zw histFin) with
        | none => rw [hcs] at hAcc; cases hAcc
        | some u =>
          cases u with
          | nil => rw [hcs] at hAcc; cases hAcc
          | cons b _ => cases b <;> (rw [hcs] at hAcc; cases hAcc)
    obtain ⟨_, hAllOk⟩ := hOkIff.mp hfinT
    refine ⟨tag, x, w, fstWord wit, k, rfl, hqg, hml, hkc, fun i hmi => ?_, hpost⟩
    have hilt : i < (fstWord wit).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hmi; cases hmi
    have hiq : i < (decodeWordList w).length := by omega
    have hjact : (fstWord (sndWord zw))[i]?.getD false = true := by
      simp [zw, hmi]
    obtain ⟨hvLen, hvAcc⟩ := hAllOk i (Nat.zero_le _) (by simpa [zw] using hilt) hjact
    refine ⟨(decodeWordList w)[i]'hiq, List.getElem?_eq_getElem hiq, (hMK _).mpr ?_⟩
    have hqEq : (decodeWordList w)[i]?.getD [] = (decodeWordList w)[i]'hiq := by
      rw [List.getElem?_eq_getElem hiq]; rfl
    rw [hqEq] at hvLen hvAcc
    exact ⟨(decodeWordList (sndWord (sndWord zw)))[i]?.getD [], hvLen, hvAcc⟩

-- Binary-search state step for `rel_pparnp_eq_plognp`.
private def bsearchStepFn (b : Bool) (st : Word) : Word :=
  let phase := fstWord st
  let lo := fstWord (sndWord st)
  let hi := sndWord (sndWord st)
  if phase = [] then
    if lo.length + 1 < hi.length then
      let mid := unaryOfNat ((lo.length + hi.length) / 2)
      if b then pairWord [] (pairWord mid hi)
      else pairWord [] (pairWord lo mid)
    else pairWord [true] (pairWord [b] [])
  else st

private def bsearchStateProg (mProg : PolyDetProg) : PolyDetProg :=
  let bP : PolyDetProg := PolyDetProg.fst .id
  let stP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd .id)
  let phaseP : PolyDetProg := PolyDetProg.fst stP
  let loP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd stP)
  let hiP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd stP)
  let midP : PolyDetProg := PolyDetProg.comp PolyDetProg.halfUnary (PolyDetProg.append loP hiP)
  let hasGap : PolyDetProg := PolyDetProg.leLen (PolyDetProg.cons true (PolyDetProg.cons true loP)) hiP
  let bSingle : PolyDetProg := PolyDetProg.cond bP (.const [true]) (.const [false])
  let step : PolyDetProg :=
    (PolyDetProg.cond (PolyDetProg.eq phaseP (.const []))
      (PolyDetProg.cond hasGap
        (PolyDetProg.cond bP (PolyDetProg.pair (.const []) (PolyDetProg.pair midP hiP))
          (PolyDetProg.pair (.const []) (PolyDetProg.pair loP midP)))
        (PolyDetProg.pair (.const [true]) (PolyDetProg.pair bSingle (.const []))))
      stP).ofEq
      (fun u => some (bsearchStepFn (match fstWord u with | true :: _ => true | _ => false) (fstWord (sndWord u))))
      (fun u => by
        simp only [PolyDetProg.cond_eval, PolyDetProg.eq_eval, hasGap, midP, bSingle, phaseP, loP,
          hiP, stP, bP, PolyDetProg.leLen_eval, PolyDetProg.comp_eval, PolyDetProg.halfUnary_eval,
          PolyDetProg.append_eval, PolyDetProg.pair_eval, PolyDetProg.cons_eval,
          PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
          Option.map_some, Option.bind_some, List.length_cons, List.length_append, bsearchStepFn]
        by_cases hp : fstWord (fstWord (sndWord u)) = []
        · rw [decide_eq_true hp]; simp only [hp, ↓reduceIte]
          have hgap : (fstWord (sndWord (fstWord (sndWord u)))).length + 2 ≤
              (sndWord (sndWord (fstWord (sndWord u)))).length ↔
              (fstWord (sndWord (fstWord (sndWord u)))).length + 1 <
              (sndWord (sndWord (fstWord (sndWord u)))).length := by omega
          by_cases hg : (fstWord (sndWord (fstWord (sndWord u)))).length + 2 ≤
              (sndWord (sndWord (fstWord (sndWord u)))).length
          · have hg' : (fstWord (sndWord (fstWord (sndWord u)))).length + 1 <
                (sndWord (sndWord (fstWord (sndWord u)))).length := hgap.mp hg
            rw [decide_eq_true hg]; simp only [hg', ↓reduceIte]
            cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl
          · have hg' : ¬(fstWord (sndWord (fstWord (sndWord u)))).length + 1 <
                (sndWord (sndWord (fstWord (sndWord u)))).length := hgap.not.mp hg
            rw [decide_eq_false hg]; simp only [hg', ↓reduceIte]
            cases fstWord u with | nil => rfl | cons b _ => cases b <;> rfl
        · rw [decide_eq_false hp]; simp only [hp, ↓reduceIte])
  let initP : PolyDetProg :=
    PolyDetProg.pair (.const []) (PolyDetProg.pair (.const []) (PolyDetProg.cons true mProg))
  let cCap := 4 * (mProg.c + 1) + 16; let dCap := max mProg.d 1
  let loop : PolyDetProg :=
    PolyDetProg.guardedFoldBits initP step cCap dCap (fun ctx acc₀ h => by
      simp only [initP, PolyDetProg.pair_eval, PolyDetProg.const_eval, PolyDetProg.cons_eval] at h
      cases hm : mProg.eval ctx with
      | none => rw [hm] at h; cases h
      | some mv =>
        rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hmv := mProg.output_len_poly ctx mv hm
        have h1 : 1 ≤ (ctx.length + 1) ^ dCap := Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [pairWord_length, List.length_nil, List.length_cons]
        unfold polyBound at hmv; unfold cCap dCap polyBound
        have hdist : (4 * (mProg.c + 1) + 16) * (ctx.length + 1) ^ max mProg.d 1 =
            4 * ((mProg.c + 1) * (ctx.length + 1) ^ max mProg.d 1) + 16 * (ctx.length + 1) ^ max mProg.d 1 := by ring
        omega)
  PolyDetProg.comp loop (PolyDetProg.pair (PolyDetProg.snd .id) (PolyDetProg.fst .id))

/-- **Flagship Theorem 3B — Side-by-Side Relativizing Decision Collapse (`P_{||}^{NP^A} = P^{NP^A[O(log n)]}`):**
in the exact same concrete oracle transducer model where `PF_{||}^{NP^A} ⊄ PF^{NP^A[O(log n)]}`
holds relative to `sepOracle`, the corresponding decision classes collapse identically relative
to EVERY oracle `A : Oracle`. -/
theorem rel_pparnp_eq_plognp (A : Oracle) (L : Lang) :
    InPParNP_rel A L ↔ InPLogNP_rel A L := by
  constructor
  · -- `→`: Hemachandra–Wagner census binary search.
    rintro ⟨B, K, hK, hB, ⟨M, hM⟩⟩
    have hCenNP : InNPOracle A (censusLang M K) := censusLang_inNPOracle A M K hK
    obtain ⟨OC, hOC⟩ := exists_oracle_for (censusLang M K)
    let mProg : PolyDetProg := PolyDetProg.comp listLenUnaryProg M.qgen
    let stP : PolyDetProg := bsearchStateProg mProg
    let xP : PolyDetProg := PolyDetProg.fst .id
    let phaseP : PolyDetProg := PolyDetProg.fst stP
    let loP : PolyDetProg := PolyDetProg.fst (PolyDetProg.snd stP)
    let hiP : PolyDetProg := PolyDetProg.snd (PolyDetProg.snd stP)
    let midP : PolyDetProg := PolyDetProg.comp PolyDetProg.halfUnary (PolyDetProg.append loP hiP)
    let hasGap : PolyDetProg := PolyDetProg.leLen (PolyDetProg.cons true (PolyDetProg.cons true loP)) hiP
    let nextQ : PolyDetProg :=
      PolyDetProg.cond (PolyDetProg.eq phaseP (.const []))
        (PolyDetProg.cond hasGap
          (PolyDetProg.pair (.const [false]) (PolyDetProg.pair xP midP))
          (PolyDetProg.pair (.const [true]) (PolyDetProg.pair xP loP)))
        .undef
    let finP : PolyDetProg :=
      PolyDetProg.cond (PolyDetProg.eq phaseP (.const [true])) loP .undef
    let Mlog : OracleFnProg := ⟨nextQ, finP⟩
    let cm := M.qgen.c + 1; let dm := max M.qgen.d 1
    let cLog := dm + cm + 4
    refine ⟨OC, censusLang M K, hCenNP, hOC, ⟨Mlog, cLog, fun x y => ?_⟩⟩
    -- Extract `w` from `M.qgen.eval x` (since `M` computes total `charFn L`).
    have hqEx : ∃ w, M.qgen.eval x = some w := by
      obtain ⟨y0, hy0⟩ := charFn_isTotal L x
      have hrun := (hM x y0).mp hy0
      unfold ParOracleFnProg.run at hrun
      cases hq : M.qgen.eval x with
      | none => rw [hq] at hrun; cases hrun
      | some w => exact ⟨w, rfl⟩
    obtain ⟨w, hqg⟩ := hqEx
    set qs := decodeWordList w
    set ans := qs.map B
    set kStar := ans.count true
    have hkStarLe : kStar ≤ qs.length := by
      have : ans.count true ≤ ans.length := List.count_le_length
      simpa [ans] using this
    -- Exact characterization of `OC` on census and decision queries for `x`.
    have hOC_false : ∀ k : ℕ,
        OC (pairWord [false] (pairWord x (unaryOfNat k))) = true ↔ k ≤ kStar := by
      intro k
      rw [hOC]
      constructor
      · rintro ⟨tag, x', w', mask, k', hp, hqg', hml, hkc, hKall, _⟩
        rcases pairWord_inj hp with ⟨_, hp2⟩
        rcases pairWord_inj hp2 with ⟨rfl, hku⟩
        have hkEq : k = k' := by have := congrArg List.length hku; simpa using this
        subst hkEq
        rw [hqg] at hqg'; cases hqg'
        have himp : ∀ i, mask[i]? = some true → ans[i]? = some true := fun i hmi => by
          obtain ⟨q, hqGet, hKq⟩ := hKall i hmi
          have hBq : B q = true := (hB q).mpr hKq
          have hm : ans[i]? = (decodeWordList w)[i]?.map B := List.getElem?_map
          rw [hm, hqGet, Option.map_some, hBq]
        have ⟨hcnt, _⟩ := count_true_eq_of_imp mask ans (by simp [ans, qs, hml]) himp
        omega
      · intro hkle
        refine ⟨false, x, w, ans, k, rfl, hqg, by simp [ans, qs], hkle, fun i hai => ?_, fun h => by cases h⟩
        simp only [ans, List.getElem?_map] at hai
        cases hqGet : qs[i]? with
        | none => rw [hqGet] at hai; cases hai
        | some q =>
          rw [hqGet] at hai; simp only [Option.map_some, Option.some.injEq] at hai
          exact ⟨q, rfl, (hB q).mp hai⟩
    have hOC_true : OC (pairWord [true] (pairWord x (unaryOfNat kStar))) = true ↔ L x := by
      rw [hOC]
      constructor
      · rintro ⟨tag, x', w', mask, k', hp, hqg', hml, hkc, hKall, hpost⟩
        rcases pairWord_inj hp with ⟨htag, hp2⟩
        rcases pairWord_inj hp2 with ⟨rfl, hku⟩
        have htagT : tag = true := (List.cons.inj htag).1.symm
        have hkEq : kStar = k' := by have := congrArg List.length hku; simpa using this
        subst hkEq; rw [hqg] at hqg'; cases hqg'
        have himp : ∀ i, mask[i]? = some true → ans[i]? = some true := fun i hmi => by
          obtain ⟨q, hqGet, hKq⟩ := hKall i hmi
          have hBq : B q = true := (hB q).mpr hKq
          have hm : ans[i]? = (decodeWordList w)[i]?.map B := List.getElem?_map
          rw [hm, hqGet, Option.map_some, hBq]
        have ⟨_, hEq⟩ := count_true_eq_of_imp mask ans (by simp [ans, qs, hml]) himp
        have hmEq : mask = ans := hEq hkc
        have hpo : M.post.eval (pairWord x ans) = some [true] := hmEq ▸ hpost htagT
        have hrun : M.run B x = some [true] := by unfold ParOracleFnProg.run; rw [hqg]; exact hpo
        rcases (hM x [true]).mpr hrun with ⟨hLx, _⟩ | ⟨_, hne⟩
        · exact hLx
        · cases hne
      · intro hLx
        have hrun : M.run B x = some [true] := (hM x [true]).mp (Or.inl ⟨hLx, rfl⟩)
        unfold ParOracleFnProg.run at hrun; rw [hqg] at hrun
        refine ⟨true, x, w, ans, kStar, rfl, hqg, by simp [ans, qs], le_rfl, fun i hai => ?_, fun _ => hrun⟩
        simp only [ans, List.getElem?_map] at hai
        cases hqGet : qs[i]? with
        | none => rw [hqGet] at hai; cases hai
        | some q =>
          rw [hqGet] at hai; simp only [Option.map_some, Option.some.injEq] at hai
          exact ⟨q, rfl, (hB q).mp hai⟩
    -- Helper: `stP` evaluates `hist.foldl (fun s b => bsearchStepFn b s)` from initial interval.
    have hmEval : mProg.eval x = some (unaryOfNat qs.length) := by
      simp [mProg, hqg, qs]; rfl
    have hstEval : ∀ hist : Word,
        (∀ pref suf, hist = pref ++ suf →
          ∃ ph lo hi, pref.foldl (fun s b => bsearchStepFn b s)
              (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
            pairWord ph (pairWord lo hi) ∧ ph.length ≤ 1 ∧ lo.length ≤ qs.length + 1 ∧ hi.length ≤ qs.length + 1) →
        stP.eval (pairWord x hist) =
          some (hist.foldl (fun s b => bsearchStepFn b s)
            (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1))))) := by
      intro hist hInv
      unfold stP bsearchStateProg
      simp only [PolyDetProg.comp_eval, PolyDetProg.pair_eval, PolyDetProg.fst_eval,
        PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, Option.bind_some,
        fstWord_pairWord, sndWord_pairWord]
      have hinit : (PolyDetProg.pair (.const []) (PolyDetProg.pair (.const []) (PolyDetProg.cons true mProg))).eval x =
          some (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) := by
        simp [hmEval, unaryOfNat, List.replicate_succ]
      have hfoldEq : ∀ (it s0 : Word),
          foldBitsEval (fun u => some (bsearchStepFn (match fstWord u with | true :: _ => true | _ => false)
            (fstWord (sndWord u)))) it x s0 = some (it.foldl (fun s b => bsearchStepFn b s) s0) := by
        intro it; induction it with
        | nil => intros; rfl
        | cons b _ ih =>
          intro s0
          simp only [foldBitsEval, fstWord_pairWord, sndWord_pairWord, List.foldl_cons]
          cases b <;> exact ih _
      rw [PolyDetProg.guardedFoldBits_eq _ _ (4 * (mProg.c + 1) + 16) (max mProg.d 1) _ hist x _ hinit]
      · exact hfoldEq hist _
      · intro pref suf a hsp hfe
        have hfe' : foldBitsEval (fun u => some (bsearchStepFn (match fstWord u with | true :: _ => true | _ => false)
            (fstWord (sndWord u)))) pref x (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) = some a := hfe
        rw [hfoldEq] at hfe'; cases hfe'
        obtain ⟨ph, lo, hi, heq, hph, hlo, hhi⟩ := hInv pref suf hsp
        rw [heq]
        have hqPoly : qs.length ≤ polyBound (mProg.c + 1) (max mProg.d 1) x.length := by
          have := mProg.output_len_poly x (unaryOfNat qs.length) hmEval
          simpa using this
        have h1 : 1 ≤ (x.length + 1) ^ max mProg.d 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        simp only [pairWord_length]
        unfold polyBound at hqPoly ⊢
        have hdist : (4 * (mProg.c + 1) + 16) * (x.length + 1) ^ max mProg.d 1 =
            4 * ((mProg.c + 1) * (x.length + 1) ^ max mProg.d 1) + 16 * (x.length + 1) ^ max mProg.d 1 := by ring
        omega
    -- Binary search induction on remaining budget `rem`.
    have hbsearch : ∀ (rem lo hi : ℕ) (hist : Word),
        lo ≤ kStar → kStar < hi → hi ≤ qs.length + 1 →
        Nat.clog 2 (hi - lo) + 1 ≤ rem →
        (∀ pref suf, hist = pref ++ suf →
          ∃ ph lo' hi', pref.foldl (fun s b => bsearchStepFn b s)
              (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
            pairWord ph (pairWord lo' hi') ∧ ph.length ≤ 1 ∧ lo'.length ≤ qs.length + 1 ∧ hi'.length ≤ qs.length + 1) →
        hist.foldl (fun s b => bsearchStepFn b s)
            (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
          pairWord [] (pairWord (unaryOfNat lo) (unaryOfNat hi)) →
        runAdaptiveAux Mlog OC x hist rem = some [OC (pairWord [true] (pairWord x (unaryOfNat kStar)))] := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ _ _ hle; omega
      | succ r ih =>
        intro lo hi hist hlo hhi hhiBound hclog hInv hFold
        have hst0 := hstEval hist hInv
        rw [hFold] at hst0
        by_cases hgap : lo + 1 < hi
        · set mid := (lo + hi) / 2
          have hnq : Mlog.nextQuery.eval (pairWord x hist) =
              some (pairWord [false] (pairWord x (unaryOfNat mid))) := by
            simp only [Mlog, nextQ, PolyDetProg.cond_eval, PolyDetProg.eq_eval, hasGap, midP,
              phaseP, loP, hiP, xP, PolyDetProg.leLen_eval, PolyDetProg.comp_eval,
              PolyDetProg.halfUnary_eval, PolyDetProg.append_eval, PolyDetProg.pair_eval,
              PolyDetProg.cons_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
              PolyDetProg.const_eval, Option.map_some, Option.bind_some, hst0, fstWord_pairWord,
              sndWord_pairWord, List.length_cons, List.length_append, unaryOfNat_length, decide_true]
            have h2 : lo + 2 ≤ hi := by omega
            simp [h2, mid]
          unfold runAdaptiveAux; rw [hnq]
          set b := OC (pairWord [false] (pairWord x (unaryOfNat mid)))
          have hFold1 : (hist ++ [b]).foldl (fun s b' => bsearchStepFn b' s)
              (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
              if b then pairWord [] (pairWord (unaryOfNat mid) (unaryOfNat hi))
              else pairWord [] (pairWord (unaryOfNat lo) (unaryOfNat mid)) := by
            rw [List.foldl_append, hFold]
            simp only [List.foldl_cons, List.foldl_nil, bsearchStepFn, fstWord_pairWord,
              sndWord_pairWord, unaryOfNat_length, ↓reduceIte, hgap]
            rfl
          have hInv1 : ∀ pref suf, hist ++ [b] = pref ++ suf →
              ∃ ph lo' hi', pref.foldl (fun s b' => bsearchStepFn b' s)
                  (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
                pairWord ph (pairWord lo' hi') ∧ ph.length ≤ 1 ∧
                  lo'.length ≤ qs.length + 1 ∧ hi'.length ≤ qs.length + 1 := by
            intro pref suf hsp
            cases hsuf : suf with
            | nil =>
              rw [hsuf, List.append_nil] at hsp; rw [← hsp, hFold1]
              cases b <;> exact ⟨[], _, _, rfl, by simp, by simp; omega, by simp; omega⟩
            | cons s0 suf' =>
              have hlen : pref.length ≤ hist.length := by
                have := congrArg List.length hsp; simp [hsuf] at this; omega
              have htake : (hist ++ [b]).take pref.length = pref := by rw [hsp]; simp
              rw [List.take_append_of_le_length hlen] at htake
              have hEq := List.take_append_drop pref.length hist
              rw [htake] at hEq
              exact hInv pref (hist.drop pref.length) hEq.symm
          have hclogStep : Nat.clog 2 (hi - lo) = Nat.clog 2 ((hi - lo + 1) / 2) + 1 :=
            Nat.clog_of_one_lt (by omega) (by omega : 1 < hi - lo)
          cases hb : b with
          | true =>
            have hmidLe : mid ≤ kStar := (hOC_false mid).mp hb
            have hclog' : Nat.clog 2 (hi - mid) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            have hF1 : (hist ++ [b]).foldl (fun s b' => bsearchStepFn b' s)
                (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
                pairWord [] (pairWord (unaryOfNat mid) (unaryOfNat hi)) := by
              rw [hFold1, hb]; rfl
            exact ih mid hi (hist ++ [b]) hmidLe hhi hhiBound (by omega) hInv1 hF1
          | false =>
            have hkLtMid : kStar < mid := by
              by_contra hge
              have hOCm : b = true := (hOC_false mid).mpr (by omega)
              exact Bool.noConfusion (hb.symm.trans hOCm)
            have hclog' : Nat.clog 2 (mid - lo) ≤ Nat.clog 2 ((hi - lo + 1) / 2) :=
              Nat.clog_mono_right 2 (by omega)
            have hF1 : (hist ++ [b]).foldl (fun s b' => bsearchStepFn b' s)
                (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
                pairWord [] (pairWord (unaryOfNat lo) (unaryOfNat mid)) := by
              rw [hFold1, hb]; rfl
            exact ih lo mid (hist ++ [b]) hlo hkLtMid (by omega) (by omega) hInv1 hF1
        · have hloEq : lo = kStar := by omega
          subst hloEq
          have hnq : Mlog.nextQuery.eval (pairWord x hist) =
              some (pairWord [true] (pairWord x (unaryOfNat kStar))) := by
            simp only [Mlog, nextQ, PolyDetProg.cond_eval, PolyDetProg.eq_eval, hasGap,
              phaseP, loP, hiP, xP, PolyDetProg.leLen_eval, PolyDetProg.pair_eval,
              PolyDetProg.cons_eval, PolyDetProg.fst_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval,
              PolyDetProg.const_eval, Option.map_some, hst0, fstWord_pairWord, sndWord_pairWord,
              List.length_cons, unaryOfNat_length, decide_true]
            have hnot : ¬(kStar + 2 ≤ hi) := by omega
            simp [hnot]
          unfold runAdaptiveAux; rw [hnq]
          set b := OC (pairWord [true] (pairWord x (unaryOfNat kStar)))
          have hFold1 : (hist ++ [b]).foldl (fun s b' => bsearchStepFn b' s)
              (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
              pairWord [true] (pairWord [b] []) := by
            rw [List.foldl_append, hFold]
            simp only [List.foldl_cons, List.foldl_nil, bsearchStepFn, fstWord_pairWord,
              sndWord_pairWord, unaryOfNat_length, ↓reduceIte, hgap]
          have hInv1 : ∀ pref suf, hist ++ [b] = pref ++ suf →
              ∃ ph lo' hi', pref.foldl (fun s b' => bsearchStepFn b' s)
                  (pairWord [] (pairWord [] (unaryOfNat (qs.length + 1)))) =
                pairWord ph (pairWord lo' hi') ∧ ph.length ≤ 1 ∧
                  lo'.length ≤ qs.length + 1 ∧ hi'.length ≤ qs.length + 1 := by
            intro pref suf hsp
            cases hsuf : suf with
            | nil =>
              rw [hsuf, List.append_nil] at hsp; rw [← hsp, hFold1]
              exact ⟨[true], [b], [], rfl, by simp, by simp, by simp⟩
            | cons s0 suf' =>
              have hlen : pref.length ≤ hist.length := by
                have := congrArg List.length hsp; simp [hsuf] at this; omega
              have htake : (hist ++ [b]).take pref.length = pref := by rw [hsp]; simp
              rw [List.take_append_of_le_length hlen] at htake
              have hEq := List.take_append_drop pref.length hist
              rw [htake] at hEq
              exact hInv pref (hist.drop pref.length) hEq.symm
          have hst1 := hstEval (hist ++ [b]) hInv1
          rw [hFold1] at hst1
          change runAdaptiveAux Mlog OC x (hist ++ [b]) r = some [b]
          cases r with
          | zero =>
            simp [runAdaptiveAux, Mlog, finP, phaseP, loP, hst1]
          | succ r' =>
            have hnqNone : Mlog.nextQuery.eval (pairWord x (hist ++ [b])) = none := by
              simp [Mlog, nextQ, phaseP, hst1]
            unfold runAdaptiveAux; rw [hnqNone]; simp [Mlog, finP, phaseP, loP, hst1]
    -- Show `Nat.clog 2 (qs.length + 1) + 1 ≤ cLog * Nat.clog 2 (x.length + 2) + cLog`.
    have hqBound : qs.length ≤ polyBound cm dm x.length :=
      le_trans (decodeWordList_length_le w) (M.qgen.output_len_poly x w hqg)
    have hclogBound : Nat.clog 2 (qs.length + 1) + 1 ≤ cLog * Nat.clog 2 (x.length + 2) + cLog := by
      have h1 : qs.length + 1 ≤ 2 ^ (dm * Nat.clog 2 (x.length + 2) + (cm + 2)) := by
        have hxPow : x.length + 1 ≤ 2 ^ Nat.clog 2 (x.length + 2) :=
          le_trans (by omega) (Nat.le_pow_clog (by omega : 1 < 2) (x.length + 2))
        have hpoly2 : qs.length + 1 ≤ 2 * (cm + 1) * (x.length + 1) ^ dm := by
          have h2m := polyBound_le_two_mul cm dm x.length
          have hpow1 : 1 ≤ (x.length + 1) ^ dm := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hdist : 2 * (cm + 1) * (x.length + 1) ^ dm =
              2 * cm * (x.length + 1) ^ dm + 2 * (x.length + 1) ^ dm := by ring
          omega
        have hcmPow : 2 * (cm + 1) ≤ 2 ^ (cm + 2) := by
          have hlt : cm + 1 < 2 ^ (cm + 1) := Nat.lt_two_pow_self
          rw [Nat.pow_succ]; omega
        calc qs.length + 1
            ≤ 2 * (cm + 1) * (x.length + 1) ^ dm := hpoly2
          _ ≤ 2 ^ (cm + 2) * (2 ^ Nat.clog 2 (x.length + 2)) ^ dm :=
              Nat.mul_le_mul hcmPow (Nat.pow_le_pow_left hxPow dm)
          _ = 2 ^ (dm * Nat.clog 2 (x.length + 2) + (cm + 2)) := by
              rw [← Nat.pow_mul, Nat.mul_comm _ dm, ← Nat.pow_add, Nat.add_comm]
      have hcl : Nat.clog 2 (qs.length + 1) ≤ dm * Nat.clog 2 (x.length + 2) + (cm + 2) :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr h1
      have hmul : dm * Nat.clog 2 (x.length + 2) ≤ cLog * Nat.clog 2 (x.length + 2) :=
        Nat.mul_le_mul_right _ (by dsimp only [cLog]; omega)
      dsimp only [cLog] at hmul ⊢; omega
    have hrun := hbsearch (cLog * Nat.clog 2 (x.length + 2) + cLog) 0 (qs.length + 1) []
      (Nat.zero_le _) (by omega) le_rfl (by simpa using hclogBound)
      (fun pref _ hsp => by
        cases pref with
        | nil => exact ⟨[], [], unaryOfNat (qs.length + 1), rfl, by simp, by simp, by simp⟩
        | cons _ _ => simp at hsp)
      rfl
    unfold OracleFnProg.run; rw [hrun]
    cases hbit : OC (pairWord [true] (pairWord x (unaryOfNat kStar))) with
    | true =>
      have hLx : L x := hOC_true.mp hbit
      simp [charFn, hLx, eq_comm]
    | false =>
      have hnLx : ¬L x := fun hLx => by have := hOC_true.mpr hLx; rw [hbit] at this; cases this
      simp [charFn, hnLx, eq_comm]
  · -- `←`: Tree parallelization directly from File 1 (`inPFLogOracle_subset_inPFParOracle`).
    rintro ⟨B, K, hK, hB, hLog⟩
    exact ⟨B, K, hK, hB, inPFLogOracle_subset_inPFParOracle B hLog⟩

/-! ## Section 4: Sharpness Theorems and Kernel-Checked `decide` Witnesses -/

/-- Constant two-valued total multivalued function mapping every input to `{[false], [true]}`. -/
def constPairFn : MVFn :=
  fun _ y => y = [false] ∨ y = [true]

/-- **Sharpness Theorem 1 (`npmvt_strictly_contains_npsvt`):**
unconditionally `NPSV_t ⊊ NPMV_t` (witnessed by `constPairFn ∈ InNPMVt \ InNPSVt`), even though
`constPairFn` admits a deterministic `PF_t` refinement `fun _ y => y = [false]`. This demonstrates
why Selman's refinement order `⊆_c` — rather than plain set inclusion — governs single-valued
reductions of multivalued classes. -/
theorem npmvt_strictly_contains_npsvt :
    InNPMVt constPairFn ∧ ¬InNPSVt constPairFn ∧
      ∃ g : MVFn, InPFt g ∧ Refines g constPairFn := by
  have hNPMV : InNPMV constPairFn := by
    let verP : PolyDetProg :=
      PolyDetProg.orBool (PolyDetProg.eq (PolyDetProg.snd .id) (.const [false]))
        (PolyDetProg.eq (PolyDetProg.snd .id) (.const [true]))
    let progP : PolyDetProg := PolyDetProg.cond verP (PolyDetProg.snd .id) .undef
    refine ⟨⟨progP, 1, 0⟩, fun x y => ?_⟩
    simp only [NondetFnTransducer.rel, progP, verP, PolyDetProg.cond_eval, PolyDetProg.orBool_eval,
      PolyDetProg.eq_eval, PolyDetProg.snd_eval, PolyDetProg.id_eval, PolyDetProg.const_eval,
      PolyDetProg.undef_eval, Option.map_some, sndWord_pairWord, polyBound, pow_zero, mul_one]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨[false], by simp, by simp⟩
      · exact ⟨[true], by simp, by simp⟩
    · rintro ⟨w, _, hAcc⟩
      by_cases h0 : w = [false]
      · rw [h0] at hAcc; simp at hAcc; exact Or.inl hAcc.symm
      · by_cases h1 : w = [true]
        · rw [h1] at hAcc; simp at hAcc; exact Or.inr hAcc.symm
        · simp [h0, h1] at hAcc
  have hTot : IsTotal constPairFn := fun _ => ⟨[false], Or.inl rfl⟩
  have hNotSV : ¬InNPSVt constPairFn := by
    rintro ⟨⟨_, hSV⟩, _⟩
    have hEq := hSV [] [false] [true] (Or.inl rfl) (Or.inr rfl)
    cases hEq
  refine ⟨⟨hNPMV, hTot⟩, hNotSV, fun _ y => y = [false], ?_, ?_⟩
  · refine ⟨⟨PolyDetProg.const [false], fun _ y => ?_⟩, fun _ => ⟨[false], rfl⟩⟩
    simp [eq_comm]
  · refine ⟨fun _ => ⟨fun _ => ⟨[false], Or.inl rfl⟩, fun _ => ⟨[false], rfl⟩⟩,
      fun _ _ hy => Or.inl hy⟩

/-- The `k`-bit oracle vector `[A (unaryOfNat 0), ..., A (unaryOfNat (k - 1))]`. -/
def kBitOracleVec (A : Oracle) (k : ℕ) : Word :=
  (List.range k).map (fun j => A (unaryOfNat j))

/-- Length of `kBitOracleVec A k` is `k`. -/
theorem kBitOracleVec_length (A : Oracle) (k : ℕ) : (kBitOracleVec A k).length = k := by
  simp [kBitOracleVec]

/-- Explicit adaptive oracle machine that reads `k` oracle bits `A(1^0), ..., A(1^(k-1))` in `k`
adaptive queries and outputs `kBitOracleVec A k`. -/
def kBitReaderProg (k : ℕ) : OracleFnProg where
  nextQuery :=
    PolyDetProg.cond
      (PolyDetProg.leLen (PolyDetProg.cons true (PolyDetProg.snd .id)) (.const (unaryOfNat k)))
      (PolyDetProg.comp PolyDetProg.lenUnary (PolyDetProg.snd .id))
      .undef
  finish := PolyDetProg.snd .id

private theorem kBitReaderProg_runAux (k : ℕ) (A : Oracle) (x : Word) :
    ∀ (rem : ℕ) (hist : Word),
      hist.length + rem = k →
      hist = (List.range hist.length).map (fun j => A (unaryOfNat j)) →
      runAdaptiveAux (kBitReaderProg k) A x hist rem = some (kBitOracleVec A k) := by
  intro rem
  induction rem with
  | zero =>
    intro hist hlen hhist
    have hk : hist.length = k := by omega
    unfold runAdaptiveAux kBitReaderProg
    simp only [PolyDetProg.snd_eval, PolyDetProg.id_eval, Option.map_some, sndWord_pairWord,
      Option.some.injEq]
    rw [hhist, hk]; rfl
  | succ r ih =>
    intro hist hlen hhist
    unfold runAdaptiveAux
    have hlt : hist.length + 1 ≤ k := by omega
    have hnq : (kBitReaderProg k).nextQuery.eval (pairWord x hist) =
        some (unaryOfNat hist.length) := by
      simp [kBitReaderProg, hlt]
    rw [hnq]
    apply ih (hist ++ [A (unaryOfNat hist.length)]) (by simp; omega)
    simp only [List.length_append, List.length_singleton, List.range_succ, List.map_append,
      List.map_singleton]
    rw [← hhist]

/-- **Sharpness Theorem 2 (`query_cardinality_threshold_sharpness`):**
for every `k ≥ 1`, `k` adaptive queries suffice to compute the `k`-bit oracle vector
`kBitOracleVec A k` on every oracle `A` and input `x`, whereas `k - 1` adaptive queries strictly
fail for every oracle machine `M` and every input `x` (`2^(k - 1) < 2^k`). -/
theorem query_cardinality_threshold_sharpness (k : ℕ) (hk : 1 ≤ k) :
    (∃ M : OracleFnProg, ∀ (A : Oracle) (x : Word), M.run A x k = some (kBitOracleVec A k)) ∧
    (∀ (M : OracleFnProg) (x : Word),
      ¬ ∀ A : Oracle, M.run A x (k - 1) = some (kBitOracleVec A k)) := by
  constructor
  · exact ⟨kBitReaderProg k, fun A x =>
      kBitReaderProg_runAux k A x k [] (by simp) (by simp)⟩
  · intro M x hAll
    have hcard : (possibleOutputs M x (k - 1)).length < 2 ^ k := by
      have hle := possibleOutputs_length_le M x (k - 1)
      have hpow : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    let target := findMissingWord k (possibleOutputs M x (k - 1))
    have htLen : target.length = k := findMissingWord_length k _
    have htNotMem : some target ∉ possibleOutputs M x (k - 1) := findMissingWord_not_mem k _ hcard
    let A : Oracle := fun q => target[q.length]?.getD false
    have hvec : kBitOracleVec A k = target := by
      apply List.ext_getElem (by rw [kBitOracleVec_length, htLen])
      intro j hj1 hj2
      simp only [kBitOracleVec, List.getElem_map, List.getElem_range, A, unaryOfNat_length,
        List.getElem?_eq_getElem hj2, Option.getD_some]
    have hrun := hAll A
    rw [hvec] at hrun
    exact htNotMem (hrun ▸ runAdaptive_mem_possibleOutputs M A x (k - 1))

/-- Concrete 4-element disjoint `co-NP` pair `(A_fin4, B_fin4)`, multivalued total relation
`f_fin4` (2-valued on `1, 2`), and single-valued refinement / separator `g_fin4`. -/
def fin4A (x : Fin 4) : Bool := x.1 == 0

/-- Second component of the 4-element disjoint `co-NP` witness pair. -/
def fin4B (x : Fin 4) : Bool := x.1 == 3

/-- Multivalued total relation on `Fin 4` induced by `(fin4A, fin4B)`. -/
def fin4Rel (x : Fin 4) (b : Bool) : Bool :=
  if b then !fin4B x else !fin4A x

/-- Single-valued refinement / separator on `Fin 4` for `(fin4A, fin4B)`. -/
def fin4Sep (x : Fin 4) : Bool := x.1 < 2

/-- Kernel-checked `decide` witness 1: finite-domain (`Fin 4`) disjoint pair, strictly two-valued
`NPMV_t` relation, single-valued refinement `fin4Sep`, and induced separator correspondence. -/
theorem witness_fin4_disjCoNP_refinement :
    (∀ x : Fin 4, !(fin4A x && fin4B x)) ∧
    (fin4Rel ⟨1, by omega⟩ false = true ∧ fin4Rel ⟨1, by omega⟩ true = true) ∧
    (∀ x : Fin 4, fin4Rel x (fin4Sep x) = true) ∧
    (∀ x : Fin 4, (fin4A x = true → fin4Sep x = true) ∧ (fin4B x = true → fin4Sep x = false)) := by
  decide

/-- Concrete 4-element list of 3-bit candidate outputs (maximum achievable with `q = 2` queries). -/
def k3CandidateOutputs : List (Option Word) :=
  [some [false, false, false], some [false, false, true],
   some [false, true, false], some [true, false, false]]

/-- Kernel-checked `decide` witness 2: for `k = 3` (`2^2 = 4 < 8 = 2^3`), `allWordsOfLen 3` has
cardinality `8` and `findMissingWord 3 k3CandidateOutputs` produces an explicit 3-bit output missed
by every 4-output adaptive machine. -/
theorem witness_k3_query_cardinality_asymmetry :
    (allWordsOfLen 3).length = 8 ∧
    2 ^ 2 < (allWordsOfLen 3).length ∧
    (findMissingWord 3 k3CandidateOutputs).length = 3 ∧
    some (findMissingWord 3 k3CandidateOutputs) ∉ k3CandidateOutputs := by
  decide

end PNP.Selman94QueryAsymmetryAndSharpnessTheorem
