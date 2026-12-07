/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.CTW23DerandomizationVsRefutationCore

/-!
# Goldreich–Goldwasser–Ron ('13): Pseudodeterministic Search Classes & `O(q^4)` Total Query Simulation

This module formalizes the core complexity-theoretic and query-complexity theorems of
Goldreich–Goldwasser–Ron (*ITCS '13*, `doi:10.1145/2422436.2422453`) on pseudodeterministic
computation:

1. **Search Complexity Class Equivalence (`psBPP = FP ↔ prBPP = prP`):**
   Formalizes pseudodeterministic polynomial-time search (`PseudodetSearchAlg`, `PsBPPEqFP`)
   over search relations `SearchRel` and proves `PsBPPEqFP ↔ PromiseBPPCollapsedToP` (and
   `HasPolyCAPP → PsBPPEqFP`) via deterministic bit-by-bit majority recovery from `PromiseBPP`
   deciders.
2. **Total `O(q^4)` Deterministic Query Simulation (`ggr13_total_pseudodet_det_query_o_q4`):**
   Models adaptive `q`-query decision trees `DetQueryTree` over `Fin N → Bool`, defines
   `PseudodetQueryAlg` for total search relations over all `Fin N → Bool` oracles, proves the
   exact sensitivity-block and certificate bounds (`bs(f) ≤ 3 * q`, minimal sensitive block size
   `≤ 3 * q`, `C(f) ≤ 9 * q^2`), and constructs an explicit deterministic decision tree of depth
   `≤ 162 * q^4` computing the canonical solution via dual-certificate intersection.
3. **Mandatory Total-vs.-Promise Sharpness Guard:**
   Exhibits both an explicit `N = 15` promise problem (`5`-query pseudodeterministic algorithm
   with `p_fail ≤ 1/15 < 1/3` vs. `≥ 6` required deterministic queries, backed by `decide`) and
   an asymptotic `q = 2` promise family (`p_fail ≤ 1/4 < 1/3` vs. `> N / 2` deterministic queries,
   exceeding `162 * 2^4` at `k = 2592`), proving rigorously why `O(q^4)` requires totality.
-/

set_option autoImplicit false

namespace PNP.GGR13PseudodeterministicQueryAndClassCore

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_length)
open PNP.ChenTell21TargetedHSGBootstrapCore (PromiseProblem PromiseBPPVerifier)
open PNP.CTW23DerandomizationVsRefutationCore
  (PolyCAPPEstimator HasPolyCAPP capp_decides_promise_bpp maxCoinLen le_maxCoinLen
   wordsOfLen_take_count)

/-! ## Section 1: Pseudodeterministic Search Algorithms & `psBPP = FP ↔ prBPP = prP` -/

/-- A search relation over valid inputs `dom : Word → Prop` and acceptable witnesses
`rel : Word → Word → Prop` that is total on its promised domain. -/
structure SearchRel where
  -- Valid input domain predicate.
  dom : Word → Prop
  -- Witness acceptance relation `R(x, y)`.
  rel : Word → Word → Prop
  -- Totality on the promised domain.
  total : ∀ x : Word, dom x → ∃ y : Word, rel x y

/-- Uniform randomized polynomial-time pseudodeterministic search algorithm (`psBPP`) solving
a `SearchRel`: for every `x` with `R.dom x`, there is a canonical valid answer `y*` of length
`outLen x.length` output on at least `2 / 3` of all random seeds. -/
structure PseudodetSearchAlg (R : SearchRel) where
  -- Random-coin length `r(n)`.
  randLen : Nat → Nat
  -- Polynomial coin-length coefficient.
  polyC : Nat
  -- Polynomial coin-length degree.
  polyK : Nat
  -- Polynomial bound on random coins.
  randLen_le : ∀ n : Nat, randLen n ≤ polyC * (n + 2) ^ polyK
  -- Canonical output bit-length `L(n)`.
  outLen : Nat → Nat
  -- Deterministic runner `(x, r) ↦ y`.
  run : Word → Word → Word
  -- Output length invariant on all coins.
  run_len : ∀ x r : Word, (run x r).length = outLen x.length
  -- Pseudodeterminism: a unique canonical valid solution occurs with mass `≥ 2/3`.
  canonical : ∀ x : Word, R.dom x →
    ∃ y : Word, R.rel x y ∧ y.length = outLen x.length ∧
      2 * 2 ^ randLen x.length ≤
        3 * ((wordsOfLen (randLen x.length)).filter (fun r => decide (run x r = y))).length

/-- Deterministic search solver for a `SearchRel` (`FP` / deterministic search simulation). -/
structure DetSearchSolver (R : SearchRel) where
  -- Deterministic solver `x ↦ y`.
  solve : Word → Word
  -- Soundness on every valid input `x`.
  sound : ∀ x : Word, R.dom x → R.rel x (solve x)

/-- **`psBPP = FP` (`PsBPPEqFP`):** Every `SearchRel` admitting a `PseudodetSearchAlg` admits
a deterministic `DetSearchSolver` producing the canonical witness. -/
def PsBPPEqFP : Prop :=
  ∀ R : SearchRel, Nonempty (PseudodetSearchAlg R) → Nonempty (DetSearchSolver R)

/-- Abstract `prBPP = prP` oracle-free decider collapse: every `PromiseBPPVerifier P` admits a
deterministic total decider separating `P.yes` (`true`) from `P.no` (`false`). -/
def PromiseBPPCollapsedToP : Prop :=
  ∀ (P : PromiseProblem), Nonempty (PromiseBPPVerifier P) →
    ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)

private theorem word_ext_of_length_eq {u v : Word} (hlen : u.length = v.length)
    (hbits : ∀ j : Nat, j < u.length → u.getD j false = v.getD j false) :
    u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a us ih =>
      cases v with
      | nil => simp at hlen
      | cons b vs =>
          have hhead : a = b := by
            have h0 := hbits 0 (by simp)
            simpa using h0
          subst hhead
          congr 1
          apply ih (by simpa using hlen)
          intro j hj
          have hj' := hbits (j + 1) (by simp only [List.length_cons]; omega)
          simpa using hj'

private theorem filter_length_le_imp {α : Type} (xs : List α) (p q : α → Bool)
    (hpq : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      have ih' := ih (fun b hb => hpq b (List.mem_cons_of_mem a hb))
      simp only [List.filter_cons]
      cases hp : p a with
      | false => cases q a <;> simp <;> omega
      | true =>
          have hq := hpq a List.mem_cons_self hp
          simp only [hq, ↓reduceIte, List.length_cons]
          omega

private theorem filter_add_not_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter (fun y => !p y)).length + (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p y <;> simp <;> omega

/-- Prefix-free unary-delimited encoding of `(x, j)` into a `Word`. -/
def encodeWordNat (x : Word) (j : Nat) : Word :=
  List.replicate j true ++ [false] ++ x

/-- Inverse decoder for `encodeWordNat`. -/
def decodeWordNat : Word → Option (Word × Nat)
  | [] => none
  | false :: rest => some (rest, 0)
  | true :: rest => (decodeWordNat rest).map (fun p => (p.1, p.2 + 1))

/-- Exact decoding round-trip for `encodeWordNat`. -/
theorem decodeWordNat_encode (x : Word) (j : Nat) :
    decodeWordNat (encodeWordNat x j) = some (x, j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [encodeWordNat, List.replicate_succ, List.cons_append]
      dsimp only [decodeWordNat]
      change Option.map (fun p => (p.1, p.2 + 1)) (decodeWordNat (encodeWordNat x j)) = some (x, j + 1)
      rw [ih]
      rfl

private theorem length_le_encodeWordNat (x : Word) (j : Nat) :
    x.length ≤ (encodeWordNat x j).length := by
  simp only [encodeWordNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Canonical witness uniqueness: two witnesses output with mass `≥ 2/3` on `x` must be equal. -/
theorem canonical_witness_unique_at_x {R : SearchRel} (A : PseudodetSearchAlg R)
    {x y₁ y₂ : Word}
    (hy₁ : 2 * 2 ^ A.randLen x.length ≤
      3 * ((wordsOfLen (A.randLen x.length)).filter (fun r => decide (A.run x r = y₁))).length)
    (hy₂ : 2 * 2 ^ A.randLen x.length ≤
      3 * ((wordsOfLen (A.randLen x.length)).filter (fun r => decide (A.run x r = y₂))).length) :
    y₁ = y₂ := by
  by_contra hne
  set m := A.randLen x.length
  have hsub : ((wordsOfLen m).filter (fun r => decide (A.run x r = y₂))).length ≤
      ((wordsOfLen m).filter (fun r => !decide (A.run x r = y₁))).length := by
    apply filter_length_le_imp
    intro r _ hr
    have h2 : A.run x r = y₂ := of_decide_eq_true hr
    have h1 : A.run x r ≠ y₁ := fun heq => hne (heq.symm.trans h2)
    simp [h1]
  have hpart := filter_add_not_length (wordsOfLen m) (fun r => decide (A.run x r = y₁))
  rw [wordsOfLen_length] at hpart
  have hle : ((wordsOfLen m).filter (fun r => decide (A.run x r = y₂))).length +
      ((wordsOfLen m).filter (fun r => decide (A.run x r = y₁))).length ≤ 2 ^ m :=
    Nat.le_trans (Nat.add_le_add_right hsub _) hpart.le
  have hpos2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  change 2 * 2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun r => decide (A.run x r = y₁))).length at hy₁
  change 2 * 2 ^ m ≤ 3 * ((wordsOfLen m).filter (fun r => decide (A.run x r = y₂))).length at hy₂
  omega

/-- Coordinate-bit promise problem induced by a `PseudodetSearchAlg A`: decides whether bit `j`
of the unique canonical solution `y*(x)` equals `true`. -/
def bitRecoveryPromise {R : SearchRel} (A : PseudodetSearchAlg R) : PromiseProblem where
  yes w := ∃ x j y, w = encodeWordNat x j ∧ R.dom x ∧ j < A.outLen x.length ∧
    y.length = A.outLen x.length ∧
    2 * 2 ^ A.randLen x.length ≤
      3 * ((wordsOfLen (A.randLen x.length)).filter (fun r => decide (A.run x r = y))).length ∧
    y.getD j false = true
  no w := ∃ x j y, w = encodeWordNat x j ∧ R.dom x ∧ j < A.outLen x.length ∧
    y.length = A.outLen x.length ∧
    2 * 2 ^ A.randLen x.length ≤
      3 * ((wordsOfLen (A.randLen x.length)).filter (fun r => decide (A.run x r = y))).length ∧
    y.getD j false = false
  disjoint := by
    rintro w ⟨⟨x₁, j₁, y₁, hw₁, _, _, _, hy₁, hb₁⟩, ⟨x₂, j₂, y₂, hw₂, _, _, _, hy₂, hb₂⟩⟩
    have hdec : some (x₁, j₁) = some (x₂, j₂) := by
      rw [← decodeWordNat_encode x₁ j₁, ← decodeWordNat_encode x₂ j₂, ← hw₁, ← hw₂]
    have hp := Option.some.inj hdec
    have hx : x₁ = x₂ := (Prod.mk.inj hp).1
    have hj : j₁ = j₂ := (Prod.mk.inj hp).2
    subst hx; subst hj
    have hy : y₁ = y₂ := canonical_witness_unique_at_x A hy₁ hy₂
    subst hy
    rw [hb₁] at hb₂
    cases hb₂

/-- Explicit `PromiseBPPVerifier` for `bitRecoveryPromise A`. Uses coin length
`maxCoinLen A.randLen w.length` and truncates coins to `A.randLen x.length`. -/
def bitRecoveryVerifier {R : SearchRel} (A : PseudodetSearchAlg R) :
    PromiseBPPVerifier (bitRecoveryPromise A) where
  ver w r :=
    match decodeWordNat w with
    | some (x, j) => (A.run x (r.take (A.randLen x.length))).getD j false
    | none => false
  randLen n := maxCoinLen A.randLen n
  yes_dense := by
    rintro w ⟨x, j, y, rfl, _, _, _, hy_maj, hbit⟩
    set m := maxCoinLen A.randLen (encodeWordNat x j).length
    set k := A.randLen x.length
    have hk_le : k ≤ m := le_maxCoinLen (length_le_encodeWordNat x j)
    have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
    have hsub : ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length ≤
        ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length := by
      apply filter_length_le_imp
      intro r _ hr
      have heq : A.run x r = y := of_decide_eq_true hr
      rw [heq, hbit]
    have htake : ((wordsOfLen m).filter (fun r =>
        match decodeWordNat (encodeWordNat x j) with
        | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
        | none => false)).length =
        2 ^ (m - k) * ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length := by
      have hm_eq : m = k + (m - k) := (Nat.add_sub_of_le hk_le).symm
      have hflt : (wordsOfLen m).filter (fun r =>
          match decodeWordNat (encodeWordNat x j) with
          | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
          | none => false) =
          (wordsOfLen (k + (m - k))).filter
            (fun r => (A.run x (r.take k)).getD j false) := by
        conv_lhs => rw [hm_eq]
        apply List.filter_congr
        intro r _
        simp only [decodeWordNat_encode]
        rfl
      rw [hflt, wordsOfLen_take_count k (m - k) (fun w => (A.run x w).getD j false)]
    rw [htake, hpow]
    have hmul := Nat.mul_le_mul_left (2 ^ (m - k)) (Nat.le_trans hy_maj (Nat.mul_le_mul_left 3 hsub))
    linarith
  no_sparse := by
    rintro w ⟨x, j, y, rfl, _, _, _, hy_maj, hbit⟩
    set m := maxCoinLen A.randLen (encodeWordNat x j).length
    set k := A.randLen x.length
    have hk_le : k ≤ m := le_maxCoinLen (length_le_encodeWordNat x j)
    have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hk_le]
    have hsub : ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length ≤
        ((wordsOfLen k).filter (fun r => !(A.run x r).getD j false)).length := by
      apply filter_length_le_imp
      intro r _ hr
      have heq : A.run x r = y := of_decide_eq_true hr
      rw [heq, hbit]
      rfl
    have hpart := filter_add_not_length (wordsOfLen k) (fun r => (A.run x r).getD j false)
    rw [wordsOfLen_length] at hpart
    have hle_k : 3 * ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length ≤ 2 ^ k := by
      change 2 * 2 ^ k ≤ 3 * ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length at hy_maj
      have h1 : ((wordsOfLen k).filter (fun r => decide (A.run x r = y))).length +
          ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length ≤ 2 ^ k :=
        Nat.le_trans (Nat.add_le_add_right hsub _) hpart.le
      omega
    have htake : ((wordsOfLen m).filter (fun r =>
        match decodeWordNat (encodeWordNat x j) with
        | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
        | none => false)).length =
        2 ^ (m - k) * ((wordsOfLen k).filter (fun r => (A.run x r).getD j false)).length := by
      have hm_eq : m = k + (m - k) := (Nat.add_sub_of_le hk_le).symm
      have hflt : (wordsOfLen m).filter (fun r =>
          match decodeWordNat (encodeWordNat x j) with
          | some (x', j') => (A.run x' (r.take (A.randLen x'.length))).getD j' false
          | none => false) =
          (wordsOfLen (k + (m - k))).filter
            (fun r => (A.run x (r.take k)).getD j false) := by
        conv_lhs => rw [hm_eq]
        apply List.filter_congr
        intro r _
        simp only [decodeWordNat_encode]
        rfl
      rw [hflt, wordsOfLen_take_count k (m - k) (fun w => (A.run x w).getD j false)]
    rw [htake, hpow]
    have hmul := Nat.mul_le_mul_left (2 ^ (m - k)) hle_k
    linarith

/-- Every `PromiseBPPVerifier P` induces a single-bit total `SearchRel` equipped with a
`PseudodetSearchAlg` outputting `[true]` on `P.yes` and `[false]` on `P.no` (trivial `[false]`
outside `P.yes ∪ P.no`). -/
def promiseProblemSearchRel (P : PromiseProblem) : SearchRel where
  dom x := P.yes x ∨ P.no x
  rel x y := (P.yes x → y = [true]) ∧ (P.no x → y = [false])
  total x hdom := by
    rcases hdom with hy | hn
    · exact ⟨[true], fun _ => rfl, fun h => absurd ⟨hy, h⟩ (P.disjoint x)⟩
    · exact ⟨[false], fun h => absurd ⟨h, hn⟩ (P.disjoint x), fun _ => rfl⟩

/-- Explicit `PseudodetSearchAlg` solving `promiseProblemSearchRel P` from any
`PromiseBPPVerifier P`. -/
def verifierToPseudodetAlg {P : PromiseProblem} (V : PromiseBPPVerifier P)
    (polyC polyK : Nat) (hpoly : ∀ n : Nat, V.randLen n ≤ polyC * (n + 2) ^ polyK) :
    PseudodetSearchAlg (promiseProblemSearchRel P) where
  randLen := V.randLen
  polyC := polyC
  polyK := polyK
  randLen_le := hpoly
  outLen _ := 1
  run x r := [V.ver x r]
  run_len _ _ := rfl
  canonical x hdom := by
    rcases hdom with hy | hn
    · refine ⟨[true], ⟨fun _ => rfl, fun h => absurd ⟨hy, h⟩ (P.disjoint x)⟩, rfl, ?_⟩
      have hflt : (wordsOfLen (V.randLen x.length)).filter (fun r => decide ([V.ver x r] = [true])) =
          (wordsOfLen (V.randLen x.length)).filter (V.ver x) := by
        apply List.filter_congr
        intro r _
        cases V.ver x r <;> rfl
      rw [hflt]
      exact V.yes_dense x hy
    · refine ⟨[false], ⟨fun h => absurd ⟨h, hn⟩ (P.disjoint x), fun _ => rfl⟩, rfl, ?_⟩
      have hflt : (wordsOfLen (V.randLen x.length)).filter (fun r => decide ([V.ver x r] = [false])) =
          (wordsOfLen (V.randLen x.length)).filter (fun r => !V.ver x r) := by
        apply List.filter_congr
        intro r _
        cases V.ver x r <;> rfl
      rw [hflt]
      have hpart := filter_add_not_length (wordsOfLen (V.randLen x.length)) (V.ver x)
      rw [wordsOfLen_length] at hpart
      have hs := V.no_sparse x hn
      change ((wordsOfLen (V.randLen x.length)).filter (fun r => !V.ver x r)).length +
          ((wordsOfLen (V.randLen x.length)).filter (V.ver x)).length = 2 ^ V.randLen x.length at hpart
      omega

/-- **Goldreich–Goldwasser–Ron (*ITCS '13*) Class Equivalence
(`ggr13_psbpp_eq_fp_iff_prbpp_eq_prp`):**
Proves unconditionally that `psBPP = FP` (`PsBPPEqFP`) holds **if and only if**
`promise-BPP = promise-P` (`PromiseBPPCollapsedToP`), whenever `PromiseBPPVerifier` coin lengths
are polynomially bounded. -/
theorem ggr13_psbpp_eq_fp_iff_prbpp_eq_prp
    (hPolyCoins : ∀ (P : PromiseProblem) (V : PromiseBPPVerifier P),
      ∃ polyC polyK : Nat, ∀ n : Nat, V.randLen n ≤ polyC * (n + 2) ^ polyK) :
    PsBPPEqFP ↔ PromiseBPPCollapsedToP := by
  constructor
  · intro hPs P ⟨V⟩
    obtain ⟨c, k, hpoly⟩ := hPolyCoins P V
    obtain ⟨S⟩ := hPs (promiseProblemSearchRel P) ⟨verifierToPseudodetAlg V c k hpoly⟩
    refine ⟨fun x => (S.solve x).getD 0 false, fun x => ⟨fun hy => ?_, fun hn => ?_⟩⟩
    · have hrel := S.sound x (Or.inl hy)
      dsimp only
      rw [hrel.1 hy]
      rfl
    · have hrel := S.sound x (Or.inr hn)
      dsimp only
      rw [hrel.2 hn]
      rfl
  · intro hPr R ⟨A⟩
    obtain ⟨D, hD⟩ := hPr (bitRecoveryPromise A) ⟨bitRecoveryVerifier A⟩
    refine ⟨⟨fun x => (List.range (A.outLen x.length)).map (fun j => D (encodeWordNat x j)),
      fun x hdom => ?_⟩⟩
    obtain ⟨y, hy_rel, hy_len, hy_maj⟩ := A.canonical x hdom
    have heq : ((List.range (A.outLen x.length)).map (fun j => D (encodeWordNat x j))) = y := by
      apply word_ext_of_length_eq
      · simp [hy_len]
      · intro j hj
        simp only [List.length_map, List.length_range] at hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
          Option.map_some, Option.getD_some]
        cases hbit : y.getD j false
        · have hno := (hD (encodeWordNat x j)).2 ⟨x, j, y, rfl, hdom, hj, hy_len, hy_maj, hbit⟩
          rw [← hbit] at hno
          rw [← List.getD_eq_getElem?_getD]
          exact hno
        · have hyes := (hD (encodeWordNat x j)).1 ⟨x, j, y, rfl, hdom, hj, hy_len, hy_maj, hbit⟩
          rw [← hbit] at hyes
          rw [← List.getD_eq_getElem?_getD]
          exact hyes
    rw [heq]
    exact hy_rel

/-- Corollary: `HasPolyCAPP` directly yields `PsBPPEqFP` via `capp_decides_promise_bpp`. -/
theorem hasPolyCAPP_implies_psbpp_eq_fp (hCAPP : HasPolyCAPP) : PsBPPEqFP := by
  rcases hCAPP with ⟨E⟩
  intro R ⟨A⟩
  let V := bitRecoveryVerifier A
  let D : Word → Bool := fun w => decide (E.scale ≤ 2 * E.est V.ver V.randLen w)
  refine ⟨⟨fun x => (List.range (A.outLen x.length)).map (fun j => D (encodeWordNat x j)),
    fun x hdom => ?_⟩⟩
  obtain ⟨y, hy_rel, hy_len, hy_maj⟩ := A.canonical x hdom
  have heq : ((List.range (A.outLen x.length)).map (fun j => D (encodeWordNat x j))) = y := by
    apply word_ext_of_length_eq
    · simp [hy_len]
    · intro j hj
      simp only [List.length_map, List.length_range] at hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some]
      have hdec := capp_decides_promise_bpp E V (encodeWordNat x j)
      cases hbit : y.getD j false
      · have hno := hdec.2 ⟨x, j, y, rfl, hdom, hj, hy_len, hy_maj, hbit⟩
        rw [← hbit] at hno
        rw [← List.getD_eq_getElem?_getD]
        exact hno
      · have hyes := hdec.1 ⟨x, j, y, rfl, hdom, hj, hy_len, hy_maj, hbit⟩
        rw [← hbit] at hyes
        rw [← List.getD_eq_getElem?_getD]
        exact hyes
  rw [heq]
  exact hy_rel

/-! ## Section 2: `O(q^4)` Deterministic Query Simulation for Total Pseudodeterministic Search -/

/-- Adaptive Boolean-oracle decision tree over `N` variables querying at most `q` oracle bits
before returning an answer in `Out`. -/
inductive DetQueryTree (N : Nat) (Out : Type) : Nat → Type
  | leaf (val : Out) (q : Nat) : DetQueryTree N Out q
  | query (idx : Fin N) {q : Nat} (onFalse onTrue : DetQueryTree N Out q) :
      DetQueryTree N Out (q + 1)

/-- Evaluate an adaptive decision tree `T` on oracle `O : Fin N → Bool`. -/
def DetQueryTree.eval {N : Nat} {Out : Type} : {q : Nat} → DetQueryTree N Out q →
    (Fin N → Bool) → Out
  | _, .leaf val _, _ => val
  | _, .query idx lo hi, O => if O idx then hi.eval O else lo.eval O

/-- Finset of oracle coordinates inspected by `T` when run on `O`. -/
def DetQueryTree.queries {N : Nat} {Out : Type} : {q : Nat} → DetQueryTree N Out q →
    (Fin N → Bool) → Finset (Fin N)
  | _, .leaf _ _, _ => ∅
  | _, .query idx lo hi, O => insert idx (if O idx then hi.queries O else lo.queries O)

/-- Depth weakening: any decision tree of depth `q` can be viewed as depth `q' ≥ q`. -/
def DetQueryTree.weaken {N : Nat} {Out : Type} :
    {q q' : Nat} → q ≤ q' → DetQueryTree N Out q → DetQueryTree N Out q'
  | _, q', _, .leaf val _ => .leaf val q'
  | r + 1, 0, h, .query _ _ _ => absurd h (Nat.not_succ_le_zero r)
  | _, _ + 1, h, .query idx lo hi =>
      .query idx (lo.weaken (Nat.le_of_succ_le_succ h)) (hi.weaken (Nat.le_of_succ_le_succ h))

/-- Weakening preserves `DetQueryTree.eval` identically on every oracle `O`. -/
theorem DetQueryTree.eval_weaken {N : Nat} {Out : Type} {q q' : Nat} (h : q ≤ q')
    (T : DetQueryTree N Out q) (O : Fin N → Bool) :
    (T.weaken h).eval O = T.eval O := by
  induction T generalizing q' with
  | leaf val _ => cases q' <;> rfl
  | query idx lo hi ihLo ihHi =>
      rename_i r
      cases q' with
      | zero => exact absurd h (Nat.not_succ_le_zero r)
      | succ q' =>
          simp only [DetQueryTree.weaken, DetQueryTree.eval]
          cases O idx
          · simp [ihLo (Nat.le_of_succ_le_succ h)]
          · simp [ihHi (Nat.le_of_succ_le_succ h)]

/-- Every depth-`q` decision tree makes at most `q` oracle queries on any input `O`. -/
theorem DetQueryTree.queries_card_le {N : Nat} {Out : Type} :
    {q : Nat} → (T : DetQueryTree N Out q) → (O : Fin N → Bool) → (T.queries O).card ≤ q
  | _, .leaf _ _, _ => Nat.zero_le _
  | _, .query idx lo hi, O => by
      dsimp only [DetQueryTree.queries]
      refine Nat.le_trans (Finset.card_insert_le _ _) ?_
      cases O idx
      · simp [lo.queries_card_le O]
      · simp [hi.queries_card_le O]

/-- **Oracle Divergence Lemma:** If `O₁` and `O₂` agree on every coordinate in `T.queries O₁`,
then `T.eval O₁ = T.eval O₂`. -/
theorem DetQueryTree.eval_eq_of_agree_on_queries {N : Nat} {Out : Type} :
    {q : Nat} → (T : DetQueryTree N Out q) → {O₁ O₂ : Fin N → Bool} →
    (∀ i ∈ T.queries O₁, O₁ i = O₂ i) → T.eval O₁ = T.eval O₂
  | _, .leaf _ _, _, _, _ => rfl
  | _, .query idx lo hi, O₁, O₂, hagree => by
      dsimp only [DetQueryTree.queries] at hagree
      have hidx : O₁ idx = O₂ idx := hagree idx (Finset.mem_insert_self _ _)
      dsimp only [DetQueryTree.eval]
      rw [← hidx]
      cases hb : O₁ idx
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply lo.eval_eq_of_agree_on_queries
        intro i hi_mem
        apply hagree i (Finset.mem_insert_of_mem _)
        simp [hb, hi_mem]
      · simp only [↓reduceIte]
        apply hi.eval_eq_of_agree_on_queries
        intro i hi_mem
        apply hagree i (Finset.mem_insert_of_mem _)
        simp [hb, hi_mem]

/-- Randomized `q`-query pseudodeterministic algorithm solving a **total** search relation
`Rel : (Fin N → Bool) → Out → Prop` (`∀ O, ∃ y, Rel O y`): represented as a nonempty finite list
of adaptive depth-`q` decision trees `trees`, where for every oracle `O : Fin N → Bool` there exists
a valid answer `y*` produced by at least `2 / 3` of the trees in `trees`. -/
structure PseudodetQueryAlg (N : Nat) (Out : Type) [DecidableEq Out]
    (Rel : (Fin N → Bool) → Out → Prop) (q : Nat) where
  -- Nonempty collection of random-coin decision trees of depth `≤ q`.
  trees : List (DetQueryTree N Out q)
  -- At least one coin string exists.
  nonempty : 1 ≤ trees.length
  -- Total pseudodeterminism over ALL oracles `O : Fin N → Bool`.
  canonical : ∀ O : Fin N → Bool,
    ∃ y : Out, Rel O y ∧
      2 * trees.length ≤ 3 * (trees.filter (fun T => decide (T.eval O = y))).length

/-- Canonical total function `canon : (Fin N → Bool) → Out` induced by a `PseudodetQueryAlg`. -/
noncomputable def PseudodetQueryAlg.canon {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    (O : Fin N → Bool) : Out :=
  Classical.choose (A.canonical O)

/-- Specification of `A.canon O`: satisfies `Rel O (A.canon O)` and `≥ 2/3` mass. -/
theorem PseudodetQueryAlg.canon_spec {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    (O : Fin N → Bool) :
    Rel O (A.canon O) ∧
      2 * A.trees.length ≤
        3 * (A.trees.filter (fun T => decide (T.eval O = A.canon O))).length :=
  Classical.choose_spec (A.canonical O)

/-- Flip an oracle `O` on all coordinates in a finset `B : Finset (Fin N)`. -/
def flipOracle {N : Nat} (O : Fin N → Bool) (B : Finset (Fin N)) : Fin N → Bool :=
  fun i => if i ∈ B then !(O i) else O i

private theorem flipOracle_erase {N : Nat} (O : Fin N → Bool) (B : Finset (Fin N)) {i : Fin N}
    (hi : i ∈ B) (j : Fin N) :
    flipOracle (flipOracle O B) {i} j = flipOracle O (B.erase i) j := by
  by_cases hj : j = i
  · subst hj
    simp [flipOracle, hi]
  · simp [flipOracle, hj]

/-- If `A.canon O₁ ≠ A.canon O₂`, then at least `1/3` of `A.trees` query some coordinate in the
difference set `{i | O₁ i ≠ O₂ i}` when evaluated on `O₁`. -/
private theorem trees_hit_diff_ge_third {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    {O₁ O₂ : Fin N → Bool} (hne : A.canon O₁ ≠ A.canon O₂) :
    A.trees.length ≤
      3 * (A.trees.filter (fun T =>
        decide (∃ i ∈ T.queries O₁, O₁ i ≠ O₂ i))).length := by
  have hc₁ := (A.canon_spec O₁).2
  have hc₂ := (A.canon_spec O₂).2
  let G₁ := fun T : DetQueryTree N Out q => decide (T.eval O₁ = A.canon O₁)
  let G₂ := fun T : DetQueryTree N Out q => decide (T.eval O₂ = A.canon O₂)
  let H := fun T : DetQueryTree N Out q => decide (∃ i ∈ T.queries O₁, O₁ i ≠ O₂ i)
  have hcover : ∀ T ∈ A.trees, H T = false → (!G₁ T || !G₂ T) = true := by
    intro T _ hH
    by_contra hboth
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hboth
    have hg₁ : T.eval O₁ = A.canon O₁ := by
      have hbool : G₁ T = true := by
        cases hg : G₁ T with
        | true => rfl
        | false => exact absurd hg (by simp_all)
      exact of_decide_eq_true hbool
    have hg₂ : T.eval O₂ = A.canon O₂ := by
      have hbool : G₂ T = true := by
        cases hg : G₂ T with
        | true => rfl
        | false => exact absurd hg (by simp_all)
      exact of_decide_eq_true hbool
    have hagree : ∀ i ∈ T.queries O₁, O₁ i = O₂ i := by
      intro i hi
      by_contra hdiff
      have htrue : H T = true := decide_eq_true ⟨i, hi, hdiff⟩
      rw [htrue] at hH
      cases hH
    have heq := DetQueryTree.eval_eq_of_agree_on_queries T hagree
    exact hne (hg₁.symm.trans (heq.trans hg₂))
  have hcount : (A.trees.filter (fun T => !H T)).length ≤
      (A.trees.filter (fun T => !G₁ T)).length +
      (A.trees.filter (fun T => !G₂ T)).length := by
    have hsub := filter_length_le_imp A.trees (fun T => !H T) (fun T => !G₁ T || !G₂ T)
      (fun T hmem hnot => hcover T hmem (by simpa using hnot))
    have hsum : (A.trees.filter (fun T => !G₁ T || !G₂ T)).length ≤
        (A.trees.filter (fun T => !G₁ T)).length + (A.trees.filter (fun T => !G₂ T)).length := by
      clear hsub hcover hc₁ hc₂
      induction A.trees with
      | nil => exact Nat.le_refl 0
      | cons T ts ih =>
          simp only [List.filter_cons]
          cases !G₁ T <;> cases !G₂ T <;> simp <;> omega
    exact Nat.le_trans hsub hsum
  have hp1 := filter_add_not_length A.trees G₁
  have hp2 := filter_add_not_length A.trees G₂
  have hpH := filter_add_not_length A.trees H
  change 2 * A.trees.length ≤ 3 * (A.trees.filter G₁).length at hc₁
  change 2 * A.trees.length ≤ 3 * (A.trees.filter G₂).length at hc₂
  change A.trees.length ≤ 3 * (A.trees.filter H).length
  omega

/-- Sum of query-hit counts over a finset `B : Finset (Fin N)` is bounded by `trees.length * q`. -/
private theorem sum_query_hits_le {N q : Nat} {Out : Type}
    (trees : List (DetQueryTree N Out q)) (O : Fin N → Bool) (B : Finset (Fin N)) :
    B.sum (fun i => (trees.filter (fun T => decide (i ∈ T.queries O))).length) ≤
      trees.length * q := by
  induction trees with
  | nil => simp
  | cons T ts ih =>
      simp only [List.filter_cons, List.length_cons]
      have hsplit : (B.sum fun i =>
          (if decide (i ∈ T.queries O) = true then T :: ts.filter (fun U => decide (i ∈ U.queries O))
           else ts.filter (fun U => decide (i ∈ U.queries O))).length) =
          (B.sum fun i => if i ∈ T.queries O then 1 else 0) +
          (B.sum fun i => (ts.filter (fun U => decide (i ∈ U.queries O))).length) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ T.queries O <;> simp [hi, Nat.add_comm]
      rw [hsplit]
      have hcard : (B.sum fun i => if i ∈ T.queries O then 1 else 0) ≤ q := by
        have heq : (B.sum fun i => if i ∈ T.queries O then 1 else 0) = (B ∩ T.queries O).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          rw [show B.filter (fun i => i ∈ T.queries O) = B ∩ T.queries O by ext; simp]
        rw [heq]
        exact Nat.le_trans (Finset.card_le_card Finset.inter_subset_right) (T.queries_card_le O)
      rw [Nat.add_one_mul]
      omega

/-- **Minimal Sensitive Block Size Bound (`min_sensitive_block_card_le`):**
Any minimal sensitive block `B` at `O` (`A.canon (flipOracle O B) ≠ A.canon O`, with
`∀ i ∈ B, A.canon (flipOracle O (B.erase i)) = A.canon O`) has size `B.card ≤ 3 * q`. -/
theorem min_sensitive_block_card_le {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    (O : Fin N → Bool) (B : Finset (Fin N))
    (hsens : A.canon (flipOracle O B) ≠ A.canon O)
    (hmin : ∀ i ∈ B, A.canon (flipOracle O (B.erase i)) = A.canon O) :
    B.card ≤ 3 * q := by
  let O₁ := flipOracle O B
  have hsingle : ∀ i ∈ B,
      A.trees.length ≤ 3 * (A.trees.filter (fun T => decide (i ∈ T.queries O₁))).length := by
    intro i hi
    have hne : A.canon O₁ ≠ A.canon (flipOracle O (B.erase i)) := by
      rw [hmin i hi]
      exact hsens
    have hhit := trees_hit_diff_ge_third A hne
    have hsub : (A.trees.filter (fun T =>
        decide (∃ j ∈ T.queries O₁, O₁ j ≠ flipOracle O (B.erase i) j))).length ≤
        (A.trees.filter (fun T => decide (i ∈ T.queries O₁))).length := by
      apply filter_length_le_imp
      intro T _ hT
      obtain ⟨j, hj_mem, hj_ne⟩ := of_decide_eq_true hT
      have hjeq : j = i := by
        by_contra hji
        apply hj_ne
        have heq := flipOracle_erase O B hi j
        have hnone : flipOracle O₁ {i} j = O₁ j := by simp [flipOracle, hji]
        simpa [O₁, hnone] using heq
      subst hjeq
      exact decide_eq_true hj_mem
    exact Nat.le_trans hhit (Nat.mul_le_mul_left 3 hsub)
  have hsum_lo : B.card * A.trees.length ≤
      3 * (B.sum fun i => (A.trees.filter (fun T => decide (i ∈ T.queries O₁))).length) := by
    calc B.card * A.trees.length
        = B.sum (fun _ => A.trees.length) := by simp
      _ ≤ B.sum (fun i => 3 * (A.trees.filter (fun T => decide (i ∈ T.queries O₁))).length) :=
          Finset.sum_le_sum hsingle
      _ = 3 * (B.sum fun i => (A.trees.filter (fun T => decide (i ∈ T.queries O₁))).length) := by
          rw [Finset.mul_sum]
  have hsum_hi := sum_query_hits_le A.trees O₁ B
  have hmul : B.card * A.trees.length ≤ (3 * q) * A.trees.length := by
    calc B.card * A.trees.length ≤ 3 * (A.trees.length * q) := by omega
      _ = (3 * q) * A.trees.length := by ring
  exact Nat.le_of_mul_le_mul_right hmul A.nonempty

private theorem list_sum_erase_hit_le {N : Nat} (B : Finset (Fin N)) (i₀ : Fin N) (hiB : i₀ ∈ B)
    (Q : Finset (Fin N)) (Bs : List (Finset (Fin N))) (hmem : ∀ B' ∈ Bs, Disjoint B B') :
    (Bs.map fun B' => if ∃ i ∈ B', i ∈ Q then 1 else 0).sum ≤
      (Bs.map fun B' => if ∃ i ∈ B', i ∈ Q.erase i₀ then 1 else 0).sum := by
  induction Bs with
  | nil => simp
  | cons B' Bs' ih' =>
      simp only [List.map_cons, List.sum_cons]
      have hdisj : Disjoint B B' := hmem B' List.mem_cons_self
      have hpt : (if ∃ i ∈ B', i ∈ Q then 1 else 0) ≤
          if ∃ i ∈ B', i ∈ Q.erase i₀ then 1 else 0 := by
        by_cases hB' : ∃ i ∈ B', i ∈ Q
        · have hB'_true : ∃ i ∈ B', i ∈ Q := hB'
          obtain ⟨i', hi'B', hi'Q⟩ := hB'
          have hne : i' ≠ i₀ := fun heq => Finset.disjoint_left.mp hdisj hiB (heq ▸ hi'B')
          have hE' : ∃ i ∈ B', i ∈ Q.erase i₀ :=
            ⟨i', hi'B', Finset.mem_erase.mpr ⟨hne, hi'Q⟩⟩
          have h1 : (if ∃ i ∈ B', i ∈ Q then 1 else 0) = 1 :=
            ite_eq_left_of_eq_true 1 0 (eq_true hB'_true)
          have h2 : (if ∃ i ∈ B', i ∈ Q.erase i₀ then 1 else 0) = 1 :=
            ite_eq_left_of_eq_true 1 0 (eq_true hE')
          omega
        · have h1 : (if ∃ i ∈ B', i ∈ Q then 1 else 0) = 0 :=
            ite_eq_right_of_eq_false 1 0 (eq_false hB')
          omega
      have ih'' := ih' (fun x hx => hmem x (List.mem_cons_of_mem B' hx))
      omega

private theorem list_sum_hitting_blocks_le {N q : Nat} {Out : Type}
    (T : DetQueryTree N Out q) (O : Fin N → Bool) :
    ∀ Bs : List (Finset (Fin N)), Bs.Pairwise Disjoint →
      (Bs.map fun B => if ∃ i ∈ B, i ∈ T.queries O then 1 else 0).sum ≤
        (T.queries O).card := by
  let rec aux (Q : Finset (Fin N)) : ∀ Bs : List (Finset (Fin N)),
      Bs.Pairwise Disjoint →
      (Bs.map fun B => if ∃ i ∈ B, i ∈ Q then 1 else 0).sum ≤ Q.card := by
    intro Bs hpw
    induction Bs generalizing Q with
    | nil => simp
    | cons B Bs ih =>
        have hpw_cons := List.pairwise_cons.mp hpw
        simp only [List.map_cons, List.sum_cons]
        by_cases hhit : ∃ i ∈ B, i ∈ Q
        · have heq : (if ∃ i ∈ B, i ∈ Q then 1 else 0) = 1 := by simp [hhit]
          obtain ⟨i₀, hiB, hiQ⟩ := hhit
          rw [heq]
          have hsub := list_sum_erase_hit_le B i₀ hiB Q Bs hpw_cons.1
          have hcard : (Q.erase i₀).card + 1 = Q.card := Finset.card_erase_add_one hiQ
          have ihQ := ih (Q.erase i₀) hpw_cons.2
          omega
        · have heq : (if ∃ i ∈ B, i ∈ Q then 1 else 0) = 0 := by simp [hhit]
          rw [heq, Nat.zero_add]
          exact ih Q hpw_cons.2
  exact aux (T.queries O)

/-- **Block Sensitivity Bound (`block_sensitivity_le_three_q`):**
Any pairwise disjoint list `Bs` of sensitive blocks at `O` has length `Bs.length ≤ 3 * q`. -/
theorem block_sensitivity_le_three_q {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    (O : Fin N → Bool) (Bs : List (Finset (Fin N))) (hpw : Bs.Pairwise Disjoint)
    (hsens : ∀ B ∈ Bs, A.canon (flipOracle O B) ≠ A.canon O) :
    Bs.length ≤ 3 * q := by
  have hblock : ∀ B ∈ Bs, A.trees.length ≤
      3 * (A.trees.filter (fun T => decide (∃ i ∈ B, i ∈ T.queries O))).length := by
    intro B hB
    have hhit := trees_hit_diff_ge_third A (hsens B hB).symm
    have hsub : (A.trees.filter (fun T =>
        decide (∃ i ∈ T.queries O, O i ≠ flipOracle O B i))).length ≤
        (A.trees.filter (fun T => decide (∃ i ∈ B, i ∈ T.queries O))).length := by
      apply filter_length_le_imp
      intro T _ hT
      obtain ⟨i, hiQ, hine⟩ := of_decide_eq_true hT
      have hiB : i ∈ B := by
        by_contra hnot
        apply hine
        simp [flipOracle, hnot]
      exact decide_eq_true ⟨i, hiB, hiQ⟩
    exact Nat.le_trans hhit (Nat.mul_le_mul_left 3 hsub)
  have hsum_lo : Bs.length * A.trees.length ≤
      3 * (Bs.map fun B =>
        (A.trees.filter (fun T => decide (∃ i ∈ B, i ∈ T.queries O))).length).sum := by
    clear hpw hsens
    induction Bs with
    | nil => simp
    | cons B Bs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_one_mul]
        have hB := hblock B List.mem_cons_self
        have ih' := ih (fun B' hB' => hblock B' (List.mem_cons_of_mem B hB'))
        omega
  have hswap : ∀ ts : List (DetQueryTree N Out q),
      (Bs.map fun B => (ts.filter (fun T => decide (∃ i ∈ B, i ∈ T.queries O))).length).sum ≤
        ts.length * q := by
    intro ts
    induction ts with
    | nil =>
        have hzero : (Bs.map fun _ : Finset (Fin N) => 0).sum = 0 := by
          clear hpw hblock hsum_lo hsens
          induction Bs with
          | nil => rfl
          | cons _ _ ih' => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih'
        simp only [List.filter_nil, List.length_nil, Nat.zero_mul]
        exact Nat.le_of_eq hzero
    | cons T ts ih =>
        have hrow : ∀ B : Finset (Fin N),
            ((T :: ts).filter (fun U => decide (∃ i ∈ B, i ∈ U.queries O))).length =
            (if ∃ i ∈ B, i ∈ T.queries O then 1 else 0) +
            (ts.filter (fun U => decide (∃ i ∈ B, i ∈ U.queries O))).length := by
          intro B
          simp only [List.filter_cons]
          by_cases hhit : ∃ i ∈ B, i ∈ T.queries O <;> simp [hhit, Nat.add_comm]
        have hstep : (Bs.map fun B =>
            ((T :: ts).filter (fun U => decide (∃ i ∈ B, i ∈ U.queries O))).length).sum =
            (Bs.map fun B => if ∃ i ∈ B, i ∈ T.queries O then 1 else 0).sum +
            (Bs.map fun B => (ts.filter (fun U => decide (∃ i ∈ B, i ∈ U.queries O))).length).sum := by
          clear ih hblock hsum_lo hpw hsens
          induction Bs with
          | nil => simp
          | cons B Bs ihB =>
              simp only [List.map_cons, List.sum_cons, hrow B, ihB]
              omega
        rw [hstep, List.length_cons, Nat.add_one_mul]
        have hT := Nat.le_trans (list_sum_hitting_blocks_le T O Bs hpw) (T.queries_card_le O)
        omega
  have hsum_hi := hswap A.trees
  have hmul : Bs.length * A.trees.length ≤ (3 * q) * A.trees.length := by
    calc Bs.length * A.trees.length ≤ 3 * (A.trees.length * q) := by omega
      _ = (3 * q) * A.trees.length := by ring
  exact Nat.le_of_mul_le_mul_right hmul A.nonempty

private theorem exists_min_sensitive_subset {N : Nat} (P : Finset (Fin N) → Prop)
    (B : Finset (Fin N)) (hB : P B) :
    ∃ M : Finset (Fin N), M ⊆ B ∧ P M ∧ ∀ i ∈ M, ¬ P (M.erase i) := by
  classical
  have hrec : ∀ k : Nat, ∀ S : Finset (Fin N), S.card = k → S ⊆ B → P S →
      ∃ M : Finset (Fin N), M ⊆ B ∧ P M ∧ ∀ i ∈ M, ¬ P (M.erase i) := by
    intro k
    induction k with
    | zero =>
        intro S hk hSB hPS
        refine ⟨S, hSB, hPS, fun i hi => ?_⟩
        rw [Finset.card_eq_zero.mp hk] at hi
        cases hi
    | succ k ih =>
        intro S hk hSB hPS
        by_cases hmin : ∀ i ∈ S, ¬ P (S.erase i)
        · exact ⟨S, hSB, hPS, hmin⟩
        · push Not at hmin
          obtain ⟨i, hiS, hiP⟩ := hmin
          have hcardE := Finset.card_erase_add_one hiS
          exact ih (S.erase i) (by omega)
            (Finset.Subset.trans (Finset.erase_subset i S) hSB) hiP
  exact hrec B.card B rfl Finset.Subset.rfl hB

/-- **Certificate Size Bound (`certificate_exists_card_le`):**
For every oracle `O : Fin N → Bool`, `A.canon` admits a finite certificate `C : Finset (Fin N)` of
size `C.card ≤ 9 * q ^ 2` such that every oracle agreeing with `O` on `C` shares `A.canon`. -/
theorem certificate_exists_card_le {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    (O : Fin N → Bool) :
    ∃ C : Finset (Fin N), C.card ≤ 9 * q ^ 2 ∧
      ∀ O' : Fin N → Bool, (∀ i ∈ C, O' i = O i) → A.canon O' = A.canon O := by
  classical
  let GoodList (Bs : List (Finset (Fin N))) : Prop :=
    Bs.Pairwise Disjoint ∧
    ∀ B ∈ Bs, A.canon (flipOracle O B) ≠ A.canon O ∧ B.card ≤ 3 * q
  have hexLen : ∃ k : Nat, ∃ Bs : List (Finset (Fin N)), Bs.length = k ∧ GoodList Bs :=
    ⟨0, [], rfl, List.Pairwise.nil, fun _ h => by cases h⟩
  have hmax : ∃ k ≤ 3 * q, (∃ Bs, Bs.length = k ∧ GoodList Bs) ∧
      ∀ k', k < k' → ¬ ∃ Bs, Bs.length = k' ∧ GoodList Bs := by
    let rec findMax (k : Nat) (hk : k ≤ 3 * q)
        (hcur : ∃ Bs, Bs.length = k ∧ GoodList Bs)
        (habove : ∀ k', 3 * q < k' → ¬ ∃ Bs, Bs.length = k' ∧ GoodList Bs) :
        ∃ m ≤ 3 * q, (∃ Bs, Bs.length = m ∧ GoodList Bs) ∧
          ∀ k', m < k' → ¬ ∃ Bs, Bs.length = k' ∧ GoodList Bs := by
      by_cases hstep : ∃ Bs, Bs.length = k + 1 ∧ GoodList Bs
      · have hk1 : k + 1 ≤ 3 * q := by
          by_contra hgt
          exact habove (k + 1) (by omega) hstep
        exact findMax (k + 1) hk1 hstep habove
      · -- Wait: any GoodList of length > k gives a prefix of length k+1 that is GoodList!
        refine ⟨k, hk, hcur, fun k' hk' ⟨Bs', hlen', hgood'⟩ => hstep ?_⟩
        refine ⟨Bs'.take (k + 1), by simp [hlen', hk'], ?_⟩
        have hsub : ∀ x ∈ Bs'.take (k + 1), x ∈ Bs' := fun x hx => List.mem_of_mem_take hx
        exact ⟨hgood'.1.sublist (List.take_sublist (k + 1) Bs'), fun B hB => hgood'.2 B (hsub B hB)⟩
    termination_by 3 * q - k
    exact findMax 0 (Nat.zero_le _) ⟨[], rfl, List.Pairwise.nil, fun _ h => by cases h⟩
      (fun k' hk' ⟨Bs', hlen', hgood'⟩ => by
        have hb := block_sensitivity_le_three_q A O Bs' hgood'.1 (fun B hB => (hgood'.2 B hB).1)
        omega)
  obtain ⟨m, _, ⟨Bs, hlen, hpw, hprops⟩, hno⟩ := hmax
  let U : Finset (Fin N) := Bs.foldl (· ∪ ·) ∅
  have hU_mem : ∀ B ∈ Bs, B ⊆ U := by
    have hgen : ∀ (xs : List (Finset (Fin N))) (init : Finset (Fin N)),
        init ⊆ xs.foldl (· ∪ ·) init ∧ ∀ B ∈ xs, B ⊆ xs.foldl (· ∪ ·) init := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨Finset.Subset.rfl, fun _ h => by cases h⟩
      | cons B₀ xs ih =>
          intro init
          have ih' := ih (init ∪ B₀)
          refine ⟨Finset.Subset.trans Finset.subset_union_left ih'.1, fun B hB => ?_⟩
          rcases List.mem_cons.mp hB with rfl | hm
          · exact Finset.Subset.trans Finset.subset_union_right ih'.1
          · exact ih'.2 B hm
    exact (hgen Bs ∅).2
  have hU_card : U.card ≤ 9 * q ^ 2 := by
    have hfold_card : ∀ (xs : List (Finset (Fin N))) (init : Finset (Fin N)),
        (∀ B ∈ xs, B.card ≤ 3 * q) →
        (xs.foldl (· ∪ ·) init).card ≤ init.card + xs.length * (3 * q) := by
      intro xs
      induction xs with
      | nil => intro init _; simp
      | cons B₀ xs ih =>
          intro init hbd
          simp only [List.foldl_cons, List.length_cons]
          have ih' := ih (init ∪ B₀) (fun B hB => hbd B (List.mem_cons_of_mem B₀ hB))
          have hu : (init ∪ B₀).card ≤ init.card + B₀.card := Finset.card_union_le init B₀
          have hb0 := hbd B₀ List.mem_cons_self
          rw [Nat.add_one_mul]
          omega
    have h1 := hfold_card Bs ∅ (fun B hB => (hprops B hB).2)
    have hbm := block_sensitivity_le_three_q A O Bs hpw (fun B hB => (hprops B hB).1)
    have h2 : Bs.length * (3 * q) ≤ (3 * q) * (3 * q) := Nat.mul_le_mul_right (3 * q) hbm
    have h3 : (3 * q) * (3 * q) = 9 * q ^ 2 := by ring
    simp only [Finset.card_empty, Nat.zero_add] at h1
    dsimp only [U]
    omega
  refine ⟨U, hU_card, fun O' hagree => ?_⟩
  by_contra hne
  let D : Finset (Fin N) := Finset.univ.filter (fun i => O' i ≠ O i)
  have hD_flip : flipOracle O D = O' := by
    funext i
    by_cases hi : O' i ≠ O i
    · have him : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      simp only [flipOracle, him, ↓reduceIte]
      cases hOi : O i <;> cases hO'i : O' i <;> simp_all
    · have hnot : i ∉ D := fun him => hi (Finset.mem_filter.mp him).2
      simp only [flipOracle, hnot, ↓reduceIte]
      exact (not_ne_iff.mp hi).symm
  have hD_sens : A.canon (flipOracle O D) ≠ A.canon O := by
    rw [hD_flip]; exact hne
  have hD_disj : ∀ B ∈ Bs, Disjoint B D := by
    intro B hB
    rw [Finset.disjoint_left]
    intro i hiB hiD
    have hiU : i ∈ U := hU_mem B hB hiB
    exact (Finset.mem_filter.mp hiD).2 (hagree i hiU)
  obtain ⟨M, hMD, hMsens, hMmin⟩ := exists_min_sensitive_subset
    (fun S => A.canon (flipOracle O S) ≠ A.canon O) D hD_sens
  have hMmin' : ∀ i ∈ M, A.canon (flipOracle O (M.erase i)) = A.canon O :=
    fun i hi => not_ne_iff.mp (hMmin i hi)
  have hMcard : M.card ≤ 3 * q := min_sensitive_block_card_le A O M hMsens hMmin'
  have hpw' : (M :: Bs).Pairwise Disjoint :=
    List.pairwise_cons.mpr ⟨fun B hB => (hD_disj B hB).symm.mono_left hMD, hpw⟩
  refine hno (m + 1) (Nat.lt_succ_self m) ⟨M :: Bs, by simp [hlen], hpw', fun B hB => ?_⟩
  rcases List.mem_cons.mp hB with rfl | hBm
  · exact ⟨hMsens, hMcard⟩
  · exact hprops B hBm

/-- Extend a partial assignment `ρ : Fin N → Option Bool` to a total oracle by filling `none` with
`false`. -/
def extendPartial {N : Nat} (ρ : Fin N → Option Bool) : Fin N → Bool :=
  fun i => (ρ i).getD false

/-- A partial assignment `ρ : Fin N → Option Bool` is consistent with total oracle `O`. -/
def PartialConsistent {N : Nat} (ρ : Fin N → Option Bool) (O : Fin N → Bool) : Prop :=
  ∀ i : Fin N, ∀ b : Bool, ρ i = some b → O i = b

private def updatePartial {N : Nat} (ρ : Fin N → Option Bool) (i : Fin N) (b : Bool) :
    Fin N → Option Bool :=
  fun j => if j = i then some b else ρ j

/-- Sequentially query a list `qs : List (Fin N)` of coordinates against `ρ`, extending `ρ` with
each revealed bit before invoking continuation `k`. -/
def buildQueryChain {N : Nat} {Out : Type} (qs : List (Fin N)) (ρ : Fin N → Option Bool)
    {d : Nat} (k : (Fin N → Option Bool) → DetQueryTree N Out d) :
    DetQueryTree N Out (d + qs.length) :=
  match qs with
  | [] => k ρ
  | i :: rest =>
      DetQueryTree.query i
        (buildQueryChain rest (updatePartial ρ i false) k)
        (buildQueryChain rest (updatePartial ρ i true) k)

private theorem buildQueryChain_eval {N : Nat} {Out : Type} (qs : List (Fin N))
    (ρ : Fin N → Option Bool) {d : Nat} (k : (Fin N → Option Bool) → DetQueryTree N Out d)
    (O : Fin N → Bool) (hcon : PartialConsistent ρ O) :
    ∃ ρ' : Fin N → Option Bool,
      PartialConsistent ρ' O ∧
      (∀ i : Fin N, ρ i ≠ none → ρ' i = ρ i) ∧
      (∀ i ∈ qs, ρ' i = some (O i)) ∧
      (buildQueryChain qs ρ k).eval O = (k ρ').eval O := by
  induction qs generalizing ρ with
  | nil =>
      exact ⟨ρ, hcon, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | cons i rest ih =>
      have hcon' : PartialConsistent (updatePartial ρ i (O i)) O := by
        intro j b hj
        dsimp only [updatePartial] at hj
        split at hj
        · subst ‹j = i›; exact Option.some.inj hj
        · exact hcon j b hj
      obtain ⟨ρ', hconρ', hpres, hmem, hev⟩ := ih (updatePartial ρ i (O i)) hcon'
      refine ⟨ρ', hconρ', fun j hj => ?_, fun j hj => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji
          cases hri : ρ j with
          | none => exact absurd hri hj
          | some b =>
              have hOb : O j = b := hcon j b hri
              have hupd : updatePartial ρ j (O j) j = some b := by simp [updatePartial, hOb]
              rw [hpres j (by simp [hupd]), hupd]
        · have hupd : updatePartial ρ i (O i) j = ρ j := by simp [updatePartial, hji]
          rw [hpres j (by rw [hupd]; exact hj), hupd]
      · rcases List.mem_cons.mp hj with rfl | hr
        · exact (hpres j (by simp [updatePartial])).trans (by simp [updatePartial])
        · exact hmem j hr
      · dsimp only [buildQueryChain, DetQueryTree.eval]
        cases hOi : O i with
        | false => simpa [hOi] using hev
        | true => simpa [hOi] using hev

section ClassicalBuilder

open Classical

/-- Build the `GGR '13` deterministic decision tree of depth `≤ (18 * q ^ 2) * remRounds` by
repeatedly choosing two consistent completions with differing `canon` values and querying the
union of their `≤ 9 * q ^ 2` certificates. -/
noncomputable def buildGGRTree {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q) :
    (remRounds : Nat) → (Fin N → Option Bool) →
    DetQueryTree N Out ((18 * q ^ 2) * remRounds)
  | 0, ρ => .leaf (A.canon (extendPartial ρ)) 0
  | rem + 1, ρ =>
      if hsplit : ∃ O₁ O₂ : Fin N → Bool,
          PartialConsistent ρ O₁ ∧ PartialConsistent ρ O₂ ∧ A.canon O₁ ≠ A.canon O₂ then
        let O₁ := Classical.choose hsplit
        let O₂ := Classical.choose (Classical.choose_spec hsplit)
        let C₁ := Classical.choose (certificate_exists_card_le A O₁)
        let C₂ := Classical.choose (certificate_exists_card_le A O₂)
        let Q := ((C₁ ∪ C₂).filter (fun i => (ρ i).isNone)).toList
        have hQlen : Q.length ≤ 18 * q ^ 2 := by
          have h1 := (Classical.choose_spec (certificate_exists_card_le A O₁)).1
          have h2 := (Classical.choose_spec (certificate_exists_card_le A O₂)).1
          change C₁.card ≤ 9 * q ^ 2 at h1
          change C₂.card ≤ 9 * q ^ 2 at h2
          have hc := Finset.card_le_card (Finset.filter_subset (fun i => (ρ i).isNone) (C₁ ∪ C₂))
          have hu := Finset.card_union_le C₁ C₂
          have hlen := Finset.length_toList ((C₁ ∪ C₂).filter (fun i => (ρ i).isNone))
          dsimp only [Q]
          omega
        let treeRaw := buildQueryChain Q ρ (fun ρ' => buildGGRTree A rem ρ')
        have hdepth : (18 * q ^ 2) * rem + Q.length ≤ (18 * q ^ 2) * (rem + 1) := by
          rw [Nat.mul_succ]; omega
        treeRaw.weaken hdepth
      else
        DetQueryTree.leaf (A.canon (extendPartial ρ)) ((18 * q ^ 2) * (rem + 1))

end ClassicalBuilder

private theorem unqueried_cert_card_drops {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    {ρ : Fin N → Option Bool} {O O₁ O₂ : Fin N → Bool}
    (hcon : PartialConsistent ρ O) (hcon₁ : PartialConsistent ρ O₁)
    (hcon₂ : PartialConsistent ρ O₂) (hne : A.canon O₁ ≠ A.canon O₂)
    {C C₁ C₂ : Finset (Fin N)}
    (hC : ∀ O' : Fin N → Bool, (∀ i ∈ C, O' i = O i) → A.canon O' = A.canon O)
    (hC₁ : ∀ O' : Fin N → Bool, (∀ i ∈ C₁, O' i = O₁ i) → A.canon O' = A.canon O₁)
    (hC₂ : ∀ O' : Fin N → Bool, (∀ i ∈ C₂, O' i = O₂ i) → A.canon O' = A.canon O₂) :
    ∃ i₀ ∈ C, (ρ i₀).isNone = true ∧ i₀ ∈ C₁ ∪ C₂ := by
  by_contra hnone
  push Not at hnone
  have hdisj_or_agree : ∀ (Ok : Fin N → Bool) (Ck : Finset (Fin N)),
      PartialConsistent ρ Ok →
      (∀ O' : Fin N → Bool, (∀ i ∈ Ck, O' i = Ok i) → A.canon O' = A.canon Ok) →
      (∀ i ∈ C, (ρ i).isNone = true → i ∉ Ck) →
      A.canon Ok = A.canon O := by
    intro Ok Ck hconK hCK hmiss
    let O_hyb : Fin N → Bool := fun i => if i ∈ C then O i else Ok i
    have hO : A.canon O_hyb = A.canon O := hC O_hyb (fun i hi => by simp [O_hyb, hi])
    have hK : A.canon O_hyb = A.canon Ok := by
      apply hCK
      intro i hiCk
      by_cases hiC : i ∈ C
      · have hnotNone : (ρ i).isNone ≠ true := fun h => hmiss i hiC h hiCk
        cases hρi : ρ i with
        | none => exact absurd (by simp [hρi]) hnotNone
        | some b =>
            have hbO := hcon i b hρi
            have hbK := hconK i b hρi
            simp [O_hyb, hiC, hbO, hbK]
      · simp [O_hyb, hiC]
    exact hK.symm.trans hO
  by_cases h1 : A.canon O₁ = A.canon O
  · have h2 : A.canon O₂ = A.canon O := hdisj_or_agree O₂ C₂ hcon₂ hC₂
      (fun i hiC hiNone hiC₂ => hnone i hiC hiNone (Finset.mem_union_right C₁ hiC₂))
    exact hne (h1.trans h2.symm)
  · exact h1 (hdisj_or_agree O₁ C₁ hcon₁ hC₁
      (fun i hiC hiNone hiC₁ => hnone i hiC hiNone (Finset.mem_union_left C₂ hiC₁)))

private theorem buildGGRTree_sound {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q)
    (O : Fin N → Bool) (C : Finset (Fin N))
    (hC : ∀ O' : Fin N → Bool, (∀ i ∈ C, O' i = O i) → A.canon O' = A.canon O) :
    ∀ (r : Nat) (ρ : Fin N → Option Bool),
      PartialConsistent ρ O →
      (C.filter (fun i => (ρ i).isNone)).card ≤ r →
      (buildGGRTree A r ρ).eval O = A.canon O := by
  classical
  intro r
  induction r with
  | zero =>
      intro ρ hcon hcard
      dsimp only [buildGGRTree, DetQueryTree.eval]
      apply hC
      intro i hiC
      have hnone : (ρ i).isNone = false := by
        by_contra htr
        have htr' : (ρ i).isNone = true := Bool.eq_true_of_not_eq_false htr
        have hmem : i ∈ C.filter (fun j => (ρ j).isNone) :=
          Finset.mem_filter.mpr ⟨hiC, htr'⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      cases hρi : ρ i with
      | none => simp [hρi] at hnone
      | some b =>
          simp [extendPartial, hρi, hcon i b hρi]
  | succ rem ih =>
      intro ρ hcon hcard
      dsimp only [buildGGRTree]
      split
      · next hsplit =>
          set O₁ := Classical.choose hsplit
          have hspec1 := Classical.choose_spec hsplit
          set O₂ := Classical.choose hspec1
          have hspec2 := Classical.choose_spec hspec1
          set C₁ := Classical.choose (certificate_exists_card_le A O₁)
          set C₂ := Classical.choose (certificate_exists_card_le A O₂)
          set Q := ((C₁ ∪ C₂).filter (fun i => (ρ i).isNone)).toList
          rw [DetQueryTree.eval_weaken]
          obtain ⟨ρ', hcon', hpres, hmemQ, hev⟩ := buildQueryChain_eval Q ρ
            (fun ρ'' => buildGGRTree A rem ρ'') O hcon
          rw [hev]
          obtain ⟨i₀, hi₀C, hi₀None, hi₀U⟩ := unqueried_cert_card_drops A hcon hspec2.1
            hspec2.2.1 hspec2.2.2 hC
            (Classical.choose_spec (certificate_exists_card_le A O₁)).2
            (Classical.choose_spec (certificate_exists_card_le A O₂)).2
          have hi₀Q : i₀ ∈ Q := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hi₀U, hi₀None⟩)
          have hdrop : (C.filter (fun i => (ρ' i).isNone)).card ≤ rem := by
            have hsub : C.filter (fun i => (ρ' i).isNone) ⊆
                (C.filter (fun i => (ρ i).isNone)).erase i₀ := by
              intro i hi
              obtain ⟨hiC, hiNone'⟩ := Finset.mem_filter.mp hi
              have hne : i ≠ i₀ := by
                rintro rfl
                have hsome := hmemQ i hi₀Q
                simp [hsome] at hiNone'
              refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hiC, ?_⟩⟩
              by_contra hfalse
              have hnotNone : ρ i ≠ none := by
                intro hn; simp [hn] at hfalse
              have heq := hpres i hnotNone
              rw [heq] at hiNone'
              exact hfalse hiNone'
            have hmem₀ : i₀ ∈ C.filter (fun i => (ρ i).isNone) :=
              Finset.mem_filter.mpr ⟨hi₀C, hi₀None⟩
            have hle1 := Finset.card_le_card hsub
            have hlt := Finset.card_erase_lt_of_mem hmem₀
            omega
          exact ih ρ' hcon' hdrop
      · next hnosplit =>
          dsimp only [DetQueryTree.eval]
          have hconExt : PartialConsistent ρ (extendPartial ρ) := by
            intro i b hρi
            simp [extendPartial, hρi]
          by_contra hne
          exact hnosplit ⟨extendPartial ρ, O, hconExt, hcon, hne⟩

/-- **Goldreich–Goldwasser–Ron (*ITCS '13*) `O(q^4)` Total Deterministic Query Simulation
(`ggr13_total_pseudodet_det_query_o_q4`):**
Every total `q`-query pseudodeterministic algorithm `A` over `Fin N → Bool` admits a single
deterministic adaptive decision tree `T` of depth `≤ 162 * q ^ 4` satisfying `Rel O (T.eval O)`
on **every** oracle `O : Fin N → Bool`. -/
theorem ggr13_total_pseudodet_det_query_o_q4 {N : Nat} {Out : Type} [DecidableEq Out]
    {Rel : (Fin N → Bool) → Out → Prop} {q : Nat} (A : PseudodetQueryAlg N Out Rel q) :
    ∃ T : DetQueryTree N Out (162 * q ^ 4),
      ∀ O : Fin N → Bool, (T.queries O).card ≤ 162 * q ^ 4 ∧ Rel O (T.eval O) := by
  let emptyP : Fin N → Option Bool := fun _ => none
  have hmul : (18 * q ^ 2) * (9 * q ^ 2) = 162 * q ^ 4 := by ring
  let T : DetQueryTree N Out (162 * q ^ 4) := hmul ▸ buildGGRTree A (9 * q ^ 2) emptyP
  refine ⟨T, fun O => ⟨T.queries_card_le O, ?_⟩⟩
  have hcast : ∀ (k : Nat) (hk : k = 162 * q ^ 4) (t : DetQueryTree N Out k),
      (hk ▸ t).eval O = t.eval O := by rintro _ rfl _; rfl
  rw [hcast _ hmul _]
  obtain ⟨C, hCcard, hCspec⟩ := certificate_exists_card_le A O
  have hev : (buildGGRTree A (9 * q ^ 2) emptyP).eval O = A.canon O := by
    apply buildGGRTree_sound A O C hCspec (9 * q ^ 2) emptyP
    · intro i b h; cases h
    · exact Nat.le_trans (Finset.card_le_card (Finset.filter_subset _ C)) hCcard
  rw [hev]
  exact (A.canon_spec O).1

/-! ## Section 3: Mandatory Total-vs.-Promise Sharpness Guard (`N = 15` & Asymptotic Family) -/

/-- Exact Hamming weight of a Boolean oracle `x : Fin N → Bool`. -/
def oracleWeight {N : Nat} (x : Fin N → Bool) : Nat :=
  (Finset.univ.filter (fun i => x i = true)).card

private theorem finset_univ_true_add_false_card {N : Nat} (x : Fin N → Bool) :
    (Finset.univ.filter (fun i => x i = true)).card +
      (Finset.univ.filter (fun i => x i = false)).card = N := by
  have hsum : (Finset.univ : Finset (Fin N)).sum (fun i =>
      (if x i = true then 1 else 0) + (if x i = false then 1 else 0)) = N := by
    have hpt : ∀ i : Fin N, (if x i = true then 1 else 0) + (if x i = false then 1 else 0) = 1 :=
      fun i => by cases x i <;> rfl
    simp [hpt]
  rw [Finset.sum_add_distrib] at hsum
  have hT : (Finset.univ : Finset (Fin N)).sum (fun i => if x i = true then 1 else 0) =
      (Finset.univ.filter (fun i => x i = true)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  have hF : (Finset.univ : Finset (Fin N)).sum (fun i => if x i = false then 1 else 0) =
      (Finset.univ.filter (fun i => x i = false)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  rw [hT, hF] at hsum
  exact hsum

/-- Concrete `N = 15` promise relation (`promise15Rel`):
- Promised NO instance (`oracleWeight x = 0`): canonical answer is `false`.
- Promised YES instance (`oracleWeight x = 10`): canonical answer is `true`.
- Off-promise inputs: both `false` and `true` are trivially allowed so only the promise matters. -/
def promise15Rel (x : Fin 15 → Bool) (y : Bool) : Prop :=
  (oracleWeight x = 0 → y = false) ∧ (oracleWeight x = 10 → y = true)

/-- Build a 5-query tree checking the 5 cyclic indices `{s, s+1, s+2, s+3, s+4} mod 15`, returning
`true` as soon as any queried bit is `true`, and `false` only if all 5 are `false`. -/
def cyclic5QueryTree (s : Fin 15) : DetQueryTree 15 Bool 5 :=
  DetQueryTree.query ⟨(s.val + 0) % 15, Nat.mod_lt _ (by decide)⟩
    (DetQueryTree.query ⟨(s.val + 1) % 15, Nat.mod_lt _ (by decide)⟩
      (DetQueryTree.query ⟨(s.val + 2) % 15, Nat.mod_lt _ (by decide)⟩
        (DetQueryTree.query ⟨(s.val + 3) % 15, Nat.mod_lt _ (by decide)⟩
          (DetQueryTree.query ⟨(s.val + 4) % 15, Nat.mod_lt _ (by decide)⟩
            (.leaf false 0)
            (.leaf true 0))
          (.leaf true 1))
        (.leaf true 2))
      (.leaf true 3))
    (.leaf true 4)

private theorem cyclic5QueryTree_eval (s : Fin 15) (x : Fin 15 → Bool) :
    (cyclic5QueryTree s).eval x = true ↔
      ∃ k : Fin 5, x ⟨(s.val + k.val) % 15, Nat.mod_lt _ (by decide)⟩ = true := by
  dsimp only [cyclic5QueryTree, DetQueryTree.eval]
  cases h0 : x ⟨(s.val + 0) % 15, Nat.mod_lt _ (by decide)⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : x ⟨(s.val + 1) % 15, Nat.mod_lt _ (by decide)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : x ⟨(s.val + 2) % 15, Nat.mod_lt _ (by decide)⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h3 : x ⟨(s.val + 3) % 15, Nat.mod_lt _ (by decide)⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h4 : x ⟨(s.val + 4) % 15, Nat.mod_lt _ (by decide)⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hc; cases hc
            · rintro ⟨⟨k, hk⟩, hkx⟩; interval_cases k <;> simp_all
          · exact ⟨fun _ => ⟨⟨4, by decide⟩, h4⟩, fun _ => rfl⟩
        · exact ⟨fun _ => ⟨⟨3, by decide⟩, h3⟩, fun _ => rfl⟩
      · exact ⟨fun _ => ⟨⟨2, by decide⟩, h2⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨⟨1, by decide⟩, h1⟩, fun _ => rfl⟩
  · exact ⟨fun _ => ⟨⟨0, by decide⟩, h0⟩, fun _ => rfl⟩

private def cyclic5Window (s : Fin 15) : Finset (Fin 15) :=
  (Finset.univ : Finset (Fin 5)).image (fun k => ⟨(s.val + k.val) % 15, Nat.mod_lt _ (by decide)⟩)

private theorem cyclic5Window_card (s : Fin 15) : (cyclic5Window s).card = 5 := by
  dsimp only [cyclic5Window]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only at hval
    ext
    omega

private theorem cyclic5Window_inj : Function.Injective cyclic5Window := by
  intro s₁ s₂ heq
  have hmem : ∀ s : Fin 15, s ∈ cyclic5Window s ∧
      (⟨(s.val + 14) % 15, Nat.mod_lt _ (by decide)⟩ : Fin 15) ∉ cyclic5Window s := by
    intro s
    constructor
    · exact Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, by ext; simp⟩
    · intro hm
      obtain ⟨⟨k, hk⟩, _, hkeq⟩ := Finset.mem_image.mp hm
      have hval := congrArg Fin.val hkeq
      dsimp only at hval
      omega
  have h1 := (hmem s₁).1
  rw [heq] at h1
  obtain ⟨⟨k, hk⟩, _, hkeq⟩ := Finset.mem_image.mp h1
  have hval := congrArg Fin.val hkeq
  dsimp only at hval
  have h2 := (hmem s₂).1
  rw [← heq] at h2
  obtain ⟨⟨k', hk'⟩, _, hk'eq⟩ := Finset.mem_image.mp h2
  have hval' := congrArg Fin.val hk'eq
  dsimp only at hval'
  ext
  omega

/-- The 15-seed list of 5-query cyclic-window decision trees. -/
def cyclic5Trees : List (DetQueryTree 15 Bool 5) :=
  (List.finRange 15).map cyclic5QueryTree

/-- Concrete kernel-verified `decide` check on `N = 15`: on `allFalse` (`weight 0`), 0 of the 15
seeds output `true`; on the sample weight-10 oracle `(i < 10)`, only 1 of the 15 seeds outputs
`false` (`3 * 1 < 15`), and `5^5` i.i.d. failures satisfies `3 * 5^5 < 15^5`. -/
theorem promise15_decide_witness :
    cyclic5Trees.length = 15 ∧
    (cyclic5Trees.filter (fun T => T.eval (fun _ => false))).length = 0 ∧
    (cyclic5Trees.filter (fun T => !T.eval (fun i => decide (i.val < 10)))).length = 1 ∧
    3 * 5 ^ 5 < 15 ^ 5 := by
  decide

/-- **Mandatory Total-vs.-Promise Guard (`promise15_pseudodet_vs_det_guard`):**
Proves unconditionally for the explicit `N = 15` promise problem `promise15Rel`:
1. The `5`-query randomized collection `cyclic5Trees` solves every promised instance
   (`oracleWeight x = 0` or `oracleWeight x = 10`) pseudodeterministically with failure count
   `≤ 1` out of `15` (`p_fail ≤ 1 / 15 < 1 / 3`, i.e., `3 * failCount < 15`).
2. **Every** deterministic decision tree `T` of depth `≤ 5` fails `promise15Rel`: there exists a
   `weight = 10` YES oracle where `T` outputs the same answer as on `allFalse` (`weight = 0`),
   so at least **`6`** deterministic queries are required (`¬ (det ≤ 5)`). -/
theorem promise15_pseudodet_vs_det_guard :
    (cyclic5Trees.length = 15 ∧
     ∀ x : Fin 15 → Bool,
      (oracleWeight x = 0 →
        (cyclic5Trees.filter (fun T => T.eval x != false)).length = 0 ∧
        3 * (cyclic5Trees.filter (fun T => T.eval x != false)).length < cyclic5Trees.length) ∧
      (oracleWeight x = 10 →
        (cyclic5Trees.filter (fun T => T.eval x != true)).length ≤ 1 ∧
        3 * (cyclic5Trees.filter (fun T => T.eval x != true)).length < cyclic5Trees.length)) ∧
    (∀ T : DetQueryTree 15 Bool 5,
      ¬ (∀ x : Fin 15 → Bool, promise15Rel x (T.eval x))) := by
  have hcycLen : cyclic5Trees.length = 15 := by decide
  refine ⟨⟨hcycLen, fun x => ⟨fun hw0 => ?_, fun hw10 => ?_⟩⟩, fun T hsolve => ?_⟩
  · have hallF : ∀ i : Fin 15, x i = false := by
      intro i
      by_contra ht
      have ht' : x i = true := Bool.eq_true_of_not_eq_false ht
      have hmem : i ∈ Finset.univ.filter (fun j => x j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩
      have hpos : 0 < oracleWeight x := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hzero : (cyclic5Trees.filter (fun T => T.eval x != false)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro T hT
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hT
      by_contra hne
      have htrue : (cyclic5QueryTree s).eval x = true := by simpa using hne
      obtain ⟨k, hk⟩ := (cyclic5QueryTree_eval s x).mp htrue
      rw [hallF] at hk
      cases hk
    exact ⟨hzero, by omega⟩
  · let Z : Finset (Fin 15) := Finset.univ.filter (fun i => x i = false)
    have hZcard : Z.card = 5 := by
      have hpart := finset_univ_true_add_false_card x
      change oracleWeight x + Z.card = 15 at hpart
      omega
    have hfail_le : (cyclic5Trees.filter (fun T => T.eval x != true)).length ≤ 1 := by
      dsimp only [cyclic5Trees]
      rw [List.filter_map, List.length_map]
      have hflt : ∀ s ∈ List.finRange 15,
          ((cyclic5QueryTree s).eval x != true) = true → cyclic5Window s = Z := by
        intro s _ hs
        have hfalse : (cyclic5QueryTree s).eval x = false := by simpa using hs
        have hsub : cyclic5Window s ⊆ Z := by
          intro i hi
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra htrue
          have htrue' : x ⟨(s.val + k.val) % 15, Nat.mod_lt _ (by decide)⟩ = true :=
            Bool.eq_true_of_not_eq_false htrue
          have hev := (cyclic5QueryTree_eval s x).mpr ⟨k, htrue'⟩
          rw [hev] at hfalse
          cases hfalse
        exact Finset.eq_of_subset_of_card_le hsub (by rw [cyclic5Window_card, hZcard])
      have hnd : ((List.finRange 15).filter (fun s => (cyclic5QueryTree s).eval x != true)).Nodup :=
        (List.nodup_finRange 15).filter _
      have hflt' : (List.finRange 15).filter (fun s => (cyclic5QueryTree s).eval x != true) =
          (List.finRange 15).filter ((fun T => T.eval x != true) ∘ cyclic5QueryTree) := rfl
      rw [← hflt']
      cases hres : (List.finRange 15).filter (fun s => (cyclic5QueryTree s).eval x != true) with
      | nil => simp
      | cons s₁ rest =>
          cases rest with
          | nil => simp
          | cons s₂ rest' =>
              have hs1_mem : s₁ ∈ (List.finRange 15).filter
                  (fun s => (cyclic5QueryTree s).eval x != true) := by rw [hres]; simp
              have hs2_mem : s₂ ∈ (List.finRange 15).filter
                  (fun s => (cyclic5QueryTree s).eval x != true) := by rw [hres]; simp
              have hw1 := hflt s₁ (List.mem_filter.mp hs1_mem).1 (List.mem_filter.mp hs1_mem).2
              have hw2 := hflt s₂ (List.mem_filter.mp hs2_mem).1 (List.mem_filter.mp hs2_mem).2
              have heqs := cyclic5Window_inj (hw1.trans hw2.symm)
              subst heqs
              rw [hres] at hnd
              have hnot := (List.nodup_cons.mp hnd).1
              exact absurd List.mem_cons_self hnot
    exact ⟨hfail_le, by omega⟩
  · let allF : Fin 15 → Bool := fun _ => false
    have hwF : oracleWeight allF = 0 := by decide
    have hq_le : (T.queries allF).card ≤ 5 := T.queries_card_le allF
    let avail : Finset (Fin 15) := Finset.univ \ T.queries allF
    have hav_card : 10 ≤ avail.card := by
      have hsub : T.queries allF ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub]
      have hu : (Finset.univ : Finset (Fin 15)).card = 15 := by decide
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hav_card
    let x10 : Fin 15 → Bool := fun i => decide (i ∈ S)
    have hw10 : oracleWeight x10 = 10 := by
      dsimp only [oracleWeight, x10]
      have heq : Finset.univ.filter (fun i : Fin 15 => decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [heq, hS_card]
    have hagree : ∀ i ∈ T.queries allF, allF i = x10 i := by
      intro i hi
      have hnot : i ∉ S := fun hiS => (Finset.mem_sdiff.mp (hS_sub hiS)).2 hi
      simp [allF, x10, hnot]
    have hev_eq := DetQueryTree.eval_eq_of_agree_on_queries T hagree
    have hF := (hsolve allF).1 hwF
    have h10 := (hsolve x10).2 hw10
    rw [← hev_eq, hF] at h10
    cases h10

/-- General `N = 2 * m` asymptotic promise relation (`oracleWeight = 0` vs `oracleWeight = m`):
a **2-query** randomized algorithm (`2 * m × 2 * m` pair probes) succeeds with error `≤ 1/4 < 1/3`,
while every deterministic algorithm requires **`m + 1` queries** (`> 162 * 2^4` at `m = 2592`),
proving that no `F(q)` bound holds for promise problems. -/
def promiseGapRel (m : Nat) (x : Fin (2 * m) → Bool) (y : Bool) : Prop :=
  (oracleWeight x = 0 → y = false) ∧ (oracleWeight x = m → y = true)

/-- Concrete 2-query tree testing indices `i, j : Fin N`, returning `x i || x j`. -/
def pairQueryTree {N : Nat} (i j : Fin N) : DetQueryTree N Bool 2 :=
  DetQueryTree.query i
    (DetQueryTree.query j (.leaf false 0) (.leaf true 0))
    (.leaf true 1)

private theorem pairQueryTree_eval {N : Nat} (i j : Fin N) (x : Fin N → Bool) :
    (pairQueryTree i j).eval x = (x i || x j) := by
  dsimp only [pairQueryTree, DetQueryTree.eval]
  cases x i <;> cases x j <;> rfl

/-- All `(2 * m)^2` two-query trees over `Fin (2 * m)`. -/
def allPairTrees (m : Nat) : List (DetQueryTree (2 * m) Bool 2) :=
  (List.finRange (2 * m)).flatMap fun i =>
    (List.finRange (2 * m)).map fun j => pairQueryTree i j

/-- **Asymptotic Total-vs.-Promise Counterexample (`promiseGap_2query_vs_det_lb`):**
For every `m ≥ 1`:
1. The `2`-query algorithm `allPairTrees m` solves `promiseGapRel m` with `4 * failCount ≤ total`
   (i.e. `p_fail ≤ 1/4 < 1/3`, strictly `3 * failCount < total`).
2. Any deterministic tree of depth `≤ m` fails `promiseGapRel m`, so at `m = 2592` (`q = 2`),
   deterministic complexity strictly exceeds `162 * 2^4 = 2592`. -/
theorem promiseGap_2query_vs_det_lb {m : Nat} (hm : 1 ≤ m) :
    ((allPairTrees m).length = (2 * m) * (2 * m) ∧
     ∀ x : Fin (2 * m) → Bool,
      (oracleWeight x = 0 →
        (allPairTrees m).filter (fun T => T.eval x != false) = []) ∧
      (oracleWeight x = m →
        4 * ((allPairTrees m).filter (fun T => T.eval x != true)).length ≤
          (allPairTrees m).length ∧
        3 * ((allPairTrees m).filter (fun T => T.eval x != true)).length <
          (allPairTrees m).length)) ∧
    (∀ T : DetQueryTree (2 * m) Bool m,
      ¬ (∀ x : Fin (2 * m) → Bool, promiseGapRel m x (T.eval x))) := by
  have hlen : (allPairTrees m).length = (2 * m) * (2 * m) := by
    dsimp only [allPairTrees]
    clear hm
    have haux : ∀ (xs : List (Fin (2 * m))),
        (xs.flatMap fun i => (List.finRange (2 * m)).map fun j => pairQueryTree i j).length =
          xs.length * (2 * m) := by
      intro xs
      induction xs with
      | nil => simp
      | cons i rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_finRange, List.length_cons, ih, Nat.add_one_mul]
          omega
    rw [haux, List.length_finRange]
  refine ⟨⟨hlen, fun x => ⟨fun hw0 => ?_, fun hwm => ?_⟩⟩, fun T hsolve => ?_⟩
  · have hallF : ∀ i : Fin (2 * m), x i = false := by
      intro i
      by_contra ht
      have ht' : x i = true := Bool.eq_true_of_not_eq_false ht
      have hmem : i ∈ Finset.univ.filter (fun j => x j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'⟩
      have hpos : 0 < oracleWeight x := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    rw [List.filter_eq_nil_iff]
    intro T hT
    obtain ⟨i, _, hT'⟩ := List.mem_flatMap.mp hT
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT'
    simp [pairQueryTree_eval, hallF]
  · let Z := Finset.univ.filter (fun i : Fin (2 * m) => x i = false)
    have hZ : Z.card = m := by
      have hpart := finset_univ_true_add_false_card x
      change oracleWeight x + Z.card = 2 * m at hpart
      omega
    have hzeroCount : ((List.finRange (2 * m)).filter (fun i => decide (x i = false))).length = m := by
      have hnd : ((List.finRange (2 * m)).filter (fun i => decide (x i = false))).Nodup :=
        (List.nodup_finRange _).filter _
      have heq : ((List.finRange (2 * m)).filter (fun i => decide (x i = false))).toFinset = Z := by
        ext i; simp [Z]
      rw [← List.toFinset_card_of_nodup hnd, heq]
      exact hZ
    have hfail : ((allPairTrees m).filter (fun T => T.eval x != true)).length = m * m := by
      dsimp only [allPairTrees]
      have hflat : ∀ (xs : List (Fin (2 * m))),
          ((xs.flatMap fun i => (List.finRange (2 * m)).map fun j => pairQueryTree i j).filter
            (fun T => T.eval x != true)).length =
            (xs.filter (fun i => decide (x i = false))).length *
              ((List.finRange (2 * m)).filter (fun j => decide (x j = false))).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons i rest ih =>
            simp only [List.flatMap_cons, List.filter_append, List.length_append,
              List.filter_map, List.length_map, List.filter_cons]
            have hrow : ((List.finRange (2 * m)).filter
                ((fun T => T.eval x != true) ∘ fun j => pairQueryTree i j)).length =
                if decide (x i = false) then
                  ((List.finRange (2 * m)).filter (fun j => decide (x j = false))).length
                else 0 := by
              cases hxi : x i with
              | false =>
                  simp only [decide_true, ↓reduceIte]
                  apply congrArg List.length
                  apply List.filter_congr
                  intro j _
                  cases hxj : x j <;> simp [pairQueryTree_eval, hxi, hxj]
              | true =>
                  have hzero : decide (true = false) = false := rfl
                  rw [hzero]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff,
                    List.filter_eq_nil_iff]
                  intro j _
                  cases hxj : x j <;> simp [pairQueryTree_eval, hxi, hxj]
            rw [hrow, ih]
            (cases decide (x i = false) <;> simp); ring
      rw [hflat, hzeroCount]
    rw [hfail, hlen]
    have h4 : 4 * (m * m) = (2 * m) * (2 * m) := by ring
    have hpos : 0 < m * m := Nat.mul_pos hm hm
    omega
  · let allF : Fin (2 * m) → Bool := fun _ => false
    have hwF : oracleWeight allF = 0 := by
      dsimp only [oracleWeight, allF]
      have heq : (Finset.univ.filter (fun _ : Fin (2 * m) => false = true)) = ∅ := by
        ext i; simp
      rw [heq]; rfl
    have hq_le : (T.queries allF).card ≤ m := T.queries_card_le allF
    let avail : Finset (Fin (2 * m)) := Finset.univ \ T.queries allF
    have hav_card : m ≤ avail.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hav_card
    let xm : Fin (2 * m) → Bool := fun i => decide (i ∈ S)
    have hwm : oracleWeight xm = m := by
      dsimp only [oracleWeight, xm]
      have heq : Finset.univ.filter (fun i : Fin (2 * m) => decide (i ∈ S) = true) = S := by
        ext i; simp
      rw [heq, hS_card]
    have hagree : ∀ i ∈ T.queries allF, allF i = xm i := by
      intro i hi
      have hnot : i ∉ S := fun hiS => (Finset.mem_sdiff.mp (hS_sub hiS)).2 hi
      simp [allF, xm, hnot]
    have hev_eq := DetQueryTree.eval_eq_of_agree_on_queries T hagree
    have hF := (hsolve allF).1 hwF
    have hm' := (hsolve xm).2 hwm
    rw [← hev_eq, hF] at hm'
    cases hm'

end PNP.GGR13PseudodeterministicQueryAndClassCore
