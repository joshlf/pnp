/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hema87StrongExpHierCore

/-!
# Hemachandra (1987) Census Computation and `NP^{NE} ⊆ P^{NE}` Oracle Elimination

This module proves Flagship Theorems 1 and 2 of Lane A. Hemachandra, *"The Strong Exponential
Hierarchy Collapses"* (Structure in Complexity Theory 1987, `doi:10.1109/psct.1987.10319270`;
*J. Comput. System Sci.* **39**(3):299–322, 1989):

## Main Contents

1. **Oracle-Free Combinators and Environment-Threaded Oracle Substitution (Section 1):**
   - `allTrueProg`: oracle-free polynomial-time check that a word is unary `1^m`.
   - `polyUnaryProg c d`: oracle-free polynomial-time unary padding `1^{c * (|x| + 1)^d}`.
   - `extractWitnessKeys` and `memWitnessListProg`: oracle-free lookup testing membership in the
     first components of a pair-encoded witness list `W`.
   - `substOracleWithEnv`: syntactic replacement of every `.query` node in an `OracleProg` by an
     oracle-free environment-threaded simulator, with exact semantic preservation and multiplicative
     step bound (`runProg_substOracleWithEnv`).
   - Shared oracle-free certified-table verifier `verifyCertListProg pA cwA` (soundness,
     completeness, and exponential step bound).
2. **Flagship Theorem 1 — Census Threshold Language in `NE` and Exact Binary Search (Section 2):**
   - `censusThresholdLang A`: accepts canonical `⟨1^m, k⟩` iff `k ≤ oracleCensus A m`.
   - `censusThreshold_mem_NE`: `ConcreteNE A → ConcreteNE (censusThresholdLang A)`.
   - Executable binary search `computeCensus` and its `OracleProg` realization `computeCensusProg`,
     proving `computeCensus_exact` (`computeCensus (censusThresholdLang A) m = oracleCensus A m`)
     in exactly `m + 1` (`≤ m + 2`) adaptive queries of length `≤ 3 * m + 3` and `O((m + 1)^2)`
     deterministic steps across all oracles (`runProg_computeCensusProg`).
3. **Flagship Theorem 2 — Eliminating `NP` Over `NE` via Census + Single `NE` Query (Section 3):**
   - `AcceptWithCensusPred M A x m C`: existence of `C` distinct certified `YES`-instances of `A`
     of length `≤ m` together with an accepting computation witness `w` of `M(x)` when oracle queries
     are answered purely by membership in `T`.
   - `acceptWithCensus_iff_npOracle`: exact bidirectional equivalence
     `AcceptWithCensusPred M A x m (oracleCensus A m) ↔ M.accepts A x` whenever `M.tBound |x| ≤ m`.
   - `acceptWithCensus_mem_NE`: `ConcreteNE A → M.WellClocked → ConcreteNE (acceptWithCensusLang M A)`.
   - `np_ne_subset_p_ne_bounded` and `np_ne_subset_p_ne`: every `L ∈ NP^A` (`A ∈ NE`) is decided in
     `P^{NE}` using `M.tBound |x| + 2` adaptive queries total (`m + 1` census queries plus `1`
     acceptance query to `CensusNE(A) ⊕ AcceptWithCensus(M, A) ∈ NE`).
-/

set_option autoImplicit false

namespace PNP.Hema87

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle wordsUpTo mem_wordsUpTo_iff wordsUpTo_length_lt)

/-! ## Section 1: Oracle-Free Combinators & Environment-Threaded Oracle Substitution -/

private theorem unpairWord_fst_len_le {w a b : Word} (h : unpairWord w = some (a, b)) :
    a.length ≤ w.length := by
  have heq := unpairWord_sound h
  have hlen := congrArg List.length heq
  simp only [pairWord_length] at hlen
  omega

private theorem unpairWord_snd_len_le {w a b : Word} (h : unpairWord w = some (a, b)) :
    b.length ≤ w.length := by
  have heq := unpairWord_sound h
  have hlen := congrArg List.length heq
  simp only [pairWord_length] at hlen
  omega

private def allTrueStep : OracleProg :=
  .ite (.isNil (.fst (.snd .id)))
    (.snd .id)
    (.pair (.tail (.fst (.snd .id)))
      (.andB (.snd (.snd .id)) (.head (.fst (.snd .id)))))

/-- Oracle-free program checking whether every bit of its input word is `true` (`1^m`). -/
def allTrueProg : OracleProg :=
  .snd (.iter .id (.pair .id (.const [true])) allTrueStep)

/-- `allTrueProg` is oracle-free. -/
theorem allTrueProg_isOracleFree : allTrueProg.isOracleFree = true := rfl

private theorem allTrueProg_loop_spec (A : Word → Bool) (x : Word) :
    ∀ (n : Nat) (rem : Word) (ok : Bool) (acc : ProgResult),
      acc.val = pairWord rem [ok] →
      rem.length ≤ n →
      (runRepeat (runProg A allTrueStep) x n acc).val =
        pairWord [] [ok && rem.all (· == true)] ∧
      (runRepeat (runProg A allTrueStep) x n acc).steps ≤
        acc.steps + n * (20 * x.length + 30 * rem.length + 70) := by
  intro n
  induction n with
  | zero =>
    intro rem ok acc hacc hlen
    have hr : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hr
    exact ⟨by simp [runRepeat, hacc], by simp [runRepeat]⟩
  | succ n ih =>
    intro rem ok acc hacc hlen
    simp only [runRepeat]
    let acc' : ProgResult :=
      ⟨(runProg A allTrueStep (pairWord x acc.val)).val,
        acc.steps + (runProg A allTrueStep (pairWord x acc.val)).steps + 2 * x.length + 1,
        acc.queries ++ (runProg A allTrueStep (pairWord x acc.val)).queries⟩
    cases rem with
    | nil =>
      have hv : acc'.val = pairWord [] [ok] := by simp [acc', allTrueStep, runProg, hacc]
      have hs : (runProg A allTrueStep (pairWord x acc.val)).steps ≤ 16 * x.length + 50 := by
        simp only [allTrueStep, runProg, hacc, unpairWord_pairWord, List.isEmpty_nil,
          wordToBool_singleton, ↓reduceIte, pairWord_length, List.length_nil, List.length_singleton]
        omega
      obtain ⟨hv', hs'⟩ := ih [] ok acc' hv (Nat.zero_le n)
      refine ⟨hv', ?_⟩
      dsimp only [acc'] at hs'
      simp only [List.length_nil] at hs' ⊢
      have h1 : (n + 1) * (20 * x.length + 30 * 0 + 70) =
          n * (20 * x.length + 30 * 0 + 70) + (20 * x.length + 30 * 0 + 70) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    | cons b bs =>
      have hv : acc'.val = pairWord bs [ok && b] := by
        simp [acc', allTrueStep, runProg, hacc, wordToBool_singleton]
      have hs : (runProg A allTrueStep (pairWord x acc.val)).steps ≤
          18 * x.length + 28 * (bs.length + 1) + 60 := by
        simp only [allTrueStep, runProg, hacc, unpairWord_pairWord, List.isEmpty_cons,
          wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
          pairWord_length, List.length_cons, List.length_nil]
        omega
      have hblen : bs.length ≤ n := by simp at hlen; omega
      obtain ⟨hv', hs'⟩ := ih bs (ok && b) acc' hv hblen
      refine ⟨?_, ?_⟩
      · cases ok <;> cases b <;> simpa [List.all_cons] using hv'
      · dsimp only [acc'] at hs'
        simp only [List.length_cons] at hs' ⊢
        have hmul : n * (20 * x.length + 30 * bs.length + 70) ≤
            n * (20 * x.length + 30 * (bs.length + 1) + 70) :=
          Nat.mul_le_mul_left n (by omega)
        have h1 : (n + 1) * (20 * x.length + 30 * (bs.length + 1) + 70) =
            n * (20 * x.length + 30 * (bs.length + 1) + 70) +
            (20 * x.length + 30 * (bs.length + 1) + 70) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Exact specification and quadratic step bound for `allTrueProg`. -/
theorem runProg_allTrueProg (A : Word → Bool) (x : Word) :
    (runProg A allTrueProg x).val = [x.all (· == true)] ∧
    (runProg A allTrueProg x).steps ≤ 150 * (x.length + 1) ^ 2 := by
  let acc0 : ProgResult :=
    ⟨pairWord x [true], 1 + (1 + (1 + 1) + 2 * x.length + 1 + 2) + 1, [] ++ ([] ++ [])⟩
  obtain ⟨hv, hs⟩ := allTrueProg_loop_spec A x x.length x true acc0 rfl (Nat.le_refl _)
  have hval : (runProg A allTrueProg x).val = [x.all (· == true)] := by
    change (match unpairWord (runRepeat (runProg A allTrueStep) x x.length acc0).val with
      | some (_, b) => b | none => []) = _
    rw [hv, unpairWord_pairWord]
    simp
  refine ⟨hval, ?_⟩
  have hvl : (runRepeat (runProg A allTrueStep) x x.length acc0).val.length ≤ 4 := by
    rw [hv]; simp [pairWord_length]
  change (runRepeat (runProg A allTrueStep) x x.length acc0).steps +
    (runRepeat (runProg A allTrueStep) x x.length acc0).val.length + 1 ≤ _
  have hacc0 : acc0.steps = 2 * x.length + 8 := by dsimp only [acc0]; omega
  have hquad : x.length * (20 * x.length + 30 * x.length + 70) ≤ 120 * (x.length + 1) ^ 2 := by
    nlinarith
  nlinarith

private def polyUnaryStep : OracleProg := .append (.snd (.fst .id)) (.snd .id)

/-- Oracle-free polynomial-time program computing `List.replicate (c * (x.length + 1) ^ d) true`. -/
def polyUnaryProg (c : Nat) : Nat → OracleProg
  | 0 => .const (List.replicate c true)
  | d + 1 =>
      .comp (.iter (.fst .id) (.const []) polyUnaryStep)
        (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d))

/-- `polyUnaryProg c d` is oracle-free for all `c, d`. -/
theorem polyUnaryProg_isOracleFree (c d : Nat) : (polyUnaryProg c d).isOracleFree = true := by
  induction d with
  | zero => rfl
  | succ d ih => simp [polyUnaryProg, polyUnaryStep, OracleProg.isOracleFree, ih]

private theorem polyUnary_append_loop (A : Word → Bool) (u : Word) (L : Nat) :
    ∀ (n : Nat) (acc : ProgResult),
      (runRepeat (runProg A polyUnaryStep) (pairWord u (List.replicate L true)) n acc).val =
          List.replicate (n * L) true ++ acc.val ∧
      (runRepeat (runProg A polyUnaryStep) (pairWord u (List.replicate L true)) n acc).steps ≤
          acc.steps + n * (20 * u.length + 14 * L + 5 * (acc.val.length + n * L) + 40) := by
  intro n
  induction n with
  | zero =>
    intro acc
    exact ⟨by simp [runRepeat], by simp [runRepeat]⟩
  | succ n ih =>
    intro acc
    let v := List.replicate L true
    simp only [runRepeat]
    let acc' : ProgResult :=
      ⟨(runProg A polyUnaryStep (pairWord (pairWord u v) acc.val)).val,
        acc.steps + (runProg A polyUnaryStep (pairWord (pairWord u v) acc.val)).steps +
          2 * (pairWord u v).length + 1,
        acc.queries ++ (runProg A polyUnaryStep (pairWord (pairWord u v) acc.val)).queries⟩
    have hv : acc'.val = v ++ acc.val := by
      simp [acc', polyUnaryStep, runProg]
    have hs : (runProg A polyUnaryStep (pairWord (pairWord u v) acc.val)).steps ≤
        14 * u.length + 10 * L + 4 * acc.val.length + 30 := by
      simp only [polyUnaryStep, runProg, unpairWord_pairWord, pairWord_length, v, List.length_replicate]
      omega
    obtain ⟨hv', hs'⟩ := ih acc'
    refine ⟨?_, ?_⟩
    · rw [hv', hv, ← List.append_assoc, ← List.replicate_add]
      have hmul : n * L + L = (n + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
      rw [hmul]
    · have hlen' : acc'.val.length = L + acc.val.length := by
        rw [hv, List.length_append]; simp [v]
      rw [hlen'] at hs'
      have hacc'_steps : acc'.steps ≤
          acc.steps + (20 * u.length + 14 * L + 4 * acc.val.length + 35) := by
        have hpw : (pairWord u v).length = 2 * u.length + L + 1 := by
          simp [pairWord_length, v]
        dsimp only [acc']
        omega
      have hnmul : (n + 1) * L = n * L + L := by rw [Nat.add_mul, Nat.one_mul]
      have hstep_le : n * (20 * u.length + 14 * L + 5 * (L + acc.val.length + n * L) + 40) ≤
          n * (20 * u.length + 14 * L + 5 * (acc.val.length + (n + 1) * L) + 40) :=
        Nat.mul_le_mul_left n (by omega)
      have h1 : (n + 1) * (20 * u.length + 14 * L + 5 * (acc.val.length + (n + 1) * L) + 40) =
          n * (20 * u.length + 14 * L + 5 * (acc.val.length + (n + 1) * L) + 40) +
          (20 * u.length + 14 * L + 5 * (acc.val.length + (n + 1) * L) + 40) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hgoal : (runRepeat (runProg A polyUnaryStep) (pairWord u v) n acc').steps ≤
          acc.steps + (n + 1) * (20 * u.length + 14 * L + 5 * (acc.val.length + (n + 1) * L) + 40) := by
        dsimp only [v] at hs' ⊢
        omega
      exact hgoal

/-- Exact output and polynomial step bound of `polyUnaryProg c d`. -/
theorem runProg_polyUnaryProg (c d : Nat) :
    ∃ K : Nat, ∀ (A : Word → Bool) (x : Word),
      (runProg A (polyUnaryProg c d) x).val = List.replicate (c * (x.length + 1) ^ d) true ∧
      (runProg A (polyUnaryProg c d) x).steps ≤ K * (x.length + 1) ^ (2 * d + 2) := by
  induction d with
  | zero =>
    refine ⟨c + 1, fun A x => ?_⟩
    simp only [polyUnaryProg, runProg, List.length_replicate, Nat.pow_zero, Nat.mul_one]
    refine ⟨trivial, ?_⟩
    have h1 : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact Nat.le_mul_of_pos_right (c + 1) h1
  | succ d ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + 120 * c + 250, fun A x => ?_⟩
    let N := x.length + 1
    let L := c * N ^ d
    obtain ⟨hprev_v, hprev_s⟩ := hK A x
    let u := List.replicate N true
    let v := List.replicate L true
    have huv : (runProg A (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d)) x).val =
        pairWord u v := by
      simp only [runProg, hprev_v, u, v, N, L, List.replicate_succ]
    have hpair_s : (runProg A (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d)) x).steps ≤
        (runProg A (polyUnaryProg c d) x).steps + 3 * N + L + 10 := by
      simp only [runProg, hprev_v, List.length_cons, List.length_replicate, N, L]
      omega
    let acc0 : ProgResult :=
      ⟨(runProg A (.const []) (pairWord u v)).val,
        (runProg A (.fst .id) (pairWord u v)).steps + (runProg A (.const []) (pairWord u v)).steps + 1,
        (runProg A (.fst .id) (pairWord u v)).queries ++ (runProg A (.const []) (pairWord u v)).queries⟩
    have hfst_v : (runProg A (.fst .id) (pairWord u v)).val = u := by
      simp [runProg]
    have hfst_s : (runProg A (.fst .id) (pairWord u v)).steps = 2 * N + L + 3 := by
      simp only [runProg, pairWord_length, u, v, List.length_replicate]
      omega
    obtain ⟨hlv, hls⟩ := polyUnary_append_loop A u L N acc0
    have hlen_u : u.length = N := List.length_replicate
    have hiter_eq : runProg A (.iter (.fst .id) (.const []) polyUnaryStep) (pairWord u v) =
        runRepeat (runProg A polyUnaryStep) (pairWord u v) N acc0 := by
      rw [runProg, hfst_v, hlen_u]
    have hcomp_v : (runProg A (polyUnaryProg c (d + 1)) x).val =
        (runRepeat (runProg A polyUnaryStep) (pairWord u v) N acc0).val := by
      change (runProg A (.iter (.fst .id) (.const []) polyUnaryStep)
        (runProg A (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d)) x).val).val = _
      rw [huv, hiter_eq]
    have hcomp_s : (runProg A (polyUnaryProg c (d + 1)) x).steps =
        (runProg A (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d)) x).steps +
        (runRepeat (runProg A polyUnaryStep) (pairWord u v) N acc0).steps + 1 := by
      change (runProg A (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d)) x).steps +
        (runProg A (.iter (.fst .id) (.const []) polyUnaryStep)
          (runProg A (.pair (.cons true (.lenUnary .id)) (polyUnaryProg c d)) x).val).steps + 1 = _
      rw [huv, hiter_eq]
    have hval : (runProg A (polyUnaryProg c (d + 1)) x).val =
        List.replicate (c * N ^ (d + 1)) true := by
      rw [hcomp_v, hlv]
      simp only [acc0, runProg, List.append_nil]
      have hmul : N * L = c * N ^ (d + 1) := by
        dsimp only [L]
        rw [Nat.pow_succ]; ring
      rw [hmul]
    refine ⟨hval, ?_⟩
    rw [hcomp_s]
    have hacc0_v : acc0.val.length = 0 := by simp [acc0, runProg]
    have hacc0_s : acc0.steps = 2 * N + L + 5 := by
      simp only [acc0, runProg, pairWord_length, u, v, List.length_replicate, List.length_nil]
      omega
    rw [hacc0_v, hacc0_s, hlen_u] at hls
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hpow_2d2 : N ^ (2 * d + 2) ≤ N ^ (2 * (d + 1) + 2) := Nat.pow_le_pow_right hN1 (by omega)
    have hN_le : N ≤ N ^ (2 * (d + 1) + 2) := by
      have := Nat.pow_le_pow_right hN1 (show 1 ≤ 2 * (d + 1) + 2 by omega)
      simpa using this
    have hN2_le : N ^ 2 ≤ N ^ (2 * (d + 1) + 2) := Nat.pow_le_pow_right hN1 (by omega)
    have hNL : N * L ≤ c * N ^ (2 * (d + 1) + 2) := by
      dsimp only [L]
      have h1 : N * (c * N ^ d) = c * N ^ (d + 1) := by rw [Nat.pow_succ]; ring
      rw [h1]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right hN1 (by omega))
    have hN2L : N * (N * L) ≤ c * N ^ (2 * (d + 1) + 2) := by
      dsimp only [L]
      have h1 : N * (N * (c * N ^ d)) = c * N ^ (d + 2) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ring
      rw [h1]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right hN1 (by omega))
    have hL_le : L ≤ c * N ^ (2 * (d + 1) + 2) := Nat.le_trans (Nat.le_mul_of_pos_left L hN1) hNL
    have hK_le : K * N ^ (2 * d + 2) ≤ K * N ^ (2 * (d + 1) + 2) := Nat.mul_le_mul_left K hpow_2d2
    have hloop_bound : N * (20 * N + 14 * L + 5 * (0 + N * L) + 40) ≤
        (19 * c + 60) * N ^ (2 * (d + 1) + 2) := by
      have hexp : N * (20 * N + 14 * L + 5 * (0 + N * L) + 40) =
          20 * N ^ 2 + 14 * (N * L) + 5 * (N * (N * L)) + 40 * N := by ring
      rw [hexp]
      nlinarith
    have h1_le : 1 ≤ N ^ (2 * (d + 1) + 2) := Nat.one_le_pow _ _ hN1
    have hprev_le : (runProg A (polyUnaryProg c d) x).steps ≤ K * N ^ (2 * (d + 1) + 2) :=
      Nat.le_trans hprev_s hK_le
    have hls' : (runRepeat (runProg A polyUnaryStep) (pairWord u v) N acc0).steps ≤
        2 * N + L + 5 + N * (20 * N + 14 * L + 5 * (0 + N * L) + 40) := hls
    have hrhs : (K + 120 * c + 250) * N ^ (2 * (d + 1) + 2) =
        K * N ^ (2 * (d + 1) + 2) + 120 * (c * N ^ (2 * (d + 1) + 2)) +
          250 * N ^ (2 * (d + 1) + 2) := by ring
    have hlb2 : (19 * c + 60) * N ^ (2 * (d + 1) + 2) =
        19 * (c * N ^ (2 * (d + 1) + 2)) + 60 * N ^ (2 * (d + 1) + 2) := by ring
    rw [hlb2] at hloop_bound
    change _ ≤ (K + 120 * c + 250) * N ^ (2 * (d + 1) + 2)
    rw [hrhs]
    omega

/-! ### Witness-List Key Extraction and Membership Lookup (`memWitnessListProg`) -/

/-- Extracts the list of first components (`y_i`) from a pair-encoded list `W` of `(y_i, w_i)` pairs,
decoding up to `fuel` entries. -/
def extractWitnessKeys : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, u =>
      match unpairWord u with
      | some (item, rest) =>
          let y := match unpairWord item with | some (a, _) => a | none => []
          y :: extractWitnessKeys fuel rest
      | none => []

/-- On a canonical `encodeWordList (ys.map (fun p => pairWord p.1 p.2))`, `extractWitnessKeys`
with fuel `≥ ys.length` recovers `ys.map Prod.fst` exactly. -/
theorem extractWitnessKeys_encode {ys : List (Word × Word)} {fuel : Nat}
    (hfuel : ys.length ≤ fuel) :
    extractWitnessKeys fuel (encodeWordList (ys.map (fun p => pairWord p.1 p.2))) =
      ys.map Prod.fst := by
  induction ys generalizing fuel with
  | nil => cases fuel <;> simp [extractWitnessKeys, encodeWordList, unpairWord, OracleCircuit.parseUnary]
  | cons p ps ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      simp only [List.map_cons, encodeWordList, extractWitnessKeys, unpairWord_pairWord]
      exact congrArg (p.1 :: ·) (ih (by simp at hfuel; omega))

private def memWitnessStep : OracleProg :=
  let remExpr : OracleProg := .fst (.snd .id)
  let foundExpr : OracleProg := .snd (.snd .id)
  let qExpr : OracleProg := .snd (.fst .id)
  .ite (.isPair remExpr)
    (.pair (.snd remExpr)
      (.ite (.eqWord (.fst (.fst remExpr)) qExpr) (.const [true]) foundExpr))
    (.snd .id)

/-- Oracle-free lookup program: on `pairWord W q`, returns `[true]` iff
`q ∈ extractWitnessKeys W.length W`. -/
def memWitnessListProg : OracleProg :=
  .snd (.iter (.fst .id) (.pair (.fst .id) (.const [false])) memWitnessStep)

/-- `memWitnessListProg` is oracle-free. -/
theorem memWitnessListProg_isOracleFree : memWitnessListProg.isOracleFree = true := rfl

private theorem memWitnessList_loop_spec (A : Word → Bool) (W q : Word) :
    ∀ (n : Nat) (rem : Word) (found : Bool) (acc : ProgResult),
      acc.val = pairWord rem [found] →
      rem.length ≤ W.length →
      ∃ rem',
        rem'.length ≤ W.length ∧
        (runRepeat (runProg A memWitnessStep) (pairWord W q) n acc).val =
          pairWord rem' [found || decide (q ∈ extractWitnessKeys n rem)] ∧
        (runRepeat (runProg A memWitnessStep) (pairWord W q) n acc).steps ≤
          acc.steps + n * (60 * W.length + 30 * q.length + 90) := by
  intro n
  induction n with
  | zero =>
    intro rem found acc hacc hremW
    exact ⟨rem, hremW, by simp [runRepeat, extractWitnessKeys, hacc], by simp [runRepeat]⟩
  | succ n ih =>
    intro rem found acc hacc hremW
    simp only [runRepeat, extractWitnessKeys]
    have hu_cases : unpairWord rem = none ∨ ∃ item rest, unpairWord rem = some (item, rest) := by
      cases unpairWord rem with
      | none => exact Or.inl rfl
      | some ir => exact Or.inr ⟨ir.1, ir.2, rfl⟩
    rcases hu_cases with hu | ⟨item, rest, hu⟩
    · simp only [hu]
      let acc' : ProgResult :=
        ⟨(runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).val,
          acc.steps + (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).steps +
            2 * (pairWord W q).length + 1,
          acc.queries ++ (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).queries⟩
      have hv : acc'.val = pairWord rem [found] := by
        simp [acc', memWitnessStep, runProg, hacc, hu]
      have hs : (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).steps ≤
          30 * W.length + 20 * q.length + 50 := by
        simp only [memWitnessStep, runProg, hacc, unpairWord_pairWord, hu, Option.isSome_none,
          wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton]
        omega
      obtain ⟨rem', hrem', hv', hs'⟩ := ih rem found acc' hv hremW
      have hzero : extractWitnessKeys n rem = [] := by cases n <;> simp [extractWitnessKeys, hu]
      refine ⟨rem', hrem', ?_, ?_⟩
      · simpa [acc', hzero] using hv'
      · dsimp only [acc'] at hs'
        simp only [pairWord_length] at hs' ⊢
        have h1 : (n + 1) * (60 * W.length + 30 * q.length + 90) =
            n * (60 * W.length + 30 * q.length + 90) + (60 * W.length + 30 * q.length + 90) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    · simp only [hu]
      let acc' : ProgResult :=
        ⟨(runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).val,
          acc.steps + (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).steps +
            2 * (pairWord W q).length + 1,
          acc.queries ++ (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).queries⟩
      have hitem_le : item.length ≤ rem.length := unpairWord_fst_len_le hu
      have hrest_le : rest.length ≤ rem.length := unpairWord_snd_len_le hu
      have hi_cases : unpairWord item = none ∨ ∃ a b, unpairWord item = some (a, b) := by
        cases unpairWord item with
        | none => exact Or.inl rfl
        | some ab => exact Or.inr ⟨ab.1, ab.2, rfl⟩
      have hbody : ∀ (y : Word),
          (match unpairWord item with | some (a, _) => a | none => []) = y →
          y.length ≤ item.length →
          ∃ rem',
            rem'.length ≤ W.length ∧
            (runRepeat (runProg A memWitnessStep) (pairWord W q) n acc').val =
              pairWord rem' [found || decide (q ∈ y :: extractWitnessKeys n rest)] ∧
            (runRepeat (runProg A memWitnessStep) (pairWord W q) n acc').steps ≤
              acc.steps + (n + 1) * (60 * W.length + 30 * q.length + 90) := by
        intro y hy_eq hy_le
        have hstep_eval :
            (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).val =
              pairWord rest [if (y == q) = true then true else found] ∧
            (runProg A memWitnessStep (pairWord (pairWord W q) acc.val)).steps ≤
              52 * W.length + 24 * q.length + 80 := by
          rcases hi_cases with hi | ⟨a, b, hi⟩
          · rw [hi] at hy_eq; subst hy_eq
            cases hhit : ([] == q)
            · simp only [memWitnessStep, runProg, hacc, unpairWord_pairWord, hu, hi,
                Option.isSome_some, wordToBool_singleton, ↓reduceIte, hhit, Bool.false_eq_true,
                pairWord_length, List.length_singleton, List.length_nil]
              exact ⟨trivial, by omega⟩
            · simp only [memWitnessStep, runProg, hacc, unpairWord_pairWord, hu, hi,
                Option.isSome_some, wordToBool_singleton, ↓reduceIte, hhit,
                pairWord_length, List.length_singleton, List.length_nil]
              exact ⟨trivial, by omega⟩
          · rw [hi] at hy_eq; subst hy_eq
            have ha_le : a.length ≤ item.length := unpairWord_fst_len_le hi
            cases hhit : (a == q)
            · simp only [memWitnessStep, runProg, hacc, unpairWord_pairWord, hu, hi,
                Option.isSome_some, wordToBool_singleton, ↓reduceIte, hhit, Bool.false_eq_true,
                pairWord_length, List.length_singleton]
              exact ⟨trivial, by omega⟩
            · simp only [memWitnessStep, runProg, hacc, unpairWord_pairWord, hu, hi,
                Option.isSome_some, wordToBool_singleton, ↓reduceIte, hhit,
                pairWord_length, List.length_singleton]
              exact ⟨trivial, by omega⟩
        obtain ⟨hv0, hs⟩ := hstep_eval
        have hv : acc'.val = pairWord rest [if (y == q) = true then true else found] := hv0
        obtain ⟨rem', hrem', hv', hs'⟩ := ih rest (if (y == q) = true then true else found) acc' hv
          (Nat.le_trans hrest_le hremW)
        refine ⟨rem', hrem', ?_, ?_⟩
        · rw [hv']
          congr 1; congr 1
          cases hhit : (y == q)
          · have hne : q ≠ y := by intro heq; subst heq; simp at hhit
            simp [hne]
          · have heq : q = y := (beq_iff_eq.mp hhit).symm
            simp [heq]
        · dsimp only [acc'] at hs' ⊢
          simp only [pairWord_length] at hs' ⊢
          have h1 : (n + 1) * (60 * W.length + 30 * q.length + 90) =
              n * (60 * W.length + 30 * q.length + 90) + (60 * W.length + 30 * q.length + 90) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
      rcases hi_cases with hi | ⟨a, b, hi⟩
      · rw [hi]; exact hbody [] (by simp [hi]) (by simp)
      · rw [hi]; exact hbody a (by simp [hi]) (unpairWord_fst_len_le hi)

/-- Exact specification and step bound of `memWitnessListProg`. -/
theorem runProg_memWitnessListProg (A : Word → Bool) (W q : Word) :
    (runProg A memWitnessListProg (pairWord W q)).val =
      [decide (q ∈ extractWitnessKeys W.length W)] ∧
    (runProg A memWitnessListProg (pairWord W q)).steps ≤
      100 * (W.length + 1) * (W.length + q.length + 1) + 100 := by
  let acc0 : ProgResult :=
    ⟨(runProg A (.pair (.fst .id) (.const [false])) (pairWord W q)).val,
      (runProg A (.fst .id) (pairWord W q)).steps +
        (runProg A (.pair (.fst .id) (.const [false])) (pairWord W q)).steps + 1,
      (runProg A (.fst .id) (pairWord W q)).queries ++
        (runProg A (.pair (.fst .id) (.const [false])) (pairWord W q)).queries⟩
  have hacc0_v : acc0.val = pairWord W [false] := by simp [acc0, runProg]
  obtain ⟨rem', hrem', hv, hs⟩ := memWitnessList_loop_spec A W q W.length W false acc0 hacc0_v (Nat.le_refl _)
  have hiter_eq : runProg A (.iter (.fst .id) (.pair (.fst .id) (.const [false])) memWitnessStep) (pairWord W q) =
      runRepeat (runProg A memWitnessStep) (pairWord W q) W.length acc0 := by
    rw [runProg]
    have hfst : (runProg A (.fst .id) (pairWord W q)).val = W := by simp [runProg]
    rw [hfst]
  have hval : (runProg A memWitnessListProg (pairWord W q)).val =
      [decide (q ∈ extractWitnessKeys W.length W)] := by
    unfold memWitnessListProg
    rw [runProg, hiter_eq, hv, unpairWord_pairWord]
    simp
  refine ⟨hval, ?_⟩
  have hvl : (runRepeat (runProg A memWitnessStep) (pairWord W q) W.length acc0).val.length ≤
      2 * W.length + 2 := by
    rw [hv, pairWord_length, List.length_singleton]; omega
  have hmem_s : (runProg A memWitnessListProg (pairWord W q)).steps =
      (runRepeat (runProg A memWitnessStep) (pairWord W q) W.length acc0).steps +
        (runRepeat (runProg A memWitnessStep) (pairWord W q) W.length acc0).val.length + 1 := by
    unfold memWitnessListProg
    rw [runProg, hiter_eq]
  rw [hmem_s]
  have hacc0 : acc0.steps = 6 * W.length + 2 * q.length + 12 := by
    dsimp only [acc0]; simp [runProg, pairWord_length]; omega
  have hquad : W.length * (60 * W.length + 30 * q.length + 90) ≤
      60 * (W.length + 1) * (W.length + q.length + 1) + 30 * (W.length + 1) := by
    nlinarith
  nlinarith

/-! ### Environment-Threaded Syntactic Oracle Substitution (`substOracleWithEnv`) -/

/-- Syntactically replaces every `.query arg` inside `p` by running `sim` on `pairWord env q`,
threading the immutable environment `env` through `pairWord env x`. -/
def substOracleWithEnv (sim : OracleProg) : OracleProg → OracleProg
  | .const w => .const w
  | .id => .snd .id
  | .cons b p => .cons b (substOracleWithEnv sim p)
  | .isNil p => .isNil (substOracleWithEnv sim p)
  | .head p => .head (substOracleWithEnv sim p)
  | .tail p => .tail (substOracleWithEnv sim p)
  | .lenUnary p => .lenUnary (substOracleWithEnv sim p)
  | .append p q => .append (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .pair p q => .pair (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .fst p => .fst (substOracleWithEnv sim p)
  | .snd p => .snd (substOracleWithEnv sim p)
  | .isPair p => .isPair (substOracleWithEnv sim p)
  | .eqWord p q => .eqWord (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .ltWord p q => .ltWord (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .lenLe p q => .lenLe (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .notB p => .notB (substOracleWithEnv sim p)
  | .andB p q => .andB (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .binInc p => .binInc (substOracleWithEnv sim p)
  | .binDec p => .binDec (substOracleWithEnv sim p)
  | .binMidUp p q => .binMidUp (substOracleWithEnv sim p) (substOracleWithEnv sim q)
  | .lenLeExp c b t => .lenLeExp c (substOracleWithEnv sim b) (substOracleWithEnv sim t)
  | .comp g f => .comp (substOracleWithEnv sim g) (.pair (.fst .id) (substOracleWithEnv sim f))
  | .ite c t e => .ite (substOracleWithEnv sim c) (substOracleWithEnv sim t) (substOracleWithEnv sim e)
  | .iter b i s =>
      .iter (substOracleWithEnv sim b) (substOracleWithEnv sim i)
        (.comp (substOracleWithEnv sim s)
          (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))))
  | .query arg => .comp sim (.pair (.fst .id) (substOracleWithEnv sim arg))

/-- If `sim` is oracle-free, then `substOracleWithEnv sim p` is oracle-free for EVERY `p`. -/
theorem substOracleWithEnv_isOracleFree {sim : OracleProg} (hsim : sim.isOracleFree = true)
    (p : OracleProg) : (substOracleWithEnv sim p).isOracleFree = true := by
  induction p with
  | const _ | id => rfl
  | cons _ _ ih | isNil _ ih | head _ ih | tail _ ih | lenUnary _ ih
  | fst _ ih | snd _ ih | isPair _ ih | notB _ ih | binInc _ ih | binDec _ ih =>
    exact ih
  | append _ _ ih1 ih2 | pair _ _ ih1 ih2 | eqWord _ _ ih1 ih2 | ltWord _ _ ih1 ih2
  | lenLe _ _ ih1 ih2 | andB _ _ ih1 ih2 | binMidUp _ _ ih1 ih2 | lenLeExp _ _ _ ih1 ih2
  | comp _ _ ih1 ih2 =>
    simp [substOracleWithEnv, OracleProg.isOracleFree, ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | iter _ _ _ ih1 ih2 ih3 =>
    simp [substOracleWithEnv, OracleProg.isOracleFree, ih1, ih2, ih3]
  | query _ ih =>
    simp [substOracleWithEnv, OracleProg.isOracleFree, hsim, ih]

/-- Exact simulation and multiplicative step bound for `substOracleWithEnv sim p`:
if `sim` answers every query `q` issued by `runProg A p x` with `[A q]` in at most `S` steps,
then `substOracleWithEnv sim p` run on `pairWord env x` under `emptyOracle` produces the exact
same output word in at most `50 * (|env| + |x| + steps + S + 2) * steps` steps. -/
theorem runProg_substOracleWithEnv (sim : OracleProg) (A : Word → Bool) (env : Word) (S : Nat) :
    ∀ (p : OracleProg) (x : Word),
      (∀ q ∈ (runProg A p x).queries,
        (runProg emptyOracle sim (pairWord env q)).val = [A q] ∧
        (runProg emptyOracle sim (pairWord env q)).steps ≤ S) →
      (runProg emptyOracle (substOracleWithEnv sim p) (pairWord env x)).val = (runProg A p x).val ∧
      (runProg emptyOracle (substOracleWithEnv sim p) (pairWord env x)).steps ≤
        50 * (env.length + x.length + (runProg A p x).steps + S + 2) * (runProg A p x).steps := by
  intro p
  induction p with
  | const w =>
    intro x _
    simp only [substOracleWithEnv, runProg]
    refine ⟨trivial, ?_⟩
    have h1 : 1 ≤ 50 * (env.length + x.length + (w.length + 1) + S + 2) := by omega
    exact Nat.le_mul_of_pos_left _ h1
  | id =>
    intro x _
    simp only [substOracleWithEnv, runProg, unpairWord_pairWord, pairWord_length]
    exact ⟨trivial, by omega⟩
  | cons b p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | isNil p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | head p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | tail p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | lenUnary p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | append p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | pair p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | fst p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | snd p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | isPair p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | eqWord p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | ltWord p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | lenLe p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | notB p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | andB p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | binInc p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | binDec p ih =>
    intro x hS
    obtain ⟨hv, hs⟩ := ih x hS
    simp only [substOracleWithEnv, runProg, hv]
    exact ⟨trivial, by nlinarith⟩
  | binMidUp p q ihp ihq =>
    intro x hS
    obtain ⟨hvp, hsp⟩ := ihp x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvq, hsq⟩ := ihq x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvp, hvq]
    exact ⟨trivial, by nlinarith⟩
  | lenLeExp c b t ihb iht =>
    intro x hS
    obtain ⟨hvb, hsb⟩ := ihb x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvt, hst⟩ := iht x (fun u hu => hS u (List.mem_append_right _ hu))
    simp only [substOracleWithEnv, runProg, hvb, hvt]
    exact ⟨trivial, by nlinarith⟩
  | comp g f ihg ihf =>
    intro x hS
    obtain ⟨hvf, hsf⟩ := ihf x (fun u hu => hS u (List.mem_append_left _ hu))
    obtain ⟨hvg, hsg⟩ := ihg (runProg A f x).val (fun u hu => hS u (List.mem_append_right _ hu))
    have hfl := runProg_val_length_le A f x
    simp only [substOracleWithEnv, runProg, unpairWord_pairWord, pairWord_length, hvf, hvg]
    exact ⟨trivial, by nlinarith⟩
  | ite c t e ihc iht ihe =>
    intro x hS
    simp only [substOracleWithEnv, runProg] at hS ⊢
    cases hc : wordToBool (runProg A c x).val
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hS ⊢
      obtain ⟨hvc, hsc⟩ := ihc x (fun u hu => hS u (List.mem_append_left _ hu))
      obtain ⟨hve, hse⟩ := ihe x (fun u hu => hS u (List.mem_append_right _ hu))
      simp only [hvc, hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hve, by nlinarith⟩
    · simp only [hc, ↓reduceIte] at hS ⊢
      obtain ⟨hvc, hsc⟩ := ihc x (fun u hu => hS u (List.mem_append_left _ hu))
      obtain ⟨hvt, hst⟩ := iht x (fun u hu => hS u (List.mem_append_right _ hu))
      simp only [hvc, hc, ↓reduceIte]
      exact ⟨hvt, by nlinarith⟩
  | iter b i s ihb ihi ihs =>
    intro x hS
    simp only [substOracleWithEnv, runProg] at hS ⊢
    have hq_sub : ∀ (f : Word → ProgResult) (n : Nat) (acc : ProgResult) (u : Word),
        u ∈ acc.queries → u ∈ (runRepeat f x n acc).queries := by
      intro f n
      induction n with
      | zero => intro _ _ hu; exact hu
      | succ n ihn => intro acc u hu; exact ihn _ u (List.mem_append_left _ hu)
    obtain ⟨hvb, hsb⟩ := ihb x (fun u hu => hS u (hq_sub _ _ _ u (List.mem_append_left _ hu)))
    obtain ⟨hvi, hsi⟩ := ihi x (fun u hu => hS u (hq_sub _ _ _ u (List.mem_append_right _ hu)))
    rw [hvb]
    let step' : OracleProg :=
      .comp (substOracleWithEnv sim s)
        (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
    have hloop : ∀ (n : Nat) (acc1 acc2 : ProgResult),
        acc1.val = acc2.val →
        acc2.val.length ≤ x.length + acc2.steps →
        acc1.steps ≤ 50 * (env.length + x.length + acc2.steps + S + 2) * acc2.steps →
        (∀ u ∈ (runRepeat (runProg A s) x n acc2).queries,
          (runProg emptyOracle sim (pairWord env u)).val = [A u] ∧
          (runProg emptyOracle sim (pairWord env u)).steps ≤ S) →
        (runRepeat (runProg emptyOracle step') (pairWord env x) n acc1).val =
          (runRepeat (runProg A s) x n acc2).val ∧
        (runRepeat (runProg emptyOracle step') (pairWord env x) n acc1).steps ≤
          50 * (env.length + x.length + (runRepeat (runProg A s) x n acc2).steps + S + 2) *
            (runRepeat (runProg A s) x n acc2).steps := by
      intro n
      induction n with
      | zero => intro _ _ hv _ hs _; exact ⟨hv, hs⟩
      | succ n ihn =>
        intro acc1 acc2 hv hlen2 hs hall
        simp only [runRepeat] at hall ⊢
        obtain ⟨hvs, hss⟩ := ihs (pairWord x acc2.val)
          (fun u hu => hall u (hq_sub _ n _ u (List.mem_append_right _ hu)))
        have hstep_v : (runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).val =
            (runProg A s (pairWord x acc2.val)).val := by
          simp only [step', runProg, unpairWord_pairWord, hv, hvs]
        have hstep_s : (runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).steps ≤
            (runProg emptyOracle (substOracleWithEnv sim s) (pairWord env (pairWord x acc2.val))).steps +
              22 * env.length + 14 * x.length + 7 * acc2.val.length + 35 := by
          simp only [step', runProg, unpairWord_pairWord, pairWord_length, hv]
          omega
        have hsl : (runProg A s (pairWord x acc2.val)).val.length ≤
            (pairWord x acc2.val).length + (runProg A s (pairWord x acc2.val)).steps :=
          runProg_val_length_le A s (pairWord x acc2.val)
        simp only [pairWord_length] at hss hsl
        let next1 : ProgResult :=
          ⟨(runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).val,
            acc1.steps + (runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).steps +
              2 * (pairWord env x).length + 1,
            acc1.queries ++ (runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).queries⟩
        let next2 : ProgResult :=
          ⟨(runProg A s (pairWord x acc2.val)).val,
            acc2.steps + (runProg A s (pairWord x acc2.val)).steps + 2 * x.length + 1,
            acc2.queries ++ (runProg A s (pairWord x acc2.val)).queries⟩
        apply ihn next1 next2 hstep_v
        · dsimp only [next2]; omega
        · dsimp only [next1, next2]
          simp only [pairWord_length]
          have hM1 : env.length + x.length + acc2.steps + S + 2 ≤
              env.length + x.length + (acc2.steps + (runProg A s (pairWord x acc2.val)).steps +
                2 * x.length + 1) + S + 2 := by omega
          have hM2 : env.length + (2 * x.length + acc2.val.length + 1) +
              (runProg A s (pairWord x acc2.val)).steps + S + 2 ≤
              env.length + x.length + (acc2.steps + (runProg A s (pairWord x acc2.val)).steps +
                2 * x.length + 1) + S + 2 := by omega
          have hhs1 : acc1.steps ≤
              50 * (env.length + x.length + (acc2.steps + (runProg A s (pairWord x acc2.val)).steps +
                2 * x.length + 1) + S + 2) * acc2.steps :=
            Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hM1))
          have hhs2 : (runProg emptyOracle (substOracleWithEnv sim s)
              (pairWord env (pairWord x acc2.val))).steps ≤
              50 * (env.length + x.length + (acc2.steps + (runProg A s (pairWord x acc2.val)).steps +
                2 * x.length + 1) + S + 2) * (runProg A s (pairWord x acc2.val)).steps :=
            Nat.le_trans hss (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hM2))
          let M := env.length + x.length + (acc2.steps + (runProg A s (pairWord x acc2.val)).steps +
            2 * x.length + 1) + S + 2
          have hover : 22 * env.length + 14 * x.length + 7 * acc2.val.length + 35 +
              (2 * (2 * env.length + x.length + 1) + 1) ≤ 50 * M := by
            dsimp only [M]; omega
          have h50M : 50 * M ≤ 50 * M * (2 * x.length + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hadd : acc1.steps + (runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).steps +
              (2 * (2 * env.length + x.length + 1) + 1) ≤
              50 * M * acc2.steps + 50 * M * (runProg A s (pairWord x acc2.val)).steps +
              50 * M * (2 * x.length + 1) := by
            have h1 : acc1.steps ≤ 50 * M * acc2.steps := hhs1
            have h2 : (runProg emptyOracle (substOracleWithEnv sim s)
                (pairWord env (pairWord x acc2.val))).steps ≤
                50 * M * (runProg A s (pairWord x acc2.val)).steps := hhs2
            omega
          calc acc1.steps + (runProg emptyOracle step' (pairWord (pairWord env x) acc1.val)).steps +
                (2 * (2 * env.length + x.length + 1) + 1)
              ≤ 50 * M * acc2.steps + 50 * M * (runProg A s (pairWord x acc2.val)).steps +
                50 * M * (2 * x.length + 1) := hadd
            _ = 50 * M * (acc2.steps + (runProg A s (pairWord x acc2.val)).steps + 2 * x.length + 1) := by
                ring
        · exact hall
    have hil := runProg_val_length_le A i x
    let init1 : ProgResult :=
      ⟨(runProg emptyOracle (substOracleWithEnv sim i) (pairWord env x)).val,
        (runProg emptyOracle (substOracleWithEnv sim b) (pairWord env x)).steps +
          (runProg emptyOracle (substOracleWithEnv sim i) (pairWord env x)).steps + 1,
        (runProg emptyOracle (substOracleWithEnv sim b) (pairWord env x)).queries ++
          (runProg emptyOracle (substOracleWithEnv sim i) (pairWord env x)).queries⟩
    let init2 : ProgResult :=
      ⟨(runProg A i x).val,
        (runProg A b x).steps + (runProg A i x).steps + 1,
        (runProg A b x).queries ++ (runProg A i x).queries⟩
    exact hloop (runProg A b x).val.length init1 init2 hvi (by dsimp only [init2]; omega)
      (by dsimp only [init1, init2]; nlinarith) hS
  | query arg ih =>
    intro x hS
    simp only [substOracleWithEnv, runProg, unpairWord_pairWord, pairWord_length,
      List.mem_append, List.mem_singleton] at hS ⊢
    obtain ⟨hva, hsa⟩ := ih x (fun u hu => hS u (Or.inl hu))
    obtain ⟨hsim_v, hsim_s⟩ := hS (runProg A arg x).val (Or.inr rfl)
    rw [hva, hsim_v]
    refine ⟨rfl, ?_⟩
    have hal := runProg_val_length_le A arg x
    nlinarith

/-! ### Shared Oracle-Free Certified Witness-Table Verifier (`verifyCertListProg`) -/

private def verifyCertStep (pA : OracleProg) (cwA : Nat) : OracleProg :=
  let uExpr : OracleProg := .fst (.fst (.fst .id))
  let accExpr : OracleProg := .snd .id
  let remExpr : OracleProg := .fst (.fst accExpr)
  let prevExpr : OracleProg := .snd (.fst accExpr)
  let hasPrevExpr : OracleProg := .fst (.snd accExpr)
  let cntExpr : OracleProg := .fst (.snd (.snd accExpr))
  let okExpr : OracleProg := .snd (.snd (.snd accExpr))
  let failState : OracleProg :=
    .pair (.pair (.const []) prevExpr) (.pair hasPrevExpr (.pair cntExpr (.const [false])))
  let itemExpr : OracleProg := .fst remExpr
  let restExpr : OracleProg := .snd remExpr
  let yExpr : OracleProg := .fst itemExpr
  let wyExpr : OracleProg := .snd itemExpr
  let orderOk : OracleProg :=
    .ite hasPrevExpr (.ltWord prevExpr yExpr) (.const [true])
  .ite (.isNil remExpr) accExpr
    (.ite okExpr
      (.ite (.andB (.isPair remExpr) (.isPair itemExpr))
        (.ite (.andB (.lenLe yExpr uExpr) (.andB orderOk (.lenLeExp cwA yExpr wyExpr)))
          (.ite (.comp pA itemExpr)
            (.pair (.pair restExpr yExpr)
              (.pair (.const [true]) (.pair (.binInc cntExpr) (.const [true]))))
            failState)
          failState)
        failState)
      accExpr)

private def verifyCertInit : OracleProg :=
  .pair (.pair (.snd .id) (.const [])) (.pair (.const [false]) (.pair (.const []) (.const [true])))

/-- Shared oracle-free certified witness-table verifier:
on `pairWord (pairWord u cb) W`, verifies that `W` is a `pairWord`-encoded list of `bitsToNat cb`
strictly `wordLt`-increasing strings `y_1 < ... < y_k` (with `cb = natToBits k` canonical), each
of length `≤ u.length` and paired with an `A`-witness `w_i` of length `≤ 2 ^ (cwA * |y_i| + cwA)`
accepted by `pA`. -/
def verifyCertListProg (pA : OracleProg) (cwA : Nat) : OracleProg :=
  let finalAcc : OracleProg := .iter (.snd .id) verifyCertInit (verifyCertStep pA cwA)
  let finRem : OracleProg := .fst (.fst finalAcc)
  let finCnt : OracleProg := .fst (.snd (.snd finalAcc))
  let finOk : OracleProg := .snd (.snd (.snd finalAcc))
  .andB (.isNil finRem) (.andB finOk (.eqWord finCnt (.snd (.fst .id))))

/-- `verifyCertListProg pA cwA` is oracle-free whenever `pA` is oracle-free. -/
theorem verifyCertListProg_isOracleFree {pA : OracleProg} (hf : pA.isOracleFree = true) (cwA : Nat) :
    (verifyCertListProg pA cwA).isOracleFree = true := by
  simp [verifyCertListProg, verifyCertInit, verifyCertStep, OracleProg.isOracleFree, hf]

private structure CertState where
  rem : Word
  prev : Word
  hasPrev : Bool
  cnt : Nat
  ok : Bool

private def CertState.encode (s : CertState) : Word :=
  pairWord (pairWord s.rem s.prev) (pairWord [s.hasPrev] (pairWord (natToBits s.cnt) [s.ok]))

private def certStepSem (pA : OracleProg) (cwA : Nat) (u : Word) (s : CertState) : CertState :=
  if s.rem.isEmpty then s
  else if !s.ok then s
  else
    match unpairWord s.rem with
    | none => ⟨[], s.prev, s.hasPrev, s.cnt, false⟩
    | some (item, rest) =>
      match unpairWord item with
      | none => ⟨[], s.prev, s.hasPrev, s.cnt, false⟩
      | some (y, wy) =>
        let ordOk := if s.hasPrev then wordLt s.prev y else true
        if decide (y.length ≤ u.length) && (ordOk && decide (wy.length ≤ 2 ^ (cwA * y.length + cwA))) then
          if wordToBool (runProg emptyOracle pA item).val then
            ⟨rest, y, true, s.cnt + 1, true⟩
          else
            ⟨[], s.prev, s.hasPrev, s.cnt, false⟩
        else
          ⟨[], s.prev, s.hasPrev, s.cnt, false⟩

private def certStepIter (pA : OracleProg) (cwA : Nat) (u : Word) : Nat → CertState → CertState
  | 0, s => s
  | n + 1, s => certStepIter pA cwA u n (certStepSem pA cwA u s)

private theorem runProg_verifyCertStep_val (pA : OracleProg) (cwA : Nat) (u cb W : Word)
    (s : CertState) :
    (runProg emptyOracle (verifyCertStep pA cwA)
      (pairWord (pairWord (pairWord u cb) W) s.encode)).val =
      (certStepSem pA cwA u s).encode := by
  rcases s with ⟨rem, prev, hasPrev, cnt, ok⟩
  simp only [certStepSem, CertState.encode]
  cases hrem : rem.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases ok
    · simp [verifyCertStep, runProg, hrem]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hu_rem : unpairWord rem with
      | none =>
        simp [verifyCertStep, runProg, hrem, hu_rem]
      | some ir =>
        rcases ir with ⟨item, rest⟩
        cases hu_item : unpairWord item with
        | none =>
          simp [verifyCertStep, runProg, hrem, hu_rem, hu_item]
        | some yw =>
          rcases yw with ⟨y, wy⟩
          simp only [verifyCertStep, runProg, unpairWord_pairWord, hrem, wordToBool_singleton,
            Bool.false_eq_true, ↓reduceIte, hu_rem, hu_item, Option.isSome_some, Bool.and_self]
          cases hasPrev
          · simp only [Bool.false_eq_true, ↓reduceIte, wordToBool_singleton, Bool.true_and]
            cases hc : decide (y.length ≤ u.length) && decide (wy.length ≤ 2 ^ (cwA * y.length + cwA))
            · simp
            · simp only [↓reduceIte]
              cases hp : wordToBool (runProg emptyOracle pA item).val
              · simp
              · simp [bitsToNat_natToBits]
          · simp only [↓reduceIte, wordToBool_singleton]
            cases hc : decide (y.length ≤ u.length) &&
                (wordLt prev y && decide (wy.length ≤ 2 ^ (cwA * y.length + cwA)))
            · simp
            · simp only [↓reduceIte]
              cases hp : wordToBool (runProg emptyOracle pA item).val
              · simp
              · simp [bitsToNat_natToBits]
  · simp [verifyCertStep, runProg, hrem]

private theorem runProg_verifyCertStep_steps (pA : OracleProg) (cwA ctA : Nat)
    (hpA : ∀ y wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) →
      (runProg emptyOracle pA (pairWord y wy)).steps ≤ 2 ^ (ctA * y.length + ctA))
    (u cb W : Word) (s : CertState)
    (hrem : s.rem.length ≤ W.length) (hprev : s.prev.length ≤ W.length)
    (hcnt : (natToBits s.cnt).length ≤ W.length + 1) :
    (runProg emptyOracle (verifyCertStep pA cwA)
      (pairWord (pairWord (pairWord u cb) W) s.encode)).steps ≤
      600 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 900 := by
  rcases s with ⟨rem, prev, hasPrev, cnt, ok⟩
  simp only [] at hrem hprev hcnt
  have hpow_pos : 1 ≤ 2 ^ (ctA * u.length + ctA) := Nat.one_le_two_pow
  cases hre : rem.isEmpty
  · cases ok
    · simp only [verifyCertStep, runProg, CertState.encode, unpairWord_pairWord, hre,
        wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton]
      omega
    · cases hu_rem : unpairWord rem with
      | none =>
        simp only [verifyCertStep, runProg, CertState.encode, unpairWord_pairWord, hre,
          wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, hu_rem, Option.isSome_none,
          Bool.false_and, pairWord_length, List.length_singleton, List.length_nil]
        omega
      | some ir =>
        rcases ir with ⟨item, rest⟩
        have hitem : item.length ≤ W.length := Nat.le_trans (unpairWord_fst_len_le hu_rem) hrem
        have hrest : rest.length ≤ W.length := Nat.le_trans (unpairWord_snd_len_le hu_rem) hrem
        cases hu_item : unpairWord item with
        | none =>
          simp only [verifyCertStep, runProg, CertState.encode, unpairWord_pairWord, hre,
            wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, hu_rem, hu_item,
            Option.isSome_some, Option.isSome_none, Bool.and_false, pairWord_length,
            List.length_singleton, List.length_nil]
          omega
        | some yw =>
          rcases yw with ⟨y, wy⟩
          have hy : y.length ≤ W.length := Nat.le_trans (unpairWord_fst_len_le hu_item) hitem
          have hwy : wy.length ≤ W.length := Nat.le_trans (unpairWord_snd_len_le hu_item) hitem
          have hitem_eq : item = pairWord y wy := unpairWord_sound hu_item
          simp only [verifyCertStep, runProg, CertState.encode, unpairWord_pairWord, hre,
            wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, hu_rem, hu_item,
            Option.isSome_some, Bool.and_self]
          cases hasPrev
          · simp only [Bool.false_eq_true, ↓reduceIte, wordToBool_singleton, Bool.true_and]
            cases hc : decide (y.length ≤ u.length) && decide (wy.length ≤ 2 ^ (cwA * y.length + cwA))
            · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton,
                List.length_nil]
              omega
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hpAs : (runProg emptyOracle pA item).steps ≤ 2 ^ (ctA * u.length + ctA) := by
                rw [hitem_eq]
                exact Nat.le_trans (hpA y wy hc.2)
                  (Nat.pow_le_pow_right (by decide)
                    (Nat.add_le_add_right (Nat.mul_le_mul_left ctA hc.1) ctA))
              simp only [↓reduceIte]
              cases wordToBool (runProg emptyOracle pA item).val
              · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton,
                  List.length_nil]
                omega
              · simp only [↓reduceIte, bitsToNat_natToBits, pairWord_length, List.length_singleton]
                have hinc := natToBits_inc_length_le (natToBits cnt)
                rw [bitsToNat_natToBits] at hinc
                omega
          · simp only [↓reduceIte, wordToBool_singleton]
            cases hc : decide (y.length ≤ u.length) &&
                (wordLt prev y && decide (wy.length ≤ 2 ^ (cwA * y.length + cwA)))
            · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton,
                List.length_nil]
              omega
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hpAs : (runProg emptyOracle pA item).steps ≤ 2 ^ (ctA * u.length + ctA) := by
                rw [hitem_eq]
                exact Nat.le_trans (hpA y wy hc.2.2)
                  (Nat.pow_le_pow_right (by decide)
                    (Nat.add_le_add_right (Nat.mul_le_mul_left ctA hc.1) ctA))
              simp only [↓reduceIte]
              cases wordToBool (runProg emptyOracle pA item).val
              · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton,
                  List.length_nil]
                omega
              · simp only [↓reduceIte, bitsToNat_natToBits, pairWord_length, List.length_singleton]
                have hinc := natToBits_inc_length_le (natToBits cnt)
                rw [bitsToNat_natToBits] at hinc
                omega
  · simp only [verifyCertStep, runProg, CertState.encode, unpairWord_pairWord, hre,
      wordToBool_singleton, ↓reduceIte, pairWord_length, List.length_singleton]
    omega

private theorem runRepeat_verifyCertStep_val (pA : OracleProg) (cwA : Nat) (u cb W : Word) :
    ∀ (n : Nat) (s : CertState) (acc : ProgResult),
      acc.val = s.encode →
      (runRepeat (runProg emptyOracle (verifyCertStep pA cwA))
        (pairWord (pairWord u cb) W) n acc).val =
          (certStepIter pA cwA u n s).encode := by
  intro n
  induction n with
  | zero => intro s acc hacc; exact hacc
  | succ n ih =>
    intro s acc hacc
    simp only [runRepeat, certStepIter]
    apply ih
    dsimp only
    rw [hacc]
    exact runProg_verifyCertStep_val pA cwA u cb W s

private theorem certStepSem_preserves_bounds (pA : OracleProg) (cwA : Nat) (u W : Word)
    (s : CertState) (n : Nat)
    (hrem : s.rem.length ≤ W.length) (hprev : s.prev.length ≤ W.length)
    (hcnt : (natToBits s.cnt).length ≤ W.length + 1) (hcn : s.cnt + (n + 1) ≤ W.length) :
    let s' := certStepSem pA cwA u s
    s'.rem.length ≤ W.length ∧ s'.prev.length ≤ W.length ∧
    (natToBits s'.cnt).length ≤ W.length + 1 ∧ s'.cnt + n ≤ W.length := by
  rcases s with ⟨rem, prev, hasPrev, cnt, ok⟩
  simp only [] at hrem hprev hcnt hcn
  cases hre : rem.isEmpty
  · cases ok
    · simp only [certStepSem, hre, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hrem, hprev, hcnt, by omega⟩
    · simp only [certStepSem, hre, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hur : unpairWord rem with
      | none =>
        dsimp only
        exact ⟨by simp, hprev, hcnt, by omega⟩
      | some ir =>
        rcases ir with ⟨item, rest⟩
        dsimp only
        have hitem := Nat.le_trans (unpairWord_fst_len_le hur) hrem
        have hrest := Nat.le_trans (unpairWord_snd_len_le hur) hrem
        cases hui : unpairWord item with
        | none =>
          dsimp only
          exact ⟨by simp, hprev, hcnt, by omega⟩
        | some yw =>
          rcases yw with ⟨y, wy⟩
          dsimp only
          have hy := Nat.le_trans (unpairWord_fst_len_le hui) hitem
          cases hc : (decide (y.length ≤ u.length) &&
              ((if hasPrev = true then wordLt prev y else true) &&
                decide (wy.length ≤ 2 ^ (cwA * y.length + cwA))))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by simp, hprev, hcnt, by omega⟩
          · simp only [↓reduceIte]
            cases hp : wordToBool (runProg emptyOracle pA item).val
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨by simp, hprev, hcnt, by omega⟩
            · simp only [↓reduceIte]
              refine ⟨hrest, hy, ?_, by omega⟩
              apply natToBits_length_le
              have hpow : W.length < 2 ^ W.length := Nat.lt_two_pow_self
              have hpow2 : 2 ^ W.length ≤ 2 ^ (W.length + 1) :=
                Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
              omega
  · simp only [certStepSem, hre, ↓reduceIte]
    exact ⟨hrem, hprev, hcnt, by omega⟩

private theorem runRepeat_verifyCertStep_steps (pA : OracleProg) (cwA ctA : Nat)
    (hpA : ∀ y wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) →
      (runProg emptyOracle pA (pairWord y wy)).steps ≤ 2 ^ (ctA * y.length + ctA))
    (u cb W : Word) :
    ∀ (n : Nat) (s : CertState) (acc : ProgResult),
      acc.val = s.encode →
      s.rem.length ≤ W.length →
      s.prev.length ≤ W.length →
      (natToBits s.cnt).length ≤ W.length + 1 →
      s.cnt + n ≤ W.length →
      (runRepeat (runProg emptyOracle (verifyCertStep pA cwA))
        (pairWord (pairWord u cb) W) n acc).steps ≤
          acc.steps + n * (640 * (u.length + cb.length + W.length) +
            2 ^ (ctA * u.length + ctA) + 920) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _; simp [runRepeat]
  | succ n ih =>
    intro s acc hacc hrem hprev hcnt hcn
    simp only [runRepeat]
    let inp := pairWord (pairWord u cb) W
    let acc' : ProgResult :=
      ⟨(runProg emptyOracle (verifyCertStep pA cwA) (pairWord inp acc.val)).val,
        acc.steps + (runProg emptyOracle (verifyCertStep pA cwA) (pairWord inp acc.val)).steps +
          2 * inp.length + 1,
        acc.queries ++ (runProg emptyOracle (verifyCertStep pA cwA) (pairWord inp acc.val)).queries⟩
    have hv' : acc'.val = (certStepSem pA cwA u s).encode := by
      dsimp only [acc', inp]; rw [hacc]; exact runProg_verifyCertStep_val pA cwA u cb W s
    have hs' : (runProg emptyOracle (verifyCertStep pA cwA) (pairWord inp acc.val)).steps ≤
        600 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 900 := by
      dsimp only [inp]; rw [hacc]
      exact runProg_verifyCertStep_steps pA cwA ctA hpA u cb W s hrem hprev hcnt
    obtain ⟨hr', hp', hc', hcn'⟩ := certStepSem_preserves_bounds pA cwA u W s n hrem hprev hcnt hcn
    have hih := ih (certStepSem pA cwA u s) acc' hv' hr' hp' hc' hcn'
    dsimp only [acc', inp] at hih ⊢
    simp only [pairWord_length] at hih ⊢
    have h1 : (n + 1) * (640 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 920) =
        n * (640 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 920) +
        (640 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 920) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hs'' : (runProg emptyOracle (verifyCertStep pA cwA)
        (pairWord (pairWord (pairWord u cb) W) acc.val)).steps ≤
        600 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 900 := hs'
    omega

private theorem certStepIter_sound (pA : OracleProg) (cwA : Nat) (u : Word) :
    ∀ (n : Nat) (s : CertState),
      (certStepIter pA cwA u n s).rem = [] →
      (certStepIter pA cwA u n s).ok = true →
      s.ok = true ∧
      let ks := extractWitnessKeys n s.rem
      (certStepIter pA cwA u n s).cnt = s.cnt + ks.length ∧
      ks.Pairwise (fun a b => wordLt a b = true) ∧
      (s.hasPrev = true → ∀ y ∈ ks, wordLt s.prev y = true) ∧
      (∀ y ∈ ks, y.length ≤ u.length ∧
        ∃ wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) ∧
          wordToBool (runProg emptyOracle pA (pairWord y wy)).val = true) := by
  intro n
  induction n with
  | zero =>
    intro s _ hok
    exact ⟨hok, by simp [certStepIter, extractWitnessKeys], List.Pairwise.nil,
      (fun _ _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | succ n ih =>
    intro s hrem hok
    rcases s with ⟨rem, prev, hasPrev, cnt, ok⟩
    simp only [certStepIter] at hrem hok ⊢
    cases rem with
    | nil =>
      have hsem : certStepSem pA cwA u ⟨[], prev, hasPrev, cnt, ok⟩ = ⟨[], prev, hasPrev, cnt, ok⟩ := by
        simp [certStepSem]
      rw [hsem] at hrem hok ⊢
      obtain ⟨hok0, hcnt, _, _, _⟩ := ih ⟨[], prev, hasPrev, cnt, ok⟩ hrem hok
      have hz1 : extractWitnessKeys (n + 1) [] = [] := by
        simp [extractWitnessKeys, unpairWord, OracleCircuit.parseUnary]
      have hz2 : extractWitnessKeys n [] = [] := by
        cases n <;> simp [extractWitnessKeys, unpairWord, OracleCircuit.parseUnary]
      rw [hz1]; rw [hz2] at hcnt
      exact ⟨hok0, hcnt, List.Pairwise.nil, (fun _ _ hm => by cases hm), (fun _ hm => by cases hm)⟩
    | cons b bs =>
      cases ok with
      | false =>
        have hsem : certStepSem pA cwA u ⟨b :: bs, prev, hasPrev, cnt, false⟩ =
            ⟨b :: bs, prev, hasPrev, cnt, false⟩ := by simp [certStepSem]
        rw [hsem] at hrem hok
        exact absurd (ih ⟨b :: bs, prev, hasPrev, cnt, false⟩ hrem hok).1 Bool.false_ne_true
      | true =>
        cases hur : unpairWord (b :: bs) with
        | none =>
          have hsem : certStepSem pA cwA u ⟨b :: bs, prev, hasPrev, cnt, true⟩ =
              ⟨[], prev, hasPrev, cnt, false⟩ := by simp [certStepSem, hur]
          rw [hsem] at hrem hok
          exact absurd (ih ⟨[], prev, hasPrev, cnt, false⟩ hrem hok).1 Bool.false_ne_true
        | some ir =>
          rcases ir with ⟨item, rest⟩
          cases hui : unpairWord item with
          | none =>
            have hsem : certStepSem pA cwA u ⟨b :: bs, prev, hasPrev, cnt, true⟩ =
                ⟨[], prev, hasPrev, cnt, false⟩ := by simp [certStepSem, hur, hui]
            rw [hsem] at hrem hok
            exact absurd (ih ⟨[], prev, hasPrev, cnt, false⟩ hrem hok).1 Bool.false_ne_true
          | some yw =>
            rcases yw with ⟨y, wy⟩
            have hitem_eq : item = pairWord y wy := unpairWord_sound hui
            simp only [certStepSem, List.isEmpty_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              hur, hui] at hrem hok ⊢
            cases hc : (decide (y.length ≤ u.length) &&
                ((if hasPrev = true then wordLt prev y else true) &&
                  decide (wy.length ≤ 2 ^ (cwA * y.length + cwA))))
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrem hok
              exact absurd (ih ⟨[], prev, hasPrev, cnt, false⟩ hrem hok).1 Bool.false_ne_true
            · simp only [hc, ↓reduceIte] at hrem hok ⊢
              cases hp : wordToBool (runProg emptyOracle pA item).val
              · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hrem hok
                exact absurd (ih ⟨[], prev, hasPrev, cnt, false⟩ hrem hok).1 Bool.false_ne_true
              · simp only [hp, ↓reduceIte] at hrem hok ⊢
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨_, hcnt, hpw, hord, hall⟩ := ih ⟨rest, y, true, cnt + 1, true⟩ hrem hok
                dsimp only at hcnt
                have hks : extractWitnessKeys (n + 1) (b :: bs) = y :: extractWitnessKeys n rest := by
                  simp [extractWitnessKeys, hur, hui]
                rw [hks]
                refine ⟨trivial, ?_, List.Pairwise.cons (hord rfl) hpw, ?_, ?_⟩
                · rw [hcnt, List.length_cons]; omega
                · intro hhp z hz
                  have hpy : wordLt prev y = true := by
                    have := hc.2.1; simp only [hhp, ↓reduceIte] at this; exact this
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hpy
                  · exact wordLt_trans hpy (hord rfl z hz')
                · intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact ⟨hc.1, wy, hc.2.2, hitem_eq ▸ hp⟩
                  · exact hall z hz'

private theorem certStepIter_complete (pA : OracleProg) (cwA : Nat) (u : Word) :
    ∀ (n : Nat) (ys : List (Word × Word)) (prev : Word) (hasPrev : Bool) (cnt : Nat),
      ys.length ≤ n →
      (ys.map Prod.fst).Pairwise (fun a b => wordLt a b = true) →
      (hasPrev = true → ∀ y ∈ ys.map Prod.fst, wordLt prev y = true) →
      (∀ p ∈ ys, p.1.length ≤ u.length ∧ p.2.length ≤ 2 ^ (cwA * p.1.length + cwA) ∧
        wordToBool (runProg emptyOracle pA (pairWord p.1 p.2)).val = true) →
      ∃ prev' hasPrev',
        certStepIter pA cwA u n
          ⟨encodeWordList (ys.map (fun p => pairWord p.1 p.2)), prev, hasPrev, cnt, true⟩ =
            ⟨[], prev', hasPrev', cnt + ys.length, true⟩ := by
  intro n
  induction n with
  | zero =>
    intro ys prev hasPrev cnt hlen _ _ _
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨prev, hasPrev, by simp [certStepIter, encodeWordList]⟩
  | succ n ih =>
    intro ys prev hasPrev cnt hlen hpw hord hall
    simp only [certStepIter]
    cases ys with
    | nil =>
      have hsem : certStepSem pA cwA u ⟨encodeWordList [], prev, hasPrev, cnt, true⟩ =
          ⟨[], prev, hasPrev, cnt, true⟩ := by simp [certStepSem, encodeWordList]
      simp only [List.map_nil]
      rw [hsem]
      exact ih [] prev hasPrev cnt (Nat.zero_le n) List.Pairwise.nil
        (fun _ _ hm => by cases hm) (fun _ hm => by cases hm)
    | cons p ps =>
      rcases p with ⟨y, wy⟩
      have hp_spec := hall (y, wy) (List.mem_cons_self ..)
      obtain ⟨hy_pw, hps_pw⟩ := List.pairwise_cons.mp hpw
      have hne : encodeWordList (((y, wy) :: ps).map (fun q => pairWord q.1 q.2)) ≠ [] := by
        intro hnil
        have := (encodeWordList_eq_nil_iff _).mp hnil
        simp at this
      have hise : (pairWord (pairWord y wy)
          (encodeWordList (ps.map (fun q => pairWord q.1 q.2)))).isEmpty = false := by
        cases he : pairWord (pairWord y wy) (encodeWordList (ps.map (fun q => pairWord q.1 q.2))) with
        | nil => exact absurd he hne
        | cons _ _ => rfl
      have hord_b : (if hasPrev = true then wordLt prev y else true) = true := by
        cases hasPrev with
        | false => rfl
        | true => exact hord rfl y (List.mem_cons_self ..)
      have hsem : certStepSem pA cwA u
          ⟨encodeWordList (((y, wy) :: ps).map (fun q => pairWord q.1 q.2)), prev, hasPrev, cnt, true⟩ =
          ⟨encodeWordList (ps.map (fun q => pairWord q.1 q.2)), y, true, cnt + 1, true⟩ := by
        simp [certStepSem, encodeWordList, hise, hp_spec.1, hord_b, hp_spec.2.1, hp_spec.2.2]
      rw [hsem]
      obtain ⟨prev', hasPrev', hfin⟩ := ih ps y true (cnt + 1) (by simp at hlen; omega)
        hps_pw (fun _ => hy_pw) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      refine ⟨prev', hasPrev', ?_⟩
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 ps.length] using hfin

private theorem verifyCertListProg_val_eval (pA : OracleProg) (cwA : Nat) (u cb W : Word)
    (sf : CertState)
    (hiter : (runProg emptyOracle (.iter (.snd .id) verifyCertInit (verifyCertStep pA cwA))
      (pairWord (pairWord u cb) W)).val = sf.encode) :
    wordToBool (runProg emptyOracle (verifyCertListProg pA cwA)
      (pairWord (pairWord u cb) W)).val =
        (sf.rem.isEmpty && (sf.ok && (natToBits sf.cnt == cb))) := by
  have hgen : ∀ (fin : OracleProg),
      (runProg emptyOracle fin (pairWord (pairWord u cb) W)).val = sf.encode →
      wordToBool (runProg emptyOracle
        (.andB (.isNil (.fst (.fst fin)))
          (.andB (.snd (.snd (.snd fin))) (.eqWord (.fst (.snd (.snd fin))) (.snd (.fst .id)))))
        (pairWord (pairWord u cb) W)).val =
        (sf.rem.isEmpty && (sf.ok && (natToBits sf.cnt == cb))) := by
    intro fin hfin
    simp [runProg, hfin, CertState.encode]
  exact hgen _ hiter

/-- Soundness of `verifyCertListProg pA cwA`: acceptance guarantees that `extractWitnessKeys W.length W`
is a strictly `wordLt`-increasing (hence `Nodup`) list of `bitsToNat cb` certified `YES`-instances
of length `≤ u.length` (with canonical `cb = natToBits (bitsToNat cb)`). -/
theorem verifyCertListProg_sound (pA : OracleProg) (cwA : Nat) (u cb W : Word)
    (hacc : wordToBool (runProg emptyOracle (verifyCertListProg pA cwA)
      (pairWord (pairWord u cb) W)).val = true) :
    let T := extractWitnessKeys W.length W
    cb = natToBits T.length ∧
    T.Pairwise (fun a b => wordLt a b = true) ∧
    (∀ y ∈ T, y.length ≤ u.length ∧
      ∃ wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) ∧
        wordToBool (runProg emptyOracle pA (pairWord y wy)).val = true) := by
  let inp := pairWord (pairWord u cb) W
  let s0 : CertState := ⟨W, [], false, 0, true⟩
  let acc0 : ProgResult :=
    ⟨(runProg emptyOracle verifyCertInit inp).val,
      (runProg emptyOracle (.snd .id) inp).steps + (runProg emptyOracle verifyCertInit inp).steps + 1,
      (runProg emptyOracle (.snd .id) inp).queries ++ (runProg emptyOracle verifyCertInit inp).queries⟩
  have hacc0 : acc0.val = s0.encode := by
    simp [acc0, verifyCertInit, inp, runProg, s0, CertState.encode, natToBits]
  let sf := certStepIter pA cwA u W.length s0
  have hiter_val : (runProg emptyOracle (.iter (.snd .id) verifyCertInit (verifyCertStep pA cwA)) inp).val =
      sf.encode := by
    rw [runProg]
    have hsnd : (runProg emptyOracle (.snd .id) inp).val = W := by simp [inp, runProg]
    rw [hsnd]
    exact runRepeat_verifyCertStep_val pA cwA u cb W W.length s0 acc0 hacc0
  rw [verifyCertListProg_val_eval pA cwA u cb W sf hiter_val] at hacc
  simp only [Bool.and_eq_true, beq_iff_eq] at hacc
  have hrem0 : sf.rem = [] := by
    cases h : sf.rem with
    | nil => rfl
    | cons _ _ =>
      have h1 : sf.rem.isEmpty = true := hacc.1
      rw [h] at h1; cases h1
  have hok0 : sf.ok = true := hacc.2.1
  obtain ⟨_, hcnt, hpw, _, hall⟩ := certStepIter_sound pA cwA u W.length s0 hrem0 hok0
  refine ⟨?_, hpw, hall⟩
  have hcb_eq : natToBits sf.cnt = cb := hacc.2.2
  rw [← hcb_eq, hcnt]
  simp [s0]

/-- Completeness of `verifyCertListProg pA cwA`: any strictly `wordLt`-increasing certified list
`ys` of `(y_i, w_i)` pairs is accepted when encoded via `encodeWordList`. -/
theorem verifyCertListProg_complete (pA : OracleProg) (cwA : Nat) (u : Word)
    (ys : List (Word × Word))
    (hpw : (ys.map Prod.fst).Pairwise (fun a b => wordLt a b = true))
    (hall : ∀ p ∈ ys, p.1.length ≤ u.length ∧ p.2.length ≤ 2 ^ (cwA * p.1.length + cwA) ∧
      wordToBool (runProg emptyOracle pA (pairWord p.1 p.2)).val = true) :
    let W := encodeWordList (ys.map (fun p => pairWord p.1 p.2))
    wordToBool (runProg emptyOracle (verifyCertListProg pA cwA)
      (pairWord (pairWord u (natToBits ys.length)) W)).val = true := by
  intro W
  let inp := pairWord (pairWord u (natToBits ys.length)) W
  let s0 : CertState := ⟨W, [], false, 0, true⟩
  let acc0 : ProgResult :=
    ⟨(runProg emptyOracle verifyCertInit inp).val,
      (runProg emptyOracle (.snd .id) inp).steps + (runProg emptyOracle verifyCertInit inp).steps + 1,
      (runProg emptyOracle (.snd .id) inp).queries ++ (runProg emptyOracle verifyCertInit inp).queries⟩
  have hacc0 : acc0.val = s0.encode := by
    simp [acc0, verifyCertInit, inp, runProg, s0, CertState.encode, natToBits]
  have hlen : ys.length ≤ W.length := by
    have h1 := length_le_encodeWordList (ys.map (fun p => pairWord p.1 p.2))
    simpa [W] using h1
  obtain ⟨prev', hasPrev', hfin⟩ :=
    certStepIter_complete pA cwA u W.length ys [] false 0 hlen hpw (fun hc => by cases hc) hall
  let sf : CertState := ⟨[], prev', hasPrev', ys.length, true⟩
  have hiter_val : (runProg emptyOracle (.iter (.snd .id) verifyCertInit (verifyCertStep pA cwA)) inp).val =
      sf.encode := by
    rw [runProg]
    have hsnd : (runProg emptyOracle (.snd .id) inp).val = W := by simp [inp, runProg]
    rw [hsnd, runRepeat_verifyCertStep_val pA cwA u (natToBits ys.length) W W.length s0 acc0 hacc0]
    simpa [s0, W, sf, Nat.zero_add] using congrArg CertState.encode hfin
  rw [verifyCertListProg_val_eval pA cwA u (natToBits ys.length) W sf hiter_val]
  simp [sf]

/-- Uniform exponential step bound for `verifyCertListProg pA cwA` on ALL inputs `(u, cb, W)`. -/
theorem verifyCertListProg_steps (pA : OracleProg) (cwA ctA : Nat)
    (hpA : ∀ y wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) →
      (runProg emptyOracle pA (pairWord y wy)).steps ≤ 2 ^ (ctA * y.length + ctA))
    (u cb W : Word) :
    (runProg emptyOracle (verifyCertListProg pA cwA) (pairWord (pairWord u cb) W)).steps ≤
      8000 * (W.length + 1) *
        (u.length + cb.length + W.length + 2 ^ (ctA * u.length + ctA) + 10) := by
  let inp := pairWord (pairWord u cb) W
  let s0 : CertState := ⟨W, [], false, 0, true⟩
  let acc0 : ProgResult :=
    ⟨(runProg emptyOracle verifyCertInit inp).val,
      (runProg emptyOracle (.snd .id) inp).steps + (runProg emptyOracle verifyCertInit inp).steps + 1,
      (runProg emptyOracle (.snd .id) inp).queries ++ (runProg emptyOracle verifyCertInit inp).queries⟩
  have hacc0_v : acc0.val = s0.encode := by
    simp [acc0, verifyCertInit, inp, runProg, s0, CertState.encode, natToBits]
  have hacc0_s : acc0.steps ≤ 20 * (u.length + cb.length + W.length) + 40 := by
    simp only [acc0, verifyCertInit, inp, runProg, unpairWord_pairWord, pairWord_length,
      List.length_nil, List.length_singleton]
    omega
  let finProg : OracleProg := .iter (.snd .id) verifyCertInit (verifyCertStep pA cwA)
  let finRes := runProg emptyOracle finProg inp
  have hfin_eq : finRes = runRepeat (runProg emptyOracle (verifyCertStep pA cwA)) inp W.length acc0 := by
    dsimp only [finRes, finProg]
    rw [runProg]
    have hsnd : (runProg emptyOracle (.snd .id) inp).val = W := by simp [inp, runProg]
    rw [hsnd]
  have hfin_s : finRes.steps ≤
      acc0.steps + W.length * (640 * (u.length + cb.length + W.length) +
        2 ^ (ctA * u.length + ctA) + 920) := by
    rw [hfin_eq]
    exact runRepeat_verifyCertStep_steps pA cwA ctA hpA u cb W W.length s0 acc0 hacc0_v
      (Nat.le_refl _) (Nat.zero_le _) (by simp [s0, natToBits]) (by simp [s0])
  have hfin_v : finRes.val.length ≤ inp.length + finRes.steps :=
    runProg_val_length_le emptyOracle finProg inp
  have hinp_l : inp.length = 4 * u.length + 2 * cb.length + W.length + 3 := by
    simp only [inp, pairWord_length]; omega
  have hfst_le : ∀ q : OracleProg,
      (runProg emptyOracle (.fst q) inp).steps ≤
        (runProg emptyOracle q inp).steps + (runProg emptyOracle q inp).val.length + 1 ∧
      (runProg emptyOracle (.fst q) inp).val.length ≤ (runProg emptyOracle q inp).val.length := by
    intro q
    simp only [runProg]
    refine ⟨Nat.le_refl _, ?_⟩
    cases hu : unpairWord (runProg emptyOracle q inp).val with
    | none => simp
    | some ab => exact unpairWord_fst_len_le hu
  have hsnd_le : ∀ q : OracleProg,
      (runProg emptyOracle (.snd q) inp).steps ≤
        (runProg emptyOracle q inp).steps + (runProg emptyOracle q inp).val.length + 1 ∧
      (runProg emptyOracle (.snd q) inp).val.length ≤ (runProg emptyOracle q inp).val.length := by
    intro q
    simp only [runProg]
    refine ⟨Nat.le_refl _, ?_⟩
    cases hu : unpairWord (runProg emptyOracle q inp).val with
    | none => simp
    | some ab => exact unpairWord_snd_len_le hu
  have hrem_s : (runProg emptyOracle (.isNil (.fst (.fst finProg))) inp).steps ≤
      finRes.steps + 2 * finRes.val.length + 3 := by
    have h1 := hfst_le finProg
    have h2 := hfst_le (.fst finProg)
    change (runProg emptyOracle (.fst (.fst finProg)) inp).steps + 1 ≤ _
    dsimp only [finRes]
    omega
  have hok_s : (runProg emptyOracle (.snd (.snd (.snd finProg))) inp).steps ≤
      finRes.steps + 3 * finRes.val.length + 3 := by
    have h1 := hsnd_le finProg
    have h2 := hsnd_le (.snd finProg)
    have h3 := hsnd_le (.snd (.snd finProg))
    dsimp only [finRes]
    omega
  have hcnt_b : (runProg emptyOracle (.fst (.snd (.snd finProg))) inp).steps ≤
      finRes.steps + 3 * finRes.val.length + 3 ∧
      (runProg emptyOracle (.fst (.snd (.snd finProg))) inp).val.length ≤ finRes.val.length := by
    have h1 := hsnd_le finProg
    have h2 := hsnd_le (.snd finProg)
    have h3 := hfst_le (.snd (.snd finProg))
    dsimp only [finRes]
    exact ⟨by omega, by omega⟩
  have hcb_s : (runProg emptyOracle (.snd (.fst .id)) inp).steps ≤
      6 * u.length + 3 * cb.length + W.length + 8 ∧
      (runProg emptyOracle (.snd (.fst .id)) inp).val = cb := by
    simp only [runProg, inp, unpairWord_pairWord, pairWord_length]
    exact ⟨by omega, trivial⟩
  have hstep_sum : (runProg emptyOracle (verifyCertListProg pA cwA) inp).steps ≤
      3 * finRes.steps + 9 * finRes.val.length + 6 * u.length + 4 * cb.length + W.length + 25 := by
    have heq_steps : (runProg emptyOracle (verifyCertListProg pA cwA) inp).steps =
        (runProg emptyOracle (.isNil (.fst (.fst finProg))) inp).steps +
        ((runProg emptyOracle (.snd (.snd (.snd finProg))) inp).steps +
          ((runProg emptyOracle (.fst (.snd (.snd finProg))) inp).steps +
            (runProg emptyOracle (.snd (.fst .id)) inp).steps +
            (runProg emptyOracle (.fst (.snd (.snd finProg))) inp).val.length +
            (runProg emptyOracle (.snd (.fst .id)) inp).val.length + 1) + 1) + 1 := rfl
    rw [heq_steps, hcb_s.2]
    omega
  let M := u.length + cb.length + W.length + 2 ^ (ctA * u.length + ctA) + 10
  have hfin_M : finRes.steps ≤ 660 * (W.length + 1) * M := by
    have hloop_M : 640 * (u.length + cb.length + W.length) + 2 ^ (ctA * u.length + ctA) + 920 ≤
        640 * M := by
      have hpos : 1 ≤ 2 ^ (ctA * u.length + ctA) := Nat.one_le_two_pow
      dsimp only [M]; omega
    have hmul : W.length * (640 * (u.length + cb.length + W.length) +
        2 ^ (ctA * u.length + ctA) + 920) ≤ (W.length + 1) * (640 * M) :=
      Nat.mul_le_mul (Nat.le_succ _) hloop_M
    have hacc_M : acc0.steps ≤ 20 * M := by dsimp only [M]; omega
    have hM_le : M ≤ (W.length + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos _)
    have hmul_eq : (W.length + 1) * (640 * M) = 640 * ((W.length + 1) * M) := by ring
    have h660_eq : 660 * (W.length + 1) * M = 660 * ((W.length + 1) * M) := by ring
    rw [hmul_eq] at hmul; rw [h660_eq]
    omega
  have hM_le : M ≤ (W.length + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos _)
  have h8000_eq : 8000 * (W.length + 1) * M = 8000 * ((W.length + 1) * M) := by ring
  have h660_eq : 660 * (W.length + 1) * M = 660 * ((W.length + 1) * M) := by ring
  change (runProg emptyOracle (verifyCertListProg pA cwA) inp).steps ≤ 8000 * (W.length + 1) * M
  rw [h8000_eq]; rw [h660_eq] at hfin_M
  have hmisc : 9 * inp.length + 6 * u.length + 4 * cb.length + W.length + 25 ≤ 60 * M := by
    have hpos : 1 ≤ 2 ^ (ctA * u.length + ctA) := Nat.one_le_two_pow
    rw [hinp_l]; dsimp only [M]; omega
  have hmisc2 : 9 * inp.length + 6 * u.length + 4 * cb.length + W.length + 25 ≤
      60 * ((W.length + 1) * M) :=
    Nat.le_trans hmisc (Nat.mul_le_mul_left 60 hM_le)
  omega

/-! ## Section 2: Flagship Theorem 1 — `CensusNE(A) ∈ NE` and Exact Binary Search -/

/-- Canonical census threshold query `⟨1^m, k⟩ := pairWord (List.replicate m true) (natToBits k)`. -/
def encodeCensusQuery (m k : Nat) : Word :=
  pairWord (List.replicate m true) (natToBits k)

/-- Hemachandra's Census Threshold Language `CensusNE(A)`:
accepts `z` iff `z = pairWord u kb` with `u = 1^m`, canonical `kb = natToBits k`, and
`k ≤ oracleCensus A m`. -/
def censusThresholdLang (A : Word → Bool) (z : Word) : Bool :=
  match unpairWord z with
  | some (u, kb) =>
      u.all (· == true) && (kb == natToBits (bitsToNat kb)) &&
        decide (bitsToNat kb ≤ oracleCensus A u.length)
  | none => false

/-- On canonical queries `encodeCensusQuery m k`, `censusThresholdLang A` decides
`k ≤ oracleCensus A m`. -/
@[simp] theorem censusThresholdLang_encode (A : Word → Bool) (m k : Nat) :
    censusThresholdLang A (encodeCensusQuery m k) = decide (k ≤ oracleCensus A m) := by
  simp [censusThresholdLang, encodeCensusQuery]

/-- **Flagship Theorem 1a (`CensusNE(A) ∈ NE`):**
Whenever `A ∈ ConcreteNE`, its census threshold language `censusThresholdLang A` also lies in
`ConcreteNE`. -/
theorem censusThreshold_mem_NE {A : Word → Bool} (hA : ConcreteNE A) :
    ConcreteNE (censusThresholdLang A) := by
  obtain ⟨pA, cwA, ctA, hfA, hsA, hdA⟩ := hA
  let cw := cwA + 5
  let ct := ctA + 2 * cw + 20
  let prog : OracleProg :=
    .ite (.isPair (.fst .id))
      (.ite (.comp allTrueProg (.fst (.fst .id)))
        (verifyCertListProg pA cwA)
        (.const [false]))
      (.const [false])
  refine ⟨prog, cw, ct,
    by simp [prog, OracleProg.isOracleFree, allTrueProg_isOracleFree, verifyCertListProg_isOracleFree hfA],
    ?_, ?_⟩
  · intro z W hW
    have hW' : W.length ≤ 2 ^ (cw * z.length + cw) := hW
    have hpow_mono : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h => Nat.pow_le_pow_right (by decide) h
    have hz_le_pow : z.length + 1 ≤ 2 ^ (z.length + 1) := by
      have := Nat.lt_two_pow_self (n := z.length + 1); omega
    cases hu : unpairWord z with
    | none =>
      simp only [prog, runProg, unpairWord_pairWord, hu, Option.isSome_none, wordToBool_singleton,
        Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton]
      have h1 : 2 ^ (cw * z.length + cw) ≤ 2 ^ ((cw + 1) * z.length + (cw + 1)) :=
        hpow_mono _ _ (by dsimp only [cw]; nlinarith)
      have h2 : 2 ^ (z.length + 1) ≤ 2 ^ ((cw + 1) * z.length + (cw + 1)) :=
        hpow_mono _ _ (by dsimp only [cw]; nlinarith)
      have h3 : 16 * 2 ^ ((cw + 1) * z.length + (cw + 1)) ≤ 2 ^ (ct * z.length + ct) := by
        have hstep : 2 ^ ((cw + 1) * z.length + (cw + 1) + 4) ≤ 2 ^ (ct * z.length + ct) :=
          hpow_mono _ _ (by dsimp only [cw, ct]; nlinarith)
        rw [Nat.pow_add] at hstep
        simpa [Nat.mul_comm] using hstep
      have hpos : 1 ≤ 2 ^ ((cw + 1) * z.length + (cw + 1)) := Nat.one_le_two_pow
      omega
    | some uk =>
      rcases uk with ⟨u, kb⟩
      have hz_eq : z = pairWord u kb := unpairWord_sound hu
      have hu_le : u.length ≤ z.length := unpairWord_fst_len_le hu
      have hkb_le : kb.length ≤ z.length := unpairWord_snd_len_le hu
      obtain ⟨hat_v, hat_s⟩ := runProg_allTrueProg emptyOracle u
      have hcert_s := verifyCertListProg_steps pA cwA ctA hsA u kb W
      simp only [prog, runProg, unpairWord_pairWord, hu, Option.isSome_some, wordToBool_singleton,
        ↓reduceIte, hat_v]
      cases hall : u.all (· == true)
      · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton]
        have hsq : (u.length + 1) ^ 2 ≤ 2 ^ (2 * z.length + 2) := by
          calc (u.length + 1) ^ 2 ≤ (2 ^ (z.length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = 2 ^ (2 * z.length + 2) := by rw [← pow_mul]; ring_nf
        have h1 : 2 ^ (cw * z.length + cw) ≤ 2 ^ ((cw + 2) * z.length + (cw + 2)) :=
          hpow_mono _ _ (by dsimp only [cw]; nlinarith)
        have h2 : 2 ^ (2 * z.length + 2) ≤ 2 ^ ((cw + 2) * z.length + (cw + 2)) :=
          hpow_mono _ _ (by dsimp only [cw]; nlinarith)
        have h3 : 2 ^ (z.length + 1) ≤ 2 ^ ((cw + 2) * z.length + (cw + 2)) :=
          hpow_mono _ _ (by dsimp only [cw]; nlinarith)
        have h4 : 256 * 2 ^ ((cw + 2) * z.length + (cw + 2)) ≤ 2 ^ (ct * z.length + ct) := by
          have hstep : 2 ^ ((cw + 2) * z.length + (cw + 2) + 8) ≤ 2 ^ (ct * z.length + ct) :=
            hpow_mono _ _ (by dsimp only [cw, ct]; nlinarith)
          rw [Nat.pow_add] at hstep
          simpa [Nat.mul_comm] using hstep
        have hpos : 1 ≤ 2 ^ ((cw + 2) * z.length + (cw + 2)) := Nat.one_le_two_pow
        omega
      · simp only [↓reduceIte, pairWord_length]
        have hcert_s' : (runProg emptyOracle (verifyCertListProg pA cwA) (pairWord z W)).steps ≤
            8000 * (W.length + 1) *
              (u.length + kb.length + W.length + 2 ^ (ctA * u.length + ctA) + 10) := by
          rw [hz_eq]; exact hcert_s
        let E1 := 2 ^ (cw * z.length + cw)
        let E2 := 2 ^ ((ctA + cw + 2) * z.length + (ctA + cw + 2))
        have hW1 : W.length + 1 ≤ 2 * E1 := by
          have hpos : 1 ≤ E1 := Nat.one_le_two_pow
          omega
        have hctA_le : 2 ^ (ctA * u.length + ctA) ≤ E2 :=
          hpow_mono _ _ (by
            have h1 : ctA * u.length ≤ ctA * z.length := Nat.mul_le_mul_left ctA hu_le
            dsimp only [cw]; nlinarith)
        have hE1_le : E1 ≤ E2 := hpow_mono _ _ (by dsimp only [cw]; nlinarith)
        have hz_E2 : z.length + 1 ≤ E2 :=
          Nat.le_trans hz_le_pow (hpow_mono _ _ (by dsimp only [cw]; nlinarith))
        have hpos2 : 1 ≤ E2 := Nat.one_le_two_pow
        have hfac : u.length + kb.length + W.length + 2 ^ (ctA * u.length + ctA) + 10 ≤ 14 * E2 := by
          omega
        have hprod : 8000 * (W.length + 1) *
            (u.length + kb.length + W.length + 2 ^ (ctA * u.length + ctA) + 10) ≤
            224000 * (E1 * E2) := by
          calc 8000 * (W.length + 1) *
                (u.length + kb.length + W.length + 2 ^ (ctA * u.length + ctA) + 10)
              ≤ 8000 * (2 * E1) * (14 * E2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 8000 hW1) hfac
            _ = 224000 * (E1 * E2) := by ring
        have hsq : (u.length + 1) ^ 2 ≤ E1 * E2 := by
          have h1 : u.length + 1 ≤ E1 :=
            Nat.le_trans (by omega) (Nat.le_trans hz_le_pow (hpow_mono _ _ (by dsimp only [cw]; nlinarith)))
          have h2 : u.length + 1 ≤ E2 := by omega
          calc (u.length + 1) ^ 2 = (u.length + 1) * (u.length + 1) := by ring
            _ ≤ E1 * E2 := Nat.mul_le_mul h1 h2
        have hE1E2_eq : E1 * E2 = 2 ^ ((ctA + 2 * cw + 2) * z.length + (ctA + 2 * cw + 2)) := by
          dsimp only [E1, E2]
          rw [← pow_add]
          congr 1; ring
        have hbig : 262144 * (E1 * E2) ≤ 2 ^ (ct * z.length + ct) := by
          rw [hE1E2_eq]
          have hstep : 2 ^ ((ctA + 2 * cw + 2) * z.length + (ctA + 2 * cw + 2) + 18) ≤
              2 ^ (ct * z.length + ct) :=
            hpow_mono _ _ (by dsimp only [ct]; nlinarith)
          have h18 : 2 ^ 18 = 262144 := by decide
          rw [Nat.pow_add, h18, Nat.mul_comm] at hstep
          exact hstep
        have hE1_le_prod : E1 ≤ E1 * E2 := Nat.le_mul_of_pos_right E1 hpos2
        have hE2_le_prod : E2 ≤ E1 * E2 := Nat.le_mul_of_pos_left E2 Nat.one_le_two_pow
        have hpos_p : 1 ≤ E1 * E2 := Nat.le_trans hpos2 hE2_le_prod
        omega
  · intro z
    cases hu : unpairWord z with
    | none =>
      simp [censusThresholdLang, prog, runProg, hu, wordToBool]
    | some uk =>
      rcases uk with ⟨u, kb⟩
      have hz_eq : z = pairWord u kb := unpairWord_sound hu
      obtain ⟨hat_v, _⟩ := runProg_allTrueProg emptyOracle u
      simp only [censusThresholdLang, hu, prog, runProg, unpairWord_pairWord, Option.isSome_some,
        wordToBool_singleton, ↓reduceIte, hat_v]
      cases hall : u.all (· == true)
      · simp [wordToBool]
      · simp only [Bool.true_and, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨hcanon, hle⟩
          -- Build `bitsToNat kb` distinct certified `YES`-instances of `A` of length `≤ u.length`.
          obtain ⟨S, hSpw, hSlen, hSmem⟩ :=
            exists_sorted_wordLt (oracleYesList A u.length) (oracleYesList_nodup A u.length)
          let k := bitsToNat kb
          let Sk := S.take k
          have hSk_len : Sk.length = k := by
            simp only [Sk, List.length_take, hSlen]
            exact Nat.min_eq_left hle
          have hSk_pw : Sk.Pairwise (fun a b => wordLt a b = true) := hSpw.take
          have hSk_valid : ∀ y ∈ Sk, y.length ≤ u.length ∧
              ∃ wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) ∧
                wordToBool (runProg emptyOracle pA (pairWord y wy)).val = true := by
            intro y hy
            have hyS : y ∈ S := List.mem_of_mem_take hy
            have hyY : y ∈ oracleYesList A u.length := (hSmem y).mp hyS
            obtain ⟨hyl, hAy⟩ := (mem_oracleYesList_iff A u.length y).mp hyY
            exact ⟨hyl, (hdA y).mp hAy⟩
          -- Attach a witness to each `y ∈ Sk` via classical choice.
          let attachWit : Word → Word × Word := fun y =>
            open Classical in
            if h : ∃ wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) ∧
                wordToBool (runProg emptyOracle pA (pairWord y wy)).val = true then
              (y, Classical.choose h)
            else (y, [])
          let ys := Sk.map attachWit
          have hys_fst : ys.map Prod.fst = Sk := by
            simp only [ys, List.map_map]
            have hcomp : Prod.fst ∘ attachWit = id := by
              funext y; simp only [Function.comp_apply, attachWit, id]
              split_ifs <;> rfl
            rw [hcomp, List.map_id]
          have hys_len : ys.length = k := by simp [ys, hSk_len]
          have hys_valid : ∀ p ∈ ys, p.1.length ≤ u.length ∧
              p.2.length ≤ 2 ^ (cwA * p.1.length + cwA) ∧
              wordToBool (runProg emptyOracle pA (pairWord p.1 p.2)).val = true := by
            intro p hp
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hyl, hex⟩ := hSk_valid y hy
            simp only [attachWit, hex, ↓reduceDIte]
            exact ⟨hyl, Classical.choose_spec hex⟩
          let W := encodeWordList (ys.map (fun p => pairWord p.1 p.2))
          have hW_len : W.length ≤ 2 ^ (cw * z.length + cw) := by
            have hitem_bound : ∀ item ∈ ys.map (fun p => pairWord p.1 p.2),
                item.length ≤ 2 * u.length + 2 ^ (cwA * u.length + cwA) + 1 := by
              intro item hi
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
              obtain ⟨hpl, hpw, _⟩ := hys_valid p hp
              simp only [pairWord_length]
              have hpow : 2 ^ (cwA * p.1.length + cwA) ≤ 2 ^ (cwA * u.length + cwA) :=
                Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_left cwA hpl) cwA)
              omega
            have hWl := encodeWordList_length_le hitem_bound
            simp only [List.length_map, hys_len] at hWl
            have hk_lt : k ≤ 2 ^ (u.length + 1) :=
              Nat.le_trans hle (oracleCensus_le_two_pow A u.length)
            have hu_le : u.length ≤ z.length := unpairWord_fst_len_le hu
            have hu_pow : u.length + 1 ≤ 2 ^ (u.length + 1) := by
              have := Nat.lt_two_pow_self (n := u.length + 1); omega
            have hinner : 2 * (2 * u.length + 2 ^ (cwA * u.length + cwA) + 1) + 1 ≤
                8 * 2 ^ ((cwA + 1) * u.length + (cwA + 1)) := by
              have h1 : 2 ^ (u.length + 1) ≤ 2 ^ ((cwA + 1) * u.length + (cwA + 1)) :=
                Nat.pow_le_pow_right (by decide) (by nlinarith)
              have h2 : 2 ^ (cwA * u.length + cwA) ≤ 2 ^ ((cwA + 1) * u.length + (cwA + 1)) :=
                Nat.pow_le_pow_right (by decide) (by nlinarith)
              have hpos : 1 ≤ 2 ^ ((cwA + 1) * u.length + (cwA + 1)) := Nat.one_le_two_pow
              omega
            have hmul : W.length ≤ 2 ^ (u.length + 1) * (8 * 2 ^ ((cwA + 1) * u.length + (cwA + 1))) :=
              Nat.le_trans hWl (Nat.mul_le_mul hk_lt hinner)
            have h8 : 8 = 2 ^ 3 := by decide
            have hpow_comb : 2 ^ (u.length + 1) * (8 * 2 ^ ((cwA + 1) * u.length + (cwA + 1))) =
                2 ^ ((cwA + 2) * u.length + (cwA + 5)) := by
              rw [h8]
              calc 2 ^ (u.length + 1) * (2 ^ 3 * 2 ^ ((cwA + 1) * u.length + (cwA + 1)))
                  = 2 ^ (u.length + 1 + (3 + ((cwA + 1) * u.length + (cwA + 1)))) := by
                    rw [← pow_add, ← pow_add]
                _ = 2 ^ ((cwA + 2) * u.length + (cwA + 5)) := by congr 1; ring
            rw [hpow_comb] at hmul
            exact Nat.le_trans hmul (Nat.pow_le_pow_right (by decide) (by dsimp only [cw]; nlinarith))
          refine ⟨W, hW_len, ?_⟩
          have hcomp := verifyCertListProg_complete pA cwA u ys (hys_fst ▸ hSk_pw) hys_valid
          rw [hys_len, ← hcanon, ← hz_eq] at hcomp
          exact hcomp
        · rintro ⟨W, _, hacc⟩
          rw [hz_eq] at hacc
          obtain ⟨hcb_eq, hpw, hvalid⟩ := verifyCertListProg_sound pA cwA u kb W hacc
          let T := extractWitnessKeys W.length W
          have hTnd : T.Nodup := wordLt_sorted_nodup hpw
          have hTsub : T.toFinset ⊆ oracleYesFinset A u.length := by
            intro y hy
            obtain ⟨hyl, wy, hwyl, hpA⟩ := hvalid y (List.mem_toFinset.mp hy)
            exact (mem_oracleYesFinset_iff A u.length y).mpr ⟨hyl, (hdA y).mpr ⟨wy, hwyl, hpA⟩⟩
          have hTcard : T.length ≤ oracleCensus A u.length := by
            rw [oracleCensus_eq_card, ← List.toFinset_card_of_nodup hTnd]
            exact Finset.card_le_card hTsub
          refine ⟨by rw [hcb_eq, bitsToNat_natToBits], ?_⟩
          rw [hcb_eq, bitsToNat_natToBits]
          exact hTcard

/-! ### Exact `(m + 1)`-Query Binary Search (`computeCensus` and `computeCensusProg`) -/

/-- One binary-search step maintaining `lo ≤ oracleCensus A m ≤ hi` via upper midpoint query. -/
def computeCensusStep (Q : Word → Bool) (m : Nat) (st : Nat × Nat) : Nat × Nat :=
  let mid := (st.1 + st.2 + 1) / 2
  if Q (encodeCensusQuery m mid) then (mid, st.2) else (st.1, mid - 1)

/-- Runs `t` adaptive binary-search steps of `computeCensusStep`. -/
def computeCensusLoop (Q : Word → Bool) (m : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | t + 1, st => computeCensusLoop Q m t (computeCensusStep Q m st)

/-- Executable `(m + 1)`-query binary search computing `oracleCensus A m` from oracle
`Q = censusThresholdLang A`. -/
def computeCensus (Q : Word → Bool) (m : Nat) : Nat :=
  (computeCensusLoop Q m (m + 1) (0, 2 ^ (m + 1) - 1)).1

private theorem computeCensusLoop_invariant (A : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (lo hi : Nat),
      lo ≤ oracleCensus A m →
      oracleCensus A m ≤ hi →
      hi - lo < 2 ^ t →
      (computeCensusLoop (censusThresholdLang A) m t (lo, hi)).1 = oracleCensus A m := by
  intro t
  induction t with
  | zero =>
    intro lo hi hlo hhi hgap
    simp only [computeCensusLoop]
    omega
  | succ t ih =>
    intro lo hi hlo hhi hgap
    simp only [computeCensusLoop, computeCensusStep, censusThresholdLang_encode]
    by_cases hmid : (lo + hi + 1) / 2 ≤ oracleCensus A m
    · simp only [hmid, decide_true, ↓reduceIte]
      apply ih ((lo + hi + 1) / 2) hi hmid hhi
      rw [Nat.pow_succ] at hgap
      omega
    · simp only [hmid, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply ih lo ((lo + hi + 1) / 2 - 1) hlo (by omega)
      rw [Nat.pow_succ] at hgap
      omega

/-- **Flagship Theorem 1b (`computeCensus_exact`):**
`computeCensus (censusThresholdLang A) m` returns the exact census `oracleCensus A m` in `m + 1`
(`≤ m + 2`) adaptive queries. -/
theorem computeCensus_exact (A : Word → Bool) (m : Nat) :
    computeCensus (censusThresholdLang A) m = oracleCensus A m := by
  unfold computeCensus
  apply computeCensusLoop_invariant A m (m + 1) 0 (2 ^ (m + 1) - 1) (Nat.zero_le _)
    (oracleCensus_le_two_pow_sub_one A m)
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  omega

/-- Concrete `OracleProg` realization of `computeCensus`: given unary `1^m` on input, queries its
oracle `m + 1` times on `encodeCensusQuery m mid` and outputs `natToBits (oracleCensus A m)`. -/
def computeCensusProg : OracleProg :=
  let uExpr : OracleProg := .fst .id
  let loExpr : OracleProg := .fst (.snd .id)
  let hiExpr : OracleProg := .snd (.snd .id)
  let midExpr : OracleProg := .binMidUp loExpr hiExpr
  let step : OracleProg :=
    .ite (.query (.pair uExpr midExpr))
      (.pair midExpr hiExpr)
      (.pair loExpr (.binDec midExpr))
  .fst (.iter (.cons true .id) (.pair (.const []) (.cons true .id)) step)

private theorem computeCensusProg_loop_spec (O : Word → Bool) (m : Nat) :
    let u := List.replicate m true
    let step : OracleProg :=
      .ite (.query (.pair (.fst .id) (.binMidUp (.fst (.snd .id)) (.snd (.snd .id)))))
        (.pair (.binMidUp (.fst (.snd .id)) (.snd (.snd .id))) (.snd (.snd .id)))
        (.pair (.fst (.snd .id)) (.binDec (.binMidUp (.fst (.snd .id)) (.snd (.snd .id)))))
    ∀ (t : Nat) (lo hi : Nat) (acc : ProgResult),
      acc.val = pairWord (natToBits lo) (natToBits hi) →
      lo < 2 ^ (m + 1) →
      hi < 2 ^ (m + 1) →
      (runRepeat (runProg O step) u t acc).val =
        pairWord (natToBits (computeCensusLoop O m t (lo, hi)).1)
          (natToBits (computeCensusLoop O m t (lo, hi)).2) ∧
      (runRepeat (runProg O step) u t acc).queryCount = acc.queryCount + t ∧
      (runRepeat (runProg O step) u t acc).steps ≤ acc.steps + t * (160 * m + 180) ∧
      (∀ q ∈ (runRepeat (runProg O step) u t acc).queries,
        q ∈ acc.queries ∨ q.length ≤ 3 * m + 3) := by
  intro u step t
  induction t with
  | zero =>
    intro lo hi acc hacc _ _
    exact ⟨by simpa [runRepeat, computeCensusLoop] using hacc, by simp [runRepeat, ProgResult.queryCount],
      by simp [runRepeat], fun _ hq => Or.inl hq⟩
  | succ t ih =>
    intro lo hi acc hacc hlo hhi
    simp only [runRepeat, computeCensusLoop, computeCensusStep]
    let mid := (lo + hi + 1) / 2
    have hmid_lt : mid < 2 ^ (m + 1) := by omega
    have hlo_len : (natToBits lo).length ≤ m + 1 := natToBits_length_le hlo
    have hhi_len : (natToBits hi).length ≤ m + 1 := natToBits_length_le hhi
    have hmid_len : (natToBits mid).length ≤ m + 1 := natToBits_length_le hmid_lt
    have hmid1_len : (natToBits (mid - 1)).length ≤ m + 1 := natToBits_length_le (by omega)
    let acc' : ProgResult :=
      ⟨(runProg O step (pairWord u acc.val)).val,
        acc.steps + (runProg O step (pairWord u acc.val)).steps + 2 * u.length + 1,
        acc.queries ++ (runProg O step (pairWord u acc.val)).queries⟩
    have hq_val : encodeCensusQuery m mid = pairWord u (natToBits mid) := rfl
    have hq_len : (encodeCensusQuery m mid).length ≤ 3 * m + 3 := by
      simp only [encodeCensusQuery, pairWord_length, List.length_replicate]
      omega
    cases hOq : O (encodeCensusQuery m mid)
    · have hv : acc'.val = pairWord (natToBits lo) (natToBits (mid - 1)) := by
        simp [acc', step, runProg, hacc, bitsToNat_natToBits, hq_val.symm, hOq, mid]
      have hqs : (runProg O step (pairWord u acc.val)).queries = [encodeCensusQuery m mid] := by
        simp [step, runProg, hacc, bitsToNat_natToBits, hq_val.symm, hOq, mid]
      have hs : (runProg O step (pairWord u acc.val)).steps ≤ 150 * m + 160 := by
        simp only [step, runProg, hacc, unpairWord_pairWord, bitsToNat_natToBits,
          wordToBool_singleton, pairWord_length, u, List.length_replicate]
        have hOq' : O (pairWord (List.replicate m true) (natToBits mid)) = false := hOq
        simp only [show (lo + hi + 1) / 2 = mid from rfl, hOq', Bool.false_eq_true, ↓reduceIte]
        omega
      obtain ⟨hv', hqc', hs', hql'⟩ := ih lo (mid - 1) acc' hv hlo (by omega)
      refine ⟨hv', ?_, ?_, ?_⟩
      · simp only [ProgResult.queryCount, acc', hqs, List.length_append, List.length_singleton] at hqc' ⊢
        omega
      · dsimp only [acc'] at hs' ⊢
        simp only [u, List.length_replicate] at hs hs' ⊢
        have h1 : (t + 1) * (160 * m + 180) = t * (160 * m + 180) + (160 * m + 180) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · intro q hq
        rcases hql' q hq with hqa | hlen
        · simp only [acc', hqs, List.mem_append, List.mem_singleton] at hqa
          rcases hqa with ha | rfl
          · exact Or.inl ha
          · exact Or.inr hq_len
        · exact Or.inr hlen
    · have hv : acc'.val = pairWord (natToBits mid) (natToBits hi) := by
        simp [acc', step, runProg, hacc, bitsToNat_natToBits, hq_val.symm, hOq, mid]
      have hqs : (runProg O step (pairWord u acc.val)).queries = [encodeCensusQuery m mid] := by
        simp [step, runProg, hacc, bitsToNat_natToBits, hq_val.symm, hOq, mid]
      have hs : (runProg O step (pairWord u acc.val)).steps ≤ 150 * m + 160 := by
        simp only [step, runProg, hacc, unpairWord_pairWord, bitsToNat_natToBits,
          wordToBool_singleton, pairWord_length, u, List.length_replicate]
        have hOq' : O (pairWord (List.replicate m true) (natToBits mid)) = true := hOq
        simp only [show (lo + hi + 1) / 2 = mid from rfl, hOq', ↓reduceIte]
        omega
      obtain ⟨hv', hqc', hs', hql'⟩ := ih mid hi acc' hv hmid_lt hhi
      refine ⟨hv', ?_, ?_, ?_⟩
      · simp only [ProgResult.queryCount, acc', hqs, List.length_append, List.length_singleton] at hqc' ⊢
        omega
      · dsimp only [acc'] at hs' ⊢
        simp only [u, List.length_replicate] at hs hs' ⊢
        have h1 : (t + 1) * (160 * m + 180) = t * (160 * m + 180) + (160 * m + 180) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · intro q hq
        rcases hql' q hq with hqa | hlen
        · simp only [acc', hqs, List.mem_append, List.mem_singleton] at hqa
          rcases hqa with ha | rfl
          · exact Or.inl ha
          · exact Or.inr hq_len
        · exact Or.inr hlen

/-- Complete resource and correctness certificate for `computeCensusProg`:
on `1^m`, it issues **exactly `m + 1` (`≤ m + 2`) adaptive queries** of length `≤ 3 * m + 3`,
runs in `≤ 200 * (m + 1) ^ 2 + 200` steps under EVERY oracle `O`, and outputs
`natToBits (oracleCensus A m)` when given oracle `censusThresholdLang A`. -/
theorem runProg_computeCensusProg (O : Word → Bool) (m : Nat) :
    let r := runProg O computeCensusProg (List.replicate m true)
    r.val = natToBits (computeCensus O m) ∧
    r.queryCount = m + 1 ∧
    r.maxQueryLen ≤ 3 * m + 3 ∧
    r.steps ≤ 200 * (m + 1) ^ 2 + 200 := by
  let u := List.replicate m true
  let step : OracleProg :=
    .ite (.query (.pair (.fst .id) (.binMidUp (.fst (.snd .id)) (.snd (.snd .id)))))
      (.pair (.binMidUp (.fst (.snd .id)) (.snd (.snd .id))) (.snd (.snd .id)))
      (.pair (.fst (.snd .id)) (.binDec (.binMidUp (.fst (.snd .id)) (.snd (.snd .id)))))
  let acc0 : ProgResult :=
    ⟨(runProg O (.pair (.const []) (.cons true .id)) u).val,
      (runProg O (.cons true .id) u).steps +
        (runProg O (.pair (.const []) (.cons true .id)) u).steps + 1,
      (runProg O (.cons true .id) u).queries ++
        (runProg O (.pair (.const []) (.cons true .id)) u).queries⟩
  have hacc0_v : acc0.val = pairWord (natToBits 0) (natToBits (2 ^ (m + 1) - 1)) := by
    simp [acc0, runProg, natToBits, natToBits_two_pow_sub_one, u, List.replicate_succ]
  have hiter_eq : runProg O (.iter (.cons true .id) (.pair (.const []) (.cons true .id)) step) u =
      runRepeat (runProg O step) u (m + 1) acc0 := by
    rw [runProg]
    have hlen : (runProg O (.cons true .id) u).val.length = m + 1 := by
      simp [runProg, u]
    rw [hlen]
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  obtain ⟨hv, hqc, hs, hql⟩ := computeCensusProg_loop_spec O m (m + 1) 0 (2 ^ (m + 1) - 1) acc0
    hacc0_v (by omega) (by omega)
  have hval : (runProg O computeCensusProg u).val = natToBits (computeCensus O m) := by
    unfold computeCensusProg; dsimp only
    rw [runProg, hiter_eq, hv, unpairWord_pairWord]
    rfl
  refine ⟨hval, ?_, ?_, ?_⟩
  · have hq_eq : (runProg O computeCensusProg u).queryCount =
        (runRepeat (runProg O step) u (m + 1) acc0).queryCount := by
      unfold computeCensusProg; dsimp only; rw [runProg, hiter_eq]; rfl
    rw [hq_eq, hqc]
    simp [acc0, runProg, ProgResult.queryCount]
  · apply maxQueryLen_le_iff.mpr
    intro q hq
    have hq' : q ∈ (runRepeat (runProg O step) u (m + 1) acc0).queries := by
      unfold computeCensusProg at hq; dsimp only at hq
      rw [runProg, hiter_eq] at hq
      exact hq
    rcases hql q hq' with h0 | hlen
    · simp [acc0, runProg] at h0
    · exact hlen
  · have hvl : (runRepeat (runProg O step) u (m + 1) acc0).val.length ≤ 3 * m + 4 := by
      rw [hv, pairWord_length]
      have hinv : ∀ (t a b : Nat), a < 2 ^ (m + 1) → b < 2 ^ (m + 1) →
          (computeCensusLoop O m t (a, b)).1 < 2 ^ (m + 1) ∧
          (computeCensusLoop O m t (a, b)).2 < 2 ^ (m + 1) := by
        intro t; induction t with
        | zero => intro a b ha hb; exact ⟨ha, hb⟩
        | succ t ih =>
          intro a b ha hb
          simp only [computeCensusLoop, computeCensusStep]
          split_ifs
          · exact ih _ b (by omega) hb
          · exact ih a _ ha (by omega)
      have hb := hinv (m + 1) 0 (2 ^ (m + 1) - 1) (by omega) (by omega)
      have h1 := natToBits_length_le hb.1
      have h2 := natToBits_length_le hb.2
      omega
    have hsteps_eq : (runProg O computeCensusProg u).steps =
        (runRepeat (runProg O step) u (m + 1) acc0).steps +
          (runRepeat (runProg O step) u (m + 1) acc0).val.length + 1 := by
      unfold computeCensusProg; dsimp only; rw [runProg, hiter_eq]
    rw [hsteps_eq]
    have hacc0_s : acc0.steps = m + 9 := by
      simp [acc0, runProg, u]; omega
    nlinarith

/-- Specialization of `runProg_computeCensusProg` to `O = censusThresholdLang A`. -/
theorem runProg_computeCensusProg_exact (A : Word → Bool) (m : Nat) :
    (runProg (censusThresholdLang A) computeCensusProg (List.replicate m true)).val =
      natToBits (oracleCensus A m) ∧
    (runProg (censusThresholdLang A) computeCensusProg (List.replicate m true)).queryCount = m + 1 := by
  have h := runProg_computeCensusProg (censusThresholdLang A) m
  rw [computeCensus_exact A m] at h
  exact ⟨h.1, h.2.1⟩

/-! ## Section 3: Flagship Theorem 2 — Eliminating `NP` Over `NE` via `AcceptWithCensus` -/

/-- Single combined acceptance predicate `AcceptWithCensusPred M A x m C`:
there exist (i) a duplicate-free list `T` of `C` certified `YES`-instances of `A` of length `≤ m`,
and (ii) a witness `w` of length `≤ M.wBound |x|` such that `M.prog` accepts `(x, w)` when every
oracle query `q` is answered purely by membership `q ∈ T`. -/
def AcceptWithCensusPred (M : ConcreteNPOracleMachine) (A : Word → Bool)
    (x : Word) (m C : Nat) : Prop :=
  ∃ T : List Word,
    T.Nodup ∧
    T.length = C ∧
    (∀ y ∈ T, y.length ≤ m ∧ A y = true) ∧
    ∃ w : Word,
      w.length ≤ M.wBound x.length ∧
      wordToBool (runProg (fun q => decide (q ∈ T)) M.prog (pairWord x w)).val = true

/-- **Flagship Theorem 2a — Exact Bidirectional Equivalence (`acceptWithCensus_iff_npOracle`):**
Whenever `M` is well-clocked and `m ≥ M.tBound x.length`, supplying the exact census
`C = oracleCensus A m` makes `AcceptWithCensusPred M A x m C` equivalent to `M.accepts A x`. -/
theorem acceptWithCensus_iff_npOracle {M : ConcreteNPOracleMachine} (hM : M.WellClocked)
    (A : Word → Bool) (x : Word) {m : Nat} (hm : M.tBound x.length ≤ m) :
    AcceptWithCensusPred M A x m (oracleCensus A m) ↔ M.accepts A x := by
  constructor
  · rintro ⟨T, hnd, hlen, hvalid, w, hw, hacc⟩
    have hagree : ∀ q : Word, q.length ≤ m → decide (q ∈ T) = A q :=
      census_table_decides_all_queries hnd hvalid hlen
    have hqlen : (runProg (fun q => decide (q ∈ T)) M.prog (pairWord x w)).maxQueryLen ≤ m :=
      Nat.le_trans (runProg_maxQueryLen_le_steps _ _ _) (Nat.le_trans (hM _ x w hw) hm)
    have hcongr := runProg_oracle_congr hagree hqlen
    exact ⟨w, hw, hcongr ▸ hacc⟩
  · rintro ⟨w, hw, hacc⟩
    let T := oracleYesList A m
    have hnd : T.Nodup := oracleYesList_nodup A m
    have hlen : T.length = oracleCensus A m := rfl
    have hvalid : ∀ y ∈ T, y.length ≤ m ∧ A y = true :=
      fun y hy => (mem_oracleYesList_iff A m y).mp hy
    have hagree : ∀ q : Word, q.length ≤ m → A q = decide (q ∈ T) :=
      fun q hq => (census_table_decides_all_queries hnd hvalid hlen q hq).symm
    have hqlen : (runProg A M.prog (pairWord x w)).maxQueryLen ≤ m :=
      Nat.le_trans (runProg_maxQueryLen_le_steps _ _ _) (Nat.le_trans (hM A x w hw) hm)
    have hcongr := runProg_oracle_congr hagree hqlen
    exact ⟨T, hnd, hlen, hvalid, w, hw, hcongr ▸ hacc⟩

/-- Canonical padded query `⟨x, 1^m, C⟩` for `acceptWithCensusLang`. -/
def encodeAcceptWithCensusQuery (x : Word) (m C : Nat) : Word :=
  pairWord (pairWord x (List.replicate m true)) (natToBits C)

/-- Single combined `NE` acceptance language `AcceptWithCensus(M, A)`:
on canonical padded input `⟨x, 1^m, C⟩`, decides `AcceptWithCensusPred M A x m C`. -/
noncomputable def acceptWithCensusLang (M : ConcreteNPOracleMachine) (A : Word → Bool)
    (z : Word) : Bool :=
  open Classical in
  match unpairWord z with
  | some (xu, cb) =>
    match unpairWord xu with
    | some (x, u) =>
      if u.all (· == true) && (cb == natToBits (bitsToNat cb)) then
        decide (AcceptWithCensusPred M A x u.length (bitsToNat cb))
      else false
    | none => false
  | none => false

/-- On canonical queries `encodeAcceptWithCensusQuery x m C`, `acceptWithCensusLang M A` decides
`AcceptWithCensusPred M A x m C`. -/
theorem acceptWithCensusLang_encode (M : ConcreteNPOracleMachine) (A : Word → Bool)
    (x : Word) (m C : Nat) :
    acceptWithCensusLang M A (encodeAcceptWithCensusQuery x m C) = true ↔
      AcceptWithCensusPred M A x m C := by
  classical
  simp [acceptWithCensusLang, encodeAcceptWithCensusQuery]

/-- **Flagship Theorem 2b (`acceptWithCensus_mem_NE`):**
Whenever `A ∈ ConcreteNE` and `M` is a well-clocked `ConcreteNPOracleMachine`, the padded single
acceptance language `acceptWithCensusLang M A` lies in `ConcreteNE`. -/
theorem acceptWithCensus_mem_NE {A : Word → Bool} (hA : ConcreteNE A)
    {M : ConcreteNPOracleMachine} (hM : M.WellClocked) :
    ConcreteNE (acceptWithCensusLang M A) := by
  obtain ⟨pA, cwA, ctA, hfA, hsA, hdA⟩ := hA
  obtain ⟨Kp, hKp⟩ := runProg_polyUnaryProg M.wConst M.wDeg
  -- Input `z = pairWord (pairWord x u) cb`, witness `Wpair = pairWord Wcert wM`.
  let zExpr : OracleProg := .fst .id
  let xuExpr : OracleProg := .fst zExpr
  let xExpr : OracleProg := .fst xuExpr
  let uExpr : OracleProg := .snd xuExpr
  let cbExpr : OracleProg := .snd zExpr
  let wPairExpr : OracleProg := .snd .id
  let wCertExpr : OracleProg := .fst wPairExpr
  let wMExpr : OracleProg := .snd wPairExpr
  let simM : OracleProg := substOracleWithEnv memWitnessListProg M.prog
  let checkCert : OracleProg :=
    .comp (verifyCertListProg pA cwA) (.pair (.pair uExpr cbExpr) wCertExpr)
  let checkWLen : OracleProg :=
    .lenLe wMExpr (.comp (polyUnaryProg M.wConst M.wDeg) xExpr)
  let runSimM : OracleProg :=
    .comp simM (.pair wCertExpr (.pair xExpr wMExpr))
  let prog : OracleProg :=
    .ite (.andB (.isPair zExpr) (.andB (.isPair xuExpr) (.isPair wPairExpr)))
      (.ite (.comp allTrueProg uExpr)
        (.ite checkWLen
          (.ite checkCert runSimM (.const [false]))
          (.const [false]))
        (.const [false]))
      (.const [false])
  have hprog_free : prog.isOracleFree = true := by
    simp [prog, zExpr, xuExpr, xExpr, uExpr, cbExpr, wPairExpr, wCertExpr, wMExpr,
      checkCert, checkWLen, runSimM, simM, OracleProg.isOracleFree,
      allTrueProg_isOracleFree, polyUnaryProg_isOracleFree,
      verifyCertListProg_isOracleFree hfA, substOracleWithEnv_isOracleFree memWitnessListProg_isOracleFree]
  -- Choose exponential witness and step constants large enough for both `Wcert` and `wM`.
  let cw' := cwA + M.wConst + M.wDeg + 6
  let cw := cw' + 2
  let baseC := ctA + cw + Kp + M.tConst + M.tDeg + 2 * M.wDeg + 12
  let ct := 3 * baseC + 24
  have hpow_mono : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h => Nat.pow_le_pow_right (by decide) h
  have hpoly_le_exp : ∀ (a b n : Nat), a * (n + 1) ^ b ≤ 2 ^ ((a + b + 1) * n + (a + b + 1)) := by
    intro a b n
    have ha : a ≤ 2 ^ a := Nat.le_of_lt Nat.lt_two_pow_self
    have hn : n + 1 ≤ 2 ^ (n + 1) := by have := Nat.lt_two_pow_self (n := n + 1); omega
    have hnb : (n + 1) ^ b ≤ 2 ^ (b * n + b) := by
      calc (n + 1) ^ b ≤ (2 ^ (n + 1)) ^ b := Nat.pow_le_pow_left hn b
        _ = 2 ^ ((n + 1) * b) := by rw [← pow_mul]
        _ = 2 ^ (b * n + b) := by congr 1; ring
    calc a * (n + 1) ^ b ≤ 2 ^ a * 2 ^ (b * n + b) := Nat.mul_le_mul ha hnb
      _ = 2 ^ (a + (b * n + b)) := by rw [← pow_add]
      _ ≤ 2 ^ ((a + b + 1) * n + (a + b + 1)) := hpow_mono _ _ (by nlinarith)
  refine ⟨prog, cw, ct, hprog_free, ?_, ?_⟩
  · intro z Wpair hWp
    have hWp' : Wpair.length ≤ 2 ^ (cw * z.length + cw) := hWp
    have hz_pow : z.length + 1 ≤ 2 ^ (z.length + 1) := by
      have := Nat.lt_two_pow_self (n := z.length + 1); omega
    let B0 := 2 ^ (baseC * z.length + baseC)
    have hpos0 : 1 ≤ B0 := Nat.one_le_two_pow
    have hB0_le_B02 : B0 ≤ B0 * B0 := Nat.le_mul_of_pos_left B0 hpos0
    have hB02_le_B03 : B0 * B0 ≤ B0 * B0 * B0 := Nat.le_mul_of_pos_right (B0 * B0) hpos0
    have hB0_le_B03 : B0 ≤ B0 * B0 * B0 := Nat.le_trans hB0_le_B02 hB02_le_B03
    have h1_le_B03 : 1 ≤ B0 * B0 * B0 := Nat.le_trans hpos0 hB0_le_B03
    have hWp_B0 : Wpair.length ≤ B0 :=
      Nat.le_trans hWp' (hpow_mono _ _ (by dsimp only [B0, baseC]; nlinarith))
    have hz_B0 : z.length + 1 ≤ B0 :=
      Nat.le_trans hz_pow (hpow_mono _ _ (by dsimp only [B0, baseC]; nlinarith))
    have hB0_cube : 500000 * (B0 * B0 * B0) ≤ 2 ^ (ct * z.length + ct) := by
      have h19 : 500000 ≤ 2 ^ 19 := by decide
      have hcube : B0 * B0 * B0 =
          2 ^ (3 * baseC * z.length + 3 * baseC) := by
        dsimp only [B0]
        rw [← pow_add, ← pow_add]
        congr 1; ring
      calc 500000 * (B0 * B0 * B0)
          ≤ 2 ^ 19 * 2 ^ (3 * baseC * z.length + 3 * baseC) := by
            rw [hcube]; exact Nat.mul_le_mul_right _ h19
        _ = 2 ^ (19 + (3 * baseC * z.length + 3 * baseC)) := by rw [← pow_add]
        _ ≤ 2 ^ (ct * z.length + ct) := hpow_mono _ _ (by dsimp only [ct]; nlinarith)
    cases huz : unpairWord z with
    | none =>
      simp only [prog, zExpr, xuExpr, wPairExpr, runProg, unpairWord_pairWord, huz,
        Option.isSome_none, Bool.false_and, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
        pairWord_length, List.length_singleton, List.length_nil]
      omega
    | some xuc =>
      rcases xuc with ⟨xu, cb⟩
      have hxu_le : xu.length ≤ z.length := unpairWord_fst_len_le huz
      have hcb_le : cb.length ≤ z.length := unpairWord_snd_len_le huz
      cases huxu : unpairWord xu with
      | none =>
        simp only [prog, zExpr, xuExpr, wPairExpr, runProg, unpairWord_pairWord, huz, huxu,
          Option.isSome_some, Option.isSome_none, Bool.false_and, Bool.and_false,
          wordToBool_singleton, Bool.false_eq_true, ↓reduceIte, pairWord_length,
          List.length_singleton]
        omega
      | some xup =>
        rcases xup with ⟨x, u⟩
        have hx_le : x.length ≤ z.length := Nat.le_trans (unpairWord_fst_len_le huxu) hxu_le
        have hu_le : u.length ≤ z.length := Nat.le_trans (unpairWord_snd_len_le huxu) hxu_le
        cases huw : unpairWord Wpair with
        | none =>
          simp only [prog, zExpr, xuExpr, wPairExpr, runProg, unpairWord_pairWord, huz, huxu, huw,
            Option.isSome_some, Option.isSome_none, Bool.and_false, wordToBool_singleton,
            Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton]
          omega
        | some wcm =>
          rcases wcm with ⟨wCert, wM⟩
          have hwc_le : wCert.length ≤ Wpair.length := unpairWord_fst_len_le huw
          have hwm_le : wM.length ≤ Wpair.length := unpairWord_snd_len_le huw
          obtain ⟨hat_v, hat_s⟩ := runProg_allTrueProg emptyOracle u
          have hat_B0 : (runProg emptyOracle allTrueProg u).steps ≤ 150 * (B0 * B0) := by
            have h1 : u.length + 1 ≤ B0 := by omega
            have hsq : (u.length + 1) ^ 2 ≤ B0 * B0 := by
              rw [sq]; exact Nat.mul_le_mul h1 h1
            omega
          obtain ⟨hpu_v, hpu_s⟩ := hKp emptyOracle x
          have hpu_B0 : (runProg emptyOracle (polyUnaryProg M.wConst M.wDeg) x).steps ≤ B0 := by
            have h1 := hpoly_le_exp Kp (2 * M.wDeg + 2) x.length
            have h2 : 2 ^ ((Kp + (2 * M.wDeg + 2) + 1) * x.length + (Kp + (2 * M.wDeg + 2) + 1)) ≤ B0 :=
              hpow_mono _ _ (by
                have hm : (Kp + (2 * M.wDeg + 2) + 1) * x.length ≤ baseC * z.length :=
                  Nat.mul_le_mul (by dsimp only [baseC]; omega) hx_le
                dsimp only [baseC] at hm ⊢; omega)
            exact Nat.le_trans hpu_s (Nat.le_trans h1 h2)
          have hwBound_B0 : M.wConst * (x.length + 1) ^ M.wDeg ≤ B0 := by
            have h1 := hpoly_le_exp M.wConst M.wDeg x.length
            have h2 : 2 ^ ((M.wConst + M.wDeg + 1) * x.length + (M.wConst + M.wDeg + 1)) ≤ B0 :=
              hpow_mono _ _ (by
                have hm : (M.wConst + M.wDeg + 1) * x.length ≤ baseC * z.length :=
                  Nat.mul_le_mul (by dsimp only [baseC, cw, cw']; omega) hx_le
                dsimp only [baseC, cw, cw'] at hm ⊢; omega)
            exact Nat.le_trans h1 h2
          have htBound_B0 : M.tBound x.length ≤ B0 := by
            unfold ConcreteNPOracleMachine.tBound
            have h1 := hpoly_le_exp M.tConst M.tDeg x.length
            have h2 : 2 ^ ((M.tConst + M.tDeg + 1) * x.length + (M.tConst + M.tDeg + 1)) ≤ B0 :=
              hpow_mono _ _ (by
                have hm : (M.tConst + M.tDeg + 1) * x.length ≤ baseC * z.length :=
                  Nat.mul_le_mul (by dsimp only [baseC]; omega) hx_le
                dsimp only [baseC] at hm ⊢; omega)
            exact Nat.le_trans h1 h2
          have hctA_B0 : 2 ^ (ctA * u.length + ctA) ≤ B0 :=
            hpow_mono _ _ (by
              have hm : ctA * u.length ≤ baseC * z.length :=
                Nat.mul_le_mul (by dsimp only [baseC]; omega) hu_le
              dsimp only [baseC] at hm ⊢; omega)
          have hcert_s := verifyCertListProg_steps pA cwA ctA hsA u cb wCert
          have hcert_B0 : (runProg emptyOracle (verifyCertListProg pA cwA)
              (pairWord (pairWord u cb) wCert)).steps ≤ 240000 * (B0 * B0) := by
            have h1 : wCert.length + 1 ≤ 2 * B0 := by omega
            have h2 : u.length + cb.length + wCert.length + 2 ^ (ctA * u.length + ctA) + 10 ≤ 15 * B0 := by
              omega
            have hprod : 8000 * (wCert.length + 1) *
                (u.length + cb.length + wCert.length + 2 ^ (ctA * u.length + ctA) + 10) ≤
                8000 * (2 * B0) * (15 * B0) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 8000 h1) h2
            have h240 : 8000 * (2 * B0) * (15 * B0) = 240000 * (B0 * B0) := by ring
            omega
          simp only [prog, zExpr, xuExpr, xExpr, uExpr, cbExpr, wPairExpr, wCertExpr, wMExpr,
            checkCert, checkWLen, runSimM, runProg, unpairWord_pairWord, huz, huxu, huw,
            Option.isSome_some, Bool.and_self, wordToBool_singleton, ↓reduceIte, hat_v, hpu_v,
            List.length_replicate, pairWord_length]
          cases hall : u.all (· == true)
          · simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton]
            omega
          · simp only [↓reduceIte]
            by_cases hwm_ok : wM.length ≤ M.wConst * (x.length + 1) ^ M.wDeg
            · simp only [hwm_ok, decide_true, ↓reduceIte]
              cases hcert_v : wordToBool (runProg emptyOracle (verifyCertListProg pA cwA)
                  (pairWord (pairWord u cb) wCert)).val
              · simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton]
                omega
              · simp only [↓reduceIte]
                let T_orc : Word → Bool := fun q => decide (q ∈ extractWitnessKeys wCert.length wCert)
                have hM_steps : (runProg T_orc M.prog (pairWord x wM)).steps ≤ M.tBound x.length :=
                  hM T_orc x wM hwm_ok
                let S_sim := 1000 * (B0 * B0)
                have hsim_spec : ∀ q ∈ (runProg T_orc M.prog (pairWord x wM)).queries,
                    (runProg emptyOracle memWitnessListProg (pairWord wCert q)).val = [T_orc q] ∧
                    (runProg emptyOracle memWitnessListProg (pairWord wCert q)).steps ≤ S_sim := by
                  intro q hq
                  obtain ⟨hmv, hms⟩ := runProg_memWitnessListProg emptyOracle wCert q
                  refine ⟨hmv, ?_⟩
                  have hql : q.length ≤ B0 :=
                    Nat.le_trans (runProg_query_length_le T_orc M.prog (pairWord x wM) q hq)
                      (Nat.le_trans hM_steps htBound_B0)
                  have h1 : wCert.length + 1 ≤ 2 * B0 := by omega
                  have h2 : wCert.length + q.length + 1 ≤ 3 * B0 := by omega
                  have hprod : 100 * (wCert.length + 1) * (wCert.length + q.length + 1) ≤
                      100 * (2 * B0) * (3 * B0) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2
                  have h600 : 100 * (2 * B0) * (3 * B0) = 600 * (B0 * B0) := by ring
                  dsimp only [S_sim]
                  omega
                have hsub_s := (runProg_substOracleWithEnv memWitnessListProg T_orc wCert S_sim
                  M.prog (pairWord x wM) hsim_spec).2
                have hsub_B0 : (runProg emptyOracle simM (pairWord wCert (pairWord x wM))).steps ≤
                    100000 * (B0 * B0 * B0) := by
                  have h1 : wCert.length + (pairWord x wM).length +
                      (runProg T_orc M.prog (pairWord x wM)).steps + S_sim + 2 ≤
                      2000 * (B0 * B0) := by
                    simp only [pairWord_length, S_sim]
                    omega
                  have h2 : (runProg T_orc M.prog (pairWord x wM)).steps ≤ B0 :=
                    Nat.le_trans hM_steps htBound_B0
                  have hprod : 50 * (wCert.length + (pairWord x wM).length +
                        (runProg T_orc M.prog (pairWord x wM)).steps + S_sim + 2) *
                        (runProg T_orc M.prog (pairWord x wM)).steps ≤
                      50 * (2000 * (B0 * B0)) * B0 :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 50 h1) h2
                  have h100k : 50 * (2000 * (B0 * B0)) * B0 = 100000 * (B0 * B0 * B0) := by ring
                  dsimp only [simM]
                  omega
                omega
            · simp only [hwm_ok, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
              omega
  · intro z
    cases huz : unpairWord z with
    | none =>
      simp [acceptWithCensusLang, prog, zExpr, runProg, huz, wordToBool]
    | some xuc =>
      rcases xuc with ⟨xu, cb⟩
      have hz_eq : z = pairWord xu cb := unpairWord_sound huz
      cases huxu : unpairWord xu with
      | none =>
        simp [acceptWithCensusLang, prog, zExpr, xuExpr, runProg, huz, huxu, wordToBool]
      | some xup =>
        rcases xup with ⟨x, u⟩
        have hxu_eq : xu = pairWord x u := unpairWord_sound huxu
        have hx_le : x.length ≤ z.length :=
          Nat.le_trans (unpairWord_fst_len_le huxu) (unpairWord_fst_len_le huz)
        have hu_le : u.length ≤ z.length :=
          Nat.le_trans (unpairWord_snd_len_le huxu) (unpairWord_fst_len_le huz)
        obtain ⟨hat_v, _⟩ := runProg_allTrueProg emptyOracle u
        obtain ⟨hpu_v, _⟩ := hKp emptyOracle x
        simp only [acceptWithCensusLang, huz, huxu]
        cases hall : u.all (· == true)
        · simp only [Bool.false_and, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
          intro Wpair _
          cases huw : unpairWord Wpair with
          | none => simp [prog, zExpr, xuExpr, wPairExpr, runProg, huz, huxu, huw, wordToBool]
          | some wcm =>
            simp only [prog, zExpr, xuExpr, uExpr, wPairExpr, runProg, unpairWord_pairWord,
              huz, huxu, huw, Option.isSome_some, Bool.and_self, ↓reduceIte,
              hat_v, hall, Bool.false_eq_true, wordToBool]
            decide
        · simp only [Bool.true_and]
          constructor
          · intro hL
            split_ifs at hL with hcanon
            · have hcan : cb = natToBits (bitsToNat cb) := by simpa using hcanon
              have hpred : AcceptWithCensusPred M A x u.length (bitsToNat cb) := by
                simpa using hL
              obtain ⟨T, hTnd, hTlen, hTvalid, wM, hwM, hMacc⟩ := hpred
              obtain ⟨S, hSpw, hSlen, hSmem⟩ := exists_sorted_wordLt T hTnd
              let attachWit : Word → Word × Word := fun y =>
                open Classical in
                if h : ∃ wy : Word, wy.length ≤ 2 ^ (cwA * y.length + cwA) ∧
                    wordToBool (runProg emptyOracle pA (pairWord y wy)).val = true then
                  (y, Classical.choose h)
                else (y, [])
              let ys := S.map attachWit
              have hys_fst : ys.map Prod.fst = S := by
                simp only [ys, List.map_map]
                have hc : Prod.fst ∘ attachWit = id := by
                  funext y; simp only [Function.comp_apply, attachWit, id]
                  split_ifs <;> rfl
                rw [hc, List.map_id]
              have hys_len : ys.length = bitsToNat cb := by rw [List.length_map, hSlen, hTlen]
              have hys_valid : ∀ p ∈ ys, p.1.length ≤ u.length ∧
                  p.2.length ≤ 2 ^ (cwA * p.1.length + cwA) ∧
                  wordToBool (runProg emptyOracle pA (pairWord p.1 p.2)).val = true := by
                intro p hp
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
                obtain ⟨hyl, hAy⟩ := hTvalid y ((hSmem y).mp hy)
                have hex := (hdA y).mp hAy
                simp only [attachWit, hex, ↓reduceDIte]
                exact ⟨hyl, Classical.choose_spec hex⟩
              let wCert := encodeWordList (ys.map (fun p => pairWord p.1 p.2))
              let Wpair := pairWord wCert wM
              have hwCert_len : wCert.length ≤ 2 ^ ((cwA + 3) * u.length + (cwA + 6)) := by
                have hitem_b : ∀ item ∈ ys.map (fun p => pairWord p.1 p.2),
                    item.length ≤ 2 * u.length + 2 ^ (cwA * u.length + cwA) + 1 := by
                  intro item hi
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
                  obtain ⟨hpl, hpw, _⟩ := hys_valid p hp
                  simp only [pairWord_length]
                  have hpow := hpow_mono (cwA * p.1.length + cwA) (cwA * u.length + cwA)
                    (Nat.add_le_add_right (Nat.mul_le_mul_left cwA hpl) cwA)
                  omega
                have hWl := encodeWordList_length_le hitem_b
                simp only [List.length_map] at hWl
                have hcard_le : ys.length ≤ 2 ^ (u.length + 1) := by
                  dsimp only [ys]
                  rw [List.length_map, hSlen]
                  have hsub : T.toFinset ⊆ oracleYesFinset A u.length := fun y hy =>
                    (mem_oracleYesFinset_iff A u.length y).mpr (hTvalid y (List.mem_toFinset.mp hy))
                  have hcl : T.length ≤ oracleCensus A u.length := by
                    rw [oracleCensus_eq_card, ← List.toFinset_card_of_nodup hTnd]
                    exact Finset.card_le_card hsub
                  exact Nat.le_trans hcl (oracleCensus_le_two_pow A u.length)
                have hu_pow : u.length + 1 ≤ 2 ^ (u.length + 1) := by
                  have := Nat.lt_two_pow_self (n := u.length + 1); omega
                have hinner : 2 * (2 * u.length + 2 ^ (cwA * u.length + cwA) + 1) + 1 ≤
                    8 * 2 ^ ((cwA + 1) * u.length + (cwA + 1)) := by
                  have h1 := hpow_mono (u.length + 1) ((cwA + 1) * u.length + (cwA + 1)) (by nlinarith)
                  have h2 := hpow_mono (cwA * u.length + cwA) ((cwA + 1) * u.length + (cwA + 1)) (by nlinarith)
                  have hpos : 1 ≤ 2 ^ ((cwA + 1) * u.length + (cwA + 1)) := Nat.one_le_two_pow
                  omega
                have hmul := Nat.le_trans hWl (Nat.mul_le_mul hcard_le hinner)
                have h8 : 8 = 2 ^ 3 := by decide
                have hcomb : 2 ^ (u.length + 1) * (8 * 2 ^ ((cwA + 1) * u.length + (cwA + 1))) =
                    2 ^ ((cwA + 2) * u.length + (cwA + 5)) := by
                  rw [h8, ← pow_add, ← pow_add]; congr 1; ring
                rw [hcomb] at hmul
                exact Nat.le_trans hmul (hpow_mono _ _ (by nlinarith))
              have hwM_len : wM.length ≤ 2 ^ ((M.wConst + M.wDeg + 1) * z.length + (M.wConst + M.wDeg + 1)) := by
                have h1 := Nat.le_trans hwM (hpoly_le_exp M.wConst M.wDeg x.length)
                exact Nat.le_trans h1 (hpow_mono _ _ (by
                  have hm := Nat.mul_le_mul_left (M.wConst + M.wDeg + 1) hx_le
                  omega))
              have hWp_len : Wpair.length ≤ 2 ^ (cw * z.length + cw) := by
                simp only [Wpair, pairWord_length]
                have h1 : 2 ^ ((cwA + 3) * u.length + (cwA + 6)) ≤ 2 ^ (cw' * z.length + cw') :=
                  hpow_mono _ _ (by
                    have hm : (cwA + 3) * u.length ≤ cw' * z.length :=
                      Nat.mul_le_mul (by dsimp only [cw']; omega) hu_le
                    dsimp only [cw'] at hm ⊢; omega)
                have h2 : 2 ^ ((M.wConst + M.wDeg + 1) * z.length + (M.wConst + M.wDeg + 1)) ≤
                    2 ^ (cw' * z.length + cw') :=
                  hpow_mono _ _ (by
                    have hm := Nat.mul_le_mul_right z.length
                      (show M.wConst + M.wDeg + 1 ≤ cw' by dsimp only [cw']; omega)
                    dsimp only [cw'] at hm ⊢; omega)
                have h4 : 4 * 2 ^ (cw' * z.length + cw') ≤ 2 ^ (cw * z.length + cw) := by
                  have hstep := hpow_mono (cw' * z.length + cw' + 2) (cw * z.length + cw)
                    (by dsimp only [cw]; nlinarith)
                  rw [Nat.pow_add] at hstep
                  simpa [Nat.mul_comm] using hstep
                have hpos : 1 ≤ 2 ^ (cw' * z.length + cw') := Nat.one_le_two_pow
                omega
              refine ⟨Wpair, hWp_len, ?_⟩
              have hcert_ok : wordToBool (runProg emptyOracle (verifyCertListProg pA cwA)
                  (pairWord (pairWord u cb) wCert)).val = true := by
                have hc := verifyCertListProg_complete pA cwA u ys (hys_fst ▸ hSpw) hys_valid
                rw [hys_len, ← hcan] at hc
                exact hc
              have hkeys : extractWitnessKeys wCert.length wCert = S := by
                have hlen : ys.length ≤ wCert.length := by
                  have h1 := length_le_encodeWordList (ys.map (fun p => pairWord p.1 p.2))
                  simpa [wCert] using h1
                rw [extractWitnessKeys_encode hlen, hys_fst]
              have horc_eq : (fun q => decide (q ∈ extractWitnessKeys wCert.length wCert)) =
                  (fun q => decide (q ∈ T)) := by
                funext q; rw [hkeys]; exact decide_eq_decide.mpr (hSmem q)
              have hsub_val : (runProg emptyOracle simM (pairWord wCert (pairWord x wM))).val =
                  (runProg (fun q => decide (q ∈ T)) M.prog (pairWord x wM)).val := by
                let Mst := (runProg (fun q => decide (q ∈ T)) M.prog (pairWord x wM)).steps
                have hsim := (runProg_substOracleWithEnv memWitnessListProg
                  (fun q => decide (q ∈ extractWitnessKeys wCert.length wCert)) wCert
                  (100 * (wCert.length + 1) * (wCert.length + Mst + 1) + 100)
                  M.prog (pairWord x wM)
                  (fun q hq => by
                    obtain ⟨hmv, hms⟩ := runProg_memWitnessListProg emptyOracle wCert q
                    refine ⟨hmv, ?_⟩
                    rw [horc_eq] at hq
                    have hql := runProg_query_length_le _ _ _ q hq
                    have hmul := Nat.mul_le_mul_left (100 * (wCert.length + 1))
                      (show wCert.length + q.length + 1 ≤ wCert.length + Mst + 1 by omega)
                    omega)).1
                rw [horc_eq] at hsim
                exact hsim
              simp only [prog, zExpr, xuExpr, xExpr, uExpr, cbExpr, wPairExpr, wCertExpr, wMExpr,
                checkCert, checkWLen, runSimM, Wpair, runProg, unpairWord_pairWord, huz, huxu,
                Option.isSome_some, Bool.and_self, wordToBool_singleton, ↓reduceIte, hat_v, hall,
                hpu_v, List.length_replicate, show wM.length ≤ M.wConst * (x.length + 1) ^ M.wDeg from hwM,
                decide_true, hcert_ok, hsub_val, hMacc]
          · rintro ⟨Wpair, _, hacc⟩
            cases huw : unpairWord Wpair with
            | none =>
              simp [prog, zExpr, xuExpr, wPairExpr, runProg, huz, huxu, huw, wordToBool] at hacc
            | some wcm =>
              rcases wcm with ⟨wCert, wM⟩
              simp only [prog, zExpr, xuExpr, xExpr, uExpr, cbExpr, wPairExpr, wCertExpr, wMExpr,
                checkCert, checkWLen, runSimM, runProg, unpairWord_pairWord, huz, huxu, huw,
                Option.isSome_some, Bool.and_self, wordToBool_singleton, ↓reduceIte, hat_v, hall,
                hpu_v, List.length_replicate] at hacc
              by_cases hwm_ok : wM.length ≤ M.wConst * (x.length + 1) ^ M.wDeg
              · simp only [hwm_ok, decide_true, ↓reduceIte] at hacc
                cases hcert_v : wordToBool (runProg emptyOracle (verifyCertListProg pA cwA)
                    (pairWord (pairWord u cb) wCert)).val
                · simp [hcert_v, wordToBool_singleton] at hacc
                · simp only [hcert_v, ↓reduceIte] at hacc
                  obtain ⟨hcb_eq, hpw, hvalid⟩ := verifyCertListProg_sound pA cwA u cb wCert hcert_v
                  let T := extractWitnessKeys wCert.length wCert
                  have hcan : (cb == natToBits (bitsToNat cb)) = true := by
                    simp [hcb_eq, bitsToNat_natToBits]
                  simp only [hcan, ↓reduceIte, decide_eq_true_eq]
                  refine ⟨T, wordLt_sorted_nodup hpw, by rw [hcb_eq, bitsToNat_natToBits], ?_,
                    wM, hwm_ok, ?_⟩
                  · intro y hy
                    obtain ⟨hyl, wy, hwyl, hpA⟩ := hvalid y hy
                    exact ⟨hyl, (hdA y).mpr ⟨wy, hwyl, hpA⟩⟩
                  · let Mst := (runProg (fun q => decide (q ∈ T)) M.prog (pairWord x wM)).steps
                    have hsub_val := (runProg_substOracleWithEnv memWitnessListProg
                      (fun q => decide (q ∈ T)) wCert
                      (100 * (wCert.length + 1) * (wCert.length + Mst + 1) + 100)
                      M.prog (pairWord x wM)
                      (fun q hq => by
                        obtain ⟨hmv, hms⟩ := runProg_memWitnessListProg emptyOracle wCert q
                        refine ⟨hmv, ?_⟩
                        have hql := runProg_query_length_le _ _ _ q hq
                        have hmul := Nat.mul_le_mul_left (100 * (wCert.length + 1))
                          (show wCert.length + q.length + 1 ≤ wCert.length + Mst + 1 by omega)
                        omega)).1
                    rwa [hsub_val] at hacc
              · simp [hwm_ok, wordToBool_singleton] at hacc

/-! ### Prefix-Routing Combinator and `NP^{NE} ⊆ P^{NE}` Collapse -/

/-- Routes every oracle query `q` of `p` to `b :: q` (targeting one half of a `disjointUnion`). -/
def shiftOracle (b : Bool) : OracleProg → OracleProg
  | .const w => .const w
  | .id => .id
  | .cons c p => .cons c (shiftOracle b p)
  | .isNil p => .isNil (shiftOracle b p)
  | .head p => .head (shiftOracle b p)
  | .tail p => .tail (shiftOracle b p)
  | .lenUnary p => .lenUnary (shiftOracle b p)
  | .append p q => .append (shiftOracle b p) (shiftOracle b q)
  | .pair p q => .pair (shiftOracle b p) (shiftOracle b q)
  | .fst p => .fst (shiftOracle b p)
  | .snd p => .snd (shiftOracle b p)
  | .isPair p => .isPair (shiftOracle b p)
  | .eqWord p q => .eqWord (shiftOracle b p) (shiftOracle b q)
  | .ltWord p q => .ltWord (shiftOracle b p) (shiftOracle b q)
  | .lenLe p q => .lenLe (shiftOracle b p) (shiftOracle b q)
  | .notB p => .notB (shiftOracle b p)
  | .andB p q => .andB (shiftOracle b p) (shiftOracle b q)
  | .binInc p => .binInc (shiftOracle b p)
  | .binDec p => .binDec (shiftOracle b p)
  | .binMidUp p q => .binMidUp (shiftOracle b p) (shiftOracle b q)
  | .lenLeExp c p q => .lenLeExp c (shiftOracle b p) (shiftOracle b q)
  | .comp g f => .comp (shiftOracle b g) (shiftOracle b f)
  | .ite c t e => .ite (shiftOracle b c) (shiftOracle b t) (shiftOracle b e)
  | .iter bd i s => .iter (shiftOracle b bd) (shiftOracle b i) (shiftOracle b s)
  | .query arg => .query (.cons b (shiftOracle b arg))

/-- Exact simulation, query-count preservation, and `≤ 3x` step bound for `shiftOracle b`. -/
theorem runProg_shiftOracle (O : Word → Bool) (b : Bool) :
    ∀ (p : OracleProg) (x : Word),
      let r' := runProg O (shiftOracle b p) x
      let r := runProg (fun q => O (b :: q)) p x
      r'.val = r.val ∧ r'.queryCount = r.queryCount ∧ r'.steps ≤ 3 * r.steps := by
  intro p
  induction p with
  | const w => intro x; simp [shiftOracle, runProg, ProgResult.queryCount]
  | id => intro x; simp [shiftOracle, runProg, ProgResult.queryCount]
  | cons _ p ih | isNil p ih | head p ih | tail p ih | lenUnary p ih
  | fst p ih | snd p ih | isPair p ih | notB p ih | binInc p ih | binDec p ih =>
    intro x
    obtain ⟨hv, hqc, hs⟩ := ih x
    simp only [shiftOracle, runProg, ProgResult.queryCount, hv] at hqc ⊢
    exact ⟨trivial, hqc, by omega⟩
  | append p q ihp ihq | pair p q ihp ihq | eqWord p q ihp ihq | ltWord p q ihp ihq
  | lenLe p q ihp ihq | andB p q ihp ihq | binMidUp p q ihp ihq | lenLeExp _ p q ihp ihq =>
    intro x
    obtain ⟨hvp, hqcp, hsp⟩ := ihp x
    obtain ⟨hvq, hqcq, hsq⟩ := ihq x
    simp only [shiftOracle, runProg, ProgResult.queryCount, List.length_append, hvp, hvq] at hqcp hqcq ⊢
    exact ⟨trivial, by omega, by omega⟩
  | comp g f ihg ihf =>
    intro x
    obtain ⟨hvf, hqcf, hsf⟩ := ihf x
    obtain ⟨hvg, hqcg, hsg⟩ := ihg (runProg (fun q => O (b :: q)) f x).val
    simp only [shiftOracle, runProg, ProgResult.queryCount, List.length_append, hvf, hvg] at hqcf hqcg ⊢
    exact ⟨trivial, by omega, by omega⟩
  | ite c t e ihc iht ihe =>
    intro x
    obtain ⟨hvc, hqcc, hsc⟩ := ihc x
    simp only [shiftOracle, runProg]
    cases hc : wordToBool (runProg (fun q => O (b :: q)) c x).val
    · simp only [hvc, hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hve, hqce, hse⟩ := ihe x
      simp only [ProgResult.queryCount, List.length_append] at hqcc hqce ⊢
      exact ⟨hve, by omega, by omega⟩
    · simp only [hvc, hc, ↓reduceIte]
      obtain ⟨hvt, hqct, hst⟩ := iht x
      simp only [ProgResult.queryCount, List.length_append] at hqcc hqct ⊢
      exact ⟨hvt, by omega, by omega⟩
  | iter bd i s ihb ihi ihs =>
    intro x
    obtain ⟨hvb, hqcb, hsb⟩ := ihb x
    obtain ⟨hvi, hqci, hsi⟩ := ihi x
    simp only [shiftOracle, runProg, hvb]
    have hloop : ∀ (n : Nat) (acc1 acc2 : ProgResult),
        acc1.val = acc2.val →
        acc1.queryCount = acc2.queryCount →
        acc1.steps ≤ 3 * acc2.steps →
        (runRepeat (runProg O (shiftOracle b s)) x n acc1).val =
          (runRepeat (runProg (fun q => O (b :: q)) s) x n acc2).val ∧
        (runRepeat (runProg O (shiftOracle b s)) x n acc1).queryCount =
          (runRepeat (runProg (fun q => O (b :: q)) s) x n acc2).queryCount ∧
        (runRepeat (runProg O (shiftOracle b s)) x n acc1).steps ≤
          3 * (runRepeat (runProg (fun q => O (b :: q)) s) x n acc2).steps := by
      intro n
      induction n with
      | zero => intro _ _ hv hqc hs; exact ⟨hv, hqc, hs⟩
      | succ n ihn =>
        intro acc1 acc2 hv hqc hs
        simp only [runRepeat]
        obtain ⟨hvs, hqcs, hss⟩ := ihs (pairWord x acc2.val)
        rw [hv]
        apply ihn
        · exact hvs
        · simp only [ProgResult.queryCount, List.length_append] at hqc hqcs ⊢
          omega
        · dsimp only; omega
    apply hloop
    · exact hvi
    · simp only [ProgResult.queryCount, List.length_append] at hqcb hqci ⊢
      omega
    · dsimp only; omega
  | query arg ih =>
    intro x
    obtain ⟨hva, hqca, hsa⟩ := ih x
    simp only [shiftOracle, runProg, ProgResult.queryCount, List.length_append,
      List.length_cons, hva] at hqca ⊢
    exact ⟨trivial, by omega, by omega⟩

/-- **Flagship Theorem 2c — Quantitative `NP^{NE} ⊆ P^{NE}` Collapse (`np_ne_subset_p_ne_bounded`):**
Any language `L` decided by a well-clocked `NP^A` machine `M` with `A ∈ ConcreteNE` is decided in
deterministic polynomial time using **at most `M.tBound |x| + 2` adaptive queries** to the single
combined `NE` oracle `U := CensusNE(A) ⊕ AcceptWithCensus(M, A) ∈ ConcreteNE`. -/
theorem np_ne_subset_p_ne_bounded {A L : Word → Bool} (hA : ConcreteNE A)
    {M : ConcreteNPOracleMachine} (hM : M.WellClocked)
    (hL : ∀ x : Word, L x = true ↔ M.accepts A x) :
    ∃ U : Word → Bool, ConcreteNE U ∧
      InPOracleBounded U (fun n => M.tBound n + 2) L := by
  let U := disjointUnion (censusThresholdLang A) (acceptWithCensusLang M A)
  have hU : ConcreteNE U :=
    concreteNE_disjointUnion (censusThreshold_mem_NE hA) (acceptWithCensus_mem_NE hA hM)
  obtain ⟨Ku, hKu⟩ := runProg_polyUnaryProg M.tConst M.tDeg
  let uProg : OracleProg := polyUnaryProg M.tConst M.tDeg
  let censusProg : OracleProg := .comp (shiftOracle false computeCensusProg) uProg
  let collapseProg : OracleProg := .query (.cons true (.pair (.pair .id uProg) censusProg))
  let Ktot := 1000 * (Ku + M.tConst + 1) ^ 2 + 2000
  refine ⟨U, hU, collapseProg, Ktot, 2 * M.tDeg + 2, ?_, ?_, ?_⟩
  · intro O x
    let N := x.length + 1
    let m := M.tBound x.length
    obtain ⟨hu_v, hu_s⟩ := hKu O x
    have hu_v' : (runProg O uProg x).val = List.replicate m true := hu_v
    have hu_s' : (runProg O uProg x).steps ≤ Ku * N ^ (2 * M.tDeg + 2) := hu_s
    have hshift := runProg_shiftOracle O false computeCensusProg (List.replicate m true)
    have hcc := runProg_computeCensusProg (fun q => O (false :: q)) m
    have hc_len : (runProg O censusProg x).val.length ≤ m + 1 := by
      simp only [censusProg, runProg, hu_v']
      have h1 : (runProg O (shiftOracle false computeCensusProg) (List.replicate m true)).val =
          natToBits (computeCensus (fun q => O (false :: q)) m) := hshift.1.trans hcc.1
      rw [h1]
      apply natToBits_length_le
      have hinv : ∀ (t a b : Nat), a < 2 ^ (m + 1) → b < 2 ^ (m + 1) →
          (computeCensusLoop (fun q => O (false :: q)) m t (a, b)).1 < 2 ^ (m + 1) ∧
          (computeCensusLoop (fun q => O (false :: q)) m t (a, b)).2 < 2 ^ (m + 1) := by
        intro t; induction t with
        | zero => intro a b ha hb; exact ⟨ha, hb⟩
        | succ t ih =>
          intro a b ha hb
          simp only [computeCensusLoop, computeCensusStep]
          split_ifs
          · exact ih _ b (by omega) hb
          · exact ih a _ ha (by omega)
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      exact (hinv (m + 1) 0 (2 ^ (m + 1) - 1) (by omega) (by omega)).1
    have hc_steps : (runProg O censusProg x).steps ≤
        Ku * N ^ (2 * M.tDeg + 2) + 3 * (200 * (m + 1) ^ 2 + 200) + 1 := by
      simp only [censusProg, runProg, hu_v']
      have h3 := hshift.2.2
      have h4 := hcc.2.2.2
      omega
    have hm_le : m + 1 ≤ (M.tConst + 1) * N ^ (M.tDeg + 1) := by
      have hm_eq : m = M.tConst * N ^ M.tDeg := rfl
      have h1 : 1 ≤ N ^ (M.tDeg + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2 : N ^ M.tDeg ≤ N ^ (M.tDeg + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
      have h3 : M.tConst * N ^ M.tDeg ≤ M.tConst * N ^ (M.tDeg + 1) := Nat.mul_le_mul_left _ h2
      rw [hm_eq, Nat.add_mul, Nat.one_mul]
      omega
    have hm_sq : (m + 1) ^ 2 ≤ (M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) := by
      calc (m + 1) ^ 2 ≤ ((M.tConst + 1) * N ^ (M.tDeg + 1)) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = (M.tConst + 1) ^ 2 * (N ^ (M.tDeg + 1)) ^ 2 := by rw [mul_pow]
        _ = (M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) := by
            rw [← pow_mul]; congr 2; ring
    have hN_pow : N ≤ N ^ (2 * M.tDeg + 2) := by
      have h1 := Nat.pow_le_pow_right (show 1 ≤ N from Nat.succ_pos _) (show 1 ≤ 2 * M.tDeg + 2 by omega)
      rwa [Nat.pow_one] at h1
    have h1_pow : 1 ≤ N ^ (2 * M.tDeg + 2) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hKu_le : Ku ≤ (Ku + M.tConst + 1) ^ 2 := by nlinarith
    have hMc_le : (M.tConst + 1) ^ 2 ≤ (Ku + M.tConst + 1) ^ 2 := by nlinarith
    have hm_pow : m + 1 ≤ (M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) := by
      have h1 : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by decide) _
      exact Nat.le_trans h1 hm_sq
    simp only [collapseProg, runProg, hu_v', pairWord_length, List.length_cons, List.length_replicate]
    have hfin : ((1 + (runProg O uProg x).steps + 2 * x.length + m + 2) +
          (runProg O censusProg x).steps + 2 * (2 * x.length + m + 1) +
          (runProg O censusProg x).val.length + 2 + 1) +
        (2 * (2 * x.length + m + 1) + (runProg O censusProg x).val.length + 1 + 1) + 1 ≤
        Ktot * N ^ (2 * M.tDeg + 2) := by
      have hKu_mul : Ku * N ^ (2 * M.tDeg + 2) ≤ (Ku + M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) :=
        Nat.mul_le_mul_right _ hKu_le
      have hMc_mul : (M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) ≤
          (Ku + M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) :=
        Nat.mul_le_mul_right _ hMc_le
      have hP_pos : 1 ≤ (Ku + M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2) := by nlinarith
      dsimp only [Ktot]
      have hK_eq : (1000 * (Ku + M.tConst + 1) ^ 2 + 2000) * N ^ (2 * M.tDeg + 2) =
          1000 * ((Ku + M.tConst + 1) ^ 2 * N ^ (2 * M.tDeg + 2)) + 2000 * N ^ (2 * M.tDeg + 2) := by
        ring
      rw [hK_eq]
      omega
    exact hfin
  · intro x
    let m := M.tBound x.length
    obtain ⟨hu_v, _⟩ := hKu U x
    have hu_v' : (runProg U uProg x).val = List.replicate m true := hu_v
    have hu_q : (runProg U uProg x).queries = [] :=
      (runProg_oracleFree_eq (polyUnaryProg_isOracleFree M.tConst M.tDeg) U emptyOracle x).2
    have hshift := runProg_shiftOracle U false computeCensusProg (List.replicate m true)
    have hcc := runProg_computeCensusProg (fun q => U (false :: q)) m
    simp only [collapseProg, censusProg, ProgResult.queryCount, runProg, hu_v', hu_q,
      List.length_append, List.length_nil, List.length_singleton, Nat.zero_add, Nat.add_zero]
    have hq_eq : (runProg U (shiftOracle false computeCensusProg) (List.replicate m true)).queries.length =
        m + 1 := by
      change (runProg U (shiftOracle false computeCensusProg) (List.replicate m true)).queryCount = m + 1
      exact hshift.2.1.trans hcc.2.1
    rw [hq_eq]
  · intro x
    let m := M.tBound x.length
    obtain ⟨hu_v, _⟩ := hKu U x
    have hu_v' : (runProg U uProg x).val = List.replicate m true := hu_v
    have hU_false : (fun q => U (false :: q)) = censusThresholdLang A := rfl
    have hshift := runProg_shiftOracle U false computeCensusProg (List.replicate m true)
    have hcc := runProg_computeCensusProg_exact A m
    have hc_val : (runProg U censusProg x).val = natToBits (oracleCensus A m) := by
      simp only [censusProg, runProg, hu_v']
      rw [hshift.1, hU_false, hcc.1]
    simp only [collapseProg, runProg, hu_v', hc_val, wordToBool_singleton]
    change acceptWithCensusLang M A (encodeAcceptWithCensusQuery x m (oracleCensus A m)) = L x
    apply Bool.eq_iff_iff.mpr
    rw [acceptWithCensusLang_encode, acceptWithCensus_iff_npOracle hM A x (Nat.le_refl m), hL x]

/-- **Flagship Theorem 2d (`np_ne_subset_p_ne`):** `NP^{NE} ⊆ P^{NE}`. -/
theorem np_ne_subset_p_ne {L : Word → Bool} (h : InNP_NE L) : InP_NE L := by
  obtain ⟨A, hA, M, hM, hL⟩ := h
  obtain ⟨U, hU, p, c, d, hsteps, _, hdec⟩ := np_ne_subset_p_ne_bounded hA hM hL
  exact ⟨U, hU, p, c, d, hsteps, hdec⟩

end PNP.Hema87

