/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97UniversalMeasureMartingaleCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Diagonalization, Randomness Consequences, Sharpness, and Witnesses for Lutz (1997)

This file proves the diagonalization lower bounds, `p`-randomness consequences, sharpness
contrasts, and executable `decide` witnesses for Jack H. Lutz (1997), *"Observations on
Measure and Lowness for `Δ_2^P`"*, *Theory of Computing Systems* 30(4):429–442
(`doi:10.1007/s002240000060`):

1. **Section 1 — Parameterized Greedy Martingale Diagonalization:**
   - `diagPrefix`, `diagLang`, `not_succeeds_diagLang`, and clocked diagonalizer `diagProg`.
   - `lutz97_e_not_p_measure_zero` (`μ_p(E) ≠ 0`),
   - `lutz97_esat_not_delta2_measure_zero` (`μ_{Δ_2^P}(E^{SAT}) ≠ 0`),
   - `lutz97_exp_not_p2_measure_zero` (`μ_{p_2}(EXP) ≠ 0`).
2. **Section 2 — `p`-Randomness & Non-Zero Measure Separation Consequences:**
   - `lutz97_prandom_consequences`,
   - `lutz97_p_measure_np_nonzero_consequences`,
   - `lutz97_p2_measure_np_nonzero_not_ppoly_bound`,
   - `lutz97_e_measure_np_nonzero_not_ppoly`,
   - `lutz97_ppoly_p_measure_zero_iff_no_nonnegligible_subset`.
3. **Section 3 — Four Sharpness Contrasts:**
   - `lutz97_non_np_tally_in_el2_not_in_low` (`L_k ⊊ EL_k` via a non-`NP` tally language),
   - `lutz97_p_measure_strictly_inside_delta2_under_sep` (`μ_p` vs `μ_{Δ_2^P}`),
   - `lutz97_dense_random_resists_sparse_martingale`,
   - `lutz97_sparse_not_subset_el2` (Allender–Hemachandra 1992 sharpness contrast:
     `∃ S, IsSparse S ∧ InEL 3 S ∧ ¬ InEL 2 S`).
4. **Section 4 — Four Executable `decide` Witnesses:**
   - `lutz97_witness1_delta2_sat_martingale_decide`,
   - `lutz97_witness2_low_np_substitution_trace_decide`,
   - `lutz97_witness3_census_sparse_el2_decide`,
   - `lutz97_witness4_ville_conservation_and_avoidance_decide`.
-/

namespace PNP.Lutz97

/-! ## Section 1: Parameterized Greedy Martingale Diagonalization -/

/-- Greedy martingale-avoiding prefix sequence of length `k`, picking `true` whenever
`d(w ++ [true]) ≤ d(w ++ [false])` and `false` otherwise. -/
def diagPrefix (d : Martingale) : ℕ → Word
  | 0 => []
  | k + 1 =>
    let w := diagPrefix d k
    w ++ [decide (d.val (w ++ [true]) ≤ d.val (w ++ [false]))]

/-- Length invariant: `(diagPrefix d k).length = k`. -/
@[simp] theorem diagPrefix_length (d : Martingale) (k : ℕ) : (diagPrefix d k).length = k := by
  induction k with
  | zero => rfl
  | succ r ih => simp [diagPrefix, ih]

/-- Monotone capital bound along `diagPrefix d`: `d.val (diagPrefix d k) ≤ d.val []`. -/
theorem diagPrefix_val_le (d : Martingale) (k : ℕ) : d.val (diagPrefix d k) ≤ d.val [] := by
  induction k with
  | zero => exact le_rfl
  | succ r ih =>
    dsimp only [diagPrefix]
    have hfair := d.fair (diagPrefix d r)
    by_cases h : d.val (diagPrefix d r ++ [true]) ≤ d.val (diagPrefix d r ++ [false])
    · simp only [h, decide_true]; linarith
    · simp only [h, decide_false]; linarith

/-- Greedy diagonalization language associated with a martingale `d`. -/
def diagLang (d : Martingale) : Lang :=
  fun x =>
    let w := diagPrefix d (wordToNat x)
    decide (d.val (w ++ [true]) ≤ d.val (w ++ [false]))

/-- Exact characteristic-prefix identity: `charPrefix (diagLang d) k = diagPrefix d k`. -/
theorem charPrefix_diagLang (d : Martingale) (k : ℕ) :
    charPrefix (diagLang d) k = diagPrefix d k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    change charPrefix (diagLang d) r ++ [diagLang d (natToWord r)] = diagPrefix d (r + 1)
    rw [ih]
    simp only [diagPrefix, diagLang, wordToNat_natToWord]

/-- Every martingale fails to succeed on its own greedy diagonalization language. -/
theorem not_succeeds_diagLang (d : Martingale) : ¬ d.Succeeds (diagLang d) := by
  intro hsucc
  obtain ⟨n, hn⟩ := hsucc (d.val [] + 1)
  rw [charPrefix_diagLang] at hn
  have hle := diagPrefix_val_le d n
  linarith

private def diagBitProg (P : LutzProg) : LutzProg :=
  let w0 : LutzProg := .comp (.mkPair .id (.constVal (.word [false]))) (.prim .wordAppend)
  let w1 : LutzProg := .comp (.mkPair .id (.constVal (.word [true]))) (.prim .wordAppend)
  .comp (.mkPair (.comp w1 P) (.comp w0 P)) (.prim .ratLe)

private def diagStepProg (P : LutzProg) : LutzProg :=
  .ite (diagBitProg P)
    (.comp (.mkPair .id (.constVal (.word [true]))) (.prim .wordAppend))
    (.comp (.mkPair .id (.constVal (.word [false]))) (.prim .wordAppend))

private def diagProg (P : LutzProg) : LutzProg :=
  let nP : LutzProg := .prim .wordToNat
  let init : LutzProg := .mkPair nP (.constVal (.word []))
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) (diagStepProg P))
  let fin : LutzProg := .comp init (.iter (.prim .fst) stepW)
  .comp (.comp fin (.prim .snd)) (diagBitProg P)

private theorem eval_diagBitProg {A : Oracle} {d : Martingale} {P : LutzProg} {B N : ℕ}
    (hP : ∀ w : Word, w.length ≤ N + 1 → runRat A B P w = some (d.val w))
    {w : Word} (hw : w.length ≤ N) :
    ∃ r, evalProg (totalOracle A) (4 * B + 20 * N + 60) (diagBitProg P) (.word w) =
      some (.done (.bool (decide (d.val (w ++ [true]) ≤ d.val (w ++ [false])))), r) := by
  let O := totalOracle A
  have hid := evalProg_id_spec O (.word w)
  have hf := evalProg_constVal_spec O (.word [false]) (.word w)
  have ht := evalProg_constVal_spec O (.word [true]) (.word w)
  obtain ⟨r0, hw0⟩ := evalProg_binPrim_spec (op := .wordAppend) hid hf
  obtain ⟨r1, hw1⟩ := evalProg_binPrim_spec (op := .wordAppend) hid ht
  simp only [evalPrim] at hw0 hw1
  have hrun0 := hP (w ++ [false]) (by simp; omega)
  have hrun1 := hP (w ++ [true]) (by simp; omega)
  unfold runRat runVal at hrun0 hrun1
  cases hev0 : evalProg O B P (.word (w ++ [false])) with
  | none => rw [hev0] at hrun0; simp at hrun0
  | some p0 =>
    rcases p0 with ⟨res0, rem0⟩
    cases res0 with
    | need _ => rw [hev0] at hrun0; simp at hrun0
    | done v0 =>
      cases v0 with
      | rat q0 =>
        rw [hev0] at hrun0; simp only [Option.some.injEq] at hrun0; subst hrun0
        cases hev1 : evalProg O B P (.word (w ++ [true])) with
        | none => rw [hev1] at hrun1; simp at hrun1
        | some p1 =>
          rcases p1 with ⟨res1, rem1⟩
          cases res1 with
          | need _ => rw [hev1] at hrun1; simp at hrun1
          | done v1 =>
            cases v1 with
            | rat q1 =>
              rw [hev1] at hrun1; simp only [Option.some.injEq] at hrun1; subst hrun1
              have hsz0 : valSize (.rat (d.val (w ++ [false]))) ≤ B + N + 3 := by
                have h1 := evalProg_done_size_le hev0
                have h2 : valSize (.word (w ++ [false])) = w.length + 2 := by
                  simp [valSize]
                have hsub := Nat.sub_le B rem0
                omega
              have hsz1 : valSize (.rat (d.val (w ++ [true]))) ≤ B + N + 3 := by
                have h1 := evalProg_done_size_le hev1
                have h2 : valSize (.word (w ++ [true])) = w.length + 2 := by
                  simp [valSize]
                have hsub := Nat.sub_le B rem1
                omega
              obtain ⟨rc0, hc0⟩ := evalProg_comp_spec hw0 hev0
              obtain ⟨rc1, hc1⟩ := evalProg_comp_spec hw1 hev1
              obtain ⟨rle, hle⟩ := evalProg_binPrim_spec (op := .ratLe) hc1 hc0
              simp only [evalPrim] at hle
              exact ⟨_, by
                dsimp only [diagBitProg]
                exact evalProg_mono (g₂ := 4 * B + 20 * N + 60) (by
                  simp only [valSize, List.length_append, List.length_singleton] at hsz0 hsz1 ⊢
                  omega) hle⟩
            | _ => rw [hev1] at hrun1; simp at hrun1
      | _ => rw [hev0] at hrun0; simp at hrun0

private theorem eval_diagProg {A : Oracle} {d : Martingale} {P : LutzProg} {B : ℕ} (x : Word)
    (hP : ∀ w : Word, w.length ≤ wordToNat x + 1 → runRat A B P w = some (d.val w)) :
    runBool A ((wordToNat x + 2) * (4 * B + 50 * wordToNat x + 140)) (diagProg P) x =
      some (diagLang d x) := by
  let O := totalOracle A
  set N := wordToNat x
  have hlogN : Nat.log2 N ≤ N := Nat.log2_le_self _
  have hxlen : x.length ≤ N := by
    have h1 := two_pow_sub_one_le_wordToNat x
    have h2 : x.length ≤ 2 ^ x.length - 1 := by
      have := Nat.lt_two_pow_self (n := x.length); omega
    dsimp only [N]; omega
  let stAt : ℕ → LutzVal := fun k => .pair (.nat N) (.word (diagPrefix d k))
  let stepW : LutzProg := .mkPair (.prim .fst) (.comp (.prim .snd) (diagStepProg P))
  have hstep : ∀ k < N, ∃ r, evalProg O (4 * B + 40 * N + 110) stepW (stAt k) =
      some (.done (stAt (k + 1)), r) := by
    intro k hk
    set wk := diagPrefix d k
    have hwk_len : wk.length = k := diagPrefix_length d k
    have h1 := evalProg_prim_spec O .fst (stAt k)
    have h2 := evalProg_prim_spec O .snd (stAt k)
    simp only [evalPrim, stAt] at h1 h2
    obtain ⟨rb, hb⟩ := eval_diagBitProg hP (w := wk) (by omega)
    have hid := evalProg_id_spec O (.word wk)
    have ht := evalProg_constVal_spec O (.word [true]) (.word wk)
    have hf := evalProg_constVal_spec O (.word [false]) (.word wk)
    obtain ⟨rT, hT⟩ := evalProg_binPrim_spec (op := .wordAppend) hid ht
    obtain ⟨rF, hF⟩ := evalProg_binPrim_spec (op := .wordAppend) hid hf
    simp only [evalPrim] at hT hF
    let brT : LutzProg := .comp (.mkPair .id (.constVal (.word [true]))) (.prim .wordAppend)
    let brF : LutzProg := .comp (.mkPair .id (.constVal (.word [false]))) (.prim .wordAppend)
    have hds : ∃ r, evalProg O (4 * B + 30 * N + 85) (diagStepProg P) (.word wk) =
        some (.done (.word (diagPrefix d (k + 1))), r) := by
      by_cases hc : d.val (wk ++ [true]) ≤ d.val (wk ++ [false])
      · simp only [hc, decide_true] at hb
        have hnext : diagPrefix d (k + 1) = wk ++ [true] := by
          simp only [diagPrefix, wk, hc, decide_true]
        rw [hnext]
        obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := brF) hb hT
        exact ⟨_, by
          dsimp only [diagStepProg]
          exact evalProg_mono (g₂ := 4 * B + 30 * N + 85) (by
            simp only [valSize, List.length_append, List.length_singleton, hwk_len]; omega) hi⟩
      · simp only [hc, decide_false] at hb
        have hnext : diagPrefix d (k + 1) = wk ++ [false] := by
          simp only [diagPrefix, wk, hc, decide_false]
        rw [hnext]
        obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := brT) hb hF
        exact ⟨_, by
          dsimp only [diagStepProg]
          exact evalProg_mono (g₂ := 4 * B + 30 * N + 85) (by
            simp only [valSize, List.length_append, List.length_singleton, hwk_len]; omega) hi⟩
    obtain ⟨rds, hds'⟩ := hds
    obtain ⟨rc, hc⟩ := evalProg_comp_spec h2 hds'
    obtain ⟨rmk, hmk⟩ := evalProg_mkPair_spec h1 hc
    exact ⟨_, evalProg_mono (g₂ := 4 * B + 40 * N + 110) (by
      simp only [valSize, diagPrefix_length]; omega) hmk⟩
  have hnP := evalProg_prim_spec O .wordToNat (.word x)
  simp only [evalPrim] at hnP
  have hnil := evalProg_constVal_spec O (.word []) (.word x)
  obtain ⟨rinit, hinit⟩ := evalProg_mkPair_spec hnP hnil
  have hfst0 := evalProg_prim_spec O .fst (stAt 0)
  simp only [evalPrim] at hfst0
  obtain ⟨rit, hit⟩ := evalIter_run_of_step stAt N hstep
  obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hfst0 hit
  change evalProg O _ _ (.pair (.nat N) (.word [])) = _ at hloop
  obtain ⟨rfin, hfin⟩ := evalProg_comp_spec hinit hloop
  obtain ⟨rsnd, hsnd⟩ := evalProg_unPrim_spec (op := .snd) hfin
  simp only [evalPrim, stAt] at hsnd
  obtain ⟨rbit, hbit⟩ := eval_diagBitProg hP (w := diagPrefix d N) (by simp)
  obtain ⟨rres, hres⟩ := evalProg_comp_spec hsnd hbit
  have htot : N * (4 * B + 40 * N + 110 + 1) + (4 * B + 30 * N + 90) ≤
      (N + 2) * (4 * B + 50 * N + 140) := by nlinarith
  have hN_eq : wordToNat x = N := rfl
  have hfinal := evalProg_mono (g₂ := (N + 2) * (4 * B + 50 * N + 140)) (by
    simp only [hN_eq, valSize, diagPrefix_length, List.length_nil]; omega) hres
  unfold runBool runVal diagProg diagLang; dsimp only
  change (match match evalProg O _ _ (.word x) with
    | some (.done out, _) => some out | _ => none with
    | some (.bool b) => some b | _ => none) = _
  rw [hfinal]

private lemma diag_poly_in_exp (p : PolyBound) :
    ∃ C : ℕ, ∀ x : Word,
      (wordToNat x + 2) * (4 * p.eval (wordToNat x + 1) + 50 * wordToNat x + 140) ≤
      2 ^ (C * (x.length + 1)) := by
  refine ⟨2 * p.k + Nat.log2 p.c + 20, fun x => ?_⟩
  set n := x.length
  set N := wordToNat x
  have hN_lt : N < 2 ^ (n + 1) := wordToNat_lt_two_pow_succ x
  have hN2 : N + 2 ≤ 2 ^ (n + 2) := by
    have h1 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; ring
    have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega
  have hpc : p.c ≤ 2 ^ (Nat.log2 p.c + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hp_eval : p.eval (N + 1) ≤ 2 ^ (Nat.log2 p.c + 1 + p.k * (n + 2)) := by
    dsimp only [PolyBound.eval]
    have hpow : (N + 2) ^ p.k ≤ (2 ^ (n + 2)) ^ p.k := Nat.pow_le_pow_left hN2 p.k
    rw [← Nat.pow_mul, Nat.mul_comm (n + 2) p.k] at hpow
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hpc hpow
  have h4p : 4 * p.eval (N + 1) ≤ 2 ^ (Nat.log2 p.c + 3 + p.k * (n + 2)) := by
    have h1 : 4 * 2 ^ (Nat.log2 p.c + 1 + p.k * (n + 2)) =
        2 ^ (Nat.log2 p.c + 3 + p.k * (n + 2)) := by
      have : Nat.log2 p.c + 3 + p.k * (n + 2) = (Nat.log2 p.c + 1 + p.k * (n + 2)) + 2 := by omega
      rw [this, Nat.pow_add]; ring
    have := Nat.mul_le_mul_left 4 hp_eval
    omega
  have h50 : 50 * N + 140 ≤ 2 ^ (n + 9) := by
    have h29 : 2 ^ (n + 9) = 256 * 2 ^ (n + 1) := by
      have : n + 9 = (n + 1) + 8 := by omega
      rw [this, Nat.pow_add]; ring
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega
  set E := Nat.log2 p.c + 10 + p.k * (n + 2) + n
  have hA := h4p.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E by dsimp only [E]; omega))
  have hB := h50.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E by dsimp only [E]; omega))
  have hmid : 4 * p.eval (N + 1) + 50 * N + 140 ≤ 2 ^ (E + 1) := by
    have hsucc : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; ring
    omega
  have hprod := Nat.mul_le_mul hN2 hmid
  rw [← Nat.pow_add] at hprod
  refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
  dsimp only [E]
  have hpk : p.k * (n + 2) ≤ 2 * p.k * (n + 1) := by nlinarith
  have hpc_m : Nat.log2 p.c ≤ Nat.log2 p.c * (n + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

/-- `E = DTIME(2^{O(n)})` does NOT have `p`-measure zero (`μ_p(E) ≠ 0`, Lutz 1992 / 1997):
every polynomial-time martingale is diagonalized by a language in `E`. -/
theorem lutz97_e_not_p_measure_zero : ¬ HasPMeasureZero {L : Lang | InE emptyOracle L} := by
  rintro ⟨d, hd⟩
  obtain ⟨C, hC⟩ := diag_poly_in_exp d.bound
  have hinE : InE emptyOracle (diagLang d.toMartingale) := by
    refine ⟨diagProg d.prog, C, fun x => ?_⟩
    have hP : ∀ w : Word, w.length ≤ wordToNat x + 1 →
        runRat emptyOracle (d.bound.eval (wordToNat x + 1)) d.prog w = some (d.val w) := by
      intro w hw
      have hmono : d.bound.eval w.length ≤ d.bound.eval (wordToNat x + 1) :=
        Nat.mul_le_mul_left d.bound.c (Nat.pow_le_pow_left (by omega) d.bound.k)
      exact runRat_mono hmono (d.computes w)
    exact runBool_mono (hC x) (eval_diagProg x hP)
  exact not_succeeds_diagLang d.toMartingale (hd _ hinE)

/-- `E^{SAT} = DTIME^{SAT}(2^{O(n)})` does NOT have `Δ_2^P`-measure zero
(`μ_{Δ_2^P}(E^{SAT}) ≠ 0`, Lutz 1997): every `Δ_2^P`-computable martingale is explicitly
diagonalized inside `E^{SAT}`. -/
theorem lutz97_esat_not_delta2_measure_zero :
    ¬ HasDelta2PMeasureZero {L : Lang | InE satOracle L} := by
  rintro ⟨d, hd⟩
  obtain ⟨C, hC⟩ := diag_poly_in_exp d.bound
  have hinE : InE satOracle (diagLang d.toMartingale) := by
    refine ⟨diagProg d.prog, C, fun x => ?_⟩
    have hP : ∀ w : Word, w.length ≤ wordToNat x + 1 →
        runRat satOracle (d.bound.eval (wordToNat x + 1)) d.prog w = some (d.val w) := by
      intro w hw
      have hmono : d.bound.eval w.length ≤ d.bound.eval (wordToNat x + 1) :=
        Nat.mul_le_mul_left d.bound.c (Nat.pow_le_pow_left (by omega) d.bound.k)
      exact runRat_mono hmono (d.computes w)
    exact runBool_mono (hC x) (eval_diagProg x hP)
  exact not_succeeds_diagLang d.toMartingale (hd _ hinE)

/-- `EXP = DTIME(2^{n^{O(1)}})` does NOT have `p_2`-measure zero (`μ_{p_2}(EXP) ≠ 0`,
Lutz 1997): every quasipolynomial-time martingale is explicitly diagonalized inside `EXP`. -/
theorem lutz97_exp_not_p2_measure_zero :
    ¬ HasP2MeasureZero {L : Lang | InEXP emptyOracle L} := by
  rintro ⟨d, hd⟩
  let eB := d.bound
  let eOut : ExpBound := ⟨2 * eB.c * 3 ^ eB.k + 20, max eB.k 1⟩
  have hinEXP : InEXP emptyOracle (diagLang d.toMartingale) := by
    refine ⟨diagProg d.prog, eOut, fun x => ?_⟩
    set n := x.length
    set N := wordToNat x
    have hN_lt : N < 2 ^ (n + 1) := wordToNat_lt_two_pow_succ x
    have hN2 : N + 2 ≤ 2 ^ (n + 2) := by
      have h1 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; ring
      have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega
    have hlogN2 : Nat.log2 (N + 2) ≤ n + 2 :=
      (log2_le_of_le hN2).trans (by rw [Nat.log2_two_pow])
    have hP : ∀ w : Word, w.length ≤ N + 1 →
        runRat emptyOracle (eB.eval (n + 2)) d.prog w = some (d.val w) := by
      intro w hw
      have hlw : Nat.log2 (w.length + 1) ≤ n + 2 :=
        (log2_le_of_le (by omega)).trans hlogN2
      have hmono : eB.eval (Nat.log2 (w.length + 1)) ≤ eB.eval (n + 2) := by
        dsimp only [ExpBound.eval]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_left eB.c (Nat.pow_le_pow_left (by omega) eB.k))
      exact runRat_mono hmono (d.computes w)
    have hrun := eval_diagProg x hP
    have hbud : (N + 2) * (4 * eB.eval (n + 2) + 50 * N + 140) ≤ eOut.eval n := by
      have hn1_pos : 1 ≤ n + 1 := by omega
      have h3 : (n + 3) ^ eB.k ≤ 3 ^ eB.k * (n + 1) ^ max eB.k 1 := by
        have h1 : n + 3 ≤ 3 * (n + 1) := by omega
        have h2 : (n + 3) ^ eB.k ≤ (3 * (n + 1)) ^ eB.k := Nat.pow_le_pow_left h1 _
        rw [Nat.mul_pow] at h2
        exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1_pos (le_max_left _ _)))
      have heval_le : eB.eval (n + 2) ≤ 2 ^ (eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1) := by
        dsimp only [ExpBound.eval]
        refine Nat.pow_le_pow_right (by decide) ?_
        have h23 : n + 2 + 1 = n + 3 := by omega
        rw [h23]
        have hmul := Nat.mul_le_mul_left eB.c h3
        have hassoc : eB.c * (3 ^ eB.k * (n + 1) ^ max eB.k 1) =
            eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 := by ring
        omega
      have h4e : 4 * eB.eval (n + 2) ≤ 2 ^ (eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 + 2) := by
        have h1 := Nat.mul_le_mul_left 4 heval_le
        have h2 : 4 * 2 ^ (eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1) =
            2 ^ (eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 + 2) := by rw [Nat.pow_add]; ring
        omega
      have h50 : 50 * N + 140 ≤ 2 ^ (n + 9) := by
        have h29 : 2 ^ (n + 9) = 256 * 2 ^ (n + 1) := by
          have : n + 9 = (n + 1) + 8 := by omega
          rw [this, Nat.pow_add]; ring
        have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        omega
      set E := eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 + n + 10
      have hA := h4e.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E by dsimp only [E]; omega))
      have hB := h50.trans (Nat.pow_le_pow_right (by decide) (show _ ≤ E by dsimp only [E]; omega))
      have hmid : 4 * eB.eval (n + 2) + 50 * N + 140 ≤ 2 ^ (E + 1) := by
        have hsucc : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [Nat.pow_succ]; ring
        omega
      have hprod := Nat.mul_le_mul hN2 hmid
      rw [← Nat.pow_add] at hprod
      refine hprod.trans (Nat.pow_le_pow_right (by decide) ?_)
      dsimp only [E, eOut]
      have hlin : n + 1 ≤ (n + 1) ^ max eB.k 1 := Nat.le_self_pow (by omega) _
      have h1pow : 1 ≤ (n + 1) ^ max eB.k 1 := Nat.one_le_pow _ _ hn1_pos
      have h2m : eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 ≤
          2 * eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 := by
        have : eB.c * 3 ^ eB.k ≤ 2 * eB.c * 3 ^ eB.k := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
        exact Nat.mul_le_mul_right _ this
      have hrem : n + 2 + (n + 10 + 1) ≤ 20 * (n + 1) ^ max eB.k 1 := by nlinarith
      have hdist : (2 * eB.c * 3 ^ eB.k + 20) * (n + 1) ^ max eB.k 1 =
          2 * eB.c * 3 ^ eB.k * (n + 1) ^ max eB.k 1 + 20 * (n + 1) ^ max eB.k 1 := by ring
      omega
    exact runBool_mono hbud hrun
  exact not_succeeds_diagLang d.toMartingale (hd _ hinEXP)

/-! ## Section 2: `p`-Randomness & Non-Zero Measure Separation Consequences -/

/-- Every `p`-random language avoids `P`, `SPARSE`, `TALLY`, `P/log`, and every linear
advice class `P/linear(c)` (Lutz 1997, Section 3). -/
theorem lutz97_prandom_consequences {A : Lang} (hR : IsPRandom A) :
    ¬ InP emptyOracle A ∧ ¬ IsSparse A ∧ ¬ IsTally A ∧ ¬ InPLog A ∧
    ∀ c : ℕ, ¬ InPLinear c A := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; obtain ⟨d, hd⟩ := lutz97_p_has_p_measure_zero; exact hR d (hd A h)
  · intro h; obtain ⟨d, hd⟩ := lutz97_sparse_has_p_measure_zero; exact hR d (hd A h)
  · intro h; obtain ⟨d, hd⟩ := lutz97_tally_has_p_measure_zero; exact hR d (hd A h)
  · intro h; obtain ⟨d, hd⟩ := lutz97_plog_has_p_measure_zero; exact hR d (hd A h)
  · intro c h; obtain ⟨d, hd⟩ := lutz97_plinear_has_p_measure_zero c; exact hR d (hd A h)

/-- If `NP` does not have `p`-measure zero (`μ_p(NP) ≠ 0`), then `NP` contains languages
outside `P`, outside `SPARSE`, outside `TALLY`, outside `P/log`, and outside every
`P/linear(c)` (Lutz 1997). -/
theorem lutz97_p_measure_np_nonzero_consequences
    (hNP : ¬ HasPMeasureZero {L : Lang | InNP emptyOracle L}) :
    (∃ L : Lang, InNP emptyOracle L ∧ ¬ InP emptyOracle L) ∧
    (∃ L : Lang, InNP emptyOracle L ∧ ¬ IsSparse L) ∧
    (∃ L : Lang, InNP emptyOracle L ∧ ¬ IsTally L) ∧
    (∃ L : Lang, InNP emptyOracle L ∧ ¬ InPLog L) ∧
    (∀ c : ℕ, ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPLinear c L) := by
  have hsep : ∀ X : Set Lang, HasPMeasureZero X → ∃ L : Lang, InNP emptyOracle L ∧ L ∉ X := by
    intro X hX
    by_contra hall; push Not at hall
    exact hNP (hasPMeasureZero_mono (fun L hL => hall L hL) hX)
  exact ⟨hsep _ lutz97_p_has_p_measure_zero,
    hsep _ lutz97_sparse_has_p_measure_zero,
    hsep _ lutz97_tally_has_p_measure_zero,
    hsep _ lutz97_plog_has_p_measure_zero,
    fun c => hsep _ (lutz97_plinear_has_p_measure_zero c)⟩

/-- If `NP` does not have `p_2`-measure zero (`μ_{p_2}(NP) ≠ 0`), then `NP` is not
contained in any fixed polynomial advice slice `P/aB` (Lutz 1997). -/
theorem lutz97_p2_measure_np_nonzero_not_ppoly_bound
    (hNP : ¬ HasP2MeasureZero {L : Lang | InNP emptyOracle L}) (aB : PolyBound) :
    ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPPolyBound aB L := by
  by_contra hall; push Not at hall
  exact hNP (hasP2MeasureZero_mono (fun L hL => hall L hL)
    (lutz97_ppoly_bound_has_p2_measure_zero aB))

/-- If `NP` does not have `E`-measure zero (`μ_E(NP) ≠ 0`), then `NP ⊈ P/poly`. -/
theorem lutz97_e_measure_np_nonzero_not_ppoly
    (hNP : ¬ HasEMeasureZero {L : Lang | InNP emptyOracle L}) :
    ∃ L : Lang, InNP emptyOracle L ∧ ¬ InPPoly L := by
  by_contra hall; push Not at hall
  exact hNP (hasEMeasureZero_mono (fun L hL => hall L hL) lutz97_ppoly_has_e_measure_zero)

/-- `P/poly` has `p`-measure zero iff every subset of `P/poly` has `p`-measure zero. -/
theorem lutz97_ppoly_p_measure_zero_iff_no_nonnegligible_subset :
    HasPMeasureZero {L : Lang | InPPoly L} ↔
      ∀ X : Set Lang, X ⊆ {L : Lang | InPPoly L} → HasPMeasureZero X :=
  ⟨fun h _ hsub => hasPMeasureZero_mono hsub h, fun h => h _ (fun _ hx => hx)⟩

/-! ## Section 3: Four Sharpness Contrasts -/

private noncomputable def diagNPTally : Lang := by
  classical
  exact fun w =>
    if w = List.replicate w.length true then
      let n := w.length
      let e := (Nat.unpair n).1
      let tp := Nat.unpair (Nat.unpair (Nat.unpair n).2).1
      let wp := Nat.unpair (Nat.unpair (Nat.unpair n).2).2
      let tB : PolyBound := ⟨tp.1, tp.2⟩
      let wB : PolyBound := ⟨wp.1, wp.2⟩
      !decide (∃ y : Word, y.length ≤ wB.eval n ∧
        runBool emptyOracle (tB.eval (pairWord w y).length) (decodeProg e) (pairWord w y) =
          some true)
    else false

/-- Sharpness Contrast 1 (`L_k ⊊ EL_k`, Balcázar–Book–Schöning / Lutz 1997): there exists
a tally language in `EL_2 ∩ P/poly ∩ EL_3` that does not belong to `NP`, and hence lies
outside every level `L_k` of the low hierarchy. -/
theorem lutz97_non_np_tally_in_el2_not_in_low :
    ∃ T : Lang, IsTally T ∧ InEL 2 T ∧ InPPoly T ∧ InEL 3 T ∧
      ¬ InNP emptyOracle T ∧ ∀ k : ℕ, ¬ InLowHier k T := by
  have htally : IsTally diagNPTally := by
    intro w hw
    classical
    unfold diagNPTally at hw
    by_cases h : w = List.replicate w.length true
    · exact h
    · simp only [h, ↓reduceIte] at hw; cases hw
  have hel2 : InEL 2 diagNPTally := lutz97_tally_subset_el2 htally
  have hsp : IsSparse diagNPTally := tally_isSparse htally
  have hpp : InPPoly diagNPTally := lutz97_sparse_subset_ppoly hsp
  have hel3 : InEL 3 diagNPTally := lutz97_ppoly_subset_el3 hpp
  have hnotNP : ¬ InNP emptyOracle diagNPTally := by
    rintro ⟨V, tB, wB, _, hV⟩
    let n : ℕ := Nat.pair (encodeProg V) (Nat.pair (Nat.pair tB.c tB.k) (Nat.pair wB.c wB.k))
    let x : Word := List.replicate n true
    have hxlen : x.length = n := List.length_replicate
    have hxrep : x = List.replicate x.length true := by rw [hxlen]
    have hspec := hV x
    rw [hxlen] at hspec
    classical
    have hdiag : diagNPTally x =
        !decide (∃ y : Word, y.length ≤ wB.eval n ∧
          runBool emptyOracle (tB.eval (pairWord x y).length) V (pairWord x y) = some true) := by
      unfold diagNPTally
      have hcond : (x = List.replicate x.length true) ↔ True := iff_true_intro hxrep
      simp only [hcond, ↓reduceIte]
      rw [hxlen]
      dsimp only [n]
      simp only [Nat.unpair_pair, decodeProg_encodeProg]
    cases hval : diagNPTally x with
    | true =>
      rw [hval] at hspec hdiag
      have hex := hspec.mp rfl
      rw [decide_eq_true hex] at hdiag; cases hdiag
    | false =>
      rw [hval] at hspec hdiag
      have hnex : ¬ ∃ y : Word, y.length ≤ wB.eval n ∧
          runBool emptyOracle (tB.eval (pairWord x y).length) V (pairWord x y) = some true :=
        fun h => Bool.false_ne_true (hspec.mpr h)
      rw [decide_eq_false hnex] at hdiag; cases hdiag
  exact ⟨diagNPTally, htally, hel2, hpp, hel3, hnotNP, fun k hk => hnotNP hk.1⟩

/-- Sharpness Contrast 2 (`μ_p` vs `μ_{Δ_2^P}`): every `p`-measure-zero class has
`Δ_2^P`-measure zero, `Δ_2^P` itself has `Δ_2^P`-measure zero, `E^{SAT}` escapes
`Δ_2^P`-measure zero, and whenever `μ_p(Δ_2^P) ≠ 0`, `Δ_2^P` strictly separates
`HasDelta2PMeasureZero` from `HasPMeasureZero`. -/
theorem lutz97_p_measure_strictly_inside_delta2_under_sep :
    (∀ X : Set Lang, HasPMeasureZero X → HasDelta2PMeasureZero X) ∧
    HasDelta2PMeasureZero {L : Lang | InDelta2P emptyOracle L} ∧
    ¬ HasDelta2PMeasureZero {L : Lang | InE satOracle L} ∧
    (¬ HasPMeasureZero {L : Lang | InDelta2P emptyOracle L} →
      ∃ X : Set Lang, HasDelta2PMeasureZero X ∧ ¬ HasPMeasureZero X) :=
  ⟨fun _ h => hasPMeasureZero_imp_hasDelta2PMeasureZero h,
    lutz97_delta2p_has_delta2p_measure_zero,
    lutz97_esat_not_delta2_measure_zero,
    fun h => ⟨{L : Lang | InDelta2P emptyOracle L}, lutz97_delta2p_has_delta2p_measure_zero, h⟩⟩

/-- Sharpness Contrast 3: any `p`-random language resists the explicit polynomial-time
sparse-defeating martingale `sparsePTimeMartingale`, is non-sparse, and lies outside
`P/log`. -/
theorem lutz97_dense_random_resists_sparse_martingale {A : Lang} (hR : IsPRandom A) :
    ¬ sparsePTimeMartingale.toMartingale.Succeeds A ∧ ¬ IsSparse A ∧ ¬ InPLog A :=
  ⟨hR sparsePTimeMartingale, (lutz97_prandom_consequences hR).2.1,
    (lutz97_prandom_consequences hR).2.2.2.1⟩

/-! ### Sharpness Contrast 4: Allender–Hemachandra (1992) `SPARSE ⊈ EL_2` -/

private noncomputable def emptyLenLang (S : Lang) : Lang := by
  classical
  exact fun x => !decide (∃ u : Word, u.length = x.length ∧ S u = true)

private def ahCheckProg : LutzProg :=
  -- Input `z = pairWord x u`: returns `!(decide (|u| = |fstWord x|) && query u)`.
  let xW : LutzProg := .comp (.prim .fstWordOp) (.prim .fstWordOp)
  let uW : LutzProg := .prim .sndWordOp
  let lenEq : LutzProg := .comp (.mkPair (.comp uW (.prim .wordLen)) (.comp xW (.prim .wordLen)))
    (.prim .natEq)
  let qU : LutzProg := .comp uW .query
  .comp (.comp (.mkPair lenEq qU) (.prim .boolAnd)) (.prim .boolNot)

private theorem emptyLenLang_inSigmaP2 (S : Lang) : InSigmaP S 2 (emptyLenLang S) := by
  let B1 : Lang := fun z => emptyLenLang S (fstWord z)
  refine ⟨B1, ⟨0, 0⟩, ?_, fun x => ?_⟩
  · -- Show `InSigmaP S 1 (fun z => !B1 z)`:
    let B2 : Lang := fun q =>
      decide ((sndWord q).length = (fstWord (fstWord q)).length) && S (sndWord q)
    refine ⟨B2, ⟨1, 1⟩, ?_, fun z => ?_⟩
    · -- Show `InP S (fun q => !B2 q)` using `ahCheckProg`:
      refine ⟨ahCheckProg, ⟨40, 1⟩, fun q => ?_⟩
      let O := totalOracle S
      have h1 := evalProg_prim_spec O .fstWordOp (.word q)
      have h2 := evalProg_prim_spec O .sndWordOp (.word q)
      simp only [evalPrim] at h1 h2
      obtain ⟨r3, h3⟩ := evalProg_unPrim_spec (op := .fstWordOp) h1
      simp only [evalPrim] at h3
      obtain ⟨r4, h4⟩ := evalProg_unPrim_spec (op := .wordLen) h2
      obtain ⟨r5, h5⟩ := evalProg_unPrim_spec (op := .wordLen) h3
      simp only [evalPrim] at h4 h5
      obtain ⟨r6, h6⟩ := evalProg_binPrim_spec (op := .natEq) h4 h5
      simp only [evalPrim] at h6
      have hq := evalProg_query_spec S (sndWord q)
      obtain ⟨r7, h7⟩ := evalProg_comp_spec h2 hq
      obtain ⟨r8, h8⟩ := evalProg_binPrim_spec (op := .boolAnd) h6 h7
      simp only [evalPrim] at h8
      obtain ⟨r9, h9⟩ := evalProg_unPrim_spec (op := .boolNot) h8
      simp only [evalPrim] at h9
      have hfst_le : (fstWord q).length ≤ q.length := fstWord_length_le q
      have hsnd_le : (sndWord q).length ≤ q.length := sndWord_length_le q
      have hff_le : (fstWord (fstWord q)).length ≤ q.length :=
        (fstWord_length_le (fstWord q)).trans hfst_le
      have hlog1 : Nat.log2 (sndWord q).length ≤ q.length :=
        (Nat.log2_le_self _).trans hsnd_le
      have hlog2 : Nat.log2 (fstWord (fstWord q)).length ≤ q.length :=
        (Nat.log2_le_self _).trans hff_le
      have hfin := evalProg_mono (g₂ := (⟨40, 1⟩ : PolyBound).eval q.length) (by
        simp only [PolyBound.eval, pow_one, valSize]; omega) h9
      unfold runBool runVal ahCheckProg; dsimp only [B2]
      change (match match evalProg O _ _ (.word q) with
        | some (.done out, _) => some out | _ => none with
        | some (.bool b) => some b | _ => none) = _
      rw [hfin]
    · classical
      dsimp only [B1, B2, emptyLenLang]
      rw [Bool.not_not]
      constructor
      · intro h
        rw [decide_eq_true_iff] at h
        obtain ⟨u, hulen, huS⟩ := h
        have hfst_le : (fstWord z).length ≤ z.length := fstWord_length_le z
        refine ⟨u, ?_, ?_⟩
        · simp only [PolyBound.eval, pow_one]; omega
        · simp only [fstWord_pairWord, sndWord_pairWord, hulen, decide_true, huS, Bool.and_true]
      · rintro ⟨u, _, hu⟩
        simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_iff] at hu
        rw [decide_eq_true_iff]
        exact ⟨u, hu.1, hu.2⟩
  · constructor
    · intro hx; exact ⟨[], by simp [PolyBound.eval], by simp [B1, hx]⟩
    · rintro ⟨w, _, hw⟩; simpa [B1] using hw

private def ahStageProg (s : ℕ) : LutzProg :=
  decodeProg (Nat.unpair s).1

private def ahStageTB (s : ℕ) : PolyBound :=
  let p := Nat.unpair (Nat.unpair (Nat.unpair s).2).1
  ⟨p.1, p.2⟩

private def ahStageWB (s : ℕ) : PolyBound :=
  let p := Nat.unpair (Nat.unpair (Nat.unpair s).2).2
  ⟨p.1, p.2⟩

private def ahStageMaxBud (s n : ℕ) : ℕ :=
  (ahStageTB s).eval (2 * n + (ahStageWB s).eval n + 1)

private def ahStageMaxQ (s n : ℕ) : ℕ :=
  (2 * n + (ahStageWB s).eval n + 2) + ahStageMaxBud s n

private lemma ahStageMaxBud_lt_two_pow (s : ℕ) :
    ∃ m₀ : ℕ, ∀ n ≥ m₀, ahStageMaxBud s n < 2 ^ n := by
  let tB := ahStageTB s
  let wB := ahStageWB s
  let C : ℕ := (wB.c + 3) ^ tB.k * tB.c + 1
  let K : ℕ := tB.k * max wB.k 1
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow ⟨C, K⟩
  refine ⟨max m₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n + 1 := by omega
  have h1 : 2 * n + wB.eval n + 2 ≤ (wB.c + 3) * (n + 1) ^ max wB.k 1 := by
    dsimp only [PolyBound.eval]
    have hpow1 : (n + 1) ^ wB.k ≤ (n + 1) ^ max wB.k 1 :=
      Nat.pow_le_pow_right hn1 (le_max_left _ _)
    have hpow2 : n + 1 ≤ (n + 1) ^ max wB.k 1 := Nat.le_self_pow (by omega) _
    have ha : wB.c * (n + 1) ^ wB.k ≤ wB.c * (n + 1) ^ max wB.k 1 :=
      Nat.mul_le_mul_left _ hpow1
    nlinarith
  have h2 : (2 * n + wB.eval n + 2) ^ tB.k ≤
      (wB.c + 3) ^ tB.k * (n + 1) ^ K := by
    have ha := Nat.pow_le_pow_left h1 tB.k
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (max wB.k 1) tB.k] at ha
    exact ha
  have h3 : ahStageMaxBud s n ≤ (wB.c + 3) ^ tB.k * tB.c * (n + 1) ^ K := by
    change tB.c * (2 * n + wB.eval n + 1 + 1) ^ tB.k ≤ _
    have h11 : 2 * n + wB.eval n + 1 + 1 = 2 * n + wB.eval n + 2 := by omega
    rw [h11]
    have hmul := Nat.mul_le_mul_left tB.c h2
    have hcomm : tB.c * ((wB.c + 3) ^ tB.k * (n + 1) ^ K) =
        (wB.c + 3) ^ tB.k * tB.c * (n + 1) ^ K := by ring
    omega
  have h4 := hm₀ n (le_trans (le_max_left _ _) hn)
  have h5 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) hn1
  dsimp only [PolyBound.eval, C] at h4
  nlinarith

private noncomputable def ahStageMinLen (s : ℕ) : ℕ :=
  Classical.choose (ahStageMaxBud_lt_two_pow s)

private lemma ahStageMaxBud_lt_two_pow_of_ge (s n : ℕ) (hn : ahStageMinLen s ≤ n) :
    ahStageMaxBud s n < 2 ^ n :=
  Classical.choose_spec (ahStageMaxBud_lt_two_pow s) n hn

private noncomputable def ahLenAt : ℕ → ℕ
  | 0 => max 2 (ahStageMinLen 0)
  | s + 1 => max (max (ahLenAt s + 1) (ahStageMinLen (s + 1))) (ahStageMaxQ s (ahLenAt s) + 2)

private lemma ahLenAt_ge_min (s : ℕ) : ahStageMinLen s ≤ ahLenAt s := by
  cases s with
  | zero => exact le_max_right _ _
  | succ r => exact le_trans (le_max_right _ _) (le_max_left _ _)

private lemma ahLenAt_strictMono : StrictMono ahLenAt := by
  apply strictMono_nat_of_lt_succ
  intro s
  have h1 : ahLenAt s + 1 ≤ ahLenAt (s + 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  omega

private lemma ahLenAt_gt_maxQ (s : ℕ) : ahStageMaxQ s (ahLenAt s) + 1 < ahLenAt (s + 1) := by
  have h1 : ahStageMaxQ s (ahLenAt s) + 2 ≤ ahLenAt (s + 1) := le_max_right _ _
  omega

private lemma nodup_len_le_of_sub {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (by intro heq; subst heq; exact hnd.1 hx)).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l2.erase a) hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]; omega

private lemma exists_word_not_in_queries (n : ℕ) (qs : List Word) (hqs : qs.length < 2 ^ n) :
    ∃ u : Word, u.length = n ∧ (false :: u) ∉ qs := by
  by_contra hall; push Not at hall
  have hsub : ∀ v ∈ (wordsOfLen n).map (List.cons false), v ∈ qs := by
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hall u ((mem_wordsOfLen_iff n u).mp hu)
  have hnd : ((wordsOfLen n).map (List.cons false)).Nodup :=
    (wordsOfLen_nodup n).map (fun _ _ h => (List.cons.inj h).2)
  have hle : ((wordsOfLen n).map (List.cons false)).length ≤ qs.length :=
    nodup_len_le_of_sub _ _ hnd hsub
  simp only [List.length_map, wordsOfLen_length] at hle
  omega

private def ahStageHitsAt (s : ℕ) (prev : List Word) : Prop :=
  let Sprev : Lang := fun w => decide (w ∈ prev)
  let n := ahLenAt s
  let x := List.replicate n false
  ∃ y : Word, y.length ≤ (ahStageWB s).eval n ∧
    runBool (joinOracle Sprev satOracle) ((ahStageTB s).eval (pairWord x y).length)
      (ahStageProg s) (pairWord x y) = some false

private lemma ahStagePickWord_hqs (s : ℕ) (prev : List Word) (h : ahStageHitsAt s prev) :
    (queriesProg (totalOracle (joinOracle (fun w => decide (w ∈ prev)) satOracle))
      ((ahStageTB s).eval (pairWord (List.replicate (ahLenAt s) false) (Classical.choose h)).length)
      (ahStageProg s)
      (.word (pairWord (List.replicate (ahLenAt s) false) (Classical.choose h)))).length <
    2 ^ ahLenAt s := by
  have hy := Classical.choose_spec h
  have hq1 := queriesProg_length_le
    (totalOracle (joinOracle (fun w => decide (w ∈ prev)) satOracle))
    ((ahStageTB s).eval (pairWord (List.replicate (ahLenAt s) false) (Classical.choose h)).length)
    (ahStageProg s)
    (.word (pairWord (List.replicate (ahLenAt s) false) (Classical.choose h)))
  have hlen : (pairWord (List.replicate (ahLenAt s) false) (Classical.choose h)).length ≤
      2 * ahLenAt s + (ahStageWB s).eval (ahLenAt s) + 1 := by
    have hy1 := hy.1
    rw [pairWord_length, List.length_replicate]
    exact Nat.add_le_add_right (Nat.add_le_add_left hy1 _) 1
  have hmono : (ahStageTB s).eval
      (pairWord (List.replicate (ahLenAt s) false) (Classical.choose h)).length ≤
      ahStageMaxBud s (ahLenAt s) :=
    Nat.mul_le_mul_left (ahStageTB s).c (Nat.pow_le_pow_left (by omega) (ahStageTB s).k)
  exact lt_of_le_of_lt (hq1.trans hmono)
    (ahStageMaxBud_lt_two_pow_of_ge s (ahLenAt s) (ahLenAt_ge_min s))

private noncomputable def ahStagePickWord (s : ℕ) (prev : List Word)
    (h : ahStageHitsAt s prev) : Word :=
  Classical.choose (exists_word_not_in_queries (ahLenAt s) _ (ahStagePickWord_hqs s prev h))

private lemma ahStagePickWord_spec (s : ℕ) (prev : List Word) (h : ahStageHitsAt s prev) :
    let Sprev : Lang := fun w => decide (w ∈ prev)
    let n := ahLenAt s
    let x := List.replicate n false
    let y := Classical.choose h
    (ahStagePickWord s prev h).length = n ∧
    (false :: ahStagePickWord s prev h) ∉ queriesProg (totalOracle (joinOracle Sprev satOracle))
      ((ahStageTB s).eval (pairWord x y).length) (ahStageProg s) (.word (pairWord x y)) :=
  Classical.choose_spec (exists_word_not_in_queries (ahLenAt s) _ (ahStagePickWord_hqs s prev h))

private noncomputable def ahStageState : ℕ → List Word
  | 0 => []
  | s + 1 =>
    let prev := ahStageState s
    @dite _ (ahStageHitsAt s prev) (Classical.propDecidable _)
      (fun h => ahStagePickWord s prev h :: prev)
      (fun _ => prev)

private lemma ahStageState_succ_eq (s : ℕ) :
    ahStageState (s + 1) =
      @dite _ (ahStageHitsAt s (ahStageState s)) (Classical.propDecidable _)
        (fun h => ahStagePickWord s (ahStageState s) h :: ahStageState s)
        (fun _ => ahStageState s) := rfl

private lemma ahStageState_len_lt (s : ℕ) :
    ∀ u ∈ ahStageState s, u.length < ahLenAt s := by
  induction s with
  | zero => intro u hu; cases hu
  | succ r ih =>
    intro u hu
    have hlt := ahLenAt_strictMono (show r < r + 1 by omega)
    rw [ahStageState_succ_eq] at hu
    by_cases h : ahStageHitsAt r (ahStageState r)
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · have hlen := (ahStagePickWord_spec r (ahStageState r) h).1
        omega
      · exact lt_trans (ih u hu') hlt
    · rw [dite_eq_right_of_eq_false (eq_false h)] at hu
      exact lt_trans (ih u hu) hlt

private lemma ahStageState_sub_succ (s : ℕ) {u : Word} (hu : u ∈ ahStageState s) :
    u ∈ ahStageState (s + 1) := by
  rw [ahStageState_succ_eq]
  by_cases h : ahStageHitsAt s (ahStageState s)
  · rw [dite_eq_left_of_eq_true (eq_true h)]; exact List.mem_cons_of_mem _ hu
  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact hu

private lemma ahStageState_mono {s t : ℕ} (hst : s ≤ t) {u : Word} (hu : u ∈ ahStageState s) :
    u ∈ ahStageState t := by
  induction hst with
  | refl => exact hu
  | step _ ih => exact ahStageState_sub_succ _ ih

private lemma ahStageState_mem_of_lt_len {s t : ℕ} (hst : s ≤ t) {u : Word}
    (hulen : u.length < ahLenAt s) (hu : u ∈ ahStageState t) : u ∈ ahStageState s := by
  induction hst with
  | refl => exact hu
  | @step m hsm ih =>
    apply ih
    rw [ahStageState_succ_eq] at hu
    by_cases h : ahStageHitsAt m (ahStageState m)
    · rw [dite_eq_left_of_eq_true (eq_true h)] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · have hlen := (ahStagePickWord_spec m (ahStageState m) h).1
        have hmono : ahLenAt s ≤ ahLenAt m := ahLenAt_strictMono.monotone hsm
        omega
      · exact hu'
    · rw [dite_eq_right_of_eq_false (eq_false h)] at hu; exact hu

private noncomputable def ahSparseOracle : Lang := by
  classical
  exact fun u => decide (∃ s : ℕ, u ∈ ahStageState s)

private lemma ahSparseOracle_iff_stage (s : ℕ) {u : Word} (hulen : u.length < ahLenAt s) :
    ahSparseOracle u = decide (u ∈ ahStageState s) := by
  classical
  unfold ahSparseOracle
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨t, ht⟩
    by_cases hle : s ≤ t
    · exact ahStageState_mem_of_lt_len hle hulen ht
    · exact ahStageState_mono (by omega) ht
  · intro h; exact ⟨s, h⟩

private lemma ahSparseOracle_at_most_one (n : ℕ) :
    ∀ u v : Word, u.length = n → v.length = n →
      ahSparseOracle u = true → ahSparseOracle v = true → u = v := by
  intro u v hu hv hSu hSv
  classical
  unfold ahSparseOracle at hSu hSv
  rw [decide_eq_true_iff] at hSu hSv
  obtain ⟨s, hs⟩ := hSu
  obtain ⟨t, ht⟩ := hSv
  let m := max s t
  have hum : u ∈ ahStageState m := ahStageState_mono (le_max_left _ _) hs
  have hvm : v ∈ ahStageState m := ahStageState_mono (le_max_right _ _) ht
  have hgen : ∀ k : ℕ, ∀ a b : Word, a.length = b.length →
      a ∈ ahStageState k → b ∈ ahStageState k → a = b := by
    intro k; induction k with
    | zero => intro a _ _ ha _; cases ha
    | succ r ih =>
      intro a b hab ha hb
      rw [ahStageState_succ_eq] at ha hb
      by_cases h : ahStageHitsAt r (ahStageState r)
      · rw [dite_eq_left_of_eq_true (eq_true h)] at ha hb
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · have h1 := (ahStagePickWord_spec r (ahStageState r) h).1
          have h2 := ahStageState_len_lt r b hb'
          omega
        · have h1 := (ahStagePickWord_spec r (ahStageState r) h).1
          have h2 := ahStageState_len_lt r a ha'
          omega
        · exact ih a b hab ha' hb'
      · rw [dite_eq_right_of_eq_false (eq_false h)] at ha hb
        exact ih a b hab ha hb
  exact hgen m u v (by omega) hum hvm

private def ahStageHits (s : ℕ) : Prop :=
  ahStageHitsAt s (ahStageState s)

private lemma ahStageState_succ_neg (s : ℕ) (h : ¬ ahStageHits s) :
    ahStageState (s + 1) = ahStageState s := by
  rw [ahStageState_succ_eq]
  exact dite_eq_right_of_eq_false (eq_false h)

private lemma ahStageState_succ_pos (s : ℕ) (h : ahStageHits s) :
    ∃ (y u : Word),
      y.length ≤ (ahStageWB s).eval (ahLenAt s) ∧
      runBool (joinOracle (fun w => decide (w ∈ ahStageState s)) satOracle)
        ((ahStageTB s).eval (pairWord (List.replicate (ahLenAt s) false) y).length)
        (ahStageProg s) (pairWord (List.replicate (ahLenAt s) false) y) = some false ∧
      u.length = ahLenAt s ∧
      (false :: u) ∉ queriesProg
        (totalOracle (joinOracle (fun w => decide (w ∈ ahStageState s)) satOracle))
        ((ahStageTB s).eval (pairWord (List.replicate (ahLenAt s) false) y).length)
        (ahStageProg s) (.word (pairWord (List.replicate (ahLenAt s) false) y)) ∧
      ahStageState (s + 1) = u :: ahStageState s := by
  have hy := Classical.choose_spec h
  have hu := ahStagePickWord_spec s (ahStageState s) h
  refine ⟨Classical.choose h, ahStagePickWord s (ahStageState s) h, hy.1, hy.2, hu.1, hu.2, ?_⟩
  rw [ahStageState_succ_eq]
  exact dite_eq_left_of_eq_true (eq_true h)

/-- Sharpness Contrast 4 (Allender–Hemachandra 1992): `SPARSE` is NOT a subset of `EL_2`.
There exists a sparse oracle `S` (with at most one string per length) that lies in `EL_3`
yet does NOT lie in `EL_2` (`Σ_2^{P, S} ⊈ Σ_1^{P, S ⊕ SAT}`), establishing why
`lutz97_sparse_subset_el3`, `lutz97_census_sparse_subset_el2`, and
`lutz97_sparse_inter_inNP_subset_L2` are sharp. -/
theorem lutz97_sparse_not_subset_el2 :
    ∃ S : Lang, IsSparse S ∧ InEL 3 S ∧ ¬ InEL 2 S := by
  have hsparse : IsSparse ahSparseOracle := by
    refine ⟨⟨1, 0⟩, fun n => ?_⟩
    simp only [PolyBound.eval, pow_zero, mul_one]
    have hnd : ((wordsOfLen n).filter ahSparseOracle).Nodup :=
      (wordsOfLen_nodup n).filter _
    cases hlist : (wordsOfLen n).filter ahSparseOracle with
    | nil => simp
    | cons a l =>
      cases l with
      | nil => simp
      | cons b rest =>
        exfalso
        rw [hlist] at hnd
        have hne : a ≠ b := fun heq => by
          subst heq; exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
        have ha : a ∈ (wordsOfLen n).filter ahSparseOracle := by rw [hlist]; simp
        have hb : b ∈ (wordsOfLen n).filter ahSparseOracle := by rw [hlist]; simp
        rw [List.mem_filter] at ha hb
        exact hne (ahSparseOracle_at_most_one n a b
          ((mem_wordsOfLen_iff n a).mp ha.1) ((mem_wordsOfLen_iff n b).mp hb.1) ha.2 hb.2)
  have hel3 : InEL 3 ahSparseOracle := lutz97_sparse_subset_el3 hsparse
  have hnotel2 : ¬ InEL 2 ahSparseOracle := by
    intro hel2
    have hsig1 : InSigmaP (joinOracle ahSparseOracle satOracle) 1 (emptyLenLang ahSparseOracle) :=
      hel2 (emptyLenLang ahSparseOracle) (emptyLenLang_inSigmaP2 ahSparseOracle)
    obtain ⟨B, wB, ⟨V, tB, hV⟩, hBiff⟩ := hsig1
    let s := Nat.pair (encodeProg V) (Nat.pair (Nat.pair tB.c tB.k) (Nat.pair wB.c wB.k))
    have hsV : ahStageProg s = V := by
      simp [ahStageProg, s, Nat.unpair_pair, decodeProg_encodeProg]
    have hsTB : ahStageTB s = tB := by
      cases tB; simp [ahStageTB, s, Nat.unpair_pair]
    have hsWB : ahStageWB s = wB := by
      cases wB; simp [ahStageWB, s, Nat.unpair_pair]
    set n := ahLenAt s
    set x := List.replicate n false
    have hxlen : x.length = n := List.length_replicate
    let Sprev : Lang := fun w => decide (w ∈ ahStageState s)
    by_cases hcase : ahStageHits s
    · obtain ⟨y, u, hy_len, hy_run, hu_len, hu_notq, hst_eq⟩ := ahStageState_succ_pos s hcase
      have hu_S : ahSparseOracle u = true := by
        classical
        unfold ahSparseOracle; rw [decide_eq_true_iff]
        exact ⟨s + 1, by rw [hst_eq]; exact List.mem_cons_self⟩
      have hcongr : ∀ q ∈ queriesProg (totalOracle (joinOracle Sprev satOracle))
          ((ahStageTB s).eval (pairWord x y).length) (ahStageProg s) (.word (pairWord x y)),
          totalOracle (joinOracle Sprev satOracle) q =
          totalOracle (joinOracle ahSparseOracle satOracle) q := by
        intro q hq
        have hqlen := queriesProg_mem_length_lt (totalOracle (joinOracle Sprev satOracle))
          ((ahStageTB s).eval (pairWord x y).length) (ahStageProg s) (.word (pairWord x y)) hq
        have hq_lt : q.length < ahLenAt (s + 1) := by
          have hn_eq : ahLenAt s = n := rfl
          have hy_len' : y.length ≤ (ahStageWB s).eval n := by rw [← hn_eq]; exact hy_len
          have hlen : (pairWord x y).length ≤ 2 * n + (ahStageWB s).eval n + 1 := by
            simp only [pairWord_length, hxlen]; omega
          have hmono : (ahStageTB s).eval (pairWord x y).length ≤ ahStageMaxBud s n :=
            Nat.mul_le_mul_left (ahStageTB s).c (Nat.pow_le_pow_left (by omega) (ahStageTB s).k)
          have hgt := ahLenAt_gt_maxQ s
          rw [hn_eq] at hgt
          simp only [valSize] at hqlen
          dsimp only [ahStageMaxQ] at hgt
          omega
        cases q with
        | nil => rfl
        | cons b q' =>
          cases b with
          | true => rfl
          | false =>
            have hq'_lt : q'.length < ahLenAt (s + 1) := by simp at hq_lt; omega
            have hne : q' ≠ u := fun heq => hu_notq (heq ▸ hq)
            have hS_eq : ahSparseOracle q' = Sprev q' := by
              rw [ahSparseOracle_iff_stage (s + 1) hq'_lt, hst_eq]
              dsimp only [Sprev]
              apply decide_eq_decide.mpr
              simp only [List.mem_cons, hne, false_or]
            simp [totalOracle, joinOracle, hS_eq]
      have hev_eq := (evalProg_congr hcongr).1
      have hrun_S : runBool (joinOracle ahSparseOracle satOracle) (tB.eval (pairWord x y).length)
          V (pairWord x y) = some false := by
        rw [hsV, hsTB] at hy_run hev_eq
        unfold runBool runVal at hy_run ⊢
        rw [← hev_eq]; exact hy_run
      have hBtrue : B (pairWord x y) = true := by
        have hVy := hV (pairWord x y)
        rw [hrun_S] at hVy
        cases hBy : B (pairWord x y) <;> simp [hBy] at hVy ⊢
      have hLtrue : emptyLenLang ahSparseOracle x = true :=
        (hBiff x).mpr ⟨y, by rw [hxlen]; simpa [hsWB] using hy_len, hBtrue⟩
      classical
      unfold emptyLenLang at hLtrue
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at hLtrue
      exact hLtrue ⟨u, by rw [hxlen]; exact hu_len, hu_S⟩
    · have hst_eq : ahStageState (s + 1) = ahStageState s := ahStageState_succ_neg s hcase
      have hLtrue : emptyLenLang ahSparseOracle x = true := by
        classical
        unfold emptyLenLang
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        rintro ⟨u, hulen, huS⟩
        have hlt1 : u.length < ahLenAt (s + 1) := by
          have := ahLenAt_strictMono (show s < s + 1 by omega); omega
        rw [ahSparseOracle_iff_stage (s + 1) hlt1, hst_eq, decide_eq_true_iff] at huS
        have hlt0 := ahStageState_len_lt s u huS
        omega
      obtain ⟨y, hy_len, hyB⟩ := (hBiff x).mp hLtrue
      rw [hxlen] at hy_len
      have hcongr : ∀ q ∈ queriesProg (totalOracle (joinOracle Sprev satOracle))
          (tB.eval (pairWord x y).length) V (.word (pairWord x y)),
          totalOracle (joinOracle Sprev satOracle) q =
          totalOracle (joinOracle ahSparseOracle satOracle) q := by
        intro q hq
        have hqlen := queriesProg_mem_length_lt (totalOracle (joinOracle Sprev satOracle))
          (tB.eval (pairWord x y).length) V (.word (pairWord x y)) hq
        have hq_lt : q.length < ahLenAt (s + 1) := by
          have hlen : (pairWord x y).length ≤ 2 * n + (ahStageWB s).eval n + 1 := by
            simp only [pairWord_length, hxlen, hsWB]; omega
          have hmono : tB.eval (pairWord x y).length ≤ ahStageMaxBud s n := by
            rw [← hsTB]
            exact Nat.mul_le_mul_left (ahStageTB s).c (Nat.pow_le_pow_left (by omega) (ahStageTB s).k)
          have hgt := ahLenAt_gt_maxQ s
          have hn_eq : ahLenAt s = n := rfl
          rw [hn_eq] at hgt
          simp only [valSize] at hqlen
          dsimp only [ahStageMaxQ] at hgt
          omega
        cases q with
        | nil => rfl
        | cons b q' =>
          cases b with
          | true => rfl
          | false =>
            have hq'_lt : q'.length < ahLenAt (s + 1) := by simp at hq_lt; omega
            have hS_eq : ahSparseOracle q' = Sprev q' := by
              rw [ahSparseOracle_iff_stage (s + 1) hq'_lt, hst_eq]
            simp [totalOracle, joinOracle, hS_eq]
      have hev_eq := (evalProg_congr hcongr).1
      have hrun_prev : runBool (joinOracle Sprev satOracle) (tB.eval (pairWord x y).length)
          V (pairWord x y) = some false := by
        have hVy := hV (pairWord x y)
        dsimp only at hVy
        rw [hyB] at hVy
        unfold runBool runVal at hVy ⊢
        rw [hev_eq]; exact hVy
      refine hcase ⟨y, ?_, ?_⟩
      · simpa [hsWB] using hy_len
      · dsimp only [Sprev, x, n] at hrun_prev
        simpa [hsV, hsTB] using hrun_prev
  exact ⟨ahSparseOracle, hsparse, hel3, hnotel2⟩

/-! ## Section 4: Four Executable `decide` Witnesses -/

/-- Witness 1 (`decide`): a 3-step `Δ_2^P`-style oracle-informed martingale betting on
a concrete 3-bit `SAT` answer sequence `[true, false, true]` doubles capital to `2^3 = 8`,
while an oblivious `P`-style constant bettor remains stuck at `1`. -/
theorem lutz97_witness1_delta2_sat_martingale_decide :
    let satBits : List Bool := [true, false, true]
    let delta2Bet : Word → ℕ := fun w =>
      (List.range w.length).foldl (fun acc i =>
        if w.getD i false = satBits.getD i false then 2 * acc else 0) 1
    let obliviousBet : Word → ℕ := fun _ => 1
    delta2Bet [] = 1 ∧
    (∀ w ∈ wordsOfLen 0 ++ wordsOfLen 1 ++ wordsOfLen 2,
      delta2Bet (w ++ [false]) + delta2Bet (w ++ [true]) = 2 * delta2Bet w) ∧
    delta2Bet satBits = 8 ∧
    obliviousBet satBits = 1 := by
  decide

/-- Witness 2 (`decide`): exact positive/negative witness substitution for an `NP ∩ co-NP`
language (parity on 3-bit strings) preserves oracle answers on all `8 = 2^3` strings of
length `3`, illustrating the `P^{NP^{NP ∩ co-NP}} = P^{NP}` substitution mechanism. -/
theorem lutz97_witness2_low_np_substitution_trace_decide :
    let L : Word → Bool := fun w => w.foldl xor false
    let posVer : Word → Bool → Bool := fun w cert => cert == L w && cert == true
    let negVer : Word → Bool → Bool := fun w cert => cert == L w && cert == false
    (∀ w ∈ wordsOfLen 3,
      (L w = true ↔ ∃ c ∈ [false, true], posVer w c = true) ∧
      (L w = false ↔ ∃ c ∈ [false, true], negVer w c = true)) ∧
    (∀ w ∈ wordsOfLen 3,
      (if L w then [true] else [false]).head? = some (L w)) := by
  decide

/-- Witness 3 (`decide`): exact census-sparse certificate check on the finite tally set
`T = {[], [true, true]}` (`census = 2` up to length `3`), verifying that knowing the exact
census `2` lets a single table of `2` distinct strings decide `T` on all `15` strings of
length `≤ 3`. -/
theorem lutz97_witness3_census_sparse_el2_decide :
    let T : Word → Bool := fun w => decide (w = [] ∨ w = [true, true])
    let table : List Word := [[], [true, true]]
    let allUpTo3 : List Word := wordsOfLen 0 ++ wordsOfLen 1 ++ wordsOfLen 2 ++ wordsOfLen 3
    table.Nodup ∧
    table.length = 2 ∧
    (∀ u ∈ table, T u = true) ∧
    (allUpTo3.filter T).length = table.length ∧
    (∀ x ∈ allUpTo3, decide (x ∈ table) = T x) := by
  decide

/-- Witness 4 (`decide`): exact 3-step Kraft conservation (`∑_{|w|=3} d(w) = 2^3 * d([])`),
Ville prefix bound (`#{|w|=3 : d(w) ≥ 2} ≤ 4`), and greedy avoidance (`d(diagPrefix 3) ≤ 1`)
for the exact rational martingale `d(w) = dNum(w) / 2^{|w|}` betting `3/2` on `true` and
`1/2` on `false` (checked via its exact integer numerator `dNum`). -/
theorem lutz97_witness4_ville_conservation_and_avoidance_decide :
    let dNum : Word → ℕ := fun w =>
      w.foldl (fun acc b => if b then 3 * acc else acc) 1
    let greedyStep : Word → Word := fun w =>
      w ++ [decide (dNum (w ++ [true]) ≤ dNum (w ++ [false]))]
    let g3 : Word := greedyStep (greedyStep (greedyStep []))
    (∀ w ∈ wordsOfLen 0 ++ wordsOfLen 1 ++ wordsOfLen 2,
      dNum (w ++ [false]) + dNum (w ++ [true]) = 4 * dNum w) ∧
    ((wordsOfLen 3).map dNum).sum = 64 * dNum [] ∧
    ((wordsOfLen 3).filter (fun w => decide (16 ≤ dNum w))).length ≤ 4 ∧
    g3 = [false, false, false] ∧
    dNum g3 ≤ 8 * dNum [] := by
  decide

end PNP.Lutz97
