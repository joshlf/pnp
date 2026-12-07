/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFT97OracleSeparationsCore

/-!
# Tower-Sparse Bounded-Information Separation, Ogihara Boundary, and Sharpness Witnesses

This module proves the tower-sparse bounded-information oracle separation, Ogihara's quantitative
`c < 1` vs `c ≥ 1` OR-pruning boundary, constructive Sauer–Shelah tightness, weight-guided search
sharpness, and kernel-checked `decide` witnesses accompanying Harry Buhrman, Lance Fortnow, and
Leen Torenvliet, *"Six Hypotheses in Search of a Theorem"* (*Proceedings of the Twelfth Annual IEEE
Conference on Computational Complexity (CCC '97)*, pp. 2–12, `doi:10.1109/ccc.1997.612295`).

## Contents

1. **Tower-Sparse Bounded-Information Oracle Separation (`Section 1`):**
   Constructs an explicit tower-sparse oracle `B` (`≤ 1` witness per tower length
   `4, 16, 65536, …`) with `¬H1Oracle B` (`P^B ≠ NP^B`) whose canonical length-existential language
   `L_B := towerLang B` lies in `(NP^B \ P^B) ∩ P^B-sel ∩ P^B-mc(2)` and collapses any batch of
   `m` parallel queries to `L_B` to `1` adaptive query
   (`bft97_tower_sparse_oracle_and_bounded_info_separation`).
   *Honest scope note:* Clauses (3)–(5) prove `P^B-sel`, `P^B-mc(2)`, and `1`-query parallel
   collapse specifically for the sparse existential language `L_B`; full unconstrained `SAT^B`
   exposes all witness bits via prefix queries, and by Ogihara (1995) `SAT^B ∈ P^B-mc(c log n)` for
   `c < 1` would collapse `P^B = NP^B`.
2. **Ogihara `c < 1` vs `c ≥ 1` Boundary, Sharpness, and Executable Witnesses (`Section 2`):**
   Proves Ogihara's OR-disjunction pruning lemma (`ogihara_or_pruning_lemma`) and threshold
   dichotomy (`ogihara_c_lt_one_vs_ge_one_boundary`), exact Sauer–Shelah Hamming-ball tightness
   (`sauer_shelah_tight_hamming_ball`), weight-guided search sharpness
   (`weight_guided_search_sharpness_zero_vec`), and kernel-checked `decide` witnesses for
   `M = 4, k = 2` Sauer–Shelah enumeration and `m = 3` weight-guided binary search.
-/

namespace PNP.BFT97SharpnessAndWitnessTheorem

open PNP.BFT97SixHypothesesAndSauerCore
open PNP.BFT97SauerBinarySearchCore
open PNP.BFT97ForwardImplicationDAGCore
open PNP.BFT97OracleSeparationsCore

/-! ## Section 1: Tower-Sparse Oracle and Bounded-Information Separation -/

/-- Additive fuel monotonicity for `runIter` when the step function is `OracleProg.run`. -/
theorem runIter_fuel_add (body : OracleProg) (A : Oracle) (n : Nat) (st : Word) (fuel d : Nat)
    (out : RunOut) (h : runIter (fun w fl => body.run A w fl) n st fuel = some out) :
    runIter (fun w fl => body.run A w fl) n st (fuel + d) =
      some ⟨out.output, out.remFuel + d, out.queries⟩ := by
  induction n generalizing st fuel out with
  | zero =>
      simp only [runIter, Option.some.injEq] at h ⊢; subst h; rfl
  | succ n ih =>
      cases fuel with
      | zero => simp [runIter] at h
      | succ fuel' =>
          simp only [runIter] at h
          cases h1 : body.run A st fuel' with
          | none => rw [h1] at h; cases h
          | some r1 =>
              rw [h1] at h; dsimp only at h
              cases h2 : runIter (fun w fl => body.run A w fl) n r1.output r1.remFuel with
              | none => rw [h2] at h; cases h
              | some r2 =>
                  rw [h2] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
                  have h1' := body.run_fuel_add A st fuel' d r1 h1
                  have h2' := ih r1.output r1.remFuel r2 h2
                  rw [show fuel' + 1 + d = (fuel' + d) + 1 by omega]
                  simp only [runIter, h1', h2']

/-- Tower-of-twos sequence `tower 0 = 4`, `tower (t + 1) = 2 ^ tower t`. -/
def tower : Nat → Nat
  | 0 => 4
  | t + 1 => 2 ^ tower t

/-- `tower t` is always at least `t + 4`. -/
theorem tower_ge (t : Nat) : t + 4 ≤ tower t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      simp only [tower]
      have hlt : tower t < 2 ^ tower t := Nat.lt_two_pow_self
      omega

/-- `tower` is strictly increasing. -/
theorem tower_strict_mono {t₁ t₂ : Nat} (h : t₁ < t₂) : tower t₁ < tower t₂ := by
  induction h with
  | refl => exact Nat.lt_two_pow_self
  | step _ ih => exact lt_trans ih Nat.lt_two_pow_self

/-- Tower-gap dominance: for any `t₁ < t₂`, `2 ^ tower t₁ ≤ tower t₂`. -/
theorem tower_pow_le {t₁ t₂ : Nat} (h : t₁ < t₂) : 2 ^ tower t₁ ≤ tower t₂ := by
  have h1 : t₁ + 1 ≤ t₂ := h
  rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (tower_strict_mono hlt)

/-- One backward reduction step for testing membership in `{tower t | t : Nat}`: maps `4 ↦ 4`,
maps `k` with `k = 2 ^ Nat.log 2 (k + 2)` to `Nat.log 2 (k + 2)`, and rejects all other numbers
to `0`. -/
def towerStepNat (k : Nat) : Nat :=
  if k = 4 then 4
  else if 2 ^ Nat.log 2 (k + 2) = k then Nat.log 2 (k + 2)
  else 0

/-- `towerStepNat` never increases its argument (`towerStepNat k ≤ k` for `k ≥ 4`, and `0` below). -/
theorem towerStepNat_le (k : Nat) : towerStepNat k ≤ k := by
  unfold towerStepNat
  split
  · omega
  · split
    · rename_i hne heq
      have hlt : Nat.log 2 (k + 2) < 2 ^ Nat.log 2 (k + 2) := Nat.lt_two_pow_self
      omega
    · exact Nat.zero_le k

/-- `towerStepNat` strictly decreases every `k ≠ 4` with `k ≠ 0`. -/
theorem towerStepNat_lt_of_ne_four {k : Nat} (hk4 : k ≠ 4) (hk0 : k ≠ 0) :
    towerStepNat k < k := by
  unfold towerStepNat
  simp only [hk4, ↓reduceIte]
  split
  · rename_i heq
    have hlt : Nat.log 2 (k + 2) < 2 ^ Nat.log 2 (k + 2) := Nat.lt_two_pow_self
    omega
  · omega

/-- Exact action of `towerStepNat` on `tower (t + 1)` is `tower t`. -/
theorem towerStepNat_tower_succ (t : Nat) : towerStepNat (tower (t + 1)) = tower t := by
  have hge : 4 ≤ tower t := le_trans (by omega) (tower_ge t)
  have hne4 : tower (t + 1) ≠ 4 := by
    have h1 : 4 < tower (t + 1) := lt_of_le_of_lt hge (tower_strict_mono (Nat.lt_succ_self t))
    omega
  have hlog : Nat.log 2 (tower (t + 1) + 2) = tower t := by
    apply (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).mpr
    refine ⟨by simp [tower], ?_⟩
    simp only [tower, pow_succ']
    have h16 : 16 ≤ 2 ^ tower t := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hge)
    omega
  have hpow : 2 ^ Nat.log 2 (tower (t + 1) + 2) = tower (t + 1) := by rw [hlog]; rfl
  unfold towerStepNat
  simp only [hne4, ↓reduceIte]
  rw [hpow]
  simp only [↓reduceIte, hlog]

/-- `towerStepNat` maps `k` to a tower number iff `k` is itself a tower number. -/
theorem towerStepNat_mem_iff (k : Nat) :
    (∃ t : Nat, towerStepNat k = tower t) ↔ (∃ t : Nat, k = tower t) := by
  constructor
  · rintro ⟨t, ht⟩
    unfold towerStepNat at ht
    split at ht
    · rename_i hk4; exact ⟨0, hk4⟩
    · split at ht
      · rename_i hne heq
        exact ⟨t + 1, by rw [tower, ← ht, heq]⟩
      · have h4 := tower_ge t; omega
  · rintro ⟨t, rfl⟩
    cases t with
    | zero => exact ⟨0, by decide⟩
    | succ t => exact ⟨t, towerStepNat_tower_succ t⟩

/-- Iterating `towerStepNat` `k` times reaches `4` iff `k` is a tower number. -/
theorem iter_towerStepNat_iff (k : Nat) :
    towerStepNat^[k] k = 4 ↔ ∃ t : Nat, k = tower t := by
  have hgen : ∀ m x : Nat, x ≤ m → (towerStepNat^[m] x = 4 ↔ ∃ t : Nat, x = tower t) := by
    intro m; induction m with
    | zero =>
        intro x hx
        have hx0 : x = 0 := by omega
        subst hx0
        refine ⟨fun h => (by cases h), fun ⟨t, ht⟩ => by have := tower_ge t; omega⟩
    | succ m ih =>
        intro x hx
        rw [Function.iterate_succ_apply]
        by_cases hx4 : x = 4
        · subst hx4
          have hfix : ∀ r : Nat, towerStepNat^[r] 4 = 4 := by
            intro r; induction r with
            | zero => rfl
            | succ r ihr => rw [Function.iterate_succ_apply, show towerStepNat 4 = 4 by decide, ihr]
          have hst : towerStepNat 4 = 4 := by decide
          rw [hst, hfix m]
          exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
        · by_cases hx0 : x = 0
          · subst hx0
            have h0 : ∀ r : Nat, towerStepNat^[r] 0 = 0 := by
              intro r; induction r with
              | zero => rfl
              | succ r ihr => rw [Function.iterate_succ_apply, show towerStepNat 0 = 0 by decide, ihr]
            have hst : towerStepNat 0 = 0 := by decide
            rw [hst, h0 m]
            exact ⟨fun h => (by cases h), fun ⟨t, ht⟩ => by have := tower_ge t; omega⟩
          · have hlt : towerStepNat x < x := towerStepNat_lt_of_ne_four hx4 hx0
            exact (ih (towerStepNat x) (by omega)).trans (towerStepNat_mem_iff x)
  exact hgen k k le_rfl

/-- Decidable tower-length predicate `isTowerLen n ↔ ∃ t, n = tower t`. -/
def isTowerLen (n : Nat) : Bool :=
  decide (towerStepNat^[n] n = 4)

/-- Exact characterization of `isTowerLen`. -/
theorem isTowerLen_eq_true_iff (n : Nat) : isTowerLen n = true ↔ ∃ t : Nat, n = tower t := by
  simp [isTowerLen, iter_towerStepNat_iff]

/-- Zero-oracle `OracleProg` implementing one step `encodeNat k ↦ encodeNat (towerStepNat k)`. -/
def towerStepProg : OracleProg :=
  let is4 : OracleProg := .seq (.pair (.prim .idOp) (.prim (.constOp (encodeNat 4)))) (.prim .eqPairOp)
  let getLog : OracleProg := .prim (.logBudgetOp 1 0)
  let getPow : OracleProg := .seq getLog (.seq (.prim .allHistoriesOp) (.prim .listLenOp))
  let isPowEq : OracleProg := .seq (.pair getPow (.prim .idOp)) (.prim .eqPairOp)
  .ite is4 (.prim (.constOp (encodeNat 4))) (.ite isPowEq getLog (.prim (.constOp [])))

/-- Polynomial-time correctness of `towerStepProg` on every `encodeNat k`. -/
theorem towerStepProg_spec (A : Oracle) (k : Nat) :
    RunsTo towerStepProg A (encodeNat k) (40 * (k + 4) ^ 2) (encodeNat (towerStepNat k)) := by
  let st := encodeNat k
  have hst_len : st.length = k := encodeNat_length k
  have hrId := RunsTo.prim_eq .idOp A st st rfl (by omega : st.length + st.length + 1 ≤ 2 * k + 1)
  have hrC4 := RunsTo.prim_eq (.constOp (encodeNat 4)) A st (encodeNat 4) rfl
    (by simp [hst_len]; omega : (encodeNat 4).length + st.length + 1 ≤ k + 5)
  have hrP4 := hrId.pair hrC4 (fuel := 6 * k + 15) (by
    have hp := pairWord_length st (encodeNat 4); rw [hst_len, encodeNat_length] at hp; omega)
  have hrEq4 : RunsTo (.seq (.pair (.prim .idOp) (.prim (.constOp (encodeNat 4)))) (.prim .eqPairOp))
      A st (10 * k + 25) [decide (k = 4)] :=
    hrP4.seq (RunsTo.prim_eq .eqPairOp A (pairWord st (encodeNat 4)) [decide (k = 4)] (by
      have hinj : (st = encodeNat 4) ↔ (k = 4) :=
        ⟨fun h => by simpa [st] using congrArg decodeNat h, fun h => by simp [st, h]⟩
      simp [evalPrim, hinj]) le_rfl) (by
        have hp := pairWord_length st (encodeNat 4); rw [hst_len, encodeNat_length] at hp
        simp only [List.length_singleton]; omega)
  by_cases hk4 : k = 4
  · have hstep4 : towerStepNat k = 4 := by simp [towerStepNat, hk4]
    rw [hstep4]
    exact hrEq4.ite_true (by simp [hk4]) hrC4 (by nlinarith)
  · set m := Nat.log 2 (k + 2)
    have hm_le : m ≤ k + 2 := Nat.log_le_self 2 (k + 2)
    have h2m_le : 2 ^ m ≤ k + 2 := Nat.pow_log_le_self 2 (by omega)
    have hrLog : RunsTo (.prim (.logBudgetOp 1 0)) A st (2 * k + 5) (encodeNat m) :=
      RunsTo.prim_eq (.logBudgetOp 1 0) A st (encodeNat m) (by simp [evalPrim, hst_len, m])
        (by rw [encodeNat_length, hst_len]; omega)
    have hAll_len : (encodeWordList (allBitvecs m)).length ≤ (k + 2) * (2 * k + 6) + 1 := by
      have hu := encodeWordList_length_le_of_uniform (allBitvecs m) m
        (fun w hw => le_of_eq (mem_allBitvecs_length hw))
      rw [allBitvecs_length] at hu
      have hm2 : 2 * m + 2 ≤ 2 * k + 6 := by omega
      exact le_trans hu (Nat.add_le_add_right (Nat.mul_le_mul h2m_le hm2) 1)
    have hrAll : RunsTo (.prim .allHistoriesOp) A (encodeNat m)
        ((k + 2) * (2 * k + 6) + k + 5) (encodeWordList (allBitvecs m)) :=
      RunsTo.prim_eq .allHistoriesOp A (encodeNat m) (encodeWordList (allBitvecs m))
        (by simp [evalPrim]) (by rw [encodeNat_length]; omega)
    have hrLen : RunsTo (.prim .listLenOp) A (encodeWordList (allBitvecs m))
        ((k + 2) * (2 * k + 6) + k + 5) (encodeNat (2 ^ m)) :=
      RunsTo.prim_eq .listLenOp A (encodeWordList (allBitvecs m)) (encodeNat (2 ^ m))
        (by simp [evalPrim]) (by rw [encodeNat_length]; omega)
    have hrPow : RunsTo (.seq (.prim (.logBudgetOp 1 0)) (.seq (.prim .allHistoriesOp) (.prim .listLenOp)))
        A st (4 * (k + 4) ^ 2) (encodeNat (2 ^ m)) :=
      hrLog.seq (hrAll.seq hrLen le_rfl) (by nlinarith)
    have hrPairP := hrPow.pair hrId (fuel := 6 * (k + 4) ^ 2) (by
      have hp := pairWord_length (encodeNat (2 ^ m)) st; rw [encodeNat_length, hst_len] at hp
      nlinarith)
    have hrEqP : RunsTo (.seq (.pair (.seq (.prim (.logBudgetOp 1 0))
        (.seq (.prim .allHistoriesOp) (.prim .listLenOp))) (.prim .idOp)) (.prim .eqPairOp))
        A st (8 * (k + 4) ^ 2) [decide (2 ^ m = k)] :=
      hrPairP.seq (RunsTo.prim_eq .eqPairOp A (pairWord (encodeNat (2 ^ m)) st) [decide (2 ^ m = k)] (by
        have hinj : (encodeNat (2 ^ m) = st) ↔ (2 ^ m = k) :=
          ⟨fun h => by simpa [st] using congrArg decodeNat h, fun h => by simp [st, h]⟩
        simp [evalPrim, hinj]) le_rfl) (by
          have hp := pairWord_length (encodeNat (2 ^ m)) st; rw [encodeNat_length, hst_len] at hp
          simp only [List.length_singleton]; nlinarith)
    have hinner : RunsTo (.ite (.seq (.pair (.seq (.prim (.logBudgetOp 1 0))
        (.seq (.prim .allHistoriesOp) (.prim .listLenOp))) (.prim .idOp)) (.prim .eqPairOp))
        (.prim (.logBudgetOp 1 0)) (.prim (.constOp [])))
        A st (12 * (k + 4) ^ 2) (encodeNat (towerStepNat k)) := by
      by_cases hpeq : 2 ^ m = k
      · have hst_eq : towerStepNat k = m := by simp [towerStepNat, hk4, m, hpeq]
        rw [hst_eq]
        exact hrEqP.ite_true (by simp [hpeq]) hrLog (by nlinarith)
      · have hst_eq : towerStepNat k = 0 := by simp [towerStepNat, hk4, m, hpeq]
        rw [hst_eq]
        have hr0 := RunsTo.prim_eq (.constOp []) A st [] rfl
          (by simp [hst_len] : ([] : Word).length + st.length + 1 ≤ k + 1)
        exact hrEqP.ite_false (by simp [hpeq]) hr0 (by nlinarith)
    exact hrEq4.ite_false (by simp [hk4]) hinner (by nlinarith)

/-- Zero-oracle polynomial-time `OracleProg` deciding `isTowerLen x.length`. -/
def isTowerLenProg : OracleProg :=
  .seq (.pair (.prim .lenUnaryOp) (.prim .lenUnaryOp))
    (.seq (.iterBounded towerStepProg)
      (.seq (.pair (.prim .idOp) (.prim (.constOp (encodeNat 4)))) (.prim .eqPairOp)))

/-- Polynomial-time specification of `isTowerLenProg`. -/
theorem isTowerLenProg_spec (A : Oracle) (x : Word) :
    RunsTo isTowerLenProg A x (100 * (x.length + 4) ^ 3) [isTowerLen x.length] := by
  let k := x.length
  have hrLen := RunsTo.prim_eq .lenUnaryOp A x (encodeNat k) (by simp [evalPrim, k])
    (by simp [encodeNat_length, k]; omega : (encodeNat k).length + k + 1 ≤ 2 * k + 1)
  have hrPair := hrLen.pair hrLen (fuel := 8 * k + 10) (by
    have hp := pairWord_length (encodeNat k) (encodeNat k); rw [encodeNat_length] at hp; omega)
  have hiter : ∀ (r cur : Nat), cur ≤ k →
      ∃ out : RunOut, runIter (fun w fl => towerStepProg.run A w fl) r (encodeNat cur)
        (r * (40 * (k + 4) ^ 2 + 1)) = some out ∧
        out.output = encodeNat (towerStepNat^[r] cur) := by
    intro r; induction r with
    | zero => intro cur _; exact ⟨⟨encodeNat cur, 0, []⟩, by simp [runIter], rfl⟩
    | succ r ih =>
        intro cur hcur
        obtain ⟨r1, hr1, ho1⟩ := (towerStepProg_spec A cur).mono
          (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (by omega : cur + 4 ≤ k + 4) 2))
        have hfuel1 : (r + 1) * (40 * (k + 4) ^ 2 + 1) =
            (40 * (k + 4) ^ 2 + r * (40 * (k + 4) ^ 2 + 1)) + 1 := by ring
        have hstep1 := towerStepProg.run_fuel_add A (encodeNat cur) (40 * (k + 4) ^ 2)
          (r * (40 * (k + 4) ^ 2 + 1)) r1 hr1
        obtain ⟨r2, hr2, ho2⟩ := ih (towerStepNat cur) (le_trans (towerStepNat_le cur) hcur)
        have hstep2 := runIter_fuel_add towerStepProg A r
          (encodeNat (towerStepNat cur)) (r * (40 * (k + 4) ^ 2 + 1)) r1.remFuel r2 hr2
        have hrem : r * (40 * (k + 4) ^ 2 + 1) + r1.remFuel = r1.remFuel + r * (40 * (k + 4) ^ 2 + 1) := by
          omega
        refine ⟨⟨r2.output, r2.remFuel + r1.remFuel, r1.queries ++ r2.queries⟩, ?_, ?_⟩
        · rw [hfuel1]; simp only [runIter, hstep1]
          rw [ho1, ← hrem, hstep2]
        · rw [Function.iterate_succ_apply]; exact ho2
  have hrIter : RunsTo (.iterBounded towerStepProg) A (pairWord (encodeNat k) (encodeNat k))
      (k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5) (encodeNat (towerStepNat^[k] k)) := by
    obtain ⟨out, hout, ho⟩ := hiter k k le_rfl
    have hp := pairWord_length (encodeNat k) (encodeNat k); rw [encodeNat_length] at hp
    have hov : (pairWord (encodeNat k) (encodeNat k)).length + 1 ≤
        k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5 := by omega
    have hrem_ge : k * (40 * (k + 4) ^ 2 + 1) ≤
        k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5 - ((pairWord (encodeNat k) (encodeNat k)).length + 1) := by
      omega
    have hadd := runIter_fuel_add towerStepProg A k (encodeNat k)
      (k * (40 * (k + 4) ^ 2 + 1))
      ((k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5 - ((pairWord (encodeNat k) (encodeNat k)).length + 1)) -
        k * (40 * (k + 4) ^ 2 + 1)) out hout
    rw [show k * (40 * (k + 4) ^ 2 + 1) +
        (k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5 - ((pairWord (encodeNat k) (encodeNat k)).length + 1) -
          k * (40 * (k + 4) ^ 2 + 1)) =
        k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5 - ((pairWord (encodeNat k) (encodeNat k)).length + 1) by omega] at hadd
    refine ⟨⟨out.output,
      out.remFuel +
        (k * (40 * (k + 4) ^ 2 + 1) + 4 * k + 5 - ((pairWord (encodeNat k) (encodeNat k)).length + 1) -
          k * (40 * (k + 4) ^ 2 + 1)),
      out.queries⟩, ?_, ho⟩
    simp only [OracleProg.run, unpairWord_pairWord, decodeNat_encodeNat, hov, ↓reduceIte]
    exact hadd
  have hfin_le : towerStepNat^[k] k ≤ k := by
    have haux : ∀ r x : Nat, towerStepNat^[r] x ≤ x := by
      intro r; induction r with
      | zero => intro x; exact le_rfl
      | succ r ihr => intro x; rw [Function.iterate_succ_apply]; exact le_trans (ihr _) (towerStepNat_le x)
    exact haux k k
  let finW := encodeNat (towerStepNat^[k] k)
  have hfinW_len : finW.length ≤ k := by simp [finW, hfin_le]
  have hrIdF := RunsTo.prim_eq .idOp A finW finW rfl (by omega : finW.length + finW.length + 1 ≤ 2 * k + 1)
  have hrC4F := RunsTo.prim_eq (.constOp (encodeNat 4)) A finW (encodeNat 4) rfl
    (by rw [encodeNat_length]; omega : (encodeNat 4).length + finW.length + 1 ≤ k + 5)
  have hrPF := hrIdF.pair hrC4F (fuel := 6 * k + 15) (by
    have hp := pairWord_length finW (encodeNat 4)
    simp only [encodeNat_length] at hp; omega)
  have hrEqF : RunsTo (.seq (.pair (.prim .idOp) (.prim (.constOp (encodeNat 4)))) (.prim .eqPairOp))
      A finW (10 * k + 25) [isTowerLen k] :=
    hrPF.seq (RunsTo.prim_eq .eqPairOp A (pairWord finW (encodeNat 4)) [isTowerLen k] (by
      have hinj : (finW = encodeNat 4) ↔ (towerStepNat^[k] k = 4) :=
        ⟨fun h => by simpa [finW] using congrArg decodeNat h, fun h => by simp [finW, h]⟩
      simp [evalPrim, isTowerLen, hinj]) le_rfl) (by
        have hp := pairWord_length finW (encodeNat 4)
        simp only [encodeNat_length] at hp
        simp only [List.length_singleton]; omega)
  exact hrPair.seq (hrIter.seq hrEqF le_rfl) (by nlinarith)

/-- Canonical length-existential language `towerLang B x := ∃ u ∈ {0, 1}^{|x|}, B u = true`. -/
noncomputable def towerLang (B : Oracle) (x : Word) : Bool :=
  @decide (∃ u : Word, u.length = x.length ∧ B u = true) (Classical.propDecidable _)

/-- Brute-force `OracleProg` deciding `towerLang B x` in time `O(2^{|x|} * |x|)` by querying `B`
on every word in `allBitvecs x.length`. -/
def bruteForceLenProg : OracleProg :=
  .seq (.prim .lenUnaryOp)
    (.seq (.prim .allHistoriesOp)
      (.seq (.mapList .oracleQuery) (.seq (.prim .listHeadBitsOp) (.prim .anyTrueOp))))

/-- Correctness and `O(2^{|x|} * (|x| + 1))` fuel bound for `bruteForceLenProg`. -/
theorem bruteForceLenProg_spec (B : Oracle) (x : Word) :
    RunsTo bruteForceLenProg B x (20 * 2 ^ x.length * (x.length + 2) + 20) [towerLang B x] := by
  let n := x.length
  let allW := allBitvecs n
  have hall_len : (encodeWordList allW).length ≤ 2 ^ n * (2 * n + 2) + 1 := by
    simpa [allW] using encodeWordList_length_le_of_uniform allW n (fun u hu => le_of_eq (mem_allBitvecs_length hu))
  have hrLen := RunsTo.prim_eq .lenUnaryOp B x (encodeNat n) (by simp [evalPrim, n])
    (by simp [encodeNat_length, n]; omega : (encodeNat n).length + n + 1 ≤ 2 * n + 1)
  have hrAll := RunsTo.prim_eq .allHistoriesOp B (encodeNat n) (encodeWordList allW)
    (by simp [evalPrim, allW]) (by rw [encodeNat_length]; omega :
      (encodeWordList allW).length + (encodeNat n).length + 1 ≤ 2 ^ n * (2 * n + 2) + n + 2)
  have hstep : ∀ u ∈ allW, RunsTo .oracleQuery B u (n + 1) [B u] := by
    intro u hu
    have hlu := mem_allBitvecs_length hu
    refine ⟨⟨[B u], 0, [u]⟩, ?_, rfl⟩
    simp [OracleProg.run, hlu]
  have hout_len : (encodeWordList (allW.map (fun u => [B u]))).length ≤ 2 ^ n * 4 + 1 := by
    have hm : ∀ w ∈ allW.map (fun u => [B u]), w.length ≤ 1 := by
      intro w hw; simp only [List.mem_map] at hw; rcases hw with ⟨_, _, rfl⟩; simp
    simpa [allW] using encodeWordList_length_le_of_uniform (allW.map (fun u => [B u])) 1 hm
  have hrMap := RunsTo.mapList hstep (fuel := 2 ^ n * (3 * n + 10) + 6) (by
    rw [show allW.length = 2 ^ n by simp [allW]]
    have hmul : 2 ^ n * (2 * n + 2) + 2 ^ n * (n + 2) + 2 ^ n * 4 ≤ 2 ^ n * (3 * n + 10) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    linarith only [hall_len, hout_len, hmul])
  have hrHB := RunsTo.prim_eq .listHeadBitsOp B (encodeWordList (allW.map (fun u => [B u])))
      (allW.map B) (by simp [evalPrim, List.map_map, Function.comp_def])
      (by rw [show (allW.map B).length = 2 ^ n by simp [allW]]; omega :
        (allW.map B).length + (encodeWordList (allW.map (fun u => [B u]))).length + 1 ≤ 2 ^ n * 5 + 2)
  have hrAny := RunsTo.prim_eq .anyTrueOp B (allW.map B) [(allW.map B).any id] rfl
    (le_of_eq (by rw [List.length_singleton, show (allW.map B).length = 2 ^ n by simp [allW]] :
      [(allW.map B).any id].length + (allW.map B).length + 1 = 1 + 2 ^ n + 1))
  have h1 : 1 ≤ 2 ^ n := Nat.pow_pos (by omega)
  have hcomb := hrLen.seq (hrAll.seq (hrMap.seq (hrHB.seq hrAny le_rfl) le_rfl) le_rfl)
    (fuel := 20 * 2 ^ n * (n + 2) + 20) (by nlinarith)
  have heq : (allW.map B).any id = towerLang B x := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, id_eq, towerLang, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hBu⟩; exact ⟨u, mem_allBitvecs_length hu, hBu⟩
    · rintro ⟨u, hu, hBu⟩; exact ⟨true, ⟨u, mem_allBitvecs_iff.mpr hu, hBu⟩, rfl⟩
  rw [heq] at hcomb; exact hcomb

/-- For any `c k : Nat`, `c + k * (a + 1) < 2 ^ a` holds for all sufficiently large `a`. -/
theorem exists_linear_lt_pow2 (c k : Nat) :
    ∃ a0 : Nat, ∀ a : Nat, a0 ≤ a → c + k * (a + 1) < 2 ^ a := by
  obtain ⟨a0, ha0_gt, hbase⟩ := exists_exp_gt_poly k (c + k + 1) 1
  refine ⟨a0, fun a ha => ?_⟩
  induction a, ha using Nat.le_induction with
  | base =>
      have h1 : c + k * (a0 + 1) ≤ (c + k + 1) * (a0 + 1) ^ 1 := by nlinarith
      exact lt_of_le_of_lt h1 hbase
  | succ m hm ih =>
      have hk : k ≤ 2 ^ m := le_trans (by omega : k ≤ m) (le_of_lt Nat.lt_two_pow_self)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      nlinarith

/-- Single-stage tower-sparse diagonalization step against a `P^B` decider `(P, c, k)` for
`towerLang B`, placing at most one witness word at some tower length `tower (t + 1) > prevBound`. -/
theorem stageTowerDiagStep (B : Oracle) (prevBound : Nat) (P : OracleProg) (c k : Nat) :
    ∃ (B' : Oracle) (nextBound : Nat),
      prevBound < nextBound ∧
      (∀ q : Word, q.length ≤ prevBound → B' q = B q) ∧
      (∀ q : Word, prevBound < q.length → B' q = true → isTowerLen q.length = true) ∧
      (∀ q₁ q₂ : Word, prevBound < q₁.length → q₁.length = q₂.length →
        B' q₁ = true → B' q₂ = true → q₁ = q₂) ∧
      ∃ x : Word,
        ∀ Bfin : Oracle, (∀ q : Word, q.length ≤ nextBound → Bfin q = B' q) →
          ¬ (∃ r : RunOut,
              P.run Bfin x (c * (x.length + 1) ^ k) = some r ∧ r.output = [towerLang Bfin x]) := by
  obtain ⟨a0, ha0⟩ := exists_linear_lt_pow2 (c + 1) k
  let t := max prevBound a0
  let a := tower t
  let n := tower (t + 1)
  have ha_ge : a0 ≤ a := le_trans (le_max_right _ _) (le_trans (by omega : t ≤ t + 4) (tower_ge t))
  have hn_gt : prevBound < n := by
    have h1 : prevBound ≤ a := le_trans (le_max_left _ _) (le_trans (by omega : t ≤ t + 4) (tower_ge t))
    exact lt_of_le_of_lt h1 Nat.lt_two_pow_self
  have hlin : (c + 1) + k * (a + 1) < 2 ^ a := ha0 a ha_ge
  have hclk_lt : c * (n + 1) ^ k < 2 ^ n := by
    have h2a_pos : 1 ≤ 2 ^ a := Nat.pow_pos (by omega)
    have hn1 : n + 1 ≤ 2 ^ (a + 1) := by
      change 2 ^ a + 1 ≤ 2 ^ (a + 1); rw [pow_succ]; omega
    have hpowk : (n + 1) ^ k ≤ 2 ^ ((a + 1) * k) := by
      calc (n + 1) ^ k ≤ (2 ^ (a + 1)) ^ k := Nat.pow_le_pow_left hn1 k
        _ = 2 ^ ((a + 1) * k) := (pow_mul 2 (a + 1) k).symm
    have hc_lt : c < 2 ^ (c + 1) := lt_trans (Nat.lt_succ_self c) Nat.lt_two_pow_self
    have hposk : 0 < (n + 1) ^ k := Nat.pow_pos (Nat.succ_pos n)
    calc c * (n + 1) ^ k
        < 2 ^ (c + 1) * (n + 1) ^ k := Nat.mul_lt_mul_of_pos_right hc_lt hposk
      _ ≤ 2 ^ (c + 1) * 2 ^ ((a + 1) * k) := Nat.mul_le_mul_left _ hpowk
      _ = 2 ^ ((c + 1) + (a + 1) * k) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by
          change (c + 1) + (a + 1) * k ≤ 2 ^ a
          have : (a + 1) * k = k * (a + 1) := Nat.mul_comm _ _
          omega)
  let x : Word := List.replicate n false
  have hxlen : x.length = n := List.length_replicate
  let B0 : Oracle := fun q => if q.length ≤ prevBound then B q else false
  let T_s := c * (n + 1) ^ k
  let nextBound := max (prevBound + 1) (n + T_s + 1)
  have hnext_gt : prevBound < nextBound := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hB0_agree : ∀ q : Word, q.length ≤ prevBound → B0 q = B q := by
    intro q hq; simp [B0, hq]
  cases hrun0 : P.run B0 x T_s with
  | none =>
      refine ⟨B0, nextBound, hnext_gt, hB0_agree,
        fun q hgt htr => by simp [B0, show ¬ q.length ≤ prevBound by omega] at htr,
        fun q₁ _ hgt _ htr _ => by simp [B0, show ¬ q₁.length ≤ prevBound by omega] at htr,
        x, fun Bfin hfin ⟨r, hr, _⟩ => ?_⟩
      rw [hxlen] at hr
      have hback := OracleProg.run_congr P Bfin B0 x T_s r hr (fun q hq =>
        hfin q (le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r hr).2.2 q hq)
          (by dsimp only [nextBound]; omega))))
      rw [hrun0] at hback; cases hback
  | some r0 =>
      by_cases hout : r0.output = [true]
      · refine ⟨B0, nextBound, hnext_gt, hB0_agree,
          fun q hgt htr => by simp [B0, show ¬ q.length ≤ prevBound by omega] at htr,
          fun q₁ _ hgt _ htr _ => by simp [B0, show ¬ q₁.length ≤ prevBound by omega] at htr,
          x, fun Bfin hfin ⟨r, hr, hro⟩ => ?_⟩
        rw [hxlen] at hr
        have hrunF := OracleProg.run_congr P B0 Bfin x T_s r0 hrun0 (fun q hq =>
          (hfin q (le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r0 hrun0).2.2 q hq)
            (by dsimp only [nextBound]; omega)))).symm)
        rw [hrunF] at hr; simp only [Option.some.injEq] at hr; subst hr
        have hLfalse : towerLang Bfin x = false := by
          apply Bool.eq_false_iff.mpr
          intro htr
          simp only [towerLang, decide_eq_true_eq] at htr
          rcases htr with ⟨u, hulen, hBu⟩
          have hule : u.length ≤ nextBound := by rw [hulen, hxlen]; dsimp only [nextBound]; omega
          rw [hfin u hule] at hBu
          simp [B0, show ¬ u.length ≤ prevBound by omega] at hBu
        rw [hout, hLfalse] at hro; cases hro
      · have hqlen : r0.queries.length ≤ T_s :=
          le_trans (OracleProg.run_bounds _ _ _ _ r0 hrun0).2.1 (Nat.sub_le _ _)
        have hmiss : ∃ w : Word, w ∈ allBitvecs n ∧ w ∉ r0.queries := by
          by_contra hall
          push Not at hall
          have hsub : (allBitvecs n).toFinset ⊆ r0.queries.toFinset := by
            intro w hw; exact List.mem_toFinset.mpr (hall w (List.mem_toFinset.mp hw))
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup (allBitvecs_nodup n), allBitvecs_length] at hcard
          have hqcard : r0.queries.toFinset.card ≤ r0.queries.length := List.toFinset_card_le _
          omega
        rcases hmiss with ⟨wStar, hwMem, hwNotQ⟩
        have hwLen : wStar.length = n := mem_allBitvecs_length hwMem
        let B1 : Oracle := fun q => if q = wStar then true else B0 q
        have hB1_agree : ∀ q : Word, q.length ≤ prevBound → B1 q = B q := by
          intro q hq
          have hne : q ≠ wStar := fun h => by subst h; omega
          simp [B1, hne, B0, hq]
        have hB1_tower : ∀ q : Word, prevBound < q.length → B1 q = true →
            isTowerLen q.length = true := by
          intro q hgt htr
          by_cases hqw : q = wStar
          · subst hqw; rw [hwLen, isTowerLen_eq_true_iff]; exact ⟨t + 1, rfl⟩
          · simp [B1, hqw, B0, show ¬ q.length ≤ prevBound by omega] at htr
        have hB1_uniq : ∀ q₁ q₂ : Word, prevBound < q₁.length → q₁.length = q₂.length →
            B1 q₁ = true → B1 q₂ = true → q₁ = q₂ := by
          intro q₁ q₂ hgt hlen h1 h2
          have hq1 : q₁ = wStar := by
            by_contra hne
            simp [B1, hne, B0, show ¬ q₁.length ≤ prevBound by omega] at h1
          have hq2 : q₂ = wStar := by
            by_contra hne
            simp [B1, hne, B0, show ¬ q₂.length ≤ prevBound by omega] at h2
          rw [hq1, hq2]
        refine ⟨B1, nextBound, hnext_gt, hB1_agree, hB1_tower, hB1_uniq,
          x, fun Bfin hfin ⟨r, hr, hro⟩ => ?_⟩
        rw [hxlen] at hr
        have hrunF := OracleProg.run_congr P B0 Bfin x T_s r0 hrun0 (fun q hq => by
          have hne : q ≠ wStar := fun h => hwNotQ (h ▸ hq)
          have hle : q.length ≤ nextBound :=
            le_of_lt (lt_of_lt_of_le ((OracleProg.run_bounds _ _ _ _ r0 hrun0).2.2 q hq)
              (by dsimp only [nextBound]; omega))
          rw [hfin q hle]; simp [B1, hne])
        rw [hrunF] at hr; simp only [Option.some.injEq] at hr; subst hr
        have hLtrue : towerLang Bfin x = true := by
          simp only [towerLang, decide_eq_true_eq]
          refine ⟨wStar, by rw [hwLen, hxlen], ?_⟩
          rw [hfin wStar (by rw [hwLen]; dsimp only [nextBound]; omega)]
          simp [B1]
        rw [hLtrue] at hro; exact hout hro

/-- `leftCutLe` on unary-encoded natural numbers is exact integer comparison `a ≤ b`. -/
theorem leftCutLe_encodeNat (a b : Nat) :
    leftCutLe (encodeNat a) (encodeNat b) = decide (a ≤ b) := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simp [encodeNat, leftCutLe]
      | succ b => simp [encodeNat, List.replicate_succ, leftCutLe]
  | succ a ih =>
      cases b with
      | zero => simp [encodeNat, List.replicate_succ, leftCutLe]
      | succ b =>
          simp only [encodeNat, List.replicate_succ, leftCutLe, beq_self_eq_true, ↓reduceIte]
          exact (ih b).trans (by simp)

/-- Zero-oracle `OracleProg` deciding `x.length ≤ y.length` on `pairWord x y`. -/
def lenLePairProg : OracleProg :=
  .seq
    (.pair
      (.seq (.prim .fstOp) (.prim .lenUnaryOp))
      (.seq
        (.pair (.seq (.prim .fstOp) (.prim .lenUnaryOp)) (.seq (.prim .sndOp) (.prim .lenUnaryOp)))
        (.prim .leftCutSelectOp)))
    (.prim .eqPairOp)

/-- Linear-time specification of `lenLePairProg`. -/
theorem lenLePairProg_spec (A : Oracle) (x y : Word) :
    RunsTo lenLePairProg A (pairWord x y) (30 * ((pairWord x y).length + 4))
      [decide (x.length ≤ y.length)] := by
  let inp := pairWord x y
  let L := inp.length
  have hxy : x.length ≤ L ∧ y.length ≤ L := by
    have hp := pairWord_length x y; change L = _ at hp; omega
  have hrF := RunsTo.prim_eq .fstOp A inp x (by simp [evalPrim, inp]) (by omega : x.length + L + 1 ≤ 2 * L + 1)
  have hrS := RunsTo.prim_eq .sndOp A inp y (by simp [evalPrim, inp]) (by omega : y.length + L + 1 ≤ 2 * L + 1)
  have hrLX := hrF.seq (RunsTo.prim_eq .lenUnaryOp A x (encodeNat x.length) (by simp [evalPrim])
    (by simp [encodeNat_length]; omega : (encodeNat x.length).length + x.length + 1 ≤ 2 * L + 1))
    (fuel := 4 * L + 2) (by omega)
  have hrLY := hrS.seq (RunsTo.prim_eq .lenUnaryOp A y (encodeNat y.length) (by simp [evalPrim])
    (by simp [encodeNat_length]; omega : (encodeNat y.length).length + y.length + 1 ≤ 2 * L + 1))
    (fuel := 4 * L + 2) (by omega)
  have hrP := hrLX.pair hrLY (fuel := 12 * L + 10) (by
    have hp := pairWord_length (encodeNat x.length) (encodeNat y.length)
    rw [encodeNat_length, encodeNat_length] at hp; omega)
  let minW := encodeNat (if x.length ≤ y.length then x.length else y.length)
  have hrSel : RunsTo (.prim .leftCutSelectOp) A
      (pairWord (encodeNat x.length) (encodeNat y.length)) (6 * L + 5) minW :=
    RunsTo.prim_eq .leftCutSelectOp A _ minW (by
      simp only [evalPrim, unpairWord_pairWord, leftCutLe_encodeNat, minW]
      by_cases hle : x.length ≤ y.length <;> simp [hle]) (by
      have hp := pairWord_length (encodeNat x.length) (encodeNat y.length)
      rw [encodeNat_length, encodeNat_length] at hp
      have hm : minW.length ≤ L := by
        dsimp only [minW]; rw [encodeNat_length]; split <;> omega
      omega)
  have hrRight := hrP.seq hrSel (fuel := 18 * L + 15) (by omega)
  have hrBoth := hrLX.pair hrRight (fuel := 25 * L + 25) (by
    have hp := pairWord_length (encodeNat x.length) minW
    have hm : minW.length ≤ L := by
      dsimp only [minW]; rw [encodeNat_length]; split <;> omega
    rw [encodeNat_length] at hp; omega)
  have hrEq : RunsTo (.prim .eqPairOp) A (pairWord (encodeNat x.length) minW) (4 * L + 5)
      [decide (x.length ≤ y.length)] :=
    RunsTo.prim_eq .eqPairOp A _ [decide (x.length ≤ y.length)] (by
      simp only [evalPrim, unpairWord_pairWord, minW]
      by_cases hle : x.length ≤ y.length
      · simp [hle]
      · have hne : encodeNat x.length ≠ encodeNat y.length := fun h => by
          have := congrArg decodeNat h; simp at this; omega
        simp [hle, hne]) (by
      have hp := pairWord_length (encodeNat x.length) minW
      have hm : minW.length ≤ L := by
        dsimp only [minW]; rw [encodeNat_length]; split <;> omega
      rw [encodeNat_length] at hp; simp only [List.length_singleton]; omega)
  exact hrBoth.seq hrEq (fuel := 30 * (L + 4)) (by omega)

/-- Polynomial-time `P^B`-selector program for `towerLang B` on any tower-sparse oracle `B`. -/
def selectTowerProg : OracleProg :=
  .ite (.seq (.prim .fstOp) isTowerLenProg)
    (.ite (.seq (.prim .sndOp) isTowerLenProg)
      (.ite
        (.seq
          (.pair (.seq (.prim .fstOp) (.prim .lenUnaryOp)) (.seq (.prim .sndOp) (.prim .lenUnaryOp)))
          (.prim .eqPairOp))
        (.prim .fstOp)
        (.ite lenLePairProg
          (.ite (.seq (.prim .fstOp) bruteForceLenProg) (.prim .fstOp) (.prim .sndOp))
          (.ite (.seq (.prim .sndOp) bruteForceLenProg) (.prim .sndOp) (.prim .fstOp))))
      (.prim .fstOp))
    (.prim .sndOp)

/-- Polynomial-time correctness specification of `selectTowerProg` for every tower-sparse oracle `B`. -/
theorem selectTowerProg_spec (B : Oracle)
    (hSparse : ∀ q : Word, B q = true → isTowerLen q.length = true) (x y : Word) :
    let inp := pairWord x y
    ∃ r : RunOut, selectTowerProg.run B inp (500 * (inp.length + 4) ^ 3) = some r ∧
      (r.output = x ∨ r.output = y) ∧
      ((towerLang B x = true ∨ towerLang B y = true) → towerLang B r.output = true) := by
  let inp := pairWord x y
  let L := inp.length
  have hxy : x.length ≤ L ∧ y.length ≤ L := by
    have hp := pairWord_length x y; change L = _ at hp; omega
  have hL3 : L + 4 ≤ (L + 4) ^ 3 := by
    calc L + 4 = (L + 4) ^ 1 := (pow_one _).symm
      _ ≤ (L + 4) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL4 : 4 * (L + 4) ^ 2 ≤ (L + 4) ^ 3 := by
    calc 4 * (L + 4) ^ 2 ≤ (L + 4) * (L + 4) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (L + 4) ^ 3 := by ring
  have hL64 : 64 ≤ (L + 4) ^ 3 := by
    have : 4 ^ 3 ≤ (L + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hNonTower : ∀ w : Word, isTowerLen w.length = false → towerLang B w = false := by
    intro w hw
    apply Bool.eq_false_iff.mpr; intro htr
    simp only [towerLang, decide_eq_true_eq] at htr
    rcases htr with ⟨u, hulen, hBu⟩
    have ht := hSparse u hBu; rw [hulen, hw] at ht; cases ht
  have hrF := RunsTo.prim_eq .fstOp B inp x (by simp [evalPrim, inp]) (by omega : x.length + L + 1 ≤ 2 * L + 1)
  have hrS := RunsTo.prim_eq .sndOp B inp y (by simp [evalPrim, inp]) (by omega : y.length + L + 1 ≤ 2 * L + 1)
  have hrTX : RunsTo (.seq (.prim .fstOp) isTowerLenProg) B inp (100 * (L + 4) ^ 3 + 2 * L + 1)
      [isTowerLen x.length] :=
    hrF.seq ((isTowerLenProg_spec B x).mono
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega : x.length + 4 ≤ L + 4) 3)))
      (by omega)
  have hrTY : RunsTo (.seq (.prim .sndOp) isTowerLenProg) B inp (100 * (L + 4) ^ 3 + 2 * L + 1)
      [isTowerLen y.length] :=
    hrS.seq ((isTowerLenProg_spec B y).mono
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega : y.length + 4 ≤ L + 4) 3)))
      (by omega)
  by_cases htx : isTowerLen x.length = true
  · by_cases hty : isTowerLen y.length = true
    · have hrLX := hrF.seq (RunsTo.prim_eq .lenUnaryOp B x (encodeNat x.length) (by simp [evalPrim])
        (by simp [encodeNat_length]; omega : (encodeNat x.length).length + x.length + 1 ≤ 2 * L + 1))
        (fuel := 4 * L + 2) (by omega)
      have hrLY := hrS.seq (RunsTo.prim_eq .lenUnaryOp B y (encodeNat y.length) (by simp [evalPrim])
        (by simp [encodeNat_length]; omega : (encodeNat y.length).length + y.length + 1 ≤ 2 * L + 1))
        (fuel := 4 * L + 2) (by omega)
      have hrEqLen : RunsTo
          (.seq (.pair (.seq (.prim .fstOp) (.prim .lenUnaryOp)) (.seq (.prim .sndOp) (.prim .lenUnaryOp)))
            (.prim .eqPairOp))
          B inp (20 * L + 20) [decide (x.length = y.length)] :=
        (hrLX.pair hrLY (fuel := 12 * L + 10) (by
          have hp := pairWord_length (encodeNat x.length) (encodeNat y.length)
          rw [encodeNat_length, encodeNat_length] at hp; omega)).seq
          (RunsTo.prim_eq .eqPairOp B _ [decide (x.length = y.length)] (by
            have hinj : (encodeNat x.length = encodeNat y.length) ↔ (x.length = y.length) :=
              ⟨fun h => by simpa using congrArg decodeNat h, fun h => by rw [h]⟩
            simp [evalPrim, hinj]) le_rfl)
          (fuel := 20 * L + 20) (by
            have hp := pairWord_length (encodeNat x.length) (encodeNat y.length)
            rw [encodeNat_length, encodeNat_length] at hp
            simp only [List.length_singleton]; omega)
      by_cases heq : x.length = y.length
      · have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) x :=
          RunsTo.ite_true hrTX (by simp [htx])
            (RunsTo.ite_true hrTY (by simp [hty])
              (RunsTo.ite_true hrEqLen (by simp [heq]) hrF (fuel := 25 * L + 25) (by omega))
              (fuel := 150 * (L + 4) ^ 3) (by omega))
            (by omega)
        obtain ⟨r, hr, ho⟩ := hrun
        refine ⟨r, hr, Or.inl ho, fun hor => ?_⟩
        rw [ho]
        have hsame : towerLang B x = towerLang B y := by simp [towerLang, heq]
        rcases hor with hx | hy
        · exact hx
        · rw [hsame]; exact hy
      · have hleP := lenLePairProg_spec B x y
        by_cases hle : x.length ≤ y.length
        · have hlt : x.length < y.length := by omega
          obtain ⟨t₁, ht₁⟩ := (isTowerLen_eq_true_iff x.length).mp htx
          obtain ⟨t₂, ht₂⟩ := (isTowerLen_eq_true_iff y.length).mp hty
          have htlt : t₁ < t₂ := by
            by_contra hge
            have h1 : t₂ ≤ t₁ := by omega
            rcases Nat.eq_or_lt_of_le h1 with rfl | h2
            · omega
            · have := tower_strict_mono h2; omega
          have hpow : 2 ^ x.length ≤ L := by
            rw [ht₁]; exact le_trans (tower_pow_le htlt) (by rw [← ht₂]; exact hxy.2)
          have hrBF := hrF.seq ((bruteForceLenProg_spec B x).mono (by
            have h1 : 20 * 2 ^ x.length * (x.length + 2) + 20 ≤ 20 * L * (L + 2) + 20 := by
              nlinarith [hpow, hxy.1]
            exact h1)) (fuel := 20 * (L + 4) ^ 2 + 2 * L + 25) (by nlinarith)
          cases hbx : towerLang B x with
          | true =>
              have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) x :=
                RunsTo.ite_true hrTX (by simp [htx])
                  (RunsTo.ite_true hrTY (by simp [hty])
                    (RunsTo.ite_false hrEqLen (by simp [heq])
                      (RunsTo.ite_true hleP (by simp [hle])
                        (RunsTo.ite_true hrBF (by simp [hbx]) hrF
                          (fuel := 25 * (L + 4) ^ 2 + 40) (by nlinarith))
                        (fuel := 30 * (L + 4) ^ 2 + 30 * (L + 4) + 50) (by nlinarith))
                      (fuel := 40 * (L + 4) ^ 2 + 60 * (L + 4) + 100) (by nlinarith))
                    (fuel := 200 * (L + 4) ^ 3) (by omega))
                  (by omega)
              obtain ⟨r, hr, ho⟩ := hrun
              exact ⟨r, hr, Or.inl ho, fun _ => by rw [ho, hbx]⟩
          | false =>
              have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) y :=
                RunsTo.ite_true hrTX (by simp [htx])
                  (RunsTo.ite_true hrTY (by simp [hty])
                    (RunsTo.ite_false hrEqLen (by simp [heq])
                      (RunsTo.ite_true hleP (by simp [hle])
                        (RunsTo.ite_false hrBF (by simp [hbx]) hrS
                          (fuel := 25 * (L + 4) ^ 2 + 40) (by nlinarith))
                        (fuel := 30 * (L + 4) ^ 2 + 30 * (L + 4) + 50) (by nlinarith))
                      (fuel := 40 * (L + 4) ^ 2 + 60 * (L + 4) + 100) (by nlinarith))
                    (fuel := 200 * (L + 4) ^ 3) (by omega))
                  (by omega)
              obtain ⟨r, hr, ho⟩ := hrun
              refine ⟨r, hr, Or.inr ho, fun hor => ?_⟩
              rw [ho]; rcases hor with hx | hy
              · cases hx
              · exact hy
        · have hlt : y.length < x.length := by omega
          obtain ⟨t₁, ht₁⟩ := (isTowerLen_eq_true_iff y.length).mp hty
          obtain ⟨t₂, ht₂⟩ := (isTowerLen_eq_true_iff x.length).mp htx
          have htlt : t₁ < t₂ := by
            by_contra hge
            have h1 : t₂ ≤ t₁ := by omega
            rcases Nat.eq_or_lt_of_le h1 with rfl | h2
            · omega
            · have := tower_strict_mono h2; omega
          have hpow : 2 ^ y.length ≤ L := by
            rw [ht₁]; exact le_trans (tower_pow_le htlt) (by rw [← ht₂]; exact hxy.1)
          have hrBF := hrS.seq ((bruteForceLenProg_spec B y).mono (by
            have h1 : 20 * 2 ^ y.length * (y.length + 2) + 20 ≤ 20 * L * (L + 2) + 20 := by
              nlinarith [hpow, hxy.2]
            exact h1)) (fuel := 20 * (L + 4) ^ 2 + 2 * L + 25) (by nlinarith)
          cases hby : towerLang B y with
          | true =>
              have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) y :=
                RunsTo.ite_true hrTX (by simp [htx])
                  (RunsTo.ite_true hrTY (by simp [hty])
                    (RunsTo.ite_false hrEqLen (by simp [heq])
                      (RunsTo.ite_false hleP (by simp [hle])
                        (RunsTo.ite_true hrBF (by simp [hby]) hrS
                          (fuel := 25 * (L + 4) ^ 2 + 40) (by nlinarith))
                        (fuel := 30 * (L + 4) ^ 2 + 30 * (L + 4) + 50) (by nlinarith))
                      (fuel := 40 * (L + 4) ^ 2 + 60 * (L + 4) + 100) (by nlinarith))
                    (fuel := 200 * (L + 4) ^ 3) (by omega))
                  (by omega)
              obtain ⟨r, hr, ho⟩ := hrun
              exact ⟨r, hr, Or.inr ho, fun _ => by rw [ho, hby]⟩
          | false =>
              have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) x :=
                RunsTo.ite_true hrTX (by simp [htx])
                  (RunsTo.ite_true hrTY (by simp [hty])
                    (RunsTo.ite_false hrEqLen (by simp [heq])
                      (RunsTo.ite_false hleP (by simp [hle])
                        (RunsTo.ite_false hrBF (by simp [hby]) hrF
                          (fuel := 25 * (L + 4) ^ 2 + 40) (by nlinarith))
                        (fuel := 30 * (L + 4) ^ 2 + 30 * (L + 4) + 50) (by nlinarith))
                      (fuel := 40 * (L + 4) ^ 2 + 60 * (L + 4) + 100) (by nlinarith))
                    (fuel := 200 * (L + 4) ^ 3) (by omega))
                  (by omega)
              obtain ⟨r, hr, ho⟩ := hrun
              refine ⟨r, hr, Or.inl ho, fun hor => ?_⟩
              rw [ho]; rcases hor with hx | hy
              · exact hx
              · cases hy
    · have htyF : isTowerLen y.length = false := by
        cases h : isTowerLen y.length <;> simp_all
      have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) x :=
        RunsTo.ite_true hrTX (by simp [htx])
          (RunsTo.ite_false hrTY (by simp [htyF]) hrF
            (fuel := 150 * (L + 4) ^ 3) (by omega))
          (by omega)
      obtain ⟨r, hr, ho⟩ := hrun
      refine ⟨r, hr, Or.inl ho, fun hor => ?_⟩
      rw [ho]; rcases hor with hx | hy
      · exact hx
      · rw [hNonTower y htyF] at hy; cases hy
  · have htxF : isTowerLen x.length = false := by
      cases h : isTowerLen x.length <;> simp_all
    have hrun : RunsTo selectTowerProg B inp (500 * (L + 4) ^ 3) y :=
      RunsTo.ite_false hrTX (by simp [htxF]) hrS (by omega)
    obtain ⟨r, hr, ho⟩ := hrun
    refine ⟨r, hr, Or.inr ho, fun hor => ?_⟩
    rw [ho]; rcases hor with hx | hy
    · rw [hNonTower x htxF] at hx; cases hx
    · exact hy

/-- Downward scan finding the largest `m ∈ {1, …, k}` with `encodeNat m ∈ tagged`, or `0` if none. -/
def scanTowerNat (tagged : List Word) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | r + 1, k, best =>
      let best' := if best ≠ 0 then best else if encodeNat k ∈ tagged then k else 0
      scanTowerNat tagged r (k - 1) best'

/-- Once `best ≠ 0`, `scanTowerNat` preserves `best`. -/
theorem scanTowerNat_of_ne_zero (tagged : List Word) (r k best : Nat) (hb : best ≠ 0) :
    scanTowerNat tagged r k best = best := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih => simp [scanTowerNat, hb, ih]

/-- Specification of `scanTowerNat`: starting at `r = k`, `best = 0`, it returns `0` iff no
`1 ≤ m ≤ k` appears as `encodeNat m ∈ tagged`, and otherwise returns the maximum such `m`. -/
theorem scanTowerNat_spec (tagged : List Word) (k : Nat) :
    (scanTowerNat tagged k k 0 = 0 → ∀ m : Nat, 1 ≤ m → m ≤ k → encodeNat m ∉ tagged) ∧
    (scanTowerNat tagged k k 0 ≠ 0 →
      let b := scanTowerNat tagged k k 0
      1 ≤ b ∧ b ≤ k ∧ encodeNat b ∈ tagged ∧
      ∀ m : Nat, b < m → m ≤ k → encodeNat m ∉ tagged) := by
  induction k with
  | zero => exact ⟨fun _ m h1 h2 => by omega, fun h => by cases h rfl⟩
  | succ k ih =>
      simp only [scanTowerNat, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hmem : encodeNat (k + 1) ∈ tagged
      · simp only [hmem, ↓reduceIte]
        rw [scanTowerNat_of_ne_zero tagged k k (k + 1) (by omega)]
        exact ⟨fun h => (by cases h), fun _ => ⟨by omega, le_rfl, hmem, fun m h1 h2 => by omega⟩⟩
      · simp only [hmem, ↓reduceIte]
        refine ⟨fun h0 m h1 h2 => ?_, fun hne => ?_⟩
        · by_cases hm : m = k + 1
          · subst hm; exact hmem
          · exact ih.1 h0 m h1 (by omega)
        · obtain ⟨h1, h2, h3, h4⟩ := ih.2 hne
          refine ⟨h1, by omega, h3, fun m hm1 hm2 => ?_⟩
          by_cases hm : m = k + 1
          · subst hm; exact hmem
          · exact h4 m hm1 (by omega)

/-- Maximum tower length present in a word list `xs` (or `0` if none). -/
def maxTowerLen (xs : List Word) : Nat :=
  let tagged := xs.map (fun x => if isTowerLen x.length then encodeNat x.length else [])
  scanTowerNat tagged (encodeWordList xs).length (encodeWordList xs).length 0

/-- Key properties of `maxTowerLen xs`: every tower-length member of `xs` has length
`≤ maxTowerLen xs`, and when `maxTowerLen xs ≠ 0`, `isTowerLen (maxTowerLen xs) = true`. -/
theorem maxTowerLen_spec (xs : List Word) :
    (∀ x ∈ xs, isTowerLen x.length = true → x.length ≤ maxTowerLen xs) ∧
    (maxTowerLen xs ≠ 0 → isTowerLen (maxTowerLen xs) = true) := by
  let tagged := xs.map (fun x => if isTowerLen x.length then encodeNat x.length else [])
  let N := (encodeWordList xs).length
  have hspec := scanTowerNat_spec tagged N
  constructor
  · intro x hx htx
    have hmem : encodeNat x.length ∈ tagged :=
      List.mem_map.mpr ⟨x, hx, by simp [htx]⟩
    have hxle : x.length ≤ N := by
      have hb := (decodeWordList_bounds (encodeWordList xs)).2.1 x
      rw [decodeWordList_encodeWordList] at hb
      exact hb hx
    have hxpos : 1 ≤ x.length := by
      obtain ⟨t, ht⟩ := (isTowerLen_eq_true_iff x.length).mp htx
      have := tower_ge t; omega
    by_cases h0 : maxTowerLen xs = 0
    · exfalso; exact hspec.1 h0 x.length hxpos hxle hmem
    · by_contra hgt
      have hgt' : maxTowerLen xs < x.length := by omega
      exact (hspec.2 h0).2.2.2 x.length hgt' hxle hmem
  · intro hne
    have hmem : encodeNat (maxTowerLen xs) ∈ tagged := (hspec.2 hne).2.2.1
    simp only [tagged, List.mem_map] at hmem
    rcases hmem with ⟨x, _, hx⟩
    by_cases htx : isTowerLen x.length = true
    · simp only [htx, ↓reduceIte] at hx
      have hlen : x.length = maxTowerLen xs := by simpa using congrArg decodeNat hx
      rw [← hlen]; exact htx
    · have htxF : isTowerLen x.length = false := Bool.eq_false_iff.mpr htx
      simp only [htxF, Bool.false_eq_true, ↓reduceIte] at hx
      have hlen : 0 = maxTowerLen xs := by simpa [decodeNat] using congrArg decodeNat hx
      omega

/-- One downward-scan step for `preCollapseTowerProg` on state
`pairWord (pairWord (encodeNat k) taggedW) bestW`. -/
def scanTowerStepProg : OracleProg :=
  .pair
    (.pair
      (.seq (.seq (.prim .fstOp) (.prim .fstOp)) (.prim .tailOp))
      (.seq (.prim .fstOp) (.prim .sndOp)))
    (.ite (.prim .sndOp)
      (.prim .sndOp)
      (.ite
        (.seq
          (.seq (.prim .fstOp) (.prim .pairWithEachOp))
          (.seq (.mapList (.prim .eqPairOp)) (.seq (.prim .listHeadBitsOp) (.prim .anyTrueOp))))
        (.seq (.prim .fstOp) (.prim .fstOp))
        (.prim (.constOp []))))

/-- Polynomial-time correctness specification of one downward scan step `scanTowerStepProg`. -/
theorem scanTowerStepProg_spec (B : Oracle) (tagged : List Word) (N k best : Nat)
    (hlen : tagged.length ≤ N) (hmem : ∀ w ∈ tagged, w.length ≤ N)
    (hk : k ≤ N) (hbest : best ≤ N) :
    let taggedW := encodeWordList tagged
    let best' := if best ≠ 0 then best else if encodeNat k ∈ tagged then k else 0
    RunsTo scanTowerStepProg B
      (pairWord (pairWord (encodeNat k) taggedW) (encodeNat best)) (400 * (N + 5) ^ 4)
      (pairWord (pairWord (encodeNat (k - 1)) taggedW) (encodeNat best')) := by
  dsimp only
  let taggedW := encodeWordList tagged
  have htagW_le : taggedW.length ≤ N * (2 * N + 2) + 1 := by
    have hu := encodeWordList_length_le_of_uniform tagged N hmem
    exact le_trans hu (by nlinarith [hlen])
  let st := pairWord (pairWord (encodeNat k) taggedW) (encodeNat best)
  let st1 := pairWord (encodeNat k) taggedW
  have hst1_le : st1.length ≤ 4 * (N + 5) ^ 2 := by
    have hp := pairWord_length (encodeNat k) taggedW
    rw [encodeNat_length] at hp; nlinarith [htagW_le]
  have hst_le : st.length ≤ 10 * (N + 5) ^ 2 := by
    have hp := pairWord_length st1 (encodeNat best)
    rw [encodeNat_length] at hp; nlinarith [hst1_le]
  have hrF1 := RunsTo.prim_eq .fstOp B st st1 (by simp [evalPrim, st, st1])
    (by nlinarith [hst1_le, hst_le] : st1.length + st.length + 1 ≤ 20 * (N + 5) ^ 2)
  have hrS1 := RunsTo.prim_eq .sndOp B st (encodeNat best) (by simp [evalPrim, st])
    (by rw [encodeNat_length]; nlinarith [hst_le] :
      (encodeNat best).length + st.length + 1 ≤ 20 * (N + 5) ^ 2)
  have hrK := hrF1.seq (RunsTo.prim_eq .fstOp B st1 (encodeNat k) (by simp [evalPrim, st1])
    (by rw [encodeNat_length]; nlinarith [hst1_le] :
      (encodeNat k).length + st1.length + 1 ≤ 20 * (N + 5) ^ 2))
    (fuel := 40 * (N + 5) ^ 2) (by omega)
  have hrKdec := hrK.seq (RunsTo.prim_eq .tailOp B (encodeNat k) (encodeNat (k - 1))
    (by cases k <;> simp [evalPrim, encodeNat])
    (by rw [encodeNat_length, encodeNat_length]; omega :
      (encodeNat (k - 1)).length + (encodeNat k).length + 1 ≤ 2 * N + 1))
    (fuel := 50 * (N + 5) ^ 2) (by nlinarith)
  have hrT := hrF1.seq (RunsTo.prim_eq .sndOp B st1 taggedW (by simp [evalPrim, st1])
    (by nlinarith [htagW_le, hst1_le] : taggedW.length + st1.length + 1 ≤ 20 * (N + 5) ^ 2))
    (fuel := 40 * (N + 5) ^ 2) (by omega)
  have hrLeft := hrKdec.pair hrT (fuel := 120 * (N + 5) ^ 2) (by
    have hp := pairWord_length (encodeNat (k - 1)) taggedW
    have hk1 : k - 1 ≤ N := by omega
    rw [encodeNat_length] at hp; nlinarith [htagW_le, hp, hk1])
  have hrBest : RunsTo
      (.ite (.prim .sndOp) (.prim .sndOp)
        (.ite
          (.seq (.seq (.prim .fstOp) (.prim .pairWithEachOp))
            (.seq (.mapList (.prim .eqPairOp)) (.seq (.prim .listHeadBitsOp) (.prim .anyTrueOp))))
          (.seq (.prim .fstOp) (.prim .fstOp))
          (.prim (.constOp []))))
      B st (300 * (N + 5) ^ 4)
      (encodeNat (if best ≠ 0 then best else if encodeNat k ∈ tagged then k else 0)) := by
    by_cases hb0 : best = 0
    · subst hb0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      let paired := tagged.map (fun w => pairWord (encodeNat k) w)
      have hp_mem : ∀ w ∈ paired, w.length ≤ 3 * N + 1 := by
        intro w hw; simp only [paired, List.mem_map] at hw
        rcases hw with ⟨u, hu, rfl⟩
        have hp := pairWord_length (encodeNat k) u
        rw [encodeNat_length] at hp; have := hmem u hu; omega
      have hpW_le : (encodeWordList paired).length ≤ N * (6 * N + 4) + 1 := by
        have hu := encodeWordList_length_le_of_uniform paired (3 * N + 1) hp_mem
        rw [show paired.length = tagged.length by simp [paired]] at hu
        exact le_trans hu (by nlinarith [hlen])
      have hrPWE := hrF1.seq (RunsTo.prim_eq .pairWithEachOp B st1 (encodeWordList paired)
        (by simp [evalPrim, st1, taggedW, paired])
        (by nlinarith [hpW_le, hst1_le] :
          (encodeWordList paired).length + st1.length + 1 ≤ 20 * (N + 5) ^ 2))
        (fuel := 50 * (N + 5) ^ 2) (by omega)
      have hEqStep : ∀ w ∈ paired, RunsTo (.prim .eqPairOp) B w (4 * N + 5)
          [decide (w = pairWord (encodeNat k) (encodeNat k))] := by
        intro w hw
        have hwl := hp_mem w hw
        simp only [paired, List.mem_map] at hw
        rcases hw with ⟨u, _, rfl⟩
        refine RunsTo.prim_eq .eqPairOp B _ _ ?_ (by simp only [List.length_singleton]; omega)
        simp only [evalPrim, unpairWord_pairWord]
        have hiff : (encodeNat k = u) ↔ (pairWord (encodeNat k) u = pairWord (encodeNat k) (encodeNat k)) :=
          ⟨fun h => by rw [h], fun h => by
            have := congrArg unpairWord h; simp at this; exact this.symm⟩
        simp [hiff]
      let eqOuts := paired.map (fun w => [decide (w = pairWord (encodeNat k) (encodeNat k))])
      have heqW_le : (encodeWordList eqOuts).length ≤ N * 4 + 1 := by
        have hu := encodeWordList_length_le_of_uniform eqOuts 1 (by
          intro w hw; simp only [eqOuts, List.mem_map] at hw; rcases hw with ⟨_, _, rfl⟩; simp)
        rw [show eqOuts.length = tagged.length by simp [eqOuts, paired]] at hu
        exact le_trans hu (by nlinarith [hlen])
      have hrMapEq : RunsTo (.mapList (.prim .eqPairOp)) B (encodeWordList paired)
          (100 * (N + 5) ^ 3) (encodeWordList eqOuts) := by
        refine RunsTo.mapList hEqStep (fuel := 100 * (N + 5) ^ 3) ?_
        rw [show paired.length = tagged.length by simp [paired]]
        nlinarith [hpW_le, heqW_le, hlen]
      have hrHB := RunsTo.prim_eq .listHeadBitsOp B (encodeWordList eqOuts)
        (paired.map (fun w => decide (w = pairWord (encodeNat k) (encodeNat k))))
        (by simp [evalPrim, eqOuts, List.map_map, Function.comp_def])
        (by rw [show (paired.map _).length = tagged.length by simp [paired]]
            nlinarith [heqW_le, hlen] :
          (paired.map _).length + (encodeWordList eqOuts).length + 1 ≤ 20 * (N + 5) ^ 2)
      have hanyEq : (paired.map (fun w => decide (w = pairWord (encodeNat k) (encodeNat k)))).any id =
          decide (encodeNat k ∈ tagged) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_map, id_eq, decide_eq_true_eq, paired]
        constructor
        · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, heq⟩
          simp only [decide_eq_true_eq] at heq
          have := congrArg unpairWord heq; simp at this; rw [← this]; exact hu
        · intro hm
          exact ⟨true, ⟨pairWord (encodeNat k) (encodeNat k), ⟨encodeNat k, hm, rfl⟩, by simp⟩, rfl⟩
      have hrAny := RunsTo.prim_eq .anyTrueOp B
        (paired.map (fun w => decide (w = pairWord (encodeNat k) (encodeNat k))))
        [decide (encodeNat k ∈ tagged)] (by simp [evalPrim, hanyEq])
        (by rw [List.length_singleton, show (paired.map _).length = tagged.length by simp [paired]]
            omega :
          ([decide (encodeNat k ∈ tagged)] : Word).length + (paired.map _).length + 1 ≤ 10 * (N + 5))
      have h23 : (N + 5) ^ 2 ≤ (N + 5) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have h13 : N + 5 ≤ (N + 5) ^ 3 := by
        calc N + 5 = (N + 5) ^ 1 := (pow_one _).symm
          _ ≤ (N + 5) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      have h24 : (N + 5) ^ 2 ≤ (N + 5) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h34 : (N + 5) ^ 3 ≤ (N + 5) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have hrCond := hrPWE.seq (hrMapEq.seq (hrHB.seq hrAny le_rfl) le_rfl)
        (fuel := 180 * (N + 5) ^ 3) (by omega)
      by_cases hmemk : encodeNat k ∈ tagged
      · simp only [hmemk, ↓reduceIte]
        exact RunsTo.ite_false hrS1 (by simp [encodeNat])
          (RunsTo.ite_true hrCond (by simp [hmemk]) hrK (fuel := 250 * (N + 5) ^ 3) (by omega))
          (by omega)
      · simp only [hmemk, ↓reduceIte]
        exact RunsTo.ite_false hrS1 (by simp [encodeNat])
          (RunsTo.ite_false hrCond (by simp [hmemk])
            (RunsTo.prim_eq (.constOp []) B st [] rfl
              (by nlinarith [hst_le] : 0 + st.length + 1 ≤ 20 * (N + 5) ^ 2))
            (fuel := 250 * (N + 5) ^ 3) (by omega))
          (by omega)
    · simp only [hb0, ne_eq, not_false_eq_true, ↓reduceIte]
      have hhd : (encodeNat best).headD false = true := by
        cases best with
        | zero => contradiction
        | succ b => rfl
      have h24 : (N + 5) ^ 2 ≤ (N + 5) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      exact RunsTo.ite_true hrS1 hhd hrS1 (by omega)
  exact hrLeft.pair hrBest (fuel := 400 * (N + 5) ^ 4) (by
    have hbl : (encodeNat (if best ≠ 0 then best else if encodeNat k ∈ tagged then k else 0)).length ≤ N := by
      rw [encodeNat_length]; split
      · exact hbest
      · split <;> omega
    have hp1 := pairWord_length (encodeNat (k - 1)) taggedW
    have hp2 := pairWord_length (pairWord (encodeNat (k - 1)) taggedW)
      (encodeNat (if best ≠ 0 then best else if encodeNat k ∈ tagged then k else 0))
    have hk1 : k - 1 ≤ N := by omega
    have h24 : 25 * (N + 5) ^ 2 ≤ (N + 5) ^ 4 := by
      have h25 : 25 ≤ (N + 5) ^ 2 := by nlinarith
      calc 25 * (N + 5) ^ 2 ≤ (N + 5) ^ 2 * (N + 5) ^ 2 := Nat.mul_le_mul_right _ h25
        _ = (N + 5) ^ 4 := by ring
    rw [encodeNat_length] at hp1
    nlinarith [htagW_le, hbl, hp1, hp2, hk1, h24])

/-- Zero-oracle polynomial-time preprocessor `Pre` for 1-query parallel collapse on `towerLang B`:
given `encodeWordList xs`, outputs `encodeNat (maxTowerLen xs)` (a single query word of the
maximum tower length in `xs`, or `[]` if `xs` contains no tower-length word). -/
def preCollapseTowerProg : OracleProg :=
  .seq
    (.pair
      (.prim .lenUnaryOp)
      (.pair
        (.pair
          (.prim .lenUnaryOp)
          (.mapList (.ite isTowerLenProg (.prim .lenUnaryOp) (.prim (.constOp [])))))
        (.prim (.constOp []))))
    (.seq (.iterBounded scanTowerStepProg) (.prim .sndOp))

/-- Polynomial-time specification of `preCollapseTowerProg`. -/
theorem preCollapseTowerProg_spec (B : Oracle) (xs : List Word) :
    let xsW := encodeWordList xs
    RunsTo preCollapseTowerProg B xsW (600 * (xsW.length + 5) ^ 5)
      (encodeNat (maxTowerLen xs)) := by
  let xsW := encodeWordList xs
  let N := xsW.length
  let tagged := xs.map (fun x => if isTowerLen x.length then encodeNat x.length else [])
  let taggedW := encodeWordList tagged
  have hxs_len : xs.length ≤ N := by
    have hb := (decodeWordList_bounds xsW).1; simpa [xsW] using hb
  have hx_mem_le : ∀ x ∈ xs, x.length ≤ N := fun x hx =>
    (decodeWordList_bounds xsW).2.1 x (by simpa [xsW] using hx)
  have htag_len : tagged.length ≤ N := by simpa [tagged] using hxs_len
  have htag_mem_le : ∀ w ∈ tagged, w.length ≤ N := by
    intro w hw; simp only [tagged, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    split
    · rw [encodeNat_length]; exact hx_mem_le x hx
    · exact Nat.zero_le N
  have htagW_le : taggedW.length ≤ N * (2 * N + 2) + 1 := by
    have hu := encodeWordList_length_le_of_uniform tagged N htag_mem_le
    rw [show tagged.length = xs.length by simp [tagged]] at hu
    exact le_trans hu (by nlinarith [hxs_len])
  have hstepTag : ∀ x ∈ xs,
      RunsTo (.ite isTowerLenProg (.prim .lenUnaryOp) (.prim (.constOp []))) B x
        (100 * (N + 4) ^ 3 + 2 * N + 2)
        (if isTowerLen x.length then encodeNat x.length else []) := by
    intro x hx
    have hxl := hx_mem_le x hx
    have hrT := (isTowerLenProg_spec B x).mono
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega : x.length + 4 ≤ N + 4) 3))
    by_cases htx : isTowerLen x.length = true
    · simp only [htx, ↓reduceIte]
      exact RunsTo.ite_true hrT (by simp [htx])
        (RunsTo.prim_eq .lenUnaryOp B x (encodeNat x.length) (by simp [evalPrim])
          (by simp [encodeNat_length]; omega : (encodeNat x.length).length + x.length + 1 ≤ 2 * N + 1))
        (fuel := 100 * (N + 4) ^ 3 + 2 * N + 2) (by omega)
    · have htxF : isTowerLen x.length = false := by
        cases h : isTowerLen x.length <;> simp_all
      simp only [htxF, Bool.false_eq_true, ↓reduceIte]
      exact RunsTo.ite_false hrT (by simp [htxF])
        (RunsTo.prim_eq (.constOp []) B x [] rfl (by omega : 0 + x.length + 1 ≤ N + 1))
        (fuel := 100 * (N + 4) ^ 3 + 2 * N + 2) (by omega)
  have hrTag : RunsTo (.mapList (.ite isTowerLenProg (.prim .lenUnaryOp) (.prim (.constOp []))))
      B xsW (120 * (N + 5) ^ 4) taggedW := by
    refine RunsTo.mapList hstepTag (fuel := 120 * (N + 5) ^ 4) ?_
    have h1 : xs.length * (100 * (N + 4) ^ 3 + 2 * N + 3) ≤ N * (100 * (N + 4) ^ 3 + 2 * N + 3) :=
      Nat.mul_le_mul_right _ hxs_len
    nlinarith [htagW_le, h1]
  have hrLenN := RunsTo.prim_eq .lenUnaryOp B xsW (encodeNat N) (by simp [evalPrim, N])
    (by simp [encodeNat_length]; omega : (encodeNat N).length + N + 1 ≤ 2 * N + 1)
  have hrInit : RunsTo
      (.pair (.prim .lenUnaryOp)
        (.pair (.pair (.prim .lenUnaryOp)
          (.mapList (.ite isTowerLenProg (.prim .lenUnaryOp) (.prim (.constOp [])))))
          (.prim (.constOp []))))
      B xsW (150 * (N + 5) ^ 4)
      (pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])) := by
    have hsq : (N + 5) ^ 2 ≤ (N + 5) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hrNT := hrLenN.pair hrTag (fuel := 130 * (N + 5) ^ 4) (by
      have hp := pairWord_length (encodeNat N) taggedW
      rw [encodeNat_length] at hp; nlinarith [htagW_le, hp, hsq])
    have hrNT0 := hrNT.pair (RunsTo.prim_eq (.constOp []) B xsW [] rfl
      (by omega : 0 + N + 1 ≤ N + 1)) (fuel := 140 * (N + 5) ^ 4) (by
      have hp1 := pairWord_length (encodeNat N) taggedW
      have hp2 := pairWord_length (pairWord (encodeNat N) taggedW) []
      rw [encodeNat_length] at hp1
      simp only [List.length_nil] at hp2
      nlinarith [htagW_le, hp1, hp2, hsq])
    exact hrLenN.pair hrNT0 (fuel := 150 * (N + 5) ^ 4) (by
      have hp1 := pairWord_length (encodeNat N) taggedW
      have hp2 := pairWord_length (pairWord (encodeNat N) taggedW) []
      have hp3 := pairWord_length (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])
      rw [encodeNat_length] at hp1 hp3
      simp only [List.length_nil] at hp2
      nlinarith [htagW_le, hp1, hp2, hp3, hsq])
  let stepFuel := 400 * (N + 5) ^ 4
  have hiter : ∀ r k best : Nat, k ≤ N → best ≤ N →
      ∃ out : RunOut,
        runIter (fun w fl => scanTowerStepProg.run B w fl) r
          (pairWord (pairWord (encodeNat k) taggedW) (encodeNat best))
          (r * (stepFuel + 1)) = some out ∧
        out.output =
          pairWord (pairWord (encodeNat (k - r)) taggedW) (encodeNat (scanTowerNat tagged r k best)) := by
    intro r; induction r with
    | zero =>
        intro k best _ _
        exact ⟨⟨pairWord (pairWord (encodeNat k) taggedW) (encodeNat best), 0, []⟩,
          by simp [runIter], by simp [scanTowerNat]⟩
    | succ r ih =>
        intro k best hk hbest
        obtain ⟨r1, hr1, ho1⟩ := scanTowerStepProg_spec B tagged N k best htag_len htag_mem_le hk hbest
        let best' := if best ≠ 0 then best else if encodeNat k ∈ tagged then k else 0
        have hbest' : best' ≤ N := by
          dsimp only [best']; split
          · exact hbest
          · split <;> omega
        obtain ⟨r2, hr2, ho2⟩ := ih (k - 1) best' (by omega) hbest'
        have hfuel1 : (r + 1) * (stepFuel + 1) = (stepFuel + r * (stepFuel + 1)) + 1 := by ring
        have hstep1 := scanTowerStepProg.run_fuel_add B _ stepFuel (r * (stepFuel + 1)) r1 hr1
        have hstep2 := runIter_fuel_add scanTowerStepProg B r _
          (r * (stepFuel + 1)) r1.remFuel r2 hr2
        have hrem : r * (stepFuel + 1) + r1.remFuel = r1.remFuel + r * (stepFuel + 1) := by omega
        refine ⟨⟨r2.output, r2.remFuel + r1.remFuel, r1.queries ++ r2.queries⟩, ?_, ?_⟩
        · rw [hfuel1]; simp only [runIter]
          dsimp only [taggedW, best'] at hstep2 ⊢
          rw [hstep1]; dsimp only
          rw [ho1, ← hrem, hstep2]
        · rw [ho2]; simp [scanTowerNat, best', Nat.sub_sub, Nat.add_comm]
  have hrIter : RunsTo (.iterBounded scanTowerStepProg) B
      (pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) []))
      (N * (stepFuel + 1) + 20 * (N + 5) ^ 2)
      (pairWord (pairWord (encodeNat 0) taggedW) (encodeNat (maxTowerLen xs))) := by
    obtain ⟨out, hout, ho⟩ := hiter N N 0 le_rfl (Nat.zero_le N)
    have hlen_in : (pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])).length + 1 ≤
        20 * (N + 5) ^ 2 := by
      have hp1 := pairWord_length (encodeNat N) taggedW
      have hp2 := pairWord_length (pairWord (encodeNat N) taggedW) []
      have hp3 := pairWord_length (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])
      rw [encodeNat_length] at hp1 hp3
      simp only [List.length_nil] at hp2
      nlinarith [htagW_le, hp1, hp2, hp3]
    have hadd := runIter_fuel_add scanTowerStepProg B N _
      (N * (stepFuel + 1))
      (N * (stepFuel + 1) + 20 * (N + 5) ^ 2 -
        ((pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])).length + 1) -
        N * (stepFuel + 1)) out hout
    rw [show N * (stepFuel + 1) +
        (N * (stepFuel + 1) + 20 * (N + 5) ^ 2 -
          ((pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])).length + 1) -
          N * (stepFuel + 1)) =
        N * (stepFuel + 1) + 20 * (N + 5) ^ 2 -
          ((pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])).length + 1) by
      omega] at hadd
    refine ⟨⟨out.output,
      out.remFuel +
        (N * (stepFuel + 1) + 20 * (N + 5) ^ 2 -
          ((pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])).length + 1) -
          N * (stepFuel + 1)),
      out.queries⟩, ?_, ?_⟩
    · simp only [OracleProg.run, unpairWord_pairWord, decodeNat_encodeNat,
        show (pairWord (encodeNat N) (pairWord (pairWord (encodeNat N) taggedW) [])).length + 1 ≤
          N * (stepFuel + 1) + 20 * (N + 5) ^ 2 by omega, ↓reduceIte]
      exact hadd
    · simpa [maxTowerLen, tagged, N, xsW] using ho
  have hb_le : maxTowerLen xs ≤ N := by
    by_cases h0 : maxTowerLen xs = 0
    · omega
    · exact ((scanTowerNat_spec tagged N).2 h0).2.1
  have hrFin := hrIter.seq (RunsTo.prim_eq .sndOp B _ (encodeNat (maxTowerLen xs))
    (by simp [evalPrim]) (by
      have hp1 := pairWord_length (encodeNat 0) taggedW
      have hp2 := pairWord_length (pairWord (encodeNat 0) taggedW) (encodeNat (maxTowerLen xs))
      rw [encodeNat_length] at hp1 hp2
      rw [encodeNat_length]
      nlinarith [htagW_le, hb_le, hp1, hp2] :
        (encodeNat (maxTowerLen xs)).length +
        (pairWord (pairWord (encodeNat 0) taggedW) (encodeNat (maxTowerLen xs))).length + 1 ≤
        20 * (N + 5) ^ 2))
    (fuel := N * (stepFuel + 1) + 40 * (N + 5) ^ 2) (by omega)
  exact hrInit.seq hrFin (fuel := 600 * (N + 5) ^ 5) (by
    dsimp only [stepFuel]
    have h45 : (N + 5) ^ 4 ≤ (N + 5) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h25 : (N + 5) ^ 2 ≤ (N + 5) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : N * (400 * (N + 5) ^ 4 + 1) ≤ (N + 5) * (401 * (N + 5) ^ 4) := by
      have hpos : 1 ≤ (N + 5) ^ 4 := Nat.pow_pos (by omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    have hpow5 : (N + 5) * (401 * (N + 5) ^ 4) = 401 * (N + 5) ^ 5 := by ring
    omega)

/-- Polynomial-time postprocessor `Post` for 1-query parallel collapse on `towerLang B`: given
`pairWord (encodeWordList xs) [towerLang B (encodeNat (maxTowerLen xs))]`, computes the entire
membership vector `xs.map (towerLang B)` by answering the longest tower-length entries from the
single supplied bit and brute-forcing all strictly shorter tower-length entries in polynomial time. -/
def postCollapseTowerProg : OracleProg :=
  .seq
    (.seq
      (.pair
        (.pair (.seq (.prim .fstOp) preCollapseTowerProg) (.prim .sndOp))
        (.prim .fstOp))
      (.prim .pairWithEachOp))
    (.seq
      (.mapList
        (.ite (.seq (.prim .sndOp) isTowerLenProg)
          (.ite
            (.seq
              (.pair (.seq (.prim .sndOp) (.prim .lenUnaryOp)) (.seq (.prim .fstOp) (.prim .fstOp)))
              (.prim .eqPairOp))
            (.seq (.prim .fstOp) (.prim .sndOp))
            (.seq (.prim .sndOp) bruteForceLenProg))
          (.prim (.constOp [false]))))
      (.prim .listHeadBitsOp))

/-- Polynomial-time correctness specification of `postCollapseTowerProg` for every tower-sparse
oracle `B`. -/
theorem postCollapseTowerProg_spec (B : Oracle)
    (hSparse : ∀ q : Word, B q = true → isTowerLen q.length = true) (xs : List Word) :
    let xsW := encodeWordList xs
    let qStar := encodeNat (maxTowerLen xs)
    let inp := pairWord xsW [towerLang B qStar]
    RunsTo postCollapseTowerProg B inp (1000 * (inp.length + 5) ^ 5) (xs.map (towerLang B)) := by
  let xsW := encodeWordList xs
  let N := xsW.length
  let b := maxTowerLen xs
  let qStar := encodeNat b
  let ansW := [towerLang B qStar]
  let inp := pairWord xsW ansW
  let L := inp.length
  have hNL : N ≤ L := by have hp := pairWord_length xsW ansW; change L = _ at hp; omega
  have hxs_len : xs.length ≤ N := by
    have hb := (decodeWordList_bounds xsW).1; simpa [xsW] using hb
  have hx_mem_le : ∀ x ∈ xs, x.length ≤ N := fun x hx =>
    (decodeWordList_bounds xsW).2.1 x (by simpa [xsW] using hx)
  have hb_le : b ≤ N := by
    by_cases h0 : b = 0
    · omega
    · let tagged := xs.map (fun x => if isTowerLen x.length then encodeNat x.length else [])
      exact ((scanTowerNat_spec tagged N).2 h0).2.1
  have hrF := RunsTo.prim_eq .fstOp B inp xsW (by simp [evalPrim, inp])
    (by omega : N + L + 1 ≤ 2 * L + 1)
  have hrS := RunsTo.prim_eq .sndOp B inp ansW (by simp [evalPrim, inp])
    (by simp [ansW]; omega : ansW.length + L + 1 ≤ L + 2)
  have hrPre := hrF.seq ((preCollapseTowerProg_spec B xs).mono
    (Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left (by omega : N + 5 ≤ L + 5) 5)))
    (fuel := 600 * (L + 5) ^ 5 + 2 * L + 1) (by omega)
  let hdr := pairWord qStar ansW
  have hhdr_le : hdr.length ≤ 2 * L + 2 := by
    have hp := pairWord_length qStar ansW
    change hdr.length = _ at hp
    have hq : qStar.length = b := encodeNat_length b
    rw [hq] at hp; simp only [ansW, List.length_singleton] at hp; omega
  have hL15 : L + 5 ≤ (L + 5) ^ 5 := by
    calc L + 5 = (L + 5) ^ 1 := (pow_one _).symm
      _ ≤ (L + 5) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL25 : (L + 5) ^ 2 ≤ (L + 5) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL45 : (L + 5) ^ 4 ≤ (L + 5) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hrHdr : RunsTo
      (.pair (.seq (.prim .fstOp) preCollapseTowerProg) (.prim .sndOp))
      B inp (610 * (L + 5) ^ 5) hdr :=
    hrPre.pair hrS (fuel := 610 * (L + 5) ^ 5) (by
      have heq : (pairWord (encodeNat (maxTowerLen xs)) ansW).length = hdr.length := rfl
      omega)
  have hrOuter := hrHdr.pair hrF (fuel := 620 * (L + 5) ^ 5) (by
    have hp := pairWord_length hdr xsW; omega)
  let paired := xs.map (fun x => pairWord hdr x)
  have hp_mem : ∀ w ∈ paired, w.length ≤ 5 * L + 5 := by
    intro w hw; simp only [paired, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    have hp := pairWord_length hdr x; have := hx_mem_le x hx; omega
  have hpW_le : (encodeWordList paired).length ≤ L * (10 * L + 12) + 1 := by
    have hu := encodeWordList_length_le_of_uniform paired (5 * L + 5) hp_mem
    rw [show paired.length = xs.length by simp [paired]] at hu
    exact le_trans hu (by nlinarith [hxs_len, hNL])
  have hrPWE := hrOuter.seq (RunsTo.prim_eq .pairWithEachOp B (pairWord hdr xsW) (encodeWordList paired)
    (by simp [evalPrim, xsW, paired])
    (by have hp := pairWord_length hdr xsW; nlinarith [hpW_le, hhdr_le, hNL] :
      (encodeWordList paired).length + (pairWord hdr xsW).length + 1 ≤ 20 * (L + 5) ^ 2))
    (fuel := 650 * (L + 5) ^ 5) (by omega)
  have hStep : ∀ w ∈ paired,
      ∃ x : Word, x ∈ xs ∧ w = pairWord hdr x ∧
      RunsTo
        (.ite (.seq (.prim .sndOp) isTowerLenProg)
          (.ite
            (.seq
              (.pair (.seq (.prim .sndOp) (.prim .lenUnaryOp)) (.seq (.prim .fstOp) (.prim .fstOp)))
              (.prim .eqPairOp))
            (.seq (.prim .fstOp) (.prim .sndOp))
            (.seq (.prim .sndOp) bruteForceLenProg))
          (.prim (.constOp [false])))
        B w (200 * (L + 5) ^ 3) [towerLang B x] := by
    intro w hw; simp only [paired, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩
    refine ⟨x, hx, rfl, ?_⟩
    let pw := pairWord hdr x
    have hpw_le : pw.length ≤ 5 * L + 5 := hp_mem pw (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hxl : x.length ≤ L := le_trans (hx_mem_le x hx) hNL
    have hrX := RunsTo.prim_eq .sndOp B pw x (by simp [evalPrim, pw])
      (by omega : x.length + pw.length + 1 ≤ 6 * L + 6)
    have hrH := RunsTo.prim_eq .fstOp B pw hdr (by simp [evalPrim, pw])
      (by omega : hdr.length + pw.length + 1 ≤ 8 * L + 8)
    have hrTX := hrX.seq ((isTowerLenProg_spec B x).mono
      (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega : x.length + 4 ≤ L + 4) 3)))
      (fuel := 100 * (L + 4) ^ 3 + 6 * L + 6) (by omega)
    by_cases htx : isTowerLen x.length = true
    · have hrLX := hrX.seq (RunsTo.prim_eq .lenUnaryOp B x (encodeNat x.length) (by simp [evalPrim])
        (by rw [encodeNat_length]; omega : (encodeNat x.length).length + x.length + 1 ≤ 2 * L + 1))
        (fuel := 10 * L + 10) (by omega)
      have hrQ := hrH.seq (RunsTo.prim_eq .fstOp B hdr qStar (by simp [evalPrim, hdr])
        (by have hq : qStar.length = b := encodeNat_length b; rw [hq]; omega :
          qStar.length + hdr.length + 1 ≤ 4 * L + 4))
        (fuel := 15 * L + 15) (by omega)
      have hrEq := (hrLX.pair hrQ (fuel := 30 * L + 30) (by
        have hp := pairWord_length (encodeNat x.length) qStar
        have hq : qStar.length = b := encodeNat_length b
        rw [encodeNat_length, hq] at hp; omega)).seq
        (RunsTo.prim_eq .eqPairOp B _ [decide (x.length = b)] (by
          have hinj : (encodeNat x.length = encodeNat b) ↔ (x.length = b) :=
            ⟨fun h => by simpa using congrArg decodeNat h, fun h => by rw [h]⟩
          simp [evalPrim, qStar, hinj]) le_rfl)
        (fuel := 40 * L + 40) (by
          have hp := pairWord_length (encodeNat x.length) qStar
          have hq : qStar.length = b := encodeNat_length b
          rw [encodeNat_length, hq] at hp; simp only [List.length_singleton]; omega)
      by_cases heqb : x.length = b
      · have hsame : towerLang B qStar = towerLang B x := by
          simp [towerLang, qStar, encodeNat_length, heqb]
        have hrAns := hrH.seq (RunsTo.prim_eq .sndOp B hdr ansW (by simp [evalPrim, hdr])
          (by simp [ansW]; omega : ansW.length + hdr.length + 1 ≤ 4 * L + 4))
          (fuel := 15 * L + 15) (by omega)
        dsimp only [ansW] at hrAns
        rw [hsame] at hrAns
        have hinner := RunsTo.ite_true hrEq (f := .seq (.prim .sndOp) bruteForceLenProg)
          (by simp [heqb]) hrAns (fuel := 60 * L + 60) (by omega)
        exact RunsTo.ite_true hrTX (by simp [htx]) hinner
          (fuel := 200 * (L + 5) ^ 3) (by nlinarith)
      · have hle_b : x.length ≤ b := (maxTowerLen_spec xs).1 x hx htx
        have hlt_b : x.length < b := by omega
        have hb_tower : isTowerLen b = true := (maxTowerLen_spec xs).2 (by omega)
        obtain ⟨t₁, ht₁⟩ := (isTowerLen_eq_true_iff x.length).mp htx
        obtain ⟨t₂, ht₂⟩ := (isTowerLen_eq_true_iff b).mp hb_tower
        have htlt : t₁ < t₂ := by
          by_contra hge
          have h1 : t₂ ≤ t₁ := by omega
          rcases Nat.eq_or_lt_of_le h1 with rfl | h2
          · omega
          · have := tower_strict_mono h2; omega
        have hpow : 2 ^ x.length ≤ L := by
          rw [ht₁]; exact le_trans (tower_pow_le htlt) (by rw [← ht₂]; omega)
        have hrBF := hrX.seq ((bruteForceLenProg_spec B x).mono (by
          have : 20 * 2 ^ x.length * (x.length + 2) + 20 ≤ 20 * L * (L + 2) + 20 := by
            nlinarith [hpow, hxl]
          exact this)) (fuel := 25 * (L + 5) ^ 2) (by nlinarith)
        exact RunsTo.ite_true hrTX (by simp [htx])
          (RunsTo.ite_false hrEq (by simp [heqb]) hrBF
            (fuel := 30 * (L + 5) ^ 2 + 50 * L + 50) (by nlinarith))
          (by nlinarith)
    · have htxF : isTowerLen x.length = false := by
        cases h : isTowerLen x.length <;> simp_all
      have hLfalse : towerLang B x = false := by
        apply Bool.eq_false_iff.mpr; intro htr
        simp only [towerLang, decide_eq_true_eq] at htr
        rcases htr with ⟨u, hulen, hBu⟩
        have ht := hSparse u hBu; rw [hulen, htxF] at ht; cases ht
      rw [hLfalse]
      exact RunsTo.ite_false hrTX (by simp [htxF])
        (RunsTo.prim_eq (.constOp [false]) B pw [false] rfl
          (by simp only [List.length_singleton]; omega : ([false] : Word).length + pw.length + 1 ≤ 6 * L + 7))
        (fuel := 200 * (L + 5) ^ 3) (by nlinarith)
  have hStepFn : ∀ w ∈ paired,
      RunsTo
        (.ite (.seq (.prim .sndOp) isTowerLenProg)
          (.ite
            (.seq
              (.pair (.seq (.prim .sndOp) (.prim .lenUnaryOp)) (.seq (.prim .fstOp) (.prim .fstOp)))
              (.prim .eqPairOp))
            (.seq (.prim .fstOp) (.prim .sndOp))
            (.seq (.prim .sndOp) bruteForceLenProg))
          (.prim (.constOp [false])))
        B w (200 * (L + 5) ^ 3) [towerLang B (match unpairWord w with | some (_, x) => x | none => [])] := by
    intro w hw
    obtain ⟨x, _, rfl, hrun⟩ := hStep w hw
    simpa using hrun
  let outBits := paired.map (fun w => [towerLang B (match unpairWord w with | some (_, x) => x | none => [])])
  have houtW_le : (encodeWordList outBits).length ≤ L * 4 + 1 := by
    have hu := encodeWordList_length_le_of_uniform outBits 1 (by
      intro w hw; simp only [outBits, List.mem_map] at hw; rcases hw with ⟨_, _, rfl⟩; simp)
    rw [show outBits.length = xs.length by simp [outBits, paired]] at hu
    exact le_trans hu (by nlinarith [hxs_len, hNL])
  have hrMap := RunsTo.mapList hStepFn (fuel := 250 * (L + 5) ^ 4) (by
    rw [show paired.length = xs.length by simp [paired]]
    have hmul : xs.length * (200 * (L + 5) ^ 3 + 1) ≤ (L + 5) * (201 * (L + 5) ^ 3) := by
      have hpos : 1 ≤ (L + 5) ^ 3 := Nat.pow_pos (by omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    have hpow4 : (L + 5) * (201 * (L + 5) ^ 3) = 201 * (L + 5) ^ 4 := by ring
    have h24 : (L + 5) ^ 2 ≤ (L + 5) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hi1 : 1 ≤ (L + 5) ^ 4 := Nat.pow_pos (by omega)
    have hpW2 : (encodeWordList paired).length ≤ 12 * (L + 5) ^ 2 := by nlinarith [hpW_le]
    have hoW2 : (encodeWordList outBits).length ≤ (L + 5) ^ 2 := by nlinarith [houtW_le]
    dsimp only [outBits] at hoW2
    omega)
  have hmapEq : outBits.map (fun w => w.headD false) = xs.map (towerLang B) := by
    simp [outBits, paired, List.map_map, Function.comp_def]
  have hrHB := RunsTo.prim_eq .listHeadBitsOp B (encodeWordList outBits) (xs.map (towerLang B))
    (by simp only [evalPrim, decodeWordList_encodeWordList, hmapEq]) (by
      rw [List.length_map]; nlinarith [houtW_le, hxs_len, hNL] :
        (xs.map (towerLang B)).length + (encodeWordList outBits).length + 1 ≤ 10 * (L + 5))
  exact hrPWE.seq (hrMap.seq hrHB le_rfl) (fuel := 1000 * (L + 5) ^ 5) (by omega)

/-- **Tower-Sparse Bounded-Information Separation
(`bft97_tower_sparse_oracle_and_bounded_info_separation`):**
There exists a tower-sparse Boolean oracle `B` (having at most one witness word per tower length
`tower t`, and zero witnesses at all non-tower lengths) whose canonical length-existential language
`L_B := towerLang B` simultaneously satisfies:
1. `L_B ∈ NP^B` (in fact `UP^B`, with a unique witness at every occupied tower length);
2. `L_B ∉ P^B`, and therefore `¬ H1Oracle B` (`P^B ≠ NP^B`);
3. `L_B ∈ P^B-sel` (via `selectTowerProg`);
4. `L_B ∈ P^B-mc(2)` (via `bft97_inPSelective_implies_inPMc2`);
5. **1-Query Parallel Collapse on `L_B`:** deterministic polynomial-time `OracleProg`s
   `Pre` (`preCollapseTowerProg`) and `Post` (`postCollapseTowerProg`) map any list `xs : List Word`
   to a single query word `q*` and recover the entire membership vector `xs.map L_B` from
   `(xs, [L_B q*])`.

*Honest Scope Note:* Clauses (3)–(5) establish `P^B-sel`, `P^B-mc(2)`, and 1-query parallel collapse
specifically for the sparse existential language `L_B = towerLang B`, demonstrating that an `NP^B`
language can lie outside `P^B` while still possessing sharp bounded-information structure. This
does **not** claim `SAT^B ∈ P^B-mc(2)` (which would collapse `P^B = NP^B` by Ogihara's pruning
boundary formalized below). -/
theorem bft97_tower_sparse_oracle_and_bounded_info_separation :
    ∃ B : Oracle,
      (∀ q : Word, B q = true → isTowerLen q.length = true) ∧
      (∀ q₁ q₂ : Word, q₁.length = q₂.length → B q₁ = true → B q₂ = true → q₁ = q₂) ∧
      InNPOracle B (towerLang B) ∧
      ¬ InPOracle B (towerLang B) ∧
      ¬ H1Oracle B ∧
      InPSelectiveOracle B (towerLang B) ∧
      InPMcConstOracle B 2 (towerLang B) ∧
      ∃ (Pre Post : OracleProg) (c₁ k₁ c₂ k₂ : Nat), ∀ xs : List Word,
        let xsW := encodeWordList xs
        ∃ rPre : RunOut,
          Pre.run B xsW (c₁ * (xsW.length + 1) ^ k₁) = some rPre ∧
          let inp := pairWord xsW [towerLang B rPre.output]
          ∃ rPost : RunOut,
            Post.run B inp (c₂ * (inp.length + 1) ^ k₂) = some rPost ∧
            rPost.output = xs.map (towerLang B) := by
  have hsurj := exists_surjective_nat (OracleProg × Nat × Nat)
  let enumP : Nat → OracleProg × Nat × Nat := Classical.choose hsurj
  have henumP : Function.Surjective enumP := Classical.choose_spec hsurj
  let step : Nat → Oracle × Nat → Oracle × Nat := fun s st =>
    let p := enumP s
    let h := stageTowerDiagStep st.1 st.2 p.1 p.2.1 p.2.2
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  let state : Nat → Oracle × Nat := fun s => Nat.rec (fun _ => false, 0) step s
  have hstep_spec : ∀ s : Nat,
      (state s).2 < (state (s + 1)).2 ∧
      (∀ q : Word, q.length ≤ (state s).2 → (state (s + 1)).1 q = (state s).1 q) ∧
      (∀ q : Word, (state s).2 < q.length → (state (s + 1)).1 q = true →
        isTowerLen q.length = true) ∧
      (∀ q₁ q₂ : Word, (state s).2 < q₁.length → q₁.length = q₂.length →
        (state (s + 1)).1 q₁ = true → (state (s + 1)).1 q₂ = true → q₁ = q₂) := by
    intro s
    have hs := Classical.choose_spec (Classical.choose_spec
      (stageTowerDiagStep (state s).1 (state s).2 (enumP s).1 (enumP s).2.1 (enumP s).2.2))
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hstate_inv : ∀ s : Nat,
      (∀ q : Word, (state s).1 q = true → isTowerLen q.length = true) ∧
      (∀ q₁ q₂ : Word, q₁.length = q₂.length →
        (state s).1 q₁ = true → (state s).1 q₂ = true → q₁ = q₂) := by
    intro s; induction s with
    | zero => exact ⟨fun _ h => (by cases h), fun _ _ _ h _ => (by cases h)⟩
    | succ s ih =>
        constructor
        · intro q hq
          by_cases hle : q.length ≤ (state s).2
          · rw [(hstep_spec s).2.1 q hle] at hq; exact ih.1 q hq
          · exact (hstep_spec s).2.2.1 q (by omega) hq
        · intro q₁ q₂ hlen h1 h2
          by_cases hle : q₁.length ≤ (state s).2
          · rw [(hstep_spec s).2.1 q₁ hle] at h1
            rw [(hstep_spec s).2.1 q₂ (by omega)] at h2
            exact ih.2 q₁ q₂ hlen h1 h2
          · exact (hstep_spec s).2.2.2 q₁ q₂ (by omega) hlen h1 h2
  let B : Oracle := fun q => (state q.length).1 q
  have hB_agree := oracleDiagLimit state (fun s => ⟨(hstep_spec s).1, (hstep_spec s).2.1⟩)
  have hSparse : ∀ q : Word, B q = true → isTowerLen q.length = true :=
    fun q hq => (hstate_inv q.length).1 q hq
  have hUniq : ∀ q₁ q₂ : Word, q₁.length = q₂.length → B q₁ = true → B q₂ = true → q₁ = q₂ := by
    intro q₁ q₂ hlen h1 h2
    have h2' : (state q₁.length).1 q₂ = true := by rw [hlen]; exact h2
    exact (hstate_inv q₁.length).2 q₁ q₂ hlen h1 h2'
  have hInNP : InNPOracle B (towerLang B) := by
    let V : OracleProg :=
      .ite
        (.seq
          (.pair (.seq (.prim .fstOp) (.prim .lenUnaryOp)) (.seq (.prim .sndOp) (.prim .lenUnaryOp)))
          (.prim .eqPairOp))
        (.seq (.prim .sndOp) .oracleQuery)
        (.prim (.constOp [false]))
    have hV_eq : ∀ x w : Word, w.length = x.length →
        RunsTo V B (pairWord x w) (40 * (x.length + 1) ^ 1) [B w] := by
      intro x w hlen
      let inp := pairWord x w
      have hinp : inp.length = 3 * x.length + 1 := by
        have hp := pairWord_length x w; change inp.length = _ at hp; omega
      have hrF := RunsTo.prim_eq .fstOp B inp x (by simp [evalPrim, inp])
        (by omega : x.length + inp.length + 1 ≤ 4 * x.length + 2)
      have hrS := RunsTo.prim_eq .sndOp B inp w (by simp [evalPrim, inp])
        (by omega : w.length + inp.length + 1 ≤ 4 * x.length + 2)
      have hrLX := hrF.seq (RunsTo.prim_eq .lenUnaryOp B x (encodeNat x.length) (by simp [evalPrim])
        (by rw [encodeNat_length]; omega : (encodeNat x.length).length + x.length + 1 ≤ 2 * x.length + 1))
        (fuel := 6 * x.length + 3) (by omega)
      have hrLW := hrS.seq (RunsTo.prim_eq .lenUnaryOp B w (encodeNat w.length) (by simp [evalPrim])
        (by rw [encodeNat_length]; omega : (encodeNat w.length).length + w.length + 1 ≤ 2 * x.length + 1))
        (fuel := 6 * x.length + 3) (by omega)
      have hrEq := (hrLX.pair hrLW (fuel := 16 * x.length + 10) (by
        have hp := pairWord_length (encodeNat x.length) (encodeNat w.length)
        rw [encodeNat_length, encodeNat_length] at hp; omega)).seq
        (RunsTo.prim_eq .eqPairOp B _ [true] (by simp [evalPrim, hlen]) le_rfl)
        (fuel := 20 * x.length + 15) (by
          have hp := pairWord_length (encodeNat x.length) (encodeNat w.length)
          rw [encodeNat_length, encodeNat_length] at hp; simp only [List.length_singleton]; omega)
      have hrO : RunsTo .oracleQuery B w (w.length + 1) [B w] :=
        ⟨⟨[B w], 0, [w]⟩, by simp [OracleProg.run], rfl⟩
      have hrQ : RunsTo (.seq (.prim .sndOp) .oracleQuery) B inp (5 * x.length + 3) [B w] :=
        hrS.seq hrO (by omega)
      exact RunsTo.ite_true hrEq rfl hrQ (fuel := 40 * (x.length + 1) ^ 1) (by simp only [pow_one]; omega)
    refine ⟨V, 40, 1, 1, 1, fun x => ?_⟩
    simp only [towerLang, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hulen, hBu⟩
      refine ⟨u, by nlinarith, ?_⟩
      obtain ⟨r, hr, ho⟩ := hV_eq x u hulen
      exact ⟨r, hr, by rw [ho, hBu]⟩
    · rintro ⟨w, _, r, hr, hro⟩
      by_cases hlen : w.length = x.length
      · obtain ⟨r', hr', ho'⟩ := hV_eq x w hlen
        rw [hr'] at hr; simp only [Option.some.injEq] at hr; subst hr
        rw [ho'] at hro; simp only [List.cons.injEq, and_true] at hro
        exact ⟨w, hlen, hro⟩
      · exfalso
        let inp := pairWord x w
        have hne : encodeNat x.length ≠ encodeNat w.length := fun h => by
          have := congrArg decodeNat h; simp at this; omega
        have hrF := RunsTo.prim_eq .fstOp B inp x (by simp [evalPrim, inp]) le_rfl
        have hrS := RunsTo.prim_eq .sndOp B inp w (by simp [evalPrim, inp]) le_rfl
        have hrLX := hrF.seq (RunsTo.prim_eq .lenUnaryOp B x (encodeNat x.length) (by simp [evalPrim]) le_rfl) le_rfl
        have hrLW := hrS.seq (RunsTo.prim_eq .lenUnaryOp B w (encodeNat w.length) (by simp [evalPrim]) le_rfl) le_rfl
        have hrEq := (hrLX.pair hrLW le_rfl).seq
          (RunsTo.prim_eq .eqPairOp B _ [false] (by simp [evalPrim, hne]) le_rfl) le_rfl
        obtain ⟨r', hr', ho'⟩ := RunsTo.ite_false hrEq rfl
          (RunsTo.prim_eq (.constOp [false]) B inp [false] rfl le_rfl) le_rfl
        obtain ⟨rm1, hrm1, hom1, _⟩ := OracleProg.run_fuel_mono (Nat.le_max_left _ _) hr
        obtain ⟨rm2, hrm2, hom2, _⟩ := OracleProg.run_fuel_mono (Nat.le_max_right _ _) hr'
        rw [hrm1] at hrm2; simp only [Option.some.injEq] at hrm2; subst hrm2
        rw [hom1, hro] at hom2; rw [ho'] at hom2; cases hom2
  have hNotInP : ¬ InPOracle B (towerLang B) := by
    rintro ⟨P, c, k, hP⟩
    obtain ⟨s, hs⟩ := henumP (P, c, k)
    have hsp := Classical.choose_spec (Classical.choose_spec
      (stageTowerDiagStep (state s).1 (state s).2 (enumP s).1 (enumP s).2.1 (enumP s).2.2))
    obtain ⟨x, hdiag⟩ := hsp.2.2.2.2
    have hagree := hB_agree (s + 1)
    change ∀ q : Word, q.length ≤ (step s (state s)).2 → B q = (step s (state s)).1 q at hagree
    have hnot := hdiag B hagree
    rw [hs] at hnot
    exact hnot (hP x)
  have hNotH1 : ¬ H1Oracle B := fun h1 => hNotInP (h1 (towerLang B) hInNP)
  have hPSel : InPSelectiveOracle B (towerLang B) := by
    refine ⟨selectTowerProg, 500 * 4 ^ 3, 3, fun x y => ?_⟩
    obtain ⟨r, hr, hxy, hsel⟩ := selectTowerProg_spec B hSparse x y
    have hle : 500 * ((pairWord x y).length + 4) ^ 3 ≤
        500 * 4 ^ 3 * ((pairWord x y).length + 1) ^ 3 := by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left 500 (Nat.pow_le_pow_left (by omega) 3)
    obtain ⟨r', hr', ho', _⟩ := OracleProg.run_fuel_mono hle hr
    exact ⟨r', hr', by rw [ho']; exact hxy, fun h => by rw [ho']; exact hsel h⟩
  have hPMc2 : InPMcConstOracle B 2 (towerLang B) :=
    bft97_inPSelective_implies_inPMc2 B (towerLang B) hPSel
  refine ⟨B, hSparse, hUniq, hInNP, hNotInP, hNotH1, hPSel, hPMc2,
    preCollapseTowerProg, postCollapseTowerProg, 600 * 5 ^ 5, 5, 1000 * 5 ^ 5, 5, fun xs => ?_⟩
  let xsW := encodeWordList xs
  have hPre_le : 600 * (xsW.length + 5) ^ 5 ≤ 600 * 5 ^ 5 * (xsW.length + 1) ^ 5 := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left (by omega) 5)
  obtain ⟨rPre, hrPre, hoPre⟩ := (preCollapseTowerProg_spec B xs).mono hPre_le
  refine ⟨rPre, hrPre, ?_⟩
  rw [hoPre]
  let inp := pairWord xsW [towerLang B (encodeNat (maxTowerLen xs))]
  have hPost_le : 1000 * (inp.length + 5) ^ 5 ≤ 1000 * 5 ^ 5 * (inp.length + 1) ^ 5 := by
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (by omega) 5)
  obtain ⟨rPost, hrPost, hoPost⟩ := (postCollapseTowerProg_spec B hSparse xs).mono hPost_le
  exact ⟨rPost, hrPost, hoPost⟩

/-! ## Section 2: Quantitative Sharpness, Ogihara Boundary, & Executable Witnesses

This section establishes the sharp structural boundaries underlying the BFT97 implication DAG:
1. **Ogihara's OR-Pruning Lemma & `c < 1` vs `c ≥ 1` Boundary:** Eliminating one vector in
   `{0, 1}^k` from `k` bit-position `OR`-combinations of `2^k` formulas safely deletes one formula
   without changing the disjunction; this self-referential frontier remains polynomial iff `c < 1`.
2. **Sauer–Shelah Tightness:** The all-`true` `k`-exclusion table realizes the exact Hamming ball
   `{v ∈ {0, 1}^M | hammingWeight v < k}` with cardinality strictly equal to `sauerBound M k`.
3. **Weight-Guided Search Sharpness:** Without Phase-1 exact Hamming-weight filtering, `subsetSatCNF`
   cannot reject the all-`false` vector `0^m` even when `v* = 1^m` lies in the other half.
4. **Executable `decide` Witnesses:** Concrete verified instances for `M = 4, k = 2` Sauer–Shelah
   and `m = 3` weight-guided search. -/

/-- Decodes a `k`-bit Boolean vector `v : Fin k → Bool` into the integer index `< 2 ^ k` whose
binary expansion is `v`. -/
def bitVecToNat : (k : Nat) → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, v => (if v ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) + 2 * bitVecToNat k (fun j => v j.succ)

/-- `bitVecToNat k v` is strictly less than `2 ^ k`. -/
theorem bitVecToNat_lt (k : Nat) (v : Fin k → Bool) : bitVecToNat k v < 2 ^ k := by
  induction k with
  | zero => simp [bitVecToNat]
  | succ k ih =>
      simp only [bitVecToNat, pow_succ]
      have h := ih (fun j => v j.succ)
      split <;> omega

/-- Bit `j` of `bitVecToNat k v` equals `v j`. -/
theorem bitVecToNat_testBit (k : Nat) (v : Fin k → Bool) (j : Fin k) :
    (bitVecToNat k v).testBit j.val = v j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
      cases hj : j.val with
      | zero =>
          have hjeq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj
          subst hjeq
          simp only [bitVecToNat, Nat.testBit_zero]
          cases h0 : v ⟨0, Nat.zero_lt_succ k⟩ <;> simp
      | succ m =>
          have hjeq : j = (⟨m, by omega⟩ : Fin k).succ := Fin.ext hj
          rw [hjeq]
          simp only [bitVecToNat, Nat.testBit_succ]
          have hdiv : ((if v ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0) +
              2 * bitVecToNat k (fun i => v i.succ)) / 2 = bitVecToNat k (fun i => v i.succ) := by
            split <;> omega
          rw [hdiv]
          exact ih (fun i => v i.succ) ⟨m, by omega⟩

/-- **Ogihara's OR-Pruning Lemma (`ogihara_or_pruning_lemma`, Ogihara 1995):**
Given `2^k` Boolean truth values `φ : Fin (2 ^ k) → Bool` and the `k` bit-position `OR`s
`ψ_j := ∃ i, i.testBit j ∧ φ i`, any forbidden truth vector `v : Fin k → Bool` with
`(fun j => ψ_j) ≠ v` identifies an index `i* = bitVecToNat k v` that can be safely deleted from
the disjunction without changing `∃ i, φ i = true`. -/
theorem ogihara_or_pruning_lemma (k : Nat) (φ : Fin (2 ^ k) → Bool) (v : Fin k → Bool)
    (hforb : (fun j : Fin k => decide (∃ i : Fin (2 ^ k), i.val.testBit j.val = true ∧ φ i = true)) ≠ v) :
    let iStar : Fin (2 ^ k) := ⟨bitVecToNat k v, bitVecToNat_lt k v⟩
    (∃ i : Fin (2 ^ k), φ i = true) ↔ (∃ i : Fin (2 ^ k), i ≠ iStar ∧ φ i = true) := by
  dsimp only
  let iStar : Fin (2 ^ k) := ⟨bitVecToNat k v, bitVecToNat_lt k v⟩
  constructor
  · rintro ⟨i0, hi0⟩
    by_contra hnone
    push Not at hnone
    have hall : ∀ i : Fin (2 ^ k), i ≠ iStar → φ i = false := by
      intro i hne
      cases h : φ i
      · rfl
      · exfalso; exact hnone i hne h
    have hiStar : φ iStar = true := by
      by_cases h0 : i0 = iStar
      · rw [← h0]; exact hi0
      · rw [hall i0 h0] at hi0; cases hi0
    apply hforb
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hbit, hφ⟩
      have hieq : i = iStar := by
        by_contra hne; rw [hall i hne] at hφ; cases hφ
      subst hieq
      simpa [iStar, bitVecToNat_testBit] using hbit
    · intro hvj
      refine ⟨iStar, ?_, hiStar⟩
      simpa [iStar, bitVecToNat_testBit] using hvj
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩

/-- **Ogihara's Sharp `c < 1` vs `c ≥ 1` Threshold (`ogihara_c_lt_one_vs_ge_one_boundary`):**
Let `c = p / q` (`q ≥ 1`) be the logarithmic approximability slope in `SAT ∈ P-mc(c log N)` applied
to a `2^k`-frontier of size `N = C * n * 2^k` (`C ≥ 1`, `n ≥ 2`):
- **Subcritical (`p < q`, i.e., `c < 1`):** There exists a polynomial exponent `D` (depending only
  on `p, q, C`) and threshold `n0` such that for every `n ≥ n0`, choosing `k = D * (Nat.log 2 n + 1)`
  keeps `2 ^ k` polynomially bounded (`2 ^ k ≤ (2 * n) ^ D`) while strictly satisfying the
  self-pruning condition `p * Nat.log 2 (C * n * 2 ^ k) < q * k`.
- **Critical / Supercritical (`q ≤ p`, i.e., `c ≥ 1`):** For **every** `k : Nat`, `n ≥ 2`, and
  `C ≥ 1`, the self-pruning inequality fails (`q * k < p * Nat.log 2 (C * n * 2 ^ k)`), so
  exponential blowup blocks Ogihara pruning at and above `c = 1`. -/
theorem ogihara_c_lt_one_vs_ge_one_boundary :
    (∀ p q C : Nat, 1 ≤ q → p < q → 1 ≤ C →
      ∃ D n0 : Nat, ∀ n : Nat, n0 ≤ n →
        let k := D * (Nat.log 2 n + 1)
        2 ^ k ≤ (2 * n) ^ D ∧ p * Nat.log 2 (C * n * 2 ^ k) < q * k) ∧
    (∀ p q C n k : Nat, 1 ≤ q → q ≤ p → 1 ≤ C → 2 ≤ n →
      q * k < p * Nat.log 2 (C * n * 2 ^ k)) := by
  constructor
  · intro p q C hq hpq hC
    let D := p * (Nat.log 2 C + 3) + 1
    refine ⟨D, 2, fun n hn => ?_⟩
    dsimp only
    let L := Nat.log 2 n + 1
    let k := D * L
    have hL1 : 1 ≤ L := by omega
    have hpow2L : 2 ^ L ≤ 2 * n := by
      have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      change 2 ^ (Nat.log 2 n + 1) ≤ 2 * n
      rw [pow_succ]; omega
    have hpoly : 2 ^ k ≤ (2 * n) ^ D := by
      calc 2 ^ k = 2 ^ (L * D) := by rw [Nat.mul_comm]
        _ = (2 ^ L) ^ D := pow_mul 2 L D
        _ ≤ (2 * n) ^ D := Nat.pow_le_pow_left hpow2L D
    have hCpow : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by omega) C
    have hnpow : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) n
    have hprod_lt : C * n * 2 ^ k < 2 ^ (Nat.log 2 C + 1 + L + k) := by
      have h1 : C * n < 2 ^ (Nat.log 2 C + 1) * 2 ^ L :=
        Nat.mul_lt_mul'' hCpow hnpow
      have h2 : C * n * 2 ^ k < (2 ^ (Nat.log 2 C + 1) * 2 ^ L) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
      simpa [pow_add, Nat.mul_assoc] using h2
    have hlog_le : Nat.log 2 (C * n * 2 ^ k) ≤ Nat.log 2 C + 1 + L + k := by
      have hlt : Nat.log 2 (C * n * 2 ^ k) < Nat.log 2 C + 1 + L + k :=
        Nat.log_lt_of_lt_pow (by positivity) hprod_lt
      omega
    have hstrict : p * (Nat.log 2 C + 1 + L + k) < q * k := by
      have hdiff : p + 1 ≤ q := hpq
      have hqk : (p + 1) * k ≤ q * k := Nat.mul_le_mul_right k hdiff
      have hpk : p * (Nat.log 2 C + 1 + L) < k := by
        have h1 : p * (Nat.log 2 C + 1 + L) ≤ p * ((Nat.log 2 C + 2) * L) := by
          apply Nat.mul_le_mul_left
          nlinarith [hL1]
        have h2 : p * ((Nat.log 2 C + 2) * L) < D * L := by
          dsimp only [D]; nlinarith [hL1]
        exact lt_of_le_of_lt h1 h2
      nlinarith
    exact ⟨hpoly, lt_of_le_of_lt (Nat.mul_le_mul_left p hlog_le) hstrict⟩
  · intro p q C n k hq hqp hC hn
    have hge : 2 ^ (k + 1) ≤ C * n * 2 ^ k := by
      rw [pow_succ']
      have h2 : 2 ≤ C * n := by nlinarith
      exact Nat.mul_le_mul_right (2 ^ k) h2
    have hlog : k + 1 ≤ Nat.log 2 (C * n * 2 ^ k) :=
      Nat.le_log_of_pow_le (by omega) hge
    nlinarith

/-- All-`true` exclusion function assigning `List.replicate idx.length true` to each index tuple. -/
def allTrueExcl (idx : List Nat) : Word := List.replicate idx.length true

/-- Appending a single bit `b` adds `1` to `hammingWeight u` when `b = true` and `0` otherwise. -/
theorem hammingWeight_append_singleton (u : Word) (b : Bool) :
    hammingWeight (u ++ [b]) = hammingWeight u + (if b then 1 else 0) := by
  cases b <;> simp [hammingWeight, List.count_append]

/-- Membership of `v` in `sauerEnum M k allTrueExcl` is exact: `v.length = M ∧ hammingWeight v < k`. -/
theorem mem_sauerEnum_allTrueExcl_iff (M k : Nat) (v : Word) :
    v ∈ sauerEnum M k allTrueExcl ↔ v.length = M ∧ hammingWeight v < k := by
  induction M generalizing k v with
  | zero =>
      cases k with
      | zero => simp [sauerEnum]
      | succ k =>
          simp only [sauerEnum, List.mem_singleton]
          constructor
          · rintro rfl; simp [hammingWeight]
          · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ M ih =>
      cases k with
      | zero => simp [sauerEnum]
      | succ k =>
          have hFalse : ∀ u : Word, consistentWithLast M k allTrueExcl u false = true := by
            intro u
            simp only [consistentWithLast, List.all_eq_true, decide_eq_true_eq]
            intro idx _ heq
            have hlast := congrArg List.getLast? heq
            simp [allTrueExcl, List.getLast?_replicate] at hlast
          have hTrue : ∀ u : Word, u.length = M →
              (consistentWithLast M k allTrueExcl u true = true ↔ hammingWeight u < k) := by
            intro u hu
            simp only [consistentWithLast, List.all_eq_true, decide_eq_true_eq]
            have hExTuple : ∀ (m : Nat) (w : Word) (r : Nat), w.length = m →
                ((∃ idx ∈ increasingTuples m r, idx.map (fun i => w.getD i false) =
                  List.replicate r true) ↔ r ≤ hammingWeight w) := by
              intro m; induction m with
              | zero =>
                  intro w r hw
                  have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
                  subst hnil
                  cases r with
                  | zero => simp [increasingTuples, hammingWeight]
                  | succ r => simp [increasingTuples, hammingWeight]
              | succ m ihm =>
                  intro w r hw
                  obtain ⟨w', b, rfl⟩ : ∃ w' b, w = w' ++ [b] := by
                    cases hrev : w.reverse with
                    | nil => simp [List.reverse_eq_nil_iff] at hrev; subst hrev; simp at hw
                    | cons b rest =>
                        refine ⟨rest.reverse, b, ?_⟩
                        have := congrArg List.reverse hrev
                        simpa using this
                  have hw' : w'.length = m := by simp at hw; omega
                  have hwt : hammingWeight (w' ++ [b]) = hammingWeight w' + (if b then 1 else 0) :=
                    hammingWeight_append_singleton w' b
                  have hget_lt : ∀ i, i < m → (w' ++ [b]).getD i false = w'.getD i false := by
                    intro i hi
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < w'.length)]
                  have hget_m : (w' ++ [b]).getD m false = b := by
                    simp [List.getD_eq_getElem?_getD, hw']
                  cases r with
                  | zero => simp [increasingTuples, hammingWeight]
                  | succ r =>
                      simp only [increasingTuples, List.mem_append, List.mem_map]
                      constructor
                      · rintro ⟨idx, hmem | ⟨idx', hmem', rfl⟩, hmap⟩
                        · have hsub : ∀ i ∈ idx, i < m := fun i hi =>
                            mem_increasingTuples_lt hmem i hi
                          have hmap' : idx.map (fun i => w'.getD i false) = List.replicate (r + 1) true := by
                            rw [← hmap]; apply List.map_congr_left
                            intro i hi; exact (hget_lt i (hsub i hi)).symm
                          have hle := (ihm w' (r + 1) hw').mp ⟨idx, hmem, hmap'⟩
                          rw [hwt]; omega
                        · have hsub : ∀ i ∈ idx', i < m := fun i hi =>
                            mem_increasingTuples_lt hmem' i hi
                          have hlen' : idx'.length = r := mem_increasingTuples_length hmem'
                          simp only [List.map_append, List.map_singleton, hget_m] at hmap
                          have hrep : List.replicate (r + 1) true = List.replicate r true ++ [true] := by
                            rw [List.replicate_succ']
                          rw [hrep] at hmap
                          have hpair := List.append_inj hmap (by simp [hlen'])
                          have hb : b = true := by simpa using hpair.2
                          have hmap' : idx'.map (fun i => w'.getD i false) = List.replicate r true := by
                            rw [← hpair.1]; apply List.map_congr_left
                            intro i hi; exact (hget_lt i (hsub i hi)).symm
                          have hle := (ihm w' r hw').mp ⟨idx', hmem', hmap'⟩
                          rw [hwt, hb]; simp; omega
                      · intro hle
                        by_cases hb : b = true
                        · subst hb; rw [hwt] at hle; simp at hle
                          obtain ⟨idx', hmem', hmap'⟩ := (ihm w' r hw').mpr (by omega)
                          refine ⟨idx' ++ [m], Or.inr ⟨idx', hmem', rfl⟩, ?_⟩
                          simp only [List.map_append, List.map_singleton, hget_m]
                          rw [List.replicate_succ']
                          congr 1
                          rw [← hmap']; apply List.map_congr_left
                          intro i hi; exact hget_lt i (mem_increasingTuples_lt hmem' i hi)
                        · have hbF : b = false := by cases b <;> simp_all
                          subst hbF; rw [hwt] at hle; simp at hle
                          obtain ⟨idx, hmem, hmap⟩ := (ihm w' (r + 1) hw').mpr hle
                          refine ⟨idx, Or.inl hmem, ?_⟩
                          rw [← hmap]; apply List.map_congr_left
                          intro i hi; exact hget_lt i (mem_increasingTuples_lt hmem i hi)
            constructor
            · intro hall
              by_contra hge
              obtain ⟨idx, hmem, hmap⟩ := (hExTuple M u k hu).mpr (by omega)
              apply hall idx hmem
              have hlen : idx.length = k := mem_increasingTuples_length hmem
              simp only [allTrueExcl, List.length_append, List.length_singleton, hlen]
              rw [hmap, List.replicate_succ']
            · intro hlt idx hmem heq
              have hlen : idx.length = k := mem_increasingTuples_length hmem
              simp only [allTrueExcl, List.length_append, List.length_singleton, hlen] at heq
              rw [List.replicate_succ'] at heq
              have hmap := (List.append_inj heq (by simp [hlen])).1
              have hge := (hExTuple M u k hu).mp ⟨idx, hmem, hmap⟩
              omega
          simp only [sauerEnum, List.mem_flatMap, List.mem_append]
          constructor
          · rintro ⟨u, hu, hbr⟩
            obtain ⟨hulen, huwt⟩ := (ih (k + 1) u).mp hu
            rw [hFalse u] at hbr
            rcases hbr with h0 | h1
            · simp only [↓reduceIte, List.mem_singleton] at h0; subst h0
              exact ⟨by simp [hulen], by rw [hammingWeight_append_singleton]; simpa using huwt⟩
            · split at h1
              · rename_i hct
                simp only [List.mem_singleton] at h1; subst h1
                have hw' := (hTrue u hulen).mp hct
                exact ⟨by simp [hulen], by rw [hammingWeight_append_singleton]; simp; omega⟩
              · cases h1
          · rintro ⟨hvlen, hvwt⟩
            obtain ⟨u, b, rfl⟩ : ∃ u b, v = u ++ [b] := by
              cases hrev : v.reverse with
              | nil => simp [List.reverse_eq_nil_iff] at hrev; subst hrev; simp at hvlen
              | cons b rest =>
                  refine ⟨rest.reverse, b, ?_⟩
                  have := congrArg List.reverse hrev; simpa using this
            have hulen : u.length = M := by simp at hvlen; omega
            have hwt : hammingWeight (u ++ [b]) = hammingWeight u + (if b then 1 else 0) :=
              hammingWeight_append_singleton u b
            have huMem : u ∈ sauerEnum M (k + 1) allTrueExcl :=
              (ih (k + 1) u).mpr ⟨hulen, by rw [hwt] at hvwt; split at hvwt <;> omega⟩
            refine ⟨u, huMem, ?_⟩
            cases b with
            | false => left; simp [hFalse u]
            | true =>
                right
                have hct : consistentWithLast M k allTrueExcl u true = true :=
                  (hTrue u hulen).mpr (by rw [hwt] at hvwt; simp at hvwt; omega)
                simp [hct]

/-- **Sauer–Shelah Tightness (`sauer_shelah_tight_hamming_ball`):**
For every `M k : Nat`, `sauerEnum M k allTrueExcl` achieves exact cardinality `sauerBound M k`,
showing that the constructive Sauer–Shelah upper bound `sauerEnum_length_le` is tight on every
dimension `M` and arity `k`. -/
theorem sauer_shelah_tight_hamming_ball (M k : Nat) :
    (sauerEnum M k allTrueExcl).length = sauerBound M k := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => simp [sauerEnum, sauerBound]
      | succ k =>
          simp only [sauerEnum, List.length_singleton, sauerBound, Finset.sum_range_succ']
          have h0 : ∑ x ∈ Finset.range k, Nat.choose 0 (x + 1) = 0 :=
            Finset.sum_eq_zero (fun x _ => Nat.choose_zero_succ x)
          rw [h0]; simp
  | succ M ih =>
      cases k with
      | zero => simp [sauerEnum, sauerBound]
      | succ k =>
          rw [sauerBound_succ_succ, ← ih (k + 1), ← ih k]
          simp only [sauerEnum, List.length_flatMap]
          have hFalse : ∀ u : Word, consistentWithLast M k allTrueExcl u false = true := by
            intro u
            simp only [consistentWithLast, List.all_eq_true, decide_eq_true_eq]
            intro idx _ heq
            have hlast := congrArg List.getLast? heq
            simp [allTrueExcl, List.getLast?_replicate] at hlast
          have hsum : (List.map (fun v =>
              ((if consistentWithLast M k allTrueExcl v false = true then [v ++ [false]] else []) ++
               (if consistentWithLast M k allTrueExcl v true = true then [v ++ [true]] else [])).length)
              (sauerEnum M (k + 1) allTrueExcl)).sum =
              (sauerEnum M (k + 1) allTrueExcl).length +
              ((sauerEnum M (k + 1) allTrueExcl).filter
                (fun v => consistentWithLast M k allTrueExcl v true)).length := by
            clear ih
            induction (sauerEnum M (k + 1) allTrueExcl) with
            | nil => simp
            | cons v vs ihv =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                rw [hFalse v, ihv]
                cases hct : consistentWithLast M k allTrueExcl v true <;> simp <;> omega
          rw [hsum]
          congr 1
          have hfin : ((sauerEnum M (k + 1) allTrueExcl).filter
              (fun v => consistentWithLast M k allTrueExcl v true)).toFinset =
              (sauerEnum M k allTrueExcl).toFinset := by
            ext v
            simp only [List.mem_toFinset, List.mem_filter, mem_sauerEnum_allTrueExcl_iff]
            constructor
            · rintro ⟨⟨hvlen, hvwt1⟩, hct⟩
              have hvmem : v ++ [true] ∈ sauerEnum (M + 1) (k + 1) allTrueExcl := by
                simp only [sauerEnum, List.mem_flatMap]
                exact ⟨v, (mem_sauerEnum_allTrueExcl_iff M (k + 1) v).mpr ⟨hvlen, hvwt1⟩,
                  by simp [hFalse v, hct]⟩
              have hwt := ((mem_sauerEnum_allTrueExcl_iff (M + 1) (k + 1) (v ++ [true])).mp hvmem).2
              rw [hammingWeight_append_singleton] at hwt
              simp only [↓reduceIte] at hwt
              exact ⟨hvlen, by omega⟩
            · rintro ⟨hvlen, hvwt⟩
              refine ⟨⟨hvlen, by omega⟩, ?_⟩
              have hvmem : v ++ [true] ∈ sauerEnum (M + 1) (k + 1) allTrueExcl :=
                (mem_sauerEnum_allTrueExcl_iff (M + 1) (k + 1) (v ++ [true])).mpr
                  ⟨by simp [hvlen], by rw [hammingWeight_append_singleton]; simp; omega⟩
              simp only [sauerEnum, List.mem_flatMap, List.mem_append] at hvmem
              rcases hvmem with ⟨u, _, hbr⟩
              rw [hFalse u] at hbr
              rcases hbr with h0 | h1
              · simp only [↓reduceIte, List.mem_singleton] at h0
                have := congrArg List.getLast? h0; simp at this
              · split at h1
                · rename_i hct
                  simp only [List.mem_singleton] at h1
                  have hueq : u = v := (List.append_cancel_right h1).symm
                  rw [← hueq]; exact hct
                · cases h1
          have hcard := congrArg Finset.card hfin
          rw [List.toFinset_card_of_nodup ((sauerEnum_nodup M (k + 1) allTrueExcl).filter _),
            List.toFinset_card_of_nodup (sauerEnum_nodup M k allTrueExcl)] at hcard
          exact hcard

/-- **Weight-Guided Search Sharpness (`weight_guided_search_sharpness_zero_vec`):**
Without Phase-1 exact Hamming-weight filtering (`hammingWeight u = w*`), the upward-monotone
disjunction `subsetSatCNF φs [0^m]` is unconditionally satisfiable on every oracle `A` and every
well-formed formula tuple `φs`, even when the true satisfaction vector is `v* = 1^m ∉ [0^m]`. -/
theorem weight_guided_search_sharpness_zero_vec (A : Oracle) (φs : List OracleCNF)
    (hwf : ∀ φ ∈ φs, φ.isWellFormed = true) (m : Nat) :
    (subsetSatCNF φs [List.replicate m false]).sat A := by
  rw [subsetSatCNF_sat_iff A φs [List.replicate m false] hwf]
  refine ⟨List.replicate m false, by simp, fun i _ hget => ?_⟩
  rw [List.getD_eq_getElem?_getD] at hget
  by_cases hi : i < m
  · simp [hi] at hget
  · rw [List.getElem?_eq_none (by simp; omega)] at hget; cases hget

/-- **Executable Sauer–Shelah Witness (`sauer_shelah_M4_k2_witness`):**
Kernel-decided finite verification that at `M = 4, k = 2`, `sauerBound 4 2 = 5 < 16 = 2^4`, and
`sauerEnum 4 2 allTrueExcl` returns the exact duplicate-free 5-element Hamming ball of weight `< 2`. -/
theorem sauer_shelah_M4_k2_witness :
    sauerBound 4 2 = 5 ∧
    (sauerEnum 4 2 allTrueExcl).length = 5 ∧
    (sauerEnum 4 2 allTrueExcl).Nodup ∧
    (sauerEnum 4 2 allTrueExcl).all (fun v => decide (v.length = 4 ∧ hammingWeight v < 2)) = true := by
  decide

/-- **Executable Weight-Guided Binary Search Witness (`weight_guided_search_m3_witness`):**
Kernel-decided finite verification at `m = 3`, `w* = 2`, `v* = [true, false, true]` showing that
Phase-1 `replayRange` converges in 2 steps to `(2, 2)` and Phase-2 `replayCands` over the three
weight-2 vectors converges in 2 steps to `[v*]`. -/
theorem weight_guided_search_m3_witness :
    let h₁ : Word := [true, false]
    let u2 : List Word := (allBitvecs 3).filter (fun v => decide (hammingWeight v = 2))
    let h₂ : Word := [true, false]
    replayRange 3 h₁ = (2, 2) ∧
    u2.length = 3 ∧
    replayCands u2 h₂ = [[true, false, true]] := by
  decide

end PNP.BFT97SharpnessAndWitnessTheorem
