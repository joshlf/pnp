/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Sch88OracleMachineCore
import PNP.Sch88AMProtocolAndGNICore

/-!
# Low Hierarchy Placement `NP ∩ co-AM ⊆ L_2`, `GI ∈ L_2`, and PH Collapse (Schöning 1988)

This module proves the centerpiece structural theorems of Uwe Schöning, *"Graph isomorphism is in
the low hierarchy"*, *Journal of Computer and System Sciences* **37**(3):312–323 (1988,
`doi:10.1016/0022-0000(88)90010-4`; conference version in *STACS '87*, LNCS 247, pp. 114–124,
Springer, 1987, `doi:10.1007/bfb0039599`):

1. **Pure-`ℕ` Parallel Majority Amplification & Perfect Completeness `AM = AM₁` (Section 1):**
   - Pure-`ℕ` exponential-moment tail bound (`majority_amp_tail_bound`) amplifying `1/3` error over
     `12 * T` independent blocks to `≤ 2^{-T}` for both soundness and completeness simultaneously;
   - Exact XOR-shift covering and soundness lemmas (`exists_good_xorShift`, `sound_xorShift_blocks`);
   - Concrete clocked proof of the Fürer–Goldreich–Mansour–Sipser–Zachos perfect-completeness theorem
     `fgmzs_inAM_to_inAM1 : InAM L → InAM1 L` (`fgmzs_inCoAM_to_inCoAM1`).

2. **Schöning's Master Low-Hierarchy Theorem (`NP ∩ co-AM ⊆ L_2`) & `GI ∈ L_2` (Section 2):**
   - Query-trace congruence (`queries_congr_queries_mutual`) complementing `eval_congr_queries_mutual`;
   - Exact union-bound simulation of `Π_2^{P, L}` in `Π_2^P` using `substB`, `checkQueriesB`,
     positive `NP` query witnesses, and `S`-fold amplified `co-AM₁` negative query certification
     (`sch88_np_inter_coam1_in_Pi2`, `sch88_np_inter_coam1_in_L2`);
   - Unconditional full theorems `sch88_np_inter_coam_in_L2` (`∀ L, InNP0 L → InCoAM L → InLow 2 L`),
     `sch88_gi_in_L2` (`InLow 2 giLang`, i.e., `Σ_2^{P, GI} = Σ_2^P`), and `sch88_gi_in_L2_pi2`
     (`Π_2^{P, GI} = Π_2^P`).

3. **Polynomial-Time Reducibility & Full Polynomial Hierarchy Collapse (Section 3):**
   - Concrete clocked polynomial-time many-one (`PolyManyOneRed`) and Turing (`PolyTuringRed`)
     reducibility, oracle monotonicity (`inSigmaK_oracle_mono_polyTuring`), upward hierarchy collapse
     (`sigma2_eq_pi2_collapses_ph`), and the flagship corollary
     `sch88_gi_np_complete_collapses_ph_to_sigma2`: if `GI` is `NP`-hard under `≤_T^p` (or `≤_m^p`),
     then `Σ_3^P = Σ_2^P = Π_2^P` and the entire Polynomial Hierarchy collapses to `Σ_2^P`.
-/

set_option autoImplicit false

namespace PNP.Sch88

/-! ## Section 1: Pure-`ℕ` Majority Amplification and Perfect Completeness (`AM = AM₁`) -/

/-- Counts how many of the `S` contiguous `R`-bit blocks in `r` satisfy predicate `P`. -/
def blockCount (P : Word → Bool) (R S : Nat) (r : Word) : Nat :=
  (List.range S).countP fun j => P ((r.drop (j * R)).take R)

/-- Decomposition of `blockCount` across a prepended `R`-bit block `u`. -/
theorem blockCount_append (P : Word → Bool) (R S : Nat) {u : Word} (v : Word) (hu : u.length = R) :
    blockCount P R (S + 1) (u ++ v) = (if P u then 1 else 0) + blockCount P R S v := by
  unfold blockCount
  rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
  have h0 : ((u ++ v).drop (0 * R)).take R = u := by
    simp only [Nat.zero_mul, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), ← hu, List.take_length]
  have htail :
      ((List.range S).countP ((fun j => P (((u ++ v).drop (j * R)).take R)) ∘ Nat.succ)) =
        (List.range S).countP fun j => P ((v.drop (j * R)).take R) := by
    refine List.countP_congr fun j _ => ?_
    simp only [Function.comp, Nat.succ_mul]
    rw [Nat.add_comm, List.drop_append]
    have hle : u.length ≤ R + j * R := by omega
    rw [List.drop_eq_nil_of_le hle, List.nil_append, hu, Nat.add_sub_cancel_left]
  rw [h0, htail]
  cases P u <;> simp [Nat.add_comm]

/-- Complementary block counts sum to the total number of blocks `S`. -/
theorem blockCount_add_not (P : Word → Bool) (R S : Nat) (r : Word) :
    blockCount P R S r + blockCount (fun u => !P u) R S r = S := by
  unfold blockCount
  have hgen : ∀ l : List Nat,
      l.countP (fun j => P ((r.drop (j * R)).take R)) +
        l.countP (fun j => !P ((r.drop (j * R)).take R)) = l.length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.length_cons]
      cases P ((r.drop (a * R)).take R) <;> simp <;> omega
  simpa using hgen (List.range S)

private theorem list_sum_map_mul_const {α : Type} (f : α → Nat) (c : Nat) (l : List α) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem list_sum_flatMap {α β : Type} (f : α → List β) (g : β → Nat) (l : List α) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private theorem list_sum_two_pow_ite (P : Word → Bool) (l : List Word) :
    (l.map fun u => 2 ^ (if P u then 1 else 0)).sum = l.length + (l.filter P).length := by
  induction l with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    cases P u <;> simp only [↓reduceIte, Bool.false_eq_true, pow_one, pow_zero, List.length_cons] <;>
      omega

/-- Exact pure-`ℕ` exponential-moment identity over `S` independent `R`-bit blocks. -/
theorem sum_two_pow_blockCount (P : Word → Bool) (R S : Nat) :
    ((wordsOfLen (S * R)).map fun r => 2 ^ blockCount P R S r).sum =
      (2 ^ R + ((wordsOfLen R).filter P).length) ^ S := by
  induction S with
  | zero => simp [wordsOfLen, blockCount]
  | succ S ih =>
    have hmul : (S + 1) * R = R + S * R := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, wordsOfLen_add_eq_flatMap, list_sum_flatMap]
    have hinner : ∀ u ∈ wordsOfLen R,
        (((wordsOfLen (S * R)).map (u ++ ·)).map fun r => 2 ^ blockCount P R (S + 1) r).sum =
          2 ^ (if P u then 1 else 0) * (2 ^ R + ((wordsOfLen R).filter P).length) ^ S := by
      intro u hu
      have huL : u.length = R := (mem_wordsOfLen_iff R u).mp hu
      rw [List.map_map]
      have hcongr :
          ((wordsOfLen (S * R)).map ((fun r => 2 ^ blockCount P R (S + 1) r) ∘ (u ++ ·))) =
          (wordsOfLen (S * R)).map fun v =>
            2 ^ blockCount P R S v * 2 ^ (if P u then 1 else 0) := by
        refine List.map_congr_left fun v _ => ?_
        simp only [Function.comp, blockCount_append P R S v huL, Nat.pow_add, Nat.mul_comm]
      rw [hcongr, list_sum_map_mul_const, ih, Nat.mul_comm]
    rw [List.map_congr_left hinner, list_sum_map_mul_const, list_sum_two_pow_ite,
      wordsOfLen_length, Nat.pow_succ, Nat.mul_comm]

private theorem list_filter_mul_le_sum {α : Type} (f : α → Nat) (M : Nat) (l : List α) :
    M * (l.filter fun x => decide (M ≤ f x)).length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : M ≤ f a
    · simp only [decide_eq_true h, ↓reduceIte, List.length_cons, Nat.mul_succ]; omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega

/-- **Pure-`ℕ` Exponential-Moment Majority Tail Bound (`majority_amp_tail_bound`):**
If `Pr_u[P u = true] ≤ 1/3` over `R`-bit blocks, then over `12 * T` independent blocks the fraction
with `≥ 6 * T` accepting blocks is at most `2^{-T}`. -/
theorem majority_amp_tail_bound (P : Word → Bool) (R T : Nat)
    (hP : 3 * ((wordsOfLen R).filter P).length ≤ 2 ^ R) :
    2 ^ T * ((wordsOfLen ((12 * T) * R)).filter fun r =>
        decide (6 * T ≤ blockCount P R (12 * T) r)).length ≤
      2 ^ ((12 * T) * R) := by
  have h1 : 3 * (2 ^ R + ((wordsOfLen R).filter P).length) ≤ 4 * 2 ^ R := by omega
  have hpow : (3 * (2 ^ R + ((wordsOfLen R).filter P).length)) ^ (12 * T) ≤
      (4 * 2 ^ R) ^ (12 * T) := Nat.pow_le_pow_left h1 (12 * T)
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm R (12 * T)] at hpow
  have hmarkov : 2 ^ (6 * T) * ((wordsOfLen ((12 * T) * R)).filter fun r =>
        decide (6 * T ≤ blockCount P R (12 * T) r)).length ≤
      ((wordsOfLen ((12 * T) * R)).map fun r => 2 ^ blockCount P R (12 * T) r).sum := by
    have hfl :
        ((wordsOfLen ((12 * T) * R)).filter fun r => decide (6 * T ≤ blockCount P R (12 * T) r)) =
        ((wordsOfLen ((12 * T) * R)).filter fun r =>
          decide (2 ^ (6 * T) ≤ 2 ^ blockCount P R (12 * T) r)) := by
      refine List.filter_congr fun r _ => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => Nat.pow_le_pow_right (by decide) h,
        fun h => (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h⟩
    rw [hfl]
    exact list_filter_mul_le_sum (fun r => 2 ^ blockCount P R (12 * T) r) (2 ^ (6 * T)) _
  rw [sum_two_pow_blockCount] at hmarkov
  have hcomb : 3 ^ (12 * T) * (2 ^ (6 * T) * ((wordsOfLen ((12 * T) * R)).filter fun r =>
        decide (6 * T ≤ blockCount P R (12 * T) r)).length) ≤
      4 ^ (12 * T) * 2 ^ ((12 * T) * R) :=
    (Nat.mul_le_mul_left _ hmarkov).trans hpow
  have hstep : 2 * 8 ^ 6 ≤ 9 ^ 6 := by decide
  have hstepT : 2 ^ T * (8 ^ 6) ^ T ≤ (9 ^ 6) ^ T := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hstep T
  have h9 : (9 ^ 6) ^ T = 3 ^ (12 * T) := by
    rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ring
  have h8 : (8 ^ 6) ^ T * 2 ^ (6 * T) = 4 ^ (12 * T) := by
    rw [show (8 : Nat) = 2 ^ 3 by decide, show (4 : Nat) = 2 ^ 2 by decide,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have hlhs : ((8 ^ 6) ^ T * 2 ^ (6 * T)) * (2 ^ T * ((wordsOfLen ((12 * T) * R)).filter fun r =>
        decide (6 * T ≤ blockCount P R (12 * T) r)).length) ≤
      ((8 ^ 6) ^ T * 2 ^ (6 * T)) * 2 ^ ((12 * T) * R) := by
    calc ((8 ^ 6) ^ T * 2 ^ (6 * T)) * (2 ^ T * ((wordsOfLen ((12 * T) * R)).filter fun r =>
            decide (6 * T ≤ blockCount P R (12 * T) r)).length)
        = (2 ^ T * (8 ^ 6) ^ T) * (2 ^ (6 * T) * ((wordsOfLen ((12 * T) * R)).filter fun r =>
            decide (6 * T ≤ blockCount P R (12 * T) r)).length) := by ring
      _ ≤ (9 ^ 6) ^ T * (2 ^ (6 * T) * ((wordsOfLen ((12 * T) * R)).filter fun r =>
            decide (6 * T ≤ blockCount P R (12 * T) r)).length) := Nat.mul_le_mul_right _ hstepT
      _ = 3 ^ (12 * T) * (2 ^ (6 * T) * ((wordsOfLen ((12 * T) * R)).filter fun r =>
            decide (6 * T ≤ blockCount P R (12 * T) r)).length) := by rw [h9]
      _ ≤ 4 ^ (12 * T) * 2 ^ ((12 * T) * R) := hcomb
      _ = ((8 ^ 6) ^ T * 2 ^ (6 * T)) * 2 ^ ((12 * T) * R) := by rw [h8]
  exact Nat.le_of_mul_le_mul_left hlhs (by positivity)

/-- Complementary majority tail bound for `Pr_u[P u = true] ≥ 2/3`: the failure count of strict
majority `≥ 6 * T + 1` over `12 * T` blocks is at most `2^{-T}`. -/
theorem majority_amp_complete_tail (P : Word → Bool) (R T : Nat)
    (hP : 2 * 2 ^ R ≤ 3 * ((wordsOfLen R).filter P).length) :
    2 ^ T * ((wordsOfLen ((12 * T) * R)).filter fun r =>
        !decide (6 * T + 1 ≤ blockCount P R (12 * T) r)).length ≤
      2 ^ ((12 * T) * R) := by
  have hcomp : ((wordsOfLen R).filter P).length + ((wordsOfLen R).filter fun u => !P u).length =
      2 ^ R := by
    have hgen : ∀ l : List Word, (l.filter P).length + (l.filter fun u => !P u).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.filter_cons, List.length_cons]; cases P a <;> simp <;> omega
    rw [hgen, wordsOfLen_length]
  have hnotP : 3 * ((wordsOfLen R).filter fun u => !P u).length ≤ 2 ^ R := by omega
  have htail := majority_amp_tail_bound (fun u => !P u) R T hnotP
  have hflt :
      ((wordsOfLen ((12 * T) * R)).filter fun r => !decide (6 * T + 1 ≤ blockCount P R (12 * T) r)) =
      ((wordsOfLen ((12 * T) * R)).filter fun r =>
        decide (6 * T ≤ blockCount (fun u => !P u) R (12 * T) r)) := by
    refine List.filter_congr fun r _ => ?_
    have hsum := blockCount_add_not P R (12 * T) r
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  rwa [hflt]

/-- Bitwise XOR is commutative. -/
theorem wordXor_comm (u v : Word) : wordXor u v = wordXor v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a us ih =>
    cases v with
    | nil => rfl
    | cons b vs =>
      simp only [wordXor, List.zipWith_cons_cons, Bool.xor_comm]
      exact congrArg _ (ih vs)

/-- Filtering `wordsOfLen M` by a `wordXor · s`-shifted predicate preserves exact cardinality. -/
theorem filter_wordsOfLen_wordXor (M : Nat) (s : Word) (hs : s.length = M) (P : Word → Bool) :
    ((wordsOfLen M).filter fun r => P (wordXor r s)).length = ((wordsOfLen M).filter P).length := by
  have hnd1 := (wordsOfLen_nodup M).filter fun r => P (wordXor r s)
  have hnd2 := (wordsOfLen_nodup M).filter P
  rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
  refine Finset.card_bij (fun r _ => wordXor r s) ?_ ?_ ?_
  · intro r hr
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr ⊢
    exact ⟨by simp [hr.1, hs], hr.2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr₁ hr₂
    have h1 := congrArg (fun w => wordXor w s) heq
    rwa [wordXor_right_cancel (hr₁.1.trans hs.symm),
      wordXor_right_cancel (hr₂.1.trans hs.symm)] at h1
  · intro r hr
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr
    refine ⟨wordXor r s, ?_, wordXor_right_cancel (hr.1.trans hs.symm)⟩
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff]
    exact ⟨by simp [hr.1, hs], by rw [wordXor_right_cancel (hr.1.trans hs.symm)]; exact hr.2⟩

/-- **FGMZS Shift-Existence Lemma (`exists_good_xorShift`):**
If `k * |Bad| < 2^M`, then for every list `rs` of `k` strings of length `M` there exists a single
shift `t ∈ wordsOfLen M` moving every `r ∈ rs` outside `Bad`. -/
theorem exists_good_xorShift (M : Nat) (B : Word → Bool) (rs : List Word)
    (hrs : ∀ r ∈ rs, r.length = M)
    (hsmall : rs.length * ((wordsOfLen M).filter B).length < 2 ^ M) :
    ∃ t : Word, t.length = M ∧ ∀ r ∈ rs, B (wordXor r t) = false := by
  have hle : ∀ (ls : List Word) (U : List Word),
      (U.filter fun t => ls.any fun r => B (wordXor r t)).length ≤
        (ls.map fun r => (U.filter fun t => B (wordXor r t)).length).sum := by
    intro ls U
    induction ls with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsub : ∀ U' : List Word,
          (U'.filter fun t => B (wordXor a t) || l.any fun r => B (wordXor r t)).length ≤
            (U'.filter fun t => B (wordXor a t)).length +
              (U'.filter fun t => l.any fun r => B (wordXor r t)).length := by
        intro U'; induction U' with
        | nil => simp
        | cons x xs ihu =>
          simp only [List.filter_cons]
          cases B (wordXor a x) <;> cases l.any (fun r => B (wordXor r x)) <;> simp <;> omega
      exact (hsub U).trans (Nat.add_le_add_left ih _)
  have hsum : (rs.map fun r => ((wordsOfLen M).filter fun t => B (wordXor r t)).length).sum =
      rs.length * ((wordsOfLen M).filter B).length := by
    have heach : ∀ r ∈ rs,
        ((wordsOfLen M).filter fun t => B (wordXor r t)).length = ((wordsOfLen M).filter B).length := by
      intro r hr
      have hcomm : ((wordsOfLen M).filter fun t => B (wordXor r t)) =
          (wordsOfLen M).filter fun t => B (wordXor t r) :=
        List.filter_congr fun t _ => by rw [wordXor_comm]
      rw [hcomm, filter_wordsOfLen_wordXor M r (hrs r hr) B]
    rw [List.map_congr_left heach, List.map_const', List.sum_replicate, smul_eq_mul]
  have hlt : ((wordsOfLen M).filter fun t => rs.any fun r => B (wordXor r t)).length <
      (wordsOfLen M).length := by
    rw [wordsOfLen_length]
    exact lt_of_le_of_lt ((hle rs (wordsOfLen M)).trans_eq hsum) hsmall
  have hex : ∃ t ∈ wordsOfLen M, (rs.any fun r => B (wordXor r t)) = false := by
    by_contra hall
    push Not at hall
    have hself : ((wordsOfLen M).filter fun t => rs.any fun r => B (wordXor r t)) = wordsOfLen M := by
      refine List.filter_eq_self.mpr fun t ht => ?_
      cases hval : rs.any (fun r => B (wordXor r t))
      · exact False.elim (hall t ht hval)
      · rfl
    rw [hself] at hlt
    exact Nat.lt_irrefl _ hlt
  rcases hex with ⟨t, ht, hnone⟩
  refine ⟨t, (mem_wordsOfLen_iff M t).mp ht, fun r hr => ?_⟩
  cases hBr : B (wordXor r t)
  · rfl
  · have htrue : (rs.any fun r => B (wordXor r t)) = true :=
      List.any_eq_true.mpr ⟨r, hr, hBr⟩
    rw [hnone] at htrue; cases htrue

/-- Exact product count of `k` independent `M`-bit blocks all satisfying `P`. -/
theorem filter_wordsOfLen_all_blocks (M k : Nat) (P : Word → Bool) :
    ((wordsOfLen (k * M)).filter fun bigR =>
        (List.range k).all fun i => P ((bigR.drop (i * M)).take M)).length =
      (((wordsOfLen M).filter P).length) ^ k := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    have hmul : (k + 1) * M = M + k * M := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, wordsOfLen_add_eq_flatMap, List.filter_flatMap, List.length_flatMap]
    have heach : ∀ u ∈ wordsOfLen M,
        (((wordsOfLen (k * M)).map (u ++ ·)).filter fun bigR =>
          (List.range (k + 1)).all fun i => P ((bigR.drop (i * M)).take M)).length =
          if P u then (((wordsOfLen M).filter P).length) ^ k else 0 := by
      intro u hu
      have huL : u.length = M := (mem_wordsOfLen_iff M u).mp hu
      rw [List.filter_map, List.length_map]
      have hpred : ∀ v ∈ wordsOfLen (k * M),
          ((List.range (k + 1)).all fun i => P (((u ++ v).drop (i * M)).take M)) =
            (P u && (List.range k).all fun i => P ((v.drop (i * M)).take M)) := by
        intro v _
        rw [List.range_succ_eq_map, List.all_cons, List.all_map]
        have h0 : ((u ++ v).drop (0 * M)).take M = u := by
          simp only [Nat.zero_mul, List.drop_zero]
          rw [List.take_append_of_le_length (by omega), ← huL, List.take_length]
        rw [h0]; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        refine forall_congr' fun i => imp_congr_right fun _ => ?_
        simp only [Function.comp, Nat.succ_mul]
        rw [Nat.add_comm, List.drop_append]
        have hle : u.length ≤ M + i * M := by omega
        rw [List.drop_eq_nil_of_le hle, List.nil_append, huL, Nat.add_sub_cancel_left]
      have hflt :
          ((wordsOfLen (k * M)).filter
            ((fun bigR => (List.range (k + 1)).all fun i => P ((bigR.drop (i * M)).take M)) ∘ (u ++ ·))) =
          (wordsOfLen (k * M)).filter fun v =>
            P u && (List.range k).all fun i => P ((v.drop (i * M)).take M) :=
        List.filter_congr fun v hv => hpred v hv
      rw [hflt]
      cases hPu : P u
      · simp
      · simpa using ih
    rw [List.map_congr_left heach]
    have hsum_ite : ∀ l : List Word,
        (l.map fun u => if P u then (((wordsOfLen M).filter P).length) ^ k else 0).sum =
          (l.filter P).length * (((wordsOfLen M).filter P).length) ^ k := by
      intro l; induction l with
      | nil => simp
      | cons a t ih' =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases P a <;> simp [ih', Nat.succ_mul, Nat.add_comm]
    rw [hsum_ite, Nat.pow_succ, Nat.mul_comm]

/-- **FGMZS Shift-Soundness Lemma (`sound_xorShift_blocks`):**
If `4 * |G| ≤ 2^M` and `k = M + 2`, then at most `1/3` of all `k`-tuples of `M`-bit blocks allow
any single shift `t ∈ {0, 1}^M` moving all `k` blocks into `G`. -/
theorem sound_xorShift_blocks (M : Nat) (G : Word → Bool)
    (hG : 4 * ((wordsOfLen M).filter G).length ≤ 2 ^ M) :
    3 * ((wordsOfLen ((M + 2) * M)).filter fun bigR =>
        (wordsOfLen M).any fun t =>
          (List.range (M + 2)).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length ≤
      2 ^ ((M + 2) * M) := by
  set k := M + 2
  have hunion : ∀ (ts : List Word) (U : List Word),
      (U.filter fun bigR => ts.any fun t =>
        (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length ≤
      (ts.map fun t => (U.filter fun bigR =>
        (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length).sum := by
    intro ts U
    induction ts with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hsub : ∀ U' : List Word,
          (U'.filter fun bigR =>
            ((List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) a)) ||
            (l.any fun t => (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t))).length ≤
          (U'.filter fun bigR => (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) a)).length +
          (U'.filter fun bigR => l.any fun t =>
            (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length := by
        intro U'; induction U' with
        | nil => simp
        | cons x xs ihu =>
          simp only [List.filter_cons]
          cases (List.range k).all (fun i => G (wordXor ((x.drop (i * M)).take M) a)) <;>
            cases l.any (fun t => (List.range k).all fun i => G (wordXor ((x.drop (i * M)).take M) t)) <;>
            simp <;> omega
      exact (hsub U).trans (Nat.add_le_add_left ih _)
  have heach : ∀ t ∈ wordsOfLen M,
      ((wordsOfLen (k * M)).filter fun bigR =>
        (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length =
      (((wordsOfLen M).filter G).length) ^ k := by
    intro t ht
    rw [filter_wordsOfLen_all_blocks M k (fun r => G (wordXor r t)),
      filter_wordsOfLen_wordXor M t ((mem_wordsOfLen_iff M t).mp ht) G]
  have hcnt :
      ((wordsOfLen (k * M)).filter fun bigR =>
        (wordsOfLen M).any fun t =>
          (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length ≤
      2 ^ M * (((wordsOfLen M).filter G).length) ^ k := by
    calc _ ≤ ((wordsOfLen M).map fun t => ((wordsOfLen (k * M)).filter fun bigR =>
            (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length).sum :=
            hunion (wordsOfLen M) (wordsOfLen (k * M))
      _ = ((wordsOfLen M).map fun _ => (((wordsOfLen M).filter G).length) ^ k).sum := by
            rw [List.map_congr_left heach]
      _ = 2 ^ M * (((wordsOfLen M).filter G).length) ^ k := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul, wordsOfLen_length]
  have h4k : 4 ^ k * ((wordsOfLen (k * M)).filter fun bigR =>
        (wordsOfLen M).any fun t =>
          (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length ≤
      2 ^ M * 2 ^ (k * M) := by
    calc 4 ^ k * _ ≤ 4 ^ k * (2 ^ M * (((wordsOfLen M).filter G).length) ^ k) :=
            Nat.mul_le_mul_left _ hcnt
      _ = 2 ^ M * (4 * ((wordsOfLen M).filter G).length) ^ k := by rw [Nat.mul_pow]; ring
      _ ≤ 2 ^ M * (2 ^ M) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG k)
      _ = 2 ^ M * 2 ^ (k * M) := by rw [← Nat.pow_mul, Nat.mul_comm M k]
  have h3le : 3 * 2 ^ M ≤ 4 ^ k := by
    have h4 : 4 ^ k = 16 * 2 ^ (2 * M) := by
      dsimp only [k]; rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_add, Nat.pow_add]
      norm_num; ring
    have h2m : 2 ^ M ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfinal : 2 ^ M * (3 * ((wordsOfLen (k * M)).filter fun bigR =>
        (wordsOfLen M).any fun t =>
          (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)).length) ≤
      2 ^ M * 2 ^ (k * M) := by
    calc 2 ^ M * (3 * _) = (3 * 2 ^ M) * _ := by ring
      _ ≤ 4 ^ k * _ := Nat.mul_le_mul_right _ h3le
      _ ≤ 2 ^ M * 2 ^ (k * M) := h4k
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

private theorem fgmzs_shift_lt_two_pow (R : Nat) :
    12 * (R + 10) * R + 2 < 2 ^ (R + 10) := by
  induction R with
  | zero => decide
  | succ r ih =>
    match r with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have hpow : 2 ^ (m + 2 + 1 + 10) = 2 * 2 ^ (m + 2 + 10) := by
        rw [show m + 2 + 1 + 10 = (m + 2 + 10) + 1 by omega, Nat.pow_succ]; ring
      have hquad : 12 * (m + 2 + 1 + 10) * (m + 2 + 1) + 2 ≤
          2 * (12 * (m + 2 + 10) * (m + 2) + 2) := by nlinarith
      omega

/-- Concrete clocked FGMZS perfect-completeness amplifier turning any `AMVerifier` into an
oracle-free `AM₁` verifier with `12 * (R + 10)` majority blocks and `M + 2` Arthur samples. -/
def fgmzsAmplifyVerifier (V : AMVerifier) : AMVerifier :=
  -- Input to verifier is `pairWord (pairWord x bigR) y` with `y = pairWord t proofs`.
  let x0 : OracleWordProg := .fst (.fst .id)
  let y0 : OracleWordProg := .snd .id
  let t0 : OracleWordProg := .fst y0
  let R0 : OracleWordProg := .polyPad V.rCoeff V.rDeg x0
  let T0 : OracleWordProg := .append R0 (.const (List.replicate 10 true))
  let S0 : OracleWordProg := .unaryMul (.const (List.replicate 12 true)) T0
  let M0 : OracleWordProg := .unaryMul S0 R0
  let k0 : OracleWordProg := .append M0 (.const [true, true])
  -- Outer loop `i < k` receives `pairWord root 1^i`.
  let root1 : OracleWordProg := .fst .id
  let x1 : OracleWordProg := .fst (.fst root1)
  let R1 : OracleWordProg := .polyPad V.rCoeff V.rDeg x1
  let T1 : OracleWordProg := .append R1 (.const (List.replicate 10 true))
  let S1 : OracleWordProg := .unaryMul (.const (List.replicate 12 true)) T1
  let thr1 : OracleWordProg := wCons true (.unaryMul (.const (List.replicate 6 true)) T1)
  -- Inner loop `j < S` receives `pairWord (pairWord root 1^i) 1^j`.
  let j2 : OracleWordProg := .snd .id
  let i2 : OracleWordProg := .snd (.fst .id)
  let root2 : OracleWordProg := .fst (.fst .id)
  let x2 : OracleWordProg := .fst (.fst root2)
  let bigR2 : OracleWordProg := .snd (.fst root2)
  let y2 : OracleWordProg := .snd root2
  let t2 : OracleWordProg := .fst y2
  let proofs2 : OracleWordProg := .snd y2
  let R2 : OracleWordProg := .polyPad V.rCoeff V.rDeg x2
  let T2 : OracleWordProg := .append R2 (.const (List.replicate 10 true))
  let S2 : OracleWordProg := .unaryMul (.const (List.replicate 12 true)) T2
  let M2 : OracleWordProg := .unaryMul S2 R2
  let W2 : OracleWordProg := .polyPad V.wCoeff V.wDeg x2
  let rSlice : OracleWordProg := .takeLen M2 (.dropLen (.unaryMul i2 M2) bigR2)
  let shifted : OracleWordProg := .wordXor rSlice t2
  let blk : OracleWordProg := .takeLen R2 (.dropLen (.unaryMul j2 R2) shifted)
  let wit : OracleWordProg := .nthEntry proofs2 (.append (.unaryMul i2 S2) j2)
  let prog : OracleBoolProg :=
    .and (bEqLen t0 M0)
      (.allRange k0
        (.countGe S1 thr1
          (.and (.leLen wit W2) (.comp V.prog.prog (.pair (.pair x2 blk) wit)))))
  have hfree : IsOracleFreeB prog := by
    dsimp only [prog, bEqLen, wCons, t0, M0, S0, T0, R0, x0, y0, k0, S1, thr1, T1, R1, x1, root1,
      wit, W2, x2, blk, shifted, rSlice, M2, S2, T2, R2, proofs2, t2, y2, bigR2, root2, i2, j2]
    simp [V.prog.oracleFree, IsOracleFreeB, IsOracleFreeW]
  let cR := V.rCoeff + 1
  let cM := 132 * cR * cR
  { prog := ⟨prog, hfree⟩
    rCoeff := (cM + 2) * cM + 1
    rDeg := 4 * V.rDeg
    wCoeff := 2 * cM + 1 + (cM + 2) * (132 * cR) * (2 * (V.wCoeff + 1) + 1) + 1
    wDeg := 3 * V.rDeg + V.wDeg }

/-- **Fürer–Goldreich–Mansour–Sipser–Zachos Perfect Completeness (`fgmzs_inAM_to_inAM1`):**
Every concrete clocked `AM` language has a concrete clocked `AM₁` verifier with exact completeness
`1` and soundness `≤ 1/3`. -/
theorem fgmzs_inAM_to_inAM1 {L : Word → Bool} (h : InAM L) : InAM1 L := by
  rcases h with ⟨V, hV⟩
  let V₁ := fgmzsAmplifyVerifier V
  refine ⟨V₁, fun x => ?_⟩
  set R := V.rLen x
  set T := R + 10
  set S := 12 * T
  set M := S * R
  set k := M + 2
  set W := V.wLen x
  have hPow1 : 1 ≤ (x.length + 1) ^ V.rDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hRle : R ≤ (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg := by
    dsimp only [R, AMVerifier.rLen]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hTle : T ≤ 11 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg := by
    have h10 : 10 ≤ 10 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg := by nlinarith
    have hdist : 11 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg =
        (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg + 10 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg := by ring
    dsimp only [T]; omega
  have hSle : S ≤ 132 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg := by
    have hdist : 132 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg =
        12 * (11 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg) := by ring
    dsimp only [S]; omega
  have hMle : M ≤ (132 * (V.rCoeff + 1) * (V.rCoeff + 1)) * (x.length + 1) ^ (2 * V.rDeg) := by
    calc M = S * R := rfl
      _ ≤ (132 * (V.rCoeff + 1) * (x.length + 1) ^ V.rDeg) *
            ((V.rCoeff + 1) * (x.length + 1) ^ V.rDeg) := Nat.mul_le_mul hSle hRle
      _ = (132 * (V.rCoeff + 1) * (V.rCoeff + 1)) * (x.length + 1) ^ (2 * V.rDeg) := by
            rw [two_mul, Nat.pow_add]; ring
  have hkle : k ≤ (132 * (V.rCoeff + 1) * (V.rCoeff + 1) + 2) * (x.length + 1) ^ (2 * V.rDeg) := by
    have h1 : 1 ≤ (x.length + 1) ^ (2 * V.rDeg) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [k]; rw [Nat.add_mul]; nlinarith
  have hkM_le : k * M ≤ V₁.rLen x := by
    have h1 : 1 ≤ (x.length + 1) ^ (4 * V.rDeg) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hprod : k * M ≤ ((132 * (V.rCoeff + 1) * (V.rCoeff + 1) + 2) *
        (132 * (V.rCoeff + 1) * (V.rCoeff + 1))) * (x.length + 1) ^ (4 * V.rDeg) := by
      calc k * M ≤ ((132 * (V.rCoeff + 1) * (V.rCoeff + 1) + 2) * (x.length + 1) ^ (2 * V.rDeg)) *
              ((132 * (V.rCoeff + 1) * (V.rCoeff + 1)) * (x.length + 1) ^ (2 * V.rDeg)) :=
            Nat.mul_le_mul hkle hMle
        _ = ((132 * (V.rCoeff + 1) * (V.rCoeff + 1) + 2) *
              (132 * (V.rCoeff + 1) * (V.rCoeff + 1))) * (x.length + 1) ^ (4 * V.rDeg) := by
            rw [show 4 * V.rDeg = 2 * V.rDeg + 2 * V.rDeg by omega, Nat.pow_add]; ring
    exact hprod.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hWle : W ≤ (V.wCoeff + 1) * (x.length + 1) ^ V.wDeg := by
    have h1 : 1 ≤ (x.length + 1) ^ V.wDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [W, AMVerifier.wLen]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hWit_bound : 2 * M + 1 + (k * S) * (2 * W + 1) ≤ V₁.wLen x := by
    set cR := V.rCoeff + 1
    set cM := 132 * cR * cR
    have hPowD : 1 ≤ (x.length + 1) ^ (3 * V.rDeg + V.wDeg) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hPowW : 1 ≤ (x.length + 1) ^ V.wDeg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hMup : M ≤ cM * (x.length + 1) ^ (3 * V.rDeg + V.wDeg) :=
      hMle.trans (Nat.mul_le_mul_left cM (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have h2W1 : 2 * W + 1 ≤ (2 * (V.wCoeff + 1) + 1) * (x.length + 1) ^ V.wDeg := by
      rw [Nat.add_mul, Nat.one_mul]; nlinarith
    have hkS : k * S ≤ ((cM + 2) * (132 * cR)) * (x.length + 1) ^ (3 * V.rDeg) := by
      calc k * S ≤ ((cM + 2) * (x.length + 1) ^ (2 * V.rDeg)) *
              (132 * cR * (x.length + 1) ^ V.rDeg) := Nat.mul_le_mul hkle hSle
        _ = ((cM + 2) * (132 * cR)) * (x.length + 1) ^ (3 * V.rDeg) := by
              rw [show 3 * V.rDeg = 2 * V.rDeg + V.rDeg by omega, Nat.pow_add]; ring
    have hprod : (k * S) * (2 * W + 1) ≤
        ((cM + 2) * (132 * cR) * (2 * (V.wCoeff + 1) + 1)) * (x.length + 1) ^ (3 * V.rDeg + V.wDeg) := by
      calc (k * S) * (2 * W + 1)
          ≤ (((cM + 2) * (132 * cR)) * (x.length + 1) ^ (3 * V.rDeg)) *
              ((2 * (V.wCoeff + 1) + 1) * (x.length + 1) ^ V.wDeg) := Nat.mul_le_mul hkS h2W1
        _ = ((cM + 2) * (132 * cR) * (2 * (V.wCoeff + 1) + 1)) * (x.length + 1) ^ (3 * V.rDeg + V.wDeg) := by
              rw [Nat.pow_add]; ring
    have hWlenEq : V₁.wLen x =
        (2 * cM + 1 + (cM + 2) * (132 * cR) * (2 * (V.wCoeff + 1) + 1) + 1) *
          (x.length + 1) ^ (3 * V.rDeg + V.wDeg) := rfl
    have hdist : V₁.wLen x =
        2 * (cM * (x.length + 1) ^ (3 * V.rDeg + V.wDeg)) + (x.length + 1) ^ (3 * V.rDeg + V.wDeg) +
          ((cM + 2) * (132 * cR) * (2 * (V.wCoeff + 1) + 1)) * (x.length + 1) ^ (3 * V.rDeg + V.wDeg) +
          (x.length + 1) ^ (3 * V.rDeg + V.wDeg) := by rw [hWlenEq]; ring
    omega
  -- Classical single-block and majority-block acceptance predicates.
  classical
  let P : Word → Bool := fun r => decide (V.acceptsOn x r)
  let G : Word → Bool := fun s => decide (6 * T + 1 ≤ blockCount P R S s)
  have hV₁_eval : ∀ (bigR y : Word),
      evalB emptyOracle V₁.prog.prog (pairWord (pairWord x bigR) y) = true ↔
        (fstWord y).length = M ∧
        ∀ i < k, 6 * T + 1 ≤ (List.range S).countP fun j =>
          let blk := ((wordXor ((bigR.drop (i * M)).take M) (fstWord y)).drop (j * R)).take R
          let wit := (decodeWordList (sndWord y))[i * S + j]?.getD []
          decide (wit.length ≤ W) && evalB emptyOracle V.prog.prog (pairWord (pairWord x blk) wit) := by
    intro bigR y
    simp only [V₁, fgmzsAmplifyVerifier, evalB, evalB_bEqLen, evalW, evalW_wCons, fstWord_pairWord,
      sndWord_pairWord, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      Nat.zero_add]
    rfl
  have hacc_iff : ∀ bigR : Word,
      V₁.acceptsOn x bigR ↔
        ∃ t ∈ wordsOfLen M,
          ∀ i < k, G (wordXor ((bigR.drop (i * M)).take M) t) = true := by
    intro bigR
    constructor
    · rintro ⟨y, _, hy⟩
      obtain ⟨htlen, hall⟩ := (hV₁_eval bigR y).mp hy
      refine ⟨fstWord y, (mem_wordsOfLen_iff M _).mpr htlen, fun i hi => ?_⟩
      simp only [G, blockCount]
      exact decide_eq_true <| (hall i hi).trans <| List.countP_mono_left fun j _ hj => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        exact decide_eq_true ⟨(decodeWordList (sndWord y))[i * S + j]?.getD [], hj.1, hj.2⟩
    · rintro ⟨t, ht, hall⟩
      have htlen : t.length = M := (mem_wordsOfLen_iff M t).mp ht
      let pickWit : Nat → Nat → Word := fun i j =>
        let blk := ((wordXor ((bigR.drop (i * M)).take M) t).drop (j * R)).take R
        if h : V.acceptsOn x blk then Classical.choose h else []
      have hpick_len : ∀ i j, (pickWit i j).length ≤ W := fun i j => by
        dsimp only [pickWit]; split_ifs with h
        · exact (Classical.choose_spec h).1
        · simp
      let flatList : List Word :=
        (List.range k).flatMap fun i => (List.range S).map fun j => pickWit i j
      let proofs := encodeWordList flatList
      let y := pairWord t proofs
      have hflat_len : flatList.length = k * S := by
        simp [flatList, List.length_flatMap]
      have hflat_mem : ∀ w ∈ flatList, w.length ≤ W := by
        intro w hw; simp only [flatList, List.mem_flatMap, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨i, _, j, _, rfl⟩; exact hpick_len i j
      have hylen : y.length ≤ V₁.wLen x := by
        have hpL : proofs.length ≤ (k * S) * (2 * W + 1) := by
          simpa only [proofs, hflat_len] using encodeWordList_length_le hflat_mem
        simp only [y, pairWord_length, htlen]; omega
      have hflat_get : ∀ i < k, ∀ j < S, flatList[i * S + j]? = some (pickWit i j) := by
        intro i hi j hj
        have hgen : ∀ (m : Nat) (f : Nat → List Word),
            (∀ a, (f a).length = S) → ∀ a < m, ∀ b < S,
              ((List.range m).flatMap f)[a * S + b]? = (f a)[b]? := by
          intro m f hf; induction m with
          | zero => intro a ha; cases ha
          | succ m ihm =>
            intro a ha b hb
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            have hpre : ((List.range m).flatMap f).length = m * S := by
              simp [List.length_flatMap, hf]
            by_cases ham : a < m
            · have hlt : a * S + b < ((List.range m).flatMap f).length := by
                rw [hpre]
                have h1 : a + 1 ≤ m := ham
                have h2 : (a + 1) * S ≤ m * S := Nat.mul_le_mul_right S h1
                rw [Nat.succ_mul] at h2; omega
              rw [List.getElem?_append_left hlt]
              exact ihm a ham b hb
            · have haeq : a = m := by omega
              subst haeq
              rw [List.getElem?_append_right (by rw [hpre]; omega), hpre, Nat.add_sub_cancel_left]
        rw [hgen k (fun a => (List.range S).map fun b => pickWit a b) (fun _ => by simp) i hi j hj,
          List.getElem?_map, List.getElem?_eq_getElem (by simp [hj] : j < (List.range S).length),
          List.getElem_range, Option.map_some]
      refine ⟨y, hylen, (hV₁_eval bigR y).mpr ⟨by simp [y, htlen], fun i hi => ?_⟩⟩
      simp only [y, fstWord_pairWord, sndWord_pairWord]
      have hGi := hall i hi
      simp only [G, blockCount] at hGi
      have hGi' : 6 * T + 1 ≤ (List.range S).countP fun j =>
          P (((wordXor ((bigR.drop (i * M)).take M) t).drop (j * R)).take R) :=
        of_decide_eq_true hGi
      refine hGi'.trans (List.countP_mono_left fun j hj => ?_)
      have hjS : j < S := List.mem_range.mp hj
      intro hPj
      have hacc : V.acceptsOn x (((wordXor ((bigR.drop (i * M)).take M) t).drop (j * R)).take R) :=
        of_decide_eq_true hPj
      rw [show decodeWordList proofs = flatList from decodeWordList_encodeWordList flatList,
        hflat_get i hi j hjS, Option.getD_some]
      dsimp only [pickWit]; split_ifs
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact Classical.choose_spec hacc
  constructor
  · -- Completeness = 1
    intro hLx bigR hbigRlen
    have hcomp := (hV x).1 hLx
    have hP : 2 * 2 ^ R ≤ 3 * ((wordsOfLen R).filter P).length := hcomp
    have htail := majority_amp_complete_tail P R T hP
    have hsmall : k * ((wordsOfLen M).filter fun s => !G s).length < 2 ^ M := by
      have hklt : k < 2 ^ T := fgmzs_shift_lt_two_pow R
      by_cases h0 : ((wordsOfLen M).filter fun s => !G s).length = 0
      · rw [h0, Nat.mul_zero]; positivity
      · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hklt (Nat.pos_of_ne_zero h0)) htail
    let rs : List Word := (List.range k).map fun i => (bigR.drop (i * M)).take M
    have hrslen : rs.length = k := by simp [rs]
    have hrs_each : ∀ r ∈ rs, r.length = M := by
      intro r hr; simp only [rs, List.mem_map, List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩
      have hle : i * M + M ≤ bigR.length := by
        have h1 : (i + 1) * M ≤ k * M := Nat.mul_le_mul_right M hi
        rw [Nat.succ_mul] at h1; omega
      simp only [List.length_take, List.length_drop]; omega
    obtain ⟨t, htlen, hgood⟩ := exists_good_xorShift M (fun s => !G s) rs hrs_each
      (by rwa [hrslen])
    refine (hacc_iff bigR).mpr ⟨t, (mem_wordsOfLen_iff M t).mpr htlen, fun i hi => ?_⟩
    have hmem : (bigR.drop (i * M)).take M ∈ rs :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hf := hgood _ hmem
    simpa using hf
  · -- Soundness ≤ 1/3
    intro hLx
    have hsnd := (hV x).2 hLx
    have hP : 3 * ((wordsOfLen R).filter P).length ≤ 2 ^ R := hsnd
    have htail := majority_amp_tail_bound P R T hP
    have hG4 : 4 * ((wordsOfLen M).filter G).length ≤ 2 ^ M := by
      have hmono : ((wordsOfLen M).filter G).length ≤
          ((wordsOfLen M).filter fun r => decide (6 * T ≤ blockCount P R S r)).length := by
        have hgen : ∀ l : List Word,
            (l.filter G).length ≤ (l.filter fun r => decide (6 * T ≤ blockCount P R S r)).length := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.filter_cons]
            by_cases h1 : 6 * T + 1 ≤ blockCount P R S a
            · have h2 : 6 * T ≤ blockCount P R S a := by omega
              simp [G, h1, h2, ih]
            · simp only [G, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · exact Nat.le_succ_of_le ih
              · exact ih
        exact hgen (wordsOfLen M)
      have h4le : 4 ≤ 2 ^ T := by
        have : 2 ^ 2 ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) (by dsimp only [T]; omega)
        simpa using this
      calc 4 * ((wordsOfLen M).filter G).length
          ≤ 2 ^ T * ((wordsOfLen M).filter G).length := Nat.mul_le_mul_right _ h4le
        _ ≤ 2 ^ T * ((wordsOfLen M).filter fun r => decide (6 * T ≤ blockCount P R S r)).length :=
            Nat.mul_le_mul_left _ hmono
        _ ≤ 2 ^ M := htail
    have hsnd_blocks := sound_xorShift_blocks M G hG4
    let Q : Word → Bool := fun bigR =>
      (wordsOfLen M).any fun t =>
        (List.range k).all fun i => G (wordXor ((bigR.drop (i * M)).take M) t)
    have hQeq : ∀ bigR : Word, decide (V₁.acceptsOn x bigR) = Q bigR := fun bigR => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hacc_iff bigR, Q, List.any_eq_true, List.all_eq_true,
        List.mem_range]
    have hQpref : ∀ bigR : Word, bigR.length = V₁.rLen x → Q bigR = Q (bigR.take (k * M)) := by
      intro bigR _
      apply Bool.eq_iff_iff.mpr
      simp only [Q, List.any_eq_true, List.all_eq_true, List.mem_range]
      refine exists_congr fun t => and_congr_right fun _ =>
        forall_congr' fun i => imp_congr_right fun hi => ?_
      have hslice : ((bigR.take (k * M)).drop (i * M)).take M = (bigR.drop (i * M)).take M := by
        rw [List.drop_take, List.take_take]
        have h1 : (i + 1) * M ≤ k * M := Nat.mul_le_mul_right M hi
        rw [Nat.succ_mul] at h1
        rw [Nat.min_eq_left (by omega)]
      rw [hslice]
    have hcnt : V₁.acceptCount x = ((wordsOfLen (k * M)).filter Q).length * 2 ^ (V₁.rLen x - k * M) := by
      unfold AMVerifier.acceptCount; classical
      have hfEq : ((wordsOfLen (V₁.rLen x)).filter fun r => decide (V₁.acceptsOn x r)) =
          (wordsOfLen (V₁.rLen x)).filter Q :=
        List.filter_congr fun r _ => by convert hQeq r
      rw [hfEq, filter_wordsOfLen_prefix hkM_le Q hQpref]
    have hpowR : 2 ^ V₁.rLen x = 2 ^ (k * M) * 2 ^ (V₁.rLen x - k * M) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hkM_le]
    rw [hcnt, hpowR]
    calc 3 * (((wordsOfLen (k * M)).filter Q).length * 2 ^ (V₁.rLen x - k * M))
        = (3 * ((wordsOfLen (k * M)).filter Q).length) * 2 ^ (V₁.rLen x - k * M) := by ring
      _ ≤ 2 ^ (k * M) * 2 ^ (V₁.rLen x - k * M) := Nat.mul_le_mul_right _ hsnd_blocks

/-- Complement corollary: `L ∈ co-AM → L ∈ co-AM₁`. -/
theorem fgmzs_inCoAM_to_inCoAM1 {L : Word → Bool} (h : InCoAM L) : InCoAM1 L :=
  fgmzs_inAM_to_inAM1 h

/-! ## Section 2: Schöning's Master Low-Hierarchy Theorem (`NP ∩ co-AM ⊆ L_2`) and `GI ∈ L_2` -/

/-- Query-trace congruence: if `A₁` and `A₂` agree on every query issued under `A₁`, they issue
the exact same query list. -/
theorem queries_congr_queries_mutual (A₁ A₂ : Word → Bool) :
    (∀ (e : OracleWordProg) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) → queriesW A₁ e x = queriesW A₂ e x) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) → queriesB A₁ p x = queriesB A₂ p x) := by
  have hev := eval_congr_queries_mutual A₁ A₂
  have hW : ∀ (e : OracleWordProg) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) → queriesW A₁ e x = queriesW A₂ e x := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) →
        queriesW A₁ e x = queriesW A₂ e x)
      (motive_2 := fun p => ∀ x, (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) →
        queriesB A₁ p x = queriesB A₂ p x)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => ih x h) (fun _ ih x h => ih x h)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ _ ih x h => ih x h)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => ih x h)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => ih x h)
      (fun eS eB eI eStep ihS ihB ihI ihSt x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        have hS := ihS x fun q hq => h q (Or.inl (Or.inl (Or.inl hq)))
        have hB := ihB x fun q hq => h q (Or.inl (Or.inl (Or.inr hq)))
        have hI := ihI x fun q hq => h q (Or.inl (Or.inr hq))
        have heS := hev.1 eS x fun q hq => h q (Or.inl (Or.inl (Or.inl hq)))
        have heB := hev.1 eB x fun q hq => h q (Or.inl (Or.inl (Or.inr hq)))
        have heI := hev.1 eI x fun q hq => h q (Or.inl (Or.inr hq))
        rw [hS, hB, hI, ← heS, ← heB, ← heI]
        congr 1
        have hloop : ∀ k,
            (∀ q ∈ runIterQueries
              (fun i acc => evalW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (fun i acc => queriesW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x), A₁ q = A₂ q) →
            runIter (fun i acc => evalW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x) =
            runIter (fun i acc => evalW A₂ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x) ∧
            runIterQueries
              (fun i acc => evalW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (fun i acc => queriesW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x) =
            runIterQueries
              (fun i acc => evalW A₂ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (fun i acc => queriesW A₂ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x) := by
          intro k; induction k with
          | zero => intro _; exact ⟨rfl, rfl⟩
          | succ k ihk =>
            intro hqk; simp only [runIterQueries, List.mem_append] at hqk
            obtain ⟨ihr, ihq⟩ := ihk fun q hq => hqk q (Or.inl hq)
            refine ⟨?_, ?_⟩
            · simp only [runIter, ← ihr]; congr 1
              exact hev.1 eStep _ fun q hq => hqk q (Or.inr hq)
            · simp only [runIterQueries, ← ihr, ihq]; congr 1
              exact ihSt _ fun q hq => hqk q (Or.inr hq)
        exact (hloop _ fun q hq => h q (Or.inr hq)).2)
      (fun b _ _ ihb ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        have hb := ihb x fun q hq => h q (Or.inl hq)
        have heb := hev.2 b x fun q hq => h q (Or.inl hq)
        rw [hb, ← heb]; congr 1; split_ifs with hc
        · exact ih₁ x fun q hq => h q (Or.inr (by simpa [hc] using hq))
        · exact ih₂ x fun q hq => h q (Or.inr (by simpa [hc] using hq)))
      (fun _ e₂ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h ⊢
        have h2 := ih₂ x fun q hq => h q (Or.inl hq)
        have he2 := hev.1 e₂ x fun q hq => h q (Or.inl hq)
        rw [h2, ← he2]; congr 1; exact ih₁ _ fun q hq => h q (Or.inr hq))
      (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => ih x h)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h ⊢
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq)) (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun e ih x h => by
        simp only [queriesB, List.mem_append, List.mem_singleton] at h ⊢
        rw [ih x fun q hq => h q (Or.inl hq), hev.1 e x fun q hq => h q (Or.inl hq)])
      (fun eB _ ihB ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h ⊢
        rw [ihB x fun q hq => h q (Or.inl hq), ← hev.1 eB x fun q hq => h q (Or.inl hq)]
        congr 1; refine List.flatMap_congr fun i hi =>
          ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩))
      (fun eB _ ihB ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h ⊢
        rw [ihB x fun q hq => h q (Or.inl hq), ← hev.1 eB x fun q hq => h q (Or.inl hq)]
        congr 1; refine List.flatMap_congr fun i hi =>
          ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩))
      (fun eB eT _ ihB ihT ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h ⊢
        rw [ihB x fun q hq => h q (Or.inl (Or.inl hq)), ihT x fun q hq => h q (Or.inl (Or.inr hq)),
          ← hev.1 eB x fun q hq => h q (Or.inl (Or.inl hq))]
        congr 1; refine List.flatMap_congr fun i hi =>
          ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩))
      (fun eL _ ihL ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap] at h ⊢
        rw [ihL x fun q hq => h q (Or.inl hq), ← hev.1 eL x fun q hq => h q (Or.inl hq)]
        congr 1; refine List.flatMap_congr fun w hw =>
          ihp _ fun q hq => h q (Or.inr ⟨w, hw, hq⟩))
      (fun _ e ihp ihe x h => by
        simp only [queriesB, List.mem_append] at h ⊢
        rw [ihe x fun q hq => h q (Or.inl hq), ← hev.1 e x fun q hq => h q (Or.inl hq)]
        congr 1; exact ihp _ fun q hq => h q (Or.inr hq))
      e
  refine ⟨hW, fun p x h => ?_⟩
  have heq := hW (.ite p (.const []) (.const [])) x (by
    intro q hq; simp only [queriesW, List.mem_append] at hq
    rcases hq with hq | hq
    · exact h q hq
    · split_ifs at hq <;> simp at hq)
  simp only [queriesW, List.append_nil, ite_self] at heq
  exact heq

/-- Enumerates all binary words of length at most `W`. -/
def allWordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | W + 1 => allWordsUpTo W ++ wordsOfLen (W + 1)

/-- Membership in `allWordsUpTo W` is exact `w.length ≤ W`. -/
@[simp] theorem mem_allWordsUpTo (W : Nat) (w : Word) : w ∈ allWordsUpTo W ↔ w.length ≤ W := by
  induction W with
  | zero => simp [allWordsUpTo]
  | succ W ih =>
    simp only [allWordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
    omega

/-- Strict cardinality bound `(allWordsUpTo W).length < 2 ^ (W + 1)`. -/
theorem allWordsUpTo_length_lt (W : Nat) : (allWordsUpTo W).length < 2 ^ (W + 1) := by
  induction W with
  | zero => decide
  | succ W ih =>
    simp only [allWordsUpTo, List.length_append, wordsOfLen_length, Nat.pow_succ]
    omega

/-- `S`-fold `AND` repetition of a `≤ 1/3`-sound predicate decays soundness to `≤ 3^{-S}`. -/
theorem and_blocks_soundness (P : Word → Bool) (R S : Nat)
    (hP : 3 * ((wordsOfLen R).filter P).length ≤ 2 ^ R) :
    3 ^ S * ((wordsOfLen (S * R)).filter fun bigR =>
        (List.range S).all fun j => P ((bigR.drop (j * R)).take R)).length ≤
      2 ^ (S * R) := by
  rw [filter_wordsOfLen_all_blocks R S P, ← Nat.mul_pow]
  calc (3 * ((wordsOfLen R).filter P).length) ^ S ≤ (2 ^ R) ^ S := Nat.pow_le_pow_left hP S
    _ = 2 ^ (S * R) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- **Schöning's Perfect-Completeness `Π_2^{P, L} ⊆ Π_2^P` Theorem (`sch88_np_inter_coam1_in_Pi2`):**
For every `L ∈ NP ∩ co-AM₁`, every `Π_2^{P, L}` language collapses to unrelativized `Π_2^P` via
positive `NP` query certification, `S`-fold `co-AM₁` negative query amplification, and a single
pure-`ℕ` union bound over all bounded `(v, posTable)` candidates. -/
theorem sch88_np_inter_coam1_in_Pi2 {L : Word → Bool} (hNP : InNP0 L) (hCoAM1 : InCoAM1 L)
    {B : Word → Bool} (hB : InPi2 L B) : InPi2 emptyOracle B := by
  rcases hNP with ⟨pL, cL, dL, hpL⟩
  rcases hCoAM1 with ⟨V, hV⟩
  rcases hB with ⟨p, cB, dB, hpB⟩
  -- Strip any dead queries from `pL` (which is evaluated under `emptyOracle`).
  let pLFree : OracleBoolProg := .comp (substB (.const false) pL) (.pair (.const []) .id)
  have hpLFree : IsOracleFreeB pLFree :=
    ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 pL, trivial, trivial⟩
  have hpL_eval : ∀ z : Word, evalB emptyOracle pLFree z = evalB emptyOracle pL z := fun z => by
    simp only [pLFree, evalB, evalW]; exact (eval_subst_mutual emptyOracle (.const false) []).2 pL z
  -- Uniform polynomial query bounds on `p` from `poly_bounds_mutual`.
  obtain ⟨cp, dp, hpb⟩ := poly_bounds_mutual.2 p
  -- Derive uniform polynomial bounds in `|x| + 1`.
  let dBase := max dB 1
  let cIn := 6 * cB + 7
  let cQ := cp * (cIn + 1) ^ dp + 1
  let dQ := dBase * dp
  let dRmax := dQ * V.rDeg
  let cRmax := V.rCoeff * (cQ + 1) ^ V.rDeg + 1
  let dWmax := dQ * V.wDeg
  let cWmax := V.wCoeff * (cQ + 1) ^ V.wDeg + 1
  let dWL := dQ * dL
  let cWL := cL * (cQ + 1) ^ dL + 1
  let dBpos := dQ + max dQ dWL
  let cBpos := cQ * (4 * cQ + 2 * cWL + 3) + 1
  let dCand := max dB dBpos
  let cCand := 2 * cB + cBpos + 1
  let dS := dCand
  let cS := cCand + 2
  -- Polynomials for `uBig` and `vBig` length bounds.
  let dAll := max (max dB (dS + dRmax)) (max dBpos (dQ + dS + max dQ dWmax))
  let cUBig := 2 * cB + 1 + cS * cRmax
  let cBneg := cQ * (4 * cQ + 2 * (cS * (2 * cWmax + 1)) + 3) + 1
  let cVBig := 2 * cCand + 1 + cBneg
  let cTot := max cUBig cVBig + 1
  -- Build the concrete oracle-free verifier on `pairWord (pairWord x uBig) vBig`.
  -- `uBig` encodes `u = fst uBig`, `bigR = snd uBig`.
  -- `vBig` encodes `cand = fst vBig = pairWord v posTable`, `negProofs = snd vBig`.
  let xE : OracleWordProg := .fst (.fst .id)
  let uBigE : OracleWordProg := .snd (.fst .id)
  let vBigE : OracleWordProg := .snd .id
  let uE : OracleWordProg := .fst uBigE
  let bigRE : OracleWordProg := .snd uBigE
  let candE : OracleWordProg := .fst vBigE
  let vE : OracleWordProg := .fst candE
  let posE : OracleWordProg := .snd candE
  let negE : OracleWordProg := .snd vBigE
  let UE : OracleWordProg := .polyPad cB dB xE
  let RmaxE : OracleWordProg := .polyPad cRmax dRmax xE
  let SE : OracleWordProg := .polyPad cS dS xE
  let SRmaxE : OracleWordProg := .unaryMul SE RmaxE
  let BposE : OracleWordProg := .polyPad cBpos dBpos xE
  -- Context `ctx := pairWord (pairWord x bigR) (pairWord posTable negProofs)`.
  let ctxE : OracleWordProg := .pair (.pair xE bigRE) (.pair posE negE)
  let zE : OracleWordProg := .pair (.pair xE uE) vE
  -- Oracle simulator `opPos` on `pairWord ctx q`: checks `∃ e ∈ decodeWordList posTable, fst e = q`.
  let opPos : OracleBoolProg :=
    bAnyEntries (.fst (.snd (.fst .id))) (.eq (.fst (.snd .id)) (.snd (.fst .id)))
  have hopPosFree : IsOracleFreeB opPos := by
    simp [opPos, bAnyEntries, IsOracleFreeB, IsOracleFreeW]
  -- Positive-table validator on `pairWord posTable e` (`e ∈ decodeWordList posTable`):
  -- feeds `pairWord (fst e) (snd e)` directly to `pLFree`, so soundness holds unconditionally.
  let posEntryOk : OracleBoolProg :=
    .and (.leLen (.snd (.snd .id)) (.polyPad cL dL (.fst (.snd .id))))
      (.comp pLFree (.pair (.fst (.snd .id)) (.snd (.snd .id))))
  let posTableOk : OracleBoolProg :=
    .and (.leLen posE BposE) (.allEntries posE posEntryOk)
  -- Negative query checker `cqNeg` on `pairWord ctx q`:
  -- `opPos(ctx, q) ∨ ∃ e ∈ decodeWordList negProofs, fst e = q ∧ ∀ j < S(x), V(q, blk_j, wit_j)`.
  let c1 : OracleWordProg := .fst (.fst .id)
  let q1 : OracleWordProg := .snd (.fst .id)
  let e1 : OracleWordProg := .snd .id
  let x1 : OracleWordProg := .fst (.fst c1)
  let S1 : OracleWordProg := .polyPad cS dS x1
  let j2 : OracleWordProg := .snd .id
  let root2 : OracleWordProg := .fst .id
  let c2 : OracleWordProg := .fst (.fst root2)
  let q2 : OracleWordProg := .snd (.fst root2)
  let e2 : OracleWordProg := .snd root2
  let x2 : OracleWordProg := .fst (.fst c2)
  let bigR2 : OracleWordProg := .snd (.fst c2)
  let Rmax2 : OracleWordProg := .polyPad cRmax dRmax x2
  let rLenQ2 : OracleWordProg := .polyPad V.rCoeff V.rDeg q2
  let wLenQ2 : OracleWordProg := .polyPad V.wCoeff V.wDeg q2
  let blk2 : OracleWordProg := .takeLen rLenQ2 (.takeLen Rmax2 (.dropLen (.unaryMul j2 Rmax2) bigR2))
  let wit2 : OracleWordProg := .nthEntry (.snd e2) j2
  let cqNeg : OracleBoolProg :=
    bOr opPos
      (bAnyEntries (.snd (.snd (.fst .id)))
        (.and (.eq (.fst e1) q1)
          (.allRange S1
            (.and (.leLen wit2 wLenQ2)
              (.comp V.prog.prog (.pair (.pair q2 blk2) wit2))))))
  have hcqNegFree : IsOracleFreeB cqNeg := by
    dsimp only [cqNeg, bOr, bAnyEntries, e1, q1, c1, x1, S1, j2, root2, c2, q2, e2, x2, bigR2,
      Rmax2, rLenQ2, wLenQ2, blk2, wit2]
    simp [hopPosFree, V.prog.oracleFree, IsOracleFreeB, IsOracleFreeW]
  let uGuard : OracleBoolProg := .and (.leLen uE UE) (bEqLen bigRE SRmaxE)
  let simProg : OracleBoolProg :=
    bOr (.not uGuard)
      (.and (.leLen vE UE)
        (.and posTableOk
          (.and (.comp (substB opPos p) (.pair ctxE zE))
            (.comp (checkQueriesB opPos cqNeg p) (.pair ctxE zE)))))
  refine ⟨simProg, cTot, dAll, fun x => ?_⟩
  -- Abbreviations for numeric bounds at input `x`.
  set U := cB * (x.length + 1) ^ dB
  set Q := cQ * (x.length + 1) ^ dQ
  set Rmax := cRmax * (x.length + 1) ^ dRmax
  set Wmax := cWmax * (x.length + 1) ^ dWmax
  set WL := cWL * (x.length + 1) ^ dWL
  set Bpos := cBpos * (x.length + 1) ^ dBpos
  set Cand := cCand * (x.length + 1) ^ dCand
  set S := cS * (x.length + 1) ^ dS
  set mTot := cTot * (x.length + 1) ^ dAll
  have hPowPos : ∀ d, 1 ≤ (x.length + 1) ^ d := fun d => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hPowMono : ∀ {a b}, a ≤ b → (x.length + 1) ^ a ≤ (x.length + 1) ^ b :=
    fun hab => Nat.pow_le_pow_right (Nat.succ_pos _) hab
  -- Uniform query-count and query-length bounds on `p` whenever `|u| ≤ U` and `|v| ≤ U`.
  have hqBounds : ∀ (A : Word → Bool) (u v : Word), u.length ≤ U → v.length ≤ U →
      (queriesB A p (pairWord (pairWord x u) v)).length ≤ Q ∧
      ∀ q ∈ queriesB A p (pairWord (pairWord x u) v),
        q.length ≤ Q ∧ V.rLen q ≤ Rmax ∧ V.wLen q ≤ Wmax ∧ cL * (q.length + 1) ^ dL ≤ WL := by
    intro A u v hu hv
    have hxD : x.length ≤ (x.length + 1) ^ dBase := by
      have : x.length + 1 ≤ (x.length + 1) ^ dBase := by
        simpa using hPowMono (Nat.le_max_right dB 1)
      omega
    have hUD : U ≤ cB * (x.length + 1) ^ dBase :=
      Nat.mul_le_mul_left cB (hPowMono (Nat.le_max_left dB 1))
    have h1D : 1 ≤ (x.length + 1) ^ dBase := hPowPos dBase
    have hin : (pairWord (pairWord x u) v).length ≤ cIn * (x.length + 1) ^ dBase := by
      have hdist : cIn * (x.length + 1) ^ dBase =
          6 * (cB * (x.length + 1) ^ dBase) + 7 * (x.length + 1) ^ dBase := by
        dsimp only [cIn]; ring
      simp only [pairWord_length]; omega
    obtain ⟨_, hql, hqm⟩ := hpb A (pairWord (pairWord x u) v)
    have hcp : cp * ((pairWord (pairWord x u) v).length + 1) ^ dp ≤ Q := by
      have h1 := poly_comp_le (c₁ := cp) (d₁ := dp) hin
      have h2 : cp * (cIn + 1) ^ dp ≤ cQ := by dsimp only [cQ]; omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    refine ⟨hql.trans hcp, fun q hq => ?_⟩
    have hqL : q.length ≤ Q := (hqm q hq).trans hcp
    refine ⟨hqL, ?_, ?_, ?_⟩
    · have h1 := poly_comp_le (c₁ := V.rCoeff) (d₁ := V.rDeg) hqL
      have h2 : V.rCoeff * (cQ + 1) ^ V.rDeg ≤ cRmax := by dsimp only [cRmax]; omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    · have h1 := poly_comp_le (c₁ := V.wCoeff) (d₁ := V.wDeg) hqL
      have h2 : V.wCoeff * (cQ + 1) ^ V.wDeg ≤ cWmax := by dsimp only [cWmax]; omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    · have h1 := poly_comp_le (c₁ := cL) (d₁ := dL) hqL
      have h2 : cL * (cQ + 1) ^ dL ≤ cWL := by dsimp only [cWL]; omega
      exact h1.trans (Nat.mul_le_mul_right _ h2)
  -- Helper bounds on `uBig`, `Cand`, `S`, `Bpos`, `mTot`.
  have hBpos_bound : Q * (2 * (2 * Q + 1 + WL) + 1) ≤ Bpos := by
    have hQ1 : Q ≤ cQ * (x.length + 1) ^ max dQ dWL :=
      Nat.mul_le_mul_left cQ (hPowMono (Nat.le_max_left _ _))
    have hWL1 : WL ≤ cWL * (x.length + 1) ^ max dQ dWL :=
      Nat.mul_le_mul_left cWL (hPowMono (Nat.le_max_right _ _))
    have h1M : 1 ≤ (x.length + 1) ^ max dQ dWL := hPowPos _
    have hinner : 2 * (2 * Q + 1 + WL) + 1 ≤ (4 * cQ + 2 * cWL + 3) * (x.length + 1) ^ max dQ dWL := by
      have hdist : (4 * cQ + 2 * cWL + 3) * (x.length + 1) ^ max dQ dWL =
          4 * (cQ * (x.length + 1) ^ max dQ dWL) + 2 * (cWL * (x.length + 1) ^ max dQ dWL) +
          3 * (x.length + 1) ^ max dQ dWL := by ring
      omega
    calc Q * (2 * (2 * Q + 1 + WL) + 1)
        ≤ (cQ * (x.length + 1) ^ dQ) * ((4 * cQ + 2 * cWL + 3) * (x.length + 1) ^ max dQ dWL) :=
          Nat.mul_le_mul (Nat.le_refl _) hinner
      _ = (cQ * (4 * cQ + 2 * cWL + 3)) * (x.length + 1) ^ dBpos := by
          dsimp only [dBpos]; rw [Nat.pow_add]; ring
      _ ≤ Bpos := Nat.mul_le_mul_right _ (by dsimp only [cBpos]; omega)
  have hCand_bound : 2 * U + 1 + Bpos ≤ Cand := by
    have h1 := hPowPos dCand
    have hU' : U ≤ cB * (x.length + 1) ^ dCand :=
      Nat.mul_le_mul_left cB (hPowMono (Nat.le_max_left _ _))
    have hB' : Bpos ≤ cBpos * (x.length + 1) ^ dCand :=
      Nat.mul_le_mul_left cBpos (hPowMono (Nat.le_max_right _ _))
    have hdist : cCand * (x.length + 1) ^ dCand =
        2 * (cB * (x.length + 1) ^ dCand) + cBpos * (x.length + 1) ^ dCand +
          (x.length + 1) ^ dCand := by dsimp only [cCand]; ring
    dsimp only [Cand]; omega
  have hS_ge : Cand + 2 ≤ S := by
    have h1 := hPowPos dCand
    have hdist : cS * (x.length + 1) ^ dCand =
        cCand * (x.length + 1) ^ dCand + 2 * (x.length + 1) ^ dCand := by dsimp only [cS]; ring
    dsimp only [S, dS, Cand]; omega
  have hUBig_le : 2 * U + 1 + S * Rmax ≤ mTot := by
    have h1 := hPowPos dAll
    have hU' : U ≤ cB * (x.length + 1) ^ dAll :=
      Nat.mul_le_mul_left cB (hPowMono (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hSR : S * Rmax ≤ (cS * cRmax) * (x.length + 1) ^ dAll := by
      calc S * Rmax = (cS * cRmax) * (x.length + 1) ^ (dS + dRmax) := by
              dsimp only [S, Rmax]; rw [Nat.pow_add]; ring
        _ ≤ (cS * cRmax) * (x.length + 1) ^ dAll :=
              Nat.mul_le_mul_left _ (hPowMono (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
    have hdist : cUBig * (x.length + 1) ^ dAll =
        2 * (cB * (x.length + 1) ^ dAll) + (x.length + 1) ^ dAll +
          (cS * cRmax) * (x.length + 1) ^ dAll := by dsimp only [cUBig]; ring
    have hc : cUBig ≤ cTot := le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
    have hle : cUBig * (x.length + 1) ^ dAll ≤ mTot := Nat.mul_le_mul_right _ hc
    omega
  have hVBig_le : 2 * Cand + 1 + Q * (2 * (2 * Q + 1 + S * (2 * Wmax + 1)) + 1) ≤ mTot := by
    have h1 := hPowPos dAll
    have hC' : Cand ≤ cCand * (x.length + 1) ^ dAll := by
      have hdC : dCand ≤ dAll :=
        max_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
          (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      exact Nat.mul_le_mul_left cCand (hPowMono hdC)
    have hBneg : Q * (2 * (2 * Q + 1 + S * (2 * Wmax + 1)) + 1) ≤
        cBneg * (x.length + 1) ^ dAll := by
      let dM := max dQ dWmax
      have h1M := hPowPos dM
      have h1SM := hPowPos (dS + dM)
      have hQ1 : Q ≤ cQ * (x.length + 1) ^ (dS + dM) :=
        Nat.mul_le_mul_left cQ (hPowMono (le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)))
      have hW1 : Wmax ≤ cWmax * (x.length + 1) ^ dM :=
        Nat.mul_le_mul_left cWmax (hPowMono (Nat.le_max_right _ _))
      have h2W1 : 2 * Wmax + 1 ≤ (2 * cWmax + 1) * (x.length + 1) ^ dM := by
        have : (2 * cWmax + 1) * (x.length + 1) ^ dM =
            2 * (cWmax * (x.length + 1) ^ dM) + (x.length + 1) ^ dM := by ring
        omega
      have hSW : S * (2 * Wmax + 1) ≤ (cS * (2 * cWmax + 1)) * (x.length + 1) ^ (dS + dM) := by
        calc S * (2 * Wmax + 1) ≤ (cS * (x.length + 1) ^ dS) * ((2 * cWmax + 1) * (x.length + 1) ^ dM) :=
              Nat.mul_le_mul (Nat.le_refl _) h2W1
          _ = (cS * (2 * cWmax + 1)) * (x.length + 1) ^ (dS + dM) := by rw [Nat.pow_add]; ring
      have hinner : 2 * (2 * Q + 1 + S * (2 * Wmax + 1)) + 1 ≤
          (4 * cQ + 2 * (cS * (2 * cWmax + 1)) + 3) * (x.length + 1) ^ (dS + dM) := by
        have hdist : (4 * cQ + 2 * (cS * (2 * cWmax + 1)) + 3) * (x.length + 1) ^ (dS + dM) =
            4 * (cQ * (x.length + 1) ^ (dS + dM)) +
              2 * ((cS * (2 * cWmax + 1)) * (x.length + 1) ^ (dS + dM)) +
              3 * (x.length + 1) ^ (dS + dM) := by ring
        omega
      calc Q * (2 * (2 * Q + 1 + S * (2 * Wmax + 1)) + 1)
          ≤ (cQ * (x.length + 1) ^ dQ) *
              ((4 * cQ + 2 * (cS * (2 * cWmax + 1)) + 3) * (x.length + 1) ^ (dS + dM)) :=
            Nat.mul_le_mul (Nat.le_refl _) hinner
        _ = (cQ * (4 * cQ + 2 * (cS * (2 * cWmax + 1)) + 3)) * (x.length + 1) ^ (dQ + dS + dM) := by
            rw [Nat.add_assoc dQ dS dM, Nat.pow_add]; ring
        _ ≤ cBneg * (x.length + 1) ^ dAll := by
            have hc' : cQ * (4 * cQ + 2 * (cS * (2 * cWmax + 1)) + 3) ≤ cBneg := by
              dsimp only [cBneg]; omega
            have hd' : dQ + dS + dM ≤ dAll := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            exact Nat.mul_le_mul hc' (hPowMono hd')
    have hdist : cVBig * (x.length + 1) ^ dAll =
        2 * (cCand * (x.length + 1) ^ dAll) + (x.length + 1) ^ dAll +
          cBneg * (x.length + 1) ^ dAll := by dsimp only [cVBig]; ring
    have hc : cVBig ≤ cTot := le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
    have hle : cVBig * (x.length + 1) ^ dAll ≤ mTot := Nat.mul_le_mul_right _ hc
    omega
  -- Semantic characterization of `opPos`, `posTableOk`, `cqNeg`, and `simProg`.
  let Opos : Word → Word → Bool := fun posTable q =>
    (decodeWordList posTable).any fun e => fstWord e == q
  have hopPos_eval : ∀ (bigR posTable negProofs q : Word),
      evalB emptyOracle opPos (pairWord (pairWord (pairWord x bigR) (pairWord posTable negProofs)) q) =
        Opos posTable q := fun _ _ _ _ => by
    simp [opPos, Opos, evalB, evalW]
  have hposOk_sound : ∀ (posTable : Word),
      (posTable.length ≤ Bpos ∧ ∀ e ∈ decodeWordList posTable,
        (sndWord e).length ≤ cL * ((fstWord e).length + 1) ^ dL ∧
          evalB emptyOracle pL (pairWord (fstWord e) (sndWord e)) = true) →
      ∀ q : Word, Opos posTable q = true → L q = true := by
    intro posTable ⟨_, hall⟩ q hq
    simp only [Opos, List.any_eq_true, beq_iff_eq] at hq
    rcases hq with ⟨e, he, rfl⟩
    obtain ⟨hwl, hacc⟩ := hall e he
    exact (hpL (fstWord e)).mpr ⟨sndWord e, hwl, hacc⟩
  -- Unpacked evaluation of `simProg` on `pairWord (pairWord x uBig) vBig`.
  have hsim_eval : ∀ (uBig vBig : Word),
      evalB emptyOracle simProg (pairWord (pairWord x uBig) vBig) = true ↔
        let u := fstWord uBig
        let bigR := sndWord uBig
        let cand := fstWord vBig
        let v := fstWord cand
        let posTable := sndWord cand
        let negProofs := sndWord vBig
        (u.length ≤ U ∧ bigR.length = S * Rmax) →
          v.length ≤ U ∧
          posTable.length ≤ Bpos ∧
          (∀ e ∈ decodeWordList posTable,
            (sndWord e).length ≤ cL * ((fstWord e).length + 1) ^ dL ∧
              evalB emptyOracle pL (pairWord (fstWord e) (sndWord e)) = true) ∧
          evalB (Opos posTable) p (pairWord (pairWord x u) v) = true ∧
          ∀ q ∈ queriesB (Opos posTable) p (pairWord (pairWord x u) v),
            Opos posTable q = true ∨
              ∃ e ∈ decodeWordList negProofs,
                fstWord e = q ∧
                ∀ j < S,
                  let wit := (decodeWordList (sndWord e))[j]?.getD []
                  let blk := ((bigR.drop (j * Rmax)).take Rmax).take (V.rLen q)
                  wit.length ≤ V.wLen q ∧
                    evalB emptyOracle V.prog.prog (pairWord (pairWord q blk) wit) = true := by
    intro uBig vBig
    let u := fstWord uBig
    let bigR := sndWord uBig
    let cand := fstWord vBig
    let v := fstWord cand
    let posTable := sndWord cand
    let negProofs := sndWord vBig
    let ctx := pairWord (pairWord x bigR) (pairWord posTable negProofs)
    let z := pairWord (pairWord x u) v
    have hsub := (eval_subst_mutual emptyOracle opPos ctx).2 p z
    have hchk := (eval_checkQueries_mutual opPos cqNeg ctx).2 p z
    have hOeq : (fun q => evalB emptyOracle opPos (pairWord ctx q)) = Opos posTable :=
      funext fun q => hopPos_eval bigR posTable negProofs q
    rw [hOeq] at hsub hchk
    have hcq_iff : ∀ q : Word,
        evalB emptyOracle cqNeg (pairWord ctx q) = true ↔
          Opos posTable q = true ∨
            ∃ e ∈ decodeWordList negProofs,
              fstWord e = q ∧
              ∀ j < S,
                let wit := (decodeWordList (sndWord e))[j]?.getD []
                let blk := ((bigR.drop (j * Rmax)).take Rmax).take (V.rLen q)
                wit.length ≤ V.wLen q ∧
                  evalB emptyOracle V.prog.prog (pairWord (pairWord q blk) wit) = true := by
      intro q
      dsimp only [cqNeg, c1, q1, e1, x1, S1, j2, root2, c2, q2, e2, x2, bigR2, Rmax2, rLenQ2,
        wLenQ2, blk2, wit2]
      simp only [evalB, evalB_bOr, evalB_bAnyEntries, evalW, ctx, fstWord_pairWord,
        sndWord_pairWord, Bool.or_eq_true, hopPos_eval, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.length_replicate]
      rfl
    dsimp only [simProg, uGuard, posTableOk, posEntryOk, xE, uBigE, vBigE, uE, bigRE, candE, vE,
      posE, negE, UE, RmaxE, SE, SRmaxE, BposE, ctxE, zE]
    simp only [evalB, evalB_bOr, evalB_bEqLen, evalW, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, hpL_eval]
    rw [hsub, hchk]
    simp only [hcq_iff]
    tauto
  rw [hpB x]
  simp only [evalAlt]
  constructor
  · -- Completeness: `B x = true` ⇒ `Π_2^P` accepts.
    intro hAll uBig _huBigLen
    by_cases hguard : (fstWord uBig).length ≤ U ∧ (sndWord uBig).length = S * Rmax
    · rcases hguard with ⟨huLen, hbigRLen⟩
      set u := fstWord uBig
      set bigR := sndWord uBig
      obtain ⟨v, hvLen, hpAcc⟩ := hAll u huLen
      let qs := queriesB L p (pairWord (pairWord x u) v)
      obtain ⟨hqsLen, hqsEach⟩ := hqBounds L u v huLen hvLen
      let posEntries : List Word := (qs.filter fun q => L q).map fun q =>
        pairWord q (if h : L q = true then Classical.choose ((hpL q).mp h) else [])
      let posTable := encodeWordList posEntries
      have hpos_mem : ∀ e ∈ posEntries,
          e.length ≤ 2 * Q + 1 + WL ∧
          (sndWord e).length ≤ cL * ((fstWord e).length + 1) ^ dL ∧
          evalB emptyOracle pL (pairWord (fstWord e) (sndWord e)) = true := by
        intro e he
        simp only [posEntries, List.mem_map, List.mem_filter] at he
        rcases he with ⟨q, ⟨hq, hLq⟩, rfl⟩
        obtain ⟨hqL, _, _, hqWL⟩ := hqsEach q hq
        have hspec := Classical.choose_spec ((hpL q).mp hLq)
        have hdit : (if h : L q = true then Classical.choose ((hpL q).mp h) else []) =
            Classical.choose ((hpL q).mp hLq) := by split_ifs; rfl
        simp only [fstWord_pairWord, sndWord_pairWord, hdit, pairWord_length]
        exact ⟨by omega, hspec.1, hspec.2⟩
      have hposLen : posTable.length ≤ Bpos := by
        have h1 := encodeWordList_length_le (M := 2 * Q + 1 + WL) (fun e he => (hpos_mem e he).1)
        have hcnt : posEntries.length ≤ Q := by
          have : posEntries.length = (qs.filter fun q => L q).length := by simp [posEntries]
          rw [this]; exact (List.length_filter_le _ _).trans hqsLen
        exact h1.trans ((Nat.mul_le_mul_right _ hcnt).trans hBpos_bound)
      have hOpos_eq : ∀ q ∈ qs, Opos posTable q = L q := by
        intro q hq
        unfold Opos; rw [decodeWordList_encodeWordList]
        cases hLq : L q
        · apply Bool.eq_false_iff.mpr
          intro htrue; rw [List.any_eq_true] at htrue
          rcases htrue with ⟨e, he, hbeq⟩
          simp only [posEntries, List.mem_map, List.mem_filter] at he
          rcases he with ⟨q', ⟨_, hLq'⟩, rfl⟩
          simp only [fstWord_pairWord, beq_iff_eq] at hbeq
          subst hbeq; rw [hLq] at hLq'; cases hLq'
        · rw [List.any_eq_true]
          refine ⟨pairWord q (if h : L q = true then Classical.choose ((hpL q).mp h) else []),
            ?_, by simp⟩
          exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hLq⟩, rfl⟩
      have hpSim : evalB (Opos posTable) p (pairWord (pairWord x u) v) = true := by
        rw [← evalB_congr_queries (A₁ := L) (A₂ := Opos posTable) (fun q hq => (hOpos_eq q hq).symm)]
        exact hpAcc
      have hqSim : queriesB (Opos posTable) p (pairWord (pairWord x u) v) = qs :=
        ((queries_congr_queries_mutual L (Opos posTable)).2 p _
          (fun q hq => (hOpos_eq q hq).symm)).symm
      have hblkLen : ∀ (q : Word) (hq : q ∈ qs) (j : Nat), j < S →
          (((bigR.drop (j * Rmax)).take Rmax).take (V.rLen q)).length = V.rLen q := by
        intro q hq j hj
        obtain ⟨_, hqR, _, _⟩ := hqsEach q hq
        have hdrop : j * Rmax + Rmax ≤ bigR.length := by
          have h1 : (j + 1) * Rmax ≤ S * Rmax := Nat.mul_le_mul_right Rmax hj
          rw [Nat.succ_mul] at h1; omega
        simp only [List.length_take, List.length_drop]; omega
      classical
      let mkNegWit : (q : Word) → (j : Nat) → Word := fun q j =>
        let blk := ((bigR.drop (j * Rmax)).take Rmax).take (V.rLen q)
        if h : V.acceptsOn q blk then Classical.choose h else []
      let negEntries : List Word := (qs.filter fun q => !L q).map fun q =>
        pairWord q (encodeWordList ((List.range S).map fun j => mkNegWit q j))
      let negProofs := encodeWordList negEntries
      have hneg_len : negProofs.length ≤ Q * (2 * (2 * Q + 1 + S * (2 * Wmax + 1)) + 1) := by
        have heach : ∀ e ∈ negEntries, e.length ≤ 2 * Q + 1 + S * (2 * Wmax + 1) := by
          intro e he
          simp only [negEntries, List.mem_map, List.mem_filter] at he
          rcases he with ⟨q, ⟨hq, _⟩, rfl⟩
          obtain ⟨hqL, _, hqW, _⟩ := hqsEach q hq
          have hw_le : ∀ w ∈ (List.range S).map (fun j => mkNegWit q j), w.length ≤ Wmax := by
            intro w hw; simp only [List.mem_map] at hw
            rcases hw with ⟨j, _, rfl⟩
            dsimp only [mkNegWit]; split_ifs with hacc
            · exact (Classical.choose_spec hacc).1.trans hqW
            · simp
          have hwl := encodeWordList_length_le hw_le
          simp only [List.length_map, List.length_range] at hwl
          simp only [pairWord_length]; omega
        have h1 := encodeWordList_length_le heach
        have hcnt : negEntries.length ≤ Q := by
          have : negEntries.length = (qs.filter fun q => !L q).length := by simp [negEntries]
          rw [this]; exact (List.length_filter_le _ _).trans hqsLen
        exact h1.trans (Nat.mul_le_mul_right _ hcnt)
      let cand := pairWord v posTable
      let vBig := pairWord cand negProofs
      have hcandLen : cand.length ≤ Cand := by simp only [cand, pairWord_length]; omega
      have hvBigLen : vBig.length ≤ mTot := by simp only [vBig, pairWord_length]; omega
      refine ⟨vBig, hvBigLen, (hsim_eval uBig vBig).mpr fun _ => ?_⟩
      dsimp only
      simp only [vBig, cand, fstWord_pairWord, sndWord_pairWord]
      refine ⟨hvLen, hposLen, ?_, hpSim, ?_⟩
      · intro e he
        rw [show decodeWordList posTable = posEntries from decodeWordList_encodeWordList _] at he
        exact ⟨(hpos_mem e he).2.1, (hpos_mem e he).2.2⟩
      · rw [hqSim]; intro q hq
        cases hLq : L q
        · right
          rw [show decodeWordList negProofs = negEntries from decodeWordList_encodeWordList _]
          refine ⟨pairWord q (encodeWordList ((List.range S).map fun j => mkNegWit q j)),
            List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hLq]⟩, rfl⟩,
            fstWord_pairWord _ _, fun j hj => ?_⟩
          simp only [sndWord_pairWord, decodeWordList_encodeWordList, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [hj] : j < (List.range S).length),
            List.getElem_range, Option.map_some, Option.getD_some]
          have hacc : V.acceptsOn q (((bigR.drop (j * Rmax)).take Rmax).take (V.rLen q)) :=
            (hV q).1 (by simp [hLq]) _ (hblkLen q hq j hj)
          dsimp only [mkNegWit]; split_ifs
          exact Classical.choose_spec hacc
        · left; rw [hOpos_eq q hq, hLq]
    · refine ⟨[], by simp, (hsim_eval uBig []).mpr fun h => False.elim (hguard h)⟩
  · -- Soundness: `Π_2^P` accepts ⇒ `∀ u ≤ U, ∃ v ≤ U, p^L(x, u, v) = true`.
    intro hSim u huLen
    by_contra hNoV
    push Not at hNoV
    have hcheat_query : ∀ (cand : Word),
        let v := fstWord cand
        let posTable := sndWord cand
        v.length ≤ U → posTable.length ≤ Bpos →
        (∀ e ∈ decodeWordList posTable,
          (sndWord e).length ≤ cL * ((fstWord e).length + 1) ^ dL ∧
            evalB emptyOracle pL (pairWord (fstWord e) (sndWord e)) = true) →
        evalB (Opos posTable) p (pairWord (pairWord x u) v) = true →
        ∃ q ∈ queriesB (Opos posTable) p (pairWord (pairWord x u) v),
          Opos posTable q = false ∧ L q = true := by
      intro cand v posTable hvL hpL' hpok hacc
      by_contra hnone; push Not at hnone
      have hag : ∀ q ∈ queriesB (Opos posTable) p (pairWord (pairWord x u) v),
          Opos posTable q = L q := by
        intro q hq
        cases hO : Opos posTable q
        · cases hLq : L q
          · rfl
          · exact False.elim (hnone q hq hO hLq)
        · exact (hposOk_sound posTable ⟨hpL', hpok⟩ q hO).symm
      have hreal : evalB L p (pairWord (pairWord x u) v) = true := by
        rw [← evalB_congr_queries hag]; exact hacc
      exact hNoV v hvL hreal
    classical
    let badForCand : Word → Word → Bool := fun cand bigR =>
      let v := fstWord cand
      let posTable := sndWord cand
      decide (v.length ≤ U ∧ posTable.length ≤ Bpos ∧
        (∀ e ∈ decodeWordList posTable,
          (sndWord e).length ≤ cL * ((fstWord e).length + 1) ^ dL ∧
            evalB emptyOracle pL (pairWord (fstWord e) (sndWord e)) = true) ∧
        evalB (Opos posTable) p (pairWord (pairWord x u) v) = true ∧
        ∀ q ∈ queriesB (Opos posTable) p (pairWord (pairWord x u) v),
          Opos posTable q = false →
            ∀ j < S, V.acceptsOn q (((bigR.drop (j * Rmax)).take Rmax).take (V.rLen q)))
    have hbad_each : ∀ cand : Word,
        3 ^ S * ((wordsOfLen (S * Rmax)).filter (badForCand cand)).length ≤ 2 ^ (S * Rmax) := by
      intro cand
      set v := fstWord cand
      set posTable := sndWord cand
      by_cases hvalid :
          v.length ≤ U ∧ posTable.length ≤ Bpos ∧
          (∀ e ∈ decodeWordList posTable,
            (sndWord e).length ≤ cL * ((fstWord e).length + 1) ^ dL ∧
              evalB emptyOracle pL (pairWord (fstWord e) (sndWord e)) = true) ∧
          evalB (Opos posTable) p (pairWord (pairWord x u) v) = true
      · rcases hvalid with ⟨hvL, hpL', hpok, hacc⟩
        obtain ⟨q₀, hq₀, hOq₀, hLq₀⟩ := hcheat_query cand hvL hpL' hpok hacc
        obtain ⟨_, hqR, _, _⟩ := (hqBounds (Opos posTable) u v huLen hvL).2 q₀ hq₀
        let Pq : Word → Bool := fun blk => decide (V.acceptsOn q₀ (blk.take (V.rLen q₀)))
        have hPq3 : 3 * ((wordsOfLen Rmax).filter Pq).length ≤ 2 ^ Rmax := by
          have hVsnd := (hV q₀).2 (by simp [hLq₀])
          have hpref := filter_wordsOfLen_prefix hqR Pq (fun r _ => by
            simp [Pq, List.take_take])
          have hM : ((wordsOfLen (V.rLen q₀)).filter Pq).length = V.acceptCount q₀ := by
            unfold AMVerifier.acceptCount; classical
            congr 1; refine List.filter_congr fun r hr => ?_
            have hrL := (mem_wordsOfLen_iff _ r).mp hr
            simp [Pq, ← hrL, List.take_length]
          rw [hpref, hM, show 2 ^ Rmax = 2 ^ V.rLen q₀ * 2 ^ (Rmax - V.rLen q₀) by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hqR]]
          calc 3 * (V.acceptCount q₀ * 2 ^ (Rmax - V.rLen q₀))
              = (3 * V.acceptCount q₀) * 2 ^ (Rmax - V.rLen q₀) := by ring
            _ ≤ 2 ^ V.rLen q₀ * 2 ^ (Rmax - V.rLen q₀) := Nat.mul_le_mul_right _ hVsnd
        have hand := and_blocks_soundness Pq Rmax S hPq3
        have hsub : ((wordsOfLen (S * Rmax)).filter (badForCand cand)).length ≤
            ((wordsOfLen (S * Rmax)).filter fun bigR =>
              (List.range S).all fun j => Pq ((bigR.drop (j * Rmax)).take Rmax)).length := by
          have hgen : ∀ l : List Word,
              (l.filter (badForCand cand)).length ≤
              (l.filter fun bigR => (List.range S).all fun j => Pq ((bigR.drop (j * Rmax)).take Rmax)).length := by
            intro l; induction l with
            | nil => simp
            | cons a t ih =>
              simp only [List.filter_cons]
              by_cases hb : badForCand cand a = true
              · have hall : ((List.range S).all fun j => Pq ((a.drop (j * Rmax)).take Rmax)) = true := by
                  simp only [badForCand, decide_eq_true_eq] at hb
                  simp only [List.all_eq_true, List.mem_range, Pq, decide_eq_true_eq]
                  exact fun j hj => hb.2.2.2.2 q₀ hq₀ hOq₀ j hj
                simp [hb, hall, ih]
              · simp only [Bool.not_eq_true] at hb
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · exact Nat.le_succ_of_le ih
                · exact ih
          exact hgen (wordsOfLen (S * Rmax))
        exact (Nat.mul_le_mul_left _ hsub).trans hand
      · have hnil : ((wordsOfLen (S * Rmax)).filter (badForCand cand)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro bigR _
          simp only [badForCand, decide_eq_true_eq]
          rintro ⟨h1, h2, h3, h4, _⟩
          exact hvalid ⟨h1, h2, h3, h4⟩
        rw [hnil, Nat.mul_zero]; exact Nat.zero_le _
    have hunion :
        ((wordsOfLen (S * Rmax)).filter fun bigR =>
          (allWordsUpTo Cand).any fun cand => badForCand cand bigR).length ≤
        ((allWordsUpTo Cand).map fun cand =>
          ((wordsOfLen (S * Rmax)).filter (badForCand cand)).length).sum := by
      have hgen : ∀ (cs U' : List Word),
          (U'.filter fun bigR => cs.any fun cand => badForCand cand bigR).length ≤
          (cs.map fun cand => (U'.filter (badForCand cand)).length).sum := by
        intro cs U'; induction cs with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsub : ∀ V' : List Word,
              (V'.filter fun bigR => badForCand a bigR || l.any fun cand => badForCand cand bigR).length ≤
              (V'.filter (badForCand a)).length +
              (V'.filter fun bigR => l.any fun cand => badForCand cand bigR).length := by
            intro V'; induction V' with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.filter_cons]
              cases badForCand a y <;> cases l.any (fun cand => badForCand cand y) <;> simp <;> omega
          exact (hsub U').trans (Nat.add_le_add_left ih _)
      exact hgen (allWordsUpTo Cand) (wordsOfLen (S * Rmax))
    have hmul_sum :
        3 ^ S * ((wordsOfLen (S * Rmax)).filter fun bigR =>
          (allWordsUpTo Cand).any fun cand => badForCand cand bigR).length ≤
        (allWordsUpTo Cand).length * 2 ^ (S * Rmax) := by
      calc 3 ^ S * _ ≤ 3 ^ S * ((allWordsUpTo Cand).map fun cand =>
              ((wordsOfLen (S * Rmax)).filter (badForCand cand)).length).sum :=
            Nat.mul_le_mul_left _ hunion
        _ = ((allWordsUpTo Cand).map fun cand =>
              3 ^ S * ((wordsOfLen (S * Rmax)).filter (badForCand cand)).length).sum := by
            clear hunion
            induction (allWordsUpTo Cand) with
            | nil => simp
            | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
        _ ≤ ((allWordsUpTo Cand).map fun _ => 2 ^ (S * Rmax)).sum := by
            clear hunion
            induction (allWordsUpTo Cand) with
            | nil => simp
            | cons a t ih =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hbad_each a) ih
        _ = (allWordsUpTo Cand).length * 2 ^ (S * Rmax) := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul]
    have hlt_all :
        ((wordsOfLen (S * Rmax)).filter fun bigR =>
          (allWordsUpTo Cand).any fun cand => badForCand cand bigR).length <
        2 ^ (S * Rmax) := by
      have hcard : (allWordsUpTo Cand).length < 3 ^ S := by
        have h1 := allWordsUpTo_length_lt Cand
        have h2 : 2 ^ (Cand + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
        omega
      have hstrict :
          3 ^ S * ((wordsOfLen (S * Rmax)).filter fun bigR =>
            (allWordsUpTo Cand).any fun cand => badForCand cand bigR).length <
          3 ^ S * 2 ^ (S * Rmax) :=
        lt_of_le_of_lt hmul_sum (Nat.mul_lt_mul_of_pos_right hcard (by positivity))
      exact Nat.lt_of_mul_lt_mul_left hstrict
    have hexGood : ∃ bigR ∈ wordsOfLen (S * Rmax),
        ((allWordsUpTo Cand).any fun cand => badForCand cand bigR) = false := by
      by_contra hall; push Not at hall
      have hself :
          ((wordsOfLen (S * Rmax)).filter fun bigR =>
            (allWordsUpTo Cand).any fun cand => badForCand cand bigR) = wordsOfLen (S * Rmax) := by
        refine List.filter_eq_self.mpr fun bigR hbr => ?_
        cases hv : (allWordsUpTo Cand).any fun cand => badForCand cand bigR
        · exact False.elim (hall bigR hbr hv)
        · rfl
      rw [hself, wordsOfLen_length] at hlt_all
      exact Nat.lt_irrefl _ hlt_all
    rcases hexGood with ⟨bigR, hbigRmem, hbigRgood⟩
    have hbigRLen : bigR.length = S * Rmax := (mem_wordsOfLen_iff _ bigR).mp hbigRmem
    let uBig := pairWord u bigR
    have huBigLen : uBig.length ≤ mTot := by simp only [uBig, pairWord_length, hbigRLen]; omega
    obtain ⟨vBig, _, hvAcc⟩ := hSim uBig huBigLen
    have hres := (hsim_eval uBig vBig).mp hvAcc
      ⟨by simp only [uBig, fstWord_pairWord]; exact huLen,
       by simp only [uBig, sndWord_pairWord]; exact hbigRLen⟩
    simp only [uBig, fstWord_pairWord, sndWord_pairWord] at hres
    rcases hres with ⟨hvLen, hpLen, hpok, hpAcc, hqAll⟩
    let cand := pairWord (fstWord (fstWord vBig)) (sndWord (fstWord vBig))
    have hcandLen : cand.length ≤ Cand := by simp only [cand, pairWord_length]; omega
    have hcandBad : badForCand cand bigR = true := by
      simp only [badForCand, cand, fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
      refine ⟨hvLen, hpLen, hpok, hpAcc, fun q hq hOq j hj => ?_⟩
      rcases hqAll q hq with hOt | ⟨e, _, _, hjAll⟩
      · rw [hOq] at hOt; cases hOt
      · exact ⟨(decodeWordList (sndWord e))[j]?.getD [], (hjAll j hj).1, (hjAll j hj).2⟩
    have htrue : ((allWordsUpTo Cand).any fun c => badForCand c bigR) = true :=
      List.any_eq_true.mpr ⟨cand, (mem_allWordsUpTo Cand cand).mpr hcandLen, hcandBad⟩
    rw [hbigRgood] at htrue; cases htrue

/-- **Schöning's `NP ∩ co-AM₁ ⊆ L_2` Theorem (`sch88_np_inter_coam1_in_L2`):**
Every language in `NP ∩ co-AM₁` lies in the second level `L_2` of Schöning's low hierarchy
(`Σ_2^{P, L} = Σ_2^P`). -/
theorem sch88_np_inter_coam1_in_L2 {L : Word → Bool} (hNP : InNP0 L) (hCoAM1 : InCoAM1 L) :
    InLow 2 L := by
  intro B hB
  have hPi : InPi2 L (fun x => !B x) := by
    rw [InPi2, inPiK_iff_compl_inSigmaK]
    simpa [Bool.not_not] using hB
  have hPi0 := sch88_np_inter_coam1_in_Pi2 hNP hCoAM1 hPi
  rw [InPi2, inPiK_iff_compl_inSigmaK] at hPi0
  simpa [Bool.not_not] using hPi0

/-- **Schöning's Full Unconditional Master Theorem (`sch88_np_inter_coam_in_L2`):**
Every language `L ∈ NP ∩ co-AM` (arbitrary two-sided `AM` error `≤ 1/3`) belongs to the second
level `L_2` of Schöning's low hierarchy (`Σ_2^{P, L} = Σ_2^P`). -/
theorem sch88_np_inter_coam_in_L2 {L : Word → Bool} (hNP : InNP0 L) (hCoAM : InCoAM L) :
    InLow 2 L :=
  sch88_np_inter_coam1_in_L2 hNP (fgmzs_inCoAM_to_inCoAM1 hCoAM)

/-- Companion `Π_2` low-hierarchy statement for `NP ∩ co-AM`. -/
theorem sch88_np_inter_coam_in_Pi2 {L : Word → Bool} (hNP : InNP0 L) (hCoAM : InCoAM L)
    {B : Word → Bool} (hB : InPi2 L B) : InPi2 emptyOracle B :=
  sch88_np_inter_coam1_in_Pi2 hNP (fgmzs_inCoAM_to_inCoAM1 hCoAM) hB

/-- **Schöning (1988) Flagship Theorem (`sch88_gi_in_L2`):**
Graph Isomorphism is in the second level of the low hierarchy: `GI ∈ L_2`, i.e.
`Σ_2^{P, GI} = Σ_2^P`. -/
theorem sch88_gi_in_L2 : InLow 2 giLang :=
  sch88_np_inter_coam_in_L2 sch88_gi_in_NP sch88_gi_in_coAM

/-- Equivalent equality formulation: `∀ B, B ∈ Σ_2^{P, GI} ↔ B ∈ Σ_2^P`. -/
theorem sch88_sigma2_gi_eq_sigma2 (B : Word → Bool) :
    InSigma2 giLang B ↔ InSigma2 emptyOracle B :=
  (inLow_iff_eq 2 giLang).mp sch88_gi_in_L2 B

/-- Companion `Π_2` formulation: `∀ B, B ∈ Π_2^{P, GI} ↔ B ∈ Π_2^P`. -/
theorem sch88_gi_in_L2_pi2 (B : Word → Bool) :
    InPi2 giLang B ↔ InPi2 emptyOracle B := by
  rw [InPi2, InPi2, inPiK_iff_compl_inSigmaK, inPiK_iff_compl_inSigmaK]
  exact sch88_sigma2_gi_eq_sigma2 (fun x => !B x)

/-! ## Section 3: Polynomial-Time Reducibility and Polynomial Hierarchy Collapse -/

/-- Concrete clocked polynomial-time many-one reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Word → Bool) : Prop :=
  ∃ f : WordProg, ∀ x : Word, A x = B (evalW emptyOracle f.prog x)

/-- Concrete clocked polynomial-time Turing reducibility `A ≤_T^p B` (`A ∈ P^B`). -/
def PolyTuringRed (A B : Word → Bool) : Prop :=
  ∃ p : OracleBoolProg, ∀ x : Word, A x = evalB B p x

/-- Many-one reducibility implies Turing reducibility (`A ≤_m^p B → A ≤_T^p B`). -/
theorem polyManyOneRed_to_polyTuringRed {A B : Word → Bool} (h : PolyManyOneRed A B) :
    PolyTuringRed A B := by
  rcases h with ⟨f, hf⟩
  refine ⟨.query f.prog, fun x => ?_⟩
  simp only [evalB, evalW_eq_of_oracleFree f.oracleFree B emptyOracle x]
  exact hf x

/-- `NP`-hardness under concrete polynomial-time Turing reductions. -/
def IsNPHardTuring (L : Word → Bool) : Prop :=
  ∀ A : Word → Bool, InNP0 A → PolyTuringRed A L

/-- `NP`-hardness under concrete polynomial-time many-one reductions. -/
def IsNPHardManyOne (L : Word → Bool) : Prop :=
  ∀ A : Word → Bool, InNP0 A → PolyManyOneRed A L

/-- `NP`-completeness under concrete polynomial-time many-one reductions. -/
def IsNPCompleteManyOne (L : Word → Bool) : Prop :=
  InNP0 L ∧ IsNPHardManyOne L

/-- `NP`-completeness under concrete polynomial-time Turing reductions. -/
def IsNPCompleteTuring (L : Word → Bool) : Prop :=
  InNP0 L ∧ IsNPHardTuring L

/-- Many-one `NP`-hardness implies Turing `NP`-hardness. -/
theorem isNPHardManyOne_to_turing {L : Word → Bool} (h : IsNPHardManyOne L) : IsNPHardTuring L :=
  fun A hA => polyManyOneRed_to_polyTuringRed (h A hA)

private theorem evalAlt_subst_emptyCtx (A : Word → Bool) (op p : OracleBoolProg) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (x : Word),
      evalAlt A (.comp (substB (.comp op (.snd .id)) p) (.pair (.const []) .id)) m k ex x ↔
        evalAlt (fun q => evalB A op q) p m k ex x
  | 0, _, x => by
    simp only [evalAlt, evalB, evalW]
    have hs := (eval_subst_mutual A (.comp op (.snd .id)) []).2 p x
    have hO : (fun q => evalB A (.comp op (.snd .id)) (pairWord [] q)) = fun q => evalB A op q :=
      funext fun q => by simp [evalB, evalW]
    rw [hO] at hs; rw [hs]
  | k + 1, true, x => by
    simp only [evalAlt]
    exact exists_congr fun w => and_congr_right fun _ => evalAlt_subst_emptyCtx A op p m k false (pairWord x w)
  | k + 1, false, x => by
    simp only [evalAlt]
    exact forall_congr' fun w => imp_congr_right fun _ => evalAlt_subst_emptyCtx A op p m k true (pairWord x w)

/-- **Oracle Monotonicity under `≤_T^p` (`inSigmaK_oracle_mono_polyTuring`):**
If `A ≤_T^p B`, then `Σ_k^{P, A} ⊆ Σ_k^{P, B}` for every level `k`. -/
theorem inSigmaK_oracle_mono_polyTuring (k : Nat) {A B : Word → Bool}
    (hred : PolyTuringRed A B) {C : Word → Bool} (hC : InSigmaK k A C) :
    InSigmaK k B C := by
  rcases hred with ⟨op, hop⟩
  rcases hC with ⟨p, c, d, hp⟩
  refine ⟨.comp (substB (.comp op (.snd .id)) p) (.pair (.const []) .id), c, d, fun x => ?_⟩
  rw [hp x, evalAlt_subst_emptyCtx]
  have hO : (fun q => evalB B op q) = A := funext fun q => (hop q).symm
  rw [hO]

/-- Iterated `fst` projection `iterFst k` peeling `k` right-appended witness layers off a leaf word. -/
def iterFst : Nat → OracleWordProg
  | 0 => .id
  | k + 1 => .fst (iterFst k)

/-- `iterFst k` is syntactically oracle-free. -/
theorem iterFst_oracleFree : ∀ k : Nat, IsOracleFreeW (iterFst k)
  | 0 => trivial
  | k + 1 => iterFst_oracleFree k

private theorem evalAlt_strip_last (A : Word → Bool) (p q : OracleBoolProg) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (y : Word),
      (∀ z : Word, evalW A (iterFst k) z = y →
        ((if (k % 2 == 0) == ex
          then ∃ w : Word, w.length ≤ m ∧ evalB emptyOracle p (pairWord z w) = true
          else ∀ w : Word, w.length ≤ m → evalB emptyOracle p (pairWord z w) = true) ↔
         evalB A q z = true)) →
      (evalAlt emptyOracle p m (k + 1) ex y ↔ evalAlt A q m k ex y)
  | 0, true, y, h => by
    simpa [evalAlt, iterFst, evalW] using h y rfl
  | 0, false, y, h => by
    simpa [evalAlt, iterFst, evalW] using h y rfl
  | k + 1, true, y, h => by
    simp only [evalAlt]
    refine exists_congr fun w => and_congr_right fun _ =>
      evalAlt_strip_last A p q m k false (pairWord y w) fun z hz => ?_
    have hz' : evalW A (iterFst (k + 1)) z = y := by
      simp only [iterFst, evalW, hz, fstWord_pairWord]
    have hpar : ((k % 2 == 0) == false) = (((k + 1) % 2 == 0) == true) := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [Nat.add_mod, hk]
    simpa only [hpar] using h z hz'
  | k + 1, false, y, h => by
    simp only [evalAlt]
    refine forall_congr' fun w => imp_congr_right fun _ =>
      evalAlt_strip_last A p q m k true (pairWord y w) fun z hz => ?_
    have hz' : evalW A (iterFst (k + 1)) z = y := by
      simp only [iterFst, evalW, hz, fstWord_pairWord]
    have hpar : ((k % 2 == 0) == true) = (((k + 1) % 2 == 0) == false) := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [Nat.add_mod, hk]
    simpa only [hpar] using h z hz'

/-- Every `Σ_{k+1}^P` language belongs to `Σ_k^{P, A}` for a concrete `NP` oracle `A`. -/
theorem inSigmaK_succ_to_oracle_NP (k : Nat) {L : Word → Bool}
    (hL : InSigmaK (k + 1) emptyOracle L) :
    ∃ A : Word → Bool, InNP0 A ∧ InSigmaK k A L := by
  rcases hL with ⟨p, c, d, hp⟩
  let pFree : OracleBoolProg := .comp (substB (.const false) p) (.pair (.const []) .id)
  have hpFree : IsOracleFreeB pFree :=
    ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 p, trivial, trivial⟩
  have hpFree_eval : ∀ z, evalB emptyOracle pFree z = evalB emptyOracle p z := fun z => by
    simp only [pFree, evalB, evalW]; exact (eval_subst_mutual emptyOracle (.const false) []).2 p z
  have hAlt_base : ∀ (k' : Nat) (ex : Bool) (m : Nat) (z : Word),
      evalAlt emptyOracle pFree m k' ex z ↔ evalAlt emptyOracle p m k' ex z := by
    intro k'; induction k' with
    | zero => intro ex m z; simp [evalAlt, hpFree_eval]
    | succ k' ih =>
      intro ex m z; cases ex
      · simp only [evalAlt]; exact forall_congr' fun w => imp_congr_right fun _ => ih true m _
      · simp only [evalAlt]; exact exists_congr fun w => and_congr_right fun _ => ih false m _
  let pInner : OracleBoolProg := if k % 2 == 0 then pFree else .not pFree
  classical
  let A : Word → Bool := fun z =>
    decide (∃ w : Word, w.length ≤ (fstWord z).length ∧
      evalB emptyOracle pInner (pairWord (sndWord z) w) = true)
  have hA_NP : InNP0 A := by
    refine ⟨.and (.leLen (.snd .id) (.fst (.fst .id)))
      (.comp pInner (.pair (.snd (.fst .id)) (.snd .id))), 1, 1, fun z => ?_⟩
    simp only [A, evalAlt, one_mul, pow_one, evalB, evalW, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hacc⟩
      exact ⟨w, hw.trans ((fstWord_length_le z).trans (Nat.le_succ _)), hw, hacc⟩
    · rintro ⟨w, _, hw, hacc⟩; exact ⟨w, hw, hacc⟩
  let qBase : OracleBoolProg := .query (.pair (.polyPad c d (iterFst k)) .id)
  let q : OracleBoolProg := if k % 2 == 0 then qBase else .not qBase
  refine ⟨A, hA_NP, q, c, d, fun x => ?_⟩
  rw [hp x, ← hAlt_base]
  refine evalAlt_strip_last A pFree q (c * (x.length + 1) ^ d) k true x fun z hz => ?_
  have hlen : (evalW A (.polyPad c d (iterFst k)) z).length = c * (x.length + 1) ^ d := by
    simp [evalW, hz]
  cases hpar : (k % 2 == 0)
  · simp only [hpar, Bool.false_eq_true, ↓reduceIte, q, qBase, evalB, evalW, A, fstWord_pairWord,
      sndWord_pairWord, List.length_replicate, pInner, Bool.not_eq_true',
      decide_eq_false_iff_not, not_exists, not_and]
    rw [show evalW (fun z => decide (∃ w, w.length ≤ (fstWord z).length ∧
          evalB emptyOracle pFree (pairWord (sndWord z) w) = false)) (iterFst k) z = x from by
        rw [evalW_eq_of_oracleFree (iterFst_oracleFree k) _ A z]; exact hz]
    exact forall_congr' fun w => imp_congr_right fun _ => by
      cases evalB emptyOracle pFree (pairWord z w) <;> simp
  · simp only [hpar, ↓reduceIte, q, qBase, evalB, evalW, A, fstWord_pairWord, sndWord_pairWord,
      List.length_replicate, pInner, decide_eq_true_eq]
    rw [show evalW (fun z => decide (∃ w, w.length ≤ (fstWord z).length ∧
          evalB emptyOracle pFree (pairWord (sndWord z) w) = true)) (iterFst k) z = x from by
        rw [evalW_eq_of_oracleFree (iterFst_oracleFree k) _ A z]; exact hz]
    simp

/-- Padding a constant leaf condition across `k` nonempty bounded alternating quantifiers. -/
private theorem evalAlt_and_const (A : Word → Bool) (cond q : OracleBoolProg) (M : Nat) (C : Bool) :
    ∀ (k : Nat) (ex : Bool) (y : Word),
      (∀ z : Word, evalW A (iterFst k) z = y → evalB A cond z = C) →
      (evalAlt A (.and cond q) M k ex y ↔ (C = true ∧ evalAlt A q M k ex y))
  | 0, _, y, h => by
    simp only [evalAlt, evalB, Bool.and_eq_true, h y rfl]
  | k + 1, true, y, h => by
    simp only [evalAlt]
    have hstep : ∀ w : Word,
        evalAlt A (.and cond q) M k false (pairWord y w) ↔
          (C = true ∧ evalAlt A q M k false (pairWord y w)) := fun w =>
      evalAlt_and_const A cond q M C k false (pairWord y w) fun z hz =>
        h z (by simp only [iterFst, evalW, hz, fstWord_pairWord])
    simp_rw [hstep]
    exact ⟨fun ⟨w, hw, hC, hq⟩ => ⟨hC, w, hw, hq⟩, fun ⟨hC, w, hw, hq⟩ => ⟨w, hw, hC, hq⟩⟩
  | k + 1, false, y, h => by
    simp only [evalAlt]
    have hstep : ∀ w : Word,
        evalAlt A (.and cond q) M k true (pairWord y w) ↔
          (C = true ∧ evalAlt A q M k true (pairWord y w)) := fun w =>
      evalAlt_and_const A cond q M C k true (pairWord y w) fun z hz =>
        h z (by simp only [iterFst, evalW, hz, fstWord_pairWord])
    simp_rw [hstep]
    exact ⟨fun hall => ⟨(hall [] (by simp)).1, fun w hw => (hall w hw).2⟩,
      fun ⟨hC, hall⟩ w hw => ⟨hC, hall w hw⟩⟩

private theorem evalAlt_imp_const (A : Word → Bool) (cond q : OracleBoolProg) (M : Nat) (C : Bool) :
    ∀ (k : Nat) (ex : Bool) (y : Word),
      (∀ z : Word, evalW A (iterFst k) z = y → evalB A cond z = C) →
      (evalAlt A (bImp cond q) M k ex y ↔ (C = true → evalAlt A q M k ex y))
  | 0, _, y, h => by
    simp only [evalAlt, evalB_bImp, Bool.or_eq_true, Bool.not_eq_true', h y rfl]
    cases C <;> simp
  | k + 1, true, y, h => by
    simp only [evalAlt]
    have hstep : ∀ w : Word,
        evalAlt A (bImp cond q) M k false (pairWord y w) ↔
          (C = true → evalAlt A q M k false (pairWord y w)) := fun w =>
      evalAlt_imp_const A cond q M C k false (pairWord y w) fun z hz =>
        h z (by simp only [iterFst, evalW, hz, fstWord_pairWord])
    simp_rw [hstep]
    constructor
    · rintro ⟨w, hw, himp⟩ hC; exact ⟨w, hw, himp hC⟩
    · intro himp
      cases C
      · exact ⟨[], by simp, fun hf => by cases hf⟩
      · rcases himp rfl with ⟨w, hw, hq⟩; exact ⟨w, hw, fun _ => hq⟩
  | k + 1, false, y, h => by
    simp only [evalAlt]
    have hstep : ∀ w : Word,
        evalAlt A (bImp cond q) M k true (pairWord y w) ↔
          (C = true → evalAlt A q M k true (pairWord y w)) := fun w =>
      evalAlt_imp_const A cond q M C k true (pairWord y w) fun z hz =>
        h z (by simp only [iterFst, evalW, hz, fstWord_pairWord])
    simp_rw [hstep]
    exact ⟨fun hall hC w hw => hall w hw hC, fun hall w hw hC => hall hC w hw⟩

/-- Leaf-level dynamic bound compiler enforcing `|w_i| ≤ |boundAtLeaf|` across all `k` levels. -/
def guardAlt (boundAtLeaf : OracleWordProg) (p : OracleBoolProg) : Nat → Bool → OracleBoolProg
  | 0, _ => p
  | k + 1, true => .and (.leLen (.snd (iterFst k)) boundAtLeaf) (guardAlt boundAtLeaf p k false)
  | k + 1, false => bImp (.leLen (.snd (iterFst k)) boundAtLeaf) (guardAlt boundAtLeaf p k true)

/-- Exact correctness of `guardAlt` whenever the dynamic bound `B` satisfies `B ≤ M`. -/
theorem evalAlt_guardAlt (A : Word → Bool) (boundAtLeaf : OracleWordProg) (p : OracleBoolProg)
    (B M : Nat) (hBM : B ≤ M) :
    ∀ (k : Nat) (ex : Bool) (y : Word),
      (∀ z : Word, evalW A (iterFst k) z = y → (evalW A boundAtLeaf z).length = B) →
      (evalAlt A (guardAlt boundAtLeaf p k ex) M k ex y ↔ evalAlt A p B k ex y)
  | 0, _, y, _ => by simp [guardAlt, evalAlt]
  | k + 1, true, y, hB => by
    simp only [guardAlt, evalAlt]
    have hstep : ∀ w : Word,
        evalAlt A (.and (.leLen (.snd (iterFst k)) boundAtLeaf) (guardAlt boundAtLeaf p k false))
          M k false (pairWord y w) ↔
        (w.length ≤ B ∧ evalAlt A p B k false (pairWord y w)) := fun w => by
      rw [evalAlt_and_const A (.leLen (.snd (iterFst k)) boundAtLeaf) (guardAlt boundAtLeaf p k false)
        M (decide (w.length ≤ B)) k false (pairWord y w) fun z hz => by
          have hz' : evalW A (iterFst (k + 1)) z = y := by
            simp only [iterFst, evalW, hz, fstWord_pairWord]
          simp only [evalB, evalW, hz, sndWord_pairWord, hB z hz']]
      simp only [decide_eq_true_eq]
      exact and_congr_right fun _ =>
        evalAlt_guardAlt A boundAtLeaf p B M hBM k false (pairWord y w) fun z hz =>
          hB z (by simp only [iterFst, evalW, hz, fstWord_pairWord])
    simp_rw [hstep]
    exact ⟨fun ⟨w, _, hwB, hq⟩ => ⟨w, hwB, hq⟩, fun ⟨w, hwB, hq⟩ => ⟨w, hwB.trans hBM, hwB, hq⟩⟩
  | k + 1, false, y, hB => by
    simp only [guardAlt, evalAlt]
    have hstep : ∀ w : Word,
        evalAlt A (bImp (.leLen (.snd (iterFst k)) boundAtLeaf) (guardAlt boundAtLeaf p k true))
          M k true (pairWord y w) ↔
        (w.length ≤ B → evalAlt A p B k true (pairWord y w)) := fun w => by
      rw [evalAlt_imp_const A (.leLen (.snd (iterFst k)) boundAtLeaf) (guardAlt boundAtLeaf p k true)
        M (decide (w.length ≤ B)) k true (pairWord y w) fun z hz => by
          have hz' : evalW A (iterFst (k + 1)) z = y := by
            simp only [iterFst, evalW, hz, fstWord_pairWord]
          simp only [evalB, evalW, hz, sndWord_pairWord, hB z hz']]
      simp only [decide_eq_true_eq]
      exact imp_congr_right fun _ =>
        evalAlt_guardAlt A boundAtLeaf p B M hBM k true (pairWord y w) fun z hz =>
          hB z (by simp only [iterFst, evalW, hz, fstWord_pairWord])
    simp_rw [hstep]
    exact ⟨fun hall w hwB => hall w (hwB.trans hBM) hwB, fun hall w _ hwB => hall w hwB⟩

/-- Padding monotonicity: `Σ_k^{P, A} ⊆ Σ_{k+1}^{P, A}` (and `Π_k^{P, A} ⊆ Σ_{k+1}^{P, A}`). -/
theorem inSigmaK_pad_succ (k : Nat) (A L : Word → Bool) (h : InSigmaK k A L) :
    InSigmaK (k + 1) A L := by
  rcases h with ⟨p, c, d, hp⟩
  have hpad : ∀ (j : Nat) (ex : Bool) (m : Nat) (y : Word),
      evalAlt A (.comp p (.fst .id)) m (j + 1) ex y ↔ evalAlt A p m j ex y := by
    intro j; induction j with
    | zero =>
      intro ex m y; cases ex
      · simp only [evalAlt, evalB, evalW, fstWord_pairWord]
        exact ⟨fun h1 => h1 [] (by simp), fun h1 _ _ => h1⟩
      · simp only [evalAlt, evalB, evalW, fstWord_pairWord]
        exact ⟨fun ⟨_, _, h1⟩ => h1, fun h1 => ⟨[], by simp, h1⟩⟩
    | succ j ih =>
      intro ex m y; cases ex
      · simp only [evalAlt]
        exact forall_congr' fun w => imp_congr_right fun _ => ih true m (pairWord y w)
      · simp only [evalAlt]
        exact exists_congr fun w => and_congr_right fun _ => ih false m (pairWord y w)
  exact ⟨.comp p (.fst .id), c, d, fun x => (hp x).trans (hpad k true _ x).symm⟩

/-- Lifts a root-level transformation `f` across `j` nested `pairWord · w` witness layers. -/
def mapLeaf (f : OracleWordProg) : Nat → OracleWordProg
  | 0 => f
  | j + 1 => .pair (.comp (mapLeaf f j) (.fst .id)) (.snd .id)

private theorem mapLeaf_shift (f : OracleWordProg) :
    ∀ j : Nat, mapLeaf (.pair (.comp f (.fst .id)) (.snd .id)) j = mapLeaf f (j + 1)
  | 0 => rfl
  | j + 1 => by simp only [mapLeaf, mapLeaf_shift f j]

/-- Exact root-substitution law for `evalAlt`: `mapLeaf f j` commutes with `j` alternating layers. -/
theorem evalAlt_mapLeaf (A : Word → Bool) (p : OracleBoolProg) (m : Nat) :
    ∀ (j : Nat) (f : OracleWordProg) (ex : Bool) (y : Word),
      evalAlt A (.comp p (mapLeaf f j)) m j ex y ↔ evalAlt A p m j ex (evalW A f y)
  | 0, f, _, y => by simp [mapLeaf, evalAlt, evalB]
  | j + 1, f, true, y => by
    simp only [evalAlt]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [← mapLeaf_shift f j, evalAlt_mapLeaf A p m j (.pair (.comp f (.fst .id)) (.snd .id)) false]
    simp [evalW]
  | j + 1, f, false, y => by
    simp only [evalAlt]
    refine forall_congr' fun w => imp_congr_right fun _ => ?_
    rw [← mapLeaf_shift f j, evalAlt_mapLeaf A p m j (.pair (.comp f (.fst .id)) (.snd .id)) true]
    simp [evalW]

/-- Every `Π_k^{P, A}` language belongs to `Σ_{k+1}^{P, A}` by prepending a dummy existential quantifier. -/
theorem inPiK_to_inSigmaK_succ (k : Nat) (A L : Word → Bool) (h : InPiK k A L) :
    InSigmaK (k + 1) A L := by
  rcases h with ⟨p, c, d, hp⟩
  refine ⟨.comp p (mapLeaf (.fst .id) k), c, d, fun x => ?_⟩
  rw [hp x]
  simp only [evalAlt]
  constructor
  · intro h1; refine ⟨[], by simp, ?_⟩
    rw [evalAlt_mapLeaf]; simpa [evalW] using h1
  · rintro ⟨w₀, _, h1⟩
    rw [evalAlt_mapLeaf] at h1; simpa [evalW] using h1

/-- **Upward Polynomial Hierarchy Collapse (`sigma2_eq_pi2_collapses_ph`):**
If `Π_2^P ⊆ Σ_2^P`, then every level `Σ_k^P` (hence all of `PH`) collapses to `Σ_2^P`. -/
theorem sigma2_eq_pi2_collapses_ph
    (hCollapse : ∀ C : Word → Bool, InPi2 emptyOracle C → InSigma2 emptyOracle C) :
    ∀ k : Nat, ∀ L : Word → Bool, InSigmaK k emptyOracle L → InSigma2 emptyOracle L := by
  have hge2 : ∀ t : Nat, ∀ L : Word → Bool,
      InSigmaK (t + 2) emptyOracle L → InSigma2 emptyOracle L := by
    intro t; induction t with
    | zero => intro L hL; exact hL
    | succ t ih =>
      intro L hL
      rcases hL with ⟨p, c, d, hp⟩
      -- Define padded slice language `D (pairWord y 1^m) ↔ evalAlt emptyOracle p m (t+2) false y`.
      classical
      let D : Word → Bool := fun z =>
        decide (evalAlt emptyOracle p (sndWord z).length (t + 2) false (fstWord z))
      have hD_Pi : InPiK (t + 2) emptyOracle D := by
        let qBase : OracleBoolProg := .comp p (mapLeaf (.fst .id) (t + 2))
        let boundLeaf : OracleWordProg := .snd (iterFst (t + 2))
        refine ⟨guardAlt boundLeaf qBase (t + 2) false, 1, 1, fun z => ?_⟩
        simp only [D, decide_eq_true_eq, one_mul, pow_one]
        have hBM : (sndWord z).length ≤ z.length + 1 :=
          (sndWord_length_le z).trans (Nat.le_succ _)
        rw [evalAlt_guardAlt emptyOracle boundLeaf qBase (sndWord z).length (z.length + 1) hBM
          (t + 2) false z fun leaf hleaf => by simp [boundLeaf, evalW, hleaf],
          evalAlt_mapLeaf]
        simp [evalW]
      -- By IH on complement, `D ∈ Π_2^P`; by `hCollapse`, `D ∈ Σ_2^P`!
      have hD_Pi2 : InPi2 emptyOracle D := by
        rw [InPi2, inPiK_iff_compl_inSigmaK]
        rw [inPiK_iff_compl_inSigmaK] at hD_Pi
        exact ih (fun z => !D z) hD_Pi
      have hD_Sig2 : InSigma2 emptyOracle D := hCollapse D hD_Pi2
      rcases hD_Sig2 with ⟨q, c₂, d₂, hq⟩
      -- Merge `∃ w₁ (|w₁| ≤ m(|x|)), ∃ u (|u| ≤ m₂(|z|))` into `∃ wu = pairWord w₁ u` (`Σ_2^P`).
      let dBase := max d 1
      let cZ := 3 * c + 7
      let cU2 := c₂ * (cZ + 1) ^ d₂ + 1
      let dU2 := dBase * d₂
      let cM := 2 * c + cU2 + 1
      let dM := max d dU2
      let xE : OracleWordProg := .fst (.fst .id)
      let wuE : OracleWordProg := .snd (.fst .id)
      let vE : OracleWordProg := .snd .id
      let w1E : OracleWordProg := .fst wuE
      let uE : OracleWordProg := .snd wuE
      let mXE : OracleWordProg := .polyPad c d xE
      let zE : OracleWordProg := .pair (.pair xE w1E) mXE
      let mZE : OracleWordProg := .polyPad c₂ d₂ zE
      let simP : OracleBoolProg :=
        .and (.leLen w1E mXE)
          (.and (.leLen uE mZE)
            (bImp (.leLen vE mZE) (.comp q (.pair (.pair zE uE) vE))))
      refine ⟨simP, cM, dM, fun x => ?_⟩
      set mX := c * (x.length + 1) ^ d
      set mBig := cM * (x.length + 1) ^ dM
      have hPowPos : ∀ e, 1 ≤ (x.length + 1) ^ e := fun e => Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hPowMono : ∀ {a b}, a ≤ b → (x.length + 1) ^ a ≤ (x.length + 1) ^ b :=
        fun hab => Nat.pow_le_pow_right (Nat.succ_pos _) hab
      have hmZ_le : ∀ w₁ : Word, w₁.length ≤ mX →
          c₂ * ((pairWord (pairWord x w₁) (List.replicate mX true)).length + 1) ^ d₂ ≤
            cU2 * (x.length + 1) ^ dU2 := by
        intro w₁ hw₁
        have hxD : x.length ≤ (x.length + 1) ^ dBase := by
          have : x.length + 1 ≤ (x.length + 1) ^ dBase := by
            simpa using hPowMono (Nat.le_max_right d 1)
          omega
        have hmD : mX ≤ c * (x.length + 1) ^ dBase :=
          Nat.mul_le_mul_left c (hPowMono (Nat.le_max_left d 1))
        have h1D := hPowPos dBase
        have hzin : (pairWord (pairWord x w₁) (List.replicate mX true)).length ≤
            cZ * (x.length + 1) ^ dBase := by
          have hdist : cZ * (x.length + 1) ^ dBase =
              3 * (c * (x.length + 1) ^ dBase) + 7 * (x.length + 1) ^ dBase := by
            dsimp only [cZ]; ring
          simp only [pairWord_length, List.length_replicate]; omega
        have hcp := poly_comp_le (c₁ := c₂) (d₁ := d₂) hzin
        exact hcp.trans (Nat.mul_le_mul_right _ (by dsimp only [cU2]; omega))
      have hmBig_ge : ∀ w₁ u : Word, w₁.length ≤ mX →
          u.length ≤ c₂ * ((pairWord (pairWord x w₁) (List.replicate mX true)).length + 1) ^ d₂ →
          (pairWord w₁ u).length ≤ mBig ∧
          c₂ * ((pairWord (pairWord x w₁) (List.replicate mX true)).length + 1) ^ d₂ ≤ mBig := by
        intro w₁ u hw₁ hu
        have hmX' : mX ≤ c * (x.length + 1) ^ dM := Nat.mul_le_mul_left c (hPowMono (Nat.le_max_left _ _))
        have hmU' : cU2 * (x.length + 1) ^ dU2 ≤ cU2 * (x.length + 1) ^ dM :=
          Nat.mul_le_mul_left cU2 (hPowMono (Nat.le_max_right _ _))
        have h1M := hPowPos dM
        have hmZu : c₂ * ((pairWord (pairWord x w₁) (List.replicate mX true)).length + 1) ^ d₂ ≤
            cU2 * (x.length + 1) ^ dM := (hmZ_le w₁ hw₁).trans hmU'
        have hdist : mBig = 2 * (c * (x.length + 1) ^ dM) + cU2 * (x.length + 1) ^ dM +
            (x.length + 1) ^ dM := by dsimp only [mBig, cM]; ring
        exact ⟨by simp only [pairWord_length]; omega, by omega⟩
      rw [hp x]
      simp only [evalAlt]
      constructor
      · rintro ⟨w₁, hw₁, hAlt⟩
        let z := pairWord (pairWord x w₁) (List.replicate mX true)
        have hDz : D z = true := by
          simp only [D, z, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
            decide_eq_true_eq]
          exact hAlt
        have hqAcc := (hq z).mp hDz
        simp only [evalAlt] at hqAcc
        rcases hqAcc with ⟨u, hu, hvAll⟩
        obtain ⟨hwuLen, _⟩ := hmBig_ge w₁ u hw₁ hu
        refine ⟨pairWord w₁ u, hwuLen, fun v _ => ?_⟩
        simp only [simP, xE, wuE, vE, w1E, uE, mXE, zE, mZE, evalB, evalB_bImp, evalW,
          fstWord_pairWord, sndWord_pairWord, List.length_replicate, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        refine ⟨hw₁, hu, ?_⟩
        by_cases hv : v.length ≤ c₂ * (z.length + 1) ^ d₂
        · exact Or.inr (hvAll v hv)
        · exact Or.inl hv
      · rintro ⟨wu, _, hvAll⟩
        let w₁ := fstWord wu
        let u := sndWord wu
        have h0 := hvAll [] (by simp)
        simp only [simP, xE, wuE, vE, w1E, uE, mXE, zE, mZE, evalB, evalB_bImp, evalW,
          fstWord_pairWord, sndWord_pairWord, List.length_replicate, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h0
        obtain ⟨hw₁, hu, _⟩ := h0
        let z := pairWord (pairWord x w₁) (List.replicate mX true)
        obtain ⟨_, hmZBig⟩ := hmBig_ge w₁ u hw₁ hu
        have hDz : D z = true := by
          rw [hq z]; simp only [evalAlt]
          refine ⟨u, hu, fun v hv => ?_⟩
          have hstep := hvAll v (hv.trans hmZBig)
          simp only [simP, xE, wuE, vE, w1E, uE, mXE, zE, mZE, evalB, evalB_bImp, evalW,
            fstWord_pairWord, sndWord_pairWord, List.length_replicate, Bool.and_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hstep
          rcases hstep.2.2 with hbad | hok
          · exact False.elim (hbad hv)
          · exact hok
        simp only [D, z, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
          decide_eq_true_eq] at hDz
        exact ⟨w₁, hw₁, hDz⟩
  intro k L hL
  match k with
  | 0 => exact inSigmaK_pad_succ 1 emptyOracle L (inSigmaK_pad_succ 0 emptyOracle L hL)
  | 1 => exact inSigmaK_pad_succ 1 emptyOracle L hL
  | t + 2 => exact hge2 t L hL

/-- **`Σ_3^P = Σ_2^P` under `GI` `NP`-Hardness (`sch88_sigma3_eq_sigma2_of_gi_np_hard`):**
If `GI` is `NP`-hard under polynomial-time Turing reductions, then `Σ_3^P ⊆ Σ_2^{P, GI} = Σ_2^P`. -/
theorem sch88_sigma3_eq_sigma2_of_gi_np_hard (hHard : IsNPHardTuring giLang) :
    ∀ L : Word → Bool, InSigmaK 3 emptyOracle L → InSigma2 emptyOracle L := by
  intro L hL
  obtain ⟨A, hANP, hLA⟩ := inSigmaK_succ_to_oracle_NP 2 hL
  have hLGI : InSigma2 giLang L := inSigmaK_oracle_mono_polyTuring 2 (hHard A hANP) hLA
  exact sch88_gi_in_L2 L hLGI

/-- **Schöning (1988) Flagship PH-Collapse Corollary (`sch88_gi_np_complete_collapses_ph_to_sigma2`):**
If `GI` is `NP`-hard under polynomial-time Turing reductions (in particular, if `GI` is
`NP`-complete under `≤_m^p` or `≤_T^p`), then `Σ_3^P = Σ_2^P = Π_2^P` and the entire Polynomial
Hierarchy collapses to `Σ_2^P` (`∀ L, InPH L → InSigma2 emptyOracle L`). -/
theorem sch88_gi_np_complete_collapses_ph_to_sigma2 (hHard : IsNPHardTuring giLang) :
    (∀ L : Word → Bool, InSigmaK 3 emptyOracle L → InSigma2 emptyOracle L) ∧
    (∀ L : Word → Bool, InPi2 emptyOracle L ↔ InSigma2 emptyOracle L) ∧
    (∀ L : Word → Bool, InPH L → InSigma2 emptyOracle L) := by
  have hS3 := sch88_sigma3_eq_sigma2_of_gi_np_hard hHard
  have hPi2 : ∀ L : Word → Bool, InPi2 emptyOracle L → InSigma2 emptyOracle L :=
    fun L hL => hS3 L (inPiK_to_inSigmaK_succ 2 emptyOracle L hL)
  have hEq : ∀ L : Word → Bool, InPi2 emptyOracle L ↔ InSigma2 emptyOracle L := by
    intro L; constructor
    · exact hPi2 L
    · intro hS
      rw [InPi2, inPiK_iff_compl_inSigmaK]
      apply hPi2
      rw [InPi2, inPiK_iff_compl_inSigmaK]
      simpa [Bool.not_not] using hS
  have hPH : ∀ L : Word → Bool, InPH L → InSigma2 emptyOracle L := by
    rintro L ⟨k, hk⟩
    exact sigma2_eq_pi2_collapses_ph hPi2 k L hk
  exact ⟨hS3, hEq, hPH⟩

/-- Many-one `NP`-completeness wrapper for `sch88_gi_np_complete_collapses_ph_to_sigma2`. -/
theorem sch88_gi_np_complete_manyOne_collapses_ph (hNPC : IsNPCompleteManyOne giLang) :
    ∀ L : Word → Bool, InPH L → InSigma2 emptyOracle L :=
  (sch88_gi_np_complete_collapses_ph_to_sigma2 (isNPHardManyOne_to_turing hNPC.2)).2.2

end PNP.Sch88

