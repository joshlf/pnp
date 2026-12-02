/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PippengerFischerObliviousTMCore
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The Pippenger–Fischer Oblivious `O(T log T)` Simulation (Part II)

This module formalizes the data-movement half of Nicholas Pippenger and Michael J. Fischer,
*Relations Among Complexity Measures*, J. ACM **26**(2):361–381 (1979),
`doi:10.1145/322123.322138`: a `k`-tape Turing machine running for `T` steps is simulated by an
*oblivious* cell program (in the sense of `PNP.PippengerFischerObliviousTMCore`) with
`O(T log T)` instructions. Its memory accesses depend only on `T`, never on the input.

The head of every simulated tape stays at a fixed scanned cell. Each side of the head is stored
in levels `r = 0, 1, 2, …`. Level `r` has room for five chunks of `2^r` cells, and an occupancy
register counts the chunks currently in use. When the head moves, level `0` on one side gains a
cell and on the other side loses one. At simulated step `s`, levels `0, …, v2 s` are rebalanced
in increasing order, where `v2 s` is the two-adic valuation of `s`. A level holding at least four
chunks pushes two of them outward as one chunk of the next level. A level holding at most one
chunk pulls one chunk of the next level inward. Level `r` is therefore rebalanced every `2^r`
steps at cost `O(2^r)`.

1. **Section 1 (occupancy invariant):** pure arithmetic on occupancy vectors. `occInv_step`
   proves that the invariant `OccInv` (occupancy in `[2, 3]` in the first half of a level's
   window and in `[1, 4]` in the second half) is preserved by one step, and that every rebalancing
   is safe: the level holds at most `5` chunks, and the next level holds between `1` and `4`.
   This version of the invariant uses capacity `5` rather than the tight capacity of the paper.
   The extra slack makes the invariant a property of the current state and time, with no record
   of earlier actions.
2. **Section 2 (generic lemmas):** frames, sequencing, and the locality lemma `runBlocks_local`
   for programs made of blocks with disjoint owners.
3. **Section 3 (layout):** the address type `PAddr`, the double-buffered copy/compute blocks for
   the transition, head moves, and level maintenance, and the program `pfProg`.
4. **Sections 4–5 (block semantics):** exact effect of each block (`mBlock_sem`,
   `moveBlock_sem`, `trans_sem`), via the parallel-assignment lemma.
5. **Sections 6–7 (simulation relation):** `SideRel` states that reading the levels of a side in
   order reconstructs that side of the tape. `mBlock_rel`, `moveSide_rel`, `moveCtr_rel`, and
   `pfStep_sim` show that every block preserves it.
6. **Section 8 (main results):** `pfProg_correct` (the state register holds the machine state
   after `T` steps on every input) and `pfProg_length_le`, which bounds the program length by
   `(103 k + 2) · T · (⌊log₂ T⌋ + 1)` using a double-counting argument over the levels.
-/

namespace PNP.PippengerFischerBlockShiftSimulation

/-! ## Section 1: The Two-Adic Maintenance Schedule and the Occupancy Invariant -/

/-- The two-adic valuation of `s`: the largest `ν` with `2^ν ∣ s` (and `0` for `s = 0`). At
simulated step `s`, levels `0, …, v2 s` are maintained. -/
def v2 (s : ℕ) : ℕ := padicValNat 2 s

/-- Rewriting an `if` whose condition is false. -/
theorem ite_neg' {c : Prop} [Decidable c] {β : Type} {a b : β} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Rewriting an `if` whose condition is true. -/
theorem ite_pos' {c : Prop} [Decidable c] {β : Type} {a b : β} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- `2^r ∣ s` iff `r ≤ v2 s`, for `s ≠ 0`. -/
theorem pow_dvd_iff_le_v2 {s r : ℕ} (hs : s ≠ 0) : 2 ^ r ∣ s ↔ r ≤ v2 s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact padicValNat_dvd_iff_le hs

/-- Level `r ≥ 1` is in the *second half* of its maintenance window at time `t` when the
mid-window maintenance of level `r - 1` has already happened since level `r` was last maintained.
-/
def Mid (r t : ℕ) : Prop := 1 ≤ r ∧ 2 ^ (r - 1) ≤ t % 2 ^ r

instance (r t : ℕ) : Decidable (Mid r t) := inferInstanceAs (Decidable (_ ∧ _))

/-- The occupancy band of a level: `[1, 4]` in the second half of its window, `[2, 3]` otherwise.
-/
def Band (mid : Prop) [Decidable mid] (x : ℕ) : Prop :=
  if mid then 1 ≤ x ∧ x ≤ 4 else 2 ≤ x ∧ x ≤ 3

/-- **Occupancy invariant** at time `t` (after the maintenance of step `t`): every level is in its
band. Occupancies count chunks of `2^r` cells at level `r`; the capacity is `5` chunks. -/
def OccInv (o : ℕ → ℕ) (t : ℕ) : Prop := ∀ r, Band (Mid r t) (o r)

/-- Level `0` never has a second half-window. -/
theorem not_mid_zero (t : ℕ) : ¬ Mid 0 t := fun h => absurd h.1 (by omega)

/-- The band in the second half of a window. -/
theorem band_pos {p : Prop} [Decidable p] {x : ℕ} (h : p) : Band p x ↔ 1 ≤ x ∧ x ≤ 4 := by
  simp [Band, h]

/-- The band in the first half of a window. -/
theorem band_neg {p : Prop} [Decidable p] {x : ℕ} (h : ¬ p) : Band p x ↔ 2 ≤ x ∧ x ≤ 3 := by
  simp [Band, h]

/-- Rebalance level `r`: with `≥ 4` chunks, push two chunks (one chunk of the next level) outward;
with `≤ 1` chunk, pull one chunk of the next level (two chunks of this level) inward. -/
def maint (r : ℕ) (o : ℕ → ℕ) : ℕ → ℕ :=
  if 4 ≤ o r then Function.update (Function.update o r (o r - 2)) (r + 1) (o (r + 1) + 1)
  else if o r ≤ 1 then Function.update (Function.update o r (o r + 2)) (r + 1) (o (r + 1) - 1)
  else o

/-- Maintain levels `0, …, q - 1` in increasing order. -/
def maintSeq : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, o => o
  | q + 1, o => maint q (maintSeq q o)

/-- Level `0` gains one cell (`g = true`, `l = false`), loses one cell (`g = false`, `l = true`),
or is unchanged; this models the effect of a head move on one side of the head. -/
def adj (g l : Bool) (o : ℕ → ℕ) : ℕ → ℕ :=
  if g then Function.update o 0 (o 0 + 1) else if l then Function.update o 0 (o 0 - 1) else o

/-- `maint r` only changes levels `r` and `r + 1`. -/
theorem maint_other (r : ℕ) (o : ℕ → ℕ) (q : ℕ) (h1 : q ≠ r) (h2 : q ≠ r + 1) :
    maint r o q = o q := by
  unfold maint
  split_ifs <;> simp [Function.update_of_ne h1, Function.update_of_ne h2]

/-- Value of `maint r` at level `r`. -/
theorem maint_self (r : ℕ) (o : ℕ → ℕ) :
    maint r o r = if 4 ≤ o r then o r - 2 else if o r ≤ 1 then o r + 2 else o r := by
  unfold maint
  split_ifs <;> simp

/-- Value of `maint r` at level `r + 1`. -/
theorem maint_succ (r : ℕ) (o : ℕ → ℕ) :
    maint r o (r + 1) =
      if 4 ≤ o r then o (r + 1) + 1 else if o r ≤ 1 then o (r + 1) - 1 else o (r + 1) := by
  unfold maint
  split_ifs <;> simp

/-! ### Phase arithmetic for the two-adic schedule -/

private theorem mod_pred_of_dvd {s m : ℕ} (hm : 0 < m) (hs : 0 < s) (hd : m ∣ s) :
    (s - 1) % m = m - 1 := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hs
    · exact h
  have : m * c - 1 = (m - 1) + m * (c - 1) := by
    rcases m with _ | m
    · omega
    · rcases c with _ | c
      · omega
      · simp [Nat.mul_succ]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- (P1) Levels `1 ≤ r ≤ v2 s` are in the second half of their window at time `s - 1`. -/
theorem mid_pred_of_le {s r : ℕ} (hs : 0 < s) (hr1 : 1 ≤ r) (hr : r ≤ v2 s) : Mid r (s - 1) := by
  refine ⟨hr1, ?_⟩
  have hd : 2 ^ r ∣ s := (pow_dvd_iff_le_v2 (by omega)).mpr hr
  rw [mod_pred_of_dvd (by positivity) hs hd]
  have : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  omega

/-- (P4) Levels `1 ≤ r ≤ v2 s` are in the first half of their window at time `s`. -/
theorem not_mid_of_le {s r : ℕ} (hs : 0 < s) (hr : r ≤ v2 s) : ¬ Mid r s := by
  rintro ⟨hr1, h⟩
  have hd : 2 ^ r ∣ s := (pow_dvd_iff_le_v2 (by omega)).mpr hr
  rw [Nat.mod_eq_zero_of_dvd hd] at h
  have : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
  omega

/-- Residue of `s` modulo `2^(v2 s + 1)`. -/
private theorem mod_succ_v2 {s : ℕ} (hs : 0 < s) : s % 2 ^ (v2 s + 1) = 2 ^ v2 s := by
  have hd : 2 ^ v2 s ∣ s := (pow_dvd_iff_le_v2 (by omega)).mpr le_rfl
  have hnd : ¬ 2 ^ (v2 s + 1) ∣ s := fun h => by
    have := (pow_dvd_iff_le_v2 (by omega)).mp h; omega
  set ν := v2 s with hν
  obtain ⟨c, hc⟩ := hd
  have hodd : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · exfalso; apply hnd
      obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero h
      exact ⟨e, by rw [hc, he, pow_succ]; ring⟩
    · exact h
  have hc2 := Nat.div_add_mod c 2
  rw [hodd] at hc2
  have : s = 2 ^ ν + 2 ^ (ν + 1) * (c / 2) := by
    rw [hc, pow_succ]
    nth_rewrite 1 [← hc2]; ring
  have h1 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  have hlt : 2 ^ ν < 2 ^ (ν + 1) := by rw [pow_succ]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- (P2) Level `v2 s + 1` enters the second half of its window at time `s`. -/
theorem mid_succ_v2 {s : ℕ} (hs : 0 < s) : Mid (v2 s + 1) s ∧ ¬ Mid (v2 s + 1) (s - 1) := by
  refine ⟨⟨by omega, by simp [mod_succ_v2 hs]⟩, ?_⟩
  rintro ⟨-, h⟩
  simp only [Nat.add_sub_cancel] at h
  have hmod := mod_succ_v2 hs
  have hpos : 0 < 2 ^ v2 s := by positivity
  -- (s - 1) % 2^(ν+1) = 2^ν - 1
  have : (s - 1) % 2 ^ (v2 s + 1) = 2 ^ v2 s - 1 := by
    have h1 : s = s % 2 ^ (v2 s + 1) + 2 ^ (v2 s + 1) * (s / 2 ^ (v2 s + 1)) :=
      (Nat.mod_add_div _ _).symm
    rw [hmod] at h1
    have : s - 1 = (2 ^ v2 s - 1) + 2 ^ (v2 s + 1) * (s / 2 ^ (v2 s + 1)) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  omega

/-- (P3) Levels `r ≥ v2 s + 2` keep their phase from time `s - 1` to time `s`. -/
theorem mid_pred_iff {s r : ℕ} (hs : 0 < s) (hr : v2 s + 2 ≤ r) : Mid r (s - 1) ↔ Mid r s := by
  have hnd : ¬ 2 ^ (r - 1) ∣ s := fun h => by
    have := (pow_dvd_iff_le_v2 (by omega)).mp h; omega
  have hpos : 0 < 2 ^ r := by positivity
  have hr' : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  set a := s % 2 ^ r with ha
  set q := s / 2 ^ r with hq
  have hdiv : s = a + 2 ^ r * q := (Nat.mod_add_div _ _).symm
  have ha0 : a ≠ 0 := by
    intro h0; apply hnd
    exact ⟨2 * q, by rw [hdiv, h0, hr']; ring⟩
  have ha1 : a ≠ 2 ^ (r - 1) := by
    intro h1; apply hnd
    exact ⟨1 + 2 * q, by rw [hdiv, h1, hr']; ring⟩
  have halt : a < 2 ^ r := Nat.mod_lt _ hpos
  have hpred : (s - 1) % 2 ^ r = a - 1 := by
    have : s - 1 = (a - 1) + 2 ^ r * q := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold Mid
  rw [hpred]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

/-! ### The step invariant -/

/-- Intermediate invariant while maintaining the levels of step `s`, after levels `< q` are done
(`ν = v2 s`). -/
def MidInv (o : ℕ → ℕ) (s q : ℕ) : Prop :=
  ∀ r, (r < q → 2 ≤ o r ∧ o r ≤ 3) ∧ (r = q → q ≤ v2 s → o r ≤ 5) ∧
    (q < r → r ≤ v2 s → 1 ≤ o r ∧ o r ≤ 4) ∧
    (r = v2 s + 1 → if q = v2 s + 1 then 1 ≤ o r ∧ o r ≤ 4 else 2 ≤ o r ∧ o r ≤ 3) ∧
    (v2 s + 1 < r → Band (Mid r s) (o r))

/-- Maintaining level `q ≤ v2 s` is safe (`o q ≤ 5`, `1 ≤ o (q + 1) ≤ 4`) and advances `MidInv`. -/
theorem midInv_step {o : ℕ → ℕ} {s q : ℕ} (h : MidInv o s q) (hq : q ≤ v2 s) :
    o q ≤ 5 ∧ 1 ≤ o (q + 1) ∧ o (q + 1) ≤ 4 ∧ MidInv (maint q o) s (q + 1) := by
  have hq5 := (h q).2.1 rfl hq
  have hq1 : 1 ≤ o (q + 1) ∧ o (q + 1) ≤ 4 := by
    rcases Nat.lt_or_ge q (v2 s) with hlt | hge
    · exact (h (q + 1)).2.2.1 (by omega) (by omega)
    · have := (h (q + 1)).2.2.2.1 (by omega)
      rw [ite_neg' (by omega)] at this; omega
  refine ⟨hq5, hq1.1, hq1.2, fun r => ?_⟩
  have hself := maint_self q o
  have hsucc := maint_succ q o
  rcases Nat.lt_trichotomy r q with hrq | rfl | hrq
  · rw [maint_other q o r (by omega) (by omega)]
    have := (h r).1 hrq
    exact ⟨fun _ => this, fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
      fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩
  · refine ⟨fun _ => ?_, fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
      fun h' => absurd h' (by omega), fun h' => absurd h' (by omega)⟩
    rw [hself]; split_ifs <;> omega
  · rcases Nat.lt_or_ge (q + 1) r with hr2 | hr2
    · rw [maint_other q o r (by omega) (by omega)]
      obtain ⟨-, -, h3, h4, h5⟩ := h r
      refine ⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by omega),
        fun _ hr' => h3 (by omega) hr', fun hr' => ?_, h5⟩
      have := h4 hr'
      rw [ite_neg' (by omega)] at this
      rw [ite_neg' (by omega)]; exact this
    · have hr : r = q + 1 := by omega
      subst hr
      refine ⟨fun h' => absurd h' (by omega), fun _ hle => ?_, fun h' => absurd h' (by omega),
        fun hr' => ?_, fun h' => absurd h' (by omega)⟩
      · rw [hsucc]; split_ifs <;> omega
      · have h4 := (h (q + 1)).2.2.2.1 hr'
        rw [ite_neg' (by omega)] at h4
        rw [ite_pos' (by omega), hsucc]; split_ifs <;> omega

/-- `MidInv` for all levels `0, …, q - 1` maintained. -/
theorem midInv_seq {o : ℕ → ℕ} {s : ℕ} (h : MidInv o s 0) :
    ∀ q, q ≤ v2 s + 1 → MidInv (maintSeq q o) s q ∧
      ∀ p < q, (maintSeq p o) p ≤ 5 ∧ 1 ≤ (maintSeq p o) (p + 1) ∧ (maintSeq p o) (p + 1) ≤ 4
  | 0, _ => ⟨h, fun p hp => absurd hp (by omega)⟩
  | q + 1, hq => by
      obtain ⟨ih, ihs⟩ := midInv_seq h q (by omega)
      obtain ⟨a, b, c, d⟩ := midInv_step ih (by omega)
      refine ⟨d, fun p hp => ?_⟩
      rcases Nat.lt_or_ge p q with hp' | hp'
      · exact ihs p hp'
      · have : p = q := by omega
        subst this; exact ⟨a, b, c⟩

/-- **Pippenger–Fischer occupancy invariant (step form).** If the invariant holds at time `t`
and level `0` gains or loses at most one cell, then after maintaining levels `0, …, v2 (t + 1)`
the invariant holds at time `t + 1`; moreover every individual maintenance is safe: the level
being maintained holds at most `5` chunks and the next level holds between `1` and `4` chunks
(so a pull always finds data and a push always finds room). -/
theorem occInv_step {o : ℕ → ℕ} {t : ℕ} (h : OccInv o t) (g l : Bool) :
    1 ≤ adj g l o 0 ∧ adj g l o 0 ≤ 4 ∧
    OccInv (maintSeq (v2 (t + 1) + 1) (adj g l o)) (t + 1) ∧
    ∀ p ≤ v2 (t + 1), (maintSeq p (adj g l o)) p ≤ 5 ∧ 1 ≤ (maintSeq p (adj g l o)) (p + 1) ∧
      (maintSeq p (adj g l o)) (p + 1) ≤ 4 := by
  set s := t + 1 with hs
  have hs0 : 0 < s := by omega
  have hts : t = s - 1 := by omega
  have h0 : 2 ≤ o 0 ∧ o 0 ≤ 3 := (band_neg (not_mid_zero t)).mp (h 0)
  have hadj0 : 1 ≤ adj g l o 0 ∧ adj g l o 0 ≤ 4 := by
    unfold adj; split_ifs <;> (try simp only [Function.update_self]) <;> omega
  have hadj : ∀ r, r ≠ 0 → adj g l o r = o r := by
    intro r hr; unfold adj; split_ifs <;> simp [Function.update_of_ne hr]
  have hmid0 : MidInv (adj g l o) s 0 := by
    intro r
    refine ⟨fun h' => absurd h' (by omega), fun hr _ => ?_, fun hr hle => ?_, fun hr => ?_,
      fun hr => ?_⟩
    · subst hr; omega
    · rw [hadj r (by omega)]
      have := h r; rw [hts] at this
      exact (band_pos (mid_pred_of_le hs0 (by omega) hle)).mp this
    · rw [ite_neg' (by omega), hadj r (by omega)]
      have := h r; rw [hts, hr] at this
      rw [hr]; exact (band_neg (mid_succ_v2 hs0).2).mp this
    · rw [hadj r (by omega)]
      have := h r; rw [hts] at this
      have hiff := mid_pred_iff hs0 (r := r) (by omega)
      by_cases hm : Mid r s
      · exact (band_pos hm).mpr ((band_pos (hiff.mpr hm)).mp this)
      · exact (band_neg hm).mpr ((band_neg (fun h => hm (hiff.mp h))).mp this)
  obtain ⟨hfin, hsafe⟩ := midInv_seq hmid0 (v2 s + 1) le_rfl
  refine ⟨hadj0.1, hadj0.2, fun r => ?_, fun p hp => hsafe p (by omega)⟩
  obtain ⟨h1, -, -, h4, h5⟩ := hfin r
  rcases Nat.lt_trichotomy r (v2 s + 1) with hr | hr | hr
  · exact (band_neg (not_mid_of_le hs0 (by omega))).mpr (h1 hr)
  · have := h4 hr
    rw [ite_pos' rfl] at this
    subst hr
    exact (band_pos (mid_succ_v2 hs0).1).mpr this
  · exact h5 hr

/-- The invariant holds initially for the all-`2` occupancy vector. -/
theorem occInv_init : OccInv (fun _ => 2) 0 := by
  intro r
  refine (band_neg ?_).mpr ⟨le_rfl, by norm_num⟩
  rintro ⟨-, h⟩
  rw [Nat.zero_mod] at h
  have := Nat.one_le_two_pow (n := r - 1)
  omega

/-! ## Section 2: Generic Frame and Locality Lemmas for Cell Programs -/

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open PNP.PippengerFischerObliviousTMCore.MultiTapeTM

/-- Addresses not written by a program keep their value. -/
theorem runProg_frame {α A : Type} [DecidableEq α] {d : ℕ} :
    ∀ (P : List (Instr α A d)) (m : α → A) (a : α), (∀ I ∈ P, I.dst ≠ a) → runProg P m a = m a
  | [], _, _, _ => rfl
  | I :: P, m, a, h => by
      rw [runProg_cons, runProg_frame P _ a (fun J hJ => h J (List.mem_cons_of_mem _ hJ))]
      simp only [Instr.exec]
      rw [Function.update_of_ne (h I List.mem_cons_self).symm]

/-- Running a `flatMap` of blocks runs the blocks one after another. -/
theorem runProg_flatMap_cons {α A β : Type} [DecidableEq α] {d : ℕ} (b : β) (l : List β)
    (blk : β → List (Instr α A d)) (m : α → A) :
    runProg ((b :: l).flatMap blk) m = runProg (l.flatMap blk) (runProg (blk b) m) := by
  rw [List.flatMap_cons, runProg_append]

/-- **Locality lemma.** Blocks indexed by a duplicate-free list, each of which only writes its own
addresses or scratch addresses, can be reasoned about one owner at a time: if every block turns
`R0 p` into `R1 p`, and both relations only read addresses owned by `p`, then running all blocks
establishes every `R1 p`, and leaves every non-scratch address owned by nobody in the list
unchanged. -/
theorem runBlocks_local {α A β : Type} [DecidableEq α] {d : ℕ} (blk : β → List (Instr α A d))
    (own : β → α → Prop) (scratch : α → Prop) (R0 R1 : β → (α → A) → Prop)
    (hloc0 : ∀ p m m', (∀ a, own p a → m' a = m a) → R0 p m → R0 p m')
    (hloc1 : ∀ p m m', (∀ a, own p a → m' a = m a) → R1 p m → R1 p m')
    (hstep : ∀ p m, R0 p m → R1 p (runProg (blk p) m))
    (hframe : ∀ p m a, ¬ own p a → ¬ scratch a → runProg (blk p) m a = m a)
    (hdisj : ∀ p q, p ≠ q → ∀ a, own p a → ¬ own q a) (hns : ∀ p a, own p a → ¬ scratch a) :
    ∀ (l : List β), l.Nodup → ∀ m, (∀ p ∈ l, R0 p m) →
      (∀ p ∈ l, R1 p (runProg (l.flatMap blk) m)) ∧
      (∀ a, ¬ scratch a → (∀ p ∈ l, ¬ own p a) → runProg (l.flatMap blk) m a = m a)
  | [], _, m, _ => ⟨by simp, fun _ _ _ => rfl⟩
  | p :: l, hnd, m, h0 => by
      rw [List.nodup_cons] at hnd
      set m1 := runProg (blk p) m with hm1
      have hp1 : R1 p m1 := hstep p m (h0 p List.mem_cons_self)
      have hl0 : ∀ q ∈ l, R0 q m1 := by
        intro q hq
        refine hloc0 q m m1 (fun a ha => ?_) (h0 q (List.mem_cons_of_mem _ hq))
        refine hframe p m a (fun hpa => ?_) (hns q a ha)
        exact hdisj q p (fun e => hnd.1 (e ▸ hq)) a ha hpa
      obtain ⟨ih1, ih2⟩ := runBlocks_local blk own scratch R0 R1 hloc0 hloc1 hstep hframe hdisj hns
        l hnd.2 m1 hl0
      rw [runProg_flatMap_cons, ← hm1]
      refine ⟨fun q hq => ?_, fun a ha hown => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · refine hloc1 q m1 _ (fun a hqa => ih2 a (hns q a hqa) (fun r hr hra => ?_)) hp1
          exact hdisj q r (fun e => hnd.1 (e ▸ hr)) a hqa hra
        · exact ih1 q hq
      · rw [ih2 a ha (fun q hq => hown q (List.mem_cons_of_mem _ hq))]
        exact hframe p m a (hown p List.mem_cons_self) ha

/-! ## Section 3: Fixed-Address Memory Layout of the Block-Shift Simulation -/

/-- Addresses of the simulating cell program. For every simulated tape `j` and side `s`
(`true` = right of the head, `false` = left), level `r` owns the cells `cell j s r i` for
`i < 5 · 2^r` (five chunks of `2^r` cells) and an occupancy register `occ j s r`. The scanned
symbol lives in `ctr j`; `st` is the control state and `mv j` the pending move of head `j`. The
`…S` addresses are scratch copies used for double buffering. -/
inductive PAddr (k : ℕ) where
  -- The control-state register.
  | st
  -- Scratch copy of the control state.
  | stS
  -- The pending head move of tape `j`.
  | mv (j : Fin k)
  -- The scanned cell of tape `j`.
  | ctr (j : Fin k)
  -- Scratch copy of the scanned cell of tape `j`.
  | ctrS (j : Fin k)
  -- Cell `i` of level `r` on side `s` of tape `j`.
  | cell (j : Fin k) (s : Bool) (r i : ℕ)
  -- Scratch copy of a level cell.
  | cellS (j : Fin k) (s : Bool) (r i : ℕ)
  -- Occupancy register (number of chunks) of level `r` on side `s` of tape `j`.
  | occ (j : Fin k) (s : Bool) (r : ℕ)
  -- Scratch copy of an occupancy register.
  | occS (j : Fin k) (s : Bool) (r : ℕ)
  deriving DecidableEq

/-- Scratch addresses (used only for double buffering). -/
def PAddr.Scratch {k : ℕ} : PAddr k → Prop
  | .stS | .ctrS _ | .cellS _ _ _ _ | .occS _ _ _ => True
  | _ => False

/-- Memory cells hold a control state, a tape symbol, an occupancy count, and a move; each
address only uses the relevant component. -/
abbrev PCell (Q Γ : Type) := Q × Γ × Fin 6 × Dir

/-- Instructions of the simulation have uniform arity `k + 6`. -/
abbrev PInstr (k : ℕ) (Q Γ : Type) := Instr (PAddr k) (PCell Q Γ) (k + 6)

section Layout

variable {k : ℕ} {Q Γ : Type}

/-- The symbol component of a cell. -/
def sym (c : PCell Q Γ) : Γ := c.2.1

/-- The occupancy component of a cell, as a natural number. -/
def ov (c : PCell Q Γ) : ℕ := c.2.2.1.val

/-- The move component of a cell. -/
def dir (c : PCell Q Γ) : Dir := c.2.2.2

/-- Reduce a natural number into the occupancy range `Fin 6`. -/
def toOcc (x : ℕ) : Fin 6 := ⟨x % 6, Nat.mod_lt _ (by norm_num)⟩

/-- A cell carrying symbol `γ`. -/
def mkSym (M : MultiTapeTM k Q Γ) (γ : Γ) : PCell Q Γ := (M.start, γ, 0, .S)

/-- A cell carrying occupancy `x`. -/
def mkOcc (M : MultiTapeTM k Q Γ) (x : ℕ) : PCell Q Γ := (M.start, M.blank, toOcc x, .S)

/-- A cell carrying control state `q`. -/
def mkSt (M : MultiTapeTM k Q Γ) (q : Q) : PCell Q Γ := (q, M.blank, 0, .S)

/-- A cell carrying head move `δ`. -/
def mkDir (M : MultiTapeTM k Q Γ) (δ : Dir) : PCell Q Γ := (M.start, M.blank, 0, δ)

/-- The symbol stored by `mkSym`. -/
@[simp] theorem sym_mkSym (M : MultiTapeTM k Q Γ) (γ : Γ) : sym (mkSym M γ) = γ := rfl
/-- The move stored by `mkDir`. -/
@[simp] theorem dir_mkDir (M : MultiTapeTM k Q Γ) (δ : Dir) : dir (mkDir M δ) = δ := rfl
/-- The control state stored by `mkSt`. -/
@[simp] theorem fst_mkSt (M : MultiTapeTM k Q Γ) (q : Q) : (mkSt M q).1 = q := rfl

/-- Occupancies below `6` are stored exactly. -/
theorem ov_mkOcc (M : MultiTapeTM k Q Γ) {x : ℕ} (hx : x < 6) : ov (mkOcc M x) = x :=
  Nat.mod_eq_of_lt hx

/-- A copy instruction (arity padded to `k + 6`). -/
def cpy (dst src : PAddr k) : PInstr k Q Γ := ⟨dst, fun _ => src, fun v => v ⟨0, by omega⟩⟩

/-- Six source addresses, padded to arity `k + 6`. -/
def src6 (a0 a1 a2 a3 a4 a5 : PAddr k) : Fin (k + 6) → PAddr k := fun i =>
  match i.val with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | _ => a5

/-- Sources of the transition instructions: scratch state, then the `k` scratch scanned cells. -/
def tsrc (k : ℕ) : Fin (k + 6) → PAddr k := fun i =>
  if h : 1 ≤ i.val ∧ i.val ≤ k then .ctrS ⟨i.val - 1, by omega⟩ else .stS

/-- The simulated transition, read off the transition sources. -/
def ptrans (M : MultiTapeTM k Q Γ) (v : Fin (k + 6) → PCell Q Γ) : Q × (Fin k → Γ) × (Fin k → Dir) :=
  M.δ (v ⟨0, by omega⟩).1 fun j => sym (v ⟨j.val + 1, by omega⟩)

/-- Copy phase of the transition: snapshot state and scanned cells. -/
def transCopy : List (PInstr k Q Γ) :=
  cpy .stS .st :: (List.finRange k).map fun j => cpy (.ctrS j) (.ctr j)

/-- Compute phase of the transition: new state, written symbols, and moves. -/
def transComp (M : MultiTapeTM k Q Γ) : List (PInstr k Q Γ) :=
  ((⟨.st, tsrc k, fun v => mkSt M (ptrans M v).1⟩ : PInstr k Q Γ) ::
    (List.finRange k).map fun j => ⟨.ctr j, tsrc k, fun v => mkSym M ((ptrans M v).2.1 j)⟩) ++
  (List.finRange k).map fun j => ⟨.mv j, tsrc k, fun v => mkDir M ((ptrans M v).2.2 j)⟩

/-- Does move `δ` carry the head toward side `s` (so that side loses its nearest cell)? -/
def toward : Bool → Dir → Bool
  | true, .R => true
  | false, .L => true
  | _, _ => false

/-- Copy phase of a head move, one side: level-0 cells `0..5` and the level-0 occupancy. -/
def sideCopy (j : Fin k) (s : Bool) : List (PInstr k Q Γ) :=
  (List.range 6).map (fun i => cpy (.cellS j s 0 i) (.cell j s 0 i)) ++ [cpy (.occS j s 0) (.occ j s 0)]

/-- Copy phase of a head move on tape `j`: scanned cell and both sides' level-0 data. -/
def moveCopy (j : Fin k) : List (PInstr k Q Γ) :=
  cpy (.ctrS j) (.ctr j) :: (sideCopy j false ++ sideCopy j true)

/-- New scanned symbol after a move: the nearest cell on the side moved toward. -/
def newCtr (δ : Dir) (c l r : Γ) : Γ :=
  match δ with
  | .S => c
  | .L => l
  | .R => r

/-- New level-0 cell `i` on side `s`: shift toward the head if the head moved toward `s`, away
from it (inserting the old scanned symbol) if the head moved away. -/
def newL0 (s : Bool) (δ : Dir) (cur nxt prv : Γ) : Γ :=
  if toward s δ then nxt else if toward (!s) δ then prv else cur

/-- New level-0 occupancy on side `s`. -/
def newO0 (s : Bool) (δ : Dir) (o : ℕ) : ℕ :=
  if toward s δ then o - 1 else if toward (!s) δ then o + 1 else o

/-- Compute phase of a head move, one side: level-0 cells `0..4` and occupancy. -/
def sideComp (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) : List (PInstr k Q Γ) :=
  (List.range 5).map (fun i =>
    (⟨.cell j s 0 i, src6 (.mv j) (.cellS j s 0 i) (.cellS j s 0 (i + 1))
      (if i = 0 then .ctrS j else .cellS j s 0 (i - 1)) .stS .stS,
      fun v => mkSym M (newL0 s (dir (v ⟨0, by omega⟩)) (sym (v ⟨1, by omega⟩))
        (sym (v ⟨2, by omega⟩)) (sym (v ⟨3, by omega⟩)))⟩ : PInstr k Q Γ)) ++
  [⟨.occ j s 0, src6 (.mv j) (.occS j s 0) .stS .stS .stS .stS,
    fun v => mkOcc M (newO0 s (dir (v ⟨0, by omega⟩)) (ov (v ⟨1, by omega⟩)))⟩]

/-- The instruction computing the new scanned cell of tape `j`. -/
def ctrInstr (M : MultiTapeTM k Q Γ) (j : Fin k) : PInstr k Q Γ :=
  ⟨.ctr j, src6 (.mv j) (.ctrS j) (.cellS j false 0 0) (.cellS j true 0 0) .stS .stS,
    fun v => mkSym M (newCtr (dir (v ⟨0, by omega⟩)) (sym (v ⟨1, by omega⟩)) (sym (v ⟨2, by omega⟩))
      (sym (v ⟨3, by omega⟩)))⟩

/-- Compute phase of a head move on tape `j`. -/
def moveComp (M : MultiTapeTM k Q Γ) (j : Fin k) : List (PInstr k Q Γ) :=
  ctrInstr M j :: (sideComp M j false ++ sideComp M j true)

/-- New level-`r` cell `i` (chunk size `B`) under occupancy `o`: a pull refills from level
`r + 1` (shifted by the `o · B` cells still present). -/
def newU (B i o : ℕ) (u w w' : Γ) : Γ := if o = 0 then w else if o = 1 ∧ B ≤ i then w' else u

/-- New level-`(r+1)` cell under level-`r` occupancy `o`: a push prepends the last two chunks of
level `r` (`a4` when `o = 4`, `a5` when `o = 5`), a pull drops the first chunk. -/
def newW (o : ℕ) (w a4 a5 wp : Γ) : Γ :=
  if 4 ≤ o then (if o = 4 then a4 else a5) else if o ≤ 1 then wp else w

/-- New level-`r` occupancy after maintenance. -/
def newO (o : ℕ) : ℕ := if 4 ≤ o then o - 2 else if o ≤ 1 then o + 2 else o

/-- New level-`(r+1)` occupancy after maintenance of level `r`. -/
def newP (o p : ℕ) : ℕ := if 4 ≤ o then p + 1 else if o ≤ 1 then p - 1 else p

/-- Copy phase of level-`r` maintenance on side `s` of tape `j`. -/
def mCopy (j : Fin k) (s : Bool) (r : ℕ) : List (PInstr k Q Γ) :=
  (List.range (5 * 2 ^ r)).map (fun i => cpy (.cellS j s r i) (.cell j s r i)) ++
  (List.range (12 * 2 ^ r)).map (fun i => cpy (.cellS j s (r + 1) i) (.cell j s (r + 1) i)) ++
  [cpy (.occS j s r) (.occ j s r), cpy (.occS j s (r + 1)) (.occ j s (r + 1))]

/-- Compute phase of level-`r` maintenance on side `s` of tape `j`. Every instruction reads a
fixed set of scratch cells; only the multiplexing depends on the data. -/
def mComp (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (r : ℕ) : List (PInstr k Q Γ) :=
  (List.range (5 * 2 ^ r)).map (fun i =>
    (⟨.cell j s r i, src6 (.occS j s r) (.cellS j s r i) (.cellS j s (r + 1) i)
      (.cellS j s (r + 1) (i - 2 ^ r)) .stS .stS,
      fun v => mkSym M (newU (2 ^ r) i (ov (v ⟨0, by omega⟩)) (sym (v ⟨1, by omega⟩))
        (sym (v ⟨2, by omega⟩)) (sym (v ⟨3, by omega⟩)))⟩ : PInstr k Q Γ)) ++
  (List.range (10 * 2 ^ r)).map (fun i =>
    (⟨.cell j s (r + 1) i, src6 (.occS j s r) (.cellS j s (r + 1) i)
      (if i < 2 * 2 ^ r then .cellS j s r (2 * 2 ^ r + i) else .cellS j s (r + 1) (i - 2 * 2 ^ r))
      (if i < 2 * 2 ^ r then .cellS j s r (3 * 2 ^ r + i) else .cellS j s (r + 1) (i - 2 * 2 ^ r))
      (.cellS j s (r + 1) (i + 2 * 2 ^ r)) .stS,
      fun v => mkSym M (newW (ov (v ⟨0, by omega⟩)) (sym (v ⟨1, by omega⟩)) (sym (v ⟨2, by omega⟩))
        (sym (v ⟨3, by omega⟩)) (sym (v ⟨4, by omega⟩)))⟩ : PInstr k Q Γ)) ++
  [⟨.occ j s r, src6 (.occS j s r) .stS .stS .stS .stS .stS,
      fun v => mkOcc M (newO (ov (v ⟨0, by omega⟩)))⟩,
    ⟨.occ j s (r + 1), src6 (.occS j s r) (.occS j s (r + 1)) .stS .stS .stS .stS,
      fun v => mkOcc M (newP (ov (v ⟨0, by omega⟩)) (ov (v ⟨1, by omega⟩)))⟩]

/-- Level-`r` maintenance block on side `s` of tape `j`. -/
def mBlock (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (r : ℕ) : List (PInstr k Q Γ) :=
  mCopy j s r ++ mComp M j s r

/-- Levels maintained at simulated step `s` (out of `0, …, ⌊log₂ T⌋`): those with `2^r ∣ s`.
This list depends only on `(T, s)`, never on the data. -/
def levels (T s : ℕ) : List ℕ := (List.range (Nat.log 2 T + 1)).filter fun r => s % 2 ^ r = 0

/-- All (tape, side) pairs. -/
def pairs (k : ℕ) : List (Fin k × Bool) := (List.finRange k).flatMap fun j => [(j, false), (j, true)]

/-- All maintenance blocks of step `s`, grouped by (tape, side). -/
def maintAll (M : MultiTapeTM k Q Γ) (T s : ℕ) : List (PInstr k Q Γ) :=
  (pairs k).flatMap fun p => (levels T s).flatMap fun r => mBlock M p.1 p.2 r

/-- All head-move blocks. -/
def moveAll (M : MultiTapeTM k Q Γ) : List (PInstr k Q Γ) :=
  (List.finRange k).flatMap fun j => moveCopy j ++ moveComp M j

/-- The instructions simulating step `s` of a run of length `T`. -/
def pfStep (M : MultiTapeTM k Q Γ) (T s : ℕ) : List (PInstr k Q Γ) :=
  transCopy ++ transComp M ++ moveAll M ++ maintAll M T s

/-- **The Pippenger–Fischer oblivious simulation program** for `T` steps. -/
def pfProg (M : MultiTapeTM k Q Γ) (T : ℕ) : List (PInstr k Q Γ) :=
  (List.range T).flatMap fun t => pfStep M T (t + 1)

/-- Initial memory on inputs of length `n`: all occupancies `2`; the right side of tape `0`
holds input cells `1, 2, …` (level `r` starts at cell `2^(r+1) - 1`). -/
def pfInit (M : MultiTapeTM k Q Γ) (n : ℕ) : PAddr k → InitVal (PCell Q Γ)
  | .st => .const (mkSt M M.start)
  | .ctr j => if j.val = 0 ∧ 0 < n then .bit 0 (fun b => mkSym M (M.inp b)) else .const (mkSym M M.blank)
  | .cell j true r i =>
      if j.val = 0 ∧ 2 ^ (r + 1) - 1 + i < n then .bit (2 ^ (r + 1) - 1 + i) (fun b => mkSym M (M.inp b))
      else .const (mkSym M M.blank)
  | .occ _ _ _ => .const (mkOcc M 2)
  | _ => .const (mkSym M M.blank)

/-- `pfInit` only references input bits `< n`. -/
theorem pfInit_valid (M : MultiTapeTM k Q Γ) (n : ℕ) (a : PAddr k) : (pfInit M n a).Valid n := by
  cases a with
  | ctr j =>
      simp only [pfInit]; split
      · next h => exact h.2
      · trivial
  | cell j s r i =>
      cases s
      · trivial
      · simp only [pfInit]; split
        · next h => exact h.2
        · trivial
  | _ => trivial

end Layout

/-! ## Section 4: Semantics of the Copy and Compute Phases -/

section Semantics

variable {k : ℕ} {Q Γ : Type}

/-- Parallel-assignment side condition from disjoint source and destination predicates. -/
theorem par_cond {α A : Type} {d : ℕ} (P : List (Instr α A d)) (S D : α → Prop)
    (hSD : ∀ a, S a → D a → False) (hs : ∀ I ∈ P, ∀ i, S (I.src i)) (hd : ∀ I ∈ P, D I.dst) :
    ∀ I ∈ P, ∀ J ∈ P, ∀ i, I.src i ≠ J.dst :=
  fun I hI J hJ i h => hSD _ (hs I hI i) (h ▸ hd J hJ)

/-- Every source of `src6` satisfies a predicate holding of all six addresses. -/
theorem src6_all (S : PAddr k → Prop) {a0 a1 a2 a3 a4 a5 : PAddr k} (h0 : S a0) (h1 : S a1)
    (h2 : S a2) (h3 : S a3) (h4 : S a4) (h5 : S a5) (i : Fin (k + 6)) :
    S (src6 a0 a1 a2 a3 a4 a5 i) := by
  unfold src6; split <;> assumption

/-- Move registers. -/
def IsMv : PAddr k → Prop
  | .mv _ => True
  | _ => False

/-- Owned addresses of the (tape, side) pair `(j, s)`: its level cells and occupancies. -/
def OwnJS (j : Fin k) (s : Bool) : PAddr k → Prop
  | .cell j' s' _ _ => j' = j ∧ s' = s
  | .occ j' s' _ => j' = j ∧ s' = s
  | _ => False

/-- Semantics of a level-`r` maintenance block (`B = 2^r`): new cells of levels `r` and `r + 1`
and new occupancies are multiplexed from the old contents; every other non-scratch address is
untouched. -/
theorem mBlock_sem (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (r : ℕ) (m : PAddr k → PCell Q Γ) :
    (∀ i < 5 * 2 ^ r, runProg (mBlock M j s r) m (.cell j s r i) =
      mkSym M (newU (2 ^ r) i (ov (m (.occ j s r))) (sym (m (.cell j s r i)))
        (sym (m (.cell j s (r + 1) i))) (sym (m (.cell j s (r + 1) (i - 2 ^ r)))))) ∧
    (∀ i < 10 * 2 ^ r, runProg (mBlock M j s r) m (.cell j s (r + 1) i) =
      mkSym M (newW (ov (m (.occ j s r))) (sym (m (.cell j s (r + 1) i)))
        (if i < 2 * 2 ^ r then sym (m (.cell j s r (2 * 2 ^ r + i)))
          else sym (m (.cell j s (r + 1) (i - 2 * 2 ^ r))))
        (if i < 2 * 2 ^ r then sym (m (.cell j s r (3 * 2 ^ r + i)))
          else sym (m (.cell j s (r + 1) (i - 2 * 2 ^ r))))
        (sym (m (.cell j s (r + 1) (i + 2 * 2 ^ r)))))) ∧
    runProg (mBlock M j s r) m (.occ j s r) = mkOcc M (newO (ov (m (.occ j s r)))) ∧
    runProg (mBlock M j s r) m (.occ j s (r + 1)) =
      mkOcc M (newP (ov (m (.occ j s r))) (ov (m (.occ j s (r + 1))))) ∧
    ∀ a, ¬ a.Scratch → (∀ i < 5 * 2 ^ r, a ≠ .cell j s r i) →
      (∀ i < 10 * 2 ^ r, a ≠ .cell j s (r + 1) i) → a ≠ .occ j s r → a ≠ .occ j s (r + 1) →
      runProg (mBlock M j s r) m a = m a := by
  -- copy phase
  have hcS : ∀ I ∈ mCopy (Q := Q) (Γ := Γ) j s r, ∀ i, ¬ (I.src i).Scratch := by
    intro I hI i
    simp only [mCopy, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl | rfl <;> simp [cpy, PAddr.Scratch]
  have hcD : ∀ I ∈ mCopy (Q := Q) (Γ := Γ) j s r, I.dst.Scratch := by
    intro I hI
    simp only [mCopy, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl | rfl <;> simp [cpy, PAddr.Scratch]
  have hcN : ((mCopy (Q := Q) (Γ := Γ) j s r).map Instr.dst).Nodup := by
    simp only [mCopy, cpy, List.map_append, List.map_map, Function.comp_def, List.map_cons,
      List.map_nil]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · intro a ha b hb; simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; simp
    · simp
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hb with rfl | rfl <;> simp
  obtain ⟨hc1, hc2⟩ := runProg_parallel _ (par_cond _ (fun a => ¬ a.Scratch) PAddr.Scratch
    (fun a h1 h2 => h1 h2) hcS hcD) hcN m
  set m1 := runProg (mCopy (Q := Q) (Γ := Γ) j s r) m with hm1
  have m1u : ∀ i < 5 * 2 ^ r, m1 (.cellS j s r i) = m (.cell j s r i) := fun i hi =>
    hc1 (cpy (.cellS j s r i) (.cell j s r i)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  have m1w : ∀ i < 12 * 2 ^ r, m1 (.cellS j s (r + 1) i) = m (.cell j s (r + 1) i) := fun i hi =>
    hc1 (cpy (.cellS j s (r + 1) i) (.cell j s (r + 1) i)) (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
  have m1o : m1 (.occS j s r) = m (.occ j s r) :=
    hc1 (cpy (.occS j s r) (.occ j s r)) (List.mem_append_right _ (List.mem_cons_self ..))
  have m1p : m1 (.occS j s (r + 1)) = m (.occ j s (r + 1)) :=
    hc1 (cpy (.occS j s (r + 1)) (.occ j s (r + 1)))
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have m1f : ∀ a, ¬ a.Scratch → m1 a = m a := fun a ha =>
    hc2 a (fun I hI h => ha (h ▸ hcD I hI))
  -- compute phase
  have hdS : ∀ I ∈ mComp M j s r, ∀ i, (I.src i).Scratch := by
    intro I hI i
    simp only [mComp, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with (⟨i', _, rfl⟩ | ⟨i', _, rfl⟩) | rfl | rfl
    · exact src6_all _ trivial trivial trivial trivial trivial trivial i
    · exact src6_all _ trivial trivial (by split <;> trivial) (by split <;> trivial) trivial trivial i
    · exact src6_all _ trivial trivial trivial trivial trivial trivial i
    · exact src6_all _ trivial trivial trivial trivial trivial trivial i
  have hdD : ∀ I ∈ mComp M j s r, ¬ I.dst.Scratch ∧ OwnJS j s I.dst := by
    intro I hI
    simp only [mComp, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | rfl | rfl <;>
      exact ⟨fun h => h, ⟨rfl, rfl⟩⟩
  have hdN : ((mComp M j s r).map Instr.dst).Nodup := by
    simp only [mComp, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · intro a ha b hb; simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; simp
    · simp
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at ha hb
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases hb with rfl | rfl <;> simp
  obtain ⟨hd1, hd2⟩ := runProg_parallel _ (par_cond _ PAddr.Scratch (fun a => ¬ a.Scratch)
    (fun a h1 h2 => h2 h1) hdS (fun I hI => (hdD I hI).1)) hdN m1
  rw [mBlock, runProg_append, ← hm1]
  have hB : 0 < 2 ^ r := by positivity
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, fun a ha hA hB' hC hD => ?_⟩
  · rw [hd1 _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))]
    simp only [Instr.val, src6]
    rw [m1o, m1u i hi, m1w i (by omega), m1w (i - 2 ^ r) (by omega)]
  · rw [hd1 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))]
    simp only [Instr.val, src6]
    rw [m1o, m1w i (by omega), m1w (i + 2 * 2 ^ r) (by omega)]
    by_cases h2 : i < 2 * 2 ^ r
    · simp only [h2, ite_true]
      rw [m1u _ (by omega), m1u _ (by omega)]
    · simp only [h2, ite_false]
      rw [m1w _ (by omega)]
  · rw [hd1 _ (List.mem_append_right _ (List.mem_cons_self ..))]
    simp only [Instr.val, src6]; rw [m1o]
  · rw [hd1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
    simp only [Instr.val, src6]; rw [m1o, m1p]
  · rw [hd2 a ?_, m1f a ha]
    intro I hI h
    simp only [mComp, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with (⟨i', hi', rfl⟩ | ⟨i', hi', rfl⟩) | rfl | rfl
    · exact hA i' hi' h.symm
    · exact hB' i' hi' h.symm
    · exact hC h.symm
    · exact hD h.symm

end Semantics

/-! ## Section 5: Semantics of the Transition and Head-Move Blocks -/

section MoveSemantics

variable {k : ℕ} {Q Γ : Type}

/-- Duplicate-freeness of the destinations of one side of a head-move copy phase. -/
private theorem sideCopy_nodup (j : Fin k) (s : Bool) :
    ((sideCopy (Q := Q) (Γ := Γ) j s).map Instr.dst).Nodup := by
  simp only [sideCopy, cpy, List.map_append, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil]
  refine List.nodup_append.mpr ⟨(List.nodup_range).map (fun a b h => by simpa using h), by simp, ?_⟩
  intro a ha b hb; simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  obtain ⟨_, _, rfl⟩ := ha; subst hb; simp

/-- Duplicate-freeness of the destinations of one side of a head-move compute phase. -/
private theorem sideComp_nodup (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) :
    ((sideComp M j s).map Instr.dst).Nodup := by
  simp only [sideComp, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
  refine List.nodup_append.mpr ⟨(List.nodup_range).map (fun a b h => by simpa using h), by simp, ?_⟩
  intro a ha b hb; simp only [List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  obtain ⟨_, _, rfl⟩ := ha; subst hb; simp

/-- Semantics of the head-move block of tape `j`. -/
theorem moveBlock_sem (M : MultiTapeTM k Q Γ) (j : Fin k) (m : PAddr k → PCell Q Γ) :
    runProg (moveCopy j ++ moveComp M j) m (.ctr j) =
      mkSym M (newCtr (dir (m (.mv j))) (sym (m (.ctr j))) (sym (m (.cell j false 0 0)))
        (sym (m (.cell j true 0 0)))) ∧
    (∀ s, ∀ i < 5, runProg (moveCopy j ++ moveComp M j) m (.cell j s 0 i) =
      mkSym M (newL0 s (dir (m (.mv j))) (sym (m (.cell j s 0 i))) (sym (m (.cell j s 0 (i + 1))))
        (if i = 0 then sym (m (.ctr j)) else sym (m (.cell j s 0 (i - 1)))))) ∧
    (∀ s, runProg (moveCopy j ++ moveComp M j) m (.occ j s 0) =
      mkOcc M (newO0 s (dir (m (.mv j))) (ov (m (.occ j s 0))))) ∧
    ∀ a, ¬ a.Scratch → a ≠ .ctr j → (∀ s, ∀ i < 5, a ≠ .cell j s 0 i) → (∀ s, a ≠ .occ j s 0) →
      runProg (moveCopy j ++ moveComp M j) m a = m a := by
  have memC : ∀ I, I ∈ moveCopy (Q := Q) (Γ := Γ) j → I = cpy (.ctrS j) (.ctr j) ∨
      ∃ s, (∃ i < 6, I = cpy (.cellS j s 0 i) (.cell j s 0 i)) ∨ I = cpy (.occS j s 0) (.occ j s 0) := by
    intro I hI
    simp only [moveCopy, sideCopy, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hI
    rcases hI with h | ((⟨i, hi, rfl⟩ | h) | (⟨i, hi, rfl⟩ | h))
    · exact Or.inl h
    · exact Or.inr ⟨false, Or.inl ⟨i, hi, rfl⟩⟩
    · exact Or.inr ⟨false, Or.inr h⟩
    · exact Or.inr ⟨true, Or.inl ⟨i, hi, rfl⟩⟩
    · exact Or.inr ⟨true, Or.inr h⟩
  have hcS : ∀ I ∈ moveCopy (Q := Q) (Γ := Γ) j, ∀ i, ¬ (I.src i).Scratch := by
    intro I hI i
    rcases memC I hI with rfl | ⟨s, ⟨_, _, rfl⟩ | rfl⟩ <;> simp [cpy, PAddr.Scratch]
  have hcD : ∀ I ∈ moveCopy (Q := Q) (Γ := Γ) j, I.dst.Scratch := by
    intro I hI
    rcases memC I hI with rfl | ⟨s, ⟨_, _, rfl⟩ | rfl⟩ <;> simp [cpy, PAddr.Scratch]
  have hcN : ((moveCopy (Q := Q) (Γ := Γ) j).map Instr.dst).Nodup := by
    rw [moveCopy, List.map_cons, List.nodup_cons, List.map_append]
    refine ⟨?_, List.nodup_append.mpr ⟨sideCopy_nodup j false, sideCopy_nodup j true, ?_⟩⟩
    · simp [sideCopy, cpy]
    · intro a ha b hb
      simp only [sideCopy, cpy, List.map_append, List.map_map, Function.comp_def, List.map_cons,
        List.map_nil, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨_, _, rfl⟩ | rfl <;> rcases hb with ⟨_, _, rfl⟩ | rfl <;> simp
  obtain ⟨hc1, hc2⟩ := runProg_parallel _ (par_cond _ (fun a => ¬ a.Scratch) PAddr.Scratch
    (fun a h1 h2 => h1 h2) hcS hcD) hcN m
  set m1 := runProg (moveCopy (Q := Q) (Γ := Γ) j) m with hm1
  have m1c : m1 (.ctrS j) = m (.ctr j) := hc1 _ (List.mem_cons_self ..)
  have m1l : ∀ s, ∀ i < 6, m1 (.cellS j s 0 i) = m (.cell j s 0 i) := by
    intro s i hi
    refine hc1 (cpy (.cellS j s 0 i) (.cell j s 0 i)) (List.mem_cons_of_mem _ ?_)
    cases s
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have m1o : ∀ s, m1 (.occS j s 0) = m (.occ j s 0) := by
    intro s
    refine hc1 (cpy (.occS j s 0) (.occ j s 0)) (List.mem_cons_of_mem _ ?_)
    cases s
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))
  have m1f : ∀ a, ¬ a.Scratch → m1 a = m a := fun a ha =>
    hc2 a (fun I hI h => ha (h ▸ hcD I hI))
  -- compute phase
  have memD : ∀ I, I ∈ moveComp M j → I = ctrInstr M j ∨ ∃ s, I ∈ sideComp M j s := by
    intro I hI
    rcases List.mem_cons.mp hI with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr ⟨false, h⟩
      · exact Or.inr ⟨true, h⟩
  have memS : ∀ s I, I ∈ sideComp M j s → (∃ i < 5, I.dst = .cell j s 0 i ∧ ∀ q, (I.src q).Scratch ∨
      IsMv (I.src q)) ∨ (I.dst = .occ j s 0 ∧ ∀ q, (I.src q).Scratch ∨ IsMv (I.src q)) := by
    intro s I hI
    simp only [sideComp, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hI
    rcases hI with ⟨i, hi, rfl⟩ | rfl
    · refine Or.inl ⟨i, hi, rfl, fun q => ?_⟩
      refine src6_all (fun a => PAddr.Scratch a ∨ IsMv a) ?_ ?_ ?_ ?_ ?_ ?_ q
      all_goals (try split) <;> simp [PAddr.Scratch, IsMv]
    · refine Or.inr ⟨rfl, fun q => ?_⟩
      refine src6_all (fun a => PAddr.Scratch a ∨ IsMv a) ?_ ?_ ?_ ?_ ?_ ?_ q
      all_goals simp [PAddr.Scratch, IsMv]
  have hdS : ∀ I ∈ moveComp M j, ∀ q, (I.src q).Scratch ∨ IsMv (I.src q) := by
    intro I hI q
    rcases memD I hI with rfl | ⟨s, hs⟩
    · refine src6_all (fun a => PAddr.Scratch a ∨ IsMv a) ?_ ?_ ?_ ?_ ?_ ?_ q
      all_goals simp [PAddr.Scratch, IsMv]
    · rcases memS s I hs with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> exact h q
  have hdD : ∀ I ∈ moveComp M j, ¬ I.dst.Scratch ∧ ¬ IsMv I.dst := by
    intro I hI
    rcases memD I hI with rfl | ⟨s, hs⟩
    · exact ⟨fun h => h, fun h => h⟩
    · rcases memS s I hs with ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact ⟨fun h => h, fun h => h⟩
  have hdN : ((moveComp M j).map Instr.dst).Nodup := by
    rw [moveComp, List.map_cons, List.nodup_cons, List.map_append]
    refine ⟨?_, List.nodup_append.mpr ⟨sideComp_nodup M j false, sideComp_nodup M j true, ?_⟩⟩
    · simp [sideComp, ctrInstr]
    · intro a ha b hb
      simp only [sideComp, List.map_append, List.map_map, Function.comp_def, List.map_cons,
        List.map_nil, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at ha hb
      rcases ha with ⟨_, _, rfl⟩ | rfl <;> rcases hb with ⟨_, _, rfl⟩ | rfl <;> simp
  obtain ⟨hd1, hd2⟩ := runProg_parallel _ (par_cond _ (fun a => a.Scratch ∨ IsMv a)
    (fun a => ¬ a.Scratch ∧ ¬ IsMv a) (fun a h1 h2 => h1.elim h2.1 h2.2) hdS hdD) hdN m1
  have m1mv : m1 (.mv j) = m (.mv j) := m1f _ (fun h => h)
  rw [runProg_append, ← hm1]
  refine ⟨?_, fun s i hi => ?_, fun s => ?_, fun a ha h1 h2 h3 => ?_⟩
  · have e := hd1 (ctrInstr M j) (List.mem_cons_self ..)
    rw [show (ctrInstr M j).dst = .ctr j from rfl] at e
    rw [e]
    simp only [Instr.val, ctrInstr, src6]
    rw [m1mv, m1c, m1l false 0 (by omega), m1l true 0 (by omega)]
  · have hmem : (⟨.cell j s 0 i, src6 (.mv j) (.cellS j s 0 i) (.cellS j s 0 (i + 1))
        (if i = 0 then .ctrS j else .cellS j s 0 (i - 1)) .stS .stS,
        fun v => mkSym M (newL0 s (dir (v ⟨0, by omega⟩)) (sym (v ⟨1, by omega⟩))
          (sym (v ⟨2, by omega⟩)) (sym (v ⟨3, by omega⟩)))⟩ : PInstr k Q Γ) ∈ moveComp M j := by
      refine List.mem_cons_of_mem _ ?_
      cases s
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
      · exact List.mem_append_right _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    rw [hd1 _ hmem]
    simp only [Instr.val, src6]
    rw [m1mv, m1l s i (by omega), m1l s (i + 1) (by omega)]
    by_cases h0 : i = 0
    · simp only [h0, ite_true]; rw [m1c]
    · simp only [h0, ite_false]; rw [m1l s (i - 1) (by omega)]
  · have hmem : (⟨.occ j s 0, src6 (.mv j) (.occS j s 0) .stS .stS .stS .stS,
        fun v => mkOcc M (newO0 s (dir (v ⟨0, by omega⟩)) (ov (v ⟨1, by omega⟩)))⟩ : PInstr k Q Γ) ∈
        moveComp M j := by
      refine List.mem_cons_of_mem _ ?_
      cases s
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))
    rw [hd1 _ hmem]
    simp only [Instr.val, src6]
    rw [m1mv, m1o s]
  · rw [hd2 a ?_, m1f a ha]
    intro I hI h
    rcases memD I hI with rfl | ⟨s, hs⟩
    · exact h1 h.symm
    · rcases memS s I hs with ⟨i, hi, hdst, _⟩ | ⟨hdst, _⟩
      · exact h2 s i hi (hdst ▸ h).symm
      · exact h3 s (hdst ▸ h).symm

/-- Semantics of the transition block. -/
theorem trans_sem (M : MultiTapeTM k Q Γ) (m : PAddr k → PCell Q Γ) :
    (runProg (transCopy ++ transComp M) m .st).1 = (M.δ (m .st).1 fun j => sym (m (.ctr j))).1 ∧
    (∀ j, sym (runProg (transCopy ++ transComp M) m (.ctr j)) =
      (M.δ (m .st).1 fun j => sym (m (.ctr j))).2.1 j) ∧
    (∀ j, dir (runProg (transCopy ++ transComp M) m (.mv j)) =
      (M.δ (m .st).1 fun j => sym (m (.ctr j))).2.2 j) ∧
    ∀ a, ¬ a.Scratch → a ≠ .st → (∀ j, a ≠ .ctr j) → (∀ j, a ≠ .mv j) →
      runProg (transCopy ++ transComp M) m a = m a := by
  have hcS : ∀ I ∈ transCopy (k := k) (Q := Q) (Γ := Γ), ∀ i, ¬ (I.src i).Scratch := by
    intro I hI i
    simp only [transCopy, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hI
    rcases hI with rfl | ⟨_, rfl⟩ <;> simp [cpy, PAddr.Scratch]
  have hcD : ∀ I ∈ transCopy (k := k) (Q := Q) (Γ := Γ), I.dst.Scratch := by
    intro I hI
    simp only [transCopy, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hI
    rcases hI with rfl | ⟨_, rfl⟩ <;> simp [cpy, PAddr.Scratch]
  have hcN : ((transCopy (k := k) (Q := Q) (Γ := Γ)).map Instr.dst).Nodup := by
    simp only [transCopy, cpy, List.map_cons, List.map_map, Function.comp_def, List.nodup_cons,
      List.mem_map, List.mem_finRange, true_and]
    exact ⟨by simp, (List.nodup_finRange k).map (fun a b h => by simpa using h)⟩
  obtain ⟨hc1, hc2⟩ := runProg_parallel _ (par_cond _ (fun a => ¬ a.Scratch) PAddr.Scratch
    (fun a h1 h2 => h1 h2) hcS hcD) hcN m
  set m1 := runProg (transCopy (k := k) (Q := Q) (Γ := Γ)) m with hm1
  have m1s : m1 .stS = m .st := hc1 _ (List.mem_cons_self ..)
  have m1c : ∀ j, m1 (.ctrS j) = m (.ctr j) := fun j =>
    hc1 (cpy (.ctrS j) (.ctr j)) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have m1f : ∀ a, ¬ a.Scratch → m1 a = m a := fun a ha =>
    hc2 a (fun I hI h => ha (h ▸ hcD I hI))
  have htsrc : ∀ i, (tsrc k i).Scratch := by
    intro i; unfold tsrc; split <;> trivial
  have memD : ∀ I, I ∈ transComp M → I.src = tsrc k ∧ (I.dst = .st ∨ (∃ j, I.dst = .ctr j) ∨
      ∃ j, I.dst = .mv j) := by
    intro I hI
    simp only [transComp, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
      true_and] at hI
    rcases hI with (rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl ⟨j, rfl⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨j, rfl⟩)⟩
  have hdN : ((transComp M).map Instr.dst).Nodup := by
    simp only [transComp, List.map_append, List.map_cons, List.map_map, Function.comp_def]
    refine List.nodup_append.mpr ⟨?_, (List.nodup_finRange k).map (fun a b h => by simpa using h), ?_⟩
    · rw [List.nodup_cons]
      exact ⟨by simp, (List.nodup_finRange k).map (fun a b h => by simpa using h)⟩
    · intro a ha b hb
      simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at ha hb
      obtain ⟨_, rfl⟩ := hb
      rcases ha with rfl | ⟨_, rfl⟩ <;> simp
  obtain ⟨hd1, hd2⟩ := runProg_parallel _ (par_cond _ PAddr.Scratch (fun a => ¬ a.Scratch)
    (fun a h1 h2 => h2 h1) (fun I hI i => (memD I hI).1 ▸ htsrc i) (fun I hI => by
      rcases (memD I hI).2 with h | ⟨j, h⟩ | ⟨j, h⟩ <;> rw [h] <;> exact fun h => h)) hdN m1
  have h0 : tsrc k ⟨0, by omega⟩ = .stS := by simp [tsrc]
  have hj : ∀ j : Fin k, tsrc k ⟨j.val + 1, by omega⟩ = .ctrS j := by
    intro j; simp [tsrc]
  have htr : ptrans M (fun i => m1 (tsrc k i)) = M.δ (m .st).1 fun j => sym (m (.ctr j)) := by
    simp only [ptrans, h0, hj, m1s, m1c]
  rw [runProg_append, ← hm1]
  refine ⟨?_, fun j => ?_, fun j => ?_, fun a ha h1 h2 h3 => ?_⟩
  · rw [hd1 _ (List.mem_append_left _ (List.mem_cons_self ..))]
    simp only [Instr.val, fst_mkSt]; rw [htr]
  · rw [hd1 ⟨.ctr j, tsrc k, fun v => mkSym M ((ptrans M v).2.1 j)⟩ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))]
    simp only [Instr.val, sym_mkSym]; rw [htr]
  · rw [hd1 ⟨.mv j, tsrc k, fun v => mkDir M ((ptrans M v).2.2 j)⟩ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))]
    simp only [Instr.val, dir_mkDir]; rw [htr]
  · rw [hd2 a ?_, m1f a ha]
    intro I hI h
    rcases (memD I hI).2 with h' | ⟨j, h'⟩ | ⟨j, h'⟩ <;> rw [h'] at h
    · exact h1 h.symm
    · exact h2 j h.symm
    · exact h3 j h.symm

end MoveSemantics

/-! ## Section 6: The Simulation Relation and Its Preservation -/

section Relation

variable {k : ℕ} {Q Γ : Type}

/-- Number of cells stored in levels `< r` under occupancy vector `o` (level `q` holds
`o q · 2^q` cells). -/
def pre (o : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => pre o r + o r * 2 ^ r

/-- Orientation of side `s` relative to the head (`+1` right, `-1` left). -/
def sgn (s : Bool) : ℤ := if s then 1 else -1

/-- **Side relation.** The occupancy registers of side `s` of tape `j` hold `o`, and every
occupied cell `i` of level `r` holds the tape symbol at distance `1 + pre o r + i` from the head
`h` on side `s`. Reading the levels in order therefore reconstructs that side of the tape. -/
def SideRel (m : PAddr k → PCell Q Γ) (j : Fin k) (s : Bool) (τ : ℤ → Γ) (h : ℤ) (o : ℕ → ℕ) :
    Prop :=
  (∀ r, ov (m (.occ j s r)) = o r) ∧
  ∀ r i, i < o r * 2 ^ r → sym (m (.cell j s r i)) = τ (h + sgn s * ((1 + pre o r + i : ℕ) : ℤ))

/-- The side relation only reads addresses owned by `(j, s)`. -/
theorem SideRel.congr {m m' : PAddr k → PCell Q Γ} {j : Fin k} {s : Bool} {τ : ℤ → Γ} {h : ℤ}
    {o : ℕ → ℕ} (hm : ∀ a, OwnJS j s a → m' a = m a) (hr : SideRel m j s τ h o) :
    SideRel m' j s τ h o :=
  ⟨fun r => by rw [hm _ (by simp [OwnJS])]; exact hr.1 r,
    fun r i hi => by rw [hm _ (by simp [OwnJS])]; exact hr.2 r i hi⟩

/-- Occupancies recorded by a side relation are at most `5`. -/
theorem SideRel.le_five {m : PAddr k → PCell Q Γ} {j : Fin k} {s : Bool} {τ : ℤ → Γ} {h : ℤ}
    {o : ℕ → ℕ} (hr : SideRel m j s τ h o) (r : ℕ) : o r ≤ 5 := by
  rw [← hr.1 r]; have := (m (.occ j s r)).2.2.1.isLt; unfold ov; omega

/-- `pre` only depends on the levels below its argument. -/
theorem pre_congr (o o' : ℕ → ℕ) : ∀ q, (∀ p < q, o' p = o p) → pre o' q = pre o q
  | 0, _ => rfl
  | q + 1, h => by
      simp only [pre]; rw [pre_congr o o' q (fun p hp => h p (by omega)), h q (by omega)]

/-- Maintenance conserves the number of cells in levels `r` and `r + 1`. -/
theorem maint_conserve (r : ℕ) (o : ℕ → ℕ) (hp : 1 ≤ o (r + 1)) :
    maint r o r * 2 ^ r + maint r o (r + 1) * 2 ^ (r + 1) =
      o r * 2 ^ r + o (r + 1) * 2 ^ (r + 1) := by
  rw [maint_self, maint_succ, pow_succ]
  split_ifs with h4 h1
  · obtain ⟨a, ha⟩ : ∃ a, o r = a + 2 := ⟨o r - 2, by omega⟩
    rw [ha, Nat.add_sub_cancel]; ring
  · obtain ⟨b, hb⟩ : ∃ b, o (r + 1) = b + 1 := ⟨o (r + 1) - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]; ring
  · rfl

/-- Maintenance of level `r` does not move levels `≤ r`. -/
theorem pre_maint_le (r : ℕ) (o : ℕ → ℕ) (q : ℕ) (hq : q ≤ r) : pre (maint r o) q = pre o q :=
  pre_congr o _ q (fun p hp => maint_other r o p (by omega) (by omega))

/-- Start of level `r + 1` after maintenance of level `r`. -/
theorem pre_maint_succ (r : ℕ) (o : ℕ → ℕ) :
    pre (maint r o) (r + 1) = pre o r + maint r o r * 2 ^ r := by
  show pre (maint r o) r + maint r o r * 2 ^ r = _
  rw [pre_maint_le r o r le_rfl]

/-- Maintenance of level `r` does not move levels `≥ r + 2`. -/
theorem pre_maint_ge (r : ℕ) (o : ℕ → ℕ) (hp : 1 ≤ o (r + 1)) :
    ∀ q, r + 2 ≤ q → pre (maint r o) q = pre o q
  | 0, h => absurd h (by omega)
  | q + 1, h => by
      rcases Nat.lt_or_ge (r + 2) (q + 1) with h' | h'
      · show pre (maint r o) q + maint r o q * 2 ^ q = pre o q + o q * 2 ^ q
        rw [pre_maint_ge r o hp q (by omega), maint_other r o q (by omega) (by omega)]
      · have hq : q = r + 1 := by omega
        subst hq
        show pre (maint r o) (r + 1) + maint r o (r + 1) * 2 ^ (r + 1) =
          pre o r + o r * 2 ^ r + o (r + 1) * 2 ^ (r + 1)
        rw [pre_maint_succ]
        have := maint_conserve r o hp
        omega

/-- `newU` with occupancy `1` past the first chunk reads level `r + 1`. -/
theorem if_neg_one_pos {B i : ℕ} {u w w' : Γ} (hb : B ≤ i) : newU B i 1 u w w' = w' := by
  simp [newU, hb]

/-- `newU` with occupancy `1` inside the first chunk keeps the cell. -/
theorem if_neg_one_neg {B i : ℕ} {u w w' : Γ} (hb : ¬ B ≤ i) : newU B i 1 u w w' = u := by
  simp [newU, hb]

/-- `newU` with occupancy `≥ 2` keeps the cell. -/
theorem newU_ge_two {B i o : ℕ} {u w w' : Γ} (h : 2 ≤ o) : newU B i o u w w' = u := by
  unfold newU; rw [ite_neg' (by omega), ite_neg' (by omega)]

/-- `newW` under a pull drops the first chunk. -/
theorem newW_pull {o : ℕ} {w a4 a5 wp : Γ} (h : o ≤ 1) : newW o w a4 a5 wp = wp := by
  unfold newW; rw [ite_neg' (by omega), ite_pos' h]

/-- `newW` without rebalancing keeps the cell. -/
theorem newW_keep {o : ℕ} {w a4 a5 wp : Γ} (h1 : 2 ≤ o) (h2 : o ≤ 3) : newW o w a4 a5 wp = w := by
  unfold newW; rw [ite_neg' (by omega), ite_neg' (by omega)]

/-- `newW` with occupancy `4` takes the pushed cell `a4`. -/
theorem newW_four {w a4 a5 wp : Γ} : newW 4 w a4 a5 wp = a4 := rfl

/-- `newW` with occupancy `5` takes the pushed cell `a5`. -/
theorem newW_five {w a4 a5 wp : Γ} : newW 5 w a4 a5 wp = a5 := rfl

/-- **Maintenance preserves the side relation.** If level `r` holds at most `5` chunks and level
`r + 1` between `1` and `4`, the level-`r` block realizes the abstract rebalancing `maint r`. -/
theorem mBlock_rel (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (r : ℕ)
    (m : PAddr k → PCell Q Γ) (τ : ℤ → Γ) (h : ℤ) (o : ℕ → ℕ) (hrel : SideRel m j s τ h o)
    (hp1 : 1 ≤ o (r + 1)) (hp4 : o (r + 1) ≤ 4) :
    SideRel (runProg (mBlock M j s r) m) j s τ h (maint r o) := by
  have h5 := hrel.le_five r
  obtain ⟨hU, hW, hO, hP, hF⟩ := mBlock_sem M j s r m
  have hov : ov (m (.occ j s r)) = o r := hrel.1 r
  have hov1 : ov (m (.occ j s (r + 1))) = o (r + 1) := hrel.1 (r + 1)
  have key : ∀ q i, i < o q * 2 ^ q → ∀ off : ℕ, off = 1 + pre o q + i →
      sym (m (.cell j s q i)) = τ (h + sgn s * (off : ℤ)) := by
    intro q i hi off hoff; rw [hoff]; exact hrel.2 q i hi
  have hms := maint_self r o
  have hmu := maint_succ r o
  have hpre1 : pre o (r + 1) = pre o r + o r * 2 ^ r := rfl
  have hB2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  refine ⟨fun q => ?_, fun q i hi => ?_⟩
  · rcases Nat.lt_trichotomy q r with hq | rfl | hq
    · rw [hF (.occ j s q) (fun h => h) (by simp) (by simp) (by simp; omega) (by simp; omega), hrel.1 q,
        maint_other r o q (by omega) (by omega)]
    · rw [hO, hov, hms, ov_mkOcc M (by unfold newO; split_ifs <;> omega)]; rfl
    · rcases Nat.lt_or_ge (r + 1) q with hq2 | hq2
      · rw [hF (.occ j s q) (fun h => h) (by simp) (by simp) (by simp; omega) (by simp; omega),
          hrel.1 q, maint_other r o q (by omega) (by omega)]
      · have hq' : q = r + 1 := by omega
        subst hq'
        rw [hP, hov, hov1, hmu, ov_mkOcc M (by unfold newP; split_ifs <;> omega)]; rfl
  · rcases Nat.lt_trichotomy q r with hq | rfl | hq
    · rw [maint_other r o q (by omega) (by omega)] at hi
      rw [hF (.cell j s q i) (fun h => h) (by simp; omega) (by simp; omega) (by simp) (by simp),
        pre_maint_le r o q (by omega)]
      exact hrel.2 q i hi
    · have hle : maint q o q ≤ 3 := by rw [hms]; split_ifs <;> omega
      have hi5 : i < 5 * 2 ^ q := lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (by omega))
      rw [hU i hi5, sym_mkSym, hov, pre_maint_le q o q le_rfl]
      have hw : ∀ i', i' < 2 * 2 ^ q → i' < o (q + 1) * 2 ^ (q + 1) := fun i' hi' =>
        lt_of_lt_of_le (by rw [hB2]; omega) (Nat.mul_le_mul_right _ hp1)
      have hmv : maint q o q = newO (o q) := by rw [hms]; rfl
      rw [hmv] at hi
      rcases (by omega : o q = 0 ∨ o q = 1 ∨ 2 ≤ o q) with h0 | h1 | h2
      · rw [h0] at hi hpre1 ⊢
        rw [show newO 0 = 2 from rfl] at hi
        exact key (q + 1) i (hw i (by omega)) _ (by omega)
      · rw [h1] at hi hpre1 ⊢
        rw [show newO 1 = 3 from rfl] at hi
        by_cases hb : 2 ^ q ≤ i
        · rw [show newU (2 ^ q) i 1 _ _ _ = _ from if_neg_one_pos hb]
          exact key (q + 1) _ (hw _ (by omega)) _ (by omega)
        · rw [show newU (2 ^ q) i 1 _ _ _ = _ from if_neg_one_neg hb]
          exact key q i (by rw [h1]; omega) _ (by omega)
      · have hle' : newO (o q) ≤ o q := by unfold newO; split_ifs <;> omega
        rw [show newU (2 ^ q) i (o q) _ _ _ = _ from newU_ge_two h2]
        exact key q i (lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hle')) _ rfl
    · rcases Nat.lt_or_ge (r + 1) q with hq2 | hq2
      · rw [maint_other r o q (by omega) (by omega)] at hi
        rw [hF (.cell j s q i) (fun h => h) (by simp; omega) (by simp; omega) (by simp)
          (by simp), pre_maint_ge r o hp1 q (by omega)]
        exact hrel.2 q i hi
      · have hq' : q = r + 1 := by omega
        subst hq'
        have hle : maint r o (r + 1) ≤ 5 := by rw [hmu]; split_ifs <;> omega
        have hi10 : i < 10 * 2 ^ r := by
          have := lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hle); rw [hB2] at this; omega
        rw [hW i hi10, sym_mkSym, hov, pre_maint_succ]
        have hmv : maint r o r = newO (o r) := by rw [hms]; rfl
        have hmv1 : maint r o (r + 1) = newP (o r) (o (r + 1)) := by rw [hmu]; rfl
        rw [hmv]
        rw [hmv1, hB2] at hi
        have kr : ∀ i', i' < o r * 2 ^ r → ∀ off : ℕ, off = 1 + pre o r + i' →
            sym (m (.cell j s r i')) = τ (h + sgn s * (off : ℤ)) := key r
        have kr1 : ∀ i', i' < o (r + 1) * (2 * 2 ^ r) → ∀ off : ℕ,
            off = 1 + pre o r + o r * 2 ^ r + i' →
            sym (m (.cell j s (r + 1) i')) = τ (h + sgn s * (off : ℤ)) := fun i' hi' off hoff =>
          key (r + 1) i' (by rw [hB2]; exact hi') off (by rw [hoff, hpre1]; omega)
        have hsucc : (o (r + 1) + 1) * (2 * 2 ^ r) = o (r + 1) * (2 * 2 ^ r) + 2 * 2 ^ r := by ring
        have hpred : o (r + 1) * (2 * 2 ^ r) = (o (r + 1) - 1) * (2 * 2 ^ r) + 2 * 2 ^ r := by
          obtain ⟨p', hp'⟩ : ∃ p', o (r + 1) = p' + 1 := ⟨o (r + 1) - 1, by omega⟩
          rw [hp', Nat.add_sub_cancel]; ring
        rcases (by omega : o r = 0 ∨ o r = 1 ∨ o r = 2 ∨ o r = 3 ∨ o r = 4 ∨ o r = 5) with
          ha | ha | ha | ha | ha | ha <;> rw [ha] at hi kr kr1 ⊢
        · rw [show newP 0 (o (r + 1)) = o (r + 1) - 1 from rfl] at hi
          rw [show newO 0 = 2 from rfl, show newW 0 _ _ _ _ = _ from newW_pull (by omega)]
          exact kr1 _ (by omega) _ (by omega)
        · rw [show newP 1 (o (r + 1)) = o (r + 1) - 1 from rfl] at hi
          rw [show newO 1 = 3 from rfl, show newW 1 _ _ _ _ = _ from newW_pull (by omega)]
          exact kr1 _ (by omega) _ (by omega)
        · rw [show newP 2 (o (r + 1)) = o (r + 1) from rfl] at hi
          rw [show newO 2 = 2 from rfl, show newW 2 _ _ _ _ = _ from newW_keep (by omega) (by omega)]
          exact kr1 _ (by omega) _ (by omega)
        · rw [show newP 3 (o (r + 1)) = o (r + 1) from rfl] at hi
          rw [show newO 3 = 3 from rfl, show newW 3 _ _ _ _ = _ from newW_keep (by omega) (by omega)]
          exact kr1 _ (by omega) _ (by omega)
        · rw [show newP 4 (o (r + 1)) = o (r + 1) + 1 from rfl] at hi
          rw [show newO 4 = 2 from rfl, show newW 4 _ _ _ _ = _ from newW_four]
          split_ifs with hlt
          · exact kr _ (by omega) _ (by omega)
          · exact kr1 _ (by omega) _ (by omega)
        · rw [show newP 5 (o (r + 1)) = o (r + 1) + 1 from rfl] at hi
          rw [show newO 5 = 3 from rfl, show newW 5 _ _ _ _ = _ from newW_five]
          split_ifs with hlt
          · exact kr _ (by omega) _ (by omega)
          · exact kr1 _ (by omega) _ (by omega)

end Relation

/-! ## Section 7: Head Moves, Transitions, and One Simulated Step -/

section Step

variable {k : ℕ} {Q Γ : Type}

/-- All addresses belonging to tape `j` (except scratch). -/
def OwnT (j : Fin k) : PAddr k → Prop
  | .ctr j' => j' = j
  | .mv j' => j' = j
  | .cell j' _ _ _ => j' = j
  | .occ j' _ _ => j' = j
  | _ => False

/-- `pre` after a level-0 adjustment, for levels `≥ 1`. -/
theorem pre_adj (g l : Bool) (o : ℕ → ℕ) :
    ∀ q, 1 ≤ q → pre (adj g l o) q + o 0 = pre o q + adj g l o 0
  | 0, h => absurd h (by omega)
  | 1, _ => by simp only [pre, pow_zero, mul_one, zero_add]; omega
  | q + 2, _ => by
      have ih := pre_adj g l o (q + 1) (by omega)
      have hq : adj g l o (q + 1) = o (q + 1) := by unfold adj; split_ifs <;> simp
      show pre (adj g l o) (q + 1) + adj g l o (q + 1) * 2 ^ (q + 1) + o 0 =
        pre o (q + 1) + o (q + 1) * 2 ^ (q + 1) + adj g l o 0
      rw [hq]; omega

/-- Classification of a move relative to side `s`. -/
theorem dir_cases (s : Bool) (δ : Dir) :
    (toward s δ = true ∧ toward (!s) δ = false ∧ δ.toInt = sgn s) ∨
    (toward s δ = false ∧ toward (!s) δ = true ∧ δ.toInt = -sgn s) ∨
    (toward s δ = false ∧ toward (!s) δ = false ∧ δ.toInt = 0) := by
  cases s <;> cases δ <;> simp [toward, Dir.toInt, sgn]

/-- Offset bookkeeping when the head moves toward the side. -/
theorem off_lose {h δi sg : ℤ} {A B : ℕ} (hδ : δi = sg) (hAB : A = B + 1) :
    h + δi + sg * (B : ℤ) = h + sg * (A : ℤ) := by
  subst hδ hAB; push_cast; ring

/-- Offset bookkeeping when the head moves away from the side. -/
theorem off_gain {h δi sg : ℤ} {A B : ℕ} (hδ : δi = -sg) (hAB : B = A + 1) :
    h + δi + sg * (B : ℤ) = h + sg * (A : ℤ) := by
  subst hδ hAB; push_cast; ring

/-- Offset bookkeeping when the head stays. -/
theorem off_stay {h δi sg : ℤ} {A B : ℕ} (hδ : δi = 0) (hAB : B = A) :
    h + δi + sg * (B : ℤ) = h + sg * (A : ℤ) := by
  subst hδ hAB; ring

/-- **A head move preserves the side relation**, with the head shifted by the move and level `0`
gaining (head moved away) or losing (head moved toward the side) one cell. -/
theorem moveSide_rel (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (m : PAddr k → PCell Q Γ)
    (τ : ℤ → Γ) (h : ℤ) (o : ℕ → ℕ) (hc : sym (m (.ctr j)) = τ h) (hrel : SideRel m j s τ h o)
    (h0 : 2 ≤ o 0 ∧ o 0 ≤ 3) :
    SideRel (runProg (moveCopy j ++ moveComp M j) m) j s τ (h + (dir (m (.mv j))).toInt)
      (adj (toward (!s) (dir (m (.mv j)))) (toward s (dir (m (.mv j)))) o) := by
  obtain ⟨-, hL, hO, hF⟩ := moveBlock_sem M j m
  generalize dir (m (.mv j)) = δ at hL hO ⊢
  have hadj : ∀ q, q ≠ 0 → adj (toward (!s) δ) (toward s δ) o q = o q := by
    intro q hq; unfold adj; split_ifs <;> simp [Function.update_of_ne hq]
  have hpre := pre_adj (toward (!s) δ) (toward s δ) o
  have key : ∀ q i, i < o q * 2 ^ q → ∀ z : ℤ, z = h + sgn s * ((1 + pre o q + i : ℕ) : ℤ) →
      sym (m (.cell j s q i)) = τ z := by
    intro q i hi z hz; rw [hz]; exact hrel.2 q i hi
  have hp0 : ∀ o' : ℕ → ℕ, pre o' 0 = 0 := fun _ => rfl
  have hfr : ∀ q, q ≠ 0 → ∀ i, runProg (moveCopy j ++ moveComp M j) m (.cell j s q i) =
      m (.cell j s q i) := fun q hq i =>
    hF _ (fun h => h) (by simp) (fun _ _ _ => by simp [hq]) (by simp)
  have hfo : ∀ q, q ≠ 0 → runProg (moveCopy j ++ moveComp M j) m (.occ j s q) = m (.occ j s q) :=
    fun q hq => hF _ (fun h => h) (by simp) (by simp) (fun _ => by simp [hq])
  rcases dir_cases s δ with ⟨ht, hn, hi⟩ | ⟨ht, hn, hi⟩ | ⟨ht, hn, hi⟩
  · have h0' : adj (toward (!s) δ) (toward s δ) o 0 = o 0 - 1 := by simp [adj, ht, hn]
    refine ⟨fun q => ?_, fun q i hq => ?_⟩
    · by_cases hq : q = 0
      · subst hq; rw [hO s, hrel.1 0, h0', ov_mkOcc M (by simp [newO0, ht]; omega)]
        simp [newO0, ht]
      · rw [hfo q hq, hrel.1 q, hadj q hq]
    · by_cases hq0 : q = 0
      · subst hq0
        rw [h0'] at hq; simp only [pow_zero, mul_one] at hq
        rw [hL s i (by omega), sym_mkSym]; simp only [newL0, ht, ite_true]
        exact key 0 (i + 1) (by simp; omega) _ (off_lose hi (by simp only [hp0]; omega))
      · rw [hfr q hq0 i]
        rw [hadj q hq0] at hq
        have := hpre q (by omega)
        exact key q i hq _ (off_lose hi (by omega))
  · have h0' : adj (toward (!s) δ) (toward s δ) o 0 = o 0 + 1 := by simp [adj, hn]
    refine ⟨fun q => ?_, fun q i hq => ?_⟩
    · by_cases hq : q = 0
      · subst hq; rw [hO s, hrel.1 0, h0', ov_mkOcc M (by simp [newO0, ht, hn]; omega)]
        simp [newO0, ht, hn]
      · rw [hfo q hq, hrel.1 q, hadj q hq]
    · by_cases hq0 : q = 0
      · subst hq0
        rw [h0'] at hq; simp only [pow_zero, mul_one] at hq
        rw [hL s i (by omega), sym_mkSym]; simp only [newL0, ht, hn, ite_true, Bool.false_eq_true,
          ite_false]
        by_cases hi0 : i = 0
        · subst hi0; simp only [ite_true]; rw [hc]
          congr 1; rw [hi]; simp only [hp0]; push_cast; ring
        · simp only [hi0, ite_false]
          exact key 0 (i - 1) (by simp; omega) _ (off_gain hi (by simp only [hp0]; omega))
      · rw [hfr q hq0 i]
        rw [hadj q hq0] at hq
        have := hpre q (by omega)
        exact key q i hq _ (off_gain hi (by omega))
  · have h0' : adj (toward (!s) δ) (toward s δ) o 0 = o 0 := by simp [adj, ht, hn]
    refine ⟨fun q => ?_, fun q i hq => ?_⟩
    · by_cases hq : q = 0
      · subst hq; rw [hO s, hrel.1 0, h0', ov_mkOcc M (by simp [newO0, ht, hn]; omega)]
        simp [newO0, ht, hn]
      · rw [hfo q hq, hrel.1 q, hadj q hq]
    · by_cases hq0 : q = 0
      · subst hq0
        rw [h0'] at hq; simp only [pow_zero, mul_one] at hq
        rw [hL s i (by omega), sym_mkSym]; simp only [newL0, ht, hn, Bool.false_eq_true, ite_false]
        exact key 0 i (by simp; omega) _ (off_stay hi (by simp only [hp0]))
      · rw [hfr q hq0 i]
        rw [hadj q hq0] at hq
        have := hpre q (by omega)
        exact key q i hq _ (off_stay hi (by omega))

/-- **A head move updates the scanned cell** to the nearest cell on the side moved toward. -/
theorem moveCtr_rel (M : MultiTapeTM k Q Γ) (j : Fin k) (m : PAddr k → PCell Q Γ) (τ : ℤ → Γ)
    (h : ℤ) (oF oT : ℕ → ℕ) (hc : sym (m (.ctr j)) = τ h) (hF : SideRel m j false τ h oF)
    (hT : SideRel m j true τ h oT) (hF0 : 1 ≤ oF 0) (hT0 : 1 ≤ oT 0) :
    sym (runProg (moveCopy j ++ moveComp M j) m (.ctr j)) = τ (h + (dir (m (.mv j))).toInt) := by
  rw [(moveBlock_sem M j m).1, sym_mkSym]
  cases dir (m (.mv j))
  · simp only [newCtr, Dir.toInt]
    rw [hF.2 0 0 (by simp; omega)]
    congr 1
  · simp [newCtr, Dir.toInt, hc]
  · simp only [newCtr, Dir.toInt]
    rw [hT.2 0 0 (by simp; omega)]
    congr 1

/-- Writing at the head does not disturb a side relation (all stored cells are off the head). -/
theorem SideRel.update_head {m : PAddr k → PCell Q Γ} {j : Fin k} {s : Bool} {τ : ℤ → Γ} {h : ℤ}
    {o : ℕ → ℕ} (hr : SideRel m j s τ h o) (w : Γ) : SideRel m j s (Function.update τ h w) h o := by
  refine ⟨hr.1, fun r i hi => ?_⟩
  rw [hr.2 r i hi, Function.update_of_ne]
  intro he
  have : sgn s * ((1 + pre o r + i : ℕ) : ℤ) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · unfold sgn at h1; split at h1 <;> omega
  · omega

/-- Running blocks of one (tape, side) pair leaves addresses of other owners untouched. -/
theorem levels_frame (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) :
    ∀ (l : List ℕ) (m : PAddr k → PCell Q Γ) (a : PAddr k), ¬ a.Scratch → ¬ OwnJS j s a →
      runProg (l.flatMap (mBlock M j s)) m a = m a
  | [], _, _, _, _ => rfl
  | r :: l, m, a, ha, hown => by
      rw [runProg_flatMap_cons, levels_frame M j s l _ a ha hown]
      have hne : ∀ r' i, a ≠ .cell j s r' i := fun r' i e => hown (e ▸ ⟨rfl, rfl⟩)
      have hne' : ∀ r', a ≠ .occ j s r' := fun r' e => hown (e ▸ ⟨rfl, rfl⟩)
      exact (mBlock_sem M j s r m).2.2.2.2 a ha (fun i _ => hne r i) (fun i _ => hne (r + 1) i)
        (hne' r) (hne' (r + 1))

/-- Maintaining levels `0, …, q - 1` realizes `maintSeq q`, given the safety conditions. -/
theorem maintSeq_rel (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (τ : ℤ → Γ) (h : ℤ)
    (o0 : ℕ → ℕ) (ν : ℕ) (hsafe : ∀ p ≤ ν, (maintSeq p o0) p ≤ 5 ∧ 1 ≤ (maintSeq p o0) (p + 1) ∧
      (maintSeq p o0) (p + 1) ≤ 4) :
    ∀ q, q ≤ ν + 1 → ∀ m, SideRel m j s τ h o0 →
      SideRel (runProg ((List.range q).flatMap (mBlock M j s)) m) j s τ h (maintSeq q o0)
  | 0, _, _, hr => hr
  | q + 1, hq, m, hr => by
      rw [List.range_succ, List.flatMap_append, runProg_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      obtain ⟨-, h1, h4⟩ := hsafe q (by omega)
      exact mBlock_rel M j s q _ τ h _ (maintSeq_rel M j s τ h o0 ν hsafe q (by omega) m hr) h1 h4

/-- The levels maintained at step `s ≤ T` are exactly `0, …, v2 s`. -/
theorem levels_eq {T s : ℕ} (hs : 0 < s) (hsT : s ≤ T) : levels T s = List.range (v2 s + 1) := by
  have hν : v2 s ≤ Nat.log 2 T := by
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans (Nat.le_of_dvd hs ((pow_dvd_iff_le_v2 (by omega)).mpr le_rfl)) hsT
  have hp : ∀ r, (s % 2 ^ r = 0) ↔ r ≤ v2 s := fun r => by
    rw [← pow_dvd_iff_le_v2 (by omega), Nat.dvd_iff_mod_eq_zero]
  have gen : ∀ L, (List.range (L + 1)).filter (fun r => s % 2 ^ r = 0) =
      List.range (min (v2 s) L + 1) := by
    intro L
    induction L with
    | zero => simp [Nat.mod_one]
    | succ L ih =>
        rw [List.range_succ, List.filter_append, ih]
        by_cases hL : L + 1 ≤ v2 s
        · rw [show min (v2 s) (L + 1) = min (v2 s) L + 1 by omega, List.range_succ (n := min (v2 s) L + 1)]
          simp [(hp (L + 1)).mpr hL, show min (v2 s) L = L by omega]
        · rw [show min (v2 s) (L + 1) = min (v2 s) L by omega]
          simp [show ¬ s % 2 ^ (L + 1) = 0 from fun h => hL ((hp _).mp h)]
  unfold levels
  rw [gen, show min (v2 s) (Nat.log 2 T) = v2 s by omega]

/-- **Simulation relation** at time `t`: control state, scanned cells, and both sides of every
tape (with occupancy vectors satisfying the occupancy invariant). -/
def SimRel (m : PAddr k → PCell Q Γ) (c : Cfg k Q Γ) (t : ℕ) : Prop :=
  (m .st).1 = c.state ∧ ∀ j, sym (m (.ctr j)) = c.tape j (c.head j) ∧
    ∀ s, ∃ o, SideRel m j s (c.tape j) (c.head j) o ∧ OccInv o t

/-- Duplicate-freeness of the (tape, side) pairs. -/
theorem pairs_nodup (k : ℕ) : (pairs k).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => by simp, ?_⟩
  refine (List.nodup_finRange k).pairwise_of_forall_ne (fun a _ b _ hab => ?_)
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp at h <;> exact hab h

/-- Addresses owned by a pair are not scratch, state, scanned, or move registers. -/
theorem ownJS_facts {j : Fin k} {s : Bool} {a : PAddr k} (h : OwnJS j s a) :
    ¬ a.Scratch ∧ a ≠ .st ∧ (∀ j', a ≠ .ctr j') ∧ (∀ j', a ≠ .mv j') := by
  cases a <;> simp_all [OwnJS, PAddr.Scratch]

/-- Pair ownership refines tape ownership. -/
theorem ownJS_ownT {j : Fin k} {s : Bool} {a : PAddr k} (h : OwnJS j s a) : OwnT j a := by
  cases a <;> simp_all [OwnJS, OwnT]

/-- Distinct tapes own disjoint addresses. -/
theorem ownT_disj {j j' : Fin k} (hj : j ≠ j') {a : PAddr k} (h : OwnT j a) : ¬ OwnT j' a := by
  cases a <;> simp_all [OwnT]

/-- Tape-owned addresses are not scratch. -/
theorem ownT_ns {j : Fin k} {a : PAddr k} (h : OwnT j a) : ¬ a.Scratch := by
  cases a <;> simp_all [OwnT, PAddr.Scratch]

/-- Distinct pairs own disjoint addresses. -/
theorem ownJS_disj {p q : Fin k × Bool} (hpq : p ≠ q) {a : PAddr k} (h : OwnJS p.1 p.2 a) :
    ¬ OwnJS q.1 q.2 a := by
  obtain ⟨j, s⟩ := p; obtain ⟨j', s'⟩ := q
  cases a <;> simp_all [OwnJS]

/-- Not scratch and owned by nobody: `st`. -/
theorem st_free : ¬ (PAddr.st : PAddr k).Scratch ∧ (∀ j : Fin k, ¬ OwnT j .st) ∧
    ∀ p : Fin k × Bool, ¬ OwnJS p.1 p.2 (.st : PAddr k) :=
  ⟨fun h => h, fun _ h => h, fun _ h => h⟩

/-- **One simulated step.** -/
theorem pfStep_sim (M : MultiTapeTM k Q Γ) (T t : ℕ) (htT : t + 1 ≤ T) (m : PAddr k → PCell Q Γ)
    (c : Cfg k Q Γ) (hrel : SimRel m c t) :
    SimRel (runProg (pfStep M T (t + 1)) m) (M.step c) (t + 1) := by
  obtain ⟨hst, hcs⟩ := hrel
  set D := M.δ c.state (scanned c) with hD
  -- Phase A: transition
  obtain ⟨tA1, tA2, tA3, tA4⟩ := trans_sem M m
  have hscan : (fun j => sym (m (.ctr j))) = scanned c := funext fun j => (hcs j).1
  rw [hst, hscan, ← hD] at tA1 tA2 tA3
  set m1 := runProg (transCopy ++ transComp M) m with hm1
  set τ' : Fin k → ℤ → Γ := (M.step c).tape with hτ'
  have hτ'j : ∀ j, τ' j = Function.update (c.tape j) (c.head j) (D.2.1 j) := fun j => rfl
  have hown1 : ∀ j s a, OwnJS j s a → m1 a = m a := by
    intro j s a ha
    refine tA4 a ?_ ?_ ?_ ?_
    · exact (ownJS_facts ha).1
    · exact (ownJS_facts ha).2.1
    · exact (ownJS_facts ha).2.2.1
    · exact (ownJS_facts ha).2.2.2
  -- Phase B: head moves
  have hB := runBlocks_local (fun j => moveCopy j ++ moveComp M j) OwnT PAddr.Scratch
    (fun j m => sym (m (.ctr j)) = τ' j (c.head j) ∧ dir (m (.mv j)) = D.2.2 j ∧
      ∀ s, ∃ o, SideRel m j s (τ' j) (c.head j) o ∧ OccInv o t)
    (fun j m => sym (m (.ctr j)) = τ' j (c.head j + (D.2.2 j).toInt) ∧
      ∀ s, ∃ o, OccInv o t ∧ SideRel m j s (τ' j) (c.head j + (D.2.2 j).toInt)
        (adj (toward (!s) (D.2.2 j)) (toward s (D.2.2 j)) o))
    (by
      intro j m m' hm ⟨h1, h2, h3⟩
      refine ⟨by rw [hm _ (by simp [OwnT])]; exact h1, by rw [hm _ (by simp [OwnT])]; exact h2,
        fun s => ?_⟩
      obtain ⟨o, ho1, ho2⟩ := h3 s
      exact ⟨o, ho1.congr (fun a ha => hm a (ownJS_ownT ha)), ho2⟩)
    (by
      intro j m m' hm ⟨h1, h2⟩
      refine ⟨by rw [hm _ (by simp [OwnT])]; exact h1, fun s => ?_⟩
      obtain ⟨o, ho1, ho2⟩ := h2 s
      exact ⟨o, ho1, ho2.congr (fun a ha => hm a (ownJS_ownT ha))⟩)
    (by
      intro j m ⟨h1, h2, h3⟩
      obtain ⟨oF, hF, hFi⟩ := h3 false
      obtain ⟨oT, hT, hTi⟩ := h3 true
      have hF0 := (band_neg (not_mid_zero t)).mp (hFi 0)
      have hT0 := (band_neg (not_mid_zero t)).mp (hTi 0)
      refine ⟨?_, fun s => ?_⟩
      · rw [moveCtr_rel M j m _ _ oF oT h1 hF hT (by omega) (by omega), h2]
      · cases s
        · refine ⟨oF, hFi, ?_⟩
          have := moveSide_rel M j false m _ _ oF h1 hF hF0
          rwa [h2] at this
        · refine ⟨oT, hTi, ?_⟩
          have := moveSide_rel M j true m _ _ oT h1 hT hT0
          rwa [h2] at this)
    (by
      intro j m a ha hs
      refine (moveBlock_sem M j m).2.2.2 a hs ?_ ?_ ?_
      · intro e; exact ha (e ▸ by simp [OwnT])
      · intro s i _ e; exact ha (e ▸ by simp [OwnT])
      · intro s e; exact ha (e ▸ by simp [OwnT]))
    (fun j j' hjj' a ha => ownT_disj hjj' ha)
    (fun j a ha => ownT_ns ha)
    (List.finRange k) (List.nodup_finRange k) m1 (by
      intro j _
      refine ⟨by rw [tA2 j, hτ'j, Function.update_self], tA3 j, fun s => ?_⟩
      obtain ⟨o, ho1, ho2⟩ := (hcs j).2 s
      refine ⟨o, ?_, ho2⟩
      rw [hτ'j]
      exact (ho1.congr (hown1 j s)).update_head _)
  obtain ⟨hB1, hB2⟩ := hB
  set m2 := runProg ((List.finRange k).flatMap fun j => moveCopy j ++ moveComp M j) m1 with hm2
  -- Phase C: maintenance
  have hs0 : 0 < t + 1 := by omega
  have hlev := levels_eq hs0 htT
  have hC := runBlocks_local (fun p => (levels T (t + 1)).flatMap (mBlock M p.1 p.2))
    (fun p => OwnJS p.1 p.2) PAddr.Scratch
    (fun p m => ∃ o, OccInv o t ∧ SideRel m p.1 p.2 (τ' p.1) (c.head p.1 + (D.2.2 p.1).toInt)
      (adj (toward (!p.2) (D.2.2 p.1)) (toward p.2 (D.2.2 p.1)) o))
    (fun p m => ∃ o, OccInv o (t + 1) ∧
      SideRel m p.1 p.2 (τ' p.1) (c.head p.1 + (D.2.2 p.1).toInt) o)
    (fun p m m' hm ⟨o, ho1, ho2⟩ => ⟨o, ho1, ho2.congr hm⟩)
    (fun p m m' hm ⟨o, ho1, ho2⟩ => ⟨o, ho1, ho2.congr hm⟩)
    (by
      intro p m ⟨o, ho1, ho2⟩
      obtain ⟨-, -, hinv, hsafe⟩ := occInv_step ho1 (toward (!p.2) (D.2.2 p.1)) (toward p.2 (D.2.2 p.1))
      refine ⟨_, hinv, ?_⟩
      rw [hlev]
      exact maintSeq_rel M p.1 p.2 _ _ _ (v2 (t + 1)) hsafe _ le_rfl m ho2)
    (fun p m a hown hs => levels_frame M p.1 p.2 _ m a hs hown)
    (fun p q hpq a ha => ownJS_disj hpq ha)
    (fun p a ha => (ownJS_facts ha).1)
    (pairs k) (pairs_nodup k) m2 (by
      rintro ⟨j, s⟩ _
      obtain ⟨-, h2⟩ := hB1 j (List.mem_finRange j)
      obtain ⟨o, ho1, ho2⟩ := h2 s
      exact ⟨o, ho1, ho2⟩)
  obtain ⟨hC1, hC2⟩ := hC
  rw [pfStep, runProg_append, runProg_append, ← hm1]
  change SimRel (runProg (maintAll M T (t + 1)) m2) (M.step c) (t + 1)
  have hst2 : ∀ a, ¬ a.Scratch → (∀ j, ¬ OwnT j a) → m2 a = m1 a := fun a hs h =>
    hB2 a hs (fun j _ => h j)
  have hst3 : ∀ a, ¬ a.Scratch → (∀ p : Fin k × Bool, ¬ OwnJS p.1 p.2 a) →
      runProg (maintAll M T (t + 1)) m2 a = m2 a := fun a hs h => hC2 a hs (fun p _ => h p)
  refine ⟨?_, fun j => ⟨?_, fun s => ?_⟩⟩
  · rw [hst3 _ st_free.1 st_free.2.2, hst2 _ st_free.1 st_free.2.1, tA1]; rfl
  · rw [hst3 (.ctr j) (fun h => h) (fun (p : Fin k × Bool) h => h)]
    exact (hB1 j (List.mem_finRange j)).1
  · obtain ⟨o, ho1, ho2⟩ := hC1 (j, s) (by
      unfold pairs; rw [List.mem_flatMap]; exact ⟨j, List.mem_finRange j, by cases s <;> simp⟩)
    exact ⟨o, ho2, ho1⟩

end Step

/-! ## Section 8: Correctness of the Whole Program and the `O(T log T)` Length Bound -/

section Main

variable {k : ℕ} {Q Γ : Type}

/-- With all occupancies `2`, level `r` starts after `2^(r+1) - 2` cells. -/
theorem pre_two (r : ℕ) : pre (fun _ => 2) r + 2 = 2 ^ (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      show pre (fun _ => 2) r + 2 * 2 ^ r + 2 = 2 ^ (r + 1 + 1)
      have h1 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have h2 : 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by ring
      omega

/-- The initial memory is related to the initial configuration. -/
theorem pfInit_rel (M : MultiTapeTM k Q Γ) (x : Word) :
    SimRel (initMem (pfInit M x.length) x) (M.initCfg x) 0 := by
  refine ⟨rfl, fun j => ⟨?_, fun s => ⟨fun _ => 2, ⟨fun r => ov_mkOcc M (by norm_num), ?_⟩,
    occInv_init⟩⟩⟩
  · simp only [initMem, pfInit, MultiTapeTM.initCfg, MultiTapeTM.initTape]
    by_cases hc : j.val = 0 ∧ 0 < x.length
    · rw [ite_pos' hc, ite_pos' (by omega)]; rfl
    · rw [ite_neg' hc, ite_neg' (by omega)]; rfl
  · intro r i hi
    have hN : 1 + pre (fun _ => 2) r + i = 2 ^ (r + 1) - 1 + i := by have := pre_two r; omega
    rw [hN]
    cases s
    · show M.blank = MultiTapeTM.initTape M x j (0 + sgn false * ((2 ^ (r + 1) - 1 + i : ℕ) : ℤ))
      simp only [MultiTapeTM.initTape, sgn, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hh
      · exfalso; omega
      · rfl
    · show sym (initMem (pfInit M x.length) x (.cell j true r i)) =
        MultiTapeTM.initTape M x j (0 + sgn true * ((2 ^ (r + 1) - 1 + i : ℕ) : ℤ))
      rw [show ((0 : ℤ) + sgn true * ((2 ^ (r + 1) - 1 + i : ℕ) : ℤ)) =
          ((2 ^ (r + 1) - 1 + i : ℕ) : ℤ) by simp [sgn]]
      simp only [initMem, pfInit, MultiTapeTM.initTape]
      by_cases hc : j.val = 0 ∧ 2 ^ (r + 1) - 1 + i < x.length
      · rw [ite_pos' hc, ite_pos' (by omega)]
        simp only [InitVal.eval, sym_mkSym, Int.toNat_natCast]
      · rw [ite_neg' hc, ite_neg' (by omega)]; rfl

/-- The program prefix for the first `t` steps tracks the machine. -/
theorem pfProg_sim (M : MultiTapeTM k Q Γ) (T : ℕ) (x : Word) :
    ∀ t ≤ T, SimRel (runProg ((List.range t).flatMap fun t' => pfStep M T (t' + 1))
      (initMem (pfInit M x.length) x)) (M.run x t) t
  | 0, _ => pfInit_rel M x
  | t + 1, h => by
      rw [List.range_succ, List.flatMap_append, runProg_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact pfStep_sim M T t h _ _ (pfProg_sim M T x t (by omega))

/-- **Correctness of the Pippenger–Fischer simulation**: after running the oblivious program, the
state register holds the machine's state after `T` steps, on every input. -/
theorem pfProg_correct (M : MultiTapeTM k Q Γ) (T : ℕ) (x : Word) :
    (runProg (pfProg M T) (initMem (pfInit M x.length) x) .st).1 = (M.run x T).state :=
  (pfProg_sim M T x T le_rfl).1

/-- List sums over `List.range` agree with `Finset` sums. -/
theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
        Finset.sum_range_succ]
      simp

/-- Sum over a filtered list as a sum of indicator terms. -/
theorem sum_filter_map (p : ℕ → Bool) (g : ℕ → ℕ) :
    ∀ l : List ℕ, ((l.filter p).map g).sum = (l.map fun r => if p r then g r else 0).sum
  | [] => rfl
  | a :: l => by
      by_cases ha : p a <;> simp [ha, sum_filter_map p g l]

/-- Length of one maintenance block. -/
theorem mBlock_length (M : MultiTapeTM k Q Γ) (j : Fin k) (s : Bool) (r : ℕ) :
    (mBlock M j s r).length = 32 * 2 ^ r + 4 := by
  simp [mBlock, mCopy, mComp]; ring

/-- Length of the instructions of step `s`. -/
theorem pfStep_length (M : MultiTapeTM k Q Γ) (T s : ℕ) :
    (pfStep M T s).length = 31 * k + 2 +
      2 * k * ∑ r ∈ Finset.range (Nat.log 2 T + 1), if s % 2 ^ r = 0 then 32 * 2 ^ r + 4 else 0 := by
  have hlev : ((levels T s).map fun r => 32 * 2 ^ r + 4).sum =
      ∑ r ∈ Finset.range (Nat.log 2 T + 1), if s % 2 ^ r = 0 then 32 * 2 ^ r + 4 else 0 := by
    unfold levels
    rw [sum_filter_map, ← list_sum_range]
    simp
  have hm : ∀ (j : Fin k) (b : Bool),
      ((levels T s).flatMap (mBlock M j b)).length = ((levels T s).map fun r => 32 * 2 ^ r + 4).sum := by
    intro j b
    rw [List.length_flatMap]
    simp only [mBlock_length]
  simp only [pfStep, maintAll, moveAll, pairs, transCopy, transComp, moveCopy, moveComp, sideCopy,
    sideComp, List.length_append, List.length_cons, List.length_map, List.length_flatMap,
    List.length_finRange, List.length_range, List.length_nil, hm, hlev, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Counting the steps at which level `r` is maintained. -/
theorem count_levels (T r g : ℕ) :
    ∑ t ∈ Finset.range T, (if (t + 1) % 2 ^ r = 0 then g else 0) = g * (T / 2 ^ r) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [← Nat.card_multiples T (2 ^ r)]
  congr 1
  ext t
  simp [Nat.dvd_iff_mod_eq_zero]

/-- **Length bound.** The oblivious simulation of `T` steps has at most
`(103 k + 2) · T · (⌊log₂ T⌋ + 1)` instructions. -/
theorem pfProg_length_le (M : MultiTapeTM k Q Γ) (T : ℕ) :
    (pfProg M T).length ≤ (103 * k + 2) * T * (Nat.log 2 T + 1) := by
  set L := Nat.log 2 T
  have hlen : (pfProg M T).length = ∑ t ∈ Finset.range T, (pfStep M T (t + 1)).length := by
    rw [pfProg, List.length_flatMap, list_sum_range]
  have hsum : ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range (L + 1),
      (if (t + 1) % 2 ^ r = 0 then 32 * 2 ^ r + 4 else 0) ≤ 36 * T * (L + 1) := by
    rw [Finset.sum_comm]
    have : ∀ r ∈ Finset.range (L + 1), ∑ t ∈ Finset.range T,
        (if (t + 1) % 2 ^ r = 0 then 32 * 2 ^ r + 4 else 0) ≤ 36 * T := by
      intro r _
      rw [count_levels]
      have h1 : 2 ^ r * (T / 2 ^ r) ≤ T := Nat.mul_div_le T (2 ^ r)
      have h2 : T / 2 ^ r ≤ T := Nat.div_le_self T _
      nlinarith
    calc _ ≤ ∑ r ∈ Finset.range (L + 1), 36 * T := Finset.sum_le_sum this
      _ = 36 * T * (L + 1) := by simp [mul_comm]
  rw [hlen]
  simp only [pfStep_length, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum]
  have hT : T ≤ T * (L + 1) := Nat.le_mul_of_pos_right T (by omega)
  nlinarith

end Main

end PNP.PippengerFischerBlockShiftSimulation
