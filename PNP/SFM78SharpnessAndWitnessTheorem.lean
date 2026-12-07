/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SFM78TranslationalTimeHierarchyCore
import Mathlib.Data.Finset.Card

/-!
# Sharpness Contrasts, Borodin Gaps, and Executable Witnesses (`PNP.SFM78SharpnessAndWitnessTheorem`)

This module establishes the three structural sharpness boundaries of the Seiferas–Fischer–Meyer
(1978) Nondeterministic Time Hierarchy (`doi:10.1145/322047.322061`) together with five
kernel-checked (`decide`) finite witnesses:

1. **Why Direct Pointwise Negation Fails for `NTIME` (`sfm78_direct_negation_hits_co_ntime`):**
   - Proves that pointwise negation `.notP p` preserves acceptance on any input possessing both
     an accepting and a rejecting witness (`notP_accepts_both_of_mixed_witnesses`), illustrated
     concretely by `twoBitBranchProg` (both `twoBitBranchProg` and `.notP twoBitBranchProg`
     accept `[]` in `O(1)` time, contrasting sharply with deterministic `inDTIME_compl`).
   - Proves exact universal-quantifier (`co-NTIME`) characterization of `!L` for `L ∈ InNTIME t₁`
     and establishes both the deterministic exponential upper bound `(!L) ∈ DTIME(2^{O(t₁)})`
     and the exponential step lower bound `2^{mulC * t₁(|x|) + 1} < steps` on `.detComplement`.
2. **`t₁(n + 1)` vs. Same-Length `t₁(n)` Growth Boundary (`sfm78_same_bound_collapses`):**
   - Proves trivial collapse at equal bounds (`InNTIME t = InNTIME t`) and constant-factor
     failure `¬ TranslationalLittleO t (fun n => c * t n)` for positive nondecreasing `t`.
   - Exhibits the doubly-exponential sharpness pair `t₁(n) = 2^(2^n)` vs. `t₂(n) = 2^(2^n + n)`:
     standard same-length little-o `t₁(n) = o(t₂(n))` holds, yet `∀ n ≥ 1, t₂(n) < t₁(n + 1)`
     so `TranslationalLittleO t₁ t₂` fails completely.
3. **Non-Constructible `t₂` Trap & Borodin `NTIME` Gaps (`sfm78_gap_with_nonconstructible`):**
   - Proves by diagonalization over `ClockProg` that `nonConstructibleBound` satisfies
     `∀ n, n + 1 ≤ nonConstructibleBound n` yet `¬ TimeConstructible nonConstructibleBound`.
   - Proves the unconditional **Borodin Gap Theorem for `InNTIME`** (`sfm78_borodin_ntime_gap`):
     for every monotone-above-identity inflation `r : ℕ → ℕ`, there exists `t_gap` with
     `∀ n, n + 1 ≤ t_gap n` and `∀ L, InNTIME t_gap L ↔ InNTIME (r ∘ t_gap) L`.
   - Deduces `sfm78_gap_forces_nonconstructible`: any empty gap across a `TranslationalLittleO`
     pair forces `¬ TimeConstructible t₂`.
4. **Five Kernel-Checked (`decide`) Executable Witnesses (`Section 4`):**
   - Finite 5-point translational contradiction chain `c 0 = c 1 = c 2 = c 3 = c 4 ≠ c 0`.
   - 2-bit witness counterexample showing why naive existential negation fails `NTIME`.
   - Concrete `t₁(n + 1) < t₂(n)` vs. `t₁(n + 1) > t₂(n)` growth checks on `n = 1..5`.
   - Concrete sparse checkpoint band `[a₀, b₀] = [1, 25]` and `findBandClocked` verification.
   - Concrete `padWord`/`stripPad`/`unpadWord`/`univSim` round-trip verification.
-/

set_option autoImplicit false

namespace PNP.SFM78

/-! ## Section 1: Why Direct Diagonalization Fails for `NTIME` Without Translational Shift -/

/-- Standard same-length little-o growth `t₁(n) = o(t₂(n))` (without the `+ 1` shift). -/
def SameLengthLittleO (t1 t2 : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∃ N0 : ℕ, ∀ n ≥ N0, C * t1 n ≤ t2 n

/-- Concrete nondeterministic program branching on the first witness bit: rejects on `false`
and accepts on `true`. -/
def twoBitBranchProg : NTProg :=
  .branchWitness (.constB false) (.constB true)

/-- Pointwise negation failure lemma: if `p` accepts `x` on witness `w1` and outputs `false`
on witness `w2` within budget `T`, then BOTH `p` and `.notP p` accept `x` within `T + 1`. -/
theorem notP_accepts_both_of_mixed_witnesses {p : NTProg} {x w1 w2 : Word} {T : ℕ}
    (h1 : AcceptsWithIn p x w1 T)
    (hw2 : w2.length ≤ T) (h2 : evalOut p x w2 T = some false) :
    AcceptsIn p x (T + 1) ∧ AcceptsIn (.notP p) x (T + 1) := by
  refine ⟨⟨w1, acceptsWithIn_mono (by omega) h1⟩, ⟨w2, by omega, ?_⟩⟩
  unfold evalOut at h2 ⊢
  conv => lhs; unfold evalNT
  simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  cases he : evalNT p x w2 T with
  | none => simp [he] at h2
  | some r =>
    simp only [he, Option.map_some, Option.some.injEq] at h2
    simp [h2]

/-- Concrete witness of pointwise negation failure: `twoBitBranchProg` decides the universal
language `fun _ => true` in linear `NTIME`, yet `.notP twoBitBranchProg` ALSO accepts every
word `x` (instead of deciding `fun _ => false`). -/
theorem twoBitBranchProg_notP_fails_complement (x : Word) :
    AcceptsIn twoBitBranchProg x 2 ∧ AcceptsIn (.notP twoBitBranchProg) x 3 := by
  have h1 : AcceptsWithIn twoBitBranchProg x [true] 2 := by
    refine ⟨by simp, ?_⟩
    unfold evalOut twoBitBranchProg
    simp [evalNT]
  have h2 : evalOut twoBitBranchProg x [false] 2 = some false := by
    unfold evalOut twoBitBranchProg
    simp [evalNT]
  have hboth := notP_accepts_both_of_mixed_witnesses h1 (by simp) h2
  exact ⟨⟨[true], h1⟩, hboth.2⟩

/-- Exact universal-witness (`co-NTIME`) characterization of complementing `L ∈ InNTIME t₁`:
`(!L) x = true` iff EVERY witness `w` of length `≤ c * t₁(|x|)` fails to make `p` accept `x`
within `c * t₁(|x|)` steps. -/
theorem inNTIME_compl_universal_char {t1 : ℕ → ℕ} {L : Language} (hL : InNTIME t1 L) :
    InCoNTIME t1 (fun x => !L x) ∧
    ∃ (p : NTProg) (c : ℕ), 0 < c ∧
      ∀ x : Word, (!L x) = true ↔
        ∀ w : Word, w.length ≤ c * t1 x.length →
          evalOut p x w (c * t1 x.length) ≠ some true := by
  refine ⟨?_, ?_⟩
  · unfold InCoNTIME
    have heq : (fun x => !(!L x)) = L := by funext x; simp
    rwa [heq]
  · rcases hL with ⟨p, c, hc, hsound, hcomp⟩
    refine ⟨p, c, hc, fun x => ?_⟩
    have hiff := inNTIME_acceptsIn_iff hsound hcomp (x := x) (T := c * t1 x.length) (Nat.le_refl _)
    simp only [Bool.not_eq_true']
    constructor
    · intro hfalse w hw hout
      have hacc : AcceptsIn p x (c * t1 x.length) := ⟨w, hw, hout⟩
      have htrue := hiff.mp hacc
      rw [hfalse] at htrue
      cases htrue
    · intro hall
      cases hLx : L x with
      | false => rfl
      | true =>
        obtain ⟨w, hw, hout⟩ := hiff.mpr hLx
        exact absurd hout (hall w hw)

/-- Exponential step lower bound on deterministic complementation `.detComplement cp mulC p`:
every halting run expends strictly more than `2 ^ (mulC * clockVal cp |x| + 1)` honest steps. -/
theorem detComplement_step_lower_bound (cp : ClockProg) (mulC : ℕ) (p : NTProg)
    (x w : Word) (fuel : ℕ) {b : Bool} {s : ℕ}
    (h : evalNT (.detComplement cp mulC p) x w fuel = some (b, s)) :
    2 ^ (mulC * clockVal cp x.length + 1) * (mulC * clockVal cp x.length + 1) < s := by
  by_cases hfuel : fuel = 0
  · subst hfuel; unfold evalNT at h; simp at h
  · unfold evalNT at h
    simp only [hfuel, ↓reduceDIte] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hpos := clockCost_pos cp x.length
      omega
    · cases h

/-- **Sharpness Theorem 1 (`sfm78_direct_negation_hits_co_ntime`):**
Demonstrates why direct diagonalization fails for `NTIME` without SFM78's translational shift:
1. Deterministic `DTIME(t)` complements cleanly via `.notP` with constant-factor overhead;
2. Nondeterministic `.notP` fails on ambiguous witnesses (`twoBitBranchProg` and `.notP` both
   accept every word `x`);
3. True complementation of `L ∈ InNTIME t₁` produces a universal (`co-NTIME`) condition whose
   deterministic simulation via `.detComplement` lands in `DTIME(2^{O(t₁)})` with an explicit
   exponential step lower bound `> 2^{mulC * t₁(|x|) + 1} * (mulC * t₁(|x|) + 1)`. -/
theorem sfm78_direct_negation_hits_co_ntime {t1 : ℕ → ℕ} (ht1 : TimeConstructible t1)
    {L : Language} (hL : InNTIME t1 L) :
    (∀ A : Language, InDTIME t1 A → InDTIME t1 (fun x => !A x)) ∧
    (∀ x : Word, AcceptsIn twoBitBranchProg x 2 ∧ AcceptsIn (.notP twoBitBranchProg) x 3) ∧
    (∃ (p : NTProg) (c : ℕ), 0 < c ∧
      ∀ x : Word, (!L x) = true ↔
        ∀ w : Word, w.length ≤ c * t1 x.length →
          evalOut p x w (c * t1 x.length) ≠ some true) ∧
    (∃ c : ℕ, 1 ≤ c ∧ InDTIME (fun n => 2 ^ (c * t1 n)) (fun x => !L x)) ∧
    (∀ (cp : ClockProg) (mulC : ℕ) (p : NTProg) (x w : Word) (fuel : ℕ) (b : Bool) (s : ℕ),
      evalNT (.detComplement cp mulC p) x w fuel = some (b, s) →
        2 ^ (mulC * clockVal cp x.length + 1) * (mulC * clockVal cp x.length + 1) < s) := by
  have ht1_pos : ∀ n, 1 ≤ t1 n := by
    rcases ht1 with ⟨_, _, _, hlb, _, _⟩
    intro n; have := hlb n; omega
  exact ⟨fun _ hA => inDTIME_compl ht1_pos hA,
    twoBitBranchProg_notP_fails_complement,
    (inNTIME_compl_universal_char hL).2,
    inNTIME_compl_in_dtime_exp ht1 hL,
    fun cp mulC p x w fuel b s h => detComplement_step_lower_bound cp mulC p x w fuel h⟩

/-! ## Section 2: `t₁(n + 1)` vs. Same-Length `t₁(n)` Growth Boundary -/

/-- Trivial collapse at equal bounds: `NTIME(t)` cannot strictly separate from itself. -/
theorem ntime_same_bound_no_separation (t : ℕ → ℕ) :
    (∀ L : Language, InNTIME t L ↔ InNTIME t L) ∧
    ¬ (∃ L : Language, InNTIME t L ∧ ¬ InNTIME t L) :=
  ⟨fun _ => Iff.rfl, fun ⟨_, h1, h2⟩ => h2 h1⟩

/-- Constant-factor inflation never satisfies `TranslationalLittleO` for positive nondecreasing `t`. -/
theorem not_translationalLittleO_const_mul {t : ℕ → ℕ}
    (hpos : ∀ n, 1 ≤ t n) (hmono : IsMonotoneBound t) (c : ℕ) :
    ¬ TranslationalLittleO t (fun n => c * t n) := by
  intro ho
  obtain ⟨N0, hN0⟩ := ho (c + 1)
  have h1 := hN0 N0 (Nat.le_refl N0)
  dsimp only at h1
  have h2 : t N0 ≤ t (N0 + 1) := hmono N0 (N0 + 1) (by omega)
  have h3 : (c + 1) * t N0 ≤ (c + 1) * t (N0 + 1) := Nat.mul_le_mul_left (c + 1) h2
  have h4 : (c + 1) * t N0 = c * t N0 + t N0 := by rw [Nat.add_mul, Nat.one_mul]
  have h5 := hpos N0
  omega

/-- Doubly-exponential sharpness pair: `t₁(n) = 2^(2^n)` and `t₂(n) = 2^(2^n + n)` satisfy
same-length little-o `t₁(n) = o(t₂(n))`, yet `t₂(n) < t₁(n + 1)` for EVERY `n ≥ 1`, so
`TranslationalLittleO t₁ t₂` fails completely. -/
theorem doubleExp_sameLengthLittleO_but_not_translational :
    SameLengthLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 ^ (2 ^ n + n) < 2 ^ (2 ^ (n + 1))) ∧
    ¬ TranslationalLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n)) := by
  have hsame : SameLengthLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n)) := by
    intro C
    refine ⟨C, fun n hn => ?_⟩
    dsimp only
    have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
    calc
      C * 2 ^ (2 ^ n) ≤ 2 ^ C * 2 ^ (2 ^ n) := Nat.mul_le_mul_right _ hC
      _ = 2 ^ (C + 2 ^ n) := (Nat.pow_add 2 C (2 ^ n)).symm
      _ ≤ 2 ^ (2 ^ n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hstrict : ∀ n : ℕ, 1 ≤ n → 2 ^ (2 ^ n + n) < 2 ^ (2 ^ (n + 1)) := by
    intro n hn
    apply Nat.pow_lt_pow_right (by omega)
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    omega
  refine ⟨hsame, hstrict, ?_⟩
  intro htr
  obtain ⟨N0, hN0⟩ := htr 1
  have h1 := hN0 (max N0 1) (Nat.le_max_left N0 1)
  dsimp only at h1
  rw [Nat.one_mul] at h1
  have h2 := hstrict (max N0 1) (Nat.le_max_right N0 1)
  omega

/-- **Sharpness Theorem 2 (`sfm78_same_bound_collapses`):**
Packages the exact boundary sharpness of `t₁(n + 1) = o(t₂(n))`:
1. Equal bounds `InNTIME t = InNTIME t` collapse trivially;
2. No constant multiple `c * t(n)` satisfies `TranslationalLittleO t (c * t)`;
3. Same-length `t₁(n) = o(t₂(n))` does NOT suffice for the translational step: for
   `t₁(n) = 2^(2^n)` and `t₂(n) = 2^(2^n + n)`, `SameLengthLittleO t₁ t₂` holds yet
   `t₂(n) < t₁(n + 1)` at every `n ≥ 1`, refuting `TranslationalLittleO t₁ t₂`. -/
theorem sfm78_same_bound_collapses :
    (∀ t : ℕ → ℕ, ¬ ∃ L : Language, InNTIME t L ∧ ¬ InNTIME t L) ∧
    (∀ (t : ℕ → ℕ) (c : ℕ), (∀ n, 1 ≤ t n) → IsMonotoneBound t →
      ¬ TranslationalLittleO t (fun n => c * t n)) ∧
    (SameLengthLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n)) ∧
      (∀ n : ℕ, 1 ≤ n → 2 ^ (2 ^ n + n) < 2 ^ (2 ^ (n + 1))) ∧
      ¬ TranslationalLittleO (fun n => 2 ^ (2 ^ n)) (fun n => 2 ^ (2 ^ n + n))) :=
  ⟨fun t => (ntime_same_bound_no_separation t).2,
   fun _ c hp hm => not_translationalLittleO_const_mul hp hm c,
   doubleExp_sameLengthLittleO_but_not_translational⟩

/-! ## Section 3: Non-Constructible `t₂` Trap and Borodin `NTIME` Gap Theorem -/

/-- Explicit diagonal bound outgrowing every concrete `ClockProg` at its own Gödel index. -/
def nonConstructibleBound (n : ℕ) : ℕ :=
  clockVal (decodeClockProg n) n + n + 2

/-- `nonConstructibleBound` satisfies the linear lower bound `n + 1 ≤ nonConstructibleBound n`
yet is provably NOT `TimeConstructible`. -/
theorem nonConstructibleBound_not_timeConstructible :
    (∀ n, n + 1 ≤ nonConstructibleBound n) ∧ ¬ TimeConstructible nonConstructibleBound := by
  refine ⟨fun n => by unfold nonConstructibleBound; omega, ?_⟩
  rintro ⟨cp, _, _, _, hval, _⟩
  let e := encodeClockProg cp
  have h1 := hval e
  unfold nonConstructibleBound at h1
  rw [decodeClockProg_encodeClockProg] at h1
  omega

/-- Contrapositive of Flagship Theorem 1: if `InNTIME t₁ = InNTIME t₂` across a
`TranslationalLittleO t₁ t₂` pair, then `t₂` cannot be `TimeConstructible`. -/
theorem sfm78_gap_forces_nonconstructible {t1 t2 : ℕ → ℕ}
    (ho : TranslationalLittleO t1 t2)
    (hgap : ∀ L : Language, InNTIME t1 L ↔ InNTIME t2 L) :
    ¬ TimeConstructible t2 := by
  intro htc
  obtain ⟨L, hL2, hL1⟩ := sfm78_nondet_time_hierarchy htc ho
  exact hL1 ((hgap L).mpr hL2)

/-- Iterated gap ladder `gapTower r n j` separating consecutive scaled windows
`(c * gapTower r n j, c * r (gapTower r n j)]` for every `1 ≤ c ≤ n`. -/
def gapTower (r : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | j + 1 => (n + 1) * r (gapTower r n j) + 1

/-- Lower bound `n + 1 ≤ gapTower r n j` for every `j`. -/
theorem succ_le_gapTower (r : ℕ → ℕ) (hr : ∀ m, m ≤ r m) (n j : ℕ) :
    n + 1 ≤ gapTower r n j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [gapTower]
    have h1 : 1 ≤ r (gapTower r n k) := by have := hr (gapTower r n k); omega
    have h2 : n + 1 ≤ (n + 1) * r (gapTower r n k) := Nat.le_mul_of_pos_right _ h1
    omega

/-- Monotonicity of `gapTower r n` in `j`. -/
theorem gapTower_mono (r : ℕ → ℕ) (hr : ∀ m, m ≤ r m) (n : ℕ) {j1 j2 : ℕ} (h : j1 ≤ j2) :
    gapTower r n j1 ≤ gapTower r n j2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep : gapTower r n (j1 + k) ≤ gapTower r n (j1 + k + 1) := by
      simp only [gapTower]
      have h1 : gapTower r n (j1 + k) ≤ r (gapTower r n (j1 + k)) := hr _
      have h2 : r (gapTower r n (j1 + k)) ≤ (n + 1) * r (gapTower r n (j1 + k)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    simpa [Nat.add_assoc] using Nat.le_trans hprev hstep

/-- Disjointness of scaled gap windows: if `j1 < j2` and `1 ≤ c ≤ n`, then
`c * r (gapTower r n j1) < c * gapTower r n j2`. -/
theorem gapTower_window_disjoint (r : ℕ → ℕ) (hr : ∀ m, m ≤ r m) (n c : ℕ)
    (hc1 : 1 ≤ c) (hcn : c ≤ n) {j1 j2 : ℕ} (hlt : j1 < j2) :
    c * r (gapTower r n j1) < c * gapTower r n j2 := by
  have h1 : c * r (gapTower r n j1) < gapTower r n (j1 + 1) := by
    simp only [gapTower]
    have hm : c * r (gapTower r n j1) ≤ (n + 1) * r (gapTower r n j1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : gapTower r n (j1 + 1) ≤ gapTower r n j2 := gapTower_mono r hr n hlt
  have h3 : gapTower r n j2 ≤ c * gapTower r n j2 := Nat.le_mul_of_pos_left _ hc1
  omega

/-- Classical collision-window predicate: triple `(e, c, x)` collides with gap level `j` iff
`decodeProg e` accepts `x` in time `c * r (gapTower r n j)` but NOT in time `c * gapTower r n j`. -/
def GapCollides (r : ℕ → ℕ) (n e c : ℕ) (x : Word) (j : ℕ) : Prop :=
  ¬ AcceptsIn (decodeProg e) x (c * gapTower r n j) ∧
  AcceptsIn (decodeProg e) x (c * r (gapTower r n j))

/-- Uniqueness of colliding level: each triple `(e, c, x)` with `1 ≤ c ≤ n` collides with at
most one gap level `j`. -/
theorem gapCollides_unique (r : ℕ → ℕ) (hr : ∀ m, m ≤ r m) (n e c : ℕ)
    (hc1 : 1 ≤ c) (hcn : c ≤ n) (x : Word) {j1 j2 : ℕ}
    (h1 : GapCollides r n e c x j1) (h2 : GapCollides r n e c x j2) :
    j1 = j2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdisj := gapTower_window_disjoint r hr n c hc1 hcn hlt
    exact h2.1 (acceptsIn_mono (Nat.le_of_lt hdisj) h1.2)
  · have hdisj := gapTower_window_disjoint r hr n c hc1 hcn hgt
    exact h1.1 (acceptsIn_mono (Nat.le_of_lt hdisj) h2.2)

/-- Finite pigeonhole avoidance: given a finite list of predicates each satisfied by at most one
index `j`, there exists an index `j ≤ xs.length` satisfying none of them. -/
theorem exists_avoiding_unique_preds {α : Type} (P : α → ℕ → Prop)
    (huniq : ∀ a j1 j2, P a j1 → P a j2 → j1 = j2) (xs : List α) :
    ∃ j ≤ xs.length, ∀ a ∈ xs, ¬ P a j := by
  classical
  let bad : List ℕ := xs.filterMap fun a =>
    if h : ∃ j, P a j then some (Classical.choose h) else none
  have hlen : bad.length ≤ xs.length := List.length_filterMap_le _ _
  have hcard : bad.toFinset.card < (Finset.range (xs.length + 1)).card := by
    rw [Finset.card_range]
    have h1 := List.toFinset_card_le bad
    omega
  obtain ⟨j, hj_range, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨j, by rw [Finset.mem_range] at hj_range; omega, fun a ha hPa => ?_⟩
  apply hj_not
  rw [List.mem_toFinset]
  apply List.mem_filterMap.mpr
  refine ⟨a, ha, ?_⟩
  have hex : ∃ j', P a j' := ⟨j, hPa⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact (huniq a j (Classical.choose hex) hPa (Classical.choose_spec hex)).symm

/-- Finite list of all triples `(e, c, x)` with `e ≤ n`, `1 ≤ c ≤ n`, and `|x| = n`. -/
def gapTriples (n : ℕ) : List (ℕ × ℕ × Word) :=
  (List.range (n + 1)).flatMap fun e =>
    (List.range n).flatMap fun c0 =>
      (wordsOfLen n).map fun x => (e, c0 + 1, x)

/-- Membership characterization for `gapTriples n`. -/
theorem mem_gapTriples_iff (n e c : ℕ) (x : Word) :
    (e, c, x) ∈ gapTriples n ↔ e ≤ n ∧ 1 ≤ c ∧ c ≤ n ∧ x.length = n := by
  simp only [gapTriples, List.mem_flatMap, List.mem_map, List.mem_range, mem_wordsOfLen_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e', he', c0, hc0, x', hx', rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, hx'⟩
  · rintro ⟨he, hc1, hcn, hx⟩
    exact ⟨e, by omega, c - 1, by omega, x, hx, rfl, by omega, rfl⟩

/-- Existence of a collision-free gap level at every length `n`. -/
theorem exists_gap_level (r : ℕ → ℕ) (hr : ∀ m, m ≤ r m) (n : ℕ) :
    ∃ j : ℕ, ∀ e c : ℕ, e ≤ n → 1 ≤ c → c ≤ n →
      ∀ x : Word, x.length = n → ¬ GapCollides r n e c x j := by
  have huniq : ∀ t : ℕ × ℕ × Word, t ∈ gapTriples n →
      ∀ j1 j2, GapCollides r n t.1 t.2.1 t.2.2 j1 → GapCollides r n t.1 t.2.1 t.2.2 j2 → j1 = j2 := by
    rintro ⟨e, c, x⟩ ht j1 j2 h1 h2
    have hmem := (mem_gapTriples_iff n e c x).mp ht
    exact gapCollides_unique r hr n e c hmem.2.1 hmem.2.2.1 x h1 h2
  -- Restrict uniqueness to triples in `gapTriples n` via an inline guarded predicate.
  let Q : (ℕ × ℕ × Word) → ℕ → Prop := fun t j =>
    t ∈ gapTriples n ∧ GapCollides r n t.1 t.2.1 t.2.2 j
  have hQuniq : ∀ t j1 j2, Q t j1 → Q t j2 → j1 = j2 :=
    fun t j1 j2 h1 h2 => huniq t h1.1 j1 j2 h1.2 h2.2
  obtain ⟨j, _, hj⟩ := exists_avoiding_unique_preds Q hQuniq (gapTriples n)
  refine ⟨j, fun e c he hc1 hcn x hx hcol => ?_⟩
  have hmem : (e, c, x) ∈ gapTriples n := (mem_gapTriples_iff n e c x).mpr ⟨he, hc1, hcn, hx⟩
  exact hj (e, c, x) hmem ⟨hmem, hcol⟩

/-- **Borodin (1972) Gap Theorem for `InNTIME` (`sfm78_borodin_ntime_gap`):**
For EVERY growth-inflation function `r : ℕ → ℕ` with `∀ m, m ≤ r m`, there exists a
(non-constructible) bounding function `t_gap : ℕ → ℕ` satisfying `∀ n, n + 1 ≤ t_gap n` such that
`InNTIME t_gap` and `InNTIME (r ∘ t_gap)` are identical complexity classes! -/
theorem sfm78_borodin_ntime_gap (r : ℕ → ℕ) (hr : ∀ m, m ≤ r m) :
    ∃ t_gap : ℕ → ℕ,
      (∀ n, n + 1 ≤ t_gap n) ∧
      (∀ L : Language, InNTIME t_gap L ↔ InNTIME (fun n => r (t_gap n)) L) := by
  classical
  let level : ℕ → ℕ := fun n => Classical.choose (exists_gap_level r hr n)
  let t_gap : ℕ → ℕ := fun n => gapTower r n (level n)
  have hlevel : ∀ n e c, e ≤ n → 1 ≤ c → c ≤ n → ∀ x : Word, x.length = n →
      ¬ GapCollides r n e c x (level n) :=
    fun n => Classical.choose_spec (exists_gap_level r hr n)
  have hlb : ∀ n, n + 1 ≤ t_gap n := fun n => succ_le_gapTower r hr n (level n)
  refine ⟨t_gap, hlb, fun L => ⟨?_, ?_⟩⟩
  · exact inNTIME_mono 1 (by omega) (fun n => by rw [Nat.one_mul]; exact hr (t_gap n))
  · rintro ⟨p, c, hc, hsound, hcomp⟩
    let N0 := max (encodeProg p) c
    refine ⟨.patchFinite N0 (finitePatchTable L N0) p, c + 1, by omega, ?_, ?_⟩
    · -- Soundness of `.patchFinite`: `< N0` reads `finitePatchTable`, `≥ N0` delegates to `p`.
      intro x ⟨T, w, _, hout⟩
      unfold evalOut at hout
      cases T with
      | zero => unfold evalNT at hout; simp at hout
      | succ T' =>
        unfold evalNT at hout
        simp only [Nat.succ_ne_zero, ↓reduceDIte] at hout
        by_cases hlt : x.length < N0
        · simp only [hlt, ↓reduceIte] at hout
          split at hout
          · simp only [Option.map_some, Option.some.injEq] at hout
            rwa [lookupTable_finitePatchTable L N0 hlt] at hout
          · simp at hout
        · simp only [hlt, ↓reduceIte] at hout
          cases hp : evalNT p x w T' with
          | none => simp [hp] at hout
          | some res =>
            rcases res with ⟨b, s⟩
            simp [hp] at hout
            have hacc : Accepts p x := by
              refine ⟨max w.length T', w, Nat.le_max_left _ _, ?_⟩
              unfold evalOut
              rw [evalNT_mono p x w (Nat.le_max_right _ _) hp]
              simp [hout]
            exact hsound x hacc
    · -- Completeness within `(c + 1) * t_gap |x|`: uses gap-avoidance for `|x| ≥ N0`.
      intro x hx
      have hne : (c + 1) * t_gap x.length ≠ 0 :=
        Nat.mul_ne_zero (by omega) (by have := hlb x.length; omega)
      by_cases hlt : x.length < N0
      · refine ⟨[], Nat.zero_le _, ?_⟩
        unfold evalOut
        conv => lhs; unfold evalNT
        simp only [hne, ↓reduceDIte, hlt, ↓reduceIte]
        have hlen : x.length + 1 ≤ (c + 1) * t_gap x.length := by
          have h1 := hlb x.length
          have h2 : t_gap x.length ≤ (c + 1) * t_gap x.length := Nat.le_mul_of_pos_left _ (by omega)
          omega
        simp only [hlen, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [lookupTable_finitePatchTable L N0 hlt, hx]
      · have hge : N0 ≤ x.length := by omega
        have he_le : encodeProg p ≤ x.length := Nat.le_trans (Nat.le_max_left _ _) hge
        have hc_le : c ≤ x.length := Nat.le_trans (Nat.le_max_right _ _) hge
        have hacc_big : AcceptsIn (decodeProg (encodeProg p)) x (c * r (t_gap x.length)) := by
          rw [decodeProg_encodeProg]
          exact hcomp x hx
        have hno_col := hlevel x.length (encodeProg p) c he_le hc hc_le x rfl
        have hacc_small : AcceptsIn p x (c * t_gap x.length) := by
          by_contra hnot
          have hnot' : ¬ AcceptsIn (decodeProg (encodeProg p)) x (c * gapTower r x.length (level x.length)) := by
            simpa [decodeProg_encodeProg, t_gap] using hnot
          exact hno_col ⟨hnot', hacc_big⟩
        obtain ⟨w, hw_len, hw_out⟩ := hacc_small
        have hsub : c * t_gap x.length ≤ (c + 1) * t_gap x.length - 1 := by
          have : (c + 1) * t_gap x.length = c * t_gap x.length + t_gap x.length := by
            rw [Nat.add_mul, Nat.one_mul]
          have := hlb x.length; omega
        have hw_out' := evalOut_mono hsub hw_out
        refine ⟨w, by omega, ?_⟩
        unfold evalOut at hw_out' ⊢
        conv => lhs; unfold evalNT
        simp only [hne, ↓reduceDIte, hlt, ↓reduceIte]
        cases hp : evalNT p x w ((c + 1) * t_gap x.length - 1) with
        | none => simp [hp] at hw_out'
        | some res => simp [hp] at hw_out' ⊢; exact hw_out'

/-- **Sharpness Theorem 3 (`sfm78_gap_with_nonconstructible`):**
Unites all three aspects of the constructibility hypothesis on `t₂`:
1. Diagonalization over `ClockProg` produces an explicit linear-bounded function
   `nonConstructibleBound` that is NOT `TimeConstructible`;
2. Borodin's Gap Theorem for `InNTIME` produces arbitrarily huge empty complexity gaps
   `InNTIME t_gap = InNTIME (r ∘ t_gap)` (in particular for `r m = 2 ^ m`);
3. Any empty gap across a `TranslationalLittleO t₁ t₂` pair forces `¬ TimeConstructible t₂`,
   confirming why clock-constructibility of `t₂` is strictly indispensable in SFM78. -/
theorem sfm78_gap_with_nonconstructible :
    ((∀ n, n + 1 ≤ nonConstructibleBound n) ∧ ¬ TimeConstructible nonConstructibleBound) ∧
    (∀ r : ℕ → ℕ, (∀ m, m ≤ r m) →
      ∃ t_gap : ℕ → ℕ, (∀ n, n + 1 ≤ t_gap n) ∧
        (∀ L : Language, InNTIME t_gap L ↔ InNTIME (fun n => r (t_gap n)) L)) ∧
    (∃ t_gap : ℕ → ℕ, (∀ n, n + 1 ≤ t_gap n) ∧
      (∀ L : Language, InNTIME t_gap L ↔ InNTIME (fun n => 2 ^ t_gap n) L)) ∧
    (∀ t1 t2 : ℕ → ℕ, TranslationalLittleO t1 t2 →
      (∀ L : Language, InNTIME t1 L ↔ InNTIME t2 L) → ¬ TimeConstructible t2) :=
  ⟨nonConstructibleBound_not_timeConstructible,
   sfm78_borodin_ntime_gap,
   sfm78_borodin_ntime_gap (fun m => 2 ^ m) (fun _ => Nat.le_of_lt Nat.lt_two_pow_self),
   fun _ _ ho hgap => sfm78_gap_forces_nonconstructible ho hgap⟩

/-! ## Section 4: Five Kernel-Checked (`decide`) Executable Witnesses -/

/-- **Executable Witness 1 (`decide`):** Over `m = 4` band transitions (`c0, c1, c2, c3, c4`),
no Boolean assignment can simultaneously satisfy `c0 = c1 = c2 = c3 = c4` and the endpoint
complementation `c4 = !c0`. -/
theorem sfm78_witness_band_contradiction_chain :
    ∀ c0 c1 c2 c3 c4 : Bool,
      ¬ (c0 = c1 ∧ c1 = c2 ∧ c2 = c3 ∧ c3 = c4 ∧ c4 = !c0) := by
  decide

/-- **Executable Witness 2 (`decide`):** Direct existential vs. universal path negation
counterexample over 2-bit witnesses (`wordsOfLen 2` and `Fin 4`): flipping each witness bit
predicate pointwise (`!f w`) leaves BOTH `∃ w, f w` AND `∃ w, !f w` simultaneously true,
whereas true `co-NTIME` complementation requires `∀ w, !f w`. -/
theorem sfm78_witness_existential_negation_counterexample :
    let f : Fin 4 → Bool := fun i => i.val == 0
    (∃ w : Fin 4, f w = true) ∧
    (∃ w : Fin 4, (!f w) = true) ∧
    ¬ (∀ w : Fin 4, f w = false) ∧
    (wordsOfLen 2).any (fun w => w.headD false) = true ∧
    (wordsOfLen 2).any (fun w => !(w.headD false)) = true ∧
    (wordsOfLen 2).length = 4 := by
  decide

/-- Companion witness confirming `twoBitBranchProg` and `.notP twoBitBranchProg` both accept
`[]` within 3 steps. -/
theorem sfm78_witness_twoBitBranchProg_eval :
    evalOut twoBitBranchProg [] [true] 3 = some true ∧
    evalOut (.notP twoBitBranchProg) [] [false] 3 = some true := by
  constructor
  · unfold evalOut twoBitBranchProg; simp [evalNT]
  · unfold evalOut twoBitBranchProg; simp [evalNT]

/-- **Executable Witness 3 (`decide`):** Concrete `t₁(n + 1) < t₂(n)` growth check on `n = 1..5`
for `(n + 2)^2` vs. `(n + 2)^3`, contrasted with the doubly-exponential failure
`2^(2^(n + 1)) > 2^(2^n + n)` on `n = 1..3` despite same-length `2^(2^n) < 2^(2^n + n)`. -/
theorem sfm78_witness_translational_growth_boundary :
    (∀ n : Fin 5,
      let m := n.val + 1
      (m + 1 + 2) ^ 2 < (m + 2) ^ 3) ∧
    (∀ n : Fin 3,
      let m := n.val + 1
      2 ^ (2 ^ m) < 2 ^ (2 ^ m + m) ∧ 2 ^ (2 ^ m + m) < 2 ^ (2 ^ (m + 1))) := by
  decide

/-- **Executable Witness 4 (`decide`):** Concrete sparse exponential checkpoint interval
verification for the linear clock `cp := .add .inputLen (.const 1)` (`t₂(n) = n + 1`):
verifies `clockVal cp 0 = 1`, `evalClockFuel cp 0 4 = some 1`, exact brute-force budget
`B = 2^(1 + 1) * ((0 + 1) * (1 + 1) + 1 + 2) = 20 < 25 = b₀`, and `pow2Exceeds` boundary
checks across `[a₀, b₀] = [1, 25]`. -/
theorem sfm78_witness_sparse_checkpoint_band :
    let cp := ClockProg.add .inputLen (.const 1)
    let a0 := 1
    let v0 := clockVal cp (a0 - 1)
    let S0 := v0 / 1
    let B0 := 2 ^ (S0 + 1) * (1 * (S0 + 1) + a0 + 2)
    let b0 := 2 * a0 + 2 + v0 + B0
    v0 = 1 ∧
    evalClockFuel cp (a0 - 1) 4 = some 1 ∧
    B0 = 20 ∧
    b0 = 25 ∧
    a0 < b0 ∧
    B0 < b0 ∧
    pow2Exceeds (S0 + 1) 3 = true ∧
    pow2Exceeds (S0 + 1) 4 = false ∧
    pow2Exceeds (S0 + 1) b0 = false := by
  decide

/-- Companion witness confirming `bandStart`, `bandBudget`, `bandEnd`, and `findBandClocked`
evaluate to `[1, 25]` and `isEnd = true` at `n = 25` on the linear clock. -/
theorem sfm78_witness_band_lookup_eval :
    let cp := ClockProg.add .inputLen (.const 1)
    bandStart cp 0 = 1 ∧
    bandBudget cp 0 = 20 ∧
    bandEnd cp 0 = 25 ∧
    bandStart cp 1 = 26 ∧
    (findBandClocked cp 4 10).bandIdx = 0 ∧
    (findBandClocked cp 4 10).isEnd = false ∧
    (findBandClocked cp 4 25).bandIdx = 0 ∧
    (findBandClocked cp 4 25).bandStart = 1 ∧
    (findBandClocked cp 4 25).isEnd = true := by
  have hunmix0 : unmixFst 0 = 0 := by unfold unmixFst; simp
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bandBudget, bandBudgetFrom, bandStart, hunmix0, clockVal]
  · simp [bandEnd, bandEndFrom, bandBudgetFrom, bandStart, hunmix0, clockVal]
  · simp [bandStart, bandEndFrom, bandBudgetFrom, hunmix0, clockVal]
  · simp [findBandClocked, findBandClockedAux, hunmix0, evalClockFuel, clockVal, clockCost,
      pow2Exceeds, pow2ExceedsAux]
  · simp [findBandClocked, findBandClockedAux, hunmix0, evalClockFuel, clockVal, clockCost,
      pow2Exceeds, pow2ExceedsAux]
  · simp [findBandClocked, findBandClockedAux, hunmix0, evalClockFuel, clockVal, clockCost,
      pow2Exceeds, pow2ExceedsAux]
  · simp [findBandClocked, findBandClockedAux, hunmix0, evalClockFuel, clockVal, clockCost,
      pow2Exceeds, pow2ExceedsAux]
  · simp [findBandClocked, findBandClockedAux, hunmix0, evalClockFuel, clockVal, clockCost,
      pow2Exceeds, pow2ExceedsAux]

/-- **Executable Witness 5 (`decide`):** Concrete padding, unpadding, length-shift, and
finite-state `runDFA` execution round-trip checks. -/
theorem sfm78_witness_pad_and_dfa :
    let x : Word := [true, false, true]
    let p : Word := padWord 7 x
    p.length = 7 ∧
    stripPad p = some x ∧
    unpadWord (fun n => n + 4) p = some x ∧
    shiftDownWord (shiftUpWord x) = some x ∧
    runDFA [0, 1] [1, 0] 0 [true, false, true] = 0 ∧
    runDFA [0, 1] [1, 0] 0 [true, true, true] = 1 := by
  decide

end PNP.SFM78
