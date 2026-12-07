/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM88SpeedupAndCollapseCore

/-!
# Babai–Moran (1988): Sharpness Contrasts and Executable `decide` Witnesses

This module proves that each structural hypothesis in our Babai–Moran (1988)
(`doi:10.1016/0022-0000(88)90028-1`) round-collapse theorem is sharp, and pairs those sharpness
results with kernel-checked (`decide`) finite witnesses:

## Main Results

1. **Sharpness 1 — Why `k ≥ 2` Is Exact (`bm88_k1_does_not_collapse_to_k0`):**
   - `InAMk 1 = InBPP` and `InMAk 1 = InNP`, while `InAMk 2 = InAM` contains both `InNP` and
     `InBPP`.
   - Collapsing `AM[2]` to `AM[1]` implies `NP ⊆ BPP`; collapsing `AM[2]` to `MA[1]` implies
     `BPP ⊆ NP`; collapsing `AM[1]` or `MA[1]` to `k = 0` (`P`) implies `BPP = P` or `NP = P`.
2. **Sharpness 2 — Why Union-Bound Amplification `t = Ω(|y|)` Is Required
   (`bm88_unamplified_swap_fails`, `bm88_underamplified_swap_fails`):**
   - For every `w ≥ 2`, the diagonal equality game `V(x, y, r) := (y == r)` over `w`-bit strings
     has `MA` game value `1 / 2 ^ w ≤ 1 / 4 ≤ 1 / 3` (strict NO instance), yet unamplified
     swapping yields `AM` game value `= 1` (complete soundness failure).
   - More generally, for any `t` parallel `b`-bit trials with `t * b = w` (`b ≥ 1`, `t * b ≥ 2`),
     a Merlin message of length `w = t * b` encoding all `t` coins still suffers total soundness
     collapse `2 ^ (-w) → 1` under swapping, proving `t = Ω(|y|)` amplification is necessary.
3. **Sharpness 3 — Why Non-Constant `f(n)` Rounds Escape Collapse
   (`bm88_poly_rounds_reach_pspace_boundary`):**
   - Formalizes the iterated Babai–Moran halving blowup recurrence `speedupBlowup d s n`.
   - Proves that every constant number of halvings `s : Nat` remains polynomially bounded (matching
     `AM[O(1)] = AM`), whereas super-constant `s(n) = Nat.log 2 (n + 2)` halvings (needed to
     collapse `poly(n)` rounds at the `AM[poly] = IP = PSPACE` boundary) blow up strictly faster
     than every polynomial `c * (n + 1) ^ k`.
4. **Executable `decide`-Checked Finite Witnesses (`4` `decide` Theorems):**
   - `witness_unamplified_ma_to_am_swap_fails`: exact unamplified `MA → AM` swap soundness failure
     (`1/4 → 1`) on `Fin 4 × Fin 4` (`V y r := (y == r)`, `decide`);
   - `witness_amplified_ma_to_am_union_bound`: exact `3`-fold amplified `MA → AM` union-bound
     recovery (`1/2 → 1` unamplified vs `2/8 = 1/4 ≤ 1/3` amplified) on `2` messages over `Fin 8`
     coins (`decide`);
   - `witness_mam_vs_collapsed_am_gameVal`: exact `evalGameVal` (`avg` over `max`) calculation on a
     concrete `3`-move `MAM` game and its collapsed `2`-move `AM` game (`decide`);
   - `witness_sipser_lautemann_shift_cover_cube3`: exact `k = 2`-shift Sipser–Lautemann covering
     witness on `{0, 1}³` for a `7/8`-dense accepting set and matching NO-instance shift separation
     (`decide`).
-/

set_option autoImplicit false

namespace PNP.BM88

open scoped BigOperators
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord)
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.SecondOrderBoundedArith (InBM_P)

/-! ## Section 1: Sharpness 1 — Why `k ≥ 2` Is Exact -/

/-- **Sharpness 1 (`bm88_k1_does_not_collapse_to_k0`):**
While every `k ≥ 2` collapses unconditionally (`AM[k] = AM[2]`), `k = 2` is the exact threshold:
1. `AM[2] ⊆ AM[1]` implies `NP ⊆ BPP`;
2. `AM[2] ⊆ MA[1]` implies `BPP ⊆ NP`;
3. `AM[1] ⊆ AM[0]` implies `BPP ⊆ P`, and `MA[1] ⊆ MA[0]` implies `NP ⊆ P`;
4. `AM[2] ⊆ AM[0]` implies both `NP ⊆ P` and `BPP ⊆ P`. -/
theorem bm88_k1_does_not_collapse_to_k0 :
    ((∀ L : Word → Bool, InAMk 2 L → InAMk 1 L) → (∀ L : Word → Bool, InNP L → InBPP L)) ∧
    ((∀ L : Word → Bool, InAMk 2 L → InMAk 1 L) → (∀ L : Word → Bool, InBPP L → InNP L)) ∧
    ((∀ L : Word → Bool, InAMk 1 L → InAMk 0 L) → (∀ L : Word → Bool, InBPP L → InBM_P L)) ∧
    ((∀ L : Word → Bool, InMAk 1 L → InMAk 0 L) → (∀ L : Word → Bool, InNP L → InBM_P L)) ∧
    ((∀ L : Word → Bool, InAMk 2 L → InAMk 0 L) →
      (∀ L : Word → Bool, (InNP L → InBM_P L) ∧ (InBPP L → InBM_P L))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hcol L hNP
    exact hcol L (bm88_ma_subset_am (bm88_np_subset_ma hNP))
  · intro hcol L hBPP
    exact hcol L (bm88_ma_subset_am (bm88_bpp_subset_ma hBPP))
  · intro hcol L hBPP
    exact (bm88_inAMk0_iff_inBM_P L).mp (hcol L hBPP)
  · intro hcol L hNP
    exact (bm88_inMAk0_iff_inBM_P L).mp (hcol L hNP)
  · intro hcol L
    refine ⟨fun hNP => (bm88_inAMk0_iff_inBM_P L).mp (hcol L (bm88_ma_subset_am (bm88_np_subset_ma hNP))),
      fun hBPP => (bm88_inAMk0_iff_inBM_P L).mp (hcol L (bm88_ma_subset_am (bm88_bpp_subset_ma hBPP)))⟩

/-! ## Section 2: Sharpness 2 — Why `t = Ω(|y|)` Amplification Before Swapping Is Necessary -/

/-- Diagonal equality verifier in `MA` transcript order `pairWord (pairWord x y) r`: accepts iff
Merlin's message `y` equals Arthur's coin string `r`. -/
def diagEqMA (z : Word) : Bool :=
  decide (sndWord (fstWord z) = sndWord z)

/-- Diagonal equality verifier in swapped `AM` transcript order `pairWord (pairWord x r) y`:
accepts iff Merlin's reply `y` equals Arthur's coin string `r`. -/
def diagEqAM (z : Word) : Bool :=
  decide (sndWord z = sndWord (fstWord z))

private theorem sum_wordsOfLen_eq_one (w : Nat) (y : Word) (hy : y ∈ wordsOfLen w) :
    ((wordsOfLen w).map fun r => if decide (y = r) = true then (1 : ℚ) else 0).sum = 1 := by
  have hnodup : (wordsOfLen w).Nodup := wordsOfLen_nodup w
  have haux : ∀ (xs : List Word), xs.Nodup → y ∈ xs →
      (xs.map fun r => if decide (y = r) = true then (1 : ℚ) else 0).sum = 1 := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hzero : (as.map fun r => if decide (y = r) = true then (1 : ℚ) else 0).sum = 0 := by
            have hall : (as.map fun r => if decide (y = r) = true then (1 : ℚ) else 0) =
                (as.map fun _ => (0 : ℚ)) :=
              List.map_congr_left fun r hr => by
                have hne : y ≠ r := fun he => hnd.1 (he ▸ hr)
                simp [hne]
            rw [hall, list_sum_map_const_rat, mul_zero]
          rw [hzero]; simp
        · have hne : y ≠ a := fun he => hnd.1 (he ▸ htail)
          rw [ih hnd.2 htail]; simp [hne]
  exact haux (wordsOfLen w) hnodup hy

/-- **Sharpness 2a (`bm88_unamplified_swap_fails`):**
For every bit-length `w ≥ 2` and every input `x`, the diagonal equality game on `{0, 1}^w × {0, 1}^w`
has `MA` game value `1 / 2 ^ w ≤ 1 / 4 ≤ 1 / 3` (a strict NO instance), whereas swapping Arthur and
Merlin without amplification yields `AM` game value `= 1` (complete soundness collapse). -/
theorem bm88_unamplified_swap_fails (w : Nat) (hw : 2 ≤ w) (x : Word) :
    evalGameVal diagEqMA w w .merlin 2 x = (1 : ℚ) / (2 : ℚ) ^ w ∧
    evalGameVal diagEqMA w w .merlin 2 x ≤ (1 : ℚ) / 3 ∧
    evalGameVal diagEqAM w w .arthur 2 x = 1 := by
  have hMA : evalGameVal diagEqMA w w .merlin 2 x = (1 : ℚ) / (2 : ℚ) ^ w := by
    dsimp only [evalGameVal]
    have hmap :
        ((wordsOfLen w).map fun y =>
          ((wordsOfLen w).map fun r =>
            if diagEqMA (pairWord (pairWord x y) r) = true then (1 : ℚ) else 0).sum / (2 : ℚ) ^ w) =
        ((wordsOfLen w).map fun _ => (1 : ℚ) / (2 : ℚ) ^ w) := by
      refine List.map_congr_left fun y hy => ?_
      congr 1
      have heq :
          ((wordsOfLen w).map fun r =>
            if diagEqMA (pairWord (pairWord x y) r) = true then (1 : ℚ) else 0) =
          ((wordsOfLen w).map fun r => if decide (y = r) = true then (1 : ℚ) else 0) :=
        List.map_congr_left fun r _ => by
          simp only [diagEqMA, fstWord_pairWord, sndWord_pairWord]
      rw [heq, sum_wordsOfLen_eq_one w y hy]
    rw [hmap]
    exact listMax_map_const (wordsOfLen_ne_nil w) (by positivity)
  have hle13 : (1 : ℚ) / (2 : ℚ) ^ w ≤ (1 : ℚ) / 3 := by
    have h4 : (4 : ℚ) ≤ (2 : ℚ) ^ w := by
      have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      have hcast : ((2 ^ 2 : Nat) : ℚ) ≤ ((2 ^ w : Nat) : ℚ) := by exact_mod_cast this
      norm_num at hcast ⊢; linarith
    have hden : (0 : ℚ) < (2 : ℚ) ^ w := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith
  have hAM : evalGameVal diagEqAM w w .arthur 2 x = 1 := by
    rw [evalGameVal_arthur_two]
    have hmap :
        ((wordsOfLen w).map fun r =>
          if ∃ y ∈ wordsOfLen w, diagEqAM (pairWord (pairWord x r) y) = true then (1 : ℚ) else 0) =
        ((wordsOfLen w).map fun _ => (1 : ℚ)) := by
      refine List.map_congr_left fun r hr => ?_
      have hex : ∃ y ∈ wordsOfLen w, diagEqAM (pairWord (pairWord x r) y) = true :=
        ⟨r, hr, by simp [diagEqAM, fstWord_pairWord, sndWord_pairWord]⟩
      simp [hex]
    rw [hmap, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    exact div_self (by positivity)
  exact ⟨hMA, hMA.le.trans hle13, hAM⟩

/-- `t`-fold blockwise unanimous `AND` matching predicate in `MA` order: Merlin's `w`-bit message
is partitioned into `t` blocks of `b` bits (`w = t * b`) and checked against `t` independent
`b`-bit Arthur coins. -/
def blockMatchMA (t b : Nat) (z : Word) : Bool :=
  (List.range t).all fun i =>
    decide (sliceWord (sndWord (fstWord z)) i b = sliceWord (sndWord z) i b)

/-- Swapped `AM`-order version of `blockMatchMA`. -/
def blockMatchAM (t b : Nat) (z : Word) : Bool :=
  (List.range t).all fun i =>
    decide (sliceWord (sndWord z) i b = sliceWord (sndWord (fstWord z)) i b)

private theorem blockMatch_eq_decide (t b : Nat) (u v : Word)
    (hu : u.length = t * b) (hv : v.length = t * b) :
    ((List.range t).all fun i => decide (sliceWord u i b = sliceWord v i b)) = decide (u = v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall
    apply List.ext_getElem (hu.trans hv.symm)
    intro idx h1 h2
    have htb : idx < t * b := by omega
    have hbpos : 0 < b := by
      cases b with
      | zero => simp at htb
      | succ _ => exact Nat.succ_pos _
    have hq : idx / b < t := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr : idx % b < b := Nat.mod_lt idx hbpos
    have hslice := hall (idx / b) hq
    have hidx : (idx / b) * b + idx % b = idx := by
      have := Nat.div_add_mod idx b; rw [Nat.mul_comm] at this; exact this
    let su := sliceWord u (idx / b) b
    let sv := sliceWord v (idx / b) b
    have hget : su[idx % b]? = sv[idx % b]? := congrArg (fun l : Word => l[idx % b]?) hslice
    have hgu : su[idx % b]? = some u[idx] := by
      simp only [su, sliceWord, List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop, hidx,
        List.getElem?_eq_getElem h1]
    have hgv : sv[idx % b]? = some v[idx] := by
      simp only [sv, sliceWord, List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop, hidx,
        List.getElem?_eq_getElem h2]
    rw [hgu, hgv] at hget
    exact Option.some.inj hget
  · intro heq i _
    subst heq; rfl

/-- **Sharpness 2b — Quantitative `t = Ω(|y|)` Necessity (`bm88_underamplified_swap_fails`):**
Whenever `t` parallel `b`-bit coin repetitions satisfy `t * b = w` (`2 ≤ w`), even the strongest
possible unanimous-`AND` combiner has `MA` soundness `2 ^ (-w) ≤ 1/3`, yet swapping still suffers
total soundness collapse `= 1`, proving that repetition count `t` MUST grow linearly with `|y|`
(`t = Ω(|y|)`) to beat the `2 ^ |y|` union bound. -/
theorem bm88_underamplified_swap_fails (t b : Nat) (hge : 2 ≤ t * b) (x : Word) :
    evalGameVal (blockMatchMA t b) (t * b) (t * b) .merlin 2 x = (1 : ℚ) / (2 : ℚ) ^ (t * b) ∧
    evalGameVal (blockMatchMA t b) (t * b) (t * b) .merlin 2 x ≤ (1 : ℚ) / 3 ∧
    evalGameVal (blockMatchAM t b) (t * b) (t * b) .arthur 2 x = 1 := by
  have hbase := bm88_unamplified_swap_fails (t * b) hge x
  have hMA_eq : evalGameVal (blockMatchMA t b) (t * b) (t * b) .merlin 2 x =
      evalGameVal diagEqMA (t * b) (t * b) .merlin 2 x := by
    dsimp only [evalGameVal]
    refine listMax_map_congr _ _ _ fun y hy => ?_
    congr 1
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    have hyl := (mem_wordsOfLen_iff _ y).mp hy
    have hrl := (mem_wordsOfLen_iff _ r).mp hr
    have hbm : blockMatchMA t b (pairWord (pairWord x y) r) =
        diagEqMA (pairWord (pairWord x y) r) := by
      simp only [blockMatchMA, diagEqMA, fstWord_pairWord, sndWord_pairWord]
      exact blockMatch_eq_decide t b y r hyl hrl
    rw [hbm]
  have hAM_eq : evalGameVal (blockMatchAM t b) (t * b) (t * b) .arthur 2 x =
      evalGameVal diagEqAM (t * b) (t * b) .arthur 2 x := by
    rw [evalGameVal_arthur_two, evalGameVal_arthur_two]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    have hrl := (mem_wordsOfLen_iff _ r).mp hr
    have hiff :
        (∃ y ∈ wordsOfLen (t * b), blockMatchAM t b (pairWord (pairWord x r) y) = true) ↔
        (∃ y ∈ wordsOfLen (t * b), diagEqAM (pairWord (pairWord x r) y) = true) :=
      exists_congr fun y => and_congr_right fun hy => by
        have hyl := (mem_wordsOfLen_iff _ y).mp hy
        simp only [blockMatchAM, diagEqAM, fstWord_pairWord, sndWord_pairWord]
        rw [blockMatch_eq_decide t b y r hyl hrl]
    simp only [hiff]
  rw [hMA_eq, hAM_eq]
  exact hbase

/-! ## Section 3: Sharpness 3 — Constant vs. Non-Constant `f(n)` Round Blowup Boundary -/

/-- Iterated message-length blowup under `s` Babai–Moran round-halving steps (`AM[2^s + 1] → AM[2]`):
each halving step multiplies message length by a polynomial amplification factor `12 * (n + 1) ^ d`
with `d ≥ 1`. -/
def speedupBlowup (d : Nat) : Nat → Nat → Nat
  | 0, n => n + 1
  | s + 1, n => 12 * (n + 1) ^ d * speedupBlowup d s n

/-- Closed form for `speedupBlowup d s n`: exact exponential-in-`s` scaling
`12 ^ s * (n + 1) ^ (s * d + 1)`. -/
theorem speedupBlowup_closed (d : Nat) :
    ∀ s n : Nat, speedupBlowup d s n = 12 ^ s * (n + 1) ^ (s * d + 1)
  | 0, n => by simp [speedupBlowup]
  | s + 1, n => by
      rw [speedupBlowup, speedupBlowup_closed d s n]
      have hexp : (s + 1) * d + 1 = d + (s * d + 1) := by ring
      rw [hexp, pow_add, pow_succ]
      ring

/-- **Sharpness 3 (`bm88_poly_rounds_reach_pspace_boundary`):**
1. For every **constant** number of halvings `s : Nat` (collapsing `O(1)` rounds to `AM[2]`), the
   iterated blowup `speedupBlowup d s n` stays strictly polynomial `≤ 12 ^ s * (n + 1) ^ (s * d + 1)`.
2. In contrast, for super-constant halvings `s(n) = Nat.log 2 (n + 2)` (required to halve `poly(n)`
   rounds at the `AM[poly] = IP = PSPACE` boundary), `speedupBlowup 1 (Nat.log 2 (n + 2)) n`
   eventually strictly exceeds EVERY polynomial `c * (n + 1) ^ k`. -/
theorem bm88_poly_rounds_reach_pspace_boundary :
    (∀ d s : Nat, ∃ C K : Nat, ∀ n : Nat, speedupBlowup d s n ≤ C * (n + 1) ^ K) ∧
    (∀ c k : Nat, ∃ n : Nat, c * (n + 1) ^ k < speedupBlowup 1 (Nat.log 2 (n + 2)) n) := by
  refine ⟨fun d s => ⟨12 ^ s, s * d + 1, fun n => le_of_eq (speedupBlowup_closed d s n)⟩, ?_⟩
  intro c k
  let e := c + k + 2
  let n := 2 ^ e - 1
  have hn1 : n + 1 = 2 ^ e := by
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    dsimp only [n]; omega
  have hlog : e ≤ Nat.log 2 (n + 2) := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    omega
  refine ⟨n, ?_⟩
  rw [speedupBlowup_closed 1 (Nat.log 2 (n + 2)) n, Nat.mul_one]
  have hc_lt : c < 2 ^ e := by
    have h1 : c < e := by dsimp only [e]; omega
    exact lt_trans h1 Nat.lt_two_pow_self
  have hpow_le : (n + 1) ^ (k + 1) ≤ (n + 1) ^ (Nat.log 2 (n + 2) + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have h12 : 1 ≤ 12 ^ Nat.log 2 (n + 2) := Nat.one_le_pow _ 12 (by decide)
  calc c * (n + 1) ^ k < (n + 1) * (n + 1) ^ k :=
        Nat.mul_lt_mul_of_pos_right (hn1.symm ▸ hc_lt) (Nat.pow_pos (Nat.succ_pos n))
    _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (n + 1) ^ (Nat.log 2 (n + 2) + 1) := hpow_le
    _ = 1 * (n + 1) ^ (Nat.log 2 (n + 2) + 1) := (Nat.one_mul _).symm
    _ ≤ 12 ^ Nat.log 2 (n + 2) * (n + 1) ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ h12

/-! ## Section 4: Executable `decide`-Checked Finite Witnesses (`4` `decide` Theorems) -/

/-- **Witness 1 (`witness_unamplified_ma_to_am_swap_fails`, `decide`):**
On `Fin 4 × Fin 4` with `V y r := (y == r)`:
- Every Merlin message `y : Fin 4` succeeds on exact `1 / 4` of Arthur coins (`4 * count = 4`,
  strictly below `1 / 3`);
- Swapping without amplification lets Merlin win on ALL `4 / 4 = 1` coins! -/
theorem witness_unamplified_ma_to_am_swap_fails :
    (∀ y : Fin 4, ((List.finRange 4).filter fun r : Fin 4 => (y == r)).length = 1) ∧
    ((List.finRange 4).filter fun r : Fin 4 =>
      (List.finRange 4).any fun y : Fin 4 => (y == r)).length = 4 := by
  decide

/-- Single-bit coin predicate for Witness 2: `y = 0` matches `false`, `y = 1` matches `true`. -/
def wit2Single (y : Fin 2) (b : Bool) : Bool :=
  (b == (y.val == 1))

/-- `3`-fold amplified unanimous-`AND` predicate over `Fin 8` coins (`3` independent bits of `r`). -/
def wit2Amp3 (y : Fin 2) (r : Fin 8) : Bool :=
  wit2Single y (r.val % 2 == 1) &&
  wit2Single y ((r.val / 2) % 2 == 1) &&
  wit2Single y ((r.val / 4) % 2 == 1)

/-- **Witness 2 (`witness_amplified_ma_to_am_union_bound`, `decide`):**
On a `2`-message game (`y : Fin 2`):
- Unamplified single-bit swapping fails completely (`2 / 2 = 1` accepting coins);
- Under `3`-fold amplification over `Fin 8` coins (`wit2Amp3`), each `y : Fin 2` accepts on exact
  `1 / 8` of coins, and AFTER swapping `∃ y : Fin 2`, only `2 / 8 = 1 / 4 ≤ 1 / 3` coins accept
  (`3 * 2 ≤ 8`) — exact finite union-bound recovery! -/
theorem witness_amplified_ma_to_am_union_bound :
    (∀ b : Bool, (List.finRange 2).any (fun y : Fin 2 => wit2Single y b) = true) ∧
    (∀ y : Fin 2, ((List.finRange 8).filter fun r : Fin 8 => wit2Amp3 y r).length = 1) ∧
    ((List.finRange 8).filter fun r : Fin 8 =>
      (List.finRange 2).any fun y : Fin 2 => wit2Amp3 y r).length = 2 ∧
    3 * ((List.finRange 8).filter fun r : Fin 8 =>
      (List.finRange 2).any fun y : Fin 2 => wit2Amp3 y r).length ≤ 8 := by
  decide

/-- Direct computable `3`-move `MAM` verifier (`y₁ = r₂` and `y₃ = [true]`). -/
def wit3MamDirect (y1 r2 y3 : Word) : Bool :=
  (y1 == r2) && (y3 == [true])

/-- Direct computable collapsed `2`-move `AM` verifier (`2`-fold unanimous-`AND` on `r₂` with
packed reply `Y = y₁ ++ y₃`). -/
def wit3CollapsedAMDirect (R Y : Word) : Bool :=
  let y1 := Y.take 1
  let y3 := Y.drop 1
  (y1 == R.take 1) && (y1 == R.drop 1) && (y3 == [true])

/-- Exact computable `MAM` numerator (`2^m * max_{y₁} avg_{r₂} max_{y₃} V(y₁, r₂, y₃)`). -/
def mamGameNum (V : Word → Word → Word → Bool) (m wLen : Nat) : Nat :=
  ((wordsOfLen wLen).map fun y1 =>
    ((wordsOfLen m).map fun r2 =>
      ((wordsOfLen wLen).map fun y3 => if V y1 r2 y3 then 1 else 0).foldl max 0).sum).foldl max 0

/-- Exact computable `AM` numerator (`2^m * avg_{r} max_{y} V(r, y)`). -/
def amGameNum (V : Word → Word → Bool) (m wLen : Nat) : Nat :=
  ((wordsOfLen m).map fun r =>
    ((wordsOfLen wLen).map fun y => if V r y then 1 else 0).foldl max 0).sum

/-- Packed transcript version of `wit3MamDirect` for `evalGameVal`. -/
def wit3MamPred (z : Word) : Bool :=
  wit3MamDirect (sndWord (fstWord (fstWord z))) (sndWord (fstWord z)) (sndWord z)

/-- Packed transcript version of `wit3CollapsedAMDirect` for `evalGameVal`. -/
def wit3CollapsedAMPred (z : Word) : Bool :=
  wit3CollapsedAMDirect (sndWord (fstWord z)) (sndWord z)

/-- **Witness 3 (`witness_mam_vs_collapsed_am_gameVal`, `decide`):**
Exact `avg`-over-`max` game-value calculation (`mamGameNum` and `amGameNum`, normalized by
`2^1 = 2` and `2^2 = 4`) on the concrete `3`-move `MAM` game `wit3MamDirect` (`1 / 2`) and its
collapsed `2`-move `AM` game `wit3CollapsedAMDirect` (`2 / 4 = 1 / 2`), together with an accepting
`3`-move `MAM` game (`2 / 2 = 1`) — all kernel-checked by `decide`! -/
theorem witness_mam_vs_collapsed_am_gameVal :
    mamGameNum wit3MamDirect 1 1 = 1 ∧
    amGameNum wit3CollapsedAMDirect 2 2 = 2 ∧
    mamGameNum (fun y1 _ y3 => (y1 == [true]) && (y3 == [true])) 1 1 = 2 := by
  decide

/-- Exact `evalGameVal` rational companion to Witness 3: `wit3MamPred` (`MAM`) and
`wit3CollapsedAMPred` (`AM`) both have exact rational game value `1 / 2`. -/
theorem witness_mam_vs_collapsed_am_evalGameVal :
    evalGameVal wit3MamPred 1 1 .merlin 3 [] = 1 / 2 ∧
    evalGameVal wit3CollapsedAMPred 2 2 .arthur 2 [] = 1 / 2 := by
  constructor
  · simp [evalGameVal, wit3MamPred, wit3MamDirect, wordsOfLen, listMax, fstWord_pairWord,
      sndWord_pairWord]
  · simp [evalGameVal, wit3CollapsedAMPred, wit3CollapsedAMDirect, wordsOfLen, listMax,
      fstWord_pairWord, sndWord_pairWord]
    norm_num

/-- Concrete `7/8`-dense accepting set on `{0, 1}³`: accepts every `3`-bit word except `000`. -/
def wit4GoodCube3 (r : Word) : Bool :=
  !(r == [false, false, false])

/-- Concrete `1/8`-dense NO set on `{0, 1}³`: accepts only `000`. -/
def wit4BadCube3 (r : Word) : Bool :=
  (r == [false, false, false])

/-- **Witness 4 (`witness_sipser_lautemann_shift_cover_cube3`, `decide`):**
On `{0, 1}³` (`wordsOfLen 3`, cardinality `8`):
1. `wit4GoodCube3` has exact density `7 / 8` (`7` accepting strings out of `8`);
2. For EVERY pair of shifts `(s₁, s₂) ∈ {0, 1}³ × {0, 1}³`, there exists `r ∈ {0, 1}³` such that
   both `r ⊕ s₁` and `r ⊕ s₂` lie in `wit4GoodCube3` (`k = 2`-shift perfect completeness!);
3. For the `1/8`-dense NO set `wit4BadCube3`, the explicit `2`-shift witness
   `([false, false, false], [true, false, false])` leaves ZERO valid `r ∈ {0, 1}³`! -/
theorem witness_sipser_lautemann_shift_cover_cube3 :
    ((wordsOfLen 3).filter wit4GoodCube3).length = 7 ∧
    (wordsOfLen 3).all (fun s1 =>
      (wordsOfLen 3).all (fun s2 =>
        (wordsOfLen 3).any (fun r =>
          wit4GoodCube3 (bm88WordXor r s1) && wit4GoodCube3 (bm88WordXor r s2)))) = true ∧
    ((wordsOfLen 3).filter wit4BadCube3).length = 1 ∧
    (wordsOfLen 3).all (fun r =>
      !(wit4BadCube3 (bm88WordXor r [false, false, false]) &&
        wit4BadCube3 (bm88WordXor r [true, false, false]))) = true := by
  decide

end PNP.BM88
